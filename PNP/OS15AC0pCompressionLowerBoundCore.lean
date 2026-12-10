/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OS15DisjointORModQLowerBoundCore

/-!
# OS '15 `AC⁰[p]`-Compression Games, `Props 3.2 & 3.5`, and `Majority` Incompressibility (`Thms 3.7–3.8`)

This module formalizes two-party deterministic and randomized `AC⁰[p]`-compression games, repaired
`Proposition 3.5` (with non-empty Alice-round normalization), zero-depth Bob unary-padding
`Proposition 3.2`, and headline `Majority` and `MOD_q` `AC⁰[p]`-incompressibility theorems
(`Theorem 1.1(i) / 3.7(i)` and `Theorem 1.3 / 3.8`) of Igor Carboni Oliveira and Rahul Santhanam,
*Majority is Incompressible by `AC⁰[p]` Circuits*, *30th Conference on Computational Complexity
(CCC 2015)*, LIPIcs Vol. 33, pp. 124–157 (`https://doi.org/10.4230/LIPIcs.CCC.2015.124`;
*ECCC TR14-173*, `https://eccc.weizmann.ac.il/report/2014/173/`):

1. **Two-Party Interactive `AC⁰[p]`-Compression Games & Repaired `Proposition 3.5` (`Section 1`):**
   - Formalizes `ProtocolWireSource` and `AC0pCompressionProtocol n p` with Bob's inclusive prefix
     reply strategy `bobStrategy` reading Alice's messages from rounds `j ≤ i`, proving transcript
     consistency and uniqueness (`transcript_consistent_unique`).
   - Proves non-empty Alice-round normalization (`HasNoEmptyAliceRounds`,
     `rounds_le_cost_of_noEmptyAliceRounds`, `normalizeEmptyRounds_exists`) eliminating all `s_i = 0`
     rounds with zero depth increase.
   - Proves repaired `Proposition 3.5` (`os15_prop_3_5_repaired` and `os15_prop_3_5_normalized`),
     extracting `T ≤ 2^(proto.cost)` pairwise-disjoint `AC⁰_{d+1}[p]` transcript circuits whose
     disjunction computes `proto.eval` identically.
2. **Zero-Depth Bob Unary Padding `Proposition 3.2` (`Section 2`):**
   - Proves `majBool_append_unaryPadVec` (`Maj_{2n}(x ++ 1^(n-m) 0^m) = [|x|_1 ≥ m]`) and exact
     `⌈log₂(n + 1)⌉`-step binary-search Hamming-weight recovery (`bsearchBounds_prefix_inv`,
     `bsearchWeight_spec`).
   - Constructs `bobUnaryPadProtocol` with zero circuit-depth overhead (Bob supplies `1^(n-m) 0^m`
     directly in his round-transition replies while stage `0` hardwires the deterministic initial
     midpoint via `remapCircuitInputs`), proving `bobUnaryPadProtocol_eval_of_queries_correct`,
     `os15_prop_3_2_zero_depth_bob_padding`, and `maj_even_from_odd_protocol`.
3. **Randomized `AC⁰[p]`-Compression Games & `Theorems 1.1(i)/3.7(i)` and `1.3/3.8` (`Section 3`):**
   - Formalizes `RandomizedAC0pCompressionProtocol n p`, proves `(2 / 3) * (8 / 9)^t` Bob-side
     `(2t + 1)`-fold majority-vote amplification (`amplifyRandomizedProtocol_spec`, `0` depth and
     `0` gate-size increase), pointwise randomized unary-padding union bound
     (`randomized_bobUnaryPadProtocol_spec`), and Yao seed-fixing
     (`randomized_to_avg_case_deterministic`).
   - Proves **`Theorem 1.1(i) / 3.7(i)`** (`os15_theorem_3_7_modQ_deterministic_lb` and
     `os15_theorem_3_7_majority_deterministic_lb`) and **`Theorem 1.3 / 3.8`**
     (`os15_theorem_3_8_modQ_randomized_lb` and `os15_theorem_3_8_majority_randomized_lb`) across
     **all** primes `p` (selecting `q = 2` for `p ≠ 2` and `q = 3` for `p = 2`) and all `N ≥ N₀`.

## References

- Igor Carboni Oliveira and Rahul Santhanam (2015), *Majority is Incompressible by `AC⁰[p]`
  Circuits*, *CCC 2015*, LIPIcs Vol. 33, pp. 124–157
  (`https://doi.org/10.4230/LIPIcs.CCC.2015.124`; *ECCC TR14-173*).
- Arkadev Chattopadhyay and Rahul Santhanam (2012), *Lower Bounds on Interactive Compressibility by
  Constant-Depth Circuits*, *FOCS 2012*, pp. 619–628 (`https://doi.org/10.1109/FOCS.2012.71`).
-/

set_option autoImplicit false

namespace PNP.OS15AC0pCompressionLowerBoundCore

open scoped BigOperators
open PNP.Smol93HilbertDimensionCore
open PNP.Smol93ExactModAndMajDegreeCore
open PNP.Smol93AC0pLinearAlgebraLBTheorem
open PNP.RS17ProbPolyFormulaCore
open PNP.OS15ProbPolyLowErrorCore
open PNP.OS15DisjointORModQLowerBoundCore

/-! ## Section 1: Two-Party `AC⁰[p]`-Compression Games, Round Normalization, & `Prop 3.5` -/

/-- Raw input wire source for Alice's round-`i` `AC0pDagCircuit`: either a problem input coordinate
`x idx`, an earlier Alice transcript bit `(j < i, k)`, or an earlier Bob transcript bit `(j < i, k)`. -/
inductive ProtocolWireSource (n r : Nat) (aliceBits bobBits : Fin r → Nat) (i : Fin r) where
  -- Problem input coordinate `x idx` (`idx < n`).
  | inputBit (idx : Fin n)
  -- Alice message bit `k` sent in an earlier round `j < i`.
  | prevAlice (j : Fin r) (hj : j.val < i.val) (k : Fin (aliceBits j))
  -- Bob message bit `k` sent in an earlier round `j < i`.
  | prevBob (j : Fin r) (hj : j.val < i.val) (k : Fin (bobBits j))

/-- Two-party deterministic `AC⁰[p]`-compression game protocol on `n`-bit inputs (Section 2 of
Oliveira–Santhanam '15). -/
structure AC0pCompressionProtocol (n p : Nat) where
  -- Number of communication rounds `r`.
  rounds : Nat
  -- Message lengths `s_i` sent by Alice in round `i`.
  aliceBits : Fin rounds → Nat
  -- Reply lengths `t_i` sent by Bob after round `i`.
  bobBits : Fin rounds → Nat
  -- Input wire arity `M_i` of Alice's round-`i` circuits.
  roundArity : Fin rounds → Nat
  -- Raw input/transcript wire mapping for round `i`.
  wireSource : (i : Fin rounds) → Fin (roundArity i) →
    ProtocolWireSource n rounds aliceBits bobBits i
  -- Alice's `AC⁰[p]` circuit computing bit `k < aliceBits i` in round `i`.
  aliceCircuits : (i : Fin rounds) → Fin (aliceBits i) → AC0pDagCircuit (roundArity i) p
  -- Bob's computationally unbounded reply strategy after round `i` (reading `w^{(A, j)}` for `j ≤ i`).
  bobStrategy : (i : Fin rounds) →
    ((j : Fin rounds) → j.val ≤ i.val → Cube (aliceBits j)) → Cube (bobBits i)
  -- Set `E_n` of accepting full transcripts.
  accept : (∀ i : Fin rounds, Cube (aliceBits i) × Cube (bobBits i)) → Bool

/-- Type of full transcripts `(w^{(A, 1)}, w^{(B, 1)}, ..., w^{(A, r)}, w^{(B, r)})` of `proto`. -/
abbrev AC0pCompressionProtocol.Transcript {n p : Nat} (proto : AC0pCompressionProtocol n p) :=
  ∀ i : Fin proto.rounds, Cube (proto.aliceBits i) × Cube (proto.bobBits i)

/-- Communication cost of `proto`: total number of bits `∑_{i < r} s_i` sent by Alice. -/
def AC0pCompressionProtocol.cost {n p : Nat} (proto : AC0pCompressionProtocol n p) : Nat :=
  ∑ i : Fin proto.rounds, proto.aliceBits i

/-- Maximum `AC⁰[p]` circuit depth across all of Alice's round bit-circuits in `proto`. -/
def AC0pCompressionProtocol.maxDepth {n p : Nat} (proto : AC0pCompressionProtocol n p) : Nat :=
  Finset.univ.sup (fun i : Fin proto.rounds =>
    Finset.univ.sup (fun k : Fin (proto.aliceBits i) => (proto.aliceCircuits i k).depth))

/-- Maximum internal gate count across all of Alice's round bit-circuits in `proto`. -/
def AC0pCompressionProtocol.maxSize {n p : Nat} (proto : AC0pCompressionProtocol n p) : Nat :=
  Finset.univ.sup (fun i : Fin proto.rounds =>
    Finset.univ.sup (fun k : Fin (proto.aliceBits i) => (proto.aliceCircuits i k).size))

/-- Maximum round wire arity across all rounds of `proto`. -/
def AC0pCompressionProtocol.maxArity {n p : Nat} (proto : AC0pCompressionProtocol n p) : Nat :=
  Finset.univ.sup proto.roundArity

/-- Evaluates the round-`i` input vector fed to `proto.aliceCircuits i k` on `(x, w)`. -/
def AC0pCompressionProtocol.evalRoundInput {n p : Nat} (proto : AC0pCompressionProtocol n p)
    (i : Fin proto.rounds) (x : Cube n) (w : proto.Transcript) : Cube (proto.roundArity i) :=
  fun u => match proto.wireSource i u with
    | .inputBit idx => x idx
    | .prevAlice j _ k => (w j).1 k
    | .prevBob j _ k => (w j).2 k

/-- Alice-consistency predicate on input `x`: every `w^{(A, i)}_k` equals Alice's circuit output. -/
def AC0pCompressionProtocol.IsAliceConsistent {n p : Nat} (proto : AC0pCompressionProtocol n p)
    (x : Cube n) (w : proto.Transcript) : Prop :=
  ∀ (i : Fin proto.rounds) (k : Fin (proto.aliceBits i)),
    (w i).1 k = (proto.aliceCircuits i k).eval (proto.evalRoundInput i x w)

/-- Bob-consistency predicate (independent of `x`, with repaired inclusive prefix `j ≤ i`):
every `w^{(B, i)}` equals `proto.bobStrategy i (w^{(A, 0..i)})`. -/
def AC0pCompressionProtocol.IsBobConsistent {n p : Nat} (proto : AC0pCompressionProtocol n p)
    (w : proto.Transcript) : Prop :=
  ∀ i : Fin proto.rounds, (w i).2 = proto.bobStrategy i (fun j _ => (w j).1)

/-- Prefix execution building rounds `0 .. m - 1` of `proto` on input `x : Cube n`. -/
def AC0pCompressionProtocol.runPrefix {n p : Nat} (proto : AC0pCompressionProtocol n p)
    (x : Cube n) : (m : Nat) → (hm : m ≤ proto.rounds) →
      (∀ j : Fin m, Cube (proto.aliceBits ⟨j.val, by omega⟩) ×
        Cube (proto.bobBits ⟨j.val, by omega⟩))
  | 0, _ => fun j => Fin.elim0 j
  | m + 1, hm =>
      let prev := proto.runPrefix x m (Nat.le_of_succ_le hm)
      let i_cur : Fin proto.rounds := ⟨m, hm⟩
      let dummy : proto.Transcript := fun j =>
        if h : j.val < m then prev ⟨j.val, h⟩ else (fun _ => false, fun _ => false)
      let a_cur : Cube (proto.aliceBits i_cur) :=
        fun k => (proto.aliceCircuits i_cur k).eval (proto.evalRoundInput i_cur x dummy)
      let b_cur : Cube (proto.bobBits i_cur) :=
        proto.bobStrategy i_cur (fun j hj =>
          if hlt : j.val < m then (prev ⟨j.val, hlt⟩).1
          else
            have heq : j = i_cur := Fin.ext (by dsimp [i_cur] at hj ⊢; omega)
            heq ▸ a_cur)
      fun j =>
        if hlt : j.val < m then prev ⟨j.val, hlt⟩
        else
          have heq : (⟨j.val, by omega⟩ : Fin proto.rounds) = i_cur :=
            Fin.ext (by dsimp [i_cur]; omega)
          (heq.symm ▸ a_cur, heq.symm ▸ b_cur)

/-- Full execution transcript of `proto` on input `x : Cube n`. -/
def AC0pCompressionProtocol.transcript {n p : Nat} (proto : AC0pCompressionProtocol n p)
    (x : Cube n) : proto.Transcript :=
  fun i => proto.runPrefix x proto.rounds (le_refl _) i

/-- Boolean function computed by `proto`: `true` iff `proto.transcript x` lies in `proto.accept`. -/
def AC0pCompressionProtocol.eval {n p : Nat} (proto : AC0pCompressionProtocol n p)
    (x : Cube n) : Bool :=
  proto.accept (proto.transcript x)

private theorem evalRoundInput_congr {n p : Nat} (proto : AC0pCompressionProtocol n p)
    (i : Fin proto.rounds) (x : Cube n) {w₁ w₂ : proto.Transcript}
    (hprev : ∀ j : Fin proto.rounds, j.val < i.val → w₁ j = w₂ j) :
    proto.evalRoundInput i x w₁ = proto.evalRoundInput i x w₂ := by
  funext u; dsimp only [AC0pCompressionProtocol.evalRoundInput]
  cases proto.wireSource i u with
  | inputBit _ => rfl
  | prevAlice j hj _ => dsimp only; rw [hprev j hj]
  | prevBob j hj _ => dsimp only; rw [hprev j hj]

private theorem runPrefix_coherent {n p : Nat} (proto : AC0pCompressionProtocol n p)
    (x : Cube n) {m₁ m₂ : Nat} (h12 : m₁ ≤ m₂) (hm₂ : m₂ ≤ proto.rounds)
    (j : Fin m₁) :
    proto.runPrefix x m₂ hm₂ ⟨j.val, lt_of_lt_of_le j.isLt h12⟩ =
      proto.runPrefix x m₁ (h12.trans hm₂) j := by
  induction m₂ with
  | zero =>
    have hm10 : m₁ = 0 := by omega
    subst hm10; exact Fin.elim0 j
  | succ m₂ ih =>
    by_cases heq : m₁ = m₂ + 1
    · subst heq; rfl
    · have hle : m₁ ≤ m₂ := by omega
      have hlt : j.val < m₂ := lt_of_lt_of_le j.isLt hle
      dsimp only [AC0pCompressionProtocol.runPrefix]; simp only [hlt, ↓reduceDIte]
      exact ih hle (Nat.le_of_succ_le hm₂)

/-- `proto.transcript x` is both Alice-consistent on `x` and Bob-consistent, and is the unique such
transcript. -/
theorem AC0pCompressionProtocol.transcript_consistent_unique {n p : Nat}
    (proto : AC0pCompressionProtocol n p) (x : Cube n) :
    proto.IsAliceConsistent x (proto.transcript x) ∧
    proto.IsBobConsistent (proto.transcript x) ∧
    (∀ w : proto.Transcript, proto.IsAliceConsistent x w → proto.IsBobConsistent w →
      w = proto.transcript x) := by
  have hstep : ∀ i : Fin proto.rounds,
      proto.transcript x i = proto.runPrefix x (i.val + 1) i.isLt ⟨i.val, Nat.lt_succ_self i.val⟩ :=
    fun i => runPrefix_coherent proto x i.isLt (le_refl _) ⟨i.val, Nat.lt_succ_self i.val⟩
  have hprev_eq : ∀ (i j : Fin proto.rounds) (hj : j.val < i.val),
      proto.runPrefix x i.val (le_of_lt i.isLt) ⟨j.val, hj⟩ = proto.transcript x j :=
    fun i j hj => (runPrefix_coherent proto x (le_of_lt i.isLt) (le_refl _) ⟨j.val, hj⟩).symm
  have halice : proto.IsAliceConsistent x (proto.transcript x) := by
    intro i k; rw [hstep i]; dsimp only [AC0pCompressionProtocol.runPrefix]
    have hnn : ¬ (i.val < i.val) := lt_irrefl i.val
    simp only [hnn, ↓reduceDIte]; congr 1
    exact evalRoundInput_congr proto i x fun j hj => by simp [hj, hprev_eq i j hj]
  have hbob : proto.IsBobConsistent (proto.transcript x) := by
    intro i; rw [hstep i]; dsimp only [AC0pCompressionProtocol.runPrefix]
    have hnn : ¬ (i.val < i.val) := lt_irrefl i.val
    simp only [hnn, ↓reduceDIte]; congr 1; funext j hj
    split_ifs with hlt
    · rw [hprev_eq i j hlt]
    · have hjeq : j = i := Fin.ext (by omega)
      subst hjeq; dsimp only; funext k; rw [halice j k]; congr 1
      exact evalRoundInput_congr proto j x fun u hu => by simp [hu, hprev_eq j u hu]
  refine ⟨halice, hbob, fun w hwA hwB => funext fun i₀ => ?_⟩
  suffices ∀ (m : Nat) (i : Fin proto.rounds), i.val = m → w i = proto.transcript x i from
    this i₀.val i₀ rfl
  intro m; induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hm
    have hA_eq : (w i).1 = (proto.transcript x i).1 := by
      funext k; rw [hwA i k, halice i k]; congr 1
      exact evalRoundInput_congr proto i x fun j hj => ih j.val (hm ▸ hj) j rfl
    have hB_eq : (w i).2 = (proto.transcript x i).2 := by
      rw [hwB i, hbob i]; congr 1; funext j hj
      by_cases hlt : j.val < i.val
      · exact congrArg Prod.fst (ih j.val (hm ▸ hlt) j rfl)
      · have hjeq : j = i := Fin.ext (by omega)
        subst hjeq; exact hA_eq
    exact Prod.ext hA_eq hB_eq

/-- Bounds `(proto.aliceCircuits i k).depth`, `(proto.aliceCircuits i k).size`, and
`proto.roundArity i` by `proto.maxDepth`, `proto.maxSize`, and `proto.maxArity`. -/
theorem AC0pCompressionProtocol.circuit_le_max {n p : Nat} (proto : AC0pCompressionProtocol n p)
    (i : Fin proto.rounds) :
    proto.roundArity i ≤ proto.maxArity ∧
    (∀ k : Fin (proto.aliceBits i),
      (proto.aliceCircuits i k).depth ≤ proto.maxDepth ∧
      (proto.aliceCircuits i k).size ≤ proto.maxSize) := by
  refine ⟨Finset.le_sup (f := proto.roundArity) (Finset.mem_univ i), fun k => ⟨?_, ?_⟩⟩
  · exact (Finset.le_sup (f := fun k' : Fin (proto.aliceBits i) => (proto.aliceCircuits i k').depth)
      (Finset.mem_univ k)).trans
      (Finset.le_sup (f := fun i' : Fin proto.rounds =>
        Finset.univ.sup (fun k' : Fin (proto.aliceBits i') => (proto.aliceCircuits i' k').depth))
        (Finset.mem_univ i))
  · exact (Finset.le_sup (f := fun k' : Fin (proto.aliceBits i) => (proto.aliceCircuits i k').size)
      (Finset.mem_univ k)).trans
      (Finset.le_sup (f := fun i' : Fin proto.rounds =>
        Finset.univ.sup (fun k' : Fin (proto.aliceBits i') => (proto.aliceCircuits i' k').size))
        (Finset.mem_univ i))

/-- Predicate stating that `proto` contains no empty Alice rounds (`∀ i, 1 ≤ s_i`). -/
def AC0pCompressionProtocol.HasNoEmptyAliceRounds {n p : Nat}
    (proto : AC0pCompressionProtocol n p) : Prop :=
  ∀ i : Fin proto.rounds, 1 ≤ proto.aliceBits i

/-- Any protocol with no empty Alice rounds satisfies `proto.rounds ≤ proto.cost`. -/
theorem rounds_le_cost_of_noEmptyAliceRounds {n p : Nat} (proto : AC0pCompressionProtocol n p)
    (h : proto.HasNoEmptyAliceRounds) :
    proto.rounds ≤ proto.cost := by
  calc proto.rounds = ∑ _i : Fin proto.rounds, 1 := by simp
    _ ≤ ∑ i : Fin proto.rounds, proto.aliceBits i := Finset.sum_le_sum fun i _ => h i
    _ = proto.cost := rfl

/-- **Non-Empty Alice-Round Normalization (`normalizeEmptyRounds_exists`):**
Eliminates all empty Alice rounds (`s_i = 0`) from any protocol `proto`, producing an equivalent
protocol `proto'` with `proto'.HasNoEmptyAliceRounds`, `proto'.cost ≤ proto.cost`,
`proto'.rounds ≤ proto'.cost`, `proto'.maxDepth ≤ proto.maxDepth`,
`proto'.maxSize ≤ 2 * proto.maxArity + proto.maxSize`, `proto'.maxArity ≤ proto.maxArity`, and
`∀ x, proto'.eval x = proto.eval x`. -/
theorem normalizeEmptyRounds_exists {n p : Nat} (proto : AC0pCompressionProtocol n p) :
    ∃ proto' : AC0pCompressionProtocol n p,
      proto'.HasNoEmptyAliceRounds ∧
      proto'.cost ≤ proto.cost ∧
      proto'.rounds ≤ proto'.cost ∧
      proto'.maxDepth ≤ proto.maxDepth ∧
      proto'.maxSize ≤ 2 * proto.maxArity + proto.maxSize ∧
      proto'.maxArity ≤ proto.maxArity ∧
      (∀ x : Cube n, proto'.eval x = proto.eval x) := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    let proto₀ : AC0pCompressionProtocol 0 p :=
      { rounds := 0, aliceBits := Fin.elim0, bobBits := Fin.elim0, roundArity := Fin.elim0
        wireSource := fun i => Fin.elim0 i
        aliceCircuits := fun i => Fin.elim0 i
        bobStrategy := fun i => Fin.elim0 i
        accept := fun _ => proto.eval Fin.elim0 }
    refine ⟨proto₀, fun i => Fin.elim0 i, by simp [proto₀, AC0pCompressionProtocol.cost],
      by simp [proto₀, AC0pCompressionProtocol.cost],
      by simp [proto₀, AC0pCompressionProtocol.maxDepth],
      by simp [proto₀, AC0pCompressionProtocol.maxSize],
      by simp [proto₀, AC0pCompressionProtocol.maxArity], fun x => ?_⟩
    have hx : x = Fin.elim0 := funext fun j => Fin.elim0 j
    subst hx; rfl
  · by_cases hcost0 : proto.cost = 0
    · have hall0 : ∀ i : Fin proto.rounds, proto.aliceBits i = 0 := fun i => by
        have hle : proto.aliceBits i ≤ proto.cost :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have hconst_tr : ∀ x : Cube n, proto.transcript x = proto.transcript (fun _ => false) :=
        fun x => (proto.transcript_consistent_unique (fun _ => false)).2.2 (proto.transcript x)
          (fun i k => Fin.elim0 (hall0 i ▸ k)) (proto.transcript_consistent_unique x).2.1
      let proto₀ : AC0pCompressionProtocol n p :=
        { rounds := 0, aliceBits := Fin.elim0, bobBits := Fin.elim0, roundArity := Fin.elim0
          wireSource := fun i => Fin.elim0 i
          aliceCircuits := fun i => Fin.elim0 i
          bobStrategy := fun i => Fin.elim0 i
          accept := fun _ => proto.eval (fun _ => false) }
      exact ⟨proto₀, fun i => Fin.elim0 i, by simp [proto₀, AC0pCompressionProtocol.cost],
        by simp [proto₀, AC0pCompressionProtocol.cost],
        by simp [proto₀, AC0pCompressionProtocol.maxDepth],
        by simp [proto₀, AC0pCompressionProtocol.maxSize],
        by simp [proto₀, AC0pCompressionProtocol.maxArity],
        fun x => by dsimp only [proto₀, AC0pCompressionProtocol.eval]; rw [hconst_tr x]⟩
    · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
      let actList : List (Fin proto.rounds) :=
        (List.finRange proto.rounds).filter (fun i => decide (1 ≤ proto.aliceBits i))
      let r' : Nat := actList.length
      have hact_mem : ∀ i : Fin proto.rounds, i ∈ actList ↔ 1 ≤ proto.aliceBits i := fun i => by
        simp [actList, List.mem_filter, List.mem_finRange]
      have hact_nodup : actList.Nodup := (List.nodup_finRange proto.rounds).filter _
      have hact_sorted : List.Pairwise (fun a b : Fin proto.rounds => a.val < b.val) actList :=
        List.Pairwise.filter _ (List.pairwise_lt_finRange proto.rounds)
      have hpos_ge1 : ∀ idx : Fin r', 1 ≤ proto.aliceBits (actList[idx.val]) := fun idx =>
        (hact_mem (actList[idx.val])).mp (List.getElem_mem idx.isLt)
      let liftAlice : (∀ idx : Fin r', Cube (proto.aliceBits (actList[idx.val]))) →
          (∀ i : Fin proto.rounds, Cube (proto.aliceBits i)) :=
        fun a' i =>
          if h : 1 ≤ proto.aliceBits i then
            let pos := actList.idxOf i
            have hlt : pos < r' := List.idxOf_lt_length_of_mem ((hact_mem i).mpr h)
            have heq : actList[pos]'hlt = i := List.getElem_idxOf hlt
            heq ▸ a' ⟨pos, hlt⟩
          else
            fun k => Fin.elim0 ⟨k.val, by omega⟩
      let liftTranscript :
          (∀ idx : Fin r', Cube (proto.aliceBits (actList[idx.val]))) → proto.Transcript :=
        fun a' =>
          let aFull := liftAlice a'
          fun i => (aFull i, proto.bobStrategy i (fun j _ => aFull j))
      let constBob0 : proto.Transcript := liftTranscript (fun _ _ => false)
      let flatBobLen : Nat := ∑ j : Fin proto.rounds, proto.bobBits j
      let eqvBob : (Σ j : Fin proto.rounds, Fin (proto.bobBits j)) ≃ Fin flatBobLen :=
        Fintype.equivFinOfCardEq (by simp [flatBobLen, Fintype.card_sigma])
      let packBob : proto.Transcript → Cube flatBobLen :=
        fun w u => (w (eqvBob.symm u).1).2 (eqvBob.symm u).2
      have hlt_mono : ∀ {u v : Fin r'}, u.val < v.val →
          (actList[u.val]).val < (actList[v.val]).val :=
        fun {u v} huv => List.pairwise_iff_getElem.mp hact_sorted _ _ u.isLt v.isLt huv
      have hbefore_active : ∀ (idx : Fin r') (j : Fin proto.rounds),
          1 ≤ proto.aliceBits j → j.val < (actList[idx.val]).val → actList.idxOf j < idx.val := by
        intro idx j hj1 hjlt
        have hlt_len : actList.idxOf j < r' := List.idxOf_lt_length_of_mem ((hact_mem j).mpr hj1)
        have hget : actList[actList.idxOf j]'hlt_len = j := List.getElem_idxOf hlt_len
        by_contra hge; push Not at hge
        by_cases heq : idx.val = actList.idxOf j
        · have : actList[idx.val] = j := by simp [heq, hget]
          rw [this] at hjlt; exact lt_irrefl _ hjlt
        · have hord := hlt_mono (u := idx) (v := ⟨actList.idxOf j, hlt_len⟩)
            (show idx.val < actList.idxOf j by omega)
          dsimp only at hord; rw [hget] at hord; omega
      let src0 : (idx : Fin r') → Fin (proto.roundArity (actList[idx.val]'idx.isLt)) →
          Fin (proto.roundArity (actList[idx.val]'idx.isLt)) ⊕ Bool :=
        fun idx u =>
          let ws := proto.wireSource (actList[idx.val]'idx.isLt) u
          match ws with
          | ProtocolWireSource.prevBob j _ kw => .inr ((constBob0 j).2 kw)
          | _ => .inl u
      let proto' : AC0pCompressionProtocol n p :=
        { rounds := r'
          aliceBits := fun idx => proto.aliceBits (actList[idx.val]'idx.isLt)
          bobBits := fun _ => flatBobLen
          roundArity := fun idx => proto.roundArity (actList[idx.val]'idx.isLt)
          wireSource := fun idx u =>
            let ws := proto.wireSource (actList[idx.val]'idx.isLt) u
            match ws with
            | ProtocolWireSource.inputBit v => .inputBit v
            | ProtocolWireSource.prevAlice j hj kw =>
                have hj1 : 1 ≤ proto.aliceBits j :=
                  Nat.pos_of_ne_zero fun hz => Fin.elim0 (hz ▸ kw)
                have hpos_lt : actList.idxOf j < idx.val := hbefore_active idx j hj1 hj
                have hget : actList[actList.idxOf j]'(lt_trans hpos_lt idx.isLt) = j :=
                  List.getElem_idxOf (lt_trans hpos_lt idx.isLt)
                .prevAlice ⟨actList.idxOf j, lt_trans hpos_lt idx.isLt⟩ hpos_lt (hget.symm ▸ kw)
            | ProtocolWireSource.prevBob j _ kw =>
                if h0 : idx.val = 0 then
                  .inputBit ⟨0, hn_pos⟩
                else
                  have hp : idx.val - 1 < idx.val := by omega
                  .prevBob ⟨idx.val - 1, lt_trans hp idx.isLt⟩ hp (eqvBob ⟨j, kw⟩)
          aliceCircuits := fun idx k =>
            if idx.val = 0 then
              remapCircuitInputs (proto.aliceCircuits (actList[idx.val]'idx.isLt) k) (src0 idx)
            else
              proto.aliceCircuits (actList[idx.val]'idx.isLt) k
          bobStrategy := fun idx aPrefix =>
            packBob (liftTranscript (fun u =>
              if hle : u.val ≤ idx.val then aPrefix u hle else fun _ => false))
          accept := fun w' => proto.accept (liftTranscript (fun idx => (w' idx).1)) }
      have hno_empty : proto'.HasNoEmptyAliceRounds := hpos_ge1
      have hcost_le : proto'.cost ≤ proto.cost := by
        let emb : Fin r' ↪ Fin proto.rounds :=
          ⟨fun idx => actList[idx.val],
           fun a b h => Fin.ext ((List.Nodup.getElem_inj_iff hact_nodup).mp h)⟩
        calc proto'.cost = ∑ idx : Fin r', proto.aliceBits (emb idx) := rfl
          _ = ∑ i ∈ Finset.univ.map emb, proto.aliceBits i := (Finset.sum_map _ emb _).symm
          _ ≤ ∑ i ∈ Finset.univ, proto.aliceBits i :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hdepth_le : proto'.maxDepth ≤ proto.maxDepth := by
        apply Finset.sup_le; intro idx _; apply Finset.sup_le; intro k _
        dsimp only [proto']; split_ifs
        · rw [(remapCircuitInputs_spec _ _).2]
          exact ((proto.circuit_le_max (actList[idx.val])).2 k).1
        · exact ((proto.circuit_le_max (actList[idx.val])).2 k).1
      have hsize_le : proto'.maxSize ≤ 2 * proto.maxArity + proto.maxSize := by
        apply Finset.sup_le; intro idx _; apply Finset.sup_le; intro k _
        have har := (proto.circuit_le_max (actList[idx.val])).1
        have hsk := ((proto.circuit_le_max (actList[idx.val])).2 k).2
        dsimp only [proto']; split_ifs
        · rw [remapCircuitInputs_size]; omega
        · omega
      have harity_le : proto'.maxArity ≤ proto.maxArity := by
        apply Finset.sup_le; intro idx _
        exact (proto.circuit_le_max (actList[idx.val])).1
      refine ⟨proto', hno_empty, hcost_le, rounds_le_cost_of_noEmptyAliceRounds proto' hno_empty,
        hdepth_le, hsize_le, harity_le, fun x => ?_⟩
      let aStar : ∀ idx : Fin r', Cube (proto.aliceBits (actList[idx.val])) :=
        fun idx => (proto.transcript x (actList[idx.val])).1
      have hlift_alice : ∀ (a' : ∀ idx : Fin r', Cube (proto.aliceBits (actList[idx.val])))
          (B : Nat),
          (∀ idx : Fin r', (actList[idx.val]).val ≤ B → a' idx = aStar idx) →
          ∀ j : Fin proto.rounds, j.val ≤ B →
            liftAlice a' j = (proto.transcript x j).1 ∧
            (liftTranscript a' j).2 = (proto.transcript x j).2 := by
        intro a' B hpref j hjB
        have hal : ∀ u : Fin proto.rounds, u.val ≤ B →
            liftAlice a' u = (proto.transcript x u).1 := by
          intro u huB; dsimp only [liftAlice]
          split_ifs with hu1
          · let pos := actList.idxOf u
            have hlt : pos < r' := List.idxOf_lt_length_of_mem ((hact_mem u).mpr hu1)
            have hget : actList[pos]'hlt = u := List.getElem_idxOf hlt
            have hpos_B : (actList[pos]'hlt).val ≤ B := hget ▸ huB
            rw [hpref ⟨pos, hlt⟩ hpos_B]
            dsimp only [aStar]
            have hcast : ∀ (v₁ v₂ : Fin proto.rounds) (hv : v₁ = v₂),
                hv ▸ (proto.transcript x v₁).1 = (proto.transcript x v₂).1 := by
              rintro _ _ rfl; rfl
            exact hcast (actList[pos]'hlt) u hget
          · funext kw; exact Fin.elim0 ⟨kw.val, by omega⟩
        refine ⟨hal j hjB, ?_⟩
        dsimp only [liftTranscript]
        rw [(proto.transcript_consistent_unique x).2.1 j]
        congr 1; funext u hu; exact hal u (hu.trans hjB)
      let wStar : proto'.Transcript :=
        fun idx => (aStar idx, proto'.bobStrategy idx (fun u _ => aStar u))
      have hwB : proto'.IsBobConsistent wStar := fun _ => rfl
      have hwA : proto'.IsAliceConsistent x wStar := by
        intro idx k
        have horig := (proto.transcript_consistent_unique x).1 (actList[idx.val]'idx.isLt) k
        change (proto.transcript x (actList[idx.val]'idx.isLt)).1 k = _
        rw [horig]; dsimp only [proto']
        by_cases h0 : idx.val = 0
        · simp only [h0, ↓reduceIte, (remapCircuitInputs_spec _ _).1]
          congr 1; funext u
          dsimp only [evalInputSrc, src0, AC0pCompressionProtocol.evalRoundInput, proto']
          cases hws : proto.wireSource (actList[idx.val]'idx.isLt) u with
          | inputBit v => simp [hws]
          | prevAlice j hj kw =>
            have hj1 : 1 ≤ proto.aliceBits j :=
              Nat.pos_of_ne_zero fun hz => Fin.elim0 (hz ▸ kw)
            exact absurd (hbefore_active idx j hj1 hj) (by omega)
          | prevBob j hj kw =>
            dsimp only
            have hconst := (hlift_alice (fun _ _ => false) ((actList[idx.val]'idx.isLt).val - 1)
              (fun v hv => by
                by_cases hv0 : v.val = 0
                · have hveq : v = idx := Fin.ext (by omega)
                  subst hveq; omega
                · have hord := hlt_mono (u := idx) (v := v) (by omega)
                  omega)
              j (by omega)).2
            exact congrFun hconst.symm kw
        · simp only [h0, ↓reduceIte]; congr 1; funext u
          dsimp only [AC0pCompressionProtocol.evalRoundInput, proto']
          cases hws : proto.wireSource (actList[idx.val]'idx.isLt) u with
          | inputBit v => rfl
          | prevAlice j hj kw =>
            dsimp only [wStar, aStar]
            have hj1 : 1 ≤ proto.aliceBits j :=
              Nat.pos_of_ne_zero fun hz => Fin.elim0 (hz ▸ kw)
            have hpos_lt : actList.idxOf j < idx.val := hbefore_active idx j hj1 hj
            have hget : actList[actList.idxOf j]'(lt_trans hpos_lt idx.isLt) = j :=
              List.getElem_idxOf (lt_trans hpos_lt idx.isLt)
            have hcast : ∀ (v₁ v₂ : Fin proto.rounds) (hv : v₁ = v₂)
                (kw' : Fin (proto.aliceBits v₂)),
                (proto.transcript x v₁).1 (hv.symm ▸ kw') = (proto.transcript x v₂).1 kw' := by
              rintro _ _ rfl _; rfl
            exact (hcast _ j hget kw).symm
          | prevBob j hj kw =>
            dsimp only; simp only [h0, ↓reduceDIte]
            dsimp only [wStar, proto', packBob]
            rw [Equiv.symm_apply_apply]
            have hprev := (hlift_alice
              (fun v => if hle : v.val ≤ idx.val - 1 then aStar v else fun _ => false)
              ((actList[idx.val]'idx.isLt).val - 1)
              (fun v hv => by
                have hv_le : v.val ≤ idx.val - 1 := by
                  by_contra hgt; push Not at hgt
                  by_cases hveq : v.val = idx.val
                  · have : v = idx := Fin.ext hveq
                    subst this; omega
                  · have hord := hlt_mono (u := idx) (v := v) (by omega)
                    omega
                simp [hv_le])
              j (by omega)).2
            exact (congrFun hprev kw).symm
      have hw_eq : wStar = proto'.transcript x :=
        (proto'.transcript_consistent_unique x).2.2 wStar hwA hwB
      dsimp only [AC0pCompressionProtocol.eval]
      rw [← hw_eq]; dsimp only [proto', wStar]
      congr 1; funext j
      have hfull := hlift_alice aStar proto.rounds (fun _ _ => rfl) j (le_of_lt j.isLt)
      exact Prod.ext hfull.1 hfull.2

/-- Reconstructs the unique Bob-consistent transcript determined by an Alice message sequence `a`. -/
def bobConsistentOfAlice {n p : Nat} (proto : AC0pCompressionProtocol n p)
    (a : ∀ i : Fin proto.rounds, Cube (proto.aliceBits i)) : proto.Transcript :=
  fun i => (a i, proto.bobStrategy i (fun j _ => a j))

/-- **Repaired `Proposition 3.5` (`os15_prop_3_5_repaired`, `[OS15-E2]`):**
Every deterministic `AC⁰[p]`-compression protocol `proto` on `n`-bit inputs admits a
pairwise-disjoint family `C : Fin T → AC0pDagCircuit n p` of `T ≤ 2^(proto.cost)` circuits whose
disjunction computes `proto.eval` identically, with each circuit of depth `≤ proto.maxDepth + 1`
and size `proto.cost * (max 1 (2 * proto.maxArity + proto.maxSize) + 1) + 1`. -/
theorem os15_prop_3_5_repaired {n p : Nat} (proto : AC0pCompressionProtocol n p) :
    let G := max 1 (2 * proto.maxArity + proto.maxSize)
    ∃ (T : Nat) (C : Fin T → AC0pDagCircuit n p),
      T ≤ 2 ^ proto.cost ∧
      PairwiseDisjointCircuits C ∧
      (∀ idx : Fin T, (C idx).depth ≤ proto.maxDepth + 1) ∧
      (∀ idx : Fin T, (C idx).size = proto.cost * (G + 1) + 1) ∧
      (∀ x : Cube n, disjointOrEval C x = proto.eval x) := by
  classical
  intro G
  have hG_pos : 1 ≤ G := le_max_left 1 _
  let AliceSpace := ∀ i : Fin proto.rounds, Cube (proto.aliceBits i)
  let accFinset : Finset AliceSpace :=
    Finset.univ.filter (fun a => proto.accept (bobConsistentOfAlice proto a) = true)
  let accList : List AliceSpace := accFinset.toList
  let T : Nat := accList.length
  let eqvBit : (Σ i : Fin proto.rounds, Fin (proto.aliceBits i)) ≃ Fin proto.cost :=
    Fintype.equivFinOfCardEq (by simp [AC0pCompressionProtocol.cost, Fintype.card_sigma])
  let srcOf : proto.Transcript → (i : Fin proto.rounds) → Fin (proto.roundArity i) → Fin n ⊕ Bool :=
    fun w i u =>
      match proto.wireSource i u with
      | .inputBit v => .inl v
      | .prevAlice j _ kw => .inr ((w j).1 kw)
      | .prevBob j _ kw => .inr ((w j).2 kw)
  let bitCircuit : proto.Transcript → Fin proto.cost → AC0pDagCircuit n p :=
    fun w b =>
      let ik := eqvBit.symm b
      remapCircuitInputs (proto.aliceCircuits ik.1 ik.2) (srcOf w ik.1)
  have hbit_size : ∀ (w : proto.Transcript) (b : Fin proto.cost),
      (bitCircuit w b).numGates ≤ G := by
    intro w b; dsimp only [bitCircuit, G]
    have hsz : (remapCircuitInputs (proto.aliceCircuits (eqvBit.symm b).1 (eqvBit.symm b).2)
        (srcOf w (eqvBit.symm b).1)).size =
        2 * proto.roundArity (eqvBit.symm b).1 +
          (proto.aliceCircuits (eqvBit.symm b).1 (eqvBit.symm b).2).size :=
      remapCircuitInputs_size _ _
    have har := (proto.circuit_le_max (eqvBit.symm b).1).1
    have hcs := ((proto.circuit_le_max (eqvBit.symm b).1).2 (eqvBit.symm b).2).2
    change (remapCircuitInputs _ _).size ≤ _
    omega
  have hbit_depth : ∀ (w : proto.Transcript) (b : Fin proto.cost),
      (bitCircuit w b).depth ≤ proto.maxDepth := by
    intro w b; dsimp only [bitCircuit]
    rw [(remapCircuitInputs_spec _ _).2]
    exact ((proto.circuit_le_max (eqvBit.symm b).1).2 (eqvBit.symm b).2).1
  let circuitOf : AliceSpace → AC0pDagCircuit n p :=
    fun a =>
      let w := bobConsistentOfAlice proto a
      andAllCircuits hG_pos (bitCircuit w) (hbit_size w)
        (fun b => (w (eqvBit.symm b).1).1 (eqvBit.symm b).2)
  have hcircuitOf_spec : ∀ (a : AliceSpace) (x : Cube n),
      (circuitOf a).size = proto.cost * (G + 1) + 1 ∧
      (circuitOf a).depth ≤ proto.maxDepth + 1 ∧
      ((circuitOf a).eval x = true ↔ bobConsistentOfAlice proto a = proto.transcript x) := by
    intro a x
    let w := bobConsistentOfAlice proto a
    obtain ⟨hsz, hdep, hev⟩ := andAllCircuits_spec hG_pos (bitCircuit w) (hbit_size w)
      (hbit_depth w) (fun b => (w (eqvBit.symm b).1).1 (eqvBit.symm b).2)
    refine ⟨hsz, hdep, ?_⟩
    rw [hev x, decide_eq_true_eq]
    have hbob_w : proto.IsBobConsistent w := fun _ => rfl
    have heval_src : ∀ i : Fin proto.rounds,
        evalInputSrc (srcOf w i) x = proto.evalRoundInput i x w := by
      intro i; funext u
      dsimp only [evalInputSrc, srcOf, AC0pCompressionProtocol.evalRoundInput]
      cases proto.wireSource i u <;> rfl
    constructor
    · intro hall
      apply (proto.transcript_consistent_unique x).2.2 w _ hbob_w
      intro i k
      have hb := hall (eqvBit ⟨i, k⟩)
      dsimp only [bitCircuit] at hb
      rw [Equiv.symm_apply_apply, (remapCircuitInputs_spec _ _).1, heval_src i] at hb
      exact hb.symm
    · intro hweq b
      have hweq' : w = proto.transcript x := hweq
      dsimp only [bitCircuit]
      rw [(remapCircuitInputs_spec _ _).1, heval_src, hweq']
      exact ((proto.transcript_consistent_unique x).1 (eqvBit.symm b).1 (eqvBit.symm b).2).symm
  let C : Fin T → AC0pDagCircuit n p := fun idx => circuitOf (accList[idx.val])
  have hT_le : T ≤ 2 ^ proto.cost := by
    have h1 : T = accFinset.card := Finset.length_toList accFinset
    have h2 : accFinset.card ≤ Fintype.card AliceSpace := Finset.card_le_univ _
    have h3 : Fintype.card AliceSpace = 2 ^ proto.cost := by
      dsimp only [AliceSpace, Cube, AC0pCompressionProtocol.cost]
      simp [Fintype.card_pi, Finset.prod_pow_eq_pow_sum]
    omega
  refine ⟨T, C, hT_le, ?_, fun idx => (hcircuitOf_spec _ (fun _ => false)).2.1,
    fun idx => (hcircuitOf_spec _ (fun _ => false)).1, fun x => ?_⟩
  · intro idx₁ idx₂ hne x ⟨h1, h2⟩
    have he1 := (hcircuitOf_spec (accList[idx₁.val]) x).2.2.mp h1
    have he2 := (hcircuitOf_spec (accList[idx₂.val]) x).2.2.mp h2
    have ha_eq : accList[idx₁.val] = accList[idx₂.val] := by
      funext i
      have := congrFun (he1.trans he2.symm) i
      exact congrArg Prod.fst this
    have hnodup : accList.Nodup := Finset.nodup_toList accFinset
    exact hne (Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp ha_eq))
  · unfold disjointOrEval
    by_cases hacc : proto.eval x = true
    · let aX : AliceSpace := fun i => (proto.transcript x i).1
      have hwX : bobConsistentOfAlice proto aX = proto.transcript x := by
        funext i; exact Prod.ext rfl ((proto.transcript_consistent_unique x).2.1 i).symm
      have hmem_fin : aX ∈ accFinset := by
        simp only [accFinset, Finset.mem_filter, Finset.mem_univ, true_and, hwX]
        exact hacc
      have hmem_list : aX ∈ accList := Finset.mem_toList.mpr hmem_fin
      let pos := accList.idxOf aX
      have hlt : pos < T := List.idxOf_lt_length_of_mem hmem_list
      have hget : accList[pos]'hlt = aX := List.getElem_idxOf hlt
      rw [hacc]
      apply decide_eq_true
      refine ⟨⟨pos, hlt⟩, ?_⟩
      dsimp only [C]
      rw [hget]
      exact (hcircuitOf_spec aX x).2.2.mpr hwX
    · have hfalse : proto.eval x = false := Bool.eq_false_iff.mpr hacc
      rw [hfalse]
      apply decide_eq_false
      rintro ⟨idx, htrue⟩
      have heq := (hcircuitOf_spec (accList[idx.val]) x).2.2.mp htrue
      have hmem : accList[idx.val] ∈ accFinset :=
        Finset.mem_toList.mp (List.getElem_mem idx.isLt)
      simp only [accFinset, Finset.mem_filter, Finset.mem_univ, true_and, heq] at hmem
      exact hacc hmem

/-- Normalized `Proposition 3.5` combining `normalizeEmptyRounds_exists`
(`proto'.HasNoEmptyAliceRounds` and `proto'.rounds ≤ proto'.cost ≤ proto.cost`) with
`os15_prop_3_5_repaired`. -/
theorem os15_prop_3_5_normalized {n p : Nat} (proto : AC0pCompressionProtocol n p) :
    ∃ (proto' : AC0pCompressionProtocol n p) (T : Nat) (C : Fin T → AC0pDagCircuit n p),
      proto'.HasNoEmptyAliceRounds ∧
      proto'.rounds ≤ proto'.cost ∧
      proto'.cost ≤ proto.cost ∧
      proto'.maxDepth ≤ proto.maxDepth ∧
      T ≤ 2 ^ proto'.cost ∧
      PairwiseDisjointCircuits C ∧
      (∀ idx : Fin T, (C idx).depth ≤ proto.maxDepth + 1) ∧
      (∀ idx : Fin T, (C idx).size ≤
        proto'.cost * (max 1 (4 * proto.maxArity + proto.maxSize) + 1) + 1) ∧
      (∀ x : Cube n, disjointOrEval C x = proto.eval x) := by
  obtain ⟨proto', hne, hc, hr, hd, hs, har, hev⟩ := normalizeEmptyRounds_exists proto
  obtain ⟨T, C, hT, hdisj, hCd, hCs, hCor⟩ := os15_prop_3_5_repaired proto'
  refine ⟨proto', T, C, hne, hr, hc, hd, hT, hdisj,
    fun idx => (hCd idx).trans (Nat.add_le_add_right hd 1), fun idx => ?_,
    fun x => (hCor x).trans (hev x)⟩
  rw [hCs idx]
  have hG_le : max 1 (2 * proto'.maxArity + proto'.maxSize) ≤
      max 1 (4 * proto.maxArity + proto.maxSize) :=
    max_le_max (le_refl 1) (by omega)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left proto'.cost (Nat.add_le_add_right hG_le 1)) 1

/-! ## Section 2: Zero-Depth Bob Unary Padding `Proposition 3.2` (`[OS15-E3]`) -/

/-- A Boolean function `f : Cube n → Bool` is symmetric if its value depends only on `|x|_1`. -/
def IsSymmetricBool {n : Nat} (f : Cube n → Bool) : Prop :=
  ∃ g : Nat → Bool, ∀ x : Cube n, f x = g (hammingWeight x)

/-- `modQZeroBool q n` is a symmetric Boolean function (`[|x|_1 ≡ 0 (mod q)]`). -/
theorem modQZeroBool_isSymmetric (q n : Nat) : IsSymmetricBool (modQZeroBool q n) :=
  ⟨fun w => decide (w % q = 0), fun _ => rfl⟩

/-- Bob's unary padding vector `1^(n - m) 0^m : Cube n` (`true` on coordinates `< n - m`). -/
def unaryPadVec (n m : Nat) : Cube n :=
  fun i => decide (i.val < n - m)

/-- Hamming weight of `unaryPadVec n m` is `n - m` whenever `m ≤ n`. -/
theorem hammingWeight_unaryPadVec {n m : Nat} (hm : m ≤ n) :
    hammingWeight (unaryPadVec n m) = n - m := by
  let f : Fin (n - m) ↪ Fin n :=
    ⟨fun j => ⟨j.val, by omega⟩, fun a b h => by cases a; cases b; cases h; rfl⟩
  have hset : Finset.univ.filter (fun i : Fin n => unaryPadVec n m i = true) =
      Finset.univ.map f := by
    ext i; simp only [unaryPadVec, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Finset.mem_map, f]
    exact ⟨fun h => ⟨⟨i.val, h⟩, rfl⟩, fun ⟨j, hj⟩ => by subst hj; exact j.isLt⟩
  unfold hammingWeight
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Concatenates `x, y : Cube n` into `joinCube2n x y : Cube (2 * n)`. -/
def joinCube2n {n : Nat} (x y : Cube n) : Cube (2 * n) :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else y ⟨i.val - n, by omega⟩

/-- Hamming weight of `joinCube2n x y` equals `hammingWeight x + hammingWeight y`. -/
theorem hammingWeight_joinCube2n {n : Nat} (x y : Cube n) :
    hammingWeight (joinCube2n x y) = hammingWeight x + hammingWeight y := by
  unfold hammingWeight
  let embL : Fin n ↪ Fin (2 * n) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun a b h => by cases a; cases b; cases h; rfl⟩
  let embR : Fin n ↪ Fin (2 * n) :=
    ⟨fun i => ⟨n + i.val, by omega⟩, fun a b h => by
      have hv := congrArg (Fin.val : Fin (2 * n) → Nat) h
      dsimp only at hv; exact Fin.ext (by omega)⟩
  let sL := (Finset.univ.filter (fun i : Fin n => x i = true)).map embL
  let sR := (Finset.univ.filter (fun i : Fin n => y i = true)).map embR
  have hdisj : Disjoint sL sR := by
    rw [Finset.disjoint_left]; intro u huL huR
    simp only [sL, sR, Finset.mem_map, embL, embR] at huL huR
    rcases huL with ⟨a, _, ha⟩; rcases huR with ⟨b, _, hb⟩
    have h1 : a.val = u.val := congrArg Fin.val ha
    have h2 : n + b.val = u.val := congrArg Fin.val hb
    have := a.isLt; omega
  have heq : Finset.univ.filter (fun u : Fin (2 * n) => joinCube2n x y u = true) = sL ∪ sR := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      sL, sR, Finset.mem_map, embL, embR]
    by_cases hlt : u.val < n
    · simp only [joinCube2n, hlt, ↓reduceDIte]
      exact ⟨fun hx => Or.inl ⟨⟨u.val, hlt⟩, hx, rfl⟩,
             fun h => h.elim (fun ⟨a, ha, hau⟩ => by
               have hv : a.val = u.val := congrArg Fin.val hau
               have : a = ⟨u.val, hlt⟩ := Fin.ext hv; rwa [← this])
               (fun ⟨b, _, hbu⟩ => by
                 have hv : n + b.val = u.val := congrArg Fin.val hbu; omega)⟩
    · simp only [joinCube2n, hlt, ↓reduceDIte]
      exact ⟨fun hy => Or.inr ⟨⟨u.val - n, by have := u.isLt; omega⟩, hy,
               Fin.ext (by change n + (u.val - n) = u.val; omega)⟩,
             fun h => h.elim (fun ⟨a, _, hau⟩ => by
               have hv : a.val = u.val := congrArg Fin.val hau; have := a.isLt; omega)
               (fun ⟨b, hb, hbu⟩ => by
                 have hv : n + b.val = u.val := congrArg Fin.val hbu
                 have : b = ⟨u.val - n, by have := u.isLt; omega⟩ :=
                   Fin.ext (by change b.val = u.val - n; omega)
                 rwa [← this])⟩
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

/-- **`Maj_{2n}` Threshold Identity (`majBool_append_unaryPadVec`):**
For every `m ≤ n` and `x : Cube n`, `Maj_{2n}(x ++ 1^(n - m) 0^m) = decide (m ≤ |x|_1)`. -/
theorem majBool_append_unaryPadVec {n m : Nat} (hm : m ≤ n) (x : Cube n) :
    majBool (2 * n) (joinCube2n x (unaryPadVec n m)) = decide (m ≤ hammingWeight x) := by
  dsimp only [majBool]
  rw [hammingWeight_joinCube2n, hammingWeight_unaryPadVec hm]
  apply decide_eq_decide.mpr; omega

/-- Binary-search interval `(lo, hi)` over `0 .. n` after `t` threshold answers `ans 0 .. ans (t-1)`. -/
def bsearchBounds (n : Nat) (ans : Nat → Bool) : Nat → Nat × Nat
  | 0 => (0, n)
  | t + 1 =>
      let b := bsearchBounds n ans t
      let mid := (b.1 + b.2 + 1) / 2
      if ans t then (mid, b.2) else (b.1, mid - 1)

/-- Query threshold `m_t = ⌈(lo_t + hi_t) / 2⌉` asked at binary-search stage `t`. -/
def bsearchQuery (n : Nat) (ans : Nat → Bool) (t : Nat) : Nat :=
  let b := bsearchBounds n ans t
  (b.1 + b.2 + 1) / 2

/-- Recovered Hamming weight `lo_K` after `K = ⌈log₂(n + 1)⌉` binary-search queries. -/
def bsearchWeight (n : Nat) (ans : Nat → Bool) : Nat :=
  (bsearchBounds n ans (Nat.clog 2 (n + 1))).1

/-- Prefix invariant of `bsearchBounds`: if stages `0 .. T - 1` receive accurate `[m_t ≤ w]`
answers for `w ≤ n`, then for every `t ≤ T`, `lo_t ≤ w ≤ hi_t ≤ n`, `m_t ≤ n`, and
`(hi_t - lo_t) * 2^t ≤ n`. -/
theorem bsearchBounds_prefix_inv {n w : Nat} (hw : w ≤ n) (ans : Nat → Bool) (T : Nat)
    (hans : ∀ t < T, ans t = decide (bsearchQuery n ans t ≤ w)) :
    ∀ t ≤ T,
      let b := bsearchBounds n ans t
      b.1 ≤ w ∧ w ≤ b.2 ∧ b.2 ≤ n ∧ bsearchQuery n ans t ≤ n ∧ (b.2 - b.1) * 2 ^ t ≤ n := by
  induction T with
  | zero =>
    intro t ht
    have ht0 : t = 0 := by omega
    subst ht0
    dsimp only [bsearchBounds, bsearchQuery]
    exact ⟨Nat.zero_le w, hw, le_refl n, by omega, by simp⟩
  | succ T ih =>
    have ihT := ih (fun t ht => hans t (Nat.lt_succ_of_lt ht))
    intro t ht
    by_cases hlt : t ≤ T
    · exact ihT t hlt
    · have hteq : t = T + 1 := by omega
      subst hteq
      obtain ⟨hlo, hhi, hhin, hmid_n, hspan⟩ := ihT T (le_refl T)
      have hansT := hans T (Nat.lt_succ_self T)
      have hb_next : bsearchBounds n ans (T + 1) =
          if decide (bsearchQuery n ans T ≤ w) then
            (bsearchQuery n ans T, (bsearchBounds n ans T).2)
          else
            ((bsearchBounds n ans T).1, bsearchQuery n ans T - 1) := by
        change (let b := bsearchBounds n ans T; let mid := (b.1 + b.2 + 1) / 2;
          if ans T then (mid, b.2) else (b.1, mid - 1)) = _
        rw [hansT]; rfl
      have hq_next : bsearchQuery n ans (T + 1) =
          ((bsearchBounds n ans (T + 1)).1 + (bsearchBounds n ans (T + 1)).2 + 1) / 2 := rfl
      rw [hq_next, hb_next]
      by_cases hmw : bsearchQuery n ans T ≤ w
      · simp only [decide_eq_true hmw, ↓reduceIte]
        have hhalf : 2 * ((bsearchBounds n ans T).2 - bsearchQuery n ans T) ≤
            (bsearchBounds n ans T).2 - (bsearchBounds n ans T).1 := by
          dsimp only [bsearchQuery]; omega
        refine ⟨hmw, hhi, hhin, by omega, ?_⟩
        calc ((bsearchBounds n ans T).2 - bsearchQuery n ans T) * 2 ^ (T + 1)
            = (2 * ((bsearchBounds n ans T).2 - bsearchQuery n ans T)) * 2 ^ T := by
                rw [pow_succ]; ring
          _ ≤ ((bsearchBounds n ans T).2 - (bsearchBounds n ans T).1) * 2 ^ T :=
                Nat.mul_le_mul_right (2 ^ T) hhalf
          _ ≤ n := hspan
      · simp only [decide_eq_false hmw, Bool.false_eq_true, ↓reduceIte]
        have h1 : 1 ≤ bsearchQuery n ans T := by
          dsimp only [bsearchQuery] at hmw ⊢; omega
        have hhalf : 2 * ((bsearchQuery n ans T - 1) - (bsearchBounds n ans T).1) ≤
            (bsearchBounds n ans T).2 - (bsearchBounds n ans T).1 := by
          dsimp only [bsearchQuery] at hmw ⊢; omega
        refine ⟨hlo, by omega, by omega, by omega, ?_⟩
        calc ((bsearchQuery n ans T - 1) - (bsearchBounds n ans T).1) * 2 ^ (T + 1)
            = (2 * ((bsearchQuery n ans T - 1) - (bsearchBounds n ans T).1)) * 2 ^ T := by
                rw [pow_succ]; ring
          _ ≤ ((bsearchBounds n ans T).2 - (bsearchBounds n ans T).1) * 2 ^ T :=
                Nat.mul_le_mul_right (2 ^ T) hhalf
          _ ≤ n := hspan

/-- After `K = ⌈log₂(n + 1)⌉` accurate threshold answers, `bsearchWeight n ans = w`. -/
theorem bsearchWeight_spec {n w : Nat} (hw : w ≤ n) (ans : Nat → Bool)
    (hans : ∀ t < Nat.clog 2 (n + 1), ans t = decide (bsearchQuery n ans t ≤ w)) :
    bsearchWeight n ans = w := by
  let K := Nat.clog 2 (n + 1)
  obtain ⟨hlo, hhi, _, _, hspan⟩ := bsearchBounds_prefix_inv hw ans K hans K (le_refl K)
  have hpow : n + 1 ≤ 2 ^ K := Nat.le_pow_clog (by decide : 1 < 2) (n + 1)
  have hdiff0 : (bsearchBounds n ans K).2 - (bsearchBounds n ans K).1 = 0 := by
    by_contra hpos
    have h1 : 1 * 2 ^ K ≤ ((bsearchBounds n ans K).2 - (bsearchBounds n ans K).1) * 2 ^ K :=
      Nat.mul_le_mul_right (2 ^ K) (Nat.pos_of_ne_zero hpos)
    omega
  change (bsearchBounds n ans K).1 = w
  omega

/-- Canonical binary-search interval `(lo_t^*, hi_t^*)` under true comparisons against `w`. -/
def bsearchTrueBounds (n w : Nat) : Nat → Nat × Nat
  | 0 => (0, n)
  | t + 1 =>
      let b := bsearchTrueBounds n w t
      let mid := (b.1 + b.2 + 1) / 2
      if decide (mid ≤ w) then (mid, b.2) else (b.1, mid - 1)

/-- Canonical query threshold `m_t^*(w)` asked at stage `t` on an input of weight `w`. -/
def bsearchTrueQuery (n w t : Nat) : Nat :=
  let b := bsearchTrueBounds n w t
  (b.1 + b.2 + 1) / 2

private theorem bsearchBounds_eq_true_of_prefix {n w : Nat} (ans : Nat → Bool) (T : Nat)
    (h : ∀ t < T, ans t = decide (bsearchQuery n ans t ≤ w)) :
    ∀ t ≤ T, bsearchBounds n ans t = bsearchTrueBounds n w t := by
  induction T with
  | zero =>
    intro t ht; have h0 : t = 0 := by omega
    subst h0; rfl
  | succ T ih =>
    have ihT := ih (fun t ht => h t (Nat.lt_succ_of_lt ht))
    intro t ht
    by_cases hle : t ≤ T
    · exact ihT t hle
    · have hteq : t = T + 1 := by omega
      subst hteq
      have hT := ihT T (le_refl T)
      have hansT := h T (Nat.lt_succ_self T)
      change (let b := bsearchBounds n ans T; let mid := (b.1 + b.2 + 1) / 2;
        if ans T then (mid, b.2) else (b.1, mid - 1)) =
        (let b := bsearchTrueBounds n w T; let mid := (b.1 + b.2 + 1) / 2;
        if decide (mid ≤ w) then (mid, b.2) else (b.1, mid - 1))
      rw [hansT]; simp only [bsearchQuery, hT]

/-- For every `w ≤ n` and every `t`, `bsearchTrueQuery n w t ≤ n`. -/
theorem bsearchTrueQuery_le {n w : Nat} (hw : w ≤ n) (t : Nat) :
    bsearchTrueQuery n w t ≤ n := by
  let ans0 : Nat → Bool := fun s => decide (bsearchTrueQuery n w s ≤ w)
  have heq : ∀ s ≤ t, bsearchBounds n ans0 s = bsearchTrueBounds n w s := by
    induction t with
    | zero =>
      intro s hs; have h0 : s = 0 := by omega
      subst h0; rfl
    | succ k ih =>
      intro s hs
      by_cases hle : s ≤ k
      · exact ih s hle
      · have hseq : s = k + 1 := by omega
        subst hseq
        have hk := ih k (le_refl k)
        change (let b := bsearchBounds n ans0 k; let mid := (b.1 + b.2 + 1) / 2;
          if ans0 k then (mid, b.2) else (b.1, mid - 1)) = _
        rw [hk]; rfl
  have hinv := bsearchBounds_prefix_inv hw ans0 t
    (fun s hs => by
      apply decide_eq_decide.mpr
      dsimp only [bsearchQuery, bsearchTrueQuery]
      rw [heq s (le_of_lt hs)]) t (le_refl t)
  have hq : bsearchQuery n ans0 t = bsearchTrueQuery n w t := by
    dsimp only [bsearchQuery, bsearchTrueQuery]; rw [heq t (le_refl t)]
  rw [← hq]; exact hinv.2.2.2.1

private def bobUnaryPadProtocolCore {n p : Nat} (hn_pos : 1 ≤ n)
    (proto₂ : AC0pCompressionProtocol (2 * n) p) (hr_pos : 1 ≤ proto₂.rounds)
    (fWeight : Nat → Bool) : AC0pCompressionProtocol n p :=
  let K := Nat.clog 2 (n + 1)
  let r := proto₂.rounds
  let m₀ : Nat := bsearchQuery n (fun _ => false) 0
  let stOf : Fin (K * r) → Fin K :=
    fun idx => ⟨idx.val / r, (Nat.div_lt_iff_lt_mul hr_pos).mpr idx.isLt⟩
  let srOf : Fin (K * r) → Fin r :=
    fun idx => ⟨idx.val % r, Nat.mod_lt idx.val hr_pos⟩
  let mkIdx : Fin K → Fin r → Fin (K * r) :=
    fun st sr => ⟨st.val * r + sr.val, by
      calc st.val * r + sr.val
          < st.val * r + r := Nat.add_lt_add_left sr.isLt _
        _ = (st.val + 1) * r := by ring
        _ ≤ K * r := Nat.mul_le_mul_right r st.isLt⟩
  have hsr_mk : ∀ (st : Fin K) (sr : Fin r), srOf (mkIdx st sr) = sr := fun st sr => by
    apply Fin.ext; dsimp only [srOf, mkIdx]
    rw [Nat.mul_comm st.val r, Nat.mul_add_mod, Nat.mod_eq_of_lt sr.isLt]
  let stageAnsFromAlice : (∀ idx : Fin (K * r), Cube (proto₂.aliceBits (srOf idx))) →
      Nat → Bool :=
    fun aAll t =>
      if ht : t < K then
        let aStage : ∀ j : Fin r, Cube (proto₂.aliceBits j) :=
          fun j => hsr_mk ⟨t, ht⟩ j ▸ aAll (mkIdx ⟨t, ht⟩ j)
        proto₂.accept (bobConsistentOfAlice proto₂ aStage)
      else
        false
  { rounds := K * r
    aliceBits := fun idx => proto₂.aliceBits (srOf idx)
    bobBits := fun idx => n + proto₂.bobBits (srOf idx)
    roundArity := fun idx => proto₂.roundArity (srOf idx)
    wireSource := fun idx u =>
      let ws := proto₂.wireSource (srOf idx) u
      match ws with
      | ProtocolWireSource.inputBit v =>
          if hv : v.val < n then
            .inputBit ⟨v.val, hv⟩
          else if hst0 : (stOf idx).val = 0 then
            .inputBit ⟨0, hn_pos⟩
          else
            let prevEnd : Fin (K * r) :=
              mkIdx ⟨(stOf idx).val - 1, by have := (stOf idx).isLt; omega⟩ ⟨r - 1, by omega⟩
            have hprev_lt : prevEnd.val < idx.val := by
              have hdm := Nat.div_add_mod idx.val r
              rw [Nat.mul_comm] at hdm
              have h1 : ((stOf idx).val - 1) * r + (r - 1) < (stOf idx).val * r := by
                calc ((stOf idx).val - 1) * r + (r - 1)
                    < ((stOf idx).val - 1) * r + r := by omega
                  _ = ((stOf idx).val - 1 + 1) * r := by ring
                  _ = (stOf idx).val * r := by rw [Nat.sub_add_cancel (by omega)]
              change ((stOf idx).val - 1) * r + (r - 1) < idx.val
              rw [← hdm]
              exact lt_of_lt_of_le h1 (Nat.le_add_right _ _)
            .prevBob prevEnd hprev_lt ⟨v.val - n, by
              have := v.isLt; omega⟩
      | ProtocolWireSource.prevAlice j hj kw =>
          let pIdx : Fin (K * r) := mkIdx (stOf idx) j
          have hp_lt : pIdx.val < idx.val := by
            have hdm := Nat.div_add_mod idx.val r
            rw [Nat.mul_comm] at hdm
            change (stOf idx).val * r + j.val < idx.val
            rw [← hdm]; exact Nat.add_lt_add_left hj _
          .prevAlice pIdx hp_lt ((hsr_mk (stOf idx) j).symm ▸ kw)
      | ProtocolWireSource.prevBob j hj kw =>
          let pIdx : Fin (K * r) := mkIdx (stOf idx) j
          have hp_lt : pIdx.val < idx.val := by
            have hdm := Nat.div_add_mod idx.val r
            rw [Nat.mul_comm] at hdm
            change (stOf idx).val * r + j.val < idx.val
            rw [← hdm]; exact Nat.add_lt_add_left hj _
          .prevBob pIdx hp_lt ⟨n + ((hsr_mk (stOf idx) j).symm ▸ kw).val, by
            have hlt_kw := ((hsr_mk (stOf idx) j).symm ▸ kw).isLt
            dsimp only [pIdx]; omega⟩
    aliceCircuits := fun idx k =>
      if (stOf idx).val = 0 then
        remapCircuitInputs (proto₂.aliceCircuits (srOf idx) k) (fun u =>
          let ws := proto₂.wireSource (srOf idx) u
          match ws with
          | ProtocolWireSource.inputBit v =>
              if v.val < n then .inl u
              else .inr (unaryPadVec n m₀ ⟨v.val - n, by have := v.isLt; omega⟩)
          | _ => .inl u)
      else
        proto₂.aliceCircuits (srOf idx) k
    bobStrategy := fun idx aPref =>
      let aExt : ∀ u : Fin (K * r), Cube (proto₂.aliceBits (srOf u)) :=
        fun u => if hle : u.val ≤ idx.val then aPref u hle else fun _ => false
      let mNext : Nat := bsearchQuery n (stageAnsFromAlice aExt) ((stOf idx).val + 1)
      let aStagePref : (j : Fin r) → j.val ≤ (srOf idx).val → Cube (proto₂.aliceBits j) :=
        fun j hj =>
          have hmk_le : (mkIdx (stOf idx) j).val ≤ idx.val := by
            have hdm := Nat.div_add_mod idx.val r
            rw [Nat.mul_comm] at hdm
            change (stOf idx).val * r + j.val ≤ idx.val
            rw [← hdm]; exact Nat.add_le_add_left hj _
          hsr_mk (stOf idx) j ▸ aPref (mkIdx (stOf idx) j) hmk_le
      let bSub : Cube (proto₂.bobBits (srOf idx)) := proto₂.bobStrategy (srOf idx) aStagePref
      fun bit =>
        if hbit : bit.val < n then
          unaryPadVec n mNext ⟨bit.val, hbit⟩
        else
          bSub ⟨bit.val - n, by have := bit.isLt; omega⟩
    accept := fun w =>
      fWeight (bsearchWeight n (stageAnsFromAlice (fun idx => (w idx).1))) }

/-- **Zero-Depth Bob Unary-Padding Protocol Construction (`bobUnaryPadProtocol`, `[OS15-E3]`):**
Simulates `K = ⌈log₂(n + 1)⌉` adaptive binary-search queries to
`proto₂ : AC0pCompressionProtocol (2 * n) p` to compute `x ↦ fWeight (hammingWeight x)` on `Cube n`
with **zero** circuit-depth overhead (`maxDepth ≤ proto₂.maxDepth`). -/
def bobUnaryPadProtocol {n p : Nat} (proto₂ : AC0pCompressionProtocol (2 * n) p)
    (fWeight : Nat → Bool) : AC0pCompressionProtocol n p :=
  if hr0 : proto₂.rounds = 0 then
    let constAns : Bool := proto₂.accept (fun i => Fin.elim0 (hr0 ▸ i))
    { rounds := 0, aliceBits := Fin.elim0, bobBits := Fin.elim0, roundArity := Fin.elim0
      wireSource := fun i => Fin.elim0 i
      aliceCircuits := fun i => Fin.elim0 i
      bobStrategy := fun i => Fin.elim0 i
      accept := fun _ => fWeight (bsearchWeight n (fun _ => constAns)) }
  else if hn0 : n = 0 then
    { rounds := 0, aliceBits := Fin.elim0, bobBits := Fin.elim0, roundArity := Fin.elim0
      wireSource := fun i => Fin.elim0 i
      aliceCircuits := fun i => Fin.elim0 i
      bobStrategy := fun i => Fin.elim0 i
      accept := fun _ => fWeight 0 }
  else
    bobUnaryPadProtocolCore (Nat.pos_of_ne_zero hn0) proto₂ (Nat.pos_of_ne_zero hr0) fWeight

/-- Complexity parameters of `bobUnaryPadProtocol`: cost `≤ ⌈log₂(n + 1)⌉ * proto₂.cost`, rounds
`≤ ⌈log₂(n + 1)⌉ * proto₂.rounds`, **zero** depth increase (`maxDepth ≤ proto₂.maxDepth`), size
`≤ 2 * proto₂.maxArity + proto₂.maxSize`, and arity `≤ proto₂.maxArity`. -/
theorem bobUnaryPadProtocol_params {n p : Nat} (proto₂ : AC0pCompressionProtocol (2 * n) p)
    (fWeight : Nat → Bool) :
    let proto := bobUnaryPadProtocol proto₂ fWeight
    proto.cost ≤ Nat.clog 2 (n + 1) * proto₂.cost ∧
    proto.rounds ≤ Nat.clog 2 (n + 1) * proto₂.rounds ∧
    proto.maxDepth ≤ proto₂.maxDepth ∧
    proto.maxSize ≤ 2 * proto₂.maxArity + proto₂.maxSize ∧
    proto.maxArity ≤ proto₂.maxArity := by
  intro proto
  dsimp only [proto, bobUnaryPadProtocol]
  split_ifs with hr0 hn0
  · simp [AC0pCompressionProtocol.cost, AC0pCompressionProtocol.maxDepth,
      AC0pCompressionProtocol.maxSize, AC0pCompressionProtocol.maxArity]
  · simp [AC0pCompressionProtocol.cost, AC0pCompressionProtocol.maxDepth,
      AC0pCompressionProtocol.maxSize, AC0pCompressionProtocol.maxArity]
  · have hr_pos : 1 ≤ proto₂.rounds := Nat.pos_of_ne_zero hr0
    let K := Nat.clog 2 (n + 1)
    let r := proto₂.rounds
    dsimp only [bobUnaryPadProtocolCore]
    have hcost : (∑ idx : Fin (K * r), proto₂.aliceBits ⟨idx.val % r, Nat.mod_lt _ hr_pos⟩) =
        K * proto₂.cost := by
      let eqvProd : Fin K × Fin r ≃ Fin (K * r) :=
        { toFun := fun ⟨st, sr⟩ => ⟨st.val * r + sr.val, by
            calc st.val * r + sr.val
                < st.val * r + r := Nat.add_lt_add_left sr.isLt _
              _ = (st.val + 1) * r := by ring
              _ ≤ K * r := Nat.mul_le_mul_right r st.isLt⟩
          invFun := fun idx =>
            (⟨idx.val / r, (Nat.div_lt_iff_lt_mul hr_pos).mpr idx.isLt⟩,
             ⟨idx.val % r, Nat.mod_lt idx.val hr_pos⟩)
          left_inv := fun ⟨st, sr⟩ => by
            apply Prod.ext
            · apply Fin.ext; dsimp only
              rw [Nat.mul_comm st.val r, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt sr.isLt,
                Nat.add_zero]
            · apply Fin.ext; dsimp only
              rw [Nat.mul_comm st.val r, Nat.mul_add_mod, Nat.mod_eq_of_lt sr.isLt]
          right_inv := fun idx => Fin.ext (by
            dsimp only; rw [Nat.mul_comm]; exact Nat.div_add_mod idx.val r) }
      rw [← Equiv.sum_comp eqvProd]
      have hmod : ∀ q : Fin K × Fin r,
          (⟨(eqvProd q).val % r, Nat.mod_lt _ hr_pos⟩ : Fin r) = q.2 := fun ⟨st, sr⟩ => by
        apply Fin.ext
        change (st.val * r + sr.val) % r = sr.val
        rw [Nat.mul_comm st.val r, Nat.mul_add_mod, Nat.mod_eq_of_lt sr.isLt]
      simp only [hmod, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, AC0pCompressionProtocol.cost]
      rfl
    refine ⟨le_of_eq hcost, le_refl _, ?_, ?_, ?_⟩
    · apply Finset.sup_le; intro idx _; apply Finset.sup_le; intro k _
      dsimp only; split_ifs
      · rw [(remapCircuitInputs_spec _ _).2]
        exact ((proto₂.circuit_le_max _).2 k).1
      · exact ((proto₂.circuit_le_max _).2 k).1
    · apply Finset.sup_le; intro idx _; apply Finset.sup_le; intro k _
      have har := (proto₂.circuit_le_max ⟨idx.val % proto₂.rounds, Nat.mod_lt _ hr_pos⟩).1
      have hsz := ((proto₂.circuit_le_max ⟨idx.val % proto₂.rounds, Nat.mod_lt _ hr_pos⟩).2 k).2
      dsimp only; split_ifs
      · rw [remapCircuitInputs_size]; omega
      · omega
    · apply Finset.sup_le; intro idx _
      exact (proto₂.circuit_le_max _).1

/-- **Pointwise Query-Correctness Lemma (`bobUnaryPadProtocol_eval_of_queries_correct`):**
If `proto₂` answers all `K = ⌈log₂(n + 1)⌉` canonical padded queries
`joinCube2n x (unaryPadVec n (bsearchTrueQuery n |x|_1 t))` with `decide (m_t^* ≤ |x|_1)`, then
`(bobUnaryPadProtocol proto₂ fWeight).eval x = fWeight (hammingWeight x)`. -/
theorem bobUnaryPadProtocol_eval_of_queries_correct {n p : Nat}
    (proto₂ : AC0pCompressionProtocol (2 * n) p) (fWeight : Nat → Bool) (x : Cube n)
    (hqueries : ∀ t < Nat.clog 2 (n + 1),
      proto₂.eval (joinCube2n x (unaryPadVec n (bsearchTrueQuery n (hammingWeight x) t))) =
        decide (bsearchTrueQuery n (hammingWeight x) t ≤ hammingWeight x)) :
    (bobUnaryPadProtocol proto₂ fWeight).eval x = fWeight (hammingWeight x) := by
  let K := Nat.clog 2 (n + 1)
  let r := proto₂.rounds
  have hw_le : hammingWeight x ≤ n := hammingWeight_le x
  unfold bobUnaryPadProtocol
  split_ifs with hr0 hn0
  · let emptyTr : proto₂.Transcript := fun i => Fin.elim0 (hr0 ▸ i)
    have htr_eq : ∀ y : Cube (2 * n), proto₂.transcript y = emptyTr := fun y =>
      funext fun i => Fin.elim0 (hr0 ▸ i)
    have hconst : ∀ t < K,
        proto₂.accept emptyTr =
          decide (bsearchTrueQuery n (hammingWeight x) t ≤ hammingWeight x) := by
      intro t ht
      have hq := hqueries t ht
      dsimp only [AC0pCompressionProtocol.eval] at hq
      rwa [htr_eq] at hq
    let cAns : Nat → Bool := fun _ => proto₂.accept emptyTr
    have hcAns_true : ∀ T ≤ K, ∀ t < T,
        cAns t = decide (bsearchQuery n cAns t ≤ hammingWeight x) := by
      intro T hTK
      induction T with
      | zero => intro t ht; omega
      | succ s ih =>
        intro t ht
        have ihs := ih (le_of_lt hTK)
        by_cases hlt : t < s
        · exact ihs t hlt
        · have hteq : t = s := by omega
          subst hteq
          have hb_eq := bsearchBounds_eq_true_of_prefix cAns t ihs t (le_refl t)
          have hq_eq : bsearchQuery n cAns t = bsearchTrueQuery n (hammingWeight x) t := by
            dsimp only [bsearchQuery, bsearchTrueQuery]; rw [hb_eq]
          rw [hq_eq]; exact hconst t hTK
    dsimp only [AC0pCompressionProtocol.eval]
    rw [bsearchWeight_spec hw_le cAns (hcAns_true K (le_refl K))]
  · subst hn0
    have hw0 : hammingWeight x = 0 := by have := hammingWeight_le x; omega
    rw [hw0]; rfl
  · have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let P := bobUnaryPadProtocolCore hn_pos proto₂ hr_pos fWeight
    change P.eval x = fWeight (hammingWeight x)
    let stOf : Fin (K * r) → Fin K :=
      fun idx => ⟨idx.val / r, (Nat.div_lt_iff_lt_mul hr_pos).mpr idx.isLt⟩
    let srOf : Fin (K * r) → Fin r :=
      fun idx => ⟨idx.val % r, Nat.mod_lt idx.val hr_pos⟩
    let mkIdx : Fin K → Fin r → Fin (K * r) :=
      fun st sr => ⟨st.val * r + sr.val, by
        calc st.val * r + sr.val
            < st.val * r + r := Nat.add_lt_add_left sr.isLt _
          _ = (st.val + 1) * r := by ring
          _ ≤ K * r := Nat.mul_le_mul_right r st.isLt⟩
    have hsr_mk : ∀ (st : Fin K) (sr : Fin r), srOf (mkIdx st sr) = sr := fun st sr => by
      apply Fin.ext; dsimp only [srOf, mkIdx]
      rw [Nat.mul_comm st.val r, Nat.mul_add_mod, Nat.mod_eq_of_lt sr.isLt]
    have hst_mk : ∀ (st : Fin K) (sr : Fin r), stOf (mkIdx st sr) = st := fun st sr => by
      apply Fin.ext; dsimp only [stOf, mkIdx]
      rw [Nat.mul_comm st.val r, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt sr.isLt, Nat.add_zero]
    let yTrue : Fin K → Cube (2 * n) :=
      fun st => joinCube2n x (unaryPadVec n (bsearchTrueQuery n (hammingWeight x) st.val))
    let trStage : (st : Fin K) → proto₂.Transcript := fun st => proto₂.transcript (yTrue st)
    let aStar : ∀ idx : Fin (K * r), Cube (proto₂.aliceBits (srOf idx)) :=
      fun idx => (trStage (stOf idx) (srOf idx)).1
    let stageAns : (∀ idx : Fin (K * r), Cube (proto₂.aliceBits (srOf idx))) → Nat → Bool :=
      fun aAll t =>
        if ht : t < K then
          let aStage : ∀ j : Fin r, Cube (proto₂.aliceBits j) :=
            fun j => hsr_mk ⟨t, ht⟩ j ▸ aAll (mkIdx ⟨t, ht⟩ j)
          proto₂.accept (bobConsistentOfAlice proto₂ aStage)
        else
          false
    have hstageAns_prefix : ∀ (aAll : ∀ idx : Fin (K * r), Cube (proto₂.aliceBits (srOf idx)))
        (S : Nat), S ≤ K →
        (∀ idx : Fin (K * r), (stOf idx).val < S → aAll idx = aStar idx) →
        (∀ t < S, stageAns aAll t =
          decide (bsearchQuery n (stageAns aAll) t ≤ hammingWeight x)) ∧
        (∀ t ≤ S, bsearchQuery n (stageAns aAll) t =
          bsearchTrueQuery n (hammingWeight x) t) := by
      intro aAll S hSK hpref
      induction S with
      | zero =>
        refine ⟨fun t ht => by omega, fun t ht => ?_⟩
        have ht0 : t = 0 := by omega
        subst ht0; rfl
      | succ s ih =>
        obtain ⟨ih_ans, ih_q⟩ := ih (le_of_lt hSK)
          (fun idx hlt => hpref idx (Nat.lt_succ_of_lt hlt))
        have hans_s : stageAns aAll s =
            decide (bsearchQuery n (stageAns aAll) s ≤ hammingWeight x) := by
          have hsK : s < K := hSK
          dsimp only [stageAns]; simp only [hsK, ↓reduceDIte]
          have haStage : (fun j : Fin r => hsr_mk ⟨s, hsK⟩ j ▸ aAll (mkIdx ⟨s, hsK⟩ j)) =
              fun j => (trStage ⟨s, hsK⟩ j).1 := by
            funext j
            have hp := hpref (mkIdx ⟨s, hsK⟩ j) (by rw [hst_mk]; exact Nat.lt_succ_self s)
            rw [hp]; dsimp only [aStar]
            rw [hst_mk ⟨s, hsK⟩ j]
            have hcast : ∀ (u : Fin r) (hu : u = j),
                hu ▸ (trStage ⟨s, hsK⟩ u).1 = (trStage ⟨s, hsK⟩ j).1 := by
              rintro _ rfl; rfl
            exact hcast _ (hsr_mk ⟨s, hsK⟩ j)
          rw [haStage]
          have hbob_eq : bobConsistentOfAlice proto₂ (fun j => (trStage ⟨s, hsK⟩ j).1) =
              proto₂.transcript (yTrue ⟨s, hsK⟩) := by
            funext j
            exact Prod.ext rfl ((proto₂.transcript_consistent_unique (yTrue ⟨s, hsK⟩)).2.1 j).symm
          rw [hbob_eq, ih_q s (le_refl s)]
          exact hqueries s hsK
        have hall_ans : ∀ t < s + 1,
            stageAns aAll t = decide (bsearchQuery n (stageAns aAll) t ≤ hammingWeight x) := by
          intro t ht
          by_cases hlt : t < s
          · exact ih_ans t hlt
          · have hteq : t = s := by omega
            subst hteq; exact hans_s
        refine ⟨hall_ans, fun t ht => ?_⟩
        have hb_eq := bsearchBounds_eq_true_of_prefix (stageAns aAll) (s + 1) hall_ans t ht
        dsimp only [bsearchQuery, bsearchTrueQuery]; rw [hb_eq]
    let wStar : P.Transcript := fun idx => (aStar idx, P.bobStrategy idx (fun u _ => aStar u))
    have hwB : P.IsBobConsistent wStar := fun _ => rfl
    have hwStar_bob_sub : ∀ (st : Fin K) (j : Fin r) (kw : Fin (proto₂.bobBits j)),
        (wStar (mkIdx st j)).2 ⟨n + ((hsr_mk st j).symm ▸ kw).val, by
          have := ((hsr_mk st j).symm ▸ kw).isLt
          dsimp only [P, bobUnaryPadProtocolCore, srOf, r] at this ⊢; omega⟩ =
          (trStage st j).2 kw := by
      intro st j kw
      dsimp only [wStar, P, bobUnaryPadProtocolCore]
      have hnn : ¬ (n + ((hsr_mk st j).symm ▸ kw).val < n) := by omega
      simp only [hnn, ↓reduceDIte, Nat.add_sub_cancel_left]
      have hcast_bob : ∀ (sr0 : Fin proto₂.rounds) (hsr0 : sr0 = j)
          (aPref0 : (u : Fin proto₂.rounds) → u.val ≤ sr0.val → Cube (proto₂.aliceBits u))
          (ha0 : ∀ (u : Fin proto₂.rounds) (hu : u.val ≤ sr0.val),
            aPref0 u hu = (trStage st u).1)
          (hkw : ((hsr0.symm ▸ kw)).val < proto₂.bobBits sr0),
          proto₂.bobStrategy sr0 aPref0 ⟨((hsr0.symm ▸ kw)).val, hkw⟩ =
            (trStage st j).2 kw := by
        rintro sr0 rfl aPref0 ha0 hkw
        rw [(proto₂.transcript_consistent_unique (yTrue st)).2.1 _]
        congr 1; funext u hu; exact ha0 u hu
      refine hcast_bob (srOf (mkIdx st j)) (hsr_mk st j) _ (fun u hu => ?_) _
      dsimp only [aStar]
      change hsr_mk (stOf (mkIdx st j)) u ▸
        (trStage (stOf (mkIdx (stOf (mkIdx st j)) u))
          (srOf (mkIdx (stOf (mkIdx st j)) u))).1 = (trStage st u).1
      rw [hst_mk st j, hst_mk st u]
      have hcast_al : ∀ (u' : Fin r) (hu' : u' = u),
          hu' ▸ (trStage st u').1 = (trStage st u).1 := by rintro _ rfl; rfl
      exact hcast_al _ (hsr_mk st u)
    have hwStar_bob_pad : ∀ (st : Fin K) (hst_pos : 1 ≤ st.val) (bit : Fin n),
        (wStar (mkIdx ⟨st.val - 1, by have := st.isLt; omega⟩ ⟨r - 1, by omega⟩)).2
          ⟨bit.val, by have := bit.isLt; dsimp [P, bobUnaryPadProtocolCore]; omega⟩ =
          unaryPadVec n (bsearchTrueQuery n (hammingWeight x) st.val) bit := by
      intro st hst_pos bit
      let endIdx := mkIdx ⟨st.val - 1, by have := st.isLt; omega⟩ ⟨r - 1, by omega⟩
      dsimp only [wStar, P, bobUnaryPadProtocolCore]
      simp only [bit.isLt, ↓reduceDIte]
      have hst_end : (stOf endIdx).val + 1 = st.val := by
        have := congrArg Fin.val (hst_mk ⟨st.val - 1, by have := st.isLt; omega⟩ ⟨r - 1, by omega⟩)
        dsimp only [endIdx] at this ⊢; omega
      let aExt : ∀ u : Fin (K * r), Cube (proto₂.aliceBits (srOf u)) :=
        fun u => if u.val ≤ endIdx.val then aStar u else fun _ => false
      have hpref_end : ∀ u : Fin (K * r), (stOf u).val < st.val → aExt u = aStar u := by
        intro u hu_lt
        have hu_le : u.val ≤ endIdx.val := by
          have hdm := Nat.div_add_mod u.val r
          rw [Nat.mul_comm] at hdm
          have hsr_u : u.val % r < r := Nat.mod_lt u.val hr_pos
          have h1 : (stOf u).val * r + (u.val % r) ≤ (st.val - 1) * r + (r - 1) := by
            have hle_st : (stOf u).val ≤ st.val - 1 := by omega
            have hmul : (stOf u).val * r ≤ (st.val - 1) * r := Nat.mul_le_mul_right r hle_st
            omega
          change u.val ≤ (st.val - 1) * r + (r - 1)
          rw [← hdm]; exact h1
        dsimp only [aExt]; simp only [hu_le, ↓reduceIte]
      have hq_eq := (hstageAns_prefix aExt st.val (le_of_lt st.isLt) hpref_end).2
        ((stOf endIdx).val + 1) (by omega)
      change unaryPadVec n (bsearchQuery n (stageAns aExt) ((stOf endIdx).val + 1)) bit = _
      rw [hq_eq, hst_end]
    have hwA : P.IsAliceConsistent x wStar := by
      dsimp only [AC0pCompressionProtocol.IsAliceConsistent, P, bobUnaryPadProtocolCore]
      intro idx k
      have horig := (proto₂.transcript_consistent_unique (yTrue (stOf idx))).1 (srOf idx) k
      dsimp only [wStar, aStar]
      rw [horig]
      by_cases hst0 : (stOf idx).val = 0
      · have hdiv0 : idx.val / proto₂.rounds = 0 := hst0
        simp only [hdiv0, ↓reduceIte, (remapCircuitInputs_spec _ _).1]
        congr 1; funext u
        dsimp only [evalInputSrc, AC0pCompressionProtocol.evalRoundInput,
          bobUnaryPadProtocolCore]
        cases hws : proto₂.wireSource ⟨idx.val % proto₂.rounds, Nat.mod_lt idx.val hr_pos⟩ u with
        | inputBit v =>
          dsimp only [yTrue, joinCube2n]
          by_cases hv : v.val < n
          · simp [hws, hv]
          · simp only [hv, ↓reduceIte, ↓reduceDIte]
            rw [hst0]; rfl
        | prevAlice j hj kw =>
          simp only [hws]
          change (trStage (stOf idx) j).1 kw =
            (trStage (stOf (mkIdx (stOf idx) j)) (srOf (mkIdx (stOf idx) j))).1
              ((hsr_mk (stOf idx) j).symm ▸ kw)
          rw [hst_mk (stOf idx) j]
          have hcast : ∀ (u' : Fin r) (hu' : u' = j),
              (trStage (stOf idx) u').1 (hu'.symm ▸ kw) = (trStage (stOf idx) j).1 kw := by
            rintro _ rfl; rfl
          exact (hcast _ (hsr_mk (stOf idx) j)).symm
        | prevBob j hj kw =>
          simp only [hws]
          exact (hwStar_bob_sub (stOf idx) j kw).symm
      · have hdiv0 : ¬ (idx.val / proto₂.rounds = 0) := hst0
        simp only [hdiv0, ↓reduceIte]; congr 1; funext u
        dsimp only [AC0pCompressionProtocol.evalRoundInput, bobUnaryPadProtocolCore]
        cases hws : proto₂.wireSource ⟨idx.val % proto₂.rounds, Nat.mod_lt idx.val hr_pos⟩ u with
        | inputBit v =>
          dsimp only [yTrue, joinCube2n]
          by_cases hv : v.val < n
          · simp [hv]
          · simp only [hv, ↓reduceDIte, hdiv0]
            exact (hwStar_bob_pad (stOf idx) (by omega) ⟨v.val - n, by have := v.isLt; omega⟩).symm
        | prevAlice j hj kw =>
          change (trStage (stOf idx) j).1 kw =
            (trStage (stOf (mkIdx (stOf idx) j)) (srOf (mkIdx (stOf idx) j))).1
              ((hsr_mk (stOf idx) j).symm ▸ kw)
          rw [hst_mk (stOf idx) j]
          have hcast : ∀ (u' : Fin r) (hu' : u' = j),
              (trStage (stOf idx) u').1 (hu'.symm ▸ kw) = (trStage (stOf idx) j).1 kw := by
            rintro _ rfl; rfl
          exact (hcast _ (hsr_mk (stOf idx) j)).symm
        | prevBob j hj kw =>
          exact (hwStar_bob_sub (stOf idx) j kw).symm
    have hw_eq : wStar = P.transcript x :=
      (P.transcript_consistent_unique x).2.2 wStar hwA hwB
    dsimp only [AC0pCompressionProtocol.eval]
    rw [← hw_eq]
    have hans_all := (hstageAns_prefix aStar K (le_refl K) (fun _ _ => rfl)).1
    change fWeight (bsearchWeight n (stageAns aStar)) = fWeight (hammingWeight x)
    rw [bsearchWeight_spec hw_le (stageAns aStar) hans_all]

/-- **Repaired `Proposition 3.2` (`os15_prop_3_2_zero_depth_bob_padding`, `[OS15-E3]`):**
If `Maj_{2n}` has a deterministic `AC⁰[p]`-compression protocol `proto₂`, then every symmetric
Boolean function `f : Cube n → Bool` has a deterministic `AC⁰[p]`-compression protocol `proto`
computing `f` exactly with `proto.cost ≤ ⌈log₂(n + 1)⌉ * proto₂.cost`,
`proto.rounds ≤ ⌈log₂(n + 1)⌉ * proto₂.rounds`, **zero** depth increase
(`proto.maxDepth ≤ proto₂.maxDepth`), `proto.maxSize ≤ 2 * proto₂.maxArity + proto₂.maxSize`,
and `proto.maxArity ≤ proto₂.maxArity`. -/
theorem os15_prop_3_2_zero_depth_bob_padding {n p : Nat}
    (proto₂ : AC0pCompressionProtocol (2 * n) p)
    (hmaj : ∀ y : Cube (2 * n), proto₂.eval y = majBool (2 * n) y)
    {f : Cube n → Bool} (hsym : IsSymmetricBool f) :
    ∃ proto : AC0pCompressionProtocol n p,
      proto.cost ≤ Nat.clog 2 (n + 1) * proto₂.cost ∧
      proto.rounds ≤ Nat.clog 2 (n + 1) * proto₂.rounds ∧
      proto.maxDepth ≤ proto₂.maxDepth ∧
      proto.maxSize ≤ 2 * proto₂.maxArity + proto₂.maxSize ∧
      proto.maxArity ≤ proto₂.maxArity ∧
      (∀ x : Cube n, proto.eval x = f x) := by
  rcases hsym with ⟨fWeight, hf⟩
  refine ⟨bobUnaryPadProtocol proto₂ fWeight, ?_⟩
  obtain ⟨hc, hr, hd, hs, ha⟩ := bobUnaryPadProtocol_params proto₂ fWeight
  refine ⟨hc, hr, hd, hs, ha, fun x => ?_⟩
  rw [hf x]
  apply bobUnaryPadProtocol_eval_of_queries_correct proto₂ fWeight x
  intro t _
  rw [hmaj]
  exact majBool_append_unaryPadVec (bsearchTrueQuery_le (hammingWeight_le x) t) x

/-- Appends a single `true` bit to `y : Cube (2 * n)` to form `appendTrue2n y : Cube (2 * n + 1)`. -/
def appendTrue2n {n : Nat} (y : Cube (2 * n)) : Cube (2 * n + 1) :=
  fun i => if h : i.val < 2 * n then y ⟨i.val, h⟩ else true

/-- `Maj_{2n+1}(appendTrue2n y) = Maj_{2n}(y)` for every `n` and `y : Cube (2 * n)`. -/
theorem majBool_appendTrue2n {n : Nat} (y : Cube (2 * n)) :
    majBool (2 * n + 1) (appendTrue2n y) = majBool (2 * n) y := by
  have hwt : hammingWeight (appendTrue2n y) = hammingWeight y + 1 := by
    dsimp only [hammingWeight]
    let emb : Fin (2 * n) ↪ Fin (2 * n + 1) :=
      ⟨fun i => ⟨i.val, by omega⟩, fun a b h => by cases a; cases b; cases h; rfl⟩
    let last : Fin (2 * n + 1) := ⟨2 * n, by omega⟩
    have hnot_mem : last ∉ (Finset.univ.filter (fun i : Fin (2 * n) => y i = true)).map emb := by
      simp only [Finset.mem_map, emb, last]; rintro ⟨a, _, ha⟩
      have hv : a.val = 2 * n := congrArg Fin.val ha
      have := a.isLt; omega
    have heq : Finset.univ.filter (fun u : Fin (2 * n + 1) => appendTrue2n y u = true) =
        insert last ((Finset.univ.filter (fun i : Fin (2 * n) => y i = true)).map emb) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_map, emb, last]
      by_cases hlt : u.val < 2 * n
      · simp only [appendTrue2n, hlt, ↓reduceDIte]
        have hne : u ≠ ⟨2 * n, by omega⟩ := fun h => by
          have hv : u.val = 2 * n := congrArg Fin.val h; omega
        simp only [hne, false_or]
        exact ⟨fun hy => ⟨⟨u.val, hlt⟩, hy, rfl⟩,
               fun ⟨a, ha, hau⟩ => by
                 have hv : a.val = u.val := congrArg Fin.val hau
                 have : a = ⟨u.val, hlt⟩ := Fin.ext hv; rwa [← this]⟩
      · have hequ : u = ⟨2 * n, by have := u.isLt; omega⟩ :=
          Fin.ext (by change u.val = 2 * n; have := u.isLt; omega)
        simp [appendTrue2n, hequ]
    rw [heq, Finset.card_insert_of_notMem hnot_mem, Finset.card_map]
  dsimp only [majBool]; rw [hwt]; apply decide_eq_decide.mpr; omega

private def maj_even_from_odd_core {n p : Nat} (hn_pos : 1 ≤ n)
    (protoOdd : AC0pCompressionProtocol (2 * n + 1) p) : AC0pCompressionProtocol (2 * n) p where
  rounds := protoOdd.rounds
  aliceBits := protoOdd.aliceBits
  bobBits := protoOdd.bobBits
  roundArity := protoOdd.roundArity
  wireSource := fun i u =>
    let ws := protoOdd.wireSource i u
    match ws with
    | ProtocolWireSource.inputBit v =>
        if hv : v.val < 2 * n then .inputBit ⟨v.val, hv⟩ else .inputBit ⟨0, by omega⟩
    | ProtocolWireSource.prevAlice j hj kw => .prevAlice j hj kw
    | ProtocolWireSource.prevBob j hj kw => .prevBob j hj kw
  aliceCircuits := fun i k =>
    remapCircuitInputs (protoOdd.aliceCircuits i k) (fun u =>
      let ws := protoOdd.wireSource i u
      match ws with
      | ProtocolWireSource.inputBit v => if v.val < 2 * n then .inl u else .inr true
      | _ => .inl u)
  bobStrategy := protoOdd.bobStrategy
  accept := protoOdd.accept

/-- Restricts a protocol `protoOdd : AC0pCompressionProtocol (2 * n + 1) p` to `Cube (2 * n)` by
fixing input coordinate `2 * n` to `true` via `remapCircuitInputs` (`0` depth increase). -/
def maj_even_from_odd_protocol {n p : Nat}
    (protoOdd : AC0pCompressionProtocol (2 * n + 1) p) : AC0pCompressionProtocol (2 * n) p :=
  if hn0 : n = 0 then
    { rounds := 0, aliceBits := Fin.elim0, bobBits := Fin.elim0, roundArity := Fin.elim0
      wireSource := fun i => Fin.elim0 i
      aliceCircuits := fun i => Fin.elim0 i
      bobStrategy := fun i => Fin.elim0 i
      accept := fun _ =>
        protoOdd.eval (appendTrue2n (fun i => Fin.elim0 ⟨i.val, by have := i.isLt; omega⟩)) }
  else
    maj_even_from_odd_core (Nat.pos_of_ne_zero hn0) protoOdd

/-- Specification of `maj_even_from_odd_protocol`: preserves `cost`, `maxDepth`, and `maxArity`,
bounds `maxSize ≤ 2 * protoOdd.maxArity + protoOdd.maxSize`, and evaluates `protoOdd.eval (appendTrue2n y)`. -/
theorem maj_even_from_odd_protocol_spec {n p : Nat}
    (protoOdd : AC0pCompressionProtocol (2 * n + 1) p) :
    let proto := maj_even_from_odd_protocol protoOdd
    proto.cost ≤ protoOdd.cost ∧
    proto.maxDepth ≤ protoOdd.maxDepth ∧
    proto.maxSize ≤ 2 * protoOdd.maxArity + protoOdd.maxSize ∧
    proto.maxArity ≤ protoOdd.maxArity ∧
    (∀ y : Cube (2 * n), proto.eval y = protoOdd.eval (appendTrue2n y)) := by
  intro proto
  dsimp only [proto, maj_even_from_odd_protocol]
  split_ifs with hn0
  · subst hn0
    refine ⟨by simp [AC0pCompressionProtocol.cost], by simp [AC0pCompressionProtocol.maxDepth],
      by simp [AC0pCompressionProtocol.maxSize], by simp [AC0pCompressionProtocol.maxArity],
      fun y => ?_⟩
    have hy : y = (fun i => Fin.elim0 ⟨i.val, by have := i.isLt; omega⟩) :=
      funext fun i => Fin.elim0 i
    subst hy; rfl
  · let Q := maj_even_from_odd_core (Nat.pos_of_ne_zero hn0) protoOdd
    refine ⟨le_refl _, ?_, ?_, le_refl _, fun y => ?_⟩
    · apply Finset.sup_le; intro i _; apply Finset.sup_le; intro k _
      dsimp only [maj_even_from_odd_core]; rw [(remapCircuitInputs_spec _ _).2]
      exact ((protoOdd.circuit_le_max i).2 k).1
    · apply Finset.sup_le; intro i _; apply Finset.sup_le; intro k _
      have har := (protoOdd.circuit_le_max i).1
      have hsz := ((protoOdd.circuit_le_max i).2 k).2
      dsimp only [maj_even_from_odd_core]; rw [remapCircuitInputs_size]; omega
    · change Q.eval y = protoOdd.eval (appendTrue2n y)
      let wOdd : Q.Transcript := protoOdd.transcript (appendTrue2n y)
      have hwB : Q.IsBobConsistent wOdd :=
        (protoOdd.transcript_consistent_unique (appendTrue2n y)).2.1
      have hwA : Q.IsAliceConsistent y wOdd := by
        dsimp only [AC0pCompressionProtocol.IsAliceConsistent, Q, maj_even_from_odd_core]
        intro i k
        have horig := (protoOdd.transcript_consistent_unique (appendTrue2n y)).1 i k
        rw [(remapCircuitInputs_spec _ _).1]
        refine horig.trans (congrArg (protoOdd.aliceCircuits i k).eval ?_)
        funext u
        dsimp only [evalInputSrc, AC0pCompressionProtocol.evalRoundInput,
          Q, maj_even_from_odd_core, appendTrue2n, wOdd]
        cases hws : protoOdd.wireSource i u with
        | inputBit v =>
          by_cases hv : v.val < 2 * n
          · simp [hws, hv]
          · simp [hv]
        | prevAlice j hj kw => simp [hws]
        | prevBob j hj kw => simp [hws]
      have htr_eq : wOdd = Q.transcript y :=
        (Q.transcript_consistent_unique y).2.2 wOdd hwA hwB
      dsimp only [AC0pCompressionProtocol.eval]
      rw [← htr_eq]; rfl

/-! ## Section 3: Randomized `AC⁰[p]`-Compression Games & `Theorems 1.1(i)/3.7(i)` and `1.3/3.8` -/

/-- Public-coin randomized two-party `AC⁰[p]`-compression game protocol on `n`-bit inputs,
represented as a finite non-empty equiprobable family of deterministic protocols. -/
structure RandomizedAC0pCompressionProtocol (n p : Nat) where
  -- Cardinality `R ≥ 1` of the finite public random seed space.
  numSeeds : Nat
  -- Non-emptiness of the random seed space.
  numSeeds_pos : 1 ≤ numSeeds
  -- Deterministic protocol executed under public random seed `s : Fin numSeeds`.
  runSeed : Fin numSeeds → AC0pCompressionProtocol n p

/-- Worst-case communication cost across all public random seeds. -/
def RandomizedAC0pCompressionProtocol.maxCost {n p : Nat}
    (rproto : RandomizedAC0pCompressionProtocol n p) : Nat :=
  Finset.univ.sup (fun s => (rproto.runSeed s).cost)

/-- Worst-case Alice circuit depth across all public random seeds. -/
def RandomizedAC0pCompressionProtocol.maxDepth {n p : Nat}
    (rproto : RandomizedAC0pCompressionProtocol n p) : Nat :=
  Finset.univ.sup (fun s => (rproto.runSeed s).maxDepth)

/-- Worst-case Alice circuit size across all public random seeds. -/
def RandomizedAC0pCompressionProtocol.maxSize {n p : Nat}
    (rproto : RandomizedAC0pCompressionProtocol n p) : Nat :=
  Finset.univ.sup (fun s => (rproto.runSeed s).maxSize)

/-- Worst-case round wire arity across all public random seeds. -/
def RandomizedAC0pCompressionProtocol.maxArity {n p : Nat}
    (rproto : RandomizedAC0pCompressionProtocol n p) : Nat :=
  Finset.univ.sup (fun s => (rproto.runSeed s).maxArity)

/-- Worst-case per-input error bound `ε`: for every `x : Cube n`, `rproto` errs on at most
`ε * numSeeds` random seeds. -/
def RandomizedAC0pCompressionProtocol.HasWorstCaseError {n p : Nat}
    (rproto : RandomizedAC0pCompressionProtocol n p) (f : Cube n → Bool) (ε : ℝ) : Prop :=
  ∀ x : Cube n,
    ((Finset.univ.filter (fun s : Fin rproto.numSeeds =>
      (rproto.runSeed s).eval x ≠ f x)).card : ℝ) ≤ ε * (rproto.numSeeds : ℝ)

private def padProtocolRounds {n p : Nat} (proto : AC0pCompressionProtocol n p)
    (R : Nat) (hR : proto.rounds ≤ R) : AC0pCompressionProtocol n p where
  rounds := R
  aliceBits := fun i => if h : i.val < proto.rounds then proto.aliceBits ⟨i.val, h⟩ else 0
  bobBits := fun i => if h : i.val < proto.rounds then proto.bobBits ⟨i.val, h⟩ else 0
  roundArity := fun i => if h : i.val < proto.rounds then proto.roundArity ⟨i.val, h⟩ else 0
  wireSource := fun i u =>
    if h : i.val < proto.rounds then
      have hu : u.val < proto.roundArity ⟨i.val, h⟩ := by
        have := u.isLt; simp only [h, ↓reduceDIte] at this; exact this
      let ws := proto.wireSource ⟨i.val, h⟩ ⟨u.val, hu⟩
      match ws with
      | ProtocolWireSource.inputBit v => .inputBit v
      | ProtocolWireSource.prevAlice j hj kw =>
          have hjR : j.val < R := lt_of_lt_of_le j.isLt hR
          have hj_lt : j.val < proto.rounds := j.isLt
          .prevAlice ⟨j.val, hjR⟩ hj ⟨kw.val, by simp only [hj_lt, ↓reduceDIte]; exact kw.isLt⟩
      | ProtocolWireSource.prevBob j hj kw =>
          have hjR : j.val < R := lt_of_lt_of_le j.isLt hR
          have hj_lt : j.val < proto.rounds := j.isLt
          .prevBob ⟨j.val, hjR⟩ hj ⟨kw.val, by simp only [hj_lt, ↓reduceDIte]; exact kw.isLt⟩
    else
      Fin.elim0 ⟨u.val, by have := u.isLt; simp only [h, ↓reduceDIte] at this; omega⟩
  aliceCircuits := fun i k =>
    if h : i.val < proto.rounds then
      have hk : k.val < proto.aliceBits ⟨i.val, h⟩ := by
        have := k.isLt; simp only [h, ↓reduceDIte] at this; exact this
      have har_eq : (if h' : i.val < proto.rounds then proto.roundArity ⟨i.val, h'⟩ else 0) =
          proto.roundArity ⟨i.val, h⟩ := by simp only [h, ↓reduceDIte]
      har_eq ▸ proto.aliceCircuits ⟨i.val, h⟩ ⟨k.val, hk⟩
    else
      Fin.elim0 ⟨k.val, by have := k.isLt; simp only [h, ↓reduceDIte] at this; omega⟩
  bobStrategy := fun i aPref =>
    if h : i.val < proto.rounds then
      have hb_eq : (if h' : i.val < proto.rounds then proto.bobBits ⟨i.val, h'⟩ else 0) =
          proto.bobBits ⟨i.val, h⟩ := by simp only [h, ↓reduceDIte]
      hb_eq ▸ proto.bobStrategy ⟨i.val, h⟩ (fun j hj =>
        have hjR : j.val < R := lt_of_lt_of_le j.isLt hR
        have hj_lt : j.val < proto.rounds := j.isLt
        have ha_eq : (if h' : j.val < proto.rounds then proto.aliceBits ⟨j.val, h'⟩ else 0) =
            proto.aliceBits j := by simp only [hj_lt, ↓reduceDIte]
        ha_eq ▸ aPref ⟨j.val, hjR⟩ hj)
    else
      fun k => Fin.elim0 ⟨k.val, by have := k.isLt; simp only [h, ↓reduceDIte] at this; omega⟩
  accept := fun w =>
    proto.accept (fun j =>
      let jR : Fin R := ⟨j.val, lt_of_lt_of_le j.isLt hR⟩
      have hj_lt : j.val < proto.rounds := j.isLt
      have ha_eq : (if h' : j.val < proto.rounds then proto.aliceBits ⟨j.val, h'⟩ else 0) =
          proto.aliceBits j := by simp only [hj_lt, ↓reduceDIte]
      have hb_eq : (if h' : j.val < proto.rounds then proto.bobBits ⟨j.val, h'⟩ else 0) =
          proto.bobBits j := by simp only [hj_lt, ↓reduceDIte]
      (ha_eq ▸ (w jR).1, hb_eq ▸ (w jR).2))

private theorem circuit_cast_depth {A B p : Nat} (hAB : B = A) (C : AC0pDagCircuit B p) :
    (hAB ▸ C).depth = C.depth := by
  subst hAB; rfl

private theorem circuit_cast_size {A B p : Nat} (hAB : B = A) (C : AC0pDagCircuit B p) :
    (hAB ▸ C).size = C.size := by
  subst hAB; rfl

private theorem cube_cast_cast {A B : Nat} (h1 : B = A) (h2 : A = B) (v : Cube B) :
    h2 ▸ (h1 ▸ v) = v := by
  subst h1; cases Subsingleton.elim h2 rfl; rfl

private theorem cube_cast_apply_eq {A B : Nat} (h1 : B = A) (v : Cube B)
    (k : Fin A) (hk : k.val < B) :
    (h1 ▸ v) k = v ⟨k.val, hk⟩ := by
  subst h1; rfl

private theorem cube_cast_apply_val {A B : Nat} (h1 : B = A) (v : Cube B)
    (k' : Fin A) (kw : Fin B) (hval : k'.val = kw.val) :
    (h1 ▸ v) k' = v kw := by
  subst h1; exact congrArg v (Fin.ext hval)

private theorem padProtocolRounds_spec {n p : Nat} (proto : AC0pCompressionProtocol n p)
    (R : Nat) (hR : proto.rounds ≤ R) :
    let P := padProtocolRounds proto R hR
    P.rounds = R ∧
    P.cost ≤ proto.cost ∧
    P.maxDepth ≤ proto.maxDepth ∧
    P.maxSize ≤ proto.maxSize ∧
    P.maxArity ≤ proto.maxArity ∧
    (∀ x : Cube n, P.eval x = proto.eval x) := by
  intro P
  have hcost : P.cost ≤ proto.cost := by
    dsimp only [P, padProtocolRounds, AC0pCompressionProtocol.cost]
    let emb : Fin proto.rounds ↪ Fin R :=
      ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt hR⟩, fun a b h => by cases a; cases b; cases h; rfl⟩
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin R))
      (fun i : Fin R => i.val < proto.rounds)
      (fun i : Fin R => if h : i.val < proto.rounds then proto.aliceBits ⟨i.val, h⟩ else 0)).symm
    have hzero : (∑ i ∈ Finset.univ.filter (fun i : Fin R => ¬ i.val < proto.rounds),
        (if h : i.val < proto.rounds then proto.aliceBits ⟨i.val, h⟩ else 0)) = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [hi]
    have hmap : Finset.univ.filter (fun i : Fin R => i.val < proto.rounds) =
        Finset.univ.map emb := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      exact ⟨fun h => ⟨⟨i.val, h⟩, rfl⟩,
             fun ⟨j, hj⟩ => by
               have hv : j.val = i.val := congrArg Fin.val hj
               have := j.isLt; omega⟩
    rw [hsplit, hzero, Nat.add_zero, hmap, Finset.sum_map]
    apply Finset.sum_le_sum; intro j _
    have hlt_j : (emb j).val < proto.rounds := j.isLt
    simp only [hlt_j, ↓reduceDIte]
    exact le_refl _
  have hdep : P.maxDepth ≤ proto.maxDepth := by
    apply Finset.sup_le; intro i _; apply Finset.sup_le; intro k _
    by_cases h : i.val < proto.rounds
    · have hk : k.val < proto.aliceBits ⟨i.val, h⟩ := by
        have := k.isLt; dsimp only [P, padProtocolRounds] at this
        simp only [h, ↓reduceDIte] at this; exact this
      have hcast : (P.aliceCircuits i k).depth =
          (proto.aliceCircuits ⟨i.val, h⟩ ⟨k.val, hk⟩).depth := by
        dsimp only [P, padProtocolRounds]; simp only [h, ↓reduceDIte]
        exact circuit_cast_depth _ _
      rw [hcast]; exact ((proto.circuit_le_max ⟨i.val, h⟩).2 ⟨k.val, hk⟩).1
    · exfalso; have := k.isLt; dsimp only [P, padProtocolRounds] at this
      simp only [h, ↓reduceDIte] at this; omega
  have hsz : P.maxSize ≤ proto.maxSize := by
    apply Finset.sup_le; intro i _; apply Finset.sup_le; intro k _
    by_cases h : i.val < proto.rounds
    · have hk : k.val < proto.aliceBits ⟨i.val, h⟩ := by
        have := k.isLt; dsimp only [P, padProtocolRounds] at this
        simp only [h, ↓reduceDIte] at this; exact this
      have hcast : (P.aliceCircuits i k).size =
          (proto.aliceCircuits ⟨i.val, h⟩ ⟨k.val, hk⟩).size := by
        dsimp only [P, padProtocolRounds]; simp only [h, ↓reduceDIte]
        exact circuit_cast_size _ _
      rw [hcast]; exact ((proto.circuit_le_max ⟨i.val, h⟩).2 ⟨k.val, hk⟩).2
    · exfalso; have := k.isLt; dsimp only [P, padProtocolRounds] at this
      simp only [h, ↓reduceDIte] at this; omega
  have har : P.maxArity ≤ proto.maxArity := by
    apply Finset.sup_le; intro i _
    dsimp only [P, padProtocolRounds]; split_ifs with h
    · exact (proto.circuit_le_max ⟨i.val, h⟩).1
    · exact Nat.zero_le _
  refine ⟨rfl, hcost, hdep, hsz, har, fun x => ?_⟩
  let wP : P.Transcript := fun i =>
    if h : i.val < proto.rounds then
      have ha : P.aliceBits i = proto.aliceBits ⟨i.val, h⟩ := by
        dsimp only [P, padProtocolRounds]; simp only [h, ↓reduceDIte]
      have hb : P.bobBits i = proto.bobBits ⟨i.val, h⟩ := by
        dsimp only [P, padProtocolRounds]; simp only [h, ↓reduceDIte]
      (ha.symm ▸ (proto.transcript x ⟨i.val, h⟩).1,
       hb.symm ▸ (proto.transcript x ⟨i.val, h⟩).2)
    else
      (fun k => Fin.elim0 ⟨k.val, by
         have := k.isLt; dsimp only [P, padProtocolRounds] at this
         simp only [h, ↓reduceDIte] at this; omega⟩,
       fun k => Fin.elim0 ⟨k.val, by
         have := k.isLt; dsimp only [P, padProtocolRounds] at this
         simp only [h, ↓reduceDIte] at this; omega⟩)
  have hwB : P.IsBobConsistent wP := by
    intro i
    by_cases h : i.val < proto.rounds
    · dsimp only [wP]; simp only [h, ↓reduceDIte]
      have hlhs : (wP i).2 =
          (by dsimp only [P, padProtocolRounds]; simp only [h, ↓reduceDIte] :
            proto.bobBits ⟨i.val, h⟩ = P.bobBits i) ▸ (proto.transcript x ⟨i.val, h⟩).2 := by
        dsimp only [wP]; simp only [h, ↓reduceDIte]
      change (by dsimp only [P, padProtocolRounds]; simp only [h, ↓reduceDIte] :
          proto.bobBits ⟨i.val, h⟩ = P.bobBits i) ▸ (proto.transcript x ⟨i.val, h⟩).2 =
        P.bobStrategy i (fun j _ => (wP j).1)
      dsimp only [P, padProtocolRounds]; simp only [h, ↓reduceDIte]
      congr 1
      rw [(proto.transcript_consistent_unique x).2.1 ⟨i.val, h⟩]
      congr 1; funext j hj
      dsimp only [wP]; simp only [j.isLt, ↓reduceDIte]
      exact (cube_cast_cast _ _ _).symm
    · funext k; exfalso
      have := k.isLt; dsimp only [P, padProtocolRounds] at this
      simp only [h, ↓reduceDIte] at this; omega
  have hwA : P.IsAliceConsistent x wP := by
    intro i k
    by_cases h : i.val < proto.rounds
    · have hk : k.val < proto.aliceBits ⟨i.val, h⟩ := by
        have := k.isLt; dsimp only [P, padProtocolRounds] at this
        simp only [h, ↓reduceDIte] at this; exact this
      have horig := (proto.transcript_consistent_unique x).1 ⟨i.val, h⟩ ⟨k.val, hk⟩
      have hlhs : (wP i).1 k = (proto.transcript x ⟨i.val, h⟩).1 ⟨k.val, hk⟩ := by
        dsimp only [wP]; simp only [h, ↓reduceDIte]
        exact cube_cast_apply_eq _ _ k hk
      rw [hlhs, horig]
      have hrhs : (P.aliceCircuits i k).eval (P.evalRoundInput i x wP) =
          (proto.aliceCircuits ⟨i.val, h⟩ ⟨k.val, hk⟩).eval
            (proto.evalRoundInput ⟨i.val, h⟩ x (proto.transcript x)) := by
        have hinp : ∀ (u : Fin (proto.roundArity ⟨i.val, h⟩)),
            P.evalRoundInput i x wP ⟨u.val, by
              dsimp only [P, padProtocolRounds]; simp only [h, ↓reduceDIte]; exact u.isLt⟩ =
              proto.evalRoundInput ⟨i.val, h⟩ x (proto.transcript x) u := by
          intro u
          dsimp only [AC0pCompressionProtocol.evalRoundInput, P, padProtocolRounds]
          simp only [h, ↓reduceDIte]
          cases hws : proto.wireSource ⟨i.val, h⟩ u with
          | inputBit v => rfl
          | prevAlice j hj kw =>
            dsimp only [wP]; simp only [j.isLt, ↓reduceDIte]
            exact cube_cast_apply_val _ _ _ kw rfl
          | prevBob j hj kw =>
            dsimp only [wP]; simp only [j.isLt, ↓reduceDIte]
            exact cube_cast_apply_val _ _ _ kw rfl
        dsimp only [P, padProtocolRounds]; simp only [h, ↓reduceDIte]
        have hcongr : ∀ {A B : Nat} (hAB : B = A) (C : AC0pDagCircuit B p)
            (inpP : Cube A) (inpB : Cube B),
            (∀ u : Fin B, inpP ⟨u.val, hAB ▸ u.isLt⟩ = inpB u) →
            (hAB ▸ C).eval inpP = C.eval inpB := by
          rintro _ _ rfl C inpP inpB heqP
          congr 1; funext u; exact heqP u
        exact hcongr _ _ (P.evalRoundInput i x wP) _ hinp
      exact hrhs.symm
    · exfalso; have := k.isLt; dsimp only [P, padProtocolRounds] at this
      simp only [h, ↓reduceDIte] at this; omega
  have htr_eq : wP = P.transcript x :=
    (P.transcript_consistent_unique x).2.2 wP hwA hwB
  dsimp only [AC0pCompressionProtocol.eval]
  rw [← htr_eq]; dsimp only [P, padProtocolRounds]
  congr 1; funext j
  dsimp only [wP]; simp only [j.isLt, ↓reduceDIte]
  exact Prod.ext (cube_cast_cast _ _ _) (cube_cast_cast _ _ _)

private theorem sigma_rounds_congr {n p M : Nat} (Ps : Fin M → AC0pCompressionProtocol n p)
    {c₁ c₂ : Fin M} {r₁ : Fin (Ps c₁).rounds} {r₂ : Fin (Ps c₂).rounds}
    (hc : c₁ = c₂) (hr : r₁.val = r₂.val) :
    (⟨c₁, r₁⟩ : Σ c : Fin M, Fin (Ps c).rounds) = ⟨c₂, r₂⟩ := by
  subst hc; exact congrArg (Sigma.mk c₁) (Fin.ext hr)

private def concatMajorityUniform {n p M R : Nat} (hR : 1 ≤ R)
    (Ps : Fin M → AC0pCompressionProtocol n p)
    (hrounds : ∀ c : Fin M, (Ps c).rounds = R) (thresh : Nat) :
    AC0pCompressionProtocol n p :=
  let cOf : Fin (M * R) → Fin M :=
    fun idx => ⟨idx.val / R, (Nat.div_lt_iff_lt_mul hR).mpr idx.isLt⟩
  let rOf : Fin (M * R) → Fin R :=
    fun idx => ⟨idx.val % R, Nat.mod_lt idx.val hR⟩
  let rCast : (idx : Fin (M * R)) → Fin (Ps (cOf idx)).rounds :=
    fun idx => ⟨(rOf idx).val, by rw [hrounds]; exact (rOf idx).isLt⟩
  let mkIdx : (c : Fin M) → Fin (Ps c).rounds → Fin (M * R) :=
    fun c j => ⟨c.val * R + j.val, by
      have hjR : j.val < R := hrounds c ▸ j.isLt
      calc c.val * R + j.val
          < c.val * R + R := Nat.add_lt_add_left hjR _
        _ = (c.val + 1) * R := by ring
        _ ≤ M * R := Nat.mul_le_mul_right R c.isLt⟩
  have hc_mk : ∀ (c : Fin M) (j : Fin (Ps c).rounds), cOf (mkIdx c j) = c := fun c j => by
    have hjR : j.val < R := hrounds c ▸ j.isLt
    apply Fin.ext; dsimp only [cOf, mkIdx]
    rw [Nat.mul_comm c.val R, Nat.mul_add_div hR, Nat.div_eq_of_lt hjR, Nat.add_zero]
  have hr_mk : ∀ (c : Fin M) (j : Fin (Ps c).rounds),
      (rCast (mkIdx c j)).val = j.val := fun c j => by
    have hjR : j.val < R := hrounds c ▸ j.isLt
    dsimp only [rCast, rOf, mkIdx]
    rw [Nat.mul_comm c.val R, Nat.mul_add_mod, Nat.mod_eq_of_lt hjR]
  { rounds := M * R
    aliceBits := fun idx => (Ps (cOf idx)).aliceBits (rCast idx)
    bobBits := fun idx => (Ps (cOf idx)).bobBits (rCast idx)
    roundArity := fun idx => (Ps (cOf idx)).roundArity (rCast idx)
    wireSource := fun idx u =>
      let ws := (Ps (cOf idx)).wireSource (rCast idx) u
      match ws with
      | ProtocolWireSource.inputBit v => .inputBit v
      | ProtocolWireSource.prevAlice j hj kw =>
          let pIdx := mkIdx (cOf idx) j
          have hp_lt : pIdx.val < idx.val := by
            have hdm := Nat.div_add_mod idx.val R
            rw [Nat.mul_comm] at hdm
            change (cOf idx).val * R + j.val < idx.val
            rw [← hdm]; exact Nat.add_lt_add_left hj _
          have ha_eq : (Ps (cOf pIdx)).aliceBits (rCast pIdx) = (Ps (cOf idx)).aliceBits j :=
            congrArg (fun cr : Σ c, Fin (Ps c).rounds => (Ps cr.1).aliceBits cr.2)
              (sigma_rounds_congr Ps (hc_mk (cOf idx) j) (hr_mk (cOf idx) j))
          .prevAlice pIdx hp_lt ⟨kw.val, ha_eq.symm ▸ kw.isLt⟩
      | ProtocolWireSource.prevBob j hj kw =>
          let pIdx := mkIdx (cOf idx) j
          have hp_lt : pIdx.val < idx.val := by
            have hdm := Nat.div_add_mod idx.val R
            rw [Nat.mul_comm] at hdm
            change (cOf idx).val * R + j.val < idx.val
            rw [← hdm]; exact Nat.add_lt_add_left hj _
          have hb_eq : (Ps (cOf pIdx)).bobBits (rCast pIdx) = (Ps (cOf idx)).bobBits j :=
            congrArg (fun cr : Σ c, Fin (Ps c).rounds => (Ps cr.1).bobBits cr.2)
              (sigma_rounds_congr Ps (hc_mk (cOf idx) j) (hr_mk (cOf idx) j))
          .prevBob pIdx hp_lt ⟨kw.val, hb_eq.symm ▸ kw.isLt⟩
    aliceCircuits := fun idx k => (Ps (cOf idx)).aliceCircuits (rCast idx) k
    bobStrategy := fun idx aPref =>
      (Ps (cOf idx)).bobStrategy (rCast idx) (fun j hj =>
        let pIdx := mkIdx (cOf idx) j
        have hp_le : pIdx.val ≤ idx.val := by
          have hdm := Nat.div_add_mod idx.val R
          rw [Nat.mul_comm] at hdm
          change (cOf idx).val * R + j.val ≤ idx.val
          rw [← hdm]; exact Nat.add_le_add_left hj _
        have ha_eq : (Ps (cOf pIdx)).aliceBits (rCast pIdx) = (Ps (cOf idx)).aliceBits j :=
          congrArg (fun cr : Σ c, Fin (Ps c).rounds => (Ps cr.1).aliceBits cr.2)
            (sigma_rounds_congr Ps (hc_mk (cOf idx) j) (hr_mk (cOf idx) j))
        ha_eq ▸ aPref pIdx hp_le)
    accept := fun w =>
      decide (thresh ≤ (Finset.univ.filter (fun c : Fin M =>
        let wSub : (Ps c).Transcript := fun j =>
          let pIdx := mkIdx c j
          have ha_eq : (Ps (cOf pIdx)).aliceBits (rCast pIdx) = (Ps c).aliceBits j :=
            congrArg (fun cr : Σ c', Fin (Ps c').rounds => (Ps cr.1).aliceBits cr.2)
              (sigma_rounds_congr Ps (hc_mk c j) (hr_mk c j))
          have hb_eq : (Ps (cOf pIdx)).bobBits (rCast pIdx) = (Ps c).bobBits j :=
            congrArg (fun cr : Σ c', Fin (Ps c').rounds => (Ps cr.1).bobBits cr.2)
              (sigma_rounds_congr Ps (hc_mk c j) (hr_mk c j))
          (ha_eq ▸ (w pIdx).1, hb_eq ▸ (w pIdx).2)
        (Ps c).accept wSub = true)).card) }

private theorem concatMajorityUniform_spec {n p M R : Nat} (hR : 1 ≤ R)
    (Ps : Fin M → AC0pCompressionProtocol n p)
    (hrounds : ∀ c : Fin M, (Ps c).rounds = R) (thresh : Nat)
    {C_cost C_dep C_sz C_ar : Nat}
    (hcost : ∀ c : Fin M, (Ps c).cost ≤ C_cost)
    (hdep : ∀ c : Fin M, (Ps c).maxDepth ≤ C_dep)
    (hsz : ∀ c : Fin M, (Ps c).maxSize ≤ C_sz)
    (har : ∀ c : Fin M, (Ps c).maxArity ≤ C_ar) :
    let P := concatMajorityUniform hR Ps hrounds thresh
    P.cost ≤ M * C_cost ∧
    P.maxDepth ≤ C_dep ∧
    P.maxSize ≤ C_sz ∧
    P.maxArity ≤ C_ar ∧
    (∀ x : Cube n, P.eval x =
      decide (thresh ≤ (Finset.univ.filter (fun c : Fin M => (Ps c).eval x = true)).card)) := by
  intro P
  let cOf : Fin (M * R) → Fin M :=
    fun idx => ⟨idx.val / R, (Nat.div_lt_iff_lt_mul hR).mpr idx.isLt⟩
  let rOf : Fin (M * R) → Fin R :=
    fun idx => ⟨idx.val % R, Nat.mod_lt idx.val hR⟩
  let rCast : (idx : Fin (M * R)) → Fin (Ps (cOf idx)).rounds :=
    fun idx => ⟨(rOf idx).val, by rw [hrounds]; exact (rOf idx).isLt⟩
  have hP_cost : P.cost ≤ M * C_cost := by
    let eqv : (Σ c : Fin M, Fin (Ps c).rounds) ≃ Fin (M * R) :=
      { toFun := fun ⟨c, j⟩ => ⟨c.val * R + j.val, by
          have hjR : j.val < R := hrounds c ▸ j.isLt
          calc c.val * R + j.val
              < c.val * R + R := Nat.add_lt_add_left hjR _
            _ = (c.val + 1) * R := by ring
            _ ≤ M * R := Nat.mul_le_mul_right R c.isLt⟩
        invFun := fun idx => ⟨cOf idx, rCast idx⟩
        left_inv := fun ⟨c, j⟩ => by
          have hjR : j.val < R := hrounds c ▸ j.isLt
          have hidx_lt : c.val * R + j.val < M * R := by
            calc c.val * R + j.val
                < c.val * R + R := Nat.add_lt_add_left hjR _
              _ = (c.val + 1) * R := by ring
              _ ≤ M * R := Nat.mul_le_mul_right R c.isLt
          let idx0 : Fin (M * R) := ⟨c.val * R + j.val, hidx_lt⟩
          have hc_eq : cOf idx0 = c := by
            apply Fin.ext; dsimp only [cOf, idx0]
            rw [Nat.mul_comm c.val R, Nat.mul_add_div hR, Nat.div_eq_of_lt hjR, Nat.add_zero]
          have hr_val : (rCast idx0).val = j.val := by
            dsimp only [rCast, rOf, idx0]
            rw [Nat.mul_comm c.val R, Nat.mul_add_mod, Nat.mod_eq_of_lt hjR]
          have hheq : ∀ (c' : Fin M) (r' : Fin (Ps c').rounds),
              c' = c → r'.val = j.val → HEq r' j := by
            rintro _ r' rfl hval; exact heq_of_eq (Fin.ext hval)
          exact Sigma.ext hc_eq (hheq (cOf idx0) (rCast idx0) hc_eq hr_val)
        right_inv := fun idx => Fin.ext (by
          dsimp only [cOf, rCast, rOf]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx.val R) }
    dsimp only [P, concatMajorityUniform, AC0pCompressionProtocol.cost]
    rw [← Equiv.sum_comp eqv]
    have hsum_eq : (∑ cj : (Σ c : Fin M, Fin (Ps c).rounds),
        (Ps (cOf (eqv cj))).aliceBits (rCast (eqv cj))) =
        ∑ c : Fin M, (Ps c).cost := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro j _
      have hinv := eqv.left_inv ⟨c, j⟩
      change (Ps (eqv.invFun (eqv.toFun ⟨c, j⟩)).1).aliceBits (eqv.invFun (eqv.toFun ⟨c, j⟩)).2 = _
      rw [hinv]
    rw [hsum_eq]
    calc (∑ c : Fin M, (Ps c).cost) ≤ ∑ _c : Fin M, C_cost :=
          Finset.sum_le_sum fun c _ => hcost c
      _ = M * C_cost := by simp
  refine ⟨hP_cost, ?_, ?_, ?_, fun x => ?_⟩
  · apply Finset.sup_le; intro idx _; apply Finset.sup_le; intro k _
    exact (((Ps (cOf idx)).circuit_le_max (rCast idx)).2 k).1.trans (hdep (cOf idx))
  · apply Finset.sup_le; intro idx _; apply Finset.sup_le; intro k _
    exact (((Ps (cOf idx)).circuit_le_max (rCast idx)).2 k).2.trans (hsz (cOf idx))
  · apply Finset.sup_le; intro idx _
    exact ((Ps (cOf idx)).circuit_le_max (rCast idx)).1.trans (har (cOf idx))
  · let mkIdx : (c : Fin M) → Fin (Ps c).rounds → Fin (M * R) :=
      fun c j => ⟨c.val * R + j.val, by
        have hjR : j.val < R := hrounds c ▸ j.isLt
        calc c.val * R + j.val
            < c.val * R + R := Nat.add_lt_add_left hjR _
          _ = (c.val + 1) * R := by ring
          _ ≤ M * R := Nat.mul_le_mul_right R c.isLt⟩
    let wP : P.Transcript := fun idx => (Ps (cOf idx)).transcript x (rCast idx)
    have hwP_proj : ∀ (c : Fin M) (j : Fin (Ps c).rounds) (pIdx : Fin (M * R)),
        pIdx.val = c.val * R + j.val →
        (∀ ha : (Ps (cOf pIdx)).aliceBits (rCast pIdx) = (Ps c).aliceBits j,
          ha ▸ (wP pIdx).1 = ((Ps c).transcript x j).1) ∧
        (∀ hb : (Ps (cOf pIdx)).bobBits (rCast pIdx) = (Ps c).bobBits j,
          hb ▸ (wP pIdx).2 = ((Ps c).transcript x j).2) ∧
        (∀ (k' : Fin ((Ps (cOf pIdx)).aliceBits (rCast pIdx))) (kw : Fin ((Ps c).aliceBits j)),
          k'.val = kw.val → (wP pIdx).1 k' = ((Ps c).transcript x j).1 kw) ∧
        (∀ (k' : Fin ((Ps (cOf pIdx)).bobBits (rCast pIdx))) (kw : Fin ((Ps c).bobBits j)),
          k'.val = kw.val → (wP pIdx).2 k' = ((Ps c).transcript x j).2 kw) := by
      intro c j pIdx hpval
      have hjR : j.val < R := hrounds c ▸ j.isLt
      have hc1 : cOf pIdx = c := by
        apply Fin.ext; dsimp only [cOf]; rw [hpval]
        rw [Nat.mul_comm c.val R, Nat.mul_add_div hR, Nat.div_eq_of_lt hjR, Nat.add_zero]
      have hr1 : (rCast pIdx).val = j.val := by
        dsimp only [rCast, rOf]; rw [hpval]
        rw [Nat.mul_comm c.val R, Nat.mul_add_mod, Nat.mod_eq_of_lt hjR]
      let cr : Σ c' : Fin M, Fin (Ps c').rounds := ⟨cOf pIdx, rCast pIdx⟩
      have hcr : cr = ⟨c, j⟩ := sigma_rounds_congr Ps hc1 hr1
      dsimp only [wP]
      change (∀ ha : (Ps cr.1).aliceBits cr.2 = (Ps c).aliceBits j,
          ha ▸ ((Ps cr.1).transcript x cr.2).1 = ((Ps c).transcript x j).1) ∧
        (∀ hb : (Ps cr.1).bobBits cr.2 = (Ps c).bobBits j,
          hb ▸ ((Ps cr.1).transcript x cr.2).2 = ((Ps c).transcript x j).2) ∧
        (∀ (k' : Fin ((Ps cr.1).aliceBits cr.2)) (kw : Fin ((Ps c).aliceBits j)),
          k'.val = kw.val → ((Ps cr.1).transcript x cr.2).1 k' = ((Ps c).transcript x j).1 kw) ∧
        (∀ (k' : Fin ((Ps cr.1).bobBits cr.2)) (kw : Fin ((Ps c).bobBits j)),
          k'.val = kw.val → ((Ps cr.1).transcript x cr.2).2 k' = ((Ps c).transcript x j).2 kw)
      rw [hcr]
      exact ⟨fun _ => rfl, fun _ => rfl,
        fun _ _ hv => congrArg _ (Fin.ext hv), fun _ _ hv => congrArg _ (Fin.ext hv)⟩
    have hwB : P.IsBobConsistent wP := by
      dsimp only [AC0pCompressionProtocol.IsBobConsistent, P, concatMajorityUniform, wP]
      intro idx
      rw [((Ps (cOf idx)).transcript_consistent_unique x).2.1 (rCast idx)]
      congr 1; funext j hj
      exact ((hwP_proj (cOf idx) j _ rfl).1 _).symm
    have hwA : P.IsAliceConsistent x wP := by
      dsimp only [AC0pCompressionProtocol.IsAliceConsistent, P, concatMajorityUniform]
      intro idx k
      have horig := ((Ps (cOf idx)).transcript_consistent_unique x).1 (rCast idx) k
      dsimp only [wP]; rw [horig]; congr 1; funext u
      dsimp only [AC0pCompressionProtocol.evalRoundInput, concatMajorityUniform]
      cases hws : (Ps (cOf idx)).wireSource (rCast idx) u with
      | inputBit v => rfl
      | prevAlice j hj kw =>
        exact ((hwP_proj (cOf idx) j _ rfl).2.2.1 _ kw rfl).symm
      | prevBob j hj kw =>
        exact ((hwP_proj (cOf idx) j _ rfl).2.2.2 _ kw rfl).symm
    have htr_eq : wP = P.transcript x :=
      (P.transcript_consistent_unique x).2.2 wP hwA hwB
    change P.accept (P.transcript x) = _
    rw [← htr_eq]; dsimp only [P, concatMajorityUniform]
    apply congrArg (fun S : Finset (Fin M) => decide (thresh ≤ S.card))
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [AC0pCompressionProtocol.eval]
    apply Iff.of_eq; congr 1; congr 1; funext j
    exact Prod.ext ((hwP_proj c j _ rfl).1 _) ((hwP_proj c j _ rfl).2.1 _)

private theorem sum_prod_fin_fun (m R : Nat) (wt : Fin R → ℝ) :
    (∑ sv : Fin m → Fin R, ∏ c : Fin m, wt (sv c)) = (∑ s : Fin R, wt s) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero]
    have hcard : (Finset.univ : Finset (Fin 0 → Fin R)) = {Fin.elim0} := by
      ext sv; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext c; exact Fin.elim0 c
    rw [hcard, Finset.sum_singleton]; simp
  | succ m ih =>
    let eqv : (Fin R × (Fin m → Fin R)) ≃ (Fin (m + 1) → Fin R) :=
      Fin.consEquiv (fun _ : Fin (m + 1) => Fin R)
    rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
    have hstep : ∀ (s₀ : Fin R) (tail : Fin m → Fin R),
        (∏ c : Fin (m + 1), wt (eqv (s₀, tail) c)) =
          wt s₀ * ∏ c : Fin m, wt (tail c) := by
      intro s₀ tail
      rw [Fin.prod_univ_succ]; rfl
    simp only [hstep, ← Finset.mul_sum, ih, ← Finset.sum_mul, pow_succ']

/-- **Bob-Side `(2t + 1)`-Fold Majority-Vote Parallel Error Amplification (`amplifyRandomizedProtocol`):**
Runs `2t + 1` independent random seeds of `rproto` and has Bob take their `(t + 1)`-out-of-`(2t + 1)`
majority vote in `accept`, reducing worst-case error from `≤ 1 / 3` to `≤ (2 / 3) * (8 / 9)^t`
with **zero** Alice circuit-depth increase and **zero** Alice circuit-size increase. -/
noncomputable def amplifyRandomizedProtocol {n p : Nat}
    (rproto : RandomizedAC0pCompressionProtocol n p) (t : Nat) :
    RandomizedAC0pCompressionProtocol n p :=
  let M := 2 * t + 1
  let R_in := rproto.numSeeds
  let R_rounds := max 1 (Finset.univ.sup (fun s : Fin R_in => (rproto.runSeed s).rounds))
  have hR_pos : 1 ≤ R_rounds := le_max_left 1 _
  let eqvSeeds : Fin (R_in ^ M) ≃ (Fin M → Fin R_in) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  { numSeeds := R_in ^ M
    numSeeds_pos := Nat.pow_pos rproto.numSeeds_pos
    runSeed := fun sAmp =>
      let sv := eqvSeeds sAmp
      let Ps : Fin M → AC0pCompressionProtocol n p := fun c =>
        padProtocolRounds (rproto.runSeed (sv c)) R_rounds
          ((Finset.le_sup (f := fun s : Fin R_in => (rproto.runSeed s).rounds)
            (Finset.mem_univ (sv c))).trans (le_max_right 1 _))
      concatMajorityUniform hR_pos Ps (fun _ => rfl) (t + 1) }

/-- Specification of `amplifyRandomizedProtocol`: `maxCost ≤ (2t + 1) * rproto.maxCost`,
`maxDepth ≤ rproto.maxDepth`, `maxSize ≤ rproto.maxSize`, `maxArity ≤ rproto.maxArity`, and
worst-case error `≤ (2 / 3) * (8 / 9)^t` whenever `rproto` has worst-case error `≤ 1 / 3`. -/
theorem amplifyRandomizedProtocol_spec {n p : Nat}
    (rproto : RandomizedAC0pCompressionProtocol n p) (t : Nat)
    {f : Cube n → Bool} (herr : rproto.HasWorstCaseError f (1 / 3)) :
    let amp := amplifyRandomizedProtocol rproto t
    amp.maxCost ≤ (2 * t + 1) * rproto.maxCost ∧
    amp.maxDepth ≤ rproto.maxDepth ∧
    amp.maxSize ≤ rproto.maxSize ∧
    amp.maxArity ≤ rproto.maxArity ∧
    amp.HasWorstCaseError f ((2 / 3 : ℝ) * (8 / 9 : ℝ) ^ t) := by
  classical
  intro amp
  let M := 2 * t + 1
  let R_in := rproto.numSeeds
  let R_rounds := max 1 (Finset.univ.sup (fun s : Fin R_in => (rproto.runSeed s).rounds))
  have hR_pos : 1 ≤ R_rounds := le_max_left 1 _
  let eqvSeeds : Fin (R_in ^ M) ≃ (Fin M → Fin R_in) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  have hseed_bounds : ∀ s : Fin R_in,
      (rproto.runSeed s).cost ≤ rproto.maxCost ∧
      (rproto.runSeed s).maxDepth ≤ rproto.maxDepth ∧
      (rproto.runSeed s).maxSize ≤ rproto.maxSize ∧
      (rproto.runSeed s).maxArity ≤ rproto.maxArity := fun s =>
    ⟨Finset.le_sup (f := fun s' => (rproto.runSeed s').cost) (Finset.mem_univ s),
     Finset.le_sup (f := fun s' => (rproto.runSeed s').maxDepth) (Finset.mem_univ s),
     Finset.le_sup (f := fun s' => (rproto.runSeed s').maxSize) (Finset.mem_univ s),
     Finset.le_sup (f := fun s' => (rproto.runSeed s').maxArity) (Finset.mem_univ s)⟩
  have hamp_seed : ∀ sAmp : Fin (R_in ^ M),
      let P := (amplifyRandomizedProtocol rproto t).runSeed sAmp
      let sv := eqvSeeds sAmp
      P.cost ≤ M * rproto.maxCost ∧
      P.maxDepth ≤ rproto.maxDepth ∧
      P.maxSize ≤ rproto.maxSize ∧
      P.maxArity ≤ rproto.maxArity ∧
      (∀ x : Cube n, P.eval x = decide (t + 1 ≤
        (Finset.univ.filter (fun c : Fin M => (rproto.runSeed (sv c)).eval x = true)).card)) := by
    intro sAmp
    let sv := eqvSeeds sAmp
    let hle_r : ∀ c : Fin M, (rproto.runSeed (sv c)).rounds ≤ R_rounds := fun c =>
      (Finset.le_sup (f := fun s : Fin R_in => (rproto.runSeed s).rounds)
        (Finset.mem_univ (sv c))).trans (le_max_right 1 _)
    let Ps : Fin M → AC0pCompressionProtocol n p := fun c =>
      padProtocolRounds (rproto.runSeed (sv c)) R_rounds (hle_r c)
    have hPs : ∀ c : Fin M,
        (Ps c).cost ≤ rproto.maxCost ∧
        (Ps c).maxDepth ≤ rproto.maxDepth ∧
        (Ps c).maxSize ≤ rproto.maxSize ∧
        (Ps c).maxArity ≤ rproto.maxArity ∧
        (∀ x : Cube n, (Ps c).eval x = (rproto.runSeed (sv c)).eval x) := fun c => by
      obtain ⟨_, hc, hd, hs, ha, hev⟩ := padProtocolRounds_spec (rproto.runSeed (sv c))
        R_rounds (hle_r c)
      obtain ⟨hc0, hd0, hs0, ha0⟩ := hseed_bounds (sv c)
      exact ⟨hc.trans hc0, hd.trans hd0, hs.trans hs0, ha.trans ha0, hev⟩
    obtain ⟨hC, hD, hS, hA, hE⟩ := concatMajorityUniform_spec hR_pos Ps (fun _ => rfl) (t + 1)
      (fun c => (hPs c).1) (fun c => (hPs c).2.1) (fun c => (hPs c).2.2.1)
      (fun c => (hPs c).2.2.2.1)
    refine ⟨hC, hD, hS, hA, fun x => ?_⟩
    change (concatMajorityUniform hR_pos Ps (fun _ => rfl) (t + 1)).eval x = _
    rw [hE x]
    apply congrArg (fun S : Finset (Fin M) => decide (t + 1 ≤ S.card))
    ext c
    have hPc := (hPs c).2.2.2.2 x
    dsimp only [sv] at hPc
    simp [hPc]
  refine ⟨Finset.sup_le fun s _ => (hamp_seed s).1,
          Finset.sup_le fun s _ => (hamp_seed s).2.1,
          Finset.sup_le fun s _ => (hamp_seed s).2.2.1,
          Finset.sup_le fun s _ => (hamp_seed s).2.2.2.1,
          fun x => ?_⟩
  let Bad : Finset (Fin R_in) :=
    Finset.univ.filter (fun s : Fin R_in => (rproto.runSeed s).eval x ≠ f x)
  have hBad_le : (Bad.card : ℝ) ≤ (1 / 3 : ℝ) * (R_in : ℝ) := herr x
  let BadVec : Finset (Fin M → Fin R_in) :=
    Finset.univ.filter (fun sv =>
      t + 1 ≤ (Finset.univ.filter (fun c : Fin M => sv c ∈ Bad)).card)
  have hmaj_err_sub : ∀ sAmp : Fin (R_in ^ M),
      (amp.runSeed sAmp).eval x ≠ f x → eqvSeeds sAmp ∈ BadVec := by
    intro sAmp hne
    have hev := (hamp_seed sAmp).2.2.2.2 x
    change (amp.runSeed sAmp).eval x = _ at hev
    rw [hev] at hne
    simp only [BadVec, Bad, Finset.mem_filter, Finset.mem_univ, true_and]
    let sv := eqvSeeds sAmp
    let TrueSet := Finset.univ.filter (fun c : Fin M => (rproto.runSeed (sv c)).eval x = true)
    let FalseSet := Finset.univ.filter (fun c : Fin M => (rproto.runSeed (sv c)).eval x ≠ true)
    have hpart : TrueSet.card + FalseSet.card = M := by
      simpa [TrueSet, FalseSet, M] using
        Finset.card_filter_add_card_filter_not
          (fun c : Fin M => (rproto.runSeed (sv c)).eval x = true) (s := Finset.univ)
    cases hfx : f x
    · rw [hfx] at hne
      have htrue_ge : t + 1 ≤ TrueSet.card := by
        by_contra hlt
        dsimp only [TrueSet, sv] at hlt
        exact hne (decide_eq_false hlt)
      have heq_bad : Finset.univ.filter (fun c : Fin M =>
          (rproto.runSeed (sv c)).eval x ≠ false) = TrueSet := by
        ext c; simp only [TrueSet, Finset.mem_filter, Finset.mem_univ, true_and]
        cases (rproto.runSeed (sv c)).eval x <;> simp
      change t + 1 ≤ (Finset.univ.filter (fun c : Fin M =>
        (rproto.runSeed (sv c)).eval x ≠ false)).card
      rw [heq_bad]; exact htrue_ge
    · rw [hfx] at hne
      have htrue_lt : ¬ (t + 1 ≤ TrueSet.card) := fun hge => by
        dsimp only [TrueSet, sv] at hge
        exact hne (decide_eq_true hge)
      have hfalse_ge : t + 1 ≤ FalseSet.card := by dsimp only [M] at hpart; omega
      exact hfalse_ge
  have hcard_le_vec : (Finset.univ.filter (fun sAmp : Fin (R_in ^ M) =>
      (amp.runSeed sAmp).eval x ≠ f x)).card ≤ BadVec.card := by
    calc (Finset.univ.filter (fun sAmp : Fin (R_in ^ M) =>
            (amp.runSeed sAmp).eval x ≠ f x)).card
        = ((Finset.univ.filter (fun sAmp : Fin (R_in ^ M) =>
            (amp.runSeed sAmp).eval x ≠ f x)).map eqvSeeds.toEmbedding).card :=
          (Finset.card_map _).symm
      _ ≤ BadVec.card := Finset.card_le_card fun sv hsv => by
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.toEmbedding_apply] at hsv
          rcases hsv with ⟨sAmp, hne, rfl⟩
          exact hmaj_err_sub sAmp hne
  let wt : Fin R_in → ℝ := fun s => if s ∈ Bad then 2 else 1
  have hwt_nn : ∀ s : Fin R_in, 0 ≤ wt s := fun s => by
    dsimp only [wt]; split_ifs <;> norm_num
  have hwt_bad : ∀ sv ∈ BadVec, (2 : ℝ) ^ (t + 1) ≤ ∏ c : Fin M, wt (sv c) := by
    intro sv hsv
    simp only [BadVec, Finset.mem_filter, Finset.mem_univ, true_and] at hsv
    have hsplit := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin M))
      (fun c : Fin M => sv c ∈ Bad) (fun c : Fin M => wt (sv c))).symm
    have hp1 : (∏ c ∈ Finset.univ.filter (fun c : Fin M => sv c ∈ Bad), wt (sv c)) =
        (2 : ℝ) ^ (Finset.univ.filter (fun c : Fin M => sv c ∈ Bad)).card := by
      trans (∏ _c ∈ Finset.univ.filter (fun c : Fin M => sv c ∈ Bad), (2 : ℝ))
      · apply Finset.prod_congr rfl; intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        simp [wt, hc]
      · simp
    have hp2 : (∏ c ∈ Finset.univ.filter (fun c : Fin M => sv c ∉ Bad), wt (sv c)) = 1 := by
      apply Finset.prod_eq_one; intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp [wt, hc]
    rw [hsplit, hp1, hp2, mul_one]
    exact pow_le_pow_right₀ (by norm_num) hsv
  have hsum_wt : (∑ s : Fin R_in, wt s) ≤ (4 / 3 : ℝ) * (R_in : ℝ) := by
    have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin R_in))
      (fun s : Fin R_in => s ∈ Bad) wt).symm
    have hf_bad : Finset.univ.filter (fun s : Fin R_in => s ∈ Bad) = Bad := by
      ext s; simp
    have hs1 : (∑ s ∈ Bad, wt s) = 2 * (Bad.card : ℝ) := by
      trans (∑ _s ∈ Bad, (2 : ℝ))
      · apply Finset.sum_congr rfl; intro s hs; simp [wt, hs]
      · simp [mul_comm]
    have hs2 : (∑ s ∈ Finset.univ.filter (fun s : Fin R_in => s ∉ Bad), wt s) =
        ((Finset.univ.filter (fun s : Fin R_in => s ∉ Bad)).card : ℝ) := by
      trans (∑ _s ∈ Finset.univ.filter (fun s : Fin R_in => s ∉ Bad), (1 : ℝ))
      · apply Finset.sum_congr rfl; intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        simp [wt, hs]
      · simp
    have hcard_part : Bad.card + (Finset.univ.filter (fun s : Fin R_in => s ∉ Bad)).card = R_in := by
      have hp := Finset.card_filter_add_card_filter_not (fun s : Fin R_in => s ∈ Bad)
        (s := Finset.univ)
      rw [hf_bad, Finset.card_univ, Fintype.card_fin] at hp
      exact hp
    have hcard_r : (Bad.card : ℝ) +
        ((Finset.univ.filter (fun s : Fin R_in => s ∉ Bad)).card : ℝ) = (R_in : ℝ) := by
      exact_mod_cast hcard_part
    rw [hsp, hf_bad, hs1, hs2]
    linarith
  have hmarkov : (BadVec.card : ℝ) * (2 : ℝ) ^ (t + 1) ≤
      ((4 / 3 : ℝ) * (R_in : ℝ)) ^ M := by
    calc (BadVec.card : ℝ) * (2 : ℝ) ^ (t + 1)
        = ∑ _sv ∈ BadVec, (2 : ℝ) ^ (t + 1) := by simp
      _ ≤ ∑ sv ∈ BadVec, ∏ c : Fin M, wt (sv c) := Finset.sum_le_sum hwt_bad
      _ ≤ ∑ sv : Fin M → Fin R_in, ∏ c : Fin M, wt (sv c) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun sv _ _ => Finset.prod_nonneg fun c _ => hwt_nn (sv c))
      _ = (∑ s : Fin R_in, wt s) ^ M := sum_prod_fin_fun M R_in wt
      _ ≤ ((4 / 3 : ℝ) * (R_in : ℝ)) ^ M :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun s _ => hwt_nn s) hsum_wt M
  have halg : ((4 / 3 : ℝ) * (R_in : ℝ)) ^ M =
      ((2 / 3 : ℝ) * (8 / 9 : ℝ) ^ t) * ((R_in ^ M : Nat) : ℝ) * (2 : ℝ) ^ (t + 1) := by
    dsimp only [M]; push_cast
    rw [mul_pow]
    have h43 : (4 / 3 : ℝ) ^ (2 * t + 1) =
        ((2 / 3 : ℝ) * (8 / 9 : ℝ) ^ t) * (2 : ℝ) ^ (t + 1) := by
      rw [pow_succ, pow_mul]
      norm_num
      calc (16 / 9 : ℝ) ^ t * (4 / 3)
          = (2 / 3 : ℝ) * ((8 / 9 : ℝ) ^ t * (2 : ℝ) ^ t) * 2 := by
              rw [← mul_pow]; norm_num; ring
        _ = (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ t * (2 * (2 : ℝ) ^ t) := by ring
        _ = (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ t * (2 : ℝ) ^ (t + 1) := by rw [pow_succ']
    rw [h43]; ring
  rw [halg] at hmarkov
  have hvec_bound : (BadVec.card : ℝ) ≤
      ((2 / 3 : ℝ) * (8 / 9 : ℝ) ^ t) * ((R_in ^ M : Nat) : ℝ) :=
    le_of_mul_le_mul_right hmarkov (by positivity)
  have h1 : ((Finset.univ.filter (fun sAmp : Fin (R_in ^ M) =>
      (amp.runSeed sAmp).eval x ≠ f x)).card : ℝ) ≤ (BadVec.card : ℝ) := by
    exact_mod_cast hcard_le_vec
  exact h1.trans hvec_bound

/-- Applies `bobUnaryPadProtocol` seed-by-seed to a randomized `Maj_{2n}` protocol to obtain a
randomized `AC⁰[p]`-compression protocol for `x ↦ fWeight (hammingWeight x)`. -/
def randomized_bobUnaryPadProtocol {n p : Nat}
    (rproto₂ : RandomizedAC0pCompressionProtocol (2 * n) p) (fWeight : Nat → Bool) :
    RandomizedAC0pCompressionProtocol n p where
  numSeeds := rproto₂.numSeeds
  numSeeds_pos := rproto₂.numSeeds_pos
  runSeed := fun s => bobUnaryPadProtocol (rproto₂.runSeed s) fWeight

/-- Union-bound specification of `randomized_bobUnaryPadProtocol`: if `rproto₂` computes `Maj_{2n}`
with worst-case per-input error `≤ ε`, then `randomized_bobUnaryPadProtocol rproto₂ fWeight`
computes `f` with worst-case per-input error `≤ ⌈log₂(n + 1)⌉ * ε` and **zero** depth increase. -/
theorem randomized_bobUnaryPadProtocol_spec {n p : Nat}
    (rproto₂ : RandomizedAC0pCompressionProtocol (2 * n) p)
    {ε : ℝ} (herr : rproto₂.HasWorstCaseError (majBool (2 * n)) ε)
    {f : Cube n → Bool} (fWeight : Nat → Bool)
    (hf : ∀ x : Cube n, f x = fWeight (hammingWeight x)) :
    let rp := randomized_bobUnaryPadProtocol rproto₂ fWeight
    rp.maxCost ≤ Nat.clog 2 (n + 1) * rproto₂.maxCost ∧
    rp.maxDepth ≤ rproto₂.maxDepth ∧
    rp.maxSize ≤ 2 * rproto₂.maxArity + rproto₂.maxSize ∧
    rp.maxArity ≤ rproto₂.maxArity ∧
    rp.HasWorstCaseError f ((Nat.clog 2 (n + 1) : ℝ) * ε) := by
  classical
  intro rp
  have hseed : ∀ s : Fin rproto₂.numSeeds,
      (rproto₂.runSeed s).cost ≤ rproto₂.maxCost ∧
      (rproto₂.runSeed s).maxDepth ≤ rproto₂.maxDepth ∧
      (rproto₂.runSeed s).maxSize ≤ rproto₂.maxSize ∧
      (rproto₂.runSeed s).maxArity ≤ rproto₂.maxArity := fun s =>
    ⟨Finset.le_sup (f := fun s' => (rproto₂.runSeed s').cost) (Finset.mem_univ s),
     Finset.le_sup (f := fun s' => (rproto₂.runSeed s').maxDepth) (Finset.mem_univ s),
     Finset.le_sup (f := fun s' => (rproto₂.runSeed s').maxSize) (Finset.mem_univ s),
     Finset.le_sup (f := fun s' => (rproto₂.runSeed s').maxArity) (Finset.mem_univ s)⟩
  refine ⟨?_, ?_, ?_, ?_, fun x => ?_⟩
  · apply Finset.sup_le; intro s _
    exact (bobUnaryPadProtocol_params (rproto₂.runSeed s) fWeight).1.trans
      (Nat.mul_le_mul_left _ (hseed s).1)
  · apply Finset.sup_le; intro s _
    exact (bobUnaryPadProtocol_params (rproto₂.runSeed s) fWeight).2.2.1.trans (hseed s).2.1
  · apply Finset.sup_le; intro s _
    have hs := (bobUnaryPadProtocol_params (rproto₂.runSeed s) fWeight).2.2.2.1
    have har := (hseed s).2.2.2
    have hsz := (hseed s).2.2.1
    dsimp only [rp, randomized_bobUnaryPadProtocol]
    omega
  · apply Finset.sup_le; intro s _
    exact (bobUnaryPadProtocol_params (rproto₂.runSeed s) fWeight).2.2.2.2.trans
      (hseed s).2.2.2
  · let K := Nat.clog 2 (n + 1)
    let yQ : Fin K → Cube (2 * n) :=
      fun t => joinCube2n x (unaryPadVec n (bsearchTrueQuery n (hammingWeight x) t.val))
    let badAt : Fin K → Finset (Fin rp.numSeeds) :=
      fun t => Finset.univ.filter (fun s => (rproto₂.runSeed s).eval (yQ t) ≠ majBool (2 * n) (yQ t))
    have hsub : Finset.univ.filter (fun s : Fin rp.numSeeds =>
        ((rp.runSeed s).eval x ≠ f x)) ⊆
        Finset.univ.biUnion badAt := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      dsimp only [rp, randomized_bobUnaryPadProtocol] at hs
      by_contra hgood
      apply hs; rw [hf x]
      apply bobUnaryPadProtocol_eval_of_queries_correct (rproto₂.runSeed s) fWeight x
      intro t ht
      have hnot_bad : s ∉ badAt ⟨t, ht⟩ := fun hb =>
        hgood (Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, hb⟩)
      simp only [badAt, Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff] at hnot_bad
      rw [hnot_bad]
      exact majBool_append_unaryPadVec (bsearchTrueQuery_le (hammingWeight_le x) t) x
    have hcard1 : ((Finset.univ.filter (fun s : Fin rp.numSeeds =>
        (rp.runSeed s).eval x ≠ f x)).card : ℝ) ≤
        ∑ t : Fin K, ((badAt t).card : ℝ) := by
      have hle_nat := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      exact_mod_cast hle_nat
    calc ((Finset.univ.filter (fun s : Fin rp.numSeeds =>
            (rp.runSeed s).eval x ≠ f x)).card : ℝ)
        ≤ ∑ t : Fin K, ((badAt t).card : ℝ) := hcard1
      _ ≤ ∑ _t : Fin K, (ε * (rproto₂.numSeeds : ℝ)) :=
          Finset.sum_le_sum fun t _ => herr (yQ t)
      _ = ((K : ℝ) * ε) * (rproto₂.numSeeds : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Restricts a randomized `Maj_{2n+1}` protocol to `Maj_{2n}` seed-by-seed with zero depth overhead. -/
def randomized_maj_even_from_odd {n p : Nat}
    (rprotoOdd : RandomizedAC0pCompressionProtocol (2 * n + 1) p) :
    RandomizedAC0pCompressionProtocol (2 * n) p where
  numSeeds := rprotoOdd.numSeeds
  numSeeds_pos := rprotoOdd.numSeeds_pos
  runSeed := fun s => maj_even_from_odd_protocol (rprotoOdd.runSeed s)

/-- Specification of `randomized_maj_even_from_odd`: preserves `maxCost`, `maxDepth`, `maxArity`,
and worst-case error `ε` on `Maj`, while bounding `maxSize ≤ 2 * maxArity + maxSize`. -/
theorem randomized_maj_even_from_odd_spec {n p : Nat}
    (rprotoOdd : RandomizedAC0pCompressionProtocol (2 * n + 1) p)
    {ε : ℝ} (herr : rprotoOdd.HasWorstCaseError (majBool (2 * n + 1)) ε) :
    let rp := randomized_maj_even_from_odd rprotoOdd
    rp.maxCost ≤ rprotoOdd.maxCost ∧
    rp.maxDepth ≤ rprotoOdd.maxDepth ∧
    rp.maxSize ≤ 2 * rprotoOdd.maxArity + rprotoOdd.maxSize ∧
    rp.maxArity ≤ rprotoOdd.maxArity ∧
    rp.HasWorstCaseError (majBool (2 * n)) ε := by
  intro rp
  have hseed : ∀ s : Fin rprotoOdd.numSeeds,
      (rprotoOdd.runSeed s).cost ≤ rprotoOdd.maxCost ∧
      (rprotoOdd.runSeed s).maxDepth ≤ rprotoOdd.maxDepth ∧
      (rprotoOdd.runSeed s).maxSize ≤ rprotoOdd.maxSize ∧
      (rprotoOdd.runSeed s).maxArity ≤ rprotoOdd.maxArity := fun s =>
    ⟨Finset.le_sup (f := fun s' => (rprotoOdd.runSeed s').cost) (Finset.mem_univ s),
     Finset.le_sup (f := fun s' => (rprotoOdd.runSeed s').maxDepth) (Finset.mem_univ s),
     Finset.le_sup (f := fun s' => (rprotoOdd.runSeed s').maxSize) (Finset.mem_univ s),
     Finset.le_sup (f := fun s' => (rprotoOdd.runSeed s').maxArity) (Finset.mem_univ s)⟩
  refine ⟨Finset.sup_le fun s _ =>
            (maj_even_from_odd_protocol_spec (rprotoOdd.runSeed s)).1.trans (hseed s).1,
          Finset.sup_le fun s _ =>
            (maj_even_from_odd_protocol_spec (rprotoOdd.runSeed s)).2.1.trans (hseed s).2.1,
          Finset.sup_le fun s _ => by
            have hs := (maj_even_from_odd_protocol_spec (rprotoOdd.runSeed s)).2.2.1
            have har := (hseed s).2.2.2
            have hsz := (hseed s).2.2.1
            dsimp only [rp, randomized_maj_even_from_odd]
            omega,
          Finset.sup_le fun s _ =>
            (maj_even_from_odd_protocol_spec (rprotoOdd.runSeed s)).2.2.2.1.trans (hseed s).2.2.2,
          fun y => ?_⟩
  dsimp only [RandomizedAC0pCompressionProtocol.HasWorstCaseError, rp, randomized_maj_even_from_odd]
  have hsub : Finset.univ.filter (fun s : Fin rprotoOdd.numSeeds =>
      (maj_even_from_odd_protocol (rprotoOdd.runSeed s)).eval y ≠ majBool (2 * n) y) ⊆
      Finset.univ.filter (fun s : Fin rprotoOdd.numSeeds =>
        (rprotoOdd.runSeed s).eval (appendTrue2n y) ≠ majBool (2 * n + 1) (appendTrue2n y)) := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rw [majBool_appendTrue2n y]
    rwa [(maj_even_from_odd_protocol_spec (rprotoOdd.runSeed s)).2.2.2.2 y] at hs
  have hle_nat := Finset.card_le_card hsub
  have hle_r : ((Finset.univ.filter (fun s : Fin rprotoOdd.numSeeds =>
      (maj_even_from_odd_protocol (rprotoOdd.runSeed s)).eval y ≠ majBool (2 * n) y)).card : ℝ) ≤
      ((Finset.univ.filter (fun s : Fin rprotoOdd.numSeeds =>
        (rprotoOdd.runSeed s).eval (appendTrue2n y) ≠
          majBool (2 * n + 1) (appendTrue2n y))).card : ℝ) := by
    exact_mod_cast hle_nat
  exact hle_r.trans (herr (appendTrue2n y))

/-- **Yao Seed-Fixing Averaging Lemma (`randomized_to_avg_case_deterministic`):**
Every randomized protocol `rproto` computing `f : Cube n → Bool` with worst-case per-input error
`≤ γ` admits a fixed seed `s★` whose deterministic protocol `proto = rproto.runSeed s★` disagrees
with `f` on at most `γ * 2^n` inputs. -/
theorem randomized_to_avg_case_deterministic {n p : Nat}
    (rproto : RandomizedAC0pCompressionProtocol n p) {f : Cube n → Bool} {γ : ℝ}
    (herr : rproto.HasWorstCaseError f γ) :
    ∃ proto : AC0pCompressionProtocol n p,
      proto.cost ≤ rproto.maxCost ∧
      proto.maxDepth ≤ rproto.maxDepth ∧
      proto.maxSize ≤ rproto.maxSize ∧
      proto.maxArity ≤ rproto.maxArity ∧
      ((Finset.univ.filter (fun x : Cube n => proto.eval x ≠ f x)).card : ℝ) ≤
        γ * (2 : ℝ) ^ n := by
  classical
  let R := rproto.numSeeds
  let errCount : Fin R → ℝ := fun s =>
    ((Finset.univ.filter (fun x : Cube n => (rproto.runSeed s).eval x ≠ f x)).card : ℝ)
  have hsum_eq : (∑ s : Fin R, errCount s) =
      ∑ x : Cube n, ((Finset.univ.filter (fun s : Fin R =>
        (rproto.runSeed s).eval x ≠ f x)).card : ℝ) := by
    have hnat : (∑ s : Fin R, (Finset.univ.filter (fun x : Cube n =>
        (rproto.runSeed s).eval x ≠ f x)).card) =
        ∑ x : Cube n, (Finset.univ.filter (fun s : Fin R =>
          (rproto.runSeed s).eval x ≠ f x)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    dsimp only [errCount]
    rw [← Nat.cast_sum, ← Nat.cast_sum]
    exact_mod_cast hnat
  have hsum_le : (∑ s : Fin R, errCount s) ≤ (R : ℝ) * (γ * (2 : ℝ) ^ n) := by
    rw [hsum_eq]
    calc (∑ x : Cube n, ((Finset.univ.filter (fun s : Fin R =>
            (rproto.runSeed s).eval x ≠ f x)).card : ℝ))
        ≤ ∑ _x : Cube n, (γ * (R : ℝ)) := Finset.sum_le_sum fun x _ => herr x
      _ = (R : ℝ) * (γ * (2 : ℝ) ^ n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
          simp [nsmul_eq_mul]; ring
  have hex_seed : ∃ s : Fin R, errCount s ≤ γ * (2 : ℝ) ^ n := by
    by_contra hnone; push Not at hnone
    have hR_pos : 1 ≤ R := rproto.numSeeds_pos
    let s₀ : Fin R := ⟨0, hR_pos⟩
    have hstrict : (R : ℝ) * (γ * (2 : ℝ) ^ n) < ∑ s : Fin R, errCount s := by
      calc (R : ℝ) * (γ * (2 : ℝ) ^ n)
          = ∑ _s : Fin R, (γ * (2 : ℝ) ^ n) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ < ∑ s : Fin R, errCount s :=
            Finset.sum_lt_sum (fun s _ => le_of_lt (hnone s)) ⟨s₀, Finset.mem_univ s₀, hnone s₀⟩
    linarith
  rcases hex_seed with ⟨sStar, hsStar⟩
  exact ⟨rproto.runSeed sStar,
    Finset.le_sup (f := fun s => (rproto.runSeed s).cost) (Finset.mem_univ sStar),
    Finset.le_sup (f := fun s => (rproto.runSeed s).maxDepth) (Finset.mem_univ sStar),
    Finset.le_sup (f := fun s => (rproto.runSeed s).maxSize) (Finset.mem_univ sStar),
    Finset.le_sup (f := fun s => (rproto.runSeed s).maxArity) (Finset.mem_univ sStar),
    hsStar⟩

/-- Universal exponent constant `os15Thm37Const = 11` for `Theorem 1.1(i) / Theorem 3.7(i)`. -/
def os15Thm37Const : Nat := 11

/-- Universal exponent constant `os15Thm38Const = 11` for `Theorem 1.3 / Theorem 3.8`. -/
def os15Thm38Const : Nat := 11

private theorem log2_le_of_le_two_pow {T c : Nat} (hT1 : 1 ≤ T) (hTc : T ≤ 2 ^ c) :
    Real.log (T : ℝ) / Real.log 2 ≤ (c : ℝ) := by
  have hlog := Real.log_le_log (by exact_mod_cast hT1)
    (show (T : ℝ) ≤ (2 : ℝ) ^ c by exact_mod_cast hTc)
  rw [Real.log_pow] at hlog
  have hln2 : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) real_log_two_ge_half
  exact (div_le_iff₀ hln2).mpr hlog

private theorem clog_succ_le_four_log {n : Nat} (hn : 16 ≤ n) :
    1 ≤ Nat.clog 2 (n + 1) ∧ (Nat.clog 2 (n + 1) : ℝ) ≤ 4 * Real.log (n : ℝ) := by
  have hc1 : 1 ≤ Nat.clog 2 (n + 1) := by
    by_contra h0
    have hcz : Nat.clog 2 (n + 1) = 0 := by omega
    have hp := Nat.le_pow_clog (by decide : 1 < 2) (n + 1)
    rw [hcz, pow_zero] at hp; omega
  refine ⟨hc1, ?_⟩
  let L := Nat.log 2 n
  have hL4 : 4 ≤ L := by
    have := Nat.log_mono_right (b := 2) hn
    have h16 : Nat.log 2 16 = 4 := by decide
    omega
  have hn1_le : n + 1 ≤ 2 ^ (2 * L) := by
    have hn_lt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have hpow_le : 2 ^ (L + 1) ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hclog_le : Nat.clog 2 (n + 1) ≤ 2 * L :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hn1_le
  have h2L_le_n : (2 : ℝ) ^ L ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hL_le_2log : (L : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hlog := Real.log_le_log (by positivity) h2L_le_n
    rw [Real.log_pow] at hlog
    nlinarith [real_log_two_ge_half, Nat.cast_nonneg (α := ℝ) L]
  have hcast : (Nat.clog 2 (n + 1) : ℝ) ≤ 2 * (L : ℝ) := by
    have : (Nat.clog 2 (n + 1) : ℝ) ≤ ((2 * L : Nat) : ℝ) := by exact_mod_cast hclog_le
    simpa [Nat.cast_mul] using this
  linarith

/-- **`Theorem 3.7(i)` for `MOD_q` (`os15_theorem_3_7_modQ_deterministic_lb`):**
For any distinct primes `p ≠ q`, depth `d : Nat`, and polynomial size exponent `k ≥ 1`, for all
`n ≥ N₀`, every deterministic `AC⁰_d[p]`-compression protocol `proto` computing `MOD_q^n`
(`modQZeroBool q n`) with `proto.maxDepth ≤ d`, `proto.maxSize ≤ n^k`, and `proto.maxArity ≤ n^k`
has communication cost at least `n / (log n)^(2d + 9)`. -/
theorem os15_theorem_3_7_modQ_deterministic_lb {p q : Nat} [Fact p.Prime]
    (hq : q.Prime) (hne : p ≠ q) (d k : Nat) (hk : 1 ≤ k) :
    ∃ N₀ : Nat, ∀ n ≥ N₀, ∀ proto : AC0pCompressionProtocol n p,
      proto.maxDepth ≤ d →
      proto.maxSize ≤ n ^ k →
      proto.maxArity ≤ n ^ k →
      (∀ x : Cube n, proto.eval x = modQZeroBool q n x) →
      (n : ℝ) / (Real.log (n : ℝ)) ^ (2 * d + 9) ≤ (proto.cost : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := os15_lemma_3_6_exact (p := p) hq hne (d + 1) (k + 2) (by omega)
  refine ⟨max N₁ 16, fun n hn proto hdep hsz har hev => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn16 : 16 ≤ n := (le_max_right _ _).trans hn
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
    have hl := Real.log_le_log (by norm_num) h4
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow] at hl
    push_cast at hl; linarith [real_log_two_ge_half]
  by_cases hbig : n ≤ proto.cost
  · have h1 : (n : ℝ) / (Real.log (n : ℝ)) ^ (2 * d + 9) ≤ (n : ℝ) :=
      div_le_self (Nat.cast_nonneg n) (one_le_pow₀ hlog1)
    exact h1.trans (by exact_mod_cast hbig)
  · push Not at hbig
    obtain ⟨T, C, hT_le, hdisj, hCd, hCs, hCor⟩ := os15_prop_3_5_repaired proto
    have hC_sz : ∀ idx : Fin T, (C idx).size ≤ n ^ (k + 2) := by
      intro idx; rw [hCs idx]
      have hnk1 : 1 ≤ n ^ k := Nat.pow_pos (by omega)
      have hG : max 1 (2 * proto.maxArity + proto.maxSize) + 1 ≤ 4 * n ^ k := by
        have : max 1 (2 * proto.maxArity + proto.maxSize) ≤ 3 * n ^ k :=
          max_le (by omega) (by omega)
        omega
      calc proto.cost * (max 1 (2 * proto.maxArity + proto.maxSize) + 1) + 1
          ≤ (n - 1) * (4 * n ^ k) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul (by omega) hG) 1
        _ ≤ n * (4 * n ^ k) := by
            have : 1 ≤ 4 * n ^ k := by omega
            have hsub : (n - 1) * (4 * n ^ k) + (4 * n ^ k) = n * (4 * n ^ k) := by
              calc (n - 1) * (4 * n ^ k) + 4 * n ^ k
                  = ((n - 1) + 1) * (4 * n ^ k) := by ring
                _ = n * (4 * n ^ k) := by rw [Nat.sub_add_cancel (by omega)]
            omega
        _ ≤ n * (n * n ^ k) := Nat.mul_le_mul_left n (Nat.mul_le_mul_right (n ^ k) (by omega))
        _ = n ^ (k + 2) := by ring
    obtain ⟨hT1, hlb⟩ := hN₁ n hn1 C hdisj
      (fun idx => (hCd idx).trans (Nat.add_le_add_right hdep 1)) hC_sz
      (fun x => (hCor x).trans (hev x))
    have hexp : 2 * (d + 1) + os15Lemma36Const = 2 * d + 9 := by
      dsimp only [os15Lemma36Const]; omega
    rw [hexp] at hlb
    exact hlb.trans (log2_le_of_le_two_pow hT1 hT_le)

/-- **Headline `Theorem 1.1(i) / Theorem 3.7(i)` — `Majority_N` Deterministic `AC⁰_d[p]`-Incompressibility:**
For **every** prime `p`, every depth `d : Nat`, and every polynomial size exponent `k ≥ 1`, there
exists `N₀ : Nat` such that for all `N ≥ N₀` (both even and odd), every deterministic
`AC⁰_d[p]`-compression protocol `proto` computing `Majority_N` (`majBool N`) with
`proto.maxDepth ≤ d`, `proto.maxSize ≤ N^k`, and `proto.maxArity ≤ N^k` has communication cost
`(N : ℝ) / (Real.log (N : ℝ)) ^ (2 * d + os15Thm37Const) ≤ (proto.cost : ℝ)`. -/
theorem os15_theorem_3_7_majority_deterministic_lb {p : Nat} [Fact p.Prime]
    (d k : Nat) (hk : 1 ≤ k) :
    ∃ N₀ : Nat, ∀ N ≥ N₀, ∀ proto : AC0pCompressionProtocol N p,
      proto.maxDepth ≤ d →
      proto.maxSize ≤ N ^ k →
      proto.maxArity ≤ N ^ k →
      (∀ x : Cube N, proto.eval x = majBool N x) →
      (N : ℝ) / (Real.log (N : ℝ)) ^ (2 * d + os15Thm37Const) ≤ (proto.cost : ℝ) := by
  let q : Nat := if p = 2 then 3 else 2
  have hq_prime : q.Prime := by dsimp only [q]; split_ifs <;> decide
  have hp_ne_q : p ≠ q := by dsimp only [q]; split_ifs with hp2 <;> omega
  obtain ⟨N₁, hN₁⟩ := os15_theorem_3_7_modQ_deterministic_lb (p := p) hq_prime hp_ne_q
    d (2 * k + 2) (by omega)
  obtain ⟨N₂, hN₂⟩ := exists_nat_threshold_polylog_le_sqrt 1 16 (A := 1) (by norm_num)
  refine ⟨max (2 * N₁ + 32) (2 * N₂ + 32), fun N hN proto hdep hsz har hev => ?_⟩
  obtain ⟨n, hn_def⟩ : ∃ n : Nat, n = N / 2 := ⟨N / 2, rfl⟩
  have hn_N1 : N₁ ≤ n := by have := (le_max_left _ _).trans hN; omega
  have hn_N2 : N₂ ≤ n := by have := (le_max_right _ _).trans hN; omega
  have hn16 : 16 ≤ n := by have := (le_max_left _ _).trans hN; omega
  have hN2n1 : N ≤ 2 * n + 1 := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨_, hlog_n_16, _⟩ := hN₂ n hn_N2
  have hN_le_3n : (N : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast (show N ≤ 3 * n by omega)
  have hlog_n_le_N : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hn_pos_r (by exact_mod_cast (show n ≤ N by omega))
  have hN_le_n2 : N ≤ n ^ 2 := by
    have : N ≤ n * n := by nlinarith only [hn16, hN2n1]
    simpa [sq] using this
  have hproto2n_exists : ∃ proto₂ : AC0pCompressionProtocol (2 * n) p,
      proto₂.cost ≤ proto.cost ∧
      proto₂.maxDepth ≤ d ∧
      proto₂.maxSize ≤ 3 * N ^ k ∧
      proto₂.maxArity ≤ N ^ k ∧
      (∀ y : Cube (2 * n), proto₂.eval y = majBool (2 * n) y) := by
    by_cases heven : N % 2 = 0
    · have hN_eq : N = 2 * n := by omega
      subst hN_eq
      exact ⟨proto, le_refl _, hdep, hsz.trans (by omega), har, hev⟩
    · have hN_eq : N = 2 * n + 1 := by omega
      subst hN_eq
      obtain ⟨hc, hd, hs, ha, hev'⟩ := maj_even_from_odd_protocol_spec proto
      refine ⟨maj_even_from_odd_protocol proto, hc, hd.trans hdep, ?_, ha.trans har, fun y => ?_⟩
      · omega
      · rw [hev' y, hev (appendTrue2n y), majBool_appendTrue2n y]
  obtain ⟨proto₂, hc2, hd2, hs2, ha2, hev2⟩ := hproto2n_exists
  obtain ⟨protoMod, hcm, _, hdm, hsm, ham, hevm⟩ :=
    os15_prop_3_2_zero_depth_bob_padding proto₂ hev2 (modQZeroBool_isSymmetric q n)
  have hNk_le : N ^ k ≤ n ^ (2 * k) := by
    calc N ^ k ≤ (n ^ 2) ^ k := Nat.pow_le_pow_left hN_le_n2 k
      _ = n ^ (2 * k) := (pow_mul n 2 k).symm
  have hsm_bound : protoMod.maxSize ≤ n ^ (2 * k + 2) := by
    calc protoMod.maxSize ≤ 2 * proto₂.maxArity + proto₂.maxSize := hsm
      _ ≤ 5 * N ^ k := by omega
      _ ≤ n ^ 2 * n ^ (2 * k) := Nat.mul_le_mul (by
          calc 5 ≤ 16 ^ 2 := by decide
            _ ≤ n ^ 2 := Nat.pow_le_pow_left hn16 2) hNk_le
      _ = n ^ (2 * k + 2) := by rw [← pow_add, Nat.add_comm]
  have ham_bound : protoMod.maxArity ≤ n ^ (2 * k + 2) :=
    (ham.trans ha2).trans (hNk_le.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hmod_lb := hN₁ n hn_N1 protoMod (hdm.trans hd2) hsm_bound ham_bound hevm
  obtain ⟨hK1, hK_log⟩ := clog_succ_le_four_log hn16
  let K := Nat.clog 2 (n + 1)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hcm_r : (protoMod.cost : ℝ) ≤ (K : ℝ) * (proto.cost : ℝ) := by
    exact_mod_cast (hcm.trans (Nat.mul_le_mul_left K hc2))
  have hstep : (K : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ (2 * d + os15Thm37Const)) ≤
      (n : ℝ) / (Real.log (n : ℝ)) ^ (2 * d + 9) := by
    have hlogN_ge_n : (Real.log (n : ℝ)) ^ (2 * d + 11) ≤
        (Real.log (N : ℝ)) ^ (2 * d + os15Thm37Const) := by
      dsimp only [os15Thm37Const]
      exact pow_le_pow_left₀ (by linarith) hlog_n_le_N _
    have h1 : (N : ℝ) / (Real.log (N : ℝ)) ^ (2 * d + os15Thm37Const) ≤
        (3 * (n : ℝ)) / (Real.log (n : ℝ)) ^ (2 * d + 11) :=
      div_le_div₀ (by positivity) hN_le_3n (by positivity) hlogN_ge_n
    calc (K : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ (2 * d + os15Thm37Const))
        ≤ (4 * Real.log (n : ℝ)) * ((3 * (n : ℝ)) / (Real.log (n : ℝ)) ^ (2 * d + 11)) :=
          mul_le_mul hK_log h1 (by positivity) (by positivity)
      _ = ((12 * Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 2) *
            ((n : ℝ) / (Real.log (n : ℝ)) ^ (2 * d + 9)) := by
          have hlog_ne : Real.log (n : ℝ) ≠ 0 := by linarith
          rw [show 2 * d + 11 = 2 + (2 * d + 9) by omega, pow_add]
          field_simp [hlog_ne]; ring
      _ ≤ 1 * ((n : ℝ) / (Real.log (n : ℝ)) ^ (2 * d + 9)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_one (by positivity)]
          nlinarith only [hlog_n_16]
      _ = (n : ℝ) / (Real.log (n : ℝ)) ^ (2 * d + 9) := one_mul _
  exact le_of_mul_le_mul_left (hstep.trans (hmod_lb.trans hcm_r)) hK_pos

private theorem amp_steps_for_target {q K : Nat} (hq2 : 2 ≤ q) (hK1 : 1 ≤ K) :
    let t := 6 * (Nat.clog 2 (80 * q * K) + 1)
    (K : ℝ) * ((2 / 3 : ℝ) * (8 / 9 : ℝ) ^ t) ≤ 1 / (20 * (q : ℝ)) := by
  intro t
  let m := Nat.clog 2 (80 * q * K) + 1
  have h89_6 : (8 / 9 : ℝ) ^ 6 ≤ 1 / 2 := by norm_num
  have hpow_le : (8 / 9 : ℝ) ^ t ≤ (1 / 2 : ℝ) ^ m := by
    have ht_eq : t = 6 * m := rfl
    rw [ht_eq, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) h89_6 m
  have h2m_ge : (80 * (q : ℝ) * (K : ℝ)) ≤ (2 : ℝ) ^ m := by
    have hnat : 80 * q * K ≤ 2 ^ m :=
      (Nat.le_pow_clog (by decide : 1 < 2) (80 * q * K)).trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    exact_mod_cast hnat
  have hhalf_m : (1 / 2 : ℝ) ^ m ≤ 1 / (80 * (q : ℝ) * (K : ℝ)) := by
    rw [one_div_pow]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
    exact one_div_le_one_div_of_le (by positivity) h2m_ge
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc (K : ℝ) * ((2 / 3 : ℝ) * (8 / 9 : ℝ) ^ t)
      ≤ (K : ℝ) * ((2 / 3 : ℝ) * (1 / (80 * (q : ℝ) * (K : ℝ)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hpow_le.trans hhalf_m) (by norm_num))
          (Nat.cast_nonneg K)
    _ = 1 / (120 * (q : ℝ)) := by field_simp [hq_ne, hK_ne]; ring
    _ ≤ 1 / (20 * (q : ℝ)) := by
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
        exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- **`Theorem 3.8` for `MOD_q` (`os15_theorem_3_8_modQ_randomized_lb`, `q ∈ {2, 3}`):**
For any prime `p` and `q ∈ {2, 3}` with `p ≠ q`, depth `d : Nat`, and polynomial size exponent
`k ≥ 1`, for all `n ≥ N₀`, every `1/3`-error randomized `AC⁰_d[p]`-compression protocol `rproto`
computing `MOD_q^n` (`modQZeroBool q n`) with `rproto.maxDepth ≤ d`, `rproto.maxSize ≤ n^k`, and
`rproto.maxArity ≤ n^k` satisfies `√n / (log n)^(d + 9) ≤ rproto.maxCost`. -/
theorem os15_theorem_3_8_modQ_randomized_lb {p q : Nat} [Fact p.Prime]
    (hq : q = 2 ∨ q = 3) (hne : p ≠ q) (d k : Nat) (hk : 1 ≤ k) :
    ∃ N₀ : Nat, ∀ n ≥ N₀, ∀ rproto : RandomizedAC0pCompressionProtocol n p,
      rproto.maxDepth ≤ d →
      rproto.maxSize ≤ n ^ k →
      rproto.maxArity ≤ n ^ k →
      rproto.HasWorstCaseError (modQZeroBool q n) (1 / 3) →
      Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ (d + 9) ≤ (rproto.maxCost : ℝ) := by
  have hq2 : 2 ≤ q := by rcases hq with rfl | rfl <;> decide
  have hq_le3 : q ≤ 3 := by rcases hq with rfl | rfl <;> decide
  obtain ⟨N₁, hN₁⟩ := os15_lemma_3_6_avg_case_q_two_or_three (p := p) hq hne (d + 1) (k + 2)
    (by omega)
  obtain ⟨N₂, hN₂⟩ := exists_nat_threshold_polylog_le_sqrt 1 200 (A := 1) (by norm_num)
  refine ⟨max N₁ (max N₂ 64), fun n hn rproto hdep hsz har herr => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn64 : 64 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  obtain ⟨_, hlog200, _⟩ := hN₂ n hn2
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith
  let t : Nat := 6 * (Nat.clog 2 (80 * q * 1) + 1)
  have ht_le : 2 * t + 1 ≤ 150 := by
    have hq80 : 80 * q * 1 ≤ 256 := by omega
    have hc : Nat.clog 2 (80 * q * 1) ≤ 8 :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
    dsimp only [t]; omega
  obtain ⟨hc_amp, hd_amp, hs_amp, ha_amp, herr_amp⟩ := amplifyRandomizedProtocol_spec rproto t herr
  have hγ_le : (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ t ≤ 1 / (20 * (q : ℝ)) := by
    simpa only [Nat.cast_one, one_mul] using amp_steps_for_target hq2 (le_refl 1)
  obtain ⟨proto, hc_det, hd_det, hs_det, ha_det, herr_det⟩ :=
    randomized_to_avg_case_deterministic (amplifyRandomizedProtocol rproto t) herr_amp
  by_cases hbig : n ≤ proto.cost
  · have hsqrt_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; nlinarith only [hn_ge1])
        (by positivity)
    have h1 : Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ (d + 9) ≤
        (n : ℝ) / (Real.log (n : ℝ)) :=
      div_le_div₀ (Nat.cast_nonneg n) hsqrt_le_n (by linarith)
        ((pow_one (Real.log (n : ℝ))).symm.le.trans (pow_le_pow_right₀ hlog1 (by omega)))
    have h2 : (2 * t + 1 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (n : ℝ) := by
      calc (2 * t + 1 : ℝ) * ((n : ℝ) / Real.log (n : ℝ))
          = ((2 * t + 1 : ℝ) / Real.log (n : ℝ)) * (n : ℝ) := by
              have hlog_ne : Real.log (n : ℝ) ≠ 0 := by linarith
              field_simp [hlog_ne]
        _ ≤ 1 * (n : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
            rw [div_le_one (by linarith)]
            have : ((2 * t + 1 : Nat) : ℝ) ≤ 150 := by exact_mod_cast ht_le
            push_cast at this; linarith
        _ = (n : ℝ) := one_mul _
    have hc_r : (proto.cost : ℝ) ≤ ((2 * t + 1 : Nat) : ℝ) * (rproto.maxCost : ℝ) := by
      exact_mod_cast (hc_det.trans hc_amp)
    have h3 : ((2 * t + 1 : Nat) : ℝ) * (Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ (d + 9)) ≤
        ((2 * t + 1 : Nat) : ℝ) * (rproto.maxCost : ℝ) := by
      have hpos_2t : (0 : ℝ) ≤ ((2 * t + 1 : Nat) : ℝ) := Nat.cast_nonneg _
      have hp1 := mul_le_mul_of_nonneg_left h1 hpos_2t
      push_cast at hp1 ⊢
      exact (hp1.trans h2).trans ((show (n : ℝ) ≤ (proto.cost : ℝ) by exact_mod_cast hbig).trans
        (by push_cast at hc_r; exact hc_r))
    exact le_of_mul_le_mul_left h3 (by positivity)
  · push Not at hbig
    obtain ⟨T, C, hT_le, hdisj, hCd, hCs, hCor⟩ := os15_prop_3_5_repaired proto
    have hC_sz : ∀ idx : Fin T, (C idx).size ≤ n ^ (k + 2) := by
      intro idx; rw [hCs idx]
      have hsd : proto.maxSize ≤ n ^ k := (hs_det.trans hs_amp).trans hsz
      have had : proto.maxArity ≤ n ^ k := (ha_det.trans ha_amp).trans har
      have hnk1 : 1 ≤ n ^ k := Nat.pow_pos (by omega)
      have hG : max 1 (2 * proto.maxArity + proto.maxSize) + 1 ≤ 4 * n ^ k := by
        have : max 1 (2 * proto.maxArity + proto.maxSize) ≤ 3 * n ^ k :=
          max_le (by omega) (by omega)
        omega
      calc proto.cost * (max 1 (2 * proto.maxArity + proto.maxSize) + 1) + 1
          ≤ (n - 1) * (4 * n ^ k) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul (by omega) hG) 1
        _ ≤ n * (4 * n ^ k) := by
            have hsub : (n - 1) * (4 * n ^ k) + (4 * n ^ k) = n * (4 * n ^ k) := by
              calc (n - 1) * (4 * n ^ k) + 4 * n ^ k
                  = ((n - 1) + 1) * (4 * n ^ k) := by ring
                _ = n * (4 * n ^ k) := by rw [Nat.sub_add_cancel (by omega)]
            omega
        _ ≤ n * (n * n ^ k) := Nat.mul_le_mul_left n (Nat.mul_le_mul_right (n ^ k) (by omega))
        _ = n ^ (k + 2) := by ring
    have herr_C : ((Finset.univ.filter (fun x : Cube n =>
        disjointOrEval C x ≠ modQZeroBool q n x)).card : ℝ) ≤
        ((2 / 3 : ℝ) * (8 / 9 : ℝ) ^ t) * (2 : ℝ) ^ n := by
      have heq : Finset.univ.filter (fun x : Cube n =>
          disjointOrEval C x ≠ modQZeroBool q n x) =
          Finset.univ.filter (fun x : Cube n => proto.eval x ≠ modQZeroBool q n x) := by
        ext x; simp [hCor x]
      rw [heq]; exact herr_det
    obtain ⟨hT1, hlb'⟩ := hN₁ n hn1 C hdisj
      (fun idx => (hCd idx).trans (Nat.add_le_add_right ((hd_det.trans hd_amp).trans hdep) 1))
      hC_sz hγ_le herr_C
    have hexp : (d + 1) + os15Lemma36Const = d + 8 := rfl
    rw [hexp] at hlb'
    have hcost_lb : Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ (d + 8) ≤
        ((2 * t + 1 : Nat) : ℝ) * (rproto.maxCost : ℝ) :=
      (hlb'.trans (log2_le_of_le_two_pow hT1 hT_le)).trans
        (by exact_mod_cast (hc_det.trans hc_amp))
    have hstep : ((2 * t + 1 : Nat) : ℝ) *
        (Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ (d + 9)) ≤
        Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ (d + 8) := by
      calc ((2 * t + 1 : Nat) : ℝ) * (Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ (d + 9))
          = (((2 * t + 1 : Nat) : ℝ) / Real.log (n : ℝ)) *
              (Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ (d + 8)) := by
              have hlog_ne : Real.log (n : ℝ) ≠ 0 := by linarith
              rw [pow_succ']; field_simp [hlog_ne]
        _ ≤ 1 * (Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ (d + 8)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [div_le_one (by linarith)]
            have : ((2 * t + 1 : Nat) : ℝ) ≤ 150 := by exact_mod_cast ht_le
            linarith
        _ = Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ (d + 8) := one_mul _
    exact le_of_mul_le_mul_left (hstep.trans hcost_lb) (by positivity)

/-- **Headline `Theorem 1.3 / Theorem 3.8` — `Majority_N` Randomized `AC⁰_d[p]`-Incompressibility:**
For **every** prime `p`, every depth `d : Nat`, and every polynomial size exponent `k ≥ 1`, there
exists `N₀ : Nat` such that for all `N ≥ N₀` (both even and odd), every `1/3`-error randomized
`AC⁰_d[p]`-compression protocol `rproto` computing `Majority_N` (`majBool N`) with
`rproto.maxDepth ≤ d`, `rproto.maxSize ≤ N^k`, and `rproto.maxArity ≤ N^k` has communication cost
`Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ (d + os15Thm38Const) ≤ (rproto.maxCost : ℝ)`. -/
theorem os15_theorem_3_8_majority_randomized_lb {p : Nat} [Fact p.Prime]
    (d k : Nat) (hk : 1 ≤ k) :
    ∃ N₀ : Nat, ∀ N ≥ N₀, ∀ rproto : RandomizedAC0pCompressionProtocol N p,
      rproto.maxDepth ≤ d →
      rproto.maxSize ≤ N ^ k →
      rproto.maxArity ≤ N ^ k →
      rproto.HasWorstCaseError (majBool N) (1 / 3) →
      Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ (d + os15Thm38Const) ≤ (rproto.maxCost : ℝ) := by
  let q : Nat := if p = 2 then 3 else 2
  have hq_23 : q = 2 ∨ q = 3 := by dsimp only [q]; split_ifs <;> simp
  have hq2 : 2 ≤ q := by rcases hq_23 with h | h <;> omega
  have hq3 : q ≤ 3 := by rcases hq_23 with h | h <;> omega
  have hp_ne_q : p ≠ q := by dsimp only [q]; split_ifs with hp2 <;> omega
  obtain ⟨N₁, hN₁⟩ := os15_lemma_3_6_avg_case_q_two_or_three (p := p) hq_23 hp_ne_q
    (d + 1) (2 * k + 4) (by omega)
  obtain ⟨N₂, hN₂⟩ := exists_nat_threshold_polylog_le_sqrt 1 4000 (A := 1) (by norm_num)
  refine ⟨max (2 * N₁ + 128) (2 * N₂ + 128), fun N hN rproto hdep hsz har herr => ?_⟩
  obtain ⟨n, hn_def⟩ : ∃ n : Nat, n = N / 2 := ⟨N / 2, rfl⟩
  have hn1 : N₁ ≤ n := by have := (le_max_left _ _).trans hN; omega
  have hn2 : N₂ ≤ n := by have := (le_max_right _ _).trans hN; omega
  have hn64 : 64 ≤ n := by have := (le_max_left _ _).trans hN; omega
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨_, hlog4000, _⟩ := hN₂ n hn2
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith
  have hlog_n_le_N : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hn_pos_r (by exact_mod_cast (show n ≤ N by omega))
  have hsqrtN_le_2 : Real.sqrt (N : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have hN_le_4n : (N : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast (show N ≤ 4 * n by omega)
    have hsq : (Real.sqrt (N : ℝ)) ^ 2 ≤ (2 * Real.sqrt (n : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg N), mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hrproto2n_exists : ∃ rp₂ : RandomizedAC0pCompressionProtocol (2 * n) p,
      rp₂.maxCost ≤ rproto.maxCost ∧
      rp₂.maxDepth ≤ d ∧
      rp₂.maxSize ≤ 3 * N ^ k ∧
      rp₂.maxArity ≤ N ^ k ∧
      rp₂.HasWorstCaseError (majBool (2 * n)) (1 / 3) := by
    by_cases heven : N % 2 = 0
    · have hN_eq : N = 2 * n := by omega
      subst hN_eq
      exact ⟨rproto, le_refl _, hdep, hsz.trans (by omega), har, herr⟩
    · have hN_eq : N = 2 * n + 1 := by omega
      subst hN_eq
      obtain ⟨hc, hd, hs, ha, he⟩ := randomized_maj_even_from_odd_spec rproto herr
      exact ⟨randomized_maj_even_from_odd rproto, hc, hd.trans hdep, by omega, ha.trans har, he⟩
  obtain ⟨rp₂, hc2, hd2, hs2, ha2, herr2⟩ := hrproto2n_exists
  let K := Nat.clog 2 (n + 1)
  obtain ⟨hK1, hK_log⟩ := clog_succ_le_four_log (show 16 ≤ n by omega)
  let t := 6 * (Nat.clog 2 (80 * q * K) + 1)
  have h2t_le : ((2 * t + 1 : Nat) : ℝ) ≤ 100 * Real.log (n : ℝ) := by
    have hclog_sub : Nat.clog 2 (80 * q * K) ≤ 9 + K := by
      have h2K : K ≤ 2 ^ K := le_of_lt (Nat.lt_two_pow_self)
      have hprod : 80 * q * K ≤ 2 ^ (9 + K) := by
        rw [pow_add]
        calc 80 * q * K ≤ 512 * 2 ^ K := Nat.mul_le_mul (by omega) h2K
          _ = 2 ^ 9 * 2 ^ K := by norm_num
      exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hprod
    have hnat_bound : 2 * t + 1 ≤ 12 * K + 121 := by dsimp only [t]; omega
    have hr_bound : ((2 * t + 1 : Nat) : ℝ) ≤ 12 * (K : ℝ) + 121 := by exact_mod_cast hnat_bound
    linarith
  obtain ⟨hc_amp, hd_amp, hs_amp, ha_amp, herr_amp⟩ := amplifyRandomizedProtocol_spec rp₂ t herr2
  obtain ⟨hc_pad, hd_pad, hs_pad, ha_pad, herr_pad⟩ :=
    randomized_bobUnaryPadProtocol_spec (amplifyRandomizedProtocol rp₂ t) herr_amp
      (fun w => decide (w % q = 0)) (fun _ => rfl)
  have hγ_le : (K : ℝ) * ((2 / 3 : ℝ) * (8 / 9 : ℝ) ^ t) ≤ 1 / (20 * (q : ℝ)) :=
    amp_steps_for_target hq2 hK1
  obtain ⟨proto, hc_det, hd_det, hs_det, ha_det, herr_det⟩ :=
    randomized_to_avg_case_deterministic
      (randomized_bobUnaryPadProtocol (amplifyRandomizedProtocol rp₂ t)
        (fun w => decide (w % q = 0))) herr_pad
  have hcost_chain : proto.cost ≤ K * (2 * t + 1) * rproto.maxCost := by
    calc proto.cost ≤ K * (amplifyRandomizedProtocol rp₂ t).maxCost := hc_det.trans hc_pad
      _ ≤ K * ((2 * t + 1) * rp₂.maxCost) := Nat.mul_le_mul_left K hc_amp
      _ ≤ K * ((2 * t + 1) * rproto.maxCost) :=
          Nat.mul_le_mul_left K (Nat.mul_le_mul_left (2 * t + 1) hc2)
      _ = K * (2 * t + 1) * rproto.maxCost := (Nat.mul_assoc _ _ _).symm
  have hfactor_pos : (0 : ℝ) < (K : ℝ) * ((2 * t + 1 : Nat) : ℝ) := by
    have : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
    positivity
  have hfactor_le : (K : ℝ) * ((2 * t + 1 : Nat) : ℝ) ≤ 400 * (Real.log (n : ℝ)) ^ 2 := by
    calc (K : ℝ) * ((2 * t + 1 : Nat) : ℝ)
        ≤ (4 * Real.log (n : ℝ)) * (100 * Real.log (n : ℝ)) :=
          mul_le_mul hK_log h2t_le (Nat.cast_nonneg _) (by linarith)
      _ = 400 * (Real.log (n : ℝ)) ^ 2 := by ring
  by_cases hbig : n ≤ proto.cost
  · have hsqrt_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; nlinarith only [hn_ge1])
        (by positivity)
    have h1 : (K : ℝ) * ((2 * t + 1 : Nat) : ℝ) *
        (Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ (d + os15Thm38Const)) ≤ (n : ℝ) := by
      have hpow3 : (Real.log (n : ℝ)) ^ 3 ≤ (Real.log (N : ℝ)) ^ (d + os15Thm38Const) := by
        dsimp only [os15Thm38Const]
        calc (Real.log (n : ℝ)) ^ 3 ≤ (Real.log (n : ℝ)) ^ (d + 11) :=
              pow_le_pow_right₀ hlog1 (by omega)
          _ ≤ (Real.log (N : ℝ)) ^ (d + 11) := pow_le_pow_left₀ (by linarith) hlog_n_le_N _
      have hdiv : Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ (d + os15Thm38Const) ≤
          (2 * (n : ℝ)) / (Real.log (n : ℝ)) ^ 3 :=
        div_le_div₀ (by positivity)
          (hsqrtN_le_2.trans (mul_le_mul_of_nonneg_left hsqrt_le_n (by norm_num)))
          (by positivity) hpow3
      calc (K : ℝ) * ((2 * t + 1 : Nat) : ℝ) *
            (Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ (d + os15Thm38Const))
          ≤ (400 * (Real.log (n : ℝ)) ^ 2) * ((2 * (n : ℝ)) / (Real.log (n : ℝ)) ^ 3) :=
            mul_le_mul hfactor_le hdiv (by positivity) (by positivity)
        _ = (800 / Real.log (n : ℝ)) * (n : ℝ) := by
            have hlog_ne : Real.log (n : ℝ) ≠ 0 := by linarith
            field_simp [hlog_ne]; ring
        _ ≤ 1 * (n : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
            rw [div_le_one (by linarith)]; linarith
        _ = (n : ℝ) := one_mul _
    have h2 : (n : ℝ) ≤ (K : ℝ) * ((2 * t + 1 : Nat) : ℝ) * (rproto.maxCost : ℝ) := by
      have hc_r : (proto.cost : ℝ) ≤
          (K : ℝ) * ((2 * t + 1 : Nat) : ℝ) * (rproto.maxCost : ℝ) := by
        exact_mod_cast hcost_chain
      exact (show (n : ℝ) ≤ (proto.cost : ℝ) by exact_mod_cast hbig).trans hc_r
    exact le_of_mul_le_mul_left (h1.trans h2) hfactor_pos
  · push Not at hbig
    obtain ⟨T, C, hT_le, hdisj, hCd, hCs, hCor⟩ := os15_prop_3_5_repaired proto
    have hN_le_n2 : N ≤ n ^ 2 := by
      have hN2n1 : N ≤ 2 * n + 1 := by omega
      have : N ≤ n * n := by nlinarith only [hn64, hN2n1]
      simpa [sq] using this
    have hNk_le : N ^ k ≤ n ^ (2 * k) := by
      calc N ^ k ≤ (n ^ 2) ^ k := Nat.pow_le_pow_left hN_le_n2 k
        _ = n ^ (2 * k) := (pow_mul n 2 k).symm
    have hC_sz : ∀ idx : Fin T, (C idx).size ≤ n ^ (2 * k + 4) := by
      intro idx; rw [hCs idx]
      have hsd : proto.maxSize ≤ 5 * N ^ k := by
        have h1 := hs_det.trans hs_pad
        have h2 := ha_amp.trans ha2
        have h3 := hs_amp.trans hs2
        omega
      have had : proto.maxArity ≤ N ^ k := ((ha_det.trans ha_pad).trans ha_amp).trans ha2
      have hnk1 : 1 ≤ N ^ k := Nat.pow_pos (by omega)
      have hG : max 1 (2 * proto.maxArity + proto.maxSize) + 1 ≤ 8 * n ^ (2 * k) := by
        have : max 1 (2 * proto.maxArity + proto.maxSize) ≤ 7 * N ^ k :=
          max_le (by omega) (by omega)
        have : 7 * N ^ k + 1 ≤ 8 * N ^ k := by omega
        calc max 1 (2 * proto.maxArity + proto.maxSize) + 1
            ≤ 8 * N ^ k := by omega
          _ ≤ 8 * n ^ (2 * k) := Nat.mul_le_mul_left 8 hNk_le
      calc proto.cost * (max 1 (2 * proto.maxArity + proto.maxSize) + 1) + 1
          ≤ (n - 1) * (8 * n ^ (2 * k)) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul (by omega) hG) 1
        _ ≤ n * (8 * n ^ (2 * k)) := by
            have : 1 ≤ 8 * n ^ (2 * k) := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
            have hsub : (n - 1) * (8 * n ^ (2 * k)) + 8 * n ^ (2 * k) =
                n * (8 * n ^ (2 * k)) := by
              calc (n - 1) * (8 * n ^ (2 * k)) + 8 * n ^ (2 * k)
                  = ((n - 1) + 1) * (8 * n ^ (2 * k)) := by ring
                _ = n * (8 * n ^ (2 * k)) := by rw [Nat.sub_add_cancel (by omega)]
            omega
        _ ≤ n * (n ^ 3 * n ^ (2 * k)) := by
            apply Nat.mul_le_mul_left n
            apply Nat.mul_le_mul_right
            calc 8 ≤ 64 ^ 3 := by decide
              _ ≤ n ^ 3 := Nat.pow_le_pow_left hn64 3
        _ = n ^ (2 * k + 4) := by ring
    have herr_C : ((Finset.univ.filter (fun x : Cube n =>
        disjointOrEval C x ≠ modQZeroBool q n x)).card : ℝ) ≤
        ((K : ℝ) * ((2 / 3 : ℝ) * (8 / 9 : ℝ) ^ t)) * (2 : ℝ) ^ n := by
      have heq : Finset.univ.filter (fun x : Cube n =>
          disjointOrEval C x ≠ modQZeroBool q n x) =
          Finset.univ.filter (fun x : Cube n => proto.eval x ≠ modQZeroBool q n x) := by
        ext x; simp [hCor x]
      rw [heq]; exact herr_det
    have hd_all : proto.maxDepth ≤ d :=
      (((hd_det.trans hd_pad).trans hd_amp).trans hd2)
    obtain ⟨hT1, hlb⟩ := hN₁ n hn1 C hdisj
      (fun idx => (hCd idx).trans (Nat.add_le_add_right hd_all 1))
      hC_sz hγ_le herr_C
    have hexp : (d + 1) + os15Lemma36Const = d + 8 := rfl
    rw [hexp] at hlb
    have hcost_lb : Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ (d + 8) ≤
        (K : ℝ) * ((2 * t + 1 : Nat) : ℝ) * (rproto.maxCost : ℝ) :=
      (hlb.trans (log2_le_of_le_two_pow hT1 hT_le)).trans (by exact_mod_cast hcost_chain)
    have hstep : (K : ℝ) * ((2 * t + 1 : Nat) : ℝ) *
        (Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ (d + os15Thm38Const)) ≤
        Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ (d + 8) := by
      have hpow : (Real.log (n : ℝ)) ^ (d + 11) ≤
          (Real.log (N : ℝ)) ^ (d + os15Thm38Const) := by
        dsimp only [os15Thm38Const]
        exact pow_le_pow_left₀ (by linarith) hlog_n_le_N _
      have hdiv : Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ (d + os15Thm38Const) ≤
          (2 * Real.sqrt (n : ℝ)) / (Real.log (n : ℝ)) ^ (d + 11) :=
        div_le_div₀ (by positivity) hsqrtN_le_2 (by positivity) hpow
      calc (K : ℝ) * ((2 * t + 1 : Nat) : ℝ) *
            (Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ (d + os15Thm38Const))
          ≤ (400 * (Real.log (n : ℝ)) ^ 2) *
              ((2 * Real.sqrt (n : ℝ)) / (Real.log (n : ℝ)) ^ (d + 11)) :=
            mul_le_mul hfactor_le hdiv (by positivity) (by positivity)
        _ = (800 / Real.log (n : ℝ)) * (Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ (d + 8)) := by
            have hlog_ne : Real.log (n : ℝ) ≠ 0 := by linarith
            rw [show d + 11 = 3 + (d + 8) by omega, pow_add]
            field_simp [hlog_ne]; ring
        _ ≤ 1 * (Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ (d + 8)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [div_le_one (by linarith)]; linarith
        _ = Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ (d + 8) := one_mul _
    exact le_of_mul_le_mul_left (hstep.trans hcost_lb) hfactor_pos

end PNP.OS15AC0pCompressionLowerBoundCore
