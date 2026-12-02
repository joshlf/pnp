/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.BFNWLowDegreeExtensionCore
import PNP.BFNWSubexpDerandomizationCore

/-!
# Instance Checkers, Publishable Proofs, and the BFNW Dichotomy

This module formalizes the collapse half of Babai, Fortnow, Nisan, and Wigderson,
*BPP has subexponential time simulations unless EXPTIME has publishable proofs*
(Computational Complexity 3(4), 1993), and combines it with the derandomization half from
`PNP.BFNWSubexpDerandomizationCore` into the main dichotomy.

The collapse rests on instance checkers in the sense of Blum and Kannan: a randomized oracle
procedure that, given an input `x` and an oracle `O` claimed to compute `L`, either outputs a
verdict about `L x` or reports failure. With the correct oracle it always outputs `L x`; with
any oracle it outputs the wrong verdict with probability at most `1/3`. If `L` additionally
has small circuits, Merlin can *publish* those circuits as a proof, and Arthur runs the
checker with oracle calls answered by evaluating Merlin's circuits.

## Main results

1. **Instance checkers (`InstanceChecker`).** Coins, a query-length bound, locality (the
   verdict depends only on oracle answers at lengths `≤ queryLen |x|`), completeness against
   the true language, and soundness against every oracle. Basic closure properties:
   `InstanceChecker.compl` (complements) and `InstanceChecker.ofDecider`.
2. **Publishable proofs (`instanceChecker_and_ppoly_implies_ma`).** If `L` has an instance
   checker and circuits of size `S m` at every length `m ≥ n₀`, then `L` has a Merlin–Arthur
   protocol (`CircuitMA`) whose proofs are lists of circuits of total size
   `∑_{m ≤ queryLen n} S m`, with perfect completeness and soundness error `1/3`, and whose
   verifier is exactly the checker run against Merlin's circuits (`checkerVerifier`).
   With polynomial bounds the protocol is polynomially bounded
   (`instanceChecker_and_polySize_implies_ma_poly`).
3. **Downward closure (`CircuitMA.ofReduction`).** Merlin–Arthur protocols pull back along
   length-regular many-one reductions, preserving polynomial bounds.
4. **`EXP ⊆ P/poly ⇒ EXP ⊆ MA` (`exp_in_ppoly_implies_exp_in_ma`).** Given an `EXP`-complete
   language with a polynomially bounded instance checker (packaged as
   `HasExpCompleteChecker`), polynomial-size circuits for it put every language of the class
   into polynomially bounded `CircuitMA`.
5. **The BFNW dichotomy (`bfnw_dichotomy`, `bfnw_main_dichotomy`,
   `bfnw_main_dichotomy_all_roots`).** Given the hardness-amplification reconstruction
   interface `BFNWAmplifier` (worst-case circuits for `L` from approximating circuits for the
   amplified functions), either `L` has small circuits at almost every length — and then the
   whole class collapses to `CircuitMA` — or the amplified functions are hard infinitely
   often, and then `IoSubexpDerandomizes k sz` holds. In the all-roots form: either the class
   is contained in `CircuitMA`, or for every `k ≥ 1` randomized circuits have
   infinitely-often simulations with seed length equal to the `k`-th root of the block length.

**Scope.** Running time is not modeled. `InstanceChecker.run`, the `CircuitMA` verifier, and
reductions are arbitrary functions; the theorems pin down the verifier as an explicit
composition (checker plus circuit evaluation, with a finite table for lengths below `n₀`),
and track proof sizes, coin counts, and query lengths exactly, but the claim that this
verifier runs in polynomial time when the checker does is a reading of the construction, not
a mechanized theorem. Note in particular that without a time bound every language has a
trivial checker (`InstanceChecker.ofDecider`), so `CircuitMA` is not by itself a complexity
class. The existence of an instance checker for an `EXP`-complete language (from
`MIP = NEXP` / `IP = PSPACE`-style arithmetization) and the hardness amplification
from worst case to `1/2 + ε` average case are hypotheses (`HasExpCompleteChecker`,
`BFNWAmplifier`); the algebraic worst-case-to-average-case step for low-degree extensions is
proved at the oracle level in `PNP.BFNWLowDegreeExtensionCore`.
-/

namespace PNP.BFNWPublishableProofsCollapse

open PNP.HardnessVsRandomnessNW
open PNP.NearMaxCircuitAndLinearBounds (B2Circuit B2Out HasB2Size ComputesB2Slice)
open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length)
open PNP.BFNWSubexpDerandomizationCore

/-- Binary words, as used throughout the circuit development. -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: Counting and polynomial bounds -/

section Bounds

/-- The number of coin strings `r ∈ {0,1}^k` on which the Boolean test `P` succeeds. -/
def coinCount (k : ℕ) (P : Word → Bool) : ℕ := ((wordsOfLen k).filter P).length

/-- A test that succeeds on every coin string succeeds on all `2^k` of them. -/
theorem coinCount_of_forall (k : ℕ) {P : Word → Bool} (hP : ∀ r, P r = true) :
    coinCount k P = 2 ^ k := by
  have : P = fun _ => true := funext hP
  rw [coinCount, this, List.filter_true, wordsOfLen_length]

/-- Pointwise equal tests have equal coin counts. -/
theorem coinCount_congr (k : ℕ) {P Q : Word → Bool} (h : ∀ r, P r = Q r) :
    coinCount k P = coinCount k Q := by
  rw [coinCount, coinCount, funext h]

/-- A function `ℕ → ℕ` is polynomially bounded if `f n ≤ c (n + 1)^k` for some `c, k`. -/
def PolyBounded (f : ℕ → ℕ) : Prop := ∃ c k : ℕ, ∀ n, f n ≤ c * (n + 1) ^ k

/-- If `g n ≤ c (n + 1)^k` then `g n + 1 ≤ (c + 1) (n + 1)^k`. -/
theorem succ_le_of_polyBound {g : ℕ → ℕ} {c k : ℕ} (h : ∀ n, g n ≤ c * (n + 1) ^ k) (n : ℕ) :
    g n + 1 ≤ (c + 1) * (n + 1) ^ k := by
  have h1 : 1 ≤ (n + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have := h n
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Polynomially bounded functions are closed under composition. -/
theorem PolyBounded.comp {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun n => f (g n)) := by
  obtain ⟨c, k, hf⟩ := hf
  obtain ⟨c', k', hg⟩ := hg
  refine ⟨c * (c' + 1) ^ k, k' * k, fun n => ?_⟩
  calc f (g n) ≤ c * (g n + 1) ^ k := hf _
    _ ≤ c * ((c' + 1) * (n + 1) ^ k') ^ k :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left (succ_le_of_polyBound hg n) k)
    _ = c * (c' + 1) ^ k * (n + 1) ^ (k' * k) := by rw [mul_pow, ← pow_mul]; ring

/-- The total size `∑_{m ≤ Q n} c (m + 1)^k` of a list of polynomial-size circuits for all
lengths up to a polynomially bounded `Q n` is polynomially bounded. -/
theorem PolyBounded.sum_range {Q : ℕ → ℕ} (hQ : PolyBounded Q) (c k : ℕ) :
    PolyBounded (fun n => ∑ m ∈ Finset.range (Q n + 1), c * (m + 1) ^ k) := by
  obtain ⟨c', k', hQ⟩ := hQ
  refine ⟨c * (c' + 1) ^ (k + 1), k' * (k + 1), fun n => ?_⟩
  have hB := succ_le_of_polyBound hQ n
  set B := (c' + 1) * (n + 1) ^ k'
  calc ∑ m ∈ Finset.range (Q n + 1), c * (m + 1) ^ k
      ≤ ∑ _m ∈ Finset.range (Q n + 1), c * (Q n + 1) ^ k := by
        refine Finset.sum_le_sum fun m hm => ?_
        have : m + 1 ≤ Q n + 1 := by rw [Finset.mem_range] at hm; omega
        exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left this k)
    _ = (Q n + 1) * (c * (Q n + 1) ^ k) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ B * (c * B ^ k) :=
        Nat.mul_le_mul hB (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hB k))
    _ = c * B ^ (k + 1) := by ring
    _ = c * (c' + 1) ^ (k + 1) * (n + 1) ^ (k' * (k + 1)) := by
        simp only [B]; rw [mul_pow, ← pow_mul]; ring

end Bounds

/-! ## Section 2: Instance checkers -/

section InstanceCheckers

/-- **Instance checker for `L` (Blum–Kannan).** A randomized oracle procedure `run O x r`
using `coins |x|` coins, querying the oracle only on words of length `≤ queryLen |x|`, and
returning `some b` (a verdict) or `none` (failure), such that
* with the true oracle `L` it always returns `some (L x)`, and
* with any oracle `O` it returns the wrong verdict `some (!L x)` on at most a third of the
  coin strings. -/
structure InstanceChecker (L : Word → Bool) where
  -- The number of coins used on inputs of length `n`.
  coins : ℕ → ℕ
  -- The maximal length of an oracle query on inputs of length `n`.
  queryLen : ℕ → ℕ
  -- The checker: oracle, input, coins ↦ verdict or failure.
  run : (Word → Bool) → Word → Word → Option Bool
  -- The checker reads the oracle only at lengths `≤ queryLen |x|`.
  isLocal : ∀ (O O' : Word → Bool) (x r : Word),
    (∀ w : Word, w.length ≤ queryLen x.length → O w = O' w) → run O x r = run O' x r
  -- With the correct oracle the checker outputs the correct verdict.
  complete : ∀ x r : Word, run L x r = some (L x)
  -- With any oracle the checker outputs the wrong verdict with probability `≤ 1/3`.
  sound : ∀ (O : Word → Bool) (x : Word),
    3 * coinCount (coins x.length) (fun r => run O x r == some (!L x)) ≤ 2 ^ coins x.length

/-- An instance checker is polynomially bounded if its coin count and query length are. -/
def InstanceChecker.IsPolyBounded {L : Word → Bool} (IC : InstanceChecker L) : Prop :=
  PolyBounded IC.coins ∧ PolyBounded IC.queryLen

/-- **The oracle-free checker.** A procedure that decides `L` directly is an instance checker
with no coins and no queries. Because running time is not modeled here, this shows that the
existence of a checker carries content only together with an efficiency requirement. -/
def InstanceChecker.ofDecider (L : Word → Bool) : InstanceChecker L where
  coins := fun _ => 0
  queryLen := fun _ => 0
  run := fun _ x _ => some (L x)
  isLocal := fun _ _ _ _ _ => rfl
  complete := fun _ _ => rfl
  sound := fun O x => by
    have : coinCount 0 (fun _ => some (L x) == some (!L x)) = 0 := by
      cases L x <;> rfl
    simp only [this]
    omega

/-- **Complement closure.** From a checker for `L`, answering queries by negating the oracle
and negating the verdict gives a checker for the complement of `L` with the same coins and
query lengths. -/
def InstanceChecker.compl {L : Word → Bool} (IC : InstanceChecker L) :
    InstanceChecker (fun w => !L w) where
  coins := IC.coins
  queryLen := IC.queryLen
  run := fun O x r => (IC.run (fun w => !O w) x r).map (fun b => !b)
  isLocal := fun O O' x r h => by
    rw [IC.isLocal (fun w => !O w) (fun w => !O' w) x r (fun w hw => by rw [h w hw])]
  complete := fun x r => by
    have hL : (fun w => !(!L w)) = L := funext fun w => Bool.not_not _
    simp only [hL, IC.complete x r, Option.map_some]
  sound := fun O x => by
    refine le_trans (le_of_eq ?_) (IC.sound (fun w => !O w) x)
    congr 1
    refine coinCount_congr _ fun r => ?_
    cases h : IC.run (fun w => !O w) x r with
    | none => rfl
    | some b => cases b <;> cases L x <;> rfl

end InstanceCheckers

/-! ## Section 3: Merlin–Arthur protocols with published circuits -/

section CircuitMerlinArthur

/-- Answer a query `w` by evaluating the `|w|`-th circuit of the list `π` on `w`
(`false` if the list is too short). -/
def circuitOracle (π : List B2Circuit) (w : Word) : Bool :=
  match π[w.length]? with
  | some C => C.eval w
  | none => false

/-- Patch an oracle with the true language `L` below length `n₀` (a finite table). -/
def patchOracle (n₀ : ℕ) (L O : Word → Bool) (w : Word) : Bool :=
  if w.length < n₀ then L w else O w

/-- The total gate count of a list of circuits. -/
def totalSize (π : List B2Circuit) : ℕ := (π.map B2Circuit.size).sum

/-- **Merlin–Arthur protocol with circuit proofs.** On input `x`, Merlin sends a list of
circuits `π`, Arthur flips `coins |x|` coins and runs `verify x π r`. Completeness: for
`x ∈ L` some proof of total size `≤ proofSize |x|` is accepted with probability `≥ 2/3`.
Soundness: for `x ∉ L` every proof is accepted with probability `≤ 1/3`. -/
structure CircuitMA (L : Word → Bool) where
  -- The number of Arthur's coins on inputs of length `n`.
  coins : ℕ → ℕ
  -- The bound on the total size of Merlin's honest proof on inputs of length `n`.
  proofSize : ℕ → ℕ
  -- Arthur's verdict on input, proof, and coins.
  verify : Word → List B2Circuit → Word → Bool
  -- Completeness with probability `≥ 2/3` for a size-bounded proof.
  complete : ∀ x : Word, L x = true → ∃ π : List B2Circuit,
    totalSize π ≤ proofSize x.length ∧
      2 * 2 ^ coins x.length ≤ 3 * coinCount (coins x.length) (verify x π)
  -- Soundness error `≤ 1/3` against every proof.
  sound : ∀ x : Word, L x = false → ∀ π : List B2Circuit,
    3 * coinCount (coins x.length) (verify x π) ≤ 2 ^ coins x.length

/-- A circuit Merlin–Arthur protocol is polynomially bounded if its coin count and proof size
are polynomially bounded. -/
def CircuitMA.IsPolyBounded {L : Word → Bool} (M : CircuitMA L) : Prop :=
  PolyBounded M.coins ∧ PolyBounded M.proofSize

/-- `L` has a polynomially bounded circuit Merlin–Arthur protocol. -/
def InCircuitMA (L : Word → Bool) : Prop := ∃ M : CircuitMA L, M.IsPolyBounded

/-- `L` has circuits of size `S m` at every length `m ≥ n₀` for some `n₀`. -/
def SizeAE (L : Word → Bool) (S : ℕ → ℕ) : Prop :=
  ∃ n₀ : ℕ, ∀ m : ℕ, n₀ ≤ m → HasB2Size L m (S m)

/-- **The publishable-proof verifier.** Arthur runs the instance checker, answering oracle
queries of length `< n₀` from the finite table of `L` and all longer queries by evaluating
Merlin's circuits, and accepts iff the checker returns the verdict `true`. -/
def checkerVerifier {L : Word → Bool} (IC : InstanceChecker L) (n₀ : ℕ) :
    Word → List B2Circuit → Word → Bool :=
  fun x π r => IC.run (patchOracle n₀ L (circuitOracle π)) x r == some true

/-- The empty circuit on `m` inputs, used as a placeholder below length `n₀`. -/
def placeholderCircuit (m : ℕ) : B2Circuit := ⟨m, [], B2Out.const false⟩

/-- For every `N`, Merlin can assemble a list of `N` circuits whose `m`-th entry computes `L`
on length `m` whenever `n₀ ≤ m`, with gate count at most `S m`. -/
theorem exists_publishable_proof {L : Word → Bool} {S : ℕ → ℕ} {n₀ : ℕ}
    (hS : ∀ m : ℕ, n₀ ≤ m → HasB2Size L m (S m)) (N : ℕ) :
    ∃ π : List B2Circuit, π.length = N ∧ totalSize π ≤ ∑ m ∈ Finset.range N, S m ∧
      ∀ (m : ℕ) (hm : m < π.length), n₀ ≤ m → ComputesB2Slice π[m] L m := by
  have hpick : ∀ m : Fin N, ∃ C : B2Circuit, C.size ≤ S m ∧ (n₀ ≤ m → ComputesB2Slice C L m) := by
    intro m
    by_cases hm : n₀ ≤ (m : ℕ)
    · obtain ⟨C, hCsz, hC⟩ := hS m hm
      exact ⟨C, hCsz, fun _ => hC⟩
    · exact ⟨placeholderCircuit m, Nat.zero_le _, fun h => absurd h hm⟩
  choose Cs hCs using hpick
  refine ⟨List.ofFn Cs, List.length_ofFn, ?_, fun m hm hm₀ => ?_⟩
  · rw [totalSize, List.map_ofFn, List.sum_ofFn, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_le_sum fun m _ => (hCs m).1
  · rw [List.length_ofFn] at hm
    simp only [List.getElem_ofFn]
    exact (hCs ⟨m, hm⟩).2 hm₀

/-- The patched circuit oracle of a publishable proof agrees with `L` on every word of
length `< π.length`. -/
theorem patchOracle_circuitOracle_eq {L : Word → Bool} {n₀ : ℕ} {π : List B2Circuit}
    (hπ : ∀ (m : ℕ) (hm : m < π.length), n₀ ≤ m → ComputesB2Slice π[m] L m)
    {w : Word} (hw : w.length < π.length) :
    patchOracle n₀ L (circuitOracle π) w = L w := by
  unfold patchOracle
  split_ifs with hlt
  · rfl
  · unfold circuitOracle
    rw [List.getElem?_eq_getElem hw]
    exact (hπ w.length hw (by omega)).2.2 w rfl

/-- **BFNW publishable proofs: instance checker + small circuits ⇒ Merlin–Arthur.** If `L`
has an instance checker and circuits of size `S m` at every length `m ≥ n₀`, then `L` has a
circuit Merlin–Arthur protocol with the checker's coins, proofs of total size
`∑_{m ≤ queryLen n} S m`, and Arthur's verifier equal to `checkerVerifier IC n₀`; honest
proofs are accepted on every coin string (perfect completeness). -/
theorem instanceChecker_and_ppoly_implies_ma {L : Word → Bool} (IC : InstanceChecker L)
    {S : ℕ → ℕ} {n₀ : ℕ} (hS : ∀ m : ℕ, n₀ ≤ m → HasB2Size L m (S m)) :
    ∃ M : CircuitMA L,
      M.coins = IC.coins ∧
      M.proofSize = (fun n => ∑ m ∈ Finset.range (IC.queryLen n + 1), S m) ∧
      M.verify = checkerVerifier IC n₀ ∧
      ∀ x : Word, L x = true → ∃ π : List B2Circuit,
        totalSize π ≤ M.proofSize x.length ∧ ∀ r : Word, M.verify x π r = true := by
  have hperfect : ∀ x : Word, L x = true → ∃ π : List B2Circuit,
      totalSize π ≤ ∑ m ∈ Finset.range (IC.queryLen x.length + 1), S m ∧
        ∀ r : Word, checkerVerifier IC n₀ x π r = true := by
    intro x hx
    obtain ⟨π, hlen, hsize, hπ⟩ := exists_publishable_proof hS (IC.queryLen x.length + 1)
    refine ⟨π, hsize, fun r => ?_⟩
    have hrun : IC.run (patchOracle n₀ L (circuitOracle π)) x r = IC.run L x r :=
      IC.isLocal _ _ x r fun w hw => patchOracle_circuitOracle_eq hπ (by omega)
    simp only [checkerVerifier, hrun, IC.complete x r, hx]
    rfl
  refine ⟨{
    coins := IC.coins
    proofSize := fun n => ∑ m ∈ Finset.range (IC.queryLen n + 1), S m
    verify := checkerVerifier IC n₀
    complete := fun x hx => ?_
    sound := fun x hx π => ?_ }, rfl, rfl, rfl, hperfect⟩
  · obtain ⟨π, hsize, hall⟩ := hperfect x hx
    refine ⟨π, hsize, ?_⟩
    rw [coinCount_of_forall _ hall]
    omega
  · refine le_trans (le_of_eq ?_) (IC.sound (patchOracle n₀ L (circuitOracle π)) x)
    congr 1
    refine coinCount_congr _ fun r => ?_
    simp only [checkerVerifier, hx, Bool.not_false]

/-- **Polynomially bounded publishable proofs.** If the instance checker is polynomially
bounded and `L` has circuits of size `c (m + 1)^k` at almost every length, then `L` is in
polynomially bounded `CircuitMA`, with the checker as Arthur. -/
theorem instanceChecker_and_polySize_implies_ma_poly {L : Word → Bool} (IC : InstanceChecker L)
    (hIC : IC.IsPolyBounded) {c k : ℕ} (hS : SizeAE L (fun m => c * (m + 1) ^ k)) :
    ∃ M : CircuitMA L, M.IsPolyBounded ∧ ∃ n₀, M.verify = checkerVerifier IC n₀ := by
  obtain ⟨n₀, hS⟩ := hS
  obtain ⟨M, hcoins, hsize, hverify, _⟩ := instanceChecker_and_ppoly_implies_ma IC hS
  refine ⟨M, ⟨?_, ?_⟩, n₀, hverify⟩
  · rw [hcoins]; exact hIC.1
  · rw [hsize]; exact hIC.2.sum_range c k

end CircuitMerlinArthur

/-! ## Section 4: Reductions and the `EXP ⊆ P/poly ⇒ EXP ⊆ MA` collapse -/

section Collapse

/-- A many-one reduction from `K` to `L` whose output length depends only on the input
length (as is standard after padding). -/
structure LengthRegularReduction (K L : Word → Bool) where
  -- The reduction map.
  red : Word → Word
  -- The output length as a function of the input length.
  lenMap : ℕ → ℕ
  -- The output length depends only on the input length.
  len_eq : ∀ x : Word, (red x).length = lenMap x.length
  -- Membership is preserved.
  correct : ∀ x : Word, K x = L (red x)

/-- **Downward closure of circuit Merlin–Arthur protocols.** A protocol for `L` and a
length-regular reduction from `K` to `L` give a protocol for `K`: Arthur reduces and runs the
verifier for `L`. -/
def CircuitMA.ofReduction {K L : Word → Bool} (M : CircuitMA L) (R : LengthRegularReduction K L) :
    CircuitMA K where
  coins := fun n => M.coins (R.lenMap n)
  proofSize := fun n => M.proofSize (R.lenMap n)
  verify := fun x π r => M.verify (R.red x) π r
  complete := fun x hx => by
    rw [R.correct x] at hx
    obtain ⟨π, hsize, hacc⟩ := M.complete (R.red x) hx
    rw [R.len_eq x] at hsize hacc
    exact ⟨π, hsize, hacc⟩
  sound := fun x hx π => by
    rw [R.correct x] at hx
    have := M.sound (R.red x) hx π
    rw [R.len_eq x] at this
    exact this

/-- Reductions with polynomially bounded output length preserve polynomial bounds. -/
theorem CircuitMA.ofReduction_isPolyBounded {K L : Word → Bool} {M : CircuitMA L}
    (hM : M.IsPolyBounded) (R : LengthRegularReduction K L) (hR : PolyBounded R.lenMap) :
    (M.ofReduction R).IsPolyBounded :=
  ⟨hM.1.comp hR, hM.2.comp hR⟩

/-- **An `EXP`-complete language with an instance checker.** For a class `EXP` of languages:
a member `L` of the class with a polynomially bounded instance checker, to which every member
of the class reduces by a length-regular reduction of polynomially bounded output length.
In the original paper this is supplied by the arithmetization of exponential-time
computation (`MIP = NEXP`); here it is a hypothesis. -/
structure HasExpCompleteChecker (EXP : (Word → Bool) → Prop) where
  -- The complete language.
  L : Word → Bool
  -- It belongs to the class.
  mem : EXP L
  -- Its instance checker.
  checker : InstanceChecker L
  -- The checker is polynomially bounded.
  checker_poly : checker.IsPolyBounded
  -- Every language in the class reduces to it.
  hard : ∀ K : Word → Bool, EXP K →
    ∃ R : LengthRegularReduction K L, PolyBounded R.lenMap

/-- Every language of the class has polynomial-size circuits at almost every length. -/
def ClassInPPolyAE (EXP : (Word → Bool) → Prop) : Prop :=
  ∀ K : Word → Bool, EXP K → ∃ c k : ℕ, SizeAE K (fun m => c * (m + 1) ^ k)

/-- **BFNW collapse from the complete language.** If the checkable complete language has
polynomial-size circuits at almost every length, every language of the class is in
polynomially bounded `CircuitMA`. -/
theorem complete_in_ppoly_implies_class_in_ma {EXP : (Word → Bool) → Prop}
    (H : HasExpCompleteChecker EXP) {c k : ℕ} (hL : SizeAE H.L (fun m => c * (m + 1) ^ k)) :
    ∀ K : Word → Bool, EXP K → InCircuitMA K := by
  intro K hK
  obtain ⟨M, hM, _⟩ := instanceChecker_and_polySize_implies_ma_poly H.checker H.checker_poly hL
  obtain ⟨R, hR⟩ := H.hard K hK
  exact ⟨M.ofReduction R, CircuitMA.ofReduction_isPolyBounded hM R hR⟩

/-- **`EXP ⊆ P/poly ⇒ EXP ⊆ MA` (BFNW "publishable proofs").** Given an `EXP`-complete
language with a polynomially bounded instance checker, if every language of the class has
polynomial-size circuits at almost every length then every language of the class is in
polynomially bounded `CircuitMA`. -/
theorem exp_in_ppoly_implies_exp_in_ma {EXP : (Word → Bool) → Prop}
    (H : HasExpCompleteChecker EXP) (hP : ClassInPPolyAE EXP) :
    ∀ K : Word → Bool, EXP K → InCircuitMA K := by
  obtain ⟨c, k, hL⟩ := hP H.L H.mem
  exact complete_in_ppoly_implies_class_in_ma H hL

end Collapse

/-! ## Section 5: The BFNW dichotomy -/

section Dichotomy

/-- **Hardness-amplification reconstruction interface.** For a language `L`, root parameter
`k`, simulation size bound `sz`, and circuit-size bound `S`: functions `g q` on `q` bits
(the amplified low-degree extensions of `L`) and a prime block parameter `len n ≥ n` for each
input length `n`, such that if `g (len n)` is *not* hard at the `BFNWHardAt k sz` parameters,
then `L` has circuits of size `S n` at length `n`. In the original paper this combines the
random self-reducibility of the low-degree extension (proved at the oracle level in
`PNP.BFNWLowDegreeExtensionCore`) with Yao's XOR lemma. -/
structure BFNWAmplifier (L : Word → Bool) (k : ℕ) (sz S : ℕ → ℕ) where
  -- The amplified functions.
  g : (q : ℕ) → (Fin q → Bool) → Bool
  -- The block parameter used for input length `n`.
  len : ℕ → ℕ
  -- Block parameters are prime.
  len_prime : ∀ n, (len n).Prime
  -- Each block parameter is at least the input length.
  le_len : ∀ n, n ≤ len n
  -- Approximating circuits for `g (len n)` yield exact circuits for `L` at length `n`.
  reconstruct : ∀ n, ¬ BFNWHardAt k sz (len n) (g (len n)) → HasB2Size L n (S n)

/-- **BFNW dichotomy for one language.** Either `L` has circuits of size `S` at almost every
length, or infinitely-often subexponential derandomization with root parameter `k` holds. -/
theorem bfnw_dichotomy {L : Word → Bool} {k : ℕ} (hk : 1 ≤ k) {sz S : ℕ → ℕ}
    (A : BFNWAmplifier L k sz S) : SizeAE L S ∨ IoSubexpDerandomizes k sz := by
  by_cases h : SizeAE L S
  · exact Or.inl h
  · refine Or.inr (bfnw_io_subexp_derandomization k hk sz A.g fun q₀ => ?_)
    obtain ⟨m, hm₀, hm⟩ : ∃ m, q₀ ≤ m ∧ ¬ HasB2Size L m (S m) := by
      by_contra hall
      exact h ⟨q₀, fun m hm => by
        by_contra hnot
        exact hall ⟨m, hm, hnot⟩⟩
    refine ⟨A.len m, le_trans hm₀ (A.le_len m), A.len_prime m, ?_⟩
    by_contra hnot
    exact hm (A.reconstruct m hnot)

/-- **BFNW main dichotomy.** Given an `EXP`-complete language with a polynomially bounded
instance checker and a hardness amplifier for it with polynomial reconstruction size,
either every language of the class is in polynomially bounded `CircuitMA`
("`EXP` has publishable proofs"), or infinitely-often subexponential derandomization with
root parameter `k` holds. -/
theorem bfnw_main_dichotomy {EXP : (Word → Bool) → Prop} (H : HasExpCompleteChecker EXP)
    {k : ℕ} (hk : 1 ≤ k) {sz : ℕ → ℕ} {c e : ℕ}
    (A : BFNWAmplifier H.L k sz (fun m => c * (m + 1) ^ e)) :
    (∀ K : Word → Bool, EXP K → InCircuitMA K) ∨ IoSubexpDerandomizes k sz := by
  rcases bfnw_dichotomy hk A with hS | hD
  · exact Or.inl (complete_in_ppoly_implies_class_in_ma H hS)
  · exact Or.inr hD

/-- **BFNW main dichotomy, all roots.** If for every `k ≥ 1` there is a hardness amplifier
with polynomial reconstruction size, then either the class is contained in polynomially
bounded `CircuitMA`, or for *every* `k ≥ 1` infinitely-often subexponential derandomization
with root parameter `k` holds (seed length `m^{1/k}` for every `k`). -/
theorem bfnw_main_dichotomy_all_roots {EXP : (Word → Bool) → Prop}
    (H : HasExpCompleteChecker EXP) (sz : ℕ → ℕ → ℕ) (c e : ℕ → ℕ)
    (A : ∀ k, 1 ≤ k → BFNWAmplifier H.L k (sz k) (fun m => c k * (m + 1) ^ e k)) :
    (∀ K : Word → Bool, EXP K → InCircuitMA K) ∨
      ∀ k, 1 ≤ k → IoSubexpDerandomizes k (sz k) := by
  by_cases hMA : ∀ K : Word → Bool, EXP K → InCircuitMA K
  · exact Or.inl hMA
  · refine Or.inr fun k hk => ?_
    rcases bfnw_main_dichotomy H hk (A k hk) with h | h
    · exact absurd h hMA
    · exact h

/-- **Contrapositive form.** If the class is not contained in `CircuitMA`, then for every
`k ≥ 1` randomized circuits have infinitely-often simulations with seed length `m^{1/k}`. -/
theorem not_ma_implies_io_subexp {EXP : (Word → Bool) → Prop}
    (H : HasExpCompleteChecker EXP) (sz : ℕ → ℕ → ℕ) (c e : ℕ → ℕ)
    (A : ∀ k, 1 ≤ k → BFNWAmplifier H.L k (sz k) (fun m => c k * (m + 1) ^ e k))
    (hnot : ¬ ∀ K : Word → Bool, EXP K → InCircuitMA K) :
    ∀ k, 1 ≤ k → IoSubexpDerandomizes k (sz k) := by
  rcases bfnw_main_dichotomy_all_roots H sz c e A with h | h
  · exact absurd h hnot
  · exact h

/-- **Hardness form.** If the complete language does not have circuits of size
`c (m + 1)^e` at almost every length, then infinitely-often subexponential derandomization
with root parameter `k` holds. -/
theorem not_sizeAE_implies_io_subexp {L : Word → Bool} {k : ℕ} (hk : 1 ≤ k) {sz S : ℕ → ℕ}
    (A : BFNWAmplifier L k sz S) (hnot : ¬ SizeAE L S) : IoSubexpDerandomizes k sz := by
  rcases bfnw_dichotomy hk A with h | h
  · exact absurd h hnot
  · exact h

end Dichotomy

end PNP.BFNWPublishableProofsCollapse
