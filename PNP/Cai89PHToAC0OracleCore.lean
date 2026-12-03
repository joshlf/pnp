/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.Cai89AC0ParityCorrelationCore
import PNP.OracleComplexityClasses
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# From `Σ_k^{P,A}` Oracle Machines to Constant-Depth Circuits (Cai 1989, Part 2)

This module is the second of four modules formalizing Jin-Yi Cai, *With probability one, a
random oracle separates `PSPACE` from the polynomial-time hierarchy*, J. Comput. System Sci.
38(1):68–85, 1989. It carries out the Furst–Saxe–Sipser / Yao translation of relativized
polynomial-hierarchy computations into quasipolynomial-size constant-depth circuits over one
oracle slice, and combines it with the average-case bound of
`PNP.Cai89AC0ParityCorrelationCore`.

1. **Oracle coding**: an oracle is a point `ω : ℕ → Bool` of Cantor space. The word `w` is
   stored at position `wordCode w = 2 ^ |w| - 1 + valLE w` (bijective binary numbering), so the
   length-`n` slice occupies the contiguous block `[2 ^ n - 1, 2 ^ (n + 1) - 1)`. The test
   language is `oddParityLang ω x = PARITY(slice |x| of ω)`.
2. **`Σ_k^{P,A}` machines (`SigmaMachine`, `sigmaAccept`, `InSigmaPA`, `InPHA`)**: `k` alternating
   blocks of polynomially bounded witnesses (starting with `∃`) followed by a clocked run of a
   published physical oracle tape machine (`OracleTapeMachine.evalCode`) on the
   `pairWord`-encoded tuple, within a polynomial step budget.
3. **Locality (`sigmaAccept_congr`)**: acceptance on inputs of length `n` depends only on oracle
   words of length `< sigmaFuelBound M n`.
4. **Compilation (`sigmaFml`, `sigmaFml_eval`, `ph_machine_to_ac0_circuit`)**: for every fixed
   oracle outside slice `n`, acceptance on `1^n` is computed, for every assignment of the slice,
   by a depth-`(k + 2)` formula (and a well-formed `AC0Circuit`) over the `2 ^ n` slice bits of
   size `≤ 2 ^ sigmaSizeExp M n`, where `sigmaSizeExp M n` is polynomial in `n`.
5. **Per-slice error (`cai89_single_slice_error`)**: for all sufficiently large `n` and every
   oracle `ω`, among the `2 ^ (2 ^ n)` ways to overwrite slice `n` of `ω`, at most a `7 / 8`
   fraction make `M` answer `oddParityLang` correctly on `1^n`.
6. **The `PSPACE` side (`CProgram`, `InCounterPSPACEA`, `oddParityLang_inCounterPSPACE`)**: a
   concrete register machine with an oracle-query instruction and a space measure, together
   with a verified linear-space program computing `oddParityLang ω` for every `ω`.

## Modeling notes

- `InCounterPSPACEA` is a deliberately small machine model (register increments, zero tests,
  jumps and oracle queries on register contents); every language it decides with polynomially
  bounded register space is in `PSPACE^A` in the usual sense. Membership in this restricted
  class is therefore a statement at least as strong as membership in `PSPACE^A`.
- `SigmaMachine` uses the published physical machines for the deterministic verifier, so the
  class of machines is countable, which is what the probability-one argument needs.
-/

namespace PNP.Cai89PHToAC0OracleCore

open PNP.Cai89AC0ParityCorrelationCore PNP.AC0ParityLowerBound
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff wordsOfLen_nodup wordsOfLen_length
  wordsUpTo mem_wordsUpTo_iff wordsUpTo_length_lt)
open PNP.OracleComplexityClasses (pairWord pairWord_length)

/-! ## Section 1: Coding Oracles as Points of Cantor Space -/

/-- Little-endian binary value of a word: `valLE (b :: w) = b + 2 * valLE w`. -/
def valLE : Word → Nat
  | [] => 0
  | b :: w => (if b then 1 else 0) + 2 * valLE w

/-- The little-endian value of a length-`n` word is `< 2 ^ n`. -/
theorem valLE_lt (w : Word) : valLE w < 2 ^ w.length := by
  induction w with
  | nil => simp [valLE]
  | cons b w ih => cases b <;> simp [valLE, Nat.pow_succ] <;> omega

/-- Position of word `w` in Cantor space: `2 ^ |w| - 1 + valLE w` (bijective numbering). -/
def wordCode (w : Word) : Nat := 2 ^ w.length - 1 + valLE w

/-- The code of a word of length `n` lies in the slice block `[2 ^ n - 1, 2 ^ (n + 1) - 1)`. -/
theorem wordCode_mem_block (w : Word) :
    2 ^ w.length - 1 ≤ wordCode w ∧ wordCode w < 2 ^ (w.length + 1) - 1 := by
  have h := valLE_lt w
  have hp : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
  unfold wordCode
  constructor
  · omega
  · rw [Nat.pow_succ]; omega

/-- Words of length `< L` have codes `< 2 ^ L - 1`. -/
theorem wordCode_lt_of_length_lt {w : Word} {L : Nat} (h : w.length < L) :
    wordCode w < 2 ^ L - 1 := by
  have h1 := (wordCode_mem_block w).2
  have h2 : 2 ^ (w.length + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) h
  omega

/-- The oracle `Word → Bool` encoded by a point `ω` of Cantor space. -/
def oracleOf (ω : Nat → Bool) : Word → Bool := fun w => ω (wordCode w)

/-- The `2 ^ n` bits of slice `n` of `ω`, in little-endian word order. -/
def sliceBits (ω : Nat → Bool) (n : Nat) : Word :=
  (List.range (2 ^ n)).map (fun i => ω (2 ^ n - 1 + i))

/-- `sliceBits ω n` has exactly `2 ^ n` bits. -/
@[simp] theorem sliceBits_length (ω : Nat → Bool) (n : Nat) : (sliceBits ω n).length = 2 ^ n := by
  simp [sliceBits]

/-- Cai's test language `L_⊕(ω)`: `x` is accepted iff the slice of `ω` at length `|x|` has odd
parity. (Only the length of `x` matters; the paper restricts to inputs `1^n`.) -/
def oddParityLang (ω : Nat → Bool) : Word → Bool := fun x => parityWord (sliceBits ω x.length)

/-- Overwrites slice `n` of `ω` (the block `[2 ^ n - 1, 2 ^ (n + 1) - 1)`) with the bits of `x`. -/
def splice (ω : Nat → Bool) (n : Nat) (x : Word) : Nat → Bool := fun i =>
  if 2 ^ n - 1 ≤ i ∧ i < 2 ^ (n + 1) - 1 then OracleCircuit.lookup x (i - (2 ^ n - 1)) else ω i

/-- Reading back the spliced slice returns exactly the inserted word. -/
theorem sliceBits_splice (ω : Nat → Bool) (n : Nat) (x : Word) (hx : x.length = 2 ^ n) :
    sliceBits (splice ω n x) n = x := by
  apply List.ext_getElem (by simp [hx])
  intro i h1 h2
  have hi : i < 2 ^ n := by simpa using h1
  have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  simp only [sliceBits, List.getElem_map, List.getElem_range, splice]
  have hc : 2 ^ n - 1 ≤ 2 ^ n - 1 + i ∧ 2 ^ n - 1 + i < 2 ^ (n + 1) - 1 := by
    rw [Nat.pow_succ]; omega
  simp only [hc, and_self, ↓reduceIte]
  simp [OracleCircuit.lookup, show 2 ^ n - 1 + i - (2 ^ n - 1) = i by omega, h2]

/-- On a slice-`n` word `q`, the spliced oracle reads bit `valLE q` of the inserted word. -/
theorem oracleOf_splice_of_length {ω : Nat → Bool} {n : Nat} {x : Word} {q : Word}
    (hq : q.length = n) : oracleOf (splice ω n x) q = OracleCircuit.lookup x (valLE q) := by
  have h := wordCode_mem_block q
  rw [hq] at h
  simp only [oracleOf, splice, h, and_self, ite_true]
  congr 1; unfold wordCode; rw [hq]; omega

/-- Off slice `n`, the spliced oracle agrees with the original oracle. -/
theorem oracleOf_splice_of_length_ne {ω : Nat → Bool} {n : Nat} {x : Word} {q : Word}
    (hq : q.length ≠ n) : oracleOf (splice ω n x) q = oracleOf ω q := by
  have h := wordCode_mem_block q
  simp only [oracleOf, splice]
  split_ifs with hc
  · exfalso
    obtain ⟨h1, h2⟩ := hc
    rcases Nat.lt_or_gt_of_ne hq with hlt | hgt
    · have : 2 ^ (q.length + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (n + 1) ≤ 2 ^ q.length := Nat.pow_le_pow_right (by norm_num) hgt
      omega
  · rfl

/-- Spliced oracle as an explicit case split: slice-`n` words read the inserted word. -/
theorem oracleOf_splice (ω : Nat → Bool) (n : Nat) (x : Word) :
    oracleOf (splice ω n x) =
      fun q => if q.length = n then OracleCircuit.lookup x (valLE q) else oracleOf ω q := by
  funext q
  by_cases hq : q.length = n
  · simp only [hq, ↓reduceIte, oracleOf_splice_of_length hq]
  · simp only [hq, ↓reduceIte, oracleOf_splice_of_length_ne hq]

/-- With the spliced slice, the test language on any length-`n` input is `parityWord x`. -/
theorem oddParityLang_splice (ω : Nat → Bool) (n : Nat) (x : Word) (hx : x.length = 2 ^ n)
    (y : Word) (hy : y.length = n) : oddParityLang (splice ω n x) y = parityWord x := by
  simp [oddParityLang, hy, sliceBits_splice ω n x hx]

/-! ## Section 2: `Σ_k^{P,A}` Oracle Machines -/

/-- A `Σ_k^{P,A}` oracle machine: `alternations` quantifier blocks (`∃` first) over witnesses of
length `≤ witC * (|x| + 1) ^ witK`, followed by the published physical oracle tape machine with
numeric code `code`, run on the `pairWord`-encoded tuple `y` for
`timeC * (|y| + 1) ^ timeK` steps. -/
structure SigmaMachine where
  -- Number `k` of alternating quantifier blocks.
  alternations : Nat
  -- Numeric code of the deterministic verifier (`OracleTapeMachine.decodeProgram`).
  code : Nat
  -- Witness length coefficient.
  witC : Nat
  -- Witness length exponent.
  witK : Nat
  -- Verifier step-budget coefficient.
  timeC : Nat
  -- Verifier step-budget exponent.
  timeK : Nat

/-- The parameter tuple of a `SigmaMachine`. -/
def SigmaMachine.toTuple (M : SigmaMachine) : Nat × Nat × Nat × Nat × Nat × Nat :=
  (M.alternations, M.code, M.witC, M.witK, M.timeC, M.timeK)

/-- Machines are determined by their parameter tuples. -/
theorem SigmaMachine.toTuple_injective : Function.Injective SigmaMachine.toTuple := by
  rintro ⟨a, b, c, d, e, f⟩ ⟨a', b', c', d', e', f'⟩ h
  simp only [SigmaMachine.toTuple, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- There are only countably many `Σ_k^{P,A}` machines. -/
instance : Countable SigmaMachine := SigmaMachine.toTuple_injective.countable

/-- Witness length bound `witC * (n + 1) ^ witK` on inputs of length `n`. -/
def SigmaMachine.witBound (M : SigmaMachine) (n : Nat) : Nat := M.witC * (n + 1) ^ M.witK

/-- Verifier step budget on an encoded tuple `y`. -/
def SigmaMachine.fuel (M : SigmaMachine) (y : Word) : Nat := M.timeC * (y.length + 1) ^ M.timeK

/-- Quantifier evaluation: with `j` blocks left, quantifier `∃` iff `ex`, witness bound `B`,
and current encoded tuple `y`, extend `y` by `pairWord y w` for witnesses `w` of length `≤ B`;
after the last block run the verifier and accept iff it halts with `some true`. -/
def SigmaMachine.qeval (M : SigmaMachine) (A : Word → Bool) (B : Nat) :
    Nat → Bool → Word → Bool
  | 0, _, y => OracleTapeMachine.evalCode M.code A y (M.fuel y) == some true
  | j + 1, ex, y =>
      if ex then (wordsUpTo B).any (fun w => M.qeval A B j false (pairWord y w))
      else (wordsUpTo B).all (fun w => M.qeval A B j true (pairWord y w))

/-- Acceptance of `M` on input `x` relative to oracle `A`. -/
def sigmaAccept (M : SigmaMachine) (A : Word → Bool) (x : Word) : Bool :=
  M.qeval A (M.witBound x.length) M.alternations true x

/-- `L ∈ Σ_k^{P,A}`: some machine with `k` alternations decides `L` on every input. -/
def InSigmaPA (k : Nat) (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ M : SigmaMachine, M.alternations = k ∧ ∀ x, sigmaAccept M A x = L x

/-- `L ∈ PH^A`: `L ∈ Σ_k^{P,A}` for some `k`. -/
def InPHA (A : Word → Bool) (L : Word → Bool) : Prop := ∃ k, InSigmaPA k A L

/-! ## Section 3: Locality of Machine Runs -/

/-- A clocked physical run only inspects oracle words shorter than its step budget. -/
theorem evalCode_congr (e : Nat) (A B : Word → Bool) (xs : Word) (fuel : Nat)
    (h : ∀ q : Word, q.length < fuel → A q = B q) :
    OracleTapeMachine.evalCode e A xs fuel = OracleTapeMachine.evalCode e B xs fuel := by
  rw [OracleTapeMachine.evalCode_corresponds, OracleTapeMachine.evalCode_corresponds]
  refine (OracleFuel.eval_eq_of_transcript_agreement _ A B fuel _ (fun q hq => ?_)).symm
  have hq' : q ∈ OracleTapeMachine.transcriptCode e A xs fuel := by
    rw [OracleTapeMachine.transcriptCode_corresponds]; exact hq
  exact (h q (OracleTapeMachine.transcriptCode_word_length_lt e A xs fuel q hq')).symm

/-- Encoded-tuple growth: one more block multiplies the bound `|y| + B + 1` by at most `3`. -/
theorem pairWord_growth (y w : Word) (B : Nat) (hw : w.length ≤ B) :
    (pairWord y w).length + B + 1 ≤ 3 * (y.length + B + 1) := by
  rw [pairWord_length]; omega

/-- Leaf step-budget bound for `j` remaining blocks from tuple `y`. -/
def SigmaMachine.leafFuelBound (M : SigmaMachine) (B j : Nat) (y : Word) : Nat :=
  M.timeC * (3 ^ j * (y.length + B + 1) + 1) ^ M.timeK

/-- The leaf bound dominates the leaf bound of every child tuple. -/
theorem SigmaMachine.leafFuelBound_child (M : SigmaMachine) (B j : Nat) (y w : Word)
    (hw : w.length ≤ B) : M.leafFuelBound B j (pairWord y w) ≤ M.leafFuelBound B (j + 1) y := by
  unfold SigmaMachine.leafFuelBound
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have h := pairWord_growth y w B hw
  have : 3 ^ j * ((pairWord y w).length + B + 1) ≤ 3 ^ j * (3 * (y.length + B + 1)) :=
    Nat.mul_le_mul_left _ h
  rw [Nat.pow_succ]; nlinarith

/-- The leaf bound with `0` blocks dominates the verifier budget. -/
theorem SigmaMachine.fuel_le_leafFuelBound (M : SigmaMachine) (B : Nat) (y : Word) :
    M.fuel y ≤ M.leafFuelBound B 0 y := by
  unfold SigmaMachine.fuel SigmaMachine.leafFuelBound
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left; simp; omega

/-- Quantifier evaluation only depends on oracle words shorter than the leaf bound. -/
theorem SigmaMachine.qeval_congr (M : SigmaMachine) (A A' : Word → Bool) (B : Nat) :
    ∀ (j : Nat) (ex : Bool) (y : Word),
      (∀ q : Word, q.length < M.leafFuelBound B j y → A q = A' q) →
        M.qeval A B j ex y = M.qeval A' B j ex y
  | 0, ex, y, h => by
      simp only [SigmaMachine.qeval]
      rw [evalCode_congr M.code A A' y (M.fuel y)
        (fun q hq => h q (lt_of_lt_of_le hq (M.fuel_le_leafFuelBound B y)))]
  | j + 1, ex, y, h => by
      have hc : ∀ w ∈ wordsUpTo B, ∀ ex', M.qeval A B j ex' (pairWord y w) =
          M.qeval A' B j ex' (pairWord y w) := by
        intro w hw ex'
        exact M.qeval_congr A A' B j ex' _ (fun q hq => h q (lt_of_lt_of_le hq
          (M.leafFuelBound_child B j y w ((mem_wordsUpTo_iff B w).mp hw))))
      cases ex
      · simp only [SigmaMachine.qeval, Bool.false_eq_true, ite_false]
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true]
        exact forall₂_congr (fun w hw => by rw [hc w hw true])
      · simp only [SigmaMachine.qeval, ite_true]
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true]
        exact exists_congr (fun w => and_congr_right (fun hw => by rw [hc w hw false]))

/-- Global step-budget bound `sigmaFuelBound M n` for inputs of length `n`. -/
def sigmaFuelBound (M : SigmaMachine) (n : Nat) : Nat :=
  M.timeC * (3 ^ M.alternations * (n + M.witBound n + 1) + 1) ^ M.timeK

/-- Locality: on inputs of length `n`, acceptance depends only on oracle words of length
`< sigmaFuelBound M n`. -/
theorem sigmaAccept_congr (M : SigmaMachine) (A A' : Word → Bool) (x : Word)
    (h : ∀ q : Word, q.length < sigmaFuelBound M x.length → A q = A' q) :
    sigmaAccept M A x = sigmaAccept M A' x :=
  M.qeval_congr A A' _ _ _ _ h

/-! ## Section 4: Query Trees, Accepting Paths, and `DNF`s over One Slice -/

/-- Height of a clocked query tree (longest root-to-leaf query path). -/
def treeHeight : ClockedOracle.QueryTree Word → Nat
  | .halt _ => 0
  | .query _ k => max (treeHeight (k false)) (treeHeight (k true)) + 1

/-- Unrolling a fueled machine for `fuel` steps yields a tree of height `≤ fuel`. -/
theorem unroll_height {C : Type} (M : OracleFuel.Machine C Word) :
    ∀ (fuel : Nat) (c : C), treeHeight (OracleFuel.unroll M fuel c) ≤ fuel
  | 0, c => by simp [OracleFuel.unroll, treeHeight]
  | fuel + 1, c => by
      have h0 := unroll_height M fuel
      unfold OracleFuel.unroll
      cases M c with
      | halt b => simp [treeHeight]
      | step d => exact Nat.le_succ_of_le (h0 d)
      | query q next =>
          simp only [treeHeight]
          have := h0 (next false); have := h0 (next true); omega

/-- A path term: the list of literals `(variable index, required value)` along a path. -/
abbrev PathTerm := List (Nat × Bool)

/-- Accepting paths of a query tree as terms over slice `n`: queries to length-`n` words become
literals on variable `valLE q`, all other queries are answered by the fixed oracle `A`. -/
def treePaths (n : Nat) (A : Word → Bool) : ClockedOracle.QueryTree Word → List PathTerm
  | .halt b => if b = some true then [[]] else []
  | .query q k =>
      if q.length = n then
        (treePaths n A (k true)).map ((valLE q, true) :: ·) ++
          (treePaths n A (k false)).map ((valLE q, false) :: ·)
      else treePaths n A (k (A q))

/-- A path term is satisfied by `x` when every literal reads its required value. -/
def termSat (x : Word) (p : PathTerm) : Bool :=
  p.all (fun ib => OracleCircuit.lookup x ib.1 == ib.2)

/-- The oracle that answers slice-`n` queries from `x` and all others from `A`. -/
def sliceOracle (n : Nat) (A : Word → Bool) (x : Word) : Word → Bool :=
  fun q => if q.length = n then OracleCircuit.lookup x (valLE q) else A q

/-- Path correctness: a tree accepts under `sliceOracle n A x` iff some accepting path term is
satisfied by `x`. -/
theorem treePaths_correct (n : Nat) (A : Word → Bool) (x : Word) :
    ∀ t : ClockedOracle.QueryTree Word,
      ClockedOracle.outcome t (sliceOracle n A x) = some true ↔
        ∃ p ∈ treePaths n A t, termSat x p = true := by
  intro t
  induction t with
  | halt b =>
      by_cases hb : b = some true
      · subst hb; simp [treePaths, ClockedOracle.outcome, termSat]
      · simp [treePaths, ClockedOracle.outcome, hb]
  | query q k ih =>
      simp only [ClockedOracle.outcome, treePaths]
      by_cases hq : q.length = n
      · simp only [sliceOracle, hq, ite_true]
        cases hv : OracleCircuit.lookup x (valLE q)
        · rw [ih false]
          constructor
          · rintro ⟨p, hp, hs⟩
            exact ⟨(valLE q, false) :: p, List.mem_append_right _ (List.mem_map_of_mem hp),
              by simp [termSat, hv] at hs ⊢; exact hs⟩
          · rintro ⟨p, hp, hs⟩
            rcases List.mem_append.mp hp with h | h
            · obtain ⟨p', _, rfl⟩ := List.mem_map.mp h
              simp [termSat, hv] at hs
            · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp h
              exact ⟨p', hp', by simp [termSat, hv] at hs ⊢; exact hs⟩
        · rw [ih true]
          constructor
          · rintro ⟨p, hp, hs⟩
            exact ⟨(valLE q, true) :: p, List.mem_append_left _ (List.mem_map_of_mem hp),
              by simp [termSat, hv] at hs ⊢; exact hs⟩
          · rintro ⟨p, hp, hs⟩
            rcases List.mem_append.mp hp with h | h
            · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp h
              exact ⟨p', hp', by simp [termSat, hv] at hs ⊢; exact hs⟩
            · obtain ⟨p', _, rfl⟩ := List.mem_map.mp h
              simp [termSat, hv] at hs
      · simp only [sliceOracle, hq, ite_false]
        exact ih (A q)

/-- A tree of height `h` has at most `2 ^ h` accepting path terms. -/
theorem treePaths_length_le (n : Nat) (A : Word → Bool) :
    ∀ t : ClockedOracle.QueryTree Word, (treePaths n A t).length ≤ 2 ^ treeHeight t := by
  intro t
  induction t with
  | halt b => by_cases hb : b = some true <;> simp [treePaths, treeHeight, hb]
  | query q k ih =>
      simp only [treePaths, treeHeight]
      have h1 : 2 ^ treeHeight (k true) ≤ 2 ^ max (treeHeight (k false)) (treeHeight (k true)) :=
        Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
      have h2 : 2 ^ treeHeight (k false) ≤ 2 ^ max (treeHeight (k false)) (treeHeight (k true)) :=
        Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
      have ht := ih true; have hf := ih false
      split_ifs
      · simp only [List.length_append, List.length_map, Nat.pow_succ]; omega
      · have := ih (A q)
        cases A q
        · simp only [Nat.pow_succ]; omega
        · simp only [Nat.pow_succ]; omega

/-- Every accepting path term of a tree of height `h` has at most `h` literals, all on
variables `< 2 ^ n`. -/
theorem treePaths_mem (n : Nat) (A : Word → Bool) :
    ∀ t : ClockedOracle.QueryTree Word, ∀ p ∈ treePaths n A t,
      p.length ≤ treeHeight t ∧ ∀ ib ∈ p, ib.1 < 2 ^ n := by
  intro t
  induction t with
  | halt b =>
      intro p hp
      by_cases hb : b = some true
      · simp [treePaths, hb] at hp; subst hp; simp
      · simp [treePaths, hb] at hp
  | query q k ih =>
      intro p hp
      simp only [treePaths] at hp
      split_ifs at hp with hq
      · rcases List.mem_append.mp hp with h | h <;>
        · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp h
          obtain ⟨h1, h2⟩ := ih _ p' hp'
          refine ⟨?_, ?_⟩
          · simp only [List.length_cons, treeHeight]; omega
          · intro ib hib
            rcases List.mem_cons.mp hib with rfl | hib
            · simpa [← hq] using valLE_lt q
            · exact h2 ib hib
      · obtain ⟨h1, h2⟩ := ih _ p hp
        refine ⟨?_, h2⟩
        simp only [treeHeight]
        have : treeHeight (k (A q)) ≤ max (treeHeight (k false)) (treeHeight (k true)) := by
          cases A q <;> simp
        omega

/-- Formula for a path term: the conjunction of its literals. -/
def termFml (p : PathTerm) : Fml := .conj (p.map (fun ib => .lit ib.1 ib.2))

/-- Formula for a list of path terms: the disjunction of their conjunctions. -/
def dnfFml (ps : List PathTerm) : Fml := .disj (ps.map termFml)

/-- A literal formula evaluates to `true` iff the variable reads the required value. -/
theorem lit_eval (x : Word) (i : Nat) (b : Bool) :
    (Fml.lit i b).eval x = (OracleCircuit.lookup x i == b) := by
  cases b <;> cases h : OracleCircuit.lookup x i <;> simp [Fml.eval, h]

/-- The `DNF` formula evaluates to `true` iff some path term is satisfied. -/
theorem dnfFml_eval (x : Word) (ps : List PathTerm) :
    (dnfFml ps).eval x = ps.any (termSat x) := by
  simp only [dnfFml, Fml.eval_disj, List.any_map]
  congr 1; funext p
  simp only [Function.comp_apply, termFml, Fml.eval_conj, List.all_map, termSat]
  congr 1; funext ib
  simp only [Function.comp_apply]
  exact lit_eval x ib.1 ib.2

/-- Size of a mapped list of formulas, bounded entrywise. -/
theorem sizeList_map_le {α : Type} (g : α → Fml) (K : Nat) :
    ∀ l : List α, (∀ a ∈ l, (g a).size ≤ K) → Fml.sizeList (l.map g) ≤ l.length * K
  | [], _ => by simp [Fml.sizeList]
  | a :: l, h => by
      simp only [List.map_cons, Fml.sizeList, List.length_cons]
      have h1 := h a List.mem_cons_self
      have h2 := sizeList_map_le g K l (fun b hb => h b (List.mem_cons_of_mem _ hb))
      rw [Nat.succ_mul]; omega

/-- Depth of a mapped list of formulas, bounded entrywise. -/
theorem depthList_map_le {α : Type} (g : α → Fml) (K : Nat) :
    ∀ l : List α, (∀ a ∈ l, (g a).depth ≤ K) → Fml.depthList (l.map g) ≤ K
  | [], _ => by simp [Fml.depthList]
  | a :: l, h => by
      simp only [List.map_cons, Fml.depthList]
      exact max_le (h a List.mem_cons_self)
        (depthList_map_le g K l (fun b hb => h b (List.mem_cons_of_mem _ hb)))

/-- Variable bounds of a mapped list of formulas, checked entrywise. -/
theorem varsLtList_map {α : Type} (g : α → Fml) (N : Nat) :
    ∀ l : List α, (∀ a ∈ l, (g a).varsLt N = true) → Fml.varsLtList N (l.map g) = true
  | [], _ => rfl
  | a :: l, h => by
      simp only [List.map_cons, Fml.varsLtList, Bool.and_eq_true]
      exact ⟨h a List.mem_cons_self,
        varsLtList_map g N l (fun b hb => h b (List.mem_cons_of_mem _ hb))⟩

/-- A path term with `≤ h` literals compiles to at most `2 * h + 1` gates. -/
theorem termFml_size_le (p : PathTerm) (h : Nat) (hp : p.length ≤ h) :
    (termFml p).size ≤ 2 * h + 1 := by
  have := sizeList_map_le (fun ib : Nat × Bool => Fml.lit ib.1 ib.2) 2 p
    (fun ib _ => by cases ib.2 <;> simp [Fml.size])
  simp only [termFml, Fml.size]; nlinarith

/-- Size bound for the `DNF` of a tree of height `h`: at most `2 ^ (2 * h + 2)` gates. -/
theorem dnfFml_size_le (n : Nat) (A : Word → Bool) (t : ClockedOracle.QueryTree Word)
    (h : Nat) (ht : treeHeight t ≤ h) : (dnfFml (treePaths n A t)).size ≤ 2 ^ (2 * h + 2) := by
  have hlen := treePaths_length_le n A t
  have hlen' : (treePaths n A t).length ≤ 2 ^ h :=
    hlen.trans (Nat.pow_le_pow_right (by norm_num) ht)
  have hs := sizeList_map_le termFml (2 * h + 1) (treePaths n A t)
    (fun p hp => termFml_size_le p h ((treePaths_mem n A t p hp).1.trans ht))
  have h2 : 2 * h + 1 ≤ 2 ^ (h + 1) := by
    have := Nat.lt_two_pow_self (n := h); rw [Nat.pow_succ]; omega
  have hmul : (treePaths n A t).length * (2 * h + 1) ≤ 2 ^ h * 2 ^ (h + 1) :=
    Nat.mul_le_mul hlen' h2
  have hpow : 2 ^ h * 2 ^ (h + 1) * 2 = 2 ^ (2 * h + 2) := by
    rw [← Nat.pow_add, ← Nat.pow_succ]; congr 1; omega
  have hone : 1 ≤ 2 ^ h * 2 ^ (h + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  simp only [dnfFml, Fml.size]
  omega

/-- The `DNF` of any tree has depth `≤ 2`. -/
theorem dnfFml_depth_le (ps : List PathTerm) : (dnfFml ps).depth ≤ 2 := by
  simp only [dnfFml, Fml.depth]
  have := depthList_map_le termFml 1 ps (fun p _ => by
    simp only [termFml, Fml.depth]
    have := depthList_map_le (fun ib : Nat × Bool => Fml.lit ib.1 ib.2) 0 p
      (fun _ _ => by simp [Fml.depth])
    omega)
  omega

/-- All literals of the `DNF` of a tree over slice `n` mention variables `< 2 ^ n`. -/
theorem dnfFml_varsLt (n : Nat) (A : Word → Bool) (t : ClockedOracle.QueryTree Word) :
    (dnfFml (treePaths n A t)).varsLt (2 ^ n) = true := by
  simp only [dnfFml, Fml.varsLt]
  apply varsLtList_map
  intro p hp
  simp only [termFml, Fml.varsLt]
  apply varsLtList_map
  intro ib hib
  simpa [Fml.varsLt] using (treePaths_mem n A t p hp).2 ib hib

/-! ## Section 5: Compiling `Σ_k^{P,A}` Acceptance into Constant-Depth Formulas -/

/-- The unrolled query tree of the verifier of `M` on encoded tuple `y`. -/
def SigmaMachine.leafTree (M : SigmaMachine) (y : Word) : ClockedOracle.QueryTree Word :=
  OracleFuel.unroll (OracleTapeMachine.machine (OracleTapeMachine.decodeProgram M.code))
    (M.fuel y) (OracleTapeMachine.initial y)

/-- The verifier's clocked result is the outcome of its unrolled query tree. -/
theorem SigmaMachine.evalCode_eq_leafTree (M : SigmaMachine) (A : Word → Bool) (y : Word) :
    OracleTapeMachine.evalCode M.code A y (M.fuel y) =
      ClockedOracle.outcome (M.leafTree y) A := by
  rw [OracleTapeMachine.evalCode_corresponds, SigmaMachine.leafTree, OracleFuel.unroll_outcome]

/-- Quantifier formula over slice `n`: `∃`-blocks become `OR`s and `∀`-blocks become `AND`s
over all witnesses of length `≤ B`; each leaf is the accepting-path `DNF` of the verifier with
off-slice queries answered by `A`. -/
def SigmaMachine.qfml (M : SigmaMachine) (n : Nat) (A : Word → Bool) (B : Nat) :
    Nat → Bool → Word → Fml
  | 0, _, y => dnfFml (treePaths n A (M.leafTree y))
  | j + 1, ex, y =>
      if ex then .disj ((wordsUpTo B).map (fun w => M.qfml n A B j false (pairWord y w)))
      else .conj ((wordsUpTo B).map (fun w => M.qfml n A B j true (pairWord y w)))

/-- Semantics of the quantifier formula: on slice assignment `x` it computes the quantifier
evaluation of `M` relative to `sliceOracle n A x`. -/
theorem SigmaMachine.qfml_eval (M : SigmaMachine) (n : Nat) (A : Word → Bool) (B : Nat)
    (x : Word) : ∀ (j : Nat) (ex : Bool) (y : Word),
      (M.qfml n A B j ex y).eval x = M.qeval (sliceOracle n A x) B j ex y
  | 0, ex, y => by
      simp only [SigmaMachine.qfml, SigmaMachine.qeval, dnfFml_eval,
        SigmaMachine.evalCode_eq_leafTree]
      apply Bool.eq_iff_iff.mpr
      rw [List.any_eq_true, beq_iff_eq, treePaths_correct]
  | j + 1, ex, y => by
      cases ex
      · simp only [SigmaMachine.qfml, SigmaMachine.qeval, Bool.false_eq_true, ite_false,
          Fml.eval_conj, List.all_map]
        congr 1; funext w; exact M.qfml_eval n A B x j true _
      · simp only [SigmaMachine.qfml, SigmaMachine.qeval, ite_true, Fml.eval_disj, List.any_map]
        congr 1; funext w; exact M.qfml_eval n A B x j false _

/-- Depth of the quantifier formula: `≤ j + 2` for `j` remaining blocks. -/
theorem SigmaMachine.qfml_depth_le (M : SigmaMachine) (n : Nat) (A : Word → Bool) (B : Nat) :
    ∀ (j : Nat) (ex : Bool) (y : Word), (M.qfml n A B j ex y).depth ≤ j + 2
  | 0, ex, y => dnfFml_depth_le _
  | j + 1, ex, y => by
      cases ex
      · simp only [SigmaMachine.qfml, Bool.false_eq_true, ite_false, Fml.depth]
        have := depthList_map_le (fun w => M.qfml n A B j true (pairWord y w)) (j + 2)
          (wordsUpTo B) (fun w _ => M.qfml_depth_le n A B j true (pairWord y w))
        omega
      · simp only [SigmaMachine.qfml, ite_true, Fml.depth]
        have := depthList_map_le (fun w => M.qfml n A B j false (pairWord y w)) (j + 2)
          (wordsUpTo B) (fun w _ => M.qfml_depth_le n A B j false (pairWord y w))
        omega

/-- All literals of the quantifier formula mention slice variables `< 2 ^ n`. -/
theorem SigmaMachine.qfml_varsLt (M : SigmaMachine) (n : Nat) (A : Word → Bool) (B : Nat) :
    ∀ (j : Nat) (ex : Bool) (y : Word), (M.qfml n A B j ex y).varsLt (2 ^ n) = true
  | 0, ex, y => dnfFml_varsLt n A _
  | j + 1, ex, y => by
      cases ex
      · simp only [SigmaMachine.qfml, Bool.false_eq_true, ite_false, Fml.varsLt]
        exact varsLtList_map _ _ _ (fun w _ => M.qfml_varsLt n A B j true _)
      · simp only [SigmaMachine.qfml, ite_true, Fml.varsLt]
        exact varsLtList_map _ _ _ (fun w _ => M.qfml_varsLt n A B j false _)

/-- Size of the quantifier formula: if every leaf step budget is `≤ F`, then the formula has at
most `2 ^ ((B + 1) * j + 2 * F + 2)` gates. -/
theorem SigmaMachine.qfml_size_le (M : SigmaMachine) (n : Nat) (A : Word → Bool) (B F : Nat) :
    ∀ (j : Nat) (ex : Bool) (y : Word), M.leafFuelBound B j y ≤ F →
      (M.qfml n A B j ex y).size ≤ 2 ^ ((B + 1) * j + 2 * F + 2)
  | 0, ex, y, hF => by
      simp only [SigmaMachine.qfml, Nat.mul_zero, Nat.zero_add]
      apply dnfFml_size_le
      exact (unroll_height _ _ _).trans ((M.fuel_le_leafFuelBound B y).trans hF)
  | j + 1, ex, y, hF => by
      have hW := wordsUpTo_length_lt B
      have hchild : ∀ ex', ∀ w ∈ wordsUpTo B,
          (M.qfml n A B j ex' (pairWord y w)).size ≤ 2 ^ ((B + 1) * j + 2 * F + 2) :=
        fun ex' w hw => M.qfml_size_le n A B F j ex' _
          ((M.leafFuelBound_child B j y w ((mem_wordsUpTo_iff B w).mp hw)).trans hF)
      have key : ∀ ex', Fml.sizeList ((wordsUpTo B).map (fun w => M.qfml n A B j ex'
          (pairWord y w))) + 1 ≤ 2 ^ ((B + 1) * (j + 1) + 2 * F + 2) := by
        intro ex'
        have hs := sizeList_map_le (fun w => M.qfml n A B j ex' (pairWord y w))
          (2 ^ ((B + 1) * j + 2 * F + 2)) (wordsUpTo B) (hchild ex')
        have hpos : 1 ≤ 2 ^ ((B + 1) * j + 2 * F + 2) := Nat.one_le_two_pow
        have hpow : 2 ^ ((B + 1) * (j + 1) + 2 * F + 2) =
            2 ^ (B + 1) * 2 ^ ((B + 1) * j + 2 * F + 2) := by
          rw [← Nat.pow_add]; congr 1; ring
        rw [hpow]
        have : (wordsUpTo B).length * 2 ^ ((B + 1) * j + 2 * F + 2) + 1 ≤
            2 ^ (B + 1) * 2 ^ ((B + 1) * j + 2 * F + 2) := by
          have h1 : ((wordsUpTo B).length + 1) * 2 ^ ((B + 1) * j + 2 * F + 2) ≤
              2 ^ (B + 1) * 2 ^ ((B + 1) * j + 2 * F + 2) := Nat.mul_le_mul_right _ hW
          rw [Nat.succ_mul] at h1; omega
        omega
      cases ex
      · simp only [SigmaMachine.qfml, Bool.false_eq_true, ite_false, Fml.size]; exact key true
      · simp only [SigmaMachine.qfml, ite_true, Fml.size]; exact key false

/-- The slice-`n` formula of machine `M` with off-slice oracle `ω`, evaluated on input `1^n`. -/
def sigmaFml (M : SigmaMachine) (n : Nat) (ω : Nat → Bool) : Fml :=
  M.qfml n (oracleOf ω) (M.witBound n) M.alternations true (List.replicate n true)

/-- Exponent of the size bound of `sigmaFml M n ω`. -/
def sigmaSizeExp (M : SigmaMachine) (n : Nat) : Nat :=
  (M.witBound n + 1) * M.alternations + 2 * sigmaFuelBound M n + 2

/-- `sigmaFml M n ω` computes acceptance of `M` on `1^n` relative to `ω` with slice `n`
overwritten by the assignment `x`. -/
theorem sigmaFml_eval (M : SigmaMachine) (n : Nat) (ω : Nat → Bool) (x : Word) :
    (sigmaFml M n ω).eval x = sigmaAccept M (oracleOf (splice ω n x)) (List.replicate n true) := by
  rw [sigmaFml, SigmaMachine.qfml_eval, oracleOf_splice, sigmaAccept, List.length_replicate]
  rfl

/-- `sigmaFml M n ω` has depth `≤ k + 2`. -/
theorem sigmaFml_depth_le (M : SigmaMachine) (n : Nat) (ω : Nat → Bool) :
    (sigmaFml M n ω).depth ≤ M.alternations + 2 :=
  M.qfml_depth_le _ _ _ _ _ _

/-- `sigmaFml M n ω` has at most `2 ^ sigmaSizeExp M n` gates (quasipolynomial in `2 ^ n`). -/
theorem sigmaFml_size_le (M : SigmaMachine) (n : Nat) (ω : Nat → Bool) :
    (sigmaFml M n ω).size ≤ 2 ^ sigmaSizeExp M n :=
  M.qfml_size_le n _ _ _ _ _ _ (by simp [SigmaMachine.leafFuelBound, sigmaFuelBound])

/-- Exact oracle-to-`AC⁰` compilation (Furst–Saxe–Sipser): for every `Σ_k^{P,A}` machine `M`,
slice `n` and fixed oracle values `ω` outside the slice, there is a well-formed `AC0Circuit`
over the `2 ^ n` slice bits, of depth `≤ k + 2` and at most `2 ^ sigmaSizeExp M n` gates, that
agrees with `M` on input `1^n` for every assignment of the slice. -/
theorem ph_machine_to_ac0_circuit (M : SigmaMachine) (n : Nat) (ω : Nat → Bool) :
    ∃ C : AC0Circuit, C.WellFormed ∧ C.varCount = 2 ^ n ∧ C.depth ≤ M.alternations + 2 ∧
      C.gates.length ≤ 2 ^ sigmaSizeExp M n ∧
      ∀ x, C.eval x = sigmaAccept M (oracleOf (splice ω n x)) (List.replicate n true) :=
  ⟨(sigmaFml M n ω).toCircuit (2 ^ n),
    Fml.toCircuit_wellFormed _ _ (M.qfml_varsLt _ _ _ _ _ _), rfl,
    (Fml.toCircuit_depth_le _ _).trans (sigmaFml_depth_le M n ω),
    (Fml.toCircuit_size _ _).trans_le (sigmaFml_size_le M n ω),
    fun x => (Fml.toCircuit_eval _ _ x).trans (sigmaFml_eval M n ω x)⟩

/-- Slice `n` is *good* for `M` when the circuit parameters satisfy the hypothesis of the
average-case correlation bound with `ℓ = sigmaSizeExp M n + 3`. -/
def GoodSlice (M : SigmaMachine) (n : Nat) : Prop :=
  16 * ((2 * (sigmaSizeExp M n + 3)) ^ (M.alternations + 2) + 1) ^ 2 ≤ 2 ^ n + 1

/-- Per-slice failure bound (Cai 1989): on a good slice `n`, for every oracle `ω`, at most a
`7 / 8` fraction of the `2 ^ (2 ^ n)` ways to overwrite slice `n` make `M` answer
`oddParityLang` correctly on input `1^n`. -/
theorem cai89_single_slice_error (M : SigmaMachine) (n : Nat) (hn : GoodSlice M n)
    (ω : Nat → Bool) :
    8 * ((wordsOfLen (2 ^ n)).filter (fun x =>
      sigmaAccept M (oracleOf (splice ω n x)) (List.replicate n true) ==
        oddParityLang (splice ω n x) (List.replicate n true))).length ≤ 7 * 2 ^ (2 ^ n) := by
  have hcongr : (wordsOfLen (2 ^ n)).filter (fun x =>
      sigmaAccept M (oracleOf (splice ω n x)) (List.replicate n true) ==
        oddParityLang (splice ω n x) (List.replicate n true)) =
      (wordsOfLen (2 ^ n)).filter (fun x => (sigmaFml M n ω).eval x == parityWord x) := by
    apply List.filter_congr
    intro x hx
    rw [sigmaFml_eval, oddParityLang_splice ω n x ((mem_wordsOfLen_iff _ x).mp hx) _
      (List.length_replicate ..)]
  rw [hcongr]
  unfold GoodSlice at hn
  apply fml_parity_agreement_le (2 ^ n) (sigmaSizeExp M n + 3) (by omega) (sigmaFml M n ω)
    (M.qfml_varsLt _ _ _ _ _ _)
  · have hp : (2 * (sigmaSizeExp M n + 3)) ^ (sigmaFml M n ω).depth ≤
        (2 * (sigmaSizeExp M n + 3)) ^ (M.alternations + 2) :=
      Nat.pow_le_pow_right (by omega) (sigmaFml_depth_le M n ω)
    have h2 := Nat.pow_le_pow_left (Nat.add_le_add_right hp 1) 2
    omega
  · have h1 := sigmaFml_size_le M n ω
    have h2 : 2 ^ (sigmaSizeExp M n + 3) ≤ 3 ^ (sigmaSizeExp M n + 3) :=
      Nat.pow_le_pow_left (by norm_num) _
    have h3 : 8 * 2 ^ sigmaSizeExp M n = 2 ^ (sigmaSizeExp M n + 3) := by rw [Nat.pow_add]; ring
    omega

/-! ## Section 6: Good Slices Exist Beyond Every Threshold -/

/-- `f` is polynomially bounded: `f n ≤ c * (n + 1) ^ d` for all `n`. -/
def PolyBound (f : Nat → Nat) : Prop := ∃ c d : Nat, ∀ n, f n ≤ c * (n + 1) ^ d

/-- Constants are polynomially bounded. -/
theorem PolyBound.const (a : Nat) : PolyBound (fun _ => a) := ⟨a, 0, fun n => by simp⟩

/-- The identity is polynomially bounded. -/
theorem PolyBound.ident : PolyBound (fun n => n) := ⟨1, 1, fun n => by simp⟩

/-- Polynomially bounded functions are closed under addition. -/
theorem PolyBound.add {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n + g n) := by
  obtain ⟨c1, d1, h1⟩ := hf
  obtain ⟨c2, d2, h2⟩ := hg
  refine ⟨c1 + c2, d1 + d2, fun n => ?_⟩
  have e1 : (n + 1) ^ d1 ≤ (n + 1) ^ (d1 + d2) := Nat.pow_le_pow_right (by omega) (by omega)
  have e2 : (n + 1) ^ d2 ≤ (n + 1) ^ (d1 + d2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := h1 n; have := h2 n
  have := Nat.mul_le_mul_left c1 e1; have := Nat.mul_le_mul_left c2 e2
  show f n + g n ≤ (c1 + c2) * (n + 1) ^ (d1 + d2)
  rw [Nat.add_mul]; omega

/-- Polynomially bounded functions are closed under multiplication. -/
theorem PolyBound.mul {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n * g n) := by
  obtain ⟨c1, d1, h1⟩ := hf
  obtain ⟨c2, d2, h2⟩ := hg
  refine ⟨c1 * c2, d1 + d2, fun n => ?_⟩
  calc f n * g n ≤ (c1 * (n + 1) ^ d1) * (c2 * (n + 1) ^ d2) := Nat.mul_le_mul (h1 n) (h2 n)
    _ = c1 * c2 * (n + 1) ^ (d1 + d2) := by rw [Nat.pow_add]; ring

/-- Polynomially bounded functions are closed under fixed powers. -/
theorem PolyBound.pow {f : Nat → Nat} (hf : PolyBound f) (m : Nat) :
    PolyBound (fun n => f n ^ m) := by
  obtain ⟨c, d, h⟩ := hf
  refine ⟨c ^ m, d * m, fun n => ?_⟩
  calc f n ^ m ≤ (c * (n + 1) ^ d) ^ m := Nat.pow_le_pow_left (h n) m
    _ = c ^ m * (n + 1) ^ (d * m) := by rw [Nat.mul_pow, Nat.pow_mul]

/-- Every polynomial is eventually dominated by `2 ^ n`. -/
theorem poly_le_two_pow_eventually (c d : Nat) : ∃ n0, ∀ n ≥ n0, c * (n + 1) ^ d ≤ 2 ^ n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt d (one_lt_two : (1 : ℝ) < 2)
  have hε : (0 : ℝ) < 1 / ((c : ℝ) * 2 ^ d + 1) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h.eventually (gt_mem_nhds hε))
  refine ⟨max N 1, fun n hn => ?_⟩
  have h1 := hN n (le_of_max_le_left hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have h2pos : (0 : ℝ) < 2 ^ n := by positivity
  have hK : (0 : ℝ) < (c : ℝ) * 2 ^ d + 1 := by positivity
  rw [div_lt_div_iff₀ h2pos hK, one_mul] at h1
  have hle : ((n : ℝ) + 1) ^ d ≤ (2 * n) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
  have hnd : (0 : ℝ) ≤ (n : ℝ) ^ d := by positivity
  have key : ((c * (n + 1) ^ d : Nat) : ℝ) ≤ ((2 ^ n : Nat) : ℝ) := by
    push_cast
    calc (c : ℝ) * (n + 1) ^ d ≤ c * (2 * n) ^ d := by gcongr
      _ = c * 2 ^ d * n ^ d := by ring
      _ ≤ n ^ d * (c * 2 ^ d + 1) := by nlinarith
      _ ≤ 2 ^ n := le_of_lt h1
  exact_mod_cast key

/-- The left-hand side of `GoodSlice M n` is polynomially bounded in `n`. -/
theorem goodSlice_lhs_polyBound (M : SigmaMachine) :
    PolyBound (fun n => 16 * ((2 * (sigmaSizeExp M n + 3)) ^ (M.alternations + 2) + 1) ^ 2) := by
  have hw : PolyBound (fun n => M.witBound n) :=
    (PolyBound.const _).mul ((PolyBound.ident.add (PolyBound.const 1)).pow _)
  have hF : PolyBound (fun n => sigmaFuelBound M n) :=
    (PolyBound.const _).mul ((((PolyBound.const _).mul
      ((PolyBound.ident.add hw).add (PolyBound.const 1))).add (PolyBound.const 1)).pow _)
  have hE : PolyBound (fun n => sigmaSizeExp M n) :=
    (((hw.add (PolyBound.const 1)).mul (PolyBound.const _)).add
      ((PolyBound.const 2).mul hF)).add (PolyBound.const 2)
  exact (PolyBound.const 16).mul (((((PolyBound.const 2).mul
    (hE.add (PolyBound.const 3))).pow _).add (PolyBound.const 1)).pow 2)

/-- For every machine `M`, every sufficiently long slice is good. -/
theorem goodSlice_eventually (M : SigmaMachine) : ∃ n0, ∀ n ≥ n0, GoodSlice M n := by
  obtain ⟨c, d, h⟩ := goodSlice_lhs_polyBound M
  obtain ⟨n0, h0⟩ := poly_le_two_pow_eventually c d
  exact ⟨n0, fun n hn => (h n).trans ((h0 n hn).trans (Nat.le_succ _))⟩

/-! ## Section 7: A Linear-Space Oracle Register Machine for `oddParityLang` -/

/-- Instructions of oracle register machines. -/
inductive CInstr where
  -- Set register `r` to the all-`false` word of the input length.
  | zero (r : Nat)
  -- Little-endian binary increment of register `r` (wrapping around at its length).
  | incr (r : Nat)
  -- Query the oracle on the contents of register `r` and `xor` the answer into the accumulator.
  | query (r : Nat)
  -- Jump to `tgt` if register `r` is all-`false`, otherwise fall through.
  | jumpIfZero (r tgt : Nat)
  -- Unconditional jump to `tgt`.
  | jump (tgt : Nat)
  -- Halt and output the accumulator.
  | halt

/-- An oracle register program: number of registers and instruction list. -/
structure CProgram where
  -- Number of registers (all initially empty).
  regs : Nat
  -- Instruction list, indexed by the program counter.
  instrs : List CInstr

/-- Configuration of an oracle register machine. -/
structure CState where
  -- Program counter.
  pc : Nat
  -- Register contents.
  regs : List Word
  -- One-bit accumulator.
  acc : Bool

/-- Initial configuration: `pc = 0`, all registers empty, accumulator `false`. -/
def CProgram.init (P : CProgram) : CState := ⟨0, List.replicate P.regs [], false⟩

/-- Little-endian binary increment, wrapping around at the word length. -/
def incrLE : Word → Word
  | [] => []
  | false :: w => true :: w
  | true :: w => false :: incrLE w

/-- One step of `P` on input `x` relative to oracle `A`; `none` at `halt` or an invalid `pc`. -/
def CProgram.step (P : CProgram) (A : Word → Bool) (x : Word) (s : CState) : Option CState :=
  match P.instrs[s.pc]? with
  | none => none
  | some .halt => none
  | some (.zero r) => some ⟨s.pc + 1, s.regs.set r (List.replicate x.length false), s.acc⟩
  | some (.incr r) => some ⟨s.pc + 1, s.regs.set r (incrLE (s.regs.getD r [])), s.acc⟩
  | some (.query r) => some ⟨s.pc + 1, s.regs, xor s.acc (A (s.regs.getD r []))⟩
  | some (.jumpIfZero r t) =>
      some ⟨if (s.regs.getD r []).all (· == false) then t else s.pc + 1, s.regs, s.acc⟩
  | some (.jump t) => some ⟨t, s.regs, s.acc⟩

/-- Runs `P` for at most `t` steps, stopping at the first halting configuration. -/
def CProgram.run (P : CProgram) (A : Word → Bool) (x : Word) : Nat → CState → CState
  | 0, s => s
  | t + 1, s => match P.step A x s with
    | none => s
    | some s' => P.run A x t s'

/-- Output of a configuration: the accumulator if the current instruction is `halt`. -/
def CProgram.output (P : CProgram) (s : CState) : Option Bool :=
  match P.instrs[s.pc]? with
  | some .halt => some s.acc
  | _ => none

/-- Space of a configuration: total length of all registers. -/
def CState.space (s : CState) : Nat := (s.regs.map List.length).sum

/-- `L` is decided relative to `A` by an oracle register program whose configurations use
register space `≤ c * (|x| + 1) ^ k` throughout the run (a sub-class of `PSPACE^A`). -/
def InCounterPSPACEA (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ (P : CProgram) (c k : Nat), ∀ x : Word, ∃ t : Nat,
    P.output (P.run A x t P.init) = some (L x) ∧
      ∀ t' ≤ t, (P.run A x t' P.init).space ≤ c * (x.length + 1) ^ k

/-- A run from a halted configuration stays put. -/
theorem CProgram.run_of_step_none (P : CProgram) (A : Word → Bool) (x : Word) {s : CState}
    (h : P.step A x s = none) : ∀ t, P.run A x t s = s
  | 0 => rfl
  | t + 1 => by simp [CProgram.run, h]

/-- Runs compose: `a + b` steps are `a` steps followed by `b` steps. -/
theorem CProgram.run_add (P : CProgram) (A : Word → Bool) (x : Word) :
    ∀ (a b : Nat) (s : CState), P.run A x (a + b) s = P.run A x b (P.run A x a s)
  | 0, b, s => by simp [CProgram.run]
  | a + 1, b, s => by
      rw [show a + 1 + b = (a + b) + 1 by omega]
      cases h : P.step A x s with
      | none => simp [CProgram.run, h, P.run_of_step_none A x h]
      | some s' => simp only [CProgram.run, h]; exact P.run_add A x a b s'

/-- `incrLE` preserves length. -/
@[simp] theorem incrLE_length (w : Word) : (incrLE w).length = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [incrLE, ih]

/-- `incrLE` adds one modulo `2 ^ |w|`. -/
theorem valLE_incrLE (w : Word) : valLE (incrLE w) = (valLE w + 1) % 2 ^ w.length := by
  induction w with
  | nil => simp [incrLE, valLE]
  | cons b w ih =>
      have hlt := valLE_lt w
      cases b
      · simp only [incrLE, valLE, List.length_cons, Nat.pow_succ, Bool.false_eq_true, ite_false,
          ite_true]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · simp only [incrLE, valLE, ih, List.length_cons, Nat.pow_succ, Bool.false_eq_true,
          ite_false, ite_true]
        rw [show 1 + 2 * valLE w + 1 = 2 * (valLE w + 1) by ring, Nat.mul_comm (2 ^ w.length) 2,
          Nat.mul_mod_mul_left]; ring

/-- A word has little-endian value `0` iff all its bits are `false`. -/
theorem valLE_eq_zero_iff (w : Word) : valLE w = 0 ↔ w.all (· == false) = true := by
  induction w with
  | nil => simp [valLE]
  | cons b w ih => cases b <;> simp [valLE, ih]

/-- The `i`-th word visited by the counter on slice `n`: `incrLE` iterated `i` times on `0^n`. -/
def counterWord (n i : Nat) : Word := incrLE^[i] (List.replicate n false)

/-- Counter words have length `n`. -/
@[simp] theorem counterWord_length (n i : Nat) : (counterWord n i).length = n := by
  induction i with
  | zero => simp [counterWord]
  | succ i ih =>
      rw [counterWord, Function.iterate_succ_apply', incrLE_length]; exact ih

/-- The `i`-th counter word has value `i mod 2 ^ n`. -/
theorem valLE_counterWord (n i : Nat) : valLE (counterWord n i) = i % 2 ^ n := by
  induction i with
  | zero =>
      have : valLE (List.replicate n false) = 0 := (valLE_eq_zero_iff _).mpr (by simp)
      simpa [counterWord] using this
  | succ i ih =>
      have h : counterWord n (i + 1) = incrLE (counterWord n i) := by
        simp only [counterWord, Function.iterate_succ_apply']
      rw [h, valLE_incrLE, ih, counterWord_length, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- The oracle bit at the `i`-th counter word is bit `i` of slice `n`. -/
theorem oracleOf_counterWord (ω : Nat → Bool) (n i : Nat) (hi : i < 2 ^ n) :
    oracleOf ω (counterWord n i) = ω (2 ^ n - 1 + i) := by
  simp [oracleOf, wordCode, valLE_counterWord, Nat.mod_eq_of_lt hi]

/-- The verified parity program: zero a counter, then loop `acc ^= A(counter)`, increment,
and stop once the counter wraps around to `0^n`. -/
def parityProgram : CProgram :=
  ⟨1, [.zero 0, .query 0, .incr 0, .jumpIfZero 0 5, .jump 1, .halt]⟩

/-- Parity of the first `i` bits of slice `n` of `ω`. -/
def partialParity (ω : Nat → Bool) (n i : Nat) : Bool :=
  parityWord ((List.range i).map (fun j => ω (2 ^ n - 1 + j)))

/-- Loop-head configuration after `i` iterations. -/
def loopState (ω : Nat → Bool) (n i : Nat) : CState :=
  ⟨1, [counterWord n i], partialParity ω n i⟩

/-- Extending the partial parity by one bit. -/
theorem partialParity_succ (ω : Nat → Bool) (n i : Nat) :
    partialParity ω n (i + 1) = xor (partialParity ω n i) (ω (2 ^ n - 1 + i)) := by
  simp [partialParity, List.range_succ, parityWord_append, parityWord_cons]

/-- The first step reaches the loop head with `0` iterations. -/
theorem parityProgram_run_one (ω : Nat → Bool) (x : Word) :
    parityProgram.run (oracleOf ω) x 1 parityProgram.init = loopState ω x.length 0 := by
  simp [CProgram.run, CProgram.step, parityProgram, CProgram.init, loopState, counterWord,
    partialParity]

/-- One full loop iteration (4 steps) when the counter does not wrap. -/
theorem parityProgram_loop (ω : Nat → Bool) (x : Word) (i : Nat) (hi : i + 1 < 2 ^ x.length) :
    parityProgram.run (oracleOf ω) x 4 (loopState ω x.length i) =
      loopState ω x.length (i + 1) := by
  have hz : (counterWord x.length (i + 1)).all (· == false) = false := by
    have h := valLE_counterWord x.length (i + 1)
    rw [Nat.mod_eq_of_lt hi] at h
    cases hc : (counterWord x.length (i + 1)).all (· == false)
    · rfl
    · have := (valLE_eq_zero_iff _).mpr hc; omega
  have hinc : incrLE (counterWord x.length i) = counterWord x.length (i + 1) := by
    simp only [counterWord, Function.iterate_succ_apply']
  have hz' : true ∈ counterWord x.length (i + 1) := by simpa using hz
  simp [CProgram.run, CProgram.step, parityProgram, loopState, hinc, hz',
    oracleOf_counterWord ω x.length i (by omega), partialParity_succ]

/-- The final iteration (3 steps) when the counter wraps, reaching `halt` with the full
slice parity in the accumulator. -/
theorem parityProgram_last (ω : Nat → Bool) (x : Word) :
    parityProgram.run (oracleOf ω) x 3 (loopState ω x.length (2 ^ x.length - 1)) =
      ⟨5, [counterWord x.length (2 ^ x.length)], partialParity ω x.length (2 ^ x.length)⟩ := by
  have hp : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
  have hz : (counterWord x.length (2 ^ x.length)).all (· == false) = true := by
    apply (valLE_eq_zero_iff _).mp
    rw [valLE_counterWord, Nat.mod_self]
  have hinc : incrLE (counterWord x.length (2 ^ x.length - 1)) =
      counterWord x.length (2 ^ x.length) := by
    conv_rhs => rw [show 2 ^ x.length = (2 ^ x.length - 1) + 1 by omega]
    simp only [counterWord, Function.iterate_succ_apply']
  have hpar : partialParity ω x.length (2 ^ x.length) =
      xor (partialParity ω x.length (2 ^ x.length - 1)) (ω (2 ^ x.length - 1 +
        (2 ^ x.length - 1))) := by
    conv_lhs => rw [show 2 ^ x.length = (2 ^ x.length - 1) + 1 by omega]
    exact partialParity_succ ω x.length _
  have hz' : true ∉ counterWord x.length (2 ^ x.length) := by simpa using hz
  simp [CProgram.run, CProgram.step, parityProgram, loopState, hinc, hz',
    oracleOf_counterWord ω x.length (2 ^ x.length - 1) (by omega), hpar]

/-- After `1 + 4 * i` steps the program is at the loop head with `i` iterations done. -/
theorem parityProgram_run_loop (ω : Nat → Bool) (x : Word) :
    ∀ i, i < 2 ^ x.length →
      parityProgram.run (oracleOf ω) x (1 + 4 * i) parityProgram.init = loopState ω x.length i
  | 0, _ => parityProgram_run_one ω x
  | i + 1, hi => by
      rw [show 1 + 4 * (i + 1) = (1 + 4 * i) + 4 by ring, CProgram.run_add,
        parityProgram_run_loop ω x i (by omega), parityProgram_loop ω x i hi]

/-- Total running time of the parity program on inputs of length `n`. -/
def parityTime (n : Nat) : Nat := 1 + 4 * (2 ^ n - 1) + 3

/-- The parity program halts with output `oddParityLang ω x`. -/
theorem parityProgram_output (ω : Nat → Bool) (x : Word) :
    parityProgram.output (parityProgram.run (oracleOf ω) x (parityTime x.length)
      parityProgram.init) = some (oddParityLang ω x) := by
  have hp : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
  rw [parityTime, CProgram.run_add, parityProgram_run_loop ω x _ (by omega), parityProgram_last]
  simp [CProgram.output, parityProgram, oddParityLang, partialParity, sliceBits]

/-- Register-shape invariant of the parity program: a single register that is empty or has the
input length. -/
def ParityInv (x : Word) (s : CState) : Prop :=
  s.regs = [[]] ∨ ∃ w : Word, s.regs = [w] ∧ w.length = x.length

/-- Each step of the parity program preserves the register-shape invariant. -/
theorem parityInv_step (A : Word → Bool) (x : Word) {s s' : CState} (hs : ParityInv x s)
    (h : parityProgram.step A x s = some s') : ParityInv x s' := by
  unfold CProgram.step at h
  rcases hget : parityProgram.instrs[s.pc]? with _ | ins
  · simp [hget] at h
  · have hmem : ins ∈ parityProgram.instrs := List.mem_of_getElem? hget
    simp only [parityProgram, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rw [hget] at h
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Option.some.injEq] at h; subst h
      right; refine ⟨List.replicate x.length false, ?_, by simp⟩
      rcases hs with h1 | ⟨w, h1, _⟩ <;> simp [h1]
    · simp only [Option.some.injEq] at h; subst h; exact hs
    · simp only [Option.some.injEq] at h; subst h
      rcases hs with h1 | ⟨w, h1, h2⟩
      · left; simp [h1, incrLE]
      · right; exact ⟨incrLE w, by simp [h1], by simp [h2]⟩
    · simp only [Option.some.injEq] at h; subst h; exact hs
    · simp only [Option.some.injEq] at h; subst h; exact hs
    · simp at h

/-- Runs of the parity program preserve the register-shape invariant. -/
theorem parityInv_run (A : Word → Bool) (x : Word) :
    ∀ (t : Nat) (s : CState), ParityInv x s → ParityInv x (parityProgram.run A x t s)
  | 0, s, hs => hs
  | t + 1, s, hs => by
      cases h : parityProgram.step A x s with
      | none => simp only [CProgram.run, h]; exact hs
      | some s' => simp only [CProgram.run, h]; exact parityInv_run A x t s' (parityInv_step A x hs h)

/-- Configurations satisfying the invariant use space `≤ |x|`. -/
theorem parityInv_space {x : Word} {s : CState} (hs : ParityInv x s) : s.space ≤ x.length := by
  rcases hs with h | ⟨w, h, hw⟩
  · simp [CState.space, h]
  · simp [CState.space, h, hw]

/-- Cai's test language is in (linear-space) `PSPACE^A` for every oracle `ω`: the parity program
decides `oddParityLang ω` using register space `≤ |x|`. -/
theorem oddParityLang_inCounterPSPACE (ω : Nat → Bool) :
    InCounterPSPACEA (oracleOf ω) (oddParityLang ω) := by
  refine ⟨parityProgram, 1, 1, fun x => ⟨parityTime x.length, parityProgram_output ω x,
    fun t' _ => ?_⟩⟩
  have hinv : ParityInv x parityProgram.init := Or.inl rfl
  have := parityInv_space (parityInv_run (oracleOf ω) x t' _ hinv)
  simp only [Nat.pow_one, Nat.one_mul]; omega

end PNP.Cai89PHToAC0OracleCore
