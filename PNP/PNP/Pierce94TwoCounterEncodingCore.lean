/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Pierce94FullFsubCore
import PNP.MinskyPartrec
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Two-Counter Machines & Pierce's (1994) Full `F_<:` Encoding Core

This module formalizes concrete two-counter Minsky machines (`P2CM`), proves their universality
and halting equivalence with Mathlib's `Nat.Partrec.Code` via `PNP.MinskyPartrec` and Minsky's
Gödel-prime encoding (Minsky 1961), and constructs Benjamin C. Pierce's exact encoding of
two-counter / row-machine execution into algorithmic Full `F_<:` subtyping using Pierce's
negation macro `¬S := ∀ X <: S. X` (*Bounded Quantification Is Undecidable*, *Information and
Computation* 112(1):131–165, July 1994, `doi:10.1006/inco.1994.1055`).

## Main Components

1. **Two-Counter Minsky Machines (`P2CM`, `P2CMInstr`, `P2CMConfig`, `p2cmStep`):**
   - Concrete deterministic two-counter machines with `halt`, `inc c next`, and
     `decJump c ifZero ifPos` instructions over counters `c0` and `c1`.
   - Multi-step execution (`p2cmStepN`), exact halting (`P2CMHaltsIn`), and halting (`P2CMHalts`).
2. **Constructive `RawRegProg → P2CM` Compilation (`compileRegToP2CM`, `compileCodeToP2CM`):**
   - Computable prime enumerator (`isPrimeBool`, `nextPrime`, `nthPrime`), Gödel register
     encoding (`godelRegs`), and verified `O(p)` two-counter arithmetic blocks (`mulBlock`,
     `divTestBlock`) compiling any multi-register `RawRegProg` from `PNP.MinskyPartrec` to a
     two-counter machine `P2CM` with exact bidirectional halting equivalence
     (`compileRegToP2CM_halts_iff`, `compileCodeToP2CM_halts_iff`).
3. **Pierce's Full `F_<:` Encoding (`zeroTy`, `succTy`, `tupleTy`, `pickTy`, `callRHS`, `progTy`):**
   - Encodes counter numerals (`zeroTy`, `succTy`, `numTy`), state dispatch tables (`tupleTy`,
     `pickTy`), self-applying closed program contexts (`progTy M`), and configurations
     (`encodeConfig M cfg`) strictly in acyclic Full `F_<:` contexts using `neg S := ∀ X <: S. X`.
   - Invariants `RepresentsProg M Γ s` and `RepresentsCounter Γ T n` tracking variable chains
     inside the growing subtyping context.
4. **Lockstep Simulation (`encode_step_iff`, `encode_step_algSubD_lt`, `encode_halt_algSub`):**
   - Proves exact step-by-step bidirectional lockstep equivalence between `P2CM` transitions and
     algorithmic Full `F_<:` subtyping steps, with strict derivation-size decrease (`d' < d`) on
     every non-halting transition and direct `⊤`-termination at `.halt`.

## Prior-Art Credit

Two-counter machine universality via Gödel-prime encoding is due to Marvin L. Minsky (1961,
*Annals of Mathematics* 74(3):437–455). The encoding of counter/row-machine transitions into
Full `F_<:` subtyping via `¬S := ∀ X <: S. X` and self-applying bounded quantifiers is due to
Benjamin C. Pierce (POPL 1992; *Information and Computation* 112(1):131–165, 1994,
`doi:10.1006/inco.1994.1055`). Prior mechanizations include Forster and Kirst's Coq Library of
Undecidability Proofs (`Fsub` undecidability) and `cslib`.
-/

namespace PNP.Pierce94TwoCounterEncodingCore

open PNP.Pierce94FullFsubCore
open PNP.ClockedSearch
open PNP.RegisterMachineBlock
open PNP.MinskyPartrec
open Nat.Partrec (Code)

/-! ## Section 1: Concrete Two-Counter Minsky Machines (`P2CM`) -/

/-- Identifies one of the two natural-number counters of a `P2CM` machine. -/
inductive CounterId : Type where
  -- Primary counter `c0`.
  | c0 : CounterId
  -- Secondary counter `c1`.
  | c1 : CounterId
  deriving DecidableEq, Repr

/-- Single instruction of a concrete two-counter Minsky machine (`P2CM`). -/
inductive P2CMInstr : Type where
  -- Halts execution immediately.
  | halt : P2CMInstr
  -- Increments counter `c` and jumps to `next`.
  | inc (c : CounterId) (next : Nat) : P2CMInstr
  -- If counter `c` is zero, jumps to `ifZero`; otherwise decrements `c` and jumps to `ifPos`.
  | decJump (c : CounterId) (ifZero ifPos : Nat) : P2CMInstr
  deriving DecidableEq, Repr

/-- A two-counter Minsky machine program represented as a list of instructions. -/
abbrev P2CM := List P2CMInstr

/-- Configuration `(pc, c0, c1)` of a two-counter Minsky machine. -/
structure P2CMConfig : Type where
  -- Program counter indexing into the instruction list.
  pc : Nat
  -- Current value of counter `c0`.
  c0 : Nat
  -- Current value of counter `c1`.
  c1 : Nat
  deriving DecidableEq, Repr

/-- Single deterministic transition step of a `P2CM` machine (`none` denotes halting). -/
def p2cmStep (M : P2CM) (cfg : P2CMConfig) : Option P2CMConfig :=
  match M[cfg.pc]? with
  | none => none
  | some .halt => none
  | some (.inc .c0 q) => some ⟨q, cfg.c0 + 1, cfg.c1⟩
  | some (.inc .c1 q) => some ⟨q, cfg.c0, cfg.c1 + 1⟩
  | some (.decJump .c0 qz qp) =>
    if cfg.c0 = 0 then some ⟨qz, 0, cfg.c1⟩ else some ⟨qp, cfg.c0 - 1, cfg.c1⟩
  | some (.decJump .c1 qz qp) =>
    if cfg.c1 = 0 then some ⟨qz, cfg.c0, 0⟩ else some ⟨qp, cfg.c0, cfg.c1 - 1⟩

/-- Iterated `t`-step deterministic execution of a `P2CM` machine. -/
def p2cmStepN (M : P2CM) : Nat → P2CMConfig → Option P2CMConfig
  | 0, cfg => some cfg
  | t + 1, cfg => (p2cmStep M cfg).bind (p2cmStepN M t)

/-- Zero steps of `p2cmStepN` returns `some cfg`. -/
@[simp] theorem p2cmStepN_zero (M : P2CM) (cfg : P2CMConfig) :
    p2cmStepN M 0 cfg = some cfg := rfl

/-- One step of `p2cmStepN` agrees with `p2cmStep`. -/
@[simp] theorem p2cmStepN_one (M : P2CM) (cfg : P2CMConfig) :
    p2cmStepN M 1 cfg = p2cmStep M cfg := by
  simp only [p2cmStepN]
  cases p2cmStep M cfg <;> rfl

/-- Additive composition of multi-step `P2CM` execution. -/
theorem p2cmStepN_add (M : P2CM) (t₁ t₂ : Nat) (cfg : P2CMConfig) :
    p2cmStepN M (t₁ + t₂) cfg = (p2cmStepN M t₁ cfg).bind (p2cmStepN M t₂) := by
  induction t₁ generalizing cfg with
  | zero => simp [p2cmStepN]
  | succ t₁ ih =>
    rw [Nat.succ_add, p2cmStepN, p2cmStepN]
    cases hs : p2cmStep M cfg with
    | none => rfl
    | some cfg' => exact ih cfg'

/-- Transitivity of multi-step `P2CM` execution. -/
theorem p2cmStepN_trans {M : P2CM} {t₁ t₂ : Nat} {a b c : P2CMConfig}
    (h1 : p2cmStepN M t₁ a = some b) (h2 : p2cmStepN M t₂ b = some c) :
    p2cmStepN M (t₁ + t₂) a = some c := by
  rw [p2cmStepN_add, h1]
  exact h2

/-- Exact `t`-step halting predicate for a `P2CM` machine. -/
def P2CMHaltsIn (M : P2CM) (t : Nat) (cfg cfgEnd : P2CMConfig) : Prop :=
  p2cmStepN M t cfg = some cfgEnd ∧ p2cmStep M cfgEnd = none

/-- Existential halting predicate for a `P2CM` machine starting from `cfg`. -/
def P2CMHalts (M : P2CM) (cfg : P2CMConfig) : Prop :=
  ∃ t cfgEnd, P2CMHaltsIn M t cfg cfgEnd

/-- Stepping forward preserves `P2CMHalts` in both directions. -/
theorem p2cmHalts_of_stepN {M : P2CM} {t : Nat} {a b : P2CMConfig}
    (h : p2cmStepN M t a = some b) : P2CMHalts M a ↔ P2CMHalts M b := by
  constructor
  · rintro ⟨T, cfgEnd, hT, hnone⟩
    have hle : t ≤ T := by
      by_contra hgt
      have hlt : T < t := Nat.lt_of_not_ge hgt
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
      have hsplit : t = T + (d + 1) := by omega
      rw [hsplit, p2cmStepN_add, hT] at h
      simp only [Option.bind_some, p2cmStepN, hnone, Option.bind_none] at h
      cases h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [p2cmStepN_add, h] at hT
    exact ⟨d, cfgEnd, hT, hnone⟩
  · rintro ⟨T, cfgEnd, hT, hnone⟩
    exact ⟨t + T, cfgEnd, p2cmStepN_trans h hT, hnone⟩

/-- Halting in `0` steps when `p2cmStep M cfg = none`. -/
theorem p2cmHalts_of_none {M : P2CM} {cfg : P2CMConfig} (h : p2cmStep M cfg = none) :
    P2CMHalts M cfg :=
  ⟨0, cfg, rfl, h⟩

/-! ## Section 2: Computable Prime Enumeration and Gödel Register Encoding -/

/-- Trial-division helper returning `true` iff some `d` with `2 ≤ d < min k n` divides `n`. -/
def hasDivisor (n : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => (decide (2 ≤ k) && decide (k < n) && decide (n % k = 0)) || hasDivisor n k

/-- Correctness of `hasDivisor`. -/
theorem hasDivisor_iff (n k : Nat) :
    hasDivisor n k = true ↔ ∃ d, 2 ≤ d ∧ d < k ∧ d < n ∧ d ∣ n := by
  induction k with
  | zero => simp [hasDivisor]
  | succ k ih =>
    simp only [hasDivisor, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨⟨h2, hlt⟩, hmod⟩ | ⟨d, h2, hdk, hdn, hdvd⟩)
      · exact ⟨k, h2, Nat.lt_succ_self k, hlt, Nat.dvd_of_mod_eq_zero hmod⟩
      · exact ⟨d, h2, Nat.lt_succ_of_lt hdk, hdn, hdvd⟩
    · rintro ⟨d, h2, hdk, hdn, hdvd⟩
      by_cases h : d = k
      · subst h; exact Or.inl ⟨⟨h2, hdn⟩, Nat.mod_eq_zero_of_dvd hdvd⟩
      · exact Or.inr ⟨d, h2, by omega, hdn, hdvd⟩

/-- Computable Boolean primality tester. -/
def isPrimeBool (n : Nat) : Bool :=
  decide (2 ≤ n) && !hasDivisor n n

/-- Exact correctness of `isPrimeBool`: `isPrimeBool n = true ↔ Nat.Prime n`. -/
theorem isPrimeBool_iff (n : Nat) : isPrimeBool n = true ↔ Nat.Prime n := by
  simp only [isPrimeBool, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  rw [Nat.prime_def_lt]
  constructor
  · rintro ⟨h2, hnd⟩
    refine ⟨h2, fun m hmn hdvd => ?_⟩
    by_cases hm2 : 2 ≤ m
    · have htr : hasDivisor n n = true := (hasDivisor_iff n n).mpr ⟨m, hm2, hmn, hmn, hdvd⟩
      rw [htr] at hnd; cases hnd
    · have hm0 : m ≠ 0 := fun h0 => by subst h0; simp only [zero_dvd_iff] at hdvd; omega
      omega
  · rintro ⟨h2, hdiv⟩
    refine ⟨h2, ?_⟩
    cases h : hasDivisor n n with
    | false => rfl
    | true =>
      obtain ⟨d, h2d, _, hdn, hdvd⟩ := (hasDivisor_iff n n).mp h
      have hd1 := hdiv d hdn hdvd
      omega

/-- Existence of a prime strictly greater than `k` (Euclid's factorial argument). -/
private theorem exists_prime_gt (k : Nat) : ∃ p, k + 1 ≤ p ∧ Nat.Prime p := by
  have hne : k.factorial + 1 ≠ 1 := by
    have hpos := Nat.factorial_pos k
    omega
  refine ⟨(k.factorial + 1).minFac, ?_, Nat.minFac_prime hne⟩
  by_contra hlt
  have hle : (k.factorial + 1).minFac ≤ k := by omega
  have hp := Nat.minFac_prime hne
  have hd1 : (k.factorial + 1).minFac ∣ k.factorial := Nat.dvd_factorial hp.pos hle
  have hd2 : (k.factorial + 1).minFac ∣ k.factorial + 1 := Nat.minFac_dvd _
  have hd3 : (k.factorial + 1).minFac ∣ 1 := (Nat.dvd_add_right hd1).mp hd2
  exact hp.not_dvd_one hd3

/-- Least prime strictly greater than `k`. -/
noncomputable def nextPrime (k : Nat) : Nat :=
  Nat.find (exists_prime_gt k)

/-- `nextPrime k` is strictly greater than `k` and prime. -/
theorem nextPrime_spec (k : Nat) : k + 1 ≤ nextPrime k ∧ Nat.Prime (nextPrime k) :=
  Nat.find_spec (exists_prime_gt k)

/-- Strict enumeration of primes: `nthPrime 0 = 2`, `nthPrime 1 = 3`, `nthPrime 2 = 5`, ... -/
noncomputable def nthPrime : Nat → Nat
  | 0 => 2
  | j + 1 => nextPrime (nthPrime j)

/-- Every `nthPrime j` is prime. -/
theorem nthPrime_prime (j : Nat) : Nat.Prime (nthPrime j) := by
  cases j with
  | zero => exact Nat.prime_two
  | succ j => exact (nextPrime_spec (nthPrime j)).2

/-- Every `nthPrime j` is at least `2`. -/
theorem nthPrime_ge_two (j : Nat) : 2 ≤ nthPrime j :=
  (nthPrime_prime j).two_le

/-- `nthPrime` strictly increases at every step. -/
theorem nthPrime_lt_succ (j : Nat) : nthPrime j < nthPrime (j + 1) :=
  (nextPrime_spec (nthPrime j)).1

/-- `nthPrime` is strictly monotone. -/
theorem nthPrime_strictMono : StrictMono nthPrime :=
  strictMono_nat_of_lt_succ nthPrime_lt_succ

/-- `nthPrime` is injective. -/
theorem nthPrime_injective : Function.Injective nthPrime :=
  nthPrime_strictMono.injective

/-- Gödel prime-power product encoding the first `r` registers of `regs`:
`∏ j ∈ Finset.range r, (nthPrime j) ^ (regs.getD j 0)`. -/
noncomputable def godelRegs (r : Nat) (regs : List Nat) : Nat :=
  ∏ j ∈ Finset.range r, (nthPrime j) ^ (regs.getD j 0)

/-- `godelRegs` is always strictly positive. -/
theorem godelRegs_pos (r : Nat) (regs : List Nat) : 0 < godelRegs r regs := by
  unfold godelRegs
  classical
  induction (Finset.range r) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Nat.mul_pos (Nat.pow_pos (nthPrime_prime a).pos) ih

/-- All-zero register state has Gödel encoding `1`. -/
theorem godelRegs_replicate_zero (r : Nat) : godelRegs r (List.replicate r 0) = 1 := by
  unfold godelRegs
  apply Finset.prod_eq_one
  intro j hj
  have hlt : j < r := Finset.mem_range.mp hj
  have hget : (List.replicate r 0).getD j 0 = 0 := by
    simp [List.getD_eq_getElem?_getD, hlt]
  rw [hget, pow_zero]

/-- Helper for `getD` after `List.set` when `j < regs.length`. -/
private theorem getD_set_eq {regs : List Nat} {j : Nat} (hj : j < regs.length) (v i : Nat) :
    (regs.set j v).getD i 0 = if i = j then v else regs.getD i 0 := by
  by_cases hij : i = j
  · subst hij
    simp [List.getD_eq_getElem?_getD, hj]
  · have hne : j ≠ i := Ne.symm hij
    simp [List.getD_eq_getElem?_getD, hij, hne]

/-- Updating register `j` multiplies `godelRegs` cleanly when incrementing by `1`. -/
theorem godelRegs_inc {r j : Nat} {regs : List Nat} (hj : j < r) (hlen : regs.length = r) :
    godelRegs r (regs.set j (regs.getD j 0 + 1)) = nthPrime j * godelRegs r regs := by
  unfold godelRegs
  have hmem : j ∈ Finset.range r := Finset.mem_range.mpr hj
  rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem]
  have hrest :
      ∏ i ∈ (Finset.range r).erase j, (nthPrime i) ^ ((regs.set j (regs.getD j 0 + 1)).getD i 0) =
      ∏ i ∈ (Finset.range r).erase j, (nthPrime i) ^ (regs.getD i 0) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
    rw [getD_set_eq (hlen.symm ▸ hj)]
    simp only [hne, ↓reduceIte]
  rw [hrest, getD_set_eq (hlen.symm ▸ hj)]
  simp only [↓reduceIte, pow_succ', mul_assoc]

/-- Helper: a prime dividing a finite product divides one of its factors. -/
private theorem prime_dvd_finset_prod {p : Nat} (hp : Nat.Prime p) {s : Finset Nat} {f : Nat → Nat}
    (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at h
    exact False.elim (hp.not_dvd_one h)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hidvd⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hidvd⟩

/-- When register `j` is `0`, `nthPrime j` does not divide `godelRegs r regs`. -/
theorem godelRegs_not_dvd_of_zero {r j : Nat} {regs : List Nat}
    (_hj : j < r) (hz : regs.getD j 0 = 0) : ¬ (nthPrime j ∣ godelRegs r regs) := by
  unfold godelRegs
  intro hdvd
  have hp := nthPrime_prime j
  obtain ⟨i, _, hidvd⟩ := prime_dvd_finset_prod hp hdvd
  have hpdvd : nthPrime j ∣ nthPrime i := hp.dvd_of_dvd_pow hidvd
  have heq : nthPrime j = nthPrime i := (Nat.prime_dvd_prime_iff_eq hp (nthPrime_prime i)).mp hpdvd
  have hij : j = i := nthPrime_injective heq
  subst hij
  rw [hz, pow_zero] at hidvd
  exact hp.not_dvd_one hidvd

/-- When register `j` is positive, `godelRegs r regs = nthPrime j * godelRegs r (regs.set j (v - 1))`. -/
theorem godelRegs_dec_of_pos {r j : Nat} {regs : List Nat}
    (hj : j < r) (hlen : regs.length = r) (hpos : 0 < regs.getD j 0) :
    godelRegs r regs = nthPrime j * godelRegs r (regs.set j (regs.getD j 0 - 1)) := by
  have h1 : (regs.set j (regs.getD j 0 - 1)).getD j 0 + 1 = regs.getD j 0 := by
    rw [getD_set_eq (hlen.symm ▸ hj)]
    simp only [↓reduceIte]
    omega
  have h2 : (regs.set j (regs.getD j 0 - 1)).set j ((regs.set j (regs.getD j 0 - 1)).getD j 0 + 1) =
      regs := by
    rw [h1, List.set_set]
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    by_cases hij : i = j
    · subst hij
      simp [List.getD_eq_getElem?_getD, hi2]
    · simp [List.getElem_set_ne (Ne.symm hij)]
  have hinc := godelRegs_inc (r := r) (j := j) (regs := regs.set j (regs.getD j 0 - 1))
    hj (by simp [hlen])
  rw [h2] at hinc
  exact hinc

/-! ## Section 3: Verified `2`-Counter Arithmetic Blocks and `RawRegProg → P2CM` Compiler -/

/-- `P2CM` instruction block multiplying counter `c0` by `p ≥ 1` (assuming `c1 = 0`), placed at
base address `off` and exiting to `exitTgt`. Total length is `p + 3`. -/
def mulBlock (p off exitTgt : Nat) : List P2CMInstr :=
  [.decJump .c0 (off + p + 1) (off + 1)] ++
  (List.range p).map (fun i =>
    .inc .c1 (if i + 1 < p then off + 2 + i else off)) ++
  [.decJump .c1 exitTgt (off + p + 2),
   .inc .c0 (off + p + 1)]

/-- Length of `mulBlock p off exitTgt` is `p + 3`. -/
@[simp] theorem mulBlock_length (p off exitTgt : Nat) :
    (mulBlock p off exitTgt).length = p + 3 := by
  simp [mulBlock]

/-- `P2CM` instruction block testing divisibility of `c0` by `p ≥ 2` (assuming `c1 = 0`),
placed at base address `off`: if `p ∣ c0`, moves `c0 / p` into `c0` (with `c1 = 0`) and exits to
`posTgt`; otherwise restores `(c0, 0)` and exits to `zeroTgt`. Total length is `3 * p + 3`. -/
def divTestBlock (p off zeroTgt posTgt : Nat) : List P2CMInstr :=
  [.decJump .c0 (off + p + 1) (off + 1)] ++
  (List.range (p - 1)).map (fun i =>
    .decJump .c0 (off + p + 3 + (p - 2 - i)) (off + 2 + i)) ++
  [.inc .c1 off,
   .decJump .c1 posTgt (off + p + 2),
   .inc .c0 (off + p + 1)] ++
  (List.range (p - 1)).map (fun i =>
    .inc .c0 (off + p + 4 + i)) ++
  [.decJump .c1 zeroTgt (off + 2 * p + 3)] ++
  (List.range p).map (fun i =>
    .inc .c0 (if i + 1 < p then off + 2 * p + 4 + i else off + 2 * p + 2))

/-- Length of `divTestBlock p off zeroTgt posTgt` is `3 * p + 3` for `p ≥ 2`. -/
theorem divTestBlock_length {p : Nat} (hp : 2 ≤ p) (off zeroTgt posTgt : Nat) :
    (divTestBlock p off zeroTgt posTgt).length = 3 * p + 3 := by
  simp [divTestBlock]; omega

/-- Predicate asserting that block `B` is installed verbatim in program `M` starting at `off`. -/
def BlockAt (M : P2CM) (off : Nat) (B : List P2CMInstr) : Prop :=
  ∀ i, i < B.length → M[off + i]? = B[i]?

/-- Helper extracting a single instruction from `BlockAt`. -/
theorem blockAt_get {M : P2CM} {off : Nat} {B : List P2CMInstr}
    (hb : BlockAt M off B) {i : Nat} (hi : i < B.length) :
    M[off + i]? = some (B[i]'hi) := by
  rw [hb i hi, List.getElem?_eq_getElem hi]

/-- Clean induction on remaining increments `r` inside `mulBlock` (`k + r = p`, `r ≥ 1`). -/
private theorem mulBlock_inc_steps {M : P2CM} {p off exitTgt : Nat}
    (hb : BlockAt M off (mulBlock p off exitTgt)) :
    ∀ r k, 1 ≤ r → k + r = p → ∀ c0 c1,
      p2cmStepN M r ⟨off + 1 + k, c0, c1⟩ = some ⟨off, c0, c1 + r⟩ := by
  intro r
  induction r with
  | zero => intro _ h1; omega
  | succ r ih =>
    intro k _ hkr c0 c1
    have hklt : k < p := by omega
    have hidx : 1 + k < (mulBlock p off exitTgt).length := by simp; omega
    have hget : M[off + (1 + k)]? = some (.inc .c1 (if k + 1 < p then off + 2 + k else off)) := by
      have h := blockAt_get hb hidx
      rw [h]
      simp only [mulBlock]
      rw [List.getElem_append_left (by simp; omega)]
      rw [List.getElem_append_right (by simp)]
      simp
    have hstep : p2cmStep M ⟨off + 1 + k, c0, c1⟩ =
        some ⟨if k + 1 < p then off + 2 + k else off, c0, c1 + 1⟩ := by
      unfold p2cmStep
      rw [show off + 1 + k = off + (1 + k) by omega, hget]
    cases r with
    | zero =>
      have hnot : ¬(k + 1 < p) := by omega
      simp only [hnot, ↓reduceIte] at hstep
      simp [p2cmStepN_one, hstep]
    | succ r' =>
      have hlt : k + 1 < p := by omega
      simp only [hlt, ↓reduceIte] at hstep
      rw [p2cmStepN, hstep, Option.bind_some]
      have hrec := ih (k + 1) (by omega) (by omega) c0 (c1 + 1)
      rw [show off + 2 + k = off + 1 + (k + 1) by omega, hrec]
      congr 2; omega

/-- Phase 1 of `mulBlock`: drains `a` from `c0` into `c1`, adding `p * a` to `c1`. -/
private theorem mulBlock_phase1 {M : P2CM} {p off exitTgt : Nat} (hp : 1 ≤ p)
    (hb : BlockAt M off (mulBlock p off exitTgt)) :
    ∀ a c1, ∃ t, 1 ≤ t ∧ p2cmStepN M t ⟨off, a, c1⟩ = some ⟨off + p + 1, 0, c1 + p * a⟩ := by
  intro a
  induction a with
  | zero =>
    intro c1
    have hget : M[off]? = some (.decJump .c0 (off + p + 1) (off + 1)) := by
      simpa [mulBlock] using blockAt_get hb (i := 0) (by simp)
    refine ⟨1, Nat.le_refl 1, ?_⟩
    simp [p2cmStepN_one, p2cmStep, hget]
  | succ a ih =>
    intro c1
    have hget : M[off]? = some (.decJump .c0 (off + p + 1) (off + 1)) := by
      simpa [mulBlock] using blockAt_get hb (i := 0) (by simp)
    have hstep0 : p2cmStep M ⟨off, a + 1, c1⟩ = some ⟨off + 1, a, c1⟩ := by
      simp [p2cmStep, hget]
    have hloop := mulBlock_inc_steps hb p 0 hp (by omega) a c1
    simp only [Nat.add_zero] at hloop
    obtain ⟨t', ht', hrec⟩ := ih (c1 + p)
    refine ⟨1 + p + t', by omega, ?_⟩
    have h1 : p2cmStepN M (1 + p) ⟨off, a + 1, c1⟩ = some ⟨off, a, c1 + p⟩ := by
      rw [p2cmStepN_add, p2cmStepN_one, hstep0, Option.bind_some]
      exact hloop
    have h2 := p2cmStepN_trans h1 hrec
    rw [show c1 + p + p * a = c1 + p * (a + 1) by rw [Nat.mul_succ]; omega] at h2
    exact h2

/-- Helper moving counter `c1` back into `c0` at `(off + p + 1, off + p + 2)`. -/
private theorem move_c1_to_c0 {M : P2CM} {addr exitTgt : Nat}
    (h0 : M[addr]? = some (.decJump .c1 exitTgt (addr + 1)))
    (h1 : M[addr + 1]? = some (.inc .c0 addr)) :
    ∀ b c0, ∃ t, 1 ≤ t ∧ p2cmStepN M t ⟨addr, c0, b⟩ = some ⟨exitTgt, c0 + b, 0⟩ := by
  intro b
  induction b with
  | zero =>
    intro c0
    refine ⟨1, Nat.le_refl 1, ?_⟩
    simp [p2cmStepN_one, p2cmStep, h0]
  | succ b ih =>
    intro c0
    have hs1 : p2cmStep M ⟨addr, c0, b + 1⟩ = some ⟨addr + 1, c0, b⟩ := by
      simp [p2cmStep, h0]
    have hs2 : p2cmStep M ⟨addr + 1, c0, b⟩ = some ⟨addr, c0 + 1, b⟩ := by
      simp [p2cmStep, h1]
    obtain ⟨t', ht', hrec⟩ := ih (c0 + 1)
    refine ⟨2 + t', by omega, ?_⟩
    have htwo : p2cmStepN M 2 ⟨addr, c0, b + 1⟩ = some ⟨addr, c0 + 1, b⟩ := by
      simp [p2cmStepN, hs1, hs2]
    have hres := p2cmStepN_trans htwo hrec
    rw [show c0 + 1 + b = c0 + (b + 1) by omega] at hres
    exact hres

/-- End-to-end execution of `mulBlock p off exitTgt`: from `⟨off, a, 0⟩` reaches
`⟨exitTgt, p * a, 0⟩` in strictly positive steps. -/
theorem mulBlock_runs {M : P2CM} {p off exitTgt : Nat} (hp : 1 ≤ p)
    (hb : BlockAt M off (mulBlock p off exitTgt)) (a : Nat) :
    ∃ t, 1 ≤ t ∧ p2cmStepN M t ⟨off, a, 0⟩ = some ⟨exitTgt, p * a, 0⟩ := by
  obtain ⟨t₁, ht₁, h1⟩ := mulBlock_phase1 hp hb a 0
  simp only [Nat.zero_add] at h1
  have hm0 : M[off + p + 1]? = some (.decJump .c1 exitTgt (off + p + 2)) := by
    have h := blockAt_get hb (i := p + 1) (by simp)
    rw [show off + (p + 1) = off + p + 1 by omega] at h
    rw [h]
    simp only [mulBlock]
    rw [List.getElem_append_right (by simp)]
    simp
  have hm1 : M[off + p + 1 + 1]? = some (.inc .c0 (off + p + 1)) := by
    have h := blockAt_get hb (i := p + 2) (by simp)
    rw [show off + (p + 2) = off + p + 1 + 1 by omega] at h
    rw [h]
    simp only [mulBlock]
    rw [List.getElem_append_right (by simp)]
    simp
  obtain ⟨t₂, ht₂, h2⟩ := move_c1_to_c0 hm0 hm1 (p * a) 0
  simp only [Nat.zero_add] at h2
  exact ⟨t₁ + t₂, by omega, p2cmStepN_trans h1 h2⟩

/-- Helper reading instructions from `divTestBlock` at each segment. -/
private theorem divTestBlock_get_dec {M : P2CM} {p off zeroTgt posTgt : Nat} (hp : 2 ≤ p)
    (hb : BlockAt M off (divTestBlock p off zeroTgt posTgt)) {r : Nat} (hr : r < p) :
    M[off + r]? = some (if r = 0 then .decJump .c0 (off + p + 1) (off + 1)
                        else .decJump .c0 (off + p + 3 + (p - 1 - r)) (off + r + 1)) := by
  have h := blockAt_get hb (i := r) (by rw [divTestBlock_length hp]; omega)
  rw [h]
  cases r with
  | zero => simp [divTestBlock]
  | succ r' =>
    have hr' : r' < p - 1 := by omega
    simp only [divTestBlock, Nat.succ_ne_zero, ↓reduceIte]
    rw [List.getElem_append_left (by simp; omega)]
    rw [List.getElem_append_left (by simp; omega)]
    rw [List.getElem_append_left (by simp; omega)]
    rw [List.getElem_append_left (by simp; omega)]
    rw [List.getElem_append_right (by simp)]
    simp only [List.length_singleton, Nat.add_sub_cancel, List.getElem_map, List.getElem_range]
    congr 2 <;> omega

/-- Helper reading the `inc .c1` instruction at `off + p` in `divTestBlock`. -/
private theorem divTestBlock_get_incC1 {M : P2CM} {p off zeroTgt posTgt : Nat} (hp : 2 ≤ p)
    (hb : BlockAt M off (divTestBlock p off zeroTgt posTgt)) :
    M[off + p]? = some (.inc .c1 off) := by
  have h := blockAt_get hb (i := p) (by rw [divTestBlock_length hp]; omega)
  rw [h]
  simp only [divTestBlock]
  rw [List.getElem_append_left (by simp; omega)]
  rw [List.getElem_append_left (by simp; omega)]
  rw [List.getElem_append_left (by simp; omega)]
  rw [List.getElem_append_right (by simp; omega)]
  simp only [List.length_append, List.length_singleton, List.length_map, List.length_range]
  have hsub : p - (1 + (p - 1)) = 0 := by omega
  simp [hsub]

/-- Helper reading the divisible-exit move instructions at `off + p + 1` and `off + p + 2`. -/
private theorem divTestBlock_get_posMove {M : P2CM} {p off zeroTgt posTgt : Nat} (hp : 2 ≤ p)
    (hb : BlockAt M off (divTestBlock p off zeroTgt posTgt)) :
    M[off + p + 1]? = some (.decJump .c1 posTgt (off + p + 2)) ∧
    M[off + p + 1 + 1]? = some (.inc .c0 (off + p + 1)) := by
  constructor
  · have h := blockAt_get hb (i := p + 1) (by rw [divTestBlock_length hp]; omega)
    rw [show off + (p + 1) = off + p + 1 by omega] at h
    rw [h]
    simp only [divTestBlock]
    rw [List.getElem_append_left (by simp; omega)]
    rw [List.getElem_append_left (by simp; omega)]
    rw [List.getElem_append_left (by simp; omega)]
    have hge1 : ([P2CMInstr.decJump .c0 (off + p + 1) (off + 1)] ++
        (List.range (p - 1)).map (fun i =>
          P2CMInstr.decJump .c0 (off + p + 3 + (p - 2 - i)) (off + 2 + i))).length ≤ p + 1 := by
      simp
    rw [List.getElem_append_right hge1]
    simp only [List.length_append, List.length_singleton, List.length_map, List.length_range]
    have hsub : p + 1 - (1 + (p - 1)) = 1 := by omega
    simp [hsub]
  · have h := blockAt_get hb (i := p + 2) (by rw [divTestBlock_length hp]; omega)
    rw [show off + (p + 2) = off + p + 1 + 1 by omega] at h
    rw [h]
    simp only [divTestBlock]
    rw [List.getElem_append_left (by simp; omega)]
    rw [List.getElem_append_left (by simp; omega)]
    rw [List.getElem_append_left (by simp; omega)]
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_append, List.length_singleton, List.length_map, List.length_range]
    have hsub : p + 2 - (1 + (p - 1)) = 2 := by omega
    simp [hsub]

/-- Helper reading the remainder-restore chain at `off + p + 3 + i` (`i < p - 1`). -/
private theorem divTestBlock_get_remInc {M : P2CM} {p off zeroTgt posTgt : Nat} (hp : 2 ≤ p)
    (hb : BlockAt M off (divTestBlock p off zeroTgt posTgt)) {i : Nat} (hi : i < p - 1) :
    M[off + p + 3 + i]? = some (.inc .c0 (off + p + 4 + i)) := by
  have h := blockAt_get hb (i := p + 3 + i) (by rw [divTestBlock_length hp]; omega)
  rw [show off + (p + 3 + i) = off + p + 3 + i by omega] at h
  rw [h]
  simp only [divTestBlock]
  rw [List.getElem_append_left (by simp; omega)]
  rw [List.getElem_append_left (by simp; omega)]
  rw [List.getElem_append_right (by simp; omega)]
  simp only [List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_nil]
  have hsub : p + 3 + i - (1 + (p - 1) + (0 + 1 + 1 + 1)) = i := by omega
  simp [hsub]

/-- Helper reading the multiply-add loop head at `off + 2 * p + 2`. -/
private theorem divTestBlock_get_mulAddHead {M : P2CM} {p off zeroTgt posTgt : Nat} (hp : 2 ≤ p)
    (hb : BlockAt M off (divTestBlock p off zeroTgt posTgt)) :
    M[off + 2 * p + 2]? = some (.decJump .c1 zeroTgt (off + 2 * p + 3)) := by
  have h := blockAt_get hb (i := 2 * p + 2) (by rw [divTestBlock_length hp]; omega)
  rw [show off + (2 * p + 2) = off + 2 * p + 2 by omega] at h
  rw [h]
  simp only [divTestBlock]
  rw [List.getElem_append_left (by simp; omega)]
  rw [List.getElem_append_right (by simp; omega)]
  simp only [List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_nil]
  have hsub : 2 * p + 2 - (1 + (p - 1) + (0 + 1 + 1 + 1) + (p - 1)) = 0 := by omega
  simp [hsub]

/-- Helper reading the multiply-add increment body at `off + 2 * p + 3 + i` (`i < p`). -/
private theorem divTestBlock_get_mulAddBody {M : P2CM} {p off zeroTgt posTgt : Nat} (hp : 2 ≤ p)
    (hb : BlockAt M off (divTestBlock p off zeroTgt posTgt)) {i : Nat} (hi : i < p) :
    M[off + 2 * p + 3 + i]? =
      some (.inc .c0 (if i + 1 < p then off + 2 * p + 4 + i else off + 2 * p + 2)) := by
  have h := blockAt_get hb (i := 2 * p + 3 + i) (by rw [divTestBlock_length hp]; omega)
  rw [show off + (2 * p + 3 + i) = off + 2 * p + 3 + i by omega] at h
  rw [h]
  simp only [divTestBlock]
  rw [List.getElem_append_right (by simp; omega)]
  simp only [List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_nil]
  have hsub : 2 * p + 3 + i - (1 + (p - 1) + (0 + 1 + 1 + 1) + (p - 1) + 1) = i := by omega
  simp [hsub]

/-- Descending `k` steps through the `p`-decrement chain in `divTestBlock`. -/
private theorem divTestBlock_dec_steps {M : P2CM} {p off zeroTgt posTgt : Nat} (hp : 2 ≤ p)
    (hb : BlockAt M off (divTestBlock p off zeroTgt posTgt)) :
    ∀ k start c0 c1, start + k ≤ p →
      p2cmStepN M k ⟨off + start, c0 + k, c1⟩ = some ⟨off + start + k, c0, c1⟩ := by
  intro k
  induction k with
  | zero => intro start c0 c1 _; rfl
  | succ k ih =>
    intro start c0 c1 hle
    have hget := divTestBlock_get_dec hp hb (r := start) (by omega)
    have hstep : p2cmStep M ⟨off + start, c0 + (k + 1), c1⟩ =
        some ⟨off + start + 1, c0 + k, c1⟩ := by
      unfold p2cmStep
      rw [hget]
      by_cases h0 : start = 0
      · subst h0; simp
      · simp [h0]
    rw [p2cmStepN, hstep, Option.bind_some]
    have hrec := ih (start + 1) c0 c1 (by omega)
    rw [show off + start + 1 = off + (start + 1) by omega, hrec]
    congr 2; omega

/-- Running `q` full cycles of `p` decrements + `c1` increment in `divTestBlock`. -/
private theorem divTestBlock_div_cycles {M : P2CM} {p off zeroTgt posTgt : Nat} (hp : 2 ≤ p)
    (hb : BlockAt M off (divTestBlock p off zeroTgt posTgt)) :
    ∀ q r c1, p2cmStepN M (q * (p + 1)) ⟨off, p * q + r, c1⟩ = some ⟨off, r, c1 + q⟩ := by
  intro q
  induction q with
  | zero => intro r c1; simp
  | succ q ih =>
    intro r c1
    have hdec := divTestBlock_dec_steps hp hb p 0 (p * q + r) c1 (by omega)
    simp only [Nat.add_zero] at hdec
    have hincC1 : p2cmStep M ⟨off + p, p * q + r, c1⟩ = some ⟨off, p * q + r, c1 + 1⟩ := by
      simp [p2cmStep, divTestBlock_get_incC1 hp hb]
    have hone : p2cmStepN M (p + 1) ⟨off, p * (q + 1) + r, c1⟩ = some ⟨off, p * q + r, c1 + 1⟩ := by
      rw [p2cmStepN_add, show p * (q + 1) + r = (p * q + r) + p by rw [Nat.mul_succ]; omega]
      rw [hdec, Option.bind_some, p2cmStepN_one, hincC1]
    have hrec := ih r (c1 + 1)
    rw [show (q + 1) * (p + 1) = (p + 1) + q * (p + 1) by rw [Nat.succ_mul]; omega]
    have hres := p2cmStepN_trans hone hrec
    rw [show c1 + 1 + q = c1 + (q + 1) by omega] at hres
    exact hres

/-- Running the remainder-restore chain of `r` increments in `divTestBlock`. -/
private theorem divTestBlock_rem_restore {M : P2CM} {p off zeroTgt posTgt : Nat} (hp : 2 ≤ p)
    (hb : BlockAt M off (divTestBlock p off zeroTgt posTgt)) :
    ∀ r c0 c1, r < p →
      p2cmStepN M r ⟨off + p + 3 + (p - 1 - r), c0, c1⟩ = some ⟨off + 2 * p + 2, c0 + r, c1⟩ := by
  intro r
  induction r with
  | zero =>
    intro c0 c1 _
    simp only [p2cmStepN_zero, Nat.add_zero, Nat.sub_zero]
    congr 2; omega
  | succ r ih =>
    intro c0 c1 hlt
    have hi : p - 1 - (r + 1) < p - 1 := by omega
    have hget := divTestBlock_get_remInc hp hb hi
    have hstep : p2cmStep M ⟨off + p + 3 + (p - 1 - (r + 1)), c0, c1⟩ =
        some ⟨off + p + 3 + (p - 1 - r), c0 + 1, c1⟩ := by
      unfold p2cmStep
      rw [hget]
      simp only [Option.some.injEq, P2CMConfig.mk.injEq, and_true]
      omega
    rw [p2cmStepN, hstep, Option.bind_some]
    have hrec := ih (c0 + 1) c1 (by omega)
    rw [hrec]
    congr 2; omega

/-- Running the inner `p`-increment body of the multiply-add loop in `divTestBlock`. -/
private theorem divTestBlock_mulAdd_inner {M : P2CM} {p off zeroTgt posTgt : Nat} (hp : 2 ≤ p)
    (hb : BlockAt M off (divTestBlock p off zeroTgt posTgt)) :
    ∀ r k, 1 ≤ r → k + r = p → ∀ c0 c1,
      p2cmStepN M r ⟨off + 2 * p + 3 + k, c0, c1⟩ = some ⟨off + 2 * p + 2, c0 + r, c1⟩ := by
  intro r
  induction r with
  | zero => intro _ h1; omega
  | succ r ih =>
    intro k _ hkr c0 c1
    have hget := divTestBlock_get_mulAddBody hp hb (i := k) (by omega)
    have hstep : p2cmStep M ⟨off + 2 * p + 3 + k, c0, c1⟩ =
        some ⟨if k + 1 < p then off + 2 * p + 4 + k else off + 2 * p + 2, c0 + 1, c1⟩ := by
      unfold p2cmStep; rw [hget]
    cases r with
    | zero =>
      have hnot : ¬(k + 1 < p) := by omega
      simp only [hnot, ↓reduceIte] at hstep
      simp [p2cmStepN_one, hstep]
    | succ r' =>
      have hlt : k + 1 < p := by omega
      simp only [hlt, ↓reduceIte] at hstep
      rw [p2cmStepN, hstep, Option.bind_some]
      have hrec := ih (k + 1) (by omega) (by omega) (c0 + 1) c1
      rw [show off + 2 * p + 4 + k = off + 2 * p + 3 + (k + 1) by omega, hrec]
      congr 2; omega

/-- Running the full multiply-add restoration loop in `divTestBlock`:
from `⟨off + 2 * p + 2, c0, q⟩` reaches `⟨zeroTgt, c0 + p * q, 0⟩`. -/
private theorem divTestBlock_mulAdd {M : P2CM} {p off zeroTgt posTgt : Nat} (hp : 2 ≤ p)
    (hb : BlockAt M off (divTestBlock p off zeroTgt posTgt)) :
    ∀ q c0, ∃ t, 1 ≤ t ∧ p2cmStepN M t ⟨off + 2 * p + 2, c0, q⟩ = some ⟨zeroTgt, c0 + p * q, 0⟩ := by
  intro q
  induction q with
  | zero =>
    intro c0
    refine ⟨1, Nat.le_refl 1, ?_⟩
    simp [p2cmStepN_one, p2cmStep, divTestBlock_get_mulAddHead hp hb]
  | succ q ih =>
    intro c0
    have hhead : p2cmStep M ⟨off + 2 * p + 2, c0, q + 1⟩ = some ⟨off + 2 * p + 3, c0, q⟩ := by
      simp [p2cmStep, divTestBlock_get_mulAddHead hp hb]
    have hinner := divTestBlock_mulAdd_inner hp hb p 0 (by omega) (by omega) c0 q
    simp only [Nat.add_zero] at hinner
    have hone : p2cmStepN M (1 + p) ⟨off + 2 * p + 2, c0, q + 1⟩ = some ⟨off + 2 * p + 2, c0 + p, q⟩ := by
      rw [p2cmStepN_add, p2cmStepN_one, hhead, Option.bind_some]; exact hinner
    obtain ⟨t', ht', hrec⟩ := ih (c0 + p)
    refine ⟨1 + p + t', by omega, ?_⟩
    have hres := p2cmStepN_trans hone hrec
    rw [show c0 + p + p * q = c0 + p * (q + 1) by rw [Nat.mul_succ]; omega] at hres
    exact hres

/-- Divisible branch of `divTestBlock`: from `⟨off, p * q, 0⟩` reaches `⟨posTgt, q, 0⟩`. -/
theorem divTestBlock_runs_div {M : P2CM} {p off zeroTgt posTgt : Nat} (hp : 2 ≤ p)
    (hb : BlockAt M off (divTestBlock p off zeroTgt posTgt)) (q : Nat) :
    ∃ t, 1 ≤ t ∧ p2cmStepN M t ⟨off, p * q, 0⟩ = some ⟨posTgt, q, 0⟩ := by
  have hcyc := divTestBlock_div_cycles hp hb q 0 0
  simp only [Nat.add_zero, Nat.zero_add] at hcyc
  have h0 : p2cmStep M ⟨off, 0, q⟩ = some ⟨off + p + 1, 0, q⟩ := by
    have hget := divTestBlock_get_dec hp hb (r := 0) (by omega)
    simp only [Nat.add_zero, ↓reduceIte] at hget
    simp [p2cmStep, hget]
  obtain ⟨hm0, hm1⟩ := divTestBlock_get_posMove hp hb
  obtain ⟨t₂, ht₂, hmov⟩ := move_c1_to_c0 hm0 hm1 q 0
  simp only [Nat.zero_add] at hmov
  refine ⟨q * (p + 1) + 1 + t₂, by omega, ?_⟩
  have h1 : p2cmStepN M (q * (p + 1) + 1) ⟨off, p * q, 0⟩ = some ⟨off + p + 1, 0, q⟩ :=
    p2cmStepN_trans hcyc (by simpa [p2cmStepN_one] using h0)
  exact p2cmStepN_trans h1 hmov

/-- Non-divisible branch of `divTestBlock`: from `⟨off, a, 0⟩` with `¬ (p ∣ a)` restores
`⟨zeroTgt, a, 0⟩`. -/
theorem divTestBlock_runs_not_div {M : P2CM} {p off zeroTgt posTgt : Nat} (hp : 2 ≤ p)
    (hb : BlockAt M off (divTestBlock p off zeroTgt posTgt)) {a : Nat} (hnd : ¬ (p ∣ a)) :
    ∃ t, 1 ≤ t ∧ p2cmStepN M t ⟨off, a, 0⟩ = some ⟨zeroTgt, a, 0⟩ := by
  set q := a / p
  set r := a % p
  have ha : p * q + r = a := Nat.div_add_mod a p
  have hrlt : r < p := Nat.mod_lt a (by omega)
  have hrpos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    exact hnd (Nat.dvd_of_mod_eq_zero hr0)
  have hcyc := divTestBlock_div_cycles hp hb q r 0
  simp only [Nat.zero_add, ha] at hcyc
  have hdec := divTestBlock_dec_steps hp hb r 0 0 q (by omega)
  simp only [Nat.add_zero, Nat.zero_add] at hdec
  have hbr : p2cmStep M ⟨off + r, 0, q⟩ = some ⟨off + p + 3 + (p - 1 - r), 0, q⟩ := by
    have hget := divTestBlock_get_dec hp hb hrlt
    have hrne : r ≠ 0 := by omega
    simp only [hrne, ↓reduceIte] at hget
    simp [p2cmStep, hget]
  have hrem := divTestBlock_rem_restore hp hb r 0 q hrlt
  simp only [Nat.zero_add] at hrem
  obtain ⟨tm, htm, hmul⟩ := divTestBlock_mulAdd hp hb q r
  rw [show r + p * q = a by omega] at hmul
  have h1 := p2cmStepN_trans hcyc hdec
  have hbr1 : p2cmStepN M 1 ⟨off + r, 0, q⟩ = some ⟨off + p + 3 + (p - 1 - r), 0, q⟩ := by
    rw [p2cmStepN_one]; exact hbr
  have h2 := p2cmStepN_trans h1 hbr1
  have h3 := p2cmStepN_trans h2 hrem
  exact ⟨_, by omega, p2cmStepN_trans h3 hmul⟩

/-- Length of the compiled `P2CM` block for a single `RawRegInstr` over `r` registers. -/
noncomputable def regInstrBlockLen (r : Nat) (ins : RawRegInstr) : Nat :=
  let op := ins.1
  if op = 0 then 1
  else
    let j := (op - 1) / 2
    if j < r then
      let p := nthPrime j
      if op % 2 = 1 then p + 3 else 3 * p + 3
    else 1

/-- Starting address in the compiled `P2CM` of each instruction of `prog` (plus the end offset). -/
noncomputable def regOffsets (r : Nat) : RawRegProg → Nat → List Nat
  | [], off => [off]
  | ins :: rest, off => off :: regOffsets r rest (off + regInstrBlockLen r ins)

/-- Length of `regOffsets r prog off` is `prog.length + 1`. -/
@[simp] theorem regOffsets_length (r : Nat) (prog : RawRegProg) (off : Nat) :
    (regOffsets r prog off).length = prog.length + 1 := by
  induction prog generalizing off with
  | nil => rfl
  | cons _ _ ih => simp [regOffsets, ih]

/-- `regOffsets` recurrence linking consecutive entries. -/
theorem regOffsets_succ (r : Nat) (prog : RawRegProg) (off pc : Nat) (hpc : pc < prog.length) :
    (regOffsets r prog off).getD (pc + 1) 0 =
      (regOffsets r prog off).getD pc 0 + regInstrBlockLen r prog[pc] := by
  induction prog generalizing off pc with
  | nil => cases hpc
  | cons ins rest ih =>
    cases pc with
    | zero =>
      cases rest with
      | nil => simp [regOffsets]
      | cons _ _ => simp [regOffsets]
    | succ pc' =>
      exact ih (off + regInstrBlockLen r ins) pc' (Nat.lt_of_succ_lt_succ hpc)

/-- Compiles a single `RawRegInstr` at base offset `off` using jump offset table `offs` and
terminal halt address `endOff`. -/
noncomputable def compileRegInstr (r : Nat) (offs : List Nat) (endOff off : Nat)
    (ins : RawRegInstr) : List P2CMInstr :=
  let op := ins.1
  let nextA := ins.2.1
  let nextB := ins.2.2
  let tgtA := offs.getD nextA endOff
  let tgtB := offs.getD nextB endOff
  if op = 0 then [.halt]
  else
    let j := (op - 1) / 2
    if j < r then
      let p := nthPrime j
      if op % 2 = 1 then mulBlock p off tgtA
      else divTestBlock p off tgtA tgtB
    else [.halt]

/-- Exact length of `compileRegInstr` matches `regInstrBlockLen`. -/
theorem compileRegInstr_length (r : Nat) (offs : List Nat) (endOff off : Nat) (ins : RawRegInstr) :
    (compileRegInstr r offs endOff off ins).length = regInstrBlockLen r ins := by
  dsimp only [compileRegInstr, regInstrBlockLen]
  split
  · rfl
  · split
    · split
      · exact mulBlock_length _ _ _
      · exact divTestBlock_length (nthPrime_ge_two _) _ _ _
    · rfl

/-- Flattens all compiled blocks of `prog` starting at `off`. -/
noncomputable def compileRegBody (r : Nat) (offs : List Nat) (endOff : Nat) :
    RawRegProg → Nat → List P2CMInstr
  | [], _ => []
  | ins :: rest, off =>
    compileRegInstr r offs endOff off ins ++
      compileRegBody r offs endOff rest (off + regInstrBlockLen r ins)

/-- Length of `compileRegBody` equals the difference between the end offset and start offset. -/
theorem compileRegBody_length (r : Nat) (offs : List Nat) (endOff : Nat) (prog : RawRegProg)
    (off : Nat) :
    off + (compileRegBody r offs endOff prog off).length =
      (regOffsets r prog off).getD prog.length 0 := by
  induction prog generalizing off with
  | nil => simp [compileRegBody, regOffsets]
  | cons ins rest ih =>
    simp only [compileRegBody, List.length_append, compileRegInstr_length, List.length_cons,
      regOffsets]
    have hrec := ih (off + regInstrBlockLen r ins)
    have hget : (off :: regOffsets r rest (off + regInstrBlockLen r ins)).getD (rest.length + 1) 0 =
        (regOffsets r rest (off + regInstrBlockLen r ins)).getD rest.length 0 := rfl
    rw [hget, ← hrec, Nat.add_assoc]

/-- Each compiled instruction block sits verbatim at its offset inside `compileRegBody`. -/
theorem compileRegBody_blockAt (r : Nat) (offs : List Nat) (endOff : Nat)
    (prog : RawRegProg) (base : Nat) (pc : Nat) (hpc : pc < prog.length)
    (pre suf : List P2CMInstr) (hpre : pre.length = base) :
    BlockAt (pre ++ compileRegBody r offs endOff prog base ++ suf)
      ((regOffsets r prog base).getD pc 0)
      (compileRegInstr r offs endOff ((regOffsets r prog base).getD pc 0) prog[pc]) := by
  induction prog generalizing base pc pre with
  | nil => cases hpc
  | cons ins rest ih =>
    cases pc with
    | zero =>
      intro i hi
      simp only [compileRegBody, regOffsets, List.getD_cons_zero, List.getElem_cons_zero] at hi ⊢
      rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega)]
      rw [show base + i - pre.length = i by omega]
      rw [List.getElem?_append_left hi]
    | succ pc' =>
      intro i hi
      have hpc' : pc' < rest.length := Nat.lt_of_succ_lt_succ hpc
      have hrec := ih (base + regInstrBlockLen r ins) pc' hpc'
        (pre ++ compileRegInstr r offs endOff base ins)
        (by simp [hpre, compileRegInstr_length])
      have hlist :
          pre ++ compileRegBody r offs endOff (ins :: rest) base ++ suf =
          (pre ++ compileRegInstr r offs endOff base ins) ++
            compileRegBody r offs endOff rest (base + regInstrBlockLen r ins) ++ suf := by
        simp [compileRegBody, List.append_assoc]
      rw [hlist]
      exact hrec i hi

/-- Compiles an `r`-register `RawRegProg` into a two-counter Minsky machine `P2CM` starting at
`⟨0, 0, 0⟩` (instruction `0` initializes `c0 := 1 = godelRegs r (List.replicate r 0)`). -/
noncomputable def compileRegToP2CM (r : Nat) (prog : RawRegProg) : P2CM :=
  let offs := regOffsets r prog 1
  let endOff := offs.getD prog.length 0
  [.inc .c0 1] ++ compileRegBody r offs endOff prog 1 ++ [.halt]

/-- Address of program counter `pc` inside `compileRegToP2CM r prog`. -/
noncomputable def regPcAddr (r : Nat) (prog : RawRegProg) (pc : Nat) : Nat :=
  let offs := regOffsets r prog 1
  let endOff := offs.getD prog.length 0
  offs.getD pc endOff

/-- At any out-of-range `pc ≥ prog.length`, `regPcAddr` lands on the terminal `.halt`. -/
theorem compileRegToP2CM_halt_out_of_bounds (r : Nat) (prog : RawRegProg) {pc : Nat} (a : Nat)
    (hge : prog.length ≤ pc) :
    p2cmStep (compileRegToP2CM r prog) ⟨regPcAddr r prog pc, a, 0⟩ = none := by
  have haddr : regPcAddr r prog pc = (regOffsets r prog 1).getD prog.length 0 := by
    unfold regPcAddr
    by_cases heq : pc = prog.length
    · subst heq
      simp only [List.getD_eq_getElem?_getD]
      have hlt : prog.length < (regOffsets r prog 1).length := by simp
      rw [List.getElem?_eq_getElem hlt]
      rfl
    · have hgt : (regOffsets r prog 1).length ≤ pc := by simp; omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hgt, Option.getD_none]
  rw [haddr]
  have hlen := compileRegBody_length r (regOffsets r prog 1) ((regOffsets r prog 1).getD prog.length 0) prog 1
  unfold compileRegToP2CM p2cmStep
  have hprelen : ([P2CMInstr.inc .c0 1] ++ compileRegBody r (regOffsets r prog 1)
      ((regOffsets r prog 1).getD prog.length 0) prog 1).length =
      (regOffsets r prog 1).getD prog.length 0 := by
    simp only [List.length_append, List.length_singleton]; omega
  dsimp only
  rw [List.getElem?_append_right (Nat.le_of_eq hprelen), hprelen, Nat.sub_self]
  rfl

/-- Single-step lockstep simulation from `regStepCfg r prog` to `compileRegToP2CM r prog`. -/
theorem compileRegToP2CM_step_sim (r : Nat) (prog : RawRegProg)
    (pc : Nat) (regs : List Nat) (hlen : regs.length = r) :
    match regStepCfg r prog (pc, regs) with
    | none => p2cmStep (compileRegToP2CM r prog) ⟨regPcAddr r prog pc, godelRegs r regs, 0⟩ = none
    | some (pc', regs') =>
      ∃ t, 1 ≤ t ∧
        p2cmStepN (compileRegToP2CM r prog) t ⟨regPcAddr r prog pc, godelRegs r regs, 0⟩ =
          some ⟨regPcAddr r prog pc', godelRegs r regs', 0⟩ := by
  unfold regStepCfg regStep
  by_cases hpc : pc < prog.length
  · rw [List.getElem?_eq_getElem hpc]
    rcases hins : prog[pc] with ⟨op, nextA, nextB⟩
    have hoff_eq : regPcAddr r prog pc = (regOffsets r prog 1).getD pc 0 := by
      unfold regPcAddr
      have hlt : pc < (regOffsets r prog 1).length := by simp; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    have hblk := compileRegBody_blockAt r (regOffsets r prog 1)
      ((regOffsets r prog 1).getD prog.length 0) prog 1 pc hpc [.inc .c0 1] [.halt] rfl
    change BlockAt (compileRegToP2CM r prog) ((regOffsets r prog 1).getD pc 0)
      (compileRegInstr r (regOffsets r prog 1) ((regOffsets r prog 1).getD prog.length 0)
        ((regOffsets r prog 1).getD pc 0) prog[pc]) at hblk
    rw [hins] at hblk
    rw [hoff_eq]
    by_cases hop0 : op = 0
    · simp only [hop0, ↓reduceIte]
      have hget : (compileRegToP2CM r prog)[(regOffsets r prog 1).getD pc 0]? = some .halt := by
        have h := blockAt_get hblk (i := 0) (by simp [compileRegInstr, hop0])
        simpa [compileRegInstr, hop0] using h
      unfold p2cmStep
      rw [hget]
    · simp only [hop0, ↓reduceIte]
      set j := (op - 1) / 2
      by_cases hj : j < r
      · simp only [hj, ↓reduceIte]
        by_cases hodd : op % 2 = 1
        · simp only [hodd, ↓reduceIte]
          have hblk' : BlockAt (compileRegToP2CM r prog) ((regOffsets r prog 1).getD pc 0)
              (mulBlock (nthPrime j) ((regOffsets r prog 1).getD pc 0) (regPcAddr r prog nextA)) := by
            simpa [compileRegInstr, hop0, j, hj, hodd, regPcAddr] using hblk
          obtain ⟨t, ht, hrun⟩ := mulBlock_runs (by have := nthPrime_ge_two j; omega) hblk' (godelRegs r regs)
          rw [← godelRegs_inc hj hlen] at hrun
          exact ⟨t, ht, hrun⟩
        · simp only [hodd, ↓reduceIte]
          have hblk' : BlockAt (compileRegToP2CM r prog) ((regOffsets r prog 1).getD pc 0)
              (divTestBlock (nthPrime j) ((regOffsets r prog 1).getD pc 0)
                (regPcAddr r prog nextA) (regPcAddr r prog nextB)) := by
            simpa [compileRegInstr, hop0, j, hj, hodd, regPcAddr] using hblk
          by_cases hrz : regs.getD j 0 = 0
          · simp only [hrz, ↓reduceIte]
            exact divTestBlock_runs_not_div (nthPrime_ge_two j) hblk'
              (godelRegs_not_dvd_of_zero hj hrz)
          · simp only [hrz, ↓reduceIte]
            have hpos : 0 < regs.getD j 0 := Nat.pos_of_ne_zero hrz
            obtain ⟨t, ht, hrun⟩ := divTestBlock_runs_div (nthPrime_ge_two j) hblk'
              (godelRegs r (regs.set j (regs.getD j 0 - 1)))
            rw [← godelRegs_dec_of_pos hj hlen hpos] at hrun
            exact ⟨t, ht, hrun⟩
      · simp only [hj, ↓reduceIte]
        have hget : (compileRegToP2CM r prog)[(regOffsets r prog 1).getD pc 0]? = some .halt := by
          have h := blockAt_get hblk (i := 0) (by simp [compileRegInstr, hop0, j, hj])
          simpa [compileRegInstr, hop0, j, hj] using h
        unfold p2cmStep
        rw [hget]
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hpc)]
    exact compileRegToP2CM_halt_out_of_bounds r prog (godelRegs r regs) (Nat.le_of_not_lt hpc)

/-- Bidirectional halting equivalence between `RawRegProg` and `compileRegToP2CM` from any
length-`r` register configuration. -/
theorem compileRegToP2CM_halts_from_iff (r : Nat) (prog : RawRegProg)
    (pc : Nat) (regs : List Nat) (hlen : regs.length = r) :
    (∃ t, HaltsIn (regStepCfg r prog) (pc, regs) t) ↔
      P2CMHalts (compileRegToP2CM r prog) ⟨regPcAddr r prog pc, godelRegs r regs, 0⟩ := by
  constructor
  · rintro ⟨t, final, hex, hnone⟩
    generalize hc₀ : (pc, regs) = c₀ at hex
    induction hex generalizing pc regs with
    | refl c =>
      subst hc₀
      have hsim := compileRegToP2CM_step_sim r prog pc regs hlen
      rw [hnone] at hsim
      exact p2cmHalts_of_none hsim
    | @next c c' final t hs hex' ih =>
      subst hc₀
      have hlen' : c'.2.length = r := by
        have := regStep_length (r := r) (prog := prog) (pc := pc) (regs := regs)
          (pc' := c'.1) (regs' := c'.2) hs
        omega
      have hsim := compileRegToP2CM_step_sim r prog pc regs hlen
      rw [hs] at hsim
      obtain ⟨dt, _, hdt⟩ := hsim
      exact (p2cmHalts_of_stepN hdt).mpr (ih c'.1 c'.2 hlen' hnone rfl)
  · rintro ⟨T, cfgEnd, hT, hnone⟩
    induction T using Nat.strongRecOn generalizing pc regs with
    | ind T ih =>
      have hsim := compileRegToP2CM_step_sim r prog pc regs hlen
      cases hs : regStepCfg r prog (pc, regs) with
      | none =>
        exact ⟨0, (pc, regs), .refl _, hs⟩
      | some c' =>
        rw [hs] at hsim
        obtain ⟨dt, hdt1, hdt⟩ := hsim
        have hle : dt ≤ T := by
          by_contra hgt
          have hlt : T < dt := Nat.lt_of_not_ge hgt
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
          rw [show dt = T + (d + 1) by omega, p2cmStepN_add, hT] at hdt
          simp only [Option.bind_some, p2cmStepN, hnone, Option.bind_none] at hdt
          cases hdt
        obtain ⟨rem, rfl⟩ := Nat.exists_eq_add_of_le hle
        rw [p2cmStepN_add, hdt, Option.bind_some] at hT
        have hlen' : c'.2.length = r := by
          have := regStep_length (r := r) (prog := prog) (pc := pc) (regs := regs)
            (pc' := c'.1) (regs' := c'.2) hs
          omega
        obtain ⟨t', final, hex', hnone'⟩ := ih rem (by omega) c'.1 c'.2 hlen' hT
        exact ⟨t' + 1, final, .next hs hex', hnone'⟩

/-- Bidirectional halting equivalence between `RawRegProg` at `(0, List.replicate r 0)` and
`compileRegToP2CM r prog` at `⟨0, 0, 0⟩`. -/
theorem compileRegToP2CM_halts_iff (r : Nat) (prog : RawRegProg) :
    (∃ F, ClockedSearch.haltingTest (regStepCfg r prog) (0, List.replicate r 0) F = true) ↔
      P2CMHalts (compileRegToP2CM r prog) ⟨0, 0, 0⟩ := by
  have hinit : p2cmStepN (compileRegToP2CM r prog) 1 ⟨0, 0, 0⟩ =
      some ⟨regPcAddr r prog 0, godelRegs r (List.replicate r 0), 0⟩ := by
    have hpc0 : regPcAddr r prog 0 = 1 := by
      cases prog <;> simp [regPcAddr, regOffsets]
    rw [hpc0, godelRegs_replicate_zero]
    simp [p2cmStepN_one, p2cmStep, compileRegToP2CM]
  rw [p2cmHalts_of_stepN hinit]
  rw [← compileRegToP2CM_halts_from_iff r prog 0 (List.replicate r 0) (List.length_replicate)]
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨t, _, ht⟩ := (ClockedSearch.haltingTest_iff _ _ F).mp hF
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, (ClockedSearch.haltingTest_iff _ _ t).mpr ⟨t, Nat.le_refl t, ht⟩⟩

/-- Compiles any Mathlib `Nat.Partrec.Code` program (at input `0`) to a concrete two-counter
Minsky machine `P2CM`. -/
noncomputable def compileCodeToP2CM (c : Code) : P2CM :=
  let rp := compilePartrecToReg c
  compileRegToP2CM rp.1 rp.2

/-- Exact bidirectional halting equivalence from Mathlib `Nat.Partrec.Code` to `P2CM`:
`(c.eval 0).Dom ↔ P2CMHalts (compileCodeToP2CM c) ⟨0, 0, 0⟩`. -/
theorem compileCodeToP2CM_halts_iff (c : Code) :
    (c.eval 0).Dom ↔ P2CMHalts (compileCodeToP2CM c) ⟨0, 0, 0⟩ :=
  (compilePartrecToReg_dom_iff c).trans (compileRegToP2CM_halts_iff _ _)

/-! ## Section 4: Pierce's (1994) Full `F_<:` Encoding of Two-Counter Machines -/

/-- Closed `F_<:` type encoding the counter value `0`:
`∀ Sa <: ⊤. (¬Sa) → ⊤ → ⊤`. -/
def zeroTy : FTy :=
  .all .top (.arr (neg (.tvar 0)) (.arr .top .top))

/-- `F_<:` type encoding the successor of counter type `C`:
`∀ Sa <: ⊤. ⊤ → (∀ X <: C. ¬Sa) → ⊤`. -/
def succTy (C : FTy) : FTy :=
  .all .top (.arr .top (.arr (.all (shift 1 0 C) (neg (.tvar 1))) .top))

/-- Closed `F_<:` numeral type encoding a natural number `n`. -/
def numTy : Nat → FTy
  | 0 => zeroTy
  | n + 1 => succTy (numTy n)

/-- `zeroTy` is closed. -/
theorem closed_zeroTy : Closed zeroTy := by
  simp [Closed, ClosedAt, zeroTy, neg]

/-- Shifting leaves `zeroTy` unchanged. -/
@[simp] theorem shift_zeroTy (d c : Nat) : shift d c zeroTy = zeroTy :=
  shift_of_closed closed_zeroTy

/-- Shifting commutes with `succTy`. -/
@[simp] theorem shift_succTy (d c : Nat) (C : FTy) :
    shift d c (succTy C) = succTy (shift d c C) := by
  unfold succTy
  simp only [shift, shift_neg, shiftIdx]
  have h1 : (1 : Nat) < c + 1 + 1 := by omega
  simp only [h1, ↓reduceIte]
  have hcomm := shift_comm (d₁ := 1) (c₁ := 0) (d₂ := d) (c₂ := c) (Nat.zero_le c) C
  rw [hcomm]

/-- Every numeral type `numTy n` is closed. -/
theorem closed_numTy (n : Nat) : Closed (numTy n) := by
  induction n with
  | zero => exact closed_zeroTy
  | succ n ih =>
    simp only [numTy, succTy, Closed, ClosedAt, neg]
    refine ⟨trivial, trivial, ⟨?_, by omega, by omega⟩, trivial⟩
    rw [shift_of_closed ih]
    exact closedAt_mono ih (Nat.zero_le 1)

/-- Shifting leaves `numTy n` unchanged. -/
@[simp] theorem shift_numTy (d c n : Nat) : shift d c (numTy n) = numTy n :=
  shift_of_closed (closed_numTy n)

/-- Negated-slot tuple type `Tuple[A₀, ..., A_{m-1}] := (¬A₀) → ... → (¬A_{m-1}) → ⊤`. -/
def tupleTy : List FTy → FTy
  | [] => .top
  | A :: As => .arr (neg A) (tupleTy As)

/-- Inert selector tail `(¬⊤) → ... → (¬⊤) → ⊤` of length `k`. -/
def topTuple : Nat → FTy
  | 0 => .top
  | k + 1 => .arr (neg .top) (topTuple k)

/-- Slot selector `pickTy m q B` selecting index `q` of an `m`-tuple with target `B`,
placing `¬⊤` in every other slot. -/
def pickTy : Nat → Nat → FTy → FTy
  | 0, _, _ => .top
  | m + 1, 0, B => .arr (neg B) (topTuple m)
  | m + 1, q + 1, B => .arr (neg .top) (pickTy m q B)

/-- Shifting distributes over `tupleTy`. -/
@[simp] theorem shift_tupleTy (d c : Nat) (As : List FTy) :
    shift d c (tupleTy As) = tupleTy (As.map (shift d c)) := by
  induction As with
  | nil => rfl
  | cons A As ih => simp [tupleTy, shift, ih]

/-- `topTuple k` is closed. -/
theorem closed_topTuple (k : Nat) : Closed (topTuple k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    simp [Closed, ClosedAt, topTuple, neg]
    exact ih

/-- Shifting leaves `topTuple k` unchanged. -/
@[simp] theorem shift_topTuple (d c k : Nat) : shift d c (topTuple k) = topTuple k :=
  shift_of_closed (closed_topTuple k)

/-- Shifting distributes over `pickTy`. -/
@[simp] theorem shift_pickTy (d c m q : Nat) (B : FTy) :
    shift d c (pickTy m q B) = pickTy m q (shift d c B) := by
  induction m generalizing q with
  | zero => rfl
  | succ m ih =>
    cases q with
    | zero => simp [pickTy, shift]
    | succ q => simp [pickTy, shift, ih]

/-- Closedness of `pickTy m q B` follows from closedness of `B`. -/
theorem closedAt_pickTy {k m q : Nat} {B : FTy} (hB : ClosedAt k B) :
    ClosedAt k (pickTy m q B) := by
  induction m generalizing q with
  | zero => trivial
  | succ m ih =>
    cases q with
    | zero =>
      refine ⟨⟨hB, Nat.zero_lt_succ k⟩, closedAt_mono (closed_topTuple m) (Nat.zero_le k)⟩
    | succ q =>
      exact ⟨⟨trivial, Nat.zero_lt_succ k⟩, ih⟩

/-- Closedness of `tupleTy As` follows from closedness of all elements. -/
theorem closedAt_tupleTy {k : Nat} {As : List FTy} (hAs : ∀ A ∈ As, ClosedAt k A) :
    ClosedAt k (tupleTy As) := by
  induction As with
  | nil => trivial
  | cons A As ih =>
    exact ⟨⟨hAs A (by simp), Nat.zero_lt_succ k⟩, ih fun x hx => hAs x (by simp [hx])⟩

/-- Three-slot dispatch target exposing `(S, C1, C2)` on the right-hand side:
`((¬S) → ⊤) → ((¬C1) → ⊤) → ((¬C2) → ⊤) → ⊤`. -/
def dispatchTy (S C1 C2 : FTy) : FTy :=
  .arr (.arr (neg S) .top) (.arr (.arr (neg C1) .top) (.arr (.arr (neg C2) .top) .top))

/-- Shifting distributes over `dispatchTy`. -/
@[simp] theorem shift_dispatchTy (d c : Nat) (S C1 C2 : FTy) :
    shift d c (dispatchTy S C1 C2) = dispatchTy (shift d c S) (shift d c C1) (shift d c C2) := by
  simp [dispatchTy, shift]

/-- Fire-slot combinator invoking slot `0` (`S <: B`) against `dispatchTy`. -/
def fireSlot0 (B : FTy) : FTy := .arr (.arr (neg B) .top) (.arr .top (.arr .top .top))

/-- Fire-slot combinator invoking slot `1` (`C1 <: B`) against `dispatchTy`. -/
def fireSlot1 (B : FTy) : FTy := .arr .top (.arr (.arr (neg B) .top) (.arr .top .top))

/-- Fire-slot combinator invoking slot `2` (`C2 <: B`) against `dispatchTy`. -/
def fireSlot2 (B : FTy) : FTy := .arr .top (.arr .top (.arr (.arr (neg B) .top) .top))

/-- Halting body satisfying `dispatchTy` immediately via `⊤`. -/
def fireHalt : FTy := .arr .top (.arr .top (.arr .top .top))

/-- Right-hand side of a Full `F_<:` configuration call `(S, q, C1, C2)` for an `m`-state table:
`∀ Sa <: S. Pick m q (∀ C1' <: C1. ∀ C2' <: C2. Dispatch Sa C1' C2')`. -/
def callRHS (m : Nat) (S : FTy) (q : Nat) (C1 C2 : FTy) : FTy :=
  .all S
    (pickTy m q
      (.all (shift 1 0 C1)
        (.all (shift 2 0 C2)
          (dispatchTy (.tvar 2) (.tvar 1) (.tvar 0)))))

/-- Shifting distributes cleanly over `callRHS`. -/
@[simp] theorem shift_callRHS (d c m : Nat) (S : FTy) (q : Nat) (C1 C2 : FTy) :
    shift d c (callRHS m S q C1 C2) = callRHS m (shift d c S) q (shift d c C1) (shift d c C2) := by
  unfold callRHS
  simp only [shift, shift_pickTy, shift_dispatchTy, shiftIdx]
  have h2 : (2 : Nat) < c + 1 + 1 + 1 := by omega
  have h1 : (1 : Nat) < c + 1 + 1 + 1 := by omega
  have h0 : (0 : Nat) < c + 1 + 1 + 1 := by omega
  simp only [h2, h1, h0, ↓reduceIte]
  have hc1 := shift_comm (d₁ := 1) (c₁ := 0) (d₂ := d) (c₂ := c) (Nat.zero_le c) C1
  have hc2 := shift_comm (d₁ := 2) (c₁ := 0) (d₂ := d) (c₂ := c) (Nat.zero_le c) C2
  rw [show c + 1 + 1 = c + 2 by omega, hc1, hc2]

/-- Closedness of `callRHS m S q C1 C2`. -/
theorem closedAt_callRHS {k m q : Nat} {S C1 C2 : FTy}
    (hS : ClosedAt k S) (h1 : ClosedAt k C1) (h2 : ClosedAt k C2) :
    ClosedAt k (callRHS m S q C1 C2) := by
  refine ⟨hS, closedAt_pickTy ?_⟩
  refine ⟨closedAt_shift h1, ?_, ?_⟩
  · have hc2 : ClosedAt (k + 2) (shift 2 0 C2) := closedAt_shift h2
    exact hc2
  · simp [dispatchTy, ClosedAt, neg]

/-- Counter-0 zero/successor branch tester `decTest0 m S C2 qz qp`. -/
def decTest0 (m : Nat) (S C2 : FTy) (qz qp : Nat) : FTy :=
  .all S
    (.arr (neg (callRHS m (.tvar 0) qz zeroTy (shift 1 0 C2)))
      (.arr (.all .top (neg (callRHS m (.tvar 1) qp (.tvar 0) (shift 2 0 C2))))
        .top))

/-- Counter-1 zero/successor branch tester `decTest1 m S C1 qz qp`. -/
def decTest1 (m : Nat) (S C1 : FTy) (qz qp : Nat) : FTy :=
  .all S
    (.arr (neg (callRHS m (.tvar 0) qz (shift 1 0 C1) zeroTy))
      (.arr (.all .top (neg (callRHS m (.tvar 1) qp (shift 2 0 C1) (.tvar 0))))
        .top))

/-- Clamps a jump target `q` to the terminal `.halt` sentinel index `m - 1`. -/
def clampPc (m q : Nat) : Nat :=
  if q < m - 1 then q else m - 1

/-- Encodes a single `P2CMInstr` as an `F_<:` body under binders `(Sa = #2, C1' = #1, C2' = #0)`. -/
def encodeInstrBody (m : Nat) : P2CMInstr → FTy
  | .halt => fireHalt
  | .inc .c0 q => fireSlot0 (callRHS m (.tvar 2) (clampPc m q) (succTy (.tvar 1)) (.tvar 0))
  | .inc .c1 q => fireSlot0 (callRHS m (.tvar 2) (clampPc m q) (.tvar 1) (succTy (.tvar 0)))
  | .decJump .c0 qz qp =>
    fireSlot1 (decTest0 m (.tvar 2) (.tvar 0) (clampPc m qz) (clampPc m qp))
  | .decJump .c1 qz qp =>
    fireSlot2 (decTest1 m (.tvar 2) (.tvar 1) (clampPc m qz) (clampPc m qp))

/-- Every encoded instruction body has all free variables in `{0, 1, 2}`. -/
theorem closedAt_encodeInstrBody (m : Nat) (ins : P2CMInstr) :
    ClosedAt 3 (encodeInstrBody m ins) := by
  cases ins with
  | halt => simp [encodeInstrBody, fireHalt, ClosedAt]
  | inc c q =>
    cases c
    · simp only [encodeInstrBody, fireSlot0, ClosedAt, neg]
      refine ⟨⟨⟨closedAt_callRHS (by simp [ClosedAt]) ?_ (by simp [ClosedAt]), by omega⟩, trivial⟩,
        trivial, trivial, trivial⟩
      simp only [succTy, ClosedAt, neg, shift, shiftIdx]
      exact ⟨trivial, trivial, ⟨by simp, by omega, by omega⟩, trivial⟩
    · simp only [encodeInstrBody, fireSlot0, ClosedAt, neg]
      refine ⟨⟨⟨closedAt_callRHS (by simp [ClosedAt]) (by simp [ClosedAt]) ?_, by omega⟩, trivial⟩,
        trivial, trivial, trivial⟩
      simp only [succTy, ClosedAt, neg, shift, shiftIdx]
      exact ⟨trivial, trivial, ⟨by simp, by omega, by omega⟩, trivial⟩
  | decJump c qz qp =>
    cases c
    · simp only [encodeInstrBody, fireSlot1, decTest0, ClosedAt, neg, shift, shiftIdx]
      refine ⟨trivial, ⟨⟨⟨by omega, ⟨closedAt_callRHS (by simp [ClosedAt])
        (closedAt_mono closed_zeroTy (Nat.zero_le _)) (by simp [ClosedAt]), by omega⟩,
        ⟨trivial, closedAt_callRHS (by simp [ClosedAt]) (by simp [ClosedAt]) (by simp [ClosedAt]),
          by omega⟩,
        trivial⟩, by omega⟩, trivial⟩, trivial, trivial⟩
    · simp only [encodeInstrBody, fireSlot2, decTest1, ClosedAt, neg, shift, shiftIdx]
      refine ⟨trivial, trivial, ⟨⟨⟨by omega, ⟨closedAt_callRHS (by simp [ClosedAt])
        (by simp [ClosedAt]) (closedAt_mono closed_zeroTy (Nat.zero_le _)), by omega⟩,
        ⟨trivial, closedAt_callRHS (by simp [ClosedAt]) (by simp [ClosedAt]) (by simp [ClosedAt]),
          by omega⟩,
        trivial⟩, by omega⟩, trivial⟩, trivial⟩

/-- Padded instruction list appending a sentinel `.halt` at index `M.length`. -/
def paddedInstrs (M : P2CM) : List P2CMInstr := M ++ [.halt]

/-- Closed Full `F_<:` program type encoding the entire finite instruction table of `M`. -/
def progTy (M : P2CM) : FTy :=
  let m := M.length + 1
  .all .top
    (tupleTy ((paddedInstrs M).map fun ins =>
      .all .top (.all .top (encodeInstrBody m ins))))

/-- `progTy M` is strictly closed (`Closed (progTy M)`), so contexts `[progTy M]` are acyclic. -/
theorem closed_progTy (M : P2CM) : Closed (progTy M) := by
  unfold progTy
  refine ⟨trivial, closedAt_tupleTy ?_⟩
  intro A hA
  simp only [List.mem_map] at hA
  obtain ⟨ins, _, rfl⟩ := hA
  exact ⟨trivial, trivial, closedAt_encodeInstrBody (M.length + 1) ins⟩

/-- Shifting leaves `progTy M` unchanged. -/
@[simp] theorem shift_progTy (d c : Nat) (M : P2CM) : shift d c (progTy M) = progTy M :=
  shift_of_closed (closed_progTy M)

/-- Canonical initial Full `F_<:` query `(Γ₀, S₀, T₀)` encoding `P2CM` machine `M` at
configuration `cfg`. -/
def encodeConfig (M : P2CM) (cfg : P2CMConfig) : Ctx × FTy × FTy :=
  let m := M.length + 1
  ([progTy M], .tvar 0, callRHS m (.tvar 0) (clampPc m cfg.pc) (numTy cfg.c0) (numTy cfg.c1))

/-! ## Section 5: Context Chain Invariants & Step-by-Step Lockstep Simulation -/

/-- Invariant asserting that type variable `i` in context `Γ` promotes through a finite chain of
variables to the closed program type `progTy M`. -/
inductive RepresentsProg (M : P2CM) (Γ : Ctx) : Nat → Prop where
  -- Direct lookup hits `progTy M`.
  | base {i : Nat} : ctxLookup Γ i = some (progTy M) → RepresentsProg M Γ i
  -- Variable `i` promotes to another variable `j` that represents `M`.
  | chain {i j : Nat} : ctxLookup Γ i = some (.tvar j) → RepresentsProg M Γ j →
      RepresentsProg M Γ i

/-- Invariant asserting that type `T` in context `Γ` represents natural-number counter value `n`. -/
inductive RepresentsCounter (Γ : Ctx) : FTy → Nat → Prop where
  -- `zeroTy` represents `0`.
  | zero : RepresentsCounter Γ zeroTy 0
  -- `succTy T` represents `n + 1` whenever `T` represents `n`.
  | succ {T : FTy} {n : Nat} : RepresentsCounter Γ T n → RepresentsCounter Γ (succTy T) (n + 1)
  -- A type variable whose context bound represents `n` also represents `n`.
  | tvar {i : Nat} {U : FTy} {n : Nat} :
      ctxLookup Γ i = some U → RepresentsCounter Γ U n → RepresentsCounter Γ (.tvar i) n

/-- Variable `0` in `[progTy M]` represents `M`. -/
theorem representsProg_init (M : P2CM) : RepresentsProg M [progTy M] 0 :=
  .base (by simp [ctxLookup])

/-- Pushing any binding onto `Γ` shifts `RepresentsProg` indices by `+1`. -/
theorem representsProg_cons {M : P2CM} {Γ : Ctx} {i : Nat} (B : FTy)
    (h : RepresentsProg M Γ i) : RepresentsProg M (B :: Γ) (i + 1) := by
  induction h with
  | base hlu =>
    refine .base ?_
    rw [ctxLookup_succ, hlu]
    simp
  | chain hlu _ ih =>
    refine .chain ?_ ih
    rw [ctxLookup_succ, hlu]
    simp [shift, shiftIdx]

/-- Binding a fresh copy `0 <: .tvar i` preserves `RepresentsProg`. -/
theorem representsProg_bind_copy {M : P2CM} {Γ : Ctx} {i : Nat}
    (h : RepresentsProg M Γ i) : RepresentsProg M (.tvar i :: Γ) 0 :=
  .chain (by simp [ctxLookup, shift, shiftIdx]) (representsProg_cons (.tvar i) h)

/-- Every closed numeral `numTy n` represents `n` in every context `Γ`. -/
theorem representsCounter_numTy (Γ : Ctx) (n : Nat) : RepresentsCounter Γ (numTy n) n := by
  induction n with
  | zero => exact .zero
  | succ n ih => exact .succ ih

/-- Pushing any binding `B` onto `Γ` preserves `RepresentsCounter` under `shift 1 0`. -/
theorem representsCounter_cons {Γ : Ctx} {T : FTy} {n : Nat} (B : FTy)
    (h : RepresentsCounter Γ T n) : RepresentsCounter (B :: Γ) (shift 1 0 T) n := by
  induction h with
  | zero => simpa using RepresentsCounter.zero
  | succ _ ih => simpa using RepresentsCounter.succ ih
  | tvar hlu _ ih =>
    simp only [shift, shiftIdx, Nat.not_lt_zero, ↓reduceIte]
    refine .tvar ?_ ih
    rw [ctxLookup_succ, hlu]
    rfl

/-- Binding `0 <: T` in `T :: Γ` makes `.tvar 0` represent `n`. -/
theorem representsCounter_bind_zero {Γ : Ctx} {T : FTy} {n : Nat}
    (h : RepresentsCounter Γ T n) : RepresentsCounter (T :: Γ) (.tvar 0) n :=
  .tvar (by simp [ctxLookup]) (representsCounter_cons T h)

/-- Unfolding a `RepresentsProg` variable against an `all` target preserves `AlgSub`
bidirectionally. -/
theorem algSub_prog_unfold_iff {M : P2CM} {Γ : Ctx} {i : Nat} {A B : FTy}
    (hp : RepresentsProg M Γ i) :
    AlgSub Γ (.tvar i) (.all A B) ↔ AlgSub Γ (progTy M) (.all A B) := by
  induction hp with
  | base hlu => exact algSub_tvar_iff (by intro h; cases h) (by intro h; cases h) hlu
  | chain hlu _ ih =>
    exact (algSub_tvar_iff (by intro h; cases h) (by intro h; cases h) hlu).trans ih

/-- Size-strict unfolding of `AlgSubD` along a `RepresentsProg` chain. -/
theorem algSubD_prog_unfold {d : Nat} {M : P2CM} {Γ : Ctx} {i : Nat} {A B : FTy}
    (hp : RepresentsProg M Γ i) (h : AlgSubD d Γ (.tvar i) (.all A B)) :
    ∃ d', d' < d ∧ AlgSubD d' Γ (progTy M) (.all A B) := by
  induction hp generalizing d with
  | base hlu =>
    exact algSubD_tvar_inv (by intro h; cases h) (by intro h; cases h) hlu h
  | chain hlu _ ih =>
    obtain ⟨d₁, hlt₁, h1⟩ := algSubD_tvar_inv (by intro h; cases h) (by intro h; cases h) hlu h
    obtain ⟨d₂, hlt₂, h2⟩ := ih h1
    exact ⟨d₂, Nat.lt_trans hlt₂ hlt₁, h2⟩

/-- Unfolding a `RepresentsCounter Γ T 0` against an `all` target reaches `zeroTy`. -/
theorem algSub_counter_zero_iff {Γ : Ctx} {T A B : FTy}
    (hc : RepresentsCounter Γ T 0) :
    AlgSub Γ T (.all A B) ↔ AlgSub Γ zeroTy (.all A B) := by
  generalize hn : (0 : Nat) = n at hc
  induction hc with
  | zero => rfl
  | succ _ => cases hn
  | tvar hlu _ ih =>
    exact (algSub_tvar_iff (by intro h; cases h) (by intro h; cases h) hlu).trans (ih hn)

/-- Size-strict unfolding of `AlgSubD` for `RepresentsCounter Γ T 0`. -/
theorem algSubD_counter_zero {d : Nat} {Γ : Ctx} {T A B : FTy}
    (hc : RepresentsCounter Γ T 0) (h : AlgSubD d Γ T (.all A B)) :
    ∃ d', d' ≤ d ∧ AlgSubD d' Γ zeroTy (.all A B) := by
  generalize hn : (0 : Nat) = n at hc
  induction hc generalizing d with
  | zero => exact ⟨d, Nat.le_refl d, h⟩
  | succ _ => cases hn
  | tvar hlu _ ih =>
    obtain ⟨d₁, hlt₁, h1⟩ := algSubD_tvar_inv (by intro h; cases h) (by intro h; cases h) hlu h
    obtain ⟨d₂, hle₂, h2⟩ := ih h1 hn
    exact ⟨d₂, by omega, h2⟩

/-- Unfolding `RepresentsCounter Γ T (n + 1)` against an `all` target reaches `succTy T_prev`
for some `T_prev` representing `n`. -/
theorem algSub_counter_succ_exists {Γ : Ctx} {T A B : FTy} {n : Nat}
    (hc : RepresentsCounter Γ T (n + 1)) :
    ∃ T_prev, RepresentsCounter Γ T_prev n ∧
      (AlgSub Γ T (.all A B) ↔ AlgSub Γ (succTy T_prev) (.all A B)) ∧
      (∀ d, AlgSubD d Γ T (.all A B) → ∃ d', d' ≤ d ∧ AlgSubD d' Γ (succTy T_prev) (.all A B)) := by
  generalize hm : n + 1 = m at hc
  induction hc with
  | zero => cases hm
  | succ hc' =>
    cases hm
    exact ⟨_, hc', Iff.rfl, fun d h => ⟨d, Nat.le_refl d, h⟩⟩
  | tvar hlu _ ih =>
    obtain ⟨T_prev, hprev, hiff, hD⟩ := ih hm
    refine ⟨T_prev, hprev,
      (algSub_tvar_iff (by intro h; cases h) (by intro h; cases h) hlu).trans hiff, ?_⟩
    intro d h
    obtain ⟨d₁, hlt₁, h1⟩ := algSubD_tvar_inv (by intro h; cases h) (by intro h; cases h) hlu h
    obtain ⟨d₂, hle₂, h2⟩ := hD d₁ h1
    exact ⟨d₂, by omega, h2⟩

/-- `tupleTy As <: topTuple As.length` always holds. -/
theorem algSub_tuple_topTuple (Γ : Ctx) (As : List FTy) :
    AlgSub Γ (tupleTy As) (topTuple As.length) := by
  induction As with
  | nil => exact .top Γ .top
  | cons A As ih =>
    exact .arr ((algSub_neg_iff Γ .top A).mpr (.top Γ A)) ih

/-- Exact slot-extraction equivalence: `tupleTy As <: pickTy As.length q B ↔ As[q] <: B`. -/
theorem algSub_tuple_pick_iff (Γ : Ctx) (As : List FTy) {q : Nat} (hq : q < As.length) (B : FTy) :
    AlgSub Γ (tupleTy As) (pickTy As.length q B) ↔ AlgSub Γ (As[q]'hq) B := by
  induction As generalizing q with
  | nil => cases hq
  | cons A As ih =>
    cases q with
    | zero =>
      simp only [tupleTy, pickTy, List.length_cons, List.getElem_cons_zero]
      rw [algSub_arr_iff, algSub_neg_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, algSub_tuple_topTuple Γ As⟩⟩
    | succ q' =>
      simp only [tupleTy, pickTy, List.length_cons, List.getElem_cons_succ]
      rw [algSub_arr_iff, algSub_neg_iff]
      have htop : AlgSub Γ A .top := .top Γ A
      exact ⟨fun h => (ih (Nat.lt_of_succ_lt_succ hq)).mp h.2,
             fun h => ⟨htop, (ih (Nat.lt_of_succ_lt_succ hq)).mpr h⟩⟩

/-- Size-strict slot-extraction inversion for `AlgSubD`. -/
theorem algSubD_tuple_pick_inv {d : Nat} {Γ : Ctx} {As : List FTy} {q : Nat}
    (hq : q < As.length) {B : FTy}
    (h : AlgSubD d Γ (tupleTy As) (pickTy As.length q B)) :
    ∃ d', d' < d ∧ AlgSubD d' Γ (As[q]'hq) B := by
  induction As generalizing d q with
  | nil => cases hq
  | cons A As ih =>
    cases q with
    | zero =>
      simp only [tupleTy, pickTy, List.length_cons] at h
      obtain ⟨d₁, _, hlt₁, _, h1, _⟩ := algSubD_arr_inv h
      obtain ⟨d₂, hlt₂, h2⟩ := algSubD_neg_inv h1
      exact ⟨d₂, Nat.lt_trans hlt₂ hlt₁, h2⟩
    | succ q' =>
      simp only [tupleTy, pickTy, List.length_cons] at h
      obtain ⟨_, d₂, _, hlt₂, _, h2⟩ := algSubD_arr_inv h
      obtain ⟨d', hlt', h'⟩ := ih (Nat.lt_of_succ_lt_succ hq) h2
      exact ⟨d', Nat.lt_trans hlt' hlt₂, h'⟩

/-- Equivalence for `fireHalt <: dispatchTy`. -/
theorem algSub_fireHalt (Γ : Ctx) (S C1 C2 : FTy) :
    AlgSub Γ fireHalt (dispatchTy S C1 C2) :=
  .arr (.top Γ _) (.arr (.top Γ _) (.arr (.top Γ _) (.top Γ _)))

/-- Equivalence for `fireSlot0 B <: dispatchTy S C1 C2 ↔ S <: B`. -/
theorem algSub_fireSlot0_iff (Γ : Ctx) (B S C1 C2 : FTy) :
    AlgSub Γ (fireSlot0 B) (dispatchTy S C1 C2) ↔ AlgSub Γ S B := by
  unfold fireSlot0 dispatchTy
  rw [algSub_arr_iff, algSub_arr_iff, algSub_neg_iff]
  constructor
  · intro h; exact h.1.1
  · intro h; exact ⟨⟨h, .top Γ _⟩, .arr (.top Γ _) (.arr (.top Γ _) (.top Γ _))⟩

/-- Size-strict inversion for `fireSlot0`. -/
theorem algSubD_fireSlot0_inv {d : Nat} {Γ : Ctx} {B S C1 C2 : FTy}
    (h : AlgSubD d Γ (fireSlot0 B) (dispatchTy S C1 C2)) :
    ∃ d', d' < d ∧ AlgSubD d' Γ S B := by
  obtain ⟨d₁, _, hlt₁, _, h1, _⟩ := algSubD_arr_inv h
  obtain ⟨d₂, _, hlt₂, _, h2, _⟩ := algSubD_arr_inv h1
  obtain ⟨d₃, hlt₃, h3⟩ := algSubD_neg_inv h2
  exact ⟨d₃, by omega, h3⟩

/-- Equivalence for `fireSlot1 B <: dispatchTy S C1 C2 ↔ C1 <: B`. -/
theorem algSub_fireSlot1_iff (Γ : Ctx) (B S C1 C2 : FTy) :
    AlgSub Γ (fireSlot1 B) (dispatchTy S C1 C2) ↔ AlgSub Γ C1 B := by
  unfold fireSlot1 dispatchTy
  rw [algSub_arr_iff, algSub_arr_iff, algSub_arr_iff, algSub_neg_iff]
  constructor
  · intro h; exact h.2.1.1
  · intro h; exact ⟨.top Γ _, ⟨h, .top Γ _⟩, .arr (.top Γ _) (.top Γ _)⟩

/-- Size-strict inversion for `fireSlot1`. -/
theorem algSubD_fireSlot1_inv {d : Nat} {Γ : Ctx} {B S C1 C2 : FTy}
    (h : AlgSubD d Γ (fireSlot1 B) (dispatchTy S C1 C2)) :
    ∃ d', d' < d ∧ AlgSubD d' Γ C1 B := by
  obtain ⟨_, d₁, _, hlt₁, _, h1⟩ := algSubD_arr_inv h
  obtain ⟨d₂, _, hlt₂, _, h2, _⟩ := algSubD_arr_inv h1
  obtain ⟨d₃, _, hlt₃, _, h3, _⟩ := algSubD_arr_inv h2
  obtain ⟨d₄, hlt₄, h4⟩ := algSubD_neg_inv h3
  exact ⟨d₄, by omega, h4⟩

/-- Equivalence for `fireSlot2 B <: dispatchTy S C1 C2 ↔ C2 <: B`. -/
theorem algSub_fireSlot2_iff (Γ : Ctx) (B S C1 C2 : FTy) :
    AlgSub Γ (fireSlot2 B) (dispatchTy S C1 C2) ↔ AlgSub Γ C2 B := by
  unfold fireSlot2 dispatchTy
  rw [algSub_arr_iff, algSub_arr_iff, algSub_arr_iff, algSub_arr_iff, algSub_neg_iff]
  constructor
  · intro h; exact h.2.2.1.1
  · intro h; exact ⟨.top Γ _, .top Γ _, ⟨h, .top Γ _⟩, .top Γ _⟩

/-- Size-strict inversion for `fireSlot2`. -/
theorem algSubD_fireSlot2_inv {d : Nat} {Γ : Ctx} {B S C1 C2 : FTy}
    (h : AlgSubD d Γ (fireSlot2 B) (dispatchTy S C1 C2)) :
    ∃ d', d' < d ∧ AlgSubD d' Γ C2 B := by
  obtain ⟨_, d₁, _, hlt₁, _, h1⟩ := algSubD_arr_inv h
  obtain ⟨_, d₂, _, hlt₂, _, h2⟩ := algSubD_arr_inv h1
  obtain ⟨d₃, _, hlt₃, _, h3, _⟩ := algSubD_arr_inv h2
  obtain ⟨d₄, _, hlt₄, _, h4, _⟩ := algSubD_arr_inv h3
  obtain ⟨d₅, hlt₅, h5⟩ := algSubD_neg_inv h4
  exact ⟨d₅, by omega, h5⟩

/-- Unpacks a `callRHS` query into the body of instruction `q` under extended context
`shift 2 0 C2 :: shift 1 0 C1 :: .tvar s :: Γ`. -/
theorem callRHS_unpack_iff (M : P2CM) (Γ : Ctx) (s q : Nat) (C1 C2 : FTy)
    (hp : RepresentsProg M Γ s) (hq : q < M.length + 1) :
    AlgSub Γ (.tvar s) (callRHS (M.length + 1) (.tvar s) q C1 C2) ↔
      AlgSub (shift 2 0 C2 :: shift 1 0 C1 :: .tvar s :: Γ)
        (encodeInstrBody (M.length + 1) ((paddedInstrs M)[q]'(by simp [paddedInstrs]; exact hq)))
        (dispatchTy (.tvar 2) (.tvar 1) (.tvar 0)) := by
  unfold callRHS
  rw [algSub_prog_unfold_iff hp]
  unfold progTy
  rw [algSub_all_iff]
  have htopS : AlgSub Γ (.tvar s) .top := .top Γ _
  have hlen : ((paddedInstrs M).map fun ins =>
      FTy.all .top (FTy.all .top (encodeInstrBody (M.length + 1) ins))).length = M.length + 1 := by
    simp [paddedInstrs]
  have hpick := algSub_tuple_pick_iff (.tvar s :: Γ)
    ((paddedInstrs M).map fun ins =>
      FTy.all .top (FTy.all .top (encodeInstrBody (M.length + 1) ins)))
    (q := q) (by rw [hlen]; exact hq)
    (.all (shift 1 0 C1) (.all (shift 2 0 C2) (dispatchTy (.tvar 2) (.tvar 1) (.tvar 0))))
  have hpick' : AlgSub (.tvar s :: Γ)
      (tupleTy ((paddedInstrs M).map fun ins =>
        FTy.all .top (FTy.all .top (encodeInstrBody (M.length + 1) ins))))
      (pickTy (M.length + 1) q
        (.all (shift 1 0 C1) (.all (shift 2 0 C2) (dispatchTy (.tvar 2) (.tvar 1) (.tvar 0))))) ↔
      AlgSub (.tvar s :: Γ)
        (FTy.all .top (FTy.all .top
          (encodeInstrBody (M.length + 1) ((paddedInstrs M)[q]'(by simp [paddedInstrs]; exact hq)))))
        (.all (shift 1 0 C1) (.all (shift 2 0 C2) (dispatchTy (.tvar 2) (.tvar 1) (.tvar 0)))) := by
    simpa [hlen] using hpick
  constructor
  · intro h
    have h2 := hpick'.mp h.2
    rw [algSub_all_iff] at h2
    have h3 := h2.2
    rw [algSub_all_iff] at h3
    exact h3.2
  · intro hbody
    refine ⟨htopS, hpick'.mpr ?_⟩
    exact .all (.top _ _) (.all (.top _ _) hbody)

/-- Size-strict unpacking of `AlgSubD` on a `callRHS` query. -/
theorem callRHS_unpack_algSubD {d : Nat} {M : P2CM} {Γ : Ctx} {s q : Nat} {C1 C2 : FTy}
    (hp : RepresentsProg M Γ s) (hq : q < M.length + 1)
    (h : AlgSubD d Γ (.tvar s) (callRHS (M.length + 1) (.tvar s) q C1 C2)) :
    ∃ d', d' < d ∧
      AlgSubD d' (shift 2 0 C2 :: shift 1 0 C1 :: .tvar s :: Γ)
        (encodeInstrBody (M.length + 1) ((paddedInstrs M)[q]'(by simp [paddedInstrs]; exact hq)))
        (dispatchTy (.tvar 2) (.tvar 1) (.tvar 0)) := by
  obtain ⟨d₁, hlt₁, h1⟩ := algSubD_prog_unfold hp h
  obtain ⟨_, d₂, _, hlt₂, _, h2⟩ := algSubD_all_inv h1
  have hlen : ((paddedInstrs M).map fun ins =>
      FTy.all .top (FTy.all .top (encodeInstrBody (M.length + 1) ins))).length = M.length + 1 := by
    simp [paddedInstrs]
  have h2' : AlgSubD d₂ (.tvar s :: Γ)
      (tupleTy ((paddedInstrs M).map fun ins =>
        FTy.all .top (FTy.all .top (encodeInstrBody (M.length + 1) ins))))
      (pickTy ((paddedInstrs M).map fun ins =>
        FTy.all .top (FTy.all .top (encodeInstrBody (M.length + 1) ins))).length q
        (.all (shift 1 0 C1) (.all (shift 2 0 C2) (dispatchTy (.tvar 2) (.tvar 1) (.tvar 0))))) := by
    rw [hlen]; exact h2
  obtain ⟨d₃, hlt₃, h3⟩ := algSubD_tuple_pick_inv (by rw [hlen]; exact hq) h2'
  simp only [List.getElem_map] at h3
  obtain ⟨_, d₄, _, hlt₄, _, h4⟩ := algSubD_all_inv h3
  obtain ⟨_, d₅, _, hlt₅, _, h5⟩ := algSubD_all_inv h4
  exact ⟨d₅, by omega, h5⟩

/-- Context invariant preservation across the 3 bindings added by `callRHS`. -/
private theorem callRHS_ctx_invariants {M : P2CM} {Γ : Ctx} {s c0 c1 : Nat} {C1 C2 : FTy}
    (hp : RepresentsProg M Γ s) (hc0 : RepresentsCounter Γ C1 c0) (hc1 : RepresentsCounter Γ C2 c1) :
    let Γ' := shift 2 0 C2 :: shift 1 0 C1 :: .tvar s :: Γ
    RepresentsProg M Γ' 2 ∧ RepresentsCounter Γ' (.tvar 1) c0 ∧ RepresentsCounter Γ' (.tvar 0) c1 := by
  intro Γ'
  have hp0 : RepresentsProg M (.tvar s :: Γ) 0 := representsProg_bind_copy hp
  have hp1 : RepresentsProg M (shift 1 0 C1 :: .tvar s :: Γ) 1 := representsProg_cons _ hp0
  have hp2 : RepresentsProg M Γ' 2 := representsProg_cons _ hp1
  have h1a : RepresentsCounter (.tvar s :: Γ) (shift 1 0 C1) c0 := representsCounter_cons _ hc0
  have h1b : RepresentsCounter (shift 1 0 C1 :: .tvar s :: Γ) (.tvar 0) c0 :=
    representsCounter_bind_zero h1a
  have h1c : RepresentsCounter Γ' (.tvar 1) c0 := by
    simpa [shift, shiftIdx] using representsCounter_cons (shift 2 0 C2) h1b
  have h2a : RepresentsCounter (.tvar s :: Γ) (shift 1 0 C2) c1 := representsCounter_cons _ hc1
  have h2b : RepresentsCounter (shift 1 0 C1 :: .tvar s :: Γ) (shift 2 0 C2) c1 := by
    simpa [shift_shift_zero] using representsCounter_cons (shift 1 0 C1) h2a
  have h2c : RepresentsCounter Γ' (.tvar 0) c1 := representsCounter_bind_zero h2b
  exact ⟨hp2, h1c, h2c⟩

/-- Exact evaluation of `zeroTy <: decTest0 m S C2 qz qp`. -/
private theorem algSub_zero_decTest0_iff (m : Nat) (Γ : Ctx) (S C2 : FTy) (qz qp : Nat) :
    AlgSub Γ zeroTy (decTest0 m S C2 qz qp) ↔
      AlgSub (S :: Γ) (.tvar 0) (callRHS m (.tvar 0) qz zeroTy (shift 1 0 C2)) := by
  unfold zeroTy decTest0
  rw [algSub_all_iff]
  constructor
  · intro h
    have h2 := h.2
    rw [algSub_arr_iff, algSub_neg_iff] at h2
    exact h2.1
  · intro h
    exact ⟨.top Γ S, .arr ((algSub_neg_iff _ _ _).mpr h) (.arr (.top _ _) (.top _ _))⟩

/-- Size-strict inversion of `AlgSubD` on `zeroTy <: decTest0`. -/
private theorem algSubD_zero_decTest0_inv {d m : Nat} {Γ : Ctx} {S C2 : FTy} {qz qp : Nat}
    (h : AlgSubD d Γ zeroTy (decTest0 m S C2 qz qp)) :
    ∃ d', d' < d ∧ AlgSubD d' (S :: Γ) (.tvar 0) (callRHS m (.tvar 0) qz zeroTy (shift 1 0 C2)) := by
  obtain ⟨_, d₁, _, hlt₁, _, h1⟩ := algSubD_all_inv h
  obtain ⟨d₂, _, hlt₂, _, h2, _⟩ := algSubD_arr_inv h1
  obtain ⟨d₃, hlt₃, h3⟩ := algSubD_neg_inv h2
  exact ⟨d₃, by omega, h3⟩

/-- Exact evaluation of `succTy T_prev <: decTest0 m S C2 qz qp`. -/
private theorem algSub_succ_decTest0_iff (m : Nat) (Γ : Ctx) (T_prev S C2 : FTy) (qz qp : Nat) :
    AlgSub Γ (succTy T_prev) (decTest0 m S C2 qz qp) ↔
      AlgSub (shift 1 0 T_prev :: S :: Γ) (.tvar 1)
        (callRHS m (.tvar 1) qp (.tvar 0) (shift 2 0 C2)) := by
  unfold succTy decTest0
  rw [algSub_all_iff]
  constructor
  · intro h
    have h2 := h.2
    rw [algSub_arr_iff, algSub_arr_iff, algSub_all_iff] at h2
    have h3 := h2.2.1.2
    rw [algSub_neg_iff] at h3
    exact h3
  · intro h
    refine ⟨.top Γ S, .arr (.top _ _) (.arr ?_ (.top _ _))⟩
    exact .all (.top _ _) ((algSub_neg_iff _ _ _).mpr h)

/-- Size-strict inversion of `AlgSubD` on `succTy T_prev <: decTest0`. -/
private theorem algSubD_succ_decTest0_inv {d m : Nat} {Γ : Ctx} {T_prev S C2 : FTy} {qz qp : Nat}
    (h : AlgSubD d Γ (succTy T_prev) (decTest0 m S C2 qz qp)) :
    ∃ d', d' < d ∧
      AlgSubD d' (shift 1 0 T_prev :: S :: Γ) (.tvar 1)
        (callRHS m (.tvar 1) qp (.tvar 0) (shift 2 0 C2)) := by
  obtain ⟨_, d₁, _, hlt₁, _, h1⟩ := algSubD_all_inv h
  obtain ⟨_, d₂, _, hlt₂, _, h2⟩ := algSubD_arr_inv h1
  obtain ⟨d₃, _, hlt₃, _, h3, _⟩ := algSubD_arr_inv h2
  obtain ⟨_, d₄, _, hlt₄, _, h4⟩ := algSubD_all_inv h3
  obtain ⟨d₅, hlt₅, h5⟩ := algSubD_neg_inv h4
  exact ⟨d₅, by omega, h5⟩

/-- Exact evaluation of `zeroTy <: decTest1 m S C1 qz qp`. -/
private theorem algSub_zero_decTest1_iff (m : Nat) (Γ : Ctx) (S C1 : FTy) (qz qp : Nat) :
    AlgSub Γ zeroTy (decTest1 m S C1 qz qp) ↔
      AlgSub (S :: Γ) (.tvar 0) (callRHS m (.tvar 0) qz (shift 1 0 C1) zeroTy) := by
  unfold zeroTy decTest1
  rw [algSub_all_iff]
  constructor
  · intro h
    have h2 := h.2
    rw [algSub_arr_iff, algSub_neg_iff] at h2
    exact h2.1
  · intro h
    exact ⟨.top Γ S, .arr ((algSub_neg_iff _ _ _).mpr h) (.arr (.top _ _) (.top _ _))⟩

/-- Size-strict inversion of `AlgSubD` on `zeroTy <: decTest1`. -/
private theorem algSubD_zero_decTest1_inv {d m : Nat} {Γ : Ctx} {S C1 : FTy} {qz qp : Nat}
    (h : AlgSubD d Γ zeroTy (decTest1 m S C1 qz qp)) :
    ∃ d', d' < d ∧ AlgSubD d' (S :: Γ) (.tvar 0) (callRHS m (.tvar 0) qz (shift 1 0 C1) zeroTy) := by
  obtain ⟨_, d₁, _, hlt₁, _, h1⟩ := algSubD_all_inv h
  obtain ⟨d₂, _, hlt₂, _, h2, _⟩ := algSubD_arr_inv h1
  obtain ⟨d₃, hlt₃, h3⟩ := algSubD_neg_inv h2
  exact ⟨d₃, by omega, h3⟩

/-- Exact evaluation of `succTy T_prev <: decTest1 m S C1 qz qp`. -/
private theorem algSub_succ_decTest1_iff (m : Nat) (Γ : Ctx) (T_prev S C1 : FTy) (qz qp : Nat) :
    AlgSub Γ (succTy T_prev) (decTest1 m S C1 qz qp) ↔
      AlgSub (shift 1 0 T_prev :: S :: Γ) (.tvar 1)
        (callRHS m (.tvar 1) qp (shift 2 0 C1) (.tvar 0)) := by
  unfold succTy decTest1
  rw [algSub_all_iff]
  constructor
  · intro h
    have h2 := h.2
    rw [algSub_arr_iff, algSub_arr_iff, algSub_all_iff] at h2
    have h3 := h2.2.1.2
    rw [algSub_neg_iff] at h3
    exact h3
  · intro h
    refine ⟨.top Γ S, .arr (.top _ _) (.arr ?_ (.top _ _))⟩
    exact .all (.top _ _) ((algSub_neg_iff _ _ _).mpr h)

/-- Size-strict inversion of `AlgSubD` on `succTy T_prev <: decTest1`. -/
private theorem algSubD_succ_decTest1_inv {d m : Nat} {Γ : Ctx} {T_prev S C1 : FTy} {qz qp : Nat}
    (h : AlgSubD d Γ (succTy T_prev) (decTest1 m S C1 qz qp)) :
    ∃ d', d' < d ∧
      AlgSubD d' (shift 1 0 T_prev :: S :: Γ) (.tvar 1)
        (callRHS m (.tvar 1) qp (shift 2 0 C1) (.tvar 0)) := by
  obtain ⟨_, d₁, _, hlt₁, _, h1⟩ := algSubD_all_inv h
  obtain ⟨_, d₂, _, hlt₂, _, h2⟩ := algSubD_arr_inv h1
  obtain ⟨d₃, _, hlt₃, _, h3, _⟩ := algSubD_arr_inv h2
  obtain ⟨_, d₄, _, hlt₄, _, h4⟩ := algSubD_all_inv h3
  obtain ⟨d₅, hlt₅, h5⟩ := algSubD_neg_inv h4
  exact ⟨d₅, by omega, h5⟩

/-- Helper relating `paddedInstrs M` at `clampPc (M.length + 1) pc` to `M[pc]?`. -/
private theorem paddedInstrs_clamp (M : P2CM) (pc : Nat) :
    (paddedInstrs M)[clampPc (M.length + 1) pc]'(by
      simp only [paddedInstrs, clampPc, List.length_append, List.length_singleton]
      split <;> omega) = (M[pc]?).getD .halt := by
  unfold clampPc paddedInstrs
  simp only [Nat.add_sub_cancel]
  by_cases hpc : pc < M.length
  · simp only [hpc, ↓reduceIte, List.getElem_append_left hpc, List.getElem?_eq_getElem hpc,
      Option.getD_some]
  · simp only [hpc, ↓reduceIte, List.getElem_append_right (Nat.le_refl M.length),
      Nat.sub_self, List.getElem_singleton, List.getElem?_eq_none (Nat.le_of_not_lt hpc),
      Option.getD_none]

/-- **Halting Termination Lemma**: Whenever `p2cmStep M cfg = none`, the encoded Full `F_<:`
configuration judgment is derivable (`AlgSub`). -/
theorem encode_halt_algSub {M : P2CM} {Γ : Ctx} {s : Nat} {C1 C2 : FTy} {cfg : P2CMConfig}
    (hp : RepresentsProg M Γ s) (hnone : p2cmStep M cfg = none) :
    AlgSub Γ (.tvar s) (callRHS (M.length + 1) (.tvar s) (clampPc (M.length + 1) cfg.pc) C1 C2) := by
  have hq : clampPc (M.length + 1) cfg.pc < M.length + 1 := by
    unfold clampPc; split <;> omega
  rw [callRHS_unpack_iff M Γ s _ C1 C2 hp hq]
  have hins : (paddedInstrs M)[clampPc (M.length + 1) cfg.pc]'(by simp [paddedInstrs]; exact hq) = .halt := by
    rw [paddedInstrs_clamp]
    unfold p2cmStep at hnone
    cases hget : M[cfg.pc]? with
    | none => rfl
    | some ins =>
      rw [hget] at hnone
      cases ins with
      | halt => rfl
      | inc c _ => cases c <;> simp at hnone
      | decJump c _ _ => cases c <;> (simp only at hnone; split at hnone <;> cases hnone)
  rw [hins]
  exact algSub_fireHalt _ _ _ _

/-- **Step-by-Step Lockstep Simulation Theorem (Pierce 1994)**:
Whenever `p2cmStep M cfg = some cfg'`, there exists an extended context `Γ'` with valid program
and counter invariants `(s', C1', C2')` for `cfg'` such that:
1. `AlgSub` at `cfg` is **iff**-equivalent to `AlgSub` at `cfg'`, AND
2. Every `AlgSubD d` derivation at `cfg` strictly shrinks to `AlgSubD d'` (`d' < d`) at `cfg'`. -/
theorem encode_step_lockstep {M : P2CM} {Γ : Ctx} {s : Nat} {C1 C2 : FTy} {cfg cfg' : P2CMConfig}
    (hp : RepresentsProg M Γ s)
    (hc0 : RepresentsCounter Γ C1 cfg.c0)
    (hc1 : RepresentsCounter Γ C2 cfg.c1)
    (hstep : p2cmStep M cfg = some cfg') :
    let m := M.length + 1
    ∃ Γ' s' C1' C2',
      RepresentsProg M Γ' s' ∧
      RepresentsCounter Γ' C1' cfg'.c0 ∧
      RepresentsCounter Γ' C2' cfg'.c1 ∧
      (AlgSub Γ (.tvar s) (callRHS m (.tvar s) (clampPc m cfg.pc) C1 C2) ↔
       AlgSub Γ' (.tvar s') (callRHS m (.tvar s') (clampPc m cfg'.pc) C1' C2')) ∧
      (∀ d, AlgSubD d Γ (.tvar s) (callRHS m (.tvar s) (clampPc m cfg.pc) C1 C2) →
        ∃ d', d' < d ∧ AlgSubD d' Γ' (.tvar s') (callRHS m (.tvar s') (clampPc m cfg'.pc) C1' C2')) := by
  intro m
  have hq : clampPc m cfg.pc < m := by unfold clampPc; split <;> omega
  set Γ' := shift 2 0 C2 :: shift 1 0 C1 :: .tvar s :: Γ
  obtain ⟨hp2, h1c, h2c⟩ := callRHS_ctx_invariants hp hc0 hc1
  unfold p2cmStep at hstep
  cases hget : M[cfg.pc]? with
  | none => rw [hget] at hstep; cases hstep
  | some ins =>
    rw [hget] at hstep
    have hpad : (paddedInstrs M)[clampPc m cfg.pc]'(by simp [paddedInstrs]; exact hq) = ins := by
      rw [paddedInstrs_clamp, hget]; rfl
    cases ins with
    | halt => cases hstep
    | inc c q =>
      cases c with
      | c0 =>
        cases hstep
        refine ⟨Γ', 2, succTy (.tvar 1), .tvar 0, hp2, .succ h1c, h2c, ?_, ?_⟩
        · rw [callRHS_unpack_iff M Γ s _ C1 C2 hp hq, hpad]
          exact algSub_fireSlot0_iff Γ' _ (.tvar 2) (.tvar 1) (.tvar 0)
        · intro d hd
          obtain ⟨d₁, hlt₁, h1⟩ := callRHS_unpack_algSubD hp hq hd
          rw [hpad] at h1
          obtain ⟨d₂, hlt₂, h2⟩ := algSubD_fireSlot0_inv h1
          exact ⟨d₂, Nat.lt_trans hlt₂ hlt₁, h2⟩
      | c1 =>
        cases hstep
        refine ⟨Γ', 2, .tvar 1, succTy (.tvar 0), hp2, h1c, .succ h2c, ?_, ?_⟩
        · rw [callRHS_unpack_iff M Γ s _ C1 C2 hp hq, hpad]
          exact algSub_fireSlot0_iff Γ' _ (.tvar 2) (.tvar 1) (.tvar 0)
        · intro d hd
          obtain ⟨d₁, hlt₁, h1⟩ := callRHS_unpack_algSubD hp hq hd
          rw [hpad] at h1
          obtain ⟨d₂, hlt₂, h2⟩ := algSubD_fireSlot0_inv h1
          exact ⟨d₂, Nat.lt_trans hlt₂ hlt₁, h2⟩
    | decJump c qz qp =>
      cases c with
      | c0 =>
        cases hcz : cfg.c0 with
        | zero =>
          simp only [hcz, ↓reduceIte, Option.some.injEq] at hstep
          subst hstep
          rw [hcz] at h1c
          refine ⟨.tvar 2 :: Γ', 0, zeroTy, shift 1 0 (.tvar 0),
            representsProg_bind_copy hp2, .zero, representsCounter_cons _ h2c, ?_, ?_⟩
          · rw [callRHS_unpack_iff M Γ s _ C1 C2 hp hq, hpad]
            rw [encodeInstrBody, algSub_fireSlot1_iff]
            exact (algSub_counter_zero_iff (A := .tvar 2) h1c).trans
              (algSub_zero_decTest0_iff m Γ' (.tvar 2) (.tvar 0) _ _)
          · intro d hd
            obtain ⟨d₁, hlt₁, h1⟩ := callRHS_unpack_algSubD hp hq hd
            rw [hpad] at h1
            obtain ⟨d₂, hlt₂, h2⟩ := algSubD_fireSlot1_inv h1
            obtain ⟨d₃, hle₃, h3⟩ := algSubD_counter_zero h1c h2
            obtain ⟨d₄, hlt₄, h4⟩ := algSubD_zero_decTest0_inv h3
            exact ⟨d₄, by omega, h4⟩
        | succ n =>
          simp only [hcz, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Option.some.injEq] at hstep
          subst hstep
          rw [hcz] at h1c
          obtain ⟨T_prev, hprev, hiff_succ, hD_succ⟩ := algSub_counter_succ_exists (A := .tvar 2)
            (B := .arr (neg (callRHS m (.tvar 0) (clampPc m qz) zeroTy (shift 1 0 (.tvar 0))))
              (.arr (.all .top (neg (callRHS m (.tvar 1) (clampPc m qp) (.tvar 0) (shift 2 0 (.tvar 0))))) .top)) h1c
          have hp_next : RepresentsProg M (shift 1 0 T_prev :: .tvar 2 :: Γ') 1 :=
            representsProg_cons _ (representsProg_bind_copy hp2)
          have h1_next : RepresentsCounter (shift 1 0 T_prev :: .tvar 2 :: Γ') (.tvar 0) n :=
            representsCounter_bind_zero (representsCounter_cons _ hprev)
          have h2_next : RepresentsCounter (shift 1 0 T_prev :: .tvar 2 :: Γ') (shift 2 0 (.tvar 0)) cfg.c1 := by
            have ha := representsCounter_cons (.tvar 2) h2c
            simpa [shift_shift_zero] using representsCounter_cons (shift 1 0 T_prev) ha
          refine ⟨shift 1 0 T_prev :: .tvar 2 :: Γ', 1, .tvar 0, shift 2 0 (.tvar 0),
            hp_next, h1_next, h2_next, ?_, ?_⟩
          · rw [callRHS_unpack_iff M Γ s _ C1 C2 hp hq, hpad]
            rw [encodeInstrBody, algSub_fireSlot1_iff]
            exact hiff_succ.trans (algSub_succ_decTest0_iff m Γ' T_prev (.tvar 2) (.tvar 0) _ _)
          · intro d hd
            obtain ⟨d₁, hlt₁, h1⟩ := callRHS_unpack_algSubD hp hq hd
            rw [hpad] at h1
            obtain ⟨d₂, hlt₂, h2⟩ := algSubD_fireSlot1_inv h1
            obtain ⟨d₃, hle₃, h3⟩ := hD_succ d₂ h2
            obtain ⟨d₄, hlt₄, h4⟩ := algSubD_succ_decTest0_inv h3
            exact ⟨d₄, by omega, h4⟩
      | c1 =>
        cases hcz : cfg.c1 with
        | zero =>
          simp only [hcz, ↓reduceIte, Option.some.injEq] at hstep
          subst hstep
          rw [hcz] at h2c
          refine ⟨.tvar 2 :: Γ', 0, shift 1 0 (.tvar 1), zeroTy,
            representsProg_bind_copy hp2, representsCounter_cons _ h1c, .zero, ?_, ?_⟩
          · rw [callRHS_unpack_iff M Γ s _ C1 C2 hp hq, hpad]
            rw [encodeInstrBody, algSub_fireSlot2_iff]
            exact (algSub_counter_zero_iff (A := .tvar 2) h2c).trans
              (algSub_zero_decTest1_iff m Γ' (.tvar 2) (.tvar 1) _ _)
          · intro d hd
            obtain ⟨d₁, hlt₁, h1⟩ := callRHS_unpack_algSubD hp hq hd
            rw [hpad] at h1
            obtain ⟨d₂, hlt₂, h2⟩ := algSubD_fireSlot2_inv h1
            obtain ⟨d₃, hle₃, h3⟩ := algSubD_counter_zero h2c h2
            obtain ⟨d₄, hlt₄, h4⟩ := algSubD_zero_decTest1_inv h3
            exact ⟨d₄, by omega, h4⟩
        | succ n =>
          simp only [hcz, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Option.some.injEq] at hstep
          subst hstep
          rw [hcz] at h2c
          obtain ⟨T_prev, hprev, hiff_succ, hD_succ⟩ := algSub_counter_succ_exists (A := .tvar 2)
            (B := .arr (neg (callRHS m (.tvar 0) (clampPc m qz) (shift 1 0 (.tvar 1)) zeroTy))
              (.arr (.all .top (neg (callRHS m (.tvar 1) (clampPc m qp) (shift 2 0 (.tvar 1)) (.tvar 0)))) .top)) h2c
          have hp_next : RepresentsProg M (shift 1 0 T_prev :: .tvar 2 :: Γ') 1 :=
            representsProg_cons _ (representsProg_bind_copy hp2)
          have h1_next : RepresentsCounter (shift 1 0 T_prev :: .tvar 2 :: Γ') (shift 2 0 (.tvar 1)) cfg.c0 := by
            have ha := representsCounter_cons (.tvar 2) h1c
            simpa [shift_shift_zero] using representsCounter_cons (shift 1 0 T_prev) ha
          have h2_next : RepresentsCounter (shift 1 0 T_prev :: .tvar 2 :: Γ') (.tvar 0) n :=
            representsCounter_bind_zero (representsCounter_cons _ hprev)
          refine ⟨shift 1 0 T_prev :: .tvar 2 :: Γ', 1, shift 2 0 (.tvar 1), .tvar 0,
            hp_next, h1_next, h2_next, ?_, ?_⟩
          · rw [callRHS_unpack_iff M Γ s _ C1 C2 hp hq, hpad]
            rw [encodeInstrBody, algSub_fireSlot2_iff]
            exact hiff_succ.trans (algSub_succ_decTest1_iff m Γ' T_prev (.tvar 2) (.tvar 1) _ _)
          · intro d hd
            obtain ⟨d₁, hlt₁, h1⟩ := callRHS_unpack_algSubD hp hq hd
            rw [hpad] at h1
            obtain ⟨d₂, hlt₂, h2⟩ := algSubD_fireSlot2_inv h1
            obtain ⟨d₃, hle₃, h3⟩ := hD_succ d₂ h2
            obtain ⟨d₄, hlt₄, h4⟩ := algSubD_succ_decTest1_inv h3
            exact ⟨d₄, by omega, h4⟩

end PNP.Pierce94TwoCounterEncodingCore
