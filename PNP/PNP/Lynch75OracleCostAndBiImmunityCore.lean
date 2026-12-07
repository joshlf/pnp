/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lynch (1975): Clocked Oracle Word Machines, `DTIME` Cores, and Bi-Immunity

This module establishes the concrete computational foundation for Nancy A. Lynch (1975),
*"On Reducibility to Complex or Sparse Sets"*, *Journal of the ACM* **22**(3):341–345
(`doi:10.1145/321892.321895`), and the Balcázar–Schöning (1985) equivalence between
whole-domain complexity cores and resource-bounded bi-immunity.

## Contents

1. **Binary Words, Length Enumerations & Canonical Ordering (`wordsOfLen`, `wordsUpTo`,
   `wordToNat`, `natToWord`):**
   Choice-free finite enumerations of `{0,1}^n` (`wordsOfLen n`, length `2^n`) and
   `{0,1}^{≤ n}` (`wordsUpTo n`, length `2^(n+1) - 1`), together with the length-monotone
   bijection `wordToNat : Word ≃ ℕ` and exact finite/infinite length-ceiling characterizations.
2. **Concrete Clocked Oracle Word Machines (`OracleWordProg`, `stepCost`, `evalOracleProg`):**
   A finite-instruction deterministic oracle machine over `Word := List Bool` with explicit
   per-instruction step cost `stepCost` charging `1 + |w|` for word-length operations and
   oracle queries, plus exact query-count, query-length, budget-monotonicity, and
   oracle-agreement invariance theorems. Programs are enumerated by a concrete total decoder
   `decodeProg : ℕ → OracleWordProg` whose surjectivity (`decodeProg_encodeProg`) makes every
   oracle-free program appear at an explicit finite code index.
3. **Time-Bounded Complexity Classes & Reducibilities (`InDTIME_O`, `InDTIME`, `InPRel`, `InP`,
   `PolyTimeFn`, `ManyOneReduces`, `KTTReduces`, `BoundedTTReduces`, `TwoTTXorReduces`):**
   Concrete time-bounded decision classes and polynomial-time reductions directly over
   `OracleWordProg` (with explicit closure of `InDTIME` / `InP` under complement, finite
   modifications, intersection, and prefix-shifted projections, and `InP` closure under
   `ManyOneReduces`).
4. **Lynch's `DTIME(f)` Complexity Cores, `a.e.` Difficulty, and Bi-Immunity (`IsDTIMECore`,
   `IsPCore`, `IsDTIMEHardAE`, `IsWholeDomainCore`, `IsBiImmuneDTIME`, `IsPBiImmune`):**
   - Proves the exact equivalence **`isWholeDomainCore_iff_isBiImmuneDTIME`**: a language `L`
     has the entire domain `Σ*` as a `DTIME(f)`-complexity core (every `DTIME(f)` partial/clocked
     machine agrees with `L` on only finitely many inputs) if and only if `L` is
     `DTIME(f)`-bi-immune (`Infinite {x | L x = true}`, `Infinite {x | L x = false}`, and every
     `S ∈ DTIME(f)` contained in `L` or `Lᶜ` is finite), together with the polynomial-time
     corollary **`isWholeDomainPCore_iff_isPBiImmune`**.
   - Proves **`isBiImmuneDTIME_implies_isDTIMECore`**: every `f`-bi-immune language has every
     infinite set `C` (in particular `Set.univ`) as a `DTIME(f)` complexity core.
5. **Sparse & Tally Languages (`IsSparse`, `IsTally`, `isTally_implies_isSparse`):**
   Exact polynomial census sparsity over `wordsUpTo n`, duplicate-free census bounds, and the
   linear-census inclusion `IsTally S → IsSparse S`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Lynch75

/-! ## Section 1: Binary Words and Choice-Free Length Enumerations -/

/-- Binary word over `{false, true}` (`0` = `false`, `1` = `true`). -/
abbrev Word := List Bool

/-- A binary language represented by its characteristic Boolean predicate `Word → Bool`. -/
abbrev Lang := Word → Bool

/-- Pointwise complement of a language `L`. -/
def complLang (L : Lang) : Lang := fun x => !L x

/-- Pointwise XOR of two languages `L₁` and `L₂`. -/
def xorLang (L₁ L₂ : Lang) : Lang := fun x => xor (L₁ x) (L₂ x)

/-- All binary words of exact length `n`, generated without duplicates. -/
def wordsOfLen : ℕ → List Word
  | 0 => [[]]
  | n + 1 => (wordsOfLen n).map (false :: ·) ++ (wordsOfLen n).map (true :: ·)

/-- All binary words of length at most `n`. -/
def wordsUpTo : ℕ → List Word
  | 0 => [[]]
  | n + 1 => wordsUpTo n ++ wordsOfLen (n + 1)

/-- Exact count: `wordsOfLen n` has `2 ^ n` elements. -/
@[simp] theorem wordsOfLen_length (n : ℕ) : (wordsOfLen n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [wordsOfLen, List.length_append, List.length_map, ih, Nat.pow_succ]
      omega

/-- Exact membership: `w ∈ wordsOfLen n ↔ w.length = n`. -/
theorem mem_wordsOfLen_iff (n : ℕ) (w : Word) : w ∈ wordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
      simp only [wordsOfLen, List.mem_singleton, List.length_eq_zero_iff]
  | succ n ih =>
      simp only [wordsOfLen, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
        · simp [(ih u).mp hu]
        · simp [(ih u).mp hu]
      · intro hlen
        cases w with
        | nil => simp at hlen
        | cons b u =>
            have hu : u.length = n := by simpa using hlen
            cases b
            · exact Or.inl ⟨u, (ih u).mpr hu, rfl⟩
            · exact Or.inr ⟨u, (ih u).mpr hu, rfl⟩

/-- `wordsOfLen n` is duplicate-free. -/
theorem wordsOfLen_nodup (n : ℕ) : (wordsOfLen n).Nodup := by
  induction n with
  | zero => simp [wordsOfLen]
  | succ n ih =>
      simp only [wordsOfLen, List.nodup_append]
      refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
        ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
      intro u hu v hv heq
      simp only [List.mem_map] at hu hv
      obtain ⟨_, _, rfl⟩ := hu
      obtain ⟨_, _, rfl⟩ := hv
      cases heq

/-- Exact membership: `w ∈ wordsUpTo n ↔ w.length ≤ n`. -/
theorem mem_wordsUpTo_iff (n : ℕ) (w : Word) : w ∈ wordsUpTo n ↔ w.length ≤ n := by
  induction n with
  | zero =>
      simp only [wordsUpTo, List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
  | succ n ih =>
      simp only [wordsUpTo, List.mem_append, ih, mem_wordsOfLen_iff]
      omega

/-- `wordsUpTo n` is duplicate-free. -/
theorem wordsUpTo_nodup (n : ℕ) : (wordsUpTo n).Nodup := by
  induction n with
  | zero => simp [wordsUpTo]
  | succ n ih =>
      simp only [wordsUpTo, List.nodup_append]
      refine ⟨ih, wordsOfLen_nodup (n + 1), ?_⟩
      intro u hu v hv heq
      subst heq
      have h1 := (mem_wordsUpTo_iff n u).mp hu
      have h2 := (mem_wordsOfLen_iff (n + 1) u).mp hv
      omega

/-- Exact count of `wordsUpTo n`: `(wordsUpTo n).length = 2 ^ (n + 1) - 1`. -/
theorem wordsUpTo_length (n : ℕ) : (wordsUpTo n).length = 2 ^ (n + 1) - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
      simp only [wordsUpTo, List.length_append, wordsOfLen_length, ih, Nat.pow_succ]
      omega

/-- Strict exponential upper bound `(wordsUpTo n).length < 2 ^ (n + 1)`. -/
theorem wordsUpTo_length_lt (n : ℕ) : (wordsUpTo n).length < 2 ^ (n + 1) := by
  rw [wordsUpTo_length]
  have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  omega

/-- LSB-first natural value of a binary word. -/
def bitsToNat : Word → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- Decode `n` into a binary word of exact length `len` (LSB-first). -/
def natToBits : ℕ → ℕ → Word
  | 0, _ => []
  | len + 1, n => (n % 2 == 1) :: natToBits len (n / 2)

/-- `natToBits len n` always has length `len`. -/
@[simp] theorem natToBits_length (len n : ℕ) : (natToBits len n).length = len := by
  induction len generalizing n with
  | zero => rfl
  | succ len ih => simp [natToBits, ih]

/-- `bitsToNat w` is strictly less than `2 ^ w.length`. -/
theorem bitsToNat_lt (w : Word) : bitsToNat w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b bs ih =>
      simp only [bitsToNat, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- `natToBits` is a left inverse to `bitsToNat` at exact length `w.length`. -/
@[simp] theorem natToBits_bitsToNat (w : Word) : natToBits w.length (bitsToNat w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      cases b
      · simp only [bitsToNat, List.length_cons, natToBits, Bool.false_eq_true, ↓reduceIte,
          Nat.zero_add]
        have hmod : (2 * bitsToNat bs) % 2 = 0 := by omega
        have hdiv : (2 * bitsToNat bs) / 2 = bitsToNat bs := by omega
        simp [hmod, hdiv, ih]
      · simp only [bitsToNat, List.length_cons, natToBits, ↓reduceIte]
        have hmod : (1 + 2 * bitsToNat bs) % 2 = 1 := by omega
        have hdiv : (1 + 2 * bitsToNat bs) / 2 = bitsToNat bs := by omega
        simp [hmod, hdiv, ih]

/-- Length-ordered bijection `wordToNat : Word → ℕ` given by `(2 ^ |w| - 1) + bitsToNat w`. -/
def wordToNat (w : Word) : ℕ := (2 ^ w.length - 1) + bitsToNat w

/-- Helper decoding a natural number into its length-ordered binary word. -/
def natToWordAux : ℕ → ℕ → ℕ → Word
  | 0, _, _ => []
  | fuel + 1, len, rem =>
      if rem < 2 ^ len then natToBits len rem
      else natToWordAux fuel (len + 1) (rem - 2 ^ len)

/-- Inverse of `wordToNat`: maps every natural number `m` to a unique binary word. -/
def natToWord (m : ℕ) : Word := natToWordAux (m + 1) 0 m

private theorem natToWordAux_spec (len rem fuel : ℕ) (hfuel : rem < fuel) :
    wordToNat (natToWordAux fuel len rem) = (2 ^ len - 1) + rem := by
  induction fuel generalizing len rem with
  | zero => omega
  | succ fuel ih =>
      unfold natToWordAux
      split_ifs with hlt
      · have hbits : bitsToNat (natToBits len rem) = rem := by
          clear ih hfuel
          induction len generalizing rem with
          | zero =>
              simp only [Nat.pow_zero] at hlt
              simp [natToBits, bitsToNat]; omega
          | succ len ih2 =>
              simp only [natToBits, bitsToNat]
              have hdiv : rem / 2 < 2 ^ len := by
                rw [Nat.pow_succ] at hlt; omega
              rw [ih2 (rem / 2) hdiv]
              rcases Nat.mod_two_eq_zero_or_one rem with h | h <;> simp [h] <;> omega
        simp [wordToNat, hbits]
      · have hpos : 1 ≤ 2 ^ len := Nat.one_le_two_pow
        have hlt' : rem - 2 ^ len < fuel := by omega
        rw [ih (len + 1) (rem - 2 ^ len) hlt', Nat.pow_succ]
        omega

/-- `wordToNat` is a right inverse to `natToWord`: `wordToNat (natToWord m) = m`. -/
@[simp] theorem wordToNat_natToWord (m : ℕ) : wordToNat (natToWord m) = m := by
  have h := natToWordAux_spec 0 m (m + 1) (Nat.lt_succ_self m)
  simpa [natToWord] using h

/-- `wordToNat` is injective on `Word`. -/
theorem wordToNat_injective : Function.Injective wordToNat := by
  intro u v huv
  have hlen : u.length = v.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := bitsToNat_lt u
      have h2 : 2 ^ (u.length + 1) ≤ 2 ^ v.length := Nat.pow_le_pow_right (by decide) hlt
      have hpos1 : 1 ≤ 2 ^ u.length := Nat.one_le_two_pow
      have hpos2 : 1 ≤ 2 ^ v.length := Nat.one_le_two_pow
      rw [Nat.pow_succ] at h2
      unfold wordToNat at huv
      omega
    · have h1 := bitsToNat_lt v
      have h2 : 2 ^ (v.length + 1) ≤ 2 ^ u.length := Nat.pow_le_pow_right (by decide) hgt
      have hpos1 : 1 ≤ 2 ^ u.length := Nat.one_le_two_pow
      have hpos2 : 1 ≤ 2 ^ v.length := Nat.one_le_two_pow
      rw [Nat.pow_succ] at h2
      unfold wordToNat at huv
      omega
  have hbits : bitsToNat u = bitsToNat v := by
    unfold wordToNat at huv
    rw [hlen] at huv
    omega
  have h1 := natToBits_bitsToNat u
  have h2 := natToBits_bitsToNat v
  rw [hlen, hbits] at h1
  exact h1.symm.trans h2

/-- `natToWord` is a left inverse to `wordToNat`. -/
@[simp] theorem natToWord_wordToNat (w : Word) : natToWord (wordToNat w) = w :=
  wordToNat_injective (wordToNat_natToWord (wordToNat w))

/-- Length monotonicity of `wordToNat`: strictly shorter words have strictly smaller codes. -/
theorem wordToNat_lt_of_length_lt {u v : Word} (h : u.length < v.length) :
    wordToNat u < wordToNat v := by
  have hu := bitsToNat_lt u
  have hpow : 2 ^ (u.length + 1) ≤ 2 ^ v.length := Nat.pow_le_pow_right (by decide) h
  have h1 : 1 ≤ 2 ^ u.length := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ v.length := Nat.one_le_two_pow
  rw [Nat.pow_succ] at hpow
  unfold wordToNat
  omega

/-- Every word of length `≤ n` has `wordToNat w < 2 ^ (n + 1) - 1`. -/
theorem wordToNat_lt_of_length_le {w : Word} {n : ℕ} (h : w.length ≤ n) :
    wordToNat w < 2 ^ (n + 1) - 1 := by
  have hw := bitsToNat_lt w
  have hpow : 2 ^ (w.length + 1) ≤ 2 ^ (n + 1) :=
    Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ h)
  have h1 : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
  rw [Nat.pow_succ] at hpow
  unfold wordToNat
  omega

/-- Every word `w` with `wordToNat w ≥ 2 ^ n - 1` has length at least `n`. -/
theorem length_ge_of_wordToNat_ge {w : Word} {n : ℕ} (h : 2 ^ n - 1 ≤ wordToNat w) :
    n ≤ w.length := by
  by_contra hlt
  have hle : w.length + 1 ≤ n := by omega
  have hbound : wordToNat w < 2 ^ (w.length + 1) - 1 := wordToNat_lt_of_length_le (Nat.le_refl _)
  have hpow : 2 ^ (w.length + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hle
  omega

/-- Maximum length of a list of binary words. -/
def maxWordLen : List Word → ℕ
  | [] => 0
  | w :: ws => max w.length (maxWordLen ws)

private theorem length_le_maxWordLen {w : Word} {ws : List Word} (hw : w ∈ ws) :
    w.length ≤ maxWordLen ws := by
  induction ws with
  | nil => cases hw
  | cons u us ih =>
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hmem
      · exact Nat.le_max_left _ _
      · exact le_trans (ih hmem) (Nat.le_max_right _ _)

/-- Every finite set of binary words has a strict length ceiling (and conversely). -/
theorem set_finite_iff_exists_length_bound (S : Set Word) :
    S.Finite ↔ ∃ N : ℕ, ∀ w ∈ S, w.length < N := by
  constructor
  · intro hfin
    obtain ⟨L, hL⟩ := hfin.exists_finset_coe
    refine ⟨maxWordLen L.toList + 1, fun w hw => ?_⟩
    have hwL : w ∈ L.toList := Finset.mem_toList.mpr (by rwa [← hL] at hw)
    exact Nat.lt_succ_of_le (length_le_maxWordLen hwL)
  · rintro ⟨N, hN⟩
    have hsub : S ⊆ {w | w ∈ wordsUpTo N} := fun w hw =>
      (mem_wordsUpTo_iff N w).mpr (Nat.le_of_lt (hN w hw))
    exact (List.finite_toSet (wordsUpTo N)).subset hsub

/-- Every infinite set of binary words contains words of arbitrarily large length. -/
theorem set_infinite_iff_forall_exists_ge (S : Set Word) :
    S.Infinite ↔ ∀ N : ℕ, ∃ w ∈ S, N ≤ w.length := by
  rw [Set.Infinite, set_finite_iff_exists_length_bound]
  push Not
  rfl

/-- Equivalent `wordToNat` threshold characterization of `S.Finite`. -/
theorem set_finite_iff_exists_code_bound (S : Set Word) :
    S.Finite ↔ ∃ M : ℕ, ∀ w ∈ S, wordToNat w < M := by
  rw [set_finite_iff_exists_length_bound]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨2 ^ (N + 1) - 1, fun w hw => wordToNat_lt_of_length_le (Nat.le_of_lt (hN w hw))⟩
  · rintro ⟨M, hM⟩
    refine ⟨M + 1, fun w hw => ?_⟩
    have hlt := hM w hw
    have hpow : M + 1 ≤ 2 ^ (M + 1) - 1 := by
      clear hM hlt w hw S
      induction M with
      | zero => decide
      | succ m ih =>
          rw [Nat.pow_succ]
          have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
          omega
    by_contra hge
    have hge' : M + 1 ≤ w.length := by omega
    have hcode : 2 ^ (M + 1) - 1 ≤ wordToNat w := by
      unfold wordToNat
      have hp : 2 ^ (M + 1) ≤ 2 ^ w.length := Nat.pow_le_pow_right (by decide) hge'
      omega
    omega

/-! ## Section 2: Concrete Clocked Deterministic Oracle Word Machines -/

/-- Instruction set for a concrete deterministic clocked oracle word machine `OracleWordProg`.
The machine has:
- a control counter `pc : ℕ`,
- a finite array of binary word registers `regs : List Word` (initialized to `[x]`), and
- a Boolean flag register `flag : Bool` (initialized to `false`).

Each instruction has an explicit positive step cost `stepCost` charging `1 + |w|` for word
operations and oracle queries, ensuring a machine running in time `t(|x|)` can neither issue
more than `t(|x|)` queries nor query any string longer than `t(|x|)`. -/
inductive WordInstr : Type where
  -- Halt and output constant Boolean `b`.
  | haltConst (b : Bool)
  -- Halt and output the current Boolean `flag`.
  | haltFlag
  -- Copy register `src` into register `dst`, then jump to `next`.
  | copyReg (src dst next : ℕ)
  -- Prepend bit `b` onto register `dst`, then jump to `next`.
  | pushBit (dst : ℕ) (b : Bool) (next : ℕ)
  -- Pop the head bit of register `src`: jump to `onEmpty`, `onFalse`, or `onTrue`.
  | popBranch (src onEmpty onFalse onTrue : ℕ)
  -- Append register `src` onto the end of register `dst`, then jump to `next`.
  | appendReg (dst src next : ℕ)
  -- Clear register `dst` to `[]`, then jump to `next`.
  | clearReg (dst next : ℕ)
  -- Compare registers `r₁` and `r₂` for equality; jump to `onEq` or `onNe`.
  | eqBranch (r₁ r₂ onEq onNe : ℕ)
  -- Query oracle `O` on register `qreg`; set `flag := O (reg qreg)` and branch.
  | queryOracle (qreg onFalse onTrue : ℕ)
  -- XOR `flag` with `b`, then jump to `next`.
  | xorFlag (b : Bool) (next : ℕ)
  -- Branch on `flag` to `onFalse` or `onTrue`.
  | branchFlag (onFalse onTrue : ℕ)
  -- Set `flag := b` and jump to `next`.
  | setFlag (b : Bool) (next : ℕ)
  -- Reverse register `dst` in place, then jump to `next`.
  | revReg (dst next : ℕ)
  deriving DecidableEq, Repr

/-- A concrete deterministic oracle word program is a finite list of `WordInstr` instructions. -/
abbrev OracleWordProg := List WordInstr

/-- Machine configuration recording registers, step cost, query count, max query length, and log. -/
structure OracleWordState where
  -- Current instruction pointer.
  pc : ℕ
  -- Word register array (`regs[0]` starts as input `x`).
  regs : List Word
  -- Boolean scratch/accumulator flag.
  flag : Bool
  -- Cumulative step cost charged so far.
  stepsUsed : ℕ
  -- Number of oracle queries executed so far.
  queriesIssued : ℕ
  -- Maximum length of any oracle query issued so far.
  maxQueryLen : ℕ
  -- Chronological list of oracle queries issued so far.
  queryLog : List Word
  deriving DecidableEq, Repr

/-- Safe register lookup defaulting to `[]`. -/
def getReg (regs : List Word) (i : ℕ) : Word := regs.getD i []

/-- Safe register update extending the register file with `[]` if `i ≥ regs.length`. -/
def setReg (regs : List Word) (i : ℕ) (w : Word) : List Word :=
  if i < regs.length then regs.set i w
  else regs ++ List.replicate (i - regs.length) [] ++ [w]

/-- Reading back index `i` after `setReg regs i w` returns `w`. -/
theorem getReg_setReg_self (regs : List Word) (i : ℕ) (w : Word) :
    getReg (setReg regs i w) i = w := by
  unfold getReg setReg
  split_ifs with hlt
  · simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hlt]
  · simp only [List.getD_eq_getElem?_getD, List.append_assoc]
    rw [List.getElem?_append_right (by omega)]
    rw [List.getElem?_append_right (by simp)]
    simp

/-- Reading back index `j ≠ i` after `setReg regs i w` returns `getReg regs j`. -/
theorem getReg_setReg_ne (regs : List Word) {i j : ℕ} (hne : j ≠ i) (w : Word) :
    getReg (setReg regs i w) j = getReg regs j := by
  unfold getReg setReg
  split_ifs with hlt
  · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]
  · simp only [List.getD_eq_getElem?_getD]
    by_cases hj : j < regs.length
    · rw [List.append_assoc, List.getElem?_append_left hj]
    · have hnone : regs[j]? = none := List.getElem?_eq_none (by omega)
      rw [hnone]
      by_cases hji : j < i
      · rw [List.getElem?_append_left (by simp; omega)]
        rw [List.getElem?_append_right (by omega)]
        simp [List.getElem?_replicate, show j - regs.length < i - regs.length by omega]
      · have hlen : (regs ++ List.replicate (i - regs.length) [] ++ [w]).length ≤ j := by
          simp; omega
        rw [List.getElem?_eq_none hlen]

/-- Explicit positive per-instruction step cost charging `1 + |w|` for word-length operations
and oracle queries so every query string is paid for linearly in its bit-length. -/
def stepCost (regs : List Word) : WordInstr → ℕ
  | .haltConst _ => 1
  | .haltFlag => 1
  | .copyReg src _ _ => 1 + (getReg regs src).length
  | .pushBit _ _ _ => 1
  | .popBranch _ _ _ _ => 1
  | .appendReg dst src _ => 1 + (getReg regs dst).length + (getReg regs src).length
  | .clearReg _ _ => 1
  | .eqBranch r₁ r₂ _ _ => 1 + (getReg regs r₁).length + (getReg regs r₂).length
  | .queryOracle qreg _ _ => 1 + (getReg regs qreg).length
  | .xorFlag _ _ => 1
  | .branchFlag _ _ => 1
  | .setFlag _ _ => 1
  | .revReg dst _ => 1 + (getReg regs dst).length

/-- Every instruction has strictly positive step cost `≥ 1`. -/
theorem stepCost_pos (regs : List Word) (ins : WordInstr) : 1 ≤ stepCost regs ins := by
  cases ins <;> simp [stepCost] <;> omega

/-- `max 1 (stepCost regs ins) = stepCost regs ins`. -/
@[simp] theorem max_one_stepCost (regs : List Word) (ins : WordInstr) :
    max 1 (stepCost regs ins) = stepCost regs ins :=
  Nat.max_eq_right (stepCost_pos regs ins)

/-- Result of executing a single clocked step of `prog` with oracle `O`. -/
inductive StepOutcome where
  -- Program halted cleanly with Boolean output `b` and final state `st`.
  | halted (b : Bool) (st : OracleWordState)
  -- Program stepped to successor state `st` within the step budget.
  | stepped (st : OracleWordState)
  -- Step budget exhausted before completing the instruction.
  | outOfTime (st : OracleWordState)
  deriving DecidableEq, Repr

/-- Execute one instruction of `prog` under oracle `O` with remaining step budget `budget`. -/
def stepOracleProg (prog : OracleWordProg) (O : Lang) (budget : ℕ)
    (st : OracleWordState) : StepOutcome :=
  match prog[st.pc]? with
  | none => .halted false st
  | some ins =>
      let cost := stepCost st.regs ins
      if budget < cost then
        .outOfTime st
      else
        let used' := st.stepsUsed + cost
        match ins with
        | .haltConst b =>
            .halted b { st with stepsUsed := used' }
        | .haltFlag =>
            .halted st.flag { st with stepsUsed := used' }
        | .copyReg src dst next =>
            .stepped { st with
              pc := next
              regs := setReg st.regs dst (getReg st.regs src)
              stepsUsed := used' }
        | .pushBit dst b next =>
            .stepped { st with
              pc := next
              regs := setReg st.regs dst (b :: getReg st.regs dst)
              stepsUsed := used' }
        | .popBranch src onEmpty onFalse onTrue =>
            match getReg st.regs src with
            | [] => .stepped { st with pc := onEmpty, stepsUsed := used' }
            | false :: tl =>
                .stepped { st with
                  pc := onFalse
                  regs := setReg st.regs src tl
                  stepsUsed := used' }
            | true :: tl =>
                .stepped { st with
                  pc := onTrue
                  regs := setReg st.regs src tl
                  stepsUsed := used' }
        | .appendReg dst src next =>
            .stepped { st with
              pc := next
              regs := setReg st.regs dst (getReg st.regs dst ++ getReg st.regs src)
              stepsUsed := used' }
        | .clearReg dst next =>
            .stepped { st with
              pc := next
              regs := setReg st.regs dst []
              stepsUsed := used' }
        | .eqBranch r₁ r₂ onEq onNe =>
            let next := if getReg st.regs r₁ == getReg st.regs r₂ then onEq else onNe
            .stepped { st with pc := next, stepsUsed := used' }
        | .queryOracle qreg onFalse onTrue =>
            let q := getReg st.regs qreg
            let ans := O q
            .stepped { st with
              pc := if ans then onTrue else onFalse
              flag := ans
              stepsUsed := used'
              queriesIssued := st.queriesIssued + 1
              maxQueryLen := max st.maxQueryLen q.length
              queryLog := st.queryLog ++ [q] }
        | .xorFlag b next =>
            .stepped { st with pc := next, flag := xor st.flag b, stepsUsed := used' }
        | .branchFlag onFalse onTrue =>
            .stepped { st with pc := if st.flag then onTrue else onFalse, stepsUsed := used' }
        | .setFlag b next =>
            .stepped { st with pc := next, flag := b, stepsUsed := used' }
        | .revReg dst next =>
            .stepped { st with
              pc := next
              regs := setReg st.regs dst (getReg st.regs dst).reverse
              stepsUsed := used' }

/-- Initial configuration for input word `x`: `pc = 0`, `regs = [x]`, `flag = false`. -/
def initState (x : Word) : OracleWordState :=
  { pc := 0
    regs := [x]
    flag := false
    stepsUsed := 0
    queriesIssued := 0
    maxQueryLen := 0
    queryLog := [] }

/-- Outcome of running `prog` with oracle `O` on input `x` under total step budget `budget`. -/
structure RunResult where
  -- `some b` if `prog` halted cleanly within `budget` steps with output `b`; `none` on timeout.
  output : Option Bool
  -- Final machine state recording exact `stepsUsed`, `queriesIssued`, `maxQueryLen`, `queryLog`.
  finalState : OracleWordState
  deriving DecidableEq, Repr

/-- Clocked interpreter running `prog` from state `st` for at most `budget` step units. -/
def runOracleProgAux (prog : OracleWordProg) (O : Lang) :
    ℕ → OracleWordState → RunResult
  | 0, st =>
      match prog[st.pc]? with
      | none => ⟨some false, st⟩
      | some _ => ⟨none, st⟩
  | budget + 1, st =>
      match stepOracleProg prog O (budget + 1) st with
      | .halted b st' => ⟨some b, st'⟩
      | .outOfTime st' => ⟨none, st'⟩
      | .stepped st' =>
          let cost := match prog[st.pc]? with | some ins => stepCost st.regs ins | none => 1
          runOracleProgAux prog O (budget + 1 - max 1 cost) st'
termination_by budget => budget
decreasing_by
  omega

/-- Clean successor unfolding of `runOracleProgAux` without `max 1`. -/
theorem runOracleProgAux_succ (prog : OracleWordProg) (O : Lang) (b : ℕ) (st : OracleWordState) :
    runOracleProgAux prog O (b + 1) st =
      match stepOracleProg prog O (b + 1) st with
      | .halted out st' => ⟨some out, st'⟩
      | .outOfTime st' => ⟨none, st'⟩
      | .stepped st' =>
          let cost := match prog[st.pc]? with | some ins => stepCost st.regs ins | none => 1
          runOracleProgAux prog O (b + 1 - cost) st' := by
  rw [runOracleProgAux]
  cases hpc : prog[st.pc]? with
  | none =>
      cases hst : stepOracleProg prog O (b + 1) st <;> simp
  | some ins =>
      cases hst : stepOracleProg prog O (b + 1) st <;> simp [max_one_stepCost]

/-- Full clocked execution of `prog` with oracle `O` on input `x` and step budget `budget`. -/
def runOracleProg (prog : OracleWordProg) (O : Lang) (x : Word) (budget : ℕ) : RunResult :=
  runOracleProgAux prog O budget (initState x)

/-- Boolean option output of `prog` with oracle `O` on input `x` within `budget` steps. -/
def evalOracleProg (prog : OracleWordProg) (O : Lang) (x : Word) (budget : ℕ) : Option Bool :=
  (runOracleProg prog O x budget).output

/-- Number of oracle queries issued by `prog` on `(O, x, budget)`. -/
def queriesOracleProg (prog : OracleWordProg) (O : Lang) (x : Word) (budget : ℕ) : ℕ :=
  (runOracleProg prog O x budget).finalState.queriesIssued

/-- Maximum query length issued by `prog` on `(O, x, budget)`. -/
def maxQueryLenOracleProg (prog : OracleWordProg) (O : Lang) (x : Word) (budget : ℕ) : ℕ :=
  (runOracleProg prog O x budget).finalState.maxQueryLen

/-- Chronological oracle query transcript issued by `prog` on `(O, x, budget)`. -/
def queryLogOracleProg (prog : OracleWordProg) (O : Lang) (x : Word) (budget : ℕ) : List Word :=
  (runOracleProg prog O x budget).finalState.queryLog

/-- Empty oracle (`fun _ => false`) used for unrelativized deterministic computations. -/
def emptyOracle : Lang := fun _ => false

/-- Predicate asserting that `prog` contains no `.queryOracle` instructions. -/
def IsOracleFree (prog : OracleWordProg) : Prop :=
  ∀ ins ∈ prog, ∀ q f t, ins ≠ .queryOracle q f t

/-- Resource invariants maintained across `runOracleProgAux`. -/
theorem runOracleProgAux_invariants (prog : OracleWordProg) (O : Lang) (budget : ℕ)
    (st : OracleWordState)
    (hinv : st.queriesIssued = st.queryLog.length ∧
            ∀ q ∈ st.queryLog, q.length ≤ st.maxQueryLen) :
    let res := runOracleProgAux prog O budget st
    res.finalState.stepsUsed ≤ st.stepsUsed + budget ∧
    res.finalState.queriesIssued = res.finalState.queryLog.length ∧
    res.finalState.queriesIssued ≤ st.queriesIssued + budget ∧
    (∀ q ∈ res.finalState.queryLog, q.length ≤ res.finalState.maxQueryLen) ∧
    (res.finalState.maxQueryLen ≤ max st.maxQueryLen budget) := by
  induction budget using Nat.strong_induction_on generalizing st with
  | _ budget ih =>
      cases budget with
      | zero =>
          unfold runOracleProgAux
          cases hpc : prog[st.pc]? <;>
            exact ⟨by simp, hinv.1, by simp, hinv.2, Nat.le_max_left _ _⟩
      | succ b =>
          rw [runOracleProgAux_succ]
          cases hpc : prog[st.pc]? with
          | none =>
              simp only [stepOracleProg, hpc]
              exact ⟨by omega, hinv.1, by omega, hinv.2, Nat.le_max_left _ _⟩
          | some ins =>
              have hpos := stepCost_pos st.regs ins
              by_cases hlt : b + 1 < stepCost st.regs ins
              · simp only [stepOracleProg, hpc, hlt, ↓reduceIte]
                exact ⟨by omega, hinv.1, by omega, hinv.2, Nat.le_max_left _ _⟩
              · have hle : stepCost st.regs ins ≤ b + 1 := Nat.le_of_not_lt hlt
                have hrem_lt : b + 1 - stepCost st.regs ins < b + 1 := by omega
                have hnoq : ∀ (st' : OracleWordState),
                    st'.stepsUsed = st.stepsUsed + stepCost st.regs ins →
                    st'.queriesIssued = st.queriesIssued →
                    st'.maxQueryLen = st.maxQueryLen →
                    st'.queryLog = st.queryLog →
                    let res := runOracleProgAux prog O (b + 1 - stepCost st.regs ins) st'
                    res.finalState.stepsUsed ≤ st.stepsUsed + (b + 1) ∧
                    res.finalState.queriesIssued = res.finalState.queryLog.length ∧
                    res.finalState.queriesIssued ≤ st.queriesIssued + (b + 1) ∧
                    (∀ q ∈ res.finalState.queryLog, q.length ≤ res.finalState.maxQueryLen) ∧
                    res.finalState.maxQueryLen ≤ max st.maxQueryLen (b + 1) := by
                  intro st' hu hq hm hl
                  have hinv' : st'.queriesIssued = st'.queryLog.length ∧
                      ∀ q ∈ st'.queryLog, q.length ≤ st'.maxQueryLen := by
                    rw [hq, hm, hl]; exact hinv
                  have h := ih _ hrem_lt st' hinv'
                  rw [hu, hq, hm] at h
                  exact ⟨by omega, h.2.1, by omega, h.2.2.2.1,
                    le_trans h.2.2.2.2 (max_le_max_left _ (by omega))⟩
                cases ins with
                | haltConst _ | haltFlag =>
                    simp only [stepOracleProg, hpc, hlt, ↓reduceIte]
                    exact ⟨by omega, hinv.1, by omega, hinv.2, Nat.le_max_left _ _⟩
                | copyReg _ _ _ | pushBit _ _ _ | appendReg _ _ _ | clearReg _ _
                | eqBranch _ _ _ _ | xorFlag _ _ | branchFlag _ _ | setFlag _ _ | revReg _ _ =>
                    simp only [stepOracleProg, hpc, hlt, ↓reduceIte]
                    exact hnoq _ rfl rfl rfl rfl
                | popBranch src _ _ _ =>
                    simp only [stepOracleProg, hpc, hlt, ↓reduceIte]
                    cases getReg st.regs src with
                    | nil => exact hnoq _ rfl rfl rfl rfl
                    | cons bit _ => cases bit <;> exact hnoq _ rfl rfl rfl rfl
                | queryOracle qreg onF onT =>
                    simp only [stepOracleProg, hpc, hlt, ↓reduceIte]
                    let q := getReg st.regs qreg
                    have hq_le : q.length ≤ b := by
                      change 1 + q.length ≤ b + 1 at hle; omega
                    set st' : OracleWordState :=
                      { st with
                        pc := if O q then onT else onF
                        flag := O q
                        stepsUsed := st.stepsUsed + stepCost st.regs (.queryOracle qreg onF onT)
                        queriesIssued := st.queriesIssued + 1
                        maxQueryLen := max st.maxQueryLen q.length
                        queryLog := st.queryLog ++ [q] }
                    have hinv' : st'.queriesIssued = st'.queryLog.length ∧
                        ∀ u ∈ st'.queryLog, u.length ≤ st'.maxQueryLen := by
                      refine ⟨by simp [st', hinv.1], fun u hu => ?_⟩
                      simp only [st', List.mem_append, List.mem_singleton] at hu
                      rcases hu with hu | rfl
                      · exact le_trans (hinv.2 u hu) (Nat.le_max_left _ _)
                      · exact Nat.le_max_right _ _
                    have h := ih (b + 1 - stepCost st.regs (.queryOracle qreg onF onT)) hrem_lt st' hinv'
                    have hst'u : st'.stepsUsed = st.stepsUsed + stepCost st.regs (.queryOracle qreg onF onT) := rfl
                    have hst'q : st'.queriesIssued = st.queriesIssued + 1 := rfl
                    rw [hst'u, hst'q] at h
                    refine ⟨by omega, h.2.1, by omega, h.2.2.2.1, ?_⟩
                    have hmax : max st'.maxQueryLen (b + 1 - stepCost st.regs (.queryOracle qreg onF onT))
                        ≤ max st.maxQueryLen (b + 1) := by
                      simp only [st', max_le_iff]
                      exact ⟨⟨Nat.le_max_left _ _, le_trans (by omega) (Nat.le_max_right _ _)⟩,
                        le_trans (by omega) (Nat.le_max_right _ _)⟩
                    exact le_trans h.2.2.2.2 hmax

/-- Resource bounds for `runOracleProg`: within `budget` steps, `stepsUsed ≤ budget`,
`queriesIssued ≤ budget`, and every query issued has length `≤ budget`. -/
theorem runOracleProg_resource_bounds (prog : OracleWordProg) (O : Lang) (x : Word) (budget : ℕ) :
    (runOracleProg prog O x budget).finalState.stepsUsed ≤ budget ∧
    queriesOracleProg prog O x budget ≤ budget ∧
    maxQueryLenOracleProg prog O x budget ≤ budget ∧
    ∀ q ∈ queryLogOracleProg prog O x budget, q.length ≤ budget := by
  have h := runOracleProgAux_invariants prog O budget (initState x) ⟨rfl, fun _ hq => by cases hq⟩
  refine ⟨by simpa [runOracleProg, initState] using h.1,
    by simpa [queriesOracleProg, runOracleProg, initState] using h.2.2.1,
    by simpa [maxQueryLenOracleProg, runOracleProg, initState] using h.2.2.2.2,
    fun q hq => le_trans (h.2.2.2.1 q hq) (by simpa [initState] using h.2.2.2.2)⟩

/-- Monotonicity of halting outputs: if `prog` halts with `some b` within `budget₁` steps,
it halts with the exact same `some b` and final state within any larger budget `budget₂ ≥ budget₁`. -/
theorem runOracleProgAux_mono (prog : OracleWordProg) (O : Lang) :
    ∀ (budget₁ : ℕ) (st : OracleWordState) (budget₂ : ℕ) (b : Bool),
      budget₁ ≤ budget₂ →
      (runOracleProgAux prog O budget₁ st).output = some b →
      runOracleProgAux prog O budget₂ st = runOracleProgAux prog O budget₁ st := by
  intro budget₁
  induction budget₁ using Nat.strong_induction_on with
  | _ budget₁ ih =>
      intro st budget₂ b hle hout
      cases budget₁ with
      | zero =>
          unfold runOracleProgAux at hout ⊢
          cases hpc : prog[st.pc]? with
          | none =>
              cases budget₂ with
              | zero => simp [runOracleProgAux, hpc]
              | succ b₂ => simp [runOracleProgAux, stepOracleProg, hpc]
          | some ins =>
              simp [hpc] at hout
      | succ b₁ =>
          obtain ⟨b₂, rfl⟩ : ∃ b₂, budget₂ = b₂ + 1 := ⟨budget₂ - 1, by omega⟩
          simp only [runOracleProgAux_succ] at hout ⊢
          cases hpc : prog[st.pc]? with
          | none =>
              simp [stepOracleProg, hpc]
          | some ins =>
              have hpos := stepCost_pos st.regs ins
              by_cases hlt : b₁ + 1 < stepCost st.regs ins
              · simp [stepOracleProg, hpc, hlt] at hout
              · have hlt₂ : ¬ (b₂ + 1 < stepCost st.regs ins) := by omega
                have hrem_lt : b₁ + 1 - stepCost st.regs ins < b₁ + 1 := by omega
                have hrem_le : b₁ + 1 - stepCost st.regs ins ≤ b₂ + 1 - stepCost st.regs ins := by omega
                cases ins with
                | haltConst out =>
                    simp [stepOracleProg, hpc, hlt, hlt₂]
                | haltFlag =>
                    simp [stepOracleProg, hpc, hlt, hlt₂]
                | copyReg _ _ _ | pushBit _ _ _ | appendReg _ _ _
                | clearReg _ _ | eqBranch _ _ _ _ | queryOracle _ _ _
                | xorFlag _ _ | branchFlag _ _ | setFlag _ _ | revReg _ _ =>
                    simp only [stepOracleProg, hpc, hlt, hlt₂, ↓reduceIte] at hout ⊢
                    exact ih _ hrem_lt _ _ b hrem_le hout
                | popBranch src _ _ _ =>
                    simp only [stepOracleProg, hpc, hlt, hlt₂, ↓reduceIte] at hout ⊢
                    cases hget : getReg st.regs src with
                    | nil =>
                        simp only [hget] at hout ⊢
                        exact ih _ hrem_lt _ _ b hrem_le hout
                    | cons bit _ =>
                        simp only [hget] at hout ⊢
                        cases bit <;> exact ih _ hrem_lt _ _ b hrem_le hout

/-- Budget monotonicity for `evalOracleProg`. -/
theorem evalOracleProg_mono {prog : OracleWordProg} {O : Lang} {x : Word} {t₁ t₂ : ℕ} {b : Bool}
    (hle : t₁ ≤ t₂) (h : evalOracleProg prog O x t₁ = some b) :
    evalOracleProg prog O x t₂ = some b := by
  unfold evalOracleProg runOracleProg at h ⊢
  rw [runOracleProgAux_mono prog O t₁ (initState x) t₂ b hle h]
  exact h

private theorem runOracleProgAux_queryLog_sub (prog : OracleWordProg) (O : Lang) :
    ∀ (budget : ℕ) (st : OracleWordState) (q : Word),
      q ∈ st.queryLog → q ∈ (runOracleProgAux prog O budget st).finalState.queryLog := by
  intro budget
  induction budget using Nat.strong_induction_on with
  | _ budget ih =>
      intro st q hq
      cases budget with
      | zero =>
          unfold runOracleProgAux
          cases prog[st.pc]? <;> exact hq
      | succ b =>
          rw [runOracleProgAux_succ]
          cases hpc : prog[st.pc]? with
          | none => simp [stepOracleProg, hpc]; exact hq
          | some ins =>
              have hpos := stepCost_pos st.regs ins
              by_cases hlt : b + 1 < stepCost st.regs ins
              · simp [stepOracleProg, hpc, hlt]; exact hq
              · have hrem : b + 1 - stepCost st.regs ins < b + 1 := by omega
                cases ins with
                | haltConst _ | haltFlag =>
                    simp [stepOracleProg, hpc, hlt]; exact hq
                | copyReg _ _ _ | pushBit _ _ _ | appendReg _ _ _
                | clearReg _ _ | eqBranch _ _ _ _ | xorFlag _ _
                | branchFlag _ _ | setFlag _ _ | revReg _ _ =>
                    simp only [stepOracleProg, hpc, hlt, ↓reduceIte]
                    exact ih _ hrem _ q hq
                | popBranch src _ _ _ =>
                    simp only [stepOracleProg, hpc, hlt, ↓reduceIte]
                    cases getReg st.regs src with
                    | nil => exact ih _ hrem _ q hq
                    | cons bit _ => cases bit <;> exact ih _ hrem _ q hq
                | queryOracle qreg _ _ =>
                    simp only [stepOracleProg, hpc, hlt, ↓reduceIte]
                    exact ih _ hrem _ q (List.mem_append_left _ hq)

/-- Oracle-agreement invariance: if `O₁` and `O₂` agree on every word in the final query log
of `runOracleProgAux prog O₁ budget st`, then `runOracleProgAux prog O₂ budget st` returns
the exact same `RunResult`. -/
theorem runOracleProgAux_oracle_congr (prog : OracleWordProg) (O₁ O₂ : Lang) :
    ∀ (budget : ℕ) (st : OracleWordState),
      (∀ q ∈ (runOracleProgAux prog O₁ budget st).finalState.queryLog, O₁ q = O₂ q) →
      runOracleProgAux prog O₂ budget st = runOracleProgAux prog O₁ budget st := by
  intro budget
  induction budget using Nat.strong_induction_on with
  | _ budget ih =>
      intro st hcongr
      cases budget with
      | zero =>
          unfold runOracleProgAux
          cases prog[st.pc]? <;> rfl
      | succ b =>
          simp only [runOracleProgAux_succ]
          cases hpc : prog[st.pc]? with
          | none => simp [stepOracleProg, hpc]
          | some ins =>
              have hpos := stepCost_pos st.regs ins
              by_cases hlt : b + 1 < stepCost st.regs ins
              · simp [stepOracleProg, hpc, hlt]
              · have hrem : b + 1 - stepCost st.regs ins < b + 1 := by omega
                cases ins with
                | haltConst _ | haltFlag =>
                    simp [stepOracleProg, hpc, hlt]
                | copyReg _ _ _ | pushBit _ _ _ | appendReg _ _ _
                | clearReg _ _ | eqBranch _ _ _ _ | xorFlag _ _
                | branchFlag _ _ | setFlag _ _ | revReg _ _ =>
                    simp only [stepOracleProg, hpc, hlt, ↓reduceIte]
                    apply ih _ hrem
                    intro q hq
                    apply hcongr q
                    simpa only [runOracleProgAux_succ, stepOracleProg, hpc, hlt, ↓reduceIte] using hq
                | popBranch src _ _ _ =>
                    simp only [stepOracleProg, hpc, hlt, ↓reduceIte]
                    cases hget : getReg st.regs src with
                    | nil =>
                        apply ih _ hrem
                        intro q hq
                        apply hcongr q
                        simpa only [runOracleProgAux_succ, stepOracleProg, hpc, hlt, hget,
                          ↓reduceIte] using hq
                    | cons bit _ =>
                        cases bit <;>
                        · apply ih _ hrem
                          intro q hq
                          apply hcongr q
                          simpa only [runOracleProgAux_succ, stepOracleProg, hpc, hlt, hget,
                            ↓reduceIte] using hq
                | queryOracle qreg onF onT =>
                    simp only [stepOracleProg, hpc, hlt, ↓reduceIte]
                    let q0 := getReg st.regs qreg
                    let st₁ : OracleWordState :=
                      { st with
                        pc := if O₁ q0 then onT else onF
                        flag := O₁ q0
                        stepsUsed := st.stepsUsed + stepCost st.regs (.queryOracle qreg onF onT)
                        queriesIssued := st.queriesIssued + 1
                        maxQueryLen := max st.maxQueryLen q0.length
                        queryLog := st.queryLog ++ [q0] }
                    have hq0_in : q0 ∈ (runOracleProgAux prog O₁ (b + 1) st).finalState.queryLog := by
                      have hsub := runOracleProgAux_queryLog_sub prog O₁
                        (b + 1 - stepCost st.regs (.queryOracle qreg onF onT)) st₁ q0 (by simp [st₁])
                      simpa only [runOracleProgAux_succ, stepOracleProg, hpc, hlt, ↓reduceIte] using hsub
                    have hq0_eq : O₂ q0 = O₁ q0 := (hcongr q0 hq0_in).symm
                    simp only [q0, hq0_eq]
                    apply ih _ hrem
                    intro q hq
                    apply hcongr q
                    simpa only [runOracleProgAux_succ, stepOracleProg, hpc, hlt, ↓reduceIte] using hq

/-- Oracle-agreement invariance for `runOracleProg`: if `O₁` and `O₂` agree on every queried
word of `runOracleProg prog O₁ x budget`, then `runOracleProg prog O₂ x budget` is identical. -/
theorem runOracleProg_oracle_congr (prog : OracleWordProg) (O₁ O₂ : Lang) (x : Word) (budget : ℕ)
    (h : ∀ q ∈ queryLogOracleProg prog O₁ x budget, O₁ q = O₂ q) :
    runOracleProg prog O₂ x budget = runOracleProg prog O₁ x budget :=
  runOracleProgAux_oracle_congr prog O₁ O₂ budget (initState x) h

/-- An oracle-free program produces the exact same `RunResult` under any two oracles `O₁, O₂`,
and issues `0` oracle queries. -/
theorem runOracleProgAux_oracleFree (prog : OracleWordProg) (hfree : IsOracleFree prog)
    (O₁ O₂ : Lang) :
    ∀ (budget : ℕ) (st : OracleWordState),
      runOracleProgAux prog O₁ budget st = runOracleProgAux prog O₂ budget st ∧
      (runOracleProgAux prog O₁ budget st).finalState.queriesIssued = st.queriesIssued := by
  intro budget
  induction budget using Nat.strong_induction_on with
  | _ budget ih =>
      intro st
      cases budget with
      | zero =>
          unfold runOracleProgAux
          cases prog[st.pc]? <;> exact ⟨rfl, rfl⟩
      | succ b =>
          simp only [runOracleProgAux_succ]
          cases hpc : prog[st.pc]? with
          | none => simp [stepOracleProg, hpc]
          | some ins =>
              have hmem : ins ∈ prog := List.mem_of_getElem? hpc
              have hpos := stepCost_pos st.regs ins
              by_cases hlt : b + 1 < stepCost st.regs ins
              · simp [stepOracleProg, hpc, hlt]
              · have hrem : b + 1 - stepCost st.regs ins < b + 1 := by omega
                cases ins with
                | haltConst _ | haltFlag =>
                    simp [stepOracleProg, hpc, hlt]
                | copyReg _ _ _ | pushBit _ _ _ | appendReg _ _ _
                | clearReg _ _ | eqBranch _ _ _ _ | xorFlag _ _
                | branchFlag _ _ | setFlag _ _ | revReg _ _ =>
                    simp only [stepOracleProg, hpc, hlt, ↓reduceIte]
                    exact ih _ hrem _
                | popBranch src _ _ _ =>
                    simp only [stepOracleProg, hpc, hlt, ↓reduceIte]
                    cases getReg st.regs src with
                    | nil => exact ih _ hrem _
                    | cons bit _ => cases bit <;> exact ih _ hrem _
                | queryOracle qreg onF onT =>
                    exact absurd rfl (hfree _ hmem qreg onF onT)

/-- Oracle-free programs are completely independent of the oracle and issue `0` queries. -/
theorem evalOracleProg_oracleFree (prog : OracleWordProg) (hfree : IsOracleFree prog)
    (O : Lang) (x : Word) (budget : ℕ) :
    evalOracleProg prog O x budget = evalOracleProg prog emptyOracle x budget ∧
    queriesOracleProg prog O x budget = 0 := by
  have h := runOracleProgAux_oracleFree prog hfree O emptyOracle budget (initState x)
  exact ⟨congrArg RunResult.output h.1, h.2⟩

/-! ## Section 3: Concrete Countable Enumeration of `OracleWordProg` -/

/-- Cantor pairing bijection `ℕ × ℕ → ℕ`. -/
def pairNat (a b : ℕ) : ℕ := (a + b) * (a + b + 1) / 2 + b

/-- Left/right inverse of `pairNat` via structural recursion. -/
def unpairNatAux : ℕ → ℕ → ℕ × ℕ
  | 0, rem => (0, rem)
  | diag + 1, rem =>
      if rem ≤ diag then (diag - rem, rem)
      else unpairNatAux (diag + 1) (rem - (diag + 1))
termination_by _ rem => rem
decreasing_by
  omega

private def unpairNatStep : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, rem => (0, rem)
  | fuel + 1, diag, rem =>
      if rem ≤ diag then (diag - rem, rem)
      else unpairNatStep fuel (diag + 1) (rem - (diag + 1))

/-- Total inverse of `pairNat`. -/
def unpairNat (n : ℕ) : ℕ × ℕ := unpairNatStep (n + 1) 0 n

private theorem unpairNatStep_pairNat (a b : ℕ) :
    ∀ (diag rem fuel : ℕ),
      a + b ≥ diag →
      rem = (a + b) * (a + b + 1) / 2 + b - diag * (diag + 1) / 2 →
      a + b - diag < fuel →
      unpairNatStep fuel diag rem = (a, b) := by
  intro diag rem fuel
  induction fuel generalizing diag rem with
  | zero => intro _ _ h; omega
  | succ fuel ih =>
      intro hge hrem hlt
      unfold unpairNatStep
      by_cases heq : a + b = diag
      · have hrem_eq : rem = b := by
          rw [heq, Nat.add_sub_cancel_left] at hrem
          exact hrem
        subst hrem_eq
        have hle : rem ≤ diag := by omega
        simp only [hle, ↓reduceIte]
        exact Prod.ext (by omega) rfl
      · have hgt : diag < a + b := by omega
        have hstep_sum : (diag + 1) * (diag + 2) / 2 = diag * (diag + 1) / 2 + (diag + 1) := by
          have heven : 2 ∣ diag * (diag + 1) := Nat.even_mul_succ_self diag |>.two_dvd
          have h1 : (diag + 1) * (diag + 2) = diag * (diag + 1) + 2 * (diag + 1) := by ring
          rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
        have hmono : diag * (diag + 1) / 2 + (diag + 1) ≤ (a + b) * (a + b + 1) / 2 := by
          rw [← hstep_sum]
          exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
        have hnotle : ¬ (rem ≤ diag) := by omega
        simp only [hnotle, ↓reduceIte]
        apply ih (diag + 1) (rem - (diag + 1)) (by omega)
        · rw [hstep_sum]; omega
        · omega

/-- Exact round-trip law: `unpairNat (pairNat a b) = (a, b)`. -/
@[simp] theorem unpairNat_pairNat (a b : ℕ) : unpairNat (pairNat a b) = (a, b) := by
  unfold unpairNat pairNat
  apply unpairNatStep_pairNat a b 0 ((a + b) * (a + b + 1) / 2 + b)
  · omega
  · simp
  · have h : a + b ≤ (a + b) * (a + b + 1) / 2 := by
      cases hsum : a + b with
      | zero => omega
      | succ k =>
          have h2 : (k + 1) * 2 ≤ (k + 1) * (k + 2) := by nlinarith
          exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr h2
    omega

/-- Encode a single `WordInstr` as a natural number. -/
def encodeInstr : WordInstr → ℕ
  | .haltConst b => pairNat 0 (if b then 1 else 0)
  | .haltFlag => pairNat 1 0
  | .copyReg s d n => pairNat 2 (pairNat s (pairNat d n))
  | .pushBit d b n => pairNat 3 (pairNat d (pairNat (if b then 1 else 0) n))
  | .popBranch s e f t => pairNat 4 (pairNat s (pairNat e (pairNat f t)))
  | .appendReg d s n => pairNat 5 (pairNat d (pairNat s n))
  | .clearReg d n => pairNat 6 (pairNat d n)
  | .eqBranch r₁ r₂ e ne => pairNat 7 (pairNat r₁ (pairNat r₂ (pairNat e ne)))
  | .queryOracle q f t => pairNat 8 (pairNat q (pairNat f t))
  | .xorFlag b n => pairNat 9 (pairNat (if b then 1 else 0) n)
  | .branchFlag f t => pairNat 10 (pairNat f t)
  | .setFlag b n => pairNat 11 (pairNat (if b then 1 else 0) n)
  | .revReg d n => pairNat 12 (pairNat d n)

/-- Decode a natural number into a `WordInstr`. -/
def decodeInstr (code : ℕ) : WordInstr :=
  let (tag, payload) := unpairNat code
  match tag with
  | 0 => .haltConst (payload != 0)
  | 1 => .haltFlag
  | 2 =>
      let (s, rest) := unpairNat payload
      let (d, n) := unpairNat rest
      .copyReg s d n
  | 3 =>
      let (d, rest) := unpairNat payload
      let (b, n) := unpairNat rest
      .pushBit d (b != 0) n
  | 4 =>
      let (s, r1) := unpairNat payload
      let (e, r2) := unpairNat r1
      let (f, t) := unpairNat r2
      .popBranch s e f t
  | 5 =>
      let (d, rest) := unpairNat payload
      let (s, n) := unpairNat rest
      .appendReg d s n
  | 6 =>
      let (d, n) := unpairNat payload
      .clearReg d n
  | 7 =>
      let (r₁, r1) := unpairNat payload
      let (r₂, r2) := unpairNat r1
      let (e, ne) := unpairNat r2
      .eqBranch r₁ r₂ e ne
  | 8 =>
      let (q, rest) := unpairNat payload
      let (f, t) := unpairNat rest
      .queryOracle q f t
  | 9 =>
      let (b, n) := unpairNat payload
      .xorFlag (b != 0) n
  | 10 =>
      let (f, t) := unpairNat payload
      .branchFlag f t
  | 11 =>
      let (b, n) := unpairNat payload
      .setFlag (b != 0) n
  | 12 =>
      let (d, n) := unpairNat payload
      .revReg d n
  | _ => .haltConst false

/-- Round-trip law: `decodeInstr (encodeInstr ins) = ins`. -/
@[simp] theorem decodeInstr_encodeInstr (ins : WordInstr) :
    decodeInstr (encodeInstr ins) = ins := by
  cases ins with
  | haltConst b => cases b <;> simp [encodeInstr, decodeInstr]
  | haltFlag => simp [encodeInstr, decodeInstr]
  | copyReg s d n => simp [encodeInstr, decodeInstr]
  | pushBit d b n => cases b <;> simp [encodeInstr, decodeInstr]
  | popBranch s e f t => simp [encodeInstr, decodeInstr]
  | appendReg d s n => simp [encodeInstr, decodeInstr]
  | clearReg d n => simp [encodeInstr, decodeInstr]
  | eqBranch r₁ r₂ e ne => simp [encodeInstr, decodeInstr]
  | queryOracle q f t => simp [encodeInstr, decodeInstr]
  | xorFlag b n => cases b <;> simp [encodeInstr, decodeInstr]
  | branchFlag f t => simp [encodeInstr, decodeInstr]
  | setFlag b n => cases b <;> simp [encodeInstr, decodeInstr]
  | revReg d n => simp [encodeInstr, decodeInstr]

/-- Encode a list of instructions `OracleWordProg` into `ℕ`. -/
def encodeProg : OracleWordProg → ℕ
  | [] => 0
  | ins :: rest => pairNat (encodeInstr ins) (encodeProg rest) + 1

private theorem unpairNat_snd_le (n : ℕ) : (unpairNat n).2 ≤ n := by
  have haux : ∀ (fuel diag rem : ℕ), (unpairNatStep fuel diag rem).2 ≤ rem := by
    intro fuel
    induction fuel with
    | zero => intro diag rem; simp [unpairNatStep]
    | succ fuel ih =>
        intro diag rem
        unfold unpairNatStep
        split_ifs with hle
        · exact le_refl _
        · exact le_trans (ih (diag + 1) (rem - (diag + 1))) (Nat.sub_le _ _)
  exact haux (n + 1) 0 n

/-- Decode a natural number `e` into an `OracleWordProg`. -/
def decodeProg (e : ℕ) : OracleWordProg :=
  match e with
  | 0 => []
  | k + 1 =>
      decodeInstr (unpairNat k).1 :: decodeProg (unpairNat k).2
termination_by e
decreasing_by
  have h := unpairNat_snd_le k
  omega

/-- Round-trip law: `decodeProg (encodeProg prog) = prog`. -/
@[simp] theorem decodeProg_encodeProg (prog : OracleWordProg) :
    decodeProg (encodeProg prog) = prog := by
  induction prog with
  | nil => simp [encodeProg, decodeProg]
  | cons ins rest ih =>
      unfold encodeProg
      rw [decodeProg]
      simp [ih]

/-- Strip all `.queryOracle` instructions from a program (replacing them by `.haltConst false`)
so that `decodeDetProg e` enumerates every oracle-free program surjectively. -/
def stripOracleInstr : WordInstr → WordInstr
  | .queryOracle _ _ _ => .haltConst false
  | ins => ins

/-- Strip all oracle queries from an `OracleWordProg`. -/
def stripOracleProg (prog : OracleWordProg) : OracleWordProg :=
  prog.map stripOracleInstr

/-- `stripOracleProg prog` is always oracle-free. -/
theorem isOracleFree_stripOracleProg (prog : OracleWordProg) :
    IsOracleFree (stripOracleProg prog) := by
  intro ins hmem q f t heq
  simp only [stripOracleProg, List.mem_map] at hmem
  obtain ⟨orig, _, rfl⟩ := hmem
  cases orig <;> simp [stripOracleInstr] at heq

/-- If `prog` is already oracle-free, `stripOracleProg prog = prog`. -/
theorem stripOracleProg_eq_of_oracleFree {prog : OracleWordProg} (hfree : IsOracleFree prog) :
    stripOracleProg prog = prog := by
  induction prog with
  | nil => rfl
  | cons ins rest ih =>
      have hhd : stripOracleInstr ins = ins := by
        cases ins with
        | queryOracle q f t => exact absurd rfl (hfree _ List.mem_cons_self q f t)
        | _ => rfl
      have htl : IsOracleFree rest := fun i hi => hfree i (List.mem_cons_of_mem _ hi)
      have hrest := ih htl
      unfold stripOracleProg at hrest ⊢
      simp [hhd, hrest]

/-- Total surjective enumeration of oracle-free deterministic programs. -/
def decodeDetProg (e : ℕ) : OracleWordProg := stripOracleProg (decodeProg e)

/-- Every decoded deterministic program is oracle-free. -/
theorem isOracleFree_decodeDetProg (e : ℕ) : IsOracleFree (decodeDetProg e) :=
  isOracleFree_stripOracleProg _

/-- Every oracle-free program appears in the enumeration `decodeDetProg`. -/
theorem decodeDetProg_encodeProg {prog : OracleWordProg} (hfree : IsOracleFree prog) :
    decodeDetProg (encodeProg prog) = prog := by
  unfold decodeDetProg
  rw [decodeProg_encodeProg, stripOracleProg_eq_of_oracleFree hfree]

/-! ## Section 4: Time-Bounded Complexity Classes and Polynomial-Time Reductions -/

/-- Relativized deterministic time class `DTIME^O(t)`: `L` is decided by some concrete
`OracleWordProg` with oracle `O` within `t (x.length)` steps on every input `x`. -/
def InDTIME_O (t : ℕ → ℕ) (O : Lang) (L : Lang) : Prop :=
  ∃ prog : OracleWordProg, ∀ x : Word, evalOracleProg prog O x (t x.length) = some (L x)

/-- Unrelativized deterministic time class `DTIME(t)`: `L` is decided by an oracle-free
`OracleWordProg` within `t (x.length)` steps on every input `x`. -/
def InDTIME (t : ℕ → ℕ) (L : Lang) : Prop :=
  ∃ prog : OracleWordProg, IsOracleFree prog ∧
    ∀ x : Word, evalOracleProg prog emptyOracle x (t x.length) = some (L x)

/-- Relativized polynomial time `P^O`: decided by a concrete `OracleWordProg` with oracle `O`
within `c * (|x| + 1) ^ k` steps. -/
def InPRel (O : Lang) (L : Lang) : Prop :=
  ∃ c k : ℕ, InDTIME_O (fun n => c * (n + 1) ^ k) O L

/-- Unrelativized polynomial time `P`: decided by an oracle-free `OracleWordProg` within
`c * (|x| + 1) ^ k` steps. -/
def InP (L : Lang) : Prop :=
  ∃ c k : ℕ, InDTIME (fun n => c * (n + 1) ^ k) L

/-- Monotonicity of `InDTIME` in the time bound. -/
theorem inDTIME_mono {t₁ t₂ : ℕ → ℕ} {L : Lang} (hle : ∀ n, t₁ n ≤ t₂ n)
    (h : InDTIME t₁ L) : InDTIME t₂ L := by
  obtain ⟨prog, hfree, hdec⟩ := h
  exact ⟨prog, hfree, fun x => evalOracleProg_mono (hle x.length) (hdec x)⟩

/-- Monotonicity of `InDTIME_O` in the time bound. -/
theorem inDTIME_O_mono {t₁ t₂ : ℕ → ℕ} {O L : Lang} (hle : ∀ n, t₁ n ≤ t₂ n)
    (h : InDTIME_O t₁ O L) : InDTIME_O t₂ O L := by
  obtain ⟨prog, hdec⟩ := h
  exact ⟨prog, fun x => evalOracleProg_mono (hle x.length) (hdec x)⟩

/-- Every language in `InDTIME t` belongs to `InDTIME_O t O` for any oracle `O`. -/
theorem inDTIME_implies_inDTIME_O {t : ℕ → ℕ} {L : Lang} (O : Lang) (h : InDTIME t L) :
    InDTIME_O t O L := by
  obtain ⟨prog, hfree, hdec⟩ := h
  exact ⟨prog, fun x => by rw [(evalOracleProg_oracleFree prog hfree O x (t x.length)).1]; exact hdec x⟩

/-- Every language in `InP` belongs to `InPRel O` for every oracle `O`. -/
theorem inP_implies_inPRel {L : Lang} (O : Lang) (h : InP L) : InPRel O L := by
  obtain ⟨c, k, hdt⟩ := h
  exact ⟨c, k, inDTIME_implies_inDTIME_O O hdt⟩

/-- Every constant language (`fun _ => b`) lies in `InDTIME (fun _ => 1)` and `InP`. -/
theorem inDTIME_const (b : Bool) : InDTIME (fun _ => 1) (fun _ => b) := by
  refine ⟨[.haltConst b], ?_, fun x => ?_⟩
  · intro ins hmem q f t heq
    simp only [List.mem_singleton] at hmem
    subst hmem; cases heq
  · simp [evalOracleProg, runOracleProg, runOracleProgAux_succ, stepOracleProg, initState, stepCost]

/-- Constant languages lie in `InP`. -/
theorem inP_const (b : Bool) : InP (fun _ => b) :=
  ⟨1, 0, inDTIME_mono (fun _ => by simp) (inDTIME_const b)⟩

/-- Strict upper bound on register indices touched by a single `WordInstr`. -/
def maxRegInstr : WordInstr → ℕ
  | .haltConst _ => 0
  | .haltFlag => 0
  | .copyReg s d _ => max s d + 1
  | .pushBit d _ _ => d + 1
  | .popBranch s _ _ _ => s + 1
  | .appendReg d s _ => max d s + 1
  | .clearReg d _ => d + 1
  | .eqBranch r₁ r₂ _ _ => max r₁ r₂ + 1
  | .queryOracle q _ _ => q + 1
  | .xorFlag _ _ => 0
  | .branchFlag _ _ => 0
  | .setFlag _ _ => 0
  | .revReg d _ => d + 1

/-- Strict upper bound on register indices touched by any instruction in `prog` (at least `1`). -/
def maxRegProg : OracleWordProg → ℕ
  | [] => 1
  | ins :: rest => max (maxRegInstr ins) (maxRegProg rest)

/-- `maxRegProg prog` is always at least `1`. -/
theorem one_le_maxRegProg (prog : OracleWordProg) : 1 ≤ maxRegProg prog := by
  induction prog with
  | nil => exact le_refl 1
  | cons _ _ ih => exact le_trans ih (Nat.le_max_right _ _)

/-- Every instruction `ins ∈ prog` satisfies `maxRegInstr ins ≤ maxRegProg prog`. -/
theorem maxRegInstr_le_maxRegProg {prog : OracleWordProg} {ins : WordInstr} (h : ins ∈ prog) :
    maxRegInstr ins ≤ maxRegProg prog := by
  induction prog with
  | nil => cases h
  | cons a rest ih =>
      simp only [List.mem_cons] at h
      rcases h with rfl | hmem
      · exact Nat.le_max_left _ _
      · exact le_trans (ih hmem) (Nat.le_max_right _ _)

/-- Redirect a single `WordInstr` so that registers shift by `+ regOff`, jump targets clamp into
`base + min t len`, `.haltConst false` jumps to `onFalse`, `.haltConst true` jumps to `onTrue`,
and `.haltFlag` branches to `onFalse`/`onTrue`. -/
def redirectInstr (len regOff base onFalse onTrue : ℕ) : WordInstr → WordInstr
  | .haltConst false => .setFlag false onFalse
  | .haltConst true => .setFlag true onTrue
  | .haltFlag => .branchFlag onFalse onTrue
  | .copyReg s d n => .copyReg (s + regOff) (d + regOff) (base + min n len)
  | .pushBit d b n => .pushBit (d + regOff) b (base + min n len)
  | .popBranch s e f t =>
      .popBranch (s + regOff) (base + min e len) (base + min f len) (base + min t len)
  | .appendReg d s n => .appendReg (d + regOff) (s + regOff) (base + min n len)
  | .clearReg d n => .clearReg (d + regOff) (base + min n len)
  | .eqBranch r₁ r₂ e ne =>
      .eqBranch (r₁ + regOff) (r₂ + regOff) (base + min e len) (base + min ne len)
  | .queryOracle q f t =>
      .queryOracle (q + regOff) (base + min f len) (base + min t len)
  | .xorFlag b n => .xorFlag b (base + min n len)
  | .branchFlag f t => .branchFlag (base + min f len) (base + min t len)
  | .setFlag b n => .setFlag b (base + min n len)
  | .revReg d n => .revReg (d + regOff) (base + min n len)

/-- Compiled subroutine block of length `prog.length + 1` with fall-off handler at `base + prog.length`. -/
def redirectProg (prog : OracleWordProg) (regOff base onFalse onTrue : ℕ) : OracleWordProg :=
  prog.map (redirectInstr prog.length regOff base onFalse onTrue) ++ [.setFlag false onFalse]

/-- Exact length of `redirectProg`: `prog.length + 1`. -/
@[simp] theorem redirectProg_length (prog : OracleWordProg) (regOff base onFalse onTrue : ℕ) :
    (redirectProg prog regOff base onFalse onTrue).length = prog.length + 1 := by
  simp [redirectProg]

/-- `redirectProg` preserves oracle-freeness. -/
theorem isOracleFree_redirectProg {prog : OracleWordProg} (hfree : IsOracleFree prog)
    (regOff base onFalse onTrue : ℕ) :
    IsOracleFree (redirectProg prog regOff base onFalse onTrue) := by
  intro ins hmem q f t heq
  simp only [redirectProg, List.mem_append, List.mem_map, List.mem_singleton] at hmem
  rcases hmem with ⟨orig, horig, rfl⟩ | rfl
  · cases orig with
    | haltConst b => cases b <;> cases heq
    | queryOracle q' f' t' => exact hfree _ horig q' f' t' rfl
    | _ => cases heq
  · cases heq

private theorem stepCost_redirectInstr (regs bigRegs : List Word) (len regOff base onF onT : ℕ)
    (ins : WordInstr) (hreg : ∀ r, getReg bigRegs (r + regOff) = getReg regs r) :
    stepCost bigRegs (redirectInstr len regOff base onF onT ins) = stepCost regs ins := by
  cases ins with
  | haltConst b => cases b <;> rfl
  | haltFlag => rfl
  | copyReg s d n => simp [redirectInstr, stepCost, hreg]
  | pushBit d b n => rfl
  | popBranch s e f t => rfl
  | appendReg d s n => simp [redirectInstr, stepCost, hreg]
  | clearReg d n => rfl
  | eqBranch r₁ r₂ e ne => simp [redirectInstr, stepCost, hreg]
  | queryOracle q f t => simp [redirectInstr, stepCost, hreg]
  | xorFlag b n => rfl
  | branchFlag f t => rfl
  | setFlag b n => rfl
  | revReg d n => simp [redirectInstr, stepCost, hreg]

private theorem getReg_setReg_shift (bigRegs regs : List Word) (regOff d : ℕ) (w : Word)
    (hreg : ∀ r, getReg bigRegs (r + regOff) = getReg regs r) :
    ∀ r, getReg (setReg bigRegs (d + regOff) w) (r + regOff) = getReg (setReg regs d w) r := by
  intro r
  by_cases hrd : r = d
  · subst hrd; rw [getReg_setReg_self, getReg_setReg_self]
  · rw [getReg_setReg_ne _ (by omega), getReg_setReg_ne _ hrd, hreg]

private theorem getReg_setReg_shift_below (bigRegs : List Word) (regOff d : ℕ) (w : Word) :
    ∀ r < regOff, getReg (setReg bigRegs (d + regOff) w) r = getReg bigRegs r := by
  intro r hr
  exact getReg_setReg_ne _ (by omega) _

/-- **Universal subroutine simulation lemma (`runOracleProgAux_subroutine`):**
Any oracle-free program `prog` embedded into `bigProg` at PC `base` and register offset `regOff`
via `redirectInstr` executes faithfully inside `bigProg` under any oracle `O`, preserving all
registers `< regOff` and jumping cleanly to `onTrue` or `onFalse` with `flag = b` and final
shifted register image matching `prog`, with total overhead at most `1` step (for fall-off). -/
theorem runOracleProgAux_subroutine (prog bigProg : OracleWordProg) (hfree : IsOracleFree prog)
    (O : Lang) (regOff base onFalse onTrue : ℕ)
    (hcode : ∀ i (hi : i < prog.length),
      bigProg[base + i]? = some (redirectInstr prog.length regOff base onFalse onTrue (prog[i]'hi)))
    (hfall : bigProg[base + prog.length]? = some (.setFlag false onFalse)) :
    ∀ (budget : ℕ) (st stBig : OracleWordState) (rest : ℕ) (b : Bool),
      stBig.pc = base + min st.pc prog.length →
      stBig.flag = st.flag →
      (∀ r, getReg stBig.regs (r + regOff) = getReg st.regs r) →
      (runOracleProgAux prog emptyOracle budget st).output = some b →
      ∃ (stEnd : OracleWordState) (extra : ℕ),
        runOracleProgAux bigProg O (budget + 1 + rest) stBig =
          runOracleProgAux bigProg O (rest + extra) stEnd ∧
        stEnd.pc = (if b then onTrue else onFalse) ∧
        stEnd.flag = b ∧
        (∀ r < regOff, getReg stEnd.regs r = getReg stBig.regs r) ∧
        (∀ r, getReg stEnd.regs (r + regOff) =
          getReg (runOracleProgAux prog emptyOracle budget st).finalState.regs r) ∧
        (∀ r, maxRegProg prog ≤ r →
          getReg stEnd.regs (r + regOff) = getReg stBig.regs (r + regOff)) := by
  intro budget
  induction budget using Nat.strong_induction_on with
  | _ budget ih =>
      intro st stBig rest b hpc hflag hreg hout
      by_cases hpc_lt : st.pc < prog.length
      · have hsome : prog[st.pc]? = some (prog[st.pc]'hpc_lt) := List.getElem?_eq_getElem hpc_lt
        set ins := prog[st.pc]'hpc_lt
        have hmin : min st.pc prog.length = st.pc := Nat.min_eq_left (Nat.le_of_lt hpc_lt)
        have hbig_get : bigProg[stBig.pc]? =
            some (redirectInstr prog.length regOff base onFalse onTrue ins) := by
          rw [hpc, hmin]; exact hcode st.pc hpc_lt
        have hcost_eq : stepCost stBig.regs (redirectInstr prog.length regOff base onFalse onTrue ins) =
            stepCost st.regs ins :=
          stepCost_redirectInstr st.regs stBig.regs prog.length regOff base onFalse onTrue ins hreg
        have hmem_ins : ins ∈ prog := List.mem_of_getElem? hsome
        have hmax_ins : maxRegInstr ins ≤ maxRegProg prog := maxRegInstr_le_maxRegProg hmem_ins
        cases budget with
        | zero =>
            rw [runOracleProgAux] at hout
            simp [hsome] at hout
        | succ k =>
            have hpos := stepCost_pos st.regs ins
            rw [runOracleProgAux] at hout
            simp only [stepOracleProg, hsome] at hout
            by_cases hlt : k + 1 < stepCost st.regs ins
            · simp [hlt] at hout
            · simp only [hlt, ↓reduceIte] at hout
              have hnotlt_big : ¬ (k + 1 + 1 + rest < stepCost st.regs ins) := by omega
              have hrem_lt : k + 1 - stepCost st.regs ins < k + 1 := by omega
              have hsub_eq : k + 1 + 1 + rest - stepCost st.regs ins =
                  (k + 1 - stepCost st.regs ins) + 1 + rest := by omega
              cases hins_eq : ins with
              | haltConst out =>
                  rw [hins_eq] at hout hbig_get hcost_eq hlt
                  simp only at hout
                  have hb : out = b := Option.some.inj hout
                  subst hb
                  have hsub1 : k + 1 + 1 + rest - 1 = rest + (k + 1) := by omega
                  cases out
                  · refine ⟨{ stBig with
                        pc := onFalse
                        flag := false
                        stepsUsed := stBig.stepsUsed + 1 }, k + 1, ?_, rfl, rfl,
                      fun _ _ => rfl, ?_, fun _ _ => rfl⟩
                    · rw [show k + 1 + 1 + rest = (k + 1 + rest) + 1 by omega, runOracleProgAux_succ]
                      simp only [stepOracleProg, hbig_get, redirectInstr, stepCost,
                        show ¬ (k + 1 + rest + 1 < 1) by omega, ↓reduceIte]
                      rw [show k + 1 + rest + 1 - 1 = rest + (k + 1) by omega]
                    · intro r
                      rw [runOracleProgAux_succ]
                      simp [stepOracleProg, hsome, hins_eq, hlt, hreg r]
                  · refine ⟨{ stBig with
                        pc := onTrue
                        flag := true
                        stepsUsed := stBig.stepsUsed + 1 }, k + 1, ?_, rfl, rfl,
                      fun _ _ => rfl, ?_, fun _ _ => rfl⟩
                    · rw [show k + 1 + 1 + rest = (k + 1 + rest) + 1 by omega, runOracleProgAux_succ]
                      simp only [stepOracleProg, hbig_get, redirectInstr, stepCost,
                        show ¬ (k + 1 + rest + 1 < 1) by omega, ↓reduceIte]
                      rw [show k + 1 + rest + 1 - 1 = rest + (k + 1) by omega]
                    · intro r
                      rw [runOracleProgAux_succ]
                      simp [stepOracleProg, hsome, hins_eq, hlt, hreg r]
              | haltFlag =>
                  rw [hins_eq] at hout hbig_get hcost_eq hlt
                  simp only at hout
                  have hb : st.flag = b := Option.some.inj hout
                  subst hb
                  refine ⟨{ stBig with
                      pc := if stBig.flag then onTrue else onFalse
                      stepsUsed := stBig.stepsUsed + 1 }, k + 1, ?_, by simp [hflag], hflag,
                    fun _ _ => rfl, ?_, fun _ _ => rfl⟩
                  · rw [show k + 1 + 1 + rest = (k + 1 + rest) + 1 by omega, runOracleProgAux_succ]
                    simp only [stepOracleProg, hbig_get, redirectInstr, stepCost,
                      show ¬ (k + 1 + rest + 1 < 1) by omega, ↓reduceIte]
                    rw [show k + 1 + rest + 1 - 1 = rest + (k + 1) by omega]
                  · intro r
                    rw [runOracleProgAux_succ]
                    simp [stepOracleProg, hsome, hins_eq, hlt, hreg r]
              | copyReg s d n =>
                  rw [hins_eq] at hout hbig_get hcost_eq hlt hpos hrem_lt hnotlt_big hsub_eq hmax_ins
                  simp only [max_one_stepCost] at hout
                  let st' : OracleWordState :=
                    { st with
                      pc := n, regs := setReg st.regs d (getReg st.regs s),
                      stepsUsed := st.stepsUsed + stepCost st.regs (.copyReg s d n) }
                  let stBig' : OracleWordState :=
                    { stBig with
                      pc := base + min n prog.length
                      regs := setReg stBig.regs (d + regOff) (getReg stBig.regs (s + regOff))
                      stepsUsed := stBig.stepsUsed + stepCost st.regs (.copyReg s d n) }
                  have hreg' : ∀ r, getReg stBig'.regs (r + regOff) = getReg st'.regs r := by
                    simpa [stBig', st', hreg s] using getReg_setReg_shift stBig.regs st.regs regOff d
                      (getReg st.regs s) hreg
                  obtain ⟨stEnd, extra, hrun, hpcE, hflE, hbel, hfin, hhi⟩ :=
                    ih (k + 1 - stepCost st.regs (.copyReg s d n)) hrem_lt st' stBig' rest b
                      rfl hflag hreg' hout
                  refine ⟨stEnd, extra, ?_, hpcE, hflE, ?_, ?_, ?_⟩
                  · rw [show k + 1 + 1 + rest = (k + 1 + rest) + 1 by omega, runOracleProgAux_succ]
                    simp only [stepOracleProg, hbig_get, hcost_eq]; simp only [redirectInstr,
                      show ¬ (k + 1 + rest + 1 < stepCost st.regs (.copyReg s d n)) by omega,
                      ↓reduceIte, max_one_stepCost]
                    rw [show k + 1 + rest + 1 - stepCost st.regs (.copyReg s d n) =
                      (k + 1 - stepCost st.regs (.copyReg s d n)) + 1 + rest by omega]
                    exact hrun
                  · intro r hr
                    rw [hbel r hr]
                    exact getReg_setReg_shift_below _ _ _ _ r hr
                  · intro r
                    rw [hfin r, runOracleProgAux_succ]
                    simp only [stepOracleProg, hsome, hins_eq, hlt, ↓reduceIte, max_one_stepCost]
                    rfl
                  · intro r hr
                    rw [hhi r hr]
                    have hd_lt : d < r := by simp [maxRegInstr] at hmax_ins; omega
                    exact getReg_setReg_ne _ (by omega) _
              | pushBit d bit n =>
                  rw [hins_eq] at hout hbig_get hcost_eq hlt hpos hrem_lt hnotlt_big hsub_eq hmax_ins
                  simp only [max_one_stepCost] at hout
                  let st' : OracleWordState :=
                    { st with
                      pc := n, regs := setReg st.regs d (bit :: getReg st.regs d),
                      stepsUsed := st.stepsUsed + stepCost st.regs (.pushBit d bit n) }
                  let stBig' : OracleWordState :=
                    { stBig with
                      pc := base + min n prog.length
                      regs := setReg stBig.regs (d + regOff) (bit :: getReg stBig.regs (d + regOff))
                      stepsUsed := stBig.stepsUsed + stepCost st.regs (.pushBit d bit n) }
                  have hreg' : ∀ r, getReg stBig'.regs (r + regOff) = getReg st'.regs r := by
                    simpa [stBig', st', hreg d] using getReg_setReg_shift stBig.regs st.regs regOff d
                      (bit :: getReg st.regs d) hreg
                  obtain ⟨stEnd, extra, hrun, hpcE, hflE, hbel, hfin, hhi⟩ :=
                    ih (k + 1 - stepCost st.regs (.pushBit d bit n)) hrem_lt st' stBig' rest b
                      rfl hflag hreg' hout
                  refine ⟨stEnd, extra, ?_, hpcE, hflE, ?_, ?_, ?_⟩
                  · rw [show k + 1 + 1 + rest = (k + 1 + rest) + 1 by omega, runOracleProgAux_succ]
                    simp only [stepOracleProg, hbig_get, hcost_eq]; simp only [redirectInstr,
                      show ¬ (k + 1 + rest + 1 < stepCost st.regs (.pushBit d bit n)) by omega,
                      ↓reduceIte, max_one_stepCost]
                    rw [show k + 1 + rest + 1 - stepCost st.regs (.pushBit d bit n) =
                      (k + 1 - stepCost st.regs (.pushBit d bit n)) + 1 + rest by omega]
                    exact hrun
                  · intro r hr; rw [hbel r hr]; exact getReg_setReg_shift_below _ _ _ _ r hr
                  · intro r
                    rw [hfin r, runOracleProgAux_succ]
                    simp only [stepOracleProg, hsome, hins_eq, hlt, ↓reduceIte, max_one_stepCost]
                    rfl
                  · intro r hr
                    rw [hhi r hr]
                    have hd_lt : d < r := by simp [maxRegInstr] at hmax_ins; omega
                    exact getReg_setReg_ne _ (by omega) _
              | popBranch s onE onF onT =>
                  rw [hins_eq] at hout hbig_get hcost_eq hlt hpos hrem_lt hnotlt_big hsub_eq hmax_ins
                  simp only [max_one_stepCost] at hout
                  cases hget : getReg st.regs s with
                  | nil =>
                      simp only [hget] at hout
                      let st' : OracleWordState :=
                        { st with
                          pc := onE,
                          stepsUsed := st.stepsUsed + stepCost st.regs (.popBranch s onE onF onT) }
                      let stBig' : OracleWordState :=
                        { stBig with
                          pc := base + min onE prog.length,
                          stepsUsed := stBig.stepsUsed + stepCost st.regs (.popBranch s onE onF onT) }
                      obtain ⟨stEnd, extra, hrun, hpcE, hflE, hbel, hfin, hhi⟩ :=
                        ih (k + 1 - stepCost st.regs (.popBranch s onE onF onT)) hrem_lt st' stBig' rest b
                          rfl hflag hreg hout
                      refine ⟨stEnd, extra, ?_, hpcE, hflE, hbel, ?_, hhi⟩
                      · rw [show k + 1 + 1 + rest = (k + 1 + rest) + 1 by omega, runOracleProgAux_succ]
                        simp only [stepOracleProg, hbig_get, hcost_eq]; simp only [redirectInstr, hreg s, hget,
                          show ¬ (k + 1 + rest + 1 < stepCost st.regs (.popBranch s onE onF onT)) by omega,
                          ↓reduceIte, max_one_stepCost]
                        rw [show k + 1 + rest + 1 - stepCost st.regs (.popBranch s onE onF onT) =
                          (k + 1 - stepCost st.regs (.popBranch s onE onF onT)) + 1 + rest by omega]
                        exact hrun
                      · intro r
                        rw [hfin r, runOracleProgAux_succ]
                        simp only [stepOracleProg, hsome, hins_eq, hlt, hget, ↓reduceIte, max_one_stepCost]
                        rfl
                  | cons bit tl =>
                      cases bit
                      · simp only [hget] at hout
                        let st' : OracleWordState :=
                          { st with
                            pc := onF, regs := setReg st.regs s tl,
                            stepsUsed := st.stepsUsed + stepCost st.regs (.popBranch s onE onF onT) }
                        let stBig' : OracleWordState :=
                          { stBig with
                            pc := base + min onF prog.length,
                            regs := setReg stBig.regs (s + regOff) tl,
                            stepsUsed := stBig.stepsUsed + stepCost st.regs (.popBranch s onE onF onT) }
                        have hreg' := getReg_setReg_shift stBig.regs st.regs regOff s tl hreg
                        obtain ⟨stEnd, extra, hrun, hpcE, hflE, hbel, hfin, hhi⟩ :=
                          ih (k + 1 - stepCost st.regs (.popBranch s onE onF onT)) hrem_lt st' stBig' rest b
                            rfl hflag hreg' hout
                        refine ⟨stEnd, extra, ?_, hpcE, hflE, ?_, ?_, ?_⟩
                        · rw [show k + 1 + 1 + rest = (k + 1 + rest) + 1 by omega, runOracleProgAux_succ]
                          simp only [stepOracleProg, hbig_get, hcost_eq]; simp only [redirectInstr, hreg s, hget,
                            show ¬ (k + 1 + rest + 1 < stepCost st.regs (.popBranch s onE onF onT)) by omega,
                            ↓reduceIte, max_one_stepCost]
                          rw [show k + 1 + rest + 1 - stepCost st.regs (.popBranch s onE onF onT) =
                            (k + 1 - stepCost st.regs (.popBranch s onE onF onT)) + 1 + rest by omega]
                          exact hrun
                        · intro r hr; rw [hbel r hr]; exact getReg_setReg_shift_below _ _ _ _ r hr
                        · intro r
                          rw [hfin r, runOracleProgAux_succ]
                          simp only [stepOracleProg, hsome, hins_eq, hlt, hget, ↓reduceIte, max_one_stepCost]
                          rfl
                        · intro r hr
                          rw [hhi r hr]
                          have hs_lt : s < r := by simp [maxRegInstr] at hmax_ins; omega
                          exact getReg_setReg_ne _ (by omega) _
                      · simp only [hget] at hout
                        let st' : OracleWordState :=
                          { st with
                            pc := onT, regs := setReg st.regs s tl,
                            stepsUsed := st.stepsUsed + stepCost st.regs (.popBranch s onE onF onT) }
                        let stBig' : OracleWordState :=
                          { stBig with
                            pc := base + min onT prog.length,
                            regs := setReg stBig.regs (s + regOff) tl,
                            stepsUsed := stBig.stepsUsed + stepCost st.regs (.popBranch s onE onF onT) }
                        have hreg' := getReg_setReg_shift stBig.regs st.regs regOff s tl hreg
                        obtain ⟨stEnd, extra, hrun, hpcE, hflE, hbel, hfin, hhi⟩ :=
                          ih (k + 1 - stepCost st.regs (.popBranch s onE onF onT)) hrem_lt st' stBig' rest b
                            rfl hflag hreg' hout
                        refine ⟨stEnd, extra, ?_, hpcE, hflE, ?_, ?_, ?_⟩
                        · rw [show k + 1 + 1 + rest = (k + 1 + rest) + 1 by omega, runOracleProgAux_succ]
                          simp only [stepOracleProg, hbig_get, hcost_eq]; simp only [redirectInstr, hreg s, hget,
                            show ¬ (k + 1 + rest + 1 < stepCost st.regs (.popBranch s onE onF onT)) by omega,
                            ↓reduceIte, max_one_stepCost]
                          rw [show k + 1 + rest + 1 - stepCost st.regs (.popBranch s onE onF onT) =
                            (k + 1 - stepCost st.regs (.popBranch s onE onF onT)) + 1 + rest by omega]
                          exact hrun
                        · intro r hr; rw [hbel r hr]; exact getReg_setReg_shift_below _ _ _ _ r hr
                        · intro r
                          rw [hfin r, runOracleProgAux_succ]
                          simp only [stepOracleProg, hsome, hins_eq, hlt, hget, ↓reduceIte, max_one_stepCost]
                          rfl
                        · intro r hr
                          rw [hhi r hr]
                          have hs_lt : s < r := by simp [maxRegInstr] at hmax_ins; omega
                          exact getReg_setReg_ne _ (by omega) _
              | appendReg d s n =>
                  rw [hins_eq] at hout hbig_get hcost_eq hlt hpos hrem_lt hnotlt_big hsub_eq hmax_ins
                  simp only [max_one_stepCost] at hout
                  let st' : OracleWordState :=
                    { st with
                      pc := n, regs := setReg st.regs d (getReg st.regs d ++ getReg st.regs s),
                      stepsUsed := st.stepsUsed + stepCost st.regs (.appendReg d s n) }
                  let stBig' : OracleWordState :=
                    { stBig with
                      pc := base + min n prog.length
                      regs := setReg stBig.regs (d + regOff)
                        (getReg stBig.regs (d + regOff) ++ getReg stBig.regs (s + regOff))
                      stepsUsed := stBig.stepsUsed + stepCost st.regs (.appendReg d s n) }
                  have hreg' : ∀ r, getReg stBig'.regs (r + regOff) = getReg st'.regs r := by
                    simpa [stBig', st', hreg d, hreg s] using getReg_setReg_shift stBig.regs st.regs
                      regOff d (getReg st.regs d ++ getReg st.regs s) hreg
                  obtain ⟨stEnd, extra, hrun, hpcE, hflE, hbel, hfin, hhi⟩ :=
                    ih (k + 1 - stepCost st.regs (.appendReg d s n)) hrem_lt st' stBig' rest b
                      rfl hflag hreg' hout
                  refine ⟨stEnd, extra, ?_, hpcE, hflE, ?_, ?_, ?_⟩
                  · rw [show k + 1 + 1 + rest = (k + 1 + rest) + 1 by omega, runOracleProgAux_succ]
                    simp only [stepOracleProg, hbig_get, hcost_eq]; simp only [redirectInstr,
                      show ¬ (k + 1 + rest + 1 < stepCost st.regs (.appendReg d s n)) by omega,
                      ↓reduceIte, max_one_stepCost]
                    rw [show k + 1 + rest + 1 - stepCost st.regs (.appendReg d s n) =
                      (k + 1 - stepCost st.regs (.appendReg d s n)) + 1 + rest by omega]
                    exact hrun
                  · intro r hr; rw [hbel r hr]; exact getReg_setReg_shift_below _ _ _ _ r hr
                  · intro r
                    rw [hfin r, runOracleProgAux_succ]
                    simp only [stepOracleProg, hsome, hins_eq, hlt, ↓reduceIte, max_one_stepCost]
                    rfl
                  · intro r hr
                    rw [hhi r hr]
                    have hd_lt : d < r := by simp [maxRegInstr] at hmax_ins; omega
                    exact getReg_setReg_ne _ (by omega) _
              | clearReg d n =>
                  rw [hins_eq] at hout hbig_get hcost_eq hlt hpos hrem_lt hnotlt_big hsub_eq hmax_ins
                  simp only [max_one_stepCost] at hout
                  let st' : OracleWordState :=
                    { st with
                      pc := n, regs := setReg st.regs d [],
                      stepsUsed := st.stepsUsed + stepCost st.regs (.clearReg d n) }
                  let stBig' : OracleWordState :=
                    { stBig with
                      pc := base + min n prog.length,
                      regs := setReg stBig.regs (d + regOff) [],
                      stepsUsed := stBig.stepsUsed + stepCost st.regs (.clearReg d n) }
                  have hreg' := getReg_setReg_shift stBig.regs st.regs regOff d [] hreg
                  obtain ⟨stEnd, extra, hrun, hpcE, hflE, hbel, hfin, hhi⟩ :=
                    ih (k + 1 - stepCost st.regs (.clearReg d n)) hrem_lt st' stBig' rest b
                      rfl hflag hreg' hout
                  refine ⟨stEnd, extra, ?_, hpcE, hflE, ?_, ?_, ?_⟩
                  · rw [show k + 1 + 1 + rest = (k + 1 + rest) + 1 by omega, runOracleProgAux_succ]
                    simp only [stepOracleProg, hbig_get, hcost_eq]; simp only [redirectInstr,
                      show ¬ (k + 1 + rest + 1 < stepCost st.regs (.clearReg d n)) by omega,
                      ↓reduceIte, max_one_stepCost]
                    rw [show k + 1 + rest + 1 - stepCost st.regs (.clearReg d n) =
                      (k + 1 - stepCost st.regs (.clearReg d n)) + 1 + rest by omega]
                    exact hrun
                  · intro r hr; rw [hbel r hr]; exact getReg_setReg_shift_below _ _ _ _ r hr
                  · intro r
                    rw [hfin r, runOracleProgAux_succ]
                    simp only [stepOracleProg, hsome, hins_eq, hlt, ↓reduceIte, max_one_stepCost]
                    rfl
                  · intro r hr
                    rw [hhi r hr]
                    have hd_lt : d < r := by simp [maxRegInstr] at hmax_ins; omega
                    exact getReg_setReg_ne _ (by omega) _
              | eqBranch r₁ r₂ e ne =>
                  rw [hins_eq] at hout hbig_get hcost_eq hlt hpos hrem_lt hnotlt_big hsub_eq hmax_ins
                  simp only [max_one_stepCost] at hout
                  let tgt := if (getReg st.regs r₁ == getReg st.regs r₂) then e else ne
                  let st' : OracleWordState :=
                    { st with
                      pc := tgt,
                      stepsUsed := st.stepsUsed + stepCost st.regs (.eqBranch r₁ r₂ e ne) }
                  let stBig' : OracleWordState :=
                    { stBig with
                      pc := base + min tgt prog.length,
                      stepsUsed := stBig.stepsUsed + stepCost st.regs (.eqBranch r₁ r₂ e ne) }
                  have htgt : (if (getReg stBig.regs (r₁ + regOff) == getReg stBig.regs (r₂ + regOff))
                      then base + min e prog.length else base + min ne prog.length) =
                      base + min tgt prog.length := by
                    simp only [hreg r₁, hreg r₂, tgt]; split_ifs <;> rfl
                  obtain ⟨stEnd, extra, hrun, hpcE, hflE, hbel, hfin, hhi⟩ :=
                    ih (k + 1 - stepCost st.regs (.eqBranch r₁ r₂ e ne)) hrem_lt st' stBig' rest b
                      rfl hflag hreg hout
                  refine ⟨stEnd, extra, ?_, hpcE, hflE, hbel, ?_, hhi⟩
                  · rw [show k + 1 + 1 + rest = (k + 1 + rest) + 1 by omega, runOracleProgAux_succ]
                    simp only [stepOracleProg, hbig_get, hcost_eq]; simp only [redirectInstr, htgt,
                      show ¬ (k + 1 + rest + 1 < stepCost st.regs (.eqBranch r₁ r₂ e ne)) by omega,
                      ↓reduceIte, max_one_stepCost]
                    rw [show k + 1 + rest + 1 - stepCost st.regs (.eqBranch r₁ r₂ e ne) =
                      (k + 1 - stepCost st.regs (.eqBranch r₁ r₂ e ne)) + 1 + rest by omega]
                    exact hrun
                  · intro r
                    rw [hfin r, runOracleProgAux_succ]
                    simp only [stepOracleProg, hsome, hins_eq, hlt, ↓reduceIte, max_one_stepCost]
                    rfl
              | queryOracle q f t =>
                  rw [hins_eq] at hmem_ins
                  exact absurd rfl (hfree _ hmem_ins q f t)
              | xorFlag bit n =>
                  rw [hins_eq] at hout hbig_get hcost_eq hlt hpos hrem_lt hnotlt_big hsub_eq hmax_ins
                  simp only [max_one_stepCost] at hout
                  let st' : OracleWordState :=
                    { st with
                      pc := n, flag := xor st.flag bit,
                      stepsUsed := st.stepsUsed + stepCost st.regs (.xorFlag bit n) }
                  let stBig' : OracleWordState :=
                    { stBig with
                      pc := base + min n prog.length, flag := xor stBig.flag bit,
                      stepsUsed := stBig.stepsUsed + stepCost st.regs (.xorFlag bit n) }
                  obtain ⟨stEnd, extra, hrun, hpcE, hflE, hbel, hfin, hhi⟩ :=
                    ih (k + 1 - stepCost st.regs (.xorFlag bit n)) hrem_lt st' stBig' rest b
                      rfl (by simp [stBig', st', hflag]) hreg hout
                  refine ⟨stEnd, extra, ?_, hpcE, hflE, hbel, ?_, hhi⟩
                  · rw [show k + 1 + 1 + rest = (k + 1 + rest) + 1 by omega, runOracleProgAux_succ]
                    simp only [stepOracleProg, hbig_get, hcost_eq]; simp only [redirectInstr,
                      show ¬ (k + 1 + rest + 1 < stepCost st.regs (.xorFlag bit n)) by omega,
                      ↓reduceIte, max_one_stepCost]
                    rw [show k + 1 + rest + 1 - stepCost st.regs (.xorFlag bit n) =
                      (k + 1 - stepCost st.regs (.xorFlag bit n)) + 1 + rest by omega]
                    exact hrun
                  · intro r
                    rw [hfin r, runOracleProgAux_succ]
                    simp only [stepOracleProg, hsome, hins_eq, hlt, ↓reduceIte, max_one_stepCost]
                    rfl
              | branchFlag f t =>
                  rw [hins_eq] at hout hbig_get hcost_eq hlt hpos hrem_lt hnotlt_big hsub_eq hmax_ins
                  simp only [max_one_stepCost] at hout
                  let tgt := if st.flag then t else f
                  let st' : OracleWordState :=
                    { st with
                      pc := tgt,
                      stepsUsed := st.stepsUsed + stepCost st.regs (.branchFlag f t) }
                  let stBig' : OracleWordState :=
                    { stBig with
                      pc := base + min tgt prog.length,
                      stepsUsed := stBig.stepsUsed + stepCost st.regs (.branchFlag f t) }
                  have htgt : (if stBig.flag then base + min t prog.length else base + min f prog.length) =
                      base + min tgt prog.length := by
                    simp only [hflag, tgt]; split_ifs <;> rfl
                  obtain ⟨stEnd, extra, hrun, hpcE, hflE, hbel, hfin, hhi⟩ :=
                    ih (k + 1 - stepCost st.regs (.branchFlag f t)) hrem_lt st' stBig' rest b
                      rfl hflag hreg hout
                  refine ⟨stEnd, extra, ?_, hpcE, hflE, hbel, ?_, hhi⟩
                  · rw [show k + 1 + 1 + rest = (k + 1 + rest) + 1 by omega, runOracleProgAux_succ]
                    simp only [stepOracleProg, hbig_get, hcost_eq]; simp only [redirectInstr, htgt,
                      show ¬ (k + 1 + rest + 1 < stepCost st.regs (.branchFlag f t)) by omega,
                      ↓reduceIte, max_one_stepCost]
                    rw [show k + 1 + rest + 1 - stepCost st.regs (.branchFlag f t) =
                      (k + 1 - stepCost st.regs (.branchFlag f t)) + 1 + rest by omega]
                    exact hrun
                  · intro r
                    rw [hfin r, runOracleProgAux_succ]
                    simp only [stepOracleProg, hsome, hins_eq, hlt, ↓reduceIte, max_one_stepCost]
                    rfl
              | setFlag bit n =>
                  rw [hins_eq] at hout hbig_get hcost_eq hlt hpos hrem_lt hnotlt_big hsub_eq hmax_ins
                  simp only [max_one_stepCost] at hout
                  let st' : OracleWordState :=
                    { st with
                      pc := n, flag := bit,
                      stepsUsed := st.stepsUsed + stepCost st.regs (.setFlag bit n) }
                  let stBig' : OracleWordState :=
                    { stBig with
                      pc := base + min n prog.length, flag := bit,
                      stepsUsed := stBig.stepsUsed + stepCost st.regs (.setFlag bit n) }
                  obtain ⟨stEnd, extra, hrun, hpcE, hflE, hbel, hfin, hhi⟩ :=
                    ih (k + 1 - stepCost st.regs (.setFlag bit n)) hrem_lt st' stBig' rest b
                      rfl rfl hreg hout
                  refine ⟨stEnd, extra, ?_, hpcE, hflE, hbel, ?_, hhi⟩
                  · rw [show k + 1 + 1 + rest = (k + 1 + rest) + 1 by omega, runOracleProgAux_succ]
                    simp only [stepOracleProg, hbig_get, hcost_eq]; simp only [redirectInstr,
                      show ¬ (k + 1 + rest + 1 < stepCost st.regs (.setFlag bit n)) by omega,
                      ↓reduceIte, max_one_stepCost]
                    rw [show k + 1 + rest + 1 - stepCost st.regs (.setFlag bit n) =
                      (k + 1 - stepCost st.regs (.setFlag bit n)) + 1 + rest by omega]
                    exact hrun
                  · intro r
                    rw [hfin r, runOracleProgAux_succ]
                    simp only [stepOracleProg, hsome, hins_eq, hlt, ↓reduceIte, max_one_stepCost]
                    rfl
              | revReg d n =>
                  rw [hins_eq] at hout hbig_get hcost_eq hlt hpos hrem_lt hnotlt_big hsub_eq hmax_ins
                  simp only [max_one_stepCost] at hout
                  let st' : OracleWordState :=
                    { st with
                      pc := n, regs := setReg st.regs d (getReg st.regs d).reverse,
                      stepsUsed := st.stepsUsed + stepCost st.regs (.revReg d n) }
                  let stBig' : OracleWordState :=
                    { stBig with
                      pc := base + min n prog.length,
                      regs := setReg stBig.regs (d + regOff) (getReg stBig.regs (d + regOff)).reverse,
                      stepsUsed := stBig.stepsUsed + stepCost st.regs (.revReg d n) }
                  have hreg' : ∀ r, getReg stBig'.regs (r + regOff) = getReg st'.regs r := by
                    simpa [stBig', st', hreg d] using getReg_setReg_shift stBig.regs st.regs regOff d
                      (getReg st.regs d).reverse hreg
                  obtain ⟨stEnd, extra, hrun, hpcE, hflE, hbel, hfin, hhi⟩ :=
                    ih (k + 1 - stepCost st.regs (.revReg d n)) hrem_lt st' stBig' rest b
                      rfl hflag hreg' hout
                  refine ⟨stEnd, extra, ?_, hpcE, hflE, ?_, ?_, ?_⟩
                  · rw [show k + 1 + 1 + rest = (k + 1 + rest) + 1 by omega, runOracleProgAux_succ]
                    simp only [stepOracleProg, hbig_get, hcost_eq]; simp only [redirectInstr,
                      show ¬ (k + 1 + rest + 1 < stepCost st.regs (.revReg d n)) by omega,
                      ↓reduceIte, max_one_stepCost]
                    rw [show k + 1 + rest + 1 - stepCost st.regs (.revReg d n) =
                      (k + 1 - stepCost st.regs (.revReg d n)) + 1 + rest by omega]
                    exact hrun
                  · intro r hr; rw [hbel r hr]; exact getReg_setReg_shift_below _ _ _ _ r hr
                  · intro r
                    rw [hfin r, runOracleProgAux_succ]
                    simp only [stepOracleProg, hsome, hins_eq, hlt, ↓reduceIte, max_one_stepCost]
                    rfl
                  · intro r hr
                    rw [hhi r hr]
                    have hd_lt : d < r := by simp [maxRegInstr] at hmax_ins; omega
                    exact getReg_setReg_ne _ (by omega) _
      · have hnone : prog[st.pc]? = none := List.getElem?_eq_none (by omega)
        have hmin : min st.pc prog.length = prog.length := Nat.min_eq_right (by omega)
        have hbig_get : bigProg[stBig.pc]? = some (.setFlag false onFalse) := by
          rw [hpc, hmin]; exact hfall
        have hb : b = false := by
          cases budget with
          | zero => rw [runOracleProgAux] at hout; simp [hnone] at hout; exact hout
          | succ k => rw [runOracleProgAux_succ] at hout; simp [stepOracleProg, hnone] at hout; exact hout
        subst hb
        refine ⟨{ stBig with pc := onFalse, flag := false, stepsUsed := stBig.stepsUsed + 1 },
          budget, ?_, rfl, rfl, fun _ _ => rfl, ?_, fun _ _ => rfl⟩
        · rw [show budget + 1 + rest = (budget + rest) + 1 by omega, runOracleProgAux_succ]
          simp only [stepOracleProg, hbig_get, stepCost,
            show ¬ (budget + rest + 1 < 1) by omega, ↓reduceIte]
          rw [show budget + rest + 1 - 1 = rest + budget by omega]
        · intro r
          cases budget with
          | zero => rw [runOracleProgAux]; simp [hnone, hreg r]
          | succ k => rw [runOracleProgAux_succ]; simp [stepOracleProg, hnone, hreg r]

/-- Complement program: redirects `false ↦ .haltConst true` and `true ↦ .haltConst false`. -/
def complementProg (prog : OracleWordProg) : OracleWordProg :=
  redirectProg prog 0 0 (prog.length + 1) (prog.length + 2) ++ [.haltConst true, .haltConst false]

/-- `complementProg` preserves oracle-freeness. -/
theorem isOracleFree_complementProg {prog : OracleWordProg} (hfree : IsOracleFree prog) :
    IsOracleFree (complementProg prog) := by
  intro ins hmem q f t heq
  simp only [complementProg, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with h | rfl | rfl
  · exact isOracleFree_redirectProg hfree 0 0 _ _ ins h q f t heq
  · cases heq
  · cases heq

/-- Complement theorem for `InDTIME`: `InDTIME t L → InDTIME (fun n => t n + 2) (complLang L)`. -/
theorem inDTIME_compl {t : ℕ → ℕ} {L : Lang} (h : InDTIME t L) :
    InDTIME (fun n => t n + 2) (complLang L) := by
  obtain ⟨prog, hfree, hdec⟩ := h
  refine ⟨complementProg prog, isOracleFree_complementProg hfree, fun x => ?_⟩
  have hcode : ∀ i (hi : i < prog.length),
      (complementProg prog)[0 + i]? =
        some (redirectInstr prog.length 0 0 (prog.length + 1) (prog.length + 2) (prog[i]'hi)) := by
    intro i hi
    simp only [Nat.zero_add, complementProg, redirectProg, List.append_assoc]
    rw [List.getElem?_append_left (by simp [hi]), List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl
  have hfall : (complementProg prog)[0 + prog.length]? = some (.setFlag false (prog.length + 1)) := by
    simp only [Nat.zero_add, complementProg, redirectProg, List.append_assoc]
    rw [List.getElem?_append_right (by simp)]
    simp
  have hsub := runOracleProgAux_subroutine prog (complementProg prog) hfree emptyOracle
    0 0 (prog.length + 1) (prog.length + 2) hcode hfall (t x.length) (initState x) (initState x) 1 (L x)
    (by simp [initState]) rfl (fun _ => rfl) (hdec x)
  obtain ⟨stEnd, extra, hrun, hpcE, -, -, -, -⟩ := hsub
  unfold evalOracleProg runOracleProg
  dsimp only
  rw [show t x.length + 2 = t x.length + 1 + 1 by omega, hrun]
  cases hL : L x
  · rw [hL] at hpcE
    have hg : (complementProg prog)[stEnd.pc]? = some (.haltConst true) := by
      rw [hpcE]; simp [complementProg, redirectProg]
    rw [show 1 + extra = extra + 1 by omega, runOracleProgAux_succ]
    simp [stepOracleProg, hg, stepCost, complLang, hL]
  · rw [hL] at hpcE
    have hg : (complementProg prog)[stEnd.pc]? = some (.haltConst false) := by
      rw [hpcE]; simp [complementProg, redirectProg]
    rw [show 1 + extra = extra + 1 by omega, runOracleProgAux_succ]
    simp [stepOracleProg, hg, stepCost, complLang, hL]

/-- `InP` is closed under complement. -/
theorem inP_compl {L : Lang} (h : InP L) : InP (complLang L) := by
  obtain ⟨c, k, hdt⟩ := h
  refine ⟨c + 2, k, inDTIME_mono (fun n => ?_) (inDTIME_compl hdt)⟩
  have h1 : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (Nat.succ_pos n)
  nlinarith

/-- Two-branch combinator running oracle-free `p₁` on a fresh copy of input `x` and dispatching to
`p₂` on `false` or `true` to compute any binary Boolean operation `op : Bool → Bool → Bool`. -/
def binOpProg (op : Bool → Bool → Bool) (p₁ p₂ : OracleWordProg) : OracleWordProg :=
  let reg₁ := 1
  let reg₂ := 1 + maxRegProg p₁
  let b₁ := 1
  let b₂ := b₁ + p₁.length + 1
  let b₃ := b₂ + 3
  let bT := b₃ + p₂.length + 1
  let bF := bT + 2
  [.copyReg 0 reg₁ b₁] ++
  redirectProg p₁ reg₁ b₁ b₂ (b₂ + 1) ++
  [.copyReg 0 reg₂ b₃, .copyReg 0 reg₂ (b₂ + 2), .setFlag false bF] ++
  redirectProg p₂ reg₂ b₃ bT (bT + 1) ++
  [.haltConst (op false false), .haltConst (op false true)] ++
  redirectProg p₂ reg₂ bF (bF + p₂.length + 1) (bF + p₂.length + 2) ++
  [.haltConst (op true false), .haltConst (op true true)]

/-- `binOpProg` preserves oracle-freeness. -/
theorem isOracleFree_binOpProg (op : Bool → Bool → Bool) {p₁ p₂ : OracleWordProg}
    (h₁ : IsOracleFree p₁) (h₂ : IsOracleFree p₂) : IsOracleFree (binOpProg op p₁ p₂) := by
  intro ins hmem q f t heq
  unfold binOpProg at hmem
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with (((((rfl | h) | (rfl | rfl | rfl)) | h) | (rfl | rfl)) | h) | (rfl | rfl)
  · cases heq
  · exact isOracleFree_redirectProg h₁ _ _ _ _ ins h q f t heq
  · cases heq
  · cases heq
  · cases heq
  · exact isOracleFree_redirectProg h₂ _ _ _ _ ins h q f t heq
  · cases heq
  · cases heq
  · exact isOracleFree_redirectProg h₂ _ _ _ _ ins h q f t heq
  · cases heq
  · cases heq

private theorem getElem?_block {α : Type} (pre mid suf : List α) {idx i : ℕ}
    (hidx : idx = pre.length + i) (hi : i < mid.length) :
    (pre ++ mid ++ suf)[idx]? = mid[i]? := by
  subst hidx
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
  simp

private theorem eval_binOpProg (op : Bool → Bool → Bool) {p₁ p₂ : OracleWordProg}
    (h₁ : IsOracleFree p₁) (h₂ : IsOracleFree p₂) (x : Word) {t₁ t₂ : ℕ} {b₁ b₂ : Bool}
    (hd₁ : evalOracleProg p₁ emptyOracle x t₁ = some b₁)
    (hd₂ : evalOracleProg p₂ emptyOracle x t₂ = some b₂) :
    evalOracleProg (binOpProg op p₁ p₂) emptyOracle x (t₁ + t₂ + 2 * x.length + 7) =
      some (op b₁ b₂) := by
  set P := binOpProg op p₁ p₂
  set reg₁ := 1
  set reg₂ := 1 + maxRegProg p₁
  set pc₁ := 1
  set pc₂ := pc₁ + p₁.length + 1
  set pc₃ := pc₂ + 3
  set pcT := pc₃ + p₂.length + 1
  set pcF := pcT + 2
  set blk0 : OracleWordProg := [.copyReg 0 reg₁ pc₁]
  set blk1 : OracleWordProg := redirectProg p₁ reg₁ pc₁ pc₂ (pc₂ + 1)
  set blk2 : OracleWordProg := [.copyReg 0 reg₂ pc₃, .copyReg 0 reg₂ (pc₂ + 2), .setFlag false pcF]
  set blk3 : OracleWordProg := redirectProg p₂ reg₂ pc₃ pcT (pcT + 1)
  set blk4 : OracleWordProg := [.haltConst (op false false), .haltConst (op false true)]
  set blk5 : OracleWordProg := redirectProg p₂ reg₂ pcF (pcF + p₂.length + 1) (pcF + p₂.length + 2)
  set blk6 : OracleWordProg := [.haltConst (op true false), .haltConst (op true true)]
  have hP0 : P[0]? = some (.copyReg 0 reg₁ pc₁) := by simp [P, binOpProg, reg₁, pc₁]
  have hcost0 : stepCost (initState x).regs (.copyReg 0 reg₁ pc₁) = 1 + x.length := by
    simp [stepCost, initState, getReg]
  have hblk1_get : ∀ i < blk1.length, P[pc₁ + i]? = blk1[i]? := by
    intro i hi
    have hsplit : P = blk0 ++ blk1 ++ (blk2 ++ blk3 ++ blk4 ++ blk5 ++ blk6) := by
      simp [P, binOpProg, blk0, blk1, blk2, blk3, blk4, blk5, blk6, reg₁, reg₂, pc₁, pc₂, pc₃,
        pcT, pcF, List.append_assoc]
    rw [hsplit]
    exact getElem?_block blk0 blk1 _ (by simp [blk0, pc₁]) hi
  have hblk1_code : ∀ i (hi : i < p₁.length),
      P[pc₁ + i]? = some (redirectInstr p₁.length reg₁ pc₁ pc₂ (pc₂ + 1) (p₁[i]'hi)) := by
    intro i hi
    rw [hblk1_get i (by simp [blk1]; omega)]
    simp only [blk1, redirectProg]
    rw [List.getElem?_append_left (by simp [hi]), List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl
  have hblk1_fall : P[pc₁ + p₁.length]? = some (.setFlag false pc₂) := by
    rw [hblk1_get p₁.length (by simp [blk1])]
    simp [blk1, redirectProg]
  have hblk2_get : ∀ i < blk2.length, P[pc₂ + i]? = blk2[i]? := by
    intro i hi
    have hsplit : P = (blk0 ++ blk1) ++ blk2 ++ (blk3 ++ blk4 ++ blk5 ++ blk6) := by
      simp [P, binOpProg, blk0, blk1, blk2, blk3, blk4, blk5, blk6, reg₁, reg₂, pc₁, pc₂, pc₃,
        pcT, pcF, List.append_assoc]
    rw [hsplit]
    exact getElem?_block (blk0 ++ blk1) blk2 _ (by simp [blk0, blk1, pc₁, pc₂]; omega) hi
  have hblk3_get : ∀ i < blk3.length, P[pc₃ + i]? = blk3[i]? := by
    intro i hi
    have hsplit : P = (blk0 ++ blk1 ++ blk2) ++ blk3 ++ (blk4 ++ blk5 ++ blk6) := by
      simp [P, binOpProg, blk0, blk1, blk2, blk3, blk4, blk5, blk6, reg₁, reg₂, pc₁, pc₂, pc₃,
        pcT, pcF, List.append_assoc]
    rw [hsplit]
    exact getElem?_block (blk0 ++ blk1 ++ blk2) blk3 _
      (by simp [blk0, blk1, blk2, pc₁, pc₂, pc₃]; omega) hi
  have hblk4_get : ∀ i < blk4.length, P[pcT + i]? = blk4[i]? := by
    intro i hi
    have hsplit : P = (blk0 ++ blk1 ++ blk2 ++ blk3) ++ blk4 ++ (blk5 ++ blk6) := by
      simp [P, binOpProg, blk0, blk1, blk2, blk3, blk4, blk5, blk6, reg₁, reg₂, pc₁, pc₂, pc₃,
        pcT, pcF, List.append_assoc]
    rw [hsplit]
    exact getElem?_block (blk0 ++ blk1 ++ blk2 ++ blk3) blk4 _
      (by simp [blk0, blk1, blk2, blk3, pc₁, pc₂, pc₃, pcT]; omega) hi
  have hblk5_get : ∀ i < blk5.length, P[pcF + i]? = blk5[i]? := by
    intro i hi
    have hsplit : P = (blk0 ++ blk1 ++ blk2 ++ blk3 ++ blk4) ++ blk5 ++ blk6 := by
      simp [P, binOpProg, blk0, blk1, blk2, blk3, blk4, blk5, blk6, reg₁, reg₂, pc₁, pc₂, pc₃,
        pcT, pcF, List.append_assoc]
    rw [hsplit]
    exact getElem?_block (blk0 ++ blk1 ++ blk2 ++ blk3 ++ blk4) blk5 _
      (by simp [blk0, blk1, blk2, blk3, blk4, pc₁, pc₂, pc₃, pcT, pcF]; omega) hi
  have hblk6_get : ∀ i < blk6.length, P[pcF + p₂.length + 1 + i]? = blk6[i]? := by
    intro i hi
    have hsplit : P = (blk0 ++ blk1 ++ blk2 ++ blk3 ++ blk4 ++ blk5) ++ blk6 ++ [] := by
      simp [P, binOpProg, blk0, blk1, blk2, blk3, blk4, blk5, blk6, reg₁, reg₂, pc₁, pc₂, pc₃,
        pcT, pcF, List.append_assoc]
    rw [hsplit]
    exact getElem?_block (blk0 ++ blk1 ++ blk2 ++ blk3 ++ blk4 ++ blk5) blk6 []
      (by simp [blk0, blk1, blk2, blk3, blk4, blk5, pc₁, pc₂, pc₃, pcT, pcF]; omega) hi
  let st1 : OracleWordState :=
    { initState x with
      pc := pc₁
      regs := setReg [x] reg₁ x
      stepsUsed := 1 + x.length }
  have hreg1 : ∀ r, getReg st1.regs (r + reg₁) = getReg (initState x).regs r := by
    intro r
    cases r with
    | zero => rw [Nat.zero_add]; exact getReg_setReg_self [x] reg₁ x
    | succ r' =>
        have hne : r' + 1 + reg₁ ≠ reg₁ := by omega
        rw [show st1.regs = setReg [x] reg₁ x from rfl, getReg_setReg_ne _ hne]
        simp [initState, getReg]
  have hsub1 := runOracleProgAux_subroutine p₁ P h₁ emptyOracle reg₁ pc₁ pc₂ (pc₂ + 1)
    hblk1_code hblk1_fall t₁ (initState x) st1 (t₂ + x.length + 5) b₁
    (by simp [st1, initState]) rfl hreg1 hd₁
  obtain ⟨st2, extra1, hrun1, hpc2, hfl2, hbel2, -, hhi2⟩ := hsub1
  have hst2_reg0 : getReg st2.regs 0 = x := by
    rw [hbel2 0 (by omega)]
    exact getReg_setReg_ne [x] (by omega : 0 ≠ reg₁) x
  have hst2_hi : ∀ r ≥ 1, getReg st2.regs (r + reg₂) = [] := by
    intro r hr
    have h := hhi2 (r + maxRegProg p₁) (by omega)
    rw [show r + reg₂ = (r + maxRegProg p₁) + reg₁ by omega, h]
    have hne : r + maxRegProg p₁ + reg₁ ≠ reg₁ := by omega
    rw [show st1.regs = setReg [x] reg₁ x from rfl, getReg_setReg_ne _ hne]
    simp [getReg]
  have hstart : runOracleProg P emptyOracle x (t₁ + t₂ + 2 * x.length + 7) =
      runOracleProgAux P emptyOracle (t₂ + x.length + 5 + extra1) st2 := by
    unfold runOracleProg
    rw [show t₁ + t₂ + 2 * x.length + 7 = (t₁ + t₂ + 2 * x.length + 6) + 1 by omega,
      runOracleProgAux_succ]
    have hpc0 : (initState x).pc = 0 := rfl
    simp only [stepOracleProg, hpc0, hP0, hcost0,
      show ¬ (t₁ + t₂ + 2 * x.length + 6 + 1 < 1 + x.length) by omega, ↓reduceIte]
    have hst1_eq : ({ initState x with
        pc := pc₁
        regs := setReg (initState x).regs reg₁ (getReg (initState x).regs 0)
        stepsUsed := (initState x).stepsUsed + (1 + x.length) } : OracleWordState) = st1 := by
      simp [st1, initState, getReg]
    rw [hst1_eq, show t₁ + t₂ + 2 * x.length + 6 + 1 - (1 + x.length) =
      t₁ + 1 + (t₂ + x.length + 5) by omega]
    exact hrun1
  unfold evalOracleProg
  rw [hstart]
  cases b₁
  · have hP2 : P[st2.pc]? = some (.copyReg 0 reg₂ pc₃) := by
      rw [hpc2]; simpa [blk2] using hblk2_get 0 (by simp [blk2])
    have hcost2 : stepCost st2.regs (.copyReg 0 reg₂ pc₃) = 1 + x.length := by
      simp [stepCost, hst2_reg0]
    let st3 : OracleWordState :=
      { st2 with
        pc := pc₃
        regs := setReg st2.regs reg₂ x
        stepsUsed := st2.stepsUsed + (1 + x.length) }
    have hreg3 : ∀ r, getReg st3.regs (r + reg₂) = getReg (initState x).regs r := by
      intro r
      cases r with
      | zero => rw [Nat.zero_add]; exact getReg_setReg_self st2.regs reg₂ x
      | succ r' =>
          have hne : r' + 1 + reg₂ ≠ reg₂ := by omega
          rw [show st3.regs = setReg st2.regs reg₂ x from rfl, getReg_setReg_ne _ hne,
            hst2_hi (r' + 1) (by omega)]
          simp [initState, getReg]
    have hblk3_code : ∀ i (hi : i < p₂.length),
        P[pc₃ + i]? = some (redirectInstr p₂.length reg₂ pc₃ pcT (pcT + 1) (p₂[i]'hi)) := by
      intro i hi
      rw [hblk3_get i (by simp [blk3]; omega)]
      simp only [blk3, redirectProg]
      rw [List.getElem?_append_left (by simp [hi]), List.getElem?_map, List.getElem?_eq_getElem hi]
      rfl
    have hblk3_fall : P[pc₃ + p₂.length]? = some (.setFlag false pcT) := by
      rw [hblk3_get p₂.length (by simp [blk3])]
      simp [blk3, redirectProg]
    have hsub2 := runOracleProgAux_subroutine p₂ P h₂ emptyOracle reg₂ pc₃ pcT (pcT + 1)
      hblk3_code hblk3_fall t₂ (initState x) st3 (3 + extra1) b₂
      (by simp [st3, initState]) (by simpa [st3, initState] using hfl2) hreg3 hd₂
    obtain ⟨st4, extra2, hrun2, hpc4, -, -, -, -⟩ := hsub2
    rw [show t₂ + x.length + 5 + extra1 = (t₂ + x.length + 4 + extra1) + 1 by omega,
      runOracleProgAux_succ]
    simp only [stepOracleProg, hP2, hcost2,
      show ¬ (t₂ + x.length + 4 + extra1 + 1 < 1 + x.length) by omega, ↓reduceIte]
    have hst3_eq : ({ st2 with
        pc := pc₃
        regs := setReg st2.regs reg₂ (getReg st2.regs 0)
        stepsUsed := st2.stepsUsed + (1 + x.length) } : OracleWordState) = st3 := by
      simp [st3, hst2_reg0]
    rw [hst3_eq, show t₂ + x.length + 4 + extra1 + 1 - (1 + x.length) =
      t₂ + 1 + (3 + extra1) by omega, hrun2]
    cases b₂
    · have hg : P[st4.pc]? = some (.haltConst (op false false)) := by
        rw [hpc4]; simpa [blk4] using hblk4_get 0 (by simp [blk4])
      rw [show 3 + extra1 + extra2 = (2 + extra1 + extra2) + 1 by omega, runOracleProgAux_succ]
      simp [stepOracleProg, hg, stepCost]
    · have hg : P[st4.pc]? = some (.haltConst (op false true)) := by
        rw [hpc4]; simpa [blk4] using hblk4_get 1 (by simp [blk4])
      rw [show 3 + extra1 + extra2 = (2 + extra1 + extra2) + 1 by omega, runOracleProgAux_succ]
      simp [stepOracleProg, hg, stepCost]
  · have hP2 : P[st2.pc]? = some (.copyReg 0 reg₂ (pc₂ + 2)) := by
      rw [hpc2]; simpa [blk2] using hblk2_get 1 (by simp [blk2])
    have hP2b : P[pc₂ + 2]? = some (.setFlag false pcF) := by
      simpa [blk2] using hblk2_get 2 (by simp [blk2])
    have hcost2 : stepCost st2.regs (.copyReg 0 reg₂ (pc₂ + 2)) = 1 + x.length := by
      simp [stepCost, hst2_reg0]
    let st3a : OracleWordState :=
      { st2 with
        pc := pc₂ + 2
        regs := setReg st2.regs reg₂ x
        stepsUsed := st2.stepsUsed + (1 + x.length) }
    let st3 : OracleWordState :=
      { st3a with
        pc := pcF
        flag := false
        stepsUsed := st3a.stepsUsed + 1 }
    have hreg3 : ∀ r, getReg st3.regs (r + reg₂) = getReg (initState x).regs r := by
      intro r
      cases r with
      | zero => rw [Nat.zero_add]; exact getReg_setReg_self st2.regs reg₂ x
      | succ r' =>
          have hne : r' + 1 + reg₂ ≠ reg₂ := by omega
          rw [show st3.regs = setReg st2.regs reg₂ x from rfl, getReg_setReg_ne _ hne,
            hst2_hi (r' + 1) (by omega)]
          simp [initState, getReg]
    have hblk5_code : ∀ i (hi : i < p₂.length),
        P[pcF + i]? = some (redirectInstr p₂.length reg₂ pcF
          (pcF + p₂.length + 1) (pcF + p₂.length + 2) (p₂[i]'hi)) := by
      intro i hi
      rw [hblk5_get i (by simp [blk5]; omega)]
      simp only [blk5, redirectProg]
      rw [List.getElem?_append_left (by simp [hi]), List.getElem?_map, List.getElem?_eq_getElem hi]
      rfl
    have hblk5_fall : P[pcF + p₂.length]? = some (.setFlag false (pcF + p₂.length + 1)) := by
      rw [hblk5_get p₂.length (by simp [blk5])]
      simp [blk5, redirectProg]
    have hsub2 := runOracleProgAux_subroutine p₂ P h₂ emptyOracle reg₂ pcF
      (pcF + p₂.length + 1) (pcF + p₂.length + 2)
      hblk5_code hblk5_fall t₂ (initState x) st3 (2 + extra1) b₂
      (by simp [st3, initState]) rfl hreg3 hd₂
    obtain ⟨st4, extra2, hrun2, hpc4, -, -, -, -⟩ := hsub2
    rw [show t₂ + x.length + 5 + extra1 = (t₂ + x.length + 4 + extra1) + 1 by omega,
      runOracleProgAux_succ]
    simp only [stepOracleProg, hP2, hcost2,
      show ¬ (t₂ + x.length + 4 + extra1 + 1 < 1 + x.length) by omega, ↓reduceIte]
    have hst3a_eq : ({ st2 with
        pc := pc₂ + 2
        regs := setReg st2.regs reg₂ (getReg st2.regs 0)
        stepsUsed := st2.stepsUsed + (1 + x.length) } : OracleWordState) = st3a := by
      simp [st3a, hst2_reg0]
    have hst3a_pc : st3a.pc = pc₂ + 2 := rfl
    rw [hst3a_eq, show t₂ + x.length + 4 + extra1 + 1 - (1 + x.length) =
      (t₂ + 3 + extra1) + 1 by omega, runOracleProgAux_succ]
    simp only [stepOracleProg, hst3a_pc, hP2b, stepCost, show ¬ (t₂ + 3 + extra1 + 1 < 1) by omega,
      ↓reduceIte]
    have hst3_eq : ({ st3a with
        pc := pcF
        flag := false
        stepsUsed := st3a.stepsUsed + 1 } : OracleWordState) = st3 := rfl
    rw [hst3_eq, show t₂ + 3 + extra1 + 1 - 1 = t₂ + 1 + (2 + extra1) by omega, hrun2]
    cases b₂
    · have hg : P[st4.pc]? = some (.haltConst (op true false)) := by
        rw [hpc4]; simpa [blk6] using hblk6_get 0 (by simp [blk6])
      rw [show 2 + extra1 + extra2 = (1 + extra1 + extra2) + 1 by omega, runOracleProgAux_succ]
      simp [stepOracleProg, hg, stepCost]
    · have hg : P[st4.pc]? = some (.haltConst (op true true)) := by
        rw [hpc4]
        simpa [blk6, show pcF + p₂.length + 2 = pcF + p₂.length + 1 + 1 by omega] using
          hblk6_get 1 (by simp [blk6])
      rw [show 2 + extra1 + extra2 = (1 + extra1 + extra2) + 1 by omega, runOracleProgAux_succ]
      simp [stepOracleProg, hg, stepCost]

/-- Closure of `InDTIME` under any pointwise binary Boolean operation `op`. -/
theorem inDTIME_binOp (op : Bool → Bool → Bool) {t₁ t₂ : ℕ → ℕ} {L₁ L₂ : Lang}
    (h₁ : InDTIME t₁ L₁) (h₂ : InDTIME t₂ L₂) :
    InDTIME (fun n => t₁ n + t₂ n + 2 * n + 7) (fun x => op (L₁ x) (L₂ x)) := by
  obtain ⟨p₁, hf₁, hd₁⟩ := h₁
  obtain ⟨p₂, hf₂, hd₂⟩ := h₂
  exact ⟨binOpProg op p₁ p₂, isOracleFree_binOpProg op hf₁ hf₂,
    fun x => eval_binOpProg op hf₁ hf₂ x (hd₁ x) (hd₂ x)⟩

/-- Closure of `InP` under any pointwise binary Boolean operation `op`. -/
theorem inP_binOp (op : Bool → Bool → Bool) {L₁ L₂ : Lang} (h₁ : InP L₁) (h₂ : InP L₂) :
    InP (fun x => op (L₁ x) (L₂ x)) := by
  obtain ⟨c₁, k₁, hd₁⟩ := h₁
  obtain ⟨c₂, k₂, hd₂⟩ := h₂
  let k := max (max k₁ k₂) 1
  refine ⟨c₁ + c₂ + 9, k, inDTIME_mono (fun n => ?_) (inDTIME_binOp op hd₁ hd₂)⟩
  have h1 : (n + 1) ^ k₁ ≤ (n + 1) ^ k :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_trans (le_max_left _ _) (le_max_left _ _))
  have h2 : (n + 1) ^ k₂ ≤ (n + 1) ^ k :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_trans (le_max_right _ _) (le_max_left _ _))
  have h3 : n + 1 ≤ (n + 1) ^ k := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n) (show 1 ≤ k by omega)
  have h4 : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (Nat.succ_pos n)
  nlinarith

/-- `InP` is closed under pointwise conjunction (`&&`). -/
theorem inP_and {L₁ L₂ : Lang} (h₁ : InP L₁) (h₂ : InP L₂) : InP (fun x => L₁ x && L₂ x) :=
  inP_binOp (· && ·) h₁ h₂

/-- `InP` is closed under pointwise disjunction (`||`). -/
theorem inP_or {L₁ L₂ : Lang} (h₁ : InP L₁) (h₂ : InP L₂) : InP (fun x => L₁ x || L₂ x) :=
  inP_binOp (· || ·) h₁ h₂

/-- `InP` is closed under pointwise XOR (`xorLang`). -/
theorem inP_xor {L₁ L₂ : Lang} (h₁ : InP L₁) (h₂ : InP L₂) : InP (xorLang L₁ L₂) :=
  inP_binOp xor h₁ h₂

/-- Build a chain of `pushBit` instructions constructing `ws.reverse` in register `dst` starting at `pc`. -/
def pushBitsProg (dst : ℕ) : Word → ℕ → OracleWordProg
  | [], _ => []
  | b :: bs, pc => .pushBit dst b (pc + 1) :: pushBitsProg dst bs (pc + 1)

@[simp] private theorem pushBitsProg_length (dst : ℕ) (ws : Word) (pc : ℕ) :
    (pushBitsProg dst ws pc).length = ws.length := by
  induction ws generalizing pc with
  | nil => rfl
  | cons _ _ ih => simp [pushBitsProg, ih]

private theorem isOracleFree_pushBitsProg (dst : ℕ) (ws : Word) (pc : ℕ) :
    IsOracleFree (pushBitsProg dst ws pc) := by
  induction ws generalizing pc with
  | nil => intro _ h; cases h
  | cons b bs ih =>
      intro ins hmem q f t heq
      simp only [pushBitsProg, List.mem_cons] at hmem
      rcases hmem with rfl | htl
      · cases heq
      · exact ih (pc + 1) ins htl q f t heq

/-- Oracle-free program deciding equality against a fixed word `y : Word`. -/
def eqConstWordProg (y : Word) : OracleWordProg :=
  pushBitsProg 1 y.reverse 0 ++ [.eqBranch 0 1 (y.length + 1) (y.length + 2),
    .haltConst true, .haltConst false]

/-- `eqConstWordProg y` is oracle-free. -/
theorem isOracleFree_eqConstWordProg (y : Word) : IsOracleFree (eqConstWordProg y) := by
  intro ins hmem q f t heq
  simp only [eqConstWordProg, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with h | rfl | rfl | rfl
  · exact isOracleFree_pushBitsProg 1 y.reverse 0 ins h q f t heq
  · cases heq
  · cases heq
  · cases heq

private theorem run_pushBitsProg (P : OracleWordProg) (O : Lang) (dst : ℕ) :
    ∀ (ws : Word) (pc rest : ℕ) (st : OracleWordState),
      st.pc = pc →
      (∀ i < ws.length, P[pc + i]? = (pushBitsProg dst ws pc)[i]?) →
      ∃ st',
        runOracleProgAux P O (ws.length + rest) st = runOracleProgAux P O rest st' ∧
        st'.pc = pc + ws.length ∧
        getReg st'.regs dst = ws.reverse ++ getReg st.regs dst ∧
        (∀ r ≠ dst, getReg st'.regs r = getReg st.regs r) := by
  intro ws
  induction ws with
  | nil =>
      intro pc rest st hpc _
      exact ⟨st, by simp, by omega, by simp, fun _ _ => rfl⟩
  | cons b bs ih =>
      intro pc rest st hpc hcode
      have h0 : P[st.pc]? = some (.pushBit dst b (pc + 1)) := by
        rw [hpc]; simpa [pushBitsProg] using hcode 0 (by simp)
      let st1 : OracleWordState :=
        { st with
          pc := pc + 1
          regs := setReg st.regs dst (b :: getReg st.regs dst)
          stepsUsed := st.stepsUsed + 1 }
      have hcode' : ∀ i < bs.length, P[(pc + 1) + i]? = (pushBitsProg dst bs (pc + 1))[i]? := by
        intro i hi
        have h := hcode (i + 1) (by simp; omega)
        simpa [pushBitsProg, show pc + (i + 1) = pc + 1 + i by omega] using h
      obtain ⟨st', hrun, hpc', hdst', hne'⟩ := ih (pc + 1) rest st1 rfl hcode'
      refine ⟨st', ?_, by simp [hpc']; omega, ?_, ?_⟩
      · rw [show (b :: bs).length + rest = (bs.length + rest) + 1 by simp; omega,
          runOracleProgAux_succ]
        simp only [stepOracleProg, h0, stepCost, show ¬ (bs.length + rest + 1 < 1) by omega,
          ↓reduceIte, show bs.length + rest + 1 - 1 = bs.length + rest by omega]
        exact hrun
      · rw [hdst']
        simp [st1, getReg_setReg_self, List.reverse_cons, List.append_assoc]
      · intro r hr
        rw [hne' r hr]
        exact getReg_setReg_ne _ hr _

/-- Deciding equality against a fixed word `y` runs in linear time `|x| + 2*|y| + 2`. -/
theorem inDTIME_eqConstWord (y : Word) :
    InDTIME (fun n => n + 2 * y.length + 2) (fun x => x == y) := by
  refine ⟨eqConstWordProg y, isOracleFree_eqConstWordProg y, fun x => ?_⟩
  set P := eqConstWordProg y
  have hcode : ∀ i < y.reverse.length, P[0 + i]? = (pushBitsProg 1 y.reverse 0)[i]? := by
    intro i hi
    simp only [Nat.zero_add, P, eqConstWordProg]
    rw [List.getElem?_append_left (by simp; simpa using hi)]
  obtain ⟨st1, hrun1, hpc1, hreg1, hne1⟩ :=
    run_pushBitsProg P emptyOracle 1 y.reverse 0 (x.length + y.length + 2) (initState x) rfl hcode
  have hreg1_eq : getReg st1.regs 1 = y := by
    rw [hreg1]; simp [initState, getReg]
  have hreg0_eq : getReg st1.regs 0 = x := by
    rw [hne1 0 (by omega)]; simp [initState, getReg]
  have hpc1_eq : st1.pc = y.length := by simpa using hpc1
  have hP_eq : P[st1.pc]? = some (.eqBranch 0 1 (y.length + 1) (y.length + 2)) := by
    rw [hpc1_eq]; simp [P, eqConstWordProg]
  have hcost_eq : stepCost st1.regs (.eqBranch 0 1 (y.length + 1) (y.length + 2)) =
      1 + x.length + y.length := by
    simp [stepCost, hreg0_eq, hreg1_eq]
  unfold evalOracleProg runOracleProg
  dsimp only
  rw [show x.length + 2 * y.length + 2 = y.reverse.length + (x.length + y.length + 2) by simp; omega,
    hrun1, show x.length + y.length + 2 = (x.length + y.length + 1) + 1 by omega,
    runOracleProgAux_succ]
  simp only [stepOracleProg, hP_eq, hcost_eq,
    show ¬ (x.length + y.length + 1 + 1 < 1 + x.length + y.length) by omega, ↓reduceIte,
    hreg0_eq, hreg1_eq,
    show x.length + y.length + 1 + 1 - (1 + x.length + y.length) = 1 by omega]
  cases hxy : (x == y)
  · have hg : P[y.length + 2]? = some (.haltConst false) := by
      unfold P eqConstWordProg
      rw [List.getElem?_append_right (by simp)]
      simp
    rw [runOracleProgAux_succ]
    simp [stepOracleProg, hg, stepCost]
  · have hg : P[y.length + 1]? = some (.haltConst true) := by
      unfold P eqConstWordProg
      rw [List.getElem?_append_right (by simp)]
      simp
    rw [runOracleProgAux_succ]
    simp [stepOracleProg, hg, stepCost]

/-- Every singleton language `{y}` lies in `InP`. -/
theorem inP_eqConstWord (y : Word) : InP (fun x => x == y) := by
  refine ⟨2 * y.length + 3, 1, inDTIME_mono (fun n => ?_) (inDTIME_eqConstWord y)⟩
  simp only [Nat.pow_one]
  nlinarith

/-- Membership in any finite list `ws : List Word` lies in `InP`. -/
theorem inP_mem_list (ws : List Word) : InP (fun x => decide (x ∈ ws)) := by
  induction ws with
  | nil =>
      simpa using inP_const false
  | cons w ws ih =>
      have heq : (fun x => decide (x ∈ w :: ws)) =
          (fun x => (x == w) || decide (x ∈ ws)) := by
        funext x
        by_cases hxw : x = w <;> simp [List.mem_cons, hxw]
      rw [heq]
      exact inP_or (inP_eqConstWord w) ih

/-- Every finite language lies in `InP`. -/
theorem inP_of_finite {L : Lang} (hfin : {x : Word | L x = true}.Finite) : InP L := by
  obtain ⟨S, hS⟩ := hfin.exists_finset_coe
  have heq : L = fun x => decide (x ∈ S.toList) := by
    funext x
    by_cases hLx : L x = true
    · have hxS : x ∈ S.toList := Finset.mem_toList.mpr (by rw [← Finset.mem_coe, hS]; exact hLx)
      simp [hLx, hxS]
    · have hLxF : L x = false := Bool.eq_false_iff.mpr hLx
      have hxS : x ∉ S.toList := by
        intro hm
        have hm' : x ∈ (S : Set Word) := Finset.mem_toList.mp hm
        rw [hS] at hm'
        exact hLx hm'
      simp [hLxF, hxS]
  rw [heq]
  exact inP_mem_list S.toList

/-- Every cofinite language lies in `InP`. -/
theorem inP_of_cofinite {L : Lang} (hfin : {x : Word | L x = false}.Finite) : InP L := by
  have hc : {x : Word | complLang L x = true}.Finite := by
    convert hfin using 1; ext x; simp [complLang]
  have h := inP_compl (inP_of_finite hc)
  have heq : complLang (complLang L) = L := by funext x; simp [complLang]
  rwa [heq] at h

/-- `InP` is closed under arbitrary finite modifications. -/
theorem inP_finite_diff {L₁ L₂ : Lang} (h₁ : InP L₁) (hfin : {x : Word | L₁ x ≠ L₂ x}.Finite) :
    InP L₂ := by
  have hdiff_fin : {x : Word | xorLang L₁ L₂ x = true}.Finite := by
    convert hfin using 1
    ext x
    cases h1 : L₁ x <;> cases h2 : L₂ x <;> simp [xorLang, h1, h2]
  have hxor := inP_xor h₁ (inP_of_finite hdiff_fin)
  have heq : xorLang L₁ (xorLang L₁ L₂) = L₂ := by
    funext x
    cases h1 : L₁ x <;> cases h2 : L₂ x <;> simp [xorLang, h1, h2]
  rwa [heq] at hxor

/-- Prepend fixed bit `b` onto input register `0`, then execute `prog` shifted by `1`. -/
def prependBitProg (b : Bool) (prog : OracleWordProg) : OracleWordProg :=
  [.pushBit 0 b 1] ++ redirectProg prog 0 1 (prog.length + 2) (prog.length + 3) ++
    [.haltConst false, .haltConst true]

/-- `prependBitProg` preserves oracle-freeness. -/
theorem isOracleFree_prependBitProg (b : Bool) {prog : OracleWordProg} (hfree : IsOracleFree prog) :
    IsOracleFree (prependBitProg b prog) := by
  intro ins hmem q f t heq
  simp only [prependBitProg, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with (rfl | h) | (rfl | rfl)
  · cases heq
  · exact isOracleFree_redirectProg hfree 0 1 _ _ ins h q f t heq
  · cases heq
  · cases heq

/-- Prepending a fixed bit `b` shifts `InDTIME t L` into `InDTIME (fun n => t (n + 1) + 3)`. -/
theorem inDTIME_prependBit (b : Bool) {t : ℕ → ℕ} {L : Lang} (h : InDTIME t L) :
    InDTIME (fun n => t (n + 1) + 3) (fun x => L (b :: x)) := by
  obtain ⟨prog, hfree, hdec⟩ := h
  refine ⟨prependBitProg b prog, isOracleFree_prependBitProg b hfree, fun x => ?_⟩
  set P := prependBitProg b prog
  have hP0 : P[0]? = some (.pushBit 0 b 1) := by simp [P, prependBitProg]
  have hcode : ∀ i (hi : i < prog.length),
      P[1 + i]? = some (redirectInstr prog.length 0 1 (prog.length + 2) (prog.length + 3)
        (prog[i]'hi)) := by
    intro i hi
    have hget := getElem?_block [.pushBit 0 b 1]
      (redirectProg prog 0 1 (prog.length + 2) (prog.length + 3))
      [.haltConst false, .haltConst true] (idx := 1 + i) (i := i) rfl (by simp; omega)
    change P[1 + i]? = _
    rw [show P = [.pushBit 0 b 1] ++ redirectProg prog 0 1 (prog.length + 2) (prog.length + 3) ++
      [.haltConst false, .haltConst true] from rfl, hget]
    simp only [redirectProg]
    rw [List.getElem?_append_left (by simp [hi]), List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl
  have hfall : P[1 + prog.length]? = some (.setFlag false (prog.length + 2)) := by
    have hget := getElem?_block [.pushBit 0 b 1]
      (redirectProg prog 0 1 (prog.length + 2) (prog.length + 3))
      [.haltConst false, .haltConst true] (idx := 1 + prog.length) (i := prog.length) rfl (by simp)
    simpa [P, prependBitProg, redirectProg] using hget
  let st1 : OracleWordState :=
    { initState x with
      pc := 1
      regs := setReg [x] 0 (b :: x)
      stepsUsed := 1 }
  have hreg1 : ∀ r, getReg st1.regs (r + 0) = getReg (initState (b :: x)).regs r := by
    intro r
    cases r with
    | zero => exact getReg_setReg_self [x] 0 (b :: x)
    | succ r' =>
        rw [Nat.add_zero, show st1.regs = setReg [x] 0 (b :: x) from rfl,
          getReg_setReg_ne _ (by omega)]
        simp [initState, getReg]
  have hdec' : (runOracleProgAux prog emptyOracle (t (x.length + 1)) (initState (b :: x))).output =
      some (L (b :: x)) := by
    have hd := hdec (b :: x)
    unfold evalOracleProg runOracleProg at hd
    simpa only [List.length_cons] using hd
  have hsub := runOracleProgAux_subroutine prog P hfree emptyOracle 0 1 (prog.length + 2)
    (prog.length + 3) hcode hfall (t (x.length + 1)) (initState (b :: x)) st1 1 (L (b :: x))
    (by simp [st1, initState]) rfl hreg1 hdec'
  obtain ⟨stEnd, extra, hrun, hpcE, -, -, -, -⟩ := hsub
  unfold evalOracleProg runOracleProg
  dsimp only
  have hpc0 : (initState x).pc = 0 := rfl
  rw [show t (x.length + 1) + 3 = (t (x.length + 1) + 2) + 1 by omega, runOracleProgAux_succ]
  simp only [stepOracleProg, hpc0, hP0, stepCost, show ¬ (t (x.length + 1) + 2 + 1 < 1) by omega,
    ↓reduceIte]
  have hst1_eq : ({ initState x with
      pc := 1
      regs := setReg (initState x).regs 0 (b :: getReg (initState x).regs 0)
      stepsUsed := (initState x).stepsUsed + 1 } : OracleWordState) = st1 := by
    simp [st1, initState, getReg]
  rw [hst1_eq, show t (x.length + 1) + 2 + 1 - 1 = t (x.length + 1) + 1 + 1 by omega, hrun]
  cases hL : L (b :: x)
  · rw [hL] at hpcE
    have hg : P[stEnd.pc]? = some (.haltConst false) := by
      rw [hpcE]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hget := getElem?_block ([.pushBit 0 b 1] ++
        redirectProg prog 0 1 (prog.length + 2) (prog.length + 3))
        [.haltConst false, .haltConst true] [] (idx := prog.length + 2) (i := 0)
        (by simp) (by decide)
      have hPsplit : P = ([.pushBit 0 b 1] ++
          redirectProg prog 0 1 (prog.length + 2) (prog.length + 3)) ++
          [.haltConst false, .haltConst true] ++ [] := by simp [P, prependBitProg]
      rw [hPsplit, hget]; rfl
    rw [show 1 + extra = extra + 1 by omega, runOracleProgAux_succ]
    simp [stepOracleProg, hg, stepCost]
  · rw [hL] at hpcE
    have hg : P[stEnd.pc]? = some (.haltConst true) := by
      rw [hpcE]
      simp only [↓reduceIte]
      have hget := getElem?_block ([.pushBit 0 b 1] ++
        redirectProg prog 0 1 (prog.length + 2) (prog.length + 3))
        [.haltConst false, .haltConst true] [] (idx := prog.length + 3) (i := 1)
        (by simp) (by decide)
      have hPsplit : P = ([.pushBit 0 b 1] ++
          redirectProg prog 0 1 (prog.length + 2) (prog.length + 3)) ++
          [.haltConst false, .haltConst true] ++ [] := by simp [P, prependBitProg]
      rw [hPsplit, hget]; rfl
    rw [show 1 + extra = extra + 1 by omega, runOracleProgAux_succ]
    simp [stepOracleProg, hg, stepCost]

/-- Register-length growth invariant: executing for `budget` steps increases maximum register length
by at most `budget`. -/
theorem runOracleProgAux_reg_length_bound (prog : OracleWordProg) (O : Lang) :
    ∀ (budget : ℕ) (st : OracleWordState) (M : ℕ),
      (∀ r, (getReg st.regs r).length ≤ M) →
      ∀ r, (getReg (runOracleProgAux prog O budget st).finalState.regs r).length ≤ M + budget := by
  intro budget
  induction budget using Nat.strong_induction_on with
  | _ budget ih =>
      intro st M hM r
      cases budget with
      | zero =>
          unfold runOracleProgAux
          cases prog[st.pc]? <;> simpa using hM r
      | succ b =>
          rw [runOracleProgAux_succ]
          cases hpc : prog[st.pc]? with
          | none => simp [stepOracleProg, hpc]; exact le_trans (hM r) (by omega)
          | some ins =>
              have hpos := stepCost_pos st.regs ins
              by_cases hlt : b + 1 < stepCost st.regs ins
              · simp [stepOracleProg, hpc, hlt]; exact le_trans (hM r) (by omega)
              · have hrem : b + 1 - stepCost st.regs ins < b + 1 := by omega
                have hle : stepCost st.regs ins ≤ b + 1 := Nat.le_of_not_lt hlt
                have hnoReg : ∀ (st' : OracleWordState), st'.regs = st.regs →
                    (getReg (runOracleProgAux prog O (b + 1 - stepCost st.regs ins)
                      st').finalState.regs r).length ≤ M + (b + 1) := by
                  intro st' hregs
                  have h1 := ih _ hrem st' (M + stepCost st.regs ins)
                    (fun j => by rw [hregs]; exact le_trans (hM j) (by omega)) r
                  omega
                have hsetReg : ∀ (d : ℕ) (w : Word) (st' : OracleWordState),
                    st'.regs = setReg st.regs d w →
                    w.length ≤ M + stepCost st.regs ins →
                    (getReg (runOracleProgAux prog O (b + 1 - stepCost st.regs ins)
                      st').finalState.regs r).length ≤ M + (b + 1) := by
                  intro d w st' hregs hw
                  have h1 := ih _ hrem st' (M + stepCost st.regs ins) (fun j => by
                    rw [hregs]
                    by_cases hjd : j = d
                    · subst hjd; rwa [getReg_setReg_self]
                    · rw [getReg_setReg_ne _ hjd]; exact le_trans (hM j) (by omega)) r
                  omega
                cases ins with
                | haltConst _ | haltFlag =>
                    simp [stepOracleProg, hpc, hlt]; exact le_trans (hM r) (by omega)
                | copyReg s d _ =>
                    simp only [stepOracleProg, hpc, hlt, ↓reduceIte]
                    exact hsetReg d _ _ rfl (le_trans (hM s) (by omega))
                | pushBit d _ _ =>
                    simp only [stepOracleProg, hpc, hlt, ↓reduceIte]
                    exact hsetReg d _ _ rfl (by simp [stepCost]; have := hM d; omega)
                | popBranch s _ _ _ =>
                    simp only [stepOracleProg, hpc, hlt, ↓reduceIte]
                    cases hget : getReg st.regs s with
                    | nil => exact hnoReg _ rfl
                    | cons bit tl =>
                        have htl : tl.length ≤ M := by
                          have := hM s; rw [hget] at this; simp at this; omega
                        cases bit <;> exact hsetReg s tl _ rfl (by omega)
                | appendReg d s _ =>
                    simp only [stepOracleProg, hpc, hlt, ↓reduceIte]
                    exact hsetReg d _ _ rfl (by simp [List.length_append, stepCost]; omega)
                | clearReg d _ =>
                    simp only [stepOracleProg, hpc, hlt, ↓reduceIte]
                    exact hsetReg d [] _ rfl (by simp)
                | eqBranch _ _ _ _ | queryOracle _ _ _ | xorFlag _ _
                | branchFlag _ _ | setFlag _ _ =>
                    simp only [stepOracleProg, hpc, hlt, ↓reduceIte]
                    exact hnoReg _ rfl
                | revReg d _ =>
                    simp only [stepOracleProg, hpc, hlt, ↓reduceIte]
                    exact hsetReg d _ _ rfl (by rw [List.length_reverse]; exact le_trans (hM d) (by omega))

/-- Every register at the end of `runOracleProg prog O x budget` has length `≤ x.length + budget`. -/
theorem runOracleProg_reg_length_bound (prog : OracleWordProg) (O : Lang) (x : Word)
    (budget r : ℕ) :
    (getReg (runOracleProg prog O x budget).finalState.regs r).length ≤ x.length + budget := by
  apply runOracleProgAux_reg_length_bound prog O budget (initState x) x.length
  intro j
  cases j with
  | zero => simp [initState, getReg]
  | succ _ => simp [initState, getReg]

/-- Concrete polynomial-time word function computed by an oracle-free `OracleWordProg` returning its
output word in register `0` within `coeff * (|x| + 1) ^ deg` steps. -/
structure PolyTimeFn where
  -- The underlying word-to-word function.
  fn : Word → Word
  -- Concrete oracle-free program computing `fn` in register `0`.
  prog : OracleWordProg
  -- Proof that `prog` makes no oracle queries.
  oracleFree : IsOracleFree prog
  -- Polynomial time coefficient.
  coeff : ℕ
  -- Polynomial time degree.
  deg : ℕ
  -- `prog` halts within `coeff * (|x| + 1) ^ deg` steps with `regs[0] = fn x`.
  computes : ∀ x : Word,
    let res := runOracleProg prog emptyOracle x (coeff * (x.length + 1) ^ deg)
    res.output.isSome ∧ getReg res.finalState.regs 0 = fn x

/-- Automatic polynomial output-length bound for every `PolyTimeFn`. -/
theorem polyTimeFn_length_bound (g : PolyTimeFn) :
    ∃ c k : ℕ, ∀ x : Word, (g.fn x).length ≤ c * (x.length + 1) ^ k := by
  let k := max g.deg 1
  refine ⟨g.coeff + 1, k, fun x => ?_⟩
  have hcomp := (g.computes x).2
  have hlen := runOracleProg_reg_length_bound g.prog emptyOracle x
    (g.coeff * (x.length + 1) ^ g.deg) 0
  rw [hcomp] at hlen
  have h1 : (x.length + 1) ^ g.deg ≤ (x.length + 1) ^ k :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
  have h2 : x.length + 1 ≤ (x.length + 1) ^ k := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right g.deg 1)
  nlinarith

/-- Polynomial-time many-one reducibility `A ≤_m^p B`. -/
def ManyOneReduces (A B : Lang) : Prop :=
  ∃ g : PolyTimeFn, ∀ x : Word, A x = B (g.fn x)

/-- Polynomial-time one-one (injective) reducibility `A ≤_1^p B`. -/
def OneOneReduces (A B : Lang) : Prop :=
  ∃ g : PolyTimeFn, Function.Injective g.fn ∧ ∀ x : Word, A x = B (g.fn x)

/-- Polynomial-time length-nondecreasing (honest) many-one reducibility. -/
def HonestManyOneReduces (A B : Lang) : Prop :=
  ∃ g : PolyTimeFn, (∀ x : Word, x.length ≤ (g.fn x).length) ∧ ∀ x : Word, A x = B (g.fn x)

/-- Non-adaptive `k`-truth-table polynomial-time reducibility `A ≤_{k-tt}^p B`:
a single polynomial-time `OracleWordProg` decides `A` with oracle `B`, issuing at most `k` queries
whose exact query list `queryLog` is completely independent of the oracle's answers. -/
def KTTReduces (k : ℕ) (A B : Lang) : Prop :=
  ∃ (prog : OracleWordProg) (c d : ℕ),
    (∀ x : Word, evalOracleProg prog B x (c * (x.length + 1) ^ d) = some (A x)) ∧
    (∀ x : Word, queriesOracleProg prog B x (c * (x.length + 1) ^ d) ≤ k) ∧
    (∀ O₁ O₂ : Lang, ∀ x : Word,
      queryLogOracleProg prog O₁ x (c * (x.length + 1) ^ d) =
        queryLogOracleProg prog O₂ x (c * (x.length + 1) ^ d))

/-- Bounded truth-table polynomial-time reducibility `A ≤_{btt}^p B`. -/
def BoundedTTReduces (A B : Lang) : Prop :=
  ∃ k : ℕ, KTTReduces k A B

/-- Exact 2-query XOR-masking reduction: `A(x) = B(0x) ⊕ B(1x)` for every word `x`. -/
def TwoTTXorReduces (A B : Lang) : Prop :=
  ∀ x : Word, A x = xor (B (false :: x)) (B (true :: x))

/-- Explicit 9-instruction linear-time oracle program computing `O(0x) ⊕ O(1x)` in `3*|x| + 9`
steps with exactly `2` non-adaptive queries `[false :: x, true :: x]`. -/
def twoTTXorProg : OracleWordProg :=
  [ .copyReg 0 1 1,
    .pushBit 0 false 2,
    .pushBit 1 true 3,
    .queryOracle 0 4 6,
    .queryOracle 1 5 5,
    .haltFlag,
    .queryOracle 1 7 7,
    .xorFlag true 8,
    .haltFlag ]

/-- Exact execution receipt for `twoTTXorProg`: on every oracle `O`, input `x`, and budget
`t ≥ 3 * |x| + 9`, it outputs `some (xor (O (false :: x)) (O (true :: x)))`, issues exactly `2`
queries, and has exact non-adaptive query log `[false :: x, true :: x]`. -/
theorem run_twoTTXorProg (O : Lang) (x : Word) {t : ℕ} (ht : 3 * x.length + 9 ≤ t) :
    evalOracleProg twoTTXorProg O x t = some (xor (O (false :: x)) (O (true :: x))) ∧
    queriesOracleProg twoTTXorProg O x t = 2 ∧
    maxQueryLenOracleProg twoTTXorProg O x t = x.length + 1 ∧
    queryLogOracleProg twoTTXorProg O x t = [false :: x, true :: x] := by
  have hp0 : twoTTXorProg[0]? = some (.copyReg 0 1 1) := rfl
  have hp1 : twoTTXorProg[1]? = some (.pushBit 0 false 2) := rfl
  have hp2 : twoTTXorProg[2]? = some (.pushBit 1 true 3) := rfl
  have hp3 : twoTTXorProg[3]? = some (.queryOracle 0 4 6) := rfl
  have hp4 : twoTTXorProg[4]? = some (.queryOracle 1 5 5) := rfl
  have hp5 : twoTTXorProg[5]? = some .haltFlag := rfl
  have hp6 : twoTTXorProg[6]? = some (.queryOracle 1 7 7) := rfl
  have hp7 : twoTTXorProg[7]? = some (.xorFlag true 8) := rfl
  have hp8 : twoTTXorProg[8]? = some .haltFlag := rfl
  have hr1 : setReg [x] 1 x = [x, x] := rfl
  have hr2 : setReg [x, x] 0 (false :: x) = [false :: x, x] := rfl
  have hr3 : setReg [false :: x, x] 1 (true :: x) = [false :: x, true :: x] := rfl
  have hg0 : getReg [x] 0 = x := rfl
  have hg1 : getReg [x, x] 0 = x := rfl
  have hg2 : getReg [false :: x, x] 1 = x := rfl
  have hg30 : getReg [false :: x, true :: x] 0 = false :: x := rfl
  have hg31 : getReg [false :: x, true :: x] 1 = true :: x := rfl
  unfold evalOracleProg queriesOracleProg maxQueryLenOracleProg queryLogOracleProg runOracleProg
  rw [show t = (t - 1) + 1 by omega, runOracleProgAux_succ]
  simp only [stepOracleProg, initState, hp0, stepCost, hg0, hr1,
    show ¬ (t - 1 + 1 < 1 + x.length) by omega, ↓reduceIte]
  rw [show t - 1 + 1 - (1 + x.length) = (t - x.length - 2) + 1 by omega, runOracleProgAux_succ]
  simp only [stepOracleProg, hp1, stepCost, hg1, hr2,
    show ¬ (t - x.length - 2 + 1 < 1) by omega, ↓reduceIte]
  rw [show t - x.length - 2 + 1 - 1 = (t - x.length - 3) + 1 by omega, runOracleProgAux_succ]
  simp only [stepOracleProg, hp2, stepCost, hg2, hr3,
    show ¬ (t - x.length - 3 + 1 < 1) by omega, ↓reduceIte]
  rw [show t - x.length - 3 + 1 - 1 = (t - x.length - 4) + 1 by omega, runOracleProgAux_succ]
  simp only [stepOracleProg, hp3, stepCost, hg30, List.length_cons,
    show ¬ (t - x.length - 4 + 1 < 1 + (x.length + 1)) by omega, ↓reduceIte]
  cases h0 : O (false :: x)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show t - x.length - 4 + 1 - (1 + (x.length + 1)) = (t - 2 * x.length - 6) + 1 by omega,
      runOracleProgAux_succ]
    simp only [stepOracleProg, hp4, stepCost, hg31, List.length_cons,
      show ¬ (t - 2 * x.length - 6 + 1 < 1 + (x.length + 1)) by omega, ↓reduceIte]
    rw [show t - 2 * x.length - 6 + 1 - (1 + (x.length + 1)) =
      (t - 3 * x.length - 8) + 1 by omega, runOracleProgAux_succ]
    cases h1 : O (true :: x) <;>
      simp [stepOracleProg, hp5, stepCost, show ¬ (t - 3 * x.length - 8 + 1 < 1) by omega, h1]
  · simp only [↓reduceIte]
    rw [show t - x.length - 4 + 1 - (1 + (x.length + 1)) = (t - 2 * x.length - 6) + 1 by omega,
      runOracleProgAux_succ]
    simp only [stepOracleProg, hp6, stepCost, hg31, List.length_cons, ite_self,
      show ¬ (t - 2 * x.length - 6 + 1 < 1 + (x.length + 1)) by omega, ↓reduceIte]
    rw [show t - 2 * x.length - 6 + 1 - (1 + (x.length + 1)) =
      (t - 3 * x.length - 8) + 1 by omega, runOracleProgAux_succ]
    simp only [stepOracleProg, hp7, stepCost, show ¬ (t - 3 * x.length - 8 + 1 < 1) by omega,
      ↓reduceIte]
    rw [show t - 3 * x.length - 8 + 1 - 1 = (t - 3 * x.length - 9) + 1 by omega,
      runOracleProgAux_succ]
    cases h1 : O (true :: x) <;>
      simp [stepOracleProg, hp8, stepCost, show ¬ (t - 3 * x.length - 9 + 1 < 1) by omega, h1]

/-- `TwoTTXorReduces A B` implies both `KTTReduces 2 A B` (hence `BoundedTTReduces A B`) and
`InPRel B A` (`A ∈ P^B`) in linear time `9 * (|x| + 1)`. -/
theorem twoTTXorReduces_implies_twoTT_and_inPRel {A B : Lang} (h : TwoTTXorReduces A B) :
    KTTReduces 2 A B ∧ BoundedTTReduces A B ∧ InPRel B A := by
  have hk : KTTReduces 2 A B := by
    refine ⟨twoTTXorProg, 9, 1, fun x => ?_, fun x => ?_, fun O₁ O₂ x => ?_⟩
    · have hr := (run_twoTTXorProg B x (t := 9 * (x.length + 1) ^ 1) (by simp; omega)).1
      rwa [← h x] at hr
    · have hr := (run_twoTTXorProg B x (t := 9 * (x.length + 1) ^ 1) (by simp; omega)).2.1
      omega
    · have h1 := (run_twoTTXorProg O₁ x (t := 9 * (x.length + 1) ^ 1) (by simp; omega)).2.2.2
      have h2 := (run_twoTTXorProg O₂ x (t := 9 * (x.length + 1) ^ 1) (by simp; omega)).2.2.2
      rw [h1, h2]
  exact ⟨hk, ⟨2, hk⟩, ⟨9, 1, twoTTXorProg, fun x => by
    have hr := (run_twoTTXorProg B x (t := 9 * (x.length + 1) ^ 1) (by simp; omega)).1
    rwa [← h x] at hr⟩⟩

/-- Composition program computing `pB (g.fn x)`: runs `g.prog` in registers `0 .. maxReg g.prog - 1`,
copies register `0` to `regOff := maxRegProg g.prog`, resets `flag := false`, and runs `pB` shifted
to `regOff`. -/
def composeFnDeciderProg (gProg pB : OracleWordProg) : OracleWordProg :=
  let regB := maxRegProg gProg
  let b1 := gProg.length + 1
  let b2 := b1 + 2
  redirectProg gProg 0 0 b1 b1 ++
  [.copyReg 0 regB (b1 + 1), .setFlag false b2] ++
  redirectProg pB regB b2 (b2 + pB.length + 1) (b2 + pB.length + 2) ++
  [.haltConst false, .haltConst true]

/-- `composeFnDeciderProg` preserves oracle-freeness. -/
theorem isOracleFree_composeFnDeciderProg {gProg pB : OracleWordProg}
    (hg : IsOracleFree gProg) (hb : IsOracleFree pB) :
    IsOracleFree (composeFnDeciderProg gProg pB) := by
  intro ins hmem q f t heq
  unfold composeFnDeciderProg at hmem
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with ((h | (rfl | rfl)) | h) | (rfl | rfl)
  · exact isOracleFree_redirectProg hg _ _ _ _ ins h q f t heq
  · cases heq
  · cases heq
  · exact isOracleFree_redirectProg hb _ _ _ _ ins h q f t heq
  · cases heq
  · cases heq

/-- Closure of `InP` under polynomial-time many-one reductions (`ManyOneReduces A B → InP B → InP A`). -/
theorem inP_of_manyOneReduces {A B : Lang} (hred : ManyOneReduces A B) (hB : InP B) : InP A := by
  obtain ⟨g, hg⟩ := hred
  obtain ⟨cB, kB, pB, hfreeB, hdecB⟩ := hB
  obtain ⟨cL, kL, hlenG⟩ := polyTimeFn_length_bound g
  let cG := g.coeff
  let kG := g.deg
  let K := max (max kG (kL * kB)) kL + 1
  let C := cG + cB * (cL + 1) ^ kB + cL + 10
  refine ⟨C, K, composeFnDeciderProg g.prog pB, isOracleFree_composeFnDeciderProg g.oracleFree hfreeB,
    fun x => ?_⟩
  set P := composeFnDeciderProg g.prog pB
  set regB := maxRegProg g.prog
  set b1 := g.prog.length + 1
  set b2 := b1 + 2
  set tg := cG * (x.length + 1) ^ kG
  set tb := cB * ((g.fn x).length + 1) ^ kB
  have hlen_bound : (g.fn x).length + 1 ≤ (cL + 1) * (x.length + 1) ^ kL := by
    have h1 := hlenG x
    have h2 : 1 ≤ (x.length + 1) ^ kL := Nat.one_le_pow kL (x.length + 1) (Nat.succ_pos _)
    nlinarith
  have hpow_bound : ((g.fn x).length + 1) ^ kB ≤
      (cL + 1) ^ kB * (x.length + 1) ^ (kL * kB) := by
    have h := Nat.pow_le_pow_left hlen_bound kB
    rw [Nat.mul_pow, ← Nat.pow_mul] at h
    exact h
  have hbudget : tg + tb + (g.fn x).length + 5 ≤ C * (x.length + 1) ^ K := by
    have hK1 : (x.length + 1) ^ kG ≤ (x.length + 1) ^ K :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hK2 : (x.length + 1) ^ (kL * kB) ≤ (x.length + 1) ^ K :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hK3 : (x.length + 1) ^ kL ≤ (x.length + 1) ^ K :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have h1 : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow K (x.length + 1) (Nat.succ_pos _)
    have hlenx := hlenG x
    have htb_le : tb ≤ cB * (cL + 1) ^ kB * (x.length + 1) ^ K := by
      have hmul := Nat.mul_le_mul_left cB hpow_bound
      have hmul2 := Nat.mul_le_mul_left (cB * (cL + 1) ^ kB) hK2
      calc tb = cB * ((g.fn x).length + 1) ^ kB := rfl
        _ ≤ cB * ((cL + 1) ^ kB * (x.length + 1) ^ (kL * kB)) := hmul
        _ = cB * (cL + 1) ^ kB * (x.length + 1) ^ (kL * kB) := by ring
        _ ≤ cB * (cL + 1) ^ kB * (x.length + 1) ^ K := hmul2
    have htg_le : tg ≤ cG * (x.length + 1) ^ K := Nat.mul_le_mul_left cG hK1
    have hgx_le : (g.fn x).length ≤ cL * (x.length + 1) ^ K :=
      le_trans hlenx (Nat.mul_le_mul_left cL hK3)
    dsimp only [C]
    nlinarith
  -- Run g.prog then pB via budget monotonicity
  apply evalOracleProg_mono hbudget
  obtain ⟨hcomp_some, hcomp_reg⟩ := g.computes x
  obtain ⟨bg, hbg⟩ := Option.isSome_iff_exists.mp hcomp_some
  have hcodeG : ∀ i (hi : i < g.prog.length),
      P[0 + i]? = some (redirectInstr g.prog.length 0 0 b1 b1 (g.prog[i]'hi)) := by
    intro i hi
    simp only [Nat.zero_add, P, composeFnDeciderProg, redirectProg, List.append_assoc]
    rw [List.getElem?_append_left (by simp [hi]), List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl
  have hfallG : P[0 + g.prog.length]? = some (.setFlag false b1) := by
    simp only [Nat.zero_add, P, composeFnDeciderProg, redirectProg, List.append_assoc]
    rw [List.getElem?_append_right (by simp)]
    simp [b1]
  have hsubG := runOracleProgAux_subroutine g.prog P g.oracleFree emptyOracle 0 0 b1 b1
    hcodeG hfallG tg (initState x) (initState x) (tb + (g.fn x).length + 4) bg
    (by simp [initState]) rfl (fun _ => rfl) (by simpa [runOracleProg, tg, cG, kG] using hbg)
  obtain ⟨st1, extra1, hrun1, hpc1, -, -, hfin1, hhi1⟩ := hsubG
  have hpc1_eq : st1.pc = b1 := by cases bg <;> simpa using hpc1
  have hreg1_0 : getReg st1.regs 0 = g.fn x := by
    have h := hfin1 0
    rw [Nat.zero_add] at h
    exact h.trans hcomp_reg
  have hreg1_hi : ∀ r ≥ 1, getReg st1.regs (r + regB) = [] := by
    intro r hr
    have h := hhi1 (r + regB) (by omega)
    rw [Nat.add_zero] at h
    rw [h]
    have hgt : ([x] : List Word).length ≤ r + regB := by simp; omega
    simp [initState, getReg, List.getD_eq_getElem?_getD, List.getElem?_eq_none hgt]
  have hP_b1 : P[b1]? = some (.copyReg 0 regB (b1 + 1)) := by
    have hget := getElem?_block (redirectProg g.prog 0 0 b1 b1)
      [.copyReg 0 regB (b1 + 1), .setFlag false b2]
      (redirectProg pB regB b2 (b2 + pB.length + 1) (b2 + pB.length + 2) ++
        [.haltConst false, .haltConst true]) (idx := b1) (i := 0) (by simp [b1]) (by simp)
    have hPsplit : P = redirectProg g.prog 0 0 b1 b1 ++
        [.copyReg 0 regB (b1 + 1), .setFlag false b2] ++
        (redirectProg pB regB b2 (b2 + pB.length + 1) (b2 + pB.length + 2) ++
          [.haltConst false, .haltConst true]) := by
      simp [P, composeFnDeciderProg, regB, b1, b2, List.append_assoc]
    rw [hPsplit, hget]; rfl
  have hP_b1s : P[b1 + 1]? = some (.setFlag false b2) := by
    have hget := getElem?_block (redirectProg g.prog 0 0 b1 b1)
      [.copyReg 0 regB (b1 + 1), .setFlag false b2]
      (redirectProg pB regB b2 (b2 + pB.length + 1) (b2 + pB.length + 2) ++
        [.haltConst false, .haltConst true]) (idx := b1 + 1) (i := 1) (by simp [b1]) (by simp)
    have hPsplit : P = redirectProg g.prog 0 0 b1 b1 ++
        [.copyReg 0 regB (b1 + 1), .setFlag false b2] ++
        (redirectProg pB regB b2 (b2 + pB.length + 1) (b2 + pB.length + 2) ++
          [.haltConst false, .haltConst true]) := by
      simp [P, composeFnDeciderProg, regB, b1, b2, List.append_assoc]
    rw [hPsplit, hget]; rfl
  have hcodeB : ∀ i (hi : i < pB.length),
      P[b2 + i]? = some (redirectInstr pB.length regB b2 (b2 + pB.length + 1)
        (b2 + pB.length + 2) (pB[i]'hi)) := by
    intro i hi
    have hget := getElem?_block
      (redirectProg g.prog 0 0 b1 b1 ++ [.copyReg 0 regB (b1 + 1), .setFlag false b2])
      (redirectProg pB regB b2 (b2 + pB.length + 1) (b2 + pB.length + 2))
      [.haltConst false, .haltConst true] (idx := b2 + i) (i := i)
      (by simp [b1, b2]) (by simp; omega)
    have hPsplit : P = (redirectProg g.prog 0 0 b1 b1 ++
        [.copyReg 0 regB (b1 + 1), .setFlag false b2]) ++
        redirectProg pB regB b2 (b2 + pB.length + 1) (b2 + pB.length + 2) ++
        [.haltConst false, .haltConst true] := by
      simp [P, composeFnDeciderProg, regB, b1, b2, List.append_assoc]
    rw [hPsplit, hget]
    simp only [redirectProg]
    rw [List.getElem?_append_left (by simp [hi]), List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl
  have hfallB : P[b2 + pB.length]? = some (.setFlag false (b2 + pB.length + 1)) := by
    have hget := getElem?_block
      (redirectProg g.prog 0 0 b1 b1 ++ [.copyReg 0 regB (b1 + 1), .setFlag false b2])
      (redirectProg pB regB b2 (b2 + pB.length + 1) (b2 + pB.length + 2))
      [.haltConst false, .haltConst true] (idx := b2 + pB.length) (i := pB.length)
      (by simp [b1, b2]) (by simp)
    have hPsplit : P = (redirectProg g.prog 0 0 b1 b1 ++
        [.copyReg 0 regB (b1 + 1), .setFlag false b2]) ++
        redirectProg pB regB b2 (b2 + pB.length + 1) (b2 + pB.length + 2) ++
        [.haltConst false, .haltConst true] := by
      simp [P, composeFnDeciderProg, regB, b1, b2, List.append_assoc]
    rw [hPsplit, hget]
    simp [redirectProg]
  let st2 : OracleWordState :=
    { st1 with
      pc := b1 + 1
      regs := setReg st1.regs regB (g.fn x)
      stepsUsed := st1.stepsUsed + (1 + (g.fn x).length) }
  let st3 : OracleWordState :=
    { st2 with
      pc := b2
      flag := false
      stepsUsed := st2.stepsUsed + 1 }
  have hreg3 : ∀ r, getReg st3.regs (r + regB) = getReg (initState (g.fn x)).regs r := by
    intro r
    cases r with
    | zero => rw [Nat.zero_add]; exact getReg_setReg_self st1.regs regB (g.fn x)
    | succ r' =>
        have hne : r' + 1 + regB ≠ regB := by omega
        rw [show st3.regs = setReg st1.regs regB (g.fn x) from rfl, getReg_setReg_ne _ hne,
          hreg1_hi (r' + 1) (by omega)]
        simp [initState, getReg]
  have hsubB := runOracleProgAux_subroutine pB P hfreeB emptyOracle regB b2
    (b2 + pB.length + 1) (b2 + pB.length + 2) hcodeB hfallB tb (initState (g.fn x)) st3
    (1 + extra1) (B (g.fn x)) (by simp [st3, initState]) rfl hreg3 (hdecB (g.fn x))
  obtain ⟨stEnd, extra2, hrun2, hpcE, -, -, -, -⟩ := hsubB
  unfold evalOracleProg runOracleProg
  rw [show tg + tb + (g.fn x).length + 5 = tg + 1 + (tb + (g.fn x).length + 4) by omega, hrun1]
  rw [show tb + (g.fn x).length + 4 + extra1 = (tb + (g.fn x).length + 3 + extra1) + 1 by omega,
    runOracleProgAux_succ]
  have hcost1 : stepCost st1.regs (.copyReg 0 regB (b1 + 1)) = 1 + (g.fn x).length := by
    simp [stepCost, hreg1_0]
  simp only [stepOracleProg, hpc1_eq, hP_b1, hcost1,
    show ¬ (tb + (g.fn x).length + 3 + extra1 + 1 < 1 + (g.fn x).length) by omega, ↓reduceIte]
  have hst2_eq : ({ st1 with
      pc := b1 + 1
      regs := setReg st1.regs regB (getReg st1.regs 0)
      stepsUsed := st1.stepsUsed + (1 + (g.fn x).length) } : OracleWordState) = st2 := by
    simp [st2, hreg1_0]
  have hst2_pc : st2.pc = b1 + 1 := rfl
  rw [hst2_eq, show tb + (g.fn x).length + 3 + extra1 + 1 - (1 + (g.fn x).length) =
    (tb + 2 + extra1) + 1 by omega, runOracleProgAux_succ]
  simp only [stepOracleProg, hst2_pc, hP_b1s, stepCost, show ¬ (tb + 2 + extra1 + 1 < 1) by omega,
    ↓reduceIte]
  have hst3_eq : ({ st2 with pc := b2, flag := false, stepsUsed := st2.stepsUsed + 1 } :
      OracleWordState) = st3 := rfl
  rw [hst3_eq, show tb + 2 + extra1 + 1 - 1 = tb + 1 + (1 + extra1) by omega, hrun2, hg x]
  cases hBval : B (g.fn x)
  · rw [hBval] at hpcE
    have hg0 : P[stEnd.pc]? = some (.haltConst false) := by
      rw [hpcE]
      have hget := getElem?_block
        (redirectProg g.prog 0 0 b1 b1 ++ [.copyReg 0 regB (b1 + 1), .setFlag false b2] ++
          redirectProg pB regB b2 (b2 + pB.length + 1) (b2 + pB.length + 2))
        [.haltConst false, .haltConst true] [] (idx := b2 + pB.length + 1) (i := 0)
        (by simp [b1, b2]; omega) (by decide)
      simpa [P, composeFnDeciderProg, regB, b1, b2, List.append_assoc] using hget
    rw [show 1 + extra1 + extra2 = (extra1 + extra2) + 1 by omega, runOracleProgAux_succ]
    simp [stepOracleProg, hg0, stepCost]
  · rw [hBval] at hpcE
    have hg1 : P[stEnd.pc]? = some (.haltConst true) := by
      rw [hpcE]
      have hget := getElem?_block
        (redirectProg g.prog 0 0 b1 b1 ++ [.copyReg 0 regB (b1 + 1), .setFlag false b2] ++
          redirectProg pB regB b2 (b2 + pB.length + 1) (b2 + pB.length + 2))
        [.haltConst false, .haltConst true] [] (idx := b2 + pB.length + 2) (i := 1)
        (by simp [b1, b2]; omega) (by decide)
      simpa [P, composeFnDeciderProg, regB, b1, b2, List.append_assoc] using hget
    rw [show 1 + extra1 + extra2 = (extra1 + extra2) + 1 by omega, runOracleProgAux_succ]
    simp [stepOracleProg, hg1, stepCost]

/-- Every preimage fiber `{x | g.fn x = y}` of a `PolyTimeFn` is decidable in `InP`. -/
theorem inP_fiber_of_polyTimeFn (g : PolyTimeFn) (y : Word) :
    InP (fun x => g.fn x == y) :=
  inP_of_manyOneReduces ⟨g, fun _ => rfl⟩ (inP_eqConstWord y)

/-! ## Section 5: Lynch's `DTIME(f)` Complexity Cores, `a.e.` Difficulty, and Bi-Immunity -/

/-- A clocked oracle-free program `prog` is consistent with `L` at time bound `f` if every halting
output within `f(|x|)` steps agrees with `L x`. -/
def IsConsistentDTIME (f : ℕ → ℕ) (L : Lang) (prog : OracleWordProg) : Prop :=
  IsOracleFree prog ∧
    ∀ (x : Word) (b : Bool), evalOracleProg prog emptyOracle x (f x.length) = some b → b = L x

/-- **Lynch's clocked `DTIME(f)`-complexity core:** an infinite set `C` on which every `DTIME(f)`
program consistent with `L` halts on only finitely many inputs from `C`. -/
def IsDTIMECore (f : ℕ → ℕ) (L : Lang) (C : Set Word) : Prop :=
  C.Infinite ∧
    ∀ prog : OracleWordProg, IsConsistentDTIME f L prog →
      {x : Word | x ∈ C ∧ (evalOracleProg prog emptyOracle x (f x.length)).isSome}.Finite

/-- **Lynch's clocked `P`-complexity core:** `C` is a `DTIME(c*(n+1)^k)` core for every polynomial. -/
def IsPCore (L : Lang) (C : Set Word) : Prop :=
  C.Infinite ∧
    ∀ (c k : ℕ) (prog : OracleWordProg),
      IsConsistentDTIME (fun n => c * (n + 1) ^ k) L prog →
      {x : Word | x ∈ C ∧
        (evalOracleProg prog emptyOracle x (c * (x.length + 1) ^ k)).isSome}.Finite

/-- **`a.e.` `DTIME(f)`-hardness (`IsDTIMEHardAE`):** every clocked `DTIME(f)` program consistent
with `L` halts on only finitely many inputs in `Σ*`. -/
def IsDTIMEHardAE (f : ℕ → ℕ) (L : Lang) : Prop :=
  ∀ prog : OracleWordProg, IsConsistentDTIME f L prog →
    {x : Word | (evalOracleProg prog emptyOracle x (f x.length)).isSome}.Finite

/-- Whole-domain clocked `DTIME(f)`-complexity core (`Set.univ` is a `DTIME(f)` core for `L`). -/
def IsWholeDomainCore (f : ℕ → ℕ) (L : Lang) : Prop :=
  IsDTIMECore f L Set.univ

/-- **Three-valued partial `DTIME(f)` complexity core:** an infinite set `C` on which every
`DTIME(f)`-computable partial decider `(H, V)` consistent with `L` halts (`H x = true`) on only
finitely many inputs in `C`. -/
def IsPartialDTIMECore (f : ℕ → ℕ) (L : Lang) (C : Set Word) : Prop :=
  C.Infinite ∧
    ∀ H V : Lang, InDTIME f H → InDTIME f V →
      (∀ x : Word, H x = true → V x = L x) →
      {x : Word | x ∈ C ∧ H x = true}.Finite

/-- **Three-valued partial `P`-complexity core** (Lynch 1975 / Balcázar–Schöning 1985). -/
def IsPartialPCore (L : Lang) (C : Set Word) : Prop :=
  C.Infinite ∧
    ∀ H V : Lang, InP H → InP V →
      (∀ x : Word, H x = true → V x = L x) →
      {x : Word | x ∈ C ∧ H x = true}.Finite

/-- Whole-domain partial `P`-complexity core (`Set.univ` is a partial `P`-core for `L`). -/
def IsWholeDomainPartialPCore (L : Lang) : Prop :=
  IsPartialPCore L Set.univ

/-- **`DTIME(f)`-bi-immunity:** both `L` and `Lᶜ` are infinite, and no infinite `S ∈ DTIME(f)` is
contained in `L` or in `Lᶜ`. -/
def IsBiImmuneDTIME (f : ℕ → ℕ) (L : Lang) : Prop :=
  {x : Word | L x = true}.Infinite ∧
  {x : Word | L x = false}.Infinite ∧
  (∀ S : Lang, InDTIME f S → (∀ x, S x = true → L x = true) → {x : Word | S x = true}.Finite) ∧
  (∀ S : Lang, InDTIME f S → (∀ x, S x = true → L x = false) → {x : Word | S x = true}.Finite)

/-- **`P`-bi-immunity:** both `L` and `Lᶜ` are infinite, and no infinite `S ∈ P` is contained in
`L` or in `Lᶜ`. -/
def IsPBiImmune (L : Lang) : Prop :=
  {x : Word | L x = true}.Infinite ∧
  {x : Word | L x = false}.Infinite ∧
  (∀ S : Lang, InP S → (∀ x, S x = true → L x = true) → {x : Word | S x = true}.Finite) ∧
  (∀ S : Lang, InP S → (∀ x, S x = true → L x = false) → {x : Word | S x = true}.Finite)

/-- `Set.univ : Set Word` is infinite. -/
theorem set_univ_word_infinite : (Set.univ : Set Word).Infinite := by
  rw [set_infinite_iff_forall_exists_ge]
  intro N
  exact ⟨List.replicate N false, Set.mem_univ _, by simp⟩

/-- Whole-domain clocked core is equivalent to `IsDTIMEHardAE`. -/
theorem isWholeDomainCore_iff_isDTIMEHardAE (f : ℕ → ℕ) (L : Lang) :
    IsWholeDomainCore f L ↔ IsDTIMEHardAE f L := by
  constructor
  · intro h prog hcons
    simpa [Set.mem_univ] using h.2 prog hcons
  · intro h
    refine ⟨set_univ_word_infinite, fun prog hcons => ?_⟩
    simpa [Set.mem_univ] using h prog hcons

/-- Convert a total `OracleWordProg` deciding `S` into a partial program that halts with `out` when
`S x = true` and enters a 1-instruction infinite self-loop when `S x = false`. -/
def partializeProg (prog : OracleWordProg) (out : Bool) : OracleWordProg :=
  let loopPC := prog.length + 1
  let haltPC := prog.length + 2
  redirectProg prog 0 0 loopPC haltPC ++ [.setFlag false loopPC, .haltConst out]

/-- `partializeProg` preserves oracle-freeness. -/
theorem isOracleFree_partializeProg {prog : OracleWordProg} (hfree : IsOracleFree prog)
    (out : Bool) : IsOracleFree (partializeProg prog out) := by
  intro ins hmem q f t heq
  simp only [partializeProg, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with h | rfl | rfl
  · exact isOracleFree_redirectProg hfree 0 0 _ _ ins h q f t heq
  · cases heq
  · cases heq

private theorem run_selfLoop_none (P : OracleWordProg) (O : Lang) (loopPC : ℕ)
    (hloop : P[loopPC]? = some (.setFlag false loopPC)) :
    ∀ (budget : ℕ) (st : OracleWordState),
      st.pc = loopPC → (runOracleProgAux P O budget st).output = none := by
  intro budget
  induction budget with
  | zero =>
      intro st hpc
      unfold runOracleProgAux
      rw [hpc, hloop]
  | succ b ih =>
      intro st hpc
      rw [runOracleProgAux_succ]
      simp only [stepOracleProg, hpc, hloop, stepCost, show ¬ (b + 1 < 1) by omega, ↓reduceIte]
      exact ih _ rfl

/-- Any clocked whole-domain core `IsWholeDomainCore (fun n => f n + 2) L` rules out every infinite
`DTIME(f)` monochromatic subset of `L` or `Lᶜ`. -/
theorem isWholeDomainCore_implies_monochromatic_finite {f : ℕ → ℕ} {L : Lang}
    (hcore : IsWholeDomainCore (fun n => f n + 2) L) :
    (∀ S : Lang, InDTIME f S → (∀ x, S x = true → L x = true) → {x : Word | S x = true}.Finite) ∧
    (∀ S : Lang, InDTIME f S → (∀ x, S x = true → L x = false) → {x : Word | S x = true}.Finite) := by
  have hgen : ∀ (out : Bool) (S : Lang), InDTIME f S →
      (∀ x, S x = true → L x = out) → {x : Word | S x = true}.Finite := by
    intro out S ⟨prog, hfree, hdec⟩ hsub
    set P := partializeProg prog out
    set loopPC := prog.length + 1
    set haltPC := prog.length + 2
    have hcode : ∀ i (hi : i < prog.length),
        P[0 + i]? = some (redirectInstr prog.length 0 0 loopPC haltPC (prog[i]'hi)) := by
      intro i hi
      simp only [Nat.zero_add, P, partializeProg, redirectProg, List.append_assoc]
      rw [List.getElem?_append_left (by simp [hi]), List.getElem?_map, List.getElem?_eq_getElem hi]
      rfl
    have hfall : P[0 + prog.length]? = some (.setFlag false loopPC) := by
      simp only [Nat.zero_add, P, partializeProg, redirectProg, List.append_assoc]
      rw [List.getElem?_append_right (by simp)]
      simp [loopPC]
    have hloop : P[loopPC]? = some (.setFlag false loopPC) := by
      unfold P partializeProg
      rw [List.getElem?_append_right (by simp [loopPC])]
      simp [loopPC]
    have hhalt : P[haltPC]? = some (.haltConst out) := by
      unfold P partializeProg
      rw [List.getElem?_append_right (by simp [haltPC])]
      simp [haltPC]
    have hcons : IsConsistentDTIME (fun n => f n + 2) L P := by
      refine ⟨isOracleFree_partializeProg hfree out, fun x b hb => ?_⟩
      have hsubRun := runOracleProgAux_subroutine prog P hfree emptyOracle 0 0 loopPC haltPC
        hcode hfall (f x.length) (initState x) (initState x) 1 (S x)
        (by simp [initState]) rfl (fun _ => rfl) (hdec x)
      obtain ⟨stEnd, extra, hrun, hpcE, -, -, -, -⟩ := hsubRun
      unfold evalOracleProg runOracleProg at hb
      dsimp only at hb
      rw [show f x.length + 2 = f x.length + 1 + 1 by omega, hrun] at hb
      cases hSx : S x
      · rw [hSx] at hpcE
        have hnone := run_selfLoop_none P emptyOracle loopPC hloop (1 + extra) stEnd hpcE
        rw [hnone] at hb
        cases hb
      · rw [hSx] at hpcE
        rw [show 1 + extra = extra + 1 by omega, runOracleProgAux_succ] at hb
        simp only [stepOracleProg, hpcE, hhalt, stepCost, show ¬ (extra + 1 < 1) by omega,
          ↓reduceIte] at hb
        have hout : out = b := Option.some.inj hb
        rw [← hout, hsub x hSx]
    have hfin := hcore.2 P hcons
    refine hfin.subset (fun x hx => ?_)
    refine ⟨Set.mem_univ x, ?_⟩
    have hsubRun := runOracleProgAux_subroutine prog P hfree emptyOracle 0 0 loopPC haltPC
      hcode hfall (f x.length) (initState x) (initState x) 1 (S x)
      (by simp [initState]) rfl (fun _ => rfl) (hdec x)
    obtain ⟨stEnd, extra, hrun, hpcE, -, -, -, -⟩ := hsubRun
    have hSx : S x = true := hx
    rw [hSx] at hpcE
    unfold evalOracleProg runOracleProg
    dsimp only
    rw [show f x.length + 2 = f x.length + 1 + 1 by omega, hrun,
      show 1 + extra = extra + 1 by omega, runOracleProgAux_succ]
    simp [stepOracleProg, hpcE, hhalt, stepCost]
  exact ⟨hgen true, hgen false⟩

/-- **Exact Balcázar–Schöning / Lynch Equivalence (`isWholeDomainPartialPCore_iff_isPBiImmune`):**
A language `L` has the entire domain `Σ*` as a three-valued partial `P`-complexity core if and only
if `L` is `P`-bi-immune. -/
theorem isWholeDomainPartialPCore_iff_isPBiImmune (L : Lang) :
    IsWholeDomainPartialPCore L ↔ IsPBiImmune L := by
  constructor
  · intro hcore
    have hmono : ∀ (out : Bool) (S : Lang), InP S →
        (∀ x, S x = true → L x = out) → {x : Word | S x = true}.Finite := by
      intro out S hS hsub
      have hfin := hcore.2 S (fun _ => out) hS (inP_const out) (fun x hx => (hsub x hx).symm)
      simpa [Set.mem_univ] using hfin
    have hinfT : {x : Word | L x = true}.Infinite := by
      intro hfin
      have hP : InP (complLang L) := inP_of_cofinite (by
        convert hfin using 1; ext x; simp [complLang])
      have hcfin := hmono false (complLang L) hP (fun x hx => by simpa [complLang] using hx)
      have huniv : (Set.univ : Set Word) ⊆ {x | L x = true} ∪ {x | complLang L x = true} := by
        intro x _
        cases hLx : L x
        · exact Or.inr (by simp [complLang, hLx])
        · exact Or.inl hLx
      exact set_univ_word_infinite ((hfin.union hcfin).subset huniv)
    have hinfF : {x : Word | L x = false}.Infinite := by
      intro hfin
      have hP : InP L := inP_of_cofinite hfin
      have htfin := hmono true L hP (fun _ hx => hx)
      have huniv : (Set.univ : Set Word) ⊆ {x | L x = true} ∪ {x | L x = false} := by
        intro x _
        cases hLx : L x
        · exact Or.inr hLx
        · exact Or.inl hLx
      exact set_univ_word_infinite ((htfin.union hfin).subset huniv)
    exact ⟨hinfT, hinfF, hmono true, hmono false⟩
  · rintro ⟨_, _, hpos, hneg⟩
    refine ⟨set_univ_word_infinite, fun H V hH hV hcons => ?_⟩
    let S₁ : Lang := fun x => H x && V x
    let S₀ : Lang := fun x => H x && !V x
    have hS₁ : InP S₁ := inP_and hH hV
    have hS₀ : InP S₀ := inP_and hH (inP_compl hV)
    have hf₁ : {x : Word | S₁ x = true}.Finite :=
      hpos S₁ hS₁ (fun x hx => by
        simp only [S₁, Bool.and_eq_true] at hx
        exact (hcons x hx.1).symm.trans hx.2)
    have hf₀ : {x : Word | S₀ x = true}.Finite :=
      hneg S₀ hS₀ (fun x hx => by
        simp only [S₀, Bool.and_eq_true, Bool.not_eq_true'] at hx
        exact (hcons x hx.1).symm.trans hx.2)
    refine (hf₁.union hf₀).subset (fun x hx => ?_)
    have hHx : H x = true := hx.2
    cases hVx : V x
    · exact Or.inr (by simp [S₀, hHx, hVx])
    · exact Or.inl (by simp [S₁, hHx, hVx])

/-- Every `P`-bi-immune language has every infinite set `C` as a partial `P`-complexity core. -/
theorem isPBiImmune_implies_isPartialPCore {L : Lang} (hbi : IsPBiImmune L)
    {C : Set Word} (hC : C.Infinite) : IsPartialPCore L C := by
  have hwhole := (isWholeDomainPartialPCore_iff_isPBiImmune L).mpr hbi
  refine ⟨hC, fun H V hH hV hcons => (hwhole.2 H V hH hV hcons).subset (fun x hx => ⟨Set.mem_univ x, hx.2⟩)⟩

/-- No `P`-bi-immune language belongs to `InP`. -/
theorem isPBiImmune_not_inP {L : Lang} (hbi : IsPBiImmune L) : ¬ InP L := by
  intro hP
  exact hbi.1 (hbi.2.2.1 L hP (fun _ hx => hx))

/-- Monotonicity of `IsBiImmuneDTIME` downward in the time bound. -/
theorem isBiImmuneDTIME_mono {t f : ℕ → ℕ} {L : Lang} (hle : ∀ n, t n ≤ f n)
    (hbi : IsBiImmuneDTIME f L) : IsBiImmuneDTIME t L :=
  ⟨hbi.1, hbi.2.1,
    fun S hS hsub => hbi.2.2.1 S (inDTIME_mono hle hS) hsub,
    fun S hS hsub => hbi.2.2.2 S (inDTIME_mono hle hS) hsub⟩

/-- If `f` eventually dominates every polynomial and `L` has `Set.univ` as a clocked `DTIME(f)`
core (with both `L` and `Lᶜ` infinite), then `L` is `P`-bi-immune. -/
theorem isWholeDomainCore_implies_isPBiImmune {f : ℕ → ℕ} {L : Lang}
    (hdom : ∀ c k : ℕ, ∃ N : ℕ, ∀ n ≥ N, c * (n + 1) ^ k + 2 ≤ f n)
    (hinfT : {x : Word | L x = true}.Infinite)
    (hinfF : {x : Word | L x = false}.Infinite)
    (hcore : IsWholeDomainCore f L) : IsPBiImmune L := by
  have hgen : ∀ (out : Bool) (S : Lang), InP S →
      (∀ x, S x = true → L x = out) → {x : Word | S x = true}.Finite := by
    intro out S ⟨c, k, prog, hfree, hdec⟩ hsub
    set P := partializeProg prog out
    set loopPC := prog.length + 1
    set haltPC := prog.length + 2
    have hcode : ∀ i (hi : i < prog.length),
        P[0 + i]? = some (redirectInstr prog.length 0 0 loopPC haltPC (prog[i]'hi)) := by
      intro i hi
      simp only [Nat.zero_add, P, partializeProg, redirectProg, List.append_assoc]
      rw [List.getElem?_append_left (by simp [hi]), List.getElem?_map, List.getElem?_eq_getElem hi]
      rfl
    have hfall : P[0 + prog.length]? = some (.setFlag false loopPC) := by
      simp only [Nat.zero_add, P, partializeProg, redirectProg, List.append_assoc]
      rw [List.getElem?_append_right (by simp)]
      simp [loopPC]
    have hloop : P[loopPC]? = some (.setFlag false loopPC) := by
      unfold P partializeProg
      rw [List.getElem?_append_right (by simp [loopPC])]
      simp [loopPC]
    have hhalt : P[haltPC]? = some (.haltConst out) := by
      unfold P partializeProg
      rw [List.getElem?_append_right (by simp [haltPC])]
      simp [haltPC]
    have hP_eval : ∀ (x : Word) (t : ℕ), c * (x.length + 1) ^ k + 2 ≤ t →
        evalOracleProg P emptyOracle x t = if S x then some out else none := by
      intro x t ht
      have hsubRun := runOracleProgAux_subroutine prog P hfree emptyOracle 0 0 loopPC haltPC
        hcode hfall (c * (x.length + 1) ^ k) (initState x) (initState x)
        (t - (c * (x.length + 1) ^ k + 1)) (S x) (by simp [initState]) rfl (fun _ => rfl) (hdec x)
      obtain ⟨stEnd, extra, hrun, hpcE, -, -, -, -⟩ := hsubRun
      unfold evalOracleProg runOracleProg
      rw [show t = c * (x.length + 1) ^ k + 1 + (t - (c * (x.length + 1) ^ k + 1)) by omega, hrun]
      cases hSx : S x
      · rw [hSx] at hpcE
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact run_selfLoop_none P emptyOracle loopPC hloop _ stEnd hpcE
      · rw [hSx] at hpcE
        simp only [↓reduceIte]
        rw [show t - (c * (x.length + 1) ^ k + 1) + extra =
          (t - (c * (x.length + 1) ^ k + 2) + extra) + 1 by omega, runOracleProgAux_succ]
        simp [stepOracleProg, hpcE, hhalt, stepCost]
    have hcons : IsConsistentDTIME f L P := by
      refine ⟨isOracleFree_partializeProg hfree out, fun x b hb => ?_⟩
      let big := max (f x.length) (c * (x.length + 1) ^ k + 2)
      have hb' := evalOracleProg_mono (le_max_left (f x.length) (c * (x.length + 1) ^ k + 2)) hb
      rw [hP_eval x big (le_max_right (f x.length) (c * (x.length + 1) ^ k + 2))] at hb'
      cases hSx : S x
      · simp [hSx] at hb'
      · simp only [hSx, ↓reduceIte] at hb'
        have hout : out = b := Option.some.inj hb'
        rw [← hout, hsub x hSx]
    have hfin := hcore.2 P hcons
    obtain ⟨N, hN⟩ := hdom c k
    have hsmall : {x : Word | x.length < N}.Finite :=
      (set_finite_iff_exists_length_bound _).mpr ⟨N, fun _ hx => hx⟩
    refine (hsmall.union hfin).subset (fun x hx => ?_)
    by_cases hlt : x.length < N
    · exact Or.inl hlt
    · right
      refine ⟨Set.mem_univ x, ?_⟩
      have hge : N ≤ x.length := by omega
      rw [hP_eval x (f x.length) (hN x.length hge)]
      have hSx : S x = true := hx
      simp [hSx]
  exact ⟨hinfT, hinfF, hgen true, hgen false⟩

/-! ## Section 6: Sparse and Tally Languages -/

/-- A language `S` is **sparse** if its cumulative census up to length `n` is polynomially bounded:
`∃ c d, ∀ n, |(wordsUpTo n).filter S| ≤ c * (n + 1) ^ d`. -/
def IsSparse (S : Lang) : Prop :=
  ∃ c d : ℕ, ∀ n : ℕ, ((wordsUpTo n).filter S).length ≤ c * (n + 1) ^ d

/-- A language `S` is **tally** if every accepted word consists solely of `false` (`0`) bits. -/
def IsTally (S : Lang) : Prop :=
  ∀ w : Word, S w = true → ∀ b ∈ w, b = false

/-- Exact length slice census is bounded by cumulative census up to length `n`. -/
theorem wordsOfLen_filter_le_wordsUpTo_filter (S : Lang) (n : ℕ) :
    ((wordsOfLen n).filter S).length ≤ ((wordsUpTo n).filter S).length := by
  cases n with
  | zero => exact le_refl _
  | succ m =>
      simp only [wordsUpTo, List.filter_append, List.length_append]
      omega

/-- Every tally word of length `n` equals `List.replicate n false`. -/
theorem eq_replicate_false_of_tally {S : Lang} (hT : IsTally S) {w : Word} (hw : S w = true) :
    w = List.replicate w.length false := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.getElem_replicate]
  exact hT w hw w[i] (List.getElem_mem hi)

/-- A tally language accepts at most `1` word of any fixed length `n`. -/
theorem tally_wordsOfLen_card_le_one {S : Lang} (hT : IsTally S) (n : ℕ) :
    ((wordsOfLen n).filter S).length ≤ 1 := by
  have hnodup : ((wordsOfLen n).filter S).Nodup := (wordsOfLen_nodup n).filter S
  cases h : (wordsOfLen n).filter S with
  | nil => simp
  | cons a rest =>
      cases rest with
      | nil => simp
      | cons b tl =>
          exfalso
          have ha_mem : a ∈ (wordsOfLen n).filter S := by rw [h]; exact List.mem_cons_self
          have hb_mem : b ∈ (wordsOfLen n).filter S := by
            rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
          simp only [List.mem_filter, mem_wordsOfLen_iff] at ha_mem hb_mem
          have ha_eq : a = List.replicate n false := by
            simpa [ha_mem.1] using eq_replicate_false_of_tally hT ha_mem.2
          have hb_eq : b = List.replicate n false := by
            simpa [hb_mem.1] using eq_replicate_false_of_tally hT hb_mem.2
          rw [h] at hnodup
          have hne : a ≠ b := fun heq => (List.nodup_cons.mp hnodup).1 (heq ▸ List.mem_cons_self)
          exact hne (ha_eq.trans hb_eq.symm)

/-- Every tally language is sparse (`≤ n + 1` accepted words of length `≤ n`). -/
theorem isTally_implies_isSparse {S : Lang} (hT : IsTally S) : IsSparse S := by
  refine ⟨1, 1, fun n => ?_⟩
  simp only [Nat.one_mul, Nat.pow_one]
  induction n with
  | zero =>
      have h := tally_wordsOfLen_card_le_one hT 0
      simpa [wordsUpTo, wordsOfLen] using h
  | succ m ih =>
      simp only [wordsUpTo, List.filter_append, List.length_append]
      have h := tally_wordsOfLen_card_le_one hT (m + 1)
      omega

end PNP.Lynch75
