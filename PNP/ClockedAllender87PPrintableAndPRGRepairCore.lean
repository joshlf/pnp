/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.Allender87PRGAndKolmDistCore
import PNP.Allender87SparsePPrintableCore
import PNP.Allender87PRGConsequencesAndSharpnessTheorem
import PNP.PRGConsequencesAllender87Atlas
import PNP.BinaryMachine
import PNP.HeytingFPBinaryBridge
import PNP.ClockedSearch

/-!
# Clocked `BinaryMachine` Repair for Allender (`1987`) `P`-Printability, `PRG`s, and `K^t`

This module provides an additive, zero-tracked-edit soundness audit and clocked `BinaryMachine`
repair for the unclocked `PPrinter`, `BoundedIndexDecoder`, `PRGFamily`, and `Decompressor`
carriers in `PNP.Allender87SparsePPrintableCore`, `PNP.Allender87PRGAndKolmDistCore`, and
`PNP.Allender87PRGConsequencesAndSharpnessTheorem` (**Eric W. Allender**, *STOC 1987*, pp. 151–159,
`https://doi.org/10.1145/28395.28412`; *J. Comput. System Sci.* 39(1):101–124, 1989):

1. **Legacy Unclocked Collapse Refutations (`Section 1`):**
   - `PPrinter.enum` and `BoundedIndexDecoder.decode` are unclocked Lean functions decoupled from
     any machine model, collapsing `IsPPrintable` and `IsSparseAndIndexCompressible` onto all
     `IsPolySparse` languages (`allender87_legacy_all_polySparse_collapse`), including arbitrary
     non-computable singleton oracle sets (`allender87_legacy_arbitrary_sparse_oracle_isPPrintable`).
   - `PRGFamily.timeBound` and `Decompressor.time` are unverified `ℕ` labels accepting `0` for
     arbitrary functions (`allender87_legacy_prgFamily_timeBound_zero`,
     `allender87_legacy_universal_zero_time_decompressor`).

2. **Tape Word-Length Invariant & Prefix-Free Fixed-Width List Codec (`Section 2`):**
   - Proves `evalTransducer_length_le`: `evalTransducer p input fuel = some w → w.length ≤
     input.length + fuel`, mechanically discharging `length_le_steps` without an extra axiom.
   - Defines `encodeWordListFixed n` / `decodeWordListFixed n` using `bitsOfFin` with exact
     round-trip `decodeWordListFixed_encodeWordListFixed` and length bound
     `decodeWordListFixed_length_le_fuel`.

3. **Clocked `Type 0` Carriers & Physical Equivalence (`Section 3`):**
   - `ClockedPPrinter`, `ClockedBoundedIndexDecoder`, `ClockedPRGFamily`, and `ClockedDecompressor`
     backed directly by `BinaryMachine.Program` and `evalTransducer`, with uniform polynomial-time
     `CorePolyTimeFn` / `BMPolyTimeFn` compilers proving
     `IsClockedPPrintable L ↔ IsSparseAndClockedIndexCompressible L`.

4. **Anti-Collapse & Concrete 4-State Witness (`Section 4`):**
   - Finite pigeonhole separation (`clockedPPrinter_finite_pigeonhole_singleton_miss`), Cantor
     diagonal separation (`exists_polySparse_not_clockedPPrintable`), zero-step blindness for
     `ClockedPPrinter` / `ClockedPRGFamily` / `ClockedDecompressor`, and concrete 4-state witness
     `evenLengthOnesTallyProg` proving `IsClockedPPrintable evenLengthOnesTally`.

5. **Re-Anchored Allender (`1987`) Consequences & Atlas Bridges (`Section 5`):**
   - Re-proves `clocked_pPrintable_subset_kt_log`, `clocked_allender87_prg_misses_easy_sparse`,
     `clocked_allender87_prg_incompressible_complement`, `clocked_allender87_prg_implies_not_in_ppoly`,
     and `BPP` derandomization bridges onto `PNP.PRGConsequencesAllender87Atlas`.
-/

set_option autoImplicit false

namespace PNP.ClockedAllender87PPrintableAndPRGRepairCore

open PNP.Allender87PRGAndKolmDistCore
open PNP.Allender87SparsePPrintableCore
open PNP.Allender87PRGConsequencesAndSharpnessTheorem
open PNP.PRGConsequencesAllender87Atlas
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice
open PNP.ClockedSearch

/-! ## Section 1: Refutations of Unclocked Legacy `PPrinter`, `BoundedIndexDecoder`, `PRGFamily`, and `Decompressor` -/

section LegacyRefutations

/-- Singleton-at-`0` language modulated by an arbitrary Boolean oracle `oracle : ℕ → Bool`. -/
def singletonOracleLang (oracle : ℕ → Bool) : BitLang :=
  fun n x => decide (x.val = 0) && oracle n

/-- Every `singletonOracleLang oracle` has slice cardinality at most `1`, hence is polynomially sparse. -/
theorem singletonOracleLang_polySparse (oracle : ℕ → Bool) :
    IsPolySparse (singletonOracleLang oracle) := by
  refine ⟨1, 0, fun n => ?_⟩
  have hsub : slice (singletonOracleLang oracle) n ⊆ ({⟨0, Nat.two_pow_pos n⟩} : Finset (Fin (2 ^ n))) := by
    intro x hx
    rw [mem_slice_iff] at hx
    simp only [singletonOracleLang, Bool.and_eq_true, decide_eq_true_eq] at hx
    exact Finset.mem_singleton.mpr (Fin.ext hx.1)
  calc (slice (singletonOracleLang oracle) n).card
      ≤ ({⟨0, Nat.two_pow_pos n⟩} : Finset (Fin (2 ^ n))).card := Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton _
    _ ≤ 1 * (n + 1) ^ 0 + 1 := by simp

/-- Refutation of unclocked `PPrinter` and `BoundedIndexDecoder`: even for an arbitrary
uncomputable oracle `oracle : ℕ → Bool`, `singletonOracleLang oracle` trivially satisfies both
legacy `IsPPrintable` and `IsSparseAndIndexCompressible`. -/
theorem allender87_legacy_arbitrary_sparse_oracle_isPPrintable (oracle : ℕ → Bool) :
    IsPPrintable (singletonOracleLang oracle) ∧
    IsSparseAndIndexCompressible (singletonOracleLang oracle) := by
  let P : PPrinter :=
    { enum := fun n => if oracle n then [⟨0, Nat.two_pow_pos n⟩] else []
      steps := fun _ => 1
      polyC := 1
      polyK := 0
      length_le_steps := fun n => by cases oracle n <;> simp
      steps_le_poly := fun n => by simp }
  have hP : IsPrintedBy (singletonOracleLang oracle) P := fun n x => by
    simp only [P, singletonOracleLang, Bool.and_eq_true, decide_eq_true_eq]
    cases oracle n
    · simp
    · simp only [↓reduceIte, List.mem_singleton, and_true]
      exact ⟨fun hx => Fin.ext hx, fun hx => congrArg Fin.val hx⟩
  exact ⟨⟨P, hP⟩, (pPrintable_iff_sparse_and_compressible _).mp ⟨P, hP⟩⟩

/-- Refutation of unclocked `IsPPrintable` / `IsSparseAndIndexCompressible`: every
polynomially sparse `BitLang` collapses into both legacy classes regardless of computability. -/
theorem allender87_legacy_all_polySparse_collapse (L : BitLang) (hSparse : IsPolySparse L) :
    IsPPrintable L ∧ IsSparseAndIndexCompressible L := by
  have hP : IsPPrintable L := rankable_sparse_isPPrintable hSparse
  exact ⟨hP, (pPrintable_iff_sparse_and_compressible L).mp hP⟩

/-- `PPrinter.steps` has no operational tie to a Turing machine: any length-bounded list family
is accepted with `steps n = (enumFn n).length`. -/
theorem allender87_legacy_pprinter_decoupled_steps
    (enumFn : ∀ n : ℕ, List (Fin (2 ^ n))) (c k : ℕ)
    (hlen : ∀ n, (enumFn n).length ≤ c * (n + 1) ^ k + c) :
    ∃ P : PPrinter, P.enum = enumFn ∧ P.steps = (fun n => (enumFn n).length) :=
  ⟨{ enum := enumFn
     steps := fun n => (enumFn n).length
     polyC := c
     polyK := k
     length_le_steps := fun _ => le_rfl
     steps_le_poly := hlen }, rfl, rfl⟩

/-- Refutation of unclocked `PRGFamily.timeBound`: any seed-length function and any arbitrary
generator family `g` admit a legacy `PRGFamily` declaring `timeBound := fun _ => 0`. -/
theorem allender87_legacy_prgFamily_timeBound_zero
    (s : ℕ → ℕ) (g : ∀ n, Fin (2 ^ s n) → Fin (2 ^ n)) :
    ∃ G : PRGFamily, G.seedLen = s ∧ G.timeBound = (fun _ => 0) ∧
      ∃ h : G.seedLen = s, ∀ n, (congrFun h n ▸ G.gen n).eval = g n :=
  ⟨{ seedLen := s
     gen := fun n => ⟨g n⟩
     timeBound := fun _ => 0 }, rfl, rfl, rfl, fun _ => rfl⟩

/-- Refutation of unclocked `Decompressor.time`: any decompression map admits a legacy
`Decompressor` with `time := fun _ _ => 0`. -/
theorem allender87_legacy_decompressor_time_zero
    (d : ∀ n m : ℕ, Fin (2 ^ m) → Option (Fin (2 ^ n))) :
    ∃ U : Decompressor, U.decomp = d ∧ U.time = (fun _ _ => 0) :=
  ⟨{ decomp := d
     time := fun _ _ => 0 }, rfl, rfl⟩

/-- Zero-time universal collapse on legacy `Decompressor`: a `time = 0` identity decompressor
achieves `IsKtCompressible U n 0 x` for every `n` and every `x : Fin (2 ^ n)`. -/
theorem allender87_legacy_universal_zero_time_decompressor :
    ∃ U : Decompressor, (∀ n m, U.time n m = 0) ∧
      ∀ (n : ℕ) (x : Fin (2 ^ n)), IsKtCompressible U n 0 x := by
  let U : Decompressor :=
    { decomp := fun n m p => if h : m = n then some (h ▸ p) else none
      time := fun _ _ => 0 }
  refine ⟨U, fun _ _ => rfl, fun n x => ⟨n, x, le_rfl, le_rfl, ?_⟩⟩
  simp [U]

end LegacyRefutations

/-! ## Section 2: `evalTransducer_length_le` and Prefix-Free Fixed-Width List Codec -/

section EvalTransducerLengthAndCodec

/-- Total number of non-blank (`some _`) cells on a `BinaryMachine.TapeData`. -/
def tapeSomeCount (t : BinaryMachine.TapeData) : ℕ :=
  t.1.countP Option.isSome + (if t.2.1.isSome then 1 else 0) + t.2.2.countP Option.isSome

private theorem tapeSomeCount_left (t : BinaryMachine.TapeData) :
    tapeSomeCount (BinaryMachine.left t) = tapeSomeCount t := by
  rcases t with ⟨l, a, r⟩
  cases l with
  | nil =>
      simp only [BinaryMachine.left, tapeSomeCount, List.tail_nil, List.head?_nil,
        Option.getD_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        List.countP_nil, List.countP_cons, Nat.zero_add]
      cases a <;> simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
        ↓reduceIte] <;> omega
  | cons x xs =>
      simp only [BinaryMachine.left, tapeSomeCount, List.tail_cons, List.head?_cons,
        Option.getD_some, List.countP_cons]
      cases x <;> cases a <;> simp only [Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem tapeSomeCount_right (t : BinaryMachine.TapeData) :
    tapeSomeCount (BinaryMachine.right t) = tapeSomeCount t := by
  rcases t with ⟨l, a, r⟩
  cases r with
  | nil =>
      simp only [BinaryMachine.right, tapeSomeCount, List.head?_nil, Option.getD_none,
        Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.tail_nil,
        List.countP_nil, List.countP_cons]
  | cons y ys =>
      simp only [BinaryMachine.right, tapeSomeCount, List.head?_cons, Option.getD_some,
        List.tail_cons, List.countP_cons]
      cases a <;> cases y <;> simp only [Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem tapeSomeCount_write (s : BinaryMachine.Symbol) (t : BinaryMachine.TapeData) :
    tapeSomeCount (BinaryMachine.write s t) ≤ tapeSomeCount t + 1 := by
  rcases t with ⟨l, a, r⟩
  cases s <;> cases a <;> simp only [BinaryMachine.write, tapeSomeCount, Option.isSome_none,
    Option.isSome_some, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem tapeSomeCount_action {op : ℕ} {t t' : BinaryMachine.TapeData}
    (h : BinaryMachine.action op t = some t') :
    tapeSomeCount t' ≤ tapeSomeCount t + 1 := by
  unfold BinaryMachine.action at h
  split_ifs at h
  · cases h; rw [tapeSomeCount_left]; exact Nat.le_succ _
  · cases h; rw [tapeSomeCount_right]; exact Nat.le_succ _
  · cases h; exact tapeSomeCount_write none t
  · cases h; exact tapeSomeCount_write (some false) t
  · cases h; exact tapeSomeCount_write (some true) t

private theorem tapeSomeCount_step {p : BinaryMachine.Program} {c c' : BinaryMachine.Config}
    (h : BinaryMachine.step p c = some c') :
    tapeSomeCount c'.2 ≤ tapeSomeCount c.2 + 1 := by
  unfold BinaryMachine.step at h
  cases hl : BinaryMachine.lookup p c.1 c.2.2.1 with
  | none => simp [hl] at h
  | some ins =>
      simp only [hl, Option.bind_some] at h
      split_ifs at h with hlt
      rcases Option.map_eq_some_iff.mp h with ⟨t', ha, rfl⟩
      exact tapeSomeCount_action ha

private theorem tapeSomeCount_boundedRun (p : BinaryMachine.Program) (fuel : ℕ)
    (c : BinaryMachine.Config) :
    tapeSomeCount (BinaryMachine.boundedRun p fuel c).1.2 ≤ tapeSomeCount c.2 + fuel := by
  induction fuel with
  | zero => simp [BinaryMachine.boundedRun]
  | succ k ih =>
      rw [BinaryMachine.boundedRun_succ]
      unfold BinaryMachine.tick
      cases hs : BinaryMachine.step p (BinaryMachine.boundedRun p k c).1 with
      | none => exact le_trans ih (Nat.le_succ _)
      | some d =>
          have hst := tapeSomeCount_step hs
          dsimp only
          omega

private theorem countP_isSome_map_some (xs : List Bool) :
    (xs.map some).countP Option.isSome = xs.length := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp [ih]

private theorem tapeSomeCount_initial (input : BinaryMachine.Word) :
    tapeSomeCount (BinaryMachine.initial input).2 = input.length := by
  cases input with
  | nil => simp [BinaryMachine.initial, tapeSomeCount]
  | cons b bs =>
      simp only [BinaryMachine.initial, tapeSomeCount, List.map_cons, List.head?_cons,
        Option.getD_some, List.tail_cons, List.countP_nil, Option.isSome_some, ↓reduceIte,
        countP_isSome_map_some, List.length_cons]
      omega

private theorem readTapePrefix_length_le (xs : List BinaryMachine.Symbol) :
    (readTapePrefix xs).length ≤ xs.countP Option.isSome := by
  induction xs with
  | nil => simp [readTapePrefix]
  | cons s rest ih =>
      cases s with
      | none => simp [readTapePrefix]
      | some b =>
          simp only [readTapePrefix, List.length_cons, List.countP_cons, Option.isSome_some,
            ↓reduceIte]
          omega

/-- The length of `tapeWord t` never exceeds the number of non-blank cells `tapeSomeCount t`. -/
theorem tapeWord_length_le_tapeSomeCount (t : BinaryMachine.TapeData) :
    (tapeWord t).length ≤ tapeSomeCount t := by
  unfold tapeWord tapeSomeCount
  have hr := readTapePrefix_length_le (t.2.1 :: t.2.2)
  cases h : t.2.1 <;> simp only [List.countP_cons, h, Option.isSome_none, Option.isSome_some,
    Bool.false_eq_true, ↓reduceIte] at hr ⊢ <;> omega

/-- **Transducer Word-Length Invariant (`evalTransducer_length_le`):**
Any `BinaryMachine.Program` halting within `fuel` physical transitions on `input` outputs a word
of length at most `input.length + fuel`. -/
theorem evalTransducer_length_le (p : BinaryMachine.Program) (input : BinaryMachine.Word)
    (fuel : ℕ) {w : BinaryMachine.Word}
    (h : evalTransducer p input fuel = some w) :
    w.length ≤ input.length + fuel := by
  unfold evalTransducer haltWordOutput at h
  split_ifs at h with hh
  · injection h with hw
    rw [← hw]
    have h1 := tapeWord_length_le_tapeSomeCount
      (BinaryMachine.boundedRun p fuel (BinaryMachine.initial input)).1.2
    have h2 := tapeSomeCount_boundedRun p fuel (BinaryMachine.initial input)
    rw [tapeSomeCount_initial] at h2
    exact le_trans h1 h2

/-- Prefix-free fixed-width encoding of a list of `n`-bit words `Fin (2 ^ n)`:
`[] ↦ []`, `x :: xs ↦ true :: (bitsOfFin n x ++ encodeWordListFixed n xs)`. -/
def encodeWordListFixed (n : ℕ) : List (Fin (2 ^ n)) → BinaryMachine.Word
  | [] => []
  | x :: xs => true :: (bitsOfFin n x ++ encodeWordListFixed n xs)

/-- Exact prefix-free decoder inverse to `encodeWordListFixed n`. -/
def decodeWordListFixed (n : ℕ) : BinaryMachine.Word → List (Fin (2 ^ n))
  | [] => []
  | false :: _ => []
  | true :: rest =>
      if h : n ≤ rest.length then
        finOfBits (rest.take n) (List.length_take_of_le h) ::
          decodeWordListFixed n (rest.drop n)
      else
        []
termination_by w => w.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- Round-trip identity: `decodeWordListFixed n (encodeWordListFixed n xs) = xs`. -/
theorem decodeWordListFixed_encodeWordListFixed (n : ℕ) :
    ∀ xs : List (Fin (2 ^ n)), decodeWordListFixed n (encodeWordListFixed n xs) = xs
  | [] => by simp [encodeWordListFixed, decodeWordListFixed]
  | x :: xs => by
      unfold encodeWordListFixed
      rw [decodeWordListFixed]
      have hlen : n ≤ (bitsOfFin n x ++ encodeWordListFixed n xs).length := by
        simp [bitsOfFin_length]
      simp only [hlen, ↓reduceDIte]
      have htake : (bitsOfFin n x ++ encodeWordListFixed n xs).take n = bitsOfFin n x :=
        List.take_left' (bitsOfFin_length n x)
      have hdrop : (bitsOfFin n x ++ encodeWordListFixed n xs).drop n = encodeWordListFixed n xs :=
        List.drop_left' (bitsOfFin_length n x)
      have hx : finOfBits ((bitsOfFin n x ++ encodeWordListFixed n xs).take n)
          (List.length_take_of_le hlen) = x := by
        apply Fin.ext
        change natOfBits ((bitsOfFin n x ++ encodeWordListFixed n xs).take n) = x.val
        rw [htake, natOfBits_bitsOfFin]
      rw [hx, hdrop, decodeWordListFixed_encodeWordListFixed n xs]

/-- Bit-budget invariant for `decodeWordListFixed n`: every decoded element consumes `n + 1`
input bits (`(decodeWordListFixed n w).length * (n + 1) ≤ w.length`). -/
theorem decodeWordListFixed_length_mul_le (n : ℕ) :
    ∀ (k : ℕ) (w : BinaryMachine.Word), w.length ≤ k →
      (decodeWordListFixed n w).length * (n + 1) ≤ w.length
  | 0, w, hk => by
      have hw : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hk)
      subst hw; simp [decodeWordListFixed]
  | k + 1, w, hk => by
      cases w with
      | nil => simp [decodeWordListFixed]
      | cons b rest =>
          cases b with
          | false => simp [decodeWordListFixed]
          | true =>
              rw [decodeWordListFixed]
              by_cases h : n ≤ rest.length
              · simp only [h, ↓reduceDIte, List.length_cons]
                have hdrop_len : (rest.drop n).length ≤ k := by
                  simp only [List.length_drop, List.length_cons] at hk ⊢
                  omega
                have ih := decodeWordListFixed_length_mul_le n k (rest.drop n) hdrop_len
                simp only [List.length_drop] at ih
                rw [Nat.add_mul, Nat.one_mul]
                omega
              · simp [h]

/-- Decoded fixed-width list length never exceeds the encoded tape word length. -/
theorem decodeWordListFixed_length_le (n : ℕ) (w : BinaryMachine.Word) :
    (decodeWordListFixed n w).length ≤ w.length := by
  have h := decodeWordListFixed_length_mul_le n w.length w le_rfl
  exact le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)) h

/-- **Mechanized `length_le_steps` Discharge (`decodeWordListFixed_length_le_fuel`):**
Running a `BinaryMachine.Program` on unary input `1^n` for `fuel` steps produces a decoded list
of length at most `fuel` (because each list item requires `n + 1` bits, and output length is at
most `n + fuel`). -/
theorem decodeWordListFixed_length_le_fuel (p : BinaryMachine.Program) (n fuel : ℕ)
    {w : BinaryMachine.Word} (h : evalTransducer p (List.replicate n true) fuel = some w) :
    (decodeWordListFixed n w).length ≤ fuel := by
  have hw := evalTransducer_length_le p (List.replicate n true) fuel h
  rw [List.length_replicate] at hw
  have hm := decodeWordListFixed_length_mul_le n w.length w le_rfl
  cases hlen : (decodeWordListFixed n w).length with
  | zero => exact Nat.zero_le fuel
  | succ m =>
      rw [hlen] at hm
      have htot : n + (m + 1) ≤ (m + 1) * (n + 1) := by
        calc n + (m + 1) = 1 * n + (m + 1) := by ring
          _ ≤ (m + 1) * n + (m + 1) :=
            Nat.add_le_add_right (Nat.mul_le_mul_right n (Nat.succ_pos m)) _
          _ = (m + 1) * (n + 1) := by ring
      omega

/-- Prefix-free encoding of `Option (Fin (2 ^ n))`: `none ↦ []`, `some x ↦ true :: bitsOfFin n x`. -/
def encodeOptFin (n : ℕ) : Option (Fin (2 ^ n)) → BinaryMachine.Word
  | none => []
  | some x => true :: bitsOfFin n x

/-- Inverse decoder for `encodeOptFin n`. -/
def decodeOptFin (n : ℕ) : BinaryMachine.Word → Option (Fin (2 ^ n))
  | true :: rest =>
      if h : n ≤ rest.length then
        some (finOfBits (rest.take n) (List.length_take_of_le h))
      else none
  | _ => none

/-- Round-trip identity: `decodeOptFin n (encodeOptFin n opt) = opt`. -/
theorem decodeOptFin_encodeOptFin (n : ℕ) :
    ∀ opt : Option (Fin (2 ^ n)), decodeOptFin n (encodeOptFin n opt) = opt
  | none => rfl
  | some x => by
      simp only [encodeOptFin, decodeOptFin, bitsOfFin_length, le_refl, ↓reduceDIte,
        Option.some.injEq]
      apply Fin.ext
      change natOfBits ((bitsOfFin n x).take n) = x.val
      have htake : (bitsOfFin n x).take n = bitsOfFin n x :=
        List.take_of_length_le (by simp [bitsOfFin_length])
      rw [htake, natOfBits_bitsOfFin]

/-- Padded fixed-width `Fin (2 ^ n)` decoder taking the first `n` bits (right-padded with `false`). -/
def decodeFinPad (n : ℕ) (w : BinaryMachine.Word) : Fin (2 ^ n) :=
  finOfBits ((w ++ List.replicate n false).take n) (by
    rw [List.length_take_of_le]
    simp [List.length_append, List.length_replicate])

/-- Round-trip identity: `decodeFinPad n (bitsOfFin n x) = x`. -/
theorem decodeFinPad_bitsOfFin (n : ℕ) (x : Fin (2 ^ n)) :
    decodeFinPad n (bitsOfFin n x) = x := by
  apply Fin.ext
  change natOfBits ((bitsOfFin n x ++ List.replicate n false).take n) = x.val
  rw [List.take_left' (bitsOfFin_length n x), natOfBits_bitsOfFin]

/-- `bitsOfFin n ⟨2 ^ n - 1, _⟩` is the all-`true` word of length `n`. -/
theorem bitsOfFin_allOnes :
    ∀ n : ℕ, bitsOfFin n ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩ =
      List.replicate n true
  | 0 => rfl
  | n + 1 => by
      have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := by rw [pow_succ]
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
      have hmod : (2 ^ (n + 1) - 1) % 2 = 1 := by omega
      have hdiv : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by omega
      simp only [bitsOfFin, hmod, beq_self_eq_true, List.replicate_succ]
      congr 1
      have hfin : (⟨(2 ^ (n + 1) - 1) / 2, by
          have : (2 ^ (n + 1) - 1) < 2 * 2 ^ n := by omega
          omega⟩ : Fin (2 ^ n)) = ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩ :=
        Fin.ext hdiv
      rw [hfin]
      exact bitsOfFin_allOnes n

end EvalTransducerLengthAndCodec

/-! ## Section 3: Clocked `Type 0` Carriers (`ClockedPPrinter`, `ClockedBoundedIndexDecoder`,
`ClockedPRGFamily`, `ClockedDecompressor`) -/

section ClockedCarriers

/-- A physical `BinaryMachine`-clocked `P`-printer enumerating length-`n` slices from unary
input `1^n` within `polyC * (n + 1) ^ polyK + polyC` physical transitions. -/
structure ClockedPPrinter where
  -- Concrete 3-symbol single-tape transition table.
  prog : BinaryMachine.Program
  -- Leading polynomial coefficient of the physical transition clock.
  polyC : ℕ
  -- Polynomial degree of the physical transition clock.
  polyK : ℕ
  -- Halting certificate within `polyC * (n + 1) ^ polyK + polyC` transitions on `1^n`.
  halts : ∀ n : ℕ, ∃ w : BinaryMachine.Word,
    evalTransducer prog (List.replicate n true) (polyC * (n + 1) ^ polyK + polyC) = some w

/-- Explicit polynomial step budget of a `ClockedPPrinter` at length `n`. -/
def ClockedPPrinter.steps (P : ClockedPPrinter) (n : ℕ) : ℕ :=
  P.polyC * (n + 1) ^ P.polyK + P.polyC

/-- Output tape word produced by `P.prog` on `1^n` within `P.steps n` transitions. -/
def ClockedPPrinter.outputWord (P : ClockedPPrinter) (n : ℕ) : BinaryMachine.Word :=
  (evalTransducer P.prog (List.replicate n true) (P.steps n)).getD []

/-- Operational certificate showing `evalTransducer P.prog (1^n) (P.steps n) = some (P.outputWord n)`. -/
theorem ClockedPPrinter.outputWord_spec (P : ClockedPPrinter) (n : ℕ) :
    evalTransducer P.prog (List.replicate n true) (P.steps n) = some (P.outputWord n) := by
  obtain ⟨w, hw⟩ := P.halts n
  unfold ClockedPPrinter.outputWord ClockedPPrinter.steps at *
  rw [hw]
  rfl

/-- Decoded list of `n`-bit strings emitted by `P` on unary input `1^n`. -/
def ClockedPPrinter.enum (P : ClockedPPrinter) (n : ℕ) : List (Fin (2 ^ n)) :=
  decodeWordListFixed n (P.outputWord n)

/-- Mechanically derived `length_le_steps` invariant `(P.enum n).length ≤ P.steps n`. -/
theorem ClockedPPrinter.enum_length_le_steps (P : ClockedPPrinter) (n : ℕ) :
    (P.enum n).length ≤ P.steps n :=
  decodeWordListFixed_length_le_fuel P.prog n (P.steps n) (P.outputWord_spec n)

/-- Sound projection of a `ClockedPPrinter` to the legacy `PPrinter` carrier. -/
def ClockedPPrinter.toLegacy (P : ClockedPPrinter) : PPrinter where
  enum := P.enum
  steps := P.steps
  polyC := P.polyC
  polyK := P.polyK
  length_le_steps := P.enum_length_le_steps
  steps_le_poly := fun _ => le_rfl

/-- Language `L` is printed by clocked printer `P` when `P.enum n` enumerates `slice L n`. -/
def IsClockedPrintedBy (L : BitLang) (P : ClockedPPrinter) : Prop :=
  ∀ n x, L n x = true ↔ x ∈ P.enum n

/-- Clocked `P`-printability: `L` is printed by a uniform polynomial-time `BinaryMachine`. -/
def IsClockedPPrintable (L : BitLang) : Prop :=
  ∃ P : ClockedPPrinter, IsClockedPrintedBy L P

/-- Every clocked `P`-printable language satisfies legacy `IsPPrintable`. -/
theorem clocked_pPrintable_implies_legacy {L : BitLang} (h : IsClockedPPrintable L) :
    IsPPrintable L :=
  let ⟨P, hP⟩ := h
  ⟨P.toLegacy, hP⟩

/-- Every clocked `P`-printable language is polynomially sparse. -/
theorem clocked_pPrintable_implies_polySparse {L : BitLang} (h : IsClockedPPrintable L) :
    IsPolySparse L :=
  isPPrintable_implies_polySparse (clocked_pPrintable_implies_legacy h)

/-- Canonical input word `(1^n, bitsOfFin (Nat.log 2 B + 1) i)` for clocked index decoders. -/
def indexInputWord (B n : ℕ) (i : Fin B) : BinaryMachine.Word :=
  pairWord (List.replicate n true)
    (bitsOfFin (Nat.log 2 B + 1)
      ⟨i.val, lt_trans i.isLt (Nat.lt_pow_succ_log_self (by omega) B)⟩)

/-- A physical `BinaryMachine`-clocked bounded index decoder whose index bound is the explicit
polynomial `polyC * (n + 1) ^ polyK + polyC` (eliminating uncomputable `bound : ℕ → ℕ` oracles)
and whose decoding function executes in `timeC * (n + 1) ^ timeK + timeC` transitions. -/
structure ClockedBoundedIndexDecoder where
  -- Leading polynomial coefficient of the index space bound.
  polyC : ℕ
  -- Polynomial degree of the index space bound.
  polyK : ℕ
  -- Concrete 3-symbol single-tape transition table.
  prog : BinaryMachine.Program
  -- Leading polynomial coefficient of the decoder transition clock.
  timeC : ℕ
  -- Polynomial degree of the decoder transition clock.
  timeK : ℕ
  -- Halting certificate within `timeC * (n + 1) ^ timeK + timeC` transitions on `(1^n, i)`.
  halts : ∀ (n : ℕ) (i : Fin (polyC * (n + 1) ^ polyK + polyC)), ∃ w : BinaryMachine.Word,
    evalTransducer prog
      (indexInputWord (polyC * (n + 1) ^ polyK + polyC) n i)
      (timeC * (n + 1) ^ timeK + timeC) = some w

/-- Explicit polynomial index-space size `D.polyC * (n + 1) ^ D.polyK + D.polyC`. -/
def ClockedBoundedIndexDecoder.bound (D : ClockedBoundedIndexDecoder) (n : ℕ) : ℕ :=
  D.polyC * (n + 1) ^ D.polyK + D.polyC

/-- Explicit polynomial step budget `D.timeC * (n + 1) ^ D.timeK + D.timeC`. -/
def ClockedBoundedIndexDecoder.time (D : ClockedBoundedIndexDecoder) (n : ℕ) : ℕ :=
  D.timeC * (n + 1) ^ D.timeK + D.timeC

/-- Decoded optional `n`-bit string produced by `D.prog` on `(1^n, i)`. -/
def ClockedBoundedIndexDecoder.decode (D : ClockedBoundedIndexDecoder) (n : ℕ)
    (i : Fin (D.bound n)) : Option (Fin (2 ^ n)) :=
  decodeOptFin n ((evalTransducer D.prog (indexInputWord (D.bound n) n i) (D.time n)).getD [])

/-- Sound projection of `ClockedBoundedIndexDecoder` to legacy `BoundedIndexDecoder`. -/
def ClockedBoundedIndexDecoder.toLegacy (D : ClockedBoundedIndexDecoder) : BoundedIndexDecoder where
  bound := D.bound
  polyC := D.polyC
  polyK := D.polyK
  bound_le_poly := fun _ => le_rfl
  decode := D.decode

/-- Clocked sparse and index-compressible characterization. -/
def IsSparseAndClockedIndexCompressible (L : BitLang) : Prop :=
  ∃ D : ClockedBoundedIndexDecoder,
    ∀ n x, L n x = true ↔ ∃ i : Fin (D.bound n), D.decode n i = some x

/-- Every clocked index-compressible language satisfies legacy `IsSparseAndIndexCompressible`. -/
theorem clocked_indexCompressible_implies_legacy {L : BitLang}
    (h : IsSparseAndClockedIndexCompressible L) :
    IsSparseAndIndexCompressible L :=
  let ⟨D, hD⟩ := h
  ⟨D.toLegacy, hD⟩

/-- Every clocked index-compressible language is polynomially sparse. -/
theorem clocked_indexCompressible_implies_polySparse {L : BitLang}
    (h : IsSparseAndClockedIndexCompressible L) :
    IsPolySparse L :=
  isSparseAndIndexCompressible_implies_polySparse (clocked_indexCompressible_implies_legacy h)

/-- A physical `BinaryMachine`-clocked PRG family whose evaluation on `(1^n, seed)` executes
`prog` within `timeBound n` physical transitions. -/
structure ClockedPRGFamily where
  -- Seed length `s(n)` as a function of output length `n`.
  seedLen : ℕ → ℕ
  -- Concrete 3-symbol single-tape transition table.
  prog : BinaryMachine.Program
  -- Explicit deterministic transition bound at output length `n`.
  timeBound : ℕ → ℕ
  -- Halting certificate within `timeBound n` transitions on `(1^n, bitsOfFin (seedLen n) z)`.
  halts : ∀ (n : ℕ) (z : Fin (2 ^ seedLen n)), ∃ w : BinaryMachine.Word,
    evalTransducer prog (pairWord (List.replicate n true) (bitsOfFin (seedLen n) z))
      (timeBound n) = some w

/-- Concrete finite-domain `PRG (G.seedLen n) n` extracted from `G.prog` at output length `n`. -/
def ClockedPRGFamily.gen (G : ClockedPRGFamily) (n : ℕ) : PRG (G.seedLen n) n where
  eval z := decodeFinPad n
    ((evalTransducer G.prog (pairWord (List.replicate n true) (bitsOfFin (G.seedLen n) z))
      (G.timeBound n)).getD [])

/-- Sound projection of a `ClockedPRGFamily` to legacy `PRGFamily`. -/
def ClockedPRGFamily.toLegacy (G : ClockedPRGFamily) : PRGFamily where
  seedLen := G.seedLen
  gen := G.gen
  timeBound := G.timeBound

/-- Exact image set `Range(G_n)` of a clocked PRG family at output length `n`. -/
def ClockedPRGImageSet (G : ClockedPRGFamily) (n : ℕ) : Finset (Fin (2 ^ n)) :=
  PRGImageSet G.toLegacy n

/-- A physical `BinaryMachine`-clocked decompressor whose decompression on `(1^n, bitsOfFin m p)`
executes `prog` within `time n m` physical transitions. -/
structure ClockedDecompressor where
  -- Concrete 3-symbol single-tape transition table.
  prog : BinaryMachine.Program
  -- Explicit transition bound for `m`-bit descriptions targeting length `n`.
  time : ℕ → ℕ → ℕ
  -- Halting certificate within `time n m` transitions on `(1^n, bitsOfFin m p)`.
  halts : ∀ (n m : ℕ) (p : Fin (2 ^ m)), ∃ w : BinaryMachine.Word,
    evalTransducer prog (pairWord (List.replicate n true) (bitsOfFin m p)) (time n m) = some w

/-- Decoded optional `n`-bit string produced by `U.prog` on `(1^n, bitsOfFin m p)`. -/
def ClockedDecompressor.decomp (U : ClockedDecompressor) (n m : ℕ) (p : Fin (2 ^ m)) :
    Option (Fin (2 ^ n)) :=
  decodeOptFin n ((evalTransducer U.prog (pairWord (List.replicate n true) (bitsOfFin m p))
    (U.time n m)).getD [])

/-- Sound projection of a `ClockedDecompressor` to legacy `Decompressor`. -/
def ClockedDecompressor.toLegacy (U : ClockedDecompressor) : Decompressor where
  decomp := U.decomp
  time := U.time

/-- Clocked time-bounded Kolmogorov compressibility under `ClockedDecompressor U`. -/
def IsClockedKtCompressible (U : ClockedDecompressor) (k t : ℕ) {n : ℕ} (x : Fin (2 ^ n)) :
    Prop :=
  IsKtCompressible U.toLegacy k t x

end ClockedCarriers

/-! ## Section 4: Anti-Collapse (Finite Pigeonhole, Cantor Diagonal) and Concrete 4-State Witness -/

section AntiCollapseAndWitness

private def singletonWitness? (n : ℕ) (xs : List (Fin (2 ^ n))) : Option (Fin (2 ^ n)) :=
  match xs.dedup with
  | [x] => some x
  | _ => none

private theorem singletonWitness?_of_iff {n : ℕ} {xs : List (Fin (2 ^ n))} {x : Fin (2 ^ n)}
    (h : ∀ y, decide (y = x) = true ↔ y ∈ xs) :
    singletonWitness? n xs = some x := by
  have hx_mem : x ∈ xs.dedup := List.mem_dedup.mpr ((h x).mp (decide_eq_true rfl))
  have huniq : ∀ y ∈ xs.dedup, y = x := fun y hy =>
    decide_eq_true_eq.mp ((h y).mpr (List.mem_dedup.mp hy))
  have hnodup : xs.dedup.Nodup := List.nodup_dedup xs
  unfold singletonWitness?
  cases hd : xs.dedup with
  | nil => rw [hd] at hx_mem; cases hx_mem
  | cons a tl =>
      rw [hd] at hx_mem huniq hnodup
      have ha : a = x := huniq a List.mem_cons_self
      subst ha
      cases tl with
      | nil => rfl
      | cons b _ =>
          have hb : b = a := huniq b (List.mem_cons_of_mem _ List.mem_cons_self)
          subst hb
          have hnot := (List.nodup_cons.mp hnodup).1
          exact False.elim (hnot List.mem_cons_self)

/-- **Finite Pigeonhole Anti-Collapse (`clockedPPrinter_finite_pigeonhole_singleton_miss`):**
Any finite list `ps` of strictly fewer than `2 ^ n` `ClockedPPrinter`s fails to capture at
least one singleton `1`-sparse slice `{x}` at length `n`. -/
theorem clockedPPrinter_finite_pigeonhole_singleton_miss (n : ℕ)
    (ps : List ClockedPPrinter) (hps : ps.length < 2 ^ n) :
    ∃ x : Fin (2 ^ n),
      ∀ P ∈ ps, ¬ IsClockedPrintedBy (fun m y => decide (m = n) && decide (y.val = x.val)) P := by
  let bad : Finset (Fin (2 ^ n)) :=
    (ps.filterMap (fun P => singletonWitness? n (P.enum n))).toFinset
  have hcard : bad.card ≤ ps.length := by
    calc bad.card
        ≤ (ps.filterMap (fun P => singletonWitness? n (P.enum n))).length :=
          List.toFinset_card_le _
      _ ≤ ps.length := List.length_filterMap_le _ _
  have hlt : bad.card < (Finset.univ : Finset (Fin (2 ^ n))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hdiff : (Finset.univ \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin (2 ^ n))) ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    omega
  rcases hdiff with ⟨x, hx⟩
  rw [Finset.mem_sdiff] at hx
  refine ⟨x, fun P hPmem hPrint => ?_⟩
  have hiff : ∀ y : Fin (2 ^ n), decide (y = x) = true ↔ y ∈ P.enum n := by
    intro y
    have hy := hPrint n y
    simp only [decide_true, Bool.true_and, decide_eq_true_eq] at hy ⊢
    exact ⟨fun heq => hy.mp (congrArg Fin.val heq), fun hm => Fin.ext (hy.mpr hm)⟩
  have hsw := singletonWitness?_of_iff hiff
  apply hx.2
  rw [List.mem_toFinset, List.mem_filterMap]
  exact ⟨P, hPmem, hsw⟩

/-- Canonical Cantor diagonal language against all `ClockedPPrinter` machines enumerated via
`Nat.unpair` and `BinaryMachine.decodeProgram`. -/
def diagClockedBitLang : BitLang := fun n x =>
  let u := Nat.unpair n
  let v := Nat.unpair u.2
  let prog := BinaryMachine.decodeProgram u.1
  let fuel := v.1 * (n + 1) ^ v.2 + v.1
  let out := decodeWordListFixed n ((evalTransducer prog (List.replicate n true) fuel).getD [])
  decide (x.val = 0) && !decide (⟨0, Nat.two_pow_pos n⟩ ∈ out)

/-- `diagClockedBitLang` has slice cardinality at most `1` at every length `n`. -/
theorem diagClockedBitLang_polySparse : IsPolySparse diagClockedBitLang := by
  refine ⟨1, 0, fun n => ?_⟩
  have hsub : slice diagClockedBitLang n ⊆ ({⟨0, Nat.two_pow_pos n⟩} : Finset (Fin (2 ^ n))) := by
    intro x hx
    rw [mem_slice_iff] at hx
    simp only [diagClockedBitLang, Bool.and_eq_true, decide_eq_true_eq] at hx
    exact Finset.mem_singleton.mpr (Fin.ext hx.1)
  calc (slice diagClockedBitLang n).card
      ≤ ({⟨0, Nat.two_pow_pos n⟩} : Finset (Fin (2 ^ n))).card := Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton _
    _ ≤ 1 * (n + 1) ^ 0 + 1 := by simp

/-- **Cantor Diagonal Anti-Collapse (`exists_polySparse_not_clockedPPrintable`):**
There exists a `1`-sparse language `diagClockedBitLang` that is polynomially sparse yet NOT
clocked `P`-printable, refuting the legacy `IsPPrintable = IsPolySparse` collapse. -/
theorem exists_polySparse_not_clockedPPrintable :
    ∃ L : BitLang, IsPolySparse L ∧ ¬ IsClockedPPrintable L := by
  refine ⟨diagClockedBitLang, diagClockedBitLang_polySparse, fun ⟨P, hP⟩ => ?_⟩
  let n := Nat.pair (Encodable.encode P.prog) (Nat.pair P.polyC P.polyK)
  have hu : Nat.unpair n = (Encodable.encode P.prog, Nat.pair P.polyC P.polyK) :=
    Nat.unpair_pair _ _
  have hv : Nat.unpair (Nat.pair P.polyC P.polyK) = (P.polyC, P.polyK) :=
    Nat.unpair_pair _ _
  have hspec := hP n ⟨0, Nat.two_pow_pos n⟩
  have hout :
      decodeWordListFixed n
        ((evalTransducer (BinaryMachine.decodeProgram (Nat.unpair n).1)
          (List.replicate n true)
          ((Nat.unpair (Nat.unpair n).2).1 * (n + 1) ^ (Nat.unpair (Nat.unpair n).2).2 +
            (Nat.unpair (Nat.unpair n).2).1)).getD []) = P.enum n := by
    rw [hu, hv, BinaryMachine.decodeProgram_encode]
    rfl
  simp only [diagClockedBitLang] at hspec
  change (decide ((⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)).val = 0) &&
      !decide (⟨0, Nat.two_pow_pos n⟩ ∈
        decodeWordListFixed n
          ((evalTransducer (BinaryMachine.decodeProgram (Nat.unpair n).1)
            (List.replicate n true)
            ((Nat.unpair (Nat.unpair n).2).1 * (n + 1) ^ (Nat.unpair (Nat.unpair n).2).2 +
              (Nat.unpair (Nat.unpair n).2).1)).getD []))) = true ↔
      ⟨0, Nat.two_pow_pos n⟩ ∈ P.enum n at hspec
  rw [hout] at hspec
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    true_and] at hspec
  by_cases hmem : (⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)) ∈ P.enum n
  · exact absurd hmem (hspec.mpr hmem)
  · exact hmem (hspec.mp hmem)

private theorem readTapePrefix_map_some (w : BinaryMachine.Word) :
    readTapePrefix (w.map some) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih => exact congrArg (b :: ·) ih

private theorem tapeWord_initial (input : BinaryMachine.Word) :
    tapeWord (BinaryMachine.initial input).2 = input := by
  cases input with
  | nil => rfl
  | cons b bs =>
      unfold tapeWord BinaryMachine.initial
      exact congrArg (b :: ·) (readTapePrefix_map_some bs)

/-- Any zero-step `evalTransducer` execution can only echo the unmodified `input` word. -/
theorem evalTransducer_zero_fuel (p : BinaryMachine.Program) (input : BinaryMachine.Word)
    {w : BinaryMachine.Word} (h : evalTransducer p input 0 = some w) :
    w = input := by
  unfold evalTransducer haltWordOutput at h
  split_ifs at h
  injection h with hw
  rw [← hw]
  exact tapeWord_initial input

/-- **Zero-Step Blindness for `ClockedPPrinter`:** if `P.steps n = 0`, `P.enum n = []`. -/
theorem clockedPPrinter_zero_steps_empty (P : ClockedPPrinter) {n : ℕ}
    (h0 : P.steps n = 0) : P.enum n = [] := by
  have hlen := P.enum_length_le_steps n
  rw [h0] at hlen
  exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)

/-- **Zero-Step Blindness for `ClockedPRGFamily`:** when `G.timeBound n = 0` and `1 ≤ n`,
`G.gen n` ignores the seed `z` and evaluates to a constant word (`List.replicate n true`). -/
theorem clockedPRGFamily_zero_time_const (G : ClockedPRGFamily) {n : ℕ}
    (h0 : G.timeBound n = 0) (_hn : 1 ≤ n) (z₁ z₂ : Fin (2 ^ G.seedLen n)) :
    (G.gen n).eval z₁ = (G.gen n).eval z₂ := by
  have heq : ∀ z : Fin (2 ^ G.seedLen n),
      (G.gen n).eval z = ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩ := by
    intro z
    obtain ⟨w, hw⟩ := G.halts n z
    rw [h0] at hw
    have hw_eq := evalTransducer_zero_fuel G.prog
      (pairWord (List.replicate n true) (bitsOfFin (G.seedLen n) z)) hw
    have htake : (w ++ List.replicate n false).take n = List.replicate n true := by
      rw [hw_eq, pairWord, SATCertificate.unary, List.length_replicate]
      simp only [List.append_assoc]
      exact List.take_left' List.length_replicate
    dsimp only [ClockedPRGFamily.gen]
    rw [h0, hw, Option.getD_some]
    apply Fin.ext
    change natOfBits ((w ++ List.replicate n false).take n) = 2 ^ n - 1
    rw [htake, ← bitsOfFin_allOnes n, natOfBits_bitsOfFin]
  rw [heq z₁, heq z₂]

/-- **Zero-Step Blindness for `ClockedDecompressor`:** when `U.time n m = 0` and `1 ≤ n`, all
descriptions `p : Fin (2 ^ m)` yield the exact same fixed output `⟨2 ^ (n - 1) - 1, _⟩`, so
`ktCompressibleSet U.toLegacy n k 0` has cardinality at most `1`. -/
theorem clockedDecompressor_zero_time_singleton (U : ClockedDecompressor) {n : ℕ}
    (hn : 1 ≤ n) (h0 : ∀ m, U.time n m = 0) (k : ℕ) :
    (ktCompressibleSet U.toLegacy n k 0).card ≤ 1 := by
  let fixedBits : BinaryMachine.Word := List.replicate (n - 1) true ++ [false]
  have hfixed_len : fixedBits.length = n := by
    simp only [fixedBits, List.length_append, List.length_replicate, List.length_singleton]
    omega
  let x₀ : Fin (2 ^ n) := finOfBits fixedBits hfixed_len
  have hsub : ktCompressibleSet U.toLegacy n k 0 ⊆ ({x₀} : Finset (Fin (2 ^ n))) := by
    intro x hx
    rw [mem_ktCompressibleSet_iff] at hx
    rcases hx with ⟨m, p, _, _, hdec⟩
    obtain ⟨w, hw⟩ := U.halts n m p
    rw [h0 m] at hw
    have hw_eq := evalTransducer_zero_fuel U.prog
      (pairWord (List.replicate n true) (bitsOfFin m p)) hw
    change U.decomp n m p = some x at hdec
    unfold ClockedDecompressor.decomp at hdec
    rw [h0 m, hw, Option.getD_some, hw_eq] at hdec
    have hrep_split : List.replicate n true = true :: List.replicate (n - 1) true := by
      have hn1 : n = (n - 1) + 1 := by omega
      rw [hn1, List.replicate_succ]
      simp only [Nat.add_sub_cancel]
    have hsplit : pairWord (List.replicate n true) (bitsOfFin m p) =
        true :: (List.replicate (n - 1) true ++ false ::
          (List.replicate n true ++ bitsOfFin m p)) := by
      have hbase : pairWord (List.replicate n true) (bitsOfFin m p) =
          (List.replicate n true ++ [false]) ++ (List.replicate n true ++ bitsOfFin m p) := by
        simp [pairWord, SATCertificate.unary, List.append_assoc]
      rw [hbase]
      have hc := congrArg (fun u => (u ++ [false]) ++ (List.replicate n true ++ bitsOfFin m p))
        hrep_split
      simp only [List.cons_append, List.append_assoc, List.nil_append] at hc ⊢
      exact hc
    rw [hsplit, decodeOptFin] at hdec
    have hle : n ≤ (List.replicate (n - 1) true ++ false ::
        (List.replicate n true ++ bitsOfFin m p)).length := by
      simp [List.length_append, List.length_replicate]
      omega
    simp only [hle, ↓reduceDIte, Option.some.injEq] at hdec
    have htake : (List.replicate (n - 1) true ++ false ::
        (List.replicate n true ++ bitsOfFin m p)).take n = fixedBits := by
      have h1 : fixedBits ++ (List.replicate n true ++ bitsOfFin m p) =
          List.replicate (n - 1) true ++ false :: (List.replicate n true ++ bitsOfFin m p) := by
        simp [fixedBits, List.append_assoc]
      rw [← h1]
      exact List.take_left' hfixed_len
    rw [Finset.mem_singleton]
    rw [← hdec]
    apply Fin.ext
    change natOfBits ((List.replicate (n - 1) true ++ false ::
      (List.replicate n true ++ bitsOfFin m p)).take n) = natOfBits fixedBits
    rw [htake]
  calc (ktCompressibleSet U.toLegacy n k 0).card
      ≤ ({x₀} : Finset (Fin (2 ^ n))).card := Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton x₀

/-- Concrete sparse tally language `evenLengthOnesTally`: accepts only the all-ones string `1^n`
whenever `n` is even. -/
def evenLengthOnesTally : BitLang :=
  fun n x => decide (n % 2 = 0) && decide (x.val = 2 ^ n - 1)

/-- `evenLengthOnesTally` has slice cardinality at most `1` at every length `n`. -/
theorem evenLengthOnesTally_polySparse : IsPolySparse evenLengthOnesTally := by
  refine ⟨1, 0, fun n => ?_⟩
  have hsub : slice evenLengthOnesTally n ⊆
      ({⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩} : Finset (Fin (2 ^ n))) := by
    intro x hx
    rw [mem_slice_iff] at hx
    simp only [evenLengthOnesTally, Bool.and_eq_true, decide_eq_true_eq] at hx
    exact Finset.mem_singleton.mpr (Fin.ext hx.2)
  calc (slice evenLengthOnesTally n).card
      ≤ ({⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩} :
          Finset (Fin (2 ^ n))).card := Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton _
    _ ≤ 1 * (n + 1) ^ 0 + 1 := by simp

/-- Concrete 4-state `BinaryMachine.Program` printing `evenLengthOnesTally`:
- States `0` and `1` scan right across `1^n` tracking parity `n % 2`.
- On odd `n`, state `1` halts immediately on the trailing blank (`[]`) in `n` steps.
- On even `n`, state `0` writes `some true`, walks left in state `2` across `n + 1` ones,
  steps right onto the leftmost `true`, and halts in state `3` in `2 * n + 3` steps. -/
def evenLengthOnesTallyProg : BinaryMachine.Program :=
  [ [(2, 5), (0, 0), (1, 2)],
    [(1, 0), (1, 0), (0, 2)],
    [(3, 2), (2, 1), (2, 1)],
    [(3, 0), (3, 0), (3, 0)] ]

private theorem evenLengthOnesTallyProg_walk_right :
    ∀ (rem q : ℕ), q < 2 → ∀ (l r : List BinaryMachine.Symbol),
      Executes (BinaryMachine.step evenLengthOnesTallyProg)
        (q, (l, (List.replicate rem (some true) ++ r).head?.getD none,
          (List.replicate rem (some true) ++ r).tail))
        rem
        ((q + rem) % 2, (List.replicate rem (some true) ++ l, r.head?.getD none, r.tail))
  | 0, q, hq, l, r => by
      simp only [List.replicate_zero, List.nil_append, Nat.add_zero, Nat.mod_eq_of_lt hq]
      exact Executes.refl _
  | rem + 1, q, hq, l, r => by
      have hs : BinaryMachine.step evenLengthOnesTallyProg
          (q, (l, some true, List.replicate rem (some true) ++ r)) =
          some ((q + 1) % 2, (some true :: l,
            (List.replicate rem (some true) ++ r).head?.getD none,
            (List.replicate rem (some true) ++ r).tail)) := by
        have hq01 : q = 0 ∨ q = 1 := by omega
        rcases hq01 with rfl | rfl <;> rfl
      have ih := evenLengthOnesTallyProg_walk_right rem ((q + 1) % 2)
        (Nat.mod_lt _ (by omega)) (some true :: l) r
      have hmod : ((q + 1) % 2 + rem) % 2 = (q + (rem + 1)) % 2 := by omega
      have hrep : List.replicate (rem + 1) (some true) ++ l =
          List.replicate rem (some true) ++ some true :: l := by
        rw [List.replicate_succ', List.append_assoc]
        rfl
      rw [List.replicate_succ, List.cons_append, List.head?_cons, Option.getD_some,
        List.tail_cons]
      rw [hmod, ← hrep] at ih
      exact Executes.next hs ih

private theorem evenLengthOnesTallyProg_walk_left :
    ∀ (m : ℕ) (r : List BinaryMachine.Symbol),
      Executes (BinaryMachine.step evenLengthOnesTallyProg)
        (2, (List.replicate m (some true), some true, r))
        (m + 1)
        (2, ([], none, List.replicate (m + 1) (some true) ++ r))
  | 0, r => by
      have hs : BinaryMachine.step evenLengthOnesTallyProg (2, ([], some true, r)) =
          some (2, ([], none, some true :: r)) := rfl
      exact Executes.next hs (Executes.refl _)
  | m + 1, r => by
      have hs : BinaryMachine.step evenLengthOnesTallyProg
          (2, (some true :: List.replicate m (some true), some true, r)) =
          some (2, (List.replicate m (some true), some true, some true :: r)) := rfl
      have ih := evenLengthOnesTallyProg_walk_left m (some true :: r)
      have hrep : List.replicate (m + 2) (some true) ++ r =
          List.replicate (m + 1) (some true) ++ some true :: r := by
        rw [List.replicate_succ', List.append_assoc]
        rfl
      rw [List.replicate_succ, hrep]
      exact Executes.next hs ih

private theorem executes_trans {C : Type} {st : Step C} {c₁ c₂ c₃ : C} {t₁ t₂ : ℕ}
    (h₁ : Executes st c₁ t₁ c₂) (h₂ : Executes st c₂ t₂ c₃) :
    Executes st c₁ (t₁ + t₂) c₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | next hs _ ih =>
      rw [Nat.succ_add]
      exact Executes.next hs (ih h₂)

/-- Exact operational specification of `evenLengthOnesTallyProg`:
on `1^n`, it outputs `1^(n+1)` in `2 * n + 3` steps when `n` is even, and `[]` in `n` steps
when `n` is odd. -/
theorem evenLengthOnesTallyProg_spec (n : ℕ) :
    (n % 2 = 0 → evalTransducer evenLengthOnesTallyProg (List.replicate n true) (2 * n + 3) =
      some (List.replicate (n + 1) true)) ∧
    (n % 2 = 1 → evalTransducer evenLengthOnesTallyProg (List.replicate n true) n = some []) := by
  have hw0 := evenLengthOnesTallyProg_walk_right n 0 (by omega)
    ([] : List BinaryMachine.Symbol) ([] : List BinaryMachine.Symbol)
  rw [Nat.zero_add] at hw0
  have hw : Executes (BinaryMachine.step evenLengthOnesTallyProg)
      (BinaryMachine.initial (List.replicate n true)) n
      (n % 2, List.replicate n (some true), none, []) := by
    simpa only [BinaryMachine.initial, List.map_replicate, List.append_nil, List.head?_nil,
      Option.getD_none, List.tail_nil] using hw0
  constructor
  · intro heven
    rw [heven] at hw
    have hs1 : BinaryMachine.step evenLengthOnesTallyProg
        (0, (List.replicate n (some true), none, [])) =
        some (2, (List.replicate n (some true), some true, [])) := rfl
    have hl := evenLengthOnesTallyProg_walk_left n []
    have hs2 : BinaryMachine.step evenLengthOnesTallyProg
        (2, ([], none, List.replicate (n + 1) (some true) ++ [])) =
        some (3, ([none], some true, List.replicate n (some true))) := by
      rw [List.append_nil, List.replicate_succ]
      rfl
    have hstep1 : Executes (BinaryMachine.step evenLengthOnesTallyProg)
        (0, (List.replicate n (some true), none, [])) 1
        (2, (List.replicate n (some true), some true, [])) :=
      Executes.next hs1 (Executes.refl _)
    have hstep2 : Executes (BinaryMachine.step evenLengthOnesTallyProg)
        (2, ([], none, List.replicate (n + 1) (some true) ++ [])) 1
        (3, ([none], some true, List.replicate n (some true))) :=
      Executes.next hs2 (Executes.refl _)
    have hex : Executes (BinaryMachine.step evenLengthOnesTallyProg)
        (BinaryMachine.initial (List.replicate n true)) (2 * n + 3)
        (3, ([none], some true, List.replicate n (some true))) := by
      have heq : n + (1 + ((n + 1) + 1)) = 2 * n + 3 := by omega
      rw [← heq]
      exact executes_trans hw (executes_trans hstep1 (executes_trans hl hstep2))
    have hhalt : haltWordOutput evenLengthOnesTallyProg
        (3, ([none], some true, List.replicate n (some true))) =
        some (List.replicate (n + 1) true) := by
      unfold haltWordOutput isHaltConfig tapeWord
      have hrep : some true :: List.replicate n (some true) =
          List.replicate (n + 1) (some true) := rfl
      have hread : readTapePrefix (List.replicate (n + 1) (some true)) =
          List.replicate (n + 1) true := by
        rw [← List.map_replicate]
        exact readTapePrefix_map_some (List.replicate (n + 1) true)
      change (if true then some (readTapePrefix (some true :: List.replicate n (some true))) else none) =
        some (List.replicate (n + 1) true)
      rw [hrep, hread]
      rfl
    exact (evalTransducer_spec _ _ _ _).mpr ⟨2 * n + 3, le_rfl, _, hex, hhalt⟩
  · intro hodd
    rw [hodd] at hw
    have hhalt : haltWordOutput evenLengthOnesTallyProg
        (1, (List.replicate n (some true), none, [])) = some [] := rfl
    exact (evalTransducer_spec _ _ _ _).mpr ⟨n, le_rfl, _, hw, hhalt⟩

/-- Concrete `ClockedPPrinter` witness for `evenLengthOnesTally` with linear clock
`3 * (n + 1) ^ 1 + 3`. -/
def evenLengthOnesTallyClockedPPrinter : ClockedPPrinter where
  prog := evenLengthOnesTallyProg
  polyC := 3
  polyK := 1
  halts n := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · refine ⟨List.replicate (n + 1) true, ?_⟩
      obtain ⟨t, ht, final, hex, hhalt⟩ :=
        (evalTransducer_spec _ _ _ _).mp ((evenLengthOnesTallyProg_spec n).1 h)
      exact (evalTransducer_spec _ _ _ _).mpr
        ⟨t, by simp only [Nat.pow_one]; omega, final, hex, hhalt⟩
    · refine ⟨[], ?_⟩
      obtain ⟨t, ht, final, hex, hhalt⟩ :=
        (evalTransducer_spec _ _ _ _).mp ((evenLengthOnesTallyProg_spec n).2 h)
      exact (evalTransducer_spec _ _ _ _).mpr
        ⟨t, by simp only [Nat.pow_one]; omega, final, hex, hhalt⟩

/-- Concrete witness theorem: `evenLengthOnesTally` is genuinely `IsClockedPPrintable` via the
4-state `BinaryMachine.Program` `evenLengthOnesTallyProg`. -/
theorem evenLengthOnesTally_isClockedPPrintable :
    IsClockedPPrintable evenLengthOnesTally := by
  refine ⟨evenLengthOnesTallyClockedPPrinter, fun n x => ?_⟩
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨t, ht, final, hex, hhalt⟩ :=
      (evalTransducer_spec _ _ _ _).mp ((evenLengthOnesTallyProg_spec n).1 h)
    have hev : evalTransducer evenLengthOnesTallyClockedPPrinter.prog (List.replicate n true)
        (evenLengthOnesTallyClockedPPrinter.steps n) = some (List.replicate (n + 1) true) :=
      (evalTransducer_spec _ _ _ _).mpr
        ⟨t, by dsimp [evenLengthOnesTallyClockedPPrinter, ClockedPPrinter.steps]; simp only [Nat.pow_one]; omega,
        final, hex, hhalt⟩
    have henum : evenLengthOnesTallyClockedPPrinter.enum n =
        [⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩] := by
      unfold ClockedPPrinter.enum ClockedPPrinter.outputWord
      rw [hev, Option.getD_some]
      have henc : encodeWordListFixed n [⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩] =
          List.replicate (n + 1) true := by
        simp [encodeWordListFixed, bitsOfFin_allOnes, List.replicate_succ]
      rw [← henc, decodeWordListFixed_encodeWordListFixed]
    rw [henum]
    simp only [evenLengthOnesTally, h, decide_true, Bool.true_and, decide_eq_true_eq,
      List.mem_singleton]
    exact ⟨fun hx => Fin.ext hx, fun hx => congrArg Fin.val hx⟩
  · obtain ⟨t, ht, final, hex, hhalt⟩ :=
      (evalTransducer_spec _ _ _ _).mp ((evenLengthOnesTallyProg_spec n).2 h)
    have hev : evalTransducer evenLengthOnesTallyClockedPPrinter.prog (List.replicate n true)
        (evenLengthOnesTallyClockedPPrinter.steps n) = some [] :=
      (evalTransducer_spec _ _ _ _).mpr
        ⟨t, by dsimp [evenLengthOnesTallyClockedPPrinter, ClockedPPrinter.steps]; simp only [Nat.pow_one]; omega,
        final, hex, hhalt⟩
    have henum : evenLengthOnesTallyClockedPPrinter.enum n = [] := by
      unfold ClockedPPrinter.enum ClockedPPrinter.outputWord
      rw [hev, Option.getD_some]
      simp [decodeWordListFixed]
    rw [henum]
    simp [evenLengthOnesTally, h]

end AntiCollapseAndWitness

/-! ## Section 5: Physical Compilers, Re-Anchored Allender (`1987`) Theorems, and Atlas Bridges -/

section ReanchoredAllender87

private theorem core_binLen {f : BinaryMachine.Word → BinaryMachine.Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => WindowCollapseAndMetaComplexity.natToBits (f x).length) := by
  rcases hf with ⟨wf⟩
  refine ⟨⟨⟨.binLenE wf.prog, wf.closed, 3 * wf.coeff + 2, wf.deg, fun x => ?_⟩, wf.core⟩⟩
  let n := x.length + 1
  have hn : 1 ≤ n := Nat.succ_pos _
  have h1 : 1 ≤ n ^ wf.deg := Nat.one_le_pow _ _ hn
  let B := wf.coeff * n ^ wf.deg
  have hsum : B + (2 * B + 1) + 1 ≤ (3 * wf.coeff + 2) * n ^ wf.deg := by
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  obtain ⟨r, hr, hrm, _⟩ := polyWitness_eval_margin wf.toPolyWitness x
    (by omega : B + (2 * B + 1) ≤ (3 * wf.coeff + 2) * n ^ wf.deg - 1)
  have h2B : 2 * B + 1 ≤ r := by simpa only [B, n] using hrm
  have hfx : (f x).length ≤ B := by simpa only [B, n] using wf.len_le x
  refine ⟨r - (2 * (f x).length + 1), ?_⟩
  rw [show (3 * wf.coeff + 2) * n ^ wf.deg = ((3 * wf.coeff + 2) * n ^ wf.deg - 1) + 1 by omega]
  simp only [evalExpr, hr, show 2 * (f x).length < r by omega, ↓reduceIte]

private def revW (w : BinaryMachine.Word) : BinaryMachine.Word :=
  sndWord (w.foldl (fun acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: sndWord acc))
    (pairWord w []))

private theorem revW_eq (w : BinaryMachine.Word) : revW w = w.reverse := by
  let step : BinaryMachine.Word → Bool → BinaryMachine.Word := fun acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: sndWord acc)
  have hfold : ∀ (xs rem out : BinaryMachine.Word), rem.length = xs.length →
      xs.foldl step (pairWord rem out) = pairWord [] (rem.reverse ++ out) := by
    intro xs; induction xs with
    | nil =>
        intro rem out h
        cases rem with
        | nil => rfl
        | cons _ _ => simp at h
    | cons _ xs ih =>
        intro rem out h
        cases rem with
        | nil => simp at h
        | cons b rs =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
            rw [ih rs (b :: out) (Nat.succ.inj h)]
            simp [List.reverse_cons, List.append_assoc]
  simpa only [revW, sndWord_pairWord, List.append_nil] using congrArg sndWord (hfold w w [] rfl)

private theorem core_revW_id : CorePolyTimeFn (fun x : BinaryMachine.Word => x.reverse) := by
  let step : Bool → BinaryMachine.Word → BinaryMachine.Word → BinaryMachine.Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: sndWord acc)
  have hacc : CorePolyTimeFn (fun p : BinaryMachine.Word => fstWord (sndWord p)) :=
    core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_ite (core_comp core_headBit hrem)
        (core_consBit_of hout true) (core_consBit_of hout false)))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = u.length) 3 1
    (fun u => ⟨u, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, out, hacc_eq, hl⟩ => by
      subst hacc_eq
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [step], hl⟩
      | cons b rs =>
          exact ⟨rs, b :: out, by simp [step], by simp at hl ⊢; omega⟩)
  exact (core_snd_of hloop).of_eq fun x => by
    simpa only [revW, step] using revW_eq x

private theorem core_revW {f : BinaryMachine.Word → BinaryMachine.Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => (f x).reverse) :=
  core_comp core_revW_id hf

private def dropLeadingFalse (w : BinaryMachine.Word) : BinaryMachine.Word :=
  w.foldl (fun acc _ => if acc.head? == some false then acc.tail else acc) w

private theorem dropLeadingFalse_eq (w : BinaryMachine.Word) :
    dropLeadingFalse w = w.dropWhile (!·) := by
  let step : BinaryMachine.Word → Bool → BinaryMachine.Word := fun acc _ =>
    if acc.head? == some false then acc.tail else acc
  have hgen : ∀ (xs acc : BinaryMachine.Word),
      (acc.takeWhile (!·)).length ≤ xs.length →
      xs.foldl step acc = acc.dropWhile (!·) := by
    intro xs; induction xs with
    | nil =>
        intro acc hlen
        cases acc with
        | nil => rfl
        | cons b rest =>
            cases b with
            | false => simp at hlen
            | true => simp
    | cons _ xs ih =>
        intro acc hlen
        cases acc with
        | nil => simpa [step] using ih [] (Nat.zero_le _)
        | cons b rest =>
            cases b with
            | false =>
                have hlen' : (rest.takeWhile (!·)).length ≤ xs.length := by
                  simp only [List.takeWhile, Bool.not_false, List.length_cons] at hlen
                  omega
                simpa [step] using ih rest hlen'
            | true =>
                have hlen' : ((true :: rest).takeWhile (!·)).length ≤ xs.length := by
                  simp
                simpa [step] using ih (true :: rest) hlen'
  have htake : ∀ xs : BinaryMachine.Word, (xs.takeWhile (!·)).length ≤ xs.length := by
    intro xs; induction xs with
    | nil => simp
    | cons b bs ihb =>
        cases b
        · simp only [List.takeWhile_cons, Bool.not_false, ↓reduceIte, List.length_cons]
          exact Nat.succ_le_succ ihb
        · simp
  exact hgen w w (htake w)

private theorem core_dropLeadingFalse {f : BinaryMachine.Word → BinaryMachine.Word}
    (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => (f x).dropWhile (!·)) := by
  let step : Bool → BinaryMachine.Word → BinaryMachine.Word → BinaryMachine.Word := fun _ acc _ =>
    if acc.head? == some false then acc.tail else acc
  have hacc : CorePolyTimeFn (fun p : BinaryMachine.Word => fstWord (sndWord p)) :=
    core_fst_of core_snd
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_eq (core_comp core_headBit hacc) (core_const [false]))
      (core_tailW_of hacc) hacc).of_eq fun p => by
      dsimp only [step]
      cases fstWord (sndWord p) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  rcases hf with ⟨wf⟩
  have hf' : CorePolyTimeFn f := ⟨wf⟩
  have hloop := core_loopBits_bounded hf' hf' hstep
    (fun u acc => acc.length ≤ (f u).length) wf.coeff wf.deg (fun u => le_rfl)
    (fun u _ acc hacc_le => by
      refine ⟨le_trans hacc_le (wf.len_le u), ?_⟩
      dsimp only [step]
      split_ifs
      · exact le_trans (by cases acc <;> simp) hacc_le
      · exact hacc_le)
  exact hloop.of_eq fun x => dropLeadingFalse_eq (f x)

private theorem dropWhile_append_of_cons {α : Type} (p : α → Bool) :
    ∀ (xs ys : List α) {c : α} {cs : List α},
      xs.dropWhile p = c :: cs → (xs ++ ys).dropWhile p = c :: (cs ++ ys)
  | [], _, _, _, h => by simp at h
  | a :: as, ys, c, cs, h => by
      by_cases ha : p a = true
      · simp only [List.dropWhile_cons, ha, ↓reduceIte] at h
        simp only [List.cons_append, List.dropWhile_cons, ha, ↓reduceIte]
        exact dropWhile_append_of_cons p as ys h
      · simp only [List.dropWhile_cons, ha, Bool.false_eq_true, ↓reduceIte] at h
        simp only [List.cons_append, List.dropWhile_cons, ha, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        rfl

private theorem stripTrailingFalse_eq_natToBits :
    ∀ w : BinaryMachine.Word,
      (w.reverse.dropWhile (!·)).reverse = WindowCollapseAndMetaComplexity.natToBits (natOfBits w)
  | [] => by simp [natOfBits, WindowCollapseAndMetaComplexity.natToBits]
  | b :: bs => by
      have ih := stripTrailingFalse_eq_natToBits bs
      rw [List.reverse_cons]
      cases hdw : bs.reverse.dropWhile (!·) with
      | nil =>
          have hnb : natOfBits bs = 0 := by
            have h0 : WindowCollapseAndMetaComplexity.natToBits (natOfBits bs) = [] := by
              rw [← ih, hdw]; rfl
            cases hk : natOfBits bs with
            | zero => rfl
            | succ m =>
                rw [hk, WindowCollapseAndMetaComplexity.natToBits] at h0
                cases h0
          have hdrop : (bs.reverse ++ [b]).dropWhile (!·) = [b].dropWhile (!·) := by
            have hgen : ∀ l : BinaryMachine.Word, l.dropWhile (!·) = [] →
                (l ++ [b]).dropWhile (!·) = [b].dropWhile (!·) := by
              intro l hl; induction l with
              | nil => rfl
              | cons c cs ihc =>
                  cases c with
                  | true => simp at hl
                  | false =>
                      simp at hl ⊢
                      exact ihc hl
            exact hgen bs.reverse hdw
          rw [hdrop]
          cases b <;> simp [natOfBits, hnb, WindowCollapseAndMetaComplexity.natToBits]
      | cons c cs =>
          have hne : natOfBits bs ≠ 0 := by
            intro h0
            rw [h0, WindowCollapseAndMetaComplexity.natToBits] at ih
            rw [hdw] at ih
            simp at ih
          have hdrop : (bs.reverse ++ [b]).dropWhile (!·) = c :: (cs ++ [b]) :=
            dropWhile_append_of_cons (!·) bs.reverse [b] hdw
          rw [hdrop]
          simp only [List.reverse_cons] at ih ⊢
          rw [hdw, List.reverse_cons] at ih
          have hrev_eq : ((cs ++ [b]).reverse ++ [c]) = b :: (cs.reverse ++ [c]) := by
            simp only [List.reverse_append, List.reverse_singleton, List.cons_append,
              List.nil_append]
          rw [hrev_eq, ih]
          cases hk : natOfBits bs with
          | zero => exact False.elim (hne hk)
          | succ m =>
              cases b with
              | false =>
                  have hval : natOfBits (false :: bs) = (2 * m + 1) + 1 := by
                    simp [natOfBits, hk]; omega
                  have hm0 : ((2 * m + 1) + 1) % 2 = 0 := by omega
                  have hd0 : ((2 * m + 1) + 1) / 2 = m + 1 := by omega
                  rw [hval]
                  conv_rhs => rw [WindowCollapseAndMetaComplexity.natToBits]
                  simp [hm0, hd0, ← hk]
              | true =>
                  have hval : natOfBits (true :: bs) = (2 * m + 2) + 1 := by
                    simp [natOfBits, hk]; omega
                  have hm1 : ((2 * m + 2) + 1) % 2 = 1 := by omega
                  have hd1 : ((2 * m + 2) + 1) / 2 = m + 1 := by omega
                  rw [hval]
                  conv_rhs => rw [WindowCollapseAndMetaComplexity.natToBits]
                  simp [hm1, hd1, ← hk]

private theorem core_stripTrailingFalse {f : BinaryMachine.Word → BinaryMachine.Word}
    (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => WindowCollapseAndMetaComplexity.natToBits (natOfBits (f x))) :=
  (core_revW (core_dropLeadingFalse (core_revW hf))).of_eq fun x =>
    stripTrailingFalse_eq_natToBits (f x)

private theorem natToBits_injective : Function.Injective WindowCollapseAndMetaComplexity.natToBits := by
  intro a b h
  have hval : ∀ n : ℕ, natOfBits (WindowCollapseAndMetaComplexity.natToBits n) = n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        cases n with
        | zero => simp [WindowCollapseAndMetaComplexity.natToBits, natOfBits]
        | succ m =>
            rw [WindowCollapseAndMetaComplexity.natToBits]
            simp only [natOfBits]
            rw [ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by omega))]
            by_cases hm : (m + 1) % 2 = 1 <;> simp [hm] <;> omega
  have ha := hval a
  have hb := hval b
  rw [h] at ha
  exact ha.symm.trans hb

private def incBitsStep (acc : BinaryMachine.Word) : BinaryMachine.Word :=
  let carry := fstWord acc
  let rem := fstWord (sndWord acc)
  let revOut := sndWord (sndWord acc)
  if rem.isEmpty then acc
  else if carry.head? == some true then
    if rem.head? == some true then pairWord [true] (pairWord rem.tail (false :: revOut))
    else pairWord [] (pairWord rem.tail (true :: revOut))
  else pairWord [] (pairWord rem.tail (rem.headD false :: revOut))

private theorem incBitsStep_true_false (rem out : BinaryMachine.Word) :
    incBitsStep (pairWord [true] (pairWord (false :: rem) out)) =
      pairWord [] (pairWord rem (true :: out)) := by
  simp only [incBitsStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
    Bool.false_eq_true, ↓reduceIte, List.head?_cons, beq_self_eq_true,
    show (some false == some true) = false from rfl, List.tail_cons]

private theorem incBitsStep_true_true (rem out : BinaryMachine.Word) :
    incBitsStep (pairWord [true] (pairWord (true :: rem) out)) =
      pairWord [true] (pairWord rem (false :: out)) := by
  simp only [incBitsStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
    Bool.false_eq_true, ↓reduceIte, List.head?_cons, beq_self_eq_true, List.tail_cons]

private theorem incBitsStep_false_cons (carry : BinaryMachine.Word)
    (hc : (carry.head? == some true) = false) (b : Bool) (rem out : BinaryMachine.Word) :
    incBitsStep (pairWord carry (pairWord (b :: rem) out)) =
      pairWord [] (pairWord rem (b :: out)) := by
  simp only [incBitsStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
    Bool.false_eq_true, ↓reduceIte, hc, List.tail_cons, List.headD_cons]

private theorem incBits_foldl (xs carry out : BinaryMachine.Word) :
    let final := xs.foldl (fun acc _ => incBitsStep acc) (pairWord carry (pairWord xs out))
    (if (fstWord final).head? == some true then true :: sndWord (sndWord final)
      else sndWord (sndWord final)).reverse =
      out.reverse ++ (if carry.head? == some true then incBits xs else xs) := by
  induction xs generalizing carry out with
  | nil =>
      simp only [List.foldl_nil, fstWord_pairWord, sndWord_pairWord]
      cases h : carry.head? == some true <;> simp [incBits]
  | cons b bs ih =>
      by_cases hc : (carry.head? == some true) = true
      · cases b with
        | false =>
            have hst : incBitsStep (pairWord carry (pairWord (false :: bs) out)) =
                pairWord [] (pairWord bs (true :: out)) := by
              simp only [incBitsStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                Bool.false_eq_true, ↓reduceIte, hc, List.head?_cons,
                show (some false == some true) = false from rfl, List.tail_cons]
            dsimp only
            rw [List.foldl_cons, hst]
            have h := ih [] (true :: out)
            dsimp only at h
            simp only [hc, ↓reduceIte]
            simpa only [List.head?_nil, show (none == some true) = false from rfl,
              Bool.false_eq_true, ↓reduceIte, List.reverse_cons, List.append_assoc,
              List.singleton_append, incBits] using h
        | true =>
            have hst : incBitsStep (pairWord carry (pairWord (true :: bs) out)) =
                pairWord [true] (pairWord bs (false :: out)) := by
              simp only [incBitsStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                Bool.false_eq_true, ↓reduceIte, hc, List.head?_cons, beq_self_eq_true,
                List.tail_cons]
            dsimp only
            rw [List.foldl_cons, hst]
            have h := ih [true] (false :: out)
            dsimp only at h
            simp only [hc, ↓reduceIte]
            simpa only [List.head?_cons, beq_self_eq_true, ↓reduceIte,
              List.reverse_cons, List.append_assoc, List.singleton_append, incBits] using h
      · have hcf : (carry.head? == some true) = false := Bool.eq_false_iff.mpr hc
        dsimp only
        rw [List.foldl_cons, incBitsStep_false_cons carry hcf b bs out]
        have h := ih [] (b :: out)
        dsimp only at h
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        simpa only [List.head?_nil, show (none == some true) = false from rfl,
          Bool.false_eq_true, ↓reduceIte, List.reverse_cons, List.append_assoc,
          List.singleton_append] using h

private theorem core_incBits_id : CorePolyTimeFn incBits := by
  let step : Bool → BinaryMachine.Word → BinaryMachine.Word → BinaryMachine.Word := fun _ acc _ =>
    incBitsStep acc
  have hacc : CorePolyTimeFn (fun p : BinaryMachine.Word => fstWord (sndWord p)) :=
    core_fst_of core_snd
  have hcarry := core_fst_of hacc
  have hrem := core_fst_of (core_snd_of hacc)
  have hrev := core_snd_of (core_snd_of hacc)
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_ite (core_comp core_headBit hcarry)
        (core_ite (core_comp core_headBit hrem)
          (core_pair (core_const [true]) (core_pair (core_tailW_of hrem) (core_consBit_of hrev false)))
          (core_pair (core_const []) (core_pair (core_tailW_of hrem) (core_consBit_of hrev true))))
        (core_pair (core_const []) (core_pair (core_tailW_of hrem)
          (core_ite (core_comp core_headBit hrem)
            (core_consBit_of hrev true) (core_consBit_of hrev false)))))).of_eq fun p => by
      dsimp only [step, incBitsStep]
      cases fstWord (sndWord (fstWord (sndWord p))) with
      | nil => rfl
      | cons b _ =>
          cases fstWord (fstWord (sndWord p)) with
          | nil => cases b <;> rfl
          | cons c _ => cases c <;> cases b <;> rfl
  have hloop := core_loopBits_bounded core_id
    (core_pair (core_const [true]) (core_pair core_id (core_const []))) hstep
    (fun u acc => ∃ carry rem revOut, acc = pairWord carry (pairWord rem revOut) ∧
      carry.length ≤ 1 ∧ rem.length + revOut.length ≤ u.length) 5 1
    (fun u => ⟨[true], u, [], rfl, le_rfl, by simp⟩)
    (fun u _ acc ⟨carry, rem, revOut, hacc_eq, hc, hrr⟩ => by
      subst hacc_eq
      refine ⟨by simp only [pairWord_length, Nat.pow_one]; omega, ?_⟩
      dsimp only [step, incBitsStep]
      simp only [fstWord_pairWord, sndWord_pairWord]
      cases rem with
      | nil => exact ⟨carry, [], revOut, rfl, hc, hrr⟩
      | cons b rs =>
          by_cases hct : (carry.head? == some true) = true
          · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hct]
            cases b with
            | false =>
                refine ⟨[], rs, true :: revOut, rfl, Nat.zero_le 1, ?_⟩
                simp at hrr ⊢; omega
            | true =>
                refine ⟨[true], rs, false :: revOut, rfl, le_rfl, ?_⟩
                simp at hrr ⊢; omega
          · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hct]
            refine ⟨[], rs, b :: revOut, rfl, Nat.zero_le 1, ?_⟩
            simp at hrr ⊢; omega)
  have hpost : CorePolyTimeFn (fun x =>
      let res := x.foldl (fun acc _ => incBitsStep acc) (pairWord [true] (pairWord x []))
      (if (fstWord res).head? == some true then true :: sndWord (sndWord res)
        else sndWord (sndWord res)).reverse) :=
    (core_revW (core_ite (core_comp core_headBit (core_fst_of hloop))
      (core_consBit_of (core_snd_of (core_snd_of hloop)) true)
      (core_snd_of (core_snd_of hloop)))).of_eq fun x => by
      dsimp only [step]
      cases fstWord (x.foldl (fun acc _ => incBitsStep acc) (pairWord [true] (pairWord x []))) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  exact hpost.of_eq fun x => by
    have h := incBits_foldl x [true] []
    dsimp only at h
    simpa only [List.head?_cons, beq_self_eq_true, ↓reduceIte, List.reverse_nil, List.nil_append]
      using h

private theorem core_incBits {f : BinaryMachine.Word → BinaryMachine.Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => incBits (f x)) :=
  core_comp core_incBits_id hf

private def takeNStep (acc : BinaryMachine.Word) : BinaryMachine.Word :=
  let r := fstWord acc
  let revChunk := fstWord (sndWord acc)
  let ok := sndWord (sndWord acc)
  if ok.head? == some true then
    if r.isEmpty then pairWord [] (pairWord [] [])
    else pairWord r.tail (pairWord (r.headD false :: revChunk) [true])
  else acc

private theorem takeNStep_nil_rem :
    takeNStep (pairWord [] (pairWord [] [])) = pairWord [] (pairWord [] []) := rfl

private theorem takeNStep_nil_ok (revChunk : BinaryMachine.Word) :
    takeNStep (pairWord [] (pairWord revChunk [true])) = pairWord [] (pairWord [] []) := by
  simp only [takeNStep, fstWord_pairWord, sndWord_pairWord, List.head?_cons,
    beq_self_eq_true, ↓reduceIte, List.isEmpty_nil]

private theorem takeNStep_cons_ok (b : Bool) (bs revChunk : BinaryMachine.Word) :
    takeNStep (pairWord (b :: bs) (pairWord revChunk [true])) =
      pairWord bs (pairWord (b :: revChunk) [true]) := by
  simp only [takeNStep, fstWord_pairWord, sndWord_pairWord, List.head?_cons,
    beq_self_eq_true, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true,
    List.tail_cons, List.headD_cons]

private theorem takeNStep_foldl (nWord rem revChunk : BinaryMachine.Word) :
    nWord.foldl (fun acc _ => takeNStep acc) (pairWord rem (pairWord revChunk [true])) =
      if nWord.length ≤ rem.length then
        pairWord (rem.drop nWord.length) (pairWord ((rem.take nWord.length).reverse ++ revChunk) [true])
      else pairWord [] (pairWord [] []) := by
  induction nWord generalizing rem revChunk with
  | nil => simp
  | cons _ ns ih =>
      cases rem with
      | nil =>
          rw [List.foldl_cons, takeNStep_nil_ok]
          simp only [List.length_cons, List.length_nil, show ¬(ns.length + 1 ≤ 0) by omega,
            ↓reduceIte]
          clear ih
          induction ns with
          | nil => rfl
          | cons _ ns' ihn => rw [List.foldl_cons, takeNStep_nil_rem]; exact ihn
      | cons b bs =>
          rw [List.foldl_cons, takeNStep_cons_ok, ih bs (b :: revChunk)]
          simp only [List.length_cons, Nat.succ_le_succ_iff, List.drop_succ_cons,
            List.take_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append]

private def takeNCheck (nWord rem : BinaryMachine.Word) : BinaryMachine.Word :=
  nWord.foldl (fun acc _ => takeNStep acc) (pairWord rem (pairWord [] [true]))

private theorem core_takeNCheck {fn fr : BinaryMachine.Word → BinaryMachine.Word}
    (hn : CorePolyTimeFn fn) (hr : CorePolyTimeFn fr) :
    CorePolyTimeFn (fun x => takeNCheck (fn x) (fr x)) := by
  have hacc : CorePolyTimeFn (fun p : BinaryMachine.Word => fstWord (sndWord p)) :=
    core_fst_of core_snd
  have hrW := core_fst_of hacc
  have hchunk := core_fst_of (core_snd_of hacc)
  have hok := core_snd_of (core_snd_of hacc)
  have hstep : CorePolyTimeFn (fun p => takeNStep (fstWord (sndWord p))) :=
    (core_ite (core_comp core_headBit hok)
      (core_ite (core_isNil_of hrW)
        (core_pair (core_const []) (core_pair (core_const []) (core_const [])))
        (core_pair (core_tailW_of hrW)
          (core_pair (core_ite (core_comp core_headBit hrW)
            (core_consBit_of hchunk true) (core_consBit_of hchunk false)) (core_const [true]))))
      hacc).of_eq fun p => by
      dsimp only [takeNStep]
      cases fstWord (fstWord (sndWord p)) with
      | nil => cases sndWord (sndWord (fstWord (sndWord p))) <;> rfl
      | cons b _ =>
          cases b <;> cases sndWord (sndWord (fstWord (sndWord p))) <;> rfl
  rcases hr with ⟨wr⟩
  have hr' : CorePolyTimeFn fr := ⟨wr⟩
  exact core_loopBits_bounded hn (core_pair hr' (core_pair (core_const []) (core_const [true])))
    hstep
    (fun u acc => ∃ r revChunk ok, acc = pairWord r (pairWord revChunk ok) ∧
      r.length + revChunk.length ≤ (fr u).length ∧ ok.length ≤ 1)
    (3 * wr.coeff + 4) wr.deg
    (fun u => ⟨fr u, [], [true], rfl, by simp, le_rfl⟩)
    (fun u _ acc ⟨r, revChunk, ok, hacc_eq, hrr, hok_le⟩ => by
      subst hacc_eq
      have hfl := wr.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ wr.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      refine ⟨by simp only [pairWord_length]; rw [Nat.add_mul, Nat.mul_assoc]; omega, ?_⟩
      dsimp only [takeNStep]
      simp only [fstWord_pairWord, sndWord_pairWord]
      split_ifs with hok_t hr_e
      · exact ⟨[], [], [], rfl, Nat.zero_le _, Nat.zero_le 1⟩
      · cases r with
        | nil => simp at hr_e
        | cons _ rs =>
            exact ⟨rs, _ :: revChunk, [true], rfl, by simp at hrr ⊢; omega, le_rfl⟩
      · exact ⟨r, revChunk, ok, rfl, hrr, hok_le⟩)

private theorem bitsOfFin_finOfBits : ∀ (n : ℕ) (w : BinaryMachine.Word) (hw : w.length = n),
    bitsOfFin n (finOfBits w hw) = w
  | 0, [], _ => rfl
  | n + 1, b :: bs, hw => by
      have hlen : bs.length = n := Nat.succ.inj hw
      have hdiv : ((if b then 1 else 0) + 2 * natOfBits bs) / 2 = natOfBits bs := by
        cases b
        · simp
        · simp; omega
      simp only [bitsOfFin, finOfBits, natOfBits]
      congr 1
      · cases b <;> simp
      · have hfin : (⟨((if b then 1 else 0) + 2 * natOfBits bs) / 2, by
            have := natOfBits_lt_two_pow bs
            rw [hlen] at this
            omega⟩ : Fin (2 ^ n)) = finOfBits bs hlen := Fin.ext hdiv
        rw [hfin]
        exact bitsOfFin_finOfBits n bs hlen

private def nthWordStep (acc u : BinaryMachine.Word) : BinaryMachine.Word :=
  let nWord := fstWord u
  let idxCanon := sndWord (sndWord u)
  let rem := fstWord acc
  let cnt := fstWord (sndWord acc)
  let ans := sndWord (sndWord acc)
  if !ans.isEmpty then acc
  else if rem.head? == some true then
    let tk := takeNCheck nWord rem.tail
    if (sndWord (sndWord tk)).isEmpty then pairWord [] (pairWord cnt [])
    else if cnt == idxCanon then
      pairWord [] (pairWord cnt (true :: (fstWord (sndWord tk)).reverse))
    else
      pairWord (fstWord tk) (pairWord (incBits cnt) [])
  else pairWord [] (pairWord cnt [])

private theorem nthWordStep_ans_cons_bit (rem cnt : BinaryMachine.Word) (b : Bool)
    (ansTail u : BinaryMachine.Word) :
    nthWordStep (pairWord rem (pairWord cnt (b :: ansTail))) u =
      pairWord rem (pairWord cnt (b :: ansTail)) := by
  simp only [nthWordStep, sndWord_pairWord, List.isEmpty_cons, Bool.not_false, ↓reduceIte]

private theorem nthWordStep_nil (cnt u : BinaryMachine.Word) :
    nthWordStep (pairWord [] (pairWord cnt [])) u = pairWord [] (pairWord cnt []) := by
  simp only [nthWordStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.head?_nil,
    show (none == some true) = false from rfl]

private theorem nthWordStep_false (rest cnt u : BinaryMachine.Word) :
    nthWordStep (pairWord (false :: rest) (pairWord cnt [])) u = pairWord [] (pairWord cnt []) := by
  simp only [nthWordStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.head?_cons,
    show (some false == some true) = false from rfl]

private theorem nthWordStep_true_lt (n : ℕ) (rest cnt idxW : BinaryMachine.Word)
    (hlen : ¬ n ≤ rest.length) :
    nthWordStep (pairWord (true :: rest) (pairWord cnt []))
      (pairWord (List.replicate n true) idxW) = pairWord [] (pairWord cnt []) := by
  simp only [nthWordStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.head?_cons, beq_self_eq_true,
    List.tail_cons, takeNCheck, takeNStep_foldl, List.length_replicate, hlen]

private theorem nthWordStep_true_ge_eq (n : ℕ) (rest xs cnt : BinaryMachine.Word)
    (hlen : n ≤ rest.length) :
    nthWordStep (pairWord (true :: rest) (pairWord cnt []))
      (pairWord (List.replicate n true) (pairWord xs cnt)) =
      pairWord [] (pairWord cnt (true :: rest.take n)) := by
  simp only [nthWordStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.head?_cons, beq_self_eq_true,
    List.tail_cons, takeNCheck, takeNStep_foldl, List.length_replicate, hlen,
    List.isEmpty_cons, List.append_nil, List.reverse_reverse]

private theorem nthWordStep_true_ge_ne (n : ℕ) (rest xs cnt idxCanon : BinaryMachine.Word)
    (hlen : n ≤ rest.length) (hne : (cnt == idxCanon) = false) :
    nthWordStep (pairWord (true :: rest) (pairWord cnt []))
      (pairWord (List.replicate n true) (pairWord xs idxCanon)) =
      pairWord (rest.drop n) (pairWord (incBits cnt) []) := by
  simp only [nthWordStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.head?_cons, beq_self_eq_true,
    List.tail_cons, takeNCheck, takeNStep_foldl, List.length_replicate, hlen,
    List.isEmpty_cons, hne, Bool.false_eq_true]

private theorem incBits_natToBits_aux : ∀ n : ℕ,
    incBits (WindowCollapseAndMetaComplexity.natToBits n) =
      WindowCollapseAndMetaComplexity.natToBits (n + 1)
  | 0 => by simp [WindowCollapseAndMetaComplexity.natToBits, incBits]
  | m + 1 => by
      have ih := incBits_natToBits_aux ((m + 1) / 2)
      conv_lhs => rw [WindowCollapseAndMetaComplexity.natToBits]
      conv_rhs => rw [WindowCollapseAndMetaComplexity.natToBits]
      rcases Nat.mod_two_eq_zero_or_one (m + 1) with hm | hm
      · have hm2 : (m + 2) % 2 = 1 := by omega
        have hd2 : (m + 2) / 2 = (m + 1) / 2 := by omega
        simp [incBits, hm, hm2, hd2]
      · have hm2 : (m + 2) % 2 = 0 := by omega
        have hd2 : (m + 2) / 2 = (m + 1) / 2 + 1 := by omega
        simp [incBits, hm, hm2, hd2, ih]
decreasing_by exact Nat.div_lt_self (Nat.succ_pos m) (by omega)

private theorem nthWordStep_foldl (n idx : ℕ) (ys outW rem : BinaryMachine.Word) (m : ℕ) :
    rem.length ≤ ys.length → m ≤ idx →
      let u := pairWord (List.replicate n true) (pairWord outW (WindowCollapseAndMetaComplexity.natToBits idx))
      let ds := decodeWordListFixed n rem
      sndWord (sndWord (ys.foldl (fun acc _ => nthWordStep acc u)
        (pairWord rem (pairWord (WindowCollapseAndMetaComplexity.natToBits m) [])))) =
      encodeOptFin n (ds[idx - m]?) := by
  intro hrem hm
  dsimp only
  induction ys generalizing rem m with
  | nil =>
      simp only [List.length_nil, Nat.le_zero] at hrem
      have hr : rem = [] := List.eq_nil_of_length_eq_zero hrem
      subst hr
      simp [decodeWordListFixed, encodeOptFin]
  | cons _ ys' ih =>
      have hfold_idle : ∀ (zs : BinaryMachine.Word) (cnt : BinaryMachine.Word)
          (b : Bool) (ansTail u : BinaryMachine.Word),
          zs.foldl (fun acc _ => nthWordStep acc u) (pairWord [] (pairWord cnt (b :: ansTail))) =
            pairWord [] (pairWord cnt (b :: ansTail)) := by
        intro zs; induction zs with
        | nil => intro cnt b ansTail u; rfl
        | cons _ zs' ihz =>
            intro cnt b ansTail u
            rw [List.foldl_cons, nthWordStep_ans_cons_bit]
            exact ihz cnt b ansTail u
      have hfold_none : ∀ (zs cnt u : BinaryMachine.Word),
          sndWord (sndWord (zs.foldl (fun acc _ => nthWordStep acc u)
            (pairWord [] (pairWord cnt [])))) = [] := by
        intro zs; induction zs with
        | nil => intro cnt u; simp
        | cons _ zs' ihz =>
            intro cnt u
            rw [List.foldl_cons, nthWordStep_nil]
            exact ihz cnt u
      cases rem with
      | nil =>
          rw [List.foldl_cons, nthWordStep_nil]
          simp only [decodeWordListFixed, List.getElem?_nil, encodeOptFin]
          exact hfold_none ys' _ _
      | cons b rest =>
          cases b with
          | false =>
              rw [List.foldl_cons, nthWordStep_false]
              simp only [decodeWordListFixed, List.getElem?_nil, encodeOptFin]
              exact hfold_none ys' _ _
          | true =>
              by_cases hlen : n ≤ rest.length
              · rw [decodeWordListFixed]
                simp only [hlen, ↓reduceDIte]
                by_cases heq : m = idx
                · subst heq
                  rw [List.foldl_cons, nthWordStep_true_ge_eq n rest outW _ hlen,
                    hfold_idle ys']
                  simp only [sndWord_pairWord, Nat.sub_self, List.getElem?_cons_zero,
                    encodeOptFin, bitsOfFin_finOfBits]
                · have hne : (WindowCollapseAndMetaComplexity.natToBits m ==
                      WindowCollapseAndMetaComplexity.natToBits idx) = false :=
                    beq_false_of_ne (fun h => heq (natToBits_injective h))
                  rw [List.foldl_cons, nthWordStep_true_ge_ne n rest outW
                      (WindowCollapseAndMetaComplexity.natToBits m)
                      (WindowCollapseAndMetaComplexity.natToBits idx) hlen hne,
                    incBits_natToBits_aux]
                  have hdrop_len : (rest.drop n).length ≤ ys'.length := by
                    simp only [List.length_drop, List.length_cons] at hrem ⊢
                    omega
                  have hsub : idx - m = (idx - (m + 1)) + 1 := by omega
                  rw [hsub, List.getElem?_cons_succ]
                  exact ih (rest.drop n) (m + 1) hdrop_len (by omega)
              · rw [List.foldl_cons, nthWordStep_true_lt n rest _ _ hlen, decodeWordListFixed]
                simp only [hlen, ↓reduceDIte, List.getElem?_nil, encodeOptFin]
                exact hfold_none ys' _ _

private theorem incBits_len_le_aux : ∀ w : BinaryMachine.Word, (incBits w).length ≤ w.length + 1
  | [] => le_rfl
  | false :: _ => Nat.le_succ _
  | true :: bs => Nat.succ_le_succ (incBits_len_le_aux bs)

private theorem core_nthWordFixedAux :
    CorePolyTimeFn (fun u =>
      let outW := fstWord (sndWord u)
      sndWord (sndWord (outW.foldl (fun acc _ => nthWordStep acc u) (pairWord outW (pairWord [] []))))) := by
  let step : Bool → BinaryMachine.Word → BinaryMachine.Word → BinaryMachine.Word := fun _ acc u =>
    nthWordStep acc u
  have hacc : CorePolyTimeFn (fun p : BinaryMachine.Word => fstWord (sndWord p)) :=
    core_fst_of core_snd
  have hu : CorePolyTimeFn (fun p : BinaryMachine.Word => sndWord (sndWord p)) :=
    core_snd_of core_snd
  have hnW := core_fst_of hu
  have hidx := core_snd_of (core_snd_of hu)
  have hrem := core_fst_of hacc
  have hcnt := core_fst_of (core_snd_of hacc)
  have hans := core_snd_of (core_snd_of hacc)
  have htk := core_takeNCheck hnW (core_tailW_of hrem)
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hans)
      (core_ite (core_comp core_headBit hrem)
        (core_ite (core_isNil_of (core_snd_of (core_snd_of htk)))
          (core_pair (core_const []) (core_pair hcnt (core_const [])))
          (core_iteBool (core_eq hcnt hidx)
            (core_pair (core_const []) (core_pair hcnt
              (core_consBit_of (core_revW (core_fst_of (core_snd_of htk))) true)))
            (core_pair (core_fst_of htk) (core_pair (core_incBits hcnt) (core_const [])))))
        (core_pair (core_const []) (core_pair hcnt (core_const []))))
      hacc).of_eq fun p => by
      dsimp only [step, nthWordStep]
      cases sndWord (sndWord (fstWord (sndWord p))) with
      | nil =>
          simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases fstWord (fstWord (sndWord p)) with
          | nil => rfl
          | cons b _ =>
              cases b with
              | false => rfl
              | true =>
                  simp only [List.head?_cons, beq_self_eq_true, ↓reduceIte]
                  have hcond : ∀ (c : Bool) {α : Type} (t f : α),
                      (if ([c].head? == some true) = true then t else f) = (if c = true then t else f) := by
                    intro c _ t f; cases c <;> rfl
                  exact hcond _ _ _
      | cons _ _ => rfl
  have houtW := core_fst_of core_snd
  have hloop := core_loopBits_bounded houtW (core_pair houtW (core_pair (core_const []) (core_const [])))
    hstep
    (fun u acc => ∃ rem cnt ans, acc = pairWord rem (pairWord cnt ans) ∧
      rem.length + cnt.length ≤ (fstWord (sndWord u)).length ∧
      ans.length ≤ (fstWord u).length + 1)
    5 1
    (fun u => ⟨fstWord (sndWord u), [], [], rfl, by simp, Nat.zero_le _⟩)
    (fun u _ acc ⟨rem, cnt, ans, hacc_eq, hrc, ha⟩ => by
      subst hacc_eq
      have h1 : (fstWord (sndWord u)).length ≤ u.length :=
        le_trans (fstWord_length_le _) (sndWord_length_le _)
      have h2 : (fstWord u).length ≤ u.length := fstWord_length_le _
      refine ⟨by simp only [pairWord_length, Nat.pow_one]; omega, ?_⟩
      dsimp only [step, nthWordStep]
      simp only [fstWord_pairWord, sndWord_pairWord]
      cases ans with
      | cons _ _ => exact ⟨rem, cnt, _, rfl, hrc, ha⟩
      | nil =>
          simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases rem with
          | nil => exact ⟨[], cnt, [], rfl, by omega, Nat.zero_le _⟩
          | cons b rest =>
              simp only [List.length_cons] at hrc
              cases b with
              | false => exact ⟨[], cnt, [], rfl, by simp only [List.length_nil, Nat.zero_add]; omega, Nat.zero_le _⟩
              | true =>
                  simp only [List.head?_cons, beq_self_eq_true, ↓reduceIte, List.tail_cons,
                    takeNCheck, takeNStep_foldl]
                  by_cases hlen : (fstWord u).length ≤ rest.length
                  · simp only [hlen, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
                      List.isEmpty_cons, Bool.false_eq_true, List.append_nil, List.reverse_reverse]
                    by_cases heq : (cnt == sndWord (sndWord u)) = true
                    · simp only [heq, ↓reduceIte]
                      refine ⟨[], cnt, true :: rest.take (fstWord u).length, rfl,
                        by simp only [List.length_nil, Nat.zero_add]; omega, ?_⟩
                      simp only [List.length_cons, List.length_take_of_le hlen, le_rfl]
                    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
                      refine ⟨rest.drop (fstWord u).length, incBits cnt, [], rfl, ?_, Nat.zero_le _⟩
                      have hinc := incBits_len_le_aux cnt
                      simp only [List.length_drop]
                      omega
                  · simp only [hlen, ↓reduceIte, sndWord_pairWord, List.isEmpty_nil]
                    exact ⟨[], cnt, [], rfl, by simp only [List.length_nil, Nat.zero_add]; omega, Nat.zero_le _⟩)
  exact core_snd_of (core_snd_of hloop)

private theorem evalTransducer_mono {p : BinaryMachine.Program} {input w : BinaryMachine.Word}
    {t₁ t₂ : ℕ} (h : evalTransducer p input t₁ = some w) (hle : t₁ ≤ t₂) :
    evalTransducer p input t₂ = some w := by
  obtain ⟨t, ht, final, hex, hhalt⟩ := (evalTransducer_spec p input t₁ w).mp h
  exact (evalTransducer_spec p input t₂ w).mpr ⟨t, le_trans ht hle, final, hex, hhalt⟩

private theorem nat_log2_le_self_aux (k : ℕ) : Nat.log 2 k ≤ k := by
  cases k with
  | zero => simp
  | succ m =>
      have hpow : 2 ^ Nat.log 2 (m + 1) ≤ m + 1 := Nat.pow_log_le_self 2 (by omega)
      have hlt : ∀ r : ℕ, r < 2 ^ r := fun r => by
        induction r with
        | zero => decide
        | succ s ih => rw [pow_succ, mul_two]; omega
      exact le_trans (le_of_lt (hlt (Nat.log 2 (m + 1)))) hpow

private noncomputable def pPrinterNthWordFn (P : ClockedPPrinter) (z : BinaryMachine.Word) :
    BinaryMachine.Word :=
  let outW := evalBMCodeBounded (2 * P.polyC) P.polyK (encBMProg P.prog) (fstWord z)
  let u := pairWord (fstWord z)
    (pairWord outW (WindowCollapseAndMetaComplexity.natToBits (natOfBits (sndWord z))))
  sndWord (sndWord (outW.foldl (fun acc _ => nthWordStep acc u) (pairWord outW (pairWord [] []))))

private theorem core_pPrinterNthWordFn (P : ClockedPPrinter) :
    CorePolyTimeFn (pPrinterNthWordFn P) := by
  have hout : CorePolyTimeFn (fun z =>
      evalBMCodeBounded (2 * P.polyC) P.polyK (encBMProg P.prog) (fstWord z)) :=
    (core_evalBMCodeBounded (core_const (encBMProg P.prog)) core_fst
      (core_const (List.replicate (2 * P.polyC) true)) P.polyK).of_eq fun z => by
      simp only [List.length_replicate]
  have hidx := core_stripTrailingFalse core_snd
  have hu := core_pair core_fst (core_pair hout hidx)
  exact (core_comp core_nthWordFixedAux hu).of_eq fun z => by
    simp only [pPrinterNthWordFn, fstWord_pairWord, sndWord_pairWord]

private theorem pPrinterNthWordFn_spec (P : ClockedPPrinter) (n : ℕ) (w : BinaryMachine.Word)
    (_hw : natOfBits w < P.steps n) :
    pPrinterNthWordFn P (pairWord (List.replicate n true) w) =
      encodeOptFin n (getElem? (P.enum n) (natOfBits w)) := by
  have h1 : 1 ≤ (n + 1) ^ P.polyK := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hbud : P.steps n ≤ (2 * P.polyC + 1) * (n + 1) ^ P.polyK := by
    unfold ClockedPPrinter.steps
    rw [Nat.add_mul, Nat.two_mul, Nat.add_mul, Nat.one_mul]
    have hmul : P.polyC ≤ P.polyC * (n + 1) ^ P.polyK := Nat.le_mul_of_pos_right _ h1
    omega
  have heval : evalTransducer P.prog (List.replicate n true) ((2 * P.polyC + 1) * (n + 1) ^ P.polyK) =
      some (P.outputWord n) :=
    evalTransducer_mono (P.outputWord_spec n) hbud
  have hout_eq : evalBMCodeBounded (2 * P.polyC) P.polyK (encBMProg P.prog) (List.replicate n true) =
      P.outputWord n := by
    rw [evalBMCodeBounded_eq, List.length_replicate, heval]
    rfl
  unfold pPrinterNthWordFn
  simp only [fstWord_pairWord, sndWord_pairWord, hout_eq]
  have hfold := nthWordStep_foldl n (natOfBits w) (P.outputWord n) (P.outputWord n)
    (P.outputWord n) 0 le_rfl (Nat.zero_le _)
  dsimp only at hfold
  simpa only [WindowCollapseAndMetaComplexity.natToBits, Nat.sub_zero, ClockedPPrinter.enum]
    using hfold

private noncomputable def pPrinterIndexWitness (P : ClockedPPrinter) :
    BMTransducerWitness (pPrinterNthWordFn P) :=
  Classical.choice ((corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_pPrinterNthWordFn P))

/-- Physical `ClockedBoundedIndexDecoder` compiled from a `ClockedPPrinter` via uniform binary
universal simulation (`core_evalBMCodeBounded`) and `nthWordStep`. -/
noncomputable def ClockedPPrinter.toBoundedIndexDecoder (P : ClockedPPrinter) :
    ClockedBoundedIndexDecoder :=
  let w := pPrinterIndexWitness P
  { polyC := P.polyC
    polyK := P.polyK
    prog := w.prog
    timeC := w.coeff * (2 * P.polyC + 5) ^ w.deg
    timeK := max P.polyK 1 * w.deg
    halts := fun n i => by
      refine ⟨pPrinterNthWordFn P (indexInputWord (P.polyC * (n + 1) ^ P.polyK + P.polyC) n i), ?_⟩
      let inp := indexInputWord (P.polyC * (n + 1) ^ P.polyK + P.polyC) n i
      have hlen_inp : inp.length + 1 ≤ (2 * P.polyC + 5) * (n + 1) ^ max P.polyK 1 := by
        have hlog : Nat.log 2 (P.polyC * (n + 1) ^ P.polyK + P.polyC) ≤
            P.polyC * (n + 1) ^ P.polyK + P.polyC := nat_log2_le_self_aux _
        have h1n : (n + 1) ^ 1 ≤ (n + 1) ^ max P.polyK 1 :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
        have hkn : (n + 1) ^ P.polyK ≤ (n + 1) ^ max P.polyK 1 :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
        have h1p : 1 ≤ (n + 1) ^ max P.polyK 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hli : inp.length = 2 * n + 1 + (Nat.log 2 (P.polyC * (n + 1) ^ P.polyK + P.polyC) + 1) := by
          simp only [inp, indexInputWord, pairWord_length, List.length_replicate, bitsOfFin_length]
          omega
        have hm_mul : P.polyC * (n + 1) ^ P.polyK ≤ P.polyC * (n + 1) ^ max P.polyK 1 :=
          Nat.mul_le_mul_left _ hkn
        have hm_b : P.polyC ≤ P.polyC * (n + 1) ^ max P.polyK 1 :=
          Nat.le_mul_of_pos_right _ h1p
        rw [hli]
        rw [Nat.pow_one] at h1n
        rw [Nat.add_mul (2 * P.polyC) 5, Nat.mul_assoc 2 P.polyC]
        omega
      have hpow : (inp.length + 1) ^ w.deg ≤
          (2 * P.polyC + 5) ^ w.deg * (n + 1) ^ (max P.polyK 1 * w.deg) := by
        calc (inp.length + 1) ^ w.deg
            ≤ ((2 * P.polyC + 5) * (n + 1) ^ max P.polyK 1) ^ w.deg :=
              Nat.pow_le_pow_left hlen_inp w.deg
          _ = (2 * P.polyC + 5) ^ w.deg * ((n + 1) ^ max P.polyK 1) ^ w.deg := Nat.mul_pow _ _ _
          _ = (2 * P.polyC + 5) ^ w.deg * (n + 1) ^ (max P.polyK 1 * w.deg) := by
              rw [← Nat.pow_mul]
      have hbud : w.coeff * (inp.length + 1) ^ w.deg ≤
          w.coeff * (2 * P.polyC + 5) ^ w.deg * (n + 1) ^ (max P.polyK 1 * w.deg) +
            w.coeff * (2 * P.polyC + 5) ^ w.deg := by
        calc w.coeff * (inp.length + 1) ^ w.deg
            ≤ w.coeff * ((2 * P.polyC + 5) ^ w.deg * (n + 1) ^ (max P.polyK 1 * w.deg)) :=
              Nat.mul_le_mul_left _ hpow
          _ = w.coeff * (2 * P.polyC + 5) ^ w.deg * (n + 1) ^ (max P.polyK 1 * w.deg) := by
              rw [Nat.mul_assoc]
          _ ≤ _ := Nat.le_add_right _ _
      exact evalTransducer_mono (w.spec inp) hbud }

/-- Exact decoding specification: `(P.toBoundedIndexDecoder).decode n i = (P.enum n)[i.val]?`. -/
theorem ClockedPPrinter.toBoundedIndexDecoder_decode (P : ClockedPPrinter) (n : ℕ)
    (i : Fin (P.toBoundedIndexDecoder.bound n)) :
    P.toBoundedIndexDecoder.decode n i = getElem? (P.enum n) i.val := by
  let D := P.toBoundedIndexDecoder
  let inp := indexInputWord (D.bound n) n i
  have h1 : ∃ w, evalTransducer D.prog inp (D.time n) = some w := D.halts n i
  rcases h1 with ⟨out, hout⟩
  have hlen_inp : inp.length + 1 ≤ (2 * P.polyC + 5) * (n + 1) ^ max P.polyK 1 := by
    have hlog : Nat.log 2 (D.bound n) ≤ D.bound n := nat_log2_le_self_aux _
    have h1n : (n + 1) ^ 1 ≤ (n + 1) ^ max P.polyK 1 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
    have hkn : (n + 1) ^ P.polyK ≤ (n + 1) ^ max P.polyK 1 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have hm_mul : P.polyC * (n + 1) ^ P.polyK ≤ P.polyC * (n + 1) ^ max P.polyK 1 :=
      Nat.mul_le_mul_left _ hkn
    have h1p : 1 ≤ (n + 1) ^ max P.polyK 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hm_b : P.polyC ≤ P.polyC * (n + 1) ^ max P.polyK 1 :=
      Nat.le_mul_of_pos_right _ h1p
    have hli : inp.length = 2 * n + 1 + (Nat.log 2 (D.bound n) + 1) := by
      simp only [inp, indexInputWord, pairWord_length, List.length_replicate, bitsOfFin_length]
      omega
    rw [hli]
    rw [Nat.pow_one] at h1n
    change _ ≤ (2 * P.polyC + 5) * (n + 1) ^ max P.polyK 1
    rw [Nat.add_mul (2 * P.polyC) 5, Nat.mul_assoc 2 P.polyC]
    have hdb : D.bound n = P.polyC * (n + 1) ^ P.polyK + P.polyC := rfl
    omega
  let w := pPrinterIndexWitness P
  have hpow : (inp.length + 1) ^ w.deg ≤
      (2 * P.polyC + 5) ^ w.deg * (n + 1) ^ (max P.polyK 1 * w.deg) := by
    calc (inp.length + 1) ^ w.deg
        ≤ ((2 * P.polyC + 5) * (n + 1) ^ max P.polyK 1) ^ w.deg :=
          Nat.pow_le_pow_left hlen_inp w.deg
      _ = (2 * P.polyC + 5) ^ w.deg * ((n + 1) ^ max P.polyK 1) ^ w.deg := Nat.mul_pow _ _ _
      _ = (2 * P.polyC + 5) ^ w.deg * (n + 1) ^ (max P.polyK 1 * w.deg) := by
          rw [← Nat.pow_mul]
  have hbud : w.coeff * (inp.length + 1) ^ w.deg ≤ D.time n := by
    change _ ≤ w.coeff * (2 * P.polyC + 5) ^ w.deg * (n + 1) ^ (max P.polyK 1 * w.deg) +
      w.coeff * (2 * P.polyC + 5) ^ w.deg
    have := Nat.mul_le_mul_left w.coeff hpow
    rw [← Nat.mul_assoc] at this
    omega
  have hev_fn : evalTransducer D.prog inp (D.time n) = some (pPrinterNthWordFn P inp) :=
    evalTransducer_mono (w.spec inp) hbud
  have hout_eq : out = pPrinterNthWordFn P inp := by
    have := hout.symm.trans hev_fn
    exact Option.some.inj this
  unfold ClockedBoundedIndexDecoder.decode
  rw [hout, Option.getD_some, hout_eq]
  have hbits : natOfBits (bitsOfFin (Nat.log 2 (D.bound n) + 1)
      ⟨i.val, lt_trans i.isLt (Nat.lt_pow_succ_log_self (by omega) (D.bound n))⟩) = i.val :=
    natOfBits_bitsOfFin _ _
  have hfn := pPrinterNthWordFn_spec P n
    (bitsOfFin (Nat.log 2 (D.bound n) + 1)
      ⟨i.val, lt_trans i.isLt (Nat.lt_pow_succ_log_self (by omega) (D.bound n))⟩)
    (by rw [hbits]; exact i.isLt)
  rw [show inp = pairWord (List.replicate n true) (bitsOfFin (Nat.log 2 (D.bound n) + 1)
      ⟨i.val, lt_trans i.isLt (Nat.lt_pow_succ_log_self (by omega) (D.bound n))⟩) from rfl]
  rw [hfn, hbits, decodeOptFin_encodeOptFin]

/-- Concrete physical `ClockedDecompressor` compiled directly from a `ClockedPPrinter`. -/
noncomputable def clockedPPrinterDecompressor (P : ClockedPPrinter) : ClockedDecompressor :=
  let w := pPrinterIndexWitness P
  { prog := w.prog
    time := fun n m => w.coeff * (2 * n + m + 2) ^ w.deg
    halts := fun n m p => by
      refine ⟨pPrinterNthWordFn P (pairWord (List.replicate n true) (bitsOfFin m p)), ?_⟩
      have hlen : (pairWord (List.replicate n true) (bitsOfFin m p)).length + 1 = 2 * n + m + 2 := by
        simp only [pairWord_length, List.length_replicate, bitsOfFin_length]
      simpa only [hlen] using w.spec (pairWord (List.replicate n true) (bitsOfFin m p)) }

/-- **Clocked Allender (`1987`) `K^t` Theorem (`clocked_pPrintable_subset_kt_log`):**
Every accepting string of a clocked `P`-printable language has `O(log n)` time-bounded description
complexity relative to the physical clocked decompressor `clockedPPrinterDecompressor P`. -/
theorem clocked_pPrintable_subset_kt_log {L : BitLang} {P : ClockedPPrinter}
    (hP : IsClockedPrintedBy L P) (n : ℕ) (x : Fin (2 ^ n)) (hx : L n x = true) :
    IsClockedKtCompressible (clockedPPrinterDecompressor P) (Nat.log 2 (P.steps n) + 1)
      ((clockedPPrinterDecompressor P).time n (Nat.log 2 (P.steps n) + 1)) x := by
  have hmem : x ∈ P.enum n := (hP n x).mp hx
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
  have hsteps : i < P.steps n := lt_of_lt_of_le hi (P.enum_length_le_steps n)
  have hlt_pow : i < 2 ^ (Nat.log 2 (P.steps n) + 1) :=
    lt_trans hsteps (Nat.lt_pow_succ_log_self (by omega) (P.steps n))
  refine ⟨Nat.log 2 (P.steps n) + 1, ⟨i, hlt_pow⟩, le_rfl, le_rfl, ?_⟩
  unfold ClockedDecompressor.toLegacy ClockedDecompressor.decomp
  dsimp only [clockedPPrinterDecompressor]
  let w := pPrinterIndexWitness P
  let inp := pairWord (List.replicate n true) (bitsOfFin (Nat.log 2 (P.steps n) + 1) ⟨i, hlt_pow⟩)
  have hlen : inp.length + 1 = 2 * n + (Nat.log 2 (P.steps n) + 1) + 2 := by
    simp only [inp, pairWord_length, List.length_replicate, bitsOfFin_length]
  have hev : evalTransducer w.prog inp (w.coeff * (2 * n + (Nat.log 2 (P.steps n) + 1) + 2) ^ w.deg) =
      some (pPrinterNthWordFn P inp) := by
    simpa only [hlen] using w.spec inp
  have hbits : natOfBits (bitsOfFin (Nat.log 2 (P.steps n) + 1) ⟨i, hlt_pow⟩) = i :=
    natOfBits_bitsOfFin _ _
  rw [hev, Option.getD_some, pPrinterNthWordFn_spec P n _ (by rw [hbits]; exact hsteps), hbits]
  rw [List.getElem?_eq_getElem hi, hget, decodeOptFin_encodeOptFin]

private theorem take_append_le_aux {α : Type*} :
    ∀ (l₁ l₂ : List α) (n : ℕ), n ≤ l₁.length → (l₁ ++ l₂).take n = l₁.take n
  | [], _, 0, _ => rfl
  | [], _, _ + 1, hn => by simp at hn
  | _ :: _, _, 0, _ => rfl
  | a :: l₁, l₂, n + 1, hn => by
      simp only [List.cons_append, List.take_succ_cons]
      exact congrArg (a :: ·) (take_append_le_aux l₁ l₂ n (Nat.le_of_succ_le_succ hn))

private def padBitsStep (acc : BinaryMachine.Word) : BinaryMachine.Word :=
  let kRem := fstWord acc
  let wRem := fstWord (sndWord acc)
  let revOut := sndWord (sndWord acc)
  if kRem.isEmpty then acc
  else pairWord kRem.tail (pairWord wRem.tail (wRem.headD false :: revOut))

private theorem padBitsStep_cons (k0 : Bool) (ks rem revOut : BinaryMachine.Word) :
    padBitsStep (pairWord (k0 :: ks) (pairWord rem revOut)) =
      pairWord ks (pairWord rem.tail (rem.headD false :: revOut)) := by
  simp only [padBitsStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
    Bool.false_eq_true, ↓reduceIte, List.tail_cons]

private theorem padBitsStep_foldl :
    ∀ (kWord wRem revOut : BinaryMachine.Word),
      (sndWord (sndWord (kWord.foldl (fun acc _ => padBitsStep acc)
        (pairWord kWord (pairWord wRem revOut))))).reverse =
        revOut.reverse ++ (wRem ++ List.replicate kWord.length false).take kWord.length
  | [], wRem, revOut => by simp
  | k0 :: ks, [], revOut => by
      rw [List.foldl_cons, padBitsStep_cons]
      simpa only [List.tail_nil, List.headD_nil, List.length_cons, List.nil_append,
        List.replicate_succ, List.take_succ_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using padBitsStep_foldl ks [] (false :: revOut)
  | k0 :: ks, b :: bs, revOut => by
      rw [List.foldl_cons, padBitsStep_cons]
      have ih := padBitsStep_foldl ks bs (b :: revOut)
      have htake_eq : ((b :: bs) ++ List.replicate (ks.length + 1) false).take (ks.length + 1) =
          b :: (bs ++ List.replicate ks.length false).take ks.length := by
        simp only [List.cons_append, List.take_succ_cons]
        congr 1
        have hrep : ∀ (xs : BinaryMachine.Word) (m : ℕ),
            (xs ++ List.replicate (m + 1) false).take m = (xs ++ List.replicate m false).take m := by
          intro xs m
          rw [List.replicate_add m 1, ← List.append_assoc]
          exact take_append_le_aux _ _ _
            (by simp only [List.length_append, List.length_replicate]; omega)
        exact hrep bs ks.length
      simpa only [List.tail_cons, List.headD_cons, List.length_cons, List.reverse_cons,
        List.append_assoc, List.singleton_append, htake_eq] using ih

private theorem core_padBits {fw fk : BinaryMachine.Word → BinaryMachine.Word}
    (hw : CorePolyTimeFn fw) (hk : CorePolyTimeFn fk) :
    CorePolyTimeFn (fun x => (fw x ++ List.replicate (fk x).length false).take (fk x).length) := by
  let step : Bool → BinaryMachine.Word → BinaryMachine.Word → BinaryMachine.Word := fun _ acc _ =>
    padBitsStep acc
  have hacc := core_fst_of core_snd
  have hkRem := core_fst_of hacc
  have hwRem := core_fst_of (core_snd_of hacc)
  have hrev := core_snd_of (core_snd_of hacc)
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hkRem) hacc
      (core_pair (core_tailW_of hkRem) (core_pair (core_tailW_of hwRem)
        (core_ite (core_comp core_headBit hwRem)
          (core_consBit_of hrev true) (core_consBit_of hrev false))))).of_eq fun p => by
      dsimp only [step, padBitsStep]
      cases fstWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons _ _ =>
          cases fstWord (sndWord (fstWord (sndWord p))) with
          | nil => rfl
          | cons b _ => cases b <;> rfl
  rcases hw with ⟨ww⟩
  rcases hk with ⟨wk⟩
  have hw' : CorePolyTimeFn fw := ⟨ww⟩
  have hk' : CorePolyTimeFn fk := ⟨wk⟩
  have hloop := core_loopBits_bounded hk' (core_pair hk' (core_pair hw' (core_const [])))
    hstep
    (fun u acc => ∃ kR wR revO, acc = pairWord kR (pairWord wR revO) ∧
      kR.length + revO.length ≤ (fk u).length ∧ wR.length ≤ (fw u).length)
    (2 * wk.coeff + 2 * ww.coeff + 5) (max wk.deg ww.deg)
    (fun u => ⟨fk u, fw u, [], rfl, by simp, le_rfl⟩)
    (fun u _ acc ⟨kR, wR, revO, hacc_eq, hkr, hw_le⟩ => by
      subst hacc_eq
      have hn1 : 1 ≤ (u.length + 1) ^ (max wk.deg ww.deg) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hkf : (fk u).length ≤ wk.coeff * (u.length + 1) ^ (max wk.deg ww.deg) :=
        le_trans (wk.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
      have hwf : (fw u).length ≤ ww.coeff * (u.length + 1) ^ (max wk.deg ww.deg) :=
        le_trans (ww.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
      refine ⟨by
        simp only [pairWord_length]
        rw [Nat.add_mul (2 * wk.coeff + 2 * ww.coeff) 5, Nat.add_mul (2 * wk.coeff) (2 * ww.coeff),
          Nat.mul_assoc 2 wk.coeff, Nat.mul_assoc 2 ww.coeff]
        omega, ?_⟩
      dsimp only [step, padBitsStep]
      simp only [fstWord_pairWord, sndWord_pairWord]
      cases kR with
      | nil => exact ⟨[], wR, revO, rfl, hkr, hw_le⟩
      | cons _ ks =>
          refine ⟨ks, wR.tail, wR.headD false :: revO, rfl, by simp at hkr ⊢; omega, ?_⟩
          exact le_trans (by cases wR <;> simp) hw_le)
  exact (core_revW (core_snd_of (core_snd_of hloop))).of_eq fun x => by
    dsimp only [step]
    simpa only [List.reverse_nil, List.nil_append] using padBitsStep_foldl (fk x) (fw x) []

private theorem bitsOfFin_eq_natToBits_pad :
    ∀ (k i : ℕ) (hi : i < 2 ^ k),
      bitsOfFin k ⟨i, hi⟩ =
        (WindowCollapseAndMetaComplexity.natToBits i ++ List.replicate k false).take k
  | 0, 0, _ => rfl
  | k + 1, 0, _ => by
      have ih := bitsOfFin_eq_natToBits_pad k 0 (Nat.two_pow_pos k)
      have h0 : WindowCollapseAndMetaComplexity.natToBits 0 = [] := by
        simp [WindowCollapseAndMetaComplexity.natToBits]
      simp only [bitsOfFin, Nat.zero_mod, show (0 == 1) = false from rfl, Nat.zero_div,
        h0, List.nil_append, List.replicate_succ, List.take_succ_cons]
      congr 1
      simpa only [h0, List.nil_append] using ih
  | k + 1, m + 1, hi => by
      have hhalf : (m + 1) / 2 < 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_two] at hi
        omega
      have ih := bitsOfFin_eq_natToBits_pad k ((m + 1) / 2) hhalf
      have hrep : ∀ (xs : BinaryMachine.Word),
          (xs ++ List.replicate (k + 1) false).take k = (xs ++ List.replicate k false).take k := by
        intro xs
        rw [List.replicate_add k 1, ← List.append_assoc]
        exact take_append_le_aux _ _ _
          (by simp only [List.length_append, List.length_replicate]; omega)
      conv_rhs => rw [WindowCollapseAndMetaComplexity.natToBits]
      simp only [bitsOfFin, List.cons_append, List.take_succ_cons, hrep, ih]
      congr 1

private theorem natToBits_length_eq_log_succ :
    ∀ k : ℕ, 1 ≤ k → (WindowCollapseAndMetaComplexity.natToBits k).length = Nat.log 2 k + 1
  | 0, hk => absurd hk (by omega)
  | 1, _ => by
      rw [WindowCollapseAndMetaComplexity.natToBits]
      simp [WindowCollapseAndMetaComplexity.natToBits, Nat.log_one_right]
  | m + 2, _ => by
      have hk2 : 1 ≤ (m + 2) / 2 := by omega
      have ih := natToBits_length_eq_log_succ ((m + 2) / 2) hk2
      rw [WindowCollapseAndMetaComplexity.natToBits, List.length_cons, ih]
      have hlog : Nat.log 2 (m + 2) = Nat.log 2 ((m + 2) / 2) + 1 :=
        Nat.log_of_one_lt_of_le (by omega) (by omega)
      omega

private theorem encodeWordListFixed_append (n : ℕ) (xs ys : List (Fin (2 ^ n))) :
    encodeWordListFixed n (xs ++ ys) = encodeWordListFixed n xs ++ encodeWordListFixed n ys := by
  induction xs with
  | nil => rfl
  | cons x xs' ih => simp [encodeWordListFixed, ih, List.append_assoc]

private def collectDecodedStep (D : ClockedBoundedIndexDecoder) (acc nWord : BinaryMachine.Word) :
    BinaryMachine.Word :=
  let remBud := fstWord acc
  let cntBits := fstWord (sndWord acc)
  let outAcc := sndWord (sndWord acc)
  if remBud.isEmpty then acc
  else
    let kWord := WindowCollapseAndMetaComplexity.natToBits (D.bound nWord.length)
    let idxWord := (cntBits ++ List.replicate kWord.length false).take kWord.length
    let arg := pairWord nWord idxWord
    let dOut := evalBMCodeBounded (2 * D.timeC) D.timeK (encBMProg D.prog) arg
    let tk := takeNCheck nWord dOut.tail
    let nextOut :=
      if dOut.head? == some true then
        if (sndWord (sndWord tk)).isEmpty then outAcc
        else outAcc ++ (true :: (fstWord (sndWord tk)).reverse)
      else outAcc
    pairWord remBud.tail (pairWord (incBits cntBits) nextOut)

private theorem collectDecodedStep_eq (D : ClockedBoundedIndexDecoder)
    (hcPos : 1 ≤ D.polyC) (n : ℕ) (r₀ : Bool) (rs : BinaryMachine.Word)
    (i : ℕ) (hi : i < D.bound n) (outAcc : BinaryMachine.Word) :
    collectDecodedStep D
      (pairWord (r₀ :: rs) (pairWord (WindowCollapseAndMetaComplexity.natToBits i) outAcc))
      (List.replicate n true) =
      pairWord rs (pairWord (WindowCollapseAndMetaComplexity.natToBits (i + 1))
        (outAcc ++ encodeWordListFixed n ((D.decode n ⟨i, hi⟩).toList))) := by
  have hbnd_pos : 1 ≤ D.bound n := by
    unfold ClockedBoundedIndexDecoder.bound
    have := Nat.one_le_pow D.polyK (n + 1) (Nat.succ_pos _)
    omega
  have hk_eq : (WindowCollapseAndMetaComplexity.natToBits (D.bound n)).length =
      Nat.log 2 (D.bound n) + 1 := natToBits_length_eq_log_succ (D.bound n) hbnd_pos
  have hlt_pow : i < 2 ^ (Nat.log 2 (D.bound n) + 1) :=
    lt_trans hi (Nat.lt_pow_succ_log_self (by omega) (D.bound n))
  have hidx : ((WindowCollapseAndMetaComplexity.natToBits i ++
      List.replicate (WindowCollapseAndMetaComplexity.natToBits (D.bound n)).length false).take
        (WindowCollapseAndMetaComplexity.natToBits (D.bound n)).length) =
      bitsOfFin (Nat.log 2 (D.bound n) + 1) ⟨i, hlt_pow⟩ := by
    rw [hk_eq]
    exact (bitsOfFin_eq_natToBits_pad (Nat.log 2 (D.bound n) + 1) i hlt_pow).symm
  let inp := indexInputWord (D.bound n) n ⟨i, hi⟩
  have harg : pairWord (List.replicate n true) (bitsOfFin (Nat.log 2 (D.bound n) + 1)
      ⟨i, hlt_pow⟩) = inp := rfl
  have harg_len : n ≤ inp.length := by
    simp only [inp, indexInputWord, pairWord_length, List.length_replicate]
    omega
  have htime_le : D.time n ≤ (2 * D.timeC + 1) * (inp.length + 1) ^ D.timeK := by
    unfold ClockedBoundedIndexDecoder.time
    have hpow : (n + 1) ^ D.timeK ≤ (inp.length + 1) ^ D.timeK :=
      Nat.pow_le_pow_left (Nat.succ_le_succ harg_len) D.timeK
    have h1p : 1 ≤ (inp.length + 1) ^ D.timeK := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hm1 : D.timeC * (n + 1) ^ D.timeK ≤ D.timeC * (inp.length + 1) ^ D.timeK :=
      Nat.mul_le_mul_left _ hpow
    have hm2 : D.timeC ≤ D.timeC * (inp.length + 1) ^ D.timeK :=
      Nat.le_mul_of_pos_right _ h1p
    rw [Nat.add_mul (2 * D.timeC) 1, Nat.two_mul, Nat.add_mul D.timeC D.timeC, Nat.one_mul]
    omega
  obtain ⟨wOut, hwOut⟩ := D.halts n ⟨i, hi⟩
  change evalTransducer D.prog inp (D.time n) = some wOut at hwOut
  have hwOut2 : evalTransducer D.prog inp ((2 * D.timeC + 1) * (inp.length + 1) ^ D.timeK) =
      some wOut := evalTransducer_mono hwOut htime_le
  have hev : evalBMCodeBounded (2 * D.timeC) D.timeK (encBMProg D.prog) inp = wOut := by
    rw [evalBMCodeBounded_eq, hwOut2, Option.getD_some]
  have hdec : D.decode n ⟨i, hi⟩ = decodeOptFin n wOut := by
    unfold ClockedBoundedIndexDecoder.decode
    change decodeOptFin n ((evalTransducer D.prog inp (D.time n)).getD []) = decodeOptFin n wOut
    rw [hwOut, Option.getD_some]
  unfold collectDecodedStep
  simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
    ↓reduceIte, List.tail_cons, List.length_replicate, hidx, harg, hev,
    incBits_natToBits_aux, hdec]
  congr 2
  cases wOut with
  | nil => simp [decodeOptFin, encodeWordListFixed]
  | cons b rest =>
      cases b with
      | false => simp [decodeOptFin, encodeWordListFixed]
      | true =>
          simp only [List.head?_cons, beq_self_eq_true, ↓reduceIte, List.tail_cons,
            takeNCheck, takeNStep_foldl, List.length_replicate]
          by_cases hlen : n ≤ rest.length
          · simp only [hlen, ↓reduceIte, sndWord_pairWord, fstWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, List.append_nil, List.reverse_reverse, decodeOptFin, ↓reduceDIte,
              Option.toList_some, encodeWordListFixed, bitsOfFin_finOfBits]
          · simp only [hlen, ↓reduceIte, sndWord_pairWord, List.isEmpty_nil, decodeOptFin,
              ↓reduceDIte, Option.toList_none, encodeWordListFixed, List.append_nil]

private theorem collectDecodedStep_foldl (D : ClockedBoundedIndexDecoder)
    (hcPos : 1 ≤ D.polyC) (n : ℕ) :
    ∀ (m k : ℕ) (_hm : m + k ≤ D.bound n) (remBud outAcc : BinaryMachine.Word),
      remBud.length = m →
      sndWord (sndWord ((List.replicate m true).foldl
        (fun acc _ => collectDecodedStep D acc (List.replicate n true))
        (pairWord remBud (pairWord (WindowCollapseAndMetaComplexity.natToBits k) outAcc)))) =
        outAcc ++ encodeWordListFixed n
          (((List.finRange (D.bound n)).drop k |>.take m).filterMap (D.decode n))
  | 0, k, _, _, outAcc, _ => by simp [encodeWordListFixed]
  | m + 1, k, hm, [], outAcc, hlen => by simp at hlen
  | m + 1, k, hm, r₀ :: rs, outAcc, hlen => by
      have hk_lt : k < D.bound n := by omega
      rw [List.replicate_succ, List.foldl_cons,
        collectDecodedStep_eq D hcPos n r₀ rs k hk_lt outAcc,
        collectDecodedStep_foldl D hcPos n m (k + 1) (by omega) rs _ (Nat.succ.inj hlen)]
      have hdrop : (List.finRange (D.bound n)).drop k =
          ⟨k, hk_lt⟩ :: (List.finRange (D.bound n)).drop (k + 1) := by
        refine List.ext_getElem ?_ fun j hj1 hj2 => ?_
        · simp only [List.length_drop, List.length_finRange, List.length_cons]
          omega
        · cases j with
          | zero => simp [List.getElem_drop]
          | succ j' => simp [List.getElem_drop]; omega
      rw [hdrop, List.take_succ_cons, List.filterMap_cons]
      cases hdec : D.decode n ⟨k, hk_lt⟩ with
      | none => simp [encodeWordListFixed]
      | some x => simp [encodeWordListFixed, List.append_assoc]

private theorem core_collectDecoded (D : ClockedBoundedIndexDecoder) (_hcPos : 1 ≤ D.polyC) :
    CorePolyTimeFn (fun x =>
      let bud := List.replicate (D.bound x.length) true
      sndWord (sndWord (bud.foldl (fun acc _ => collectDecodedStep D acc x)
        (pairWord bud (pairWord [] []))))) := by
  let step : Bool → BinaryMachine.Word → BinaryMachine.Word → BinaryMachine.Word := fun _ acc u =>
    collectDecodedStep D acc u
  have hbud : CorePolyTimeFn (fun x : BinaryMachine.Word => List.replicate (D.bound x.length) true) :=
    (core_append (core_polyBudget D.polyC D.polyK)
      (core_const (List.replicate D.polyC true))).of_eq fun x => by
      rw [← List.replicate_add]
      rfl
  have hkWord : CorePolyTimeFn (fun x : BinaryMachine.Word =>
      WindowCollapseAndMetaComplexity.natToBits (D.bound x.length)) :=
    (core_binLen hbud).of_eq fun x => by simp only [List.length_replicate]
  have hk_fst : CorePolyTimeFn (fun p : BinaryMachine.Word =>
      WindowCollapseAndMetaComplexity.natToBits (D.bound (sndWord (sndWord p)).length)) :=
    core_comp hkWord (core_snd_of core_snd)
  have hacc := core_fst_of core_snd
  have hu := core_snd_of core_snd
  have hrem := core_fst_of hacc
  have hcnt := core_fst_of (core_snd_of hacc)
  have hout := core_snd_of (core_snd_of hacc)
  have hidx := core_padBits hcnt hk_fst
  have harg := core_pair hu hidx
  have hdOut : CorePolyTimeFn (fun p =>
      evalBMCodeBounded (2 * D.timeC) D.timeK (encBMProg D.prog)
        (pairWord (sndWord (sndWord p))
          ((fstWord (sndWord (fstWord (sndWord p))) ++
            List.replicate (WindowCollapseAndMetaComplexity.natToBits
              (D.bound (sndWord (sndWord p)).length)).length false).take
            (WindowCollapseAndMetaComplexity.natToBits
              (D.bound (sndWord (sndWord p)).length)).length))) :=
    (core_evalBMCodeBounded (core_const (encBMProg D.prog)) harg
      (core_const (List.replicate (2 * D.timeC) true)) D.timeK).of_eq fun p => by
      simp only [List.length_replicate]
  have htk := core_takeNCheck hu (core_tailW_of hdOut)
  have hchunk := core_consBit_of (core_revW (core_fst_of (core_snd_of htk))) true
  have hnext := core_ite (core_comp core_headBit hdOut)
    (core_ite (core_isNil_of (core_snd_of (core_snd_of htk))) hout (core_append hout hchunk)) hout
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem) (core_pair (core_incBits hcnt) hnext))).of_eq fun p => by
      dsimp only [step, collectDecodedStep]
      cases fstWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons _ _ =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
          cases evalBMCodeBounded (2 * D.timeC) D.timeK (encBMProg D.prog)
              (pairWord (sndWord (sndWord p))
                ((fstWord (sndWord (fstWord (sndWord p))) ++
                  List.replicate (WindowCollapseAndMetaComplexity.natToBits
                    (D.bound (sndWord (sndWord p)).length)).length false).take
                  (WindowCollapseAndMetaComplexity.natToBits
                    (D.bound (sndWord (sndWord p)).length)).length)) with
          | nil => rfl
          | cons b _ =>
              cases b with
              | false => rfl
              | true =>
                  simp only [List.head?_cons, beq_self_eq_true,
                    show (some false == some true) = false from rfl, Bool.false_eq_true]
                  simp only [↓reduceIte]
                  have hcond : ∀ (c : Bool) {α : Type} (t f : α),
                      (if ([c].head? == some true) = true then t else f) =
                        (if c = true then t else f) := by
                    intro c _ t f; cases c <;> rfl
                  apply congrArg
                  apply congrArg
                  exact hcond _ _ _
  have hloop := core_loopBits_bounded hbud
    (core_pair hbud (core_pair (core_const []) (core_const []))) hstep
    (fun u acc => ∃ remBud cnt outAcc, acc = pairWord remBud (pairWord cnt outAcc) ∧
      remBud.length + cnt.length ≤ D.bound u.length ∧
      remBud.length * (u.length + 1) + outAcc.length ≤ D.bound u.length * (u.length + 1))
    (6 * D.polyC + 10) (D.polyK + 2)
    (fun u => ⟨List.replicate (D.bound u.length) true, [], [], rfl,
      by simp only [List.length_replicate, List.length_nil, Nat.add_zero, le_rfl],
      by simp only [List.length_replicate, List.length_nil, Nat.add_zero, le_rfl]⟩)
    (fun u _ acc ⟨remBud, cnt, outAcc, hacc_eq, hrc, hro⟩ => by
      subst hacc_eq
      have h1 : 1 ≤ (u.length + 1) ^ (D.polyK + 2) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hk1 : (u.length + 1) ^ D.polyK ≤ (u.length + 1) ^ (D.polyK + 2) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      have hk2 : (u.length + 1) ^ (D.polyK + 1) ≤ (u.length + 1) ^ (D.polyK + 2) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      have h1u : (u.length + 1) ^ 1 ≤ (u.length + 1) ^ (D.polyK + 2) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      rw [Nat.pow_one] at h1u
      have hb_le : D.bound u.length ≤ 2 * D.polyC * (u.length + 1) ^ (D.polyK + 2) := by
        unfold ClockedBoundedIndexDecoder.bound
        rw [Nat.two_mul, Nat.add_mul]
        have := Nat.mul_le_mul_left D.polyC hk1
        have := Nat.mul_le_mul_left D.polyC h1
        omega
      have hbn_le : D.bound u.length * (u.length + 1) ≤
          2 * D.polyC * (u.length + 1) ^ (D.polyK + 2) := by
        unfold ClockedBoundedIndexDecoder.bound
        rw [Nat.add_mul, Nat.mul_assoc D.polyC, ← Nat.pow_succ, Nat.succ_eq_add_one,
          Nat.two_mul, Nat.add_mul]
        have := Nat.mul_le_mul_left D.polyC hk2
        have := Nat.mul_le_mul_left D.polyC h1u
        omega
      have hrem_le : remBud.length ≤ D.bound u.length := by omega
      have hcnt_le : cnt.length ≤ D.bound u.length := by omega
      have hout_le : outAcc.length ≤ D.bound u.length * (u.length + 1) :=
        le_trans (Nat.le_add_left _ _) hro
      refine ⟨by
        simp only [pairWord_length]
        rw [Nat.add_mul (6 * D.polyC) 10,
          show 6 * D.polyC * (u.length + 1) ^ (D.polyK + 2) =
            2 * (2 * D.polyC * (u.length + 1) ^ (D.polyK + 2)) +
              2 * D.polyC * (u.length + 1) ^ (D.polyK + 2) from by
            rw [← Nat.mul_assoc, ← Nat.add_mul]
            exact congrArg (· * (u.length + 1) ^ (D.polyK + 2)) (by omega)]
        omega, ?_⟩
      dsimp only [step, collectDecodedStep]
      simp only [fstWord_pairWord, sndWord_pairWord]
      cases remBud with
      | nil => exact ⟨[], cnt, outAcc, rfl, hrc, hro⟩
      | cons _ rs =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
          refine ⟨rs, incBits cnt, _, rfl, ?_, ?_⟩
          · have hinc := incBits_len_le_aux cnt
            simp only [List.length_cons] at hrc
            omega
          · let dOut := evalBMCodeBounded (2 * D.timeC) D.timeK (encBMProg D.prog)
              (pairWord u ((cnt ++ List.replicate (WindowCollapseAndMetaComplexity.natToBits
                (D.bound u.length)).length false).take
                (WindowCollapseAndMetaComplexity.natToBits (D.bound u.length)).length))
            let tk := takeNCheck u dOut.tail
            have htk_len : (fstWord (sndWord tk)).length ≤ u.length := by
              change (fstWord (sndWord (u.foldl (fun a _ => takeNStep a)
                (pairWord dOut.tail (pairWord [] [true]))))).length ≤ u.length
              rw [takeNStep_foldl]
              split_ifs
              · simp only [fstWord_pairWord, sndWord_pairWord, List.append_nil,
                  List.length_reverse, List.length_take]
                exact Nat.min_le_left _ _
              · exact Nat.zero_le _
            have hstep_grow : (if dOut.head? == some true then
                  if (sndWord (sndWord tk)).isEmpty then outAcc
                  else outAcc ++ (true :: (fstWord (sndWord tk)).reverse)
                else outAcc).length ≤ outAcc.length + (u.length + 1) := by
              split_ifs
              · exact Nat.le_add_right _ _
              · simp only [List.length_append, List.length_cons, List.length_reverse]
                omega
              · exact Nat.le_add_right _ _
            have hconsv : rs.length * (u.length + 1) + (outAcc.length + (u.length + 1)) =
                (rs.length + 1) * (u.length + 1) + outAcc.length := by
              rw [Nat.add_mul, Nat.one_mul]
              omega
            simp only [List.length_cons] at hro
            exact le_trans (Nat.add_le_add_left hstep_grow _) (hconsv ▸ hro))
  exact (core_snd_of (core_snd_of hloop)).of_eq fun _ => rfl

private def emptyTapePrinterProg : BinaryMachine.Program :=
  [ [(1, 3), (1, 3), (1, 3)],
    [(1, 0), (1, 0), (1, 0)] ]

private theorem emptyTapePrinterProg_spec (n : ℕ) :
    evalTransducer emptyTapePrinterProg (List.replicate n true) 2 = some [] := by
  cases n with
  | zero =>
      have hs : BinaryMachine.step emptyTapePrinterProg (BinaryMachine.initial []) =
          some (1, ([], none, [])) := rfl
      have hex : Executes (BinaryMachine.step emptyTapePrinterProg) (BinaryMachine.initial []) 1
          (1, ([], none, [])) := Executes.next hs (Executes.refl _)
      have hhalt : haltWordOutput emptyTapePrinterProg (1, ([], none, [])) = some [] := rfl
      exact (evalTransducer_spec _ _ _ _).mpr ⟨1, by omega, _, hex, hhalt⟩
  | succ k =>
      have hinit : BinaryMachine.initial (List.replicate (k + 1) true) =
          (0, ([], some true, List.replicate k (some true))) := by
        simp only [BinaryMachine.initial, List.replicate_succ, List.map_cons,
          List.map_replicate, List.head?_cons, Option.getD_some, List.tail_cons]
      have hs : BinaryMachine.step emptyTapePrinterProg
          (0, ([], some true, List.replicate k (some true))) =
          some (1, ([], none, List.replicate k (some true))) := rfl
      have hex : Executes (BinaryMachine.step emptyTapePrinterProg)
          (BinaryMachine.initial (List.replicate (k + 1) true)) 1
          (1, ([], none, List.replicate k (some true))) := by
        rw [hinit]
        exact Executes.next hs (Executes.refl _)
      have hhalt : haltWordOutput emptyTapePrinterProg
          (1, ([], none, List.replicate k (some true))) = some [] := rfl
      exact (evalTransducer_spec _ _ _ _).mpr ⟨1, by omega, _, hex, hhalt⟩

/-- Physical `ClockedPPrinter` compiled constructively from a `ClockedBoundedIndexDecoder`. -/
noncomputable def ClockedBoundedIndexDecoder.toClockedPPrinter
    (D : ClockedBoundedIndexDecoder) : ClockedPPrinter :=
  if hc : 1 ≤ D.polyC then
    let w := Classical.choice ((corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_collectDecoded D hc))
    { prog := w.prog
      polyC := w.coeff
      polyK := w.deg
      halts := fun n => ⟨_, evalTransducer_mono (w.spec (List.replicate n true))
        (by rw [List.length_replicate]; exact Nat.le_add_right _ _)⟩ }
  else
    { prog := emptyTapePrinterProg
      polyC := 1
      polyK := 0
      halts := fun n => ⟨[], by simpa only [Nat.pow_zero, Nat.mul_one] using emptyTapePrinterProg_spec n⟩ }

/-- Exact enumeration identity for `D.toClockedPPrinter`: `x ∈ D.toClockedPPrinter.enum n`
if and only if `∃ i, D.decode n i = some x`. -/
theorem ClockedBoundedIndexDecoder.toClockedPPrinter_spec
    (D : ClockedBoundedIndexDecoder) (n : ℕ) (x : Fin (2 ^ n)) :
    x ∈ D.toClockedPPrinter.enum n ↔ ∃ i : Fin (D.bound n), D.decode n i = some x := by
  by_cases hc : 1 ≤ D.polyC
  · have henum : D.toClockedPPrinter.enum n =
        (List.finRange (D.bound n)).filterMap (D.decode n) := by
      let w := Classical.choice ((corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_collectDecoded D hc))
      have hev : evalTransducer w.prog (List.replicate n true)
          (w.coeff * (n + 1) ^ w.deg + w.coeff) =
          some (sndWord (sndWord ((List.replicate (D.bound n) true).foldl
            (fun acc _ => collectDecodedStep D acc (List.replicate n true))
            (pairWord (List.replicate (D.bound n) true) (pairWord [] []))))) := by
        simpa only [List.length_replicate] using
          evalTransducer_mono (w.spec (List.replicate n true)) (Nat.le_add_right _ _)
      have hfold := collectDecodedStep_foldl D hc n (D.bound n) 0 (by omega)
        (List.replicate (D.bound n) true) [] (List.length_replicate)
      simp only [List.drop_zero,
        List.take_of_length_le (by simp : (List.finRange (D.bound n)).length ≤ D.bound n),
        WindowCollapseAndMetaComplexity.natToBits, List.nil_append] at hfold
      have hout : D.toClockedPPrinter.outputWord n =
          encodeWordListFixed n ((List.finRange (D.bound n)).filterMap (D.decode n)) := by
        unfold ClockedPPrinter.outputWord ClockedBoundedIndexDecoder.toClockedPPrinter ClockedPPrinter.steps
        simp only [hc, ↓reduceDIte]
        rw [hev, Option.getD_some, hfold]
      unfold ClockedPPrinter.enum
      rw [hout, decodeWordListFixed_encodeWordListFixed]
    rw [henum, List.mem_filterMap]
    constructor
    · rintro ⟨i, _, hi⟩; exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩; exact ⟨i, List.mem_finRange i, hi⟩
  · have hzero : D.polyC = 0 := by omega
    have hb0 : D.bound n = 0 := by
      unfold ClockedBoundedIndexDecoder.bound
      rw [hzero, Nat.zero_mul, Nat.zero_add]
    have hout : D.toClockedPPrinter.outputWord n = [] := by
      unfold ClockedPPrinter.outputWord ClockedBoundedIndexDecoder.toClockedPPrinter ClockedPPrinter.steps
      simp only [hc, ↓reduceDIte, Nat.pow_zero, Nat.mul_one]
      have h2 : (1 + 1 : ℕ) = 2 := rfl
      rw [h2, emptyTapePrinterProg_spec n, Option.getD_some]
    have henum : D.toClockedPPrinter.enum n = [] := by
      unfold ClockedPPrinter.enum
      rw [hout]
      simp [decodeWordListFixed]
    rw [henum]
    constructor
    · intro hx; cases hx
    · rintro ⟨i, _⟩
      have := i.isLt
      omega

/-- **Repaired Allender (`1987`) Flagship Theorem 2A (`clocked_pPrintable_iff_sparse_and_compressible`):**
With both `P`-printers and bounded index decoders backed by clocked `BinaryMachine.Program`s and
explicit polynomial clocks, a language `L : BitLang` is clocked `P`-printable if and only if it is
clocked sparse and index-compressible. -/
theorem clocked_pPrintable_iff_sparse_and_compressible (L : BitLang) :
    IsClockedPPrintable L ↔ IsSparseAndClockedIndexCompressible L := by
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨P.toBoundedIndexDecoder, fun n x => ?_⟩
    rw [hP n x]
    constructor
    · intro hmem
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
      have hi_b : i < P.toBoundedIndexDecoder.bound n := lt_of_lt_of_le hi (P.enum_length_le_steps n)
      refine ⟨⟨i, hi_b⟩, ?_⟩
      rw [P.toBoundedIndexDecoder_decode n ⟨i, hi_b⟩, List.getElem?_eq_getElem hi, hget]
    · rintro ⟨i, hi⟩
      rw [P.toBoundedIndexDecoder_decode n i] at hi
      exact List.mem_of_getElem? hi
  · rintro ⟨D, hD⟩
    refine ⟨D.toClockedPPrinter, fun n x => ?_⟩
    rw [hD n x, D.toClockedPPrinter_spec n x]

/-- Concrete witness corollary: `evenLengthOnesTally` is genuinely clocked sparse and
index-compressible. -/
theorem evenLengthOnesTally_isSparseAndClockedCompressible :
    IsSparseAndClockedIndexCompressible evenLengthOnesTally :=
  (clocked_pPrintable_iff_sparse_and_compressible evenLengthOnesTally).mp
    evenLengthOnesTally_isClockedPPrintable

/-- **Re-Anchored Allender (`1987`) Sparse-PRG Dichotomy (`clocked_allender87_prg_misses_easy_sparse`):**
Every clocked `PRGFamily` fooling distinguisher class `𝒞` below the sparsity threshold is disjoint
from `slice L n` and evaluates to `false` on every seed. -/
theorem clocked_allender87_prg_misses_easy_sparse
    (G : ClockedPRGFamily) (𝒞 : DistClass) (ε : ℕ → ℚ) (p : ℕ → ℕ) (n : ℕ)
    (hFoolsClass : ∀ D : Fin (2 ^ n) → Bool, 𝒞 n D → Fools (G.gen n) D (ε n))
    (hGap : ε n + (p n : ℚ) / (2 ^ n : ℚ) < (1 : ℚ) / (2 ^ G.seedLen n : ℚ)) :
    ∀ L : BitLang,
      𝒞 n (L n) →
      (slice L n).card ≤ p n →
      Disjoint (ClockedPRGImageSet G n) (slice L n) ∧
      ∀ z : Fin (2 ^ G.seedLen n), L n ((G.gen n).eval z) = false :=
  allender87_prg_misses_every_easy_sparse_set G.toLegacy 𝒞 ε p n hFoolsClass hGap

/-- **Re-Anchored Allender (`1987`) High-`K^t` Incompressibility
(`clocked_allender87_prg_incompressible_complement`):**
Any clocked `PRGFamily` fooling `K^t`-compressibility under a `ClockedDecompressor U` outputs
strictly `(U, k n, t n)`-incompressible strings while simultaneously avoiding every easy sparse set. -/
theorem clocked_allender87_prg_incompressible_complement
    (G : ClockedPRGFamily) (U : ClockedDecompressor) (𝒞 : DistClass)
    (k t : ℕ → ℕ) (ε : ℕ → ℚ) (n : ℕ)
    (hFoolsClass : ∀ D : Fin (2 ^ n) → Bool, 𝒞 n D → Fools (G.gen n) D (ε n))
    (hCompInClass : 𝒞 n (setTest (ktCompressibleSet U.toLegacy n (k n) (t n))))
    (hKtGap : ε n + ((2 ^ (k n + 1) : ℕ) : ℚ) / (2 ^ n : ℚ) < (1 : ℚ) / (2 ^ G.seedLen n : ℚ)) :
    (∀ z : Fin (2 ^ G.seedLen n), ¬ IsClockedKtCompressible U (k n) (t n) ((G.gen n).eval z)) ∧
    (∀ (p : ℕ) (L : BitLang),
      𝒞 n (L n) →
      (slice L n).card ≤ p →
      ε n + (p : ℚ) / (2 ^ n : ℚ) < (1 : ℚ) / (2 ^ G.seedLen n : ℚ) →
      Disjoint (ClockedPRGImageSet G n) (slice L n)) :=
  allender87_prg_implies_incompressible_complement G.toLegacy U.toLegacy 𝒞 k t ε n
    hFoolsClass hCompInClass hKtGap

/-- **Re-Anchored Allender (`1987`) Circuit Separation (`clocked_allender87_prg_implies_not_in_ppoly`):**
A stretching clocked `PRGFamily` fooling all polynomial-size circuits separates its range language
from `HasPolyCircuits`. -/
theorem clocked_allender87_prg_implies_not_in_ppoly
    (G : ClockedPRGFamily)
    (hFoolsPoly : ∀ c k : ℕ, ∃ (n : ℕ) (ε : ℚ),
      G.seedLen n < n ∧ ε < (1 : ℚ) / 2 ∧
      ∀ C : BoolCircuit n, C.size ≤ c * (n + 1) ^ k + c → Fools (G.gen n) C.eval ε) :
    ¬ HasPolyCircuits (prgRangeLang G.toLegacy) :=
  allender87_prg_implies_not_in_ppoly G.toLegacy hFoolsPoly

/-- **Re-Anchored `O(log n)`-Seed `BPP = P` Derandomization (`clocked_allender87_log_seed_bpp_in_p`):**
When a clocked `PRGFamily` has logarithmic seed length `s(n) ≤ c * Nat.log 2 n + c` and fools `V n`
to error `< 1 / 6`, `prgMajority` decides `P n` deterministically in polynomial overhead. -/
theorem clocked_allender87_log_seed_bpp_in_p
    (G : ClockedPRGFamily) (c : ℕ) (hLog : G.toLegacy.HasLogSeed c)
    (P : ℕ → Bool) (V : ∀ n, Fin (2 ^ n) → Bool) (timeV : ℕ → ℕ) (ε : ℕ → ℚ)
    (hBPP : ∀ n ≥ 2,
      (P n = true → (2 : ℚ) / 3 ≤ probAccept (V n)) ∧
      (P n = false → probAccept (V n) ≤ (1 : ℚ) / 3))
    (hFool : ∀ n ≥ 2, Fools (G.gen n) (V n) (ε n))
    (hEps : ∀ n ≥ 2, ε n < (1 : ℚ) / 6) :
    ∀ n ≥ 2,
      prgMajority (G.gen n) (V n) = P n ∧
      2 ^ G.seedLen n * (G.timeBound n + timeV n) ≤
        2 ^ c * n ^ c * (G.timeBound n + timeV n) :=
  allender87_log_seed_bpp_in_p G.toLegacy c hLog P V timeV ε hBPP hFool hEps

/-- **Re-Anchored Sub-Polynomial Seed `BPP ⊆ SUBEXP` Derandomization
(`clocked_allender87_subpoly_seed_bpp_in_subexp`):**
When `(G.seedLen n)^d ≤ n` eventually and `G.gen n` fools `V n` to error `< 1 / 6`, `prgMajority`
decides `P n` with sub-polynomial seed exponent. -/
theorem clocked_allender87_subpoly_seed_bpp_in_subexp
    (G : ClockedPRGFamily) (d n₀ : ℕ) (hSub : G.toLegacy.HasSubpolySeed d n₀)
    (P : ℕ → Bool) (V : ∀ n, Fin (2 ^ n) → Bool) (ε : ℕ → ℚ)
    (hBPP : ∀ n ≥ n₀,
      (P n = true → (2 : ℚ) / 3 ≤ probAccept (V n)) ∧
      (P n = false → probAccept (V n) ≤ (1 : ℚ) / 3))
    (hFool : ∀ n ≥ n₀, Fools (G.gen n) (V n) (ε n))
    (hEps : ∀ n ≥ n₀, ε n < (1 : ℚ) / 6) :
    ∀ n ≥ n₀,
      prgMajority (G.gen n) (V n) = P n ∧ (G.seedLen n) ^ d ≤ n :=
  allender87_subpoly_seed_bpp_in_subexp G.toLegacy d n₀ hSub P V ε hBPP hFool hEps

/-- **Caller Bridge (`clocked_allender87_prg_avoids_compiled_dfa_sparse_set`):**
Re-anchors `PRGConsequencesAllender87Atlas.allender87_prg_avoids_compiled_dfa_sparse_set` on
physical clocked generators `G : ClockedPRGFamily`. -/
theorem clocked_allender87_prg_avoids_compiled_dfa_sparse_set
    (G : ClockedPRGFamily) (n : ℕ) (S : Finset (Fin (2 ^ n))) (ε : ℚ)
    (hFool : Fools (G.gen n) (dfaDistinguisher (setWords S) n) ε)
    (hGap : ε + (S.card : ℚ) / (2 ^ n : ℚ) < (1 : ℚ) / (2 ^ G.seedLen n : ℚ)) :
    ∀ z : Fin (2 ^ G.seedLen n),
      bitsOfFin n ((G.gen n).eval z) ∉ (PNP.FiniteAutomata.compile (setWords S)).accepts :=
  allender87_prg_avoids_compiled_dfa_sparse_set (G.gen n) S ε hFool hGap

/-- **Caller Bridge (`clocked_allender87_compiled_dfa_distinguishes_prg_range`):**
Re-anchors `PRGConsequencesAllender87Atlas.allender87_compiled_dfa_distinguishes_prg_range` on
stretching physical clocked generators `G : ClockedPRGFamily`. -/
theorem clocked_allender87_compiled_dfa_distinguishes_prg_range
    (G : ClockedPRGFamily) (n : ℕ) (hStretch : G.seedLen n < n) :
    Language.IsRegular ({w : List Bool | w ∈ setWords (G.gen n).image} : Language Bool) ∧
    distAdv (G.gen n) (dfaDistinguisher (setWords (G.gen n).image) n) =
      1 - ((G.gen n).image.card : ℚ) / (2 ^ n : ℚ) ∧
    (1 : ℚ) / 2 ≤ distAdv (G.gen n) (dfaDistinguisher (setWords (G.gen n).image) n) :=
  allender87_compiled_dfa_distinguishes_prg_range (G.gen n) hStretch

/-- **Caller Bridge (`clocked_allender87_prg_peano_proof_hitting_and_sparse_avoidance`):**
Re-anchors `PRGConsequencesAllender87Atlas.allender87_prg_peano_proof_hitting_and_sparse_avoidance`
on physical clocked generators `G : ClockedPRGFamily`. -/
theorem clocked_allender87_prg_peano_proof_hitting_and_sparse_avoidance
    (G : ClockedPRGFamily) (n φ : ℕ) (ε : ℚ)
    (hFool : Fools (G.gen n) (peanoProofDist φ n) ε) :
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
    (ε < (1 : ℚ) / 2 → (1 : ℚ) / 2 ≤ probAccept (peanoProofDist φ n) →
      prgHittingTest (G.gen n) (peanoProofDist φ n) = true ∧
      ∃ z : Fin (2 ^ G.seedLen n),
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof
          FFL.FirstOrder.Arithmetic.Peano ((G.gen n).eval z).val φ) ∧
    (ε < (1 : ℚ) / 6 → (2 : ℚ) / 3 ≤ probAccept (peanoProofDist φ n) →
      prgMajority (G.gen n) (peanoProofDist φ n) = true) ∧
    (ε + ((peanoProofSlice φ n).card : ℚ) / (2 ^ n : ℚ) < (1 : ℚ) / (2 ^ G.seedLen n : ℚ) →
      ∀ z : Fin (2 ^ G.seedLen n),
        ¬ FFL.FirstOrder.Arithmetic.Bootstrapping.Proof
            FFL.FirstOrder.Arithmetic.Peano ((G.gen n).eval z).val φ) :=
  allender87_prg_peano_proof_hitting_and_sparse_avoidance (G.gen n) φ ε hFool

/-- **Caller Bridge (`clocked_allender87_prg_derand_and_cks_aptime_pspace_bridge`):**
Re-anchors `PRGConsequencesAllender87Atlas.allender87_prg_derand_and_cks_aptime_pspace_bridge`
onto physical clocked `ClockedPRGFamily` generators. -/
theorem clocked_allender87_prg_derand_and_cks_aptime_pspace_bridge
    (G : ClockedPRGFamily) (c : ℕ) (hLog : G.toLegacy.HasLogSeed c)
    (P : ℕ → Bool) (V : ∀ n, Fin (2 ^ n) → Bool) (timeV : ℕ → ℕ) (ε : ℕ → ℚ)
    (hBPP : ∀ n ≥ 2,
      (P n = true → (2 : ℚ) / 3 ≤ probAccept (V n)) ∧
      (P n = false → probAccept (V n) ≤ (1 : ℚ) / 3))
    (hFool : ∀ n ≥ 2, Fools (G.gen n) (V n) (ε n))
    (hEps : ∀ n ≥ 2, ε n < (1 : ℚ) / 6) :
    (∀ n ≥ 2,
      prgMajority (G.gen n) (V n) = P n ∧
      2 ^ G.seedLen n * (G.timeBound n + timeV n) ≤
        2 ^ c * n ^ c * (G.timeBound n + timeV n)) ∧
    (∀ (n : ℕ) (x : Fin (2 ^ n)),
      bitsOfFin n x = PNP.CKSAPTimeEqPSPACETheorem.bitsOf n x.val) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ),
          ∀ x : List Bool,
            PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] =
              L x ∧
            ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
              (M.toATM x) M.init (x.length ^ k + k) [] t' q →
              q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
              ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
                d.size ≤ x.length ^ k + k + 1) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM ⟨qs, f⟩ qs.length [] =
        PNP.SelfReduciblePSPACE.evalQBF qs f) :=
  allender87_prg_derand_and_cks_aptime_pspace_bridge G.toLegacy c hLog P V timeV ε hBPP hFool hEps

/-- **Caller Bridge (`clocked_allender87_prg_derand_qbf_passes_local_test`):**
Re-anchors `PRGConsequencesAllender87Atlas.allender87_prg_derand_qbf_passes_local_test` onto
physical clocked generators `G : ClockedPRGFamily`. -/
theorem clocked_allender87_prg_derand_qbf_passes_local_test
    (G : ClockedPRGFamily) (n : ℕ) (ε : ℚ)
    (V : ∀ (qs : List Bool), PNP.FiniteSearch.Formula qs.length → Fin (2 ^ n) → Bool)
    (hBPP : ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      (PNP.SelfReduciblePSPACE.evalQBF qs f = true → (2 : ℚ) / 3 ≤ probAccept (V qs f)) ∧
      (PNP.SelfReduciblePSPACE.evalQBF qs f = false → probAccept (V qs f) ≤ (1 : ℚ) / 3))
    (hFool : ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length), Fools (G.gen n) (V qs f) ε)
    (hEps : ε < (1 : ℚ) / 6) :
    ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.SelfReduciblePSPACE.qbfLocalTest
        (fun qs' f' => some (prgMajority (G.gen n) (V qs' f'))) qs f = true :=
  allender87_prg_derand_qbf_passes_local_test (G.gen n) ε V hBPP hFool hEps

/-- **Caller Bridge (`clocked_allender87_prg_avoids_sparse_qbf_slice`):**
Re-anchors `PRGConsequencesAllender87Atlas.allender87_prg_avoids_sparse_qbf_slice` onto
physical clocked generators `G : ClockedPRGFamily`. -/
theorem clocked_allender87_prg_avoids_sparse_qbf_slice
    (G : ClockedPRGFamily) (n : ℕ) (ε : ℚ)
    (hFool : Fools (G.gen n) (qbfDist n) ε)
    (hGap : ε + ((qbfSlice n).card : ℚ) / (2 ^ n : ℚ) < (1 : ℚ) / (2 ^ G.seedLen n : ℚ)) :
    (∀ z : Fin (2 ^ G.seedLen n), PNP.SelfReduciblePSPACE.qbfWord (bitsOfFin n ((G.gen n).eval z)) = false) ∧
    (∀ (q : Bool) (qs : List Bool) (f : PNP.FiniteSearch.Formula (q :: qs).length) (b : Bool),
      (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict b)).length <
        (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f).length) ∧
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  allender87_prg_avoids_sparse_qbf_slice (G.gen n) ε hFool hGap

end ReanchoredAllender87

end PNP.ClockedAllender87PPrintableAndPRGRepairCore
