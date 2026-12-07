/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ConsFreeHigherOrderMemoization

/-!
# Soundness & Completeness of Second-Order `CONS`-Free Memoization (`CF₂ ⊆ EXPTIME`)

This module completes the `CONS-Free₂ ⊆ EXPTIME` direction of Neil D. Jones
(*Journal of Functional Programming* 11(1):55–94, January 2001, `doi:10.1017/S0956796800003889`).

## Main Results

1. **Binary Closure-Tuple Enumeration & Bit Slicing (`Section 1`):**
   Implements polynomial-time fixed-width bitstring slicing (`sliceFnRep`, `sliceFnRepW`),
   bitstring counter increment (`incBitsW`), and all-ones detection (`allTrueW`) with exact
   `natToBits` bijection over `{0, …, 2^L - 1}`.
2. **Memoization Table Lookup & Order-2 Evaluator (`Section 2`):**
   Constructs `Tbl2`, `lookupTbl2`/`lookupTbl2W`, `evalCF2ExprList`/`evalCF2ExprW`, and
   verified closure tabulation (`tabulateFn1W`) in `CorePolyTimeFn`.
3. **Fixpoint Pass, Soundness, Completeness, & `CF₂ ⊆ EXPTIME` (`Section 3–4`):**
   Proves table soundness (`SoundTbl2`) via partial-function approximation (`ClosureSound`),
   pigeonhole convergence (`tblIter2_fixpoint`) within `2 ^ ((|w| + 2) ^ D)` passes, strong
   induction completeness (`tblIter2_complete`), and `consFreeSO_implies_inBM_EXPTIME`.
-/

set_option autoImplicit false

namespace PNP.ConsFreePrograms

open PNP.ClockedAlternationCore hiding Word
open PNP.ClockedSearch
open PNP.SATUniversalSearch
open PNP.OptimalProofSystems
open PNP.BinaryBlock
open PNP.BinarySubroutineComposition
open PNP.BinaryTapeCongruence
open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge
open PNP.SecondOrderBoundedArith (core_rev)
open PNP.PolyTimeTransducerBridge
open PNP.HofmannLFPLCharacterization

/-! ## Section 1: Fixed-Width Closure Tuple Slicing & Binary Counter Enumeration -/

/-- Total bit width of a flat order-1 closure tuple of type `Δ` relative to input `w`. -/
def fnEnvWidth (w : Word) : List CF1Ty → Nat
  | [] => 0
  | fty :: Δ => fnBitWidth w fty + fnEnvWidth w Δ

/-- Unary witness word of length `fnEnvWidth w Δ`. -/
def fnEnvWidthW (w : Word) : List CF1Ty → Word
  | [] => []
  | fty :: Δ => fnBitWidthW w fty ++ fnEnvWidthW w Δ

/-- `(fnEnvWidthW w Δ).length = fnEnvWidth w Δ`. -/
theorem fnEnvWidthW_length (w : Word) :
    ∀ Δ : List CF1Ty, (fnEnvWidthW w Δ).length = fnEnvWidth w Δ
  | [] => rfl
  | fty :: Δ => by
      simp [fnEnvWidthW, fnEnvWidth, fnBitWidthW_length, fnEnvWidthW_length w Δ]

/-- Closure of `CorePolyTimeFn` under `fnEnvWidthW`. -/
theorem core_fnEnvWidthW_of {fw : Word → Word} (hw : CorePolyTimeFn fw) :
    ∀ Δ : List CF1Ty, CorePolyTimeFn (fun x => fnEnvWidthW (fw x) Δ)
  | [] => core_const []
  | fty :: Δ => core_append (core_fnBitWidthW_of hw fty) (core_fnEnvWidthW_of hw Δ)

/-- Maximum argument arity across a list of order-1 types. -/
def maxFnArgLen : List CF1Ty → Nat
  | [] => 0
  | fty :: Δ => max fty.args.length (maxFnArgLen Δ)

/-- Upper bound `fnEnvWidth w Δ ≤ Δ.length * (w.length + 2) ^ (maxFnArgLen Δ + 1)`. -/
theorem fnEnvWidth_le (w : Word) :
    ∀ Δ : List CF1Ty, fnEnvWidth w Δ ≤ Δ.length * (w.length + 2) ^ (maxFnArgLen Δ + 1)
  | [] => by simp [fnEnvWidth]
  | fty :: Δ => by
      have ih := fnEnvWidth_le w Δ
      have h1 := fnBitWidth_le w fty
      have hn : 1 ≤ w.length + 2 := by omega
      have hpow1 : (w.length + 2) ^ (fty.args.length + 1) ≤
          (w.length + 2) ^ (maxFnArgLen (fty :: Δ) + 1) :=
        Nat.pow_le_pow_right hn (by dsimp only [maxFnArgLen]; omega)
      have hpow2 : (w.length + 2) ^ (maxFnArgLen Δ + 1) ≤
          (w.length + 2) ^ (maxFnArgLen (fty :: Δ) + 1) :=
        Nat.pow_le_pow_right hn (by dsimp only [maxFnArgLen]; omega)
      have hmul : Δ.length * (w.length + 2) ^ (maxFnArgLen Δ + 1) ≤
          Δ.length * (w.length + 2) ^ (maxFnArgLen (fty :: Δ) + 1) :=
        Nat.mul_le_mul_left _ hpow2
      simp only [fnEnvWidth, List.length_cons, Nat.succ_mul]
      omega

/-- Extract the `k`-th fixed-width order-1 table slice from a concatenated bitstring `bs`. -/
def sliceFnRep (w : Word) : (Δ : List CF1Ty) → Word → Fin Δ.length → Word
  | fty :: _, bs, ⟨0, _⟩ => bs.take (fnBitWidth w fty)
  | fty :: Δ, bs, ⟨k + 1, hk⟩ =>
      sliceFnRep w Δ (bs.drop (fnBitWidth w fty)) ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Word-level implementation of `sliceFnRep`. -/
def sliceFnRepW (w : Word) : (Δ : List CF1Ty) → Word → Fin Δ.length → Word
  | fty :: _, bs, ⟨0, _⟩ => takeBitsW (fnBitWidthW w fty) bs
  | fty :: Δ, bs, ⟨k + 1, hk⟩ =>
      sliceFnRepW w Δ (dropBitsW (fnBitWidthW w fty) bs) ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- `sliceFnRepW` equals `sliceFnRep`. -/
theorem sliceFnRepW_eq (w : Word) :
    ∀ (Δ : List CF1Ty) (bs : Word) (k : Fin Δ.length),
      sliceFnRepW w Δ bs k = sliceFnRep w Δ bs k
  | fty :: _, bs, ⟨0, _⟩ => by
      simp [sliceFnRepW, sliceFnRep, takeBitsW_eq, fnBitWidthW_length]
  | fty :: Δ, bs, ⟨k + 1, hk⟩ => by
      simp only [sliceFnRepW, sliceFnRep, dropBitsW_eq, fnBitWidthW_length]
      exact sliceFnRepW_eq w Δ _ _

/-- Closure of `CorePolyTimeFn` under `sliceFnRepW`. -/
theorem core_sliceFnRepW_of {fw fb : Word → Word}
    (hw : CorePolyTimeFn fw) (hb : CorePolyTimeFn fb) :
    ∀ (Δ : List CF1Ty) (k : Fin Δ.length),
      CorePolyTimeFn (fun x => sliceFnRepW (fw x) Δ (fb x) k)
  | fty :: _, ⟨0, _⟩ => core_takeBitsW_of (core_fnBitWidthW_of hw fty) hb
  | fty :: Δ, ⟨k + 1, hk⟩ =>
      core_sliceFnRepW_of hw (core_dropBitsW_of (core_fnBitWidthW_of hw fty) hb) Δ
        ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Length invariant for `sliceFnRep` whenever `bs.length = fnEnvWidth w Δ`. -/
theorem sliceFnRep_length (w : Word) :
    ∀ {Δ : List CF1Ty} {bs : Word} (k : Fin Δ.length),
      bs.length = fnEnvWidth w Δ → (sliceFnRep w Δ bs k).length = fnBitWidth w Δ[k]
  | fty :: Δ, bs, ⟨0, _⟩, hbs => by
      change (bs.take (fnBitWidth w fty)).length = fnBitWidth w fty
      rw [List.length_take]
      have : fnBitWidth w fty ≤ fnEnvWidth w (fty :: Δ) := by
        simp [fnEnvWidth]
      omega
  | fty :: Δ, bs, ⟨k + 1, hk⟩, hbs => by
      change (sliceFnRep w Δ (bs.drop (fnBitWidth w fty))
        ⟨k, Nat.lt_of_succ_lt_succ hk⟩).length =
          fnBitWidth w (Δ[k]'(Nat.lt_of_succ_lt_succ hk))
      apply sliceFnRep_length w ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      simp only [fnEnvWidth] at hbs
      rw [List.length_drop, hbs]
      omega

/-- Slicing `hd ++ tl` at index `0` recovers `hd` when `hd.length = fnBitWidth w fty`. -/
theorem sliceFnRep_append_zero {w : Word} {fty : CF1Ty} {Δ : List CF1Ty}
    {hd tl : Word} (hhd : hd.length = fnBitWidth w fty) :
    sliceFnRep w (fty :: Δ) (hd ++ tl) ⟨0, Nat.succ_pos _⟩ = hd := by
  simp only [sliceFnRep, ← hhd]
  exact List.take_left

/-- Slicing `hd ++ tl` at `k + 1` drops `hd` and slices `tl` at `k`. -/
theorem sliceFnRep_append_succ {w : Word} {fty : CF1Ty} {Δ : List CF1Ty}
    {hd tl : Word} (hhd : hd.length = fnBitWidth w fty) (k : Fin Δ.length) :
    sliceFnRep w (fty :: Δ) (hd ++ tl) ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ =
      sliceFnRep w Δ tl k := by
  simp only [sliceFnRep, ← hhd, List.drop_left]

private def allTrueStep (b : Bool) (acc _ : Word) : Word :=
  if b then acc else []

/-- Word-level all-`true` predicate: returns `[true]` iff every bit of `bs` is `true`. -/
def allTrueW (bs : Word) : Word :=
  bs.foldl (fun a b => allTrueStep b a bs) [true]

/-- Semantic specification of `allTrueW`. -/
theorem allTrueW_eq (bs : Word) : allTrueW bs = if bs.all id then [true] else [] := by
  dsimp only [allTrueW]
  suffices h : ∀ (xs acc : Word), (acc = [true] ∨ acc = []) →
      xs.foldl (fun a b => allTrueStep b a bs) acc =
        if acc = [true] ∧ xs.all id then [true] else [] by
    simpa using h bs [true] (Or.inl rfl)
  intro xs
  induction xs with
  | nil =>
      intro acc hacc
      rcases hacc with rfl | rfl <;> simp
  | cons b xs ih =>
      intro acc hacc
      have hnext : allTrueStep b acc bs = [true] ∨ allTrueStep b acc bs = [] := by
        cases b <;> rcases hacc with rfl | rfl <;> simp [allTrueStep]
      rw [List.foldl_cons, ih (allTrueStep b acc bs) hnext]
      cases b <;> rcases hacc with rfl | rfl <;> simp [allTrueStep]

/-- Closure of `CorePolyTimeFn` under `allTrueW`. -/
theorem core_allTrueW_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => allTrueW (f x)) := by
  have hbase : CorePolyTimeFn allTrueW := by
    let Inv : Word → Word → Prop := fun _ acc => acc = [true] ∨ acc = []
    let step : Bool → Word → Word → Word := fun b acc u => allTrueStep b acc u
    have hstep : CorePolyTimeFn (fun p =>
        step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
      (core_ite (core_comp core_headBit core_fst) (core_fst_of core_snd) (core_const [])).of_eq
        fun p => by
          cases h : fstWord p with
          | nil => simp [step, allTrueStep]
          | cons b _ => cases b <;> simp [step, allTrueStep]
    have hloop := core_loopBits_bounded core_id (core_const [true]) hstep Inv 1 1
      (fun _ => Or.inl rfl)
      (fun u b acc hacc => by
        refine ⟨?_, ?_⟩
        · have hpow : 1 ≤ (u.length + 1) ^ 1 := Nat.one_le_pow 1 _ (by omega)
          rcases hacc with rfl | rfl <;> simp only [List.length_cons, List.length_nil] <;> omega
        · dsimp only [Inv, step, allTrueStep]
          cases b <;> rcases hacc with rfl | rfl <;> simp)
    exact hloop.of_eq fun _ => rfl
  exact core_comp hbase hf

private def incBitsStep (b : Bool) (acc _ : Word) : Word :=
  let rem := fstWord acc
  let carry := fstWord (sndWord acc)
  let outRev := sndWord (sndWord acc)
  if rem.isEmpty then acc
  else
    let c := !carry.isEmpty
    let bit' := if c then !b else b
    let c' := b && c
    pairWord rem.tail (pairWord (if c' then [true] else []) (bit' :: outRev))

/-- Increment an LSB-first fixed-width bitstring modulo `2 ^ bs.length`. -/
def incBitsSpec : Word → Word
  | [] => []
  | false :: bs => true :: bs
  | true :: bs => false :: incBitsSpec bs

/-- Word-level polynomial-time implementation of `incBitsSpec`. -/
def incBitsW (bs : Word) : Word :=
  (sndWord (sndWord (bs.foldl (fun a b => incBitsStep b a bs)
    (pairWord bs (pairWord [true] []))))).reverse

private theorem incBitsStep_foldl (u : Word) :
    ∀ (xs rem : Word) (carry : Bool) (outRev : Word),
      xs.length ≤ rem.length →
      xs.foldl (fun a b => incBitsStep b a u)
          (pairWord rem (pairWord (if carry then [true] else []) outRev)) =
        pairWord (rem.drop xs.length)
          (pairWord (if xs.all id && carry then [true] else [])
            ((if carry then incBitsSpec xs else xs).reverse ++ outRev))
  | [], rem, carry, outRev, _ => by cases carry <;> simp [incBitsSpec]
  | b :: xs, [], _, _, hlen => by simp at hlen
  | b :: xs, r :: rs, carry, outRev, hlen => by
      cases carry with
      | false =>
          have h1 : incBitsStep b (pairWord (r :: rs) (pairWord (if false then [true] else []) outRev)) u =
              pairWord rs (pairWord (if false then [true] else []) (b :: outRev)) := by
            simp [incBitsStep, fstWord_pairWord, sndWord_pairWord]
          rw [List.foldl_cons, h1]
          simpa [List.reverse_cons, List.append_assoc] using
            incBitsStep_foldl u xs rs false (b :: outRev) (by simpa using hlen)
      | true =>
          cases b with
          | false =>
              have h1 : incBitsStep false (pairWord (r :: rs) (pairWord (if true then [true] else []) outRev)) u =
                  pairWord rs (pairWord (if false then [true] else []) (true :: outRev)) := by
                simp [incBitsStep, fstWord_pairWord, sndWord_pairWord]
              rw [List.foldl_cons, h1]
              simpa [incBitsSpec, List.reverse_cons, List.append_assoc] using
                incBitsStep_foldl u xs rs false (true :: outRev) (by simpa using hlen)
          | true =>
              have h1 : incBitsStep true (pairWord (r :: rs) (pairWord (if true then [true] else []) outRev)) u =
                  pairWord rs (pairWord (if true then [true] else []) (false :: outRev)) := by
                simp [incBitsStep, fstWord_pairWord, sndWord_pairWord]
              rw [List.foldl_cons, h1]
              simpa [incBitsSpec, List.reverse_cons, List.append_assoc] using
                incBitsStep_foldl u xs rs true (false :: outRev) (by simpa using hlen)

/-- `incBitsW bs = incBitsSpec bs` for all `bs`. -/
theorem incBitsW_eq (bs : Word) : incBitsW bs = incBitsSpec bs := by
  dsimp only [incBitsW]
  have h := incBitsStep_foldl bs bs bs true [] le_rfl
  simp only [↓reduceIte] at h
  rw [h, sndWord_pairWord, sndWord_pairWord, List.append_nil, List.reverse_reverse]

/-- Closure of `CorePolyTimeFn` under `incBitsW`. -/
theorem core_incBitsW_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => incBitsW (f x)) := by
  have hbase : CorePolyTimeFn incBitsW := by
    let Inv : Word → Word → Prop := fun bs acc =>
      ∃ rem cf outRev, acc = pairWord rem (pairWord cf outRev) ∧
        cf.length ≤ 1 ∧ rem.length + outRev.length ≤ bs.length
    let step : Bool → Word → Word → Word := fun b acc u => incBitsStep b acc u
    have hstep : CorePolyTimeFn (fun p =>
        step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
      let remF : Word → Word := fun p => fstWord (fstWord (sndWord p))
      let cfF : Word → Word := fun p => fstWord (sndWord (fstWord (sndWord p)))
      let outF : Word → Word := fun p => sndWord (sndWord (fstWord (sndWord p)))
      have hrem : CorePolyTimeFn remF := core_fst_of (core_fst_of core_snd)
      have hcf : CorePolyTimeFn cfF := core_fst_of (core_snd_of (core_fst_of core_snd))
      have hout : CorePolyTimeFn outF := core_snd_of (core_snd_of (core_fst_of core_snd))
      have hbranch := core_iteBool (core_isNil_of hcf)
        (core_pair (core_tailW_of hrem)
          (core_pair (core_const [])
            (core_ite (core_comp core_headBit core_fst)
              (core_consBit_of hout true) (core_consBit_of hout false))))
        (core_ite (core_comp core_headBit core_fst)
          (core_pair (core_tailW_of hrem) (core_pair (core_const [true]) (core_consBit_of hout false)))
          (core_pair (core_tailW_of hrem) (core_pair (core_const []) (core_consBit_of hout true))))
      exact (core_iteBool (core_isNil_of hrem) (core_fst_of core_snd) hbranch).of_eq fun p => by
        dsimp only [step, incBitsStep, remF, cfF, outF]
        cases (fstWord (fstWord (sndWord p))).isEmpty with
        | true => rfl
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hce : (fstWord (sndWord (fstWord (sndWord p)))).isEmpty <;>
              cases hfp : fstWord p with
              | nil => simp_all
              | cons b _ => cases b <;> simp_all
    have hloop := core_loopBits_bounded core_id
      (core_pair core_id (core_pair (core_const [true]) (core_const [])))
      hstep Inv 8 1
      (fun bs => ⟨bs, [true], [], rfl, le_rfl, by simp⟩)
      (fun bs b acc ⟨rem, cf, outRev, hacc, hcf, hro⟩ => by
        subst hacc
        have hbd : (pairWord rem (pairWord cf outRev)).length ≤ 8 * (bs.length + 1) ^ 1 := by
          rw [pairWord_length, pairWord_length, Nat.pow_one]; omega
        refine ⟨hbd, ?_⟩
        dsimp only [step, incBitsStep]
        rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
        cases hre : rem.isEmpty with
        | true => exact ⟨rem, cf, outRev, rfl, hcf, hro⟩
        | false =>
            have hpos : 0 < rem.length :=
              (List.length_pos_iff_ne_nil).mpr (List.isEmpty_eq_false_iff.mp hre)
            refine ⟨rem.tail, _, _, rfl, ?_, ?_⟩
            · split_ifs <;> simp
            · simp only [List.length_cons, List.length_tail]; omega)
    exact (core_comp core_rev (core_snd_of (core_snd_of hloop))).of_eq fun _ => rfl
  exact core_comp hbase hf

/-- Convert `n : Nat` into an `L`-bit LSB-first `Word`. -/
def natToBits : Nat → Nat → Word
  | 0, _ => []
  | k + 1, n => decide (n % 2 = 1) :: natToBits k (n / 2)

/-- `(natToBits k n).length = k`. -/
theorem natToBits_length (k n : Nat) : (natToBits k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [natToBits, ih]

/-- Decode an LSB-first `Word` into a natural number `< 2 ^ bs.length`. -/
def bitsToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- `bitsToNat bs < 2 ^ bs.length`. -/
theorem bitsToNat_lt (bs : Word) : bitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
      simp only [bitsToNat, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- `natToBits (bs.length) (bitsToNat bs) = bs`. -/
theorem natToBits_bitsToNat (bs : Word) : natToBits bs.length (bitsToNat bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.length_cons, natToBits, bitsToNat]
      have hdiv : ((if b then 1 else 0) + 2 * bitsToNat bs) / 2 = bitsToNat bs := by
        cases b
        · simp
        · simp; omega
      have hmod : decide (((if b then 1 else 0) + 2 * bitsToNat bs) % 2 = 1) = b := by
        cases b <;> simp
      rw [hdiv, hmod, ih]

/-- `natToBits L 0 = List.replicate L false`. -/
theorem natToBits_zero (L : Nat) : natToBits L 0 = List.replicate L false := by
  induction L with
  | zero => rfl
  | succ L ih => simp [natToBits, List.replicate_succ, ih]

/-- `incBitsSpec (natToBits L n) = natToBits L (n + 1)`. -/
theorem incBitsSpec_natToBits (L n : Nat) :
    incBitsSpec (natToBits L n) = natToBits L (n + 1) := by
  induction L generalizing n with
  | zero => rfl
  | succ L ih =>
      by_cases hodd : n % 2 = 1
      · have hmod0 : (n + 1) % 2 = 0 := by omega
        have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
        simp [natToBits, hodd, hmod0, hdiv, incBitsSpec, ih]
      · have hmod0 : n % 2 = 0 := by omega
        have hmod1 : (n + 1) % 2 = 1 := by omega
        have hdiv : (n + 1) / 2 = n / 2 := by omega
        simp [natToBits, hmod0, hmod1, hdiv, incBitsSpec]

/-- `(natToBits L n).all id = true ↔ n % 2 ^ L = 2 ^ L - 1`. -/
theorem natToBits_all_eq (L n : Nat) :
    (natToBits L n).all id = decide (n % 2 ^ L = 2 ^ L - 1) := by
  induction L generalizing n with
  | zero => simp [natToBits, Nat.mod_one]
  | succ L ih =>
      have hpow : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by omega)
      simp only [natToBits, List.all_cons, id_eq, ih (n / 2)]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      have hdiv_mod : n % (2 * 2 ^ L) = n % 2 + 2 * ((n / 2) % 2 ^ L) := by
        have h1 : n = (2 * 2 ^ L) * (n / 2 / 2 ^ L) + (n % 2 + 2 * ((n / 2) % 2 ^ L)) := by
          have h2a := Nat.div_add_mod n 2
          have h2b := Nat.div_add_mod (n / 2) (2 ^ L)
          calc n = 2 * (n / 2) + n % 2 := h2a.symm
            _ = 2 * (2 ^ L * (n / 2 / 2 ^ L) + (n / 2) % 2 ^ L) + n % 2 := by rw [h2b]
            _ = (2 * 2 ^ L) * (n / 2 / 2 ^ L) + (n % 2 + 2 * ((n / 2) % 2 ^ L)) := by ring
        have h2 : n % 2 + 2 * ((n / 2) % 2 ^ L) < 2 * 2 ^ L := by
          have := Nat.mod_lt (n / 2) (by omega : 0 < 2 ^ L)
          omega
        conv_lhs => rw [h1, Nat.mul_add_mod_self_left]
        exact Nat.mod_eq_of_lt h2
      rw [Nat.pow_succ', hdiv_mod]
      omega

/-! ## Section 2: Memoization Table Lookup & Order-2 Evaluator -/

/-- One memoized evaluation record `(fn, args, fns) ↦ val` for `sig : CF2Sig`. -/
structure TblEntry2 (sig : CF2Sig) : Type where
  -- Top-level function index.
  fn : Fin sig.length
  -- Base-type suffix environment `ρ`.
  args : CFEnv sig[fn].baseParams
  -- Fixed-width bitstring encoding of order-1 arguments `φ`.
  fns : Word
  -- Cached base return value.
  val : sig[fn].ret.denote

/-- Memoization table for a second-order `CONS`-free program (`CF2Sig`). -/
abbrev Tbl2 (sig : CF2Sig) := List (TblEntry2 sig)

/-- Lookup key extracted from a `TblEntry2`. -/
abbrev TblKey2 (sig : CF2Sig) :=
  Σ f : Fin sig.length, CFEnv sig[f].baseParams × Word

/-- Project a `TblEntry2` to its `TblKey2`. -/
def TblEntry2.toKey {sig : CF2Sig} (e : TblEntry2 sig) : TblKey2 sig :=
  ⟨e.fn, e.args, e.fns⟩

/-- Word encoding of a table key `(f, ρW, φW)`. -/
def encEntryKey2 {sig : CF2Sig} (f : Fin sig.length) (ρW φW : Word) : Word :=
  pairWord (List.replicate f.1 true) (pairWord ρW φW)

/-- Injectivity of `encEntryKey2` on decoded `(f, ρ, φW)`. -/
theorem encEntryKey2_inj {sig : CF2Sig} {f₁ f₂ : Fin sig.length}
    {ρ₁ : CFEnv sig[f₁].baseParams} {ρ₂ : CFEnv sig[f₂].baseParams} {φ₁ φ₂ : Word}
    (h : encEntryKey2 f₁ (encCFEnv2 ρ₁) φ₁ = encEntryKey2 f₂ (encCFEnv2 ρ₂) φ₂) :
    (⟨f₁, ρ₁, φ₁⟩ : TblKey2 sig) = ⟨f₂, ρ₂, φ₂⟩ := by
  dsimp only [encEntryKey2] at h
  have hp1 := pairWord_inj.mp h
  have hf_len : f₁.1 = f₂.1 := by
    simpa using congrArg List.length hp1.1
  have hf : f₁ = f₂ := Fin.ext hf_len
  subst hf
  have hp2 := pairWord_inj.mp hp1.2
  have hρ := encCFEnv2_inj hp2.1
  subst hρ
  rw [hp2.2]

/-- Word encoding of a single `TblEntry2`. -/
def encEntry2 {sig : CF2Sig} (e : TblEntry2 sig) : Word :=
  pairWord (encEntryKey2 e.fn (encCFEnv2 e.args) e.fns) (encCFVal2 sig[e.fn].ret e.val)

/-- Word encoding of a full memoization table `Tbl2 sig`. -/
def encTbl2 {sig : CF2Sig} : Tbl2 sig → Word
  | [] => []
  | e :: tl => pairWord (encEntry2 e) (encTbl2 tl)

/-- Key lookup in `Tbl2 sig`. -/
def lookupTbl2 (sig : CF2Sig) : Tbl2 sig →
    (f : Fin sig.length) → CFEnv sig[f].baseParams → Word → Option sig[f].ret.denote
  | [], _, _, _ => none
  | e :: tl, f, ρ, φW =>
      if hf : e.fn = f then
        if (hf ▸ e.args) = ρ ∧ e.fns = φW then some (hf ▸ e.val)
        else lookupTbl2 sig tl f ρ φW
      else lookupTbl2 sig tl f ρ φW

/-- Look up `(f, ρ, φW)` at the head entry `e :: tl` when `e` matches. -/
theorem lookupTbl2_cons_same {sig : CF2Sig} (e : TblEntry2 sig) (tl : Tbl2 sig) :
    lookupTbl2 sig (e :: tl) e.fn e.args e.fns = some e.val := by
  simp [lookupTbl2]

/-- Prepending `e` preserves `lookupTbl2` at all distinct keys. -/
theorem lookupTbl2_cons_ne {sig : CF2Sig} (e : TblEntry2 sig) (tl : Tbl2 sig)
    {f : Fin sig.length} {ρ : CFEnv sig[f].baseParams} {φW : Word}
    (hne : e.toKey ≠ ⟨f, ρ, φW⟩) :
    lookupTbl2 sig (e :: tl) f ρ φW = lookupTbl2 sig tl f ρ φW := by
  dsimp only [lookupTbl2]
  split_ifs with hf hargs
  · exact absurd (by subst hf; rcases hargs with ⟨rfl, rfl⟩; rfl) hne
  · rfl
  · rfl

/-- If `lookupTbl2 sig tbl f ρ φW = none`, then no entry in `tbl` has key `⟨f, ρ, φW⟩`. -/
theorem not_mem_toKey_of_lookup_none {sig : CF2Sig} :
    ∀ {tbl : Tbl2 sig} {f : Fin sig.length} {ρ : CFEnv sig[f].baseParams} {φW : Word},
      lookupTbl2 sig tbl f ρ φW = none →
      (⟨f, ρ, φW⟩ : TblKey2 sig) ∉ tbl.map TblEntry2.toKey
  | [], _, _, _, _, hmem => by simp at hmem
  | e :: tl, f, ρ, φW, hl, hmem => by
      simp only [List.map_cons, List.mem_cons] at hmem
      rcases hmem with heq | htl
      · have hfn : e.fn = f := by
          cases heq
          rfl
        have h' := hl
        dsimp only [lookupTbl2] at h'
        have hk : e.toKey = ⟨f, ρ, φW⟩ := heq.symm
        dsimp only [TblEntry2.toKey] at hk
        cases hfn
        cases hk
        simp at h'
      · by_cases hsame : e.toKey = ⟨f, ρ, φW⟩
        · dsimp only [TblEntry2.toKey] at hsame
          have hfn : e.fn = f := by
            cases hsame
            rfl
          have h' := hl
          dsimp only [lookupTbl2] at h'
          cases hfn
          cases hsame
          simp at h'
        · rw [lookupTbl2_cons_ne e tl hsame] at hl
          exact not_mem_toKey_of_lookup_none hl htl

/-- Prepending `e` when `e.toKey` was absent preserves all existing lookup results. -/
theorem lookupTbl2_cons_of_none {sig : CF2Sig} (e : TblEntry2 sig) (tl : Tbl2 sig)
    (hnone : lookupTbl2 sig tl e.fn e.args e.fns = none) :
    ∀ {f : Fin sig.length} {ρ : CFEnv sig[f].baseParams} {φW : Word} {v : sig[f].ret.denote},
      lookupTbl2 sig tl f ρ φW = some v →
      lookupTbl2 sig (e :: tl) f ρ φW = some v := by
  intro f ρ φW v hv
  by_cases hsame : e.toKey = ⟨f, ρ, φW⟩
  · have hfn : e.fn = f := by cases hsame; rfl
    have heq : (hfn ▸ e.args) = ρ ∧ e.fns = φW := by cases hfn; cases hsame; exact ⟨rfl, rfl⟩
    subst hfn
    rcases heq with ⟨rfl, rfl⟩
    rw [hnone] at hv
    cases hv
  · rw [lookupTbl2_cons_ne e tl hsame, hv]

private def lookupStep2 (_ : Bool) (acc keyW : Word) : Word :=
  let rem := fstWord acc
  let ans := sndWord acc
  if rem.isEmpty then acc
  else if !ans.isEmpty then acc
  else
    let entry := fstWord rem
    let rest := sndWord rem
    if fstWord entry == keyW then pairWord rest (pairWord [true] (sndWord entry))
    else pairWord rest []

/-- Word-level lookup matching `encCFOption2 _ (lookupTbl2 ...)`. -/
def lookupTbl2W (keyW tblW : Word) : Word :=
  sndWord (tblW.foldl (fun a b => lookupStep2 b a keyW) (pairWord tblW []))

private theorem tbl_length_le_encTbl2 {sig : CF2Sig} :
    ∀ tbl : Tbl2 sig, tbl.length ≤ (encTbl2 tbl).length
  | [] => le_rfl
  | e :: tl => by
      have ih := tbl_length_le_encTbl2 tl
      simp only [List.length_cons, encTbl2, pairWord_length]
      omega

private theorem lookupStep2_done (keyW : Word) :
    ∀ (zs rem v : Word),
      sndWord (zs.foldl (fun a b => lookupStep2 b a keyW)
        (pairWord rem (pairWord [true] v))) = pairWord [true] v
  | [], rem, v => by simp [sndWord_pairWord]
  | b :: zs, rem, v => by
      by_cases hre : rem.isEmpty
      · have h1 : lookupStep2 b (pairWord rem (pairWord [true] v)) keyW =
            pairWord rem (pairWord [true] v) := by
          simp [lookupStep2, fstWord_pairWord, hre]
        rw [List.foldl_cons, h1]
        exact lookupStep2_done keyW zs rem v
      · have h1 : lookupStep2 b (pairWord rem (pairWord [true] v)) keyW =
            pairWord rem (pairWord [true] v) := by
          simp [lookupStep2, fstWord_pairWord, sndWord_pairWord, hre, pairWord_isEmpty_false2]
        rw [List.foldl_cons, h1]
        exact lookupStep2_done keyW zs rem v

private theorem encTbl2_foldl_lookupStep2 {sig : CF2Sig} (keyW : Word) :
    ∀ (ys : Word) (tbl : Tbl2 sig),
      tbl.length ≤ ys.length →
      sndWord (ys.foldl (fun a b => lookupStep2 b a keyW)
        (pairWord (encTbl2 tbl) [])) =
        match tbl.find? (fun e => encEntryKey2 e.fn (encCFEnv2 e.args) e.fns == keyW) with
        | none => []
        | some e => pairWord [true] (encCFVal2 sig[e.fn].ret e.val)
  | [], [], _ => by simp [sndWord_pairWord]
  | [], _ :: _, hlen => by simp at hlen
  | b :: ys, [], _ => by
      have h1 : lookupStep2 b (pairWord (encTbl2 ([] : Tbl2 sig)) []) keyW =
          pairWord [] [] := by
        simp [lookupStep2, encTbl2, fstWord_pairWord]
      rw [List.foldl_cons, h1]
      have hrec := @encTbl2_foldl_lookupStep2 sig keyW ys [] (by simp)
      simpa [encTbl2] using hrec
  | b :: ys, e :: tl, hlen => by
      have hne : (encTbl2 (e :: tl)).isEmpty = false := by
        simp [encTbl2, pairWord_isEmpty_false2]
      by_cases heq : (encEntryKey2 e.fn (encCFEnv2 e.args) e.fns == keyW) = true
      · have h1 : lookupStep2 b (pairWord (encTbl2 (e :: tl)) []) keyW =
            pairWord (encTbl2 tl) (pairWord [true] (encCFVal2 sig[e.fn].ret e.val)) := by
          dsimp only [lookupStep2, encTbl2, encEntry2]
          rw [fstWord_pairWord, sndWord_pairWord, pairWord_isEmpty_false2]
          simp [fstWord_pairWord, sndWord_pairWord, heq]
        rw [List.foldl_cons, h1, lookupStep2_done]
        simp [List.find?, heq]
      · have hnef : (encEntryKey2 e.fn (encCFEnv2 e.args) e.fns == keyW) = false :=
          Bool.eq_false_iff.mpr heq
        have h1 : lookupStep2 b (pairWord (encTbl2 (e :: tl)) []) keyW =
            pairWord (encTbl2 tl) [] := by
          dsimp only [lookupStep2, encTbl2, encEntry2]
          rw [fstWord_pairWord, sndWord_pairWord, pairWord_isEmpty_false2]
          simp [fstWord_pairWord, sndWord_pairWord, hnef]
        rw [List.foldl_cons, h1, encTbl2_foldl_lookupStep2 keyW ys tl (by simpa using hlen)]
        simp [List.find?, hnef]

private theorem find_encEntryKey2_eq {sig : CF2Sig} :
    ∀ (tbl : Tbl2 sig) (f : Fin sig.length) (ρ : CFEnv sig[f].baseParams) (φW : Word),
      (match tbl.find? (fun e =>
          encEntryKey2 e.fn (encCFEnv2 e.args) e.fns == encEntryKey2 f (encCFEnv2 ρ) φW) with
        | none => []
        | some e => pairWord [true] (encCFVal2 sig[e.fn].ret e.val)) =
      encCFOption2 sig[f].ret (lookupTbl2 sig tbl f ρ φW)
  | [], _, _, _ => by simp [lookupTbl2, encCFOption2]
  | e :: tl, f, ρ, φW => by
      dsimp only [List.find?, lookupTbl2]
      by_cases hsame : e.toKey = ⟨f, ρ, φW⟩
      · have hf : e.fn = f := by cases hsame; rfl
        have hargs : (hf ▸ e.args) = ρ ∧ e.fns = φW := by
          cases hf; cases hsame; exact ⟨rfl, rfl⟩
        have hkey : encEntryKey2 e.fn (encCFEnv2 e.args) e.fns =
            encEntryKey2 f (encCFEnv2 ρ) φW := by
          cases hf; rcases hargs with ⟨rfl, rfl⟩; rfl
        simp only [hkey, beq_self_eq_true, encCFOption2]
        split_ifs
        · cases hf; rfl
      · have hneq : (encEntryKey2 e.fn (encCFEnv2 e.args) e.fns ==
            encEntryKey2 f (encCFEnv2 ρ) φW) = false := by
          rw [beq_eq_false_iff_ne]
          intro heq
          exact hsame (encEntryKey2_inj heq)
        simp only [hneq]
        by_cases hf : e.fn = f
        · have hnot : ¬((hf ▸ e.args) = ρ ∧ e.fns = φW) := by
            intro ⟨ha, hφ⟩
            exact hsame (by subst hf; subst ha; subst hφ; rfl)
          simp only [hf, ↓reduceDIte, hnot, ↓reduceIte]
          exact find_encEntryKey2_eq tl f ρ φW
        · simp only [hf, ↓reduceDIte]
          exact find_encEntryKey2_eq tl f ρ φW

/-- Semantic specification of `lookupTbl2W` on valid encoded tables. -/
theorem lookupTbl2W_eq {sig : CF2Sig} (tbl : Tbl2 sig)
    (f : Fin sig.length) (ρ : CFEnv sig[f].baseParams) (φW : Word) :
    lookupTbl2W (encEntryKey2 f (encCFEnv2 ρ) φW) (encTbl2 tbl) =
      encCFOption2 sig[f].ret (lookupTbl2 sig tbl f ρ φW) := by
  dsimp only [lookupTbl2W]
  rw [encTbl2_foldl_lookupStep2 _ (encTbl2 tbl) tbl (tbl_length_le_encTbl2 tbl)]
  exact find_encEntryKey2_eq tbl f ρ φW

/-- `lookupTbl2W` is in `CorePolyTimeFn`. -/
theorem core_lookupTbl2W : CorePolyTimeFn (fun p => lookupTbl2W (fstWord p) (sndWord p)) := by
  let Inv : Word → Word → Prop := fun p acc =>
    ∃ rem ans, acc = pairWord rem ans ∧ rem.length ≤ (sndWord p).length ∧
      (ans = [] ∨ ∃ v, ans = pairWord [true] v ∧ v.length ≤ (sndWord p).length)
  let step : Bool → Word → Word → Word := fun b acc z => lookupStep2 b acc (fstWord z)
  have hstep : CorePolyTimeFn (fun q =>
      step ((fstWord q).headD false) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
    let accF : Word → Word := fun q => fstWord (sndWord q)
    let zF : Word → Word := fun q => sndWord (sndWord q)
    let remF : Word → Word := fun q => fstWord (accF q)
    let ansF : Word → Word := fun q => sndWord (accF q)
    let keyF : Word → Word := fun q => fstWord (zF q)
    have hacc : CorePolyTimeFn accF := core_fst_of core_snd
    have hz : CorePolyTimeFn zF := core_snd_of core_snd
    have hrem : CorePolyTimeFn remF := core_fst_of hacc
    have hans : CorePolyTimeFn ansF := core_snd_of hacc
    have hkey : CorePolyTimeFn keyF := core_fst_of hz
    let entF : Word → Word := fun q => fstWord (remF q)
    let restF : Word → Word := fun q => sndWord (remF q)
    have hent : CorePolyTimeFn entF := core_fst_of hrem
    have hrest : CorePolyTimeFn restF := core_snd_of hrem
    have hhit := core_pair hrest (core_pair (core_const [true]) (core_snd_of hent))
    have hmiss := core_pair hrest (core_const [])
    have hbranch := core_iteBool (core_eq (core_fst_of hent) hkey) hhit hmiss
    exact (core_iteBool (core_isNil_of hrem) hacc
      (core_iteBool (core_isNil_of hans) hbranch hacc)).of_eq fun q => by
      dsimp only [step, lookupStep2, accF, zF, remF, ansF, keyF, entF, restF]
      cases (fstWord (fstWord (sndWord q))).isEmpty with
      | true => rfl
      | false =>
          cases (sndWord (fstWord (sndWord q))).isEmpty with
          | true => rfl
          | false => rfl
  have hloop := core_loopBits_bounded core_snd (core_pair core_snd (core_const [])) hstep Inv 10 1
    (fun p => ⟨sndWord p, [], rfl, le_rfl, Or.inl rfl⟩)
    (fun p _ acc ⟨rem, ans, hacc, hrem, hans⟩ => by
      subst hacc
      have hs := sndWord_length_le p
      have hbd : (pairWord rem ans).length ≤ 10 * (p.length + 1) ^ 1 := by
        rw [pairWord_length, Nat.pow_one]
        rcases hans with rfl | ⟨v, rfl, hv⟩
        · simp; omega
        · rw [pairWord_length]; simp; omega
      refine ⟨hbd, ?_⟩
      dsimp only [step, lookupStep2]
      rw [fstWord_pairWord, sndWord_pairWord]
      cases hre : rem.isEmpty with
      | true => exact ⟨rem, ans, rfl, hrem, hans⟩
      | false =>
          cases hae : ans.isEmpty with
          | false => exact ⟨rem, ans, rfl, hrem, hans⟩
          | true =>
              have hrest : (sndWord rem).length ≤ (sndWord p).length :=
                le_trans (sndWord_length_le rem) hrem
              have hv : (sndWord (fstWord rem)).length ≤ (sndWord p).length :=
                le_trans (sndWord_length_le _) (le_trans (fstWord_length_le rem) hrem)
              cases (fstWord (fstWord rem) == fstWord p)
              · exact ⟨sndWord rem, [], rfl, hrest, Or.inl rfl⟩
              · exact ⟨sndWord rem, pairWord [true] (sndWord (fstWord rem)), rfl, hrest,
                  Or.inr ⟨sndWord (fstWord rem), rfl, hv⟩⟩)
  exact (core_snd_of hloop).of_eq fun _ => rfl

/-- Concatenate word-encoded environments `argW` (with `Ξ` fields) onto `ρW`. -/
def appendEnvW : List CFBaseTy → Word → Word → Word
  | [], _, ρW => ρW
  | _ :: Ξ, argW, ρW => pairWord (fstWord argW) (appendEnvW Ξ (sndWord argW) ρW)

/-- Correctness of `appendEnvW` relative to `cfEnvAppend`. -/
theorem appendEnvW_enc {Ξ Γ : List CFBaseTy} (a : CFEnv Ξ) (ρ : CFEnv Γ) :
    appendEnvW Ξ (encCFEnv2 a) (encCFEnv2 ρ) = encCFEnv2 (cfEnvAppend a ρ) := by
  induction a with
  | nil => rfl
  | cons v tl ih =>
      simp only [appendEnvW, encCFEnv2, fstWord_pairWord, sndWord_pairWord, cfEnvAppend]
      rw [ih]

/-- Closure of `CorePolyTimeFn` under `appendEnvW`. -/
theorem core_appendEnvW_of {fa fρ : Word → Word}
    (ha : CorePolyTimeFn fa) (hρ : CorePolyTimeFn fρ) :
    ∀ Ξ : List CFBaseTy, CorePolyTimeFn (fun x => appendEnvW Ξ (fa x) (fρ x))
  | [] => hρ.of_eq fun _ => rfl
  | _ :: Ξ => core_pair (core_fst_of ha) (core_appendEnvW_of (core_snd_of ha) hρ Ξ)

/-- Word encoding of `Option (CFEnv Ξ)` (`[]` for `none`, `pairWord [true] (encCFEnv2 vs)` for `some vs`). -/
def encCFBaseArgsOption2 {Ξ : List CFBaseTy} : Option (CFEnv Ξ) → Word
  | none => []
  | some vs => pairWord [true] (encCFEnv2 vs)

/-- Suffix and width invariant on all entries stored in a `Tbl2 P.sig`. -/
def ValidEntry2 (P : CF2Prog) (w : Word) (e : TblEntry2 P.sig) : Prop :=
  IsSuffixEnv w e.args ∧ e.fns.length = fnEnvWidth w P.sig[e.fn].fnParams ∧ IsSuffixVal w _ e.val

/-- Every entry in `tbl : Tbl2 P.sig` is suffix-bounded and width-valid. -/
def ValidTbl2 (P : CF2Prog) (w : Word) (tbl : Tbl2 P.sig) : Prop :=
  ∀ e ∈ tbl, ValidEntry2 P w e

/-- Lookup in a `ValidTbl2` yields a suffix-bounded `Option` value. -/
theorem lookupTbl2_isSuffix {P : CF2Prog} {w : Word} {tbl : Tbl2 P.sig}
    (hval : ValidTbl2 P w tbl) (f : Fin P.sig.length)
    (ρ : CFEnv P.sig[f].baseParams) (φW : Word) :
    IsSuffixOptVal w P.sig[f].ret (lookupTbl2 P.sig tbl f ρ φW) := by
  induction tbl with
  | nil => trivial
  | cons e tl ih =>
      dsimp only [lookupTbl2]
      split_ifs with hf hargs
      · have he := hval e (List.mem_cons_self ..)
        subst hf
        exact he.2.2
      · exact ih (fun e' he' => hval e' (List.mem_cons_of_mem e he'))
      · exact ih (fun e' he' => hval e' (List.mem_cons_of_mem e he'))

mutual
/-- Table-backed evaluator for `CF2Expr` (returning `none` when a recursive `call` is absent
from `tbl`, or when an applied order-1 bitstring table returns `none`). -/
def evalCF2ExprList (P : CF2Prog) (w : Word) (tbl : Tbl2 P.sig) :
    {Γ : List CFBaseTy} → {Δ : List CF1Ty} → {τ : CFBaseTy} →
    CF2Expr P.sig Γ Δ τ → CFEnv Γ → Word → Option τ.denote
  | _, _, _, .nil, _, _ => some ([] : Word)
  | _, _, _, .boolLit b, _, _ => some b
  | _, _, _, .var i, ρ, _ => some (ρ.get i)
  | _, _, _, .hd e, ρ, φ =>
      (evalCF2ExprList P w tbl e ρ φ).map fun (u : Word) => u.headD false
  | _, _, _, .tl e, ρ, φ =>
      (evalCF2ExprList P w tbl e ρ φ).map (List.tail : Word → Word)
  | _, _, _, .isNil e, ρ, φ =>
      (evalCF2ExprList P w tbl e ρ φ).map (List.isEmpty : Word → Bool)
  | _, _, _, .ite c t f, ρ, φ =>
      (evalCF2ExprList P w tbl c ρ φ).bind fun b =>
        if b then evalCF2ExprList P w tbl t ρ φ else evalCF2ExprList P w tbl f ρ φ
  | _, _, _, .call fn bargs fargs, ρ, φ =>
      (evalCF2BaseArgsList P w tbl bargs ρ φ).bind fun bvals =>
        lookupTbl2 P.sig tbl fn bvals (evalCF2FnArgsBits P w tbl fargs ρ φ)
  | _, Δ, _, .applyFn k bargs, ρ, φ =>
      (evalCF2BaseArgsList P w tbl bargs ρ φ).bind fun bvals =>
        evalFn1Bits w Δ[k] (sliceFnRep w Δ φ k) bvals

/-- Table-backed evaluator for `CF2BaseArgs`. -/
def evalCF2BaseArgsList (P : CF2Prog) (w : Word) (tbl : Tbl2 P.sig) :
    {Γ Ξ : List CFBaseTy} → {Δ : List CF1Ty} →
    CF2BaseArgs P.sig Γ Δ Ξ → CFEnv Γ → Word → Option (CFEnv Ξ)
  | _, _, _, .nil, _, _ => some .nil
  | _, _, _, .cons e tl, ρ, φ =>
      (evalCF2ExprList P w tbl e ρ φ).bind fun v =>
        (evalCF2BaseArgsList P w tbl tl ρ φ).map fun vs => .cons v vs

/-- Fixed-width bitstring tabulation for `CF2FnArgs`. -/
def evalCF2FnArgsBits (P : CF2Prog) (w : Word) (tbl : Tbl2 P.sig) :
    {Γ : List CFBaseTy} → {Δ Φ : List CF1Ty} →
    CF2FnArgs P.sig Γ Δ Φ → CFEnv Γ → Word → Word
  | _, _, _, .nil, _, _ => []
  | _, Δ, _, .passVar k tl, ρ, φ =>
      sliceFnRep w Δ φ k ++ evalCF2FnArgsBits P w tbl tl ρ φ
  | _, _, _, .lam (fty := fty) body tl, ρ, φ =>
      tabulateFn1 w fty (fun arg => evalCF2ExprList P w tbl body (cfEnvAppend arg ρ) φ) ++
        evalCF2FnArgsBits P w tbl tl ρ φ
end

mutual
/-- Suffix invariance of `evalCF2ExprList` whenever `IsSuffixEnv w ρ` and `ValidTbl2 P w tbl`. -/
theorem evalCF2ExprList_isSuffix (P : CF2Prog) (w : Word) (tbl : Tbl2 P.sig)
    (hval : ValidTbl2 P w tbl) :
    ∀ {Γ : List CFBaseTy} {Δ : List CF1Ty} {τ : CFBaseTy}
      (e : CF2Expr P.sig Γ Δ τ) (ρ : CFEnv Γ) (φ : Word) {v : τ.denote},
      IsSuffixEnv w ρ → evalCF2ExprList P w tbl e ρ φ = some v → IsSuffixVal w τ v
  | _, _, _, .nil, _, _, _, _, hev => by
      simp only [evalCF2ExprList, Option.some.injEq] at hev
      subst hev
      exact isSuffixOf_nil w
  | _, _, _, .boolLit _, _, _, _, _, _ => trivial
  | _, _, _, .var i, ρ, _, _, hρ, hev => by
      simp only [evalCF2ExprList, Option.some.injEq] at hev
      subst hev
      exact isSuffixEnv_get ρ i hρ
  | _, _, _, .hd _, _, _, _, _, _ => trivial
  | _, _, _, .tl e, ρ, φ, v, hρ, hev => by
      simp only [evalCF2ExprList, Option.map_eq_some_iff] at hev
      rcases hev with ⟨u, hu, rfl⟩
      exact isSuffixOf_tail (evalCF2ExprList_isSuffix P w tbl hval e ρ φ hρ hu)
  | _, _, _, .isNil _, _, _, _, _, _ => trivial
  | _, _, _, .ite c t f, ρ, φ, v, hρ, hev => by
      simp only [evalCF2ExprList, Option.bind_eq_some_iff] at hev
      rcases hev with ⟨b, _, hbr⟩
      cases b
      · exact evalCF2ExprList_isSuffix P w tbl hval f ρ φ hρ (by simpa using hbr)
      · exact evalCF2ExprList_isSuffix P w tbl hval t ρ φ hρ (by simpa using hbr)
  | _, _, _, .call fn bargs fargs, ρ, φ, v, hρ, hev => by
      simp only [evalCF2ExprList, Option.bind_eq_some_iff] at hev
      rcases hev with ⟨bvals, _, hlu⟩
      have hs := lookupTbl2_isSuffix hval fn bvals (evalCF2FnArgsBits P w tbl fargs ρ φ)
      rw [hlu] at hs
      exact hs
  | _, Δ, _, .applyFn k bargs, ρ, φ, v, hρ, hev => by
      simp only [evalCF2ExprList, Option.bind_eq_some_iff] at hev
      rcases hev with ⟨bvals, _, happ⟩
      have hs := evalFn1Bits_isSuffix w Δ[k] (sliceFnRep w Δ φ k) bvals
      rw [happ] at hs
      exact hs

/-- Suffix invariance of `evalCF2BaseArgsList`. -/
theorem evalCF2BaseArgsList_isSuffix (P : CF2Prog) (w : Word) (tbl : Tbl2 P.sig)
    (hval : ValidTbl2 P w tbl) :
    ∀ {Γ Ξ : List CFBaseTy} {Δ : List CF1Ty}
      (bargs : CF2BaseArgs P.sig Γ Δ Ξ) (ρ : CFEnv Γ) (φ : Word) {vs : CFEnv Ξ},
      IsSuffixEnv w ρ → evalCF2BaseArgsList P w tbl bargs ρ φ = some vs → IsSuffixEnv w vs
  | _, _, _, .nil, _, _, _, _, hev => by
      simp only [evalCF2BaseArgsList, Option.some.injEq] at hev
      subst hev
      trivial
  | _, _, _, .cons (τ := τ) e tl, ρ, φ, vs, hρ, hev => by
      simp only [evalCF2BaseArgsList, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hev
      rcases hev with ⟨v, hv, bs, hbs, rfl⟩
      have h1 := evalCF2ExprList_isSuffix P w tbl hval e ρ φ hρ hv
      have h2 := evalCF2BaseArgsList_isSuffix P w tbl hval tl ρ φ hρ hbs
      cases τ
      · exact h2
      · exact ⟨h1, h2⟩
end

/-- Length invariant for `evalCF2FnArgsBits` whenever `φ.length = fnEnvWidth w Δ`. -/
theorem evalCF2FnArgsBits_length (P : CF2Prog) (w : Word) (tbl : Tbl2 P.sig) :
    ∀ {Γ : List CFBaseTy} {Δ Φ : List CF1Ty}
      (fargs : CF2FnArgs P.sig Γ Δ Φ) (ρ : CFEnv Γ) {φ : Word},
      φ.length = fnEnvWidth w Δ →
      (evalCF2FnArgsBits P w tbl fargs ρ φ).length = fnEnvWidth w Φ
  | _, _, _, .nil, _, _, _ => rfl
  | _, Δ, _, .passVar k tl, ρ, φ, hφ => by
      simp only [evalCF2FnArgsBits, List.length_append, fnEnvWidth,
        sliceFnRep_length w k hφ, evalCF2FnArgsBits_length P w tbl tl ρ hφ]
  | _, _, _, .lam (fty := fty) body tl, ρ, φ, hφ => by
      simp only [evalCF2FnArgsBits, List.length_append, fnEnvWidth,
        tabulateFn1_length, evalCF2FnArgsBits_length P w tbl tl ρ hφ]

mutual
/-- Word-level polynomial-time evaluator corresponding to `evalCF2ExprList`. -/
def evalCF2ExprW (P : CF2Prog) : {Γ : List CFBaseTy} → {Δ : List CF1Ty} → {τ : CFBaseTy} →
    CF2Expr P.sig Γ Δ τ → Word → Word → Word → Word → Word
  | _, _, _, .nil, _, _, _, _ => pairWord [true] []
  | _, _, _, .boolLit b, _, _, _, _ => pairWord [true] [b]
  | Γ, _, _, .var i, _, _, ρW, _ => pairWord [true] (envProjWord2 Γ i ρW)
  | _, _, _, .hd e, w, tblW, ρW, φW =>
      let r := evalCF2ExprW P e w tblW ρW φW
      if r.isEmpty then [] else pairWord [true] [(sndWord r).headD false]
  | _, _, _, .tl e, w, tblW, ρW, φW =>
      let r := evalCF2ExprW P e w tblW ρW φW
      if r.isEmpty then [] else pairWord [true] (sndWord r).tail
  | _, _, _, .isNil e, w, tblW, ρW, φW =>
      let r := evalCF2ExprW P e w tblW ρW φW
      if r.isEmpty then [] else pairWord [true] [(sndWord r).isEmpty]
  | _, _, _, .ite c t f, w, tblW, ρW, φW =>
      let rc := evalCF2ExprW P c w tblW ρW φW
      if rc.isEmpty then []
      else if (sndWord rc).headD false then evalCF2ExprW P t w tblW ρW φW
      else evalCF2ExprW P f w tblW ρW φW
  | _, _, _, .call fn bargs fargs, w, tblW, ρW, φW =>
      let rb := evalCF2BaseArgsW P bargs w tblW ρW φW
      let φW' := evalCF2FnArgsBitsW P fargs w tblW ρW φW
      if rb.isEmpty then [] else lookupTbl2W (encEntryKey2 fn (sndWord rb) φW') tblW
  | _, Δ, _, .applyFn k bargs, w, tblW, ρW, φW =>
      let rb := evalCF2BaseArgsW P bargs w tblW ρW φW
      if rb.isEmpty then [] else evalFn1BitsW Δ[k] w (sliceFnRepW w Δ φW k) (sndWord rb)

/-- Word-level evaluator for `CF2BaseArgs`. -/
def evalCF2BaseArgsW (P : CF2Prog) :
    {Γ Ξ : List CFBaseTy} → {Δ : List CF1Ty} →
    CF2BaseArgs P.sig Γ Δ Ξ → Word → Word → Word → Word → Word
  | _, _, _, .nil, _, _, _, _ => pairWord [true] []
  | _, _, _, .cons e tl, w, tblW, ρW, φW =>
      let re := evalCF2ExprW P e w tblW ρW φW
      let rtl := evalCF2BaseArgsW P tl w tblW ρW φW
      if re.isEmpty then []
      else if rtl.isEmpty then []
      else pairWord [true] (pairWord (sndWord re) (sndWord rtl))

/-- Word-level fixed-width bitstring tabulation for `CF2FnArgs`. -/
def evalCF2FnArgsBitsW (P : CF2Prog) :
    {Γ : List CFBaseTy} → {Δ Φ : List CF1Ty} →
    CF2FnArgs P.sig Γ Δ Φ → Word → Word → Word → Word → Word
  | _, _, _, .nil, _, _, _, _ => []
  | _, Δ, _, .passVar k tl, w, tblW, ρW, φW =>
      sliceFnRepW w Δ φW k ++ evalCF2FnArgsBitsW P tl w tblW ρW φW
  | _, _, _, .lam (fty := fty) body tl, w, tblW, ρW, φW =>
      let leafW : Word → Word → Word → Word := fun ctx argW acc =>
        let w' := fstWord ctx
        let tbl' := fstWord (sndWord ctx)
        let ρ' := fstWord (sndWord (sndWord ctx))
        let φ' := sndWord (sndWord (sndWord ctx))
        let piece := encOptValW w' fty.ret
          (evalCF2ExprW P body w' tbl' (appendEnvW fty.args argW ρ') φ')
        if lenLeW piece (optValWidthW w' fty.ret) then acc ++ piece else acc
      let bs := foldEnvsRunW fstWord fty.args leafW (pairWord w (pairWord tblW (pairWord ρW φW))) []
      bs ++ evalCF2FnArgsBitsW P tl w tblW ρW φW
end

private theorem evalCF2ExprW_isEmpty_iff {τ : CFBaseTy} (o : Option τ.denote) :
    (encCFOption2 τ o).isEmpty = o.isNone := by
  cases o <;> simp [encCFOption2, pairWord_isEmpty_false2]

private theorem evalCF2BaseArgsOption_isEmpty_iff {Ξ : List CFBaseTy} (o : Option (CFEnv Ξ)) :
    (encCFBaseArgsOption2 o).isEmpty = o.isNone := by
  cases o <;> simp [encCFBaseArgsOption2, pairWord_isEmpty_false2]

private theorem isSuffixEnv_append {w : Word} :
    ∀ {Ξ Γ : List CFBaseTy} {a : CFEnv Ξ} {ρ : CFEnv Γ},
      IsSuffixEnv w a → IsSuffixEnv w ρ → IsSuffixEnv w (cfEnvAppend a ρ)
  | [], _, .nil, _, _, hρ => hρ
  | .bool :: _, _, .cons _ tl, _, ha, hρ => isSuffixEnv_append (a := tl) ha hρ
  | .word :: _, _, .cons _ tl, _, ha, hρ => ⟨ha.1, isSuffixEnv_append (a := tl) ha.2 hρ⟩
termination_by Ξ => Ξ.length

mutual
/-- Word-level semantic correctness of `evalCF2ExprW` on suffix-valid inputs and tables. -/
theorem evalCF2ExprW_eq (P : CF2Prog) (w : Word) (tbl : Tbl2 P.sig)
    (hval : ValidTbl2 P w tbl) :
    ∀ {Γ : List CFBaseTy} {Δ : List CF1Ty} {τ : CFBaseTy}
      (e : CF2Expr P.sig Γ Δ τ) (ρ : CFEnv Γ) (φ : Word),
      IsSuffixEnv w ρ →
      evalCF2ExprW P e w (encTbl2 tbl) (encCFEnv2 ρ) φ =
        encCFOption2 τ (evalCF2ExprList P w tbl e ρ φ)
  | _, _, _, .nil, _, _, _ => rfl
  | _, _, _, .boolLit _, _, _, _ => rfl
  | Γ, _, _, .var i, ρ, _, _ => by
      simp [evalCF2ExprW, evalCF2ExprList, encCFOption2, envProjWord2_enc]
  | _, _, _, .hd e, ρ, φ, hρ => by
      have ih := evalCF2ExprW_eq P w tbl hval e ρ φ hρ
      dsimp only [evalCF2ExprW, evalCF2ExprList]
      rw [ih]
      cases evalCF2ExprList P w tbl e ρ φ with
      | none => simp [encCFOption2]
      | some u => simp [encCFOption2, pairWord_isEmpty_false2, sndWord_pairWord, encCFVal2]
  | _, _, _, .tl e, ρ, φ, hρ => by
      have ih := evalCF2ExprW_eq P w tbl hval e ρ φ hρ
      dsimp only [evalCF2ExprW, evalCF2ExprList]
      rw [ih]
      cases evalCF2ExprList P w tbl e ρ φ with
      | none => simp [encCFOption2]
      | some u => simp [encCFOption2, pairWord_isEmpty_false2, sndWord_pairWord, encCFVal2]
  | _, _, _, .isNil e, ρ, φ, hρ => by
      have ih := evalCF2ExprW_eq P w tbl hval e ρ φ hρ
      dsimp only [evalCF2ExprW, evalCF2ExprList]
      rw [ih]
      cases evalCF2ExprList P w tbl e ρ φ with
      | none => simp [encCFOption2]
      | some u => simp [encCFOption2, pairWord_isEmpty_false2, sndWord_pairWord, encCFVal2]
  | _, _, _, .ite c t f, ρ, φ, hρ => by
      have ihc := evalCF2ExprW_eq P w tbl hval c ρ φ hρ
      dsimp only [evalCF2ExprW, evalCF2ExprList]
      rw [ihc]
      cases hcv : evalCF2ExprList P w tbl c ρ φ with
      | none => simp [encCFOption2]
      | some b =>
          simp only [encCFOption2, pairWord_isEmpty_false2, Bool.false_eq_true, ↓reduceIte,
            sndWord_pairWord, encCFVal2, List.headD_cons, Option.bind_some]
          cases b
          · exact evalCF2ExprW_eq P w tbl hval f ρ φ hρ
          · exact evalCF2ExprW_eq P w tbl hval t ρ φ hρ
  | _, _, _, .call fn bargs fargs, ρ, φ, hρ => by
      have ihb := evalCF2BaseArgsW_eq P w tbl hval bargs ρ φ hρ
      have ihf := evalCF2FnArgsBitsW_eq P w tbl hval fargs ρ φ hρ
      dsimp only [evalCF2ExprW, evalCF2ExprList]
      rw [ihb, ihf]
      cases hbv : evalCF2BaseArgsList P w tbl bargs ρ φ with
      | none => simp [encCFBaseArgsOption2, encCFOption2]
      | some bvals =>
          simp only [encCFBaseArgsOption2, pairWord_isEmpty_false2, Bool.false_eq_true,
            ↓reduceIte, sndWord_pairWord, Option.bind_some]
          exact lookupTbl2W_eq tbl fn bvals (evalCF2FnArgsBits P w tbl fargs ρ φ)
  | _, Δ, _, .applyFn k bargs, ρ, φ, hρ => by
      have ihb := evalCF2BaseArgsW_eq P w tbl hval bargs ρ φ hρ
      dsimp only [evalCF2ExprW, evalCF2ExprList]
      rw [ihb, sliceFnRepW_eq]
      cases hbv : evalCF2BaseArgsList P w tbl bargs ρ φ with
      | none => simp [encCFBaseArgsOption2, encCFOption2]
      | some bvals =>
          simp only [encCFBaseArgsOption2, pairWord_isEmpty_false2, Bool.false_eq_true,
            ↓reduceIte, sndWord_pairWord, Option.bind_some]
          exact evalFn1BitsW_eq Δ[k] w (sliceFnRep w Δ φ k) bvals

/-- Word-level semantic correctness of `evalCF2BaseArgsW`. -/
theorem evalCF2BaseArgsW_eq (P : CF2Prog) (w : Word) (tbl : Tbl2 P.sig)
    (hval : ValidTbl2 P w tbl) :
    ∀ {Γ Ξ : List CFBaseTy} {Δ : List CF1Ty}
      (bargs : CF2BaseArgs P.sig Γ Δ Ξ) (ρ : CFEnv Γ) (φ : Word),
      IsSuffixEnv w ρ →
      evalCF2BaseArgsW P bargs w (encTbl2 tbl) (encCFEnv2 ρ) φ =
        encCFBaseArgsOption2 (evalCF2BaseArgsList P w tbl bargs ρ φ)
  | _, _, _, .nil, _, _, _ => rfl
  | _, _, _, .cons e tl, ρ, φ, hρ => by
      have ihe := evalCF2ExprW_eq P w tbl hval e ρ φ hρ
      have ihtl := evalCF2BaseArgsW_eq P w tbl hval tl ρ φ hρ
      dsimp only [evalCF2BaseArgsW, evalCF2BaseArgsList]
      rw [ihe, ihtl]
      cases evalCF2ExprList P w tbl e ρ φ with
      | none => simp [encCFOption2, encCFBaseArgsOption2]
      | some v =>
          cases evalCF2BaseArgsList P w tbl tl ρ φ with
          | none => simp [encCFOption2, encCFBaseArgsOption2, pairWord_isEmpty_false2]
          | some vs =>
              simp [encCFOption2, encCFBaseArgsOption2, pairWord_isEmpty_false2,
                sndWord_pairWord, encCFEnv2]

/-- Word-level semantic correctness of `evalCF2FnArgsBitsW`. -/
theorem evalCF2FnArgsBitsW_eq (P : CF2Prog) (w : Word) (tbl : Tbl2 P.sig)
    (hval : ValidTbl2 P w tbl) :
    ∀ {Γ : List CFBaseTy} {Δ Φ : List CF1Ty}
      (fargs : CF2FnArgs P.sig Γ Δ Φ) (ρ : CFEnv Γ) (φ : Word),
      IsSuffixEnv w ρ →
      evalCF2FnArgsBitsW P fargs w (encTbl2 tbl) (encCFEnv2 ρ) φ =
        evalCF2FnArgsBits P w tbl fargs ρ φ
  | _, _, _, .nil, _, _, _ => rfl
  | _, Δ, _, .passVar k tl, ρ, φ, hρ => by
      have ihtl := evalCF2FnArgsBitsW_eq P w tbl hval tl ρ φ hρ
      dsimp only [evalCF2FnArgsBitsW, evalCF2FnArgsBits]
      rw [sliceFnRepW_eq, ihtl]
  | _, _, _, .lam (fty := fty) body tl, ρ, φ, hρ => by
      have ihtl := evalCF2FnArgsBitsW_eq P w tbl hval tl ρ φ hρ
      dsimp only [evalCF2FnArgsBitsW, evalCF2FnArgsBits, tabulateFn1]
      congr 1
      let leafL : CFEnv fty.args → Word → Word := fun arg acc =>
        acc ++ encOptVal w fty.ret (evalCF2ExprList P w tbl body (cfEnvAppend arg ρ) φ)
      let leafW : Word → Word → Word → Word := fun ctx argW acc =>
        let w' := fstWord ctx
        let tbl' := fstWord (sndWord ctx)
        let ρ' := fstWord (sndWord (sndWord ctx))
        let φ' := sndWord (sndWord (sndWord ctx))
        let piece := encOptValW w' fty.ret
          (evalCF2ExprW P body w' tbl' (appendEnvW fty.args argW ρ') φ')
        if lenLeW piece (optValWidthW w' fty.ret) then acc ++ piece else acc
      symm
      exact foldEnvsW_eq fstWord w (fun a b => a = b) fty.args leafL leafW
        (pairWord w (pairWord (encTbl2 tbl) (pairWord (encCFEnv2 ρ) φ)))
        (fstWord_pairWord w _)
        (fun arg a acc harg ha => by
          subst ha
          dsimp only [leafL, leafW]
          rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
            fstWord_pairWord, sndWord_pairWord, appendEnvW_enc arg ρ,
            evalCF2ExprW_eq P w tbl hval body (cfEnvAppend arg ρ) φ (isSuffixEnv_append harg hρ),
            encOptValW_eq]
          have hlen : lenLeW
              (encOptVal w fty.ret (evalCF2ExprList P w tbl body (cfEnvAppend arg ρ) φ))
              (optValWidthW w fty.ret) = true := by
            dsimp only [lenLeW]
            rw [decide_eq_true_eq, encOptVal_length, optValWidthW_length]
          simp [hlen])
        [] [] rfl
end

mutual
/-- `evalCF2ExprW` is in `CorePolyTimeFn` when packed as `(w, tblW, ρW, φW)`. -/
theorem core_evalCF2ExprW (P : CF2Prog) :
    ∀ {Γ : List CFBaseTy} {Δ : List CF1Ty} {τ : CFBaseTy} (e : CF2Expr P.sig Γ Δ τ),
      CorePolyTimeFn (fun z =>
        evalCF2ExprW P e (fstWord z) (fstWord (sndWord z))
          (fstWord (sndWord (sndWord z))) (sndWord (sndWord (sndWord z))))
  | _, _, _, .nil => core_const (pairWord [true] [])
  | _, _, _, .boolLit b => core_const (pairWord [true] [b])
  | Γ, _, _, .var i =>
      core_pair (core_const [true])
        (core_comp (core_envProjWord2 Γ i) (core_fst_of (core_snd_of core_snd)))
  | _, _, _, .hd e =>
      let rF := core_evalCF2ExprW P e
      have hbit : CorePolyTimeFn (fun z =>
          [(sndWord (evalCF2ExprW P e (fstWord z) (fstWord (sndWord z))
            (fstWord (sndWord (sndWord z))) (sndWord (sndWord (sndWord z))))).headD false]) :=
        (core_ite (core_comp core_headBit (core_snd_of rF))
          (core_const [true]) (core_const [false])).of_eq fun z => by
          cases h : sndWord (evalCF2ExprW P e (fstWord z) (fstWord (sndWord z))
            (fstWord (sndWord (sndWord z))) (sndWord (sndWord (sndWord z)))) with
          | nil => simp
          | cons b _ => cases b <;> simp
      (core_iteBool (core_isNil_of rF) (core_const []) (core_pair (core_const [true]) hbit)).of_eq
        fun _ => rfl
  | _, _, _, .tl e =>
      let rF := core_evalCF2ExprW P e
      (core_iteBool (core_isNil_of rF) (core_const [])
        (core_pair (core_const [true]) (core_tailW_of (core_snd_of rF)))).of_eq fun _ => rfl
  | _, _, _, .isNil e =>
      let rF := core_evalCF2ExprW P e
      (core_iteBool (core_isNil_of rF) (core_const [])
        (core_pair (core_const [true]) (core_isNil_of (core_snd_of rF)))).of_eq fun _ => rfl
  | _, _, _, .ite c t f =>
      let rc := core_evalCF2ExprW P c
      let rt := core_evalCF2ExprW P t
      let rf := core_evalCF2ExprW P f
      (core_iteBool (core_isNil_of rc) (core_const [])
        (core_ite (core_comp core_headBit (core_snd_of rc)) rt rf)).of_eq fun z => by
        dsimp only [evalCF2ExprW]
        cases (evalCF2ExprW P c (fstWord z) (fstWord (sndWord z))
          (fstWord (sndWord (sndWord z))) (sndWord (sndWord (sndWord z)))).isEmpty with
        | true => rfl
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases h : sndWord (evalCF2ExprW P c (fstWord z) (fstWord (sndWord z))
              (fstWord (sndWord (sndWord z))) (sndWord (sndWord (sndWord z)))) with
            | nil => simp
            | cons b _ => cases b <;> simp
  | _, _, _, .call fn bargs fargs =>
      let rb := core_evalCF2BaseArgsW P bargs
      let rφ := core_evalCF2FnArgsBitsW P fargs
      let key := core_pair (core_const (List.replicate fn.1 true))
        (core_pair (core_snd_of rb) rφ)
      have hlu := core_comp core_lookupTbl2W (core_pair key (core_fst_of core_snd))
      (core_iteBool (core_isNil_of rb) (core_const []) hlu).of_eq fun z => by
        dsimp only [evalCF2ExprW, encEntryKey2]
        rw [fstWord_pairWord, sndWord_pairWord]
  | _, Δ, _, .applyFn k bargs =>
      let rb := core_evalCF2BaseArgsW P bargs
      let sl := core_sliceFnRepW_of core_fst (core_snd_of (core_snd_of core_snd)) Δ k
      have hev := core_evalFn1BitsW_of Δ[k] core_fst sl (core_snd_of rb)
      (core_iteBool (core_isNil_of rb) (core_const []) hev).of_eq fun _ => rfl

/-- `evalCF2BaseArgsW` is in `CorePolyTimeFn` when packed as `(w, tblW, ρW, φW)`. -/
theorem core_evalCF2BaseArgsW (P : CF2Prog) :
    ∀ {Γ Ξ : List CFBaseTy} {Δ : List CF1Ty} (bargs : CF2BaseArgs P.sig Γ Δ Ξ),
      CorePolyTimeFn (fun z =>
        evalCF2BaseArgsW P bargs (fstWord z) (fstWord (sndWord z))
          (fstWord (sndWord (sndWord z))) (sndWord (sndWord (sndWord z))))
  | _, _, _, .nil => core_const (pairWord [true] [])
  | _, _, _, .cons e tl =>
      let re := core_evalCF2ExprW P e
      let rtl := core_evalCF2BaseArgsW P tl
      (core_iteBool (core_isNil_of re) (core_const [])
        (core_iteBool (core_isNil_of rtl) (core_const [])
          (core_pair (core_const [true]) (core_pair (core_snd_of re) (core_snd_of rtl))))).of_eq
        fun _ => rfl

/-- `evalCF2FnArgsBitsW` is in `CorePolyTimeFn` when packed as `(w, tblW, ρW, φW)`. -/
theorem core_evalCF2FnArgsBitsW (P : CF2Prog) :
    ∀ {Γ : List CFBaseTy} {Δ Φ : List CF1Ty} (fargs : CF2FnArgs P.sig Γ Δ Φ),
      CorePolyTimeFn (fun z =>
        evalCF2FnArgsBitsW P fargs (fstWord z) (fstWord (sndWord z))
          (fstWord (sndWord (sndWord z))) (sndWord (sndWord (sndWord z))))
  | _, _, _, .nil => core_const []
  | _, Δ, _, .passVar k tl =>
      core_append (core_sliceFnRepW_of core_fst (core_snd_of (core_snd_of core_snd)) Δ k)
        (core_evalCF2FnArgsBitsW P tl)
  | _, _, _, .lam (fty := fty) body tl =>
      let ihBody := core_evalCF2ExprW P body
      let ihtl := core_evalCF2FnArgsBitsW P tl
      let leafW : Word → Word → Word → Word := fun ctx argW acc =>
        let w' := fstWord ctx
        let tbl' := fstWord (sndWord ctx)
        let ρ' := fstWord (sndWord (sndWord ctx))
        let φ' := sndWord (sndWord (sndWord ctx))
        let piece := encOptValW w' fty.ret
          (evalCF2ExprW P body w' tbl' (appendEnvW fty.args argW ρ') φ')
        if lenLeW piece (optValWidthW w' fty.ret) then acc ++ piece else acc
      let leafRevW : Word → Word → Word → Word := fun ctx pre acc =>
        leafW ctx (revPairsOnto fty.args.length pre []) acc
      have hleaf : CorePolyTimeFn (fun p =>
          leafW (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
        have hctx : CorePolyTimeFn fstWord := core_fst
        have harg : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
        have hacc : CorePolyTimeFn (fun p => sndWord (sndWord p)) := core_snd_of core_snd
        have hwF := core_fst_of hctx
        have htblF := core_fst_of (core_snd_of hctx)
        have hρF := core_fst_of (core_snd_of (core_snd_of hctx))
        have hφF := core_snd_of (core_snd_of (core_snd_of hctx))
        have happ := core_appendEnvW_of harg hρF fty.args
        have hev := (core_comp ihBody (core_pair hwF (core_pair htblF (core_pair happ hφF)))).of_eq
          fun _ => by
            simp only [fstWord_pairWord, sndWord_pairWord]
            rfl
        have hpiece := core_encOptValW_of hwF hev fty.ret
        have hcap := core_optValWidthW_of hwF fty.ret
        have hcond := (core_comp core_lenLeW (core_pair hpiece hcap)).of_eq fun _ => by
          rw [fstWord_pairWord, sndWord_pairWord]
        exact (core_iteBool hcond (core_append hacc hpiece) hacc).of_eq fun _ => rfl
      have hleafRev : CorePolyTimeFn (fun p =>
          leafRevW (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
        (core_comp hleaf (core_pair core_fst (core_pair
          (core_revPairsOnto_of (core_fst_of core_snd) (core_const []) fty.args.length)
          (core_snd_of core_snd)))).of_eq fun _ => by
          dsimp only [leafRevW]
          rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
      have hleafBd : ∀ ctx pre acc,
          (leafRevW ctx pre acc).length ≤ acc.length + 3 * (ctx.length + 1) ^ 1 := by
        intro ctx pre acc
        dsimp only [leafRevW, leafW]
        split_ifs with hlen
        · dsimp only [lenLeW] at hlen
          have hle := of_decide_eq_true hlen
          rw [optValWidthW_length] at hle
          have hopt := optValWidth_le (fstWord ctx) fty.ret
          have hw := fstWord_length_le ctx
          simp only [List.length_append, Nat.pow_one]
          omega
        · omega
      have hfold := core_foldEnvsW_add fstWord core_fst fstWord_length_le leafRevW hleafRev 3 1
        hleafBd fty.args
      have hctxExpr : CorePolyTimeFn (fun z =>
          pairWord (fstWord z) (pairWord (fstWord (sndWord z))
            (pairWord (fstWord (sndWord (sndWord z))) (sndWord (sndWord (sndWord z)))))) :=
        core_pair core_fst (core_pair (core_fst_of core_snd)
          (core_pair (core_fst_of (core_snd_of core_snd)) (core_snd_of (core_snd_of core_snd))))
      have hbs : CorePolyTimeFn (fun z =>
          foldEnvsRunW fstWord fty.args leafW
            (pairWord (fstWord z) (pairWord (fstWord (sndWord z))
              (pairWord (fstWord (sndWord (sndWord z))) (sndWord (sndWord (sndWord z)))))) []) :=
        (core_comp hfold (core_pair hctxExpr (core_pair (core_const []) (core_const [])))).of_eq
          fun _ => by
            dsimp only [foldEnvsRunW, leafRevW]
            rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
      core_append hbs ihtl
end

/-! ## Section 3: Fixpoint Pass, Key-Space Counting, & Bounded Polynomial Simulation -/

/-- Maximum base-parameter arity across a `CF2Sig`. -/
def maxBaseArity : CF2Sig → Nat
  | [] => 0
  | fs :: sig => max fs.baseParams.length (maxBaseArity sig)

/-- Maximum order-1 function parameter count across a `CF2Sig`. -/
def maxFnCount : CF2Sig → Nat
  | [] => 0
  | fs :: sig => max fs.fnParams.length (maxFnCount sig)

/-- Maximum order-1 base-argument arity across all function parameters in a `CF2Sig`. -/
def maxFnArgArity : CF2Sig → Nat
  | [] => 0
  | fs :: sig => max (maxFnArgLen fs.fnParams) (maxFnArgArity sig)

private theorem baseParams_len_le_max : ∀ (sig : CF2Sig) (f : Fin sig.length),
    sig[f].baseParams.length ≤ maxBaseArity sig
  | _ :: _, ⟨0, _⟩ => le_max_left _ _
  | _ :: sig, ⟨k + 1, hk⟩ =>
      le_trans (baseParams_len_le_max sig ⟨k, Nat.lt_of_succ_lt_succ hk⟩) (le_max_right _ _)

private theorem fnParams_len_le_max : ∀ (sig : CF2Sig) (f : Fin sig.length),
    sig[f].fnParams.length ≤ maxFnCount sig
  | _ :: _, ⟨0, _⟩ => le_max_left _ _
  | _ :: sig, ⟨k + 1, hk⟩ =>
      le_trans (fnParams_len_le_max sig ⟨k, Nat.lt_of_succ_lt_succ hk⟩) (le_max_right _ _)

private theorem fnArgLen_le_max : ∀ (sig : CF2Sig) (f : Fin sig.length),
    maxFnArgLen sig[f].fnParams ≤ maxFnArgArity sig
  | _ :: _, ⟨0, _⟩ => le_max_left _ _
  | _ :: sig, ⟨k + 1, hk⟩ =>
      le_trans (fnArgLen_le_max sig ⟨k, Nat.lt_of_succ_lt_succ hk⟩) (le_max_right _ _)

/-- Exponent `D` such that `(allValidKeys2 P w).length ≤ 2 ^ ((w.length + 2) ^ D)`. -/
def progTableExponent (P : CF2Prog) : Nat :=
  maxFnArgArity P.sig + 1 + maxBaseArity P.sig + maxFnCount P.sig + P.sig.length + 1

private theorem fnEnvWidth_le_exp (P : CF2Prog) (w : Word) (f : Fin P.sig.length) :
    fnEnvWidth w P.sig[f].fnParams ≤
      maxFnCount P.sig * (w.length + 2) ^ (maxFnArgArity P.sig + 1) := by
  have h1 := fnEnvWidth_le w P.sig[f].fnParams
  have h2 := fnParams_len_le_max P.sig f
  have h3 := fnArgLen_le_max P.sig f
  have hn : 1 ≤ w.length + 2 := by omega
  have hpow : (w.length + 2) ^ (maxFnArgLen P.sig[f].fnParams + 1) ≤
      (w.length + 2) ^ (maxFnArgArity P.sig + 1) :=
    Nat.pow_le_pow_right hn (by omega)
  exact le_trans h1 (Nat.mul_le_mul h2 hpow)

/-- Explicit finite enumeration of all suffix- and width-valid table keys for `P` on input `w`. -/
def allValidKeys2 (P : CF2Prog) (w : Word) : List (TblKey2 P.sig) :=
  (List.finRange P.sig.length).flatMap fun f =>
    (suffixEnvList2 w P.sig[f].baseParams).flatMap fun ρ =>
      ((List.range (2 ^ fnEnvWidth w P.sig[f].fnParams)).map
        (natToBits (fnEnvWidth w P.sig[f].fnParams))).map fun φW => ⟨f, ρ, φW⟩

/-- Membership characterization for `allValidKeys2 P w`. -/
theorem mem_allValidKeys2_iff {P : CF2Prog} {w : Word}
    {k : TblKey2 P.sig} :
    k ∈ allValidKeys2 P w ↔
      IsSuffixEnv w k.2.1 ∧ k.2.2.length = fnEnvWidth w P.sig[k.1].fnParams := by
  rcases k with ⟨f, ρ, φW⟩
  dsimp only [allValidKeys2]
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨f', _, hmem⟩
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨ρ', hρ', hmem2⟩
    rw [List.mem_map] at hmem2
    rcases hmem2 with ⟨φ', hφ', heq⟩
    rw [List.mem_map] at hφ'
    rcases hφ' with ⟨idx, _, rfl⟩
    cases heq
    exact ⟨(mem_suffixEnvList2_iff ρ).mp hρ', natToBits_length _ _⟩
  · rintro ⟨hρ, hφ⟩
    refine ⟨f, List.mem_finRange f, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨ρ, (mem_suffixEnvList2_iff ρ).mpr hρ, ?_⟩
    rw [List.mem_map]
    refine ⟨φW, ?_, rfl⟩
    rw [List.mem_map]
    refine ⟨bitsToNat φW, List.mem_range.mpr ?_, ?_⟩
    · rw [← hφ]; exact bitsToNat_lt φW
    · rw [← hφ]; exact natToBits_bitsToNat φW

private theorem pow_base_le_two_pow (B n : Nat) :
    (n + 2) ^ B ≤ 2 ^ (B * (n + 2)) := by
  have h1 : n + 2 ≤ 2 ^ (n + 2) := (Nat.lt_pow_self Nat.one_lt_two).le
  calc (n + 2) ^ B ≤ (2 ^ (n + 2)) ^ B := Nat.pow_le_pow_left h1 B
    _ = 2 ^ (B * (n + 2)) := by rw [← Nat.pow_mul, Nat.mul_comm]

/-- Exponential-polynomial cardinality upper bound on `allValidKeys2 P w`. -/
theorem allValidKeys2_length_le (P : CF2Prog) (w : Word) :
    (allValidKeys2 P w).length ≤ 2 ^ ((w.length + 2) ^ progTableExponent P) := by
  dsimp only [allValidKeys2]
  have hflat_len : ∀ {α β : Type} (xs : List α) (g : α → List β) (M : Nat),
      (∀ x ∈ xs, (g x).length ≤ M) → (xs.flatMap g).length ≤ xs.length * M := by
    intro α β xs g M hM
    induction xs with
    | nil => simp
    | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have h1 := hM x (List.mem_cons_self ..)
        have h2 := ih (fun y hy => hM y (List.mem_cons_of_mem x hy))
        omega
  have hinner : ∀ (f : Fin P.sig.length) (ρ : CFEnv P.sig[f].baseParams),
      (((List.range (2 ^ fnEnvWidth w P.sig[f].fnParams)).map
          (natToBits (fnEnvWidth w P.sig[f].fnParams))).map
        (fun φW => (⟨f, ρ, φW⟩ : TblKey2 P.sig))).length ≤
        2 ^ (maxFnCount P.sig * (w.length + 2) ^ (maxFnArgArity P.sig + 1)) := by
    intro f ρ
    simp only [List.length_map, List.length_range]
    exact Nat.pow_le_pow_right (by omega) (fnEnvWidth_le_exp P w f)
  have hmid : ∀ f : Fin P.sig.length,
      ((suffixEnvList2 w P.sig[f].baseParams).flatMap fun ρ =>
        ((List.range (2 ^ fnEnvWidth w P.sig[f].fnParams)).map
          (natToBits (fnEnvWidth w P.sig[f].fnParams))).map
          (fun φW => (⟨f, ρ, φW⟩ : TblKey2 P.sig))).length ≤
        (w.length + 2) ^ maxBaseArity P.sig *
          2 ^ (maxFnCount P.sig * (w.length + 2) ^ (maxFnArgArity P.sig + 1)) := by
    intro f
    have hf1 := hflat_len (suffixEnvList2 w P.sig[f].baseParams)
      (fun ρ => ((List.range (2 ^ fnEnvWidth w P.sig[f].fnParams)).map
        (natToBits (fnEnvWidth w P.sig[f].fnParams))).map
        (fun φW => (⟨f, ρ, φW⟩ : TblKey2 P.sig)))
      (2 ^ (maxFnCount P.sig * (w.length + 2) ^ (maxFnArgArity P.sig + 1)))
      (fun ρ _ => hinner f ρ)
    have henv := suffixEnvList2_length w P.sig[f].baseParams
    have hn : 1 ≤ w.length + 2 := by omega
    have hpow := Nat.pow_le_pow_right hn (baseParams_len_le_max P.sig f)
    exact le_trans hf1 (Nat.mul_le_mul_right _ (le_trans henv hpow))
  have htop := hflat_len (List.finRange P.sig.length)
    (fun f => (suffixEnvList2 w P.sig[f].baseParams).flatMap fun ρ =>
      ((List.range (2 ^ fnEnvWidth w P.sig[f].fnParams)).map
        (natToBits (fnEnvWidth w P.sig[f].fnParams))).map
        (fun φW => (⟨f, ρ, φW⟩ : TblKey2 P.sig)))
    ((w.length + 2) ^ maxBaseArity P.sig *
      2 ^ (maxFnCount P.sig * (w.length + 2) ^ (maxFnArgArity P.sig + 1)))
    (fun f _ => hmid f)
  rw [List.length_finRange] at htop
  have hsig : P.sig.length ≤ 2 ^ P.sig.length := (Nat.lt_pow_self Nat.one_lt_two).le
  have hbase := pow_base_le_two_pow (maxBaseArity P.sig) w.length
  have hexp_mul : P.sig.length *
      ((w.length + 2) ^ maxBaseArity P.sig *
        2 ^ (maxFnCount P.sig * (w.length + 2) ^ (maxFnArgArity P.sig + 1))) ≤
      2 ^ (P.sig.length + maxBaseArity P.sig * (w.length + 2) +
        maxFnCount P.sig * (w.length + 2) ^ (maxFnArgArity P.sig + 1)) := by
    calc P.sig.length * ((w.length + 2) ^ maxBaseArity P.sig *
          2 ^ (maxFnCount P.sig * (w.length + 2) ^ (maxFnArgArity P.sig + 1)))
        ≤ 2 ^ P.sig.length * (2 ^ (maxBaseArity P.sig * (w.length + 2)) *
          2 ^ (maxFnCount P.sig * (w.length + 2) ^ (maxFnArgArity P.sig + 1))) :=
          Nat.mul_le_mul hsig (Nat.mul_le_mul_right _ hbase)
      _ = 2 ^ (P.sig.length + maxBaseArity P.sig * (w.length + 2) +
          maxFnCount P.sig * (w.length + 2) ^ (maxFnArgArity P.sig + 1)) := by
          rw [← Nat.pow_add, ← Nat.pow_add, Nat.add_assoc]
  have hn1 : 1 ≤ w.length + 2 := by omega
  have hpow_le : w.length + 2 ≤ (w.length + 2) ^ (maxFnArgArity P.sig + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero _) (w.length + 2)
  have hlin := lin_add2_le_pow (maxBaseArity P.sig + maxFnCount P.sig) P.sig.length
    (maxFnArgArity P.sig + 1) w.length
  have hexp_le : P.sig.length + maxBaseArity P.sig * (w.length + 2) +
      maxFnCount P.sig * (w.length + 2) ^ (maxFnArgArity P.sig + 1) ≤
      (w.length + 2) ^ progTableExponent P := by
    have hmul : maxBaseArity P.sig * (w.length + 2) ≤
        maxBaseArity P.sig * (w.length + 2) ^ (maxFnArgArity P.sig + 1) :=
      Nat.mul_le_mul_left _ hpow_le
    have hcomb : P.sig.length + maxBaseArity P.sig * (w.length + 2) +
        maxFnCount P.sig * (w.length + 2) ^ (maxFnArgArity P.sig + 1) ≤
        (maxBaseArity P.sig + maxFnCount P.sig) * (w.length + 2) ^ (maxFnArgArity P.sig + 1) +
          P.sig.length := by
      rw [Nat.add_mul]; omega
    have hpow_prog : (w.length + 2) ^ ((maxFnArgArity P.sig + 1) +
        (maxBaseArity P.sig + maxFnCount P.sig) + P.sig.length) ≤
        (w.length + 2) ^ progTableExponent P :=
      Nat.pow_le_pow_right hn1 (by dsimp only [progTableExponent]; omega)
    exact le_trans hcomb (le_trans hlin hpow_prog)
  exact le_trans htop (le_trans hexp_mul (Nat.pow_le_pow_right (by omega) hexp_le))

private theorem encCFEnv2_length_le {w : Word} :
    ∀ {Γ : List CFBaseTy} {ρ : CFEnv Γ},
      IsSuffixEnv w ρ → (encCFEnv2 ρ).length ≤ 4 * Γ.length * (w.length + 2)
  | [], .nil, _ => by simp [encCFEnv2]
  | .bool :: Γ, .cons b tl, hρ => by
      have ih := encCFEnv2_length_le (ρ := tl) hρ
      have hlen : (encCFEnv2 (CFEnv.cons (τ := .bool) b tl)).length =
          2 + (encCFEnv2 tl).length + 1 := by
        change (pairWord (encCFVal2 .bool b) (encCFEnv2 tl)).length = _
        rw [pairWord_length]
        simp [encCFVal2]
      have h4 : 4 * (Γ.length + 1) * (w.length + 2) =
          4 * Γ.length * (w.length + 2) + 4 * w.length + 8 := by ring
      simp only [List.length_cons]
      omega
  | .word :: Γ, .cons u tl, hρ => by
      have ih := encCFEnv2_length_le (ρ := tl) hρ.2
      rcases hρ.1 with ⟨j, _, hu⟩
      have hlu : u.length ≤ w.length := by rw [hu, List.length_drop]; omega
      have hlen : (encCFEnv2 (CFEnv.cons (τ := .word) u tl)).length =
          2 * u.length + (encCFEnv2 tl).length + 1 := by
        change (pairWord (encCFVal2 .word u) (encCFEnv2 tl)).length = _
        rw [pairWord_length]
        rfl
      have h4 : 4 * (Γ.length + 1) * (w.length + 2) =
          4 * Γ.length * (w.length + 2) + 4 * w.length + 8 := by ring
      simp only [List.length_cons]
      omega
termination_by Γ => Γ.length

private theorem encCFVal2_length_le {w : Word} :
    ∀ {τ : CFBaseTy} {v : τ.denote},
      IsSuffixVal w τ v → (encCFVal2 τ v).length ≤ w.length + 1
  | .bool, _, _ => by simp [encCFVal2]
  | .word, u, ⟨j, _, hu⟩ => by
      dsimp only [encCFVal2]
      rw [hu, List.length_drop]
      omega

/-- Polynomial exponent `D_ent` for table entry cap. -/
def entryCapExp (P : CF2Prog) : Nat := maxFnArgArity P.sig + 1

/-- Polynomial coefficient `C_ent` for table entry cap. -/
def entryCapCoeff (P : CF2Prog) : Nat :=
  10 * P.sig.length + 16 * maxBaseArity P.sig + 4 * maxFnCount P.sig + 20

private theorem entry_length_le_cap {P : CF2Prog} {w : Word} {e : TblEntry2 P.sig}
    (hval : ValidEntry2 P w e) :
    (encEntry2 e).length ≤ entryCapCoeff P * (w.length + 2) ^ entryCapExp P := by
  have hρ := encCFEnv2_length_le hval.1
  have hv := encCFVal2_length_le hval.2.2
  have hf := fnEnvWidth_le_exp P w e.fn
  have hb := baseParams_len_le_max P.sig e.fn
  have hn1 : 1 ≤ w.length + 2 := by omega
  have hpow : w.length + 2 ≤ (w.length + 2) ^ entryCapExp P :=
    Nat.le_self_pow (by dsimp only [entryCapExp]; omega) (w.length + 2)
  have h1 : 1 ≤ (w.length + 2) ^ entryCapExp P :=
    Nat.one_le_pow _ _ hn1
  have hmul1 : maxBaseArity P.sig * (w.length + 2) ≤
      maxBaseArity P.sig * (w.length + 2) ^ entryCapExp P :=
    Nat.mul_le_mul_left _ hpow
  have hρ2 : (encCFEnv2 e.args).length ≤ 4 * maxBaseArity P.sig * (w.length + 2) ^ entryCapExp P := by
    have hmul_b : P.sig[e.fn].baseParams.length * (w.length + 2) ≤
        maxBaseArity P.sig * (w.length + 2) := Nat.mul_le_mul_right _ hb
    nlinarith
  have hfn2 : e.fns.length ≤ maxFnCount P.sig * (w.length + 2) ^ entryCapExp P := by
    rw [hval.2.1]; exact hf
  have hfn_idx : e.fn.1 ≤ P.sig.length := le_of_lt e.fn.2
  dsimp only [encEntry2, encEntryKey2]
  rw [pairWord_length, pairWord_length, pairWord_length, List.length_replicate]
  dsimp only [entryCapCoeff]
  nlinarith

/-- Unary witness word of length `entryCapCoeff P * (w.length + 2) ^ entryCapExp P`. -/
def entryCapW (P : CF2Prog) (w : Word) : Word :=
  List.replicate (entryCapCoeff P * (w.length + 2) ^ entryCapExp P) true

/-- Closure of `CorePolyTimeFn` under `entryCapW P`. -/
theorem core_entryCapW_of (P : CF2Prog) {fw : Word → Word} (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun x => entryCapW P (fw x)) :=
  (core_unaryLenMul (core_const (List.replicate (entryCapCoeff P) true))
    (core_comp (core_polyBudget 1 (entryCapExp P)) (core_consBit_of hw true))).of_eq fun x => by
      simp [entryCapW, List.length_replicate, List.length_cons, Nat.add_assoc]

/-- Insert `(f, ρ, φW) ↦ evalCF2ExprList ...` into `tbl` if absent and terminating. -/
def tryInsert2 (P : CF2Prog) (w : Word) (f : Fin P.sig.length)
    (ρ : CFEnv P.sig[f].baseParams) (φW : Word) (tbl : Tbl2 P.sig) : Tbl2 P.sig :=
  match lookupTbl2 P.sig tbl f ρ φW with
  | some _ => tbl
  | none =>
      match evalCF2ExprList P w tbl (P.body f) ρ φW with
      | none => tbl
      | some v => ⟨f, ρ, φW, v⟩ :: tbl

/-- Word-level implementation of `tryInsert2` with entry-length guard `capW`. -/
def tryInsert2W (P : CF2Prog) (f : Fin P.sig.length)
    (w capW ρW φW tblW : Word) : Word :=
  let key := encEntryKey2 f ρW φW
  let cur := lookupTbl2W key tblW
  if !cur.isEmpty then tblW
  else
    let ev := evalCF2ExprW P (P.body f) w tblW ρW φW
    if ev.isEmpty then tblW
    else
      let ent := pairWord key (sndWord ev)
      if lenLeW ent capW then pairWord ent tblW else tblW

/-- Semantic agreement of `tryInsert2W` and `tryInsert2` on valid inputs. -/
theorem tryInsert2W_eq (P : CF2Prog) (w : Word) (f : Fin P.sig.length)
    (ρ : CFEnv P.sig[f].baseParams) (φW : Word) (tbl : Tbl2 P.sig)
    (hval : ValidTbl2 P w tbl) (hρ : IsSuffixEnv w ρ)
    (hφ : φW.length = fnEnvWidth w P.sig[f].fnParams) :
    tryInsert2W P f w (entryCapW P w) (encCFEnv2 ρ) φW (encTbl2 tbl) =
      encTbl2 (tryInsert2 P w f ρ φW tbl) := by
  dsimp only [tryInsert2W, tryInsert2]
  rw [lookupTbl2W_eq tbl f ρ φW]
  cases hlu : lookupTbl2 P.sig tbl f ρ φW with
  | some _ => simp [encCFOption2, pairWord_isEmpty_false2]
  | none =>
      simp only [encCFOption2, List.isEmpty_nil]
      rw [evalCF2ExprW_eq P w tbl hval (P.body f) ρ φW hρ]
      cases hev : evalCF2ExprList P w tbl (P.body f) ρ φW with
      | none => simp [encCFOption2]
      | some v =>
          have hv : IsSuffixVal w _ v := evalCF2ExprList_isSuffix P w tbl hval (P.body f) ρ φW hρ hev
          have hve : ValidEntry2 P w ⟨f, ρ, φW, v⟩ := ⟨hρ, hφ, hv⟩
          have hcap := entry_length_le_cap hve
          have hlen : lenLeW (pairWord (encEntryKey2 f (encCFEnv2 ρ) φW)
              (encCFVal2 P.sig[f].ret v)) (entryCapW P w) = true := by
            dsimp only [lenLeW]
            rw [decide_eq_true_eq]
            simpa [encEntry2, entryCapW] using hcap
          simp only [encCFOption2, pairWord_isEmpty_false2, Bool.false_eq_true, ↓reduceIte,
            sndWord_pairWord, encTbl2, encEntry2]
          rw [hlen]
          simp

/-- `tryInsert2W` is in `CorePolyTimeFn` and grows `tblW` additively by at most `2*|capW|+2`. -/
theorem core_tryInsert2W (P : CF2Prog) (f : Fin P.sig.length)
    {fw fcap fρ fφ ftbl : Word → Word}
    (hw : CorePolyTimeFn fw) (hcap : CorePolyTimeFn fcap)
    (hρ : CorePolyTimeFn fρ) (hφ : CorePolyTimeFn fφ) (htbl : CorePolyTimeFn ftbl) :
    CorePolyTimeFn (fun x => tryInsert2W P f (fw x) (fcap x) (fρ x) (fφ x) (ftbl x)) := by
  let keyF : Word → Word := fun x => encEntryKey2 f (fρ x) (fφ x)
  have hkey : CorePolyTimeFn keyF :=
    core_pair (core_const (List.replicate f.1 true)) (core_pair hρ hφ)
  have hcur := (core_comp core_lookupTbl2W (core_pair hkey htbl)).of_eq fun _ => by
    rw [fstWord_pairWord, sndWord_pairWord]
  have hev : CorePolyTimeFn (fun x =>
      evalCF2ExprW P (P.body f) (fw x) (ftbl x) (fρ x) (fφ x)) :=
    (core_comp (core_evalCF2ExprW P (P.body f))
      (core_pair hw (core_pair htbl (core_pair hρ hφ)))).of_eq fun _ => by
        simp only [fstWord_pairWord, sndWord_pairWord]
  let entF : Word → Word := fun x =>
    pairWord (keyF x) (sndWord (evalCF2ExprW P (P.body f) (fw x) (ftbl x) (fρ x) (fφ x)))
  have hent : CorePolyTimeFn entF := core_pair hkey (core_snd_of hev)
  have hlen := (core_comp core_lenLeW (core_pair hent hcap)).of_eq fun _ => by
    rw [fstWord_pairWord, sndWord_pairWord]
  exact (core_iteBool (core_isNil_of hcur)
    (core_iteBool (core_isNil_of hev) htbl
      (core_iteBool hlen (core_pair hent htbl) htbl))
    htbl).of_eq fun x => by
    dsimp only [tryInsert2W, keyF, entF]
    cases (lookupTbl2W (encEntryKey2 f (fρ x) (fφ x)) (ftbl x)).isEmpty <;>
      cases (evalCF2ExprW P (P.body f) (fw x) (ftbl x) (fρ x) (fφ x)).isEmpty <;> simp

private theorem tryInsert2W_len_le (P : CF2Prog) (f : Fin P.sig.length)
    (w capW ρW φW tblW : Word) :
    (tryInsert2W P f w capW ρW φW tblW).length ≤ tblW.length + 2 * capW.length + 2 := by
  dsimp only [tryInsert2W]
  split_ifs with h1 h2 h3
  · omega
  · omega
  · dsimp only [lenLeW] at h3
    have hle := of_decide_eq_true h3
    rw [pairWord_length]
    omega
  · omega

-- Single step of the inner order-1 closure enumeration (`Word` tuple state).
private def scanFnArgsStepL (P : CF2Prog) (w : Word) (f : Fin P.sig.length)
    (ρ : CFEnv P.sig[f].baseParams)
    (st : Word × Bool × Tbl2 P.sig) (_ : Bool) : Word × Bool × Tbl2 P.sig :=
  if !st.2.1 then st
  else
    let tbl' := tryInsert2 P w f ρ st.1 st.2.2
    (incBitsSpec st.1, !(st.1.all id), tbl')

/-- Scan all `2 ^ fnEnvWidth w P.sig[f].fnParams` closure tuples for `(f, ρ)` bounded by `pad`. -/
def scanFnArgsL (P : CF2Prog) (w pad : Word) (f : Fin P.sig.length)
    (ρ : CFEnv P.sig[f].baseParams) (tbl : Tbl2 P.sig) : Tbl2 P.sig :=
  (pad.foldl (scanFnArgsStepL P w f ρ)
    (List.replicate (fnEnvWidth w P.sig[f].fnParams) false, true, tbl)).2.2

private def scanFnArgsStepW (P : CF2Prog) (f : Fin P.sig.length)
    (w capW ρW : Word) (st : Word) : Word :=
  let rem := fstWord st
  let bits := fstWord (sndWord st)
  let active := fstWord (sndWord (sndWord st))
  let curTbl := sndWord (sndWord (sndWord st))
  if rem.isEmpty then st
  else if active.isEmpty then pairWord rem.tail (pairWord bits (pairWord [] curTbl))
  else
    let tbl' := tryInsert2W P f w capW ρW bits curTbl
    let active' := if (allTrueW bits).isEmpty then [true] else []
    pairWord rem.tail (pairWord (incBitsW bits) (pairWord active' tbl'))

/-- Word-level implementation of `scanFnArgsL`. -/
def scanFnArgsW (P : CF2Prog) (f : Fin P.sig.length)
    (w pad capW ρW tblW : Word) : Word :=
  sndWord (sndWord (sndWord (pad.foldl (fun st _ => scanFnArgsStepW P f w capW ρW st)
    (pairWord pad (pairWord (repFalseW (fnEnvWidthW w P.sig[f].fnParams))
      (pairWord [true] tblW))))))

private theorem validEntry2_tryInsert2 {P : CF2Prog} {w : Word} {f : Fin P.sig.length}
    {ρ : CFEnv P.sig[f].baseParams} {φW : Word} {tbl : Tbl2 P.sig}
    (hval : ValidTbl2 P w tbl) (hρ : IsSuffixEnv w ρ)
    (hφ : φW.length = fnEnvWidth w P.sig[f].fnParams) :
    ValidTbl2 P w (tryInsert2 P w f ρ φW tbl) := by
  dsimp only [tryInsert2]
  cases hlu : lookupTbl2 P.sig tbl f ρ φW with
  | some _ => exact hval
  | none =>
      cases hev : evalCF2ExprList P w tbl (P.body f) ρ φW with
      | none => exact hval
      | some v =>
          intro e he
          simp only [List.mem_cons] at he
          rcases he with rfl | he'
          · exact ⟨hρ, hφ, evalCF2ExprList_isSuffix P w tbl hval (P.body f) ρ φW hρ hev⟩
          · exact hval e he'

private theorem scanFnArgsW_eq (P : CF2Prog) (w pad : Word) (f : Fin P.sig.length)
    (ρ : CFEnv P.sig[f].baseParams) (tbl : Tbl2 P.sig)
    (hval : ValidTbl2 P w tbl) (hρ : IsSuffixEnv w ρ) :
    scanFnArgsW P f w pad (entryCapW P w) (encCFEnv2 ρ) (encTbl2 tbl) =
      encTbl2 (scanFnArgsL P w pad f ρ tbl) := by
  dsimp only [scanFnArgsW, scanFnArgsL]
  let L := fnEnvWidth w P.sig[f].fnParams
  suffices h : ∀ (ys rem : Word) (bits : Word) (active : Bool) (curTbl : Tbl2 P.sig),
      ys.length ≤ rem.length →
      bits.length = L →
      ValidTbl2 P w curTbl →
      sndWord (sndWord (sndWord (ys.foldl (fun st _ =>
          scanFnArgsStepW P f w (entryCapW P w) (encCFEnv2 ρ) st)
        (pairWord rem (pairWord bits (pairWord (if active then [true] else []) (encTbl2 curTbl))))))) =
        encTbl2 (ys.foldl (scanFnArgsStepL P w f ρ) (bits, active, curTbl)).2.2 by
    have h0 := h pad pad (List.replicate L false) true tbl le_rfl List.length_replicate hval
    simpa [repFalseW_eq, fnEnvWidthW_length, L] using h0
  intro ys
  induction ys with
  | nil =>
      intro rem bits active curTbl _ _ _
      simp [sndWord_pairWord]
  | cons b ys ih =>
      intro rem bits active curTbl hrem hbits hvc
      cases rem with
      | nil => simp at hrem
      | cons r rs =>
          cases active with
          | false =>
              have h1w : scanFnArgsStepW P f w (entryCapW P w) (encCFEnv2 ρ)
                  (pairWord (r :: rs) (pairWord bits (pairWord (if false then [true] else []) (encTbl2 curTbl)))) =
                  pairWord rs (pairWord bits (pairWord (if false then [true] else []) (encTbl2 curTbl))) := by
                simp [scanFnArgsStepW, fstWord_pairWord, sndWord_pairWord]
              have h1l : scanFnArgsStepL P w f ρ (bits, false, curTbl) b = (bits, false, curTbl) := by
                simp [scanFnArgsStepL]
              rw [List.foldl_cons, List.foldl_cons, h1w, h1l]
              exact ih rs bits false curTbl (by simpa using hrem) hbits hvc
          | true =>
              have h1w : scanFnArgsStepW P f w (entryCapW P w) (encCFEnv2 ρ)
                  (pairWord (r :: rs) (pairWord bits (pairWord (if true then [true] else []) (encTbl2 curTbl)))) =
                  pairWord rs (pairWord (incBitsSpec bits)
                    (pairWord (if !(bits.all id) then [true] else [])
                      (encTbl2 (tryInsert2 P w f ρ bits curTbl)))) := by
                dsimp only [scanFnArgsStepW]
                rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
                  fstWord_pairWord, sndWord_pairWord]
                simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, incBitsW_eq, allTrueW_eq]
                rw [tryInsert2W_eq P w f ρ bits curTbl hvc hρ hbits]
                cases bits.all id <;> simp
              have h1l : scanFnArgsStepL P w f ρ (bits, true, curTbl) b =
                  (incBitsSpec bits, !(bits.all id), tryInsert2 P w f ρ bits curTbl) := by
                simp [scanFnArgsStepL]
              rw [List.foldl_cons, List.foldl_cons, h1w, h1l]
              have hinc_len : (incBitsSpec bits).length = L := by
                rw [← incBitsW_eq, ← natToBits_bitsToNat bits, incBitsW_eq, incBitsSpec_natToBits,
                  natToBits_length, hbits]
              exact ih rs (incBitsSpec bits) (!(bits.all id)) (tryInsert2 P w f ρ bits curTbl)
                (by simpa using hrem) hinc_len (validEntry2_tryInsert2 hvc hρ hbits)

private theorem scanFnArgsW_add_bound (P : CF2Prog) (f : Fin P.sig.length)
    (w pad capW ρW tblW : Word) :
    (scanFnArgsW P f w pad capW ρW tblW).length ≤
      tblW.length + pad.length * (2 * capW.length + 2) := by
  dsimp only [scanFnArgsW]
  suffices h : ∀ (ys rem bits active curTbl : Word),
      (sndWord (sndWord (sndWord (ys.foldl (fun st _ => scanFnArgsStepW P f w capW ρW st)
        (pairWord rem (pairWord bits (pairWord active curTbl))))))).length ≤
        curTbl.length + ys.length * (2 * capW.length + 2) by
    exact h pad pad (repFalseW (fnEnvWidthW w P.sig[f].fnParams)) [true] tblW
  intro ys
  induction ys with
  | nil => intro _ _ _ curTbl; simp [sndWord_pairWord]
  | cons hd ys ih =>
      intro rem bits active curTbl
      rw [List.foldl_cons]
      have hstep : ∃ rem' bits' active' curTbl',
          scanFnArgsStepW P f w capW ρW
            (pairWord rem (pairWord bits (pairWord active curTbl))) =
            pairWord rem' (pairWord bits' (pairWord active' curTbl')) ∧
          curTbl'.length ≤ curTbl.length + (2 * capW.length + 2) := by
        dsimp only [scanFnArgsStepW]
        rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
          fstWord_pairWord, sndWord_pairWord]
        split_ifs
        · exact ⟨rem, bits, active, curTbl, rfl, by omega⟩
        · exact ⟨rem.tail, bits, [], curTbl, rfl, by omega⟩
        · exact ⟨_, _, _, _, rfl, tryInsert2W_len_le P f w capW ρW bits curTbl⟩
        · exact ⟨_, _, _, _, rfl, tryInsert2W_len_le P f w capW ρW bits curTbl⟩
      rcases hstep with ⟨rem', bits', active', curTbl', hst, hct⟩
      rw [hst]
      have h1 := ih rem' bits' active' curTbl'
      have hmul : (hd :: ys).length * (2 * capW.length + 2) =
          ys.length * (2 * capW.length + 2) + (2 * capW.length + 2) := by
        rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      rw [hmul]
      omega

/-- Closure of `CorePolyTimeFn` under `scanFnArgsW`. -/
theorem core_scanFnArgsW_of (P : CF2Prog) (f : Fin P.sig.length)
    {fw fpad fcap fρ ftbl : Word → Word}
    (hw : CorePolyTimeFn fw) (hpad : CorePolyTimeFn fpad) (hcap : CorePolyTimeFn fcap)
    (hρ : CorePolyTimeFn fρ) (htbl : CorePolyTimeFn ftbl) :
    CorePolyTimeFn (fun x => scanFnArgsW P f (fw x) (fpad x) (fcap x) (fρ x) (ftbl x)) := by
  let pack : Word → Word := fun x =>
    pairWord (fw x) (pairWord (fpad x) (pairWord (fcap x) (pairWord (fρ x) (ftbl x))))
  have hpack : CorePolyTimeFn pack :=
    core_pair hw (core_pair hpad (core_pair hcap (core_pair hρ htbl)))
  let Inv : Word → Word → Prop := fun p st =>
    ∃ rem bits active curTbl,
      st = pairWord rem (pairWord bits (pairWord active curTbl)) ∧
      rem.length ≤ (fstWord (sndWord p)).length ∧
      bits.length ≤ fnEnvWidth (fstWord p) P.sig[f].fnParams ∧
      active.length ≤ 1 ∧
      curTbl.length ≤ (sndWord (sndWord (sndWord (sndWord p)))).length +
        ((fstWord (sndWord p)).length - rem.length) *
          (2 * (fstWord (sndWord (sndWord p))).length + 2)
  let step : Bool → Word → Word → Word := fun _ st p =>
    scanFnArgsStepW P f (fstWord p) (fstWord (sndWord (sndWord p)))
      (fstWord (sndWord (sndWord (sndWord p)))) st
  have hstep : CorePolyTimeFn (fun q =>
      step ((fstWord q).headD false) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
    let stF : Word → Word := fun q => fstWord (sndWord q)
    let pF : Word → Word := fun q => sndWord (sndWord q)
    let remF : Word → Word := fun q => fstWord (stF q)
    let bitsF : Word → Word := fun q => fstWord (sndWord (stF q))
    let actF : Word → Word := fun q => fstWord (sndWord (sndWord (stF q)))
    let tblF : Word → Word := fun q => sndWord (sndWord (sndWord (stF q)))
    let wF : Word → Word := fun q => fstWord (pF q)
    let capF : Word → Word := fun q => fstWord (sndWord (sndWord (pF q)))
    let ρF : Word → Word := fun q => fstWord (sndWord (sndWord (sndWord (pF q))))
    have hst : CorePolyTimeFn stF := core_fst_of core_snd
    have hp : CorePolyTimeFn pF := core_snd_of core_snd
    have hrem := core_fst_of hst
    have hbits := core_fst_of (core_snd_of hst)
    have hact := core_fst_of (core_snd_of (core_snd_of hst))
    have htblF := core_snd_of (core_snd_of (core_snd_of hst))
    have hwF := core_fst_of hp
    have hcapF := core_fst_of (core_snd_of (core_snd_of hp))
    have hρF := core_fst_of (core_snd_of (core_snd_of (core_snd_of hp)))
    have hins := core_tryInsert2W P f hwF hcapF hρF hbits htblF
    have hact' := core_iteBool (core_isNil_of (core_allTrueW_of hbits)) (core_const [true])
      (core_const [])
    have hinc := core_incBitsW_of hbits
    have hbr := core_pair (core_tailW_of hrem) (core_pair hinc (core_pair hact' hins))
    have hskip := core_pair (core_tailW_of hrem)
      (core_pair hbits (core_pair (core_const []) htblF))
    exact (core_iteBool (core_isNil_of hrem) hst
      (core_iteBool (core_isNil_of hact) hskip hbr)).of_eq fun _ => rfl
  let Dscan := max (maxFnArgArity P.sig + 1) 2
  let Cscan := 32 + 4 * maxFnCount P.sig * 2 ^ Dscan + 16
  have hinit : CorePolyTimeFn (fun p =>
      pairWord (fstWord (sndWord p))
        (pairWord (repFalseW (fnEnvWidthW (fstWord p) P.sig[f].fnParams))
          (pairWord [true] (sndWord (sndWord (sndWord (sndWord p))))))) :=
    core_pair (core_fst_of core_snd)
      (core_pair (core_repFalseW_of (core_fnEnvWidthW_of core_fst P.sig[f].fnParams))
        (core_pair (core_const [true]) (core_snd_of (core_snd_of (core_snd_of core_snd)))))
  have hloop := core_loopBits_bounded (core_fst_of core_snd) hinit hstep Inv Cscan Dscan
    (fun p => ⟨fstWord (sndWord p), repFalseW (fnEnvWidthW (fstWord p) P.sig[f].fnParams),
      [true], sndWord (sndWord (sndWord (sndWord p))), rfl, le_rfl,
      by simp [repFalseW_eq, fnEnvWidthW_length], le_rfl, by simp⟩)
    (fun p _ st ⟨rem, bits, active, curTbl, hst, hrem, hbits, hact, htbl_bd⟩ => by
      subst hst
      have hw_le := fstWord_length_le p
      have hpad_le : (fstWord (sndWord p)).length ≤ p.length :=
        le_trans (fstWord_length_le _) (sndWord_length_le p)
      have hcap_le : (fstWord (sndWord (sndWord p))).length ≤ p.length :=
        le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _) (sndWord_length_le p))
      have htbl0_le : (sndWord (sndWord (sndWord (sndWord p)))).length ≤ p.length :=
        le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _)
          (le_trans (sndWord_length_le _) (sndWord_length_le p)))
      have hfnw : fnEnvWidth (fstWord p) P.sig[f].fnParams ≤
          maxFnCount P.sig * (p.length + 2) ^ (maxFnArgArity P.sig + 1) := by
        have h1 := fnEnvWidth_le_exp P (fstWord p) f
        have hpow2 : (fstWord p).length + 2 ≤ p.length + 2 := by omega
        exact le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpow2 _))
      have hp2 : (p.length + 2) ^ Dscan ≤ 2 ^ Dscan * (p.length + 1) ^ Dscan := by
        have h21 : p.length + 2 ≤ 2 * (p.length + 1) := by omega
        calc (p.length + 2) ^ Dscan ≤ (2 * (p.length + 1)) ^ Dscan := Nat.pow_le_pow_left h21 _
          _ = 2 ^ Dscan * (p.length + 1) ^ Dscan := Nat.mul_pow 2 _ _
      have hbd1 : fnEnvWidth (fstWord p) P.sig[f].fnParams ≤
          maxFnCount P.sig * 2 ^ Dscan * (p.length + 1) ^ Dscan := by
        have hpowD : (p.length + 2) ^ (maxFnArgArity P.sig + 1) ≤ (p.length + 2) ^ Dscan :=
          Nat.pow_le_pow_right (by omega) (le_max_left _ _)
        calc fnEnvWidth (fstWord p) P.sig[f].fnParams
            ≤ maxFnCount P.sig * (p.length + 2) ^ (maxFnArgArity P.sig + 1) := hfnw
          _ ≤ maxFnCount P.sig * (p.length + 2) ^ Dscan := Nat.mul_le_mul_left _ hpowD
          _ ≤ maxFnCount P.sig * (2 ^ Dscan * (p.length + 1) ^ Dscan) :=
              Nat.mul_le_mul_left _ hp2
          _ = maxFnCount P.sig * 2 ^ Dscan * (p.length + 1) ^ Dscan := by ring
      have hp_pow1 : 1 ≤ (p.length + 1) ^ Dscan := Nat.one_le_pow _ _ (by omega)
      have hp_lin : p.length + 1 ≤ (p.length + 1) ^ Dscan :=
        Nat.le_self_pow (by dsimp only [Dscan]; omega) _
      have hp_sq : (p.length + 1) ^ 2 ≤ (p.length + 1) ^ Dscan :=
        Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      have hmul_sub : ((fstWord (sndWord p)).length - rem.length) *
          (2 * (fstWord (sndWord (sndWord p))).length + 2) ≤ 4 * (p.length + 1) ^ Dscan := by
        have hm1 : (fstWord (sndWord p)).length - rem.length ≤ p.length + 1 := by omega
        have hm2 : 2 * (fstWord (sndWord (sndWord p))).length + 2 ≤ 4 * (p.length + 1) := by omega
        have hm3 := Nat.mul_le_mul hm1 hm2
        have h4 : (p.length + 1) * (4 * (p.length + 1)) = 4 * (p.length + 1) ^ 2 := by ring
        rw [h4] at hm3
        exact le_trans hm3 (Nat.mul_le_mul_left 4 hp_sq)
      have hbd_st : (pairWord rem (pairWord bits (pairWord active curTbl))).length ≤
          Cscan * (p.length + 1) ^ Dscan := by
        rw [pairWord_length, pairWord_length, pairWord_length]
        have hr1 : rem.length ≤ (p.length + 1) ^ Dscan := by omega
        have hb1 : bits.length ≤ maxFnCount P.sig * 2 ^ Dscan * (p.length + 1) ^ Dscan :=
          le_trans hbits hbd1
        have ha1 : active.length ≤ (p.length + 1) ^ Dscan := by omega
        have hc1 : curTbl.length ≤ 5 * (p.length + 1) ^ Dscan := by omega
        dsimp only [Cscan]
        nlinarith
      refine ⟨hbd_st, ?_⟩
      dsimp only [step, scanFnArgsStepW]
      rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        fstWord_pairWord, sndWord_pairWord]
      cases hre : rem.isEmpty with
      | true => exact ⟨rem, bits, active, curTbl, rfl, hrem, hbits, hact, htbl_bd⟩
      | false =>
          have hpos : 0 < rem.length :=
            (List.length_pos_iff_ne_nil).mpr (List.isEmpty_eq_false_iff.mp hre)
          cases hae : active.isEmpty with
          | true =>
              refine ⟨rem.tail, bits, [], curTbl, rfl, by simp; omega, hbits, by simp, ?_⟩
              have hsub : (fstWord (sndWord p)).length - rem.tail.length =
                  ((fstWord (sndWord p)).length - rem.length) + 1 := by
                simp only [List.length_tail]; omega
              rw [hsub, Nat.add_mul, Nat.one_mul]
              omega
          | false =>
              have hinc_spec_len : ∀ xs : Word, (incBitsSpec xs).length = xs.length := by
                intro xs
                induction xs with
                | nil => rfl
                | cons b xs ihx => cases b <;> simp [incBitsSpec, ihx]
              have hinc_len : (incBitsW bits).length ≤ fnEnvWidth (fstWord p) P.sig[f].fnParams := by
                rw [incBitsW_eq, hinc_spec_len]
                exact hbits
              have hins_len := tryInsert2W_len_le P f (fstWord p)
                (fstWord (sndWord (sndWord p))) (fstWord (sndWord (sndWord (sndWord p))))
                bits curTbl
              refine ⟨rem.tail, incBitsW bits, _, _, rfl, by simp; omega, hinc_len,
                by split_ifs <;> simp, ?_⟩
              have hsub : (fstWord (sndWord p)).length - rem.tail.length =
                  ((fstWord (sndWord p)).length - rem.length) + 1 := by
                simp only [List.length_tail]; omega
              rw [hsub, Nat.add_mul, Nat.one_mul]
              omega)
  exact (core_snd_of (core_snd_of (core_snd_of (core_comp hloop hpack)))).of_eq fun x => by
    dsimp only [scanFnArgsW, pack, step]
    simp only [fstWord_pairWord, sndWord_pairWord]

/-- Outer environment scan for top-level function `f` over `suffixEnvList2 w P.sig[f].baseParams`. -/
def scanFnEnvsL (P : CF2Prog) (w pad : Word) (f : Fin P.sig.length) (tbl : Tbl2 P.sig) :
    Tbl2 P.sig :=
  (suffixEnvList2 w P.sig[f].baseParams).foldl (fun t ρ => scanFnArgsL P w pad f ρ t) tbl

/-- Word-level implementation of `scanFnEnvsL`. -/
def scanFnEnvsW (P : CF2Prog) (f : Fin P.sig.length) (ctx tblW : Word) : Word :=
  let leafW : Word → Word → Word → Word := fun c ρW cur =>
    scanFnArgsW P f (fstWord c) (fstWord (sndWord c)) (sndWord (sndWord c)) ρW cur
  foldEnvsRunW fstWord P.sig[f].baseParams leafW ctx tblW

private theorem scanFnEnvsW_eq (P : CF2Prog) (w pad : Word) (f : Fin P.sig.length)
    (tbl : Tbl2 P.sig) (hval : ValidTbl2 P w tbl) :
    scanFnEnvsW P f (pairWord w (pairWord pad (entryCapW P w))) (encTbl2 tbl) =
      encTbl2 (scanFnEnvsL P w pad f tbl) := by
  dsimp only [scanFnEnvsW, scanFnEnvsL]
  exact foldEnvsW_eq fstWord w (fun t tw => ValidTbl2 P w t ∧ tw = encTbl2 t)
    P.sig[f].baseParams
    (fun ρ t => scanFnArgsL P w pad f ρ t)
    (fun c ρW cur => scanFnArgsW P f (fstWord c) (fstWord (sndWord c)) (sndWord (sndWord c)) ρW cur)
    (pairWord w (pairWord pad (entryCapW P w)))
    (fstWord_pairWord w _)
    (fun ρ t acc hρ ⟨hvt, hacc⟩ => by
      subst hacc
      have hvs : ValidTbl2 P w (scanFnArgsL P w pad f ρ t) := by
        dsimp only [scanFnArgsL]
        suffices h : ∀ (ys : Word) (bits : Word) (active : Bool) (curTbl : Tbl2 P.sig),
            bits.length = fnEnvWidth w P.sig[f].fnParams →
            ValidTbl2 P w curTbl →
            ValidTbl2 P w (ys.foldl (scanFnArgsStepL P w f ρ) (bits, active, curTbl)).2.2 from
          h pad _ true t List.length_replicate hvt
        intro ys
        induction ys with
        | nil => intro _ _ _ _ h; exact h
        | cons b ys ih =>
            intro bits active curTbl hbits hvc
            rw [List.foldl_cons]
            cases active with
            | false => simpa [scanFnArgsStepL] using ih bits false curTbl hbits hvc
            | true =>
                have hinc_len : (incBitsSpec bits).length = fnEnvWidth w P.sig[f].fnParams := by
                  rw [← incBitsW_eq, ← natToBits_bitsToNat bits, incBitsW_eq, incBitsSpec_natToBits,
                    natToBits_length, hbits]
                simpa [scanFnArgsStepL] using
                  ih (incBitsSpec bits) (!(bits.all id)) (tryInsert2 P w f ρ bits curTbl)
                    hinc_len (validEntry2_tryInsert2 hvc hρ hbits)
      refine ⟨hvs, ?_⟩
      rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
      exact scanFnArgsW_eq P w pad f ρ t hvt hρ)
    tbl (encTbl2 tbl) ⟨hval, rfl⟩ |>.2

private theorem scanFnEnvsW_spec (P : CF2Prog) (f : Fin P.sig.length) :
    CorePolyTimeFn (fun p => scanFnEnvsW P f (fstWord p) (sndWord p)) ∧
      ∃ C D : Nat, ∀ ctx tblW : Word,
        (scanFnEnvsW P f ctx tblW).length ≤ tblW.length + C * (ctx.length + 1) ^ D := by
  let leafW : Word → Word → Word → Word := fun c ρW cur =>
    scanFnArgsW P f (fstWord c) (fstWord (sndWord c)) (sndWord (sndWord c)) ρW cur
  let leafRevW : Word → Word → Word → Word := fun c pre cur =>
    leafW c (revPairsOnto P.sig[f].baseParams.length pre []) cur
  have hleaf : CorePolyTimeFn (fun q =>
      leafRevW (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    core_scanFnArgsW_of P f
      (core_fst_of core_fst)
      (core_fst_of (core_snd_of core_fst))
      (core_snd_of (core_snd_of core_fst))
      (core_revPairsOnto_of (core_fst_of core_snd) (core_const []) P.sig[f].baseParams.length)
      (core_snd_of core_snd)
  have hleafBd : ∀ ctx pre acc,
      (leafRevW ctx pre acc).length ≤ acc.length + 4 * (ctx.length + 1) ^ 2 := by
    intro ctx pre acc
    dsimp only [leafRevW, leafW]
    have hb := scanFnArgsW_add_bound P f (fstWord ctx) (fstWord (sndWord ctx))
      (sndWord (sndWord ctx)) (revPairsOnto P.sig[f].baseParams.length pre []) acc
    have hpad : (fstWord (sndWord ctx)).length ≤ ctx.length :=
      le_trans (fstWord_length_le _) (sndWord_length_le ctx)
    have hcap : (sndWord (sndWord ctx)).length ≤ ctx.length :=
      le_trans (sndWord_length_le _) (sndWord_length_le ctx)
    have hm := Nat.mul_le_mul hpad (by omega : 2 * (sndWord (sndWord ctx)).length + 2 ≤ 4 * (ctx.length + 1))
    have h4 : ctx.length * (4 * (ctx.length + 1)) ≤ 4 * (ctx.length + 1) ^ 2 := by
      have : ctx.length ≤ ctx.length + 1 := by omega
      calc ctx.length * (4 * (ctx.length + 1))
          ≤ (ctx.length + 1) * (4 * (ctx.length + 1)) := Nat.mul_le_mul_right _ this
        _ = 4 * (ctx.length + 1) ^ 2 := by ring
    omega
  have hfold := core_foldEnvsW_add fstWord core_fst fstWord_length_le leafRevW hleaf 4 2 hleafBd
    P.sig[f].baseParams
  rcases foldEnvsW_add_bound fstWord fstWord_length_le leafRevW 4 2 hleafBd P.sig[f].baseParams
    with ⟨Cg, Dg, hbd⟩
  refine ⟨(core_comp hfold (core_pair core_fst (core_pair (core_const []) core_snd))).of_eq
    fun _ => by
      dsimp only [scanFnEnvsW, foldEnvsRunW, leafRevW, leafW]
      rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord],
    Cg, Dg, fun ctx tblW => ?_⟩
  exact hbd ctx [] tblW

/-- Single bottom-up fixpoint pass across all top-level functions in `P.sig`. -/
def stepPass2L (P : CF2Prog) (w pad : Word) (tbl : Tbl2 P.sig) : Tbl2 P.sig :=
  (List.finRange P.sig.length).foldl (fun t f => scanFnEnvsL P w pad f t) tbl

/-- Word-level implementation of `stepPass2L`. -/
def stepPass2W (P : CF2Prog) (ctx tblW : Word) : Word :=
  (List.finRange P.sig.length).foldl (fun t f => scanFnEnvsW P f ctx t) tblW

private theorem validTbl2_scanFnEnvsL (P : CF2Prog) (w pad : Word) (f : Fin P.sig.length)
    (tbl : Tbl2 P.sig) (hval : ValidTbl2 P w tbl) :
    ValidTbl2 P w (scanFnEnvsL P w pad f tbl) := by
  dsimp only [scanFnEnvsL]
  suffices h : ∀ (ρs : List (CFEnv P.sig[f].baseParams)) (cur : Tbl2 P.sig),
      (∀ ρ ∈ ρs, IsSuffixEnv w ρ) → ValidTbl2 P w cur →
      ValidTbl2 P w (ρs.foldl (fun t ρ => scanFnArgsL P w pad f ρ t) cur) from
    h _ tbl (fun ρ hρ => (mem_suffixEnvList2_iff ρ).mp hρ) hval
  intro ρs
  induction ρs with
  | nil => intro _ _ h; exact h
  | cons ρ ρs ih =>
      intro cur hρs hvc
      rw [List.foldl_cons]
      apply ih _ (fun ρ' hρ' => hρs ρ' (List.mem_cons_of_mem ρ hρ'))
      dsimp only [scanFnArgsL]
      have hρ := hρs ρ (List.mem_cons_self ..)
      suffices hs : ∀ (ys : Word) (bits : Word) (active : Bool) (t : Tbl2 P.sig),
          bits.length = fnEnvWidth w P.sig[f].fnParams → ValidTbl2 P w t →
          ValidTbl2 P w (ys.foldl (scanFnArgsStepL P w f ρ) (bits, active, t)).2.2 from
        hs pad _ true cur List.length_replicate hvc
      intro ys
      induction ys with
      | nil => intro _ _ _ _ h; exact h
      | cons _ ys ihy =>
          intro bits active t hbits hvt
          rw [List.foldl_cons]
          cases active with
          | false => simpa [scanFnArgsStepL] using ihy bits false t hbits hvt
          | true =>
              have hinc : (incBitsSpec bits).length = fnEnvWidth w P.sig[f].fnParams := by
                rw [← incBitsW_eq, ← natToBits_bitsToNat bits, incBitsW_eq, incBitsSpec_natToBits,
                  natToBits_length, hbits]
              simpa [scanFnArgsStepL] using
                ihy (incBitsSpec bits) (!(bits.all id)) (tryInsert2 P w f ρ bits t)
                  hinc (validEntry2_tryInsert2 hvt hρ hbits)

private theorem validTbl2_stepPass2L (P : CF2Prog) (w pad : Word) (tbl : Tbl2 P.sig)
    (hval : ValidTbl2 P w tbl) : ValidTbl2 P w (stepPass2L P w pad tbl) := by
  dsimp only [stepPass2L]
  suffices h : ∀ (fs : List (Fin P.sig.length)) (cur : Tbl2 P.sig),
      ValidTbl2 P w cur → ValidTbl2 P w (fs.foldl (fun t f => scanFnEnvsL P w pad f t) cur) from
    h _ tbl hval
  intro fs
  induction fs with
  | nil => intro _ h; exact h
  | cons f fs ih =>
      intro cur hvc
      rw [List.foldl_cons]
      exact ih _ (validTbl2_scanFnEnvsL P w pad f cur hvc)

private theorem stepPass2W_eq (P : CF2Prog) (w pad : Word) (tbl : Tbl2 P.sig)
    (hval : ValidTbl2 P w tbl) :
    stepPass2W P (pairWord w (pairWord pad (entryCapW P w))) (encTbl2 tbl) =
      encTbl2 (stepPass2L P w pad tbl) := by
  dsimp only [stepPass2W, stepPass2L]
  suffices h : ∀ (fs : List (Fin P.sig.length)) (cur : Tbl2 P.sig),
      ValidTbl2 P w cur →
      fs.foldl (fun t f => scanFnEnvsW P f (pairWord w (pairWord pad (entryCapW P w))) t)
          (encTbl2 cur) =
        encTbl2 (fs.foldl (fun t f => scanFnEnvsL P w pad f t) cur) from
    h _ tbl hval
  intro fs
  induction fs with
  | nil => intro _ _; rfl
  | cons f fs ih =>
      intro cur hvc
      rw [List.foldl_cons, List.foldl_cons, scanFnEnvsW_eq P w pad f cur hvc]
      exact ih _ (validTbl2_scanFnEnvsL P w pad f cur hvc)

private theorem stepPass2W_spec (P : CF2Prog) :
    CorePolyTimeFn (fun p => stepPass2W P (fstWord p) (sndWord p)) ∧
      ∃ C D : Nat, ∀ ctx tblW : Word,
        (stepPass2W P ctx tblW).length ≤ tblW.length + C * (ctx.length + 1) ^ D := by
  dsimp only [stepPass2W]
  suffices h : ∀ fs : List (Fin P.sig.length),
      CorePolyTimeFn (fun p =>
        fs.foldl (fun t f => scanFnEnvsW P f (fstWord p) t) (sndWord p)) ∧
        ∃ C D : Nat, ∀ ctx tblW : Word,
          (fs.foldl (fun t f => scanFnEnvsW P f ctx t) tblW).length ≤
            tblW.length + C * (ctx.length + 1) ^ D from
    h (List.finRange P.sig.length)
  intro fs
  induction fs with
  | nil => exact ⟨core_snd, 0, 0, fun _ _ => by simp⟩
  | cons f fs ih =>
      rcases scanFnEnvsW_spec P f with ⟨hf, Cf, Df, hbf⟩
      rcases ih with ⟨hfs, Ctl, Dtl, hbtl⟩
      refine ⟨?_, Cf + Ctl, max Df Dtl, fun ctx tblW => ?_⟩
      · exact (core_comp hfs (core_pair core_fst hf)).of_eq fun _ => by
          rw [List.foldl_cons, fstWord_pairWord, sndWord_pairWord]
      · rw [List.foldl_cons]
        have h1 := hbf ctx tblW
        have h2 := hbtl ctx (scanFnEnvsW P f ctx tblW)
        have hpow1 : (ctx.length + 1) ^ Df ≤ (ctx.length + 1) ^ max Df Dtl :=
          Nat.pow_le_pow_right (by omega) (le_max_left _ _)
        have hpow2 : (ctx.length + 1) ^ Dtl ≤ (ctx.length + 1) ^ max Df Dtl :=
          Nat.pow_le_pow_right (by omega) (le_max_right _ _)
        have hm1 : Cf * (ctx.length + 1) ^ Df ≤ Cf * (ctx.length + 1) ^ max Df Dtl :=
          Nat.mul_le_mul_left _ hpow1
        have hm2 : Ctl * (ctx.length + 1) ^ Dtl ≤ Ctl * (ctx.length + 1) ^ max Df Dtl :=
          Nat.mul_le_mul_left _ hpow2
        rw [Nat.add_mul]
        omega

/-- Iterated bottom-up memoization table on `(w, pad)`. -/
def tblIter2L (P : CF2Prog) (w pad : Word) : Tbl2 P.sig :=
  pad.foldl (fun t _ => stepPass2L P w pad t) []

/-- Word-level implementation of `tblIter2L`. -/
def tblIter2W (P : CF2Prog) (w pad : Word) : Word :=
  let ctx := pairWord w (pairWord pad (entryCapW P w))
  sndWord (pad.foldl (fun st _ =>
    let rem := fstWord st
    let curTbl := sndWord st
    if rem.isEmpty then st else pairWord rem.tail (stepPass2W P ctx curTbl))
    (pairWord pad []))

private theorem tblIter2W_eq (P : CF2Prog) (w pad : Word) :
    tblIter2W P w pad = encTbl2 (tblIter2L P w pad) := by
  dsimp only [tblIter2W, tblIter2L]
  let ctx := pairWord w (pairWord pad (entryCapW P w))
  suffices h : ∀ (ys rem : Word) (cur : Tbl2 P.sig),
      ys.length ≤ rem.length → ValidTbl2 P w cur →
      sndWord (ys.foldl (fun st _ =>
        let r := fstWord st; let t := sndWord st
        if r.isEmpty then st else pairWord r.tail (stepPass2W P ctx t))
        (pairWord rem (encTbl2 cur))) =
        encTbl2 (ys.foldl (fun t _ => stepPass2L P w pad t) cur) from
    h pad pad [] le_rfl (fun _ he => by cases he)
  intro ys
  induction ys with
  | nil => intro _ _ _ _; simp [sndWord_pairWord]
  | cons _ ys ih =>
      intro rem cur hrem hvc
      cases rem with
      | nil => simp at hrem
      | cons r rs =>
          have h1 : (let r' := fstWord (pairWord (r :: rs) (encTbl2 cur));
              let t := sndWord (pairWord (r :: rs) (encTbl2 cur));
              if r'.isEmpty then pairWord (r :: rs) (encTbl2 cur)
              else pairWord r'.tail (stepPass2W P ctx t)) =
              pairWord rs (encTbl2 (stepPass2L P w pad cur)) := by
            simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            congr 1
            exact stepPass2W_eq P w pad cur hvc
          rw [List.foldl_cons, List.foldl_cons, h1]
          exact ih rs (stepPass2L P w pad cur) (by simpa using hrem)
            (validTbl2_stepPass2L P w pad cur hvc)

/-- `tblIter2W` is in `CorePolyTimeFn` as a function of `pairWord w pad`. -/
theorem core_tblIter2W (P : CF2Prog) :
    CorePolyTimeFn (fun z => tblIter2W P (fstWord z) (sndWord z)) := by
  rcases stepPass2W_spec P with ⟨hstepPass, Cp, Dp, hbPass⟩
  let ctxF : Word → Word := fun z =>
    pairWord (fstWord z) (pairWord (sndWord z) (entryCapW P (fstWord z)))
  have hctx : CorePolyTimeFn ctxF :=
    core_pair core_fst (core_pair core_snd (core_entryCapW_of P core_fst))
  let Inv : Word → Word → Prop := fun z st =>
    ∃ rem tblW, st = pairWord rem tblW ∧
      rem.length ≤ (sndWord z).length ∧
      tblW.length ≤ ((sndWord z).length - rem.length) * Cp * ((ctxF z).length + 1) ^ Dp
  let step : Bool → Word → Word → Word := fun _ st z =>
    let rem := fstWord st
    let curTbl := sndWord st
    if rem.isEmpty then st else pairWord rem.tail (stepPass2W P (ctxF z) curTbl)
  have hstep : CorePolyTimeFn (fun q =>
      step ((fstWord q).headD false) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
    have hrem := core_fst_of (core_fst_of core_snd)
    have htbl := core_snd_of (core_fst_of core_snd)
    have hnext := (core_comp hstepPass (core_pair (core_comp hctx (core_snd_of core_snd)) htbl)).of_eq
      fun _ => by rw [fstWord_pairWord, sndWord_pairWord]
    exact (core_iteBool (core_isNil_of hrem) (core_fst_of core_snd)
      (core_pair (core_tailW_of hrem) hnext)).of_eq fun _ => rfl
  have hctx_bound : ∃ Cc Dc : Nat, ∀ z : Word,
      (ctxF z).length + 1 ≤ Cc * (z.length + 1) ^ Dc := by
    let De := max (entryCapExp P) 1
    refine ⟨4 + entryCapCoeff P * 2 ^ De + 8, De, fun z => ?_⟩
    have hw := fstWord_length_le z
    have hp := sndWord_length_le z
    have hpow2 : (z.length + 2) ^ De ≤ 2 ^ De * (z.length + 1) ^ De := by
      have h21 : z.length + 2 ≤ 2 * (z.length + 1) := by omega
      calc (z.length + 2) ^ De ≤ (2 * (z.length + 1)) ^ De := Nat.pow_le_pow_left h21 _
        _ = 2 ^ De * (z.length + 1) ^ De := Nat.mul_pow 2 _ _
    have hcap_le : (entryCapW P (fstWord z)).length ≤
        entryCapCoeff P * 2 ^ De * (z.length + 1) ^ De := by
      simp only [entryCapW, List.length_replicate]
      have hpow_z : ((fstWord z).length + 2) ^ entryCapExp P ≤ (z.length + 2) ^ De :=
        le_trans (Nat.pow_le_pow_left (by omega) _)
          (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
      calc entryCapCoeff P * ((fstWord z).length + 2) ^ entryCapExp P
          ≤ entryCapCoeff P * (z.length + 2) ^ De := Nat.mul_le_mul_left _ hpow_z
        _ ≤ entryCapCoeff P * (2 ^ De * (z.length + 1) ^ De) := Nat.mul_le_mul_left _ hpow2
        _ = entryCapCoeff P * 2 ^ De * (z.length + 1) ^ De := by ring
    have h1 : 1 ≤ (z.length + 1) ^ De := Nat.one_le_pow _ _ (by omega)
    have hl1 : z.length + 1 ≤ (z.length + 1) ^ De :=
      Nat.le_self_pow (by dsimp only [De]; omega) _
    dsimp only [ctxF]
    rw [pairWord_length, pairWord_length]
    nlinarith
  rcases hctx_bound with ⟨Cc, Dc, hcc⟩
  let Dtot := max (Dc * Dp + 1) 1
  let Ctot := 4 + Cp * Cc ^ Dp + 4
  have hloop := core_loopBits_bounded core_snd (core_pair core_snd (core_const [])) hstep Inv
    Ctot Dtot
    (fun z => ⟨sndWord z, [], rfl, le_rfl, by simp⟩)
    (fun z _ st ⟨rem, tblW, hst, hrem, htbl⟩ => by
      subst hst
      have hs := sndWord_length_le z
      have hp1 : 1 ≤ (z.length + 1) ^ Dtot := Nat.one_le_pow _ _ (by omega)
      have hlin : z.length + 1 ≤ (z.length + 1) ^ Dtot :=
        Nat.le_self_pow (by dsimp only [Dtot]; omega) _
      have hsub_len : (sndWord z).length - rem.length ≤ z.length + 1 := by omega
      have hctx_p : ((ctxF z).length + 1) ^ Dp ≤ Cc ^ Dp * (z.length + 1) ^ (Dc * Dp) := by
        calc ((ctxF z).length + 1) ^ Dp
            ≤ (Cc * (z.length + 1) ^ Dc) ^ Dp := Nat.pow_le_pow_left (hcc z) _
          _ = Cc ^ Dp * ((z.length + 1) ^ Dc) ^ Dp := Nat.mul_pow _ _ _
          _ = Cc ^ Dp * (z.length + 1) ^ (Dc * Dp) := by rw [Nat.pow_mul]
      have hpow_tot : (z.length + 1) * ((ctxF z).length + 1) ^ Dp ≤
          Cc ^ Dp * (z.length + 1) ^ Dtot := by
        have h1 : (z.length + 1) * (Cc ^ Dp * (z.length + 1) ^ (Dc * Dp)) =
            Cc ^ Dp * (z.length + 1) ^ (Dc * Dp + 1) := by
          rw [Nat.pow_succ']; ring
        have h2 : (z.length + 1) ^ (Dc * Dp + 1) ≤ (z.length + 1) ^ Dtot :=
          Nat.pow_le_pow_right (by omega) (le_max_left _ _)
        calc (z.length + 1) * ((ctxF z).length + 1) ^ Dp
            ≤ (z.length + 1) * (Cc ^ Dp * (z.length + 1) ^ (Dc * Dp)) :=
              Nat.mul_le_mul_left _ hctx_p
          _ = Cc ^ Dp * (z.length + 1) ^ (Dc * Dp + 1) := h1
          _ ≤ Cc ^ Dp * (z.length + 1) ^ Dtot := Nat.mul_le_mul_left _ h2
      have hbd_st : (pairWord rem tblW).length ≤ Ctot * (z.length + 1) ^ Dtot := by
        rw [pairWord_length]
        have hr1 : rem.length ≤ (z.length + 1) ^ Dtot := by omega
        have ht1 : tblW.length ≤ Cp * Cc ^ Dp * (z.length + 1) ^ Dtot := by
          have hm1 : ((sndWord z).length - rem.length) * Cp * ((ctxF z).length + 1) ^ Dp ≤
              Cp * ((z.length + 1) * ((ctxF z).length + 1) ^ Dp) := by
            have := Nat.mul_le_mul_right (Cp * ((ctxF z).length + 1) ^ Dp) hsub_len
            linarith
          exact le_trans htbl (le_trans hm1 (by
            have := Nat.mul_le_mul_left Cp hpow_tot
            linarith))
        dsimp only [Ctot]
        nlinarith
      refine ⟨hbd_st, ?_⟩
      dsimp only [step]
      rw [fstWord_pairWord, sndWord_pairWord]
      cases hre : rem.isEmpty with
      | true => exact ⟨rem, tblW, rfl, hrem, htbl⟩
      | false =>
          have hpos : 0 < rem.length :=
            (List.length_pos_iff_ne_nil).mpr (List.isEmpty_eq_false_iff.mp hre)
          have hb := hbPass (ctxF z) tblW
          refine ⟨rem.tail, stepPass2W P (ctxF z) tblW, rfl, by simp; omega, ?_⟩
          have hsub : (sndWord z).length - rem.tail.length =
              ((sndWord z).length - rem.length) + 1 := by
            simp only [List.length_tail]; omega
          rw [hsub, Nat.add_mul, Nat.add_mul, Nat.one_mul]
          omega)
  exact (core_snd_of hloop).of_eq fun _ => rfl

/-! ## Section 4: Soundness, Fixpoint Convergence, Completeness, & `CF₂ ⊆ EXPTIME` -/

/-- Partial-function soundness of an order-1 bitstring table `bs` relative to closure `cl`:
every suffix-valid argument producing `some y` in `evalFn1Bits` terminates in `cl` with `y`. -/
def ClosureSound (P : CF2Prog) (w : Word) (fty : CF1Ty) (bs : Word)
    (cl : CF2Closure P.sig fty) : Prop :=
  bs.length = fnBitWidth w fty ∧
  ∀ (arg : CFEnv fty.args) (y : fty.ret.denote),
    IsSuffixEnv w arg →
    evalFn1Bits w fty bs arg = some y →
    match cl with
    | .mk body ρ_cap φ_cap =>
        ∃ fuel : Nat, evalCF2Expr P.body fuel body (cfEnvAppend arg ρ_cap) φ_cap = some y

/-- Componentwise `ClosureSound` across a flat order-1 environment encoding `bs`. -/
def ClosureEnvSound (P : CF2Prog) (w : Word) (Δ : List CF1Ty) (bs : Word)
    (φ : CF2ClosureEnv P.sig Δ) : Prop :=
  bs.length = fnEnvWidth w Δ ∧
  ∀ k : Fin Δ.length, ClosureSound P w Δ[k] (sliceFnRep w Δ bs k) (φ.get k)

/-- Soundness invariant on memoization table `tbl`: every entry is valid and terminates with the
same value for every sound realization `φ_real` of its order-1 bitstring environment. -/
def SoundTbl2 (P : CF2Prog) (w : Word) (tbl : Tbl2 P.sig) : Prop :=
  ValidTbl2 P w tbl ∧
  ∀ e ∈ tbl, ∀ φ_real : CF2ClosureEnv P.sig P.sig[e.fn].fnParams,
    ClosureEnvSound P w P.sig[e.fn].fnParams e.fns φ_real →
    ∃ fuel : Nat, evalCF2Expr P.body fuel (P.body e.fn) e.args φ_real = some e.val

private theorem lookupTbl2_sound {P : CF2Prog} {w : Word} {tbl : Tbl2 P.sig}
    (hsnd : SoundTbl2 P w tbl) {f : Fin P.sig.length} {ρ : CFEnv P.sig[f].baseParams}
    {φW : Word} {v : P.sig[f].ret.denote}
    (hlu : lookupTbl2 P.sig tbl f ρ φW = some v)
    (φ_real : CF2ClosureEnv P.sig P.sig[f].fnParams)
    (hφ : ClosureEnvSound P w P.sig[f].fnParams φW φ_real) :
    ∃ fuel : Nat, evalCF2Expr P.body fuel (P.body f) ρ φ_real = some v := by
  induction tbl with
  | nil => simp [lookupTbl2] at hlu
  | cons e tl ih =>
      dsimp only [lookupTbl2] at hlu
      split_ifs at hlu with hf hargs
      · subst hf
        rcases hargs with ⟨rfl, rfl⟩
        simp only [Option.some.injEq] at hlu
        subst hlu
        exact hsnd.2 e (List.mem_cons_self ..) φ_real hφ
      · exact ih ⟨fun x hx => hsnd.1 x (List.mem_cons_of_mem e hx),
          fun x hx => hsnd.2 x (List.mem_cons_of_mem e hx)⟩ hlu
      · exact ih ⟨fun x hx => hsnd.1 x (List.mem_cons_of_mem e hx),
          fun x hx => hsnd.2 x (List.mem_cons_of_mem e hx)⟩ hlu

private theorem closureEnvSound_append_cons {P : CF2Prog} {w : Word}
    {fty : CF1Ty} {Δ : List CF1Ty} {hd tl : Word}
    {cl : CF2Closure P.sig fty} {φ : CF2ClosureEnv P.sig Δ}
    (hhd : ClosureSound P w fty hd cl) (htl : ClosureEnvSound P w Δ tl φ) :
    ClosureEnvSound P w (fty :: Δ) (hd ++ tl) (.cons cl φ) := by
  refine ⟨?_, ?_⟩
  · simp [fnEnvWidth, List.length_append, hhd.1, htl.1]
  · intro ⟨k, hk⟩
    cases k with
    | zero =>
        change ClosureSound P w fty (sliceFnRep w (fty :: Δ) (hd ++ tl) ⟨0, hk⟩) cl
        rw [sliceFnRep_append_zero hhd.1]
        exact hhd
    | succ k' =>
        have hk' : k' < Δ.length := Nat.lt_of_succ_lt_succ hk
        change ClosureSound P w Δ[k']
          (sliceFnRep w (fty :: Δ) (hd ++ tl) ⟨k' + 1, hk⟩) (φ.get ⟨k', hk'⟩)
        rw [sliceFnRep_append_succ hhd.1 ⟨k', hk'⟩]
        exact htl.2 ⟨k', hk'⟩

private theorem evalFn1Bits_tabulateFn1_suffix (w : Word) (fty : CF1Ty)
    (g : CFEnv fty.args → Option fty.ret.denote)
    (hg : ∀ e, IsSuffixEnv w e → IsSuffixOptVal w fty.ret (g e))
    {target : CFEnv fty.args} (ht : IsSuffixEnv w target) :
    evalFn1Bits w fty (tabulateFn1 w fty g) target = g target := by
  let g' : CFEnv fty.args → Option fty.ret.denote :=
    fun e => if e ∈ suffixEnvList2 w fty.args then g e else none
  have htab : tabulateFn1 w fty g = tabulateFn1 w fty g' := by
    rw [tabulateFn1_eq_flatMap, tabulateFn1_eq_flatMap]
    refine List.flatMap_congr fun e he => ?_
    simp only [g', he, ↓reduceIte]
  have hg' : ∀ e, IsSuffixOptVal w fty.ret (g' e) := by
    intro e
    dsimp only [g']
    split_ifs with he
    · exact hg e ((mem_suffixEnvList2_iff e).mp he)
    · trivial
  rw [htab, evalFn1Bits_tabulateFn1 w fty g' hg' ht]
  simp only [g', (mem_suffixEnvList2_iff target).mpr ht, ↓reduceIte]

mutual
private theorem evalCF2ExprList_sound {P : CF2Prog} {w : Word} {tbl : Tbl2 P.sig}
    (hsnd : SoundTbl2 P w tbl) :
    ∀ {Γ : List CFBaseTy} {Δ : List CF1Ty} {τ : CFBaseTy}
      (e : CF2Expr P.sig Γ Δ τ) (ρ : CFEnv Γ) (φ_bs : Word)
      (φ_real : CF2ClosureEnv P.sig Δ) {v : τ.denote},
      IsSuffixEnv w ρ → ClosureEnvSound P w Δ φ_bs φ_real →
      evalCF2ExprList P w tbl e ρ φ_bs = some v →
      ∃ fuel : Nat, evalCF2Expr P.body fuel e ρ φ_real = some v
  | _, _, _, .nil, _, _, _, _, _, _, hev => by
      simp only [evalCF2ExprList, Option.some.injEq] at hev
      subst hev
      exact ⟨1, rfl⟩
  | _, _, _, .boolLit b, _, _, _, _, _, _, hev => by
      simp only [evalCF2ExprList, Option.some.injEq] at hev
      subst hev
      exact ⟨1, rfl⟩
  | _, _, _, .var i, ρ, _, _, _, _, _, hev => by
      simp only [evalCF2ExprList, Option.some.injEq] at hev
      subst hev
      exact ⟨1, rfl⟩
  | _, _, _, .hd e, ρ, φ_bs, φ_real, v, hρ, hφ, hev => by
      simp only [evalCF2ExprList, Option.map_eq_some_iff] at hev
      rcases hev with ⟨u, hu, rfl⟩
      rcases evalCF2ExprList_sound hsnd e ρ φ_bs φ_real hρ hφ hu with ⟨f, hf⟩
      exact ⟨f + 1, by simp [evalCF2Expr, hf]⟩
  | _, _, _, .tl e, ρ, φ_bs, φ_real, v, hρ, hφ, hev => by
      simp only [evalCF2ExprList, Option.map_eq_some_iff] at hev
      rcases hev with ⟨u, hu, rfl⟩
      rcases evalCF2ExprList_sound hsnd e ρ φ_bs φ_real hρ hφ hu with ⟨f, hf⟩
      exact ⟨f + 1, by simp [evalCF2Expr, hf]⟩
  | _, _, _, .isNil e, ρ, φ_bs, φ_real, v, hρ, hφ, hev => by
      simp only [evalCF2ExprList, Option.map_eq_some_iff] at hev
      rcases hev with ⟨u, hu, rfl⟩
      rcases evalCF2ExprList_sound hsnd e ρ φ_bs φ_real hρ hφ hu with ⟨f, hf⟩
      exact ⟨f + 1, by simp [evalCF2Expr, hf]⟩
  | _, _, _, .ite c t f, ρ, φ_bs, φ_real, v, hρ, hφ, hev => by
      simp only [evalCF2ExprList, Option.bind_eq_some_iff] at hev
      rcases hev with ⟨b, hbc, hbr⟩
      rcases evalCF2ExprList_sound hsnd c ρ φ_bs φ_real hρ hφ hbc with ⟨fc, hfc⟩
      cases b with
      | false =>
          rcases evalCF2ExprList_sound hsnd f ρ φ_bs φ_real hρ hφ (by simpa using hbr) with
            ⟨fb, hfb⟩
          refine ⟨max fc fb + 1, ?_⟩
          have hc' := evalCF2Expr_mono P.body c ρ φ_real (le_max_left fc fb) hfc
          have hb' := evalCF2Expr_mono P.body f ρ φ_real (le_max_right fc fb) hfb
          simp [evalCF2Expr, hc', hb']
      | true =>
          rcases evalCF2ExprList_sound hsnd t ρ φ_bs φ_real hρ hφ (by simpa using hbr) with
            ⟨fb, hfb⟩
          refine ⟨max fc fb + 1, ?_⟩
          have hc' := evalCF2Expr_mono P.body c ρ φ_real (le_max_left fc fb) hfc
          have hb' := evalCF2Expr_mono P.body t ρ φ_real (le_max_right fc fb) hfb
          simp [evalCF2Expr, hc', hb']
  | _, _, _, .call fn bargs fargs, ρ, φ_bs, φ_real, v, hρ, hφ, hev => by
      simp only [evalCF2ExprList, Option.bind_eq_some_iff] at hev
      rcases hev with ⟨bvals, hb, hlu⟩
      rcases evalCF2BaseArgsList_sound hsnd bargs ρ φ_bs φ_real hρ hφ hb with ⟨f1, hf1⟩
      have hφ' := evalCF2FnArgsBits_sound hsnd fargs ρ φ_bs φ_real hρ hφ
      rcases lookupTbl2_sound hsnd hlu (evalCF2FnArgs fargs ρ φ_real) hφ' with ⟨f2, hf2⟩
      refine ⟨max f1 f2 + 1, ?_⟩
      have hb' := evalCF2BaseArgs_mono P.body bargs ρ φ_real (le_max_left f1 f2) hf1
      have he' := evalCF2Expr_mono P.body (P.body fn) bvals (evalCF2FnArgs fargs ρ φ_real)
        (le_max_right f1 f2) hf2
      simp [evalCF2Expr, hb', he']
  | _, Δ, _, .applyFn k bargs, ρ, φ_bs, φ_real, v, hρ, hφ, hev => by
      simp only [evalCF2ExprList, Option.bind_eq_some_iff] at hev
      rcases hev with ⟨bvals, hb, happ⟩
      have hb_suf := evalCF2BaseArgsList_isSuffix P w tbl hsnd.1 bargs ρ φ_bs hρ hb
      rcases evalCF2BaseArgsList_sound hsnd bargs ρ φ_bs φ_real hρ hφ hb with ⟨f1, hf1⟩
      have hk := (hφ.2 k).2 bvals v hb_suf happ
      cases hcl : φ_real.get k with
      | mk body ρ_cap φ_cap =>
          rw [hcl] at hk
          rcases hk with ⟨f2, hf2⟩
          refine ⟨max f1 f2 + 1, ?_⟩
          have hb' := evalCF2BaseArgs_mono P.body bargs ρ φ_real (le_max_left f1 f2) hf1
          have he' := evalCF2Expr_mono P.body body (cfEnvAppend bvals ρ_cap) φ_cap
            (le_max_right f1 f2) hf2
          simp [evalCF2Expr, hb', hcl, he']

private theorem evalCF2BaseArgsList_sound {P : CF2Prog} {w : Word} {tbl : Tbl2 P.sig}
    (hsnd : SoundTbl2 P w tbl) :
    ∀ {Γ Ξ : List CFBaseTy} {Δ : List CF1Ty}
      (bargs : CF2BaseArgs P.sig Γ Δ Ξ) (ρ : CFEnv Γ) (φ_bs : Word)
      (φ_real : CF2ClosureEnv P.sig Δ) {vs : CFEnv Ξ},
      IsSuffixEnv w ρ → ClosureEnvSound P w Δ φ_bs φ_real →
      evalCF2BaseArgsList P w tbl bargs ρ φ_bs = some vs →
      ∃ fuel : Nat, evalCF2BaseArgs P.body fuel bargs ρ φ_real = some vs
  | _, _, _, .nil, _, _, _, _, _, _, hev => by
      simp only [evalCF2BaseArgsList, Option.some.injEq] at hev
      subst hev
      exact ⟨1, rfl⟩
  | _, _, _, .cons e tl, ρ, φ_bs, φ_real, vs, hρ, hφ, hev => by
      simp only [evalCF2BaseArgsList, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hev
      rcases hev with ⟨v, hv, bs, hbs, rfl⟩
      rcases evalCF2ExprList_sound hsnd e ρ φ_bs φ_real hρ hφ hv with ⟨f1, hf1⟩
      rcases evalCF2BaseArgsList_sound hsnd tl ρ φ_bs φ_real hρ hφ hbs with ⟨f2, hf2⟩
      refine ⟨max f1 f2 + 1, ?_⟩
      have he' := evalCF2Expr_mono P.body e ρ φ_real (le_max_left f1 f2) hf1
      have htl' := evalCF2BaseArgs_mono P.body tl ρ φ_real (le_max_right f1 f2) hf2
      simp [evalCF2BaseArgs, he', htl']

private theorem evalCF2FnArgsBits_sound {P : CF2Prog} {w : Word} {tbl : Tbl2 P.sig}
    (hsnd : SoundTbl2 P w tbl) :
    ∀ {Γ : List CFBaseTy} {Δ Φ : List CF1Ty}
      (fargs : CF2FnArgs P.sig Γ Δ Φ) (ρ : CFEnv Γ) (φ_bs : Word)
      (φ_real : CF2ClosureEnv P.sig Δ),
      IsSuffixEnv w ρ → ClosureEnvSound P w Δ φ_bs φ_real →
      ClosureEnvSound P w Φ (evalCF2FnArgsBits P w tbl fargs ρ φ_bs) (evalCF2FnArgs fargs ρ φ_real)
  | _, _, _, .nil, _, _, _, _, _ => ⟨rfl, fun k => Fin.elim0 k⟩
  | _, _, _, .passVar k tl, ρ, φ_bs, φ_real, hρ, hφ => by
      dsimp only [evalCF2FnArgsBits, evalCF2FnArgs]
      exact closureEnvSound_append_cons (hφ.2 k)
        (evalCF2FnArgsBits_sound hsnd tl ρ φ_bs φ_real hρ hφ)
  | _, _, _, .lam (fty := fty) body tl, ρ, φ_bs, φ_real, hρ, hφ => by
      dsimp only [evalCF2FnArgsBits, evalCF2FnArgs]
      refine closureEnvSound_append_cons ?_ (evalCF2FnArgsBits_sound hsnd tl ρ φ_bs φ_real hρ hφ)
      refine ⟨tabulateFn1_length w fty _, fun arg y harg hev => ?_⟩
      have hg_lam : ∀ a : CFEnv fty.args, IsSuffixEnv w a →
          IsSuffixOptVal w fty.ret (evalCF2ExprList P w tbl body (cfEnvAppend a ρ) φ_bs) := by
        intro a ha
        cases he : evalCF2ExprList P w tbl body (cfEnvAppend a ρ) φ_bs with
        | none => trivial
        | some r =>
            exact evalCF2ExprList_isSuffix P w tbl hsnd.1 body (cfEnvAppend a ρ) φ_bs
              (isSuffixEnv_append ha hρ) he
      rw [evalFn1Bits_tabulateFn1_suffix w fty _ hg_lam harg] at hev
      dsimp only
      exact evalCF2ExprList_sound hsnd body (cfEnvAppend arg ρ) φ_bs φ_real
        (isSuffixEnv_append harg hρ) hφ hev
end

private theorem soundTbl2_tryInsert2 {P : CF2Prog} {w : Word} {f : Fin P.sig.length}
    {ρ : CFEnv P.sig[f].baseParams} {φW : Word} {tbl : Tbl2 P.sig}
    (hsnd : SoundTbl2 P w tbl) (hρ : IsSuffixEnv w ρ)
    (hφ : φW.length = fnEnvWidth w P.sig[f].fnParams) :
    SoundTbl2 P w (tryInsert2 P w f ρ φW tbl) := by
  refine ⟨validEntry2_tryInsert2 hsnd.1 hρ hφ, ?_⟩
  dsimp only [tryInsert2]
  cases hlu : lookupTbl2 P.sig tbl f ρ φW with
  | some _ => exact hsnd.2
  | none =>
      cases hev : evalCF2ExprList P w tbl (P.body f) ρ φW with
      | none => exact hsnd.2
      | some v =>
          intro e he φ_real hφ_real
          simp only [List.mem_cons] at he
          rcases he with rfl | he'
          · exact evalCF2ExprList_sound hsnd (P.body f) ρ φW φ_real hρ hφ_real hev
          · exact hsnd.2 e he' φ_real hφ_real

private theorem soundTbl2_tblIter2L (P : CF2Prog) (w pad : Word) :
    SoundTbl2 P w (tblIter2L P w pad) := by
  have hscan : ∀ {f : Fin P.sig.length} {ρ : CFEnv P.sig[f].baseParams} {t : Tbl2 P.sig},
      SoundTbl2 P w t → IsSuffixEnv w ρ → SoundTbl2 P w (scanFnArgsL P w pad f ρ t) := by
    intro f ρ t hsnd hρ
    dsimp only [scanFnArgsL]
    suffices h : ∀ (ys bits : Word) (active : Bool) (cur : Tbl2 P.sig),
        bits.length = fnEnvWidth w P.sig[f].fnParams → SoundTbl2 P w cur →
        SoundTbl2 P w (ys.foldl (scanFnArgsStepL P w f ρ) (bits, active, cur)).2.2 from
      h pad _ true t List.length_replicate hsnd
    intro ys
    induction ys with
    | nil => intro _ _ _ _ h; exact h
    | cons _ ys ih =>
        intro bits active cur hbits hcur
        rw [List.foldl_cons]
        cases active with
        | false => simpa [scanFnArgsStepL] using ih bits false cur hbits hcur
        | true =>
            have hinc : (incBitsSpec bits).length = fnEnvWidth w P.sig[f].fnParams := by
              have hlen : ∀ xs : Word, (incBitsSpec xs).length = xs.length := fun xs => by
                induction xs with | nil => rfl | cons b xs i => cases b <;> simp [incBitsSpec, i]
              rw [hlen, hbits]
            simpa [scanFnArgsStepL] using
              ih (incBitsSpec bits) (!(bits.all id)) (tryInsert2 P w f ρ bits cur)
                hinc (soundTbl2_tryInsert2 hcur hρ hbits)
  have henvs : ∀ {f : Fin P.sig.length} {t : Tbl2 P.sig},
      SoundTbl2 P w t → SoundTbl2 P w (scanFnEnvsL P w pad f t) := by
    intro f t hsnd
    dsimp only [scanFnEnvsL]
    suffices h : ∀ (ρs : List (CFEnv P.sig[f].baseParams)) (cur : Tbl2 P.sig),
        (∀ ρ ∈ ρs, IsSuffixEnv w ρ) → SoundTbl2 P w cur →
        SoundTbl2 P w (ρs.foldl (fun t' ρ => scanFnArgsL P w pad f ρ t') cur) from
      h _ t (fun ρ hρ => (mem_suffixEnvList2_iff ρ).mp hρ) hsnd
    intro ρs
    induction ρs with
    | nil => intro _ _ h; exact h
    | cons ρ ρs ih =>
        intro cur hρs hcur
        rw [List.foldl_cons]
        exact ih _ (fun ρ' hρ' => hρs ρ' (List.mem_cons_of_mem ρ hρ'))
          (hscan hcur (hρs ρ (List.mem_cons_self ..)))
  have hpass : ∀ {t : Tbl2 P.sig}, SoundTbl2 P w t → SoundTbl2 P w (stepPass2L P w pad t) := by
    intro t hsnd
    dsimp only [stepPass2L]
    suffices h : ∀ (fs : List (Fin P.sig.length)) (cur : Tbl2 P.sig),
        SoundTbl2 P w cur → SoundTbl2 P w (fs.foldl (fun t' f => scanFnEnvsL P w pad f t') cur) from
      h _ t hsnd
    intro fs
    induction fs with
    | nil => intro _ h; exact h
    | cons _ fs ih => intro cur hcur; rw [List.foldl_cons]; exact ih _ (henvs hcur)
  dsimp only [tblIter2L]
  suffices h : ∀ (ys : Word) (cur : Tbl2 P.sig),
      SoundTbl2 P w cur → SoundTbl2 P w (ys.foldl (fun t _ => stepPass2L P w pad t) cur) from
    h pad [] ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  intro ys
  induction ys with
  | nil => intro _ h; exact h
  | cons _ ys ih => intro cur hcur; rw [List.foldl_cons]; exact ih _ (hpass hcur)

/-- Fixpoint condition on a `Tbl2 P.sig`: every suffix- and width-valid tuple whose body
terminates under `tbl` is already cached in `tbl`. -/
def Fixpoint2 (P : CF2Prog) (w : Word) (tbl : Tbl2 P.sig) : Prop :=
  ∀ (f : Fin P.sig.length) (ρ : CFEnv P.sig[f].baseParams) (φW : Word)
    (v : P.sig[f].ret.denote),
    IsSuffixEnv w ρ → φW.length = fnEnvWidth w P.sig[f].fnParams →
    evalCF2ExprList P w tbl (P.body f) ρ φW = some v →
    (lookupTbl2 P.sig tbl f ρ φW).isSome = true

private theorem tryInsert2_len_ge {P : CF2Prog} {w : Word} {f : Fin P.sig.length}
    {ρ : CFEnv P.sig[f].baseParams} {φW : Word} {tbl : Tbl2 P.sig} :
    tbl.length ≤ (tryInsert2 P w f ρ φW tbl).length := by
  dsimp only [tryInsert2]
  cases lookupTbl2 P.sig tbl f ρ φW with
  | some _ => exact le_rfl
  | none =>
      cases evalCF2ExprList P w tbl (P.body f) ρ φW with
      | none => exact le_rfl
      | some _ => simp

private theorem tryInsert2_nodup {P : CF2Prog} {w : Word} {f : Fin P.sig.length}
    {ρ : CFEnv P.sig[f].baseParams} {φW : Word} {tbl : Tbl2 P.sig}
    (hnd : (tbl.map TblEntry2.toKey).Nodup) :
    ((tryInsert2 P w f ρ φW tbl).map TblEntry2.toKey).Nodup := by
  dsimp only [tryInsert2]
  cases hlu : lookupTbl2 P.sig tbl f ρ φW with
  | some _ => exact hnd
  | none =>
      cases evalCF2ExprList P w tbl (P.body f) ρ φW with
      | none => exact hnd
      | some v =>
          rw [List.map_cons, List.nodup_cons]
          exact ⟨not_mem_toKey_of_lookup_none hlu, hnd⟩

private theorem scanFnArgsL_props (P : CF2Prog) (w pad : Word) (f : Fin P.sig.length)
    (ρ : CFEnv P.sig[f].baseParams) :
    ∀ (tbl : Tbl2 P.sig),
      tbl.length ≤ (scanFnArgsL P w pad f ρ tbl).length ∧
      ((tbl.map TblEntry2.toKey).Nodup →
        ((scanFnArgsL P w pad f ρ tbl).map TblEntry2.toKey).Nodup) := by
  intro tbl
  dsimp only [scanFnArgsL]
  suffices h : ∀ (ys bits : Word) (active : Bool) (cur : Tbl2 P.sig),
      cur.length ≤ (ys.foldl (scanFnArgsStepL P w f ρ) (bits, active, cur)).2.2.length ∧
      ((cur.map TblEntry2.toKey).Nodup →
        ((ys.foldl (scanFnArgsStepL P w f ρ) (bits, active, cur)).2.2.map TblEntry2.toKey).Nodup) from
    h pad _ true tbl
  intro ys
  induction ys with
  | nil => intro _ _ _ ; exact ⟨le_rfl, fun h => h⟩
  | cons _ ys ih =>
      intro bits active cur
      rw [List.foldl_cons]
      cases active with
      | false => simpa [scanFnArgsStepL] using ih bits false cur
      | true =>
          have ih' := ih (incBitsSpec bits) (!(bits.all id)) (tryInsert2 P w f ρ bits cur)
          have hle : cur.length ≤ (tryInsert2 P w f ρ bits cur).length := by
            dsimp only [tryInsert2]
            cases lookupTbl2 P.sig cur f ρ bits with
            | some _ => exact le_rfl
            | none => cases evalCF2ExprList P w cur (P.body f) ρ bits <;> simp
          exact ⟨le_trans hle ih'.1, fun hnd => ih'.2 (tryInsert2_nodup hnd)⟩

private theorem scanFnEnvsL_props (P : CF2Prog) (w pad : Word) (f : Fin P.sig.length) :
    ∀ (tbl : Tbl2 P.sig),
      tbl.length ≤ (scanFnEnvsL P w pad f tbl).length ∧
      ((tbl.map TblEntry2.toKey).Nodup →
        ((scanFnEnvsL P w pad f tbl).map TblEntry2.toKey).Nodup) := by
  intro tbl
  dsimp only [scanFnEnvsL]
  suffices h : ∀ (ρs : List (CFEnv P.sig[f].baseParams)) (cur : Tbl2 P.sig),
      cur.length ≤ (ρs.foldl (fun t ρ => scanFnArgsL P w pad f ρ t) cur).length ∧
      ((cur.map TblEntry2.toKey).Nodup →
        ((ρs.foldl (fun t ρ => scanFnArgsL P w pad f ρ t) cur).map TblEntry2.toKey).Nodup) from
    h _ tbl
  intro ρs
  induction ρs with
  | nil => intro _; exact ⟨le_rfl, fun h => h⟩
  | cons ρ ρs ih =>
      intro cur
      rw [List.foldl_cons]
      have h1 := scanFnArgsL_props P w pad f ρ cur
      have h2 := ih (scanFnArgsL P w pad f ρ cur)
      exact ⟨le_trans h1.1 h2.1, fun hnd => h2.2 (h1.2 hnd)⟩

private theorem stepPass2L_props (P : CF2Prog) (w pad : Word) (tbl : Tbl2 P.sig) :
    tbl.length ≤ (stepPass2L P w pad tbl).length ∧
    ((tbl.map TblEntry2.toKey).Nodup →
      ((stepPass2L P w pad tbl).map TblEntry2.toKey).Nodup) := by
  dsimp only [stepPass2L]
  suffices h : ∀ (fs : List (Fin P.sig.length)) (cur : Tbl2 P.sig),
      cur.length ≤ (fs.foldl (fun t f => scanFnEnvsL P w pad f t) cur).length ∧
      ((cur.map TblEntry2.toKey).Nodup →
        ((fs.foldl (fun t f => scanFnEnvsL P w pad f t) cur).map TblEntry2.toKey).Nodup) from
    h _ tbl
  intro fs
  induction fs with
  | nil => intro _; exact ⟨le_rfl, fun h => h⟩
  | cons f fs ih =>
      intro cur
      rw [List.foldl_cons]
      have h1 := scanFnEnvsL_props P w pad f cur
      have h2 := ih (scanFnEnvsL P w pad f cur)
      exact ⟨le_trans h1.1 h2.1, fun hnd => h2.2 (h1.2 hnd)⟩

private theorem foldl_len_mono {α β : Type} (len : α → Nat) (step : α → β → α)
    (hmono : ∀ a b, len a ≤ len (step a b)) :
    ∀ (bs : List β) (init : α), len init ≤ len (bs.foldl step init)
  | [], _ => le_rfl
  | x :: xs, init => by
      rw [List.foldl_cons]
      exact le_trans (hmono init x) (foldl_len_mono len step hmono xs (step init x))

private theorem foldl_len_eq_all {α β : Type} (len : α → Nat) (step : α → β → α)
    (hmono : ∀ a b, len a ≤ len (step a b))
    (hid : ∀ a b, len (step a b) = len a → step a b = a) :
    ∀ (bs : List β) (init : α),
      len (bs.foldl step init) = len init →
      ∀ b ∈ bs, step init b = init
  | [], _, _, _, hb => by cases hb
  | x :: xs, init, heq, b, hb => by
      have h1 : len init ≤ len (step init x) := hmono init x
      have h2 : len (step init x) ≤ len (xs.foldl step (step init x)) :=
        foldl_len_mono len step hmono xs (step init x)
      rw [List.foldl_cons] at heq
      have hlen_x : len (step init x) = len init := by omega
      have hstep_x : step init x = init := hid init x hlen_x
      rw [hstep_x] at heq
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb'
      · exact hstep_x
      · exact foldl_len_eq_all len step hmono hid xs init heq b hb'

private theorem tryInsert2_len_eq_imp (P : CF2Prog) (w : Word) (f : Fin P.sig.length)
    (ρ : CFEnv P.sig[f].baseParams) (φW : Word) (tbl : Tbl2 P.sig) :
    (tryInsert2 P w f ρ φW tbl).length = tbl.length →
    tryInsert2 P w f ρ φW tbl = tbl := by
  intro heq
  dsimp only [tryInsert2] at heq ⊢
  cases hlu : lookupTbl2 P.sig tbl f ρ φW with
  | some _ => rfl
  | none =>
      cases hev : evalCF2ExprList P w tbl (P.body f) ρ φW with
      | none => rfl
      | some _ =>
          rw [hlu, hev] at heq
          simp at heq

private theorem scanFnArgsL_fixpoint_of_len_eq (P : CF2Prog) (w pad : Word)
    (f : Fin P.sig.length) (ρ : CFEnv P.sig[f].baseParams) (tbl : Tbl2 P.sig)
    (hpad : 2 ^ fnEnvWidth w P.sig[f].fnParams ≤ pad.length)
    (heq : (scanFnArgsL P w pad f ρ tbl).length = tbl.length) :
    ∀ φW : Word, φW.length = fnEnvWidth w P.sig[f].fnParams →
      tryInsert2 P w f ρ φW tbl = tbl := by
  let L := fnEnvWidth w P.sig[f].fnParams
  have hmono_step : ∀ (st : Word × Bool × Tbl2 P.sig) (b : Bool),
      st.2.2.length ≤ (scanFnArgsStepL P w f ρ st b).2.2.length := by
    intro st b
    dsimp only [scanFnArgsStepL]
    split_ifs
    · exact le_rfl
    · exact tryInsert2_len_ge
  have hvisit : ∀ (ys : Word) (t : Nat) (cur : Tbl2 P.sig),
      t < 2 ^ L →
      (ys.foldl (scanFnArgsStepL P w f ρ) (natToBits L t, true, cur)).2.2.length = cur.length →
      ∀ k : Nat, k < ys.length → t + k < 2 ^ L →
        tryInsert2 P w f ρ (natToBits L (t + k)) cur = cur := by
    intro ys
    induction ys with
    | nil => intro _ _ _ _ _ hk _; simp at hk
    | cons b ys ih =>
        intro t cur ht hlen k hk htk
        have hstep_le : cur.length ≤ (tryInsert2 P w f ρ (natToBits L t) cur).length :=
          tryInsert2_len_ge
        have htail_le : (tryInsert2 P w f ρ (natToBits L t) cur).length ≤
            (ys.foldl (scanFnArgsStepL P w f ρ)
              (natToBits L (t + 1), decide (t + 1 < 2 ^ L),
                tryInsert2 P w f ρ (natToBits L t) cur)).2.2.length := by
          simpa using foldl_len_mono (fun st : Word × Bool × Tbl2 P.sig => st.2.2.length)
            (scanFnArgsStepL P w f ρ) hmono_step ys
            (natToBits L (t + 1), decide (t + 1 < 2 ^ L),
              tryInsert2 P w f ρ (natToBits L t) cur)
        rw [List.foldl_cons] at hlen
        have h1 : scanFnArgsStepL P w f ρ (natToBits L t, true, cur) b =
            (natToBits L (t + 1), decide (t + 1 < 2 ^ L), tryInsert2 P w f ρ (natToBits L t) cur) := by
          dsimp only [scanFnArgsStepL]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, incBitsSpec_natToBits,
            natToBits_all_eq, Prod.mk.injEq, true_and]
          rw [Nat.mod_eq_of_lt ht]
          by_cases hlast : t = 2 ^ L - 1 <;> simp [hlast] <;> omega
        rw [h1] at hlen
        have heq_t : (tryInsert2 P w f ρ (natToBits L t) cur).length = cur.length := by
          omega
        have hcur_t : tryInsert2 P w f ρ (natToBits L t) cur = cur :=
          tryInsert2_len_eq_imp P w f ρ (natToBits L t) cur heq_t
        rw [hcur_t] at hlen
        cases k with
        | zero => simpa using hcur_t
        | succ k' =>
            have hk' : k' < ys.length := by simpa using hk
            have ht1 : t + 1 < 2 ^ L := by omega
            have hact : decide (t + 1 < 2 ^ L) = true := decide_eq_true ht1
            rw [hact] at hlen
            have ih_eq := ih (t + 1) cur ht1 hlen k' hk' (by omega)
            rwa [Nat.add_assoc, Nat.add_comm 1 k'] at ih_eq
  intro φW hφ
  have hbits_lt := bitsToNat_lt φW
  have h0 := hvisit pad 0 tbl (Nat.one_le_pow L 2 (by omega))
    (by simpa [scanFnArgsL, natToBits_zero, L] using heq)
    (bitsToNat φW) (lt_of_lt_of_le (by rw [← hφ]; exact hbits_lt) hpad)
    (by dsimp only [L]; rw [← hφ]; simpa using hbits_lt)
  dsimp only [L] at h0
  rw [Nat.zero_add, ← hφ, natToBits_bitsToNat] at h0
  exact h0

private theorem tryInsert2_suffix (P : CF2Prog) (w : Word) (f : Fin P.sig.length)
    (ρ : CFEnv P.sig[f].baseParams) (φW : Word) (tbl : Tbl2 P.sig) :
    tbl <:+ tryInsert2 P w f ρ φW tbl := by
  dsimp only [tryInsert2]
  cases lookupTbl2 P.sig tbl f ρ φW
  · cases evalCF2ExprList P w tbl (P.body f) ρ φW
    · exact ⟨[], rfl⟩
    · exact ⟨[_], rfl⟩
  · exact ⟨[], rfl⟩

private theorem scanFnArgsL_suffix (P : CF2Prog) (w pad : Word) (f : Fin P.sig.length)
    (ρ : CFEnv P.sig[f].baseParams) (tbl : Tbl2 P.sig) :
    tbl <:+ scanFnArgsL P w pad f ρ tbl := by
  dsimp only [scanFnArgsL]
  suffices h : ∀ (ys bits : Word) (active : Bool) (cur : Tbl2 P.sig),
      cur <:+ (ys.foldl (scanFnArgsStepL P w f ρ) (bits, active, cur)).2.2 from
    h pad _ true tbl
  intro ys
  induction ys with
  | nil => intro _ _ _; exact ⟨[], rfl⟩
  | cons _ ys ih =>
      intro bits active cur
      rw [List.foldl_cons]
      cases active with
      | false => simpa [scanFnArgsStepL] using ih bits false cur
      | true =>
          exact List.IsSuffix.trans (tryInsert2_suffix P w f ρ bits cur)
            (by simpa [scanFnArgsStepL] using ih _ _ _)

private theorem scanFnEnvsL_suffix (P : CF2Prog) (w pad : Word) (f : Fin P.sig.length)
    (tbl : Tbl2 P.sig) : tbl <:+ scanFnEnvsL P w pad f tbl := by
  dsimp only [scanFnEnvsL]
  suffices h : ∀ (ρs : List (CFEnv P.sig[f].baseParams)) (cur : Tbl2 P.sig),
      cur <:+ ρs.foldl (fun t ρ => scanFnArgsL P w pad f ρ t) cur from h _ tbl
  intro ρs
  induction ρs with
  | nil => intro _; exact ⟨[], rfl⟩
  | cons ρ ρs ih =>
      intro cur
      rw [List.foldl_cons]
      exact List.IsSuffix.trans (scanFnArgsL_suffix P w pad f ρ cur) (ih _)

private theorem eq_of_isSuffix_of_len_eq {α : Type} {a b : List α}
    (hs : a <:+ b) (hle : b.length = a.length) : b = a := by
  rcases hs with ⟨pfx, rfl⟩
  cases pfx with
  | nil => rfl
  | cons _ _ =>
      simp only [List.length_cons, List.length_append] at hle
      omega

private theorem stepPass2L_fixpoint_of_len_eq (P : CF2Prog) (w pad : Word) (tbl : Tbl2 P.sig)
    (hpad : ∀ f : Fin P.sig.length, 2 ^ fnEnvWidth w P.sig[f].fnParams ≤ pad.length)
    (heq : (stepPass2L P w pad tbl).length = tbl.length) :
    Fixpoint2 P w tbl := by
  have hpass_eq : ∀ f ∈ List.finRange P.sig.length, scanFnEnvsL P w pad f tbl = tbl :=
    foldl_len_eq_all (α := Tbl2 P.sig) (β := Fin P.sig.length) List.length
      (fun t f => scanFnEnvsL P w pad f t)
      (fun t f => (scanFnEnvsL_props P w pad f t).1)
      (fun t f h => eq_of_isSuffix_of_len_eq (scanFnEnvsL_suffix P w pad f t) h)
      (List.finRange P.sig.length) tbl heq
  intro f ρ φW v hρ hφ hev
  have hf_eq := hpass_eq f (List.mem_finRange f)
  have hρ_eq : ∀ ρ' : CFEnv P.sig[f].baseParams,
      ρ' ∈ suffixEnvList2 w P.sig[f].baseParams → scanFnArgsL P w pad f ρ' tbl = tbl :=
    @foldl_len_eq_all (Tbl2 P.sig) (CFEnv P.sig[f].baseParams) List.length
      (fun t ρ' => scanFnArgsL P w pad f ρ' t)
      (fun t ρ' => (scanFnArgsL_props P w pad f ρ' t).1)
      (fun t ρ' h => eq_of_isSuffix_of_len_eq (scanFnArgsL_suffix P w pad f ρ' t) h)
      (suffixEnvList2 w P.sig[f].baseParams) tbl (congrArg List.length hf_eq)
  have hargs_eq := hρ_eq ρ ((mem_suffixEnvList2_iff ρ).mpr hρ)
  have hins_eq := scanFnArgsL_fixpoint_of_len_eq P w pad f ρ tbl (hpad f)
    (congrArg List.length hargs_eq) φW hφ
  dsimp only [tryInsert2] at hins_eq
  cases hlu : lookupTbl2 P.sig tbl f ρ φW with
  | some _ => simp
  | none =>
      rw [hlu, hev] at hins_eq
      have : (⟨f, ρ, φW, v⟩ :: tbl).length = tbl.length := congrArg List.length hins_eq
      simp at this

private theorem nodup_subset_len_le {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
      have hnd' := List.nodup_cons.mp hnd
      have hx : x ∈ ys := hsub x (List.mem_cons_self ..)
      have hsub' : ∀ z ∈ xs, z ∈ ys.erase x := by
        intro z hz
        have hne : z ≠ x := fun h => hnd'.1 (h ▸ hz)
        exact List.mem_erase_of_ne hne |>.mpr (hsub z (List.mem_cons_of_mem x hz))
      have ih := nodup_subset_len_le xs (ys.erase x) hnd'.2 hsub'
      have hlen : (ys.erase x).length = ys.length - 1 := List.length_erase_of_mem hx
      have hpos : 0 < ys.length := List.length_pos_of_mem hx
      simp only [List.length_cons]
      omega

private theorem valid_nodup_tbl_len_le (P : CF2Prog) (w : Word) (tbl : Tbl2 P.sig)
    (hval : ValidTbl2 P w tbl) (hnd : (tbl.map TblEntry2.toKey).Nodup) :
    tbl.length ≤ (allValidKeys2 P w).length := by
  let encK : TblKey2 P.sig → Word := fun k => encEntryKey2 k.1 (encCFEnv2 k.2.1) k.2.2
  have hencK_inj : ∀ k₁ k₂ : TblKey2 P.sig, encK k₁ = encK k₂ → k₁ = k₂ := by
    rintro ⟨f₁, ρ₁, φ₁⟩ ⟨f₂, ρ₂, φ₂⟩ h
    exact encEntryKey2_inj h
  have hndW : ((tbl.map TblEntry2.toKey).map encK).Nodup :=
    hnd.map hencK_inj
  have hsubW : ∀ x ∈ (tbl.map TblEntry2.toKey).map encK,
      x ∈ (allValidKeys2 P w).map encK := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨k, hk, rfl⟩
    rw [List.mem_map] at hk
    rcases hk with ⟨e, he, rfl⟩
    exact List.mem_map.mpr ⟨e.toKey, mem_allValidKeys2_iff.mpr ⟨(hval e he).1, (hval e he).2.1⟩, rfl⟩
  have hle := nodup_subset_len_le ((tbl.map TblEntry2.toKey).map encK)
    ((allValidKeys2 P w).map encK) hndW hsubW
  simpa using hle

private theorem stepPass2L_id_of_fixpoint (P : CF2Prog) (w pad : Word) (tbl : Tbl2 P.sig)
    (hfix : Fixpoint2 P w tbl) : stepPass2L P w pad tbl = tbl := by
  have hins : ∀ (f : Fin P.sig.length) (ρ : CFEnv P.sig[f].baseParams) (φW : Word),
      IsSuffixEnv w ρ → φW.length = fnEnvWidth w P.sig[f].fnParams →
      tryInsert2 P w f ρ φW tbl = tbl := by
    intro f ρ φW hρ hφ
    dsimp only [tryInsert2]
    cases hlu : lookupTbl2 P.sig tbl f ρ φW with
    | some _ => rfl
    | none =>
        cases hev : evalCF2ExprList P w tbl (P.body f) ρ φW with
        | none => rfl
        | some v =>
            have hsome := hfix f ρ φW v hρ hφ hev
            simp [hlu] at hsome
  have hscan : ∀ (f : Fin P.sig.length) (ρ : CFEnv P.sig[f].baseParams),
      IsSuffixEnv w ρ → scanFnArgsL P w pad f ρ tbl = tbl := by
    intro f ρ hρ
    dsimp only [scanFnArgsL]
    suffices h : ∀ (ys bits : Word) (active : Bool),
        bits.length = fnEnvWidth w P.sig[f].fnParams →
        (ys.foldl (scanFnArgsStepL P w f ρ) (bits, active, tbl)).2.2 = tbl from
      h pad _ true List.length_replicate
    intro ys
    induction ys with
    | nil => intro _ _ _; rfl
    | cons _ ys ih =>
        intro bits active hbits
        rw [List.foldl_cons]
        cases active with
        | false => simpa [scanFnArgsStepL] using ih bits false hbits
        | true =>
            dsimp only [scanFnArgsStepL]
            rw [hins f ρ bits hρ hbits]
            have hlen : (incBitsSpec bits).length = fnEnvWidth w P.sig[f].fnParams := by
              have hl : ∀ xs : Word, (incBitsSpec xs).length = xs.length := fun xs => by
                induction xs with | nil => rfl | cons b xs i => cases b <;> simp [incBitsSpec, i]
              rw [hl, hbits]
            exact ih (incBitsSpec bits) (!(bits.all id)) hlen
  have henvs : ∀ (f : Fin P.sig.length), scanFnEnvsL P w pad f tbl = tbl := by
    intro f
    dsimp only [scanFnEnvsL]
    suffices h : ∀ ρs : List (CFEnv P.sig[f].baseParams),
        (∀ ρ ∈ ρs, IsSuffixEnv w ρ) →
        ρs.foldl (fun t ρ => scanFnArgsL P w pad f ρ t) tbl = tbl from
      h _ (fun ρ hρ => (mem_suffixEnvList2_iff ρ).mp hρ)
    intro ρs
    induction ρs with
    | nil => intro _; rfl
    | cons ρ ρs ih =>
        intro hρs
        rw [List.foldl_cons, hscan f ρ (hρs ρ (List.mem_cons_self ..))]
        exact ih (fun ρ' hρ' => hρs ρ' (List.mem_cons_of_mem ρ hρ'))
  dsimp only [stepPass2L]
  suffices h : ∀ fs : List (Fin P.sig.length),
      fs.foldl (fun t f => scanFnEnvsL P w pad f t) tbl = tbl from h _
  intro fs
  induction fs with
  | nil => rfl
  | cons f fs ih => rw [List.foldl_cons, henvs f, ih]

/-- Pigeonhole fixpoint convergence: after `pad.length ≥ 2 ^ ((|w| + 2) ^ progTableExponent P)`
bottom-up passes, `tblIter2L P w pad` satisfies `Fixpoint2 P w`. -/
theorem tblIter2L_fixpoint (P : CF2Prog) (w pad : Word)
    (hpad : 2 ^ ((w.length + 2) ^ progTableExponent P) ≤ pad.length) :
    Fixpoint2 P w (tblIter2L P w pad) := by
  have hk_le : (allValidKeys2 P w).length ≤ pad.length :=
    le_trans (allValidKeys2_length_le P w) hpad
  have hfn_le : ∀ f : Fin P.sig.length, 2 ^ fnEnvWidth w P.sig[f].fnParams ≤ pad.length := by
    intro f
    have h1 := fnEnvWidth_le_exp P w f
    have hn : 1 ≤ w.length + 2 := by omega
    have hlin := lin_add2_le_pow (maxFnCount P.sig) 0 (maxFnArgArity P.sig + 1) w.length
    have hpow_prog : (w.length + 2) ^ (maxFnArgArity P.sig + 1 + maxFnCount P.sig + 0) ≤
        (w.length + 2) ^ progTableExponent P :=
      Nat.pow_le_pow_right hn (by dsimp only [progTableExponent]; omega)
    have h2 : fnEnvWidth w P.sig[f].fnParams ≤ (w.length + 2) ^ progTableExponent P :=
      le_trans h1 (le_trans (by simpa using hlin) hpow_prog)
    exact le_trans (Nat.pow_le_pow_right (by omega) h2) hpad
  let iterN : Nat → Tbl2 P.sig := fun k => (stepPass2L P w pad)^[k] []
  have hiter_eq : ∀ (ys : Word) (cur : Tbl2 P.sig),
      ys.foldl (fun t _ => stepPass2L P w pad t) cur = (stepPass2L P w pad)^[ys.length] cur := by
    intro ys
    induction ys with
    | nil => intro _; rfl
    | cons _ ys ih =>
        intro cur
        rw [List.foldl_cons, ih, List.length_cons, Function.iterate_succ_apply]
  have hiter_succ : ∀ k : Nat, iterN (k + 1) = stepPass2L P w pad (iterN k) := fun k => by
    dsimp only [iterN]
    exact Function.iterate_succ_apply' (stepPass2L P w pad) k []
  have hvalid : ∀ k : Nat, ValidTbl2 P w (iterN k) := by
    intro k
    induction k with
    | zero => intro _ he; cases he
    | succ k ih => rw [hiter_succ k]; exact validTbl2_stepPass2L P w pad (iterN k) ih
  have hnodup : ∀ k : Nat, ((iterN k).map TblEntry2.toKey).Nodup := by
    intro k
    induction k with
    | zero => simp [iterN]
    | succ k ih => rw [hiter_succ k]; exact (stepPass2L_props P w pad (iterN k)).2 ih
  have hbound : ∀ k : Nat, (iterN k).length ≤ pad.length := fun k =>
    le_trans (valid_nodup_tbl_len_le P w (iterN k) (hvalid k) (hnodup k)) hk_le
  have hmono : ∀ k : Nat, (iterN k).length ≤ (iterN (k + 1)).length := fun k => by
    rw [hiter_succ k]
    exact (stepPass2L_props P w pad (iterN k)).1
  have hcase : (∃ k, k < pad.length ∧ (iterN (k + 1)).length = (iterN k).length) ∨
      (∀ k, k ≤ pad.length → k ≤ (iterN k).length) := by
    by_cases h : ∃ k, k < pad.length ∧ (iterN (k + 1)).length = (iterN k).length
    · exact Or.inl h
    · right
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
          have hlt : (iterN k).length < (iterN (k + 1)).length := by
            have hk1 := hmono k
            have hne : (iterN (k + 1)).length ≠ (iterN k).length :=
              fun heq => h ⟨k, hk, heq⟩
            omega
          have ihk := ih (Nat.le_of_succ_le hk)
          omega
  have htbl_eq : tblIter2L P w pad = iterN pad.length := by
    simpa [tblIter2L, iterN] using hiter_eq pad []
  rw [htbl_eq]
  rcases hcase with ⟨k, hk, heq⟩ | hge
  · have hfix_k : Fixpoint2 P w (iterN k) := by
      rw [hiter_succ k] at heq
      exact stepPass2L_fixpoint_of_len_eq P w pad (iterN k) hfn_le heq
    have hconst : ∀ m : Nat, k ≤ m → iterN m = iterN k := by
      intro m hm
      induction m with
      | zero => have : k = 0 := Nat.le_zero.mp hm; subst this; rfl
      | succ m ih =>
          by_cases hkm : k = m + 1
          · subst hkm; rfl
          · have hm' : k ≤ m := by omega
            rw [hiter_succ m, ih hm', stepPass2L_id_of_fixpoint P w pad (iterN k) hfix_k]
    rw [hconst pad.length (Nat.le_of_lt hk)]
    exact hfix_k
  · have h1 := hge pad.length le_rfl
    have h2 := hbound pad.length
    have h3 := hbound (pad.length + 1)
    have h4 := hmono pad.length
    have heq : (stepPass2L P w pad (iterN pad.length)).length = (iterN pad.length).length := by
      rw [← hiter_succ pad.length]
      omega
    exact stepPass2L_fixpoint_of_len_eq P w pad (iterN pad.length) hfn_le heq

/-- Bounded completeness of an order-1 bitstring table `bs` relative to closure `cl` up to fuel `F`. -/
def ClosureCompleteUpto (P : CF2Prog) (w : Word) (F : Nat) (fty : CF1Ty) (bs : Word)
    (cl : CF2Closure P.sig fty) : Prop :=
  ClosureSound P w fty bs cl ∧
  ∀ (arg : CFEnv fty.args) (fuel' : Nat) (y : fty.ret.denote),
    IsSuffixEnv w arg → fuel' < F →
    (match cl with
      | .mk body ρ_cap φ_cap => evalCF2Expr P.body fuel' body (cfEnvAppend arg ρ_cap) φ_cap = some y) →
    evalFn1Bits w fty bs arg = some y

/-- Componentwise `ClosureCompleteUpto` across a flat order-1 environment encoding `bs`. -/
def ClosureEnvCompleteUpto (P : CF2Prog) (w : Word) (F : Nat) (Δ : List CF1Ty) (bs : Word)
    (φ : CF2ClosureEnv P.sig Δ) : Prop :=
  bs.length = fnEnvWidth w Δ ∧
  ∀ k : Fin Δ.length, ClosureCompleteUpto P w F Δ[k] (sliceFnRep w Δ bs k) (φ.get k)

private theorem closureEnvCompleteUpto_toSound {P : CF2Prog} {w : Word} {F : Nat}
    {Δ : List CF1Ty} {bs : Word} {φ : CF2ClosureEnv P.sig Δ}
    (hc : ClosureEnvCompleteUpto P w F Δ bs φ) : ClosureEnvSound P w Δ bs φ :=
  ⟨hc.1, fun k => (hc.2 k).1⟩

private theorem closureEnvCompleteUpto_mono {P : CF2Prog} {w : Word} {F₁ F₂ : Nat}
    {Δ : List CF1Ty} {bs : Word} {φ : CF2ClosureEnv P.sig Δ}
    (hle : F₁ ≤ F₂) (hc : ClosureEnvCompleteUpto P w F₂ Δ bs φ) :
    ClosureEnvCompleteUpto P w F₁ Δ bs φ :=
  ⟨hc.1, fun k => ⟨(hc.2 k).1, fun arg f' y harg hf' hev =>
    (hc.2 k).2 arg f' y harg (lt_of_lt_of_le hf' hle) hev⟩⟩

private theorem closureEnvCompleteUpto_append_cons {P : CF2Prog} {w : Word} {F : Nat}
    {fty : CF1Ty} {Δ : List CF1Ty} {hd tl : Word}
    {cl : CF2Closure P.sig fty} {φ : CF2ClosureEnv P.sig Δ}
    (hhd : ClosureCompleteUpto P w F fty hd cl) (htl : ClosureEnvCompleteUpto P w F Δ tl φ) :
    ClosureEnvCompleteUpto P w F (fty :: Δ) (hd ++ tl) (.cons cl φ) := by
  refine ⟨?_, ?_⟩
  · simp [fnEnvWidth, List.length_append, hhd.1.1, htl.1]
  · intro ⟨k, hk⟩
    cases k with
    | zero =>
        change ClosureCompleteUpto P w F fty (sliceFnRep w (fty :: Δ) (hd ++ tl) ⟨0, hk⟩) cl
        rw [sliceFnRep_append_zero hhd.1.1]
        exact hhd
    | succ k' =>
        have hk' : k' < Δ.length := Nat.lt_of_succ_lt_succ hk
        change ClosureCompleteUpto P w F Δ[k']
          (sliceFnRep w (fty :: Δ) (hd ++ tl) ⟨k' + 1, hk⟩) (φ.get ⟨k', hk'⟩)
        rw [sliceFnRep_append_succ hhd.1.1 ⟨k', hk'⟩]
        exact htl.2 ⟨k', hk'⟩

private theorem evalCF2FnArgs_complete_aux (P : CF2Prog) (w : Word) (tbl : Tbl2 P.sig)
    (hsnd : SoundTbl2 P w tbl) (f0 : Nat)
    (he : ∀ {f' : Nat}, f' < f0 → ∀ {Γ : List CFBaseTy} {Δ : List CF1Ty} {τ : CFBaseTy}
      (e : CF2Expr P.sig Γ Δ τ) (ρ : CFEnv Γ) (φ_bs : Word) (φ_real : CF2ClosureEnv P.sig Δ)
      {v : τ.denote}, IsSuffixEnv w ρ → ClosureEnvCompleteUpto P w f' Δ φ_bs φ_real →
      evalCF2Expr P.body f' e ρ φ_real = some v → evalCF2ExprList P w tbl e ρ φ_bs = some v) :
    ∀ {Γ : List CFBaseTy} {Δ Φ : List CF1Ty}
      (fargs : CF2FnArgs P.sig Γ Δ Φ) (ρ : CFEnv Γ) (φ_bs : Word)
      (φ_real : CF2ClosureEnv P.sig Δ),
      IsSuffixEnv w ρ → ClosureEnvCompleteUpto P w (f0 + 1) Δ φ_bs φ_real →
      ClosureEnvCompleteUpto P w f0 Φ
        (evalCF2FnArgsBits P w tbl fargs ρ φ_bs) (evalCF2FnArgs fargs ρ φ_real)
  | _, _, _, .nil, _, _, _, _, _ => ⟨rfl, fun k => Fin.elim0 k⟩
  | _, _, _, .passVar k tl, ρ, φ_bs, φ_real, hρ, hφ => by
      dsimp only [evalCF2FnArgsBits, evalCF2FnArgs]
      refine closureEnvCompleteUpto_append_cons ?_
        (evalCF2FnArgs_complete_aux P w tbl hsnd f0 he tl ρ φ_bs φ_real hρ hφ)
      have hk := (hφ.2 k)
      exact ⟨hk.1, fun arg f' y harg hf' hev => hk.2 arg f' y harg (Nat.lt_succ_of_lt hf') hev⟩
  | _, _, _, .lam (fty := fty) body tl, ρ, φ_bs, φ_real, hρ, hφ => by
      dsimp only [evalCF2FnArgsBits, evalCF2FnArgs]
      refine closureEnvCompleteUpto_append_cons ?_
        (evalCF2FnArgs_complete_aux P w tbl hsnd f0 he tl ρ φ_bs φ_real hρ hφ)
      have hg_lam : ∀ a : CFEnv fty.args, IsSuffixEnv w a →
          IsSuffixOptVal w fty.ret (evalCF2ExprList P w tbl body (cfEnvAppend a ρ) φ_bs) := by
        intro a ha
        cases hc : evalCF2ExprList P w tbl body (cfEnvAppend a ρ) φ_bs with
        | none => trivial
        | some r =>
            exact evalCF2ExprList_isSuffix P w tbl hsnd.1 body (cfEnvAppend a ρ) φ_bs
              (isSuffixEnv_append ha hρ) hc
      have hsnd_cl : ClosureSound P w fty
          (tabulateFn1 w fty fun arg =>
            evalCF2ExprList P w tbl body (cfEnvAppend arg ρ) φ_bs)
          (.mk body ρ φ_real) := by
        refine ⟨tabulateFn1_length w fty _, fun arg y harg hev => ?_⟩
        rw [evalFn1Bits_tabulateFn1_suffix w fty _ hg_lam harg] at hev
        dsimp only
        exact evalCF2ExprList_sound hsnd body (cfEnvAppend arg ρ) φ_bs φ_real
          (isSuffixEnv_append harg hρ) (closureEnvCompleteUpto_toSound hφ) hev
      refine ⟨hsnd_cl, fun arg f' y harg hf' hev => ?_⟩
      rw [evalFn1Bits_tabulateFn1_suffix w fty _ hg_lam harg]
      exact he hf' body (cfEnvAppend arg ρ) φ_bs φ_real (isSuffixEnv_append harg hρ)
        (closureEnvCompleteUpto_mono (by omega) hφ) hev

private theorem evalCF2Expr_complete_aux (P : CF2Prog) (w : Word) (tbl : Tbl2 P.sig)
    (hsnd : SoundTbl2 P w tbl) (hfix : Fixpoint2 P w tbl) :
    ∀ fuel : Nat,
      (∀ {Γ : List CFBaseTy} {Δ : List CF1Ty} {τ : CFBaseTy}
        (e : CF2Expr P.sig Γ Δ τ) (ρ : CFEnv Γ) (φ_bs : Word)
        (φ_real : CF2ClosureEnv P.sig Δ) {v : τ.denote},
        IsSuffixEnv w ρ → ClosureEnvCompleteUpto P w fuel Δ φ_bs φ_real →
        evalCF2Expr P.body fuel e ρ φ_real = some v →
        evalCF2ExprList P w tbl e ρ φ_bs = some v) ∧
      (∀ {Γ Ξ : List CFBaseTy} {Δ : List CF1Ty}
        (bargs : CF2BaseArgs P.sig Γ Δ Ξ) (ρ : CFEnv Γ) (φ_bs : Word)
        (φ_real : CF2ClosureEnv P.sig Δ) {vs : CFEnv Ξ},
        IsSuffixEnv w ρ → ClosureEnvCompleteUpto P w fuel Δ φ_bs φ_real →
        evalCF2BaseArgs P.body fuel bargs ρ φ_real = some vs →
        evalCF2BaseArgsList P w tbl bargs ρ φ_bs = some vs) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      have ih_expr : ∀ {fuel' : Nat}, fuel' < fuel → ∀ {Γ Δ τ}
          (e : CF2Expr P.sig Γ Δ τ) (ρ : CFEnv Γ) (φ_bs : Word)
          (φ_real : CF2ClosureEnv P.sig Δ) {v : τ.denote},
          IsSuffixEnv w ρ → ClosureEnvCompleteUpto P w fuel' Δ φ_bs φ_real →
          evalCF2Expr P.body fuel' e ρ φ_real = some v →
          evalCF2ExprList P w tbl e ρ φ_bs = some v :=
        fun hlt => (ih _ hlt).1
      have ih_bargs : ∀ {fuel' : Nat}, fuel' < fuel → ∀ {Γ Ξ Δ}
          (bargs : CF2BaseArgs P.sig Γ Δ Ξ) (ρ : CFEnv Γ) (φ_bs : Word)
          (φ_real : CF2ClosureEnv P.sig Δ) {vs : CFEnv Ξ},
          IsSuffixEnv w ρ → ClosureEnvCompleteUpto P w fuel' Δ φ_bs φ_real →
          evalCF2BaseArgs P.body fuel' bargs ρ φ_real = some vs →
          evalCF2BaseArgsList P w tbl bargs ρ φ_bs = some vs :=
        fun hlt => (ih _ hlt).2
      have h_expr : ∀ {Γ : List CFBaseTy} {Δ : List CF1Ty} {τ : CFBaseTy}
          (e : CF2Expr P.sig Γ Δ τ) (ρ : CFEnv Γ) (φ_bs : Word)
          (φ_real : CF2ClosureEnv P.sig Δ) {v : τ.denote},
          IsSuffixEnv w ρ → ClosureEnvCompleteUpto P w fuel Δ φ_bs φ_real →
          evalCF2Expr P.body fuel e ρ φ_real = some v →
          evalCF2ExprList P w tbl e ρ φ_bs = some v := by
        cases fuel with
        | zero => intro _ _ _ e _ _ _ _ _ hev; cases e <;> simp_all [evalCF2Expr]
        | succ f0 =>
            intro Γ Δ τ e ρ φ_bs φ_real v hρ hφ hev
            have hlt : f0 < f0 + 1 := Nat.lt_succ_self f0
            have hφ0 := closureEnvCompleteUpto_mono (Nat.le_succ f0) hφ
            cases e with
            | nil => simpa [evalCF2Expr, evalCF2ExprList] using hev
            | boolLit _ => simpa [evalCF2Expr, evalCF2ExprList] using hev
            | var _ => simpa [evalCF2Expr, evalCF2ExprList] using hev
            | hd e' =>
                simp only [evalCF2Expr, Option.map_eq_some_iff] at hev
                rcases hev with ⟨u, hu, rfl⟩
                simp [evalCF2ExprList, ih_expr hlt e' ρ φ_bs φ_real hρ hφ0 hu]
            | tl e' =>
                simp only [evalCF2Expr, Option.map_eq_some_iff] at hev
                rcases hev with ⟨u, hu, rfl⟩
                simp [evalCF2ExprList, ih_expr hlt e' ρ φ_bs φ_real hρ hφ0 hu]
            | isNil e' =>
                simp only [evalCF2Expr, Option.map_eq_some_iff] at hev
                rcases hev with ⟨u, hu, rfl⟩
                simp [evalCF2ExprList, ih_expr hlt e' ρ φ_bs φ_real hρ hφ0 hu]
            | ite c t f =>
                simp only [evalCF2Expr, Option.bind_eq_some_iff] at hev
                rcases hev with ⟨b, hbc, hbr⟩
                have hbc' := ih_expr hlt c ρ φ_bs φ_real hρ hφ0 hbc
                cases b
                · have hbr' := ih_expr hlt f ρ φ_bs φ_real hρ hφ0 (by simpa using hbr)
                  simp [evalCF2ExprList, hbc', hbr']
                · have hbr' := ih_expr hlt t ρ φ_bs φ_real hρ hφ0 (by simpa using hbr)
                  simp [evalCF2ExprList, hbc', hbr']
            | call fn bargs fargs =>
                simp only [evalCF2Expr, Option.bind_eq_some_iff] at hev
                rcases hev with ⟨bvals, hb, hbody⟩
                have hb' := ih_bargs hlt bargs ρ φ_bs φ_real hρ hφ0 hb
                have hbs_suf := evalCF2BaseArgsList_isSuffix P w tbl hsnd.1 bargs ρ φ_bs hρ hb'
                have hφ' := evalCF2FnArgs_complete_aux P w tbl hsnd f0
                  (fun {f'} h => ih_expr (lt_trans h hlt)) fargs ρ φ_bs φ_real hρ hφ
                have hev_list := ih_expr hlt (P.body fn) bvals
                  (evalCF2FnArgsBits P w tbl fargs ρ φ_bs) (evalCF2FnArgs fargs ρ φ_real)
                  hbs_suf hφ' hbody
                have hsome := hfix fn bvals (evalCF2FnArgsBits P w tbl fargs ρ φ_bs) v
                  hbs_suf (evalCF2FnArgsBits_length P w tbl fargs ρ hφ.1) hev_list
                cases hlu : lookupTbl2 P.sig tbl fn bvals (evalCF2FnArgsBits P w tbl fargs ρ φ_bs) with
                | none => simp [hlu] at hsome
                | some v' =>
                    rcases lookupTbl2_sound hsnd hlu (evalCF2FnArgs fargs ρ φ_real)
                      (closureEnvCompleteUpto_toSound hφ') with ⟨f2, hf2⟩
                    have hveq : v' = v := by
                      rcases le_total f2 f0 with hle | hle
                      · rw [evalCF2Expr_mono P.body (P.body fn) bvals _ hle hf2] at hbody
                        exact Option.some.inj hbody
                      · rw [evalCF2Expr_mono P.body (P.body fn) bvals _ hle hbody] at hf2
                        exact Option.some.inj hf2.symm
                    subst hveq
                    simp [evalCF2ExprList, hb', hlu]
            | applyFn k bargs =>
                simp only [evalCF2Expr, Option.bind_eq_some_iff] at hev
                rcases hev with ⟨bvals, hb, happ⟩
                have hb' := ih_bargs hlt bargs ρ φ_bs φ_real hρ hφ0 hb
                have hbs_suf := evalCF2BaseArgsList_isSuffix P w tbl hsnd.1 bargs ρ φ_bs hρ hb'
                have hcl : evalFn1Bits w Δ[k] (sliceFnRep w Δ φ_bs k) bvals = some v := by
                  cases hclk : φ_real.get k with
                  | mk body ρ_cap φ_cap =>
                      rw [hclk] at happ
                      have hk2 := (hφ.2 k).2 bvals f0 v hbs_suf hlt
                      rw [hclk] at hk2
                      exact hk2 happ
                dsimp only [evalCF2ExprList]
                rw [hb', Option.bind_some]
                simpa using hcl
      have h_bargs : ∀ {Γ Ξ : List CFBaseTy} {Δ : List CF1Ty}
          (bargs : CF2BaseArgs P.sig Γ Δ Ξ) (ρ : CFEnv Γ) (φ_bs : Word)
          (φ_real : CF2ClosureEnv P.sig Δ) {vs : CFEnv Ξ},
          IsSuffixEnv w ρ → ClosureEnvCompleteUpto P w fuel Δ φ_bs φ_real →
          evalCF2BaseArgs P.body fuel bargs ρ φ_real = some vs →
          evalCF2BaseArgsList P w tbl bargs ρ φ_bs = some vs := by
        cases fuel with
        | zero => intro _ _ _ bargs _ _ _ _ _ _ hev; cases bargs <;> cases hev
        | succ f0 =>
            intro Γ Ξ Δ bargs ρ φ_bs φ_real vs hρ hφ hev
            cases bargs with
            | nil => simpa [evalCF2BaseArgs, evalCF2BaseArgsList] using hev
            | cons e tl =>
                simp only [evalCF2BaseArgs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hev
                rcases hev with ⟨v, hv, bs, hbs, rfl⟩
                have hlt : f0 < f0 + 1 := Nat.lt_succ_self f0
                have hφ0 := closureEnvCompleteUpto_mono (Nat.le_succ f0) hφ
                have hv' := ih_expr hlt e ρ φ_bs φ_real hρ hφ0 hv
                have hbs' := ih_bargs hlt tl ρ φ_bs φ_real hρ hφ0 hbs
                simp [evalCF2BaseArgsList, hv', hbs']
      exact ⟨h_expr, h_bargs⟩

private def entryFnIdx (P : CF2Prog) : Fin P.sig.length :=
  ⟨0, by simp [CF2Prog.sig]⟩

/-- Completeness of `tblIter2L P w pad` for the entry function `(0, [w], [])`. -/
theorem tblIter2L_complete (P : CF2Prog) (w pad : Word)
    (hpad : 2 ^ ((w.length + 2) ^ progTableExponent P) ≤ pad.length)
    {b : Bool} (hb : ∃ fuel : Nat, P.eval w fuel = some b) :
    lookupTbl2 P.sig (tblIter2L P w pad)
      (entryFnIdx P) (.cons (τ := .word) w .nil) [] = some b := by
  rcases hb with ⟨fuel, hev⟩
  dsimp only [CF2Prog.eval] at hev
  have hsnd := soundTbl2_tblIter2L P w pad
  have hfix := tblIter2L_fixpoint P w pad hpad
  have hρ : IsSuffixEnv w (.cons (τ := .word) w .nil) := ⟨isSuffixOf_self w, trivial⟩
  have hφ : ClosureEnvCompleteUpto P w fuel [] [] .nil := ⟨rfl, fun k => Fin.elim0 k⟩
  have hev_list := (evalCF2Expr_complete_aux P w (tblIter2L P w pad) hsnd hfix fuel).1
    P.entryBody (.cons (τ := .word) w .nil) [] .nil hρ hφ hev
  have hsome := hfix (entryFnIdx P) (.cons (τ := .word) w .nil) [] b hρ rfl hev_list
  cases hlu : lookupTbl2 P.sig (tblIter2L P w pad)
      (entryFnIdx P) (.cons (τ := .word) w .nil) [] with
  | none =>
      rw [hlu] at hsome
      simp at hsome
  | some b' =>
      rcases lookupTbl2_sound hsnd hlu .nil ⟨rfl, fun k => Fin.elim0 k⟩ with ⟨f2, hf2⟩
      change evalCF2Expr P.body f2 P.entryBody (.cons (τ := .word) w .nil) .nil = some b' at hf2
      have heq : b' = b := by
        rcases le_total f2 fuel with hle | hle
        · rw [evalCF2Expr_mono P.body P.entryBody (.cons (τ := .word) w .nil) .nil hle hf2] at hev
          exact Option.some.inj hev
        · rw [evalCF2Expr_mono P.body P.entryBody (.cons (τ := .word) w .nil) .nil hle hev] at hf2
          exact Option.some.inj hf2.symm
      rw [heq]
      rfl

/-- Every second-order `CONS`-free decidable language (`InConsFreeSO`) lies in `InBM_EXPTIME`
(Jones 2001, Theorem 5 / Section 4.1). -/
theorem consFreeSO_implies_inBM_EXPTIME {L : Word → Bool} (h : InConsFreeSO L) :
    InBM_EXPTIME L := by
  rcases h with ⟨P, hP⟩
  let g : Word → Word := fun z =>
    if (sndWord (lookupTbl2W
        (encEntryKey2 (entryFnIdx P) (encCFEnv2 (.cons (τ := .word) (fstWord z) .nil)) [])
        (tblIter2W P (fstWord z) (sndWord z)))).headD false
    then [true] else [false]
  have hg : CorePolyTimeFn g := by
    have htbl := core_tblIter2W P
    have hkey : CorePolyTimeFn (fun z =>
        encEntryKey2 (entryFnIdx P) (encCFEnv2 (.cons (τ := .word) (fstWord z) .nil)) []) :=
      core_pair (core_const []) (core_pair (core_pair core_fst (core_const [])) (core_const []))
    have hres := (core_comp core_lookupTbl2W (core_pair hkey htbl)).of_eq fun _ => by
      rw [fstWord_pairWord, sndWord_pairWord]
    exact (core_ite (core_comp core_headBit (core_snd_of hres))
      (core_const [true]) (core_const [false])).of_eq fun z => by
      dsimp only [g]
      cases h : sndWord (lookupTbl2W
          (encEntryKey2 (entryFnIdx P) (encCFEnv2 (.cons (τ := .word) (fstWord z) .nil)) [])
          (tblIter2W P (fstWord z) (sndWord z))) with
      | nil => simp
      | cons b _ => cases b <;> simp
  refine bmEXPTIME_of_corePolyTimeFn_on_expPolyPad (progTableExponent P) g hg ?_
  intro x pad hpad
  have hlu := tblIter2L_complete P x pad hpad (hP x)
  dsimp only [g]
  rw [fstWord_pairWord, sndWord_pairWord, tblIter2W_eq]
  have hlook : lookupTbl2W (encEntryKey2 (entryFnIdx P) (encCFEnv2 (.cons (τ := .word) x .nil)) [])
      (encTbl2 (tblIter2L P x pad)) = pairWord [true] [L x] := by
    have hlt := lookupTbl2W_eq (tblIter2L P x pad) (entryFnIdx P)
      (show CFEnv P.sig[entryFnIdx P].baseParams from .cons (τ := .word) x .nil) []
    exact hlt.trans (congrArg (encCFOption2 P.sig[entryFnIdx P].ret) hlu)
  rw [hlook, sndWord_pairWord]
  cases L x <;> simp

end PNP.ConsFreePrograms
