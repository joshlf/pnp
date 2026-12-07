/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.OgiwaraWatanabeLeftSetCore
import PNP.PolyTimeTransducerBridge

/-!
# Resource-Bounded Instance Complexity and Time-Bounded Kolmogorov Complexity Core

This module establishes the concrete clocked machine foundations for resource-bounded instance
complexity `ic^t(x : A)` and time-bounded Kolmogorov complexity `C^t(x)` following Orponen, Ko,
Schöning, and Watanabe (1994) and Lance Fortnow & Martin Kummer, *"On resource-bounded instance
complexity"*, *Theoretical Computer Science* **161**(1–2):123–140 (1996,
`doi:10.1016/0304-3975(95)00097-6`; conference version in *12th STACS '95*, LNCS 900, pp. 597–608,
`doi:10.1007/3-540-59042-0_108`).

## Main Contents

1. **Polynomial Time Bounds & Logarithmic Arithmetic (`PolyBound`, `two_pow_log2_le`):**
   - `PolyBound` represents positive polynomial clocks `(coeff + 1) * (n + 1) ^ (deg + 1)`,
     guaranteeing `n + 1 ≤ tb.eval n` uniformly without side conditions.
2. **Bit-List Reversal, Binary Counters & `CorePolyTimeFn` Primitives:**
   - Verified `CorePolyTimeFn` implementations of list reversal, all-ones check, unary length
     comparison, LSB-first binary increment (`incLsb`), unary-to-binary length conversion
     (`lenToBin`), trailing-zero stripping (`stripTrailingFalse`), and exact equality testing
     `y.length = wordToNat nBits` (`core_lenEqWordToNat`).
3. **Universal Clocked `BinaryMachine` Execution on Raw Bitstrings (`runBMCodeCfg`,
   `evalBMCodeOutput`, `evalBMCodeDecision`):**
   - Executes arbitrary bitstrings `code : Word` via `HeytingFPBinaryBridge.univTickW` for any step
     budget `t : Nat`, agreeing verbatim with `evalTransducer` and `BinaryMachine.evaluate` on
     `encBMProg M`.
   - Proves unconditional absorbing monotonicity (`evalBMCodeOutput_mono`, `evalBMCodeDecision_mono`)
     and single-valuedness for every raw bitstring `code`, together with `CorePolyTimeFn` universality
     parameterized by any polynomial-time unary budget function (`core_runBMCodeCfg`,
     `core_evalBMCodeOutput_of_budget`, `core_evalBMCodeDecision_of_budget`).
4. **Universal Time-Bounded Kolmogorov Complexity (`univKolm`, `HasKolmBound`, `kolmBounded`):**
   - Concrete two-mode universal generator supporting literal strings (`false :: x`, length `|x| + 1`)
     and coded `BinaryMachine` transducers (`true :: pairWord code arg`), proved unconditionally
     monotone, single-valued, `CorePolyTimeFn`-simulatable, and invariant under arbitrary
     `CorePolyTimeFn` generators (`kolmBounded_of_corePolyTimeFn`).
5. **Three-Valued Special-Case Programs (`SpecProg`, `univSpec`, `IsConsistentWith`, `icBounded`):**
   - Three-valued (`Option Bool`: `some true`, `some false`, `none`) clocked special-case interpreter
     combining universal `BinaryMachine` three-valued deciders, Kolmogorov-backed single-instance
     deciders, and unary-tally point deciders.
   - Global `A`-consistency (`IsConsistentWith p A`: zero mistakes across all inputs and all step
     budgets), exact minimum length `icBounded`, and `CorePolyTimeFn` evaluation of encoded finite
     program lists (`core_evalEncodedProgList_of_budget`).
6. **Fundamental Sandwich & Uniform `P` Characterization:**
   - **Theorem 1 (`fk96_ic_le_kolm_add_const`):** `∀ tb A x, icBounded (tb.eval |x|) A x ≤
     kolmBounded (tb.eval |x|) x + 3`.
   - **Theorem 2 (`fk96_const_ic_iff_inP`):** Exact characterization of **uniform `P`**
     (`SATCertificate.InP A`) by constant polynomial-time instance complexity:
     `SATCertificate.InP A ↔ ∃ tb c, ∀ x, icBounded (tb.eval |x|) A x ≤ c`.
     The backward direction hardwires the single input-length-independent finite list `P_good` of
     globally `A`-consistent programs of length `≤ c` into one uniform `CorePolyTimeFn` /
     `BinaryMachine.Program` decider with zero non-uniformity.

**Scope boundary.** Global `A`-consistency `IsConsistentWith p A` universally quantifies over all
inputs `y : Word` and step budgets `t : Nat`. Constructing the finite witness list `P_good` in the
backward direction of `fk96_const_ic_iff_inP` uses classical existence (`Classical.propDecidable`),
while the resulting `BinaryMachine.Program` is a single concrete uniform polynomial-time decider.
-/

set_option autoImplicit false

namespace PNP.FK96InstanceAndKolmogorovModelCore

open PNP.BinaryMachine
open PNP.ClockedSearch
open PNP.ConstructiveKarpLipton
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice
open PNP.OgiwaraWatanabeLeftSetCore
open PNP.PolyTimeTransducerBridge
open PNP.SATCertificate hiding Word

/-- Binary word (`List Bool`), the common representation of inputs, programs, and descriptions. -/
abbrev Word := List Bool

/-- Concrete bitstring encoding a three-valued clocked special-case program. -/
abbrev SpecProg := Word

/-! ## Section 1: Polynomial Time Bounds and Logarithmic Arithmetic -/

/-- Positive polynomial time bound `(coeff + 1) * (n + 1) ^ (deg + 1)`.
Adding `1` to both coefficient and degree ensures `n + 1 ≤ tb.eval n` for all `n : Nat`. -/
structure PolyBound where
  -- Coefficient offset (`coeff + 1 ≥ 1`).
  coeff : Nat
  -- Degree offset (`deg + 1 ≥ 1`).
  deg : Nat
deriving DecidableEq, Repr

/-- Evaluate a `PolyBound` at input length `n`. -/
def PolyBound.eval (tb : PolyBound) (n : Nat) : Nat :=
  (tb.coeff + 1) * (n + 1) ^ (tb.deg + 1)

/-- Every `PolyBound.eval` is at least `n + 1`. -/
theorem PolyBound.le_eval (tb : PolyBound) (n : Nat) : n + 1 ≤ tb.eval n := by
  unfold PolyBound.eval
  have h1 : 1 ≤ tb.coeff + 1 := Nat.succ_pos _
  have h2 : n + 1 ≤ (n + 1) ^ (tb.deg + 1) := by
    calc
      n + 1 = (n + 1) ^ 1 := (Nat.pow_one (n + 1)).symm
      _ ≤ (n + 1) ^ (tb.deg + 1) := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.succ_pos _)
  calc
    n + 1 = 1 * (n + 1) := (Nat.one_mul _).symm
    _ ≤ (tb.coeff + 1) * (n + 1) ^ (tb.deg + 1) := Nat.mul_le_mul h1 h2

/-- Every `PolyBound.eval` is strictly positive. -/
theorem PolyBound.eval_pos (tb : PolyBound) (n : Nat) : 0 < tb.eval n :=
  Nat.lt_of_lt_of_le (Nat.succ_pos n) (tb.le_eval n)

/-- `PolyBound.eval` is monotone in input length `n`. -/
theorem PolyBound.eval_mono (tb : PolyBound) {m n : Nat} (h : m ≤ n) : tb.eval m ≤ tb.eval n :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _)

/-- Any raw polynomial `c * (n + 1) ^ k` is dominated by `PolyBound.mk c k`. -/
theorem PolyBound.le_of_raw (c k n : Nat) : c * (n + 1) ^ k ≤ (PolyBound.mk c k).eval n := by
  unfold PolyBound.eval
  exact Nat.mul_le_mul (Nat.le_succ c)
    (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ k))

/-- Construct a `PolyBound` dominating two given `PolyBound`s pointwise. -/
def PolyBound.max (tb₁ tb₂ : PolyBound) : PolyBound :=
  ⟨Nat.max tb₁.coeff tb₂.coeff, Nat.max tb₁.deg tb₂.deg⟩

/-- Left domination of `PolyBound.max`. -/
theorem PolyBound.le_max_left (tb₁ tb₂ : PolyBound) (n : Nat) :
    tb₁.eval n ≤ (tb₁.max tb₂).eval n := by
  unfold PolyBound.eval PolyBound.max
  exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.le_max_left _ _) 1)
    (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.add_le_add_right (Nat.le_max_left _ _) 1))

/-- Right domination of `PolyBound.max`. -/
theorem PolyBound.le_max_right (tb₁ tb₂ : PolyBound) (n : Nat) :
    tb₂.eval n ≤ (tb₁.max tb₂).eval n := by
  unfold PolyBound.eval PolyBound.max
  exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.le_max_right _ _) 1)
    (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.add_le_add_right (Nat.le_max_right _ _) 1))

/-- For every positive natural number `m ≥ 1`, `2 ^ Nat.log2 m ≤ m`. -/
theorem two_pow_log2_le {m : Nat} (hm : 1 ≤ m) : 2 ^ Nat.log2 m ≤ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
      match m with
      | 0 => omega
      | 1 => decide
      | m + 2 =>
          rw [Nat.log2_def]
          have hge : 2 ≤ m + 2 := by omega
          simp only [hge, ↓reduceIte, Nat.pow_succ]
          have hhalf : 1 ≤ (m + 2) / 2 := by omega
          have hrec := ih ((m + 2) / 2) (by omega) hhalf
          omega

/-- For every natural number `m`, `m < 2 ^ (Nat.log2 m + 1)`. -/
theorem lt_two_pow_log2_succ (m : Nat) : m < 2 ^ (Nat.log2 m + 1) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
      match m with
      | 0 => decide
      | 1 => decide
      | m + 2 =>
          rw [Nat.log2_def]
          have hge : 2 ≤ m + 2 := by omega
          simp only [hge, ↓reduceIte, Nat.pow_succ]
          have hrec := ih ((m + 2) / 2) (by omega)
          omega

/-- `Nat.log2` is monotone. -/
theorem log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · have hpow : 2 ^ Nat.log2 a ≤ b := le_trans (two_pow_log2_le (by omega)) h
    have hlt : 2 ^ Nat.log2 a < 2 ^ (Nat.log2 b + 1) :=
      Nat.lt_of_le_of_lt hpow (lt_two_pow_log2_succ b)
    have hexp : Nat.log2 a < Nat.log2 b + 1 :=
      (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
    omega

/-- For every `m : Nat`, `Nat.log2 m ≤ m`. -/
theorem log2_le_self (m : Nat) : Nat.log2 m ≤ m := by
  by_cases hm : m = 0
  · subst hm; rfl
  · have h1 : Nat.log2 m < 2 ^ Nat.log2 m := Nat.lt_two_pow_self
    have h2 : 2 ^ Nat.log2 m ≤ m := two_pow_log2_le (by omega)
    omega

/-- Exact count of words in `wordsUpTo S` is `2 ^ (S + 1) - 1`. -/
theorem wordsUpTo_length_eq (S : Nat) : (wordsUpTo S).length = 2 ^ (S + 1) - 1 := by
  have h := wordsUpTo_length_succ S
  omega

/-- Exact count of words of length strictly less than `k` (`k ≥ 1`) is `2 ^ k - 1`. -/
theorem wordsUpTo_pred_length (k : Nat) (hk : 1 ≤ k) :
    (wordsUpTo (k - 1)).length = 2 ^ k - 1 := by
  have h := wordsUpTo_length_eq (k - 1)
  have hsub : k - 1 + 1 = k := by omega
  rwa [hsub] at h

/-! ## Section 2: `CorePolyTimeFn` Bit-List and Binary-Counter Primitives -/

/-- Head-bit composition helper in `CorePolyTimeFn`. -/
theorem core_headBit_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => match f x with | [] => [] | b :: _ => [b]) :=
  core_comp core_headBit hf

/-- `isPairWord` lies in `CorePolyTimeFn`. -/
theorem core_isPairWord : CorePolyTimeFn (fun u => [isPairWord u]) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mpr bmPolyTimeFn_isPairWord

/-- Word reversal lies in `CorePolyTimeFn`. -/
theorem core_reverse_word : CorePolyTimeFn (fun x : Word => x.reverse) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: sndWord acc)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem)
        (core_ite (core_headBit_of hrem)
          (core_consBit_of hout true) (core_consBit_of hout false)))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = u.length) 3 1
    (fun u => ⟨u, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil =>
          exact ⟨[], out, by simp only [step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte], hl⟩
      | cons b rs =>
          exact ⟨rs, b :: out, by
            simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons],
            by simp only [List.length_cons] at hl ⊢; omega⟩)
  have hfold : ∀ (xs rem out u : Word), rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord rem out) = pairWord [] (rem.reverse ++ out) := by
    intro xs
    induction xs with
    | nil =>
        intro rem out u h
        cases rem with
        | nil => rfl
        | cons _ _ => simp only [List.length_cons, List.length_nil] at h; cases h
    | cons _ xs ih =>
        intro rem out u h
        cases rem with
        | nil => simp only [List.length_nil, List.length_cons] at h; cases h
        | cons b rs =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
            rw [ih rs (b :: out) u (Nat.succ.inj h)]
            simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
  exact (core_snd_of hloop).of_eq fun x => by
    simpa only [sndWord_pairWord, List.append_nil] using congrArg sndWord (hfold x x [] x rfl)

/-- Testing whether every bit of a word is `true` (`x.all id`) lies in `CorePolyTimeFn`. -/
theorem core_allTrue : CorePolyTimeFn (fun x : Word => [x.all id]) := by
  let step : Bool → Word → Word → Word := fun b acc _ =>
    if b then acc else [false]
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite core_fst (core_fst_of core_snd) (core_const [false])).of_eq fun p => by
      dsimp only [step]
      cases fstWord p with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id (core_const [true]) hstep
    (fun _ acc => acc.length ≤ 1) 1 0
    (fun _ => Nat.le_refl 1)
    (fun _ b acc hacc => ⟨by simpa using hacc, by dsimp only [step]; split_ifs <;> simp [hacc]⟩)
  have hfold : ∀ (xs : Word) (a : Bool),
      xs.foldl (fun acc b => step b acc xs) [a] = [a && xs.all id] := by
    intro xs
    induction xs with
    | nil => intro a; simp
    | cons b bs ih =>
        intro a
        have hstep_indep : ∀ (ys : Word) (acc u v : Word),
            ys.foldl (fun a b => step b a u) acc = ys.foldl (fun a b => step b a v) acc := by
          intro ys
          induction ys with
          | nil => intro _ _ _; rfl
          | cons c cs ihc => intro acc u v; exact ihc _ u v
        simp only [List.foldl_cons, List.all_cons, id_eq]
        rw [hstep_indep bs _ (b :: bs) bs]
        cases b with
        | true =>
            simpa [step] using ih a
        | false =>
            have h0 := ih false
            simpa [step] using h0
  exact hloop.of_eq fun x => by simpa using hfold x true

/-- Strict unary length comparison `(fstWord z).length + 1 ≤ (sndWord z).length` lies in
`CorePolyTimeFn`. -/
theorem core_unaryLt :
    CorePolyTimeFn (fun z : Word => [decide ((fstWord z).length + 1 ≤ (sndWord z).length)]) := by
  let step : Bool → Word → Word → Word := fun _ acc _ => acc.tail
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_tailW_of (core_fst_of core_snd)
  have hloop := core_loopBits_bounded core_fst core_snd hstep
    (fun z acc => acc.length ≤ (sndWord z).length) 1 1
    (fun _ => Nat.le_refl _)
    (fun z _ acc hacc => ⟨le_trans hacc (le_trans (sndWord_length_le z) (by rw [Nat.one_mul, Nat.pow_one]; omega)),
      le_trans (by dsimp only [step]; cases acc <;> simp) hacc⟩)
  have hfold : ∀ (xs rem u : Word), xs.foldl (fun a b => step b a u) rem = rem.drop xs.length := by
    intro xs
    induction xs with
    | nil => intro rem u; simp
    | cons _ xs ih =>
        intro rem u
        rw [List.foldl_cons]
        dsimp only [step]
        rw [ih rem.tail u, List.length_cons]
        cases rem <;> simp
  have hres := core_ite (core_isNil_of hloop) (core_const [false]) (core_const [true])
  exact hres.of_eq fun z => by
    rw [hfold (fstWord z) (sndWord z) z]
    by_cases h : (fstWord z).length + 1 ≤ (sndWord z).length
    · have hne : ((sndWord z).drop (fstWord z).length).isEmpty = false := by
        cases hd : (sndWord z).drop (fstWord z).length with
        | nil =>
            have hge : (sndWord z).length ≤ (fstWord z).length := List.drop_eq_nil_iff.mp hd
            omega
        | cons _ _ => rfl
      simp [h, hne]
    · have hem : ((sndWord z).drop (fstWord z).length).isEmpty = true := by
        rw [List.isEmpty_iff, List.drop_eq_nil_iff]
        omega
      simp [h, hem]

/-- LSB-first binary value of a bitstring (`[] => 0`, `b :: tl => b.toNat + 2 * wordToNat tl`). -/
def wordToNat : Word → Nat
  | [] => 0
  | b :: tl => (if b then 1 else 0) + 2 * wordToNat tl

/-- LSB-first binary increment (`wordToNat (incLsb w) = wordToNat w + 1`). -/
def incLsb : Word → Word
  | [] => [true]
  | false :: tl => true :: tl
  | true :: tl => false :: incLsb tl

/-- `incLsb` adds `1` to `wordToNat`. -/
@[simp] theorem wordToNat_incLsb : ∀ w : Word, wordToNat (incLsb w) = wordToNat w + 1
  | [] => rfl
  | false :: tl => by simp [incLsb, wordToNat]; omega
  | true :: tl => by
      simp [incLsb, wordToNat, wordToNat_incLsb tl]
      omega

/-- Length of `incLsb w` increases by at most `1`. -/
theorem incLsb_length_le : ∀ w : Word, (incLsb w).length ≤ w.length + 1
  | [] => Nat.le_refl 1
  | false :: tl => by simp [incLsb]
  | true :: tl => by
      simp only [incLsb, List.length_cons]
      have := incLsb_length_le tl
      omega

/-- Helper predicate: a binary word has no trailing `false` bit. -/
def NoTrailingFalse (w : Word) : Prop :=
  w.getLast? ≠ some false

/-- `incLsb` preserves `NoTrailingFalse`. -/
theorem incLsb_noTrailingFalse : ∀ w : Word, NoTrailingFalse w → NoTrailingFalse (incLsb w)
  | [], _ => by simp [incLsb, NoTrailingFalse]
  | false :: tl, h => by
      cases tl with
      | nil => simp [NoTrailingFalse] at h
      | cons b bs =>
          simp only [NoTrailingFalse, List.getLast?_cons_cons] at h ⊢
          exact h
  | true :: tl, h => by
      have htl : NoTrailingFalse tl := by
        cases tl with
        | nil => simp [NoTrailingFalse]
        | cons b bs => simpa [NoTrailingFalse, List.getLast?_cons_cons] using h
      have ih := incLsb_noTrailingFalse tl htl
      have hne : incLsb tl ≠ [] := by
        cases tl with
        | nil => simp [incLsb]
        | cons b _ => cases b <;> simp [incLsb]
      simp only [NoTrailingFalse, incLsb] at ih ⊢
      cases hinc : incLsb tl with
      | nil => exact absurd hinc hne
      | cons c cs =>
          rw [hinc] at ih
          simpa only [List.getLast?_cons_cons] using ih

/-- Strip leading `false` bits from a word. -/
def dropLeadingFalse : Word → Word
  | [] => []
  | false :: tl => dropLeadingFalse tl
  | true :: tl => true :: tl

/-- Strip trailing `false` bits from an LSB-first binary word. -/
def stripTrailingFalse (w : Word) : Word :=
  (dropLeadingFalse w.reverse).reverse

private theorem dropLeadingFalse_head_ne_false :
    ∀ w : Word, (dropLeadingFalse w).head? ≠ some false
  | [] => by simp [dropLeadingFalse]
  | false :: tl => dropLeadingFalse_head_ne_false tl
  | true :: tl => by simp [dropLeadingFalse]

/-- `stripTrailingFalse w` has no trailing `false` bit. -/
theorem stripTrailingFalse_noTrailingFalse (w : Word) :
    NoTrailingFalse (stripTrailingFalse w) := by
  unfold NoTrailingFalse stripTrailingFalse
  rw [List.getLast?_reverse]
  exact dropLeadingFalse_head_ne_false w.reverse

private theorem wordToNat_append_false (w : Word) : wordToNat (w ++ [false]) = wordToNat w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.cons_append, wordToNat, ih]

private theorem wordToNat_reverse_dropLeadingFalse :
    ∀ w : Word, wordToNat (dropLeadingFalse w).reverse = wordToNat w.reverse
  | [] => rfl
  | false :: tl => by
      simp only [dropLeadingFalse, List.reverse_cons, wordToNat_append_false]
      exact wordToNat_reverse_dropLeadingFalse tl
  | true :: tl => rfl

/-- Stripping trailing `false` bits preserves `wordToNat`. -/
@[simp] theorem wordToNat_stripTrailingFalse (w : Word) :
    wordToNat (stripTrailingFalse w) = wordToNat w := by
  unfold stripTrailingFalse
  rw [wordToNat_reverse_dropLeadingFalse, List.reverse_reverse]

/-- Injectivity of `wordToNat` on words with `NoTrailingFalse`. -/
theorem wordToNat_inj_of_noTrailingFalse :
    ∀ {a b : Word}, NoTrailingFalse a → NoTrailingFalse b →
      wordToNat a = wordToNat b → a = b
  | [], [], _, _, _ => rfl
  | [], false :: tl, _, hb, h => by
      have htl : NoTrailingFalse tl := by
        cases tl with
        | nil => simp [NoTrailingFalse] at hb
        | cons _ _ => simpa [NoTrailingFalse, List.getLast?_cons_cons] using hb
      simp only [wordToNat] at h
      have h0 : wordToNat [] = wordToNat tl := by
        have hif : (if false = true then 1 else 0) = 0 := rfl
        simp only [wordToNat]
        omega
      have heq := wordToNat_inj_of_noTrailingFalse (a := []) (b := tl) (by simp [NoTrailingFalse]) htl h0
      subst heq
      simp [NoTrailingFalse] at hb
  | [], true :: _, _, _, h => by simp [wordToNat] at h; omega
  | false :: tl, [], ha, _, h => by
      have htl : NoTrailingFalse tl := by
        cases tl with
        | nil => simp [NoTrailingFalse] at ha
        | cons _ _ => simpa [NoTrailingFalse, List.getLast?_cons_cons] using ha
      simp only [wordToNat] at h
      have h0 : wordToNat tl = wordToNat [] := by
        have hif : (if false = true then 1 else 0) = 0 := rfl
        simp only [wordToNat]
        omega
      have heq := wordToNat_inj_of_noTrailingFalse (a := tl) (b := []) htl (by simp [NoTrailingFalse]) h0
      subst heq
      simp [NoTrailingFalse] at ha
  | true :: _, [], _, _, h => by simp [wordToNat] at h
  | a₀ :: as, b₀ :: bs, ha, hb, h => by
      have hb_eq : a₀ = b₀ := by
        cases a₀ <;> cases b₀ <;> simp [wordToNat] at h ⊢ <;> omega
      subst hb_eq
      have hsub : wordToNat as = wordToNat bs := by
        cases a₀ <;> simp [wordToNat] at h <;> omega
      have ha' : NoTrailingFalse as := by
        cases as with
        | nil => simp [NoTrailingFalse]
        | cons _ _ => simpa [NoTrailingFalse] using ha
      have hb' : NoTrailingFalse bs := by
        cases bs with
        | nil => simp [NoTrailingFalse]
        | cons _ _ => simpa [NoTrailingFalse] using hb
      have htl := wordToNat_inj_of_noTrailingFalse ha' hb' hsub
      rw [htl]

/-- Canonical minimal LSB-first binary representation of `n : Nat` (no trailing `false` bits). -/
def natToBinMin : Nat → Word
  | 0 => []
  | n + 1 => incLsb (natToBinMin n)

/-- `wordToNat (natToBinMin n) = n`. -/
@[simp] theorem wordToNat_natToBinMin : ∀ n : Nat, wordToNat (natToBinMin n) = n
  | 0 => rfl
  | n + 1 => by simp [natToBinMin, wordToNat_natToBinMin n]

/-- `natToBinMin n` has no trailing `false` bit. -/
theorem natToBinMin_noTrailingFalse : ∀ n : Nat, NoTrailingFalse (natToBinMin n)
  | 0 => by simp [natToBinMin, NoTrailingFalse]
  | n + 1 => incLsb_noTrailingFalse _ (natToBinMin_noTrailingFalse n)

/-- Exact length bound `(natToBinMin n).length ≤ n`. -/
theorem natToBinMin_length_le : ∀ n : Nat, (natToBinMin n).length ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => le_trans (incLsb_length_le _) (Nat.add_le_add_right (natToBinMin_length_le n) 1)

/-- Tight logarithmic length bound: `(natToBinMin n).length ≤ Nat.log2 (n + 1) + 1`. -/
theorem natToBinMin_length_le_log2 (n : Nat) : (natToBinMin n).length ≤ Nat.log2 (n + 1) + 1 := by
  by_cases hn : n = 0
  · subst hn; simp [natToBinMin]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hlt : n < 2 ^ (Nat.log2 n + 1) := lt_two_pow_log2_succ n
    have hrec : ∀ w : Word, NoTrailingFalse w → w ≠ [] → 2 ^ (w.length - 1) ≤ wordToNat w := by
      intro w
      induction w with
      | nil => intro _ hne; exact absurd rfl hne
      | cons b tl ih =>
          intro hnt _
          cases tl with
          | nil =>
              cases b with
              | false => simp [NoTrailingFalse] at hnt
              | true => simp [wordToNat]
          | cons c cs =>
              have hnt' : NoTrailingFalse (c :: cs) := by
                simpa [NoTrailingFalse, List.getLast?_cons_cons] using hnt
              have hsub := ih hnt' (List.cons_ne_nil _ _)
              simp only [List.length_cons, Nat.add_sub_cancel, wordToNat] at hsub ⊢
              rw [Nat.pow_succ]
              cases b <;> omega
    by_cases hnil : natToBinMin n = []
    · rw [hnil]; exact Nat.zero_le _
    · have hge := hrec (natToBinMin n) (natToBinMin_noTrailingFalse n) hnil
      rw [wordToNat_natToBinMin] at hge
      have hlt2 : 2 ^ ((natToBinMin n).length - 1) < 2 ^ (Nat.log2 n + 1) :=
        Nat.lt_of_le_of_lt hge hlt
      have hexp := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt2
      have hlog : Nat.log2 n ≤ Nat.log2 (n + 1) := log2_mono (Nat.le_succ n)
      omega

/-- `stripTrailingFalse w = natToBinMin n ↔ n = wordToNat w`. -/
theorem stripTrailingFalse_eq_natToBinMin_iff (w : Word) (n : Nat) :
    stripTrailingFalse w = natToBinMin n ↔ n = wordToNat w := by
  constructor
  · intro h
    have := congrArg wordToNat h
    simpa only [wordToNat_stripTrailingFalse, wordToNat_natToBinMin] using this.symm
  · intro h
    refine wordToNat_inj_of_noTrailingFalse
      (stripTrailingFalse_noTrailingFalse w) (natToBinMin_noTrailingFalse n) ?_
    simp [h]

private def incLsbFoldStep (b : Bool) (acc : Word) : Word :=
  let carry := fstWord acc
  let revOut := sndWord acc
  if carry.isEmpty then pairWord [] (b :: revOut)
  else if b then pairWord [true] (false :: revOut)
  else pairWord [] (true :: revOut)

private theorem incLsbFold_spec_noCarry :
    ∀ (w revOut : Word),
      w.foldl (fun a b => incLsbFoldStep b a) (pairWord [] revOut) =
        pairWord [] (w.reverse ++ revOut)
  | [], revOut => rfl
  | b :: bs, revOut => by
      rw [List.foldl_cons]
      have hst : incLsbFoldStep b (pairWord [] revOut) = pairWord [] (b :: revOut) := by
        simp [incLsbFoldStep]
      rw [hst, incLsbFold_spec_noCarry bs (b :: revOut)]
      simp [List.reverse_cons, List.append_assoc]

private theorem incLsbFold_spec_carry :
    ∀ (w revOut : Word),
      let r := w.foldl (fun a b => incLsbFoldStep b a) (pairWord [true] revOut)
      (if (fstWord r).isEmpty then sndWord r else true :: sndWord r) =
        (incLsb w).reverse ++ revOut
  | [], revOut => by simp [incLsb]
  | false :: bs, revOut => by
      dsimp only
      rw [List.foldl_cons]
      have hst : incLsbFoldStep false (pairWord [true] revOut) = pairWord [] (true :: revOut) := by
        simp [incLsbFoldStep]
      rw [hst, incLsbFold_spec_noCarry bs (true :: revOut)]
      simp [incLsb, List.reverse_cons, List.append_assoc]
  | true :: bs, revOut => by
      dsimp only
      rw [List.foldl_cons]
      have hst : incLsbFoldStep true (pairWord [true] revOut) = pairWord [true] (false :: revOut) := by
        simp [incLsbFoldStep]
      rw [hst]
      have ih := incLsbFold_spec_carry bs (false :: revOut)
      simpa [incLsb, List.reverse_cons, List.append_assoc] using ih

/-- LSB-first binary increment `incLsb` lies in `CorePolyTimeFn`. -/
theorem core_incLsb : CorePolyTimeFn incLsb := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    let st := sndWord acc
    if rem.isEmpty then acc
    else pairWord rem.tail (incLsbFoldStep (rem.headD false) st)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hst := core_snd_of hacc
  have hcar := core_fst_of hst
  have hrev := core_snd_of hst
  have hbit := core_headBit_of hrem
  have hstStep : CorePolyTimeFn (fun p =>
      incLsbFoldStep ((fstWord (fstWord (sndWord p))).headD false) (sndWord (fstWord (sndWord p)))) :=
    (core_ite (core_isNil_of hcar)
      (core_pair (core_const [])
        (core_ite hbit (core_consBit_of hrev true) (core_consBit_of hrev false)))
      (core_ite hbit
        (core_pair (core_const [true]) (core_consBit_of hrev false))
        (core_pair (core_const []) (core_consBit_of hrev true)))).of_eq fun p => by
      unfold incLsbFoldStep
      cases fstWord (fstWord (sndWord p)) with
      | nil =>
          cases fstWord (sndWord (fstWord (sndWord p))) <;> rfl
      | cons b _ =>
          cases fstWord (sndWord (fstWord (sndWord p))) <;> cases b <;> rfl
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem) hstStep)).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (sndWord p)) <;> rfl
  let Inv : Word → Word → Prop := fun u acc =>
    ∃ rem car revOut, acc = pairWord rem (pairWord car revOut) ∧
      car.length ≤ 1 ∧ rem.length + revOut.length = u.length
  have hloop := core_loopBits_bounded core_id
    (core_pair core_id (core_pair (core_const [true]) (core_const [])))
    hstep Inv 6 1
    (fun u => ⟨u, [true], [], rfl, Nat.le_refl 1, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, car, revOut, hacc, hcar_le, hlen⟩ => by
      subst hacc
      refine ⟨by rw [pairWord_length, pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil =>
          exact ⟨[], car, revOut, by simp [step], hcar_le, hlen⟩
      | cons b rs =>
          simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons, incLsbFoldStep]
          cases car with
          | nil =>
              exact ⟨rs, [], b :: revOut, by simp, Nat.zero_le 1, by simp at hlen ⊢; omega⟩
          | cons _ _ =>
              cases b with
              | true =>
                  exact ⟨rs, [true], false :: revOut, by simp, Nat.le_refl 1, by simp at hlen ⊢; omega⟩
              | false =>
                  exact ⟨rs, [], true :: revOut, by simp, Nat.zero_le 1, by simp at hlen ⊢; omega⟩)
  have hfold : ∀ (xs rem st u : Word), rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord rem st) =
        pairWord [] (rem.foldl (fun a b => incLsbFoldStep b a) st) := by
    intro xs
    induction xs with
    | nil =>
        intro rem st u h
        cases rem with
        | nil => rfl
        | cons _ _ => simp at h
    | cons _ xs ih =>
        intro rem st u h
        cases rem with
        | nil => simp at h
        | cons b rs =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
            exact ih rs (incLsbFoldStep b st) u (Nat.succ.inj h)
  have hr := core_snd_of hloop
  have hfin := core_comp core_reverse_word
    (core_ite (core_isNil_of (core_fst_of hr)) (core_snd_of hr) (core_consBit_of (core_snd_of hr) true))
  exact hfin.of_eq fun w => by
    have hf := congrArg sndWord (hfold w w (pairWord [true] []) w rfl)
    simp only [sndWord_pairWord] at hf
    have hc := incLsbFold_spec_carry w []
    dsimp only at hc
    rw [hf]
    cases hfst : (fstWord (w.foldl (fun a b => incLsbFoldStep b a) (pairWord [true] []))).isEmpty with
    | true =>
        simp only [hfst, ↓reduceIte] at hc
        change (if ([true].head? == some true) then
            sndWord (w.foldl (fun a b => incLsbFoldStep b a) (pairWord [true] []))
          else true :: sndWord (w.foldl (fun a b => incLsbFoldStep b a) (pairWord [true] []))).reverse = incLsb w
        simp only [List.head?_cons, beq_self_eq_true, ↓reduceIte, hc, List.append_nil, List.reverse_reverse]
    | false =>
        simp only [hfst, Bool.false_eq_true, ↓reduceIte] at hc
        change (if ([false].head? == some true) then
            sndWord (w.foldl (fun a b => incLsbFoldStep b a) (pairWord [true] []))
          else true :: sndWord (w.foldl (fun a b => incLsbFoldStep b a) (pairWord [true] []))).reverse = incLsb w
        simp only [List.head?_cons, show (some false == some true) = false by rfl,
          Bool.false_eq_true, ↓reduceIte, hc, List.append_nil, List.reverse_reverse]

/-- Computing `natToBinMin x.length` from `x` lies in `CorePolyTimeFn`. -/
theorem core_lenToBin : CorePolyTimeFn (fun x : Word => natToBinMin x.length) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    let cur := sndWord acc
    if rem.isEmpty then acc else pairWord rem.tail (incLsb cur)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hcur := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem) (core_comp core_incLsb hcur))).of_eq
      fun p => by dsimp only [step]; cases fstWord (fstWord (sndWord p)) <;> rfl
  let Inv : Word → Word → Prop := fun u acc =>
    ∃ rem cur, acc = pairWord rem cur ∧ rem.length + cur.length ≤ u.length
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep Inv 3 1
    (fun u => ⟨u, [], rfl, by simp⟩)
    (fun u _ acc ⟨rem, cur, hacc, hl⟩ => by
      subst hacc
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], cur, by simp [step], hl⟩
      | cons _ rs =>
          have hinc := incLsb_length_le cur
          exact ⟨rs, incLsb cur, by simp [step], by simp at hl ⊢; omega⟩)
  have hfold : ∀ (xs rem cur u : Word), rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord rem cur) =
        pairWord [] (Nat.rec cur (fun _ ih => incLsb ih) xs.length) := by
    intro xs
    induction xs with
    | nil =>
        intro rem cur u h
        cases rem with
        | nil => rfl
        | cons _ _ => simp at h
    | cons _ xs ih =>
        intro rem cur u h
        cases rem with
        | nil => simp at h
        | cons _ rs =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            rw [ih rs (incLsb cur) u (Nat.succ.inj h)]
            have hrec : ∀ (n : Nat) (c : Word),
                (Nat.rec (incLsb c) (fun _ ih => incLsb ih) n : Word) =
                  incLsb (Nat.rec c (fun _ ih => incLsb ih) n) := by
              intro n
              induction n with
              | zero => intro _; rfl
              | succ k ihk => intro c; exact congrArg incLsb (ihk c)
            simp only [List.length_cons, hrec]
  have hnat : ∀ n : Nat, (Nat.rec ([] : Word) (fun _ ih => incLsb ih) n : Word) = natToBinMin n := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih => exact congrArg incLsb ih
  exact (core_snd_of hloop).of_eq fun x => by
    have hf := congrArg sndWord (hfold x x [] x rfl)
    simp only [sndWord_pairWord, hnat] at hf
    exact hf

/-- Stripping leading `false` bits lies in `CorePolyTimeFn`. -/
theorem core_dropLeadingFalse : CorePolyTimeFn dropLeadingFalse := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    if acc.isEmpty then acc
    else if acc.headD false then acc
    else acc.tail
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hacc) hacc
      (core_ite (core_headBit_of hacc) hacc (core_tailW_of hacc))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (sndWord p) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id core_id hstep
    (fun u acc => acc.length ≤ u.length) 1 1
    (fun _ => Nat.le_refl _)
    (fun u _ acc hacc => ⟨by rw [Nat.one_mul, Nat.pow_one]; omega, by
      dsimp only [step]
      cases acc with
      | nil => exact hacc
      | cons b _ => cases b <;> simp at hacc ⊢ <;> omega⟩)
  have hfold : ∀ (xs acc u : Word), acc.length ≤ xs.length →
      xs.foldl (fun a b => step b a u) acc = dropLeadingFalse acc := by
    intro xs
    induction xs with
    | nil =>
        intro acc u h
        cases acc with
        | nil => rfl
        | cons _ _ => simp at h
    | cons _ xs ih =>
        intro acc u h
        cases acc with
        | nil =>
            simp only [List.foldl_cons, step, List.isEmpty_nil, ↓reduceIte]
            exact ih [] u (Nat.zero_le _)
        | cons b tl =>
            cases b with
            | true =>
                have hfix : ∀ (ys : Word), ys.foldl (fun a b => step b a u) (true :: tl) = true :: tl := by
                  intro ys
                  induction ys with
                  | nil => rfl
                  | cons _ ys ihy => simp only [List.foldl_cons, step, List.isEmpty_cons,
                      Bool.false_eq_true, ↓reduceIte, List.headD_cons]; exact ihy
                simpa [dropLeadingFalse] using hfix (true :: xs)
            | false =>
                simp only [List.foldl_cons, step, List.isEmpty_cons, Bool.false_eq_true,
                  ↓reduceIte, List.headD_cons, List.tail_cons, dropLeadingFalse]
                exact ih tl u (by simpa using h)
  exact hloop.of_eq fun x => hfold x x x (Nat.le_refl _)

/-- Stripping trailing `false` bits lies in `CorePolyTimeFn`. -/
theorem core_stripTrailingFalse : CorePolyTimeFn stripTrailingFalse :=
  (core_comp core_reverse_word (core_comp core_dropLeadingFalse core_reverse_word)).of_eq fun _ => rfl

/-- Testing `y.length = wordToNat nBits` on `pairWord y nBits` lies in `CorePolyTimeFn`. -/
theorem core_lenEqWordToNat :
    CorePolyTimeFn (fun z : Word => [decide ((fstWord z).length = wordToNat (sndWord z))]) :=
  (core_eq (core_comp core_stripTrailingFalse core_snd) (core_comp core_lenToBin core_fst)).of_eq fun z => by
    have h := stripTrailingFalse_eq_natToBinMin_iff (sndWord z) (fstWord z).length
    by_cases heq : (fstWord z).length = wordToNat (sndWord z)
    · simp [heq, h.mpr heq]
    · have hne : stripTrailingFalse (sndWord z) ≠ natToBinMin (fstWord z).length := fun hc => heq (h.mp hc)
      simp [heq, beq_false_of_ne hne]

/-- Canonical 1-bit or empty encoding of `Option Bool`: `none => []`, `some b => [b]`. -/
def encodeOptBool : Option Bool → Word
  | none => []
  | some b => [b]

/-- `encodeOptBool` is injective. -/
theorem encodeOptBool_inj {a b : Option Bool} (h : encodeOptBool a = encodeOptBool b) : a = b := by
  cases a <;> cases b <;> simp [encodeOptBool] at h ⊢
  exact h

/-- Canonical encoding of `Option Word`: `none => []`, `some w => true :: w`. -/
def encodeOptWord : Option Word → Word
  | none => []
  | some w => true :: w

/-- `encodeOptWord` is injective. -/
theorem encodeOptWord_inj {a b : Option Word} (h : encodeOptWord a = encodeOptWord b) : a = b := by
  cases a <;> cases b <;> simp [encodeOptWord] at h ⊢
  exact h

/-! ## Section 3: Universal Clocked `BinaryMachine` Execution on Raw Bitstrings -/

/-- Execute `t` universal ticks of raw encoded `BinaryMachine` program `code` on input `arg`. -/
def runBMCodeCfg (code arg : Word) (t : Nat) : Word :=
  (List.replicate t true).foldl (fun cfg _ => univTickW cfg code) (encCfg (BinaryMachine.initial arg))

/-- Extract the contiguous binary word starting at the tape head of an encoded configuration. -/
def extractCfgWord (cfgW : Word) : Word :=
  let hr := fstWord (sndWord (sndWord cfgW)) ++ sndWord (sndWord (sndWord cfgW))
  (sndWord (hr.foldl (fun a b => readPrefixStep b a hr) (pairWord hr []))).reverse

/-- Universal clocked transducer evaluator on raw bitstring `code`, input `arg`, and budget `t`:
returns `some w` iff `code` reaches a halt cell (`[false]`) within `t` ticks. -/
def evalBMCodeOutput (code arg : Word) (t : Nat) : Option Word :=
  let cfgW := runBMCodeCfg code arg t
  if lookupBMCellW cfgW code == [false] then some (extractCfgWord cfgW) else none

/-- Universal clocked three-valued decider on raw bitstring `code`, input `arg`, and budget `t`:
returns `some true` on halting with head `true`, `some false` on halting with head `false`, and
`none` on halting with blank head or not halting within `t` ticks. -/
def evalBMCodeDecision (code arg : Word) (t : Nat) : Option Bool :=
  let cfgW := runBMCodeCfg code arg t
  if lookupBMCellW cfgW code == [false] then
    let hd := fstWord (sndWord (sndWord cfgW))
    if hd == encSym (some true) then some true
    else if hd == encSym (some false) then some false
    else none
  else none

private theorem runBMCodeCfg_zero (code arg : Word) :
    runBMCodeCfg code arg 0 = encCfg (BinaryMachine.initial arg) := rfl

private theorem runBMCodeCfg_succ (code arg : Word) (t : Nat) :
    runBMCodeCfg code arg (t + 1) = univTickW (runBMCodeCfg code arg t) code := by
  unfold runBMCodeCfg
  rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem univTickW_of_halt {cfgW code : Word} (h : lookupBMCellW cfgW code == [false]) :
    univTickW cfgW code = cfgW := by
  have heq : lookupBMCellW cfgW code = [false] := beq_iff_eq.mp h
  unfold univTickW
  rw [heq]
  rfl

/-- Once a raw bitstring program reaches a halt cell at step `t`, every subsequent step fixes the
encoded configuration unconditionally. -/
theorem runBMCodeCfg_halt_fixed {code arg : Word} {t₁ t₂ : Nat}
    (hh : lookupBMCellW (runBMCodeCfg code arg t₁) code == [false]) (hle : t₁ ≤ t₂) :
    runBMCodeCfg code arg t₂ = runBMCodeCfg code arg t₁ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => simp
  | succ k ih =>
      rw [← Nat.add_assoc, runBMCodeCfg_succ, ih]
      exact univTickW_of_halt hh

/-- Unconditional step-budget monotonicity of `evalBMCodeOutput` for every raw bitstring `code`. -/
theorem evalBMCodeOutput_mono {code arg : Word} {t₁ t₂ : Nat} {w : Word}
    (h : evalBMCodeOutput code arg t₁ = some w) (hle : t₁ ≤ t₂) :
    evalBMCodeOutput code arg t₂ = some w := by
  unfold evalBMCodeOutput at h ⊢
  dsimp only at h ⊢
  split_ifs at h with hh
  have hfix := runBMCodeCfg_halt_fixed hh hle
  rw [hfix, hh]
  exact h

/-- Single-valuedness of `evalBMCodeOutput` across arbitrary step budgets. -/
theorem evalBMCodeOutput_det {code arg : Word} {t₁ t₂ : Nat} {w₁ w₂ : Word}
    (h₁ : evalBMCodeOutput code arg t₁ = some w₁)
    (h₂ : evalBMCodeOutput code arg t₂ = some w₂) : w₁ = w₂ := by
  rcases Nat.le_total t₁ t₂ with hle | hle
  · exact Option.some.inj ((evalBMCodeOutput_mono h₁ hle).symm.trans h₂)
  · exact Option.some.inj (h₁.symm.trans (evalBMCodeOutput_mono h₂ hle))

/-- Unconditional step-budget monotonicity of `evalBMCodeDecision` for every raw bitstring `code`. -/
theorem evalBMCodeDecision_mono {code arg : Word} {t₁ t₂ : Nat} {b : Bool}
    (h : evalBMCodeDecision code arg t₁ = some b) (hle : t₁ ≤ t₂) :
    evalBMCodeDecision code arg t₂ = some b := by
  unfold evalBMCodeDecision at h ⊢
  dsimp only at h ⊢
  cases hh : (lookupBMCellW (runBMCodeCfg code arg t₁) code == [false]) with
  | false => simp [hh] at h
  | true =>
      have hfix := runBMCodeCfg_halt_fixed hh hle
      rw [hfix, hh]
      simpa [hh] using h

/-- Single-valuedness of `evalBMCodeDecision` across arbitrary step budgets. -/
theorem evalBMCodeDecision_det {code arg : Word} {t₁ t₂ : Nat} {b₁ b₂ : Bool}
    (h₁ : evalBMCodeDecision code arg t₁ = some b₁)
    (h₂ : evalBMCodeDecision code arg t₂ = some b₂) : b₁ = b₂ := by
  rcases Nat.le_total t₁ t₂ with hle | hle
  · exact Option.some.inj ((evalBMCodeDecision_mono h₁ hle).symm.trans h₂)
  · exact Option.some.inj (h₁.symm.trans (evalBMCodeDecision_mono h₂ hle))

private theorem foldl_sndWord_encodeWordList_local :
    ∀ (q : Nat) (ws : List Word),
      (List.replicate q true).foldl (fun rem _ => sndWord rem) (encodeWordList ws) =
        encodeWordList (ws.drop q)
  | 0, ws => by simp
  | q + 1, [] => by
      simp only [List.replicate_succ, List.foldl_cons, encodeWordList,
        show sndWord [] = [] from rfl, List.drop_nil]
      simpa only [encodeWordList, List.drop_nil] using foldl_sndWord_encodeWordList_local q []
  | q + 1, w :: ws => by
      simp only [List.replicate_succ, List.foldl_cons, encodeWordList, sndWord_pairWord,
        List.drop_succ_cons]
      exact foldl_sndWord_encodeWordList_local q ws

private theorem lookupBMRowW_enc_local (p : BinaryMachine.Program) (q : Nat) :
    lookupBMRowW (List.replicate q true) (encBMProg p) =
      match p[q]? with | none => [] | some row => encBMRow p.length row := by
  unfold lookupBMRowW encBMProg
  rw [foldl_sndWord_encodeWordList_local, ← List.map_drop]
  cases h : p.drop q with
  | nil =>
      have hge : p.length ≤ q := List.drop_eq_nil_iff.mp h
      simp [List.getElem?_eq_none hge, encodeWordList]; rfl
  | cons row rest =>
      have hlt : q < p.length := by
        by_contra hn
        have := List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hn)
        rw [this] at h; cases h
      have hget : p[q]? = some row := by
        have := List.drop_eq_getElem_cons hlt
        rw [this] at h; injection h with heq
        rw [List.getElem?_eq_getElem hlt, heq]
      simp [hget, encodeWordList]

private theorem lookupBMCellW_enc_local (p : BinaryMachine.Program) (c : BinaryMachine.Config) :
    lookupBMCellW (encCfg c) (encBMProg p) = encBMCell p.length (BinaryMachine.lookup p c.1 c.2.2.1) := by
  unfold lookupBMCellW BinaryMachine.lookup
  simp only [encCfg, fstWord_pairWord, sndWord_pairWord, lookupBMRowW_enc_local]
  cases hq : p[c.1]? with
  | none =>
      rcases c.2.2.1 with _ | b
      · rfl
      · cases b <;> rfl
  | some row =>
      rcases c.2.2.1 with _ | b
      · simp [encSym, encBMRow]
      · cases b <;> simp [encSym, encBMRow]

private theorem univTickW_enc_local (p : BinaryMachine.Program) (c : BinaryMachine.Config) :
    univTickW (encCfg c) (encBMProg p) = encCfg (BinaryMachine.tick p (c, 0)).1 := by
  unfold univTickW
  rw [lookupBMCellW_enc_local]
  unfold BinaryMachine.tick BinaryMachine.step
  cases hl : BinaryMachine.lookup p c.1 c.2.2.1 with
  | none => simp [encBMCell]
  | some ins =>
      rcases ins with ⟨q', op⟩
      simp only [Option.bind_some, encBMCell]
      by_cases h0 : op = 0
      · subst h0; simp [BinaryMachine.action]
      · simp only [h0, ↓reduceIte]
        by_cases hv : q' < p.length ∧ 1 ≤ op ∧ op ≤ 5
        · simp only [hv, and_self, ↓reduceIte, List.head?_cons, beq_self_eq_true, List.tail_cons,
            fstWord_pairWord, sndWord_pairWord, encCfg]
          have h1 : op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 := by omega
          rcases h1 with rfl | rfl | rfl | rfl | rfl <;>
            simp [BinaryMachine.action, leftTapeW_enc, rightTapeW_enc, writeTapeW_enc]
        · simp only [hv, ↓reduceIte, List.head?_nil,
            show (none == some true) = false by rfl, Bool.false_eq_true]
          by_cases hlt : q' < p.length
          · have hbad : op < 1 ∨ 5 < op := by
              by_cases h1 : 1 ≤ op
              · right; by_contra h5; exact hv ⟨hlt, h1, by omega⟩
              · left; omega
            have hne : op ≠ 1 ∧ op ≠ 2 ∧ op ≠ 3 ∧ op ≠ 4 ∧ op ≠ 5 := by omega
            have hact : BinaryMachine.action op c.2 = none := by simp [BinaryMachine.action, hne]
            simp [hlt, hact]
          · simp [hlt]

/-- Exact lockstep soundness of `runBMCodeCfg` on `encBMProg p`. -/
theorem runBMCodeCfg_encBMProg (p : BinaryMachine.Program) (arg : Word) (t : Nat) :
    runBMCodeCfg (encBMProg p) arg t =
      encCfg (BinaryMachine.boundedRun p t (BinaryMachine.initial arg)).1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [runBMCodeCfg_succ, ih, univTickW_enc_local]
      rw [← tick_fst_indep p _ (BinaryMachine.boundedRun p t (BinaryMachine.initial arg)).2,
        ← BinaryMachine.boundedRun_succ]

private theorem encBMCell_eq_halt_iff (p : BinaryMachine.Program) (c : BinaryMachine.Config) :
    (encBMCell p.length (BinaryMachine.lookup p c.1 c.2.2.1) == [false]) = isHaltConfig p c := by
  unfold isHaltConfig
  cases hl : BinaryMachine.lookup p c.1 c.2.2.1 with
  | none => rfl
  | some ins =>
      rcases ins with ⟨q', op⟩
      unfold encBMCell
      by_cases h0 : op = 0
      · subst h0; simp
      · simp only [h0, ↓reduceIte, beq_false_of_ne h0]
        split_ifs <;> rfl

/-- Exact soundness of `evalBMCodeOutput` on `encBMProg p`: agrees verbatim with `evalTransducer`. -/
theorem evalBMCodeOutput_encBMProg (p : BinaryMachine.Program) (arg : Word) (t : Nat) :
    evalBMCodeOutput (encBMProg p) arg t = evalTransducer p arg t := by
  unfold evalBMCodeOutput evalTransducer haltWordOutput
  dsimp only
  rw [runBMCodeCfg_encBMProg, lookupBMCellW_enc_local, encBMCell_eq_halt_iff]
  set final := (BinaryMachine.boundedRun p t (BinaryMachine.initial arg)).1
  cases hh : isHaltConfig p final with
  | false => simp
  | true =>
      simp only [↓reduceIte, Option.some.injEq]
      unfold extractCfgWord
      dsimp only
      have hst : fstWord (sndWord (sndWord (encCfg final))) ++
          sndWord (sndWord (sndWord (encCfg final))) =
          encSymList (final.2.2.1 :: final.2.2.2) := by
        simp [encCfg, encSymList]
      rw [hst]
      rw [foldl_readPrefixStep_enc (final.2.2.1 :: final.2.2.2) _ [] _
        (by rw [encSymList_length]; omega)]
      simp only [sndWord_pairWord, List.append_nil, List.reverse_reverse]
      rfl

/-- Exact soundness of `evalBMCodeDecision` on `encBMProg p`: agrees verbatim with
`BinaryMachine.evaluate`. -/
theorem evalBMCodeDecision_encBMProg (p : BinaryMachine.Program) (arg : Word) (t : Nat) :
    evalBMCodeDecision (encBMProg p) arg t = BinaryMachine.evaluate p arg t := by
  unfold evalBMCodeDecision BinaryMachine.evaluate BinaryMachine.haltOutput
  dsimp only
  rw [runBMCodeCfg_encBMProg, lookupBMCellW_enc_local, encBMCell_eq_halt_iff]
  set final := (BinaryMachine.boundedRun p t (BinaryMachine.initial arg)).1
  unfold isHaltConfig
  cases hl : BinaryMachine.lookup p final.1 final.2.2.1 with
  | none => simp
  | some ins =>
      rcases ins with ⟨q', op⟩
      simp only [Option.bind_some]
      by_cases h0 : op = 0
      · subst h0
        simp only [beq_self_eq_true, ↓reduceIte, encCfg, fstWord_pairWord, sndWord_pairWord]
        cases hs : final.2.2.1 with
        | none => rfl
        | some b => cases b <;> rfl
      · simp [h0]

/-- `lookupBMRowW` lies in `CorePolyTimeFn`. -/
theorem core_lookupBMRowW_pub :
    CorePolyTimeFn (fun z => lookupBMRowW (fstWord z) (sndWord z)) := by
  let Inv : Word → Word → Prop := fun u acc => acc.length ≤ (sndWord u).length
  have hloop := core_loopBits_bounded core_fst core_snd (core_snd_of (core_fst_of core_snd)) Inv 1 1
    (fun _ => Nat.le_refl _)
    (fun u _ acc hacc =>
      ⟨le_trans hacc (le_trans (sndWord_length_le u) (by rw [Nat.one_mul, Nat.pow_one]; omega)),
       le_trans (sndWord_length_le acc) hacc⟩)
  exact core_fst_of hloop

/-- `lookupBMCellW` lies in `CorePolyTimeFn`. -/
theorem core_lookupBMCellW_pub :
    CorePolyTimeFn (fun z => lookupBMCellW (fstWord z) (sndWord z)) := by
  have hrow := core_comp core_lookupBMRowW_pub (core_pair (core_fst_of core_fst) core_snd)
  have hhd := core_fst_of (core_snd_of (core_snd_of core_fst))
  exact (core_iteBool (core_eq hhd (core_const (encSym none))) (core_fst_of hrow)
    (core_iteBool (core_eq hhd (core_const (encSym (some false)))) (core_fst_of (core_snd_of hrow))
      (core_iteBool (core_eq hhd (core_const (encSym (some true))))
        (core_snd_of (core_snd_of hrow)) (core_const [])))).of_eq fun z => by
    simp [lookupBMCellW]

/-- `univTickW` lies in `CorePolyTimeFn`. -/
theorem core_univTickW_pub :
    CorePolyTimeFn (fun z => univTickW (fstWord z) (sndWord z)) := by
  have hcell := core_lookupBMCellW_pub
  have hbody := core_tailW_of hcell
  have hq' := core_fst_of hbody
  have hop := core_snd_of hbody
  have htW := core_snd_of core_fst
  exact core_ite hcell
    (core_iteBool (core_eq hop (core_const [true])) (core_pair hq' (core_comp core_leftTapeW htW))
      (core_iteBool (core_eq hop (core_const [true, true])) (core_pair hq' (core_comp core_rightTapeW htW))
        (core_iteBool (core_eq hop (core_const [true, true, true]))
          (core_pair hq' (core_comp (core_writeTapeW none) htW))
          (core_iteBool (core_eq hop (core_const [true, true, true, true]))
            (core_pair hq' (core_comp (core_writeTapeW (some false)) htW))
            (core_iteBool (core_eq hop (core_const [true, true, true, true, true]))
              (core_pair hq' (core_comp (core_writeTapeW (some true)) htW)) core_fst)))))
    core_fst

private theorem lookupBMCellW_length_le_local (cfgW code : Word) :
    (lookupBMCellW cfgW code).length ≤ code.length := by
  have hfold : ∀ (xs acc : Word), (xs.foldl (fun rem _ => sndWord rem) acc).length ≤ acc.length := by
    intro xs
    induction xs with
    | nil => intro acc; exact le_rfl
    | cons _ xs ih => intro acc; exact le_trans (ih _) (sndWord_length_le acc)
  have hrow : (lookupBMRowW (fstWord cfgW) code).length ≤ code.length :=
    le_trans (fstWord_length_le _) (hfold _ _)
  unfold lookupBMCellW
  dsimp only
  split_ifs
  · exact le_trans (fstWord_length_le _) hrow
  · exact le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _) hrow)
  · exact le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _) hrow)
  · exact Nat.zero_le _

private theorem popSymW_len_local (w : Word) :
    (popSymW w).1.length = 2 ∧ (popSymW w).2.length ≤ w.length := by
  unfold popSymW
  split_ifs
  · exact ⟨rfl, Nat.zero_le _⟩
  · refine ⟨rfl, ?_⟩
    cases w with
    | nil => rfl
    | cons _ r => cases r with | nil => simp | cons _ _ => simp; omega

private theorem univTickW_shape_local (qW l h r code : Word) (hq : qW.length ≤ code.length) :
    ∃ q'W l' h' r',
      univTickW (pairWord qW (pairWord l (pairWord h r))) code =
        pairWord q'W (pairWord l' (pairWord h' r')) ∧
      q'W.length ≤ code.length ∧
      l'.length + h'.length + r'.length ≤ l.length + h.length + r.length + 2 := by
  unfold univTickW
  simp only [sndWord_pairWord]
  set cell := lookupBMCellW (pairWord qW (pairWord l (pairWord h r))) code
  have hcl : cell.length ≤ code.length := lookupBMCellW_length_le_local _ _
  have hq' : (fstWord cell.tail).length ≤ code.length :=
    le_trans (fstWord_length_le _)
      (le_trans (by cases cell with | nil => exact Nat.le_refl 0 | cons _ _ => exact Nat.le_succ _) hcl)
  have hwr (sym : BinaryMachine.Symbol) :
      ∃ q'W l' h' r',
        pairWord (fstWord cell.tail) (writeTapeW sym (pairWord l (pairWord h r))) =
          pairWord q'W (pairWord l' (pairWord h' r')) ∧
        q'W.length ≤ code.length ∧
        l'.length + h'.length + r'.length ≤ l.length + h.length + r.length + 2 :=
    ⟨fstWord cell.tail, l, encSym sym, r, by simp only [writeTapeW, fstWord_pairWord, sndWord_pairWord], hq',
      by rcases sym with _ | (_ | _) <;> (simp [encSym]; omega)⟩
  split_ifs
  · refine ⟨fstWord cell.tail, (popSymW l).2, (popSymW l).1, h ++ r,
      by simp only [leftTapeW, fstWord_pairWord, sndWord_pairWord], hq',
      by have := popSymW_len_local l; simp only [List.length_append]; omega⟩
  · refine ⟨fstWord cell.tail, h ++ l, (popSymW r).1, (popSymW r).2,
      by simp only [rightTapeW, fstWord_pairWord, sndWord_pairWord], hq',
      by have := popSymW_len_local r; simp only [List.length_append]; omega⟩
  · exact hwr none
  · exact hwr (some false)
  · exact hwr (some true)
  · exact ⟨qW, l, h, r, rfl, hq, Nat.le_add_right _ 2⟩
  · exact ⟨qW, l, h, r, rfl, hq, Nat.le_add_right _ 2⟩

/-- Universal `runBMCodeCfg` parameterized by ANY `CorePolyTimeFn` unary budget `fbud` lies in
`CorePolyTimeFn`. -/
theorem core_runBMCodeCfg {fc fa fbud : Word → Word}
    (hc : CorePolyTimeFn fc) (ha : CorePolyTimeFn fa) (hbud : CorePolyTimeFn fbud) :
    CorePolyTimeFn (fun x => runBMCodeCfg (fc x) (fa x) (fbud x).length) := by
  rcases hc with ⟨wc⟩
  rcases ha with ⟨wa⟩
  rcases hbud with ⟨wb⟩
  have hc' : CorePolyTimeFn fc := ⟨wc⟩
  have ha' : CorePolyTimeFn fa := ⟨wa⟩
  have hbud' : CorePolyTimeFn fbud := ⟨wb⟩
  let step : Bool → Word → Word → Word := fun _ acc x =>
    let rem := fstWord acc
    let cfgW := sndWord acc
    if rem.isEmpty then acc else pairWord rem.tail (univTickW cfgW (fc x))
  have hacc := core_fst_of core_snd
  have hx := core_snd_of core_snd
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of (core_fst_of hacc)) hacc
      (core_pair (core_tailW_of (core_fst_of hacc))
        (core_comp core_univTickW_pub (core_pair (core_snd_of hacc) (core_comp hc' hx))))).of_eq fun p => by
      simp [step]
  let kB := max (max wc.deg wa.deg) wb.deg
  let cB := 10 * wb.coeff + 2 * wc.coeff + 8 * wa.coeff + 20
  let Inv : Word → Word → Prop := fun x acc =>
    ∃ rem qW l h r,
      rem.length ≤ (fbud x).length ∧
      acc = pairWord rem (pairWord qW (pairWord l (pairWord h r))) ∧
      qW.length ≤ (fc x).length ∧
      l.length + h.length + r.length ≤ 2 * (fa x).length + 2 + 2 * ((fbud x).length - rem.length)
  have hinit := core_pair hbud' (core_comp core_initCfgW ha')
  have hloop := core_loopBits_bounded hbud' hinit hstep Inv cB kB
    (fun x => by
      refine ⟨fbud x, [], [], encSym ((fa x).map some |>.head?.getD none),
        encSymList ((fa x).map some |>.tail), Nat.le_refl _, rfl, Nat.zero_le _, ?_⟩
      cases fa x with
      | nil => simp [encSym, encSymList_length]
      | cons b _ => cases b <;> (simp [encSym, encSymList_length]; omega))
    (fun x _ acc ⟨rem, qW, l, h, r, hrem, hacc, hq, hlhr⟩ => by
      subst hacc
      constructor
      · have hn : 1 ≤ x.length + 1 := Nat.succ_pos _
        have hfc : (fc x).length ≤ wc.coeff * (x.length + 1) ^ kB :=
          (wc.toPolyWitness.len_le x).trans (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right hn (le_trans (le_max_left _ _) (le_max_left _ _))))
        have hfa : (fa x).length ≤ wa.coeff * (x.length + 1) ^ kB :=
          (wa.toPolyWitness.len_le x).trans (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right hn (le_trans (le_max_right _ _) (le_max_left _ _))))
        have hfb : (fbud x).length ≤ wb.coeff * (x.length + 1) ^ kB :=
          (wb.toPolyWitness.len_le x).trans (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right hn (le_max_right _ _)))
        have h1kB : 1 ≤ (x.length + 1) ^ kB := Nat.one_le_pow kB _ hn
        simp only [pairWord_length]
        dsimp only [cB]
        simp only [Nat.add_mul, Nat.mul_assoc]
        omega
      · cases rem with
        | nil =>
            exact ⟨[], qW, l, h, r, hrem, by simp [step], hq, hlhr⟩
        | cons _ rs =>
            obtain ⟨q'W, l', h', r', hut, hq', hl'⟩ := univTickW_shape_local qW l h r (fc x) hq
            simp only [List.length_cons] at hrem hlhr
            refine ⟨rs, q'W, l', h', r', by omega, ?_, hq', by omega⟩
            simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons, hut])
  have hfold : ∀ (xs rem cfgW code : Word), rem.length = xs.length →
      xs.foldl (fun a _ => if (fstWord a).isEmpty then a else pairWord (fstWord a).tail (univTickW (sndWord a) code))
        (pairWord rem cfgW) =
      pairWord [] ((List.replicate xs.length true).foldl (fun c _ => univTickW c code) cfgW) := by
    intro xs
    induction xs with
    | nil =>
        intro rem cfgW code h
        cases rem with
        | nil => rfl
        | cons _ _ => simp at h
    | cons _ xs ih =>
        intro rem cfgW code h
        cases rem with
        | nil => simp at h
        | cons _ rs =>
            simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.length_cons, List.replicate_succ]
            exact ih rs (univTickW cfgW code) code (Nat.succ.inj h)
  exact (core_snd_of hloop).of_eq fun x => by
    have hf := congrArg sndWord (hfold (fbud x) (fbud x) (encCfg (BinaryMachine.initial (fa x))) (fc x) rfl)
    simpa only [sndWord_pairWord, runBMCodeCfg, step] using hf

/-- Universal `evalBMCodeOutput` parameterized by any `CorePolyTimeFn` unary budget `fbud` lies in
`CorePolyTimeFn`. -/
theorem core_evalBMCodeOutput_of_budget {fc fa fbud : Word → Word}
    (hc : CorePolyTimeFn fc) (ha : CorePolyTimeFn fa) (hbud : CorePolyTimeFn fbud) :
    CorePolyTimeFn (fun x => encodeOptWord (evalBMCodeOutput (fc x) (fa x) (fbud x).length)) := by
  have hcfg := core_runBMCodeCfg hc ha hbud
  have hcond := core_eq (core_comp core_lookupBMCellW_pub (core_pair hcfg hc)) (core_const [false])
  have hhr := core_append (core_fst_of (core_snd_of (core_snd_of hcfg)))
    (core_snd_of (core_snd_of (core_snd_of hcfg)))
  have hw := core_comp core_extractTapeWord hhr
  exact (core_iteBool hcond (core_consBit_of hw true) (core_const [])).of_eq fun x => by
    unfold evalBMCodeOutput encodeOptWord extractCfgWord
    dsimp only
    by_cases hc : (lookupBMCellW (runBMCodeCfg (fc x) (fa x) (fbud x).length) (fc x) == [false]) = true
    · simp [hc]
    · simp [hc]

/-- Universal `evalBMCodeDecision` parameterized by any `CorePolyTimeFn` unary budget `fbud` lies
in `CorePolyTimeFn`. -/
theorem core_evalBMCodeDecision_of_budget {fc fa fbud : Word → Word}
    (hc : CorePolyTimeFn fc) (ha : CorePolyTimeFn fa) (hbud : CorePolyTimeFn fbud) :
    CorePolyTimeFn (fun x => encodeOptBool (evalBMCodeDecision (fc x) (fa x) (fbud x).length)) := by
  have hcfg := core_runBMCodeCfg hc ha hbud
  have hcond := core_eq (core_comp core_lookupBMCellW_pub (core_pair hcfg hc)) (core_const [false])
  have hhd := core_fst_of (core_snd_of (core_snd_of hcfg))
  exact (core_iteBool hcond
    (core_iteBool (core_eq hhd (core_const (encSym (some true)))) (core_const [true])
      (core_iteBool (core_eq hhd (core_const (encSym (some false)))) (core_const [false])
        (core_const [])))
    (core_const [])).of_eq fun x => by
    unfold evalBMCodeDecision encodeOptBool
    dsimp only
    by_cases hc : (lookupBMCellW (runBMCodeCfg (fc x) (fa x) (fbud x).length) (fc x) == [false]) = true
    · simp only [hc, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
      by_cases ht : (fstWord (sndWord (sndWord (runBMCodeCfg (fc x) (fa x) (fbud x).length))) ==
          encSym (some true)) = true
      · simp [ht]
      · simp only [ht]
        by_cases hf : (fstWord (sndWord (sndWord (runBMCodeCfg (fc x) (fa x) (fbud x).length))) ==
            encSym (some false)) = true
        · simp [hf]
        · simp [hf]
    · simp [hc]

/-! ## Section 4: Universal Time-Bounded Kolmogorov Complexity (`univKolm`, `kolmBounded`) -/

/-- Universal clocked Kolmogorov generator `univKolm q t : Option Word`:
- `false :: payload`: literal word `payload` (requires `payload.length + 1 ≤ t`),
- `true :: body`: if `body = pairWord code arg`, runs `evalBMCodeOutput code arg t`,
- `[]`: returns `none`. -/
def univKolm (q : Word) (t : Nat) : Option Word :=
  match q with
  | false :: payload => if payload.length + 1 ≤ t then some payload else none
  | true :: body =>
      match unpairWord body with
      | none => none
      | some (code, arg) => evalBMCodeOutput code arg t
  | [] => none

/-- Step-budget monotonicity of `univKolm` for every raw description `q : Word`. -/
theorem univKolm_mono {q : Word} {t₁ t₂ : Nat} {w : Word}
    (h : univKolm q t₁ = some w) (hle : t₁ ≤ t₂) :
    univKolm q t₂ = some w := by
  cases q with
  | nil => simp [univKolm] at h
  | cons b tl =>
      cases b with
      | false =>
          simp only [univKolm] at h ⊢
          split_ifs at h with h1
          have hwt : tl = w := Option.some.inj h
          subst hwt
          have h2 : tl.length + 1 ≤ t₂ := le_trans h1 hle
          simp [h2]
      | true =>
          simp only [univKolm] at h ⊢
          cases hu : unpairWord tl with
          | none => simp [hu] at h
          | some p =>
              simp only [hu] at h ⊢
              exact evalBMCodeOutput_mono h hle

/-- Single-valuedness of `univKolm` across arbitrary step budgets. -/
theorem univKolm_det {q : Word} {t₁ t₂ : Nat} {w₁ w₂ : Word}
    (h₁ : univKolm q t₁ = some w₁) (h₂ : univKolm q t₂ = some w₂) : w₁ = w₂ := by
  rcases Nat.le_total t₁ t₂ with hle | hle
  · exact Option.some.inj ((univKolm_mono h₁ hle).symm.trans h₂)
  · exact Option.some.inj (h₁.symm.trans (univKolm_mono h₂ hle))

/-- Literal Kolmogorov description `false :: x` outputs `some x` whenever `x.length + 1 ≤ t`. -/
theorem univKolm_literal (x : Word) {t : Nat} (ht : x.length + 1 ≤ t) :
    univKolm (false :: x) t = some x := by
  simp [univKolm, ht]

/-- Transducer Kolmogorov description `true :: pairWord (encBMProg M) arg` agrees with
`evalTransducer M arg t`. -/
theorem univKolm_transducer (M : BinaryMachine.Program) (arg : Word) (t : Nat) :
    univKolm (true :: pairWord (encBMProg M) arg) t = evalTransducer M arg t := by
  simp [univKolm, unpairWord_pairWord, evalBMCodeOutput_encBMProg]

/-- `HasKolmBound t x k` holds iff `x` has a Kolmogorov description of length `≤ k` halting within
`t` steps under `univKolm`. -/
def HasKolmBound (t : Nat) (x : Word) (k : Nat) : Prop :=
  ∃ q : Word, q.length ≤ k ∧ univKolm q t = some x

/-- Existence of the literal Kolmogorov witness whenever `x.length + 1 ≤ t`. -/
theorem hasKolmBound_literal (x : Word) {t : Nat} (ht : x.length + 1 ≤ t) :
    HasKolmBound t x (x.length + 1) :=
  ⟨false :: x, Nat.le_refl _, univKolm_literal x ht⟩

/-- Time-bounded Kolmogorov complexity `C^t(x)`: minimum description length `|q|` with
`univKolm q t = some x` (defaulting to `x.length + 1` if no description halts within `t` steps). -/
noncomputable def kolmBounded (t : Nat) (x : Word) : Nat :=
  letI := Classical.propDecidable
  if h : ∃ k, HasKolmBound t x k then Nat.find h else x.length + 1

/-- Exact upper-bound characterization of `kolmBounded t x` whenever a witness exists. -/
theorem kolmBounded_le_iff_of_exists {t : Nat} {x : Word} {k : Nat}
    (hex : ∃ m, HasKolmBound t x m) :
    kolmBounded t x ≤ k ↔ HasKolmBound t x k := by
  classical
  unfold kolmBounded
  simp only [hex, ↓reduceDIte]
  constructor
  · intro hle
    obtain ⟨q, hq_len, hq_run⟩ := Nat.find_spec hex
    exact ⟨q, le_trans hq_len hle, hq_run⟩
  · intro hk
    exact Nat.find_min' hex hk

/-- Exact upper-bound characterization of `kolmBounded t x` whenever `x.length + 1 ≤ t`. -/
theorem kolmBounded_le_iff {t : Nat} {x : Word} {k : Nat} (ht : x.length + 1 ≤ t) :
    kolmBounded t x ≤ k ↔ HasKolmBound t x k :=
  kolmBounded_le_iff_of_exists ⟨x.length + 1, hasKolmBound_literal x ht⟩

/-- Exact upper-bound characterization of `kolmBounded` on any `PolyBound` clock. -/
theorem kolmBounded_poly_le_iff (tb : PolyBound) (x : Word) (k : Nat) :
    kolmBounded (tb.eval x.length) x ≤ k ↔ HasKolmBound (tb.eval x.length) x k :=
  kolmBounded_le_iff (tb.le_eval x.length)

/-- Universal linear upper bound `kolmBounded t x ≤ x.length + 1` for `t ≥ x.length + 1`. -/
theorem kolmBounded_le_length_add_one {t : Nat} {x : Word} (ht : x.length + 1 ≤ t) :
    kolmBounded t x ≤ x.length + 1 :=
  (kolmBounded_le_iff ht).mpr (hasKolmBound_literal x ht)

/-- Antitonicity of `kolmBounded` in the step budget `t`. -/
theorem kolmBounded_mono {t₁ t₂ : Nat} {x : Word} (ht₁ : x.length + 1 ≤ t₁) (hle : t₁ ≤ t₂) :
    kolmBounded t₂ x ≤ kolmBounded t₁ x := by
  have ht₂ : x.length + 1 ≤ t₂ := le_trans ht₁ hle
  rw [kolmBounded_le_iff ht₂]
  obtain ⟨q, hq_len, hq_run⟩ := (kolmBounded_le_iff ht₁).mp (Nat.le_refl _)
  exact ⟨q, hq_len, univKolm_mono hq_run hle⟩

/-- **Invariance under `CorePolyTimeFn` Generators:** Any fixed polynomial-time generator `G`
satisfies `kolmBounded (tb.eval |s|) (G s) ≤ |s| + c` for a constant `c` depending only on `G`. -/
theorem kolmBounded_of_corePolyTimeFn {G : Word → Word} (hG : CorePolyTimeFn G) :
    ∃ (tb : PolyBound) (c : Nat),
      ∀ s : Word, HasKolmBound (tb.eval s.length) (G s) (s.length + c) := by
  obtain ⟨w⟩ := (corePolyTimeFn_iff_bmPolyTimeFn G).mp hG
  refine ⟨⟨w.coeff, w.deg⟩, 2 * (encBMProg w.prog).length + 2, fun s => ?_⟩
  refine ⟨true :: pairWord (encBMProg w.prog) s, ?_, ?_⟩
  · simp only [List.length_cons, pairWord_length]; omega
  · rw [univKolm_transducer]
    obtain ⟨t, ht, final, hex, hhalt⟩ := (evalTransducer_spec w.prog s _ (G s)).mp (w.spec s)
    exact (evalTransducer_spec w.prog s _ (G s)).mpr
      ⟨t, le_trans ht (PolyBound.le_of_raw w.coeff w.deg s.length), final, hex, hhalt⟩

/-- Universal `univKolm` parameterized by any `CorePolyTimeFn` unary budget `fbud` lies in
`CorePolyTimeFn`. -/
theorem core_univKolm_of_budget {fq fbud : Word → Word}
    (hq : CorePolyTimeFn fq) (hbud : CorePolyTimeFn fbud) :
    CorePolyTimeFn (fun x => encodeOptWord (univKolm (fq x) (fbud x).length)) := by
  have htl := core_tailW_of hq
  have hlit_ok := core_comp core_unaryLt (core_pair htl hbud)
  have hlit := core_iteBool hlit_ok (core_consBit_of htl true) (core_const [])
  have hpair_ok := core_comp core_isPairWord htl
  have hbm := core_evalBMCodeOutput_of_budget (core_fst_of htl) (core_snd_of htl) hbud
  have htrans := core_iteBool hpair_ok hbm (core_const [])
  exact (core_ite (core_isNil_of hq) (core_const [])
    (core_ite (core_headBit_of hq) htrans hlit)).of_eq fun x => by
    cases h : fq x with
    | nil => simp [univKolm, encodeOptWord]
    | cons b tl =>
        cases b with
        | false =>
            simp only [univKolm, List.tail_cons, fstWord_pairWord, sndWord_pairWord]
            by_cases hle : tl.length + 1 ≤ (fbud x).length <;> simp [hle, encodeOptWord]
        | true =>
            simp only [univKolm, List.tail_cons]
            cases hu : unpairWord tl with
            | none =>
                have hip : isPairWord tl = false := by
                  by_contra hne
                  have ht : isPairWord tl = true := by cases h' : isPairWord tl <;> simp_all
                  have heq : pairWord (fstWord tl) (sndWord tl) = tl := by
                    simpa [isPairWord] using ht
                  rw [← heq, unpairWord_pairWord] at hu
                  cases hu
                simp [hip, encodeOptWord]
            | some p =>
                rcases p with ⟨code, arg⟩
                have heq : tl = pairWord code arg := by
                  unfold unpairWord at hu
                  cases hp : SATCertificate.parseUnary tl with
                  | none => simp [hp] at hu
                  | some nr =>
                      rcases nr with ⟨n, rest⟩
                      simp only [hp] at hu
                      split_ifs at hu with hle
                      injection hu with hpair
                      have hc : code = rest.take n := (Prod.mk.inj hpair).1.symm
                      have ha : arg = rest.drop n := (Prod.mk.inj hpair).2.symm
                      have htl_eq : tl = SATCertificate.unary n ++ rest :=
                        SATCertificate.parseUnary_sound hp
                      rw [hc, ha, pairWord, List.length_take_of_le hle, List.append_assoc,
                        List.take_append_drop, htl_eq]
                subst heq
                simp [isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord]

/-! ## Section 5: Clocked Three-Valued Special-Case Programs (`SpecProg`, `univSpec`, `icBounded`) -/

/-- Universal clocked three-valued special-case interpreter `univSpec p y t : Option Bool`:
- `false :: false :: code`: universal `BinaryMachine` three-valued decider (`evalBMCodeDecision`),
- `false :: true :: b :: q`: Kolmogorov-backed single-instance decider (runs `univKolm q t`; if it
  halts with `some y`, outputs `some b`, else `none`),
- `true :: false :: b :: nBits`: unary-tally point decider (in `|y| + 1 ≤ t` steps, outputs `some b`
  iff `y = 1^(wordToNat nBits)`, else `none`),
- all other bitstrings: `none` (`⊥`, "don't know"). -/
def univSpec (p : SpecProg) (y : Word) (t : Nat) : Option Bool :=
  match p with
  | false :: false :: code => evalBMCodeDecision code y t
  | false :: true :: b :: q =>
      match univKolm q t with
      | some w => if w == y then some b else none
      | none => none
  | true :: false :: b :: nBits =>
      if y.length + 1 ≤ t ∧ y.all id = true ∧ y.length = wordToNat nBits then some b else none
  | _ => none

/-- Step-budget monotonicity of `univSpec` for every raw bitstring program `p : SpecProg`. -/
theorem univSpec_mono {p : SpecProg} {y : Word} {t₁ t₂ : Nat} {b : Bool}
    (h : univSpec p y t₁ = some b) (hle : t₁ ≤ t₂) :
    univSpec p y t₂ = some b := by
  cases p with
  | nil => simp [univSpec] at h
  | cons b₀ tl₀ =>
      cases tl₀ with
      | nil => cases b₀ <;> simp [univSpec] at h
      | cons b₁ tl₁ =>
          cases b₀ with
          | false =>
              cases b₁ with
              | false => exact evalBMCodeDecision_mono h hle
              | true =>
                  cases tl₁ with
                  | nil => simp [univSpec] at h
                  | cons ans q =>
                      simp only [univSpec] at h ⊢
                      cases hk : univKolm q t₁ with
                      | none => simp [hk] at h
                      | some w =>
                          rw [hk] at h
                          rw [univKolm_mono hk hle]
                          exact h
          | true =>
              cases b₁ with
              | true => simp [univSpec] at h
              | false =>
                  cases tl₁ with
                  | nil => simp [univSpec] at h
                  | cons ans nBits =>
                      simp only [univSpec] at h ⊢
                      split_ifs at h with hc
                      have hb_eq : ans = b := Option.some.inj h
                      subst hb_eq
                      have hc₂ : y.length + 1 ≤ t₂ ∧ y.all id = true ∧
                          y.length = wordToNat nBits :=
                        ⟨le_trans hc.1 hle, hc.2.1, hc.2.2⟩
                      split_ifs
                      rfl

/-- Single-valuedness of `univSpec` across arbitrary step budgets. -/
theorem univSpec_det {p : SpecProg} {y : Word} {t₁ t₂ : Nat} {b₁ b₂ : Bool}
    (h₁ : univSpec p y t₁ = some b₁) (h₂ : univSpec p y t₂ = some b₂) : b₁ = b₂ := by
  rcases Nat.le_total t₁ t₂ with hle | hle
  · exact Option.some.inj ((univSpec_mono h₁ hle).symm.trans h₂)
  · exact Option.some.inj (h₁.symm.trans (univSpec_mono h₂ hle))

/-- Exact evaluation of `BinaryMachine` special-case programs under `univSpec`. -/
theorem univSpec_bm (M : BinaryMachine.Program) (y : Word) (t : Nat) :
    univSpec (false :: false :: encBMProg M) y t = BinaryMachine.evaluate M y t := by
  simp [univSpec, evalBMCodeDecision_encBMProg]

/-- Global `A`-consistency of a special-case program `p`: whenever `p` outputs a definite Boolean
answer `some b` on any input `y` within any step budget `t`, it must agree with `A y` (`0` errors
across the entire domain `{0, 1}^*`). -/
def IsConsistentWith (p : SpecProg) (A : Word → Bool) : Prop :=
  ∀ (y : Word) (t : Nat) (b : Bool), univSpec p y t = some b → A y = b

/-- Any Kolmogorov program `q` halting on `x` yields a globally `A`-consistent special-case program
`false :: true :: A x :: q` of length `|q| + 3`. -/
theorem isConsistentWith_kolm_point {q x : Word} {t₀ : Nat} (A : Word → Bool)
    (hq : univKolm q t₀ = some x) :
    IsConsistentWith (false :: true :: A x :: q) A := by
  intro y t b hout
  simp only [univSpec] at hout
  cases hk : univKolm q t with
  | none => simp [hk] at hout
  | some w =>
      rw [hk] at hout
      have hwx : w = x := univKolm_det hk hq
      subst hwx
      by_cases hxy : (w == y) = true
      · have heq : w = y := beq_iff_eq.mp hxy
        subst heq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hout
        exact hout
      · simp [hxy] at hout

/-- Any unary-tally point program `true :: false :: A (1^n) :: nBits` with `wordToNat nBits = n`
is globally `A`-consistent. -/
theorem isConsistentWith_tally_point (A : Word → Bool) {nBits : Word} {n : Nat}
    (hn : wordToNat nBits = n) :
    IsConsistentWith (true :: false :: A (List.replicate n true) :: nBits) A := by
  intro y t b hout
  simp only [univSpec] at hout
  split_ifs at hout with hc
  have hy_rep : y = List.replicate n true := by
    rw [← hn, ← hc.2.2]
    exact List.eq_replicate_iff.mpr ⟨rfl, fun bit hbit => (List.all_eq_true.mp hc.2.1) bit hbit⟩
  subst hy_rep
  exact Option.some.inj hout

/-- `HasICBound t A x k` holds iff there exists a globally `A`-consistent special-case program `p`
of length `≤ k` deciding `x` within `t` steps. -/
def HasICBound (t : Nat) (A : Word → Bool) (x : Word) (k : Nat) : Prop :=
  ∃ p : SpecProg, p.length ≤ k ∧ IsConsistentWith p A ∧ ∃ b : Bool, univSpec p x t = some b

/-- Every Kolmogorov witness `HasKolmBound t x k` lifts to an `A`-consistent special-case program
witness `HasICBound t A x (k + 3)`. -/
theorem hasICBound_of_hasKolmBound {t : Nat} {A : Word → Bool} {x : Word} {k : Nat}
    (hk : HasKolmBound t x k) : HasICBound t A x (k + 3) := by
  obtain ⟨q, hq_len, hq_run⟩ := hk
  refine ⟨false :: true :: A x :: q, ?_, isConsistentWith_kolm_point A hq_run, A x, ?_⟩
  · simp only [List.length_cons]; omega
  · simp [univSpec, hq_run]

/-- Existence of the literal single-instance witness whenever `x.length + 1 ≤ t`. -/
theorem hasICBound_literal {t : Nat} (A : Word → Bool) (x : Word) (ht : x.length + 1 ≤ t) :
    HasICBound t A x (x.length + 4) := by
  simpa only [Nat.add_assoc] using hasICBound_of_hasKolmBound (A := A) (hasKolmBound_literal x ht)

/-- Resource-bounded instance complexity `ic^t(x : A)`: minimum length `|p|` of a globally
`A`-consistent special-case program deciding `x` within `t` steps (defaulting to `|x| + 4` if none
halts within `t` steps). -/
noncomputable def icBounded (t : Nat) (A : Word → Bool) (x : Word) : Nat :=
  letI := Classical.propDecidable
  if h : ∃ k, HasICBound t A x k then Nat.find h else x.length + 4

/-- Exact upper-bound characterization of `icBounded t A x` whenever a witness exists. -/
theorem icBounded_le_iff_of_exists {t : Nat} {A : Word → Bool} {x : Word} {k : Nat}
    (hex : ∃ m, HasICBound t A x m) :
    icBounded t A x ≤ k ↔ HasICBound t A x k := by
  classical
  unfold icBounded
  simp only [hex, ↓reduceDIte]
  constructor
  · intro hle
    obtain ⟨p, hp_len, hp_con, hp_dec⟩ := Nat.find_spec hex
    exact ⟨p, le_trans hp_len hle, hp_con, hp_dec⟩
  · intro hk
    exact Nat.find_min' hex hk

/-- Exact upper-bound characterization of `icBounded t A x` whenever `x.length + 1 ≤ t`. -/
theorem icBounded_le_iff {t : Nat} {A : Word → Bool} {x : Word} {k : Nat}
    (ht : x.length + 1 ≤ t) :
    icBounded t A x ≤ k ↔ HasICBound t A x k :=
  icBounded_le_iff_of_exists ⟨x.length + 4, hasICBound_literal A x ht⟩

/-- Exact upper-bound characterization of `icBounded` on any `PolyBound` clock. -/
theorem icBounded_poly_le_iff (tb : PolyBound) (A : Word → Bool) (x : Word) (k : Nat) :
    icBounded (tb.eval x.length) A x ≤ k ↔ HasICBound (tb.eval x.length) A x k :=
  icBounded_le_iff (tb.le_eval x.length)

/-- Exact lower-bound characterization of `icBounded t A x` whenever `x.length + 1 ≤ t`:
`k ≤ icBounded t A x` iff every globally `A`-consistent program of length `< k` outputs `none`
(`⊥`) on `x` within `t` steps. -/
theorem le_icBounded_iff {t : Nat} {A : Word → Bool} {x : Word} {k : Nat}
    (ht : x.length + 1 ≤ t) :
    k ≤ icBounded t A x ↔
      ∀ p : SpecProg, p.length < k → IsConsistentWith p A → univSpec p x t = none := by
  constructor
  · intro hle p hp_lt hp_con
    cases hout : univSpec p x t with
    | none => rfl
    | some b =>
        have hup : icBounded t A x ≤ p.length :=
          (icBounded_le_iff ht).mpr ⟨p, Nat.le_refl _, hp_con, b, hout⟩
        omega
  · intro hnone
    by_contra hlt
    have hle : icBounded t A x ≤ k - 1 := by omega
    obtain ⟨p, hp_len, hp_con, b, hout⟩ := (icBounded_le_iff ht).mp hle
    have hlt_p : p.length < k := by omega
    rw [hnone p hlt_p hp_con] at hout
    cases hout

/-- Antitonicity of `icBounded` in the step budget `t`. -/
theorem icBounded_mono {t₁ t₂ : Nat} {A : Word → Bool} {x : Word}
    (ht₁ : x.length + 1 ≤ t₁) (hle : t₁ ≤ t₂) :
    icBounded t₂ A x ≤ icBounded t₁ A x := by
  have ht₂ : x.length + 1 ≤ t₂ := le_trans ht₁ hle
  rw [icBounded_le_iff ht₂]
  obtain ⟨p, hp_len, hp_con, b, hout⟩ := (icBounded_le_iff ht₁).mp (Nat.le_refl _)
  exact ⟨p, hp_len, hp_con, b, univSpec_mono hout hle⟩

/-- Universal linear upper bound `icBounded t A x ≤ x.length + 4` for `t ≥ x.length + 1`. -/
theorem icBounded_le_length_add_four {t : Nat} {A : Word → Bool} {x : Word}
    (ht : x.length + 1 ≤ t) :
    icBounded t A x ≤ x.length + 4 :=
  (icBounded_le_iff ht).mpr (hasICBound_literal A x ht)

/-- Universal `univSpec` parameterized by any `CorePolyTimeFn` unary budget `fbud` lies in
`CorePolyTimeFn`. -/
theorem core_univSpec_of_budget {fp fy fbud : Word → Word}
    (hp : CorePolyTimeFn fp) (hy : CorePolyTimeFn fy) (hbud : CorePolyTimeFn fbud) :
    CorePolyTimeFn (fun x => encodeOptBool (univSpec (fp x) (fy x) (fbud x).length)) := by
  have htl1 := core_tailW_of hp
  have htl2 := core_tailW_of htl1
  have htl3 := core_tailW_of htl2
  -- Tag 00 (`false :: false :: code`)
  have h00 := core_evalBMCodeDecision_of_budget htl2 hy hbud
  -- Tag 01 (`false :: true :: b :: q`)
  have hkolm := core_univKolm_of_budget htl3 hbud
  have h01 := core_ite (core_isNil_of htl2) (core_const [])
    (core_ite (core_isNil_of hkolm) (core_const [])
      (core_iteBool (core_eq (core_tailW_of hkolm) hy)
        (core_headBit_of htl2) (core_const [])))
  -- Tag 10 (`true :: false :: b :: nBits`)
  have ht_lt := core_comp core_unaryLt (core_pair hy hbud)
  have ht_all := core_comp core_allTrue hy
  have ht_eq := core_comp core_lenEqWordToNat (core_pair hy htl3)
  have h10 := core_ite (core_isNil_of htl2) (core_const [])
    (core_iteBool ht_lt
      (core_iteBool ht_all
        (core_iteBool ht_eq (core_headBit_of htl2) (core_const []))
        (core_const []))
      (core_const []))
  have hfull := core_ite (core_isNil_of hp) (core_const [])
    (core_ite (core_isNil_of htl1) (core_const [])
      (core_ite (core_headBit_of hp)
        (core_ite (core_headBit_of htl1) (core_const []) h10)
        (core_ite (core_headBit_of htl1) h01 h00)))
  exact hfull.of_eq fun x => by
    clear hp hy hbud htl1 htl2 htl3 h00 hkolm h01 ht_lt ht_all ht_eq h10 hfull
    cases h : fp x with
    | nil => simp [univSpec, encodeOptBool]
    | cons b₀ tl₀ =>
        cases tl₀ with
        | nil => cases b₀ <;> simp [univSpec, encodeOptBool]
        | cons b₁ tl₁ =>
            cases b₀ with
            | false =>
                cases b₁ with
                | false =>
                    simp [univSpec]
                | true =>
                    cases tl₁ with
                    | nil => simp [univSpec, encodeOptBool]
                    | cons ans q =>
                        simp only [univSpec, List.isEmpty_cons, List.tail_cons, List.head?_cons,
                          show (some false == some true) = false by rfl, beq_self_eq_true,
                          Bool.false_eq_true, ↓reduceIte]
                        have haux : ∀ o : Option Word,
                            (if (some (encodeOptWord o).isEmpty == some true) = true then []
                             else if ((encodeOptWord o).tail == fy x) = true then [ans] else []) =
                            encodeOptBool (match o with
                              | some w => if (w == fy x) = true then some ans else none
                              | none => none) := by
                          intro o
                          cases o with
                          | none => rfl
                          | some w =>
                              simp only [encodeOptWord, List.isEmpty_cons, List.tail_cons,
                                show (some false == some true) = false by rfl,
                                Bool.false_eq_true, ↓reduceIte]
                              by_cases hwy : (w == fy x) = true <;> simp [hwy, encodeOptBool]
                        exact haux (univKolm q (fbud x).length)
            | true =>
                cases b₁ with
                | true => simp [univSpec, encodeOptBool]
                | false =>
                    cases tl₁ with
                    | nil => simp [univSpec, encodeOptBool]
                    | cons ans nBits =>
                        simp only [univSpec, List.isEmpty_cons, List.tail_cons, List.head?_cons,
                          show (some false == some true) = false by rfl, beq_self_eq_true,
                          Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
                        by_cases h1 : (fy x).length + 1 ≤ (fbud x).length
                        · by_cases h2 : (fy x).all id = true
                          · by_cases h3 : (fy x).length = wordToNat nBits
                            · have h1' : wordToNat nBits + 1 ≤ (fbud x).length := by omega
                              simp [h1', h2, h3, encodeOptBool]
                            · simp [h1, h2, h3, encodeOptBool]
                          · simp [h1, h2, encodeOptBool]
                        · simp [h1, encodeOptBool]

/-- Search a finite list `ps : List SpecProg` for the first program returning `some b` on `x`
within step budget `t` (returning `none` if all programs output `none`). -/
def evalProgListOpt (t : Nat) : List SpecProg → Word → Option Bool
  | [], _ => none
  | p :: ps, x =>
      match univSpec p x t with
      | some b => some b
      | none => evalProgListOpt t ps x

/-- Boolean decision obtained from `evalProgListOpt` (defaulting to `false` on `none`). -/
def evalProgList (t : Nat) (ps : List SpecProg) (x : Word) : Bool :=
  (evalProgListOpt t ps x).getD false

/-- If every program in `ps` is globally `A`-consistent and at least one program in `ps` decides
`x` within `t` steps, then `evalProgList t ps x = A x`. -/
theorem evalProgList_eq_of_consistent {t : Nat} {A : Word → Bool} {ps : List SpecProg} {x : Word}
    (hcon : ∀ p ∈ ps, IsConsistentWith p A)
    (hcov : ∃ p ∈ ps, ∃ b : Bool, univSpec p x t = some b) :
    evalProgList t ps x = A x := by
  induction ps with
  | nil =>
      rcases hcov with ⟨_, hmem, _⟩
      cases hmem
  | cons p ps ih =>
      unfold evalProgList evalProgListOpt
      cases hp : univSpec p x t with
      | some b =>
          simp only [Option.getD_some]
          exact (hcon p (List.mem_cons_self ..) x t b hp).symm
      | none =>
          have hcov' : ∃ q ∈ ps, ∃ b : Bool, univSpec q x t = some b := by
            rcases hcov with ⟨q, hq_mem, b, hq_out⟩
            rcases List.mem_cons.mp hq_mem with rfl | hq_tl
            · rw [hp] at hq_out; cases hq_out
            · exact ⟨q, hq_tl, b, hq_out⟩
          exact ih (fun q hq => hcon q (List.mem_cons_of_mem _ hq)) hcov'

private def evalEncListStep (t : Nat) (x : Word) (acc : Word) : Word :=
  let rem := fstWord acc
  let ans := sndWord acc
  if ans.isEmpty then
    if rem.isEmpty then acc
    else
      let out := encodeOptBool (univSpec (fstWord rem) x t)
      pairWord (sndWord rem) out
  else acc

private theorem evalEncListStep_foldl_done (t : Nat) (xs rem b x : Word) (hb : b.isEmpty = false) :
    xs.foldl (fun a _ => evalEncListStep t x a) (pairWord rem b) = pairWord rem b := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
      simp only [List.foldl_cons, evalEncListStep, sndWord_pairWord, hb, Bool.false_eq_true, ↓reduceIte]
      exact ih

private theorem evalEncListStep_foldl_nil (t : Nat) (xs x : Word) :
    xs.foldl (fun a _ => evalEncListStep t x a) (pairWord [] []) = pairWord [] [] := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
      simp only [List.foldl_cons, evalEncListStep, fstWord_pairWord, sndWord_pairWord,
        List.isEmpty_nil, ↓reduceIte]
      exact ih

private theorem evalEncListStep_foldl_spec (t : Nat) (x : Word) :
    ∀ (ps : List SpecProg) (xs : Word), ps.length ≤ xs.length →
      sndWord (xs.foldl (fun a _ => evalEncListStep t x a) (pairWord (encodeWordList ps) [])) =
        encodeOptBool (evalProgListOpt t ps x)
  | [], xs, _ => by
      simp only [encodeWordList, evalProgListOpt, encodeOptBool]
      rw [evalEncListStep_foldl_nil, sndWord_pairWord]
  | p :: ps, xs, hlen => by
      cases xs with
      | nil => simp at hlen
      | cons _ xs =>
          have hne : (encodeWordList (p :: ps)).isEmpty = false := by
            simp [encodeWordList, pairWord, SATCertificate.unary]
          rw [List.foldl_cons]
          have hst : evalEncListStep t x (pairWord (encodeWordList (p :: ps)) []) =
              pairWord (encodeWordList ps) (encodeOptBool (univSpec p x t)) := by
            unfold evalEncListStep
            simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil, ↓reduceIte, hne]
            simp [encodeWordList]
          rw [hst]
          unfold evalProgListOpt
          cases hp : univSpec p x t with
          | none =>
              simp only [encodeOptBool]
              exact evalEncListStep_foldl_spec t x ps xs (by simpa using hlen)
          | some b =>
              have hne_b : (encodeOptBool (some b)).isEmpty = false := rfl
              rw [evalEncListStep_foldl_done t xs (encodeWordList ps) (encodeOptBool (some b)) x hne_b]
              simp

/-- Evaluate an encoded list of special-case programs `encPs` on `x` with step budget `t` by
running `encPs.length` iterations of `evalEncListStep`. -/
def evalEncodedProgList (t : Nat) (encPs x : Word) : Bool :=
  let out := sndWord (encPs.foldl (fun a _ => evalEncListStep t x a) (pairWord encPs []))
  out.headD false

private theorem list_length_le_encodeWordList :
    ∀ ps : List Word, ps.length ≤ (encodeWordList ps).length
  | [] => Nat.le_refl 0
  | p :: ps => by
      simp only [encodeWordList, pairWord_length, List.length_cons]
      have := list_length_le_encodeWordList ps
      omega

/-- `evalEncodedProgList t (encodeWordList ps) x` agrees verbatim with `evalProgList t ps x`. -/
theorem evalEncodedProgList_encodeWordList (t : Nat) (ps : List SpecProg) (x : Word) :
    evalEncodedProgList t (encodeWordList ps) x = evalProgList t ps x := by
  unfold evalEncodedProgList evalProgList
  rw [evalEncListStep_foldl_spec t x ps (encodeWordList ps) (list_length_le_encodeWordList ps)]
  cases evalProgListOpt t ps x with
  | none => rfl
  | some b => rfl

/-- Evaluating an encoded list of special-case programs with any `CorePolyTimeFn` budget lies in
`CorePolyTimeFn`. -/
theorem core_evalEncodedProgList_of_budget {fenc fx fbud : Word → Word}
    (henc : CorePolyTimeFn fenc) (hx : CorePolyTimeFn fx) (hbud : CorePolyTimeFn fbud) :
    CorePolyTimeFn (fun u => [evalEncodedProgList (fbud u).length (fenc u) (fx u)]) := by
  let step : Bool → Word → Word → Word := fun _ acc u =>
    evalEncListStep (fbud u).length (fx u) acc
  have hacc := core_fst_of core_snd
  have hu := core_snd_of core_snd
  have hrem := core_fst_of hacc
  have hans := core_snd_of hacc
  have hev := core_univSpec_of_budget (core_fst_of hrem) (core_comp hx hu) (core_comp hbud hu)
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hans)
      (core_ite (core_isNil_of hrem) hacc (core_pair (core_snd_of hrem) hev))
      hacc).of_eq fun p => by
      dsimp only [step, evalEncListStep]
      cases sndWord (fstWord (sndWord p)) with
      | nil =>
          cases fstWord (fstWord (sndWord p)) <;> rfl
      | cons _ _ => rfl
  rcases henc with ⟨wenc⟩
  have henc' : CorePolyTimeFn fenc := ⟨wenc⟩
  let Inv : Word → Word → Prop := fun u acc =>
    ∃ rem ans, acc = pairWord rem ans ∧ rem.length ≤ (fenc u).length ∧ ans.length ≤ 1
  have hloop := core_loopBits_bounded henc' (core_pair henc' (core_const [])) hstep Inv
    (2 * wenc.coeff + 4) wenc.deg
    (fun u => ⟨fenc u, [], rfl, Nat.le_refl _, Nat.zero_le 1⟩)
    (fun u _ acc ⟨rem, ans, hacc, hrem_le, hans_le⟩ => by
      subst hacc
      constructor
      · have henc_le := wenc.toPolyWitness.len_le u
        have h1 : 1 ≤ (u.length + 1) ^ wenc.deg := Nat.one_le_pow wenc.deg _ (Nat.succ_pos _)
        rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]
        omega
      · simp only [step, evalEncListStep, fstWord_pairWord, sndWord_pairWord]
        cases ans with
        | cons b bs =>
            exact ⟨rem, b :: bs, rfl, hrem_le, hans_le⟩
        | nil =>
            cases rem with
            | nil =>
                exact ⟨[], [], rfl, hrem_le, Nat.zero_le 1⟩
            | cons r rs =>
                refine ⟨sndWord (r :: rs),
                  encodeOptBool (univSpec (fstWord (r :: rs)) (fx u) (fbud u).length),
                  rfl, le_trans (sndWord_length_le _) hrem_le, ?_⟩
                cases univSpec (fstWord (r :: rs)) (fx u) (fbud u).length <;> simp [encodeOptBool])
  have hout := core_snd_of hloop
  exact (core_ite (core_isNil_of hout) (core_const [false]) (core_headBit_of hout)).of_eq fun u => by
    unfold evalEncodedProgList
    cases h : sndWord ((fenc u).foldl (fun a b => step b a u) (pairWord (fenc u) [])) with
    | nil => simp
    | cons b _ => simp

/-- Evaluating any fixed finite list `ps : List SpecProg` on `x` with polynomial budget `tb.eval x.length`
lies in `CorePolyTimeFn`. -/
theorem core_evalProgList_poly (tb : PolyBound) (ps : List SpecProg) :
    CorePolyTimeFn (fun x : Word => [evalProgList (tb.eval x.length) ps x]) := by
  have hbud : CorePolyTimeFn (fun x : Word => List.replicate (tb.eval x.length) true) := by
    have h := core_polyBudget_of (core_const (List.replicate tb.coeff true)) core_id (tb.deg + 1)
    exact h.of_eq fun x => by
      simp [PolyBound.eval, List.length_replicate]
  have hev := core_evalEncodedProgList_of_budget (core_const (encodeWordList ps)) core_id hbud
  exact hev.of_eq fun x => by
    simp only [List.length_replicate, evalEncodedProgList_encodeWordList]

/-! ## Section 6: Fundamental Sandwich and Exact Uniform `P` Characterization -/

/-- **Universal Kolmogorov Upper Bound (raw step-budget form):**
For every step budget `t ≥ |x| + 1`, every language `A`, and every instance `x`,
`icBounded t A x ≤ kolmBounded t x + 3`. -/
theorem fk96_ic_le_kolm_add_const_raw {t : Nat} (A : Word → Bool) (x : Word)
    (ht : x.length + 1 ≤ t) :
    icBounded t A x ≤ kolmBounded t x + 3 := by
  rw [icBounded_le_iff ht]
  exact hasICBound_of_hasKolmBound ((kolmBounded_le_iff ht).mp (Nat.le_refl _))

/-- **Theorem 1 — Universal Kolmogorov Upper Bound (`fk96_ic_le_kolm_add_const`):**
For every polynomial clock `tb : PolyBound`, every language `A : Word → Bool`, and every
instance `x : Word`, `icBounded (tb.eval x.length) A x ≤ kolmBounded (tb.eval x.length) x + 3`. -/
theorem fk96_ic_le_kolm_add_const (tb : PolyBound) (A : Word → Bool) (x : Word) :
    icBounded (tb.eval x.length) A x ≤ kolmBounded (tb.eval x.length) x + 3 :=
  fk96_ic_le_kolm_add_const_raw A x (tb.le_eval x.length)

/-- Forward direction of the uniform `P` characterization: every language in `SATCertificate.InP`
has `O(1)` polynomial-time instance complexity witnessed by a single encoded `BinaryMachine`. -/
theorem inP_implies_const_ic {A : Word → Bool} (hA : SATCertificate.InP A) :
    ∃ (tb : PolyBound) (c : Nat), ∀ x : Word, icBounded (tb.eval x.length) A x ≤ c := by
  rcases hA with ⟨M, cm, km, hM⟩
  let tb : PolyBound := ⟨cm, km⟩
  let p : SpecProg := false :: false :: encBMProg M
  refine ⟨tb, p.length, fun x => ?_⟩
  rw [icBounded_poly_le_iff]
  refine ⟨p, Nat.le_refl _, ?_, A x, ?_⟩
  · intro y t b hout
    rw [univSpec_bm] at hout
    have hmy : BinaryMachine.evaluate M y (cm * (y.length + 1) ^ km) = some (A y) := hM y
    have hdet : b = A y := by
      rw [← evalBMCodeDecision_encBMProg] at hout hmy
      exact evalBMCodeDecision_det hout hmy
    exact hdet.symm
  · rw [univSpec_bm]
    have hle : cm * (x.length + 1) ^ km ≤ tb.eval x.length := PolyBound.le_of_raw cm km x.length
    have h1 := hM x
    rw [← evalBMCodeDecision_encBMProg] at h1 ⊢
    exact evalBMCodeDecision_mono h1 hle

/-- Backward direction of the uniform `P` characterization: if `icBounded (tb.eval |x|) A x ≤ c`
for all `x`, then hardcoding the single fixed finite list `P_good` of globally `A`-consistent
programs of length `≤ c` yields a single uniform `SATCertificate.InP` decider for `A`. -/
theorem const_ic_implies_inP {A : Word → Bool}
    (h : ∃ (tb : PolyBound) (c : Nat), ∀ x : Word, icBounded (tb.eval x.length) A x ≤ c) :
    SATCertificate.InP A := by
  classical
  rcases h with ⟨tb, c, hbound⟩
  let pGood : List SpecProg :=
    (wordsUpTo c).filter (fun p => decide (IsConsistentWith p A))
  have hcon : ∀ p ∈ pGood, IsConsistentWith p A := by
    intro p hp
    have hmem := (List.mem_filter.mp hp).2
    exact of_decide_eq_true hmem
  have heq : ∀ x : Word, evalProgList (tb.eval x.length) pGood x = A x := by
    intro x
    obtain ⟨p, hp_len, hp_con, b, hp_out⟩ := (icBounded_poly_le_iff tb A x c).mp (hbound x)
    have hp_mem : p ∈ pGood :=
      List.mem_filter.mpr ⟨(mem_wordsUpTo_iff c p).mpr hp_len, decide_eq_true hp_con⟩
    exact evalProgList_eq_of_consistent hcon ⟨p, hp_mem, b, hp_out⟩
  have hcore : CorePolyTimeFn (fun x : Word => [A x]) :=
    (core_evalProgList_poly tb pGood).of_eq fun x => congrArg (fun b => [b]) (heq x)
  exact (inBM_P_iff_satInP A).mp ((inBM_P_iff_corePolyTimeFn_singleton A).mpr hcore)

/-- **Theorem 2 — Uniform `P` Characterization (`fk96_const_ic_iff_inP`):**
A language `A : Word → Bool` belongs to uniform `P` (`SATCertificate.InP A`) if and only if its
polynomial-time instance complexity is bounded by a global constant `c` independent of input
length. -/
theorem fk96_const_ic_iff_inP (A : Word → Bool) :
    SATCertificate.InP A ↔
      ∃ (tb : PolyBound) (c : Nat), ∀ x : Word, icBounded (tb.eval x.length) A x ≤ c :=
  ⟨inP_implies_const_ic, const_ic_implies_inP⟩

/-- **Fundamental Sandwich & `P` Characterization (`fk96_ic_sandwich_and_p_characterization`):**
Combines the universal Kolmogorov upper bound (`ic^t(x : A) ≤ C^t(x) + 3`) with the exact
characterization of uniform `P` by `O(1)` polynomial-time instance complexity. -/
theorem fk96_ic_sandwich_and_p_characterization :
    (∀ (tb : PolyBound) (A : Word → Bool) (x : Word),
      icBounded (tb.eval x.length) A x ≤ kolmBounded (tb.eval x.length) x + 3) ∧
    (∀ A : Word → Bool,
      SATCertificate.InP A ↔
        ∃ (tb : PolyBound) (c : Nat), ∀ x : Word, icBounded (tb.eval x.length) A x ≤ c) :=
  ⟨fk96_ic_le_kolm_add_const, fk96_const_ic_iff_inP⟩

end PNP.FK96InstanceAndKolmogorovModelCore
