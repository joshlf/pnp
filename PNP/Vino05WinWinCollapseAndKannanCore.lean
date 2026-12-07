/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.Vino05PPAndMACircuitCore
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.Bertrand

/-!
# Vinodchandran (2005) Win-Win Collapse Core and Kannan Diagonalization

This module develops the middle core of N. V. Vinodchandran's (2005) unconditional fixed-polynomial
circuit lower bound for `PP` (`doi:10.1016/j.tcs.2005.07.032`):

1. **Polynomial-time fixed-width binary arithmetic** (`mulBits`, `divModBits`, `modMulBits`,
   `modPowBits`, `modAddBits`, `modSubBits`), all certified in `CorePolyTimeFn`.
2. **Kannan fixed-polynomial diagonalization (`vino05_kannan_fixed_poly_lb`)**: for every `k ≥ 1`,
   constructs an explicit lexicographically-first hard truth-table language `kannanDiagLang k`
   proved to lie in `InSigma3` (hence `InSigma4`) while having no size-`n ^ k` Boolean circuit
   family (`¬ InSize (fun n => n ^ k) (kannanDiagLang k)`).
3. **Karp–Lipton prefix self-reduction**: `NP ⊆ P/poly` implies `InSigma3 ⊆ InSigma2` and
   `InSigma4 ⊆ InSigma2`.
4. **Pratt primality certificates and Bertrand primes**: reusable range combinators
   (`core_rangeFold`, `core_rangeAll`, `core_rangeAny`), flat bottom-up Lucas primality
   certificates verified in `CorePolyTimeFn` (`core_prattCertValid`), soundness (`Nat.Prime p`),
   completeness via cyclic multiplicative groups `(ZMod p)ˣ`, and Bertrand primes in
   `(2 ^ (D + 6), 2 ^ (D + 7)]` (`exists_lfkn_prime`).
-/

namespace PNP.Vino05WinWinCollapseAndKannanCore

open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice hiding Word
open PNP.Vino05PPAndMACircuitCore
open PNP.FiniteSearch

/-!
## Section 1: Fixed-Width Binary Multiplication, Division, and Modular Arithmetic
-/

private def divModStep (B : Nat) (mPad : Word) (st : Word) (bitA : Bool) : Word :=
  let q := fstWord st; let rem := sndWord st; let rem1 := (bitA :: rem).take (B + 1)
  if leBits mPad rem1 then
    pairWord (true :: q) (subBits rem1 mPad)
  else
    pairWord (false :: q) rem1

/-- Fixed-width `B`-bit binary division and remainder returning `pairWord quot rem` (both of length `B`),
accurate for all `a, m` of length `B` with `0 < natOfWord m`. -/
def divModBits (B : Nat) (a m : Word) : Word :=
  let aP := padWord B a; let mP := padWord (B + 1) (padWord B m)
  let res := aP.reverse.foldl (divModStep B mP) (pairWord [] (List.replicate (B + 1) false))
  pairWord (fstWord res) ((sndWord res).take B)

/-- Quotient component of `divModBits`. -/
def divBits (B : Nat) (a m : Word) : Word := fstWord (divModBits B a m)

/-- Remainder component of `divModBits`. -/
def modBits (B : Nat) (a m : Word) : Word := sndWord (divModBits B a m)

private theorem foldl_divModStep_spec (B : Nat) (mP : Word) (hmLen : mP.length = B + 1)
    (hmPos : 0 < natOfWord mP) (hmLt : natOfWord mP < 2 ^ B) :
    ∀ (ys q rem : Word), rem.length = B + 1 → natOfWord rem < natOfWord mP →
      let res := ys.foldl (divModStep B mP) (pairWord q rem)
      ∃ (q' rem' : Word),
        res = pairWord q' rem' ∧
        q'.length = q.length + ys.length ∧
        rem'.length = B + 1 ∧
        natOfWord rem' < natOfWord mP ∧
        natOfWord q' * natOfWord mP + natOfWord rem' =
          (2 ^ ys.length * natOfWord q) * natOfWord mP +
            (2 ^ ys.length * natOfWord rem + natOfWord ys.reverse)
  | [], q, rem, hremLen, hremLt =>
      ⟨q, rem, rfl, by simp, hremLen, hremLt, by simp [natOfWord]⟩
  | bitA :: ys, q, rem, hremLen, hremLt => by
      let rem1 := (bitA :: rem).take (B + 1)
      have hrem1Len : rem1.length = B + 1 := by simp [rem1, hremLen]
      have hrem1Val : natOfWord rem1 = (if bitA then 1 else 0) + 2 * natOfWord rem := by
        have hlt : (if bitA then 1 else 0) + 2 * natOfWord rem < 2 ^ (B + 1) := by
          rw [Nat.pow_succ]; cases bitA <;> simp <;> omega
        rw [natOfWord_take]
        simpa [natOfWord] using Nat.mod_eq_of_lt hlt
      simp only [List.foldl_cons, divModStep, fstWord_pairWord, sndWord_pairWord]
      have hleEq : leBits mP rem1 = decide (natOfWord mP ≤ natOfWord rem1) :=
        leBits_eq_decide (by rw [hmLen, hrem1Len])
      change ∃ q' rem',
        ys.foldl (divModStep B mP)
          (if leBits mP rem1 then pairWord (true :: q) (subBits rem1 mP)
           else pairWord (false :: q) rem1) = pairWord q' rem' ∧ _
      rw [hleEq]
      by_cases hge : natOfWord mP ≤ natOfWord rem1
      · simp only [decide_eq_true hge, ↓reduceIte]
        have hsubLen : (subBits rem1 mP).length = B + 1 := by
          rw [subBits_length (by rw [hrem1Len, hmLen]), hrem1Len]
        have hsubVal : natOfWord (subBits rem1 mP) = natOfWord rem1 - natOfWord mP :=
          natOfWord_subBits (by rw [hrem1Len, hmLen]) hge
        have hsubLt : natOfWord (subBits rem1 mP) < natOfWord mP := by
          rw [hsubVal, hrem1Val]
          cases bitA <;> simp <;> omega
        rcases foldl_divModStep_spec B mP hmLen hmPos hmLt ys (true :: q) (subBits rem1 mP)
            hsubLen hsubLt with ⟨q', rem', hres, hqLen, hrLen, hrLt, heq⟩
        refine ⟨q', rem', hres, ?_, hrLen, hrLt, ?_⟩
        · simp [hqLen]; omega
        · rw [heq, hsubVal]
          simp only [natOfWord, ↓reduceIte, List.length_cons, List.reverse_cons,
            natOfWord_append, List.length_reverse]
          rw [Nat.pow_succ]
          have hcast : natOfWord rem1 = natOfWord mP + (natOfWord rem1 - natOfWord mP) := by omega
          have hring : 2 ^ ys.length * (1 + 2 * natOfWord q) * natOfWord mP +
              (2 ^ ys.length * (natOfWord rem1 - natOfWord mP) + natOfWord ys.reverse) =
            2 ^ ys.length * 2 * natOfWord q * natOfWord mP +
              (2 ^ ys.length * (natOfWord mP + (natOfWord rem1 - natOfWord mP)) +
                natOfWord ys.reverse) := by ring
          rw [hring, ← hcast, hrem1Val]; ring
      · simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]
        have hrem1Lt : natOfWord rem1 < natOfWord mP := Nat.lt_of_not_ge hge
        rcases foldl_divModStep_spec B mP hmLen hmPos hmLt ys (false :: q) rem1
            hrem1Len hrem1Lt with ⟨q', rem', hres, hqLen, hrLen, hrLt, heq⟩
        refine ⟨q', rem', hres, ?_, hrLen, hrLt, ?_⟩
        · simp [hqLen]; omega
        · rw [heq]
          simp only [natOfWord, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
            List.length_cons, List.reverse_cons, natOfWord_append, List.length_reverse]
          rw [Nat.pow_succ, hrem1Val]; ring

/-- Exact quotient and remainder specifications for `divBits` and `modBits`. -/
theorem divModBits_spec {B : Nat} {a m : Word} (ha : a.length ≤ B) (hm : m.length ≤ B)
    (hmPos : 0 < natOfWord m) :
    (divBits B a m).length = B ∧
    (modBits B a m).length = B ∧
    natOfWord (divBits B a m) = natOfWord a / natOfWord m ∧
    natOfWord (modBits B a m) = natOfWord a % natOfWord m := by
  have hmVal : natOfWord (padWord (B + 1) (padWord B m)) = natOfWord m := by
    rw [natOfWord_padWord_eq (by rw [padWord_length]; omega), natOfWord_padWord_eq hm]
  have hmLt : natOfWord (padWord (B + 1) (padWord B m)) < 2 ^ B := by
    rw [hmVal]; exact Nat.lt_of_lt_of_le (natOfWord_lt m) (Nat.pow_le_pow_right (by omega) hm)
  have hmPos' : 0 < natOfWord (padWord (B + 1) (padWord B m)) := hmVal.symm ▸ hmPos
  rcases foldl_divModStep_spec B (padWord (B + 1) (padWord B m)) (padWord_length _ _) hmPos' hmLt
      (padWord B a).reverse [] (List.replicate (B + 1) false) List.length_replicate
      (by rw [natOfWord_replicate_false]; exact hmPos') with
    ⟨q', rem', hres, hqLen, hrLen, hrLt, heq⟩
  have hdiv : divBits B a m = q' := by simp [divBits, divModBits, hres, fstWord_pairWord]
  have hmod : modBits B a m = rem'.take B := by simp [modBits, divModBits, hres, sndWord_pairWord]
  have hremMod : natOfWord (rem'.take B) = natOfWord rem' := by
    rw [natOfWord_take]; exact Nat.mod_eq_of_lt (Nat.lt_trans hrLt hmLt)
  have heq' : natOfWord q' * natOfWord m + natOfWord rem' = natOfWord a := by
    simpa [hmVal, natOfWord, natOfWord_replicate_false, natOfWord_padWord_eq ha] using heq
  have hrLt' : natOfWord rem' < natOfWord m := hmVal ▸ hrLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdiv, hqLen]; simp
  · rw [hmod, List.length_take, hrLen]; omega
  · rw [hdiv]
    have hd : natOfWord a / natOfWord m = natOfWord q' := by
      rw [← heq', Nat.mul_comm (natOfWord q'), Nat.mul_add_div hmPos, Nat.div_eq_of_lt hrLt', Nat.add_zero]
    exact hd.symm
  · rw [hmod, hremMod]
    have hmd : natOfWord a % natOfWord m = natOfWord rem' := by
      rw [← heq', Nat.mul_comm (natOfWord q'), Nat.mul_add_mod, Nat.mod_eq_of_lt hrLt']
    exact hmd.symm

/-- `divModBits` is in `CorePolyTimeFn`. -/
theorem core_divModBits {bLenFn fa fm : Word → Word}
    (hbLen : CorePolyTimeFn bLenFn) (ha : CorePolyTimeFn fa) (hm : CorePolyTimeFn fm) :
    CorePolyTimeFn (fun x => divModBits (bLenFn x).length (fa x) (fm x)) := by
  rcases core_length_bound hbLen with ⟨cL, kL, hL⟩
  have hB1 : CorePolyTimeFn (fun u => true :: bLenFn u) := core_consBit_of hbLen true
  have hmP : CorePolyTimeFn (fun u =>
      padWord ((bLenFn u).length + 1) (padWord (bLenFn u).length (fm u))) :=
    (core_padWord hB1 (core_padWord hbLen hm)).of_eq fun _ => rfl
  have hstep : CorePolyTimeFn (fun p =>
      divModStep (bLenFn (sndWord (sndWord p))).length
        (padWord ((bLenFn (sndWord (sndWord p))).length + 1)
          (padWord (bLenFn (sndWord (sndWord p))).length (fm (sndWord (sndWord p)))))
        (fstWord (sndWord p)) ((fstWord p).headD false)) := by
    have hbit := core_headDefFalse core_fst; have hst := core_fst_of core_snd
    have hu := core_snd_of core_snd; have hq := core_fst_of hst
    have hrem := core_snd_of hst; have hB1u := core_comp hB1 hu
    have hmPu := core_comp hmP hu; have hrem1 := core_takeLen (core_consComputedBit hbit hrem) hB1u
    have hcond := core_leBits hmPu hrem1
    have hthen := core_pair (core_consBit_of hq true) (core_subBits hrem1 hmPu)
    have helse := core_pair (core_consBit_of hq false) hrem1
    exact (core_iteBool hcond hthen helse).of_eq fun _ => rfl
  have hlen : ∀ (B : Nat) (mP : Word) (hmLen : mP.length = B + 1) (ys q rem : Word),
      rem.length = B + 1 →
      ∃ q' rem', ys.foldl (divModStep B mP) (pairWord q rem) = pairWord q' rem' ∧
        q'.length = q.length + ys.length ∧ rem'.length = B + 1 := by
    intro B mP hmLen ys
    induction ys with
    | nil => intro q rem hrem; exact ⟨q, rem, rfl, by simp, hrem⟩
    | cons bitA ys ih =>
        intro q rem hrem; simp only [List.foldl_cons, divModStep, fstWord_pairWord, sndWord_pairWord]
        have hrem1 : ((bitA :: rem).take (B + 1)).length = B + 1 := by simp [hrem]
        cases leBits mP ((bitA :: rem).take (B + 1)) with
        | false =>
            rcases ih (false :: q) _ hrem1 with ⟨q', r', hres, hq', hr'⟩
            exact ⟨q', r', hres, by simp [hq']; omega, hr'⟩
        | true =>
            have hsub : (subBits ((bitA :: rem).take (B + 1)) mP).length = B + 1 := by
              rw [subBits_length (by rw [hrem1, hmLen]), hrem1]
            rcases ih (true :: q) _ hsub with ⟨q', r', hres, hq', hr'⟩
            exact ⟨q', r', hres, by simp [hq']; omega, hr'⟩
  have hfold := core_foldl_prefix_bounded
    (xsFn := fun u => (padWord (bLenFn u).length (fa u)).reverse)
    (initFn := fun u => pairWord [] (List.replicate ((bLenFn u).length + 1) false))
    (stepFn := fun bitA st u =>
      divModStep (bLenFn u).length
        (padWord ((bLenFn u).length + 1) (padWord (bLenFn u).length (fm u))) st bitA)
    (core_revWord (core_padWord hbLen ha))
    (core_pair (core_const []) (core_replicateFalse hB1))
    hstep (3 * cL + 4) kL
    (fun u k hk => by
      rcases hlen (bLenFn u).length
          (padWord ((bLenFn u).length + 1) (padWord (bLenFn u).length (fm u)))
          (padWord_length _ _)
          (((padWord (bLenFn u).length (fa u)).reverse).take k)
          [] (List.replicate ((bLenFn u).length + 1) false) List.length_replicate with
        ⟨q', r', hres, hq', hr'⟩
      rw [hres, pairWord_length, hq', hr', List.length_nil, Nat.zero_add, List.length_take]
      have hk' : k ≤ (bLenFn u).length := by simpa using hk
      rw [Nat.min_eq_left hk]; have h1p : 1 ≤ (u.length + 1) ^ kL := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have := hL u
      nlinarith)
  exact core_pair (core_fst_of hfold) (core_takeLen (core_snd_of hfold) hbLen)

/-- `divBits` is in `CorePolyTimeFn`. -/
theorem core_divBits {bLenFn fa fm : Word → Word}
    (hbLen : CorePolyTimeFn bLenFn) (ha : CorePolyTimeFn fa) (hm : CorePolyTimeFn fm) :
    CorePolyTimeFn (fun x => divBits (bLenFn x).length (fa x) (fm x)) :=
  core_fst_of (core_divModBits hbLen ha hm)

/-- `modBits` is in `CorePolyTimeFn`. -/
theorem core_modBits {bLenFn fa fm : Word → Word}
    (hbLen : CorePolyTimeFn bLenFn) (ha : CorePolyTimeFn fa) (hm : CorePolyTimeFn fm) :
    CorePolyTimeFn (fun x => modBits (bLenFn x).length (fa x) (fm x)) :=
  core_snd_of (core_divModBits hbLen ha hm)

/-- Fixed-width `B`-bit modular multiplication `(natOfWord a * natOfWord b) % natOfWord m`. -/
def modMulBits (B : Nat) (a b m : Word) : Word :=
  (modBits (2 * B) (mulBits (2 * B) a b) m).take B

/-- Exact specification of `modMulBits`. -/
theorem modMulBits_spec {B : Nat} {a b m : Word}
    (ha : a.length ≤ B) (hb : b.length ≤ B) (hm : m.length ≤ B) (hmPos : 0 < natOfWord m) :
    (modMulBits B a b m).length = B ∧
    natOfWord (modMulBits B a b m) = (natOfWord a * natOfWord b) % natOfWord m := by
  have hmulLen : (mulBits (2 * B) a b).length = 2 * B := mulBits_length (2 * B) a b
  have hmulVal : natOfWord (mulBits (2 * B) a b) = natOfWord a * natOfWord b := by
    rw [natOfWord_mulBits]
    have haLt : natOfWord a < 2 ^ B :=
      Nat.lt_of_lt_of_le (natOfWord_lt a) (Nat.pow_le_pow_right (by omega) ha)
    have hbLt : natOfWord b < 2 ^ B :=
      Nat.lt_of_lt_of_le (natOfWord_lt b) (Nat.pow_le_pow_right (by omega) hb)
    have hprod : natOfWord a * natOfWord b < 2 ^ (2 * B) := by
      rw [Nat.two_mul, Nat.pow_add]; exact Nat.mul_lt_mul'' haLt hbLt
    exact Nat.mod_eq_of_lt hprod
  rcases divModBits_spec (B := 2 * B) (a := mulBits (2 * B) a b) (m := m)
      (by rw [hmulLen]) (by omega) hmPos with ⟨_, hmodLen, _, hmodVal⟩
  have hremLt : natOfWord (modBits (2 * B) (mulBits (2 * B) a b) m) < 2 ^ B := by
    rw [hmodVal]
    exact Nat.lt_trans (Nat.mod_lt _ hmPos)
      (Nat.lt_of_lt_of_le (natOfWord_lt m) (Nat.pow_le_pow_right (by omega) hm))
  refine ⟨by simp [modMulBits, hmodLen]; omega, ?_⟩
  rw [modMulBits, natOfWord_take, Nat.mod_eq_of_lt hremLt, hmodVal, hmulVal]

private def modPowStep (B : Nat) (base m : Word) (acc : Word) (bitE : Bool) : Word :=
  let sq := modMulBits B acc acc m
  if bitE then modMulBits B sq base m else sq

/-- Fixed-width `B`-bit modular exponentiation `(natOfWord base ^ natOfWord e) % natOfWord m`. -/
def modPowBits (B : Nat) (base e m : Word) : Word :=
  let init := (modBits B (padWord B [true]) m).take B
  e.reverse.foldl (modPowStep B (padWord B base) m) init

/-- Exact specification of `modPowBits` for `B ≥ 1` and `0 < natOfWord m`. -/
theorem modPowBits_spec {B : Nat} (hB : 1 ≤ B) {base e m : Word}
    (hbase : base.length ≤ B) (hm : m.length ≤ B) (hmPos : 0 < natOfWord m) :
    (modPowBits B base e m).length = B ∧
    natOfWord (modPowBits B base e m) = (natOfWord base ^ natOfWord e) % natOfWord m := by
  have hbaseP : (padWord B base).length = B := padWord_length B base
  have hbaseVal : natOfWord (padWord B base) = natOfWord base := natOfWord_padWord_eq hbase
  have hstep : ∀ (ys acc : Word), acc.length = B → natOfWord acc < natOfWord m →
      (ys.foldl (modPowStep B (padWord B base) m) acc).length = B ∧
      natOfWord (ys.foldl (modPowStep B (padWord B base) m) acc) =
        (natOfWord acc ^ (2 ^ ys.length) * natOfWord base ^ natOfWord ys.reverse) % natOfWord m := by
    intro ys
    induction ys with
    | nil =>
        intro acc hacc hlt
        refine ⟨hacc, ?_⟩
        simp only [List.foldl_nil, List.length_nil, Nat.pow_zero, Nat.pow_one,
          List.reverse_nil, natOfWord, Nat.mul_one]
        exact (Nat.mod_eq_of_lt hlt).symm
    | cons bitE ys ih =>
        intro acc hacc _; rw [List.foldl_cons]
        rcases modMulBits_spec (B := B) (a := acc) (b := acc) (m := m)
            (le_of_eq hacc) (le_of_eq hacc) hm hmPos with ⟨hsqLen, hsqVal⟩
        have hnext : (modPowStep B (padWord B base) m acc bitE).length = B ∧
            natOfWord (modPowStep B (padWord B base) m acc bitE) =
              (natOfWord acc ^ 2 * natOfWord base ^ (if bitE then 1 else 0)) % natOfWord m := by
          cases bitE with
          | false =>
              refine ⟨hsqLen, ?_⟩
              simp [modPowStep, hsqVal, pow_two]
          | true =>
              rcases modMulBits_spec (B := B) (a := modMulBits B acc acc m)
                  (b := padWord B base) (m := m) (le_of_eq hsqLen) (le_of_eq hbaseP) hm hmPos with
                ⟨hmLen, hmVal⟩
              refine ⟨hmLen, ?_⟩
              simp only [modPowStep, ↓reduceIte, hmVal, hsqVal, hbaseVal, pow_two, Nat.pow_one]
              rw [Nat.mod_mul_mod]
        have hnextLt : natOfWord (modPowStep B (padWord B base) m acc bitE) < natOfWord m := by
          rw [hnext.2]; exact Nat.mod_lt _ hmPos
        rcases ih (modPowStep B (padWord B base) m acc bitE) hnext.1 hnextLt with ⟨hlen, hval⟩
        refine ⟨hlen, ?_⟩
        rw [hval, hnext.2]; simp only [List.length_cons, List.reverse_cons, natOfWord_append, List.length_reverse]
        have hbit : natOfWord [bitE] = if bitE then 1 else 0 := by cases bitE <;> rfl
        rw [hbit]
        have hmod :
            (((natOfWord acc ^ 2 * natOfWord base ^ (if bitE then 1 else 0)) % natOfWord m) ^
              2 ^ ys.length * natOfWord base ^ natOfWord ys.reverse) % natOfWord m =
            ((natOfWord acc ^ 2 * natOfWord base ^ (if bitE then 1 else 0)) ^ 2 ^ ys.length *
              natOfWord base ^ natOfWord ys.reverse) % natOfWord m := by
          rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        rw [hmod]
        congr 1
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add]
        have he1 : 2 * 2 ^ ys.length = 2 ^ (ys.length + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        have he2 : (if bitE then 1 else 0) * 2 ^ ys.length + natOfWord ys.reverse =
            natOfWord ys.reverse + 2 ^ ys.length * (if bitE then 1 else 0) := by ring
        rw [he1, he2]
  have h1Len : (padWord B [true]).length = B := padWord_length B [true]
  have h1Val : natOfWord (padWord B [true]) = 1 := by
    rw [natOfWord_padWord_eq (by simp [hB])]; rfl
  rcases divModBits_spec (B := B) (a := padWord B [true]) (m := m)
      (le_of_eq h1Len) hm hmPos with ⟨_, hinitLen, _, hinitVal⟩
  have hinitTake : (modBits B (padWord B [true]) m).take B = modBits B (padWord B [true]) m :=
    List.take_of_length_le (le_of_eq hinitLen)
  have hinitLt : natOfWord ((modBits B (padWord B [true]) m).take B) < natOfWord m := by
    rw [hinitTake, hinitVal]; exact Nat.mod_lt _ hmPos
  rcases hstep e.reverse _ (by rw [hinitTake, hinitLen]) hinitLt with ⟨hlen, hval⟩
  refine ⟨hlen, ?_⟩
  simp only [modPowBits]; rw [hval, hinitTake, hinitVal, h1Val, List.reverse_reverse]
  rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, Nat.one_pow, ← Nat.mul_mod, Nat.one_mul]

/-- Modular multiplication `modMulBits` is in `CorePolyTimeFn`. -/
theorem core_modMulBits {bLenFn fa fb fm : Word → Word}
    (hbLen : CorePolyTimeFn bLenFn) (ha : CorePolyTimeFn fa)
    (hb : CorePolyTimeFn fb) (hm : CorePolyTimeFn fm) :
    CorePolyTimeFn (fun x => modMulBits (bLenFn x).length (fa x) (fb x) (fm x)) := by
  have h2B : CorePolyTimeFn (fun x => bLenFn x ++ bLenFn x) := core_append hbLen hbLen
  have hmul : CorePolyTimeFn (fun x => mulBits (2 * (bLenFn x).length) (fa x) (fb x)) :=
    (core_mulBits h2B ha hb).of_eq fun x => by simp [Nat.two_mul]
  have hmod : CorePolyTimeFn (fun x => modBits (2 * (bLenFn x).length)
      (mulBits (2 * (bLenFn x).length) (fa x) (fb x)) (fm x)) :=
    (core_modBits h2B hmul hm).of_eq fun x => by simp [Nat.two_mul]
  exact core_takeLen hmod hbLen

/-- `modPowBits` is in `CorePolyTimeFn`. -/
theorem core_modPowBits {bLenFn fbase fexp fm : Word → Word}
    (hbLen : CorePolyTimeFn bLenFn) (hbase : CorePolyTimeFn fbase)
    (hexp : CorePolyTimeFn fexp) (hm : CorePolyTimeFn fm) :
    CorePolyTimeFn (fun x => modPowBits (bLenFn x).length (fbase x) (fexp x) (fm x)) := by
  rcases core_length_bound hbLen with ⟨cL, kL, hL⟩
  have hinit : CorePolyTimeFn (fun u =>
      (modBits (bLenFn u).length (padWord (bLenFn u).length [true]) (fm u)).take
        (bLenFn u).length) :=
    core_takeLen (core_modBits hbLen (core_padWord hbLen (core_const [true])) hm) hbLen
  have hstep : CorePolyTimeFn (fun p =>
      modPowStep (bLenFn (sndWord (sndWord p))).length
        (padWord (bLenFn (sndWord (sndWord p))).length (fbase (sndWord (sndWord p))))
        (fm (sndWord (sndWord p))) (fstWord (sndWord p)) ((fstWord p).headD false)) := by
    have hbit := core_headDefFalse core_fst; have hacc := core_fst_of core_snd
    have hu := core_snd_of core_snd; have hB := core_comp hbLen hu
    have hbaseP := core_padWord hB (core_comp hbase hu); have hmu := core_comp hm hu
    have hsq := core_modMulBits hB hacc hacc hmu; have hmul := core_modMulBits hB hsq hbaseP hmu
    exact (core_iteBool hbit hmul hsq).of_eq fun _ => rfl
  exact core_foldl_prefix_bounded (xsFn := fun u => (fexp u).reverse) (initFn := fun u =>
      (modBits (bLenFn u).length (padWord (bLenFn u).length [true]) (fm u)).take
        (bLenFn u).length)
    (stepFn := fun bitE acc u =>
      modPowStep (bLenFn u).length (padWord (bLenFn u).length (fbase u)) (fm u) acc bitE)
    (core_revWord hexp) hinit hstep cL kL
    (fun u k _ => by
      have hlen : ∀ (ys acc : Word), acc.length ≤ (bLenFn u).length →
          (ys.foldl (modPowStep (bLenFn u).length (padWord (bLenFn u).length (fbase u)) (fm u))
            acc).length ≤ (bLenFn u).length := by
        intro ys
        induction ys with
        | nil => intro acc hacc; exact hacc
        | cons bitE ys ih =>
            intro acc _
            apply ih
            simp only [modPowStep, modMulBits]
            cases bitE <;> simp [List.length_take]
      exact Nat.le_trans (hlen _ _ (by simp [List.length_take])) (hL u))

/-- Fixed-width `B`-bit modular addition `(natOfWord a + natOfWord b) % natOfWord m`. -/
def modAddBits (B : Nat) (a b m : Word) : Word :=
  (modBits (B + 1) (addBits (padWord (B + 1) a) (padWord (B + 1) b)) m).take B

/-- Exact specification of `modAddBits`. -/
theorem modAddBits_spec {B : Nat} {a b m : Word}
    (ha : a.length ≤ B) (hb : b.length ≤ B) (hm : m.length ≤ B) (hmPos : 0 < natOfWord m) :
    (modAddBits B a b m).length = B ∧
    natOfWord (modAddBits B a b m) = (natOfWord a + natOfWord b) % natOfWord m := by
  have haP : (padWord (B + 1) a).length = B + 1 := padWord_length _ _
  have hbP : (padWord (B + 1) b).length = B + 1 := padWord_length _ _
  have hsumLen : (addBits (padWord (B + 1) a) (padWord (B + 1) b)).length = B + 1 := by
    rw [addBits_length (by rw [haP, hbP]), haP]
  have hsumVal : natOfWord (addBits (padWord (B + 1) a) (padWord (B + 1) b)) =
      natOfWord a + natOfWord b := by
    rw [natOfWord_addBits (by rw [haP, hbP]), haP, natOfWord_padWord_eq (by omega), natOfWord_padWord_eq (by omega)]
    have haLt : natOfWord a < 2 ^ B :=
      Nat.lt_of_lt_of_le (natOfWord_lt a) (Nat.pow_le_pow_right (by omega) ha)
    have hbLt : natOfWord b < 2 ^ B :=
      Nat.lt_of_lt_of_le (natOfWord_lt b) (Nat.pow_le_pow_right (by omega) hb)
    have hlt : natOfWord a + natOfWord b < 2 ^ (B + 1) := by rw [Nat.pow_succ]; omega
    exact Nat.mod_eq_of_lt hlt
  rcases divModBits_spec (B := B + 1) (a := addBits (padWord (B + 1) a) (padWord (B + 1) b))
      (m := m) (by rw [hsumLen]) (by omega) hmPos with ⟨_, hmodLen, _, hmodVal⟩
  have hremLt : natOfWord (modBits (B + 1) (addBits (padWord (B + 1) a) (padWord (B + 1) b)) m) <
      2 ^ B := by
    rw [hmodVal]
    exact Nat.lt_trans (Nat.mod_lt _ hmPos)
      (Nat.lt_of_lt_of_le (natOfWord_lt m) (Nat.pow_le_pow_right (by omega) hm))
  refine ⟨by simp [modAddBits, hmodLen], ?_⟩
  rw [modAddBits, natOfWord_take, Nat.mod_eq_of_lt hremLt, hmodVal, hsumVal]

/-- `modAddBits` is in `CorePolyTimeFn`. -/
theorem core_modAddBits {bLenFn fa fb fm : Word → Word}
    (hbLen : CorePolyTimeFn bLenFn) (ha : CorePolyTimeFn fa)
    (hb : CorePolyTimeFn fb) (hm : CorePolyTimeFn fm) :
    CorePolyTimeFn (fun x => modAddBits (bLenFn x).length (fa x) (fb x) (fm x)) := by
  have hB1 : CorePolyTimeFn (fun x => true :: bLenFn x) := core_consBit_of hbLen true
  have hsum := core_addBits (core_padWord hB1 ha) (core_padWord hB1 hb); have hmod := core_modBits hB1 hsum hm
  exact (core_takeLen hmod hbLen).of_eq fun _ => rfl

/-- Fixed-width `B`-bit modular subtraction `(natOfWord a + natOfWord m - natOfWord b % natOfWord m) % natOfWord m`. -/
def modSubBits (B : Nat) (a b m : Word) : Word :=
  let bM := modBits B (padWord B b) m; let mP := padWord (B + 1) m
  let bP := padWord (B + 1) bM; let diff := subBits mP bP
  modAddBits B (padWord B a) (diff.take B) m

/-- Exact specification of `modSubBits`. -/
theorem modSubBits_spec {B : Nat} {a b m : Word}
    (ha : a.length ≤ B) (hb : b.length ≤ B) (hm : m.length ≤ B) (hmPos : 0 < natOfWord m) :
    (modSubBits B a b m).length = B ∧
    natOfWord (modSubBits B a b m) =
      (natOfWord a + (natOfWord m - natOfWord b % natOfWord m)) % natOfWord m := by
  have hbP : (padWord B b).length = B := padWord_length B b
  rcases divModBits_spec (B := B) (a := padWord B b) (m := m) (le_of_eq hbP) hm hmPos with
    ⟨_, hbMLen, _, hbMVal⟩
  rw [natOfWord_padWord_eq hb] at hbMVal
  have hbMLt : natOfWord (modBits B (padWord B b) m) < natOfWord m := by
    rw [hbMVal]; exact Nat.mod_lt _ hmPos
  have hdiffLen : (subBits (padWord (B + 1) m) (padWord (B + 1) (modBits B (padWord B b) m))).length =
      B + 1 := by
    rw [subBits_length (by rw [padWord_length, padWord_length]), padWord_length]
  have hdiffVal : natOfWord (subBits (padWord (B + 1) m)
      (padWord (B + 1) (modBits B (padWord B b) m))) =
      natOfWord m - natOfWord b % natOfWord m := by
    rw [natOfWord_subBits (by rw [padWord_length, padWord_length])
      (by rw [natOfWord_padWord_eq (by omega), natOfWord_padWord_eq (by omega)]; omega)]
    rw [natOfWord_padWord_eq (by omega), natOfWord_padWord_eq (by omega), hbMVal]
  have hdiffLt : natOfWord (subBits (padWord (B + 1) m)
      (padWord (B + 1) (modBits B (padWord B b) m))) < 2 ^ B := by
    rw [hdiffVal]
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.lt_of_lt_of_le (natOfWord_lt m) (Nat.pow_le_pow_right (by omega) hm))
  have htakeVal : natOfWord ((subBits (padWord (B + 1) m)
      (padWord (B + 1) (modBits B (padWord B b) m))).take B) =
      natOfWord m - natOfWord b % natOfWord m := by
    rw [natOfWord_take, Nat.mod_eq_of_lt hdiffLt, hdiffVal]
  rcases modAddBits_spec (B := B) (a := padWord B a)
      (b := (subBits (padWord (B + 1) m) (padWord (B + 1) (modBits B (padWord B b) m))).take B)
      (m := m) (le_of_eq (padWord_length B a)) (by simp [List.length_take]) hm hmPos with
    ⟨hlen, hval⟩
  refine ⟨hlen, ?_⟩
  simpa [modSubBits, natOfWord_padWord_eq ha, htakeVal] using hval

/-- `modSubBits` is in `CorePolyTimeFn`. -/
theorem core_modSubBits {bLenFn fa fb fm : Word → Word}
    (hbLen : CorePolyTimeFn bLenFn) (ha : CorePolyTimeFn fa)
    (hb : CorePolyTimeFn fb) (hm : CorePolyTimeFn fm) :
    CorePolyTimeFn (fun x => modSubBits (bLenFn x).length (fa x) (fb x) (fm x)) := by
  have hB1 : CorePolyTimeFn (fun x => true :: bLenFn x) := core_consBit_of hbLen true
  have hbM := core_modBits hbLen (core_padWord hbLen hb) hm
  have hdiff := core_subBits (core_padWord hB1 hm) (core_padWord hB1 hbM)
  exact (core_modAddBits hbLen (core_padWord hbLen ha) (core_takeLen hdiff hbLen) hm).of_eq
    fun _ => rfl

/-!
## Section 2: Kannan's Fixed-Polynomial Circuit Diagonalizer in `Σ₃^P` (and `Σ₄^P`)
-/

/-- Certified `CorePolyTimeFn` emptiness test returning `[true]` iff `f x = []`. -/
theorem core_isEmpty {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [(f x).isEmpty]) :=
  (core_isNil_of hf).of_eq fun x => by cases f x <;> rfl

private theorem not_isEmpty_eq_decide (l : List Bool) :
    (!l.isEmpty) = decide (0 < l.length) := by
  cases l <;> rfl

/-- One unary doubling step for computing `ceilLog2` in `CorePolyTimeFn`. -/
private def ceilLog2Step (targetU : Word) (st : Word) : Word :=
  let cur := fstWord st; let cnt := sndWord st
  if !(targetU.drop cur.length).isEmpty then
    pairWord (cur ++ cur) (true :: cnt)
  else
    st

/-- Unary state `(2 ^ ceilLog2 n, ceilLog2 n)` computed by `n` steps of `ceilLog2Step`. -/
def ceilLog2Pair (n : Nat) : Word :=
  Nat.repeat (ceilLog2Step (unaryWord n)) n (pairWord [true] [])

/-- Ceiling base-2 logarithm `ceilLog2 n`, satisfying `n ≤ 2 ^ ceilLog2 n < 2 * n` for `n ≥ 1`. -/
def ceilLog2 (n : Nat) : Nat := (sndWord (ceilLog2Pair n)).length

/-- Smallest power of 2 at least `n` (`= 2 ^ ceilLog2 n`). -/
def pow2Ge (n : Nat) : Nat := (fstWord (ceilLog2Pair n)).length

private theorem ceilLog2Pair_inv (n : Nat) :
    ∀ k : Nat, ∃ L : Nat,
      Nat.repeat (ceilLog2Step (unaryWord n)) k (pairWord [true] []) =
        pairWord (unaryWord (2 ^ L)) (unaryWord L) ∧
      (L ≤ k) ∧
      (2 ^ L < n → L = k) ∧
      (1 ≤ n → 2 ^ L < 2 * n) := by
  intro k
  induction k with
  | zero =>
      refine ⟨0, rfl, le_rfl, fun _ => rfl, fun hn => by omega⟩
  | succ k ih =>
      rcases ih with ⟨L, hrep, hLk, hlt, hub⟩
      have hstep : Nat.repeat (ceilLog2Step (unaryWord n)) (k + 1) (pairWord [true] []) =
          ceilLog2Step (unaryWord n)
            (Nat.repeat (ceilLog2Step (unaryWord n)) k (pairWord [true] [])) := rfl
      rw [hstep, hrep]
      simp only [ceilLog2Step, fstWord_pairWord, sndWord_pairWord, unaryWord_length,
        not_isEmpty_eq_decide, List.length_drop]
      by_cases hltN : 2 ^ L < n
      · have hpos : 0 < n - 2 ^ L := by omega
        simp only [decide_eq_true hpos, ↓reduceIte]
        have hcat : unaryWord (2 ^ L) ++ unaryWord (2 ^ L) = unaryWord (2 ^ (L + 1)) := by
          simp only [unaryWord, ← List.replicate_add]
          congr 1; rw [Nat.pow_succ]; omega
        have hcons : true :: unaryWord L = unaryWord (L + 1) := by simp [unaryWord, List.replicate_succ]
        refine ⟨L + 1, by rw [hcat, hcons], by omega, fun _ => by have := hlt hltN; omega,
          fun _ => by rw [Nat.pow_succ]; omega⟩
      · have hnotPos : ¬ (0 < n - 2 ^ L) := by omega
        simp only [decide_eq_false hnotPos, Bool.false_eq_true, ↓reduceIte]
        exact ⟨L, rfl, by omega, fun h => False.elim (hltN h), hub⟩

/-- Exact characterization of `ceilLog2` and `pow2Ge`: for `n ≥ 1`,
`pow2Ge n = 2 ^ ceilLog2 n` and `n ≤ 2 ^ ceilLog2 n < 2 * n`. -/
theorem ceilLog2_spec {n : Nat} (hn : 1 ≤ n) :
    pow2Ge n = 2 ^ ceilLog2 n ∧ n ≤ 2 ^ ceilLog2 n ∧ 2 ^ ceilLog2 n < 2 * n := by
  rcases ceilLog2Pair_inv n n with ⟨L, hrep, _, hlt, hub⟩
  have hL : ceilLog2 n = L := by simp [ceilLog2, ceilLog2Pair, hrep, sndWord_pairWord, unaryWord_length]
  have hP : pow2Ge n = 2 ^ L := by simp [pow2Ge, ceilLog2Pair, hrep, fstWord_pairWord, unaryWord_length]
  have hge : n ≤ 2 ^ L := by
    by_contra h
    have hlt' : 2 ^ L < n := Nat.lt_of_not_ge h
    have hEq : L = n := hlt hlt'
    have hgt : n < 2 ^ n := Nat.lt_two_pow_self
    rw [hEq] at hlt'
    omega
  exact ⟨by rw [hP, hL], by rw [hL]; exact hge, by rw [hL]; exact hub hn⟩

/-- `ceilLog2Pair (x.length + 2)` is in `CorePolyTimeFn`. -/
theorem core_ceilLog2Pair_plus2 :
    CorePolyTimeFn (fun x : Word => ceilLog2Pair (x.length + 2)) := by
  have hu : CorePolyTimeFn (fun x : Word => unaryWord (x.length + 2)) :=
    core_polyExpr_unary (PolyExpr.add .var (.const 2))
  have hstep : CorePolyTimeFn (fun p =>
      ceilLog2Step (unaryWord ((sndWord p).length + 2)) (fstWord p)) := by
    have hst := core_fst; have hx := core_snd; have hcur := core_fst_of hst; have hcnt := core_snd_of hst
    have htarget := core_comp hu hx; have hcond := core_notBool (core_isEmpty (core_dropLen htarget hcur))
    have hthen := core_pair (core_append hcur hcur) (core_consBit_of hcnt true)
    exact (core_iteBool hcond hthen hst).of_eq fun _ => rfl
  refine (core_natRepeat_bounded (fuelFn := fun x => unaryWord (x.length + 2))
    (initFn := fun _ => pairWord [true] [])
    (stepFn := fun st x => ceilLog2Step (unaryWord (x.length + 2)) st)
    hu (core_const (pairWord [true] [])) hstep 12 1 (fun x k hk => ?_)).of_eq fun x => by
      simp [ceilLog2Pair, unaryWord_length]
  rcases ceilLog2Pair_inv (x.length + 2) k with ⟨L, hrep, hLk, _, hub⟩
  rw [hrep, pairWord_length, unaryWord_length, unaryWord_length, Nat.pow_one]
  have hkLe : k ≤ x.length + 2 := by simpa [unaryWord_length] using hk
  have h2L : 2 ^ L < 2 * (x.length + 2) := hub (by omega); omega

/-- Input-bit width `m(n) = (k + 2) * ceilLog2 (n + 2) + 4` for Kannan's degree-`k` diagonalizer. -/
def kannanM (k n : Nat) : Nat := (k + 2) * ceilLog2 (n + 2) + 4

/-- Truth-table length `2 ^ kannanM k n` for Kannan's degree-`k` diagonalizer. -/
def kannanT (k n : Nat) : Nat := 2 ^ kannanM k n

/-- Polynomial upper and super-`n ^ (k + 1)` lower bounds on `kannanT k n`. -/
theorem kannanT_bounds (k n : Nat) :
    16 * (n + 2) ^ (k + 2) ≤ kannanT k n ∧
    kannanT k n ≤ 16 * 2 ^ (k + 2) * (n + 2) ^ (k + 2) := by
  rcases ceilLog2_spec (n := n + 2) (by omega) with ⟨_, hlo, hhi⟩
  have hT : kannanT k n = 16 * (2 ^ ceilLog2 (n + 2)) ^ (k + 2) := by
    simp only [kannanT, kannanM]; rw [Nat.pow_add, Nat.mul_comm (k + 2), Nat.pow_mul, Nat.mul_comm]
  rw [hT]
  constructor
  · exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hlo (k + 2))
  · calc
      16 * (2 ^ ceilLog2 (n + 2)) ^ (k + 2)
          ≤ 16 * (2 * (n + 2)) ^ (k + 2) :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (le_of_lt hhi) (k + 2))
      _ = 16 * 2 ^ (k + 2) * (n + 2) ^ (k + 2) := by rw [Nat.mul_pow]; ring

/-- Explicit threshold `kannanThreshold k` above which `kannanM k n ≤ n` and Shannon counting beats
all size-`n ^ k` circuits on `kannanM k n` inputs. -/
def kannanThreshold (k : Nat) : Nat := (k + 2) * (8 * (k + 2) + 12) + 16

private theorem linear_le_pow2_of_large (C m : Nat) (hC : 1 ≤ C) (hm : 4 * C + 8 ≤ m) :
    C * m + 8 ≤ 2 ^ m := by
  have h16 : ∀ t : Nat, (4 * t + 8) ^ 2 ≤ 16 ^ (t + 2) := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
        have hstep : (4 * (t + 1) + 8) ^ 2 ≤ 16 * (4 * t + 8) ^ 2 := by
          have : (4 * (t + 1) + 8) ^ 2 = 16 * t ^ 2 + 96 * t + 144 := by ring
          have : 16 * (4 * t + 8) ^ 2 = 256 * t ^ 2 + 1024 * t + 1024 := by ring
          omega
        calc (4 * (t + 1) + 8) ^ 2 ≤ 16 * (4 * t + 8) ^ 2 := hstep
          _ ≤ 16 * 16 ^ (t + 2) := Nat.mul_le_mul_left 16 ih
          _ = 16 ^ (t + 3) := by ring
  have hbase : C * (4 * C + 8) + 8 ≤ 2 ^ (4 * C + 8) := by
    have hsq := h16 C
    have hpow : 16 ^ (C + 2) = 2 ^ (4 * C + 8) := by
      rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_mul, show 4 * (C + 2) = 4 * C + 8 by omega]
    rw [hpow] at hsq
    have hle : C * (4 * C + 8) + 8 ≤ (4 * C + 8) ^ 2 := by
      have : (4 * C + 8) ^ 2 = 16 * C ^ 2 + 64 * C + 64 := by ring
      have : C * (4 * C + 8) + 8 = 4 * C ^ 2 + 8 * C + 8 := by ring
      omega
    exact Nat.le_trans hle hsq
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simpa using hbase
  | succ d ih =>
      have hge : 2 ^ (4 * C + 8) ≤ 2 ^ (4 * C + 8 + d) :=
        Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega)
      have hC1 : C ≤ 2 ^ (4 * C + 8 + d) := by
        have hC0 : C ≤ C * (4 * C + 8) + 8 := by
          have : C * 1 ≤ C * (4 * C + 8) := Nat.mul_le_mul_left C (by omega)
          omega
        exact Nat.le_trans (Nat.le_trans hC0 hbase) hge
      have hmulAdd : C * (4 * C + 8 + (d + 1)) + 8 = (C * (4 * C + 8 + d) + 8) + C := by ring
      rw [hmulAdd, show 4 * C + 8 + (d + 1) = (4 * C + 8 + d) + 1 by omega, Nat.pow_succ]
      omega

/-- Above `kannanThreshold k`, `kannanM k n ≤ n`, the circuit-counting bound holds strictly, and
wire-width `kannanM k n` suffices for size-`n ^ k` circuits. -/
theorem kannan_params_ok {k n : Nat} (hk : 1 ≤ k) (hn : kannanThreshold k ≤ n) :
    kannanM k n ≤ n ∧
    (n ^ k + kannanM k n + 2) ^ (2 * n ^ k + 2) < 2 ^ (kannanT k n) ∧
    n ^ k + kannanM k n + 2 < 2 ^ (kannanM k n) := by
  have hmLe : kannanM k n ≤ n := by
    rcases ceilLog2_spec (n := n + 2) (by omega) with ⟨_, _, hhi⟩
    set L := ceilLog2 (n + 2)
    by_cases hL : L ≤ 8 * (k + 2) + 10
    · simp only [kannanM, kannanThreshold] at hn ⊢
      nlinarith
    · have hLbig : 4 * (2 * (k + 2)) + 8 ≤ L - 1 := by omega
      have hlin := linear_le_pow2_of_large (2 * (k + 2)) (L - 1) (by omega) hLbig
      have h2L : 2 ^ L = 2 * 2 ^ (L - 1) := by
        cases hL' : L with
        | zero => omega
        | succ L' => simp [Nat.pow_succ, Nat.mul_comm]
      have hpowLt : 2 ^ (L - 1) < n + 2 := by omega
      have hLle : L ≤ 2 * (L - 1) := by omega
      have hmul : (k + 2) * L ≤ 2 * (k + 2) * (L - 1) := by
        have := Nat.mul_le_mul_left (k + 2) hLle
        linarith
      change (k + 2) * L + 4 ≤ n; omega
  have hTlo := (kannanT_bounds k n).1
  have hB : n ^ k + kannanM k n + 2 ≤ (n + 2) ^ (k + 1) := by
    have hnk : n ^ k ≤ (n + 2) ^ k := Nat.pow_le_pow_left (by omega) k
    have h1 : n + 2 ≤ (n + 2) ^ k := by
      calc n + 2 = (n + 2) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (n + 2) ^ k := Nat.pow_le_pow_right (by omega) hk
    calc n ^ k + kannanM k n + 2 ≤ (n + 2) ^ k + (n + 2) := by omega
      _ ≤ 2 * (n + 2) ^ k := by omega
      _ ≤ (n + 2) * (n + 2) ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = (n + 2) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hExp : 2 * n ^ k + 2 ≤ 4 * (n + 2) ^ k := by
    have hnk : n ^ k ≤ (n + 2) ^ k := Nat.pow_le_pow_left (by omega) k
    have h1 : 1 ≤ (n + 2) ^ k := Nat.one_le_pow _ _ (by omega); omega
  have hcnt : (n ^ k + kannanM k n + 2) ^ (2 * n ^ k + 2) < 2 ^ (kannanT k n) := by
    have hbaseLt : n + 2 < 2 ^ (n + 2) := Nat.lt_two_pow_self
    have h1 : (n ^ k + kannanM k n + 2) ^ (2 * n ^ k + 2) ≤
        ((n + 2) ^ (k + 1)) ^ (4 * (n + 2) ^ k) := by
      calc _ ≤ ((n + 2) ^ (k + 1)) ^ (2 * n ^ k + 2) := Nat.pow_le_pow_left hB _
        _ ≤ ((n + 2) ^ (k + 1)) ^ (4 * (n + 2) ^ k) :=
          Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hExp
    have h2 : ((n + 2) ^ (k + 1)) ^ (4 * (n + 2) ^ k) <
        (2 ^ (n + 2)) ^ ((k + 1) * (4 * (n + 2) ^ k)) := by
      rw [← Nat.pow_mul]; have hpow1 : 1 ≤ (n + 2) ^ k := Nat.one_le_pow _ _ (by omega)
      have hexpPos : (k + 1) * (4 * (n + 2) ^ k) ≠ 0 := by nlinarith
      exact Nat.pow_lt_pow_left hbaseLt hexpPos
    have h3 : (2 ^ (n + 2)) ^ ((k + 1) * (4 * (n + 2) ^ k)) =
        2 ^ (4 * (k + 1) * (n + 2) ^ (k + 1)) := by
      rw [← Nat.pow_mul]
      congr 1
      rw [Nat.pow_succ]; ring
    have h4 : 4 * (k + 1) * (n + 2) ^ (k + 1) ≤ 16 * (n + 2) ^ (k + 2) := by
      have hkLe : k + 1 ≤ n + 2 := by simp [kannanThreshold] at hn; nlinarith
      have hmul : 4 * (k + 1) * (n + 2) ^ (k + 1) ≤ 4 * (n + 2) * (n + 2) ^ (k + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hkLe)
      calc _ ≤ 4 * (n + 2) * (n + 2) ^ (k + 1) := hmul
        _ = 4 * (n + 2) ^ (k + 2) := by rw [Nat.pow_succ]; ring
        _ ≤ 16 * (n + 2) ^ (k + 2) := by omega
    calc _ ≤ ((n + 2) ^ (k + 1)) ^ (4 * (n + 2) ^ k) := h1
      _ < 2 ^ (4 * (k + 1) * (n + 2) ^ (k + 1)) := h3 ▸ h2
      _ ≤ 2 ^ (16 * (n + 2) ^ (k + 2)) := Nat.pow_le_pow_right (by omega) h4
      _ ≤ 2 ^ (kannanT k n) := Nat.pow_le_pow_right (by omega) hTlo
  have hwire : n ^ k + kannanM k n + 2 < 2 ^ (kannanM k n) := by
    have hpow : (n + 2) ^ (k + 1) < 16 * (n + 2) ^ (k + 2) := by
      have h1 : (n + 2) ^ (k + 1) ≤ (n + 2) ^ (k + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hpos : 1 ≤ (n + 2) ^ (k + 2) := Nat.one_le_pow _ _ (by omega); omega
    exact Nat.lt_of_le_of_lt hB (Nat.lt_of_lt_of_le hpow hTlo)
  exact ⟨hmLe, hcnt, hwire⟩

/-- Helper predicate: Boolean truth table `T` of length `2 ^ m` is computed by circuit code `code`
of size `S` and wire-index width `w`. -/
def codeComputesTT (m S w : Nat) (code T : Word) : Bool :=
  (List.range (2 ^ m)).all fun i =>
    evalCircuitRaw m S w code (wordOfNatLen m i) == T.getD i false

private theorem codeComputesTT_eq_true_iff (m S w : Nat) (code T : Word) :
    codeComputesTT m S w code T = true ↔
      ∀ i : Fin (2 ^ m), evalCircuitRaw m S w code (wordOfFin m i) = T.getD i.val false := by
  simp only [codeComputesTT, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro h i
    simpa [wordOfFin] using h i.val i.isLt
  · intro h i hi
    simpa [wordOfFin] using h ⟨i, hi⟩

/-- `codeComputesTT` is in `CorePolyTimeFn` when `2 ^ m` is supplied as a polynomial-length unary
word `pow2MFn`. -/
theorem core_codeComputesTT {mFn sFn wFn pow2MFn codeFn tFn : Word → Word}
    (hm : CorePolyTimeFn mFn) (hs : CorePolyTimeFn sFn) (hw : CorePolyTimeFn wFn)
    (hpow2M : CorePolyTimeFn pow2MFn) (hcode : CorePolyTimeFn codeFn) (ht : CorePolyTimeFn tFn)
    (hpowEq : ∀ x, (pow2MFn x).length = 2 ^ (mFn x).length) :
    CorePolyTimeFn (fun x =>
      [codeComputesTT (mFn x).length (sFn x).length (wFn x).length (codeFn x) (tFn x)]) := by
  rcases core_length_bound hm with ⟨cM, kM, hM⟩
  rcases core_length_bound hpow2M with ⟨cP, kP, hP⟩
  let step : Word → Word → Word := fun st x =>
    let idxU := fstWord st; let rest := sndWord st
    let idxBin := fstWord rest; let okB := (sndWord rest).headD false
    let bit := evalCircuitRaw (mFn x).length (sFn x).length (wFn x).length (codeFn x) idxBin
    let tbit := (tFn x).getD idxU.length false; let nextOk := okB && (bit == tbit)
    let nextBin := addBits idxBin (padWord (mFn x).length [true])
    pairWord (true :: idxU) (pairWord nextBin [nextOk])
  have hstep : CorePolyTimeFn (fun p => step (fstWord p) (sndWord p)) := by
    have hst := core_fst; have hx := core_snd; have hidxU := core_fst_of hst; have hrest := core_snd_of hst
    have hidxBin := core_fst_of hrest; have hok := core_headDefFalse (core_snd_of hrest)
    have hmx := core_comp hm hx; have hsx := core_comp hs hx
    have hwx := core_comp hw hx; have hcodex := core_comp hcode hx; have htx := core_comp ht hx
    have hbit := core_evalCircuitRaw hmx hsx hwx hcodex hidxBin
    have htbit := core_getBit htx hidxU; have hnextOk := core_andBool hok (core_notBool (core_xorBool hbit htbit))
    have hnextBin := core_addBits hidxBin (core_padWord hmx (core_const [true]))
    exact (core_pair (core_consBit_of hidxU true) (core_pair hnextBin hnextOk)).of_eq fun p => by
      simp only [step]
      cases (sndWord (sndWord (fstWord p))).headD false <;>
        cases evalCircuitRaw (mFn (sndWord p)).length (sFn (sndWord p)).length
          (wFn (sndWord p)).length (codeFn (sndWord p)) (fstWord (sndWord (fstWord p))) <;>
        cases (tFn (sndWord p)).getD (fstWord (fstWord p)).length false <;> rfl
  have hrep : ∀ (x : Word) (j : Nat), j ≤ 2 ^ (mFn x).length →
      Nat.repeat (fun st => step st x) j
        (pairWord [] (pairWord (List.replicate (mFn x).length false) [true])) =
      pairWord (unaryWord j)
        (pairWord (wordOfNatLen (mFn x).length j)
          [(List.range j).all fun i =>
            evalCircuitRaw (mFn x).length (sFn x).length (wFn x).length (codeFn x)
              (wordOfNatLen (mFn x).length i) == (tFn x).getD i false]) := by
    intro x j
    induction j with
    | zero =>
        intro _
        have hzero : wordOfNatLen (mFn x).length 0 = List.replicate (mFn x).length false := by
          have h := wordOfNatLen_natOfWord (List.replicate (mFn x).length false)
          simpa [natOfWord_replicate_false] using h
        simp [Nat.repeat, unaryWord, hzero]
    | succ j ih =>
        intro hj
        change step (Nat.repeat (fun st => step st x) j _) x = _
        rw [ih (by omega)]; simp only [step, fstWord_pairWord, sndWord_pairWord, unaryWord_length, List.headD_cons]
        have hcons : true :: unaryWord j = unaryWord (j + 1) := by simp [unaryWord, List.replicate_succ]
        have hbin : addBits (wordOfNatLen (mFn x).length j)
            (padWord (mFn x).length [true]) = wordOfNatLen (mFn x).length (j + 1) := by
          by_cases hm0 : (mFn x).length = 0
          · simp [hm0, wordOfNatLen, addBits, padWord]
          · have hlen : (addBits (wordOfNatLen (mFn x).length j)
                (padWord (mFn x).length [true])).length = (mFn x).length := by
              rw [addBits_length (by rw [wordOfNatLen_length, padWord_length]), wordOfNatLen_length]
            have hnat : natOfWord (addBits (wordOfNatLen (mFn x).length j)
                (padWord (mFn x).length [true])) = (j + 1) % 2 ^ (mFn x).length := by
              rw [natOfWord_addBits (by rw [wordOfNatLen_length, padWord_length]), wordOfNatLen_length,
                natOfWord_wordOfNatLen, natOfWord_padWord_eq (by simp; omega)]
              have h1 : natOfWord [true] = 1 := rfl
              rw [h1, Nat.mod_eq_of_lt (by omega : j < 2 ^ (mFn x).length)]
            have hinv := wordOfNatLen_natOfWord (addBits (wordOfNatLen (mFn x).length j)
              (padWord (mFn x).length [true]))
            rw [hlen, hnat] at hinv
            have hmodEq : wordOfNatLen (mFn x).length ((j + 1) % 2 ^ (mFn x).length) =
                wordOfNatLen (mFn x).length (j + 1) := by
              have h2 := wordOfNatLen_natOfWord (wordOfNatLen (mFn x).length (j + 1))
              simpa [wordOfNatLen_length, natOfWord_wordOfNatLen] using h2
            rw [← hinv, hmodEq]
        have hall : ((List.range j).all (fun i =>
              evalCircuitRaw (mFn x).length (sFn x).length (wFn x).length (codeFn x)
                (wordOfNatLen (mFn x).length i) == (tFn x).getD i false) &&
            (evalCircuitRaw (mFn x).length (sFn x).length (wFn x).length (codeFn x)
                (wordOfNatLen (mFn x).length j) == (tFn x).getD j false)) =
            (List.range (j + 1)).all (fun i =>
              evalCircuitRaw (mFn x).length (sFn x).length (wFn x).length (codeFn x)
                (wordOfNatLen (mFn x).length i) == (tFn x).getD i false) := by
          rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
        rw [hcons, hbin, hall]
  have hloop := core_natRepeat_bounded (fuelFn := pow2MFn)
    (initFn := fun x => pairWord [] (pairWord (List.replicate (mFn x).length false) [true]))
    (stepFn := step)
    hpow2M (core_pair (core_const []) (core_pair (core_replicateFalse hm) (core_const [true])))
    hstep (2 * cP + 2 * cM + 6) (max kP kM) (fun x j hj => by
      have hj' : j ≤ 2 ^ (mFn x).length := by rw [← hpowEq x]; exact hj
      rw [hrep x j hj', pairWord_length, pairWord_length, unaryWord_length,
        wordOfNatLen_length, List.length_singleton]
      have h1 : (x.length + 1) ^ kP ≤ (x.length + 1) ^ max kP kM :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
      have h2 : (x.length + 1) ^ kM ≤ (x.length + 1) ^ max kP kM :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
      have h3 : 1 ≤ (x.length + 1) ^ max kP kM := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hP' : j ≤ cP * (x.length + 1) ^ max kP kM :=
        Nat.le_trans hj (Nat.le_trans (hP x) (Nat.mul_le_mul_left cP h1))
      have hM' : (mFn x).length ≤ cM * (x.length + 1) ^ max kP kM :=
        Nat.le_trans (hM x) (Nat.mul_le_mul_left cM h2)
      nlinarith)
  exact (core_snd_of (core_snd_of hloop)).of_eq fun x => by
    rw [hrep x (pow2MFn x).length (le_of_eq (hpowEq x)), hpowEq x]; simp [sndWord_pairWord, codeComputesTT]

/-- Truth table `T` of length `2 ^ m` is hard for size-`S` `BoolCircuit m`s. -/
def IsHardTT (m S : Nat) (T : Word) : Prop :=
  T.length = 2 ^ m ∧
  ∀ C : BoolCircuit m, C.size ≤ S → ∃ i : Fin (2 ^ m), C.eval (wordOfFin m i) ≠ T.getD i.val false

/-- Equivalence between `IsHardTT` and non-computability by every raw circuit code of size `S`
when wire width `w` satisfies `1 ≤ w` and `m + 2 + S ≤ 2 ^ w`. -/
theorem isHardTT_iff_forall_code {m S w : Nat} (hw1 : 1 ≤ w) (hw : m + 2 + S ≤ 2 ^ w) {T : Word}
    (hT : T.length = 2 ^ m) :
    IsHardTT m S T ↔
      ∀ code : Word, code.length = w + S * (2 * w) → codeComputesTT m S w code T = false := by
  constructor
  · rintro ⟨_, hhard⟩ code hcode
    cases hcomp : codeComputesTT m S w code T with
    | false => rfl
    | true =>
        rw [codeComputesTT_eq_true_iff] at hcomp
        let C := circuitOfCode m S w code
        rcases hhard C (le_of_eq (circuitOfCode_size m S w code)) with ⟨i, hi⟩
        have heq := evalCircuitRaw_eq_circuitOfCode (n := m) (S := S) (w := w) (code := code)
          hw1 hw (wordOfFin m i)
        rw [← heq, hcomp i] at hi
        exact False.elim (hi rfl)
  · intro hall
    refine ⟨hT, fun C hC => ?_⟩
    let code := encCircuit S w C
    have hcodeLen : code.length = w + S * (2 * w) := encCircuit_length S w C
    have hne := hall code hcodeLen
    by_contra hnot
    push Not at hnot
    have htrue : codeComputesTT m S w code T = true := by
      rw [codeComputesTT_eq_true_iff]; intro i
      rw [evalCircuitRaw_encCircuit C hC hw1 hw (wordOfFin m i)]; exact hnot i
    rw [htrue] at hne
    cases hne

/-- Existence of a hard truth table at every `n ≥ kannanThreshold k`. -/
theorem exists_kannan_hard_tt {k n : Nat} (hk : 1 ≤ k) (hn : kannanThreshold k ≤ n) :
    ∃ t : Nat, t < 2 ^ (kannanT k n) ∧
      IsHardTT (kannanM k n) (n ^ k) (wordOfNatLen (kannanT k n) t) := by
  have hcnt := (kannan_params_ok hk hn).2.1
  rcases exists_hard_truth_table hcnt with ⟨T, hTlen, hThard⟩
  have hTlen' : T.length = kannanT k n := hTlen
  have hrec : wordOfNatLen (kannanT k n) (natOfWord T) = T := by
    rw [← hTlen']; exact wordOfNatLen_natOfWord T
  refine ⟨natOfWord T, ?_, ?_, ?_⟩
  · exact hTlen' ▸ natOfWord_lt T
  · exact wordOfNatLen_length _ _
  · rw [hrec]; exact hThard

/-- Lexicographically-first (under `natOfWord` ordering) hard truth table for degree `k` at input
length `n` (returning all-false below `kannanThreshold k`). -/
noncomputable def firstHardTT (k n : Nat) : Word := by
  classical
  exact if h : ∃ t : Nat, t < 2 ^ (kannanT k n) ∧
      IsHardTT (kannanM k n) (n ^ k) (wordOfNatLen (kannanT k n) t) then
    wordOfNatLen (kannanT k n) (Nat.find h)
  else
    List.replicate (kannanT k n) false

/-- Above `kannanThreshold k`, `firstHardTT k n` is hard and minimal among all length-`kannanT k n`
hard truth tables under `ltBits`. -/
theorem firstHardTT_spec {k n : Nat} (hk : 1 ≤ k) (hn : kannanThreshold k ≤ n) :
    IsHardTT (kannanM k n) (n ^ k) (firstHardTT k n) ∧
    ∀ T' : Word, T'.length = kannanT k n → ltBits T' (firstHardTT k n) = true →
      ¬ IsHardTT (kannanM k n) (n ^ k) T' := by
  classical
  have hex := exists_kannan_hard_tt hk hn
  have heq : firstHardTT k n = wordOfNatLen (kannanT k n) (Nat.find hex) := by
    simp only [firstHardTT, hex, ↓reduceDIte]
  have hspec := Nat.find_spec hex; rw [heq]
  refine ⟨hspec.2, fun T' hT'len hlt hhard => ?_⟩
  rw [ltBits_eq_decide (by rw [hT'len, wordOfNatLen_length]), decide_eq_true_eq,
    natOfWord_wordOfNatLen, Nat.mod_eq_of_lt hspec.1] at hlt
  have hmin := Nat.find_min hex hlt
  apply hmin
  refine ⟨Nat.lt_trans hlt hspec.1, ?_⟩
  rwa [← hT'len, wordOfNatLen_natOfWord T']

/-- Kannan's explicit fixed-polynomial circuit diagonalization language `L_k`: for `n ≥ kannanThreshold k`,
evaluates the lex-first hard truth table `firstHardTT k n` on the first `kannanM k n` input bits. -/
noncomputable def kannanDiagLang (k : Nat) : Lang := fun x =>
  if kannanThreshold k ≤ x.length then
    (firstHardTT k x.length).getD (natOfWord (x.take (kannanM k x.length))) false
  else
    false

/-- Unconditional circuit lower bound for Kannan's diagonalizer: `kannanDiagLang k ∉ SIZE(n ^ k)`. -/
theorem kannanDiagLang_not_inSize (k : Nat) (hk : 1 ≤ k) :
    ¬ InSize (fun n => n ^ k) (kannanDiagLang k) := by
  rintro ⟨N₀, hfam⟩
  let n := max N₀ (kannanThreshold k)
  have hn : kannanThreshold k ≤ n := le_max_right _ _
  rcases hfam n (le_max_left _ _) with ⟨C, hsz, heval⟩
  have hmLe : kannanM k n ≤ n := (kannan_params_ok hk hn).1; have hhard := (firstHardTT_spec hk hn).1
  let C_red : BoolCircuit (kannanM k n) := C.restrictTail hmLe
  have hCredSz : C_red.size ≤ n ^ k := by
    change (C.restrictTail hmLe).size ≤ n ^ k
    rw [BoolCircuit.restrictTail_size]; exact hsz
  rcases hhard.2 C_red hCredSz with ⟨i, hi⟩
  let x : Word := wordOfFin (kannanM k n) i ++ List.replicate (n - kannanM k n) false
  have hxLen : x.length = n := by
    simp only [x, List.length_append, wordOfFin_length, List.length_replicate]; omega
  have hxTake : x.take (kannanM k n) = wordOfFin (kannanM k n) i := by simp [x, List.take_left', wordOfFin_length]
  have hL : kannanDiagLang k x = (firstHardTT k n).getD i.val false := by
    simp only [kannanDiagLang, hxLen, hn, ↓reduceIte, hxTake, natOfWord_wordOfFin]
  have hC : C_red.eval (wordOfFin (kannanM k n) i) = C.eval x := by
    simpa [C_red, x] using BoolCircuit.eval_restrictTail hmLe C (wordOfFin (kannanM k n) i)
      (wordOfFin_length _ _)
  have hEq : C.eval x = kannanDiagLang k x := heval x hxLen
  rw [hC, hEq, hL] at hi
  exact hi rfl

/-- Repeats word `v` `u.length` times, yielding a word of length `u.length * v.length`. -/
def repeatUnaryMul (u v : Word) : Word :=
  (List.replicate u.length v).flatten

/-- Length of `repeatUnaryMul u v` is `u.length * v.length`. -/
theorem repeatUnaryMul_length (u v : Word) :
    (repeatUnaryMul u v).length = u.length * v.length := by
  simp [repeatUnaryMul]

/-- `repeatUnaryMul` is in `CorePolyTimeFn`. -/
theorem core_repeatUnaryMul {fu fv : Word → Word}
    (hu : CorePolyTimeFn fu) (hv : CorePolyTimeFn fv) :
    CorePolyTimeFn (fun x => repeatUnaryMul (fu x) (fv x)) := by
  rcases core_length_bound hu with ⟨cU, kU, hU⟩
  rcases core_length_bound hv with ⟨cV, kV, hV⟩
  have hstep : CorePolyTimeFn (fun p => fv (sndWord p) ++ fstWord p) :=
    core_append (core_comp hv core_snd) core_fst
  have hrep : ∀ (x : Word) (j : Nat),
      Nat.repeat (fun acc => fv x ++ acc) j [] = (List.replicate j (fv x)).flatten := by
    intro x j
    induction j with
    | zero => rfl
    | succ j ih => simp [Nat.repeat, List.replicate_succ, ih]
  refine (core_natRepeat_bounded (fuelFn := fu) (initFn := fun _ => [])
    (stepFn := fun acc x => fv x ++ acc) hu (core_const []) hstep (cU * cV) (kU + kV)
    (fun x j hj => ?_)).of_eq fun x => hrep x (fu x).length
  rw [hrep x j, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
  calc j * (fv x).length ≤ (fu x).length * (fv x).length := Nat.mul_le_mul_right _ hj
    _ ≤ (cU * (x.length + 1) ^ kU) * (cV * (x.length + 1) ^ kV) :=
      Nat.mul_le_mul (hU x) (hV x)
    _ = cU * cV * (x.length + 1) ^ (kU + kV) := by rw [Nat.pow_add]; ring

private def unaryPowConst (e : Nat) (u : Word) : Word :=
  match e with
  | 0 => [true]
  | e' + 1 => repeatUnaryMul u (unaryPowConst e' u)

private theorem unaryPowConst_length (e : Nat) (u : Word) :
    (unaryPowConst e u).length = u.length ^ e := by
  induction e with
  | zero => rfl
  | succ e ih =>
      simp only [unaryPowConst, repeatUnaryMul_length, ih, Nat.pow_succ, Nat.mul_comm]

private theorem core_unaryPowConst (e : Nat) {fu : Word → Word} (hu : CorePolyTimeFn fu) :
    CorePolyTimeFn (fun x => unaryPowConst e (fu x)) := by
  induction e with
  | zero => exact core_const [true]
  | succ e ih => exact core_repeatUnaryMul hu ih

/-- Polynomial expression upper-bounding `kannanT k n`. -/
def kannanTPoly (k : Nat) : PolyExpr :=
  PolyExpr.mul (.const (16 * 2 ^ (k + 2))) (PolyExpr.pow (PolyExpr.add .var (.const 2)) (k + 2))

/-- Polynomial expression upper-bounding circuit code length `w + S * (2 * w)` at `w = kannanM k n`,
`S = n ^ k`. -/
def kannanCodePoly (k : Nat) : PolyExpr :=
  PolyExpr.mul
    (PolyExpr.add (PolyExpr.mul (.const (k + 2)) (PolyExpr.add .var (.const 2))) (.const 4))
    (PolyExpr.add (PolyExpr.mul (.const 2) (PolyExpr.pow .var k)) (.const 1))

private theorem kannanM_le_linear (k n : Nat) : kannanM k n ≤ (k + 2) * (n + 2) + 4 := by
  rcases ceilLog2Pair_inv (n + 2) (n + 2) with ⟨L, hrep, hLe, _, _⟩
  have hL : ceilLog2 (n + 2) = L := by simp [ceilLog2, ceilLog2Pair, hrep, sndWord_pairWord, unaryWord_length]
  simp only [kannanM, hL]
  have := Nat.mul_le_mul_left (k + 2) hLe
  omega

private theorem kannanCodeLen_le (k n : Nat) :
    kannanM k n + n ^ k * (2 * kannanM k n) ≤ (kannanCodePoly k).eval n := by
  have hm := kannanM_le_linear k n
  have hfac : kannanM k n + n ^ k * (2 * kannanM k n) = kannanM k n * (2 * n ^ k + 1) := by ring
  rw [hfac]
  simpa [kannanCodePoly, PolyExpr.eval] using Nat.mul_le_mul_right (2 * n ^ k + 1) hm

private theorem kannanT_le_poly (k n : Nat) : kannanT k n ≤ (kannanTPoly k).eval n := by
  simpa [kannanTPoly, PolyExpr.eval] using (kannanT_bounds k n).2

/-- Unary word of length `kannanM k x.length`, computable in `CorePolyTimeFn`. -/
private def kannanMUnary (k : Nat) (x : Word) : Word :=
  repeatUnaryMul (unaryWord (k + 2)) (sndWord (ceilLog2Pair (x.length + 2))) ++ unaryWord 4

private theorem kannanMUnary_length (k : Nat) (x : Word) :
    (kannanMUnary k x).length = kannanM k x.length := by
  simp [kannanMUnary, repeatUnaryMul_length, unaryWord_length, kannanM, ceilLog2]

private theorem core_kannanMUnary (k : Nat) : CorePolyTimeFn (kannanMUnary k) :=
  core_append
    (core_repeatUnaryMul (core_const (unaryWord (k + 2))) (core_snd_of core_ceilLog2Pair_plus2))
    (core_const (unaryWord 4))

/-- Unary word of length `kannanT k x.length = 2 ^ kannanM k x.length`, computable in `CorePolyTimeFn`. -/
private def kannanTUnary (k : Nat) (x : Word) : Word :=
  repeatUnaryMul (unaryWord 16) (unaryPowConst (k + 2) (fstWord (ceilLog2Pair (x.length + 2))))

private theorem kannanTUnary_length (k : Nat) (x : Word) :
    (kannanTUnary k x).length = kannanT k x.length := by
  rcases ceilLog2_spec (n := x.length + 2) (by omega) with ⟨hpow, _, _⟩
  simp only [kannanTUnary, repeatUnaryMul_length, unaryWord_length, unaryPowConst_length, kannanT, kannanM]
  have hfst : (fstWord (ceilLog2Pair (x.length + 2))).length = 2 ^ ceilLog2 (x.length + 2) := hpow
  rw [hfst, ← Nat.pow_mul, Nat.pow_add, Nat.mul_comm (ceilLog2 (x.length + 2)) (k + 2), Nat.mul_comm 16]

private theorem core_kannanTUnary (k : Nat) : CorePolyTimeFn (kannanTUnary k) :=
  core_repeatUnaryMul (core_const (unaryWord 16))
    (core_unaryPowConst (k + 2) (core_fst_of core_ceilLog2Pair_plus2))

private def kannanSigma3V (k : Nat) : Lang := fun p =>
  let x := fstWord p; let r1 := sndWord p; let u := fstWord r1; let r2 := sndWord r1
  let v := fstWord r2; let w := sndWord r2; let n := x.length
  if !(x.drop (kannanThreshold k - 1)).isEmpty then
    let m := kannanM k n; let tLen := kannanT k n; let S := n ^ k; let cLen := m + S * (2 * m)
    let T := u.take tLen; let code := v.take cLen
    let T' := (v.drop ((kannanCodePoly k).eval n)).take tLen; let code' := w.take cLen
    let bitOk := getBitByBin T (x.take m); let hardOk := !(codeComputesTT m S m code T)
    let minOk := !(ltBits T' T) || codeComputesTT m S m code' T'
    bitOk && hardOk && minOk
  else
    false

private theorem kannanSigma3V_inP (k : Nat) : InP (kannanSigma3V k) := by
  have hx := core_fst; have hr1 := core_snd; have hu := core_fst_of hr1; have hr2 := core_snd_of hr1
  have hv := core_fst_of hr2; have hw := core_snd_of hr2
  have hmU := core_comp (core_kannanMUnary k) hx; have htU := core_comp (core_kannanTUnary k) hx
  have hSU : CorePolyTimeFn (fun p => unaryWord ((fstWord p).length ^ k)) :=
    (core_comp (core_polyExpr_unary (PolyExpr.pow .var k)) hx).of_eq fun _ => by simp [PolyExpr.eval]
  have hcodePolyU := core_comp (core_polyExpr_unary (kannanCodePoly k)) hx
  have hcLenU : CorePolyTimeFn (fun p =>
      kannanMUnary k (fstWord p) ++
        repeatUnaryMul (unaryWord ((fstWord p).length ^ k))
          (kannanMUnary k (fstWord p) ++ kannanMUnary k (fstWord p))) :=
    core_append hmU (core_repeatUnaryMul hSU (core_append hmU hmU))
  have hcLenEq : ∀ p : Word,
      (kannanMUnary k (fstWord p) ++
        repeatUnaryMul (unaryWord ((fstWord p).length ^ k))
          (kannanMUnary k (fstWord p) ++ kannanMUnary k (fstWord p))).length =
      kannanM k (fstWord p).length +
        (fstWord p).length ^ k * (2 * kannanM k (fstWord p).length) := by
    intro p; simp [repeatUnaryMul_length, unaryWord_length, kannanMUnary_length]; omega
  have hT : CorePolyTimeFn (fun p => (fstWord (sndWord p)).take (kannanT k (fstWord p).length)) :=
    (core_takeLen hu htU).of_eq fun p => by rw [kannanTUnary_length]
  have hcode : CorePolyTimeFn (fun p =>
      (fstWord (sndWord (sndWord p))).take
        (kannanM k (fstWord p).length +
          (fstWord p).length ^ k * (2 * kannanM k (fstWord p).length))) :=
    (core_takeLen hv hcLenU).of_eq fun p => by rw [hcLenEq]
  have hT' : CorePolyTimeFn (fun p =>
      ((fstWord (sndWord (sndWord p))).drop ((kannanCodePoly k).eval (fstWord p).length)).take
        (kannanT k (fstWord p).length)) :=
    (core_takeLen (core_dropLen hv hcodePolyU) htU).of_eq fun p => by
      rw [unaryWord_length, kannanTUnary_length]
  have hcode' : CorePolyTimeFn (fun p =>
      (sndWord (sndWord (sndWord p))).take
        (kannanM k (fstWord p).length +
          (fstWord p).length ^ k * (2 * kannanM k (fstWord p).length))) :=
    (core_takeLen hw hcLenU).of_eq fun p => by rw [hcLenEq]
  have hxTake : CorePolyTimeFn (fun p => (fstWord p).take (kannanM k (fstWord p).length)) :=
    (core_takeLen hx hmU).of_eq fun p => by rw [kannanMUnary_length]
  have hbitOk := core_getBitByBin hT hxTake
  have hcomp1 : CorePolyTimeFn (fun p =>
      [codeComputesTT (kannanM k (fstWord p).length) ((fstWord p).length ^ k)
        (kannanM k (fstWord p).length)
        ((fstWord (sndWord (sndWord p))).take
          (kannanM k (fstWord p).length +
            (fstWord p).length ^ k * (2 * kannanM k (fstWord p).length)))
        ((fstWord (sndWord p)).take (kannanT k (fstWord p).length))]) :=
    (core_codeComputesTT hmU hSU hmU htU hcode hT
      (fun p => by rw [kannanTUnary_length, kannanMUnary_length]; rfl)).of_eq fun p => by
        simp [kannanMUnary_length, unaryWord_length]
  have hcomp2 : CorePolyTimeFn (fun p =>
      [codeComputesTT (kannanM k (fstWord p).length) ((fstWord p).length ^ k)
        (kannanM k (fstWord p).length)
        ((sndWord (sndWord (sndWord p))).take
          (kannanM k (fstWord p).length +
            (fstWord p).length ^ k * (2 * kannanM k (fstWord p).length)))
        (((fstWord (sndWord (sndWord p))).drop ((kannanCodePoly k).eval (fstWord p).length)).take
          (kannanT k (fstWord p).length))]) :=
    (core_codeComputesTT hmU hSU hmU htU hcode' hT'
      (fun p => by rw [kannanTUnary_length, kannanMUnary_length]; rfl)).of_eq fun p => by
        simp [kannanMUnary_length, unaryWord_length]
  have hhardOk := core_notBool hcomp1; have hminOk := core_orBool (core_notBool (core_ltBits hT' hT)) hcomp2
  have hbody := core_andBool (core_andBool hbitOk hhardOk) hminOk
  have hge := core_notBool (core_isEmpty (core_dropLen hx (core_const (unaryWord (kannanThreshold k - 1)))))
  exact (core_iteBool hge hbody (core_const [false])).of_eq fun p => by
    simp only [kannanSigma3V, unaryWord_length]
    cases !((fstWord p).drop (kannanThreshold k - 1)).isEmpty <;> rfl

private theorem kannanSigma3V_of_ge {k : Nat} {x u v w : Word}
    (hge : (!(x.drop (kannanThreshold k - 1)).isEmpty) = true) :
    kannanSigma3V k (pairWord x (pairWord u (pairWord v w))) =
      (getBitByBin (u.take (kannanT k x.length)) (x.take (kannanM k x.length)) &&
        !(codeComputesTT (kannanM k x.length) (x.length ^ k) (kannanM k x.length)
            (v.take (kannanM k x.length + x.length ^ k * (2 * kannanM k x.length)))
            (u.take (kannanT k x.length))) &&
        (!(ltBits ((v.drop ((kannanCodePoly k).eval x.length)).take (kannanT k x.length))
            (u.take (kannanT k x.length))) ||
          codeComputesTT (kannanM k x.length) (x.length ^ k) (kannanM k x.length)
            (w.take (kannanM k x.length + x.length ^ k * (2 * kannanM k x.length)))
            ((v.drop ((kannanCodePoly k).eval x.length)).take (kannanT k x.length)))) := by
  simp only [kannanSigma3V, fstWord_pairWord, sndWord_pairWord, hge, ↓reduceIte]

/-- Kannan's diagonalization language `kannanDiagLang k` lies in `Σ₃^P` (`InSigma3`). -/
theorem kannanDiagLang_inSigma3 (k : Nat) (hk : 1 ≤ k) :
    InSigma3 (kannanDiagLang k) := by
  refine ⟨kannanTPoly k, PolyExpr.add (kannanCodePoly k) (kannanTPoly k), kannanCodePoly k,
    kannanSigma3V k, kannanSigma3V_inP k, fun x => ?_⟩
  have hthreshPos : 1 ≤ kannanThreshold k := by simp [kannanThreshold]
  have hgeEq : (!(x.drop (kannanThreshold k - 1)).isEmpty) =
      decide (kannanThreshold k ≤ x.length) := by
    rw [not_isEmpty_eq_decide, List.length_drop]
    by_cases h : kannanThreshold k ≤ x.length
    · rw [decide_eq_true (by omega), decide_eq_true h]
    · rw [decide_eq_false (by omega), decide_eq_false h]
  by_cases hn : kannanThreshold k ≤ x.length
  · have hgeT : (!(x.drop (kannanThreshold k - 1)).isEmpty) = true := by
      rw [hgeEq, decide_eq_true hn]
    have hparams := kannan_params_ok hk hn
    have hwire1 : 1 ≤ kannanM k x.length := by simp [kannanM]
    have hwire : kannanM k x.length + 2 + x.length ^ k ≤ 2 ^ (kannanM k x.length) := by
      have := hparams.2.2; omega
    have hTle : kannanT k x.length ≤ (kannanTPoly k).eval x.length := kannanT_le_poly k x.length
    have hCle : kannanM k x.length + x.length ^ k * (2 * kannanM k x.length) ≤
        (kannanCodePoly k).eval x.length :=
      kannanCodeLen_le k x.length
    simp only [kannanDiagLang, hn, ↓reduceIte]
    constructor
    · intro hbit
      let T0 := firstHardTT k x.length
      have hT0spec := firstHardTT_spec hk hn
      have hT0len : T0.length = kannanT k x.length := hT0spec.1.1
      let u := T0 ++ List.replicate ((kannanTPoly k).eval x.length - kannanT k x.length) false
      refine ⟨u, by simp only [u, List.length_append, hT0len, List.length_replicate]; omega,
        fun v hv => ?_⟩
      have huTake : u.take (kannanT k x.length) = T0 := by simp [u, List.take_left', hT0len]
      let code := v.take (kannanM k x.length + x.length ^ k * (2 * kannanM k x.length))
      have hcodeLen : code.length = kannanM k x.length + x.length ^ k * (2 * kannanM k x.length) := by
        simp only [code, List.length_take, hv, PolyExpr.eval]; omega
      let T' := (v.drop ((kannanCodePoly k).eval x.length)).take (kannanT k x.length)
      have hT'len : T'.length = kannanT k x.length := by
        simp only [T', List.length_take, List.length_drop, hv, PolyExpr.eval]; omega
      have hhardFalse :
          codeComputesTT (kannanM k x.length) (x.length ^ k) (kannanM k x.length) code T0 = false :=
        (isHardTT_iff_forall_code hwire1 hwire hT0len).mp hT0spec.1 code hcodeLen
      have hxTakeLen : (x.take (kannanM k x.length)).length = kannanM k x.length := by
        simp [List.length_take, hparams.1]
      have hbitT0 : getBitByBin T0 (x.take (kannanM k x.length)) = true := by
        rw [getBitByBin_eq_getD (by rw [hxTakeLen]; exact hwire1) (by rw [hxTakeLen, hT0len]; rfl)]; exact hbit
      by_cases hlt : ltBits T' T0 = true
      · have hnotHard : ¬ IsHardTT (kannanM k x.length) (x.length ^ k) T' :=
          hT0spec.2 T' hT'len hlt
        rw [isHardTT_iff_forall_code hwire1 hwire hT'len] at hnotHard
        push Not at hnotHard
        rcases hnotHard with ⟨code', hcode'Len, hneFalse⟩
        have hcompTrue :
            codeComputesTT (kannanM k x.length) (x.length ^ k) (kannanM k x.length) code' T' =
              true :=
          Bool.eq_true_of_not_eq_false hneFalse
        let w := code' ++ List.replicate ((kannanCodePoly k).eval x.length - code'.length) false
        refine ⟨w, by simp only [w, List.length_append, hcode'Len, List.length_replicate]; omega, ?_⟩
        have hwTake : w.take (kannanM k x.length + x.length ^ k * (2 * kannanM k x.length)) =
            code' := by
          simp [w, List.take_left', hcode'Len]
        rw [kannanSigma3V_of_ge hgeT, huTake, hwTake]; rw [hbitT0, hhardFalse, hcompTrue]
        simp only [Bool.not_false, Bool.and_true, Bool.or_true]
      · refine ⟨List.replicate ((kannanCodePoly k).eval x.length) false, List.length_replicate, ?_⟩
        have hltF : ltBits T' T0 = false := Bool.eq_false_iff.mpr hlt
        rw [kannanSigma3V_of_ge hgeT, huTake, hbitT0, hhardFalse, hltF]
        simp only [Bool.not_false, Bool.and_true, Bool.true_or]
    · rintro ⟨u, hu, hall⟩
      let T := u.take (kannanT k x.length)
      have hTlen : T.length = kannanT k x.length := by simp only [T, List.length_take, hu]; omega
      have hThard : IsHardTT (kannanM k x.length) (x.length ^ k) T := by
        rw [isHardTT_iff_forall_code hwire1 hwire hTlen]; intro code hcodeLen
        let v := code ++ List.replicate ((kannanCodePoly k).eval x.length - code.length) false ++
          List.replicate ((kannanTPoly k).eval x.length) false
        have hvLen : v.length = (PolyExpr.add (kannanCodePoly k) (kannanTPoly k)).eval x.length := by
          simp only [v, List.length_append, List.length_replicate, hcodeLen, PolyExpr.eval]; omega
        rcases hall v hvLen with ⟨w, _, hok⟩
        have hvTake : v.take (kannanM k x.length + x.length ^ k * (2 * kannanM k x.length)) =
            code := by
          dsimp only [v]; rw [List.append_assoc, List.take_left' hcodeLen]
        rw [kannanSigma3V_of_ge hgeT, hvTake] at hok
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
        exact hok.1.2
      have hT0spec := firstHardTT_spec hk hn
      have hT0len : (firstHardTT k x.length).length = kannanT k x.length := hT0spec.1.1
      have hnotLt1 : ltBits T (firstHardTT k x.length) = false := by
        cases h : ltBits T (firstHardTT k x.length) with
        | false => rfl
        | true => exact False.elim (hT0spec.2 T hTlen h hThard)
      have hnotLt2 : ltBits (firstHardTT k x.length) T = false := by
        cases h : ltBits (firstHardTT k x.length) T with
        | false => rfl
        | true =>
            let v := List.replicate ((kannanCodePoly k).eval x.length) false ++
              (firstHardTT k x.length ++
                List.replicate ((kannanTPoly k).eval x.length - kannanT k x.length) false)
            have hvLen : v.length =
                (PolyExpr.add (kannanCodePoly k) (kannanTPoly k)).eval x.length := by
              simp only [v, List.length_append, List.length_replicate, hT0len, PolyExpr.eval]; omega
            rcases hall v hvLen with ⟨w, hw, hok⟩
            have hvDrop : (v.drop ((kannanCodePoly k).eval x.length)).take (kannanT k x.length) =
                firstHardTT k x.length := by
              simp [v, List.drop_left', List.take_left', hT0len]
            rw [kannanSigma3V_of_ge hgeT, hvDrop] at hok
            simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
            have hcomp : codeComputesTT (kannanM k x.length) (x.length ^ k) (kannanM k x.length)
                (w.take (kannanM k x.length + x.length ^ k * (2 * kannanM k x.length)))
                (firstHardTT k x.length) = true := by
              rcases hok.2 with hF | hC
              · rw [h] at hF; cases hF
              · exact hC
            have hcode'Len :
                (w.take (kannanM k x.length + x.length ^ k * (2 * kannanM k x.length))).length =
                kannanM k x.length + x.length ^ k * (2 * kannanM k x.length) := by
              simp only [List.length_take, hw]; omega
            have hF := (isHardTT_iff_forall_code hwire1 hwire hT0len).mp hT0spec.1 _ hcode'Len
            rw [hcomp] at hF; cases hF
      have hEq : T = firstHardTT k x.length := by
        rw [ltBits_eq_decide (by rw [hTlen, hT0len]), decide_eq_false_iff_not] at hnotLt1
        rw [ltBits_eq_decide (by rw [hT0len, hTlen]), decide_eq_false_iff_not] at hnotLt2
        have hnat : natOfWord T = natOfWord (firstHardTT k x.length) := by omega
        have h1 : wordOfNatLen (kannanT k x.length) (natOfWord T) = T := by
          rw [← hTlen]; exact wordOfNatLen_natOfWord T
        have h2 : wordOfNatLen (kannanT k x.length) (natOfWord (firstHardTT k x.length)) =
            firstHardTT k x.length := by
          rw [← hT0len]; exact wordOfNatLen_natOfWord (firstHardTT k x.length)
        rw [← h1, ← h2, hnat]
      let v0 := List.replicate ((PolyExpr.add (kannanCodePoly k) (kannanTPoly k)).eval x.length) false
      rcases hall v0 List.length_replicate with ⟨w, _, hok⟩
      rw [kannanSigma3V_of_ge hgeT] at hok
      simp only [Bool.and_eq_true] at hok
      have hbit := hok.1.1
      have hxTakeLen : (x.take (kannanM k x.length)).length = kannanM k x.length := by
        simp [List.length_take, hparams.1]
      rw [getBitByBin_eq_getD (by rw [hxTakeLen]; exact hwire1)
        (by rw [hxTakeLen]; change T.length ≤ _; rw [hTlen]; rfl)] at hbit
      exact hEq ▸ hbit
  · have hgeF : (!(x.drop (kannanThreshold k - 1)).isEmpty) = false := by
      rw [hgeEq, decide_eq_false hn]
    simp only [kannanDiagLang, hn, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨u, _, hall⟩
    let v0 := List.replicate ((PolyExpr.add (kannanCodePoly k) (kannanTPoly k)).eval x.length) false
    rcases hall v0 List.length_replicate with ⟨w, _, hok⟩
    simp [kannanSigma3V, fstWord_pairWord, hgeF] at hok

/-- Kannan's diagonalization language `kannanDiagLang k` also lies in `Σ₄^P` (`InSigma4`). -/
theorem kannanDiagLang_inSigma4 (k : Nat) (hk : 1 ≤ k) :
    InSigma4 (kannanDiagLang k) :=
  inSigma3_subset_inSigma4 (kannanDiagLang_inSigma3 k hk)

/-- **Flagship Theorem 2 (`vino05_kannan_fixed_poly_lb`):**
Unconditional fixed-polynomial circuit lower bound in `Σ₃^P` (and `Σ₄^P`): for every `k ≥ 1`,
`kannanDiagLang k` belongs to `InSigma3` (hence `InSigma4`) and is not computable by any
`BoolCircuit` family of size `n ^ k`. -/
theorem vino05_kannan_fixed_poly_lb (k : Nat) (hk : 1 ≤ k) :
    InSigma3 (kannanDiagLang k) ∧
    InSigma4 (kannanDiagLang k) ∧
    ¬ InSize (fun n => n ^ k) (kannanDiagLang k) :=
  ⟨kannanDiagLang_inSigma3 k hk, kannanDiagLang_inSigma4 k hk, kannanDiagLang_not_inSize k hk⟩

/-!
## Section 3: Karp–Lipton Prefix Self-Reduction (`NP ⊆ P/poly → Σ₃^P ⊆ Σ₂^P` and `Σ₄^P ⊆ Σ₂^P`)
-/

private def maskMatchStep (st : Word) : Word :=
  let w := fstWord st; let r1 := sndWord st; let p := fstWord r1; let r2 := sndWord r1
  let m := fstWord r2; let ok := (sndWord r2).headD false
  let bitOk := !(m.headD false) || (w.headD false == p.headD false)
  pairWord w.tail (pairWord p.tail (pairWord m.tail [ok && bitOk]))

/-- Bitwise masked equality: checks `w[i] = p[i]` at every position `i < m.length` where `m[i] = true`. -/
private def maskMatch (w p m : Word) : Bool :=
  (sndWord (sndWord (sndWord (Nat.repeat maskMatchStep m.length
    (pairWord w (pairWord p (pairWord m [true]))))))).headD false

private theorem maskMatchStep_rep (k : Nat) :
    ∀ (w p m : Word) (ok : Bool),
      Nat.repeat maskMatchStep k (pairWord w (pairWord p (pairWord m [ok]))) =
      pairWord (w.drop k) (pairWord (p.drop k) (pairWord (m.drop k)
        [ok && (List.range k).all fun i => !(m.getD i false) || (w.getD i false == p.getD i false)])) := by
  induction k with
  | zero =>
      intro w p m ok; simp [Nat.repeat]
  | succ k ih =>
      intro w p m ok
      have hstep : Nat.repeat maskMatchStep (k + 1) (pairWord w (pairWord p (pairWord m [ok]))) =
          Nat.repeat maskMatchStep k
            (maskMatchStep (pairWord w (pairWord p (pairWord m [ok])))) := by
        clear ih
        induction k generalizing w p m ok with
        | zero => rfl
        | succ k' ih' =>
            change maskMatchStep (Nat.repeat maskMatchStep (k' + 1) _) =
              maskMatchStep (Nat.repeat maskMatchStep k' _)
            rw [ih']
      rw [hstep]; simp only [maskMatchStep, fstWord_pairWord, sndWord_pairWord, List.headD_cons]
      rw [ih w.tail p.tail m.tail (ok && (!(m.headD false) || (w.headD false == p.headD false)))]
      have hdrop : ∀ (l : Word), l.tail.drop k = l.drop (k + 1) := fun l => by
        cases l <;> simp
      have hget : ∀ (l : Word) (i : Nat), l.tail.getD i false = l.getD (i + 1) false := fun l i => by
        cases l <;> simp [List.getD]
      have hhd : ∀ (l : Word), l.headD false = l.getD 0 false := fun l => by
        cases l <;> rfl
      rw [hdrop, hdrop, hdrop]
      have hallEq : (ok && (!(m.headD false) || (w.headD false == p.headD false)) &&
            (List.range k).all fun i =>
              !(m.tail.getD i false) || (w.tail.getD i false == p.tail.getD i false)) =
          (ok && (List.range (k + 1)).all fun i =>
            !(m.getD i false) || (w.getD i false == p.getD i false)) := by
        rw [Bool.and_assoc, List.range_succ_eq_map, List.all_cons, List.all_map]
        congr 1
        simp only [hhd, hget]; rfl
      rw [hallEq]

private theorem maskMatch_eq_true_iff_take {L k : Nat} {w p : Word}
    (hw : w.length = L) (hp : p.length = L) (hk : k ≤ L) :
    maskMatch w p (padWord L (unaryWord k)) = true ↔ w.take k = p.take k := by
  have hmLen : (padWord L (unaryWord k)).length = L := padWord_length L (unaryWord k)
  simp only [maskMatch, hmLen, maskMatchStep_rep, sndWord_pairWord, List.headD_cons, Bool.true_and, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  have hmGet : ∀ i < L, (padWord L (unaryWord k)).getD i false = decide (i < k) := by
    intro i hi
    have hpad : padWord L (unaryWord k) = List.replicate k true ++ List.replicate (L - k) false := by
      simp only [padWord, unaryWord, List.take_append, List.length_replicate, List.take_replicate]
      rw [Nat.min_eq_right hk, Nat.min_eq_left (Nat.sub_le L k)]
    rw [hpad, List.getD_eq_getElem?_getD]
    by_cases hik : i < k
    · rw [List.getElem?_append_left (by simp [hik]), List.getElem?_replicate]
      simp only [hik, ↓reduceIte, Option.getD_some, decide_true]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_replicate]
      have hsub : i - k < L - k := by omega
      simp only [List.length_replicate, hsub, ↓reduceIte, Option.getD_some, decide_eq_false hik]
  constructor
  · intro hall
    apply List.ext_getElem (by simp [hw, hp])
    intro i h1 h2
    have hik : i < k := by simp [hw, Nat.min_eq_left hk] at h1; exact h1
    have hiL : i < L := by omega
    have hcase := hall i hiL
    rw [hmGet i hiL, decide_eq_true hik] at hcase
    rcases hcase with hF | heq
    · cases hF
    · have hw' : w.getD i false = w[i]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < w.length)]
      have hp' : p.getD i false = p[i]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < p.length)]
      rw [hw', hp'] at heq
      simpa [List.getElem_take] using heq
  · intro htake i hiL
    rw [hmGet i hiL]
    by_cases hik : i < k
    · right
      have hi1 : i < (w.take k).length := by simp [hw]; omega
      have hget := congrArg (fun l => l.getD i false) htake
      have hw' : (w.take k).getD i false = w.getD i false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hik]
      have hp' : (p.take k).getD i false = p.getD i false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hik]
      rwa [hw', hp'] at hget
    · left; exact decide_eq_false hik

private theorem core_maskMatch {fw fp fm : Word → Word}
    (hw : CorePolyTimeFn fw) (hp : CorePolyTimeFn fp) (hm : CorePolyTimeFn fm) :
    CorePolyTimeFn (fun x => [maskMatch (fw x) (fp x) (fm x)]) := by
  rcases core_length_bound hw with ⟨cW, kW, hW⟩
  rcases core_length_bound hp with ⟨cP, kP, hP⟩
  rcases core_length_bound hm with ⟨cM, kM, hM⟩
  have hstep : CorePolyTimeFn (fun q => maskMatchStep (fstWord q)) := by
    have hst := core_fst; have hw' := core_fst_of hst; have hr1 := core_snd_of hst; have hp' := core_fst_of hr1
    have hr2 := core_snd_of hr1; have hm' := core_fst_of hr2; have hok := core_headDefFalse (core_snd_of hr2)
    have hbitOk := core_orBool (core_notBool (core_headDefFalse hm'))
      (core_notBool (core_xorBool (core_headDefFalse hw') (core_headDefFalse hp')))
    have hnext := core_andBool hok hbitOk
    exact (core_pair (core_tailW_of hw')
      (core_pair (core_tailW_of hp') (core_pair (core_tailW_of hm') hnext))).of_eq fun q => by
        simp only [maskMatchStep]
        cases (fstWord (sndWord (sndWord (fstWord q)))).headD false <;>
          cases (fstWord (fstWord q)).headD false <;>
          cases (fstWord (sndWord (fstWord q))).headD false <;>
          cases (sndWord (sndWord (sndWord (fstWord q)))).headD false <;> rfl
  let K := max (max kW kP) kM
  have hrep := core_natRepeat_bounded (fuelFn := fm)
    (initFn := fun x => pairWord (fw x) (pairWord (fp x) (pairWord (fm x) [true])))
    (stepFn := fun st _ => maskMatchStep st)
    hm (core_pair hw (core_pair hp (core_pair hm (core_const [true]))))
    hstep (2 * cW + 2 * cP + 2 * cM + 10) K (fun x j _ => by
      rw [maskMatchStep_rep, pairWord_length, pairWord_length, pairWord_length,
        List.length_drop, List.length_drop, List.length_drop, List.length_singleton]
      have h1 : (x.length + 1) ^ kW ≤ (x.length + 1) ^ K :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left _ _) (le_max_left _ _))
      have h2 : (x.length + 1) ^ kP ≤ (x.length + 1) ^ K :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_right _ _) (le_max_left _ _))
      have h3 : (x.length + 1) ^ kM ≤ (x.length + 1) ^ K :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
      have h0 : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hW' : (fw x).length ≤ cW * (x.length + 1) ^ K :=
        Nat.le_trans (hW x) (Nat.mul_le_mul_left cW h1)
      have hP' : (fp x).length ≤ cP * (x.length + 1) ^ K :=
        Nat.le_trans (hP x) (Nat.mul_le_mul_left cP h2)
      have hM' : (fm x).length ≤ cM * (x.length + 1) ^ K :=
        Nat.le_trans (hM x) (Nat.mul_le_mul_left cM h3)
      have hdw : (fw x).length - j ≤ (fw x).length := Nat.sub_le _ _
      have hdp : (fp x).length - j ≤ (fp x).length := Nat.sub_le _ _
      have hdm : (fm x).length - j ≤ (fm x).length := Nat.sub_le _ _
      nlinarith)
  exact core_headDefFalse (core_snd_of (core_snd_of (core_snd_of hrep)))

private def klQuery (pad x u v pref mask : Word) : Word :=
  pairWord pad (pairWord x (pairWord u (pairWord v (pairWord pref mask))))

private theorem klQuery_length (pad x u v pref mask : Word) :
    (klQuery pad x u v pref mask).length =
      2 * pad.length + 2 * x.length + 2 * u.length + 2 * v.length + 2 * pref.length +
        mask.length + 5 := by
  simp only [klQuery, pairWord_length]; ring

private def klQueryLenPoly (N₀ : Nat) (m₁ m₂ m₃ : PolyExpr) : PolyExpr :=
  PolyExpr.add
    (PolyExpr.add (PolyExpr.mul (.const 2) .var)
      (PolyExpr.add (PolyExpr.mul (.const 2) m₁) (PolyExpr.mul (.const 2) m₂)))
    (PolyExpr.add (PolyExpr.mul (.const 3) m₃) (.const (2 * N₀ + 5)))

private theorem klQueryLenPoly_eval (N₀ : Nat) (m₁ m₂ m₃ : PolyExpr) (n : Nat) :
    (klQueryLenPoly N₀ m₁ m₂ m₃).eval n =
      2 * N₀ + 2 * n + 2 * m₁.eval n + 2 * m₂.eval n + 2 * m₃.eval n + m₃.eval n + 5 := by
  simp only [klQueryLenPoly, PolyExpr.eval]; omega

open Classical in
private noncomputable def klPrefLang (m₃ : PolyExpr) (V : Lang) : Lang := fun q =>
  let r0 := sndWord q; let x := fstWord r0; let r1 := sndWord r0; let u := fstWord r1
  let r2 := sndWord r1; let v := fstWord r2; let r3 := sndWord r2; let pref := fstWord r3; let mask := sndWord r3
  decide (∃ w : Word, w.length = m₃.eval x.length ∧
    maskMatch w pref mask = true ∧ V (pairWord x (pairWord u (pairWord v w))) = true)

private theorem klPrefLang_inNP (m₃ : PolyExpr) {V : Lang} (hV : InP V) :
    InNP (klPrefLang m₃ V) := by
  let Vpref : Lang := fun p =>
    let q := fstWord p; let y := sndWord p; let r0 := sndWord q; let x := fstWord r0
    let r1 := sndWord r0; let u := fstWord r1; let r2 := sndWord r1; let v := fstWord r2
    let r3 := sndWord r2; let pref := fstWord r3; let mask := sndWord r3; let w := y.take (m₃.eval x.length)
    maskMatch w pref mask && V (pairWord x (pairWord u (pairWord v w)))
  have hVpref : InP Vpref := by
    have hV' : CorePolyTimeFn (fun x => [V x]) := hV
    have hq := core_fst; have hy := core_snd; have hr0 := core_snd_of hq; have hx := core_fst_of hr0
    have hr1 := core_snd_of hr0; have hu := core_fst_of hr1; have hr2 := core_snd_of hr1; have hv := core_fst_of hr2
    have hr3 := core_snd_of hr2; have hpref := core_fst_of hr3
    have hmask := core_snd_of hr3; have hm3U := core_comp (core_polyExpr_unary m₃) hx
    have hw : CorePolyTimeFn (fun p =>
        (sndWord p).take (m₃.eval (fstWord (sndWord (fstWord p))).length)) :=
      (core_takeLen hy hm3U).of_eq fun p => by rw [unaryWord_length]
    have hVcall : CorePolyTimeFn (fun p =>
        [V (pairWord (fstWord (sndWord (fstWord p)))
          (pairWord (fstWord (sndWord (sndWord (fstWord p))))
            (pairWord (fstWord (sndWord (sndWord (sndWord (fstWord p)))))
              ((sndWord p).take (m₃.eval (fstWord (sndWord (fstWord p))).length)))))]) :=
      core_comp hV' (core_pair hx (core_pair hu (core_pair hv hw)))
    exact (core_andBool (core_maskMatch hw hpref hmask) hVcall).of_eq fun _ => rfl
  refine ⟨m₃, Vpref, hVpref, fun q => ?_⟩
  have hxLe : (fstWord (sndWord q)).length ≤ q.length := by
    have h1 : (sndWord q).length ≤ q.length := by
      have := sndWord_length_le q; exact this
    have h2 : (fstWord (sndWord q)).length ≤ (sndWord q).length := by
      have := fstWord_length_le (sndWord q); exact this
    omega
  have hm3Le : m₃.eval (fstWord (sndWord q)).length ≤ m₃.eval q.length := m₃.eval_mono hxLe
  simp only [klPrefLang, decide_eq_true_eq]
  constructor
  · rintro ⟨w, hwLen, hmask, hVw⟩
    let y := w ++ List.replicate (m₃.eval q.length - m₃.eval (fstWord (sndWord q)).length) false
    refine ⟨y, by simp only [y, List.length_append, hwLen, List.length_replicate]; omega, ?_⟩
    have hyTake : y.take (m₃.eval (fstWord (sndWord q)).length) = w := by simp [y, List.take_left', hwLen]
    simp only [Vpref, fstWord_pairWord, sndWord_pairWord, hyTake, hmask, hVw, Bool.and_self]
  · rintro ⟨y, hyLen, hok⟩
    simp only [Vpref, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true] at hok
    exact ⟨y.take (m₃.eval (fstWord (sndWord q)).length),
      by simp only [List.length_take, hyLen]; omega, hok.1, hok.2⟩

private def klSelfRedStep (Q S wBit N₀ m3 : Nat) (x u v code : Word) (st : Word) : Word :=
  let pref := fstWord st; let stepU := sndWord st
  let prefTry := padWord m3 (pref ++ [false]); let maskTry := padWord m3 (true :: stepU)
  let qTry := klQuery (List.replicate N₀ false) x u v prefTry maskTry
  let bit := if evalCircuitRaw Q S wBit code qTry then false else true
  pairWord (pref ++ [bit]) (true :: stepU)

private def klRunSelfRed (Q S wBit N₀ m3 : Nat) (x u v code : Word) : Word :=
  fstWord (Nat.repeat (klSelfRedStep Q S wBit N₀ m3 x u v code) m3 (pairWord [] []))

private theorem klSelfRed_inv (Q S wBit N₀ m3 : Nat) (x u v code : Word) (k : Nat) :
    ∃ pref : Word,
      Nat.repeat (klSelfRedStep Q S wBit N₀ m3 x u v code) k (pairWord [] []) =
        pairWord pref (unaryWord k) ∧
      pref.length = k := by
  induction k with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ k ih =>
      rcases ih with ⟨pref, hrep, hlen⟩
      have hstep : Nat.repeat (klSelfRedStep Q S wBit N₀ m3 x u v code) (k + 1) (pairWord [] []) =
          klSelfRedStep Q S wBit N₀ m3 x u v code
            (Nat.repeat (klSelfRedStep Q S wBit N₀ m3 x u v code) k (pairWord [] [])) := rfl
      rw [hstep, hrep]; simp only [klSelfRedStep, fstWord_pairWord, sndWord_pairWord]
      refine ⟨pref ++ [if evalCircuitRaw Q S wBit code
          (klQuery (List.replicate N₀ false) x u v (padWord m3 (pref ++ [false]))
            (padWord m3 (true :: unaryWord k))) then false else true], ?_, by simp [hlen]⟩
      have hcons : true :: unaryWord k = unaryWord (k + 1) := by simp [unaryWord, List.replicate_succ]
      rw [hcons]

/-- **Karp–Lipton Prefix Self-Reduction (`Σ₃^P ⊆ Σ₂^P`):**
If every `InNP` language has polynomial-size circuits (`InPPoly`), then every `InSigma3` language
collapses into `InSigma2`. -/
theorem vino05_karp_lipton_sigma3_to_sigma2
    (hNP : ∀ L' : Lang, InNP L' → InPPoly L') {L : Lang} (hL : InSigma3 L) :
    InSigma2 L := by
  classical
  rcases hL with ⟨m₁, m₂, m₃, V, hV, hspec⟩
  rcases hNP (klPrefLang m₃ V) (klPrefLang_inNP m₃ hV) with ⟨kC, N₀, hCfam⟩
  let qP := klQueryLenPoly N₀ m₁ m₂ m₃; let sP := PolyExpr.pow (PolyExpr.add qP (.const 2)) kC
  let wP := PolyExpr.add (PolyExpr.add qP sP) (.const 3)
  let cLenP := PolyExpr.add wP (PolyExpr.mul sP (PolyExpr.mul (.const 2) wP)); let m1' := PolyExpr.add m₁ cLenP
  let V2 : Lang := fun p =>
    let x := fstWord p; let r := sndWord p; let uFull := fstWord r; let v := sndWord r
    let u := uFull.take (m₁.eval x.length); let code := uFull.drop (m₁.eval x.length)
    let w := klRunSelfRed (qP.eval x.length) (sP.eval x.length) (wP.eval x.length) N₀
      (m₃.eval x.length) x u v code
    V (pairWord x (pairWord u (pairWord v w)))
  have hV2 : InP V2 := by
    have hx := core_fst; have hr := core_snd; have huFull := core_fst_of hr; have hv := core_snd_of hr
    have hm1U := core_comp (core_polyExpr_unary m₁) hx; have hm3U := core_comp (core_polyExpr_unary m₃) hx
    have hqU := core_comp (core_polyExpr_unary qP) hx; have hsU := core_comp (core_polyExpr_unary sP) hx
    have hwU := core_comp (core_polyExpr_unary wP) hx
    have hu : CorePolyTimeFn (fun p => (fstWord (sndWord p)).take (m₁.eval (fstWord p).length)) :=
      (core_takeLen huFull hm1U).of_eq fun p => by rw [unaryWord_length]
    have hcode : CorePolyTimeFn (fun p => (fstWord (sndWord p)).drop (m₁.eval (fstWord p).length)) :=
      (core_dropLen huFull hm1U).of_eq fun p => by rw [unaryWord_length]
    rcases core_length_bound hm3U with ⟨c3, k3, h3⟩
    have hstep : CorePolyTimeFn (fun arg =>
        klSelfRedStep (qP.eval (fstWord (sndWord arg)).length)
          (sP.eval (fstWord (sndWord arg)).length)
          (wP.eval (fstWord (sndWord arg)).length) N₀
          (m₃.eval (fstWord (sndWord arg)).length)
          (fstWord (sndWord arg))
          ((fstWord (sndWord (sndWord arg))).take (m₁.eval (fstWord (sndWord arg)).length))
          (sndWord (sndWord (sndWord arg)))
          ((fstWord (sndWord (sndWord arg))).drop (m₁.eval (fstWord (sndWord arg)).length))
          (fstWord arg)) := by
      have hst := core_fst; have hp := core_snd; have hpref := core_fst_of hst; have hstepU := core_snd_of hst
      have hxp := core_comp hx hp; have hup := core_comp hu hp
      have hvp := core_comp hv hp; have hcodep := core_comp hcode hp
      have hm3p := core_comp hm3U hp; have hqp := core_comp hqU hp
      have hsp := core_comp hsU hp; have hwp := core_comp hwU hp
      have hprefTry := core_padWord hm3p (core_append hpref (core_const [false]))
      have hmaskTry := core_padWord hm3p (core_consBit_of hstepU true)
      have hqTry := core_pair (core_const (List.replicate N₀ false))
        (core_pair hxp (core_pair hup (core_pair hvp (core_pair hprefTry hmaskTry))))
      have hbit := core_evalCircuitRaw hqp hsp hwp hcodep hqTry
      have hnextPref := core_iteBool hbit
        (core_append hpref (core_const [false]))
        (core_append hpref (core_const [true]))
      exact (core_pair hnextPref (core_consBit_of hstepU true)).of_eq fun arg => by
        simp only [klSelfRedStep, klQuery, unaryWord_length]
        have hite : ∀ (b : Bool) (l : Word),
            (if b = true then l ++ [false] else l ++ [true]) = l ++ [if b = true then false else true] :=
          fun b l => by cases b <;> rfl
        exact congrArg (fun z => pairWord z (true :: sndWord (fstWord arg))) (hite _ _)
    have hrun := core_natRepeat_bounded (fuelFn := fun p => unaryWord (m₃.eval (fstWord p).length))
      (initFn := fun _ => pairWord [] [])
      (stepFn := fun st p =>
        klSelfRedStep (qP.eval (fstWord p).length) (sP.eval (fstWord p).length)
          (wP.eval (fstWord p).length) N₀ (m₃.eval (fstWord p).length)
          (fstWord p) ((fstWord (sndWord p)).take (m₁.eval (fstWord p).length))
          (sndWord (sndWord p)) ((fstWord (sndWord p)).drop (m₁.eval (fstWord p).length)) st)
      hm3U (core_const (pairWord [] [])) hstep (3 * c3 + 4) k3 (fun p j hj => by
        rcases klSelfRed_inv (qP.eval (fstWord p).length) (sP.eval (fstWord p).length)
          (wP.eval (fstWord p).length) N₀ (m₃.eval (fstWord p).length)
          (fstWord p) ((fstWord (sndWord p)).take (m₁.eval (fstWord p).length))
          (sndWord (sndWord p)) ((fstWord (sndWord p)).drop (m₁.eval (fstWord p).length)) j with
          ⟨pref, hrep, hlen⟩
        rw [hrep, pairWord_length, hlen, unaryWord_length]
        have hj' : j ≤ c3 * (p.length + 1) ^ k3 := Nat.le_trans hj (h3 p)
        have h1 : 1 ≤ (p.length + 1) ^ k3 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        nlinarith)
    have hw : CorePolyTimeFn (fun p =>
        klRunSelfRed (qP.eval (fstWord p).length) (sP.eval (fstWord p).length)
          (wP.eval (fstWord p).length) N₀ (m₃.eval (fstWord p).length)
          (fstWord p) ((fstWord (sndWord p)).take (m₁.eval (fstWord p).length))
          (sndWord (sndWord p)) ((fstWord (sndWord p)).drop (m₁.eval (fstWord p).length))) :=
      (core_fst_of hrun).of_eq fun p => by simp [klRunSelfRed, unaryWord_length]
    exact (core_comp hV (core_pair hx (core_pair hu (core_pair hv hw)))).of_eq fun _ => rfl
  refine ⟨m1', m₂, V2, hV2, fun x => ?_⟩
  rw [hspec x]
  let Q := qP.eval x.length; let S := sP.eval x.length; let wBit := wP.eval x.length
  have hQge : N₀ ≤ Q := by
    simp only [Q, qP, klQueryLenPoly_eval]; omega
  have hw1 : 1 ≤ wBit := by simp only [wBit, wP, PolyExpr.eval]; omega
  have hcap : Q + 2 + S ≤ 2 ^ wBit := by
    have hlt : wBit < 2 ^ wBit := Nat.lt_two_pow_self
    simp only [wBit, wP, PolyExpr.eval] at hlt ⊢; omega
  constructor
  · rintro ⟨u, huLen, hall⟩
    rcases hCfam Q hQge with ⟨C, hCsz, hCeval⟩
    have hCsz' : C.size ≤ S := by simpa [S, sP, PolyExpr.eval, Q] using hCsz
    let code := encCircuit S wBit C
    have hcodeLen : code.length = cLenP.eval x.length := by
      rw [encCircuit_length]; simp only [cLenP, PolyExpr.eval, wBit, S]
    refine ⟨u ++ code, by simp only [List.length_append, huLen, hcodeLen, m1', PolyExpr.eval],
      fun v hvLen => ?_⟩
    have huTake : (u ++ code).take (m₁.eval x.length) = u := List.take_left' huLen
    have hcodeDrop : (u ++ code).drop (m₁.eval x.length) = code := List.drop_left' huLen
    have hind : ∀ k ≤ m₃.eval x.length,
        ∃ pref : Word,
          Nat.repeat (klSelfRedStep Q S wBit N₀ (m₃.eval x.length) x u v code) k (pairWord [] []) =
            pairWord pref (unaryWord k) ∧
          pref.length = k ∧
          ∃ w : Word, w.length = m₃.eval x.length ∧ w.take k = pref ∧
            V (pairWord x (pairWord u (pairWord v w))) = true := by
      intro k
      induction k with
      | zero =>
          intro _
          rcases hall v hvLen with ⟨w, hwLen, hVw⟩
          exact ⟨[], rfl, rfl, w, hwLen, rfl, hVw⟩
      | succ k ih =>
          intro hk
          rcases ih (by omega) with ⟨pref, hrep, hprefLen, w, hwLen, hwtake, hVw⟩
          have hstep : Nat.repeat (klSelfRedStep Q S wBit N₀ (m₃.eval x.length) x u v code) (k + 1)
              (pairWord [] []) =
              klSelfRedStep Q S wBit N₀ (m₃.eval x.length) x u v code
                (Nat.repeat (klSelfRedStep Q S wBit N₀ (m₃.eval x.length) x u v code) k
                  (pairWord [] [])) := rfl
          rw [hstep, hrep]; simp only [klSelfRedStep, fstWord_pairWord, sndWord_pairWord]
          let prefTry := padWord (m₃.eval x.length) (pref ++ [false])
          let maskTry := padWord (m₃.eval x.length) (true :: unaryWord k)
          let qTry := klQuery (List.replicate N₀ false) x u v prefTry maskTry
          have hqLen : qTry.length = Q := by
            rw [klQuery_length, List.length_replicate, huLen, hvLen, padWord_length, padWord_length]
            simp only [Q, qP, klQueryLenPoly_eval]
          have hev : evalCircuitRaw Q S wBit code qTry = klPrefLang m₃ V qTry := by
            rw [evalCircuitRaw_encCircuit C hCsz' hw1 hcap qTry, hCeval qTry hqLen]
          have hmaskCons : true :: unaryWord k = unaryWord (k + 1) := by simp [unaryWord, List.replicate_succ]
          have hprefTryTake : prefTry.take (k + 1) = pref ++ [false] := by
            simp only [prefTry, padWord, List.take_take, Nat.min_eq_left hk]
            exact List.take_left' (by simp [hprefLen])
          have hqDec : klPrefLang m₃ V qTry = true ↔
              ∃ w' : Word, w'.length = m₃.eval x.length ∧ w'.take (k + 1) = pref ++ [false] ∧
                V (pairWord x (pairWord u (pairWord v w'))) = true := by
            dsimp only [klPrefLang]; rw [decide_eq_true_eq]
            simp only [qTry, klQuery, maskTry, fstWord_pairWord, sndWord_pairWord]
            constructor
            · rintro ⟨w', hw'Len, hm, hV'⟩
              refine ⟨w', hw'Len, ?_, hV'⟩
              rw [hmaskCons, maskMatch_eq_true_iff_take hw'Len (padWord_length _ _) hk] at hm
              rwa [hprefTryTake] at hm
            · rintro ⟨w', hw'Len, hm, hV'⟩
              refine ⟨w', hw'Len, ?_, hV'⟩
              rw [hmaskCons, maskMatch_eq_true_iff_take hw'Len (padWord_length _ _) hk, hprefTryTake]; exact hm
          rw [hev]
          cases hkl : klPrefLang m₃ V qTry with
          | true =>
              simp only [↓reduceIte]
              rcases hqDec.mp hkl with ⟨w', hw'Len, hw'Take, hVw'⟩
              exact ⟨pref ++ [false], by rw [hmaskCons], by simp [hprefLen],
                w', hw'Len, hw'Take, hVw'⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hwBit : w[k]'(by omega) = true := by
                cases hb : w[k]'(by omega) with
                | true => rfl
                | false =>
                    have htk : w.take (k + 1) = pref ++ [false] := by
                      rw [List.take_succ_eq_append_getElem (by omega : k < w.length), hwtake, hb]
                    have hT := hqDec.mpr ⟨w, hwLen, htk, hVw⟩
                    rw [hkl] at hT; cases hT
              have htk : w.take (k + 1) = pref ++ [true] := by
                rw [List.take_succ_eq_append_getElem (by omega : k < w.length), hwtake, hwBit]
              exact ⟨pref ++ [true], by rw [hmaskCons], by simp [hprefLen],
                w, hwLen, htk, hVw⟩
    rcases hind (m₃.eval x.length) le_rfl with ⟨pref, hrep, hprefLen, w, hwLen, hwtake, hVw⟩
    have hweq : w = pref := by
      have := List.take_of_length_le (le_of_eq hwLen)
      rw [hwtake] at this; exact this.symm
    simp only [V2, fstWord_pairWord, sndWord_pairWord, huTake, hcodeDrop, klRunSelfRed]
    rw [hrep, fstWord_pairWord, ← hweq]; exact hVw
  · rintro ⟨uFull, huFullLen, hall⟩
    let u := uFull.take (m₁.eval x.length); let code := uFull.drop (m₁.eval x.length)
    have huLen : u.length = m₁.eval x.length := by
      simp only [u, List.length_take, huFullLen, m1', PolyExpr.eval]; omega
    refine ⟨u, huLen, fun v hvLen => ?_⟩
    have hok := hall v hvLen
    simp only [V2, fstWord_pairWord, sndWord_pairWord] at hok
    rcases klSelfRed_inv Q S wBit N₀ (m₃.eval x.length) x u v code (m₃.eval x.length) with
      ⟨pref, hrep, hprefLen⟩
    refine ⟨klRunSelfRed Q S wBit N₀ (m₃.eval x.length) x u v code, ?_, hok⟩
    simp only [klRunSelfRed, hrep, fstWord_pairWord, hprefLen]

/-- **Karp–Lipton Collapse for `Σ₄^P` (`NP ⊆ P/poly → Σ₄^P ⊆ Σ₂^P`):**
Iterating `vino05_karp_lipton_sigma3_to_sigma2` twice (via complementation of the inner `Π₃^P`
predicate into `Σ₃^P` and back) collapses `InSigma4` into `InSigma2`. -/
theorem vino05_karp_lipton_sigma4_to_sigma2
    (hNP : ∀ L' : Lang, InNP L' → InPPoly L') {L : Lang} (hL : InSigma4 L) :
    InSigma2 L := by
  classical
  rcases hL with ⟨m₁, m₂, m₃, m₄, V, hV, hspec⟩
  let L_negInner : Lang := fun p =>
    let x := fstWord p; let u := sndWord p
    decide (∃ v : Word, v.length = m₂.eval x.length ∧
      ∀ w : Word, w.length = m₃.eval x.length →
        ∃ z : Word, z.length = m₄.eval x.length ∧
          V (pairWord x (pairWord u (pairWord v (pairWord w z)))) = false)
  have hNegS3 : InSigma3 L_negInner := by
    let Vneg : Lang := fun q =>
      let p := fstWord q; let x := fstWord p; let u := sndWord p; let r := sndWord q
      let v := (fstWord r).take (m₂.eval x.length); let r2 := sndWord r
      let w := (fstWord r2).take (m₃.eval x.length); let z := (sndWord r2).take (m₄.eval x.length)
      !(V (pairWord x (pairWord u (pairWord v (pairWord w z)))))
    have hVneg : InP Vneg := by
      have hV' : CorePolyTimeFn (fun x => [V x]) := hV
      have hp := core_fst; have hx := core_fst_of hp; have hu := core_snd_of hp; have hr := core_snd
      have hv := (core_takeLen (core_fst_of hr) (core_comp (core_polyExpr_unary m₂) hx)).of_eq
        fun _ => by rw [unaryWord_length]
      have hr2 := core_snd_of hr
      have hw := (core_takeLen (core_fst_of hr2) (core_comp (core_polyExpr_unary m₃) hx)).of_eq
        fun _ => by rw [unaryWord_length]
      have hz := (core_takeLen (core_snd_of hr2) (core_comp (core_polyExpr_unary m₄) hx)).of_eq
        fun _ => by rw [unaryWord_length]
      have hVcall : CorePolyTimeFn (fun q =>
          [V (pairWord (fstWord (fstWord q))
            (pairWord (sndWord (fstWord q))
              (pairWord ((fstWord (sndWord q)).take (m₂.eval (fstWord (fstWord q)).length))
                (pairWord ((fstWord (sndWord (sndWord q))).take (m₃.eval (fstWord (fstWord q)).length))
                  ((sndWord (sndWord (sndWord q))).take (m₄.eval (fstWord (fstWord q)).length))))))]) :=
        core_comp hV' (core_pair hx (core_pair hu (core_pair hv (core_pair hw hz))))
      exact (core_notBool hVcall).of_eq fun _ => rfl
    refine ⟨m₂, m₃, m₄, Vneg, hVneg, fun p => ?_⟩
    have hxLe : (fstWord p).length ≤ p.length := fstWord_length_le p; have hm2Le := m₂.eval_mono hxLe
    have hm3Le := m₃.eval_mono hxLe; have hm4Le := m₄.eval_mono hxLe; simp only [L_negInner, decide_eq_true_eq]
    constructor
    · rintro ⟨v, hvLen, hall⟩
      let v' := v ++ List.replicate (m₂.eval p.length - m₂.eval (fstWord p).length) false
      refine ⟨v', by simp only [v', List.length_append, hvLen, List.length_replicate]; omega,
        fun w' hw'Len => ?_⟩
      let w := w'.take (m₃.eval (fstWord p).length)
      have hwLen : w.length = m₃.eval (fstWord p).length := by simp [w, hw'Len]; omega
      rcases hall w hwLen with ⟨z, hzLen, hVF⟩
      let z' := z ++ List.replicate (m₄.eval p.length - m₄.eval (fstWord p).length) false
      refine ⟨z', by simp only [z', List.length_append, hzLen, List.length_replicate]; omega, ?_⟩
      have hvTake : v'.take (m₂.eval (fstWord p).length) = v := List.take_left' hvLen
      have hzTake : z'.take (m₄.eval (fstWord p).length) = z := List.take_left' hzLen
      simp only [Vneg, fstWord_pairWord, sndWord_pairWord, hvTake, hzTake]
      show (!(V (pairWord (fstWord p) (pairWord (sndWord p) (pairWord v (pairWord w z)))))) = true
      rw [hVF]; rfl
    · rintro ⟨v', hv'Len, hall⟩
      let v := v'.take (m₂.eval (fstWord p).length)
      refine ⟨v, by simp [v, hv'Len]; omega, fun w hwLen => ?_⟩
      let w' := w ++ List.replicate (m₃.eval p.length - m₃.eval (fstWord p).length) false
      rcases hall w' (by simp only [w', List.length_append, hwLen, List.length_replicate]; omega)
        with ⟨z', hz'Len, hok⟩
      have hwTake : w'.take (m₃.eval (fstWord p).length) = w := List.take_left' hwLen
      simp only [Vneg, fstWord_pairWord, sndWord_pairWord, hwTake, Bool.not_eq_true'] at hok
      exact ⟨z'.take (m₄.eval (fstWord p).length), by simp [hz'Len]; omega, hok⟩
  rcases vino05_karp_lipton_sigma3_to_sigma2 hNP hNegS3 with ⟨q₁, q₂, Vneg2, hVneg2, hNegSpec⟩
  have hS3 : InSigma3 L := by
    let pLenP := PolyExpr.add (PolyExpr.mul (.const 2) .var) (PolyExpr.add m₁ (.const 1))
    let q₁' := PolyExpr.comp q₁ pLenP
    let q₂' := PolyExpr.comp q₂ pLenP
    let V3 : Lang := fun r =>
      let x := fstWord r; let u := fstWord (sndWord r)
      let a := fstWord (sndWord (sndWord r)); let b := sndWord (sndWord (sndWord r))
      !(Vneg2 (pairWord (pairWord x u) (pairWord a b)))
    have hV3 : InP V3 :=
      core_notBool (core_comp hVneg2
        (core_pair (core_pair core_fst (core_fst_of core_snd))
          (core_pair (core_fst_of (core_snd_of core_snd)) (core_snd_of (core_snd_of core_snd)))))
    refine ⟨m₁, q₁', q₂', V3, hV3, fun x => ?_⟩
    rw [hspec x]
    constructor <;> (rintro ⟨u, huLen, hall⟩; refine ⟨u, huLen, ?_⟩)
    · have hpLen : (pairWord x u).length = pLenP.eval x.length := by
        simp only [pairWord_length, pLenP, PolyExpr.eval, huLen]; omega
      have hNegF : L_negInner (pairWord x u) = false := by
        simp only [L_negInner, fstWord_pairWord, sndWord_pairWord, decide_eq_false_iff_not]
        rintro ⟨v, hvLen, hnot⟩
        rcases hall v hvLen with ⟨w, hwLen, hVz⟩
        rcases hnot w hwLen with ⟨z, hzLen, hVF⟩
        rw [hVz z hzLen] at hVF; cases hVF
      have hnotS2 : ¬ (∃ a, a.length = q₁.eval (pairWord x u).length ∧
          ∀ b, b.length = q₂.eval (pairWord x u).length →
            Vneg2 (pairWord (pairWord x u) (pairWord a b)) = true) := by
        rw [← hNegSpec (pairWord x u), hNegF]; decide
      push Not at hnotS2
      intro a haLen
      have haLen' : a.length = q₁.eval (pairWord x u).length := by simpa [q₁', hpLen] using haLen
      rcases hnotS2 a haLen' with ⟨b, hbLen, hne⟩
      refine ⟨b, by simpa [q₂', hpLen] using hbLen, ?_⟩
      simp only [V3, fstWord_pairWord, sndWord_pairWord, Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hne
    · have hpLen : (pairWord x u).length = pLenP.eval x.length := by
        simp only [pairWord_length, pLenP, PolyExpr.eval, huLen]; omega
      have hNegF : L_negInner (pairWord x u) = false := by
        by_contra hne
        have hT : L_negInner (pairWord x u) = true := Bool.eq_true_of_not_eq_false hne
        rcases (hNegSpec (pairWord x u)).mp hT with ⟨a, haLen, hAllB⟩
        rcases hall a (by simpa [q₁', hpLen] using haLen) with ⟨b, hbLen, hok⟩
        simp only [V3, fstWord_pairWord, sndWord_pairWord, Bool.not_eq_true'] at hok
        have hT' := hAllB b (by simpa [q₂', hpLen] using hbLen)
        rw [hok] at hT'; cases hT'
      simp only [L_negInner, fstWord_pairWord, sndWord_pairWord, decide_eq_false_iff_not] at hNegF
      push Not at hNegF
      intro v hvLen
      rcases hNegF v hvLen with ⟨w, hwLen, hAllZ⟩
      exact ⟨w, hwLen, fun z hzLen => Bool.eq_true_of_not_eq_false (hAllZ z hzLen)⟩
  exact vino05_karp_lipton_sigma3_to_sigma2 hNP hS3

/-!
## Section 4: Reusable Range Combinators, Pratt Primality Certificates, and Bertrand Primes
-/

/-- Slot `i`'s candidate prime `n_i` (`B` bits, zero-padded to exact width `B`) inside a flat
Pratt certificate `cert`. -/
def prattSlotN (B : Nat) (cert : Word) (i : Nat) : Word :=
  padWord B ((sliceChunk cert ((B + 2) * B) i).take B)

/-- Slot `i`'s candidate primitive root `g_i` (`B` bits, zero-padded) inside a flat Pratt
certificate `cert`. -/
def prattSlotG (B : Nat) (cert : Word) (i : Nat) : Word :=
  padWord B (((sliceChunk cert ((B + 2) * B) i).drop B).take B)

/-- Slot `i`'s `j`-th prime factor `q_{i,j}` (`B` bits, zero-padded) inside a flat Pratt
certificate `cert`. -/
def prattSlotQ (B : Nat) (cert : Word) (i j : Nat) : Word :=
  padWord B (sliceChunk ((sliceChunk cert ((B + 2) * B) i).drop (2 * B)) B j)

/-- Validates slot `i` of a flat bottom-up Pratt primality certificate of bit-width `B`. -/
def prattSlotOk (B : Nat) (cert : Word) (i : Nat) : Bool :=
  let zeroB := List.replicate B false; let oneB := padWord B [true]
  let twoB := padWord B [false, true]; let n := prattSlotN B cert i; let g := prattSlotG B cert i
  if n == twoB then
    true
  else
    let nM1 := subBits n oneB
    let fold := (List.range B).foldl (fun st j =>
      let prod := fstWord st; let ok := (sndWord st).headD false
      let q := prattSlotQ B cert i j; let prod2 := mulBits (2 * B) prod q
      let qGe1 := ltBits zeroB q; let noOv := ltBits prod2 (padWord (2 * B) n)
      let qOk := (q == oneB) ||
        (((List.range i).any fun r => prattSlotN B cert r == q) &&
          !(modPowBits B g (divBits B nM1 q) n == oneB))
      pairWord (prod2.take B) [ok && qGe1 && noOv && qOk]) (pairWord oneB [true])
    ltBits twoB n && ltBits zeroB g && ltBits g n &&
      (modPowBits B g nM1 n == oneB) &&
      (sndWord fold).headD false && (fstWord fold == nM1)

/-- Full flat bottom-up Pratt primality certificate validator for a `B`-bit candidate `p`: checks
all `2 * B` slots bottom-up and verifies the final slot matches `padWord B p`. -/
def prattCertValid (B : Nat) (cert p : Word) : Bool :=
  (List.range (2 * B)).all (prattSlotOk B cert) &&
    (prattSlotN B cert (2 * B - 1) == padWord B p)

private theorem core_prattSlotN {bFn cFn iFn : Word → Word}
    (hb : CorePolyTimeFn bFn) (hc : CorePolyTimeFn cFn) (hi : CorePolyTimeFn iFn) :
    CorePolyTimeFn (fun x => prattSlotN (bFn x).length (cFn x) (iFn x).length) := by
  have hW : CorePolyTimeFn (fun x => repeatUnaryMul (true :: true :: bFn x) (bFn x)) :=
    core_repeatUnaryMul (core_consBit_of (core_consBit_of hb true) true) hb
  exact (core_padWord hb (core_takeLen (core_sliceChunk hc hW hi) hb)).of_eq fun x => by
    simp [prattSlotN, repeatUnaryMul_length]

private theorem core_prattSlotG {bFn cFn iFn : Word → Word}
    (hb : CorePolyTimeFn bFn) (hc : CorePolyTimeFn cFn) (hi : CorePolyTimeFn iFn) :
    CorePolyTimeFn (fun x => prattSlotG (bFn x).length (cFn x) (iFn x).length) := by
  have hW : CorePolyTimeFn (fun x => repeatUnaryMul (true :: true :: bFn x) (bFn x)) :=
    core_repeatUnaryMul (core_consBit_of (core_consBit_of hb true) true) hb
  exact (core_padWord hb (core_takeLen (core_dropLen (core_sliceChunk hc hW hi) hb) hb)).of_eq
    fun x => by simp [prattSlotG, repeatUnaryMul_length]

private theorem core_prattSlotQ {bFn cFn iFn jFn : Word → Word}
    (hb : CorePolyTimeFn bFn) (hc : CorePolyTimeFn cFn)
    (hi : CorePolyTimeFn iFn) (hj : CorePolyTimeFn jFn) :
    CorePolyTimeFn (fun x => prattSlotQ (bFn x).length (cFn x) (iFn x).length (jFn x).length) := by
  have hW : CorePolyTimeFn (fun x => repeatUnaryMul (true :: true :: bFn x) (bFn x)) :=
    core_repeatUnaryMul (core_consBit_of (core_consBit_of hb true) true) hb
  have h2B := core_append hb hb
  exact (core_padWord hb (core_sliceChunk (core_dropLen (core_sliceChunk hc hW hi) h2B) hb hj)).of_eq
    fun x => by simp [prattSlotQ, repeatUnaryMul_length, Nat.two_mul]

/-- Certified `CorePolyTimeFn` computability of `prattCertValid`. -/
theorem core_prattCertValid {bFn cFn pFn : Word → Word}
    (hb : CorePolyTimeFn bFn) (hc : CorePolyTimeFn cFn) (hp : CorePolyTimeFn pFn) :
    CorePolyTimeFn (fun x => [prattCertValid (bFn x).length (cFn x) (pFn x)]) := by
  have hSlotOk : CorePolyTimeFn (fun q =>
      [prattSlotOk (bFn (fstWord q)).length (cFn (fstWord q)) (sndWord q).length]) := by
    have hx := core_fst; have hi := core_snd; have hB := core_comp hb hx; have hC := core_comp hc hx
    rcases core_length_bound hB with ⟨cB, kB, hBbd⟩
    have h0 := core_replicateFalse hB; have h1 := core_padWord hB (core_const [true])
    have h2 := core_padWord hB (core_const [false, true]); have hN := core_prattSlotN hB hC hi
    have hG := core_prattSlotG hB hC hi; have hnM1 := core_subBits hN h1; have h2B := core_append hB hB
    have hFoldStep : CorePolyTimeFn (fun arg =>
        let q := fstWord arg; let st := fstWord (sndWord arg)
        let j := (sndWord (sndWord arg)).length; let B := (bFn (fstWord q)).length
        let cert := cFn (fstWord q); let i := (sndWord q).length
        let zeroB := List.replicate B false; let oneB := padWord B [true]
        let n := prattSlotN B cert i; let g := prattSlotG B cert i
        let nM1 := subBits n oneB; let prod := fstWord st
        let ok := (sndWord st).headD false; let qv := prattSlotQ B cert i j
        let prod2 := mulBits (2 * B) prod qv; let qGe1 := ltBits zeroB qv
        let noOv := ltBits prod2 (padWord (2 * B) n)
        let qOk := (qv == oneB) ||
          (((List.range i).any fun r => prattSlotN B cert r == qv) &&
            !(modPowBits B g (divBits B nM1 qv) n == oneB))
        pairWord (prod2.take B) [ok && qGe1 && noOv && qOk]) := by
      have hq := core_fst; have hst := core_fst_of core_snd
      have hj := core_snd_of core_snd; have hBq := core_comp hB hq
      have hCq := core_comp hC hq; have hiq := core_comp hi hq
      have h2Bq := core_append hBq hBq; have h0q := core_replicateFalse hBq
      have h1q := core_padWord hBq (core_const [true]); have hNq := core_prattSlotN hBq hCq hiq
      have hGq := core_prattSlotG hBq hCq hiq; have hnM1q := core_subBits hNq h1q
      have hprod := core_fst_of hst; have hok := core_headDefFalse (core_snd_of hst)
      have hqv := core_prattSlotQ hBq hCq hiq hj
      have hprod2 : CorePolyTimeFn (fun arg =>
          mulBits (2 * (bFn (fstWord (fstWord arg))).length)
            (fstWord (fstWord (sndWord arg)))
            (prattSlotQ (bFn (fstWord (fstWord arg))).length (cFn (fstWord (fstWord arg)))
              (sndWord (fstWord arg)).length (sndWord (sndWord arg)).length)) :=
        (core_mulBits h2Bq hprod hqv).of_eq fun arg => by simp [Nat.two_mul]
      have hqGe1 := core_ltBits h0q hqv
      have hnoOv : CorePolyTimeFn (fun arg =>
          [ltBits (mulBits (2 * (bFn (fstWord (fstWord arg))).length)
              (fstWord (fstWord (sndWord arg)))
              (prattSlotQ (bFn (fstWord (fstWord arg))).length (cFn (fstWord (fstWord arg)))
                (sndWord (fstWord arg)).length (sndWord (sndWord arg)).length))
            (padWord (2 * (bFn (fstWord (fstWord arg))).length)
              (prattSlotN (bFn (fstWord (fstWord arg))).length (cFn (fstWord (fstWord arg)))
                (sndWord (fstWord arg)).length))]) :=
        (core_ltBits hprod2 (core_padWord h2Bq hNq)).of_eq fun arg => by simp [Nat.two_mul]
      have hprev : CorePolyTimeFn (fun arg =>
          [(List.range (sndWord (fstWord arg)).length).any fun r =>
            prattSlotN (bFn (fstWord (fstWord arg))).length (cFn (fstWord (fstWord arg))) r ==
              prattSlotQ (bFn (fstWord (fstWord arg))).length (cFn (fstWord (fstWord arg)))
                (sndWord (fstWord arg)).length (sndWord (sndWord arg)).length]) := by
        have hBu : CorePolyTimeFn (fun u => bFn (fstWord (fstWord (fstWord u)))) :=
          core_comp hb (core_fst_of (core_fst_of core_fst))
        have hCu : CorePolyTimeFn (fun u => cFn (fstWord (fstWord (fstWord u)))) :=
          core_comp hc (core_fst_of (core_fst_of core_fst))
        have hPprev : CorePolyTimeFn (fun u =>
            [prattSlotN (bFn (fstWord (fstWord (fstWord u)))).length
              (cFn (fstWord (fstWord (fstWord u)))) (sndWord u).length ==
              prattSlotQ (bFn (fstWord (fstWord (fstWord u)))).length
                (cFn (fstWord (fstWord (fstWord u))))
                (sndWord (fstWord (fstWord u))).length
                (sndWord (sndWord (fstWord u))).length]) :=
          core_eqBool (core_prattSlotN hBu hCu core_snd) (core_comp hqv core_fst)
        exact core_rangeAny hiq hPprev
      have hpowNe1 := core_notBool (core_eqBool
        (core_modPowBits hBq hGq (core_divBits hBq hnM1q hqv) hNq) h1q)
      have hqOk := core_orBool (core_eqBool hqv h1q) (core_andBool hprev hpowNe1)
      have hnextOk := core_andBool (core_andBool (core_andBool hok hqGe1) hnoOv) hqOk
      exact (core_pair (core_takeLen hprod2 hBq) hnextOk).of_eq fun _ => rfl
    have hFoldLen : ∀ (q : Word) (m : Nat),
        ((List.range m).foldl (fun st j =>
          let B := (bFn (fstWord q)).length; let cert := cFn (fstWord q)
          let i := (sndWord q).length; let zeroB := List.replicate B false
          let oneB := padWord B [true]; let n := prattSlotN B cert i
          let g := prattSlotG B cert i; let nM1 := subBits n oneB
          let prod := fstWord st; let ok := (sndWord st).headD false
          let qv := prattSlotQ B cert i j; let prod2 := mulBits (2 * B) prod qv
          let qGe1 := ltBits zeroB qv; let noOv := ltBits prod2 (padWord (2 * B) n)
          let qOk := (qv == oneB) ||
            (((List.range i).any fun r => prattSlotN B cert r == qv) &&
              !(modPowBits B g (divBits B nM1 qv) n == oneB))
          pairWord (prod2.take B) [ok && qGe1 && noOv && qOk])
          (pairWord (padWord (bFn (fstWord q)).length [true]) [true])).length ≤
        2 * (bFn (fstWord q)).length + 2 := by
      intro q m
      induction m with
      | zero => simp [pairWord_length, padWord_length]
      | succ m _ =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          simp only [pairWord_length, List.length_take, mulBits_length, List.length_singleton]; omega
    have hFold := core_rangeFold hB (core_pair h1 (core_const [true])) hFoldStep
      (2 * cB + 2) kB (fun q j _ => by
        have h1p : 1 ≤ (q.length + 1) ^ kB := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have := hBbd q
        have := hFoldLen q j
        nlinarith)
    have helse := core_andBool
      (core_andBool (core_andBool (core_andBool (core_andBool
        (core_ltBits h2 hN) (core_ltBits h0 hG)) (core_ltBits hG hN))
        (core_eqBool (core_modPowBits hB hG hnM1 hN) h1))
        (core_headDefFalse (core_snd_of hFold)))
      (core_eqBool (core_fst_of hFold) hnM1)
    exact (core_iteBool (core_eqBool hN h2) (core_const [true]) helse).of_eq fun q => by
      simp only [prattSlotOk]
      cases (prattSlotN (bFn (fstWord q)).length (cFn (fstWord q)) (sndWord q).length ==
        padWord (bFn (fstWord q)).length [false, true]) <;> rfl
  have h2B := core_append hb hb
  have hall : CorePolyTimeFn (fun x =>
      [(List.range (2 * (bFn x).length)).all (prattSlotOk (bFn x).length (cFn x))]) := by
    have h1 := core_rangeAll (P := fun x i => prattSlotOk (bFn x).length (cFn x) i) h2B hSlotOk
    exact h1.of_eq fun x => by simp [Nat.two_mul]
  have hlast : CorePolyTimeFn (fun x =>
      [prattSlotN (bFn x).length (cFn x) (2 * (bFn x).length - 1) ==
        padWord (bFn x).length (pFn x)]) :=
    (core_eqBool (core_prattSlotN hb hc (core_tailW_of h2B)) (core_padWord hb hp)).of_eq fun x => by
      simp [Nat.two_mul]
  exact core_andBool hall hlast

private theorem nat_prime_dvd_list_prod {q : Nat} (hq : Nat.Prime q) :
    ∀ {l : List Nat}, q ∣ l.prod → ∃ a ∈ l, q ∣ a
  | [], h => by
      simp only [List.prod_nil] at h
      exact False.elim (hq.not_dvd_one h)
  | a :: as, h => by
      simp only [List.prod_cons] at h
      rcases hq.dvd_mul.mp h with ha | has
      · exact ⟨a, List.mem_cons_self, ha⟩
      · rcases nat_prime_dvd_list_prod hq has with ⟨b, hb, hqb⟩
        exact ⟨b, List.mem_cons_of_mem a hb, hqb⟩

private theorem prattSlotOk_sound {B : Nat} (hB : 2 ≤ B) {cert : Word}
    (hall : ∀ i < 2 * B, prattSlotOk B cert i = true) :
    ∀ i < 2 * B, Nat.Prime (natOfWord (prattSlotN B cert i)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
      intro hi; have hok := hall i hi
      let zeroB := List.replicate B false; let oneB := padWord B [true]
      let twoB := padWord B [false, true]; let n := prattSlotN B cert i; let g := prattSlotG B cert i
      have h1Val : natOfWord oneB = 1 := by
        rw [natOfWord_padWord_eq (by simp; omega)]; rfl
      have h2Val : natOfWord twoB = 2 := by
        rw [natOfWord_padWord_eq (by simp; omega)]; rfl
      have h0Val : natOfWord zeroB = 0 := natOfWord_replicate_false B
      have hnLen : n.length = B := padWord_length B _
      have hgLen : g.length = B := padWord_length B _
      by_cases hn2 : (n == twoB) = true
      · have heq : n = twoB := eq_of_beq hn2
        change Nat.Prime (natOfWord n)
        rw [heq, h2Val]; exact Nat.prime_two
      · have hn2F : (n == twoB) = false := Bool.eq_false_iff.mpr hn2
        simp only [prattSlotOk] at hok
        change (if (n == twoB) = true then true else _) = true at hok
        rw [hn2F] at hok
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hok
        rcases hok with ⟨⟨⟨⟨⟨hgt2, hgt0⟩, hglt⟩, hpow1⟩, hfoldOk⟩, hfoldProd⟩
        rw [ltBits_eq_decide (by rw [padWord_length, hnLen]), decide_eq_true_eq, h2Val] at hgt2
        rw [ltBits_eq_decide (by rw [List.length_replicate, hgLen]), decide_eq_true_eq, h0Val] at hgt0
        rw [ltBits_eq_decide (by rw [hgLen, hnLen]), decide_eq_true_eq] at hglt
        set N := natOfWord n; set G := natOfWord g
        have hNpos : 0 < N := by omega
        have hnM1Len : (subBits n oneB).length = B := by rw [subBits_length (by rw [hnLen, padWord_length]), hnLen]
        have hnM1Val : natOfWord (subBits n oneB) = N - 1 := by
          rw [natOfWord_subBits (by rw [hnLen, padWord_length]) (by rw [h1Val]; omega), h1Val]
        have hGpow : G ^ (N - 1) % N = 1 := by
          have hmp := modPowBits_spec (B := B) (by omega) (base := g) (e := subBits n oneB) (m := n)
            (le_of_eq hgLen) (le_of_eq hnLen) hNpos
          have hv := congrArg natOfWord hpow1
          rw [hmp.2, hnM1Val, h1Val] at hv
          exact hv
        have hfoldInv : ∀ k ≤ B,
            let st := (List.range k).foldl (fun st j =>
              let prod := fstWord st; let ok := (sndWord st).headD false
              let q := prattSlotQ B cert i j; let prod2 := mulBits (2 * B) prod q
              let qGe1 := ltBits zeroB q; let noOv := ltBits prod2 (padWord (2 * B) n)
              let qOk := (q == oneB) ||
                (((List.range i).any fun r => prattSlotN B cert r == q) &&
                  !(modPowBits B g (divBits B (subBits n oneB) q) n == oneB))
              pairWord (prod2.take B) [ok && qGe1 && noOv && qOk]) (pairWord oneB [true])
            (fstWord st).length = B ∧
            ((sndWord st).headD false = true →
              natOfWord (fstWord st) = ((List.range k).map fun j => natOfWord (prattSlotQ B cert i j)).prod ∧
              natOfWord (fstWord st) < N ∧
              ∀ j < k, let Q := natOfWord (prattSlotQ B cert i j)
                1 ≤ Q ∧ (1 < Q → Nat.Prime Q ∧ G ^ ((N - 1) / Q) % N ≠ 1)) := by
          intro k
          induction k with
          | zero =>
              intro _
              refine ⟨by simp only [List.range_zero, List.foldl_nil, fstWord_pairWord]; exact padWord_length B [true],
                fun _ => ⟨by simp [h1Val], by simp [h1Val]; omega, fun j hj => by omega⟩⟩
          | succ k ihK =>
              intro hk
              rcases ihK (by omega) with ⟨hpLen, hpSpec⟩
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              set stPrev := (List.range k).foldl _ (pairWord oneB [true])
              simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons]; set q := prattSlotQ B cert i k
              have hqLen : q.length = B := padWord_length B _
              have hmulLen : (mulBits (2 * B) (fstWord stPrev) q).length = 2 * B :=
                mulBits_length _ _ _
              refine ⟨by simp [hmulLen]; omega, fun hok' => ?_⟩
              simp only [Bool.and_eq_true] at hok'
              rcases hok' with ⟨⟨⟨hokPrev, hqGe1⟩, hnoOv⟩, hqOk⟩
              rcases hpSpec hokPrev with ⟨hprodEq, _, hprevQ⟩
              rw [ltBits_eq_decide (by rw [List.length_replicate, hqLen]), decide_eq_true_eq, h0Val] at hqGe1
              rw [ltBits_eq_decide (by rw [hmulLen, padWord_length]), decide_eq_true_eq,
                natOfWord_padWord_eq (by rw [hnLen]; omega)] at hnoOv
              have hprod2Val : natOfWord (mulBits (2 * B) (fstWord stPrev) q) =
                  natOfWord (fstWord stPrev) * natOfWord q := by
                rw [natOfWord_mulBits]
                have h1 : natOfWord (fstWord stPrev) < 2 ^ B :=
                  hpLen ▸ natOfWord_lt (fstWord stPrev)
                have h2 : natOfWord q < 2 ^ B := hqLen ▸ natOfWord_lt q
                have hlt : natOfWord (fstWord stPrev) * natOfWord q < 2 ^ (2 * B) := by
                  rw [Nat.two_mul, Nat.pow_add]; exact Nat.mul_lt_mul'' h1 h2
                exact Nat.mod_eq_of_lt hlt
              have hprodLtN : natOfWord (fstWord stPrev) * natOfWord q < N := by
                rwa [hprod2Val] at hnoOv
              have hNlt2B : N < 2 ^ B := hnLen ▸ natOfWord_lt n
              have htakeVal : natOfWord ((mulBits (2 * B) (fstWord stPrev) q).take B) =
                  natOfWord (fstWord stPrev) * natOfWord q := by
                rw [natOfWord_take, hprod2Val, Nat.mod_eq_of_lt (Nat.lt_trans hprodLtN hNlt2B)]
              refine ⟨?_, by rw [htakeVal]; exact hprodLtN, fun j hj => ?_⟩
              · rw [htakeVal, hprodEq, List.map_append, List.prod_append,
                  List.map_singleton, List.prod_singleton]
              · by_cases hjk : j < k
                · exact hprevQ j hjk
                · have hjEq : j = k := by omega
                  subst hjEq
                  refine ⟨by change 1 ≤ natOfWord q; omega, fun hQgt1 => ?_⟩
                  change 1 < natOfWord q at hQgt1
                  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
                    List.any_eq_true, List.mem_range, Bool.not_eq_true'] at hqOk
                  rcases hqOk with hq1 | ⟨⟨r, hr, hrEq⟩, hpowNe⟩
                  · have := congrArg natOfWord hq1; rw [h1Val] at this; omega
                  · refine ⟨?_, ?_⟩
                    · have hpR := ih r hr (by omega)
                      rwa [hrEq] at hpR
                    · intro hEq1
                      have hdiv := divModBits_spec (B := B) (a := subBits n oneB) (m := q)
                        (le_of_eq hnM1Len) (le_of_eq hqLen) (by omega)
                      have hmp := modPowBits_spec (B := B) (by omega) (base := g)
                        (e := divBits B (subBits n oneB) q) (m := n)
                        (le_of_eq hgLen) (le_of_eq hnLen) hNpos
                      have hpowEqOne : modPowBits B g (divBits B (subBits n oneB) q) n = oneB := by
                        have hlen1 : (modPowBits B g (divBits B (subBits n oneB) q) n).length = B :=
                          hmp.1
                        have hval1 : natOfWord (modPowBits B g (divBits B (subBits n oneB) q) n) = 1 := by
                          rw [hmp.2, hdiv.2.2.1, hnM1Val]; exact hEq1
                        have h1 := wordOfNatLen_natOfWord (modPowBits B g (divBits B (subBits n oneB) q) n)
                        have h2 := wordOfNatLen_natOfWord oneB
                        rw [hlen1, hval1] at h1
                        rw [padWord_length, h1Val] at h2
                        rw [← h1, h2]
                      have hT : (modPowBits B g (divBits B (subBits n oneB) q) n == oneB) = true :=
                        beq_iff_eq.mpr hpowEqOne
                      rw [hT] at hpowNe; cases hpowNe
        rcases (hfoldInv B le_rfl).2 hfoldOk with ⟨hprodEq, _, hQspec⟩
        have hprodNm1 : ((List.range B).map fun j => natOfWord (prattSlotQ B cert i j)).prod =
            N - 1 := by
          rw [← hprodEq, hfoldProd, hnM1Val]
        have : NeZero N := ⟨by omega⟩
        have : Fact (1 < N) := ⟨by omega⟩
        have hGzpow : ((G : ZMod N)) ^ (N - 1) = 1 := by
          have h1 : ((G ^ (N - 1) % N : Nat) : ZMod N) = ((1 : Nat) : ZMod N) :=
            congrArg (fun t : Nat => (t : ZMod N)) hGpow
          simpa [ZMod.natCast_mod] using h1
        let u : (ZMod N)ˣ := Units.mkOfMulEqOne (G : ZMod N) ((G : ZMod N) ^ (N - 2)) (by
          rw [← pow_succ', show N - 2 + 1 = N - 1 by omega]; exact hGzpow)
        have huPow : u ^ (N - 1) = 1 := by
          ext; simpa [u] using hGzpow
        have hdvd1 : orderOf u ∣ N - 1 := orderOf_dvd_of_pow_eq_one huPow
        have hdvdPhi : orderOf u ∣ N.totient := by
          simpa [ZMod.card_units_eq_totient] using orderOf_dvd_card (x := u)
        have hordEq : orderOf u = N - 1 := by
          have hordLe : orderOf u ≤ N - 1 := Nat.le_of_dvd (by omega) hdvd1
          by_contra hne
          have hordLt : orderOf u < N - 1 := by omega
          rcases hdvd1 with ⟨d, hd⟩
          have hdGt1 : 1 < d := by
            by_contra hle; push Not at hle
            have : d = 0 ∨ d = 1 := by omega
            rcases this with rfl | rfl <;> omega
          let q := d.minFac
          have hqPrime : Nat.Prime q := Nat.minFac_prime (by omega); have hqd : q ∣ d := Nat.minFac_dvd d
          have hqNm1 : q ∣ ((List.range B).map fun j => natOfWord (prattSlotQ B cert i j)).prod := by
            rw [hprodNm1, hd]; exact dvd_mul_of_dvd_right hqd _
          rcases nat_prime_dvd_list_prod hqPrime hqNm1 with ⟨Q, hQmem, hqQ⟩
          rw [List.mem_map] at hQmem
          rcases hQmem with ⟨j, hj, rfl⟩
          rw [List.mem_range] at hj
          have hQgt1 : 1 < natOfWord (prattSlotQ B cert i j) := by
            have := Nat.le_of_dvd (by have := (hQspec j hj).1; omega) hqQ
            have := hqPrime.two_le; omega
          rcases (hQspec j hj).2 hQgt1 with ⟨hQprime, hGne1⟩
          have hqEqQ : q = natOfWord (prattSlotQ B cert i j) :=
            (Nat.prime_dvd_prime_iff_eq hqPrime hQprime).mp hqQ
          rw [← hqEqQ] at hGne1
          rcases hqd with ⟨e, he⟩
          have hdivEq : (N - 1) / q = orderOf u * e := by
            rw [hd, he, ← Nat.mul_assoc, Nat.mul_comm (orderOf u) q, Nat.mul_assoc, Nat.mul_div_right _ hqPrime.pos]
          have huDiv : u ^ ((N - 1) / q) = 1 := by rw [hdivEq, pow_mul, pow_orderOf_eq_one, one_pow]
          have hGzDiv : ((G : ZMod N)) ^ ((N - 1) / q) = 1 := by
            have := congrArg Units.val huDiv
            simpa [u] using this
          have hmod1 : G ^ ((N - 1) / q) % N = 1 := by
            have hval := congrArg ZMod.val hGzDiv
            rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one] at hval
            exact hval
          exact hGne1 hmod1
        have hphiGe : N - 1 ≤ N.totient := by
          rw [← hordEq]; exact Nat.le_of_dvd (Nat.totient_pos.mpr hNpos) hdvdPhi
        have hphiLe : N.totient ≤ N - 1 := by
          have := Nat.totient_lt N (by omega); omega
        exact (Nat.totient_eq_iff_prime hNpos).mp (by omega)

/-- **Pratt Certificate Soundness:** Any accepted flat bottom-up Pratt certificate of bit-width
`B ≥ 2` certifies `Nat.Prime (natOfWord p)`. -/
theorem prattCertValid_sound {B : Nat} (hB : 2 ≤ B) {cert p : Word} (hp : p.length ≤ B)
    (hvalid : prattCertValid B cert p = true) : Nat.Prime (natOfWord p) := by
  simp only [prattCertValid, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hvalid
  have hpr := prattSlotOk_sound hB hvalid.1 (2 * B - 1) (by omega)
  rw [hvalid.2, natOfWord_padWord_eq hp] at hpr
  exact hpr

private noncomputable def prattTree : Nat → List (Nat × Nat × List Nat)
  | p =>
      if h2 : p ≤ 2 then
        [(2, 1, [])]
      else if hp : Nat.Prime p then
        letI : Fact (Nat.Prime p) := ⟨hp⟩
        let u := Classical.choose (IsCyclic.exists_generator (α := (ZMod p)ˣ)); let g := (u : ZMod p).val
        let fs := (p - 1).primeFactorsList
        let sub := fs.attach.flatMap fun ⟨q, hq⟩ =>
          have _ : q < p := by
            have hle := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactorsList hq); omega
          prattTree q
        sub ++ [(p, g, fs)]
      else
        [(2, 1, [])]
termination_by p => p

private theorem list_flatMap_attach {α β : Type*} (l : List α) (f : α → List β) :
    (l.attach.flatMap fun x => f x.1) = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]; exact congrArg (f a ++ ·) ih

private theorem list_getElem_last {α : Type*} [Inhabited α] {l : List α} (hl : l ≠ []) :
    l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hl) Nat.zero_lt_one) = l.getLast! := by
  induction l with
  | nil => cases hl rfl
  | cons a as ih =>
      cases as with
      | nil => rfl
      | cons b bs =>
          simpa [List.getLast!] using ih (by simp)

private theorem prattTree_len_bound :
    ∀ p : Nat, Nat.Prime p → 2 * 2 ^ (prattTree p).length ≤ p ^ 2 := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
      intro hp
      by_cases h2 : p ≤ 2
      · have hp2 : p = 2 := by have := hp.two_le; omega
        subst hp2; unfold prattTree; decide
      · rw [prattTree]
        simp only [h2, hp, ↓reduceDIte]; set fs := (p - 1).primeFactorsList
        have hfsLen : 1 ≤ fs.length := by
          by_contra h0
          have hemp : fs = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hprod := Nat.prod_primeFactorsList (show p - 1 ≠ 0 by omega)
          rw [show (p - 1).primeFactorsList = fs from rfl, hemp, List.prod_nil] at hprod
          omega
        have hsub : ∀ l : List Nat, (∀ q ∈ l, Nat.Prime q ∧ q < p) →
            2 ^ l.length * 2 ^ (l.flatMap prattTree).length ≤ l.prod ^ 2 := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons q qs ihL =>
              intro hqAll; have hqP := (hqAll q List.mem_cons_self).1
              have hqLt := (hqAll q List.mem_cons_self).2; have h1 := ih q hqLt hqP
              have h2' := ihL fun r hr => hqAll r (List.mem_cons_of_mem q hr)
              simp only [List.length_cons, List.flatMap_cons, List.length_append, List.prod_cons,
                Nat.pow_succ, Nat.pow_add]
              calc
                2 ^ qs.length * 2 * (2 ^ (prattTree q).length * 2 ^ (qs.flatMap prattTree).length)
                    = (2 * 2 ^ (prattTree q).length) *
                        (2 ^ qs.length * 2 ^ (qs.flatMap prattTree).length) := by ring
                _ ≤ q ^ 2 * qs.prod ^ 2 := Nat.mul_le_mul h1 h2'
                _ = (q * qs.prod) ^ 2 := by ring
        have hsubFs : 2 ^ fs.length * 2 ^ (fs.flatMap prattTree).length ≤ (p - 1) ^ 2 := by
          have hprod : fs.prod = p - 1 := Nat.prod_primeFactorsList (show p - 1 ≠ 0 by omega)
          rw [← hprod]
          apply hsub fs
          intro q hq
          exact ⟨Nat.prime_of_mem_primeFactorsList hq, by
            have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactorsList hq); omega⟩
        have hattach : (fs.attach.flatMap fun x => prattTree x.1) = fs.flatMap prattTree :=
          list_flatMap_attach fs prattTree
        rw [List.length_append, List.length_singleton, hattach]
        by_cases hk1 : fs.length = 1
        · rcases List.length_eq_one_iff.mp hk1 with ⟨q, hqEq⟩
          have hqP : Nat.Prime q := Nat.prime_of_mem_primeFactorsList (hqEq ▸ List.mem_cons_self)
          have hprod : fs.prod = p - 1 := Nat.prod_primeFactorsList (show p - 1 ≠ 0 by omega)
          rw [hqEq, List.prod_singleton] at hprod
          have hq2 : q = 2 := by
            by_contra hne
            have hodd : q % 2 = 1 := by
              have h := hqP.eq_two_or_odd; omega
            have hpEven : p % 2 = 0 := by omega
            have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
              (Nat.dvd_of_mod_eq_zero hpEven) |>.symm
            omega
          have hp3 : p = 3 := by omega
          have hqLen : (fs.flatMap prattTree).length = 1 := by rw [hqEq, hq2]; simp [prattTree]
          rw [hqLen, hp3]; decide
        · have hge4 : 4 ≤ 2 ^ fs.length := by
            calc 4 = 2 ^ 2 := by decide
              _ ≤ 2 ^ fs.length := Nat.pow_le_pow_right (by omega) (by omega)
          have hmul : 2 ^ fs.length * (2 * 2 ^ ((fs.flatMap prattTree).length + 1)) ≤
              2 ^ fs.length * p ^ 2 := by
            calc
              2 ^ fs.length * (2 * 2 ^ ((fs.flatMap prattTree).length + 1))
                  = 4 * (2 ^ fs.length * 2 ^ (fs.flatMap prattTree).length) := by
                    rw [Nat.pow_succ]; ring
              _ ≤ 4 * (p - 1) ^ 2 := Nat.mul_le_mul_left 4 hsubFs
              _ ≤ 4 * p ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.sub_le p 1) 2)
              _ ≤ 2 ^ fs.length * p ^ 2 := Nat.mul_le_mul_right _ hge4
          exact Nat.le_of_mul_le_mul_left hmul (Nat.pos_of_ne_zero (by positivity))

private def encPrattSlot (B : Nat) (entry : Nat × Nat × List Nat) : Word :=
  let (n, g, fs) := entry
  let qWords := (List.range B).flatMap fun j => wordOfNatLen B (fs.getD j 1)
  wordOfNatLen B n ++ wordOfNatLen B g ++ qWords

private theorem encPrattSlot_length (B : Nat) (entry : Nat × Nat × List Nat) :
    (encPrattSlot B entry).length = (B + 2) * B := by
  rcases entry with ⟨n, g, fs⟩
  have hqLen : ((List.range B).flatMap fun j => wordOfNatLen B (fs.getD j 1)).length = B * B := by
    rw [List.length_flatMap]; simp [wordOfNatLen_length]
  simp only [encPrattSlot, List.length_append, wordOfNatLen_length, hqLen]; ring

private theorem sliceChunk_flatMap_fixed {α : Type*} (W : Nat) (f : α → Word)
    (hf : ∀ a, (f a).length = W) (xs : List α) (i : Nat) (hi : i < xs.length) :
    sliceChunk (xs.flatMap f) W i = f xs[i] := by
  induction xs generalizing i with
  | nil => cases hi
  | cons a as ih =>
      cases i with
      | zero =>
          simp only [sliceChunk, List.flatMap_cons, Nat.zero_mul, List.drop_zero, List.getElem_cons_zero]
          exact List.take_left' (hf a)
      | succ i =>
          simp only [sliceChunk, List.flatMap_cons, List.getElem_cons_succ]
          rw [show (i + 1) * W = W + i * W by ring, ← List.drop_drop, List.drop_left' (hf a)]
          exact ih i (by simpa using hi)

/-- **Pratt Certificate Completeness:** Every prime `p < 2 ^ B` (`B ≥ 2`) has a flat bottom-up
Pratt certificate of exact length `2 * B * ((B + 2) * B)` accepted by `prattCertValid`. -/
theorem prattCert_exists {B p : Nat} (hB : 2 ≤ B) (hp : Nat.Prime p) (hpLt : p < 2 ^ B) :
    ∃ cert : Word, cert.length = 2 * B * ((B + 2) * B) ∧
      prattCertValid B cert (wordOfNatLen B p) = true := by
  have htreeValid : ∀ q : Nat, Nat.Prime q → q < 2 ^ B →
      let tr := prattTree q
      tr ≠ [] ∧
      (tr.getLast!).1 = q ∧
      ∀ idx (hidx : idx < tr.length),
        let (n, g, fs) := tr[idx]
        Nat.Prime n ∧ n < 2 ^ B ∧
        (n = 2 ∨ (2 < n ∧ 1 ≤ g ∧ g < n ∧ g ^ (n - 1) % n = 1 ∧
          fs.length ≤ B ∧ fs.prod = n - 1 ∧
          ∀ f ∈ fs, Nat.Prime f ∧ 1 < f ∧ g ^ ((n - 1) / f) % n ≠ 1 ∧
            ∃ (r : Nat) (hr : r < idx), (tr[r]'(Nat.lt_trans hr hidx)).1 = f)) := by
    intro q
    induction q using Nat.strong_induction_on with
    | h q ih =>
        intro hq hqLt
        by_cases h2 : q ≤ 2
        · have hq2 : q = 2 := by have := hq.two_le; omega
          subst hq2; rw [prattTree]; simp only [le_refl, ↓reduceDIte]
          refine ⟨by decide, rfl, fun idx hidx => ?_⟩
          have hi0 : idx = 0 := by simpa using hidx
          subst hi0
          exact ⟨Nat.prime_two, by exact hqLt, Or.inl rfl⟩
        · have : Fact (Nat.Prime q) := ⟨hq⟩
          let u := Classical.choose (IsCyclic.exists_generator (α := (ZMod q)ˣ))
          have huGen : ∀ x : (ZMod q)ˣ, x ∈ Subgroup.zpowers u :=
            Classical.choose_spec (IsCyclic.exists_generator (α := (ZMod q)ˣ))
          have huOrd : orderOf u = q - 1 := by
            have h1 : orderOf u = Fintype.card (ZMod q)ˣ := by
              rw [← Nat.card_eq_fintype_card, ← Subgroup.card_top]
              have htop : Subgroup.zpowers u = ⊤ :=
                eq_top_iff.mpr fun x _ => huGen x
              rw [← htop, Nat.card_zpowers]
            rw [h1, ZMod.card_units_eq_totient, Nat.totient_prime hq]
          let g := (u : ZMod q).val
          have hgPos : 1 ≤ g := by
            have hne0 : (u : ZMod q) ≠ 0 := Units.ne_zero u
            have hv0 : g ≠ 0 := fun h0 => hne0 ((ZMod.val_eq_zero _).mp h0); omega
          have hgLt : g < q := ZMod.val_lt _
          have hgPow : g ^ (q - 1) % q = 1 := by
            have hu1 : (u : ZMod q) ^ (q - 1) = 1 := by
              have := pow_orderOf_eq_one u
              rw [huOrd] at this
              exact congrArg Units.val this
            have hval := congrArg ZMod.val hu1
            rw [show (u : ZMod q) = (g : ZMod q) from (ZMod.natCast_zmod_val _).symm,
              ← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one] at hval
            exact hval
          let fs := (q - 1).primeFactorsList
          have hfsProd : fs.prod = q - 1 := Nat.prod_primeFactorsList (show q - 1 ≠ 0 by omega)
          have hfsLen : fs.length ≤ B := by
            have h2pow : ∀ l : List Nat, (∀ f ∈ l, 2 ≤ f) → 2 ^ l.length ≤ l.prod := by
              intro l
              induction l with
              | nil => intro _; simp
              | cons f fl ihl =>
                  intro hf; simp only [List.length_cons, List.prod_cons, Nat.pow_succ]; rw [Nat.mul_comm]
                  exact Nat.mul_le_mul (hf f List.mem_cons_self)
                    (ihl fun r hr => hf r (List.mem_cons_of_mem f hr))
            have hle := h2pow fs fun f hf => (Nat.prime_of_mem_primeFactorsList hf).two_le
            rw [hfsProd] at hle
            by_contra hgt; push Not at hgt
            have : 2 ^ B < 2 ^ fs.length := Nat.pow_lt_pow_right (by omega) hgt
            omega
          have htreeEq : prattTree q = fs.flatMap prattTree ++ [(q, g, fs)] := by
            conv_lhs => rw [prattTree]
            simp only [h2, hq, ↓reduceDIte, list_flatMap_attach]; rfl
          rw [htreeEq]; set sub := fs.flatMap prattTree
          have hsubValid :
              (∀ idx (hidx : idx < sub.length),
                let (n, g', fs') := sub[idx]
                Nat.Prime n ∧ n < 2 ^ B ∧
                (n = 2 ∨ (2 < n ∧ 1 ≤ g' ∧ g' < n ∧ g' ^ (n - 1) % n = 1 ∧
                  fs'.length ≤ B ∧ fs'.prod = n - 1 ∧
                  ∀ f ∈ fs', Nat.Prime f ∧ 1 < f ∧ g' ^ ((n - 1) / f) % n ≠ 1 ∧
                    ∃ (r : Nat) (hr : r < idx), (sub[r]'(Nat.lt_trans hr hidx)).1 = f))) ∧
              (∀ f ∈ fs, ∃ (r : Nat) (hr : r < sub.length), (sub[r]'hr).1 = f) := by
            have hgen : ∀ l : List Nat, (∀ f ∈ l, Nat.Prime f ∧ f < q) →
                let sl := l.flatMap prattTree
                (∀ idx (hidx : idx < sl.length),
                  let (n, g', fs') := sl[idx]
                  Nat.Prime n ∧ n < 2 ^ B ∧
                  (n = 2 ∨ (2 < n ∧ 1 ≤ g' ∧ g' < n ∧ g' ^ (n - 1) % n = 1 ∧
                    fs'.length ≤ B ∧ fs'.prod = n - 1 ∧
                    ∀ f ∈ fs', Nat.Prime f ∧ 1 < f ∧ g' ^ ((n - 1) / f) % n ≠ 1 ∧
                      ∃ (r : Nat) (hr : r < idx), (sl[r]'(Nat.lt_trans hr hidx)).1 = f))) ∧
                (∀ f ∈ l, ∃ (r : Nat) (hr : r < sl.length), (sl[r]'hr).1 = f) := by
              intro l
              induction l with
              | nil => intro _; exact ⟨fun idx hidx => by simp at hidx, fun _ h => by cases h⟩
              | cons a as ihL =>
                  intro hAll; have haP := (hAll a List.mem_cons_self).1; have haLt := (hAll a List.mem_cons_self).2
                  rcases ih a haLt haP (Nat.lt_trans haLt hqLt) with ⟨haNe, haLast, haSpec⟩
                  rcases ihL fun r hr => hAll r (List.mem_cons_of_mem a hr) with ⟨hasSpec, hasMem⟩
                  simp only [List.flatMap_cons]
                  constructor
                  · intro idx hidx
                    by_cases hltA : idx < (prattTree a).length
                    · rw [List.getElem_append_left hltA]
                      rcases haSpec idx hltA with ⟨h1, h2', h3⟩
                      refine ⟨h1, h2', h3.imp id fun ⟨c1, c2, c3, c4, c5, c6, c7⟩ =>
                        ⟨c1, c2, c3, c4, c5, c6, fun f hf => ?_⟩⟩
                      rcases c7 f hf with ⟨d1, d2, d3, r, hr, hrEq⟩
                      exact ⟨d1, d2, d3, r, hr, by
                        rw [List.getElem_append_left (Nat.lt_trans hr hltA)]; exact hrEq⟩
                    · have hgeA : (prattTree a).length ≤ idx := Nat.le_of_not_lt hltA
                      have hltB : idx - (prattTree a).length < (as.flatMap prattTree).length := by
                        simp only [List.length_append] at hidx; omega
                      rw [List.getElem_append_right hgeA]
                      rcases hasSpec (idx - (prattTree a).length) hltB with ⟨h1, h2', h3⟩
                      refine ⟨h1, h2', h3.imp id fun ⟨c1, c2, c3, c4, c5, c6, c7⟩ =>
                        ⟨c1, c2, c3, c4, c5, c6, fun f hf => ?_⟩⟩
                      rcases c7 f hf with ⟨d1, d2, d3, r, hr, hrEq⟩
                      refine ⟨d1, d2, d3, (prattTree a).length + r, by omega, ?_⟩
                      rw [List.getElem_append_right (Nat.le_add_right _ _)]
                      simpa [Nat.add_sub_cancel_left] using hrEq
                  · intro f hf
                    rcases List.mem_cons.mp hf with rfl | hfAs
                    · have hpos : 0 < (prattTree f).length := List.length_pos_of_ne_nil haNe
                      refine ⟨(prattTree f).length - 1, by simp; omega, ?_⟩
                      rw [List.getElem_append_left (by omega)]; have hlast := list_getElem_last haNe
                      rw [hlast]; exact haLast
                    · rcases hasMem f hfAs with ⟨r, hr, hrEq⟩
                      refine ⟨(prattTree a).length + r,
                        by simp only [List.length_append]; exact Nat.add_lt_add_left hr _, ?_⟩
                      rw [List.getElem_append_right (Nat.le_add_right _ _)]
                      simpa [Nat.add_sub_cancel_left] using hrEq
            exact hgen fs fun f hf =>
              ⟨Nat.prime_of_mem_primeFactorsList hf, by
                have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactorsList hf); omega⟩
          refine ⟨by simp, by simp, fun idx hidx => ?_⟩
          by_cases hltS : idx < sub.length
          · rw [List.getElem_append_left hltS]
            rcases hsubValid.1 idx hltS with ⟨h1, h2', h3⟩
            refine ⟨h1, h2', h3.imp id fun ⟨c1, c2, c3, c4, c5, c6, c7⟩ =>
              ⟨c1, c2, c3, c4, c5, c6, fun f hf => ?_⟩⟩
            rcases c7 f hf with ⟨d1, d2, d3, r, hr, hrEq⟩
            exact ⟨d1, d2, d3, r, hr, by
              rw [List.getElem_append_left (Nat.lt_trans hr hltS)]; exact hrEq⟩
          · have hidxEq : idx = sub.length := by
              simp only [List.length_append, List.length_singleton] at hidx; omega
            subst hidxEq; rw [List.getElem_append_right le_rfl]; simp only [Nat.sub_self, List.getElem_cons_zero]
            refine ⟨hq, hqLt, Or.inr ⟨by omega, hgPos, hgLt, hgPow, hfsLen, hfsProd, fun f hf => ?_⟩⟩
            have hfP := Nat.prime_of_mem_primeFactorsList hf; have hfDvd := Nat.dvd_of_mem_primeFactorsList hf
            have hne1 : g ^ ((q - 1) / f) % q ≠ 1 := by
              intro hEq1
              have hdivLt : (q - 1) / f < q - 1 :=
                Nat.div_lt_self (by omega) hfP.one_lt
              have hdivPos : 0 < (q - 1) / f :=
                Nat.div_pos (Nat.le_of_dvd (by omega) hfDvd) hfP.pos
              have huDiv : u ^ ((q - 1) / f) = 1 := by
                ext
                have h1 : ((g ^ ((q - 1) / f) % q : Nat) : ZMod q) = ((1 : Nat) : ZMod q) :=
                  congrArg (fun t : Nat => (t : ZMod q)) hEq1
                have h2 : (u : ZMod q) ^ ((q - 1) / f) = 1 := by
                  simpa [ZMod.natCast_mod, g, ZMod.natCast_zmod_val] using h1
                simpa using h2
              have hdvdOrd := orderOf_dvd_of_pow_eq_one huDiv; have hle := Nat.le_of_dvd hdivPos hdvdOrd; omega
            rcases hsubValid.2 f hf with ⟨r, hr, hrEq⟩
            exact ⟨hfP, hfP.one_lt, hne1, r, hr, by rw [List.getElem_append_left hr]; exact hrEq⟩
  have htrB : (prattTree p).length ≤ 2 * B := by
    have hbd := prattTree_len_bound p hp
    have hlt2 : p ^ 2 < 2 ^ (2 * B) := by
      calc p ^ 2 < (2 ^ B) ^ 2 := Nat.pow_lt_pow_left hpLt (by decide)
        _ = 2 ^ (2 * B) := by rw [← Nat.pow_mul, Nat.mul_comm]
    have hpowLt : 2 ^ ((prattTree p).length + 1) < 2 ^ (2 * B) := by
      rw [Nat.pow_succ, Nat.mul_comm]; omega
    by_contra hgt; push Not at hgt
    have : 2 ^ (2 * B) ≤ 2 ^ ((prattTree p).length + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  let padN := 2 * B - (prattTree p).length; let full := List.replicate padN (2, 1, []) ++ prattTree p
  have hfullLen : full.length = 2 * B := by
    simp only [full, List.length_append, List.length_replicate]; omega
  let cert := full.flatMap (encPrattSlot B)
  have hcertLen : cert.length = 2 * B * ((B + 2) * B) := by
    simp only [cert, List.length_flatMap]
    have hmap : full.map (fun a => (encPrattSlot B a).length) =
        List.replicate (2 * B) ((B + 2) * B) := by
      rw [← hfullLen]
      apply List.ext_getElem (by simp)
      intro i hi _; simp [encPrattSlot_length]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  rcases htreeValid p hp hpLt with ⟨htrNe, htrLast, htrSpec⟩
  have hslotEq : ∀ i (hi : i < 2 * B),
      sliceChunk cert ((B + 2) * B) i = encPrattSlot B (full[i]'(by rw [hfullLen]; exact hi)) := by
    intro i hi
    exact sliceChunk_flatMap_fixed ((B + 2) * B) (encPrattSlot B) (encPrattSlot_length B) full i
      (by rw [hfullLen]; exact hi)
  have hpadEq : ∀ {w : Word}, w.length = B → padWord B w = w := fun h => by
    simp [padWord, h]
  have hslotN : ∀ i (hi : i < 2 * B),
      prattSlotN B cert i = wordOfNatLen B (full[i]'(by rw [hfullLen]; exact hi)).1 := by
    intro i hi; simp only [prattSlotN, hslotEq i hi, encPrattSlot]
    rw [List.append_assoc, List.take_left' (wordOfNatLen_length B _), hpadEq (wordOfNatLen_length B _)]
  have hslotG : ∀ i (hi : i < 2 * B),
      prattSlotG B cert i = wordOfNatLen B (full[i]'(by rw [hfullLen]; exact hi)).2.1 := by
    intro i hi; simp only [prattSlotG, hslotEq i hi, encPrattSlot]
    rw [List.append_assoc, List.drop_left' (wordOfNatLen_length B _),
      List.take_left' (wordOfNatLen_length B _), hpadEq (wordOfNatLen_length B _)]
  have hslotQ : ∀ i (hi : i < 2 * B) j (hj : j < B),
      prattSlotQ B cert i j =
        wordOfNatLen B ((full[i]'(by rw [hfullLen]; exact hi)).2.2.getD j 1) := by
    intro i hi j hj; simp only [prattSlotQ, hslotEq i hi, encPrattSlot]
    have h2len : (wordOfNatLen B (full[i]'(by rw [hfullLen]; exact hi)).1 ++
        wordOfNatLen B (full[i]'(by rw [hfullLen]; exact hi)).2.1).length = 2 * B := by
      simp [wordOfNatLen_length]; omega
    rw [List.drop_left' h2len]
    have hsc := sliceChunk_flatMap_fixed B
      (fun t => wordOfNatLen B ((full[i]'(by rw [hfullLen]; exact hi)).2.2.getD t 1))
      (fun _ => wordOfNatLen_length B _) (List.range B) j (by simp [hj])
    rw [List.getElem_range] at hsc
    rw [hsc, hpadEq (wordOfNatLen_length B _)]
  let tr := prattTree p
  refine ⟨cert, hcertLen, ?_⟩
  simp only [prattCertValid, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro i hi
    by_cases hpad : i < padN
    · have hget : full[i]'(by rw [hfullLen]; exact hi) = (2, 1, []) := by
        simp only [full]
        rw [List.getElem_append_left (by rw [List.length_replicate]; exact hpad), List.getElem_replicate]
      have hn2 : prattSlotN B cert i = padWord B [false, true] := by
        rw [hslotN i hi, hget]; have h1 := wordOfNatLen_natOfWord (padWord B [false, true])
        rw [padWord_length, natOfWord_padWord_eq (by simp; omega)] at h1
        exact h1
      simp only [prattSlotOk, hn2, beq_self_eq_true, ↓reduceIte]
    · have hgeP : padN ≤ i := Nat.le_of_not_lt hpad
      have hidxLt : i - padN < tr.length := by dsimp only [padN, tr] at *; omega
      have hget : full[i]'(by rw [hfullLen]; exact hi) = tr[i - padN] := by simp [full, tr, hgeP]
      have hspecI := htrSpec (i - padN) hidxLt
      rcases hentry : tr[i - padN] with ⟨nVal, gVal, fs⟩
      have hspecI' : Nat.Prime nVal ∧ nVal < 2 ^ B ∧
          (nVal = 2 ∨ (2 < nVal ∧ 1 ≤ gVal ∧ gVal < nVal ∧ gVal ^ (nVal - 1) % nVal = 1 ∧
            fs.length ≤ B ∧ fs.prod = nVal - 1 ∧
            ∀ f ∈ fs, Nat.Prime f ∧ 1 < f ∧ gVal ^ ((nVal - 1) / f) % nVal ≠ 1 ∧
              ∃ (r : Nat) (hr : r < i - padN), (tr[r]'(Nat.lt_trans hr hidxLt)).1 = f)) := by
        simpa only [tr, hentry] using hspecI
      rcases hspecI' with ⟨hnP, hnLt, hcase⟩
      have h1w : padWord B [true] = wordOfNatLen B 1 := by
        have h := wordOfNatLen_natOfWord (padWord B [true])
        rw [padWord_length, natOfWord_padWord_eq (by simp; omega)] at h
        exact h.symm
      have h2w : padWord B [false, true] = wordOfNatLen B 2 := by
        have h := wordOfNatLen_natOfWord (padWord B [false, true])
        rw [padWord_length, natOfWord_padWord_eq (by simp; omega)] at h
        exact h.symm
      rcases hcase with hn2 | ⟨hnGt2, hgGe1, hgLtN, hgPow, hfsLen, hfsProd, hfsSpec⟩
      · have hnEq : prattSlotN B cert i = padWord B [false, true] := by
          rw [hslotN i hi, hget, hentry, hn2, h2w]
        simp only [prattSlotOk, hnEq, beq_self_eq_true, ↓reduceIte]
      · have hnEq : prattSlotN B cert i = wordOfNatLen B nVal := by
          rw [hslotN i hi, hget, hentry]
        have hgEq : prattSlotG B cert i = wordOfNatLen B gVal := by rw [hslotG i hi, hget, hentry]
        have hnNe2 : (prattSlotN B cert i == padWord B [false, true]) = false := by
          rw [hnEq, h2w, beq_eq_false_iff_ne]; intro heq; have hv := congrArg natOfWord heq
          have h4 : 4 ≤ 2 ^ B := by
            calc 4 = 2 ^ 2 := by decide
              _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
          rw [natOfWord_wordOfNatLen, natOfWord_wordOfNatLen, Nat.mod_eq_of_lt hnLt,
            Nat.mod_eq_of_lt (by omega : 2 < 2 ^ B)] at hv
          omega
        simp only [prattSlotOk]; rw [hnNe2]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
        have hnVal : natOfWord (prattSlotN B cert i) = nVal := by
          rw [hnEq, natOfWord_wordOfNatLen, Nat.mod_eq_of_lt hnLt]
        have hgVal : natOfWord (prattSlotG B cert i) = gVal := by
          rw [hgEq, natOfWord_wordOfNatLen, Nat.mod_eq_of_lt (Nat.lt_trans hgLtN hnLt)]
        have hnLen : (prattSlotN B cert i).length = B := by rw [hnEq, wordOfNatLen_length]
        have hgLen : (prattSlotG B cert i).length = B := by rw [hgEq, wordOfNatLen_length]
        have h1Val : natOfWord (padWord B [true]) = 1 := by
          rw [natOfWord_padWord_eq (by simp; omega)]; rfl
        have h2Val : natOfWord (padWord B [false, true]) = 2 := by
          rw [natOfWord_padWord_eq (by simp; omega)]; rfl
        have h0Val : natOfWord (List.replicate B false) = 0 := natOfWord_replicate_false B
        have hnM1Len : (subBits (prattSlotN B cert i) (padWord B [true])).length = B := by
          rw [subBits_length (by rw [hnLen, padWord_length]), hnLen]
        have hnM1Val : natOfWord (subBits (prattSlotN B cert i) (padWord B [true])) = nVal - 1 := by
          rw [natOfWord_subBits (by rw [hnLen, padWord_length]) (by rw [hnVal, h1Val]; omega), hnVal, h1Val]
        have hgt2 : ltBits (padWord B [false, true]) (prattSlotN B cert i) = true := by
          rw [ltBits_eq_decide (by rw [padWord_length, hnLen]), decide_eq_true_eq, h2Val, hnVal]; exact hnGt2
        have hgt0 : ltBits (List.replicate B false) (prattSlotG B cert i) = true := by
          rw [ltBits_eq_decide (by rw [List.length_replicate, hgLen]), decide_eq_true_eq, h0Val, hgVal]; omega
        have hglt : ltBits (prattSlotG B cert i) (prattSlotN B cert i) = true := by
          rw [ltBits_eq_decide (by rw [hgLen, hnLen]), decide_eq_true_eq, hgVal, hnVal]; exact hgLtN
        have hpowOk : modPowBits B (prattSlotG B cert i)
            (subBits (prattSlotN B cert i) (padWord B [true])) (prattSlotN B cert i) =
            padWord B [true] := by
          have hmp := modPowBits_spec (B := B) (by omega)
            (e := subBits (prattSlotN B cert i) (padWord B [true]))
            (le_of_eq hgLen) (le_of_eq hnLen) (by rw [hnVal]; omega)
          have hinv := wordOfNatLen_natOfWord (modPowBits B (prattSlotG B cert i)
            (subBits (prattSlotN B cert i) (padWord B [true])) (prattSlotN B cert i))
          rw [hmp.1, hmp.2, hgVal, hnM1Val, hnVal, hgPow] at hinv
          exact hinv.symm.trans h1w.symm
        have hfoldGood : ∀ k ≤ B,
            (List.range k).foldl (fun st j =>
              let prod := fstWord st; let ok := (sndWord st).headD false
              let q := prattSlotQ B cert i j; let prod2 := mulBits (2 * B) prod q
              let qGe1 := ltBits (List.replicate B false) q
              let noOv := ltBits prod2 (padWord (2 * B) (prattSlotN B cert i))
              let qOk := (q == padWord B [true]) ||
                (((List.range i).any fun r => prattSlotN B cert r == q) &&
                  !(modPowBits B (prattSlotG B cert i)
                    (divBits B (subBits (prattSlotN B cert i) (padWord B [true])) q)
                    (prattSlotN B cert i) == padWord B [true]))
              pairWord (prod2.take B) [ok && qGe1 && noOv && qOk])
              (pairWord (padWord B [true]) [true]) =
            pairWord (wordOfNatLen B ((fs.take k).prod)) [true] := by
          intro k
          induction k with
          | zero => intro _; simp [h1w]
          | succ k ihk =>
              intro hk
              rw [List.range_succ, List.foldl_append, ihk (by omega), List.foldl_cons,
                List.foldl_nil, fstWord_pairWord, sndWord_pairWord, List.headD_cons]
              have hqEq : prattSlotQ B cert i k = wordOfNatLen B (fs.getD k 1) := by
                rw [hslotQ i hi k (by omega), hget, hentry]
              have hprodDiv : (fs.take (k + 1)).prod ∣ nVal - 1 := by
                rw [← hfsProd]
                have hsp : fs = fs.take (k + 1) ++ fs.drop (k + 1) := (List.take_append_drop _ _).symm
                conv_rhs => rw [hsp, List.prod_append]
                exact dvd_mul_right _ _
              have hprodLt : (fs.take (k + 1)).prod < nVal := by
                have := Nat.le_of_dvd (by omega) hprodDiv; omega
              have hprodPrevLt : (fs.take k).prod < nVal := by
                have hdiv : (fs.take k).prod ∣ nVal - 1 := by
                  rw [← hfsProd]
                  have hsp : fs = fs.take k ++ fs.drop k := (List.take_append_drop _ _).symm
                  conv_rhs => rw [hsp, List.prod_append]
                  exact dvd_mul_right _ _
                have := Nat.le_of_dvd (by omega) hdiv; omega
              have hfkEq : (fs.take (k + 1)).prod = (fs.take k).prod * fs.getD k 1 := by
                by_cases hkf : k < fs.length
                · rw [List.take_succ_eq_append_getElem hkf, List.prod_append, List.prod_singleton]
                  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkf]
                · have hnone : fs[k]? = none := List.getElem?_eq_none (by omega)
                  rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
                  simp only [List.getD_eq_getElem?_getD, hnone, Option.getD_none, Nat.mul_one]
              have hfkLt : fs.getD k 1 < 2 ^ B := by
                by_cases hkf : k < fs.length
                · have hmem : fs[k] ∈ fs := List.getElem_mem hkf
                  have hle : fs[k] ≤ nVal - 1 :=
                    Nat.le_of_dvd (by omega) (by rw [← hfsProd]; exact List.dvd_prod hmem)
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkf, Option.getD_some]; omega
                · have hnone : fs[k]? = none := List.getElem?_eq_none (by omega)
                  simp only [List.getD_eq_getElem?_getD, hnone, Option.getD_none]
                  have h4 : 4 ≤ 2 ^ B := by
                    calc 4 = 2 ^ 2 := by decide
                      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
                  omega
              have hfkGe1 : 1 ≤ fs.getD k 1 := by
                by_cases hkf : k < fs.length
                · have := (hfsSpec fs[k] (List.getElem_mem hkf)).2.1
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkf, Option.getD_some]; omega
                · have hnone : fs[k]? = none := List.getElem?_eq_none (by omega)
                  simp only [List.getD_eq_getElem?_getD, hnone, Option.getD_none, le_rfl]
              have hmulVal : natOfWord (mulBits (2 * B) (wordOfNatLen B (fs.take k).prod)
                  (prattSlotQ B cert i k)) = (fs.take (k + 1)).prod := by
                rw [hqEq, natOfWord_mulBits, natOfWord_wordOfNatLen, natOfWord_wordOfNatLen,
                  Nat.mod_eq_of_lt (Nat.lt_trans hprodPrevLt hnLt), Nat.mod_eq_of_lt hfkLt, ← hfkEq]
                have h2B : 2 ^ B ≤ 2 ^ (2 * B) := Nat.pow_le_pow_right (by omega) (by omega)
                exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.lt_trans hprodLt hnLt) h2B)
              have htakeEq : (mulBits (2 * B) (wordOfNatLen B (fs.take k).prod)
                  (prattSlotQ B cert i k)).take B = wordOfNatLen B (fs.take (k + 1)).prod := by
                have hlen : ((mulBits (2 * B) (wordOfNatLen B (fs.take k).prod)
                    (prattSlotQ B cert i k)).take B).length = B := by
                  simp [mulBits_length]; omega
                have hval : natOfWord ((mulBits (2 * B) (wordOfNatLen B (fs.take k).prod)
                    (prattSlotQ B cert i k)).take B) = (fs.take (k + 1)).prod := by
                  rw [natOfWord_take, hmulVal, Nat.mod_eq_of_lt (Nat.lt_trans hprodLt hnLt)]
                have hinv := wordOfNatLen_natOfWord
                  ((mulBits (2 * B) (wordOfNatLen B (fs.take k).prod) (prattSlotQ B cert i k)).take B)
                rw [hlen, hval] at hinv; exact hinv.symm
              have hqGe1T : ltBits (List.replicate B false) (prattSlotQ B cert i k) = true := by
                rw [hqEq, ltBits_eq_decide (by rw [List.length_replicate, wordOfNatLen_length]),
                  decide_eq_true_eq, h0Val, natOfWord_wordOfNatLen, Nat.mod_eq_of_lt hfkLt]
                omega
              have hnoOvT : ltBits (mulBits (2 * B) (wordOfNatLen B (fs.take k).prod)
                  (prattSlotQ B cert i k)) (padWord (2 * B) (prattSlotN B cert i)) = true := by
                rw [ltBits_eq_decide (by rw [mulBits_length, padWord_length]), decide_eq_true_eq,
                  hmulVal, natOfWord_padWord_eq (by rw [hnLen]; omega), hnVal]
                exact hprodLt
              have hqOkT : ((prattSlotQ B cert i k == padWord B [true]) ||
                  (((List.range i).any fun r => prattSlotN B cert r == prattSlotQ B cert i k) &&
                    !(modPowBits B (prattSlotG B cert i)
                      (divBits B (subBits (prattSlotN B cert i) (padWord B [true]))
                        (prattSlotQ B cert i k))
                      (prattSlotN B cert i) == padWord B [true]))) = true := by
                by_cases hkf : k < fs.length
                · have hfEq : fs.getD k 1 = fs[k] := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkf]
                  rcases hfsSpec fs[k] (List.getElem_mem hkf) with ⟨_, hfGt1, hfNe1, r, hr, hrEq⟩
                  rw [Bool.or_eq_true]; right
                  rw [Bool.and_eq_true]
                  constructor
                  · rw [List.any_eq_true]
                    refine ⟨padN + r, List.mem_range.mpr (by omega), beq_iff_eq.mpr ?_⟩
                    rw [hslotN (padN + r) (by omega), hqEq, hfEq]
                    have hgetR : full[padN + r]'(by rw [hfullLen]; omega) = tr[r] := by simp [full, tr]
                    rw [hgetR, hrEq]
                  · rw [Bool.not_eq_true', beq_eq_false_iff_ne]
                    intro heq1
                    have hqLen : (prattSlotQ B cert i k).length = B := by rw [hqEq, wordOfNatLen_length]
                    have hqVal : natOfWord (prattSlotQ B cert i k) = fs[k] := by
                      rw [hqEq, hfEq, natOfWord_wordOfNatLen, Nat.mod_eq_of_lt (hfEq ▸ hfkLt)]
                    have hdiv := divModBits_spec (B := B) (le_of_eq hnM1Len) (le_of_eq hqLen)
                      (by rw [hqVal]; omega)
                    have hmp := modPowBits_spec (B := B) (by omega)
                      (e := divBits B (subBits (prattSlotN B cert i) (padWord B [true]))
                        (prattSlotQ B cert i k))
                      (le_of_eq hgLen) (le_of_eq hnLen) (by rw [hnVal]; omega)
                    have hv := congrArg natOfWord heq1
                    rw [hmp.2, hgVal, hdiv.2.2.1, hnM1Val, hqVal, hnVal, h1Val] at hv
                    exact hfNe1 hv
                · rw [Bool.or_eq_true]; left
                  have hnone : fs[k]? = none := List.getElem?_eq_none (by omega)
                  rw [hqEq, h1w, beq_iff_eq]; simp only [List.getD_eq_getElem?_getD, hnone, Option.getD_none]
              dsimp only; rw [htakeEq, hqGe1T, hnoOvT, hqOkT]; rfl
        have hfoldB := hfoldGood B le_rfl
        have hfsTake : fs.take B = fs := List.take_of_length_le hfsLen
        rw [hfsTake, hfsProd] at hfoldB
        have hnM1Eq : wordOfNatLen B (nVal - 1) =
            subBits (prattSlotN B cert i) (padWord B [true]) := by
          have hinv := wordOfNatLen_natOfWord (subBits (prattSlotN B cert i) (padWord B [true]))
          rw [hnM1Len, hnM1Val] at hinv; exact hinv
        refine ⟨⟨⟨⟨⟨hgt2, hgt0⟩, hglt⟩, hpowOk⟩, ?_⟩, ?_⟩
        · rw [hfoldB, sndWord_pairWord]; rfl
        · rw [hfoldB, fstWord_pairWord, hnM1Eq]
  · rw [hslotN (2 * B - 1) (by omega)]
    have hgeP : padN ≤ 2 * B - 1 := by
      have : 1 ≤ (prattTree p).length := List.length_pos_of_ne_nil htrNe
      omega
    have hgetLast : full[2 * B - 1]'(by rw [hfullLen]; omega) = tr.getLast! := by
      have hpos : 0 < tr.length := List.length_pos_of_ne_nil htrNe
      have hsub : 2 * B - 1 - padN = tr.length - 1 := by dsimp only [padN, tr] at *; omega
      have h1 : full[2 * B - 1]'(by rw [hfullLen]; omega) = tr[2 * B - 1 - padN]'(by omega) := by
        simp [full, tr, hgeP]
      rw [h1]
      simpa [hsub] using list_getElem_last htrNe
    rw [hgetLast, htrLast, hpadEq (wordOfNatLen_length B p)]

/-- Bertrand prime witness in `(2 ^ (D + 6), 2 ^ (D + 7)]`: guarantees both `p > 2 ^ D`
(zero wrap-around for `#SAT` on `≤ D` variables) and `6 * D ^ 2 ≤ 2 ^ (D + 7)` (soundness `≤ 1/3`). -/
theorem exists_lfkn_prime (D : Nat) :
    ∃ p : Nat, Nat.Prime p ∧ 2 ^ (D + 6) < p ∧ p ≤ 2 ^ (D + 7) := by
  rcases Nat.exists_prime_lt_and_le_two_mul (2 ^ (D + 6)) (by positivity) with ⟨p, hp, hlo, hhi⟩
  refine ⟨p, hp, hlo, ?_⟩
  rw [Nat.pow_succ, Nat.mul_comm]; exact hhi


/-! ## Section 5: Formula Arithmetization, Unary Prefix Parser, and Lagrange Interpolation -/

/-- Algebraic arithmetization of a propositional `Formula v` over any commutative ring `R`:
`.var i ↦ a i`, `.falsum ↦ 0`, `.conj f g ↦ f * g`, `.neg f ↦ 1 - f`. -/
def arithEval {R : Type*} [CommRing R] {v : Nat} : Formula v → (Fin v → R) → R
  | .var i, a => a i
  | .falsum, _ => 0
  | .conj f g, a => arithEval f a * arithEval g a
  | .neg f, a => 1 - arithEval f a

/-- On `{0, 1}` Boolean assignments, `arithEval` agrees exactly with `Formula.eval`. -/
theorem arithEval_bool_eq {R : Type*} [CommRing R] {v : Nat} (f : Formula v) (a : Fin v → Bool) :
    arithEval f (fun i => if a i then (1 : R) else 0) = if f.eval a then 1 else 0 := by
  induction f with
  | var i => rfl
  | falsum => rfl
  | conj f g ihf ihg =>
      simp only [arithEval, Formula.eval, ihf, ihg]
      by_cases h1 : f.eval a = true <;> by_cases h2 : g.eval a = true <;> simp [h1, h2]
  | neg f ih =>
      simp only [arithEval, Formula.eval, ih]
      by_cases h1 : f.eval a = true <;> simp [h1]

/-- Syntactic total-degree upper bound of `arithEval f`. -/
def arithDeg {v : Nat} : Formula v → Nat
  | .var _ => 1
  | .falsum => 0
  | .conj f g => arithDeg f + arithDeg g
  | .neg f => arithDeg f

/-- `arithDeg f` is strictly bounded by `(SATCertificate.encodeBody f).length`. -/
theorem arithDeg_le_encodeBody {v : Nat} (f : Formula v) :
    arithDeg f ≤ (SATCertificate.encodeBody f).length := by
  induction f with
  | var i => simp [arithDeg, SATCertificate.encodeBody, SATCertificate.unary]
  | falsum => simp [arithDeg, SATCertificate.encodeBody]
  | conj f g ihf ihg =>
      simp only [arithDeg, SATCertificate.encodeBody, List.length_append, List.length_cons, List.length_nil]; omega
  | neg f ih =>
      simp only [arithDeg, SATCertificate.encodeBody, List.length_append, List.length_cons, List.length_nil]; omega

/-- Univariate polynomial slice of `arithEval f` in variable `i` over `ZMod p`. -/
noncomputable def arithPoly {p v : Nat} :
    Formula v → Fin v → (Fin v → ZMod p) → Polynomial (ZMod p)
  | .var j, i, a => if j = i then Polynomial.X else Polynomial.C (a j)
  | .falsum, _, _ => 0
  | .conj f g, i, a => arithPoly f i a * arithPoly g i a
  | .neg f, i, a => 1 - arithPoly f i a

/-- Evaluating `arithPoly f i a` at `z` equals `arithEval f (Function.update a i z)`. -/
theorem eval_arithPoly {p v : Nat} (f : Formula v) (i : Fin v) (a : Fin v → ZMod p) (z : ZMod p) :
    (arithPoly f i a).eval z = arithEval f (Function.update a i z) := by
  induction f with
  | var j =>
      by_cases h : j = i
      · subst h; simp [arithPoly, arithEval]
      · simp [arithPoly, arithEval, h]
  | falsum => simp [arithPoly, arithEval]
  | conj f g ihf ihg => simp [arithPoly, arithEval, ihf, ihg]
  | neg f ih => simp [arithPoly, arithEval, ih]

/-- Degree of `arithPoly f i a` is at most `arithDeg f`. -/
theorem natDegree_arithPoly_le {p v : Nat} (f : Formula v) (i : Fin v) (a : Fin v → ZMod p) :
    (arithPoly f i a).natDegree ≤ arithDeg f := by
  induction f with
  | var j =>
      by_cases h : j = i
      · simp only [arithPoly, h, ↓reduceIte, arithDeg]
        exact Polynomial.natDegree_X_le
      · simp only [arithPoly, h, ↓reduceIte, arithDeg, Polynomial.natDegree_C]
        exact Nat.zero_le 1
  | falsum => simp [arithPoly, arithDeg]
  | conj f g ihf ihg =>
      simp only [arithPoly, arithDeg]; exact Nat.le_trans Polynomial.natDegree_mul_le (Nat.add_le_add ihf ihg)
  | neg f ih =>
      simp only [arithPoly, arithDeg]
      have h1 : (1 : Polynomial (ZMod p)).natDegree = 0 := Polynomial.natDegree_one
      have hsub := Polynomial.natDegree_sub_le (1 : Polynomial (ZMod p)) (arithPoly f i a)
      rw [h1] at hsub
      exact Nat.le_trans hsub (max_le (Nat.zero_le _) ih)

/-- Combined assignment for round `i` of LFKN sum-check: prefix `pref` on `0 .. i - 1`,
scalar `z` at coordinate `i`, and Boolean suffix bits `b` on `i + 1 .. v - 1`. -/
def lfknAssign {p v i : Nat} (pref : Fin i → ZMod p) (z : ZMod p)
    (b : Fin (2 ^ (v - (i + 1)))) : Fin v → ZMod p := fun j =>
  if hlt : j.val < i then
    pref ⟨j.val, hlt⟩
  else if j.val = i then
    z
  else
    if (wordOfFin (v - (i + 1)) b).getD (j.val - (i + 1)) false then 1 else 0

/-- Combined assignment at the start of round `i`: prefix `pref` on `0 .. i - 1` and Boolean
suffix bits `b` on `i .. v - 1`. -/
def lfknAssignStart {p v i : Nat} (pref : Fin i → ZMod p)
    (b : Fin (2 ^ (v - i))) : Fin v → ZMod p := fun j =>
  if hlt : j.val < i then
    pref ⟨j.val, hlt⟩
  else
    if (wordOfFin (v - i) b).getD (j.val - i) false then 1 else 0

/-- Sum-check univariate polynomial `g_i(X) = ∑_{b ∈ {0,1}^{v - i - 1}} f(pref, X, b)` over
`ZMod p`. -/
noncomputable def sumPoly {p v : Nat} (f : Formula v) (i : Nat) (hi : i < v)
    (pref : Fin i → ZMod p) : Polynomial (ZMod p) :=
  ∑ b : Fin (2 ^ (v - (i + 1))), arithPoly f ⟨i, hi⟩ (lfknAssign pref 0 b)

/-- Degree of `sumPoly` is at most `arithDeg f`. -/
theorem natDegree_sumPoly_le {p v : Nat} (f : Formula v) (i : Nat) (hi : i < v)
    (pref : Fin i → ZMod p) :
    (sumPoly f i hi pref).natDegree ≤ arithDeg f := by
  unfold sumPoly
  refine Nat.le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]; exact ⟨Nat.zero_le _, fun b _ => natDegree_arithPoly_le f ⟨i, hi⟩ (lfknAssign pref 0 b)⟩

/-- Evaluating `sumPoly f i hi pref` at `z` equals the partial sum over `{0, 1}^{v - i - 1}`. -/
theorem eval_sumPoly {p v : Nat} (f : Formula v) (i : Nat) (hi : i < v)
    (pref : Fin i → ZMod p) (z : ZMod p) :
    (sumPoly f i hi pref).eval z =
      ∑ b : Fin (2 ^ (v - (i + 1))), arithEval f (lfknAssign pref z b) := by
  unfold sumPoly; rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eval_arithPoly]
  congr 1; funext j
  by_cases hj : j = ⟨i, hi⟩
  · subst hj; simp [lfknAssign]
  · have hne : j.val ≠ i := fun h => hj (Fin.ext h)
    simp [Function.update, hj, lfknAssign, hne]

/-- Sum-check consistency identity: `g_i(0) + g_i(1) = H_i(pref)`. -/
theorem sumPoly_zero_add_one {p v : Nat} (f : Formula v) (i : Nat) (hi : i < v)
    (pref : Fin i → ZMod p) :
    (sumPoly f i hi pref).eval 0 + (sumPoly f i hi pref).eval 1 =
      ∑ b : Fin (2 ^ (v - i)), arithEval f (lfknAssignStart pref b) := by
  rw [eval_sumPoly, eval_sumPoly]
  have hsub : v - i = 1 + (v - (i + 1)) := by omega
  let e : Fin (2 ^ 1) × Fin (2 ^ (v - (i + 1))) ≃ Fin (2 ^ (v - i)) :=
    (concatFinEquiv 1 (v - (i + 1))).symm.trans (Equiv.cast (by rw [hsub]))
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have h01 : ∀ g : Fin (2 ^ 1) → ZMod p, ∑ a : Fin (2 ^ 1), g a = g 0 + g 1 := by
    intro g; exact Fin.sum_univ_two (f := g)
  rw [h01]
  congr 1 <;> (refine Finset.sum_congr rfl fun b _ => ?_; congr 1; funext j)
  · have hw : wordOfFin (v - i) (e (0, b)) = false :: wordOfFin (v - (i + 1)) b := by
      simp only [e, Equiv.trans_apply, concatFinEquiv, Equiv.coe_fn_symm_mk]
      rw [wordOfFin_cast hsub.symm, wordOfFin_joinFin]; rfl
    by_cases hlt : j.val < i
    · simp [lfknAssign, lfknAssignStart, hlt]
    · by_cases heq : j.val = i
      · simp [lfknAssign, lfknAssignStart, heq, hw]
      · have hgt : j.val - i = (j.val - (i + 1)) + 1 := by omega
        simp [lfknAssign, lfknAssignStart, hlt, heq, hw, hgt]
  · have hw : wordOfFin (v - i) (e (1, b)) = true :: wordOfFin (v - (i + 1)) b := by
      simp only [e, Equiv.trans_apply, concatFinEquiv, Equiv.coe_fn_symm_mk]
      rw [wordOfFin_cast hsub.symm, wordOfFin_joinFin]; rfl
    by_cases hlt : j.val < i
    · simp [lfknAssign, lfknAssignStart, hlt]
    · by_cases heq : j.val = i
      · simp [lfknAssign, lfknAssignStart, heq, hw]
      · have hgt : j.val - i = (j.val - (i + 1)) + 1 := by omega
        simp [lfknAssign, lfknAssignStart, hlt, heq, hw, hgt]

/-- Zero-wrap-around `#SAT` criterion over `ZMod p`: when `2 ^ v < p`, the modular sum of
`arithEval f` over `{0, 1}^v` vanishes iff `f` is unsatisfiable. -/
theorem sharpSat_zmod_zero_iff {p v : Nat} (hp : 2 ^ v < p) (f : Formula v) :
    (∑ b : Fin (2 ^ v), arithEval f (lfknAssignStart (p := p) (i := 0) Fin.elim0 b) = 0) ↔
      ¬ Satisfiable f := by
  let cnt : Nat := (Finset.univ.filter fun b : Fin (2 ^ v) =>
    f.eval (fun j => (wordOfFin v b).getD j.val false) = true).card
  have hsumEq : (∑ b : Fin (2 ^ v),
      arithEval f (lfknAssignStart (p := p) (i := 0) Fin.elim0 b)) = (cnt : ZMod p) := by
    have hterm : ∀ b : Fin (2 ^ v),
        arithEval f (lfknAssignStart (p := p) (i := 0) Fin.elim0 b) =
          if f.eval (fun j => (wordOfFin v b).getD j.val false) then (1 : ZMod p) else 0 := by
      intro b
      have hfn : lfknAssignStart (p := p) (i := 0) Fin.elim0 b =
          fun j => if (wordOfFin v b).getD j.val false then (1 : ZMod p) else 0 := by
        funext j; simp [lfknAssignStart]
      rw [hfn]; exact arithEval_bool_eq (R := ZMod p) f (fun j => (wordOfFin v b).getD j.val false)
    simp only [hterm, Finset.sum_boole, cnt]
  have hcntLe : cnt ≤ 2 ^ v := by
    simpa [cnt] using Finset.card_le_univ (Finset.univ.filter fun b : Fin (2 ^ v) =>
      f.eval (fun j => (wordOfFin v b).getD j.val false) = true)
  rw [hsumEq]
  have : NeZero p := ⟨by have : 1 ≤ 2 ^ v := Nat.one_le_pow _ _ (by omega); omega⟩
  constructor
  · intro h0 ⟨a, ha⟩
    let w : Word := (List.range v).map fun j => if hj : j < v then a ⟨j, hj⟩ else false
    have hwLen : w.length = v := by simp [w]
    let b := finOfWord v w hwLen
    have hbEq : (fun j : Fin v => (wordOfFin v b).getD j.val false) = a := by
      funext j
      rw [wordOfFin_finOfWord]; simp [w, List.getD_eq_getElem?_getD, j.isLt]
    have hmem : b ∈ Finset.univ.filter fun b : Fin (2 ^ v) =>
        f.eval (fun j => (wordOfFin v b).getD j.val false) = true := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hbEq]; exact ha
    have hcntPos : 0 < cnt := Finset.card_pos.mpr ⟨b, hmem⟩; have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  · intro hunsat
    have h0 : cnt = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro b _ hsat
      exact hunsat ⟨fun j => (wordOfFin v b).getD j.val false, hsat⟩
    rw [h0]; simp

private def parseUnaryStep (st : Word) (_ : Nat) : Word :=
  let done := (fstWord st).headD false; let r1 := sndWord st
  let ok := (fstWord r1).headD false; let r2 := sndWord r1; let cnt := fstWord r2; let rem := sndWord r2
  if done then
    st
  else
    match rem with
    | [] => pairWord [true] (pairWord [false] (pairWord cnt []))
    | false :: rest => pairWord [true] (pairWord [true] (pairWord cnt rest))
    | true :: rest => pairWord [false] (pairWord [ok] (pairWord (true :: cnt) rest))

/-- Parses a leading `SATCertificate.unary n` prefix in `CorePolyTimeFn`, returning
`pairWord [ok] (pairWord (unaryWord n) rest)`. -/
def parseUnaryW (xs : Word) : Word :=
  let res := (List.range (xs.length + 1)).foldl parseUnaryStep
    (pairWord [false] (pairWord [false] (pairWord [] xs)))
  sndWord res

private theorem parseUnaryStep_prefix :
    ∀ (k : Nat) (acc rest : Word),
      (List.range k).foldl parseUnaryStep
        (pairWord [false] (pairWord [false] (pairWord acc (List.replicate k true ++ rest)))) =
      pairWord [false] (pairWord [false] (pairWord (List.replicate k true ++ acc) rest))
  | 0, acc, rest => by simp
  | k + 1, acc, rest => by
      have hrep : List.replicate (k + 1) true ++ rest = true :: (List.replicate k true ++ rest) := by
        simp [List.replicate_succ]
      rw [hrep, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      have hstep : parseUnaryStep
          (pairWord [false] (pairWord [false] (pairWord acc (true :: (List.replicate k true ++ rest))))) 0 =
          pairWord [false] (pairWord [false] (pairWord (true :: acc) (List.replicate k true ++ rest))) := by
        simp only [parseUnaryStep, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
          Bool.false_eq_true, ↓reduceIte]
      rw [hstep]
      have hfold : (List.range k).foldl (fun a b => parseUnaryStep a (b + 1))
          (pairWord [false] (pairWord [false] (pairWord (true :: acc) (List.replicate k true ++ rest)))) =
        (List.range k).foldl parseUnaryStep
          (pairWord [false] (pairWord [false] (pairWord (true :: acc) (List.replicate k true ++ rest)))) := by
        rfl
      rw [hfold, parseUnaryStep_prefix k (true :: acc) rest]
      have hcat : List.replicate k true ++ true :: acc = List.replicate (k + 1) true ++ acc := by
        rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']
      rw [hcat]

private theorem parseUnaryStep_done (m : Nat) (ok : Bool) (cnt rest : Word) :
    (List.range m).foldl parseUnaryStep (pairWord [true] (pairWord [ok] (pairWord cnt rest))) =
      pairWord [true] (pairWord [ok] (pairWord cnt rest)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
      simp [parseUnaryStep, fstWord_pairWord]

/-- Exact specification of `parseUnaryW` on `SATCertificate.unary n ++ rest`. -/
theorem parseUnaryW_append (n : Nat) (rest : Word) :
    parseUnaryW (SATCertificate.unary n ++ rest) = pairWord [true] (pairWord (unaryWord n) rest) := by
  have hlen : (SATCertificate.unary n ++ rest).length + 1 = n + 1 + (rest.length + 1) := by
    simp [SATCertificate.unary]; omega
  unfold parseUnaryW; rw [hlen, List.range_add, List.foldl_append]
  have h1 : (List.range (n + 1)).foldl parseUnaryStep
      (pairWord [false] (pairWord [false] (pairWord [] (SATCertificate.unary n ++ rest)))) =
      pairWord [true] (pairWord [true] (pairWord (unaryWord n) rest)) := by
    rw [List.range_succ, List.foldl_append]; have hpre := parseUnaryStep_prefix n [] (false :: rest)
    simp only [SATCertificate.unary, List.append_assoc, List.cons_append, List.nil_append] at hpre ⊢
    rw [hpre, List.foldl_cons, List.foldl_nil]; simp [parseUnaryStep, fstWord_pairWord, sndWord_pairWord, unaryWord]
  rw [h1]
  have h2 : (List.map (fun x => n + 1 + x) (List.range (rest.length + 1))).foldl parseUnaryStep
      (pairWord [true] (pairWord [true] (pairWord (unaryWord n) rest))) =
      pairWord [true] (pairWord [true] (pairWord (unaryWord n) rest)) := by
    rw [List.foldl_map]; exact parseUnaryStep_done (rest.length + 1) true (unaryWord n) rest
  rw [h2, sndWord_pairWord]

/-- Soundness of `parseUnaryW`: if `ok = true`, then `xs = SATCertificate.unary n ++ rest`. -/
theorem parseUnaryW_sound {xs : Word} (hok : (fstWord (parseUnaryW xs)).headD false = true) :
    xs = SATCertificate.unary (fstWord (sndWord (parseUnaryW xs))).length ++
      sndWord (sndWord (parseUnaryW xs)) := by
  have hinv : ∀ k (done ok : Bool) (cnt rem : Word),
      (done = false → ok = false) →
      let res := (List.range k).foldl parseUnaryStep
        (pairWord [done] (pairWord [ok] (pairWord cnt rem)))
      ((fstWord (sndWord res)).headD false = true →
        (done = true → ok = true ∧ cnt = fstWord (sndWord (sndWord res)) ∧
          rem = sndWord (sndWord (sndWord res))) ∧
        (done = false → ∃ m : Nat,
          rem = SATCertificate.unary m ++ sndWord (sndWord (sndWord res)) ∧
          (fstWord (sndWord (sndWord res))).length = cnt.length + m)) := by
    intro k
    induction k with
    | zero =>
        intro done ok cnt rem hdo
        simp only [List.range_zero, List.foldl_nil, sndWord_pairWord, fstWord_pairWord, List.headD_cons]; intro hT
        exact ⟨fun _ => ⟨hT, trivial, trivial⟩, fun hd => by have := hdo hd; rw [this] at hT; cases hT⟩
    | succ k ih =>
        intro done ok cnt rem hdo
        rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
        have hdrop : ∀ st, (List.range k).foldl (fun a b => parseUnaryStep a (b + 1)) st =
            (List.range k).foldl parseUnaryStep st := fun _ => rfl
        rw [hdrop]
        cases done with
        | true =>
            simp only [parseUnaryStep, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
              ↓reduceIte, parseUnaryStep_done]
            intro hT
            exact ⟨fun _ => ⟨hT, trivial, trivial⟩, fun h => by cases h⟩
        | false =>
            cases rem with
            | nil =>
                simp only [parseUnaryStep, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
                  Bool.false_eq_true, ↓reduceIte, parseUnaryStep_done]
                intro hF; cases hF
            | cons b bs =>
                cases b with
                | false =>
                    simp only [parseUnaryStep, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
                      Bool.false_eq_true, ↓reduceIte, parseUnaryStep_done]
                    intro _
                    exact ⟨(fun h => by cases h), fun _ => ⟨0, by simp [SATCertificate.unary], by simp⟩⟩
                | true =>
                    simp only [parseUnaryStep, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
                      Bool.false_eq_true, ↓reduceIte]
                    intro hT; have ih' := (ih false ok (true :: cnt) bs hdo hT).2 rfl
                    rcases ih' with ⟨m, hrem, hlen⟩
                    refine ⟨(fun h => by cases h), fun _ => ⟨m + 1, ?_, ?_⟩⟩
                    · simp only [SATCertificate.unary, List.replicate_succ, List.cons_append]
                      exact congrArg (List.cons true) hrem
                    · simp only [List.length_cons] at hlen; omega
  rcases (hinv (xs.length + 1) false false [] xs (fun _ => rfl) hok).2 rfl with ⟨m, hrem, hlen⟩
  simp only [List.length_nil, Nat.zero_add] at hlen
  unfold parseUnaryW; dsimp only; rw [hlen]; exact hrem

/-- Certified `CorePolyTimeFn` computability of `parseUnaryW`. -/
theorem core_parseUnaryW {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => parseUnaryW (f x)) := by
  rcases core_length_bound hf with ⟨cF, kF, hF⟩
  have hstep : CorePolyTimeFn (fun q => parseUnaryStep (fstWord (sndWord q)) (sndWord (sndWord q)).length) := by
    have hst := core_fst_of core_snd; have hdone := core_headDefFalse (core_fst_of hst)
    have hr1 := core_snd_of hst; have hok := core_headDefFalse (core_fst_of hr1)
    have hr2 := core_snd_of hr1; have hcnt := core_fst_of hr2
    have hrem := core_snd_of hr2; have hnil := core_isEmpty hrem
    have hhd := core_headDefFalse hrem; have htl := core_tailW_of hrem
    have hconsB := core_iteBool hhd
      (core_pair (core_const [false]) (core_pair hok (core_pair (core_consBit_of hcnt true) htl)))
      (core_pair (core_const [true]) (core_pair (core_const [true]) (core_pair hcnt htl)))
    have hnotDone := core_iteBool hnil
      (core_pair (core_const [true]) (core_pair (core_const [false]) (core_pair hcnt (core_const []))))
      hconsB
    exact (core_iteBool hdone hst hnotDone).of_eq fun q => by
      simp only [parseUnaryStep]
      cases (fstWord (fstWord (sndWord q))).headD false with
      | true => rfl
      | false =>
          cases sndWord (sndWord (sndWord (fstWord (sndWord q)))) with
          | nil => rfl
          | cons b bs => cases b <;> rfl
  have hlenBound : ∀ (xs : Word) (k : Nat),
      ∃ done ok cnt rem,
        (List.range k).foldl parseUnaryStep (pairWord [false] (pairWord [false] (pairWord [] xs))) =
          pairWord [done] (pairWord [ok] (pairWord cnt rem)) ∧
        cnt.length + rem.length ≤ xs.length := by
    intro xs k
    induction k with
    | zero => exact ⟨false, false, [], xs, rfl, by simp⟩
    | succ k ih =>
        rcases ih with ⟨done, ok, cnt, rem, hrep, hsum⟩
        rw [List.range_succ, List.foldl_append, hrep, List.foldl_cons, List.foldl_nil]
        simp only [parseUnaryStep, fstWord_pairWord, sndWord_pairWord, List.headD_cons]
        cases done with
        | true => exact ⟨true, ok, cnt, rem, rfl, hsum⟩
        | false =>
            cases rem with
            | nil => exact ⟨true, false, cnt, [], rfl, by simp at hsum ⊢; omega⟩
            | cons b bs =>
                cases b with
                | false => exact ⟨true, true, cnt, bs, rfl, by simp at hsum ⊢; omega⟩
                | true => exact ⟨false, ok, true :: cnt, bs, rfl, by simp at hsum ⊢; omega⟩
  have hfold := core_rangeFold (nFn := fun x => true :: f x)
    (initFn := fun x => pairWord [false] (pairWord [false] (pairWord [] (f x))))
    (step := fun _ st j => parseUnaryStep st j)
    (core_consBit_of hf true)
    (core_pair (core_const [false]) (core_pair (core_const [false]) (core_pair (core_const []) hf)))
    hstep (2 * cF + 10) kF (fun x j _ => by
      rcases hlenBound (f x) j with ⟨done, ok, cnt, rem, hrep, hsum⟩
      rw [hrep, pairWord_length, pairWord_length, pairWord_length, List.length_singleton, List.length_singleton]
      have h1 : 1 ≤ (x.length + 1) ^ kF := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have := hF x
      nlinarith)
  exact (core_snd_of hfold).of_eq fun x => by simp [parseUnaryW]

/-- Monotonicity bound on `parseUnaryW`: the decoded unary count never exceeds the input length. -/
theorem parseUnaryW_cnt_le (xs : Word) :
    (fstWord (sndWord (parseUnaryW xs))).length ≤ xs.length := by
  have hinv : ∀ (k : Nat) (done ok : Bool) (cnt rem : Word),
      let res := (List.range k).foldl parseUnaryStep
        (pairWord [done] (pairWord [ok] (pairWord cnt rem)))
      (fstWord (sndWord (sndWord res))).length ≤ cnt.length + rem.length := by
    intro k
    induction k with
    | zero => intro done ok cnt rem; simp [fstWord_pairWord, sndWord_pairWord]
    | succ k ih =>
        intro done ok cnt rem; rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
        have hdrop : ∀ st, (List.range k).foldl (fun a b => parseUnaryStep a (b + 1)) st =
            (List.range k).foldl parseUnaryStep st := fun _ => rfl
        rw [hdrop]
        cases done with
        | true =>
            simp only [parseUnaryStep, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
              ↓reduceIte, parseUnaryStep_done]
            omega
        | false =>
            cases rem with
            | nil =>
                simp only [parseUnaryStep, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
                  Bool.false_eq_true, ↓reduceIte, parseUnaryStep_done]
                omega
            | cons b bs =>
                cases b with
                | false =>
                    simp only [parseUnaryStep, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
                      Bool.false_eq_true, ↓reduceIte, parseUnaryStep_done, List.length_cons]
                    omega
                | true =>
                    simp only [parseUnaryStep, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
                      Bool.false_eq_true, ↓reduceIte]
                    have h := ih false ok (true :: cnt) bs
                    simp only [List.length_cons] at h ⊢
                    omega
  have h := hinv (xs.length + 1) false false [] xs
  simpa [parseUnaryW] using h

/-- Exact degree-`≤ D` Lagrange interpolating polynomial over `ZMod p` matching `y` at
`0, 1, ..., D`. -/
noncomputable def lagrangePoly (p D : Nat) (y : Fin (D + 1) → ZMod p) : Polynomial (ZMod p) :=
  ∑ t : Fin (D + 1),
    Polynomial.C (y t) *
      ∏ s ∈ Finset.univ.erase t,
        Polynomial.C (((t.val : ZMod p) - (s.val : ZMod p))⁻¹) *
          (Polynomial.X - Polynomial.C (s.val : ZMod p))

/-- Degree of `lagrangePoly p D y` is at most `D`. -/
theorem natDegree_lagrangePoly_le (p D : Nat) (y : Fin (D + 1) → ZMod p) :
    (lagrangePoly p D y).natDegree ≤ D := by
  unfold lagrangePoly
  refine Nat.le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le D, fun t _ => ?_⟩
  refine Nat.le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_C, Nat.zero_add]
  refine Nat.le_trans (Polynomial.natDegree_prod_le (Finset.univ.erase t)
    (fun s => Polynomial.C (((t.val : ZMod p) - (s.val : ZMod p))⁻¹) *
      (Polynomial.X - Polynomial.C (s.val : ZMod p)))) ?_
  have hterm : ∀ s ∈ Finset.univ.erase t,
      (Polynomial.C (((t.val : ZMod p) - (s.val : ZMod p))⁻¹) *
        (Polynomial.X - Polynomial.C (s.val : ZMod p))).natDegree ≤ 1 := by
    intro s _
    refine Nat.le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, Nat.zero_add]
    exact Nat.le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le Polynomial.natDegree_X_le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1))
  refine Nat.le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ t),
    Finset.card_univ, Fintype.card_fin]
  omega

/-- Interpolation identity: for prime `p > D`, `(lagrangePoly p D y).eval t = y t` for all
`t : Fin (D + 1)`. -/
theorem eval_lagrangePoly_nat {p D : Nat} [Fact (Nat.Prime p)] (hDp : D < p)
    (y : Fin (D + 1) → ZMod p) (k : Fin (D + 1)) :
    (lagrangePoly p D y).eval (k.val : ZMod p) = y k := by
  unfold lagrangePoly; rw [Polynomial.eval_finsetSum]
  have hsingle : ∀ t : Fin (D + 1),
      (Polynomial.C (y t) * ∏ s ∈ Finset.univ.erase t,
        Polynomial.C (((t.val : ZMod p) - (s.val : ZMod p))⁻¹) *
          (Polynomial.X - Polynomial.C (s.val : ZMod p))).eval (k.val : ZMod p) =
      if t = k then y k else 0 := by
    intro t; rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    by_cases htk : t = k
    · subst htk
      simp only [↓reduceIte]
      have hprod1 : ∏ s ∈ Finset.univ.erase t,
          (Polynomial.C (((t.val : ZMod p) - (s.val : ZMod p))⁻¹) *
            (Polynomial.X - Polynomial.C (s.val : ZMod p))).eval (t.val : ZMod p) = 1 := by
        refine Finset.prod_eq_one fun s hs => ?_
        have hne : s ≠ t := (Finset.mem_erase.mp hs).1
        have hneZ : (t.val : ZMod p) - (s.val : ZMod p) ≠ 0 := by
          intro h0
          have heq : (t.val : ZMod p) = (s.val : ZMod p) := sub_eq_zero.mp h0
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
          exact hne (Fin.ext hv.symm)
        simp [inv_mul_cancel₀ hneZ]
      rw [hprod1, mul_one]
    · simp only [htk, ↓reduceIte]
      have hmem : k ∈ Finset.univ.erase t := Finset.mem_erase.mpr ⟨Ne.symm htk, Finset.mem_univ k⟩
      have hprod0 : ∏ s ∈ Finset.univ.erase t,
          (Polynomial.C (((t.val : ZMod p) - (s.val : ZMod p))⁻¹) *
            (Polynomial.X - Polynomial.C (s.val : ZMod p))).eval (k.val : ZMod p) = 0 :=
        Finset.prod_eq_zero hmem (by simp)
      rw [hprod0, mul_zero]
  rw [Finset.sum_congr rfl fun t _ => hsingle t]; simp

/-- Uniqueness of degree-`≤ D` interpolation over the prime field `ZMod p` (`D < p`). -/
theorem lagrangePoly_eq_of_natDegree_le {p D : Nat} [Fact (Nat.Prime p)] (hDp : D < p)
    {P : Polynomial (ZMod p)} (hdeg : P.natDegree ≤ D) (y : Fin (D + 1) → ZMod p)
    (heq : ∀ k : Fin (D + 1), P.eval (k.val : ZMod p) = y k) :
    lagrangePoly p D y = P := by
  by_contra hne
  have hsubNe : P - lagrangePoly p D y ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hsubDeg : (P - lagrangePoly p D y).natDegree ≤ D :=
    Nat.le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg (natDegree_lagrangePoly_le p D y))
  let pts : Finset (ZMod p) := Finset.univ.image (fun k : Fin (D + 1) => (k.val : ZMod p))
  have hptsCard : pts.card = D + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext hv),
      Finset.card_univ, Fintype.card_fin]
  have hsub : pts ⊆ (P - lagrangePoly p D y).roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsubNe]
    simp [Polynomial.IsRoot, heq k, eval_lagrangePoly_nat hDp y k]
  have hle1 : D + 1 ≤ (P - lagrangePoly p D y).roots.toFinset.card := by
    rw [← hptsCard]; exact Finset.card_le_card hsub
  have hle2 := Multiset.toFinset_card_le (P - lagrangePoly p D y).roots
  have hle3 := Polynomial.card_roots' (P - lagrangePoly p D y); omega


/-- Each residue class modulo `p > 2 ^ (D + 6)` has at most two preimages in `Fin (2 ^ (D + 7))`. -/
theorem lfkn_fiber_le_two {p D : Nat} (hlo : 2 ^ (D + 6) < p) (z : ZMod p) :
    (Finset.univ.filter fun r : Fin (2 ^ (D + 7)) => (r.val : ZMod p) = z).card ≤ 2 := by
  have hpPos : 0 < p := by have := Nat.two_pow_pos (D + 6); omega
  have : NeZero p := ⟨by omega⟩
  have h2p : 2 ^ (D + 7) < 2 * p := by rw [Nat.pow_succ]; omega
  let S : Finset (Fin (2 ^ (D + 7))) :=
    (Finset.univ.filter fun r : Fin (2 ^ (D + 7)) => r.val = z.val ∨ r.val = z.val + p)
  have hsub : (Finset.univ.filter fun r : Fin (2 ^ (D + 7)) => (r.val : ZMod p) = z) ⊆ S := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hmod : r.val % p = z.val := by
      have hv := congrArg ZMod.val hr
      rwa [ZMod.val_natCast] at hv
    have hdiv : r.val = p * (r.val / p) + r.val % p := (Nat.div_add_mod r.val p).symm
    have hq : r.val / p < 2 := by
      by_contra hge
      have h2 : 2 ≤ r.val / p := by omega
      have hmul : 2 * p ≤ p * (r.val / p) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left p h2
      have hdiv' : p * (r.val / p) ≤ r.val := Nat.mul_div_le r.val p
      have hlt := Nat.lt_of_le_of_lt (Nat.le_trans hmul hdiv') r.isLt; omega
    cases hq0 : r.val / p with
    | zero => left; rw [hdiv, hq0, hmod]; omega
    | succ k =>
        right
        have hk : k = 0 := by omega
        rw [hdiv, hq0, hk, hmod]; omega
  have hS : S.card ≤ 2 := by
    let f2 : Fin 2 → Nat := fun j => if j.val = 0 then z.val else z.val + p
    have himg : (S.image Fin.val) ⊆ Finset.univ.image f2 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rcases hr with h0 | h1
      · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [f2, h0]⟩
      · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp [f2, h1]⟩
    calc S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
      _ ≤ (Finset.univ.image f2).card := Finset.card_le_card himg
      _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_image_le
      _ = 2 := by simp
  exact Nat.le_trans (Finset.card_le_card hsub) hS

/-- A nonzero degree-`≤ D` polynomial over `ZMod p` vanishes on at most `2 * D` points of `Fin (2 ^ (D + 7))`. -/
theorem lfkn_roots_fin_card_le {p D : Nat} [Fact (Nat.Prime p)]
    (hlo : 2 ^ (D + 6) < p) {Q : Polynomial (ZMod p)} (hne : Q ≠ 0) (hdeg : Q.natDegree ≤ D) :
    (Finset.univ.filter fun r : Fin (2 ^ (D + 7)) => Q.eval (r.val : ZMod p) = 0).card ≤ 2 * D := by
  have hsub : (Finset.univ.filter fun r : Fin (2 ^ (D + 7)) => Q.eval (r.val : ZMod p) = 0) ⊆
      Q.roots.toFinset.biUnion (fun z => Finset.univ.filter fun r : Fin (2 ^ (D + 7)) => (r.val : ZMod p) = z) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    refine Finset.mem_biUnion.mpr ⟨(r.val : ZMod p), ?_, by simp⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]; exact hr
  calc (Finset.univ.filter fun r : Fin (2 ^ (D + 7)) => Q.eval (r.val : ZMod p) = 0).card
      ≤ (Q.roots.toFinset.biUnion
          (fun z => Finset.univ.filter fun r : Fin (2 ^ (D + 7)) => (r.val : ZMod p) = z)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ z ∈ Q.roots.toFinset, (Finset.univ.filter fun r : Fin (2 ^ (D + 7)) => (r.val : ZMod p) = z).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ Q.roots.toFinset, 2 := Finset.sum_le_sum fun z _ => lfkn_fiber_le_two hlo z
    _ = 2 * Q.roots.toFinset.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ 2 * Q.roots.card := Nat.mul_le_mul_left 2 (Multiset.toFinset_card_le _)
    _ ≤ 2 * Q.natDegree := Nat.mul_le_mul_left 2 (Polynomial.card_roots' Q)
    _ ≤ 2 * D := Nat.mul_le_mul_left 2 hdeg

/-- Arithmetic soundness slack bound `6 * D ^ 2 ≤ 2 ^ (D + 7)` for all `D : Nat`. -/
theorem lfkn_6D2_le_pow (D : Nat) : 6 * D ^ 2 ≤ 2 ^ (D + 7) := by
  induction D with
  | zero => decide
  | succ D ih =>
      by_cases h : D < 4
      · interval_cases D <;> decide
      · have hpow : 2 ^ (D + 1 + 7) = 2 * 2 ^ (D + 7) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow]; nlinarith

/-- Reindexing identity relating `lfknAssignStart` at `i = v - v` to `i = 0`. -/
theorem sum_lfknAssignStart_zero {p v : Nat} (f : Formula v) (pref : Fin (v - v) → ZMod p) :
    (∑ b : Fin (2 ^ v), arithEval f (lfknAssignStart (i := v - v) pref
      (Equiv.cast (by rw [show v - (v - v) = v by omega]) b))) =
      ∑ b : Fin (2 ^ v), arithEval f (lfknAssignStart (p := p) (i := 0) Fin.elim0 b) := by
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1; funext j
  unfold lfknAssignStart
  simp only [show ¬ j.val < 0 by omega, ↓reduceDIte, Nat.sub_self, Nat.sub_zero]
  rw [wordOfFin_cast (by omega : v = v - (v - v))]

/-- Splits a `dMax`-tuple into its first `v` coordinates and trailing `dMax - v` coordinates. -/
def finSplitArrowEquiv (v dMax M : Nat) (hv : v ≤ dMax) :
    (Fin dMax → Fin M) ≃ (Fin v → Fin M) × (Fin (dMax - v) → Fin M) where
  toFun g := (fun i => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt hv⟩, fun j => g ⟨v + j.val, by omega⟩)
  invFun p t := if h : t.val < v then p.1 ⟨t.val, h⟩ else p.2 ⟨t.val - v, by omega⟩
  left_inv g := by
    funext t; dsimp only; split_ifs with h
    · rfl
    · congr 1; ext; dsimp; omega
  right_inv p := by
    ext i
    · simp [i.isLt]
    · simp [show ¬ v + i.val < v by omega]

end PNP.Vino05WinWinCollapseAndKannanCore
