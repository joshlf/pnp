/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CuttingPlanesWordArith
import PNP.IdealProofSystemCore
import PNP.PV1BoundedArithmetic
import PNP.BellantoniCookFPCharacterization
import Mathlib.Tactic.Ring

/-!
# Constructive Univariate Fundamental Theorem of Algebra & Circuit Extraction in `S¹₂`

This module formalizes Sections 3.1–3.3 of Albert Atserias and Iddo Tzameret,
*Feasibly Constructive Proof of Schwartz–Zippel Lemma and the Complexity of Finding Hitting Sets*
(STOC '25, pp. 1031–1042, `doi:10.1145/3717823.3718276`; ECCC TR24-174):

1. **Bit-Complexity & `UniPoly(d, s)` (`Section 1`):**
   Connects `PV1BoundedArithmetic.bitLen` (`|x| = ⌈log₂(x + 1)⌉`) to exact `Int` coefficient
   bit-complexity (`intBitLen z ≤ s ↔ z.natAbs < 2 ^ s`) and canonical binary encodings
   (`encodeNatB`, `encodeIntB`) from `PNP.CuttingPlanesWordArith`.
2. **Exact Backward Synthetic Division & Lemma 3.4 / Claims 3.5–3.7 (`Section 2`):**
   Formalizes the inverse coefficient recurrence `b_k = 0`, `b_{k-i} = a_{k-i+1} + b_{k-i+1} v`,
   the bit-length recurrence `s_{k-1} = s_k + k|q| + |k| ≤ s + d²|q| + d²`, Claims 3.5–3.7
   (`synthDiv_inUniPolyS`, `synthDiv_nonzero`, `synthDiv_factor_identity`), a concrete non-root
   remainder check (`synthDiv_nonroot_remainder_neg_two`), and **Lemma 3.4**
   (`at25_lemma34_univariate_fta_surj`): the sorted root enumerator `h_{P,q} : [d] → S_q ∪ {q}` is
   surjective onto `Z_{P,q}` for every nonzero `P ∈ UniPoly(d)`.
3. **Univariate Circuit Coefficient Extraction `polynomial(C, d)` (Lemma 3.8) & Addition-Chain
   Bit-Bound Repair (`Section 3`):**
   Formalizes AT25 syntactic degree (`const`/`var` degree `1`, `+` takes `max`, `×` adds) and
   gate-by-gate coefficient extraction `extractUniPoly C d`. Proves the repaired polynomial
   bit-complexity invariant `s_u ≤ (u + 2 + s + |d + 1|)(2 d_u - 1)`
   (`extractUniPoly_repaired_bit_bound`), gives an explicit `u = 3` addition-chain counterexample
   showing why the printed bound `(s + |d + 1|)(2 d_u - 1)` fails
   (`at25_erratum_addition_chain_refutation`), and proves **Lemma 3.8**
   (`at25_lemma38_univariate_coeff_extraction`): `evalUniPoly (extractUniPoly C d) z = C.eval (fun _ => z)`.
4. **Clocked `CorePolyTimeFn` / `BMPolyTimeFn` / `PV₁` / `S¹₂` Realizers (`Section 4`):**
   Constructs concrete self-delimiting binary word codecs (`encodeUniPolyW`, `encodeAlgGateW`,
   `encodeAlgCircuitW`) and proves genuinely clocked `CorePolyTimeFn` (hence physical
   `BinaryMachine` `BMPolyTimeFn`, Cobham `InPV1Func`, and `S12Sigma1bWitnessableFn`) witnesses for
   `evalUniPolyW`, `uniRootEnumW` (`h_{P,q}`), and degree-guarded `extractUniPolyW`
   (`polynomial(C, d)`), using the repaired bit-complexity bound directly as the polynomial loop
   invariant.

## Scope Notes

- **Syntactic versus standard-model / clocked-realizer statements.** Following
  `PNP.APC1ApproxCountingCore`, every clocked `PV` function here is proved directly in
  `CorePolyTimeFn` / `BMPolyTimeFn` and lifted to `InPV1Func` and `S12Sigma1bWitnessableFn` via
  `PNP.BellantoniCookFPCharacterization` (zero unclocked arbitrary-function carriers). The
  univariate FTA induction (`Lemma 3.4`) and circuit-extraction correctness (`Lemma 3.8`) are
  established in the standard model with explicit polynomial bit-complexity recurrences matching
  the `Π₁ᵇ-PIND` / quantifier-free induction arguments of Atserias–Tzameret §§3.2–3.3; full
  syntactic `FullS12Proof` proof-tree compilation of integer polynomial arithmetic inside
  `BussForm` is not carried out here.
- **Axioms.** This module is constructive over `[propext, Quot.sound]` (zero `Classical.choice`,
  verified by `PNP.Audit.checkModules`).
-/

set_option autoImplicit false

namespace PNP.AT25ConstructiveUnivariateFTAS12Core

open PNP.PV1BoundedArithmetic
open PNP.IdealProofSystem
open PNP.HeytingRefutationLattice
  (fstWord sndWord pairWord unpairWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le unpairWord_pairWord)
open PNP.HeytingFPBinaryBridge
open PNP.DAGResolutionWordCore (encodePairList encodePairList_length_le)
open PNP.CuttingPlanesWordArith hiding
  core_fst_of core_snd_of core_tailW_of core_isNil_of core_consBit_of
open PNP.BellantoniCookFPCharacterization
  (InPV1Func S12Sigma1bWitnessableFn bellantoni_cook_fp_equivalence
    inPV1Func_iff_s12Sigma1bWitnessableFn)

/-- Binary word alias (`List Bool`) shared with `CuttingPlanesWordArith` and `HeytingFPBinaryBridge`. -/
abbrev BWord := PNP.SATCertificate.Word

/-! ## Section 1: Bit-Length, `Int` Coefficient Complexity, and `UniPoly(d, s)` -/

/-- Exact bit-complexity `|z| = bitLen z.natAbs` of a signed integer `z : ℤ`. -/
def intBitLen (z : ℤ) : Nat :=
  bitLen z.natAbs

/-- `bitLen n = 0` iff `n = 0`. -/
theorem bitLen_eq_zero_iff (n : Nat) : bitLen n = 0 ↔ n = 0 := by
  cases n with
  | zero => simp
  | succ m =>
      rw [bitLen_pos (Nat.succ_ne_zero m)]
      simp

/-- Every `n : Nat` satisfies `bitLen n ≤ n`. -/
theorem bitLen_le_self (n : Nat) : bitLen n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => simp
      | succ m =>
          have hpos : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 :=
            bitLen_pos (Nat.succ_ne_zero m)
          have hsub : bitLen ((m + 1) / 2) ≤ (m + 1) / 2 :=
            ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide))
          omega

/-- Monotonicity of `bitLen`: `a ≤ b → bitLen a ≤ bitLen b`. -/
theorem bitLen_mono {a b : Nat} (h : a ≤ b) : bitLen a ≤ bitLen b := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
      cases a with
      | zero => simp
      | succ a' =>
          cases b with
          | zero => omega
          | succ b' =>
              rw [bitLen_pos (Nat.succ_ne_zero a'), bitLen_pos (Nat.succ_ne_zero b')]
              have hdiv : (a' + 1) / 2 ≤ (b' + 1) / 2 := Nat.div_le_div_right h
              have hlt : (b' + 1) / 2 < b' + 1 := Nat.div_lt_self (Nat.succ_pos b') (by decide)
              exact Nat.succ_le_succ (ih _ hlt hdiv)

/-- Exact characterization `bitLen n ≤ s ↔ n < 2 ^ s`. -/
theorem bitLen_le_iff_lt_two_pow (n s : Nat) : bitLen n ≤ s ↔ n < 2 ^ s := by
  constructor
  · intro h
    exact Nat.lt_of_lt_of_le (lt_two_pow_bitLen n) (Nat.pow_le_pow_right (by decide) h)
  · intro h
    induction s generalizing n with
    | zero =>
        have hn : n = 0 := by simp at h; omega
        subst hn; simp
    | succ s ih =>
        cases n with
        | zero => simp
        | succ m =>
            rw [bitLen_pos (Nat.succ_ne_zero m)]
            rw [Nat.pow_succ] at h
            exact Nat.succ_le_succ (ih ((m + 1) / 2) (by omega))

/-- Exact characterization `intBitLen z ≤ s ↔ z.natAbs < 2 ^ s`. -/
theorem intBitLen_le_iff_natAbs_lt_two_pow (z : ℤ) (s : Nat) :
    intBitLen z ≤ s ↔ z.natAbs < 2 ^ s :=
  bitLen_le_iff_lt_two_pow z.natAbs s

/-- Exact bit-length of `2 ^ k` is `k + 1`. -/
theorem bitLen_two_pow (k : Nat) : bitLen (2 ^ k) = k + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hne : 2 ^ (k + 1) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
      rw [bitLen_pos hne, Nat.pow_succ, Nat.mul_div_cancel _ (by decide), ih]

/-- Addition bit-length bound: `bitLen (a + b) ≤ max (bitLen a) (bitLen b) + 1`. -/
theorem bitLen_add_le (a b : Nat) : bitLen (a + b) ≤ max (bitLen a) (bitLen b) + 1 := by
  rw [bitLen_le_iff_lt_two_pow, Nat.pow_succ]
  have ha : a < 2 ^ max (bitLen a) (bitLen b) :=
    (bitLen_le_iff_lt_two_pow a _).mp (le_max_left _ _)
  have hb : b < 2 ^ max (bitLen a) (bitLen b) :=
    (bitLen_le_iff_lt_two_pow b _).mp (le_max_right _ _)
  omega

/-- Multiplication bit-length bound: `bitLen (a * b) ≤ bitLen a + bitLen b`. -/
theorem bitLen_mul_le (a b : Nat) : bitLen (a * b) ≤ bitLen a + bitLen b := by
  rw [bitLen_le_iff_lt_two_pow, Nat.pow_add]
  have ha := lt_two_pow_bitLen a
  have hb := lt_two_pow_bitLen b
  have h1 : a * b < 2 ^ bitLen a * 2 ^ bitLen b := by
    rcases Nat.eq_zero_or_pos b with rfl | hbpos
    · simp only [Nat.mul_zero]
      exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha hbpos)
        (Nat.mul_le_mul_left _ (Nat.le_of_lt hb))
  exact h1

/-- Integer addition bit-length bound: `intBitLen (x + y) ≤ max (intBitLen x) (intBitLen y) + 1`. -/
theorem intBitLen_add_le (x y : ℤ) :
    intBitLen (x + y) ≤ max (intBitLen x) (intBitLen y) + 1 :=
  Nat.le_trans (bitLen_mono (Int.natAbs_add_le x y)) (bitLen_add_le x.natAbs y.natAbs)

/-- Integer multiplication bit-length bound: `intBitLen (x * y) ≤ intBitLen x + intBitLen y`. -/
theorem intBitLen_mul_le (x y : ℤ) : intBitLen (x * y) ≤ intBitLen x + intBitLen y := by
  unfold intBitLen
  rw [Int.natAbs_mul]
  exact bitLen_mul_le x.natAbs y.natAbs

/-- Exact length equality `(encodeNatB n).length = bitLen n`. -/
theorem encodeNatB_length_eq_bitLen (n : Nat) : (encodeNatB n).length = bitLen n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => simp [encodeNatB]
      | succ m =>
          rw [encodeNatB, List.length_cons, bitLen_pos (Nat.succ_ne_zero m),
            ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide))]

/-- Exact length equality `(encodeIntB z).length = intBitLen z + 3`. -/
theorem encodeIntB_length_eq_bitLen (z : ℤ) : (encodeIntB z).length = intBitLen z + 3 := by
  unfold encodeIntB intBitLen
  rw [pairWord_length, List.length_singleton, encodeNatB_length_eq_bitLen]
  omega

/-- Every bit-word `w` satisfies `decodeNatB w < 2 ^ w.length`. -/
theorem decodeNatB_lt_two_pow_len (w : BWord) : decodeNatB w < 2 ^ w.length := by
  induction w with
  | nil => simp
  | cons b ws ih =>
      simp only [decodeNatB_cons, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- Every bit-word `w` satisfies `(decodeIntB w).natAbs < 2 ^ (sndWord w).length`. -/
theorem decodeIntB_natAbs_lt_two_pow (w : BWord) :
    (decodeIntB w).natAbs < 2 ^ (sndWord w).length := by
  unfold decodeIntB
  cases fstWord w == [true]
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_natCast]
    exact decodeNatB_lt_two_pow_len (sndWord w)
  · simp only [↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
    exact decodeNatB_lt_two_pow_len (sndWord w)

/-- Every bit-word `w` satisfies `intBitLen (decodeIntB w) ≤ w.length`. -/
theorem intBitLen_decodeIntB_le (w : BWord) : intBitLen (decodeIntB w) ≤ w.length := by
  rw [intBitLen_le_iff_natAbs_lt_two_pow]
  exact Nat.lt_of_lt_of_le (decodeIntB_natAbs_lt_two_pow w)
    (Nat.pow_le_pow_right (by decide) (sndWord_length_le w))

/-- Coefficient accessor `coef(P, i)` for a univariate polynomial `P : List ℤ` (zero out of range). -/
def uniCoeff (P : List ℤ) (i : Nat) : ℤ :=
  P.getD i 0

/-- Membership in `UniPoly(d)`: explicit coefficient list `[c_0, ..., c_d]` of length `d + 1`. -/
def InUniPoly (d : Nat) (P : List ℤ) : Prop :=
  P.length = d + 1

/-- Membership in `UniPoly(d, s)`: `P ∈ UniPoly(d)` with every coefficient of bit-complexity `≤ s`. -/
def InUniPolyS (d s : Nat) (P : List ℤ) : Prop :=
  P.length = d + 1 ∧ ∀ i ≤ d, intBitLen (uniCoeff P i) ≤ s

/-- Nonzero univariate polynomial predicate: at least one coefficient `c_i` (`i < P.length`) is nonzero. -/
def IsNonzeroUniPoly (P : List ℤ) : Prop :=
  ∃ i < P.length, uniCoeff P i ≠ 0

/-- Exact evaluation of `P = [c_0, ..., c_d]` at `x : ℤ`: `c_0 + x * (c_1 + x * (...))`. -/
def evalUniPoly : List ℤ → ℤ → ℤ
  | [], _ => 0
  | c :: cs, x => c + x * evalUniPoly cs x

/-- Evaluation on `P ++ Q` splits at `x ^ P.length`. -/
theorem evalUniPoly_append (P Q : List ℤ) (x : ℤ) :
    evalUniPoly (P ++ Q) x = evalUniPoly P x + x ^ P.length * evalUniPoly Q x := by
  induction P with
  | nil => simp [evalUniPoly]
  | cons c cs ih =>
      simp only [List.cons_append, evalUniPoly, ih, List.length_cons, pow_succ']
      ring

/-- Evaluation on a snoc list `P ++ [c]` adds `c * x ^ P.length`. -/
theorem evalUniPoly_concat (P : List ℤ) (c x : ℤ) :
    evalUniPoly (P ++ [c]) x = evalUniPoly P x + c * x ^ P.length := by
  rw [evalUniPoly_append]
  simp only [evalUniPoly]
  ring

/-- Horner's-rule evaluation via folding from highest degree (`P.reverse.foldl`). -/
def evalUniPolyHorner (P : List ℤ) (x : ℤ) : ℤ :=
  P.reverse.foldl (fun acc c => acc * x + c) 0

/-- Horner fold from an arbitrary initial accumulator `init`. -/
theorem foldl_horner_eq (L : List ℤ) (x init : ℤ) :
    L.foldl (fun acc c => acc * x + c) init =
      init * x ^ L.length + evalUniPoly L.reverse x := by
  induction L generalizing init with
  | nil => simp [evalUniPoly]
  | cons c cs ih =>
      simp only [List.foldl_cons, List.length_cons, List.reverse_cons, ih, evalUniPoly_concat,
        List.length_reverse]
      ring

/-- Horner evaluation equals `evalUniPoly` identically for all `P : List ℤ` and `x : ℤ`. -/
theorem evalUniPolyHorner_eq (P : List ℤ) (x : ℤ) :
    evalUniPolyHorner P x = evalUniPoly P x := by
  unfold evalUniPolyHorner
  rw [foldl_horner_eq, List.reverse_reverse]
  ring

/-- Explicit sum representation of `evalUniPoly`: `∑_{i < P.length} uniCoeff P i * x ^ i`. -/
def evalUniPolySum (P : List ℤ) (x : ℤ) : ℤ :=
  (List.range P.length).foldl (fun acc i => acc + uniCoeff P i * x ^ i) 0

private theorem foldl_add_shift {α : Type} (L : List α) (f : α → ℤ) (init : ℤ) :
    L.foldl (fun acc a => acc + f a) init = init + L.foldl (fun acc a => acc + f a) 0 := by
  induction L generalizing init with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldl_cons, zero_add]
      rw [ih (init + f a), ih (f a)]
      ring

/-- `evalUniPoly` agrees with the explicit monomial sum `evalUniPolySum`. -/
theorem evalUniPoly_eq_sum (P : List ℤ) (x : ℤ) :
    evalUniPoly P x = evalUniPolySum P x := by
  induction P with
  | nil => rfl
  | cons c cs ih =>
      unfold evalUniPolySum at ih ⊢
      rw [evalUniPoly, ih, List.length_cons, List.range_succ_eq_map, List.foldl_cons,
        zero_add, List.foldl_map]
      conv_rhs => rw [foldl_add_shift]
      have h0 : uniCoeff (c :: cs) 0 * x ^ 0 = c := by simp [uniCoeff]
      rw [h0]
      congr 1
      have hmul : ∀ (L : List Nat) (init : ℤ),
          L.foldl (fun acc i => acc + uniCoeff (c :: cs) (i + 1) * x ^ (i + 1)) (x * init) =
            x * L.foldl (fun acc i => acc + uniCoeff cs i * x ^ i) init := by
        intro L
        induction L with
        | nil => intro init; rfl
        | cons i is ihi =>
            intro init
            simp only [List.foldl_cons]
            have hstep : x * init + uniCoeff (c :: cs) (i + 1) * x ^ (i + 1) =
                x * (init + uniCoeff cs i * x ^ i) := by
              have hc : uniCoeff (c :: cs) (i + 1) = uniCoeff cs i := rfl
              rw [hc, pow_succ']
              ring
            rw [hstep, ihi]
      simpa only [mul_zero] using (hmul (List.range cs.length) 0).symm

/-- Appending trailing zero coefficients does not change `evalUniPoly`. -/
theorem evalUniPoly_append_zeros (P : List ℤ) (m : Nat) (x : ℤ) :
    evalUniPoly (P ++ List.replicate m 0) x = evalUniPoly P x := by
  rw [evalUniPoly_append]
  have hz : ∀ k : Nat, evalUniPoly (List.replicate k (0 : ℤ)) x = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, evalUniPoly, ih]
  rw [hz m]
  ring

/-! ## Section 2: Backward Synthetic Division, Bit-Complexity Recurrence, & Lemma 3.4 -/

/-- Inverse bit-complexity recurrence of Atserias–Tzameret Eq. (9):
`s_d = s` and `s_{k-1} = s_k + k|q| + |k|` for `1 ≤ k ≤ d`. -/
def synthBitBound (d q s k : Nat) : Nat :=
  if k < d then
    synthBitBound d q s (k + 1) + (k + 1) * bitLen q + bitLen (k + 1)
  else s
termination_by d - k
decreasing_by omega

/-- Base case `s_d = s` of Eq. (9). -/
@[simp] theorem synthBitBound_top (d q s : Nat) : synthBitBound d q s d = s := by
  rw [synthBitBound]; simp

/-- Exact inverse recurrence step `s_{k-1} = s_k + k|q| + |k|` for `1 ≤ k ≤ d`. -/
theorem synthBitBound_pred {d q s k : Nat} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    synthBitBound d q s (k - 1) = synthBitBound d q s k + k * bitLen q + bitLen k := by
  rw [synthBitBound]
  have hlt : k - 1 < d := by omega
  have hsucc : k - 1 + 1 = k := by omega
  simp only [hlt, ↓reduceIte, hsucc]

/-- Closed-form polynomial upper bound `s_k ≤ s + d²|q| + d²` for all `k ≤ d` (Lemma 3.4). -/
theorem synthBitBound_le (d q s : Nat) :
    ∀ k ≤ d, synthBitBound d q s k ≤ s + (d - k) * (d * bitLen q + d) := by
  intro k hkd
  induction hdiff : d - k generalizing k with
  | zero =>
      have hk : k = d := by omega
      subst hk; simp
  | succ m ih =>
      have hlt : k < d := by omega
      rw [synthBitBound]
      simp only [hlt, ↓reduceIte]
      have hih := ih (k + 1) (by omega) (by omega)
      have hbl : bitLen (k + 1) ≤ d := Nat.le_trans (bitLen_le_self (k + 1)) (by omega)
      have hmul : (k + 1) * bitLen q ≤ d * bitLen q := Nat.mul_le_mul_right _ (by omega)
      have hstep : (m + 1) * (d * bitLen q + d) =
          m * (d * bitLen q + d) + (d * bitLen q + d) := by
        rw [Nat.succ_mul]
      omega

/-- Exact paper closed-form bound `s_k ≤ s + d²|q| + d²` for every `k ≤ d`. -/
theorem synthBitBound_le_poly (d q s k : Nat) (hkd : k ≤ d) :
    synthBitBound d q s k ≤ s + d ^ 2 * bitLen q + d ^ 2 := by
  have h1 := synthBitBound_le d q s k hkd
  have h2 : (d - k) * (d * bitLen q + d) ≤ d * (d * bitLen q + d) :=
    Nat.mul_le_mul_right _ (Nat.sub_le d k)
  have h3 : d * (d * bitLen q + d) = d ^ 2 * bitLen q + d ^ 2 := by ring
  omega

/-- Auxiliary reverse sweep building `[b_0, ..., b_{k-1}]` from reversed tail `[a_k, ..., a_1]`
according to Eq. (11): `b_k = 0`, `b_{k-i} = a_{k-i+1} + b_{k-i+1} * v`. -/
def synthDivAux (v : ℤ) : List ℤ → ℤ → List ℤ → List ℤ
  | [], _, acc => acc
  | a :: as, prev, acc =>
      let b := a + prev * v
      synthDivAux v as b (b :: acc)

/-- Backward synthetic division `B = synthDiv A v` of `A = [a_0, ..., a_k]` (`k ≥ 1`) by `(x - v)`,
producing `[b_0, ..., b_{k-1}]` satisfying Eq. (11). -/
def synthDiv (A : List ℤ) (v : ℤ) : List ℤ :=
  match A with
  | [] => []
  | _ :: rest => synthDivAux v rest.reverse 0 []

/-- Length of `synthDivAux`: adds input list length to accumulator length. -/
theorem synthDivAux_length (v : ℤ) (xs : List ℤ) (prev : ℤ) (acc : List ℤ) :
    (synthDivAux v xs prev acc).length = xs.length + acc.length := by
  induction xs generalizing prev acc with
  | nil => simp [synthDivAux]
  | cons a as ih =>
      simp only [synthDivAux, ih, List.length_cons]
      omega

/-- Length of `synthDiv A v` for `A ∈ UniPoly(k)` (`k ≥ 1`) is `k` (`B ∈ UniPoly(k - 1)`). -/
theorem synthDiv_length (A : List ℤ) (v : ℤ) : (synthDiv A v).length = A.length - 1 := by
  cases A with
  | nil => rfl
  | cons a rest =>
      simp [synthDiv, synthDivAux_length]

/-- Exact reverse-prefix characterization of `synthDivAux`: prepends the backward-recurrence
sequence onto `acc`. -/
private theorem synthDivAux_eq_append (v : ℤ) (xs : List ℤ) (prev : ℤ) (acc : List ℤ) :
    synthDivAux v xs prev acc = synthDivAux v xs prev [] ++ acc := by
  induction xs generalizing prev acc with
  | nil => rfl
  | cons a as ih =>
      simp only [synthDivAux]
      rw [ih (a + prev * v) ((a + prev * v) :: acc), ih (a + prev * v) [a + prev * v]]
      simp [List.append_assoc]

/-- Exact backward synthetic division recurrence relation (Eq. 11) for `B = synthDiv A v`:
for every `j < k` (where `A.length = k + 1`), `b_j = a_{j+1} + b_{j+1} * v` (with `b_k = 0`). -/
theorem synthDiv_recurrence {A : List ℤ} {k : Nat} (hA : A.length = k + 1) (v : ℤ) :
    ∀ j < k, uniCoeff (synthDiv A v) j = uniCoeff A (j + 1) + uniCoeff (synthDiv A v) (j + 1) * v := by
  cases A with
  | nil => simp at hA
  | cons a0 rest =>
      have hrest : rest.length = k := by simp at hA; omega
      have hgen : ∀ (ys : List ℤ) (prev : ℤ) (j : Nat), j < ys.length →
          uniCoeff (synthDivAux v ys.reverse prev []) j =
            uniCoeff ys j +
              (if j + 1 < ys.length then uniCoeff (synthDivAux v ys.reverse prev []) (j + 1)
               else prev) * v := by
        intro ys
        induction ys using List.reverseRecOn with
        | nil => intro _ _ hj; simp at hj
        | append_singleton init aTop ih =>
            intro prev j hj
            simp only [List.length_append, List.length_singleton] at hj
            rw [List.reverse_append, List.reverse_singleton, List.singleton_append, synthDivAux,
              synthDivAux_eq_append]
            have hlen_pre : (synthDivAux v init.reverse (aTop + prev * v) []).length = init.length := by
              rw [synthDivAux_length, List.length_reverse, List.length_nil, Nat.add_zero]
            by_cases hji : j < init.length
            · have hleft : uniCoeff (synthDivAux v init.reverse (aTop + prev * v) [] ++
                  [aTop + prev * v]) j =
                  uniCoeff (synthDivAux v init.reverse (aTop + prev * v) []) j := by
                simp only [uniCoeff, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (hlen_pre.symm ▸ hji)]
              have ha_left : uniCoeff (init ++ [aTop]) j = uniCoeff init j := by
                simp only [uniCoeff, List.getD_eq_getElem?_getD, List.getElem?_append_left hji]
              rw [hleft, ha_left, ih (aTop + prev * v) j hji]
              have hlt_all : j + 1 < (init ++ [aTop]).length := by
                simp only [List.length_append, List.length_singleton]; omega
              simp only [hlt_all, ↓reduceIte]
              by_cases hj1 : j + 1 < init.length
              · simp only [hj1, ↓reduceIte]
                have hleft1 : uniCoeff (synthDivAux v init.reverse (aTop + prev * v) [] ++
                    [aTop + prev * v]) (j + 1) =
                    uniCoeff (synthDivAux v init.reverse (aTop + prev * v) []) (j + 1) := by
                  simp only [uniCoeff, List.getD_eq_getElem?_getD,
                    List.getElem?_append_left (hlen_pre.symm ▸ hj1)]
                rw [hleft1]
              · have hjeq : j + 1 = init.length := by omega
                simp only [hj1, ↓reduceIte]
                rw [hjeq]
                have htop : uniCoeff (synthDivAux v init.reverse (aTop + prev * v) [] ++
                    [aTop + prev * v]) init.length = aTop + prev * v := by
                  simp only [uniCoeff, List.getD_eq_getElem?_getD,
                    List.getElem?_append_right (Nat.le_of_eq hlen_pre),
                    hlen_pre, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
                rw [htop]
            · have hjeq : j = init.length := by omega
              subst hjeq
              have hnot : ¬ (init.length + 1 < (init ++ [aTop]).length) := by
                simp only [List.length_append, List.length_singleton]; omega
              simp only [hnot, ↓reduceIte]
              have htop : uniCoeff (synthDivAux v init.reverse (aTop + prev * v) [] ++
                  [aTop + prev * v]) init.length = aTop + prev * v := by
                simp only [uniCoeff, List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (Nat.le_of_eq hlen_pre),
                  hlen_pre, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
              have hatop : uniCoeff (init ++ [aTop]) init.length = aTop := by
                simp only [uniCoeff, List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.getD_some]
              rw [htop, hatop]
      intro j hj
      have hj' : j < rest.length := by omega
      have h := hgen rest 0 j hj'
      change uniCoeff (synthDivAux v rest.reverse 0 []) j =
        uniCoeff rest j + uniCoeff (synthDivAux v rest.reverse 0 []) (j + 1) * v
      rw [h]
      by_cases hj1 : j + 1 < rest.length
      · simp only [hj1, ↓reduceIte]
      · simp only [hj1, ↓reduceIte]
        have hout : uniCoeff (synthDivAux v rest.reverse 0 []) (j + 1) = 0 := by
          have hlen : (synthDivAux v rest.reverse 0 []).length = rest.length := by
            rw [synthDivAux_length, List.length_reverse, List.length_nil, Nat.add_zero]
          simp only [uniCoeff, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by omega : (synthDivAux v rest.reverse 0 []).length ≤ j + 1),
            Option.getD_none]
        rw [hout]

/-- Explicit closed-form sum of Eq. (12):
`b_{k - i} = ∑_{j=0}^{i-1} a_{k - i + 1 + j} * v ^ j` for `1 ≤ i ≤ k`. -/
def synthDivSumTerm (A : List ℤ) (v : ℤ) (k i : Nat) : ℤ :=
  (List.range i).foldl (fun acc j => acc + uniCoeff A (k - i + 1 + j) * v ^ j) 0

/-- Eq. (12) of Claim 3.5: every coefficient `b_{k-i}` of `B = synthDiv A v` equals the explicit
power sum `a_{k-i+1} + a_{k-i+2} v + ... + a_k v^{i-1}`. -/
theorem synthDiv_coeff_eq_sum {A : List ℤ} {k : Nat} (hA : A.length = k + 1) (v : ℤ) :
    ∀ i ≤ k, 1 ≤ i → uniCoeff (synthDiv A v) (k - i) = synthDivSumTerm A v k i := by
  intro i hik hi1
  induction i with
  | zero => omega
  | succ m ih =>
      have hrec := synthDiv_recurrence hA v (k - (m + 1)) (by omega)
      cases m with
      | zero =>
          have hlen : (synthDiv A v).length = k := by rw [synthDiv_length, hA]; omega
          have htop0 : uniCoeff (synthDiv A v) (k - 1 + 1) = 0 := by
            simp only [uniCoeff, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (by omega : (synthDiv A v).length ≤ k - 1 + 1),
              Option.getD_none]
          rw [hrec, htop0]
          simp [synthDivSumTerm]
      | succ m' =>
          have hnext : k - (m' + 2) + 1 = k - (m' + 1) := by omega
          rw [hrec, hnext, ih (by omega) (by omega)]
          unfold synthDivSumTerm
          conv_rhs =>
            rw [List.range_succ_eq_map, List.foldl_cons, zero_add, List.foldl_map, foldl_add_shift]
          rw [hnext, Nat.add_zero, pow_zero, mul_one]
          congr 1
          have hmul : ∀ (L : List Nat) (init : ℤ),
              L.foldl (fun acc j => acc + uniCoeff A (k - (m' + 1) + (j + 1)) * v ^ (j + 1))
                (init * v) =
                L.foldl (fun acc j => acc + uniCoeff A (k - (m' + 1) + 1 + j) * v ^ j) init * v := by
            intro L
            induction L with
            | nil => intro init; rfl
            | cons j js ihj =>
                intro init
                simp only [List.foldl_cons]
                have hidx : k - (m' + 1) + (j + 1) = k - (m' + 1) + 1 + j := by omega
                have hstep : init * v + uniCoeff A (k - (m' + 1) + (j + 1)) * v ^ (j + 1) =
                    (init + uniCoeff A (k - (m' + 1) + 1 + j) * v ^ j) * v := by
                  rw [hidx, pow_succ]
                  ring
                rw [hstep, ihj]
          simpa only [zero_mul] using (hmul (List.range (m' + 1)) 0).symm

/-- **Claim 3.5 (`synthDiv_inUniPolyS`):**
For `1 ≤ k ≤ d`, `A ∈ UniPoly(k, s_k)`, and `v ∈ S_q = {0, ..., q - 1}`, the quotient
`B = synthDiv A v` belongs to `UniPoly(k - 1, s_{k-1})` where `s_{k-1} = s_k + k|q| + |k|`. -/
theorem synthDiv_inUniPolyS {d q s k : Nat} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    {A : List ℤ} (hA : InUniPolyS k (synthBitBound d q s k) A)
    {v : Nat} (hv : v < q) :
    InUniPolyS (k - 1) (synthBitBound d q s (k - 1)) (synthDiv A (v : ℤ)) := by
  refine ⟨by rw [synthDiv_length, hA.1]; omega, ?_⟩
  intro idx hidx
  have hi1 : 1 ≤ k - idx := by omega
  have hik : k - idx ≤ k := by omega
  have hidx_eq : k - (k - idx) = idx := by omega
  rw [← hidx_eq, synthDiv_coeff_eq_sum hA.1 (v : ℤ) (k - idx) hik hi1,
    intBitLen_le_iff_natAbs_lt_two_pow, synthBitBound_pred hk1 hkd]
  set sk := synthBitBound d q s k
  have hterm : ∀ j < k - idx,
      (uniCoeff A (idx + 1 + j) * (v : ℤ) ^ j).natAbs < 2 ^ (sk + k * bitLen q) := by
    intro j hj
    have ha : (uniCoeff A (idx + 1 + j)).natAbs < 2 ^ sk :=
      (intBitLen_le_iff_natAbs_lt_two_pow _ _).mp (hA.2 (idx + 1 + j) (by omega))
    have hv_lt : v < 2 ^ bitLen q :=
      Nat.lt_of_lt_of_le hv (Nat.le_of_lt (lt_two_pow_bitLen q))
    have hpow : v ^ j ≤ 2 ^ (k * bitLen q) := by
      have h1 : v ^ j ≤ (2 ^ bitLen q) ^ j := Nat.pow_le_pow_left (Nat.le_of_lt hv_lt) j
      have h2 : (2 ^ bitLen q) ^ j = 2 ^ (bitLen q * j) := (Nat.pow_mul 2 (bitLen q) j).symm
      have h3 : 2 ^ (bitLen q * j) ≤ 2 ^ (k * bitLen q) := by
        apply Nat.pow_le_pow_right (by decide)
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_trans h1 (h2 ▸ h3)
    have hnat : (uniCoeff A (idx + 1 + j) * (v : ℤ) ^ j).natAbs =
        (uniCoeff A (idx + 1 + j)).natAbs * v ^ j := by
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    rw [hnat, Nat.pow_add]
    have hpos : 0 < 2 ^ (k * bitLen q) := Nat.pow_pos (by decide)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow)
      (Nat.mul_lt_mul_of_pos_right ha hpos)
  have hfold_bound : ∀ (m : Nat), m ≤ k - idx →
      ((List.range m).foldl
        (fun acc j => acc + uniCoeff A (idx + 1 + j) * (v : ℤ) ^ j) 0).natAbs ≤
        m * (2 ^ (sk + k * bitLen q) - 1) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m' ihm =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have htri := Int.natAbs_add_le
          ((List.range m').foldl (fun acc j => acc + uniCoeff A (idx + 1 + j) * (v : ℤ) ^ j) 0)
          (uniCoeff A (idx + 1 + m') * (v : ℤ) ^ m')
        have hstep := hterm m' (by omega)
        have hprev := ihm (by omega)
        rw [Nat.succ_mul]
        omega
  have hsum := hfold_bound (k - idx) (Nat.le_refl _)
  have hk_lt : k < 2 ^ bitLen k := lt_two_pow_bitLen k
  have hMpos : 1 ≤ 2 ^ (sk + k * bitLen q) := Nat.pow_pos (by decide)
  have hle1 : (k - idx) * (2 ^ (sk + k * bitLen q) - 1) ≤ k * (2 ^ (sk + k * bitLen q) - 1) :=
    Nat.mul_le_mul_right _ hik
  have hlt2 : k * (2 ^ (sk + k * bitLen q) - 1) < 2 ^ (sk + k * bitLen q + bitLen k) := by
    rw [Nat.pow_add 2 (sk + k * bitLen q) (bitLen k), Nat.mul_comm (2 ^ (sk + k * bitLen q))]
    have hstrict : 2 ^ (sk + k * bitLen q) - 1 < 2 ^ (sk + k * bitLen q) := by omega
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hstrict (by omega))
      (Nat.mul_le_mul_right _ (Nat.le_of_lt hk_lt))
  unfold synthDivSumTerm
  rw [hidx_eq]
  exact Nat.lt_of_le_of_lt (Nat.le_trans hsum hle1) hlt2

/-- Helper finding the largest index `j < L.length` with nonzero coefficient in a nonzero polynomial. -/
private theorem exists_max_nonzero_coeff {A : List ℤ} (hne : IsNonzeroUniPoly A) :
    ∃ j < A.length, uniCoeff A j ≠ 0 ∧ ∀ m, j < m → m < A.length → uniCoeff A m = 0 := by
  obtain ⟨i0, hi0, hci0⟩ := hne
  have haux : ∀ (bound : Nat), i0 < bound → bound ≤ A.length →
      ∃ j < bound, uniCoeff A j ≠ 0 ∧ ∀ m, j < m → m < bound → uniCoeff A m = 0 := by
    intro bound
    induction bound with
    | zero => intro h; omega
    | succ b ih =>
        intro hi0b hblen
        by_cases htop : uniCoeff A b ≠ 0
        · exact ⟨b, Nat.lt_succ_self b, htop, fun m hm1 hm2 => by omega⟩
        · push Not at htop
          have hi0lt : i0 < b := by
            by_cases heq : i0 = b
            · subst heq; exact absurd htop hci0
            · omega
          obtain ⟨j, hjb, hcj, hmax⟩ := ih hi0lt (by omega)
          refine ⟨j, Nat.lt_succ_of_lt hjb, hcj, fun m hjm hmb => ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hmb) with hlt | rfl
          · exact hmax m hjm hlt
          · exact htop
  exact haux A.length hi0 (Nat.le_refl _)

/-- **Claim 3.6 (`synthDiv_nonzero`):**
If `A ∈ UniPoly(k)` is nonzero and `A(v) = 0`, then `1 ≤ k` and `B = synthDiv A v` has at least one
nonzero coefficient. -/
theorem synthDiv_nonzero {k : Nat} {A : List ℤ} (hA : InUniPoly k A) (hnz : IsNonzeroUniPoly A)
    {v : ℤ} (hv : evalUniPoly A v = 0) :
    1 ≤ k ∧ IsNonzeroUniPoly (synthDiv A v) := by
  obtain ⟨j, hjlen, hcj, hmax⟩ := exists_max_nonzero_coeff hnz
  have hjk : j ≤ k := by rw [hA] at hjlen; omega
  have hzero_above : ∀ m, j ≤ m → m < k → uniCoeff (synthDiv A v) m = 0 := by
    intro m hjm hmk
    induction hdiff : k - 1 - m generalizing m with
    | zero =>
        have hmeq : m = k - 1 := by omega
        subst hmeq
        have hrec := synthDiv_recurrence hA v (k - 1) (by omega)
        have htop : uniCoeff (synthDiv A v) (k - 1 + 1) = 0 := by
          have hlen : (synthDiv A v).length = k := by rw [synthDiv_length, hA]; omega
          simp only [uniCoeff, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by omega : (synthDiv A v).length ≤ k - 1 + 1), Option.getD_none]
        have ha : uniCoeff A (k - 1 + 1) = 0 := hmax (k - 1 + 1) (by omega) (by rw [hA]; omega)
        rw [hrec, ha, htop]; ring
    | succ d' ih =>
        have hrec := synthDiv_recurrence hA v m hmk
        have hnext : uniCoeff (synthDiv A v) (m + 1) = 0 :=
          ih (m + 1) (by omega) (by omega) (by omega)
        have ha : uniCoeff A (m + 1) = 0 := hmax (m + 1) (by omega) (by rw [hA]; omega)
        rw [hrec, ha, hnext]; ring
  have hjpos : 1 ≤ j := by
    by_contra hj0
    have hjz : j = 0 := by omega
    subst hjz
    have hval : evalUniPoly A v = uniCoeff A 0 := by
      cases A with
      | nil => simp [InUniPoly] at hA
      | cons a0 rest =>
          have hrest0 : ∀ u ∈ rest, u = 0 := by
            intro u hu
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
            have hm := hmax (idx + 1) (Nat.succ_pos _) (by simp; omega)
            simpa [uniCoeff, List.getD_eq_getElem?_getD, hidx] using hm
          have heval0 : ∀ L : List ℤ, (∀ u ∈ L, u = 0) → evalUniPoly L v = 0 := by
            intro L hL
            induction L with
            | nil => rfl
            | cons x xs ihx =>
                rw [evalUniPoly, hL x List.mem_cons_self,
                  ihx (fun u hu => hL u (List.mem_cons_of_mem _ hu))]
                ring
          simp [evalUniPoly, uniCoeff, heval0 rest hrest0]
    rw [hval] at hv
    exact hcj hv
  refine ⟨by omega, j - 1, by rw [synthDiv_length, hA]; omega, ?_⟩
  have hrec := synthDiv_recurrence hA v (j - 1) (by omega)
  have hsucc : j - 1 + 1 = j := by omega
  rw [hsucc] at hrec
  have hbj : uniCoeff (synthDiv A v) j = 0 := by
    by_cases hjk_lt : j < k
    · exact hzero_above j (Nat.le_refl _) hjk_lt
    · have hlen : (synthDiv A v).length = k := by rw [synthDiv_length, hA]; omega
      simp only [uniCoeff, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega : (synthDiv A v).length ≤ j), Option.getD_none]
  rw [hrec, hbj]
  simpa using hcj

/-- **Exact Remainder Identity (`synthDiv_remainder_identity`):**
For every `A ∈ UniPoly(k)` (`1 ≤ k`) and all `u, v : ℤ`,
`A(u) = (u - v) * (synthDiv A v)(u) + A(v)` (matching Eqs. 13–26 of Claim 3.7). -/
theorem synthDiv_remainder_identity {k : Nat} {A : List ℤ} (hA : InUniPoly k A) (hk : 1 ≤ k)
    (u v : ℤ) :
    evalUniPoly A u = (u - v) * evalUniPoly (synthDiv A v) u + evalUniPoly A v := by
  have hlenB : (synthDiv A v).length = k := by rw [synthDiv_length, hA]; omega
  -- Prove by induction on `m ≤ k` for arbitrary `w : ℤ` that the top suffix matches Eq. (15):
  -- `∑_{j=m}^{k} a_j w^j = (w - v) ∑_{j=m}^{k-1} b_j w^j + (a_m + b_m v) w^m`.
  have htop : ∀ (w : ℤ) (m : Nat), m ≤ k →
      (List.range (k + 1 - m)).foldl (fun acc t => acc + uniCoeff A (m + t) * w ^ (m + t)) 0 =
        (w - v) *
          (List.range (k - m)).foldl
            (fun acc t => acc + uniCoeff (synthDiv A v) (m + t) * w ^ (m + t)) 0 +
          (uniCoeff A m + uniCoeff (synthDiv A v) m * v) * w ^ m := by
    intro w m hmk
    induction hdiff : k - m generalizing m with
    | zero =>
        have hmeq : m = k := by omega
        subst m
        have hbk : uniCoeff (synthDiv A v) k = 0 := by
          simp only [uniCoeff, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by omega : (synthDiv A v).length ≤ k), Option.getD_none]
        simp [hbk]
    | succ d' ih =>
        have hih := ih (m + 1) (by omega) (by omega)
        have hA_split : k + 1 - m = (k + 1 - (m + 1)) + 1 := by omega
        have hB_split : d' + 1 = (k - (m + 1)) + 1 := by omega
        conv_lhs =>
          rw [hA_split, List.range_succ_eq_map, List.foldl_cons, zero_add, List.foldl_map,
            foldl_add_shift]
        conv_rhs =>
          rw [hB_split, List.range_succ_eq_map, List.foldl_cons, zero_add, List.foldl_map,
            foldl_add_shift]
        have hA_shift :
            (List.range (k + 1 - (m + 1))).foldl
              (fun acc t => acc + uniCoeff A (m + (t + 1)) * w ^ (m + (t + 1))) 0 =
            (List.range (k + 1 - (m + 1))).foldl
              (fun acc t => acc + uniCoeff A (m + 1 + t) * w ^ (m + 1 + t)) 0 := by
          congr 1; funext acc t; rw [show m + (t + 1) = m + 1 + t by omega]
        have hB_shift :
            (List.range (k - (m + 1))).foldl
              (fun acc t => acc + uniCoeff (synthDiv A v) (m + (t + 1)) * w ^ (m + (t + 1))) 0 =
            (List.range (k - (m + 1))).foldl
              (fun acc t => acc + uniCoeff (synthDiv A v) (m + 1 + t) * w ^ (m + 1 + t)) 0 := by
          congr 1; funext acc t; rw [show m + (t + 1) = m + 1 + t by omega]
        have hd' : k - (m + 1) = d' := by omega
        rw [hA_shift, hB_shift, hih, hd']
        have hrec := synthDiv_recurrence hA v m (by omega)
        have hpow : w ^ (m + 1) = w * w ^ m := pow_succ' w m
        rw [Nat.add_zero, hpow, hrec]
        ring
  have hAt : ∀ w : ℤ,
      (List.range (k + 1 - 0)).foldl (fun acc t => acc + uniCoeff A (0 + t) * w ^ (0 + t)) 0 =
        evalUniPoly A w := by
    intro w; rw [evalUniPoly_eq_sum]; unfold evalUniPolySum; rw [hA]; simp
  have hBt : ∀ w : ℤ,
      (List.range (k - 0)).foldl
        (fun acc t => acc + uniCoeff (synthDiv A v) (0 + t) * w ^ (0 + t)) 0 =
        evalUniPoly (synthDiv A v) w := by
    intro w; rw [evalUniPoly_eq_sum]; unfold evalUniPolySum; rw [hlenB]; simp
  have h0 := htop u 0 (Nat.zero_le k)
  rw [hAt u, hBt u, pow_zero, mul_one] at h0
  have h0v := htop v 0 (Nat.zero_le k)
  rw [hAt v, hBt v, pow_zero, mul_one, sub_self, zero_mul, zero_add] at h0v
  rw [h0, h0v]

/-- **Claim 3.7 (`synthDiv_factor_identity`):**
Whenever `A ∈ UniPoly(k)` (`1 ≤ k`) satisfies `A(v) = 0`, we have `A(u) = (u - v) * B(u)` for
all `u : ℤ` (`A(x) ≡ (x - v) B(x)`). -/
theorem synthDiv_factor_identity {k : Nat} {A : List ℤ} (hA : InUniPoly k A) (hk : 1 ≤ k)
    {v : ℤ} (hv : evalUniPoly A v = 0) (u : ℤ) :
    evalUniPoly A u = (u - v) * evalUniPoly (synthDiv A v) u := by
  rw [synthDiv_remainder_identity hA hk u v, hv, add_zero]

/-- Concrete non-root negative check: dividing `A(x) = x² - 2` by `(x - 0)` leaves exact remainder
`A(0) = -2 ≠ 0`. -/
theorem synthDiv_nonroot_remainder_neg_two :
    let A : List ℤ := [-2, 0, 1]
    evalUniPoly A 0 = -2 ∧
      ∀ u : ℤ, evalUniPoly A u = (u - 0) * evalUniPoly (synthDiv A 0) u + (-2) := by
  have hev : evalUniPoly [-2, 0, 1] 0 = -2 := by decide
  refine ⟨hev, fun u => ?_⟩
  have h := synthDiv_remainder_identity (k := 2) (A := [-2, 0, 1]) rfl (by omega) u 0
  rw [hev] at h
  exact h

/-- Ordered list of all roots of `P` in `S_q = {0, ..., q - 1}`. -/
def uniRootsList (P : List ℤ) (q : Nat) : List Nat :=
  (List.range q).filter fun u => decide (evalUniPoly P (u : ℤ) = 0)

/-- Exact membership in `uniRootsList P q`: `u < q ∧ P(u) = 0`. -/
theorem mem_uniRootsList_iff (P : List ℤ) (q u : Nat) :
    u ∈ uniRootsList P q ↔ u < q ∧ evalUniPoly P (u : ℤ) = 0 := by
  simp [uniRootsList]

/-- `uniRootsList P q` has no duplicate entries. -/
theorem uniRootsList_nodup (P : List ℤ) (q : Nat) : (uniRootsList P q).Nodup :=
  List.Nodup.filter _ List.nodup_range

/-- `uniRootsList P q` is strictly increasing (`List.Pairwise (· < ·)`). -/
theorem uniRootsList_sorted (P : List ℤ) (q : Nat) : (uniRootsList P q).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

/-- Zero-indexed sorted root surjection `h_{P,q} : Nat → S_q ∪ {q}`: returns the `i`-th smallest
root of `P` in `S_q`, or the end-of-list marker `q` if fewer than `i + 1` roots exist. -/
def uniRootEnum (P : List ℤ) (q i : Nat) : Nat :=
  (uniRootsList P q).getD i q

/-- One-indexed sorted root surjection `h_{P,q} : [d] → S_q ∪ {q}` matching AT25 §3.2 verbatim. -/
def uniRootEnum1 (P : List ℤ) (q i : Nat) : Nat :=
  if i = 0 then q else uniRootEnum P q (i - 1)

/-- Every value of `uniRootEnum P q i` lies in `S_q ∪ {q}` (`≤ q`). -/
theorem uniRootEnum_le (P : List ℤ) (q i : Nat) : uniRootEnum P q i ≤ q := by
  unfold uniRootEnum
  rw [List.getD_eq_getElem?_getD]
  set L := uniRootsList P q
  cases h : L[i]? with
  | none => exact Nat.le_refl q
  | some r =>
      have hmem : r ∈ uniRootsList P q := List.mem_of_getElem? h
      exact Nat.le_of_lt ((mem_uniRootsList_iff P q r).mp hmem).1

/-- Cardinality of a nodup list whose elements all lie in `v :: L` is at most `L.length + 1`. -/
private theorem nodup_length_le_of_subset_cons {α : Type} [DecidableEq α]
    {L₁ L₂ : List α} {v : α} (hnd : L₁.Nodup) (hsub : ∀ x ∈ L₁, x ∈ v :: L₂) :
    L₁.length ≤ L₂.length + 1 := by
  have h1 : (L₁.erase v).length ≤ L₂.length := by
    have hnd' : (L₁.erase v).Nodup := hnd.erase v
    have hsub' : ∀ x ∈ L₁.erase v, x ∈ L₂ := by
      intro x hx
      have hne : x ≠ v := by
        intro hxv; subst hxv
        exact hnd.not_mem_erase hx
      rcases List.mem_cons.mp (hsub x (List.mem_of_mem_erase hx)) with rfl | hm
      · exact absurd rfl hne
      · exact hm
    exact hnd'.length_le_of_subset hsub'
  by_cases hv : v ∈ L₁
  · have hlen := List.length_erase_of_mem hv
    omega
  · rw [List.erase_of_not_mem hv] at h1
    omega

/-- **Lemma 3.4 (Second Half of Fundamental Theorem of Algebra in `S¹₂`):**
By induction on `k ≤ d` preserving the `UniPoly(k, s_k)` bit-complexity invariant (`Claim 3.5`),
nonzeroness (`Claim 3.6`), and backward synthetic division (`Claim 3.7`), every nonzero
`P ∈ UniPoly(d)` has at most `d` roots in `S_q`, and `h_{P,q}` is surjective onto `Z_{P,q}`. -/
theorem at25_lemma34_univariate_fta_surj (d q s : Nat) :
    ∀ k ≤ d, ∀ A : List ℤ, InUniPolyS k (synthBitBound d q s k) A → IsNonzeroUniPoly A →
      (uniRootsList A q).length ≤ k ∧
      (∀ u < q, evalUniPoly A (u : ℤ) = 0 →
        (∃ i < k, uniRootEnum A q i = u) ∧
        (∃ i, 1 ≤ i ∧ i ≤ k ∧ uniRootEnum1 A q i = u)) := by
  intro k
  induction k with
  | zero =>
      intro _ A hA hnz
      have hnoRoot : ∀ u : ℤ, evalUniPoly A u ≠ 0 := by
        obtain ⟨i, hi, hci⟩ := hnz
        have hi0 : i = 0 := by rw [hA.1] at hi; omega
        subst hi0
        cases A with
        | nil => simp [InUniPolyS] at hA
        | cons a0 rest =>
            have hr : rest = [] := by
              have hlen : rest.length = 0 := by simpa using hA.1
              exact List.eq_nil_of_length_eq_zero hlen
            subst hr
            intro u
            simpa [evalUniPoly, uniCoeff] using hci
      have hnil : uniRootsList A q = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro u hu
        exact hnoRoot (u : ℤ) ((mem_uniRootsList_iff A q u).mp hu).2
      refine ⟨by rw [hnil]; simp, fun u _ hu => absurd hu (hnoRoot (u : ℤ))⟩
  | succ k ih =>
      intro hkd A hA hnz
      by_cases hEmpty : uniRootsList A q = []
      · refine ⟨by rw [hEmpty]; simp, fun u huq huz => ?_⟩
        have hmem : u ∈ uniRootsList A q := (mem_uniRootsList_iff A q u).mpr ⟨huq, huz⟩
        rw [hEmpty] at hmem; cases hmem
      · obtain ⟨v, vs, hv_eq⟩ := List.exists_cons_of_ne_nil hEmpty
        have hv_mem : v ∈ uniRootsList A q := by rw [hv_eq]; exact List.mem_cons_self ..
        obtain ⟨hvq, hv0⟩ := (mem_uniRootsList_iff A q v).mp hv_mem
        have hB_S : InUniPolyS k (synthBitBound d q s k) (synthDiv A (v : ℤ)) :=
          synthDiv_inUniPolyS (Nat.succ_pos k) hkd hA hvq
        have hB_nz : IsNonzeroUniPoly (synthDiv A (v : ℤ)) :=
          (synthDiv_nonzero hA.1 hnz hv0).2
        have hih := ih (by omega) (synthDiv A (v : ℤ)) hB_S hB_nz
        have hsub : ∀ u ∈ uniRootsList A q, u ∈ v :: uniRootsList (synthDiv A (v : ℤ)) q := by
          intro u hu
          obtain ⟨huq, hu0⟩ := (mem_uniRootsList_iff A q u).mp hu
          have hfac := synthDiv_factor_identity hA.1 (Nat.succ_pos k) hv0 (u : ℤ)
          rw [hu0] at hfac
          rcases mul_eq_zero.mp hfac.symm with hsub0 | hB0
          · have huv : u = v := by omega
            subst huv; exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ ((mem_uniRootsList_iff _ q u).mpr ⟨huq, hB0⟩)
        have hlen : (uniRootsList A q).length ≤ k + 1 :=
          Nat.le_trans (nodup_length_le_of_subset_cons (uniRootsList_nodup A q) hsub)
            (Nat.succ_le_succ hih.1)
        refine ⟨hlen, fun u huq huz => ?_⟩
        have hmem : u ∈ uniRootsList A q := (mem_uniRootsList_iff A q u).mpr ⟨huq, huz⟩
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
        have hval : uniRootEnum A q idx = u := by
          unfold uniRootEnum
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some, hget]
        refine ⟨⟨idx, Nat.lt_of_lt_of_le hidx hlen, hval⟩,
          ⟨idx + 1, Nat.succ_pos idx, Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hidx hlen), ?_⟩⟩
        simp [uniRootEnum1, hval]

/-- Maximum bit-complexity of all coefficients of a univariate polynomial `P : List ℤ`. -/
def maxCoeffBitLen (P : List ℤ) : Nat :=
  P.foldl (fun acc c => max acc (intBitLen c)) 0

/-- Every coefficient `uniCoeff P i` satisfies `intBitLen (uniCoeff P i) ≤ maxCoeffBitLen P`. -/
theorem intBitLen_uniCoeff_le_maxCoeffBitLen (P : List ℤ) (i : Nat) :
    intBitLen (uniCoeff P i) ≤ maxCoeffBitLen P := by
  have hgen : ∀ (L : List ℤ) (init : Nat),
      init ≤ L.foldl (fun acc c => max acc (intBitLen c)) init ∧
      ∀ c ∈ L, intBitLen c ≤ L.foldl (fun acc c => max acc (intBitLen c)) init := by
    intro L
    induction L with
    | nil => intro init; exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
    | cons a as ih =>
        intro init
        have hsub := ih (max init (intBitLen a))
        refine ⟨Nat.le_trans (le_max_left _ _) hsub.1, fun c hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hm
        · exact Nat.le_trans (le_max_right _ _) hsub.1
        · exact hsub.2 c hm
  unfold uniCoeff
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => simp [intBitLen]
  | some c => exact (hgen P 0).2 c (List.mem_of_getElem? h)

/-- Standalone form of **Lemma 3.4** without passing `s`: automatically instantiates
`s := maxCoeffBitLen P`. -/
theorem at25_lemma34_univariate_fta {d q : Nat} {P : List ℤ}
    (hP : InUniPoly d P) (hnz : IsNonzeroUniPoly P) :
    (uniRootsList P q).length ≤ d ∧
    ∀ u < q, evalUniPoly P (u : ℤ) = 0 →
      (∃ i < d, uniRootEnum P q i = u) ∧
      (∃ i, 1 ≤ i ∧ i ≤ d ∧ uniRootEnum1 P q i = u) := by
  have hS : InUniPolyS d (synthBitBound d q (maxCoeffBitLen P) d) P := by
    rw [synthBitBound_top]
    exact ⟨hP, fun i _ => intBitLen_uniCoeff_le_maxCoeffBitLen P i⟩
  exact at25_lemma34_univariate_fta_surj d q (maxCoeffBitLen P) d (Nat.le_refl d) P hS hnz

/-! ## Section 3: Univariate Coefficient Extraction `polynomial(C, d)` (Lemma 3.8) & Bit-Bound Repair -/

/-- AT25 syntactic degree of a single gate (counting both constants and variables as degree `1`,
matching Atserias–Tzameret §2.2 and §3.3). -/
def at25GateDeg {n : Nat} (degs : List Nat) : AlgGate ℤ n → Nat
  | .const _ => 1
  | .var _ => 1
  | .add i j => max (degs.getD i 1) (degs.getD j 1)
  | .mul i j => degs.getD i 1 + degs.getD j 1

/-- Accumulate AT25 syntactic degrees across a straight-line gate list. -/
def at25WireDegs {n : Nat} (degs : List Nat) : List (AlgGate ℤ n) → List Nat
  | [] => degs
  | g :: gs => at25WireDegs (degs ++ [at25GateDeg degs g]) gs

/-- AT25 syntactic total degree of the output wire of `C : AlgCircuit ℤ n`. -/
def at25TotalDeg {n : Nat} (C : AlgCircuit ℤ n) : Nat :=
  (at25WireDegs [] C.gates).getD C.out 1

/-- Length of `at25WireDegs degs gs` equals `degs.length + gs.length`. -/
theorem at25WireDegs_length {n : Nat} (degs : List Nat) (gs : List (AlgGate ℤ n)) :
    (at25WireDegs degs gs).length = degs.length + gs.length := by
  induction gs generalizing degs with
  | nil => simp [at25WireDegs]
  | cons g gs ih =>
      rw [at25WireDegs, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Prefix invariance of `at25WireDegs`. -/
theorem at25WireDegs_prefix_getD {n : Nat} (degs : List Nat) (gs : List (AlgGate ℤ n))
    (i : Nat) (hi : i < degs.length) :
    (at25WireDegs degs gs).getD i 1 = degs.getD i 1 := by
  induction gs generalizing degs with
  | nil => rfl
  | cons g gs ih =>
      have hi' : i < (degs ++ [at25GateDeg degs g]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [at25WireDegs, ih _ hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Every AT25 wire degree is strictly positive (`≥ 1`). -/
theorem at25WireDegs_pos {n : Nat} (degs : List Nat) (gs : List (AlgGate ℤ n))
    (hinit : ∀ i < degs.length, 1 ≤ degs.getD i 1) :
    ∀ i < (at25WireDegs degs gs).length, 1 ≤ (at25WireDegs degs gs).getD i 1 := by
  induction gs generalizing degs with
  | nil => exact hinit
  | cons g gs ih =>
      rw [at25WireDegs]
      apply ih
      intro i hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < degs.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        exact hinit i hlt
      · have heq : i = degs.length := by omega
        subst heq
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        cases g with
        | const _ | var _ => exact Nat.le_refl 1
        | add a b =>
            have ha : 1 ≤ degs.getD a 1 := by
              by_cases hal : a < degs.length
              · exact hinit a hal
              · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : degs.length ≤ a)]
            exact Nat.le_trans ha (le_max_left _ _)
        | mul a b =>
            have ha : 1 ≤ degs.getD a 1 := by
              by_cases hal : a < degs.length
              · exact hinit a hal
              · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : degs.length ≤ a)]
            simp only [at25GateDeg]; omega

/-- Every wire's `evalGateDegs` formal degree is bounded above by its `at25WireDegs` degree. -/
theorem evalGateDegs_le_at25WireDegs {n : Nat} (gs : List (AlgGate ℤ n)) :
    ∀ i < gs.length, (evalGateDegs [] gs).getD i 0 ≤ (at25WireDegs [] gs).getD i 1 := by
  have hgen : ∀ (d0 d1 : List Nat) (rest : List (AlgGate ℤ n)),
      d0.length = d1.length →
      (∀ i < d0.length, d0.getD i 0 ≤ d1.getD i 1) →
      ∀ i < d0.length + rest.length,
        (evalGateDegs d0 rest).getD i 0 ≤ (at25WireDegs d1 rest).getD i 1 := by
    intro d0 d1 rest
    induction rest generalizing d0 d1 with
    | nil => intro _ h i hi; exact h i (by omega)
    | cons g gs ih =>
        intro hlen hle i hi
        have hstep : evalGateDeg d0 g ≤ at25GateDeg d1 g := by
          have hget : ∀ idx, d0.getD idx 0 ≤ d1.getD idx 1 := by
            intro idx
            by_cases hidx : idx < d0.length
            · exact hle idx hidx
            · have h0 : d0.getD idx 0 = 0 := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : d0.length ≤ idx)]
              rw [h0]; exact Nat.zero_le _
          cases g with
          | const _ => simp [evalGateDeg, at25GateDeg]
          | var _ => simp [evalGateDeg, at25GateDeg]
          | add a b => exact max_le_max (hget a) (hget b)
          | mul a b => exact Nat.add_le_add (hget a) (hget b)
        rw [evalGateDegs, at25WireDegs]
        apply ih (d0 ++ [evalGateDeg d0 g]) (d1 ++ [at25GateDeg d1 g])
        · simp [hlen]
        · intro idx hidx
          rw [List.length_append, List.length_singleton] at hidx
          by_cases hlt : idx < d0.length
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
              List.getElem?_append_left (by omega : idx < d1.length)]
            exact hle idx hlt
          · have heq : idx = d0.length := by omega
            subst heq
            have hs0 : (d0 ++ [evalGateDeg d0 g]).getD d0.length 0 = evalGateDeg d0 g := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            have hs1 : (d1 ++ [at25GateDeg d1 g]).getD d0.length 1 = at25GateDeg d1 g := by
              rw [hlen]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            rw [hs0, hs1]
            exact hstep
        · rw [List.length_append, List.length_singleton]; rw [List.length_cons] at hi; omega
  exact fun i hi => hgen [] [] gs rfl (fun _ h => nomatch h) i (by omega)

/-- `C.formalDegree ≤ at25TotalDeg C` for every algebraic circuit `C`. -/
theorem formalDegree_le_at25TotalDeg {n : Nat} (C : AlgCircuit ℤ n) :
    C.formalDegree ≤ at25TotalDeg C := by
  unfold AlgCircuit.formalDegree at25TotalDeg
  by_cases hout : C.out < C.gates.length
  · exact evalGateDegs_le_at25WireDegs C.gates C.out hout
  · have hlen0 : (evalGateDegs [] C.gates).length = C.gates.length := by
      have haux : ∀ (degs : List Nat) (gs : List (AlgGate ℤ n)),
          (evalGateDegs degs gs).length = degs.length + gs.length := by
        intro degs gs
        induction gs generalizing degs with
        | nil => simp [evalGateDegs]
        | cons g gs ih => rw [evalGateDegs, ih]; simp; omega
      simpa using haux [] C.gates
    have h0 : (evalGateDegs [] C.gates).getD C.out 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (evalGateDegs [] C.gates).length ≤ C.out)]
    rw [h0]; exact Nat.zero_le _

/-- Constant degree-`d` polynomial `[c, 0, ..., 0]` (length `d + 1`). -/
def uniPolyConst (d : Nat) (c : ℤ) : List ℤ :=
  c :: List.replicate d 0

/-- Indeterminate degree-`d` polynomial `x` (`[0, 1, 0, ..., 0]` if `d ≥ 1`, else `[0]`). -/
def uniPolyVar (d : Nat) : List ℤ :=
  match d with
  | 0 => [0]
  | d' + 1 => 0 :: 1 :: List.replicate d' 0

/-- Coefficient-wise addition of two degree-`d` polynomials (length `d + 1`). -/
def uniPolyAdd (d : Nat) (p q : List ℤ) : List ℤ :=
  (List.range (d + 1)).map fun k => uniCoeff p k + uniCoeff q k

/-- Truncated Cauchy product (degree `≤ d`) of two degree-`d` polynomials (length `d + 1`). -/
def uniPolyMulTrunc (d : Nat) (p q : List ℤ) : List ℤ :=
  (List.range (d + 1)).map fun k =>
    (List.range (k + 1)).foldl (fun acc t => acc + uniCoeff p t * uniCoeff q (k - t)) 0

/-- Length of `uniPolyConst d c` is `d + 1`. -/
@[simp] theorem uniPolyConst_length (d : Nat) (c : ℤ) : (uniPolyConst d c).length = d + 1 := by
  simp [uniPolyConst]

/-- Length of `uniPolyVar d` is `d + 1`. -/
@[simp] theorem uniPolyVar_length (d : Nat) : (uniPolyVar d).length = d + 1 := by
  cases d <;> simp [uniPolyVar]

/-- Length of `uniPolyAdd d p q` is `d + 1`. -/
@[simp] theorem uniPolyAdd_length (d : Nat) (p q : List ℤ) : (uniPolyAdd d p q).length = d + 1 := by
  simp [uniPolyAdd]

/-- Length of `uniPolyMulTrunc d p q` is `d + 1`. -/
@[simp] theorem uniPolyMulTrunc_length (d : Nat) (p q : List ℤ) :
    (uniPolyMulTrunc d p q).length = d + 1 := by
  simp [uniPolyMulTrunc]

/-- Coefficient formula for `uniPolyAdd`. -/
theorem uniCoeff_uniPolyAdd (d : Nat) (p q : List ℤ) {k : Nat} (hk : k ≤ d) :
    uniCoeff (uniPolyAdd d p q) k = uniCoeff p k + uniCoeff q k := by
  have hlt : k < (List.range (d + 1)).length := by rw [List.length_range]; omega
  simp only [uniCoeff, uniPolyAdd, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hlt, List.getElem_range, Option.map_some, Option.getD_some]

/-- Coefficient formula for `uniPolyMulTrunc`. -/
theorem uniCoeff_uniPolyMulTrunc (d : Nat) (p q : List ℤ) {k : Nat} (hk : k ≤ d) :
    uniCoeff (uniPolyMulTrunc d p q) k =
      (List.range (k + 1)).foldl (fun acc t => acc + uniCoeff p t * uniCoeff q (k - t)) 0 := by
  have hlt : k < (List.range (d + 1)).length := by rw [List.length_range]; omega
  simp only [uniCoeff, uniPolyMulTrunc, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hlt, List.getElem_range, Option.map_some, Option.getD_some]

/-- Evaluate one univariate gate into a degree-`d` polynomial from prior wire polynomials. -/
def extractUniGate (d : Nat) (tbl : List (List ℤ)) : AlgGate ℤ 1 → List ℤ
  | .const c => uniPolyConst d c
  | .var _ => uniPolyVar d
  | .add v w => uniPolyAdd d (tbl.getD v (uniPolyConst d 0)) (tbl.getD w (uniPolyConst d 0))
  | .mul v w => uniPolyMulTrunc d (tbl.getD v (uniPolyConst d 0)) (tbl.getD w (uniPolyConst d 0))

/-- Sequentially compute the gate-by-gate polynomial table of a univariate circuit. -/
def extractUniPolyTableAux (d : Nat) (tbl : List (List ℤ)) : List (AlgGate ℤ 1) → List (List ℤ)
  | [] => tbl
  | g :: gs => extractUniPolyTableAux d (tbl ++ [extractUniGate d tbl g]) gs

/-- Full table of extracted degree-`d` polynomials for every gate of `C : AlgCircuit ℤ 1`. -/
def extractUniPolyTable (C : AlgCircuit ℤ 1) (d : Nat) : List (List ℤ) :=
  extractUniPolyTableAux d [] C.gates

/-- Univariate circuit coefficient extraction `polynomial(C, d)` (Atserias–Tzameret §3.3). -/
def extractUniPoly (C : AlgCircuit ℤ 1) (d : Nat) : List ℤ :=
  (extractUniPolyTable C d).getD C.out (uniPolyConst d 0)

/-- Length of `extractUniPolyTableAux tbl gs` equals `tbl.length + gs.length`. -/
theorem extractUniPolyTableAux_length (d : Nat) (tbl : List (List ℤ)) (gs : List (AlgGate ℤ 1)) :
    (extractUniPolyTableAux d tbl gs).length = tbl.length + gs.length := by
  induction gs generalizing tbl with
  | nil => simp [extractUniPolyTableAux]
  | cons g gs ih =>
      rw [extractUniPolyTableAux, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Prefix invariance of `extractUniPolyTableAux`. -/
theorem extractUniPolyTableAux_prefix_getD (d : Nat) (tbl : List (List ℤ))
    (gs : List (AlgGate ℤ 1)) (i : Nat) (hi : i < tbl.length) :
    (extractUniPolyTableAux d tbl gs).getD i (uniPolyConst d 0) = tbl.getD i (uniPolyConst d 0) := by
  induction gs generalizing tbl with
  | nil => rfl
  | cons g gs ih =>
      have hi' : i < (tbl ++ [extractUniGate d tbl g]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [extractUniPolyTableAux, ih _ hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Every extracted polynomial in `extractUniPolyTable C d` has length `d + 1`. -/
theorem extractUniPolyTable_mem_length (C : AlgCircuit ℤ 1) (d : Nat) :
    ∀ u < (extractUniPolyTable C d).length,
      ((extractUniPolyTable C d).getD u (uniPolyConst d 0)).length = d + 1 := by
  have hgen : ∀ (tbl : List (List ℤ)) (gs : List (AlgGate ℤ 1)),
      (∀ u < tbl.length, (tbl.getD u (uniPolyConst d 0)).length = d + 1) →
      ∀ u < (extractUniPolyTableAux d tbl gs).length,
        ((extractUniPolyTableAux d tbl gs).getD u (uniPolyConst d 0)).length = d + 1 := by
    intro tbl gs
    induction gs generalizing tbl with
    | nil => exact fun h => h
    | cons g gs ih =>
        intro htbl
        rw [extractUniPolyTableAux]
        apply ih
        intro u hu
        rw [List.length_append, List.length_singleton] at hu
        by_cases hlt : u < tbl.length
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          exact htbl u hlt
        · have heq : u = tbl.length := by omega
          subst heq
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          cases g <;> simp [extractUniGate]
  exact hgen [] C.gates (fun _ h => nomatch h)

/-- Every constant gate in `C : AlgCircuit ℤ n` has `intBitLen c ≤ s`. -/
def ConstBitBound {n : Nat} (s : Nat) (C : AlgCircuit ℤ n) : Prop :=
  ∀ c : ℤ, AlgGate.const c ∈ C.gates → intBitLen c ≤ s

/-- Repaired bit-complexity upper bound `(u + 2 + s + |d + 1|) * (2 * d_u - 1)` for gate `u`
of AT25 syntactic degree `d_u` (repairing the addition-chain defect of printed `(s + |d+1|)(2 d_u - 1)`). -/
def repairedExtractBitBound (d s u du : Nat) : Nat :=
  (u + 2 + s + bitLen (d + 1)) * (2 * du - 1)

/-- Monotonicity of `repairedExtractBitBound` in gate index `u` and degree `du`. -/
theorem repairedExtractBitBound_mono {d s u₁ u₂ d₁ d₂ : Nat} (hu : u₁ ≤ u₂) (hd : d₁ ≤ d₂) :
    repairedExtractBitBound d s u₁ d₁ ≤ repairedExtractBitBound d s u₂ d₂ :=
  Nat.mul_le_mul (by omega) (by omega)

/-- Bit-complexity of a single Cauchy product coefficient under `[F-AT25-1]` wire bounds. -/
private theorem cauchy_coeff_repaired_bit_bound (d s t dv dw : Nat) {p q : List ℤ}
    (hdv : 1 ≤ dv) (hdw : 1 ≤ dw)
    (hp : ∀ j ≤ d, intBitLen (uniCoeff p j) ≤ repairedExtractBitBound d s t dv)
    (hq : ∀ j ≤ d, intBitLen (uniCoeff q j) ≤ repairedExtractBitBound d s t dw)
    {k : Nat} (hk : k ≤ d) :
    intBitLen (uniCoeff (uniPolyMulTrunc d p q) k) ≤ repairedExtractBitBound d s t (dv + dw) := by
  rw [uniCoeff_uniPolyMulTrunc d p q hk]
  set sv := repairedExtractBitBound d s t dv
  set sw := repairedExtractBitBound d s t dw
  have hterm : ∀ j ≤ k, (uniCoeff p j * uniCoeff q (k - j)).natAbs < 2 ^ (sv + sw) := fun j hj =>
    (intBitLen_le_iff_natAbs_lt_two_pow _ _).mp
      (Nat.le_trans (intBitLen_mul_le _ _) (Nat.add_le_add (hp j (by omega)) (hq (k - j) (by omega))))
  have hfold : ∀ m ≤ k + 1,
      ((List.range m).foldl (fun a j => a + uniCoeff p j * uniCoeff q (k - j)) 0).natAbs ≤
        m * (2 ^ (sv + sw) - 1) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m' ihm =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have htri := Int.natAbs_add_le
          ((List.range m').foldl (fun a j => a + uniCoeff p j * uniCoeff q (k - j)) 0)
          (uniCoeff p m' * uniCoeff q (k - m'))
        have ht := hterm m' (by omega); have hp' := ihm (by omega)
        rw [Nat.succ_mul]; omega
  have hbit : intBitLen ((List.range (k + 1)).foldl
      (fun a j => a + uniCoeff p j * uniCoeff q (k - j)) 0) ≤ bitLen (d + 1) + sv + sw := by
    rw [intBitLen_le_iff_natAbs_lt_two_pow]
    have h1 : (k + 1) * (2 ^ (sv + sw) - 1) ≤ (d + 1) * (2 ^ (sv + sw) - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hpos2 : 1 ≤ 2 ^ (sv + sw) := Nat.pow_pos (by decide)
    have hlt2 : (d + 1) * (2 ^ (sv + sw) - 1) < 2 ^ (bitLen (d + 1) + sv + sw) := by
      rw [Nat.add_assoc, Nat.pow_add 2 (bitLen (d + 1)) (sv + sw)]
      exact Nat.lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_left (by omega : 2 ^ (sv + sw) - 1 < 2 ^ (sv + sw)) (Nat.succ_pos d))
        (Nat.mul_le_mul_right _ (Nat.le_of_lt (lt_two_pow_bitLen (d + 1))))
    exact Nat.lt_of_le_of_lt (Nat.le_trans (hfold (k + 1) (Nat.le_refl _)) h1) hlt2
  set K := t + 2 + s + bitLen (d + 1)
  have hrew : 2 * (dv + dw) - 1 = 1 + (2 * dv - 1) + (2 * dw - 1) := by omega
  have hsumK : K + K * (2 * dv - 1) + K * (2 * dw - 1) = K * (2 * (dv + dw) - 1) := by
    rw [hrew, Nat.mul_add, Nat.mul_add, Nat.mul_one]
  have hbl_le : bitLen (d + 1) ≤ K := by omega
  have hsv : sv = K * (2 * dv - 1) := rfl
  have hsw : sw = K * (2 * dw - 1) := rfl
  change intBitLen _ ≤ K * (2 * (dv + dw) - 1)
  omega

/-- Every coefficient of `uniPolyConst d 0` vanishes. -/
theorem uniCoeff_uniPolyConst_zero (d j : Nat) : uniCoeff (uniPolyConst d 0) j = 0 := by
  cases j with
  | zero => rfl
  | succ j' =>
      simp [uniCoeff, uniPolyConst, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> rfl

/-- Every coefficient of `uniPolyVar d` has bit-length `≤ 1`. -/
theorem uniCoeff_uniPolyVar_bitLen_le (d j : Nat) : intBitLen (uniCoeff (uniPolyVar d) j) ≤ 1 := by
  cases d with
  | zero => cases j <;> simp [uniPolyVar, uniCoeff, intBitLen]
  | succ d' =>
      cases j with
      | zero => simp [uniPolyVar, uniCoeff, intBitLen]
      | succ j1 =>
          cases j1 with
          | zero =>
              have hb1 : bitLen 1 = 1 := by simp
              simp [uniPolyVar, uniCoeff, intBitLen, hb1]
          | succ j2 =>
              have hz : uniCoeff (uniPolyVar (d' + 1)) (j2 + 2) = 0 := by
                simp [uniPolyVar, uniCoeff, List.getD_eq_getElem?_getD, List.getElem?_replicate]
                split_ifs <;> rfl
              rw [hz]; simp [intBitLen]

/-- Maximum AT25 syntactic degree across ALL wires of a circuit `C : AlgCircuit ℤ n`. -/
def at25MaxDeg {n : Nat} (C : AlgCircuit ℤ n) : Nat :=
  (at25WireDegs [] C.gates).foldl max 0

/-- Every wire degree of `C` is bounded by `at25MaxDeg C`. -/
theorem at25WireDegs_le_maxDeg {n : Nat} (C : AlgCircuit ℤ n) {u : Nat}
    (hu : u < (at25WireDegs [] C.gates).length) :
    (at25WireDegs [] C.gates).getD u 1 ≤ at25MaxDeg C := by
  unfold at25MaxDeg
  have hmem : (at25WireDegs [] C.gates).getD u 1 ∈ at25WireDegs [] C.gates := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
    exact List.getElem_mem hu
  have haux : ∀ (L : List Nat) (m x : Nat), x ∈ L → x ≤ L.foldl max m := by
    intro L; induction L with
    | nil => intro _ _ h; cases h
    | cons a as ihL =>
        intro m x hx; rw [List.foldl_cons]
        rcases List.mem_cons.mp hx with rfl | hmem'
        · have hm : ∀ (M : List Nat) (k : Nat), k ≤ M.foldl max k := by
            intro M; induction M with
            | nil => intro k; exact Nat.le_refl k
            | cons y ys ihM => intro k; rw [List.foldl_cons]; exact Nat.le_trans (le_max_left _ _) (ihM _)
          exact Nat.le_trans (le_max_right _ _) (hm as _)
        · exact ihL _ x hmem'
  exact haux (at25WireDegs [] C.gates) 0 _ hmem

/-- Output wire degree `at25TotalDeg C` never exceeds `at25MaxDeg C` for well-formed circuits. -/
theorem at25TotalDeg_le_at25MaxDeg {n : Nat} {C : AlgCircuit ℤ n} (hwf : C.WellFormed = true) :
    at25TotalDeg C ≤ at25MaxDeg C := by
  have hout : C.out < C.gates.length := decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp hwf).2
  exact at25WireDegs_le_maxDeg C (by rw [at25WireDegs_length]; simpa using hout)

/-- Snoc lookup `(l ++ [a]).getD l.length d₀ = a`. -/
private theorem getD_snoc_self {α : Type} (l : List α) (a d₀ : α) :
    (l ++ [a]).getD l.length d₀ = a := by
  simp [List.getD_eq_getElem?_getD]

/-- **Repaired `[F-AT25-1]` Bit-Complexity Invariant (`extractUniPoly_repaired_bit_bound`):**
For every well-formed univariate circuit `C : AlgCircuit ℤ 1` with constant bit-complexity `≤ s`,
every gate `u < C.gates.length` of AT25 syntactic degree `d_u`, and every coefficient `k ≤ d`,
`intBitLen (uniCoeff P_u k) ≤ (u + 2 + s + |d + 1|) * (2 * d_u - 1)`. -/
theorem extractUniPoly_repaired_bit_bound (C : AlgCircuit ℤ 1) (d s : Nat)
    (hwf : C.WellFormed = true) (hs : ConstBitBound s C) :
    ∀ u < C.gates.length, ∀ k ≤ d,
      intBitLen (uniCoeff ((extractUniPolyTable C d).getD u (uniPolyConst d 0)) k) ≤
        repairedExtractBitBound d s u ((at25WireDegs [] C.gates).getD u 1) := by
  have hvalid : algGatesValid 0 C.gates = true := (Bool.and_eq_true _ _).mp hwf |>.1
  have hgen : ∀ (tbl : List (List ℤ)) (degs : List Nat) (gs : List (AlgGate ℤ 1)),
      tbl.length = degs.length → algGatesValid tbl.length gs = true →
      (∀ c : ℤ, AlgGate.const c ∈ gs → intBitLen c ≤ s) →
      (∀ i < degs.length, 1 ≤ degs.getD i 1) →
      (∀ i < tbl.length, ∀ k ≤ d,
        intBitLen (uniCoeff (tbl.getD i (uniPolyConst d 0)) k) ≤
          repairedExtractBitBound d s i (degs.getD i 1)) →
      ∀ u < tbl.length + gs.length, ∀ k ≤ d,
        intBitLen (uniCoeff ((extractUniPolyTableAux d tbl gs).getD u (uniPolyConst d 0)) k) ≤
          repairedExtractBitBound d s u ((at25WireDegs degs gs).getD u 1) := by
    intro tbl degs gs; induction gs generalizing tbl degs with
    | nil => intro _ _ _ _ hinv u hu k hk; exact hinv u (by omega) k hk
    | cons g gs ih =>
        intro hlen hval hcs hpos hinv u hu k hk
        simp only [algGatesValid, Bool.and_eq_true] at hval
        have hinv_next : ∀ i < (tbl ++ [extractUniGate d tbl g]).length, ∀ j ≤ d,
            intBitLen (uniCoeff ((tbl ++ [extractUniGate d tbl g]).getD i (uniPolyConst d 0)) j) ≤
              repairedExtractBitBound d s i ((degs ++ [at25GateDeg degs g]).getD i 1) := by
          intro i hi j hj; rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < tbl.length
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
              List.getElem?_append_left (by omega : i < degs.length)]
            exact hinv i hlt j hj
          · have heq : i = tbl.length := by omega
            subst heq; rw [getD_snoc_self, hlen, getD_snoc_self]
            cases g with
            | const c =>
                have hc : intBitLen c ≤ s := hcs c List.mem_cons_self
                simp only [extractUniGate, at25GateDeg, repairedExtractBitBound]
                cases j with
                | zero => change intBitLen c ≤ _; omega
                | succ j' =>
                    have h0 : uniCoeff (uniPolyConst d c) (j' + 1) = 0 := by
                      simp [uniPolyConst, uniCoeff, List.getD_eq_getElem?_getD, List.getElem?_replicate]
                      split_ifs <;> rfl
                    rw [h0]; simp [intBitLen]
            | var _ =>
                simp only [extractUniGate, at25GateDeg, repairedExtractBitBound]
                have hvar := uniCoeff_uniPolyVar_bitLen_le d j; omega
            | add v w =>
                simp only [AlgGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
                simp only [extractUniGate, at25GateDeg]; rw [uniCoeff_uniPolyAdd d _ _ hj]
                have hadd := intBitLen_add_le
                  (uniCoeff (tbl.getD v (uniPolyConst d 0)) j) (uniCoeff (tbl.getD w (uniPolyConst d 0)) j)
                have hdv := hpos v (by omega); set M := max (degs.getD v 1) (degs.getD w 1)
                have hM1 : 1 ≤ M := Nat.le_trans hdv (le_max_left _ _)
                have hmax_b : max (intBitLen (uniCoeff (tbl.getD v (uniPolyConst d 0)) j))
                    (intBitLen (uniCoeff (tbl.getD w (uniPolyConst d 0)) j)) ≤
                    repairedExtractBitBound d s (degs.length - 1) M :=
                  max_le (Nat.le_trans (hinv v hval.1.1 j hj)
                      (repairedExtractBitBound_mono (by omega) (le_max_left _ _)))
                    (Nat.le_trans (hinv w hval.1.2 j hj)
                      (repairedExtractBitBound_mono (by omega) (le_max_right _ _)))
                have hstep_b : repairedExtractBitBound d s (degs.length - 1) M + 1 ≤
                    repairedExtractBitBound d s degs.length M := by
                  unfold repairedExtractBitBound
                  have hrew : degs.length + 2 + s + bitLen (d + 1) =
                      (degs.length - 1 + 2 + s + bitLen (d + 1)) + 1 := by omega
                  rw [hrew, Nat.add_mul _ 1 (2 * M - 1), Nat.one_mul]; omega
                omega
            | mul v w =>
                simp only [AlgGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
                simp only [extractUniGate, at25GateDeg]
                exact cauchy_coeff_repaired_bit_bound d s degs.length (degs.getD v 1) (degs.getD w 1)
                  (hpos v (by omega)) (hpos w (by omega))
                  (fun t ht => Nat.le_trans (hinv v hval.1.1 t ht)
                    (repairedExtractBitBound_mono (by omega) (Nat.le_refl _)))
                  (fun t ht => Nat.le_trans (hinv w hval.1.2 t ht)
                    (repairedExtractBitBound_mono (by omega) (Nat.le_refl _))) hj
        have hpos_next : ∀ i < (degs ++ [at25GateDeg degs g]).length, 1 ≤ (degs ++ [at25GateDeg degs g]).getD i 1 := by
          simpa [at25WireDegs] using at25WireDegs_pos degs [g] hpos
        rw [extractUniPolyTableAux, at25WireDegs]
        exact ih (tbl ++ [extractUniGate d tbl g]) (degs ++ [at25GateDeg degs g]) (by simp [hlen])
          (by simpa [List.length_append, List.length_singleton] using hval.2)
          (fun c hc => hcs c (List.mem_cons_of_mem _ hc)) hpos_next hinv_next u
          (by simp; rw [List.length_cons] at hu; omega) k hk
  exact fun u hu k hk => hgen [] [] C.gates rfl hvalid hs (fun _ h => nomatch h) (fun _ h => nomatch h) u
    (by simpa using hu) k hk

/-- Concrete addition-chain univariate circuit `C_0 = x`, `C_{j+1} = C_j + C_j` computing `2^u · x`. -/
def addChainGates : Nat → List (AlgGate ℤ 1)
  | 0 => [.var 0]
  | u + 1 => addChainGates u ++ [.add u u]

/-- Addition-chain circuit `C_u(x) = 2^u · x` of size `u + 1` and AT25 degree `1`. -/
def addChainCirc (u : Nat) : AlgCircuit ℤ 1 :=
  ⟨addChainGates u, u⟩

/-- Length of `addChainGates u` is `u + 1`. -/
theorem addChainGates_length (u : Nat) : (addChainGates u).length = u + 1 := by
  induction u with
  | zero => rfl
  | succ u ih => simp [addChainGates, ih]

/-- **Explicit `[F-AT25-1]` Addition-Chain Counterexample (`at25_erratum_addition_chain_refutation`):**
At `u = 3`, `s = 1`, `d = 1`, `addChainCirc 3` is a well-formed univariate circuit with AT25
syntactic degree `d_3 = 1` and constant bit-bound `s = 1` computing `8x`:
- the printed bound `(s + |d + 1|) * (2 * d_u - 1)` evaluates to `(1 + 2) * 1 = 3`,
- the actual coefficient `8` has `intBitLen 8 = 4 > 3` (refuting the printed bound),
- the repaired bound `repairedExtractBitBound 1 1 3 1 = (3 + 2 + 1 + 2) * 1 = 8 ≥ 4` holds! -/
theorem at25_erratum_addition_chain_refutation :
    let C := addChainCirc 3
    let d := 1
    let s := 1
    let du := at25TotalDeg C
    let c1 := uniCoeff (extractUniPoly C d) 1
    C.WellFormed = true ∧
    ConstBitBound s C ∧
    du = 1 ∧
    c1 = 8 ∧
    intBitLen c1 = 4 ∧
    (s + bitLen (d + 1)) * (2 * du - 1) = 3 ∧
    (s + bitLen (d + 1)) * (2 * du - 1) < intBitLen c1 ∧
    intBitLen c1 ≤ repairedExtractBitBound d s 3 du := by
  have hwf : (addChainCirc 3).WellFormed = true := by decide
  have hcs : ConstBitBound 1 (addChainCirc 3) := by
    intro c hc; simp [addChainCirc, addChainGates] at hc
  have hdu : at25TotalDeg (addChainCirc 3) = 1 := by decide
  have hc1 : uniCoeff (extractUniPoly (addChainCirc 3) 1) 1 = 8 := by decide
  have hbl2 : bitLen 2 = 2 := by simpa using bitLen_two_pow 1
  have hbl8 : bitLen 8 = 4 := by simpa using bitLen_two_pow 3
  have hint8 : intBitLen 8 = 4 := hbl8
  refine ⟨hwf, hcs, hdu, hc1, ?_, ?_, ?_, ?_⟩
  · rw [hc1]; exact hint8
  · rw [hdu, hbl2]
  · rw [hdu, hc1, hbl2, hint8]; omega
  · rw [hdu, hc1, hint8]; unfold repairedExtractBitBound; rw [hbl2]; omega

/-- Evaluation of `uniPolyConst d c` at `z` is `c`. -/
theorem evalUniPoly_const (d : Nat) (c z : ℤ) : evalUniPoly (uniPolyConst d c) z = c := by
  have h := evalUniPoly_append_zeros [c] d z
  simpa [uniPolyConst, evalUniPoly] using h

/-- Evaluation of `uniPolyVar d` at `z` is `z` whenever `1 ≤ d`. -/
theorem evalUniPoly_var {d : Nat} (hd : 1 ≤ d) (z : ℤ) : evalUniPoly (uniPolyVar d) z = z := by
  cases d with
  | zero => omega
  | succ d' =>
      have h := evalUniPoly_append_zeros [0, 1] d' z
      simpa [uniPolyVar, evalUniPoly] using h

/-- Evaluation of `uniPolyAdd d p q` at `z` equals `evalUniPoly p z + evalUniPoly q z` whenever
`p` and `q` have length `d + 1`. -/
theorem evalUniPoly_add {d : Nat} {p q : List ℤ} (hp : p.length = d + 1) (hq : q.length = d + 1)
    (z : ℤ) : evalUniPoly (uniPolyAdd d p q) z = evalUniPoly p z + evalUniPoly q z := by
  rw [evalUniPoly_eq_sum, evalUniPoly_eq_sum, evalUniPoly_eq_sum]
  unfold evalUniPolySum
  rw [uniPolyAdd_length, hp, hq]
  have hgen : ∀ m ≤ d + 1,
      (List.range m).foldl (fun acc i => acc + uniCoeff (uniPolyAdd d p q) i * z ^ i) 0 =
        (List.range m).foldl (fun acc i => acc + uniCoeff p i * z ^ i) 0 +
        (List.range m).foldl (fun acc i => acc + uniCoeff q i * z ^ i) 0 := by
    intro m hm
    induction m with
    | zero => simp
    | succ m' ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (by omega), uniCoeff_uniPolyAdd d p q (by omega)]
        ring
  exact hgen (d + 1) (Nat.le_refl _)

/-- Evaluation of a polynomial whose coefficients above `k` vanish equals the truncated sum up to `k`. -/
private theorem evalUniPoly_eq_trunc_sum {p : List ℤ} {k : Nat}
    (hvan : ∀ i, k < i → uniCoeff p i = 0) (hk : k < p.length) (z : ℤ) :
    evalUniPoly p z = (List.range (k + 1)).foldl (fun acc i => acc + uniCoeff p i * z ^ i) 0 := by
  rw [evalUniPoly_eq_sum]
  unfold evalUniPolySum
  have haux : ∀ m, k + 1 ≤ m →
      (List.range m).foldl (fun acc i => acc + uniCoeff p i * z ^ i) 0 =
        (List.range (k + 1)).foldl (fun acc i => acc + uniCoeff p i * z ^ i) 0 := by
    intro m hm
    induction m with
    | zero => omega
    | succ m' ih =>
        by_cases heq : m' = k
        · subst heq; rfl
        · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            ih (by omega), hvan m' (by omega)]
          ring
  exact haux p.length (by omega)

/-- Convert `(List.range m).foldl (fun acc i => acc + f i) 0` to `∑ i ∈ Finset.range m, f i`. -/
private theorem foldl_range_add_eq_sum (m : Nat) (f : Nat → ℤ) :
    (List.range m).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m' ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ, ih]

/-- Exact Cauchy product evaluation: if `p` vanishes above `dp`, `q` vanishes above `dq`, and
`dp + dq ≤ d`, then `uniPolyMulTrunc d p q` vanishes above `dp + dq` and evaluates to
`evalUniPoly p z * evalUniPoly q z`. -/
theorem evalUniPoly_mulTrunc {d dp dq : Nat} {p q : List ℤ}
    (hp : p.length = d + 1) (hq : q.length = d + 1) (hd : dp + dq ≤ d)
    (hpv : ∀ i, dp < i → uniCoeff p i = 0) (hqv : ∀ i, dq < i → uniCoeff q i = 0) (z : ℤ) :
    (∀ i, dp + dq < i → uniCoeff (uniPolyMulTrunc d p q) i = 0) ∧
    evalUniPoly (uniPolyMulTrunc d p q) z = evalUniPoly p z * evalUniPoly q z := by
  have hvan : ∀ i, dp + dq < i → uniCoeff (uniPolyMulTrunc d p q) i = 0 := by
    intro i hi
    by_cases hid : i ≤ d
    · rw [uniCoeff_uniPolyMulTrunc d p q hid, foldl_range_add_eq_sum]
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases htm : dp < t
      · rw [hpv t htm, zero_mul]
      · rw [hqv (i - t) (by omega), mul_zero]
    · have hlen_mul : (uniPolyMulTrunc d p q).length ≤ i := by rw [uniPolyMulTrunc_length]; omega
      simp [uniCoeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen_mul]
  refine ⟨hvan, ?_⟩
  rw [evalUniPoly_eq_sum, evalUniPoly_eq_trunc_sum hpv (by omega : dp < p.length) z,
    evalUniPoly_eq_trunc_sum hqv (by omega : dq < q.length) z]
  unfold evalUniPolySum
  rw [uniPolyMulTrunc_length, foldl_range_add_eq_sum, foldl_range_add_eq_sum, foldl_range_add_eq_sum]
  let a : Nat → ℤ := fun t => uniCoeff p t * z ^ t
  let b : Nat → ℤ := fun j => uniCoeff q j * z ^ j
  have ha0 : ∀ t, dp < t → a t = 0 := fun t ht => by simp [a, hpv t ht]
  have hb0 : ∀ j, dq < j → b j = 0 := fun j hj => by simp [b, hqv j hj]
  have hstep1 : ∑ k ∈ Finset.range (d + 1), uniCoeff (uniPolyMulTrunc d p q) k * z ^ k =
      ∑ k ∈ Finset.range (d + 1), ∑ t ∈ Finset.range (d + 1), if t ≤ k then a t * b (k - t) else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [uniCoeff_uniPolyMulTrunc d p q hkd, foldl_range_add_eq_sum, Finset.sum_mul]
    have hsplit : ∑ t ∈ Finset.range (d + 1), (if t ≤ k then a t * b (k - t) else 0) =
        ∑ t ∈ Finset.range (k + 1), (if t ≤ k then a t * b (k - t) else 0) := by
      have hadd : d + 1 = (k + 1) + (d - k) := by omega
      rw [hadd, Finset.sum_range_add]
      have htail : ∑ x ∈ Finset.range (d - k),
          (if k + 1 + x ≤ k then a (k + 1 + x) * b (k - (k + 1 + x)) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp only [show ¬(k + 1 + x ≤ k) by omega, ↓reduceIte]
      rw [htail, add_zero]
    rw [hsplit]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    simp only [htk, ↓reduceIte]
    have hpow : z ^ k = z ^ t * z ^ (k - t) := by rw [← pow_add, show t + (k - t) = k by omega]
    dsimp only [a, b]; rw [hpow]; ring
  rw [hstep1, Finset.sum_comm]
  have hstep2 : ∑ t ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + 1),
        (if t ≤ k then a t * b (k - t) else 0) =
      ∑ t ∈ Finset.range (dp + 1), ∑ j ∈ Finset.range (dq + 1), a t * b j := by
    have houter : ∑ t ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + 1),
          (if t ≤ k then a t * b (k - t) else 0) =
        (∑ t ∈ Finset.range (dp + 1), ∑ k ∈ Finset.range (d + 1),
          (if t ≤ k then a t * b (k - t) else 0)) +
        ∑ x ∈ Finset.range (d - dp), ∑ k ∈ Finset.range (d + 1),
          (if dp + 1 + x ≤ k then a (dp + 1 + x) * b (k - (dp + 1 + x)) else 0) := by
      have hsum_eq : d + 1 = (dp + 1) + (d - dp) := by omega
      conv_lhs => arg 1; rw [hsum_eq]
      exact Finset.sum_range_add _ (dp + 1) (d - dp)
    rw [houter]
    have htail : ∑ x ∈ Finset.range (d - dp), ∑ k ∈ Finset.range (d + 1),
        (if dp + 1 + x ≤ k then a (dp + 1 + x) * b (k - (dp + 1 + x)) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => by
        split_ifs <;> simp [ha0 (dp + 1 + x) (by omega)]
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htdp : t ≤ dp := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hsp : d + 1 = t + (d + 1 - t) := by omega
    rw [hsp, Finset.sum_range_add]
    have hlo : ∑ x ∈ Finset.range t, (if t ≤ x then a t * b (x - t) else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        have hx' := Finset.mem_range.mp hx
        simp only [show ¬(t ≤ x) by omega, ↓reduceIte]
    rw [hlo, zero_add]
    have hhi : d + 1 - t = (dq + 1) + (d - t - dq) := by omega
    rw [hhi, Finset.sum_range_add]
    have htail2 : ∑ x ∈ Finset.range (d - t - dq),
        (if t ≤ t + (dq + 1 + x) then a t * b (t + (dq + 1 + x) - t) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        simp only [show t ≤ t + (dq + 1 + x) by omega, ↓reduceIte,
          Nat.add_sub_cancel_left, hb0 (dq + 1 + x) (by omega), mul_zero]
    rw [htail2, add_zero]
    refine Finset.sum_congr rfl fun j _ => by
      simp only [show t ≤ t + j by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [hstep2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum]

/-- **Lemma 3.8 (Univariate Coefficient Extraction in `S¹₂`):**
For every well-formed univariate integer algebraic circuit `C : AlgCircuit ℤ 1` with
`C.formalDegree ≤ d`, `P := extractUniPoly C d` belongs to `UniPoly(d)` and satisfies
`evalUniPoly P z = C.eval (fun _ => z)` for every `z : ℤ`. -/
theorem at25_lemma38_univariate_coeff_extraction (C : AlgCircuit ℤ 1) (d : Nat)
    (hwf : C.WellFormed = true) (hdeg : C.formalDegree ≤ d) :
    InUniPoly d (extractUniPoly C d) ∧
    ∀ z : ℤ, evalUniPoly (extractUniPoly C d) z = C.eval (fun _ => z) := by
  have hwf_and := (Bool.and_eq_true _ _).mp hwf
  have hout : C.out < C.gates.length := decide_eq_true_eq.mp hwf_and.2
  have hlen_out : InUniPoly d (extractUniPoly C d) :=
    extractUniPolyTable_mem_length C d C.out
      (by rw [extractUniPolyTable, extractUniPolyTableAux_length]; simpa using hout)
  refine ⟨hlen_out, fun z => ?_⟩
  have hgen : ∀ (tbl : List (List ℤ)) (vals : List ℤ) (degs : List Nat) (gs : List (AlgGate ℤ 1)),
      tbl.length = vals.length → tbl.length = degs.length → algGatesValid tbl.length gs = true →
      (∀ i < tbl.length, (tbl.getD i (uniPolyConst d 0)).length = d + 1) →
      (∀ i < tbl.length, degs.getD i 0 ≤ d →
        (∀ j, degs.getD i 0 < j → uniCoeff (tbl.getD i (uniPolyConst d 0)) j = 0) ∧
        evalUniPoly (tbl.getD i (uniPolyConst d 0)) z = vals.getD i 0) →
      ∀ u < tbl.length + gs.length, (evalGateDegs degs gs).getD u 0 ≤ d →
        (∀ j, (evalGateDegs degs gs).getD u 0 < j →
          uniCoeff ((extractUniPolyTableAux d tbl gs).getD u (uniPolyConst d 0)) j = 0) ∧
        evalUniPoly ((extractUniPolyTableAux d tbl gs).getD u (uniPolyConst d 0)) z =
          (evalAlgGates (RingHom.id ℤ) (fun _ => z) vals gs).getD u 0 := by
    intro tbl vals degs gs; induction gs generalizing tbl vals degs with
    | nil => intro _ _ _ _ hinv u hu hdu; exact hinv u (by omega) hdu
    | cons g gs ih =>
        intro htv htd hvalid hlen hinv u hu hdu
        simp only [algGatesValid, Bool.and_eq_true] at hvalid
        have hlen_next : ∀ i < (tbl ++ [extractUniGate d tbl g]).length,
            ((tbl ++ [extractUniGate d tbl g]).getD i (uniPolyConst d 0)).length = d + 1 := by
          intro i hi; rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < tbl.length
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]; exact hlen i hlt
          · have heq : i = tbl.length := by omega
            subst heq; rw [getD_snoc_self]; cases g <;> simp [extractUniGate]
        have hinv_next : ∀ i < (tbl ++ [extractUniGate d tbl g]).length,
            (degs ++ [evalGateDeg degs g]).getD i 0 ≤ d →
            (∀ j, (degs ++ [evalGateDeg degs g]).getD i 0 < j →
              uniCoeff ((tbl ++ [extractUniGate d tbl g]).getD i (uniPolyConst d 0)) j = 0) ∧
            evalUniPoly ((tbl ++ [extractUniGate d tbl g]).getD i (uniPolyConst d 0)) z =
              (vals ++ [evalAlgGate (RingHom.id ℤ) (fun _ => z) vals g]).getD i 0 := by
          intro i hi hdi; rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < tbl.length
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
              List.getElem?_append_left (by omega : i < degs.length),
              List.getElem?_append_left (by omega : i < vals.length)] at hdi ⊢
            exact hinv i hlt hdi
          · have heq : i = tbl.length := by omega
            subst heq
            have hd_s : (degs ++ [evalGateDeg degs g]).getD tbl.length 0 = evalGateDeg degs g := by
              rw [htd, getD_snoc_self]
            have hv_s : (vals ++ [evalAlgGate (RingHom.id ℤ) (fun _ => z) vals g]).getD tbl.length 0 =
                evalAlgGate (RingHom.id ℤ) (fun _ => z) vals g := by rw [htv, getD_snoc_self]
            rw [hd_s] at hdi; rw [getD_snoc_self, hd_s, hv_s]
            cases g with
            | const c =>
                refine ⟨fun j hj => ?_, by simpa [extractUniGate, evalAlgGate] using evalUniPoly_const d c z⟩
                cases j with
                | zero => simp [evalGateDeg] at hj
                | succ j' =>
                    simp [extractUniGate, uniPolyConst, uniCoeff, List.getD_eq_getElem?_getD, List.getElem?_replicate]
                    split_ifs <;> rfl
            | var _ =>
                have hd1 : 1 ≤ d := by simpa [evalGateDeg] using hdi
                refine ⟨fun j hj => ?_, by simpa [extractUniGate, evalAlgGate] using evalUniPoly_var hd1 z⟩
                cases d with
                | zero => omega
                | succ d' =>
                    cases j with
                    | zero => simp [evalGateDeg] at hj
                    | succ j1 =>
                        cases j1 with
                        | zero => simp [evalGateDeg] at hj
                        | succ j2 =>
                            simp [extractUniGate, uniPolyVar, uniCoeff, List.getD_eq_getElem?_getD,
                              List.getElem?_replicate]
                            split_ifs <;> rfl
            | add v w =>
                simp only [AlgGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
                simp only [evalGateDeg] at hdi
                have ihv := hinv v hvalid.1.1 (Nat.le_trans (le_max_left _ _) hdi)
                have ihw := hinv w hvalid.1.2 (Nat.le_trans (le_max_right _ _) hdi)
                refine ⟨fun j hj => ?_, ?_⟩
                · by_cases hjd : j ≤ d
                  · simp only [extractUniGate]; rw [uniCoeff_uniPolyAdd d _ _ hjd,
                      ihv.1 j (Nat.lt_of_le_of_lt (le_max_left _ _) hj),
                      ihw.1 j (Nat.lt_of_le_of_lt (le_max_right _ _) hj), add_zero]
                  · have hlen_add : (uniPolyAdd d (tbl.getD v (uniPolyConst d 0))
                        (tbl.getD w (uniPolyConst d 0))).length ≤ j := by
                      rw [uniPolyAdd_length]; omega
                    simp only [extractUniGate, uniCoeff]
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen_add]; rfl
                · simp only [extractUniGate, evalAlgGate]
                  rw [evalUniPoly_add (hlen v hvalid.1.1) (hlen w hvalid.1.2), ihv.2, ihw.2]
            | mul v w =>
                simp only [AlgGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
                simp only [evalGateDeg] at hdi
                have ihv := hinv v hvalid.1.1 (by omega); have ihw := hinv w hvalid.1.2 (by omega)
                have hmul := evalUniPoly_mulTrunc (hlen v hvalid.1.1) (hlen w hvalid.1.2) hdi ihv.1 ihw.1 z
                exact ⟨hmul.1, by simp only [extractUniGate, evalAlgGate]; rw [hmul.2, ihv.2, ihw.2]⟩
        rw [evalGateDegs] at hdu ⊢; rw [extractUniPolyTableAux, evalAlgGates]
        exact ih (tbl ++ [extractUniGate d tbl g]) (vals ++ [evalAlgGate (RingHom.id ℤ) (fun _ => z) vals g])
          (degs ++ [evalGateDeg degs g]) (by simp [htv]) (by simp [htd])
          (by simpa [List.length_append, List.length_singleton] using hvalid.2)
          hlen_next hinv_next u (by simp; rw [List.length_cons] at hu; omega) hdu
  exact (hgen [] [] [] C.gates rfl rfl hwf_and.1 (fun _ h => nomatch h) (fun _ h => nomatch h)
    C.out (by simpa using hout) hdeg).2

/-! ## Section 4: Clocked `CorePolyTimeFn` / `BMPolyTimeFn` / `PV₁` / `S¹₂` Realizers -/

/-- Lift any `CorePolyTimeFn f` simultaneously to physical clocked `BinaryMachine` computability
(`BMPolyTimeFn`), Cobham `PV₁` definability (`InPV1Func`), and `S¹₂` `Σ₁ᵇ`-witnessability
(`S12Sigma1bWitnessableFn`). -/
theorem corePolyTimeFn_to_pv1_and_s12 {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    BMPolyTimeFn f ∧ InPV1Func f ∧ S12Sigma1bWitnessableFn f := by
  have hbm : BMPolyTimeFn f := (corePolyTimeFn_iff_bmPolyTimeFn f).mp hf
  have hpv1 : InPV1Func f := (bellantoni_cook_fp_equivalence f).2.1.mpr hbm
  have hs12 : S12Sigma1bWitnessableFn f := (inPV1Func_iff_s12Sigma1bWitnessableFn f).mp hpv1
  exact ⟨hbm, hpv1, hs12⟩

/-- Helper: `encodeNatB 0 = []`. -/
@[simp] theorem encodeNatB_zero_eq : encodeNatB 0 = [] := by
  simp [encodeNatB]

/-- Helper: `addNatB (encodeNatB k) [true] = encodeNatB (k + 1)`. -/
theorem addNatB_encodeNatB_one (k : Nat) :
    addNatB (encodeNatB k) [true] = encodeNatB (k + 1) := by
  have hsp := addNatB_spec (encodeNatB k) [true]
  have hdec : decodeNatB (addNatB (encodeNatB k) [true]) = k + 1 := by
    rw [hsp.2.1, decodeNatB_encodeNatB]; rfl
  rw [← hdec, encodeNatB_decodeNatB hsp.1]

/-- Unary binary word representation of `k : Nat`: `List.replicate k true` (length `k`). -/
def unaryNat (k : Nat) : BWord :=
  List.replicate k true

/-- Length of `unaryNat k` is `k`. -/
@[simp] theorem unaryNat_length (k : Nat) : (unaryNat k).length = k :=
  List.length_replicate

/-- Unary length of any `CorePolyTimeFn` output lies in `CorePolyTimeFn`. -/
theorem core_unaryLen_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => unaryNat (f x).length) :=
  (core_unaryLenMul hf (core_const [true])).of_eq fun x => by
    simp [unaryNat]

/-- Unary saturating subtraction `a - b` by dropping `|b|` bits from `a`. -/
def subUnaryW (a b : BWord) : BWord :=
  b.foldl (fun acc _ => acc.tail) a

/-- `subUnaryW` on `unaryNat a` and `unaryNat b` equals `unaryNat (a - b)`. -/
theorem subUnaryW_unaryNat (a b : Nat) : subUnaryW (unaryNat a) (unaryNat b) = unaryNat (a - b) := by
  induction b generalizing a with
  | zero => simp [subUnaryW, unaryNat]
  | succ b ih =>
      unfold subUnaryW
      have hru : unaryNat (b + 1) = true :: unaryNat b := by simp [unaryNat, List.replicate_succ]
      rw [hru, List.foldl_cons]
      have htail : (unaryNat a).tail = unaryNat (a - 1) := by
        cases a with
        | zero => rfl
        | succ a' => simp [unaryNat, List.replicate_succ]
      rw [htail]
      have hres := ih (a - 1)
      rw [show a - 1 - b = a - (b + 1) by omega] at hres
      exact hres

/-- `subUnaryW` preserves `CorePolyTimeFn`. -/
theorem core_subUnaryW_of {fa fb : BWord → BWord} (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => subUnaryW (fa x) (fb x)) := by
  obtain ⟨Ca, Da, _, hCa⟩ := core_out_bound ha
  refine (core_loopBits_bounded hb ha (core_tailW_of (core_fst_of core_snd))
    (fun u acc => acc.length ≤ (fa u).length) Ca Da (fun _ => Nat.le_refl _)
    (fun u _ acc hacc => ?_)).of_eq fun _ => rfl
  refine ⟨Nat.le_trans hacc (hCa u), ?_⟩
  cases acc with
  | nil => simp at hacc ⊢
  | cons _ _ => simp at hacc ⊢; omega

/-- Unary comparison `|a| ≤ |b|` via emptiness of `subUnaryW a b`. -/
def leUnaryW (a b : BWord) : Bool :=
  (subUnaryW a b).isEmpty

/-- Exact semantics of `leUnaryW` on unary numerals. -/
theorem leUnaryW_unaryNat (a b : Nat) : leUnaryW (unaryNat a) (unaryNat b) = decide (a ≤ b) := by
  rw [leUnaryW, subUnaryW_unaryNat]
  cases h : a - b with
  | zero =>
      have hle : a ≤ b := by omega
      simp [unaryNat, hle]
  | succ k =>
      have hgt : ¬ (a ≤ b) := by omega
      simp [unaryNat, List.replicate_succ, hgt]

/-- `leUnaryW` lies in `CorePolyTimeFn`. -/
theorem core_leUnaryW_of {fa fb : BWord → BWord} (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => [leUnaryW (fa x) (fb x)]) :=
  core_isNil_of (core_subUnaryW_of ha hb)

/-- Unary maximum of two unary words. -/
def maxUnaryW (a b : BWord) : BWord :=
  if leUnaryW a b then b else a

/-- Exact semantics of `maxUnaryW` on unary numerals. -/
theorem maxUnaryW_unaryNat (a b : Nat) : maxUnaryW (unaryNat a) (unaryNat b) = unaryNat (max a b) := by
  unfold maxUnaryW
  rw [leUnaryW_unaryNat]
  by_cases h : a ≤ b
  · simp [h]
  · simp [h, Nat.max_eq_left (by omega : b ≤ a)]

/-- `maxUnaryW` lies in `CorePolyTimeFn`. -/
theorem core_maxUnaryW_of {fa fb : BWord → BWord} (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => maxUnaryW (fa x) (fb x)) :=
  core_iteBool (core_leUnaryW_of ha hb) hb ha

/-- Convert a unary word `u` to canonical binary `encodeNatB u.length` via a shrinking-fuel fold. -/
def natFromUnaryW (u : BWord) : BWord :=
  sndWord (u.foldl (fun acc _ =>
    let rem := fstWord acc
    let val := sndWord acc
    if rem.isEmpty then acc else pairWord rem.tail (addNatB val [true]))
    (pairWord u []))

/-- Exact semantics: `natFromUnaryW u = encodeNatB u.length`. -/
theorem natFromUnaryW_eq (u : BWord) : natFromUnaryW u = encodeNatB u.length := by
  let step : BWord → Bool → BWord := fun acc _ =>
    let rem := fstWord acc; let val := sndWord acc
    if rem.isEmpty then acc else pairWord rem.tail (addNatB val [true])
  have hgen : ∀ (L rem : BWord) (k : Nat), rem.length = L.length →
      L.foldl step (pairWord rem (encodeNatB k)) = pairWord [] (encodeNatB (k + L.length)) := by
    intro L
    induction L with
    | nil =>
        intro rem k h
        have hr : rem = [] := List.eq_nil_of_length_eq_zero h
        subst hr; simp
    | cons b bs ih =>
        intro rem k h
        cases rem with
        | nil => simp at h
        | cons r rs =>
            rw [List.foldl_cons]
            have hst : step (pairWord (r :: rs) (encodeNatB k)) b =
                pairWord rs (encodeNatB (k + 1)) := by
              simp [step, addNatB_encodeNatB_one]
            rw [hst, ih rs (k + 1) (by simp at h; omega), List.length_cons]
            rw [show k + 1 + bs.length = k + (bs.length + 1) by omega]
  unfold natFromUnaryW
  have h := hgen u u 0 rfl
  simpa [step, encodeNatB_zero_eq] using congrArg sndWord h

/-- `natFromUnaryW` lies in `CorePolyTimeFn`. -/
theorem core_natFromUnaryW_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => natFromUnaryW (f x)) := by
  let step : Bool → BWord → BWord → BWord := fun _ acc _ =>
    let rem := fstWord acc; let val := sndWord acc
    if rem.isEmpty then acc else pairWord rem.tail (addNatB val [true])
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of (core_fst_of hacc)) hacc
      (core_pair (core_tailW_of (core_fst_of hacc))
        (core_addNatB_of (core_snd_of hacc) (core_const [true])))).of_eq fun _ => rfl
  obtain ⟨Cf, Df, _, hCf⟩ := core_out_bound hf
  have hloop := core_loopBits_bounded hf (core_pair hf (core_const [])) hstep
    (fun u acc => ∃ rem k, acc = pairWord rem (encodeNatB k) ∧ rem.length + k = (f u).length)
    (3 * Cf + 2) Df (fun u => ⟨f u, 0, by simp [encodeNatB_zero_eq], Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, k, hacc, hl⟩ => by
      subst hacc
      have hf_le := hCf u
      have h1 : 1 ≤ (u.length + 1) ^ Df := Nat.one_le_pow Df _ (Nat.succ_pos _)
      have hkl : (encodeNatB k).length ≤ k := encodeNatB_length_le k
      have hbd : (pairWord rem (encodeNatB k)).length ≤ (3 * Cf + 2) * (u.length + 1) ^ Df := by
        rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]; omega
      refine ⟨hbd, ?_⟩
      cases rem with
      | nil => exact ⟨[], k, by simp [step], hl⟩
      | cons _ rs =>
          refine ⟨rs, k + 1, by simp [step, addNatB_encodeNatB_one], ?_⟩
          simp only [List.length_cons] at hl; omega)
  exact (core_snd_of hloop).of_eq fun _ => rfl

/-- Indexing into a `encodePairList` word by a unary index `idxU`. -/
def pairListNthW (xs idxU : BWord) : BWord :=
  fstWord (idxU.foldl (fun acc _ => sndWord acc) xs)

/-- Exact semantics of `pairListNthW` on `encodePairList L` and `unaryNat i`. -/
theorem pairListNthW_encodePairList (L : List BWord) (i : Nat) :
    pairListNthW (encodePairList L) (unaryNat i) = L.getD i [] := by
  have hdrop : ∀ (M : List BWord) (k : Nat),
      (unaryNat k).foldl (fun acc _ => sndWord acc) (encodePairList M) =
        encodePairList (M.drop k) := by
    intro M k
    induction k generalizing M with
    | zero => simp [unaryNat]
    | succ k ih =>
        rw [unaryNat, List.replicate_succ, List.foldl_cons]
        cases M with
        | nil =>
            have hsnd : sndWord [] = [] := rfl
            have h0 : encodePairList [] = [] := rfl
            rw [h0, hsnd, List.drop_nil]
            simpa [unaryNat, h0, List.drop_nil] using ih []
        | cons a as =>
            simp only [encodePairList, sndWord_pairWord, List.drop_succ_cons]
            exact ih as
  unfold pairListNthW
  rw [hdrop]
  cases h : L.drop i with
  | nil =>
      have hge : L.length ≤ i := List.drop_eq_nil_iff.mp h
      simp only [encodePairList, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge,
        Option.getD_none]
      rfl
  | cons a as =>
      have hget : L[i]? = some a := by
        let D := L.drop i
        have h0 : D[0]? = some a := by simp only [D]; rw [h]; rfl
        simpa [D, List.getElem?_drop] using h0
      simp only [encodePairList, fstWord_pairWord, List.getD_eq_getElem?_getD, hget, Option.getD_some]

/-- `pairListNthW` preserves `CorePolyTimeFn`. -/
theorem core_pairListNthW_of {fxs fidx : BWord → BWord}
    (hxs : CorePolyTimeFn fxs) (hidx : CorePolyTimeFn fidx) :
    CorePolyTimeFn (fun x => pairListNthW (fxs x) (fidx x)) := by
  obtain ⟨Cx, Dx, _, hCx⟩ := core_out_bound hxs
  refine core_fst_of ((core_loopBits_bounded hidx hxs (core_snd_of (core_fst_of core_snd))
    (fun u acc => acc.length ≤ (fxs u).length) Cx Dx (fun _ => Nat.le_refl _)
    (fun u _ acc hacc => ⟨Nat.le_trans hacc (hCx u), Nat.le_trans (sndWord_length_le acc) hacc⟩)).of_eq
    fun _ => rfl)

/-- Reverse a `encodePairList` word in one bounded fold over `xs`. -/
def pairListRevW (xs : BWord) : BWord :=
  sndWord (xs.foldl (fun acc _ =>
    let rem := fstWord acc
    let out := sndWord acc
    if rem.isEmpty then acc else pairWord (sndWord rem) (pairWord (fstWord rem) out))
    (pairWord xs []))

/-- Exact semantics of `pairListRevW` on `encodePairList L`. -/
theorem pairListRevW_encodePairList (L : List BWord) :
    pairListRevW (encodePairList L) = encodePairList L.reverse := by
  let step : BWord → Bool → BWord := fun acc _ =>
    let rem := fstWord acc
    let out := sndWord acc
    if rem.isEmpty then acc else pairWord (sndWord rem) (pairWord (fstWord rem) out)
  have hfold : ∀ (n : BWord) (M R : List BWord), M.length ≤ n.length →
      n.foldl step (pairWord (encodePairList M) (encodePairList R)) =
        pairWord [] (encodePairList (M.reverse ++ R)) := by
    intro n
    induction n with
    | nil =>
        intro M R hle
        cases M with
        | nil => rfl
        | cons _ _ => simp at hle
    | cons b bs ih =>
        intro M R hle
        rw [List.foldl_cons]
        cases M with
        | nil =>
            have hstep : step (pairWord (encodePairList []) (encodePairList R)) b =
                pairWord (encodePairList []) (encodePairList R) := by
              simp [step, encodePairList]
            rw [hstep]
            simpa [encodePairList] using ih [] R (Nat.zero_le _)
        | cons a as =>
            have hne : pairWord a (encodePairList as) ≠ [] := by
              intro h0
              have := congrArg List.length h0
              simp [pairWord_length] at this
            have hstep : step (pairWord (encodePairList (a :: as)) (encodePairList R)) b =
                pairWord (encodePairList as) (encodePairList (a :: R)) := by
              simp [step, encodePairList, hne]
            rw [hstep, ih as (a :: R) (by simp at hle; omega)]
            simp [List.reverse_cons, List.append_assoc]
  have hlen_le : ∀ M : List BWord, M.length ≤ (encodePairList M).length := by
    intro M
    induction M with
    | nil => simp [encodePairList]
    | cons a as ih => simp only [encodePairList, pairWord_length, List.length_cons]; omega
  unfold pairListRevW
  have h := hfold (encodePairList L) L [] (hlen_le L)
  simpa [step, encodePairList] using congrArg sndWord h

/-- Any nonempty word satisfies `2 * (fstWord w).length + (sndWord w).length + 1 ≤ w.length`. -/
theorem pairWord_parts_length_le {w : BWord} (hne : w ≠ []) :
    2 * (fstWord w).length + (sndWord w).length + 1 ≤ w.length := by
  cases hu : unpairWord w with
  | none =>
      have h1 : 1 ≤ w.length := by cases w with | nil => exact absurd rfl hne | cons _ _ => simp
      have hf0 : fstWord w = [] := by simp [fstWord, hu]
      have hs0 : sndWord w = [] := by simp [sndWord, hu]
      rw [hf0, hs0]; simp; omega
  | some p =>
      have hpw := (CuttingPlanesWordArith.pairWord_of_unpair_isSome (by rw [hu]; rfl)).symm
      have := congrArg List.length hpw
      rw [pairWord_length] at this
      omega

/-- `pairListRevW` preserves `CorePolyTimeFn`. -/
theorem core_pairListRevW_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => pairListRevW (f x)) := by
  let step : Bool → BWord → BWord → BWord := fun _ acc _ =>
    let rem := fstWord acc
    let out := sndWord acc
    if rem.isEmpty then acc else pairWord (sndWord rem) (pairWord (fstWord rem) out)
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc
      (core_pair (core_snd_of hrem) (core_pair (core_fst_of hrem) hout))).of_eq fun _ => rfl
  obtain ⟨Cf, Df, _, hCf⟩ := core_out_bound hf
  have hloop := core_loopBits_bounded hf (core_pair hf (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length ≤ (f u).length)
    (2 * Cf + 2) Df (fun u => ⟨f u, [], rfl, by simp⟩)
    (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc
      have hf_le := hCf u
      have h1 : 1 ≤ (u.length + 1) ^ Df := Nat.one_le_pow Df _ (Nat.succ_pos _)
      have hbd : (pairWord rem out).length ≤ (2 * Cf + 2) * (u.length + 1) ^ Df := by
        rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]; omega
      refine ⟨hbd, ?_⟩
      by_cases hemp : rem = []
      · subst hemp
        exact ⟨[], out, by simp [step], hl⟩
      · have hparts := pairWord_parts_length_le hemp
        refine ⟨sndWord rem, pairWord (fstWord rem) out, by simp [step, hemp], ?_⟩
        rw [pairWord_length]; omega)
  exact (core_snd_of hloop).of_eq fun _ => rfl

/-- Canonical encoding of a univariate integer polynomial `P : List ℤ` as a `pairList` of
`encodeIntB` words. -/
def encodeUniPolyW (P : List ℤ) : BWord :=
  encodePairList (P.map encodeIntB)

/-- Clocked Horner evaluation `evalUniPolyW (pairWord polyW xW)` computing `encodeIntB (P(x))`. -/
def evalUniPolyW (inp : BWord) : BWord :=
  let polyW := fstWord inp
  let xW := sndWord inp
  let revW := pairListRevW polyW
  sndWord (polyW.foldl (fun acc _ =>
    let rem := fstWord acc
    let val := sndWord acc
    if rem.isEmpty then acc
    else pairWord (sndWord rem) (addIntB (mulIntB val xW) (fstWord rem)))
    (pairWord revW (encodeIntB 0)))

/-- Exact semantic correctness of `evalUniPolyW` on encoded `(P, z)`. -/
theorem evalUniPolyW_spec (P : List ℤ) (z : ℤ) :
    evalUniPolyW (pairWord (encodeUniPolyW P) (encodeIntB z)) = encodeIntB (evalUniPoly P z) := by
  let xW := encodeIntB z
  let step : BWord → Bool → BWord := fun acc _ =>
    let rem := fstWord acc
    let val := sndWord acc
    if rem.isEmpty then acc
    else pairWord (sndWord rem) (addIntB (mulIntB val xW) (fstWord rem))
  have hfold : ∀ (n : BWord) (M : List ℤ) (v : ℤ), M.length ≤ n.length →
      n.foldl step (pairWord (encodeUniPolyW M) (encodeIntB v)) =
        pairWord [] (encodeIntB (M.foldl (fun acc c => acc * z + c) v)) := by
    intro n
    induction n with
    | nil =>
        intro M v hle
        cases M with
        | nil => rfl
        | cons _ _ => simp at hle
    | cons b bs ih =>
        intro M v hle
        rw [List.foldl_cons]
        cases M with
        | nil =>
            have hst : step (pairWord (encodeUniPolyW []) (encodeIntB v)) b =
                pairWord (encodeUniPolyW []) (encodeIntB v) := by
              simp [step, encodeUniPolyW, encodePairList]
            rw [hst]
            simpa [encodeUniPolyW, encodePairList] using ih [] v (Nat.zero_le _)
        | cons c cs =>
            have hne : pairWord (encodeIntB c) (encodePairList (cs.map encodeIntB)) ≠ [] := by
              intro h0; have := congrArg List.length h0; simp [pairWord_length] at this
            have hmul : mulIntB (encodeIntB v) xW = encodeIntB (v * z) := by
              rw [mulIntB_eq, (encodeIntB_spec v).2, (encodeIntB_spec z).2]
            have hadd : addIntB (encodeIntB (v * z)) (encodeIntB c) = encodeIntB (v * z + c) := by
              rw [addIntB_eq, (encodeIntB_spec (v * z)).2, (encodeIntB_spec c).2]
            have hst : step (pairWord (encodeUniPolyW (c :: cs)) (encodeIntB v)) b =
                pairWord (encodeUniPolyW cs) (encodeIntB (v * z + c)) := by
              simp [step, encodeUniPolyW, encodePairList, hne, hmul, hadd]
            rw [hst, List.foldl_cons, ih cs (v * z + c) (by simp at hle; omega)]
  have hlen : P.reverse.length ≤ (encodeUniPolyW P).length := by
    rw [List.length_reverse]
    have haux : ∀ L : List ℤ, L.length ≤ (encodeUniPolyW L).length := by
      intro L
      induction L with
      | nil => simp [encodeUniPolyW, encodePairList]
      | cons c cs ih =>
          unfold encodeUniPolyW at ih ⊢
          simp only [List.map_cons, encodePairList, pairWord_length, List.length_cons]
          omega
    exact haux P
  unfold evalUniPolyW
  simp only [fstWord_pairWord, sndWord_pairWord]
  have hrev : pairListRevW (encodeUniPolyW P) = encodeUniPolyW P.reverse := by
    unfold encodeUniPolyW
    rw [pairListRevW_encodePairList, List.map_reverse]
  rw [hrev]
  have h := hfold (encodeUniPolyW P) P.reverse 0 hlen
  rw [← evalUniPolyHorner_eq P z]
  unfold evalUniPolyHorner
  simpa [step, xW] using congrArg sndWord h

/-- `pairListRevW w` has length at most `w.length`. -/
theorem pairListRevW_length_le (w : BWord) : (pairListRevW w).length ≤ w.length := by
  let rstep : BWord → Bool → BWord := fun acc _ =>
    let rem := fstWord acc; let out := sndWord acc
    if rem.isEmpty then acc else pairWord (sndWord rem) (pairWord (fstWord rem) out)
  have hinv : ∀ (L rem out : BWord), rem.length + out.length ≤ w.length →
      ∃ rem' out', L.foldl rstep (pairWord rem out) = pairWord rem' out' ∧ rem'.length + out'.length ≤ w.length := by
    intro L; induction L with
    | nil => intro rem out hl; exact ⟨rem, out, rfl, hl⟩
    | cons _ bs ih =>
        intro rem out hl; rw [List.foldl_cons]
        by_cases hemp : rem = []
        · subst hemp; obtain ⟨r', o', heq, hl'⟩ := ih [] out hl; exact ⟨r', o', by simpa [rstep] using heq, hl'⟩
        · have hparts := pairWord_parts_length_le hemp
          obtain ⟨r', o', heq, hl'⟩ := ih (sndWord rem) (pairWord (fstWord rem) out) (by rw [pairWord_length]; omega)
          exact ⟨r', o', by simpa [rstep, hemp] using heq, hl'⟩
  obtain ⟨r', o', heq, hl'⟩ := hinv w w [] (by simp)
  have hs := congrArg sndWord heq; simp only [rstep, sndWord_pairWord] at hs; unfold pairListRevW; rw [hs]; omega

/-- **`evalUniPolyW` is clocked `CorePolyTimeFn` (`core_evalUniPolyW`):**
polynomial-time Horner evaluation proved via quadratic bit-length invariant on arbitrary inputs. -/
theorem core_evalUniPolyW : CorePolyTimeFn evalUniPolyW := by
  let step : Bool → BWord → BWord → BWord := fun _ acc inp =>
    let rem := fstWord acc; let val := sndWord acc
    if rem.isEmpty then acc else pairWord (sndWord rem) (addIntB (mulIntB val (sndWord inp)) (fstWord rem))
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hinp : CorePolyTimeFn (fun p => sndWord (sndWord p)) := core_snd_of core_snd
  have hrem := core_fst_of hacc; have hval := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc (core_pair (core_snd_of hrem)
      (core_addIntB_of (core_mulIntB_of hval (core_snd_of hinp)) (core_fst_of hrem)))).of_eq fun _ => rfl
  have hloop := core_loopBits_bounded core_fst
    (core_pair (core_pairListRevW_of core_fst) (core_const (encodeIntB 0))) hstep
    (fun u acc => ∃ rem v, acc = pairWord rem (encodeIntB v) ∧ rem.length ≤ (fstWord u).length ∧
      intBitLen v ≤ ((fstWord u).length - rem.length) * ((sndWord u).length + 1) + (fstWord u).length)
    8 2 (fun u => ⟨pairListRevW (fstWord u), 0, rfl, pairListRevW_length_le (fstWord u), by simp [intBitLen]⟩)
    (fun u _ acc ⟨rem, v, hacc, hrl, hv⟩ => by
      subst hacc
      have hf_le := fstWord_length_le u; have hs_le := sndWord_length_le u
      have hlen_v : (encodeIntB v).length ≤ (u.length + 1) * (u.length + 1) + u.length + 3 := by
        rw [encodeIntB_length_eq_bitLen]
        have hm := Nat.mul_le_mul (by omega : (fstWord u).length - rem.length ≤ u.length + 1)
          (by omega : (sndWord u).length + 1 ≤ u.length + 1)
        omega
      have hbd : (pairWord rem (encodeIntB v)).length ≤ 8 * (u.length + 1) ^ 2 := by
        rw [pairWord_length, Nat.pow_two]
        have hsq : u.length + 1 ≤ (u.length + 1) * (u.length + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        omega
      refine ⟨hbd, ?_⟩
      by_cases hemp : rem = []
      · subst hemp; exact ⟨[], v, by simp [step], hrl, hv⟩
      · have hparts := pairWord_parts_length_le hemp
        have hfst_le : (fstWord rem).length ≤ (fstWord u).length := Nat.le_trans (fstWord_length_le rem) hrl
        let v' : ℤ := v * decodeIntB (sndWord u) + decodeIntB (fstWord rem)
        have hv'_eq : addIntB (mulIntB (encodeIntB v) (sndWord u)) (fstWord rem) = encodeIntB v' := by
          rw [mulIntB_eq, (encodeIntB_spec v).2, addIntB_eq, (encodeIntB_spec _).2]
        refine ⟨sndWord rem, v', by simp [step, hemp, hv'_eq], by omega, ?_⟩
        have hb1 := Nat.le_trans (intBitLen_mul_le v (decodeIntB (sndWord u)))
          (Nat.add_le_add_left (intBitLen_decodeIntB_le _) _)
        have hb2 := Nat.le_trans (intBitLen_decodeIntB_le (fstWord rem)) hfst_le
        have hb3 := intBitLen_add_le (v * decodeIntB (sndWord u)) (decodeIntB (fstWord rem))
        have hdiff := Nat.mul_le_mul_right ((sndWord u).length + 1)
          (by omega : (fstWord u).length - rem.length + 1 ≤ (fstWord u).length - (sndWord rem).length)
        rw [Nat.add_mul, Nat.one_mul] at hdiff
        have hmax : max (intBitLen (v * decodeIntB (sndWord u))) (intBitLen (decodeIntB (fstWord rem))) ≤
            ((fstWord u).length - rem.length) * ((sndWord u).length + 1) + (fstWord u).length + (sndWord u).length :=
          max_le (by omega) (by omega)
        dsimp only [v']; omega)
  exact (core_snd_of hloop).of_eq fun _ => rfl

/-- Clocked root enumerator `h_{P,q}(i)` on encoded `(polyW, (qUnary, iUnary))`. -/
def uniRootEnumW (inp : BWord) : BWord :=
  let polyW := fstWord inp; let qU := fstWord (sndWord inp); let iU := sndWord (sndWord inp)
  let res := qU.foldl (fun acc _ =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let curNat := fstWord (fstWord st); let cntU := sndWord (fstWord st)
      let found := fstWord (sndWord st) == [true]
      let isRoot := evalUniPolyW (pairWord polyW (mkIntB false curNat)) == encodeIntB 0
      let nextFound :=
        if isRoot then if !found && (cntU == iU) then pairWord [true] curNat else sndWord st
        else sndWord st
      pairWord rem.tail (pairWord (pairWord (addNatB curNat [true]) (if isRoot then true :: cntU else cntU)) nextFound))
    (pairWord qU (pairWord (pairWord [] []) (pairWord [false] [])))
  let st := sndWord res
  if fstWord (sndWord st) == [true] then sndWord (sndWord st) else fstWord (fstWord st)

/-- One-indexed clocked root enumerator `h_{P,q} : [d] → S_q ∪ {q}` matching AT25 §3.2. -/
def uniRootEnum1W (inp : BWord) : BWord :=
  let polyW := fstWord inp; let qU := fstWord (sndWord inp); let iU := sndWord (sndWord inp)
  if iU.isEmpty then natFromUnaryW qU else uniRootEnumW (pairWord polyW (pairWord qU iU.tail))

/-- Exact semantic correctness of `uniRootEnumW` on encoded `(P, q, i)`. -/
theorem uniRootEnumW_spec (P : List ℤ) (q i : Nat) :
    uniRootEnumW (pairWord (encodeUniPolyW P) (pairWord (unaryNat q) (unaryNat i))) =
      encodeNatB (uniRootEnum P q i) := by
  let polyW := encodeUniPolyW P; let iU := unaryNat i
  let step : BWord → Bool → BWord := fun acc _ =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let curNat := fstWord (fstWord st); let cntU := sndWord (fstWord st)
      let found := fstWord (sndWord st) == [true]
      let isRoot := evalUniPolyW (pairWord polyW (mkIntB false curNat)) == encodeIntB 0
      let nextFound :=
        if isRoot then if !found && (cntU == iU) then pairWord [true] curNat else sndWord st
        else sndWord st
      pairWord rem.tail (pairWord (pairWord (addNatB curNat [true]) (if isRoot then true :: cntU else cntU)) nextFound)
  have hfold : ∀ (m r : Nat),
      (unaryNat m).foldl step (pairWord (unaryNat (m + r)) (pairWord (pairWord [] []) (pairWord [false] []))) =
        let roots := uniRootsList P m
        pairWord (unaryNat r) (pairWord (pairWord (encodeNatB m) (unaryNat roots.length))
          (match roots[i]? with | none => pairWord [false] [] | some w => pairWord [true] (encodeNatB w))) := by
    intro m; induction m with
    | zero => intro r; simp [unaryNat, uniRootsList]
    | succ m' ih =>
        intro r
        have hrep : unaryNat (m' + 1) = unaryNat m' ++ [true] := by simp [unaryNat, List.replicate_succ']
        rw [hrep, show m' + 1 + r = m' + (r + 1) by omega,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ih (r + 1)]
        have hinc := addNatB_encodeNatB_one m'
        have hmk : mkIntB false (encodeNatB m') = encodeIntB (m' : ℤ) := by
          have h := mkIntB_spec false (encodeNatB m'); rw [decodeNatB_encodeNatB] at h; simpa using h
        have hev : evalUniPolyW (pairWord polyW (mkIntB false (encodeNatB m'))) =
            encodeIntB (evalUniPoly P (m' : ℤ)) := by
          rw [hmk]; exact evalUniPolyW_spec P (m' : ℤ)
        have hroots : uniRootsList P (m' + 1) =
            uniRootsList P m' ++ if evalUniPoly P (m' : ℤ) = 0 then [m'] else [] := by
          unfold uniRootsList; rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
          by_cases hz : evalUniPoly P (m' : ℤ) = 0 <;> simp [hz]
        have hisRoot : (evalUniPolyW (pairWord polyW (mkIntB false (encodeNatB m'))) == encodeIntB 0) =
            decide (evalUniPoly P (m' : ℤ) = 0) := by
          rw [hev]; by_cases hz : evalUniPoly P (m' : ℤ) = 0
          · simp [hz]
          · simp only [hz, decide_false, beq_eq_false_iff_ne]; intro heq; exact hz (encodeIntB_inj heq)
        have htail : (unaryNat (r + 1)).tail = unaryNat r := by simp [unaryNat, List.replicate_succ]
        have hne : (unaryNat (r + 1)).isEmpty = false := by simp [unaryNat, List.replicate_succ]
        dsimp only [step]
        simp only [fstWord_pairWord, sndWord_pairWord, hne, Bool.false_eq_true, ↓reduceIte, htail, hisRoot, hinc]
        rw [hroots]
        by_cases hz : evalUniPoly P (m' : ℤ) = 0
        · simp only [hz, decide_true, ↓reduceIte, List.length_append, List.length_singleton]
          have hunary : true :: unaryNat (uniRootsList P m').length = unaryNat ((uniRootsList P m').length + 1) := by
            simp [unaryNat, List.replicate_succ]
          rw [hunary]; set R := uniRootsList P m'; let R' := R ++ [m']
          cases hget : R[i]? with
          | some w =>
              have hilt : i < R.length := (List.getElem?_eq_some_iff.mp hget).1
              have hget' : R'[i]? = some w := by simp only [R']; rw [List.getElem?_append_left hilt, hget]
              change _ = pairWord (unaryNat r) (pairWord (pairWord (encodeNatB (m' + 1)) (unaryNat (R.length + 1)))
                (match R'[i]? with | none => pairWord [false] [] | some w => pairWord [true] (encodeNatB w)))
              simp [hget']
          | none =>
              have hige : R.length ≤ i := List.getElem?_eq_none_iff.mp hget
              change _ = pairWord (unaryNat r) (pairWord (pairWord (encodeNatB (m' + 1)) (unaryNat (R.length + 1)))
                (match R'[i]? with | none => pairWord [false] [] | some w => pairWord [true] (encodeNatB w)))
              by_cases heq : R.length = i
              · have hbeq : (unaryNat R.length == iU) = true := by simp [iU, heq]
                have hget' : R'[i]? = some m' := by
                  simp only [R']; rw [List.getElem?_append_right hige, heq, Nat.sub_self]; rfl
                simp [hbeq, hget']
              · have hbeq : (unaryNat R.length == iU) = false := by
                  simp only [beq_eq_false_iff_ne, iU]
                  intro hu; exact heq (by simpa [unaryNat_length] using congrArg List.length hu)
                have hget' : R'[i]? = none := by simp only [R']; rw [List.getElem?_eq_none (by simp; omega)]
                simp [hbeq, hget']
        · simp [hz]
  unfold uniRootEnumW uniRootEnum; simp only [fstWord_pairWord, sndWord_pairWord]
  have h := hfold q 0; rw [Nat.add_zero] at h; dsimp only [step, polyW, iU] at h
  rw [h, List.getD_eq_getElem?_getD]; let R := uniRootsList P q; change (if _ then _ else _) = _; cases R[i]? <;> simp

/-- Exact semantic correctness of 1-indexed `uniRootEnum1W`. -/
theorem uniRootEnum1W_spec (P : List ℤ) (q i : Nat) :
    uniRootEnum1W (pairWord (encodeUniPolyW P) (pairWord (unaryNat q) (unaryNat i))) =
      encodeNatB (uniRootEnum1 P q i) := by
  unfold uniRootEnum1W uniRootEnum1; simp only [fstWord_pairWord, sndWord_pairWord]
  cases i with
  | zero => simp [unaryNat, natFromUnaryW_eq]
  | succ i' =>
      simp only [unaryNat, List.replicate_succ, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.tail_cons, Nat.succ_ne_zero, Nat.add_sub_cancel]
      exact uniRootEnumW_spec P q i'

/-- **`uniRootEnumW` (`h_{P,q}`) is clocked `CorePolyTimeFn` (`core_uniRootEnumW`):**
linear-space shrinking-fuel fold over `qU` calling clocked `evalUniPolyW` at each grid point. -/
theorem core_uniRootEnumW : CorePolyTimeFn uniRootEnumW := by
  let step : Bool → BWord → BWord → BWord := fun _ acc inp =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let polyW := fstWord inp; let iU := sndWord (sndWord inp)
      let curNat := fstWord (fstWord st); let cntU := sndWord (fstWord st)
      let found := fstWord (sndWord st) == [true]
      let isRoot := evalUniPolyW (pairWord polyW (mkIntB false curNat)) == encodeIntB 0
      let nextFound :=
        if isRoot then if !found && (cntU == iU) then pairWord [true] curNat else sndWord st
        else sndWord st
      pairWord rem.tail (pairWord (pairWord (addNatB curNat [true]) (if isRoot then true :: cntU else cntU)) nextFound)
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hinp : CorePolyTimeFn (fun p => sndWord (sndWord p)) := core_snd_of core_snd
  have hrem := core_fst_of hacc; have hst := core_snd_of hacc
  have hcur := core_fst_of (core_fst_of hst); have hcnt := core_snd_of (core_fst_of hst); have hfp := core_snd_of hst
  have hfound : CorePolyTimeFn (fun p => [fstWord (sndWord (sndWord (fstWord (sndWord p)))) == [true]]) :=
    core_eq (core_fst_of hfp) (core_const [true])
  have hisRoot : CorePolyTimeFn (fun p =>
      [evalUniPolyW (pairWord (fstWord (sndWord (sndWord p)))
        (mkIntB false (fstWord (fstWord (sndWord (fstWord (sndWord p))))))) == encodeIntB 0]) :=
    core_eq (core_comp core_evalUniPolyW (core_pair (core_fst_of hinp) (core_mkIntB_of (core_const [false]) hcur)))
      (core_const (encodeIntB 0))
  have hcond : CorePolyTimeFn (fun p =>
      [!(fstWord (sndWord (sndWord (fstWord (sndWord p)))) == [true]) &&
        (sndWord (fstWord (sndWord (fstWord (sndWord p)))) == sndWord (sndWord (sndWord (sndWord p))))]) :=
    (core_iteBool (core_notW hfound) (core_eq hcnt (core_snd_of (core_snd_of hinp)))
      (core_const [false])).of_eq fun p => by
      cases (fstWord (sndWord (sndWord (fstWord (sndWord p)))) == [true]) <;> rfl
  have hnextFound := core_iteBool hisRoot (core_iteBool hcond (core_pair (core_const [true]) hcur) hfp) hfp
  have hnextCnt := core_iteBool hisRoot (core_consBit_of hcnt true) hcnt
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_pair (core_pair (core_addNatB_of hcur (core_const [true])) hnextCnt) hnextFound))).of_eq fun _ => rfl
  have hqU : CorePolyTimeFn (fun u => fstWord (sndWord u)) := core_fst_of core_snd
  have hloop := core_loopBits_bounded hqU
    (core_pair hqU (core_const (pairWord (pairWord [] []) (pairWord [false] [])))) hstep
    (fun u acc => ∃ rem k cnt found res,
      acc = pairWord rem (pairWord (pairWord (encodeNatB k) cnt) (pairWord [found] res)) ∧
      rem.length + k = (fstWord (sndWord u)).length ∧ cnt.length ≤ k ∧ res.length ≤ k)
    16 1 (fun u => ⟨fstWord (sndWord u), 0, [], false, [], by simp [encodeNatB_zero_eq],
      Nat.add_zero _, Nat.le_refl _, Nat.le_refl _⟩)
    (fun u _ acc ⟨rem, k, cnt, found, res, hacc, hl, hcnt, hres⟩ => by
      subst hacc
      have hq_le := Nat.le_trans (fstWord_length_le (sndWord u)) (sndWord_length_le u)
      have hkl := encodeNatB_length_le k
      have hbd : (pairWord rem (pairWord (pairWord (encodeNatB k) cnt) (pairWord [found] res))).length ≤
          16 * (u.length + 1) ^ 1 := by
        simp only [pairWord_length, List.length_singleton, Nat.pow_one]; omega
      refine ⟨hbd, ?_⟩
      cases rem with
      | nil => exact ⟨[], k, cnt, found, res, by simp [step], hl, hcnt, hres⟩
      | cons _ rs =>
          dsimp only [step]
          simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            List.tail_cons, addNatB_encodeNatB_one]
          by_cases hr : (evalUniPolyW (pairWord (fstWord u) (mkIntB false (encodeNatB k))) == encodeIntB 0) = true
          · simp only [hr, ↓reduceIte]
            by_cases hc : (!([found] == [true]) && (cnt == sndWord (sndWord u))) = true
            · simp only [hc, ↓reduceIte]
              exact ⟨rs, k + 1, true :: cnt, true, encodeNatB k, rfl, by simp at hl; omega, by simp; omega, by omega⟩
            · simp only [hc, Bool.false_eq_true, ↓reduceIte]
              exact ⟨rs, k + 1, true :: cnt, found, res, rfl, by simp at hl; omega, by simp; omega, by omega⟩
          · simp only [hr, Bool.false_eq_true, ↓reduceIte]
            exact ⟨rs, k + 1, cnt, found, res, rfl, by simp at hl; omega, by omega, by omega⟩)
  have hstOut := core_snd_of hloop
  exact (core_iteBool (core_eq (core_fst_of (core_snd_of hstOut)) (core_const [true]))
    (core_snd_of (core_snd_of hstOut)) (core_fst_of (core_fst_of hstOut))).of_eq fun _ => rfl

/-- One-indexed `uniRootEnum1W` lies in `CorePolyTimeFn`. -/
theorem core_uniRootEnum1W : CorePolyTimeFn uniRootEnum1W :=
  (core_iteBool (core_isNil_of (core_snd_of core_snd)) (core_natFromUnaryW_of (core_fst_of core_snd))
    (core_comp core_uniRootEnumW (core_pair core_fst (core_pair (core_fst_of core_snd)
      (core_tailW_of (core_snd_of core_snd)))))).of_eq fun _ => rfl

/-- Physical clocked `BinaryMachine`, Cobham `PV₁`, and `S¹₂` witnessing package for `evalUniPolyW`,
`uniRootEnumW`, and `uniRootEnum1W`. -/
theorem pv_evalUniPolyW_and_uniRootEnumW :
    (BMPolyTimeFn evalUniPolyW ∧ InPV1Func evalUniPolyW ∧ S12Sigma1bWitnessableFn evalUniPolyW) ∧
    (BMPolyTimeFn uniRootEnumW ∧ InPV1Func uniRootEnumW ∧ S12Sigma1bWitnessableFn uniRootEnumW) ∧
    (BMPolyTimeFn uniRootEnum1W ∧ InPV1Func uniRootEnum1W ∧ S12Sigma1bWitnessableFn uniRootEnum1W) :=
  ⟨corePolyTimeFn_to_pv1_and_s12 core_evalUniPolyW,
   corePolyTimeFn_to_pv1_and_s12 core_uniRootEnumW,
   corePolyTimeFn_to_pv1_and_s12 core_uniRootEnum1W⟩

/-! ### Section 4b: Clocked Univariate Coefficient Extraction (`polynomial(C, d)`) -/

/-- Canonical encoding of a univariate integer algebraic gate as `(tag, payload)`. -/
def encodeAlgGate1W : AlgGate ℤ 1 → BWord
  | .const c => pairWord [] (encodeIntB c)
  | .var _ => pairWord [true] []
  | .add i j => pairWord [true, true] (pairWord (unaryNat i) (unaryNat j))
  | .mul i j => pairWord [true, true, true] (pairWord (unaryNat i) (unaryNat j))

/-- Canonical encoding of a univariate integer algebraic circuit as `(gatesW, outU)`. -/
def encodeAlgCircuit1W (C : AlgCircuit ℤ 1) : BWord :=
  pairWord (encodePairList (C.gates.map encodeAlgGate1W)) (unaryNat C.out)

/-- Length of `pairListNthW xs idxU` never exceeds `xs.length`. -/
theorem pairListNthW_length_le (xs idxU : BWord) : (pairListNthW xs idxU).length ≤ xs.length := by
  have hfold : ∀ (L acc : BWord), (L.foldl (fun a _ => sndWord a) acc).length ≤ acc.length := by
    intro L
    induction L with
    | nil => intro acc; exact Nat.le_refl _
    | cons _ bs ih =>
        intro acc
        rw [List.foldl_cons]
        exact Nat.le_trans (ih (sndWord acc)) (sndWord_length_le acc)
  unfold pairListNthW
  exact Nat.le_trans (fstWord_length_le _) (hfold idxU xs)

/-- Decoding the empty word as an integer gives `0`. -/
@[simp] theorem decodeIntB_nil : decodeIntB [] = 0 := by
  rfl

/-- Decoding the head of `encodeUniPolyW (p.drop k)` yields `uniCoeff p k`. -/
theorem decodeIntB_fstWord_encodeUniPolyW_drop (p : List ℤ) (k : Nat) :
    decodeIntB (fstWord (encodeUniPolyW (p.drop k))) = uniCoeff p k := by
  cases h : p.drop k with
  | nil =>
      have hge : p.length ≤ k := List.drop_eq_nil_iff.mp h
      simp only [encodeUniPolyW, List.map_nil, encodePairList, uniCoeff,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
      rfl
  | cons a as =>
      have hget : p[k]? = some a := by
        let D := p.drop k
        have h0 : D[0]? = some a := by simp only [D]; rw [h]; rfl
        simpa [D, List.getElem?_drop] using h0
      simp only [encodeUniPolyW, List.map_cons, encodePairList, fstWord_pairWord,
        (encodeIntB_spec a).2, uniCoeff, List.getD_eq_getElem?_getD, hget, Option.getD_some]

/-- Advancing one coefficient in `encodeUniPolyW (p.drop m)` equals `encodeUniPolyW (p.drop (m + 1))`. -/
theorem sndWord_encodeUniPolyW_drop (p : List ℤ) (m : Nat) :
    sndWord (encodeUniPolyW (p.drop m)) = encodeUniPolyW (p.drop (m + 1)) := by
  have hdt : ∀ (L : List ℤ) (k : Nat), L.drop (k + 1) = (L.drop k).tail := by
    intro L k
    induction k generalizing L with
    | zero => cases L <;> rfl
    | succ k ih =>
        cases L with
        | nil => rfl
        | cons _ xs => exact ih xs
  cases h : p.drop m with
  | nil =>
      rw [hdt p m, h]; rfl
  | cons a as =>
      rw [hdt p m, h]; simp [encodeUniPolyW, encodePairList]

/-- Clocked zero-tail constructor producing `encodeUniPolyW (List.replicate dU.length 0)`. -/
def zeroTailW (dU : BWord) : BWord :=
  sndWord (dU.foldl (fun acc _ =>
    let rem := fstWord acc
    let out := sndWord acc
    if rem.isEmpty then acc else pairWord rem.tail (pairWord (encodeIntB 0) out))
    (pairWord dU []))

/-- Exact semantics of `zeroTailW` on any word `u`. -/
theorem zeroTailW_eq (u : BWord) : zeroTailW u = encodeUniPolyW (List.replicate u.length 0) := by
  let step : BWord → Bool → BWord := fun acc _ =>
    let rem := fstWord acc; let out := sndWord acc
    if rem.isEmpty then acc else pairWord rem.tail (pairWord (encodeIntB 0) out)
  have hgen : ∀ (L rem : BWord) (k : Nat), rem.length = L.length →
      L.foldl step (pairWord rem (encodeUniPolyW (List.replicate k 0))) =
        pairWord [] (encodeUniPolyW (List.replicate (k + L.length) 0)) := by
    intro L
    induction L with
    | nil =>
        intro rem k h
        have hr : rem = [] := List.eq_nil_of_length_eq_zero h
        subst hr; simp
    | cons b bs ih =>
        intro rem k h
        cases rem with
        | nil => simp at h
        | cons r rs =>
            rw [List.foldl_cons]
            have hst : step (pairWord (r :: rs) (encodeUniPolyW (List.replicate k 0))) b =
                pairWord rs (encodeUniPolyW (List.replicate (k + 1) 0)) := by
              simp [step, encodeUniPolyW, encodePairList, List.replicate_succ]
            rw [hst, ih rs (k + 1) (by simp at h; omega), List.length_cons,
              show k + 1 + bs.length = k + (bs.length + 1) by omega]
  unfold zeroTailW
  have h := hgen u u 0 rfl
  simpa [step, encodeUniPolyW, encodePairList] using congrArg sndWord h

/-- `zeroTailW` preserves `CorePolyTimeFn`. -/
theorem core_zeroTailW_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => zeroTailW (f x)) := by
  let step : Bool → BWord → BWord → BWord := fun _ acc _ =>
    let rem := fstWord acc; let out := sndWord acc
    if rem.isEmpty then acc else pairWord rem.tail (pairWord (encodeIntB 0) out)
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of (core_fst_of hacc)) hacc
      (core_pair (core_tailW_of (core_fst_of hacc))
        (core_pair (core_const (encodeIntB 0)) (core_snd_of hacc)))).of_eq fun _ => rfl
  obtain ⟨Cf, Df, _, hCf⟩ := core_out_bound hf
  have h0len : (encodeIntB 0).length = 3 := by simp [encodeIntB_length_eq_bitLen, intBitLen]
  have hloop := core_loopBits_bounded hf (core_pair hf (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length * 7 + out.length = (f u).length * 7)
    (9 * Cf + 2) Df (fun u => ⟨f u, [], rfl, by simp⟩)
    (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc
      have hf_le := hCf u
      have h1 : 1 ≤ (u.length + 1) ^ Df := Nat.one_le_pow Df _ (Nat.succ_pos _)
      have hbd : (pairWord rem out).length ≤ (9 * Cf + 2) * (u.length + 1) ^ Df := by
        rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]; omega
      refine ⟨hbd, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [step], hl⟩
      | cons _ rs =>
          refine ⟨rs, pairWord (encodeIntB 0) out, by simp [step], ?_⟩
          rw [pairWord_length, h0len]; simp only [List.length_cons] at hl; omega)
  exact (core_snd_of hloop).of_eq fun _ => rfl

/-- Zero univariate polynomial word `encodeUniPolyW (uniPolyConst dU.length 0)`. -/
def zeroPolyW (dU : BWord) : BWord :=
  pairWord (encodeIntB 0) (zeroTailW dU)

/-- Constant univariate polynomial word with canonicalized head integer. -/
def constPolyW (dU cW : BWord) : BWord :=
  pairWord (addIntB cW (encodeIntB 0)) (zeroTailW dU)

/-- Indeterminate `x` univariate polynomial word matching `encodeUniPolyW (uniPolyVar dU.length)`. -/
def varPolyW (dU : BWord) : BWord :=
  if dU.isEmpty then pairWord (encodeIntB 0) []
  else pairWord (encodeIntB 0) (pairWord (encodeIntB 1) (zeroTailW dU.tail))

/-- Exact semantics of `zeroPolyW`, `constPolyW`, and `varPolyW`. -/
theorem basePolyW_spec (d : Nat) (cW : BWord) :
    zeroPolyW (unaryNat d) = encodeUniPolyW (uniPolyConst d 0) ∧
    constPolyW (unaryNat d) cW = encodeUniPolyW (uniPolyConst d (decodeIntB cW)) ∧
    varPolyW (unaryNat d) = encodeUniPolyW (uniPolyVar d) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [zeroPolyW, zeroTailW_eq, encodeUniPolyW, uniPolyConst, encodePairList]
  · have ha : addIntB cW (encodeIntB 0) = encodeIntB (decodeIntB cW) := by
      rw [addIntB_eq, (encodeIntB_spec 0).2, add_zero]
    simp [constPolyW, ha, zeroTailW_eq, encodeUniPolyW, uniPolyConst, encodePairList]
  · cases d with
    | zero => simp [varPolyW, unaryNat, encodeUniPolyW, uniPolyVar, encodePairList]
    | succ d' =>
        simp [varPolyW, unaryNat, List.replicate_succ, zeroTailW_eq, encodeUniPolyW,
          uniPolyVar, encodePairList]

/-- Clocked coefficient-wise polynomial addition `uniPolyAddW (pairWord dU (pairWord pW qW))`. -/
def uniPolyAddW (inp : BWord) : BWord :=
  let dU := fstWord inp
  let pW := fstWord (sndWord inp)
  let qW := sndWord (sndWord inp)
  let res := (true :: dU).foldl (fun acc _ =>
    let rem := fstWord acc
    let st := sndWord acc
    if rem.isEmpty then acc
    else
      let pR := fstWord (fstWord st)
      let qR := sndWord (fstWord st)
      let out := sndWord st
      pairWord rem.tail
        (pairWord (pairWord (sndWord pR) (sndWord qR))
          (pairWord (addIntB (fstWord pR) (fstWord qR)) out)))
    (pairWord (true :: dU) (pairWord (pairWord pW qW) []))
  pairListRevW (sndWord (sndWord res))

/-- Exact semantics of `uniPolyAddW` on encoded polynomials. -/
theorem uniPolyAddW_spec (d : Nat) (p q : List ℤ) :
    uniPolyAddW (pairWord (unaryNat d) (pairWord (encodeUniPolyW p) (encodeUniPolyW q))) =
      encodeUniPolyW (uniPolyAdd d p q) := by
  let step : BWord → Bool → BWord := fun acc _ =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let pR := fstWord (fstWord st); let qR := sndWord (fstWord st); let out := sndWord st
      pairWord rem.tail
        (pairWord (pairWord (sndWord pR) (sndWord qR))
          (pairWord (addIntB (fstWord pR) (fstWord qR)) out))
  have hfold : ∀ (m r : Nat),
      (unaryNat m).foldl step
        (pairWord (unaryNat (m + r))
          (pairWord (pairWord (encodeUniPolyW p) (encodeUniPolyW q)) [])) =
        pairWord (unaryNat r)
          (pairWord (pairWord (encodeUniPolyW (p.drop m)) (encodeUniPolyW (q.drop m)))
            (encodeUniPolyW (((List.range m).map fun k => uniCoeff p k + uniCoeff q k).reverse))) := by
    intro m
    induction m with
    | zero => intro r; simp [unaryNat, encodeUniPolyW, encodePairList]
    | succ m' ih =>
        intro r
        have hrep : unaryNat (m' + 1) = unaryNat m' ++ [true] := by simp [unaryNat, List.replicate_succ']
        rw [hrep, show m' + 1 + r = m' + (r + 1) by omega,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ih (r + 1)]
        have hadd : addIntB (fstWord (encodeUniPolyW (p.drop m')))
            (fstWord (encodeUniPolyW (q.drop m'))) =
            encodeIntB (uniCoeff p m' + uniCoeff q m') := by
          rw [addIntB_eq, decodeIntB_fstWord_encodeUniPolyW_drop,
            decodeIntB_fstWord_encodeUniPolyW_drop]
        have htail : (unaryNat (r + 1)).tail = unaryNat r := by simp [unaryNat, List.replicate_succ]
        have hne : (unaryNat (r + 1)).isEmpty = false := by simp [unaryNat, List.replicate_succ]
        dsimp only [step]
        rw [fstWord_pairWord, sndWord_pairWord, hne]
        simp only [Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord, htail,
          sndWord_encodeUniPolyW_drop, hadd]
        simp [List.range_succ, encodeUniPolyW, encodePairList]
  unfold uniPolyAddW uniPolyAdd; simp only [fstWord_pairWord, sndWord_pairWord]
  rw [show true :: unaryNat d = unaryNat (d + 1) by simp [unaryNat, List.replicate_succ]]
  have h := hfold (d + 1) 0; rw [Nat.add_zero] at h; dsimp only [step] at h
  rw [h, sndWord_pairWord, sndWord_pairWord]; unfold encodeUniPolyW
  rw [pairListRevW_encodePairList, ← List.map_reverse, List.reverse_reverse]

/-- `uniPolyAddW` is clocked `CorePolyTimeFn`. -/
theorem core_uniPolyAddW : CorePolyTimeFn uniPolyAddW := by
  let step : Bool → BWord → BWord → BWord := fun _ acc _ =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let pR := fstWord (fstWord st); let qR := sndWord (fstWord st); let out := sndWord st
      pairWord rem.tail
        (pairWord (pairWord (sndWord pR) (sndWord qR)) (pairWord (addIntB (fstWord pR) (fstWord qR)) out))
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc; have hst := core_snd_of hacc
  have hpR := core_fst_of (core_fst_of hst); have hqR := core_snd_of (core_fst_of hst); have hout := core_snd_of hst
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_pair (core_pair (core_snd_of hpR) (core_snd_of hqR))
        (core_pair (core_addIntB_of (core_fst_of hpR) (core_fst_of hqR)) hout)))).of_eq fun _ => rfl
  have hloop := core_loopBits_bounded (core_consBit_of core_fst true)
    (core_pair (core_consBit_of core_fst true)
      (core_pair (core_pair (core_fst_of core_snd) (core_snd_of core_snd)) (core_const []))) hstep
    (fun u acc => ∃ rem steps pR qR out, acc = pairWord rem (pairWord (pairWord pR qR) out) ∧
      rem.length + steps = (fstWord u).length + 1 ∧ pR.length ≤ u.length ∧ qR.length ≤ u.length ∧
      out.length ≤ steps * (4 * u.length + 9)) 24 2
    (fun u => ⟨true :: fstWord u, 0, fstWord (sndWord u), sndWord (sndWord u), [], rfl, by simp,
      Nat.le_trans (fstWord_length_le _) (sndWord_length_le u),
      Nat.le_trans (sndWord_length_le _) (sndWord_length_le u), Nat.zero_le _⟩)
    (fun u _ acc ⟨rem, steps, pR, qR, out, hacc, hl, hpL, hqL, hoL⟩ => by
      subst hacc; have hdL := fstWord_length_le u
      have hsq : u.length + 1 ≤ (u.length + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have hmul_o := Nat.mul_le_mul_right (4 * u.length + 9) (by omega : steps ≤ u.length + 1)
      have hsq1 : (u.length + 1) * (4 * u.length + 9) ≤ 9 * (u.length + 1) ^ 2 := by
        rw [show 9 * (u.length + 1) ^ 2 = (u.length + 1) * (9 * (u.length + 1)) by ring]
        exact Nat.mul_le_mul_left _ (by omega)
      refine ⟨by simp only [pairWord_length]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], steps, pR, qR, out, by simp [step], hl, hpL, hqL, hoL⟩
      | cons _ rs =>
          have haddL : (addIntB (fstWord pR) (fstWord qR)).length ≤ 2 * u.length + 4 := by
            rw [addIntB_eq, encodeIntB_length_eq_bitLen]
            have h1 := intBitLen_add_le (decodeIntB (fstWord pR)) (decodeIntB (fstWord qR))
            have h2 := Nat.le_trans (intBitLen_decodeIntB_le (fstWord pR)) (Nat.le_trans (fstWord_length_le _) hpL)
            have h3 := Nat.le_trans (intBitLen_decodeIntB_le (fstWord qR)) (Nat.le_trans (fstWord_length_le _) hqL)
            omega
          refine ⟨rs, steps + 1, sndWord pR, sndWord qR, pairWord (addIntB (fstWord pR) (fstWord qR)) out,
            by simp [step], by simp only [List.length_cons] at hl; omega,
            Nat.le_trans (sndWord_length_le _) hpL, Nat.le_trans (sndWord_length_le _) hqL, ?_⟩
          rw [pairWord_length, Nat.add_mul, Nat.one_mul]; omega)
  exact (core_pairListRevW_of (core_snd_of (core_snd_of hloop))).of_eq fun _ => rfl

/-- Single Cauchy convolution coefficient `uniPolyConvAtW (pairWord kU (pairWord pW qW))`
computing `∑_{t=0}^k p_t * q_{k-t}`. -/
def uniPolyConvAtW (inp : BWord) : BWord :=
  let kU := fstWord inp; let pW := fstWord (sndWord inp); let qW := sndWord (sndWord inp)
  let res := (true :: kU).foldl (fun acc _ =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let pR := fstWord (fstWord st); let jU := sndWord (fstWord st); let sumW := sndWord st
      pairWord rem.tail (pairWord (pairWord (sndWord pR) jU.tail)
        (addIntB sumW (mulIntB (fstWord pR) (pairListNthW qW jU)))))
    (pairWord (true :: kU) (pairWord (pairWord pW kU) (encodeIntB 0)))
  sndWord (sndWord res)

/-- Exact semantics of `uniPolyConvAtW` on encoded polynomials. -/
theorem uniPolyConvAtW_spec (k : Nat) (p q : List ℤ) :
    uniPolyConvAtW (pairWord (unaryNat k) (pairWord (encodeUniPolyW p) (encodeUniPolyW q))) =
      encodeIntB ((List.range (k + 1)).foldl (fun acc t => acc + uniCoeff p t * uniCoeff q (k - t)) 0) := by
  let qW := encodeUniPolyW q
  let step : BWord → Bool → BWord := fun acc _ =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let pR := fstWord (fstWord st); let jU := sndWord (fstWord st); let sumW := sndWord st
      pairWord rem.tail (pairWord (pairWord (sndWord pR) jU.tail)
        (addIntB sumW (mulIntB (fstWord pR) (pairListNthW qW jU))))
  have hfold : ∀ (m r : Nat), m + r = k + 1 →
      (unaryNat m).foldl step
        (pairWord (unaryNat (k + 1)) (pairWord (pairWord (encodeUniPolyW p) (unaryNat k)) (encodeIntB 0))) =
        pairWord (unaryNat r) (pairWord (pairWord (encodeUniPolyW (p.drop m)) (unaryNat (k - m)))
          (encodeIntB ((List.range m).foldl (fun acc t => acc + uniCoeff p t * uniCoeff q (k - t)) 0))) := by
    intro m; induction m with
    | zero => intro r hr; simp [show r = k + 1 by omega, unaryNat]
    | succ m' ih =>
        intro r hr
        rw [show unaryNat (m' + 1) = unaryNat m' ++ [true] by simp [unaryNat, List.replicate_succ'],
          List.foldl_append, List.foldl_cons, List.foldl_nil, ih (r + 1) (by omega)]
        have hnth : decodeIntB (pairListNthW qW (unaryNat (k - m'))) = uniCoeff q (k - m') := by
          unfold qW encodeUniPolyW; rw [pairListNthW_encodePairList]
          by_cases hlt : k - m' < q.length
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt,
              Option.map_some, Option.getD_some, (encodeIntB_spec _).2, uniCoeff]
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_none (by omega : q.length ≤ k - m'), Option.map_none,
              Option.getD_none, decodeIntB_nil, uniCoeff]
        have hterm : mulIntB (fstWord (encodeUniPolyW (p.drop m'))) (pairListNthW qW (unaryNat (k - m'))) =
            encodeIntB (uniCoeff p m' * uniCoeff q (k - m')) := by
          rw [mulIntB_eq, decodeIntB_fstWord_encodeUniPolyW_drop, hnth]
        have htail_j : (unaryNat (k - m')).tail = unaryNat (k - (m' + 1)) := by
          cases hkm : k - m' with
          | zero => simp [unaryNat, show k - (m' + 1) = 0 by omega]
          | succ d' => simp [unaryNat, List.replicate_succ, show k - (m' + 1) = d' by omega]
        have htail_r : (unaryNat (r + 1)).tail = unaryNat r := by simp [unaryNat, List.replicate_succ]
        have hne : (unaryNat (r + 1)).isEmpty = false := by simp [unaryNat, List.replicate_succ]
        dsimp only [step]
        simp only [fstWord_pairWord, sndWord_pairWord, hne, Bool.false_eq_true, ↓reduceIte,
          htail_r, sndWord_encodeUniPolyW_drop, htail_j, hterm, addIntB_eq, (encodeIntB_spec _).2,
          List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold uniPolyConvAtW; simp only [fstWord_pairWord, sndWord_pairWord]
  rw [show true :: unaryNat k = unaryNat (k + 1) by simp [unaryNat, List.replicate_succ]]
  have h := hfold (k + 1) 0 (Nat.add_zero _); dsimp only [step, qW] at h; rw [h, sndWord_pairWord, sndWord_pairWord]

/-- `uniPolyConvAtW` is clocked `CorePolyTimeFn`. -/
theorem core_uniPolyConvAtW : CorePolyTimeFn uniPolyConvAtW := by
  let step : Bool → BWord → BWord → BWord := fun _ acc inp =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let pR := fstWord (fstWord st); let jU := sndWord (fstWord st); let sumW := sndWord st
      pairWord rem.tail (pairWord (pairWord (sndWord pR) jU.tail)
        (addIntB sumW (mulIntB (fstWord pR) (pairListNthW (sndWord (sndWord inp)) jU))))
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hinp : CorePolyTimeFn (fun p => sndWord (sndWord p)) := core_snd_of core_snd
  have hrem := core_fst_of hacc; have hst := core_snd_of hacc
  have hpR := core_fst_of (core_fst_of hst); have hjU := core_snd_of (core_fst_of hst); have hsum := core_snd_of hst
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_pair (core_pair (core_snd_of hpR) (core_tailW_of hjU))
        (core_addIntB_of hsum (core_mulIntB_of (core_fst_of hpR)
          (core_pairListNthW_of (core_snd_of (core_snd_of hinp)) hjU)))))).of_eq fun _ => rfl
  have hloop := core_loopBits_bounded (core_consBit_of core_fst true)
    (core_pair (core_consBit_of core_fst true)
      (core_pair (core_pair (core_fst_of core_snd) core_fst) (core_const (encodeIntB 0)))) hstep
    (fun u acc => ∃ rem steps pR jU s, acc = pairWord rem (pairWord (pairWord pR jU) (encodeIntB s)) ∧
      rem.length + steps = (fstWord u).length + 1 ∧ pR.length ≤ u.length ∧ jU.length ≤ u.length ∧
      intBitLen s ≤ steps + 2 * u.length) 16 1
    (fun u => ⟨true :: fstWord u, 0, fstWord (sndWord u), fstWord u, 0, rfl, by simp,
      Nat.le_trans (fstWord_length_le _) (sndWord_length_le u), fstWord_length_le u, by simp [intBitLen]⟩)
    (fun u _ acc ⟨rem, steps, pR, jU, s, hacc, hl, hpL, hjL, hsL⟩ => by
      subst hacc; have hfL := fstWord_length_le u
      have hlen_s : (encodeIntB s).length ≤ 3 * u.length + 4 := by rw [encodeIntB_length_eq_bitLen]; omega
      refine ⟨by simp only [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], steps, pR, jU, s, by simp [step], hl, hpL, hjL, hsL⟩
      | cons _ rs =>
          let termZ : ℤ := decodeIntB (fstWord pR) * decodeIntB (pairListNthW (sndWord (sndWord u)) jU)
          have hterm : mulIntB (fstWord pR) (pairListNthW (sndWord (sndWord u)) jU) = encodeIntB termZ := mulIntB_eq _ _
          have hadd : addIntB (encodeIntB s) (encodeIntB termZ) = encodeIntB (s + termZ) := by
            rw [addIntB_eq, (encodeIntB_spec s).2, (encodeIntB_spec termZ).2]
          have hb_t : intBitLen termZ ≤ 2 * u.length := by
            rw [Nat.two_mul]
            exact Nat.le_trans (intBitLen_mul_le _ _) (Nat.add_le_add
              (Nat.le_trans (intBitLen_decodeIntB_le _) (Nat.le_trans (fstWord_length_le _) hpL))
              (Nat.le_trans (intBitLen_decodeIntB_le _)
                (Nat.le_trans (pairListNthW_length_le _ _)
                  (Nat.le_trans (sndWord_length_le _) (sndWord_length_le u)))))
          have hb_s := intBitLen_add_le s termZ
          exact ⟨rs, steps + 1, sndWord pR, jU.tail, s + termZ, by simp [step, hterm, hadd],
            by simp only [List.length_cons] at hl; omega, Nat.le_trans (sndWord_length_le _) hpL,
            by cases jU with | nil => simp | cons _ _ => simp at hjL ⊢; omega, by omega⟩)
  exact (core_snd_of (core_snd_of hloop)).of_eq fun _ => rfl

/-- Clocked degree-`d` truncated Cauchy product `uniPolyMulTruncW (pairWord dU (pairWord pW qW))`. -/
def uniPolyMulTruncW (inp : BWord) : BWord :=
  let dU := fstWord inp; let pqW := sndWord inp
  let res := (true :: dU).foldl (fun acc _ =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let curKU := fstWord st; let out := sndWord st
      pairWord rem.tail (pairWord (true :: curKU) (pairWord (uniPolyConvAtW (pairWord curKU pqW)) out)))
    (pairWord (true :: dU) (pairWord [] []))
  pairListRevW (sndWord (sndWord res))

/-- Exact semantics of `uniPolyMulTruncW` on encoded polynomials. -/
theorem uniPolyMulTruncW_spec (d : Nat) (p q : List ℤ) :
    uniPolyMulTruncW (pairWord (unaryNat d) (pairWord (encodeUniPolyW p) (encodeUniPolyW q))) =
      encodeUniPolyW (uniPolyMulTrunc d p q) := by
  let pqW := pairWord (encodeUniPolyW p) (encodeUniPolyW q)
  let step : BWord → Bool → BWord := fun acc _ =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let curKU := fstWord st; let out := sndWord st
      pairWord rem.tail (pairWord (true :: curKU) (pairWord (uniPolyConvAtW (pairWord curKU pqW)) out))
  have hfold : ∀ (m r : Nat),
      (unaryNat m).foldl step (pairWord (unaryNat (m + r)) (pairWord [] [])) =
        pairWord (unaryNat r) (pairWord (unaryNat m)
          (encodeUniPolyW (((List.range m).map fun k =>
            (List.range (k + 1)).foldl (fun a t => a + uniCoeff p t * uniCoeff q (k - t)) 0).reverse))) := by
    intro m; induction m with
    | zero => intro r; simp [unaryNat, encodeUniPolyW, encodePairList]
    | succ m' ih =>
        intro r
        have hrep : unaryNat (m' + 1) = unaryNat m' ++ [true] := by simp [unaryNat, List.replicate_succ']
        conv_lhs => rw [hrep, show m' + 1 + r = m' + (r + 1) by omega,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ih (r + 1)]
        have htail : (unaryNat (r + 1)).tail = unaryNat r := by simp [unaryNat, List.replicate_succ]
        have hne : (unaryNat (r + 1)).isEmpty = false := by simp [unaryNat, List.replicate_succ]
        have hconv := uniPolyConvAtW_spec m' p q
        dsimp only [step, pqW]; rw [fstWord_pairWord, sndWord_pairWord, hne]
        simp only [Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord, htail, hconv]
        have hu1 : true :: unaryNat m' = unaryNat (m' + 1) := by simp [unaryNat, List.replicate_succ]
        rw [hu1]
        conv_rhs => rw [List.range_succ (n := m'), List.map_append, List.map_singleton,
          List.reverse_append, List.reverse_singleton, List.singleton_append]
        simp [encodeUniPolyW, encodePairList]
  unfold uniPolyMulTruncW uniPolyMulTrunc; simp only [fstWord_pairWord, sndWord_pairWord]
  rw [show true :: unaryNat d = unaryNat (d + 1) by simp [unaryNat, List.replicate_succ]]
  have h := hfold (d + 1) 0; rw [Nat.add_zero] at h; dsimp only [step, pqW] at h
  rw [h, sndWord_pairWord, sndWord_pairWord]; unfold encodeUniPolyW
  rw [pairListRevW_encodePairList, ← List.map_reverse, List.reverse_reverse]

/-- `uniPolyMulTruncW` is clocked `CorePolyTimeFn`. -/
theorem core_uniPolyMulTruncW : CorePolyTimeFn uniPolyMulTruncW := by
  let step : Bool → BWord → BWord → BWord := fun _ acc inp =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let curKU := fstWord st; let out := sndWord st
      pairWord rem.tail (pairWord (true :: curKU) (pairWord (uniPolyConvAtW (pairWord curKU (sndWord inp))) out))
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hinp : CorePolyTimeFn (fun p => sndWord (sndWord p)) := core_snd_of core_snd
  have hrem := core_fst_of hacc; have hst := core_snd_of hacc
  have hcur := core_fst_of hst; have hout := core_snd_of hst
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem) (core_pair (core_consBit_of hcur true)
      (core_pair (core_comp core_uniPolyConvAtW (core_pair hcur (core_snd_of hinp))) hout)))).of_eq fun _ => rfl
  obtain ⟨Cc, Dc, _, hCc⟩ := core_out_bound core_uniPolyConvAtW
  have hloop := core_loopBits_bounded (core_consBit_of core_fst true)
    (core_pair (core_consBit_of core_fst true) (core_pair (core_const []) (core_const []))) hstep
    (fun u acc => ∃ rem curKU out, acc = pairWord rem (pairWord curKU out) ∧
      rem.length + curKU.length = (fstWord u).length + 1 ∧
      out.length ≤ curKU.length * (2 * Cc * (3 * (u.length + 1)) ^ Dc + 1))
    (2 * Cc * 3 ^ Dc + 12) (Dc + 1) (fun u => ⟨true :: fstWord u, [], [], rfl, by simp, Nat.zero_le _⟩)
    (fun u _ acc ⟨rem, curKU, out, hacc, hl, hoL⟩ => by
      subst hacc; have hfL := fstWord_length_le u; have hsL := sndWord_length_le u
      have h3p : (3 * (u.length + 1)) ^ Dc = 3 ^ Dc * (u.length + 1) ^ Dc := Nat.mul_pow 3 _ Dc
      have hpow1 : (u.length + 1) ^ (Dc + 1) = (u.length + 1) * (u.length + 1) ^ Dc := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have h1d : 1 ≤ (u.length + 1) ^ Dc := Nat.one_le_pow Dc _ (Nat.succ_pos _)
      have hu1 : u.length + 1 ≤ (u.length + 1) ^ (Dc + 1) := by rw [hpow1]; exact Nat.le_mul_of_pos_right _ h1d
      have hmul_o : curKU.length * (2 * Cc * (3 * (u.length + 1)) ^ Dc + 1) ≤
          (u.length + 1) * (2 * Cc * 3 ^ Dc * (u.length + 1) ^ Dc + (u.length + 1) ^ Dc) := by
        rw [h3p, ← Nat.mul_assoc (2 * Cc)]; exact Nat.mul_le_mul (by omega) (by omega)
      have hmul_o2 : (u.length + 1) * (2 * Cc * 3 ^ Dc * (u.length + 1) ^ Dc + (u.length + 1) ^ Dc) =
          (2 * Cc * 3 ^ Dc + 1) * (u.length + 1) ^ (Dc + 1) := by rw [hpow1]; ring
      have hbd : (pairWord rem (pairWord curKU out)).length ≤ (2 * Cc * 3 ^ Dc + 12) * (u.length + 1) ^ (Dc + 1) := by
        simp only [pairWord_length]; rw [Nat.add_mul (2 * Cc * 3 ^ Dc + 1) 11] at *; omega
      refine ⟨hbd, ?_⟩
      cases rem with
      | nil => exact ⟨[], curKU, out, by simp [step], hl, hoL⟩
      | cons _ rs =>
          have hcL : (uniPolyConvAtW (pairWord curKU (sndWord u))).length ≤
              Cc * (3 * (u.length + 1)) ^ Dc := by
            refine Nat.le_trans (hCc _) (Nat.mul_le_mul_left Cc (Nat.pow_le_pow_left ?_ Dc))
            rw [pairWord_length]; simp only [List.length_cons] at hl; omega
          refine ⟨rs, true :: curKU, pairWord (uniPolyConvAtW (pairWord curKU (sndWord u))) out,
            by simp [step], by simp only [List.length_cons] at hl ⊢; omega, ?_⟩
          have h2c : 2 * (Cc * (3 * (u.length + 1)) ^ Dc) = 2 * Cc * (3 * (u.length + 1)) ^ Dc :=
            (Nat.mul_assoc 2 Cc _).symm
          rw [pairWord_length, List.length_cons, Nat.add_mul, Nat.one_mul]; omega)
  exact (core_pairListRevW_of (core_snd_of (core_snd_of hloop))).of_eq fun _ => rfl

/-- Reverse-table wire lookup returning `(polyW, degU)` for wire `vU`, normalizing `vU` by length
to unary so the lookup is canonical on arbitrary inputs. -/
def lookupWireW (dU cntU tblW vU : BWord) : BWord :=
  let vN := unaryNat vU.length
  if leUnaryW (true :: vN) cntU then
    pairListNthW tblW (subUnaryW cntU (true :: vN))
  else
    pairWord (zeroPolyW dU) [true]

/-- Exact semantics of `lookupWireW` on a reversed table of `(poly, deg)` entries for ANY `vU`. -/
theorem lookupWireW_spec_any (d : Nat) (entries : List (List ℤ × Nat)) (vU : BWord) :
    lookupWireW (unaryNat d) (unaryNat entries.length)
      (encodePairList (entries.reverse.map fun e => pairWord (encodeUniPolyW e.1) (unaryNat e.2))) vU =
    let e := entries.getD vU.length (uniPolyConst d 0, 1)
    pairWord (encodeUniPolyW e.1) (unaryNat e.2) := by
  unfold lookupWireW
  dsimp only
  set v := vU.length
  have h1 : true :: unaryNat v = unaryNat (v + 1) := by simp [unaryNat, List.replicate_succ]
  rw [h1, leUnaryW_unaryNat, subUnaryW_unaryNat]
  by_cases hv : v + 1 ≤ entries.length
  · simp only [hv, decide_true, ↓reduceIte, pairListNthW_encodePairList]
    have hget_rev : entries.reverse[entries.length - (v + 1)]? = entries[v]? := by
      rw [List.getElem?_reverse (by omega)]
      rw [show entries.length - 1 - (entries.length - (v + 1)) = v by omega]
    have hlt_v : v < entries.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hget_rev,
      List.getElem?_eq_getElem hlt_v, Option.map_some, Option.getD_some]
  · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte, (basePolyW_spec d []).1]
    simp [unaryNat, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : entries.length ≤ v)]

/-- Exact semantics of `lookupWireW` on unary index `unaryNat v`. -/
theorem lookupWireW_spec (d : Nat) (entries : List (List ℤ × Nat)) (v : Nat) :
    lookupWireW (unaryNat d) (unaryNat entries.length)
      (encodePairList (entries.reverse.map fun e => pairWord (encodeUniPolyW e.1) (unaryNat e.2)))
      (unaryNat v) =
    let e := entries.getD v (uniPolyConst d 0, 1)
    pairWord (encodeUniPolyW e.1) (unaryNat e.2) := by
  simpa [unaryNat_length] using lookupWireW_spec_any d entries (unaryNat v)

/-- One degree-guarded univariate gate evaluation step `(polyW, degU)` for `extractUniPolyW`. -/
def extractUniGateW (dU cntU tblW gW : BWord) : BWord :=
  let tag := fstWord gW
  let pay := sndWord gW
  if tag == [] then
    pairWord (constPolyW dU pay) [true]
  else if tag == [true] then
    pairWord (varPolyW dU) [true]
  else if tag == [true, true] then
    let e1 := lookupWireW dU cntU tblW (fstWord pay)
    let e2 := lookupWireW dU cntU tblW (sndWord pay)
    pairWord (uniPolyAddW (pairWord dU (pairWord (fstWord e1) (fstWord e2))))
      (maxUnaryW (sndWord e1) (sndWord e2))
  else if tag == [true, true, true] then
    let e1 := lookupWireW dU cntU tblW (fstWord pay)
    let e2 := lookupWireW dU cntU tblW (sndWord pay)
    let degSum := sndWord e1 ++ sndWord e2
    if leUnaryW degSum dU then
      pairWord (uniPolyMulTruncW (pairWord dU (pairWord (fstWord e1) (fstWord e2)))) degSum
    else
      pairWord (zeroPolyW dU) [true]
  else
    pairWord (zeroPolyW dU) [true]

/-- **Clocked Univariate Coefficient Extraction `polynomial(C, d)` (`extractUniPolyW`):**
degree-guarded gate-by-gate polynomial evaluator computing `encodeUniPolyW (extractUniPoly C d)`
in polynomial time on all inputs via the `[F-AT25-1]` bit-complexity invariant. -/
def extractUniPolyW (inp : BWord) : BWord :=
  let circW := fstWord inp
  let dU := unaryNat (sndWord inp).length
  let gatesW := fstWord circW
  let outU := sndWord circW
  let res := gatesW.foldl (fun acc _ =>
    let rem := fstWord acc
    let st := sndWord acc
    if rem.isEmpty then acc
    else
      let cntU := fstWord st
      let tblW := sndWord st
      let entry := extractUniGateW dU cntU tblW (fstWord rem)
      pairWord (sndWord rem) (pairWord (true :: cntU) (pairWord entry tblW)))
    (pairWord gatesW (pairWord [] []))
  let st := sndWord res
  fstWord (lookupWireW dU (fstWord st) (sndWord st) outU)

/-- Componentwise `getD` on zipped lists of equal length. -/
private theorem getD_zip_eq {α β : Type} (a₀ : α) (b₀ : β) :
    ∀ (l₁ : List α) (l₂ : List β), l₁.length = l₂.length →
      ∀ v : Nat, (l₁.zip l₂).getD v (a₀, b₀) = (l₁.getD v a₀, l₂.getD v b₀)
  | [], [], _, _ => rfl
  | a :: as, b :: bs, h, 0 => rfl
  | a :: as, b :: bs, h, v + 1 => getD_zip_eq a₀ b₀ as bs (by simp at h; exact h) v

/-- Exact semantic correctness of `extractUniPolyW` on every well-formed univariate circuit `C`
whose maximum wire AT25 syntactic degree satisfies `at25MaxDeg C ≤ d`. -/
theorem extractUniPolyW_spec (C : AlgCircuit ℤ 1) (d : Nat)
    (hwf : C.WellFormed = true) (hdeg : at25MaxDeg C ≤ d) :
    extractUniPolyW (pairWord (encodeAlgCircuit1W C) (unaryNat d)) =
      encodeUniPolyW (extractUniPoly C d) := by
  have hwf_and := (Bool.and_eq_true _ _).mp hwf
  have hval : algGatesValid 0 C.gates = true := hwf_and.1
  let dU := unaryNat d
  let step : BWord → Bool → BWord := fun acc _ =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let cntU := fstWord st; let tblW := sndWord st
      pairWord (sndWord rem) (pairWord (true :: cntU) (pairWord (extractUniGateW dU cntU tblW (fstWord rem)) tblW))
  let encTbl : List (List ℤ × Nat) → BWord := fun es =>
    encodePairList (es.reverse.map fun e => pairWord (encodeUniPolyW e.1) (unaryNat e.2))
  have hfold : ∀ (n : BWord) (tbl : List (List ℤ)) (degs : List Nat) (gs : List (AlgGate ℤ 1)),
      gs.length ≤ n.length →
      tbl.length = degs.length →
      algGatesValid tbl.length gs = true →
      (∀ u < (at25WireDegs degs gs).length, (at25WireDegs degs gs).getD u 1 ≤ d) →
      n.foldl step
        (pairWord (encodePairList (gs.map encodeAlgGate1W))
          (pairWord (unaryNat tbl.length) (encTbl (tbl.zip degs)))) =
        pairWord []
          (pairWord (unaryNat (tbl.length + gs.length))
            (encTbl ((extractUniPolyTableAux d tbl gs).zip (at25WireDegs degs gs)))) := by
    intro n
    induction n with
    | nil =>
        intro tbl degs gs hle _ _ _
        cases gs with
        | nil => simp [encodePairList, extractUniPolyTableAux, at25WireDegs]
        | cons _ _ => simp at hle
    | cons b bs ih =>
        intro tbl degs gs hle htd hvalid hdle
        rw [List.foldl_cons]
        cases gs with
        | nil =>
            have hst : step (pairWord (encodePairList [])
                (pairWord (unaryNat tbl.length) (encTbl (tbl.zip degs)))) b =
                pairWord (encodePairList [])
                  (pairWord (unaryNat tbl.length) (encTbl (tbl.zip degs))) := by
              simp [step, encodePairList]
            simp only [List.map_nil]
            rw [hst]
            simpa [encodePairList] using ih tbl degs [] (Nat.zero_le _) htd hvalid hdle
        | cons g gs =>
            have hne : (pairWord (encodeAlgGate1W g) (encodePairList (gs.map encodeAlgGate1W))).isEmpty = false := by
              apply List.isEmpty_eq_false_iff.mpr
              intro h0; have := congrArg List.length h0; simp [pairWord_length] at this
            simp only [algGatesValid, Bool.and_eq_true] at hvalid
            have hzip_len : (tbl.zip degs).length = tbl.length := by simp [List.length_zip, htd]
            have hget_zip : ∀ v : Nat,
                (tbl.zip degs).getD v (uniPolyConst d 0, 1) =
                  (tbl.getD v (uniPolyConst d 0), degs.getD v 1) :=
              getD_zip_eq (uniPolyConst d 0) 1 tbl degs htd
            have hdeg_g : at25GateDeg degs g ≤ d := by
              have h1 := hdle degs.length (by rw [at25WireDegs_length, List.length_cons]; omega)
              rw [at25WireDegs] at h1
              have hpre := at25WireDegs_prefix_getD (degs ++ [at25GateDeg degs g]) gs degs.length (by simp)
              rw [hpre] at h1
              simpa [List.getD_eq_getElem?_getD] using h1
            have hgate : extractUniGateW dU (unaryNat tbl.length) (encTbl (tbl.zip degs))
                (encodeAlgGate1W g) =
                pairWord (encodeUniPolyW (extractUniGate d tbl g)) (unaryNat (at25GateDeg degs g)) := by
              cases g with
              | const c =>
                  simp only [extractUniGateW, encodeAlgGate1W, dU, fstWord_pairWord, sndWord_pairWord,
                    beq_self_eq_true, ↓reduceIte, (basePolyW_spec d (encodeIntB c)).2.1,
                    (encodeIntB_spec c).2, extractUniGate, at25GateDeg]
                  rfl
              | var _ =>
                  simp only [extractUniGateW, encodeAlgGate1W, dU, fstWord_pairWord, sndWord_pairWord,
                    beq_self_eq_true, ↓reduceIte, (basePolyW_spec d []).2.2, extractUniGate, at25GateDeg]
                  rfl
              | add v w =>
                  have hluV := lookupWireW_spec d (tbl.zip degs) v
                  have hluW := lookupWireW_spec d (tbl.zip degs) w
                  rw [hzip_len] at hluV hluW
                  dsimp only [extractUniGateW, encodeAlgGate1W, dU, encTbl]
                  simp only [fstWord_pairWord, sndWord_pairWord, hluV, hluW, hget_zip,
                    uniPolyAddW_spec, maxUnaryW_unaryNat, extractUniGate, at25GateDeg]
                  rfl
              | mul v w =>
                  have hluV := lookupWireW_spec d (tbl.zip degs) v
                  have hluW := lookupWireW_spec d (tbl.zip degs) w
                  rw [hzip_len] at hluV hluW
                  have happ : unaryNat (degs.getD v 1) ++ unaryNat (degs.getD w 1) =
                      unaryNat (degs.getD v 1 + degs.getD w 1) := by
                    rw [unaryNat, unaryNat, unaryNat, ← List.replicate_add]
                  have hle_deg : degs.getD v 1 + degs.getD w 1 ≤ d := by
                    simpa [at25GateDeg] using hdeg_g
                  dsimp only [extractUniGateW, encodeAlgGate1W, dU, encTbl]
                  simp only [fstWord_pairWord, sndWord_pairWord, hluV, hluW, hget_zip, happ,
                    leUnaryW_unaryNat, hle_deg, decide_true, ↓reduceIte, uniPolyMulTruncW_spec,
                    extractUniGate, at25GateDeg]
                  rfl
            have hst : step (pairWord (encodePairList ((g :: gs).map encodeAlgGate1W))
                (pairWord (unaryNat tbl.length) (encTbl (tbl.zip degs)))) b =
                pairWord (encodePairList (gs.map encodeAlgGate1W))
                  (pairWord (unaryNat (tbl ++ [extractUniGate d tbl g]).length)
                    (encTbl ((tbl ++ [extractUniGate d tbl g]).zip (degs ++ [at25GateDeg degs g])))) := by
              have hzip_app : (tbl ++ [extractUniGate d tbl g]).zip (degs ++ [at25GateDeg degs g]) =
                  tbl.zip degs ++ [(extractUniGate d tbl g, at25GateDeg degs g)] := by
                rw [List.zip_append htd]; rfl
              simp only [step, List.map_cons, encodePairList, fstWord_pairWord, sndWord_pairWord,
                hne, Bool.false_eq_true, ↓reduceIte, hgate, hzip_app, encTbl,
                List.reverse_append, List.reverse_singleton, List.singleton_append,
                List.map_cons, List.length_append, List.length_singleton]
              simp [unaryNat, List.replicate_succ]
            rw [hst, extractUniPolyTableAux, at25WireDegs]
            have hrec := ih (tbl ++ [extractUniGate d tbl g]) (degs ++ [at25GateDeg degs g]) gs
              (by simp at hle; omega) (by simp [htd])
              (by simpa [List.length_append, List.length_singleton] using hvalid.2)
              (by simpa [at25WireDegs] using hdle)
            simpa [List.length_append, List.length_singleton, List.length_cons, Nat.add_assoc,
              Nat.add_comm 1] using hrec
  have hd_all : ∀ u < (at25WireDegs [] C.gates).length, (at25WireDegs [] C.gates).getD u 1 ≤ d :=
    fun u hu => Nat.le_trans (at25WireDegs_le_maxDeg C hu) hdeg
  have hlen_gs : C.gates.length ≤ (encodePairList (C.gates.map encodeAlgGate1W)).length := by
    simpa [List.length_map] using
      CuttingPlanesWordArith.list_length_le_encodePairList (C.gates.map encodeAlgGate1W)
  unfold extractUniPolyW encodeAlgCircuit1W
  simp only [fstWord_pairWord, sndWord_pairWord, unaryNat_length]
  have h := hfold (encodePairList (C.gates.map encodeAlgGate1W)) [] [] C.gates hlen_gs rfl hval hd_all
  dsimp only [step, dU, encTbl] at h
  have h0u : unaryNat 0 = [] := rfl
  simp only [List.length_nil, Nat.zero_add, List.zip_nil_left, List.reverse_nil, List.map_nil,
    encodePairList, h0u] at h
  rw [h, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  have hlen_tbl : (extractUniPolyTable C d).length = C.gates.length := by
    simpa [extractUniPolyTable] using extractUniPolyTableAux_length d [] C.gates
  have hlen_deg : (at25WireDegs [] C.gates).length = C.gates.length := by
    simpa using at25WireDegs_length [] C.gates
  have hzip_l : ((extractUniPolyTable C d).zip (at25WireDegs [] C.gates)).length = C.gates.length := by
    rw [List.length_zip, hlen_tbl, hlen_deg, Nat.min_self]
  have hlu := lookupWireW_spec d ((extractUniPolyTable C d).zip (at25WireDegs [] C.gates)) C.out
  rw [hzip_l] at hlu
  unfold extractUniPolyTable at hlu
  rw [hlu, fstWord_pairWord]
  congr 1
  unfold extractUniPoly extractUniPolyTable
  have hgz := getD_zip_eq (uniPolyConst d 0) 1 (extractUniPolyTableAux d [] C.gates)
    (at25WireDegs [] C.gates) (by rw [extractUniPolyTableAux_length, at25WireDegs_length]; rfl) C.out
  simpa using congrArg Prod.fst hgz

/-- Length upper bound on `encodePairList L` when every member has length `≤ B`. -/
theorem encodePairList_length_le_of_mem {L : List BWord} {B : Nat}
    (hB : ∀ w ∈ L, w.length ≤ B) :
    (encodePairList L).length ≤ L.length * (2 * B + 1) := by
  induction L with
  | nil => simp [encodePairList]
  | cons a as ih =>
      have ha : a.length ≤ B := hB a (List.mem_cons_self ..)
      have has := ih (fun w hw => hB w (List.mem_cons_of_mem _ hw))
      simp only [encodePairList, pairWord_length, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- **`extractUniPolyW` (`polynomial(C, d)`) is clocked `CorePolyTimeFn` (`core_extractUniPolyW`):**
polynomial-time execution on ALL binary inputs, proved directly via the `[F-AT25-1]` repaired
bit-complexity invariant `repairedExtractBitBound`. -/
theorem core_extractUniPolyW : CorePolyTimeFn extractUniPolyW := by
  have core_lookup : ∀ {fd fc ft fv : BWord → BWord},
      CorePolyTimeFn fd → CorePolyTimeFn fc → CorePolyTimeFn ft → CorePolyTimeFn fv →
      CorePolyTimeFn (fun x => lookupWireW (fd x) (fc x) (ft x) (fv x)) := fun hd hc ht hv =>
    let hvN := core_unaryLen_of hv
    (core_iteBool (core_leUnaryW_of (core_consBit_of hvN true) hc)
      (core_pairListNthW_of ht (core_subUnaryW_of hc (core_consBit_of hvN true)))
      (core_pair (core_pair (core_const (encodeIntB 0)) (core_zeroTailW_of hd))
        (core_const [true]))).of_eq fun _ => rfl
  let step : Bool → BWord → BWord → BWord := fun _ acc inp =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let dU := unaryNat (sndWord inp).length; let cntU := fstWord st; let tblW := sndWord st
      pairWord (sndWord rem)
        (pairWord (true :: cntU) (pairWord (extractUniGateW dU cntU tblW (fstWord rem)) tblW))
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hinp : CorePolyTimeFn (fun p => sndWord (sndWord p)) := core_snd_of core_snd
  have hrem := core_fst_of hacc; have hst := core_snd_of hacc
  have hdU := core_unaryLen_of (core_snd_of hinp); have hcnt := core_fst_of hst; have htbl := core_snd_of hst
  have hgW := core_fst_of hrem; have htag := core_fst_of hgW; have hpay := core_snd_of hgW
  have he1 := core_lookup hdU hcnt htbl (core_fst_of hpay); have he2 := core_lookup hdU hcnt htbl (core_snd_of hpay)
  have hzeroP := core_pair (core_const (encodeIntB 0)) (core_zeroTailW_of hdU)
  have hconstP := core_pair (core_addIntB_of hpay (core_const (encodeIntB 0))) (core_zeroTailW_of hdU)
  have hvarP := core_iteBool (core_isNil_of hdU) (core_const (pairWord (encodeIntB 0) []))
    (core_pair (core_const (encodeIntB 0))
      (core_pair (core_const (encodeIntB 1)) (core_zeroTailW_of (core_tailW_of hdU))))
  have hdegSum := core_append (core_snd_of he1) (core_snd_of he2)
  have hgate : CorePolyTimeFn (fun p =>
      extractUniGateW (unaryNat (sndWord (sndWord (sndWord p))).length)
        (fstWord (sndWord (fstWord (sndWord p))))
        (sndWord (sndWord (fstWord (sndWord p)))) (fstWord (fstWord (fstWord (sndWord p))))) :=
    (core_iteBool (core_eq htag (core_const [])) (core_pair hconstP (core_const [true]))
      (core_iteBool (core_eq htag (core_const [true])) (core_pair hvarP (core_const [true]))
        (core_iteBool (core_eq htag (core_const [true, true]))
          (core_pair (core_comp core_uniPolyAddW
              (core_pair hdU (core_pair (core_fst_of he1) (core_fst_of he2))))
            (core_maxUnaryW_of (core_snd_of he1) (core_snd_of he2)))
          (core_iteBool (core_eq htag (core_const [true, true, true]))
            (core_iteBool (core_leUnaryW_of hdegSum hdU)
              (core_pair (core_comp core_uniPolyMulTruncW
                  (core_pair hdU (core_pair (core_fst_of he1) (core_fst_of he2)))) hdegSum)
              (core_pair hzeroP (core_const [true])))
            (core_pair hzeroP (core_const [true])))))).of_eq fun _ => rfl
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc
      (core_pair (core_snd_of hrem)
        (core_pair (core_consBit_of hcnt true) (core_pair hgate htbl)))).of_eq fun _ => rfl
  let encTbl : List (List ℤ × Nat) → BWord := fun es =>
    encodePairList (es.reverse.map fun e => pairWord (encodeUniPolyW e.1) (unaryNat e.2))
  let Inv : BWord → BWord → Prop := fun u acc =>
    let d := (sndWord u).length
    let s := (fstWord (fstWord u)).length
    ∃ rem entries,
      acc = pairWord rem (pairWord (unaryNat entries.length) (encTbl entries)) ∧
      rem.length + entries.length ≤ s ∧
      ∀ k < entries.length,
        let e := entries.getD k (uniPolyConst d 0, 1)
        e.1.length = d + 1 ∧ 1 ≤ e.2 ∧ e.2 ≤ max d 1 ∧
        ∀ j ≤ d, intBitLen (uniCoeff e.1 j) ≤ repairedExtractBitBound d s k e.2
  have hloop := core_loopBits_bounded (core_fst_of core_fst)
    (core_pair (core_fst_of core_fst) (core_pair (core_const []) (core_const []))) hstep
    Inv 256 4
    (fun u => ⟨fstWord (fstWord u), [], by simp [encTbl, unaryNat, encodePairList],
      by simp, fun _ h => nomatch h⟩)
    (fun u _ acc ⟨rem, entries, hacc, hl, hinv⟩ => by
      subst hacc; set d := (sndWord u).length; set s := (fstWord (fstWord u)).length
      have hd_u : d ≤ u.length := sndWord_length_le u
      have hs_u : s ≤ u.length := Nat.le_trans (fstWord_length_le _) (fstWord_length_le u)
      have hbd_tbl : (encTbl entries).length ≤ 100 * (u.length + 1) ^ 4 := by
        have hmem_bd : ∀ w ∈ entries.reverse.map (fun e => pairWord (encodeUniPolyW e.1) (unaryNat e.2)),
            w.length ≤ 48 * (u.length + 1) ^ 3 := by
          intro w hw
          rcases List.mem_map.mp hw with ⟨e, he_rev, rfl⟩
          rcases List.mem_iff_getElem.mp (List.mem_reverse.mp he_rev) with ⟨k, hk, hke⟩
          have hki := hinv k hk
          have hget : entries.getD k (uniPolyConst d 0, 1) = e := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, hke]
          rw [hget] at hki
          have hcoeff_bd : ∀ cW ∈ e.1.map encodeIntB, cW.length ≤ 9 * (u.length + 1) ^ 2 := by
            intro cW hcW
            rcases List.mem_map.mp hcW with ⟨c, hc, rfl⟩
            rcases List.mem_iff_getElem.mp hc with ⟨j, hj, hjc⟩
            have hcj : uniCoeff e.1 j = c := by
              simp [uniCoeff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, hjc]
            have hbl := hki.2.2.2 j (by omega)
            rw [hcj] at hbl
            have hbd_len : bitLen (d + 1) ≤ d + 1 := bitLen_le_self (d + 1)
            have hrep_le : repairedExtractBitBound d s k e.2 ≤ 6 * (u.length + 1) ^ 2 := by
              unfold repairedExtractBitBound
              have hm := Nat.mul_le_mul (by omega : k + 2 + s + bitLen (d + 1) ≤ 3 * (u.length + 1))
                (by omega : 2 * e.2 - 1 ≤ 2 * (u.length + 1))
              have h6 : 3 * (u.length + 1) * (2 * (u.length + 1)) = 6 * (u.length + 1) ^ 2 := by ring
              omega
            rw [encodeIntB_length_eq_bitLen]
            have hsq : 1 ≤ (u.length + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
            omega
          have hpoly_bd : (encodeUniPolyW e.1).length ≤ 19 * (u.length + 1) ^ 3 := by
            have h1 := encodePairList_length_le_of_mem hcoeff_bd
            rw [List.length_map, hki.1] at h1
            have h2 : (d + 1) * (2 * (9 * (u.length + 1) ^ 2) + 1) ≤
                (u.length + 1) * (19 * (u.length + 1) ^ 2) :=
              Nat.mul_le_mul (by omega) (by have := Nat.one_le_pow 2 (u.length + 1) (Nat.succ_pos _); omega)
            have h3 : (u.length + 1) * (19 * (u.length + 1) ^ 2) = 19 * (u.length + 1) ^ 3 := by ring
            unfold encodeUniPolyW; omega
          rw [pairWord_length, unaryNat_length]
          have hcu : u.length + 1 ≤ (u.length + 1) ^ 3 := by
            rw [show (u.length + 1) ^ 3 = (u.length + 1) * (u.length + 1) ^ 2 by ring]
            exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow 2 _ (Nat.succ_pos _))
          omega
        have h1 := encodePairList_length_le_of_mem hmem_bd
        rw [List.length_map, List.length_reverse] at h1
        have h2 : entries.length * (2 * (48 * (u.length + 1) ^ 3) + 1) ≤
            (u.length + 1) * (97 * (u.length + 1) ^ 3) :=
          Nat.mul_le_mul (by omega) (by have := Nat.one_le_pow 3 (u.length + 1) (Nat.succ_pos _); omega)
        have h3 : (u.length + 1) * (97 * (u.length + 1) ^ 3) = 97 * (u.length + 1) ^ 4 := by ring
        dsimp only [encTbl]; omega
      have hbd : (pairWord rem (pairWord (unaryNat entries.length) (encTbl entries))).length ≤
          256 * (u.length + 1) ^ 4 := by
        simp only [pairWord_length, unaryNat_length]
        have h1 : u.length + 1 ≤ (u.length + 1) ^ 4 := by
          rw [show (u.length + 1) ^ 4 = (u.length + 1) * (u.length + 1) ^ 3 by ring]
          exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow 3 _ (Nat.succ_pos _))
        omega
      refine ⟨hbd, ?_⟩
      by_cases hemp : rem = []
      · subst hemp
        exact ⟨[], entries, by simp [step], hl, hinv⟩
      · have hparts := pairWord_parts_length_le hemp
        have hlu_prop : ∀ vU : BWord,
            let e := entries.getD vU.length (uniPolyConst d 0, 1)
            e.1.length = d + 1 ∧ 1 ≤ e.2 ∧ e.2 ≤ max d 1 ∧
            (entries.length = 0 → ∀ j ≤ d, uniCoeff e.1 j = 0) ∧
            ∀ j ≤ d, intBitLen (uniCoeff e.1 j) ≤
              repairedExtractBitBound d s (entries.length - 1) e.2 := by
          intro vU
          by_cases hv : vU.length < entries.length
          · have hki := hinv vU.length hv
            exact ⟨hki.1, hki.2.1, hki.2.2.1, fun h0 => by omega, fun j hj =>
              Nat.le_trans (hki.2.2.2 j hj) (repairedExtractBitBound_mono (by omega) (Nat.le_refl _))⟩
          · have hdef : entries.getD vU.length (uniPolyConst d 0, 1) = (uniPolyConst d 0, 1) := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : entries.length ≤ vU.length)]
            rw [hdef]
            exact ⟨uniPolyConst_length d 0, Nat.le_refl 1, le_max_right d 1,
              fun _ j _ => uniCoeff_uniPolyConst_zero d j,
              fun j _ => by rw [uniCoeff_uniPolyConst_zero]; simp [intBitLen]⟩
        have hzeroFallback : ∃ eNew : List ℤ × Nat,
            pairWord (zeroPolyW (unaryNat d)) [true] = pairWord (encodeUniPolyW eNew.1) (unaryNat eNew.2) ∧
            eNew.1.length = d + 1 ∧ 1 ≤ eNew.2 ∧ eNew.2 ≤ max d 1 ∧
            ∀ j ≤ d, intBitLen (uniCoeff eNew.1 j) ≤
              repairedExtractBitBound d s entries.length eNew.2 :=
          ⟨(uniPolyConst d 0, 1), by rw [(basePolyW_spec d []).1]; rfl,
            uniPolyConst_length d 0, Nat.le_refl 1, le_max_right d 1,
            fun j _ => by dsimp only; rw [uniCoeff_uniPolyConst_zero]; simp [intBitLen]⟩
        have hnext : ∃ eNew : List ℤ × Nat,
            extractUniGateW (unaryNat d) (unaryNat entries.length) (encTbl entries) (fstWord rem) =
              pairWord (encodeUniPolyW eNew.1) (unaryNat eNew.2) ∧
            eNew.1.length = d + 1 ∧ 1 ≤ eNew.2 ∧ eNew.2 ≤ max d 1 ∧
            ∀ j ≤ d, intBitLen (uniCoeff eNew.1 j) ≤
              repairedExtractBitBound d s entries.length eNew.2 := by
          unfold extractUniGateW
          set tag := fstWord (fstWord rem)
          set pay := sndWord (fstWord rem)
          by_cases ht0 : (tag == []) = true
          · simp only [ht0, ↓reduceIte]
            refine ⟨(uniPolyConst d (decodeIntB pay), 1), by rw [(basePolyW_spec d pay).2.1]; rfl,
              uniPolyConst_length d _, Nat.le_refl 1, le_max_right d 1, fun j _ => ?_⟩
            dsimp only
            cases j with
            | zero =>
                have hp_le : pay.length ≤ s :=
                  Nat.le_trans (sndWord_length_le _) (Nat.le_trans (fstWord_length_le _) (by omega))
                have hbl := Nat.le_trans (intBitLen_decodeIntB_le pay) hp_le
                unfold repairedExtractBitBound; simp [uniCoeff, uniPolyConst]; omega
            | succ j' =>
                have hz : uniCoeff (uniPolyConst d (decodeIntB pay)) (j' + 1) = 0 := by
                  simp [uniCoeff, uniPolyConst, List.getD_eq_getElem?_getD, List.getElem?_replicate]
                  split_ifs <;> rfl
                rw [hz]; simp [intBitLen]
          · simp only [ht0, Bool.false_eq_true, ↓reduceIte]
            by_cases ht1 : (tag == [true]) = true
            · simp only [ht1, ↓reduceIte]
              refine ⟨(uniPolyVar d, 1), by rw [(basePolyW_spec d []).2.2]; rfl,
                uniPolyVar_length d, Nat.le_refl 1, le_max_right d 1, fun j _ => ?_⟩
              dsimp only
              have hc1 := uniCoeff_uniPolyVar_bitLen_le d j
              unfold repairedExtractBitBound; omega
            · simp only [ht1, Bool.false_eq_true, ↓reduceIte]
              by_cases ht2 : (tag == [true, true]) = true
              · simp only [ht2, ↓reduceIte]
                have hlu1 := lookupWireW_spec_any d entries (fstWord pay)
                have hlu2 := lookupWireW_spec_any d entries (sndWord pay)
                obtain ⟨_, he1_pos, he1_max, he1_z0, he1_bd⟩ := hlu_prop (fstWord pay)
                obtain ⟨_, he2_pos, he2_max, he2_z0, he2_bd⟩ := hlu_prop (sndWord pay)
                set e1 := entries.getD (fstWord pay).length (uniPolyConst d 0, 1)
                set e2 := entries.getD (sndWord pay).length (uniPolyConst d 0, 1)
                dsimp only [encTbl]
                rw [hlu1, hlu2]
                simp only [fstWord_pairWord, sndWord_pairWord, uniPolyAddW_spec, maxUnaryW_unaryNat]
                refine ⟨(uniPolyAdd d e1.1 e2.1, max e1.2 e2.2), rfl, uniPolyAdd_length d _ _,
                  Nat.le_trans he1_pos (le_max_left _ _), max_le he1_max he2_max, fun j hj => ?_⟩
                dsimp only
                rw [uniCoeff_uniPolyAdd d _ _ hj]
                by_cases h0 : entries.length = 0
                · rw [he1_z0 h0 j hj, he2_z0 h0 j hj, add_zero]; simp [intBitLen]
                · have h1 := intBitLen_add_le (uniCoeff e1.1 j) (uniCoeff e2.1 j)
                  set M := max e1.2 e2.2
                  have hM : 1 ≤ M := Nat.le_trans he1_pos (le_max_left _ _)
                  have hmx : max (intBitLen (uniCoeff e1.1 j)) (intBitLen (uniCoeff e2.1 j)) ≤
                      repairedExtractBitBound d s (entries.length - 1) M :=
                    max_le (Nat.le_trans (he1_bd j hj) (repairedExtractBitBound_mono (Nat.le_refl _) (le_max_left _ _)))
                      (Nat.le_trans (he2_bd j hj) (repairedExtractBitBound_mono (Nat.le_refl _) (le_max_right _ _)))
                  have hstep_b : repairedExtractBitBound d s (entries.length - 1) M + 1 ≤
                      repairedExtractBitBound d s entries.length M := by
                    unfold repairedExtractBitBound
                    have hrew : entries.length + 2 + s + bitLen (d + 1) =
                        (entries.length - 1 + 2 + s + bitLen (d + 1)) + 1 := by omega
                    rw [hrew, Nat.add_mul _ 1 (2 * M - 1), Nat.one_mul]; omega
                  omega
              · simp only [ht2, Bool.false_eq_true, ↓reduceIte]
                by_cases ht3 : (tag == [true, true, true]) = true
                · simp only [ht3, ↓reduceIte]
                  have hlu1 := lookupWireW_spec_any d entries (fstWord pay)
                  have hlu2 := lookupWireW_spec_any d entries (sndWord pay)
                  obtain ⟨_, he1_pos, _, _, he1_bd⟩ := hlu_prop (fstWord pay)
                  obtain ⟨_, he2_pos, _, _, he2_bd⟩ := hlu_prop (sndWord pay)
                  set e1 := entries.getD (fstWord pay).length (uniPolyConst d 0, 1)
                  set e2 := entries.getD (sndWord pay).length (uniPolyConst d 0, 1)
                  dsimp only [encTbl]
                  rw [hlu1, hlu2]
                  simp only [fstWord_pairWord, sndWord_pairWord]
                  have happ : unaryNat e1.2 ++ unaryNat e2.2 = unaryNat (e1.2 + e2.2) := by
                    rw [unaryNat, unaryNat, unaryNat, ← List.replicate_add]
                  rw [happ, leUnaryW_unaryNat]
                  by_cases hsum : e1.2 + e2.2 ≤ d
                  · simp only [hsum, decide_true, ↓reduceIte, uniPolyMulTruncW_spec]
                    refine ⟨(uniPolyMulTrunc d e1.1 e2.1, e1.2 + e2.2), rfl,
                      uniPolyMulTrunc_length d _ _, by omega, le_trans hsum (le_max_left d 1),
                      fun j hj => cauchy_coeff_repaired_bit_bound d s entries.length e1.2 e2.2
                        he1_pos he2_pos
                        (fun k hk => Nat.le_trans (he1_bd k hk)
                          (repairedExtractBitBound_mono (by omega) (Nat.le_refl _)))
                        (fun k hk => Nat.le_trans (he2_bd k hk)
                          (repairedExtractBitBound_mono (by omega) (Nat.le_refl _)))
                        hj⟩
                  · simp only [hsum, decide_false, Bool.false_eq_true, ↓reduceIte]
                    exact hzeroFallback
                · simp only [ht3, Bool.false_eq_true, ↓reduceIte]
                  exact hzeroFallback
        obtain ⟨eNew, heNew_eq, heNew_len, heNew_pos, heNew_max, heNew_bd⟩ := hnext
        have hne_rem : rem.isEmpty = false := List.isEmpty_eq_false_iff.mpr hemp
        refine ⟨sndWord rem, entries ++ [eNew], ?_, by simp; omega, ?_⟩
        · dsimp only [step]
          rw [fstWord_pairWord, sndWord_pairWord, hne_rem]
          simp only [Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
          change pairWord (sndWord rem) (pairWord (true :: unaryNat entries.length)
            (pairWord (extractUniGateW (unaryNat d) (unaryNat entries.length) (encTbl entries)
              (fstWord rem)) (encTbl entries))) = _
          rw [heNew_eq]
          simp [encTbl, encodePairList, unaryNat, List.replicate_succ]
        · intro k hk
          rw [List.length_append, List.length_singleton] at hk
          by_cases hlt : k < entries.length
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
            exact hinv k hlt
          · have heq : k = entries.length := by omega
            subst heq
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            exact ⟨heNew_len, heNew_pos, heNew_max, heNew_bd⟩)
  have hstOut := core_snd_of hloop
  exact (core_fst_of (core_lookup (core_unaryLen_of core_snd) (core_fst_of hstOut)
    (core_snd_of hstOut) (core_snd_of core_fst))).of_eq fun _ => rfl

/-- Physical clocked `BinaryMachine`, Cobham `PV₁`, and `S¹₂` witnessing package for
`extractUniPolyW` (`polynomial(C, d)`). -/
theorem pv_extractUniPolyW :
    BMPolyTimeFn extractUniPolyW ∧ InPV1Func extractUniPolyW ∧ S12Sigma1bWitnessableFn extractUniPolyW :=
  corePolyTimeFn_to_pv1_and_s12 core_extractUniPolyW

/-- **Bundled M1 Synthesis (`at25_m1_constructive_univariate_fta_and_extraction_synthesis`):**
Unifies Lemma 3.4 (constructive univariate FTA in `S¹₂` via backward synthetic division),
Lemma 3.8 + `[F-AT25-1]` repaired bit-complexity bound (with explicit `u = 3` addition-chain
counterexample), and physical clocked `CorePolyTimeFn`/`BMPolyTimeFn`/`PV₁`/`S¹₂` realizers for
`evalUniPolyW`, `uniRootEnumW`, `uniRootEnum1W`, and `extractUniPolyW`. -/
theorem at25_m1_constructive_univariate_fta_and_extraction_synthesis :
    (∀ (P : List ℤ) (d q s : Nat), InUniPolyS d s P → IsNonzeroUniPoly P →
      ∀ v < q, evalUniPoly P (v : ℤ) = 0 → ∃ i < d, uniRootEnum P q i = v) ∧
    (∀ (C : AlgCircuit ℤ 1) (d s : Nat), C.WellFormed = true → ConstBitBound s C →
      at25MaxDeg C ≤ d →
      InUniPoly d (extractUniPoly C d) ∧
      (∀ z : ℤ, evalUniPoly (extractUniPoly C d) z = C.eval (fun _ => z)) ∧
      (∀ u < C.gates.length, ∀ k ≤ d,
        intBitLen (uniCoeff ((extractUniPolyTable C d).getD u (uniPolyConst d 0)) k) ≤
          repairedExtractBitBound d s u ((at25WireDegs [] C.gates).getD u 1)) ∧
      extractUniPolyW (pairWord (encodeAlgCircuit1W C) (unaryNat d)) =
        encodeUniPolyW (extractUniPoly C d)) ∧
    ((1 + bitLen (1 + 1)) * (2 * at25TotalDeg (addChainCirc 3) - 1) <
      intBitLen (uniCoeff (extractUniPoly (addChainCirc 3) 1) 1) ∧
      intBitLen (uniCoeff (extractUniPoly (addChainCirc 3) 1) 1) ≤
        repairedExtractBitBound 1 1 3 (at25TotalDeg (addChainCirc 3))) ∧
    ((BMPolyTimeFn evalUniPolyW ∧ InPV1Func evalUniPolyW ∧ S12Sigma1bWitnessableFn evalUniPolyW) ∧
     (BMPolyTimeFn uniRootEnumW ∧ InPV1Func uniRootEnumW ∧ S12Sigma1bWitnessableFn uniRootEnumW) ∧
     (BMPolyTimeFn uniRootEnum1W ∧ InPV1Func uniRootEnum1W ∧ S12Sigma1bWitnessableFn uniRootEnum1W) ∧
     (BMPolyTimeFn extractUniPolyW ∧ InPV1Func extractUniPolyW ∧ S12Sigma1bWitnessableFn extractUniPolyW)) := by
  refine ⟨fun P d q s hP hnz v hv h0 =>
      ((at25_lemma34_univariate_fta_surj d q s d (Nat.le_refl d) P
        (by simpa [synthBitBound] using hP) hnz).2 v hv h0).1,
    fun C d s hwf hcs hdeg => ?_,
    ⟨at25_erratum_addition_chain_refutation.2.2.2.2.2.2.1,
     at25_erratum_addition_chain_refutation.2.2.2.2.2.2.2⟩,
    ⟨pv_evalUniPolyW_and_uniRootEnumW.1, pv_evalUniPolyW_and_uniRootEnumW.2.1,
     pv_evalUniPolyW_and_uniRootEnumW.2.2, pv_extractUniPolyW⟩⟩
  have hlem38 := at25_lemma38_univariate_coeff_extraction C d hwf
    (Nat.le_trans (formalDegree_le_at25TotalDeg C) (Nat.le_trans (at25TotalDeg_le_at25MaxDeg hwf) hdeg))
  exact ⟨hlem38.1, hlem38.2, extractUniPoly_repaired_bit_bound C d s hwf hcs,
    extractUniPolyW_spec C d hwf hdeg⟩

end PNP.AT25ConstructiveUnivariateFTAS12Core
