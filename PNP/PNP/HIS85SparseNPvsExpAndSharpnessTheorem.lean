/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HIS85SparseToTallyUpwardCore

/-!
# Hartmanis–Immerman–Sewelson (1985) Main Upward Separation Theorem and Sharpness

This module completes the formalization of Juris Hartmanis, Neil Immerman, and Vivian Sewelson,
*"Sparse sets in NP-P: EXPTIME versus NEXPTIME"*, *Information and Control* **65**(2–3):158–181
(1985), `doi:10.1016/s0019-9958(85)80004-8`:

1. **Bijective Dyadic Encoding and Exact Exponential–Tally Correspondence (`Section 1`):**
   - Defines the exact bijection `dyadicToNat : Word → Nat` / `natToDyadic : Nat → Word` with
     `2 ^ |w| ≤ dyadicToNat w + 1 < 2 ^ (|w| + 1)`, and the tally padding maps `toTally` /
     `fromTally`.
   - Constructs both the polynomial-time unary-to-dyadic converter (`core_unaryToDyadic`) and
     the concrete `2^{O(n)}` `WordExpr` dyadic-to-unary transducer (`exists_core_dyadicToUnary_exp`).
   - Proves exact exponential–tally equivalences:
     * `inConcreteE_iff_toTally_inConcreteP : ConcreteE L ↔ ConcreteP (toTally L)`,
     * `inConcreteNE_iff_toTally_inConcreteNP : ConcreteNE L ↔ ConcreteNP (toTally L)`.
2. **Flagship Theorem 2 — HIS 1985 Upward Separation & `P`-Printability Collapse (`Section 2`):**
   - `his85_E_eq_NE_iff_no_sparse_in_NP_diff_P`:
     `(∀ L, ConcreteNE L → ConcreteE L) ↔ (∀ S, IsSparseSlice S → ConcreteNP S → ConcreteP S)`.
   - `his85_exists_sparse_in_NP_diff_P_iff_E_ne_NE`:
     `(∃ S, IsSparseSlice S ∧ ConcreteNP S ∧ ¬ConcreteP S) ↔ (∃ L, ConcreteNE L ∧ ¬ConcreteE L)`.
   - `his85_sparse_separation_implies_P_ne_NP` and `his85_P_eq_NP_implies_E_eq_NE`.
   - `his85_E_eq_NE_implies_sparse_NP_pPrintable`: `E = NE` implies every sparse set in `NP`
     is `P`-printable.
   - Physical `BinaryMachine` bridge `his85_E_eq_NE_iff_no_sparse_inBM_NP_diff_P`.
3. **Flagship Theorem 3 — Sparsity Sharpness & Kernel-Checked `decide` Witnesses (`Section 3`):**
   - `non_sparse_census_blowup_sharpness`: proves that both `allWordsLang` (census `2^n`) and
     `halfDenseLang` (census `≥ 2^(n/2)`) are non-sparse and suffer super-polynomial unary
     census-encoding blowup (`∀ c d, ∃ n, c * (n + 1)^d < natPair2 n (census L n)`), isolating
     why upward separation applies specifically to polynomially sparse sets.
   - Concrete kernel-checked `decide` witnesses on the 3-element slice
     `{[0,0,1,1], [1,0,1,0], [1,1,0,1]} ⊆ {0,1}^4` verifying `census`, `sliceOf`, `reconstructSliceExec`,
     direct `tallyBitCheck` bit recovery, `prefixTreeLevel`, and membership across all 16 words.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.HIS85SparseNPvsExpAndSharpnessTheorem

open PNP.HeytingRefutationLattice (WordExpr evalExpr evalLoop evalExpr_mono evalExpr_take_congr
  evalExpr_length_le evalExpr_eq_of_le evalExpr_rem_le IsClosed isClosed_mono
  pairWord fstWord sndWord pairWord_length fstWord_pairWord sndWord_pairWord
  fstWord_length_le sndWord_length_le)
open PNP.HeytingFPBinaryBridge (IsCoreWordExpr CorePolyWitness CorePolyTimeFn
  core_id core_const core_consBit core_headBit core_tailW core_isNil core_fst core_snd
  core_comp core_consBit_of core_tailW_of core_isNil_of core_fst_of core_snd_of
  core_pair core_append core_eq core_ite core_iteBool core_loopBits_bounded
  core_polyBudget core_unaryLenMul)
open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff wordsOfLen_nodup)
open PNP.OgiwaraWatanabeLeftSetCore (IsTally)
open PNP.YapThirdLevelCollapseCore (core_headD_false)
open PNP.HIS85SparseCensusPrefixCore
open PNP.HIS85SparseToTallyUpwardCore

/-- Binary word (`List Bool`). -/
abbrev Word := List Bool

private theorem repeat_succ_inner {α : Type} (f : α → α) :
    ∀ (n : Nat) (x : α), Nat.repeat f (n + 1) x = Nat.repeat f n (f x)
  | 0, _ => rfl
  | n + 1, x => by
      change f (Nat.repeat f (n + 1) x) = f (Nat.repeat f n (f x))
      rw [repeat_succ_inner f n x]

private theorem evalExpr_letE_ok {f r1 r2 : Nat} {env : List Word} {v body : WordExpr}
    {vv out : Word} (hf : 1 ≤ f) (hv : evalExpr (f - 1) env v = some (vv, r1))
    (hb : evalExpr r1 (vv :: env) body = some (out, r2)) :
    evalExpr f env (.letE v body) = some (out, r2) := by
  cases f with
  | zero => omega
  | succ f' =>
      simp only [Nat.add_sub_cancel] at hv
      simp only [evalExpr, hv, Nat.min_eq_left (evalExpr_rem_le hv), hb]

private theorem evalExpr_ite_true_ok {f r1 r2 : Nat} {env : List Word} {c t e : WordExpr}
    {out : Word} (hf : 1 ≤ f) (hc : evalExpr (f - 1) env c = some ([true], r1))
    (ht : evalExpr r1 env t = some (out, r2)) :
    evalExpr f env (.ite c t e) = some (out, r2) := by
  cases f with
  | zero => omega
  | succ f' =>
      simp only [Nat.add_sub_cancel] at hc
      simp only [evalExpr, hc, List.head?_cons, beq_self_eq_true, ↓reduceIte,
        Nat.min_eq_left (evalExpr_rem_le hc), ht]

private theorem evalExpr_ite_false_ok {f r1 r2 : Nat} {env : List Word} {c t e : WordExpr}
    {out : Word} (hf : 1 ≤ f) (hc : evalExpr (f - 1) env c = some ([false], r1))
    (he : evalExpr r1 env e = some (out, r2)) :
    evalExpr f env (.ite c t e) = some (out, r2) := by
  cases f with
  | zero => omega
  | succ f' =>
      simp only [Nat.add_sub_cancel] at hc
      simp only [evalExpr, hc, List.head?_cons, show (some false == some true) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, Nat.min_eq_left (evalExpr_rem_le hc), he]

private theorem evalExpr_const_false_ok {f : Nat} {env : List Word} (hf : 2 ≤ f) :
    evalExpr f env (.const [false]) = some ([false], f - 2) := by
  cases f with
  | zero => omega
  | succ f' =>
      simp only [evalExpr, List.length_singleton, show 1 ≤ f' by omega, ↓reduceIte]
      have : f' - 1 = f' + 1 - 2 := by omega
      rw [this]

/-! ## Section 1: Bijective Dyadic Encoding and Exponential–Tally Correspondence -/

/-- Canonical bijective dyadic encoding `Word → Nat`:
`[] ↦ 0`, `false :: w ↦ 2 * dyadicToNat w + 1`, `true :: w ↦ 2 * dyadicToNat w + 2`. -/
def dyadicToNat : Word → Nat
  | [] => 0
  | false :: w => 2 * dyadicToNat w + 1
  | true :: w => 2 * dyadicToNat w + 2

/-- Exact inverse `Nat → Word` of `dyadicToNat`. -/
def natToDyadic : Nat → Word
  | 0 => []
  | n + 1 => (n % 2 == 1) :: natToDyadic (n / 2)
termination_by n => n

/-- `natToDyadic 0 = []`. -/
@[simp] theorem natToDyadic_zero : natToDyadic 0 = [] := by
  rw [natToDyadic]

/-- Right-inverse law: `dyadicToNat (natToDyadic n) = n`. -/
@[simp] theorem dyadicToNat_natToDyadic (n : Nat) : dyadicToNat (natToDyadic n) = n := by
  match n with
  | 0 => simp [dyadicToNat]
  | k + 1 =>
      rw [natToDyadic]
      have ih := dyadicToNat_natToDyadic (k / 2)
      rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
      · simp only [h0, show (0 == 1) = false from rfl, dyadicToNat, ih]; omega
      · simp only [h1, beq_self_eq_true, dyadicToNat, ih]; omega
termination_by n

/-- Left-inverse law: `natToDyadic (dyadicToNat w) = w`. -/
@[simp] theorem natToDyadic_dyadicToNat : ∀ w : Word, natToDyadic (dyadicToNat w) = w
  | [] => by simp [dyadicToNat]
  | false :: w => by
      simp only [dyadicToNat]
      rw [natToDyadic]
      simp only [Nat.mul_mod_right, show (0 == 1) = false from rfl,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2), natToDyadic_dyadicToNat w]
  | true :: w => by
      simp only [dyadicToNat]
      rw [show 2 * dyadicToNat w + 2 = (2 * dyadicToNat w + 1) + 1 by omega, natToDyadic]
      have hmod : (2 * dyadicToNat w + 1) % 2 = 1 := by omega
      have hdiv : (2 * dyadicToNat w + 1) / 2 = dyadicToNat w := by omega
      simp only [hmod, beq_self_eq_true, hdiv, natToDyadic_dyadicToNat w]

/-- Exponential lower bound: `2 ^ w.length ≤ dyadicToNat w + 1`. -/
theorem two_pow_le_dyadicToNat_succ : ∀ w : Word, 2 ^ w.length ≤ dyadicToNat w + 1
  | [] => by simp [dyadicToNat]
  | b :: w => by
      have ih := two_pow_le_dyadicToNat_succ w
      cases b <;> simp only [List.length_cons, Nat.pow_succ, dyadicToNat] <;> omega

/-- Exponential upper bound: `dyadicToNat w + 1 < 2 ^ (w.length + 1)`. -/
theorem dyadicToNat_succ_lt_two_pow_succ : ∀ w : Word, dyadicToNat w + 1 < 2 ^ (w.length + 1)
  | [] => by simp [dyadicToNat]
  | b :: w => by
      have ih := dyadicToNat_succ_lt_two_pow_succ w
      cases b <;> simp only [List.length_cons, Nat.pow_succ, dyadicToNat] <;> omega

/-- Length bound on `natToDyadic m`: `(natToDyadic m).length ≤ m`. -/
theorem natToDyadic_length_le (m : Nat) : (natToDyadic m).length ≤ m := by
  have h1 := two_pow_le_dyadicToNat_succ (natToDyadic m)
  rw [dyadicToNat_natToDyadic] at h1
  have h2 : ∀ k : Nat, k < 2 ^ k := by
    intro k; induction k with | zero => simp | succ k ih => simp only [Nat.pow_succ]; omega
  have := h2 (natToDyadic m).length
  omega

/-- Tally padding image `toTally L` of a binary language `L`: accepts `1^(dyadicToNat x)`
iff `L x = true`. -/
def toTally (L : Word → Bool) (y : Word) : Bool :=
  isAllTrue y && L (natToDyadic y.length)

/-- Binary decoding `fromTally T` of a tally language `T`: accepts `x` iff
`T (1^(dyadicToNat x)) = true`. -/
def fromTally (T : Word → Bool) (x : Word) : Bool :=
  T (List.replicate (dyadicToNat x) true)

/-- `toTally L` is always a tally language. -/
theorem toTally_isTally (L : Word → Bool) : IsTally (toTally L) := by
  intro w hw
  simp only [toTally, Bool.and_eq_true] at hw
  exact (isAllTrue_iff_forall w).mp hw.1

/-- `fromTally` is a left inverse to `toTally` on all languages. -/
theorem fromTally_toTally (L : Word → Bool) : fromTally (toTally L) = L := by
  funext x
  simp [fromTally, toTally]

/-- `toTally` is a left inverse to `fromTally` on all tally languages. -/
theorem toTally_fromTally_of_isTally {T : Word → Bool} (hT : IsTally T) :
    toTally (fromTally T) = T := by
  funext y
  cases hAll : isAllTrue y with
  | true =>
      have hy := (isAllTrue_iff_replicate y).mp hAll
      simp only [toTally, fromTally, hAll, Bool.true_and, dyadicToNat_natToDyadic]
      rw [← hy]
  | false =>
      simp only [toTally, hAll, Bool.false_and]
      cases hTy : T y with
      | false => rfl
      | true =>
          have hall := (isAllTrue_iff_forall y).mpr (hT y hTy)
          rw [hAll] at hall; cases hall

/-- Successor operation on dyadic words (`dyadicToNat (dyadicSucc w) = dyadicToNat w + 1`). -/
def dyadicSucc : Word → Word
  | [] => [false]
  | false :: bs => true :: bs
  | true :: bs => false :: dyadicSucc bs

/-- `dyadicSucc` increases `dyadicToNat` by exactly `1`. -/
theorem dyadicToNat_dyadicSucc : ∀ w : Word, dyadicToNat (dyadicSucc w) = dyadicToNat w + 1
  | [] => rfl
  | false :: w => by simp [dyadicSucc, dyadicToNat]
  | true :: w => by simp [dyadicSucc, dyadicToNat, dyadicToNat_dyadicSucc w]; omega

/-- `dyadicSucc` increases word length by at most `1`. -/
theorem dyadicSucc_length_le : ∀ w : Word, (dyadicSucc w).length ≤ w.length + 1
  | [] => by simp [dyadicSucc]
  | false :: _ => by simp [dyadicSucc]
  | true :: w => by simp only [dyadicSucc, List.length_cons]; have := dyadicSucc_length_le w; omega

/-- `natToDyadic m` equals `m` iterations of `dyadicSucc` starting from `[]`. -/
theorem natToDyadic_eq_repeat_dyadicSucc (m : Nat) :
    natToDyadic m = Nat.repeat dyadicSucc m [] := by
  have hnat : dyadicToNat (Nat.repeat dyadicSucc m []) = m := by
    induction m with
    | zero => rfl
    | succ k ih =>
        change dyadicToNat (dyadicSucc (Nat.repeat dyadicSucc k [])) = k + 1
        rw [dyadicToNat_dyadicSucc, ih]
  have h := congrArg natToDyadic hnat
  rw [natToDyadic_dyadicToNat] at h
  exact h.symm

/-- `List.reverse` lies in `CorePolyTimeFn`. -/
theorem core_reverseW : CorePolyTimeFn (fun x : Word => x.reverse) := by
  let step : Word → Word → Word := fun acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: sndWord acc)
  have hrem := core_fst_of core_fst
  have hout := core_snd_of core_fst
  have hstep : CorePolyTimeFn (fun p => step (fstWord p) (sndWord p)) :=
    (core_iteBool (core_isNil_of hrem) core_fst
      (core_pair (core_tailW_of hrem)
        (core_iteBool (core_headD_false hrem) (core_consBit_of hout true)
          (core_consBit_of hout false)))).of_eq fun p => by
      dsimp only [step]
      cases h : (fstWord (fstWord p)).isEmpty <;> simp only [h, ↓reduceIte, Bool.false_eq_true]
      cases (fstWord (fstWord p)).headD false <;> rfl
  have hloop := @core_iterN_rem (fun x => x) (fun x => pairWord x []) step
    core_id (core_pair core_id (core_const [])) hstep
    (fun u k acc => acc = pairWord (u.drop k) (u.take k).reverse)
    3 1 (fun u => by simp)
    (fun u k acc hk hacc => by
      subst hacc
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, List.length_drop, List.length_reverse, List.length_take, Nat.pow_one]
        omega
      · have hcons : u.drop k = u[k] :: u.drop (k + 1) := List.drop_eq_getElem_cons hk
        simp only [step, fstWord_pairWord, sndWord_pairWord, hcons, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons,
          List.take_succ_eq_append_getElem hk, List.reverse_append, List.reverse_singleton,
          List.singleton_append])
    (fun u acc hacc => by
      subst hacc
      rw [pairWord_length, List.drop_length, List.take_length, List.length_nil, List.length_reverse,
        Nat.pow_one]; omega)
  have hrep : ∀ (u : Word) (k : Nat), k ≤ u.length →
      Nat.repeat (fun a => step a u) k (pairWord u []) = pairWord (u.drop k) (u.take k).reverse := by
    intro u k
    induction k with
    | zero => intro _; simp [Nat.repeat]
    | succ k ih =>
        intro hk
        change step (Nat.repeat (fun a => step a u) k (pairWord u [])) u = _
        rw [ih (Nat.le_of_succ_le hk)]
        have hcons : u.drop k = u[k] :: u.drop (k + 1) := List.drop_eq_getElem_cons hk
        simp only [step, fstWord_pairWord, sndWord_pairWord, hcons, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons,
          List.take_succ_eq_append_getElem hk, List.reverse_append, List.reverse_singleton,
          List.singleton_append]
  exact (core_snd_of hloop).of_eq fun x => by
    rw [hrep x x.length (le_refl _), sndWord_pairWord, List.take_length]

/-- `dyadicSucc` lies in `CorePolyTimeFn`. -/
theorem core_dyadicSucc : CorePolyTimeFn dyadicSucc := by
  let step : Word → Word → Word := fun st _ =>
    let rem := fstWord st
    let carry := fstWord (sndWord st)
    let out := sndWord (sndWord st)
    if carry == [true] then
      if rem.isEmpty then pairWord [] (pairWord [] (false :: out))
      else if rem.headD false then pairWord rem.tail (pairWord [true] (false :: out))
      else pairWord rem.tail (pairWord [] (true :: out))
    else
      if rem.isEmpty then st
      else pairWord rem.tail (pairWord [] (rem.headD false :: out))
  have hrem := core_fst_of core_fst
  have hcar := core_fst_of (core_snd_of core_fst)
  have hout := core_snd_of (core_snd_of core_fst)
  have hhd := core_headD_false hrem
  have hstep : CorePolyTimeFn (fun p => step (fstWord p) (sndWord p)) :=
    (core_iteBool (core_eq hcar (core_const [true]))
      (core_iteBool (core_isNil_of hrem)
        (core_pair (core_const []) (core_pair (core_const []) (core_consBit_of hout false)))
        (core_iteBool hhd
          (core_pair (core_tailW_of hrem) (core_pair (core_const [true]) (core_consBit_of hout false)))
          (core_pair (core_tailW_of hrem) (core_pair (core_const []) (core_consBit_of hout true)))))
      (core_iteBool (core_isNil_of hrem) core_fst
        (core_pair (core_tailW_of hrem)
          (core_pair (core_const [])
            (core_iteBool hhd (core_consBit_of hout true) (core_consBit_of hout false)))))).of_eq
      fun p => by
        dsimp only [step]
        cases h1 : (fstWord (sndWord (fstWord p)) == [true]) <;>
          simp only [h1, ↓reduceIte, Bool.false_eq_true]
        · cases h2 : (fstWord (fstWord p)).isEmpty <;> simp only [h2, ↓reduceIte, Bool.false_eq_true]
          cases (fstWord (fstWord p)).headD false <;> rfl
  have hloop := @core_iterN_rem (fun x => true :: x) (fun x => pairWord x (pairWord [true] [])) step
    (core_consBit true) (core_pair core_id (core_const (pairWord [true] []))) hstep
    (fun u k st => ∃ rem car out, st = pairWord rem (pairWord car out) ∧
      rem.length ≤ u.length ∧ car.length ≤ 1 ∧ out.length ≤ k)
    6 1 (fun u => ⟨u, [true], [], rfl, le_refl _, le_refl 1, Nat.zero_le _⟩)
    (fun u k _ hk ⟨rem, car, out, hst, hrem_le, hcar_le, hout_le⟩ => by
      subst hst
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, pairWord_length, Nat.pow_one]
        simp only [List.length_cons] at hk; omega
      · dsimp only [step]
        rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
        by_cases hc : (car == [true]) = true
        · simp only [hc, ↓reduceIte]
          cases rem with
          | nil => exact ⟨[], [], false :: out, by simp, Nat.zero_le _, Nat.zero_le _, by simp; omega⟩
          | cons b bs =>
              cases b
              · exact ⟨bs, [], true :: out, by simp, by simp at hrem_le; omega,
                  Nat.zero_le _, by simp; omega⟩
              · exact ⟨bs, [true], false :: out, by simp, by simp at hrem_le; omega,
                  le_refl 1, by simp; omega⟩
        · simp only [hc, ↓reduceIte]
          cases rem with
          | nil => exact ⟨[], car, out, by simp, Nat.zero_le _, hcar_le, by omega⟩
          | cons b bs =>
              exact ⟨bs, [], b :: out, by simp, by simp at hrem_le; omega,
                Nat.zero_le _, by simp; omega⟩)
    (fun u _ ⟨rem, car, out, hst, hrem_le, hcar_le, hout_le⟩ => by
      subst hst
      rw [pairWord_length, pairWord_length, Nat.pow_one]
      simp only [List.length_cons] at hout_le; omega)
  have hrep_noCarry : ∀ (u rem out : Word) (m : Nat), rem.length ≤ m →
      sndWord (sndWord (Nat.repeat (fun s => step s u) m (pairWord rem (pairWord [] out)))) =
        rem.reverse ++ out := by
    intro u rem
    induction rem with
    | nil =>
        intro out m _
        have hfix : ∀ k, Nat.repeat (fun s => step s u) k (pairWord [] (pairWord [] out)) =
            pairWord [] (pairWord [] out) := by
          intro k; induction k with | zero => rfl | succ k ih =>
            change step (Nat.repeat _ k _) u = _; rw [ih]; simp [step]
        rw [hfix m]; simp
    | cons b bs ih =>
        intro out m hm
        cases m with
        | zero => simp at hm
        | succ k =>
            rw [repeat_succ_inner]
            have h1 : step (pairWord (b :: bs) (pairWord [] out)) u =
                pairWord bs (pairWord [] (b :: out)) := by simp [step]
            rw [h1, ih (b :: out) k (by simp at hm; omega)]
            simp [List.reverse_cons, List.append_assoc]
  have hrep_carry : ∀ (u rem out : Word) (m : Nat), rem.length + 1 ≤ m →
      sndWord (sndWord (Nat.repeat (fun s => step s u) m (pairWord rem (pairWord [true] out)))) =
        (dyadicSucc rem).reverse ++ out := by
    intro u rem
    induction rem with
    | nil =>
        intro out m hm
        cases m with
        | zero => omega
        | succ k =>
            rw [repeat_succ_inner]
            have h1 : step (pairWord [] (pairWord [true] out)) u =
                pairWord [] (pairWord [] (false :: out)) := by simp [step]
            rw [h1]
            simpa [dyadicSucc] using hrep_noCarry u [] (false :: out) k (Nat.zero_le _)
    | cons b bs ih =>
        intro out m hm
        cases m with
        | zero => omega
        | succ k =>
            rw [repeat_succ_inner]
            cases b with
            | false =>
                have h1 : step (pairWord (false :: bs) (pairWord [true] out)) u =
                    pairWord bs (pairWord [] (true :: out)) := by simp [step]
                rw [h1, hrep_noCarry u bs (true :: out) k (by simp at hm; omega)]
                simp [dyadicSucc, List.reverse_cons, List.append_assoc]
            | true =>
                have h1 : step (pairWord (true :: bs) (pairWord [true] out)) u =
                    pairWord bs (pairWord [true] (false :: out)) := by simp [step]
                rw [h1, ih (false :: out) k (by simp at hm; omega)]
                simp [dyadicSucc, List.reverse_cons, List.append_assoc]
  exact (core_comp core_reverseW (core_snd_of (core_snd_of hloop))).of_eq fun x => by
    have h := hrep_carry x x [] (x.length + 1) (le_refl _)
    simp only [List.append_nil] at h
    simp [h]

/-- Unary-to-dyadic conversion `y ↦ natToDyadic y.length` lies in `CorePolyTimeFn`. -/
theorem core_unaryToDyadic : CorePolyTimeFn (fun y : Word => natToDyadic y.length) := by
  have hloop := @core_iterN_rem (fun y => y) (fun _ => []) (fun acc _ => dyadicSucc acc)
    core_id (core_const []) (core_comp core_dyadicSucc core_fst)
    (fun _ k acc => acc = natToDyadic k) 1 1 (fun _ => by simp)
    (fun u k acc hk hacc => by
      subst hacc
      have hlen := natToDyadic_length_le k
      refine ⟨by rw [Nat.one_mul, Nat.pow_one]; omega, ?_⟩
      rw [natToDyadic_eq_repeat_dyadicSucc (k + 1), natToDyadic_eq_repeat_dyadicSucc k]; rfl)
    (fun u acc hacc => by
      subst hacc; have := natToDyadic_length_le u.length; rw [Nat.one_mul, Nat.pow_one]; omega)
  exact hloop.of_eq fun y => (natToDyadic_eq_repeat_dyadicSucc y.length).symm

/-- Core `WordExpr` loop body doubling `acc` and prepending `1` or `11` for dyadic-to-unary. -/
def dyadicStepExpr : WordExpr :=
  .appendE (.ite (.var 0) (.const [true, true]) (.const [true])) (.appendE (.var 1) (.var 1))

private theorem evalExpr_dyadicStepExpr (b : Bool) (acc : Word) (env : List Word) (fuel : Nat)
    (hf : 6 * acc.length + 16 ≤ fuel) :
    ∃ r : Nat,
      evalExpr fuel ([b] :: acc :: env) dyadicStepExpr =
        some ((if b then [true, true] else [true]) ++ (acc ++ acc), r) ∧
      fuel - (6 * acc.length + 16) ≤ r := by
  have h1 : ∃ f1, fuel = f1 + 1 := ⟨fuel - 1, by omega⟩
  rcases h1 with ⟨f1, rfl⟩
  have h2 : ∃ f2, f1 = f2 + 1 := ⟨f1 - 1, by omega⟩
  rcases h2 with ⟨f2, rfl⟩
  have h3 : ∃ f3, f2 = f3 + 1 := ⟨f2 - 1, by omega⟩
  rcases h3 with ⟨f3, rfl⟩
  cases b with
  | false =>
      have h4 : ∃ f4, f3 = f4 + 6 := ⟨f3 - 6, by omega⟩
      rcases h4 with ⟨f4, rfl⟩
      refine ⟨f4 - acc.length - acc.length - (acc.length + acc.length + 1) -
          (1 + (acc.length + acc.length) + 1), ?_, by omega⟩
      simp only [dyadicStepExpr, evalExpr, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, show ([false] : Word).length = 1 from rfl,
        show ([true] : Word).length = 1 from rfl,
        List.head?_cons, show (some false == some true) = false from rfl, Bool.false_eq_true,
        ↓reduceIte, show 1 ≤ f4 + 6 by omega, show min (f4 + 6 - 1) (f4 + 7) = f4 + 5 by omega,
        show 1 ≤ f4 + 4 by omega, show min (f4 + 4 - 1) (f4 + 8) = f4 + 3 by omega,
        show acc.length ≤ f4 + 1 by omega,
        show min (f4 + 1 - acc.length) (f4 + 2) = f4 - acc.length + 1 by omega,
        show min (f4 - acc.length + 1) (f4 + 2) = f4 - acc.length + 1 by omega,
        show acc.length ≤ f4 - acc.length by omega,
        show acc.length + acc.length < f4 - acc.length - acc.length by omega,
        show min (f4 - acc.length - acc.length - (acc.length + acc.length + 1)) (f4 + 8) =
          f4 - acc.length - acc.length - (acc.length + acc.length + 1) by omega,
        List.length_append,
        show 1 + (acc.length + acc.length) <
          f4 - acc.length - acc.length - (acc.length + acc.length + 1) by omega]
  | true =>
      have h4 : ∃ f4, f3 = f4 + 7 := ⟨f3 - 7, by omega⟩
      rcases h4 with ⟨f4, rfl⟩
      refine ⟨f4 - acc.length - acc.length - (acc.length + acc.length + 1) -
          (2 + (acc.length + acc.length) + 1), ?_, by omega⟩
      simp only [dyadicStepExpr, evalExpr, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, show ([true] : Word).length = 1 from rfl,
        show ([true, true] : Word).length = 2 from rfl,
        List.head?_cons, beq_self_eq_true, ↓reduceIte,
        show 1 ≤ f4 + 7 by omega, show min (f4 + 7 - 1) (f4 + 8) = f4 + 6 by omega,
        show 2 ≤ f4 + 5 by omega, show min (f4 + 5 - 2) (f4 + 9) = f4 + 3 by omega,
        show acc.length ≤ f4 + 1 by omega,
        show min (f4 + 1 - acc.length) (f4 + 2) = f4 - acc.length + 1 by omega,
        show min (f4 - acc.length + 1) (f4 + 2) = f4 - acc.length + 1 by omega,
        show acc.length ≤ f4 - acc.length by omega,
        show acc.length + acc.length < f4 - acc.length - acc.length by omega,
        show min (f4 - acc.length - acc.length - (acc.length + acc.length + 1)) (f4 + 9) =
          f4 - acc.length - acc.length - (acc.length + acc.length + 1) by omega,
        List.length_append,
        show 2 + (acc.length + acc.length) <
          f4 - acc.length - acc.length - (acc.length + acc.length + 1) by omega]

private theorem evalLoop_dyadicStep_exp4 (env : List Word) :
    ∀ (xs : Word) (m fuel : Nat),
      16 * (m + 2) * 4 ^ xs.length ≤ fuel →
      ∃ r : Nat,
        evalLoop fuel env xs (List.replicate m true) dyadicStepExpr =
          some (List.replicate (xs.foldl (fun a b => 2 * a + if b then 2 else 1) m) true, r) ∧
        fuel - 16 * (m + 2) * 4 ^ xs.length ≤ r
  | [], m, fuel, _ => ⟨fuel, by simp [evalLoop], by omega⟩
  | b :: bs, m, fuel, hf => by
      set Q := 4 ^ bs.length
      have hQ : 1 ≤ Q := Nat.pow_pos (by decide)
      have hpow : 4 ^ (b :: bs).length = 4 * Q := by
        simp [Q, List.length_cons, Nat.pow_succ, Nat.mul_comm]
      rw [hpow] at hf
      have hpos : 1 ≤ fuel := by nlinarith
      have hf1 : 6 * (List.replicate m true).length + 16 ≤ fuel - 1 := by
        rw [List.length_replicate]
        have : 6 * m + 17 ≤ fuel := by nlinarith
        omega
      obtain ⟨r1, hstep, hr1_ge⟩ := evalExpr_dyadicStepExpr b (List.replicate m true) env (fuel - 1) hf1
      rw [List.length_replicate] at hr1_ge
      have hmin : min r1 (fuel - 1) = r1 := Nat.min_eq_left (evalExpr_rem_le hstep)
      set m' := 2 * m + if b then 2 else 1
      have hacc' : (if b then [true, true] else [true]) ++
          (List.replicate m true ++ List.replicate m true) =
          List.replicate m' true := by
        dsimp only [m']
        cases b <;> simp only [↓reduceIte, Bool.false_eq_true, ← List.replicate_add]
        · change List.replicate 1 true ++ List.replicate (m + m) true = _
          rw [← List.replicate_add]; congr 1; omega
        · change List.replicate 2 true ++ List.replicate (m + m) true = _
          rw [← List.replicate_add]; congr 1; omega
      have hmargin : 16 * (m' + 2) * Q + (6 * m + 17) ≤ 16 * (m + 2) * (4 * Q) := by
        dsimp only [m']
        cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> nlinarith
      have hneed : 16 * (m' + 2) * Q ≤ r1 := by omega
      obtain ⟨r2, hr2, hr2_ge⟩ := evalLoop_dyadicStep_exp4 env bs m' r1 hneed
      change r1 - 16 * (m' + 2) * Q ≤ r2 at hr2_ge
      refine ⟨r2, ?_, ?_⟩
      · rw [show fuel = (fuel - 1) + 1 by omega]
        simp only [evalLoop, hstep, hmin, hacc']
        exact hr2
      · rw [hpow]; omega

private theorem foldl_reverse_eq_dyadicToNat :
    ∀ w : Word, w.reverse.foldl (fun a b => 2 * a + if b then 2 else 1) 0 = dyadicToNat w
  | [] => rfl
  | b :: w => by
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
        foldl_reverse_eq_dyadicToNat w]
      cases b <;> rfl

private theorem poly_le_exp_bound (c d n : Nat) :
    c * (n + 1) ^ d ≤ c * 2 ^ (d * (n + 1)) := by
  have hlin : n + 1 ≤ 2 ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ k ih => simp only [Nat.pow_succ]; omega
  calc c * (n + 1) ^ d ≤ c * (2 ^ (n + 1)) ^ d := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlin d)
    _ = c * 2 ^ ((n + 1) * d) := by rw [← Nat.pow_mul]
    _ = c * 2 ^ (d * (n + 1)) := by rw [Nat.mul_comm (n + 1) d]

/-- Existence of a pure `IsCoreWordExpr` single-exponential transducer computing
`x ↦ List.replicate (dyadicToNat x) true` in `C * 2 ^ (D * (|x| + 1))` steps. -/
theorem exists_core_dyadicToUnary_exp :
    ∃ (prog : WordExpr) (C D : Nat),
      IsClosed 1 prog = true ∧
      IsCoreWordExpr prog = true ∧
      ∀ x : Word, ∃ r : Nat,
        evalExpr (C * 2 ^ (D * (x.length + 1))) [x] prog =
          some (List.replicate (dyadicToNat x) true, r) := by
  obtain ⟨wrev⟩ := core_reverseW
  let prog : WordExpr := .letE wrev.prog (.loopBits (.var 0) (.const []) dyadicStepExpr)
  have hcl : IsClosed 1 prog = true := by
    simp [prog, IsClosed, wrev.closed, dyadicStepExpr]
  have hcore : IsCoreWordExpr prog = true := by
    simp [prog, IsCoreWordExpr, wrev.core, dyadicStepExpr]
  let D := max wrev.deg 2
  let C := wrev.coeff + 48
  refine ⟨prog, C, D, hcl, hcore, fun x => ?_⟩
  have hn : 1 ≤ x.length + 1 := Nat.succ_pos _
  have hpow_w : 2 ^ (wrev.deg * (x.length + 1)) ≤ 2 ^ (D * (x.length + 1)) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_left _ _))
  have hpow_2 : 2 ^ (2 * (x.length + 1)) ≤ 2 ^ (D * (x.length + 1)) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_right _ _))
  have h4_le : 4 ^ x.length ≤ 2 ^ (D * (x.length + 1)) := by
    have h4eq : 4 ^ x.length = 2 ^ (2 * x.length) := by
      rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]
    rw [h4eq]
    exact le_trans (Nat.pow_le_pow_right (by decide) (by omega : 2 * x.length ≤ 2 * (x.length + 1))) hpow_2
  have hrev_le : wrev.coeff * (x.length + 1) ^ wrev.deg ≤ wrev.coeff * 2 ^ (D * (x.length + 1)) :=
    le_trans (poly_le_exp_bound wrev.coeff wrev.deg x.length) (Nat.mul_le_mul_left _ hpow_w)
  have hpow_ge2 : 2 ≤ 2 ^ (D * (x.length + 1)) := by
    have : 2 ^ 1 ≤ 2 ^ (D * (x.length + 1)) :=
      Nat.pow_le_pow_right (by decide) (by
        have : 1 ≤ D := le_trans (by decide : 1 ≤ 2) (le_max_right _ _)
        nlinarith)
    omega
  have hx_le_pow : x.length + 1 ≤ 2 ^ (D * (x.length + 1)) :=
    le_trans (by simpa using poly_le_exp_bound 1 1 x.length)
      (le_trans (Nat.pow_le_pow_right (by decide) (by omega : x.length + 1 ≤ 2 * (x.length + 1))) hpow_2)
  set B := C * 2 ^ (D * (x.length + 1))
  have hC_eq : B = wrev.coeff * 2 ^ (D * (x.length + 1)) + 48 * 2 ^ (D * (x.length + 1)) := by
    dsimp only [B, C]; ring
  obtain ⟨r0, hr0⟩ := wrev.spec x
  have hrev_ev := evalExpr_mono (show wrev.coeff * (x.length + 1) ^ wrev.deg ≤ B - 1 by omega) hr0
  set r1 := r0 + (B - 1 - wrev.coeff * (x.length + 1) ^ wrev.deg)
  have hr1_ge : 32 * 4 ^ x.length + x.length + 10 ≤ r1 := by
    dsimp only [r1]; omega
  have hloop_ev : ∃ r2, evalExpr r1 [x.reverse, x] (.loopBits (.var 0) (.const []) dyadicStepExpr) =
      some (List.replicate (dyadicToNat x) true, r2) := by
    have h1 : ∃ f2, r1 = f2 + 2 := ⟨r1 - 2, by omega⟩
    rcases h1 with ⟨f2, hf2⟩
    have hxl : x.reverse.length ≤ f2 := by rw [List.length_reverse]; omega
    have h2 : ∃ f4, f2 - x.reverse.length = f4 + 1 := ⟨f2 - x.reverse.length - 1, by
      rw [List.length_reverse]; omega⟩
    rcases h2 with ⟨f4, hf4⟩
    have hneed : 16 * (0 + 2) * 4 ^ x.reverse.length ≤ f4 := by
      rw [List.length_reverse] at hf4 ⊢; omega
    obtain ⟨r2, hr2, _⟩ := evalLoop_dyadicStep_exp4 [x.reverse, x] x.reverse 0 f4 hneed
    rw [foldl_reverse_eq_dyadicToNat] at hr2
    refine ⟨r2, ?_⟩
    rw [hf2]
    simp only [evalExpr, List.getElem?_cons_zero, Option.getD_some, hxl, ↓reduceIte,
      show min (f2 - x.reverse.length) (f2 + 1) = f4 + 1 by omega,
      List.length_nil, Nat.zero_le, Nat.sub_zero,
      show min f4 (f2 + 1) = f4 by omega]
    exact hr2
  obtain ⟨r2, hr2⟩ := hloop_ev
  exact ⟨r2, evalExpr_letE_ok (by omega) hrev_ev hr2⟩

/-- Core `WordExpr` computing `List.replicate (2 ^ (|x| + 1)) true` in `O(4 ^ |x|)` steps
(hence polynomial in `m` whenever `2 ^ |x| ≤ m + 1`). -/
def twoPowSuccProg : WordExpr :=
  .loopBits (.var 0) (.const [true, true]) (.appendE (.var 1) (.var 1))

private theorem evalLoop_double (env : List Word) :
    ∀ (xs : Word) (m fuel : Nat), 1 ≤ m →
      10 * m * 4 ^ xs.length ≤ fuel →
      ∃ r : Nat,
        evalLoop fuel env xs (List.replicate m true) (.appendE (.var 1) (.var 1)) =
          some (List.replicate (m * 2 ^ xs.length) true, r) ∧
        fuel - 10 * m * 4 ^ xs.length ≤ r
  | [], m, fuel, _, _ => ⟨fuel, by simp [evalLoop], by omega⟩
  | b :: bs, m, fuel, hm1, hf => by
      set Q := 4 ^ bs.length
      have hQ : 1 ≤ Q := Nat.pow_pos (by decide)
      have hpow : 4 ^ (b :: bs).length = 4 * Q := by
        simp [Q, List.length_cons, Nat.pow_succ, Nat.mul_comm]
      rw [hpow] at hf
      have hpos : 1 ≤ fuel := by nlinarith
      have hstep_f : 4 * m + 6 ≤ fuel - 1 := by
        have : 4 * m + 7 ≤ fuel := by nlinarith
        omega
      have hstep : ∃ r1,
          evalExpr (fuel - 1) ([b] :: List.replicate m true :: env) (.appendE (.var 1) (.var 1)) =
            some (List.replicate (2 * m) true, r1) ∧
          fuel - 1 - (4 * m + 6) ≤ r1 := by
        have h1 : ∃ f2, fuel - 1 = f2 + 2 := ⟨fuel - 3, by omega⟩
        rcases h1 with ⟨f2, hf2⟩
        have hm_f2 : m ≤ f2 := by omega
        have h2 : ∃ r2, f2 - m = r2 + 1 := ⟨f2 - m - 1, by omega⟩
        rcases h2 with ⟨r2, hr2⟩
        refine ⟨r2 - m - (m + m + 1), ?_, by omega⟩
        rw [hf2]
        simp only [evalExpr, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, List.length_replicate, hm_f2, ↓reduceIte,
          show min (f2 - m) (f2 + 1) = r2 + 1 by omega,
          show m ≤ r2 by omega,
          show m + m = 2 * m by omega,
          show 2 * m < r2 - m by omega, ← List.replicate_add]
      obtain ⟨r1, hstep_ev, hr1_ge⟩ := hstep
      have hmin1 : min r1 (fuel - 1) = r1 := Nat.min_eq_left (evalExpr_rem_le hstep_ev)
      have hmargin : 10 * (2 * m) * Q + (4 * m + 7) ≤ 10 * m * (4 * Q) := by nlinarith
      have hneed : 10 * (2 * m) * Q ≤ r1 := by omega
      obtain ⟨r2, hr2, hr2_ge⟩ := evalLoop_double env bs (2 * m) r1 (by omega) hneed
      change r1 - 10 * (2 * m) * Q ≤ r2 at hr2_ge
      refine ⟨r2, ?_, ?_⟩
      · rw [show fuel = (fuel - 1) + 1 by omega]
        simp only [evalLoop, hstep_ev, hmin1]
        have hmul : 2 * m * 2 ^ bs.length = m * 2 ^ (b :: bs).length := by
          simp [List.length_cons, Nat.pow_succ]; ring
        rwa [hmul] at hr2
      · rw [hpow]; omega

private theorem evalExpr_twoPowSuccProg (x : Word) (fuel : Nat)
    (hf : 22 * 4 ^ x.length + 10 ≤ fuel) :
    ∃ r : Nat,
      evalExpr fuel [x] twoPowSuccProg = some (List.replicate (2 ^ (x.length + 1)) true, r) ∧
      fuel - (22 * 4 ^ x.length + 10) ≤ r := by
  have hx_le : x.length ≤ 4 ^ x.length := by
    induction x.length with
    | zero => simp
    | succ k ih =>
        have h4 : 1 ≤ 4 ^ k := Nat.pow_pos (by decide)
        simp only [Nat.pow_succ]; omega
  have h1 : ∃ f2, fuel = f2 + 2 := ⟨fuel - 2, by omega⟩
  rcases h1 with ⟨f2, hf2⟩
  have hx_f2 : x.length ≤ f2 := by omega
  have h2 : ∃ r2, f2 - x.length = r2 + 1 := ⟨f2 - x.length - 1, by omega⟩
  rcases h2 with ⟨r2, hr2⟩
  have h2_r2 : 2 ≤ r2 := by omega
  have hneed : 10 * 2 * 4 ^ x.length ≤ r2 - 2 := by omega
  obtain ⟨r3, hr3, hr3_ge⟩ := evalLoop_double [x] x 2 (r2 - 2) (by decide) hneed
  have hpow : 2 * 2 ^ x.length = 2 ^ (x.length + 1) := by
    simp [Nat.pow_succ, Nat.mul_comm]
  rw [hpow] at hr3
  refine ⟨r3, ?_, by omega⟩
  rw [hf2]
  simp only [twoPowSuccProg, evalExpr, List.getElem?_cons_zero, Option.getD_some,
    hx_f2, ↓reduceIte, show min (f2 - x.length) (f2 + 1) = r2 + 1 by omega,
    show ([true, true] : Word).length = 2 from rfl, h2_r2,
    show min (r2 - 2) (f2 + 1) = r2 - 2 by omega]
  exact hr3

/-- **Exact Exponential–Tally Correspondence for Deterministic Classes (`E ↔ Tally P`):**
`L ∈ ConcreteE` if and only if `toTally L ∈ ConcreteP`. -/
theorem inConcreteE_iff_toTally_inConcreteP (L : Word → Bool) :
    ConcreteE L ↔ ConcreteP (toTally L) := by
  constructor
  · rintro ⟨progE, cE, dE, hclE, hcoreE, hspecE⟩
    obtain ⟨wAll⟩ := core_isAllTrue core_id
    obtain ⟨wDec⟩ := core_unaryToDyadic
    let progP : WordExpr := .ite wAll.prog (.letE wDec.prog progE) (.const [false])
    have hclP : IsClosed 1 progP = true := by
      have hcl2 : IsClosed 2 progE = true := isClosed_mono (by decide : 1 ≤ 2) hclE
      simp [progP, IsClosed, wAll.closed, wDec.closed, hcl2]
    have hcoreP : IsCoreWordExpr progP = true := by
      simp [progP, IsCoreWordExpr, wAll.core, wDec.core, hcoreE]
    let D := max wAll.deg (max wDec.deg dE)
    let C := wAll.coeff + wDec.coeff + cE * 2 ^ dE + 8
    refine ⟨progP, C, D, hclP, hcoreP, fun y => ?_⟩
    have hn : 1 ≤ y.length + 1 := Nat.succ_pos _
    have h1 : 1 ≤ (y.length + 1) ^ D := Nat.pow_pos hn
    have hAll_le : wAll.coeff * (y.length + 1) ^ wAll.deg ≤ wAll.coeff * (y.length + 1) ^ D :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _))
    have hDec_le : wDec.coeff * (y.length + 1) ^ wDec.deg ≤ wDec.coeff * (y.length + 1) ^ D :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_trans (le_max_left _ _) (le_max_right _ _)))
    set B := C * (y.length + 1) ^ D
    have hB_eq : B = wAll.coeff * (y.length + 1) ^ D + wDec.coeff * (y.length + 1) ^ D +
        cE * 2 ^ dE * (y.length + 1) ^ D + 8 * (y.length + 1) ^ D := by
      dsimp only [B, C]; ring
    obtain ⟨r0, hr0⟩ := wAll.spec y
    have hAll_ev := evalExpr_mono (show wAll.coeff * (y.length + 1) ^ wAll.deg ≤ B - 1 by omega) hr0
    set r1 := r0 + (B - 1 - wAll.coeff * (y.length + 1) ^ wAll.deg)
    cases hAT : isAllTrue y with
    | false =>
        simp only [toTally, hAT, Bool.false_and]
        rw [hAT] at hAll_ev
        exact ⟨r1 - 2, evalExpr_ite_false_ok (by omega) hAll_ev
          (evalExpr_const_false_ok (by dsimp only [r1]; omega))⟩
    | true =>
        simp only [toTally, hAT, Bool.true_and]
        rw [hAT] at hAll_ev
        obtain ⟨rd, hrd⟩ := wDec.spec y
        have hDec_ev := evalExpr_mono (show wDec.coeff * (y.length + 1) ^ wDec.deg ≤ r1 - 1 by
          dsimp only [r1]; omega) hrd
        set r2 := rd + (r1 - 1 - wDec.coeff * (y.length + 1) ^ wDec.deg)
        set x := natToDyadic y.length
        have h2x : 2 ^ x.length ≤ y.length + 1 := by
          have := two_pow_le_dyadicToNat_succ x; rwa [dyadicToNat_natToDyadic] at this
        have hE_le : cE * 2 ^ (dE * (x.length + 1)) ≤ cE * 2 ^ dE * (y.length + 1) ^ D := by
          have hpow1 : 2 ^ (x.length + 1) ≤ 2 * (y.length + 1) := by
            rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left 2 h2x
          have hpow2 : (2 ^ (x.length + 1)) ^ dE ≤ (2 * (y.length + 1)) ^ dE :=
            Nat.pow_le_pow_left hpow1 dE
          rw [← Nat.pow_mul, Nat.mul_comm (x.length + 1) dE, Nat.mul_pow] at hpow2
          have hpowD : (y.length + 1) ^ dE ≤ (y.length + 1) ^ D :=
            Nat.pow_le_pow_right hn (le_trans (le_max_right _ _) (le_max_right _ _))
          calc cE * 2 ^ (dE * (x.length + 1))
              ≤ cE * (2 ^ dE * (y.length + 1) ^ dE) := Nat.mul_le_mul_left cE hpow2
            _ = cE * 2 ^ dE * (y.length + 1) ^ dE := by rw [Nat.mul_assoc]
            _ ≤ cE * 2 ^ dE * (y.length + 1) ^ D := Nat.mul_le_mul_left _ hpowD
        obtain ⟨re, hre⟩ := hspecE x
        have hE_ev := evalExpr_mono (show cE * 2 ^ (dE * (x.length + 1)) ≤ r2 by
          dsimp only [r2, r1]; omega) hre
        rw [← evalExpr_take_congr r2 1 [x, y] [x] progE hclE rfl] at hE_ev
        exact ⟨re + (r2 - cE * 2 ^ (dE * (x.length + 1))),
          evalExpr_ite_true_ok (by omega) hAll_ev
            (evalExpr_letE_ok (by dsimp only [r1]; omega) hDec_ev hE_ev)⟩
  · rintro ⟨progP, cP, dP, hclP, hcoreP, hspecP⟩
    obtain ⟨progU, cU, dU, hclU, hcoreU, hspecU⟩ := exists_core_dyadicToUnary_exp
    let progE : WordExpr := .letE progU progP
    have hclE : IsClosed 1 progE = true := by
      have hcl2 : IsClosed 2 progP = true := isClosed_mono (by decide : 1 ≤ 2) hclP
      simp [progE, IsClosed, hclU, hcl2]
    have hcoreE : IsCoreWordExpr progE = true := by
      simp [progE, IsCoreWordExpr, hcoreU, hcoreP]
    let D := max dU dP
    let C := cU + cP + 4
    refine ⟨progE, C, D, hclE, hcoreE, fun x => ?_⟩
    have hn : 1 ≤ x.length + 1 := Nat.succ_pos _
    have h1 : 1 ≤ 2 ^ (D * (x.length + 1)) := Nat.pow_pos (by decide)
    have hU_le : cU * 2 ^ (dU * (x.length + 1)) ≤ cU * 2 ^ (D * (x.length + 1)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_left _ _)))
    set y := List.replicate (dyadicToNat x) true
    have hy_lt : y.length + 1 < 2 ^ (x.length + 1) := by
      rw [List.length_replicate]; exact dyadicToNat_succ_lt_two_pow_succ x
    have hP_le : cP * (y.length + 1) ^ dP ≤ cP * 2 ^ (D * (x.length + 1)) := by
      have hp1 : (y.length + 1) ^ dP ≤ (2 ^ (x.length + 1)) ^ dP :=
        Nat.pow_le_pow_left (le_of_lt hy_lt) dP
      rw [← Nat.pow_mul, Nat.mul_comm (x.length + 1) dP] at hp1
      have hp2 : 2 ^ (dP * (x.length + 1)) ≤ 2 ^ (D * (x.length + 1)) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_right _ _))
      exact Nat.mul_le_mul_left cP (le_trans hp1 hp2)
    set B := C * 2 ^ (D * (x.length + 1))
    have hB_eq : B = cU * 2 ^ (D * (x.length + 1)) + cP * 2 ^ (D * (x.length + 1)) +
        4 * 2 ^ (D * (x.length + 1)) := by
      dsimp only [B, C]; ring
    obtain ⟨ru, hru⟩ := hspecU x
    have hU_ev := evalExpr_mono (show cU * 2 ^ (dU * (x.length + 1)) ≤ B - 1 by omega) hru
    set r1 := ru + (B - 1 - cU * 2 ^ (dU * (x.length + 1)))
    obtain ⟨rp, hrp⟩ := hspecP y
    have htoT : toTally L y = L x := by simp [y, toTally]
    rw [htoT] at hrp
    have h1D : 1 ≤ 2 ^ (D * (x.length + 1)) := Nat.pow_pos (by decide)
    have hB_pos : 1 ≤ B := by omega
    have hP_ev := evalExpr_mono (show cP * (y.length + 1) ^ dP ≤ r1 by dsimp only [r1]; omega) hrp
    rw [← evalExpr_take_congr r1 1 [y, x] [y] progP hclP rfl] at hP_ev
    exact ⟨rp + (r1 - cP * (y.length + 1) ^ dP), evalExpr_letE_ok hB_pos hU_ev hP_ev⟩

private theorem core_powBud (cw kw : Nat) :
    CorePolyTimeFn (fun u : Word => List.replicate (cw * u.length ^ kw) true) := by
  induction kw with
  | zero => simpa using core_const (List.replicate cw true)
  | succ k ih =>
      simpa only [List.length_replicate, Nat.pow_succ, Nat.mul_assoc] using
        core_unaryLenMul ih core_id

private theorem evalExpr_sndVar3 {f : Nat} {a b c z : Word} (hf : 2 * z.length + 4 ≤ f) :
    evalExpr f [a, b, c, z] (.sndE (.var 3)) = some (sndWord z, f - 2 - z.length - (z.length + 1)) := by
  have h1 : ∃ f2, f = f2 + 2 := ⟨f - 2, by omega⟩
  rcases h1 with ⟨f2, rfl⟩
  simp only [evalExpr, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, show z.length ≤ f2 by omega, ↓reduceIte,
    show z.length < f2 - z.length by omega, Nat.add_sub_cancel]

private theorem evalExpr_pairVar01 {f : Nat} {w bud : Word} {rest : List Word}
    (hf : 3 * w.length + 2 * bud.length + 8 ≤ f) :
    evalExpr f (w :: bud :: rest) (.pairE (.var 0) (.var 1)) =
      some (pairWord w bud, f - 2 - (w.length + 1) - bud.length - (2 * w.length + bud.length + 1)) := by
  have h1 : ∃ f2, f = f2 + 2 := ⟨f - 2, by omega⟩
  rcases h1 with ⟨f2, rfl⟩
  have hw_f2 : w.length ≤ f2 := by omega
  have h2 : ∃ f3, f2 - w.length = f3 + 1 := ⟨f2 - w.length - 1, by omega⟩
  rcases h2 with ⟨f3, hf3⟩
  simp only [evalExpr, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, hw_f2, ↓reduceIte, show min (f2 - w.length) (f2 + 1) = f3 + 1 by omega,
    show bud.length ≤ f3 by omega,
    show 2 * w.length + bud.length < f3 - bud.length by omega,
    show f3 - bud.length - (2 * w.length + bud.length + 1) =
      f2 + 2 - 2 - (w.length + 1) - bud.length - (2 * w.length + bud.length + 1) by omega]

private theorem evalExpr_pairVar02 {f : Nat} {y x w : Word}
    (hf : 3 * y.length + 2 * w.length + 8 ≤ f) :
    evalExpr f [y, x, w] (.pairE (.var 0) (.var 2)) =
      some (pairWord y w, f - 2 - (y.length + 1) - w.length - (2 * y.length + w.length + 1)) := by
  have h1 : ∃ f2, f = f2 + 2 := ⟨f - 2, by omega⟩
  rcases h1 with ⟨f2, rfl⟩
  have hy_f2 : y.length ≤ f2 := by omega
  have h2 : ∃ f3, f2 - y.length = f3 + 1 := ⟨f2 - y.length - 1, by omega⟩
  rcases h2 with ⟨f3, hf3⟩
  simp only [evalExpr, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, hy_f2, ↓reduceIte, show min (f2 - y.length) (f2 + 1) = f3 + 1 by omega,
    show w.length ≤ f3 by omega,
    show 2 * y.length + w.length < f3 - w.length by omega,
    show f3 - w.length - (2 * y.length + w.length + 1) =
      f2 + 2 - 2 - (y.length + 1) - w.length - (2 * y.length + w.length + 1) by omega]

private theorem evalExpr_callNE {f t r0 : Nat} {w bud u x z out : Word} {progNE : WordExpr}
    (hclNE : IsClosed 2 progNE = true) (hf : t + w.length + x.length + 6 ≤ f)
    (hr : evalExpr t [x, w] progNE = some (out, r0)) :
    ∃ rf, evalExpr f [w, bud, u, x, z] (.letE (.var 0) (.letE (.var 4) progNE)) = some (out, rf) := by
  have h1 : ∃ f2, f = f2 + 2 := ⟨f - 2, by omega⟩
  rcases h1 with ⟨f2, rfl⟩
  have hw_f2 : w.length ≤ f2 := by omega
  have h2 : ∃ f5, f2 - w.length = f5 + 2 := ⟨f2 - w.length - 2, by omega⟩
  rcases h2 with ⟨f5, hf5⟩
  have hx_f5 : x.length ≤ f5 := by omega
  have ht_f6 : t ≤ f5 - x.length := by omega
  have hNE := evalExpr_mono ht_f6 hr
  rw [← evalExpr_take_congr (f5 - x.length) 2 [x, w, w, bud, u, x, z] [x, w] progNE hclNE rfl] at hNE
  refine ⟨r0 + (f5 - x.length - t), ?_⟩
  simp only [evalExpr, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, hw_f2, ↓reduceIte, show min (f2 - w.length) (f2 + 1) = f5 + 2 by omega,
    hx_f5, show min (f5 - x.length) (f5 + 1) = f5 - x.length by omega, hNE]

private theorem inConcreteNE_implies_toTally_inConcreteNP {L : Word → Bool} (hNE : ConcreteNE L) :
    ConcreteNP (toTally L) := by
  rcases hNE with ⟨progNE, cw, kw, ct, kt, hclNE, hcoreNE, hhaltNE, hspecNE⟩
  let V : Word → Word → Bool := fun y w =>
    let x := natToDyadic y.length
    isAllTrue y &&
      decide (w.length ≤ cw * 2 ^ (kw * (x.length + 1))) &&
      match evalExpr (ct * 2 ^ (kt * (x.length + 1))) [x, w] progNE with
      | some ([true], _) => true
      | _ => false
  have hV_eq : ∀ y w, isAllTrue y = true →
      w.length ≤ cw * 2 ^ (kw * ((natToDyadic y.length).length + 1)) →
      ∃ r, evalExpr (ct * 2 ^ (kt * ((natToDyadic y.length).length + 1)))
        [natToDyadic y.length, w] progNE = some ([V y w], r) := by
    intro y w hAT hw
    obtain ⟨b, r, hr⟩ := hhaltNE (natToDyadic y.length) w hw
    refine ⟨r, ?_⟩
    have hVb : V y w = b := by
      simp only [V, hAT, hw, decide_true, Bool.true_and, hr]
      cases b <;> rfl
    rw [hVb]; exact hr
  obtain ⟨wAll⟩ := core_isAllTrue core_fst
  obtain ⟨wDec⟩ := core_comp core_unaryToDyadic core_fst
  obtain ⟨wPow⟩ := core_powBud cw kw
  obtain ⟨wLe⟩ := core_lenLe core_fst core_snd
  let callNE : WordExpr := .letE (.var 0) (.letE (.var 4) progNE)
  let checkW : WordExpr := .letE (.pairE (.var 0) (.var 1)) wLe.prog
  let innerBody : WordExpr :=
    .letE twoPowSuccProg
      (.letE wPow.prog
        (.letE (.sndE (.var 3))
          (.ite checkW callNE (.const [false]))))
  let fullProg : WordExpr :=
    .ite wAll.prog (.letE wDec.prog innerBody) (.const [false])
  have hcl_full : IsClosed 1 fullProg = true := by
    have h1 : IsClosed 2 twoPowSuccProg = true := by decide
    have h2 : IsClosed 3 wPow.prog = true := isClosed_mono (by decide : 1 ≤ 3) wPow.closed
    have h3 : IsClosed 5 checkW = true := by
      have hw : IsClosed 6 wLe.prog = true := isClosed_mono (by decide : 1 ≤ 6) wLe.closed
      simp [checkW, IsClosed, hw]
    have h4 : IsClosed 5 callNE = true := by
      have hn : IsClosed 7 progNE = true := isClosed_mono (by decide : 2 ≤ 7) hclNE
      simp [callNE, IsClosed, hn]
    simp [fullProg, innerBody, IsClosed, wAll.closed, wDec.closed, h1, h2, h3, h4]
  have hcore_full : IsCoreWordExpr fullProg = true := by
    have h1 : IsCoreWordExpr twoPowSuccProg = true := by decide
    simp [fullProg, innerBody, checkW, callNE, IsCoreWordExpr, wAll.core, wDec.core,
      h1, wPow.core, wLe.core, hcoreNE]
  let K1 := wPow.coeff * 3 ^ wPow.deg + 4
  let D1 := max wPow.deg 2
  let D := max wAll.deg (max wDec.deg (max (D1 * wLe.deg) (max kt D1)))
  let C := wAll.coeff + wDec.coeff + 22 + wPow.coeff * 3 ^ wPow.deg +
    wLe.coeff * K1 ^ wLe.deg + ct * 2 ^ kt + 8 * K1 + 40
  have hVcore : CorePolyTimeFn (fun z => [V (fstWord z) (sndWord z)]) := by
    refine ⟨⟨⟨fullProg, hcl_full, C, D, fun z => ?_⟩, hcore_full⟩⟩
    set N := z.length + 1
    have hN : 1 ≤ N := Nat.succ_pos _
    have hD_ge2 : 2 ≤ D := by dsimp only [D, D1]; omega
    have h1D : 1 ≤ N ^ D := Nat.pow_pos hN
    have hN2_D : N ^ 2 ≤ N ^ D := Nat.pow_le_pow_right hN hD_ge2
    have hN_D : N ≤ N ^ D := le_trans (by nlinarith) hN2_D
    have hN_K1D : N ^ D ≤ K1 * N ^ D := Nat.le_mul_of_pos_left _ (by dsimp only [K1]; omega)
    have hAll_le : wAll.coeff * N ^ wAll.deg ≤ wAll.coeff * N ^ D :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (le_max_left _ _))
    have hDec_le : wDec.coeff * N ^ wDec.deg ≤ wDec.coeff * N ^ D :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (le_trans (le_max_left _ _) (le_max_right _ _)))
    set B := C * N ^ D
    have hB_eq : B = wAll.coeff * N ^ D + wDec.coeff * N ^ D + 22 * N ^ D +
        wPow.coeff * 3 ^ wPow.deg * N ^ D + wLe.coeff * K1 ^ wLe.deg * N ^ D +
        ct * 2 ^ kt * N ^ D + 8 * K1 * N ^ D + 40 * N ^ D := by
      dsimp only [B, C]; ring
    obtain ⟨r0, hr0⟩ := wAll.spec z
    have hAll_ev := evalExpr_mono (show wAll.coeff * N ^ wAll.deg ≤ B - 1 by omega) hr0
    set r1 := r0 + (B - 1 - wAll.coeff * N ^ wAll.deg)
    cases hAT : isAllTrue (fstWord z) with
    | false =>
        have hVf : V (fstWord z) (sndWord z) = false := by simp [V, hAT]
        rw [hVf]; rw [hAT] at hAll_ev
        exact ⟨r1 - 2, evalExpr_ite_false_ok (by omega) hAll_ev
          (evalExpr_const_false_ok (by dsimp only [r1]; omega))⟩
    | true =>
        rw [hAT] at hAll_ev
        obtain ⟨rd, hrd⟩ := wDec.spec z
        have hDec_ev := evalExpr_mono (show wDec.coeff * N ^ wDec.deg ≤ r1 - 1 by
          dsimp only [r1]; omega) hrd
        set r2 := rd + (r1 - 1 - wDec.coeff * N ^ wDec.deg)
        set x := natToDyadic (fstWord z).length
        have hfst_le : (fstWord z).length ≤ z.length := fstWord_length_le z
        have hsnd_le : (sndWord z).length ≤ z.length := sndWord_length_le z
        have h2x : 2 ^ x.length ≤ N := by
          have := two_pow_le_dyadicToNat_succ x; rw [dyadicToNat_natToDyadic] at this; omega
        have h4x_D : 4 ^ x.length ≤ N ^ D := by
          have h4eq : 4 ^ x.length = (2 ^ x.length) ^ 2 := by
            rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
          rw [h4eq]
          exact le_trans (Nat.pow_le_pow_left h2x 2) hN2_D
        have hx_le_N : x.length ≤ N := le_trans (natToDyadic_length_le _) (by omega)
        have htp_need : 22 * 4 ^ x.length + 10 ≤ r2 - 1 := by dsimp only [r2, r1]; omega
        obtain ⟨r3, hr3, hr3_ge⟩ := evalExpr_twoPowSuccProg x (r2 - 1) htp_need
        rw [← evalExpr_take_congr (r2 - 1) 1 [x, z] [x] twoPowSuccProg (by decide) rfl] at hr3
        set u := List.replicate (2 ^ (x.length + 1)) true
        have hu_le : u.length + 1 ≤ 3 * N := by
          dsimp only [u]; rw [List.length_replicate, Nat.pow_succ, Nat.mul_comm]; omega
        have hwPow_le : wPow.coeff * (u.length + 1) ^ wPow.deg ≤
            wPow.coeff * 3 ^ wPow.deg * N ^ D := by
          have hp1 := Nat.pow_le_pow_left hu_le wPow.deg
          rw [Nat.mul_pow] at hp1
          have hpD : N ^ wPow.deg ≤ N ^ D :=
            Nat.pow_le_pow_right hN (by dsimp only [D, D1]; omega)
          calc wPow.coeff * (u.length + 1) ^ wPow.deg
              ≤ wPow.coeff * (3 ^ wPow.deg * N ^ wPow.deg) := Nat.mul_le_mul_left _ hp1
            _ = wPow.coeff * 3 ^ wPow.deg * N ^ wPow.deg := by rw [Nat.mul_assoc]
            _ ≤ wPow.coeff * 3 ^ wPow.deg * N ^ D := Nat.mul_le_mul_left _ hpD
        obtain ⟨rpow, hrpow⟩ := wPow.spec u
        have hPow_ev := evalExpr_mono (show wPow.coeff * (u.length + 1) ^ wPow.deg ≤ r3 - 1 by
          dsimp only [r2, r1] at hr3_ge; omega) hrpow
        rw [← evalExpr_take_congr (r3 - 1) 1 [u, x, z] [u] wPow.prog wPow.closed rfl] at hPow_ev
        set r4 := rpow + (r3 - 1 - wPow.coeff * (u.length + 1) ^ wPow.deg)
        set bud := List.replicate (cw * u.length ^ kw) true
        have hbud_eq : bud.length = cw * 2 ^ (kw * (x.length + 1)) := by
          dsimp only [bud, u]; rw [List.length_replicate, List.length_replicate, ← Nat.pow_mul,
            Nat.mul_comm (x.length + 1) kw]
        have hbud_le : bud.length ≤ wPow.coeff * 3 ^ wPow.deg * N ^ D1 := by
          have hbl := wPow.len_le u
          have hp1 := Nat.pow_le_pow_left hu_le wPow.deg
          rw [Nat.mul_pow] at hp1
          have hpD1 : N ^ wPow.deg ≤ N ^ D1 := Nat.pow_le_pow_right hN (le_max_left _ _)
          calc bud.length ≤ wPow.coeff * (u.length + 1) ^ wPow.deg := hbl
            _ ≤ wPow.coeff * (3 ^ wPow.deg * N ^ wPow.deg) := Nat.mul_le_mul_left _ hp1
            _ = wPow.coeff * 3 ^ wPow.deg * N ^ wPow.deg := by rw [Nat.mul_assoc]
            _ ≤ wPow.coeff * 3 ^ wPow.deg * N ^ D1 := Nat.mul_le_mul_left _ hpD1
        have hr4_ge : wLe.coeff * K1 ^ wLe.deg * N ^ D + ct * 2 ^ kt * N ^ D +
            8 * K1 * N ^ D + 24 * N ^ D ≤ r4 := by
          dsimp only [r4]; dsimp only [r2, r1] at hr3_ge; omega
        have hsnd_ev := evalExpr_sndVar3 (f := r4 - 1) (a := bud) (b := u) (c := x) (z := z) (by omega)
        set r5 := r4 - 1 - 2 - z.length - (z.length + 1)
        set w := sndWord z
        have hN_D1 : N ≤ N ^ D1 := by
          have h2le : 2 ≤ D1 := le_max_right _ _
          exact le_trans (by nlinarith) (Nat.pow_le_pow_right hN h2le)
        have hpair_le : (pairWord w bud).length + 1 ≤ K1 * N ^ D1 := by
          rw [pairWord_length]; dsimp only [K1]
          have : (wPow.coeff * 3 ^ wPow.deg + 4) * N ^ D1 =
              wPow.coeff * 3 ^ wPow.deg * N ^ D1 + 4 * N ^ D1 := by ring
          omega
        have hD1_D : N ^ D1 ≤ N ^ D := Nat.pow_le_pow_right hN (by dsimp only [D]; omega)
        have hbud_D : bud.length ≤ K1 * N ^ D := by
          have h1 : bud.length ≤ K1 * N ^ D1 := by dsimp only [K1]; rw [Nat.add_mul]; omega
          exact le_trans h1 (Nat.mul_le_mul_left K1 hD1_D)
        have hwLe_le : wLe.coeff * ((pairWord w bud).length + 1) ^ wLe.deg ≤
            wLe.coeff * K1 ^ wLe.deg * N ^ D := by
          have hp1 := Nat.pow_le_pow_left hpair_le wLe.deg
          rw [Nat.mul_pow, ← Nat.pow_mul] at hp1
          have hpD : N ^ (D1 * wLe.deg) ≤ N ^ D := Nat.pow_le_pow_right hN (by dsimp only [D]; omega)
          calc wLe.coeff * ((pairWord w bud).length + 1) ^ wLe.deg
              ≤ wLe.coeff * (K1 ^ wLe.deg * N ^ (D1 * wLe.deg)) := Nat.mul_le_mul_left _ hp1
            _ = wLe.coeff * K1 ^ wLe.deg * N ^ (D1 * wLe.deg) := by rw [Nat.mul_assoc]
            _ ≤ wLe.coeff * K1 ^ wLe.deg * N ^ D := Nat.mul_le_mul_left _ hpD
        have hr5_ge : wLe.coeff * K1 ^ wLe.deg * N ^ D + ct * 2 ^ kt * N ^ D +
            8 * K1 * N ^ D + 18 * N ^ D ≤ r5 := by dsimp only [r5]; omega
        have h8K1 : 8 * K1 * N ^ D = 8 * (K1 * N ^ D) := by ring
        have h2K1 : 2 * K1 * N ^ D = 2 * (K1 * N ^ D) := by ring
        have hw_K1D : w.length ≤ K1 * N ^ D := by omega
        have hpair_wb := evalExpr_pairVar01 (f := r5 - 2) (w := w) (bud := bud) (rest := [u, x, z])
          (by omega)
        set r6 := r5 - 2 - 2 - (w.length + 1) - bud.length - (2 * w.length + bud.length + 1)
        have hr6_ge : wLe.coeff * K1 ^ wLe.deg * N ^ D + ct * 2 ^ kt * N ^ D +
            2 * K1 * N ^ D + 10 * N ^ D ≤ r6 := by dsimp only [r6]; omega
        obtain ⟨rle, hrle⟩ := wLe.spec (pairWord w bud)
        rw [fstWord_pairWord, sndWord_pairWord] at hrle
        have hLe_ev := evalExpr_mono (show wLe.coeff * ((pairWord w bud).length + 1) ^ wLe.deg ≤ r6 by
          omega) hrle
        rw [← evalExpr_take_congr r6 1 (pairWord w bud :: [w, bud, u, x, z]) [pairWord w bud]
          wLe.prog wLe.closed rfl] at hLe_ev
        have hcheckW_ev : evalExpr (r5 - 1) [w, bud, u, x, z] checkW =
            some ([decide (w.length ≤ bud.length)],
              rle + (r6 - wLe.coeff * ((pairWord w bud).length + 1) ^ wLe.deg)) :=
          evalExpr_letE_ok (by omega) hpair_wb hLe_ev
        set r7 := rle + (r6 - wLe.coeff * ((pairWord w bud).length + 1) ^ wLe.deg)
        have hr7_ge : ct * 2 ^ kt * N ^ D + 2 * N ^ D + 10 ≤ r7 := by
          dsimp only [r7]; omega
        have hr1_pos : 1 ≤ r1 := by dsimp only [r1]; omega
        have hr2_pos : 1 ≤ r2 := by dsimp only [r2, r1]; omega
        have hr3_pos : 1 ≤ r3 := by dsimp only [r2, r1] at hr3_ge; omega
        have hr4_pos : 1 ≤ r4 := by omega
        have hr5_pos : 1 ≤ r5 := by omega
        by_cases hw_ok : w.length ≤ bud.length
        · have hw_ok' : w.length ≤ cw * 2 ^ (kw * (x.length + 1)) := by rwa [← hbud_eq]
          obtain ⟨rne, hrne⟩ := hV_eq (fstWord z) w hAT hw_ok'
          change evalExpr (ct * 2 ^ (kt * (x.length + 1))) [x, w] progNE =
            some ([V (fstWord z) w], rne) at hrne
          have hNE_le : ct * 2 ^ (kt * (x.length + 1)) ≤ ct * 2 ^ kt * N ^ D := by
            have hp1 : 2 ^ (x.length + 1) ≤ 2 * N := by
              rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left 2 h2x
            have hp2 := Nat.pow_le_pow_left hp1 kt
            rw [← Nat.pow_mul, Nat.mul_comm (x.length + 1) kt, Nat.mul_pow] at hp2
            have hpD : N ^ kt ≤ N ^ D := Nat.pow_le_pow_right hN (by dsimp only [D]; omega)
            calc ct * 2 ^ (kt * (x.length + 1))
                ≤ ct * (2 ^ kt * N ^ kt) := Nat.mul_le_mul_left _ hp2
              _ = ct * 2 ^ kt * N ^ kt := by rw [Nat.mul_assoc]
              _ ≤ ct * 2 ^ kt * N ^ D := Nat.mul_le_mul_left _ hpD
          obtain ⟨rf, hrf⟩ := evalExpr_callNE hclNE (f := r7) (bud := bud) (u := u) (z := z)
            (by omega) hrne
          rw [decide_eq_true hw_ok] at hcheckW_ev
          have hs5 := evalExpr_ite_true_ok (e := .const [false]) hr5_pos hcheckW_ev hrf
          have hs4 := evalExpr_letE_ok hr4_pos hsnd_ev hs5
          have hs3 := evalExpr_letE_ok hr3_pos hPow_ev hs4
          have hs2 := evalExpr_letE_ok hr2_pos hr3 hs3
          have hs1 := evalExpr_letE_ok hr1_pos hDec_ev hs2
          exact ⟨rf, evalExpr_ite_true_ok (e := .const [false]) (by omega) hAll_ev hs1⟩
        · have hw_bad : ¬(w.length ≤ cw * 2 ^ (kw * (x.length + 1))) := by rwa [← hbud_eq]
          have hVf : V (fstWord z) w = false := by
            dsimp only [x] at hw_bad; simp [V, hAT, hw_bad]
          rw [hVf]
          rw [decide_eq_false hw_ok] at hcheckW_ev
          have hs5 := evalExpr_ite_false_ok (t := callNE) hr5_pos hcheckW_ev
            (evalExpr_const_false_ok (by omega))
          have hs4 := evalExpr_letE_ok hr4_pos hsnd_ev hs5
          have hs3 := evalExpr_letE_ok hr3_pos hPow_ev hs4
          have hs2 := evalExpr_letE_ok hr2_pos hr3 hs3
          have hs1 := evalExpr_letE_ok hr1_pos hDec_ev hs2
          exact ⟨r7 - 2, evalExpr_ite_true_ok (e := .const [false]) (by omega) hAll_ev hs1⟩
  refine (concreteNP_iff_coreVerifier (toTally L)).mpr ⟨V, cw * 2 ^ kw, kw, hVcore, fun y => ?_⟩
  set x := natToDyadic y.length
  have h2x : 2 ^ x.length ≤ y.length + 1 := by
    have := two_pow_le_dyadicToNat_succ x; rwa [dyadicToNat_natToDyadic] at this
  have hw_lift : cw * 2 ^ (kw * (x.length + 1)) ≤ cw * 2 ^ kw * (y.length + 1) ^ kw := by
    have hp1 : 2 ^ (x.length + 1) ≤ 2 * (y.length + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left 2 h2x
    have hp2 := Nat.pow_le_pow_left hp1 kw
    rw [← Nat.pow_mul, Nat.mul_comm (x.length + 1) kw, Nat.mul_pow] at hp2
    calc cw * 2 ^ (kw * (x.length + 1))
        ≤ cw * (2 ^ kw * (y.length + 1) ^ kw) := Nat.mul_le_mul_left cw hp2
      _ = cw * 2 ^ kw * (y.length + 1) ^ kw := by rw [Nat.mul_assoc]
  constructor
  · intro hy
    simp only [toTally, Bool.and_eq_true] at hy
    obtain ⟨hAT, hLx⟩ := hy
    obtain ⟨w, hw, r, hr⟩ := (hspecNE x).mp hLx
    refine ⟨w, le_trans hw hw_lift, ?_⟩
    dsimp only [x] at hw hr
    simp [V, hAT, hw, hr]
  · rintro ⟨w, _, hV⟩
    simp only [V, Bool.and_eq_true, decide_eq_true_eq] at hV
    obtain ⟨⟨hAT, hw⟩, hmatch⟩ := hV
    obtain ⟨b, r, hr⟩ := hhaltNE x w hw
    rw [hr] at hmatch
    have hb : b = true := by cases b <;> simp at hmatch ⊢
    subst hb
    simp only [toTally, hAT, Bool.true_and]
    exact (hspecNE x).mpr ⟨w, hw, r, hr⟩

private theorem toTally_inConcreteNP_implies_inConcreteNE {L : Word → Bool}
    (hNP : ConcreteNP (toTally L)) : ConcreteNE L := by
  obtain ⟨V, cw, kw, hVcore, hVspec⟩ := (concreteNP_iff_coreVerifier (toTally L)).mp hNP
  let V' : Word → Word → Bool := fun y w =>
    decide (w.length ≤ cw * (y.length + 1) ^ kw) && V y w
  have hV'core : CorePolyTimeFn (fun z => [V' (fstWord z) (sndWord z)]) :=
    (core_andBool (core_lenLe core_snd (core_comp (core_polyBudget cw kw) core_fst)) hVcore).of_eq
      fun z => by simp [V']
  obtain ⟨wv⟩ := hV'core
  obtain ⟨progU, cU, dU, hclU, hcoreU, hspecU⟩ := exists_core_dyadicToUnary_exp
  let progNE : WordExpr := .letE progU (.letE (.pairE (.var 0) (.var 2)) wv.prog)
  have hclNE : IsClosed 2 progNE = true := by
    have h1 : IsClosed 2 progU = true := isClosed_mono (by decide : 1 ≤ 2) hclU
    have h2 : IsClosed 4 wv.prog = true := isClosed_mono (by decide : 1 ≤ 4) wv.closed
    simp [progNE, IsClosed, h1, h2]
  have hcoreNE : IsCoreWordExpr progNE = true := by
    simp [progNE, IsCoreWordExpr, hcoreU, wv.core]
  let K := cw + 4
  let D := max dU ((kw + 1) * wv.deg + kw + 1)
  let C := cU + wv.coeff * K ^ wv.deg + 4 * cw + 16
  have heval : ∀ (x w : Word), w.length ≤ cw * 2 ^ (kw * (x.length + 1)) →
      ∃ r, evalExpr (C * 2 ^ (D * (x.length + 1))) [x, w] progNE =
        some ([V' (List.replicate (dyadicToNat x) true) w], r) := by
    intro x w hw
    have hn : 1 ≤ x.length + 1 := Nat.succ_pos _
    set y := List.replicate (dyadicToNat x) true
    have hy_lt : y.length + 1 < 2 ^ (x.length + 1) := by
      rw [List.length_replicate]; exact dyadicToNat_succ_lt_two_pow_succ x
    have h1D : 1 ≤ 2 ^ (D * (x.length + 1)) := Nat.pow_pos (by decide)
    have hU_le : cU * 2 ^ (dU * (x.length + 1)) ≤ cU * 2 ^ (D * (x.length + 1)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_left _ _)))
    have h1_kw1 : 2 ^ (x.length + 1) ≤ 2 ^ ((kw + 1) * (x.length + 1)) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith)
    have hkw_kw1 : 2 ^ (kw * (x.length + 1)) ≤ 2 ^ ((kw + 1) * (x.length + 1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_succ kw))
    have hp_len : (pairWord y w).length + 1 ≤ K * 2 ^ ((kw + 1) * (x.length + 1)) := by
      rw [pairWord_length]; dsimp only [K]
      have hcw_le : cw * 2 ^ (kw * (x.length + 1)) ≤ cw * 2 ^ ((kw + 1) * (x.length + 1)) :=
        Nat.mul_le_mul_left cw hkw_kw1
      have hmul : (cw + 4) * 2 ^ ((kw + 1) * (x.length + 1)) =
          cw * 2 ^ ((kw + 1) * (x.length + 1)) + 4 * 2 ^ ((kw + 1) * (x.length + 1)) := by ring
      omega
    have hwv_le : wv.coeff * ((pairWord y w).length + 1) ^ wv.deg ≤
        wv.coeff * K ^ wv.deg * 2 ^ (D * (x.length + 1)) := by
      have hp1 := Nat.pow_le_pow_left hp_len wv.deg
      rw [Nat.mul_pow, ← Nat.pow_mul] at hp1
      have hD_ge : (kw + 1) * (x.length + 1) * wv.deg ≤ D * (x.length + 1) := by
        have : (kw + 1) * wv.deg ≤ D := le_trans (by omega) (le_max_right _ _)
        have hcomm : (kw + 1) * (x.length + 1) * wv.deg = ((kw + 1) * wv.deg) * (x.length + 1) := by ring
        rw [hcomm]; exact Nat.mul_le_mul_right _ this
      calc wv.coeff * ((pairWord y w).length + 1) ^ wv.deg
          ≤ wv.coeff * (K ^ wv.deg * 2 ^ ((kw + 1) * (x.length + 1) * wv.deg)) :=
            Nat.mul_le_mul_left _ hp1
        _ = wv.coeff * K ^ wv.deg * 2 ^ ((kw + 1) * (x.length + 1) * wv.deg) := by ring
        _ ≤ wv.coeff * K ^ wv.deg * 2 ^ (D * (x.length + 1)) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hD_ge)
    have hkw_D : 2 ^ (kw * (x.length + 1)) ≤ 2 ^ (D * (x.length + 1)) :=
      Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right _ (le_trans (by omega : kw ≤ (kw + 1) * wv.deg + kw + 1) (le_max_right _ _)))
    have h1_D : 2 ^ (x.length + 1) ≤ 2 ^ (D * (x.length + 1)) :=
      Nat.pow_le_pow_right (by decide)
        (by have : 1 ≤ D := le_trans (by omega : 1 ≤ (kw + 1) * wv.deg + kw + 1) (le_max_right _ _); nlinarith)
    set B := C * 2 ^ (D * (x.length + 1))
    have hB_eq : B = cU * 2 ^ (D * (x.length + 1)) + wv.coeff * K ^ wv.deg * 2 ^ (D * (x.length + 1)) +
        4 * cw * 2 ^ (D * (x.length + 1)) + 16 * 2 ^ (D * (x.length + 1)) := by
      dsimp only [B, C]; ring
    obtain ⟨ru, hru⟩ := hspecU x
    have hU_ev := evalExpr_mono (show cU * 2 ^ (dU * (x.length + 1)) ≤ B - 1 by omega) hru
    rw [← evalExpr_take_congr (B - 1) 1 [x, w] [x] progU hclU rfl] at hU_ev
    set r1 := ru + (B - 1 - cU * 2 ^ (dU * (x.length + 1)))
    have hcw_D : cw * 2 ^ (kw * (x.length + 1)) ≤ cw * 2 ^ (D * (x.length + 1)) :=
      Nat.mul_le_mul_left cw hkw_D
    have h4cw_eq : 4 * cw * 2 ^ (D * (x.length + 1)) = 4 * (cw * 2 ^ (D * (x.length + 1))) := by ring
    have hr1_ge : wv.coeff * ((pairWord y w).length + 1) ^ wv.deg + 4 * y.length + 4 * w.length + 12 ≤ r1 := by
      dsimp only [r1]; omega
    have hpair_ev := evalExpr_pairVar02 (f := r1 - 1) (y := y) (x := x) (w := w) (by omega)
    set r2 := r1 - 1 - 2 - (y.length + 1) - w.length - (2 * y.length + w.length + 1)
    obtain ⟨rv, hrv⟩ := wv.spec (pairWord y w)
    rw [fstWord_pairWord, sndWord_pairWord] at hrv
    have hV_ev := evalExpr_mono (show wv.coeff * ((pairWord y w).length + 1) ^ wv.deg ≤ r2 by
      dsimp only [r2]; omega) hrv
    rw [← evalExpr_take_congr r2 1 (pairWord y w :: [y, x, w]) [pairWord y w] wv.prog wv.closed rfl] at hV_ev
    exact ⟨rv + (r2 - wv.coeff * ((pairWord y w).length + 1) ^ wv.deg),
      evalExpr_letE_ok (by omega) hU_ev (evalExpr_letE_ok (by omega) hpair_ev hV_ev)⟩
  refine ⟨progNE, cw, kw, C, D, hclNE, hcoreNE, fun x w hw => ?_, fun x => ?_⟩
  · obtain ⟨r, hr⟩ := heval x w hw
    exact ⟨V' (List.replicate (dyadicToNat x) true) w, r, hr⟩
  · set y := List.replicate (dyadicToNat x) true
    have hy_lt : y.length + 1 < 2 ^ (x.length + 1) := by
      rw [List.length_replicate]; exact dyadicToNat_succ_lt_two_pow_succ x
    have hw_lift : cw * (y.length + 1) ^ kw ≤ cw * 2 ^ (kw * (x.length + 1)) := by
      have hp1 := Nat.pow_le_pow_left (le_of_lt hy_lt) kw
      rw [← Nat.pow_mul, Nat.mul_comm (x.length + 1) kw] at hp1
      exact Nat.mul_le_mul_left cw hp1
    have htoT : toTally L y = L x := by simp [y, toTally]
    rw [← htoT, hVspec y]
    constructor
    · rintro ⟨w, hw, hVw⟩
      have hw' := le_trans hw hw_lift
      obtain ⟨r, hr⟩ := heval x w hw'
      have hV't : V' y w = true := by simp [V', hw, hVw]
      rw [hV't] at hr
      exact ⟨w, hw', r, hr⟩
    · rintro ⟨w, hw', r, hr⟩
      obtain ⟨r', hr'⟩ := heval x w hw'
      have heq := evalExpr_eq_of_le hr hr'
      have hV't : V' y w = true := by injection heq with h; exact h.symm
      simp only [V', Bool.and_eq_true, decide_eq_true_eq] at hV't
      exact ⟨w, hV't.1, hV't.2⟩

/-- **Exact Exponential–Tally Correspondence for Nondeterministic Classes (`NE ↔ Tally NP`):**
`L ∈ ConcreteNE` if and only if `toTally L ∈ ConcreteNP`. -/
theorem inConcreteNE_iff_toTally_inConcreteNP (L : Word → Bool) :
    ConcreteNE L ↔ ConcreteNP (toTally L) :=
  ⟨inConcreteNE_implies_toTally_inConcreteNP, toTally_inConcreteNP_implies_inConcreteNE⟩

/-- For every tally language `T`, `ConcreteP T ↔ ConcreteE (fromTally T)`. -/
theorem inConcreteP_iff_fromTally_inConcreteE {T : Word → Bool} (hT : IsTally T) :
    ConcreteP T ↔ ConcreteE (fromTally T) := by
  rw [inConcreteE_iff_toTally_inConcreteP, toTally_fromTally_of_isTally hT]

/-- For every tally language `T`, `ConcreteNP T ↔ ConcreteNE (fromTally T)`. -/
theorem inConcreteNP_iff_fromTally_inConcreteNE {T : Word → Bool} (hT : IsTally T) :
    ConcreteNP T ↔ ConcreteNE (fromTally T) := by
  rw [inConcreteNE_iff_toTally_inConcreteNP, toTally_fromTally_of_isTally hT]

/-! ## Section 2: Flagship Theorem 2 — HIS 1985 Upward Separation & `P`-Printability Collapse -/

/-- Book (1974) tally characterization: `E = NE` iff every tally language in `NP` lies in `P`. -/
theorem his85_E_eq_NE_iff_no_tally_in_NP_diff_P :
    (∀ L : Word → Bool, ConcreteNE L → ConcreteE L) ↔
      (∀ T : Word → Bool, IsTally T → ConcreteNP T → ConcreteP T) := by
  constructor
  · intro hENE T hT hTNP
    exact (inConcreteP_iff_fromTally_inConcreteE hT).mpr
      (hENE (fromTally T) ((inConcreteNP_iff_fromTally_inConcreteNE hT).mp hTNP))
  · intro hTally L hLNE
    exact (inConcreteE_iff_toTally_inConcreteP L).mpr
      (hTally (toTally L) (toTally_isTally L)
        ((inConcreteNE_iff_toTally_inConcreteNP L).mp hLNE))

/-- **Flagship Theorem 2a (Hartmanis–Immerman–Sewelson 1985 Main Theorem):**
`E = NE` if and only if there is no polynomially sparse language in `NP \ P`. -/
theorem his85_E_eq_NE_iff_no_sparse_in_NP_diff_P :
    (∀ L : Word → Bool, ConcreteNE L → ConcreteE L) ↔
      (∀ S : Word → Bool, IsSparseSlice S → ConcreteNP S → ConcreteP S) :=
  his85_E_eq_NE_iff_no_tally_in_NP_diff_P.trans his85_tally_iff_sparse_in_NP_diff_P

/-- **Flagship Theorem 2b (Exact Upward Separation Form):**
There exists a sparse set in `NP \ P` if and only if `E ≠ NE`. -/
theorem his85_exists_sparse_in_NP_diff_P_iff_E_ne_NE :
    (∃ S : Word → Bool, IsSparseSlice S ∧ ConcreteNP S ∧ ¬ConcreteP S) ↔
      (∃ L : Word → Bool, ConcreteNE L ∧ ¬ConcreteE L) := by
  have h := his85_E_eq_NE_iff_no_sparse_in_NP_diff_P
  constructor
  · rintro ⟨S, hSp, hNP, hnotP⟩
    by_contra hnone
    push Not at hnone
    exact hnotP (h.mp hnone S hSp hNP)
  · rintro ⟨L, hNE, hnotE⟩
    by_contra hnone
    push Not at hnone
    exact hnotE (h.mpr hnone L hNE)

/-- Existence of any sparse set in `NP \ P` immediately implies `P ≠ NP`. -/
theorem his85_sparse_separation_implies_P_ne_NP :
    (∃ S : Word → Bool, IsSparseSlice S ∧ ConcreteNP S ∧ ¬ConcreteP S) →
      (∃ L : Word → Bool, ConcreteNP L ∧ ¬ConcreteP L) :=
  fun ⟨S, _, hNP, hnotP⟩ => ⟨S, hNP, hnotP⟩

/-- Upward collapse: `P = NP` implies `E = NE`. -/
theorem his85_P_eq_NP_implies_E_eq_NE :
    (∀ L : Word → Bool, ConcreteNP L → ConcreteP L) →
      (∀ L : Word → Bool, ConcreteNE L → ConcreteE L) :=
  fun hPNP => his85_E_eq_NE_iff_no_sparse_in_NP_diff_P.mpr (fun S _ hNP => hPNP S hNP)

/-- **`P`-Printability Collapse Corollary:**
If `E = NE`, then every polynomially sparse language in `NP` is `P`-printable. -/
theorem his85_E_eq_NE_implies_sparse_NP_pPrintable :
    (∀ L : Word → Bool, ConcreteNE L → ConcreteE L) →
      (∀ S : Word → Bool, IsSparseSlice S → ConcreteNP S → IsPPrintable S) :=
  fun hENE =>
    his85_tally_collapse_implies_sparse_NP_pPrintable
      (his85_E_eq_NE_iff_no_tally_in_NP_diff_P.mp hENE)

/-- Physical `BinaryMachine` statement of HIS 1985 Upward Separation:
`ConcreteE = ConcreteNE` iff no sparse set separates `UniversalMachineNKt.InBM_NP` from
`SecondOrderBoundedArith.InBM_P`. -/
theorem his85_E_eq_NE_iff_no_sparse_inBM_NP_diff_P :
    (∀ L : Word → Bool, ConcreteNE L → ConcreteE L) ↔
      (∀ S : Word → Bool, IsSparseSlice S →
        PNP.UniversalMachineNKt.InBM_NP S → PNP.SecondOrderBoundedArith.InBM_P S) := by
  rw [his85_E_eq_NE_iff_no_sparse_in_NP_diff_P]
  constructor
  · intro h S hSp hBM
    exact (concreteP_iff_inBM_P S).mp (h S hSp ((concreteNP_iff_universalInBM_NP S).mpr hBM))
  · intro h S hSp hNP
    exact (concreteP_iff_inBM_P S).mpr (h S hSp ((concreteNP_iff_universalInBM_NP S).mp hNP))

/-! ## Section 3: Flagship Theorem 3 — Sparsity Sharpness & Kernel-Checked `decide` Witnesses -/

/-- The full binary language `Σ*` (`census allWordsLang n = 2 ^ n`). -/
def allWordsLang : Word → Bool := fun _ => true

/-- Half-dense binary language accepting words whose first `⌊|w|/2⌋` bits are `false`
(`census halfDenseLang n = 2 ^ (n - n / 2) ≥ 2 ^ (n / 2)`). -/
def halfDenseLang (w : Word) : Bool :=
  (w.take (w.length / 2)).all (· == false)

/-- Exact census of `allWordsLang` at length `n` is `2 ^ n`. -/
theorem census_allWordsLang (n : Nat) : census allWordsLang n = 2 ^ n := by
  unfold allWordsLang
  simp [census, sliceOf, wordsOfLen_length]

/-- Exact lower bound on the census of `halfDenseLang`: `2 ^ (n / 2) ≤ census halfDenseLang n`. -/
theorem census_halfDenseLang_ge (n : Nat) : 2 ^ (n / 2) ≤ census halfDenseLang n := by
  let pfx := List.replicate (n / 2) false
  let imgs : List Word := (wordsOfLen (n - n / 2)).map (pfx ++ ·)
  have hnd : imgs.Nodup :=
    (wordsOfLen_nodup (n - n / 2)).map fun _ _ h => List.append_cancel_left h
  have hmem : ∀ w ∈ imgs, w.length = n ∧ halfDenseLang w = true := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
    have hul : u.length = n - n / 2 := (mem_wordsOfLen_iff (n - n / 2) u).mp hu
    have hlen : (pfx ++ u).length = n := by
      simp only [List.length_append, pfx, List.length_replicate, hul]; omega
    refine ⟨hlen, ?_⟩
    simp only [halfDenseLang, hlen, pfx]
    rw [List.take_left' (List.length_replicate ..)]
    simp
  have hle := nodup_length_le_census hnd hmem
  have himgs_len : imgs.length = 2 ^ (n - n / 2) := by
    simp [imgs, wordsOfLen_length]
  have hpow : 2 ^ (n / 2) ≤ 2 ^ (n - n / 2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Strong exponential dominance: for every `(c, d)`, there is `N` such that for all `n ≥ N`,
`c * (n + 1) ^ d + c < 2 ^ n`. -/
theorem eventually_poly_lt_two_pow (c d : Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → c * (n + 1) ^ d + c < 2 ^ n := by
  have hstep_ratio : ∀ (b : Nat), ∃ N : Nat, ∀ n : Nat, N ≤ n → (n + 1) ^ b < 2 ^ n := by
    intro b
    have hsq : ∀ q : Nat, 5 ≤ q → q ^ 2 < 2 ^ q := by
      intro q hq
      induction q with
      | zero => omega
      | succ m ih =>
          by_cases hm : m < 5
          · have : m = 4 := by omega
            subst this; decide
          · have h1 := ih (by omega)
            have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by simp [Nat.pow_succ, Nat.mul_comm]
            rw [hpow]
            have : (m + 1) ^ 2 < 2 * m ^ 2 := by nlinarith
            omega
    refine ⟨(b + 1) * max (2 * (b + 1)) 5, fun n hn => ?_⟩
    set q := n / (b + 1)
    have hq_ge : max (2 * (b + 1)) 5 ≤ q :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos b)).mpr (by rw [Nat.mul_comm]; exact hn)
    have hq5 : 5 ≤ q := le_trans (le_max_right _ _) hq_ge
    have hq2b : 2 * (b + 1) ≤ q := le_trans (le_max_left _ _) hq_ge
    have hn_lt : n + 1 ≤ (b + 1) * (q + 1) := by
      have hdiv : (b + 1) * q + n % (b + 1) = n := Nat.div_add_mod n (b + 1)
      have hmod : n % (b + 1) < b + 1 := Nat.mod_lt n (Nat.succ_pos b)
      have hmul : (b + 1) * (q + 1) = (b + 1) * q + (b + 1) := by ring
      omega
    have hn_sq : n + 1 ≤ q ^ 2 := by
      have : (b + 1) * (q + 1) ≤ q ^ 2 := by nlinarith
      exact le_trans hn_lt this
    have hq_pow : q ^ 2 < 2 ^ q := hsq q hq5
    have hmul_le : (b + 1) * q ≤ n := Nat.mul_div_le n (b + 1)
    have hpow_le : (2 ^ q) ^ (b + 1) ≤ 2 ^ n := by
      rw [← Nat.pow_mul, Nat.mul_comm q (b + 1)]
      exact Nat.pow_le_pow_right (by decide) hmul_le
    have hlt_pow : (n + 1) ^ b < (2 ^ q) ^ (b + 1) := by
      calc (n + 1) ^ b ≤ (q ^ 2) ^ b := Nat.pow_le_pow_left hn_sq b
        _ ≤ (2 ^ q) ^ b := Nat.pow_le_pow_left (le_of_lt hq_pow) b
        _ < (2 ^ q) ^ b * 2 ^ q := by
            have h1 : 1 ≤ (2 ^ q) ^ b := Nat.pow_pos (Nat.pow_pos (by decide))
            have h2 : 2 ≤ 2 ^ q := by
              have : 2 ^ 1 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            nlinarith
        _ = (2 ^ q) ^ (b + 1) := (Nat.pow_succ _ _).symm
    exact lt_of_lt_of_le hlt_pow hpow_le
  obtain ⟨N0, hN0⟩ := hstep_ratio (d + 1)
  refine ⟨max N0 (2 * c + 1), fun n hn => ?_⟩
  have h1 := hN0 n (le_trans (le_max_left _ _) hn)
  have h2 : 2 * c + 1 ≤ n + 1 := by
    have := le_trans (le_max_right N0 (2 * c + 1)) hn; omega
  have hp1 : 1 ≤ (n + 1) ^ d := Nat.pow_pos (Nat.succ_pos n)
  have hle : c * (n + 1) ^ d + c ≤ (n + 1) ^ (d + 1) := by
    have hpow : (n + 1) ^ (d + 1) = (n + 1) * (n + 1) ^ d := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hc : c ≤ c * (n + 1) ^ d := Nat.le_mul_of_pos_right c hp1
    have h2c : 2 * c * (n + 1) ^ d ≤ (n + 1) * (n + 1) ^ d :=
      Nat.mul_le_mul_right _ (by omega)
    have hmul : 2 * c * (n + 1) ^ d = c * (n + 1) ^ d + c * (n + 1) ^ d := by ring
    omega
  exact lt_of_le_of_lt hle h1

/-- **Flagship Theorem 3a — Sparsity Sharpness (`non_sparse_census_blowup_sharpness`):**
Neither `allWordsLang` (census `2^n`, in `ConcreteP`) nor `halfDenseLang` (census `≥ 2^(n/2)`)
is polynomially sparse, and for both languages the unary census encoding `natPair2 n (census L n)`
and tally-bit encoding `natPair4 n (census L n) 0 0` outgrow every polynomial `c * (n + 1) ^ d`.
This isolates why HIS 1985 upward separation requires polynomial sparsity and does not equate
`P = NP` directly with `E = NE`. -/
theorem non_sparse_census_blowup_sharpness :
    ConcreteP allWordsLang ∧
    ¬IsSparseSlice allWordsLang ∧
    ¬IsSparseSlice halfDenseLang ∧
    (∀ c d : Nat, ∃ n : Nat,
      c * (n + 1) ^ d < natPair2 n (census allWordsLang n) ∧
      c * (n + 1) ^ d < natPair4 n (census allWordsLang n) 0 0) ∧
    (∀ c d : Nat, ∃ n : Nat,
      c * (n + 1) ^ d < natPair2 n (census halfDenseLang n)) := by
  have hallP : ConcreteP allWordsLang :=
    (concreteP_iff_corePolyTimeFn allWordsLang).mpr (core_const [true])
  have hnotAll : ¬IsSparseSlice allWordsLang := by
    rintro ⟨c, d, hbound⟩
    obtain ⟨N, hN⟩ := eventually_poly_lt_two_pow c d
    have h1 := hN N (le_refl N)
    have h2 := hbound N
    rw [census_allWordsLang] at h2
    have hp : N ^ d ≤ (N + 1) ^ d := Nat.pow_le_pow_left (Nat.le_succ N) d
    have hcm : c * N ^ d ≤ c * (N + 1) ^ d := Nat.mul_le_mul_left c hp
    omega
  have hnotHalf : ¬IsSparseSlice halfDenseLang := by
    rintro ⟨c, d, hbound⟩
    obtain ⟨N, hN⟩ := eventually_poly_lt_two_pow (c * 2 ^ d + 1) d
    let n := 2 * N
    have h1 := hN N (le_refl N)
    have h2 := hbound n
    have h3 := census_halfDenseLang_ge n
    have hn_div : n / 2 = N := by dsimp only [n]; omega
    rw [hn_div] at h3
    have hpow : n ^ d ≤ 2 ^ d * (N + 1) ^ d := by
      have : n ≤ 2 * (N + 1) := by dsimp only [n]; omega
      have hp := Nat.pow_le_pow_left this d
      exact le_trans hp (by rw [Nat.mul_pow])
    have hcm : c * n ^ d + c ≤ (c * 2 ^ d + 1) * (N + 1) ^ d + (c * 2 ^ d + 1) := by
      have h1' : c * n ^ d ≤ c * (2 ^ d * (N + 1) ^ d) := Nat.mul_le_mul_left c hpow
      have hmul : (c * 2 ^ d + 1) * (N + 1) ^ d =
          c * (2 ^ d * (N + 1) ^ d) + (N + 1) ^ d := by ring
      have hc2 : c ≤ c * 2 ^ d + 1 := by
        have : 1 ≤ 2 ^ d := Nat.pow_pos (by decide)
        have : c ≤ c * 2 ^ d := Nat.le_mul_of_pos_right c this
        omega
      omega
    omega
  have hblowAll : ∀ c d : Nat, ∃ n : Nat,
      c * (n + 1) ^ d < natPair2 n (census allWordsLang n) ∧
      c * (n + 1) ^ d < natPair4 n (census allWordsLang n) 0 0 := by
    intro c d
    obtain ⟨N, hN⟩ := eventually_poly_lt_two_pow c d
    have h1 := hN N (le_refl N)
    have h2 : 2 ^ N ≤ natPair2 N (census allWordsLang N) := by
      rw [census_allWordsLang]; exact snd_le_natPair2 N (2 ^ N)
    have h3 : natPair2 N (census allWordsLang N) ≤ natPair4 N (census allWordsLang N) 0 0 :=
      fst_le_natPair2 _ _
    exact ⟨N, by omega, by omega⟩
  have hblowHalf : ∀ c d : Nat, ∃ n : Nat,
      c * (n + 1) ^ d < natPair2 n (census halfDenseLang n) := by
    intro c d
    obtain ⟨N, hN⟩ := eventually_poly_lt_two_pow (c * 2 ^ d + 1) d
    let n := 2 * N
    have h1 := hN N (le_refl N)
    have h2 := census_halfDenseLang_ge n
    have hn_div : n / 2 = N := by dsimp only [n]; omega
    rw [hn_div] at h2
    have h3 : census halfDenseLang n ≤ natPair2 n (census halfDenseLang n) := snd_le_natPair2 _ _
    have hpow : (n + 1) ^ d ≤ 2 ^ d * (N + 1) ^ d := by
      have : n + 1 ≤ 2 * (N + 1) := by dsimp only [n]; omega
      have hp := Nat.pow_le_pow_left this d
      rw [Nat.mul_pow] at hp
      exact hp
    have hcm : c * (n + 1) ^ d ≤ (c * 2 ^ d + 1) * (N + 1) ^ d + (c * 2 ^ d + 1) := by
      have h1' : c * (n + 1) ^ d ≤ c * (2 ^ d * (N + 1) ^ d) := Nat.mul_le_mul_left c hpow
      have hmul : (c * 2 ^ d + 1) * (N + 1) ^ d =
          c * (2 ^ d * (N + 1) ^ d) + (N + 1) ^ d := by ring
      omega
    exact ⟨n, by omega⟩
  exact ⟨hallP, hnotAll, hnotHalf, hblowAll, hblowHalf⟩

/-! ### Flagship Theorem 3b — Concrete Kernel-Checked `decide` Witnesses on `{0,1}^4` -/

/-- Concrete 3-element sparse slice on `{0,1}^4`:
`{[0,0,1,1], [1,0,1,0], [1,1,0,1]}`. -/
def demoSparseSet (w : Word) : Bool :=
  w == [false, false, true, true] ||
  w == [true, false, true, false] ||
  w == [true, true, false, true]

/-- Kernel-checked `decide` witness: `demoSparseSet` has exact census `3` at length `4`. -/
theorem demoSparse_census_eq_three : census demoSparseSet 4 = 3 := by decide

/-- Kernel-checked `decide` witness: exact sorted slice of `demoSparseSet` at length `4`. -/
theorem demoSparse_slice_eq :
    sliceOf demoSparseSet 4 =
      [[false, false, true, true], [true, false, true, false], [true, true, false, true]] := by
  decide

/-- Kernel-checked `decide` witness: `findCensusExec (censusLang demoSparseSet) 4 5 = 3`
by direct kernel reduction of the pure-tally census oracle. -/
theorem demoSparse_findCensus_decide :
    findCensusExec (censusLang demoSparseSet) 4 5 = 3 := by
  decide

/-- Kernel-checked `decide` witness: direct bit-by-bit recovery from `tallyBitCheck` on
`sliceOf demoSparseSet 4` matches the exact 3-element sorted slice. -/
theorem demoSparse_tallyBitCheck_decide :
    (List.range 3).map (fun i =>
      (List.range 4).map (fun j => tallyBitCheck (sliceOf demoSparseSet 4) 3 i j)) =
      [[false, false, true, true], [true, false, true, false], [true, true, false, true]] := by
  decide

/-- Exact slice reconstruction `reconstructSliceExec` with `censusLang demoSparseSet` and
`tallyBitLang demoSparseSet` recovers the exact 3-element slice. -/
theorem demoSparse_reconstruct_exact :
    reconstructSliceExec (censusLang demoSparseSet) (tallyBitLang demoSparseSet) 4 5 =
      [[false, false, true, true], [true, false, true, false], [true, true, false, true]] := by
  rw [reconstructSliceExec_eq_sliceOf demoSparseSet 4 5 (by decide)]
  decide

/-- `reconstructSliceExec` matches `demoSparseSet` membership across all `16` strings of
`{0,1}^4`. -/
theorem demoSparse_reconstruct_all16 :
    (wordsOfLen 4).all (fun w =>
      decide (w ∈ reconstructSliceExec (censusLang demoSparseSet) (tallyBitLang demoSparseSet) 4 5) ==
        demoSparseSet w) = true := by
  rw [demoSparse_reconstruct_exact]
  decide

/-- Kernel-checked `decide` witness: prefix-tree descent `prefixTreeLevel` at depth `4`
recovers the exact same 3-element slice `sliceOf demoSparseSet 4`. -/
theorem demoSparse_prefixTree_exact :
    prefixTreeLevel (hasPrefixExt demoSparseSet 4) 4 =
      [[false, false, true, true], [true, false, true, false], [true, true, false, true]] := by
  decide

/-- Exact `dyadicToNat` / `natToDyadic` round-trip across all elements of `sliceOf demoSparseSet 4`. -/
theorem demoSparse_dyadic_roundtrip :
    (sliceOf demoSparseSet 4).all (fun w => natToDyadic (dyadicToNat w) == w) = true := by
  simp

end PNP.HIS85SparseNPvsExpAndSharpnessTheorem
