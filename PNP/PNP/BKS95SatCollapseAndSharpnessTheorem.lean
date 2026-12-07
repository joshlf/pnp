/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import PNP.BKS95TrakhtenbrotDichotomyAndCollapseCore

/-!
# SAT Collapse and Sharpness Theorems for Approximable Sets

This module proves the polynomial-time SAT collapse and sharpness theorems of Richard Beigel,
Martin Kummer, and Frank Stephan, *"Approximable Sets"*, Information and Computation 120(2):304–314
(1995), `doi:10.1006/inco.1995.1115` (conference version: *9th IEEE Structure in Complexity Theory
Conference (SCT '94)*, pp. 12–23, `doi:10.1109/sct.1994.315822`), anchored directly to the concrete
binary-encoded propositional satisfiability language `PNP.SATCertificate.satWord` and the clocked
word-machine complexity classes `InP` and `InNP`.

## Main Results

1. **Formula Disjunction and Arity Lifting (`liftFormula`, `disjFormula`, `disjList`):**
   Lifting a `Formula m` to `Formula (m + k)` preserves `encodeBody` verbatim while shifting the
   leading unary arity prefix `unary (m + k)`, yielding automatic pairwise distinctness across
   `d` disjunctive queries built from a shared frontier of `2 ^ d - 1` formulas.
2. **Polynomial-Time Word-Level Formula Primitives (`validFormulaWord`, `restrictBodyWord`,
   `evalFormula0Word`):**
   Single-pass `CorePolyTimeFn` implementations of formula syntax validation, variable-0
   restriction, and zero-variable evaluation matching `SATCertificate.decodeFormula`,
   `FiniteSearch.Formula.restrict`, and `FiniteSearch.Formula.eval Fin.elim0`.
3. **Frontier-Pruning Self-Reduction and SAT Collapse (`bks95_sat_pmc_implies_inP`,
   `bks95_sat_verbose_implies_inP`, `bks95_sat_freq_implies_inP`,
   `bks95_np_in_pmc_implies_P_eq_NP`, `bks95_np_in_freq_implies_P_eq_NP`):**
   For every `d ≥ 1`, if `SATCertificate.satWord` lies in `P-mc(d)` (`InPMc d`, equivalently
   `InPVerbose d (2 ^ d - 1)`), or in `PF(m, d)` for any `1 ≤ m ≤ d`, then
   `InP SATCertificate.satWord` and consequently `∀ L, InNP L → InP L`.
4. **Sharpness Boundaries and Executable Witnesses (`inPFreq_zero_trivial`,
   `inPVerbose_full_trivial`, `bks95_hamming_diameter_tight_3_2`, and `decide` witnesses):**
   Sharpness of the thresholds `m = 0` vs `m ≥ 1`, `k = 2 ^ d` vs `k ≤ 2 ^ d - 1`, and the
   exact `2 * (n - m)` Hamming-diameter bound at `(m, n) = (2, 3)`.
-/

namespace PNP.BKS95SatCollapseAndSharpnessTheorem

open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn core_id core_const core_consBit core_headBit
  core_tailW core_isNil core_fst core_snd core_comp core_pair core_ite core_eq core_append
  core_loopBits_bounded core_consBit_of core_fst_of core_snd_of)
open PNP.PolyTimeTransducerBridge hiding Word
open PNP.SATCertificate hiding Word InP InNP
open PNP.UniversalMachineNKt (inBM_NP_satWord)
open PNP.FiniteSearch
open PNP.BKS95FrequencyAndVerboseCore
open PNP.BKS95TrakhtenbrotDichotomyAndCollapseCore

/-! ## Section 1: Formula Arity Lifting and Disjunction Algebra -/

/-- Lifts a propositional formula over `m` variables to `m + k` variables without changing any
variable index, preserving both satisfiability and its Polish-prefix body encoding. -/
def liftFormula {m : Nat} (k : Nat) : Formula m → Formula (m + k)
  | .var i => .var ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m k)⟩
  | .falsum => .falsum
  | .conj f g => .conj (liftFormula k f) (liftFormula k g)
  | .neg f => .neg (liftFormula k f)

/-- Evaluating `liftFormula k f` under `a : Assignment (m + k)` agrees with evaluating `f` under
the restricted prefix assignment `fun i : Fin m => a ⟨i.val, ...⟩`. -/
@[simp] theorem eval_liftFormula {m : Nat} (k : Nat) (f : Formula m)
    (a : Assignment (m + k)) :
    (liftFormula k f).eval a =
      f.eval (fun i : Fin m => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m k)⟩) := by
  induction f with
  | var _ => rfl
  | falsum => rfl
  | conj f g ihf ihg => simp [liftFormula, Formula.eval, ihf, ihg]
  | neg f ih => simp [liftFormula, Formula.eval, ih]

/-- `liftFormula k` preserves satisfiability. -/
theorem satisfiable_liftFormula_iff {m : Nat} (k : Nat) (f : Formula m) :
    Satisfiable (liftFormula k f) ↔ Satisfiable f := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun i : Fin m => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m k)⟩, ?_⟩
    simpa [eval_liftFormula] using ha
  · rintro ⟨a, ha⟩
    refine ⟨fun i : Fin (m + k) => if h : i.val < m then a ⟨i.val, h⟩ else false, ?_⟩
    rw [eval_liftFormula]
    have hfun : (fun i : Fin m => if h : i.val < m then a ⟨i.val, h⟩ else false) = a := by
      funext i; simp [i.isLt]
    simpa [hfun] using ha

/-- `liftFormula k` preserves `FiniteSearch.sat`. -/
@[simp] theorem sat_liftFormula {m : Nat} (k : Nat) (f : Formula m) :
    sat (liftFormula k f) = sat f := by
  apply Bool.eq_iff_iff.mpr
  simp only [sat_iff_satisfiable, satisfiable_liftFormula_iff]

/-- `liftFormula k` leaves `encodeBody` completely unchanged. -/
@[simp] theorem encodeBody_liftFormula {m : Nat} (k : Nat) (f : Formula m) :
    encodeBody (liftFormula k f) = encodeBody f := by
  induction f with
  | var _ => rfl
  | falsum => rfl
  | conj f g ihf ihg => simp [liftFormula, encodeBody, ihf, ihg]
  | neg f ih => simp [liftFormula, encodeBody, ih]

/-- `encodeFormula (liftFormula k f)` prepends `k` leading `true` bits to `encodeFormula f`. -/
theorem encodeFormula_liftFormula {m : Nat} (k : Nat) (f : Formula m) :
    encodeFormula (liftFormula k f) = List.replicate k true ++ encodeFormula f := by
  simp only [encodeFormula, encodeBody_liftFormula, unary, List.append_assoc]
  rw [← List.append_assoc (List.replicate k true), ← List.replicate_add, Nat.add_comm]

/-- Disjunction `f ∨ g` expressed in the `{falsum, neg, conj}` basis of `Formula m`. -/
def disjFormula {m : Nat} (f g : Formula m) : Formula m :=
  .neg (.conj (.neg f) (.neg g))

/-- Evaluating `disjFormula f g` equals Boolean OR of `f.eval a` and `g.eval a`. -/
@[simp] theorem eval_disjFormula {m : Nat} (f g : Formula m) (a : Assignment m) :
    (disjFormula f g).eval a = (f.eval a || g.eval a) := by
  simp [disjFormula, Formula.eval]

/-- `disjFormula f g` is satisfiable iff `f` is satisfiable or `g` is satisfiable. -/
theorem satisfiable_disjFormula_iff {m : Nat} (f g : Formula m) :
    Satisfiable (disjFormula f g) ↔ Satisfiable f ∨ Satisfiable g := by
  constructor
  · rintro ⟨a, ha⟩
    rw [eval_disjFormula, Bool.or_eq_true] at ha
    rcases ha with hf | hg
    · exact Or.inl ⟨a, hf⟩
    · exact Or.inr ⟨a, hg⟩
  · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
    · exact ⟨a, by simp [ha]⟩
    · exact ⟨a, by simp [ha]⟩

/-- `sat (disjFormula f g) = (sat f || sat g)`. -/
@[simp] theorem sat_disjFormula {m : Nat} (f g : Formula m) :
    sat (disjFormula f g) = (sat f || sat g) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, sat_iff_satisfiable, satisfiable_disjFormula_iff]

/-- Word-level disjunction of two encoded formula bodies. -/
def disjBodyWord (b₁ b₂ : Word) : Word :=
  [false, true, true, false, false, true] ++ b₁ ++ [false, true] ++ b₂

/-- `encodeBody (disjFormula f g)` matches `disjBodyWord (encodeBody f) (encodeBody g)`. -/
@[simp] theorem encodeBody_disjFormula {m : Nat} (f g : Formula m) :
    encodeBody (disjFormula f g) = disjBodyWord (encodeBody f) (encodeBody g) := by
  simp [disjFormula, disjBodyWord, encodeBody, List.append_assoc]

/-- Folded disjunction of a list of `Formula m` formulas (empty list maps to `.falsum`). -/
def disjList {m : Nat} : List (Formula m) → Formula m
  | [] => .falsum
  | f :: fs => disjFormula f (disjList fs)

/-- `sat (disjList fs)` holds iff at least one formula in `fs` is satisfiable. -/
@[simp] theorem sat_disjList {m : Nat} (fs : List (Formula m)) :
    sat (disjList fs) = fs.any sat := by
  induction fs with
  | nil =>
      change sat (.falsum : Formula m) = false
      rw [Bool.eq_false_iff]
      intro h
      rcases (sat_iff_satisfiable (.falsum : Formula m)).mp h with ⟨a, ha⟩
      simp [Formula.eval] at ha
  | cons f fs ih =>
      simp [disjList, ih]

/-- Word-level folded disjunction of a list of encoded formula bodies. -/
def disjBodyList : List Word → Word
  | [] => [false, false]
  | b :: bs => disjBodyWord b (disjBodyList bs)

/-- `encodeBody (disjList fs)` matches `disjBodyList (fs.map encodeBody)`. -/
@[simp] theorem encodeBody_disjList {m : Nat} (fs : List (Formula m)) :
    encodeBody (disjList fs) = disjBodyList (fs.map encodeBody) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [disjList, disjBodyList, ih]

/-! ## Section 2: Polynomial-Time Word-Level Formula Primitives -/

/-- Splits a word `x` into `pairWord [ok] (pairWord (1^n) tail)` where `ok = true` iff
`parseUnary x = some (n, tail)`. -/
def splitUnaryWord (x : Word) : Word :=
  match parseUnary x with
  | none => pairWord [false] (pairWord [] [])
  | some (n, tail) => pairWord [true] (pairWord (List.replicate n true) tail)

/-- `splitUnaryWord` is computable in `CorePolyTimeFn`. -/
theorem core_splitUnaryWord : CorePolyTimeFn splitUnaryWord := by
  -- State: pairWord doneFlag (pairWord rem (pairWord ones tail))
  -- doneFlag = [] while scanning leading trues; [true] once first false is seen.
  let stepFn : Bool → Word → Word → Word := fun _ st _ =>
    let doneFlag := fstWord st
    let r1 := sndWord st
    let rem := fstWord r1
    let r2 := sndWord r1
    let ones := fstWord r2
    let tail := sndWord r2
    if doneFlag.isEmpty then
      match rem with
      | [] => st
      | false :: rs => pairWord [true] (pairWord [] (pairWord ones rs))
      | true :: rs => pairWord [] (pairWord rs (pairWord (true :: ones) tail))
    else st
  have hstep : CorePolyTimeFn (fun p : Word =>
      stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hst : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
    have hdone := core_fst_of hst
    have hr1 := core_snd_of hst
    have hrem := core_fst_of hr1
    have hr2 := core_snd_of hr1
    have hones := core_fst_of hr2
    have htail := core_snd_of hr2
    have hremTail := core_comp core_tailW hrem
    have hremHead := core_comp core_headBit hrem
    have hdoneEmpty := core_eq hdone (core_const [])
    have hremEmpty := core_eq hrem (core_const [])
    have hheadTrue := core_eq hremHead (core_const [true])
    have hbrFalse := core_pair (core_const [true])
      (core_pair (core_const []) (core_pair hones hremTail))
    have hbrTrue := core_pair (core_const [])
      (core_pair hremTail (core_pair (core_consBit_of hones true) htail))
    have hite := core_ite hdoneEmpty (core_ite hremEmpty hst (core_ite hheadTrue hbrTrue hbrFalse)) hst
    refine CorePolyTimeFn.of_eq hite (fun p => ?_)
    dsimp only [stepFn]
    cases hd : fstWord (fstWord (sndWord p)) with
    | nil =>
        simp only [List.isEmpty_nil, beq_self_eq_true, ↓reduceIte]
        cases hr : fstWord (sndWord (fstWord (sndWord p))) with
        | nil => simp
        | cons b rs => cases b <;> simp
    | cons _ _ => simp
  have hinit : CorePolyTimeFn (fun x : Word =>
      pairWord [] (pairWord x (pairWord [] []))) :=
    core_pair (core_const []) (core_pair core_id (core_pair (core_const []) (core_const [])))
  have hloop : CorePolyTimeFn (fun x : Word =>
      x.foldl (fun st b => stepFn b st x) (pairWord [] (pairWord x (pairWord [] [])))) := by
    refine core_loopBits_bounded core_id hinit hstep
      (fun x st => ∃ doneF rem ones tail,
        st = pairWord doneF (pairWord rem (pairWord ones tail)) ∧
        doneF.length ≤ 1 ∧ rem.length + ones.length + tail.length ≤ x.length)
      16 1
      (fun x => ⟨[], x, [], [], rfl, by simp, by simp⟩)
      (fun x _ st ⟨doneF, rem, ones, tail, hst, hd, hsum⟩ => by
        subst hst
        refine ⟨?_, ?_⟩
        · simp only [pairWord_length, Nat.pow_one]; omega
        · dsimp only [stepFn]
          simp only [fstWord_pairWord, sndWord_pairWord]
          cases doneF with
          | nil =>
              simp only [List.isEmpty_nil, ↓reduceIte]
              cases rem with
              | nil => exact ⟨[], [], ones, tail, rfl, by simp, by simp at hsum ⊢; omega⟩
              | cons b rs =>
                  cases b with
                  | false => exact ⟨[true], [], ones, rs, rfl, by simp, by simp at hsum ⊢; omega⟩
                  | true => exact ⟨[], rs, true :: ones, tail, rfl, by simp, by simp at hsum ⊢; omega⟩
          | cons d ds =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
              exact ⟨d :: ds, rem, ones, tail, rfl, hd, hsum⟩)
  have hfin :=
    core_ite (core_eq (core_fst_of hloop) (core_const [true]))
      (core_pair (core_const [true]) (core_snd_of (core_snd_of hloop)))
      (core_const (pairWord [false] (pairWord [] [])))
  refine CorePolyTimeFn.of_eq hfin (fun x => ?_)
  have hdone_stay : ∀ (ks : List Bool) (rem ones tail : Word),
      ks.foldl (fun st b => stepFn b st x) (pairWord [true] (pairWord rem (pairWord ones tail))) =
        pairWord [true] (pairWord rem (pairWord ones tail)) := by
    intro ks
    induction ks with
    | nil => intros; rfl
    | cons kb rest ih =>
        intro rem ones tail
        simp only [List.foldl_cons]
        have hs : stepFn kb (pairWord [true] (pairWord rem (pairWord ones tail))) x =
            pairWord [true] (pairWord rem (pairWord ones tail)) := by simp [stepFn]
        rw [hs, ih]
  have hspec : ∀ (rem ks : List Bool) (k : Nat) (tail : Word),
      rem.length ≤ ks.length →
      let res := ks.foldl (fun st b => stepFn b st x)
        (pairWord [] (pairWord rem (pairWord (List.replicate k true) tail)))
      match parseUnary rem with
      | none => fstWord res = []
      | some (n, r) => res = pairWord [true] (pairWord [] (pairWord (List.replicate (k + n) true) r)) := by
    intro rem
    induction rem with
    | nil =>
        intro ks k tail _
        have hstay : ∀ (ls : List Bool),
            ls.foldl (fun st b => stepFn b st x)
              (pairWord [] (pairWord [] (pairWord (List.replicate k true) tail))) =
            pairWord [] (pairWord [] (pairWord (List.replicate k true) tail)) := by
          intro ls
          induction ls with
          | nil => rfl
          | cons lb ls ih =>
              simp only [List.foldl_cons]
              have hs : stepFn lb (pairWord [] (pairWord [] (pairWord (List.replicate k true) tail))) x =
                  pairWord [] (pairWord [] (pairWord (List.replicate k true) tail)) := by simp [stepFn]
              rw [hs, ih]
        simp [parseUnary, hstay]
    | cons b rs ih =>
        intro ks k tail hle
        cases ks with
        | nil => simp at hle
        | cons kb ks =>
            simp only [List.foldl_cons]
            cases b with
            | false =>
                have hs : stepFn kb (pairWord [] (pairWord (false :: rs)
                    (pairWord (List.replicate k true) tail))) x =
                    pairWord [true] (pairWord [] (pairWord (List.replicate k true) rs)) := by
                  simp [stepFn]
                rw [hs, hdone_stay]
                simp [parseUnary]
            | true =>
                have hs : stepFn kb (pairWord [] (pairWord (true :: rs)
                    (pairWord (List.replicate k true) tail))) x =
                    pairWord [] (pairWord rs (pairWord (List.replicate (k + 1) true) tail)) := by
                  simp [stepFn, List.replicate_succ]
                rw [hs]
                have hrec := ih ks (k + 1) tail (by simp at hle; omega)
                cases hp : parseUnary rs with
                | none =>
                    simp only [parseUnary, hp, Option.map_none] at hrec ⊢
                    exact hrec
                | some p =>
                    rcases p with ⟨n, r⟩
                    simp only [parseUnary, hp, Option.map_some] at hrec ⊢
                    rw [show k + (n + 1) = k + 1 + n by omega]
                    exact hrec
  have h0 := hspec x x 0 [] (Nat.le_refl _)
  cases hp : parseUnary x with
  | none =>
      have hfst : fstWord (x.foldl (fun st b => stepFn b st x)
          (pairWord [] (pairWord x (pairWord [] [])))) = [] := by
        simpa [hp] using h0
      simp [splitUnaryWord, hp, hfst]
  | some p =>
      rcases p with ⟨n, r⟩
      have hres : x.foldl (fun st b => stepFn b st x)
          (pairWord [] (pairWord x (pairWord [] []))) =
          pairWord [true] (pairWord [] (pairWord (List.replicate n true) r)) := by
        simpa [hp] using h0
      simp [splitUnaryWord, hp, hres]

/-- Single-pass body scanner state step used to validate `decodeBody` in polynomial time.
Encodes `(mode, ok, rem, need, varCap)` where `mode = []` is token mode, `mode = [true]` is
variable-index unary countdown mode, `ok = [true]` iff no syntax error occurred, `need` counts
outstanding subformulas in unary, and `varCap` bounds variable indices below `n`. -/
def validBodyStep (nUnary : Word) (st : Word) : Word :=
  let mode := fstWord st
  let r1 := sndWord st
  let ok := fstWord r1
  let r2 := sndWord r1
  let rem := fstWord r2
  let r3 := sndWord r2
  let need := fstWord r3
  let varCap := sndWord r3
  let failSt := pairWord [] (pairWord [] (pairWord [] (pairWord [] [])))
  if ok.isEmpty then failSt
  else if mode.isEmpty then
    match rem with
    | [] => st
    | false :: false :: rs =>
        match need with
        | [] => failSt
        | _ :: ns => pairWord [] (pairWord [true] (pairWord rs (pairWord ns varCap)))
    | false :: true :: rs =>
        match need with
        | [] => failSt
        | _ :: _ => pairWord [] (pairWord [true] (pairWord rs (pairWord need varCap)))
    | true :: false :: rs =>
        match need with
        | [] => failSt
        | _ :: _ => pairWord [] (pairWord [true] (pairWord rs (pairWord (true :: need) varCap)))
    | true :: true :: true :: rs =>
        match need with
        | [] => failSt
        | _ :: ns => pairWord [true] (pairWord [true] (pairWord rs (pairWord ns nUnary)))
    | _ => failSt
  else
    match rem with
    | true :: rs =>
        match varCap with
        | [] => failSt
        | _ :: cs => pairWord [true] (pairWord [true] (pairWord rs (pairWord need cs)))
    | false :: rs =>
        match varCap with
        | [] => failSt
        | _ :: _ => pairWord [] (pairWord [true] (pairWord rs (pairWord need [])))
    | [] => failSt

/-- `validBodyStep` satisfies the single-step structural invariant keeping `need.length + rem.length`
non-increasing and `varCap.length ≤ nUnary.length`. -/
private theorem validBodyStep_inv (nUnary : Word) (mode ok rem need varCap : Word)
    (hmode : mode.length ≤ 1) (hok : ok.length ≤ 1) (hcap : varCap.length ≤ nUnary.length) :
    ∃ mode' ok' rem' need' varCap',
      validBodyStep nUnary (pairWord mode (pairWord ok (pairWord rem (pairWord need varCap)))) =
        pairWord mode' (pairWord ok' (pairWord rem' (pairWord need' varCap'))) ∧
      mode'.length ≤ 1 ∧ ok'.length ≤ 1 ∧
      rem'.length ≤ rem.length ∧
      rem'.length + need'.length ≤ rem.length + need.length ∧
      varCap'.length ≤ nUnary.length := by
  unfold validBodyStep
  simp only [fstWord_pairWord, sndWord_pairWord]
  cases ok with
  | nil =>
      exact ⟨[], [], [], [], [], rfl, by simp, by simp, by simp, by simp, by simp⟩
  | cons o os =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      cases mode with
      | nil =>
          simp only [List.isEmpty_nil, ↓reduceIte]
          match rem with
          | [] =>
              exact ⟨[], o :: os, [], need, varCap, rfl, by simp, hok,
                Nat.le_refl _, Nat.le_refl _, hcap⟩
          | [false] | [true] | [true, true] | true :: true :: false :: _ =>
              exact ⟨[], [], [], [], [], rfl, by simp, by simp, by simp, by simp, by simp⟩
          | false :: false :: rs =>
              cases need with
              | nil => exact ⟨[], [], [], [], [], rfl, by simp, by simp, by simp, by simp, by simp⟩
              | cons _ ns =>
                  exact ⟨[], [true], rs, ns, varCap, rfl, by simp, by simp, by simp; omega,
                    by simp; omega, hcap⟩
          | false :: true :: rs =>
              cases need with
              | nil => exact ⟨[], [], [], [], [], rfl, by simp, by simp, by simp, by simp, by simp⟩
              | cons b ns =>
                  exact ⟨[], [true], rs, b :: ns, varCap, rfl, by simp, by simp, by simp; omega,
                    by simp; omega, hcap⟩
          | true :: false :: rs =>
              cases need with
              | nil => exact ⟨[], [], [], [], [], rfl, by simp, by simp, by simp, by simp, by simp⟩
              | cons b ns =>
                  exact ⟨[], [true], rs, true :: b :: ns, varCap, rfl, by simp, by simp,
                    by simp; omega, by simp; omega, hcap⟩
          | true :: true :: true :: rs =>
              cases need with
              | nil => exact ⟨[], [], [], [], [], rfl, by simp, by simp, by simp, by simp, by simp⟩
              | cons _ ns =>
                  exact ⟨[true], [true], rs, ns, nUnary, rfl, by simp, by simp, by simp; omega,
                    by simp; omega, Nat.le_refl _⟩
      | cons m ms =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          cases rem with
          | nil => exact ⟨[], [], [], [], [], rfl, by simp, by simp, by simp, by simp, by simp⟩
          | cons b rs =>
              cases b with
              | true =>
                  cases varCap with
                  | nil => exact ⟨[], [], [], [], [], rfl, by simp, by simp, by simp, by simp, by simp⟩
                  | cons _ cs =>
                      exact ⟨[true], [true], rs, need, cs, rfl, by simp, by simp, by simp,
                        by simp, by simp at hcap; omega⟩
              | false =>
                  cases varCap with
                  | nil => exact ⟨[], [], [], [], [], rfl, by simp, by simp, by simp, by simp, by simp⟩
                  | cons _ _ =>
                      exact ⟨[], [true], rs, need, [], rfl, by simp, by simp, by simp,
                        by simp, by simp⟩

/-- Running `validBodyStep` for `k` steps (via `List.foldl` over `List.replicate k false`). -/
def validBodyRun (nUnary : Word) (k : Nat) (st : Word) : Word :=
  (List.replicate k false).foldl (fun s _ => validBodyStep nUnary s) st

/-- Fixed-point stability of `validBodyRun` on the failure state. -/
private theorem validBodyRun_fail (nUnary : Word) (k : Nat) :
    validBodyRun nUnary k (pairWord [] (pairWord [] (pairWord [] (pairWord [] [])))) =
      pairWord [] (pairWord [] (pairWord [] (pairWord [] []))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      unfold validBodyRun at ih ⊢
      rw [List.replicate_succ, List.foldl_cons]
      have hs : validBodyStep nUnary (pairWord [] (pairWord [] (pairWord [] (pairWord [] [])))) =
          pairWord [] (pairWord [] (pairWord [] (pairWord [] []))) := by simp [validBodyStep]
      rw [hs, ih]

/-- Fixed-point stability of `validBodyRun` once `rem = []`, `mode = []`, `ok = [true]`. -/
private theorem validBodyRun_done (nUnary : Word) (k : Nat) (need varCap : Word) :
    validBodyRun nUnary k (pairWord [] (pairWord [true] (pairWord [] (pairWord need varCap)))) =
      pairWord [] (pairWord [true] (pairWord [] (pairWord need varCap))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      unfold validBodyRun at ih ⊢
      rw [List.replicate_succ, List.foldl_cons]
      have hs : validBodyStep nUnary
          (pairWord [] (pairWord [true] (pairWord [] (pairWord need varCap)))) =
          pairWord [] (pairWord [true] (pairWord [] (pairWord need varCap))) := by
        simp [validBodyStep]
      rw [hs, ih]

/-- `validBodyRun` additive splitting lemma. -/
private theorem validBodyRun_add (nUnary : Word) (a b : Nat) (st : Word) :
    validBodyRun nUnary (a + b) st = validBodyRun nUnary b (validBodyRun nUnary a st) := by
  unfold validBodyRun
  rw [List.replicate_add, List.foldl_append]

/-- Single-step unfolding of `validBodyRun`. -/
private theorem validBodyRun_succ (nUnary : Word) (k : Nat) (st : Word) :
    validBodyRun nUnary (k + 1) st = validBodyRun nUnary k (validBodyStep nUnary st) := by
  unfold validBodyRun
  rw [List.replicate_succ, List.foldl_cons]

/-- In variable-index countdown mode, `validBodyRun (List.replicate n true)` consumes `unary i`
and returns to token mode iff `i < n`. -/
private theorem validBodyRun_unary_var {n i : Nat} (hi : i < n) (rest need : Word) :
    ∀ k : Nat, i + 1 ≤ k →
      validBodyRun (List.replicate n true) k
        (pairWord [true] (pairWord [true] (pairWord (unary i ++ rest)
          (pairWord need (List.replicate n true))))) =
      validBodyRun (List.replicate n true) (k - (i + 1))
        (pairWord [] (pairWord [true] (pairWord rest (pairWord need [])))) := by
  have hgen : ∀ (i c : Nat), i < c → ∀ (k : Nat), i + 1 ≤ k →
      validBodyRun (List.replicate n true) k
        (pairWord [true] (pairWord [true] (pairWord (unary i ++ rest)
          (pairWord need (List.replicate c true))))) =
      validBodyRun (List.replicate n true) (k - (i + 1))
        (pairWord [] (pairWord [true] (pairWord rest (pairWord need [])))) := by
    intro i
    induction i with
    | zero =>
        intro c hc k hk
        cases c with
        | zero => omega
        | succ c =>
            cases k with
            | zero => omega
            | succ k =>
                rw [validBodyRun_succ]
                simp only [unary, List.replicate_zero, List.nil_append, List.singleton_append,
                  List.replicate_succ, validBodyStep, fstWord_pairWord, sndWord_pairWord,
                  List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
                have hsub : k + 1 - (0 + 1) = k := by omega
                rw [hsub]
    | succ i ih =>
        intro c hc k hk
        cases c with
        | zero => omega
        | succ c =>
            cases k with
            | zero => omega
            | succ k =>
                rw [validBodyRun_succ]
                simp only [unary, List.replicate_succ, List.cons_append, validBodyStep,
                  fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
                  ↓reduceIte]
                have hrec := ih c (by omega) k (by omega)
                rw [show k + 1 - (i + 1 + 1) = k - (i + 1) by omega]
                exact hrec
  exact hgen i n hi

/-- Completeness of `validBodyRun` on `encodeBody f`. -/
private theorem validBodyRun_encodeBody_complete {n : Nat} (f : Formula n) :
    ∀ (rest need varCap : Word) (k : Nat), (encodeBody f).length ≤ k →
      ∃ k' varCap', k - (encodeBody f).length ≤ k' ∧ k' ≤ k ∧
        validBodyRun (List.replicate n true) k
          (pairWord [] (pairWord [true] (pairWord (encodeBody f ++ rest)
            (pairWord (true :: need) varCap)))) =
        validBodyRun (List.replicate n true) k'
          (pairWord [] (pairWord [true] (pairWord rest (pairWord need varCap')))) := by
  induction f with
  | falsum =>
      intro rest need varCap k hk
      cases k with
      | zero => simp [encodeBody] at hk
      | succ k =>
          refine ⟨k, varCap, by simp [encodeBody], by omega, ?_⟩
          rw [validBodyRun_succ]
          simp [encodeBody, validBodyStep]
  | neg g ih =>
      intro rest need varCap k hk
      cases k with
      | zero => simp [encodeBody] at hk
      | succ k =>
          have hk' : (encodeBody g).length ≤ k := by simp [encodeBody] at hk; omega
          rw [validBodyRun_succ]
          simp only [encodeBody, List.cons_append, List.nil_append, validBodyStep,
            fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, List.isEmpty_nil,
            Bool.false_eq_true, ↓reduceIte]
          rcases ih rest need varCap k hk' with ⟨k', vc', hlo, hhi, heq⟩
          refine ⟨k', vc', by simp [encodeBody] at hk ⊢; omega, by omega, heq⟩
  | conj g₁ g₂ ih₁ ih₂ =>
      intro rest need varCap k hk
      cases k with
      | zero => simp [encodeBody] at hk
      | succ k =>
          have hk1 : (encodeBody g₁).length ≤ k := by simp [encodeBody] at hk; omega
          rw [validBodyRun_succ]
          simp only [encodeBody, List.cons_append, List.nil_append, List.append_assoc,
            validBodyStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte]
          rcases ih₁ (encodeBody g₂ ++ rest) (true :: need) varCap k hk1 with
            ⟨k1, vc1, hlo1, hhi1, heq1⟩
          have hk2 : (encodeBody g₂).length ≤ k1 := by simp [encodeBody] at hk; omega
          rcases ih₂ rest need vc1 k1 hk2 with ⟨k2, vc2, hlo2, hhi2, heq2⟩
          refine ⟨k2, vc2, by simp [encodeBody] at hk ⊢; omega, by omega, heq1.trans heq2⟩
  | var i =>
      intro rest need varCap k hk
      cases k with
      | zero => simp [encodeBody] at hk
      | succ k =>
          have hki : i.val + 1 ≤ k := by simp [encodeBody, unary] at hk; omega
          rw [validBodyRun_succ]
          simp only [encodeBody, List.cons_append, List.nil_append,
            validBodyStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte]
          rw [validBodyRun_unary_var i.isLt rest need k hki]
          refine ⟨k - (i.val + 1), [], by simp [encodeBody, unary] at hk ⊢; omega, by omega, rfl⟩

/-- Soundness helper for variable-index countdown mode: if `validBodyRun` starting in mode `[true]`
eventually reaches an accepting terminal state `(mode = [], ok = [true], rem = [], need = [])`,
then `rem = unary i ++ rest` with `i < varCap.length` and the remainder continues to accept. -/
private theorem validBodyRun_unary_sound {n : Nat} :
    ∀ (k : Nat) (rem need varCap : Word),
      (let res := validBodyRun (List.replicate n true) k
          (pairWord [true] (pairWord [true] (pairWord rem (pairWord need varCap))))
       fstWord res = [] ∧ fstWord (sndWord res) = [true] ∧
       fstWord (sndWord (sndWord res)) = [] ∧ fstWord (sndWord (sndWord (sndWord res))) = []) →
      ∃ (i : Nat) (rest : Word) (k' : Nat),
        i < varCap.length ∧ rem = unary i ++ rest ∧ k' < k ∧
        (let res := validBodyRun (List.replicate n true) k'
            (pairWord [] (pairWord [true] (pairWord rest (pairWord need []))))
         fstWord res = [] ∧ fstWord (sndWord res) = [true] ∧
         fstWord (sndWord (sndWord res)) = [] ∧ fstWord (sndWord (sndWord (sndWord res))) = []) := by
  intro k
  induction k with
  | zero =>
      intro rem need varCap h
      simp [validBodyRun] at h
  | succ k ih =>
      intro rem need varCap h
      rw [validBodyRun_succ] at h
      cases rem with
      | nil =>
          simp [validBodyStep, validBodyRun_fail] at h
      | cons b rs =>
          cases b with
          | false =>
              cases varCap with
              | nil => simp [validBodyStep, validBodyRun_fail] at h
              | cons _ _ =>
                  simp only [validBodyStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                    Bool.false_eq_true, ↓reduceIte] at h
                  exact ⟨0, rs, k, Nat.succ_pos _, rfl, Nat.lt_succ_self k, h⟩
          | true =>
              cases varCap with
              | nil => simp [validBodyStep, validBodyRun_fail] at h
              | cons _ cs =>
                  simp only [validBodyStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                    Bool.false_eq_true, ↓reduceIte] at h
                  rcases ih rs need cs h with ⟨i, rest, k', hi, hrem, hk', hacc⟩
                  refine ⟨i + 1, rest, k', Nat.succ_lt_succ hi, ?_, Nat.lt_trans hk' (Nat.lt_succ_self k), hacc⟩
                  rw [hrem]; simp [unary, List.replicate_succ]

/-- Soundness of `validBodyRun` in token mode: if `validBodyRun` reaches an accepting terminal
state starting from `need` of length `m`, then `rem` parses as a sequence of `m` valid `Formula n`
bodies concatenated together. -/
private theorem validBodyRun_sound {n : Nat} :
    ∀ (k : Nat) (rem need varCap : Word),
      (let res := validBodyRun (List.replicate n true) k
          (pairWord [] (pairWord [true] (pairWord rem (pairWord need varCap))))
       fstWord res = [] ∧ fstWord (sndWord res) = [true] ∧
       fstWord (sndWord (sndWord res)) = [] ∧ fstWord (sndWord (sndWord (sndWord res))) = []) →
      ∃ fs : List (Formula n), fs.length = need.length ∧ rem = (fs.map encodeBody).flatten := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
      intro rem need varCap h
      cases k with
      | zero =>
          simp only [validBodyRun, List.replicate_zero, List.foldl_nil, fstWord_pairWord,
            sndWord_pairWord] at h
          rcases h with ⟨_, _, hrem, hneed⟩
          exact ⟨[], by simp [hneed], by simp [hrem]⟩
      | succ k =>
          rw [validBodyRun_succ] at h
          match rem with
          | [] =>
              simp only [validBodyStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte, validBodyRun_done] at h
              exact ⟨[], by simp [h.2.2.2], rfl⟩
          | [false] | [true] | [true, true] | true :: true :: false :: _ =>
              simp [validBodyStep, validBodyRun_fail] at h
          | false :: false :: rs =>
              cases need with
              | nil => simp [validBodyStep, validBodyRun_fail] at h
              | cons _ ns =>
                  simp only [validBodyStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                    List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte] at h
                  rcases ih k (Nat.lt_succ_self k) rs ns varCap h with ⟨fs, hlen, hrs⟩
                  exact ⟨.falsum :: fs, by simp [hlen], by simp [encodeBody, hrs]⟩
          | false :: true :: rs =>
              cases need with
              | nil => simp [validBodyStep, validBodyRun_fail] at h
              | cons b ns =>
                  simp only [validBodyStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                    List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte] at h
                  rcases ih k (Nat.lt_succ_self k) rs (b :: ns) varCap h with ⟨fs, hlen, hrs⟩
                  cases fs with
                  | nil => simp at hlen
                  | cons g gs =>
                      exact ⟨(.neg g) :: gs, by simp at hlen ⊢; omega,
                        by simp [encodeBody, hrs]⟩
          | true :: false :: rs =>
              cases need with
              | nil => simp [validBodyStep, validBodyRun_fail] at h
              | cons b ns =>
                  simp only [validBodyStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                    List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte] at h
                  rcases ih k (Nat.lt_succ_self k) rs (true :: b :: ns) varCap h with ⟨fs, hlen, hrs⟩
                  rcases fs with _ | ⟨g₁, _ | ⟨g₂, gs⟩⟩
                  · simp at hlen
                  · simp at hlen
                  · exact ⟨(.conj g₁ g₂) :: gs, by simp at hlen ⊢; omega,
                      by simp [encodeBody, hrs, List.append_assoc]⟩
          | true :: true :: true :: rs =>
              cases need with
              | nil => simp [validBodyStep, validBodyRun_fail] at h
              | cons _ ns =>
                  simp only [validBodyStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                    List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte] at h
                  rcases validBodyRun_unary_sound k rs ns (List.replicate n true) h with
                    ⟨i, rest, k', hi, hrem, hk', hacc⟩
                  rw [List.length_replicate] at hi
                  rcases ih k' (Nat.lt_trans hk' (Nat.lt_succ_self k)) rest ns [] hacc with
                    ⟨fs, hlen, hrest⟩
                  refine ⟨(.var ⟨i, hi⟩) :: fs, by simp [hlen], ?_⟩
                  rw [hrem, hrest]
                  simp [encodeBody]

/-- Polynomial-time formula validity check returning `true` iff `decodeFormula x` succeeds. -/
def validFormulaWord (x : Word) : Bool :=
  let sp := splitUnaryWord x
  if fstWord sp == [true] then
    let nUnary := fstWord (sndWord sp)
    let body := sndWord (sndWord sp)
    let st0 := pairWord [] (pairWord [true] (pairWord body (pairWord [true] [])))
    let res := validBodyRun nUnary body.length st0
    (fstWord res == []) && (fstWord (sndWord res) == [true]) &&
      (fstWord (sndWord (sndWord res)) == []) &&
      (fstWord (sndWord (sndWord (sndWord res))) == [])
  else false

/-- `validFormulaWord x = true` iff `decodeFormula x` returns `some _`. -/
theorem validFormulaWord_iff (x : Word) :
    validFormulaWord x = true ↔ (decodeFormula x).isSome = true := by
  unfold validFormulaWord splitUnaryWord
  cases hp : parseUnary x with
  | none =>
      simp [decodeFormula, hp]
  | some p =>
      rcases p with ⟨n, body⟩
      simp only [fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, ↓reduceIte,
        Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        rcases validBodyRun_sound body.length body [true] [] ⟨h1, h2, h3, h4⟩ with ⟨fs, hlen, hbody⟩
        rcases fs with _ | ⟨f, _ | ⟨_, _⟩⟩
        · simp at hlen
        · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
            List.append_nil] at hbody
          have hx : x = encodeFormula f := by
            rw [parseUnary_sound hp, hbody]; rfl
          rw [hx, decodeFormula_encodeFormula]; rfl
        · simp at hlen
      · intro hsome
        cases hd : decodeFormula x with
        | none => simp [hd] at hsome
        | some sf =>
            rcases sf with ⟨m, f⟩
            have hx := decodeFormula_sound hd
            have hp2 : parseUnary x = some (m, encodeBody f) := by
              rw [hx, encodeFormula, parseUnary_append]
            rw [hp] at hp2
            injection hp2 with hp2
            rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
            rcases validBodyRun_encodeBody_complete f [] [] [] (encodeBody f).length (Nat.le_refl _) with
              ⟨k', vc', _, _, heq⟩
            rw [List.append_nil] at heq
            rw [heq, validBodyRun_done]
            simp

/-- `validFormulaWord` is computable in `CorePolyTimeFn`. -/
theorem core_validFormulaWord : CorePolyTimeFn (fun x : Word => [validFormulaWord x]) := by
  have hstep : CorePolyTimeFn (fun p : Word =>
      validBodyStep (sndWord (sndWord p)) (fstWord (sndWord p))) := by
    have hst := core_fst_of core_snd
    have hnUnary := core_snd_of core_snd
    have hmode := core_fst_of hst
    have hr1 := core_snd_of hst
    have hok := core_fst_of hr1
    have hr2 := core_snd_of hr1
    have hrem := core_fst_of hr2
    have hr3 := core_snd_of hr2
    have hneed := core_fst_of hr3
    have hcap := core_snd_of hr3
    have hfail := core_const (pairWord [] (pairWord [] (pairWord [] (pairWord [] []))))
    have hrem1 := core_comp core_tailW hrem
    have hrem2 := core_comp core_tailW hrem1
    have hrem3 := core_comp core_tailW hrem2
    have hb0 := core_comp core_headBit hrem
    have hb1 := core_comp core_headBit hrem1
    have hb2 := core_comp core_headBit hrem2
    have hneedTail := core_comp core_tailW hneed
    have hcapTail := core_comp core_tailW hcap
    have hneedEmpty := core_eq hneed (core_const [])
    have hcapEmpty := core_eq hcap (core_const [])
    have hremEmpty := core_eq hrem (core_const [])
    have hrem1Empty := core_eq hrem1 (core_const [])
    have hrem2Empty := core_eq hrem2 (core_const [])
    have htokFF := core_ite hneedEmpty hfail
      (core_pair (core_const []) (core_pair (core_const [true])
        (core_pair hrem2 (core_pair hneedTail hcap))))
    have htokFT := core_ite hneedEmpty hfail
      (core_pair (core_const []) (core_pair (core_const [true])
        (core_pair hrem2 (core_pair hneed hcap))))
    have htokTF := core_ite hneedEmpty hfail
      (core_pair (core_const []) (core_pair (core_const [true])
        (core_pair hrem2 (core_pair (core_consBit_of hneed true) hcap))))
    have htokTTT := core_ite hneedEmpty hfail
      (core_pair (core_const [true]) (core_pair (core_const [true])
        (core_pair hrem3 (core_pair hneedTail hnUnary))))
    have htokMode := core_ite hremEmpty hst
      (core_ite hrem1Empty hfail
        (core_ite (core_eq hb0 (core_const [true]))
          (core_ite (core_eq hb1 (core_const [true]))
            (core_ite hrem2Empty hfail
              (core_ite (core_eq hb2 (core_const [true])) htokTTT hfail))
            htokTF)
          (core_ite (core_eq hb1 (core_const [true])) htokFT htokFF)))
    have hvarTrue := core_ite hcapEmpty hfail
      (core_pair (core_const [true]) (core_pair (core_const [true])
        (core_pair hrem1 (core_pair hneed hcapTail))))
    have hvarFalse := core_ite hcapEmpty hfail
      (core_pair (core_const []) (core_pair (core_const [true])
        (core_pair hrem1 (core_pair hneed (core_const [])))))
    have hvarMode := core_ite hremEmpty hfail
      (core_ite (core_eq hb0 (core_const [true])) hvarTrue hvarFalse)
    have hmain := core_ite (core_eq hok (core_const [])) hfail
      (core_ite (core_eq hmode (core_const [])) htokMode hvarMode)
    refine CorePolyTimeFn.of_eq hmain (fun p => ?_)
    unfold validBodyStep
    dsimp only
    cases hok_c : fstWord (sndWord (fstWord (sndWord p))) with
    | nil => simp
    | cons _ _ =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        cases hmode_c : fstWord (fstWord (sndWord p)) with
        | nil =>
            simp only [List.isEmpty_nil, beq_self_eq_true, ↓reduceIte]
            match hrem_c : fstWord (sndWord (sndWord (fstWord (sndWord p)))) with
            | [] => simp
            | [false] | [true] => simp
            | false :: false :: rs => cases fstWord (sndWord (sndWord (sndWord (fstWord (sndWord p))))) <;> simp
            | false :: true :: rs => cases fstWord (sndWord (sndWord (sndWord (fstWord (sndWord p))))) <;> simp
            | true :: false :: rs => cases fstWord (sndWord (sndWord (sndWord (fstWord (sndWord p))))) <;> simp
            | [true, true] => simp
            | true :: true :: false :: _ => simp
            | true :: true :: true :: rs =>
                cases fstWord (sndWord (sndWord (sndWord (fstWord (sndWord p))))) <;> simp
        | cons _ _ =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            cases hrem_c : fstWord (sndWord (sndWord (fstWord (sndWord p)))) with
            | nil => simp
            | cons b rs =>
                cases b <;>
                  cases sndWord (sndWord (sndWord (sndWord (fstWord (sndWord p))))) <;> simp
  have hrun : CorePolyTimeFn (fun z : Word =>
      let nUnary := fstWord z
      let body := sndWord z
      validBodyRun nUnary body.length
        (pairWord [] (pairWord [true] (pairWord body (pairWord [true] []))))) := by
    have hinit : CorePolyTimeFn (fun z : Word =>
        pairWord [] (pairWord [true] (pairWord (sndWord z) (pairWord [true] [])))) :=
      core_pair (core_const []) (core_pair (core_const [true])
        (core_pair core_snd (core_pair (core_const [true]) (core_const []))))
    have hstepZ : CorePolyTimeFn (fun p : Word =>
        validBodyStep (fstWord (sndWord (sndWord p))) (fstWord (sndWord p))) :=
      CorePolyTimeFn.of_eq (core_comp hstep (core_pair core_fst (core_pair (core_fst_of core_snd)
        (core_fst_of (core_snd_of core_snd))))) (fun p => by simp)
    have hloop : CorePolyTimeFn (fun z : Word =>
        (sndWord z).foldl (fun st _ => validBodyStep (fstWord z) st)
          (pairWord [] (pairWord [true] (pairWord (sndWord z) (pairWord [true] []))))) := by
      refine core_loopBits_bounded core_snd hinit hstepZ
        (fun z st => ∃ mode ok rem need varCap,
          st = pairWord mode (pairWord ok (pairWord rem (pairWord need varCap))) ∧
          mode.length ≤ 1 ∧ ok.length ≤ 1 ∧
          rem.length + need.length ≤ (sndWord z).length + 1 ∧
          varCap.length ≤ (fstWord z).length)
        64 1
        (fun z => ⟨[], [true], sndWord z, [true], [], rfl, by simp, by simp, by simp, by simp⟩)
        (fun z _ st ⟨mode, ok, rem, need, varCap, hst, hm, ho, hrn, hvc⟩ => by
          subst hst
          refine ⟨?_, ?_⟩
          · have hf : (fstWord z).length ≤ z.length := fstWord_length_le z
            have hs : (sndWord z).length ≤ z.length := sndWord_length_le z
            simp only [pairWord_length, Nat.pow_one]; omega
          · rcases validBodyStep_inv (fstWord z) mode ok rem need varCap hm ho hvc with
              ⟨m', o', r', n', v', heq, hm', ho', _, hrn', hvc'⟩
            exact ⟨m', o', r', n', v', heq, hm', ho', Nat.le_trans hrn' hrn, hvc'⟩)
    refine CorePolyTimeFn.of_eq hloop (fun z => ?_)
    have hfold_eq : ∀ (ls : List Bool) (st : Word),
        ls.foldl (fun s _ => validBodyStep (fstWord z) s) st =
        (List.replicate ls.length false).foldl (fun s _ => validBodyStep (fstWord z) s) st := by
      intro ls
      induction ls with
      | nil => intro _; rfl
      | cons _ rest ih => intro st; simp [List.replicate_succ, ih]
    exact hfold_eq (sndWord z) _
  have hsp := core_splitUnaryWord
  have hres := core_comp hrun (core_snd_of hsp)
  have hchk1 := core_eq (core_fst_of hres) (core_const [])
  have hchk2 := core_eq (core_fst_of (core_snd_of hres)) (core_const [true])
  have hchk3 := core_eq (core_fst_of (core_snd_of (core_snd_of hres))) (core_const [])
  have hchk4 := core_eq (core_fst_of (core_snd_of (core_snd_of (core_snd_of hres)))) (core_const [])
  have hall := core_ite (core_eq (core_fst_of hsp) (core_const [true]))
    (core_ite hchk1 (core_ite hchk2 (core_ite hchk3 hchk4 (core_const [false]))
      (core_const [false])) (core_const [false]))
    (core_const [false])
  refine CorePolyTimeFn.of_eq hall (fun x => ?_)
  dsimp only [validFormulaWord]
  cases (fstWord (splitUnaryWord x) == [true]) <;>
    cases (fstWord (validBodyRun (fstWord (sndWord (splitUnaryWord x)))
      (sndWord (sndWord (splitUnaryWord x))).length
      (pairWord [] (pairWord [true]
        (pairWord (sndWord (sndWord (splitUnaryWord x))) (pairWord [true] []))))) == []) <;>
    cases (fstWord (sndWord (validBodyRun (fstWord (sndWord (splitUnaryWord x)))
      (sndWord (sndWord (splitUnaryWord x))).length
      (pairWord [] (pairWord [true]
        (pairWord (sndWord (sndWord (splitUnaryWord x))) (pairWord [true] [])))))) == [true]) <;>
    cases (fstWord (sndWord (sndWord (validBodyRun (fstWord (sndWord (splitUnaryWord x)))
      (sndWord (sndWord (splitUnaryWord x))).length
      (pairWord [] (pairWord [true]
        (pairWord (sndWord (sndWord (splitUnaryWord x))) (pairWord [true] []))))))) == []) <;>
    cases (fstWord (sndWord (sndWord (sndWord (validBodyRun (fstWord (sndWord (splitUnaryWord x)))
      (sndWord (sndWord (splitUnaryWord x))).length
      (pairWord [] (pairWord [true]
        (pairWord (sndWord (sndWord (splitUnaryWord x))) (pairWord [true] [])))))))) == []) <;>
    simp

/-- Single-step transition of the polynomial-time variable-0 body restriction automaton.
State is `pairWord mode (pairWord rem revOut)`:
- `mode = []`: token dispatch on `rem`;
- `mode = [true]`: copying the decremented unary variable index `unary j` verbatim. -/
def restrictBodyStep (b : Bool) (st : Word) : Word :=
  let mode := fstWord st
  let r1 := sndWord st
  let rem := fstWord r1
  let revOut := sndWord r1
  if mode.isEmpty then
    match rem with
    | [] => st
    | false :: false :: rs => pairWord [] (pairWord rs (false :: false :: revOut))
    | false :: true :: rs => pairWord [] (pairWord rs (true :: false :: revOut))
    | true :: false :: rs => pairWord [] (pairWord rs (false :: true :: revOut))
    | true :: true :: true :: false :: rs =>
        let emit := if b then [false, false, true, false] else [false, false]
        pairWord [] (pairWord rs (emit ++ revOut))
    | true :: true :: true :: true :: rs =>
        pairWord [true] (pairWord rs (true :: true :: true :: revOut))
    | _ => st
  else
    match rem with
    | true :: rs => pairWord [true] (pairWord rs (true :: revOut))
    | false :: rs => pairWord [] (pairWord rs (false :: revOut))
    | [] => st

/-- Runs `restrictBodyStep b` for `k` steps. -/
def restrictBodyRun (b : Bool) (k : Nat) (st : Word) : Word :=
  (List.replicate k false).foldl (fun s _ => restrictBodyStep b s) st

/-- Word-level variable-0 restriction on an encoded formula body. -/
def restrictBodyWord (b : Bool) (body : Word) : Word :=
  (sndWord (sndWord (restrictBodyRun b body.length (pairWord [] (pairWord body []))))).reverse

private theorem restrictBodyRun_succ (b : Bool) (k : Nat) (st : Word) :
    restrictBodyRun b (k + 1) st = restrictBodyRun b k (restrictBodyStep b st) := by
  unfold restrictBodyRun; rw [List.replicate_succ, List.foldl_cons]

private theorem restrictBodyRun_done (b : Bool) (k : Nat) (revOut : Word) :
    restrictBodyRun b k (pairWord [] (pairWord [] revOut)) = pairWord [] (pairWord [] revOut) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [restrictBodyRun_succ]; simpa [restrictBodyStep] using ih

private theorem restrictBodyRun_unary_copy (b : Bool) (j : Nat) (rest revOut : Word) :
    ∀ k : Nat, j + 1 ≤ k →
      restrictBodyRun b k (pairWord [true] (pairWord (unary j ++ rest) revOut)) =
      restrictBodyRun b (k - (j + 1)) (pairWord [] (pairWord rest ((unary j).reverse ++ revOut))) := by
  induction j generalizing revOut with
  | zero =>
      intro k hk
      cases k with
      | zero => omega
      | succ k =>
          rw [restrictBodyRun_succ]
          simp only [unary, List.replicate_zero, List.nil_append, List.singleton_append,
            restrictBodyStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.reverse_cons, List.reverse_nil]
          rw [show k + 1 - (0 + 1) = k by omega]
  | succ j ih =>
      intro k hk
      cases k with
      | zero => omega
      | succ k =>
          rw [restrictBodyRun_succ]
          simp only [unary, List.replicate_succ, List.cons_append, restrictBodyStep,
            fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          have hrec := ih (true :: revOut) k (by omega)
          rw [show k + 1 - (j + 1 + 1) = k - (j + 1) by omega]
          simpa [unary, List.replicate_succ, List.reverse_cons, List.append_assoc] using hrec

private theorem restrictBodyRun_encodeBody {n : Nat} (b : Bool) (f : Formula (n + 1)) :
    ∀ (rest revOut : Word) (k : Nat), (encodeBody f).length ≤ k →
      ∃ k', k - (encodeBody f).length ≤ k' ∧ k' ≤ k ∧
        restrictBodyRun b k (pairWord [] (pairWord (encodeBody f ++ rest) revOut)) =
        restrictBodyRun b k' (pairWord [] (pairWord rest ((encodeBody (f.restrict b)).reverse ++ revOut))) := by
  induction f with
  | falsum =>
      intro rest revOut k hk
      cases k with
      | zero => simp [encodeBody] at hk
      | succ k =>
          refine ⟨k, by simp [encodeBody], by omega, ?_⟩
          rw [restrictBodyRun_succ]
          simp [encodeBody, Formula.restrict, restrictBodyStep]
  | neg g ih =>
      intro rest revOut k hk
      cases k with
      | zero => simp [encodeBody] at hk
      | succ k =>
          have hk' : (encodeBody g).length ≤ k := by simp [encodeBody] at hk; omega
          rw [restrictBodyRun_succ]
          simp only [encodeBody, List.cons_append, List.nil_append, restrictBodyStep,
            fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil, ↓reduceIte]
          rcases ih rest (true :: false :: revOut) k hk' with ⟨k', hlo, hhi, heq⟩
          refine ⟨k', by simp [encodeBody] at hk ⊢; omega, by omega, ?_⟩
          simpa [Formula.restrict, encodeBody, List.reverse_cons, List.append_assoc] using heq
  | conj g₁ g₂ ih₁ ih₂ =>
      intro rest revOut k hk
      cases k with
      | zero => simp [encodeBody] at hk
      | succ k =>
          have hk1 : (encodeBody g₁).length ≤ k := by simp [encodeBody] at hk; omega
          rw [restrictBodyRun_succ]
          simp only [encodeBody, List.cons_append, List.nil_append, List.append_assoc,
            restrictBodyStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil, ↓reduceIte]
          rcases ih₁ (encodeBody g₂ ++ rest) (false :: true :: revOut) k hk1 with ⟨k1, hlo1, hhi1, heq1⟩
          have hk2 : (encodeBody g₂).length ≤ k1 := by simp [encodeBody] at hk; omega
          rcases ih₂ rest ((encodeBody (g₁.restrict b)).reverse ++ false :: true :: revOut) k1 hk2 with
            ⟨k2, hlo2, hhi2, heq2⟩
          refine ⟨k2, by simp [encodeBody] at hk ⊢; omega, by omega, ?_⟩
          rw [heq1, heq2]
          simp [Formula.restrict, encodeBody, List.reverse_append, List.append_assoc]
  | var i =>
      intro rest revOut k
      refine Fin.cases ?_ (fun j => ?_) i
      · intro hk
        cases k with
        | zero => simp [encodeBody, unary] at hk
        | succ k =>
            refine ⟨k, by simp [encodeBody, unary], by omega, ?_⟩
            rw [restrictBodyRun_succ]
            cases b <;> simp [encodeBody, Formula.restrict, unary, restrictBodyStep]
      · intro hk
        cases k with
        | zero => simp [encodeBody, unary] at hk
        | succ k =>
            have hkj : j.val + 1 ≤ k := by
              simp only [encodeBody, Fin.val_succ, List.length_append, List.length_cons,
                List.length_nil, unary_length] at hk
              omega
            rw [restrictBodyRun_succ]
            simp only [encodeBody, Fin.val_succ, unary, List.replicate_succ, List.cons_append,
              List.nil_append, List.append_assoc, restrictBodyStep, fstWord_pairWord,
              sndWord_pairWord, List.isEmpty_nil, ↓reduceIte]
            have hcopy := restrictBodyRun_unary_copy b j.val rest (true :: true :: true :: revOut) k hkj
            simp only [unary, List.append_assoc, List.singleton_append] at hcopy
            rw [hcopy]
            refine ⟨k - (j.val + 1), by simp [encodeBody, unary] at hk ⊢; omega, by omega, ?_⟩
            simp [Formula.restrict, encodeBody, unary, List.reverse_append, List.append_assoc]

/-- Exact correctness of `restrictBodyWord b` on any encoded `Formula (n + 1)` body. -/
@[simp] theorem restrictBodyWord_encodeBody {n : Nat} (b : Bool) (f : Formula (n + 1)) :
    restrictBodyWord b (encodeBody f) = encodeBody (f.restrict b) := by
  unfold restrictBodyWord
  rcases restrictBodyRun_encodeBody b f [] [] (encodeBody f).length (Nat.le_refl _) with
    ⟨k', _, _, heq⟩
  rw [List.append_nil] at heq
  rw [heq, restrictBodyRun_done]
  simp

/-- `restrictBodyWord b` is computable in `CorePolyTimeFn`. -/
theorem core_restrictBodyWord (b : Bool) : CorePolyTimeFn (restrictBodyWord b) := by
  have hstep : CorePolyTimeFn (fun p : Word => restrictBodyStep b (fstWord (sndWord p))) := by
    have hst := core_fst_of core_snd
    have hmode := core_fst_of hst
    have hr1 := core_snd_of hst
    have hrem := core_fst_of hr1
    have hrev := core_snd_of hr1
    have hrem1 := core_comp core_tailW hrem
    have hrem2 := core_comp core_tailW hrem1
    have hrem3 := core_comp core_tailW hrem2
    have hrem4 := core_comp core_tailW hrem3
    have hb0 := core_comp core_headBit hrem
    have hb1 := core_comp core_headBit hrem1
    have hb2 := core_comp core_headBit hrem2
    have hb3 := core_comp core_headBit hrem3
    have hremEmpty := core_eq hrem (core_const [])
    have hrem1Empty := core_eq hrem1 (core_const [])
    have hrem2Empty := core_eq hrem2 (core_const [])
    have hrem3Empty := core_eq hrem3 (core_const [])
    have hbrFF := core_pair (core_const [])
      (core_pair hrem2 (core_consBit_of (core_consBit_of hrev false) false))
    have hbrFT := core_pair (core_const [])
      (core_pair hrem2 (core_consBit_of (core_consBit_of hrev false) true))
    have hbrTF := core_pair (core_const [])
      (core_pair hrem2 (core_consBit_of (core_consBit_of hrev true) false))
    have hbrTTTF := core_pair (core_const [])
      (core_pair hrem4 (core_append (core_const (if b then [false, false, true, false] else [false, false])) hrev))
    have hbrTTTT := core_pair (core_const [true])
      (core_pair hrem4 (core_consBit_of (core_consBit_of (core_consBit_of hrev true) true) true))
    have htok := core_ite hremEmpty hst
      (core_ite hrem1Empty hst
        (core_ite (core_eq hb0 (core_const [true]))
          (core_ite (core_eq hb1 (core_const [true]))
            (core_ite hrem2Empty hst
              (core_ite (core_eq hb2 (core_const [true]))
                (core_ite hrem3Empty hst
                  (core_ite (core_eq hb3 (core_const [true])) hbrTTTT hbrTTTF))
                hst))
            hbrTF)
          (core_ite (core_eq hb1 (core_const [true])) hbrFT hbrFF)))
    have hcopy := core_ite hremEmpty hst
      (core_ite (core_eq hb0 (core_const [true]))
        (core_pair (core_const [true]) (core_pair hrem1 (core_consBit_of hrev true)))
        (core_pair (core_const []) (core_pair hrem1 (core_consBit_of hrev false))))
    have hmain := core_ite (core_eq hmode (core_const [])) htok hcopy
    refine CorePolyTimeFn.of_eq hmain (fun p => ?_)
    unfold restrictBodyStep
    dsimp only
    cases fstWord (fstWord (sndWord p)) with
    | nil =>
        simp only [List.isEmpty_nil, beq_self_eq_true, ↓reduceIte]
        match fstWord (sndWord (fstWord (sndWord p))) with
        | [] | [false] | [true] | [true, true] | [true, true, true]
        | true :: true :: false :: _ => simp
        | false :: false :: _ => simp
        | false :: true :: _ => simp
        | true :: false :: _ => simp
        | true :: true :: true :: false :: _ => simp
        | true :: true :: true :: true :: _ => simp
    | cons _ _ =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        cases fstWord (sndWord (fstWord (sndWord p))) with
        | nil => simp
        | cons x _ => cases x <;> simp
  have hinit : CorePolyTimeFn (fun body : Word => pairWord [] (pairWord body [])) :=
    core_pair (core_const []) (core_pair core_id (core_const []))
  have hloop : CorePolyTimeFn (fun body : Word =>
      body.foldl (fun st _ => restrictBodyStep b st) (pairWord [] (pairWord body []))) := by
    refine core_loopBits_bounded core_id hinit hstep
      (fun body st => ∃ mode rem revOut,
        st = pairWord mode (pairWord rem revOut) ∧
        mode.length ≤ 1 ∧ rem.length + revOut.length ≤ body.length)
      16 1
      (fun body => ⟨[], body, [], rfl, by simp, by simp⟩)
      (fun body _ st ⟨mode, rem, revOut, hst, hm, hsum⟩ => by
        subst hst
        refine ⟨?_, ?_⟩
        · simp only [pairWord_length, Nat.pow_one]; omega
        · unfold restrictBodyStep
          simp only [fstWord_pairWord, sndWord_pairWord]
          cases mode with
          | nil =>
              simp only [List.isEmpty_nil, ↓reduceIte]
              match rem with
              | [] | [false] | [true] | [true, true] | [true, true, true]
              | true :: true :: false :: _ => exact ⟨[], _, revOut, rfl, by simp, hsum⟩
              | false :: false :: rs =>
                  exact ⟨[], rs, false :: false :: revOut, rfl, by simp, by simp at hsum ⊢; omega⟩
              | false :: true :: rs =>
                  exact ⟨[], rs, true :: false :: revOut, rfl, by simp, by simp at hsum ⊢; omega⟩
              | true :: false :: rs =>
                  exact ⟨[], rs, false :: true :: revOut, rfl, by simp, by simp at hsum ⊢; omega⟩
              | true :: true :: true :: false :: rs =>
                  exact ⟨[], rs, (if b then [false, false, true, false] else [false, false]) ++ revOut,
                    rfl, by simp, by cases b <;> simp at hsum ⊢ <;> omega⟩
              | true :: true :: true :: true :: rs =>
                  exact ⟨[true], rs, true :: true :: true :: revOut, rfl, by simp,
                    by simp at hsum ⊢; omega⟩
          | cons m ms =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
              cases rem with
              | nil => exact ⟨m :: ms, [], revOut, rfl, hm, hsum⟩
              | cons c rs =>
                  cases c with
                  | true => exact ⟨[true], rs, true :: revOut, rfl, by simp, by simp at hsum ⊢; omega⟩
                  | false => exact ⟨[], rs, false :: revOut, rfl, by simp, by simp at hsum ⊢; omega⟩)
  have hrev := core_comp core_reverse (core_snd_of (core_snd_of hloop))
  refine CorePolyTimeFn.of_eq hrev (fun body => ?_)
  have hfold_eq : ∀ (ls : List Bool) (st : Word),
      ls.foldl (fun s _ => restrictBodyStep b s) st =
      (List.replicate ls.length false).foldl (fun s _ => restrictBodyStep b s) st := by
    intro ls
    induction ls with
    | nil => intro _; rfl
    | cons _ rest ih => intro st; simp [List.replicate_succ, ih]
  unfold restrictBodyWord restrictBodyRun
  rw [← hfold_eq body]

/-- Single-step RPN reversal pass for zero-variable formula bodies: extracts 2-bit tokens into
reversed order (`pairWord rem revToks`, storing each 2-bit token `(a, b)` as `a :: b :: revToks`). -/
def revToks0Step (st : Word) : Word :=
  let rem := fstWord st
  let rev := sndWord st
  match rem with
  | a :: b :: rs => pairWord rs (a :: b :: rev)
  | _ => st

/-- Runs `revToks0Step` for `k` steps. -/
def revToks0Run (k : Nat) (st : Word) : Word :=
  (List.replicate k false).foldl (fun s _ => revToks0Step s) st

/-- Single-step RPN stack evaluator on reversed 2-bit tokens of a zero-variable formula body. -/
def evalRpn0Step (st : Word) : Word :=
  let rem := fstWord st
  let stk := sndWord st
  match rem with
  | false :: false :: rs => pairWord rs (false :: stk)
  | false :: true :: rs =>
      match stk with
      | a :: ss => pairWord rs ((!a) :: ss)
      | [] => st
  | true :: false :: rs =>
      match stk with
      | a :: b :: ss => pairWord rs ((a && b) :: ss)
      | _ => st
  | _ => st

/-- Runs `evalRpn0Step` for `k` steps. -/
def evalRpn0Run (k : Nat) (st : Word) : Word :=
  (List.replicate k false).foldl (fun s _ => evalRpn0Step s) st

/-- Polynomial-time word-level evaluator for encoded zero-variable formula bodies. -/
def evalFormula0Word (body : Word) : Bool :=
  let revToks := sndWord (revToks0Run body.length (pairWord body []))
  let stk := sndWord (evalRpn0Run body.length (pairWord revToks []))
  stk.headD false

private theorem revToks0Run_succ (k : Nat) (st : Word) :
    revToks0Run (k + 1) st = revToks0Run k (revToks0Step st) := by
  unfold revToks0Run; rw [List.replicate_succ, List.foldl_cons]

private theorem evalRpn0Run_succ (k : Nat) (st : Word) :
    evalRpn0Run (k + 1) st = evalRpn0Run k (evalRpn0Step st) := by
  unfold evalRpn0Run; rw [List.replicate_succ, List.foldl_cons]

private theorem revToks0Run_done (k : Nat) (rev : Word) :
    revToks0Run k (pairWord [] rev) = pairWord [] rev := by
  induction k with
  | zero => rfl
  | succ k ih => rw [revToks0Run_succ]; simpa [revToks0Step] using ih

private theorem evalRpn0Run_done (k : Nat) (stk : Word) :
    evalRpn0Run k (pairWord [] stk) = pairWord [] stk := by
  induction k with
  | zero => rfl
  | succ k ih => rw [evalRpn0Run_succ]; simpa [evalRpn0Step] using ih

/-- Reversed 2-bit token stream for a `Formula 0`. -/
private def revToks0Spec : Formula 0 → Word
  | .var i => Fin.elim0 i
  | .falsum => [false, false]
  | .neg g => revToks0Spec g ++ [false, true]
  | .conj g₁ g₂ => revToks0Spec g₂ ++ revToks0Spec g₁ ++ [true, false]

private theorem revToks0Spec_length (f : Formula 0) :
    (revToks0Spec f).length = (encodeBody f).length := by
  induction f with
  | var i => exact Fin.elim0 i
  | falsum => rfl
  | neg g ih => simp [revToks0Spec, encodeBody, ih]
  | conj g₁ g₂ ih₁ ih₂ => simp [revToks0Spec, encodeBody, ih₁, ih₂]; omega

private theorem revToks0Run_encodeBody (f : Formula 0) :
    ∀ (rest rev : Word) (k : Nat), (encodeBody f).length ≤ k →
      ∃ k', k - (encodeBody f).length ≤ k' ∧ k' ≤ k ∧
        revToks0Run k (pairWord (encodeBody f ++ rest) rev) =
        revToks0Run k' (pairWord rest (revToks0Spec f ++ rev)) := by
  induction f with
  | var i => exact Fin.elim0 i
  | falsum =>
      intro rest rev k hk
      cases k with
      | zero => simp [encodeBody] at hk
      | succ k =>
          refine ⟨k, by simp [encodeBody], by omega, ?_⟩
          rw [revToks0Run_succ]; simp [encodeBody, revToks0Spec, revToks0Step]
  | neg g ih =>
      intro rest rev k hk
      cases k with
      | zero => simp [encodeBody] at hk
      | succ k =>
          have hk' : (encodeBody g).length ≤ k := by simp [encodeBody] at hk; omega
          rw [revToks0Run_succ]
          simp only [encodeBody, List.cons_append, List.nil_append, revToks0Step,
            fstWord_pairWord, sndWord_pairWord]
          rcases ih rest (false :: true :: rev) k hk' with ⟨k', hlo, hhi, heq⟩
          refine ⟨k', by simp [encodeBody] at hk ⊢; omega, by omega, ?_⟩
          simpa [revToks0Spec, List.append_assoc] using heq
  | conj g₁ g₂ ih₁ ih₂ =>
      intro rest rev k hk
      cases k with
      | zero => simp [encodeBody] at hk
      | succ k =>
          have hk1 : (encodeBody g₁).length ≤ k := by simp [encodeBody] at hk; omega
          rw [revToks0Run_succ]
          simp only [encodeBody, List.cons_append, List.nil_append, List.append_assoc,
            revToks0Step, fstWord_pairWord, sndWord_pairWord]
          rcases ih₁ (encodeBody g₂ ++ rest) (true :: false :: rev) k hk1 with ⟨k1, hlo1, hhi1, heq1⟩
          have hk2 : (encodeBody g₂).length ≤ k1 := by simp [encodeBody] at hk; omega
          rcases ih₂ rest (revToks0Spec g₁ ++ true :: false :: rev) k1 hk2 with ⟨k2, hlo2, hhi2, heq2⟩
          refine ⟨k2, by simp [encodeBody] at hk ⊢; omega, by omega, ?_⟩
          rw [heq1, heq2]
          simp [revToks0Spec, List.append_assoc]

private theorem evalRpn0Run_spec (f : Formula 0) :
    ∀ (rest stk : Word) (k : Nat), (encodeBody f).length ≤ k →
      ∃ k', k - (encodeBody f).length ≤ k' ∧ k' ≤ k ∧
        evalRpn0Run k (pairWord (revToks0Spec f ++ rest) stk) =
        evalRpn0Run k' (pairWord rest (f.eval Fin.elim0 :: stk)) := by
  induction f with
  | var i => exact Fin.elim0 i
  | falsum =>
      intro rest stk k hk
      cases k with
      | zero => simp [encodeBody] at hk
      | succ k =>
          refine ⟨k, by simp [encodeBody], by omega, ?_⟩
          rw [evalRpn0Run_succ]; simp [revToks0Spec, evalRpn0Step, Formula.eval]
  | neg g ih =>
      intro rest stk k hk
      have hkg : (encodeBody g).length ≤ k := by simp [encodeBody] at hk; omega
      simp only [revToks0Spec, List.append_assoc]
      rcases ih ([false, true] ++ rest) stk k hkg with ⟨k1, hlo1, hhi1, heq1⟩
      have hk1 : 1 ≤ k1 := by simp [encodeBody] at hk; omega
      cases k1 with
      | zero => omega
      | succ k1 =>
          refine ⟨k1, by simp [encodeBody] at hk ⊢; omega, by omega, ?_⟩
          rw [heq1, evalRpn0Run_succ]
          simp [evalRpn0Step, Formula.eval]
  | conj g₁ g₂ ih₁ ih₂ =>
      intro rest stk k hk
      have hk2 : (encodeBody g₂).length ≤ k := by simp [encodeBody] at hk; omega
      simp only [revToks0Spec, List.append_assoc]
      rcases ih₂ (revToks0Spec g₁ ++ ([true, false] ++ rest)) stk k hk2 with ⟨k1, hlo1, hhi1, heq1⟩
      have hk1 : (encodeBody g₁).length ≤ k1 := by simp [encodeBody] at hk; omega
      rcases ih₁ ([true, false] ++ rest) (g₂.eval Fin.elim0 :: stk) k1 hk1 with ⟨k2, hlo2, hhi2, heq2⟩
      have hk2_pos : 1 ≤ k2 := by simp [encodeBody] at hk; omega
      cases k2 with
      | zero => omega
      | succ k2 =>
          refine ⟨k2, by simp [encodeBody] at hk ⊢; omega, by omega, ?_⟩
          rw [heq1, heq2, evalRpn0Run_succ]
          simp [evalRpn0Step, Formula.eval]

/-- Exact correctness of `evalFormula0Word` on any encoded zero-variable formula body. -/
@[simp] theorem evalFormula0Word_encodeBody (f : Formula 0) :
    evalFormula0Word (encodeBody f) = f.eval Fin.elim0 := by
  unfold evalFormula0Word
  rcases revToks0Run_encodeBody f [] [] (encodeBody f).length (Nat.le_refl _) with ⟨k1, _, _, h1⟩
  rw [List.append_nil] at h1
  dsimp only
  rw [h1, revToks0Run_done, sndWord_pairWord, List.append_nil]
  rcases evalRpn0Run_spec f [] [] (encodeBody f).length (Nat.le_refl _) with ⟨k2, _, _, h2⟩
  rw [List.append_nil] at h2
  rw [h2, evalRpn0Run_done, sndWord_pairWord]
  rfl

/-- `evalFormula0Word` is computable in `CorePolyTimeFn`. -/
theorem core_evalFormula0Word : CorePolyTimeFn (fun body : Word => [evalFormula0Word body]) := by
  have hrevStep : CorePolyTimeFn (fun p : Word => revToks0Step (fstWord (sndWord p))) := by
    have hst := core_fst_of core_snd
    have hrem := core_fst_of hst
    have hrev := core_snd_of hst
    have hrem1 := core_comp core_tailW hrem
    have hrem2 := core_comp core_tailW hrem1
    have hb0 := core_comp core_headBit hrem
    have hb1 := core_comp core_headBit hrem1
    have hpush := core_ite (core_eq hb0 (core_const [true]))
      (core_ite (core_eq hb1 (core_const [true]))
        (core_pair hrem2 (core_consBit_of (core_consBit_of hrev true) true))
        (core_pair hrem2 (core_consBit_of (core_consBit_of hrev false) true)))
      (core_ite (core_eq hb1 (core_const [true]))
        (core_pair hrem2 (core_consBit_of (core_consBit_of hrev true) false))
        (core_pair hrem2 (core_consBit_of (core_consBit_of hrev false) false)))
    have hmain := core_ite (core_eq hrem (core_const [])) hst
      (core_ite (core_eq hrem1 (core_const [])) hst hpush)
    refine CorePolyTimeFn.of_eq hmain (fun p => ?_)
    unfold revToks0Step
    dsimp only
    match fstWord (fstWord (sndWord p)) with
    | [] | [_] => simp
    | a :: b :: _ => cases a <;> cases b <;> simp
  have hrevLoop : CorePolyTimeFn (fun body : Word =>
      sndWord (revToks0Run body.length (pairWord body []))) := by
    have hl : CorePolyTimeFn (fun body : Word =>
        body.foldl (fun st _ => revToks0Step st) (pairWord body [])) := by
      refine core_loopBits_bounded core_id (core_pair core_id (core_const [])) hrevStep
        (fun body st => ∃ rem rev, st = pairWord rem rev ∧ rem.length + rev.length ≤ body.length)
        8 1
        (fun body => ⟨body, [], rfl, by simp⟩)
        (fun body _ st ⟨rem, rev, hst, h⟩ => by
          subst hst
          refine ⟨?_, ?_⟩
          · simp only [pairWord_length, Nat.pow_one]; omega
          · unfold revToks0Step
            simp only [fstWord_pairWord, sndWord_pairWord]
            match rem with
            | [] | [_] => exact ⟨_, rev, rfl, h⟩
            | a :: b :: rs => exact ⟨rs, a :: b :: rev, rfl, by simp at h ⊢; omega⟩)
    refine CorePolyTimeFn.of_eq (core_snd_of hl) (fun body => ?_)
    have hfold_eq : ∀ (ls : List Bool) (st : Word),
        ls.foldl (fun s _ => revToks0Step s) st =
        (List.replicate ls.length false).foldl (fun s _ => revToks0Step s) st := by
      intro ls; induction ls with
      | nil => intro _; rfl
      | cons _ rest ih => intro st; simp [List.replicate_succ, ih]
    unfold revToks0Run
    rw [← hfold_eq body]
  have hevalStep : CorePolyTimeFn (fun p : Word => evalRpn0Step (fstWord (sndWord p))) := by
    have hst := core_fst_of core_snd
    have hrem := core_fst_of hst
    have hstk := core_snd_of hst
    have hrem1 := core_comp core_tailW hrem
    have hrem2 := core_comp core_tailW hrem1
    have hb0 := core_comp core_headBit hrem
    have hb1 := core_comp core_headBit hrem1
    have hstk1 := core_comp core_tailW hstk
    have hstk2 := core_comp core_tailW hstk1
    have ha := core_comp core_headBit hstk
    have hb := core_comp core_headBit hstk1
    have hbrFF := core_pair hrem2 (core_consBit_of hstk false)
    have hbrFT := core_ite (core_eq hstk (core_const [])) hst
      (core_ite (core_eq ha (core_const [true]))
        (core_pair hrem2 (core_consBit_of hstk1 false))
        (core_pair hrem2 (core_consBit_of hstk1 true)))
    have hbrTF := core_ite (core_eq hstk (core_const [])) hst
      (core_ite (core_eq hstk1 (core_const [])) hst
        (core_ite (core_eq ha (core_const [true]))
          (core_ite (core_eq hb (core_const [true]))
            (core_pair hrem2 (core_consBit_of hstk2 true))
            (core_pair hrem2 (core_consBit_of hstk2 false)))
          (core_pair hrem2 (core_consBit_of hstk2 false))))
    have hmain := core_ite (core_eq hrem (core_const [])) hst
      (core_ite (core_eq hrem1 (core_const [])) hst
        (core_ite (core_eq hb0 (core_const [true]))
          (core_ite (core_eq hb1 (core_const [true])) hst hbrTF)
          (core_ite (core_eq hb1 (core_const [true])) hbrFT hbrFF)))
    refine CorePolyTimeFn.of_eq hmain (fun p => ?_)
    unfold evalRpn0Step
    dsimp only
    match fstWord (fstWord (sndWord p)) with
    | [] | [_] => simp
    | false :: false :: _ => simp
    | false :: true :: _ =>
        cases sndWord (fstWord (sndWord p)) with
        | nil => simp
        | cons a _ => cases a <;> simp
    | true :: false :: _ =>
        match sndWord (fstWord (sndWord p)) with
        | [] | [_] => simp
        | a :: b :: _ => cases a <;> cases b <;> simp
    | true :: true :: _ => simp
  have hevalLoop : CorePolyTimeFn (fun body : Word =>
      sndWord (evalRpn0Run body.length
        (pairWord (sndWord (revToks0Run body.length (pairWord body []))) []))) := by
    have hrevLen : ∀ body : Word, (sndWord (revToks0Run body.length (pairWord body []))).length ≤ body.length := by
      intro body
      have hinv : ∀ (k : Nat) (rem rev : Word),
          rem.length + rev.length ≤ body.length →
          (sndWord (revToks0Run k (pairWord rem rev))).length ≤ body.length := by
        intro k
        induction k with
        | zero => intro rem rev h; simp [revToks0Run]; omega
        | succ k ih =>
            intro rem rev h
            rw [revToks0Run_succ]
            unfold revToks0Step
            simp only [fstWord_pairWord, sndWord_pairWord]
            match rem with
            | [] | [_] => exact ih _ rev h
            | a :: b :: rs => exact ih rs (a :: b :: rev) (by simp at h ⊢; omega)
      exact hinv body.length body [] (by simp)
    have hl : CorePolyTimeFn (fun body : Word =>
        body.foldl (fun st _ => evalRpn0Step st)
          (pairWord (sndWord (revToks0Run body.length (pairWord body []))) [])) := by
      refine core_loopBits_bounded core_id (core_pair hrevLoop (core_const [])) hevalStep
        (fun body st => ∃ rem stk, st = pairWord rem stk ∧ rem.length + stk.length ≤ body.length)
        8 1
        (fun body => ⟨_, [], rfl, by simpa using hrevLen body⟩)
        (fun body _ st ⟨rem, stk, hst, h⟩ => by
          subst hst
          refine ⟨?_, ?_⟩
          · simp only [pairWord_length, Nat.pow_one]; omega
          · unfold evalRpn0Step
            simp only [fstWord_pairWord, sndWord_pairWord]
            match rem with
            | [] => exact ⟨[], stk, rfl, h⟩
            | [c] => cases c <;> exact ⟨_, stk, rfl, h⟩
            | true :: true :: rs => exact ⟨true :: true :: rs, stk, rfl, h⟩
            | false :: false :: rs => exact ⟨rs, false :: stk, rfl, by simp at h ⊢; omega⟩
            | false :: true :: rs =>
                cases stk with
                | nil => exact ⟨false :: true :: rs, [], rfl, h⟩
                | cons a ss => exact ⟨rs, (!a) :: ss, rfl, by simp at h ⊢; omega⟩
            | true :: false :: rs =>
                match stk with
                | [] => exact ⟨true :: false :: rs, [], rfl, h⟩
                | [a] => exact ⟨true :: false :: rs, [a], rfl, h⟩
                | a :: b :: ss => exact ⟨rs, (a && b) :: ss, rfl, by simp at h ⊢; omega⟩)
    refine CorePolyTimeFn.of_eq (core_snd_of hl) (fun body => ?_)
    have hfold_eq : ∀ (ls : List Bool) (st : Word),
        ls.foldl (fun s _ => evalRpn0Step s) st =
        (List.replicate ls.length false).foldl (fun s _ => evalRpn0Step s) st := by
      intro ls; induction ls with
      | nil => intro _; rfl
      | cons _ rest ih => intro st; simp [List.replicate_succ, ih]
    unfold evalRpn0Run
    rw [← hfold_eq body]
  have hhd := core_comp core_headBit hevalLoop
  have hite := core_ite (core_eq hhd (core_const [true])) (core_const [true]) (core_const [false])
  refine CorePolyTimeFn.of_eq hite (fun body => ?_)
  dsimp only [evalFormula0Word]
  cases sndWord (evalRpn0Run body.length
    (pairWord (sndWord (revToks0Run body.length (pairWord body []))) [])) with
  | nil => simp
  | cons a _ => cases a <;> simp

/-! ## Section 3: Omitter Extraction and Frontier-Pruning Self-Reduction -/

/-- Extracts a `d`-bit vector absent from the first `2 ^ d - 1` slots of `g z` (defaulting to
`List.replicate d false` if none is found, which never occurs when `g` outputs `≤ 2 ^ d - 1`
candidates). -/
def omitFromVerbose (d : Nat) (g : Word → Word) (z : Word) : Word :=
  let cands := List.ofFn (fun i : Fin (2 ^ d - 1) => nthTupleWord i.val (g z))
  ((allBitVecs d).find? (fun v => !(cands.any (fun c => c == v)))).getD (List.replicate d false)

/-- `omitFromVerbose d g` always outputs a word of exact bit-length `d`. -/
theorem omitFromVerbose_length (d : Nat) (g : Word → Word) (z : Word) :
    (omitFromVerbose d g z).length = d := by
  unfold omitFromVerbose
  dsimp only
  cases h : (allBitVecs d).find? (fun v =>
      !((List.ofFn (fun i : Fin (2 ^ d - 1) => nthTupleWord i.val (g z))).any (fun c => c == v))) with
  | none => simp
  | some v =>
      have hmem : v ∈ allBitVecs d := List.mem_of_find?_eq_some h
      simpa using (mem_allBitVecs_iff d v).mp hmem

/-- `nthTupleWord idx z` agrees with `(decodeTuple z)[idx]` for every valid index `idx`. -/
private theorem nthTupleWord_eq_decodeTuple_getElem :
    ∀ (idx : Nat) (z : Word) (hidx : idx < (decodeTuple z).length),
      let dec := decodeTuple z
      nthTupleWord idx z = dec[idx]'hidx := by
  intro idx
  induction idx with
  | zero =>
      intro z hidx
      dsimp only
      cases hu : unpairWord z with
      | none =>
          rw [decodeTuple_of_unpair_none hu] at hidx
          simp at hidx
      | some p =>
          rcases p with ⟨w, rest⟩
          simp only [decodeTuple_of_unpair_some hu, List.getElem_cons_zero, nthTupleWord,
            fstWord, hu, Option.getD_some]
  | succ idx ih =>
      intro z hidx
      dsimp only
      cases hu : unpairWord z with
      | none =>
          rw [decodeTuple_of_unpair_none hu] at hidx
          simp at hidx
      | some p =>
          rcases p with ⟨w, rest⟩
          have hidx' : idx < (decodeTuple rest).length := by
            rw [decodeTuple_of_unpair_some hu] at hidx
            simpa using hidx
          simp only [decodeTuple_of_unpair_some hu, List.getElem_cons_succ, nthTupleWord,
            sndWord, hu, Option.getD_some]
          exact ih rest hidx'

/-- Soundness of `omitFromVerbose`: whenever `g` witnesses `VerboseConsistent g d (2 ^ d - 1) A`,
`omitFromVerbose d g` never outputs the true characteristic vector `charVec A xs` on any
pairwise-distinct `d`-tuple `xs`. -/
theorem omitFromVerbose_ne_charVec {d : Nat} {g : Word → Word} {A : Word → Bool}
    (hverb : VerboseConsistent g d (2 ^ d - 1) A) (xs : Fin d → Word) (hdist : PairwiseDistinct xs) :
    omitFromVerbose d g (encodeTuple (List.ofFn xs)) ≠ charVec A xs := by
  set z := encodeTuple (List.ofFn xs)
  rcases hverb xs hdist with ⟨hlen, hmem⟩
  let dec := decodeTuple (g z)
  let cands := List.ofFn (fun i : Fin (2 ^ d - 1) => nthTupleWord i.val (g z))
  let pred : Word → Bool := fun v => !(cands.any (fun c => c == v))
  have hdec_sub : ∀ w ∈ dec, w ∈ cands := by
    intro w hw
    rcases List.mem_iff_getElem.mp hw with ⟨idx, hidx, rfl⟩
    have hidx' : idx < 2 ^ d - 1 := Nat.lt_of_lt_of_le hidx hlen
    have hnth : nthTupleWord idx (g z) = dec[idx]'hidx :=
      nthTupleWord_eq_decodeTuple_getElem idx (g z) hidx
    rw [← hnth]
    exact List.mem_ofFn.mpr ⟨⟨idx, hidx'⟩, rfl⟩
  have hcv_mem : charVec A xs ∈ cands := hdec_sub (charVec A xs) hmem
  have hex_miss : ∃ v ∈ allBitVecs d, pred v = true := by
    by_contra hnone
    push Not at hnone
    have hall : ∀ v ∈ allBitVecs d, v ∈ cands := by
      intro v hv
      have hb := hnone v hv
      have htrue : cands.any (fun c => c == v) = true := by
        cases h1 : cands.any (fun c => c == v) with
        | true => rfl
        | false => exact absurd (by simp [pred, h1]) hb
      rcases List.any_eq_true.mp htrue with ⟨c, hc, heq⟩
      exact (beq_iff_eq.mp heq) ▸ hc
    have hsub : (allBitVecs d).toFinset ⊆ cands.toFinset := by
      intro v hv
      exact List.mem_toFinset.mpr (hall v (List.mem_toFinset.mp hv))
    have hcard_le := Finset.card_le_card hsub
    have hcard_all : (allBitVecs d).toFinset.card = 2 ^ d := by
      rw [List.toFinset_card_of_nodup (allBitVecs_nodup d), allBitVecs_length]
    have hcard_cands : cands.toFinset.card ≤ 2 ^ d - 1 :=
      Nat.le_trans (List.toFinset_card_le cands) (by simp [cands])
    have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega
  have hfind_some : ∃ v, (allBitVecs d).find? pred = some v := by
    rcases hex_miss with ⟨w, hw, hpw⟩
    cases hf : (allBitVecs d).find? pred with
    | none =>
        have hfalse := List.find?_eq_none.mp hf w hw
        exact absurd hpw hfalse
    | some v => exact ⟨v, rfl⟩
  rcases hfind_some with ⟨v, hv⟩
  have hv_prop : pred v = true := List.find?_some hv
  have hv_not_mem : v ∉ cands := by
    intro hvm
    have hany : cands.any (fun c => c == v) = true :=
      List.any_eq_true.mpr ⟨v, hvm, beq_self_eq_true v⟩
    simp [pred, hany] at hv_prop
  unfold omitFromVerbose
  change ((allBitVecs d).find? pred).getD (List.replicate d false) ≠ charVec A xs
  rw [hv, Option.getD_some]
  intro heq
  exact hv_not_mem (heq ▸ hcv_mem)

/-- `omitFromVerbose d g` is computable in `CorePolyTimeFn` whenever `g` is in `CorePolyTimeFn`. -/
theorem core_omitFromVerbose (d : Nat) {g : Word → Word} (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (omitFromVerbose d g) := by
  let inCands (v : Word) (z : Word) : Bool :=
    (List.ofFn (fun i : Fin (2 ^ d - 1) => nthTupleWord i.val (g z))).any (fun c => c == v)
  have hinCands : ∀ v : Word, CorePolyTimeFn (fun z => [inCands v z]) := fun v => by
    have hrec : ∀ k : Nat, CorePolyTimeFn (fun z =>
        [(List.ofFn (fun i : Fin k => nthTupleWord i.val (g z))).any (fun c => c == v)]) := by
      intro k
      induction k with
      | zero =>
          exact CorePolyTimeFn.of_eq (core_const [false]) (fun _ => by simp)
      | succ k ih =>
          have hlast := core_eq (core_comp (core_nthTupleWord k) hg) (core_const v)
          have hite := core_ite ih (core_const [true]) hlast
          refine CorePolyTimeFn.of_eq hite (fun z => ?_)
          have hsnoc : List.ofFn (fun i : Fin (k + 1) => nthTupleWord i.val (g z)) =
              List.ofFn (fun i : Fin k => nthTupleWord i.val (g z)) ++ [nthTupleWord k (g z)] := by
            apply List.ext_getElem (by simp)
            intro i hi1 _
            by_cases hlt : i < k
            · rw [List.getElem_append_left (by simp [hlt])]
              simp only [List.getElem_ofFn]
            · have heq : i = k := by simp at hi1; omega
              subst i
              rw [List.getElem_append_right (by simp)]
              simp only [List.getElem_ofFn, List.length_ofFn, Nat.sub_self, List.getElem_cons_zero]
          rw [hsnoc, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
          cases (List.ofFn (fun i : Fin k => nthTupleWord i.val (g z))).any (fun c => c == v) <;>
            cases (nthTupleWord k (g z) == v) <;> simp
    exact hrec (2 ^ d - 1)
  have hfind : ∀ vs : List Word, CorePolyTimeFn (fun z =>
      (vs.find? (fun v => !(inCands v z))).getD (List.replicate d false)) := by
    intro vs
    induction vs with
    | nil =>
        exact CorePolyTimeFn.of_eq (core_const (List.replicate d false)) (fun _ => rfl)
    | cons v vs ih =>
        have hite := core_ite (hinCands v) ih (core_const v)
        refine CorePolyTimeFn.of_eq hite (fun z => ?_)
        cases h : inCands v z <;> simp [h]
  exact hfind (allBitVecs d)

/-- Converts a `d`-bit vector into a natural number in `0 .. 2 ^ d - 1` (little-endian:
bit `0` has weight `1`, bit `i` has weight `2 ^ i`). -/
def bitVecToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitVecToNat bs

/-- `bitVecToNat v < 2 ^ v.length`. -/
theorem bitVecToNat_lt (v : Word) : bitVecToNat v < 2 ^ v.length := by
  induction v with
  | nil => simp [bitVecToNat]
  | cons b bs ih =>
      simp only [bitVecToNat, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- `bitVecToNat v = 0` iff `v = List.replicate v.length false`. -/
theorem bitVecToNat_eq_zero_iff (v : Word) :
    bitVecToNat v = 0 ↔ v = List.replicate v.length false := by
  induction v with
  | nil => simp [bitVecToNat]
  | cons b bs ih =>
      cases b with
      | true =>
          simp only [bitVecToNat, ↓reduceIte, List.length_cons, List.replicate_succ]
          constructor
          · intro h; omega
          · intro h; injection h with hb; cases hb
      | false =>
          simp only [bitVecToNat, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
            List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
          constructor
          · intro h; exact ih.mp (by omega)
          · intro h; rw [ih.mpr h]

/-- Inverse map: `natToBitVec d k` writes the `d` low bits of `k` in little-endian order. -/
def natToBitVec : Nat → Nat → Word
  | 0, _ => []
  | d + 1, k => (k % 2 == 1) :: natToBitVec d (k / 2)

/-- `(natToBitVec d k).length = d`. -/
@[simp] theorem natToBitVec_length (d k : Nat) : (natToBitVec d k).length = d := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => simp [natToBitVec, ih]

/-- `bitVecToNat (natToBitVec d k) = k` whenever `k < 2 ^ d`. -/
theorem bitVecToNat_natToBitVec (d k : Nat) (hk : k < 2 ^ d) :
    bitVecToNat (natToBitVec d k) = k := by
  induction d generalizing k with
  | zero => simp at hk; subst hk; rfl
  | succ d ih =>
      have hdiv : k / 2 < 2 ^ d := by
        rw [Nat.pow_succ] at hk; omega
      simp only [natToBitVec, bitVecToNat, ih (k / 2) hdiv]
      by_cases hodd : k % 2 = 1
      · simp [hodd]; omega
      · have hev : k % 2 = 0 := by omega
        simp [hev]; omega

/-- `natToBitVec d (bitVecToNat v) = v` whenever `v.length = d`. -/
theorem natToBitVec_bitVecToNat (d : Nat) (v : Word) (hv : v.length = d) :
    natToBitVec d (bitVecToNat v) = v := by
  induction d generalizing v with
  | zero => exact (List.eq_nil_of_length_eq_zero hv).symm
  | succ d ih =>
      cases v with
      | nil => simp at hv
      | cons b bs =>
          have hbs : bs.length = d := by simp at hv; omega
          simp only [bitVecToNat, natToBitVec]
          cases b with
          | true =>
              simp only [↓reduceIte, Nat.add_mul_mod_self_left, Nat.mod_succ, beq_self_eq_true,
                List.cons.injEq, true_and]
              have hdiv : (1 + 2 * bitVecToNat bs) / 2 = bitVecToNat bs := by omega
              rw [hdiv]
              exact ih bs hbs
          | false =>
              have hmod : (2 * bitVecToNat bs) % 2 = 0 := Nat.mul_mod_right 2 (bitVecToNat bs)
              have hdiv : (2 * bitVecToNat bs) / 2 = bitVecToNat bs := by omega
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hmod, hdiv]
              exact congrArg (List.cons false) (ih bs hbs)

/-- Bit `i` of `natToBitVec d k` equals `decide ((k / 2 ^ i) % 2 = 1)` for `i < d`. -/
theorem natToBitVec_getElem (d k i : Nat) (hi : i < d) :
    let bv := natToBitVec d k
    bv[i]'(by rw [natToBitVec_length]; exact hi) = decide ((k / 2 ^ i) % 2 = 1) := by
  induction d generalizing k i with
  | zero => omega
  | succ d ih =>
      cases i with
      | zero =>
          dsimp only
          by_cases h : k % 2 = 1 <;> simp [natToBitVec, h]
      | succ i =>
          dsimp only
          simp only [natToBitVec, List.getElem_cons_succ]
          have hrec := ih (k / 2) i (by omega)
          dsimp only at hrec
          rw [hrec, Nat.div_div_eq_div_mul, ← Nat.pow_succ']

/-- Membership predicate for query `i : Fin d`: slot `u : Fin (2 ^ d - 1)` (representing nonzero
`d`-bit mask `u.val + 1`) participates in query `i` iff bit `i` of `u.val + 1` is `1`. -/
def maskHasBit (i u : Nat) : Bool :=
  decide (((u + 1) / 2 ^ i) % 2 = 1)

/-- For a nonzero `d`-bit vector `v` (`bitVecToNat v = idx + 1`), `maskHasBit i idx = v[i]`. -/
theorem maskHasBit_of_bitVec {d : Nat} (v : Word) (hv : v.length = d) (hpos : 0 < bitVecToNat v)
    (i : Fin d) :
    maskHasBit i.val (bitVecToNat v - 1) = v[i.val]'(hv.symm ▸ i.isLt) := by
  have hnat := natToBitVec_bitVecToNat d v hv
  have hbit := natToBitVec_getElem d (bitVecToNat v) i.val i.isLt
  dsimp only at hbit
  have hsub : bitVecToNat v - 1 + 1 = bitVecToNat v := Nat.sub_add_cancel hpos
  unfold maskHasBit
  rw [hsub, ← hbit]
  congr 1

/-- Builds the `i`-th disjunctive query formula `Ψ_i : Formula (m + i.val)` from a list `fs` of
`2 ^ d - 1` formulas of arity `m`. -/
def buildQueryFormula {m d : Nat} (fs : List (Formula m)) (i : Fin d) : Formula (m + i.val) :=
  let picked := (List.ofFn (fun u : Fin (2 ^ d - 1) => u)).filter (fun u => maskHasBit i.val u.val)
  liftFormula i.val (disjList (picked.map (fun u => fs.getD u.val .falsum)))

/-- Builds the `i`-th disjunctive query word directly from a list of `2 ^ d - 1` encoded formula
bodies and the unary arity prefix `mUnary = List.replicate m true`. -/
def buildQueryWord (d : Nat) (mUnary : Word) (bs : List Word) (i : Fin d) : Word :=
  let picked := (List.ofFn (fun u : Fin (2 ^ d - 1) => u)).filter (fun u => maskHasBit i.val u.val)
  List.replicate i.val true ++ mUnary ++ [false] ++
    disjBodyList (picked.map (fun u => bs.getD u.val [false, false]))

/-- Exact word-level correspondence between `buildQueryWord` and `encodeFormula (buildQueryFormula ...)`. -/
theorem buildQueryWord_eq_encodeFormula {m d : Nat} (fs : List (Formula m)) (i : Fin d) :
    buildQueryWord d (List.replicate m true) (fs.map encodeBody) i =
      encodeFormula (buildQueryFormula (d := d) fs i) := by
  unfold buildQueryWord buildQueryFormula
  rw [encodeFormula_liftFormula, encodeFormula, unary, encodeBody_disjList]
  have hmap : ((List.ofFn (fun u : Fin (2 ^ d - 1) => u)).filter (fun u => maskHasBit i.val u.val)).map
        (fun u => (fs.map encodeBody).getD u.val [false, false]) =
      (((List.ofFn (fun u : Fin (2 ^ d - 1) => u)).filter (fun u => maskHasBit i.val u.val)).map
        (fun u => fs.getD u.val .falsum)).map encodeBody := by
    rw [List.map_map]
    apply List.map_congr_left
    intro u _
    dsimp only [Function.comp_apply]
    by_cases hu : u.val < fs.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]
    · have hge : fs.length ≤ u.val := Nat.le_of_not_lt hu
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, encodeBody]
  dsimp only
  rw [hmap]
  simp only [List.append_assoc]

/-- The `d` query words `encodeFormula (buildQueryFormula fs i)` are automatically pairwise
distinct because their leading unary arity prefixes `m + i.val` are pairwise distinct. -/
theorem buildQueryFormula_pairwiseDistinct {m d : Nat} (fs : List (Formula m)) :
    PairwiseDistinct (fun i : Fin d => encodeFormula (buildQueryFormula (d := d) fs i)) := by
  intro i j hij
  have hp := congrArg parseUnary hij
  simp only [encodeFormula, parseUnary_append, Option.some.injEq, Prod.mk.injEq] at hp
  exact Fin.ext (by omega)

/-- **Core BKS95 Pruning Lemma (`bks95_pruning_step_sound`):**
Given `d ≥ 2`, an omitter `omitter` that never returns `charVec satWord` on any pairwise-distinct
`d`-tuple, and a frontier `fs : List (Formula m)` of length `≥ 2 ^ d - 1`:
1. If `omitter` returns `0^d`, then at least one formula in `fs` is satisfiable.
2. If `omitter` returns a nonzero `d`-bit vector `v` encoding slot `idx = bitVecToNat v - 1 < 2 ^ d - 1`,
   then dropping slot `idx` from `fs` preserves `fs.any sat`. -/
theorem bks95_pruning_step_sound {m d : Nat} (omitter : Word → Word)
    (hlen : ∀ z, (omitter z).length = d)
    (hne : ∀ (xs : Fin d → Word), PairwiseDistinct xs →
      omitter (encodeTuple (List.ofFn xs)) ≠ charVec satWord xs)
    (fs : List (Formula m)) (hfs : 2 ^ d - 1 ≤ fs.length) :
    let qs : Fin d → Word := fun i => encodeFormula (buildQueryFormula (d := d) fs i)
    let v := omitter (encodeTuple (List.ofFn qs))
    if bitVecToNat v = 0 then
      fs.any sat = true
    else
      (fs.eraseIdx (bitVecToNat v - 1)).any sat = fs.any sat := by
  intro qs v
  have hv_len : v.length = d := hlen _
  have hv_ne : v ≠ charVec satWord qs := hne qs (buildQueryFormula_pairwiseDistinct fs)
  have hq_sat : ∀ i : Fin d, satWord (qs i) = true ↔
      ∃ u : Fin (2 ^ d - 1), maskHasBit i.val u.val = true ∧ sat (fs.getD u.val .falsum) = true := by
    intro i
    simp only [qs, satWord_encodeFormula, buildQueryFormula, sat_liftFormula, sat_disjList,
      List.any_map, List.any_eq_true, List.mem_filter, List.mem_ofFn, Function.comp_apply]
    constructor
    · rintro ⟨u, ⟨⟨u', rfl⟩, hmask⟩, hsat⟩
      exact ⟨u', hmask, hsat⟩
    · rintro ⟨u, hmask, hsat⟩
      exact ⟨u, ⟨⟨u, rfl⟩, hmask⟩, hsat⟩
  by_cases hv0 : bitVecToNat v = 0
  · simp only [hv0, ↓reduceIte]
    have hv_zero : v = List.replicate d false := by
      rw [← hv_len]; exact (bitVecToNat_eq_zero_iff v).mp hv0
    have hex_i : ∃ i : Fin d, satWord (qs i) = true := by
      by_contra hnone
      push Not at hnone
      apply hv_ne
      rw [hv_zero]
      apply List.ext_getElem (by simp [charVec])
      intro i hi1 _
      have hid : i < d := by simpa using hi1
      simp only [List.getElem_replicate, charVec, List.getElem_ofFn]
      exact (Bool.eq_false_iff.mpr (hnone ⟨i, hid⟩)).symm
    rcases hex_i with ⟨i, hi⟩
    rcases (hq_sat i).mp hi with ⟨u, _, hsat⟩
    have hu_lt : u.val < fs.length := Nat.lt_of_lt_of_le u.isLt hfs
    have hget : fs.getD u.val .falsum = fs[u.val]'hu_lt := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_lt]
    rw [hget] at hsat
    exact List.any_eq_true.mpr ⟨fs[u.val]'hu_lt, List.getElem_mem hu_lt, hsat⟩
  · simp only [hv0, ↓reduceIte]
    have hv_pos : 0 < bitVecToNat v := Nat.pos_of_ne_zero hv0
    set idx := bitVecToNat v - 1
    have hidx_lt_pow : idx < 2 ^ d - 1 := by
      have hlt := bitVecToNat_lt v
      rw [hv_len] at hlt
      omega
    have hidx_lt : idx < fs.length := Nat.lt_of_lt_of_le hidx_lt_pow hfs
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      rcases List.any_eq_true.mp h with ⟨g, hg, hsat⟩
      exact List.any_eq_true.mpr ⟨g, List.mem_of_mem_eraseIdx hg, hsat⟩
    · intro h
      rcases List.any_eq_true.mp h with ⟨g, hg, hsat⟩
      rcases List.mem_iff_getElem.mp hg with ⟨pos, hpos, rfl⟩
      by_cases hpeq : pos = idx
      · subst pos
        -- `fs[idx]` is satisfiable; so every query `i` with `v[i] = true` is satisfiable.
        have hsat_idx : sat (fs.getD idx .falsum) = true := by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos] using hsat
        have htrue_agree : ∀ i : Fin d, v[i.val]'(hv_len.symm ▸ i.isLt) = true →
            satWord (qs i) = true := by
          intro i hvi
          refine (hq_sat i).mpr ⟨⟨idx, hidx_lt_pow⟩, ?_, hsat_idx⟩
          rw [maskHasBit_of_bitVec v hv_len hv_pos i]
          exact hvi
        -- Since `v ≠ charVec satWord qs`, some `j` has `v[j] = false` and `satWord (qs j) = true`.
        have hex_j : ∃ j : Fin d, v[j.val]'(hv_len.symm ▸ j.isLt) = false ∧
            satWord (qs j) = true := by
          by_contra hnone
          push Not at hnone
          apply hv_ne
          apply List.ext_getElem (by simp [hv_len, charVec])
          intro i hi1 _
          have hid : i < d := by omega
          simp only [charVec, List.getElem_ofFn]
          cases hvi : v[i]'hi1 with
          | true => exact (htrue_agree ⟨i, hid⟩ hvi).symm
          | false =>
              have hnot := hnone ⟨i, hid⟩ hvi
              exact (Bool.eq_false_iff.mpr hnot).symm
        rcases hex_j with ⟨j, hvj, hqj⟩
        rcases (hq_sat j).mp hqj with ⟨u, humask, husat⟩
        have hu_ne : u.val ≠ idx := by
          intro heq
          have hm := maskHasBit_of_bitVec v hv_len hv_pos j
          change maskHasBit j.val idx = v[j.val]'(hv_len.symm ▸ j.isLt) at hm
          rw [← heq, humask] at hm
          rw [hvj] at hm
          cases hm
        have hu_lt : u.val < fs.length := Nat.lt_of_lt_of_le u.isLt hfs
        have husat' : sat (fs[u.val]'hu_lt) = true := by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_lt] using husat
        have hmem_erase : fs[u.val]'hu_lt ∈ fs.eraseIdx idx := by
          rw [List.mem_iff_getElem]
          by_cases hlt : u.val < idx
          · have hlt' : u.val < (fs.eraseIdx idx).length := by
              rw [List.length_eraseIdx_of_lt hidx_lt]; omega
            refine ⟨u.val, hlt', ?_⟩
            exact List.getElem_eraseIdx_of_lt hlt' hlt
          · have hlt' : u.val - 1 < (fs.eraseIdx idx).length := by
              rw [List.length_eraseIdx_of_lt hidx_lt]; omega
            refine ⟨u.val - 1, hlt', ?_⟩
            rw [List.getElem_eraseIdx_of_ge hlt' (by omega)]
            congr 1; omega
        exact List.any_eq_true.mpr ⟨fs[u.val]'hu_lt, hmem_erase, husat'⟩
      · have hmem_erase : fs[pos]'hpos ∈ fs.eraseIdx idx := by
          rw [List.mem_iff_getElem]
          by_cases hlt : pos < idx
          · have hlt' : pos < (fs.eraseIdx idx).length := by
              rw [List.length_eraseIdx_of_lt hidx_lt]; omega
            refine ⟨pos, hlt', ?_⟩
            exact List.getElem_eraseIdx_of_lt hlt' hlt
          · have hlt' : pos - 1 < (fs.eraseIdx idx).length := by
              rw [List.length_eraseIdx_of_lt hidx_lt]; omega
            refine ⟨pos - 1, hlt', ?_⟩
            rw [List.getElem_eraseIdx_of_ge hlt' (by omega)]
            congr 1; omega
        exact List.any_eq_true.mpr ⟨fs[pos]'hpos, hmem_erase, hsat⟩

/-! ### Fixed-Capacity Frontier Operations in `CorePolyTimeFn`

For any fixed `d ≥ 2`, let `cap := 2 ^ d - 2` be the pruned frontier size cap. Every frontier
state `st = pairWord foundFlag (pairWord remArity packedBodies)` holds:
- `foundFlag : Word` (`[true]` if a satisfiable query was already certified, else `[]`),
- `remArity : Word` (`List.replicate m true`, the shared arity `m` of every body in `packedBodies`),
- `packedBodies : Word` (`encodeTuple bs` with `bs.length ≤ 2 ^ d - 2` and every `b ∈ bs` an
  encoded `Formula m` body of length `≤ x.length`).

Because `2 ^ d - 2` is a constant for fixed `d`, expanding, pruning `2 ^ d - 2` times, and
evaluating the final zero-variable frontier are all finite straight-line compositions in
`CorePolyTimeFn`, requiring only one outer `core_loopBits_bounded` over the `N` variables of `x`. -/

/-- Drops slot `idx` from a list of at most `M` words (re-encoding the remaining words with
`encodeTuple`), returning the identical list if `idx ≥ bs.length`. -/
def dropSlotTuple (M : Nat) (idx : Nat) (packed : Word) : Word :=
  let bs := (decodeTuple packed).take M
  encodeTuple (bs.eraseIdx idx)

/-- Helper: building a fixed-length tuple of `k` computed words in `CorePolyTimeFn`. -/
private theorem core_encodeTuple_list {k : Nat} (fs : Fin k → Word → Word)
    (hfs : ∀ i : Fin k, CorePolyTimeFn (fs i)) :
    CorePolyTimeFn (fun z => encodeTuple (List.ofFn (fun i : Fin k => fs i z))) :=
  core_encodeTuple_ofFn fs hfs

/-- Helper: `CorePolyTimeFn` for a word-level list of `List.ofFn` disjunctive bodies. -/
private theorem core_buildQueryWord (d : Nat) (i : Fin d) :
    CorePolyTimeFn (fun p : Word =>
      buildQueryWord d (fstWord p)
        (List.ofFn (fun u : Fin (2 ^ d - 1) => nthTupleWord u.val (sndWord p))) i) := by
  let picked := (List.ofFn (fun u : Fin (2 ^ d - 1) => u)).filter (fun u => maskHasBit i.val u.val)
  have hdisj : ∀ ps : List (Fin (2 ^ d - 1)), CorePolyTimeFn (fun p : Word =>
      disjBodyList (ps.map (fun u => nthTupleWord u.val (sndWord p)))) := by
    intro ps
    induction ps with
    | nil =>
        exact CorePolyTimeFn.of_eq (core_const [false, false]) (fun _ => rfl)
    | cons u us ih =>
        have hu := core_comp (core_nthTupleWord u.val) core_snd
        have hcomb := core_append (core_const [false, true, true, false, false, true])
          (core_append hu (core_append (core_const [false, true]) ih))
        refine CorePolyTimeFn.of_eq hcomb (fun p => ?_)
        simp [disjBodyList, disjBodyWord, List.append_assoc]
  have hfull := core_append (core_const (List.replicate i.val true))
    (core_append core_fst (core_append (core_const [false]) (hdisj picked)))
  refine CorePolyTimeFn.of_eq hfull (fun p => ?_)
  unfold buildQueryWord
  have hmap : picked.map (fun u =>
        (List.ofFn (fun v : Fin (2 ^ d - 1) => nthTupleWord v.val (sndWord p))).getD u.val [false, false]) =
      picked.map (fun u => nthTupleWord u.val (sndWord p)) := by
    apply List.map_congr_left
    intro u _
    simp [List.getD_eq_getElem?_getD]
  simp only [picked] at hmap ⊢
  rw [hmap]
  simp only [List.append_assoc]

/-- Helper: computing `(decodeTuple packed).length` capped at `K` as a unary check `r ≤ len` in
`CorePolyTimeFn`. Because `encodeTuple (w :: ws) = pairWord w (encodeTuple ws)` is always
nonempty, peeling `r` elements via `sndWord` checks `r ≤ (decodeTuple packed).length` in `O(r)` steps. -/
def tupleLenGe (r : Nat) (packed : Word) : Bool :=
  match r with
  | 0 => true
  | r + 1 =>
      if packed.isEmpty then false
      else tupleLenGe r (sndWord packed)

/-- Exact characterization of `tupleLenGe`: `tupleLenGe r (encodeTuple ws) = decide (r ≤ ws.length)`. -/
theorem tupleLenGe_encodeTuple (r : Nat) (ws : List Word) :
    tupleLenGe r (encodeTuple ws) = decide (r ≤ ws.length) := by
  induction r generalizing ws with
  | zero => simp [tupleLenGe]
  | succ r ih =>
      cases ws with
      | nil => simp [encodeTuple, tupleLenGe]
      | cons w ws =>
          have hne : (pairWord w (encodeTuple ws)).isEmpty = false := by
            have hpos : 0 < (pairWord w (encodeTuple ws)).length := by
              rw [pairWord_length]; omega
            cases hp : pairWord w (encodeTuple ws) with
            | nil => simp [hp] at hpos
            | cons _ _ => rfl
          simp only [encodeTuple, tupleLenGe, hne, Bool.false_eq_true, ↓reduceIte,
            sndWord_pairWord, ih ws, List.length_cons]
          by_cases h : r ≤ ws.length
          · simp [h]
          · have h' : ¬ r + 1 ≤ ws.length + 1 := by omega
            simp [h, h']

/-- `tupleLenGe r` is computable in `CorePolyTimeFn` for every fixed `r : Nat`. -/
theorem core_tupleLenGe (r : Nat) : CorePolyTimeFn (fun z : Word => [tupleLenGe r z]) := by
  induction r with
  | zero => exact CorePolyTimeFn.of_eq (core_const [true]) (fun _ => rfl)
  | succ r ih =>
      have hite := core_ite (core_eq core_id (core_const [])) (core_const [false])
        (core_comp ih core_snd)
      refine CorePolyTimeFn.of_eq hite (fun z => ?_)
      cases z <;> simp [tupleLenGe]

/-- Drops the first `k` elements from an `encodeTuple`-encoded list of words. -/
def tupleDrop (k : Nat) (packed : Word) : Word :=
  match k with
  | 0 => packed
  | k + 1 =>
      if packed.isEmpty then []
      else tupleDrop k (sndWord packed)

/-- `tupleDrop k (encodeTuple ws) = encodeTuple (ws.drop k)`. -/
theorem tupleDrop_encodeTuple (k : Nat) (ws : List Word) :
    tupleDrop k (encodeTuple ws) = encodeTuple (ws.drop k) := by
  induction k generalizing ws with
  | zero => rfl
  | succ k ih =>
      cases ws with
      | nil => rfl
      | cons w ws =>
          have hne : (pairWord w (encodeTuple ws)).isEmpty = false := by
            have hpos : 0 < (pairWord w (encodeTuple ws)).length := by
              rw [pairWord_length]; omega
            cases hp : pairWord w (encodeTuple ws) with
            | nil => simp [hp] at hpos
            | cons _ _ => rfl
          simp [encodeTuple, tupleDrop, hne, ih]

/-- `tupleDrop k` is computable in `CorePolyTimeFn`. -/
theorem core_tupleDrop (k : Nat) : CorePolyTimeFn (tupleDrop k) := by
  induction k with
  | zero => exact core_id
  | succ k ih =>
      have hite := core_ite (core_eq core_id (core_const [])) (core_const [])
        (core_comp ih core_snd)
      refine CorePolyTimeFn.of_eq hite (fun z => ?_)
      cases z <;> simp [tupleDrop]

/-- Deletes element at fixed index `idx` from an `encodeTuple`-encoded list of words. -/
def tupleEraseAt (idx : Nat) (packed : Word) : Word :=
  match idx with
  | 0 => tupleDrop 1 packed
  | idx + 1 =>
      if packed.isEmpty then packed
      else pairWord (fstWord packed) (tupleEraseAt idx (sndWord packed))

/-- `tupleEraseAt idx (encodeTuple ws) = encodeTuple (ws.eraseIdx idx)`. -/
theorem tupleEraseAt_encodeTuple (idx : Nat) (ws : List Word) :
    tupleEraseAt idx (encodeTuple ws) = encodeTuple (ws.eraseIdx idx) := by
  induction idx generalizing ws with
  | zero =>
      cases ws with
      | nil => rfl
      | cons w ws =>
          have hne : (pairWord w (encodeTuple ws)).isEmpty = false := by
            have hpos : 0 < (pairWord w (encodeTuple ws)).length := by
              rw [pairWord_length]; omega
            cases hp : pairWord w (encodeTuple ws) with
            | nil => simp [hp] at hpos
            | cons _ _ => rfl
          simp [encodeTuple, tupleEraseAt, tupleDrop, hne]
  | succ idx ih =>
      cases ws with
      | nil => rfl
      | cons w ws =>
          have hne : (pairWord w (encodeTuple ws)).isEmpty = false := by
            have hpos : 0 < (pairWord w (encodeTuple ws)).length := by
              rw [pairWord_length]; omega
            cases hp : pairWord w (encodeTuple ws) with
            | nil => simp [hp] at hpos
            | cons _ _ => rfl
          simp [encodeTuple, tupleEraseAt, hne, ih]

/-- `tupleEraseAt idx` is computable in `CorePolyTimeFn` for every fixed `idx : Nat`. -/
theorem core_tupleEraseAt (idx : Nat) : CorePolyTimeFn (tupleEraseAt idx) := by
  induction idx with
  | zero => exact core_tupleDrop 1
  | succ idx ih =>
      have hite := core_ite (core_eq core_id (core_const [])) core_id
        (core_pair core_fst (core_comp ih core_snd))
      refine CorePolyTimeFn.of_eq hite (fun z => ?_)
      cases z <;> simp [tupleEraseAt]

/-- Expands at most `M` encoded bodies in `packed` by applying `restrictBodyWord false` and
`restrictBodyWord true` to each body, returning an `encodeTuple`-encoded list. -/
def expandFrontier (M : Nat) (packed : Word) : Word :=
  match M with
  | 0 => []
  | M + 1 =>
      if packed.isEmpty then []
      else
        let w := fstWord packed
        pairWord (restrictBodyWord false w)
          (pairWord (restrictBodyWord true w) (expandFrontier M (sndWord packed)))

/-- Exact correspondence: `expandFrontier M (encodeTuple bs)` equals the `encodeTuple` of
`bs.flatMap (fun b => [restrictBodyWord false b, restrictBodyWord true b])` whenever `bs.length ≤ M`. -/
theorem expandFrontier_encodeTuple (M : Nat) (bs : List Word) (hle : bs.length ≤ M) :
    expandFrontier M (encodeTuple bs) =
      encodeTuple (bs.flatMap (fun b => [restrictBodyWord false b, restrictBodyWord true b])) := by
  induction M generalizing bs with
  | zero =>
      have hnil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
      subst hnil; rfl
  | succ M ih =>
      cases bs with
      | nil => rfl
      | cons w ws =>
          have hne : (pairWord w (encodeTuple ws)).isEmpty = false := by
            have hpos : 0 < (pairWord w (encodeTuple ws)).length := by
              rw [pairWord_length]; omega
            cases hp : pairWord w (encodeTuple ws) with
            | nil => simp [hp] at hpos
            | cons _ _ => rfl
          simp only [encodeTuple, expandFrontier, hne, Bool.false_eq_true, ↓reduceIte,
            fstWord_pairWord, sndWord_pairWord, List.flatMap_cons, List.cons_append, List.nil_append]
          rw [ih ws (by simp at hle; omega)]

/-- `expandFrontier M` is computable in `CorePolyTimeFn` for every fixed `M : Nat`. -/
theorem core_expandFrontier (M : Nat) : CorePolyTimeFn (expandFrontier M) := by
  induction M with
  | zero => exact core_const []
  | succ M ih =>
      have hrF := core_comp (core_restrictBodyWord false) core_fst
      have hrT := core_comp (core_restrictBodyWord true) core_fst
      have hrec := core_comp ih core_snd
      have hite := core_ite (core_eq core_id (core_const [])) (core_const [])
        (core_pair hrF (core_pair hrT hrec))
      refine CorePolyTimeFn.of_eq hite (fun z => ?_)
      cases z <;> simp [expandFrontier]

/-- Evaluates `evalFormula0Word` over at most `M` encoded zero-variable formula bodies, returning
`true` iff at least one evaluates to `true`. -/
def evalFrontier0 (M : Nat) (packed : Word) : Bool :=
  match M with
  | 0 => false
  | M + 1 =>
      if packed.isEmpty then false
      else evalFormula0Word (fstWord packed) || evalFrontier0 M (sndWord packed)

/-- Exact correspondence: `evalFrontier0 M (encodeTuple bs) = bs.any evalFormula0Word` whenever
`bs.length ≤ M`. -/
theorem evalFrontier0_encodeTuple (M : Nat) (bs : List Word) (hle : bs.length ≤ M) :
    evalFrontier0 M (encodeTuple bs) = bs.any evalFormula0Word := by
  induction M generalizing bs with
  | zero =>
      have hnil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
      subst hnil; rfl
  | succ M ih =>
      cases bs with
      | nil => rfl
      | cons w ws =>
          have hne : (pairWord w (encodeTuple ws)).isEmpty = false := by
            have hpos : 0 < (pairWord w (encodeTuple ws)).length := by
              rw [pairWord_length]; omega
            cases hp : pairWord w (encodeTuple ws) with
            | nil => simp [hp] at hpos
            | cons _ _ => rfl
          simp only [encodeTuple, evalFrontier0, hne, Bool.false_eq_true, ↓reduceIte,
            fstWord_pairWord, sndWord_pairWord, List.any_cons]
          rw [ih ws (by simp at hle; omega)]

/-- `evalFrontier0 M` is computable in `CorePolyTimeFn` for every fixed `M : Nat`. -/
theorem core_evalFrontier0 (M : Nat) : CorePolyTimeFn (fun z => [evalFrontier0 M z]) := by
  induction M with
  | zero => exact core_const [false]
  | succ M ih =>
      have hw := core_comp core_evalFormula0Word core_fst
      have hrec := core_comp ih core_snd
      have hite := core_ite (core_eq core_id (core_const [])) (core_const [false])
        (core_ite hw (core_const [true]) hrec)
      refine CorePolyTimeFn.of_eq hite (fun z => ?_)
      cases z with
      | nil => simp [evalFrontier0]
      | cons b rs => cases h1 : evalFormula0Word (fstWord (b :: rs)) <;> simp [evalFrontier0, h1]

/-- Single word-level pruning step on frontier state `pairWord foundFlag (pairWord mUnary packed)`.
When `foundFlag = []` and `tupleLenGe (2 ^ d - 1) packed = true`, builds the `d` disjunctive
query words, invokes `omitter`, and either sets `foundFlag := [true]` (when `bitVecToNat v = 0`)
or erases slot `bitVecToNat v - 1` from `packed`. -/
def pruneOnceWord (d : Nat) (omitter : Word → Word) (st : Word) : Word :=
  let found := fstWord st
  let r1 := sndWord st
  let mUnary := fstWord r1
  let packed := sndWord r1
  if !found.isEmpty then st
  else if tupleLenGe (2 ^ d - 1) packed then
    let bs := List.ofFn (fun u : Fin (2 ^ d - 1) => nthTupleWord u.val packed)
    let qs := List.ofFn (fun i : Fin d => buildQueryWord d mUnary bs i)
    let v := omitter (encodeTuple qs)
    let k := bitVecToNat v
    if k == 0 then pairWord [true] (pairWord mUnary [])
    else pairWord [] (pairWord mUnary (tupleEraseAt (k - 1) packed))
  else st

/-- `pruneOnceWord d omitter` is computable in `CorePolyTimeFn` whenever `omitter` is in `CorePolyTimeFn`
and always returns a word of length `d` (or we match against `natToBitVec d 0 .. 2^d - 1`). -/
theorem core_pruneOnceWord (d : Nat) (omitter : Word → Word) (homit : CorePolyTimeFn omitter)
    (hlen : ∀ z, (omitter z).length = d) :
    CorePolyTimeFn (pruneOnceWord d omitter) := by
  have hfound := core_fst
  have hr1 := core_snd
  have hmUnary := core_fst_of hr1
  have hpacked := core_snd_of hr1
  have hqs : CorePolyTimeFn (fun st =>
      encodeTuple (List.ofFn (fun i : Fin d =>
        buildQueryWord d (fstWord (sndWord st))
          (List.ofFn (fun u : Fin (2 ^ d - 1) => nthTupleWord u.val (sndWord (sndWord st)))) i))) := by
    refine core_encodeTuple_ofFn (fun i st =>
      buildQueryWord d (fstWord (sndWord st))
        (List.ofFn (fun u : Fin (2 ^ d - 1) => nthTupleWord u.val (sndWord (sndWord st)))) i) (fun i => ?_)
    exact CorePolyTimeFn.of_eq (core_comp (core_buildQueryWord d i) hr1) (fun st => by simp)
  have hv := core_comp homit hqs
  -- Dispatch on the finite set of `2 ^ d` possible `d`-bit outputs of `omitter`.
  have hdispBound : ∀ k : Nat, k ≤ 2 ^ d → CorePolyTimeFn (fun st =>
      if bitVecToNat (omitter (encodeTuple (List.ofFn (fun i : Fin d =>
          buildQueryWord d (fstWord (sndWord st))
            (List.ofFn (fun u : Fin (2 ^ d - 1) => nthTupleWord u.val (sndWord (sndWord st)))) i)))) < k then
        let v := omitter (encodeTuple (List.ofFn (fun i : Fin d =>
          buildQueryWord d (fstWord (sndWord st))
            (List.ofFn (fun u : Fin (2 ^ d - 1) => nthTupleWord u.val (sndWord (sndWord st)))) i)))
        if bitVecToNat v == 0 then pairWord [true] (pairWord (fstWord (sndWord st)) [])
        else pairWord [] (pairWord (fstWord (sndWord st)) (tupleEraseAt (bitVecToNat v - 1) (sndWord (sndWord st))))
      else pairWord [true] (pairWord (fstWord (sndWord st)) [])) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact CorePolyTimeFn.of_eq (core_pair (core_const [true]) (core_pair hmUnary (core_const [])))
          (fun _ => by simp)
    | succ k ih =>
        intro hk_le
        have hklt : k < 2 ^ d := by omega
        have hbrK : CorePolyTimeFn (fun st =>
            if k == 0 then pairWord [true] (pairWord (fstWord (sndWord st)) [])
            else pairWord [] (pairWord (fstWord (sndWord st)) (tupleEraseAt (k - 1) (sndWord (sndWord st))))) := by
          cases k with
          | zero => exact core_pair (core_const [true]) (core_pair hmUnary (core_const []))
          | succ k' =>
              exact core_pair (core_const []) (core_pair hmUnary (core_comp (core_tupleEraseAt k') hpacked))
        have hite := core_ite (core_eq hv (core_const (natToBitVec d k))) hbrK (ih (by omega))
        refine CorePolyTimeFn.of_eq hite (fun st => ?_)
        set v := omitter (encodeTuple (List.ofFn (fun i : Fin d =>
          buildQueryWord d (fstWord (sndWord st))
            (List.ofFn (fun u : Fin (2 ^ d - 1) => nthTupleWord u.val (sndWord (sndWord st)))) i)))
        have hv_len : v.length = d := hlen _
        by_cases heq : v = natToBitVec d k
        · have hbeq : (v == natToBitVec d k) = true := beq_iff_eq.mpr heq
          have hbv : bitVecToNat v = k := by rw [heq]; exact bitVecToNat_natToBitVec d k hklt
          simp [hbeq, hbv]
        · have hbeq : (v == natToBitVec d k) = false :=
            Bool.eq_false_iff.mpr (fun ht => heq (beq_iff_eq.mp ht))
          have hbv_ne : bitVecToNat v ≠ k := by
            intro hk
            apply heq
            rw [← hk]
            exact (natToBitVec_bitVecToNat d v hv_len).symm
          have hlt_iff : (bitVecToNat v < k) ↔ (bitVecToNat v < k + 1) := by omega
          by_cases hlt : bitVecToNat v < k
          · simp [hbeq, hlt, hlt_iff.mp hlt]
          · have hlt' : ¬ bitVecToNat v < k + 1 := fun h => hlt (hlt_iff.mpr h)
            simp [hbeq, hlt, hlt']
  have hpruneAction : CorePolyTimeFn (fun st =>
      let v := omitter (encodeTuple (List.ofFn (fun i : Fin d =>
        buildQueryWord d (fstWord (sndWord st))
          (List.ofFn (fun u : Fin (2 ^ d - 1) => nthTupleWord u.val (sndWord (sndWord st)))) i)))
      if bitVecToNat v == 0 then pairWord [true] (pairWord (fstWord (sndWord st)) [])
      else pairWord [] (pairWord (fstWord (sndWord st))
        (tupleEraseAt (bitVecToNat v - 1) (sndWord (sndWord st))))) := by
    refine CorePolyTimeFn.of_eq (hdispBound (2 ^ d) (Nat.le_refl _)) (fun st => ?_)
    have hlt := bitVecToNat_lt (omitter (encodeTuple (List.ofFn (fun i : Fin d =>
      buildQueryWord d (fstWord (sndWord st))
        (List.ofFn (fun u : Fin (2 ^ d - 1) => nthTupleWord u.val (sndWord (sndWord st)))) i))))
    rw [hlen] at hlt
    simp [hlt]
  have hmain := core_ite (core_eq hfound (core_const []))
    (core_ite (core_comp (core_tupleLenGe (2 ^ d - 1)) hpacked) hpruneAction core_id)
    core_id
  refine CorePolyTimeFn.of_eq hmain (fun st => ?_)
  unfold pruneOnceWord
  cases fstWord st with
  | nil =>
      simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
      cases tupleLenGe (2 ^ d - 1) (sndWord (sndWord st)) <;> simp
  | cons _ _ => simp

/-- Iterates `pruneOnceWord d omitter` a fixed number `r` of times. -/
def pruneRepeat (d : Nat) (omitter : Word → Word) : Nat → Word → Word
  | 0, st => st
  | r + 1, st => pruneRepeat d omitter r (pruneOnceWord d omitter st)

/-- `pruneRepeat d omitter r` is computable in `CorePolyTimeFn` for every fixed `r : Nat`. -/
theorem core_pruneRepeat (d : Nat) (omitter : Word → Word) (homit : CorePolyTimeFn omitter)
    (hlen : ∀ z, (omitter z).length = d) (r : Nat) :
    CorePolyTimeFn (pruneRepeat d omitter r) := by
  induction r with
  | zero => exact core_id
  | succ r ih =>
      exact CorePolyTimeFn.of_eq (core_comp ih (core_pruneOnceWord d omitter homit hlen))
        (fun _ => rfl)

/-- One complete self-reduction round on frontier state `pairWord found (pairWord remArity packed)`:
if `found = []` and `remArity = true :: ar'`, expands the `≤ 2 ^ d - 2` bodies by restricting
variable `0` to `false` and `true` and then runs `2 ^ d - 2` pruning steps to restore size
`≤ 2 ^ d - 2`. -/
def selfReduceRoundWord (d : Nat) (omitter : Word → Word) (st : Word) : Word :=
  let found := fstWord st
  let r1 := sndWord st
  let ar := fstWord r1
  let packed := sndWord r1
  if !found.isEmpty then st
  else
    match ar with
    | [] => st
    | _ :: ar' =>
        let expanded := expandFrontier (2 ^ d - 2) packed
        pruneRepeat d omitter (2 ^ d - 2) (pairWord [] (pairWord ar' expanded))

/-- `selfReduceRoundWord d omitter` is computable in `CorePolyTimeFn`. -/
theorem core_selfReduceRoundWord (d : Nat) (omitter : Word → Word) (homit : CorePolyTimeFn omitter)
    (hlen : ∀ z, (omitter z).length = d) :
    CorePolyTimeFn (selfReduceRoundWord d omitter) := by
  have hfound := core_fst
  have hr1 := core_snd
  have har := core_fst_of hr1
  have hpacked := core_snd_of hr1
  have harTail := core_comp core_tailW har
  have hexp := core_comp (core_expandFrontier (2 ^ d - 2)) hpacked
  have hpruned := core_comp (core_pruneRepeat d omitter homit hlen (2 ^ d - 2))
    (core_pair (core_const []) (core_pair harTail hexp))
  have hmain := core_ite (core_eq hfound (core_const []))
    (core_ite (core_eq har (core_const [])) core_id hpruned)
    core_id
  refine CorePolyTimeFn.of_eq hmain (fun st => ?_)
  unfold selfReduceRoundWord
  cases fstWord st with
  | nil =>
      simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
      cases fstWord (sndWord st) <;> simp
  | cons _ _ => simp

/-- Arity-agnostic frontier invariant: once `found = [true]` is set, the remaining arity word is
irrelevant (bounded by `N`) and `sat f₀ = true`. -/
private def FrontierInv' {N : Nat} (f₀ : Formula N) (B m cap : Nat) (st : Word) : Prop :=
  (fstWord st = [true] ∧ (fstWord (sndWord st)).length ≤ N ∧ sndWord (sndWord st) = [] ∧
    sat f₀ = true) ∨
  ∃ fs : List (Formula m),
    fs.length ≤ cap ∧
    (∀ g ∈ fs, (encodeBody g).length ≤ B) ∧
    fs.any sat = sat f₀ ∧
    st = pairWord [] (pairWord (List.replicate m true) (encodeTuple (fs.map encodeBody)))

/-- Helper: `encodeTuple` length upper bound from individual element length bounds. -/
private theorem encodeTuple_length_le_of_bound (ws : List Word) (B : Nat)
    (hB : ∀ w ∈ ws, w.length ≤ B) :
    (encodeTuple ws).length ≤ ws.length * (2 * B + 4) := by
  induction ws with
  | nil => simp [encodeTuple]
  | cons w ws ih =>
      have hw : w.length ≤ B := hB w (List.mem_cons_self ..)
      have hws := ih (fun u hu => hB u (List.mem_cons_of_mem w hu))
      simp only [encodeTuple, List.length_cons, pairWord_length]
      have : (ws.length + 1) * (2 * B + 4) = ws.length * (2 * B + 4) + (2 * B + 4) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

private theorem pruneOnceWord_preserves' {N B m d : Nat} (f₀ : Formula N) (omitter : Word → Word)
    (hlen : ∀ z, (omitter z).length = d)
    (hne : ∀ (xs : Fin d → Word), PairwiseDistinct xs →
      omitter (encodeTuple (List.ofFn xs)) ≠ charVec satWord xs)
    (hmN : m ≤ N) {cap : Nat} {st : Word} (hinv : FrontierInv' f₀ B m cap st) :
    FrontierInv' f₀ B m (max (2 ^ d - 2) (cap - 1)) (pruneOnceWord d omitter st) := by
  rcases hinv with ⟨hfd, har, hpk, hsat0⟩ | ⟨fs, hlenFs, hB, hsatEq, rfl⟩
  · left
    have hstay : pruneOnceWord d omitter st = st := by
      unfold pruneOnceWord; rw [hfd]; simp
    rw [hstay]
    exact ⟨hfd, har, hpk, hsat0⟩
  · unfold pruneOnceWord
    simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, tupleLenGe_encodeTuple, List.length_map]
    by_cases hge : 2 ^ d - 1 ≤ fs.length
    · simp only [decide_eq_true hge, ↓reduceIte]
      have hqs_eq : List.ofFn (fun i : Fin d =>
            buildQueryWord d (List.replicate m true)
              (List.ofFn (fun u : Fin (2 ^ d - 1) => nthTupleWord u.val (encodeTuple (fs.map encodeBody)))) i) =
          List.ofFn (fun i : Fin d => encodeFormula (buildQueryFormula (d := d) fs i)) := by
        apply List.ext_getElem (by simp)
        intro i hi1 _
        have hid : i < d := by simpa using hi1
        simp only [List.getElem_ofFn]
        rw [← buildQueryWord_eq_encodeFormula fs ⟨i, hid⟩]
        unfold buildQueryWord
        dsimp only
        congr 1
        apply congrArg disjBodyList
        apply List.map_congr_left
        intro u _
        have hu_fs : u.val < fs.length := Nat.lt_of_lt_of_le u.isLt hge
        have hnth : nthTupleWord u.val (encodeTuple (fs.map encodeBody)) =
            (fs.map encodeBody).getD u.val [false, false] := by
          rw [nthTupleWord_encodeTuple u.val (fs.map encodeBody) (by simp [hu_fs])]
          simp [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp [hu_fs] : u.val < (fs.map encodeBody).length)]
        simp [List.getD_eq_getElem?_getD, hnth]
      rw [hqs_eq]
      have hprune := bks95_pruning_step_sound omitter hlen hne fs hge
      dsimp only at hprune
      set v := omitter (encodeTuple (List.ofFn (fun i : Fin d =>
        encodeFormula (buildQueryFormula (d := d) fs i))))
      by_cases hv0 : bitVecToNat v = 0
      · simp only [hv0, beq_self_eq_true, ↓reduceIte] at hprune ⊢
        left
        exact ⟨by simp, by simp [hmN], by simp, hsatEq.symm.trans hprune⟩
      · simp only [hv0, ↓reduceIte] at hprune
        have hbeqF : (bitVecToNat v == 0) = false := beq_false_of_ne hv0
        simp only [hbeqF, Bool.false_eq_true, ↓reduceIte]
        have hidx_lt : bitVecToNat v - 1 < fs.length := by
          have hlt := bitVecToNat_lt v
          rw [hlen] at hlt; omega
        have hmap_erase : ∀ (k : Nat) (gs : List (Formula m)),
            (gs.map encodeBody).eraseIdx k = (gs.eraseIdx k).map encodeBody := by
          intro k
          induction k with
          | zero => intro gs; cases gs <;> rfl
          | succ k ih =>
              intro gs
              cases gs with
              | nil => rfl
              | cons g gs => simp [ih]
        right
        refine ⟨fs.eraseIdx (bitVecToNat v - 1), ?_, ?_, hprune.trans hsatEq, ?_⟩
        · rw [List.length_eraseIdx_of_lt hidx_lt]; omega
        · intro g hg; exact hB g (List.mem_of_mem_eraseIdx hg)
        · rw [tupleEraseAt_encodeTuple, hmap_erase]
    · simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]
      right
      exact ⟨fs, by omega, hB, hsatEq, rfl⟩

private theorem pruneRepeat_preserves' {N B m d : Nat} (f₀ : Formula N) (omitter : Word → Word)
    (hlen : ∀ z, (omitter z).length = d)
    (hne : ∀ (xs : Fin d → Word), PairwiseDistinct xs →
      omitter (encodeTuple (List.ofFn xs)) ≠ charVec satWord xs)
    (hmN : m ≤ N) :
    ∀ (r cap : Nat) (st : Word), FrontierInv' f₀ B m cap st →
      FrontierInv' f₀ B m (max (2 ^ d - 2) (cap - r)) (pruneRepeat d omitter r st) := by
  intro r
  induction r with
  | zero =>
      intro cap st hinv
      rcases hinv with hL | ⟨fs, hlenFs, hB, hsat, hst⟩
      · exact Or.inl hL
      · exact Or.inr ⟨fs, by omega, hB, hsat, hst⟩
  | succ r ih =>
      intro cap st hinv
      have h1 := pruneOnceWord_preserves' f₀ omitter hlen hne hmN hinv
      have h2 := ih (max (2 ^ d - 2) (cap - 1)) _ h1
      have hcapEq : max (2 ^ d - 2) (max (2 ^ d - 2) (cap - 1) - r) =
          max (2 ^ d - 2) (cap - (r + 1)) := by omega
      rwa [hcapEq] at h2

private theorem selfReduceRoundWord_preserves' {N B m d : Nat} (f₀ : Formula N) (omitter : Word → Word)
    (hlen : ∀ z, (omitter z).length = d)
    (hne : ∀ (xs : Fin d → Word), PairwiseDistinct xs →
      omitter (encodeTuple (List.ofFn xs)) ≠ charVec satWord xs)
    (hmN : m + 1 ≤ N) {st : Word} (hinv : FrontierInv' f₀ B (m + 1) (2 ^ d - 2) st) :
    FrontierInv' f₀ B m (2 ^ d - 2) (selfReduceRoundWord d omitter st) := by
  rcases hinv with ⟨hfd, har, hpk, hsat0⟩ | ⟨fs, hlenFs, hB, hsatEq, rfl⟩
  · left
    have hstay : selfReduceRoundWord d omitter st = st := by
      unfold selfReduceRoundWord; rw [hfd]; simp
    rw [hstay]
    exact ⟨hfd, har, hpk, hsat0⟩
  · unfold selfReduceRoundWord
    simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, List.replicate_succ]
    rw [expandFrontier_encodeTuple (2 ^ d - 2) (fs.map encodeBody) (by simpa using hlenFs)]
    let fs' : List (Formula m) := fs.flatMap (fun g => [g.restrict false, g.restrict true])
    have hmap' : (fs.map encodeBody).flatMap
        (fun b => [restrictBodyWord false b, restrictBodyWord true b]) = fs'.map encodeBody := by
      have hgen : ∀ gs : List (Formula (m + 1)),
          (gs.map encodeBody).flatMap (fun b => [restrictBodyWord false b, restrictBodyWord true b]) =
          (gs.flatMap (fun g => [g.restrict false, g.restrict true])).map encodeBody := by
        intro gs
        induction gs with
        | nil => rfl
        | cons g gs ih =>
            simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append,
              restrictBodyWord_encodeBody]
            exact congrArg
              (fun tl => encodeBody (g.restrict false) :: encodeBody (g.restrict true) :: tl) ih
      exact hgen fs
    rw [hmap']
    have hlenFs' : fs'.length ≤ 2 * (2 ^ d - 2) := by
      have hlen_flat : ∀ gs : List (Formula (m + 1)),
          (gs.flatMap (fun g => [g.restrict false, g.restrict true])).length = 2 * gs.length := by
        intro gs
        induction gs with
        | nil => rfl
        | cons _ gs ih => simp [ih]; omega
      have hlenEq := hlen_flat fs
      dsimp only [fs']
      omega
    have hB' : ∀ g ∈ fs', (encodeBody g).length ≤ B := by
      intro g hg
      simp only [fs', List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with ⟨f, hf, rfl | rfl⟩
      · exact Nat.le_trans (encodeBody_restrict_length_le f false) (hB f hf)
      · exact Nat.le_trans (encodeBody_restrict_length_le f true) (hB f hf)
    have hsat' : fs'.any sat = sat f₀ := by
      rw [← hsatEq]
      have hgen : ∀ gs : List (Formula (m + 1)),
          (gs.flatMap (fun g => [g.restrict false, g.restrict true])).any sat = gs.any sat := by
        intro gs
        induction gs with
        | nil => rfl
        | cons g gs ih =>
            simp only [List.flatMap_cons, List.any_append, List.any_cons, List.any_nil,
              Bool.or_false, ih]
            rfl
      exact hgen fs
    have hexp_inv : FrontierInv' f₀ B m (2 * (2 ^ d - 2))
        (pairWord [] (pairWord (List.replicate m true) (encodeTuple (fs'.map encodeBody)))) :=
      Or.inr ⟨fs', hlenFs', hB', hsat', rfl⟩
    have hpr := pruneRepeat_preserves' f₀ omitter hlen hne (by omega) (2 ^ d - 2) (2 * (2 ^ d - 2)) _ hexp_inv
    have hcap_eq : max (2 ^ d - 2) (2 * (2 ^ d - 2) - (2 ^ d - 2)) = 2 ^ d - 2 := by omega
    rwa [hcap_eq] at hpr

/-- Safe length-capped `CorePolyTimeFn` loop helper: clamps the state to `[]` whenever its length
exceeds a linear cap `C * (x.length + 1)` (represented in unary by `capWord x`). On valid inputs
satisfying `FrontierInv'`, the cap is never triggered! -/
private def guardedRound (d : Nat) (omitter : Word → Word) (st cap : Word) : Word :=
  let nxt := selfReduceRoundWord d omitter st
  if nxt.length ≤ cap.length then nxt else []

/-- `guardedRound d omitter` is computable in `CorePolyTimeFn`. -/
private theorem core_guardedRound (d : Nat) (omitter : Word → Word) (homit : CorePolyTimeFn omitter)
    (hlen : ∀ z, (omitter z).length = d) :
    CorePolyTimeFn (fun p : Word => guardedRound d omitter (fstWord p) (sndWord p)) := by
  have hnxt := core_comp (core_selfReduceRoundWord d omitter homit hlen) core_fst
  have hle := core_comp core_lenLe (core_pair hnxt core_snd)
  have hite := core_ite hle hnxt (core_const [])
  refine CorePolyTimeFn.of_eq hite (fun p => ?_)
  dsimp only [guardedRound]
  rw [fstWord_pairWord, sndWord_pairWord]
  by_cases h : (selfReduceRoundWord d omitter (fstWord p)).length ≤ (sndWord p).length <;> simp [h]

/-- **Flagship Theorem 3a (`bks95_sat_pmc_implies_inP`):**
For every `d ≥ 1`, if `SATCertificate.satWord` belongs to `P-mc(d)` (`InPMc d`), then
`SATCertificate.satWord` is decidable in deterministic polynomial time (`InP`). -/
theorem bks95_sat_pmc_implies_inP {d : Nat} (hd : 1 ≤ d) :
    InPMc d satWord → InP satWord := by
  intro hpmc
  by_cases hd1 : d = 1
  · subst hd1
    exact (inP_iff_inPVerbose_one (by omega : 1 ≤ 1) satWord).mpr hpmc
  have hd2 : 2 ≤ d := by omega
  have hcap_pos : 1 ≤ 2 ^ d - 2 := by
    have : 4 ≤ 2 ^ d := by
      calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd2
    omega
  rcases hpmc with ⟨g, hg, hverb⟩
  let omitter := omitFromVerbose d g
  have homit : CorePolyTimeFn omitter := core_omitFromVerbose d hg
  have homit_len : ∀ z, (omitter z).length = d := omitFromVerbose_length d g
  have homit_ne : ∀ (xs : Fin d → Word), PairwiseDistinct xs →
      omitter (encodeTuple (List.ofFn xs)) ≠ charVec satWord xs :=
    fun xs hdist => omitFromVerbose_ne_charVec hverb xs hdist
  -- Linear state-length cap: `capLen(x) = (4 * (2 ^ d - 2) + 8) * (x.length + 1) + 64`.
  let K : Nat := 4 * (2 ^ d - 2) + 8
  let capWord (x : Word) : Word :=
    List.replicate (K * (x.length + 1) + 64) true
  have hcapWord : CorePolyTimeFn capWord := by
    have honeX : CorePolyTimeFn (fun x : Word => List.replicate (x.length + 1) true) :=
      core_consBit_of (CorePolyTimeFn.of_eq (core_comp core_negateWord core_zeroOfLen)
        (fun x => by simp [negateWord])) true
    have hmul : ∀ c : Nat, CorePolyTimeFn (fun x : Word => List.replicate (c * (x.length + 1)) true) := by
      intro c
      induction c with
      | zero => exact CorePolyTimeFn.of_eq (core_const []) (fun _ => by simp)
      | succ c ih =>
          refine CorePolyTimeFn.of_eq (core_append honeX ih) (fun x => ?_)
          rw [← List.replicate_add, Nat.succ_mul, Nat.add_comm]
    refine CorePolyTimeFn.of_eq (core_append (hmul K) (core_const (List.replicate 64 true))) (fun x => ?_)
    rw [← List.replicate_add]
  have hsp := core_splitUnaryWord
  have hinit : CorePolyTimeFn (fun x : Word =>
      let sp := splitUnaryWord x
      let nUnary := fstWord (sndWord sp)
      let body := sndWord (sndWord sp)
      pairWord [] (pairWord nUnary (encodeTuple [body]))) :=
    core_pair (core_const [])
      (core_pair (core_fst_of (core_snd_of hsp))
        (core_pair (core_snd_of (core_snd_of hsp)) (core_const [])))
  have hstep : CorePolyTimeFn (fun p : Word =>
      guardedRound d omitter (fstWord (sndWord p)) (capWord (sndWord (sndWord p)))) :=
    CorePolyTimeFn.of_eq
      (core_comp (core_guardedRound d omitter homit homit_len)
        (core_pair (core_fst_of core_snd) (core_comp hcapWord (core_snd_of core_snd))))
      (fun p => by simp)
  have hloop : CorePolyTimeFn (fun x : Word =>
      let sp := splitUnaryWord x
      let nUnary := fstWord (sndWord sp)
      let body := sndWord (sndWord sp)
      nUnary.foldl (fun st _ => guardedRound d omitter st (capWord x))
        (pairWord [] (pairWord nUnary (encodeTuple [body])))) := by
    refine core_loopBits_bounded (core_fst_of (core_snd_of hsp)) hinit hstep
      (fun x st => st.length ≤ K * (x.length + 1) + 64)
      (K + 64) 1
      (fun x => by
        have hn : (fstWord (sndWord (splitUnaryWord x))).length ≤ x.length := by
          unfold splitUnaryWord
          cases hp : parseUnary x with
          | none => simp
          | some p =>
              rcases p with ⟨n, tail⟩
              have hx := congrArg List.length (parseUnary_sound hp)
              simp [unary] at hx ⊢; omega
        have hb : (sndWord (sndWord (splitUnaryWord x))).length ≤ x.length := by
          unfold splitUnaryWord
          cases hp : parseUnary x with
          | none => simp
          | some p =>
              rcases p with ⟨n, tail⟩
              have hx := congrArg List.length (parseUnary_sound hp)
              simp [unary] at hx ⊢; omega
        simp only [encodeTuple, pairWord_length, List.length_nil]
        have hK : 8 ≤ K := by dsimp only [K]; omega
        have hmul : 8 * (x.length + 1) ≤ K * (x.length + 1) := Nat.mul_le_mul_right _ hK
        omega)
      (fun x _ st hst => by
        refine ⟨?_, ?_⟩
        · simp only [Nat.pow_one]
          have : (K + 64) * (x.length + 1) = K * (x.length + 1) + 64 * (x.length + 1) :=
            Nat.add_mul K 64 (x.length + 1)
          omega
        · dsimp only [guardedRound]
          by_cases h : (selfReduceRoundWord d omitter st).length ≤ (capWord x).length
          · simp only [h, ↓reduceIte]
            simpa [capWord] using h
          · simp [h])
  have hdec :=
    core_ite core_validFormulaWord
      (core_ite (core_eq (core_fst_of hloop) (core_const [true])) (core_const [true])
        (core_comp (core_evalFrontier0 (2 ^ d - 2)) (core_snd_of (core_snd_of hloop))))
      (core_const [false])
  rw [inP_iff_corePolyTimeFn]
  refine CorePolyTimeFn.of_eq hdec (fun x => ?_)
  by_cases hval : validFormulaWord x = true
  · simp only [hval, List.head?_cons, beq_self_eq_true, ↓reduceIte]
    have hsome := (validFormulaWord_iff x).mp hval
    cases hd : decodeFormula x with
    | none => simp [hd] at hsome
    | some sf =>
        rcases sf with ⟨N, f₀⟩
        have hx : x = encodeFormula f₀ := decodeFormula_sound hd
        have hsat_x : satWord x = sat f₀ := by rw [hx, satWord_encodeFormula]
        have hsp_eq : splitUnaryWord x =
            pairWord [true] (pairWord (List.replicate N true) (encodeBody f₀)) := by
          unfold splitUnaryWord
          rw [hx, encodeFormula, parseUnary_append]
        have hN_le : N ≤ x.length := by
          rw [hx, encodeFormula, List.length_append, unary_length]; omega
        have hB_le : (encodeBody f₀).length ≤ x.length := by
          rw [hx, encodeFormula, List.length_append]; omega
        have hloop_inv : ∀ (r : Nat) (st : Word), r ≤ N →
            FrontierInv' f₀ x.length r (2 ^ d - 2) st →
            st.length ≤ (capWord x).length →
            FrontierInv' f₀ x.length 0 (2 ^ d - 2)
              ((List.replicate r true).foldl (fun s _ => guardedRound d omitter s (capWord x)) st) := by
          intro r
          induction r with
          | zero => intro st _ hinv _; exact hinv
          | succ r ih =>
              intro st hrN hinv hstLen
              rw [List.replicate_succ, List.foldl_cons]
              have hnext_inv := selfReduceRoundWord_preserves' f₀ omitter homit_len homit_ne hrN hinv
              have hnext_len : (selfReduceRoundWord d omitter st).length ≤ (capWord x).length := by
                rcases hinv with ⟨hfd, _, _, _⟩ | ⟨fs, _, _, _, rfl⟩
                · have hstay : selfReduceRoundWord d omitter st = st := by
                    unfold selfReduceRoundWord; rw [hfd]; simp
                  rw [hstay]; exact hstLen
                · rcases hnext_inv with ⟨hfd', _, _, _⟩ | ⟨fs', hlenFs', hB', _, heq'⟩
                  · have hpr_len : ∀ (k : Nat) (s : Word),
                        (fstWord s = [true] → s.length ≤ (capWord x).length) →
                        (fstWord s = [] → (fstWord (sndWord s)).length ≤ x.length) →
                        (fstWord (pruneRepeat d omitter k s) = [true] →
                          (pruneRepeat d omitter k s).length ≤ (capWord x).length) := by
                      intro k
                      induction k with
                      | zero => intro s h1 _ hfd1; exact h1 hfd1
                      | succ k ihk =>
                          intro s h1 h2 hfd1
                          apply ihk (pruneOnceWord d omitter s) _ _ hfd1
                          · intro hfd2
                            unfold pruneOnceWord at hfd2 ⊢
                            cases hf0 : fstWord s with
                            | cons a as =>
                                simp only [hf0, List.isEmpty_cons, Bool.not_false, ↓reduceIte] at hfd2 ⊢
                                exact h1 (by simpa [hf0] using hfd2)
                            | nil =>
                                simp only [hf0, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
                                  ↓reduceIte] at hfd2 ⊢
                                split_ifs at hfd2 ⊢ with hlen1 hk0
                                · simp only [pairWord_length, List.length_cons, List.length_nil,
                                    capWord, List.length_replicate]
                                  have har := h2 hf0
                                  have hK : 8 ≤ K := by dsimp only [K]; omega
                                  have hmul : 8 * (x.length + 1) ≤ K * (x.length + 1) :=
                                    Nat.mul_le_mul_right _ hK
                                  omega
                                · simp at hfd2
                                · simp [hf0] at hfd2
                          · intro hfd2
                            unfold pruneOnceWord at hfd2 ⊢
                            cases hf0 : fstWord s with
                            | cons a as =>
                                simp only [hf0, List.isEmpty_cons, Bool.not_false, ↓reduceIte] at hfd2 ⊢
                                cases hfd2
                            | nil =>
                                simp only [hf0, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
                                  ↓reduceIte] at hfd2 ⊢
                                split_ifs at hfd2 ⊢ with hlen1 hk0
                                · simp at hfd2
                                · simpa using h2 hf0
                                · exact h2 hf0
                    have hs_eq : selfReduceRoundWord d omitter
                        (pairWord [] (pairWord (List.replicate (r + 1) true) (encodeTuple (fs.map encodeBody)))) =
                        pruneRepeat d omitter (2 ^ d - 2)
                          (pairWord [] (pairWord (List.replicate r true)
                            (expandFrontier (2 ^ d - 2) (encodeTuple (fs.map encodeBody))))) := by
                      simp [selfReduceRoundWord, List.replicate_succ]
                    rw [hs_eq] at hfd' ⊢
                    exact hpr_len (2 ^ d - 2) _ (fun h => by simp at h)
                      (fun _ => by simp; omega) hfd'
                  · rw [heq']
                    have henc := encodeTuple_length_le_of_bound (fs'.map encodeBody) x.length (by
                      intro w hw
                      rcases List.mem_map.mp hw with ⟨g, hg, rfl⟩
                      exact hB' g hg)
                    rw [List.length_map] at henc
                    simp only [pairWord_length, List.length_nil, List.length_replicate, capWord,
                      List.length_replicate]
                    have h1 : fs'.length * (2 * x.length + 4) ≤ (2 ^ d - 2) * (2 * x.length + 4) :=
                      Nat.mul_le_mul_right _ hlenFs'
                    have h2 : (2 ^ d - 2) * (2 * x.length + 4) ≤ (4 * (2 ^ d - 2)) * (x.length + 1) := by
                      have : 2 * x.length + 4 ≤ 4 * (x.length + 1) := by omega
                      calc (2 ^ d - 2) * (2 * x.length + 4)
                          ≤ (2 ^ d - 2) * (4 * (x.length + 1)) := Nat.mul_le_mul_left _ this
                        _ = 4 * (2 ^ d - 2) * (x.length + 1) := by rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ d - 2) 4]
                    have h3 : 4 * (2 ^ d - 2) * (x.length + 1) + 8 * (x.length + 1) = K * (x.length + 1) := by
                      dsimp only [K]; rw [Nat.add_mul]
                    omega
              have hguard : guardedRound d omitter st (capWord x) = selfReduceRoundWord d omitter st := by
                dsimp only [guardedRound]; simp [hnext_len]
              rw [hguard]
              exact ih _ (by omega) hnext_inv hnext_len
        have hst0_inv : FrontierInv' f₀ x.length N (2 ^ d - 2)
            (pairWord [] (pairWord (List.replicate N true) (encodeTuple [encodeBody f₀]))) := by
          right
          refine ⟨[f₀], hcap_pos, ?_, by simp, rfl⟩
          intro g hg
          rcases List.mem_singleton.mp hg with rfl
          exact hB_le
        have hst0_len : (pairWord [] (pairWord (List.replicate N true)
            (encodeTuple [encodeBody f₀]))).length ≤ (capWord x).length := by
          simp only [encodeTuple, pairWord_length, List.length_nil,
            List.length_replicate, capWord]
          have hK : 8 ≤ K := by dsimp only [K]; omega
          have hmul : 8 * (x.length + 1) ≤ K * (x.length + 1) := Nat.mul_le_mul_right _ hK
          omega
        simp only [hsp_eq, fstWord_pairWord, sndWord_pairWord]
        have hfinal := hloop_inv N _ (Nat.le_refl N) hst0_inv hst0_len
        rcases hfinal with ⟨hfd, _, _, hsat0⟩ | ⟨fs, hlenFs, _, hsatEq, heq⟩
        · simp [hfd, hsat_x, hsat0]
        · rw [heq, fstWord_pairWord, sndWord_pairWord, sndWord_pairWord]
          rw [evalFrontier0_encodeTuple (2 ^ d - 2) (fs.map encodeBody) (by simpa using hlenFs)]
          have hany : (fs.map encodeBody).any evalFormula0Word = fs.any sat := by
            rw [List.any_map]
            congr 1
            funext g
            exact evalFormula0Word_encodeBody g
          rw [hany, hsatEq, hsat_x]
          simp
  · have hvalF : validFormulaWord x = false := Bool.eq_false_iff.mpr hval
    have hnone : decodeFormula x = none := by
      cases hd : decodeFormula x with
      | none => rfl
      | some sf =>
          have htrue := (validFormulaWord_iff x).mpr (by simp [hd])
          exact absurd htrue hval
    rw [satWord_malformed hnone]
    simp [hvalF]

/-! ## Section 4: Flagship BKS95 Collapse Corollaries (`P-verbose`, `PF`, and `P = NP`) -/

/-- **Flagship Theorem 3b (`bks95_sat_verbose_implies_inP`):**
For every `d ≥ 1` and `k < 2 ^ d`, if `SATCertificate.satWord` lies in `P-verbose(d, k)`, then
`SATCertificate.satWord` lies in `P`. -/
theorem bks95_sat_verbose_implies_inP {d k : Nat} (hd : 1 ≤ d) (hk : k < 2 ^ d) :
    InPVerbose d k satWord → InP satWord := by
  intro hv
  have hpmc : InPMc d satWord := inPVerbose_mono_k (Nat.le_sub_one_of_lt hk) hv
  exact bks95_sat_pmc_implies_inP hd hpmc

/-- **Flagship Theorem 3c (`bks95_sat_freq_implies_inP`):**
For every `1 ≤ m ≤ d`, if `SATCertificate.satWord` belongs to `PF(m, d)`, then
`SATCertificate.satWord` belongs to `P`. -/
theorem bks95_sat_freq_implies_inP {m d : Nat} (hm : 1 ≤ m) (hmd : m ≤ d) :
    InPFreq m d satWord → InP satWord := by
  intro hfreq
  have hpmc : InPMc d satWord := inPFreq_implies_inPMc hm hmd hfreq
  exact bks95_sat_pmc_implies_inP (Nat.le_trans hm hmd) hpmc

/-- **Flagship Theorem 3d (`bks95_np_in_pmc_implies_P_eq_NP`):**
If every `InNP` language belongs to `P-mc(d)` for some `d ≥ 1`, then `NP ⊆ P`
(`∀ L, InNP L → InP L`). -/
theorem bks95_np_in_pmc_implies_P_eq_NP {d : Nat} (hd : 1 ≤ d)
    (h : ∀ L : Word → Bool, InNP L → InPMc d L) :
    ∀ L : Word → Bool, InNP L → InP L := by
  have hsatP : InP satWord := bks95_sat_pmc_implies_inP hd (h satWord inBM_NP_satWord)
  intro L hL
  rcases inBM_NP_cookLevin_reduction hL with ⟨r, hr, hred⟩
  exact inP_of_manyOneRed ⟨r, hr, hred⟩ hsatP

/-- **Flagship Theorem 3e (`bks95_np_in_freq_implies_P_eq_NP`):**
If every `InNP` language belongs to `PF(m, d)` for some `1 ≤ m ≤ d`, then `NP ⊆ P`
(`∀ L, InNP L → InP L`). -/
theorem bks95_np_in_freq_implies_P_eq_NP {m d : Nat} (hm : 1 ≤ m) (hmd : m ≤ d)
    (h : ∀ L : Word → Bool, InNP L → InPFreq m d L) :
    ∀ L : Word → Bool, InNP L → InP L :=
  bks95_np_in_pmc_implies_P_eq_NP (Nat.le_trans hm hmd)
    (fun L hL => inPFreq_implies_inPMc hm hmd (h L hL))

/-- Contrapositive form: if `satWord ∉ InP`, then `satWord ∉ InPMc d` for all `d ≥ 1` and
`satWord ∉ InPFreq m d` for all `1 ≤ m ≤ d`. -/
theorem bks95_sat_not_inP_implies_not_approximable (hnotP : ¬ InP satWord) :
    (∀ d, 1 ≤ d → ¬ InPMc d satWord) ∧
    (∀ m d, 1 ≤ m → m ≤ d → ¬ InPFreq m d satWord) ∧
    (∀ d k, 1 ≤ d → k < 2 ^ d → ¬ InPVerbose d k satWord) :=
  ⟨fun _ hd h => hnotP (bks95_sat_pmc_implies_inP hd h),
   fun _ _ hm hmd h => hnotP (bks95_sat_freq_implies_inP hm hmd h),
   fun _ _ hd hk h => hnotP (bks95_sat_verbose_implies_inP hd hk h)⟩

/-! ## Section 5: Sharpness Theorems and Executable Witnesses -/

/-- **Sharpness 1 (`inPFreq_zero_trivial`):**
Every language `A : Word → Bool` (including undecidable languages) lies in `PF(0, n)` for every
`n : Nat`, showing that the lower threshold `m ≥ 1` in `bks95_sat_freq_implies_inP` is exact. -/
theorem inPFreq_zero_trivial (n : Nat) (A : Word → Bool) : InPFreq 0 n A := by
  refine ⟨fun _ => List.replicate n false, core_const (List.replicate n false), fun _ _ => ?_⟩
  exact ⟨List.length_replicate, Nat.zero_le _⟩

/-- **Sharpness 2 (`inPVerbose_full_trivial`):**
Every language `A : Word → Bool` lies in `P-verbose(n, 2 ^ n)` for every `n : Nat`, showing that
the bound `k ≤ 2 ^ n - 1` (`P-mc(n)`) in `bks95_sat_verbose_implies_inP` is exact. -/
theorem inPVerbose_full_trivial (n : Nat) (A : Word → Bool) : InPVerbose n (2 ^ n) A := by
  refine ⟨fun _ => encodeTuple (allBitVecs n), core_const (encodeTuple (allBitVecs n)),
    fun xs _ => ?_⟩
  rw [decodeTuple_encodeTuple]
  exact ⟨Nat.le_of_eq (allBitVecs_length n), (mem_allBitVecs_iff n _).mpr (by simp [charVec])⟩

/-- **Sharpness 3 (`bks95_hamming_diameter_tight_3_2`):**
At `(m, n) = (2, 3)`, the general upper bound `2 * (n - m) = 2` from `bks95_hamming_diameter_le_2e`
is attained with equality by two distinct languages that are both `(2, 3)`-frequency-consistent
with the constant predictor `fun _ => [false, false, false]`. -/
theorem bks95_hamming_diameter_tight_3_2 :
    ∃ (f : Word → Word) (v w : Word → Bool),
      FreqConsistent f 2 3 v ∧ FreqConsistent f 2 3 w ∧
      (∃ x₁ x₂ : Word, x₁ ≠ x₂ ∧ v x₁ ≠ w x₁ ∧ v x₂ ≠ w x₂) ∧
      (∀ x : Word, v x ≠ w x → x = [false] ∨ x = [true]) := by
  let f : Word → Word := fun _ => [false, false, false]
  let v : Word → Bool := fun x => decide (x = [false])
  let w : Word → Bool := fun x => decide (x = [true])
  have hcons_sing : ∀ (a : Word), FreqConsistent f 2 3 (fun x => decide (x = a)) := by
    intro a xs hdist
    refine ⟨rfl, ?_⟩
    simp only [f, charVec, List.ofFn_succ, List.ofFn_zero, listHammingAgree]
    by_cases h0 : xs 0 = a
    · have h1 : xs 1 ≠ a := fun h => by
        have heq := hdist (h0.trans h.symm)
        exact absurd heq (by decide)
      have h2 : xs 2 ≠ a := fun h => by
        have heq := hdist (h0.trans h.symm)
        exact absurd heq (by decide)
      simp [h0, h1, h2]
    · by_cases h1 : xs 1 = a
      · have h2 : xs 2 ≠ a := fun h => by
          have heq := hdist (h1.trans h.symm)
          exact absurd heq (by decide)
        simp [h0, h1, h2]
      · by_cases h2 : xs 2 = a <;> simp [h0, h1, h2]
  refine ⟨f, v, w, hcons_sing [false], hcons_sing [true],
    ⟨[false], [true], by decide, by decide, by decide⟩, fun x hne => ?_⟩
  by_cases h1 : x = [false]
  · exact Or.inl h1
  · by_cases h2 : x = [true]
    · exact Or.inr h2
    · exfalso; apply hne; simp [v, w, h1, h2]

/-- Executable `decide` witness verifying exact Hamming-ball cardinalities `hammingBallSize n e`
and strict domination `hammingBallSize n e < 2 ^ n` for `e < n`. -/
theorem bks95_witness_hammingBallSize :
    hammingBallSize 3 1 = 4 ∧ hammingBallSize 4 1 = 5 ∧ hammingBallSize 5 2 = 16 ∧
    hammingBallSize 3 1 < 2 ^ 3 ∧ 2 * hammingBallSize 5 2 = 2 ^ 5 := by
  decide

/-- Executable `decide` witness verifying the `d = 2` (`2 ^ 2 - 1 = 3` frontier formulas)
arity-lifted disjunctive query encoding and variable-0 restriction on concrete `Formula 2`
instances (`x₀`, `¬x₁`, `⊥`). -/
theorem bks95_witness_sat_pruning_primitives :
    let f₁ : Formula 2 := .var ⟨0, by omega⟩
    let f₂ : Formula 2 := .neg (.var ⟨1, by omega⟩)
    let f₃ : Formula 2 := .falsum
    validFormulaWord (encodeFormula (.falsum : Formula 0)) = true ∧
    validFormulaWord (encodeFormula (.var ⟨0, by omega⟩ : Formula 1)) = true ∧
    validFormulaWord [true, true] = false ∧
    restrictBodyWord true (encodeBody f₁) = encodeBody (f₁.restrict true) ∧
    restrictBodyWord false (encodeBody f₂) = encodeBody (f₂.restrict false) ∧
    evalFormula0Word (encodeBody ((f₁.restrict true).restrict false)) = true ∧
    evalFormula0Word (encodeBody ((f₁.restrict false).restrict true)) = false ∧
    sat (disjList [f₁, f₂, f₃]) = true ∧
    buildQueryWord 2 (List.replicate 2 true) [encodeBody f₁, encodeBody f₂, encodeBody f₃] ⟨0, by omega⟩ =
      encodeFormula (buildQueryFormula (d := 2) [f₁, f₂, f₃] ⟨0, by omega⟩) ∧
    buildQueryWord 2 (List.replicate 2 true) [encodeBody f₁, encodeBody f₂, encodeBody f₃] ⟨1, by omega⟩ =
      encodeFormula (buildQueryFormula (d := 2) [f₁, f₂, f₃] ⟨1, by omega⟩) := by
  decide

/-- Executable `decide` witness verifying `bitVecToNat` / `natToBitVec` round-trip and `maskHasBit`
incidence on all `d = 2` nonzero masks `1, 2, 3`. -/
theorem bks95_witness_mask_roundtrip :
    natToBitVec 2 1 = [true, false] ∧
    natToBitVec 2 2 = [false, true] ∧
    natToBitVec 2 3 = [true, true] ∧
    bitVecToNat [true, false] = 1 ∧
    bitVecToNat [false, true] = 2 ∧
    bitVecToNat [true, true] = 3 ∧
    maskHasBit 0 0 = true ∧ maskHasBit 1 0 = false ∧
    maskHasBit 0 1 = false ∧ maskHasBit 1 1 = true ∧
    maskHasBit 0 2 = true ∧ maskHasBit 1 2 = true := by
  decide

/-- Executable `decide` witness verifying the `n = 3, m = 2` Hamming-diameter `≤ 2` bound,
`leftCut` `PF(1, 2)` consistency on concrete distinct word pairs, and `d = 2` frontier pruning on
3-variable formulas (`Formula 3`). -/
theorem bks95_witness_diameter_leftCut_and_3var_pruning :
    let α : Nat → Bool := fun k => decide (k = 0)
    let pred12 (x y : Word) : Word := if lexLe x y then [true, false] else [false, true]
    let g₁ : Formula 3 := .var ⟨0, by omega⟩
    let g₂ : Formula 3 := .conj (.neg (.var ⟨1, by omega⟩)) (.var ⟨2, by omega⟩)
    let g₃ : Formula 3 := .falsum
    let fs3 : List (Formula 3) := [g₁, g₂, g₃]
    let constOmit : Word → Word := fun _ => [true, false]
    let st3 := pairWord [] (pairWord (List.replicate 3 true) (encodeTuple (fs3.map encodeBody)))
    -- (1) n = 3, m = 2 Hamming-diameter tightness:
    listHammingAgree [false, false, false] [true, false, false] = 2 ∧
    listHammingAgree [false, false, false] [false, true, false] = 2 ∧
    listHammingDist [true, false, false] [false, true, false] = 2 ∧
    -- (2) leftCut PF(1, 2) consistency on distinct word pairs:
    1 ≤ listHammingAgree (pred12 [false] [true]) [leftCut α [false], leftCut α [true]] ∧
    1 ≤ listHammingAgree (pred12 [true] [false]) [leftCut α [true], leftCut α [false]] ∧
    1 ≤ listHammingAgree (pred12 [true, false] [true, true])
      [leftCut α [true, false], leftCut α [true, true]] ∧
    -- (3) Concrete 3-variable frontier pruning (dropping slot 0 via `[true, false]` = mask 1):
    sat (disjList fs3) = true ∧
    sat (disjList (fs3.eraseIdx 0)) = true ∧
    fstWord (pruneOnceWord 2 constOmit st3) = [] ∧
    sndWord (sndWord (pruneOnceWord 2 constOmit st3)) =
      encodeTuple ([g₂, g₃].map encodeBody) := by
  decide

end PNP.BKS95SatCollapseAndSharpnessTheorem
