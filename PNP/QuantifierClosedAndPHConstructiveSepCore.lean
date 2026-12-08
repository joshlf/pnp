/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.ConstantSizeListRefuterCore

/-!
# Quantifier-Closed, PH, and Downward-Self-Reducible Constructive Separations (CJSW '24)

This module formalizes Section 5.1 and the downward self-reducibility foundations of Section 5.2
of Lijie Chen, Ce Jin, Rahul Santhanam, and R. Ryan Williams, *"Constructive Separations and Their
Consequences"*, *TheoretiCS* **3**:3 (2024), `doi:10.46298/theoretics.24.3` (Theorem 5.3,
Corollary 5.4, Sipser–Gács–Lautemann, and the DSR prefix-search engine used for Theorems 5.5–5.8).

## Architecture

1. **Section 1 — Paddability, Completeness, Quantifier Operators, and Finite-Patch Closure:**
   - Exact target-length paddability (`IsPaddable`), polynomial many-one reducibility
     (`PolyManyOneRed`), `D`-completeness (`IsCompleteIn`), complement class `coClass`, and
     polynomial existential/universal quantifier operators (`ExistsPolyOp`, `ForallPolyOp`).
   - Fixed-length padded reductions (`paddable_fixed_length_reduction`,
     `paddable_fixed_length_reduction_le`), complementation/reduction/finite-patch closure for
     `classOfRefuter rc` (`InP`, `InZPP`, `InBPP`).
2. **Section 2 — CJSW '24 Theorem 5.3 (Quantifier-Closed Classes):**
   - `QuantifierClosedClass` (closed under many-one reductions, `∧`, `∨`, `∃ poly`, `∀ poly`,
     without requiring `D = coD` so `NEXP` is covered honestly).
   - `cjsw24_thm53_quantifier_closed_constructive_sep`: for every `rc ∈ {P, ZPP, BPP}`, if `C ⊆ D`,
     `D` is quantifier-closed, and `D ⊈ C`, then every paddable `D`-complete language admits an
     `rc`-constructive separation from `C`.
3. **Section 3 — Concrete `PSPACE`, `EXP`, `NEXP`, `EXP^{NP}` & CJSW '24 Corollary 5.4:**
   - Concrete operational definitions of `InNP`, `InCoNP`, `InSigmaK`, `InPiK`, `InPH`,
     `InPSPACE` (Chandra–Kozen–Stockmeyer alternating polynomial-depth evaluation trees), `InEXP`
     (exponentially padded `OracleProg`), `InNEXP` (exponential-length witness `OracleProg`, with
     witness-concatenation closure `(∀ poly) InNEXP ⊆ InNEXP`), and `InEXPWithNP` (`EXP^{NP}`).
   - `cjsw24_cor54_constructive_sep`: all 12 pairs `{P, ZPP, BPP} × {PSPACE, EXP, NEXP, EXP^{NP}}`.
4. **Section 4 — Sipser–Gács–Lautemann & Downward Self-Reducibility Core:**
   - Pure-`Nat` Sipser–Gács–Lautemann random-shift covering (`inBPP_subset_inSigmaK2`), yielding
     `InBPP ⊆ InPSPACE`, `InEXP`, `InNEXP`, `InEXPWithNP`.
   - Concrete `IsDownwardSelfReducible`, minimal-length defect theorems
     (`dsr_agree_lt_of_no_defect`, `dsr_minimal_length_defect_is_error`,
     `dsr_defect_exists_of_disagreement`), `alg2Loop_false_step_implies_true_branch_false`, and
     polynomial-time length-first prefix decoding (`countTrues`, `decodeLen`,
     `polyTimeFn_countTruesUnary`) feeding `PNP.CountingAndParityConstructiveSepTheorem`.
-/

set_option autoImplicit false

namespace PNP.QuantifierClosedAndPHConstructiveSepCore

open scoped BigOperators
open PNP.ConstantSizeListRefuterCore

/-! ## Section 1: Paddability, Completeness, Quantifier Operators, and Finite-Patch Closure -/

/-- Exact target-length paddability of a language `L`: there is a polynomial-time padding map
`pad x m` with constant overhead `c₀` such that whenever `x.length + c₀ ≤ m`, `(pad x m).length = m`
and `L (pad x m) = L x`. -/
def IsPaddable (L : Lang) : Prop :=
  ∃ (pad : Word → Nat → Word) (c₀ : Nat),
    PolyTimeFn (fun z => pad (unpairWord z).1 (unpairWord z).2.length) ∧
    ∀ (x : Word) (m : Nat), x.length + c₀ ≤ m → (pad x m).length = m ∧ L (pad x m) = L x

/-- Polynomial-time many-one reducibility `M ≤_m^p L`. -/
def PolyManyOneRed (M L : Lang) : Prop :=
  ∃ f : Word → Word, PolyTimeFn f ∧ ∀ x : Word, M x = L (f x)

/-- Completeness of a language `L` for a complexity class `D` under `PolyManyOneRed`. -/
def IsCompleteIn (D : ComplexityClass) (L : Lang) : Prop :=
  D L ∧ ∀ M : Lang, D M → PolyManyOneRed M L

/-- Complement complexity class `coD`. -/
def coClass (D : ComplexityClass) : ComplexityClass :=
  fun L => D (compLang L)

/-- Polynomial existential quantifier operator `(∃ poly) D`. -/
def ExistsPolyOp (D : ComplexityClass) : ComplexityClass :=
  fun L => ∃ (L' : Lang) (p : PolyBound), D L' ∧
    ∀ x : Word, L x = true ↔ ∃ y : Word, y.length = p.eval x.length ∧ L' (pairWord x y) = true

/-- Polynomial universal quantifier operator `(∀ poly) D`. -/
def ForallPolyOp (D : ComplexityClass) : ComplexityClass :=
  fun L => ∃ (L' : Lang) (p : PolyBound), D L' ∧
    ∀ x : Word, L x = true ↔ ∀ y : Word, y.length = p.eval x.length → L' (pairWord x y) = true

/-- Complexity class corresponding to a `RefuterClass` (`P`, `ZPP`, `BPP`). -/
def classOfRefuter : RefuterClass → ComplexityClass
  | .P => InP
  | .ZPP => InZPP
  | .BPP => InBPP

/-- Every language in `InP` belongs to `classOfRefuter rc`. -/
theorem inP_subset_classOfRefuter (rc : RefuterClass) {L : Lang} (hL : InP L) :
    classOfRefuter rc L := by
  cases rc with
  | P => exact hL
  | ZPP => exact inP_subset_inZPP hL
  | BPP => exact inZPP_subset_inBPP (inP_subset_inZPP hL)

/-- `InZPP` is closed under complementation. -/
theorem inZPP_comp {L : Lang} (hL : InZPP L) : InZPP (compLang L) := by
  refine ⟨hL.2, ?_⟩
  have hcc : compLang (compLang L) = L := by funext x; simp [compLang]
  simpa [InCoRP, hcc] using hL.1

/-- `InBPP` is closed under complementation. -/
theorem inBPP_comp {L : Lang} (hL : InBPP L) : InBPP (compLang L) := by
  obtain ⟨p, q, hf, hp⟩ := hL
  refine ⟨.comp .notBit p, q, by simp [OracleProg.oracleFree, hf], fun x => ?_⟩
  have heq : coinAgreeCount (.comp .notBit p) x (q.eval x.length) (compLang L x) =
      coinAgreeCount p x (q.eval x.length) (L x) := by
    unfold coinAgreeCount; congr 1; ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, OracleProg.eval, compLang,
      wordToBool_singleton]
    cases wordToBool (p.eval emptyOracle (pairWord x (coinsWord r))) <;> cases L x <;> decide
  rw [heq]; exact hp x

/-- `classOfRefuter rc` is closed under complementation for every `rc ∈ {P, ZPP, BPP}`. -/
theorem classOfRefuter_comp (rc : RefuterClass) {L : Lang} (hL : classOfRefuter rc L) :
    classOfRefuter rc (compLang L) := by
  cases rc with
  | P => exact inP_comp hL
  | ZPP => exact inZPP_comp hL
  | BPP => exact inBPP_comp hL

/-- `InP` is closed under `PolyManyOneRed`. -/
theorem inP_red_closed {M L : Lang} (hred : PolyManyOneRed M L) (hL : InP L) : InP M := by
  obtain ⟨f, ⟨pf, hpf, ef⟩, hML⟩ := hred
  obtain ⟨pL, hpL, eL⟩ := hL
  exact ⟨.comp pL pf, by simp [OracleProg.oracleFree, hpf, hpL],
    fun x => by simp [OracleProg.eval, ef, eL, hML]⟩

/-- `InRP` is closed under `PolyManyOneRed`. -/
theorem inRP_red_closed {M L : Lang} (hred : PolyManyOneRed M L) (hL : InRP L) : InRP M := by
  obtain ⟨f, hf, hML⟩ := hred
  obtain ⟨p, q, hp_free, hp⟩ := hL
  obtain ⟨Bf, hBf⟩ := polyTimeFn_length_bound hf
  let q' : PolyBound := q.comp Bf
  have hcoins := polyTimeFn_takeLen polyTimeFn_snd
    (polyTimeFn_comp (polyTimeFn_polyBound_unary q) (polyTimeFn_comp hf polyTimeFn_fst))
  obtain ⟨p', hp'_free, ep'⟩ :=
    polyTimeFn_comp ⟨p, hp_free, fun _ => rfl⟩ (polyTimeFn_pair (polyTimeFn_comp hf polyTimeFn_fst) hcoins)
  refine ⟨p', q', hp'_free, fun x => ?_⟩
  have hle : q.eval (f x).length ≤ q'.eval x.length :=
    Nat.le_trans (q.eval_mono (hBf x)) (PolyBound.eval_comp_le q Bf x.length)
  have hcnt : coinAgreeCount p' x (q'.eval x.length) true =
      coinAgreeCount p (f x) (q.eval (f x).length) true *
        2 ^ (q'.eval x.length - q.eval (f x).length) := by
    have hfilt : (Finset.univ.filter fun r : Fin (q'.eval x.length) → Bool =>
        wordToBool (p'.eval emptyOracle (pairWord x (coinsWord r))) = true) =
        (Finset.univ.filter fun r : Fin (q'.eval x.length) → Bool =>
          wordToBool (p.eval emptyOracle (pairWord (f x) (coinsWord (prefixCoins hle r)))) = true) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [ep' (pairWord x (coinsWord r))]
      simp only [unpairWord_pairWord, unary_length, take_coinsWord_prefix hle r]
    unfold coinAgreeCount; rw [hfilt]
    exact card_filter_prefixCoins hle
      (fun u => wordToBool (p.eval emptyOracle (pairWord (f x) (coinsWord u))) = true)
  have hpow : 2 ^ (q'.eval x.length) =
      2 ^ (q.eval (f x).length) * 2 ^ (q'.eval x.length - q.eval (f x).length) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hle]
  rw [hML x]
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [hcnt, hpow]
    have := Nat.mul_le_mul_right (2 ^ (q'.eval x.length - q.eval (f x).length)) ((hp (f x)).1 hx)
    simpa [Nat.mul_assoc] using this
  · rw [hcnt, (hp (f x)).2 hx, Nat.zero_mul]

/-- `InZPP` is closed under `PolyManyOneRed`. -/
theorem inZPP_red_closed {M L : Lang} (hred : PolyManyOneRed M L) (hL : InZPP L) : InZPP M := by
  obtain ⟨f, hf, hML⟩ := hred
  refine ⟨inRP_red_closed ⟨f, hf, hML⟩ hL.1, inRP_red_closed ⟨f, hf, fun x => ?_⟩ hL.2⟩
  simp [compLang, hML x]

/-- `InBPP` is closed under `PolyManyOneRed`. -/
theorem inBPP_red_closed {M L : Lang} (hred : PolyManyOneRed M L) (hL : InBPP L) : InBPP M := by
  obtain ⟨f, hf, hML⟩ := hred
  obtain ⟨p, q, hp_free, hp⟩ := hL
  obtain ⟨Bf, hBf⟩ := polyTimeFn_length_bound hf
  let q' : PolyBound := q.comp Bf
  have hcoins := polyTimeFn_takeLen polyTimeFn_snd
    (polyTimeFn_comp (polyTimeFn_polyBound_unary q) (polyTimeFn_comp hf polyTimeFn_fst))
  obtain ⟨p', hp'_free, ep'⟩ :=
    polyTimeFn_comp ⟨p, hp_free, fun _ => rfl⟩ (polyTimeFn_pair (polyTimeFn_comp hf polyTimeFn_fst) hcoins)
  refine ⟨p', q', hp'_free, fun x => ?_⟩
  have hle : q.eval (f x).length ≤ q'.eval x.length :=
    Nat.le_trans (q.eval_mono (hBf x)) (PolyBound.eval_comp_le q Bf x.length)
  have hcnt : coinAgreeCount p' x (q'.eval x.length) (M x) =
      coinAgreeCount p (f x) (q.eval (f x).length) (L (f x)) *
        2 ^ (q'.eval x.length - q.eval (f x).length) := by
    have hfilt : (Finset.univ.filter fun r : Fin (q'.eval x.length) → Bool =>
        wordToBool (p'.eval emptyOracle (pairWord x (coinsWord r))) = M x) =
        (Finset.univ.filter fun r : Fin (q'.eval x.length) → Bool =>
          wordToBool (p.eval emptyOracle (pairWord (f x) (coinsWord (prefixCoins hle r)))) =
            L (f x)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [ep' (pairWord x (coinsWord r)), hML x]
      simp only [unpairWord_pairWord, unary_length, take_coinsWord_prefix hle r]
    unfold coinAgreeCount; rw [hfilt]
    exact card_filter_prefixCoins hle
      (fun u => wordToBool (p.eval emptyOracle (pairWord (f x) (coinsWord u))) = L (f x))
  have hpow : 2 ^ (q'.eval x.length) =
      2 ^ (q.eval (f x).length) * 2 ^ (q'.eval x.length - q.eval (f x).length) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hle]
  rw [hcnt, hpow]
  have := Nat.mul_le_mul_right (2 ^ (q'.eval x.length - q.eval (f x).length)) (hp (f x))
  simpa [Nat.mul_assoc] using this

/-- `classOfRefuter rc` is closed under `PolyManyOneRed`. -/
theorem classOfRefuter_red_closed (rc : RefuterClass) {M L : Lang}
    (hred : PolyManyOneRed M L) (hL : classOfRefuter rc L) : classOfRefuter rc M := by
  cases rc with
  | P => exact inP_red_closed hred hL
  | ZPP => exact inZPP_red_closed hred hL
  | BPP => exact inBPP_red_closed hred hL

/-- Any finite-support language (supported on words of length `< N`) belongs to `InP`. -/
theorem inP_of_finite_support (L : Lang) (N : Nat) (hzero : ∀ x : Word, N ≤ x.length → L x = false) :
    InP L := by
  have haux : ∀ k : Nat, ∀ M : Lang, (∀ x, k ≤ x.length → M x = false) → InP M := by
    intro k; induction k with
    | zero =>
        intro M hM
        exact ⟨.const [false], rfl, fun x => by simp [OracleProg.eval, hM x (Nat.zero_le _)]⟩
    | succ k ih =>
        intro M hM
        have htrue : InP (fun x => M (true :: x)) :=
          ih (fun x => M (true :: x)) (fun x hx => hM (true :: x) (by simp; omega))
        have hfalse : InP (fun x => M (false :: x)) :=
          ih (fun x => M (false :: x)) (fun x hx => hM (false :: x) (by simp; omega))
        obtain ⟨pt, hpt, et⟩ := (inP_iff_polyTimeFn_indicator _).mp htrue
        obtain ⟨pf, hpf, ef⟩ := (inP_iff_polyTimeFn_indicator _).mp hfalse
        have hnil := polyTimeFn_eq polyTimeFn_id (polyTimeFn_const [])
        have htail := polyTimeFn_tailWord
        have hrec := polyTimeFn_ite polyTimeFn_headBit
          (polyTimeFn_comp ⟨pt, hpt, et⟩ htail) (polyTimeFn_comp ⟨pf, hpf, ef⟩ htail)
        obtain ⟨p, hp, ep⟩ := polyTimeFn_ite hnil (polyTimeFn_const [M []]) hrec
        refine ⟨p, hp, fun x => ?_⟩
        rw [ep x]; cases x with
        | nil => simp
        | cons b tl =>
            cases b with
            | true => cases h : M (true :: tl) <;> simp [wordToBool, h]
            | false => cases h : M (false :: tl) <;> simp [wordToBool, h]
  exact haux N L hzero

/-- Finite patching preserves `classOfRefuter rc`: if `L` agrees with `A ∈ classOfRefuter rc` on
all words of length `≥ N`, then `L ∈ classOfRefuter rc`. -/
theorem classOfRefuter_of_agree_ge (rc : RefuterClass) {L A : Lang} (N : Nat)
    (hA : classOfRefuter rc A) (hagree : ∀ x : Word, N ≤ x.length → L x = A x) :
    classOfRefuter rc L := by
  let diff : Lang := fun x => decide (x.length < N) && L x
  have hdiffP : InP diff := inP_of_finite_support diff N (fun x hx => by
    have : ¬ x.length < N := by omega
    simp [diff, this])
  obtain ⟨pd, hpd, ed⟩ := (inP_iff_polyTimeFn_indicator diff).mp hdiffP
  have hltN : PolyTimeFn (fun x => [decide (x.length < N)]) := by
    have hdrop := polyTimeFn_comp polyTimeFn_headBit
      (polyTimeFn_dropLen (polyTimeFn_const (unary N)) polyTimeFn_lenUnary)
    obtain ⟨p, hp, ep⟩ := hdrop
    refine ⟨p, hp, fun x => ?_⟩
    rw [ep x]; simp only [unary, List.length_replicate, List.drop_replicate]
    cases h : N - x.length <;> simp [wordToBool, List.replicate_succ] <;> omega
  have hltN_fst : PolyTimeFn (fun z => [decide ((unpairWord z).1.length < N)]) :=
    polyTimeFn_comp hltN polyTimeFn_fst
  cases rc with
  | P =>
      obtain ⟨pA, hpA, eA⟩ := (inP_iff_polyTimeFn_indicator A).mp hA
      obtain ⟨p, hp, ep⟩ := polyTimeFn_ite hltN ⟨pd, hpd, ed⟩ ⟨pA, hpA, eA⟩
      refine ⟨p, hp, fun x => ?_⟩
      rw [ep x]; by_cases hx : x.length < N
      · simp [hx, diff]
      · simp [hx, hagree x (by omega)]
  | ZPP =>
      have mkRP : ∀ (M B : Lang), InRP B → (∀ x, N ≤ x.length → M x = B x) → InRP M :=
        fun M B ⟨pB, q, hpB, hB⟩ hag => by
          have hMP : InP (fun x => decide (x.length < N) && M x) :=
            inP_of_finite_support _ N (fun x hx => by simp [show ¬ x.length < N by omega])
          obtain ⟨pM, hpM, eM⟩ := (inP_iff_polyTimeFn_indicator _).mp hMP
          obtain ⟨p', hp', ep'⟩ := polyTimeFn_ite hltN_fst
            (polyTimeFn_comp ⟨pM, hpM, eM⟩ polyTimeFn_fst) ⟨pB, hpB, fun _ => rfl⟩
          refine ⟨p', q, hp', fun x => ?_⟩
          by_cases hx : x.length < N
          · have hcnt : coinAgreeCount p' x (q.eval x.length) true =
                if M x then 2 ^ (q.eval x.length) else 0 := by
              unfold coinAgreeCount
              have heq : ∀ r : Fin (q.eval x.length) → Bool,
                  wordToBool (p'.eval emptyOracle (pairWord x (coinsWord r))) = M x := fun r => by
                rw [ep' (pairWord x (coinsWord r))]; simp [hx]
              cases hMx : M x <;> simp [heq, hMx, Fintype.card_pi]
            cases hMx : M x <;> simp [hcnt, hMx]
          · have hcnt : coinAgreeCount p' x (q.eval x.length) true =
                coinAgreeCount pB x (q.eval x.length) true := by
              unfold coinAgreeCount; congr 1; ext r
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [ep' (pairWord x (coinsWord r))]; simp [hx]
            rw [hcnt, hag x (by omega)]; exact hB x
      exact ⟨mkRP L A hA.1 hagree,
        mkRP (compLang L) (compLang A) hA.2 (fun x hx => by simp [compLang, hagree x hx])⟩
  | BPP =>
      obtain ⟨pA, q, hpA, hBPP⟩ := hA
      obtain ⟨p', hp', ep'⟩ := polyTimeFn_ite hltN_fst
        (polyTimeFn_comp ⟨pd, hpd, ed⟩ polyTimeFn_fst) ⟨pA, hpA, fun _ => rfl⟩
      refine ⟨p', q, hp', fun x => ?_⟩
      by_cases hx : x.length < N
      · have hcnt : coinAgreeCount p' x (q.eval x.length) (L x) = 2 ^ (q.eval x.length) := by
          unfold coinAgreeCount
          have heq : ∀ r : Fin (q.eval x.length) → Bool,
              wordToBool (p'.eval emptyOracle (pairWord x (coinsWord r))) = L x := fun r => by
            rw [ep' (pairWord x (coinsWord r))]; simp [hx, diff]
          simp [heq, Fintype.card_pi]
        omega
      · have hcnt : coinAgreeCount p' x (q.eval x.length) (L x) =
            coinAgreeCount pA x (q.eval x.length) (A x) := by
          unfold coinAgreeCount; congr 1; ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [ep' (pairWord x (coinsWord r)), hagree x (by omega)]; simp [hx]
        rw [hcnt]; exact hBPP x

/-- Infinitely many disagreeing lengths: if `L` is `D`-complete and `D ⊈ C`, then every `A ∈ C`
disagrees with `L` at arbitrarily large input lengths `n ≥ N`. -/
theorem exists_infinitely_many_disagreements {rc : RefuterClass} {D : ComplexityClass} {L A : Lang}
    (hsep : ¬ (∀ M : Lang, D M → classOfRefuter rc M)) (hcomp : IsCompleteIn D L)
    (hA : classOfRefuter rc A) :
    ∀ N : Nat, ∃ n ≥ N, ∃ y : Word, y.length = n ∧ L y ≠ A y := by
  intro N
  by_contra hnone; push Not at hnone
  have hagree : ∀ y : Word, N ≤ y.length → L y = A y := fun y hy => hnone y.length hy y rfl
  have hLC : classOfRefuter rc L := classOfRefuter_of_agree_ge rc N hA hagree
  exact hsep fun M hM => classOfRefuter_red_closed rc (hcomp.2 M hM) hLC

/-- **Fixed-Length Padded Reduction (on `(1^n, pref)` with `|pref| ≤ n`):**
Given a many-one reduction `M ≤_m^p L` and paddability of `L`, produces a polynomial-time
reduction `q : Word → Word` and strict polynomial `ℓ : StrictPoly` such that for all `n` and
`pref.length ≤ n`, `(q (pairWord (unary n) pref)).length = ℓ.eval n` and
`M (pairWord (unary n) pref) = L (q (pairWord (unary n) pref))`. -/
theorem paddable_fixed_length_reduction {M L : Lang} (hred : PolyManyOneRed M L)
    (hpad : IsPaddable L) :
    ∃ (q : Word → Word) (ℓ : StrictPoly),
      PolyTimeFn q ∧
      (∀ n pref, pref.length ≤ n → (q (pairWord (unary n) pref)).length = ℓ.eval n) ∧
      (∀ n pref, pref.length ≤ n → M (pairWord (unary n) pref) = L (q (pairWord (unary n) pref))) := by
  obtain ⟨f, hf, hML⟩ := hred
  obtain ⟨pad, c₀, hpad_poly, hpad_spec⟩ := hpad
  obtain ⟨Bf, hBf⟩ := polyTimeFn_length_bound hf
  let inB : PolyBound := ((PolyBound.const 3).mul (PolyBound.linear 1)).add (PolyBound.const 2)
  let ℓ : StrictPoly := StrictPoly.ofPolyBound ((Bf.comp inB).add (PolyBound.const c₀))
  let q : Word → Word := fun u => pad (f u) (ℓ.eval (unpairWord u).1.length)
  have hq_eq : PolyTimeFn q := by
    obtain ⟨p, hp, ep⟩ := polyTimeFn_comp hpad_poly
      (polyTimeFn_pair hf (polyTimeFn_comp ℓ.unary_poly polyTimeFn_fst))
    exact ⟨p, hp, fun u => by simpa [q, unary_length] using ep u⟩
  refine ⟨q, ℓ, hq_eq, fun n pref hpref => ?_, fun n pref hpref => ?_⟩
  · have hulen : (pairWord (unary n) pref).length ≤ inB.eval n := by
      rw [pairWord_length, unary_length]
      have h3n : 3 * n ≤ ((PolyBound.const 3).mul (PolyBound.linear 1)).eval n := by
        rw [← PolyBound.eval_mul]
        exact Nat.mul_le_mul (PolyBound.le_const_eval 3 n) (PolyBound.le_linear_one n)
      have hc2 := PolyBound.le_const_eval 2 n
      have ha := PolyBound.eval_add_le ((PolyBound.const 3).mul (PolyBound.linear 1))
        (PolyBound.const 2) n
      dsimp only [inB]; omega
    have hflen : (f (pairWord (unary n) pref)).length + c₀ ≤ ℓ.eval n := by
      have h1 := Nat.le_trans (hBf _) (Nat.le_trans (Bf.eval_mono hulen) (PolyBound.eval_comp_le Bf inB n))
      have h2 := PolyBound.le_const_eval c₀ n
      have h3 := PolyBound.eval_add_le (Bf.comp inB) (PolyBound.const c₀) n
      dsimp only [ℓ, StrictPoly.ofPolyBound]; omega
    simpa [q] using (hpad_spec (f (pairWord (unary n) pref)) (ℓ.eval n) hflen).1
  · have hulen : (pairWord (unary n) pref).length ≤ inB.eval n := by
      rw [pairWord_length, unary_length]
      have h3n : 3 * n ≤ ((PolyBound.const 3).mul (PolyBound.linear 1)).eval n := by
        rw [← PolyBound.eval_mul]
        exact Nat.mul_le_mul (PolyBound.le_const_eval 3 n) (PolyBound.le_linear_one n)
      have hc2 := PolyBound.le_const_eval 2 n
      have ha := PolyBound.eval_add_le ((PolyBound.const 3).mul (PolyBound.linear 1))
        (PolyBound.const 2) n
      dsimp only [inB]; omega
    have hflen : (f (pairWord (unary n) pref)).length + c₀ ≤ ℓ.eval n := by
      have h1 := Nat.le_trans (hBf _) (Nat.le_trans (Bf.eval_mono hulen) (PolyBound.eval_comp_le Bf inB n))
      have h2 := PolyBound.le_const_eval c₀ n
      have h3 := PolyBound.eval_add_le (Bf.comp inB) (PolyBound.const c₀) n
      dsimp only [ℓ, StrictPoly.ofPolyBound]; omega
    rw [hML (pairWord (unary n) pref)]
    simpa [q] using (hpad_spec (f (pairWord (unary n) pref)) (ℓ.eval n) hflen).2.symm

/-- Fixed-length padded reduction for two reductions `M₁, M₂ ≤_m^p L` sharing a SINGLE common
strict polynomial length `ℓ : StrictPoly` on `(1^n, pref)` (`|pref| ≤ n`). -/
theorem paddable_common_length_two_reductions {M₁ M₂ L : Lang}
    (hred₁ : PolyManyOneRed M₁ L) (hred₂ : PolyManyOneRed M₂ L) (hpad : IsPaddable L) :
    ∃ (q₁ q₂ : Word → Word) (ℓ : StrictPoly),
      PolyTimeFn q₁ ∧ PolyTimeFn q₂ ∧
      (∀ n pref, pref.length ≤ n → (q₁ (pairWord (unary n) pref)).length = ℓ.eval n) ∧
      (∀ n pref, pref.length ≤ n → (q₂ (pairWord (unary n) pref)).length = ℓ.eval n) ∧
      (∀ n pref, pref.length ≤ n → M₁ (pairWord (unary n) pref) = L (q₁ (pairWord (unary n) pref))) ∧
      (∀ n pref, pref.length ≤ n → M₂ (pairWord (unary n) pref) = L (q₂ (pairWord (unary n) pref))) := by
  obtain ⟨r₁, ℓ₁, hr₁, hlen₁, hM₁⟩ := paddable_fixed_length_reduction hred₁ hpad
  obtain ⟨r₂, ℓ₂, hr₂, hlen₂, hM₂⟩ := paddable_fixed_length_reduction hred₂ hpad
  obtain ⟨pad, c₀, hpad_poly, hpad_spec⟩ := hpad
  let ℓ : StrictPoly := StrictPoly.ofPolyBound ((ℓ₁.bound.maxB ℓ₂.bound).add (PolyBound.const c₀))
  let q₁ : Word → Word := fun u => pad (r₁ u) (ℓ.eval (unpairWord u).1.length)
  let q₂ : Word → Word := fun u => pad (r₂ u) (ℓ.eval (unpairWord u).1.length)
  have hq₁ : PolyTimeFn q₁ := by
    obtain ⟨p, hp, ep⟩ := polyTimeFn_comp hpad_poly
      (polyTimeFn_pair hr₁ (polyTimeFn_comp ℓ.unary_poly polyTimeFn_fst))
    exact ⟨p, hp, fun u => by simpa [q₁, unary_length] using ep u⟩
  have hq₂ : PolyTimeFn q₂ := by
    obtain ⟨p, hp, ep⟩ := polyTimeFn_comp hpad_poly
      (polyTimeFn_pair hr₂ (polyTimeFn_comp ℓ.unary_poly polyTimeFn_fst))
    exact ⟨p, hp, fun u => by simpa [q₂, unary_length] using ep u⟩
  have hge₁ : ∀ n, ℓ₁.eval n + c₀ ≤ ℓ.eval n := fun n => by
    have h1 := Nat.le_trans (ℓ₁.eval_le n) (PolyBound.le_maxB_left ℓ₁.bound ℓ₂.bound n)
    have h2 := PolyBound.le_const_eval c₀ n
    have h3 := PolyBound.eval_add_le (ℓ₁.bound.maxB ℓ₂.bound) (PolyBound.const c₀) n
    dsimp only [ℓ, StrictPoly.ofPolyBound]; omega
  have hge₂ : ∀ n, ℓ₂.eval n + c₀ ≤ ℓ.eval n := fun n => by
    have h1 := Nat.le_trans (ℓ₂.eval_le n) (PolyBound.le_maxB_right ℓ₁.bound ℓ₂.bound n)
    have h2 := PolyBound.le_const_eval c₀ n
    have h3 := PolyBound.eval_add_le (ℓ₁.bound.maxB ℓ₂.bound) (PolyBound.const c₀) n
    dsimp only [ℓ, StrictPoly.ofPolyBound]; omega
  refine ⟨q₁, q₂, ℓ, hq₁, hq₂, ?_, ?_, ?_, ?_⟩
  · intro n pref hpref
    simpa [q₁] using (hpad_spec _ (ℓ.eval n) (by rw [hlen₁ n pref hpref]; exact hge₁ n)).1
  · intro n pref hpref
    simpa [q₂] using (hpad_spec _ (ℓ.eval n) (by rw [hlen₂ n pref hpref]; exact hge₂ n)).1
  · intro n pref hpref
    rw [hM₁ n pref hpref]
    simpa [q₁] using (hpad_spec _ (ℓ.eval n) (by rw [hlen₁ n pref hpref]; exact hge₁ n)).2.symm
  · intro n pref hpref
    rw [hM₂ n pref hpref]
    simpa [q₂] using (hpad_spec _ (ℓ.eval n) (by rw [hlen₂ n pref hpref]; exact hge₂ n)).2.symm

/-- Fixed-length padded reduction for all `|x| ≤ n` (`p_n : {0,1}^{≤ n} → {0,1}^{q(n)}` as in
CJSW '24 Theorem 5.5): maps `pairWord (unary n) x` to length `ℓ.eval n` preserving `M x = L (p_n x)`. -/
theorem paddable_fixed_length_reduction_le {M L : Lang} (hred : PolyManyOneRed M L)
    (hpad : IsPaddable L) :
    ∃ (pn : Word → Word) (ℓ : StrictPoly),
      PolyTimeFn pn ∧
      (∀ n x, x.length ≤ n → (pn (pairWord (unary n) x)).length = ℓ.eval n) ∧
      (∀ n x, x.length ≤ n → M x = L (pn (pairWord (unary n) x))) := by
  obtain ⟨f, hf, hML⟩ := hred
  have hred' : PolyManyOneRed (fun u => M (unpairWord u).2) L :=
    ⟨fun u => f (unpairWord u).2, polyTimeFn_comp hf polyTimeFn_snd, fun u => hML (unpairWord u).2⟩
  obtain ⟨q, ℓ, hq, hlen, hEq⟩ := paddable_fixed_length_reduction hred' hpad
  exact ⟨q, ℓ, hq, hlen, fun n x hx => by simpa using hEq n x hx⟩

/-! ## Section 2: CJSW '24 Theorem 5.3 — Quantifier-Closed Constructive Separations -/

/-- Closure bundle for a quantifier-closed complexity class `D` (CJSW '24 Theorem 5.3): closed
under polynomial many-one reductions, Boolean `∧` and `∨`, `(∃ poly) D ⊆ D`, and `(∀ poly) D ⊆ D`.
Does NOT assume `D = coD` (so `NEXP` satisfies this bundle honestly). -/
structure QuantifierClosedClass (D : ComplexityClass) : Prop where
  -- Closure under polynomial-time many-one reductions.
  red_closed : ∀ {M₁ M₂ : Lang}, PolyManyOneRed M₁ M₂ → D M₂ → D M₁
  -- Closure under pointwise conjunction.
  and_closed : ∀ {M₁ M₂ : Lang}, D M₁ → D M₂ → D (fun x => M₁ x && M₂ x)
  -- Closure under pointwise disjunction.
  or_closed : ∀ {M₁ M₂ : Lang}, D M₁ → D M₂ → D (fun x => M₁ x || M₂ x)
  -- Closure under polynomial existential quantification `(∃ poly) D ⊆ D`.
  exists_closed : ∀ {M : Lang}, ExistsPolyOp D M → D M
  -- Closure under polynomial universal quantification `(∀ poly) D ⊆ D`.
  forall_closed : ∀ {M : Lang}, ForallPolyOp D M → D M

/-- Prefix-testing predicate `pref <+: y` is polynomial-time decidable on `pairWord pref y`. -/
theorem inP_isPrefix : InP (fun z => decide ((unpairWord z).1 <+: (unpairWord z).2)) := by
  have hlen_le : PolyTimeFn (fun z => [decide ((unpairWord z).1.length ≤ (unpairWord z).2.length)]) := by
    have hdrop := polyTimeFn_comp polyTimeFn_notBit
      (polyTimeFn_dropLen (polyTimeFn_comp polyTimeFn_lenUnary polyTimeFn_fst)
        (polyTimeFn_comp polyTimeFn_lenUnary polyTimeFn_snd))
    obtain ⟨p, hp, ep⟩ := hdrop
    refine ⟨p, hp, fun z => ?_⟩
    rw [ep z]; simp only [unary, List.length_replicate, List.drop_replicate]
    cases h : (unpairWord z).1.length - (unpairWord z).2.length <;>
      simp [wordToBool, List.replicate_succ] <;> omega
  have htake_eq := polyTimeFn_eq (polyTimeFn_takeLen polyTimeFn_snd polyTimeFn_fst) polyTimeFn_fst
  obtain ⟨p, hp, ep⟩ := polyTimeFn_boolComb (· && ·) hlen_le htake_eq
  refine ⟨p, hp, fun z => ?_⟩
  rw [ep z]; simp only [wordToBool_singleton]
  have hiff : (unpairWord z).1 <+: (unpairWord z).2 ↔
      (unpairWord z).1.length ≤ (unpairWord z).2.length ∧
        (unpairWord z).2.take (unpairWord z).1.length = (unpairWord z).1 := by
    constructor
    · rintro ⟨t, ht⟩; rw [← ht]
      exact ⟨by simp, List.take_left' rfl⟩
    · rintro ⟨hle, htake⟩
      refine ⟨(unpairWord z).2.drop (unpairWord z).1.length, ?_⟩
      calc (unpairWord z).1 ++ (unpairWord z).2.drop (unpairWord z).1.length
            = (unpairWord z).2.take (unpairWord z).1.length ++
                (unpairWord z).2.drop (unpairWord z).1.length := by rw [htake]
        _ = (unpairWord z).2 := List.take_append_drop _ _
  cases h1 : decide ((unpairWord z).1 <+: (unpairWord z).2)
  · simp only [decide_eq_false_iff_not] at h1
    by_cases hle : (unpairWord z).1.length ≤ (unpairWord z).2.length
    · have hne : (unpairWord z).2.take (unpairWord z).1.length ≠ (unpairWord z).1 :=
        fun he => h1 (hiff.mpr ⟨hle, he⟩)
      simp [hle, beq_eq_false_iff_ne.mpr hne]
    · simp [hle]
  · simp only [decide_eq_true_eq] at h1
    obtain ⟨hle, htake⟩ := hiff.mp h1
    simp [hle, htake]

/-- **CJSW '24 Theorem 5.3 (Constructive Separations for Quantifier-Closed Classes):**
For any `rc ∈ {P, ZPP, BPP}` and any quantifier-closed class `D` with `C ⊆ D` and `D ⊈ C`,
every paddable `D`-complete language `L` has an `rc`-constructive separation of `L ∉ C`. -/
theorem cjsw24_thm53_quantifier_closed_constructive_sep
    (rc : RefuterClass) {D : ComplexityClass} {L : Lang}
    (hD : QuantifierClosedClass D)
    (hsub : ∀ A : Lang, classOfRefuter rc A → D A)
    (hsep : ¬ (∀ M : Lang, D M → classOfRefuter rc M))
    (hcomp : IsCompleteIn D L) (hpad : IsPaddable L) :
    ConstructiveSeparation rc L (classOfRefuter rc) := by
  classical
  intro A hA
  have hinf := exists_infinitely_many_disagreements hsep hcomp hA
  have hcompA_D : D (compLang A) := hsub (compLang A) (classOfRefuter_comp rc hA)
  let G1 : Lang := fun u =>
    let n := (unpairWord u).1.length
    let pref := (unpairWord u).2
    decide (∃ y : Word, y.length = n ∧ pref <+: y ∧ L y = true ∧ A y = false)
  let G0c : Lang := fun u =>
    let n := (unpairWord u).1.length
    let pref := (unpairWord u).2
    decide (∀ y : Word, y.length = n → pref <+: y → L y = true ∨ A y = false)
  let pLen : PolyBound := PolyBound.linear 1
  let sliceY : Word → Word := fun w => (unpairWord w).2.take (unpairWord (unpairWord w).1).1.length
  have hsliceY : PolyTimeFn sliceY :=
    polyTimeFn_takeLen polyTimeFn_snd (polyTimeFn_comp polyTimeFn_fst polyTimeFn_fst)
  have hprefP : InP (fun w => decide ((unpairWord (unpairWord w).1).2 <+: sliceY w)) :=
    inP_red_closed ⟨fun w => pairWord (unpairWord (unpairWord w).1).2 (sliceY w),
      polyTimeFn_pair (polyTimeFn_comp polyTimeFn_snd polyTimeFn_fst) hsliceY,
      fun w => by simp⟩ inP_isPrefix
  have hLslice : D (fun w => L (sliceY w)) := hD.red_closed ⟨sliceY, hsliceY, fun _ => rfl⟩ hcomp.1
  have hAslice : D (fun w => compLang A (sliceY w)) :=
    hD.red_closed ⟨sliceY, hsliceY, fun _ => rfl⟩ hcompA_D
  have hG1_D : D G1 := by
    apply hD.exists_closed
    refine ⟨fun w => decide ((unpairWord (unpairWord w).1).2 <+: sliceY w) &&
        (L (sliceY w) && compLang A (sliceY w)), pLen,
      hD.and_closed (hsub _ (inP_subset_classOfRefuter rc hprefP))
        (hD.and_closed hLslice hAslice), fun u => ?_⟩
    have hn_le : (unpairWord u).1.length ≤ pLen.eval u.length :=
      Nat.le_trans (unpairWord_fst_length_le u) (PolyBound.le_linear_one u.length)
    simp only [G1, decide_eq_true_eq, Bool.and_eq_true, compLang, Bool.not_eq_true',
      sliceY, unpairWord_pairWord]
    constructor
    · rintro ⟨y, hylen, hpr, hLy, hAy⟩
      refine ⟨y ++ List.replicate (pLen.eval u.length - (unpairWord u).1.length) false,
        by simp [hylen]; omega, ?_⟩
      have htake : (y ++ List.replicate (pLen.eval u.length - (unpairWord u).1.length) false).take
          (unpairWord u).1.length = y := List.take_left' hylen
      rw [htake]; exact ⟨hpr, hLy, hAy⟩
    · rintro ⟨z, hzlen, hpr, hLy, hAy⟩
      exact ⟨z.take (unpairWord u).1.length, by simp [hzlen]; omega, hpr, hLy, hAy⟩
  have hG0c_D : D G0c := by
    apply hD.forall_closed
    refine ⟨fun w => (!decide ((unpairWord (unpairWord w).1).2 <+: sliceY w)) ||
        (L (sliceY w) || compLang A (sliceY w)), pLen,
      hD.or_closed (hsub _ (inP_subset_classOfRefuter rc (inP_comp hprefP)))
        (hD.or_closed hLslice hAslice), fun u => ?_⟩
    have hn_le : (unpairWord u).1.length ≤ pLen.eval u.length :=
      Nat.le_trans (unpairWord_fst_length_le u) (PolyBound.le_linear_one u.length)
    simp only [G0c, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, compLang, sliceY, unpairWord_pairWord]
    constructor
    · intro hall z hzlen
      by_cases hpr : (unpairWord u).2 <+: z.take (unpairWord u).1.length
      · right; exact hall (z.take (unpairWord u).1.length) (by simp [hzlen]; omega) hpr
      · left; exact hpr
    · intro hall y hylen hpr
      have hz := hall (y ++ List.replicate (pLen.eval u.length - (unpairWord u).1.length) false)
        (by simp [hylen]; omega)
      have htake : (y ++ List.replicate (pLen.eval u.length - (unpairWord u).1.length) false).take
          (unpairWord u).1.length = y := List.take_left' hylen
      rw [htake] at hz
      rcases hz with hnot | hor
      · exact absurd hpr hnot
      · exact hor
  obtain ⟨q₁, q₂, ℓ, hq₁, hq₂, hlen₁, hlen₂, hM₁, hM₂⟩ :=
    paddable_common_length_two_reductions (hcomp.2 G1 hG1_D) (hcomp.2 G0c hG0c_D) hpad
  let R : TwoQueryReduction :=
    { q₁ := q₁, q₂ := q₂, comb := fun _ b₁ b₂ => b₁ || !b₂, ℓ := ℓ, hq₁ := hq₁, hq₂ := hq₂,
      hcomb := polyTimeFn_boolComb (fun b₁ b₂ => b₁ || !b₂)
        (polyTimeFn_comp polyTimeFn_headBit (polyTimeFn_comp polyTimeFn_fst polyTimeFn_snd))
        (polyTimeFn_comp polyTimeFn_headBit (polyTimeFn_comp polyTimeFn_snd polyTimeFn_snd)),
      hlen₁ := hlen₁, hlen₂ := hlen₂ }
  have hR_spec : ∀ n pref, pref.length ≤ n →
      (R.evalOracle L (pairWord (unary n) pref) = true ↔
        ∃ y : Word, y.length = n ∧ pref <+: y ∧ L y ≠ A y) := fun n pref hpref => by
    simp only [TwoQueryReduction.evalOracle, R, ← hM₁ n pref hpref, ← hM₂ n pref hpref,
      Bool.or_eq_true, Bool.not_eq_true', G1, G0c, unpairWord_pairWord, unary_length,
      decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · rintro (⟨y, hyl, hpr, hLy, hAy⟩ | hnot)
      · exact ⟨y, hyl, hpr, by rw [hLy, hAy]; decide⟩
      · push Not at hnot
        obtain ⟨y, hyl, hpr, hLy, hAy⟩ := hnot
        have hLf : L y = false := Bool.eq_false_iff.mpr hLy
        have hAt : A y = true := by cases h : A y <;> simp [h] at hAy ⊢
        exact ⟨y, hyl, hpr, by rw [hLf, hAt]; decide⟩
    · rintro ⟨y, hyl, hpr, hne⟩
      cases hLy : L y <;> cases hAy : A y
      · exact absurd (hLy.trans hAy.symm) hne
      · right; intro hall; rcases hall y hyl hpr with h1 | h2
        · simp [hLy] at h1
        · simp [hAy] at h2
      · left; exact ⟨y, hyl, hpr, hLy, hAy⟩
      · exact absurd (hLy.trans hAy.symm) hne
  have hcan : ∀ N : Nat, ∃ n ≥ N, ∃ i : Fin 7,
      (alg2Run R A n i).length = (alg2Lengths R i).eval n ∧
      L (alg2Run R A n i) ≠ A (alg2Run R A n i) := fun N => by
    obtain ⟨n, hn, hex⟩ := hinf (max N 1)
    exact ⟨n, Nat.le_trans (Nat.le_max_left N 1) hn,
      alg2Run_refutes_direct R A L n (Nat.le_trans (Nat.le_max_right N 1) hn) (hR_spec n) hex⟩
  cases rc with
  | P =>
      exact cjsw24_lemma52_p ⟨by omega, alg2_polyTimeFn R hA, fun N => by
        obtain ⟨n, hn, i, hlen, hne⟩ := hcan N
        exact ⟨n, hn, i, by simpa [unary_length] using hlen, by simpa [unary_length] using hne⟩⟩
  | ZPP =>
      obtain ⟨progs, q, hfree, hspec⟩ := alg2_pseudodet_zpp R hA
      exact cjsw24_lemma52_zpp_pseudodet ⟨by omega, hfree, fun N => by
        obtain ⟨n, hn, i, hlen, hne⟩ := hcan N
        exact ⟨n, hn, alg2Run R A n, ⟨i, hlen, hne⟩, (hspec n).1, (hspec n).2⟩⟩
  | BPP =>
      obtain ⟨progs, q, hfree, hspec⟩ := alg2_pseudodet_bpp R hA
      exact cjsw24_lemma52_bpp_pseudodet ⟨by omega, hfree, fun N => by
        obtain ⟨n, hn, i, hlen, hne⟩ := hcan N
        exact ⟨n, hn, alg2Run R A n, ⟨i, hlen, hne⟩, hspec n⟩⟩


/-! ## Section 3: Concrete `PH`, `PSPACE`, `EXP`, `NEXP`, `EXP^{NP}` & CJSW '24 Corollary 5.4 -/

/-- Unified polynomial hierarchy levels `Σ_k^P` (`isSigma = true`) and `Π_k^P` (`isSigma = false`),
with level `0` equal to `InP`. -/
def InPHLevel : Bool → Nat → ComplexityClass
  | _, 0 => InP
  | true, k + 1 => ExistsPolyOp (InPHLevel false k)
  | false, k + 1 => ForallPolyOp (InPHLevel true k)

/-- Nondeterministic polynomial time `NP := Σ_1^P = (∃ poly) P`. -/
abbrev InNP : ComplexityClass := InPHLevel true 1

/-- Co-nondeterministic polynomial time `coNP := Π_1^P = (∀ poly) P`. -/
abbrev InCoNP : ComplexityClass := InPHLevel false 1

/-- `k`-th existential level `Σ_k^P` of the polynomial hierarchy. -/
abbrev InSigmaK (k : Nat) : ComplexityClass := InPHLevel true k

/-- `k`-th universal level `Π_k^P` of the polynomial hierarchy. -/
abbrev InPiK (k : Nat) : ComplexityClass := InPHLevel false k

/-- The polynomial hierarchy `PH := ⋃_k Σ_k^P`. -/
def InPH (L : Lang) : Prop := ∃ k : Nat, InSigmaK k L

/-- Complementation duality `co(Σ_k^P) = Π_k^P` and `co(Π_k^P) = Σ_k^P`. -/
theorem inPHLevel_comp (b : Bool) (k : Nat) {L : Lang} (hL : InPHLevel b k L) :
    InPHLevel (!b) k (compLang L) := by
  induction k generalizing b L with
  | zero => exact inP_comp hL
  | succ k ih =>
      cases b with
      | true =>
          obtain ⟨L', p, hL', hspec⟩ := hL
          refine ⟨compLang L', p, ih false hL', fun x => ?_⟩
          simp only [compLang, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hspec x]; push Not; rfl
      | false =>
          obtain ⟨L', p, hL', hspec⟩ := hL
          refine ⟨compLang L', p, ih true hL', fun x => ?_⟩
          simp only [compLang, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hspec x]; push Not; rfl

/-- `ExistsPolyOp` preserves closure under `PolyManyOneRed`. -/
theorem existsPolyOp_red_closed {D : ComplexityClass}
    (hD : ∀ {M₁ M₂ : Lang}, PolyManyOneRed M₁ M₂ → D M₂ → D M₁)
    {M L : Lang} (hred : PolyManyOneRed M L) (hL : ExistsPolyOp D L) : ExistsPolyOp D M := by
  obtain ⟨f, hf, hML⟩ := hred
  obtain ⟨L', p, hL', hspec⟩ := hL
  obtain ⟨Bf, hBf⟩ := polyTimeFn_length_bound hf
  let p' : PolyBound := p.comp Bf
  let mapW : Word → Word := fun w =>
    pairWord (f (unpairWord w).1) ((unpairWord w).2.take (p.eval (f (unpairWord w).1).length))
  have hmapW : PolyTimeFn mapW := by
    have hfx := polyTimeFn_comp hf polyTimeFn_fst
    have hplen := polyTimeFn_comp (polyTimeFn_polyBound_unary p) hfx
    obtain ⟨pm, hpm, em⟩ := polyTimeFn_pair hfx (polyTimeFn_takeLen polyTimeFn_snd hplen)
    exact ⟨pm, hpm, fun w => by simpa [mapW, unary_length] using em w⟩
  refine ⟨fun w => L' (mapW w), p', hD ⟨mapW, hmapW, fun _ => rfl⟩ hL', fun x => ?_⟩
  have hle : p.eval (f x).length ≤ p'.eval x.length :=
    Nat.le_trans (p.eval_mono (hBf x)) (PolyBound.eval_comp_le p Bf x.length)
  rw [hML x, hspec (f x)]
  constructor
  · rintro ⟨y, hyl, hLy⟩
    refine ⟨y ++ List.replicate (p'.eval x.length - p.eval (f x).length) false,
      by simp [hyl]; omega, ?_⟩
    simp only [mapW, unpairWord_pairWord, List.take_left' hyl]; exact hLy
  · rintro ⟨z, hzl, hLz⟩
    simp only [mapW, unpairWord_pairWord] at hLz
    exact ⟨z.take (p.eval (f x).length), by simp [hzl]; omega, hLz⟩

/-- Every level `InPHLevel b k` is closed under `PolyManyOneRed`. -/
theorem inPHLevel_red_closed (b : Bool) (k : Nat) {M L : Lang}
    (hred : PolyManyOneRed M L) (hL : InPHLevel b k L) : InPHLevel b k M := by
  induction k generalizing b M L with
  | zero => exact inP_red_closed hred hL
  | succ k ih =>
      cases b with
      | true => exact existsPolyOp_red_closed (fun hr h => ih false hr h) hred hL
      | false =>
          obtain ⟨f, hf, hML⟩ := hred
          have hcompRed : PolyManyOneRed (compLang M) (compLang L) :=
            ⟨f, hf, fun x => by simp [compLang, hML x]⟩
          have h1 : InPHLevel true (k + 1) (compLang M) :=
            existsPolyOp_red_closed (D := InPHLevel false k)
              (fun hr h => ih false hr h) hcompRed (inPHLevel_comp false (k + 1) hL)
          have hcc : compLang (compLang M) = M := by funext x; simp [compLang]
          simpa [hcc] using inPHLevel_comp true (k + 1) h1

/-- Dummy-witness lift: `InPHLevel b k ⊆ InPHLevel (!b) (k + 1)`. -/
theorem inPHLevel_subset_flip_succ (b : Bool) (k : Nat) {L : Lang} (hL : InPHLevel b k L) :
    InPHLevel (!b) (k + 1) L := by
  have hfst : InPHLevel b k (fun w => L (unpairWord w).1) :=
    inPHLevel_red_closed b k ⟨fun w => (unpairWord w).1, polyTimeFn_fst, fun _ => rfl⟩ hL
  cases b with
  | true =>
      exact ⟨fun w => L (unpairWord w).1, PolyBound.const 1, hfst, fun x =>
        ⟨fun hx _ _ => by simpa using hx,
         fun hall => by simpa using hall (unary ((PolyBound.const 1).eval x.length)) (unary_length _)⟩⟩
  | false =>
      exact ⟨fun w => L (unpairWord w).1, PolyBound.const 1, hfst, fun x =>
        ⟨fun hx => ⟨unary ((PolyBound.const 1).eval x.length), unary_length _, by simpa using hx⟩,
         fun ⟨_, _, h⟩ => by simpa using h⟩⟩

/-- Stepwise monotonicity `InPHLevel b k ⊆ InPHLevel b (k + 1)`. -/
theorem inPHLevel_subset_succ (b : Bool) (k : Nat) {L : Lang} (hL : InPHLevel b k L) :
    InPHLevel b (k + 1) L := by
  induction k generalizing b L with
  | zero => cases b with
      | true => exact inPHLevel_subset_flip_succ false 0 hL
      | false => exact inPHLevel_subset_flip_succ true 0 hL
  | succ k ih =>
      cases b with
      | true =>
          obtain ⟨L', p, hL', hspec⟩ := hL
          exact ⟨L', p, ih false hL', hspec⟩
      | false =>
          obtain ⟨L', p, hL', hspec⟩ := hL
          exact ⟨L', p, ih true hL', hspec⟩

/-- General monotonicity of polynomial hierarchy levels (`k₁ ≤ k₂`). -/
theorem inPHLevel_mono (b : Bool) {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) {L : Lang}
    (hL : InPHLevel b k₁ L) : InPHLevel b k₂ L := by
  induction hle with
  | refl => exact hL
  | step _ ih => exact inPHLevel_subset_succ b _ ih

/-- `InP ⊆ InPHLevel b k` for all `b, k`. -/
theorem inP_subset_inPHLevel (b : Bool) (k : Nat) {L : Lang} (hL : InP L) : InPHLevel b k L :=
  inPHLevel_mono b (Nat.zero_le k) hL

/-- `InZPP ⊆ InNP` (and `InCoNP`), since `ZPP = RP ∩ coRP` and `RP ⊆ NP`. -/
theorem inRP_subset_inNP {L : Lang} (hL : InRP L) : InNP L := by
  obtain ⟨p, q, hf, hp⟩ := hL
  refine ⟨fun w => wordToBool (p.eval emptyOracle w), q, ⟨p, hf, fun _ => rfl⟩, fun x => ?_⟩
  constructor
  · intro hx
    have hpos : 0 < coinAgreeCount p x (q.eval x.length) true := by
      have h1 := (hp x).1 hx; have hp2 : 0 < 2 ^ (q.eval x.length) := Nat.pow_pos (by omega); omega
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
    exact ⟨coinsWord r, coinsWord_length r, (Finset.mem_filter.mp hr).2⟩
  · rintro ⟨y, hyl, hy⟩
    cases hx : L x with
    | true => rfl
    | false =>
        have hzero := (hp x).2 hx
        let rf : Fin (q.eval x.length) → Bool := fun i => y[i.1]'(Nat.lt_of_lt_of_eq i.2 hyl.symm)
        have hcw : coinsWord rf = y := by apply List.ext_getElem <;> simp [coinsWord, hyl, rf]
        have hmem : rf ∈ Finset.univ.filter (fun r : Fin (q.eval x.length) → Bool =>
            wordToBool (p.eval emptyOracle (pairWord x (coinsWord r))) = true) := by simp [hcw, hy]
        have hpos := Finset.card_pos.mpr ⟨rf, hmem⟩
        change (Finset.univ.filter fun r : Fin (q.eval x.length) → Bool =>
          wordToBool (p.eval emptyOracle (pairWord x (coinsWord r))) = true).card = 0 at hzero
        omega

/-- `InZPP ⊆ InNP`. -/
theorem inZPP_subset_inNP {L : Lang} (hL : InZPP L) : InNP L := inRP_subset_inNP hL.1

/-- `InZPP ⊆ InCoNP`. -/
theorem inZPP_subset_inCoNP {L : Lang} (hL : InZPP L) : InCoNP L := by
  have h1 := inRP_subset_inNP hL.2
  have hcc : compLang (compLang L) = L := by funext x; simp [compLang]
  simpa [hcc] using inPHLevel_comp true 1 h1

/-- Idempotence of `ExistsPolyOp` over any reduction-closed class `D`. -/
theorem existsPolyOp_idem {D : ComplexityClass}
    (hD : ∀ {M₁ M₂ : Lang}, PolyManyOneRed M₁ M₂ → D M₂ → D M₁)
    {L : Lang} (hL : ExistsPolyOp (ExistsPolyOp D) L) : ExistsPolyOp D L := by
  obtain ⟨M, p₁, ⟨L', p₂, hL', hM⟩, hspec⟩ := hL
  let inB : PolyBound := (((PolyBound.const 2).mul (PolyBound.linear 1)).add p₁).add (PolyBound.const 2)
  let P₂ : PolyBound := p₂.comp inB
  let P : PolyBound := p₁.add P₂
  let mapW : Word → Word := fun w =>
    let x := (unpairWord w).1; let z := (unpairWord w).2
    let y₁ := z.take (p₁.eval x.length)
    let y₂ := (z.drop (p₁.eval x.length)).take (p₂.eval (pairWord x y₁).length)
    pairWord (pairWord x y₁) y₂
  have hmapW : PolyTimeFn mapW := by
    have hx := polyTimeFn_fst; have hz := polyTimeFn_snd
    have hp1u := polyTimeFn_comp (polyTimeFn_polyBound_unary p₁) hx
    have hy1 := polyTimeFn_takeLen hz hp1u
    have hxy1 := polyTimeFn_pair hx hy1
    have hp2u := polyTimeFn_comp (polyTimeFn_polyBound_unary p₂) hxy1
    have hy2 := polyTimeFn_takeLen (polyTimeFn_dropLen hz hp1u) hp2u
    obtain ⟨pm, hpm, em⟩ := polyTimeFn_pair hxy1 hy2
    exact ⟨pm, hpm, fun w => by simpa [mapW, unary_length] using em w⟩
  refine ⟨fun w => L' (mapW w), P, hD ⟨mapW, hmapW, fun _ => rfl⟩ hL', fun x => ?_⟩
  have hpair_le : ∀ y₁ : Word, y₁.length = p₁.eval x.length →
      p₂.eval (pairWord x y₁).length ≤ P₂.eval x.length := fun y₁ hy₁ => by
    have hlen : (pairWord x y₁).length ≤ inB.eval x.length := by
      rw [pairWord_length, hy₁]
      have h2x : 2 * x.length ≤ ((PolyBound.const 2).mul (PolyBound.linear 1)).eval x.length := by
        rw [← PolyBound.eval_mul]
        exact Nat.mul_le_mul (PolyBound.le_const_eval 2 _) (PolyBound.le_linear_one _)
      have := PolyBound.eval_add_le ((PolyBound.const 2).mul (PolyBound.linear 1)) p₁ x.length
      have := PolyBound.eval_add_le (((PolyBound.const 2).mul (PolyBound.linear 1)).add p₁)
        (PolyBound.const 2) x.length
      have := PolyBound.le_const_eval 2 x.length; dsimp only [inB]; omega
    exact Nat.le_trans (p₂.eval_mono hlen) (PolyBound.eval_comp_le p₂ inB x.length)
  have hP_ge : p₁.eval x.length + P₂.eval x.length ≤ P.eval x.length :=
    PolyBound.eval_add_le p₁ P₂ x.length
  rw [hspec x]
  constructor
  · rintro ⟨y₁, hy₁, hMy₁⟩
    obtain ⟨y₂, hy₂, hLy₂⟩ := (hM (pairWord x y₁)).mp hMy₁
    have hp2_le := hpair_le y₁ hy₁
    let padLen := P.eval x.length - (p₁.eval x.length + p₂.eval (pairWord x y₁).length)
    refine ⟨y₁ ++ y₂ ++ List.replicate padLen false,
      by simp only [List.length_append, List.length_replicate, hy₁, hy₂, padLen]; omega, ?_⟩
    have ht1 : (y₁ ++ y₂ ++ List.replicate padLen false).take (p₁.eval x.length) = y₁ := by
      rw [List.append_assoc]; exact List.take_left' hy₁
    have hd1 : (y₁ ++ y₂ ++ List.replicate padLen false).drop (p₁.eval x.length) =
        y₂ ++ List.replicate padLen false := by
      rw [List.append_assoc]; exact List.drop_left' hy₁
    have ht2 : (y₂ ++ List.replicate padLen false).take (p₂.eval (pairWord x y₁).length) = y₂ :=
      List.take_left' hy₂
    simp only [mapW, unpairWord_pairWord, ht1, hd1, ht2]; exact hLy₂
  · rintro ⟨z, hzl, hLz⟩
    simp only [mapW, unpairWord_pairWord] at hLz
    set y₁ := z.take (p₁.eval x.length)
    have hy₁ : y₁.length = p₁.eval x.length := by simp [y₁, hzl]; omega
    have hp2_le := hpair_le y₁ hy₁
    refine ⟨y₁, hy₁, (hM (pairWord x y₁)).mpr ⟨(z.drop (p₁.eval x.length)).take
      (p₂.eval (pairWord x y₁).length), ?_, hLz⟩⟩
    simp only [List.length_take, List.length_drop, hzl]; omega

/-- Pointwise `&&` and `||` closure of `InPHLevel b k` for all `b, k`. -/
theorem inPHLevel_bool_closed (b : Bool) (k : Nat) :
    (∀ {M₁ M₂ : Lang}, InPHLevel b k M₁ → InPHLevel b k M₂ → InPHLevel b k (fun x => M₁ x && M₂ x)) ∧
    (∀ {M₁ M₂ : Lang}, InPHLevel b k M₁ → InPHLevel b k M₂ → InPHLevel b k (fun x => M₁ x || M₂ x)) := by
  induction k generalizing b with
  | zero =>
      refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
      · obtain ⟨p1, hp1, e1⟩ := (inP_iff_polyTimeFn_indicator _).mp h1
        obtain ⟨p2, hp2, e2⟩ := (inP_iff_polyTimeFn_indicator _).mp h2
        exact (inP_iff_polyTimeFn_indicator _).mpr (polyTimeFn_boolComb (· && ·) ⟨p1, hp1, e1⟩ ⟨p2, hp2, e2⟩)
      · obtain ⟨p1, hp1, e1⟩ := (inP_iff_polyTimeFn_indicator _).mp h1
        obtain ⟨p2, hp2, e2⟩ := (inP_iff_polyTimeFn_indicator _).mp h2
        exact (inP_iff_polyTimeFn_indicator _).mpr (polyTimeFn_boolComb (· || ·) ⟨p1, hp1, e1⟩ ⟨p2, hp2, e2⟩)
  | succ k ih =>
      have hExAnd : ∀ {M₁ M₂ : Lang}, InPHLevel true (k + 1) M₁ → InPHLevel true (k + 1) M₂ →
          InPHLevel true (k + 1) (fun x => M₁ x && M₂ x) := by
        rintro M₁ M₂ ⟨L₁, p₁, hL₁, hs₁⟩ ⟨L₂, p₂, hL₂, hs₂⟩
        let P := p₁.add p₂
        let m1 : Word → Word := fun w => pairWord (unpairWord w).1
          ((unpairWord w).2.take (p₁.eval (unpairWord w).1.length))
        let m2 : Word → Word := fun w => pairWord (unpairWord w).1
          (((unpairWord w).2.drop (p₁.eval (unpairWord w).1.length)).take (p₂.eval (unpairWord w).1.length))
        have hm1 : PolyTimeFn m1 := by
          obtain ⟨p, hp, ep⟩ := polyTimeFn_pair polyTimeFn_fst
            (polyTimeFn_takeLen polyTimeFn_snd (polyTimeFn_comp (polyTimeFn_polyBound_unary p₁) polyTimeFn_fst))
          exact ⟨p, hp, fun w => by simpa [m1, unary_length] using ep w⟩
        have hm2 : PolyTimeFn m2 := by
          have hp1u := polyTimeFn_comp (polyTimeFn_polyBound_unary p₁) polyTimeFn_fst
          have hp2u := polyTimeFn_comp (polyTimeFn_polyBound_unary p₂) polyTimeFn_fst
          obtain ⟨p, hp, ep⟩ := polyTimeFn_pair polyTimeFn_fst
            (polyTimeFn_takeLen (polyTimeFn_dropLen polyTimeFn_snd hp1u) hp2u)
          exact ⟨p, hp, fun w => by simpa [m2, unary_length] using ep w⟩
        refine ⟨fun w => L₁ (m1 w) && L₂ (m2 w), P,
          (ih false).1 (inPHLevel_red_closed false k ⟨m1, hm1, fun _ => rfl⟩ hL₁)
            (inPHLevel_red_closed false k ⟨m2, hm2, fun _ => rfl⟩ hL₂), fun x => ?_⟩
        have hP : p₁.eval x.length + p₂.eval x.length ≤ P.eval x.length :=
          PolyBound.eval_add_le p₁ p₂ x.length
        simp only [Bool.and_eq_true, hs₁ x, hs₂ x]
        constructor
        · rintro ⟨⟨y₁, hy₁, h1⟩, ⟨y₂, hy₂, h2⟩⟩
          let pad := P.eval x.length - (p₁.eval x.length + p₂.eval x.length)
          refine ⟨y₁ ++ y₂ ++ List.replicate pad false,
            by simp only [List.length_append, List.length_replicate, hy₁, hy₂, pad]; omega, ?_⟩
          have ht1 : (y₁ ++ y₂ ++ List.replicate pad false).take (p₁.eval x.length) = y₁ := by
            rw [List.append_assoc]; exact List.take_left' hy₁
          have hd1 : (y₁ ++ y₂ ++ List.replicate pad false).drop (p₁.eval x.length) =
              y₂ ++ List.replicate pad false := by rw [List.append_assoc]; exact List.drop_left' hy₁
          have ht2 : (y₂ ++ List.replicate pad false).take (p₂.eval x.length) = y₂ := List.take_left' hy₂
          simp only [m1, m2, unpairWord_pairWord, ht1, hd1, ht2]; exact ⟨h1, h2⟩
        · rintro ⟨z, hzl, h1, h2⟩
          simp only [m1, m2, unpairWord_pairWord] at h1 h2
          exact ⟨⟨z.take (p₁.eval x.length), by simp only [List.length_take, hzl]; omega, h1⟩,
            ⟨(z.drop (p₁.eval x.length)).take (p₂.eval x.length),
              by simp only [List.length_take, List.length_drop, hzl]; omega, h2⟩⟩
      have hExOr : ∀ {M₁ M₂ : Lang}, InPHLevel true (k + 1) M₁ → InPHLevel true (k + 1) M₂ →
          InPHLevel true (k + 1) (fun x => M₁ x || M₂ x) := by
        rintro M₁ M₂ ⟨L₁, p₁, hL₁, hs₁⟩ ⟨L₂, p₂, hL₂, hs₂⟩
        let P := p₁.maxB p₂
        let m1 : Word → Word := fun w => pairWord (unpairWord w).1
          ((unpairWord w).2.take (p₁.eval (unpairWord w).1.length))
        let m2 : Word → Word := fun w => pairWord (unpairWord w).1
          ((unpairWord w).2.take (p₂.eval (unpairWord w).1.length))
        have hm1 : PolyTimeFn m1 := by
          obtain ⟨p, hp, ep⟩ := polyTimeFn_pair polyTimeFn_fst
            (polyTimeFn_takeLen polyTimeFn_snd (polyTimeFn_comp (polyTimeFn_polyBound_unary p₁) polyTimeFn_fst))
          exact ⟨p, hp, fun w => by simpa [m1, unary_length] using ep w⟩
        have hm2 : PolyTimeFn m2 := by
          obtain ⟨p, hp, ep⟩ := polyTimeFn_pair polyTimeFn_fst
            (polyTimeFn_takeLen polyTimeFn_snd (polyTimeFn_comp (polyTimeFn_polyBound_unary p₂) polyTimeFn_fst))
          exact ⟨p, hp, fun w => by simpa [m2, unary_length] using ep w⟩
        refine ⟨fun w => L₁ (m1 w) || L₂ (m2 w), P,
          (ih false).2 (inPHLevel_red_closed false k ⟨m1, hm1, fun _ => rfl⟩ hL₁)
            (inPHLevel_red_closed false k ⟨m2, hm2, fun _ => rfl⟩ hL₂), fun x => ?_⟩
        have hp1 : p₁.eval x.length ≤ P.eval x.length := PolyBound.le_maxB_left p₁ p₂ x.length
        have hp2 : p₂.eval x.length ≤ P.eval x.length := PolyBound.le_maxB_right p₁ p₂ x.length
        simp only [Bool.or_eq_true, hs₁ x, hs₂ x]
        constructor
        · rintro (⟨y₁, hy₁, h1⟩ | ⟨y₂, hy₂, h2⟩)
          · refine ⟨y₁ ++ List.replicate (P.eval x.length - p₁.eval x.length) false,
              by simp only [List.length_append, List.length_replicate, hy₁]; omega, ?_⟩
            left; simp only [m1, unpairWord_pairWord, List.take_left' hy₁]; exact h1
          · refine ⟨y₂ ++ List.replicate (P.eval x.length - p₂.eval x.length) false,
              by simp only [List.length_append, List.length_replicate, hy₂]; omega, ?_⟩
            right; simp only [m2, unpairWord_pairWord, List.take_left' hy₂]; exact h2
        · rintro ⟨z, hzl, h1 | h2⟩
          · left; simp only [m1, unpairWord_pairWord] at h1
            exact ⟨z.take (p₁.eval x.length), by simp only [List.length_take, hzl]; omega, h1⟩
          · right; simp only [m2, unpairWord_pairWord] at h2
            exact ⟨z.take (p₂.eval x.length), by simp only [List.length_take, hzl]; omega, h2⟩
      cases b with
      | true => exact ⟨hExAnd, hExOr⟩
      | false =>
          refine ⟨fun {M₁ M₂} h1 h2 => ?_, fun {M₁ M₂} h1 h2 => ?_⟩
          · have h := inPHLevel_comp true (k + 1)
              (hExOr (inPHLevel_comp false (k + 1) h1) (inPHLevel_comp false (k + 1) h2))
            have heq : compLang (fun x => compLang M₁ x || compLang M₂ x) = fun x => M₁ x && M₂ x := by
              funext x; simp [compLang]
            simpa [heq] using h
          · have h := inPHLevel_comp true (k + 1)
              (hExAnd (inPHLevel_comp false (k + 1) h1) (inPHLevel_comp false (k + 1) h2))
            have heq : compLang (fun x => compLang M₁ x && compLang M₂ x) = fun x => M₁ x || M₂ x := by
              funext x; simp [compLang]
            simpa [heq] using h

/-! ### Alternating Polynomial-Depth Trees (`InPSPACE`) and Concrete `PSPACE` Closure -/

/-- Extract even-indexed bits (`0, 2, 4, ...`) from a word. -/
def extractEvenBits : Word → Word
  | [] => []
  | [a] => [a]
  | a :: _ :: tl => a :: extractEvenBits tl

/-- Extract odd-indexed bits (`1, 3, 5, ...`) from a word. -/
def extractOddBits (w : Word) : Word := extractEvenBits w.tail

/-- `extractEvenBits` on a 2-bit-prefixed word `a :: b :: tl`. -/
@[simp] theorem extractEvenBits_cons_cons (a b : Bool) (tl : Word) :
    extractEvenBits (a :: b :: tl) = a :: extractEvenBits tl := rfl

/-- `extractOddBits` on a 2-bit-prefixed word `a :: b :: tl`. -/
@[simp] theorem extractOddBits_cons_cons (a b : Bool) (tl : Word) :
    extractOddBits (a :: b :: tl) = b :: extractOddBits tl := by
  cases tl <;> rfl

/-- `extractEvenBits` distributes over `++` when the prefix has even length. -/
theorem extractEvenBits_append_even : ∀ (u v : Word), u.length % 2 = 0 →
    extractEvenBits (u ++ v) = extractEvenBits u ++ extractEvenBits v
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | a :: b :: tl, v, h => by
      simp only [List.cons_append, extractEvenBits_cons_cons]
      rw [extractEvenBits_append_even tl v (by simp at h; omega)]

/-- `extractOddBits` distributes over `++` when the prefix has even length. -/
theorem extractOddBits_append_even : ∀ (u v : Word), u.length % 2 = 0 →
    extractOddBits (u ++ v) = extractOddBits u ++ extractOddBits v
  | [], v, _ => by cases v <;> rfl
  | [_], _, h => by simp at h
  | a :: b :: tl, v, h => by
      simp only [List.cons_append, extractOddBits_cons_cons]
      rw [extractOddBits_append_even tl v (by simp at h; omega)]

/-- Length of `extractEvenBits` on an even-length word. -/
theorem extractEvenBits_length_two_mul : ∀ (w : Word) (m : Nat),
    w.length = 2 * m → (extractEvenBits w).length = m
  | [], 0, _ => rfl
  | [], _ + 1, h => by simp at h
  | [_], _, h => by simp at h; omega
  | _ :: _ :: tl, 0, h => by simp at h
  | a :: b :: tl, m + 1, h => by
      simp only [extractEvenBits_cons_cons, List.length_cons]
      rw [extractEvenBits_length_two_mul tl m (by simp at h; omega)]

/-- Length of `extractOddBits` on an even-length word. -/
theorem extractOddBits_length_two_mul : ∀ (w : Word) (m : Nat),
    w.length = 2 * m → (extractOddBits w).length = m
  | [], 0, _ => rfl
  | [], _ + 1, h => by simp at h
  | [_], _, h => by simp at h; omega
  | _ :: _ :: tl, 0, h => by simp at h
  | a :: b :: tl, m + 1, h => by
      simp only [extractOddBits_cons_cons, List.length_cons]
      rw [extractOddBits_length_two_mul tl m (by simp at h; omega)]

/-- `extractEvenBits` is `PolyTimeFn`. -/
theorem polyTimeFn_extractEvenBits : PolyTimeFn extractEvenBits := by
  let cap : PolyBound := ((PolyBound.const 3).mul (PolyBound.linear 1)).add (PolyBound.const 4)
  let step : Word → Word := fun z =>
    let st := (unpairWord z).2; let rem := (unpairWord st).1; let acc := (unpairWord st).2
    if rem == [] then pairWord [] acc
    else pairWord rem.tail.tail (acc ++ [wordToBool rem])
  have hstep : PolyTimeFn step := by
    have hrem := polyTimeFn_comp polyTimeFn_fst polyTimeFn_snd
    have hacc := polyTimeFn_comp polyTimeFn_snd polyTimeFn_snd
    exact polyTimeFn_ite (polyTimeFn_eq hrem (polyTimeFn_const []))
      (polyTimeFn_pair (polyTimeFn_const []) hacc)
      (polyTimeFn_pair (polyTimeFn_comp polyTimeFn_tailWord (polyTimeFn_comp polyTimeFn_tailWord hrem))
        (polyTimeFn_append hacc (polyTimeFn_comp polyTimeFn_headBit hrem)))
  have hloop := polyTimeFn_iter cap polyTimeFn_id (polyTimeFn_pair polyTimeFn_id (polyTimeFn_const [])) hstep
  obtain ⟨p, hp, ep⟩ := polyTimeFn_comp polyTimeFn_snd hloop
  refine ⟨p, hp, fun x => ?_⟩
  rw [ep x]
  have hcap_ok : ∀ rem acc : Word, rem.length + acc.length ≤ x.length →
      (pairWord rem acc).length ≤ cap.eval x.length := fun rem acc hle => by
    rw [pairWord_length]
    have h3 : 3 * x.length ≤ ((PolyBound.const 3).mul (PolyBound.linear 1)).eval x.length := by
      rw [← PolyBound.eval_mul]
      exact Nat.mul_le_mul (PolyBound.le_const_eval 3 _) (PolyBound.le_linear_one _)
    have := PolyBound.le_const_eval 4 x.length
    have := PolyBound.eval_add_le ((PolyBound.const 3).mul (PolyBound.linear 1)) (PolyBound.const 4) x.length
    dsimp only [cap]; omega
  have hinv : ∀ k rem acc : Word → Word, True := fun _ _ _ => trivial
  have hspec : ∀ (k : Nat) (rem acc : Word), rem.length ≤ k → rem.length + acc.length ≤ x.length →
      (unpairWord (iterSteps (cap.eval x.length) (fun s => step (pairWord x s)) k
        (pairWord rem acc))).2 = acc ++ extractEvenBits rem := by
    intro k; induction k with
    | zero =>
        intro rem acc hle _
        have hnil : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
        subst hnil; simp [iterSteps, extractEvenBits]
    | succ k ih =>
        intro rem acc hle hsum
        cases rem with
        | nil =>
            have hst : step (pairWord x (pairWord [] acc)) = pairWord [] acc := by simp [step]
            have htk := List.take_of_length_le (hcap_ok [] acc (by simpa using hsum))
            simp only [iterSteps, hst, htk]; exact ih [] acc (Nat.zero_le _) (by simpa using hsum)
        | cons a tl =>
            cases tl with
            | nil =>
                have hst : step (pairWord x (pairWord [a] acc)) = pairWord [] (acc ++ [a]) := by
                  simp [step, wordToBool]; cases a <;> rfl
                have htk := List.take_of_length_le (hcap_ok [] (acc ++ [a]) (by simp at hsum ⊢; omega))
                simp only [iterSteps, hst, htk]
                simpa [extractEvenBits] using ih [] (acc ++ [a]) (Nat.zero_le _) (by simp at hsum ⊢; omega)
            | cons b tl' =>
                have hst : step (pairWord x (pairWord (a :: b :: tl') acc)) =
                    pairWord tl' (acc ++ [a]) := by
                  simp [step, wordToBool]; cases a <;> rfl
                have htk := List.take_of_length_le (hcap_ok tl' (acc ++ [a]) (by simp at hsum ⊢; omega))
                simp only [iterSteps, hst, htk]
                have hrec := ih tl' (acc ++ [a]) (by simp at hle; omega) (by simp at hsum ⊢; omega)
                simpa [extractEvenBits, List.append_assoc] using hrec
  have hinit : (pairWord x []).take (cap.eval x.length) = pairWord x [] :=
    List.take_of_length_le (hcap_ok x [] (by simp))
  simpa [hinit] using hspec x.length x [] (Nat.le_refl _) (by simp)

/-- `extractOddBits` is `PolyTimeFn`. -/
theorem polyTimeFn_extractOddBits : PolyTimeFn extractOddBits := by
  unfold extractOddBits; exact polyTimeFn_comp polyTimeFn_extractEvenBits polyTimeFn_tailWord

/-- Concrete Chandra–Kozen–Stockmeyer alternating polynomial-depth evaluation tree:
at `isExists = true`, takes `∨` over the next bit; at `isExists = false`, takes `∧`. -/
def altEval (V : Lang) (x : Word) (isExists : Bool) : Nat → Word → Bool
  | 0, acc => V (pairWord x acc)
  | d + 1, acc =>
      if isExists then altEval V x false d (acc ++ [false]) || altEval V x false d (acc ++ [true])
      else altEval V x true d (acc ++ [false]) && altEval V x true d (acc ++ [true])

/-- Negation flips the alternating quantifier polarity of `altEval`. -/
theorem altEval_not (V : Lang) (x : Word) : ∀ (d : Nat) (b : Bool) (acc : Word),
    (!altEval V x b d acc) = altEval (compLang V) x (!b) d acc
  | 0, _, _ => rfl
  | d + 1, true, acc => by
      simp only [altEval, ↓reduceIte, Bool.not_or, Bool.not_true, Bool.false_eq_true,
        altEval_not V x d false, Bool.not_false]
  | d + 1, false, acc => by
      simp only [altEval, Bool.false_eq_true, ↓reduceIte, Bool.not_and, Bool.not_false,
        altEval_not V x d true, Bool.not_true]

/-- Congruence of `altEval` on words sharing the same prefix length `acc`. -/
theorem altEval_congr {V₁ V₂ : Lang} {x₁ x₂ : Word} :
    ∀ (d : Nat) (b : Bool) (acc₁ acc₂ : Word),
      (∀ s : Word, s.length = d → V₁ (pairWord x₁ (acc₁ ++ s)) = V₂ (pairWord x₂ (acc₂ ++ s))) →
      altEval V₁ x₁ b d acc₁ = altEval V₂ x₂ b d acc₂
  | 0, _, acc₁, acc₂, h => by simpa [altEval] using h [] rfl
  | d + 1, true, acc₁, acc₂, h => by
      simp only [altEval, ↓reduceIte]
      congr 1
      · exact altEval_congr d false _ _ fun s hs => by
          simpa [List.append_assoc] using h (false :: s) (by simp [hs])
      · exact altEval_congr d false _ _ fun s hs => by
          simpa [List.append_assoc] using h (true :: s) (by simp [hs])
  | d + 1, false, acc₁, acc₂, h => by
      simp only [altEval, Bool.false_eq_true, ↓reduceIte]
      congr 1
      · exact altEval_congr d true _ _ fun s hs => by
          simpa [List.append_assoc] using h (false :: s) (by simp [hs])
      · exact altEval_congr d true _ _ fun s hs => by
          simpa [List.append_assoc] using h (true :: s) (by simp [hs])

/-- Padding `altEval` with `2 * k` trailing ignored alternating bits preserves its value. -/
theorem altEval_pad_trailing (V : Lang) (x : Word) (D : Nat) :
    ∀ (k : Nat) (b : Bool) (acc : Word) (V' : Lang),
      (∀ s : Word, s.length = D + 2 * k → V' (pairWord x (acc ++ s)) = V (pairWord x (acc ++ s.take D))) →
      altEval V' x b (D + 2 * k) acc = altEval V x b D acc := by
  intro k
  have htail : ∀ (m : Nat) (b : Bool) (w : Word) (c : Bool) (U : Lang),
      (∀ t : Word, t.length = m → U (pairWord x (w ++ t)) = c) →
      altEval U x b m w = c := by
    intro m; induction m with
    | zero => intro _ w c U h; simpa [altEval] using h [] rfl
    | succ m ih =>
        intro b w c U h
        cases b with
        | true =>
            simp only [altEval, ↓reduceIte, ih false (w ++ [false]) c U (fun t ht => by
              simpa [List.append_assoc] using h (false :: t) (by simp [ht])),
              ih false (w ++ [true]) c U (fun t ht => by
                simpa [List.append_assoc] using h (true :: t) (by simp [ht])), Bool.or_self]
        | false =>
            simp only [altEval, Bool.false_eq_true, ↓reduceIte, ih true (w ++ [false]) c U (fun t ht => by
              simpa [List.append_assoc] using h (false :: t) (by simp [ht])),
              ih true (w ++ [true]) c U (fun t ht => by
                simpa [List.append_assoc] using h (true :: t) (by simp [ht])), Bool.and_self]
  induction D with
  | zero =>
      intro b acc V' hV'
      simpa [altEval] using htail (2 * k) b acc (V (pairWord x acc)) V' fun t ht => by
        simpa using hV' t (by omega)
  | succ D ih =>
      intro b acc V' hV'
      have hrew : D + 1 + 2 * k = (D + 2 * k) + 1 := by omega
      rw [hrew]
      cases b with
      | true =>
          simp only [altEval, ↓reduceIte]; congr 1
          · exact ih false (acc ++ [false]) V' fun s hs => by
              have := hV' (false :: s) (by simp; omega)
              simpa [List.append_assoc] using this
          · exact ih false (acc ++ [true]) V' fun s hs => by
              have := hV' (true :: s) (by simp; omega)
              simpa [List.append_assoc] using this
      | false =>
          simp only [altEval, Bool.false_eq_true, ↓reduceIte]; congr 1
          · exact ih true (acc ++ [false]) V' fun s hs => by
              have := hV' (false :: s) (by simp; omega)
              simpa [List.append_assoc] using this
          · exact ih true (acc ++ [true]) V' fun s hs => by
              have := hV' (true :: s) (by simp; omega)
              simpa [List.append_assoc] using this

/-- Existential block lemma for `altEval`: `2 * m` alternating steps where the leaf verifier
depends only on the `m` even bits `y` and the remaining `D` bits compute `∃ y ∈ {0,1}^m`. -/
theorem altEval_exists_block (V' V : Lang) (x : Word) (D : Nat) :
    ∀ (m : Nat) (pre : Word), pre.length % 2 = 0 →
      (∀ (u t : Word), u.length = 2 * m → t.length = D →
        V' (pairWord x (pre ++ u ++ t)) =
          V (pairWord (pairWord x (extractEvenBits pre ++ extractEvenBits u)) t)) →
      (altEval V' x true (2 * m + D) pre = true ↔
        ∃ y : Word, y.length = m ∧ altEval V (pairWord x (extractEvenBits pre ++ y)) true D [] = true) := by
  intro m; induction m with
  | zero =>
      intro pre _ hV
      simp only [Nat.mul_zero, Nat.zero_add]
      have heq := altEval_congr D true pre [] (V₁ := V') (V₂ := V)
        (x₁ := x) (x₂ := pairWord x (extractEvenBits pre)) (fun t ht => by
          simpa [extractEvenBits] using hV [] t rfl ht)
      rw [heq]
      exact ⟨fun h => ⟨[], rfl, by simpa using h⟩,
        fun ⟨y, hy, h⟩ => by cases List.eq_nil_of_length_eq_zero hy; simpa using h⟩
  | succ m ih =>
      intro pre hpre hV
      have hrew : 2 * (m + 1) + D = (2 * m + D) + 1 + 1 := by omega
      rw [hrew]
      simp only [altEval, ↓reduceIte, Bool.false_eq_true, Bool.or_eq_true, Bool.and_eq_true]
      have step : ∀ b d : Bool,
          (altEval V' x true (2 * m + D) (pre ++ [b] ++ [d]) = true ↔
            ∃ y : Word, y.length = m ∧
              altEval V (pairWord x (extractEvenBits pre ++ (b :: y))) true D [] = true) := fun b d => by
        have hbd : pre ++ [b] ++ [d] = pre ++ [b, d] := by simp
        have hev : extractEvenBits (pre ++ [b] ++ [d]) = extractEvenBits pre ++ [b] := by
          rw [hbd, extractEvenBits_append_even pre [b, d] hpre]; rfl
        have h := ih (pre ++ [b] ++ [d]) (by simp; omega) fun u t hu ht => by
          have h1 := hV ([b, d] ++ u) t (by simp [hu]; omega) ht
          rw [hev]; simpa [List.append_assoc, extractEvenBits_cons_cons] using h1
        rw [hev] at h; simpa [List.append_assoc] using h
      rw [step false false, step false true, step true false, step true true]
      simp only [and_self]
      constructor
      · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
        · exact ⟨false :: y, by simp [hy], h⟩
        · exact ⟨true :: y, by simp [hy], h⟩
      · rintro ⟨y, hy, h⟩
        cases y with
        | nil => simp at hy
        | cons b tl => cases b with
          | false => left; exact ⟨tl, by simp at hy; omega, h⟩
          | true => right; exact ⟨tl, by simp at hy; omega, h⟩

/-- Concrete polynomial space `PSPACE` (via Chandra–Kozen–Stockmeyer alternating polynomial-depth
evaluation trees of even depth `2 * d(|x|)`). -/
def InPSPACE (L : Lang) : Prop :=
  ∃ (V : Lang) (d : PolyBound), InP V ∧
    ∀ x : Word, L x = altEval V x true (2 * d.eval x.length) []

/-- `InPSPACE` is closed under complementation (`coPSPACE = PSPACE`). -/
theorem inPSPACE_comp {L : Lang} (hL : InPSPACE L) : InPSPACE (compLang L) := by
  obtain ⟨V, d, hV, hspec⟩ := hL
  let d' : PolyBound := d.add (PolyBound.const 1)
  let V' : Lang := fun w =>
    let x := (unpairWord w).1; let acc := (unpairWord w).2
    compLang V (pairWord x (acc.tail.take (2 * d.eval x.length)))
  have hV' : InP V' := by
    have h2d : PolyTimeFn (fun w => unary (2 * d.eval (unpairWord w).1.length)) := by
      have hdu := polyTimeFn_comp (polyTimeFn_polyBound_unary d) polyTimeFn_fst
      obtain ⟨p, hp, ep⟩ := polyTimeFn_append hdu hdu
      refine ⟨p, hp, fun w => ?_⟩
      rw [ep w]; simp only [unary, ← List.replicate_add]; congr 1; omega
    have hmap : PolyTimeFn (fun w =>
        pairWord (unpairWord w).1 ((unpairWord w).2.tail.take (2 * d.eval (unpairWord w).1.length))) := by
      obtain ⟨p, hp, ep⟩ := polyTimeFn_pair polyTimeFn_fst
        (polyTimeFn_takeLen (polyTimeFn_comp polyTimeFn_tailWord polyTimeFn_snd) h2d)
      exact ⟨p, hp, fun w => by simpa [unary_length] using ep w⟩
    exact inP_red_closed ⟨_, hmap, fun _ => rfl⟩ (inP_comp hV)
  refine ⟨V', d', hV', fun x => ?_⟩
  have hle : d.eval x.length + 1 ≤ d'.eval x.length := by
    have := PolyBound.eval_add_le d (PolyBound.const 1) x.length
    have := PolyBound.le_const_eval 1 x.length; dsimp only [d']; omega
  set padK := d'.eval x.length - (d.eval x.length + 1)
  have hrew : 2 * d'.eval x.length = (2 * d.eval x.length + 2 * padK + 1) + 1 := by omega
  rw [compLang, hspec x, altEval_not V x (2 * d.eval x.length) true [], hrew]
  conv_rhs => unfold altEval
  simp only [↓reduceIte, Bool.not_true, List.nil_append]
  have hbranch : ∀ b : Bool,
      altEval V' x false (2 * d.eval x.length + 2 * padK + 1) [b] =
        altEval (compLang V) x false (2 * d.eval x.length) [] := fun b => by
    have htail : ∀ (m : Nat) (p : Bool) (w : Word) (c : Bool),
        (∀ t : Word, t.length = m → V' (pairWord x (w ++ t)) = c) →
        altEval V' x p m w = c := by
      intro m; induction m with
      | zero => intro _ w c h; simpa [altEval] using h [] rfl
      | succ m ih =>
          intro p w c h; cases p with
          | true =>
              simp only [altEval, ↓reduceIte, ih false (w ++ [false]) c (fun t ht => by
                simpa [List.append_assoc] using h (false :: t) (by simp [ht])),
                ih false (w ++ [true]) c (fun t ht => by
                  simpa [List.append_assoc] using h (true :: t) (by simp [ht])), Bool.or_self]
          | false =>
              simp only [altEval, Bool.false_eq_true, ↓reduceIte, ih true (w ++ [false]) c (fun t ht => by
                simpa [List.append_assoc] using h (false :: t) (by simp [ht])),
                ih true (w ++ [true]) c (fun t ht => by
                  simpa [List.append_assoc] using h (true :: t) (by simp [ht])), Bool.and_self]
    have haux : ∀ (D : Nat) (p : Bool) (acc : Word),
        (∀ t : Word, t.length = 2 * padK + 1 →
          ∀ s : Word, s.length = D →
            V' (pairWord x ((b :: acc) ++ s ++ t)) = compLang V (pairWord x (acc ++ s))) →
        altEval V' x p (D + (2 * padK + 1)) (b :: acc) = altEval (compLang V) x p D acc := by
      intro D; induction D with
      | zero =>
          intro p acc h
          simpa [altEval] using htail (2 * padK + 1) p (b :: acc) (compLang V (pairWord x acc))
            (fun t ht => by simpa using h t ht [] rfl)
      | succ D ih =>
          intro p acc h
          have h1 : D + 1 + (2 * padK + 1) = (D + (2 * padK + 1)) + 1 := by omega
          rw [h1]; cases p with
          | true =>
              simp only [altEval, ↓reduceIte]; congr 1
              · exact ih false (acc ++ [false]) fun t ht s hs => by
                  simpa [List.append_assoc] using h t ht (false :: s) (by simp [hs])
              · exact ih false (acc ++ [true]) fun t ht s hs => by
                  simpa [List.append_assoc] using h t ht (true :: s) (by simp [hs])
          | false =>
              simp only [altEval, Bool.false_eq_true, ↓reduceIte]; congr 1
              · exact ih true (acc ++ [false]) fun t ht s hs => by
                  simpa [List.append_assoc] using h t ht (false :: s) (by simp [hs])
              · exact ih true (acc ++ [true]) fun t ht s hs => by
                  simpa [List.append_assoc] using h t ht (true :: s) (by simp [hs])
    have hadd : 2 * d.eval x.length + 2 * padK + 1 = 2 * d.eval x.length + (2 * padK + 1) := by omega
    rw [hadd]
    exact haux (2 * d.eval x.length) false [] fun t _ s hs => by
      simp only [V', unpairWord_pairWord, List.nil_append, List.cons_append, List.tail_cons]
      rw [List.take_left' hs]
  rw [hbranch false, hbranch true, Bool.or_self]

/-- `InPSPACE` is closed under `PolyManyOneRed`. -/
theorem inPSPACE_red_closed {M L : Lang} (hred : PolyManyOneRed M L) (hL : InPSPACE L) :
    InPSPACE M := by
  obtain ⟨f, hf, hML⟩ := hred
  obtain ⟨V, d, hV, hspec⟩ := hL
  obtain ⟨Bf, hBf⟩ := polyTimeFn_length_bound hf
  let d' : PolyBound := d.comp Bf
  let mapW : Word → Word := fun w =>
    pairWord (f (unpairWord w).1) ((unpairWord w).2.take (2 * d.eval (f (unpairWord w).1).length))
  have hmapW : PolyTimeFn mapW := by
    have hfx := polyTimeFn_comp hf polyTimeFn_fst
    have hdu := polyTimeFn_comp (polyTimeFn_polyBound_unary d) hfx
    have h2d : PolyTimeFn (fun w => unary (2 * d.eval (f (unpairWord w).1).length)) := by
      obtain ⟨p, hp, ep⟩ := polyTimeFn_append hdu hdu
      refine ⟨p, hp, fun w => ?_⟩; rw [ep w]; simp only [unary, ← List.replicate_add]; congr 1; omega
    obtain ⟨p, hp, ep⟩ := polyTimeFn_pair hfx (polyTimeFn_takeLen polyTimeFn_snd h2d)
    exact ⟨p, hp, fun w => by simpa [mapW, unary_length] using ep w⟩
  refine ⟨fun w => V (mapW w), d', inP_red_closed ⟨mapW, hmapW, fun _ => rfl⟩ hV, fun x => ?_⟩
  have hle : d.eval (f x).length ≤ d'.eval x.length :=
    Nat.le_trans (d.eval_mono (hBf x)) (PolyBound.eval_comp_le d Bf x.length)
  set k := d'.eval x.length - d.eval (f x).length
  have hrew : 2 * d'.eval x.length = 2 * d.eval (f x).length + 2 * k := by omega
  rw [hML x, hspec (f x), hrew]
  symm
  have hcongr := altEval_congr (2 * d.eval (f x).length + 2 * k) true [] []
    (V₁ := fun w => V (mapW w))
    (V₂ := fun w => V (pairWord (unpairWord w).1 ((unpairWord w).2.take (2 * d.eval (f x).length))))
    (x₁ := x) (x₂ := f x) (fun s _ => by simp [mapW])
  rw [hcongr]
  exact altEval_pad_trailing V (f x) (2 * d.eval (f x).length) k true []
    (fun w => V (pairWord (unpairWord w).1 ((unpairWord w).2.take (2 * d.eval (f x).length))))
    (fun s _ => by simp)

/-- `InPSPACE` is closed under `ExistsPolyOp`. -/
theorem inPSPACE_exists_closed {L : Lang} (hL : ExistsPolyOp InPSPACE L) : InPSPACE L := by
  obtain ⟨L', p, ⟨V, d, hV, hspec⟩, hLspec⟩ := hL
  let inB : PolyBound := (((PolyBound.const 2).mul (PolyBound.linear 1)).add p).add (PolyBound.const 2)
  let D : PolyBound := d.comp inB
  let d' : PolyBound := p.add D
  let mapW : Word → Word := fun w =>
    let x := (unpairWord w).1; let acc := (unpairWord w).2
    let y := extractEvenBits (acc.take (2 * p.eval x.length))
    let t := (acc.drop (2 * p.eval x.length)).take (2 * d.eval (pairWord x y).length)
    pairWord (pairWord x y) t
  have hmapW : PolyTimeFn mapW := by
    have hpu := polyTimeFn_comp (polyTimeFn_polyBound_unary p) polyTimeFn_fst
    have h2p : PolyTimeFn (fun w => unary (2 * p.eval (unpairWord w).1.length)) := by
      obtain ⟨q, hq, eq⟩ := polyTimeFn_append hpu hpu
      refine ⟨q, hq, fun w => ?_⟩; rw [eq w]; simp only [unary, ← List.replicate_add]; congr 1; omega
    have hy := polyTimeFn_comp polyTimeFn_extractEvenBits (polyTimeFn_takeLen polyTimeFn_snd h2p)
    have hxy := polyTimeFn_pair polyTimeFn_fst hy
    have hdu := polyTimeFn_comp (polyTimeFn_polyBound_unary d) hxy
    have h2d : PolyTimeFn (fun w => unary (2 * d.eval (pairWord (unpairWord w).1
        (extractEvenBits ((unpairWord w).2.take (2 * p.eval (unpairWord w).1.length)))).length)) := by
      obtain ⟨q, hq, eq⟩ := polyTimeFn_append hdu hdu
      refine ⟨q, hq, fun w => ?_⟩
      rw [eq w]; simp only [unary, List.length_replicate, ← List.replicate_add]; congr 1; omega
    obtain ⟨q, hq, eq⟩ := polyTimeFn_pair hxy
      (polyTimeFn_takeLen (polyTimeFn_dropLen polyTimeFn_snd h2p) h2d)
    exact ⟨q, hq, fun w => by simpa [mapW, unary_length] using eq w⟩
  refine ⟨fun w => V (mapW w), d', inP_red_closed ⟨mapW, hmapW, fun _ => rfl⟩ hV, fun x => ?_⟩
  have hd_le : ∀ y : Word, y.length = p.eval x.length →
      d.eval (pairWord x y).length ≤ D.eval x.length := fun y hy => by
    have hlen : (pairWord x y).length ≤ inB.eval x.length := by
      rw [pairWord_length, hy]
      have h2x : 2 * x.length ≤ ((PolyBound.const 2).mul (PolyBound.linear 1)).eval x.length := by
        rw [← PolyBound.eval_mul]
        exact Nat.mul_le_mul (PolyBound.le_const_eval 2 _) (PolyBound.le_linear_one _)
      have := PolyBound.eval_add_le ((PolyBound.const 2).mul (PolyBound.linear 1)) p x.length
      have := PolyBound.eval_add_le (((PolyBound.const 2).mul (PolyBound.linear 1)).add p)
        (PolyBound.const 2) x.length
      have := PolyBound.le_const_eval 2 x.length; dsimp only [inB]; omega
    exact Nat.le_trans (d.eval_mono hlen) (PolyBound.eval_comp_le d inB x.length)
  have hsum_le : p.eval x.length + D.eval x.length ≤ d'.eval x.length :=
    PolyBound.eval_add_le p D x.length
  set rem := d'.eval x.length - p.eval x.length
  have hrew : 2 * d'.eval x.length = 2 * p.eval x.length + 2 * rem := by omega
  apply Bool.eq_iff_iff.mpr
  rw [hLspec x, hrew]
  let Vsub : Lang := fun w =>
    V (pairWord (unpairWord w).1 ((unpairWord w).2.take (2 * d.eval (unpairWord w).1.length)))
  have hblk := altEval_exists_block (fun w => V (mapW w)) Vsub x (2 * rem) (p.eval x.length) [] rfl
    (fun u t hu _ => by
      simp only [mapW, Vsub, List.nil_append, unpairWord_pairWord, extractEvenBits]
      rw [List.take_left' hu, List.drop_left' hu])
  rw [hblk]
  constructor
  · rintro ⟨y, hyl, hLy⟩
    refine ⟨y, hyl, ?_⟩
    have hdle : d.eval (pairWord x y).length ≤ rem := Nat.le_trans (hd_le y hyl) (by omega)
    have hpad := altEval_pad_trailing V (pairWord x y) (2 * d.eval (pairWord x y).length)
      (rem - d.eval (pairWord x y).length) true [] Vsub (fun s _ => by simp [Vsub])
    rw [show 2 * rem = 2 * d.eval (pairWord x y).length + 2 * (rem - d.eval (pairWord x y).length) by omega,
      show extractEvenBits [] ++ y = y from rfl, hpad, ← hspec (pairWord x y)]
    exact hLy
  · rintro ⟨y, hyl, hVsub⟩
    refine ⟨y, hyl, ?_⟩
    have hdle : d.eval (pairWord x y).length ≤ rem := Nat.le_trans (hd_le y hyl) (by omega)
    have hpad := altEval_pad_trailing V (pairWord x y) (2 * d.eval (pairWord x y).length)
      (rem - d.eval (pairWord x y).length) true [] Vsub (fun s _ => by simp [Vsub])
    rw [show 2 * rem = 2 * d.eval (pairWord x y).length + 2 * (rem - d.eval (pairWord x y).length) by omega,
      show extractEvenBits [] ++ y = y from rfl, hpad, ← hspec (pairWord x y)] at hVsub
    exact hVsub

/-- `InPSPACE` is closed under `ForallPolyOp`. -/
theorem inPSPACE_forall_closed {L : Lang} (hL : ForallPolyOp InPSPACE L) : InPSPACE L := by
  obtain ⟨L', p, hL', hspec⟩ := hL
  have hcomp : InPSPACE (compLang L) := inPSPACE_exists_closed ⟨compLang L', p, inPSPACE_comp hL', fun x => by
    simp only [compLang, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hspec x]; push Not; rfl⟩
  have hcc : compLang (compLang L) = L := by funext x; simp [compLang]
  simpa [hcc] using inPSPACE_comp hcomp

/-- `InP ⊆ InPSPACE`. -/
theorem inP_subset_inPSPACE {L : Lang} (hL : InP L) : InPSPACE L := by
  refine ⟨fun w => L (unpairWord w).1, PolyBound.const 1,
    inP_red_closed ⟨fun w => (unpairWord w).1, polyTimeFn_fst, fun _ => rfl⟩ hL, fun x => ?_⟩
  have hpad := altEval_pad_trailing (fun w => L (unpairWord w).1) x 0 ((PolyBound.const 1).eval x.length)
    true [] (fun w => L (unpairWord w).1) (fun _ _ => by simp)
  simpa [altEval] using hpad.symm

/-- `InPSPACE` is closed under `||`. -/
theorem inPSPACE_or_closed {L₁ L₂ : Lang} (h₁ : InPSPACE L₁) (h₂ : InPSPACE L₂) :
    InPSPACE (fun x => L₁ x || L₂ x) := by
  apply inPSPACE_exists_closed
  let M : Lang := fun w => if wordToBool (unpairWord w).2 then L₁ (unpairWord w).1 else L₂ (unpairWord w).1
  obtain ⟨V₁, d₁, hV₁, hs₁⟩ := h₁; obtain ⟨V₂, d₂, hV₂, hs₂⟩ := h₂
  let d : PolyBound := d₁.maxB d₂
  let V : Lang := fun z =>
    let x := (unpairWord (unpairWord z).1).1; let b := wordToBool (unpairWord (unpairWord z).1).2
    let acc := (unpairWord z).2
    if b then V₁ (pairWord x (acc.take (2 * d₁.eval x.length)))
    else V₂ (pairWord x (acc.take (2 * d₂.eval x.length)))
  have hV : InP V := by
    obtain ⟨p₁, hp₁, e₁⟩ := (inP_iff_polyTimeFn_indicator _).mp hV₁
    obtain ⟨p₂, hp₂, e₂⟩ := (inP_iff_polyTimeFn_indicator _).mp hV₂
    have hx := polyTimeFn_comp polyTimeFn_fst polyTimeFn_fst
    have hb := polyTimeFn_comp polyTimeFn_headBit (polyTimeFn_comp polyTimeFn_snd polyTimeFn_fst)
    have h2d1 : PolyTimeFn (fun z => unary (2 * d₁.eval (unpairWord (unpairWord z).1).1.length)) := by
      have hu := polyTimeFn_comp (polyTimeFn_polyBound_unary d₁) hx
      obtain ⟨q, hq, eq⟩ := polyTimeFn_append hu hu
      refine ⟨q, hq, fun z => ?_⟩; rw [eq z]; simp only [unary, ← List.replicate_add]; congr 1; omega
    have h2d2 : PolyTimeFn (fun z => unary (2 * d₂.eval (unpairWord (unpairWord z).1).1.length)) := by
      have hu := polyTimeFn_comp (polyTimeFn_polyBound_unary d₂) hx
      obtain ⟨q, hq, eq⟩ := polyTimeFn_append hu hu
      refine ⟨q, hq, fun z => ?_⟩; rw [eq z]; simp only [unary, ← List.replicate_add]; congr 1; omega
    have hc1 := polyTimeFn_comp ⟨p₁, hp₁, e₁⟩ (polyTimeFn_pair hx (polyTimeFn_takeLen polyTimeFn_snd h2d1))
    have hc2 := polyTimeFn_comp ⟨p₂, hp₂, e₂⟩ (polyTimeFn_pair hx (polyTimeFn_takeLen polyTimeFn_snd h2d2))
    obtain ⟨p, hp, ep⟩ := polyTimeFn_ite hb hc1 hc2
    refine ⟨p, hp, fun z => ?_⟩
    rw [ep z]; cases hb' : wordToBool (unpairWord (unpairWord z).1).2 <;>
      simp [V, hb', unary_length]
  have hM : InPSPACE M := by
    refine ⟨V, d, hV, fun w => ?_⟩
    set x := (unpairWord w).1
    have hxlen : x.length ≤ w.length := unpairWord_fst_length_le w
    cases hb : wordToBool (unpairWord w).2 with
    | true =>
        have hle : d₁.eval x.length ≤ d.eval w.length :=
          Nat.le_trans (d₁.eval_mono hxlen) (PolyBound.le_maxB_left d₁ d₂ w.length)
        have hrew : 2 * d.eval w.length = 2 * d₁.eval x.length + 2 * (d.eval w.length - d₁.eval x.length) := by omega
        simp only [M, x, hb, ↓reduceIte, hs₁ x, hrew]
        symm
        have hcongr := altEval_congr (2 * d₁.eval x.length + 2 * (d.eval w.length - d₁.eval x.length))
          true [] [] (V₁ := V)
          (V₂ := fun u => V₁ (pairWord (unpairWord u).1 ((unpairWord u).2.take (2 * d₁.eval x.length))))
          (x₁ := w) (x₂ := x) (fun s _ => by simp [V, x, hb])
        rw [hcongr]
        exact altEval_pad_trailing V₁ x (2 * d₁.eval x.length) (d.eval w.length - d₁.eval x.length)
          true [] (fun u => V₁ (pairWord (unpairWord u).1 ((unpairWord u).2.take (2 * d₁.eval x.length))))
          (fun _ _ => by simp)
    | false =>
        have hle : d₂.eval x.length ≤ d.eval w.length :=
          Nat.le_trans (d₂.eval_mono hxlen) (PolyBound.le_maxB_right d₁ d₂ w.length)
        have hrew : 2 * d.eval w.length = 2 * d₂.eval x.length + 2 * (d.eval w.length - d₂.eval x.length) := by omega
        simp only [M, x, hb, Bool.false_eq_true, ↓reduceIte, hs₂ x, hrew]
        symm
        have hcongr := altEval_congr (2 * d₂.eval x.length + 2 * (d.eval w.length - d₂.eval x.length))
          true [] [] (V₁ := V)
          (V₂ := fun u => V₂ (pairWord (unpairWord u).1 ((unpairWord u).2.take (2 * d₂.eval x.length))))
          (x₁ := w) (x₂ := x) (fun s _ => by simp [V, x, hb])
        rw [hcongr]
        exact altEval_pad_trailing V₂ x (2 * d₂.eval x.length) (d.eval w.length - d₂.eval x.length)
          true [] (fun u => V₂ (pairWord (unpairWord u).1 ((unpairWord u).2.take (2 * d₂.eval x.length))))
          (fun _ _ => by simp)
  refine ⟨M, PolyBound.const 1, hM, fun x => ?_⟩
  simp only [M, unpairWord_pairWord, Bool.or_eq_true]
  constructor
  · rintro (h | h)
    · exact ⟨true :: List.replicate ((PolyBound.const 1).eval x.length - 1) false,
        by simp [PolyBound.const, PolyBound.eval], by simp [wordToBool, h]⟩
    · exact ⟨false :: List.replicate ((PolyBound.const 1).eval x.length - 1) false,
        by simp [PolyBound.const, PolyBound.eval], by simp [wordToBool, h]⟩
  · rintro ⟨y, _, hy⟩
    cases h : wordToBool y with
    | true => left; simpa [h] using hy
    | false => right; simpa [h] using hy

/-- `InPSPACE` is closed under `&&`. -/
theorem inPSPACE_and_closed {L₁ L₂ : Lang} (h₁ : InPSPACE L₁) (h₂ : InPSPACE L₂) :
    InPSPACE (fun x => L₁ x && L₂ x) := by
  have h := inPSPACE_comp (inPSPACE_or_closed (inPSPACE_comp h₁) (inPSPACE_comp h₂))
  have heq : compLang (fun x => compLang L₁ x || compLang L₂ x) = fun x => L₁ x && L₂ x := by
    funext x; simp [compLang]
  simpa [heq] using h

/-- `InPSPACE` satisfies `QuantifierClosedClass`. -/
theorem inPSPACE_quantifierClosed : QuantifierClosedClass InPSPACE where
  red_closed := fun hr h => inPSPACE_red_closed hr h
  and_closed := inPSPACE_and_closed
  or_closed := inPSPACE_or_closed
  exists_closed := inPSPACE_exists_closed
  forall_closed := inPSPACE_forall_closed

/-- Every level of the polynomial hierarchy `InPHLevel b k` is contained in `InPSPACE`. -/
theorem inPHLevel_subset_inPSPACE (b : Bool) (k : Nat) {L : Lang} (hL : InPHLevel b k L) :
    InPSPACE L := by
  induction k generalizing b L with
  | zero => exact inP_subset_inPSPACE hL
  | succ k ih =>
      cases b with
      | true =>
          obtain ⟨L', p, hL', hspec⟩ := hL
          exact inPSPACE_exists_closed ⟨L', p, ih false hL', hspec⟩
      | false =>
          obtain ⟨L', p, hL', hspec⟩ := hL
          exact inPSPACE_forall_closed ⟨L', p, ih true hL', hspec⟩



/-! ### Binary Enumeration Helpers and Concrete `EXP`, `NEXP`, `EXP^{NP}` -/

/-- Little-endian binary increment of a fixed-length word (wraps `true^m ↦ false^m`). -/
def incWord : Word → Word
  | [] => []
  | false :: tl => true :: tl
  | true :: tl => false :: incWord tl

/-- `incWord` preserves word length. -/
@[simp] theorem incWord_length : ∀ w : Word, (incWord w).length = w.length
  | [] => rfl
  | false :: _ => rfl
  | true :: tl => by simp [incWord, incWord_length tl]

/-- Little-endian `m`-bit binary representation of `k : Nat`. -/
def wordOfNat : Nat → Nat → Word
  | 0, _ => []
  | m + 1, k => (k % 2 == 1) :: wordOfNat m (k / 2)

/-- `wordOfNat m k` has exact length `m`. -/
@[simp] theorem wordOfNat_length : ∀ (m k : Nat), (wordOfNat m k).length = m
  | 0, _ => rfl
  | m + 1, k => by simp [wordOfNat, wordOfNat_length m (k / 2)]

/-- `wordOfNat m 0` is `List.replicate m false`. -/
theorem wordOfNat_zero : ∀ m : Nat, wordOfNat m 0 = List.replicate m false
  | 0 => rfl
  | m + 1 => by simp [wordOfNat, List.replicate_succ, wordOfNat_zero m]

/-- `incWord` advances `wordOfNat m k` to `wordOfNat m (k + 1)`. -/
theorem incWord_wordOfNat : ∀ (m k : Nat), incWord (wordOfNat m k) = wordOfNat m (k + 1)
  | 0, _ => rfl
  | m + 1, k => by
      simp only [wordOfNat]
      by_cases h : k % 2 = 0
      · have h1 : (k % 2 == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
        have h2 : ((k + 1) % 2 == 1) = true := beq_iff_eq.mpr (by omega)
        have hdiv : (k + 1) / 2 = k / 2 := by omega
        simp [incWord, h1, h2, hdiv]
      · have h1 : (k % 2 == 1) = true := beq_iff_eq.mpr (by omega)
        have h2 : ((k + 1) % 2 == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
        simp [incWord, h1, h2, hdiv, incWord_wordOfNat m (k / 2)]

/-- Little-endian natural number decoded from a word. -/
def natOfWord : Word → Nat
  | [] => 0
  | b :: tl => (if b then 1 else 0) + 2 * natOfWord tl

/-- `natOfWord w < 2 ^ w.length`. -/
theorem natOfWord_lt : ∀ w : Word, natOfWord w < 2 ^ w.length
  | [] => by simp [natOfWord]
  | b :: tl => by
      have ih := natOfWord_lt tl
      simp only [natOfWord, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- `wordOfNat` is a left inverse to `natOfWord`. -/
theorem wordOfNat_natOfWord : ∀ w : Word, wordOfNat w.length (natOfWord w) = w
  | [] => rfl
  | b :: tl => by
      simp only [List.length_cons, natOfWord, wordOfNat]
      cases b with
      | false =>
          simp [wordOfNat_natOfWord tl]
      | true =>
          have hm : (1 + 2 * natOfWord tl) % 2 = 1 := by omega
          have hd : (1 + 2 * natOfWord tl) / 2 = natOfWord tl := by omega
          simp [hm, hd, wordOfNat_natOfWord tl]

/-- Helper for compiling `incWord` via `polyTimeFn_iter`. -/
theorem polyTimeFn_incWord : PolyTimeFn incWord := by
  let cap : PolyBound := ((PolyBound.const 4).mul (PolyBound.linear 1)).add (PolyBound.const 16)
  let enc (c : Bool) (out rem : Word) : Word := pairWord [c] (pairWord out rem)
  let step : Word → Word := fun z =>
    let s := (unpairWord z).2
    let c := wordToBool (unpairWord s).1
    let out := (unpairWord (unpairWord s).2).1
    let rem := (unpairWord (unpairWord s).2).2
    if rem == [] then enc c out []
    else
      let b := wordToBool rem
      enc (b && c) (out ++ [b != c]) rem.tail
  have hstep : PolyTimeFn step := by
    have hs := polyTimeFn_snd
    have hc := polyTimeFn_comp polyTimeFn_headBit (polyTimeFn_comp polyTimeFn_fst hs)
    have hs2 := polyTimeFn_comp polyTimeFn_snd hs
    have hout := polyTimeFn_comp polyTimeFn_fst hs2
    have hrem := polyTimeFn_comp polyTimeFn_snd hs2
    have hb := polyTimeFn_comp polyTimeFn_headBit hrem
    have hc' := polyTimeFn_boolComb (· && ·) hb hc
    have hbit := polyTimeFn_boolComb (· != ·) hb hc
    have hbr := polyTimeFn_pair hc' (polyTimeFn_pair (polyTimeFn_append hout hbit)
      (polyTimeFn_comp polyTimeFn_tailWord hrem))
    exact polyTimeFn_ite (polyTimeFn_eq hrem (polyTimeFn_const []))
      (polyTimeFn_pair hc (polyTimeFn_pair hout (polyTimeFn_const []))) hbr
  have hloop := polyTimeFn_iter cap polyTimeFn_id
    (polyTimeFn_pair (polyTimeFn_const [true]) (polyTimeFn_pair (polyTimeFn_const []) polyTimeFn_id)) hstep
  obtain ⟨p, hp, ep⟩ := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd hloop)
  refine ⟨p, hp, fun x => ?_⟩
  rw [ep x]
  have hcap_ok : ∀ (c : Bool) (out rem : Word), out.length + rem.length ≤ x.length →
      (enc c out rem).length ≤ cap.eval x.length := fun c out rem hle => by
    simp only [enc, pairWord_length, List.length_singleton]
    have h4 : 4 * x.length ≤ ((PolyBound.const 4).mul (PolyBound.linear 1)).eval x.length := by
      rw [← PolyBound.eval_mul]
      exact Nat.mul_le_mul (PolyBound.le_const_eval 4 _) (PolyBound.le_linear_one _)
    have := PolyBound.le_const_eval 16 x.length
    have := PolyBound.eval_add_le ((PolyBound.const 4).mul (PolyBound.linear 1)) (PolyBound.const 16) x.length
    dsimp only [cap]; omega
  have hspec : ∀ (k : Nat) (c : Bool) (out rem : Word), rem.length = k →
      out.length + rem.length ≤ x.length →
      (unpairWord (unpairWord (iterSteps (cap.eval x.length) (fun s => step (pairWord x s)) k
        (enc c out rem))).2).1 = out ++ (if c then incWord rem else rem) := by
    intro k; induction k with
    | zero =>
        intro c out rem hk _
        cases List.eq_nil_of_length_eq_zero hk
        simp [iterSteps, enc, incWord]
    | succ k ih =>
        intro c out rem hk hsum
        cases rem with
        | nil => simp at hk
        | cons b tl =>
            have hst : step (pairWord x (enc c out (b :: tl))) = enc (b && c) (out ++ [b != c]) tl := by
              simp only [step, enc, unpairWord_pairWord, wordToBool_singleton, List.tail_cons]
              cases b <;> rfl
            have htk := List.take_of_length_le (hcap_ok (b && c) (out ++ [b != c]) tl
              (by simp at hsum ⊢; omega))
            simp only [iterSteps, hst, htk]
            rw [ih (b && c) (out ++ [b != c]) tl (by simp at hk; omega) (by simp at hsum ⊢; omega)]
            cases c <;> cases b <;> simp [incWord, List.append_assoc]
  have hinit : (enc true [] x).take (cap.eval x.length) = enc true [] x :=
    List.take_of_length_le (hcap_ok true [] x (by simp))
  simpa [enc, hinit] using hspec x.length true [] x rfl (by simp)

/-- Capped unary exponentiation `x ↦ unary (min (2 ^ (f x).length) (cap.eval x.length))` is
`PolyTimeFn` (repeated doubling `s ↦ s ++ s` inside `polyTimeFn_iter`). -/
theorem polyTimeFn_doubleUnary (cap : PolyBound) {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => unary (min (2 ^ (f x).length) (cap.eval x.length))) := by
  have hloop := polyTimeFn_iter cap hf (polyTimeFn_const [true])
    (polyTimeFn_append polyTimeFn_snd polyTimeFn_snd)
  obtain ⟨p, hp, ep⟩ := hloop
  refine ⟨p, hp, fun x => ?_⟩
  rw [ep x]
  have hinv : ∀ k : Nat,
      iterSteps (cap.eval x.length) (fun s => s ++ s) k
        ([true].take (cap.eval x.length)) = unary (min (2 ^ k) (cap.eval x.length)) := by
    intro k; induction k with
    | zero =>
        have hpos : 1 ≤ cap.eval x.length := cap.eval_pos x.length
        simp [iterSteps, unary, hpos]
    | succ k ih =>
        have hstep : ∀ m g c s0, iterSteps c g (m + 1) s0 = (g (iterSteps c g m s0)).take c := by
          intro m; induction m with
          | zero => intro _ _ _; rfl
          | succ m ihm => intro g c s0; simp only [iterSteps]; exact ihm g c _
        rw [hstep, ih]
        simp only [unary, ← List.replicate_add, List.take_replicate]
        congr 1; rw [Nat.pow_succ]; omega
  simpa [unpairWord_pairWord] using hinv (f x).length

/-- Exponential unary padding `expPad x e := pairWord x (unary (2 ^ e(|x|)))`. -/
def expPad (x : Word) (e : PolyBound) : Word :=
  pairWord x (unary (2 ^ (e.eval x.length)))

/-- Deterministic exponential time `EXP`: oracle-free `OracleProg` on exponentially padded input. -/
def InEXP (L : Lang) : Prop :=
  ∃ (p : OracleProg) (e : PolyBound), p.oracleFree = true ∧
    ∀ x : Word, wordToBool (p.eval emptyOracle (expPad x e)) = L x

/-- Relativized exponential time `EXP^O` with oracle `O`. -/
def InEXPWithOracle (O : Lang) (L : Lang) : Prop :=
  ∃ (p : OracleProg) (e : PolyBound),
    ∀ x : Word, wordToBool (p.eval O (expPad x e)) = L x

/-- Exponential time with an `NP` oracle (`EXP^{NP}`). -/
def InEXPWithNP (L : Lang) : Prop :=
  ∃ O : Lang, InNP O ∧ InEXPWithOracle O L

/-- Nondeterministic exponential time `NEXP`: polynomial-time verifier on `pairWord x w` with
exponential-length witness `w.length = 2 ^ e(|x|)`. -/
def InNEXP (L : Lang) : Prop :=
  ∃ (V : Lang) (e : PolyBound), InP V ∧
    ∀ x : Word, L x = true ↔ ∃ w : Word, w.length = 2 ^ (e.eval x.length) ∧ V (pairWord x w) = true

/-- Remap every `.oracle` query in `p` through an oracle-free preprocessor `g`. -/
def mapOracleProg : OracleProg → OracleProg → OracleProg
  | .id, _ => .id
  | .const w, _ => .const w
  | .comp f h, g => .comp (mapOracleProg f g) (mapOracleProg h g)
  | .pair f h, g => .pair (mapOracleProg f g) (mapOracleProg h g)
  | .fst, _ => .fst
  | .snd, _ => .snd
  | .consBit b, _ => .consBit b
  | .append f h, g => .append (mapOracleProg f g) (mapOracleProg h g)
  | .tailWord, _ => .tailWord
  | .headBit, _ => .headBit
  | .notBit, _ => .notBit
  | .eqWord f h, g => .eqWord (mapOracleProg f g) (mapOracleProg h g)
  | .ite c t e, g => .ite (mapOracleProg c g) (mapOracleProg t g) (mapOracleProg e g)
  | .lenUnary, _ => .lenUnary
  | .takeLen f h, g => .takeLen (mapOracleProg f g) (mapOracleProg h g)
  | .dropLen f h, g => .dropLen (mapOracleProg f g) (mapOracleProg h g)
  | .oracle, g => .comp .oracle g
  | .iter cap cnt init step, g =>
      .iter cap (mapOracleProg cnt g) (mapOracleProg init g) (mapOracleProg step g)

/-- Operational soundness of `mapOracleProg` for an oracle-free `g`. -/
theorem eval_mapOracleProg (O : Lang) {g : OracleProg} (hg : g.oracleFree = true)
    (p : OracleProg) :
    ∀ x : Word, (mapOracleProg p g).eval O x = p.eval (fun y => O (g.eval emptyOracle y)) x := by
  induction p with
  | id | const _ | fst | snd | consBit _ | tailWord | headBit | notBit | lenUnary => intro _; rfl
  | oracle =>
      intro x
      simp [mapOracleProg, OracleProg.eval, OracleProg.eval_oracleFree_eq hg O emptyOracle]
  | comp f h ihf ihh => intro x; simp [mapOracleProg, OracleProg.eval, ihh, ihf]
  | pair f h ihf ihh | append f h ihf ihh | eqWord f h ihf ihh
  | takeLen f h ihf ihh | dropLen f h ihf ihh =>
      intro x; simp [mapOracleProg, OracleProg.eval, ihf, ihh]
  | ite c t e ihc iht ihe => intro x; simp [mapOracleProg, OracleProg.eval, ihc, iht, ihe]
  | iter cap cnt init step ihcnt ihinit ihstep =>
      intro x; simp only [mapOracleProg, OracleProg.eval, ihcnt, ihinit]
      have hfun : (fun s => (mapOracleProg step g).eval O (pairWord x s)) =
          (fun s => step.eval (fun y => O (g.eval emptyOracle y)) (pairWord x s)) :=
        funext fun s => ihstep _
      rw [hfun]

/-- Disjoint union of two `InNP` oracles `O₁ ⊕ O₂` remains in `InNP`. -/
theorem inNP_tagged_union {O₁ O₂ : Lang} (h₁ : InNP O₁) (h₂ : InNP O₂) :
    InNP (fun w => if wordToBool w then O₁ w.tail else O₂ w.tail) := by
  have h1' : InNP (fun w => wordToBool w && O₁ w.tail) :=
    (inPHLevel_bool_closed true 1).1
      (inP_subset_inPHLevel true 1 ⟨.headBit, rfl, fun w => by simp [OracleProg.eval]⟩)
      (inPHLevel_red_closed true 1 ⟨List.tail, polyTimeFn_tailWord, fun _ => rfl⟩ h₁)
  have h2' : InNP (fun w => !wordToBool w && O₂ w.tail) :=
    (inPHLevel_bool_closed true 1).1
      (inP_subset_inPHLevel true 1 ⟨.notBit, rfl, fun w => by simp [OracleProg.eval]⟩)
      (inPHLevel_red_closed true 1 ⟨List.tail, polyTimeFn_tailWord, fun _ => rfl⟩ h₂)
  have hor := (inPHLevel_bool_closed true 1).2 h1' h2'
  have heq : (fun w => (wordToBool w && O₁ w.tail) || (!wordToBool w && O₂ w.tail)) =
      (fun w => if wordToBool w then O₁ w.tail else O₂ w.tail) := by
    funext w; cases wordToBool w <;> simp
  rwa [heq] at hor

/-- Unified oracle-preserving `OracleProg` compiler for `ExistsPolyOp` over `EXP`/`EXP^O`:
given `p'`, witness length `q`, and inner exponent `e'`, builds `p` (preserving `oracleFree`)
deciding `∃ y ∈ {0,1}^{q(|x|)}, wordToBool (p'.eval O (expPad (pairWord x y) e')) = true` on
`expPad x e`. -/
theorem exp_exists_compiler (p' : OracleProg) (q e' : PolyBound) :
    ∃ (p : OracleProg) (e : PolyBound),
      (p'.oracleFree = true → p.oracleFree = true) ∧
      ∀ (O : Lang) (x : Word),
        wordToBool (p.eval O (expPad x e)) = true ↔
          ∃ y : Word, y.length = q.eval x.length ∧
            wordToBool (p'.eval O (expPad (pairWord x y) e')) = true := by
  let inB : PolyBound := (((PolyBound.const 2).mul (PolyBound.linear 1)).add q).add (PolyBound.const 2)
  let Esub : PolyBound := e'.comp inB
  let e : PolyBound := q.maxB Esub
  have hqu := polyTimeFn_polyBound_unary q
  have he'u := polyTimeFn_polyBound_unary e'
  have hpowQ := polyTimeFn_doubleUnary (PolyBound.linear 1) (polyTimeFn_comp hqu polyTimeFn_fst)
  have hinc := polyTimeFn_incWord
  have hzeros : PolyTimeFn (fun inp => List.replicate (q.eval (unpairWord inp).1.length) false) := by
    have hloop := polyTimeFn_iter (PolyBound.linear 1) (polyTimeFn_comp hqu polyTimeFn_fst)
      (polyTimeFn_const []) (polyTimeFn_comp (polyTimeFn_consBit false) polyTimeFn_snd)
    obtain ⟨pz, hpz, ez⟩ := hloop
    -- Wait: `q.eval |x|` may exceed `|inp|` only if `|inp| < q(|x|)`, which never holds on `expPad x e`
    -- because `q(|x|) ≤ e(|x|) < 2^{e(|x|)} ≤ |expPad x e|`. Use cap `q` on `fst` instead!
    exact ⟨.iter (q.add (PolyBound.const 1)) (.comp (Classical.choose hqu) .fst) (.const [])
      (.comp (.consBit false) .snd),
      by simp [OracleProg.oracleFree, (Classical.choose_spec hqu).1], fun inp => by
        simp only [OracleProg.eval, (Classical.choose_spec hqu).2, unary_length]
        have hqle : q.eval (unpairWord inp).1.length ≤ (q.add (PolyBound.const 1)).eval inp.length :=
          Nat.le_trans (q.eval_mono (unpairWord_fst_length_le inp))
            (Nat.le_trans (Nat.le_add_right _ _) (PolyBound.eval_add_le q (PolyBound.const 1) inp.length))
        have hinv : ∀ k ≤ q.eval (unpairWord inp).1.length,
            iterSteps ((q.add (PolyBound.const 1)).eval inp.length)
              (fun s => false :: (unpairWord (pairWord inp s)).2) k
              ([].take ((q.add (PolyBound.const 1)).eval inp.length)) = List.replicate k false := by
          intro k; induction k with
          | zero => intro _; simp [iterSteps]
          | succ k ih =>
              intro hk
              have hstep : ∀ m g c s0, iterSteps c g (m + 1) s0 = (g (iterSteps c g m s0)).take c := by
                intro m; induction m with
                | zero => intro _ _ _; rfl
                | succ m ihm => intro g c s0; simp only [iterSteps]; exact ihm g c _
              rw [hstep, ih (Nat.le_of_succ_le hk), unpairWord_pairWord]
              exact List.take_of_length_le (by simp; omega)
        exact hinv _ (Nat.le_refl _)⟩
  -- Build step program (using `p'` directly so it preserves `oracleFree`)
  obtain ⟨pSub, hpSub, eSub⟩ := polyTimeFn_doubleUnary (PolyBound.linear 1)
    (polyTimeFn_comp he'u (polyTimeFn_pair (polyTimeFn_comp polyTimeFn_fst polyTimeFn_fst)
      (polyTimeFn_comp polyTimeFn_snd polyTimeFn_snd)))
  obtain ⟨pInc, hpInc, eInc⟩ := hinc
  obtain ⟨pCnt, hpCnt, eCnt⟩ := hpowQ
  obtain ⟨pZ, hpZ, eZ⟩ := hzeros
  let xyProg : OracleProg := .pair (.comp .fst .fst) (.comp .snd .snd)
  let callP' : OracleProg := .comp p' (.pair xyProg pSub)
  let nextHit : OracleProg := .ite (.comp .fst .snd) (.const [true]) (.comp .headBit callP')
  let stepProg : OracleProg := .pair nextHit (.comp pInc (.comp .snd .snd))
  let cap : PolyBound := ((PolyBound.const 2).mul (PolyBound.linear 1)).add (PolyBound.const 16)
  let mainProg : OracleProg :=
    .comp .fst (.iter cap pCnt (.pair (.const [false]) pZ) stepProg)
  refine ⟨mainProg, e, fun hf => by
    simp [mainProg, stepProg, nextHit, callP', xyProg, OracleProg.oracleFree,
      hf, hpSub, hpInc, hpCnt, hpZ], fun O x => ?_⟩
  set m := q.eval x.length
  set E := e.eval x.length
  set inp := expPad x e
  have h2m_le_inp : 2 ^ m ≤ inp.length := by
    have hme : m ≤ E := PolyBound.le_maxB_left q Esub x.length
    have h2 : 2 ^ m ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) hme
    have hlen : inp.length = 2 * x.length + 2 ^ E + 2 := by
      simp only [inp, expPad, pairWord_length, unary_length, E]
    omega
  have hm_le_inp : m ≤ inp.length := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) h2m_le_inp
  have hsub_le_inp : ∀ y : Word, y.length = m → 2 ^ (e'.eval (pairWord x y).length) ≤ inp.length := by
    intro y hy
    have hpair : (pairWord x y).length ≤ inB.eval x.length := by
      rw [pairWord_length, hy]
      have h2x : 2 * x.length ≤ ((PolyBound.const 2).mul (PolyBound.linear 1)).eval x.length := by
        rw [← PolyBound.eval_mul]
        exact Nat.mul_le_mul (PolyBound.le_const_eval 2 _) (PolyBound.le_linear_one _)
      have := PolyBound.eval_add_le ((PolyBound.const 2).mul (PolyBound.linear 1)) q x.length
      have := PolyBound.eval_add_le (((PolyBound.const 2).mul (PolyBound.linear 1)).add q)
        (PolyBound.const 2) x.length
      have := PolyBound.le_const_eval 2 x.length; dsimp only [inB]; omega
    have he_le : e'.eval (pairWord x y).length ≤ E :=
      Nat.le_trans (Nat.le_trans (e'.eval_mono hpair) (PolyBound.eval_comp_le e' inB x.length))
        (PolyBound.le_maxB_right q Esub x.length)
    have h2 : 2 ^ (e'.eval (pairWord x y).length) ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) he_le
    have hlen : inp.length = 2 * x.length + 2 ^ E + 2 := by
      simp only [inp, expPad, pairWord_length, unary_length, E]
    omega
  have hcap_ok : ∀ (hit : Bool) (y : Word), y.length = m →
      (pairWord [hit] y).length ≤ cap.eval inp.length := fun hit y hy => by
    rw [pairWord_length, List.length_singleton, hy]
    have h2 : 2 * inp.length ≤ ((PolyBound.const 2).mul (PolyBound.linear 1)).eval inp.length := by
      rw [← PolyBound.eval_mul]
      exact Nat.mul_le_mul (PolyBound.le_const_eval 2 _) (PolyBound.le_linear_one _)
    have := PolyBound.le_const_eval 16 inp.length
    have := PolyBound.eval_add_le ((PolyBound.const 2).mul (PolyBound.linear 1)) (PolyBound.const 16) inp.length
    dsimp only [cap]; omega
  have hstep_val : ∀ (hit : Bool) (k : Nat),
      stepProg.eval O (pairWord inp (pairWord [hit] (wordOfNat m k))) =
        pairWord [hit || wordToBool (p'.eval O (expPad (pairWord x (wordOfNat m k)) e'))]
          (wordOfNat m (k + 1)) := fun hit k => by
    have hsub_ev : pSub.eval O (pairWord inp (pairWord [hit] (wordOfNat m k))) =
        unary (2 ^ (e'.eval (pairWord x (wordOfNat m k)).length)) := by
      rw [OracleProg.eval_oracleFree_eq hpSub O emptyOracle, eSub]
      simp only [unpairWord_pairWord, unary_length]
      have hle1 := hsub_le_inp (wordOfNat m k) (wordOfNat_length m k)
      have hle2 : inp.length ≤ (PolyBound.linear 1).eval
          (pairWord inp (pairWord [hit] (wordOfNat m k))).length :=
        Nat.le_trans (by simp [pairWord_length]; omega) (PolyBound.le_linear_one _)
      have hfst : (unpairWord inp).1 = x := by simp [inp, expPad]
      rw [hfst]; congr 1; exact Nat.min_eq_left (Nat.le_trans hle1 hle2)
    have hinc_ev : pInc.eval O (wordOfNat m k) = wordOfNat m (k + 1) := by
      rw [OracleProg.eval_oracleFree_eq hpInc O emptyOracle, eInc, incWord_wordOfNat]
    have hfst : (unpairWord inp).1 = x := by simp [inp, expPad]
    simp only [stepProg, nextHit, callP', xyProg, OracleProg.eval, unpairWord_pairWord,
      hfst, hsub_ev, hinc_ev, wordToBool_singleton]
    cases hit <;> simp [expPad]
  have hinv : ∀ (steps start : Nat) (hit : Bool),
      wordToBool (unpairWord (iterSteps (cap.eval inp.length)
        (fun s => stepProg.eval O (pairWord inp s))
        steps (pairWord [hit] (wordOfNat m start)))).1 = true ↔
        hit = true ∨ ∃ j < steps,
          wordToBool (p'.eval O (expPad (pairWord x (wordOfNat m (start + j))) e')) = true := by
    intro steps; induction steps with
    | zero => intro start hit; simp [iterSteps]
    | succ steps ih =>
        intro start hit
        have htk := List.take_of_length_le (hcap_ok
          (hit || wordToBool (p'.eval O (expPad (pairWord x (wordOfNat m start)) e')))
          (wordOfNat m (start + 1)) (wordOfNat_length m _))
        simp only [iterSteps, hstep_val hit start, htk]
        rw [ih (start + 1)]
        simp only [Bool.or_eq_true]
        constructor
        · rintro ((h | h) | ⟨j, hj, h⟩)
          · left; exact h
          · right; exact ⟨0, Nat.succ_pos _, by simpa using h⟩
          · right; exact ⟨j + 1, Nat.succ_lt_succ hj, by simpa [Nat.add_assoc, Nat.add_comm 1 j] using h⟩
        · rintro (h | ⟨j, hj, h⟩)
          · left; left; exact h
          · cases j with
            | zero => left; right; simpa using h
            | succ j => right; exact ⟨j, Nat.lt_of_succ_lt_succ hj, by simpa [Nat.add_assoc, Nat.add_comm 1 j] using h⟩
  have hcnt_ev : (pCnt.eval O inp).length = 2 ^ m := by
    rw [OracleProg.eval_oracleFree_eq hpCnt O emptyOracle, eCnt]
    simp only [unary_length, inp, expPad, unpairWord_pairWord]
    exact Nat.min_eq_left (Nat.le_trans h2m_le_inp (PolyBound.le_linear_one _))
  have hinit_ev : (pairWord [false] (pZ.eval O inp)).take (cap.eval inp.length) =
      pairWord [false] (wordOfNat m 0) := by
    have hz : pZ.eval O inp = wordOfNat m 0 := by
      rw [OracleProg.eval_oracleFree_eq hpZ O emptyOracle, eZ]
      simp [inp, expPad, wordOfNat_zero, m]
    rw [hz]
    exact List.take_of_length_le (hcap_ok false (wordOfNat m 0) (wordOfNat_length m 0))
  simp only [mainProg, OracleProg.eval, hcnt_ev, hinit_ev]
  rw [hinv (2 ^ m) 0 false]
  simp only [Bool.false_eq_true, false_or, Nat.zero_add]
  constructor
  · rintro ⟨j, _, hj⟩; exact ⟨wordOfNat m j, wordOfNat_length m j, hj⟩
  · rintro ⟨y, hyl, hy⟩
    refine ⟨natOfWord y, hyl ▸ natOfWord_lt y, ?_⟩
    have heq : wordOfNat m (natOfWord y) = y := hyl ▸ wordOfNat_natOfWord y
    rwa [heq]


/-- Oracle-preserving compiler for `PolyManyOneRed` over `EXP`/`EXP^O`. -/
theorem exp_red_compiler (p' : OracleProg) (e' : PolyBound) {f : Word → Word} (hf : PolyTimeFn f) :
    ∃ (p : OracleProg) (e : PolyBound),
      (p'.oracleFree = true → p.oracleFree = true) ∧
      ∀ (O : Lang) (x : Word),
        p.eval O (expPad x e) = p'.eval O (expPad (f x) e') := by
  obtain ⟨Bf, hBf⟩ := polyTimeFn_length_bound hf
  let e : PolyBound := e'.comp Bf
  have hfx := polyTimeFn_comp hf polyTimeFn_fst
  have hpad := polyTimeFn_doubleUnary (PolyBound.linear 1)
    (polyTimeFn_comp (polyTimeFn_polyBound_unary e') hfx)
  obtain ⟨pf, hpf, ef⟩ := hfx
  obtain ⟨pp, hpp, ep⟩ := hpad
  refine ⟨.comp p' (.pair pf pp), e, fun h => by simp [OracleProg.oracleFree, h, hpf, hpp], fun O x => ?_⟩
  have hfe : e'.eval (f x).length ≤ e.eval x.length :=
    Nat.le_trans (e'.eval_mono (hBf x)) (PolyBound.eval_comp_le e' Bf x.length)
  have h2 : 2 ^ (e'.eval (f x).length) ≤ (expPad x e).length := by
    have hpow : 2 ^ (e'.eval (f x).length) ≤ 2 ^ (e.eval x.length) := Nat.pow_le_pow_right (by omega) hfe
    simp only [expPad, pairWord_length, unary_length]; omega
  have hpf_ev : pf.eval O (expPad x e) = f x := by
    rw [OracleProg.eval_oracleFree_eq hpf O emptyOracle, ef]; simp [expPad]
  have hpp_ev : pp.eval O (expPad x e) = unary (2 ^ (e'.eval (f x).length)) := by
    rw [OracleProg.eval_oracleFree_eq hpp O emptyOracle, ep]
    simp only [expPad, unpairWord_pairWord, unary_length]
    congr 1; exact Nat.min_eq_left (Nat.le_trans h2 (PolyBound.le_linear_one _))
  simp only [OracleProg.eval, hpf_ev, hpp_ev]; rfl

/-- Oracle-preserving compiler for conjunction `L₁ && L₂` over `EXP`/`EXP^O`. -/
theorem exp_and_compiler (p₁ p₂ : OracleProg) (e₁ e₂ : PolyBound) :
    ∃ (p : OracleProg) (e : PolyBound),
      (p₁.oracleFree = true → p₂.oracleFree = true → p.oracleFree = true) ∧
      ∀ (O : Lang) (x : Word),
        wordToBool (p.eval O (expPad x e)) =
          (wordToBool (p₁.eval O (expPad x e₁)) && wordToBool (p₂.eval O (expPad x e₂))) := by
  let e : PolyBound := e₁.maxB e₂
  have hpad1 := polyTimeFn_doubleUnary (PolyBound.linear 1)
    (polyTimeFn_comp (polyTimeFn_polyBound_unary e₁) polyTimeFn_fst)
  have hpad2 := polyTimeFn_doubleUnary (PolyBound.linear 1)
    (polyTimeFn_comp (polyTimeFn_polyBound_unary e₂) polyTimeFn_fst)
  obtain ⟨pp1, hpp1, ep1⟩ := hpad1
  obtain ⟨pp2, hpp2, ep2⟩ := hpad2
  let c1 : OracleProg := .comp p₁ (.pair .fst pp1)
  let c2 : OracleProg := .comp p₂ (.pair .fst pp2)
  refine ⟨.ite c1 (.comp .headBit c2) (.const [false]), e, fun h1 h2 => by
    simp [c1, c2, OracleProg.oracleFree, h1, h2, hpp1, hpp2], fun O x => ?_⟩
  have h1_le : 2 ^ (e₁.eval x.length) ≤ (expPad x e).length := by
    have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) (PolyBound.le_maxB_left e₁ e₂ x.length)
    have hlen : (expPad x e).length = 2 * x.length + 2 ^ ((e₁.maxB e₂).eval x.length) + 2 := by
      simp only [expPad, pairWord_length, unary_length, e]
    omega
  have h2_le : 2 ^ (e₂.eval x.length) ≤ (expPad x e).length := by
    have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) (PolyBound.le_maxB_right e₁ e₂ x.length)
    have hlen : (expPad x e).length = 2 * x.length + 2 ^ ((e₁.maxB e₂).eval x.length) + 2 := by
      simp only [expPad, pairWord_length, unary_length, e]
    omega
  have hp1_ev : pp1.eval O (expPad x e) = unary (2 ^ (e₁.eval x.length)) := by
    rw [OracleProg.eval_oracleFree_eq hpp1 O emptyOracle, ep1]
    simp only [expPad, unpairWord_pairWord, unary_length]
    congr 1; exact Nat.min_eq_left (Nat.le_trans h1_le (PolyBound.le_linear_one _))
  have hp2_ev : pp2.eval O (expPad x e) = unary (2 ^ (e₂.eval x.length)) := by
    rw [OracleProg.eval_oracleFree_eq hpp2 O emptyOracle, ep2]
    simp only [expPad, unpairWord_pairWord, unary_length]
    congr 1; exact Nat.min_eq_left (Nat.le_trans h2_le (PolyBound.le_linear_one _))
  have hfst : (unpairWord (expPad x e)).1 = x := by simp [expPad]
  simp only [c1, c2, OracleProg.eval, hfst, hp1_ev, hp2_ev]
  change wordToBool (if wordToBool (p₁.eval O (expPad x e₁)) = true then
    [wordToBool (p₂.eval O (expPad x e₂))] else [false]) = _
  cases wordToBool (p₁.eval O (expPad x e₁)) <;> simp

/-- `InEXP` is closed under complementation. -/
theorem inEXP_comp {L : Lang} (hL : InEXP L) : InEXP (compLang L) := by
  obtain ⟨p, e, hp, hev⟩ := hL
  exact ⟨.comp .notBit p, e, by simp [OracleProg.oracleFree, hp], fun x => by
    simp [OracleProg.eval, hev x, compLang]⟩

/-- `InEXP` satisfies `QuantifierClosedClass`. -/
theorem inEXP_quantifierClosed : QuantifierClosedClass InEXP where
  red_closed := by
    intro M L ⟨f, hf, hML⟩ ⟨p', e', hp', hev'⟩
    obtain ⟨p, e, hof, hev⟩ := exp_red_compiler p' e' hf
    exact ⟨p, e, hof hp', fun x => by rw [hev, hev', hML]⟩
  and_closed := by
    intro L₁ L₂ ⟨p₁, e₁, hp₁, hev₁⟩ ⟨p₂, e₂, hp₂, hev₂⟩
    obtain ⟨p, e, hof, hev⟩ := exp_and_compiler p₁ p₂ e₁ e₂
    exact ⟨p, e, hof hp₁ hp₂, fun x => by rw [hev, hev₁, hev₂]⟩
  or_closed := by
    intro L₁ L₂ h₁ h₂
    obtain ⟨p₁, e₁, hp₁, hev₁⟩ := inEXP_comp h₁
    obtain ⟨p₂, e₂, hp₂, hev₂⟩ := inEXP_comp h₂
    obtain ⟨p, e, hof, hev⟩ := exp_and_compiler p₁ p₂ e₁ e₂
    exact ⟨.comp .notBit p, e, by simp [OracleProg.oracleFree, hof hp₁ hp₂], fun x => by
      simp [OracleProg.eval, hev emptyOracle x, hev₁ x, hev₂ x, compLang]⟩
  exists_closed := by
    intro L ⟨L', q, ⟨p', e', hp', hev'⟩, hspec⟩
    obtain ⟨p, e, hof, hev⟩ := exp_exists_compiler p' q e'
    exact ⟨p, e, hof hp', fun x => Bool.eq_iff_iff.mpr <| by
      rw [hev emptyOracle x, hspec x]
      exact ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, by simpa [hev'] using h⟩,
             fun ⟨y, hy, h⟩ => ⟨y, hy, by simpa [hev'] using h⟩⟩⟩
  forall_closed := by
    intro L ⟨L', q, hL', hspec⟩
    obtain ⟨p', e', hp', hev'⟩ := inEXP_comp hL'
    obtain ⟨p, e, hof, hev⟩ := exp_exists_compiler p' q e'
    refine ⟨.comp .notBit p, e, by simp [OracleProg.oracleFree, hof hp'], fun x => ?_⟩
    apply Bool.eq_iff_iff.mpr
    simp only [OracleProg.eval, wordToBool_singleton, Bool.not_eq_true', Bool.eq_false_iff,
      ne_eq, hev emptyOracle x, hev', compLang, hspec x]
    push Not; exact ⟨fun h y hy => by simpa using h y hy, fun h y hy => by simpa using h y hy⟩

/-- `InEXPWithNP` is closed under complementation. -/
theorem inEXPWithNP_comp {L : Lang} (hL : InEXPWithNP L) : InEXPWithNP (compLang L) := by
  obtain ⟨O, hO, p, e, hev⟩ := hL
  exact ⟨O, hO, .comp .notBit p, e, fun x => by simp [OracleProg.eval, hev x, compLang]⟩

/-- `InEXPWithNP` satisfies `QuantifierClosedClass`. -/
theorem inEXPWithNP_quantifierClosed : QuantifierClosedClass InEXPWithNP where
  red_closed := by
    intro M L ⟨f, hf, hML⟩ ⟨O, hO, p', e', hev'⟩
    obtain ⟨p, e, _, hev⟩ := exp_red_compiler p' e' hf
    exact ⟨O, hO, p, e, fun x => by rw [hev, hev', hML]⟩
  and_closed := by
    intro L₁ L₂ ⟨O₁, hO₁, p₁, e₁, hev₁⟩ ⟨O₂, hO₂, p₂, e₂, hev₂⟩
    let O : Lang := fun w => if wordToBool w then O₁ w.tail else O₂ w.tail
    let q₁ : OracleProg := mapOracleProg p₁ (.consBit true)
    let q₂ : OracleProg := mapOracleProg p₂ (.consBit false)
    have hq₁ : ∀ x, q₁.eval O x = p₁.eval O₁ x := fun x => by
      have := eval_mapOracleProg O (g := .consBit true) rfl p₁ x
      simpa [q₁, O, OracleProg.eval, wordToBool] using this
    have hq₂ : ∀ x, q₂.eval O x = p₂.eval O₂ x := fun x => by
      have := eval_mapOracleProg O (g := .consBit false) rfl p₂ x
      simpa [q₂, O, OracleProg.eval, wordToBool] using this
    obtain ⟨p, e, _, hev⟩ := exp_and_compiler q₁ q₂ e₁ e₂
    exact ⟨O, inNP_tagged_union hO₁ hO₂, p, e, fun x => by rw [hev, hq₁, hq₂, hev₁, hev₂]⟩
  or_closed := by
    intro L₁ L₂ h₁ h₂
    obtain ⟨O₁, hO₁, p₁, e₁, hev₁⟩ := inEXPWithNP_comp h₁
    obtain ⟨O₂, hO₂, p₂, e₂, hev₂⟩ := inEXPWithNP_comp h₂
    let O : Lang := fun w => if wordToBool w then O₁ w.tail else O₂ w.tail
    let q₁ : OracleProg := mapOracleProg p₁ (.consBit true)
    let q₂ : OracleProg := mapOracleProg p₂ (.consBit false)
    have hq₁ : ∀ x, q₁.eval O x = p₁.eval O₁ x := fun x => by
      simpa [q₁, O, OracleProg.eval, wordToBool] using eval_mapOracleProg O (g := .consBit true) rfl p₁ x
    have hq₂ : ∀ x, q₂.eval O x = p₂.eval O₂ x := fun x => by
      simpa [q₂, O, OracleProg.eval, wordToBool] using eval_mapOracleProg O (g := .consBit false) rfl p₂ x
    obtain ⟨p, e, _, hev⟩ := exp_and_compiler q₁ q₂ e₁ e₂
    exact ⟨O, inNP_tagged_union hO₁ hO₂, .comp .notBit p, e, fun x => by
      simp [OracleProg.eval, hev, hq₁, hq₂, hev₁, hev₂, compLang]⟩
  exists_closed := by
    intro L ⟨L', q, ⟨O, hO, p', e', hev'⟩, hspec⟩
    obtain ⟨p, e, _, hev⟩ := exp_exists_compiler p' q e'
    exact ⟨O, hO, p, e, fun x => Bool.eq_iff_iff.mpr <| by
      rw [hev O x, hspec x]
      exact ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, by simpa [hev'] using h⟩,
             fun ⟨y, hy, h⟩ => ⟨y, hy, by simpa [hev'] using h⟩⟩⟩
  forall_closed := by
    intro L ⟨L', q, hL', hspec⟩
    obtain ⟨O, hO, p', e', hev'⟩ := inEXPWithNP_comp hL'
    obtain ⟨p, e, _, hev⟩ := exp_exists_compiler p' q e'
    refine ⟨O, hO, .comp .notBit p, e, fun x => Bool.eq_iff_iff.mpr ?_⟩
    simp only [OracleProg.eval, wordToBool_singleton, Bool.not_eq_true', Bool.eq_false_iff,
      ne_eq, hev O x, hev', compLang, hspec x]
    push Not; exact ⟨fun h y hy => by simpa using h y hy, fun h y hy => by simpa using h y hy⟩

/-- `InEXP ⊆ InNEXP`. -/
theorem inEXP_subset_inNEXP {L : Lang} (hL : InEXP L) : InNEXP L := by
  obtain ⟨p, e, hp, hev⟩ := hL
  have hV : InP (fun z =>
      wordToBool (p.eval emptyOracle (pairWord (unpairWord z).1 (unary (unpairWord z).2.length)))) :=
    ⟨.comp p (.pair .fst (.comp .lenUnary .snd)), by simp [OracleProg.oracleFree, hp], fun z => by
      simp [OracleProg.eval]⟩
  refine ⟨_, e, hV, fun x => ?_⟩
  constructor
  · intro hx
    refine ⟨unary (2 ^ (e.eval x.length)), unary_length _, ?_⟩
    simp only [unpairWord_pairWord, unary_length]
    exact (hev x).trans hx
  · rintro ⟨w, hwl, hw⟩
    rw [← hev x]
    simp only [unpairWord_pairWord, hwl] at hw
    exact hw

/-- `InNEXP ⊆ InEXPWithNP`. -/
theorem inNEXP_subset_inEXPWithNP {L : Lang} (hL : InNEXP L) : InEXPWithNP L := by
  obtain ⟨V, e, hV, hspec⟩ := hL
  let O : Lang := fun z =>
    @decide (∃ w : Word, w.length = (unpairWord z).2.length ∧ V (pairWord (unpairWord z).1 w) = true)
      (Classical.propDecidable _)
  have hO : InNP O := by
    let V' : Lang := fun zw =>
      V (pairWord (unpairWord (unpairWord zw).1).1
        ((unpairWord zw).2.take (unpairWord (unpairWord zw).1).2.length))
    have hmap : PolyTimeFn (fun zw =>
        pairWord (unpairWord (unpairWord zw).1).1
          ((unpairWord zw).2.take (unpairWord (unpairWord zw).1).2.length)) :=
      polyTimeFn_pair (polyTimeFn_comp polyTimeFn_fst polyTimeFn_fst)
        (polyTimeFn_takeLen polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd polyTimeFn_fst))
    refine ⟨V', PolyBound.linear 1, inP_red_closed ⟨_, hmap, fun _ => rfl⟩ hV, fun z => ?_⟩
    simp only [O, decide_eq_true_eq]
    constructor
    · rintro ⟨w, hwl, hw⟩
      have hle : w.length ≤ (PolyBound.linear 1).eval z.length :=
        Nat.le_trans (hwl ▸ unpairWord_snd_length_le z) (PolyBound.le_linear_one _)
      refine ⟨w ++ List.replicate ((PolyBound.linear 1).eval z.length - w.length) false,
        by simp; omega, ?_⟩
      simpa only [V', unpairWord_pairWord, List.take_left' hwl] using hw
    · rintro ⟨w, hwl, hw⟩
      refine ⟨w.take (unpairWord z).2.length, ?_, by simpa only [V', unpairWord_pairWord] using hw⟩
      have h1 := unpairWord_snd_length_le z
      have h2 := PolyBound.le_linear_one z.length
      simp only [List.length_take]; omega
  refine ⟨O, hO, .oracle, e, fun x => Bool.eq_iff_iff.mpr ?_⟩
  simp only [OracleProg.eval, wordToBool_singleton, O, decide_eq_true_eq, expPad,
    unpairWord_pairWord, unary_length, hspec x]


private theorem min_le_linear_pairWord {a : Nat} {x w : Word} (h : a ≤ w.length) :
    min a ((PolyBound.linear 1).eval (pairWord x w).length) = a :=
  Nat.min_eq_left (Nat.le_trans h (Nat.le_trans (by simp [pairWord_length]; omega)
    (PolyBound.le_linear_one _)))

private theorem pairWord_inB_le (q : PolyBound) (x y : Word) (hy : y.length = q.eval x.length) :
    (pairWord x y).length ≤
      ((((PolyBound.const 2).mul (PolyBound.linear 1)).add q).add (PolyBound.const 2)).eval x.length := by
  rw [pairWord_length, hy]
  have h2x : 2 * x.length ≤ ((PolyBound.const 2).mul (PolyBound.linear 1)).eval x.length := by
    rw [← PolyBound.eval_mul]
    exact Nat.mul_le_mul (PolyBound.le_const_eval 2 _) (PolyBound.le_linear_one _)
  have := PolyBound.eval_add_le ((PolyBound.const 2).mul (PolyBound.linear 1)) q x.length
  have := PolyBound.eval_add_le (((PolyBound.const 2).mul (PolyBound.linear 1)).add q)
    (PolyBound.const 2) x.length
  have := PolyBound.le_const_eval 2 x.length; omega

private theorem exp_add_one_ge (b : PolyBound) (n : Nat) :
    2 ^ (b.eval n) + 2 ^ (b.eval n) ≤ 2 ^ ((b.add (PolyBound.const 1)).eval n) := by
  have hsum : b.eval n + 1 ≤ (b.add (PolyBound.const 1)).eval n :=
    Nat.le_trans (Nat.add_le_add_left (PolyBound.le_const_eval 1 _) _)
      (PolyBound.eval_add_le b (PolyBound.const 1) n)
  have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) hsum
  rwa [Nat.pow_succ, Nat.mul_two] at hpow

private theorem flatMap_range_length {blk : Nat → Word} {S : Nat}
    (hblkl : ∀ j, (blk j).length = S) (n : Nat) :
    ((List.range n).flatMap blk).length = n * S := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.length_append, ih, hblkl, Nat.succ_mul]

private theorem flatMap_range_slice {blk : Nat → Word} {S : Nat}
    (hblkl : ∀ j, (blk j).length = S) :
    ∀ (n j : Nat), j < n → (((List.range n).flatMap blk).drop (j * S)).take S = blk j := by
  intro n; induction n with
  | zero => intro _ h; omega
  | succ n ih =>
      intro j hj; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      by_cases hlt : j < n
      · have hle : j * S ≤ ((List.range n).flatMap blk).length := by
          rw [flatMap_range_length hblkl]; exact Nat.mul_le_mul_right S (Nat.le_of_lt hlt)
        have hrem : S ≤ (((List.range n).flatMap blk).drop (j * S)).length := by
          rw [List.length_drop, flatMap_range_length hblkl]
          have := Nat.mul_le_mul_right S hlt; rw [Nat.succ_mul] at this; omega
        rw [List.drop_append_of_le_length hle, List.take_append_of_le_length hrem, ih j hlt]
      · obtain rfl : j = n := by omega
        rw [List.drop_left' (flatMap_range_length hblkl j), List.take_of_length_le (Nat.le_of_eq (hblkl j))]

private theorem flatMap_pad_slice {blk : Nat → Word} {S n total j : Nat}
    (hblkl : ∀ i, (blk i).length = S) (hj : j < n) :
    ((((List.range n).flatMap blk ++ List.replicate (total - n * S) false).drop (j * S)).take S) =
      blk j := by
  have hle : j * S ≤ ((List.range n).flatMap blk).length := by
    rw [flatMap_range_length hblkl]; exact Nat.mul_le_mul_right S (Nat.le_of_lt hj)
  have hrem : S ≤ (((List.range n).flatMap blk).drop (j * S)).length := by
    rw [List.length_drop, flatMap_range_length hblkl]
    have := Nat.mul_le_mul_right S hj; rw [Nat.succ_mul] at this; omega
  rw [List.drop_append_of_le_length hle, List.take_append_of_le_length hrem,
    flatMap_range_slice hblkl n j hj]

/-- `InNEXP` satisfies `QuantifierClosedClass`: closed under polynomial many-one reductions,
`&&`, `||`, `ExistsPolyOp`, and `ForallPolyOp` (via witness concatenation across `2 ^ q(|x|)`
exponential-length blocks). -/
theorem inNEXP_quantifierClosed : QuantifierClosedClass InNEXP where
  red_closed := by
    intro M L ⟨f, hf, hML⟩ ⟨V', e', hV', hspec'⟩
    obtain ⟨Bf, hBf⟩ := polyTimeFn_length_bound hf
    let e : PolyBound := e'.comp Bf
    have hlenFn := polyTimeFn_doubleUnary (PolyBound.linear 1)
      (polyTimeFn_comp (polyTimeFn_polyBound_unary e') (polyTimeFn_comp hf polyTimeFn_fst))
    have hmapW : PolyTimeFn (fun z => pairWord (f (unpairWord z).1)
        ((unpairWord z).2.take (min (2 ^ (e'.eval (f (unpairWord z).1).length))
          ((PolyBound.linear 1).eval z.length)))) := by
      obtain ⟨p, hp, ep⟩ := polyTimeFn_pair (polyTimeFn_comp hf polyTimeFn_fst)
        (polyTimeFn_takeLen polyTimeFn_snd hlenFn)
      exact ⟨p, hp, fun z => by simpa only [unary_length] using ep z⟩
    refine ⟨fun z => V' _, e, inP_red_closed ⟨_, hmapW, fun _ => rfl⟩ hV', fun x => ?_⟩
    rw [hML x, hspec' (f x)]
    have h2le : 2 ^ (e'.eval (f x).length) ≤ 2 ^ (e.eval x.length) :=
      Nat.pow_le_pow_right (by omega)
        (Nat.le_trans (e'.eval_mono (hBf x)) (PolyBound.eval_comp_le e' Bf x.length))
    constructor
    · rintro ⟨w', hw', hV'w⟩
      let w := w' ++ List.replicate (2 ^ (e.eval x.length) - w'.length) false
      have hwl : w.length = 2 ^ (e.eval x.length) := by simp [w]; omega
      refine ⟨w, hwl, ?_⟩
      simp only [unpairWord_pairWord, min_le_linear_pairWord (by omega : 2 ^ (e'.eval (f x).length) ≤ w.length)]
      simpa only [w, List.take_left' hw'] using hV'w
    · rintro ⟨w, hwl, hw⟩
      simp only [unpairWord_pairWord, min_le_linear_pairWord (by omega : 2 ^ (e'.eval (f x).length) ≤ w.length)] at hw
      exact ⟨w.take (2 ^ (e'.eval (f x).length)), by simp [List.length_take, hwl, h2le], hw⟩
  and_closed := by
    intro L₁ L₂ ⟨V₁, e₁, hV₁, hspec₁⟩ ⟨V₂, e₂, hV₂, hspec₂⟩
    let em := e₁.maxB e₂; let e := em.add (PolyBound.const 1)
    have hl1 := polyTimeFn_doubleUnary (PolyBound.linear 1)
      (polyTimeFn_comp (polyTimeFn_polyBound_unary e₁) polyTimeFn_fst)
    have hlm := polyTimeFn_doubleUnary (PolyBound.linear 1)
      (polyTimeFn_comp (polyTimeFn_polyBound_unary em) polyTimeFn_fst)
    have hl2 := polyTimeFn_doubleUnary (PolyBound.linear 1)
      (polyTimeFn_comp (polyTimeFn_polyBound_unary e₂) polyTimeFn_fst)
    have hm1 : PolyTimeFn (fun z => pairWord (unpairWord z).1 ((unpairWord z).2.take
        (min (2 ^ (e₁.eval (unpairWord z).1.length)) ((PolyBound.linear 1).eval z.length)))) := by
      obtain ⟨p, hp, ep⟩ := polyTimeFn_pair polyTimeFn_fst (polyTimeFn_takeLen polyTimeFn_snd hl1)
      exact ⟨p, hp, fun z => by simpa only [unary_length] using ep z⟩
    have hm2 : PolyTimeFn (fun z => pairWord (unpairWord z).1 (((unpairWord z).2.drop
        (min (2 ^ (em.eval (unpairWord z).1.length)) ((PolyBound.linear 1).eval z.length))).take
        (min (2 ^ (e₂.eval (unpairWord z).1.length)) ((PolyBound.linear 1).eval z.length)))) := by
      obtain ⟨p, hp, ep⟩ := polyTimeFn_pair polyTimeFn_fst
        (polyTimeFn_takeLen (polyTimeFn_dropLen polyTimeFn_snd hlm) hl2)
      exact ⟨p, hp, fun z => by simpa only [unary_length] using ep z⟩
    let V : Lang := fun z =>
      V₁ (pairWord (unpairWord z).1 ((unpairWord z).2.take
        (min (2 ^ (e₁.eval (unpairWord z).1.length)) ((PolyBound.linear 1).eval z.length)))) &&
      V₂ (pairWord (unpairWord z).1 (((unpairWord z).2.drop
        (min (2 ^ (em.eval (unpairWord z).1.length)) ((PolyBound.linear 1).eval z.length))).take
        (min (2 ^ (e₂.eval (unpairWord z).1.length)) ((PolyBound.linear 1).eval z.length))))
    have hV : InP V := (inPHLevel_bool_closed true 0).1
      (inP_red_closed ⟨_, hm1, fun _ => rfl⟩ hV₁) (inP_red_closed ⟨_, hm2, fun _ => rfl⟩ hV₂)
    refine ⟨V, e, hV, fun x => ?_⟩
    have h1m : 2 ^ (e₁.eval x.length) ≤ 2 ^ (em.eval x.length) :=
      Nat.pow_le_pow_right (by omega) (PolyBound.le_maxB_left e₁ e₂ x.length)
    have h2m : 2 ^ (e₂.eval x.length) ≤ 2 ^ (em.eval x.length) :=
      Nat.pow_le_pow_right (by omega) (PolyBound.le_maxB_right e₁ e₂ x.length)
    have hme : 2 ^ (em.eval x.length) + 2 ^ (em.eval x.length) ≤ 2 ^ (e.eval x.length) :=
      exp_add_one_ge em x.length
    simp only [Bool.and_eq_true, hspec₁ x, hspec₂ x]
    constructor
    · rintro ⟨⟨w₁, hw₁, hv₁⟩, ⟨w₂, hw₂, hv₂⟩⟩
      let b₁ := w₁ ++ List.replicate (2 ^ (em.eval x.length) - w₁.length) false
      let b₂ := w₂ ++ List.replicate (2 ^ (e.eval x.length) - 2 ^ (em.eval x.length) - w₂.length) false
      have hb₁l : b₁.length = 2 ^ (em.eval x.length) := by simp [b₁]; omega
      have hwl : (b₁ ++ b₂).length = 2 ^ (e.eval x.length) := by simp [b₁, b₂]; omega
      refine ⟨b₁ ++ b₂, hwl, ?_⟩
      simp only [V, unpairWord_pairWord, Bool.and_eq_true,
        min_le_linear_pairWord (by omega : 2 ^ (e₁.eval x.length) ≤ (b₁ ++ b₂).length),
        min_le_linear_pairWord (by omega : 2 ^ (em.eval x.length) ≤ (b₁ ++ b₂).length),
        min_le_linear_pairWord (by omega : 2 ^ (e₂.eval x.length) ≤ (b₁ ++ b₂).length)]
      rw [List.take_append_of_le_length (by omega), List.drop_left' hb₁l]
      exact ⟨by simpa only [b₁, List.take_left' hw₁] using hv₁,
             by simpa only [b₂, List.take_left' hw₂] using hv₂⟩
    · rintro ⟨w, hwl, hw⟩
      simp only [V, unpairWord_pairWord, Bool.and_eq_true,
        min_le_linear_pairWord (by omega : 2 ^ (e₁.eval x.length) ≤ w.length),
        min_le_linear_pairWord (by omega : 2 ^ (em.eval x.length) ≤ w.length),
        min_le_linear_pairWord (by omega : 2 ^ (e₂.eval x.length) ≤ w.length)] at hw
      exact ⟨⟨w.take (2 ^ (e₁.eval x.length)), by simp only [List.length_take, hwl]; omega, hw.1⟩,
        ⟨(w.drop (2 ^ (em.eval x.length))).take (2 ^ (e₂.eval x.length)),
          by simp only [List.length_take, List.length_drop, hwl]; omega, hw.2⟩⟩
  or_closed := by
    intro L₁ L₂ ⟨V₁, e₁, hV₁, hspec₁⟩ ⟨V₂, e₂, hV₂, hspec₂⟩
    let em := e₁.maxB e₂; let e := em.add (PolyBound.const 1)
    have hl1 := polyTimeFn_doubleUnary (PolyBound.linear 1)
      (polyTimeFn_comp (polyTimeFn_polyBound_unary e₁) polyTimeFn_fst)
    have hl2 := polyTimeFn_doubleUnary (PolyBound.linear 1)
      (polyTimeFn_comp (polyTimeFn_polyBound_unary e₂) polyTimeFn_fst)
    have hm1 : PolyTimeFn (fun z => pairWord (unpairWord z).1 ((unpairWord z).2.tail.take
        (min (2 ^ (e₁.eval (unpairWord z).1.length)) ((PolyBound.linear 1).eval z.length)))) := by
      obtain ⟨p, hp, ep⟩ := polyTimeFn_pair polyTimeFn_fst
        (polyTimeFn_takeLen (polyTimeFn_comp polyTimeFn_tailWord polyTimeFn_snd) hl1)
      exact ⟨p, hp, fun z => by simpa only [unary_length] using ep z⟩
    have hm2 : PolyTimeFn (fun z => pairWord (unpairWord z).1 ((unpairWord z).2.tail.take
        (min (2 ^ (e₂.eval (unpairWord z).1.length)) ((PolyBound.linear 1).eval z.length)))) := by
      obtain ⟨p, hp, ep⟩ := polyTimeFn_pair polyTimeFn_fst
        (polyTimeFn_takeLen (polyTimeFn_comp polyTimeFn_tailWord polyTimeFn_snd) hl2)
      exact ⟨p, hp, fun z => by simpa only [unary_length] using ep z⟩
    have htag : InP (fun z => wordToBool (unpairWord z).2) :=
      ⟨.comp .headBit .snd, rfl, fun z => by simp [OracleProg.eval]⟩
    have hntag : InP (fun z => !wordToBool (unpairWord z).2) :=
      ⟨.comp .notBit .snd, rfl, fun z => by simp [OracleProg.eval]⟩
    let V : Lang := fun z =>
      (wordToBool (unpairWord z).2 && V₁ (pairWord (unpairWord z).1 ((unpairWord z).2.tail.take
        (min (2 ^ (e₁.eval (unpairWord z).1.length)) ((PolyBound.linear 1).eval z.length))))) ||
      (!wordToBool (unpairWord z).2 && V₂ (pairWord (unpairWord z).1 ((unpairWord z).2.tail.take
        (min (2 ^ (e₂.eval (unpairWord z).1.length)) ((PolyBound.linear 1).eval z.length)))))
    have hV : InP V := (inPHLevel_bool_closed true 0).2
      ((inPHLevel_bool_closed true 0).1 htag (inP_red_closed ⟨_, hm1, fun _ => rfl⟩ hV₁))
      ((inPHLevel_bool_closed true 0).1 hntag (inP_red_closed ⟨_, hm2, fun _ => rfl⟩ hV₂))
    refine ⟨V, e, hV, fun x => ?_⟩
    have h1m : 2 ^ (e₁.eval x.length) ≤ 2 ^ (em.eval x.length) :=
      Nat.pow_le_pow_right (by omega) (PolyBound.le_maxB_left e₁ e₂ x.length)
    have h2m : 2 ^ (e₂.eval x.length) ≤ 2 ^ (em.eval x.length) :=
      Nat.pow_le_pow_right (by omega) (PolyBound.le_maxB_right e₁ e₂ x.length)
    have hme : 2 ^ (em.eval x.length) + 2 ^ (em.eval x.length) ≤ 2 ^ (e.eval x.length) :=
      exp_add_one_ge em x.length
    have hpos := Nat.two_pow_pos (em.eval x.length)
    simp only [Bool.or_eq_true, hspec₁ x, hspec₂ x]
    constructor
    · rintro (⟨w₁, hw₁, hv₁⟩ | ⟨w₂, hw₂, hv₂⟩)
      · let w := true :: (w₁ ++ List.replicate (2 ^ (e.eval x.length) - 1 - w₁.length) false)
        have hwl : w.length = 2 ^ (e.eval x.length) := by simp [w]; omega
        refine ⟨w, hwl, ?_⟩
        simp only [V, unpairWord_pairWord,
          min_le_linear_pairWord (by omega : 2 ^ (e₁.eval x.length) ≤ w.length),
          min_le_linear_pairWord (by omega : 2 ^ (e₂.eval x.length) ≤ w.length)]
        simp only [w, wordToBool, List.tail_cons, List.take_left' hw₁, hv₁, Bool.true_and, Bool.true_or]
      · let w := false :: (w₂ ++ List.replicate (2 ^ (e.eval x.length) - 1 - w₂.length) false)
        have hwl : w.length = 2 ^ (e.eval x.length) := by simp [w]; omega
        refine ⟨w, hwl, ?_⟩
        simp only [V, unpairWord_pairWord,
          min_le_linear_pairWord (by omega : 2 ^ (e₁.eval x.length) ≤ w.length),
          min_le_linear_pairWord (by omega : 2 ^ (e₂.eval x.length) ≤ w.length)]
        simp only [w, wordToBool, List.tail_cons, List.take_left' hw₂, hv₂, Bool.false_and,
          Bool.not_false, Bool.true_and, Bool.false_or]
    · rintro ⟨w, hwl, hw⟩
      simp only [V, unpairWord_pairWord, Bool.or_eq_true, Bool.and_eq_true,
        min_le_linear_pairWord (by omega : 2 ^ (e₁.eval x.length) ≤ w.length),
        min_le_linear_pairWord (by omega : 2 ^ (e₂.eval x.length) ≤ w.length)] at hw
      cases hw with
      | inl h => left; exact ⟨w.tail.take (2 ^ (e₁.eval x.length)),
          by simp only [List.length_take, List.length_tail, hwl]; omega, h.2⟩
      | inr h => right; exact ⟨w.tail.take (2 ^ (e₂.eval x.length)),
          by simp only [List.length_take, List.length_tail, hwl]; omega, h.2⟩
  exists_closed := by
    intro L ⟨L', q, ⟨V', e', hV', hspec'⟩, hspec⟩
    let inB : PolyBound := (((PolyBound.const 2).mul (PolyBound.linear 1)).add q).add (PolyBound.const 2)
    let eMax : PolyBound := e'.comp inB; let e : PolyBound := (q.maxB eMax).add (PolyBound.const 1)
    have hqu := polyTimeFn_comp (polyTimeFn_polyBound_unary q) polyTimeFn_fst
    have hxyFn := polyTimeFn_pair polyTimeFn_fst (polyTimeFn_takeLen polyTimeFn_snd hqu)
    have hsubLen := polyTimeFn_doubleUnary (PolyBound.linear 1)
      (polyTimeFn_comp (polyTimeFn_polyBound_unary e') hxyFn)
    have hmapW : PolyTimeFn (fun z =>
        pairWord (pairWord (unpairWord z).1 ((unpairWord z).2.take (q.eval (unpairWord z).1.length)))
          (((unpairWord z).2.drop (q.eval (unpairWord z).1.length)).take
            (min (2 ^ (e'.eval (pairWord (unpairWord z).1
              ((unpairWord z).2.take (q.eval (unpairWord z).1.length))).length))
              ((PolyBound.linear 1).eval z.length)))) := by
      obtain ⟨p, hp, ep⟩ := polyTimeFn_pair hxyFn
        (polyTimeFn_takeLen (polyTimeFn_dropLen polyTimeFn_snd hqu) hsubLen)
      exact ⟨p, hp, fun z => by simpa only [unary_length] using ep z⟩
    refine ⟨fun z => V' _, e, inP_red_closed ⟨_, hmapW, fun _ => rfl⟩ hV', fun x => ?_⟩
    rw [hspec x]
    have hsub_le : ∀ y : Word, y.length = q.eval x.length →
        2 ^ (e'.eval (pairWord x y).length) ≤ 2 ^ ((q.maxB eMax).eval x.length) := fun y hy =>
      Nat.pow_le_pow_right (by omega) <|
        Nat.le_trans (Nat.le_trans (e'.eval_mono (pairWord_inB_le q x y hy))
          (PolyBound.eval_comp_le e' inB x.length)) (PolyBound.le_maxB_right q eMax x.length)
    have hcap : q.eval x.length + 2 ^ ((q.maxB eMax).eval x.length) ≤ 2 ^ (e.eval x.length) := by
      have h1 : 2 ^ ((q.maxB eMax).eval x.length) + 2 ^ ((q.maxB eMax).eval x.length) ≤ 2 ^ (e.eval x.length) :=
        exp_add_one_ge (q.maxB eMax) x.length
      have h2 : q.eval x.length < 2 ^ ((q.maxB eMax).eval x.length) :=
        Nat.lt_of_le_of_lt (PolyBound.le_maxB_left q eMax x.length) Nat.lt_two_pow_self
      omega
    constructor
    · rintro ⟨y, hyl, hLy⟩
      obtain ⟨w', hw', hv'⟩ := (hspec' (pairWord x y)).mp hLy
      have hsub2 := hsub_le y hyl
      let W := y ++ (w' ++ List.replicate (2 ^ (e.eval x.length) - y.length - w'.length) false)
      have hWl : W.length = 2 ^ (e.eval x.length) := by simp [W]; omega
      refine ⟨W, hWl, ?_⟩
      simp only [unpairWord_pairWord]
      have hty : W.take (q.eval x.length) = y := List.take_left' hyl
      have hdy : W.drop (q.eval x.length) = w' ++ List.replicate (2 ^ (e.eval x.length) - y.length - w'.length) false :=
        List.drop_left' hyl
      rw [hty, hdy, min_le_linear_pairWord (by rw [hWl]; omega), List.take_left' hw']
      exact hv'
    · rintro ⟨W, hWl, hVW⟩
      let y := W.take (q.eval x.length)
      have hyl : y.length = q.eval x.length := by
        simp only [y, List.length_take]
        exact Nat.min_eq_left (Nat.le_trans (Nat.le_add_right _ _) (hWl ▸ hcap))
      have hsub2 := hsub_le y hyl
      simp only [unpairWord_pairWord] at hVW
      change V' (pairWord (pairWord x y) ((W.drop (q.eval x.length)).take
        (min (2 ^ (e'.eval (pairWord x y).length)) ((PolyBound.linear 1).eval (pairWord x W).length)))) = true at hVW
      rw [min_le_linear_pairWord (by rw [hWl]; omega)] at hVW
      exact ⟨y, hyl, (hspec' (pairWord x y)).mpr ⟨(W.drop (q.eval x.length)).take
        (2 ^ (e'.eval (pairWord x y).length)),
        by simp only [List.length_take, List.length_drop, hWl]; omega, hVW⟩⟩
  forall_closed := by
    intro L ⟨L', q, ⟨V', e', hV', hspec'⟩, hspec⟩
    let inB : PolyBound := (((PolyBound.const 2).mul (PolyBound.linear 1)).add q).add (PolyBound.const 2)
    let eMax : PolyBound := e'.comp inB; let e : PolyBound := q.add eMax
    have hqu := polyTimeFn_comp (polyTimeFn_polyBound_unary q) polyTimeFn_fst
    have hpowQ := polyTimeFn_doubleUnary (PolyBound.linear 1) hqu
    have hstride := polyTimeFn_doubleUnary (PolyBound.linear 1)
      (polyTimeFn_comp (polyTimeFn_polyBound_unary eMax) polyTimeFn_fst)
    have hzeros : PolyTimeFn (fun z => List.replicate (q.eval (unpairWord z).1.length) false) := by
      obtain ⟨pq, hpq, eqp⟩ := hqu
      refine ⟨.iter (q.add (PolyBound.const 1)) pq (.const []) (.comp (.consBit false) .snd),
        by simp [OracleProg.oracleFree, hpq], fun z => ?_⟩
      simp only [OracleProg.eval, eqp, unary_length]
      have hqle : q.eval (unpairWord z).1.length ≤ (q.add (PolyBound.const 1)).eval z.length :=
        Nat.le_trans (q.eval_mono (unpairWord_fst_length_le z))
          (Nat.le_trans (Nat.le_add_right _ _) (PolyBound.eval_add_le q (PolyBound.const 1) z.length))
      have hinv : ∀ k ≤ q.eval (unpairWord z).1.length,
          iterSteps ((q.add (PolyBound.const 1)).eval z.length)
            (fun s => false :: (unpairWord (pairWord z s)).2) k
            ([].take ((q.add (PolyBound.const 1)).eval z.length)) = List.replicate k false := by
        intro k; induction k with
        | zero => intro _; simp [iterSteps]
        | succ k ih =>
            intro hk
            have hst : ∀ m g c s0, iterSteps c g (m + 1) s0 = (g (iterSteps c g m s0)).take c := by
              intro m; induction m with
              | zero => intro _ _ _; rfl
              | succ m ihm => intro g c s0; simp only [iterSteps]; exact ihm g c _
            rw [hst, ih (Nat.le_of_succ_le hk), unpairWord_pairWord]
            exact List.take_of_length_le (by simp; omega)
      exact hinv _ (Nat.le_refl _)
    have hV'fn : PolyTimeFn (fun w => [V' w]) := (inP_iff_polyTimeFn_indicator V').mp hV'
    let cap : PolyBound := ((PolyBound.const 4).mul (PolyBound.linear 1)).add (PolyBound.const 32)
    have hstep : PolyTimeFn (fun s =>
        let z := (unpairWord s).1; let st := (unpairWord s).2
        let ok := wordToBool (unpairWord st).1
        let y := (unpairWord (unpairWord st).2).1
        let rem := (unpairWord (unpairWord st).2).2
        let S := min (2 ^ (eMax.eval (unpairWord z).1.length)) ((PolyBound.linear 1).eval z.length)
        let subL := min (2 ^ (e'.eval (pairWord (unpairWord z).1 y).length))
          ((PolyBound.linear 1).eval s.length)
        pairWord [ok && V' (pairWord (pairWord (unpairWord z).1 y) ((rem.take S).take subL))]
          (pairWord (incWord y) (rem.drop S))) := by
      have hz := polyTimeFn_fst; have hst := polyTimeFn_snd
      have hx := polyTimeFn_comp polyTimeFn_fst hz
      have hok := polyTimeFn_comp polyTimeFn_headBit (polyTimeFn_comp polyTimeFn_fst hst)
      have hy := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd hst)
      have hrem := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd hst)
      have hS := polyTimeFn_comp hstride hz; have hxy := polyTimeFn_pair hx hy
      have hsubL := polyTimeFn_doubleUnary (PolyBound.linear 1)
        (polyTimeFn_comp (polyTimeFn_polyBound_unary e') hxy)
      have hcur := polyTimeFn_comp hV'fn (polyTimeFn_pair hxy
        (polyTimeFn_takeLen (polyTimeFn_takeLen hrem hS) hsubL))
      obtain ⟨p, hp, ep⟩ := polyTimeFn_pair (polyTimeFn_boolComb (· && ·) hok hcur)
        (polyTimeFn_pair (polyTimeFn_comp polyTimeFn_incWord hy) (polyTimeFn_dropLen hrem hS))
      exact ⟨p, hp, fun s => by simpa only [unary_length] using ep s⟩
    obtain ⟨p, hp, ep⟩ := polyTimeFn_comp polyTimeFn_fst <| polyTimeFn_iter cap hpowQ
      (polyTimeFn_pair (polyTimeFn_const [true]) (polyTimeFn_pair hzeros polyTimeFn_snd)) hstep
    refine ⟨fun z => wordToBool (p.eval emptyOracle z), e, ⟨p, hp, fun _ => rfl⟩, fun x => ?_⟩
    rw [hspec x]
    set m := q.eval x.length; set S := 2 ^ (eMax.eval x.length)
    have hprod : 2 ^ m * S ≤ 2 ^ (e.eval x.length) := by
      have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) (PolyBound.eval_add_le q eMax x.length)
      rwa [Nat.pow_add] at hpow
    have hsub_le : ∀ y : Word, y.length = m → 2 ^ (e'.eval (pairWord x y).length) ≤ S := fun y hy =>
      Nat.pow_le_pow_right (by omega)
        (Nat.le_trans (e'.eval_mono (pairWord_inB_le q x y hy)) (PolyBound.eval_comp_le e' inB x.length))
    have h2m_le : 2 ^ m ≤ 2 ^ (e.eval x.length) :=
      Nat.le_trans (by simpa using Nat.mul_le_mul_left (2 ^ m) (Nat.two_pow_pos (eMax.eval x.length))) hprod
    have hS_le : S ≤ 2 ^ (e.eval x.length) :=
      Nat.le_trans (by simpa using Nat.mul_le_mul_right S (Nat.two_pow_pos m)) hprod
    have hm_le : m ≤ 2 ^ (e.eval x.length) := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) h2m_le
    have hloop_ok : ∀ (W : Word), W.length = 2 ^ (e.eval x.length) →
        (wordToBool (p.eval emptyOracle (pairWord x W)) = true ↔
          ∀ j < 2 ^ m, V' (pairWord (pairWord x (wordOfNat m j))
            (((W.drop (j * S)).take S).take (2 ^ (e'.eval (pairWord x (wordOfNat m j)).length)))) = true) := by
      intro W hWl; set z := pairWord x W
      have hcap_ok : ∀ (ok : Bool) (y rem : Word), y.length = m → rem.length ≤ W.length →
          (pairWord [ok] (pairWord y rem)).length ≤ cap.eval z.length := fun ok y rem hy hrem => by
        simp only [pairWord_length, List.length_singleton, hy]
        have hzW : W.length ≤ z.length := by simp only [z, pairWord_length]; omega
        have h4 : 4 * z.length ≤ ((PolyBound.const 4).mul (PolyBound.linear 1)).eval z.length := by
          rw [← PolyBound.eval_mul]
          exact Nat.mul_le_mul (PolyBound.le_const_eval 4 _) (PolyBound.le_linear_one _)
        have := PolyBound.le_const_eval 32 z.length
        have := PolyBound.eval_add_le ((PolyBound.const 4).mul (PolyBound.linear 1)) (PolyBound.const 32) z.length
        dsimp only [cap]; omega
      have hminQ : min (2 ^ m) ((PolyBound.linear 1).eval z.length) = 2 ^ m :=
        min_le_linear_pairWord (by rw [hWl]; exact h2m_le)
      have hminS : min S ((PolyBound.linear 1).eval z.length) = S :=
        min_le_linear_pairWord (by rw [hWl]; exact hS_le)
      let stFn : Word → Word := fun st =>
        let ok' := wordToBool (unpairWord st).1
        let y := (unpairWord (unpairWord st).2).1
        let rem' := (unpairWord (unpairWord st).2).2
        let subL := min (2 ^ (e'.eval (pairWord x y).length))
          ((PolyBound.linear 1).eval (pairWord z st).length)
        pairWord [ok' && V' (pairWord (pairWord x y) ((rem'.take S).take subL))]
          (pairWord (incWord y) (rem'.drop S))
      have hminSub : ∀ (ok : Bool) (start : Nat) (rem : Word),
          min (2 ^ (e'.eval (pairWord x (wordOfNat m start)).length))
              ((PolyBound.linear 1).eval
                (pairWord z (pairWord [ok] (pairWord (wordOfNat m start) rem))).length) =
              2 ^ (e'.eval (pairWord x (wordOfNat m start)).length) := fun ok start rem =>
        Nat.min_eq_left <| Nat.le_trans (hsub_le _ (wordOfNat_length m _)) <|
          Nat.le_trans hS_le <| Nat.le_trans (by simp [z, pairWord_length, hWl]; omega)
            (PolyBound.le_linear_one _)
      have hinv : ∀ (steps start : Nat) (ok : Bool) (rem : Word), rem.length ≤ W.length →
          (wordToBool (unpairWord (iterSteps (cap.eval z.length) stFn steps
            (pairWord [ok] (pairWord (wordOfNat m start) rem)))).1 = true ↔
            ok = true ∧ ∀ j < steps, V' (pairWord (pairWord x (wordOfNat m (start + j)))
              (((rem.drop (j * S)).take S).take
                (2 ^ (e'.eval (pairWord x (wordOfNat m (start + j))).length)))) = true) := by
        intro steps; induction steps with
        | zero => intro start ok rem _; simp [iterSteps]
        | succ steps ih =>
            intro start ok rem hrem
            have hst_val : stFn (pairWord [ok] (pairWord (wordOfNat m start) rem)) =
                pairWord [ok && V' (pairWord (pairWord x (wordOfNat m start))
                  ((rem.take S).take (2 ^ (e'.eval (pairWord x (wordOfNat m start)).length))))]
                  (pairWord (wordOfNat m (start + 1)) (rem.drop S)) := by
              simp only [stFn, unpairWord_pairWord, wordToBool_singleton, hminSub ok start rem,
                incWord_wordOfNat]
            have htk := List.take_of_length_le (hcap_ok
              (ok && V' (pairWord (pairWord x (wordOfNat m start))
                ((rem.take S).take (2 ^ (e'.eval (pairWord x (wordOfNat m start)).length)))))
              (wordOfNat m (start + 1)) (rem.drop S)
              (wordOfNat_length m _) (Nat.le_trans (by simp [List.length_drop]) hrem))
            simp only [iterSteps, hst_val, htk]
            rw [ih (start + 1) _ (rem.drop S) (Nat.le_trans (by simp [List.length_drop]) hrem)]
            simp only [Bool.and_eq_true]
            constructor
            · rintro ⟨⟨hok, h0⟩, hrest⟩
              refine ⟨hok, fun j hj => ?_⟩
              cases j with
              | zero => simpa using h0
              | succ j =>
                  have h := hrest j (Nat.lt_of_succ_lt_succ hj); rw [List.drop_drop] at h
                  simpa [Nat.succ_mul, Nat.add_comm S _, Nat.add_assoc, Nat.add_comm 1 j] using h
            · rintro ⟨hok, hall⟩
              refine ⟨⟨hok, by simpa using hall 0 (Nat.succ_pos _)⟩, fun j hj => ?_⟩
              have h := hall (j + 1) (Nat.succ_lt_succ hj); rw [List.drop_drop]
              simpa [Nat.succ_mul, Nat.add_comm S _, Nat.add_assoc, Nat.add_comm 1 j] using h
      rw [ep z]
      have hinit : (pairWord [true] (pairWord (wordOfNat m 0) W)).take (cap.eval z.length) =
          pairWord [true] (pairWord (wordOfNat m 0) W) :=
        List.take_of_length_le (hcap_ok true (wordOfNat m 0) W (wordOfNat_length m 0) (Nat.le_refl _))
      have hfn_eq : (fun st =>
          let z' := (unpairWord (pairWord z st)).1
          let st' := (unpairWord (pairWord z st)).2
          let ok' := wordToBool (unpairWord st').1
          let y := (unpairWord (unpairWord st').2).1
          let rem' := (unpairWord (unpairWord st').2).2
          let S' := min (2 ^ (eMax.eval (unpairWord z').1.length)) ((PolyBound.linear 1).eval z'.length)
          let subL := min (2 ^ (e'.eval (pairWord (unpairWord z').1 y).length))
            ((PolyBound.linear 1).eval (pairWord z st).length)
          pairWord [ok' && V' (pairWord (pairWord (unpairWord z').1 y) ((rem'.take S').take subL))]
            (pairWord (incWord y) (rem'.drop S'))) = stFn := by
        funext st; simp only [stFn, unpairWord_pairWord, z, S, hminS]
      simp only [hfn_eq]
      simp only [z, unpairWord_pairWord, unary_length]
      rw [show min (2 ^ m) ((PolyBound.linear 1).eval (pairWord x W).length) = 2 ^ m from hminQ,
        ← wordOfNat_zero m, hinit, hinv (2 ^ m) 0 true W (Nat.le_refl _)]
      simp
    constructor
    · intro hall
      have hex : ∀ j : Nat, ∃ b : Word, b.length = S ∧
          (j < 2 ^ m → V' (pairWord (pairWord x (wordOfNat m j))
            (b.take (2 ^ (e'.eval (pairWord x (wordOfNat m j)).length)))) = true) := fun j => by
        by_cases hj : j < 2 ^ m
        · obtain ⟨w, hwl, hw⟩ := (hspec' (pairWord x (wordOfNat m j))).mp (hall _ (wordOfNat_length m j))
          have hle := hsub_le (wordOfNat m j) (wordOfNat_length m j)
          refine ⟨w ++ List.replicate (S - w.length) false, by simp; omega, fun _ => ?_⟩
          rwa [List.take_left' hwl]
        · exact ⟨List.replicate S false, by simp, fun h => absurd h hj⟩
      choose blk hblkl hblkv using hex
      let W := (List.range (2 ^ m)).flatMap blk ++ List.replicate (2 ^ (e.eval x.length) - 2 ^ m * S) false
      have hWl : W.length = 2 ^ (e.eval x.length) := by
        simp [W, flatMap_range_length hblkl]; omega
      refine ⟨W, hWl, (hloop_ok W hWl).mpr fun j hj => ?_⟩
      rw [flatMap_pad_slice hblkl hj]
      exact hblkv j hj
    · rintro ⟨W, hWl, hVW⟩ y hyl
      have hall := (hloop_ok W hWl).mp hVW
      have hj : natOfWord y < 2 ^ m := hyl ▸ natOfWord_lt y
      have heq : wordOfNat m (natOfWord y) = y := hyl ▸ wordOfNat_natOfWord y
      have hv := hall (natOfWord y) hj; rw [heq] at hv
      have hsub := hsub_le y hyl
      have hrem : S ≤ (W.drop (natOfWord y * S)).length := by
        rw [List.length_drop, hWl]
        have := Nat.mul_le_mul_right S hj; rw [Nat.succ_mul] at this; omega
      refine (hspec' (pairWord x y)).mpr ⟨(((W.drop (natOfWord y * S)).take S).take
        (2 ^ (e'.eval (pairWord x y).length))), ?_, hv⟩
      simp only [List.length_take]; omega

/-! ### Sipser–Gács–Lautemann (`BPP ⊆ Σ_2^P`) and CJSW '24 Corollary 5.4 -/

/-- Bitwise XOR of two words of equal length (`List.zipWith (· != ·)`). -/
def xorWord (u v : Word) : Word := List.zipWith (· != ·) u v

/-- `xorWord` on paired equal-length words is `PolyTimeFn`. -/
theorem polyTimeFn_xorWord : PolyTimeFn (fun z => xorWord (unpairWord z).1 (unpairWord z).2) := by
  let cap : PolyBound := ((PolyBound.const 6).mul (PolyBound.linear 1)).add (PolyBound.const 16)
  let step : Word → Word := fun w =>
    let st := (unpairWord w).2
    let u := (unpairWord st).1
    let v := (unpairWord (unpairWord st).2).1
    let out := (unpairWord (unpairWord st).2).2
    if u == [] then pairWord [] (pairWord [] out)
    else if v == [] then pairWord [] (pairWord [] out)
    else pairWord u.tail (pairWord v.tail (out ++ [wordToBool u != wordToBool v]))
  have hstep : PolyTimeFn step := by
    have hst := polyTimeFn_snd
    have hu := polyTimeFn_comp polyTimeFn_fst hst
    have hv := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd hst)
    have hout := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd hst)
    have hdone := polyTimeFn_pair (polyTimeFn_const []) (polyTimeFn_pair (polyTimeFn_const []) hout)
    have hhu : PolyTimeFn (fun w => [wordToBool (unpairWord (unpairWord w).2).1]) :=
      polyTimeFn_comp polyTimeFn_headBit hu
    have hhv : PolyTimeFn (fun w => [wordToBool (unpairWord (unpairWord (unpairWord w).2).2).1]) :=
      polyTimeFn_comp polyTimeFn_headBit hv
    have hbit := polyTimeFn_boolComb (· != ·) hhu hhv
    have hbr := polyTimeFn_pair (polyTimeFn_comp polyTimeFn_tailWord hu)
      (polyTimeFn_pair (polyTimeFn_comp polyTimeFn_tailWord hv) (polyTimeFn_append hout hbit))
    exact polyTimeFn_ite (polyTimeFn_eq hu (polyTimeFn_const [])) hdone
      (polyTimeFn_ite (polyTimeFn_eq hv (polyTimeFn_const [])) hdone hbr)
  have hloop := polyTimeFn_iter cap polyTimeFn_fst
    (polyTimeFn_pair polyTimeFn_fst (polyTimeFn_pair polyTimeFn_snd (polyTimeFn_const []))) hstep
  obtain ⟨p, hp, ep⟩ := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd hloop)
  refine ⟨p, hp, fun z => ?_⟩
  rw [ep z]
  have hcap_ok : ∀ u v out : Word, u.length + v.length + out.length ≤ 2 * z.length →
      (pairWord u (pairWord v out)).length ≤ cap.eval z.length := fun u v out hle => by
    simp only [pairWord_length]
    have h6 : 6 * z.length ≤ ((PolyBound.const 6).mul (PolyBound.linear 1)).eval z.length := by
      rw [← PolyBound.eval_mul]
      exact Nat.mul_le_mul (PolyBound.le_const_eval 6 _) (PolyBound.le_linear_one _)
    have := PolyBound.le_const_eval 16 z.length
    have := PolyBound.eval_add_le ((PolyBound.const 6).mul (PolyBound.linear 1)) (PolyBound.const 16) z.length
    dsimp only [cap]; omega
  have hspec : ∀ (k : Nat) (u v out : Word), u.length ≤ k → u.length + v.length + out.length ≤ 2 * z.length →
      (unpairWord (unpairWord (iterSteps (cap.eval z.length) (fun s => step (pairWord z s)) k
        (pairWord u (pairWord v out)))).2).2 = out ++ xorWord u v := by
    intro k; induction k with
    | zero =>
        intro u v out hk _
        cases List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hk)
        simp [iterSteps, xorWord]
    | succ k ih =>
        intro u v out hk hsum
        cases u with
        | nil =>
            have hst : step (pairWord z (pairWord [] (pairWord v out))) = pairWord [] (pairWord [] out) := by
              simp [step]
            have htk := List.take_of_length_le (hcap_ok [] [] out (by simp at hsum ⊢; omega))
            simp only [iterSteps, hst, htk]
            simpa [xorWord] using ih [] [] out (by simp) (by simp at hsum ⊢; omega)
        | cons a ut =>
            cases v with
            | nil =>
                have hst : step (pairWord z (pairWord (a :: ut) (pairWord [] out))) =
                    pairWord [] (pairWord [] out) := by simp [step]
                have htk := List.take_of_length_le (hcap_ok [] [] out (by simp at hsum ⊢; omega))
                simp only [iterSteps, hst, htk]
                simpa [xorWord] using ih [] [] out (by simp) (by simp at hsum ⊢; omega)
            | cons b vt =>
                have hst : step (pairWord z (pairWord (a :: ut) (pairWord (b :: vt) out))) =
                    pairWord ut (pairWord vt (out ++ [a != b])) := by
                  simp only [step, unpairWord_pairWord, List.tail_cons]
                  cases a <;> cases b <;> rfl
                have htk := List.take_of_length_le (hcap_ok ut vt (out ++ [a != b])
                  (by simp at hsum ⊢; omega))
                simp only [iterSteps, hst, htk]
                rw [ih ut vt (out ++ [a != b]) (by simp at hk; omega) (by simp at hsum ⊢; omega)]
                simp [xorWord, List.append_assoc]
  have hsum0 : (unpairWord z).1.length + (unpairWord z).2.length + 0 ≤ 2 * z.length := by
    have h1 := unpairWord_fst_length_le z; have h2 := unpairWord_snd_length_le z; omega
  have hinit : (pairWord (unpairWord z).1 (pairWord (unpairWord z).2 [])).take (cap.eval z.length) =
      pairWord (unpairWord z).1 (pairWord (unpairWord z).2 []) :=
    List.take_of_length_le (hcap_ok _ _ [] (by simpa using hsum0))
  simpa [hinit] using hspec (unpairWord z).1.length (unpairWord z).1 (unpairWord z).2 []
    (Nat.le_refl _) (by simpa using hsum0)

private theorem xorWord_coinsWord {m : Nat} (r u : Fin m → Bool) :
    xorWord (coinsWord r) (coinsWord u) = coinsWord (fun i => r i != u i) := by
  apply List.ext_getElem
  · simp [xorWord, coinsWord]
  · intro i h1 h2; simp [xorWord, coinsWord]

private def xorEquiv {m : Nat} (r : Fin m → Bool) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun u i := r i != u i
  invFun u i := r i != u i
  left_inv u := funext fun i => by dsimp; cases r i <;> cases u i <;> rfl
  right_inv u := funext fun i => by dsimp; cases r i <;> cases u i <;> rfl

private theorem sq_add_one_lt_two_pow : ∀ n : Nat, 16 ≤ n → n * n + 1 < 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      rw [Nat.pow_succ, Nat.mul_two]
      have h2k : 2 * k + 1 < k * k + 1 := by nlinarith
      nlinarith

/-- **Sipser–Gács–Lautemann Theorem (`InBPP ⊆ InSigmaK 2`):**
every bounded-error probabilistic polynomial-time language lies in `Σ_2^P` (proved in pure `Nat`
arithmetic using `bpp_amplify_exp_with_size` and bitwise-XOR shift coverings). -/
theorem inBPP_subset_inSigmaK2 {L : Lang} (hL : InBPP L) : InSigmaK 2 L := by
  obtain ⟨B, hamp⟩ := bpp_amplify_exp_with_size hL
  let s : PolyBound := (PolyBound.const 16).mul B
  obtain ⟨p, q', hp, hq_le, herr⟩ := hamp s
  let kB : PolyBound := q'.add (PolyBound.const 1)
  let pU : PolyBound := kB.mul q'
  -- Inner `InP` predicate `V (pairWord (pairWord x U) r)`:
  -- checks `∃ i < q'(|x|) + 1, wordToBool (p (pairWord x (xorWord r (slice U i m)))) = true`.
  have hqu := polyTimeFn_comp (polyTimeFn_polyBound_unary q') (polyTimeFn_comp polyTimeFn_fst polyTimeFn_fst)
  have hku := polyTimeFn_append hqu (polyTimeFn_const [true])
  let cap : PolyBound := ((PolyBound.const 2).mul (PolyBound.linear 1)).add (PolyBound.const 16)
  have hpFn : PolyTimeFn (fun w => [wordToBool (p.eval emptyOracle w)]) :=
    ⟨.comp .headBit p, by simp [OracleProg.oracleFree, hp], fun w => by simp [OracleProg.eval]⟩
  have hstep : PolyTimeFn (fun z =>
      let inp := (unpairWord z).1; let st := (unpairWord z).2
      let x := (unpairWord (unpairWord inp).1).1
      let r := (unpairWord inp).2
      let hit := wordToBool (unpairWord st).1
      let rem := (unpairWord st).2
      let m := q'.eval x.length
      let cur := wordToBool (p.eval emptyOracle (pairWord x (xorWord r (rem.take m))))
      pairWord [hit || cur] (rem.drop m)) := by
    have hinp := polyTimeFn_fst; have hst := polyTimeFn_snd
    have hx := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_fst hinp)
    have hr := polyTimeFn_comp polyTimeFn_snd hinp
    have hhit := polyTimeFn_comp polyTimeFn_headBit (polyTimeFn_comp polyTimeFn_fst hst)
    have hrem := polyTimeFn_comp polyTimeFn_snd hst
    have hm := polyTimeFn_comp hqu hinp
    have hu := polyTimeFn_takeLen hrem hm
    have hcur := polyTimeFn_comp hpFn (polyTimeFn_pair hx
      (polyTimeFn_comp polyTimeFn_xorWord (polyTimeFn_pair hr hu)))
    obtain ⟨ps, hps, eps⟩ := polyTimeFn_pair (polyTimeFn_boolComb (· || ·) hhit hcur)
      (polyTimeFn_dropLen hrem hm)
    exact ⟨ps, hps, fun z => by simpa only [unary_length, wordToBool_singleton, unpairWord_pairWord] using eps z⟩
  have hVmain := polyTimeFn_comp polyTimeFn_fst <| polyTimeFn_iter cap hku
    (polyTimeFn_pair (polyTimeFn_const [false]) (polyTimeFn_comp polyTimeFn_snd polyTimeFn_fst)) hstep
  obtain ⟨pV, hpV, eV⟩ := hVmain
  let V : Lang := fun inp => wordToBool (pV.eval emptyOracle inp)
  have hV_inP : InP V := ⟨pV, hpV, fun _ => rfl⟩
  let L₁ : Lang := fun xu =>
    @decide (∀ r : Word, r.length = q'.eval (unpairWord xu).1.length → V (pairWord xu r) = true)
      (Classical.propDecidable _)
  have hL₁_pi1 : InPHLevel false 1 L₁ := by
    refine ⟨fun xur =>
        V (pairWord (unpairWord xur).1
          ((unpairWord xur).2.take (q'.eval (unpairWord (unpairWord xur).1).1.length))),
      q', ?_, fun xu => ?_⟩
    · have hm := polyTimeFn_comp (polyTimeFn_polyBound_unary q') (polyTimeFn_comp polyTimeFn_fst polyTimeFn_fst)
      have hmap : PolyTimeFn (fun xur => pairWord (unpairWord xur).1
          ((unpairWord xur).2.take (q'.eval (unpairWord (unpairWord xur).1).1.length))) := by
        obtain ⟨pm, hpm, epm⟩ := polyTimeFn_pair polyTimeFn_fst (polyTimeFn_takeLen polyTimeFn_snd hm)
        exact ⟨pm, hpm, fun z => by simpa only [unary_length] using epm z⟩
      exact inP_red_closed ⟨_, hmap, fun _ => rfl⟩ hV_inP
    · simp only [L₁, decide_eq_true_eq]
      have hqle : q'.eval (unpairWord xu).1.length ≤ q'.eval xu.length :=
        q'.eval_mono (unpairWord_fst_length_le xu)
      constructor
      · intro h r hrl
        have htk : (r.take (q'.eval (unpairWord xu).1.length)).length = q'.eval (unpairWord xu).1.length := by
          simp [List.length_take, hrl, hqle]
        simpa only [unpairWord_pairWord] using h _ htk
      · intro h r hrl
        let r' := r ++ List.replicate (q'.eval xu.length - r.length) false
        have hr'l : r'.length = q'.eval xu.length := by simp [r']; omega
        simpa only [unpairWord_pairWord, r', List.take_left' hrl] using h r' hr'l
  refine ⟨L₁, pU, hL₁_pi1, fun x => ?_⟩
  set m := q'.eval x.length; set k := m + 1; set S := s.eval x.length
  have hS16 : 16 * B.eval x.length ≤ S := by
    dsimp only [S, s]; rw [← PolyBound.eval_mul]
    exact Nat.mul_le_mul_right _ (PolyBound.le_const_eval 16 _)
  have hB1 : 1 ≤ B.eval x.length := B.eval_pos x.length
  have hS_ge16 : 16 ≤ S := by omega
  have hm_le_SS : m ≤ S * S := by
    have h1 := hq_le x.length
    have h2 : 15 * B.eval x.length ≤ S := by omega
    exact Nat.le_trans h1 (Nat.mul_le_mul_right S h2)
  have hk_lt_pow : k < 2 ^ S :=
    Nat.lt_of_le_of_lt (show k ≤ S * S + 1 by omega) (sq_add_one_lt_two_pow S hS_ge16)
  have hm_lt_Sk : m < S * k := by dsimp only [k]; nlinarith
  have hkm_le_pU : k * m ≤ pU.eval x.length := by
    have hk_le : k ≤ kB.eval x.length :=
      Nat.le_trans (Nat.add_le_add_left (PolyBound.le_const_eval 1 _) _)
        (PolyBound.eval_add_le q' (PolyBound.const 1) x.length)
    dsimp only [pU]; rw [← PolyBound.eval_mul]
    exact Nat.mul_le_mul_right m hk_le
  -- Characterize `V (pairWord (pairWord x U) r)` for `k * m ≤ U.length`.
  have hV_spec : ∀ (U r : Word), k * m ≤ U.length →
      (V (pairWord (pairWord x U) r) = true ↔
        ∃ i : Fin k, wordToBool (p.eval emptyOracle
          (pairWord x (xorWord r ((U.drop (i.1 * m)).take m)))) = true) := by
    intro U r hUl
    set inp := pairWord (pairWord x U) r
    have hU_le : U.length ≤ inp.length := by simp [inp, pairWord_length]; omega
    have hcap_ok : ∀ (hit : Bool) (rem : Word), rem.length ≤ U.length →
        (pairWord [hit] rem).length ≤ cap.eval inp.length := fun hit rem hrem => by
      rw [pairWord_length, List.length_singleton]
      have h2 : 2 * inp.length ≤ ((PolyBound.const 2).mul (PolyBound.linear 1)).eval inp.length := by
        rw [← PolyBound.eval_mul]
        exact Nat.mul_le_mul (PolyBound.le_const_eval 2 _) (PolyBound.le_linear_one _)
      have := PolyBound.le_const_eval 16 inp.length
      have := PolyBound.eval_add_le ((PolyBound.const 2).mul (PolyBound.linear 1)) (PolyBound.const 16) inp.length
      dsimp only [cap]; omega
    let stFn : Word → Word := fun st =>
      pairWord [wordToBool (unpairWord st).1 ||
        wordToBool (p.eval emptyOracle (pairWord x (xorWord r ((unpairWord st).2.take m))))]
        ((unpairWord st).2.drop m)
    have hinv : ∀ (steps : Nat) (hit : Bool) (rem : Word), rem.length ≤ U.length →
        (wordToBool (unpairWord (iterSteps (cap.eval inp.length) stFn steps
          (pairWord [hit] rem))).1 = true ↔
          hit = true ∨ ∃ j < steps,
            wordToBool (p.eval emptyOracle (pairWord x (xorWord r ((rem.drop (j * m)).take m)))) = true) := by
      intro steps; induction steps with
      | zero => intro hit rem _; simp [iterSteps]
      | succ steps ih =>
          intro hit rem hrem
          have htk := List.take_of_length_le (hcap_ok
            (hit || wordToBool (p.eval emptyOracle (pairWord x (xorWord r (rem.take m)))))
            (rem.drop m) (Nat.le_trans (by simp [List.length_drop]) hrem))
          simp only [iterSteps, stFn, unpairWord_pairWord, wordToBool_singleton, htk]
          rw [ih _ (rem.drop m) (Nat.le_trans (by simp [List.length_drop]) hrem)]
          simp only [Bool.or_eq_true]
          constructor
          · rintro ((h | h) | ⟨j, hj, h⟩)
            · left; exact h
            · right; exact ⟨0, Nat.succ_pos _, by simpa using h⟩
            · right; rw [List.drop_drop] at h
              exact ⟨j + 1, Nat.succ_lt_succ hj, by simpa [Nat.succ_mul, Nat.add_comm m _] using h⟩
          · rintro (h | ⟨j, hj, h⟩)
            · left; left; exact h
            · cases j with
              | zero => left; right; simpa using h
              | succ j =>
                  right; refine ⟨j, Nat.lt_of_succ_lt_succ hj, ?_⟩
                  rw [List.drop_drop]; simpa [Nat.succ_mul, Nat.add_comm m _] using h
    have hinit : (pairWord [false] U).take (cap.eval inp.length) = pairWord [false] U :=
      List.take_of_length_le (hcap_ok false U (Nat.le_refl _))
    have hcnt : (unary m ++ [true]).length = k := by simp [k]
    dsimp only [V]; rw [eV inp]
    simp only [inp, unpairWord_pairWord, unary_length, List.length_append, List.length_singleton]
    change wordToBool (unpairWord (iterSteps (cap.eval inp.length) stFn k
      ((pairWord [false] U).take (cap.eval inp.length)))).1 = true ↔ _
    rw [hinit, hinv k false U (Nat.le_refl _)]
    simp only [Bool.false_eq_true, false_or]
    exact ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, h⟩, fun ⟨i, h⟩ => ⟨i.1, i.2, h⟩⟩
  simp only [L₁, unpairWord_pairWord, decide_eq_true_eq]
  constructor
  · intro hLx
    let Bad : Finset (Fin m → Bool) := Finset.univ.filter fun w =>
      wordToBool (p.eval emptyOracle (pairWord x (coinsWord w))) = false
    have hBad : 2 ^ S * Bad.card ≤ 2 ^ m := by
      have h := herr x; rw [hLx] at h; simpa [Bad, coinAgreeCount] using h
    let Fail (r : Fin m → Bool) : Finset (Fin k → Fin m → Bool) :=
      Finset.univ.filter fun u => ∀ i : Fin k, (fun j => r j != u i j) ∈ Bad
    have hFail_card : ∀ r : Fin m → Bool, (Fail r).card = Bad.card ^ k := fun r => by
      let e : (Fin k → Fin m → Bool) ≃ (Fin k → Fin m → Bool) :=
        Equiv.piCongrRight fun _ => xorEquiv r
      have hmap : (Fail r).map e.toEmbedding = Finset.univ.filter (fun v : Fin k → Fin m → Bool =>
          ∀ i : Fin k, v i ∈ Bad) := by
        ext v; simp only [Finset.mem_map, Fail, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨u, hu, rfl⟩ i; exact hu i
        · intro hv; refine ⟨e.symm v, fun i => ?_, e.apply_symm_apply v⟩
          have h1 : (fun j => r j != e.symm v i j) = v i := by
            funext j; change (r j != (r j != v i j)) = v i j; cases r j <;> cases v i j <;> rfl
          rw [h1]; exact hv i
      rw [← Finset.card_map e.toEmbedding, hmap]
      have hpi : (Finset.univ.filter (fun v : Fin k → Fin m → Bool => ∀ i : Fin k, v i ∈ Bad)).card =
          (Fintype.piFinset (fun _ : Fin k => Bad)).card := by
        congr 1; ext v; simp [Fintype.mem_piFinset]
      rw [hpi, Fintype.card_piFinset]; simp
    let BadTuples : Finset (Fin k → Fin m → Bool) :=
      Finset.univ.filter fun u => ∃ r : Fin m → Bool, ∀ i : Fin k, (fun j => r j != u i j) ∈ Bad
    have hBT_le : BadTuples.card ≤ 2 ^ m * Bad.card ^ k := by
      have hsub : BadTuples ⊆ Finset.univ.biUnion Fail := by
        intro u hu; simp only [BadTuples, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        obtain ⟨r, hr⟩ := hu
        exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, hr⟩⟩
      calc BadTuples.card ≤ (Finset.univ.biUnion Fail).card := Finset.card_le_card hsub
        _ ≤ ∑ r : Fin m → Bool, (Fail r).card := Finset.card_biUnion_le
        _ = ∑ _r : Fin m → Bool, Bad.card ^ k := Finset.sum_congr rfl fun r _ => hFail_card r
        _ = 2 ^ m * Bad.card ^ k := by simp [Fintype.card_pi]
    have hBT_lt : BadTuples.card < Fintype.card (Fin k → Fin m → Bool) := by
      have hcard : Fintype.card (Fin k → Fin m → Bool) = 2 ^ (m * k) := by
        simp [Fintype.card_pi, Nat.pow_mul]
      rw [hcard]
      have hmul : 2 ^ (S * k) * BadTuples.card < 2 ^ (S * k) * 2 ^ (m * k) := by
        calc 2 ^ (S * k) * BadTuples.card
            ≤ 2 ^ (S * k) * (2 ^ m * Bad.card ^ k) := Nat.mul_le_mul_left _ hBT_le
          _ = 2 ^ m * (2 ^ S * Bad.card) ^ k := by
              rw [Nat.mul_pow, ← Nat.pow_mul]; ring
          _ ≤ 2 ^ m * (2 ^ m) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBad k)
          _ = 2 ^ m * 2 ^ (m * k) := by rw [← Nat.pow_mul]
          _ < 2 ^ (S * k) * 2 ^ (m * k) :=
              Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by omega) hm_lt_Sk) (Nat.two_pow_pos _)
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hex : ∃ u : Fin k → Fin m → Bool, u ∉ BadTuples := by
      by_contra hall; push Not at hall
      have heq : BadTuples = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      rw [heq, Finset.card_univ] at hBT_lt; exact Nat.lt_irrefl _ hBT_lt
    obtain ⟨u, hu⟩ := hex
    simp only [BadTuples, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    push Not at hu
    let blk : Nat → Word := fun j => if h : j < k then coinsWord (u ⟨j, h⟩) else List.replicate m false
    have hblkl : ∀ j, (blk j).length = m := fun j => by dsimp only [blk]; split_ifs <;> simp
    let U := (List.range k).flatMap blk ++ List.replicate (pU.eval x.length - k * m) false
    have hUl : U.length = pU.eval x.length := by simp [U, flatMap_range_length hblkl]; omega
    refine ⟨U, hUl, fun r hrl => (hV_spec U r (by omega)).mpr ?_⟩
    let rf : Fin m → Bool := fun j => r[j.1]'(by omega)
    have hrf : coinsWord rf = r := by
      apply List.ext_getElem
      · rw [coinsWord_length, hrl]
      · intro i _ _; simp [coinsWord, rf]
    obtain ⟨i, hi⟩ := hu rf
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, Bool.eq_false_iff, ne_eq,
      not_not] at hi
    refine ⟨i, ?_⟩
    have hUsl : (U.drop (i.1 * m)).take m = coinsWord (u i) := by
      dsimp only [U]; rw [flatMap_pad_slice hblkl i.2]; simp [blk, i.2]
    rw [hUsl, ← hrf, xorWord_coinsWord]; exact hi
  · rintro ⟨U, hUl, hU⟩
    by_contra hLx
    have hLxf : L x = false := Bool.eq_false_iff.mpr hLx
    let Acc : Finset (Fin m → Bool) := Finset.univ.filter fun w =>
      wordToBool (p.eval emptyOracle (pairWord x (coinsWord w))) = true
    have hAcc : 2 ^ S * Acc.card ≤ 2 ^ m := by
      have h := herr x; rw [hLxf] at h; simpa [Acc, coinAgreeCount] using h
    let u (i : Fin k) : Fin m → Bool := fun j =>
      ((U.drop (i.1 * m)).take m)[j.1]'(by
        have hrem : m ≤ (U.drop (i.1 * m)).length := by
          rw [List.length_drop, hUl]
          have := Nat.mul_le_mul_right m i.2; rw [Nat.succ_mul] at this; omega
        rw [List.length_take, Nat.min_eq_left hrem]; exact j.2)
    have hu_eq : ∀ i : Fin k, (U.drop (i.1 * m)).take m = coinsWord (u i) := fun i => by
      have hrem : m ≤ (U.drop (i.1 * m)).length := by
        rw [List.length_drop, hUl]
        have := Nat.mul_le_mul_right m i.2; rw [Nat.succ_mul] at this; omega
      apply List.ext_getElem
      · rw [List.length_take, Nat.min_eq_left hrem, coinsWord_length]
      · intro j _ _; simp [coinsWord, u]
    let Hit : Finset (Fin m → Bool) := Finset.univ.filter fun r =>
      ∃ i : Fin k, (fun j => r j != u i j) ∈ Acc
    have hHit_le : Hit.card ≤ k * Acc.card := by
      have hsub : Hit ⊆ Finset.univ.biUnion (fun i : Fin k =>
          Finset.univ.filter fun r : Fin m → Bool => (fun j => r j != u i j) ∈ Acc) := by
        intro r hr; simp only [Hit, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        obtain ⟨i, hi⟩ := hr
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ r, hi⟩⟩
      have hfib : ∀ i : Fin k, (Finset.univ.filter fun r : Fin m → Bool =>
          (fun j => r j != u i j) ∈ Acc).card = Acc.card := fun i => by
        let e := xorEquiv (u i)
        have hmap : (Finset.univ.filter fun r : Fin m → Bool =>
            (fun j => r j != u i j) ∈ Acc).map e.toEmbedding = Acc := by
          ext w; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨r, hr, rfl⟩
            have heq : e r = (fun j => r j != u i j) := funext fun j => by
              change (u i j != r j) = (r j != u i j); cases u i j <;> cases r j <;> rfl
            rwa [heq]
          · intro hw; refine ⟨e w, ?_, e.apply_symm_apply w⟩
            have heq : (fun j => e w j != u i j) = w := funext fun j => by
              change ((u i j != w j) != u i j) = w j; cases u i j <;> cases w j <;> rfl
            rwa [heq]
        rw [← Finset.card_map e.toEmbedding, hmap]
      calc Hit.card ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ i : Fin k, (Finset.univ.filter fun r : Fin m → Bool =>
            (fun j => r j != u i j) ∈ Acc).card := Finset.card_biUnion_le
        _ = ∑ _i : Fin k, Acc.card := Finset.sum_congr rfl fun i _ => hfib i
        _ = k * Acc.card := by simp
    have hHit_lt : Hit.card < Fintype.card (Fin m → Bool) := by
      rw [Fintype.card_pi]; simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hmul : 2 ^ S * Hit.card < 2 ^ S * 2 ^ m := by
        calc 2 ^ S * Hit.card ≤ 2 ^ S * (k * Acc.card) := Nat.mul_le_mul_left _ hHit_le
          _ = k * (2 ^ S * Acc.card) := by ring
          _ ≤ k * 2 ^ m := Nat.mul_le_mul_left _ hAcc
          _ < 2 ^ S * 2 ^ m := Nat.mul_lt_mul_of_pos_right hk_lt_pow (Nat.two_pow_pos m)
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hex : ∃ r : Fin m → Bool, r ∉ Hit := by
      by_contra hall; push Not at hall
      have heq : Hit = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      rw [heq, Finset.card_univ] at hHit_lt; exact Nat.lt_irrefl _ hHit_lt
    obtain ⟨r, hr⟩ := hex
    obtain ⟨i, hi⟩ := (hV_spec U (coinsWord r) (by omega)).mp (hU (coinsWord r) (coinsWord_length r))
    rw [hu_eq i, xorWord_coinsWord] at hi
    exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, i,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)

/-- `InP ⊆ InEXP`. -/
theorem inP_subset_inEXP {L : Lang} (hL : InP L) : InEXP L := by
  obtain ⟨p, hp, hev⟩ := hL
  exact ⟨.comp p .fst, PolyBound.const 1, by simp [OracleProg.oracleFree, hp], fun x => by
    simp [OracleProg.eval, expPad, hev x]⟩

/-- Every level of the polynomial hierarchy `InPHLevel b k` is contained in `InEXP`. -/
theorem inPHLevel_subset_inEXP (b : Bool) (k : Nat) {L : Lang} (hL : InPHLevel b k L) :
    InEXP L := by
  induction k generalizing b L with
  | zero => exact inP_subset_inEXP hL
  | succ k ih =>
      cases b with
      | true =>
          obtain ⟨L', p, hL', hspec⟩ := hL
          exact inEXP_quantifierClosed.exists_closed ⟨L', p, ih false hL', hspec⟩
      | false =>
          obtain ⟨L', p, hL', hspec⟩ := hL
          exact inEXP_quantifierClosed.forall_closed ⟨L', p, ih true hL', hspec⟩

/-- `InBPP ⊆ InPSPACE`. -/
theorem inBPP_subset_inPSPACE {L : Lang} (hL : InBPP L) : InPSPACE L :=
  inPHLevel_subset_inPSPACE true 2 (inBPP_subset_inSigmaK2 hL)

/-- `InBPP ⊆ InEXP`. -/
theorem inBPP_subset_inEXP {L : Lang} (hL : InBPP L) : InEXP L :=
  inPHLevel_subset_inEXP true 2 (inBPP_subset_inSigmaK2 hL)

/-- `InBPP ⊆ InNEXP`. -/
theorem inBPP_subset_inNEXP {L : Lang} (hL : InBPP L) : InNEXP L :=
  inEXP_subset_inNEXP (inBPP_subset_inEXP hL)

/-- `InBPP ⊆ InEXPWithNP`. -/
theorem inBPP_subset_inEXPWithNP {L : Lang} (hL : InBPP L) : InEXPWithNP L :=
  inNEXP_subset_inEXPWithNP (inBPP_subset_inNEXP hL)

/-- `classOfRefuter rc` is contained in `InSigmaK 2`. -/
theorem classOfRefuter_subset_inSigmaK2 (rc : RefuterClass) {L : Lang} (hL : classOfRefuter rc L) :
    InSigmaK 2 L := by
  cases rc with
  | P => exact inP_subset_inPHLevel true 2 hL
  | ZPP => exact inBPP_subset_inSigmaK2 (inZPP_subset_inBPP hL)
  | BPP => exact inBPP_subset_inSigmaK2 hL

/-- `classOfRefuter rc` is contained in `InPSPACE`. -/
theorem classOfRefuter_subset_inPSPACE (rc : RefuterClass) {L : Lang} (hL : classOfRefuter rc L) :
    InPSPACE L :=
  inPHLevel_subset_inPSPACE true 2 (classOfRefuter_subset_inSigmaK2 rc hL)

/-- `classOfRefuter rc` is contained in `InEXP`. -/
theorem classOfRefuter_subset_inEXP (rc : RefuterClass) {L : Lang} (hL : classOfRefuter rc L) :
    InEXP L :=
  inPHLevel_subset_inEXP true 2 (classOfRefuter_subset_inSigmaK2 rc hL)

/-- **CJSW '24 Corollary 5.4 (Chen–Jin–Santhanam–Williams *TheoretiCS* 3:3, 2024):**
for every `rc ∈ {P, ZPP, BPP}` and every `D ∈ {PSPACE, EXP, NEXP, EXP^{NP}}`, if
`D ⊈ classOfRefuter rc`, then every paddable `D`-complete language `L` admits an unconditional
exact `rc`-constructive separation `ConstructiveSeparation rc L (classOfRefuter rc)`. -/
theorem cjsw24_cor54_constructive_sep (rc : RefuterClass) :
    (∀ {L : Lang}, IsPaddable L → IsCompleteIn InPSPACE L →
      (∃ M : Lang, InPSPACE M ∧ ¬ classOfRefuter rc M) →
      ConstructiveSeparation rc L (classOfRefuter rc)) ∧
    (∀ {L : Lang}, IsPaddable L → IsCompleteIn InEXP L →
      (∃ M : Lang, InEXP M ∧ ¬ classOfRefuter rc M) →
      ConstructiveSeparation rc L (classOfRefuter rc)) ∧
    (∀ {L : Lang}, IsPaddable L → IsCompleteIn InNEXP L →
      (∃ M : Lang, InNEXP M ∧ ¬ classOfRefuter rc M) →
      ConstructiveSeparation rc L (classOfRefuter rc)) ∧
    (∀ {L : Lang}, IsPaddable L → IsCompleteIn InEXPWithNP L →
      (∃ M : Lang, InEXPWithNP M ∧ ¬ classOfRefuter rc M) →
      ConstructiveSeparation rc L (classOfRefuter rc)) :=
  ⟨fun hpad hcomp hsep => cjsw24_thm53_quantifier_closed_constructive_sep rc
      inPSPACE_quantifierClosed (fun _ h => classOfRefuter_subset_inPSPACE rc h)
      (fun hall => by obtain ⟨M, hM, hn⟩ := hsep; exact hn (hall M hM)) hcomp hpad,
   fun hpad hcomp hsep => cjsw24_thm53_quantifier_closed_constructive_sep rc
      inEXP_quantifierClosed (fun _ h => classOfRefuter_subset_inEXP rc h)
      (fun hall => by obtain ⟨M, hM, hn⟩ := hsep; exact hn (hall M hM)) hcomp hpad,
   fun hpad hcomp hsep => cjsw24_thm53_quantifier_closed_constructive_sep rc
      inNEXP_quantifierClosed (fun _ h => inEXP_subset_inNEXP (classOfRefuter_subset_inEXP rc h))
      (fun hall => by obtain ⟨M, hM, hn⟩ := hsep; exact hn (hall M hM)) hcomp hpad,
   fun hpad hcomp hsep => cjsw24_thm53_quantifier_closed_constructive_sep rc
      inEXPWithNP_quantifierClosed
      (fun _ h => inNEXP_subset_inEXPWithNP (inEXP_subset_inNEXP (classOfRefuter_subset_inEXP rc h)))
      (fun hall => by obtain ⟨M, hM, hn⟩ := hsep; exact hn (hall M hM)) hcomp hpad⟩


/-! ## Section 4: Downward Self-Reducibility, CJSW '24 Theorem 5.5, and Corollary 5.6 (`PH`) -/

/-- A language `M` is *downward self-reducible* (DSR) if an `OracleProg` `D` computes `M x` with
oracle `M` while making only strictly shorter oracle queries (`q.length < x.length`). -/
def IsDownwardSelfReducible (M : Lang) : Prop :=
  ∃ D : OracleProg,
    (∀ (O : Lang) (x q : Word), q ∈ D.queries O x → q.length < x.length) ∧
    (∀ x : Word, wordToBool (D.eval M x) = M x)

/-- If `D` is a DSR oracle algorithm for `M` and `O` has no Condition-(3) defect at any length `< m`,
then `O` agrees with `M` on all words of length `< m`. -/
theorem dsr_agree_lt_of_no_defect {M O : Lang} {D : OracleProg}
    (hshort : ∀ (O' : Lang) (x q : Word), q ∈ D.queries O' x → q.length < x.length)
    (heval : ∀ x : Word, wordToBool (D.eval M x) = M x)
    (m : Nat) (hno : ∀ y : Word, y.length < m → O y = wordToBool (D.eval O y)) :
    ∀ y : Word, y.length < m → O y = M y := by
  intro y hy
  induction hlen : y.length using Nat.strong_induction_on generalizing y with
  | h k ih =>
      have hcongr : D.eval O y = D.eval M y :=
        D.eval_oracle_congr O M y fun q hq => by
          have hlt := hshort O y q hq
          exact ih q.length (hlen ▸ hlt) q (by omega) rfl
      rw [hno y (hlen ▸ hy), hcongr, heval y]

/-- Minimal-length Condition-(3) defect soundness: if `x` fails Condition (3) at length `m` and no
shorter word fails Condition (3), then `O x ≠ M x`. -/
theorem dsr_minimal_length_defect_is_error {M O : Lang} {D : OracleProg}
    (hshort : ∀ (O' : Lang) (x q : Word), q ∈ D.queries O' x → q.length < x.length)
    (heval : ∀ x : Word, wordToBool (D.eval M x) = M x)
    {x : Word} (hdef : O x ≠ wordToBool (D.eval O x))
    (hmin : ∀ y : Word, y.length < x.length → O y = wordToBool (D.eval O y)) :
    O x ≠ M x := by
  have hag := dsr_agree_lt_of_no_defect hshort heval x.length hmin
  have hcongr : D.eval O x = D.eval M x :=
    D.eval_oracle_congr O M x fun q hq => hag q (hshort O x q hq)
  rwa [hcongr, heval x] at hdef

/-- Existence of a Condition-(3) defect whenever `O` disagrees with a DSR language `M` on `{0,1}^{≤ n}`. -/
theorem dsr_defect_exists_of_disagreement {M O : Lang} {D : OracleProg}
    (hshort : ∀ (O' : Lang) (x q : Word), q ∈ D.queries O' x → q.length < x.length)
    (heval : ∀ x : Word, wordToBool (D.eval M x) = M x)
    {n : Nat} (hdis : ∃ x : Word, x.length ≤ n ∧ O x ≠ M x) :
    ∃ x : Word, x.length ≤ n ∧ O x ≠ wordToBool (D.eval O x) := by
  by_contra hall; push Not at hall
  obtain ⟨x, hxlen, hne⟩ := hdis
  exact hne (dsr_agree_lt_of_no_defect hshort heval (n + 1) (fun y hy => hall y (by omega)) x (by omega))

/-- If Algorithm 2 (`alg2Loop`) produces a prefix starting with `pref ++ [false]`, then at the step
where `false` was chosen, the `true` branch evaluated to `false` under oracle `O`. -/
theorem alg2Loop_false_step_implies_true_branch_false (R : TwoQueryReduction) (O : Lang) (N : Nat) :
    ∀ (k : Nat) (pref : Word), pref ++ [false] <+: (alg2Loop R O N k).2 →
      R.evalOracle O (pairWord (unary N) (pref ++ [true])) = false := by
  intro k; induction k with
  | zero =>
      intro pref hpr; rcases hpr with ⟨t, ht⟩
      have := congrArg List.length ht; simp [alg2Loop] at this
  | succ k ih =>
      intro pref hpr
      dsimp only [alg2Loop, alg2Step] at hpr
      cases hs : (alg2Loop R O N k).1 with
      | true => simp only [hs, ↓reduceIte] at hpr; exact ih pref hpr
      | false =>
          simp only [hs, Bool.false_eq_true, ↓reduceIte] at hpr
          cases h1 : R.evalOracle O (pairWord (unary N) ((alg2Loop R O N k).2 ++ [true])) with
          | true =>
              simp only [h1, ↓reduceIte] at hpr
              rcases hpr with ⟨t, ht⟩
              cases t using List.reverseRecOn with
              | nil =>
                  rw [List.append_nil] at ht
                  have := List.append_inj_right' ht rfl; cases this
              | append_singleton u b =>
                  rw [← List.append_assoc] at ht
                  exact ih pref ⟨u, List.append_inj_left' ht rfl⟩
          | false =>
              simp only [h1, Bool.false_eq_true, ↓reduceIte] at hpr
              cases h0 : R.evalOracle O (pairWord (unary N) ((alg2Loop R O N k).2 ++ [false])) with
              | true =>
                  simp only [h0, ↓reduceIte] at hpr
                  rcases hpr with ⟨t, ht⟩
                  cases t using List.reverseRecOn with
                  | nil =>
                      rw [List.append_nil] at ht
                      have heq : pref = (alg2Loop R O N k).2 := List.append_inj_left' ht rfl
                      rwa [heq]
                  | append_singleton u b =>
                      rw [← List.append_assoc] at ht
                      exact ih pref ⟨u, List.append_inj_left' ht rfl⟩
              | false => simp only [h0, Bool.false_eq_true, ↓reduceIte] at hpr; exact ih pref hpr

/-- Number of leading `true` bits in a word (encodes `n - m` in length-first DSR search). -/
def countTrues : Word → Nat
  | true :: tl => 1 + countTrues tl
  | _ => 0

/-- `countTrues w ≤ w.length`. -/
theorem countTrues_le_length : ∀ w : Word, countTrues w ≤ w.length
  | [] => Nat.le_refl 0
  | false :: _ => Nat.zero_le _
  | true :: tl => by have := countTrues_le_length tl; simp [countTrues]; omega

/-- Prefix characterization of `countTrues`: if `countTrues w < w.length`, then
`List.replicate (countTrues w) true ++ [false] <+: w`. -/
theorem countTrues_prefix_false : ∀ w : Word, countTrues w < w.length →
    List.replicate (countTrues w) true ++ [false] <+: w
  | [], h => by simp [countTrues] at h
  | false :: tl, _ => ⟨tl, rfl⟩
  | true :: tl, h => by
      have hlt : countTrues tl < tl.length := by simp [countTrues] at h; omega
      obtain ⟨t, ht⟩ := countTrues_prefix_false tl hlt
      exact ⟨t, by simp [countTrues, Nat.add_comm 1, List.replicate_succ, ht]⟩

/-- Leading `true` count of `List.replicate k true ++ false :: rest` is `k`. -/
theorem countTrues_replicate_false (k : Nat) (rest : Word) :
    countTrues (List.replicate k true ++ false :: rest) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, countTrues, ih]; omega

/-- Length-first decoding `decodeLen n w`: extracts the length-`(n - countTrues w)` word following
the leading `true`-run and its `false` delimiter. -/
def decodeLen (n : Nat) (w : Word) : Word :=
  (w.drop (countTrues w + 1)).take (n - countTrues w)

/-- `decodeLen` has length `n - countTrues w` whenever `countTrues w ≤ n` and `w.length = 2 * n + 1`. -/
theorem decodeLen_length {n : Nat} {w : Word} (hk : countTrues w ≤ n) (hw : w.length = 2 * n + 1) :
    (decodeLen n w).length = n - countTrues w := by
  simp only [decodeLen, List.length_take, List.length_drop, hw]; exact Nat.min_eq_left (by omega)

/-- `w ↦ unary (countTrues w)` is `PolyTimeFn`. -/
theorem polyTimeFn_countTruesUnary : PolyTimeFn (fun w => unary (countTrues w)) := by
  let cap : PolyBound := ((PolyBound.const 4).mul (PolyBound.linear 1)).add (PolyBound.const 16)
  let step : Word → Word := fun z =>
    let st := (unpairWord z).2; let rem := (unpairWord st).1; let acc := (unpairWord st).2
    if rem == [] then pairWord [] acc
    else if wordToBool rem then pairWord rem.tail (true :: acc)
    else pairWord [] acc
  have hstep : PolyTimeFn step := by
    have hrem := polyTimeFn_comp polyTimeFn_fst polyTimeFn_snd
    have hacc := polyTimeFn_comp polyTimeFn_snd polyTimeFn_snd
    have hhb : PolyTimeFn (fun z => [wordToBool (unpairWord (unpairWord z).2).1]) :=
      polyTimeFn_comp polyTimeFn_headBit hrem
    exact polyTimeFn_ite (polyTimeFn_eq hrem (polyTimeFn_const []))
      (polyTimeFn_pair (polyTimeFn_const []) hacc)
      (polyTimeFn_ite hhb
        (polyTimeFn_pair (polyTimeFn_comp polyTimeFn_tailWord hrem)
          (polyTimeFn_comp (polyTimeFn_consBit true) hacc))
        (polyTimeFn_pair (polyTimeFn_const []) hacc))
  obtain ⟨p, hp, ep⟩ := polyTimeFn_comp polyTimeFn_snd <| polyTimeFn_iter cap polyTimeFn_id
    (polyTimeFn_pair polyTimeFn_id (polyTimeFn_const [])) hstep
  refine ⟨p, hp, fun w => ?_⟩
  rw [ep w]
  have hcap_ok : ∀ rem acc : Word, rem.length + acc.length ≤ w.length →
      (pairWord rem acc).length ≤ cap.eval w.length := fun rem acc hle => by
    rw [pairWord_length]
    have h4 : 4 * w.length ≤ ((PolyBound.const 4).mul (PolyBound.linear 1)).eval w.length := by
      rw [← PolyBound.eval_mul]
      exact Nat.mul_le_mul (PolyBound.le_const_eval 4 _) (PolyBound.le_linear_one _)
    have := PolyBound.le_const_eval 16 w.length
    have := PolyBound.eval_add_le ((PolyBound.const 4).mul (PolyBound.linear 1)) (PolyBound.const 16) w.length
    dsimp only [cap]; omega
  have hspec : ∀ (k : Nat) (rem acc : Word), rem.length ≤ k → rem.length + acc.length ≤ w.length →
      (unpairWord (iterSteps (cap.eval w.length) (fun s => step (pairWord w s)) k
        (pairWord rem acc))).2 = unary (countTrues rem) ++ acc := by
    intro k; induction k with
    | zero =>
        intro rem acc hk _
        cases List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hk); simp [iterSteps, countTrues, unary]
    | succ k ih =>
        intro rem acc hk hsum
        cases rem with
        | nil =>
            have hst : step (pairWord w (pairWord [] acc)) = pairWord [] acc := by simp [step]
            have htk := List.take_of_length_le (hcap_ok [] acc (by simp at hsum ⊢; omega))
            simp only [iterSteps, hst, htk]; exact ih [] acc (by simp) (by simp at hsum ⊢; omega)
        | cons b tl =>
            cases b with
            | false =>
                have hst : step (pairWord w (pairWord (false :: tl) acc)) = pairWord [] acc := by
                  simp [step, wordToBool]
                have htk := List.take_of_length_le (hcap_ok [] acc (by simp at hsum ⊢; omega))
                simp only [iterSteps, hst, htk]
                simpa [countTrues, unary] using ih [] acc (by simp) (by simp at hsum ⊢; omega)
            | true =>
                have hst : step (pairWord w (pairWord (true :: tl) acc)) = pairWord tl (true :: acc) := by
                  simp [step, wordToBool]
                have htk := List.take_of_length_le (hcap_ok tl (true :: acc) (by simp at hsum ⊢; omega))
                simp only [iterSteps, hst, htk]
                rw [ih tl (true :: acc) (by simp at hk; omega) (by simp at hsum ⊢; omega)]
                simp [countTrues, unary, Nat.add_comm 1, List.replicate_succ]
                clear ih; induction countTrues tl with
                | zero => rfl
                | succ m ihm => simp [List.replicate_succ, ihm]
  have hinit : (pairWord w []).take (cap.eval w.length) = pairWord w [] :=
    List.take_of_length_le (hcap_ok w [] (by simp))
  simpa [hinit] using hspec w.length w [] (Nat.le_refl _) (by simp)

/-- Shared union bound over all words `y` of length `≤ n` (`< 2 ^ (n + 1)` words): if each `y`
fails on at most `2 ^ M / 2 ^ (n + 4)` coins, then at most `2 ^ M / 4` coins fail on any `y`. -/
theorem card_filter_all_words_le_union_bound {M n : Nat}
    (Bad : Word → Finset (Fin M → Bool))
    [DecidablePred fun r : Fin M → Bool => ∃ y : Word, y.length ≤ n ∧ r ∈ Bad y]
    (hBad : ∀ y : Word, y.length ≤ n → 2 ^ (n + 4) * (Bad y).card ≤ 2 ^ M) :
    4 * (Finset.univ.filter fun r : Fin M → Bool =>
      ∃ y : Word, y.length ≤ n ∧ r ∈ Bad y).card ≤ 2 ^ M := by
  let U : Finset (Fin M → Bool) :=
    Finset.univ.biUnion fun k : Fin (n + 1) =>
      Finset.univ.biUnion fun w : Fin k.1 → Bool => Bad (coinsWord w)
  have hsub : (Finset.univ.filter fun r : Fin M → Bool =>
      ∃ y : Word, y.length ≤ n ∧ r ∈ Bad y) ⊆ U := by
    intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    obtain ⟨y, hyl, hry⟩ := hr
    let wf : Fin y.length → Bool := fun i => y[i.1]'i.2
    have hwf : coinsWord wf = y := by
      apply List.ext_getElem
      · rw [coinsWord_length]
      · intro i _ _; simp [coinsWord, wf]
    exact Finset.mem_biUnion.mpr ⟨⟨y.length, by omega⟩, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨wf, Finset.mem_univ _, hwf.symm ▸ hry⟩⟩
  have hU_le : 2 ^ (n + 4) * U.card ≤ (∑ k : Fin (n + 1), 2 ^ k.1) * 2 ^ M := by
    have h1 : U.card ≤ ∑ k : Fin (n + 1), ∑ w : Fin k.1 → Bool, (Bad (coinsWord w)).card :=
      Nat.le_trans Finset.card_biUnion_le
        (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
    calc 2 ^ (n + 4) * U.card
        ≤ 2 ^ (n + 4) * ∑ k : Fin (n + 1), ∑ w : Fin k.1 → Bool, (Bad (coinsWord w)).card :=
            Nat.mul_le_mul_left _ h1
      _ = ∑ k : Fin (n + 1), ∑ w : Fin k.1 → Bool, 2 ^ (n + 4) * (Bad (coinsWord w)).card := by
            simp only [Finset.mul_sum]
      _ ≤ ∑ k : Fin (n + 1), ∑ _w : Fin k.1 → Bool, 2 ^ M :=
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun w _ =>
              hBad (coinsWord w) (by rw [coinsWord_length]; omega)
      _ = (∑ k : Fin (n + 1), 2 ^ k.1) * 2 ^ M := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
              Finset.prod_const, Fintype.card_fin, smul_eq_mul, ← Finset.sum_mul]
  have hgeom : ∀ m : Nat, ∑ k : Fin (m + 1), 2 ^ k.1 < 2 ^ (m + 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
        rw [Fin.sum_univ_castSucc, Fin.val_last, Nat.pow_succ, Nat.mul_two]
        have : ∑ x : Fin (m + 1), 2 ^ (x.castSucc : Nat) = ∑ x : Fin (m + 1), 2 ^ x.1 := rfl
        rw [this]; omega
  have hmul : 2 ^ (n + 4) * (4 * (Finset.univ.filter fun r : Fin M → Bool =>
      ∃ y : Word, y.length ≤ n ∧ r ∈ Bad y).card) ≤ 2 ^ (n + 4) * 2 ^ M := by
    have hle := Finset.card_le_card hsub
    have hg := hgeom n
    have hpow : 4 * (∑ k : Fin (n + 1), 2 ^ k.1) ≤ 2 ^ (n + 4) := by
      have : 2 ^ (n + 4) = 8 * 2 ^ (n + 1) := by
        rw [show n + 4 = (n + 1) + 3 by omega, Nat.pow_add]; ring
      omega
    calc 2 ^ (n + 4) * (4 * (Finset.univ.filter _).card)
        = 4 * (2 ^ (n + 4) * (Finset.univ.filter _).card) := by ring
      _ ≤ 4 * (2 ^ (n + 4) * U.card) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ hle)
      _ ≤ 4 * ((∑ k : Fin (n + 1), 2 ^ k.1) * 2 ^ M) := Nat.mul_le_mul_left 4 hU_le
      _ = (4 * ∑ k : Fin (n + 1), 2 ^ k.1) * 2 ^ M := by ring
      _ ≤ 2 ^ (n + 4) * 2 ^ M := Nat.mul_le_mul_right _ hpow
  exact Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos _)

/-- Strict polynomial `n ↦ 2 * n + 1` (used for length-first DSR prefix encoding). -/
def StrictPoly.twicePlusOne : StrictPoly where
  eval n := 2 * n + 1
  bound := (PolyBound.linear 2).add (PolyBound.const 1)
  eval_le n := by
    have h1 : 2 * n ≤ (PolyBound.linear 2).eval n := by simp [PolyBound.linear, PolyBound.eval]; omega
    have h2 := PolyBound.le_const_eval 1 n
    have h3 := PolyBound.eval_add_le (PolyBound.linear 2) (PolyBound.const 1) n; omega
  ge_id n := by omega
  strictMono a b h := by dsimp; omega
  unary_poly := by
    obtain ⟨p, hp, ep⟩ := polyTimeFn_append (polyTimeFn_append polyTimeFn_lenUnary polyTimeFn_lenUnary)
      (polyTimeFn_const [true])
    exact ⟨p, hp, fun x => by
      rw [ep x]; simp only [unary, show [true] = List.replicate 1 true from rfl, ← List.replicate_add]
      congr 1; omega⟩

/-- Next longer `true`-run prefix queried by the 9-candidate DSR list-refuter. -/
def dsrNextPref (n : Nat) (w : Word) : Word :=
  if countTrues w < n then unary (countTrues w + 1) else []

/-- `(dsrNextPref n w).length ≤ 2 * n + 1`. -/
theorem dsrNextPref_length_le (n : Nat) (w : Word) : (dsrNextPref n w).length ≤ 2 * n + 1 := by
  unfold dsrNextPref; split_ifs; · simp; omega
  · simp

/-- `pairWord (unary n) w ↦ dsrNextPref n w` is `PolyTimeFn`. -/
theorem polyTimeFn_dsrNextPref :
    PolyTimeFn (fun z => dsrNextPref (unpairWord z).1.length (unpairWord z).2) := by
  have hk1 : PolyTimeFn (fun z => unary (countTrues (unpairWord z).2 + 1)) := by
    obtain ⟨p, hp, ep⟩ := polyTimeFn_comp (polyTimeFn_consBit true)
      (polyTimeFn_comp polyTimeFn_countTruesUnary polyTimeFn_snd)
    exact ⟨p, hp, fun z => by rw [ep z]; simp [unary, List.replicate_succ]⟩
  have hlt : PolyTimeFn (fun z => [decide (countTrues (unpairWord z).2 < (unpairWord z).1.length)]) := by
    obtain ⟨p, hp, ep⟩ := polyTimeFn_eq (polyTimeFn_dropLen hk1 polyTimeFn_fst) (polyTimeFn_const [])
    refine ⟨p, hp, fun z => ?_⟩
    rw [ep z]; simp only [unary, List.drop_replicate]
    by_cases h : countTrues (unpairWord z).2 < (unpairWord z).1.length
    · simp [h, show countTrues (unpairWord z).2 + 1 - (unpairWord z).1.length = 0 by omega]
    · have hpos : countTrues (unpairWord z).2 + 1 - (unpairWord z).1.length ≠ 0 := by omega
      simp [h, hpos]
  obtain ⟨p, hp, ep⟩ := polyTimeFn_ite hlt hk1 (polyTimeFn_const [])
  exact ⟨p, hp, fun z => by rw [ep z]; simp only [dsrNextPref, decide_eq_true_eq]⟩

/-- `pairWord (unary n) w ↦ decodeLen n w` is `PolyTimeFn`. -/
theorem polyTimeFn_decodeLen :
    PolyTimeFn (fun z => decodeLen (unpairWord z).1.length (unpairWord z).2) := by
  have hk := polyTimeFn_comp polyTimeFn_countTruesUnary polyTimeFn_snd
  have hk1 := polyTimeFn_comp (polyTimeFn_consBit true) hk
  have hdrop := polyTimeFn_dropLen polyTimeFn_snd hk1
  have hm := polyTimeFn_dropLen (polyTimeFn_comp polyTimeFn_lenUnary polyTimeFn_fst) hk
  obtain ⟨p, hp, ep⟩ := polyTimeFn_takeLen hdrop hm
  exact ⟨p, hp, fun z => by
    rw [ep z]; simp only [decodeLen, List.length_cons, List.length_drop, unary, List.length_replicate]⟩

/-- An oracle-free `OracleProg` makes no oracle queries on any input. -/
theorem oracleFree_queries_eq_nil (q : OracleProg) (hq : q.oracleFree = true) (O : Lang) (x : Word) :
    q.queries O x = [] := by
  induction q generalizing x with
  | id | const _ | fst | snd | consBit _ | tailWord | headBit | notBit | lenUnary => rfl
  | oracle => simp [OracleProg.oracleFree] at hq
  | comp f g ihf ihg | pair f g ihf ihg | append f g ihf ihg | eqWord f g ihf ihg
  | takeLen f g ihf ihg | dropLen f g ihf ihg =>
      simp only [OracleProg.oracleFree, Bool.and_eq_true] at hq
      simp [OracleProg.queries, ihf hq.1, ihg hq.2]
  | ite c t e ihc iht ihe =>
      simp only [OracleProg.oracleFree, Bool.and_eq_true] at hq
      simp [OracleProg.queries, ihc hq.1.1, iht hq.1.2, ihe hq.2]
  | iter cap cnt init step ihcnt ihinit ihstep =>
      simp only [OracleProg.oracleFree, Bool.and_eq_true] at hq
      have hiter : ∀ k s, iterQueries (cap.eval x.length)
          (fun s' => step.eval O (pairWord x s'))
          (fun s' => step.queries O (pairWord x s')) k s = [] := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ihk => intro s; unfold iterQueries; rw [ihstep hq.2, List.nil_append]; exact ihk _
      simp [OracleProg.queries, ihcnt hq.1.1, ihinit hq.1.2, hiter]

end PNP.QuantifierClosedAndPHConstructiveSepCore
