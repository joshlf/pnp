/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.RE
import Mathlib.Computability.Primrec.List

/-!
# Blum (`1967`) Axiomatic Complexity Measure Core

Foundational formalization of Manuel Blum, *"A Machine-Independent Theory of the Complexity of
Recursive Functions"*, *Journal of the ACM* 14(2):322–336 (April 1967),
`doi:10.1145/321386.321395`.

## Main Contents

1. **Canonical Acceptable Programming System (`phi`, `smnCode`, `kleene_rec_theorem`):**
   - `phi e x` evaluates the `e`-th `Nat.Partrec.Code` program on input `x : ℕ`.
   - `phi_smn` / `smnCode`: primitive-recursive `s-m-n` specialization (`phi (smnCode e a) x =
     phi e (Nat.pair a x)`).
   - `kleene_rec_theorem`: Kleene's Second Recursion Theorem over `phi`.
2. **Blum's Complexity Axioms (`BlumMeasure`):**
   - Axiom 1 (`dom_iff`): `(phi e x).Dom ↔ (step e x).Dom`.
   - Axiom 2 (`stepCheck`, `stepCheck_computable`, `stepCheck_iff`): the ternary step relation
     `Φ e x = Part.some t` is computably decidable (`step_graph_computablePred`), which
     automatically implies partial computability of `Φ` (`step_partrec₂`) as well as bounded step
     checking (`stepLeBool`) and total bounded evaluation (`evalIfStepLe`).
3. **Concrete Instantiation (`evalnStepMeasure : BlumMeasure`):**
   - Built directly from Mathlib's `Nat.Partrec.Code.evaln` without axioms or stubs:
     `evalnStep e x` is the least fuel `k` at which `evaln k (ofNat Code e) x` returns `some _`,
     with primitive-recursive decider `evalnStepCheck` (`evalnStepCheck_primrec`) and universal
     lower bound `x + 1 ≤ t` (`evalnStep_ge_succ`).
4. **Blum's Theorem 1 (`blum67_arbitrarily_complex_predicate`):**
   - For every Blum measure `M` and every total computable function `g : ℕ → ℕ`, there exists a
     total computable `0/1`-valued function `f : ℕ → ℕ` such that every program `e` computing `f`
     satisfies `g x < Φ e x` for all sufficiently large `x` (proved via finite cancellation).
5. **Blum's Theorem 2 (`blum67_recursive_relatedness`):**
   - Any two Blum measures `M₁, M₂` are recursively related by a single total computable monotone
     function `r : ℕ × ℕ → ℕ` satisfying `t₁ ≤ r (x, t₂) ∧ t₂ ≤ r (x, t₁)` for every program `e`
     and every input `x ≥ e` where the computation halts.
-/

namespace PNP.Blum67

open Encodable Denumerable

/-! ## Section 1: Canonical Acceptable Gödel Numbering (`phi`), `s-m-n`, and Kleene Recursion -/

/-- Canonical acceptable programming system `φ_e(x)` induced by Mathlib's `Nat.Partrec.Code`. -/
def phi (e x : ℕ) : Part ℕ :=
  Nat.Partrec.Code.eval (ofNat Nat.Partrec.Code e) x

/-- Universal evaluation `phi` is partial computable (`Partrec₂`). -/
theorem phi_partrec₂ : Partrec₂ phi :=
  Nat.Partrec.Code.eval_part.comp (Computable.ofNat Nat.Partrec.Code |>.comp Computable.fst)
    Computable.snd

/-- Every unary partial computable function `f : ℕ →. ℕ` has an index in `phi`. -/
theorem phi_exists_code {f : ℕ →. ℕ} (hf : Partrec f) : ∃ e : ℕ, phi e = f := by
  rcases Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hf) with ⟨c, hc⟩
  refine ⟨encode c, funext fun x => ?_⟩
  simp [phi, hc]

/-- Primitive-recursive `s-m-n` specialization function on numeric `Nat.Partrec.Code` indices. -/
def smnCode (e a : ℕ) : ℕ :=
  encode (Nat.Partrec.Code.curry (ofNat Nat.Partrec.Code e) a)

/-- `smnCode` is primitive recursive (`Primrec₂`). -/
theorem smnCode_primrec₂ : Primrec₂ smnCode :=
  Primrec.encode.comp <|
    Nat.Partrec.Code.primrec₂_curry.comp
      ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.fst) Primrec.snd

/-- Correctness of `smnCode`: `φ_{smnCode e a}(x) = φ_e(⟨a, x⟩)`. -/
@[simp]
theorem phi_smnCode (e a x : ℕ) : phi (smnCode e a) x = phi e (Nat.pair a x) := by
  simp [phi, smnCode, Nat.Partrec.Code.eval_curry]

/-- Existential `s-m-n` theorem for `phi`. -/
theorem phi_smn :
    ∃ s : ℕ → ℕ → ℕ, Computable₂ s ∧ ∀ e a x, phi (s e a) x = phi e (Nat.pair a x) :=
  ⟨smnCode, smnCode_primrec₂.to_comp, phi_smnCode⟩

/-- Kleene's Second Recursion Theorem for `phi`. -/
theorem kleene_rec_theorem {F : ℕ → ℕ →. ℕ} (hF : Partrec₂ F) : ∃ e : ℕ, phi e = F e := by
  have hF' : Partrec₂ (fun c : Nat.Partrec.Code => fun x : ℕ => F (encode c) x) :=
    hF.comp (Computable.encode.comp Computable.fst) Computable.snd
  rcases Nat.Partrec.Code.fixed_point₂ hF' with ⟨c, hc⟩
  refine ⟨encode c, funext fun x => ?_⟩
  simpa [phi] using congrFun hc x

/-! ## Section 2: Computable & Partial-Computable Combinators -/

/-- Partial-computable conditional that only evaluates the selected branch. -/
theorem partrec_ite {α : Type*} [Primcodable α] {b : α → Bool} {f g : α →. ℕ}
    (hb : Computable b) (hf : Partrec f) (hg : Partrec g) :
    Partrec (fun a => if b a then f a else g a) := by
  have h1 : Partrec (fun n : ℕ => (decode (α := α) n : Part α)) :=
    Computable.ofOption Computable.decode
  have hf_nat : Partrec (fun n : ℕ => (decode (α := α) n : Part α).bind f) :=
    h1.bind (hf.comp Computable.snd).to₂
  have hg_nat : Partrec (fun n : ℕ => (decode (α := α) n : Part α).bind g) :=
    h1.bind (hg.comp Computable.snd).to₂
  rcases phi_exists_code hf_nat with ⟨ef, hef⟩
  rcases phi_exists_code hg_nat with ⟨eg, heg⟩
  have hsel : Computable (fun a : α => if b a then ef else eg) := by
    refine (Computable.cond hb (Computable.const ef) (Computable.const eg)).of_eq fun a => ?_
    cases b a <;> rfl
  refine (phi_partrec₂.comp hsel Computable.encode).of_eq fun a => ?_
  cases hb_val : b a
  · simp only [Bool.false_eq_true, ↓reduceIte, heg, encodek]
    exact Part.ext fun y => by
      change y ∈ (Part.some a).bind (fun x => (g x : Part ℕ)) ↔ y ∈ (g a : Part ℕ)
      simp
  · simp only [↓reduceIte, hef, encodek]
    exact Part.ext fun y => by
      change y ∈ (Part.some a).bind (fun x => (f x : Part ℕ)) ↔ y ∈ (f a : Part ℕ)
      simp

/-- Bounded existential test `∃ k < n, P a k = true` defined by primitive recursion on `n`. -/
def anyBelow {α : Type*} (P : α → ℕ → Bool) (a : α) : ℕ → Bool
  | 0 => false
  | n + 1 => anyBelow P a n || P a n

/-- Specification of `anyBelow`: returns `true` iff some `k < n` satisfies `P a k = true`. -/
theorem anyBelow_eq_true_iff {α : Type*} (P : α → ℕ → Bool) (a : α) :
    ∀ n : ℕ, anyBelow P a n = true ↔ ∃ k < n, P a k = true
  | 0 => by simp [anyBelow]
  | n + 1 => by
    simp only [anyBelow, Bool.or_eq_true, anyBelow_eq_true_iff P a n]
    constructor
    · rintro (⟨k, hk, hP⟩ | hP)
      · exact ⟨k, Nat.lt_succ_of_lt hk, hP⟩
      · exact ⟨n, Nat.lt_succ_self n, hP⟩
    · rintro ⟨k, hk, hP⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact Or.inl ⟨k, hlt, hP⟩
      · exact Or.inr hP

/-- `anyBelow` preserves computability. -/
theorem computable_anyBelow {α : Type*} [Primcodable α] {P : α → ℕ → Bool} {n : α → ℕ}
    (hP : Computable₂ P) (hn : Computable n) :
    Computable (fun a => anyBelow P a (n a)) := by
  have hstep : Computable₂ (fun (a : α) (p : ℕ × Bool) => p.2 || P a p.1) :=
    Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd)
      (hP.comp Computable.fst (Computable.fst.comp Computable.snd))
  refine (Computable.nat_rec hn (Computable.const false) hstep).of_eq fun a => ?_
  induction n a with
  | zero => rfl
  | succ k ih => simp [anyBelow, ih]

/-- Bounded search returning the least `k < n` satisfying `P a k = true`, if any exists. -/
def findBelow {α : Type*} (P : α → ℕ → Bool) (a : α) : ℕ → Option ℕ
  | 0 => none
  | n + 1 =>
    match findBelow P a n with
    | some k => some k
    | none => if P a n then some n else none

/-- Specification of `findBelow` returning `some k`: `k < n`, `P a k = true`, and `k` is least. -/
theorem findBelow_eq_some_iff {α : Type*} (P : α → ℕ → Bool) (a : α) :
    ∀ n k : ℕ, findBelow P a n = some k ↔ k < n ∧ P a k = true ∧ ∀ j < k, P a j = false
  | 0, k => by simp [findBelow]
  | n + 1, k => by
    simp only [findBelow]
    cases hrec : findBelow P a n with
    | some m =>
      have hm := (findBelow_eq_some_iff P a n m).mp hrec
      constructor
      · intro h
        have rfl_mk : m = k := Option.some.inj h
        subst rfl_mk
        exact ⟨Nat.lt_succ_of_lt hm.1, hm.2.1, hm.2.2⟩
      · rintro ⟨_, hkP, hkmin⟩
        have hkm : k = m := by
          rcases lt_trichotomy k m with hlt | heq | hgt
          · have hf := hm.2.2 k hlt
            rw [hkP] at hf
            exact absurd hf (by decide)
          · exact heq
          · have hf := hkmin m hgt
            rw [hm.2.1] at hf
            exact absurd hf (by decide)
        simp [hkm]
    | none =>
      have hnone : ∀ j < n, P a j = false := by
        intro j hj
        by_contra hne
        have htrue : P a j = true := Bool.eq_true_of_not_eq_false hne
        have hex : ∃ m < n, P a m = true := ⟨j, hj, htrue⟩
        let m := Nat.find hex
        have hm := Nat.find_spec hex
        have hm_min : ∀ r < m, P a r = false := by
          intro r hr
          have hnot := Nat.find_min hex hr
          push Not at hnot
          exact Bool.eq_false_iff.mpr (hnot (lt_trans hr hm.1))
        have hsome := (findBelow_eq_some_iff P a n m).mpr ⟨hm.1, hm.2, hm_min⟩
        rw [hrec] at hsome
        cases hsome
      cases hPn : P a n with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
        rintro ⟨hk, hkP, _⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · rw [hnone k hlt] at hkP
          exact absurd hkP (by decide)
        · rw [hPn] at hkP
          exact absurd hkP (by decide)
      | true =>
        simp only [↓reduceIte, Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨Nat.lt_succ_self n, hPn, hnone⟩
        · rintro ⟨hk, hkP, _⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · rw [hnone k hlt] at hkP
            exact absurd hkP (by decide)
          · rfl

/-- Specification of `findBelow` returning `none`: no `k < n` satisfies `P a k = true`. -/
theorem findBelow_eq_none_iff {α : Type*} (P : α → ℕ → Bool) (a : α) (n : ℕ) :
    findBelow P a n = none ↔ ∀ k < n, P a k = false := by
  constructor
  · intro hnone k hk
    by_contra hne
    have htrue : P a k = true := Bool.eq_true_of_not_eq_false hne
    have hex : ∃ m < n, P a m = true := ⟨k, hk, htrue⟩
    let m := Nat.find hex
    have hm := Nat.find_spec hex
    have hsome := (findBelow_eq_some_iff P a n m).mpr ⟨hm.1, hm.2, fun r hr => by
      have hnot := Nat.find_min hex hr
      push Not at hnot
      exact Bool.eq_false_iff.mpr (hnot (lt_trans hr hm.1))⟩
    rw [hnone] at hsome
    cases hsome
  · intro hall
    cases h : findBelow P a n with
    | none => rfl
    | some k =>
      have hk := (findBelow_eq_some_iff P a n k).mp h
      have hf := hall k hk.1
      rw [hk.2.1] at hf
      exact absurd hf (by decide)

/-- `findBelow` preserves computability. -/
theorem computable_findBelow {α : Type*} [Primcodable α] {P : α → ℕ → Bool} {n : α → ℕ}
    (hP : Computable₂ P) (hn : Computable n) :
    Computable (fun a => findBelow P a (n a)) := by
  have hnone : Computable (fun q : α × ℕ × Option ℕ =>
      cond (P q.1 q.2.1) (some q.2.1) (none : Option ℕ)) :=
    Computable.cond (hP.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.option_some.comp (Computable.fst.comp Computable.snd))
      (Computable.const none)
  have hsome : Computable₂ (fun (_ : α × ℕ × Option ℕ) (k : ℕ) => (some k : Option ℕ)) :=
    (Computable.option_some.comp Computable.snd).to₂
  have hstep : Computable₂ (fun (a : α) (p : ℕ × Option ℕ) =>
      Option.casesOn (motive := fun _ => Option ℕ) p.2
        (cond (P a p.1) (some p.1) none) (fun k => some k)) :=
    (Computable.option_casesOn (Computable.snd.comp Computable.snd) hnone hsome).to₂
  refine (Computable.nat_rec hn (Computable.const (none : Option ℕ)) hstep).of_eq fun a => ?_
  induction n a with
  | zero => rfl
  | succ k ih =>
    simp only [findBelow, ih]
    cases findBelow P a k with
    | some m => rfl
    | none => cases P a k <;> rfl

/-- Maximum of `f a k` over all `k < n` (returns `0` when `n = 0`). -/
def maxBelow {α : Type*} (f : α → ℕ → ℕ) (a : α) : ℕ → ℕ
  | 0 => 0
  | n + 1 => max (maxBelow f a n) (f a n)

/-- Every `k < n` satisfies `f a k ≤ maxBelow f a n`. -/
theorem le_maxBelow {α : Type*} (f : α → ℕ → ℕ) (a : α) :
    ∀ {n k : ℕ}, k < n → f a k ≤ maxBelow f a n
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, hk => by
    simp only [maxBelow]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact le_trans (le_maxBelow f a hlt) (le_max_left _ _)
    · exact le_max_right _ _

/-- `maxBelow` is monotone in the bound `n` and pointwise in `f`. -/
theorem maxBelow_mono {α : Type*} {f g : α → ℕ → ℕ} {a b : α} {n m : ℕ}
    (hnm : n ≤ m) (hfg : ∀ k < n, f a k ≤ g b k) :
    maxBelow f a n ≤ maxBelow g b m := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    simp only [maxBelow]
    exact max_le
      (ih (Nat.le_of_succ_le hnm) (fun k hk => hfg k (Nat.lt_succ_of_lt hk)))
      (le_trans (hfg n (Nat.lt_succ_self n)) (le_maxBelow g b (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hnm)))

/-- Binary `max` on `ℕ` is computable (`Computable₂`). -/
theorem computable₂_max : Computable₂ (fun x y : ℕ => max x y) := by
  have hle : Computable (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) :=
    Primrec.nat_le.computablePred.decide
  have hprod : Computable (fun p : ℕ × ℕ => max p.1 p.2) := by
    refine (Computable.cond hle Computable.snd Computable.fst).of_eq fun p => ?_
    by_cases h : p.1 ≤ p.2
    · simp [h]
    · simp [h, Nat.le_of_not_ge]
  exact hprod.to₂

/-- `maxBelow` preserves computability. -/
theorem computable_maxBelow {α : Type*} [Primcodable α] {f : α → ℕ → ℕ} {n : α → ℕ}
    (hf : Computable₂ f) (hn : Computable n) :
    Computable (fun a => maxBelow f a (n a)) := by
  have hstep : Computable₂ (fun (a : α) (p : ℕ × ℕ) => max p.2 (f a p.1)) :=
    (computable₂_max.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  refine (Computable.nat_rec hn (Computable.const 0) hstep).of_eq fun a => ?_
  induction n a with
  | zero => rfl
  | succ k ih => simp [maxBelow, ih]

/-- Decidable list membership `n ∈ L` is primitive recursive (`Primrec₂`). -/
theorem primrec₂_list_elem : Primrec₂ (fun (L : List ℕ) (n : ℕ) => L.elem n) := by
  have hfold : Primrec (fun p : List ℕ × ℕ =>
      p.1.foldl (fun acc x => acc || decide (x = p.2)) false) := by
    have hstep : Primrec (fun q : (List ℕ × ℕ) × (Bool × ℕ) =>
        q.2.1 || decide (q.2.2 = q.1.2)) :=
      Primrec.or.comp (Primrec.fst.comp Primrec.snd) <|
        (Primrec.eq (α := ℕ)).decide.comp
          (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)
    exact Primrec.list_foldl Primrec.fst (Primrec.const false) hstep.to₂
  refine hfold.of_eq fun ⟨L, n⟩ => ?_
  have aux : ∀ (L : List ℕ) (acc : Bool),
      L.foldl (fun b x => b || decide (x = n)) acc = (acc || L.elem n) := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons a t ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.elem_cons]
      cases acc
      · by_cases h : a = n
        · subst h; simp
        · have hbeq : (n == a) = false := beq_eq_false_iff_ne.mpr (fun heq => h heq.symm)
          simp [h, hbeq]
      · simp
  simpa using aux L false

/-! ## Section 3: Blum Axiomatic Complexity Measures -/

/-- A **Blum axiomatic complexity measure** `(φ, Φ)` over the canonical numbering `phi`:
- Axiom 1 (`dom_iff`): `Φ_e(x)` terminates if and only if `φ_e(x)` terminates.
- Axiom 2 (`stepCheck`, `stepCheck_computable`, `stepCheck_iff`): the step relation
  `Φ_e(x) = some t` is computably decidable. -/
structure BlumMeasure where
  -- Abstract step-count partial function `Φ_e(x)`.
  step : ℕ → ℕ →. ℕ
  -- Blum Axiom 1: domain equivalence between `phi` and `step`.
  dom_iff : ∀ e x, (phi e x).Dom ↔ (step e x).Dom
  -- Effective Boolean decider for the step graph `Φ_e(x) = some t`.
  stepCheck : ℕ → ℕ → ℕ → Bool
  -- Computability of the step-graph decider.
  stepCheck_computable : Computable (fun p : (ℕ × ℕ) × ℕ => stepCheck p.1.1 p.1.2 p.2)
  -- Soundness and completeness of `stepCheck`.
  stepCheck_iff : ∀ e x t, stepCheck e x t = true ↔ step e x = Part.some t

namespace BlumMeasure

/-- Blum Axiom 2 stated in terms of Mathlib's `ComputablePred`. -/
theorem step_graph_computablePred (M : BlumMeasure) :
    ComputablePred (fun p : (ℕ × ℕ) × ℕ => M.step p.1.1 p.1.2 = Part.some p.2) := by
  let dec : DecidablePred (fun p : (ℕ × ℕ) × ℕ => M.step p.1.1 p.1.2 = Part.some p.2) :=
    fun p => decidable_of_iff (M.stepCheck p.1.1 p.1.2 p.2 = true) (M.stepCheck_iff p.1.1 p.1.2 p.2)
  refine ⟨dec, M.stepCheck_computable.of_eq fun p => ?_⟩
  cases h : M.stepCheck p.1.1 p.1.2 p.2
  · simp [← M.stepCheck_iff, h]
  · simp [← M.stepCheck_iff, h]

/-- `M.step e x` is recovered by unbounded minimization over `M.stepCheck e x`. -/
theorem step_eq_rfind (M : BlumMeasure) (e x : ℕ) :
    M.step e x = Nat.rfind (fun t => Part.some (M.stepCheck e x t)) := by
  let p : ℕ →. Bool := fun t => Part.some (M.stepCheck e x t)
  change M.step e x = Nat.rfind p
  apply Part.ext
  intro t
  rw [Nat.mem_rfind]
  constructor
  · intro ht
    have hsome : M.step e x = Part.some t := Part.eq_some_iff.mpr ht
    refine ⟨Part.mem_some_iff.mpr ((M.stepCheck_iff e x t).mpr hsome).symm, fun {m} hm => ?_⟩
    apply Part.mem_some_iff.mpr
    symm
    by_contra hne
    have htrue : M.stepCheck e x m = true := Bool.eq_true_of_not_eq_false hne
    have hm_some := (M.stepCheck_iff e x m).mp htrue
    rw [hsome] at hm_some
    have hmt : t = m := by simpa [Part.some_inj] using hm_some
    omega
  · rintro ⟨ht, _⟩
    have htrue : M.stepCheck e x t = true := (Part.mem_some_iff.mp ht).symm
    exact Part.eq_some_iff.mp ((M.stepCheck_iff e x t).mp htrue)

/-- Every Blum complexity measure `M.step` is automatically partial computable (`Partrec₂`). -/
theorem step_partrec₂ (M : BlumMeasure) : Partrec₂ M.step := by
  have hcheck : Partrec₂ (fun (p : ℕ × ℕ) (t : ℕ) => Part.some (M.stepCheck p.1 p.2 t)) :=
    M.stepCheck_computable.partrec.to₂
  refine (Partrec.rfind hcheck).of_eq fun ⟨e, x⟩ => (M.step_eq_rfind e x).symm

/-- Effective bounded step check: returns `true` iff `∃ t ≤ b, Φ_e(x) = some t`. -/
def stepLeBool (M : BlumMeasure) (e x b : ℕ) : Bool :=
  anyBelow (fun p : ℕ × ℕ => M.stepCheck p.1 p.2) (e, x) (b + 1)

/-- Specification of `stepLeBool`. -/
theorem stepLeBool_iff (M : BlumMeasure) (e x b : ℕ) :
    M.stepLeBool e x b = true ↔ ∃ t ≤ b, M.step e x = Part.some t := by
  rw [stepLeBool, anyBelow_eq_true_iff]
  constructor
  · rintro ⟨t, ht, hcheck⟩
    exact ⟨t, Nat.lt_succ_iff.mp ht, (M.stepCheck_iff e x t).mp hcheck⟩
  · rintro ⟨t, ht, hstep⟩
    exact ⟨t, Nat.lt_succ_of_le ht, (M.stepCheck_iff e x t).mpr hstep⟩

/-- `stepLeBool` is monotone in the step budget `b`. -/
theorem stepLeBool_mono (M : BlumMeasure) {e x b₁ b₂ : ℕ} (hb : b₁ ≤ b₂)
    (h : M.stepLeBool e x b₁ = true) : M.stepLeBool e x b₂ = true := by
  rcases (M.stepLeBool_iff e x b₁).mp h with ⟨t, ht, hstep⟩
  exact (M.stepLeBool_iff e x b₂).mpr ⟨t, le_trans ht hb, hstep⟩

/-- `stepLeBool` is computable. -/
theorem stepLeBool_computable (M : BlumMeasure) :
    Computable (fun p : (ℕ × ℕ) × ℕ => M.stepLeBool p.1.1 p.1.2 p.2) := by
  have hP : Computable₂ (fun (p : (ℕ × ℕ) × ℕ) (t : ℕ) => M.stepCheck p.1.1 p.1.2 t) :=
    (M.stepCheck_computable.comp
      ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂
  have hn : Computable (fun p : (ℕ × ℕ) × ℕ => p.2 + 1) :=
    Primrec.succ.to_comp.comp Computable.snd
  refine (computable_anyBelow hP hn).of_eq fun ⟨⟨e, x⟩, b⟩ => ?_
  change anyBelow (fun p : (ℕ × ℕ) × ℕ => fun t => M.stepCheck p.1.1 p.1.2 t) ((e, x), b) (b + 1) =
    anyBelow (fun p : ℕ × ℕ => M.stepCheck p.1 p.2) (e, x) (b + 1)
  induction (b + 1) with
  | zero => rfl
  | succ k ih => simp [anyBelow, ih]

/-- Composition helper for `stepLeBool_computable`. -/
theorem stepLeBool_computable_comp (M : BlumMeasure) {α : Type*} [Primcodable α]
    {e x b : α → ℕ} (he : Computable e) (hx : Computable x) (hb : Computable b) :
    Computable (fun a => M.stepLeBool (e a) (x a) (b a)) :=
  (M.stepLeBool_computable.comp ((he.pair hx).pair hb)).of_eq fun _ => rfl

/-- If `M.stepLeBool e x b = true`, then `phi e x` terminates. -/
theorem phi_dom_of_stepLeBool (M : BlumMeasure) {e x b : ℕ} (h : M.stepLeBool e x b = true) :
    (phi e x).Dom := by
  rcases (M.stepLeBool_iff e x b).mp h with ⟨t, _, hstep⟩
  exact (M.dom_iff e x).mpr (by rw [hstep]; exact Part.some_dom t)

/-- Total bounded evaluation: evaluates `phi e x` when `Φ_e(x) ≤ b`, and returns `0` otherwise. -/
noncomputable def evalIfStepLe (M : BlumMeasure) (e x b : ℕ) : ℕ :=
  if h : M.stepLeBool e x b = true then
    (phi e x).get (M.phi_dom_of_stepLeBool h)
  else
    0

/-- `evalIfStepLe` is computable for every abstract Blum measure `M`. -/
theorem evalIfStepLe_computable (M : BlumMeasure) :
    Computable (fun p : (ℕ × ℕ) × ℕ => M.evalIfStepLe p.1.1 p.1.2 p.2) := by
  have hpart : Partrec (fun p : (ℕ × ℕ) × ℕ =>
      if M.stepLeBool p.1.1 p.1.2 p.2 then phi p.1.1 p.1.2 else Part.some 0) :=
    partrec_ite M.stepLeBool_computable
      (phi_partrec₂.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst))
      (Computable.const 0).partrec
  refine hpart.of_eq_tot fun ⟨⟨e, x⟩, b⟩ => ?_
  dsimp only [evalIfStepLe]
  split_ifs with h
  · simp [Part.get_mem]
  · simp

/-- When `M.stepLeBool e x b = true` and `phi e x = Part.some v`, `evalIfStepLe` returns `v`. -/
theorem evalIfStepLe_eq_of_stepLe (M : BlumMeasure) {e x b v : ℕ}
    (hle : M.stepLeBool e x b = true) (hphi : phi e x = Part.some v) :
    M.evalIfStepLe e x b = v := by
  simp [evalIfStepLe, hle, hphi]

/-- The complexity class `C_Φ(t)` of total functions computable within step bound `t` almost
everywhere. -/
def ComplexityClass (M : BlumMeasure) (t : ℕ → ℕ) : Set (ℕ → ℕ) :=
  {f | ∃ e : ℕ, (∀ x, phi e x = Part.some (f x)) ∧
    ∃ N : ℕ, ∀ x ≥ N, ∃ s, M.step e x = Part.some s ∧ s ≤ t x}

end BlumMeasure

/-! ## Section 4: Concrete Verified Instantiation (`evalnStepMeasure`) -/

/-- Exact step-graph decider for `Nat.Partrec.Code.evaln`: `evalnStepCheck e x t = true` iff `t`
is the least fuel bound `k` at which `Code.evaln k (ofNat Code e) x` returns `some _`. -/
def evalnStepCheck (e x t : ℕ) : Bool :=
  match t with
  | 0 => false
  | t' + 1 =>
    let c := ofNat Nat.Partrec.Code e
    (Nat.Partrec.Code.evaln (t' + 1) c x).isSome &&
      !(Nat.Partrec.Code.evaln t' c x).isSome

/-- `evalnStepCheck` is primitive recursive (`Primrec`). -/
theorem evalnStepCheck_primrec :
    Primrec (fun p : (ℕ × ℕ) × ℕ => evalnStepCheck p.1.1 p.1.2 p.2) := by
  have heval1 : Primrec (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      (Nat.Partrec.Code.evaln (q.2 + 1) (ofNat Nat.Partrec.Code q.1.1.1) q.1.1.2).isSome) :=
    Primrec.option_isSome.comp <|
      Nat.Partrec.Code.primrec_evaln.comp <|
        ((Primrec.succ.comp Primrec.snd).pair
          ((Primrec.ofNat Nat.Partrec.Code).comp
            (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).pair
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have heval0 : Primrec (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      (Nat.Partrec.Code.evaln q.2 (ofNat Nat.Partrec.Code q.1.1.1) q.1.1.2).isSome) :=
    Primrec.option_isSome.comp <|
      Nat.Partrec.Code.primrec_evaln.comp <|
        (Primrec.snd.pair
          ((Primrec.ofNat Nat.Partrec.Code).comp
            (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).pair
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hsucc : Primrec₂ (fun (p : (ℕ × ℕ) × ℕ) (t' : ℕ) =>
      (Nat.Partrec.Code.evaln (t' + 1) (ofNat Nat.Partrec.Code p.1.1) p.1.2).isSome &&
        !(Nat.Partrec.Code.evaln t' (ofNat Nat.Partrec.Code p.1.1) p.1.2).isSome) :=
    Primrec.and.comp heval1 (Primrec.not.comp heval0)
  refine (Primrec.nat_casesOn Primrec.snd (Primrec.const false) hsucc).of_eq fun ⟨⟨e, x⟩, t⟩ => ?_
  cases t <;> rfl

/-- Concrete `evaln` step-count partial function: least fuel `k` at which `Code.evaln` converges. -/
def evalnStep (e x : ℕ) : Part ℕ :=
  Nat.rfind (fun k =>
    Part.some (Nat.Partrec.Code.evaln k (ofNat Nat.Partrec.Code e) x).isSome)

/-- Exact correctness of `evalnStepCheck` against `evalnStep`. -/
theorem evalnStepCheck_iff (e x t : ℕ) :
    evalnStepCheck e x t = true ↔ evalnStep e x = Part.some t := by
  let c := ofNat Nat.Partrec.Code e
  let p : ℕ →. Bool := fun k => Part.some (Nat.Partrec.Code.evaln k c x).isSome
  change evalnStepCheck e x t = true ↔ Nat.rfind p = Part.some t
  rw [Part.eq_some_iff, Nat.mem_rfind]
  constructor
  · intro hcheck
    cases t with
    | zero => simp [evalnStepCheck] at hcheck
    | succ t' =>
      simp only [evalnStepCheck, Bool.and_eq_true, Bool.not_eq_true'] at hcheck
      refine ⟨Part.mem_some_iff.mpr hcheck.1.symm, fun {m} hm => ?_⟩
      apply Part.mem_some_iff.mpr
      symm
      by_contra hne
      have htrue : (Nat.Partrec.Code.evaln m c x).isSome = true :=
        Bool.eq_true_of_not_eq_false hne
      rcases Option.isSome_iff_exists.mp htrue with ⟨v, hv⟩
      have hv' := Nat.Partrec.Code.evaln_mono (Nat.le_of_lt_succ hm) hv
      have ht' : (Nat.Partrec.Code.evaln t' c x).isSome = true :=
        Option.isSome_iff_exists.mpr ⟨v, hv'⟩
      rw [hcheck.2] at ht'
      exact absurd ht' (by decide)
  · rintro ⟨ht, hmin⟩
    have htrue : (Nat.Partrec.Code.evaln t c x).isSome = true :=
      (Part.mem_some_iff.mp ht).symm
    cases t with
    | zero =>
      simp [Nat.Partrec.Code.evaln] at htrue
    | succ t' =>
      have hprev : (Nat.Partrec.Code.evaln t' c x).isSome = false :=
        (Part.mem_some_iff.mp (hmin (Nat.lt_succ_self t'))).symm
      simp [evalnStepCheck, c, htrue, hprev]

/-- Blum Axiom 1 for `evalnStep`: `(phi e x).Dom ↔ (evalnStep e x).Dom`. -/
theorem evalnStep_dom_iff (e x : ℕ) : (phi e x).Dom ↔ (evalnStep e x).Dom := by
  let c := ofNat Nat.Partrec.Code e
  let p : ℕ →. Bool := fun k => Part.some (Nat.Partrec.Code.evaln k c x).isSome
  change (Nat.Partrec.Code.eval c x).Dom ↔ (Nat.rfind p).Dom
  rw [Part.dom_iff_mem, Nat.rfind_dom]
  constructor
  · rintro ⟨v, hv⟩
    rcases Nat.Partrec.Code.evaln_complete.mp hv with ⟨k, hk⟩
    refine ⟨k, Part.mem_some_iff.mpr ?_, fun {_} _ => Part.some_dom _⟩
    exact (Option.isSome_iff_exists.mpr ⟨v, hk⟩).symm
  · rintro ⟨k, hk, _⟩
    have htrue : (Nat.Partrec.Code.evaln k c x).isSome = true :=
      (Part.mem_some_iff.mp hk).symm
    rcases Option.isSome_iff_exists.mp htrue with ⟨v, hv⟩
    exact ⟨v, Nat.Partrec.Code.evaln_sound hv⟩

/-- Concrete, axiom-free Blum complexity measure induced by `Nat.Partrec.Code.evaln`. -/
def evalnStepMeasure : BlumMeasure where
  step := evalnStep
  dom_iff := evalnStep_dom_iff
  stepCheck := evalnStepCheck
  stepCheck_computable := evalnStepCheck_primrec.to_comp
  stepCheck_iff := evalnStepCheck_iff

/-- Every halting computation in `evalnStepMeasure` on input `x` requires step count at least
`x + 1` (by `Nat.Partrec.Code.evaln_bound`). -/
theorem evalnStep_ge_succ (e x t : ℕ) (h : evalnStepMeasure.step e x = Part.some t) :
    x + 1 ≤ t := by
  have hcheck := (evalnStepCheck_iff e x t).mpr h
  cases t with
  | zero => simp [evalnStepCheck] at hcheck
  | succ t' =>
    simp only [evalnStepCheck, Bool.and_eq_true] at hcheck
    rcases Option.isSome_iff_exists.mp hcheck.1 with ⟨v, hv⟩
    exact Nat.Partrec.Code.evaln_bound hv

/-! ## Section 5: Blum's Theorem 1 — Arbitrarily Complex `0/1`-Valued Computable Predicates -/

section ArbitrarilyComplex

variable (M : BlumMeasure) (g : ℕ → ℕ)

/-- At stage `x` with already-cancelled index list `C`, select the least `e ≤ x` not in `C`
whose step count on `x` is at most `g x`. -/
def diagCand (x : ℕ) (C : List ℕ) : Option ℕ :=
  findBelow (fun p : ℕ × List ℕ => fun e => !p.2.elem e && M.stepLeBool e p.1 (g p.1))
    (x, C) (x + 1)

/-- Cumulative list of indices cancelled strictly before stage `x`. -/
def diagCancelList : ℕ → List ℕ
  | 0 => []
  | x + 1 =>
    match diagCand M g x (diagCancelList x) with
    | some e => e :: diagCancelList x
    | none => diagCancelList x

/-- The index (if any) cancelled at stage `x`. -/
def diagChosen (x : ℕ) : Option ℕ :=
  diagCand M g x (diagCancelList M g x)

/-- The diagonal `0/1`-valued function constructed against bound `g` in Blum measure `M`. -/
noncomputable def diagFn (x : ℕ) : ℕ :=
  match diagChosen M g x with
  | some e => if M.evalIfStepLe e x (g x) = 0 then 1 else 0
  | none => 0

/-- `diagFn` takes values strictly in `{0, 1}`. -/
theorem diagFn_le_one (x : ℕ) : diagFn M g x ≤ 1 := by
  unfold diagFn
  cases diagChosen M g x with
  | none => simp
  | some e => dsimp; split_ifs <;> simp

/-- `diagCand` is computable when `g` is computable. -/
theorem diagCand_computable (hg : Computable g) :
    Computable₂ (diagCand M g) := by
  have hfst : Computable (fun q : (ℕ × List ℕ) × ℕ => q.1.1) :=
    (Primrec.fst.comp Primrec.fst).to_comp
  have hsnd1 : Computable (fun q : (ℕ × List ℕ) × ℕ => q.1.2) :=
    (Primrec.snd.comp Primrec.fst).to_comp
  have hsnd : Computable (fun q : (ℕ × List ℕ) × ℕ => q.2) :=
    Primrec.snd.to_comp
  have helem : Computable (fun q : (ℕ × List ℕ) × ℕ => q.1.2.elem q.2) :=
    primrec₂_list_elem.to_comp.comp hsnd1 hsnd
  have hstep : Computable (fun q : (ℕ × List ℕ) × ℕ => M.stepLeBool q.2 q.1.1 (g q.1.1)) :=
    M.stepLeBool_computable_comp hsnd hfst (hg.comp hfst)
  have hP : Computable₂ (fun (p : ℕ × List ℕ) (e : ℕ) =>
      !p.2.elem e && M.stepLeBool e p.1 (g p.1)) :=
    (Primrec.and.to_comp.comp (Primrec.not.to_comp.comp helem) hstep).of_eq fun _ => rfl
  have hn : Computable (fun p : ℕ × List ℕ => p.1 + 1) :=
    Primrec.succ.to_comp.comp Primrec.fst.to_comp
  show Computable (fun p : ℕ × List ℕ => diagCand M g p.1 p.2)
  exact (computable_findBelow hP hn).of_eq fun ⟨x, C⟩ => rfl

/-- `diagCancelList` is computable when `g` is computable. -/
theorem diagCancelList_computable (hg : Computable g) :
    Computable (diagCancelList M g) := by
  have hcand := diagCand_computable M g hg
  have hsome : Computable₂ (fun (q : ℕ × ℕ × List ℕ) (e : ℕ) => e :: q.2.2) :=
    (Primrec.list_cons.to_comp.comp Computable.snd
      (Computable.snd.comp (Computable.snd.comp Computable.fst))).to₂
  have hstep : Computable₂ (fun (_ : ℕ) (p : ℕ × List ℕ) =>
      Option.casesOn (motive := fun _ => List ℕ) (diagCand M g p.1 p.2) p.2 (fun e => e :: p.2)) :=
    (Computable.option_casesOn
      (hcand.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))
      (Computable.snd.comp Computable.snd) hsome).to₂
  refine (Computable.nat_rec Computable.id (Computable.const ([] : List ℕ)) hstep).of_eq fun x => ?_
  induction x with
  | zero => rfl
  | succ k ih =>
    simp only [id_eq] at ih ⊢
    change Option.casesOn (diagCand M g k
        (Nat.rec [] (fun y IH => Option.casesOn (diagCand M g y IH) IH (fun e => e :: IH)) k))
      (Nat.rec [] (fun y IH => Option.casesOn (diagCand M g y IH) IH (fun e => e :: IH)) k)
      (fun e => e :: Nat.rec [] (fun y IH => Option.casesOn (diagCand M g y IH) IH (fun e => e :: IH)) k) =
      diagCancelList M g (k + 1)
    rw [ih]
    simp only [diagCancelList]
    cases diagCand M g k (diagCancelList M g k) <;> rfl

/-- `diagFn` is computable when `g` is computable. -/
theorem diagFn_computable (hg : Computable g) : Computable (diagFn M g) := by
  have hchosen : Computable (diagChosen M g) :=
    (diagCand_computable M g hg).comp Computable.id (diagCancelList_computable M g hg)
  have hev : Computable (fun p : ℕ × ℕ => M.evalIfStepLe p.2 p.1 (g p.1)) :=
    M.evalIfStepLe_computable.comp
      ((Computable.snd.pair Computable.fst).pair (hg.comp Computable.fst))
  have hzero : Computable (fun p : ℕ × ℕ => decide (M.evalIfStepLe p.2 p.1 (g p.1) = 0)) :=
    (Primrec.eq (α := ℕ)).computablePred.decide.comp (hev.pair (Computable.const 0))
  have hsome_prod : Computable (fun p : ℕ × ℕ =>
      if M.evalIfStepLe p.2 p.1 (g p.1) = 0 then 1 else 0) := by
    refine (Computable.cond hzero (Computable.const 1) (Computable.const 0)).of_eq fun p => ?_
    by_cases h : M.evalIfStepLe p.2 p.1 (g p.1) = 0 <;> simp [h]
  refine (Computable.option_casesOn hchosen (Computable.const 0) hsome_prod.to₂).of_eq fun x => ?_
  unfold diagFn
  cases diagChosen M g x <;> rfl

/-- `diagCancelList` is monotone: cancelled indices stay cancelled at all later stages. -/
theorem diagCancelList_mono {x y e : ℕ} (hxy : x ≤ y) (he : e ∈ diagCancelList M g x) :
    e ∈ diagCancelList M g y := by
  induction y with
  | zero =>
    have hx : x = 0 := Nat.eq_zero_of_le_zero hxy
    subst hx
    exact he
  | succ k ih =>
    rcases Nat.le_succ_iff.mp hxy with hle | rfl
    · have hk := ih hle
      simp only [diagCancelList]
      cases diagCand M g k (diagCancelList M g k) with
      | none => exact hk
      | some c => exact List.mem_cons_of_mem c hk
    · exact he

/-- If `e` is chosen at stage `x`, then `e` is in `diagCancelList` at every stage `y > x`. -/
theorem mem_diagCancelList_of_chosen {x y e : ℕ} (hchosen : diagChosen M g x = some e)
    (hxy : x < y) : e ∈ diagCancelList M g y := by
  have h1 : e ∈ diagCancelList M g (x + 1) := by
    simp [diagCancelList, diagChosen] at hchosen ⊢
    rw [hchosen]
    exact List.mem_cons_self
  exact diagCancelList_mono M g hxy h1

/-- Each program index `e` is cancelled at most once. -/
theorem diagChosen_ne_after {x y e : ℕ} (hchosen : diagChosen M g x = some e) (hxy : x < y) :
    diagChosen M g y ≠ some e := by
  intro hy
  have hmem := mem_diagCancelList_of_chosen M g hchosen hxy
  have hspec := (findBelow_eq_some_iff _ _ _ _).mp hy
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hspec
  have helem : (diagCancelList M g y).elem e = true := List.elem_eq_true_of_mem hmem
  rw [helem] at hspec
  exact absurd hspec.2.1.1 (by decide)

/-- Every finite prefix of indices `{0, ..., k - 1}` eventually ceases to be cancelled. -/
theorem diagChosen_eventually_ne_lt :
    ∀ k : ℕ, ∃ N : ℕ, ∀ x ≥ N, ∀ i < k, diagChosen M g x ≠ some i
  | 0 => ⟨0, fun _ _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | k + 1 => by
    rcases diagChosen_eventually_ne_lt k with ⟨N₁, hN₁⟩
    by_cases hk : ∃ x₀, diagChosen M g x₀ = some k
    · rcases hk with ⟨x₀, hx₀⟩
      refine ⟨max N₁ (x₀ + 1), fun x hx i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hN₁ x (le_trans (le_max_left _ _) hx) i hlt
      · exact diagChosen_ne_after M g hx₀ (Nat.lt_of_succ_le (le_trans (le_max_right _ _) hx))
    · push Not at hk
      refine ⟨N₁, fun x hx i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hN₁ x hx i hlt
      · exact hk x

/-- An index `e` is in `diagCancelList M g x` only if it was chosen at some stage `z < x`. -/
theorem mem_diagCancelList_imp_chosen :
    ∀ {x e : ℕ}, e ∈ diagCancelList M g x → ∃ z < x, diagChosen M g z = some e
  | 0, _, h => by simp [diagCancelList] at h
  | x + 1, e, h => by
    simp only [diagCancelList] at h
    cases hc : diagCand M g x (diagCancelList M g x) with
    | none =>
      rw [hc] at h
      rcases mem_diagCancelList_imp_chosen h with ⟨z, hz, hcz⟩
      exact ⟨z, Nat.lt_succ_of_lt hz, hcz⟩
    | some c =>
      rw [hc] at h
      rcases List.mem_cons.mp h with rfl | htail
      · exact ⟨x, Nat.lt_succ_self x, hc⟩
      · rcases mem_diagCancelList_imp_chosen htail with ⟨z, hz, hcz⟩
        exact ⟨z, Nat.lt_succ_of_lt hz, hcz⟩

/-- **Blum's Theorem 1 (`blum67_arbitrarily_complex_predicate`, Blum 1967, Theorem 1):**
For every Blum complexity measure `M` and every total computable function `g : ℕ → ℕ`, there
exists a total computable `0/1`-valued function `f : ℕ → ℕ` such that every program `e` computing
`f` has step count strictly exceeding `g x` for all sufficiently large `x` (so `f ∉ C_Φ(g)`). -/
theorem blum67_arbitrarily_complex_predicate (hg : Computable g) :
    ∃ f : ℕ → ℕ, Computable f ∧ (∀ x, f x ≤ 1) ∧
      (∀ e : ℕ, (∀ x, phi e x = Part.some (f x)) →
        ∃ N : ℕ, ∀ x ≥ N, ∃ t, M.step e x = Part.some t ∧ g x < t) ∧
      f ∉ M.ComplexityClass g := by
  refine ⟨diagFn M g, diagFn_computable M g hg, diagFn_le_one M g, ?_, ?_⟩
  · intro e he
    have hnever : ∀ x, diagChosen M g x ≠ some e := by
      intro x hchosen
      have hspec := (findBelow_eq_some_iff _ _ _ _).mp hchosen
      simp only [Bool.and_eq_true] at hspec
      have heval : M.evalIfStepLe e x (g x) = diagFn M g x :=
        M.evalIfStepLe_eq_of_stepLe hspec.2.1.2 (he x)
      have hdef : diagFn M g x = if M.evalIfStepLe e x (g x) = 0 then 1 else 0 := by
        simp [diagFn, hchosen]
      rw [heval] at hdef
      split_ifs at hdef with h0 <;> omega
    rcases diagChosen_eventually_ne_lt M g e with ⟨N, hN⟩
    refine ⟨max e N, fun x hx => ?_⟩
    have hdom : (M.step e x).Dom := (M.dom_iff e x).mp (by rw [he x]; exact Part.some_dom _)
    rcases Part.dom_iff_mem.mp hdom with ⟨t, ht⟩
    have hstep : M.step e x = Part.some t := Part.eq_some_iff.mpr ht
    refine ⟨t, hstep, ?_⟩
    by_contra hle
    have htle : t ≤ g x := Nat.le_of_not_lt hle
    have hstepLe : M.stepLeBool e x (g x) = true := (M.stepLeBool_iff e x (g x)).mpr ⟨t, htle, hstep⟩
    have hnotmem : e ∉ diagCancelList M g x := by
      intro hmem
      rcases mem_diagCancelList_imp_chosen M g hmem with ⟨z, _, hz⟩
      exact hnever z hz
    have hcand_true : (!((diagCancelList M g x).elem e) && M.stepLeBool e x (g x)) = true := by
      simp [hnotmem, hstepLe]
    have hlt : e < x + 1 := Nat.lt_succ_of_le (le_trans (le_max_left _ _) hx)
    cases hch : diagChosen M g x with
    | none =>
      have hnone := (findBelow_eq_none_iff _ _ _).mp hch e hlt
      rw [hcand_true] at hnone
      exact absurd hnone (by decide)
    | some k =>
      have hk := (findBelow_eq_some_iff _ _ _ _).mp hch
      rcases lt_trichotomy k e with hlt' | rfl | hgt'
      · exact hN x (le_trans (le_max_right _ _) hx) k hlt' hch
      · exact hnever x hch
      · have hf := hk.2.2 e hgt'
        rw [hcand_true] at hf
        exact absurd hf (by decide)
  · rintro ⟨e, he, N₁, hN₁⟩
    have hnever : ∀ x, diagChosen M g x ≠ some e := by
      intro x hchosen
      have hspec := (findBelow_eq_some_iff _ _ _ _).mp hchosen
      simp only [Bool.and_eq_true] at hspec
      have heval : M.evalIfStepLe e x (g x) = diagFn M g x :=
        M.evalIfStepLe_eq_of_stepLe hspec.2.1.2 (he x)
      have hdef : diagFn M g x = if M.evalIfStepLe e x (g x) = 0 then 1 else 0 := by
        simp [diagFn, hchosen]
      rw [heval] at hdef
      split_ifs at hdef with h0 <;> omega
    rcases diagChosen_eventually_ne_lt M g e with ⟨N₂, hN₂⟩
    let x := max N₁ (max e N₂)
    rcases hN₁ x (le_max_left _ _) with ⟨t, hstep, htle⟩
    have hstepLe : M.stepLeBool e x (g x) = true := (M.stepLeBool_iff e x (g x)).mpr ⟨t, htle, hstep⟩
    have hnotmem : e ∉ diagCancelList M g x := by
      intro hmem
      rcases mem_diagCancelList_imp_chosen M g hmem with ⟨z, _, hz⟩
      exact hnever z hz
    have hcand_true : (!((diagCancelList M g x).elem e) && M.stepLeBool e x (g x)) = true := by
      simp [hnotmem, hstepLe]
    have hlt : e < x + 1 :=
      Nat.lt_succ_of_le (le_trans (le_max_left _ _) (le_max_right _ _))
    cases hch : diagChosen M g x with
    | none =>
      have hnone := (findBelow_eq_none_iff _ _ _).mp hch e hlt
      rw [hcand_true] at hnone
      exact absurd hnone (by decide)
    | some k =>
      have hk := (findBelow_eq_some_iff _ _ _ _).mp hch
      rcases lt_trichotomy k e with hlt' | rfl | hgt'
      · exact hN₂ x (le_trans (le_max_right _ _) (le_max_right _ _)) k hlt' hch
      · exact hnever x hch
      · have hf := hk.2.2 e hgt'
        rw [hcand_true] at hf
        exact absurd hf (by decide)

end ArbitrarilyComplex

/-! ## Section 6: Blum's Theorem 2 — Recursive Relatedness of Any Two Blum Measures -/

section RecursiveRelatedness

variable (M₁ M₂ : BlumMeasure)

/-- If `M₁.step e x ≤ y`, return `M₂.step e x` (guaranteed to halt by Blum Axiom 1); else `0`. -/
noncomputable def transferStep (e x y : ℕ) : ℕ :=
  if h : M₁.stepLeBool e x y = true then
    (M₂.step e x).get ((M₂.dom_iff e x).mp (M₁.phi_dom_of_stepLeBool h))
  else
    0

/-- `transferStep` is computable. -/
theorem transferStep_computable :
    Computable (fun p : (ℕ × ℕ) × ℕ => transferStep M₁ M₂ p.1.1 p.1.2 p.2) := by
  have hpart : Partrec (fun p : (ℕ × ℕ) × ℕ =>
      if M₁.stepLeBool p.1.1 p.1.2 p.2 then M₂.step p.1.1 p.1.2 else Part.some 0) :=
    partrec_ite M₁.stepLeBool_computable
      (M₂.step_partrec₂.comp (Computable.fst.comp Computable.fst)
        (Computable.snd.comp Computable.fst))
      (Computable.const 0).partrec
  refine hpart.of_eq_tot fun ⟨⟨e, x⟩, y⟩ => ?_
  dsimp only [transferStep]
  split_ifs with h
  · simp [Part.get_mem]
  · simp

/-- `transferStep` is monotone in its step-budget argument `y`. -/
theorem transferStep_mono_y {e x y₁ y₂ : ℕ} (hy : y₁ ≤ y₂) :
    transferStep M₁ M₂ e x y₁ ≤ transferStep M₁ M₂ e x y₂ := by
  unfold transferStep
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (M₁.stepLeBool_mono hy h1) h2
  · exact Nat.zero_le _
  · exact le_rfl

/-- Per-input raw relatedness bound taking the maximum mutual step transfer over all `e ≤ x`. -/
noncomputable def relateRaw (x y : ℕ) : ℕ :=
  max y (maxBelow (fun p : ℕ × ℕ => fun e =>
    max (transferStep M₁ M₂ e p.1 p.2) (transferStep M₂ M₁ e p.1 p.2)) (x, y) (x + 1))

/-- Monotone recursive relatedness function `r(x, y)` obtained by taking the prefix maximum of
`relateRaw x' y` over `x' ≤ x`. -/
noncomputable def relateBound (p : ℕ × ℕ) : ℕ :=
  maxBelow (fun y x' => relateRaw M₁ M₂ x' y) p.2 (p.1 + 1)

/-- Composition helper for `transferStep_computable`. -/
theorem transferStep_computable_comp {α : Type*} [Primcodable α] {e x y : α → ℕ}
    (he : Computable e) (hx : Computable x) (hy : Computable y) :
    Computable (fun a => transferStep M₁ M₂ (e a) (x a) (y a)) :=
  ((transferStep_computable M₁ M₂).comp ((he.pair hx).pair hy)).of_eq fun _ => rfl

/-- `relateBound` is computable. -/
theorem relateBound_computable : Computable (relateBound M₁ M₂) := by
  have hq2 : Computable (fun q : (ℕ × ℕ) × ℕ => q.2) := Primrec.snd.to_comp
  have hq11 : Computable (fun q : (ℕ × ℕ) × ℕ => q.1.1) := (Primrec.fst.comp Primrec.fst).to_comp
  have hq12 : Computable (fun q : (ℕ × ℕ) × ℕ => q.1.2) := (Primrec.snd.comp Primrec.fst).to_comp
  have ht1 : Computable (fun q : (ℕ × ℕ) × ℕ => transferStep M₁ M₂ q.2 q.1.1 q.1.2) :=
    transferStep_computable_comp M₁ M₂ hq2 hq11 hq12
  have ht2 : Computable (fun q : (ℕ × ℕ) × ℕ => transferStep M₂ M₁ q.2 q.1.1 q.1.2) :=
    transferStep_computable_comp M₂ M₁ hq2 hq11 hq12
  have hinner : Computable₂ (fun (p : ℕ × ℕ) (e : ℕ) =>
      max (transferStep M₁ M₂ e p.1 p.2) (transferStep M₂ M₁ e p.1 p.2)) :=
    (computable₂_max.comp ht1 ht2).of_eq fun _ => rfl
  have hraw : Computable₂ (relateRaw M₁ M₂) :=
    (computable₂_max.comp Computable.snd
      (computable_maxBelow hinner (Primrec.succ.to_comp.comp Primrec.fst.to_comp))).of_eq
      fun ⟨x, y⟩ => rfl
  have hraw' : Computable₂ (fun (p : ℕ × ℕ) (x' : ℕ) => relateRaw M₁ M₂ x' p.2) :=
    (hraw.comp hq2 hq12).of_eq fun _ => rfl
  have hn : Computable (fun p : ℕ × ℕ => p.1 + 1) :=
    Primrec.succ.to_comp.comp Primrec.fst.to_comp
  refine (computable_maxBelow hraw' hn).of_eq fun ⟨x, y⟩ => ?_
  change maxBelow (fun p : ℕ × ℕ => fun x' => relateRaw M₁ M₂ x' p.2) (x, y) (x + 1) =
    maxBelow (fun y' x' => relateRaw M₁ M₂ x' y') y (x + 1)
  induction (x + 1) with
  | zero => rfl
  | succ k ih => simp [maxBelow, ih]

/-- `relateBound` is monotone in both coordinates `x` and `y`. -/
theorem relateBound_mono {x₁ x₂ y₁ y₂ : ℕ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    relateBound M₁ M₂ (x₁, y₁) ≤ relateBound M₁ M₂ (x₂, y₂) := by
  unfold relateBound
  refine maxBelow_mono (Nat.succ_le_succ hx) fun x' _ => ?_
  unfold relateRaw
  refine max_le_max hy (maxBelow_mono le_rfl fun e _ => ?_)
  exact max_le_max (transferStep_mono_y M₁ M₂ hy) (transferStep_mono_y M₂ M₁ hy)

/-- `relateBound` always dominates its second argument: `y ≤ relateBound M₁ M₂ (x, y)`. -/
theorem le_relateBound (x y : ℕ) : y ≤ relateBound M₁ M₂ (x, y) :=
  le_trans (le_max_left _ _) (le_maxBelow (fun y x' => relateRaw M₁ M₂ x' y) y (Nat.lt_succ_self x))

/-- **Blum's Theorem 2 (`blum67_recursive_relatedness`, Blum 1967, Theorem 2):**
For any two Blum complexity measures `M₁` and `M₂`, there exists a total computable function
`r : ℕ × ℕ → ℕ`, monotone in both coordinates and satisfying `y ≤ r (x, y)`, such that for every
program `e` and every input `x ≥ e`, whenever `M₁.step e x = some t₁` and
`M₂.step e x = some t₂`, we have `t₁ ≤ r (x, t₂)` and `t₂ ≤ r (x, t₁)`. -/
theorem blum67_recursive_relatedness :
    ∃ r : ℕ × ℕ → ℕ, Computable r ∧
      (∀ {x₁ x₂ y₁ y₂}, x₁ ≤ x₂ → y₁ ≤ y₂ → r (x₁, y₁) ≤ r (x₂, y₂)) ∧
      (∀ x y, y ≤ r (x, y)) ∧
      ∀ e : ℕ, ∃ N : ℕ, ∀ x ≥ N, ∀ t₁ t₂ : ℕ,
        M₁.step e x = Part.some t₁ → M₂.step e x = Part.some t₂ →
          t₁ ≤ r (x, t₂) ∧ t₂ ≤ r (x, t₁) := by
  refine ⟨relateBound M₁ M₂, relateBound_computable M₁ M₂,
    fun hx hy => relateBound_mono M₁ M₂ hx hy, le_relateBound M₁ M₂, fun e => ⟨e, fun x hx t₁ t₂ h₁ h₂ => ?_⟩⟩
  have he_lt : e < x + 1 := Nat.lt_succ_of_le hx
  have h1le : M₁.stepLeBool e x t₁ = true := (M₁.stepLeBool_iff e x t₁).mpr ⟨t₁, le_rfl, h₁⟩
  have h2le : M₂.stepLeBool e x t₂ = true := (M₂.stepLeBool_iff e x t₂).mpr ⟨t₂, le_rfl, h₂⟩
  have ht2_eq : transferStep M₁ M₂ e x t₁ = t₂ := by
    simp [transferStep, h1le, h₂]
  have ht1_eq : transferStep M₂ M₁ e x t₂ = t₁ := by
    simp [transferStep, h2le, h₁]
  constructor
  · calc
      t₁ = transferStep M₂ M₁ e x t₂ := ht1_eq.symm
      _ ≤ max (transferStep M₁ M₂ e x t₂) (transferStep M₂ M₁ e x t₂) := le_max_right _ _
      _ ≤ maxBelow (fun p : ℕ × ℕ => fun k =>
            max (transferStep M₁ M₂ k p.1 p.2) (transferStep M₂ M₁ k p.1 p.2)) (x, t₂) (x + 1) :=
          le_maxBelow (fun p : ℕ × ℕ => fun k =>
            max (transferStep M₁ M₂ k p.1 p.2) (transferStep M₂ M₁ k p.1 p.2)) (x, t₂) he_lt
      _ ≤ relateRaw M₁ M₂ x t₂ := le_max_right _ _
      _ ≤ relateBound M₁ M₂ (x, t₂) :=
          le_maxBelow (fun y x' => relateRaw M₁ M₂ x' y) t₂ (Nat.lt_succ_self x)
  · calc
      t₂ = transferStep M₁ M₂ e x t₁ := ht2_eq.symm
      _ ≤ max (transferStep M₁ M₂ e x t₁) (transferStep M₂ M₁ e x t₁) := le_max_left _ _
      _ ≤ maxBelow (fun p : ℕ × ℕ => fun k =>
            max (transferStep M₁ M₂ k p.1 p.2) (transferStep M₂ M₁ k p.1 p.2)) (x, t₁) (x + 1) :=
          le_maxBelow (fun p : ℕ × ℕ => fun k =>
            max (transferStep M₁ M₂ k p.1 p.2) (transferStep M₂ M₁ k p.1 p.2)) (x, t₁) he_lt
      _ ≤ relateRaw M₁ M₂ x t₁ := le_max_right _ _
      _ ≤ relateBound M₁ M₂ (x, t₁) :=
          le_maxBelow (fun y x' => relateRaw M₁ M₂ x' y) t₁ (Nat.lt_succ_self x)

end RecursiveRelatedness

end PNP.Blum67
