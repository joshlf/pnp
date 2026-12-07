/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Computability.PartrecCode
import Mathlib.Computability.RE

/-!
# Blum Complexity Measures, Concrete Step-Count Instantiation, and Recursive Relatedness

This module develops the foundational recursion-theoretic and complexity-theoretic
infrastructure for the formalization of Edward M. McCreight and Albert R. Meyer,
*"Classes of computable functions defined by bounds on computation"*,
*Proceedings of the 1st Annual ACM Symposium on Theory of Computing (STOC '69)*,
pp. 79–88 (1969), `doi:10.1145/800169.805423`, building on Manuel Blum's axiomatic
complexity theory (1967).

## Main Contents

1. **Acceptable Gödel Numbering over `Nat.Partrec.Code`:**
   - Explicit natural-number indexing `phi : ℕ → ℕ →. ℕ` via `Denumerable.ofNat Nat.Partrec.Code`,
     proving `Partrec₂ phi`, the enumeration theorem (`exists_index`, `exists_index_total`),
     primitive-recursive `s-m-n` (`smn`, `smn_primrec₂`, `phi_smn`), Kleene's Recursion Theorem
     (`kleene_recursion_theorem`), the Uniform Recursion Theorem (`uniform_recursion_theorem`),
     and a constructive padding lemma (`padding_lemma`).
2. **Bounded Computable Combinators:**
   - `boundedAny`, `boundedAll`, and `boundedMax` with computability and specification lemmas,
     providing uniform primitive/general recursive building blocks for bounded quantification
     and maximization.
3. **Abstract Blum Complexity Measures (`BlumMeasure`):**
   - Formalization of Blum's two axioms:
     * **Axiom 1 (`dom_iff`):** `(phi e x).Dom ↔ (Φ.step e x).Dom`.
     * **Axiom 2 (`stepCheck_computable` / `step_eq_some_computablePred`):** The ternary relation
       `Φ.step e x = Part.some t` is computable (`ComputablePred`), together with an equivalence
       constructor `BlumMeasure.ofComputablePred`.
   - Computable step-bound predicate `stepLeCheck`, conditional evaluation helpers
     `evalIfStepLe` and `stepIfStepLe`, and partial recursiveness `step_partrec₂`.
4. **Concrete Verified Instantiation (`stepCountMeasure`):**
   - Constructs a concrete `BlumMeasure` directly from `Nat.Partrec.Code.evaln` without any
     axioms or stubs, proves its decidability is primitive recursive (`stepCountCheck_primrec`),
     and verifies exact step counts on primitive codes (`zero`, `succ`, `left`, `right`).
5. **Complexity Classes, `g`-Honesty, Diagonalization, and Recursive Relatedness:**
   - Almost-everywhere quantifier `AE`, complexity classes `ComplexityClass Φ t`, and `g`-honest
     functions `IsGHonest Φ g t`, with monotonicity (`complexityClass_mono`) and congruence
     (`complexityClass_ae_congr`).
   - Blum Diagonalization (`blum_diagonalization`): every single-bound class `ComplexityClass Φ t`
     for total computable `t` omits a total computable function.
   - Blum's Recursive Relatedness Theorem (`blum_recursive_relatedness`): any two abstract Blum
     measures `Φ₁, Φ₂` are mutually bounded almost everywhere by a single computable monotone
     function `r : ℕ × ℕ → ℕ`.
-/

namespace PNP.MM69BlumMeasureAndHonestyCore

open Nat.Partrec (Code)

/-! ## Section 1: Bounded Computable Combinators -/

/-- Bounded existential search over `0, 1, ..., n - 1` for a boolean predicate `p a`. -/
def boundedAny {α : Type*} (p : α → ℕ → Bool) (a : α) : ℕ → Bool
  | 0 => false
  | n + 1 => boundedAny p a n || p a n

/-- Specification of `boundedAny`: it returns `true` iff some `k < n` satisfies `p a k = true`. -/
theorem boundedAny_eq_true {α : Type*} (p : α → ℕ → Bool) (a : α) (n : ℕ) :
    boundedAny p a n = true ↔ ∃ k < n, p a k = true := by
  induction n with
  | zero => simp [boundedAny]
  | succ n ih =>
    simp only [boundedAny, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨k, hk, hp⟩ | hp)
      · exact ⟨k, Nat.lt_succ_of_lt hk, hp⟩
      · exact ⟨n, Nat.lt_succ_self n, hp⟩
    · rintro ⟨k, hk, hp⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact Or.inl ⟨k, hlt, hp⟩
      · exact Or.inr hp

/-- Specification of `boundedAny` returning `false`. -/
theorem boundedAny_eq_false {α : Type*} (p : α → ℕ → Bool) (a : α) (n : ℕ) :
    boundedAny p a n = false ↔ ∀ k < n, p a k = false := by
  rw [← Bool.not_eq_true, boundedAny_eq_true]
  push Not
  constructor
  · intro h k hk
    cases hb : p a k with
    | false => rfl
    | true => exact False.elim (h k hk hb)
  · intro h k hk
    rw [h k hk]
    decide

/-- Computability of `boundedAny` whenever the underlying predicate is computable. -/
theorem computable_boundedAny {α : Type*} [Primcodable α] {p : α → ℕ → Bool}
    (hp : Computable₂ p) : Computable₂ (boundedAny p) := by
  have hstep : Computable₂ (fun x : α × ℕ => fun r : ℕ × Bool => r.2 || p x.1 r.1) := by
    have h1 : Computable (fun q : (α × ℕ) × (ℕ × Bool) => q.2.2) :=
      Computable.snd.comp Computable.snd
    have h2 : Computable (fun q : (α × ℕ) × (ℕ × Bool) => p q.1.1 q.2.1) :=
      hp.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)
    exact (Primrec.dom_bool₂ (· || ·)).to_comp.comp h1 h2
  have hrec := Computable.nat_rec Computable.snd (Computable.const false) hstep
  refine hrec.of_eq fun ⟨a, n⟩ => ?_
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· || p a n) ih

/-- Primitive recursiveness of `boundedAny` whenever the underlying predicate is primitive recursive. -/
theorem primrec_boundedAny {α : Type*} [Primcodable α] {p : α → ℕ → Bool}
    (hp : Primrec₂ p) : Primrec₂ (boundedAny p) := by
  have hstep : Primrec₂ (fun x : α × ℕ => fun r : ℕ × Bool => r.2 || p x.1 r.1) := by
    have h1 : Primrec (fun q : (α × ℕ) × (ℕ × Bool) => q.2.2) :=
      Primrec.snd.comp Primrec.snd
    have h2 : Primrec (fun q : (α × ℕ) × (ℕ × Bool) => p q.1.1 q.2.1) :=
      hp.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
    exact (Primrec.dom_bool₂ (· || ·)).comp h1 h2
  have hrec := Primrec.nat_rec' Primrec.snd (Primrec.const false) hstep
  refine hrec.of_eq fun ⟨a, n⟩ => ?_
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· || p a n) ih

/-- Bounded universal check over `0, 1, ..., n - 1` for a boolean predicate `p a`. -/
def boundedAll {α : Type*} (p : α → ℕ → Bool) (a : α) (n : ℕ) : Bool :=
  !boundedAny (fun x k => !p x k) a n

/-- Specification of `boundedAll`: it returns `true` iff every `k < n` satisfies `p a k = true`. -/
theorem boundedAll_eq_true {α : Type*} (p : α → ℕ → Bool) (a : α) (n : ℕ) :
    boundedAll p a n = true ↔ ∀ k < n, p a k = true := by
  simp only [boundedAll, Bool.not_eq_true', boundedAny_eq_false, Bool.not_eq_false']

/-- Computability of `boundedAll` whenever the underlying predicate is computable. -/
theorem computable_boundedAll {α : Type*} [Primcodable α] {p : α → ℕ → Bool}
    (hp : Computable₂ p) : Computable₂ (boundedAll p) := by
  have hnot : Computable₂ (fun x k => !p x k) :=
    (Primrec.dom_bool (!·)).to_comp.comp hp
  exact (Primrec.dom_bool (!·)).to_comp.comp (computable_boundedAny hnot)

/-- Bounded maximum of `f a 0, f a 1, ..., f a (n - 1)` (returning `0` when `n = 0`). -/
def boundedMax {α : Type*} (f : α → ℕ → ℕ) (a : α) : ℕ → ℕ
  | 0 => 0
  | n + 1 => max (boundedMax f a n) (f a n)

/-- Every value `f a k` for `k < n` is bounded above by `boundedMax f a n`. -/
theorem le_boundedMax {α : Type*} (f : α → ℕ → ℕ) (a : α) {k n : ℕ} (hk : k < n) :
    f a k ≤ boundedMax f a n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ n ih =>
    simp only [boundedMax]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact le_trans (ih hlt) (le_max_left _ _)
    · exact le_max_right _ _

/-- Upper-bound characterization of `boundedMax`. -/
theorem boundedMax_le_iff {α : Type*} (f : α → ℕ → ℕ) (a : α) (n M : ℕ) :
    boundedMax f a n ≤ M ↔ ∀ k < n, f a k ≤ M := by
  induction n with
  | zero => simp [boundedMax]
  | succ n ih =>
    simp only [boundedMax, max_le_iff, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact h1 k hlt
      · exact h2
    · intro h
      exact ⟨fun k hk => h k (Nat.lt_succ_of_lt hk), h n (Nat.lt_succ_self n)⟩

/-- Monotonicity of `boundedMax` in the bound `n`. -/
theorem boundedMax_mono_bound {α : Type*} (f : α → ℕ → ℕ) (a : α) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    boundedMax f a n₁ ≤ boundedMax f a n₂ := by
  rw [boundedMax_le_iff]
  intro k hk
  exact le_boundedMax f a (lt_of_lt_of_le hk h)

/-- Pointwise monotonicity of `boundedMax` in the function `f`. -/
theorem boundedMax_mono_fun {α : Type*} {f g : α → ℕ → ℕ} {a b : α} (n : ℕ)
    (h : ∀ k < n, f a k ≤ g b k) : boundedMax f a n ≤ boundedMax g b n := by
  rw [boundedMax_le_iff]
  intro k hk
  exact le_trans (h k hk) (le_boundedMax g b hk)

/-- Computability of `max : ℕ × ℕ → ℕ`. -/
theorem computable_max : Computable₂ (max : ℕ → ℕ → ℕ) :=
  Primrec.nat_max.to_comp

/-- Computability of `boundedMax` whenever the underlying function is computable. -/
theorem computable_boundedMax {α : Type*} [Primcodable α] {f : α → ℕ → ℕ}
    (hf : Computable₂ f) : Computable₂ (boundedMax f) := by
  have hstep : Computable₂ (fun x : α × ℕ => fun r : ℕ × ℕ => max r.2 (f x.1 r.1)) :=
    Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
  have hrec := Computable.nat_rec Computable.snd (Computable.const 0) hstep
  refine hrec.of_eq fun ⟨a, n⟩ => ?_
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun m => max m (f a n)) ih

/-! ## Section 2: Acceptable Gödel Numbering over `Nat.Partrec.Code` -/

/-- Decodes a natural-number program index into a `Nat.Partrec.Code`. -/
def codeOf (e : ℕ) : Code :=
  Denumerable.ofNat Code e

/-- Encodes a `Nat.Partrec.Code` as its canonical natural-number program index. -/
def idxOf (c : Code) : ℕ :=
  Encodable.encode c

/-- Round-trip identity `codeOf (idxOf c) = c`. -/
@[simp] theorem codeOf_idxOf (c : Code) : codeOf (idxOf c) = c := by
  simp [codeOf, idxOf]

/-- Round-trip identity `idxOf (codeOf e) = e`. -/
@[simp] theorem idxOf_codeOf (e : ℕ) : idxOf (codeOf e) = e := by
  simp [codeOf, idxOf]

/-- `codeOf` is primitive recursive. -/
theorem codeOf_primrec : Primrec codeOf :=
  Primrec.ofNat Code

/-- `idxOf` is primitive recursive. -/
theorem idxOf_primrec : Primrec idxOf :=
  Primrec.encode

/-- Universal partial recursive enumeration `φ_e(x)` backed by `Nat.Partrec.Code.eval`. -/
def phi (e x : ℕ) : Part ℕ :=
  (codeOf e).eval x

/-- The universal evaluator `phi` is partial recursive in `(e, x)`. -/
theorem phi_partrec₂ : Partrec₂ phi :=
  Code.eval_part.comp (codeOf_primrec.to_comp.comp Computable.fst) Computable.snd

/-- Enumeration theorem: every partial recursive function `ℕ →. ℕ` has a program index. -/
theorem exists_index {f : ℕ →. ℕ} (hf : Partrec f) : ∃ e : ℕ, phi e = f := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf)
  exact ⟨idxOf c, by funext x; simp [phi, hc]⟩

/-- Total enumeration theorem: every computable function `ℕ → ℕ` has a program index. -/
theorem exists_index_total {f : ℕ → ℕ} (hf : Computable f) :
    ∃ e : ℕ, ∀ x, phi e x = Part.some (f x) := by
  obtain ⟨e, he⟩ := exists_index (f := fun x => Part.some (f x)) hf
  exact ⟨e, fun x => congrFun he x⟩

/-- Explicit primitive-recursive `s-m-n` specialization function on program indices. -/
def smn (e a : ℕ) : ℕ :=
  idxOf (Code.curry (codeOf e) a)

/-- `smn` is primitive recursive in `(e, a)`. -/
theorem smn_primrec₂ : Primrec₂ smn :=
  idxOf_primrec.comp (Code.primrec₂_curry.comp (codeOf_primrec.comp Primrec.fst) Primrec.snd)

/-- Soundness of `smn`: specializing `e` at `a` computes `x ↦ phi e (Nat.pair a x)`. -/
theorem phi_smn (e a b : ℕ) : phi (smn e a) b = phi e (Nat.pair a b) := by
  simp [phi, smn, Code.eval_curry]

/-- Kleene's Second Recursion Theorem on natural-number program indices. -/
theorem kleene_recursion_theorem {f : ℕ → ℕ →. ℕ} (hf : Partrec₂ f) :
    ∃ e : ℕ, phi e = f e := by
  have hf' : Partrec₂ (fun c : Code => fun x : ℕ => f (idxOf c) x) :=
    hf.comp (idxOf_primrec.to_comp.comp Computable.fst) Computable.snd
  obtain ⟨c, hc⟩ := Code.fixed_point₂ hf'
  exact ⟨idxOf c, by funext x; simpa [phi] using congrFun hc x⟩

/-- Uniform (parameterized) Recursion Theorem: there exists a primitive-recursive family of
indices `c : ℕ → ℕ` such that `phi (c e) x = F (c e) e x` for all `e` and `x`. -/
theorem uniform_recursion_theorem {F : ℕ → ℕ → ℕ →. ℕ}
    (hF : Partrec (fun p : (ℕ × ℕ) × ℕ => F p.1.1 p.1.2 p.2)) :
    ∃ c : ℕ → ℕ, Primrec c ∧ ∀ e x, phi (c e) x = F (c e) e x := by
  let G : Code → ℕ →. ℕ := fun d p =>
    F (idxOf (Code.curry d p.unpair.1)) p.unpair.1 p.unpair.2
  have hG : Partrec₂ G := by
    have hp1 : Primrec (fun q : Code × ℕ => q.2.unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
    have hp2 : Primrec (fun q : Code × ℕ => q.2.unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
    have h1 : Computable (fun q : Code × ℕ => idxOf (Code.curry q.1 q.2.unpair.1)) :=
      (idxOf_primrec.comp (Code.primrec₂_curry.comp Primrec.fst hp1)).to_comp
    exact hF.comp ((h1.pair hp1.to_comp).pair hp2.to_comp)
  obtain ⟨d₀, hd₀⟩ := Code.fixed_point₂ hG
  refine ⟨fun e => idxOf (Code.curry d₀ e),
    idxOf_primrec.comp (Code.primrec₂_curry.comp (Primrec.const d₀) Primrec.id), ?_⟩
  intro e x
  have hstep := congrFun hd₀ (Nat.pair e x)
  simpa [phi, G, Code.eval_curry] using hstep

/-- Wraps a `Nat.Partrec.Code` `k` times in semantically redundant `comp left (pair · zero)` layers
to produce arbitrarily large equivalent indices. -/
def padCode : ℕ → Code → Code
  | 0, c => c
  | k + 1, c => Code.comp Code.left (Code.pair (padCode k c) Code.zero)

/-- `padCode` preserves exact partial-function semantics. -/
theorem eval_padCode (k : ℕ) (c : Code) : (padCode k c).eval = c.eval := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    ext y
    simp only [padCode, Code.eval, ih, Seq.seq, pure, PFun.pure]
    change (y ∈ Part.bind (Part.bind (c.eval x) fun z => Part.map (Nat.pair z) (Part.some 0))
      fun n => Part.some n.unpair.1) ↔ y ∈ c.eval x
    simp [Part.mem_bind_iff]

/-- Each padding layer strictly increases the Gödel index. -/
theorem idxOf_padCode_ge (k : ℕ) (c : Code) : k ≤ idxOf (padCode k c) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h1 : idxOf (padCode k c) < idxOf (Code.pair (padCode k c) Code.zero) :=
      (Code.encode_lt_pair (padCode k c) Code.zero).1
    have h2 : idxOf (Code.pair (padCode k c) Code.zero) <
        idxOf (Code.comp Code.left (Code.pair (padCode k c) Code.zero)) :=
      (Code.encode_lt_comp Code.left (Code.pair (padCode k c) Code.zero)).2
    have hlt : idxOf (padCode k c) < idxOf (padCode (k + 1) c) := lt_trans h1 h2
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt)

/-- Constructive Padding Lemma: every program index `e` has an equivalent index `e' ≥ N`. -/
theorem padding_lemma (e N : ℕ) : ∃ e' ≥ N, phi e' = phi e := by
  refine ⟨idxOf (padCode N (codeOf e)), idxOf_padCode_ge N (codeOf e), ?_⟩
  funext x
  simp [phi, eval_padCode]

/-! ## Section 3: Almost-Everywhere Quantifier and Total Computation -/

/-- `Computes e f` states that program index `e` computes the total function `f : ℕ → ℕ`. -/
def Computes (e : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ x, phi e x = Part.some (f x)

/-- Any function computed by a program index is computable. -/
theorem computes_imp_computable {e : ℕ} {f : ℕ → ℕ} (h : Computes e f) : Computable f := by
  have h1 : Partrec (phi e) := phi_partrec₂.comp (Computable.const e) Computable.id
  exact h1.of_eq fun x => h x

/-- `AE P` ("almost everywhere") holds iff `P x` holds for all sufficiently large `x`. -/
def AE (P : ℕ → Prop) : Prop :=
  ∃ x₀ : ℕ, ∀ x ≥ x₀, P x

/-- A universally valid property holds almost everywhere. -/
theorem AE.of_forall {P : ℕ → Prop} (h : ∀ x, P x) : AE P :=
  ⟨0, fun x _ => h x⟩

/-- Monotonicity of `AE` under pointwise implication. -/
theorem AE.mono {P Q : ℕ → Prop} (hP : AE P) (himp : ∀ x, P x → Q x) : AE Q := by
  obtain ⟨x₀, hx₀⟩ := hP
  exact ⟨x₀, fun x hx => himp x (hx₀ x hx)⟩

/-- `AE` is closed under binary conjunction. -/
theorem AE.and {P Q : ℕ → Prop} (hP : AE P) (hQ : AE Q) : AE (fun x => P x ∧ Q x) := by
  obtain ⟨x₁, hx₁⟩ := hP
  obtain ⟨x₂, hx₂⟩ := hQ
  exact ⟨max x₁ x₂, fun x hx =>
    ⟨hx₁ x (le_trans (le_max_left _ _) hx), hx₂ x (le_trans (le_max_right _ _) hx)⟩⟩

/-- Negation of `AE P`: `P` fails infinitely often. -/
theorem not_AE_iff {P : ℕ → Prop} : ¬ AE P ↔ ∀ x₀, ∃ x ≥ x₀, ¬ P x := by
  simp [AE]

/-! ## Section 4: Abstract Blum Complexity Measures -/

/-- An abstract **Blum Complexity Measure** over the universal enumeration `phi`.

Blum's two axioms (1967) are encoded directly:
1. `dom_iff`: `(phi e x).Dom ↔ (step e x).Dom` — a program has a defined step cost iff it halts.
2. `stepCheck` + `stepCheck_computable` + `stepCheck_iff`: the ternary predicate
   `step e x = Part.some t` is decidable by a computable boolean checker (equivalently
   `ComputablePred`, see `BlumMeasure.ofComputablePred`). -/
structure BlumMeasure where
  -- Partial step-cost function `Φ_e(x)`.
  step : ℕ → ℕ →. ℕ
  -- Blum Axiom 1: halting domain coincides with cost-defined domain.
  dom_iff : ∀ e x, (phi e x).Dom ↔ (step e x).Dom
  -- Computable boolean decider for the ternary graph `Φ_e(x) = t`.
  stepCheck : ℕ → ℕ → ℕ → Bool
  -- Computability of `stepCheck`.
  stepCheck_computable : Computable (fun p : (ℕ × ℕ) × ℕ => stepCheck p.1.1 p.1.2 p.2)
  -- Blum Axiom 2: `stepCheck e x t = true` iff `Φ_e(x) = t`.
  stepCheck_iff : ∀ e x t, stepCheck e x t = true ↔ step e x = Part.some t

namespace BlumMeasure

/-- Equivalent membership characterization of `stepCheck`. -/
theorem stepCheck_iff_mem (Φ : BlumMeasure) (e x t : ℕ) :
    Φ.stepCheck e x t = true ↔ t ∈ Φ.step e x := by
  rw [Φ.stepCheck_iff, Part.eq_some_iff]

/-- Blum Axiom 2 stated directly as Mathlib's `ComputablePred` on `Φ.step e x = Part.some t`. -/
theorem step_eq_some_computablePred (Φ : BlumMeasure) :
    ComputablePred (fun p : (ℕ × ℕ) × ℕ => Φ.step p.1.1 p.1.2 = Part.some p.2) := by
  have hdec : ComputablePred (fun p : (ℕ × ℕ) × ℕ => Φ.stepCheck p.1.1 p.1.2 p.2 = true) :=
    Computable.computablePred (Φ.stepCheck_computable.of_eq fun p => by
      cases Φ.stepCheck p.1.1 p.1.2 p.2 <;> rfl)
  exact hdec.of_eq fun p => Φ.stepCheck_iff p.1.1 p.1.2 p.2

/-- Blum Axiom 2 stated as `ComputablePred` on membership `t ∈ Φ.step e x`. -/
theorem step_mem_computablePred (Φ : BlumMeasure) :
    ComputablePred (fun p : (ℕ × ℕ) × ℕ => p.2 ∈ Φ.step p.1.1 p.1.2) :=
  Φ.step_eq_some_computablePred.of_eq fun _ => Part.eq_some_iff

/-- Constructs a `BlumMeasure` from Blum Axiom 1 and a `ComputablePred` witness for Axiom 2. -/
noncomputable def ofComputablePred (step : ℕ → ℕ →. ℕ)
    (hdom : ∀ e x, (phi e x).Dom ↔ (step e x).Dom)
    (hpred : ComputablePred (fun p : (ℕ × ℕ) × ℕ => step p.1.1 p.1.2 = Part.some p.2)) :
    BlumMeasure := by
  classical
  refine
    { step := step
      dom_iff := hdom
      stepCheck := fun e x t => decide (step e x = Part.some t)
      stepCheck_computable := hpred.decide
      stepCheck_iff := fun e x t => decide_eq_true_iff }

/-- The step-cost function `Φ.step` is itself partial recursive in `(e, x)`. -/
theorem step_partrec₂ (Φ : BlumMeasure) : Partrec₂ Φ.step := by
  have hr : Partrec (fun p : ℕ × ℕ =>
      Nat.rfind (fun t => Part.some (Φ.stepCheck p.1 p.2 t))) :=
    Partrec.rfind Φ.stepCheck_computable
  refine hr.of_eq fun ⟨e, x⟩ => Part.ext fun t => ?_
  have hrf : t ∈ Nat.rfind (fun t' : ℕ => (Part.some (Φ.stepCheck e x t') : Part Bool)) ↔
      true ∈ Part.some (Φ.stepCheck e x t) ∧
      ∀ {m}, m < t → false ∈ Part.some (Φ.stepCheck e x m) :=
    Nat.mem_rfind
  rw [show (t ∈ Nat.rfind fun t' => Part.some (Φ.stepCheck e x t')) ↔ _ from hrf]
  constructor
  · rintro ⟨ht, _⟩
    exact (Φ.stepCheck_iff_mem e x t).mp (Part.mem_some_iff.mp ht).symm
  · intro hmem
    refine ⟨Part.mem_some_iff.mpr ((Φ.stepCheck_iff_mem e x t).mpr hmem).symm, fun {m} hlt => ?_⟩
    rw [Part.mem_some_iff]
    cases hb : Φ.stepCheck e x m with
    | false => rfl
    | true =>
      have hm : m ∈ Φ.step e x := (Φ.stepCheck_iff_mem e x m).mp hb
      exact False.elim (Nat.ne_of_lt hlt (Part.mem_unique hm hmem))

/-- `Φ.stepLe e x b` asserts that program `e` halts on `x` with Blum cost at most `b`. -/
def stepLe (Φ : BlumMeasure) (e x b : ℕ) : Prop :=
  ∃ t ≤ b, t ∈ Φ.step e x

/-- Computable boolean decider for `Φ.stepLe e x b`. -/
def stepLeCheck (Φ : BlumMeasure) (e x b : ℕ) : Bool :=
  boundedAny (fun p : ℕ × ℕ => fun t => Φ.stepCheck p.1 p.2 t) (e, x) (b + 1)

/-- Correctness of `stepLeCheck`. -/
theorem stepLeCheck_iff (Φ : BlumMeasure) (e x b : ℕ) :
    Φ.stepLeCheck e x b = true ↔ Φ.stepLe e x b := by
  simp only [stepLeCheck, boundedAny_eq_true, stepLe, Nat.lt_succ_iff, Φ.stepCheck_iff_mem]

/-- Computability of `stepLeCheck` in `((e, x), b)`. -/
theorem stepLeCheck_computable (Φ : BlumMeasure) :
    Computable (fun p : (ℕ × ℕ) × ℕ => Φ.stepLeCheck p.1.1 p.1.2 p.2) := by
  have hany : Computable₂ (boundedAny (fun p : ℕ × ℕ => fun t => Φ.stepCheck p.1 p.2 t)) :=
    computable_boundedAny Φ.stepCheck_computable
  exact hany.comp Computable.fst (Primrec.succ.to_comp.comp Computable.snd)

/-- Monotonicity of `stepLe` in the resource bound `b`. -/
theorem stepLe_mono (Φ : BlumMeasure) {e x b₁ b₂ : ℕ} (h : Φ.stepLe e x b₁) (hle : b₁ ≤ b₂) :
    Φ.stepLe e x b₂ := by
  obtain ⟨t, ht, hmem⟩ := h
  exact ⟨t, le_trans ht hle, hmem⟩

/-- `stepLe` implies the cost `Φ.step e x` is defined. -/
theorem stepLe_dom_step (Φ : BlumMeasure) {e x b : ℕ} (h : Φ.stepLe e x b) :
    (Φ.step e x).Dom := by
  obtain ⟨t, _, hmem⟩ := h
  exact Part.dom_iff_mem.mpr ⟨t, hmem⟩

/-- `stepLe` implies `phi e x` halts (by Blum Axiom 1). -/
theorem stepLe_dom_phi (Φ : BlumMeasure) {e x b : ℕ} (h : Φ.stepLe e x b) :
    (phi e x).Dom :=
  (Φ.dom_iff e x).mpr (Φ.stepLe_dom_step h)

/-- Direct introduction of `stepLe` from a step-cost membership witness. -/
theorem stepLe_of_mem (Φ : BlumMeasure) {e x t b : ℕ} (hmem : t ∈ Φ.step e x) (hle : t ≤ b) :
    Φ.stepLe e x b :=
  ⟨t, hle, hmem⟩

/-- Total function returning the unique output of `phi e x` whenever `Φ.stepLe e x b` holds,
and `0` otherwise. -/
noncomputable def evalIfStepLe (Φ : BlumMeasure) (e x b : ℕ) : ℕ :=
  if h : Φ.stepLeCheck e x b = true then
    (phi e x).get (Φ.stepLe_dom_phi ((Φ.stepLeCheck_iff e x b).mp h))
  else
    0

/-- `evalIfStepLe` agrees with `phi e x` whenever `Φ.stepLe e x b` holds. -/
theorem evalIfStepLe_eq_of_stepLe (Φ : BlumMeasure) {e x b y : ℕ}
    (hle : Φ.stepLe e x b) (hy : phi e x = Part.some y) :
    Φ.evalIfStepLe e x b = y := by
  have hc : Φ.stepLeCheck e x b = true := (Φ.stepLeCheck_iff e x b).mpr hle
  simp only [evalIfStepLe, hc, ↓reduceDIte]
  exact Part.get_eq_of_mem (by rw [hy]; exact Part.mem_some y) _

/-- `evalIfStepLe` returns `0` whenever `¬ Φ.stepLe e x b`. -/
theorem evalIfStepLe_eq_zero_of_not_stepLe (Φ : BlumMeasure) {e x b : ℕ}
    (hnot : ¬ Φ.stepLe e x b) : Φ.evalIfStepLe e x b = 0 := by
  have hc : Φ.stepLeCheck e x b ≠ true := fun h => hnot ((Φ.stepLeCheck_iff e x b).mp h)
  simp [evalIfStepLe, hc]

/-- `evalIfStepLe` is a total computable function of `((e, x), b)`. -/
theorem evalIfStepLe_computable (Φ : BlumMeasure) :
    Computable (fun p : (ℕ × ℕ) × ℕ => Φ.evalIfStepLe p.1.1 p.1.2 p.2) := by
  have hpart : Partrec (fun p : (ℕ × ℕ) × ℕ =>
      if Φ.stepLeCheck p.1.1 p.1.2 p.2 then phi p.1.1 p.1.2 else Part.some 0) := by
    have hcond := Partrec.cond Φ.stepLeCheck_computable
      (phi_partrec₂.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst))
      (Computable.const 0)
    exact hcond.of_eq fun p => by
      cases Φ.stepLeCheck p.1.1 p.1.2 p.2 <;> simp
  refine hpart.of_eq_tot fun ⟨⟨e, x⟩, b⟩ => ?_
  by_cases hc : Φ.stepLeCheck e x b = true
  · simp only [hc, ↓reduceIte, evalIfStepLe, ↓reduceDIte]
    exact Part.get_mem _
  · have hbf : Φ.stepLeCheck e x b = false := Bool.eq_false_iff.mpr hc
    simp [hbf, evalIfStepLe]

/-- Total function returning the unique cost `Φ₂.step e x` whenever `Φ₁.stepLe e x b` holds,
and `0` otherwise. -/
noncomputable def stepIfStepLe (Φ₁ Φ₂ : BlumMeasure) (e x b : ℕ) : ℕ :=
  if h : Φ₁.stepLeCheck e x b = true then
    (Φ₂.step e x).get ((Φ₂.dom_iff e x).mp (Φ₁.stepLe_dom_phi ((Φ₁.stepLeCheck_iff e x b).mp h)))
  else
    0

/-- `stepIfStepLe` agrees with `Φ₂.step e x` whenever `Φ₁.stepLe e x b` holds. -/
theorem stepIfStepLe_eq_of_stepLe (Φ₁ Φ₂ : BlumMeasure) {e x b t₂ : ℕ}
    (hle : Φ₁.stepLe e x b) (ht₂ : t₂ ∈ Φ₂.step e x) :
    stepIfStepLe Φ₁ Φ₂ e x b = t₂ := by
  have hc : Φ₁.stepLeCheck e x b = true := (Φ₁.stepLeCheck_iff e x b).mpr hle
  simp only [stepIfStepLe, hc, ↓reduceDIte]
  exact Part.get_eq_of_mem ht₂ _

/-- `stepIfStepLe` is a total computable function of `((e, x), b)`. -/
theorem stepIfStepLe_computable (Φ₁ Φ₂ : BlumMeasure) :
    Computable (fun p : (ℕ × ℕ) × ℕ => stepIfStepLe Φ₁ Φ₂ p.1.1 p.1.2 p.2) := by
  have hpart : Partrec (fun p : (ℕ × ℕ) × ℕ =>
      if Φ₁.stepLeCheck p.1.1 p.1.2 p.2 then Φ₂.step p.1.1 p.1.2 else Part.some 0) := by
    have hcond := Partrec.cond Φ₁.stepLeCheck_computable
      (Φ₂.step_partrec₂.comp (Computable.fst.comp Computable.fst)
        (Computable.snd.comp Computable.fst))
      (Computable.const 0)
    exact hcond.of_eq fun p => by
      cases Φ₁.stepLeCheck p.1.1 p.1.2 p.2 <;> simp
  refine hpart.of_eq_tot fun ⟨⟨e, x⟩, b⟩ => ?_
  by_cases hc : Φ₁.stepLeCheck e x b = true
  · simp only [hc, ↓reduceIte, stepIfStepLe, ↓reduceDIte]
    exact Part.get_mem _
  · have hbf : Φ₁.stepLeCheck e x b = false := Bool.eq_false_iff.mpr hc
    simp [hbf, stepIfStepLe]

/-- `stepIfStepLe` returns `0` whenever `¬ Φ₁.stepLe e x b`. -/
theorem stepIfStepLe_eq_zero_of_not_stepLe (Φ₁ Φ₂ : BlumMeasure) {e x b : ℕ}
    (hnot : ¬ Φ₁.stepLe e x b) : stepIfStepLe Φ₁ Φ₂ e x b = 0 := by
  have hc : Φ₁.stepLeCheck e x b ≠ true := fun h => hnot ((Φ₁.stepLeCheck_iff e x b).mp h)
  simp [stepIfStepLe, hc]

attribute [irreducible] evalIfStepLe stepIfStepLe

end BlumMeasure

/-! ## Section 5: Concrete Verified Instantiation `stepCountMeasure` -/

/-- Exact step-count predicate for `Nat.Partrec.Code.evaln`: returns `true` iff `k` is the
least fuel parameter at which `Code.evaln k (codeOf e) x` succeeds. -/
def stepCountCheck (e x k : ℕ) : Bool :=
  (Code.evaln k (codeOf e) x).isSome &&
    match k with
    | 0 => true
    | k' + 1 => (Code.evaln k' (codeOf e) x).isNone

/-- Helper characterization: `evaln k c x` is `some` iff some `y` belongs to it. -/
theorem evaln_isSome_iff (k : ℕ) (c : Code) (x : ℕ) :
    (Code.evaln k c x).isSome = true ↔ ∃ y, y ∈ Code.evaln k c x := by
  cases h : Code.evaln k c x with
  | none => simp
  | some y => simp

/-- Monotonicity of `(Code.evaln k c x).isSome` in `k`. -/
theorem evaln_isSome_mono {k₁ k₂ : ℕ} {c : Code} {x : ℕ} (hle : k₁ ≤ k₂)
    (h : (Code.evaln k₁ c x).isSome = true) : (Code.evaln k₂ c x).isSome = true := by
  rw [evaln_isSome_iff] at h ⊢
  obtain ⟨y, hy⟩ := h
  exact ⟨y, Code.evaln_mono hle hy⟩

/-- `stepCountCheck e x k = true` characterizes `k` as the least halting fuel for `(codeOf e, x)`. -/
theorem stepCountCheck_iff_min (e x k : ℕ) :
    stepCountCheck e x k = true ↔
      (Code.evaln k (codeOf e) x).isSome = true ∧
      ∀ m < k, (Code.evaln m (codeOf e) x).isSome = false := by
  constructor
  · intro h
    cases k with
    | zero =>
      simp [stepCountCheck, Code.evaln] at h
    | succ k' =>
      simp only [stepCountCheck, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
      refine ⟨h.1, fun m hm => ?_⟩
      cases hval : Code.evaln m (codeOf e) x with
      | none => rfl
      | some y =>
        have hle : m ≤ k' := Nat.lt_succ_iff.mp hm
        have hsome : (Code.evaln k' (codeOf e) x).isSome = true :=
          evaln_isSome_mono hle (by simp [hval])
        simp [h.2] at hsome
  · rintro ⟨hk, hmin⟩
    cases k with
    | zero => simp [Code.evaln] at hk
    | succ k' =>
      simp only [stepCountCheck, Bool.and_eq_true, hk, true_and]
      have hf := hmin k' (Nat.lt_succ_self k')
      cases hval : Code.evaln k' (codeOf e) x with
      | none => rfl
      | some y => simp [hval] at hf

/-- `stepCountCheck` is primitive recursive (and therefore computable). -/
theorem stepCountCheck_primrec :
    Primrec (fun p : (ℕ × ℕ) × ℕ => stepCountCheck p.1.1 p.1.2 p.2) := by
  have hevaln : Primrec (fun p : (ℕ × ℕ) × ℕ => Code.evaln p.2 (codeOf p.1.1) p.1.2) :=
    Code.primrec_evaln.comp ((Primrec.snd.pair (codeOf_primrec.comp
      (Primrec.fst.comp Primrec.fst))).pair (Primrec.snd.comp Primrec.fst))
  have hisSome : Primrec (fun o : Option ℕ => o.isSome) :=
    (Primrec.option_casesOn Primrec.id (Primrec.const false) (Primrec.const true).to₂).of_eq
      fun o => by cases o <;> rfl
  have hisNone : Primrec (fun o : Option ℕ => o.isNone) :=
    (Primrec.option_casesOn Primrec.id (Primrec.const true) (Primrec.const false).to₂).of_eq
      fun o => by cases o <;> rfl
  have h1 : Primrec (fun p : (ℕ × ℕ) × ℕ => (Code.evaln p.2 (codeOf p.1.1) p.1.2).isSome) :=
    hisSome.comp hevaln
  have hpred : Primrec (fun p : (ℕ × ℕ) × ℕ =>
      match p.2 with
      | 0 => true
      | k' + 1 => (Code.evaln k' (codeOf p.1.1) p.1.2).isNone) := by
    have hevalnPrev : Primrec (fun p : (ℕ × ℕ) × ℕ =>
        (Code.evaln (Nat.pred p.2) (codeOf p.1.1) p.1.2).isNone) :=
      hisNone.comp (Code.primrec_evaln.comp (((Primrec.pred.comp Primrec.snd).pair
        (codeOf_primrec.comp (Primrec.fst.comp Primrec.fst))).pair
        (Primrec.snd.comp Primrec.fst)))
    have hisZero : Primrec (fun p : (ℕ × ℕ) × ℕ => p.2 == 0) :=
      Primrec.beq.comp Primrec.snd (Primrec.const 0)
    exact (Primrec.cond hisZero (Primrec.const true) hevalnPrev).of_eq fun ⟨⟨e, x⟩, k⟩ => by
      cases k <;> simp
  exact ((Primrec.dom_bool₂ (· && ·)).comp h1 hpred).of_eq fun ⟨⟨e, x⟩, k⟩ => rfl

/-- Concrete partial step-count function `stepCount e x`: the least `k` for which
`Code.evaln k (codeOf e) x` terminates. -/
def stepCount (e x : ℕ) : Part ℕ :=
  Nat.rfind (fun k => Part.some (Code.evaln k (codeOf e) x).isSome)

/-- `stepCountCheck e x k = true` iff `stepCount e x = Part.some k`. -/
theorem stepCountCheck_iff_eq_some (e x k : ℕ) :
    stepCountCheck e x k = true ↔ stepCount e x = Part.some k := by
  rw [stepCountCheck_iff_min, Part.eq_some_iff]
  have hrf : k ∈ Nat.rfind (fun k' : ℕ => (Part.some (Code.evaln k' (codeOf e) x).isSome : Part Bool)) ↔
      true ∈ Part.some (Code.evaln k (codeOf e) x).isSome ∧
      ∀ {m}, m < k → false ∈ Part.some (Code.evaln m (codeOf e) x).isSome :=
    Nat.mem_rfind
  rw [show (k ∈ stepCount e x) ↔ _ from hrf]
  simp only [Part.mem_some_iff, eq_comm]

/-- Concrete verified Blum complexity measure backed unconditionally by `Nat.Partrec.Code.evaln`. -/
def stepCountMeasure : BlumMeasure where
  step := stepCount
  dom_iff := fun e x => by
    constructor
    · intro hdom
      obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
      obtain ⟨k, hk⟩ := Code.evaln_complete.mp hy
      have hex : ∃ m, (Code.evaln m (codeOf e) x).isSome = true :=
        ⟨k, (evaln_isSome_iff k (codeOf e) x).mpr ⟨y, hk⟩⟩
      classical
      let k₀ := Nat.find hex
      have hk₀ : (Code.evaln k₀ (codeOf e) x).isSome = true := Nat.find_spec hex
      have hmin : ∀ m < k₀, (Code.evaln m (codeOf e) x).isSome = false := by
        intro m hm
        have hnot := Nat.find_min hex hm
        exact Bool.eq_false_iff.mpr hnot
      have hmem : k₀ ∈ stepCount e x := by
        rw [← Part.eq_some_iff, ← stepCountCheck_iff_eq_some, stepCountCheck_iff_min]
        exact ⟨hk₀, hmin⟩
      exact Part.dom_iff_mem.mpr ⟨k₀, hmem⟩
    · intro hdom
      obtain ⟨k, hk⟩ := Part.dom_iff_mem.mp hdom
      have hck : stepCountCheck e x k = true :=
        (stepCountCheck_iff_eq_some e x k).mpr (Part.eq_some_iff.mpr hk)
      have hsome := ((stepCountCheck_iff_min e x k).mp hck).1
      obtain ⟨y, hy⟩ := (evaln_isSome_iff k (codeOf e) x).mp hsome
      exact Part.dom_iff_mem.mpr ⟨y, Code.evaln_sound hy⟩
  stepCheck := stepCountCheck
  stepCheck_computable := stepCountCheck_primrec.to_comp
  stepCheck_iff := stepCountCheck_iff_eq_some

/-- `stepCountMeasure.stepLe e x b` holds iff `Code.evaln b (codeOf e) x` already succeeds. -/
theorem stepCountMeasure_stepLe_iff (e x b : ℕ) :
    stepCountMeasure.stepLe e x b ↔ (Code.evaln b (codeOf e) x).isSome = true := by
  constructor
  · rintro ⟨t, ht, hmem⟩
    have hck := (stepCountCheck_iff_eq_some e x t).mpr (Part.eq_some_iff.mpr hmem)
    exact evaln_isSome_mono ht ((stepCountCheck_iff_min e x t).mp hck).1
  · intro hsome
    have hex : ∃ m, (Code.evaln m (codeOf e) x).isSome = true := ⟨b, hsome⟩
    classical
    let k₀ := Nat.find hex
    have hk₀_le : k₀ ≤ b := Nat.find_min' hex hsome
    have hk₀ : (Code.evaln k₀ (codeOf e) x).isSome = true := Nat.find_spec hex
    have hmin : ∀ m < k₀, (Code.evaln m (codeOf e) x).isSome = false := by
      intro m hm
      exact Bool.eq_false_iff.mpr (Nat.find_min hex hm)
    have hmem : k₀ ∈ stepCountMeasure.step e x := by
      rw [← Part.eq_some_iff]
      exact (stepCountCheck_iff_eq_some e x k₀).mp
        ((stepCountCheck_iff_min e x k₀).mpr ⟨hk₀, hmin⟩)
    exact ⟨k₀, hk₀_le, hmem⟩

/-- Exact step count of `Code.zero` on input `x` is `x + 1`. -/
theorem stepCount_zero (x : ℕ) : stepCountMeasure.step (idxOf Code.zero) x = Part.some (x + 1) := by
  change stepCount (idxOf Code.zero) x = Part.some (x + 1)
  rw [← stepCountCheck_iff_eq_some, stepCountCheck_iff_min]
  simp only [codeOf_idxOf]
  refine ⟨?_, fun m hm => ?_⟩
  · simp [Code.evaln]
  · cases h : Code.evaln m Code.zero x with
    | none => rfl
    | some y =>
      have hlt : x < m := Code.evaln_bound (Option.mem_def.mpr h)
      omega

/-- Exact step count of `Code.succ` on input `x` is `x + 1`. -/
theorem stepCount_succ (x : ℕ) : stepCountMeasure.step (idxOf Code.succ) x = Part.some (x + 1) := by
  change stepCount (idxOf Code.succ) x = Part.some (x + 1)
  rw [← stepCountCheck_iff_eq_some, stepCountCheck_iff_min]
  simp only [codeOf_idxOf]
  refine ⟨?_, fun m hm => ?_⟩
  · simp [Code.evaln]
  · cases h : Code.evaln m Code.succ x with
    | none => rfl
    | some y =>
      have hlt : x < m := Code.evaln_bound (Option.mem_def.mpr h)
      omega

/-- Exact step count of `Code.left` on input `x` is `x + 1`. -/
theorem stepCount_left (x : ℕ) : stepCountMeasure.step (idxOf Code.left) x = Part.some (x + 1) := by
  change stepCount (idxOf Code.left) x = Part.some (x + 1)
  rw [← stepCountCheck_iff_eq_some, stepCountCheck_iff_min]
  simp only [codeOf_idxOf]
  refine ⟨?_, fun m hm => ?_⟩
  · simp [Code.evaln]
  · cases h : Code.evaln m Code.left x with
    | none => rfl
    | some y =>
      have hlt : x < m := Code.evaln_bound (Option.mem_def.mpr h)
      omega

/-- Exact step count of `Code.right` on input `x` is `x + 1`. -/
theorem stepCount_right (x : ℕ) :
    stepCountMeasure.step (idxOf Code.right) x = Part.some (x + 1) := by
  change stepCount (idxOf Code.right) x = Part.some (x + 1)
  rw [← stepCountCheck_iff_eq_some, stepCountCheck_iff_min]
  simp only [codeOf_idxOf]
  refine ⟨?_, fun m hm => ?_⟩
  · simp [Code.evaln]
  · cases h : Code.evaln m Code.right x with
    | none => rfl
    | some y =>
      have hlt : x < m := Code.evaln_bound (Option.mem_def.mpr h)
      omega

/-! ## Section 6: Complexity Classes, `g`-Honesty, and Blum Diagonalization -/

/-- The Blum complexity class `C_Φ(t)`: total functions `f : ℕ → ℕ` computed by some program `e`
whose resource cost `Φ.step e x` is bounded by `t x` almost everywhere. -/
def ComplexityClass (Φ : BlumMeasure) (t : ℕ → ℕ) : Set (ℕ → ℕ) :=
  { f | ∃ e, Computes e f ∧ AE (fun x => Φ.stepLe e x (t x)) }

/-- A total function `t : ℕ → ℕ` is **`g`-honest** in `Φ` if some program `e` computes `t`
with step cost `Φ.step e x ≤ g (x, t x)` almost everywhere. -/
def IsGHonest (Φ : BlumMeasure) (g : ℕ × ℕ → ℕ) (t : ℕ → ℕ) : Prop :=
  ∃ e, Computes e t ∧ AE (fun x => Φ.stepLe e x (g (x, t x)))

/-- Monotonicity of `ComplexityClass` under almost-everywhere domination of resource bounds. -/
theorem complexityClass_mono (Φ : BlumMeasure) {t₁ t₂ : ℕ → ℕ} (h : AE (fun x => t₁ x ≤ t₂ x)) :
    ComplexityClass Φ t₁ ⊆ ComplexityClass Φ t₂ := by
  intro f ⟨e, he, hbound⟩
  refine ⟨e, he, (hbound.and h).mono fun x ⟨hs, hle⟩ => Φ.stepLe_mono hs hle⟩

/-- Pointwise monotonicity of `ComplexityClass`. -/
theorem complexityClass_mono_forall (Φ : BlumMeasure) {t₁ t₂ : ℕ → ℕ} (h : ∀ x, t₁ x ≤ t₂ x) :
    ComplexityClass Φ t₁ ⊆ ComplexityClass Φ t₂ :=
  complexityClass_mono Φ (AE.of_forall h)

/-- Congruence of `ComplexityClass` under almost-everywhere equality of resource bounds. -/
theorem complexityClass_ae_congr (Φ : BlumMeasure) {t₁ t₂ : ℕ → ℕ} (h : AE (fun x => t₁ x = t₂ x)) :
    ComplexityClass Φ t₁ = ComplexityClass Φ t₂ :=
  Set.Subset.antisymm
    (complexityClass_mono Φ (h.mono fun _ heq => le_of_eq heq))
    (complexityClass_mono Φ (h.mono fun _ heq => le_of_eq heq.symm))

/-- Every function in a Blum complexity class is computable. -/
theorem computable_of_mem_complexityClass (Φ : BlumMeasure) {t f : ℕ → ℕ}
    (hf : f ∈ ComplexityClass Φ t) : Computable f := by
  obtain ⟨e, he, _⟩ := hf
  exact computes_imp_computable he

/-- Every total computable function `f` belongs to `ComplexityClass Φ t` for its own runtime
bound `t x := Φ.step e x` (which is total computable). -/
theorem exists_bound_of_computable (Φ : BlumMeasure) {f : ℕ → ℕ} (hf : Computable f) :
    ∃ t : ℕ → ℕ, Computable t ∧ f ∈ ComplexityClass Φ t := by
  obtain ⟨e, he⟩ := exists_index_total hf
  have hdom : ∀ x, (Φ.step e x).Dom := fun x => (Φ.dom_iff e x).mp (by rw [he x]; trivial)
  let t : ℕ → ℕ := fun x => (Φ.step e x).get (hdom x)
  have ht_comp : Computable t := by
    have hpart : Partrec (Φ.step e) := Φ.step_partrec₂.comp (Computable.const e) Computable.id
    exact hpart.of_eq_tot fun x => Part.get_mem (hdom x)
  refine ⟨t, ht_comp, e, he, AE.of_forall fun x => ?_⟩
  exact Φ.stepLe_of_mem (Part.get_mem (hdom x)) (le_refl _)

/-- **Blum Diagonalization Theorem:** For every Blum complexity measure `Φ` and every total
computable bound `t : ℕ → ℕ`, there exists a total computable function `f ∉ ComplexityClass Φ t`. -/
theorem blum_diagonalization (Φ : BlumMeasure) {t : ℕ → ℕ} (ht : Computable t) :
    ∃ f : ℕ → ℕ, Computable f ∧ f ∉ ComplexityClass Φ t := by
  let f : ℕ → ℕ := fun x =>
    if Φ.stepLeCheck x.unpair.1 x (t x) then Φ.evalIfStepLe x.unpair.1 x (t x) + 1 else 0
  have hf_comp : Computable f := by
    have hu1 : Computable (fun x : ℕ => x.unpair.1) :=
      (Primrec.fst.comp Primrec.unpair).to_comp
    have harg : Computable (fun x : ℕ => ((x.unpair.1, x), t x)) :=
      (hu1.pair Computable.id).pair ht
    have hchk : Computable (fun x : ℕ => Φ.stepLeCheck x.unpair.1 x (t x)) :=
      Φ.stepLeCheck_computable.comp harg
    have heval0 : Computable (fun x : ℕ => Φ.evalIfStepLe x.unpair.1 x (t x)) :=
      Φ.evalIfStepLe_computable.comp harg
    have heval : Computable (fun x : ℕ => Φ.evalIfStepLe x.unpair.1 x (t x) + 1) :=
      (Computable.succ.comp heval0).of_eq fun _ => rfl
    have hcond : Computable (fun x : ℕ =>
        cond (Φ.stepLeCheck x.unpair.1 x (t x)) (Φ.evalIfStepLe x.unpair.1 x (t x) + 1) (0 : ℕ)) :=
      Computable.cond hchk heval (Computable.const (0 : ℕ))
    exact hcond.of_eq fun x => by
      dsimp only [f]
      cases Φ.stepLeCheck x.unpair.1 x (t x) <;> rfl
  refine ⟨f, hf_comp, ?_⟩
  rintro ⟨e, he, ⟨x₀, hx₀⟩⟩
  let x := Nat.pair e x₀
  have hx_ge : x₀ ≤ x := Nat.right_le_pair e x₀
  have hstep : Φ.stepLe e x (t x) := hx₀ x hx_ge
  have hunp : x.unpair.1 = e := by simp [x]
  have hchk : Φ.stepLeCheck x.unpair.1 x (t x) = true := by
    rw [hunp]
    exact (Φ.stepLeCheck_iff e x (t x)).mpr hstep
  have hval : Φ.evalIfStepLe x.unpair.1 x (t x) = f x := by
    rw [hunp]
    exact Φ.evalIfStepLe_eq_of_stepLe hstep (he x)
  have hfx : f x = f x + 1 := by
    calc
      f x = if Φ.stepLeCheck x.unpair.1 x (t x) then
              Φ.evalIfStepLe x.unpair.1 x (t x) + 1 else 0 := rfl
      _ = Φ.evalIfStepLe x.unpair.1 x (t x) + 1 := by simp [hchk]
      _ = f x + 1 := by rw [hval]
  omega

/-! ## Section 7: Blum's Recursive Relatedness Theorem -/

/-- Auxiliary raw relatedness bound before taking the running maximum in `x`. -/
noncomputable def relatednessRaw (Φ₁ Φ₂ : BlumMeasure) (x m : ℕ) : ℕ :=
  boundedMax (fun q : ℕ × ℕ => fun e =>
    max (BlumMeasure.stepIfStepLe Φ₂ Φ₁ e q.1 q.2)
        (BlumMeasure.stepIfStepLe Φ₁ Φ₂ e q.1 q.2)) (x, m) (x + 1)

/-- Monotone recursive relatedness function `r(x, m)` between two Blum measures `Φ₁` and `Φ₂`. -/
noncomputable def relatednessBound (Φ₁ Φ₂ : BlumMeasure) (p : ℕ × ℕ) : ℕ :=
  boundedMax (fun m : ℕ => fun x' => relatednessRaw Φ₁ Φ₂ x' m) p.2 (p.1 + 1)

/-- `relatednessRaw` is computable in `(x, m)`. -/
theorem relatednessRaw_computable (Φ₁ Φ₂ : BlumMeasure) :
    Computable₂ (relatednessRaw Φ₁ Φ₂) := by
  have harg : Computable (fun q : (ℕ × ℕ) × ℕ => ((q.2, q.1.1), q.1.2)) :=
    (Computable.snd.pair (Computable.fst.comp Computable.fst)).pair
      (Computable.snd.comp Computable.fst)
  have hf1 : Computable (fun q : (ℕ × ℕ) × ℕ =>
      BlumMeasure.stepIfStepLe Φ₂ Φ₁ q.2 q.1.1 q.1.2) :=
    (BlumMeasure.stepIfStepLe_computable Φ₂ Φ₁).comp harg
  have hf2 : Computable (fun q : (ℕ × ℕ) × ℕ =>
      BlumMeasure.stepIfStepLe Φ₁ Φ₂ q.2 q.1.1 q.1.2) :=
    (BlumMeasure.stepIfStepLe_computable Φ₁ Φ₂).comp harg
  have hbody : Computable₂ (fun q : ℕ × ℕ => fun e =>
      max (BlumMeasure.stepIfStepLe Φ₂ Φ₁ e q.1 q.2)
          (BlumMeasure.stepIfStepLe Φ₁ Φ₂ e q.1 q.2)) :=
    (Computable₂.comp Primrec.nat_max.to_comp hf1 hf2).of_eq fun ⟨⟨_, _⟩, _⟩ => rfl
  have hbm := Computable₂.comp (computable_boundedMax hbody) Computable.id
    (Computable.succ.comp Computable.fst)
  exact hbm.of_eq fun ⟨_, _⟩ => rfl

/-- `relatednessBound` is computable on `ℕ × ℕ`. -/
theorem relatednessBound_computable (Φ₁ Φ₂ : BlumMeasure) :
    Computable (relatednessBound Φ₁ Φ₂) := by
  have hflip : Computable₂ (fun m x' => relatednessRaw Φ₁ Φ₂ x' m) :=
    (Computable₂.comp (relatednessRaw_computable Φ₁ Φ₂) Computable.snd Computable.fst).of_eq
      fun ⟨_, _⟩ => rfl
  exact (Computable₂.comp (computable_boundedMax hflip) Computable.snd
    (Computable.succ.comp Computable.fst)).of_eq fun ⟨_, _⟩ => rfl

/-- `stepIfStepLe` is monotone in the threshold `b`. -/
theorem stepIfStepLe_mono (Φ₁ Φ₂ : BlumMeasure) (e x : ℕ) {b₁ b₂ : ℕ} (hle : b₁ ≤ b₂) :
    BlumMeasure.stepIfStepLe Φ₁ Φ₂ e x b₁ ≤ BlumMeasure.stepIfStepLe Φ₁ Φ₂ e x b₂ := by
  by_cases h1 : Φ₁.stepLe e x b₁
  · have h2 : Φ₁.stepLe e x b₂ := Φ₁.stepLe_mono h1 hle
    have hdom2 : (Φ₂.step e x).Dom := (Φ₂.dom_iff e x).mp (Φ₁.stepLe_dom_phi h1)
    obtain ⟨t₂, ht₂⟩ := Part.dom_iff_mem.mp hdom2
    rw [BlumMeasure.stepIfStepLe_eq_of_stepLe Φ₁ Φ₂ h1 ht₂,
        BlumMeasure.stepIfStepLe_eq_of_stepLe Φ₁ Φ₂ h2 ht₂]
  · exact (BlumMeasure.stepIfStepLe_eq_zero_of_not_stepLe Φ₁ Φ₂ h1).symm ▸ Nat.zero_le _

/-- `relatednessBound` is monotone in both coordinates `(x, m)`. -/
theorem relatednessBound_mono (Φ₁ Φ₂ : BlumMeasure) {x₁ x₂ m₁ m₂ : ℕ}
    (hx : x₁ ≤ x₂) (hm : m₁ ≤ m₂) :
    relatednessBound Φ₁ Φ₂ (x₁, m₁) ≤ relatednessBound Φ₁ Φ₂ (x₂, m₂) := by
  have h1 : relatednessBound Φ₁ Φ₂ (x₁, m₁) ≤ relatednessBound Φ₁ Φ₂ (x₂, m₁) :=
    boundedMax_mono_bound _ _ (Nat.succ_le_succ hx)
  refine le_trans h1 ?_
  apply boundedMax_mono_fun
  intro x' _
  apply boundedMax_mono_fun
  intro e _
  exact max_le_max (stepIfStepLe_mono Φ₂ Φ₁ e x' hm) (stepIfStepLe_mono Φ₁ Φ₂ e x' hm)

/-- **Blum's Recursive Relatedness Theorem (Blum 1967):**
For any two abstract Blum complexity measures `Φ₁, Φ₂`, there exists a computable, coordinatewise
monotone function `r : ℕ × ℕ → ℕ` such that for every program `e` and all sufficiently large
inputs `x` (explicitly `x ≥ e`), `Φ₁ e x ≤ r (x, Φ₂ e x)` and `Φ₂ e x ≤ r (x, Φ₁ e x)`. -/
theorem blum_recursive_relatedness (Φ₁ Φ₂ : BlumMeasure) :
    ∃ r : ℕ × ℕ → ℕ,
      Computable r ∧
      (∀ x₁ x₂ m₁ m₂, x₁ ≤ x₂ → m₁ ≤ m₂ → r (x₁, m₁) ≤ r (x₂, m₂)) ∧
      (∀ e : ℕ, AE (fun x => ∀ t₁ t₂,
        t₁ ∈ Φ₁.step e x → t₂ ∈ Φ₂.step e x →
          t₁ ≤ r (x, t₂) ∧ t₂ ≤ r (x, t₁))) := by
  refine ⟨relatednessBound Φ₁ Φ₂, relatednessBound_computable Φ₁ Φ₂,
    fun x₁ x₂ m₁ m₂ hx hm => relatednessBound_mono Φ₁ Φ₂ hx hm, fun e => ⟨e, fun x hx t₁ t₂ h₁ h₂ => ?_⟩⟩
  constructor
  · have hle2 : Φ₂.stepLe e x t₂ := Φ₂.stepLe_of_mem h₂ (le_refl _)
    have heq : BlumMeasure.stepIfStepLe Φ₂ Φ₁ e x t₂ = t₁ :=
      BlumMeasure.stepIfStepLe_eq_of_stepLe Φ₂ Φ₁ hle2 h₁
    have hraw : t₁ ≤ relatednessRaw Φ₁ Φ₂ x t₂ := by
      unfold relatednessRaw
      rw [← heq]
      exact le_trans (le_max_left _ _)
        (le_boundedMax (fun q : ℕ × ℕ => fun e' =>
          max (BlumMeasure.stepIfStepLe Φ₂ Φ₁ e' q.1 q.2)
              (BlumMeasure.stepIfStepLe Φ₁ Φ₂ e' q.1 q.2)) (x, t₂) (Nat.lt_succ_of_le hx))
    exact le_trans hraw
      (le_boundedMax (fun m : ℕ => fun x' => relatednessRaw Φ₁ Φ₂ x' m) t₂ (Nat.lt_succ_self x))
  · have hle1 : Φ₁.stepLe e x t₁ := Φ₁.stepLe_of_mem h₁ (le_refl _)
    have heq : BlumMeasure.stepIfStepLe Φ₁ Φ₂ e x t₁ = t₂ :=
      BlumMeasure.stepIfStepLe_eq_of_stepLe Φ₁ Φ₂ hle1 h₂
    have hraw : t₂ ≤ relatednessRaw Φ₁ Φ₂ x t₁ := by
      unfold relatednessRaw
      rw [← heq]
      exact le_trans (le_max_right _ _)
        (le_boundedMax (fun q : ℕ × ℕ => fun e' =>
          max (BlumMeasure.stepIfStepLe Φ₂ Φ₁ e' q.1 q.2)
              (BlumMeasure.stepIfStepLe Φ₁ Φ₂ e' q.1 q.2)) (x, t₁) (Nat.lt_succ_of_le hx))
    exact le_trans hraw
      (le_boundedMax (fun m : ℕ => fun x' => relatednessRaw Φ₁ Φ₂ x' m) t₁ (Nat.lt_succ_self x))

end PNP.MM69BlumMeasureAndHonestyCore
