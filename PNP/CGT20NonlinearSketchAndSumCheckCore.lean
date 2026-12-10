/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SchwartzZippelAndPITCore
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CGT '20 Annotated Streaming Verification, Nonlinear Sketches, & Inline Sum-Check Primitives

This module establishes the algebraic streaming-verification foundations of Amit Chakrabarti,
Prantar Ghosh, and Justin Thaler (*"Streaming Verification for Graph Problems: Optimal Tradeoffs
and Nonlinear Sketches"*, *APPROX/RANDOM 2020*, LIPIcs Vol. 176, pp. 22:1–22:23,
`doi:10.4230/LIPIcs.APPROX/RANDOM.2020.22`):

1. **Annotated Data-Streaming Schemes (`AnnotatedScheme`, Section 1):**
   - Formalizes single-pass streaming verifiers (`init`, `step`, `verify`) with explicit help-cost
     (`hcost`), verifier-space (`vcost`), perfect completeness (`ε_c = 0`), and exact finite-sample
     Schwartz–Zippel soundness counts over `Rand`.
   - Proves `k`-fold parallel-repetition soundness amplification (`AnnotatedScheme.repeatK`) and
     bridges univariate (`univariate_agree_count_le`) and multivariate (`mvPoly_agree_count_le`)
     polynomial agreement bounds directly to `PNP.SchwartzZippelPIT.schwartz_zippel_deg_bound`,
     along with explicit monomial-support cardinality bounds (`bivar_support_card_le`,
     `trivar_support_card_le`).
2. **Characteristic Guards, Vertex Reshaping, & Inline `Fact 1` (Section 2):**
   - Proves exact finite-field injectivity and non-vanishing below `ringChar F`
     (`finCast_injective`, `natCast_ne_zero_of_pos_of_lt_ringChar`), vertex-space reshaping
     `Fin t × Fin s ≃ Fin (t * s)`, 1D and multivariate Lagrange basis polynomials
     (`lagrangeBasis`, `mvLagrangeBasis`, `bivarLagrangeBasis`), low-degree extensions (`lde1D`,
     `mvLde`, `bivarLde`), and the exact streaming evaluation update identity (**Inline `Fact 1`**:
     `fact1_lde1D_stream_eval`, `fact1_mvLde_stream_eval`).
3. **Turnstile Polynomial Fingerprinting (Section 3):**
   - Formalizes univariate (`polyFingerprint`) and bivariate (`bivarFingerprint`) turnstile
     fingerprints, proving exact polynomial injectivity (`polyFingerprint_eq_iff`,
     `bivarFingerprint_eq_iff`), order-independent streaming evaluation, and Schwartz–Zippel
     soundness bounds (`polyFingerprint_soundness`, `bivarFingerprint_soundness`).
4. **Inline Repaired `Fact 3` (`[h, v]` `Intersection` & `Subset` Schemes, Section 4):**
   - Eliminates external black-boxes by proving self-contained `[h, v]`-schemes (`h * v ≥ N`) for
     `Intersection` (`fact3IntersectionScheme`) and `Subset` (`fact3SubsetScheme`).
   - Enforces the mandatory `Subset` sum-check repair: instead of erroneously testing `q(X) ≡ 0`
     (which fails even when `S = T`), Prover streams `q̂` of degree `≤ 2(h - 1)` and Verifier checks
     both `q̂(r) = q(r)` and `∑_{x ∈ [h]} q̂(x) = 0`, under the explicit preconditions
     `f_T ∈ {0, 1}` and `∑ f_S < ringChar F`. Includes exact counterexample witnesses demonstrating
     both failure modes when either precondition or the sum-check is dropped.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CGT20NonlinearSketchAndSumCheckCore

open Finset
open scoped BigOperators Polynomial
open PNP.SchwartzZippelPIT

/-! ## Section 1: Annotated Streaming Schemes & Schwartz–Zippel Soundness Bridges -/

section AnnotatedSchemes

/-- A single-pass annotated streaming verification scheme (`(hcost, vcost)`-scheme) over stream
items `Item`, verifier state `State`, prover proof `Proof`, output type `Out`, and finite random
coin space `Rand`. `verify` returns `none` to reject (`⊥`) and `some y` to accept with output `y`. -/
structure AnnotatedScheme (Item State Proof Out Rand : Type) [Fintype Rand] where
  -- Help cost (number of field elements / tokens streamed by Prover).
  hcost : ℕ
  -- Verification cost (number of field elements / registers stored by Verifier).
  vcost : ℕ
  -- Initial verifier state parameterized by random coins `r`.
  init : Rand → State
  -- Single-item streaming state transition.
  step : Rand → State → Item → State
  -- Final verification and output computation (`none` denotes rejection `⊥`).
  verify : Rand → State → Proof → Option Out

/-- Stream summary `V_r(σ)` computed by Verifier on random coins `r` and input stream `σ`. -/
def AnnotatedScheme.summary {Item State Proof Out Rand : Type} [Fintype Rand]
    (S : AnnotatedScheme Item State Proof Out Rand) (r : Rand) (σ : List Item) : State :=
  σ.foldl (S.step r) (S.init r)

/-- Full scheme output `out_r(V_r(σ), pf)` on coins `r`, input stream `σ`, and proof `pf`. -/
def AnnotatedScheme.eval {Item State Proof Out Rand : Type} [Fintype Rand]
    (S : AnnotatedScheme Item State Proof Out Rand) (r : Rand) (σ : List Item)
    (pf : Proof) : Option Out :=
  S.verify r (S.summary r σ) pf

/-- Perfect completeness (`ε_c = 0`) on valid input streams `Valid`: the honest prover `P σ`
convinces Verifier to output `some (f σ)` on every random coin `r`. -/
def AnnotatedScheme.HasPerfectCompletenessOn {Item State Proof Out Rand : Type} [Fintype Rand]
    (S : AnnotatedScheme Item State Proof Out Rand) (Valid : List Item → Prop)
    (f : List Item → Out) (P : List Item → Proof) : Prop :=
  ∀ σ, Valid σ → ∀ r : Rand, S.eval r σ (P σ) = some (f σ)

/-- Set of random coins `r` on which proof `pf` fools Verifier into accepting a wrong answer
(`out_r(V_r(σ), pf) ∉ {some (f σ), none}`). -/
def AnnotatedScheme.badCoins {Item State Proof Out Rand : Type} [Fintype Rand] [DecidableEq Out]
    (S : AnnotatedScheme Item State Proof Out Rand) (f : List Item → Out)
    (σ : List Item) (pf : Proof) : Finset Rand :=
  Finset.univ.filter fun r => S.eval r σ pf ≠ none ∧ S.eval r σ pf ≠ some (f σ)

/-- Exact soundness count bound: on every valid stream `σ` and every (possibly dishonest) proof
`pf`, at most `errBound` random coins in `Rand` accept an incorrect answer. -/
def AnnotatedScheme.HasSoundnessCount {Item State Proof Out Rand : Type} [Fintype Rand]
    [DecidableEq Out] (S : AnnotatedScheme Item State Proof Out Rand) (Valid : List Item → Prop)
    (f : List Item → Out) (errBound : ℕ) : Prop :=
  ∀ σ, Valid σ → ∀ pf : Proof, (S.badCoins f σ pf).card ≤ errBound

/-- Combined correctness specification: `S` solves `f` on `Valid` streams with honest prover `P`,
perfect completeness (`ε_c = 0`), and soundness error at most `errBound / |Rand|`. -/
def AnnotatedScheme.SolvesOn {Item State Proof Out Rand : Type} [Fintype Rand] [DecidableEq Out]
    (S : AnnotatedScheme Item State Proof Out Rand) (Valid : List Item → Prop)
    (f : List Item → Out) (P : List Item → Proof) (errBound : ℕ) : Prop :=
  S.HasPerfectCompletenessOn Valid f P ∧ S.HasSoundnessCount Valid f errBound

/-- Parallel `k`-fold repetition (`k ≥ 1`) of an annotated scheme against the same proof message:
runs `k` independent verifier sketches, rejecting if any copy rejects or any two copies disagree. -/
def AnnotatedScheme.repeatK {Item State Proof Out Rand : Type} [Fintype Rand] [DecidableEq Out]
    (S : AnnotatedScheme Item State Proof Out Rand) (k : ℕ) (hk : 0 < k) :
    AnnotatedScheme Item (Fin k → State) Proof Out (Fin k → Rand) where
  hcost := S.hcost
  vcost := k * S.vcost
  init rs i := S.init (rs i)
  step rs st x i := S.step (rs i) (st i) x
  verify rs st pf :=
    match S.verify (rs ⟨0, hk⟩) (st ⟨0, hk⟩) pf with
    | none => none
    | some y =>
      if ∀ i : Fin k, S.verify (rs i) (st i) pf = some y then some y else none

/-- Streaming summary of `repeatK` acts coordinatewise on each independent coin. -/
theorem AnnotatedScheme.repeatK_summary {Item State Proof Out Rand : Type} [Fintype Rand]
    [DecidableEq Out] (S : AnnotatedScheme Item State Proof Out Rand) {k : ℕ} (hk : 0 < k)
    (rs : Fin k → Rand) (σ : List Item) (i : Fin k) :
    (S.repeatK k hk).summary rs σ i = S.summary (rs i) σ := by
  unfold AnnotatedScheme.summary
  have hfold : ∀ (l : List Item) (st : Fin k → State),
      (l.foldl ((S.repeatK k hk).step rs) st) i = l.foldl (S.step (rs i)) (st i) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
        intro st
        exact ih ((S.repeatK k hk).step rs st x)
  exact hfold σ ((S.repeatK k hk).init rs)

/-- Unfolded evaluation of `repeatK` in terms of per-copy `S.eval`. -/
theorem AnnotatedScheme.repeatK_eval {Item State Proof Out Rand : Type} [Fintype Rand]
    [DecidableEq Out] (S : AnnotatedScheme Item State Proof Out Rand) {k : ℕ} (hk : 0 < k)
    (rs : Fin k → Rand) (σ : List Item) (pf : Proof) :
    (S.repeatK k hk).eval rs σ pf =
      match S.eval (rs ⟨0, hk⟩) σ pf with
      | none => none
      | some y => if ∀ i : Fin k, S.eval (rs i) σ pf = some y then some y else none := by
  change (match S.verify (rs ⟨0, hk⟩) ((S.repeatK k hk).summary rs σ ⟨0, hk⟩) pf with
    | none => none
    | some y => if ∀ i : Fin k, S.verify (rs i) ((S.repeatK k hk).summary rs σ i) pf = some y
        then some y else none) = _
  simp only [S.repeatK_summary hk rs σ]
  rfl

/-- Parallel repetition preserves perfect completeness (`ε_c = 0`) and amplifies soundness error
count exponentially from `errBound / |Rand|` to `errBound^k / |Rand|^k`. -/
theorem AnnotatedScheme.repeatK_solvesOn {Item State Proof Out Rand : Type} [Fintype Rand]
    [DecidableEq Out] [DecidableEq Rand] (S : AnnotatedScheme Item State Proof Out Rand)
    {Valid : List Item → Prop} {f : List Item → Out} {P : List Item → Proof} {errBound k : ℕ}
    (hk : 0 < k) (hS : S.SolvesOn Valid f P errBound) :
    (S.repeatK k hk).SolvesOn Valid f P (errBound ^ k) := by
  constructor
  · intro σ hV rs
    rw [S.repeatK_eval hk rs σ (P σ)]
    have hall : ∀ i : Fin k, S.eval (rs i) σ (P σ) = some (f σ) := fun i => hS.1 σ hV (rs i)
    simp [hall]
  · intro σ hV pf
    have hsub : (S.repeatK k hk).badCoins f σ pf ⊆
        Fintype.piFinset (fun _ : Fin k => S.badCoins f σ pf) := by
      intro rs hrs
      simp only [AnnotatedScheme.badCoins, Finset.mem_filter, Finset.mem_univ, true_and] at hrs
      rw [S.repeatK_eval hk rs σ pf] at hrs
      rw [Fintype.mem_piFinset]
      intro i
      simp only [AnnotatedScheme.badCoins, Finset.mem_filter, Finset.mem_univ, true_and]
      cases h0 : S.eval (rs ⟨0, hk⟩) σ pf with
      | none => simp [h0] at hrs
      | some y =>
          rw [h0] at hrs
          by_cases hall : ∀ j : Fin k, S.eval (rs j) σ pf = some y
          · simp [hall] at hrs
            rw [hall i]
            exact ⟨by simp, fun h => hrs (Option.some.inj h)⟩
          · simp [hall] at hrs
    calc ((S.repeatK k hk).badCoins f σ pf).card
        ≤ (Fintype.piFinset (fun _ : Fin k => S.badCoins f σ pf)).card := Finset.card_le_card hsub
      _ = ((S.badCoins f σ pf).card) ^ k := by
            simp [Fintype.card_piFinset, Finset.prod_const]
      _ ≤ errBound ^ k := Nat.pow_le_pow_left (hS.2 σ hV pf) k

/-- **Univariate Schwartz–Zippel Agreement Bound (`univariate_agree_count_le`):**
Distinct univariate polynomials `p ≠ q` of degree `≤ d` over a finite field `F` agree on at most
`d` field elements (bridging `PNP.SchwartzZippelPIT.card_filter_poly_eval_zero_le`). -/
theorem univariate_agree_count_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p q : Polynomial F} {d : ℕ} (hne : p ≠ q)
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    (Finset.univ.filter fun r : F => p.eval r = q.eval r).card ≤ d := by
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  have heq : (Finset.univ.filter fun r : F => p.eval r = q.eval r) =
      (Finset.univ.filter fun r : F => (p - q).eval r = 0) := by
    ext r
    simp [Polynomial.eval_sub, sub_eq_zero]
  rw [heq]
  exact le_trans (card_filter_poly_eval_zero_le (p - q) hsub Finset.univ)
    (le_trans (Polynomial.natDegree_sub_le p q) (max_le hp hq))

/-- **Multivariate Schwartz–Zippel Agreement Bound (`mvPoly_agree_count_le`):**
Distinct `k`-variate polynomials `P ≠ Q` of total degree `≤ d` over a finite field `F` agree on at
most `d * |F|^(k - 1)` points in `F^k`, directly invoking
`PNP.SchwartzZippelPIT.schwartz_zippel_deg_bound`. -/
theorem mvPoly_agree_count_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {k d : ℕ} {P Q : MvPolynomial (Fin k) F} (hne : P ≠ Q)
    (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d) :
    (Finset.univ.filter fun r : Fin k → F =>
      MvPolynomial.eval r P = MvPolynomial.eval r Q).card ≤ d * (Fintype.card F) ^ (k - 1) := by
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (P - Q).totalDegree ≤ d := by
    rw [sub_eq_add_neg]
    refine le_trans (MvPolynomial.totalDegree_add P (-Q)) (max_le hP ?_)
    have hneg : (-Q).totalDegree ≤ Q.totalDegree := by
      rw [show -Q = MvPolynomial.C (-1 : F) * Q by simp]
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
    exact le_trans hneg hQ
  have heq : (Finset.univ.filter fun r : Fin k → F =>
      MvPolynomial.eval r P = MvPolynomial.eval r Q) =
      gridZeros (P - Q) (Finset.univ : Finset F) := by
    ext r
    simp [mem_gridZeros, map_sub, sub_eq_zero]
  rw [heq]
  have hsz := schwartz_zippel_deg_bound hsub hdeg (Finset.univ : Finset F)
  simpa [Finset.card_univ] using hsz

/-- Bivariate specialization (`k = 2`) of `mvPoly_agree_count_le`: at most `d * |F|` collisions
out of `|F|^2`. -/
theorem bivar_agree_count_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} {P Q : MvPolynomial (Fin 2) F} (hne : P ≠ Q)
    (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d) :
    (Finset.univ.filter fun r : Fin 2 → F =>
      MvPolynomial.eval r P = MvPolynomial.eval r Q).card ≤ d * Fintype.card F := by
  simpa using mvPoly_agree_count_le hne hP hQ

/-- Trivariate specialization (`k = 3`) of `mvPoly_agree_count_le`: at most `d * |F|^2` collisions
out of `|F|^3`. -/
theorem trivar_agree_count_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} {P Q : MvPolynomial (Fin 3) F} (hne : P ≠ Q)
    (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d) :
    (Finset.univ.filter fun r : Fin 3 → F =>
      MvPolynomial.eval r P = MvPolynomial.eval r Q).card ≤ d * (Fintype.card F) ^ 2 := by
  simpa using mvPoly_agree_count_le hne hP hQ

/-- Exact monomial-count bound for bivariate polynomials: if `deg₀ P ≤ d₀` and `deg₁ P ≤ d₁`,
then `P` has at most `(d₀ + 1) * (d₁ + 1)` nonzero monomials in its support. -/
theorem bivar_support_card_le {R : Type} [CommSemiring R] {d₀ d₁ : ℕ}
    (P : MvPolynomial (Fin 2) R)
    (h₀ : P.degreeOf 0 ≤ d₀) (h₁ : P.degreeOf 1 ≤ d₁) :
    P.support.card ≤ (d₀ + 1) * (d₁ + 1) := by
  let f : (Fin 2 →₀ ℕ) → ℕ × ℕ := fun m => (m 0, m 1)
  have hinj : Function.Injective f := by
    intro m₁ m₂ hm
    ext i
    fin_cases i
    · exact congrArg Prod.fst hm
    · exact congrArg Prod.snd hm
  have hsub : P.support.image f ⊆ Finset.range (d₀ + 1) ×ˢ Finset.range (d₁ + 1) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨m, hm, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    dsimp only [f]
    have hle0 : m 0 ≤ P.degreeOf 0 := MvPolynomial.le_degreeOf_of_mem_support 0 hm
    have hle1 : m 1 ≤ P.degreeOf 1 := MvPolynomial.le_degreeOf_of_mem_support 1 hm
    exact ⟨by omega, by omega⟩
  calc P.support.card
      = (P.support.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (Finset.range (d₀ + 1) ×ˢ Finset.range (d₁ + 1)).card := Finset.card_le_card hsub
    _ = (d₀ + 1) * (d₁ + 1) := by simp

/-- Exact monomial-count bound for trivariate polynomials: if `deg_i P ≤ d_i` for `i = 0, 1, 2`,
then `P` has at most `(d₀ + 1) * (d₁ + 1) * (d₂ + 1)` nonzero monomials in its support. -/
theorem trivar_support_card_le {R : Type} [CommSemiring R] {d₀ d₁ d₂ : ℕ}
    (P : MvPolynomial (Fin 3) R)
    (h₀ : P.degreeOf 0 ≤ d₀) (h₁ : P.degreeOf 1 ≤ d₁) (h₂ : P.degreeOf 2 ≤ d₂) :
    P.support.card ≤ (d₀ + 1) * (d₁ + 1) * (d₂ + 1) := by
  let f : (Fin 3 →₀ ℕ) → (ℕ × ℕ) × ℕ := fun m => ((m 0, m 1), m 2)
  have hinj : Function.Injective f := by
    intro m₁ m₂ hm
    ext i
    fin_cases i
    · exact congrArg (fun p => p.1.1) hm
    · exact congrArg (fun p => p.1.2) hm
    · exact congrArg Prod.snd hm
  have hsub : P.support.image f ⊆
      (Finset.range (d₀ + 1) ×ˢ Finset.range (d₁ + 1)) ×ˢ Finset.range (d₂ + 1) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨m, hm, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range]
    dsimp only [f]
    have hle0 : m 0 ≤ P.degreeOf 0 := MvPolynomial.le_degreeOf_of_mem_support 0 hm
    have hle1 : m 1 ≤ P.degreeOf 1 := MvPolynomial.le_degreeOf_of_mem_support 1 hm
    have hle2 : m 2 ≤ P.degreeOf 2 := MvPolynomial.le_degreeOf_of_mem_support 2 hm
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  calc P.support.card
      = (P.support.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ((Finset.range (d₀ + 1) ×ˢ Finset.range (d₁ + 1)) ×ˢ Finset.range (d₂ + 1)).card :=
          Finset.card_le_card hsub
    _ = (d₀ + 1) * (d₁ + 1) * (d₂ + 1) := by simp

/-- Total degree of any `P : MvPolynomial (Fin k) R` is bounded by the sum of its individual
coordinate degrees `∑ i, P.degreeOf i`. -/
theorem totalDegree_le_sum_degreeOf {R : Type} [CommSemiring R] {k : ℕ}
    (P : MvPolynomial (Fin k) R) :
    P.totalDegree ≤ ∑ i : Fin k, P.degreeOf i := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.sum_le_sum fun i _ => MvPolynomial.le_degreeOf_of_mem_support i hm

/-- Individual coordinate degree of a finite sum is at most the supremum of term degrees. -/
theorem degreeOf_sum_le {R : Type} [CommSemiring R] {σ ι : Type*} [DecidableEq σ]
    (i : σ) (s : Finset ι) (f : ι → MvPolynomial σ R) (d : ℕ)
    (hd : ∀ x ∈ s, (f x).degreeOf i ≤ d) :
    (∑ x ∈ s, f x).degreeOf i ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine le_trans (MvPolynomial.degreeOf_add_le i _ _) (max_le ?_ ?_)
      · exact hd a (Finset.mem_insert_self a s)
      · exact ih (fun x hx => hd x (Finset.mem_insert_of_mem hx))

/-- Individual coordinate degree of a finite product is at most the sum of term degrees. -/
theorem degreeOf_prod_le {R : Type} [CommSemiring R] {σ ι : Type*} [DecidableEq σ]
    (i : σ) (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ x ∈ s, f x).degreeOf i ≤ ∑ x ∈ s, (f x).degreeOf i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact le_trans (MvPolynomial.degreeOf_mul_le i _ _) (Nat.add_le_add_left ih _)

end AnnotatedSchemes

/-! ## Section 2: Characteristic Guards, Vertex Reshaping, & Inline `Fact 1` (Lagrange LDEs) -/

section CharacteristicAndLagrange

/-- Natural-number cast non-vanishing strictly below `ringChar F`: if `0 < a < ringChar F`
in any field `F`, then `(a : F) ≠ 0`. -/
theorem natCast_ne_zero_of_pos_of_lt_ringChar {F : Type} [Field F] {a : ℕ}
    (hpos : 0 < a) (hlt : a < ringChar F) : (a : F) ≠ 0 := by
  intro h0
  have hdvd : ringChar F ∣ a := (ringChar.spec F a).mp h0
  exact absurd (Nat.le_of_dvd hpos hdvd) (not_le.mpr hlt)

/-- Natural-number cast injectivity strictly below `ringChar F`: if `a, b < ringChar F` and
`(a : F) = (b : F)`, then `a = b`. -/
theorem natCast_inj_of_lt_ringChar {F : Type} [Field F] {a b : ℕ}
    (ha : a < ringChar F) (hb : b < ringChar F) (heq : (a : F) = (b : F)) : a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exfalso
    have hdiff : ((b - a : ℕ) : F) = 0 := by
      rw [Nat.cast_sub (le_of_lt hlt), heq, sub_self]
    exact natCast_ne_zero_of_pos_of_lt_ringChar (by omega) (by omega) hdiff
  · rfl
  · exfalso
    have hdiff : ((a - b : ℕ) : F) = 0 := by
      rw [Nat.cast_sub (le_of_lt hgt), heq, sub_self]
    exact natCast_ne_zero_of_pos_of_lt_ringChar (by omega) (by omega) hdiff

/-- Canonical embedding `i ↦ (i.val : F)` of `Fin m` into a field `F`. -/
def finCast (F : Type) [Field F] (m : ℕ) (i : Fin m) : F := (i.val : F)

/-- `finCast F m` is injective whenever `m ≤ ringChar F`. -/
theorem finCast_injective {F : Type} [Field F] {m : ℕ} (hm : m ≤ ringChar F) :
    Function.Injective (finCast F m) := by
  intro i j hij
  exact Fin.ext (natCast_inj_of_lt_ringChar (lt_of_lt_of_le i.isLt hm)
    (lt_of_lt_of_le j.isLt hm) hij)

/-- Canonical vertex-space reshaping map `(x, y) ↦ x * s + y` from `Fin t × Fin s` to `Fin (t * s)`. -/
def reshape {t s : ℕ} (x : Fin t) (y : Fin s) : Fin (t * s) :=
  ⟨x.val * s + y.val, by
    have hx : x.val + 1 ≤ t := x.isLt
    have hmul : (x.val + 1) * s ≤ t * s := Nat.mul_le_mul_right s hx
    nlinarith [y.isLt]⟩

/-- First coordinate of inverse reshaping (`v ↦ v / s`). -/
def unshapeX {t s : ℕ} (hs : 0 < s) (v : Fin (t * s)) : Fin t :=
  ⟨v.val / s, (Nat.div_lt_iff_lt_mul hs).mpr v.isLt⟩

/-- Second coordinate of inverse reshaping (`v ↦ v % s`). -/
def unshapeY {t s : ℕ} (hs : 0 < s) (v : Fin (t * s)) : Fin s :=
  ⟨v.val % s, Nat.mod_lt v.val hs⟩

/-- Round-trip identity `reshape (unshapeX hs v) (unshapeY hs v) = v`. -/
@[simp] theorem reshape_unshape {t s : ℕ} (hs : 0 < s) (v : Fin (t * s)) :
    reshape (unshapeX hs v) (unshapeY hs v) = v := by
  apply Fin.ext
  change (v.val / s) * s + v.val % s = v.val
  rw [Nat.mul_comm]
  exact Nat.div_add_mod v.val s

/-- Round-trip identity `unshapeX hs (reshape x y) = x`. -/
@[simp] theorem unshapeX_reshape {t s : ℕ} (hs : 0 < s) (x : Fin t) (y : Fin s) :
    unshapeX hs (reshape x y) = x := by
  apply Fin.ext
  change (x.val * s + y.val) / s = x.val
  rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt y.isLt, Nat.add_zero]

/-- Round-trip identity `unshapeY hs (reshape x y) = y`. -/
@[simp] theorem unshapeY_reshape {t s : ℕ} (hs : 0 < s) (x : Fin t) (y : Fin s) :
    unshapeY hs (reshape x y) = y := by
  apply Fin.ext
  change (x.val * s + y.val) % s = y.val
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt y.isLt]

/-- Explicit equivalence `Fin t × Fin s ≃ Fin (t * s)` for vertex-space shaping (`t * s = n`). -/
def reshapeEquiv {t s : ℕ} (hs : 0 < s) : Fin t × Fin s ≃ Fin (t * s) where
  toFun p := reshape p.1 p.2
  invFun v := (unshapeX hs v, unshapeY hs v)
  left_inv p := Prod.ext (unshapeX_reshape hs p.1 p.2) (unshapeY_reshape hs p.1 p.2)
  right_inv v := reshape_unshape hs v

/-- Turnstile update stream over index type `Idx`: each token `(u, Δ)` adds `Δ : ℤ` to entry `u`. -/
abbrev TurnstileStream (Idx : Type) := List (Idx × ℤ)

/-- Cumulative integer frequency of index `u` induced by a turnstile stream `σ`. -/
def freqOfStream {Idx : Type} [DecidableEq Idx] (σ : TurnstileStream Idx) (u : Idx) : ℤ :=
  (σ.map fun p => if p.1 = u then p.2 else 0).sum

/-- Empty stream yields zero frequency at every index. -/
@[simp] theorem freqOfStream_nil {Idx : Type} [DecidableEq Idx] (u : Idx) :
    freqOfStream ([] : TurnstileStream Idx) u = 0 := rfl

/-- Cons lemma for `freqOfStream`. -/
@[simp] theorem freqOfStream_cons {Idx : Type} [DecidableEq Idx]
    (p : Idx × ℤ) (σ : TurnstileStream Idx) (u : Idx) :
    freqOfStream (p :: σ) u = (if p.1 = u then p.2 else 0) + freqOfStream σ u := rfl

/-- Append lemma for `freqOfStream`. -/
theorem freqOfStream_append {Idx : Type} [DecidableEq Idx]
    (σ₁ σ₂ : TurnstileStream Idx) (u : Idx) :
    freqOfStream (σ₁ ++ σ₂) u = freqOfStream σ₁ u + freqOfStream σ₂ u := by
  simp [freqOfStream, List.map_append, List.sum_append]

/-- Turnstile matrix stream on `Fin n × Fin n`. -/
abbrev TurnstileMatrix (n : ℕ) := List (Fin n × Fin n × ℤ)

/-- Directed adjacency matrix accumulated from a `TurnstileMatrix n` stream. -/
def dirMatrixOfStream {n : ℕ} (σ : TurnstileMatrix n) (u v : Fin n) : ℤ :=
  (σ.map fun e => if e.1 = u ∧ e.2.1 = v then e.2.2 else 0).sum

/-- Symmetric (undirected) adjacency matrix accumulated from a `TurnstileMatrix n` stream:
each update `(a, b, Δ)` adds `Δ` to both `(a, b)` and `(b, a)`. -/
def symMatrixOfStream {n : ℕ} (σ : TurnstileMatrix n) (u v : Fin n) : ℤ :=
  (σ.map fun e =>
    (if e.1 = u ∧ e.2.1 = v then e.2.2 else 0) +
    (if e.1 = v ∧ e.2.1 = u then e.2.2 else 0)).sum

/-- `symMatrixOfStream σ` is always symmetric in `(u, v)`. -/
theorem symMatrixOfStream_symm {n : ℕ} (σ : TurnstileMatrix n) (u v : Fin n) :
    symMatrixOfStream σ u v = symMatrixOfStream σ v u := by
  induction σ with
  | nil => rfl
  | cons e es ih =>
      simp only [symMatrixOfStream, List.map_cons, List.sum_cons] at ih ⊢
      linarith

/-- Univariate Lagrange basis ("unit impulse") polynomial `δ_u(X)` over grid `ι : Fin m → F`
(CGT '20 Eq. 1). -/
noncomputable def lagrangeBasis {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    (ι : Fin m → F) (u : Fin m) : Polynomial F :=
  ∏ x ∈ (Finset.univ : Finset (Fin m)).erase u,
    Polynomial.C ((ι u - ι x)⁻¹) * (Polynomial.X - Polynomial.C (ι x))

/-- Exact grid evaluation of `lagrangeBasis ι u`: equals `1` at `ι u` and `0` at `ι v` (`v ≠ u`). -/
theorem lagrangeBasis_eval_fin {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    {ι : Fin m → F} (hι : Function.Injective ι) (u v : Fin m) :
    (lagrangeBasis ι u).eval (ι v) = if v = u then 1 else 0 := by
  unfold lagrangeBasis
  rw [Polynomial.eval_prod]
  by_cases hvu : v = u
  · subst hvu
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun x hx => ?_
    have hne : ι v - ι x ≠ 0 := sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hx) (hι h).symm)
    simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      inv_mul_cancel₀ hne]
  · simp only [hvu, ↓reduceIte]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩) ?_
    simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-- Degree bound `(lagrangeBasis ι u).natDegree ≤ m - 1`. -/
theorem lagrangeBasis_natDegree_le {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    (ι : Fin m → F) (u : Fin m) :
    (lagrangeBasis ι u).natDegree ≤ m - 1 := by
  unfold lagrangeBasis
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  calc ∑ x ∈ (Finset.univ : Finset (Fin m)).erase u,
        (Polynomial.C ((ι u - ι x)⁻¹) * (Polynomial.X - Polynomial.C (ι x))).natDegree
      ≤ ∑ _x ∈ (Finset.univ : Finset (Fin m)).erase u, 1 := by
          refine Finset.sum_le_sum fun x _ => ?_
          refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
          rw [Polynomial.natDegree_X_sub_C]
    _ = ((Finset.univ : Finset (Fin m)).erase u).card := by simp
    _ = m - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ u)]

/-- Univariate low-degree extension `f̃(X) = ∑_{u ∈ Fin m} f(u) · δ_u(X)` over grid `ι`. -/
noncomputable def lde1D {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    (ι : Fin m → F) (f : Fin m → F) : Polynomial F :=
  ∑ u : Fin m, Polynomial.C (f u) * lagrangeBasis ι u

/-- `lde1D ι f` agrees identically with `f` at every grid point `ι v`. -/
@[simp] theorem lde1D_eval_fin {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    {ι : Fin m → F} (hι : Function.Injective ι) (f : Fin m → F) (v : Fin m) :
    (lde1D ι f).eval (ι v) = f v := by
  unfold lde1D
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, lagrangeBasis_eval_fin hι, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Degree bound `(lde1D ι f).natDegree ≤ m - 1`. -/
theorem lde1D_natDegree_le {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    (ι : Fin m → F) (f : Fin m → F) :
    (lde1D ι f).natDegree ≤ m - 1 := by
  unfold lde1D
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun u _ => ?_
  exact le_trans (Polynomial.natDegree_C_mul_le _ _) (lagrangeBasis_natDegree_le ι u)

/-- Linearity of `lde1D` under pointwise addition. -/
theorem lde1D_add {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    (ι : Fin m → F) (f g : Fin m → F) :
    lde1D ι (fun u => f u + g u) = lde1D ι f + lde1D ι g := by
  unfold lde1D
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_add, add_mul]

/-- `lde1D` of the zero function is the zero polynomial. -/
@[simp] theorem lde1D_zero {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    (ι : Fin m → F) : lde1D ι (fun _ => (0 : F)) = 0 := by
  simp [lde1D]

/-- **Inline `Fact 1` (1D Streaming LDE Evaluation Update, CGT '20 Eq. 2):**
Maintaining a single accumulator `acc ← acc + Δ · δ_u(r)` across any turnstile stream `σ`
computes the exact evaluation `(lde1D ι (freqOfStream σ)).eval r` in `O(1)` field elements. -/
theorem fact1_lde1D_stream_eval {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    (ι : Fin m → F) (σ : TurnstileStream (Fin m)) (r : F) :
    σ.foldl (fun acc p => acc + (p.2 : F) * (lagrangeBasis ι p.1).eval r) 0 =
      (lde1D ι (fun u => (freqOfStream σ u : F))).eval r := by
  have hgen : ∀ (l : TurnstileStream (Fin m)) (init : F),
      l.foldl (fun acc p => acc + (p.2 : F) * (lagrangeBasis ι p.1).eval r) init =
        init + (lde1D ι (fun u => (freqOfStream l u : F))).eval r := by
    intro l
    induction l with
    | nil =>
        intro init
        simp [freqOfStream, lde1D_zero]
    | cons p ps ih =>
        intro init
        simp only [List.foldl_cons, ih]
        have hstep : (fun u => (freqOfStream (p :: ps) u : F)) =
            (fun u => (if p.1 = u then (p.2 : F) else 0) + (freqOfStream ps u : F)) := by
          funext u
          simp only [freqOfStream_cons, Int.cast_add]
          split_ifs <;> simp
        rw [hstep, lde1D_add, Polynomial.eval_add]
        have hsingle : (lde1D ι (fun u => if p.1 = u then (p.2 : F) else 0)).eval r =
            (p.2 : F) * (lagrangeBasis ι p.1).eval r := by
          unfold lde1D
          rw [Polynomial.eval_finsetSum]
          simp only [Polynomial.eval_mul, Polynomial.eval_C, ite_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
        rw [hsingle]
        ring
  simpa using hgen σ 0

/-- Embed a univariate polynomial `p : Polynomial F` into variable `i` of `MvPolynomial (Fin k) F`. -/
noncomputable def polyInVar {F : Type} [Field F] {k : ℕ} (i : Fin k)
    (p : Polynomial F) : MvPolynomial (Fin k) F :=
  Polynomial.aeval (MvPolynomial.X i) p

/-- Evaluation of `polyInVar i p` at point `r : Fin k → F` equals `p.eval (r i)`. -/
@[simp] theorem eval_polyInVar {F : Type} [Field F] {k : ℕ} (i : Fin k)
    (p : Polynomial F) (r : Fin k → F) :
    MvPolynomial.eval r (polyInVar i p) = p.eval (r i) := by
  unfold polyInVar
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | monomial n a => simp [Polynomial.aeval_monomial, MvPolynomial.eval_X, Polynomial.eval_monomial]

/-- Coordinate degree of `polyInVar i p`: at most `p.natDegree` in coordinate `i`, and `0` in
every coordinate `j ≠ i`. -/
theorem degreeOf_polyInVar_le {F : Type} [Field F] {k : ℕ} (i j : Fin k)
    (p : Polynomial F) :
    (polyInVar i p).degreeOf j ≤ if j = i then p.natDegree else 0 := by
  unfold polyInVar
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p, map_sum]
  refine degreeOf_sum_le j _ _ _ fun d hd => ?_
  have hd_le : d ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  simp only [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, map_pow, Polynomial.aeval_X]
  refine le_trans (MvPolynomial.degreeOf_mul_le j _ _) ?_
  have hC : (MvPolynomial.C (p.coeff d) : MvPolynomial (Fin k) F).degreeOf j = 0 := by
    simp [MvPolynomial.degreeOf_C]
  have hX : ((MvPolynomial.X i : MvPolynomial (Fin k) F) ^ d).degreeOf j ≤
      if j = i then d else 0 := by
    clear hd hd_le hC
    induction d with
    | zero => simp
    | succ d ih =>
        rw [pow_succ]
        refine le_trans (MvPolynomial.degreeOf_mul_le j _ _) ?_
        by_cases hji : j = i
        · subst hji
          have h1 : (MvPolynomial.X j : MvPolynomial (Fin k) F).degreeOf j = 1 := by
            simp [MvPolynomial.degreeOf_X]
          simp only [↓reduceIte] at ih ⊢
          rw [h1]
          exact Nat.add_le_add_right ih 1
        · have h1 : (MvPolynomial.X i : MvPolynomial (Fin k) F).degreeOf j = 0 := by
            simp [MvPolynomial.degreeOf_X, hji]
          simp only [hji, ↓reduceIte] at ih ⊢
          rw [h1, add_zero]
          exact ih
  rw [hC, zero_add]
  refine le_trans hX ?_
  split_ifs <;> omega

/-- Multivariate `k`-dimensional Lagrange basis polynomial `δ_{u}(X₁, ..., X_k)` (CGT '20 Eq. 1). -/
noncomputable def mvLagrangeBasis {F : Type} [Field F] [DecidableEq F] {k : ℕ}
    {dims : Fin k → ℕ} (ι : ∀ i : Fin k, Fin (dims i) → F)
    (u : ∀ i : Fin k, Fin (dims i)) : MvPolynomial (Fin k) F :=
  ∏ i : Fin k, polyInVar i (lagrangeBasis (ι i) (u i))

/-- Exact grid evaluation of `mvLagrangeBasis`: equals `1` at `u` and `0` at every `v ≠ u`. -/
theorem mvLagrangeBasis_eval_grid {F : Type} [Field F] [DecidableEq F] {k : ℕ}
    {dims : Fin k → ℕ} {ι : ∀ i : Fin k, Fin (dims i) → F}
    (hι : ∀ i, Function.Injective (ι i)) (u v : ∀ i : Fin k, Fin (dims i)) :
    MvPolynomial.eval (fun i => ι i (v i)) (mvLagrangeBasis ι u) = if v = u then 1 else 0 := by
  unfold mvLagrangeBasis
  rw [map_prod]
  simp only [eval_polyInVar, lagrangeBasis_eval_fin (hι _)]
  by_cases hvu : v = u
  · subst hvu
    simp
  · simp only [hvu, ↓reduceIte]
    have hex : ∃ i : Fin k, v i ≠ u i := by
      by_contra hall
      push Not at hall
      exact hvu (funext hall)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hi]

/-- Coordinate degree bound `(mvLagrangeBasis ι u).degreeOf j ≤ dims j - 1`. -/
theorem mvLagrangeBasis_degreeOf_le {F : Type} [Field F] [DecidableEq F] {k : ℕ}
    {dims : Fin k → ℕ} (ι : ∀ i : Fin k, Fin (dims i) → F)
    (u : ∀ i : Fin k, Fin (dims i)) (j : Fin k) :
    (mvLagrangeBasis ι u).degreeOf j ≤ dims j - 1 := by
  unfold mvLagrangeBasis
  refine le_trans (degreeOf_prod_le j _ _) ?_
  calc ∑ i : Fin k, (polyInVar i (lagrangeBasis (ι i) (u i))).degreeOf j
      ≤ ∑ i : Fin k, if j = i then (lagrangeBasis (ι i) (u i)).natDegree else 0 :=
          Finset.sum_le_sum fun i _ => degreeOf_polyInVar_le i j _
    _ = (lagrangeBasis (ι j) (u j)).natDegree := by simp
    _ ≤ dims j - 1 := lagrangeBasis_natDegree_le (ι j) (u j)

/-- Multivariate `k`-dimensional low-degree extension `f̃(X₁, ..., X_k)` of `f`. -/
noncomputable def mvLde {F : Type} [Field F] [DecidableEq F] {k : ℕ}
    {dims : Fin k → ℕ} (ι : ∀ i : Fin k, Fin (dims i) → F)
    (f : (∀ i : Fin k, Fin (dims i)) → F) : MvPolynomial (Fin k) F :=
  ∑ u : ∀ i : Fin k, Fin (dims i), MvPolynomial.C (f u) * mvLagrangeBasis ι u

/-- `mvLde ι f` agrees identically with `f` at every grid point `fun i => ι i (v i)`. -/
@[simp] theorem mvLde_eval_grid {F : Type} [Field F] [DecidableEq F] {k : ℕ}
    {dims : Fin k → ℕ} {ι : ∀ i : Fin k, Fin (dims i) → F}
    (hι : ∀ i, Function.Injective (ι i)) (f : (∀ i : Fin k, Fin (dims i)) → F)
    (v : ∀ i : Fin k, Fin (dims i)) :
    MvPolynomial.eval (fun i => ι i (v i)) (mvLde ι f) = f v := by
  unfold mvLde
  rw [map_sum]
  simp only [map_mul, MvPolynomial.eval_C, mvLagrangeBasis_eval_grid hι, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Coordinate degree bound `(mvLde ι f).degreeOf j ≤ dims j - 1`. -/
theorem mvLde_degreeOf_le {F : Type} [Field F] [DecidableEq F] {k : ℕ}
    {dims : Fin k → ℕ} (ι : ∀ i : Fin k, Fin (dims i) → F)
    (f : (∀ i : Fin k, Fin (dims i)) → F) (j : Fin k) :
    (mvLde ι f).degreeOf j ≤ dims j - 1 := by
  unfold mvLde
  refine degreeOf_sum_le j _ _ _ fun u _ => ?_
  refine le_trans (MvPolynomial.degreeOf_mul_le j _ _) ?_
  simp only [MvPolynomial.degreeOf_C, zero_add]
  exact mvLagrangeBasis_degreeOf_le ι u j

/-- Total degree bound `(mvLde ι f).totalDegree ≤ ∑ i, (dims i - 1)`. -/
theorem mvLde_totalDegree_le {F : Type} [Field F] [DecidableEq F] {k : ℕ}
    {dims : Fin k → ℕ} (ι : ∀ i : Fin k, Fin (dims i) → F)
    (f : (∀ i : Fin k, Fin (dims i)) → F) :
    (mvLde ι f).totalDegree ≤ ∑ i : Fin k, (dims i - 1) :=
  le_trans (totalDegree_le_sum_degreeOf _) (Finset.sum_le_sum fun i _ => mvLde_degreeOf_le ι f i)

/-- Linearity of `mvLde` under pointwise addition. -/
theorem mvLde_add {F : Type} [Field F] [DecidableEq F] {k : ℕ}
    {dims : Fin k → ℕ} (ι : ∀ i : Fin k, Fin (dims i) → F)
    (f g : (∀ i : Fin k, Fin (dims i)) → F) :
    mvLde ι (fun u => f u + g u) = mvLde ι f + mvLde ι g := by
  unfold mvLde
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_add, add_mul]

/-- `mvLde` of the zero array is `0`. -/
@[simp] theorem mvLde_zero {F : Type} [Field F] [DecidableEq F] {k : ℕ}
    {dims : Fin k → ℕ} (ι : ∀ i : Fin k, Fin (dims i) → F) :
    mvLde ι (fun _ => (0 : F)) = 0 := by
  simp [mvLde]

/-- **Inline `Fact 1` (Multivariate Streaming LDE Evaluation Update, CGT '20 Eq. 2):**
Given `r ∈ F^k` and any turnstile update stream `σ` on a `k`-dimensional array, updating a single
field register by `Δ · δ_u(r)` on each update computes `mvLde ι (freqOfStream σ)` evaluated at `r`
in `O(1)` field elements (`O(log |F|)` bits) and `O(k)` coordinate factors per update. -/
theorem fact1_mvLde_stream_eval {F : Type} [Field F] [DecidableEq F] {k : ℕ}
    {dims : Fin k → ℕ} (ι : ∀ i : Fin k, Fin (dims i) → F)
    (σ : TurnstileStream (∀ i : Fin k, Fin (dims i))) (r : Fin k → F) :
    σ.foldl (fun acc p => acc + (p.2 : F) * MvPolynomial.eval r (mvLagrangeBasis ι p.1)) 0 =
      MvPolynomial.eval r (mvLde ι (fun u => (freqOfStream σ u : F))) := by
  have hgen : ∀ (l : TurnstileStream (∀ i : Fin k, Fin (dims i))) (init : F),
      l.foldl (fun acc p => acc + (p.2 : F) * MvPolynomial.eval r (mvLagrangeBasis ι p.1)) init =
        init + MvPolynomial.eval r (mvLde ι (fun u => (freqOfStream l u : F))) := by
    intro l
    induction l with
    | nil =>
        intro init
        simp [freqOfStream, mvLde_zero]
    | cons p ps ih =>
        intro init
        simp only [List.foldl_cons, ih]
        have hstep : (fun u => (freqOfStream (p :: ps) u : F)) =
            (fun u => (if p.1 = u then (p.2 : F) else 0) + (freqOfStream ps u : F)) := by
          funext u
          simp only [freqOfStream_cons, Int.cast_add]
          split_ifs <;> simp
        rw [hstep, mvLde_add, map_add]
        have hsingle : MvPolynomial.eval r (mvLde ι (fun u => if p.1 = u then (p.2 : F) else 0)) =
            (p.2 : F) * MvPolynomial.eval r (mvLagrangeBasis ι p.1) := by
          unfold mvLde
          rw [map_sum]
          simp only [map_mul, MvPolynomial.eval_C, ite_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
        rw [hsingle]
        ring
  simpa using hgen σ 0

/-- Bivariate low-degree extension `f̃(X₀, X₁)` of a 2D array `f : Fin m₀ → Fin m₁ → F` over
coordinate grids `ι₀` and `ι₁`. -/
noncomputable def bivarLde {F : Type} [Field F] [DecidableEq F] {m₀ m₁ : ℕ}
    (ι₀ : Fin m₀ → F) (ι₁ : Fin m₁ → F) (f : Fin m₀ → Fin m₁ → F) : MvPolynomial (Fin 2) F :=
  ∑ u₀ : Fin m₀, ∑ u₁ : Fin m₁,
    MvPolynomial.C (f u₀ u₁) *
      polyInVar 0 (lagrangeBasis ι₀ u₀) * polyInVar 1 (lagrangeBasis ι₁ u₁)

/-- Exact grid evaluation of `bivarLde` at `![ι₀ v₀, ι₁ v₁]`. -/
@[simp] theorem bivarLde_eval_grid {F : Type} [Field F] [DecidableEq F] {m₀ m₁ : ℕ}
    {ι₀ : Fin m₀ → F} {ι₁ : Fin m₁ → F}
    (hι₀ : Function.Injective ι₀) (hι₁ : Function.Injective ι₁)
    (f : Fin m₀ → Fin m₁ → F) (v₀ : Fin m₀) (v₁ : Fin m₁) :
    MvPolynomial.eval ![ι₀ v₀, ι₁ v₁] (bivarLde ι₀ ι₁ f) = f v₀ v₁ := by
  unfold bivarLde
  simp only [map_sum, map_mul, MvPolynomial.eval_C, eval_polyInVar, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, lagrangeBasis_eval_fin hι₀,
    lagrangeBasis_eval_fin hι₁]
  simp [mul_ite, ite_mul]

/-- Evaluation of `bivarLde` at an arbitrary point `r : Fin 2 → F`. -/
theorem bivarLde_eval {F : Type} [Field F] [DecidableEq F] {m₀ m₁ : ℕ}
    (ι₀ : Fin m₀ → F) (ι₁ : Fin m₁ → F) (f : Fin m₀ → Fin m₁ → F) (r : Fin 2 → F) :
    MvPolynomial.eval r (bivarLde ι₀ ι₁ f) =
      ∑ u₀ : Fin m₀, ∑ u₁ : Fin m₁,
        f u₀ u₁ * (lagrangeBasis ι₀ u₀).eval (r 0) * (lagrangeBasis ι₁ u₁).eval (r 1) := by
  unfold bivarLde
  simp [map_sum, map_mul, MvPolynomial.eval_C, eval_polyInVar]

/-- Coordinate degree bounds for `bivarLde`: `deg₀ ≤ m₀ - 1` and `deg₁ ≤ m₁ - 1`. -/
theorem bivarLde_degreeOf_le {F : Type} [Field F] [DecidableEq F] {m₀ m₁ : ℕ}
    (ι₀ : Fin m₀ → F) (ι₁ : Fin m₁ → F) (f : Fin m₀ → Fin m₁ → F) :
    (bivarLde ι₀ ι₁ f).degreeOf 0 ≤ m₀ - 1 ∧ (bivarLde ι₀ ι₁ f).degreeOf 1 ≤ m₁ - 1 := by
  constructor
  · unfold bivarLde
    refine degreeOf_sum_le 0 _ _ _ fun u₀ _ => degreeOf_sum_le 0 _ _ _ fun u₁ _ => ?_
    refine le_trans (MvPolynomial.degreeOf_mul_le 0 _ _) ?_
    refine le_trans (Nat.add_le_add (MvPolynomial.degreeOf_mul_le 0 _ _)
      (degreeOf_polyInVar_le 1 0 _)) ?_
    simp only [MvPolynomial.degreeOf_C, zero_add, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte,
      add_zero]
    exact le_trans (degreeOf_polyInVar_le 0 0 _) (by simpa using lagrangeBasis_natDegree_le ι₀ u₀)
  · unfold bivarLde
    refine degreeOf_sum_le 1 _ _ _ fun u₀ _ => degreeOf_sum_le 1 _ _ _ fun u₁ _ => ?_
    refine le_trans (MvPolynomial.degreeOf_mul_le 1 _ _) ?_
    refine le_trans (Nat.add_le_add (MvPolynomial.degreeOf_mul_le 1 _ _)
      (degreeOf_polyInVar_le 1 1 _)) ?_
    have h0 : (polyInVar (0 : Fin 2) (lagrangeBasis ι₀ u₀)).degreeOf (1 : Fin 2) ≤ 0 := by
      simpa using degreeOf_polyInVar_le (0 : Fin 2) (1 : Fin 2) (lagrangeBasis ι₀ u₀)
    have h1 := lagrangeBasis_natDegree_le ι₁ u₁
    simp only [MvPolynomial.degreeOf_C, zero_add, ↓reduceIte] at h0 ⊢
    omega

end CharacteristicAndLagrange

/-! ## Section 3: Order-Independent Polynomial Fingerprinting (Univariate & Bivariate) -/

section Fingerprinting

/-- Univariate polynomial fingerprint `ϕ_a(X) = ∑_{j ∈ Fin N} a_j · X^{j + 1}` (CGT '20 §1.5). -/
noncomputable def polyFingerprint {F : Type} [Field F] {N : ℕ} (a : Fin N → F) : Polynomial F :=
  ∑ j : Fin N, Polynomial.C (a j) * Polynomial.X ^ (j.val + 1)

/-- Degree bound `(polyFingerprint a).natDegree ≤ N`. -/
theorem polyFingerprint_natDegree_le {F : Type} [Field F] {N : ℕ} (a : Fin N → F) :
    (polyFingerprint a).natDegree ≤ N := by
  unfold polyFingerprint
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  rw [Polynomial.natDegree_X_pow]
  exact j.isLt

/-- Exact coefficient extraction: `(polyFingerprint a).coeff (j + 1) = a j`. -/
theorem polyFingerprint_coeff {F : Type} [Field F] {N : ℕ} (a : Fin N → F) (j : Fin N) :
    (polyFingerprint a).coeff (j.val + 1) = a j := by
  unfold polyFingerprint
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ i : Fin N,
      (Polynomial.C (a i) * Polynomial.X ^ (i.val + 1)).coeff (j.val + 1) =
        if i = j then a j else 0 := by
    intro i
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hij : i = j
    · subst hij; simp
    · have hval : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
      simp [hij, hval]
  simp [hterm]

/-- **Exact Fingerprint Injectivity (`polyFingerprint_eq_iff`):**
Two vectors `a, b : Fin N → F` have equal fingerprint polynomials if and only if `a = b`. -/
theorem polyFingerprint_eq_iff {F : Type} [Field F] {N : ℕ} (a b : Fin N → F) :
    polyFingerprint a = polyFingerprint b ↔ a = b := by
  constructor
  · intro h
    funext j
    have hc := congrArg (fun p => p.coeff (j.val + 1)) h
    simpa [polyFingerprint_coeff] using hc
  · rintro rfl; rfl

/-- Linearity of `polyFingerprint` under pointwise addition. -/
theorem polyFingerprint_add {F : Type} [Field F] {N : ℕ} (a b : Fin N → F) :
    polyFingerprint (fun j => a j + b j) = polyFingerprint a + polyFingerprint b := by
  unfold polyFingerprint
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, add_mul]

/-- Order-independent streaming evaluation of `polyFingerprint` in `1` field register:
processing turnstile updates `(j, Δ)` via `acc ← acc + Δ · r^{j + 1}` evaluates
`(polyFingerprint (freqOfStream σ)).eval r`. -/
theorem polyFingerprint_stream_eval {F : Type} [Field F] {N : ℕ}
    (σ : TurnstileStream (Fin N)) (r : F) :
    σ.foldl (fun acc p => acc + (p.2 : F) * r ^ (p.1.val + 1)) 0 =
      (polyFingerprint (fun j => (freqOfStream σ j : F))).eval r := by
  have hgen : ∀ (l : TurnstileStream (Fin N)) (init : F),
      l.foldl (fun acc p => acc + (p.2 : F) * r ^ (p.1.val + 1)) init =
        init + (polyFingerprint (fun j => (freqOfStream l j : F))).eval r := by
    intro l
    induction l with
    | nil =>
        intro init
        simp [freqOfStream, polyFingerprint]
    | cons p ps ih =>
        intro init
        simp only [List.foldl_cons, ih]
        have hstep : (fun j => (freqOfStream (p :: ps) j : F)) =
            (fun j => (if p.1 = j then (p.2 : F) else 0) + (freqOfStream ps j : F)) := by
          funext j
          simp only [freqOfStream_cons, Int.cast_add]
          split_ifs <;> simp
        rw [hstep, polyFingerprint_add, Polynomial.eval_add]
        have hsingle : (polyFingerprint (fun j => if p.1 = j then (p.2 : F) else 0)).eval r =
            (p.2 : F) * r ^ (p.1.val + 1) := by
          unfold polyFingerprint
          rw [Polynomial.eval_finsetSum]
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [hsingle]
        ring
  simpa using hgen σ 0

/-- **Fingerprint Soundness (`polyFingerprint_soundness`):**
If `a ≠ b : Fin N → F`, then `(polyFingerprint a).eval r = (polyFingerprint b).eval r` holds for
at most `N` random points `r ∈ F`. -/
theorem polyFingerprint_soundness {F : Type} [Field F] [Fintype F] [DecidableEq F] {N : ℕ}
    {a b : Fin N → F} (hne : a ≠ b) :
    (Finset.univ.filter fun r : F =>
      (polyFingerprint a).eval r = (polyFingerprint b).eval r).card ≤ N :=
  univariate_agree_count_le (fun h => hne ((polyFingerprint_eq_iff a b).mp h))
    (polyFingerprint_natDegree_le a) (polyFingerprint_natDegree_le b)

/-- Bivariate polynomial fingerprint `ϕ_B(X, Y) = ∑_{i, d} B(i, d) · X^{i + 1} · Y^{d + 1}`
(used for radius-ball family fingerprinting `ϕ_B(β₁, β₂)` in CGT '20 §5.1). -/
noncomputable def bivarFingerprint {F : Type} [Field F] {n D : ℕ}
    (B : Fin n → Fin D → F) : MvPolynomial (Fin 2) F :=
  ∑ i : Fin n, ∑ d : Fin D,
    MvPolynomial.C (B i d) *
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) ^ (i.val + 1) *
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) ^ (d.val + 1)

-- Monomial basis vector `(i + 1, d + 1)` in `Fin 2 →₀ ℕ`.
private noncomputable def bivarMono (i d : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (i + 1) + Finsupp.single 1 (d + 1)

private theorem bivarMono_inj {i₁ d₁ i₂ d₂ : ℕ} (h : bivarMono i₁ d₁ = bivarMono i₂ d₂) :
    i₁ = i₂ ∧ d₁ = d₂ := by
  have h0 := congrArg (fun f => f 0) h
  have h1 := congrArg (fun f => f 1) h
  simp only [bivarMono, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), add_zero, zero_add] at h0 h1
  exact ⟨by omega, by omega⟩

/-- Exact coefficient extraction for `bivarFingerprint`. -/
theorem bivarFingerprint_coeff {F : Type} [Field F] {n D : ℕ}
    (B : Fin n → Fin D → F) (i : Fin n) (d : Fin D) :
    (bivarFingerprint B).coeff (bivarMono i.val d.val) = B i d := by
  unfold bivarFingerprint
  simp only [MvPolynomial.coeff_sum]
  have hterm : ∀ (i' : Fin n) (d' : Fin D),
      (MvPolynomial.C (B i' d') *
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) ^ (i'.val + 1) *
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) ^ (d'.val + 1)).coeff
        (bivarMono i.val d.val) =
      if i' = i ∧ d' = d then B i d else 0 := by
    intro i' d'
    have hmon : MvPolynomial.C (B i' d') *
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) ^ (i'.val + 1) *
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) ^ (d'.val + 1) =
        MvPolynomial.monomial (bivarMono i'.val d'.val) (B i' d') := by
      have hX0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) F) ^ (i'.val + 1) =
          MvPolynomial.monomial (Finsupp.single 0 (i'.val + 1)) 1 := by
        rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single,
          smul_eq_mul, mul_one]
      have hX1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) F) ^ (d'.val + 1) =
          MvPolynomial.monomial (Finsupp.single 1 (d'.val + 1)) 1 := by
        rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single,
          smul_eq_mul, mul_one]
      rw [hX0, hX1, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one,
        bivarMono]
    rw [hmon, MvPolynomial.coeff_monomial]
    by_cases hEq : i' = i ∧ d' = d
    · rcases hEq with ⟨rfl, rfl⟩; simp
    · have hne : bivarMono i'.val d'.val ≠ bivarMono i.val d.val := by
        intro h
        rcases bivarMono_inj h with ⟨hi, hd⟩
        exact hEq ⟨Fin.ext hi, Fin.ext hd⟩
      simp [hEq, hne]
  simp only [hterm]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun d' _ => ?_
    simp [hi']
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Exact Bivariate Fingerprint Injectivity (`bivarFingerprint_eq_iff`):**
`bivarFingerprint B₁ = bivarFingerprint B₂ ↔ B₁ = B₂`. -/
theorem bivarFingerprint_eq_iff {F : Type} [Field F] {n D : ℕ}
    (B₁ B₂ : Fin n → Fin D → F) :
    bivarFingerprint B₁ = bivarFingerprint B₂ ↔ B₁ = B₂ := by
  constructor
  · intro h
    funext i d
    have hc := congrArg (fun P => P.coeff (bivarMono i.val d.val)) h
    simpa [bivarFingerprint_coeff] using hc
  · rintro rfl; rfl

/-- Total degree bound `(bivarFingerprint B).totalDegree ≤ n + D`. -/
theorem bivarFingerprint_totalDegree_le {F : Type} [Field F] {n D : ℕ}
    (B : Fin n → Fin D → F) :
    (bivarFingerprint B).totalDegree ≤ n + D := by
  unfold bivarFingerprint
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun d _ => ?_)
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  refine le_trans (Nat.add_le_add (MvPolynomial.totalDegree_mul _ _)
    (MvPolynomial.totalDegree_pow _ _)) ?_
  refine le_trans (Nat.add_le_add (Nat.add_le_add (le_of_eq (MvPolynomial.totalDegree_C _))
    (MvPolynomial.totalDegree_pow _ _)) (le_refl _)) ?_
  simp only [MvPolynomial.totalDegree_X, mul_one, zero_add]
  have hi : i.val + 1 ≤ n := i.isLt
  have hd : d.val + 1 ≤ D := d.isLt
  omega

/-- **Bivariate Fingerprint Soundness (`bivarFingerprint_soundness`):**
Distinct tables `B₁ ≠ B₂ : Fin n → Fin D → F` collide on at most `(n + D) * |F|` random pairs
`(β₁, β₂) ∈ F²`. -/
theorem bivarFingerprint_soundness {F : Type} [Field F] [Fintype F] [DecidableEq F] {n D : ℕ}
    {B₁ B₂ : Fin n → Fin D → F} (hne : B₁ ≠ B₂) :
    (Finset.univ.filter fun r : Fin 2 → F =>
      MvPolynomial.eval r (bivarFingerprint B₁) =
        MvPolynomial.eval r (bivarFingerprint B₂)).card ≤ (n + D) * Fintype.card F :=
  bivar_agree_count_le (fun h => hne ((bivarFingerprint_eq_iff B₁ B₂).mp h))
    (bivarFingerprint_totalDegree_le B₁) (bivarFingerprint_totalDegree_le B₂)

end Fingerprinting

/-! ## Section 4: Inline Repaired `Fact 3` (`[h, v]` `Intersection` & `Subset` Schemes) -/

section InlineFact3

/-- Interleaved turnstile stream item for `Fact 3` over reshaped universe `Fin h × Fin v`:
`false` tags an update to set/vector `S`, `true` tags an update to set/vector `T`. -/
abbrev Fact3Item (h v : ℕ) := Bool × Fin h × Fin v × ℤ

/-- Frequency table of stream `S` (`tag = false`) in an interleaved `Fact 3` stream. -/
def fact3FreqS {h v : ℕ} (σ : List (Fact3Item h v)) (x : Fin h) (y : Fin v) : ℤ :=
  (σ.map fun it => if !it.1 ∧ it.2.1 = x ∧ it.2.2.1 = y then it.2.2.2 else 0).sum

/-- Frequency table of stream `T` (`tag = true`) in an interleaved `Fact 3` stream. -/
def fact3FreqT {h v : ℕ} (σ : List (Fact3Item h v)) (x : Fin h) (y : Fin v) : ℤ :=
  (σ.map fun it => if it.1 ∧ it.2.1 = x ∧ it.2.2.1 = y then it.2.2.2 else 0).sum

/-- Exact inner product / intersection size `∑_{x, y} f_S(x, y) · f_T(x, y)` in `F`. -/
def fact3InnerProd (F : Type) [Field F] {h v : ℕ} (σ : List (Fact3Item h v)) : F :=
  ∑ x : Fin h, ∑ y : Fin v, (fact3FreqS σ x y : F) * (fact3FreqT σ x y : F)

/-- Exact univariate sum-check polynomial `p(X) = ∑_{y ∈ Fin v} f̃_S(X, y) · f̃_T(X, y)` for
`Fact 3` `Intersection`. -/
noncomputable def fact3InterPoly (F : Type) [Field F] [DecidableEq F] {h v : ℕ}
    (σ : List (Fact3Item h v)) : Polynomial F :=
  ∑ y : Fin v,
    lde1D (finCast F h) (fun x => (fact3FreqS σ x y : F)) *
    lde1D (finCast F h) (fun x => (fact3FreqT σ x y : F))

/-- Degree bound `(fact3InterPoly F σ).natDegree ≤ 2 * (h - 1)`. -/
theorem fact3InterPoly_natDegree_le (F : Type) [Field F] [DecidableEq F] {h v : ℕ}
    (σ : List (Fact3Item h v)) :
    (fact3InterPoly F σ).natDegree ≤ 2 * (h - 1) := by
  unfold fact3InterPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun y _ => ?_
  refine le_trans (Polynomial.natDegree_mul_le) ?_
  have h1 := lde1D_natDegree_le (finCast F h) (fun x => (fact3FreqS σ x y : F))
  have h2 := lde1D_natDegree_le (finCast F h) (fun x => (fact3FreqT σ x y : F))
  omega

/-- Exact sum-check identity: `∑_{x ∈ Fin h} p(x) = fact3InnerProd F σ`. -/
theorem fact3InterPoly_sum_eq (F : Type) [Field F] [DecidableEq F] {h v : ℕ}
    (hh : h ≤ ringChar F) (σ : List (Fact3Item h v)) :
    ∑ x : Fin h, (fact3InterPoly F σ).eval (finCast F h x) = fact3InnerProd F σ := by
  unfold fact3InterPoly fact3InnerProd
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul,
    lde1D_eval_fin (finCast_injective hh)]

/-- Verifier state for inline `Fact 3` (`2 * v` field elements): maintains `f̃_S(r, y)` and
`f̃_T(r, y)` for all `y ∈ Fin v`. -/
structure Fact3State (F : Type) (v : ℕ) where
  -- Running LDE evaluation `f̃_S(r, y)` for each column `y ∈ Fin v`.
  sketchS : Fin v → F
  -- Running LDE evaluation `f̃_T(r, y)` for each column `y ∈ Fin v`.
  sketchT : Fin v → F

/-- Single-item update of `Fact3State` using inline `Fact 1`. -/
noncomputable def fact3Step {F : Type} [Field F] [DecidableEq F] {h v : ℕ}
    (r : F) (st : Fact3State F v) (it : Fact3Item h v) : Fact3State F v :=
  let δ := (lagrangeBasis (finCast F h) it.2.1).eval r
  let col := it.2.2.1
  let Δ := (it.2.2.2 : F)
  if !it.1 then
    { st with sketchS := fun y => st.sketchS y + if y = col then Δ * δ else 0 }
  else
    { st with sketchT := fun y => st.sketchT y + if y = col then Δ * δ else 0 }

/-- Streaming invariant for `fact3Step`: after processing `σ`, `sketchS y = f̃_S(r, y)` and
`sketchT y = f̃_T(r, y)` for every `y ∈ Fin v`. -/
theorem fact3_stream_invariant {F : Type} [Field F] [DecidableEq F] {h v : ℕ}
    (r : F) (σ : List (Fact3Item h v)) :
    let st := σ.foldl (fact3Step r) ⟨fun _ => 0, fun _ => 0⟩
    (∀ y : Fin v, st.sketchS y = (lde1D (finCast F h) (fun x => (fact3FreqS σ x y : F))).eval r) ∧
    (∀ y : Fin v, st.sketchT y = (lde1D (finCast F h) (fun x => (fact3FreqT σ x y : F))).eval r) := by
  have hgen : ∀ (l : List (Fact3Item h v)) (st : Fact3State F v),
      (∀ y : Fin v, (l.foldl (fact3Step r) st).sketchS y =
        st.sketchS y + (lde1D (finCast F h) (fun x => (fact3FreqS l x y : F))).eval r) ∧
      (∀ y : Fin v, (l.foldl (fact3Step r) st).sketchT y =
        st.sketchT y + (lde1D (finCast F h) (fun x => (fact3FreqT l x y : F))).eval r) := by
    intro l
    induction l with
    | nil =>
        intro st
        simp [fact3FreqS, fact3FreqT, lde1D_zero]
    | cons it rest ih =>
        intro st
        rcases ih (fact3Step r st it) with ⟨ihS, ihT⟩
        constructor
        · intro y
          simp only [List.foldl_cons, ihS]
          have hfreq : (fun x => (fact3FreqS (it :: rest) x y : F)) =
              (fun x => (if !it.1 ∧ it.2.1 = x ∧ it.2.2.1 = y then (it.2.2.2 : F) else 0) +
                (fact3FreqS rest x y : F)) := by
            funext x
            simp only [fact3FreqS, List.map_cons, List.sum_cons, Int.cast_add]
            split_ifs <;> simp
          rw [hfreq, lde1D_add, Polynomial.eval_add]
          have hsingle : (lde1D (finCast F h)
              (fun x => if !it.1 ∧ it.2.1 = x ∧ it.2.2.1 = y then (it.2.2.2 : F) else 0)).eval r =
              if !it.1 then (if y = it.2.2.1 then (it.2.2.2 : F) *
                (lagrangeBasis (finCast F h) it.2.1).eval r else 0) else 0 := by
            unfold lde1D
            rw [Polynomial.eval_finsetSum]
            by_cases htag : !it.1
            · by_cases hy : y = it.2.2.1
              · subst hy
                simp only [htag, true_and, and_true, Polynomial.eval_mul, Polynomial.eval_C,
                  ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
              · have hne : it.2.2.1 ≠ y := Ne.symm hy
                simp [htag, hy, hne]
            · simp [htag]
          rw [hsingle]
          cases htag : it.1 <;> by_cases hy : y = it.2.2.1 <;>
            (simp [fact3Step, htag, hy]; try ring)
        · intro y
          simp only [List.foldl_cons, ihT]
          have hfreq : (fun x => (fact3FreqT (it :: rest) x y : F)) =
              (fun x => (if it.1 ∧ it.2.1 = x ∧ it.2.2.1 = y then (it.2.2.2 : F) else 0) +
                (fact3FreqT rest x y : F)) := by
            funext x
            simp only [fact3FreqT, List.map_cons, List.sum_cons, Int.cast_add]
            split_ifs <;> simp
          rw [hfreq, lde1D_add, Polynomial.eval_add]
          have hsingle : (lde1D (finCast F h)
              (fun x => if it.1 ∧ it.2.1 = x ∧ it.2.2.1 = y then (it.2.2.2 : F) else 0)).eval r =
              if !it.1 then 0 else (if y = it.2.2.1 then (it.2.2.2 : F) *
                (lagrangeBasis (finCast F h) it.2.1).eval r else 0) := by
            unfold lde1D
            rw [Polynomial.eval_finsetSum]
            by_cases htag : it.1
            · by_cases hy : y = it.2.2.1
              · subst hy
                simp only [htag, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and, and_true,
                  Polynomial.eval_mul, Polynomial.eval_C, ite_mul, zero_mul, Finset.sum_ite_eq,
                  Finset.mem_univ]
              · have hne : it.2.2.1 ≠ y := Ne.symm hy
                simp [htag, hy, hne]
            · simp [htag]
          rw [hsingle]
          cases htag : it.1 <;> by_cases hy : y = it.2.2.1 <;>
            (simp [fact3Step, htag, hy]; try ring)
  have h0 := hgen σ ⟨fun _ => 0, fun _ => 0⟩
  simpa using h0

/-- **Inline `Fact 3` (`Intersection` `[h, v]`-Scheme, `h * v ≥ N`):**
Verifier stores `2 * v` field elements (`vcost = 2 * v`), Prover sends `p̂` of degree
`≤ 2 * (h - 1)` (`hcost = 2 * h - 1` coefficients). -/
noncomputable def fact3IntersectionScheme (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (h v : ℕ) : AnnotatedScheme (Fact3Item h v) (Fact3State F v) (Polynomial F) F F where
  hcost := 2 * (h - 1) + 1
  vcost := 2 * v
  init _ := ⟨fun _ => 0, fun _ => 0⟩
  step r st it := fact3Step r st it
  verify r st phat :=
    if phat.natDegree ≤ 2 * (h - 1) ∧ phat.eval r = ∑ y : Fin v, st.sketchS y * st.sketchT y then
      some (∑ x : Fin h, phat.eval (finCast F h x))
    else none

/-- Unfolded evaluation of `fact3IntersectionScheme`. -/
theorem fact3IntersectionScheme_eval (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {h v : ℕ} (r : F) (σ : List (Fact3Item h v)) (phat : Polynomial F) :
    (fact3IntersectionScheme F h v).eval r σ phat =
      if phat.natDegree ≤ 2 * (h - 1) ∧ phat.eval r = (fact3InterPoly F σ).eval r then
        some (∑ x : Fin h, phat.eval (finCast F h x))
      else none := by
  have hinv := fact3_stream_invariant (F := F) r σ
  have hpe : (fact3InterPoly F σ).eval r =
      ∑ y : Fin v, ((fact3IntersectionScheme F h v).summary r σ).sketchS y *
        ((fact3IntersectionScheme F h v).summary r σ).sketchT y := by
    unfold fact3InterPoly
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    change _ = (σ.foldl (fact3Step r) ⟨fun _ => 0, fun _ => 0⟩).sketchS y *
      (σ.foldl (fact3Step r) ⟨fun _ => 0, fun _ => 0⟩).sketchT y
    rw [hinv.1 y, hinv.2 y]
  change (if phat.natDegree ≤ 2 * (h - 1) ∧
      phat.eval r = ∑ y : Fin v, ((fact3IntersectionScheme F h v).summary r σ).sketchS y *
        ((fact3IntersectionScheme F h v).summary r σ).sketchT y then
      some (∑ x : Fin h, phat.eval (finCast F h x)) else none) = _
  rw [← hpe]

/-- **Correctness of Inline `Fact 3` `Intersection` Scheme (`fact3_intersection_scheme_solves`):**
For any `h ≤ ringChar F` and `v`, `fact3IntersectionScheme F h v` computes `fact3InnerProd F σ`
with perfect completeness (`ε_c = 0`), soundness error at most `2 * (h - 1) / |F|`,
`hcost = 2 * (h - 1) + 1 = O(h)`, and `vcost = 2 * v = O(v)`. -/
theorem fact3_intersection_scheme_solves (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {h v : ℕ} (hh : h ≤ ringChar F) :
    (fact3IntersectionScheme F h v).SolvesOn (fun _ => True)
      (fact3InnerProd F) (fact3InterPoly F) (2 * (h - 1)) := by
  constructor
  · intro σ _ r
    rw [fact3IntersectionScheme_eval]
    simp only [fact3InterPoly_natDegree_le, and_self, ↓reduceIte, fact3InterPoly_sum_eq F hh σ]
  · intro σ _ phat
    by_cases hdeg : phat.natDegree ≤ 2 * (h - 1)
    · by_cases heq : phat = fact3InterPoly F σ
      · subst heq
        have hempty : (fact3IntersectionScheme F h v).badCoins (fact3InnerProd F) σ
            (fact3InterPoly F σ) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro r hr
          simp only [AnnotatedScheme.badCoins, Finset.mem_filter, Finset.mem_univ, true_and,
            fact3IntersectionScheme_eval, fact3InterPoly_natDegree_le, and_self, ↓reduceIte,
            fact3InterPoly_sum_eq F hh σ] at hr
          exact hr.2 rfl
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le _
      · have hsub : (fact3IntersectionScheme F h v).badCoins (fact3InnerProd F) σ phat ⊆
            Finset.univ.filter fun r : F => phat.eval r = (fact3InterPoly F σ).eval r := by
          intro r hr
          simp only [AnnotatedScheme.badCoins, Finset.mem_filter, Finset.mem_univ, true_and,
            fact3IntersectionScheme_eval] at hr ⊢
          split_ifs at hr with hc
          · exact hc.2
          · exact absurd rfl hr.1
        exact le_trans (Finset.card_le_card hsub)
          (univariate_agree_count_le heq hdeg (fact3InterPoly_natDegree_le F σ))
    · have hempty : (fact3IntersectionScheme F h v).badCoins (fact3InnerProd F) σ phat = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro r hr
        simp only [AnnotatedScheme.badCoins, Finset.mem_filter, Finset.mem_univ, true_and,
          fact3IntersectionScheme_eval, hdeg, false_and, ↓reduceIte] at hr
        exact hr.1 rfl
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _

/-- Repaired `Fact 3` `Subset` sum-check polynomial
`q(X) = ∑_{y ∈ Fin v} f̃_S(X, y) · (1 - f̃_T(X, y))`.
Crucially, `q(X)` is NOT identically zero when `S ⊆ T`; instead, `∑_{x ∈ Fin h} q(x) = 0`. -/
noncomputable def fact3SubsetPoly (F : Type) [Field F] [DecidableEq F] {h v : ℕ}
    (σ : List (Fact3Item h v)) : Polynomial F :=
  ∑ y : Fin v,
    lde1D (finCast F h) (fun x => (fact3FreqS σ x y : F)) *
    (1 - lde1D (finCast F h) (fun x => (fact3FreqT σ x y : F)))

/-- Degree bound `(fact3SubsetPoly F σ).natDegree ≤ 2 * (h - 1)`. -/
theorem fact3SubsetPoly_natDegree_le (F : Type) [Field F] [DecidableEq F] {h v : ℕ}
    (σ : List (Fact3Item h v)) :
    (fact3SubsetPoly F σ).natDegree ≤ 2 * (h - 1) := by
  unfold fact3SubsetPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun y _ => ?_
  refine le_trans Polynomial.natDegree_mul_le ?_
  have h1 := lde1D_natDegree_le (finCast F h) (fun x => (fact3FreqS σ x y : F))
  have h2 : (1 - lde1D (finCast F h) (fun x => (fact3FreqT σ x y : F))).natDegree ≤ h - 1 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · simp
    · exact lde1D_natDegree_le (finCast F h) (fun x => (fact3FreqT σ x y : F))
  omega

/-- Exact grid-sum identity for `fact3SubsetPoly`:
`∑_{x ∈ Fin h} q(x) = ∑_{x, y} f_S(x, y) · (1 - f_T(x, y))`. -/
theorem fact3SubsetPoly_sum_eq (F : Type) [Field F] [DecidableEq F] {h v : ℕ}
    (hh : h ≤ ringChar F) (σ : List (Fact3Item h v)) :
    ∑ x : Fin h, (fact3SubsetPoly F σ).eval (finCast F h x) =
      ∑ x : Fin h, ∑ y : Fin v, (fact3FreqS σ x y : F) * (1 - (fact3FreqT σ x y : F)) := by
  unfold fact3SubsetPoly
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_one, lde1D_eval_fin (finCast_injective hh)]

/-- Valid stream precondition for the repaired `Fact 3` `Subset` scheme:
1. `f_S` is nonnegative everywhere (allowing multisets `S`, as needed for spanning-forest checks);
2. `f_T ∈ {0, 1}` everywhere (preventing negative `1 - f_T` cancellations);
3. Total mass `∑_{x, y} f_S(x, y) < ringChar F` (preventing modular wrap-around). -/
def ValidFact3SubsetStream (F : Type) [Field F] {h v : ℕ} (σ : List (Fact3Item h v)) : Prop :=
  (∀ x y, 0 ≤ fact3FreqS σ x y) ∧
  (∀ x y, fact3FreqT σ x y = 0 ∨ fact3FreqT σ x y = 1) ∧
  (∑ x : Fin h, ∑ y : Fin v, (fact3FreqS σ x y).toNat) < ringChar F

/-- Support-inclusion predicate `supp(f_S) ⊆ supp(f_T)` (`f_S(x, y) ≠ 0 → f_T(x, y) = 1`). -/
def fact3IsSubset {h v : ℕ} (σ : List (Fact3Item h v)) : Bool :=
  decide (∀ x : Fin h, ∀ y : Fin v, fact3FreqS σ x y ≠ 0 → fact3FreqT σ x y = 1)

/-- **Repaired `Fact 3` Subset Sum-Check Characterization (`fact3SubsetPoly_sum_eq_zero_iff`):**
Under `ValidFact3SubsetStream F σ` (`f_S ≥ 0`, `f_T ∈ {0, 1}`, and `∑ f_S < ringChar F`),
`∑_{x ∈ Fin h} q(x) = 0` holds in `F` if and only if `supp(f_S) ⊆ supp(f_T)`. -/
theorem fact3SubsetPoly_sum_eq_zero_iff (F : Type) [Field F] [DecidableEq F] {h v : ℕ}
    (hh : h ≤ ringChar F) {σ : List (Fact3Item h v)} (hV : ValidFact3SubsetStream F σ) :
    ∑ x : Fin h, (fact3SubsetPoly F σ).eval (finCast F h x) = 0 ↔
      fact3IsSubset σ = true := by
  rcases hV with ⟨hSnn, hTbin, hchar⟩
  rw [fact3SubsetPoly_sum_eq F hh σ]
  let deficit : ℕ :=
    ∑ x : Fin h, ∑ y : Fin v,
      if fact3FreqT σ x y = 0 then (fact3FreqS σ x y).toNat else 0
  have hcast : (∑ x : Fin h, ∑ y : Fin v,
      (fact3FreqS σ x y : F) * (1 - (fact3FreqT σ x y : F))) = (deficit : F) := by
    dsimp only [deficit]
    push_cast
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rcases hTbin x y with h0 | h1
    · simp only [h0, Int.cast_zero, sub_zero, mul_one, ↓reduceIte]
      have hto : ((fact3FreqS σ x y).toNat : ℤ) = fact3FreqS σ x y := Int.toNat_of_nonneg (hSnn x y)
      conv_lhs => rw [← hto]
      rw [Int.cast_natCast]
    · simp [h1]
  have hdef_le : deficit ≤ ∑ x : Fin h, ∑ y : Fin v, (fact3FreqS σ x y).toNat := by
    dsimp only [deficit]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    split_ifs <;> omega
  rw [hcast]
  constructor
  · intro h0
    have hdef0 : deficit = 0 := by
      by_contra hne
      exact natCast_ne_zero_of_pos_of_lt_ringChar (Nat.pos_of_ne_zero hne)
        (lt_of_le_of_lt hdef_le hchar) h0
    unfold fact3IsSubset
    rw [decide_eq_true_eq]
    intro x y hSne
    rcases hTbin x y with hT0 | hT1
    · exfalso
      have hterm0 : (if fact3FreqT σ x y = 0 then (fact3FreqS σ x y).toNat else 0) = 0 := by
        have h1 := (Finset.sum_eq_zero_iff.mp hdef0) x (Finset.mem_univ x)
        exact (Finset.sum_eq_zero_iff.mp h1) y (Finset.mem_univ y)
      simp only [hT0, ↓reduceIte] at hterm0
      have hnn := hSnn x y
      omega
    · exact hT1
  · intro hsub
    unfold fact3IsSubset at hsub
    rw [decide_eq_true_eq] at hsub
    have hdef0 : deficit = 0 := by
      dsimp only [deficit]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      split_ifs with hT0
      · have hS0 : fact3FreqS σ x y = 0 := by
          by_contra hne
          have h1 := hsub x y hne
          omega
        simp [hS0]
      · rfl
    rw [hdef0, Nat.cast_zero]

/-- **Repaired Inline `Fact 3` (`Subset` `[h, v]`-Scheme, `h * v ≥ N`):**
Uses the sum-check `∑_{x ∈ Fin h} q̂(x) = 0` (`deg q̂ ≤ 2 * (h - 1)`), `hcost = 2 * (h - 1) + 1`,
and `vcost = 2 * v`. -/
noncomputable def fact3SubsetScheme (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (h v : ℕ) : AnnotatedScheme (Fact3Item h v) (Fact3State F v) (Polynomial F) Bool F where
  hcost := 2 * (h - 1) + 1
  vcost := 2 * v
  init _ := ⟨fun _ => 0, fun _ => 0⟩
  step r st it := fact3Step r st it
  verify r st qhat :=
    if qhat.natDegree ≤ 2 * (h - 1) ∧
        qhat.eval r = ∑ y : Fin v, st.sketchS y * (1 - st.sketchT y) then
      some (decide (∑ x : Fin h, qhat.eval (finCast F h x) = 0))
    else none

/-- Unfolded evaluation of `fact3SubsetScheme`. -/
theorem fact3SubsetScheme_eval (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {h v : ℕ} (r : F) (σ : List (Fact3Item h v)) (qhat : Polynomial F) :
    (fact3SubsetScheme F h v).eval r σ qhat =
      if qhat.natDegree ≤ 2 * (h - 1) ∧ qhat.eval r = (fact3SubsetPoly F σ).eval r then
        some (decide (∑ x : Fin h, qhat.eval (finCast F h x) = 0))
      else none := by
  have hinv := fact3_stream_invariant (F := F) r σ
  have hqe : (fact3SubsetPoly F σ).eval r =
      ∑ y : Fin v, ((fact3SubsetScheme F h v).summary r σ).sketchS y *
        (1 - ((fact3SubsetScheme F h v).summary r σ).sketchT y) := by
    unfold fact3SubsetPoly
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_one]
    refine Finset.sum_congr rfl fun y _ => ?_
    change _ = (σ.foldl (fact3Step r) ⟨fun _ => 0, fun _ => 0⟩).sketchS y *
      (1 - (σ.foldl (fact3Step r) ⟨fun _ => 0, fun _ => 0⟩).sketchT y)
    rw [hinv.1 y, hinv.2 y]
  change (if qhat.natDegree ≤ 2 * (h - 1) ∧
      qhat.eval r = ∑ y : Fin v, ((fact3SubsetScheme F h v).summary r σ).sketchS y *
        (1 - ((fact3SubsetScheme F h v).summary r σ).sketchT y) then
      some (decide (∑ x : Fin h, qhat.eval (finCast F h x) = 0)) else none) = _
  rw [← hqe]

/-- **Correctness of Repaired Inline `Fact 3` `Subset` Scheme (`fact3_subset_scheme_solves`):**
Under `h ≤ ringChar F` and `ValidFact3SubsetStream F`, `fact3SubsetScheme F h v` decides
`fact3IsSubset` with perfect completeness (`ε_c = 0`), soundness error at most
`2 * (h - 1) / |F|`, `hcost = 2 * (h - 1) + 1 = O(h)`, and `vcost = 2 * v = O(v)`. -/
theorem fact3_subset_scheme_solves (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {h v : ℕ} (hh : h ≤ ringChar F) :
    (fact3SubsetScheme F h v).SolvesOn (ValidFact3SubsetStream F)
      fact3IsSubset (fact3SubsetPoly F) (2 * (h - 1)) := by
  constructor
  · intro σ hV r
    rw [fact3SubsetScheme_eval]
    have hdec : decide (∑ x : Fin h, (fact3SubsetPoly F σ).eval (finCast F h x) = 0) =
        fact3IsSubset σ := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      exact fact3SubsetPoly_sum_eq_zero_iff F hh hV
    simp only [fact3SubsetPoly_natDegree_le, and_self, ↓reduceIte, hdec]
  · intro σ hV qhat
    by_cases hdeg : qhat.natDegree ≤ 2 * (h - 1)
    · by_cases heq : qhat = fact3SubsetPoly F σ
      · subst heq
        have hdec : decide (∑ x : Fin h, (fact3SubsetPoly F σ).eval (finCast F h x) = 0) =
            fact3IsSubset σ := by
          apply Bool.eq_iff_iff.mpr
          rw [decide_eq_true_eq]
          exact fact3SubsetPoly_sum_eq_zero_iff F hh hV
        have hempty : (fact3SubsetScheme F h v).badCoins fact3IsSubset σ
            (fact3SubsetPoly F σ) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro r hr
          simp only [AnnotatedScheme.badCoins, Finset.mem_filter, Finset.mem_univ, true_and,
            fact3SubsetScheme_eval, fact3SubsetPoly_natDegree_le, and_self, ↓reduceIte, hdec] at hr
          exact hr.2 rfl
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le _
      · have hsub : (fact3SubsetScheme F h v).badCoins fact3IsSubset σ qhat ⊆
            Finset.univ.filter fun r : F => qhat.eval r = (fact3SubsetPoly F σ).eval r := by
          intro r hr
          simp only [AnnotatedScheme.badCoins, Finset.mem_filter, Finset.mem_univ, true_and,
            fact3SubsetScheme_eval] at hr ⊢
          split_ifs at hr with hc
          · exact hc.2
          · exact absurd rfl hr.1
        exact le_trans (Finset.card_le_card hsub)
          (univariate_agree_count_le heq hdeg (fact3SubsetPoly_natDegree_le F σ))
    · have hempty : (fact3SubsetScheme F h v).badCoins fact3IsSubset σ qhat = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro r hr
        simp only [AnnotatedScheme.badCoins, Finset.mem_filter, Finset.mem_univ, true_and,
          fact3SubsetScheme_eval, hdeg, false_and, ↓reduceIte] at hr
        exact hr.1 rfl
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _

private instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- **Counterexample Witness 1 (Why `q(X) ≡ 0` Fails Even When `S = T`):**
At `h = 2, v = 1` over `ZMod 7` with `S = T = {(0, 0)}`, the univariate polynomial
`q(X) = f̃_S(X, 0) · (1 - f̃_T(X, 0)) = (1 - X) · X` satisfies `q(0) + q(1) = 0`, yet
`q(2) = -2 = 5 ≠ 0`, proving that the sum-check `∑_{x ∈ [h]} q̂(x) = 0` is mandatory. -/
theorem fact3_subsetPoly_not_zero_when_equal :
    let σ : List (Fact3Item 2 1) := [(false, 0, 0, 1), (true, 0, 0, 1)]
    fact3IsSubset σ = true ∧
    (∑ x : Fin 2, (fact3SubsetPoly (ZMod 7) σ).eval (finCast (ZMod 7) 2 x)) = 0 ∧
    (fact3SubsetPoly (ZMod 7) σ).eval (2 : ZMod 7) = (5 : ZMod 7) ∧
    (fact3SubsetPoly (ZMod 7) σ).eval (2 : ZMod 7) ≠ 0 := by
  intro σ
  have hsub : fact3IsSubset σ = true := by
    unfold fact3IsSubset
    rw [decide_eq_true_eq]
    intro x y hne
    fin_cases x <;> fin_cases y
    · rfl
    · exfalso; exact hne rfl
  have hsum : (∑ x : Fin 2, (fact3SubsetPoly (ZMod 7) σ).eval (finCast (ZMod 7) 2 x)) = 0 := by
    have h7 : 2 ≤ ringChar (ZMod 7) := by simp [ZMod.ringChar_zmod_n]
    rw [fact3SubsetPoly_sum_eq (ZMod 7) h7 σ]
    decide
  have hev2 : (fact3SubsetPoly (ZMod 7) σ).eval (2 : ZMod 7) = (5 : ZMod 7) := by
    unfold fact3SubsetPoly lde1D lagrangeBasis
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_X]
    have hS0 : fact3FreqS σ 0 0 = 1 := rfl
    have hS1 : fact3FreqS σ 1 0 = 0 := rfl
    have hT0 : fact3FreqT σ 0 0 = 1 := rfl
    have hT1 : fact3FreqT σ 1 0 = 0 := rfl
    simp only [hS0, hS1, hT0, hT1, Int.cast_one, Int.cast_zero, zero_mul, add_zero]
    have her : ((Finset.univ : Finset (Fin 2)).erase 0) = {1} := by decide
    rw [her, Finset.prod_singleton]
    simp only [finCast, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_sub,
      inv_neg, inv_one]
    decide
  exact ⟨hsub, hsum, hev2, by rw [hev2]; decide⟩

/-- **Counterexample Witness 2 (Why `f_T ∈ {0, 1}` Is Mandatory for `Subset` Soundness):**
When `f_T(0, 0) = 2`, `f_T(1, 0) = 0`, and `f_S(0, 0) = f_S(1, 0) = 1`, element `(1, 0)` lies in
`S \ T` (`fact3IsSubset σ = false`), yet the sum `∑ f_S (1 - f_T) = 1·(1 - 2) + 1·(1 - 0) = 0`
cancels to zero over `ZMod 7`! -/
theorem fact3_nonbinary_T_cancellation_witness :
    let σ : List (Fact3Item 2 1) :=
      [(false, 0, 0, 1), (false, 1, 0, 1), (true, 0, 0, 2)]
    fact3IsSubset σ = false ∧
    (∑ x : Fin 2, (fact3SubsetPoly (ZMod 7) σ).eval (finCast (ZMod 7) 2 x)) = 0 := by
  intro σ
  have hnot : fact3IsSubset σ = false := by
    unfold fact3IsSubset
    rw [decide_eq_false_iff_not]
    intro h
    have h1 := h 1 0 (by decide)
    exact absurd h1 (by decide)
  have hsum : (∑ x : Fin 2, (fact3SubsetPoly (ZMod 7) σ).eval (finCast (ZMod 7) 2 x)) = 0 := by
    have h7 : 2 ≤ ringChar (ZMod 7) := by simp [ZMod.ringChar_zmod_n]
    rw [fact3SubsetPoly_sum_eq (ZMod 7) h7 σ]
    decide
  exact ⟨hnot, hsum⟩

end InlineFact3

end PNP.CGT20NonlinearSketchAndSumCheckCore
