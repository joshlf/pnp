/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HPV08PartialBiImmunityAndHeuristicsCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hitchcock–Pavan–Vinodchandran (2008): Honest Reductions, `SAT` Cores, and `NP`-Completeness Obstructions

This module develops the reduction-transfer and `NP`-completeness obstruction theory of John M.
Hitchcock, Aduri Pavan, and N. V. Vinodchandran, *"Partial Bi-immunity, Scaled Dimension, and
NP-Completeness"*, *Theory of Computing Systems* **42**(1):131–142 (2008),
`doi:10.1007/s00224-007-9000-2` (conference version in *19th IEEE CCC '04*, pp. 136–143,
`doi:10.1109/ccc.2004.1313842`).

## Main Components

1. **Loop specification combinator, integer roots, reductions, and `P`-isomorphism (Section 1).**
   Provides a reusable loop-specification lemma `evalOut_foldNat_of_spec` for `Prog.foldNat`,
   exact integer `k`-th roots `intRoot`, polynomial-time many-one reductions `ReducesM`,
   injective `P`-invertible reductions (`IsPInvertibleWitness`), pushforward closure
   `imageLang_inP`, and polynomial-time isomorphism `PIsomorphic` (and `LinearPIsomorphic`).
2. **Concrete `CNF-SAT` (`cnfSatLang`), `InNP` membership, and dense `UNSAT` cores (Section 2).**
   Defines concrete CNF formulas (`CNFLit`, `CNFClause`, `CNFFormula`), binary formula decoding
   `decodeCNF`, the computable satisfiability language `cnfSatLang`, a concrete polynomial-time
   verifier `Prog` proving `cnfSatLang ∈ InNP`, and two dense `InP` subsets of `UNSAT`:
   - `zeroPrefixLang ⊆ complLang cnfSatLang` (syntactically malformed strings, density `2^(n - 1)`),
   - `cnfTrivialUnsatCore ⊆ complLang cnfSatLang` (valid padded `x₀ ∧ ¬x₀` formulas, density
     `2^(n - 3)`),
   proving `hpv08_sat_not_dense_partial_bi_immune`.
3. **Preimage density transfer and hard-core avoidance (Section 3).**
   Proves `hpv08_m_reduction_preimage_bound` and `hpv08_m_reduction_avoids_p_cores`: any `≤_m^p`
   reduction from an `f`-partially `P`-bi-immune language `L₀` into `L₁` must map strictly fewer
   than `f n` length-`n` inputs into any `InP`-decidable core `C ⊆ L₁` or `C ⊆ complLang L₁`,
   forcing at least `2 ^ n - 2 * f n` length-`n` inputs outside `C₁ ∪ C₀`.
4. **`1-1` `P`-invertible hardness preclusion and `NP` consequences (Section 4).**
   Proves:
   - `hpv08_honest_inv_hard_not_subexp_bi_immune`: no language `A` admitting a `1-1`, `P`-invertible
     `≤_m^p` reduction of stretch `c * (m + 1) ^ k` from `zeroPrefixLang` can be
     `2 ^ (intRoot (k + 1) n)`-partially `P`-bi-immune.
   - `hpv08_length_regular_inv_hard_not_root_bi_immune`: sharp length-regular bound precluding
     `2 ^ (intRoot k n - 1)`-partial `P`-bi-immunity when `|g(x)| = q(|x|) ≤ |x| ^ k`.
   - `hpv08_linear_inv_hard_not_linexp_bi_immune`: linear-stretch preclusion for `2 ^ (n / (c + 2))`.
   - `hpv08_pIsomorphic_sat_not_subexp_bi_immune`: no language `P`-isomorphic to `cnfSatLang` is
     `2 ^ (intRoot d n)`-partially `P`-bi-immune for all `d ≥ 1`.
   - `hpv08_np_partial_bi_immune_consequences` and `hpv08_np_linear_partial_bi_immune_consequences`:
     subexponential partial `P`-bi-immunity inside `InNP` implies both `InP ≠ InNP` and the
     existence of an `InNP` language not `P`-isomorphic to `cnfSatLang`.
-/

set_option autoImplicit false

namespace PNP.HPV08

/-! ## Section 1: Loop Combinators, Integer Roots, Reductions, and `P`-Isomorphism -/

/-- Pure specification of `rem` sequential fold steps starting at index `idx` with accumulator
`acc` and invariant parameter `x`. -/
def foldSpec (stepFn : Nat → Word → Word → Word) (x : Word) :
    Nat → Nat → Word → Word
  | _, 0, acc => acc
  | idx, rem + 1, acc => foldSpec stepFn x (idx + 1) rem (stepFn idx acc x)

/-- Unfolding `foldSpec` on zero remaining steps. -/
@[simp] theorem foldSpec_zero (stepFn : Nat → Word → Word → Word) (x : Word) (idx : Nat)
    (acc : Word) : foldSpec stepFn x idx 0 acc = acc := rfl

/-- Unfolding `foldSpec` on `rem + 1` remaining steps. -/
@[simp] theorem foldSpec_succ (stepFn : Nat → Word → Word → Word) (x : Word) (idx rem : Nat)
    (acc : Word) :
    foldSpec stepFn x idx (rem + 1) acc = foldSpec stepFn x (idx + 1) rem (stepFn idx acc x) := rfl

/-- Generic fuel-and-correctness theorem for `evalFoldAux` driven by a loop invariant `Inv`
on indices `k < bound`. -/
theorem evalFoldAux_of_spec
    {pStep : Prog} {stepFn : Nat → Word → Word → Word} {Inv : Nat → Word → Prop}
    {x : Word} {bound argBound stepCost : Nat}
    (hstep : ∀ k acc, k < bound → Inv k acc →
      (pairWord (wordOfNat k) (pairWord acc x)).length ≤ argBound ∧
      evalOut pStep (pairWord (wordOfNat k) (pairWord acc x)) stepCost = some (stepFn k acc x) ∧
      Inv (k + 1) (stepFn k acc x)) :
    ∀ (rem idx : Nat) (acc : Word), idx + rem ≤ bound → Inv idx acc →
      ∃ r : Nat, r ≤ rem * (argBound + stepCost + 1) ∧
        evalFoldAux pStep x idx rem acc (rem * (argBound + stepCost + 1)) =
          some (foldSpec stepFn x idx rem acc, r) := by
  intro rem
  induction rem with
  | zero =>
      intro idx acc _ _
      refine ⟨0, by simp, ?_⟩
      rw [evalFoldAux.eq_def]
      simp
  | succ rem' ih =>
      intro idx acc hle hinv
      obtain ⟨hargLen, hevStep, hinv'⟩ := hstep idx acc (by omega) hinv
      obtain ⟨rStep, hrStep_le, hStep⟩ := evalSteps_of_evalOut hevStep
      obtain ⟨rTail, hrTail_le, hTail⟩ := ih (idx + 1) (stepFn idx acc x) (by omega) hinv'
      let perStep := argBound + stepCost + 1
      let arg := pairWord (wordOfNat idx) (pairWord acc x)
      let restFuel := rem' * perStep
      have htot_eq : (rem' + 1) * perStep = (argBound + stepCost + restFuel) + 1 := by
        dsimp only [perStep, restFuel]; ring
      let slack := argBound - arg.length
      have hargLen' : arg.length ≤ argBound := hargLen
      have hsp : spendFuel (argBound + stepCost + restFuel) arg.length =
          some (stepCost + (restFuel + slack)) := by
        unfold spendFuel
        have hge : arg.length ≤ argBound + stepCost + restFuel := by omega
        simp only [hge, ↓reduceIte, Option.some.injEq]
        dsimp only [slack]; omega
      have hStep_add := evalSteps_add (restFuel + slack) hStep
      have hTail_add := evalFoldAux_add (rStep + slack) hTail
      have hr0_le : stepCost + (restFuel + slack) ≤ argBound + stepCost + restFuel := by
        dsimp only [slack]; omega
      have hr1_eq : rStep + (restFuel + slack) = restFuel + (rStep + slack) := by omega
      have hr1_le : rStep + (restFuel + slack) ≤ argBound + stepCost + restFuel := by
        dsimp only [slack]; omega
      have hr_bound : rTail + (rStep + slack) ≤ (rem' + 1) * perStep := by
        dsimp only [perStep, restFuel, slack] at hrTail_le ⊢
        rw [Nat.add_mul, Nat.one_mul]
        omega
      refine ⟨rTail + (rStep + slack), hr_bound, ?_⟩
      change evalFoldAux pStep x idx (rem' + 1) acc ((rem' + 1) * perStep) = _
      rw [htot_eq, evalFoldAux.eq_def]
      change (match spendFuel (argBound + stepCost + restFuel) arg.length with
        | none => none
        | some r₀ =>
            if _ : r₀ ≤ argBound + stepCost + restFuel then
              match evalSteps pStep arg r₀ with
              | none => none
              | some (acc', r₁) =>
                  if _ : r₁ ≤ argBound + stepCost + restFuel then
                    evalFoldAux pStep x (idx + 1) rem' acc' r₁
                  else none
            else none) = _
      rw [hsp]
      simp only [hr0_le, ↓reduceDIte]
      rw [hStep_add]
      simp only [hr1_le, ↓reduceDIte]
      rw [hr1_eq, hTail_add]
      rfl

/-- Reusable fuel-and-correctness theorem for `Prog.foldNat`. -/
theorem evalOut_foldNat_of_spec
    {pBound pInit pStep : Prog} {stepFn : Nat → Word → Word → Word} {Inv : Nat → Word → Prop}
    {x bw acc0 : Word} {fb fi argBound stepCost : Nat}
    (hb : evalOut pBound x fb = some bw)
    (hi : evalOut pInit x fi = some acc0)
    (hinv0 : Inv 0 acc0)
    (hstep : ∀ k acc, k < natOfWord bw → Inv k acc →
      (pairWord (wordOfNat k) (pairWord acc x)).length ≤ argBound ∧
      evalOut pStep (pairWord (wordOfNat k) (pairWord acc x)) stepCost = some (stepFn k acc x) ∧
      Inv (k + 1) (stepFn k acc x)) :
    evalOut (.foldNat pBound pInit pStep) x
      (fb + fi + natOfWord bw * (argBound + stepCost + 1) + 1) =
      some (foldSpec stepFn x 0 (natOfWord bw) acc0) := by
  let loopFuel := natOfWord bw * (argBound + stepCost + 1)
  obtain ⟨rb, hrb, hb'⟩ := evalSteps_of_evalOut hb
  obtain ⟨ri, hri, hi'⟩ := evalSteps_of_evalOut hi
  obtain ⟨rf, hrf, hf'⟩ :=
    evalFoldAux_of_spec (bound := natOfWord bw) hstep (natOfWord bw) 0 acc0 (by omega) hinv0
  have hb_add := evalSteps_add (fi + loopFuel) hb'
  have hi_add := evalSteps_add (rb + loopFuel) hi'
  have hf_add := evalFoldAux_add (ri + rb) hf'
  have h2 : rb + (fi + loopFuel) ≤ fb + (fi + loopFuel) := by omega
  have h3 : rb + (fi + loopFuel) = fi + (rb + loopFuel) := by omega
  have h4 : ri + (rb + loopFuel) ≤ fb + (fi + loopFuel) := by omega
  have h5 : ri + (rb + loopFuel) = loopFuel + (ri + rb) := by omega
  unfold evalOut
  rw [show fb + fi + loopFuel + 1 = (fb + (fi + loopFuel)) + 1 by omega]
  simp only [evalSteps, hb_add, h2, ↓reduceDIte]
  rw [h3, hi_add]
  simp only [h4, ↓reduceDIte]
  rw [h5, hf_add]
  rfl

/-- Exact integer `k`-th root `⌊n^(1/k)⌋` (defined as `0` when `k = 0`). -/
def intRoot (k n : Nat) : Nat :=
  if k = 0 then 0
  else ((List.range (n + 1)).filter (fun r => decide (r ^ k ≤ n))).foldl max 0

/-- Helper: `foldl max` is bounded below by the initial value. -/
private theorem le_foldl_max_init (l : List Nat) (init : Nat) : init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a tl ih =>
      simp only [List.foldl_cons]
      exact le_trans (le_max_left init a) (ih (max init a))

/-- Helper: every element of a list is bounded above by `l.foldl max init`. -/
private theorem le_foldl_max_of_mem {l : List Nat} {init a : Nat} (ha : a ∈ l) :
    a ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases ha
  | cons b tl ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp ha with rfl | htl
      · exact le_trans (le_max_right init a) (le_foldl_max_init tl (max init a))
      · exact ih htl

/-- Helper: `foldl max` on naturals satisfies a predicate if `init` and all elements do. -/
private theorem foldl_max_prop {P : Nat → Prop} {l : List Nat} {init : Nat}
    (hinit : P init) (hl : ∀ a ∈ l, P a) : P (l.foldl max init) := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a tl ih =>
      simp only [List.foldl_cons]
      have hmax : P (max init a) := by
        rcases le_total init a with h | h
        · rw [max_eq_right h]; exact hl a (List.mem_cons_self ..)
        · rw [max_eq_left h]; exact hinit
      exact ih hmax (fun b hb => hl b (List.mem_cons_of_mem a hb))

/-- For `k ≥ 1`, `(intRoot k n) ^ k ≤ n`. -/
theorem intRoot_pow_le {k n : Nat} (hk : 1 ≤ k) : (intRoot k n) ^ k ≤ n := by
  have hk0 : k ≠ 0 := by omega
  unfold intRoot
  simp only [hk0, ↓reduceIte]
  apply foldl_max_prop (P := fun r => r ^ k ≤ n)
  · rw [Nat.zero_pow (by omega)]; omega
  · intro a ha
    rw [List.mem_filter] at ha
    exact of_decide_eq_true ha.2

/-- For `k ≥ 1`, any `r` with `r ^ k ≤ n` satisfies `r ≤ intRoot k n`. -/
theorem le_intRoot_of_pow_le {k n r : Nat} (hk : 1 ≤ k) (h : r ^ k ≤ n) :
    r ≤ intRoot k n := by
  have hk0 : k ≠ 0 := by omega
  unfold intRoot
  simp only [hk0, ↓reduceIte]
  have hr_le : r ≤ n := by
    have h1 : r ≤ r ^ k := Nat.le_self_pow hk0 r
    omega
  apply le_foldl_max_of_mem
  rw [List.mem_filter, List.mem_range]
  exact ⟨by omega, decide_eq_true h⟩

/-- For `k ≥ 1`, `n < (intRoot k n + 1) ^ k`. -/
theorem lt_succ_intRoot_pow {k n : Nat} (hk : 1 ≤ k) : n < (intRoot k n + 1) ^ k := by
  by_contra h
  push Not at h
  have hle := le_intRoot_of_pow_le hk h
  omega

/-- For `k ≥ 1`, if `n < r ^ k` then `intRoot k n < r`. -/
theorem intRoot_lt_of_lt_pow {k n r : Nat} (hk : 1 ≤ k) (h : n < r ^ k) :
    intRoot k n < r := by
  by_contra hge
  push Not at hge
  have hpow : r ^ k ≤ (intRoot k n) ^ k := Nat.pow_le_pow_left hge k
  have hle := intRoot_pow_le (n := n) hk
  omega

/-- `intRoot k` is monotone in `n`. -/
theorem intRoot_mono {k n₁ n₂ : Nat} (h : n₁ ≤ n₂) : intRoot k n₁ ≤ intRoot k n₂ := by
  by_cases hk : k = 0
  · subst hk; simp [intRoot]
  · exact le_intRoot_of_pow_le (by omega) (le_trans (intRoot_pow_le (by omega)) h)

/-- Polynomial-time many-one reducibility `L₀ ≤_m^p L₁`. -/
def ReducesM (L₀ L₁ : Lang) : Prop :=
  ∃ g : Word → Word, InFP g ∧ ∀ x : Word, L₀ x = L₁ (g x)

/-- Witnessed `1-1` `P`-invertible polynomial-time function `(g, inv)` with `inv (g x) = x`. -/
def IsPInvertibleWitness (g inv : Word → Word) : Prop :=
  InFP g ∧ InFP inv ∧ ∀ x : Word, inv (g x) = x

/-- Any `P`-invertible function is automatically injective. -/
theorem isPInvertible_injective {g inv : Word → Word} (h : IsPInvertibleWitness g inv) :
    Function.Injective g := by
  intro x₁ x₂ hgx
  have h1 := h.2.2 x₁
  have h2 := h.2.2 x₂
  rw [hgx] at h1
  rw [← h1, h2]

/-- Image language `g(B)` defined via a left inverse `inv`: accepts `y` iff `g (inv y) = y`
and `B (inv y) = true`. -/
def imageLang (g inv : Word → Word) (B : Lang) : Lang :=
  fun y => decide (g (inv y) = y) && B (inv y)

/-- Exact membership characterization for `imageLang g inv B` when `inv (g x) = x`. -/
theorem imageLang_iff {g inv : Word → Word} (hinv : ∀ x : Word, inv (g x) = x)
    (B : Lang) (y : Word) :
    imageLang g inv B y = true ↔ ∃ x : Word, g x = y ∧ B x = true := by
  unfold imageLang
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hg, hB⟩
    exact ⟨inv y, hg, hB⟩
  · rintro ⟨x, rfl, hBx⟩
    rw [hinv x]
    exact ⟨rfl, hBx⟩

/-- Pushforward closure: if `g` and `inv` lie in `InFP` and `B ∈ InP`, then `imageLang g inv B`
lies in `InP`. -/
theorem imageLang_inP {g inv : Word → Word} {B : Lang}
    (hg : InFP g) (hinv : InFP inv) (hB : InP B) :
    InP (imageLang g inv B) := by
  have hcomp : InFP (fun y => g (inv y)) := inFP_comp hg hinv
  have hrange : InP (fun y => decide (g (inv y) = y)) := by
    obtain ⟨cf, kf, hflen⟩ := inFP_output_length_poly hcomp
    rcases hcomp with ⟨pf, c1, k1, hpf⟩
    let pRange : Prog := .comp .eqPair (.pair pf .id)
    refine ⟨pRange, c1 + 4 * cf + 10, max k1 (max kf 1), fun y => ?_⟩
    have hp := hpf y
    have hid : evalOut .id y 1 = some y := by unfold evalOut; simp [evalSteps]
    have hpair := evalOut_pair hp hid
    have heq : evalOut .eqPair (pairWord (g (inv y)) y)
        ((pairWord (g (inv y)) y).length + 1) = some [decide (g (inv y) = y)] := by
      unfold evalOut; simp [evalSteps, spendFuel]
    have hrun := evalOut_comp hpair heq
    have hpos : 1 ≤ (y.length + 1) ^ max k1 (max kf 1) := Nat.one_le_pow _ _ (by omega)
    have hle1 : polyClock c1 k1 y.length ≤ polyClock c1 (max k1 (max kf 1)) y.length := by
      unfold polyClock
      exact Nat.mul_le_mul_left c1 (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    have hlef : polyClock cf kf y.length ≤ polyClock cf (max k1 (max kf 1)) y.length := by
      unfold polyClock
      exact Nat.mul_le_mul_left cf
        (Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_right _ _)))
    have hley : y.length + 1 ≤ (y.length + 1) ^ max k1 (max kf 1) := by
      calc
        y.length + 1 = (y.length + 1) ^ 1 := (pow_one _).symm
        _ ≤ (y.length + 1) ^ max k1 (max kf 1) :=
          Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hgl := hflen y
    have htot :
        polyClock c1 k1 y.length + 1 + (pairWord (g (inv y)) y).length + 1 +
          ((pairWord (g (inv y)) y).length + 1) + 1 ≤
          polyClock (c1 + 4 * cf + 10) (max k1 (max kf 1)) y.length := by
      simp only [pairWord_length]
      unfold polyClock at hle1 hlef hgl ⊢
      nlinarith
    exact evalOut_mono htot hrun
  have hpull : InP (fun y => B (inv y)) := inP_pullback hinv hB
  exact inP_inter hrange hpull

/-- Polynomial-time isomorphism (`PIsomorphic L₀ L₁`): a polynomial-time bijection with
polynomial-time inverse preserving language membership. -/
def PIsomorphic (L₀ L₁ : Lang) : Prop :=
  ∃ g inv : Word → Word,
    InFP g ∧ InFP inv ∧
    (∀ x : Word, inv (g x) = x) ∧
    (∀ y : Word, g (inv y) = y) ∧
    (∀ x : Word, L₀ x = L₁ (g x))

/-- Linear-stretch polynomial-time isomorphism (`LinearPIsomorphic L₀ L₁`), where the inverse map
satisfies a linear output-length bound `|inv y| ≤ c * |y| + d`. -/
def LinearPIsomorphic (L₀ L₁ : Lang) : Prop :=
  ∃ g inv : Word → Word,
    InFP g ∧ InFP inv ∧
    (∀ x : Word, inv (g x) = x) ∧
    (∀ y : Word, g (inv y) = y) ∧
    (∀ x : Word, L₀ x = L₁ (g x)) ∧
    (∃ c d : Nat, ∀ y : Word, (inv y).length ≤ c * y.length + d)

/-- `PIsomorphic` is reflexive. -/
theorem pIsomorphic_refl (L : Lang) : PIsomorphic L L :=
  ⟨id, id, inFP_id, inFP_id, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- `PIsomorphic` is symmetric. -/
theorem pIsomorphic_symm {L₀ L₁ : Lang} (h : PIsomorphic L₀ L₁) : PIsomorphic L₁ L₀ := by
  rcases h with ⟨g, inv, hg, hinv, hleft, hright, hmem⟩
  refine ⟨inv, g, hinv, hg, hright, hleft, fun y => ?_⟩
  have := hmem (inv y)
  rw [hright y] at this
  exact this.symm

/-- `PIsomorphic` is transitive. -/
theorem pIsomorphic_trans {L₀ L₁ L₂ : Lang}
    (h₁ : PIsomorphic L₀ L₁) (h₂ : PIsomorphic L₁ L₂) : PIsomorphic L₀ L₂ := by
  rcases h₁ with ⟨g₁, i₁, hg₁, hi₁, hl₁, hr₁, hm₁⟩
  rcases h₂ with ⟨g₂, i₂, hg₂, hi₂, hl₂, hr₂, hm₂⟩
  refine ⟨fun x => g₂ (g₁ x), fun z => i₁ (i₂ z),
    inFP_comp hg₂ hg₁, inFP_comp hi₁ hi₂,
    fun x => by simp [hl₂, hl₁],
    fun z => by simp [hr₁, hr₂],
    fun x => by rw [hm₁ x, hm₂ (g₁ x)]⟩

/-! ## Section 2: Concrete `CNF-SAT`, `InNP` Membership, and Dense `UNSAT` Cores -/

/-- A CNF literal `(varIdx, polarity)`: satisfied iff assignment bit `varIdx` equals `polarity`. -/
abbrev CNFLit : Type := Nat × Bool

/-- A CNF clause is a disjunction of literals. -/
abbrev CNFClause : Type := List CNFLit

/-- A CNF formula is a conjunction of clauses. -/
abbrev CNFFormula : Type := List CNFClause

/-- Evaluates a single CNF literal under a binary assignment word `w` (defaulting out-of-range
variables to `false`). -/
def evalCNFLit (w : Word) (lit : CNFLit) : Bool :=
  (w.getD lit.1 false) == lit.2

/-- Evaluates a CNF clause as the disjunction of its literals. -/
def evalCNFClause (w : Word) (cl : CNFClause) : Bool :=
  cl.any (evalCNFLit w)

/-- Evaluates a CNF formula as the conjunction of its clauses. -/
def evalCNFFormula (w : Word) (φ : CNFFormula) : Bool :=
  φ.all (evalCNFClause w)

/-- Decodes a single literal from a self-delimiting pair `(varIdxWord, signWord)`. -/
def decodeCNFLit (u : Word) : CNFLit :=
  let pr := unpairWord u
  (natOfWord pr.1, pr.2.head? == some true)

/-- Fuel-bounded decoder extracting a `pairWord`-linked list of binary words. -/
def decodeWordList : Nat → Word → List Word
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, w => (unpairWord w).1 :: decodeWordList k (unpairWord w).2

/-- Decodes a binary clause word into a `CNFClause`. -/
def decodeCNFClause (cl : Word) : CNFClause :=
  (decodeWordList cl.length cl).map decodeCNFLit

/-- Decodes a binary CNF body word into a `CNFFormula`. -/
def decodeCNFBody (body : Word) : CNFFormula :=
  (decodeWordList body.length body).map decodeCNFClause

/-- Canonical unsatisfiable 2-clause CNF formula `(x₀) ∧ (¬x₀)`. -/
def trivialUnsatCNF : CNFFormula := [[(0, true)], [(0, false)]]

/-- `trivialUnsatCNF` is unsatisfiable under every assignment word `w`. -/
theorem evalCNFFormula_trivialUnsatCNF (w : Word) :
    evalCNFFormula w trivialUnsatCNF = false := by
  unfold evalCNFFormula evalCNFClause evalCNFLit trivialUnsatCNF
  cases w with
  | nil => rfl
  | cons b _ => cases b <;> rfl

/-- Total binary CNF decoder:
- `true :: true :: false :: _` decodes to the valid padded contradictory CNF `trivialUnsatCNF`;
- `true :: true :: true :: body` decodes to the general CNF formula `decodeCNFBody body`;
- all other bitstrings (including every word starting with `false`) are syntactically malformed. -/
def decodeCNF : Word → Option CNFFormula
  | true :: true :: false :: _ => some trivialUnsatCNF
  | true :: true :: true :: body => some (decodeCNFBody body)
  | _ => none

/-- Computable `CNF-SAT` language `cnfSatLang`: accepts `x` iff `decodeCNF x = some φ` and some
assignment word `w` of length at most `x.length + 1` satisfies `φ`. -/
def cnfSatLang (x : Word) : Bool :=
  match decodeCNF x with
  | none => false
  | some φ =>
      (List.range (x.length + 2)).any fun len =>
        (List.range (2 ^ len)).any fun idx =>
          evalCNFFormula (fixedBits len idx) φ

/-- Exact semantic characterization of `cnfSatLang`. -/
theorem cnfSatLang_iff (x : Word) :
    cnfSatLang x = true ↔
      ∃ φ : CNFFormula, decodeCNF x = some φ ∧
        ∃ w : Word, w.length ≤ x.length + 1 ∧ evalCNFFormula w φ = true := by
  unfold cnfSatLang
  cases hdec : decodeCNF x with
  | none => simp
  | some φ =>
      simp only [List.any_eq_true, List.mem_range, Option.some.injEq, exists_eq_left']
      constructor
      · rintro ⟨len, hlen, idx, _, hsat⟩
        exact ⟨fixedBits len idx, by rw [fixedBits_length]; omega, hsat⟩
      · rintro ⟨w, hwlen, hsat⟩
        refine ⟨w.length, by omega, natOfWord w, natOfWord_lt_two_pow w, ?_⟩
        rw [fixedBits_natOfWord]
        exact hsat

/-- Helper `Prog` normalizing any word to `[true]` if its head is `true`, else `[false]`. -/
def normBoolProg (p : Prog) : Prog :=
  .cond p (.const [true]) (.const [false])

/-- Evaluation helper for `normBoolProg`. -/
theorem evalOut_normBoolProg {p : Prog} {x w : Word} {f : Nat}
    (hp : evalOut p x f = some w) :
    evalOut (normBoolProg p) x (f + 3) = some [w.head? == some true] := by
  cases h : w.head? with
  | none =>
      have hc : evalOut (.const [false]) x 2 = some [false] := by
        unfold evalOut; simp [evalSteps, spendFuel]
      have hbr := evalOut_cond_false (pT := .const [true]) hp (by simp [h]) hc
      simpa [normBoolProg, h] using hbr
  | some b =>
      cases b with
      | true =>
          have hc : evalOut (.const [true]) x 2 = some [true] := by
            unfold evalOut; simp [evalSteps, spendFuel]
          have hbr := evalOut_cond_true (pF := .const [false]) hp h hc
          simpa [normBoolProg, h] using hbr
      | false =>
          have hc : evalOut (.const [false]) x 2 = some [false] := by
            unfold evalOut; simp [evalSteps, spendFuel]
          have hbr := evalOut_cond_false (pT := .const [true]) hp (by simp [h]) hc
          simpa [normBoolProg, h] using hbr

/-- Helper `Prog` computing `w.getD v false` given `pairWord vWord w`: if `natOfWord vWord ≤ w.length`,
applies `Prog.tail` `v` times and extracts `headBit`, else outputs `[false]`. -/
def bitLookupProg : Prog :=
  .cond (.comp (.arith .le) (.pair .fst (.comp .len .snd)))
    (normBoolProg (.comp .headBit (.foldNat .fst .snd (.comp .tail (.comp .fst .snd)))))
    (.const [false])

/-- Correctness and quadratic step bound for `bitLookupProg`. -/
theorem bitLookupProg_correct (vWord w : Word) :
    let inp := pairWord vWord w
    evalOut bitLookupProg inp (40 * (inp.length + 1) ^ 2) =
      some [w.getD (natOfWord vWord) false] := by
  intro inp
  have hfst : evalOut .fst inp (inp.length + 1) = some vWord := by
    unfold evalOut; simp [evalSteps, spendFuel, inp]
  have hsnd : evalOut .snd inp (inp.length + 1) = some w := by
    unfold evalOut; simp [evalSteps, spendFuel, inp]
  have hlenW : evalOut .len w (w.length + 1) = some (wordOfNat w.length) := by
    unfold evalOut; simp [evalSteps, spendFuel]
  have hcond := evalOut_comp (evalOut_pair hfst (evalOut_comp hsnd hlenW))
    (show evalOut (.arith .le) (pairWord vWord (wordOfNat w.length))
        ((pairWord vWord (wordOfNat w.length)).length + 2) =
      some [decide (natOfWord vWord ≤ w.length)] by
      unfold evalOut; simp [evalSteps, evalArith, spendFuel])
  have hwlen_le : (wordOfNat w.length).length ≤ w.length := wordOfNat_length_le w.length
  have hpw_len : inp.length = 2 * vWord.length + 1 + w.length := pairWord_length vWord w
  have hcondFuel :
      (inp.length + 1 + (inp.length + 1 + (w.length + 1) + 1) +
        (pairWord vWord (wordOfNat w.length)).length + 1) +
        ((pairWord vWord (wordOfNat w.length)).length + 2) + 1 ≤
        10 * (inp.length + 1) := by
    simp only [pairWord_length]; omega
  by_cases hle : natOfWord vWord ≤ w.length
  · have hcond' : evalOut (.comp (.arith .le) (.pair .fst (.comp .len .snd))) inp
        (10 * (inp.length + 1)) = some [true] :=
      evalOut_mono hcondFuel (by simpa [hle] using hcond)
    let stepFn : Nat → Word → Word → Word := fun _ acc _ => acc.tail
    have hfold := evalOut_foldNat_of_spec
      (stepFn := stepFn) (Inv := fun k acc => acc = w.drop k)
      (argBound := 5 * inp.length + 5) (stepCost := 15 * inp.length + 19)
      hfst hsnd (by simp)
      (fun k acc hk hacc => by
        have hacc_len : acc.length ≤ w.length := by rw [hacc]; simp
        have hk_len : (wordOfNat k).length ≤ w.length :=
          le_trans (wordOfNat_length_le k) (by omega)
        let arg := pairWord (wordOfNat k) (pairWord acc inp)
        have harg_le : arg.length ≤ 5 * inp.length + 5 := by
          simp only [arg, pairWord_length]; omega
        have hsnd1 : evalOut .snd arg (arg.length + 1) = some (pairWord acc inp) := by
          unfold evalOut; simp [evalSteps, spendFuel, arg]
        have hfst1 :
            evalOut .fst (pairWord acc inp) ((pairWord acc inp).length + 1) = some acc := by
          unfold evalOut; simp [evalSteps, spendFuel]
        have htail : evalOut .tail acc 1 = some acc.tail := by
          unfold evalOut; simp [evalSteps]
        have hstepEv := evalOut_comp (evalOut_comp hsnd1 hfst1) htail
        have hcost : arg.length + 1 + ((pairWord acc inp).length + 1) + 1 + 1 + 1 ≤
            15 * inp.length + 19 := by
          simp only [pairWord_length] at harg_le ⊢; omega
        exact ⟨harg_le, evalOut_mono hcost hstepEv, by simp [stepFn, hacc, List.tail_drop]⟩)
    have hfold_val : ∀ (rem idx : Nat),
        foldSpec stepFn inp idx rem (w.drop idx) = w.drop (idx + rem) := by
      intro rem; induction rem with
      | zero => intro idx; simp
      | succ rem' ih =>
          intro idx
          simp only [foldSpec_succ, stepFn, List.tail_drop]
          rw [ih (idx + 1), show idx + 1 + rem' = idx + (rem' + 1) by omega]
    have hfv := hfold_val (natOfWord vWord) 0
    simp only [List.drop_zero, Nat.zero_add] at hfv
    rw [hfv] at hfold
    have hhead : evalOut .headBit (w.drop (natOfWord vWord)) 1 =
        some (match w.drop (natOfWord vWord) with | b :: _ => [b] | [] => []) := by
      unfold evalOut; rw [evalSteps.eq_def]; rfl
    have hnorm := evalOut_normBoolProg (evalOut_comp hfold hhead)
    have hgetD_eq :
        ((match w.drop (natOfWord vWord) with | b :: _ => [b] | [] => []).head? == some true) =
          w.getD (natOfWord vWord) false := by
      have hdrop : (w.drop (natOfWord vWord)).head? = w[natOfWord vWord]? := by
        simp [List.head?_drop]
      have hgd : w.getD (natOfWord vWord) false = (w[natOfWord vWord]?).getD false := by
        simp [List.getD_eq_getElem?_getD]
      rw [hgd, ← hdrop]
      cases w.drop (natOfWord vWord) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
    rw [hgetD_eq] at hnorm
    have hfinal := evalOut_cond_true (pF := .const [false]) hcond' rfl hnorm
    have htot :
        10 * (inp.length + 1) +
          ((inp.length + 1 + (inp.length + 1) +
            natOfWord vWord * (5 * inp.length + 5 + (15 * inp.length + 19) + 1) + 1 + 1 + 1) + 3) +
          1 ≤ 40 * (inp.length + 1) ^ 2 := by
      have hvw : natOfWord vWord ≤ inp.length := by omega
      nlinarith
    exact evalOut_mono htot hfinal
  · have hcond' : evalOut (.comp (.arith .le) (.pair .fst (.comp .len .snd))) inp
        (10 * (inp.length + 1)) = some [false] :=
      evalOut_mono hcondFuel (by simpa [hle] using hcond)
    have hgetD_false : w.getD (natOfWord vWord) false = false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : w.length ≤ natOfWord vWord)]
    have hc : evalOut (.const [false]) inp 2 = some [false] := by
      unfold evalOut; simp [evalSteps, spendFuel]
    have hfinal := evalOut_cond_false
      (pT := normBoolProg (.comp .headBit (.foldNat .fst .snd (.comp .tail (.comp .fst .snd)))))
      hcond' (by simp) hc
    rw [hgetD_false]
    have htot : 10 * (inp.length + 1) + 2 + 1 ≤ 40 * (inp.length + 1) ^ 2 := by nlinarith
    exact evalOut_mono htot hfinal

/-- Helper `Prog` evaluating a single encoded CNF literal on `pairWord litWord w`. -/
def evalLitProg : Prog :=
  .comp .eqPair
    (.pair
      (.comp bitLookupProg (.pair (.comp .fst .fst) .snd))
      (normBoolProg (.comp .headBit (.comp .snd .fst))))

/-- Correctness and quadratic step bound for `evalLitProg`. -/
theorem evalLitProg_correct (litWord w : Word) :
    let inp := pairWord litWord w
    evalOut evalLitProg inp (100 * (inp.length + 1) ^ 2) =
      some [evalCNFLit w (decodeCNFLit litWord)] := by
  intro inp
  have hfst : evalOut .fst inp (inp.length + 1) = some litWord := by
    unfold evalOut; simp [evalSteps, spendFuel, inp]
  have hsnd : evalOut .snd inp (inp.length + 1) = some w := by
    unfold evalOut; simp [evalSteps, spendFuel, inp]
  have hvar := evalOut_comp hfst
    (show evalOut .fst litWord (litWord.length + 1) = some (unpairWord litWord).1 by
      unfold evalOut; simp [evalSteps, spendFuel])
  have hpolSnd := evalOut_comp hfst
    (show evalOut .snd litWord (litWord.length + 1) = some (unpairWord litWord).2 by
      unfold evalOut; simp [evalSteps, spendFuel])
  have hpolHd : evalOut .headBit (unpairWord litWord).2 1 =
      some (match (unpairWord litWord).2 with | b :: _ => [b] | [] => []) := by
    unfold evalOut; rw [evalSteps.eq_def]; rfl
  have hpol := evalOut_normBoolProg (evalOut_comp hpolSnd hpolHd)
  have hpol_eq :
      ((match (unpairWord litWord).2 with | b :: _ => [b] | [] => []).head? == some true) =
        ((unpairWord litWord).2.head? == some true) := by
    cases (unpairWord litWord).2 with
    | nil => rfl
    | cons b _ => cases b <;> rfl
  rw [hpol_eq] at hpol
  have hgetBit := evalOut_comp (evalOut_pair hvar hsnd)
    (bitLookupProg_correct (unpairWord litWord).1 w)
  have hpairBP := evalOut_pair hgetBit hpol
  have heq :
      evalOut .eqPair
        (pairWord [w.getD (natOfWord (unpairWord litWord).1) false]
          [(unpairWord litWord).2.head? == some true])
        ((pairWord [w.getD (natOfWord (unpairWord litWord).1) false]
          [(unpairWord litWord).2.head? == some true]).length + 1) =
      some [evalCNFLit w (decodeCNFLit litWord)] := by
    unfold evalOut evalCNFLit decodeCNFLit
    simp only [evalSteps, unpairWord_pairWord, spendFuel, le_rfl, ↓reduceIte, Option.map_some,
      Option.some.injEq, List.cons.injEq, and_true]
    cases w.getD (natOfWord (unpairWord litWord).1) false <;>
      cases ((unpairWord litWord).2.head? == some true) <;> rfl
  have hfull := evalOut_comp hpairBP heq
  have hv_le : (unpairWord litWord).1.length ≤ litWord.length := unpairWord_fst_length_le litWord
  have hlit_le : litWord.length ≤ inp.length := by simp only [inp, pairWord_length]; omega
  have hvw_le : (pairWord (unpairWord litWord).1 w).length ≤ inp.length := by
    simp only [inp, pairWord_length]; omega
  have hvw_sq : ((pairWord (unpairWord litWord).1 w).length + 1) ^ 2 ≤ (inp.length + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have htot :
      ((inp.length + 1 + (litWord.length + 1) + 1) + (inp.length + 1) +
        (pairWord (unpairWord litWord).1 w).length + 1 +
        40 * ((pairWord (unpairWord litWord).1 w).length + 1) ^ 2 + 1) +
        ((inp.length + 1 + (litWord.length + 1) + 1 + 1 + 1) + 3) +
        (pairWord [w.getD (natOfWord (unpairWord litWord).1) false]
          [(unpairWord litWord).2.head? == some true]).length + 1 +
        ((pairWord [w.getD (natOfWord (unpairWord litWord).1) false]
          [(unpairWord litWord).2.head? == some true]).length + 1) + 1 ≤
        100 * (inp.length + 1) ^ 2 := by
    have h40 : 40 * ((pairWord (unpairWord litWord).1 w).length + 1) ^ 2 ≤
        40 * (inp.length + 1) ^ 2 := Nat.mul_le_mul_left 40 hvw_sq
    have hlin : inp.length + 1 ≤ (inp.length + 1) ^ 2 := Nat.le_self_pow (by omega) (inp.length + 1)
    have hlen_bit : (pairWord [w.getD (natOfWord (unpairWord litWord).1) false]
        [(unpairWord litWord).2.head? == some true]).length = 4 := by
      simp [pairWord_length]
    rw [hlen_bit]
    omega
  exact evalOut_mono htot hfull

/-- Step body of `evalClauseProg`, factored as a standalone definition for clean unfolding. -/
def evalClauseStepProg : Prog :=
  let getAcc : Prog := .comp .fst .snd
  let getInp : Prog := .comp .snd .snd
  let getCur : Prog := .comp .fst getAcc
  let getSat : Prog := .comp .snd getAcc
  let getHd : Prog := .comp .fst getCur
  let getTl : Prog := .comp .snd getCur
  let litOk : Prog := .comp evalLitProg (.pair getHd (.comp .snd getInp))
  let newSat : Prog := .cond getSat (.const [true]) (normBoolProg litOk)
  .cond (.comp .isNil getCur) getAcc (.pair getTl newSat)

/-- Helper `Prog` evaluating an encoded clause on `pairWord clWord w`. -/
def evalClauseProg : Prog :=
  .comp .snd (.foldNat (.comp .len .fst) (.pair .fst (.const [false])) evalClauseStepProg)

/-- Pure step function for `evalClauseStepProg`. -/
def clauseStepFn (w : Word) (_ : Nat) (acc _ : Word) : Word :=
  let pr := unpairWord acc
  if pr.1.isEmpty then acc
  else pairWord (unpairWord pr.1).2
    [pr.2.head? == some true || evalCNFLit w (decodeCNFLit (unpairWord pr.1).1)]

/-- `decodeWordList` on the empty word is always empty. -/
@[simp] theorem decodeWordList_nil (k : Nat) : decodeWordList k [] = [] := by
  cases k <;> rfl

/-- Exact `.snd` invariant of `clauseStepFn`. -/
private theorem clauseLoop_snd (w inp : Word) :
    ∀ (rem idx : Nat) (cur : Word) (sat : Bool),
      (unpairWord (foldSpec (clauseStepFn w) inp idx rem (pairWord cur [sat]))).2 =
      [sat || ((decodeWordList rem cur).map decodeCNFLit).any (evalCNFLit w)] := by
  intro rem
  induction rem with
  | zero =>
      intro idx cur sat
      simp [decodeWordList]
  | succ rem' ih =>
      intro idx cur sat
      cases cur with
      | nil =>
          simp only [foldSpec_succ, clauseStepFn, unpairWord_pairWord, List.isEmpty_nil, ↓reduceIte]
          simpa [decodeWordList_nil] using ih (idx + 1) [] sat
      | cons b bs =>
          simp only [foldSpec_succ, clauseStepFn, unpairWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.head?_cons, Option.some_beq_some, beq_true]
          have h1 := ih (idx + 1) (unpairWord (b :: bs)).2
            (sat || evalCNFLit w (decodeCNFLit (unpairWord (b :: bs)).1))
          rw [h1]
          simp [decodeWordList, Bool.or_assoc]

/-- Correctness and cubic step bound for `evalClauseProg`. -/
theorem evalClauseProg_correct (clWord w : Word) :
    let inp := pairWord clWord w
    evalOut evalClauseProg inp (3000 * (inp.length + 1) ^ 3) =
      some [evalCNFClause w (decodeCNFClause clWord)] := by
  intro inp
  have hfst : evalOut .fst inp (inp.length + 1) = some clWord := by
    unfold evalOut; simp [evalSteps, spendFuel, inp]
  have hlenCl : evalOut .len clWord (clWord.length + 1) = some (wordOfNat clWord.length) := by
    unfold evalOut; simp [evalSteps, spendFuel]
  have hboundEv := evalOut_comp hfst hlenCl
  have hcFalse : evalOut (.const [false]) inp 2 = some [false] := by
    unfold evalOut; simp [evalSteps, spendFuel]
  have hinitEv := evalOut_pair hfst hcFalse
  have hcl_le : clWord.length ≤ inp.length := by simp only [inp, pairWord_length]; omega
  have hw_le : w.length ≤ inp.length := by simp only [inp, pairWord_length]; omega
  let Inv : Nat → Word → Prop := fun _ acc =>
    ∃ cur : Word, ∃ sat : Bool, cur.length ≤ clWord.length ∧ acc = pairWord cur [sat]
  have hfold := evalOut_foldNat_of_spec (stepFn := clauseStepFn w) (Inv := Inv)
    (argBound := 10 * inp.length + 10) (stepCost := 1900 * (inp.length + 1) ^ 2)
    hboundEv hinitEv ⟨clWord, false, le_rfl, rfl⟩
    (fun k acc hk ⟨cur, sat, hcur_le, hacc_eq⟩ => by
      rw [natOfWord_wordOfNat] at hk
      subst hacc_eq
      let acc := pairWord cur [sat]
      let arg := pairWord (wordOfNat k) (pairWord acc inp)
      have hk_len : (wordOfNat k).length ≤ inp.length :=
        le_trans (wordOfNat_length_le k) (by omega)
      have hacc_len : acc.length ≤ 2 * inp.length + 2 := by
        simp only [acc, pairWord_length, List.length_singleton]; omega
      have harg_le : arg.length ≤ 10 * inp.length + 10 := by
        simp only [arg, pairWord_length]; omega
      have hsndA : evalOut .snd arg (arg.length + 1) = some (pairWord acc inp) := by
        unfold evalOut; simp [evalSteps, spendFuel, arg]
      have hgetAcc := evalOut_comp hsndA
        (show evalOut .fst (pairWord acc inp) ((pairWord acc inp).length + 1) = some acc by
          unfold evalOut; simp [evalSteps, spendFuel])
      have hgetInp := evalOut_comp hsndA
        (show evalOut .snd (pairWord acc inp) ((pairWord acc inp).length + 1) = some inp by
          unfold evalOut; simp [evalSteps, spendFuel])
      have hgetCur := evalOut_comp hgetAcc
        (show evalOut .fst acc (acc.length + 1) = some cur by
          unfold evalOut; simp [evalSteps, spendFuel, acc])
      have hgetSat := evalOut_comp hgetAcc
        (show evalOut .snd acc (acc.length + 1) = some [sat] by
          unfold evalOut; simp [evalSteps, spendFuel, acc])
      have hisNil := evalOut_comp hgetCur
        (show evalOut .isNil cur 1 = some [cur.isEmpty] by unfold evalOut; simp [evalSteps])
      have hstepEv :
          evalOut evalClauseStepProg arg (1900 * (inp.length + 1) ^ 2) =
            some (clauseStepFn w k acc inp) := by
        cases cur with
        | nil =>
            have hbr := evalOut_cond_true
              (pF := .pair (.comp .snd (.comp .fst (.comp .fst .snd)))
                (.cond (.comp .snd (.comp .fst .snd)) (.const [true])
                  (normBoolProg (.comp evalLitProg
                    (.pair (.comp .fst (.comp .fst (.comp .fst .snd)))
                      (.comp .snd (.comp .snd .snd)))))))
              hisNil rfl hgetAcc
            have hc :
                (arg.length + 1 + ((pairWord acc inp).length + 1) + 1 + (acc.length + 1) + 1 +
                  1 + 1) + (arg.length + 1 + ((pairWord acc inp).length + 1) + 1) + 1 ≤
                  1900 * (inp.length + 1) ^ 2 := by
              simp only [pairWord_length] at harg_le ⊢; nlinarith
            simpa [evalClauseStepProg, clauseStepFn, acc] using evalOut_mono hc hbr
        | cons b bs =>
            let cur' := b :: bs
            let hd := (unpairWord cur').1
            let tl := (unpairWord cur').2
            have hcur'_le : cur'.length ≤ clWord.length := hcur_le
            have hgetHd := evalOut_comp hgetCur
              (show evalOut .fst cur' (cur'.length + 1) = some hd by
                unfold evalOut; simp [evalSteps, spendFuel, hd])
            have hgetTl := evalOut_comp hgetCur
              (show evalOut .snd cur' (cur'.length + 1) = some tl by
                unfold evalOut; simp [evalSteps, spendFuel, tl])
            have hgetW := evalOut_comp hgetInp
              (show evalOut .snd inp (inp.length + 1) = some w by
                unfold evalOut; simp [evalSteps, spendFuel, inp])
            have hlitOk := evalOut_comp (evalOut_pair hgetHd hgetW) (evalLitProg_correct hd w)
            have hhd_le : hd.length ≤ cur'.length := unpairWord_fst_length_le cur'
            have htl_le : tl.length ≤ cur'.length := unpairWord_snd_length_le cur'
            have hhw_le : (pairWord hd w).length + 1 ≤ 3 * (inp.length + 1) := by
              simp only [pairWord_length]; omega
            have hhw_sq : ((pairWord hd w).length + 1) ^ 2 ≤ 9 * (inp.length + 1) ^ 2 := by
              calc
                ((pairWord hd w).length + 1) ^ 2 ≤ (3 * (inp.length + 1)) ^ 2 :=
                  Nat.pow_le_pow_left hhw_le 2
                _ = 9 * (inp.length + 1) ^ 2 := by ring
            have hlitNorm := evalOut_normBoolProg hlitOk
            have hlitNorm_eq :
                ([evalCNFLit w (decodeCNFLit hd)].head? == some true) =
                  evalCNFLit w (decodeCNFLit hd) := by
              cases evalCNFLit w (decodeCNFLit hd) <;> rfl
            rw [hlitNorm_eq] at hlitNorm
            have hnewSat :
                evalOut (.cond (.comp .snd (.comp .fst .snd)) (.const [true])
                    (normBoolProg (.comp evalLitProg (.pair (.comp .fst (.comp .fst (.comp .fst .snd)))
                      (.comp .snd (.comp .snd .snd)))))) arg
                  (1500 * (inp.length + 1) ^ 2) =
                some [sat || evalCNFLit w (decodeCNFLit hd)] := by
              cases sat with
              | true =>
                  have hcT : evalOut (.const [true]) arg 2 = some [true] := by
                    unfold evalOut; simp [evalSteps, spendFuel]
                  have hbr := evalOut_cond_true
                    (pF := normBoolProg (.comp evalLitProg
                      (.pair (.comp .fst (.comp .fst (.comp .fst .snd)))
                        (.comp .snd (.comp .snd .snd)))))
                    hgetSat rfl hcT
                  have hcost :
                      arg.length + 1 + ((pairWord acc inp).length + 1) + 1 + (acc.length + 1) + 1 +
                        2 + 1 ≤ 1500 * (inp.length + 1) ^ 2 := by
                    simp only [pairWord_length] at harg_le ⊢; nlinarith
                  exact evalOut_mono hcost hbr
              | false =>
                  have hbr := evalOut_cond_false (pT := .const [true]) hgetSat (by simp) hlitNorm
                  have hcost :
                      arg.length + 1 + ((pairWord acc inp).length + 1) + 1 + (acc.length + 1) + 1 +
                        ((arg.length + 1 + ((pairWord acc inp).length + 1) + 1 + (acc.length + 1) + 1 +
                          (cur'.length + 1) + 1) +
                          (arg.length + 1 + ((pairWord acc inp).length + 1) + 1 + (inp.length + 1) + 1) +
                          (pairWord hd w).length + 1 +
                          100 * ((pairWord hd w).length + 1) ^ 2 + 1 + 3) + 1 ≤
                        1500 * (inp.length + 1) ^ 2 := by
                    simp only [pairWord_length] at harg_le hhw_le ⊢; nlinarith
                  exact evalOut_mono hcost hbr
            have hpairOut := evalOut_pair hgetTl hnewSat
            have hbr := evalOut_cond_false (pT := .comp .fst .snd) hisNil (by simp) hpairOut
            have hcost :
                (arg.length + 1 + ((pairWord acc inp).length + 1) + 1 + (acc.length + 1) + 1 + 1 + 1) +
                  ((arg.length + 1 + ((pairWord acc inp).length + 1) + 1 + (acc.length + 1) + 1 +
                    (cur'.length + 1) + 1) + 1500 * (inp.length + 1) ^ 2 +
                    (pairWord tl [sat || evalCNFLit w (decodeCNFLit hd)]).length + 1) + 1 ≤
                  1900 * (inp.length + 1) ^ 2 := by
              simp only [pairWord_length, List.length_singleton] at harg_le ⊢; nlinarith
            simpa [evalClauseStepProg, clauseStepFn, acc, cur', hd, tl] using evalOut_mono hcost hbr
      refine ⟨harg_le, hstepEv, ?_⟩
      cases cur with
      | nil => exact ⟨[], sat, by omega, by simp [clauseStepFn]⟩
      | cons b bs =>
          exact ⟨(unpairWord (b :: bs)).2,
            sat || evalCNFLit w (decodeCNFLit (unpairWord (b :: bs)).1),
            le_trans (unpairWord_snd_length_le _) hcur_le,
            by simp [clauseStepFn]⟩)
  rw [natOfWord_wordOfNat] at hfold
  set finalAcc := foldSpec (clauseStepFn w) inp 0 clWord.length (pairWord clWord [false])
  have hsndOut : evalOut .snd finalAcc (finalAcc.length + 1) = some (unpairWord finalAcc).2 := by
    unfold evalOut; simp [evalSteps, spendFuel]
  have hfinalEv := evalOut_comp hfold hsndOut
  have hfinal_snd : (unpairWord finalAcc).2 = [evalCNFClause w (decodeCNFClause clWord)] := by
    simpa [finalAcc, evalCNFClause, decodeCNFClause] using clauseLoop_snd w inp clWord.length 0 clWord false
  rw [hfinal_snd] at hfinalEv
  have hfinal_len : finalAcc.length ≤ 2 * clWord.length + 2 := by
    have hinv : ∀ (rem idx : Nat) (cur : Word) (sat : Bool),
        cur.length ≤ clWord.length →
        (foldSpec (clauseStepFn w) inp idx rem (pairWord cur [sat])).length ≤ 2 * clWord.length + 2 := by
      intro rem; induction rem with
      | zero =>
          intro idx cur sat hc
          simp only [foldSpec_zero, pairWord_length, List.length_singleton]; omega
      | succ rem' ih =>
          intro idx cur sat hc
          cases cur with
          | nil => simpa [foldSpec_succ, clauseStepFn] using ih (idx + 1) [] sat hc
          | cons b bs =>
              simpa [foldSpec_succ, clauseStepFn] using
                ih (idx + 1) (unpairWord (b :: bs)).2
                  (sat || evalCNFLit w (decodeCNFLit (unpairWord (b :: bs)).1))
                  (le_trans (unpairWord_snd_length_le _) hc)
    exact hinv clWord.length 0 clWord false le_rfl
  have htot :
      ((inp.length + 1 + (clWord.length + 1) + 1) +
        (inp.length + 1 + 2 + (pairWord clWord [false]).length + 1) +
        clWord.length * (10 * inp.length + 10 + 1900 * (inp.length + 1) ^ 2 + 1) + 1) +
        (finalAcc.length + 1) + 1 ≤ 3000 * (inp.length + 1) ^ 3 := by
    simp only [pairWord_length, List.length_singleton]
    nlinarith
  exact evalOut_mono htot hfinalEv

/-- Step body of `evalCNFBodyProg`, factored as a standalone definition for clean unfolding. -/
def evalCNFBodyStepProg : Prog :=
  let getAcc : Prog := .comp .fst .snd
  let getInp : Prog := .comp .snd .snd
  let getCur : Prog := .comp .fst getAcc
  let getAll : Prog := .comp .snd getAcc
  let getHd : Prog := .comp .fst getCur
  let getTl : Prog := .comp .snd getCur
  let clOk : Prog := .comp evalClauseProg (.pair getHd (.comp .snd getInp))
  let newAll : Prog := .cond getAll (normBoolProg clOk) (.const [false])
  .cond (.comp .isNil getCur) getAcc (.pair getTl newAll)

/-- Helper `Prog` evaluating an encoded CNF body on `pairWord body w`. -/
def evalCNFBodyProg : Prog :=
  .comp .snd (.foldNat (.comp .len .fst) (.pair .fst (.const [true])) evalCNFBodyStepProg)

/-- Pure step function for `evalCNFBodyStepProg`. -/
def cnfBodyStepFn (w : Word) (_ : Nat) (acc _ : Word) : Word :=
  let pr := unpairWord acc
  if pr.1.isEmpty then acc
  else pairWord (unpairWord pr.1).2
    [(pr.2.head? == some true) && evalCNFClause w (decodeCNFClause (unpairWord pr.1).1)]

/-- Exact `.snd` invariant of `cnfBodyStepFn`. -/
private theorem cnfBodyLoop_snd (w inp : Word) :
    ∀ (rem idx : Nat) (cur : Word) (allOk : Bool),
      (unpairWord (foldSpec (cnfBodyStepFn w) inp idx rem (pairWord cur [allOk]))).2 =
      [allOk && ((decodeWordList rem cur).map decodeCNFClause).all (evalCNFClause w)] := by
  intro rem
  induction rem with
  | zero =>
      intro idx cur allOk
      simp [decodeWordList]
  | succ rem' ih =>
      intro idx cur allOk
      cases cur with
      | nil =>
          simp only [foldSpec_succ, cnfBodyStepFn, unpairWord_pairWord, List.isEmpty_nil, ↓reduceIte]
          simpa [decodeWordList_nil] using ih (idx + 1) [] allOk
      | cons b bs =>
          simp only [foldSpec_succ, cnfBodyStepFn, unpairWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.head?_cons, Option.some_beq_some, beq_true]
          have h1 := ih (idx + 1) (unpairWord (b :: bs)).2
            (allOk && evalCNFClause w (decodeCNFClause (unpairWord (b :: bs)).1))
          rw [h1]
          simp [decodeWordList, Bool.and_assoc]

/-- Correctness and quartic step bound for `evalCNFBodyProg`. -/
theorem evalCNFBodyProg_correct (body w : Word) :
    let inp := pairWord body w
    evalOut evalCNFBodyProg inp (200000 * (inp.length + 1) ^ 4) =
      some [evalCNFFormula w (decodeCNFBody body)] := by
  intro inp
  have hfst : evalOut .fst inp (inp.length + 1) = some body := by
    unfold evalOut; simp [evalSteps, spendFuel, inp]
  have hlenB : evalOut .len body (body.length + 1) = some (wordOfNat body.length) := by
    unfold evalOut; simp [evalSteps, spendFuel]
  have hboundEv := evalOut_comp hfst hlenB
  have hcTrue : evalOut (.const [true]) inp 2 = some [true] := by
    unfold evalOut; simp [evalSteps, spendFuel]
  have hinitEv := evalOut_pair hfst hcTrue
  have hbody_le : body.length ≤ inp.length := by simp only [inp, pairWord_length]; omega
  have hw_le : w.length ≤ inp.length := by simp only [inp, pairWord_length]; omega
  let Inv : Nat → Word → Prop := fun _ acc =>
    ∃ cur : Word, ∃ allOk : Bool, cur.length ≤ body.length ∧ acc = pairWord cur [allOk]
  have hfold := evalOut_foldNat_of_spec (stepFn := cnfBodyStepFn w) (Inv := Inv)
    (argBound := 10 * inp.length + 10) (stepCost := 140000 * (inp.length + 1) ^ 3)
    hboundEv hinitEv ⟨body, true, le_rfl, rfl⟩
    (fun k acc hk ⟨cur, allOk, hcur_le, hacc_eq⟩ => by
      rw [natOfWord_wordOfNat] at hk
      subst hacc_eq
      let acc := pairWord cur [allOk]
      let arg := pairWord (wordOfNat k) (pairWord acc inp)
      have hk_len : (wordOfNat k).length ≤ inp.length :=
        le_trans (wordOfNat_length_le k) (by omega)
      have hacc_len : acc.length ≤ 2 * inp.length + 2 := by
        simp only [acc, pairWord_length, List.length_singleton]; omega
      have harg_le : arg.length ≤ 10 * inp.length + 10 := by
        simp only [arg, pairWord_length]; omega
      have hsndA : evalOut .snd arg (arg.length + 1) = some (pairWord acc inp) := by
        unfold evalOut; simp [evalSteps, spendFuel, arg]
      have hgetAcc := evalOut_comp hsndA
        (show evalOut .fst (pairWord acc inp) ((pairWord acc inp).length + 1) = some acc by
          unfold evalOut; simp [evalSteps, spendFuel])
      have hgetInp := evalOut_comp hsndA
        (show evalOut .snd (pairWord acc inp) ((pairWord acc inp).length + 1) = some inp by
          unfold evalOut; simp [evalSteps, spendFuel])
      have hgetCur := evalOut_comp hgetAcc
        (show evalOut .fst acc (acc.length + 1) = some cur by
          unfold evalOut; simp [evalSteps, spendFuel, acc])
      have hgetAll := evalOut_comp hgetAcc
        (show evalOut .snd acc (acc.length + 1) = some [allOk] by
          unfold evalOut; simp [evalSteps, spendFuel, acc])
      have hisNil := evalOut_comp hgetCur
        (show evalOut .isNil cur 1 = some [cur.isEmpty] by unfold evalOut; simp [evalSteps])
      have hpos2 : 1 ≤ (inp.length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      have hstepEv :
          evalOut evalCNFBodyStepProg arg (140000 * (inp.length + 1) ^ 3) =
            some (cnfBodyStepFn w k acc inp) := by
        cases cur with
        | nil =>
            have hbr := evalOut_cond_true
              (pF := .pair (.comp .snd (.comp .fst (.comp .fst .snd)))
                (.cond (.comp .snd (.comp .fst .snd))
                  (normBoolProg (.comp evalClauseProg
                    (.pair (.comp .fst (.comp .fst (.comp .fst .snd)))
                      (.comp .snd (.comp .snd .snd))))) (.const [false])))
              hisNil rfl hgetAcc
            have hc :
                (arg.length + 1 + ((pairWord acc inp).length + 1) + 1 + (acc.length + 1) + 1 +
                  1 + 1) + (arg.length + 1 + ((pairWord acc inp).length + 1) + 1) + 1 ≤
                  140000 * (inp.length + 1) ^ 3 := by
              simp only [pairWord_length] at harg_le ⊢
              have hcube : (inp.length + 1) ^ 3 = (inp.length + 1) * (inp.length + 1) ^ 2 := by ring
              nlinarith
            simpa [evalCNFBodyStepProg, cnfBodyStepFn, acc] using evalOut_mono hc hbr
        | cons b bs =>
            let cur' := b :: bs
            let hd := (unpairWord cur').1
            let tl := (unpairWord cur').2
            have hcur'_le : cur'.length ≤ body.length := hcur_le
            have hgetHd := evalOut_comp hgetCur
              (show evalOut .fst cur' (cur'.length + 1) = some hd by
                unfold evalOut; simp [evalSteps, spendFuel, hd])
            have hgetTl := evalOut_comp hgetCur
              (show evalOut .snd cur' (cur'.length + 1) = some tl by
                unfold evalOut; simp [evalSteps, spendFuel, tl])
            have hgetW := evalOut_comp hgetInp
              (show evalOut .snd inp (inp.length + 1) = some w by
                unfold evalOut; simp [evalSteps, spendFuel, inp])
            have hclOk := evalOut_comp (evalOut_pair hgetHd hgetW) (evalClauseProg_correct hd w)
            have hhd_le : hd.length ≤ cur'.length := unpairWord_fst_length_le cur'
            have htl_le : tl.length ≤ cur'.length := unpairWord_snd_length_le cur'
            have hhw_le : (pairWord hd w).length + 1 ≤ 3 * (inp.length + 1) := by
              simp only [pairWord_length]; omega
            have hhw_cube : ((pairWord hd w).length + 1) ^ 3 ≤ 27 * (inp.length + 1) ^ 3 := by
              calc
                ((pairWord hd w).length + 1) ^ 3 ≤ (3 * (inp.length + 1)) ^ 3 :=
                  Nat.pow_le_pow_left hhw_le 3
                _ = 27 * (inp.length + 1) ^ 3 := by ring
            have hclNorm := evalOut_normBoolProg hclOk
            have hclNorm_eq :
                ([evalCNFClause w (decodeCNFClause hd)].head? == some true) =
                  evalCNFClause w (decodeCNFClause hd) := by
              cases evalCNFClause w (decodeCNFClause hd) <;> rfl
            rw [hclNorm_eq] at hclNorm
            have hcube : (inp.length + 1) ^ 3 = (inp.length + 1) * (inp.length + 1) ^ 2 := by ring
            have hnewAll :
                evalOut (.cond (.comp .snd (.comp .fst .snd))
                    (normBoolProg (.comp evalClauseProg (.pair (.comp .fst (.comp .fst (.comp .fst .snd)))
                      (.comp .snd (.comp .snd .snd))))) (.const [false])) arg
                  (120000 * (inp.length + 1) ^ 3) =
                some [allOk && evalCNFClause w (decodeCNFClause hd)] := by
              cases allOk with
              | false =>
                  have hcF : evalOut (.const [false]) arg 2 = some [false] := by
                    unfold evalOut; simp [evalSteps, spendFuel]
                  have hbr := evalOut_cond_false
                    (pT := normBoolProg (.comp evalClauseProg
                      (.pair (.comp .fst (.comp .fst (.comp .fst .snd)))
                        (.comp .snd (.comp .snd .snd)))))
                    hgetAll (by simp) hcF
                  have hcost :
                      arg.length + 1 + ((pairWord acc inp).length + 1) + 1 + (acc.length + 1) + 1 +
                        2 + 1 ≤ 120000 * (inp.length + 1) ^ 3 := by
                    simp only [pairWord_length] at harg_le ⊢; nlinarith
                  exact evalOut_mono hcost hbr
              | true =>
                  have hbr := evalOut_cond_true (pF := .const [false]) hgetAll rfl hclNorm
                  have hcost :
                      arg.length + 1 + ((pairWord acc inp).length + 1) + 1 + (acc.length + 1) + 1 +
                        ((arg.length + 1 + ((pairWord acc inp).length + 1) + 1 + (acc.length + 1) + 1 +
                          (cur'.length + 1) + 1) +
                          (arg.length + 1 + ((pairWord acc inp).length + 1) + 1 + (inp.length + 1) + 1) +
                          (pairWord hd w).length + 1 +
                          3000 * ((pairWord hd w).length + 1) ^ 3 + 1 + 3) + 1 ≤
                        120000 * (inp.length + 1) ^ 3 := by
                    have h3000 : 3000 * ((pairWord hd w).length + 1) ^ 3 ≤
                        81000 * (inp.length + 1) ^ 3 := by linarith [hhw_cube]
                    have hlin3 : inp.length + 1 ≤ (inp.length + 1) ^ 3 :=
                      Nat.le_self_pow (by omega) (inp.length + 1)
                    simp only [pairWord_length] at harg_le hhw_le h3000 ⊢
                    omega
                  exact evalOut_mono hcost hbr
            have hpairOut := evalOut_pair hgetTl hnewAll
            have hbr := evalOut_cond_false (pT := .comp .fst .snd) hisNil (by simp) hpairOut
            have hcost :
                (arg.length + 1 + ((pairWord acc inp).length + 1) + 1 + (acc.length + 1) + 1 + 1 + 1) +
                  ((arg.length + 1 + ((pairWord acc inp).length + 1) + 1 + (acc.length + 1) + 1 +
                    (cur'.length + 1) + 1) + 120000 * (inp.length + 1) ^ 3 +
                    (pairWord tl [allOk && evalCNFClause w (decodeCNFClause hd)]).length + 1) + 1 ≤
                  140000 * (inp.length + 1) ^ 3 := by
              simp only [pairWord_length, List.length_singleton] at harg_le ⊢; nlinarith
            simpa [evalCNFBodyStepProg, cnfBodyStepFn, acc, cur', hd, tl] using evalOut_mono hcost hbr
      refine ⟨harg_le, hstepEv, ?_⟩
      cases cur with
      | nil => exact ⟨[], allOk, by omega, by simp [cnfBodyStepFn]⟩
      | cons b bs =>
          exact ⟨(unpairWord (b :: bs)).2,
            allOk && evalCNFClause w (decodeCNFClause (unpairWord (b :: bs)).1),
            le_trans (unpairWord_snd_length_le _) hcur_le,
            by simp [cnfBodyStepFn]⟩)
  rw [natOfWord_wordOfNat] at hfold
  set finalAcc := foldSpec (cnfBodyStepFn w) inp 0 body.length (pairWord body [true])
  have hsndOut : evalOut .snd finalAcc (finalAcc.length + 1) = some (unpairWord finalAcc).2 := by
    unfold evalOut; simp [evalSteps, spendFuel]
  have hfinalEv := evalOut_comp hfold hsndOut
  have hfinal_snd : (unpairWord finalAcc).2 = [evalCNFFormula w (decodeCNFBody body)] := by
    simpa [finalAcc, evalCNFFormula, decodeCNFBody] using
      cnfBodyLoop_snd w inp body.length 0 body true
  rw [hfinal_snd] at hfinalEv
  have hfinal_len : finalAcc.length ≤ 2 * body.length + 2 := by
    have hinv : ∀ (rem idx : Nat) (cur : Word) (allOk : Bool),
        cur.length ≤ body.length →
        (foldSpec (cnfBodyStepFn w) inp idx rem (pairWord cur [allOk])).length ≤
          2 * body.length + 2 := by
      intro rem; induction rem with
      | zero =>
          intro idx cur allOk hc
          simp only [foldSpec_zero, pairWord_length, List.length_singleton]; omega
      | succ rem' ih =>
          intro idx cur allOk hc
          cases cur with
          | nil => simpa [foldSpec_succ, cnfBodyStepFn] using ih (idx + 1) [] allOk hc
          | cons b bs =>
              simpa [foldSpec_succ, cnfBodyStepFn] using
                ih (idx + 1) (unpairWord (b :: bs)).2
                  (allOk && evalCNFClause w (decodeCNFClause (unpairWord (b :: bs)).1))
                  (le_trans (unpairWord_snd_length_le _) hc)
    exact hinv body.length 0 body true le_rfl
  have hpos3 : 1 ≤ (inp.length + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hpow4 : (inp.length + 1) ^ 4 = (inp.length + 1) * (inp.length + 1) ^ 3 := by ring
  have htot :
      ((inp.length + 1 + (body.length + 1) + 1) +
        (inp.length + 1 + 2 + (pairWord body [true]).length + 1) +
        body.length * (10 * inp.length + 10 + 140000 * (inp.length + 1) ^ 3 + 1) + 1) +
        (finalAcc.length + 1) + 1 ≤ 200000 * (inp.length + 1) ^ 4 := by
    simp only [pairWord_length, List.length_singleton]
    have hcube_ge : inp.length + 1 ≤ (inp.length + 1) ^ 3 := by
      have : 1 ≤ (inp.length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      have hc3 : (inp.length + 1) ^ 3 = (inp.length + 1) * (inp.length + 1) ^ 2 := by ring
      nlinarith
    nlinarith
  exact evalOut_mono htot hfinalEv

/-- Polynomial-time verifier language for `cnfSatLang`: accepts `pairWord x w` iff `decodeCNF x`
succeeds and `w` satisfies the decoded CNF formula. -/
def cnfVerifierLang (z : Word) : Bool :=
  let pr := unpairWord z
  match decodeCNF pr.1 with
  | none => false
  | some φ => evalCNFFormula pr.2 φ

/-- Concrete polynomial-time `Prog` deciding `cnfVerifierLang`. -/
def cnfVerifierProg : Prog :=
  let x1 : Prog := .fst
  let x2 : Prog := .comp .tail x1
  let x3 : Prog := .comp .tail x2
  let body : Prog := .comp .tail x3
  let evalBody : Prog := .comp evalCNFBodyProg (.pair body .snd)
  .cond (.comp .headBit x1)
    (.cond (.comp .headBit x2)
      (.cond (.comp .headBit x3) evalBody (.const [false]))
      (.const [false]))
    (.const [false])

/-- `cnfVerifierLang` lies in `InP` (with explicit quartic polynomial clock). -/
theorem cnfVerifierLang_inP : InP cnfVerifierLang := by
  refine ⟨cnfVerifierProg, 20000000, 4, fun z => ?_⟩
  let x := (unpairWord z).1
  let w := (unpairWord z).2
  have hx_le : x.length ≤ z.length := unpairWord_fst_length_le z
  have hw_le : w.length ≤ z.length := unpairWord_snd_length_le z
  have hfst : evalOut .fst z (z.length + 1) = some x := by
    unfold evalOut; simp [evalSteps, spendFuel, x]
  have hsnd : evalOut .snd z (z.length + 1) = some w := by
    unfold evalOut; simp [evalSteps, spendFuel, w]
  have hpos3 : 1 ≤ (z.length + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hpow4 : (z.length + 1) ^ 4 = (z.length + 1) * (z.length + 1) ^ 3 := by ring
  have hcF : evalOut (.const [false]) z 2 = some [false] := by
    unfold evalOut; simp [evalSteps, spendFuel]
  have hhd : ∀ (u : Word), evalOut .headBit u 1 =
      some (match u with | b :: _ => [b] | [] => []) := by
    intro u; unfold evalOut; rw [evalSteps.eq_def]; rfl
  have htl : ∀ (u : Word), evalOut .tail u 1 = some u.tail := by
    intro u; unfold evalOut; simp [evalSteps]
  have h1 := evalOut_comp hfst (hhd x)
  have ht2 := evalOut_comp hfst (htl x)
  have h2 := evalOut_comp ht2 (hhd x.tail)
  have ht3 := evalOut_comp ht2 (htl x.tail)
  have h3 := evalOut_comp ht3 (hhd x.tail.tail)
  have hbody := evalOut_comp ht3 (htl x.tail.tail)
  let pBranch3 : Prog := .cond (.comp .headBit (.comp .tail (.comp .tail .fst)))
    (.comp evalCNFBodyProg (.pair (.comp .tail (.comp .tail (.comp .tail .fst))) .snd))
    (.const [false])
  let pBranch2 : Prog := .cond (.comp .headBit (.comp .tail .fst)) pBranch3 (.const [false])
  cases hx : x with
  | nil =>
      have hbr := evalOut_cond_false (pT := pBranch2) (by simpa [hx] using h1) (by simp) hcF
      have htot : (z.length + 1 + 1 + 1) + 2 + 1 ≤ polyClock 20000000 4 z.length := by
        unfold polyClock; nlinarith
      simpa [cnfVerifierProg, pBranch2, pBranch3, cnfVerifierLang, x, hx, decodeCNF] using
        evalOut_mono htot hbr
  | cons b1 r1 =>
      cases b1 with
      | false =>
          have hbr := evalOut_cond_false (pT := pBranch2) (by simpa [hx] using h1) (by simp) hcF
          have htot : (z.length + 1 + 1 + 1) + 2 + 1 ≤ polyClock 20000000 4 z.length := by
            unfold polyClock; nlinarith
          simpa [cnfVerifierProg, pBranch2, pBranch3, cnfVerifierLang, x, hx, decodeCNF] using
            evalOut_mono htot hbr
      | true =>
          cases r1 with
          | nil =>
              have hbr2 := evalOut_cond_false (pT := pBranch3) (by simpa [hx] using h2) (by simp) hcF
              have hbr1 := evalOut_cond_true (pF := .const [false]) (by simpa [hx] using h1) rfl hbr2
              have htot : (z.length + 1 + 1 + 1) +
                  ((z.length + 1 + 1 + 1 + 1 + 1) + 2 + 1) + 1 ≤
                  polyClock 20000000 4 z.length := by
                unfold polyClock; nlinarith
              simpa [cnfVerifierProg, pBranch2, pBranch3, cnfVerifierLang, x, hx, decodeCNF] using
                evalOut_mono htot hbr1
          | cons b2 r2 =>
              cases b2 with
              | false =>
                  have hbr2 := evalOut_cond_false (pT := pBranch3) (by simpa [hx] using h2) (by simp) hcF
                  have hbr1 := evalOut_cond_true (pF := .const [false]) (by simpa [hx] using h1) rfl hbr2
                  have htot : (z.length + 1 + 1 + 1) +
                      ((z.length + 1 + 1 + 1 + 1 + 1) + 2 + 1) + 1 ≤
                      polyClock 20000000 4 z.length := by
                    unfold polyClock; nlinarith
                  simpa [cnfVerifierProg, pBranch2, pBranch3, cnfVerifierLang, x, hx, decodeCNF] using
                    evalOut_mono htot hbr1
              | true =>
                  cases r2 with
                  | nil =>
                      have hbr3 := evalOut_cond_false
                        (pT := .comp evalCNFBodyProg (.pair (.comp .tail (.comp .tail (.comp .tail .fst))) .snd))
                        (by simpa [hx] using h3) (by simp) hcF
                      have hbr2 := evalOut_cond_true (pF := .const [false]) (by simpa [hx] using h2) rfl hbr3
                      have hbr1 := evalOut_cond_true (pF := .const [false]) (by simpa [hx] using h1) rfl hbr2
                      have htot : (z.length + 1 + 1 + 1) +
                          ((z.length + 1 + 1 + 1 + 1 + 1) +
                            ((z.length + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 2 + 1) + 1) + 1 ≤
                          polyClock 20000000 4 z.length := by
                        unfold polyClock; nlinarith
                      simpa [cnfVerifierProg, pBranch2, pBranch3, cnfVerifierLang, x, hx, decodeCNF] using
                        evalOut_mono htot hbr1
                  | cons b3 r3 =>
                      cases b3 with
                      | false =>
                          have hbr3 := evalOut_cond_false
                            (pT := .comp evalCNFBodyProg (.pair (.comp .tail (.comp .tail (.comp .tail .fst))) .snd))
                            (by simpa [hx] using h3) (by simp) hcF
                          have hbr2 := evalOut_cond_true (pF := .const [false]) (by simpa [hx] using h2) rfl hbr3
                          have hbr1 := evalOut_cond_true (pF := .const [false]) (by simpa [hx] using h1) rfl hbr2
                          have htot : (z.length + 1 + 1 + 1) +
                              ((z.length + 1 + 1 + 1 + 1 + 1) +
                                ((z.length + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 2 + 1) + 1) + 1 ≤
                              polyClock 20000000 4 z.length := by
                            unfold polyClock; nlinarith
                          have htriv := evalCNFFormula_trivialUnsatCNF w
                          simpa [cnfVerifierProg, pBranch2, pBranch3, cnfVerifierLang, x, w, hx, decodeCNF,
                            htriv] using evalOut_mono htot hbr1
                      | true =>
                          have hbody' : evalOut (.comp .tail (.comp .tail (.comp .tail .fst))) z
                              (z.length + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some r3 := by
                            simpa [hx] using hbody
                          have hevalB := evalOut_comp (evalOut_pair hbody' hsnd) (evalCNFBodyProg_correct r3 w)
                          have hbr3 := evalOut_cond_true (pF := .const [false]) (by simpa [hx] using h3) rfl hevalB
                          have hbr2 := evalOut_cond_true (pF := .const [false]) (by simpa [hx] using h2) rfl hbr3
                          have hbr1 := evalOut_cond_true (pF := .const [false]) (by simpa [hx] using h1) rfl hbr2
                          have hr3_le : r3.length ≤ z.length := by
                            have : x.length = r3.length + 3 := by simp [hx]
                            omega
                          have hpw_le : (pairWord r3 w).length + 1 ≤ 3 * (z.length + 1) := by
                            simp only [pairWord_length]; omega
                          have hpw_4 : ((pairWord r3 w).length + 1) ^ 4 ≤ 81 * (z.length + 1) ^ 4 := by
                            calc
                              ((pairWord r3 w).length + 1) ^ 4 ≤ (3 * (z.length + 1)) ^ 4 :=
                                Nat.pow_le_pow_left hpw_le 4
                              _ = 81 * (z.length + 1) ^ 4 := by ring
                          have htot :
                              (z.length + 1 + 1 + 1) +
                                ((z.length + 1 + 1 + 1 + 1 + 1) +
                                  ((z.length + 1 + 1 + 1 + 1 + 1 + 1 + 1) +
                                    ((z.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (z.length + 1) +
                                      (pairWord r3 w).length + 1) +
                                      200000 * ((pairWord r3 w).length + 1) ^ 4 + 1) + 1) + 1) + 1 ≤
                                polyClock 20000000 4 z.length := by
                            unfold polyClock
                            simp only [pairWord_length] at hpw_le hpw_4 ⊢
                            nlinarith
                          simpa [cnfVerifierProg, pBranch2, pBranch3, cnfVerifierLang, x, w, hx, decodeCNF] using
                            evalOut_mono htot hbr1

/-- Concrete `CNF-SAT` lies in `InNP`. -/
theorem cnfSatLang_inNP : InNP cnfSatLang := by
  refine ⟨cnfVerifierLang, cnfVerifierLang_inP, 1, 1, fun x => ?_⟩
  rw [cnfSatLang_iff]
  constructor
  · rintro ⟨φ, hdec, w, hwlen, hsat⟩
    refine ⟨w, by simp [polyClock]; omega, ?_⟩
    simp [cnfVerifierLang, hdec, hsat]
  · rintro ⟨w, hwlen, hver⟩
    simp only [cnfVerifierLang, unpairWord_pairWord] at hver
    cases hdec : decodeCNF x with
    | none => simp [hdec] at hver
    | some φ =>
        simp only [hdec] at hver
        exact ⟨φ, rfl, w, by simp only [polyClock, one_mul, pow_one] at hwlen; exact hwlen, hver⟩

/-- Semantically valid unsatisfiable CNF core `{110} · {0, 1}^*`: every string decodes to the
valid unsatisfiable CNF formula `(x₀) ∧ (¬x₀)`. -/
def cnfTrivialUnsatCore : Lang := fun x =>
  match x with
  | true :: true :: false :: _ => true
  | _ => false

/-- `cnfTrivialUnsatCore` is decidable in `InP` (constant time). -/
theorem cnfTrivialUnsatCore_inP : InP cnfTrivialUnsatCore := by
  let pDec : Prog :=
    .cond .headBit
      (.cond (.comp .headBit .tail)
        (.cond (.comp .isNil (.comp .tail .tail))
          (.const [false])
          (.cond (.comp .headBit (.comp .tail .tail)) (.const [false]) (.const [true])))
        (.const [false]))
      (.const [false])
  refine ⟨pDec, 30, 0, fun x => ?_⟩
  unfold evalOut polyClock
  cases x with
  | nil => simp [pDec, cnfTrivialUnsatCore, evalSteps, spendFuel]
  | cons b1 r1 =>
      cases b1 with
      | false => simp [pDec, cnfTrivialUnsatCore, evalSteps, spendFuel]
      | true =>
          cases r1 with
          | nil => simp [pDec, cnfTrivialUnsatCore, evalSteps, spendFuel]
          | cons b2 r2 =>
              cases b2 with
              | false => simp [pDec, cnfTrivialUnsatCore, evalSteps, spendFuel]
              | true =>
                  cases r2 with
                  | nil => simp [pDec, cnfTrivialUnsatCore, evalSteps, spendFuel]
                  | cons b3 r3 =>
                      cases b3 <;> simp [pDec, cnfTrivialUnsatCore, evalSteps, spendFuel]

/-- For every `n ≥ 3`, `cnfTrivialUnsatCore` has exact slice cardinality `2 ^ (n - 3)`. -/
@[simp] theorem sliceCard_cnfTrivialUnsatCore {n : Nat} (hn : 3 ≤ n) :
    sliceCard cnfTrivialUnsatCore n = 2 ^ (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  unfold sliceCard
  have hset : sliceFinset cnfTrivialUnsatCore (m + 3) =
      (wordsOfLen m).image (fun bs => true :: true :: false :: bs) := by
    ext y
    rw [mem_sliceFinset, Finset.mem_image]
    constructor
    · rintro ⟨hlen, hz⟩
      cases y with
      | nil => simp at hlen
      | cons b1 r1 =>
          cases b1 with
          | false => simp [cnfTrivialUnsatCore] at hz
          | true =>
              cases r1 with
              | nil => simp at hlen
              | cons b2 r2 =>
                  cases b2 with
                  | false => simp [cnfTrivialUnsatCore] at hz
                  | true =>
                      cases r2 with
                      | nil => simp at hlen
                      | cons b3 r3 =>
                          cases b3 with
                          | true => simp [cnfTrivialUnsatCore] at hz
                          | false =>
                              exact ⟨r3, mem_wordsOfLen.mpr (by simpa using hlen), rfl⟩
    · rintro ⟨bs, hbs, rfl⟩
      exact ⟨by simp [mem_wordsOfLen.mp hbs], rfl⟩
  rw [hset, Finset.card_image_of_injective _ (fun _ _ h => by simpa using h), card_wordsOfLen]
  simp

/-- Every string in `zeroPrefixLang` lies in `complLang cnfSatLang`. -/
theorem zeroPrefixLang_subset_compl_cnfSatLang (x : Word) (hx : zeroPrefixLang x = true) :
    complLang cnfSatLang x = true := by
  cases x with
  | nil => simp [zeroPrefixLang] at hx
  | cons b bs =>
      cases b with
      | true => simp [zeroPrefixLang] at hx
      | false => simp [complLang, cnfSatLang, decodeCNF]

/-- Every string in `cnfTrivialUnsatCore` decodes to `trivialUnsatCNF` and lies in
`complLang cnfSatLang`. -/
theorem cnfTrivialUnsatCore_subset_compl_cnfSatLang (x : Word)
    (hx : cnfTrivialUnsatCore x = true) :
    decodeCNF x = some trivialUnsatCNF ∧ complLang cnfSatLang x = true := by
  cases x with
  | nil => simp [cnfTrivialUnsatCore] at hx
  | cons b1 r1 =>
      cases b1 with
      | false => simp [cnfTrivialUnsatCore] at hx
      | true =>
          cases r1 with
          | nil => simp [cnfTrivialUnsatCore] at hx
          | cons b2 r2 =>
              cases b2 with
              | false => simp [cnfTrivialUnsatCore] at hx
              | true =>
                  cases r2 with
                  | nil => simp [cnfTrivialUnsatCore] at hx
                  | cons b3 r3 =>
                      cases b3 with
                      | true => simp [cnfTrivialUnsatCore] at hx
                      | false =>
                          refine ⟨rfl, ?_⟩
                          simp only [complLang, Bool.not_eq_true']
                          by_contra h
                          have htrue : cnfSatLang (true :: true :: false :: r3) = true := by
                            cases hc : cnfSatLang (true :: true :: false :: r3)
                            · exact absurd hc h
                            · rfl
                          obtain ⟨φ, hdec, w, _, hsat⟩ := (cnfSatLang_iff _).mp htrue
                          simp only [decodeCNF, Option.some.injEq] at hdec
                          subst hdec
                          rw [evalCNFFormula_trivialUnsatCNF] at hsat
                          cases hsat

/-- `cnfSatLang` is neither `2 ^ (n - 1)`-partially `P`-bi-immune (refuted by malformed strings
`zeroPrefixLang`) nor `2 ^ (n - 3)`-partially `P`-bi-immune (refuted by valid contradictory CNF
formulas `cnfTrivialUnsatCore`). -/
theorem hpv08_sat_not_dense_partial_bi_immune :
    ¬ IsAEPartialPBiImmune (fun n => 2 ^ (n - 1)) cnfSatLang ∧
    ¬ IsAEPartialPBiImmune (fun n => 2 ^ (n - 3)) cnfSatLang := by
  constructor
  · intro hbi
    obtain ⟨N, hN⟩ := hbi zeroPrefixLang zeroPrefixLang_inP
    let n := max N 1
    have hlt : sliceCard zeroPrefixLang n < 2 ^ (n - 1) :=
      (hN n (le_max_left _ _)).2 (fun x _ hx => zeroPrefixLang_subset_compl_cnfSatLang x hx)
    have hcard : sliceCard zeroPrefixLang n = 2 ^ (n - 1) :=
      sliceCard_zeroPrefixLang (le_max_right _ _)
    omega
  · intro hbi
    obtain ⟨N, hN⟩ := hbi cnfTrivialUnsatCore cnfTrivialUnsatCore_inP
    let n := max N 3
    have hlt : sliceCard cnfTrivialUnsatCore n < 2 ^ (n - 3) :=
      (hN n (le_max_left _ _)).2
        (fun x _ hx => (cnfTrivialUnsatCore_subset_compl_cnfSatLang x hx).2)
    have hcard : sliceCard cnfTrivialUnsatCore n = 2 ^ (n - 3) :=
      sliceCard_cnfTrivialUnsatCore (le_max_right _ _)
    omega

/-! ## Section 3: Preimage Density Transfer and Hard-Core Avoidance -/

/-- **Theorem 1 (`hpv08_m_reduction_preimage_bound`):**
If `L₀ ≤_m^p L₁` via `g ∈ InFP`, `C ∈ InP` satisfies `C ⊆ L₁` (resp. `C ⊆ complLang L₁`), and
`IsAEPartialPBiImmune f L₀`, then the pullback `g⁻¹(C) ∈ InP` satisfies `sliceCard (g⁻¹(C)) n < f n`
for all sufficiently large `n`. -/
theorem hpv08_m_reduction_preimage_bound {f : Nat → Nat} {L₀ L₁ C : Lang} {g : Word → Word}
    (hg : InFP g) (hred : ∀ x : Word, L₀ x = L₁ (g x))
    (hC : InP C) (hbi : IsAEPartialPBiImmune f L₀) :
    InP (fun x => C (g x)) ∧
    ((∀ y : Word, C y = true → L₁ y = true) →
      ∃ N : Nat, ∀ n ≥ N, sliceCard (fun x => C (g x)) n < f n) ∧
    ((∀ y : Word, C y = true → complLang L₁ y = true) →
      ∃ N : Nat, ∀ n ≥ N, sliceCard (fun x => C (g x)) n < f n) := by
  have hpull : InP (fun x => C (g x)) := inP_pullback hg hC
  refine ⟨hpull, ?_, ?_⟩
  · intro hsub
    obtain ⟨N, hN⟩ := hbi (fun x => C (g x)) hpull
    refine ⟨N, fun n hn => (hN n hn).1 (fun x _ hx => ?_)⟩
    rw [hred x]
    exact hsub (g x) hx
  · intro hsub
    obtain ⟨N, hN⟩ := hbi (fun x => C (g x)) hpull
    refine ⟨N, fun n hn => (hN n hn).2 (fun x _ hx => ?_)⟩
    unfold complLang at hsub ⊢
    rw [hred x]
    exact hsub (g x) hx

/-- **Hard-Core Avoidance Corollary (`hpv08_m_reduction_avoids_p_cores`):**
Any polynomial-time many-one reduction `g` from an `f`-partially `P`-bi-immune language `L₀` into
`L₁` must map strictly fewer than `2 * f n` length-`n` inputs into `C₁ ∪ C₀` for any `InP` cores
`C₁ ⊆ L₁` and `C₀ ⊆ complLang L₁`, forcing at least `2 ^ n - 2 * f n` inputs outside both cores. -/
theorem hpv08_m_reduction_avoids_p_cores {f : Nat → Nat} {L₀ L₁ C₁ C₀ : Lang} {g : Word → Word}
    (hg : InFP g) (hred : ∀ x : Word, L₀ x = L₁ (g x))
    (hC₁ : InP C₁) (hC₀ : InP C₀)
    (hsub₁ : ∀ y : Word, C₁ y = true → L₁ y = true)
    (hsub₀ : ∀ y : Word, C₀ y = true → complLang L₁ y = true)
    (hbi : IsAEPartialPBiImmune f L₀) :
    ∃ N : Nat, ∀ n ≥ N,
      sliceCard (fun x => unionLang C₁ C₀ (g x)) n < 2 * f n ∧
      2 ^ n < sliceCard (complLang (fun x => unionLang C₁ C₀ (g x))) n + 2 * f n := by
  obtain ⟨_, h1, _⟩ := hpv08_m_reduction_preimage_bound hg hred hC₁ hbi
  obtain ⟨_, _, h0⟩ := hpv08_m_reduction_preimage_bound hg hred hC₀ hbi
  obtain ⟨N₁, hN₁⟩ := h1 hsub₁
  obtain ⟨N₀, hN₀⟩ := h0 hsub₀
  refine ⟨max N₁ N₀, fun n hn => ?_⟩
  have hb1 := hN₁ n (le_trans (le_max_left _ _) hn)
  have hb0 := hN₀ n (le_trans (le_max_right _ _) hn)
  have hu := sliceCard_union_le (fun x => C₁ (g x)) (fun x => C₀ (g x)) n
  have hsum := sliceCard_add_compl (fun x => unionLang C₁ C₀ (g x)) n
  have heq :
      (fun x => unionLang C₁ C₀ (g x)) = unionLang (fun x => C₁ (g x)) (fun x => C₀ (g x)) := rfl
  rw [heq] at hsum ⊢
  exact ⟨by omega, by omega⟩

/-! ## Section 4: `1-1` `P`-Invertible Reduction Preclusion and `NP` Consequences -/

/-- Pigeonhole length-bucket lemma: if a finite set `S` of binary words has every word of length
at most `B`, then for any threshold `N` with `N ≤ B` there exists a length `n ∈ [N, B]` whose
fiber in `S` satisfies `S.card ≤ (B + 1) * |{y ∈ S : |y| = n}| + 2 ^ N`. -/
theorem pigeonhole_length_bucket (S : Finset Word) (N B : Nat) (hNB : N ≤ B)
    (hlen : ∀ y ∈ S, y.length ≤ B) :
    ∃ n : Nat, N ≤ n ∧ n ≤ B ∧
      S.card ≤ (B + 1) * (S.filter (fun y => y.length = n)).card + 2 ^ N := by
  let S_lt := S.filter (fun y => y.length < N)
  let S_ge := S.filter (fun y => N ≤ y.length)
  have hsplit : S.card = S_lt.card + S_ge.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun y => y.length < N)
    have heq : S.filter (fun y => ¬ y.length < N) = S_ge := by
      ext y; simp [S_ge]
    rw [heq] at h
    exact h.symm
  have hlt_bound : S_lt.card < 2 ^ N := by
    have hsub : S_lt ⊆ (Finset.range N).biUnion wordsOfLen := by
      intro y hy
      rw [Finset.mem_filter] at hy
      rw [Finset.mem_biUnion]
      exact ⟨y.length, Finset.mem_range.mpr hy.2, mem_wordsOfLen.mpr rfl⟩
    exact lt_of_le_of_lt (Finset.card_le_card hsub) (card_words_lt_len N)
  let buckets := (Finset.range (B + 1)).filter (fun n => N ≤ n)
  have hne : buckets.Nonempty := ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl⟩⟩
  have hmaps : ∀ y ∈ S_ge, y.length ∈ buckets := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hlen y hy.1), hy.2⟩
  have hsum_eq :
      S_ge.card = ∑ n ∈ buckets, (S_ge.filter (fun y => y.length = n)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hex_max : ∀ (T : Finset Nat) (f : Nat → Nat), T.Nonempty →
      ∃ a ∈ T, ∀ b ∈ T, f b ≤ f a := by
    intro T f hT
    induction T using Finset.induction_on with
    | empty => exact absurd hT Finset.not_nonempty_empty
    | insert x s hx ih =>
        by_cases hs : s.Nonempty
        · obtain ⟨a, ha, hmax⟩ := ih hs
          by_cases hfx : f a ≤ f x
          · refine ⟨x, Finset.mem_insert_self x s, fun b hb => ?_⟩
            rcases Finset.mem_insert.mp hb with rfl | hbs
            · exact le_rfl
            · exact le_trans (hmax b hbs) hfx
          · refine ⟨a, Finset.mem_insert_of_mem ha, fun b hb => ?_⟩
            rcases Finset.mem_insert.mp hb with rfl | hbs
            · omega
            · exact hmax b hbs
        · have hs_empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
          subst hs_empty
          exact ⟨x, Finset.mem_singleton_self x, fun b hb => by
            rw [Finset.mem_singleton.mp hb]⟩
  obtain ⟨n₀, hn₀_mem, hn₀_max⟩ :=
    hex_max buckets (fun n => (S_ge.filter (fun y => y.length = n)).card) hne
  have hle_sum :
      ∑ n ∈ buckets, (S_ge.filter (fun y => y.length = n)).card ≤
        buckets.card * (S_ge.filter (fun y => y.length = n₀)).card := by
    calc
      ∑ n ∈ buckets, (S_ge.filter (fun y => y.length = n)).card
          ≤ ∑ _n ∈ buckets, (S_ge.filter (fun y => y.length = n₀)).card :=
            Finset.sum_le_sum (fun n hn => hn₀_max n hn)
      _ = buckets.card * (S_ge.filter (fun y => y.length = n₀)).card := by
            rw [Finset.sum_const]; rfl
  have hbuck_le : buckets.card ≤ B + 1 := by
    calc
      buckets.card ≤ (Finset.range (B + 1)).card := Finset.card_filter_le _ _
      _ = B + 1 := Finset.card_range (B + 1)
  have hfilt_le : (S_ge.filter (fun y => y.length = n₀)).card ≤
      (S.filter (fun y => y.length = n₀)).card := by
    apply Finset.card_le_card
    intro y hy
    simp only [Finset.mem_filter, S_ge] at hy ⊢
    exact ⟨hy.1.1, hy.2⟩
  rcases Finset.mem_filter.mp hn₀_mem with ⟨hn0R, hNn0⟩
  have hn0B : n₀ ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn0R)
  refine ⟨n₀, hNn0, hn0B, ?_⟩
  have hmul : buckets.card * (S_ge.filter (fun y => y.length = n₀)).card ≤
      (B + 1) * (S.filter (fun y => y.length = n₀)).card :=
    Nat.mul_le_mul hbuck_le hfilt_le
  omega

/-- Growth helper: for any `c, k, N`, there exists `m ≥ 4` such that
`c * (m + 1) ^ k < (m / 2) ^ (k + 1)` and `(c * (m + 1) ^ k + 1) * 2 ^ (m / 2) + 2 ^ N ≤ 2 ^ (m - 1)`. -/
private theorem exists_pigeonhole_length_subexp (c k N : Nat) :
    ∃ m : Nat, 4 ≤ m ∧
      c * (m + 1) ^ k < (m / 2) ^ (k + 1) ∧
      (c * (m + 1) ^ k + 1) * 2 ^ (m / 2) + 2 ^ N ≤ 2 ^ (m - 1) := by
  obtain ⟨M₁, hM₁⟩ := polyClock_le_two_pow_eventually (4 * (c + 1) * 4 ^ k) k
  let base := max (max M₁ (2 * N + 8)) (4 * (c + 1) * 4 ^ k + 8)
  have hb_M1 : M₁ ≤ base := le_trans (le_max_left _ _) (le_max_left _ _)
  have hb_N : 2 * N + 8 ≤ base := le_trans (le_max_right _ _) (le_max_left _ _)
  have hb_c : 4 * (c + 1) * 4 ^ k + 8 ≤ base := le_max_right _ _
  let m := 4 * base
  have hm4 : 4 ≤ m := by dsimp only [m]; omega
  have hhalf : m / 2 = 2 * base := by dsimp only [m]; omega
  have hmp1_le : m + 1 ≤ 4 * (base + 1) := by dsimp only [m]; omega
  have hdeg : c * (m + 1) ^ k < (m / 2) ^ (k + 1) := by
    rw [hhalf]
    have hbase_ge8 : 8 ≤ base := le_trans (by omega : 8 ≤ 2 * N + 8) hb_N
    have h1 : m + 1 ≤ 3 * (2 * base) := by dsimp only [m]; omega
    have h2 : (m + 1) ^ k ≤ (3 * (2 * base)) ^ k := Nat.pow_le_pow_left h1 k
    rw [Nat.mul_pow] at h2
    have h3 : c * 3 ^ k < 2 * base := by
      have h3k_le : 3 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by omega) k
      have h4pos : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hpos : 1 ≤ (2 * base) ^ k := Nat.one_le_pow _ _ (by omega)
    calc
      c * (m + 1) ^ k ≤ c * (3 ^ k * (2 * base) ^ k) := Nat.mul_le_mul_left c h2
      _ = (c * 3 ^ k) * (2 * base) ^ k := by ring
      _ < (2 * base) * (2 * base) ^ k := Nat.mul_lt_mul_of_pos_right h3 (by omega)
      _ = (2 * base) ^ (k + 1) := by rw [pow_succ']
  have hdom : c * (m + 1) ^ k + 1 ≤ 2 ^ base := by
    have hpc := hM₁ base hb_M1
    unfold polyClock at hpc
    have h1 : (m + 1) ^ k ≤ (4 * (base + 1)) ^ k := Nat.pow_le_pow_left hmp1_le k
    rw [Nat.mul_pow] at h1
    have hpos : 1 ≤ (base + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    have h4pos : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by omega)
    have hmul_le : c * (4 ^ k * (base + 1) ^ k) + 1 ≤
        (4 * (c + 1) * 4 ^ k) * (base + 1) ^ k := by
      have hc1 : c * 4 ^ k + 1 ≤ 4 * (c + 1) * 4 ^ k := by nlinarith
      calc
        c * (4 ^ k * (base + 1) ^ k) + 1
            = (c * 4 ^ k) * (base + 1) ^ k + 1 := by ring
        _ ≤ (c * 4 ^ k) * (base + 1) ^ k + 1 * (base + 1) ^ k := by nlinarith
        _ = (c * 4 ^ k + 1) * (base + 1) ^ k := by ring
        _ ≤ (4 * (c + 1) * 4 ^ k) * (base + 1) ^ k := Nat.mul_le_mul_right _ hc1
    calc
      c * (m + 1) ^ k + 1 ≤ c * (4 ^ k * (base + 1) ^ k) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left c h1) 1
      _ ≤ (4 * (c + 1) * 4 ^ k) * (base + 1) ^ k := hmul_le
      _ ≤ 2 ^ base := hpc
  have hexp : (c * (m + 1) ^ k + 1) * 2 ^ (m / 2) + 2 ^ N ≤ 2 ^ (m - 1) := by
    rw [hhalf]
    have hNle : N ≤ 3 * base := by omega
    have h3b_le : 3 * base + 1 ≤ m - 1 := by dsimp only [m]; omega
    calc
      (c * (m + 1) ^ k + 1) * 2 ^ (2 * base) + 2 ^ N
          ≤ 2 ^ base * 2 ^ (2 * base) + 2 ^ (3 * base) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ hdom)
              (Nat.pow_le_pow_right (by omega) hNle)
      _ = 2 ^ (3 * base) + 2 ^ (3 * base) := by rw [← Nat.pow_add]; ring
      _ = 2 ^ (3 * base + 1) := by ring
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) h3b_le
  exact ⟨m, hm4, hdeg, hexp⟩

/-- Core density-injection obstruction: if `A` (or `complLang A`) receives a `1-1`, `P`-invertible
polynomial-time map `g` of stretch `|g x| ≤ c * (|x| + 1) ^ k` from `zeroPrefixLang`, then `A`
cannot be `2 ^ (intRoot (k + 1) n)`-partially `P`-bi-immune. -/
theorem hpv08_honest_inv_image_obstruction {A : Lang} {g inv : Word → Word} {c k : Nat}
    (hinv : IsPInvertibleWitness g inv)
    (hstretch : ∀ x : Word, (g x).length ≤ c * (x.length + 1) ^ k)
    (hmaps : (∀ x : Word, zeroPrefixLang x = true → A (g x) = true) ∨
             (∀ x : Word, zeroPrefixLang x = true → complLang A (g x) = true)) :
    ¬ IsAEPartialPBiImmune (fun n => 2 ^ (intRoot (k + 1) n)) A := by
  intro hbi
  let img := imageLang g inv zeroPrefixLang
  have himgP : InP img := imageLang_inP hinv.1 hinv.2.1 zeroPrefixLang_inP
  obtain ⟨N, hN⟩ := hbi img himgP
  have hc_pos : 1 ≤ c := by
    by_contra hc0
    have hcz : c = 0 := by omega
    have h0 : g [false, false] = [] :=
      List.eq_nil_of_length_eq_zero (by simpa [hcz] using hstretch [false, false])
    have h1 : g [false, true] = [] :=
      List.eq_nil_of_length_eq_zero (by simpa [hcz] using hstretch [false, true])
    have hinj := isPInvertible_injective hinv (h0.trans h1.symm)
    simp at hinj
  obtain ⟨m, hm4, hdeg, hexp⟩ := exists_pigeonhole_length_subexp c k (max N 1)
  have hB_ge_N : max N 1 ≤ c * (m + 1) ^ k := by
    by_cases hk0 : k = 0
    · exfalso
      let S0 := (wordsOfLen (c + 2)).image g
      have hcard : S0.card = 2 ^ (c + 2) := by
        rw [Finset.card_image_of_injective _ (isPInvertible_injective hinv), card_wordsOfLen]
      have hsub : S0 ⊆ (Finset.range (c + 1)).biUnion wordsOfLen := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
        have hl := hstretch x
        rw [hk0, pow_zero, mul_one] at hl
        rw [Finset.mem_biUnion]
        exact ⟨(g x).length, Finset.mem_range.mpr (by omega), mem_wordsOfLen.mpr rfl⟩
      have hlt := lt_of_le_of_lt (Finset.card_le_card hsub) (card_words_lt_len (c + 1))
      rw [hcard] at hlt
      have : 2 ^ (c + 2) = 2 * 2 ^ (c + 1) := by ring
      omega
    · have hge1 : m + 1 ≤ (m + 1) ^ k := Nat.le_self_pow hk0 (m + 1)
      have h1 : 2 ^ (max N 1) ≤ 2 ^ (m - 1) := by omega
      have hmn : max N 1 ≤ m - 1 := by
        by_contra hlt
        have : 2 ^ (m - 1) < 2 ^ (max N 1) := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      have hcm : m + 1 ≤ c * (m + 1) ^ k :=
        le_trans hge1 (Nat.le_mul_of_pos_left _ hc_pos)
      omega
  let S := (sliceFinset zeroPrefixLang m).image g
  have hScard : S.card = 2 ^ (m - 1) := by
    rw [Finset.card_image_of_injective _ (isPInvertible_injective hinv)]
    exact sliceCard_zeroPrefixLang (by omega)
  have hSlen : ∀ y ∈ S, y.length ≤ c * (m + 1) ^ k := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rw [mem_sliceFinset] at hx
    simpa [hx.1] using hstretch x
  obtain ⟨n₀, hn₀_ge, hn₀_le, hpig⟩ :=
    pigeonhole_length_bucket S (max N 1) (c * (m + 1) ^ k) hB_ge_N hSlen
  rw [hScard] at hpig
  have hfib_sub : S.filter (fun y => y.length = n₀) ⊆ sliceFinset img n₀ := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rcases Finset.mem_image.mp hy.1 with ⟨x, hx, rfl⟩
    rw [mem_sliceFinset] at hx ⊢
    exact ⟨hy.2, (imageLang_iff hinv.2.2 zeroPrefixLang (g x)).mpr ⟨x, rfl, hx.2⟩⟩
  have hfib_le : (S.filter (fun y => y.length = n₀)).card ≤ sliceCard img n₀ :=
    Finset.card_le_card hfib_sub
  have hcard_ge : 2 ^ (m / 2) ≤ sliceCard img n₀ := by
    by_contra hlt
    push Not at hlt
    have hle1 : (S.filter (fun y => y.length = n₀)).card < 2 ^ (m / 2) := lt_of_le_of_lt hfib_le hlt
    have hpos : 0 < c * (m + 1) ^ k + 1 := Nat.succ_pos _
    have := Nat.mul_lt_mul_of_pos_left hle1 hpos
    omega
  have hroot_lt : intRoot (k + 1) n₀ < m / 2 :=
    intRoot_lt_of_lt_pow (by omega) (lt_of_le_of_lt hn₀_le hdeg)
  have hpow_le : 2 ^ (intRoot (k + 1) n₀) ≤ 2 ^ (m / 2) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hroot_lt)
  have hn₀_ge_N : n₀ ≥ N := le_trans (le_max_left N 1) hn₀_ge
  rcases hmaps with hpos | hneg
  · have hsub : SliceSubset img A n₀ := by
      intro y _ hy
      obtain ⟨x, rfl, hx⟩ := (imageLang_iff hinv.2.2 zeroPrefixLang y).mp hy
      exact hpos x hx
    have hlt : sliceCard img n₀ < 2 ^ (intRoot (k + 1) n₀) := (hN n₀ hn₀_ge_N).1 hsub
    omega
  · have hsub : SliceSubset img (complLang A) n₀ := by
      intro y _ hy
      obtain ⟨x, rfl, hx⟩ := (imageLang_iff hinv.2.2 zeroPrefixLang y).mp hy
      exact hneg x hx
    have hlt : sliceCard img n₀ < 2 ^ (intRoot (k + 1) n₀) := (hN n₀ hn₀_ge_N).2 hsub
    omega

/-- **Theorem 2a (`hpv08_honest_inv_hard_not_subexp_bi_immune`):**
No language `A` admitting a `1-1`, `P`-invertible `≤_m^p` reduction `g` from `zeroPrefixLang`
of polynomial stretch `|g x| ≤ c * (|x| + 1) ^ k` can be `2 ^ (intRoot (k + 1) n)`-partially
`P`-bi-immune. -/
theorem hpv08_honest_inv_hard_not_subexp_bi_immune {A : Lang} {g inv : Word → Word} {c k : Nat}
    (hinv : IsPInvertibleWitness g inv)
    (hred : ∀ x : Word, zeroPrefixLang x = A (g x))
    (hstretch : ∀ x : Word, (g x).length ≤ c * (x.length + 1) ^ k) :
    ¬ IsAEPartialPBiImmune (fun n => 2 ^ (intRoot (k + 1) n)) A :=
  hpv08_honest_inv_image_obstruction hinv hstretch
    (Or.inl (fun x hx => by rw [← hred x]; exact hx))

/-- **Theorem 2b (`hpv08_length_regular_inv_hard_not_root_bi_immune`):**
Sharp length-regular bound: if `g` is a `1-1`, `P`-invertible `≤_m^p` reduction from
`zeroPrefixLang` to `A` that is length-regular (`|g x| = q |x|`) with `q m ≤ m ^ k` for all
`m ≥ 1` (`k ≥ 1`), then `A` cannot be `2 ^ (intRoot k n - 1)`-partially `P`-bi-immune. -/
theorem hpv08_length_regular_inv_hard_not_root_bi_immune {A : Lang} {g inv : Word → Word}
    {q : Nat → Nat} {k : Nat} (hk : 1 ≤ k)
    (hinv : IsPInvertibleWitness g inv)
    (hred : ∀ x : Word, zeroPrefixLang x = A (g x))
    (hreg : ∀ x : Word, (g x).length = q x.length)
    (hq : ∀ m : Nat, 1 ≤ m → q m ≤ m ^ k) :
    ¬ IsAEPartialPBiImmune (fun n => 2 ^ (intRoot k n - 1)) A := by
  intro hbi
  let img := imageLang g inv zeroPrefixLang
  have himgP : InP img := imageLang_inP hinv.1 hinv.2.1 zeroPrefixLang_inP
  obtain ⟨N, hN⟩ := hbi img himgP
  let m := N + 1
  have hqm_ge : m ≤ q m := by
    by_contra hlt
    push Not at hlt
    let S := (wordsOfLen m).image g
    have hcard : S.card = 2 ^ m := by
      rw [Finset.card_image_of_injective _ (isPInvertible_injective hinv), card_wordsOfLen]
    have hsub : S ⊆ wordsOfLen (q m) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rw [mem_wordsOfLen] at hx ⊢
      rw [hreg x, hx]
    have hle := Finset.card_le_card hsub
    rw [hcard, card_wordsOfLen] at hle
    have : 2 ^ q m < 2 ^ m := Nat.pow_lt_pow_right (by omega) hlt
    omega
  let n := q m
  have hn_ge : n ≥ N := by omega
  have himg_ge : 2 ^ (m - 1) ≤ sliceCard img n := by
    let S := (sliceFinset zeroPrefixLang m).image g
    have hScard : S.card = 2 ^ (m - 1) := by
      rw [Finset.card_image_of_injective _ (isPInvertible_injective hinv)]
      exact sliceCard_zeroPrefixLang (by omega)
    have hsub : S ⊆ sliceFinset img n := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rw [mem_sliceFinset] at hx ⊢
      exact ⟨by rw [hreg x, hx.1], (imageLang_iff hinv.2.2 zeroPrefixLang (g x)).mpr ⟨x, rfl, hx.2⟩⟩
    rw [← hScard]
    exact Finset.card_le_card hsub
  have hroot_le : intRoot k n ≤ m := by
    have h1 : n < (m + 1) ^ k := by
      have hqm := hq m (by omega)
      have hlt : m ^ k < (m + 1) ^ k := Nat.pow_lt_pow_left (by omega) (by omega)
      omega
    exact Nat.le_of_lt_succ (intRoot_lt_of_lt_pow hk h1)
  have hsubA : SliceSubset img A n := by
    intro y _ hy
    obtain ⟨x, rfl, hx⟩ := (imageLang_iff hinv.2.2 zeroPrefixLang y).mp hy
    rw [← hred x]; exact hx
  have hlt : sliceCard img n < 2 ^ (intRoot k n - 1) := (hN n hn_ge).1 hsubA
  have hpow : 2 ^ (intRoot k n - 1) ≤ 2 ^ (m - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- **Theorem 2c (`hpv08_linear_inv_hard_not_linexp_bi_immune`):**
Linear-stretch obstruction: if `A` (or `complLang A`) receives a `1-1`, `P`-invertible map `g`
from `zeroPrefixLang` with linear stretch `|g x| ≤ c * |x| + d`, then `A` cannot be
`2 ^ (n / (c + 2))`-partially `P`-bi-immune. -/
theorem hpv08_linear_inv_hard_not_linexp_bi_immune {A : Lang} {g inv : Word → Word} {c d : Nat}
    (hinv : IsPInvertibleWitness g inv)
    (hstretch : ∀ x : Word, (g x).length ≤ c * x.length + d)
    (hmaps : (∀ x : Word, zeroPrefixLang x = true → A (g x) = true) ∨
             (∀ x : Word, zeroPrefixLang x = true → complLang A (g x) = true)) :
    ¬ IsAEPartialPBiImmune (fun n => 2 ^ (n / (c + 2))) A := by
  intro hbi
  let img := imageLang g inv zeroPrefixLang
  have himgP : InP img := imageLang_inP hinv.1 hinv.2.1 zeroPrefixLang_inP
  obtain ⟨N, hN⟩ := hbi img himgP
  have hc_pos : 1 ≤ c := by
    by_contra hc0
    have hcz : c = 0 := by omega
    let S0 := (wordsOfLen (d + 2)).image g
    have hcard : S0.card = 2 ^ (d + 2) := by
      rw [Finset.card_image_of_injective _ (isPInvertible_injective hinv), card_wordsOfLen]
    have hsub : S0 ⊆ (Finset.range (d + 1)).biUnion wordsOfLen := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
      have hl := hstretch x
      rw [hcz, Nat.zero_mul, Nat.zero_add] at hl
      rw [Finset.mem_biUnion]
      exact ⟨(g x).length, Finset.mem_range.mpr (by omega), mem_wordsOfLen.mpr rfl⟩
    have hlt := lt_of_le_of_lt (Finset.card_le_card hsub) (card_words_lt_len (d + 1))
    rw [hcard] at hlt
    have : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by ring
    omega
  obtain ⟨M₁, hM₁⟩ := polyClock_le_two_pow_eventually ((c + 2) * (c + d + 2)) 1
  let base := max M₁ (N + d + 6)
  have hb_M1 : M₁ ≤ base := le_max_left _ _
  have hb_N : N + d + 6 ≤ base := le_max_right _ _
  let m := (c + 2) * base
  have hm_ge : 4 ≤ m := by dsimp only [m]; nlinarith
  have hcb_ge : base ≤ c * base := Nat.le_mul_of_pos_left base hc_pos
  have hB_ge_N : N ≤ c * m + d := by
    have h1 : base ≤ m := by dsimp only [m]; nlinarith
    have h2 : base ≤ c * m := le_trans h1 (Nat.le_mul_of_pos_left m hc_pos)
    omega
  have hdiv_le : (c * m + d) / (c + 2) ≤ c * base + d := by
    have h1 : c * m + d ≤ (c + 2) * (c * base + d) := by dsimp only [m]; nlinarith
    exact (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < c + 2)).mpr (by omega)
  have hdom : c * m + d + 1 ≤ 2 ^ base := by
    have hpc := hM₁ base hb_M1
    unfold polyClock at hpc
    have hlin : c * m + d + 1 ≤ (c + 2) * (c + d + 2) * (base + 1) := by
      dsimp only [m]
      have h1 : c * ((c + 2) * base) = (c + 2) * (c * base) := by ring
      have h2 : (c + 2) * (c + d + 2) * (base + 1) =
          (c + 2) * (c * base) + (c + 2) * ((d + 2) * base + (c + d + 2)) := by ring
      nlinarith
    simp only [pow_one] at hpc
    omega
  have hexp : (c * m + d + 1) * 2 ^ ((c * m + d) / (c + 2)) + 2 ^ N ≤ 2 ^ (m - 1) := by
    have hgap : base + (c * base + d) + 1 ≤ m - 1 := by
      have hm_eq : m = c * base + 2 * base := by dsimp only [m]; ring
      omega
    have hN_le : N ≤ base + (c * base + d) := by omega
    calc
      (c * m + d + 1) * 2 ^ ((c * m + d) / (c + 2)) + 2 ^ N
          ≤ 2 ^ base * 2 ^ (c * base + d) + 2 ^ (base + (c * base + d)) :=
            Nat.add_le_add
              (Nat.mul_le_mul hdom (Nat.pow_le_pow_right (by omega) hdiv_le))
              (Nat.pow_le_pow_right (by omega) hN_le)
      _ = 2 ^ (base + (c * base + d)) + 2 ^ (base + (c * base + d)) := by rw [← Nat.pow_add]
      _ = 2 ^ (base + (c * base + d) + 1) := by ring
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) hgap
  let S := (sliceFinset zeroPrefixLang m).image g
  have hScard : S.card = 2 ^ (m - 1) := by
    rw [Finset.card_image_of_injective _ (isPInvertible_injective hinv)]
    exact sliceCard_zeroPrefixLang (by omega)
  have hSlen : ∀ y ∈ S, y.length ≤ c * m + d := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rw [mem_sliceFinset] at hx
    simpa [hx.1] using hstretch x
  obtain ⟨n₀, hn₀_ge, hn₀_le, hpig⟩ :=
    pigeonhole_length_bucket S N (c * m + d) hB_ge_N hSlen
  rw [hScard] at hpig
  have hfib_sub : S.filter (fun y => y.length = n₀) ⊆ sliceFinset img n₀ := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rcases Finset.mem_image.mp hy.1 with ⟨x, hx, rfl⟩
    rw [mem_sliceFinset] at hx ⊢
    exact ⟨hy.2, (imageLang_iff hinv.2.2 zeroPrefixLang (g x)).mpr ⟨x, rfl, hx.2⟩⟩
  have hfib_le : (S.filter (fun y => y.length = n₀)).card ≤ sliceCard img n₀ :=
    Finset.card_le_card hfib_sub
  have hcard_ge : 2 ^ ((c * m + d) / (c + 2)) ≤ sliceCard img n₀ := by
    by_contra hlt
    push Not at hlt
    have hle1 : (S.filter (fun y => y.length = n₀)).card < 2 ^ ((c * m + d) / (c + 2)) :=
      lt_of_le_of_lt hfib_le hlt
    have hpos : 0 < c * m + d + 1 := Nat.succ_pos _
    have := Nat.mul_lt_mul_of_pos_left hle1 hpos
    omega
  have hdiv_mono : n₀ / (c + 2) ≤ (c * m + d) / (c + 2) := Nat.div_le_div_right hn₀_le
  have hpow_le : 2 ^ (n₀ / (c + 2)) ≤ 2 ^ ((c * m + d) / (c + 2)) :=
    Nat.pow_le_pow_right (by omega) hdiv_mono
  rcases hmaps with hpos | hneg
  · have hsub : SliceSubset img A n₀ := by
      intro y _ hy
      obtain ⟨x, rfl, hx⟩ := (imageLang_iff hinv.2.2 zeroPrefixLang y).mp hy
      exact hpos x hx
    have hlt : sliceCard img n₀ < 2 ^ (n₀ / (c + 2)) := (hN n₀ hn₀_ge).1 hsub
    omega
  · have hsub : SliceSubset img (complLang A) n₀ := by
      intro y _ hy
      obtain ⟨x, rfl, hx⟩ := (imageLang_iff hinv.2.2 zeroPrefixLang y).mp hy
      exact hneg x hx
    have hlt : sliceCard img n₀ < 2 ^ (n₀ / (c + 2)) := (hN n₀ hn₀_ge).2 hsub
    omega

/-- No language `P`-isomorphic to `cnfSatLang` can be `2 ^ (intRoot d n)`-partially
`P`-bi-immune for all `d ≥ 1`. -/
theorem hpv08_pIsomorphic_sat_not_subexp_bi_immune {L : Lang}
    (hiso : PIsomorphic L cnfSatLang) :
    ∃ d : Nat, 1 ≤ d ∧ ¬ IsAEPartialPBiImmune (fun n => 2 ^ (intRoot d n)) L := by
  rcases hiso with ⟨g, inv, hg, hinv, hleft, hright, hmem⟩
  obtain ⟨c, k, hstretch⟩ := inFP_output_length_poly hinv
  refine ⟨k + 1, by omega, ?_⟩
  apply hpv08_honest_inv_image_obstruction (g := inv) (inv := g) (c := c) (k := k)
    ⟨hinv, hg, hright⟩ (fun y => hstretch y)
  refine Or.inr (fun y hy => ?_)
  have hsatF := zeroPrefixLang_subset_compl_cnfSatLang y hy
  have hEq := hmem (inv y)
  rw [hright y] at hEq
  unfold complLang at hsatF ⊢
  rw [hEq]
  exact hsatF

/-- **Theorem 3a (`hpv08_np_partial_bi_immune_consequences`):**
If `InNP` contains a language `L` that is `2 ^ (intRoot k n)`-partially `P`-bi-immune for every
`k ≥ 1` (subexponential partial `P`-bi-immunity), then:
1. `InP ≠ InNP` (indeed `L ∈ InNP \ InP`), and
2. `∃ L₀, InNP L₀ ∧ ¬ PIsomorphic L₀ cnfSatLang`. -/
theorem hpv08_np_partial_bi_immune_consequences
    (h : ∃ L : Lang, InNP L ∧ ∀ k : Nat, 1 ≤ k →
      IsAEPartialPBiImmune (fun n => 2 ^ (intRoot k n)) L) :
    InP ≠ InNP ∧ ∃ L : Lang, InNP L ∧ ¬ InP L ∧ ¬ PIsomorphic L cnfSatLang := by
  rcases h with ⟨L, hLnp, hLbi⟩
  have hnotP : ¬ InP L := by
    intro hLp
    apply hpv08_no_lang_in_P_is_half_exp_bi_immune hLp
    apply isAEPartialPBiImmune_mono (f := fun n => 2 ^ (intRoot 2 n))
    · refine ⟨4, fun n hn => Nat.pow_le_pow_right (by omega) ?_⟩
      have hlt : n < n ^ 2 := by nlinarith
      have h1 := intRoot_lt_of_lt_pow (k := 2) (by omega) hlt
      omega
    · exact hLbi 2 (by omega)
  have hnotIso : ¬ PIsomorphic L cnfSatLang := by
    intro hiso
    obtain ⟨d, hd, hnot⟩ := hpv08_pIsomorphic_sat_not_subexp_bi_immune hiso
    exact hnot (hLbi d hd)
  have hsep : InP ≠ InNP := by
    intro heq
    exact hnotP (heq ▸ hLnp)
  exact ⟨hsep, L, hLnp, hnotP, hnotIso⟩

/-- **Theorem 3b (`hpv08_np_linear_partial_bi_immune_consequences`):**
Linear-exponent companion: if `InNP` contains a language `L` that is `2 ^ (n / (k + 1))`-partially
`P`-bi-immune for every `k ≥ 1`, then `InP ≠ InNP` and `∃ L₀, InNP L₀ ∧ ¬ LinearPIsomorphic L₀ cnfSatLang`. -/
theorem hpv08_np_linear_partial_bi_immune_consequences
    (h : ∃ L : Lang, InNP L ∧ ∀ k : Nat, 1 ≤ k →
      IsAEPartialPBiImmune (fun n => 2 ^ (n / (k + 1))) L) :
    InP ≠ InNP ∧ ∃ L : Lang, InNP L ∧ ¬ InP L ∧ ¬ LinearPIsomorphic L cnfSatLang := by
  rcases h with ⟨L, hLnp, hLbi⟩
  have hnotP : ¬ InP L := by
    intro hLp
    apply hpv08_no_lang_in_P_is_half_exp_bi_immune hLp
    apply isAEPartialPBiImmune_mono (f := fun n => 2 ^ (n / 2))
    · refine ⟨2, fun n hn => Nat.pow_le_pow_right (by omega) (by omega)⟩
    · exact hLbi 1 (by omega)
  have hnotIso : ¬ LinearPIsomorphic L cnfSatLang := by
    rintro ⟨g, inv, hg, hinv, _, hright, hmem, c, d, hlin⟩
    have hmaps : ∀ y : Word, zeroPrefixLang y = true → complLang L (inv y) = true := by
      intro y hy
      have hsatF := zeroPrefixLang_subset_compl_cnfSatLang y hy
      have hEq := hmem (inv y)
      rw [hright y] at hEq
      unfold complLang at hsatF ⊢
      rw [hEq]; exact hsatF
    exact hpv08_linear_inv_hard_not_linexp_bi_immune
      ⟨hinv, hg, hright⟩ hlin (Or.inr hmaps) (hLbi (c + 1) (by omega))
  have hsep : InP ≠ InNP := by
    intro heq
    exact hnotP (heq ▸ hLnp)
  exact ⟨hsep, L, hLnp, hnotP, hnotIso⟩

end PNP.HPV08
