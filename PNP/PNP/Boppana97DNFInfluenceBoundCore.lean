/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Log
import PNP.Boppana97AverageSensitivityCore

/-!
# Width-`w` and Size-`s` DNF/CNF Average Sensitivity Bounds (Boppana 1997)

This module proves Boppana's depth-2 average-sensitivity bounds for `w`-DNFs, `w`-CNFs, and
arbitrary size-`s` DNFs/CNFs over `Fin n → Bool`, following Ravi B. Boppana, *The average
sensitivity of bounded-depth circuits*, Information Processing Letters 63(5):257–261 (1997),
`doi:10.1016/s0020-0190(97)00131-2`.

## Main Results

1. **Literals, terms, clauses, DNFs, CNFs, and De Morgan duality (`Section 1`):**
   - `Lit`, `Term`, `Clause`, `DNF`, `CNF`, variable support sets `Term.vars` / `Clause.vars`,
     and exact negation duals `DNF.negToCNF` / `CNF.negToDNF`.
2. **Boundary-charging bound (`Section 2`):**
   - `boppana97_width_w_dnf_charging`: every width-`w` DNF satisfies
     `avgSens (DNF.eval F) ≤ 2 * w * acceptProb (DNF.eval F)`, and the dual CNF bound
     `boppana97_width_w_cnf_charging`.
3. **Sharp width-`w` DNF/CNF bound `avgSens f ≤ w` (`Section 3`):**
   - Via a self-contained permutation/one-child double-counting argument on `Equiv.Perm (Fin n)`
     (`card_add_oneChildCount_le_pow`, `two_mul_oneChildCount_le_pow`), proves unconditionally
     that every width-`w` CNF (`boppana97_width_w_cnf_avgSens_le_w`) and every width-`w` DNF
     (`boppana97_width_w_dnf_avgSens_le_w`) satisfies `avgSens f ≤ w`.
4. **Exact single-term average sensitivity and `n`-independent size-`s` `O(log s)` bound (`Section 4`):**
   - `term_avgSens_eq`: every non-contradictory term `T` with `r = T.vars.card` distinct variables
     satisfies `avgSens (Term.eval T) = r * 2^{-(r - 1)}`.
   - `boppana97_dnf_truncate_bound`: splitting a size-`s` DNF into terms of width `≤ w` and `> w`
     yields `avgSens (DNF.eval F) ≤ w + s * (w + 1) * 2^{-w}` with **zero dependence on `n`**.
   - `boppana97_size_s_dnf_avgSens_le_natLog` and `boppana97_size_s_dnf_avgSens_le_log` (plus CNF
     duals): `avgSens f ≤ 2 * Nat.log 2 (s + 1) + 4` and `avgSens f ≤ 2 * Real.logb 2 s + 6`
     unconditionally for every size-`s` DNF/CNF regardless of `n`.
5. **Håstad Switching Lemma under Independent `p`-Random Restrictions (`Section 5`):**
   - Canonical decision trees `cdt F ρ` (`cdt_eval`) and Razborov encoding proof of
     `hastad_switching_lemma_rp`: `Pr_{ρ ~ R_p}[t ≤ (cdt F ρ).depth] ≤ (16 * w * p)^t`.
6. **Decision-Tree Normal-Form Conversions (`Section 6`):**
   - `dtreeToDNF` and `dtreeToCNF` convert any depth-`≤ w` decision tree into both a width-`w`
     DNF and a width-`w` CNF computing the same function.
7. **`TopAC0` Depth-Reduction and Self-Bootstrapping Supremum Bound (`Section 7`):**
   - `WidthBase`, `TopAC0`, `TopAC0.collapse` / `TopAC0.collapse_spec`, and `topAC0_avgSens_le`:
     every depth-`k` `TopAC0` DAG over width-`w` depth-2 leaves satisfies
     `avgSens C.eval ≤ (64 * w) ^ k * w` unconditionally, with zero dependence on `n`.
-/

set_option autoImplicit false

namespace PNP.Boppana97DNFInfluenceBoundCore

open PNP.Boppana97AverageSensitivityCore

/-! ## Section 1: Literals, Terms, Clauses, DNFs, CNFs, and De Morgan Duality -/

/-- A Boolean literal over `Fin n`: `pos = true` denotes `x_var`, `pos = false` denotes `¬x_var`. -/
structure Lit (n : ℕ) where
  -- Index of the underlying Boolean variable.
  var : Fin n
  -- Polarity (`true` for positive `x_i`, `false` for negated `¬x_i`).
  pos : Bool
  deriving DecidableEq, Repr

/-- Evaluate a literal `l` on assignment `x`. -/
def Lit.eval {n : ℕ} (x : Fin n → Bool) (l : Lit n) : Bool :=
  if l.pos then x l.var else !(x l.var)

/-- Negate a literal by flipping its polarity. -/
def Lit.neg {n : ℕ} (l : Lit n) : Lit n :=
  ⟨l.var, !l.pos⟩

/-- Negating a literal negates its evaluation. -/
@[simp]
theorem Lit.eval_neg {n : ℕ} (x : Fin n → Bool) (l : Lit n) :
    l.neg.eval x = !(l.eval x) := by
  cases l with
  | mk v p => cases p <;> simp [Lit.neg, Lit.eval]

/-- A conjunction of literals. -/
abbrev Term (n : ℕ) := List (Lit n)

/-- Evaluate a term (conjunction of literals) on `x`. -/
def Term.eval {n : ℕ} (x : Fin n → Bool) (T : Term n) : Bool :=
  T.all (Lit.eval x)

/-- Distinct variables appearing in a term `T`. -/
def Term.vars {n : ℕ} (T : Term n) : Finset (Fin n) :=
  (T.map Lit.var).toFinset

/-- Number of distinct variables in a term is at most its literal length. -/
theorem Term.card_vars_le_length {n : ℕ} (T : Term n) : T.vars.card ≤ T.length := by
  unfold Term.vars
  exact (List.toFinset_card_le _).trans (by simp)

/-- A disjunction of literals. -/
abbrev Clause (n : ℕ) := List (Lit n)

/-- Evaluate a clause (disjunction of literals) on `x`. -/
def Clause.eval {n : ℕ} (x : Fin n → Bool) (C : Clause n) : Bool :=
  C.any (Lit.eval x)

/-- Distinct variables appearing in a clause `C`. -/
def Clause.vars {n : ℕ} (C : Clause n) : Finset (Fin n) :=
  (C.map Lit.var).toFinset

/-- Number of distinct variables in a clause is at most its literal length. -/
theorem Clause.card_vars_le_length {n : ℕ} (C : Clause n) : C.vars.card ≤ C.length := by
  unfold Clause.vars
  exact (List.toFinset_card_le _).trans (by simp)

/-- A disjunctive normal form (disjunction of terms). -/
abbrev DNF (n : ℕ) := List (Term n)

/-- Evaluate a DNF on assignment `x`. -/
def DNF.eval {n : ℕ} (F : DNF n) (x : Fin n → Bool) : Bool :=
  F.any (Term.eval x)

/-- A conjunctive normal form (conjunction of clauses). -/
abbrev CNF (n : ℕ) := List (Clause n)

/-- Evaluate a CNF on assignment `x`. -/
def CNF.eval {n : ℕ} (F : CNF n) (x : Fin n → Bool) : Bool :=
  F.all (Clause.eval x)

/-- Width predicate for DNFs: every term has at most `w` literals. -/
def DNF.hasWidth {n : ℕ} (F : DNF n) (w : ℕ) : Prop :=
  ∀ T ∈ F, T.length ≤ w

/-- Variable-width predicate for DNFs: every term mentions at most `w` distinct variables. -/
def DNF.hasVarWidth {n : ℕ} (F : DNF n) (w : ℕ) : Prop :=
  ∀ T ∈ F, T.vars.card ≤ w

/-- Width predicate for CNFs: every clause has at most `w` literals. -/
def CNF.hasWidth {n : ℕ} (F : CNF n) (w : ℕ) : Prop :=
  ∀ C ∈ F, C.length ≤ w

/-- Variable-width predicate for CNFs: every clause mentions at most `w` distinct variables. -/
def CNF.hasVarWidth {n : ℕ} (F : CNF n) (w : ℕ) : Prop :=
  ∀ C ∈ F, C.vars.card ≤ w

/-- `DNF.hasWidth` implies `DNF.hasVarWidth`. -/
theorem DNF.hasWidth.toVarWidth {n w : ℕ} {F : DNF n} (h : F.hasWidth w) :
    F.hasVarWidth w :=
  fun T hT => (Term.card_vars_le_length T).trans (h T hT)

/-- `CNF.hasWidth` implies `CNF.hasVarWidth`. -/
theorem CNF.hasWidth.toVarWidth {n w : ℕ} {F : CNF n} (h : F.hasWidth w) :
    F.hasVarWidth w :=
  fun C hC => (Clause.card_vars_le_length C).trans (h C hC)

/-- De Morgan dual converting a DNF `F` into a CNF computing `¬F`. -/
def DNF.negToCNF {n : ℕ} (F : DNF n) : CNF n :=
  F.map (fun T => T.map Lit.neg)

/-- De Morgan dual converting a CNF `F` into a DNF computing `¬F`. -/
def CNF.negToDNF {n : ℕ} (F : CNF n) : DNF n :=
  F.map (fun C => C.map Lit.neg)

/-- Negating every literal turns term evaluation into negated clause evaluation. -/
theorem Clause.eval_map_neg {n : ℕ} (x : Fin n → Bool) (T : Term n) :
    Clause.eval x (T.map Lit.neg) = !(Term.eval x T) := by
  induction T with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.map_cons, Clause.eval, Term.eval, List.any_cons, List.all_cons,
        Lit.eval_neg, Bool.not_and] at ih ⊢
      rw [ih]

/-- Negating every literal turns clause evaluation into negated term evaluation. -/
theorem Term.eval_map_neg {n : ℕ} (x : Fin n → Bool) (C : Clause n) :
    Term.eval x (C.map Lit.neg) = !(Clause.eval x C) := by
  induction C with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.map_cons, Term.eval, Clause.eval, List.all_cons, List.any_cons,
        Lit.eval_neg, Bool.not_or] at ih ⊢
      rw [ih]

/-- `F.negToCNF` computes the negation of `F.eval`. -/
theorem DNF.eval_negToCNF {n : ℕ} (F : DNF n) (x : Fin n → Bool) :
    F.negToCNF.eval x = !(F.eval x) := by
  induction F with
  | nil => rfl
  | cons T Ts ih =>
      simp only [DNF.negToCNF, List.map_cons, CNF.eval, DNF.eval, List.all_cons, List.any_cons,
        Clause.eval_map_neg, Bool.not_or] at ih ⊢
      rw [ih]

/-- `F.negToDNF` computes the negation of `F.eval`. -/
theorem CNF.eval_negToDNF {n : ℕ} (F : CNF n) (x : Fin n → Bool) :
    F.negToDNF.eval x = !(F.eval x) := by
  induction F with
  | nil => rfl
  | cons C Cs ih =>
      simp only [CNF.negToDNF, List.map_cons, DNF.eval, CNF.eval, List.any_cons, List.all_cons,
        Term.eval_map_neg, Bool.not_and] at ih ⊢
      rw [ih]

/-- `DNF.negToCNF` preserves variable width. -/
theorem DNF.negToCNF_hasVarWidth {n w : ℕ} {F : DNF n} (h : F.hasVarWidth w) :
    F.negToCNF.hasVarWidth w := by
  intro C hC
  obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hC
  have hvars : Clause.vars (T.map Lit.neg) = T.vars := by
    simp [Clause.vars, Term.vars, List.map_map, Function.comp_def, Lit.neg]
  rw [hvars]
  exact h T hT

/-- `DNF.negToCNF` preserves formula length (number of clauses = number of terms). -/
@[simp]
theorem DNF.length_negToCNF {n : ℕ} (F : DNF n) : F.negToCNF.length = F.length := by
  simp [DNF.negToCNF]

/-- `CNF.negToDNF` preserves formula length. -/
@[simp]
theorem CNF.length_negToDNF {n : ℕ} (F : CNF n) : F.negToDNF.length = F.length := by
  simp [CNF.negToDNF]

/-- Two assignments agreeing on `T.vars` evaluate `T` identically. -/
theorem Term.eval_eq_of_eq_on_vars {n : ℕ} (T : Term n) {x y : Fin n → Bool}
    (h : ∀ v ∈ T.vars, x v = y v) : Term.eval x T = Term.eval y T := by
  induction T with
  | nil => rfl
  | cons l ls ih =>
      simp only [Term.eval, List.all_cons]
      have hl : l.var ∈ Term.vars (l :: ls) := by simp [Term.vars]
      have hlit : Lit.eval x l = Lit.eval y l := by simp [Lit.eval, h l.var hl]
      have htail : Term.eval x ls = Term.eval y ls :=
        ih (fun v hv => h v (by simp [Term.vars] at hv ⊢; exact Or.inr hv))
      unfold Term.eval at htail
      rw [hlit, htail]

/-- Two assignments agreeing on `C.vars` evaluate `C` identically. -/
theorem Clause.eval_eq_of_eq_on_vars {n : ℕ} (C : Clause n) {x y : Fin n → Bool}
    (h : ∀ v ∈ C.vars, x v = y v) : Clause.eval x C = Clause.eval y C := by
  induction C with
  | nil => rfl
  | cons l ls ih =>
      simp only [Clause.eval, List.any_cons]
      have hl : l.var ∈ Clause.vars (l :: ls) := by simp [Clause.vars]
      have hlit : Lit.eval x l = Lit.eval y l := by simp [Lit.eval, h l.var hl]
      have htail : Clause.eval x ls = Clause.eval y ls :=
        ih (fun v hv => h v (by simp [Clause.vars] at hv ⊢; exact Or.inr hv))
      unfold Clause.eval at htail
      rw [hlit, htail]

/-! ## Section 2: Boundary-Charging Inequality (`avgSens f ≤ 2 w · Pr[f = 1]`) -/

/-- Acceptance probability `Pr_x[f x = true]` of a Boolean function `f`. -/
noncomputable def acceptProb {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * ((Finset.univ.filter (fun x : Fin n → Bool => f x = true)).card : ℝ)

/-- Every accepting input of a variable-width-`w` DNF has point sensitivity at most `w`. -/
theorem pointSens_le_of_dnf_true {n w : ℕ} {F : DNF n} (hw : F.hasVarWidth w)
    {x : Fin n → Bool} (hx : F.eval x = true) :
    pointSens (DNF.eval F) x ≤ w := by
  have hx' : F.any (Term.eval x) = true := hx
  obtain ⟨T, hTF, hTx⟩ := List.any_eq_true.mp hx'
  have hsub : Finset.univ.filter (fun i : Fin n => F.eval (flipBit x i) ≠ F.eval x) ⊆ T.vars := by
    intro i hi
    have hne : F.eval (flipBit x i) ≠ true := by
      have h1 := (Finset.mem_filter.mp hi).2
      rwa [hx] at h1
    by_contra hnot
    have hTeq : Term.eval (flipBit x i) T = Term.eval x T :=
      Term.eval_eq_of_eq_on_vars T (fun v hv => flipBit_ne x (fun heq => hnot (by rwa [← heq])))
    have hFe : F.eval (flipBit x i) = true := by
      unfold DNF.eval
      exact List.any_eq_true.mpr ⟨T, hTF, hTeq.trans hTx⟩
    exact hne hFe
  exact (Finset.card_le_card hsub).trans (hw T hTF)

/-- **Boppana Boundary-Charging Inequality for Width-`w` DNFs:**
`avgSens (DNF.eval F) ≤ 2 * w * Pr[F = 1]`. -/
theorem boppana97_width_w_dnf_charging {n w : ℕ} (F : DNF n) (hw : F.hasVarWidth w) :
    avgSens (DNF.eval F) ≤ 2 * (w : ℝ) * acceptProb (DNF.eval F) := by
  rw [avgSens_eq_two_mul_true_sens]
  unfold acceptProb
  have hsum :
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => F.eval x = true),
          (pointSens (DNF.eval F) x : ℝ) ≤
        ((Finset.univ.filter (fun x : Fin n → Bool => F.eval x = true)).card : ℝ) * (w : ℝ) := by
    calc
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => F.eval x = true),
          (pointSens (DNF.eval F) x : ℝ)
          ≤ ∑ _x ∈ Finset.univ.filter (fun x : Fin n → Bool => F.eval x = true), (w : ℝ) := by
            apply Finset.sum_le_sum
            intro x hx
            exact_mod_cast pointSens_le_of_dnf_true hw (Finset.mem_filter.mp hx).2
      _ = ((Finset.univ.filter (fun x : Fin n → Bool => F.eval x = true)).card : ℝ) * (w : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hpow : (0 : ℝ) ≤ 2 * (2 : ℝ)⁻¹ ^ n := by positivity
  calc
    2 * (2 : ℝ)⁻¹ ^ n *
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => F.eval x = true),
          (pointSens (DNF.eval F) x : ℝ)
        ≤ 2 * (2 : ℝ)⁻¹ ^ n *
            (((Finset.univ.filter (fun x : Fin n → Bool => F.eval x = true)).card : ℝ) *
              (w : ℝ)) := mul_le_mul_of_nonneg_left hsum hpow
    _ = 2 * (w : ℝ) *
          ((2 : ℝ)⁻¹ ^ n *
            ((Finset.univ.filter (fun x : Fin n → Bool => F.eval x = true)).card : ℝ)) := by
          ring

/-- **Dual Boundary-Charging Inequality for Width-`w` CNFs:**
`avgSens (CNF.eval F) ≤ 2 * w * Pr[F = 0]`. -/
theorem boppana97_width_w_cnf_charging {n w : ℕ} (F : CNF n) (hw : F.hasVarWidth w) :
    avgSens (CNF.eval F) ≤ 2 * (w : ℝ) * acceptProb (fun x => !(F.eval x)) := by
  have hneg_w : F.negToDNF.hasVarWidth w := by
    intro T hT
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hT
    have hvars : Term.vars (C.map Lit.neg) = C.vars := by
      simp [Term.vars, Clause.vars, List.map_map, Function.comp_def, Lit.neg]
    rw [hvars]
    exact hw C hC
  have heq : (fun x => F.negToDNF.eval x) = fun x => !(F.eval x) :=
    funext (CNF.eval_negToDNF F)
  have h := boppana97_width_w_dnf_charging F.negToDNF hneg_w
  rw [show DNF.eval F.negToDNF = fun x => !(F.eval x) from heq, avgSens_neg] at h
  exact h

/-! ## Section 3: Sharp Width-`w` DNF/CNF Bound (`avgSens f ≤ w`) -/

/-- Under variable ordering `π : Equiv.Perm (Fin n)`, step `k` is forced for `x` in `A` if every
`y ∈ A` agreeing with `x` on the prefix `π 0, …, π (k - 1)` also agrees with `x` at `π k`. -/
def isForcedAt {n : ℕ} (A : Finset (Fin n → Bool)) (π : Equiv.Perm (Fin n))
    (x : Fin n → Bool) (k : Fin n) : Prop :=
  ∀ y ∈ A, (∀ j : Fin n, j < k → y (π j) = x (π j)) → y (π k) = x (π k)

/-- Decidability of `isForcedAt`. -/
instance {n : ℕ} (A : Finset (Fin n → Bool)) (π : Equiv.Perm (Fin n))
    (x : Fin n → Bool) (k : Fin n) : Decidable (isForcedAt A π x k) := by
  unfold isForcedAt
  infer_instance

/-- Total number of forced `(x, k)` pairs for `x ∈ A` under variable ordering `π`. -/
def oneChildCount {n : ℕ} (A : Finset (Fin n → Bool)) (π : Equiv.Perm (Fin n)) : ℕ :=
  ∑ x ∈ A, (Finset.univ.filter (fun k : Fin n => isForcedAt A π x k)).card

/-- Permuting variables reduces `oneChildCount A π` to the identity ordering. -/
private theorem oneChildCount_eq_refl {n : ℕ} (A : Finset (Fin n → Bool)) (π : Equiv.Perm (Fin n)) :
    oneChildCount A π =
      oneChildCount (A.image (fun x => fun i => x (π i))) (Equiv.refl (Fin n)) := by
  let reindex : Equiv.Perm (Fin n → Bool) :=
    { toFun := fun x i => x (π i)
      invFun := fun y i => y (π.symm i)
      left_inv := fun x => by funext i; simp
      right_inv := fun y => by funext i; simp }
  unfold oneChildCount
  rw [Finset.sum_image (g := fun x => fun i => x (π i))
    (fun x₁ _ x₂ _ h => reindex.injective h)]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp only [isForcedAt, Equiv.refl_apply]
  constructor
  · intro h y' hy' hpre
    obtain ⟨y, hyA, rfl⟩ := Finset.mem_image.mp hy'
    exact h y hyA hpre
  · intro h y hyA hpre
    exact h (fun i => y (π i)) (Finset.mem_image_of_mem _ hyA) hpre

/-- Core inductive tree-coding inequality for the identity ordering: for every `A ⊆ {0, 1}^n`,
`|A| + oneChildCount A id ≤ 2^n` and `2 * oneChildCount A id ≤ 2^n`. -/
private theorem card_add_and_two_mul_oneChildCount_refl :
    ∀ (n : ℕ) (A : Finset (Fin n → Bool)),
      A.card + oneChildCount A (Equiv.refl (Fin n)) ≤ 2 ^ n ∧
        2 * oneChildCount A (Equiv.refl (Fin n)) ≤ 2 ^ n
  | 0, A => by
      have h0 : oneChildCount A (Equiv.refl (Fin 0)) = 0 := by
        simp [oneChildCount]
      have hcard : A.card ≤ 1 := by
        have := Finset.card_le_univ A
        simpa [card_boolFun] using this
      omega
  | n + 1, A => by
      let tail : (Fin (n + 1) → Bool) → (Fin n → Bool) := fun x j => x j.succ
      let S0 := A.filter (fun x => x 0 = false)
      let S1 := A.filter (fun x => x 0 = true)
      let A0 : Finset (Fin n → Bool) := S0.image tail
      let A1 : Finset (Fin n → Bool) := S1.image tail
      have hinj0 : Set.InjOn tail S0 := by
        intro x₁ hx₁ x₂ hx₂ heq
        have h01 : x₁ 0 = false := (Finset.mem_filter.mp hx₁).2
        have h02 : x₂ 0 = false := (Finset.mem_filter.mp hx₂).2
        funext i
        refine Fin.cases ?_ (fun j => congrFun heq j) i
        rw [h01, h02]
      have hinj1 : Set.InjOn tail S1 := by
        intro x₁ hx₁ x₂ hx₂ heq
        have h01 : x₁ 0 = true := (Finset.mem_filter.mp hx₁).2
        have h02 : x₂ 0 = true := (Finset.mem_filter.mp hx₂).2
        funext i
        refine Fin.cases ?_ (fun j => congrFun heq j) i
        rw [h01, h02]
      have hcard0 : A0.card = S0.card := Finset.card_image_of_injOn hinj0
      have hcard1 : A1.card = S1.card := Finset.card_image_of_injOn hinj1
      have hcardA : A.card = A0.card + A1.card := by
        rw [hcard0, hcard1]
        have h := (Finset.card_filter_add_card_filter_not (s := A) (p := fun x => x 0 = false)).symm
        rw [h]
        congr 2; ext x; simp [S1]
      have hA0_le : A0.card ≤ 2 ^ n := by
        have := Finset.card_le_univ A0
        simpa [card_boolFun] using this
      have hA1_le : A1.card ≤ 2 ^ n := by
        have := Finset.card_le_univ A1
        simpa [card_boolFun] using this
      have ih0 := card_add_and_two_mul_oneChildCount_refl n A0
      have ih1 := card_add_and_two_mul_oneChildCount_refl n A1
      -- Relate `isForcedAt A refl x k.succ` to `isForcedAt A_b refl (tail x) k`.
      have hsucc0 : ∀ x ∈ S0, ∀ k : Fin n,
          isForcedAt A (Equiv.refl _) x k.succ ↔ isForcedAt A0 (Equiv.refl _) (tail x) k := by
        intro x hx k
        have hx0 : x 0 = false := (Finset.mem_filter.mp hx).2
        simp only [isForcedAt, Equiv.refl_apply]
        constructor
        · intro h y' hy' hpre
          obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hy'
          have hyA : y ∈ A := (Finset.mem_filter.mp hyS).1
          have hy0 : y 0 = false := (Finset.mem_filter.mp hyS).2
          apply h y hyA
          intro j hj
          refine Fin.cases ?_ (fun j' h' => hpre j' (Fin.succ_lt_succ_iff.mp h')) j hj
          intro _; rw [hy0, hx0]
        · intro h y hyA hpre
          have hy0 : y 0 = false := by
            have := hpre 0 (Fin.succ_pos k)
            rwa [hx0] at this
          have hyS : y ∈ S0 := Finset.mem_filter.mpr ⟨hyA, hy0⟩
          exact h (tail y) (Finset.mem_image_of_mem tail hyS)
            (fun j hj => hpre j.succ (Fin.succ_lt_succ_iff.mpr hj))
      have hsucc1 : ∀ x ∈ S1, ∀ k : Fin n,
          isForcedAt A (Equiv.refl _) x k.succ ↔ isForcedAt A1 (Equiv.refl _) (tail x) k := by
        intro x hx k
        have hx0 : x 0 = true := (Finset.mem_filter.mp hx).2
        simp only [isForcedAt, Equiv.refl_apply]
        constructor
        · intro h y' hy' hpre
          obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hy'
          have hyA : y ∈ A := (Finset.mem_filter.mp hyS).1
          have hy0 : y 0 = true := (Finset.mem_filter.mp hyS).2
          apply h y hyA
          intro j hj
          refine Fin.cases ?_ (fun j' h' => hpre j' (Fin.succ_lt_succ_iff.mp h')) j hj
          intro _; rw [hy0, hx0]
        · intro h y hyA hpre
          have hy0 : y 0 = true := by
            have := hpre 0 (Fin.succ_pos k)
            rwa [hx0] at this
          have hyS : y ∈ S1 := Finset.mem_filter.mpr ⟨hyA, hy0⟩
          exact h (tail y) (Finset.mem_image_of_mem tail hyS)
            (fun j hj => hpre j.succ (Fin.succ_lt_succ_iff.mpr hj))
      -- Split each `x`'s forced-index count into `k = 0` and `k = j.succ`.
      have hsplit_idx : ∀ (P : Fin (n + 1) → Prop) [DecidablePred P],
          (Finset.univ.filter P).card =
            (if P 0 then 1 else 0) + (Finset.univ.filter (fun j : Fin n => P j.succ)).card := by
        intro P _
        simp_rw [Finset.card_filter]
        exact Fin.sum_univ_succ (fun k => if P k then 1 else 0)
      have hsum_split :
          oneChildCount A (Equiv.refl _) =
            (∑ x ∈ S0, (if isForcedAt A (Equiv.refl _) x 0 then 1 else 0)) +
            (∑ x ∈ S1, (if isForcedAt A (Equiv.refl _) x 0 then 1 else 0)) +
            oneChildCount A0 (Equiv.refl _) + oneChildCount A1 (Equiv.refl _) := by
        unfold oneChildCount
        have hpart :
            ∑ x ∈ A, (Finset.univ.filter (fun k => isForcedAt A (Equiv.refl _) x k)).card =
              (∑ x ∈ S0, (Finset.univ.filter (fun k => isForcedAt A (Equiv.refl _) x k)).card) +
              (∑ x ∈ S1, (Finset.univ.filter (fun k => isForcedAt A (Equiv.refl _) x k)).card) := by
          have h := (Finset.sum_filter_add_sum_filter_not A (fun x => x 0 = false)
            (fun x => (Finset.univ.filter (fun k => isForcedAt A (Equiv.refl _) x k)).card)).symm
          rw [h]
          congr 1
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext x; simp [S1]
        rw [hpart]
        have h0_sum :
            ∑ x ∈ S0, (Finset.univ.filter (fun k => isForcedAt A (Equiv.refl _) x k)).card =
              (∑ x ∈ S0, (if isForcedAt A (Equiv.refl _) x 0 then 1 else 0)) +
                ∑ y ∈ A0, (Finset.univ.filter (fun k => isForcedAt A0 (Equiv.refl _) y k)).card := by
          have h1 : ∀ x ∈ S0,
              (Finset.univ.filter (fun k => isForcedAt A (Equiv.refl _) x k)).card =
                (if isForcedAt A (Equiv.refl _) x 0 then 1 else 0) +
                  (Finset.univ.filter (fun k => isForcedAt A0 (Equiv.refl _) (tail x) k)).card := by
            intro x hx
            rw [hsplit_idx]
            congr 2; ext k; simp [hsucc0 x hx k]
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_image hinj0]
        have h1_sum :
            ∑ x ∈ S1, (Finset.univ.filter (fun k => isForcedAt A (Equiv.refl _) x k)).card =
              (∑ x ∈ S1, (if isForcedAt A (Equiv.refl _) x 0 then 1 else 0)) +
                ∑ y ∈ A1, (Finset.univ.filter (fun k => isForcedAt A1 (Equiv.refl _) y k)).card := by
          have h1 : ∀ x ∈ S1,
              (Finset.univ.filter (fun k => isForcedAt A (Equiv.refl _) x k)).card =
                (if isForcedAt A (Equiv.refl _) x 0 then 1 else 0) +
                  (Finset.univ.filter (fun k => isForcedAt A1 (Equiv.refl _) (tail x) k)).card := by
            intro x hx
            rw [hsplit_idx]
            congr 2; ext k; simp [hsucc1 x hx k]
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_image hinj1]
        rw [h0_sum, h1_sum]
        omega
      -- Analyze whether `S0` and `S1` are empty or nonempty.
      by_cases hS0 : S0 = ∅
      · have hA0_empty : A0 = ∅ := by simp [A0, hS0]
        have hA0_card : A0.card = 0 := by simp [hA0_empty]
        have hA0_oc : oneChildCount A0 (Equiv.refl _) = 0 := by simp [oneChildCount, hA0_empty]
        have hS0_sum : ∑ x ∈ S0, (if isForcedAt A (Equiv.refl _) x 0 then 1 else 0) = 0 := by
          simp [hS0]
        have hS1_sum : ∑ x ∈ S1, (if isForcedAt A (Equiv.refl _) x 0 then 1 else 0) ≤ A1.card := by
          rw [hcard1]
          calc
            ∑ x ∈ S1, (if isForcedAt A (Equiv.refl _) x 0 then 1 else 0)
                ≤ ∑ _x ∈ S1, 1 := Finset.sum_le_sum (fun _ _ => by split_ifs <;> omega)
            _ = S1.card := by simp
        rw [pow_succ']
        omega
      · by_cases hS1 : S1 = ∅
        · have hA1_empty : A1 = ∅ := by simp [A1, hS1]
          have hA1_card : A1.card = 0 := by simp [hA1_empty]
          have hA1_oc : oneChildCount A1 (Equiv.refl _) = 0 := by simp [oneChildCount, hA1_empty]
          have hS1_sum : ∑ x ∈ S1, (if isForcedAt A (Equiv.refl _) x 0 then 1 else 0) = 0 := by
            simp [hS1]
          have hS0_sum : ∑ x ∈ S0, (if isForcedAt A (Equiv.refl _) x 0 then 1 else 0) ≤ A0.card := by
            rw [hcard0]
            calc
              ∑ x ∈ S0, (if isForcedAt A (Equiv.refl _) x 0 then 1 else 0)
                  ≤ ∑ _x ∈ S0, 1 := Finset.sum_le_sum (fun _ _ => by split_ifs <;> omega)
              _ = S0.card := by simp
          rw [pow_succ']
          omega
        · -- Both `S0` and `S1` are nonempty, so coordinate `0` is NOT forced for any `x ∈ A`.
          obtain ⟨z0, hz0⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
          obtain ⟨z1, hz1⟩ := Finset.nonempty_iff_ne_empty.mpr hS1
          have hz0A : z0 ∈ A := (Finset.mem_filter.mp hz0).1
          have hz0v : z0 0 = false := (Finset.mem_filter.mp hz0).2
          have hz1A : z1 ∈ A := (Finset.mem_filter.mp hz1).1
          have hz1v : z1 0 = true := (Finset.mem_filter.mp hz1).2
          have hS0_zero :
              ∑ x ∈ S0, (if isForcedAt A (Equiv.refl _) x 0 then 1 else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro x hx
            have hx0 : x 0 = false := (Finset.mem_filter.mp hx).2
            have hnot : ¬isForcedAt A (Equiv.refl _) x 0 := by
              intro hf
              have h := hf z1 hz1A (fun j hj => absurd hj (Fin.not_lt_zero j))
              simp only [Equiv.refl_apply] at h
              rw [hz1v, hx0] at h
              cases h
            simp [hnot]
          have hS1_zero :
              ∑ x ∈ S1, (if isForcedAt A (Equiv.refl _) x 0 then 1 else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro x hx
            have hx0 : x 0 = true := (Finset.mem_filter.mp hx).2
            have hnot : ¬isForcedAt A (Equiv.refl _) x 0 := by
              intro hf
              have h := hf z0 hz0A (fun j hj => absurd hj (Fin.not_lt_zero j))
              simp only [Equiv.refl_apply] at h
              rw [hz0v, hx0] at h
              cases h
            simp [hnot]
          rw [pow_succ']
          omega

/-- For any subset `A ⊆ {0, 1}^n` and any variable ordering `π`, `2 * oneChildCount A π ≤ 2^n`. -/
theorem two_mul_oneChildCount_le_pow {n : ℕ} (A : Finset (Fin n → Bool)) (π : Equiv.Perm (Fin n)) :
    2 * oneChildCount A π ≤ 2 ^ n := by
  rw [oneChildCount_eq_refl]
  exact (card_add_and_two_mul_oneChildCount_refl n _).2

/-- Among all `n!` permutations `π : Equiv.Perm (Fin n)`, exactly `n! / |S|` place a given
element `i ∈ S` last among `S` (i.e., maximize `π.symm` on `S` at `i`). -/
private theorem card_perm_last_in_finset {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    S.card *
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
        ∀ j ∈ S, π.symm j ≤ π.symm i)).card =
      Fintype.card (Equiv.Perm (Fin n)) := by
  -- Every fiber `{π | argmax_S π.symm = m}` for `m ∈ S` has the same cardinality as `m = i`.
  have hfiber_eq : ∀ m ∈ S,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
        ∀ j ∈ S, π.symm j ≤ π.symm m)).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
        ∀ j ∈ S, π.symm j ≤ π.symm i)).card := by
    intro m hm
    let sw : Equiv.Perm (Fin n) := Equiv.swap i m
    refine Finset.card_bij (fun π _ => π.trans sw) ?_ ?_ ?_
    · intro π hπ
      have hmax : ∀ j ∈ S, π.symm j ≤ π.symm m := (Finset.mem_filter.mp hπ).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun j hj => ?_⟩
      simp only [Equiv.symm_trans_apply, Equiv.symm_swap, sw]
      have hsw_i : Equiv.swap i m i = m := Equiv.swap_apply_left i m
      rw [hsw_i]
      have hsw_mem : Equiv.swap i m j ∈ S := by
        by_cases h1 : j = i
        · subst h1; rwa [Equiv.swap_apply_left]
        · by_cases h2 : j = m
          · subst h2; rwa [Equiv.swap_apply_right]
          · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
      exact hmax _ hsw_mem
    · intro π₁ _ π₂ _ heq
      ext x
      have h := Equiv.congr_fun heq x
      simp only [Equiv.trans_apply] at h
      exact congrArg Fin.val (sw.injective h)
    · intro σ hσ
      have hmax : ∀ j ∈ S, σ.symm j ≤ σ.symm i := (Finset.mem_filter.mp hσ).2
      refine ⟨σ.trans sw, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun j hj => ?_⟩
        simp only [Equiv.symm_trans_apply, Equiv.symm_swap, sw]
        have hsw_m : Equiv.swap i m m = i := Equiv.swap_apply_right i m
        rw [hsw_m]
        have hsw_mem : Equiv.swap i m j ∈ S := by
          by_cases h1 : j = i
          · subst h1; rwa [Equiv.swap_apply_left]
          · by_cases h2 : j = m
            · subst h2; rwa [Equiv.swap_apply_right]
            · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact hmax _ hsw_mem
      · ext x; simp [sw]
  -- Every permutation has a unique `m ∈ S` maximizing `π.symm` on `S`.
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin n))
      (fun m => Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
        ∀ j ∈ S, π.symm j ≤ π.symm m)) := by
    intro m₁ hm₁ m₂ hm₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro π h1 h2
    have hle1 : π.symm m₂ ≤ π.symm m₁ := (Finset.mem_filter.mp h1).2 m₂ hm₂
    have hle2 : π.symm m₁ ≤ π.symm m₂ := (Finset.mem_filter.mp h2).2 m₁ hm₁
    exact hne (π.symm.injective (le_antisymm hle2 hle1))
  have hunion : S.biUnion (fun m => Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
        ∀ j ∈ S, π.symm j ≤ π.symm m)) = Finset.univ := by
    ext π
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    obtain ⟨m, hmS, hmax⟩ := Finset.exists_max_image S (fun j => π.symm j) ⟨i, hi⟩
    exact ⟨m, hmS, hmax⟩
  calc
    S.card * (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
        ∀ j ∈ S, π.symm j ≤ π.symm i)).card
        = ∑ _m ∈ S, (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
            ∀ j ∈ S, π.symm j ≤ π.symm i)).card := by rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ m ∈ S, (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
            ∀ j ∈ S, π.symm j ≤ π.symm m)).card :=
          Finset.sum_congr rfl (fun m hm => (hfiber_eq m hm).symm)
    _ = (S.biUnion (fun m => Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
            ∀ j ∈ S, π.symm j ≤ π.symm m))).card := (Finset.card_biUnion hdisj).symm
    _ = Fintype.card (Equiv.Perm (Fin n)) := by rw [hunion, Finset.card_univ]

/-- **Sharp Boppana Theorem for Width-`w` CNFs (`avgSens f ≤ w`):**
Every CNF `F` whose clauses each mention at most `w` distinct variables satisfies
`avgSens (CNF.eval F) ≤ w`. -/
theorem boppana97_width_w_cnf_avgSens_le_w {n w : ℕ} (F : CNF n) (hw : F.hasVarWidth w) :
    avgSens (CNF.eval F) ≤ (w : ℝ) := by
  let A : Finset (Fin n → Bool) := Finset.univ.filter (fun x => F.eval x = true)
  -- Key natural-number inequality: `2 * ∑ x ∈ A, pointSens (CNF.eval F) x ≤ w * 2^n`.
  have hmain : 2 * ∑ x ∈ A, pointSens (CNF.eval F) x ≤ w * 2 ^ n := by
    let P := Fintype.card (Equiv.Perm (Fin n))
    have hPpos : 0 < P := Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩
    -- Lower bound: for each `x ∈ A` and sensitive `i`, at least `P / w` permutations force `i`.
    have hlower :
        P * ∑ x ∈ A, pointSens (CNF.eval F) x ≤
          w * ∑ π : Equiv.Perm (Fin n), oneChildCount A π := by
      have hpoint : ∀ x ∈ A, ∀ i ∈ Finset.univ.filter (fun i : Fin n =>
            F.eval (flipBit x i) ≠ F.eval x),
          P ≤ w * (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
            isForcedAt A π x (π.symm i))).card := by
        intro x hx i hi
        have hxA : F.eval x = true := (Finset.mem_filter.mp hx).2
        have hne : F.eval (flipBit x i) ≠ F.eval x := (Finset.mem_filter.mp hi).2
        have hfalse : F.eval (flipBit x i) = false := by
          cases h : F.eval (flipBit x i)
          · rfl
          · exact absurd (h.trans hxA.symm) hne
        unfold CNF.eval at hfalse
        obtain ⟨C, hCF, hCnot⟩ := List.all_eq_false.mp hfalse
        have hCfalse : Clause.eval (flipBit x i) C = false := by
          cases h : Clause.eval (flipBit x i) C <;> simp_all
        have hCtrue : Clause.eval x C = true := (List.all_eq_true.mp hxA) C hCF
        have hiC : i ∈ C.vars := by
          by_contra hnot
          have heq := Clause.eval_eq_of_eq_on_vars C (x := flipBit x i) (y := x)
            (fun v hv => flipBit_ne x (fun h => hnot (by rwa [← h])))
          rw [hCtrue] at heq
          rw [heq] at hCfalse
          cases hCfalse
        have hsub :
            Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ j ∈ C.vars, π.symm j ≤ π.symm i) ⊆
              Finset.univ.filter (fun π : Equiv.Perm (Fin n) => isForcedAt A π x (π.symm i)) := by
          intro π hπ
          have hlast : ∀ j ∈ C.vars, π.symm j ≤ π.symm i := (Finset.mem_filter.mp hπ).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun y hyA hpre => ?_⟩
          simp only [Equiv.apply_symm_apply]
          by_contra hyne
          have hCy_eq : Clause.eval y C = Clause.eval (flipBit x i) C := by
            apply Clause.eval_eq_of_eq_on_vars C
            intro j hj
            by_cases hji : j = i
            · subst hji
              rw [flipBit_self]
              cases hxi : x j <;> cases hyj : y j <;> simp_all
            · rw [flipBit_ne x hji]
              have hlt : π.symm j < π.symm i :=
                lt_of_le_of_ne (hlast j hj) (fun heq => hji (π.symm.injective heq))
              have hpre_j := hpre (π.symm j) hlt
              simpa using hpre_j
          have hCy_true : Clause.eval y C = true :=
            (List.all_eq_true.mp (Finset.mem_filter.mp hyA).2) C hCF
          rw [hCy_true, hCfalse] at hCy_eq
          cases hCy_eq
        have hperm := card_perm_last_in_finset hiC
        calc
          P = C.vars.card * (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
                ∀ j ∈ C.vars, π.symm j ≤ π.symm i)).card := hperm.symm
          _ ≤ w * (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
                ∀ j ∈ C.vars, π.symm j ≤ π.symm i)).card := Nat.mul_le_mul_right _ (hw C hCF)
          _ ≤ w * (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
                isForcedAt A π x (π.symm i))).card :=
                Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
      -- Sum `hpoint` over all sensitive `(x, i)` and compare with `∑ π, oneChildCount A π`.
      have hsum_x : ∀ x ∈ A,
          P * pointSens (CNF.eval F) x ≤
            w * ∑ π : Equiv.Perm (Fin n),
              (Finset.univ.filter (fun k : Fin n => isForcedAt A π x k)).card := by
        intro x hx
        calc
          P * pointSens (CNF.eval F) x
              = ∑ _i ∈ Finset.univ.filter (fun i : Fin n => F.eval (flipBit x i) ≠ F.eval x), P := by
                  unfold pointSens
                  rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => F.eval (flipBit x i) ≠ F.eval x),
                w * (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
                  isForcedAt A π x (π.symm i))).card := Finset.sum_le_sum (hpoint x hx)
          _ ≤ ∑ i : Fin n,
                w * (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
                  isForcedAt A π x (π.symm i))).card :=
                Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          _ = w * ∑ i : Fin n,
                (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
                  isForcedAt A π x (π.symm i))).card := (Finset.mul_sum _ _ _).symm
          _ = w * ∑ π : Equiv.Perm (Fin n),
                (Finset.univ.filter (fun k : Fin n => isForcedAt A π x k)).card := by
                congr 1
                simp_rw [Finset.card_filter]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro π _
                exact Fintype.sum_equiv π.symm _ _ (fun _ => rfl)
      calc
        P * ∑ x ∈ A, pointSens (CNF.eval F) x
            = ∑ x ∈ A, P * pointSens (CNF.eval F) x := Finset.mul_sum _ _ _
        _ ≤ ∑ x ∈ A, w * ∑ π : Equiv.Perm (Fin n),
              (Finset.univ.filter (fun k : Fin n => isForcedAt A π x k)).card :=
              Finset.sum_le_sum hsum_x
        _ = w * ∑ x ∈ A, ∑ π : Equiv.Perm (Fin n),
              (Finset.univ.filter (fun k : Fin n => isForcedAt A π x k)).card :=
              (Finset.mul_sum _ _ _).symm
        _ = w * ∑ π : Equiv.Perm (Fin n), oneChildCount A π := by
              congr 1; rw [Finset.sum_comm]; rfl
    -- Upper bound: `2 * ∑ π, oneChildCount A π ≤ P * 2^n`.
    have hupper : 2 * ∑ π : Equiv.Perm (Fin n), oneChildCount A π ≤ P * 2 ^ n := by
      calc
        2 * ∑ π : Equiv.Perm (Fin n), oneChildCount A π
            = ∑ π : Equiv.Perm (Fin n), 2 * oneChildCount A π := Finset.mul_sum _ _ _
        _ ≤ ∑ _π : Equiv.Perm (Fin n), 2 ^ n :=
              Finset.sum_le_sum (fun π _ => two_mul_oneChildCount_le_pow A π)
        _ = P * 2 ^ n := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hcomb : P * (2 * ∑ x ∈ A, pointSens (CNF.eval F) x) ≤ P * (w * 2 ^ n) := by
      calc
        P * (2 * ∑ x ∈ A, pointSens (CNF.eval F) x)
            = 2 * (P * ∑ x ∈ A, pointSens (CNF.eval F) x) := by ring
        _ ≤ 2 * (w * ∑ π : Equiv.Perm (Fin n), oneChildCount A π) := Nat.mul_le_mul_left 2 hlower
        _ = w * (2 * ∑ π : Equiv.Perm (Fin n), oneChildCount A π) := by ring
        _ ≤ w * (P * 2 ^ n) := Nat.mul_le_mul_left w hupper
        _ = P * (w * 2 ^ n) := by ring
    exact Nat.le_of_mul_le_mul_left hcomb hPpos
  rw [avgSens_eq_two_mul_true_sens]
  have hreal : 2 * ∑ x ∈ A, (pointSens (CNF.eval F) x : ℝ) ≤ (w : ℝ) * (2 : ℝ) ^ n := by
    exact_mod_cast hmain
  have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n := by positivity
  calc
    2 * (2 : ℝ)⁻¹ ^ n * ∑ x ∈ A, (pointSens (CNF.eval F) x : ℝ)
        = (2 : ℝ)⁻¹ ^ n * (2 * ∑ x ∈ A, (pointSens (CNF.eval F) x : ℝ)) := by ring
    _ ≤ (2 : ℝ)⁻¹ ^ n * ((w : ℝ) * (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hreal hpow
    _ = (w : ℝ) * ((2 : ℝ)⁻¹ * 2) ^ n := by rw [mul_pow]; ring
    _ = (w : ℝ) := by norm_num

/-- **Sharp Boppana Lemma 2.1 for Width-`w` DNFs (`avgSens f ≤ w`):**
Every DNF `F` whose terms each mention at most `w` distinct variables satisfies
`avgSens (DNF.eval F) ≤ w`. -/
theorem boppana97_width_w_dnf_avgSens_le_w {n w : ℕ} (F : DNF n) (hw : F.hasVarWidth w) :
    avgSens (DNF.eval F) ≤ (w : ℝ) := by
  have heq : CNF.eval F.negToCNF = fun x => !(F.eval x) := funext (DNF.eval_negToCNF F)
  have h := boppana97_width_w_cnf_avgSens_le_w F.negToCNF (DNF.negToCNF_hasVarWidth hw)
  rw [heq, avgSens_neg] at h
  exact h

/-- Width-`w` DNF corollary using literal length `F.hasWidth w`. -/
theorem boppana97_width_w_dnf_avgSens_le_w_of_length {n w : ℕ} (F : DNF n) (hw : F.hasWidth w) :
    avgSens (DNF.eval F) ≤ (w : ℝ) :=
  boppana97_width_w_dnf_avgSens_le_w F hw.toVarWidth

/-- Width-`w` CNF corollary using literal length `F.hasWidth w`. -/
theorem boppana97_width_w_cnf_avgSens_le_w_of_length {n w : ℕ} (F : CNF n) (hw : F.hasWidth w) :
    avgSens (CNF.eval F) ≤ (w : ℝ) :=
  boppana97_width_w_cnf_avgSens_le_w F hw.toVarWidth

/-! ## Section 4: Exact Single-Term Sensitivity and `n`-Independent `O(log s)` DNF/CNF Bound -/

/-- Decidable check for whether a term contains a variable with both polarities. -/
def Term.isContradictory {n : ℕ} (T : Term n) : Bool :=
  T.any (fun l₁ => T.any (fun l₂ => decide (l₁.var = l₂.var ∧ l₁.pos ≠ l₂.pos)))

/-- A contradictory term evaluates to `false` on every assignment. -/
theorem Term.eval_eq_false_of_contradictory {n : ℕ} {T : Term n} (hc : T.isContradictory = true)
    (x : Fin n → Bool) : T.eval x = false := by
  unfold Term.isContradictory at hc
  obtain ⟨l₁, hl₁, h2⟩ := List.any_eq_true.mp hc
  obtain ⟨l₂, hl₂, hdec⟩ := List.any_eq_true.mp h2
  obtain ⟨hvar, hpol⟩ := of_decide_eq_true hdec
  unfold Term.eval
  by_contra hne
  have htrue : T.all (Lit.eval x) = true := by cases h : T.all (Lit.eval x) <;> simp_all
  have h1 := List.all_eq_true.mp htrue l₁ hl₁
  have h2' := List.all_eq_true.mp htrue l₂ hl₂
  cases l₁ with
  | mk v₁ p₁ =>
    cases l₂ with
    | mk v₂ p₂ =>
      simp only at hvar hpol
      subst hvar
      cases p₁ <;> cases p₂ <;> simp_all [Lit.eval]

/-- Number of assignments `x : Fin n → Bool` matching prescribed values `target` on a subset
`S : Finset (Fin n)` equals `2^(n - S.card)`. -/
theorem card_agree_on_finset {n : ℕ} (S : Finset (Fin n)) (target : Fin n → Bool) :
    (Finset.univ.filter (fun x : Fin n → Bool => ∀ i ∈ S, x i = target i)).card =
      2 ^ (n - S.card) := by
  let U : Finset (Fin n) := Finset.univ \ S
  have hcardU : U.card = n - S.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
  have hbij :
      (Finset.univ.filter (fun x : Fin n → Bool => ∀ i ∈ S, x i = target i)).card =
        Fintype.card (U → Bool) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun x _ (u : U) => x u.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : ∀ i ∈ S, x₁ i = target i := (Finset.mem_filter.mp hx₁).2
      have h2 : ∀ i ∈ S, x₂ i = target i := (Finset.mem_filter.mp hx₂).2
      funext i
      by_cases hi : i ∈ S
      · rw [h1 i hi, h2 i hi]
      · have hiU : i ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
        exact congrFun heq ⟨i, hiU⟩
    · intro g _
      let x : Fin n → Bool := fun i =>
        if h : i ∈ S then target i else g ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩
      refine ⟨x, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i hi => by simp [x, hi]⟩
      · funext ⟨i, hiU⟩
        have hnot : i ∉ S := (Finset.mem_sdiff.mp hiU).2
        simp [x, hnot]
  rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hcardU]

/-- Any decidable predicate equivalent to matching `target` on `S` has `2^(n - S.card)` solutions. -/
theorem card_filter_eq_pow_of_agree {n : ℕ} (S : Finset (Fin n)) (target : Fin n → Bool)
    (P : (Fin n → Bool) → Prop) [DecidablePred P]
    (hiff : ∀ x, P x ↔ ∀ i ∈ S, x i = target i) :
    (Finset.univ.filter P).card = 2 ^ (n - S.card) := by
  rw [← card_agree_on_finset S target]
  congr 1; ext x; simp [hiff]

/-- **Exact Single-Term Average Sensitivity Formula:**
Every non-contradictory term `T` with `r = T.vars.card` distinct variables satisfies
`avgSens (Term.eval T) = r * (2 : ℝ)⁻¹ ^ (r - 1)`. -/
theorem term_avgSens_eq {n : ℕ} (T : Term n) (hnc : T.isContradictory = false) :
    avgSens (fun x => Term.eval x T) =
      (T.vars.card : ℝ) * (2 : ℝ)⁻¹ ^ (T.vars.card - 1) := by
  have hcons : ∀ l₁ ∈ T, ∀ l₂ ∈ T, l₁.var = l₂.var → l₁.pos = l₂.pos := by
    intro l₁ hl₁ l₂ hl₂ hv
    by_contra hp
    have hc : T.isContradictory = true := by
      unfold Term.isContradictory
      exact List.any_eq_true.mpr ⟨l₁, hl₁, List.any_eq_true.mpr ⟨l₂, hl₂, decide_eq_true ⟨hv, hp⟩⟩⟩
    rw [hnc] at hc; cases hc
  -- Pick the unique required value `target v` for every `v ∈ T.vars`.
  let target : Fin n → Bool := fun v =>
    match T.find? (fun l => decide (l.var = v)) with
    | some l => l.pos
    | none => false
  have htarget : ∀ l ∈ T, target l.var = l.pos := by
    intro l hl
    dsimp only [target]
    cases hf : T.find? (fun l' => decide (l'.var = l.var)) with
    | none =>
        have hnone := List.find?_eq_none.mp hf l hl
        simp at hnone
    | some l' =>
        have hmem := List.mem_of_find?_eq_some hf
        have hpred : l'.var = l.var := of_decide_eq_true
          (List.find?_some (p := fun l' : Lit n => decide (l'.var = l.var)) hf)
        exact hcons l' hmem l hl hpred
  have heval_iff : ∀ x : Fin n → Bool,
      Term.eval x T = true ↔ ∀ v ∈ T.vars, x v = target v := by
    intro x
    unfold Term.eval
    rw [List.all_eq_true]
    constructor
    · intro h v hv
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      have hlx := h l hl
      rw [htarget l hl]
      cases hp : l.pos <;> simp_all [Lit.eval]
    · intro h l hl
      have hv : l.var ∈ T.vars := List.mem_toFinset.mpr (List.mem_map_of_mem hl)
      have hx := h l.var hv
      rw [htarget l hl] at hx
      cases hp : l.pos <;> simp_all [Lit.eval]
  -- Compute `coordInf (Term.eval · T) i` for each `i : Fin n`.
  have hinf : ∀ i : Fin n,
      coordInf (fun x => Term.eval x T) i =
        if i ∈ T.vars then (2 : ℝ)⁻¹ ^ (T.vars.card - 1) else 0 := by
    intro i
    split_ifs with hi
    · unfold coordInf
      have hfilt :
          (Finset.univ.filter (fun x : Fin n → Bool =>
              Term.eval (flipBit x i) T ≠ Term.eval x T)).card =
            2 ^ (n - (T.vars.erase i).card) := by
        refine card_filter_eq_pow_of_agree (T.vars.erase i) target _ (fun (x : Fin n → Bool) => ?_)
        constructor
        · intro hne v hv
          have hvi : v ≠ i := Finset.ne_of_mem_erase hv
          have hvT : v ∈ T.vars := Finset.mem_of_mem_erase hv
          cases hxT : Term.eval x T
          · have hflT : Term.eval (flipBit x i) T = true := by
              cases h : Term.eval (flipBit x i) T <;> simp_all
            have h1 := (heval_iff (flipBit x i)).mp hflT v hvT
            rwa [flipBit_ne x hvi] at h1
          · exact (heval_iff x).mp hxT v hvT
        · intro hrest
          rcases eq_or_ne (x i) (target i) with hmatch | hmatch
          · have htrue : Term.eval x T = true := by
              refine (heval_iff x).mpr (fun v hv => ?_)
              by_cases hvi : v = i
              · subst hvi; exact hmatch
              · exact hrest v (Finset.mem_erase.mpr ⟨hvi, hv⟩)
            have hfalse : Term.eval (flipBit x i) T = false := by
              by_contra hne
              have h1 : Term.eval (flipBit x i) T = true := by
                cases h : Term.eval (flipBit x i) T <;> simp_all
              have h2 := (heval_iff (flipBit x i)).mp h1 i hi
              rw [flipBit_self, hmatch] at h2
              cases ht : target i <;> rw [ht] at h2 <;> cases h2
            rw [htrue, hfalse]; decide
          · have hfalse : Term.eval x T = false := by
              by_contra hne
              have h1 : Term.eval x T = true := by
                cases h : Term.eval x T <;> simp_all
              exact hmatch ((heval_iff x).mp h1 i hi)
            have hflmatch : flipBit x i i = target i := by
              rw [flipBit_self]
              cases hx' : x i <;> cases ht : target i <;> simp_all
            have htrue : Term.eval (flipBit x i) T = true := by
              refine (heval_iff (flipBit x i)).mpr (fun v hv => ?_)
              by_cases hvi : v = i
              · subst hvi; exact hflmatch
              · rw [flipBit_ne x hvi]; exact hrest v (Finset.mem_erase.mpr ⟨hvi, hv⟩)
            rw [htrue, hfalse]; decide
      rw [hfilt, Finset.card_erase_of_mem hi]
      have hle : T.vars.card - 1 ≤ n := by
        have h1 : T.vars.card ≤ n := by
          have := Finset.card_le_univ T.vars; simpa using this
        omega
      have hpow_gen : ∀ a b : ℕ, b ≤ a →
          (2 : ℝ)⁻¹ ^ a * (2 : ℝ) ^ (a - b) = (2 : ℝ)⁻¹ ^ b := by
        intro a b hba
        have hsplit : (2 : ℝ)⁻¹ ^ a = (2 : ℝ)⁻¹ ^ (a - b) * (2 : ℝ)⁻¹ ^ b := by
          rw [← pow_add, Nat.sub_add_cancel hba]
        rw [hsplit]
        calc
          (2 : ℝ)⁻¹ ^ (a - b) * (2 : ℝ)⁻¹ ^ b * (2 : ℝ) ^ (a - b)
              = ((2 : ℝ)⁻¹ * 2) ^ (a - b) * (2 : ℝ)⁻¹ ^ b := by rw [mul_pow]; ring
          _ = (2 : ℝ)⁻¹ ^ b := by norm_num
      have hpow := hpow_gen n (T.vars.card - 1) hle
      exact_mod_cast hpow
    · unfold coordInf
      have hempty :
          Finset.univ.filter (fun x : Fin n → Bool =>
              Term.eval (flipBit x i) T ≠ Term.eval x T) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        have hne := (Finset.mem_filter.mp hx).2
        have heq := Term.eval_eq_of_eq_on_vars T (x := flipBit x i) (y := x)
          (fun v hv => flipBit_ne x (fun h => hi (by rwa [← h])))
        exact hne heq
      rw [hempty]; simp
  rw [avgSens_eq_sum_inf]
  simp_rw [hinf]
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ T.vars) = T.vars := by ext i; simp
  rw [hfilt, Finset.sum_const, nsmul_eq_mul]

/-- Every term `T` (contradictory or not) satisfies
`avgSens (Term.eval · T) ≤ T.vars.card * 2^{-(T.vars.card - 1)}`. -/
theorem term_avgSens_le {n : ℕ} (T : Term n) :
    avgSens (fun x => Term.eval x T) ≤ (T.vars.card : ℝ) * (2 : ℝ)⁻¹ ^ (T.vars.card - 1) := by
  cases hc : T.isContradictory
  · exact le_of_eq (term_avgSens_eq T hc)
  · have hconst : (fun x => Term.eval x T) = fun _ => false :=
      funext (Term.eval_eq_false_of_contradictory hc)
    rw [hconst, avgSens_const]
    positivity

/-- Monotonicity of `r ↦ r * 2^{-(r - 1)}` for `1 ≤ a ≤ b`. -/
theorem term_sens_anti {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (b : ℝ) * (2 : ℝ)⁻¹ ^ (b - 1) ≤ (a : ℝ) * (2 : ℝ)⁻¹ ^ (a - 1) := by
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih =>
      have hm1 : 1 ≤ m := ha.trans hm
      have hstep : ((m + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (m + 1 - 1) ≤
          (m : ℝ) * (2 : ℝ)⁻¹ ^ (m - 1) := by
        have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
        rw [hsub, pow_succ]
        have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (m - 1) := by positivity
        push_cast
        nlinarith
      exact hstep.trans ih

/-- **Parametric `n`-Independent DNF Truncation Bound (Boppana 1997):**
For every DNF `F` of `s = F.length` terms and every width cutoff `w : ℕ`,
`avgSens (DNF.eval F) ≤ w + s * (w + 1) * 2^{-w}` — completely independent of `n`. -/
theorem boppana97_dnf_truncate_bound {n : ℕ} (F : DNF n) (w : ℕ) :
    avgSens (DNF.eval F) ≤
      (w : ℝ) + (F.length : ℝ) * ((w + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ w := by
  let Fshort : DNF n := F.filter (fun T => decide (T.vars.card ≤ w))
  let Flong : DNF n := F.filter (fun T => decide (w < T.vars.card))
  have hsplit : DNF.eval F = fun x => Fshort.eval x || Flong.eval x := by
    funext x
    unfold DNF.eval
    cases h : F.any (Term.eval x)
    · symm
      rw [Bool.or_eq_false_iff]
      constructor
      · apply List.any_eq_false.mpr
        intro T hT
        have hTF := (List.mem_filter.mp hT).1
        exact List.any_eq_false.mp h T hTF
      · apply List.any_eq_false.mpr
        intro T hT
        have hTF := (List.mem_filter.mp hT).1
        exact List.any_eq_false.mp h T hTF
    · symm
      obtain ⟨T, hTF, hTx⟩ := List.any_eq_true.mp h
      by_cases hw : T.vars.card ≤ w
      · rw [Bool.or_eq_true]
        left
        exact List.any_eq_true.mpr ⟨T, List.mem_filter.mpr ⟨hTF, decide_eq_true hw⟩, hTx⟩
      · rw [Bool.or_eq_true]
        right
        exact List.any_eq_true.mpr
          ⟨T, List.mem_filter.mpr ⟨hTF, decide_eq_true (Nat.lt_of_not_ge hw)⟩, hTx⟩
  have hshort : avgSens (DNF.eval Fshort) ≤ (w : ℝ) := by
    apply boppana97_width_w_dnf_avgSens_le_w
    intro T hT
    exact of_decide_eq_true (List.mem_filter.mp hT).2
  have hlong : avgSens (DNF.eval Flong) ≤
      (F.length : ℝ) * ((w + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ w := by
    have hsub := avgSens_subadditive_orList (Flong.map (fun T x => Term.eval x T))
    have heq : (fun x => (Flong.map (fun T x => Term.eval x T)).any (fun f => f x)) =
        DNF.eval Flong := by
      funext x
      unfold DNF.eval
      induction Flong with
      | nil => rfl
      | cons T Ts ih => simp [ih]
    rw [heq] at hsub
    have hsum_le :
        ((Flong.map (fun T x => Term.eval x T)).map avgSens).sum ≤
          (Flong.length : ℝ) * (((w + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ w) := by
      have hterm_le : ∀ T ∈ Flong,
          avgSens (fun x => Term.eval x T) ≤ ((w + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ w := by
        intro T hT
        have hgt : w + 1 ≤ T.vars.card := of_decide_eq_true (List.mem_filter.mp hT).2
        have h1 := term_avgSens_le T
        have h2 := term_sens_anti (a := w + 1) (b := T.vars.card) (by omega) hgt
        simpa using h1.trans h2
      have hsum_gen : ∀ L : DNF n,
          (∀ T ∈ L, avgSens (fun x => Term.eval x T) ≤ ((w + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ w) →
          ((L.map (fun T x => Term.eval x T)).map avgSens).sum ≤
            (L.length : ℝ) * (((w + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ w) := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons T Ts ih =>
            intro hL
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            have hT := hL T List.mem_cons_self
            have hTs := ih (fun T' hT' => hL T' (List.mem_cons_of_mem T hT'))
            push_cast at hT hTs ⊢
            linarith
      exact hsum_gen Flong hterm_le
    have hlen : (Flong.length : ℝ) ≤ (F.length : ℝ) := by
      exact_mod_cast List.length_filter_le (fun T => decide (w < T.vars.card)) F
    have hnonneg : (0 : ℝ) ≤ ((w + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ w := by positivity
    calc
      avgSens (DNF.eval Flong)
          ≤ (Flong.length : ℝ) * (((w + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ w) := hsub.trans hsum_le
      _ ≤ (F.length : ℝ) * (((w + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ w) :=
            mul_le_mul_of_nonneg_right hlen hnonneg
      _ = (F.length : ℝ) * ((w + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ w := by ring
  rw [hsplit]
  exact (avgSens_subadditive_or (DNF.eval Fshort) (DNF.eval Flong)).trans
    (add_le_add hshort hlong)

/-- Elementary exponential-vs-linear bound: `m + 1 ≤ 2^m` for all `m : ℕ`. -/
private theorem succ_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [pow_succ']; omega

/-- **Boppana's `n`-Independent Size-`s` DNF Bound (`Nat.log` form):**
Every DNF `F` with at most `s` terms satisfies `avgSens (DNF.eval F) ≤ 2 * Nat.log 2 (s + 1) + 4`,
uniformly over all input lengths `n : ℕ`. -/
theorem boppana97_size_s_dnf_avgSens_le_natLog {n s : ℕ} (F : DNF n) (hF : F.length ≤ s) :
    avgSens (DNF.eval F) ≤ (2 * Nat.log 2 (s + 1) + 4 : ℝ) := by
  let k := Nat.log 2 (s + 1)
  let w := 2 * k + 3
  have hs_lt : s + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (s + 1)
  have hw_le : (w + 1) ≤ 2 ^ (k + 2) := by
    have h1 := succ_le_two_pow (k + 1)
    have h2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
    omega
  have hprod : F.length * (w + 1) ≤ 2 ^ w := by
    calc
      F.length * (w + 1) ≤ 2 ^ (k + 1) * 2 ^ (k + 2) := Nat.mul_le_mul (by omega) hw_le
      _ = 2 ^ (k + 1 + (k + 2)) := (pow_add 2 _ _).symm
      _ = 2 ^ w := by congr 1; omega
  have htail : (F.length : ℝ) * ((w + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ w ≤ 1 := by
    have hreal : (F.length : ℝ) * ((w + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ w := by exact_mod_cast hprod
    have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ w := by positivity
    calc
      (F.length : ℝ) * ((w + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ w
          ≤ (2 : ℝ) ^ w * (2 : ℝ)⁻¹ ^ w := mul_le_mul_of_nonneg_right hreal hpow
      _ = (2 * (2 : ℝ)⁻¹) ^ w := (mul_pow _ _ _).symm
      _ = 1 := by norm_num
  have htrunc := boppana97_dnf_truncate_bound F w
  have hw_cast : (w : ℝ) = 2 * (Nat.log 2 (s + 1) : ℝ) + 3 := by
    dsimp only [w, k]; push_cast; ring
  linarith

/-- **Boppana's `n`-Independent Size-`s` CNF Bound (`Nat.log` form):**
Every CNF `F` with at most `s` clauses satisfies `avgSens (CNF.eval F) ≤ 2 * Nat.log 2 (s + 1) + 4`,
uniformly over all input lengths `n : ℕ`. -/
theorem boppana97_size_s_cnf_avgSens_le_natLog {n s : ℕ} (F : CNF n) (hF : F.length ≤ s) :
    avgSens (CNF.eval F) ≤ (2 * Nat.log 2 (s + 1) + 4 : ℝ) := by
  have heq : DNF.eval F.negToDNF = fun x => !(F.eval x) := funext (CNF.eval_negToDNF F)
  have h := boppana97_size_s_dnf_avgSens_le_natLog F.negToDNF (by simpa using hF)
  rw [heq, avgSens_neg] at h
  exact h

/-- Comparison between `Nat.log 2 (s + 1)` and `Real.logb 2 s` for `1 ≤ s`:
`Nat.log 2 (s + 1) ≤ Real.logb 2 s + 1`. -/
theorem natLog_succ_le_real_logb_add_one {s : ℕ} (hs : 1 ≤ s) :
    (Nat.log 2 (s + 1) : ℝ) ≤ Real.logb 2 (s : ℝ) + 1 := by
  have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have h2pow : (2 : ℝ) ^ (Nat.log 2 (s + 1)) ≤ 2 * (s : ℝ) := by
    have hnat : 2 ^ Nat.log 2 (s + 1) ≤ s + 1 := Nat.pow_log_le_self 2 (by omega)
    have hnat2 : s + 1 ≤ 2 * s := by omega
    exact_mod_cast hnat.trans hnat2
  have hlog : Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 (s + 1))) ≤ Real.logb 2 (2 * (s : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) h2pow
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    Real.logb_mul (by norm_num) hspos.ne', Real.logb_self_eq_one (by norm_num)] at hlog
  linarith

/-- **Boppana's `n`-Independent Size-`s` DNF Bound (`Real.logb 2` form):**
Every DNF `F` with at most `s` terms (`1 ≤ s`) satisfies
`avgSens (DNF.eval F) ≤ 2 * Real.logb 2 s + 6 ≤ 6 * (Real.logb 2 s + 1)`. -/
theorem boppana97_size_s_dnf_avgSens_le_log {n s : ℕ} (hs : 1 ≤ s) (F : DNF n)
    (hF : F.length ≤ s) :
    avgSens (DNF.eval F) ≤ 2 * Real.logb 2 (s : ℝ) + 6 := by
  have h1 := boppana97_size_s_dnf_avgSens_le_natLog F hF
  have h2 := natLog_succ_le_real_logb_add_one hs
  linarith

/-- **Boppana's `n`-Independent Size-`s` CNF Bound (`Real.logb 2` form):**
Every CNF `F` with at most `s` clauses (`1 ≤ s`) satisfies
`avgSens (CNF.eval F) ≤ 2 * Real.logb 2 s + 6`. -/
theorem boppana97_size_s_cnf_avgSens_le_log {n s : ℕ} (hs : 1 ≤ s) (F : CNF n)
    (hF : F.length ≤ s) :
    avgSens (CNF.eval F) ≤ 2 * Real.logb 2 (s : ℝ) + 6 := by
  have h1 := boppana97_size_s_cnf_avgSens_le_natLog F hF
  have h2 := natLog_succ_le_real_logb_add_one hs
  linarith


/-! ## Section 5: Canonical Decision Trees and Håstad's Switching Lemma under `R_p` -/

/-- Whether literal `l` is falsified by partial restriction `ρ`. -/
def litIsFalsified {n : ℕ} (ρ : Restriction n) (l : Lit n) : Bool :=
  match ρ l.var with
  | none => false
  | some b => b != l.pos

/-- Whether term `T` is dead (contradictory or contains a literal falsified by `ρ`). -/
def termIsDead {n : ℕ} (ρ : Restriction n) (T : Term n) : Bool :=
  T.isContradictory || T.any (litIsFalsified ρ)

/-- Deduplicated list of variables of `T` left free (`none`) by `ρ`. -/
def termLiveVars {n : ℕ} (ρ : Restriction n) (T : Term n) : List (Fin n) :=
  ((T.filter (fun l => (ρ l.var).isNone)).map Lit.var).dedup

/-- Unique satisfying polarity for variable `v` in a non-contradictory term `T`. -/
def termSatVal {n : ℕ} (T : Term n) (v : Fin n) : Bool :=
  match T.find? (fun l => decide (l.var = v)) with
  | some l => l.pos
  | none => false

/-- Partial order on restrictions: `restrictExtends ρ₁ ρ₂` means `ρ₂` agrees with `ρ₁` on every fixed
coordinate of `ρ₁`. -/
def restrictExtends {n : ℕ} (ρ₁ ρ₂ : Restriction n) : Prop :=
  ∀ i b, ρ₁ i = some b → ρ₂ i = some b

/-- Patch a restriction `ρ` by setting every variable `v ∈ S` to `some (σ v)`. -/
def patchRestrict {n : ℕ} (ρ : Restriction n) (S : Finset (Fin n)) (σ : Fin n → Bool) :
    Restriction n :=
  fun v => if v ∈ S then some (σ v) else ρ v

/-- Number of free (`none`) coordinates in `ρ`. -/
def numFree {n : ℕ} (ρ : Restriction n) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => (ρ i).isNone)).card

/-- A dead term evaluates to `false` under every completion of `ρ`. -/
theorem term_eval_eq_false_of_isDead {n : ℕ} {ρ : Restriction n} {T : Term n}
    (hd : (termIsDead ρ T) = true) (y : Fin n → Bool) :
    Term.eval (completeAssign ρ y) T = false := by
  unfold termIsDead at hd
  rcases Bool.or_eq_true_iff.mp hd with hc | hf
  · exact Term.eval_eq_false_of_contradictory hc _
  · obtain ⟨l, hlT, hlf⟩ := List.any_eq_true.mp hf
    unfold Term.eval
    apply List.all_eq_false.mpr
    refine ⟨l, hlT, ?_⟩
    unfold litIsFalsified at hlf
    cases hρ : ρ l.var with
    | none => simp [hρ] at hlf
    | some b =>
        simp only [hρ] at hlf
        cases b <;> cases hp : l.pos <;> simp_all [Lit.eval, completeAssign]

/-- A non-dead term with no live variables under `ρ` evaluates to `true` under every completion. -/
theorem term_eval_eq_true_of_liveVars_nil {n : ℕ} {ρ : Restriction n} {T : Term n}
    (hd : (termIsDead ρ T) = false) (hl : (termLiveVars ρ T) = []) (y : Fin n → Bool) :
    Term.eval (completeAssign ρ y) T = true := by
  unfold Term.eval
  apply List.all_eq_true.mpr
  intro l hlT
  have hnot_dead : litIsFalsified ρ l = false := by
    unfold termIsDead at hd
    have h2 : T.any (litIsFalsified ρ) = false := (Bool.or_eq_false_iff.mp hd).2
    exact Bool.eq_false_iff.mpr (List.any_eq_false.mp h2 l hlT)
  cases hρ : ρ l.var with
  | none =>
      have hmem : l.var ∈ (termLiveVars ρ T) := by
        unfold termLiveVars
        rw [List.mem_dedup]
        exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hlT, by simp [hρ]⟩)
      rw [hl] at hmem; cases hmem
  | some b =>
      unfold litIsFalsified at hnot_dead
      simp only [hρ] at hnot_dead
      cases b <;> cases hp : l.pos <;> simp_all [Lit.eval, completeAssign]

/-- `termIsDead` is monotone under restriction extension. -/
theorem termIsDead_mono {n : ℕ} {ρ₁ ρ₂ : Restriction n} (hext : restrictExtends ρ₁ ρ₂)
    {T : Term n} (hd : (termIsDead ρ₁ T) = true) : (termIsDead ρ₂ T) = true := by
  unfold termIsDead at hd ⊢
  rcases Bool.or_eq_true_iff.mp hd with hc | hf
  · simp [hc]
  · obtain ⟨l, hlT, hlf⟩ := List.any_eq_true.mp hf
    rw [Bool.or_eq_true]
    right
    refine List.any_eq_true.mpr ⟨l, hlT, ?_⟩
    unfold litIsFalsified at hlf ⊢
    cases hρ : ρ₁ l.var with
    | none => simp [hρ] at hlf
    | some b =>
        simp only [hρ] at hlf
        rw [hext l.var b hρ]
        exact hlf

/-- For a non-dead term `T`, `(termSatVal T) l.var = l.pos` for every literal `l ∈ T`. -/
theorem termSatVal_eq_pos {n : ℕ} {ρ : Restriction n} {T : Term n}
    (hd : (termIsDead ρ T) = false) {l : Lit n} (hl : l ∈ T) :
    (termSatVal T) l.var = l.pos := by
  have hnc : T.isContradictory = false := (Bool.or_eq_false_iff.mp hd).1
  unfold termSatVal
  cases hf : T.find? (fun l' => decide (l'.var = l.var)) with
  | none =>
      have := List.find?_eq_none.mp hf l hl
      simp at this
  | some l' =>
      have hmem := List.mem_of_find?_eq_some hf
      have hvar : l'.var = l.var := of_decide_eq_true
        (List.find?_some (p := fun l' : Lit n => decide (l'.var = l.var)) hf)
      by_contra hpol
      have hc : T.isContradictory = true := by
        unfold Term.isContradictory
        exact List.any_eq_true.mpr ⟨l', hmem, List.any_eq_true.mpr
          ⟨l, hl, decide_eq_true ⟨hvar, hpol⟩⟩⟩
      rw [hnc] at hc; cases hc

/-- Setting live variables of a non-dead term `T` to `some ((termSatVal T) v)` keeps `T` non-dead. -/
theorem termIsDead_false_of_sat {n : ℕ} {ρ ρ' : Restriction n} {T : Term n}
    (hd : (termIsDead ρ T) = false)
    (hagree : ∀ v ∈ T.vars, ρ' v = ρ v ∨ ρ' v = some ((termSatVal T) v)) :
    (termIsDead ρ' T) = false := by
  have hnc : T.isContradictory = false := (Bool.or_eq_false_iff.mp hd).1
  have hnf : T.any (litIsFalsified ρ) = false := (Bool.or_eq_false_iff.mp hd).2
  unfold termIsDead
  rw [hnc, Bool.false_or]
  apply List.any_eq_false.mpr
  intro l hl
  have hv : l.var ∈ T.vars := List.mem_toFinset.mpr (List.mem_map_of_mem hl)
  rcases hagree l.var hv with heq | hsat
  · unfold litIsFalsified
    rw [heq]
    exact List.any_eq_false.mp hnf l hl
  · unfold litIsFalsified
    rw [hsat, termSatVal_eq_pos hd hl]
    cases l.pos <;> decide

/-- Every variable in `(termLiveVars ρ T)` is free in `ρ` and belongs to `T.vars`. -/
theorem mem_termLiveVars {n : ℕ} {ρ : Restriction n} {T : Term n} {v : Fin n}
    (hv : v ∈ (termLiveVars ρ T)) : ρ v = none ∧ v ∈ T.vars := by
  unfold termLiveVars at hv
  rw [List.mem_dedup] at hv
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
  obtain ⟨hlT, hnone⟩ := List.mem_filter.mp hl
  refine ⟨?_, List.mem_toFinset.mpr (List.mem_map_of_mem hlT)⟩
  cases h : ρ l.var with
  | none => rfl
  | some b => simp [h] at hnone

/-- Converse characterization of `(termLiveVars ρ T)`: if `v ∈ T.vars` and `ρ v = none`, then
`v ∈ (termLiveVars ρ T)`. -/
theorem mem_termLiveVars_of_free {n : ℕ} {ρ : Restriction n} {T : Term n} {v : Fin n}
    (hvT : v ∈ T.vars) (hfree : ρ v = none) : v ∈ (termLiveVars ρ T) := by
  unfold termLiveVars
  rw [List.mem_dedup]
  obtain ⟨l, hlT, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hvT)
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hlT, by simp [hfree]⟩)

/-- `(termLiveVars ρ T)` has no duplicate entries. -/
theorem termLiveVars_nodup {n : ℕ} (ρ : Restriction n) (T : Term n) :
    ((termLiveVars ρ T)).Nodup :=
  List.nodup_dedup _

/-- Complete binary branching over a list of variables `vs`, applying continuation `k` at each
leaf restriction. -/
def branchList {n : ℕ} : List (Fin n) → Restriction n → (Restriction n → DTree n) → DTree n
  | [], ρ, k => k ρ
  | v :: vs, ρ, k =>
      .branch v
        (branchList vs (Function.update ρ v (some false)) k)
        (branchList vs (Function.update ρ v (some true)) k)

/-- Apply a Boolean assignment `α` to a list of variables in `ρ`. -/
def assignList {n : ℕ} (α : Fin n → Bool) : List (Fin n) → Restriction n → Restriction n
  | [], ρ => ρ
  | v :: vs, ρ => assignList α vs (Function.update ρ v (some (α v)))

/-- Evaluating `branchList vs ρ k` on `y` equals evaluating `k (assignList y vs ρ)` on `y`. -/
theorem branchList_eval {n : ℕ} (vs : List (Fin n)) (ρ : Restriction n)
    (k : Restriction n → DTree n) (y : Fin n → Bool) :
    (branchList vs ρ k).eval y = (k (assignList y vs ρ)).eval y := by
  induction vs generalizing ρ with
  | nil => rfl
  | cons v vs ih =>
      simp only [branchList, DTree.eval, assignList]
      cases y v <;> simp [ih]

/-- `completeAssign (assignList y vs ρ) y = completeAssign ρ y` whenever every `v ∈ vs` is
either `none` or already `some (y v)`. -/
theorem completeAssign_assignList {n : ℕ} (vs : List (Fin n)) (ρ : Restriction n)
    (y : Fin n → Bool) (h : ∀ v ∈ vs, ρ v = none ∨ ρ v = some (y v)) :
    completeAssign (assignList y vs ρ) y = completeAssign ρ y := by
  induction vs generalizing ρ with
  | nil => rfl
  | cons v vs ih =>
      simp only [assignList]
      have hv := h v List.mem_cons_self
      have hu : completeAssign (Function.update ρ v (some (y v))) y = completeAssign ρ y := by
        funext i; by_cases hi : i = v
        · subst hi
          rcases hv with h1 | h2
          · simp [completeAssign, h1]
          · simp [completeAssign, h2]
        · simp [completeAssign, hi]
      rw [ih (Function.update ρ v (some (y v))), hu]
      intro u hu'
      by_cases huv : u = v
      · right; subst huv; simp
      · simp [huv, h u (List.mem_cons_of_mem v hu')]

/-- Pointwise evaluation of `assignList α vs ρ` on a `Nodup` list `vs`. -/
theorem assignList_apply {n : ℕ} (α : Fin n → Bool) (vs : List (Fin n)) (ρ : Restriction n)
    (u : Fin n) :
    assignList α vs ρ u = if u ∈ vs then some (α u) else ρ u := by
  induction vs generalizing ρ with
  | nil => simp [assignList]
  | cons v vs ih =>
      simp only [assignList, List.mem_cons]
      rw [ih]
      by_cases hvs : u ∈ vs
      · simp [hvs]
      · by_cases huv : u = v
        · subst huv; simp [hvs]
        · simp [hvs, huv]

/-- Setting a free variable strictly decreases `numFree`. -/
theorem numFree_update_some {n : ℕ} (ρ : Restriction n) {v : Fin n} (hv : ρ v = none) (b : Bool) :
    numFree (Function.update ρ v (some b)) + 1 = numFree ρ := by
  unfold numFree
  have hmem : v ∈ Finset.univ.filter (fun i : Fin n => (ρ i).isNone) := by simp [hv]
  have heq :
      Finset.univ.filter (fun i : Fin n => (Function.update ρ v (some b) i).isNone) =
        (Finset.univ.filter (fun i : Fin n => (ρ i).isNone)).erase v := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hi : i = v
    · subst hi; simp
    · simp [hi]
  rw [heq, Finset.card_erase_add_one hmem]

/-- Setting a variable never increases `numFree`. -/
theorem numFree_update_some_le {n : ℕ} (ρ : Restriction n) (v : Fin n) (b : Bool) :
    numFree (Function.update ρ v (some b)) ≤ numFree ρ := by
  cases h : ρ v with
  | none => have := numFree_update_some ρ h b; omega
  | some c =>
      unfold numFree
      have heq :
          Finset.univ.filter (fun i : Fin n => (Function.update ρ v (some b) i).isNone) =
            Finset.univ.filter (fun i : Fin n => (ρ i).isNone) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i = v
        · subst hi; simp [h]
        · simp [hi]
      rw [heq]

/-- `assignList` over a nonempty list starting with a free variable strictly decreases `numFree`. -/
theorem numFree_assignList_lt {n : ℕ} (α : Fin n → Bool) (v : Fin n) (vs : List (Fin n))
    (ρ : Restriction n) (hv : ρ v = none) :
    numFree (assignList α (v :: vs) ρ) < numFree ρ := by
  have hle : ∀ (ws : List (Fin n)) (σ : Restriction n), numFree (assignList α ws σ) ≤ numFree σ := by
    intro ws
    induction ws with
    | nil => intro σ; exact Nat.le_refl _
    | cons w ws' ih =>
        intro σ
        exact (ih _).trans (numFree_update_some_le σ w (α w))
  have h1 := hle vs (Function.update ρ v (some (α v)))
  have h2 := numFree_update_some ρ hv (α v)
  simp only [assignList]
  omega

/-- Canonical decision tree builder with explicit recursion fuel `fuel`. -/
def buildCDT {n : ℕ} : ℕ → DNF n → Restriction n → DTree n
  | 0, F, ρ =>
      match F.find? (fun T => !((termIsDead ρ T))) with
      | none => .leaf false
      | some T => if ((termLiveVars ρ T)).isEmpty then .leaf true else .leaf false
  | fuel + 1, F, ρ =>
      match F.find? (fun T => !((termIsDead ρ T))) with
      | none => .leaf false
      | some T =>
          let vs := (termLiveVars ρ T)
          if vs.isEmpty then .leaf true
          else branchList vs ρ (fun ρ' => buildCDT fuel F ρ')

/-- Canonical decision tree `cdt F ρ` for DNF `F` under restriction `ρ`. -/
def cdt {n : ℕ} (F : DNF n) (ρ : Restriction n) : DTree n :=
  buildCDT (numFree ρ) F ρ

/-- Soundness of `buildCDT` whenever `numFree ρ ≤ fuel`. -/
theorem buildCDT_eval {n : ℕ} : ∀ (fuel : ℕ) (F : DNF n) (ρ : Restriction n) (y : Fin n → Bool),
    numFree ρ ≤ fuel → (buildCDT fuel F ρ).eval y = F.eval (completeAssign ρ y)
  | 0, F, ρ, y, hfuel => by
      simp only [buildCDT]
      cases hf : F.find? (fun T => !((termIsDead ρ T))) with
      | none =>
          simp only [DTree.eval]
          symm
          unfold DNF.eval
          apply List.any_eq_false.mpr
          intro T hTF
          have hdead : (termIsDead ρ T) = true := by
            have := List.find?_eq_none.mp hf T hTF
            cases h : (termIsDead ρ T) <;> simp_all
          rw [term_eval_eq_false_of_isDead hdead y]; decide
      | some T =>
          have hTF := List.mem_of_find?_eq_some hf
          have hnd : (termIsDead ρ T) = false := by
            have := List.find?_some (p := fun T : Term n => !((termIsDead ρ T))) hf
            cases h : (termIsDead ρ T) <;> simp_all
          have hnil : (termLiveVars ρ T) = [] := by
            cases hv : (termLiveVars ρ T) with
            | nil => rfl
            | cons v vs =>
                have hfree := (mem_termLiveVars (hv ▸ List.mem_cons_self)).1
                have hpos : 0 < numFree ρ := by
                  unfold numFree
                  exact Finset.card_pos.mpr ⟨v, by simp [hfree]⟩
                omega
          simp only [hnil, List.isEmpty_nil, ↓reduceIte, DTree.eval]
          symm
          unfold DNF.eval
          exact List.any_eq_true.mpr ⟨T, hTF, term_eval_eq_true_of_liveVars_nil hnd hnil y⟩
  | fuel + 1, F, ρ, y, hfuel => by
      simp only [buildCDT]
      cases hf : F.find? (fun T => !((termIsDead ρ T))) with
      | none =>
          simp only [DTree.eval]
          symm
          unfold DNF.eval
          apply List.any_eq_false.mpr
          intro T hTF
          have hdead : (termIsDead ρ T) = true := by
            have := List.find?_eq_none.mp hf T hTF
            cases h : (termIsDead ρ T) <;> simp_all
          rw [term_eval_eq_false_of_isDead hdead y]; decide
      | some T =>
          have hTF := List.mem_of_find?_eq_some hf
          have hnd : (termIsDead ρ T) = false := by
            have := List.find?_some (p := fun T : Term n => !((termIsDead ρ T))) hf
            cases h : (termIsDead ρ T) <;> simp_all
          cases hvs : (termLiveVars ρ T) with
          | nil =>
              simp only [hvs, List.isEmpty_nil, ↓reduceIte, DTree.eval]
              symm
              unfold DNF.eval
              exact List.any_eq_true.mpr ⟨T, hTF, term_eval_eq_true_of_liveVars_nil hnd hvs y⟩
          | cons v vs =>
              simp only [hvs, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
              rw [branchList_eval]
              have hvfree : ρ v = none := (mem_termLiveVars (hvs ▸ List.mem_cons_self)).1
              have hlt := numFree_assignList_lt y v vs ρ hvfree
              rw [buildCDT_eval fuel F _ y (by omega)]
              have hcomp := completeAssign_assignList (v :: vs) ρ y (fun u hu =>
                Or.inl (mem_termLiveVars (hvs ▸ hu)).1)
              rw [hcomp]

/-- Soundness of the canonical decision tree `cdt F ρ`. -/
theorem cdt_eval {n : ℕ} (F : DNF n) (ρ : Restriction n) (y : Fin n → Bool) :
    (cdt F ρ).eval y = F.eval (completeAssign ρ y) :=
  buildCDT_eval (numFree ρ) F ρ y (Nat.le_refl _)

/-- Extracting a witness assignment `α` from a lower bound on `(branchList vs ρ k).depth` when
`vs.Nodup`. -/
private theorem exists_assign_of_le_depth_branchList {n : ℕ} (vs : List (Fin n)) (hnd : vs.Nodup)
    (ρ : Restriction n) (k : Restriction n → DTree n) {t : ℕ}
    (ht : t ≤ (branchList vs ρ k).depth) :
    ∃ α : Fin n → Bool, t - vs.length ≤ (k (assignList α vs ρ)).depth := by
  induction vs generalizing ρ t with
  | nil =>
      refine ⟨fun _ => false, ?_⟩
      simpa [branchList, assignList] using ht
  | cons v vs ih =>
      obtain ⟨hv_notmem, hnd_vs⟩ := List.nodup_cons.mp hnd
      simp only [branchList, DTree.depth, List.length_cons] at ht ⊢
      have hupd_eq : ∀ (α : Fin n → Bool) (b : Bool),
          assignList (Function.update α v b) (v :: vs) ρ =
            assignList α vs (Function.update ρ v (some b)) := by
        intro α b
        funext u
        rw [assignList_apply, assignList_apply]
        by_cases huv : u = v
        · subst huv; simp [hv_notmem]
        · by_cases hus : u ∈ vs <;> simp [huv, hus]
      by_cases hle : (branchList vs (Function.update ρ v (some false)) k).depth ≤
          (branchList vs (Function.update ρ v (some true)) k).depth
      · have h1 : t - 1 ≤ (branchList vs (Function.update ρ v (some true)) k).depth := by omega
        obtain ⟨α, hα⟩ := ih hnd_vs (Function.update ρ v (some true)) h1
        refine ⟨Function.update α v true, ?_⟩
        rw [hupd_eq]
        omega
      · have h1 : t - 1 ≤ (branchList vs (Function.update ρ v (some false)) k).depth := by omega
        obtain ⟨α, hα⟩ := ih hnd_vs (Function.update ρ v (some false)) h1
        refine ⟨Function.update α v false, ?_⟩
        rw [hupd_eq]
        omega

/-- Deterministic Razborov decoder reconstructing the set `S` of modified variables from the
encoded restriction `cur`, optional active term `curT`, and auxiliary instructions
`List (Fin w × Bool × Bool)`. -/
def decodeLoop {n w : ℕ} (F : DNF n) :
    Restriction n → Option (Term n) → List (Fin w × Bool × Bool) → Option (Finset (Fin n))
  | _, _, [] => some ∅
  | cur, curT, (pos, bit, endBlock) :: rest =>
      let Topt := match curT with
        | some T => some T
        | none => F.find? (fun T => !((termIsDead cur T)))
      match Topt with
      | none => none
      | some T =>
          match T[pos.val]? with
          | none => none
          | some l =>
              let cur' := Function.update cur l.var (some bit)
              let nextT := if endBlock then none else some T
              (decodeLoop F cur' nextT rest).map (insert l.var)

/-- Helper: given `v ∈ T.vars` and `T.length ≤ w`, find an index `pos : Fin w` where `T[pos]?` is
a literal on variable `v`. -/
private theorem exists_lit_index {n w : ℕ} {T : Term n} (hT : T.length ≤ w) {v : Fin n}
    (hv : v ∈ T.vars) : ∃ (pos : Fin w) (l : Lit n), T[pos.val]? = some l ∧ l.var = v := by
  obtain ⟨l, hlT, hlv⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hlT
  refine ⟨⟨k, hk.trans_le hT⟩, l, ?_, hlv⟩
  rw [List.getElem?_eq_getElem hk, hget]

/-- Helper: if `F.find? (fun T => !(termIsDead ρ T)) = some T`, `restrictExtends ρ ρ'`, and
`(termIsDead ρ' T) = false`, then `F.find? (fun T => !(termIsDead ρ' T)) = some T`. -/
private theorem find?_preserve_first_alive {n : ℕ} (F : DNF n) {ρ ρ' : Restriction n}
    (hext : restrictExtends ρ ρ') {T : Term n} (hf : F.find? (fun U => !((termIsDead ρ U))) = some T)
    (halive : (termIsDead ρ' T) = false) :
    F.find? (fun U => !((termIsDead ρ' U))) = some T := by
  induction F with
  | nil => simp at hf
  | cons U Us ih =>
      simp only [List.find?_cons] at hf ⊢
      cases hU : (termIsDead ρ U)
      · simp only [hU, Bool.not_false] at hf
        injection hf with hUT
        subst hUT
        simp [halive]
      · simp only [hU, Bool.not_true] at hf
        have hU' : (termIsDead ρ' U) = true := termIsDead_mono hext hU
        simp only [hU', Bool.not_true]
        exact ih hf

/-- Helper: encode a nonempty list `vs` of variables belonging to `T.vars` (`T.length ≤ w`) into
auxiliary instructions that run `decodeLoop` with active term `some T` (or `none` on the first step
when `find?` returns `some T`), updating `cur` by `assignList α vs cur` and ending with `curT = none`
when `closeBlock = true`. -/
private theorem decode_block_aux {n w : ℕ} (F : DNF n) (T : Term n) (hTw : T.length ≤ w)
    (α : Fin n → Bool) (closeBlock : Bool) :
    ∀ (vs : List (Fin n)), vs ≠ [] → (∀ v ∈ vs, v ∈ T.vars) →
      ∃ aux : List (Fin w × Bool × Bool),
        aux.length = vs.length ∧
        ∀ (cur : Restriction n) (rest : List (Fin w × Bool × Bool))
          (_hfind : F.find? (fun U => !((termIsDead cur U))) = some T)
          (S_tail : Finset (Fin n)),
          decodeLoop F (assignList α vs cur) (if closeBlock then none else some T) rest =
            some S_tail →
          decodeLoop F cur none (aux ++ rest) = some (vs.toFinset ∪ S_tail) := by
  -- First prove the version starting with `curT = some T` for any list `vs` (possibly empty after head).
  have hmid :
      ∀ (vs : List (Fin n)), vs ≠ [] → (∀ v ∈ vs, v ∈ T.vars) →
        ∃ aux : List (Fin w × Bool × Bool),
          aux.length = vs.length ∧
          ∀ (cur : Restriction n) (rest : List (Fin w × Bool × Bool)) (S_tail : Finset (Fin n)),
            decodeLoop F (assignList α vs cur) (if closeBlock then none else some T) rest =
              some S_tail →
            decodeLoop F cur (some T) (aux ++ rest) = some (vs.toFinset ∪ S_tail) := by
    intro vs
    induction vs with
    | nil => intro h; exact absurd rfl h
    | cons v vs ih =>
        intro _ hvars
        obtain ⟨pos, l, hget, hlv⟩ := exists_lit_index hTw (hvars v List.mem_cons_self)
        cases vs with
        | nil =>
            refine ⟨[(pos, α v, closeBlock)], rfl, ?_⟩
            intro cur rest S_tail hrest
            simp only [List.cons_append, List.nil_append, decodeLoop, hget, hlv,
              assignList] at hrest ⊢
            rw [hrest]
            simp
        | cons v₂ vs₂ =>
            obtain ⟨aux_tl, hlen_tl, hdec_tl⟩ := ih (by simp)
              (fun u hu => hvars u (List.mem_cons_of_mem v hu))
            refine ⟨(pos, α v, false) :: aux_tl, by simp [hlen_tl], ?_⟩
            intro cur rest S_tail hrest
            simp only [List.cons_append, decodeLoop, hget, hlv, Bool.false_eq_true, ↓reduceIte]
            have h1 := hdec_tl (Function.update cur v (some (α v))) rest S_tail
              (by simpa [assignList] using hrest)
            rw [h1]
            simp [Finset.insert_union]
  intro vs hne hvars
  obtain ⟨aux, hlen, hdec⟩ := hmid vs hne hvars
  refine ⟨aux, hlen, ?_⟩
  intro cur rest hfind S_tail hrest
  cases haux : aux with
  | nil =>
      rw [haux] at hlen
      cases vs with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hlen
  | cons a as =>
      rcases a with ⟨pos, bit, endB⟩
      have h1 := hdec cur rest S_tail hrest
      rw [haux] at h1
      simpa only [List.cons_append, decodeLoop, hfind] using h1

/-- **Razborov Encoding Lemma for `buildCDT`:**
Whenever `F : DNF n` has width `≤ w`, `numFree ρ ≤ fuel`, and `t ≤ (buildCDT fuel F ρ).depth`,
there exist a `t`-element set `S` of free coordinates of `ρ`, an assignment `σ`, and an auxiliary
list `aux` of length `t` from `Fin w × Bool × Bool` such that `decodeLoop` recovers `S` exactly
from `patchRestrict ρ S σ` and `aux`. -/
private theorem buildCDT_bad_encode {n w : ℕ} (F : DNF n) (hFw : F.hasWidth w) :
    ∀ (fuel : ℕ) (ρ : Restriction n) (t : ℕ),
      numFree ρ ≤ fuel → t ≤ (buildCDT fuel F ρ).depth →
      ∃ (S : Finset (Fin n)) (σ : Fin n → Bool) (aux : List (Fin w × Bool × Bool)),
        S.card = t ∧
        (∀ v ∈ S, ρ v = none) ∧
        aux.length = t ∧
        decodeLoop F (patchRestrict ρ S σ) none aux = some S
  | fuel, ρ, 0, _, _ =>
      ⟨∅, fun _ => false, [], by simp, by simp, rfl, rfl⟩
  | 0, ρ, t + 1, _, ht => by
      simp only [buildCDT] at ht
      cases hf : F.find? (fun T => !((termIsDead ρ T))) with
      | none => simp [hf, DTree.depth] at ht
      | some T =>
          simp only [hf] at ht
          split_ifs at ht <;> simp [DTree.depth] at ht
  | fuel + 1, ρ, t + 1, hfuel, ht => by
      simp only [buildCDT] at ht
      cases hf : F.find? (fun T => !((termIsDead ρ T))) with
      | none => simp [hf, DTree.depth] at ht
      | some T =>
          simp only [hf] at ht
          have hTF : T ∈ F := List.mem_of_find?_eq_some hf
          have hTw : T.length ≤ w := hFw T hTF
          have hTnd : (termIsDead ρ T) = false := by
            have := List.find?_some (p := fun U : Term n => !((termIsDead ρ U))) hf
            cases h : (termIsDead ρ T) <;> simp_all
          cases hvs : (termLiveVars ρ T) with
          | nil => simp [hvs, DTree.depth] at ht
          | cons v₀ vs₀ =>
              simp only [hvs, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at ht
              let vs := v₀ :: vs₀
              have hvs_eq : (termLiveVars ρ T) = vs := hvs
              have hvs_nd : vs.Nodup := hvs_eq ▸ termLiveVars_nodup ρ T
              have hvs_free : ∀ v ∈ vs, ρ v = none := fun v hv =>
                (mem_termLiveVars (hvs_eq ▸ hv)).1
              have hvs_vars : ∀ v ∈ vs, v ∈ T.vars := fun v hv =>
                (mem_termLiveVars (hvs_eq ▸ hv)).2
              by_cases hcut : t + 1 ≤ vs.length
              · -- Subcase A: the current block already reaches depth `t + 1`; truncate to `vs.take (t + 1)`.
                let vs' := vs.take (t + 1)
                have hlen' : vs'.length = t + 1 := by simp [vs', Nat.min_eq_left hcut]
                have hnd' : vs'.Nodup := hvs_nd.take
                have hne' : vs' ≠ [] := by intro h; rw [h] at hlen'; simp at hlen'
                have hsub' : ∀ v ∈ vs', v ∈ vs := fun v hv => List.mem_of_mem_take hv
                let S : Finset (Fin n) := vs'.toFinset
                have hScard : S.card = t + 1 := by
                  rw [List.toFinset_card_of_nodup hnd', hlen']
                have hSfree : ∀ v ∈ S, ρ v = none := fun v hv =>
                  hvs_free v (hsub' v (List.mem_toFinset.mp hv))
                let σ : Fin n → Bool := (termSatVal T)
                have hext : restrictExtends ρ (patchRestrict ρ S σ) := by
                  intro i b hi
                  have hni : i ∉ S := fun hmem => by rw [hSfree i hmem] at hi; cases hi
                  simp [patchRestrict, hni, hi]
                have hT_alive : (termIsDead (patchRestrict ρ S σ) T) = false := by
                  apply termIsDead_false_of_sat hTnd
                  intro v _
                  by_cases hv : v ∈ S
                  · right; simp [patchRestrict, hv, σ]
                  · left; simp [patchRestrict, hv]
                have hfind' : F.find? (fun U => !((termIsDead (patchRestrict ρ S σ) U))) = some T :=
                  find?_preserve_first_alive F hext hf hT_alive
                obtain ⟨aux, haux_len, hdec⟩ :=
                  decode_block_aux F T hTw (fun _ => false) false vs' hne'
                    (fun v hv => hvs_vars v (hsub' v hv))
                have hres := hdec (patchRestrict ρ S σ) [] hfind' ∅ rfl
                simp only [List.append_nil, Finset.union_empty] at hres
                exact ⟨S, σ, aux, hScard, hSfree, haux_len.trans hlen', hres⟩
              · -- Subcase B: `vs.length < t + 1`; recurse into the deepest branch of `branchList`.
                obtain ⟨α, hα⟩ := exists_assign_of_le_depth_branchList vs hvs_nd ρ
                  (fun ρ' => buildCDT fuel F ρ') ht
                let ρ_mid := assignList α vs ρ
                have hnf_lt : numFree ρ_mid < numFree ρ :=
                  numFree_assignList_lt α v₀ vs₀ ρ (hvs_free v₀ List.mem_cons_self)
                obtain ⟨S_tl, σ_tl, aux_tl, hStl_card, hStl_free, haux_tl_len, hdec_tl⟩ :=
                  buildCDT_bad_encode F hFw fuel ρ_mid (t + 1 - vs.length) (by omega) hα
                have hdisj : Disjoint vs.toFinset S_tl := by
                  rw [Finset.disjoint_left]
                  intro v hv1 hv2
                  have h1 : ρ_mid v = some (α v) := by
                    simp [ρ_mid, assignList_apply, List.mem_toFinset.mp hv1]
                  have h2 : ρ_mid v = none := hStl_free v hv2
                  rw [h1] at h2; cases h2
                let S : Finset (Fin n) := vs.toFinset ∪ S_tl
                have hScard : S.card = t + 1 := by
                  rw [Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hvs_nd,
                    hStl_card]
                  omega
                have hSfree : ∀ v ∈ S, ρ v = none := by
                  intro v hv
                  rcases Finset.mem_union.mp hv with hv1 | hv2
                  · exact hvs_free v (List.mem_toFinset.mp hv1)
                  · have hnot : v ∉ vs := fun hm =>
                      Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hm) hv2
                    have h := hStl_free v hv2
                    simpa [ρ_mid, assignList_apply, hnot] using h
                let σ : Fin n → Bool := fun v =>
                  if v ∈ vs.toFinset then (termSatVal T) v else σ_tl v
                have hext : restrictExtends ρ (patchRestrict ρ S σ) := by
                  intro i b hi
                  have hni : i ∉ S := fun hmem => by rw [hSfree i hmem] at hi; cases hi
                  simp [patchRestrict, hni, hi]
                have hT_alive : (termIsDead (patchRestrict ρ S σ) T) = false := by
                  apply termIsDead_false_of_sat hTnd
                  intro v hvT
                  by_cases hvs_m : v ∈ vs.toFinset
                  · right
                    have hvS : v ∈ S := Finset.mem_union_left S_tl hvs_m
                    dsimp only [patchRestrict, σ]
                    rw [ite_eq_left hvS, ite_eq_left hvs_m]
                  · left
                    have hnot_tl : v ∉ S_tl := by
                      intro hv_tl
                      have hfree_v : ρ v = none := hSfree v (Finset.mem_union_right _ hv_tl)
                      have hlive : v ∈ (termLiveVars ρ T) := mem_termLiveVars_of_free hvT hfree_v
                      rw [hvs_eq] at hlive
                      exact hvs_m (List.mem_toFinset.mpr hlive)
                    have hvS : v ∉ S := by simp [S, hvs_m, hnot_tl]
                    simp [patchRestrict, hvS]
                have hfind' : F.find? (fun U => !((termIsDead (patchRestrict ρ S σ) U))) = some T :=
                  find?_preserve_first_alive F hext hf hT_alive
                have hcur_eq : assignList α vs (patchRestrict ρ S σ) =
                    patchRestrict ρ_mid S_tl σ_tl := by
                  funext v
                  rw [assignList_apply]
                  by_cases hv : v ∈ vs
                  · have hnot_tl : v ∉ S_tl :=
                      Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hv)
                    simp [patchRestrict, ρ_mid, assignList_apply, hv, hnot_tl]
                  · by_cases hv_tl : v ∈ S_tl
                    · have hvS : v ∈ S := Finset.mem_union_right _ hv_tl
                      have hv_not_fin : v ∉ vs.toFinset := by simpa using hv
                      dsimp only [patchRestrict, σ]
                      rw [ite_eq_right hv, ite_eq_left hvS, ite_eq_right hv_not_fin, ite_eq_left hv_tl]
                    · have hvS : v ∉ S := by simp [S, hv, hv_tl]
                      simp [patchRestrict, ρ_mid, assignList_apply, hv, hv_tl, hvS]
                obtain ⟨aux_hd, haux_hd_len, hdec_hd⟩ :=
                  decode_block_aux F T hTw α true vs (by simp [vs]) hvs_vars
                have hres := hdec_hd (patchRestrict ρ S σ) aux_tl hfind' S_tl
                  (by simpa [hcur_eq] using hdec_tl)
                refine ⟨S, σ, aux_hd ++ aux_tl, hScard, hSfree, ?_, hres⟩
                rw [List.length_append, haux_hd_len, haux_tl_len]
                omega

/-- Exact PMF scaling ratio between `ρ` and `patchRestrict ρ S σ` when `S` consists of `t` free
coordinates of `ρ`. -/
private theorem restrictPMF_patch_ratio {n : ℕ} (p : ℝ) (ρ : Restriction n)
    (S : Finset (Fin n)) (σ : Fin n → Bool) (hfree : ∀ v ∈ S, ρ v = none) :
    ((1 - p) / 2) ^ S.card * restrictPMF p ρ =
      p ^ S.card * restrictPMF p (patchRestrict ρ S σ) := by
  unfold restrictPMF
  have hsplit : ∀ (f : Fin n → ℝ),
      ∏ i : Fin n, f i = (∏ i ∈ S, f i) * (∏ i ∈ Finset.univ \ S, f i) := by
    intro f
    rw [← Finset.prod_union (Finset.disjoint_sdiff)]
    congr 1
    ext i; simp
  rw [hsplit (fun i => coordPMF p (ρ i)), hsplit (fun i => coordPMF p (patchRestrict ρ S σ i))]
  have h1 : ∏ i ∈ S, coordPMF p (ρ i) = p ^ S.card := by
    have hc : ∏ i ∈ S, coordPMF p (ρ i) = ∏ _i ∈ S, p :=
      Finset.prod_congr rfl (fun i hi => by rw [hfree i hi]; rfl)
    rw [hc, Finset.prod_const]
  have h2 : ∏ i ∈ S, coordPMF p (patchRestrict ρ S σ i) = ((1 - p) / 2) ^ S.card := by
    have hc : ∏ i ∈ S, coordPMF p (patchRestrict ρ S σ i) = ∏ _i ∈ S, ((1 - p) / 2) :=
      Finset.prod_congr rfl (fun i hi => by simp [patchRestrict, hi, coordPMF])
    rw [hc, Finset.prod_const]
  have h3 : ∏ i ∈ Finset.univ \ S, coordPMF p (patchRestrict ρ S σ i) =
      ∏ i ∈ Finset.univ \ S, coordPMF p (ρ i) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hnot : i ∉ S := (Finset.mem_sdiff.mp hi).2
    simp [patchRestrict, hnot]
  rw [h1, h2, h3]
  ring

/-- **Håstad Switching Lemma under Independent `p`-Random Restrictions (`R_p`):**
For every `w`-DNF `F` (`F.hasWidth w`), every threshold `t : ℕ`, and every `0 ≤ p ≤ 1 / 2`,
`Pr_{ρ ~ R_p}[t ≤ (cdt F ρ).depth] ≤ (16 * w * p) ^ t`, completely independent of `n` and `|F|`. -/
theorem hastad_switching_lemma_rp {n w t : ℕ} (F : DNF n) (hFw : F.hasWidth w)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => t ≤ (cdt F ρ).depth),
        restrictPMF p ρ ≤ (16 * (w : ℝ) * p) ^ t := by
  by_cases ht0 : t = 0
  · subst ht0
    simp only [pow_zero]
    calc
      ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => 0 ≤ (cdt F ρ).depth), restrictPMF p ρ
          ≤ ∑ ρ : Restriction n, restrictPMF p ρ :=
            Finset.sum_le_univ_sum_of_nonneg (fun ρ => restrictPMF_nonneg hp0 (by linarith) ρ)
      _ = 1 := restrictPMF_sum_eq_one p
  · by_cases hw0 : w = 0
    · subst hw0
      -- Every term in `F` is empty, so `cdt F ρ` always has depth `0 < t`.
      have hempty :
          Finset.univ.filter (fun ρ : Restriction n => t ≤ (cdt F ρ).depth) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro ρ hρ
        have hdep : t ≤ (cdt F ρ).depth := (Finset.mem_filter.mp hρ).2
        have h0 : (cdt F ρ).depth = 0 := by
          unfold cdt
          cases numFree ρ with
          | zero =>
              simp only [buildCDT]
              cases F.find? (fun T => !((termIsDead ρ T))) with
              | none => rfl
              | some T => by_cases h : (termLiveVars ρ T).isEmpty <;> simp [h, DTree.depth]
          | succ k =>
              simp only [buildCDT]
              cases hf : F.find? (fun T => !((termIsDead ρ T))) with
              | none => rfl
              | some T =>
                  have hT0 : T = [] := List.eq_nil_of_length_eq_zero
                    (Nat.eq_zero_of_le_zero (hFw T (List.mem_of_find?_eq_some hf)))
                  simp [hT0, termLiveVars, DTree.depth]
        omega
      rw [hempty, Finset.sum_empty]
      positivity
    · -- Main case: `1 ≤ t` and `1 ≤ w`.
      let Bad := Finset.univ.filter (fun ρ : Restriction n => t ≤ (cdt F ρ).depth)
      have hw_pos : 0 < w := Nat.pos_of_ne_zero hw0
      let AuxType := Fin t → Fin w × Bool × Bool
      have hcard_aux : Fintype.card AuxType = (4 * w) ^ t := by
        simp [AuxType, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
        ring
      -- Extract the Razborov encoding `(S, σ, aux)` via `Classical.choose`.
      let hexOf : ∀ (ρ : Restriction n), ρ ∈ Bad →
          ∃ (S : Finset (Fin n)) (σ : Fin n → Bool) (aux : List (Fin w × Bool × Bool)),
            S.card = t ∧ (∀ v ∈ S, ρ v = none) ∧ aux.length = t ∧
            decodeLoop F (patchRestrict ρ S σ) none aux = some S :=
        fun ρ hρ => buildCDT_bad_encode F hFw (numFree ρ) ρ t (Nat.le_refl _)
          ((Finset.mem_filter.mp hρ).2)
      let Sof : ∀ (ρ : Restriction n), ρ ∈ Bad → Finset (Fin n) :=
        fun ρ hρ => Classical.choose (hexOf ρ hρ)
      let σof : ∀ (ρ : Restriction n), ρ ∈ Bad → (Fin n → Bool) :=
        fun ρ hρ => Classical.choose (Classical.choose_spec (hexOf ρ hρ))
      let auxOf : ∀ (ρ : Restriction n), ρ ∈ Bad → List (Fin w × Bool × Bool) :=
        fun ρ hρ => Classical.choose (Classical.choose_spec (Classical.choose_spec (hexOf ρ hρ)))
      have hspec : ∀ (ρ : Restriction n) (hρ : ρ ∈ Bad),
          (Sof ρ hρ).card = t ∧ (∀ v ∈ Sof ρ hρ, ρ v = none) ∧ (auxOf ρ hρ).length = t ∧
          decodeLoop F (patchRestrict ρ (Sof ρ hρ) (σof ρ hρ)) none (auxOf ρ hρ) =
            some (Sof ρ hρ) :=
        fun ρ hρ => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hexOf ρ hρ)))
      let enc : (ρ : Restriction n) → ρ ∈ Bad → Restriction n × AuxType :=
        fun ρ hρ =>
          (patchRestrict ρ (Sof ρ hρ) (σof ρ hρ),
            fun k : Fin t => (auxOf ρ hρ)[k.val]'(by have := (hspec ρ hρ).2.2.1; omega))
      -- Injectivity of `enc` via `decodeLoop`.
      have henc_inj : ∀ ρ₁ (h₁ : ρ₁ ∈ Bad) ρ₂ (h₂ : ρ₂ ∈ Bad),
          enc ρ₁ h₁ = enc ρ₂ h₂ → ρ₁ = ρ₂ := by
        intro ρ₁ h₁ ρ₂ h₂ heq
        have hs₁ := hspec ρ₁ h₁
        have hs₂ := hspec ρ₂ h₂
        have hρ'_eq : patchRestrict ρ₁ (Sof ρ₁ h₁) (σof ρ₁ h₁) =
            patchRestrict ρ₂ (Sof ρ₂ h₂) (σof ρ₂ h₂) := congrArg Prod.fst heq
        have haux_fn := congrArg Prod.snd heq
        have haux_eq : auxOf ρ₁ h₁ = auxOf ρ₂ h₂ := by
          apply List.ext_getElem (by omega)
          intro k hk₁ hk₂
          exact congrFun haux_fn ⟨k, by omega⟩
        have hS_eq : Sof ρ₁ h₁ = Sof ρ₂ h₂ := by
          have h1 := hs₁.2.2.2
          have h2 := hs₂.2.2.2
          rw [hρ'_eq, haux_eq] at h1
          rw [h1] at h2
          exact Option.some.inj h2
        funext v
        by_cases hv : v ∈ Sof ρ₁ h₁
        · rw [hs₁.2.1 v hv, hs₂.2.1 v (hS_eq ▸ hv)]
        · have hv₂ : v ∉ Sof ρ₂ h₂ := hS_eq ▸ hv
          have h := congrFun hρ'_eq v
          simpa [patchRestrict, hv, hv₂] using h
      -- Weight ratio for each `ρ ∈ Bad`.
      have hratio : ∀ ρ (hρ : ρ ∈ Bad),
          ((1 - p) / 2) ^ t * restrictPMF p ρ = p ^ t * restrictPMF p (enc ρ hρ).1 := by
        intro ρ hρ
        have hs := hspec ρ hρ
        have hr := restrictPMF_patch_ratio p ρ (Sof ρ hρ) (σof ρ hρ) hs.2.1
        rwa [hs.1] at hr
      -- Sum over `Bad` and map injectively into `Restriction n × AuxType`.
      have hsum_scaled :
          ((1 - p) / 2) ^ t * ∑ ρ ∈ Bad, restrictPMF p ρ ≤
            p ^ t * (4 * (w : ℝ)) ^ t := by
        rw [Finset.mul_sum]
        have hrew :
            ∑ ρ ∈ Bad, ((1 - p) / 2) ^ t * restrictPMF p ρ =
              ∑ ρ ∈ Bad.attach, p ^ t * restrictPMF p (enc ρ.1 ρ.2).1 := by
          rw [← Finset.sum_attach Bad]
          apply Finset.sum_congr rfl
          intro ⟨ρ, hρ⟩ _
          exact hratio ρ hρ
        rw [hrew, ← Finset.mul_sum]
        have hle_img :
            ∑ ρ ∈ Bad.attach, restrictPMF p (enc ρ.1 ρ.2).1 ≤
              ∑ z : Restriction n × AuxType, restrictPMF p z.1 := by
          have hsum_img :
              ∑ ρ ∈ Bad.attach, restrictPMF p (enc ρ.1 ρ.2).1 =
                ∑ z ∈ Bad.attach.image (fun x => enc x.1 x.2), restrictPMF p z.1 := by
            symm
            refine Finset.sum_image (fun x₁ _ x₂ _ h => ?_)
            exact Subtype.ext (henc_inj x₁.1 x₁.2 x₂.1 x₂.2 h)
          rw [hsum_img]
          exact Finset.sum_le_univ_sum_of_nonneg (fun z => restrictPMF_nonneg hp0 (by linarith) z.1)
        have htot :
            ∑ z : Restriction n × AuxType, restrictPMF p z.1 = (4 * (w : ℝ)) ^ t := by
          rw [Fintype.sum_prod_type]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_aux]
          rw [← Finset.mul_sum, restrictPMF_sum_eq_one, mul_one]
          push_cast; rfl
        rw [htot] at hle_img
        exact mul_le_mul_of_nonneg_left hle_img (by positivity)
      -- Divide by `((1 - p) / 2)^t ≥ (1 / 4)^t`.
      have hden_ge : ((1 / 4 : ℝ) ^ t) ≤ ((1 - p) / 2) ^ t :=
        pow_le_pow_left₀ (by norm_num) (by linarith) t
      have hsum_nn : 0 ≤ ∑ ρ ∈ Bad, restrictPMF p ρ :=
        Finset.sum_nonneg (fun ρ _ => restrictPMF_nonneg hp0 (by linarith) ρ)
      have hstep :
          (1 / 4 : ℝ) ^ t * ∑ ρ ∈ Bad, restrictPMF p ρ ≤ p ^ t * (4 * (w : ℝ)) ^ t :=
        (mul_le_mul_of_nonneg_right hden_ge hsum_nn).trans hsum_scaled
      have hpos4 : (0 : ℝ) < (1 / 4 : ℝ) ^ t := by positivity
      calc
        ∑ ρ ∈ Bad, restrictPMF p ρ
            = (4 : ℝ) ^ t * ((1 / 4 : ℝ) ^ t * ∑ ρ ∈ Bad, restrictPMF p ρ) := by
                rw [← mul_assoc, ← mul_pow]; norm_num
        _ ≤ (4 : ℝ) ^ t * (p ^ t * (4 * (w : ℝ)) ^ t) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = (16 * (w : ℝ) * p) ^ t := by
              rw [← mul_pow, ← mul_pow]; ring_nf

/-! ## Section 6: Decision-Tree to Width-`t` DNF and CNF Conversions -/

/-- Convert a decision tree `t` into a DNF of width at most `t.depth` computing `t.eval`. -/
def dtreeToDNF {n : ℕ} : DTree n → DNF n
  | .leaf false => []
  | .leaf true => [[]]
  | .branch v lo hi =>
      ((dtreeToDNF lo).map (fun T => Lit.mk v false :: T)) ++
        ((dtreeToDNF hi).map (fun T => Lit.mk v true :: T))

/-- `dtreeToDNF` preserves evaluation semantics. -/
theorem eval_dtreeToDNF {n : ℕ} : ∀ (t : DTree n) (x : Fin n → Bool),
    (dtreeToDNF t).eval x = t.eval x
  | .leaf false, _ => rfl
  | .leaf true, _ => rfl
  | .branch v lo hi, x => by
      simp only [dtreeToDNF, DNF.eval, List.any_append, List.any_map, DTree.eval]
      have hmap : ∀ (F : DNF n) (l : Lit n),
          F.any (fun T => Term.eval x (l :: T)) = (l.eval x && F.eval x) := by
        intro F l
        induction F with
        | nil => simp [DNF.eval]
        | cons T Ts ih =>
            simp only [List.any_cons, Term.eval, List.all_cons, DNF.eval] at ih ⊢
            rw [ih]
            cases l.eval x <;> simp
      change ((dtreeToDNF lo).any (fun T => Term.eval x (Lit.mk v false :: T)) ||
          (dtreeToDNF hi).any (fun T => Term.eval x (Lit.mk v true :: T))) =
          if x v then hi.eval x else lo.eval x
      rw [hmap (dtreeToDNF lo) ⟨v, false⟩, hmap (dtreeToDNF hi) ⟨v, true⟩,
        eval_dtreeToDNF lo x, eval_dtreeToDNF hi x]
      cases hx : x v <;> simp [Lit.eval, hx]

/-- `dtreeToDNF` has literal width at most `t.depth`. -/
theorem dtreeToDNF_hasWidth {n : ℕ} : ∀ (t : DTree n), (dtreeToDNF t).hasWidth t.depth
  | .leaf false => fun _ h => by cases h
  | .leaf true => fun T h => by
      simp only [dtreeToDNF, List.mem_singleton] at h
      subst h; simp [DTree.depth]
  | .branch v lo hi => fun T h => by
      simp only [dtreeToDNF, List.mem_append, List.mem_map] at h
      rcases h with ⟨T', hT', rfl⟩ | ⟨T', hT', rfl⟩
      · have := dtreeToDNF_hasWidth lo T' hT'
        simp only [List.length_cons, DTree.depth]
        omega
      · have := dtreeToDNF_hasWidth hi T' hT'
        simp only [List.length_cons, DTree.depth]
        omega

/-- Convert a decision tree `t` into a CNF of width at most `t.depth` computing `t.eval`. -/
def dtreeToCNF {n : ℕ} (t : DTree n) : CNF n :=
  (dtreeToDNF t.neg).negToCNF

/-- `dtreeToCNF` preserves evaluation semantics. -/
theorem eval_dtreeToCNF {n : ℕ} (t : DTree n) (x : Fin n → Bool) :
    (dtreeToCNF t).eval x = t.eval x := by
  unfold dtreeToCNF
  rw [DNF.eval_negToCNF, eval_dtreeToDNF, DTree.eval_neg, Bool.not_not]

/-- `dtreeToCNF` has literal width at most `t.depth`. -/
theorem dtreeToCNF_hasWidth {n : ℕ} (t : DTree n) : (dtreeToCNF t).hasWidth t.depth := by
  intro C hC
  obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hC
  have hw := dtreeToDNF_hasWidth t.neg T hT
  rw [List.length_map, DTree.depth_neg] at *
  exact hw



/-! ## Section 7: `TopAC0` Depth-Reduction and Self-Bootstrapping Supremum Bound -/

/-- A depth-2 leaf formula: either a DNF or a CNF. -/
inductive WidthBase (n : ℕ) : Type
  | dnf (F : DNF n) : WidthBase n
  | cnf (F : CNF n) : WidthBase n

/-- Evaluate a `WidthBase n` on assignment `x`. -/
def WidthBase.eval {n : ℕ} : WidthBase n → (Fin n → Bool) → Bool
  | .dnf F, x => F.eval x
  | .cnf F, x => F.eval x

/-- Width predicate for `WidthBase n`. -/
def WidthBase.hasWidth {n : ℕ} (w : ℕ) : WidthBase n → Prop
  | .dnf F => F.hasWidth w
  | .cnf F => F.hasWidth w

/-- Restrict a single term `T` by `ρ`: drops satisfied literals and returns `none` if falsified. -/
def termRestrict {n : ℕ} (ρ : Restriction n) (T : Term n) : Option (Term n) :=
  if T.any (litIsFalsified ρ) then none
  else some (T.filter (fun l => (ρ l.var).isNone))

/-- Restrict a DNF `F` by `ρ`, never increasing literal width. -/
def dnfRestrict {n : ℕ} (ρ : Restriction n) (F : DNF n) : DNF n :=
  F.filterMap (termRestrict ρ)

/-- Restrict a CNF `F` by `ρ` via De Morgan duality, never increasing literal width. -/
def cnfRestrict {n : ℕ} (ρ : Restriction n) (F : CNF n) : CNF n :=
  (dnfRestrict ρ F.negToDNF).negToCNF

/-- Restrict a `WidthBase n` by `ρ`. -/
def WidthBase.restrict {n : ℕ} (ρ : Restriction n) : WidthBase n → WidthBase n
  | .dnf F => .dnf (dnfRestrict ρ F)
  | .cnf F => .cnf (cnfRestrict ρ F)

/-- Semantics of `termRestrict`. -/
theorem term_eval_restrict {n : ℕ} (ρ : Restriction n) (T : Term n) (y : Fin n → Bool) :
    (match termRestrict ρ T with | none => false | some T' => T'.eval y) =
      T.eval (completeAssign ρ y) := by
  unfold termRestrict
  split_ifs with hf
  · obtain ⟨l, hlT, hlf⟩ := List.any_eq_true.mp hf
    symm; unfold Term.eval
    apply List.all_eq_false.mpr
    refine ⟨l, hlT, ?_⟩
    unfold litIsFalsified at hlf
    cases hρ : ρ l.var with
    | none => simp [hρ] at hlf
    | some b =>
        simp only [hρ] at hlf
        cases b <;> cases hp : l.pos <;> simp_all [Lit.eval, completeAssign]
  · have hnf : ∀ l ∈ T, litIsFalsified ρ l = false := fun l hl =>
      Bool.eq_false_iff.mpr (List.any_eq_false.mp (Bool.eq_false_iff.mpr hf) l hl)
    have hgen : ∀ (L : Term n), (∀ l ∈ L, litIsFalsified ρ l = false) →
        Term.eval y (L.filter (fun l => (ρ l.var).isNone)) =
          Term.eval (completeAssign ρ y) L := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons l ls ih =>
          intro hL
          simp only [List.filter_cons, Term.eval, List.all_cons]
          have hl := hL l List.mem_cons_self
          have hih := ih (fun l' hl' => hL l' (List.mem_cons_of_mem l hl'))
          unfold Term.eval at hih
          cases hρ : ρ l.var with
          | none =>
              simp only [Option.isNone_none, ↓reduceIte, List.all_cons]
              rw [hih]
              congr 1; simp [Lit.eval, completeAssign, hρ]
          | some b =>
              simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
              rw [hih]
              unfold litIsFalsified at hl
              simp only [hρ] at hl
              have hlit : Lit.eval (completeAssign ρ y) l = true := by
                cases b <;> cases hp : l.pos <;> simp_all [Lit.eval, completeAssign]
              simp [hlit]
    exact hgen T hnf

/-- Semantics of `dnfRestrict`. -/
theorem dnf_eval_restrict {n : ℕ} (ρ : Restriction n) (F : DNF n) (y : Fin n → Bool) :
    (dnfRestrict ρ F).eval y = F.eval (completeAssign ρ y) := by
  induction F with
  | nil => rfl
  | cons T Ts ih =>
      simp only [dnfRestrict, List.filterMap_cons, DNF.eval, List.any_cons] at ih ⊢
      have hT := term_eval_restrict ρ T y
      cases h : termRestrict ρ T with
      | none =>
          rw [h] at hT
          simp only [← hT, Bool.false_or]
          exact ih
      | some T' =>
          rw [h] at hT
          simp only [List.any_cons, hT, ih]

/-- `dnfRestrict` preserves literal width. -/
theorem dnf_restrict_hasWidth {n w : ℕ} (ρ : Restriction n) {F : DNF n} (hw : F.hasWidth w) :
    (dnfRestrict ρ F).hasWidth w := by
  intro T' hT'
  obtain ⟨T, hTF, hres⟩ := List.mem_filterMap.mp hT'
  unfold termRestrict at hres
  cases hf : T.any (litIsFalsified ρ) <;> simp [hf] at hres
  rw [← hres]
  exact (List.length_filter_le _ T).trans (hw T hTF)

/-- Semantics of `cnfRestrict`. -/
theorem cnf_eval_restrict {n : ℕ} (ρ : Restriction n) (F : CNF n) (y : Fin n → Bool) :
    (cnfRestrict ρ F).eval y = F.eval (completeAssign ρ y) := by
  unfold cnfRestrict
  rw [DNF.eval_negToCNF, dnf_eval_restrict, CNF.eval_negToDNF, Bool.not_not]

/-- `cnfRestrict` preserves literal width. -/
theorem cnf_restrict_hasWidth {n w : ℕ} (ρ : Restriction n) {F : CNF n} (hw : F.hasWidth w) :
    (cnfRestrict ρ F).hasWidth w := by
  have hw_dnf : F.negToDNF.hasWidth w := by
    intro T hT
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hT
    rw [List.length_map]
    exact hw C hC
  have hw_res := dnf_restrict_hasWidth ρ hw_dnf
  intro C hC
  obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hC
  rw [List.length_map]
  exact hw_res T hT

/-- Semantics of `WidthBase.restrict`. -/
theorem WidthBase.eval_restrict {n : ℕ} (ρ : Restriction n) (b : WidthBase n) (y : Fin n → Bool) :
    (b.restrict ρ).eval y = b.eval (completeAssign ρ y) := by
  cases b with
  | dnf F => exact dnf_eval_restrict ρ F y
  | cnf F => exact cnf_eval_restrict ρ F y

/-- `WidthBase.restrict` preserves width. -/
theorem WidthBase.restrict_hasWidth {n w : ℕ} (ρ : Restriction n) {b : WidthBase n}
    (hw : b.hasWidth w) : (b.restrict ρ).hasWidth w := by
  cases b with
  | dnf F => exact dnf_restrict_hasWidth ρ hw
  | cnf F => exact cnf_restrict_hasWidth ρ hw

/-- Canonical decision tree for a `WidthBase n` under `ρ`. -/
def WidthBase.cdt {n : ℕ} (b : WidthBase n) (ρ : Restriction n) : DTree n :=
  match b with
  | .dnf F => Boppana97DNFInfluenceBoundCore.cdt F ρ
  | .cnf F => (Boppana97DNFInfluenceBoundCore.cdt F.negToDNF ρ).neg

/-- Soundness of `WidthBase.cdt`. -/
theorem WidthBase.eval_cdt {n : ℕ} (b : WidthBase n) (ρ : Restriction n) (y : Fin n → Bool) :
    (b.cdt ρ).eval y = b.eval (completeAssign ρ y) := by
  cases b with
  | dnf F => exact cdt_eval F ρ y
  | cnf F =>
      simp only [WidthBase.cdt, DTree.eval_neg, cdt_eval, CNF.eval_negToDNF, Bool.not_not,
        WidthBase.eval]

/-- Switching lemma for any `WidthBase n` of width `≤ w` under `R_p`. -/
theorem widthBase_switching_rp {n w t : ℕ} (b : WidthBase n) (hw : b.hasWidth w)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => t ≤ (b.cdt ρ).depth),
        restrictPMF p ρ ≤ (16 * (w : ℝ) * p) ^ t := by
  cases b with
  | dnf F => exact hastad_switching_lemma_rp F hw hp0 hp1
  | cnf F =>
      have hw' : F.negToDNF.hasWidth w := by
        intro T hT
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hT
        rw [List.length_map]
        exact hw C hC
      have h := hastad_switching_lemma_rp (t := t) F.negToDNF hw' hp0 hp1
      simpa only [WidthBase.cdt, DTree.depth_neg] using h

/-- A gate in a top-DAG over width-`w` depth-2 leaves. -/
inductive TopGate (n : ℕ) : Type
  | base (b : WidthBase n) : TopGate n
  | andGate (cs : List ℕ) : TopGate n
  | orGate (cs : List ℕ) : TopGate n

/-- A top-DAG `TopAC0 n` over depth-2 width-`w` leaves. A circuit of `topDepth = k` represents a
depth-`(k + 2)` `AC⁰` circuit with bottom fan-in `≤ w`. -/
structure TopAC0 (n : ℕ) : Type where
  -- Topologically ordered gate list.
  gates : List (TopGate n)
  -- Index of the output gate.
  output : ℕ

/-- Evaluate one `TopGate` given already-computed wire values `prev`. -/
def TopGate.eval {n : ℕ} (x : Fin n → Bool) (prev : List Bool) : TopGate n → Bool
  | .base b => b.eval x
  | .andGate cs => cs.all (fun i => prev.getD i false)
  | .orGate cs => cs.any (fun i => prev.getD i false)

/-- Evaluate a list of `TopGate`s sequentially. -/
def topEvalGates {n : ℕ} (x : Fin n → Bool) (gs : List (TopGate n)) (prev : List Bool) :
    List Bool :=
  gs.foldl (fun acc g => acc ++ [g.eval x acc]) prev

/-- Evaluate a `TopAC0 n` circuit on assignment `x`. -/
def TopAC0.eval {n : ℕ} (C : TopAC0 n) (x : Fin n → Bool) : Bool :=
  (topEvalGates x C.gates []).getD C.output false

/-- Acyclicity check for a single `TopGate` at position `pos`. -/
def TopGate.valid {n : ℕ} (pos : ℕ) : TopGate n → Bool
  | .base _ => true
  | .andGate cs | .orGate cs => cs.all (fun i => decide (i < pos))

/-- Well-formedness of a `TopAC0 n`: valid output index and every gate only references earlier gates. -/
def TopAC0.WellFormed {n : ℕ} (C : TopAC0 n) : Prop :=
  C.output < C.gates.length ∧
    ∀ i : Fin C.gates.length, (C.gates[i.val]).valid i.val = true

/-- Depth of a single `TopGate` given prior gate depths `ds` (`base` has depth `0`). -/
def topGateDepth {n : ℕ} (ds : List ℕ) : TopGate n → ℕ
  | .base _ => 0
  | .andGate cs | .orGate cs => 1 + cs.foldl (fun acc i => max acc (ds.getD i 0)) 0

/-- Per-gate top-depth list of `gs`. -/
def topDepths {n : ℕ} (gs : List (TopGate n)) : List ℕ :=
  gs.foldl (fun ds g => ds ++ [topGateDepth ds g]) []

/-- Overall top-depth of a `TopAC0 n`. -/
def TopAC0.topDepth {n : ℕ} (C : TopAC0 n) : ℕ :=
  (topDepths C.gates).foldl max 0

/-- Every `.base b` gate in `C` has width at most `w`. -/
def TopAC0.baseWidthLe {n : ℕ} (C : TopAC0 n) (w : ℕ) : Prop :=
  ∀ g ∈ C.gates, match g with
    | .base b => b.hasWidth w
    | _ => True

/-- Length of `topEvalGates` equals `prev.length + gs.length`. -/
theorem topEvalGates_length {n : ℕ} (x : Fin n → Bool) (gs : List (TopGate n))
    (prev : List Bool) : (topEvalGates x gs prev).length = prev.length + gs.length := by
  induction gs generalizing prev with
  | nil => simp [topEvalGates]
  | cons g gs ih =>
      simp only [topEvalGates, List.foldl_cons] at ih ⊢
      rw [ih]; simp; omega

/-- Helper: `topEvalGates` extends `prev` without changing earlier entries. -/
theorem topEvalGates_getD_prev {n : ℕ} (x : Fin n → Bool) (gs : List (TopGate n))
    (prev : List Bool) {i : ℕ} (hi : i < prev.length) :
    (topEvalGates x gs prev).getD i false = prev.getD i false := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      simp only [topEvalGates, List.foldl_cons] at ih ⊢
      have h1 : i < (prev ++ [g.eval x prev]).length := by simp; omega
      rw [ih (prev ++ [g.eval x prev]) h1]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Helper: `topDepths` has length `gs.length`, and entries are preserved by appending gates. -/
theorem topDepths_foldl_length {n : ℕ} (gs : List (TopGate n)) (ds : List ℕ) :
    (gs.foldl (fun acc g => acc ++ [topGateDepth acc g]) ds).length = ds.length + gs.length := by
  induction gs generalizing ds with
  | nil => simp
  | cons g gs ih =>
      simp only [List.foldl_cons]
      rw [ih]; simp; omega

/-- Length of `topDepths gs` equals `gs.length`. -/
theorem topDepths_length {n : ℕ} (gs : List (TopGate n)) :
    (topDepths gs).length = gs.length := by
  unfold topDepths
  simpa using topDepths_foldl_length gs []

/-- Helper: `topDepths` prefix stability. -/
theorem topDepths_foldl_getD_prev {n : ℕ} (gs : List (TopGate n)) (ds : List ℕ)
    {i : ℕ} (hi : i < ds.length) :
    (gs.foldl (fun acc g => acc ++ [topGateDepth acc g]) ds).getD i 0 = ds.getD i 0 := by
  induction gs generalizing ds with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.foldl_cons]
      have h1 : i < (ds ++ [topGateDepth ds g]).length := by simp; omega
      rw [ih (ds ++ [topGateDepth ds g]) h1]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Helper: `foldl (fun acc i => max acc (f i)) a cs ≤ k` iff `a ≤ k` and `∀ i ∈ cs, f i ≤ k`. -/
theorem foldl_max_map_le_iff {α : Type} (f : α → ℕ) (cs : List α) (a k : ℕ) :
    cs.foldl (fun acc i => max acc (f i)) a ≤ k ↔ a ≤ k ∧ ∀ i ∈ cs, f i ≤ k := by
  induction cs generalizing a with
  | nil => simp
  | cons c cs ih =>
      simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      rw [ih, Nat.max_le, and_assoc]

/-- Helper: foldl `max` upper bound characterization. -/
theorem list_foldl_max_le_iff (l : List ℕ) (a k : ℕ) :
    l.foldl max a ≤ k ↔ a ≤ k ∧ ∀ x ∈ l, x ≤ k :=
  foldl_max_map_le_iff id l a k

/-- Helper: `List.all` congruence for two predicates agreeing on all elements of a list. -/
theorem list_all_congr_pred {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.all_cons, h a List.mem_cons_self,
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- Helper: `List.any` congruence for two predicates agreeing on all elements of a list. -/
theorem list_any_congr_pred {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.any_cons, h a List.mem_cons_self,
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- Helper: union bound for two finsets under a nonnegative real function. -/
theorem sum_union_le_add {α : Type} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + (∑ x ∈ t, f x) := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

/-- Helper: union bound over a finite `biUnion` for any nonnegative real function. -/
theorem sum_biUnion_le_sum {ι α : Type} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi]
      exact (sum_union_le_add hf).trans (add_le_add_right ih _)

/-- Restrict a `TopAC0 n` by `ρ` by restricting every `.base` leaf. -/
def TopAC0.restrict {n : ℕ} (ρ : Restriction n) (C : TopAC0 n) : TopAC0 n where
  gates := C.gates.map (fun g => match g with
    | .base b => .base (b.restrict ρ)
    | .andGate cs => .andGate cs
    | .orGate cs => .orGate cs)
  output := C.output

/-- `TopAC0.restrict` preserves gate count. -/
@[simp]
theorem TopAC0.gates_length_restrict {n : ℕ} (ρ : Restriction n) (C : TopAC0 n) :
    (C.restrict ρ).gates.length = C.gates.length := by
  simp [TopAC0.restrict]

/-- `TopAC0.restrict` preserves well-formedness. -/
theorem TopAC0.wellFormed_restrict {n : ℕ} (ρ : Restriction n) {C : TopAC0 n}
    (hwf : C.WellFormed) : (C.restrict ρ).WellFormed := by
  refine ⟨by simp [TopAC0.restrict, hwf.1], fun i => ?_⟩
  have hi : i.val < C.gates.length := by simpa using i.isLt
  have h := hwf.2 ⟨i.val, hi⟩
  simp only [TopAC0.restrict, List.getElem_map]
  cases hg : C.gates[i.val] <;> simp [hg, TopGate.valid] at h ⊢ <;> exact h

/-- `TopAC0.restrict` preserves `baseWidthLe w`. -/
theorem TopAC0.baseWidthLe_restrict {n w : ℕ} (ρ : Restriction n) {C : TopAC0 n}
    (hw : C.baseWidthLe w) : (C.restrict ρ).baseWidthLe w := by
  intro g hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
  have h := hw g₀ hg₀
  cases g₀ with
  | base b => exact WidthBase.restrict_hasWidth ρ h
  | andGate _ | orGate _ => trivial

/-- `TopAC0.restrict` preserves `topDepth`. -/
theorem TopAC0.topDepth_restrict {n : ℕ} (ρ : Restriction n) (C : TopAC0 n) :
    (C.restrict ρ).topDepth = C.topDepth := by
  unfold TopAC0.topDepth topDepths TopAC0.restrict
  have hgen : ∀ (gs : List (TopGate n)) (ds : List ℕ),
      (gs.map (fun g => match g with
        | .base b => .base (b.restrict ρ)
        | .andGate cs => .andGate cs
        | .orGate cs => .orGate cs)).foldl (fun acc g => acc ++ [topGateDepth acc g]) ds =
      gs.foldl (fun acc g => acc ++ [topGateDepth acc g]) ds := by
    intro gs
    induction gs with
    | nil => intro ds; rfl
    | cons g gs ih =>
        intro ds
        simp only [List.map_cons, List.foldl_cons]
        have hd : topGateDepth ds (match g with
            | .base b => .base (b.restrict ρ)
            | .andGate cs => .andGate cs
            | .orGate cs => .orGate cs) = topGateDepth ds g := by
          cases g <;> rfl
        rw [hd]
        exact ih _
  rw [hgen C.gates []]

/-- `TopAC0.restrict` computes `restrictBool C.eval ρ`. -/
theorem TopAC0.eval_restrict {n : ℕ} (ρ : Restriction n) (C : TopAC0 n) (y : Fin n → Bool) :
    (C.restrict ρ).eval y = C.eval (completeAssign ρ y) := by
  unfold TopAC0.eval TopAC0.restrict
  have hgen : ∀ (gs : List (TopGate n)) (prev : List Bool),
      topEvalGates y (gs.map (fun g => match g with
        | .base b => .base (b.restrict ρ)
        | .andGate cs => .andGate cs
        | .orGate cs => .orGate cs)) prev =
      topEvalGates (completeAssign ρ y) gs prev := by
    intro gs
    induction gs with
    | nil => intro prev; rfl
    | cons g gs ih =>
        intro prev
        simp only [List.map_cons, topEvalGates, List.foldl_cons] at ih ⊢
        have hg : (match g with
            | .base b => TopGate.base (b.restrict ρ)
            | .andGate cs => .andGate cs
            | .orGate cs => .orGate cs).eval y prev = g.eval (completeAssign ρ y) prev := by
          cases g with
          | base b => exact WidthBase.eval_restrict ρ b y
          | andGate _ | orGate _ => rfl
        rw [hg]
        exact ih _
  rw [hgen C.gates []]

/-- Boolean check for whether restriction `ρ` is good for a single `TopGate` at width `w`. -/
def TopGate.isGood {n : ℕ} (w : ℕ) (ρ : Restriction n) : TopGate n → Bool
  | .base b => decide ((b.cdt ρ).depth ≤ w)
  | .andGate _ | .orGate _ => true

/-- A restriction `ρ` is good for `TopAC0` circuit `C` at width `w` if every `.base b` gate in `C`
switches under `ρ` to a canonical decision tree of depth `≤ w`. -/
def TopAC0.IsGoodRestrict {n : ℕ} (C : TopAC0 n) (w : ℕ) (ρ : Restriction n) : Prop :=
  C.gates.all (TopGate.isGood w ρ) = true

/-- Decidability of `TopAC0.IsGoodRestrict`. -/
instance {n : ℕ} (C : TopAC0 n) (w : ℕ) (ρ : Restriction n) :
    Decidable (C.IsGoodRestrict w ρ) := by
  unfold TopAC0.IsGoodRestrict
  infer_instance

/-- Unpack `TopAC0.IsGoodRestrict` on a `.base b` gate in `C.gates`. -/
private theorem TopAC0.IsGoodRestrict.base_le {n w : ℕ} {C : TopAC0 n} {ρ : Restriction n}
    (h : C.IsGoodRestrict w ρ) {b : WidthBase n} (hb : TopGate.base b ∈ C.gates) :
    (b.cdt ρ).depth ≤ w := by
  have h1 := List.all_eq_true.mp h (.base b) hb
  exact of_decide_eq_true h1

/-- Collapse a `TopAC0 n` under a good restriction `ρ`: every height-1 gate (whose children are all
`.base` gates) merges its switched decision trees into a single width-`w` `.base` gate, decreasing
`topDepth` by `1` while keeping the exact same number of gates. -/
def TopAC0.collapse {n : ℕ} (C : TopAC0 n) (ρ : Restriction n) : TopAC0 n :=
  let ds := topDepths C.gates
  let treeAt : ℕ → DTree n := fun i =>
    match C.gates[i]? with
    | some (.base b) => b.cdt ρ
    | _ => .leaf false
  let newGates := (C.gates.zipIdx).map fun ⟨g, idx⟩ =>
    match g with
    | .base b => .base (.dnf (dtreeToDNF (b.cdt ρ)))
    | .andGate cs =>
        if ds.getD idx 0 ≤ 1 then
          .base (.cnf (cs.flatMap (fun i => (dtreeToCNF (treeAt i)))))
        else .andGate cs
    | .orGate cs =>
        if ds.getD idx 0 ≤ 1 then
          .base (.dnf (cs.flatMap (fun i => (dtreeToDNF (treeAt i)))))
        else .orGate cs
  { gates := newGates, output := C.output }

/-- Helper: characterize the `k`-th entry of `topDepths gs`. -/
theorem topDepths_getD_eq {n : ℕ} (gs : List (TopGate n)) {k : ℕ} (hk : k < gs.length) :
    (topDepths gs).getD k 0 = topGateDepth (topDepths (gs.take k)) (gs[k]'hk) := by
  have htake : gs = gs.take k ++ [gs[k]'hk] ++ gs.drop (k + 1) := by
    rw [List.append_assoc]
    have h1 : gs.take (k + 1) = gs.take k ++ [gs[k]'hk] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk]; simp
    rw [← List.append_assoc, ← h1, List.take_append_drop]
  have hlen : (topDepths (gs.take k)).length = k := by
    rw [topDepths_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]
  have hlt : k < (topDepths (gs.take k) ++
      [topGateDepth (topDepths (gs.take k)) (gs[k]'hk)]).length := by
    rw [List.length_append, List.length_singleton, hlen]; omega
  calc
    (topDepths gs).getD k 0
        = (topDepths (gs.take k ++ [gs[k]'hk] ++ gs.drop (k + 1))).getD k 0 := by rw [← htake]
    _ = ((gs.drop (k + 1)).foldl (fun acc g => acc ++ [topGateDepth acc g])
          (topDepths (gs.take k) ++ [topGateDepth (topDepths (gs.take k)) (gs[k]'hk)])).getD k 0 := by
          unfold topDepths
          rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    _ = (topDepths (gs.take k) ++ [topGateDepth (topDepths (gs.take k)) (gs[k]'hk)]).getD k 0 :=
          topDepths_foldl_getD_prev (gs.drop (k + 1)) _ hlt
    _ = topGateDepth (topDepths (gs.take k)) (gs[k]'hk) := by
          simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]

/-- Helper: every gate `k` with `topDepths gs [k] = 0` is a `.base` gate. -/
private theorem topGate_eq_base_of_depth_zero {n : ℕ} (gs : List (TopGate n)) {k : ℕ}
    (hk : k < gs.length) (hd0 : (topDepths gs).getD k 0 = 0) :
    ∃ b : WidthBase n, gs[k]'hk = .base b := by
  rw [topDepths_getD_eq gs hk] at hd0
  cases hg : gs[k]'hk with
  | base b => exact ⟨b, rfl⟩
  | andGate cs => simp [hg, topGateDepth] at hd0
  | orGate cs => simp [hg, topGateDepth] at hd0

/-- Helper: evaluate wire `k` of `topEvalGates x gs []`. -/
theorem topEvalGates_getD_eq {n : ℕ} (x : Fin n → Bool) (gs : List (TopGate n))
    {k : ℕ} (hk : k < gs.length) :
    (topEvalGates x gs []).getD k false =
      (gs[k]'hk).eval x (topEvalGates x (gs.take k) []) := by
  have htake : gs = gs.take k ++ [gs[k]'hk] ++ gs.drop (k + 1) := by
    rw [List.append_assoc]
    have h1 : gs.take (k + 1) = gs.take k ++ [gs[k]'hk] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk]; simp
    rw [← List.append_assoc, ← h1, List.take_append_drop]
  have hlen : (topEvalGates x (gs.take k) []).length = k := by
    rw [topEvalGates_length, List.length_nil, zero_add, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hk)]
  have hlt : k < (topEvalGates x (gs.take k) [] ++
      [(gs[k]'hk).eval x (topEvalGates x (gs.take k) [])]).length := by
    rw [List.length_append, List.length_singleton, hlen]; omega
  calc
    (topEvalGates x gs []).getD k false
        = (topEvalGates x (gs.take k ++ [gs[k]'hk] ++ gs.drop (k + 1)) []).getD k false := by
            rw [← htake]
    _ = (topEvalGates x (gs.drop (k + 1))
          (topEvalGates x (gs.take k) [] ++
            [(gs[k]'hk).eval x (topEvalGates x (gs.take k) [])])).getD k false := by
          unfold topEvalGates
          rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    _ = (topEvalGates x (gs.take k) [] ++
          [(gs[k]'hk).eval x (topEvalGates x (gs.take k) [])]).getD k false :=
          topEvalGates_getD_prev x (gs.drop (k + 1)) _ hlt
    _ = (gs[k]'hk).eval x (topEvalGates x (gs.take k) []) := by
          simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]

/-- Helper: prefix wire agreement between `topEvalGates x (gs.take k) []` and `topEvalGates x gs []`. -/
theorem topEvalGates_take_getD {n : ℕ} (x : Fin n → Bool) (gs : List (TopGate n))
    {k i : ℕ} (hik : i < k) (hk : k ≤ gs.length) :
    (topEvalGates x (gs.take k) []).getD i false = (topEvalGates x gs []).getD i false := by
  have hsplit : gs = gs.take k ++ gs.drop k := (List.take_append_drop k gs).symm
  have hlen : (topEvalGates x (gs.take k) []).length = k := by
    rw [topEvalGates_length, List.length_nil, zero_add, List.length_take, Nat.min_eq_left hk]
  have hfold : topEvalGates x gs [] =
      topEvalGates x (gs.drop k) (topEvalGates x (gs.take k) []) := by
    conv_lhs => rw [hsplit]
    unfold topEvalGates; exact List.foldl_append
  rw [hfold]
  exact (topEvalGates_getD_prev x (gs.drop k) (topEvalGates x (gs.take k) [])
    (by omega)).symm

/-- Helper: prefix depth agreement between `topDepths (gs.take k)` and `topDepths gs`. -/
theorem topDepths_take_getD {n : ℕ} (gs : List (TopGate n))
    {k i : ℕ} (hik : i < k) (hk : k ≤ gs.length) :
    (topDepths (gs.take k)).getD i 0 = (topDepths gs).getD i 0 := by
  have hsplit : gs = gs.take k ++ gs.drop k := (List.take_append_drop k gs).symm
  have hlen : (topDepths (gs.take k)).length = k := by
    rw [topDepths_length, List.length_take, Nat.min_eq_left hk]
  have hfold : topDepths gs =
      (gs.drop k).foldl (fun acc g => acc ++ [topGateDepth acc g]) (topDepths (gs.take k)) := by
    conv_lhs => rw [hsplit]
    unfold topDepths; exact List.foldl_append
  rw [hfold]
  exact (topDepths_foldl_getD_prev (gs.drop k) (topDepths (gs.take k)) (by omega)).symm

/-- Collapse preserves gate count, well-formedness, width `≤ w`, evaluation under `ρ`, and drops
`topDepth` by `1` whenever `ρ` is good for `C` at width `w`. -/
theorem TopAC0.collapse_spec {n w : ℕ} (C : TopAC0 n) (ρ : Restriction n)
    (hwf : C.WellFormed) (hgood : C.IsGoodRestrict w ρ) :
    (C.collapse ρ).gates.length = C.gates.length ∧
    (C.collapse ρ).WellFormed ∧
    (C.collapse ρ).baseWidthLe w ∧
    (C.collapse ρ).topDepth ≤ C.topDepth - 1 ∧
    ∀ y : Fin n → Bool, (C.collapse ρ).eval y = C.eval (completeAssign ρ y) := by
  have hlen : (C.collapse ρ).gates.length = C.gates.length := by
    simp [TopAC0.collapse]
  have hget : ∀ k (hk : k < C.gates.length),
      (C.collapse ρ).gates[k]'(by omega) =
        match C.gates[k]'hk with
        | .base b => .base (.dnf (dtreeToDNF (b.cdt ρ)))
        | .andGate cs =>
            if (topDepths C.gates).getD k 0 ≤ 1 then
              .base (.cnf (cs.flatMap (fun i =>
                dtreeToCNF (match C.gates[i]? with | some (TopGate.base b) => b.cdt ρ | _ => .leaf false))))
            else .andGate cs
        | .orGate cs =>
            if (topDepths C.gates).getD k 0 ≤ 1 then
              .base (.dnf (cs.flatMap (fun i =>
                dtreeToDNF (match C.gates[i]? with | some (TopGate.base b) => b.cdt ρ | _ => .leaf false))))
            else .orGate cs := by
    intro k hk
    simp only [TopAC0.collapse, List.getElem_map, List.getElem_zipIdx, zero_add]
    rfl
  -- 1. Well-formedness.
  have hwf' : (C.collapse ρ).WellFormed := by
    refine ⟨by simp [TopAC0.collapse, hwf.1], fun ⟨k, hk⟩ => ?_⟩
    have hk₀ : k < C.gates.length := by omega
    rw [hget k hk₀]
    have hval := hwf.2 ⟨k, hk₀⟩
    cases hg : C.gates[k]'hk₀ with
    | base b => rfl
    | andGate cs =>
        split_ifs
        · rfl
        · simp [hg, TopGate.valid] at hval ⊢; exact hval
    | orGate cs =>
        split_ifs
        · rfl
        · simp [hg, TopGate.valid] at hval ⊢; exact hval
  -- 2. Base width `≤ w`.
  have hbw' : (C.collapse ρ).baseWidthLe w := by
    intro g hg
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hg
    have hk₀ : k < C.gates.length := by omega
    rw [hget k hk₀]
    cases hg₀ : C.gates[k]'hk₀ with
    | base b =>
        have hmem : TopGate.base b ∈ C.gates := hg₀ ▸ List.getElem_mem hk₀
        have hd_le : (b.cdt ρ).depth ≤ w := hgood.base_le hmem
        intro T hT
        exact (dtreeToDNF_hasWidth (b.cdt ρ) T hT).trans hd_le
    | andGate cs =>
        split_ifs
        · intro cl hcl
          obtain ⟨i, _, hcl_i⟩ := List.mem_flatMap.mp hcl
          cases hgi : C.gates[i]? with
          | none =>
              rw [hgi] at hcl_i
              exact (dtreeToCNF_hasWidth (.leaf false) cl hcl_i).trans (Nat.zero_le w)
          | some g' =>
              cases g' with
              | base b =>
                  rw [hgi] at hcl_i
                  have hmem : TopGate.base b ∈ C.gates := List.mem_of_getElem? hgi
                  have hd_le : (b.cdt ρ).depth ≤ w := hgood.base_le hmem
                  exact (dtreeToCNF_hasWidth (b.cdt ρ) cl hcl_i).trans hd_le
              | andGate _ | orGate _ =>
                  rw [hgi] at hcl_i
                  exact (dtreeToCNF_hasWidth (.leaf false) cl hcl_i).trans (Nat.zero_le w)
        · trivial
    | orGate cs =>
        split_ifs
        · intro T hT
          obtain ⟨i, _, hT_i⟩ := List.mem_flatMap.mp hT
          cases hgi : C.gates[i]? with
          | none =>
              rw [hgi] at hT_i
              exact (dtreeToDNF_hasWidth (.leaf false) T hT_i).trans (Nat.zero_le w)
          | some g' =>
              cases g' with
              | base b =>
                  rw [hgi] at hT_i
                  have hmem : TopGate.base b ∈ C.gates := List.mem_of_getElem? hgi
                  have hd_le : (b.cdt ρ).depth ≤ w := hgood.base_le hmem
                  exact (dtreeToDNF_hasWidth (b.cdt ρ) T hT_i).trans hd_le
              | andGate _ | orGate _ =>
                  rw [hgi] at hT_i
                  exact (dtreeToDNF_hasWidth (.leaf false) T hT_i).trans (Nat.zero_le w)
        · trivial
  -- 3. Per-gate depth drops by 1: `(topDepths (C.collapse ρ).gates).getD k 0 ≤ (topDepths C.gates).getD k 0 - 1`.
  have hdepth_wire : ∀ k (hk : k < C.gates.length),
      (topDepths (C.collapse ρ).gates).getD k 0 ≤ (topDepths C.gates).getD k 0 - 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        have hk' : k < (C.collapse ρ).gates.length := by omega
        rw [topDepths_getD_eq (C.collapse ρ).gates hk', hget k hk]
        have hval := hwf.2 ⟨k, hk⟩
        cases hg : C.gates[k]'hk with
        | base b => simp [topGateDepth]
        | andGate cs =>
            split_ifs with hd1
            · simp [topGateDepth]
            · simp only [topGateDepth]
              have hd_ge2 : 2 ≤ (topDepths C.gates).getD k 0 := by omega
              have hch_lt : ∀ i ∈ cs, i < k := by
                simp only [hg, TopGate.valid, List.all_eq_true, decide_eq_true_eq] at hval
                exact hval
              have hch_old : ∀ i ∈ cs, (topDepths C.gates).getD i 0 ≤
                  (topDepths C.gates).getD k 0 - 1 := by
                have hk_eq := topDepths_getD_eq C.gates hk
                rw [hg] at hk_eq
                simp only [topGateDepth] at hk_eq
                have hle : cs.foldl (fun acc i => max acc ((topDepths (C.gates.take k)).getD i 0)) 0 ≤
                    (topDepths C.gates).getD k 0 - 1 := by omega
                intro i hi
                have hi1 := (foldl_max_map_le_iff _ cs 0 _).mp hle |>.2 i hi
                rwa [topDepths_take_getD C.gates (hch_lt i hi) (Nat.le_of_lt hk)] at hi1
              have hfold :
                  cs.foldl (fun acc i =>
                    max acc ((topDepths ((C.collapse ρ).gates.take k)).getD i 0)) 0 ≤
                  (topDepths C.gates).getD k 0 - 2 := by
                rw [foldl_max_map_le_iff]
                refine ⟨Nat.zero_le _, fun i hi => ?_⟩
                have hik : i < k := hch_lt i hi
                rw [topDepths_take_getD (C.collapse ρ).gates hik (Nat.le_of_lt hk')]
                have hih := ih i hik (hik.trans hk)
                have hold := hch_old i hi
                omega
              omega
        | orGate cs =>
            split_ifs with hd1
            · simp [topGateDepth]
            · simp only [topGateDepth]
              have hd_ge2 : 2 ≤ (topDepths C.gates).getD k 0 := by omega
              have hch_lt : ∀ i ∈ cs, i < k := by
                simp only [hg, TopGate.valid, List.all_eq_true, decide_eq_true_eq] at hval
                exact hval
              have hch_old : ∀ i ∈ cs, (topDepths C.gates).getD i 0 ≤
                  (topDepths C.gates).getD k 0 - 1 := by
                have hk_eq := topDepths_getD_eq C.gates hk
                rw [hg] at hk_eq
                simp only [topGateDepth] at hk_eq
                have hle : cs.foldl (fun acc i => max acc ((topDepths (C.gates.take k)).getD i 0)) 0 ≤
                    (topDepths C.gates).getD k 0 - 1 := by omega
                intro i hi
                have hi1 := (foldl_max_map_le_iff _ cs 0 _).mp hle |>.2 i hi
                rwa [topDepths_take_getD C.gates (hch_lt i hi) (Nat.le_of_lt hk)] at hi1
              have hfold :
                  cs.foldl (fun acc i =>
                    max acc ((topDepths ((C.collapse ρ).gates.take k)).getD i 0)) 0 ≤
                  (topDepths C.gates).getD k 0 - 2 := by
                rw [foldl_max_map_le_iff]
                refine ⟨Nat.zero_le _, fun i hi => ?_⟩
                have hik : i < k := hch_lt i hi
                rw [topDepths_take_getD (C.collapse ρ).gates hik (Nat.le_of_lt hk')]
                have hih := ih i hik (hik.trans hk)
                have hold := hch_old i hi
                omega
              omega
  have htop_depth : (C.collapse ρ).topDepth ≤ C.topDepth - 1 := by
    unfold TopAC0.topDepth
    rw [list_foldl_max_le_iff]
    refine ⟨Nat.zero_le _, fun d hd => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
    have hk₀ : k < C.gates.length := by rw [topDepths_length] at hk; omega
    have hdk : (topDepths (C.collapse ρ).gates)[k]'hk =
        (topDepths (C.collapse ρ).gates).getD k 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rw [hdk]
    have h1 := hdepth_wire k hk₀
    have hk_old : k < (topDepths C.gates).length := by rw [topDepths_length]; exact hk₀
    have h2 : (topDepths C.gates).getD k 0 ≤ (topDepths C.gates).foldl max 0 := by
      have hmem : (topDepths C.gates)[k]'hk_old ∈ topDepths C.gates := List.getElem_mem hk_old
      have := (list_foldl_max_le_iff (topDepths C.gates) 0 ((topDepths C.gates).foldl max 0)).mp
        (Nat.le_refl _) |>.2 _ hmem
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_old] using this
    omega
  -- 4. Wire-by-wire evaluation equivalence.
  have heval_wire : ∀ y : Fin n → Bool, ∀ k (hk : k < C.gates.length),
      (topEvalGates y (C.collapse ρ).gates []).getD k false =
        (topEvalGates (completeAssign ρ y) C.gates []).getD k false := by
    intro y k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        have hk' : k < (C.collapse ρ).gates.length := by omega
        rw [topEvalGates_getD_eq y (C.collapse ρ).gates hk',
          topEvalGates_getD_eq (completeAssign ρ y) C.gates hk, hget k hk]
        have hval := hwf.2 ⟨k, hk⟩
        cases hg : C.gates[k]'hk with
        | base b =>
            simp only [TopGate.eval, WidthBase.eval, eval_dtreeToDNF, WidthBase.eval_cdt]
        | andGate cs =>
            have hch_lt : ∀ i ∈ cs, i < k := by
              simp only [hg, TopGate.valid, List.all_eq_true, decide_eq_true_eq] at hval
              exact hval
            split_ifs with hd1
            · -- Every child `i ∈ cs` has depth `0`, hence is `.base b_i`.
              have hch_d0 : ∀ i ∈ cs, (topDepths C.gates).getD i 0 = 0 := by
                have hk_eq := topDepths_getD_eq C.gates hk
                rw [hg] at hk_eq
                simp only [topGateDepth] at hk_eq
                have hle : cs.foldl (fun acc i => max acc ((topDepths (C.gates.take k)).getD i 0)) 0 ≤ 0 := by
                  omega
                intro i hi
                have hi0 := (foldl_max_map_le_iff _ cs 0 0).mp hle |>.2 i hi
                rw [topDepths_take_getD C.gates (hch_lt i hi) (Nat.le_of_lt hk)] at hi0
                omega
              simp only [TopGate.eval, WidthBase.eval, CNF.eval, List.all_flatMap]
              apply list_all_congr_pred
              intro i hi
              have hik : i < k := hch_lt i hi
              have hi_len : i < C.gates.length := hik.trans hk
              obtain ⟨bi, hbi⟩ := topGate_eq_base_of_depth_zero C.gates hi_len (hch_d0 i hi)
              have hgi : C.gates[i]? = some (.base bi) := by
                rw [List.getElem?_eq_getElem hi_len, hbi]
              rw [hgi]
              change ((dtreeToCNF (bi.cdt ρ))).eval y = _
              rw [eval_dtreeToCNF, WidthBase.eval_cdt,
                topEvalGates_take_getD (completeAssign ρ y) C.gates hik (Nat.le_of_lt hk),
                topEvalGates_getD_eq (completeAssign ρ y) C.gates hi_len, hbi]
              rfl
            · simp only [TopGate.eval]
              apply list_all_congr_pred
              intro i hi
              have hik : i < k := hch_lt i hi
              rw [topEvalGates_take_getD y (C.collapse ρ).gates hik (Nat.le_of_lt hk'),
                topEvalGates_take_getD (completeAssign ρ y) C.gates hik (Nat.le_of_lt hk)]
              exact ih i hik (hik.trans hk)
        | orGate cs =>
            have hch_lt : ∀ i ∈ cs, i < k := by
              simp only [hg, TopGate.valid, List.all_eq_true, decide_eq_true_eq] at hval
              exact hval
            split_ifs with hd1
            · have hch_d0 : ∀ i ∈ cs, (topDepths C.gates).getD i 0 = 0 := by
                have hk_eq := topDepths_getD_eq C.gates hk
                rw [hg] at hk_eq
                simp only [topGateDepth] at hk_eq
                have hle : cs.foldl (fun acc i => max acc ((topDepths (C.gates.take k)).getD i 0)) 0 ≤ 0 := by
                  omega
                intro i hi
                have hi0 := (foldl_max_map_le_iff _ cs 0 0).mp hle |>.2 i hi
                rw [topDepths_take_getD C.gates (hch_lt i hi) (Nat.le_of_lt hk)] at hi0
                omega
              simp only [TopGate.eval, WidthBase.eval, DNF.eval, List.any_flatMap]
              apply list_any_congr_pred
              intro i hi
              have hik : i < k := hch_lt i hi
              have hi_len : i < C.gates.length := hik.trans hk
              obtain ⟨bi, hbi⟩ := topGate_eq_base_of_depth_zero C.gates hi_len (hch_d0 i hi)
              have hgi : C.gates[i]? = some (.base bi) := by
                rw [List.getElem?_eq_getElem hi_len, hbi]
              rw [hgi]
              change ((dtreeToDNF (bi.cdt ρ))).eval y = _
              rw [eval_dtreeToDNF, WidthBase.eval_cdt,
                topEvalGates_take_getD (completeAssign ρ y) C.gates hik (Nat.le_of_lt hk),
                topEvalGates_getD_eq (completeAssign ρ y) C.gates hi_len, hbi]
              rfl
            · simp only [TopGate.eval]
              apply list_any_congr_pred
              intro i hi
              have hik : i < k := hch_lt i hi
              rw [topEvalGates_take_getD y (C.collapse ρ).gates hik (Nat.le_of_lt hk'),
                topEvalGates_take_getD (completeAssign ρ y) C.gates hik (Nat.le_of_lt hk)]
              exact ih i hik (hik.trans hk)
  refine ⟨hlen, hwf', hbw', htop_depth, fun y => ?_⟩
  unfold TopAC0.eval
  exact heval_wire y C.output hwf.1

/-- Union bound over all `.base` gates of a `TopAC0 n`: probability of being bad under `R_p` is at
most `C.gates.length * (16 * w * p)^w`. -/
private theorem topAC0_bad_prob_le {n w : ℕ} (C : TopAC0 n) (hbw : C.baseWidthLe w)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => ¬C.IsGoodRestrict w ρ), restrictPMF p ρ ≤
      (C.gates.length : ℝ) * (16 * (w : ℝ) * p) ^ w := by
  have hgen : ∀ (gs : List (TopGate n)),
      (∀ g ∈ gs, match g with | .base b => b.hasWidth w | _ => True) →
      ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n =>
          ¬gs.all (TopGate.isGood w ρ) = true),
          restrictPMF p ρ ≤ (gs.length : ℝ) * (16 * (w : ℝ) * p) ^ w := by
    intro gs
    induction gs with
    | nil =>
        intro _
        simp
    | cons g gs ih =>
        intro hgs
        have htail := ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg'))
        have hhd := hgs g List.mem_cons_self
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        cases g with
        | base b =>
            let S₁ := Finset.univ.filter (fun ρ : Restriction n => w ≤ (b.cdt ρ).depth)
            let S₂ := Finset.univ.filter (fun ρ : Restriction n =>
              ¬gs.all (TopGate.isGood w ρ) = true)
            have hsub :
                Finset.univ.filter (fun ρ : Restriction n =>
                    ¬(TopGate.base b :: gs).all (TopGate.isGood w ρ) = true) ⊆
                  S₁ ∪ S₂ := by
              intro ρ hρ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                List.all_cons, Bool.and_eq_true, TopGate.isGood, decide_eq_true_eq,
                not_and, S₁, S₂] at hρ ⊢
              by_cases h1 : (b.cdt ρ).depth ≤ w
              · right; exact hρ h1
              · left; omega
            have hle_u :
                ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n =>
                    ¬(TopGate.base b :: gs).all (TopGate.isGood w ρ) = true),
                  restrictPMF p ρ ≤
                  (∑ ρ ∈ S₁, restrictPMF p ρ) + (∑ ρ ∈ S₂, restrictPMF p ρ) := by
              calc
                _ ≤ ∑ ρ ∈ S₁ ∪ S₂, restrictPMF p ρ :=
                      Finset.sum_le_sum_of_subset_of_nonneg hsub
                        (fun ρ _ _ => restrictPMF_nonneg hp0 (by linarith) ρ)
                _ ≤ (∑ ρ ∈ S₁, restrictPMF p ρ) + (∑ ρ ∈ S₂, restrictPMF p ρ) :=
                      sum_union_le_add (fun ρ => restrictPMF_nonneg hp0 (by linarith) ρ)
            have hb_sw := widthBase_switching_rp (t := w) b hhd hp0 hp1
            have hpow_nn : 0 ≤ (16 * (w : ℝ) * p) ^ w := by positivity
            linarith
        | andGate cs =>
            have heq :
                Finset.univ.filter (fun ρ : Restriction n =>
                    ¬(TopGate.andGate cs :: gs).all (TopGate.isGood w ρ) = true) =
                Finset.univ.filter (fun ρ : Restriction n =>
                    ¬gs.all (TopGate.isGood w ρ) = true) := by
              ext ρ; simp [TopGate.isGood]
            rw [heq]
            have hpow_nn : 0 ≤ (16 * (w : ℝ) * p) ^ w := by positivity
            linarith
        | orGate cs =>
            have heq :
                Finset.univ.filter (fun ρ : Restriction n =>
                    ¬(TopGate.orGate cs :: gs).all (TopGate.isGood w ρ) = true) =
                Finset.univ.filter (fun ρ : Restriction n =>
                    ¬gs.all (TopGate.isGood w ρ) = true) := by
              ext ρ; simp [TopGate.isGood]
            rw [heq]
            have hpow_nn : 0 ≤ (16 * (w : ℝ) * p) ^ w := by positivity
            linarith
  exact hgen C.gates hbw

/-- **Self-Bootstrapping `TopAC0` Average Sensitivity Theorem (Zero `n`-Dependence):**
Whenever `1 ≤ w` and `64 * w * s ≤ 2 ^ w`, every well-formed `TopAC0 n` with `C.gates.length ≤ s`,
`C.topDepth ≤ k`, and `C.baseWidthLe w` satisfies `avgSens C.eval ≤ (64 * w) ^ k * w`. -/
theorem topAC0_avgSens_le {n s w : ℕ} (hw : 1 ≤ w) (hws : 64 * w * s ≤ 2 ^ w) :
    ∀ k : ℕ, ∀ C : TopAC0 n,
      C.WellFormed → C.gates.length ≤ s → C.topDepth ≤ k → C.baseWidthLe w →
      avgSens C.eval ≤ (64 * (w : ℝ)) ^ k * (w : ℝ) := by
  intro k
  induction k with
  | zero =>
      intro C hwf _ hdep hbw
      have h0 : (topDepths C.gates).getD C.output 0 = 0 := by
        have hk : C.output < (topDepths C.gates).length := by rw [topDepths_length]; exact hwf.1
        have hmem : (topDepths C.gates)[C.output]'hk ∈ topDepths C.gates := List.getElem_mem hk
        have hle := (list_foldl_max_le_iff (topDepths C.gates) 0 0).mp hdep |>.2 _ hmem
        have hget : (topDepths C.gates).getD C.output 0 = (topDepths C.gates)[C.output]'hk := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
        omega
      obtain ⟨b, hb⟩ := topGate_eq_base_of_depth_zero C.gates hwf.1 h0
      have heval : C.eval = b.eval := by
        funext x
        unfold TopAC0.eval
        rw [topEvalGates_getD_eq x C.gates hwf.1, hb]
        rfl
      have hbw_b : b.hasWidth w := hbw (.base b) (hb ▸ List.getElem_mem hwf.1)
      rw [heval, pow_zero, one_mul]
      cases b with
      | dnf F => exact boppana97_width_w_dnf_avgSens_le_w_of_length F hbw_b
      | cnf F => exact boppana97_width_w_cnf_avgSens_le_w_of_length F hbw_b
  | succ k ih =>
      -- Take the finite set `S_fn` of all Boolean functions computable by such `TopAC0` circuits,
      -- and maximize `avgSens` over `S_fn`!
      classical
      let S_fn : Finset ((Fin n → Bool) → Bool) :=
        Finset.univ.filter (fun f =>
          ∃ C : TopAC0 n, C.WellFormed ∧ C.gates.length ≤ s ∧ C.topDepth ≤ k + 1 ∧
            C.baseWidthLe w ∧ C.eval = f)
      intro C₀ hwf₀ hlen₀ hdep₀ hbw₀
      have hne : S_fn.Nonempty := ⟨C₀.eval, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, C₀, hwf₀, hlen₀, hdep₀, hbw₀, rfl⟩⟩
      obtain ⟨f_max, hf_mem, hf_max⟩ := Finset.exists_max_image S_fn avgSens hne
      obtain ⟨C, hwf, hlen, hdep, hbw, hfeq⟩ := (Finset.mem_filter.mp hf_mem).2
      have hC0_le : avgSens C₀.eval ≤ avgSens f_max :=
        hf_max C₀.eval (Finset.mem_filter.mpr ⟨Finset.mem_univ _, C₀, hwf₀, hlen₀, hdep₀, hbw₀, rfl⟩)
      -- Apply the exact random-restriction identity with `p = 1 / (32 * w)`.
      let p : ℝ := (32 * (w : ℝ))⁻¹
      have hwR : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
      have hp_pos : 0 < p := by dsimp only [p]; positivity
      have hp0 : 0 ≤ p := hp_pos.le
      have hp1 : p ≤ 1 / 2 := by
        dsimp only [p]
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        linarith
      have hrr := avgSens_random_restriction p f_max
      -- Split `∑ ρ` into good and bad restrictions for `C`.
      let Good := Finset.univ.filter (fun ρ : Restriction n => C.IsGoodRestrict w ρ)
      let Bad := Finset.univ.filter (fun ρ : Restriction n => ¬C.IsGoodRestrict w ρ)
      have hgood_bound : ∀ ρ ∈ Good,
          avgSens (restrictBool f_max ρ) ≤ (64 * (w : ℝ)) ^ k * (w : ℝ) := by
        intro ρ hρ
        have hg : C.IsGoodRestrict w ρ := (Finset.mem_filter.mp hρ).2
        obtain ⟨hclen, hcwf, hcbw, hcdep, hceval⟩ := C.collapse_spec ρ hwf hg
        have heq_fn : restrictBool f_max ρ = (C.collapse ρ).eval := by
          funext y; simp [restrictBool, ← hfeq, hceval y]
        rw [heq_fn]
        exact ih (C.collapse ρ) hcwf (hclen ▸ hlen) (by omega) hcbw
      have hbad_bound : ∀ ρ ∈ Bad,
          avgSens (restrictBool f_max ρ) ≤ avgSens f_max := by
        intro ρ _
        have heq_fn : restrictBool f_max ρ = (C.restrict ρ).eval := by
          funext y; simp [restrictBool, ← hfeq, TopAC0.eval_restrict]
        have hmem : restrictBool f_max ρ ∈ S_fn := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.restrict ρ,
            C.wellFormed_restrict ρ hwf, by simpa using hlen,
            by rw [C.topDepth_restrict]; exact hdep, C.baseWidthLe_restrict ρ hbw, heq_fn.symm⟩
        exact hf_max _ hmem
      -- Bound `Pr[Bad] ≤ p / 2`.
      have hbad_prob : ∑ ρ ∈ Bad, restrictPMF p ρ ≤ p / 2 := by
        have h1 := topAC0_bad_prob_le C hbw hp0 hp1
        have h16 : 16 * (w : ℝ) * p = (2 : ℝ)⁻¹ := by
          dsimp only [p]; field_simp; ring
        rw [h16] at h1
        have hwsR : 64 * (w : ℝ) * (s : ℝ) ≤ (2 : ℝ) ^ w := by exact_mod_cast hws
        have hlenR : (C.gates.length : ℝ) ≤ (s : ℝ) := by exact_mod_cast hlen
        have hstep : (s : ℝ) * (2 : ℝ)⁻¹ ^ w ≤ p / 2 := by
          have hpow : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
          have h2inv : (2 : ℝ)⁻¹ ^ w = ((2 : ℝ) ^ w)⁻¹ := inv_pow 2 w
          rw [h2inv]
          dsimp only [p]
          rw [← div_eq_mul_inv, div_le_iff₀ hpow]
          have h64 : (32 * (w : ℝ))⁻¹ / 2 * (2 : ℝ) ^ w = (2 : ℝ) ^ w / (64 * (w : ℝ)) := by
            field_simp; ring
          rw [h64, le_div_iff₀ (by positivity)]
          linarith
        exact h1.trans ((mul_le_mul_of_nonneg_right hlenR (by positivity)).trans hstep)
      -- Combine good and bad contributions.
      have hpart :
          ∑ ρ : Restriction n, restrictPMF p ρ * avgSens (restrictBool f_max ρ) =
            (∑ ρ ∈ Good, restrictPMF p ρ * avgSens (restrictBool f_max ρ)) +
            (∑ ρ ∈ Bad, restrictPMF p ρ * avgSens (restrictBool f_max ρ)) := by
        exact (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun ρ : Restriction n => C.IsGoodRestrict w ρ)
          (fun ρ => restrictPMF p ρ * avgSens (restrictBool f_max ρ))).symm
      have hgood_sum :
          ∑ ρ ∈ Good, restrictPMF p ρ * avgSens (restrictBool f_max ρ) ≤
            (64 * (w : ℝ)) ^ k * (w : ℝ) := by
        calc
          ∑ ρ ∈ Good, restrictPMF p ρ * avgSens (restrictBool f_max ρ)
              ≤ ∑ ρ ∈ Good, restrictPMF p ρ * ((64 * (w : ℝ)) ^ k * (w : ℝ)) :=
                Finset.sum_le_sum (fun ρ hρ =>
                  mul_le_mul_of_nonneg_left (hgood_bound ρ hρ)
                    (restrictPMF_nonneg hp0 (by linarith) ρ))
          _ = (∑ ρ ∈ Good, restrictPMF p ρ) * ((64 * (w : ℝ)) ^ k * (w : ℝ)) :=
                (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * ((64 * (w : ℝ)) ^ k * (w : ℝ)) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                calc
                  ∑ ρ ∈ Good, restrictPMF p ρ ≤ ∑ ρ : Restriction n, restrictPMF p ρ :=
                    Finset.sum_le_univ_sum_of_nonneg
                      (fun ρ => restrictPMF_nonneg hp0 (by linarith) ρ)
                  _ = 1 := restrictPMF_sum_eq_one p
          _ = (64 * (w : ℝ)) ^ k * (w : ℝ) := one_mul _
      have hbad_sum :
          ∑ ρ ∈ Bad, restrictPMF p ρ * avgSens (restrictBool f_max ρ) ≤
            (p / 2) * avgSens f_max := by
        calc
          ∑ ρ ∈ Bad, restrictPMF p ρ * avgSens (restrictBool f_max ρ)
              ≤ ∑ ρ ∈ Bad, restrictPMF p ρ * avgSens f_max :=
                Finset.sum_le_sum (fun ρ hρ =>
                  mul_le_mul_of_nonneg_left (hbad_bound ρ hρ)
                    (restrictPMF_nonneg hp0 (by linarith) ρ))
          _ = (∑ ρ ∈ Bad, restrictPMF p ρ) * avgSens f_max := (Finset.sum_mul _ _ _).symm
          _ ≤ (p / 2) * avgSens f_max :=
                mul_le_mul_of_nonneg_right hbad_prob (avgSens_nonneg f_max)
      have hboot : (p / 2) * avgSens f_max ≤ (64 * (w : ℝ)) ^ k * (w : ℝ) := by linarith
      have hmul : avgSens f_max ≤ (64 * (w : ℝ)) ^ (k + 1) * (w : ℝ) := by
        have hinv : (64 * (w : ℝ)) * (p / 2) = 1 := by dsimp only [p]; field_simp; ring
        calc
          avgSens f_max = (64 * (w : ℝ)) * ((p / 2) * avgSens f_max) := by
                rw [← mul_assoc, hinv, one_mul]
          _ ≤ (64 * (w : ℝ)) * ((64 * (w : ℝ)) ^ k * (w : ℝ)) :=
                mul_le_mul_of_nonneg_left hboot (by positivity)
          _ = (64 * (w : ℝ)) ^ (k + 1) * (w : ℝ) := by rw [pow_succ']; ring
      exact hC0_le.trans hmul


end PNP.Boppana97DNFInfluenceBoundCore
