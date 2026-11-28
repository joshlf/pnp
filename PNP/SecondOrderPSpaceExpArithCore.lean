/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ParisWilkieAC0FregeCore

/-!
# Buss Second-Order Bounded Arithmetic Core: `V¹ ⊆ U¹₂ ⊆ V¹₂` and `PSPACE` / `EXP` Witnessing

This module formalizes the syntactic proof theory and witnessing theorems of Buss's (1986,
Chapters 9–10) second-order bounded arithmetic hierarchy `V¹ ⊆ U¹₂ ⊆ V¹₂` (Krajíček 1995,
Chapters 5 and 9), constructively and without `Classical.choice`:

1. **Two-sorted bounded formulas (`SOForm`):** first-order number terms and `Σ^B_0` formulas
   extended with bounded second-order string quantifiers `∃X ≤ t` / `∀X ≤ t`, decidable syntactic
   classes `IsSOBounded` (`Σ¹_0`) and `IsSigma11b` (`Σ¹_1`), and standard two-sorted satisfaction
   `SOSat`.
2. **Explicit syntactic sequent calculi (`V1Proof`, `U12Proof`, `V12Proof`):** Gentzen-style
   calculi for `V¹` (sharply bounded fragment corresponding to `P`), `U¹₂` (`Σ¹_1`-`PIND` halving
   induction corresponding to `PSPACE`), and `V¹₂` (`Σ¹_1`-`IND` linear induction corresponding to
   `EXP`), together with soundness (`v1_sound`, `u12_sound`, `v12_sound`) and syntactic inclusions
   `v1_to_u12` (`V¹ ⊆ U¹₂`) and `u12_to_v12` (`U¹₂ ⊆ V¹₂`, deriving `Σ¹_1`-`PIND` from `Σ¹_1`-`IND`).
3. **Constructive witnessing theorems:** witness extraction (`extract`, `extract_spec`) into an
   explicit witness-program language (`SWit`) with three complexity-bounded evaluators:
   * `v1_sigma11b_witnessing_ptime` (`V¹` `Σ¹_1` witnessing in `P`, `PTimeWitness`);
   * `u12_sigma11b_witnessing_pspace` (Buss 1986 Theorem 9.3: `U¹₂` `Σ¹_1` witnessing in `PSPACE`,
     `PSpaceWitness` via lazy depth- and register-bounded Savitch-style evaluation);
   * `v12_sigma11b_witnessing_exp` (Buss 1986 Theorem 10.2: `V¹₂` `Σ¹_1` witnessing in `EXP`,
     `ExpTimeWitness` via clocked `2^{c·(n+2)^k}`-step evaluation).
-/

namespace PNP.SecondOrderPSpaceExpArith

open PNP.ParisWilkieAC0FregeIndependence

/-! ## Section 1: Bit Tables, Halving Recursion, and Environment Lemmas -/

/-- The bit table `[f 0, …, f (n - 1)]` of length `n` tabulating a bit predicate `f`; this is the
bounded set `{i < n | f i}` of Buss's second-order arithmetic represented as a `Word`. -/
def tab (n : Nat) (f : Nat → Bool) : Word := (List.range n).map f

/-- The table `tab n f` has length exactly `n`. -/
@[simp] theorem tab_length (n : Nat) (f : Nat → Bool) : (tab n f).length = n := by
  simp [tab]

/-- Bit lookup in `tab n f`: index `i` holds `f i` when `i < n` and `false` otherwise. -/
theorem lookup_tab (n : Nat) (f : Nat → Bool) (i : Nat) :
    OracleCircuit.lookup (tab n f) i = (decide (i < n) && f i) := by
  dsimp only [tab, OracleCircuit.lookup]
  by_cases hi : i < n
  · rw [decide_eq_true hi, Bool.true_and, List.getElem?_eq_getElem (by simp [hi]),
      Option.getD_some, List.getElem_map, List.getElem_range]
  · rw [decide_eq_false hi, Bool.false_and, List.getElem?_eq_none (by simp; omega)]; rfl

/-- Tabulating the lookup function of a word over its own length returns the word itself. -/
theorem tab_lookup_self (w : Word) : tab w.length (OracleCircuit.lookup w) = w := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [tab, List.getElem_map, List.getElem_range, OracleCircuit.lookup]
    rw [List.getElem?_eq_getElem h₂]; rfl

/-- Two tables of the same length agree as soon as their bit predicates agree below the length. -/
theorem tab_congr (n : Nat) (f g : Nat → Bool) (h : ∀ i, i < n → f i = g i) : tab n f = tab n g :=
  List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

/-- Recursion on binary notation: `halfRec base step 0 = base` and, for `u > 0`,
`halfRec base step u = step u (halfRec base step (u / 2))`. The recursion depth is the binary
length of `u`. -/
def halfRec {α : Type} (base : α) (step : Nat → α → α) : Nat → α
  | 0 => base
  | u + 1 => step (u + 1) (halfRec base step ((u + 1) / 2))
decreasing_by omega

/-- `halfRec` at `0` returns the base value. -/
theorem halfRec_zero {α : Type} (base : α) (step : Nat → α → α) : halfRec base step 0 = base := by
  rw [halfRec]

/-- `halfRec` at a positive argument applies `step` to the value at the halved argument. -/
theorem halfRec_pos {α : Type} (base : α) (step : Nat → α → α) (u : Nat) (hu : 0 < u) :
    halfRec base step u = step u (halfRec base step (u / 2)) := by
  cases u with
  | zero => exact absurd hu (Nat.lt_irrefl 0)
  | succ u => rw [halfRec]

/-- Induction on binary notation: a property holding at `0` and passing from `u / 2` to every
positive `u` holds for all natural numbers. -/
theorem half_induction {P : Nat → Prop} (h0 : P 0) (hs : ∀ u, 0 < u → P (u / 2) → P u) :
    ∀ u, P u := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
    cases u with
    | zero => exact h0
    | succ u => exact hs (u + 1) (Nat.succ_pos u) (ih _ (Nat.div_lt_self (Nat.succ_pos u) (by decide)))

/-- Binary length `|u|` of a natural number (`blen 0 = 0`, `blen u = blen (u / 2) + 1`). -/
def blen : Nat → Nat := halfRec 0 fun _ k => k + 1

/-- The binary length of `0` is `0`. -/
@[simp] theorem blen_zero : blen 0 = 0 := halfRec_zero _ _

/-- The binary length of a positive number is one more than that of its half. -/
theorem blen_pos (u : Nat) (hu : 0 < u) : blen u = blen (u / 2) + 1 := halfRec_pos _ _ u hu

/-- Numbers bounded by `2 ^ k` have binary length at most `k + 1`. -/
theorem blen_le_of_le_pow (u k : Nat) (h : u ≤ 2 ^ k) : blen u ≤ k + 1 := by
  induction k generalizing u with
  | zero =>
    cases u with
    | zero => rw [blen_zero]; exact Nat.zero_le _
    | succ u =>
      have hu : u = 0 := Nat.le_zero.mp (Nat.le_of_succ_le_succ h)
      subst hu
      have h1 : blen 1 = 1 := by
        rw [blen_pos 1 (by decide)]
        show blen 0 + 1 = 1
        rw [blen_zero]
      rw [h1]
  | succ k ih =>
    cases u with
    | zero => rw [blen_zero]; exact Nat.zero_le _
    | succ u =>
      rw [blen_pos (u + 1) (Nat.succ_pos u)]
      have hhalf : (u + 1) / 2 ≤ 2 ^ k :=
        Nat.div_le_of_le_mul (by rw [Nat.pow_succ, Nat.mul_comm] at h; exact h)
      exact Nat.succ_le_succ (ih _ hhalf)

/-- Updating the same key twice keeps only the last value. -/
theorem updateEnv_idem {α : Type} (f : Nat → α) (k : Nat) (a b : α) :
    updateEnv (updateEnv f k a) k b = updateEnv f k b := by
  funext x; by_cases h : x = k <;> simp [updateEnv, h]

/-- Updates at two distinct keys commute. -/
theorem updateEnv_comm {α : Type} (f : Nat → α) {k l : Nat} (a b : α) (h : k ≠ l) :
    updateEnv (updateEnv f k a) l b = updateEnv (updateEnv f l b) k a := by
  funext x
  by_cases h1 : x = k
  · subst h1; simp [updateEnv, h]
  · by_cases h2 : x = l
    · subst h2; simp [updateEnv, h1]
    · simp [updateEnv, h1, h2]

/-- The length profile of an updated string environment is the updated length profile. -/
theorem lens_update (σ : Nat → Word) (Y : Nat) (w : Word) :
    (fun Z => (updateEnv σ Y w Z).length) = updateEnv (fun Z => (σ Z).length) Y w.length := by
  funext Z; by_cases hZ : Z = Y <;> simp [updateEnv, hZ]

/-- Updating a string variable that does not occur in `t` leaves `t.eval` unchanged. -/
theorem eval_updateStr_unused (Y : Nat) (w : Word) (ρ : Nat → Nat) (σ : Nat → Word) (t : NumTerm)
    (h : t.hasStrVar Y = false) : t.eval ρ (updateEnv σ Y w) = t.eval ρ σ := by
  dsimp only [NumTerm.eval]
  rw [lens_update, evalLen_updateStr_unused Y w.length ρ _ t h]

/-- `NumTerm.evalLen` depends only on the number variables `≤ t.maxVar`. -/
theorem evalLen_congr (ρ₁ ρ₂ L : Nat → Nat) :
    ∀ t : NumTerm, (∀ x, x ≤ t.maxVar → ρ₁ x = ρ₂ x) → t.evalLen ρ₁ L = t.evalLen ρ₂ L
  | .var x, h => h x (Nat.le_refl x)
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add t₁ t₂, h => by
      dsimp only [NumTerm.evalLen]
      rw [evalLen_congr ρ₁ ρ₂ L t₁ fun x hx => h x (Nat.le_trans hx (Nat.le_max_left _ _)),
        evalLen_congr ρ₁ ρ₂ L t₂ fun x hx => h x (Nat.le_trans hx (Nat.le_max_right _ _))]
  | .mul t₁ t₂, h => by
      dsimp only [NumTerm.evalLen]
      rw [evalLen_congr ρ₁ ρ₂ L t₁ fun x hx => h x (Nat.le_trans hx (Nat.le_max_left _ _)),
        evalLen_congr ρ₁ ρ₂ L t₂ fun x hx => h x (Nat.le_trans hx (Nat.le_max_right _ _))]

/-- Updating a number variable above `t.maxVar` leaves `t.evalLen` unchanged. -/
theorem evalLen_update_fresh (y v : Nat) (ρ L : Nat → Nat) (t : NumTerm) (hy : t.maxVar < y) :
    t.evalLen (updateEnv ρ y v) L = t.evalLen ρ L :=
  evalLen_congr _ _ L t fun _ hx => updateEnv_ne ρ v (Nat.ne_of_lt (Nat.lt_of_le_of_lt hx hy))

/-- Updating a number variable above `t.maxVar` leaves `t.eval` unchanged. -/
theorem eval_update_fresh (y v : Nat) (ρ : Nat → Nat) (σ : Nat → Word) (t : NumTerm)
    (hy : t.maxVar < y) : t.eval (updateEnv ρ y v) σ = t.eval ρ σ :=
  evalLen_update_fresh y v ρ _ t hy

/-- Updating a number variable above `φ.maxVar` leaves `satSigmaB0` unchanged. -/
theorem sat_update_fresh (y v : Nat) (ρ : Nat → Nat) (σ : Nat → Word) (φ : SigmaB0Form)
    (hy : φ.maxVar < y) : satSigmaB0 (updateEnv ρ y v) σ φ = satSigmaB0 ρ σ φ :=
  satSigmaB0_congr_env σ φ _ _ fun _ hx =>
    updateEnv_ne ρ v (Nat.ne_of_lt (Nat.lt_of_le_of_lt hx hy))

/-- Semantic freshness of a number variable for a term: the value of `t` does not depend on the
value of `y`. This is implied by the syntactic condition `t.maxVar < y`. -/
def NumFreshT (y : Nat) (t : NumTerm) : Prop :=
  ∀ (ρ L : Nat → Nat) (v : Nat), t.evalLen (updateEnv ρ y v) L = t.evalLen ρ L

/-- Semantic freshness of a number variable for a formula: the truth value of `φ` does not
depend on the value of `y` (i.e. `y` is not free in `φ`). This is implied by the syntactic
condition `φ.maxVar < y`. -/
def NumFresh (y : Nat) (φ : SigmaB0Form) : Prop :=
  ∀ (ρ : Nat → Nat) (σ : Nat → Word) (v : Nat),
    satSigmaB0 (updateEnv ρ y v) σ φ = satSigmaB0 ρ σ φ

/-- Semantic freshness of a string variable for a term: the value of `t` does not depend on the
string assigned to `Z`. This is implied by the syntactic condition `t.hasStrVar Z = false`. -/
def StrFreshT (Z : Nat) (t : NumTerm) : Prop :=
  ∀ (ρ : Nat → Nat) (σ : Nat → Word) (w : Word), t.eval ρ (updateEnv σ Z w) = t.eval ρ σ

/-- Semantic freshness of a string variable for a formula: the truth value of `φ` does not
depend on the string assigned to `Z`. This is implied by `φ.hasStrVar Z = false`. -/
def StrFresh (Z : Nat) (φ : SigmaB0Form) : Prop :=
  ∀ (ρ : Nat → Nat) (σ : Nat → Word) (w : Word),
    satSigmaB0 ρ (updateEnv σ Z w) φ = satSigmaB0 ρ σ φ

/-- A number variable above all variables of a term is fresh for it. -/
theorem NumFreshT.of_maxVar {y : Nat} {t : NumTerm} (h : t.maxVar < y) : NumFreshT y t :=
  fun ρ L v => evalLen_update_fresh y v ρ L t h

/-- A number variable above all variables of a formula is fresh for it. -/
theorem NumFresh.of_maxVar {y : Nat} {φ : SigmaB0Form} (h : φ.maxVar < y) : NumFresh y φ :=
  fun ρ σ v => sat_update_fresh y v ρ σ φ h

/-- A string variable not occurring in a term is fresh for it. -/
theorem StrFreshT.of_hasStrVar {Z : Nat} {t : NumTerm} (h : t.hasStrVar Z = false) :
    StrFreshT Z t :=
  fun ρ σ w => eval_updateStr_unused Z w ρ σ t h

/-- A string variable not occurring in a formula is fresh for it. -/
theorem StrFresh.of_hasStrVar {Z : Nat} {φ : SigmaB0Form} (h : φ.hasStrVar Z = false) :
    StrFresh Z φ :=
  fun ρ σ w => satSigmaB0_updateStr_unused Z w σ φ ρ h

/-- Substitution under a fresh eigenvariable: evaluating `φ[s/x]` in an environment whose fresh
variable `y` is set to `p` is evaluating `φ` with `x` set to the value of `s`. -/
theorem sat_substNum_fresh (x y p : Nat) (s : NumTerm) (φ : SigmaB0Form) (ρ : Nat → Nat)
    (σ : Nat → Word) (hy : NumFresh y φ) :
    satSigmaB0 (updateEnv ρ y p) σ (φ.substNum x s) =
      satSigmaB0 (updateEnv ρ x (s.eval (updateEnv ρ y p) σ)) σ φ := by
  rw [satSigmaB0_substNum]
  by_cases hxy : x = y
  · subst hxy; rw [updateEnv_idem]
  · rw [updateEnv_comm ρ _ _ (Ne.symm hxy), hy]

/-! ## Section 2: Second-Order Bounded Formulas (`SOForm`), `Σ¹_0`, and `Σ¹_1` -/

/-- Second-order bounded formulas in negation normal form over the two-sorted language of
`NumTerm` and `SigmaB0Form`: bounded first-order (`Σ^B_0`) matrices closed under `∧`, `∨`,
bounded number quantifiers `∀x < t` / `∃x < t`, and bounded string (set) quantifiers
`∃X ≤ t` / `∀X ≤ t`, where `X ≤ t` ranges over bit strings of length exactly `t`, i.e. over
all subsets of `[0, t)`. -/
inductive SOForm where
  | s0 (φ : SigmaB0Form)
  | and (φ ψ : SOForm)
  | or (φ ψ : SOForm)
  | bAll (x : Nat) (t : NumTerm) (φ : SOForm)
  | bEx (x : Nat) (t : NumTerm) (φ : SOForm)
  | exStr (X : Nat) (t : NumTerm) (φ : SOForm)
  | allStr (X : Nat) (t : NumTerm) (φ : SOForm)

/-- Standard two-sorted satisfaction of a second-order bounded formula under a number
assignment `ρ` and a string assignment `σ`. -/
def SOSat : (Nat → Nat) → (Nat → Word) → SOForm → Prop
  | ρ, σ, .s0 φ => satSigmaB0 ρ σ φ = true
  | ρ, σ, .and φ ψ => SOSat ρ σ φ ∧ SOSat ρ σ ψ
  | ρ, σ, .or φ ψ => SOSat ρ σ φ ∨ SOSat ρ σ ψ
  | ρ, σ, .bAll x t φ => ∀ i, i < t.eval ρ σ → SOSat (updateEnv ρ x i) σ φ
  | ρ, σ, .bEx x t φ => ∃ i, i < t.eval ρ σ ∧ SOSat (updateEnv ρ x i) σ φ
  | ρ, σ, .exStr X t φ => ∃ w : Word, w.length = t.eval ρ σ ∧ SOSat ρ (updateEnv σ X w) φ
  | ρ, σ, .allStr X t φ => ∀ w : Word, w.length = t.eval ρ σ → SOSat ρ (updateEnv σ X w) φ

/-- Decidable class `Σ¹_0` (`Σ^B_0`): second-order bounded formulas without string quantifiers. -/
def IsSOBounded : SOForm → Bool
  | .s0 _ => true
  | .and φ ψ | .or φ ψ => IsSOBounded φ && IsSOBounded ψ
  | .bAll _ _ φ | .bEx _ _ φ => IsSOBounded φ
  | .exStr _ _ _ | .allStr _ _ _ => false

/-- Decidable class `Σ¹_1` (`Σ^B_1`): second-order bounded formulas whose string quantifiers are
all existential. -/
def IsSigma11b : SOForm → Bool
  | .s0 _ => true
  | .and φ ψ | .or φ ψ => IsSigma11b φ && IsSigma11b ψ
  | .bAll _ _ φ | .bEx _ _ φ | .exStr _ _ φ => IsSigma11b φ
  | .allStr _ _ _ => false

/-- Every `Σ¹_0` formula is `Σ¹_1`. -/
theorem isSigma11b_of_isSOBounded : ∀ φ : SOForm, IsSOBounded φ = true → IsSigma11b φ = true
  | .s0 _, _ => rfl
  | .and φ ψ, h | .or φ ψ, h => by
      simp only [IsSOBounded, Bool.and_eq_true] at h
      simp only [IsSigma11b, Bool.and_eq_true]
      exact ⟨isSigma11b_of_isSOBounded φ h.1, isSigma11b_of_isSOBounded ψ h.2⟩
  | .bAll _ _ φ, h | .bEx _ _ φ, h => isSigma11b_of_isSOBounded φ h
  | .exStr _ _ _, h | .allStr _ _ _, h => by cases h

/-- Flatten a `Σ¹_0` formula into a single `SigmaB0Form` (string-quantified subformulas, which do
not occur in `Σ¹_0` formulas, are mapped to `⊥`). -/
def SOForm.flatten : SOForm → SigmaB0Form
  | .s0 φ => φ
  | .and φ ψ => .and φ.flatten ψ.flatten
  | .or φ ψ => .or φ.flatten ψ.flatten
  | .bAll x t φ => .bAll x t φ.flatten
  | .bEx x t φ => .bEx x t φ.flatten
  | .exStr _ _ _ | .allStr _ _ _ => .const false

/-- `Σ¹_0` satisfaction is decided by the computable `satSigmaB0` evaluation of the flattening. -/
theorem soSat_flatten : ∀ (φ : SOForm) (ρ : Nat → Nat) (σ : Nat → Word),
    IsSOBounded φ = true → (SOSat ρ σ φ ↔ satSigmaB0 ρ σ φ.flatten = true)
  | .s0 _, _, _, _ => Iff.rfl
  | .and φ ψ, ρ, σ, h => by
      simp only [IsSOBounded, Bool.and_eq_true] at h
      simp only [SOSat, SOForm.flatten, satSigmaB0, Bool.and_eq_true,
        soSat_flatten φ ρ σ h.1, soSat_flatten ψ ρ σ h.2]
  | .or φ ψ, ρ, σ, h => by
      simp only [IsSOBounded, Bool.and_eq_true] at h
      simp only [SOSat, SOForm.flatten, satSigmaB0, Bool.or_eq_true,
        soSat_flatten φ ρ σ h.1, soSat_flatten ψ ρ σ h.2]
  | .bAll x t φ, ρ, σ, h => by
      simp only [SOSat, SOForm.flatten, satSigmaB0, List.all_eq_true, List.mem_range]
      exact forall_congr' fun i => imp_congr_right fun _ => soSat_flatten φ _ σ h
  | .bEx x t φ, ρ, σ, h => by
      simp only [SOSat, SOForm.flatten, satSigmaB0, List.any_eq_true, List.mem_range]
      exact exists_congr fun i => and_congr_right fun _ => soSat_flatten φ _ σ h
  | .exStr _ _ _, _, _, h | .allStr _ _ _, _, _, h => by cases h

/-- Strict `Σ¹_1` sequent formulas: either a `Σ^B_0` formula or a single bounded existential
string quantifier `∃X ≤ t, φ` in front of a `Σ^B_0` matrix. -/
inductive Sig11 where
  | s0 (φ : SigmaB0Form)
  | ex (X : Nat) (t : NumTerm) (φ : SigmaB0Form)

/-- Embedding of strict `Σ¹_1` sequent formulas into general second-order bounded formulas. -/
def Sig11.toSO : Sig11 → SOForm
  | .s0 φ => .s0 φ
  | .ex X t φ => .exStr X t (.s0 φ)

/-- Every strict `Σ¹_1` sequent formula is a `Σ¹_1` formula. -/
theorem Sig11.toSO_isSigma11b : ∀ δ : Sig11, IsSigma11b δ.toSO = true
  | .s0 _ => rfl
  | .ex _ _ _ => rfl

/-- Standard-model satisfaction of a strict `Σ¹_1` sequent formula. -/
def Sig11.Sat (ρ : Nat → Nat) (σ : Nat → Word) (δ : Sig11) : Prop := SOSat ρ σ δ.toSO

/-- A string variable counts as occurring in a strict `Σ¹_1` formula if it is free in it or is its
bound string variable (so that fresh eigen-strings never clash with bound names). -/
def Sig11.hasStrVar (Y : Nat) : Sig11 → Bool
  | .s0 φ => φ.hasStrVar Y
  | .ex X t φ => decide (X = Y) || (t.hasStrVar Y || φ.hasStrVar Y)

/-- Semantic freshness of an eigen-string `Z` for a strict `Σ¹_1` formula: `Z` is not its bound
string variable and neither the bounding term nor the matrix depends on `Z`. -/
def Sig11.Fresh (Z : Nat) : Sig11 → Prop
  | .s0 φ => StrFresh Z φ
  | .ex X t φ => X ≠ Z ∧ StrFreshT Z t ∧ StrFresh Z φ

/-- Syntactic non-occurrence implies semantic freshness for strict `Σ¹_1` formulas. -/
theorem Sig11.Fresh.of_hasStrVar {Z : Nat} : ∀ {δ : Sig11}, δ.hasStrVar Z = false → δ.Fresh Z
  | .s0 _, h => StrFresh.of_hasStrVar h
  | .ex X t φ, h => by
      have h' : (decide (X = Z) || (t.hasStrVar Z || φ.hasStrVar Z)) = false := h
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h'
      exact ⟨h'.1, StrFreshT.of_hasStrVar h'.2.1, StrFresh.of_hasStrVar h'.2.2⟩

/-! ## Section 3: Sequent Calculi for `U¹₂` and `V¹₂` -/

/-- The two induction regimes: `u12` is `Σ¹_1`-`PIND` (polynomial induction on binary notation),
`v12` is `Σ¹_1`-`IND` (successor induction). -/
inductive Theory where
  | u12
  | v12
  deriving DecidableEq

/-- Semantic consequence between `Σ^B_0` formulas in the standard two-sorted model. -/
def Entails (Γ : List SigmaB0Form) (φ : SigmaB0Form) : Prop :=
  ∀ (ρ : Nat → Nat) (σ : Nat → Word), (∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) → satSigmaB0 ρ σ φ = true

/-- The number term `2y`, written `y + y`. -/
def numDbl (y : Nat) : NumTerm := .add (.var y) (.var y)

/-- The number term `2y + 1`, written `(y + y) + 1`. -/
def numDbl1 (y : Nat) : NumTerm := .add (.add (.var y) (.var y)) .one

/-- The number term `y + 1`. -/
def numSucc (y : Nat) : NumTerm := .add (.var y) .one

/-- Evaluation of `numDbl y`. -/
theorem numDbl_eval (y : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    (numDbl y).eval ρ σ = ρ y + ρ y := rfl

/-- Evaluation of `numDbl1 y`. -/
theorem numDbl1_eval (y : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    (numDbl1 y).eval ρ σ = ρ y + ρ y + 1 := rfl

/-- Evaluation of `numSucc y`. -/
theorem numSucc_eval (y : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    (numSucc y).eval ρ σ = ρ y + 1 := rfl

/-- The string variable `Z` viewed as a `Σ^B_0`-definable string function (used to rename the
bound string variable of a cut formula to a fresh eigen-string). -/
def strVarDef (Z : Nat) : SigmaB0StrDef :=
  { lenTerm := .len Z, bitVar := 0, bitForm := .mem (.var 0) Z }

/-- The string function `strVarDef Z` evaluates to the word assigned to `Z`. -/
theorem strVarDef_eval (Z : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    (strVarDef Z).eval ρ σ = σ Z := by
  have h : (strVarDef Z).eval ρ σ = tab (σ Z).length (OracleCircuit.lookup (σ Z)) := by
    dsimp only [SigmaB0StrDef.eval, strVarDef, tab]
    apply List.map_congr_left
    intro i _
    simp [satSigmaB0, NumTerm.eval, NumTerm.evalLen]
  rw [h, tab_lookup_self]

/-- Eigenvariable conditions of an induction inference with induction formula `∃X ≤ t, φ(x, X)`,
number eigenvariable `y`, eigen-string `X`, induction term `s`, and side formulas `Γ`: the
eigenvariable `y` is not free in `φ`, `t`, `s`, `Γ`, and the eigen-string `X` is not free in
`t`, `s`, `Γ` (stated semantically; see `IndFresh.of_syntactic`). -/
structure IndFresh (y X : Nat) (t s : NumTerm) (φ : SigmaB0Form) (Γ : List SigmaB0Form) :
    Prop where
  hφ : NumFresh y φ
  ht : NumFreshT y t
  hs : NumFreshT y s
  hΓ : ∀ γ ∈ Γ, NumFresh y γ
  htX : StrFreshT X t
  hsX : StrFreshT X s
  hΓX : ∀ γ ∈ Γ, StrFresh X γ

/-- The usual syntactic eigenvariable conditions (non-occurrence) imply `IndFresh`. -/
theorem IndFresh.of_syntactic {y X : Nat} {t s : NumTerm} {φ : SigmaB0Form}
    {Γ : List SigmaB0Form} (hφ : φ.maxVar < y) (ht : t.maxVar < y) (hs : s.maxVar < y)
    (hΓ : ∀ γ ∈ Γ, γ.maxVar < y) (htX : t.hasStrVar X = false) (hsX : s.hasStrVar X = false)
    (hΓX : ∀ γ ∈ Γ, γ.hasStrVar X = false) : IndFresh y X t s φ Γ :=
  ⟨NumFresh.of_maxVar hφ, NumFreshT.of_maxVar ht, NumFreshT.of_maxVar hs,
    fun γ hγ => NumFresh.of_maxVar (hΓ γ hγ), StrFreshT.of_hasStrVar htX,
    StrFreshT.of_hasStrVar hsX, fun γ hγ => StrFresh.of_hasStrVar (hΓX γ hγ)⟩

/-- Eigen-string conditions of a `Σ¹_1` cut on `∃X ≤ t, ψ` with eigen-string `Z`: `Z` is not free
in `t`, `Γ`, `Δ`, and is either the bound variable `X` itself or not free in `ψ` (stated
semantically; see `CutFresh.of_syntactic`). -/
structure CutFresh (X Z : Nat) (t : NumTerm) (ψ : SigmaB0Form) (Γ : List SigmaB0Form)
    (Δ : List Sig11) : Prop where
  ht : StrFreshT Z t
  hψ : Z = X ∨ StrFresh Z ψ
  hΓ : ∀ γ ∈ Γ, StrFresh Z γ
  hΔ : ∀ δ ∈ Δ, δ.Fresh Z

/-- The usual syntactic eigen-string conditions (non-occurrence) imply `CutFresh`. -/
theorem CutFresh.of_syntactic {X Z : Nat} {t : NumTerm} {ψ : SigmaB0Form}
    {Γ : List SigmaB0Form} {Δ : List Sig11} (ht : t.hasStrVar Z = false)
    (hψ : Z = X ∨ ψ.hasStrVar Z = false) (hΓ : ∀ γ ∈ Γ, γ.hasStrVar Z = false)
    (hΔ : ∀ δ ∈ Δ, δ.hasStrVar Z = false) : CutFresh X Z t ψ Γ Δ :=
  ⟨StrFreshT.of_hasStrVar ht, hψ.imp id StrFresh.of_hasStrVar,
    fun γ hγ => StrFresh.of_hasStrVar (hΓ γ hγ), fun δ hδ => Sig11.Fresh.of_hasStrVar (hΔ δ hδ)⟩

/-- Unified free-cut-free sequent calculus `Γ ⟹ Δ` for Buss's second-order bounded arithmetic,
with `Σ^B_0` antecedents `Γ` and strict `Σ¹_1` succedents `Δ`:

* `ax`: every true `Σ^B_0` sequent (subsuming `2-BASIC`, the first-order rules, and
  `Σ^B_0`-induction of the bounded first-order base theory);
* structural rules, right negation of `Σ^B_0` formulas, `Σ^B_0`-cut, and `Σ¹_1`-cut with a fresh
  eigen-string;
* `exR`: `Σ^B_0`-comprehension, introducing `∃X ≤ t` from a `Σ^B_0`-definable string;
* `pind` (theory `u12` only): `Σ¹_1`-`PIND`, from `A(0)`, `A(y) ⟹ A(2y)` and `A(y) ⟹ A(2y+1)`
  infer `A(s)`;
* `ind` (theory `v12` only): `Σ¹_1`-`IND`, from `A(0)` and `A(y) ⟹ A(y+1)` infer `A(s)`. -/
inductive SOProof (T : Theory) : List SigmaB0Form → List Sig11 → Type where
  | ax {Γ : List SigmaB0Form} (φ : SigmaB0Form) (Δ : List Sig11) (h : Entails Γ φ) :
      SOProof T Γ (.s0 φ :: Δ)
  | weakL {Γ Γ' : List SigmaB0Form} {Δ : List Sig11} (h : ∀ γ ∈ Γ, γ ∈ Γ') :
      SOProof T Γ Δ → SOProof T Γ' Δ
  | weakR {Γ : List SigmaB0Form} {Δ : List Sig11} (δ : Sig11) :
      SOProof T Γ Δ → SOProof T Γ (δ :: Δ)
  | exchR {Γ : List SigmaB0Form} (Δ₁ : List Sig11) {Δ₂ : List Sig11} (δ₁ δ₂ : Sig11) :
      SOProof T Γ (Δ₁ ++ δ₁ :: δ₂ :: Δ₂) → SOProof T Γ (Δ₁ ++ δ₂ :: δ₁ :: Δ₂)
  | contrR {Γ : List SigmaB0Form} {Δ : List Sig11} (δ : Sig11) :
      SOProof T Γ (δ :: δ :: Δ) → SOProof T Γ (δ :: Δ)
  | negR {Γ : List SigmaB0Form} {Δ : List Sig11} (φ : SigmaB0Form) :
      SOProof T (φ :: Γ) Δ → SOProof T Γ (.s0 (.neg φ) :: Δ)
  | cutS0 {Γ : List SigmaB0Form} {Δ : List Sig11} (φ : SigmaB0Form) :
      SOProof T Γ (.s0 φ :: Δ) → SOProof T (φ :: Γ) Δ → SOProof T Γ Δ
  | exR {Γ : List SigmaB0Form} {Δ : List Sig11} (X : Nat) (F : SigmaB0StrDef) (φ : SigmaB0Form) :
      SOProof T Γ (.s0 (φ.substStr X F) :: Δ) → SOProof T Γ (.ex X F.lenTerm φ :: Δ)
  | cutS1 {Γ : List SigmaB0Form} {Δ : List Sig11} (X Z : Nat) (t : NumTerm) (ψ : SigmaB0Form)
      (hZ : CutFresh X Z t ψ Γ Δ) :
      SOProof T Γ (.ex X t ψ :: Δ) →
      SOProof T (.eq (.len Z) t :: ψ.substStr X (strVarDef Z) :: Γ) Δ →
      SOProof T Γ Δ
  | pind {Γ : List SigmaB0Form} (hT : T = .u12) (x y X : Nat) (t s : NumTerm) (φ : SigmaB0Form)
      (hf : IndFresh y X t s φ Γ) :
      SOProof T Γ [.ex X t (φ.substNum x .zero)] →
      SOProof T (.eq (.len X) t :: φ.substNum x (.var y) :: Γ)
        [.ex X t (φ.substNum x (numDbl y))] →
      SOProof T (.eq (.len X) t :: φ.substNum x (.var y) :: Γ)
        [.ex X t (φ.substNum x (numDbl1 y))] →
      SOProof T Γ [.ex X t (φ.substNum x s)]
  | ind {Γ : List SigmaB0Form} (hT : T = .v12) (x y X : Nat) (t s : NumTerm) (φ : SigmaB0Form)
      (hf : IndFresh y X t s φ Γ) :
      SOProof T Γ [.ex X t (φ.substNum x .zero)] →
      SOProof T (.eq (.len X) t :: φ.substNum x (.var y) :: Γ)
        [.ex X t (φ.substNum x (numSucc y))] →
      SOProof T Γ [.ex X t (φ.substNum x s)]

/-- Buss's `U¹₂`: bounded first-order base theory, `Σ^B_0`-comprehension, and `Σ¹_1`-`PIND`. -/
abbrev U12Proof := SOProof Theory.u12

/-- Buss's `V¹₂`: bounded first-order base theory, `Σ^B_0`-comprehension, and `Σ¹_1`-`IND`. -/
abbrev V12Proof := SOProof Theory.v12

/-! ## Section 4: Witness Programs and Witness Extraction -/

/-- Halving recursion on bit predicates: the state at `u > 0` is obtained from the state `g` at
`u / 2` by running `f₁` (even `u`) or `f₂` (odd `u`) with number variable `y := u / 2` and string
variable `X := tab n g`. -/
def hrecFn (n y X : Nat) (ρ : Nat → Nat) (σ : Nat → Word) (f₀ : Nat → Bool)
    (f₁ f₂ : (Nat → Nat) → (Nat → Word) → Nat → Bool) : Nat → Nat → Bool :=
  halfRec f₀ fun u g =>
    if u % 2 = 0 then f₁ (updateEnv ρ y (u / 2)) (updateEnv σ X (tab n g))
    else f₂ (updateEnv ρ y (u / 2)) (updateEnv σ X (tab n g))

/-- Successor recursion on bit predicates: the state at `z + 1` is obtained from the state `g` at
`z` by running `f₁` with number variable `y := z` and string variable `X := tab n g`. -/
def lrecFn (n y X : Nat) (ρ : Nat → Nat) (σ : Nat → Word) (f₀ : Nat → Bool)
    (f₁ : (Nat → Nat) → (Nat → Word) → Nat → Bool) : Nat → Nat → Bool
  | 0 => f₀
  | z + 1 => f₁ (updateEnv ρ y z) (updateEnv σ X (tab n (lrecFn n y X ρ σ f₀ f₁ z)))

/-- Witness programs: syntactic descriptions of bit predicates (bounded sets) built from
`Σ^B_0`-comprehension (`comp`), lazy string binding (`bind`), conditionals on bit `0` of a
condition program (`ite`), halving recursion (`hrec`), and successor recursion (`lrec`). -/
inductive SWit where
  | comp (v : Nat) (φ : SigmaB0Form)
  | bind (Y : Nat) (t : NumTerm) (W₁ W₂ : SWit)
  | ite (C W₁ W₂ : SWit)
  | hrec (y X : Nat) (t s : NumTerm) (b s0 s1 : SWit)
  | lrec (y X : Nat) (t s : NumTerm) (b st : SWit)

/-- Denotation of a witness program: the bit predicate it defines under `(ρ, σ)`. A string bound
by `bind`, `hrec`, or `lrec` with length term `t` denotes the table `tab (t.eval ρ σ) _`. -/
def SWit.sem : SWit → (Nat → Nat) → (Nat → Word) → Nat → Bool
  | .comp v φ, ρ, σ, i => satSigmaB0 (updateEnv ρ v i) σ φ
  | .bind Y t W₁ W₂, ρ, σ, i =>
      W₂.sem ρ (updateEnv σ Y (tab (t.eval ρ σ) fun j => W₁.sem ρ σ j)) i
  | .ite C W₁ W₂, ρ, σ, i => if C.sem ρ σ 0 then W₁.sem ρ σ i else W₂.sem ρ σ i
  | .hrec y X t s b s0 s1, ρ, σ, i =>
      hrecFn (t.eval ρ σ) y X ρ σ (fun j => b.sem ρ σ j) (fun ρ' σ' j => s0.sem ρ' σ' j)
        (fun ρ' σ' j => s1.sem ρ' σ' j) (s.eval ρ σ) i
  | .lrec y X t s b st, ρ, σ, i =>
      lrecFn (t.eval ρ σ) y X ρ σ (fun j => b.sem ρ σ j) (fun ρ' σ' j => st.sem ρ' σ' j)
        (s.eval ρ σ) i

/-- A conditional whose condition program holds at bit `0` denotes its first branch. -/
theorem sem_ite_true (C W₁ W₂ : SWit) (ρ : Nat → Nat) (σ : Nat → Word)
    (h : C.sem ρ σ 0 = true) : (SWit.ite C W₁ W₂).sem ρ σ = W₁.sem ρ σ := by
  funext i
  show (if C.sem ρ σ 0 = true then _ else _) = _
  rw [h]; rfl

/-- A conditional whose condition program fails at bit `0` denotes its second branch. -/
theorem sem_ite_false (C W₁ W₂ : SWit) (ρ : Nat → Nat) (σ : Nat → Word)
    (h : C.sem ρ σ 0 = false) : (SWit.ite C W₁ W₂).sem ρ σ = W₂.sem ρ σ := by
  funext i
  show (if C.sem ρ σ 0 = true then _ else _) = _
  rw [h]; rfl

/-- Condition program deciding a `Σ^B_0` formula `c` (at every bit index). -/
def condOf (c : SigmaB0Form) : SWit := .comp (c.maxVar + 1) c

/-- The condition program `condOf c` denotes the truth value of `c`. -/
theorem sem_condOf (c : SigmaB0Form) (ρ : Nat → Nat) (σ : Nat → Word) (i : Nat) :
    (condOf c).sem ρ σ i = satSigmaB0 ρ σ c :=
  sat_update_fresh (c.maxVar + 1) i ρ σ c (Nat.lt_succ_self _)

/-- Condition program testing whether the candidate `w` witnesses `∃X ≤ t, φ`. -/
def testOf (X : Nat) (t : NumTerm) (w : SWit) (φ : SigmaB0Form) : SWit := .bind X t w (condOf φ)

/-- The test program `testOf X t w φ` denotes the truth of `φ` with `X` bound to the table of
`w`. -/
theorem sem_testOf (X : Nat) (t : NumTerm) (w : SWit) (φ : SigmaB0Form) (ρ : Nat → Nat)
    (σ : Nat → Word) (i : Nat) :
    (testOf X t w φ).sem ρ σ i =
      satSigmaB0 ρ (updateEnv σ X (tab (t.eval ρ σ) (w.sem ρ σ))) φ :=
  sem_condOf φ ρ _ i

/-- Tuple of witness programs, one for every existential formula of a strict `Σ¹_1` cedent. -/
def WitList : List Sig11 → Type
  | [] => PUnit
  | .s0 _ :: Δ => WitList Δ
  | .ex _ _ _ :: Δ => SWit × WitList Δ

/-- A witness tuple `W` satisfies the cedent `Δ` under `(ρ, σ)`: some `Σ^B_0` member is true or
some existential member is witnessed by the table of its program. -/
def satWit (ρ : Nat → Nat) (σ : Nat → Word) : (Δ : List Sig11) → WitList Δ → Prop
  | [], _ => False
  | .s0 φ :: Δ, W => satSigmaB0 ρ σ φ = true ∨ satWit ρ σ Δ W
  | .ex X t φ :: Δ, (w, W) =>
      satSigmaB0 ρ (updateEnv σ X (tab (t.eval ρ σ) (w.sem ρ σ))) φ = true ∨ satWit ρ σ Δ W

/-- Default witness program (the empty set). -/
def dfltWit : SWit := .comp 0 (.const false)

/-- Default witness tuple for an arbitrary cedent. -/
def WitList.dflt : (Δ : List Sig11) → WitList Δ
  | [] => PUnit.unit
  | .s0 _ :: Δ => WitList.dflt Δ
  | .ex _ _ _ :: Δ => (dfltWit, WitList.dflt Δ)

/-- Apply a program transformer to every component of a witness tuple. -/
def WitList.map (f : SWit → SWit) : (Δ : List Sig11) → WitList Δ → WitList Δ
  | [], W => W
  | .s0 _ :: Δ, W => WitList.map f Δ W
  | .ex _ _ _ :: Δ, (w, W) => (f w, WitList.map f Δ W)

/-- Combine two witness tuples for the same cedent componentwise. -/
def WitList.zip (f : SWit → SWit → SWit) : (Δ : List Sig11) → WitList Δ → WitList Δ → WitList Δ
  | [], W, _ => W
  | .s0 _ :: Δ, W₁, W₂ => WitList.zip f Δ W₁ W₂
  | .ex _ _ _ :: Δ, (w₁, W₁), (w₂, W₂) => (f w₁ w₂, WitList.zip f Δ W₁ W₂)

/-- Witness transport for right weakening. -/
def WitList.weak : (δ : Sig11) → {Δ : List Sig11} → WitList Δ → WitList (δ :: Δ)
  | .s0 _, _, W => W
  | .ex _ _ _, _, W => (dfltWit, W)

/-- Witness transport for right contraction: keep the first candidate if it passes its test. -/
def WitList.contr : (δ : Sig11) → {Δ : List Sig11} → WitList (δ :: δ :: Δ) → WitList (δ :: Δ)
  | .s0 _, _, W => W
  | .ex X t φ, _, (w₁, w₂, W) => (.ite (testOf X t w₁ φ) w₁ w₂, W)

/-- Witness transport for exchanging the two leading formulas of a cedent. -/
def WitList.swapHead : (δ₁ δ₂ : Sig11) → {Δ : List Sig11} →
    WitList (δ₁ :: δ₂ :: Δ) → WitList (δ₂ :: δ₁ :: Δ)
  | .s0 _, .s0 _, _, W => W
  | .s0 _, .ex _ _ _, _, W => W
  | .ex _ _ _, .s0 _, _, W => W
  | .ex _ _ _, .ex _ _ _, _, (w₁, w₂, W) => (w₂, w₁, W)

/-- Witness transport for right exchange below a prefix `Δ₁`. -/
def WitList.swap : (Δ₁ : List Sig11) → {Δ₂ : List Sig11} → (δ₁ δ₂ : Sig11) →
    WitList (Δ₁ ++ δ₁ :: δ₂ :: Δ₂) → WitList (Δ₁ ++ δ₂ :: δ₁ :: Δ₂)
  | [], _, δ₁, δ₂, W => WitList.swapHead δ₁ δ₂ W
  | .s0 _ :: Δ₁, _, δ₁, δ₂, W => WitList.swap Δ₁ δ₁ δ₂ W
  | .ex _ _ _ :: Δ₁, _, δ₁, δ₂, (w, W) => (w, WitList.swap Δ₁ δ₁ δ₂ W)

/-- The leading witness program of a cedent starting with an existential formula. -/
def WitList.head {X : Nat} {t : NumTerm} {φ : SigmaB0Form} {Δ : List Sig11}
    (W : WitList (.ex X t φ :: Δ)) : SWit :=
  match W with
  | (w, _) => w

/-- The remaining witness tuple of a cedent starting with an existential formula. -/
def WitList.tail {X : Nat} {t : NumTerm} {φ : SigmaB0Form} {Δ : List Sig11}
    (W : WitList (.ex X t φ :: Δ)) : WitList Δ :=
  match W with
  | (_, W') => W'

/-- Drop a leading `Σ^B_0` formula (which carries no witness) from a witness tuple. -/
def WitList.dropS0 {φ : SigmaB0Form} {Δ : List Sig11} (W : WitList (.s0 φ :: Δ)) : WitList Δ := W

/-- Prepend a leading `Σ^B_0` formula (which carries no witness) to a witness tuple. -/
def WitList.consS0 (φ : SigmaB0Form) {Δ : List Sig11} (W : WitList Δ) : WitList (.s0 φ :: Δ) := W

/-- Prepend a witness program for a leading existential formula. -/
def WitList.consEx (X : Nat) (t : NumTerm) (φ : SigmaB0Form) {Δ : List Sig11} (w : SWit)
    (W : WitList Δ) : WitList (.ex X t φ :: Δ) := (w, W)

/-- **Witness extraction.** Every derivation `Γ ⟹ Δ` yields a tuple of witness programs for the
existential formulas of `Δ`: comprehension becomes `comp`, cuts become tested conditionals over
lazily bound cut witnesses, `Σ¹_1`-`PIND` becomes halving recursion, and `Σ¹_1`-`IND` becomes
successor recursion. -/
def extract {T : Theory} {Γ : List SigmaB0Form} {Δ : List Sig11} : SOProof T Γ Δ → WitList Δ
  | .ax _ Δ _ => WitList.dflt Δ
  | .weakL _ q => extract q
  | .weakR δ q => WitList.weak δ (extract q)
  | .exchR Δ₁ δ₁ δ₂ q => WitList.swap Δ₁ δ₁ δ₂ (extract q)
  | .contrR δ q => WitList.contr δ (extract q)
  | .negR φ q => WitList.consS0 (.neg φ) (extract q)
  | @SOProof.cutS0 _ _ Δ φ q₁ q₂ =>
      WitList.zip (SWit.ite (condOf φ)) Δ (extract q₂) (extract q₁).dropS0
  | .exR X F φ q => WitList.consEx X F.lenTerm φ (SWit.comp F.bitVar F.bitForm) (extract q).dropS0
  | @SOProof.cutS1 _ _ Δ X Z t ψ _ q₁ q₂ =>
      WitList.zip (SWit.ite (testOf X t (extract q₁).head ψ)) Δ
        (WitList.map (SWit.bind Z t (extract q₁).head) Δ (extract q₂)) (extract q₁).tail
  | .pind _ x y X t s φ _ q₀ q₁ q₂ =>
      WitList.consEx X t (φ.substNum x s)
        (SWit.hrec y X t s (extract q₀).head (extract q₁).head (extract q₂).head) PUnit.unit
  | .ind _ x y X t s φ _ q₀ q₁ =>
      WitList.consEx X t (φ.substNum x s)
        (SWit.lrec y X t s (extract q₀).head (extract q₁).head) PUnit.unit

/-- Right weakening preserves witnessed satisfaction. -/
theorem satWit_weak (ρ : Nat → Nat) (σ : Nat → Word) (δ : Sig11) {Δ : List Sig11} (W : WitList Δ)
    (h : satWit ρ σ Δ W) : satWit ρ σ (δ :: Δ) (WitList.weak δ W) := by
  cases δ with
  | s0 φ => exact Or.inr h
  | ex X t φ => exact Or.inr h

/-- Exchanging the two leading formulas preserves witnessed satisfaction. -/
theorem satWit_swapHead (ρ : Nat → Nat) (σ : Nat → Word) (δ₁ δ₂ : Sig11) {Δ : List Sig11}
    (W : WitList (δ₁ :: δ₂ :: Δ)) (h : satWit ρ σ (δ₁ :: δ₂ :: Δ) W) :
    satWit ρ σ (δ₂ :: δ₁ :: Δ) (WitList.swapHead δ₁ δ₂ W) := by
  cases δ₁ with
  | s0 φ₁ =>
    cases δ₂ with
    | s0 φ₂ =>
      rcases h with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    | ex X₂ t₂ φ₂ =>
      rcases h with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  | ex X₁ t₁ φ₁ =>
    cases δ₂ with
    | s0 φ₂ =>
      rcases h with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    | ex X₂ t₂ φ₂ =>
      rcases h with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

/-- Right exchange below a prefix preserves witnessed satisfaction. -/
theorem satWit_swap (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (Δ₁ : List Sig11) {Δ₂ : List Sig11} (δ₁ δ₂ : Sig11) (W : WitList (Δ₁ ++ δ₁ :: δ₂ :: Δ₂)),
      satWit ρ σ (Δ₁ ++ δ₁ :: δ₂ :: Δ₂) W →
      satWit ρ σ (Δ₁ ++ δ₂ :: δ₁ :: Δ₂) (WitList.swap Δ₁ δ₁ δ₂ W)
  | [], _, δ₁, δ₂, W, h => satWit_swapHead ρ σ δ₁ δ₂ W h
  | .s0 _ :: Δ₁, _, δ₁, δ₂, W, h => by
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (satWit_swap ρ σ Δ₁ δ₁ δ₂ W h)
  | .ex _ _ _ :: Δ₁, _, δ₁, δ₂, W, h => by
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (satWit_swap ρ σ Δ₁ δ₁ δ₂ W.2 h)

/-- Right contraction preserves witnessed satisfaction. -/
theorem satWit_contr (ρ : Nat → Nat) (σ : Nat → Word) (δ : Sig11) {Δ : List Sig11}
    (W : WitList (δ :: δ :: Δ)) (h : satWit ρ σ (δ :: δ :: Δ) W) :
    satWit ρ σ (δ :: Δ) (WitList.contr δ W) := by
  cases δ with
  | s0 φ =>
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h
  | ex X t φ =>
    cases hc : (testOf X t W.1 φ).sem ρ σ 0 with
    | true =>
      refine Or.inl ?_
      show satSigmaB0 ρ (updateEnv σ X (tab (t.eval ρ σ)
        ((SWit.ite (testOf X t W.1 φ) W.1 W.2.1).sem ρ σ))) φ = true
      rw [sem_ite_true _ _ _ ρ σ hc, ← sem_testOf X t W.1 φ ρ σ 0]
      exact hc
    | false =>
      rcases h with h | h | h
      · rw [sem_testOf] at hc
        rw [hc] at h
        cases h
      · refine Or.inl ?_
        show satSigmaB0 ρ (updateEnv σ X (tab (t.eval ρ σ)
          ((SWit.ite (testOf X t W.1 φ) W.1 W.2.1).sem ρ σ))) φ = true
        rw [sem_ite_false _ _ _ ρ σ hc]
        exact h
      · exact Or.inr h

/-- A componentwise conditional whose condition holds is satisfied as soon as its first argument
is. -/
theorem satWit_zip_ite_true (ρ : Nat → Nat) (σ : Nat → Word) (C : SWit)
    (hc : C.sem ρ σ 0 = true) :
    ∀ (Δ : List Sig11) (W₁ W₂ : WitList Δ), satWit ρ σ Δ W₁ →
      satWit ρ σ Δ (WitList.zip (SWit.ite C) Δ W₁ W₂)
  | [], _, _, h => h
  | .s0 _ :: Δ, W₁, W₂, h => by
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (satWit_zip_ite_true ρ σ C hc Δ W₁ W₂ h)
  | .ex X t φ :: Δ, W₁, W₂, h => by
      rcases h with h | h
      · refine Or.inl ?_
        show satSigmaB0 ρ (updateEnv σ X (tab (t.eval ρ σ)
          ((SWit.ite C W₁.1 W₂.1).sem ρ σ))) φ = true
        rw [sem_ite_true _ _ _ ρ σ hc]
        exact h
      · exact Or.inr (satWit_zip_ite_true ρ σ C hc Δ W₁.2 W₂.2 h)

/-- A componentwise conditional whose condition fails is satisfied as soon as its second argument
is. -/
theorem satWit_zip_ite_false (ρ : Nat → Nat) (σ : Nat → Word) (C : SWit)
    (hc : C.sem ρ σ 0 = false) :
    ∀ (Δ : List Sig11) (W₁ W₂ : WitList Δ), satWit ρ σ Δ W₂ →
      satWit ρ σ Δ (WitList.zip (SWit.ite C) Δ W₁ W₂)
  | [], _, _, h => h.elim
  | .s0 _ :: Δ, W₁, W₂, h => by
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (satWit_zip_ite_false ρ σ C hc Δ W₁ W₂ h)
  | .ex X t φ :: Δ, W₁, W₂, h => by
      rcases h with h | h
      · refine Or.inl ?_
        show satSigmaB0 ρ (updateEnv σ X (tab (t.eval ρ σ)
          ((SWit.ite C W₁.1 W₂.1).sem ρ σ))) φ = true
        rw [sem_ite_false _ _ _ ρ σ hc]
        exact h
      · exact Or.inr (satWit_zip_ite_false ρ σ C hc Δ W₁.2 W₂.2 h)

/-- Witnesses computed with a fresh eigen-string `Z` bound to a cut witness remain witnesses after
the binding is internalized by `SWit.bind`. -/
theorem satWit_map_bind (ρ : Nat → Nat) (σ : Nat → Word) (Z : Nat) (t : NumTerm) (w₀ : SWit) :
    ∀ (Δ : List Sig11) (W : WitList Δ), (∀ δ ∈ Δ, δ.Fresh Z) →
      satWit ρ (updateEnv σ Z (tab (t.eval ρ σ) (w₀.sem ρ σ))) Δ W →
      satWit ρ σ Δ (WitList.map (SWit.bind Z t w₀) Δ W)
  | [], _, _, h => h
  | .s0 φ :: Δ, W, hΔ, h => by
      have hφ : StrFresh Z φ := hΔ _ List.mem_cons_self
      rcases h with h | h
      · exact Or.inl (by rw [hφ ρ σ _] at h; exact h)
      · exact Or.inr
          (satWit_map_bind ρ σ Z t w₀ Δ W (fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)) h)
  | .ex X t' φ :: Δ, W, hΔ, h => by
      have hf : X ≠ Z ∧ StrFreshT Z t' ∧ StrFresh Z φ := hΔ _ List.mem_cons_self
      rcases h with h | h
      · refine Or.inl ?_
        rw [hf.2.1 ρ σ _, updateEnv_comm σ _ _ (Ne.symm hf.1), hf.2.2 ρ _ _] at h
        exact h
      · exact Or.inr
          (satWit_map_bind ρ σ Z t w₀ Δ W.2 (fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)) h)

/-- Unfolding of `hrecFn` at `0`. -/
theorem hrecFn_zero (n y X : Nat) (ρ : Nat → Nat) (σ : Nat → Word) (f₀ : Nat → Bool)
    (f₁ f₂ : (Nat → Nat) → (Nat → Word) → Nat → Bool) : hrecFn n y X ρ σ f₀ f₁ f₂ 0 = f₀ :=
  halfRec_zero _ _

/-- Unfolding of `hrecFn` at an even positive argument. -/
theorem hrecFn_even (n y X : Nat) (ρ : Nat → Nat) (σ : Nat → Word) (f₀ : Nat → Bool)
    (f₁ f₂ : (Nat → Nat) → (Nat → Word) → Nat → Bool) (u : Nat) (hu : 0 < u) (he : u % 2 = 0) :
    hrecFn n y X ρ σ f₀ f₁ f₂ u =
      f₁ (updateEnv ρ y (u / 2)) (updateEnv σ X (tab n (hrecFn n y X ρ σ f₀ f₁ f₂ (u / 2)))) := by
  show halfRec _ _ u = _
  rw [halfRec_pos _ _ u hu]
  simp only [he, ite_true]
  rfl

/-- Unfolding of `hrecFn` at an odd argument. -/
theorem hrecFn_odd (n y X : Nat) (ρ : Nat → Nat) (σ : Nat → Word) (f₀ : Nat → Bool)
    (f₁ f₂ : (Nat → Nat) → (Nat → Word) → Nat → Bool) (u : Nat) (ho : u % 2 = 1) :
    hrecFn n y X ρ σ f₀ f₁ f₂ u =
      f₂ (updateEnv ρ y (u / 2)) (updateEnv σ X (tab n (hrecFn n y X ρ σ f₀ f₁ f₂ (u / 2)))) := by
  have hu : 0 < u := by omega
  have hne : ¬ u % 2 = 0 := by omega
  show halfRec _ _ u = _
  rw [halfRec_pos _ _ u hu]
  simp only [hne, ite_false]
  rfl

/-- The premises of an induction inference hold in the environment obtained by setting the number
eigenvariable to `p` and the eigen-string to a table `tab n g` witnessing the induction formula
at `p`. -/
theorem ind_premise_holds {y X : Nat} {t s : NumTerm} {φ : SigmaB0Form} {Γ : List SigmaB0Form}
    (hf : IndFresh y X t s φ Γ) (x p : Nat) (g : Nat → Bool) (ρ : Nat → Nat) (σ : Nat → Word)
    (hΓ : ∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true)
    (hp : satSigmaB0 (updateEnv ρ x p) (updateEnv σ X (tab (t.eval ρ σ) g)) φ = true) :
    ∀ γ ∈ (SigmaB0Form.eq (.len X) t :: φ.substNum x (.var y) :: Γ),
      satSigmaB0 (updateEnv ρ y p) (updateEnv σ X (tab (t.eval ρ σ) g)) γ = true := by
  intro γ hγ
  rcases List.mem_cons.mp hγ with rfl | hγ
  · have h1 : t.eval (updateEnv ρ y p) (updateEnv σ X (tab (t.eval ρ σ) g)) = t.eval ρ σ := by
      rw [hf.htX]; exact hf.ht ρ _ p
    simp [satSigmaB0, NumTerm.eval, NumTerm.evalLen] 
    exact h1.symm
  · rcases List.mem_cons.mp hγ with rfl | hγ
    · rw [sat_substNum_fresh x y p (.var y) φ ρ _ hf.hφ]
      simpa [NumTerm.eval, NumTerm.evalLen] using hp
    · rw [hf.hΓ γ hγ ρ _ p, hf.hΓX γ hγ ρ σ _]
      exact hΓ γ hγ

/-- **Correctness of witness extraction.** If `Γ` holds under `(ρ, σ)`, the extracted witness
tuple satisfies `Δ` under `(ρ, σ)`. -/
theorem extract_spec {T : Theory} {Γ : List SigmaB0Form} {Δ : List Sig11} (q : SOProof T Γ Δ) :
    ∀ (ρ : Nat → Nat) (σ : Nat → Word), (∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) →
      satWit ρ σ Δ (extract q) := by
  induction q with
  | ax φ Δ h => intro ρ σ hΓ; exact Or.inl (h ρ σ hΓ)
  | weakL h q ih => intro ρ σ hΓ; exact ih ρ σ fun γ hγ => hΓ γ (h γ hγ)
  | weakR δ q ih => intro ρ σ hΓ; exact satWit_weak ρ σ δ _ (ih ρ σ hΓ)
  | exchR Δ₁ δ₁ δ₂ q ih => intro ρ σ hΓ; exact satWit_swap ρ σ Δ₁ δ₁ δ₂ _ (ih ρ σ hΓ)
  | contrR δ q ih => intro ρ σ hΓ; exact satWit_contr ρ σ δ _ (ih ρ σ hΓ)
  | negR φ q ih =>
    intro ρ σ hΓ
    cases hc : satSigmaB0 ρ σ φ with
    | true =>
      refine Or.inr (ih ρ σ ?_)
      intro γ hγ
      rcases List.mem_cons.mp hγ with rfl | hγ
      · exact hc
      · exact hΓ γ hγ
    | false =>
      refine Or.inl ?_
      show (!satSigmaB0 ρ σ φ) = true
      rw [hc]; rfl
  | @cutS0 Γ Δ φ q₁ q₂ ih₁ ih₂ =>
    intro ρ σ hΓ
    cases hc : satSigmaB0 ρ σ φ with
    | true =>
      refine satWit_zip_ite_true ρ σ _ (by rw [sem_condOf]; exact hc) Δ _ _ (ih₂ ρ σ ?_)
      intro γ hγ
      rcases List.mem_cons.mp hγ with rfl | hγ
      · exact hc
      · exact hΓ γ hγ
    | false =>
      refine satWit_zip_ite_false ρ σ _ (by rw [sem_condOf]; exact hc) Δ _ _ ?_
      rcases ih₁ ρ σ hΓ with h | h
      · rw [hc] at h; cases h
      · exact h
  | exR X F φ q ih =>
    intro ρ σ hΓ
    rcases ih ρ σ hΓ with h | h
    · refine Or.inl ?_
      rw [satSigmaB0_substStr] at h
      exact h
    · exact Or.inr h
  | @cutS1 Γ Δ X Z t ψ hZ q₁ q₂ ih₁ ih₂ =>
    intro ρ σ hΓ
    cases hc : (testOf X t (extract q₁).head ψ).sem ρ σ 0 with
    | true =>
      refine satWit_zip_ite_true ρ σ _ hc Δ _ _ ?_
      refine satWit_map_bind ρ σ Z t _ Δ _ hZ.hΔ (ih₂ ρ _ ?_)
      rw [sem_testOf] at hc
      intro γ hγ
      rcases List.mem_cons.mp hγ with rfl | hγ
      · have h1 := hZ.ht ρ σ (tab (t.eval ρ σ) ((extract q₁).head.sem ρ σ))
        simp [satSigmaB0, NumTerm.eval, NumTerm.evalLen]
        exact h1.symm
      · rcases List.mem_cons.mp hγ with rfl | hγ
        · rw [satSigmaB0_substStr, strVarDef_eval, updateEnv_same]
          rcases hZ.hψ with rfl | hψ
          · rw [updateEnv_idem]; exact hc
          · by_cases hZX : Z = X
            · subst hZX; rw [updateEnv_idem]; exact hc
            · rw [updateEnv_comm σ _ _ hZX, hψ ρ _ _]; exact hc
        · rw [hZ.hΓ γ hγ ρ σ _]; exact hΓ γ hγ
    | false =>
      refine satWit_zip_ite_false ρ σ _ hc Δ _ _ ?_
      rcases ih₁ ρ σ hΓ with h | h
      · rw [sem_testOf] at hc
        exact absurd (h.symm.trans hc) (by decide)
      · exact h
  | @pind Γ hT x y X t s φ hf q₀ q₁ q₂ ih₀ ih₁ ih₂ =>
    intro ρ σ hΓ
    refine Or.inl ?_
    have key : ∀ u, satSigmaB0 (updateEnv ρ x u) (updateEnv σ X (tab (t.eval ρ σ)
        (hrecFn (t.eval ρ σ) y X ρ σ ((extract q₀).head.sem ρ σ) (extract q₁).head.sem
          (extract q₂).head.sem u))) φ = true := by
      refine half_induction ?_ ?_
      · rw [hrecFn_zero]
        rcases ih₀ ρ σ hΓ with h | h
        · rw [satSigmaB0_substNum] at h; exact h
        · exact h.elim
      · intro u hu ihu
        have hprem := ind_premise_holds hf x (u / 2) _ ρ σ hΓ ihu
        have ht : t.eval (updateEnv ρ y (u / 2)) (updateEnv σ X (tab (t.eval ρ σ)
            (hrecFn (t.eval ρ σ) y X ρ σ ((extract q₀).head.sem ρ σ) (extract q₁).head.sem
              (extract q₂).head.sem (u / 2)))) = t.eval ρ σ := by
          rw [hf.htX]; exact hf.ht ρ _ _
        rcases Nat.mod_two_eq_zero_or_one u with he | ho
        · rcases ih₁ _ _ hprem with h | h
          · rw [ht, updateEnv_idem, sat_substNum_fresh x y (u / 2) (numDbl y) φ ρ _ hf.hφ,
              numDbl_eval, updateEnv_same, show u / 2 + u / 2 = u by omega] at h
            rw [hrecFn_even _ _ _ _ _ _ _ _ u hu he]
            exact h
          · exact h.elim
        · rcases ih₂ _ _ hprem with h | h
          · rw [ht, updateEnv_idem, sat_substNum_fresh x y (u / 2) (numDbl1 y) φ ρ _ hf.hφ,
              numDbl1_eval, updateEnv_same, show u / 2 + u / 2 + 1 = u by omega] at h
            rw [hrecFn_odd _ _ _ _ _ _ _ _ u ho]
            exact h
          · exact h.elim
    show satSigmaB0 ρ (updateEnv σ X (tab (t.eval ρ σ) (hrecFn (t.eval ρ σ) y X ρ σ
      ((extract q₀).head.sem ρ σ) (extract q₁).head.sem (extract q₂).head.sem (s.eval ρ σ))))
      (φ.substNum x s) = true
    rw [satSigmaB0_substNum, hf.hsX]
    exact key (s.eval ρ σ)
  | @ind Γ hT x y X t s φ hf q₀ q₁ ih₀ ih₁ =>
    intro ρ σ hΓ
    refine Or.inl ?_
    have key : ∀ u, satSigmaB0 (updateEnv ρ x u) (updateEnv σ X (tab (t.eval ρ σ)
        (lrecFn (t.eval ρ σ) y X ρ σ ((extract q₀).head.sem ρ σ) (extract q₁).head.sem u))) φ
          = true := by
      intro u
      induction u with
      | zero =>
        rcases ih₀ ρ σ hΓ with h | h
        · rw [satSigmaB0_substNum] at h; exact h
        · exact h.elim
      | succ u ihu =>
        have hprem := ind_premise_holds hf x u _ ρ σ hΓ ihu
        have ht : t.eval (updateEnv ρ y u) (updateEnv σ X (tab (t.eval ρ σ)
            (lrecFn (t.eval ρ σ) y X ρ σ ((extract q₀).head.sem ρ σ) (extract q₁).head.sem u)))
              = t.eval ρ σ := by
          rw [hf.htX]; exact hf.ht ρ _ _
        rcases ih₁ _ _ hprem with h | h
        · rw [ht, updateEnv_idem, sat_substNum_fresh x y u (numSucc y) φ ρ _ hf.hφ,
            numSucc_eval, updateEnv_same] at h
          exact h
        · exact h.elim
    show satSigmaB0 ρ (updateEnv σ X (tab (t.eval ρ σ) (lrecFn (t.eval ρ σ) y X ρ σ
      ((extract q₀).head.sem ρ σ) (extract q₁).head.sem (s.eval ρ σ)))) (φ.substNum x s) = true
    rw [satSigmaB0_substNum, hf.hsX]
    exact key (s.eval ρ σ)

/-- A witnessed cedent contains a formula that is true in the standard model. -/
theorem satWit_sound (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (Δ : List Sig11) (W : WitList Δ), satWit ρ σ Δ W → ∃ δ ∈ Δ, δ.Sat ρ σ
  | [], _, h => h.elim
  | .s0 φ :: Δ, W, h => by
      rcases h with h | h
      · exact ⟨.s0 φ, List.mem_cons_self, h⟩
      · obtain ⟨δ, hδ, hs⟩ := satWit_sound ρ σ Δ W h
        exact ⟨δ, List.mem_cons_of_mem _ hδ, hs⟩
  | .ex X t φ :: Δ, W, h => by
      rcases h with h | h
      · exact ⟨.ex X t φ, List.mem_cons_self, tab (t.eval ρ σ) (W.1.sem ρ σ), tab_length _ _, h⟩
      · obtain ⟨δ, hδ, hs⟩ := satWit_sound ρ σ Δ W.2 h
        exact ⟨δ, List.mem_cons_of_mem _ hδ, hs⟩

/-- **Soundness of the unified calculus.** Every derivable sequent `Γ ⟹ Δ` is valid in the
standard two-sorted model: whenever `Γ` holds, some member of `Δ` holds. -/
theorem soProof_sound {T : Theory} {Γ : List SigmaB0Form} {Δ : List Sig11} (q : SOProof T Γ Δ)
    (ρ : Nat → Nat) (σ : Nat → Word) (hΓ : ∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) :
    ∃ δ ∈ Δ, SOSat ρ σ δ.toSO :=
  satWit_sound ρ σ Δ _ (extract_spec q ρ σ hΓ)

/-- **Soundness of `U¹₂`.** -/
theorem u12_sound {Γ : List SigmaB0Form} {Δ : List Sig11} (q : U12Proof Γ Δ)
    (ρ : Nat → Nat) (σ : Nat → Word) (hΓ : ∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) :
    ∃ δ ∈ Δ, SOSat ρ σ δ.toSO :=
  soProof_sound q ρ σ hΓ

/-- **Soundness of `V¹₂`.** -/
theorem v12_sound {Γ : List SigmaB0Form} {Δ : List Sig11} (q : V12Proof Γ Δ)
    (ρ : Nat → Nat) (σ : Nat → Word) (hΓ : ∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) :
    ∃ δ ∈ Δ, SOSat ρ σ δ.toSO :=
  soProof_sound q ρ σ hΓ

/-! ## Section 5: Lazy Depth-Bounded Bit Evaluation (the `PSPACE` Evaluator) -/

/-- Lazy string environment of the depth-bounded evaluator: each string variable carries its
length and a bit oracle taking the remaining recursion depth and a bit index. -/
structure LEnv where
  len : Nat → Nat
  bit : Nat → Nat → Nat → Option Bool

/-- The lazy environment of explicitly given input strings (answering every query at once). -/
def LEnv.ofWords (σ : Nat → Word) : LEnv where
  len := fun X => (σ X).length
  bit := fun X _ i => some (OracleCircuit.lookup (σ X) i)

/-- Bind string variable `Y` to a lazily evaluated string of length `n` with bit oracle `f`. -/
def LEnv.push (E : LEnv) (Y n : Nat) (f : Nat → Nat → Option Bool) : LEnv where
  len := updateEnv E.len Y n
  bit := updateEnv E.bit Y f

/-- The lazy environment `E` represents the string assignment `σ` whenever at least `D` units of
recursion depth remain: lengths agree and every in-range bit query returns the correct bit. -/
def LEnv.OK (E : LEnv) (D : Nat) (σ : Nat → Word) : Prop :=
  E.len = (fun X => (σ X).length) ∧
    ∀ X d i, D ≤ d → i < E.len X → E.bit X d i = some (OracleCircuit.lookup (σ X) i)

/-- The environment of explicit input strings represents them at every depth. -/
theorem LEnv.ofWords_OK (σ : Nat → Word) : (LEnv.ofWords σ).OK 0 σ :=
  ⟨rfl, fun _ _ _ _ _ => rfl⟩

/-- Pushing a correct lazy string onto a correct lazy environment yields a correct environment
for the correspondingly updated string assignment. -/
theorem LEnv.OK.push {E : LEnv} {D : Nat} {σ : Nat → Word} (hE : E.OK D σ) {D' : Nat}
    (hD : D ≤ D') (Y n : Nat) (f : Nat → Nat → Option Bool) (g : Nat → Bool)
    (hf : ∀ d j, D' ≤ d → j < n → f d j = some (g j)) :
    (E.push Y n f).OK D' (updateEnv σ Y (tab n g)) := by
  refine ⟨?_, fun X d i hd hi => ?_⟩
  · show updateEnv E.len Y n = _
    rw [lens_update, tab_length, hE.1]
  · by_cases hX : X = Y
    · subst hX
      have hi' : i < n := by
        have h1 : (E.push X n f).len X = n := updateEnv_same _ _ _
        rw [h1] at hi; exact hi
      show updateEnv E.bit X f X d i = _
      rw [updateEnv_same, updateEnv_same, lookup_tab, decide_eq_true hi', Bool.true_and]
      exact hf d i hd hi'
    · have hi' : i < E.len X := by
        have h1 : (E.push Y n f).len X = E.len X := updateEnv_ne _ _ hX
        rw [h1] at hi; exact hi
      show updateEnv E.bit Y f X d i = _
      rw [updateEnv_ne _ _ hX, updateEnv_ne _ _ hX]
      exact hE.2 X d i (Nat.le_trans hD hd) hi'

/-- Lengths of a pushed environment stay below a bound dominating the old lengths and the new
length. -/
theorem LEnv.push_len_le (E : LEnv) (Y n : Nat) (f : Nat → Nat → Option Bool) (b : Nat)
    (hL : ∀ X, E.len X ≤ b) (hn : n ≤ b) : ∀ X, (E.push Y n f).len X ≤ b := by
  intro X
  by_cases hX : X = Y
  · subst hX
    show updateEnv E.len X n X ≤ b
    rw [updateEnv_same]; exact hn
  · show updateEnv E.len Y n X ≤ b
    rw [updateEnv_ne _ _ hX]; exact hL X

/-- Under a correct lazy environment, `NumTerm.eval` is evaluation against the lazy lengths. -/
theorem eval_eq_evalLen {E : LEnv} {D : Nat} {σ : Nat → Word} (hE : E.OK D σ) (t : NumTerm)
    (ρ : Nat → Nat) : t.eval ρ σ = t.evalLen ρ E.len := by
  rw [hE.1]; rfl

/-- Register-bounded term evaluation: the value of `t`, or failure if it does not fit below the
register bound `B`. -/
def tmO (B : Nat) (ρ L : Nat → Nat) (t : NumTerm) : Option Nat :=
  if t.evalLen ρ L < B then some (t.evalLen ρ L) else none

/-- Register-bounded term evaluation succeeds when the value is below the register bound. -/
theorem tmO_eq (B : Nat) (ρ L : Nat → Nat) (t : NumTerm) (h : t.evalLen ρ L < B) :
    tmO B ρ L t = some (t.evalLen ρ L) := by
  simp [tmO, h]

/-- Iterative bounded universal quantifier over possibly failing bit computations. -/
def allO : Nat → (Nat → Option Bool) → Option Bool
  | 0, _ => some true
  | n + 1, f => (allO n f).bind fun a => (f n).map fun b => a && b

/-- Iterative bounded existential quantifier over possibly failing bit computations. -/
def anyO : Nat → (Nat → Option Bool) → Option Bool
  | 0, _ => some false
  | n + 1, f => (anyO n f).bind fun a => (f n).map fun b => a || b

/-- `allO` computes `List.all` over `List.range n` when every iteration succeeds. -/
theorem allO_spec (g : Nat → Bool) : ∀ (n : Nat) (f : Nat → Option Bool),
    (∀ i, i < n → f i = some (g i)) → allO n f = some ((List.range n).all g)
  | 0, _, _ => rfl
  | n + 1, f, h => by
      rw [allO, allO_spec g n f fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]
      simp [List.range_succ, List.all_append]

/-- `anyO` computes `List.any` over `List.range n` when every iteration succeeds. -/
theorem anyO_spec (g : Nat → Bool) : ∀ (n : Nat) (f : Nat → Option Bool),
    (∀ i, i < n → f i = some (g i)) → anyO n f = some ((List.range n).any g)
  | 0, _, _ => rfl
  | n + 1, f, h => by
      rw [anyO, anyO_spec g n f fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]
      simp [List.range_succ, List.any_append]

/-- Register- and depth-bounded evaluation of a `Σ^B_0` formula against a lazy environment:
every number register must stay below `B`, bounded quantifiers are evaluated by iteration, and
every string bit query is delegated to the environment with remaining depth `d`. -/
def satO (B d : Nat) (E : LEnv) : SigmaB0Form → (Nat → Nat) → Option Bool
  | .eq t₁ t₂, ρ =>
      (tmO B ρ E.len t₁).bind fun a => (tmO B ρ E.len t₂).map fun b => decide (a = b)
  | .le t₁ t₂, ρ =>
      (tmO B ρ E.len t₁).bind fun a => (tmO B ρ E.len t₂).map fun b => decide (a ≤ b)
  | .lt t₁ t₂, ρ =>
      (tmO B ρ E.len t₁).bind fun a => (tmO B ρ E.len t₂).map fun b => decide (a < b)
  | .mem t X, ρ =>
      (tmO B ρ E.len t).bind fun i => if i < E.len X then E.bit X d i else some false
  | .const b, _ => some b
  | .neg φ, ρ => (satO B d E φ ρ).map not
  | .and φ ψ, ρ => (satO B d E φ ρ).bind fun a => (satO B d E ψ ρ).map fun b => a && b
  | .or φ ψ, ρ => (satO B d E φ ρ).bind fun a => (satO B d E ψ ρ).map fun b => a || b
  | .bAll x b φ, ρ =>
      (tmO B ρ E.len b).bind fun n => allO n fun i => satO B d E φ (updateEnv ρ x i)
  | .bEx x b φ, ρ =>
      (tmO B ρ E.len b).bind fun n => anyO n fun i => satO B d E φ (updateEnv ρ x i)

/-- Magnitude exponent of a `Σ^B_0` formula: if all inputs are below `2 ^ e`, every number
arising while evaluating `φ` is at most `2 ^ (e * φ.bitExp)`. -/
def bitExp : SigmaB0Form → Nat
  | .eq t₁ t₂ | .le t₁ t₂ | .lt t₁ t₂ => max t₁.polyExp t₂.polyExp
  | .mem t _ => t.polyExp
  | .const _ => 1
  | .neg φ => bitExp φ
  | .and φ ψ | .or φ ψ => max (bitExp φ) (bitExp ψ)
  | .bAll _ b φ | .bEx _ b φ => b.polyExp * bitExp φ

/-- The magnitude exponent of a formula is positive. -/
theorem bitExp_pos : ∀ φ : SigmaB0Form, 1 ≤ bitExp φ
  | .eq t₁ _ | .le t₁ _ | .lt t₁ _ => Nat.le_trans (NumTerm.polyExp_pos t₁) (Nat.le_max_left _ _)
  | .mem t _ => NumTerm.polyExp_pos t
  | .const _ => Nat.le_refl 1
  | .neg φ => bitExp_pos φ
  | .and φ _ | .or φ _ => Nat.le_trans (bitExp_pos φ) (Nat.le_max_left _ _)
  | .bAll _ b φ | .bEx _ b φ => Nat.mul_pos (NumTerm.polyExp_pos b) (bitExp_pos φ)

/-- Monotonicity of powers of two in the exponent. -/
theorem two_pow_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

/-- Polynomial growth in bit length: if all inputs are at most `2 ^ e` (with `e ≥ 1`), the value
of a number term `t` is at most `2 ^ (e * t.polyExp)`. -/
theorem evalLen_le_two_pow (e : Nat) (he : 1 ≤ e) (ρ L : Nat → Nat) (hρ : ∀ x, ρ x ≤ 2 ^ e)
    (hL : ∀ X, L X ≤ 2 ^ e) (t : NumTerm) : t.evalLen ρ L ≤ 2 ^ (e * t.polyExp) := by
  have h2 : 2 ≤ 2 ^ e := two_pow_le (a := 1) he
  have h := NumTerm.evalLen_le_pow (2 ^ e) h2 ρ L hρ hL t
  rw [← Nat.pow_mul] at h
  exact h

/-- Bit lookup beyond the end of a word returns `false`. -/
theorem lookup_ge (w : Word) (i : Nat) (h : w.length ≤ i) : OracleCircuit.lookup w i = false := by
  simp [OracleCircuit.lookup, List.getElem?_eq_none h]

/-- Updating one variable by a value below a bound keeps a bounded number assignment bounded. -/
theorem updateEnv_le (ρ : Nat → Nat) (x v b : Nat) (hρ : ∀ z, ρ z ≤ b) (hv : v ≤ b) :
    ∀ z, updateEnv ρ x v z ≤ b := by
  intro z
  by_cases hz : z = x
  · subst hz; rw [updateEnv_same]; exact hv
  · rw [updateEnv_ne _ _ hz]; exact hρ z

/-- **Correctness of register-bounded formula evaluation.** If all inputs are at most `2 ^ e`,
the register bound exceeds `2 ^ (e * bitExp φ)`, and the lazy environment is correct at the
available depth, then `satO` returns the truth value of `φ`. -/
theorem satO_spec (B d D : Nat) (E : LEnv) (σ : Nat → Word) (hE : E.OK D σ) (hd : D ≤ d)
    (φ : SigmaB0Form) : ∀ (e : Nat) (ρ : Nat → Nat), 1 ≤ e → (∀ x, ρ x ≤ 2 ^ e) →
      (∀ X, E.len X ≤ 2 ^ e) → 2 ^ (e * bitExp φ) < B →
      satO B d E φ ρ = some (satSigmaB0 ρ σ φ) := by
  have atom : ∀ (t₁ t₂ : NumTerm) (e : Nat) (ρ : Nat → Nat), 1 ≤ e → (∀ x, ρ x ≤ 2 ^ e) →
      (∀ X, E.len X ≤ 2 ^ e) → 2 ^ (e * max t₁.polyExp t₂.polyExp) < B →
      t₁.evalLen ρ E.len < B ∧ t₂.evalLen ρ E.len < B := by
    intro t₁ t₂ e ρ he hρ hL hB
    exact ⟨Nat.lt_of_le_of_lt (Nat.le_trans (evalLen_le_two_pow e he ρ _ hρ hL t₁)
        (two_pow_le (Nat.mul_le_mul_left e (Nat.le_max_left _ _)))) hB,
      Nat.lt_of_le_of_lt (Nat.le_trans (evalLen_le_two_pow e he ρ _ hρ hL t₂)
        (two_pow_le (Nat.mul_le_mul_left e (Nat.le_max_right _ _)))) hB⟩
  induction φ with
  | eq t₁ t₂ =>
    intro e ρ he hρ hL hB
    obtain ⟨h1, h2⟩ := atom t₁ t₂ e ρ he hρ hL hB
    rw [satO, tmO_eq _ _ _ _ h1, tmO_eq _ _ _ _ h2]
    show some (decide (t₁.evalLen ρ E.len = t₂.evalLen ρ E.len)) =
      some (decide (t₁.eval ρ σ = t₂.eval ρ σ))
    rw [eval_eq_evalLen hE, eval_eq_evalLen hE]
  | le t₁ t₂ =>
    intro e ρ he hρ hL hB
    obtain ⟨h1, h2⟩ := atom t₁ t₂ e ρ he hρ hL hB
    rw [satO, tmO_eq _ _ _ _ h1, tmO_eq _ _ _ _ h2]
    show some (decide (t₁.evalLen ρ E.len ≤ t₂.evalLen ρ E.len)) =
      some (decide (t₁.eval ρ σ ≤ t₂.eval ρ σ))
    rw [eval_eq_evalLen hE, eval_eq_evalLen hE]
  | lt t₁ t₂ =>
    intro e ρ he hρ hL hB
    obtain ⟨h1, h2⟩ := atom t₁ t₂ e ρ he hρ hL hB
    rw [satO, tmO_eq _ _ _ _ h1, tmO_eq _ _ _ _ h2]
    show some (decide (t₁.evalLen ρ E.len < t₂.evalLen ρ E.len)) =
      some (decide (t₁.eval ρ σ < t₂.eval ρ σ))
    rw [eval_eq_evalLen hE, eval_eq_evalLen hE]
  | mem t X =>
    intro e ρ he hρ hL hB
    have h1 : t.evalLen ρ E.len < B :=
      Nat.lt_of_le_of_lt (evalLen_le_two_pow e he ρ _ hρ hL t) hB
    rw [satO, tmO_eq _ _ _ _ h1]
    show (if t.evalLen ρ E.len < E.len X then E.bit X d (t.evalLen ρ E.len) else some false) =
      some (OracleCircuit.lookup (σ X) (t.eval ρ σ))
    rw [eval_eq_evalLen hE]
    by_cases hi : t.evalLen ρ E.len < E.len X
    · simp only [hi, ite_true]
      exact hE.2 X d _ hd hi
    · simp only [hi, ite_false]
      have hlen : (σ X).length ≤ t.evalLen ρ E.len := by
        have h3 : E.len X = (σ X).length := congrFun hE.1 X
        rw [← h3]; exact Nat.le_of_not_lt hi
      rw [lookup_ge _ _ hlen]
  | const b => intro e ρ _ _ _ _; rfl
  | neg φ ih =>
    intro e ρ he hρ hL hB
    rw [satO, ih e ρ he hρ hL hB]; rfl
  | and φ ψ ihφ ihψ =>
    intro e ρ he hρ hL hB
    rw [satO, ihφ e ρ he hρ hL (Nat.lt_of_le_of_lt
        (two_pow_le (Nat.mul_le_mul_left e (Nat.le_max_left _ _))) hB),
      ihψ e ρ he hρ hL (Nat.lt_of_le_of_lt
        (two_pow_le (Nat.mul_le_mul_left e (Nat.le_max_right _ _))) hB)]
    rfl
  | or φ ψ ihφ ihψ =>
    intro e ρ he hρ hL hB
    rw [satO, ihφ e ρ he hρ hL (Nat.lt_of_le_of_lt
        (two_pow_le (Nat.mul_le_mul_left e (Nat.le_max_left _ _))) hB),
      ihψ e ρ he hρ hL (Nat.lt_of_le_of_lt
        (two_pow_le (Nat.mul_le_mul_left e (Nat.le_max_right _ _))) hB)]
    rfl
  | bAll x b φ ih =>
    intro e ρ he hρ hL hB
    have hpe := NumTerm.polyExp_pos b
    have hb : b.evalLen ρ E.len ≤ 2 ^ (e * b.polyExp) := evalLen_le_two_pow e he ρ _ hρ hL b
    have hB' : 2 ^ (e * b.polyExp * bitExp φ) < B := by rw [Nat.mul_assoc]; exact hB
    have hbB : b.evalLen ρ E.len < B := Nat.lt_of_le_of_lt
      (Nat.le_trans hb (two_pow_le (Nat.le_mul_of_pos_right _ (bitExp_pos φ)))) hB'
    have hee : 2 ^ e ≤ 2 ^ (e * b.polyExp) := two_pow_le (Nat.le_mul_of_pos_right e hpe)
    rw [satO, tmO_eq _ _ _ _ hbB]
    show allO (b.evalLen ρ E.len) (fun i => satO B d E φ (updateEnv ρ x i)) =
      some ((List.range (b.eval ρ σ)).all fun i => satSigmaB0 (updateEnv ρ x i) σ φ)
    rw [eval_eq_evalLen hE]
    exact allO_spec _ _ _ fun i hi => ih (e * b.polyExp) (updateEnv ρ x i)
      (Nat.le_trans he (Nat.le_mul_of_pos_right e hpe))
      (updateEnv_le ρ x i _ (fun z => Nat.le_trans (hρ z) hee) (Nat.le_trans (Nat.le_of_lt hi) hb))
      (fun X => Nat.le_trans (hL X) hee) hB'
  | bEx x b φ ih =>
    intro e ρ he hρ hL hB
    have hpe := NumTerm.polyExp_pos b
    have hb : b.evalLen ρ E.len ≤ 2 ^ (e * b.polyExp) := evalLen_le_two_pow e he ρ _ hρ hL b
    have hB' : 2 ^ (e * b.polyExp * bitExp φ) < B := by rw [Nat.mul_assoc]; exact hB
    have hbB : b.evalLen ρ E.len < B := Nat.lt_of_le_of_lt
      (Nat.le_trans hb (two_pow_le (Nat.le_mul_of_pos_right _ (bitExp_pos φ)))) hB'
    have hee : 2 ^ e ≤ 2 ^ (e * b.polyExp) := two_pow_le (Nat.le_mul_of_pos_right e hpe)
    rw [satO, tmO_eq _ _ _ _ hbB]
    show anyO (b.evalLen ρ E.len) (fun i => satO B d E φ (updateEnv ρ x i)) =
      some ((List.range (b.eval ρ σ)).any fun i => satSigmaB0 (updateEnv ρ x i) σ φ)
    rw [eval_eq_evalLen hE]
    exact anyO_spec _ _ _ fun i hi => ih (e * b.polyExp) (updateEnv ρ x i)
      (Nat.le_trans he (Nat.le_mul_of_pos_right e hpe))
      (updateEnv_le ρ x i _ (fun z => Nat.le_trans (hρ z) hee) (Nat.le_trans (Nat.le_of_lt hi) hb))
      (fun X => Nat.le_trans (hL X) hee) hB'

/-- Lazy halving recursion of the depth-bounded evaluator: the bit oracle of the state at `u > 0`
runs the even or odd step program against the lazily pushed state at `u / 2`. -/
def hrecO (n y X : Nat) (ρ : Nat → Nat) (E : LEnv) (f₀ : Nat → Nat → Option Bool)
    (f₁ f₂ : (Nat → Nat) → LEnv → Nat → Nat → Option Bool) : Nat → Nat → Nat → Option Bool :=
  halfRec f₀ fun u g =>
    if u % 2 = 0 then f₁ (updateEnv ρ y (u / 2)) (E.push X n g)
    else f₂ (updateEnv ρ y (u / 2)) (E.push X n g)

/-- Lazy successor recursion of the depth-bounded evaluator. -/
def lrecO (n y X : Nat) (ρ : Nat → Nat) (E : LEnv) (f₀ : Nat → Nat → Option Bool)
    (f₁ : (Nat → Nat) → LEnv → Nat → Nat → Option Bool) : Nat → Nat → Nat → Option Bool
  | 0 => f₀
  | z + 1 => f₁ (updateEnv ρ y z) (E.push X n (lrecO n y X ρ E f₀ f₁ z))

/-- Unfolding of `hrecO` at `0`. -/
theorem hrecO_zero (n y X : Nat) (ρ : Nat → Nat) (E : LEnv) (f₀ : Nat → Nat → Option Bool)
    (f₁ f₂ : (Nat → Nat) → LEnv → Nat → Nat → Option Bool) : hrecO n y X ρ E f₀ f₁ f₂ 0 = f₀ :=
  halfRec_zero _ _

/-- Unfolding of `hrecO` at an even positive argument. -/
theorem hrecO_even (n y X : Nat) (ρ : Nat → Nat) (E : LEnv) (f₀ : Nat → Nat → Option Bool)
    (f₁ f₂ : (Nat → Nat) → LEnv → Nat → Nat → Option Bool) (u : Nat) (hu : 0 < u)
    (he : u % 2 = 0) :
    hrecO n y X ρ E f₀ f₁ f₂ u =
      f₁ (updateEnv ρ y (u / 2)) (E.push X n (hrecO n y X ρ E f₀ f₁ f₂ (u / 2))) := by
  show halfRec _ _ u = _
  rw [halfRec_pos _ _ u hu]
  simp only [he, ite_true]
  rfl

/-- Unfolding of `hrecO` at an odd argument. -/
theorem hrecO_odd (n y X : Nat) (ρ : Nat → Nat) (E : LEnv) (f₀ : Nat → Nat → Option Bool)
    (f₁ f₂ : (Nat → Nat) → LEnv → Nat → Nat → Option Bool) (u : Nat) (ho : u % 2 = 1) :
    hrecO n y X ρ E f₀ f₁ f₂ u =
      f₂ (updateEnv ρ y (u / 2)) (E.push X n (hrecO n y X ρ E f₀ f₁ f₂ (u / 2))) := by
  have hu : 0 < u := by omega
  have hne : ¬ u % 2 = 0 := by omega
  show halfRec _ _ u = _
  rw [halfRec_pos _ _ u hu]
  simp only [hne, ite_false]
  rfl

/-- **Depth analysis of lazy halving recursion.** If the base oracle is correct from depth `D`
and each step oracle is correct with `M` units of depth on top of its pushed state, then the
state at `u` is correct from depth `D + |u| * M`. -/
theorem hrecO_spec (n y X : Nat) (ρ : Nat → Nat) (σ : Nat → Word) (E : LEnv) (D M U bnd : Nat)
    (f₀ : Nat → Bool) (f₁ f₂ : (Nat → Nat) → (Nat → Word) → Nat → Bool)
    (g₀ : Nat → Nat → Option Bool) (g₁ g₂ : (Nat → Nat) → LEnv → Nat → Nat → Option Bool)
    (hn : n ≤ bnd)
    (h₀ : ∀ d j, D ≤ d → j ≤ bnd → g₀ d j = some (f₀ j))
    (h₁ : ∀ (p D' : Nat) (g : Nat → Nat → Option Bool) (f : Nat → Bool) (d j : Nat), p ≤ U →
      D ≤ D' → (∀ d₂ j₂, D' ≤ d₂ → j₂ < n → g d₂ j₂ = some (f j₂)) → D' + M ≤ d → j ≤ bnd →
      g₁ (updateEnv ρ y p) (E.push X n g) d j =
        some (f₁ (updateEnv ρ y p) (updateEnv σ X (tab n f)) j))
    (h₂ : ∀ (p D' : Nat) (g : Nat → Nat → Option Bool) (f : Nat → Bool) (d j : Nat), p ≤ U →
      D ≤ D' → (∀ d₂ j₂, D' ≤ d₂ → j₂ < n → g d₂ j₂ = some (f j₂)) → D' + M ≤ d → j ≤ bnd →
      g₂ (updateEnv ρ y p) (E.push X n g) d j =
        some (f₂ (updateEnv ρ y p) (updateEnv σ X (tab n f)) j)) :
    ∀ u, u ≤ U → ∀ d j, D + blen u * M ≤ d → j ≤ bnd →
      hrecO n y X ρ E g₀ g₁ g₂ u d j = some (hrecFn n y X ρ σ f₀ f₁ f₂ u j) := by
  refine half_induction ?_ ?_
  · intro _ d j hd hj
    rw [hrecO_zero, hrecFn_zero]
    refine h₀ d j ?_ hj
    rw [blen_zero, Nat.zero_mul, Nat.add_zero] at hd
    exact hd
  · intro u hu ih hle d j hd hj
    have hp : u / 2 ≤ U := Nat.le_trans (Nat.div_le_self u 2) hle
    have hbl : blen u * M = blen (u / 2) * M + M := by
      rw [blen_pos u hu, Nat.add_mul, Nat.one_mul]
    have hprev : ∀ d₂ j₂, D + blen (u / 2) * M ≤ d₂ → j₂ < n →
        hrecO n y X ρ E g₀ g₁ g₂ (u / 2) d₂ j₂ = some (hrecFn n y X ρ σ f₀ f₁ f₂ (u / 2) j₂) :=
      fun d₂ j₂ hd₂ hj₂ => ih hp d₂ j₂ hd₂ (Nat.le_trans (Nat.le_of_lt hj₂) hn)
    have hd' : D + blen (u / 2) * M + M ≤ d := by rw [hbl] at hd; omega
    rcases Nat.mod_two_eq_zero_or_one u with he | ho
    · rw [hrecO_even n y X ρ E g₀ g₁ g₂ u hu he, hrecFn_even n y X ρ σ f₀ f₁ f₂ u hu he]
      exact h₁ (u / 2) (D + blen (u / 2) * M) _ _ d j hp (Nat.le_add_right _ _) hprev hd' hj
    · rw [hrecO_odd n y X ρ E g₀ g₁ g₂ u ho, hrecFn_odd n y X ρ σ f₀ f₁ f₂ u ho]
      exact h₂ (u / 2) (D + blen (u / 2) * M) _ _ d j hp (Nat.le_add_right _ _) hprev hd' hj

/-- **The lazy depth- and register-bounded bit evaluator.** `W.bitAt B d ρ E i` computes bit `i`
of the witness program `W` using recursion depth at most `d` (every nested call decrements `d`)
and number registers below `B`; it returns `none` if either budget is exceeded. Strings bound by
`bind`, `hrec`, and `lrec` are never materialized: they are pushed as lazy bit oracles. -/
def SWit.bitAt (B : Nat) : SWit → Nat → (Nat → Nat) → LEnv → Nat → Option Bool
  | _, 0, _, _, _ => none
  | .comp v φ, d + 1, ρ, E, i => if i < B then satO B d E φ (updateEnv ρ v i) else none
  | .bind Y t W₁ W₂, d + 1, ρ, E, i =>
      (tmO B ρ E.len t).bind fun n =>
        W₂.bitAt B d ρ (E.push Y n fun d' j => W₁.bitAt B d' ρ E j) i
  | .ite C W₁ W₂, d + 1, ρ, E, i =>
      (C.bitAt B d ρ E 0).bind fun c => if c then W₁.bitAt B d ρ E i else W₂.bitAt B d ρ E i
  | .hrec y X t s b s0 s1, d + 1, ρ, E, i =>
      (tmO B ρ E.len t).bind fun n => (tmO B ρ E.len s).bind fun u =>
        hrecO n y X ρ E (fun d' j => b.bitAt B d' ρ E j) (fun ρ' E' d' j => s0.bitAt B d' ρ' E' j)
          (fun ρ' E' d' j => s1.bitAt B d' ρ' E' j) u d i
  | .lrec y X t s b st, d + 1, ρ, E, i =>
      (tmO B ρ E.len t).bind fun n => (tmO B ρ E.len s).bind fun u =>
        lrecO n y X ρ E (fun d' j => b.bitAt B d' ρ E j) (fun ρ' E' d' j => st.bitAt B d' ρ' E' j)
          u d i

/-- Witness programs without successor recursion (the programs extracted from `U¹₂` proofs). -/
def SWit.noLrec : SWit → Bool
  | .comp _ _ => true
  | .bind _ _ W₁ W₂ => W₁.noLrec && W₂.noLrec
  | .ite C W₁ W₂ => C.noLrec && (W₁.noLrec && W₂.noLrec)
  | .hrec _ _ _ _ b s0 s1 => b.noLrec && (s0.noLrec && s1.noLrec)
  | .lrec _ _ _ _ _ _ => false

/-- Magnitude exponent of a witness program: if all inputs are at most `2 ^ e`, every number
register used while evaluating `W` stays at most `2 ^ (e * W.mexp)`. -/
def SWit.mexp : SWit → Nat
  | .comp _ φ => bitExp φ
  | .bind _ t W₁ W₂ => t.polyExp * max W₁.mexp W₂.mexp
  | .ite C W₁ W₂ => max C.mexp (max W₁.mexp W₂.mexp)
  | .hrec _ _ t s b s0 s1 => max t.polyExp s.polyExp * max b.mexp (max s0.mexp s1.mexp)
  | .lrec _ _ t s b st => max t.polyExp s.polyExp * max b.mexp st.mexp

/-- The magnitude exponent of a witness program is positive. -/
theorem SWit.mexp_pos : ∀ W : SWit, 1 ≤ W.mexp
  | .comp _ φ => bitExp_pos φ
  | .bind _ t W₁ _ =>
      Nat.mul_pos (NumTerm.polyExp_pos t) (Nat.le_trans (SWit.mexp_pos W₁) (Nat.le_max_left _ _))
  | .ite C _ _ => Nat.le_trans (SWit.mexp_pos C) (Nat.le_max_left _ _)
  | .hrec _ _ t _ b _ _ =>
      Nat.mul_pos (Nat.le_trans (NumTerm.polyExp_pos t) (Nat.le_max_left _ _))
        (Nat.le_trans (SWit.mexp_pos b) (Nat.le_max_left _ _))
  | .lrec _ _ t _ b _ =>
      Nat.mul_pos (Nat.le_trans (NumTerm.polyExp_pos t) (Nat.le_max_left _ _))
        (Nat.le_trans (SWit.mexp_pos b) (Nat.le_max_left _ _))

/-- Recursion depth needed by the lazy evaluator on `W` when all inputs are at most `2 ^ e`:
bindings add the depths of their parts, and halving recursion multiplies the step depth by the
binary length `e * s.polyExp + 1` of the induction bound. -/
def SWit.dep : SWit → Nat → Nat
  | .comp _ _, _ => 1
  | .bind _ t W₁ W₂, e => 1 + W₁.dep (e * t.polyExp) + W₂.dep (e * t.polyExp)
  | .ite C W₁ W₂, e => 1 + max (C.dep e) (max (W₁.dep e) (W₂.dep e))
  | .hrec _ _ t s b s0 s1, e =>
      1 + b.dep (e * max t.polyExp s.polyExp) +
        (e * s.polyExp + 1) *
          max (s0.dep (e * max t.polyExp s.polyExp)) (s1.dep (e * max t.polyExp s.polyExp))
  | .lrec _ _ _ _ _ _, _ => 0

/-- **Correctness and resource bound of the lazy evaluator (`U¹₂` programs).** For a program
without successor recursion, inputs at most `2 ^ e`, a register bound above `2 ^ (e * W.mexp)`,
and `W.dep e` units of depth on top of the environment's own requirement `D`, the evaluator
returns the correct bit. -/
theorem bitAt_spec (B : Nat) (W : SWit) : W.noLrec = true →
    ∀ (e D d : Nat) (ρ : Nat → Nat) (σ : Nat → Word) (E : LEnv) (i : Nat),
      1 ≤ e → (∀ x, ρ x ≤ 2 ^ e) → (∀ X, E.len X ≤ 2 ^ e) → E.OK D σ → i ≤ 2 ^ e →
      2 ^ (e * W.mexp) < B → D + W.dep e ≤ d →
      W.bitAt B d ρ E i = some (W.sem ρ σ i) := by
  induction W with
  | comp v φ =>
    intro _ e D d ρ σ E i he hρ hL hE hi hB hd
    have hd' : D + 1 ≤ d := hd
    have hB' : 2 ^ (e * bitExp φ) < B := hB
    cases d with
    | zero => omega
    | succ d =>
      have hiB : i < B := Nat.lt_of_le_of_lt
        (Nat.le_trans hi (two_pow_le (Nat.le_mul_of_pos_right e (bitExp_pos φ)))) hB'
      show (if i < B then satO B d E φ (updateEnv ρ v i) else none) =
        some (satSigmaB0 (updateEnv ρ v i) σ φ)
      simp only [hiB, ite_true]
      exact satO_spec B d D E σ hE (by omega) φ e _ he (updateEnv_le ρ v i _ hρ hi) hL hB'
  | bind Y t W₁ W₂ ih₁ ih₂ =>
    intro hn e D d ρ σ E i he hρ hL hE hi hB hd
    simp only [SWit.noLrec, Bool.and_eq_true] at hn
    have hd' : D + (1 + W₁.dep (e * t.polyExp) + W₂.dep (e * t.polyExp)) ≤ d := hd
    have hB' : 2 ^ (e * (t.polyExp * max W₁.mexp W₂.mexp)) < B := hB
    cases d with
    | zero => omega
    | succ d =>
      have hpe := NumTerm.polyExp_pos t
      have he₁ : 1 ≤ e * t.polyExp := Nat.le_trans he (Nat.le_mul_of_pos_right e hpe)
      have hee : 2 ^ e ≤ 2 ^ (e * t.polyExp) := two_pow_le (Nat.le_mul_of_pos_right e hpe)
      have hn_le : t.evalLen ρ E.len ≤ 2 ^ (e * t.polyExp) :=
        evalLen_le_two_pow e he ρ _ hρ hL t
      have hB₁ : 2 ^ (e * t.polyExp * W₁.mexp) < B := Nat.lt_of_le_of_lt (two_pow_le (by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left e (Nat.mul_le_mul_left _ (Nat.le_max_left _ _)))) hB'
      have hB₂ : 2 ^ (e * t.polyExp * W₂.mexp) < B := Nat.lt_of_le_of_lt (two_pow_le (by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left e (Nat.mul_le_mul_left _ (Nat.le_max_right _ _)))) hB'
      have hnB : t.evalLen ρ E.len < B := Nat.lt_of_le_of_lt
        (Nat.le_trans hn_le (two_pow_le (Nat.le_mul_of_pos_right _ (SWit.mexp_pos W₁)))) hB₁
      show (tmO B ρ E.len t).bind (fun n =>
          W₂.bitAt B d ρ (E.push Y n fun d' j => W₁.bitAt B d' ρ E j) i) =
        some (W₂.sem ρ (updateEnv σ Y (tab (t.eval ρ σ) fun j => W₁.sem ρ σ j)) i)
      rw [tmO_eq _ _ _ _ hnB, eval_eq_evalLen hE]
      refine ih₂ hn.2 (e * t.polyExp) (D + W₁.dep (e * t.polyExp)) d ρ _ _ i he₁
        (fun x => Nat.le_trans (hρ x) hee)
        (LEnv.push_len_le E Y _ _ _ (fun X => Nat.le_trans (hL X) hee) hn_le) ?_
        (Nat.le_trans hi hee) hB₂ (by omega)
      refine hE.push (Nat.le_add_right _ _) Y _ _ _ fun d' j hd'' hj => ?_
      exact ih₁ hn.1 (e * t.polyExp) D d' ρ σ E j he₁ (fun x => Nat.le_trans (hρ x) hee)
        (fun X => Nat.le_trans (hL X) hee) hE (Nat.le_trans (Nat.le_of_lt hj) hn_le) hB₁ hd''
  | ite C W₁ W₂ ihC ih₁ ih₂ =>
    intro hn e D d ρ σ E i he hρ hL hE hi hB hd
    simp only [SWit.noLrec, Bool.and_eq_true] at hn
    have hd' : D + (1 + max (C.dep e) (max (W₁.dep e) (W₂.dep e))) ≤ d := hd
    have hB' : 2 ^ (e * max C.mexp (max W₁.mexp W₂.mexp)) < B := hB
    cases d with
    | zero => omega
    | succ d =>
      have hBC : 2 ^ (e * C.mexp) < B := Nat.lt_of_le_of_lt
        (two_pow_le (Nat.mul_le_mul_left e (Nat.le_max_left _ _))) hB'
      have hB₁ : 2 ^ (e * W₁.mexp) < B := Nat.lt_of_le_of_lt (two_pow_le (Nat.mul_le_mul_left e
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))) hB'
      have hB₂ : 2 ^ (e * W₂.mexp) < B := Nat.lt_of_le_of_lt (two_pow_le (Nat.mul_le_mul_left e
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))) hB'
      have hC := ihC hn.1 e D d ρ σ E 0 he hρ hL hE (Nat.zero_le _) hBC (by omega)
      show (C.bitAt B d ρ E 0).bind (fun c =>
          if c then W₁.bitAt B d ρ E i else W₂.bitAt B d ρ E i) =
        some (if C.sem ρ σ 0 = true then W₁.sem ρ σ i else W₂.sem ρ σ i)
      rw [hC]
      show (if C.sem ρ σ 0 = true then W₁.bitAt B d ρ E i else W₂.bitAt B d ρ E i) = _
      cases C.sem ρ σ 0 with
      | true => exact ih₁ hn.2.1 e D d ρ σ E i he hρ hL hE hi hB₁ (by omega)
      | false => exact ih₂ hn.2.2 e D d ρ σ E i he hρ hL hE hi hB₂ (by omega)
  | hrec y X t s b s0 s1 ihb ih0 ih1 =>
    intro hn e D d ρ σ E i he hρ hL hE hi hB hd
    simp only [SWit.noLrec, Bool.and_eq_true] at hn
    have hd' : D + (1 + b.dep (e * max t.polyExp s.polyExp) + (e * s.polyExp + 1) *
        max (s0.dep (e * max t.polyExp s.polyExp)) (s1.dep (e * max t.polyExp s.polyExp))) ≤ d :=
      hd
    have hB' : 2 ^ (e * (max t.polyExp s.polyExp * max b.mexp (max s0.mexp s1.mexp))) < B := hB
    cases d with
    | zero => omega
    | succ d =>
      have hm : 1 ≤ max t.polyExp s.polyExp :=
        Nat.le_trans (NumTerm.polyExp_pos t) (Nat.le_max_left _ _)
      have he₁ : 1 ≤ e * max t.polyExp s.polyExp :=
        Nat.le_trans he (Nat.le_mul_of_pos_right e hm)
      have hee : 2 ^ e ≤ 2 ^ (e * max t.polyExp s.polyExp) :=
        two_pow_le (Nat.le_mul_of_pos_right e hm)
      have hn_le : t.evalLen ρ E.len ≤ 2 ^ (e * max t.polyExp s.polyExp) :=
        Nat.le_trans (evalLen_le_two_pow e he ρ _ hρ hL t)
          (two_pow_le (Nat.mul_le_mul_left e (Nat.le_max_left _ _)))
      have hu_le0 : s.evalLen ρ E.len ≤ 2 ^ (e * s.polyExp) :=
        evalLen_le_two_pow e he ρ _ hρ hL s
      have hss : 2 ^ (e * s.polyExp) ≤ 2 ^ (e * max t.polyExp s.polyExp) :=
        two_pow_le (Nat.mul_le_mul_left e (Nat.le_max_right _ _))
      have hBb : 2 ^ (e * max t.polyExp s.polyExp * b.mexp) < B :=
        Nat.lt_of_le_of_lt (two_pow_le (by
          rw [Nat.mul_assoc]
          exact Nat.mul_le_mul_left e (Nat.mul_le_mul_left _ (Nat.le_max_left _ _)))) hB'
      have hB0 : 2 ^ (e * max t.polyExp s.polyExp * s0.mexp) < B :=
        Nat.lt_of_le_of_lt (two_pow_le (by
          rw [Nat.mul_assoc]
          exact Nat.mul_le_mul_left e (Nat.mul_le_mul_left _
            (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))) hB'
      have hB1 : 2 ^ (e * max t.polyExp s.polyExp * s1.mexp) < B :=
        Nat.lt_of_le_of_lt (two_pow_le (by
          rw [Nat.mul_assoc]
          exact Nat.mul_le_mul_left e (Nat.mul_le_mul_left _
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))) hB'
      have hbig : 2 ^ (e * max t.polyExp s.polyExp) < B := Nat.lt_of_le_of_lt
        (two_pow_le (Nat.le_mul_of_pos_right _ (SWit.mexp_pos b))) hBb
      have hnB : t.evalLen ρ E.len < B := Nat.lt_of_le_of_lt hn_le hbig
      have huB : s.evalLen ρ E.len < B :=
        Nat.lt_of_le_of_lt (Nat.le_trans hu_le0 hss) hbig
      have hρ₁ : ∀ x, ρ x ≤ 2 ^ (e * max t.polyExp s.polyExp) :=
        fun x => Nat.le_trans (hρ x) hee
      have hL₁ : ∀ Z, E.len Z ≤ 2 ^ (e * max t.polyExp s.polyExp) :=
        fun Z => Nat.le_trans (hL Z) hee
      have key := hrecO_spec (t.evalLen ρ E.len) y X ρ σ E
        (D + b.dep (e * max t.polyExp s.polyExp))
        (max (s0.dep (e * max t.polyExp s.polyExp)) (s1.dep (e * max t.polyExp s.polyExp)))
        (2 ^ (e * s.polyExp)) (2 ^ (e * max t.polyExp s.polyExp))
        (fun j => b.sem ρ σ j) (fun ρ' σ' j => s0.sem ρ' σ' j) (fun ρ' σ' j => s1.sem ρ' σ' j)
        (fun d' j => b.bitAt B d' ρ E j) (fun ρ' E' d' j => s0.bitAt B d' ρ' E' j)
        (fun ρ' E' d' j => s1.bitAt B d' ρ' E' j) hn_le
        (fun d' j hd'' hj => ihb hn.1 _ D d' ρ σ E j he₁ hρ₁ hL₁ hE hj hBb hd'')
        (fun p D' g f d' j hp hDD' hg hd'' hj => ih0 hn.2.1 _ D' d' _ _ _ j he₁
          (updateEnv_le ρ y p _ hρ₁ (Nat.le_trans hp hss))
          (LEnv.push_len_le E X _ g _ hL₁ hn_le)
          (hE.push (Nat.le_trans (Nat.le_add_right D _) hDD') X _ g f hg) hj hB0 (by omega))
        (fun p D' g f d' j hp hDD' hg hd'' hj => ih1 hn.2.2 _ D' d' _ _ _ j he₁
          (updateEnv_le ρ y p _ hρ₁ (Nat.le_trans hp hss))
          (LEnv.push_len_le E X _ g _ hL₁ hn_le)
          (hE.push (Nat.le_trans (Nat.le_add_right D _) hDD') X _ g f hg) hj hB1 (by omega))
      have hbl : blen (s.evalLen ρ E.len) ≤ e * s.polyExp + 1 := blen_le_of_le_pow _ _ hu_le0
      have hmul := Nat.mul_le_mul_right
        (max (s0.dep (e * max t.polyExp s.polyExp)) (s1.dep (e * max t.polyExp s.polyExp))) hbl
      show (tmO B ρ E.len t).bind (fun n => (tmO B ρ E.len s).bind fun u =>
          hrecO n y X ρ E (fun d' j => b.bitAt B d' ρ E j)
            (fun ρ' E' d' j => s0.bitAt B d' ρ' E' j) (fun ρ' E' d' j => s1.bitAt B d' ρ' E' j)
            u d i) =
        some (hrecFn (t.eval ρ σ) y X ρ σ (fun j => b.sem ρ σ j) (fun ρ' σ' j => s0.sem ρ' σ' j)
          (fun ρ' σ' j => s1.sem ρ' σ' j) (s.eval ρ σ) i)
      rw [tmO_eq _ _ _ _ hnB, tmO_eq _ _ _ _ huB, eval_eq_evalLen hE t, eval_eq_evalLen hE s]
      exact key _ hu_le0 d i (by omega) (Nat.le_trans hi hee)
  | lrec y X t s b st _ _ => intro hn; cases hn

/-- Powers of a positive base are positive. -/
theorem one_le_pow' {e : Nat} (he : 1 ≤ e) (K : Nat) : 1 ≤ e ^ K := by
  have h := Nat.pow_le_pow_left he K
  rw [Nat.one_pow] at h
  exact h

/-- Rescaling a monomial bound: `C * (e * p) ^ K ≤ C * p ^ K * e ^ K'` for `e ≥ 1`, `K ≤ K'`. -/
theorem scale_bound {x C K K' p e : Nat} (he : 1 ≤ e) (hK : K ≤ K') (h : x ≤ C * (e * p) ^ K) :
    x ≤ C * p ^ K * e ^ K' := by
  have h1 : (e * p) ^ K ≤ p ^ K * e ^ K' := by
    rw [Nat.mul_pow, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right he hK)
  calc x ≤ C * (e * p) ^ K := h
    _ ≤ C * (p ^ K * e ^ K') := Nat.mul_le_mul_left C h1
    _ = C * p ^ K * e ^ K' := (Nat.mul_assoc _ _ _).symm

/-- Degree of the polynomial bounding the evaluator depth `W.dep e` (the nesting depth of halving
recursions). -/
def SWit.depK : SWit → Nat
  | .comp _ _ => 0
  | .bind _ _ W₁ W₂ => max W₁.depK W₂.depK
  | .ite C W₁ W₂ => max C.depK (max W₁.depK W₂.depK)
  | .hrec _ _ _ _ b s0 s1 => max b.depK (max s0.depK s1.depK + 1)
  | .lrec _ _ _ _ _ _ => 0

/-- Leading coefficient of the polynomial bounding the evaluator depth `W.dep e`. -/
def SWit.depC : SWit → Nat
  | .comp _ _ => 1
  | .bind _ t W₁ W₂ => 1 + W₁.depC * t.polyExp ^ W₁.depK + W₂.depC * t.polyExp ^ W₂.depK
  | .ite C W₁ W₂ => 1 + C.depC + W₁.depC + W₂.depC
  | .hrec _ _ t s b s0 s1 =>
      1 + b.depC * max t.polyExp s.polyExp ^ b.depK +
        (s.polyExp + 1) * (s0.depC * max t.polyExp s.polyExp ^ s0.depK +
          s1.depC * max t.polyExp s.polyExp ^ s1.depK)
  | .lrec _ _ _ _ _ _ => 0

/-- **Polynomial depth bound.** The recursion depth needed by the lazy evaluator is bounded by
the explicit monomial `W.depC * e ^ W.depK` in the bit length `e` of the inputs. -/
theorem SWit.dep_le (W : SWit) : ∀ e, 1 ≤ e → W.dep e ≤ W.depC * e ^ W.depK := by
  induction W with
  | comp v φ => intro e _; show 1 ≤ 1 * e ^ 0; simp
  | bind Y t W₁ W₂ ih₁ ih₂ =>
    intro e he
    have he₁ : 1 ≤ e * t.polyExp :=
      Nat.le_trans he (Nat.le_mul_of_pos_right e (NumTerm.polyExp_pos t))
    have h1 := scale_bound he (Nat.le_max_left W₁.depK W₂.depK) (ih₁ _ he₁)
    have h2 := scale_bound he (Nat.le_max_right W₁.depK W₂.depK) (ih₂ _ he₁)
    have h0 := one_le_pow' he (max W₁.depK W₂.depK)
    show 1 + W₁.dep (e * t.polyExp) + W₂.dep (e * t.polyExp) ≤
      (1 + W₁.depC * t.polyExp ^ W₁.depK + W₂.depC * t.polyExp ^ W₂.depK) *
        e ^ max W₁.depK W₂.depK
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add h0 h1) h2
  | ite C W₁ W₂ ihC ih₁ ih₂ =>
    intro e he
    have hC : C.dep e ≤ C.depC * e ^ max C.depK (max W₁.depK W₂.depK) :=
      Nat.le_trans (ihC e he) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right he (Nat.le_max_left _ _)))
    have h1 : W₁.dep e ≤ W₁.depC * e ^ max C.depK (max W₁.depK W₂.depK) :=
      Nat.le_trans (ih₁ e he) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right he
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
    have h2 : W₂.dep e ≤ W₂.depC * e ^ max C.depK (max W₁.depK W₂.depK) :=
      Nat.le_trans (ih₂ e he) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right he
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
    have h0 := one_le_pow' he (max C.depK (max W₁.depK W₂.depK))
    show 1 + max (C.dep e) (max (W₁.dep e) (W₂.dep e)) ≤
      (1 + C.depC + W₁.depC + W₂.depC) * e ^ max C.depK (max W₁.depK W₂.depK)
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  | hrec y X t s b s0 s1 ihb ih0 ih1 =>
    intro e he
    have hm : 1 ≤ max t.polyExp s.polyExp :=
      Nat.le_trans (NumTerm.polyExp_pos t) (Nat.le_max_left _ _)
    have he₁ : 1 ≤ e * max t.polyExp s.polyExp := Nat.le_trans he (Nat.le_mul_of_pos_right e hm)
    have hb := scale_bound he (Nat.le_max_left b.depK (max s0.depK s1.depK + 1)) (ihb _ he₁)
    have h0 := scale_bound he (Nat.le_max_left s0.depK s1.depK) (ih0 _ he₁)
    have h1 := scale_bound he (Nat.le_max_right s0.depK s1.depK) (ih1 _ he₁)
    have hmax : max (s0.dep (e * max t.polyExp s.polyExp)) (s1.dep (e * max t.polyExp s.polyExp)) ≤
        (s0.depC * max t.polyExp s.polyExp ^ s0.depK +
          s1.depC * max t.polyExp s.polyExp ^ s1.depK) * e ^ max s0.depK s1.depK := by
      rw [Nat.add_mul]; omega
    have hlev : e * s.polyExp + 1 ≤ (s.polyExp + 1) * e := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
    have hprod := Nat.mul_le_mul hlev hmax
    have hre : (s.polyExp + 1) * e * ((s0.depC * max t.polyExp s.polyExp ^ s0.depK +
          s1.depC * max t.polyExp s.polyExp ^ s1.depK) * e ^ max s0.depK s1.depK) =
        (s.polyExp + 1) * (s0.depC * max t.polyExp s.polyExp ^ s0.depK +
          s1.depC * max t.polyExp s.polyExp ^ s1.depK) * e ^ (max s0.depK s1.depK + 1) := by
      ring
    rw [hre] at hprod
    have hprod' := Nat.le_trans hprod (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right he
      (Nat.le_max_right b.depK (max s0.depK s1.depK + 1))))
    have hone := one_le_pow' he (max b.depK (max s0.depK s1.depK + 1))
    show 1 + b.dep (e * max t.polyExp s.polyExp) + (e * s.polyExp + 1) *
        max (s0.dep (e * max t.polyExp s.polyExp)) (s1.dep (e * max t.polyExp s.polyExp)) ≤
      (1 + b.depC * max t.polyExp s.polyExp ^ b.depK +
        (s.polyExp + 1) * (s0.depC * max t.polyExp s.polyExp ^ s0.depK +
          s1.depC * max t.polyExp s.polyExp ^ s1.depK)) *
        e ^ max b.depK (max s0.depK s1.depK + 1)
    have hexp : (1 + b.depC * max t.polyExp s.polyExp ^ b.depK +
        (s.polyExp + 1) * (s0.depC * max t.polyExp s.polyExp ^ s0.depK +
          s1.depC * max t.polyExp s.polyExp ^ s1.depK)) *
        e ^ max b.depK (max s0.depK s1.depK + 1) =
        e ^ max b.depK (max s0.depK s1.depK + 1) +
        b.depC * max t.polyExp s.polyExp ^ b.depK * e ^ max b.depK (max s0.depK s1.depK + 1) +
        (s.polyExp + 1) * (s0.depC * max t.polyExp s.polyExp ^ s0.depK +
          s1.depC * max t.polyExp s.polyExp ^ s1.depK) *
          e ^ max b.depK (max s0.depK s1.depK + 1) := by
      ring
    rw [hexp]
    exact Nat.add_le_add (Nat.add_le_add hone hb) hprod'
  | lrec y X t s b st _ _ => intro e _; exact Nat.zero_le _

/-- Size measure of Buss's second-order arithmetic: every number input has binary length at most
`n` (value at most `2 ^ n`) and every string (set) input has at most `2 ^ n` bits. -/
def SizeLe (n : Nat) (ρ : Nat → Nat) (σ : Nat → Word) : Prop :=
  (∀ x, ρ x ≤ 2 ^ n) ∧ ∀ X, (σ X).length ≤ 2 ^ n

/-- **Polynomial-space witness.** A witness program `prog` for a bounded set of length `len`
together with constants `c`, `k` such that on all inputs of size `n` the lazy evaluator computes
every bit of the set with recursion depth at most `c * (n + 2) ^ k` and with every number
register below `2 ^ (c * (n + 2) ^ k)` (i.e. of at most `c * (n + 2) ^ k` bits). -/
structure PSpaceWitness where
  prog : SWit
  len : NumTerm
  c : Nat
  k : Nat
  runs : ∀ (n : Nat) (ρ : Nat → Nat) (σ : Nat → Word), SizeLe n ρ σ → ∀ i, i < len.eval ρ σ →
    prog.bitAt (2 ^ (c * (n + 2) ^ k)) (c * (n + 2) ^ k) ρ (LEnv.ofWords σ) i =
      some (prog.sem ρ σ i)

/-- Strict monotonicity of powers of two, proved constructively without choice. -/
theorem two_pow_lt {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have h1 : 2 ^ a < 2 ^ a + 2 ^ a := Nat.lt_add_of_pos_right (Nat.pow_pos (by decide : 0 < 2))
  have h2 : 2 ^ a + 2 ^ a = 2 ^ (a + 1) := by rw [Nat.pow_succ]; ring
  exact Nat.lt_of_lt_of_le (h2 ▸ h1) (two_pow_le h)

/-- Every witness program without successor recursion is a polynomial-space witness, with
explicit constants computed from the program. -/
def PSpaceWitness.ofNoLrec (W : SWit) (t : NumTerm) (h : W.noLrec = true) : PSpaceWitness where
  prog := W
  len := t
  c := t.polyExp * W.mexp + 1 + W.depC * t.polyExp ^ W.depK
  k := W.depK + 1
  runs := by
    intro n ρ σ hsz i hi
    have hpe := NumTerm.polyExp_pos t
    have hn1 : 2 ^ n ≤ 2 ^ (n + 1) := two_pow_le (Nat.le_succ n)
    have hi' : i ≤ 2 ^ ((n + 1) * t.polyExp) :=
      Nat.le_trans (Nat.le_of_lt hi) (evalLen_le_two_pow (n + 1) (Nat.succ_pos n) ρ _
        (fun x => Nat.le_trans (hsz.1 x) hn1) (fun X => Nat.le_trans (hsz.2 X) hn1) t)
    have he : 1 ≤ (n + 1) * t.polyExp := Nat.mul_pos (Nat.succ_pos n) hpe
    have hnn : 2 ^ n ≤ 2 ^ ((n + 1) * t.polyExp) :=
      Nat.le_trans hn1 (two_pow_le (Nat.le_mul_of_pos_right _ hpe))
    have hk1 : n + 2 ≤ (n + 2) ^ (W.depK + 1) := by
      have h1 := Nat.pow_le_pow_right (Nat.succ_pos (n + 1)) (Nat.succ_pos W.depK)
      rw [Nat.pow_one] at h1
      exact h1
    have hmag : (n + 1) * t.polyExp * W.mexp <
        (t.polyExp * W.mexp + 1 + W.depC * t.polyExp ^ W.depK) * (n + 2) ^ (W.depK + 1) := by
      have h1 : (n + 1) * t.polyExp * W.mexp < (t.polyExp * W.mexp + 1) * (n + 2) := by
        have h2 : (n + 1) * t.polyExp * W.mexp = (t.polyExp * W.mexp) * (n + 1) := by ring
        have h3 : (t.polyExp * W.mexp + 1) * (n + 2) =
            (t.polyExp * W.mexp) * (n + 1) + (t.polyExp * W.mexp + n + 2) := by ring
        rw [h2, h3]
        exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
      exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul (Nat.le_add_right _ _) hk1)
    have hdep : W.dep ((n + 1) * t.polyExp) ≤
        (t.polyExp * W.mexp + 1 + W.depC * t.polyExp ^ W.depK) * (n + 2) ^ (W.depK + 1) := by
      have h1 := scale_bound (Nat.succ_pos n) (Nat.le_refl W.depK) (W.dep_le _ he)
      have h2 : (n + 1) ^ W.depK ≤ (n + 2) ^ (W.depK + 1) :=
        Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ (n + 1)) _)
          (Nat.pow_le_pow_right (Nat.succ_pos (n + 1)) (Nat.le_succ _))
      exact Nat.le_trans h1 (Nat.mul_le_mul (Nat.le_add_left _ _) h2)
    exact bitAt_spec _ W h ((n + 1) * t.polyExp) 0 _ ρ σ (LEnv.ofWords σ) i he
      (fun x => Nat.le_trans (hsz.1 x) hnn) (fun X => Nat.le_trans (hsz.2 X) hnn)
      (LEnv.ofWords_OK σ) hi' (two_pow_lt hmag)
      (by rw [Nat.zero_add]; exact hdep)

/-- A property holds for every program of a witness tuple. -/
def WitList.All (P : SWit → Prop) : (Δ : List Sig11) → WitList Δ → Prop
  | [], _ => True
  | .s0 _ :: Δ, W => WitList.All P Δ W
  | .ex _ _ _ :: Δ, (w, W) => P w ∧ WitList.All P Δ W

/-- The default witness tuple satisfies every property of the default program. -/
theorem WitList.all_dflt (P : SWit → Prop) (h : P dfltWit) : ∀ Δ, WitList.All P Δ (WitList.dflt Δ)
  | [] => trivial
  | .s0 _ :: Δ => WitList.all_dflt P h Δ
  | .ex _ _ _ :: Δ => ⟨h, WitList.all_dflt P h Δ⟩

/-- `WitList.map` preserves properties preserved by the mapped transformer. -/
theorem WitList.all_map (P : SWit → Prop) (f : SWit → SWit) (hf : ∀ w, P w → P (f w)) :
    ∀ (Δ : List Sig11) (W : WitList Δ), WitList.All P Δ W → WitList.All P Δ (WitList.map f Δ W)
  | [], _, h => h
  | .s0 _ :: Δ, W, h => WitList.all_map P f hf Δ W h
  | .ex _ _ _ :: Δ, W, h => ⟨hf _ h.1, WitList.all_map P f hf Δ W.2 h.2⟩

/-- `WitList.zip` preserves properties preserved by the combining transformer. -/
theorem WitList.all_zip (P : SWit → Prop) (f : SWit → SWit → SWit)
    (hf : ∀ w₁ w₂, P w₁ → P w₂ → P (f w₁ w₂)) :
    ∀ (Δ : List Sig11) (W₁ W₂ : WitList Δ), WitList.All P Δ W₁ → WitList.All P Δ W₂ →
      WitList.All P Δ (WitList.zip f Δ W₁ W₂)
  | [], _, _, h, _ => h
  | .s0 _ :: Δ, W₁, W₂, h₁, h₂ => WitList.all_zip P f hf Δ W₁ W₂ h₁ h₂
  | .ex _ _ _ :: Δ, W₁, W₂, h₁, h₂ => ⟨hf _ _ h₁.1 h₂.1, WitList.all_zip P f hf Δ W₁.2 W₂.2 h₁.2 h₂.2⟩

/-- Right weakening preserves properties of the default program. -/
theorem WitList.all_weak (P : SWit → Prop) (h : P dfltWit) (δ : Sig11) {Δ : List Sig11}
    (W : WitList Δ) (hW : WitList.All P Δ W) : WitList.All P (δ :: Δ) (WitList.weak δ W) := by
  cases δ with
  | s0 φ => exact hW
  | ex X t φ => exact ⟨h, hW⟩

/-- Exchanging the two leading formulas preserves program properties. -/
theorem WitList.all_swapHead (P : SWit → Prop) (δ₁ δ₂ : Sig11) {Δ : List Sig11}
    (W : WitList (δ₁ :: δ₂ :: Δ)) (hW : WitList.All P (δ₁ :: δ₂ :: Δ) W) :
    WitList.All P (δ₂ :: δ₁ :: Δ) (WitList.swapHead δ₁ δ₂ W) := by
  cases δ₁ with
  | s0 φ₁ =>
    cases δ₂ with
    | s0 φ₂ => exact hW
    | ex X₂ t₂ φ₂ => exact hW
  | ex X₁ t₁ φ₁ =>
    cases δ₂ with
    | s0 φ₂ => exact hW
    | ex X₂ t₂ φ₂ => exact ⟨hW.2.1, hW.1, hW.2.2⟩

/-- Right exchange below a prefix preserves program properties. -/
theorem WitList.all_swap (P : SWit → Prop) :
    ∀ (Δ₁ : List Sig11) {Δ₂ : List Sig11} (δ₁ δ₂ : Sig11) (W : WitList (Δ₁ ++ δ₁ :: δ₂ :: Δ₂)),
      WitList.All P (Δ₁ ++ δ₁ :: δ₂ :: Δ₂) W →
      WitList.All P (Δ₁ ++ δ₂ :: δ₁ :: Δ₂) (WitList.swap Δ₁ δ₁ δ₂ W)
  | [], _, δ₁, δ₂, W, h => WitList.all_swapHead P δ₁ δ₂ W h
  | .s0 _ :: Δ₁, _, δ₁, δ₂, W, h => WitList.all_swap P Δ₁ δ₁ δ₂ W h
  | .ex _ _ _ :: Δ₁, _, δ₁, δ₂, W, h => ⟨h.1, WitList.all_swap P Δ₁ δ₁ δ₂ W.2 h.2⟩

/-- Right contraction preserves program properties closed under the tested conditional. -/
theorem WitList.all_contr (P : SWit → Prop) (δ : Sig11) {Δ : List Sig11}
    (hc : ∀ X t φ w₁ w₂, δ = .ex X t φ → P w₁ → P w₂ → P (.ite (testOf X t w₁ φ) w₁ w₂))
    (W : WitList (δ :: δ :: Δ)) (hW : WitList.All P (δ :: δ :: Δ) W) :
    WitList.All P (δ :: Δ) (WitList.contr δ W) := by
  cases δ with
  | s0 φ => exact hW
  | ex X t φ => exact ⟨hc X t φ _ _ rfl hW.1 hW.2.1, hW.2.2⟩

/-- Programs extracted from `U¹₂` derivations never use successor recursion. -/
theorem extract_noLrec {Γ : List SigmaB0Form} {Δ : List Sig11} (q : U12Proof Γ Δ) :
    WitList.All (fun w => w.noLrec = true) Δ (extract q) := by
  induction q with
  | ax φ Δ h => exact WitList.all_dflt (fun w => w.noLrec = true) rfl Δ
  | weakL h q ih => exact ih
  | weakR δ q ih => exact WitList.all_weak (fun w => w.noLrec = true) rfl δ _ ih
  | exchR Δ₁ δ₁ δ₂ q ih => exact WitList.all_swap _ Δ₁ δ₁ δ₂ _ ih
  | contrR δ q ih =>
    refine WitList.all_contr (fun w => w.noLrec = true) δ (fun X t φ w₁ w₂ _ h₁ h₂ => ?_) _ ih
    show (w₁.noLrec && true && (w₁.noLrec && w₂.noLrec)) = true
    rw [h₁, h₂]; rfl
  | negR φ q ih => exact ih
  | @cutS0 Γ Δ φ q₁ q₂ ih₁ ih₂ =>
    refine WitList.all_zip (fun w => w.noLrec = true) _ (fun w₁ w₂ h₁ h₂ => ?_) Δ _ _ ih₂ ih₁
    show (true && (w₁.noLrec && w₂.noLrec)) = true
    rw [h₁, h₂]; rfl
  | exR X F φ q ih => exact ⟨rfl, ih⟩
  | @cutS1 Γ Δ X Z t ψ hZ q₁ q₂ ih₁ ih₂ =>
    have hh : (extract q₁).head.noLrec = true := ih₁.1
    refine WitList.all_zip (fun w => w.noLrec = true) _ (fun w₁ w₂ h₁ h₂ => ?_) Δ _ _ ?_ ih₁.2
    · show ((extract q₁).head.noLrec && true && (w₁.noLrec && w₂.noLrec)) = true
      rw [hh, h₁, h₂]; rfl
    · refine WitList.all_map (fun w => w.noLrec = true) _ (fun w hw => ?_) Δ _ ih₂
      show ((extract q₁).head.noLrec && w.noLrec) = true
      rw [hh, hw]; rfl
  | @pind Γ hT x y X t s φ hf q₀ q₁ q₂ ih₀ ih₁ ih₂ =>
    have h0 : (extract q₀).head.noLrec = true := ih₀.1
    have h1 : (extract q₁).head.noLrec = true := ih₁.1
    have h2 : (extract q₂).head.noLrec = true := ih₂.1
    refine ⟨?_, trivial⟩
    show ((extract q₀).head.noLrec && ((extract q₁).head.noLrec && (extract q₂).head.noLrec)) = true
    rw [h0, h1, h2]; rfl
  | @ind Γ hT x y X t s φ hf q₀ q₁ ih₀ ih₁ => cases hT

/-- **Theorem 1 (Buss 1986, `U¹₂` witnessing in `PSPACE`).** Every `U¹₂` derivation of a `Σ¹_1`
formula `∃X ≤ t, φ` from `Σ^B_0` hypotheses `Γ` yields a polynomial-space witness: a program
whose table satisfies `φ` whenever `Γ` holds, and each bit of which is computed by the lazy
evaluator in polynomial recursion depth with polynomial-bit registers. -/
theorem u12_sigma11b_witnessing_pspace {Γ : List SigmaB0Form} {X : Nat} {t : NumTerm}
    {φ : SigmaB0Form} (q : U12Proof Γ [.ex X t φ]) :
    ∃ W : PSpaceWitness, W.len = t ∧
      ∀ (ρ : Nat → Nat) (σ : Nat → Word), (∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) →
        satSigmaB0 ρ (updateEnv σ X (tab (t.eval ρ σ) (W.prog.sem ρ σ))) φ = true := by
  refine ⟨PSpaceWitness.ofNoLrec (extract q).head t (extract_noLrec q).1, rfl, fun ρ σ hΓ => ?_⟩
  rcases extract_spec q ρ σ hΓ with h | h
  · exact h
  · exact h.elim

/-! ## Section 6: Step-Counting Cost Model (the `P` and `EXP` Evaluators) -/

/-- Iterated sum `f 0 + … + f (n - 1)`. -/
def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

/-- A sum of `n` terms each at most `c` is at most `n * c`. -/
theorem sumTo_le (c : Nat) : ∀ (n : Nat) (f : Nat → Nat), (∀ i, i < n → f i ≤ c) →
    sumTo n f ≤ n * c
  | 0, _, _ => Nat.zero_le _
  | n + 1, f, h => by
      have h1 := sumTo_le c n f fun i hi => h i (Nat.lt_succ_of_lt hi)
      have h2 := h n (Nat.lt_succ_self n)
      show sumTo n f + f n ≤ (n + 1) * c
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add h1 h2

/-- Step count of the iterative evaluation of a `Σ^B_0` formula: every connective and atom costs
one step, bounded quantifiers iterate over their range, and an in-range bit query to string `X`
at index `j` costs one step plus the query cost `q X j` of that string. -/
def satCost (q : Nat → Nat → Nat) (L : Nat → Nat) : SigmaB0Form → (Nat → Nat) → Nat
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .const _, _ => 1
  | .mem t X, ρ => if t.evalLen ρ L < L X then 1 + q X (t.evalLen ρ L) else 1
  | .neg φ, ρ => 1 + satCost q L φ ρ
  | .and φ ψ, ρ | .or φ ψ, ρ => 1 + satCost q L φ ρ + satCost q L ψ ρ
  | .bAll x b φ, ρ | .bEx x b φ, ρ =>
      1 + sumTo (b.evalLen ρ L) fun i => satCost q L φ (updateEnv ρ x i)

/-- Small number terms: built from the number variables marked small by `S`, constants, and (only
when `sm` holds) string lengths. Their values are polynomial in the small inputs. -/
def smallTerm (S : Nat → Bool) (sm : Bool) : NumTerm → Bool
  | .var x => S x
  | .zero | .one => true
  | .len _ => sm
  | .add t₁ t₂ | .mul t₁ t₂ => smallTerm S sm t₁ && smallTerm S sm t₂

/-- Sharply bounded `Σ^B_0` formulas relative to the small variables `S`: every bounded
quantifier ranges below a small term (and its bound variable becomes small in the body). -/
def sharp (sm : Bool) : SigmaB0Form → (Nat → Bool) → Bool
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => true
  | .neg φ, S => sharp sm φ S
  | .and φ ψ, S | .or φ ψ, S => sharp sm φ S && sharp sm ψ S
  | .bAll x b φ, S | .bEx x b φ, S => smallTerm S sm b && sharp sm φ (updateEnv S x true)

/-- A base at least `2` is at most each of its positive powers. -/
theorem le_self_pow' {β p : Nat} (hβ : 2 ≤ β) (hp : 1 ≤ p) : β ≤ β ^ p := by
  have h := Nat.pow_le_pow_right (show 0 < β by omega) hp
  rw [Nat.pow_one] at h
  exact h

/-- Small terms are polynomially bounded: if every small variable (and, when `sm` holds, every
string length) is at most `β ≥ 2`, a small term evaluates to at most `β ^ t.polyExp`. -/
theorem smallTerm_le (S : Nat → Bool) (sm : Bool) (β : Nat) (hβ : 2 ≤ β) (ρ L : Nat → Nat)
    (hρ : ∀ x, S x = true → ρ x ≤ β) (hL : sm = true → ∀ X, L X ≤ β) (t : NumTerm)
    (ht : smallTerm S sm t = true) : t.evalLen ρ L ≤ β ^ t.polyExp := by
  have hmask : ∀ t : NumTerm, smallTerm S sm t = true → t.evalLen ρ L =
      t.evalLen (fun x => if S x = true then ρ x else 0) (fun X => if sm = true then L X else 0) := by
    intro t
    induction t with
    | var x =>
      intro h
      have h' : S x = true := h
      show ρ x = if S x = true then ρ x else 0
      rw [h']; rfl
    | zero => intro _; rfl
    | one => intro _; rfl
    | len X =>
      intro h
      have h' : sm = true := h
      show L X = if sm = true then L X else 0
      rw [h']; rfl
    | add t₁ t₂ ih₁ ih₂ =>
      intro h
      have h' : (smallTerm S sm t₁ && smallTerm S sm t₂) = true := h
      simp only [Bool.and_eq_true] at h'
      show t₁.evalLen ρ L + t₂.evalLen ρ L = _
      rw [ih₁ h'.1, ih₂ h'.2]; rfl
    | mul t₁ t₂ ih₁ ih₂ =>
      intro h
      have h' : (smallTerm S sm t₁ && smallTerm S sm t₂) = true := h
      simp only [Bool.and_eq_true] at h'
      show t₁.evalLen ρ L * t₂.evalLen ρ L = _
      rw [ih₁ h'.1, ih₂ h'.2]; rfl
  rw [hmask t ht]
  refine NumTerm.evalLen_le_pow β hβ _ _ (fun x => ?_) (fun X => ?_) t
  · cases hS : S x with
    | true => exact hρ x hS
    | false => exact Nat.zero_le β
  · cases hsm : sm with
    | true => exact hL hsm X
    | false => exact Nat.zero_le β

/-- Monotonicity of the bound shape `β ^ a * K` in the exponent. -/
theorem pk_mono {β a b : Nat} (K : Nat) (hβ : 2 ≤ β) (h : a ≤ b) : β ^ a * K ≤ β ^ b * K :=
  Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by omega) h)

/-- The bound shape `β ^ a * K` is at least `1` when `K ≥ 1`. -/
theorem one_le_pk {β : Nat} (a : Nat) {K : Nat} (hβ : 2 ≤ β) (hK : 1 ≤ K) : 1 ≤ β ^ a * K :=
  Nat.mul_pos (one_le_pow' (by omega) a) hK

/-- Two summands bounded by `β ^ a * K` sum to at most `β ^ (a + 1) * K`. -/
theorem pk_sum2 {β x y : Nat} (a K : Nat) (hβ : 2 ≤ β) (hx : x ≤ β ^ a * K)
    (hy : y ≤ β ^ a * K) : x + y ≤ β ^ (a + 1) * K := by
  have h : β ^ (a + 1) * K = β * (β ^ a * K) := by ring
  have h2 := Nat.mul_le_mul_right (β ^ a * K) hβ
  rw [h]
  omega

/-- Three summands bounded by `β ^ a * K` sum to at most `β ^ (a + 2) * K`. -/
theorem pk_sum3 {β x y z : Nat} (a K : Nat) (hβ : 2 ≤ β) (hx : x ≤ β ^ a * K)
    (hy : y ≤ β ^ a * K) (hz : z ≤ β ^ a * K) : x + y + z ≤ β ^ (a + 2) * K :=
  pk_sum2 (a + 1) K hβ (pk_sum2 a K hβ hx hy) (Nat.le_trans hz (pk_mono K hβ (Nat.le_succ a)))

/-- Product of a count bounded by `β ^ p` and a cost bounded by `β ^ a * K`. -/
theorem pk_mul {β n c : Nat} (p a K : Nat) (hn : n ≤ β ^ p) (hc : c ≤ β ^ a * K) :
    n * c ≤ β ^ (p + a) * K := by
  have h := Nat.mul_le_mul hn hc
  have he : β ^ p * (β ^ a * K) = β ^ (p + a) * K := by ring
  rw [he] at h
  exact h

/-- **Cost bound for sharply bounded formulas.** If every small variable is at most `β ≥ 2` and
every in-range string query costs at most `Q`, evaluating a sharply bounded formula takes at most
`β ^ φ.sizeExp * (1 + Q)` steps. -/
theorem satCost_le (sm : Bool) (q : Nat → Nat → Nat) (Q : Nat) (L : Nat → Nat)
    (hq : ∀ X j, j < L X → q X j ≤ Q) (φ : SigmaB0Form) :
    ∀ (S : Nat → Bool) (β : Nat) (ρ : Nat → Nat), sharp sm φ S = true → 2 ≤ β →
      (∀ x, S x = true → ρ x ≤ β) → (sm = true → ∀ X, L X ≤ β) →
      satCost q L φ ρ ≤ β ^ φ.sizeExp * (1 + Q) := by
  have hK : 1 ≤ 1 + Q := Nat.le_add_right 1 Q
  have quant : ∀ (x : Nat) (b : NumTerm) (φ : SigmaB0Form),
      (∀ (S : Nat → Bool) (β : Nat) (ρ : Nat → Nat), sharp sm φ S = true → 2 ≤ β →
        (∀ x, S x = true → ρ x ≤ β) → (sm = true → ∀ X, L X ≤ β) →
        satCost q L φ ρ ≤ β ^ φ.sizeExp * (1 + Q)) →
      ∀ (S : Nat → Bool) (β : Nat) (ρ : Nat → Nat),
        (smallTerm S sm b && sharp sm φ (updateEnv S x true)) = true → 2 ≤ β →
        (∀ x, S x = true → ρ x ≤ β) → (sm = true → ∀ X, L X ≤ β) →
        1 + sumTo (b.evalLen ρ L) (fun i => satCost q L φ (updateEnv ρ x i)) ≤
          β ^ (b.polyExp * (φ.sizeExp + 1) + 1) * (1 + Q) := by
    intro x b φ ih S β ρ hs hβ hρ hL
    simp only [Bool.and_eq_true] at hs
    have hpe := NumTerm.polyExp_pos b
    have hn : b.evalLen ρ L ≤ β ^ b.polyExp := smallTerm_le S sm β hβ ρ L hρ hL b hs.1
    have hββ : β ≤ β ^ b.polyExp := le_self_pow' hβ hpe
    have hβ' : 2 ≤ β ^ b.polyExp := Nat.le_trans hβ hββ
    have hstep : ∀ i, i < b.evalLen ρ L →
        satCost q L φ (updateEnv ρ x i) ≤ β ^ (b.polyExp * φ.sizeExp) * (1 + Q) := by
      intro i hi
      have hρ' : ∀ z, updateEnv S x true z = true → updateEnv ρ x i z ≤ β ^ b.polyExp := by
        intro z hz
        by_cases hzx : z = x
        · subst hzx; rw [updateEnv_same]; exact Nat.le_trans (Nat.le_of_lt hi) hn
        · rw [updateEnv_ne _ _ hzx] at hz ⊢; exact Nat.le_trans (hρ z hz) hββ
      have h := ih (updateEnv S x true) (β ^ b.polyExp) (updateEnv ρ x i) hs.2 hβ' hρ'
        fun hsm X => Nat.le_trans (hL hsm X) hββ
      rw [← Nat.pow_mul] at h
      exact h
    have hprod := Nat.le_trans (sumTo_le _ _ _ hstep)
      (pk_mul b.polyExp (b.polyExp * φ.sizeExp) (1 + Q) hn (Nat.le_refl _))
    have hexp : b.polyExp * (φ.sizeExp + 1) + 1 = b.polyExp + b.polyExp * φ.sizeExp + 1 := by
      rw [Nat.mul_succ]; omega
    rw [hexp]
    exact pk_sum2 _ _ hβ (one_le_pk _ hβ hK) hprod
  induction φ with
  | eq t₁ t₂ => intro S β ρ _ hβ _ _; exact one_le_pk 1 hβ hK
  | le t₁ t₂ => intro S β ρ _ hβ _ _; exact one_le_pk 1 hβ hK
  | lt t₁ t₂ => intro S β ρ _ hβ _ _; exact one_le_pk 1 hβ hK
  | const b => intro S β ρ _ hβ _ _; exact one_le_pk 1 hβ hK
  | mem t X =>
    intro S β ρ _ hβ _ _
    have h1 : satCost q L (.mem t X) ρ ≤ 1 + Q := by
      show (if t.evalLen ρ L < L X then 1 + q X (t.evalLen ρ L) else 1) ≤ 1 + Q
      by_cases hi : t.evalLen ρ L < L X
      · simp only [hi, ite_true]; exact Nat.add_le_add_left (hq X _ hi) 1
      · simp only [hi, ite_false]; exact hK
    exact Nat.le_trans h1 (Nat.le_mul_of_pos_left _ (one_le_pow' (by omega) _))
  | neg φ ih =>
    intro S β ρ hs hβ hρ hL
    exact pk_sum2 _ _ hβ (one_le_pk _ hβ hK) (ih S β ρ hs hβ hρ hL)
  | and φ ψ ihφ ihψ =>
    intro S β ρ hs hβ hρ hL
    have hs' : (sharp sm φ S && sharp sm ψ S) = true := hs
    simp only [Bool.and_eq_true] at hs'
    exact pk_sum3 _ _ hβ (one_le_pk _ hβ hK)
      (Nat.le_trans (ihφ S β ρ hs'.1 hβ hρ hL) (pk_mono _ hβ (Nat.le_max_left _ _)))
      (Nat.le_trans (ihψ S β ρ hs'.2 hβ hρ hL) (pk_mono _ hβ (Nat.le_max_right _ _)))
  | or φ ψ ihφ ihψ =>
    intro S β ρ hs hβ hρ hL
    have hs' : (sharp sm φ S && sharp sm ψ S) = true := hs
    simp only [Bool.and_eq_true] at hs'
    exact pk_sum3 _ _ hβ (one_le_pk _ hβ hK)
      (Nat.le_trans (ihφ S β ρ hs'.1 hβ hρ hL) (pk_mono _ hβ (Nat.le_max_left _ _)))
      (Nat.le_trans (ihψ S β ρ hs'.2 hβ hρ hL) (pk_mono _ hβ (Nat.le_max_right _ _)))
  | bAll x b φ ih => intro S β ρ hs hβ hρ hL; exact quant x b φ ih S β ρ hs hβ hρ hL
  | bEx x b φ ih => intro S β ρ hs hβ hρ hL; exact quant x b φ ih S β ρ hs hβ hρ hL

/-- Total step count of materializing the halving-recursion states along the binary notation of
`u`: `c₀` for the base row plus, for every further row, the cost `c₁` / `c₂` of tabulating the
even / odd step program against the previous (materialized) row `tab n (g (u / 2))`. -/
def hrecCost (n y X : Nat) (ρ : Nat → Nat) (σ : Nat → Word) (g : Nat → Nat → Bool) (c₀ : Nat)
    (c₁ c₂ : (Nat → Nat) → (Nat → Word) → Nat) : Nat → Nat :=
  halfRec c₀ fun u c =>
    c + (if u % 2 = 0 then c₁ (updateEnv ρ y (u / 2)) (updateEnv σ X (tab n (g (u / 2))))
      else c₂ (updateEnv ρ y (u / 2)) (updateEnv σ X (tab n (g (u / 2)))))

/-- Total step count of materializing the successor-recursion states `0, …, u`. -/
def lrecCost (n y X : Nat) (ρ : Nat → Nat) (σ : Nat → Word) (g : Nat → Nat → Bool) (c₀ : Nat)
    (c₁ : (Nat → Nat) → (Nat → Word) → Nat) : Nat → Nat
  | 0 => c₀
  | z + 1 => lrecCost n y X ρ σ g c₀ c₁ z + c₁ (updateEnv ρ y z) (updateEnv σ X (tab n (g z)))

/-- Materializing halving recursion costs the base cost plus `|u|` step costs. -/
theorem hrecCost_le (n y X : Nat) (ρ : Nat → Nat) (σ : Nat → Word) (g : Nat → Nat → Bool)
    (c₀ : Nat) (c₁ c₂ : (Nat → Nat) → (Nat → Word) → Nat) (C₀ C₁ U : Nat) (h0 : c₀ ≤ C₀)
    (h1 : ∀ p, p ≤ U → c₁ (updateEnv ρ y p) (updateEnv σ X (tab n (g p))) ≤ C₁)
    (h2 : ∀ p, p ≤ U → c₂ (updateEnv ρ y p) (updateEnv σ X (tab n (g p))) ≤ C₁) :
    ∀ u, u ≤ U → hrecCost n y X ρ σ g c₀ c₁ c₂ u ≤ C₀ + blen u * C₁ := by
  refine half_induction ?_ ?_
  · intro _
    show halfRec _ _ 0 ≤ _
    rw [halfRec_zero, blen_zero, Nat.zero_mul, Nat.add_zero]
    exact h0
  · intro u hu ih hle
    have hp : u / 2 ≤ U := Nat.le_trans (Nat.div_le_self u 2) hle
    have hbl : blen u * C₁ = blen (u / 2) * C₁ + C₁ := by
      rw [blen_pos u hu, Nat.add_mul, Nat.one_mul]
    have hprev : hrecCost n y X ρ σ g c₀ c₁ c₂ (u / 2) ≤ C₀ + blen (u / 2) * C₁ := ih hp
    have hstep : (if u % 2 = 0 then c₁ (updateEnv ρ y (u / 2)) (updateEnv σ X (tab n (g (u / 2))))
        else c₂ (updateEnv ρ y (u / 2)) (updateEnv σ X (tab n (g (u / 2))))) ≤ C₁ := by
      by_cases he : u % 2 = 0
      · simp only [he, ite_true]; exact h1 _ hp
      · simp only [he, ite_false]; exact h2 _ hp
    have hunf : hrecCost n y X ρ σ g c₀ c₁ c₂ u = hrecCost n y X ρ σ g c₀ c₁ c₂ (u / 2) +
        (if u % 2 = 0 then c₁ (updateEnv ρ y (u / 2)) (updateEnv σ X (tab n (g (u / 2))))
          else c₂ (updateEnv ρ y (u / 2)) (updateEnv σ X (tab n (g (u / 2))))) := by
      show halfRec _ _ u = _
      rw [halfRec_pos _ _ u hu]
      rfl
    rw [hunf, hbl]
    omega

/-- Materializing successor recursion costs the base cost plus `u` step costs. -/
theorem lrecCost_le (n y X : Nat) (ρ : Nat → Nat) (σ : Nat → Word) (g : Nat → Nat → Bool)
    (c₀ : Nat) (c₁ : (Nat → Nat) → (Nat → Word) → Nat) (C₀ C₁ : Nat) (h0 : c₀ ≤ C₀) :
    ∀ u, (∀ z, z < u → c₁ (updateEnv ρ y z) (updateEnv σ X (tab n (g z))) ≤ C₁) →
      lrecCost n y X ρ σ g c₀ c₁ u ≤ C₀ + u * C₁
  | 0, _ => by
      show c₀ ≤ C₀ + 0 * C₁
      rw [Nat.zero_mul, Nat.add_zero]; exact h0
  | u + 1, h => by
      have ih := lrecCost_le n y X ρ σ g c₀ c₁ C₀ C₁ h0 u fun z hz => h z (Nat.lt_succ_of_lt hz)
      have hs := h u (Nat.lt_succ_self u)
      show lrecCost n y X ρ σ g c₀ c₁ u + c₁ (updateEnv ρ y u) (updateEnv σ X (tab n (g u))) ≤
        C₀ + (u + 1) * C₁
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- **Step-counting cost of computing one bit of a witness program.** Strings bound by `bind`
stay lazy (each query re-runs the bound program), whereas `hrec` and `lrec` materialize every
recursion state as a full table before answering (queries to materialized tables are free beyond
the unit lookup step). The argument `q X j` is the cost of querying bit `j` of string `X`. -/
def SWit.cost : SWit → (Nat → Nat) → (Nat → Word) → (Nat → Nat → Nat) → Nat → Nat
  | .comp v φ, ρ, σ, q, i => satCost q (fun X => (σ X).length) φ (updateEnv ρ v i)
  | .bind Y t W₁ W₂, ρ, σ, q, i =>
      1 + W₂.cost ρ (updateEnv σ Y (tab (t.eval ρ σ) fun j => W₁.sem ρ σ j))
        (updateEnv q Y fun j => W₁.cost ρ σ q j) i
  | .ite C W₁ W₂, ρ, σ, q, i =>
      1 + C.cost ρ σ q 0 + (if C.sem ρ σ 0 then W₁.cost ρ σ q i else W₂.cost ρ σ q i)
  | .hrec y X t s b s0 s1, ρ, σ, q, _ =>
      1 + hrecCost (t.eval ρ σ) y X ρ σ
        (hrecFn (t.eval ρ σ) y X ρ σ (fun j => b.sem ρ σ j) (fun ρ' σ' j => s0.sem ρ' σ' j)
          (fun ρ' σ' j => s1.sem ρ' σ' j))
        (sumTo (t.eval ρ σ) fun j => b.cost ρ σ q j)
        (fun ρ' σ' => sumTo (t.eval ρ σ) fun j => s0.cost ρ' σ' (updateEnv q X fun _ => 0) j)
        (fun ρ' σ' => sumTo (t.eval ρ σ) fun j => s1.cost ρ' σ' (updateEnv q X fun _ => 0) j)
        (s.eval ρ σ)
  | .lrec y X t s b st, ρ, σ, q, _ =>
      1 + lrecCost (t.eval ρ σ) y X ρ σ
        (lrecFn (t.eval ρ σ) y X ρ σ (fun j => b.sem ρ σ j) (fun ρ' σ' j => st.sem ρ' σ' j))
        (sumTo (t.eval ρ σ) fun j => b.cost ρ σ q j)
        (fun ρ' σ' => sumTo (t.eval ρ σ) fun j => st.cost ρ' σ' (updateEnv q X fun _ => 0) j)
        (s.eval ρ σ)

/-- Sharply bounded witness programs relative to the small variables `S`: comprehension formulas
are sharply bounded, materialized recursion rows have small length, successor recursion has a
small bound, and (when `sm` holds, i.e. when all strings count as small) bound strings have small
length. -/
def SWit.sharp (sm : Bool) : SWit → (Nat → Bool) → Bool
  | .comp v φ, S => PNP.SecondOrderPSpaceExpArith.sharp sm φ (updateEnv S v sm)
  | .bind _ t W₁ W₂, S => (!sm || smallTerm S sm t) && (W₁.sharp sm S && W₂.sharp sm S)
  | .ite C W₁ W₂, S => C.sharp sm S && (W₁.sharp sm S && W₂.sharp sm S)
  | .hrec y _ t s b s0 s1, S =>
      smallTerm S sm t && ((!S y || smallTerm S sm s) &&
        (b.sharp sm S && (s0.sharp sm S && s1.sharp sm S)))
  | .lrec _ _ t s b st, S =>
      smallTerm S sm t && (smallTerm S sm s && (b.sharp sm S && st.sharp sm S))

/-- Exponent of the step-count bound `β ^ W.cexp` of a witness program. -/
def SWit.cexp : SWit → Nat
  | .comp _ φ => φ.sizeExp
  | .bind _ t W₁ W₂ => t.polyExp * (W₁.cexp + W₂.cexp + 2)
  | .ite C W₁ W₂ => max C.cexp (max W₁.cexp W₂.cexp) + 2
  | .hrec _ _ t s b s0 s1 =>
      (max t.polyExp s.polyExp + 1) * (max b.cexp (max s0.cexp s1.cexp) + 4)
  | .lrec _ _ t s b st => (max t.polyExp s.polyExp + 1) * (max b.cexp st.cexp + 4)

/-- Size invariant of the cost analysis with parameter `β ≥ 2`: small number variables (and, when
`sm` holds, all string lengths) are at most `β`, while all number values and string lengths are
at most `2 ^ β`. -/
structure CostInv (S : Nat → Bool) (sm : Bool) (β : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    Prop where
  hβ : 2 ≤ β
  small : ∀ x, S x = true → ρ x ≤ β
  big : ∀ x, ρ x ≤ 2 ^ β
  slen : sm = true → ∀ X, (σ X).length ≤ β
  blen : ∀ X, (σ X).length ≤ 2 ^ β

/-- The size invariant is monotone in `β`. -/
theorem CostInv.mono {S : Nat → Bool} {sm : Bool} {β β' : Nat} {ρ : Nat → Nat} {σ : Nat → Word}
    (h : CostInv S sm β ρ σ) (hle : β ≤ β') : CostInv S sm β' ρ σ :=
  ⟨Nat.le_trans h.hβ hle, fun x hx => Nat.le_trans (h.small x hx) hle,
    fun x => Nat.le_trans (h.big x) (two_pow_le hle),
    fun hsm X => Nat.le_trans (h.slen hsm X) hle,
    fun X => Nat.le_trans (h.blen X) (two_pow_le hle)⟩

/-- The size invariant survives updating a number variable by a suitably bounded value. -/
theorem CostInv.updNum {S : Nat → Bool} {sm : Bool} {β : Nat} {ρ : Nat → Nat} {σ : Nat → Word}
    (h : CostInv S sm β ρ σ) (y v : Nat) (hs : S y = true → v ≤ β) (hb : v ≤ 2 ^ β) :
    CostInv S sm β (updateEnv ρ y v) σ := by
  refine ⟨h.hβ, fun x hx => ?_, fun x => ?_, h.slen, h.blen⟩
  · by_cases hxy : x = y
    · subst hxy; rw [updateEnv_same]; exact hs hx
    · rw [updateEnv_ne _ _ hxy]; exact h.small x hx
  · by_cases hxy : x = y
    · subst hxy; rw [updateEnv_same]; exact hb
    · rw [updateEnv_ne _ _ hxy]; exact h.big x

/-- The size invariant survives updating a string variable by a suitably short word. -/
theorem CostInv.updStr {S : Nat → Bool} {sm : Bool} {β : Nat} {ρ : Nat → Nat} {σ : Nat → Word}
    (h : CostInv S sm β ρ σ) (Y : Nat) (w : Word) (hs : sm = true → w.length ≤ β)
    (hb : w.length ≤ 2 ^ β) : CostInv S sm β ρ (updateEnv σ Y w) := by
  refine ⟨h.hβ, h.small, h.big, fun hsm X => ?_, fun X => ?_⟩
  · by_cases hXY : X = Y
    · subst hXY; rw [updateEnv_same]; exact hs hsm
    · rw [updateEnv_ne _ _ hXY]; exact h.slen hsm X
  · by_cases hXY : X = Y
    · subst hXY; rw [updateEnv_same]; exact hb
    · rw [updateEnv_ne _ _ hXY]; exact h.blen X

/-- Every natural number is below the corresponding power of two. -/
theorem lt_two_pow_self' : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have h := lt_two_pow_self' n
      rw [Nat.pow_succ]; omega

/-- For `β ≥ 2` and `p ≥ 1`, the product `β * p` is at most the power `β ^ p`. -/
theorem mul_le_pow {β : Nat} (hβ : 2 ≤ β) : ∀ p : Nat, 1 ≤ p → β * p ≤ β ^ p
  | 0, h => absurd h (by decide)
  | 1, _ => by rw [Nat.mul_one, Nat.pow_one]
  | p + 2, _ => by
      have ih := mul_le_pow hβ (p + 1) (Nat.succ_pos p)
      have h1 : β ≤ β ^ (p + 1) := le_self_pow' hβ (Nat.succ_pos p)
      have h2 : β ^ (p + 2) = β * β ^ (p + 1) := by ring
      have h3 : β * (p + 2) = β * (p + 1) + β := by ring
      have h4 := Nat.mul_le_mul_right (β ^ (p + 1)) hβ
      rw [h2, h3]; omega

/-- For `β ≥ 2`, `β ^ m + 1 ≤ β ^ (m + 1)`. -/
theorem pow_succ_ge {β : Nat} (hβ : 2 ≤ β) (m : Nat) : β ^ m + 1 ≤ β ^ (m + 1) := by
  have h1 : 1 ≤ β ^ m := one_le_pow' (by omega) m
  have h2 : β ^ (m + 1) = β * β ^ m := by ring
  have h3 := Nat.mul_le_mul_right (β ^ m) hβ
  rw [h2]; omega

/-- Arithmetic of the lazy-binding case of the cost bound. -/
theorem bind_arith {B c₁ c₂ K x : Nat} (hB : 2 ≤ B) (hK : 1 ≤ K)
    (h : x ≤ B ^ c₂ * (1 + B ^ c₁ * K)) : 1 + x ≤ B ^ (c₁ + c₂ + 2) * K := by
  have hexp : B ^ c₂ * (1 + B ^ c₁ * K) = B ^ c₂ * 1 + B ^ (c₁ + c₂) * K := by ring
  rw [hexp] at h
  have ha : B ^ c₂ * 1 ≤ B ^ (c₁ + c₂) * K :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)) hK
  have h3 := pk_sum3 (c₁ + c₂) K hB (one_le_pk _ hB hK) ha (Nat.le_refl _)
  rw [Nat.add_assoc] at h3
  exact Nat.le_trans (Nat.add_le_add_left h 1) h3

/-- Arithmetic of the materialized-recursion cases of the cost bound: `lev` rows of `n` bits. -/
theorem rec_arith {B cb cs K n lev C₀ C₁ x : Nat} (hB : 2 ≤ B) (hK : 1 ≤ K) (hn : n ≤ B)
    (hlev : lev ≤ B) (h0 : C₀ ≤ n * (B ^ cb * K)) (h1 : C₁ ≤ n * (B ^ cs * K))
    (hx : x ≤ C₀ + lev * C₁) : 1 + x ≤ B ^ (max cb cs + 4) * K := by
  have e0 : C₀ ≤ B ^ (max cb cs + 2) * K := by
    have h := Nat.le_trans h0 (Nat.mul_le_mul hn (Nat.le_refl _))
    have h' : B * (B ^ cb * K) = B ^ (cb + 1) * K := by ring
    rw [h'] at h
    exact Nat.le_trans h (pk_mono K hB (by omega))
  have e1 : lev * C₁ ≤ B ^ (max cb cs + 2) * K := by
    have h := Nat.mul_le_mul hlev (Nat.le_trans h1 (Nat.mul_le_mul hn (Nat.le_refl _)))
    have h' : B * (B * (B ^ cs * K)) = B ^ (cs + 2) * K := by ring
    rw [h'] at h
    exact Nat.le_trans h (pk_mono K hB (by omega))
  have h3 := pk_sum3 (max cb cs + 2) K hB (one_le_pk _ hB hK) e0 e1
  rw [Nat.add_assoc] at h3
  exact Nat.le_trans (Nat.add_le_add_left hx 1) h3

/-- **Generic step-count bound.** For a sharply bounded witness program under the size invariant
with parameter `β`, with in-range string queries costing at most `Q`, computing any bit (of small
index when `sm` holds) takes at most `β ^ W.cexp * (1 + Q)` steps. Instantiating `β` with a
polynomial in the input length gives polynomial time for `V¹` programs; instantiating `β` with
`2 ^ O(n)` gives exponential time for all `V¹₂` programs. -/
theorem cost_le (sm : Bool) (W : SWit) : ∀ (S : Nat → Bool) (β Q : Nat) (ρ : Nat → Nat)
    (σ : Nat → Word) (q : Nat → Nat → Nat) (i : Nat), W.sharp sm S = true →
    CostInv S sm β ρ σ → (∀ X j, j < (σ X).length → q X j ≤ Q) → (sm = true → i ≤ β) →
    W.cost ρ σ q i ≤ β ^ W.cexp * (1 + Q) := by
  induction W with
  | comp v φ =>
    intro S β Q ρ σ q i hs hI hq hi
    refine satCost_le sm q Q _ hq φ (updateEnv S v sm) β (updateEnv ρ v i) hs hI.hβ ?_ hI.slen
    intro z hz
    by_cases hzv : z = v
    · subst hzv
      rw [updateEnv_same] at hz ⊢
      exact hi hz
    · rw [updateEnv_ne _ _ hzv] at hz ⊢
      exact hI.small z hz
  | bind Y t W₁ W₂ ih₁ ih₂ =>
    intro S β Q ρ σ q i hs hI hq hi
    have hs' : ((!sm || smallTerm S sm t) && (W₁.sharp sm S && W₂.sharp sm S)) = true := hs
    simp only [Bool.and_eq_true] at hs'
    have hpe := NumTerm.polyExp_pos t
    have hβ := hI.hβ
    have hββ : β ≤ β ^ t.polyExp := le_self_pow' hβ hpe
    have hβ' : 2 ≤ β ^ t.polyExp := Nat.le_trans hβ hββ
    have hI' : CostInv S sm (β ^ t.polyExp) ρ σ := hI.mono hββ
    have hn_big : t.eval ρ σ ≤ 2 ^ (β ^ t.polyExp) :=
      Nat.le_trans (evalLen_le_two_pow β (by omega) ρ _ hI.big hI.blen t)
        (two_pow_le (mul_le_pow hβ _ hpe))
    have hn_small : sm = true → t.eval ρ σ ≤ β ^ t.polyExp := by
      intro hsm
      have ht : smallTerm S sm t = true := by
        have h := hs'.1
        rw [hsm] at h ⊢
        exact h
      exact smallTerm_le S sm β hβ ρ _ hI.small hI.slen t ht
    have hcost₁ : ∀ j, j < t.eval ρ σ →
        W₁.cost ρ σ q j ≤ (β ^ t.polyExp) ^ W₁.cexp * (1 + Q) :=
      fun j hj => ih₁ S _ Q ρ σ q j hs'.2.1 hI' hq
        fun hsm => Nat.le_trans (Nat.le_of_lt hj) (hn_small hsm)
    have hI₂ : CostInv S sm (β ^ t.polyExp) ρ
        (updateEnv σ Y (tab (t.eval ρ σ) fun j => W₁.sem ρ σ j)) :=
      hI'.updStr Y _ (fun hsm => by rw [tab_length]; exact hn_small hsm)
        (by rw [tab_length]; exact hn_big)
    have hq₂ : ∀ X j, j < (updateEnv σ Y (tab (t.eval ρ σ) fun j => W₁.sem ρ σ j) X).length →
        updateEnv q Y (fun j => W₁.cost ρ σ q j) X j ≤ (β ^ t.polyExp) ^ W₁.cexp * (1 + Q) := by
      intro X j hj
      by_cases hX : X = Y
      · subst hX
        rw [updateEnv_same, tab_length] at hj
        rw [updateEnv_same]
        exact hcost₁ j hj
      · rw [updateEnv_ne _ _ hX] at hj ⊢
        exact Nat.le_trans (hq X j hj) (Nat.le_trans (Nat.le_add_left Q 1)
          (Nat.le_mul_of_pos_left _ (one_le_pow' (by omega) _)))
    have h₂ := ih₂ S _ _ ρ _ _ i hs'.2.2 hI₂ hq₂ fun hsm => Nat.le_trans (hi hsm) hββ
    show 1 + W₂.cost ρ (updateEnv σ Y (tab (t.eval ρ σ) fun j => W₁.sem ρ σ j))
        (updateEnv q Y fun j => W₁.cost ρ σ q j) i ≤
      β ^ (t.polyExp * (W₁.cexp + W₂.cexp + 2)) * (1 + Q)
    rw [Nat.pow_mul]
    exact bind_arith hβ' (Nat.le_add_right 1 Q) h₂
  | ite C W₁ W₂ ihC ih₁ ih₂ =>
    intro S β Q ρ σ q i hs hI hq hi
    have hs' : (C.sharp sm S && (W₁.sharp sm S && W₂.sharp sm S)) = true := hs
    simp only [Bool.and_eq_true] at hs'
    have hβ := hI.hβ
    have hK : 1 ≤ 1 + Q := Nat.le_add_right 1 Q
    have hC := Nat.le_trans (ihC S β Q ρ σ q 0 hs'.1 hI hq fun _ => Nat.zero_le β)
      (pk_mono (1 + Q) hβ (Nat.le_max_left C.cexp (max W₁.cexp W₂.cexp)))
    have h1 := Nat.le_trans (ih₁ S β Q ρ σ q i hs'.2.1 hI hq hi)
      (pk_mono (1 + Q) hβ (Nat.le_trans (Nat.le_max_left W₁.cexp W₂.cexp)
        (Nat.le_max_right C.cexp _)))
    have h2 := Nat.le_trans (ih₂ S β Q ρ σ q i hs'.2.2 hI hq hi)
      (pk_mono (1 + Q) hβ (Nat.le_trans (Nat.le_max_right W₁.cexp W₂.cexp)
        (Nat.le_max_right C.cexp _)))
    have hb : (if C.sem ρ σ 0 = true then W₁.cost ρ σ q i else W₂.cost ρ σ q i) ≤
        β ^ max C.cexp (max W₁.cexp W₂.cexp) * (1 + Q) := by
      cases C.sem ρ σ 0 with
      | true => exact h1
      | false => exact h2
    exact pk_sum3 _ _ hβ (one_le_pk _ hβ hK) hC hb
  | hrec y X t s b s0 s1 ihb ih0 ih1 =>
    intro S β Q ρ σ q i hs hI hq hi
    have hs' : (smallTerm S sm t && ((!S y || smallTerm S sm s) &&
        (b.sharp sm S && (s0.sharp sm S && s1.sharp sm S)))) = true := hs
    simp only [Bool.and_eq_true] at hs'
    have hβ := hI.hβ
    have hK : 1 ≤ 1 + Q := Nat.le_add_right 1 Q
    have hm : 1 ≤ max t.polyExp s.polyExp :=
      Nat.le_trans (NumTerm.polyExp_pos t) (Nat.le_max_left _ _)
    have hβm : β ^ max t.polyExp s.polyExp + 1 ≤ β ^ (max t.polyExp s.polyExp + 1) :=
      pow_succ_ge hβ _
    have hββ : β ≤ β ^ (max t.polyExp s.polyExp + 1) := le_self_pow' hβ (Nat.succ_pos _)
    have hB : 2 ≤ β ^ (max t.polyExp s.polyExp + 1) := Nat.le_trans hβ hββ
    have hI' := hI.mono hββ
    have hn : t.eval ρ σ ≤ β ^ (max t.polyExp s.polyExp + 1) :=
      Nat.le_trans (smallTerm_le S sm β hβ ρ _ hI.small hI.slen t hs'.1)
        (Nat.pow_le_pow_right (by omega) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _)))
    have hu_big : s.eval ρ σ ≤ 2 ^ (β * s.polyExp) :=
      evalLen_le_two_pow β (by omega) ρ _ hI.big hI.blen s
    have hβs : β * s.polyExp ≤ β ^ max t.polyExp s.polyExp :=
      Nat.le_trans (Nat.mul_le_mul_left β (Nat.le_max_right _ _)) (mul_le_pow hβ _ hm)
    have hβs' : β * s.polyExp ≤ β ^ (max t.polyExp s.polyExp + 1) := by omega
    have hlev : blen (s.eval ρ σ) ≤ β ^ (max t.polyExp s.polyExp + 1) :=
      Nat.le_trans (blen_le_of_le_pow _ _ hu_big) (Nat.le_trans (Nat.add_le_add_right hβs 1) hβm)
    have hu_small : S y = true → s.eval ρ σ ≤ β ^ (max t.polyExp s.polyExp + 1) := by
      intro hSy
      have hss : smallTerm S sm s = true := by
        have h := hs'.2.1
        rw [hSy] at h
        exact h
      exact Nat.le_trans (smallTerm_le S sm β hβ ρ _ hI.small hI.slen s hss)
        (Nat.pow_le_pow_right (by omega) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _)))
    have hn2 : t.eval ρ σ ≤ 2 ^ β ^ (max t.polyExp s.polyExp + 1) :=
      Nat.le_trans hn (Nat.le_of_lt (lt_two_pow_self' _))
    have hbase : sumTo (t.eval ρ σ) (fun j => b.cost ρ σ q j) ≤
        t.eval ρ σ * ((β ^ (max t.polyExp s.polyExp + 1)) ^ b.cexp * (1 + Q)) :=
      sumTo_le _ _ _ fun j hj => ihb S _ Q ρ σ q j hs'.2.2.1 hI' hq
        fun _ => Nat.le_trans (Nat.le_of_lt hj) hn
    have hstepI : ∀ (p : Nat) (g : Nat → Bool), p ≤ s.eval ρ σ →
        CostInv S sm (β ^ (max t.polyExp s.polyExp + 1)) (updateEnv ρ y p)
          (updateEnv σ X (tab (t.eval ρ σ) g)) := fun p g hp =>
      (hI'.updNum y p (fun hSy => Nat.le_trans hp (hu_small hSy))
        (Nat.le_trans hp (Nat.le_trans hu_big (two_pow_le hβs')))).updStr X _
          (fun _ => by rw [tab_length]; exact hn) (by rw [tab_length]; exact hn2)
    have hstepq : ∀ (g : Nat → Bool) (Z j : Nat),
        j < (updateEnv σ X (tab (t.eval ρ σ) g) Z).length →
        updateEnv q X (fun _ => 0) Z j ≤ Q := by
      intro g Z j hj
      by_cases hZ : Z = X
      · subst hZ; rw [updateEnv_same]; exact Nat.zero_le _
      · rw [updateEnv_ne _ _ hZ] at hj ⊢; exact hq Z j hj
    have hstep0 : ∀ (p : Nat) (g : Nat → Bool), p ≤ s.eval ρ σ →
        sumTo (t.eval ρ σ) (fun j => s0.cost (updateEnv ρ y p)
          (updateEnv σ X (tab (t.eval ρ σ) g)) (updateEnv q X fun _ => 0) j) ≤
        t.eval ρ σ * ((β ^ (max t.polyExp s.polyExp + 1)) ^ max s0.cexp s1.cexp * (1 + Q)) :=
      fun p g hp => sumTo_le _ _ _ fun j hj => Nat.le_trans
        (ih0 S _ Q _ _ _ j hs'.2.2.2.1 (hstepI p g hp) (hstepq g)
          fun _ => Nat.le_trans (Nat.le_of_lt hj) hn)
        (pk_mono (1 + Q) hB (Nat.le_max_left _ _))
    have hstep1 : ∀ (p : Nat) (g : Nat → Bool), p ≤ s.eval ρ σ →
        sumTo (t.eval ρ σ) (fun j => s1.cost (updateEnv ρ y p)
          (updateEnv σ X (tab (t.eval ρ σ) g)) (updateEnv q X fun _ => 0) j) ≤
        t.eval ρ σ * ((β ^ (max t.polyExp s.polyExp + 1)) ^ max s0.cexp s1.cexp * (1 + Q)) :=
      fun p g hp => sumTo_le _ _ _ fun j hj => Nat.le_trans
        (ih1 S _ Q _ _ _ j hs'.2.2.2.2 (hstepI p g hp) (hstepq g)
          fun _ => Nat.le_trans (Nat.le_of_lt hj) hn)
        (pk_mono (1 + Q) hB (Nat.le_max_right _ _))
    have hcost := hrecCost_le (t.eval ρ σ) y X ρ σ
      (hrecFn (t.eval ρ σ) y X ρ σ (fun j => b.sem ρ σ j) (fun ρ' σ' j => s0.sem ρ' σ' j)
        (fun ρ' σ' j => s1.sem ρ' σ' j))
      (sumTo (t.eval ρ σ) fun j => b.cost ρ σ q j)
      (fun ρ' σ' => sumTo (t.eval ρ σ) fun j => s0.cost ρ' σ' (updateEnv q X fun _ => 0) j)
      (fun ρ' σ' => sumTo (t.eval ρ σ) fun j => s1.cost ρ' σ' (updateEnv q X fun _ => 0) j)
      _ _ (s.eval ρ σ) hbase (fun p hp => hstep0 p _ hp) (fun p hp => hstep1 p _ hp)
      (s.eval ρ σ) (Nat.le_refl _)
    have hfin := rec_arith hB hK hn hlev (Nat.le_refl _) (Nat.le_refl _) hcost
    show _ ≤ β ^ ((max t.polyExp s.polyExp + 1) * (max b.cexp (max s0.cexp s1.cexp) + 4)) * (1 + Q)
    rw [Nat.pow_mul]
    exact hfin
  | lrec y X t s b st ihb ihs =>
    intro S β Q ρ σ q i hs hI hq hi
    have hs' : (smallTerm S sm t && (smallTerm S sm s && (b.sharp sm S && st.sharp sm S))) = true :=
      hs
    simp only [Bool.and_eq_true] at hs'
    have hβ := hI.hβ
    have hK : 1 ≤ 1 + Q := Nat.le_add_right 1 Q
    have hββ : β ≤ β ^ (max t.polyExp s.polyExp + 1) := le_self_pow' hβ (Nat.succ_pos _)
    have hB : 2 ≤ β ^ (max t.polyExp s.polyExp + 1) := Nat.le_trans hβ hββ
    have hI' := hI.mono hββ
    have hn : t.eval ρ σ ≤ β ^ (max t.polyExp s.polyExp + 1) :=
      Nat.le_trans (smallTerm_le S sm β hβ ρ _ hI.small hI.slen t hs'.1)
        (Nat.pow_le_pow_right (by omega) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _)))
    have hu : s.eval ρ σ ≤ β ^ (max t.polyExp s.polyExp + 1) :=
      Nat.le_trans (smallTerm_le S sm β hβ ρ _ hI.small hI.slen s hs'.2.1)
        (Nat.pow_le_pow_right (by omega) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _)))
    have hn2 : t.eval ρ σ ≤ 2 ^ β ^ (max t.polyExp s.polyExp + 1) :=
      Nat.le_trans hn (Nat.le_of_lt (lt_two_pow_self' _))
    have hbase : sumTo (t.eval ρ σ) (fun j => b.cost ρ σ q j) ≤
        t.eval ρ σ * ((β ^ (max t.polyExp s.polyExp + 1)) ^ b.cexp * (1 + Q)) :=
      sumTo_le _ _ _ fun j hj => ihb S _ Q ρ σ q j hs'.2.2.1 hI' hq
        fun _ => Nat.le_trans (Nat.le_of_lt hj) hn
    have hstep : ∀ (z : Nat) (g : Nat → Bool), z < s.eval ρ σ →
        sumTo (t.eval ρ σ) (fun j => st.cost (updateEnv ρ y z)
          (updateEnv σ X (tab (t.eval ρ σ) g)) (updateEnv q X fun _ => 0) j) ≤
        t.eval ρ σ * ((β ^ (max t.polyExp s.polyExp + 1)) ^ st.cexp * (1 + Q)) := by
      intro z g hz
      have hzB : z ≤ β ^ (max t.polyExp s.polyExp + 1) := Nat.le_trans (Nat.le_of_lt hz) hu
      refine sumTo_le _ _ _ fun j hj => ihs S _ Q _ _ _ j hs'.2.2.2 ?_ ?_
        fun _ => Nat.le_trans (Nat.le_of_lt hj) hn
      · exact (hI'.updNum y z (fun _ => hzB)
          (Nat.le_trans hzB (Nat.le_of_lt (lt_two_pow_self' _)))).updStr X _
            (fun _ => by rw [tab_length]; exact hn) (by rw [tab_length]; exact hn2)
      · intro Z j' hj'
        by_cases hZ : Z = X
        · subst hZ; rw [updateEnv_same]; exact Nat.zero_le _
        · rw [updateEnv_ne _ _ hZ] at hj' ⊢; exact hq Z j' hj'
    have hcost := lrecCost_le (t.eval ρ σ) y X ρ σ
      (lrecFn (t.eval ρ σ) y X ρ σ (fun j => b.sem ρ σ j) (fun ρ' σ' j => st.sem ρ' σ' j))
      (sumTo (t.eval ρ σ) fun j => b.cost ρ σ q j)
      (fun ρ' σ' => sumTo (t.eval ρ σ) fun j => st.cost ρ' σ' (updateEnv q X fun _ => 0) j)
      _ _ hbase (s.eval ρ σ) (fun z hz => hstep z _ hz)
    have hfin := rec_arith hB hK hn hu (Nat.le_refl _) (Nat.le_refl _) hcost
    show _ ≤ β ^ ((max t.polyExp s.polyExp + 1) * (max b.cexp st.cexp + 4)) * (1 + Q)
    rw [Nat.pow_mul]
    exact hfin

/-! ## Section 7: `EXP` Witnessing for `V¹₂`, the Sharply Bounded Fragment `V¹`, and `P` Witnessing -/

/-- If every number variable is small and strings count as small, every term is small. -/
theorem smallTerm_all (S : Nat → Bool) (hS : ∀ x, S x = true) : ∀ t : NumTerm,
    smallTerm S true t = true
  | .var x => hS x
  | .zero | .one | .len _ => rfl
  | .add t₁ t₂ | .mul t₁ t₂ => by
      show (smallTerm S true t₁ && smallTerm S true t₂) = true
      rw [smallTerm_all S hS t₁, smallTerm_all S hS t₂]; rfl

/-- Marking one more variable as small keeps an all-small marking all-small. -/
theorem updateEnv_all_true (S : Nat → Bool) (hS : ∀ x, S x = true) (x : Nat) :
    ∀ z, updateEnv S x true z = true := by
  intro z
  by_cases hz : z = x
  · subst hz; exact updateEnv_same _ _ _
  · rw [updateEnv_ne _ _ hz]; exact hS z

/-- If every number variable is small and strings count as small, every formula is sharply
bounded (this is the exponential-time reading of the cost model). -/
theorem sharp_all : ∀ (φ : SigmaB0Form) (S : Nat → Bool), (∀ x, S x = true) → sharp true φ S = true
  | .eq _ _, _, _ | .le _ _, _, _ | .lt _ _, _, _ | .mem _ _, _, _ | .const _, _, _ => rfl
  | .neg φ, S, h => sharp_all φ S h
  | .and φ ψ, S, h | .or φ ψ, S, h => by
      show (sharp true φ S && sharp true ψ S) = true
      rw [sharp_all φ S h, sharp_all ψ S h]; rfl
  | .bAll x b φ, S, h | .bEx x b φ, S, h => by
      show (smallTerm S true b && sharp true φ (updateEnv S x true)) = true
      rw [smallTerm_all S h b, sharp_all φ _ (updateEnv_all_true S h x)]; rfl

/-- If every number variable is small and strings count as small, every witness program is
sharply bounded. -/
theorem SWit.sharp_all (W : SWit) : ∀ (S : Nat → Bool), (∀ x, S x = true) → W.sharp true S = true := by
  induction W with
  | comp v φ => intro S h; exact PNP.SecondOrderPSpaceExpArith.sharp_all φ _ (updateEnv_all_true S h v)
  | bind Y t W₁ W₂ ih₁ ih₂ =>
    intro S h
    show ((!true || smallTerm S true t) && (W₁.sharp true S && W₂.sharp true S)) = true
    rw [smallTerm_all S h t, ih₁ S h, ih₂ S h]; rfl
  | ite C W₁ W₂ ihC ih₁ ih₂ =>
    intro S h
    show (C.sharp true S && (W₁.sharp true S && W₂.sharp true S)) = true
    rw [ihC S h, ih₁ S h, ih₂ S h]; rfl
  | hrec y X t s b s0 s1 ihb ih0 ih1 =>
    intro S h
    show (smallTerm S true t && ((!S y || smallTerm S true s) &&
      (b.sharp true S && (s0.sharp true S && s1.sharp true S)))) = true
    rw [smallTerm_all S h t, smallTerm_all S h s, ihb S h, ih0 S h, ih1 S h, h y]; rfl
  | lrec y X t s b st ihb ihs =>
    intro S h
    show (smallTerm S true t && (smallTerm S true s && (b.sharp true S && st.sharp true S))) = true
    rw [smallTerm_all S h t, smallTerm_all S h s, ihb S h, ihs S h]; rfl

/-- **Exponential-time witness.** A witness program `prog` for a bounded set of length `len`
together with constants `c`, `k` such that on all inputs of size `n` every bit of the set is
computed by the materializing evaluator within `2 ^ (c * (n + 2) ^ k)` steps (input string
queries cost one step each). -/
structure ExpTimeWitness where
  prog : SWit
  len : NumTerm
  c : Nat
  k : Nat
  runs : ∀ (n : Nat) (ρ : Nat → Nat) (σ : Nat → Word), SizeLe n ρ σ → ∀ i, i < len.eval ρ σ →
    prog.cost ρ σ (fun _ _ => 0) i ≤ 2 ^ (c * (n + 2) ^ k)

/-- Every witness program is an exponential-time witness, with explicit constants. -/
def ExpTimeWitness.ofProg (W : SWit) (t : NumTerm) : ExpTimeWitness where
  prog := W
  len := t
  c := t.polyExp * W.cexp
  k := 1
  runs := by
    intro n ρ σ hsz i hi
    have hpe := NumTerm.polyExp_pos t
    have hn1 : 2 ^ n ≤ 2 ^ (n + 1) := two_pow_le (Nat.le_succ n)
    have hi' : i ≤ 2 ^ ((n + 1) * t.polyExp) :=
      Nat.le_trans (Nat.le_of_lt hi) (evalLen_le_two_pow (n + 1) (Nat.succ_pos n) ρ _
        (fun x => Nat.le_trans (hsz.1 x) hn1) (fun X => Nat.le_trans (hsz.2 X) hn1) t)
    have hnn : 2 ^ n ≤ 2 ^ ((n + 1) * t.polyExp) :=
      Nat.le_trans hn1 (two_pow_le (Nat.le_mul_of_pos_right _ hpe))
    have hβ : 2 ≤ 2 ^ ((n + 1) * t.polyExp) :=
      two_pow_le (a := 1) (Nat.mul_pos (Nat.succ_pos n) hpe)
    have hbig : 2 ^ ((n + 1) * t.polyExp) ≤ 2 ^ 2 ^ ((n + 1) * t.polyExp) :=
      Nat.le_of_lt (lt_two_pow_self' _)
    have hI : CostInv (fun _ => true) true (2 ^ ((n + 1) * t.polyExp)) ρ σ :=
      ⟨hβ, fun x _ => Nat.le_trans (hsz.1 x) hnn,
        fun x => Nat.le_trans (Nat.le_trans (hsz.1 x) hnn) hbig,
        fun _ X => Nat.le_trans (hsz.2 X) hnn,
        fun X => Nat.le_trans (Nat.le_trans (hsz.2 X) hnn) hbig⟩
    have h := cost_le true W (fun _ => true) _ 0 ρ σ (fun _ _ => 0) i
      (W.sharp_all _ fun _ => rfl) hI (fun _ _ _ => Nat.le_refl 0) (fun _ => hi')
    rw [← Nat.pow_mul, Nat.add_zero, Nat.mul_one] at h
    refine Nat.le_trans h (two_pow_le ?_)
    rw [Nat.pow_one]
    calc (n + 1) * t.polyExp * W.cexp = t.polyExp * W.cexp * (n + 1) := by ring
      _ ≤ t.polyExp * W.cexp * (n + 2) := Nat.mul_le_mul_left _ (Nat.le_succ _)

/-- **Theorem 2 (Buss 1986, `V¹₂` witnessing in `EXP`).** Every `V¹₂` derivation of a `Σ¹_1`
formula `∃X ≤ t, φ` from `Σ^B_0` hypotheses `Γ` yields an exponential-time witness: a program
whose table satisfies `φ` whenever `Γ` holds, and each bit of which is computed by the
materializing evaluator in `2 ^ (c * (n + 2) ^ k)` steps. -/
theorem v12_sigma11b_witnessing_exp {Γ : List SigmaB0Form} {X : Nat} {t : NumTerm}
    {φ : SigmaB0Form} (q : V12Proof Γ [.ex X t φ]) :
    ∃ W : ExpTimeWitness, W.len = t ∧
      ∀ (ρ : Nat → Nat) (σ : Nat → Word), (∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) →
        satSigmaB0 ρ (updateEnv σ X (tab (t.eval ρ σ) (W.prog.sem ρ σ))) φ = true := by
  refine ⟨ExpTimeWitness.ofProg (extract q).head t, rfl, fun ρ σ hΓ => ?_⟩
  rcases extract_spec q ρ σ hΓ with h | h
  · exact h
  · exact h.elim

/-- `smallTerm` depends only on the marking of the variables occurring in the term. -/
theorem smallTerm_congr (sm : Bool) (S S' : Nat → Bool) : ∀ t : NumTerm,
    (∀ x, x ≤ t.maxVar → S x = S' x) → smallTerm S sm t = smallTerm S' sm t
  | .var x, h => h x (Nat.le_refl x)
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add t₁ t₂, h | .mul t₁ t₂, h => by
      show (smallTerm S sm t₁ && smallTerm S sm t₂) = (smallTerm S' sm t₁ && smallTerm S' sm t₂)
      rw [smallTerm_congr sm S S' t₁ fun x hx => h x (Nat.le_trans hx (Nat.le_max_left _ _)),
        smallTerm_congr sm S S' t₂ fun x hx => h x (Nat.le_trans hx (Nat.le_max_right _ _))]

/-- `sharp` depends only on the marking of the variables occurring in the formula. -/
theorem sharp_congr (sm : Bool) : ∀ (φ : SigmaB0Form) (S S' : Nat → Bool),
    (∀ x, x ≤ φ.maxVar → S x = S' x) → sharp sm φ S = sharp sm φ S'
  | .eq _ _, _, _, _ | .le _ _, _, _, _ | .lt _ _, _, _, _ | .mem _ _, _, _, _
  | .const _, _, _, _ => rfl
  | .neg φ, S, S', h => sharp_congr sm φ S S' h
  | .and φ ψ, S, S', h | .or φ ψ, S, S', h => by
      show (sharp sm φ S && sharp sm ψ S) = (sharp sm φ S' && sharp sm ψ S')
      rw [sharp_congr sm φ S S' fun x hx => h x (Nat.le_trans hx (Nat.le_max_left _ _)),
        sharp_congr sm ψ S S' fun x hx => h x (Nat.le_trans hx (Nat.le_max_right _ _))]
  | .bAll x b φ, S, S', h | .bEx x b φ, S, S', h => by
      have h1 := smallTerm_congr sm S S' b fun z hz => h z
        (Nat.le_trans hz (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
      have h2 := sharp_congr sm φ (updateEnv S x true) (updateEnv S' x true) fun z hz => by
        by_cases hzx : z = x
        · subst hzx; rw [updateEnv_same, updateEnv_same]
        · rw [updateEnv_ne _ _ hzx, updateEnv_ne _ _ hzx]
          exact h z (Nat.le_trans hz (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
      show (smallTerm S sm b && sharp sm φ (updateEnv S x true)) =
        (smallTerm S' sm b && sharp sm φ (updateEnv S' x true))
      rw [h1, h2]

/-- The condition program of a sharply bounded formula is sharply bounded. -/
theorem sharp_condOf (sm : Bool) (c : SigmaB0Form) (S : Nat → Bool) (h : sharp sm c S = true) :
    (condOf c).sharp sm S = true := by
  show sharp sm c (updateEnv S (c.maxVar + 1) sm) = true
  rw [sharp_congr sm c _ S fun x hx => updateEnv_ne S sm (Nat.ne_of_lt (Nat.lt_succ_of_le hx))]
  exact h

/-- The matrix of a strict `Σ¹_1` formula is sharply bounded relative to the small variables `S`
(the `Σ¹_1` formulas admitted in cuts and contractions of `V¹` derivations). -/
def Sig11.sharpS (S : Nat → Bool) : Sig11 → Bool
  | .s0 _ => true
  | .ex _ _ φ => sharp false φ S

/-- The `V¹` restriction of a derivation relative to a set `S` of small (length-sized) number
variables: all cut, contraction, and comprehension formulas are sharply bounded, and induction is
`Σ¹_1`-`PIND` on formulas whose string quantifier has small (polynomial-length) bound `t`, with
a non-small eigenvariable. -/
def SOProof.IsV1 (S : Nat → Bool) {T : Theory} {Γ : List SigmaB0Form} {Δ : List Sig11} :
    SOProof T Γ Δ → Prop
  | .ax _ _ _ => True
  | .weakL _ q => q.IsV1 S
  | .weakR _ q => q.IsV1 S
  | .exchR _ _ _ q => q.IsV1 S
  | .contrR δ q => δ.sharpS S = true ∧ q.IsV1 S
  | .negR _ q => q.IsV1 S
  | .cutS0 φ q₁ q₂ => sharp false φ S = true ∧ q₁.IsV1 S ∧ q₂.IsV1 S
  | .exR _ F _ q => sharp false F.bitForm (updateEnv S F.bitVar false) = true ∧ q.IsV1 S
  | .cutS1 _ _ _ ψ _ q₁ q₂ => sharp false ψ S = true ∧ q₁.IsV1 S ∧ q₂.IsV1 S
  | .pind _ _ y _ t _ _ _ q₀ q₁ q₂ =>
      smallTerm S false t = true ∧ S y = false ∧ q₀.IsV1 S ∧ q₁.IsV1 S ∧ q₂.IsV1 S
  | .ind _ _ _ _ _ _ _ _ _ _ => False

/-- `V¹` (the polynomial-time fragment, corresponding to Cook–Nguyen's `V¹` / Buss's `S¹₂` with
set parameters): `U¹₂` derivations satisfying the `V¹` restriction relative to the small
variables `S`. -/
structure V1Proof (S : Nat → Bool) (Γ : List SigmaB0Form) (Δ : List Sig11) where
  proof : U12Proof Γ Δ
  isV1 : proof.IsV1 S

/-- **Syntactic inclusion `V¹ ⊆ U¹₂`:** a `V¹` derivation is in particular a `U¹₂` derivation. -/
def v1_to_u12 {S : Nat → Bool} {Γ : List SigmaB0Form} {Δ : List Sig11} (q : V1Proof S Γ Δ) :
    U12Proof Γ Δ := q.proof

/-- **Soundness of `V¹`.** -/
theorem v1_sound {S : Nat → Bool} {Γ : List SigmaB0Form} {Δ : List Sig11} (q : V1Proof S Γ Δ)
    (ρ : Nat → Nat) (σ : Nat → Word) (hΓ : ∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) :
    ∃ δ ∈ Δ, SOSat ρ σ δ.toSO :=
  soProof_sound q.proof ρ σ hΓ

/-- Programs extracted from derivations satisfying the `V¹` restriction are sharply bounded. -/
theorem extract_sharp (S : Nat → Bool) {T : Theory} {Γ : List SigmaB0Form} {Δ : List Sig11}
    (q : SOProof T Γ Δ) : q.IsV1 S → WitList.All (fun w => w.sharp false S = true) Δ (extract q) := by
  induction q with
  | ax φ Δ h => intro _; exact WitList.all_dflt (fun w => w.sharp false S = true) rfl Δ
  | weakL h q ih => intro hv; exact ih hv
  | weakR δ q ih =>
    intro hv; exact WitList.all_weak (fun w => w.sharp false S = true) rfl δ _ (ih hv)
  | exchR Δ₁ δ₁ δ₂ q ih => intro hv; exact WitList.all_swap _ Δ₁ δ₁ δ₂ _ (ih hv)
  | contrR δ q ih =>
    intro hv
    have hv' : δ.sharpS S = true ∧ q.IsV1 S := hv
    refine WitList.all_contr (fun w => w.sharp false S = true) δ
      (fun X t φ w₁ w₂ hδ h₁ h₂ => ?_) _ (ih hv'.2)
    have hφ : sharp false φ S = true := by
      have h := hv'.1
      rw [hδ] at h
      exact h
    show ((true && (w₁.sharp false S && (condOf φ).sharp false S)) &&
      (w₁.sharp false S && w₂.sharp false S)) = true
    rw [h₁, h₂, sharp_condOf false φ S hφ]; rfl
  | negR φ q ih => intro hv; exact ih hv
  | @cutS0 Γ Δ φ q₁ q₂ ih₁ ih₂ =>
    intro hv
    have hv' : sharp false φ S = true ∧ q₁.IsV1 S ∧ q₂.IsV1 S := hv
    refine WitList.all_zip (fun w => w.sharp false S = true) _ (fun w₁ w₂ h₁ h₂ => ?_) Δ _ _
      (ih₂ hv'.2.2) (ih₁ hv'.2.1)
    show ((condOf φ).sharp false S && (w₁.sharp false S && w₂.sharp false S)) = true
    rw [h₁, h₂, sharp_condOf false φ S hv'.1]; rfl
  | exR X F φ q ih =>
    intro hv
    have hv' : sharp false F.bitForm (updateEnv S F.bitVar false) = true ∧ q.IsV1 S := hv
    exact ⟨hv'.1, ih hv'.2⟩
  | @cutS1 Γ Δ X Z t ψ hZ q₁ q₂ ih₁ ih₂ =>
    intro hv
    have hv' : sharp false ψ S = true ∧ q₁.IsV1 S ∧ q₂.IsV1 S := hv
    have hh : (extract q₁).head.sharp false S = true := (ih₁ hv'.2.1).1
    refine WitList.all_zip (fun w => w.sharp false S = true) _ (fun w₁ w₂ h₁ h₂ => ?_) Δ _ _ ?_
      (ih₁ hv'.2.1).2
    · show ((true && ((extract q₁).head.sharp false S && (condOf ψ).sharp false S)) &&
        (w₁.sharp false S && w₂.sharp false S)) = true
      rw [hh, h₁, h₂, sharp_condOf false ψ S hv'.1]; rfl
    · refine WitList.all_map (fun w => w.sharp false S = true) _ (fun w hw => ?_) Δ _ (ih₂ hv'.2.2)
      show (true && ((extract q₁).head.sharp false S && w.sharp false S)) = true
      rw [hh, hw]; rfl
  | @pind Γ hT x y X t s φ hf q₀ q₁ q₂ ih₀ ih₁ ih₂ =>
    intro hv
    have hv' : smallTerm S false t = true ∧ S y = false ∧ q₀.IsV1 S ∧ q₁.IsV1 S ∧ q₂.IsV1 S := hv
    have h0 : (extract q₀).head.sharp false S = true := (ih₀ hv'.2.2.1).1
    have h1 : (extract q₁).head.sharp false S = true := (ih₁ hv'.2.2.2.1).1
    have h2 : (extract q₂).head.sharp false S = true := (ih₂ hv'.2.2.2.2).1
    refine ⟨?_, trivial⟩
    show (smallTerm S false t && ((!S y || smallTerm S false s) &&
      ((extract q₀).head.sharp false S && ((extract q₁).head.sharp false S &&
        (extract q₂).head.sharp false S)))) = true
    rw [hv'.1, hv'.2.1, h0, h1, h2]; rfl
  | @ind Γ hT x y X t s φ hf q₀ q₁ ih₀ ih₁ => intro hv; exact hv.elim

/-- Size measure for the polynomial-time reading: inputs have size `n` in the sense of `SizeLe`
and, in addition, every small number variable has value at most `n`. -/
def SizeLeP (S : Nat → Bool) (n : Nat) (ρ : Nat → Nat) (σ : Nat → Word) : Prop :=
  SizeLe n ρ σ ∧ ∀ x, S x = true → ρ x ≤ n

/-- **Polynomial-time witness.** A witness program together with constants `c`, `k` such that
on all inputs of size `n` (with small variables bounded by `n`) every bit is computed by the
step-counting evaluator within `c * (n + 2) ^ k` steps (input string queries cost one step). -/
structure PTimeWitness (S : Nat → Bool) where
  prog : SWit
  c : Nat
  k : Nat
  runs : ∀ (n : Nat) (ρ : Nat → Nat) (σ : Nat → Word), SizeLeP S n ρ σ → ∀ i,
    prog.cost ρ σ (fun _ _ => 0) i ≤ c * (n + 2) ^ k

/-- Every sharply bounded witness program is a polynomial-time witness. -/
def PTimeWitness.ofSharp {S : Nat → Bool} (W : SWit) (h : W.sharp false S = true) :
    PTimeWitness S where
  prog := W
  c := 1
  k := W.cexp
  runs := by
    intro n ρ σ hsz i
    have hI : CostInv S false (n + 2) ρ σ :=
      ⟨Nat.le_add_left 2 n, fun x hx => Nat.le_trans (hsz.2 x hx) (Nat.le_add_right n 2),
        fun x => Nat.le_trans (hsz.1.1 x) (two_pow_le (Nat.le_add_right n 2)),
        fun hf => Bool.noConfusion hf,
        fun X => Nat.le_trans (hsz.1.2 X) (two_pow_le (Nat.le_add_right n 2))⟩
    have h1 := cost_le false W S (n + 2) 0 ρ σ (fun _ _ => 0) i h hI
      (fun _ _ _ => Nat.le_refl 0) (fun hf => Bool.noConfusion hf)
    rw [Nat.add_zero, Nat.mul_one] at h1
    rw [Nat.one_mul]
    exact h1

/-- **`V¹` witnessing in `P`.** Every `V¹` derivation of a `Σ¹_1` formula `∃X ≤ t, φ` from
`Σ^B_0` hypotheses `Γ` yields a polynomial-time witness whose table satisfies `φ` whenever `Γ`
holds. -/
theorem v1_sigma11b_witnessing_ptime {S : Nat → Bool} {Γ : List SigmaB0Form} {X : Nat}
    {t : NumTerm} {φ : SigmaB0Form} (q : V1Proof S Γ [.ex X t φ]) :
    ∃ W : PTimeWitness S,
      ∀ (ρ : Nat → Nat) (σ : Nat → Word), (∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) →
        satSigmaB0 ρ (updateEnv σ X (tab (t.eval ρ σ) (W.prog.sem ρ σ))) φ = true := by
  refine ⟨PTimeWitness.ofSharp (extract q.proof).head (extract_sharp S q.proof q.isV1).1,
    fun ρ σ hΓ => ?_⟩
  rcases extract_spec q.proof ρ σ hΓ with h | h
  · exact h
  · exact h.elim

/-! ## Section 8: Derived Rules and Freshness Toolkit -/

/-- Updating a key with its current value changes nothing. -/
theorem updateEnv_self {α : Type} (f : Nat → α) (k : Nat) : updateEnv f k (f k) = f := by
  funext x
  by_cases h : x = k
  · subst h; exact updateEnv_same _ _ _
  · exact updateEnv_ne _ _ h

/-- Renaming the string variable `X` to `Z` by substitution: `φ[Z/X]` holds iff `φ` holds with
`X` reassigned to the value of `Z`. -/
theorem sat_substStr_var (X Z : Nat) (φ : SigmaB0Form) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ (φ.substStr X (strVarDef Z)) = satSigmaB0 ρ (updateEnv σ X (σ Z)) φ := by
  rw [satSigmaB0_substStr, strVarDef_eval]

/-- String freshness is preserved by number-term substitution. -/
theorem StrFresh.substNum {Z x : Nat} {s : NumTerm} {φ : SigmaB0Form} (h : StrFresh Z φ)
    (hs : StrFreshT Z s) : StrFresh Z (φ.substNum x s) := by
  intro ρ σ w
  rw [satSigmaB0_substNum, satSigmaB0_substNum, hs, h]

/-- Number freshness is preserved by number-term substitution. -/
theorem NumFresh.substNum {y x : Nat} {s : NumTerm} {φ : SigmaB0Form} (h : NumFresh y φ)
    (hs : NumFreshT y s) : NumFresh y (φ.substNum x s) := by
  intro ρ σ v
  rw [sat_substNum_fresh x y v s φ ρ σ h, satSigmaB0_substNum,
    show s.eval (updateEnv ρ y v) σ = s.eval ρ σ from hs ρ _ v]

/-- String freshness of a sum of terms. -/
theorem StrFreshT.add {Z : Nat} {t₁ t₂ : NumTerm} (h₁ : StrFreshT Z t₁) (h₂ : StrFreshT Z t₂) :
    StrFreshT Z (.add t₁ t₂) := fun ρ σ w => by
  show t₁.eval ρ _ + t₂.eval ρ _ = _; rw [h₁, h₂]; rfl

/-- String freshness of a product of terms. -/
theorem StrFreshT.mul {Z : Nat} {t₁ t₂ : NumTerm} (h₁ : StrFreshT Z t₁) (h₂ : StrFreshT Z t₂) :
    StrFreshT Z (.mul t₁ t₂) := fun ρ σ w => by
  show t₁.eval ρ _ * t₂.eval ρ _ = _; rw [h₁, h₂]; rfl

/-- Number freshness of a sum of terms. -/
theorem NumFreshT.add {y : Nat} {t₁ t₂ : NumTerm} (h₁ : NumFreshT y t₁) (h₂ : NumFreshT y t₂) :
    NumFreshT y (.add t₁ t₂) := fun ρ L v => by
  show t₁.evalLen _ L + t₂.evalLen _ L = _; rw [h₁, h₂]; rfl

/-- Number freshness of a product of terms. -/
theorem NumFreshT.mul {y : Nat} {t₁ t₂ : NumTerm} (h₁ : NumFreshT y t₁) (h₂ : NumFreshT y t₂) :
    NumFreshT y (.mul t₁ t₂) := fun ρ L v => by
  show t₁.evalLen _ L * t₂.evalLen _ L = _; rw [h₁, h₂]; rfl

/-- The `Σ^B_0`-definable copy of string `Z` truncated or padded to length `t`. -/
def copyDef (Z : Nat) (t : NumTerm) (j : Nat) : SigmaB0StrDef :=
  { lenTerm := t, bitVar := j, bitForm := .mem (.var j) Z }

/-- Copying a string of the declared length returns the string itself. -/
theorem copyDef_eval (Z j : Nat) (t : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word)
    (h : (σ Z).length = t.eval ρ σ) : (copyDef Z t j).eval ρ σ = σ Z := by
  have h1 : (copyDef Z t j).eval ρ σ = tab (t.eval ρ σ) (OracleCircuit.lookup (σ Z)) := by
    dsimp only [SigmaB0StrDef.eval, copyDef, tab]
    apply List.map_congr_left
    intro i _
    show OracleCircuit.lookup (σ Z) (updateEnv ρ j i j) = _
    rw [updateEnv_same]
  rw [h1, ← h, tab_lookup_self]

/-- Derived rule: existential introduction by `Σ^B_0`-comprehension, with the matrix obligation
stated semantically (`φ` holds when `X` is the comprehension string `F`). -/
def SOProof.exI {T : Theory} {Γ : List SigmaB0Form} (X : Nat) (F : SigmaB0StrDef)
    (φ : SigmaB0Form) (Δ : List Sig11)
    (h : ∀ (ρ : Nat → Nat) (σ : Nat → Word), (∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) →
      satSigmaB0 ρ (updateEnv σ X (F.eval ρ σ)) φ = true) :
    SOProof T Γ (.ex X F.lenTerm φ :: Δ) :=
  .exR X F φ (.ax (φ.substStr X F) Δ fun ρ σ hΓ => by
    rw [satSigmaB0_substStr]; exact h ρ σ hΓ)

/-- Derived rule: case distinction on a `Σ^B_0` formula. -/
def SOProof.caseSplit {T : Theory} {Γ : List SigmaB0Form} {Δ : List Sig11} (ω : SigmaB0Form)
    (qpos : SOProof T (ω :: Γ) Δ) (qneg : SOProof T (.neg ω :: Γ) Δ) : SOProof T Γ Δ :=
  .cutS0 (.neg ω) (.negR ω qpos) qneg

/-- Derived rule: add a side formula to the right of a single-formula succedent. -/
def SOProof.addR {T : Theory} {Γ : List SigmaB0Form} {δ : Sig11} (δ' : Sig11)
    (q : SOProof T Γ [δ]) : SOProof T Γ [δ, δ'] :=
  .exchR [] δ' δ (.weakR δ' q)

/-- Row `e` of a table `w` with rows of width `n`: the word whose bit `k` is bit `e * n + k` of
`w`. -/
def rowOf (w : Word) (n e : Nat) : Word := tab n fun k => OracleCircuit.lookup w (e * n + k)

/-- A table row has the row width as its length. -/
@[simp] theorem rowOf_length (w : Word) (n e : Nat) : (rowOf w n e).length = n := tab_length _ _

/-- Bits of a table row are the corresponding bits of the table. -/
theorem lookup_rowOf (w : Word) (n e k : Nat) (hk : k < n) :
    OracleCircuit.lookup (rowOf w n e) k = OracleCircuit.lookup w (e * n + k) := by
  rw [rowOf, lookup_tab, decide_eq_true hk, Bool.true_and]

/-- The `Σ^B_0`-definable string "row number `e` (a number variable) of the table `W` with rows
of width `t`", with bit variable `j`: its bit `j` is bit `e * t + j` of `W`. -/
def rowDef (W e j : Nat) (t : NumTerm) : SigmaB0StrDef :=
  { lenTerm := t, bitVar := j, bitForm := .mem (.add (.mul (.var e) t) (.var j)) W }

/-- The row comprehension `rowDef W e j t` evaluates to the semantic row `rowOf`, provided the
bit variable `j` is fresh for `t` and distinct from `e`. -/
theorem rowDef_eval (W e j : Nat) (t : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word)
    (hj : NumFreshT j t) (hej : e ≠ j) :
    (rowDef W e j t).eval ρ σ = rowOf (σ W) (t.eval ρ σ) (ρ e) := by
  dsimp only [SigmaB0StrDef.eval, rowDef, rowOf, tab]
  apply List.map_congr_left
  intro i _
  show OracleCircuit.lookup (σ W)
    (updateEnv ρ j i e * t.evalLen (updateEnv ρ j i) (fun X => (σ X).length) + updateEnv ρ j i j) = _
  rw [updateEnv_same, updateEnv_ne _ _ hej, hj]
  rfl

/-! ## Section 9: Syntactic Inclusion `U¹₂ ⊆ V¹₂` (`Σ¹_1`-`PIND` from `Σ¹_1`-`IND`) -/

/-- Strict upper bound on all string-variable indices occurring in a `NumTerm`. -/
def pfiStrBoundT : NumTerm → Nat
  | .var _ | .zero | .one => 0
  | .len Z => Z + 1
  | .add t₁ t₂ | .mul t₁ t₂ => max (pfiStrBoundT t₁) (pfiStrBoundT t₂)

/-- Strict upper bound on all string-variable indices occurring in a `SigmaB0Form`. -/
def pfiStrBound : SigmaB0Form → Nat
  | .eq t₁ t₂ | .le t₁ t₂ | .lt t₁ t₂ => max (pfiStrBoundT t₁) (pfiStrBoundT t₂)
  | .mem t Z => max (pfiStrBoundT t) (Z + 1)
  | .const _ => 0
  | .neg φ => pfiStrBound φ
  | .and φ ψ | .or φ ψ => max (pfiStrBound φ) (pfiStrBound ψ)
  | .bAll _ b φ | .bEx _ b φ => max (pfiStrBoundT b) (pfiStrBound φ)

/-- Strict upper bound on all string-variable indices occurring in a list of `SigmaB0Form`s. -/
def pfiStrBoundL : List SigmaB0Form → Nat
  | [] => 0
  | γ :: Γ => max (pfiStrBound γ) (pfiStrBoundL Γ)

/-- Any string variable at or above `pfiStrBoundT t` does not occur in `t`. -/
theorem pfi_hasStrVar_false_of_boundT :
    ∀ {t : NumTerm} {Z : Nat}, pfiStrBoundT t ≤ Z → t.hasStrVar Z = false
  | .var _, _, _ | .zero, _, _ | .one, _, _ => rfl
  | .len U, Z, h => decide_eq_false (by dsimp only [pfiStrBoundT] at h; omega)
  | .add t₁ t₂, Z, h | .mul t₁ t₂, Z, h => by
      dsimp only [pfiStrBoundT] at h
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff]
      exact ⟨pfi_hasStrVar_false_of_boundT (Nat.le_trans (Nat.le_max_left _ _) h),
        pfi_hasStrVar_false_of_boundT (Nat.le_trans (Nat.le_max_right _ _) h)⟩

/-- Any string variable at or above `pfiStrBound φ` does not occur in `φ`. -/
theorem pfi_hasStrVar_false_of_bound :
    ∀ (φ : SigmaB0Form) {Z : Nat}, pfiStrBound φ ≤ Z → φ.hasStrVar Z = false
  | .eq t₁ t₂, _, h | .le t₁ t₂, _, h | .lt t₁ t₂, _, h => by
      dsimp only [pfiStrBound] at h; simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff]
      exact ⟨pfi_hasStrVar_false_of_boundT (Nat.le_trans (Nat.le_max_left _ _) h),
        pfi_hasStrVar_false_of_boundT (Nat.le_trans (Nat.le_max_right _ _) h)⟩
  | .mem t U, _, h => by
      dsimp only [pfiStrBound] at h; simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff]
      exact ⟨pfi_hasStrVar_false_of_boundT (Nat.le_trans (Nat.le_max_left _ _) h),
        decide_eq_false (by have := Nat.le_trans (Nat.le_max_right (pfiStrBoundT t) (U + 1)) h; omega)⟩
  | .const _, _, _ => rfl
  | .neg φ, _, h => pfi_hasStrVar_false_of_bound φ h
  | .and φ ψ, _, h | .or φ ψ, _, h => by
      dsimp only [pfiStrBound] at h; simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff]
      exact ⟨pfi_hasStrVar_false_of_bound φ (Nat.le_trans (Nat.le_max_left _ _) h),
        pfi_hasStrVar_false_of_bound ψ (Nat.le_trans (Nat.le_max_right _ _) h)⟩
  | .bAll _ b φ, _, h | .bEx _ b φ, _, h => by
      dsimp only [pfiStrBound] at h; simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff]
      exact ⟨pfi_hasStrVar_false_of_boundT (Nat.le_trans (Nat.le_max_left _ _) h),
        pfi_hasStrVar_false_of_bound φ (Nat.le_trans (Nat.le_max_right _ _) h)⟩

/-- Any string variable at or above `pfiStrBoundL Γ` is absent from every formula in `Γ`. -/
theorem pfi_hasStrVar_false_of_boundL :
    ∀ {Γ : List SigmaB0Form} {Z : Nat}, pfiStrBoundL Γ ≤ Z → ∀ γ ∈ Γ, γ.hasStrVar Z = false
  | [], _, _, _, hγ => nomatch hγ
  | _ :: _, _, h, γ, hγ => by
      dsimp only [pfiStrBoundL] at h
      rcases List.mem_cons.mp hγ with rfl | hmem
      · exact pfi_hasStrVar_false_of_bound γ (Nat.le_trans (Nat.le_max_left _ _) h)
      · exact pfi_hasStrVar_false_of_boundL (Nat.le_trans (Nat.le_max_right _ _) h) γ hmem

/-- Two Booleans with equivalent truth conditions are equal. -/
theorem pfi_bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp at h ⊢

/-- Cons-introduction for pointwise string freshness over an antecedent list. -/
theorem pfi_strFresh_cons {Z : Nat} {γ₀ : SigmaB0Form} {Γ : List SigmaB0Form}
    (h₀ : StrFresh Z γ₀) (hΓ : ∀ γ ∈ Γ, StrFresh Z γ) : ∀ γ ∈ γ₀ :: Γ, StrFresh Z γ :=
  fun _ hγ => (List.mem_cons.mp hγ).elim (fun h => h ▸ h₀) (hΓ _)

/-- Semantic string freshness for an equality `.eq (.len U) t` when `U ≠ Z`. -/
theorem pfi_strFresh_lenEq {Z U : Nat} {t : NumTerm} (hUZ : U ≠ Z) (ht : StrFreshT Z t) :
    StrFresh Z (.eq (.len U) t) := fun ρ σ w => by
  show decide ((updateEnv σ Z w U).length = t.eval ρ _) = _; rw [updateEnv_ne _ _ hUZ, ht]; rfl

/-- Semantic update commutation for a string variable `Z` that is either `X` or fresh for `φ`. -/
theorem pfi_sat_updateStr_or {Z X : Nat} {φ : SigmaB0Form} (h : Z = X ∨ StrFresh Z φ)
    (ρ : Nat → Nat) (σ : Nat → Word) (w row : Word) :
    satSigmaB0 ρ (updateEnv (updateEnv σ Z w) X row) φ = satSigmaB0 ρ (updateEnv σ X row) φ := by
  rcases h with rfl | hfresh
  · rw [updateEnv_idem]
  · by_cases hZX : Z = X
    · subst hZX; rw [updateEnv_idem]
    · rw [updateEnv_comm σ _ _ hZX, hfresh]

/-- Semantic string freshness is preserved by variable-to-variable string substitution. -/
theorem pfi_strFresh_substStr_var {Z X U : Nat} {φ : SigmaB0Form} (hZU : U ≠ Z)
    (hφ : Z = X ∨ StrFresh Z φ) : StrFresh Z (φ.substStr X (strVarDef U)) := fun ρ σ w => by
  rw [sat_substStr_var, sat_substStr_var, updateEnv_ne σ w hZU]
  exact pfi_sat_updateStr_or hφ ρ σ w (σ U)

/-- Updating a fresh variable `y` commutes past updating `x`. -/
theorem pfi_sat_update_fresh_comm {x y : Nat} {φ : SigmaB0Form} (hy : NumFresh y φ)
    (ρ : Nat → Nat) (σ : Nat → Word) (u v : Nat) :
    satSigmaB0 (updateEnv (updateEnv ρ y v) x u) σ φ = satSigmaB0 (updateEnv ρ x u) σ φ := by
  by_cases hxy : x = y
  · subst hxy; rw [updateEnv_idem]
  · rw [updateEnv_comm ρ _ _ (Ne.symm hxy), hy]

/-- The `Σ^B_0`-definable string extracting row `idx` of table `W` with width `t` and bit var `j`. -/
def pfiRowDefTerm (W j : Nat) (idx t : NumTerm) : SigmaB0StrDef :=
  { lenTerm := t, bitVar := j, bitForm := .mem (.add (.mul idx t) (.var j)) W }

/-- Semantic evaluation of `pfiRowDefTerm`. -/
theorem pfi_rowDefTerm_eval (W j : Nat) (idx t : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word)
    (hji : NumFreshT j idx) (hjt : NumFreshT j t) :
    (pfiRowDefTerm W j idx t).eval ρ σ = rowOf (σ W) (t.eval ρ σ) (idx.eval ρ σ) := by
  dsimp only [SigmaB0StrDef.eval, pfiRowDefTerm, rowOf, tab]
  apply List.map_congr_left; intro i _
  show OracleCircuit.lookup (σ W)
    (idx.evalLen (updateEnv ρ j i) (fun Z => (σ Z).length) *
      t.evalLen (updateEnv ρ j i) (fun Z => (σ Z).length) + updateEnv ρ j i j) = _
  rw [updateEnv_same, hji, hjt]; rfl

/-- Row-validity formula at a variable index `e`: row `e` of table `W` satisfies `φ` at `e`. -/
def pfiRowOK (x X W e j : Nat) (t : NumTerm) (φ : SigmaB0Form) : SigmaB0Form :=
  (φ.substNum x (.var e)).substStr X (rowDef W e j t)

/-- Semantic evaluation of `pfiRowOK`. -/
theorem pfi_sat_rowOK (x X W e j : Nat) (t : NumTerm) (φ : SigmaB0Form)
    (hjt : NumFreshT j t) (hej : e ≠ j) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ (pfiRowOK x X W e j t φ) =
      satSigmaB0 (updateEnv ρ x (ρ e)) (updateEnv σ X (rowOf (σ W) (t.eval ρ σ) (ρ e))) φ := by
  dsimp only [pfiRowOK]
  rw [satSigmaB0_substStr, rowDef_eval W e j t ρ σ hjt hej, satSigmaB0_substNum]; rfl

/-- String freshness of `pfiRowOK` for any string variable `Z ≠ W`. -/
theorem pfi_strFresh_rowOK {Z x X W e j : Nat} {t : NumTerm} {φ : SigmaB0Form}
    (hjt : NumFreshT j t) (hej : e ≠ j) (hZW : W ≠ Z) (hZt : StrFreshT Z t)
    (hZφ : Z = X ∨ StrFresh Z φ) :
    StrFresh Z (pfiRowOK x X W e j t φ) := fun ρ σ w => by
  rw [pfi_sat_rowOK x X W e j t φ hjt hej, pfi_sat_rowOK x X W e j t φ hjt hej,
    updateEnv_ne σ w hZW, hZt]
  exact pfi_sat_updateStr_or hZφ _ σ w _

/-- Stage invariant `β(zv)` for simulating `Σ¹_1`-`PIND` by `Σ¹_1`-`IND`: row `0` of table `W`
witnesses `φ(0, ·)`, and every row `e < 2 · zv` fitting inside `|W|` witnesses `φ(e, ·)`. -/
def pfiStageForm (x X W zv e j : Nat) (t : NumTerm) (φ : SigmaB0Form) : SigmaB0Form :=
  let row0 := (φ.substNum x .zero).substStr X (pfiRowDefTerm W j .zero t)
  let fitsE := SigmaB0Form.le (.mul (.add (.var e) .one) t) (.len W)
  .and row0 (.bAll e (.add (.var zv) (.var zv)) (.or (.neg fitsE) (pfiRowOK x X W e j t φ)))

/-- Semantic characterization of `pfiStageForm`. -/
theorem pfi_sat_stageForm (x X W zv e j : Nat) (t : NumTerm) (φ : SigmaB0Form)
    (heφ : NumFresh e φ) (het : NumFreshT e t) (hjt : NumFreshT j t)
    (hej : e ≠ j) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ (pfiStageForm x X W zv e j t φ) = true ↔
      satSigmaB0 (updateEnv ρ x 0) (updateEnv σ X (rowOf (σ W) (t.eval ρ σ) 0)) φ = true ∧
      ∀ e₀, e₀ < ρ zv + ρ zv → (e₀ + 1) * t.eval ρ σ ≤ (σ W).length →
        satSigmaB0 (updateEnv ρ x e₀) (updateEnv σ X (rowOf (σ W) (t.eval ρ σ) e₀)) φ = true := by
  dsimp only [pfiStageForm]
  simp only [satSigmaB0, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not]
  rw [satSigmaB0_substStr, pfi_rowDefTerm_eval W j .zero t ρ σ (fun _ _ _ => rfl) hjt,
    satSigmaB0_substNum]
  refine and_congr_right fun _ => forall_congr' fun e₀ => imp_congr_right fun _ => ?_
  have htE : t.eval (updateEnv ρ e e₀) σ = t.eval ρ σ := het ρ _ e₀
  have hmul : (NumTerm.mul (.add (.var e) .one) t).eval (updateEnv ρ e e₀) σ =
      (e₀ + 1) * t.eval ρ σ := by
    show (updateEnv ρ e e₀ e + 1) * t.eval (updateEnv ρ e e₀) σ = _; rw [updateEnv_same, htE]
  have hrowE : satSigmaB0 (updateEnv ρ e e₀) σ (pfiRowOK x X W e j t φ) =
      satSigmaB0 (updateEnv ρ x e₀) (updateEnv σ X (rowOf (σ W) (t.eval ρ σ) e₀)) φ := by
    rw [pfi_sat_rowOK x X W e j t φ hjt hej, updateEnv_same, htE, pfi_sat_update_fresh_comm heφ]
  rw [hmul, show (NumTerm.len W).eval (updateEnv ρ e e₀) σ = (σ W).length from rfl, hrowE]
  by_cases hfit : (e₀ + 1) * t.eval ρ σ ≤ (σ W).length <;> simp [hfit]

/-- Semantic characterization of `pfiStageForm` after substituting a stage term `st` for `zv`. -/
theorem pfi_sat_stageForm_subst (x X W zv e j : Nat) (t st : NumTerm) (φ : SigmaB0Form)
    (hzvφ : NumFresh zv φ) (hzvt : NumFreshT zv t) (heφ : NumFresh e φ) (het : NumFreshT e t)
    (hjt : NumFreshT j t) (hej : e ≠ j) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ ((pfiStageForm x X W zv e j t φ).substNum zv st) = true ↔
      satSigmaB0 (updateEnv ρ x 0) (updateEnv σ X (rowOf (σ W) (t.eval ρ σ) 0)) φ = true ∧
      ∀ e₀, e₀ < st.eval ρ σ + st.eval ρ σ → (e₀ + 1) * t.eval ρ σ ≤ (σ W).length →
        satSigmaB0 (updateEnv ρ x e₀) (updateEnv σ X (rowOf (σ W) (t.eval ρ σ) e₀)) φ = true := by
  rw [satSigmaB0_substNum, pfi_sat_stageForm x X W zv e j t φ heφ het hjt hej]
  have htzv : t.eval (updateEnv ρ zv (st.eval ρ σ)) σ = t.eval ρ σ := hzvt ρ _ _
  simp only [updateEnv_same, htzv, pfi_sat_update_fresh_comm hzvφ]

/-- Number freshness of `pfiStageForm` for any number variable `y ≠ zv` fresh for `φ` and `t`. -/
theorem pfi_numFresh_stageForm {y x X W zv e j : Nat} {t : NumTerm} {φ : SigmaB0Form}
    (hyφ : NumFresh y φ) (hyt : NumFreshT y t) (heφ : NumFresh e φ) (het : NumFreshT e t)
    (hjt : NumFreshT j t) (hej : e ≠ j) (hzvy : zv ≠ y) :
    NumFresh y (pfiStageForm x X W zv e j t φ) := fun ρ σ v => by
  apply pfi_bool_eq_of_iff
  rw [pfi_sat_stageForm x X W zv e j t φ heφ het hjt hej,
    pfi_sat_stageForm x X W zv e j t φ heφ het hjt hej]
  have hty : t.eval (updateEnv ρ y v) σ = t.eval ρ σ := hyt ρ _ v
  simp only [updateEnv_ne _ _ hzvy, hty, pfi_sat_update_fresh_comm hyφ]

/-- String freshness of `pfiStageForm` for any string variable `Z ≠ W`. -/
theorem pfi_strFresh_stageForm {Z x X W zv e j : Nat} {t : NumTerm} {φ : SigmaB0Form}
    (heφ : NumFresh e φ) (het : NumFreshT e t) (hjt : NumFreshT j t) (hej : e ≠ j)
    (hZW : W ≠ Z) (hZt : StrFreshT Z t) (hZφ : Z = X ∨ StrFresh Z φ) :
    StrFresh Z (pfiStageForm x X W zv e j t φ) := fun ρ σ w => by
  apply pfi_bool_eq_of_iff
  rw [pfi_sat_stageForm x X W zv e j t φ heφ het hjt hej,
    pfi_sat_stageForm x X W zv e j t φ heφ het hjt hej, updateEnv_ne σ w hZW, hZt]
  simp only [pfi_sat_updateStr_or hZφ]

/-- Table-update comprehension: starting from table `W` of total length `Tt` with rows of width `t`,
overwrite row `2y` with `X₀` and row `2y + 1` with `X₁`, leaving all other bits unchanged. -/
def pfiUpdateTable (W X₀ X₁ y : Nat) (t Tt : NumTerm) (j k : Nat) : SigmaB0StrDef :=
  let base0 := NumTerm.mul (numDbl y) t
  let base1 := NumTerm.mul (numDbl1 y) t
  let end1 := NumTerm.mul (.add (numDbl1 y) .one) t
  let inRow0 := SigmaB0Form.bEx k t (.and (.eq (.var j) (.add base0 (.var k))) (.mem (.var k) X₀))
  let inRow1 := SigmaB0Form.bEx k t (.and (.eq (.var j) (.add base1 (.var k))) (.mem (.var k) X₁))
  let inUpdated := SigmaB0Form.and (.le base0 (.var j)) (.lt (.var j) end1)
  { lenTerm := Tt, bitVar := j,
    bitForm := .or inRow0 (.or inRow1 (.and (.neg inUpdated) (.mem (.var j) W))) }

/-- Lookup of an updated table bit at an in-bounds index `i < Tt.eval ρ σ`. -/
theorem pfi_lookup_updateTable (W X₀ X₁ y : Nat) (t Tt : NumTerm) (j k : Nat)
    (hjt : NumFreshT j t) (hkt : NumFreshT k t) (hyj : y ≠ j) (hyk : y ≠ k) (hjk : j ≠ k)
    (ρ : Nat → Nat) (σ : Nat → Word) (i : Nat) (hi : i < Tt.eval ρ σ) :
    OracleCircuit.lookup ((pfiUpdateTable W X₀ X₁ y t Tt j k).eval ρ σ) i = true ↔
      (∃ r < t.eval ρ σ, i = (ρ y + ρ y) * t.eval ρ σ + r ∧
        OracleCircuit.lookup (σ X₀) r = true) ∨
      (∃ r < t.eval ρ σ, i = (ρ y + ρ y + 1) * t.eval ρ σ + r ∧
        OracleCircuit.lookup (σ X₁) r = true) ∨
      (¬((ρ y + ρ y) * t.eval ρ σ ≤ i ∧ i < (ρ y + ρ y + 2) * t.eval ρ σ) ∧
        OracleCircuit.lookup (σ W) i = true) := by
  rw [SigmaB0StrDef.eval_lookup,
    decide_eq_true (show i < (pfiUpdateTable W X₀ X₁ y t Tt j k).lenTerm.eval ρ σ from hi),
    Bool.true_and]
  dsimp only [pfiUpdateTable]
  have htJ : t.eval (updateEnv ρ j i) σ = t.eval ρ σ := hjt ρ _ i
  have htJK : ∀ r, t.eval (updateEnv (updateEnv ρ j i) k r) σ = t.eval ρ σ := fun r =>
    (hkt _ _ r).trans htJ
  have hyJ : updateEnv ρ j i y = ρ y := updateEnv_ne _ _ hyj
  have hyJK : ∀ r, updateEnv (updateEnv ρ j i) k r y = ρ y := fun r =>
    (updateEnv_ne _ _ hyk).trans hyJ
  have hjJK : ∀ r, updateEnv (updateEnv ρ j i) k r j = i := fun r =>
    (updateEnv_ne _ _ hjk).trans (updateEnv_same _ _ _)
  simp only [satSigmaB0, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
    List.mem_range, decide_eq_true_eq, not_and]
  have h1 : ∀ r, (NumTerm.add (.mul (numDbl y) t) (.var k)).eval
      (updateEnv (updateEnv ρ j i) k r) σ = (ρ y + ρ y) * t.eval ρ σ + r := fun r => by
    dsimp only [NumTerm.eval, NumTerm.evalLen, numDbl]
    rw [hyJK, show t.evalLen (updateEnv (updateEnv ρ j i) k r) _ = t.eval ρ σ from htJK r,
      updateEnv_same]; rfl
  have h2 : ∀ r, (NumTerm.add (.mul (numDbl1 y) t) (.var k)).eval
      (updateEnv (updateEnv ρ j i) k r) σ = (ρ y + ρ y + 1) * t.eval ρ σ + r := fun r => by
    dsimp only [NumTerm.eval, NumTerm.evalLen, numDbl1, numDbl]
    rw [hyJK, show t.evalLen (updateEnv (updateEnv ρ j i) k r) _ = t.eval ρ σ from htJK r,
      updateEnv_same]; rfl
  have hb0 : (NumTerm.mul (numDbl y) t).eval (updateEnv ρ j i) σ = (ρ y + ρ y) * t.eval ρ σ := by
    dsimp only [NumTerm.eval, NumTerm.evalLen, numDbl]
    rw [hyJ, show t.evalLen (updateEnv ρ j i) _ = t.eval ρ σ from htJ]; rfl
  have he1 : (NumTerm.mul (.add (numDbl1 y) .one) t).eval (updateEnv ρ j i) σ =
      (ρ y + ρ y + 2) * t.eval ρ σ := by
    dsimp only [NumTerm.eval, NumTerm.evalLen, numDbl1, numDbl]
    rw [hyJ, show t.evalLen (updateEnv ρ j i) _ = t.eval ρ σ from htJ]; rfl
  simp only [htJ, h1, h2, hb0, he1,
    show (NumTerm.var j).eval (updateEnv ρ j i) σ = i from updateEnv_same ρ j i,
    show ∀ r, (NumTerm.var j).eval (updateEnv (updateEnv ρ j i) k r) σ = i from hjJK,
    show ∀ r, (NumTerm.var k).eval (updateEnv (updateEnv ρ j i) k r) σ = r from
      fun r => updateEnv_same _ k r]
  refine or_congr Iff.rfl (or_congr Iff.rfl (and_congr_left fun _ => ?_))
  by_cases hle : (ρ y + ρ y) * t.eval ρ σ ≤ i
  · by_cases hlt : i < (ρ y + ρ y + 2) * t.eval ρ σ <;> simp [hle, hlt]
  · simp [hle]

/-- Row `2y + cond b 1 0` of the updated table equals `σ (cond b X₁ X₀)` whenever that row fits
inside `Tt` and the source string has length `t`. -/
theorem pfi_rowOf_updateTable_written (W X₀ X₁ y : Nat) (t Tt : NumTerm) (j k : Nat)
    (hjt : NumFreshT j t) (hkt : NumFreshT k t) (hyj : y ≠ j) (hyk : y ≠ k) (hjk : j ≠ k)
    (ρ : Nat → Nat) (σ : Nat → Word) (b : Bool)
    (hlen : (σ (cond b X₁ X₀)).length = t.eval ρ σ)
    (hfit : (ρ y + ρ y + cond b 1 0 + 1) * t.eval ρ σ ≤ Tt.eval ρ σ) :
    rowOf ((pfiUpdateTable W X₀ X₁ y t Tt j k).eval ρ σ) (t.eval ρ σ)
        (ρ y + ρ y + cond b 1 0) = σ (cond b X₁ X₀) := by
  have hs1 : (ρ y + ρ y + 1) * t.eval ρ σ = (ρ y + ρ y) * t.eval ρ σ + t.eval ρ σ := Nat.succ_mul _ _
  have hs2 : (ρ y + ρ y + 2) * t.eval ρ σ = (ρ y + ρ y + 1) * t.eval ρ σ + t.eval ρ σ := by
    rw [show ρ y + ρ y + 2 = (ρ y + ρ y + 1) + 1 by omega, Nat.succ_mul]
  rw [← tab_lookup_self (σ (cond b X₁ X₀)), hlen]
  apply tab_congr; intro r hr
  cases b with
  | false =>
    dsimp only [cond] at hfit ⊢; rw [Nat.add_zero] at hfit ⊢
    apply pfi_bool_eq_of_iff
    rw [pfi_lookup_updateTable W X₀ X₁ y t Tt j k hjt hkt hyj hyk hjk ρ σ _ (by omega)]
    exact ⟨fun h => by
        rcases h with ⟨r', _, heq, hbit⟩ | ⟨_, _, _, _⟩ | ⟨hnot, _⟩
        · have : r = r' := by omega
          subst this; exact hbit
        · omega
        · exact absurd ⟨Nat.le_add_right _ _, by omega⟩ hnot,
      fun hbit => Or.inl ⟨r, hr, rfl, hbit⟩⟩
  | true =>
    dsimp only [cond] at hfit ⊢
    have hfit' : (ρ y + ρ y + 2) * t.eval ρ σ ≤ Tt.eval ρ σ := by
      simpa only [show ρ y + ρ y + 1 + 1 = ρ y + ρ y + 2 by omega] using hfit
    apply pfi_bool_eq_of_iff
    rw [pfi_lookup_updateTable W X₀ X₁ y t Tt j k hjt hkt hyj hyk hjk ρ σ _ (by omega)]
    exact ⟨fun h => by
        rcases h with ⟨_, _, _, _⟩ | ⟨r', _, heq, hbit⟩ | ⟨hnot, _⟩
        · omega
        · have : r = r' := by omega
          subst this; exact hbit
        · exact absurd ⟨by omega, by omega⟩ hnot,
      fun hbit => Or.inr (Or.inl ⟨r, hr, rfl, hbit⟩)⟩

/-- Any row `e₀ ∉ {2y, 2y + 1}` fitting inside `Tt` is preserved unchanged by `pfiUpdateTable`. -/
theorem pfi_rowOf_updateTable_other (W X₀ X₁ y : Nat) (t Tt : NumTerm) (j k : Nat)
    (hjt : NumFreshT j t) (hkt : NumFreshT k t) (hyj : y ≠ j) (hyk : y ≠ k) (hjk : j ≠ k)
    (ρ : Nat → Nat) (σ : Nat → Word) (e₀ : Nat) (hne0 : e₀ ≠ ρ y + ρ y)
    (hne1 : e₀ ≠ ρ y + ρ y + 1) (hfit : (e₀ + 1) * t.eval ρ σ ≤ Tt.eval ρ σ) :
    rowOf ((pfiUpdateTable W X₀ X₁ y t Tt j k).eval ρ σ) (t.eval ρ σ) e₀ =
      rowOf (σ W) (t.eval ρ σ) e₀ := by
  have hs1 : (ρ y + ρ y + 1) * t.eval ρ σ = (ρ y + ρ y) * t.eval ρ σ + t.eval ρ σ :=
    Nat.succ_mul _ _
  have hs2 : (ρ y + ρ y + 2) * t.eval ρ σ = (ρ y + ρ y + 1) * t.eval ρ σ + t.eval ρ σ := by
    rw [show ρ y + ρ y + 2 = (ρ y + ρ y + 1) + 1 by omega, Nat.succ_mul]
  have hse : (e₀ + 1) * t.eval ρ σ = e₀ * t.eval ρ σ + t.eval ρ σ := Nat.succ_mul _ _
  apply tab_congr; intro r hr
  have hi : e₀ * t.eval ρ σ + r < Tt.eval ρ σ := by omega
  have hout : e₀ * t.eval ρ σ + r < (ρ y + ρ y) * t.eval ρ σ ∨
      (ρ y + ρ y + 2) * t.eval ρ σ ≤ e₀ * t.eval ρ σ + r := by
    by_cases hlt : e₀ < ρ y + ρ y
    · left; have := Nat.mul_le_mul_right (t.eval ρ σ) (show e₀ + 1 ≤ ρ y + ρ y by omega); omega
    · right; have := Nat.mul_le_mul_right (t.eval ρ σ) (show ρ y + ρ y + 2 ≤ e₀ by omega); omega
  apply pfi_bool_eq_of_iff
  rw [pfi_lookup_updateTable W X₀ X₁ y t Tt j k hjt hkt hyj hyk hjk ρ σ _ hi]
  exact ⟨fun h => by
      rcases h with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, hbit⟩
      · rcases hout with hlo | hhi <;> omega
      · rcases hout with hlo | hhi <;> omega
      · exact hbit,
    fun hbit => Or.inr (Or.inr ⟨fun ⟨hlo, hhi⟩ => by rcases hout with h1 | h2 <;> omega, hbit⟩)⟩

/-- **Deriving `Σ¹_1`-`PIND` from `Σ¹_1`-`IND`.** From the base and two halving-step premises of a
`Σ¹_1`-`PIND` inference, construct a `V¹₂` derivation of the same conclusion via table collection. -/
def pindViaInd {Γ : List SigmaB0Form} (x y X : Nat) (t s : NumTerm) (φ : SigmaB0Form)
    (hf : IndFresh y X t s φ Γ)
    (p₀ : V12Proof Γ [.ex X t (φ.substNum x .zero)])
    (p₁ : V12Proof (.eq (.len X) t :: φ.substNum x (.var y) :: Γ)
      [.ex X t (φ.substNum x (numDbl y))])
    (p₂ : V12Proof (.eq (.len X) t :: φ.substNum x (.var y) :: Γ)
      [.ex X t (φ.substNum x (numDbl1 y))]) :
    V12Proof Γ [.ex X t (φ.substNum x s)] := by
  let B := max (max (X + 1) (pfiStrBound φ))
    (max (max (pfiStrBoundT t) (pfiStrBoundT s)) (pfiStrBoundL Γ))
  let W := B; let X₀ := B + 1; let X₁ := B + 2
  let M := max (max (max x y) φ.maxVar) (max t.maxVar s.maxVar)
  let zv := M + 1; let e := M + 2; let j := M + 3; let k := M + 4
  let Tt := NumTerm.mul (.add s .one) t
  let β := pfiStageForm x X W zv e j t φ
  let ω := φ.substNum x (.var y)
  let rowY := pfiRowOK x X W y j t φ
  let cutMat := SigmaB0Form.or ω (.neg rowY)
  have hWX : W ≠ X := by dsimp only [W, B]; omega
  have hNF : ∀ u, M < u → NumFresh u φ ∧ NumFreshT u t ∧ NumFreshT u s := fun u hu =>
    ⟨NumFresh.of_maxVar (by dsimp only [M] at hu; omega),
      NumFreshT.of_maxVar (by dsimp only [M] at hu; omega),
      NumFreshT.of_maxVar (by dsimp only [M] at hu; omega)⟩
  have ⟨hzvφ, hzvt, _⟩ := hNF zv (by dsimp only [zv]; omega)
  have ⟨heφ, het, _⟩ := hNF e (by dsimp only [e]; omega)
  have ⟨_, hjt, hjs⟩ := hNF j (by dsimp only [j]; omega)
  have ⟨_, hkt, _⟩ := hNF k (by dsimp only [k]; omega)
  have hej : e ≠ j := by dsimp only [e, j]; omega
  have hyj : y ≠ j := by dsimp only [j, M]; omega
  have hyk : y ≠ k := by dsimp only [k, M]; omega
  have hjk : j ≠ k := by dsimp only [j, k]; omega
  have hStrF : ∀ Z, B ≤ Z →
      StrFresh Z φ ∧ StrFreshT Z t ∧ StrFreshT Z s ∧ StrFreshT Z Tt ∧
        ∀ γ ∈ Γ, StrFresh Z γ := fun Z hZ =>
    let h1 := StrFresh.of_hasStrVar (pfi_hasStrVar_false_of_bound φ (by dsimp only [B] at hZ; omega))
    let h2 := StrFreshT.of_hasStrVar
      (pfi_hasStrVar_false_of_boundT (t := t) (by dsimp only [B] at hZ; omega))
    let h3 := StrFreshT.of_hasStrVar
      (pfi_hasStrVar_false_of_boundT (t := s) (by dsimp only [B] at hZ; omega))
    ⟨h1, h2, h3, StrFreshT.mul (StrFreshT.add h3 fun _ _ _ => rfl) h2,
      fun γ hγ => StrFresh.of_hasStrVar
        (pfi_hasStrVar_false_of_boundL (by dsimp only [B] at hZ; omega) γ hγ)⟩
  have hStrAux : ∀ Z, W < Z → StrFresh Z β ∧ StrFresh Z ω ∧ StrFresh Z cutMat := fun Z hZ => by
    have ⟨hφ, ht, _, _, _⟩ := hStrF Z (Nat.le_of_lt hZ)
    have hωZ : StrFresh Z ω := StrFresh.substNum hφ fun _ _ _ => rfl
    refine ⟨pfi_strFresh_stageForm heφ het hjt hej (Nat.ne_of_lt hZ) ht (Or.inr hφ), hωZ,
      fun ρ σ w => ?_⟩
    show (satSigmaB0 ρ (updateEnv σ Z w) ω || !satSigmaB0 ρ (updateEnv σ Z w) rowY) = _
    rw [hωZ, pfi_strFresh_rowOK hjt hyj (Nat.ne_of_lt hZ) ht (Or.inr hφ)]; rfl
  have ⟨hWφ, hWt, hWs, hWTt, hWΓ⟩ := hStrF W (Nat.le_refl B)
  have ⟨hX₀φ, hX₀t, _, hX₀Tt, _⟩ := hStrF X₀ (by dsimp only [X₀]; omega)
  have ⟨hX₁φ, hX₁t, _, hX₁Tt, _⟩ := hStrF X₁ (by dsimp only [X₁]; omega)
  have ⟨hX₀β, _, _⟩ := hStrAux X₀ (by dsimp only [W, X₀]; omega)
  have ⟨hX₁β, _, _⟩ := hStrAux X₁ (by dsimp only [W, X₁]; omega)
  have hXTt : StrFreshT X Tt := StrFreshT.mul (StrFreshT.add hf.hsX fun _ _ _ => rfl) hf.htX
  have hXβ : StrFresh X β := pfi_strFresh_stageForm heφ het hjt hej hWX hf.htX (Or.inl rfl)
  have hBase : V12Proof Γ [.ex W Tt (β.substNum zv .zero)] := by
    refine SOProof.cutS1 X X t (φ.substNum x .zero)
      ⟨hf.htX, Or.inl rfl, hf.hΓX, fun δ hδ => by
        rcases List.mem_singleton.mp hδ with rfl
        exact ⟨hWX, hXTt, StrFresh.substNum hXβ fun _ _ _ => rfl⟩⟩
      (SOProof.addR (.ex W Tt (β.substNum zv .zero)) p₀) ?_
    refine SOProof.exI W (copyDef X Tt j) (β.substNum zv .zero) [] fun ρ σ hΓ => ?_
    simp only [List.mem_cons, forall_eq_or_imp] at hΓ; rcases hΓ with ⟨hL, hP, _⟩
    rw [sat_substStr_var, updateEnv_self, satSigmaB0_substNum] at hP
    rw [pfi_sat_stageForm_subst x X W zv e j t .zero φ hzvφ hzvt heφ het hjt hej]
    have hrow0 : rowOf ((copyDef X Tt j).eval ρ σ) (t.eval ρ σ) 0 = σ X := by
      rw [← tab_lookup_self (σ X), show (σ X).length = t.eval ρ σ from of_decide_eq_true hL]
      apply tab_congr; intro r hr
      have hTt : 0 * t.eval ρ σ + r < (copyDef X Tt j).lenTerm.eval ρ σ := by
        show 0 * t.eval ρ σ + r < (s.eval ρ σ + 1) * t.eval ρ σ
        rw [Nat.zero_mul, Nat.zero_add, Nat.succ_mul]; omega
      rw [SigmaB0StrDef.eval_lookup, decide_eq_true hTt, Bool.true_and]
      show OracleCircuit.lookup (σ X) (updateEnv ρ j (0 * t.eval ρ σ + r) j) = _
      rw [updateEnv_same, Nat.zero_mul, Nat.zero_add]
    refine ⟨?_, fun e₀ he₀ => by change e₀ < 0 + 0 at he₀; omega⟩
    rw [updateEnv_same, hWt ρ σ _, hrow0, updateEnv_comm σ _ _ hWX, updateEnv_self, hWφ]; exact hP
  let Γstep := SigmaB0Form.eq (.len W) Tt :: β.substNum zv (.var y) :: Γ
  let Δstep := [Sig11.ex W Tt (β.substNum zv (numSucc y))]
  have hΔF : ∀ Z, W ≠ Z → StrFreshT Z Tt → StrFresh Z β → ∀ δ ∈ Δstep, δ.Fresh Z :=
    fun Z hWZ hZTt hZβ δ hδ => (List.mem_singleton.mp hδ) ▸
      ⟨hWZ, hZTt, StrFresh.substNum hZβ (StrFreshT.add (fun _ _ _ => rfl) fun _ _ _ => rfl)⟩
  have hStep : V12Proof Γstep Δstep := by
    refine SOProof.cutS1 X X t cutMat
      ⟨hf.htX, Or.inl rfl, pfi_strFresh_cons (pfi_strFresh_lenEq hWX hXTt)
        (pfi_strFresh_cons (StrFresh.substNum hXβ fun _ _ _ => rfl) hf.hΓX),
        hΔF X hWX hXTt hXβ⟩ ?_ ?_
    · refine SOProof.exI X (rowDef W y j t) cutMat Δstep fun ρ σ _ => ?_
      dsimp only [cutMat]; simp only [satSigmaB0, Bool.or_eq_true, Bool.not_eq_true']
      have hω : satSigmaB0 ρ (updateEnv σ X ((rowDef W y j t).eval ρ σ)) ω =
          satSigmaB0 ρ σ rowY := by
        dsimp only [ω, rowY]
        rw [pfi_sat_rowOK x X W y j t φ hjt hyj, rowDef_eval W y j t ρ σ hjt hyj,
          satSigmaB0_substNum]; rfl
      rw [hω, pfi_strFresh_rowOK hjt hyj hWX hf.htX (Or.inl rfl) ρ σ _]
      cases satSigmaB0 ρ σ rowY <;> simp
    · refine SOProof.caseSplit ω ?_ ?_
      · let Γpos := ω :: SigmaB0Form.eq (.len X) t :: cutMat.substStr X (strVarDef X) :: Γstep
        have hSub1 : ∀ γ ∈ SigmaB0Form.eq (.len X) t :: ω :: Γ, γ ∈ Γpos := fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | hγ
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hγ with rfl | hγ
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hγ))))
        have hΓposF : ∀ Z, W < Z → ∀ γ ∈ Γpos, StrFresh Z γ := fun Z hZ => by
          have ⟨_, ht, _, hZTt, hZΓ⟩ := hStrF Z (Nat.le_of_lt hZ)
          have ⟨hZβ, hZω, hZcm⟩ := hStrAux Z hZ
          have hXZ : X ≠ Z := by dsimp only [W, B] at hZ; omega
          exact pfi_strFresh_cons hZω (pfi_strFresh_cons (pfi_strFresh_lenEq hXZ ht)
            (pfi_strFresh_cons (pfi_strFresh_substStr_var hXZ (Or.inr hZcm))
              (pfi_strFresh_cons (pfi_strFresh_lenEq (Nat.ne_of_lt hZ) hZTt)
                (pfi_strFresh_cons (StrFresh.substNum hZβ fun _ _ _ => rfl) hZΓ))))
        have hCutX₀ : CutFresh X X₀ t (φ.substNum x (numDbl y)) Γpos Δstep :=
          ⟨hX₀t, Or.inr (StrFresh.substNum hX₀φ (StrFreshT.add (fun _ _ _ => rfl) (fun _ _ _ => rfl))),
            hΓposF X₀ (by dsimp only [W, X₀]; omega), hΔF X₀ (by dsimp only [W, X₀]; omega) hX₀Tt hX₀β⟩
        refine SOProof.cutS1 X X₀ t (φ.substNum x (numDbl y)) hCutX₀
          (SOProof.addR (.ex W Tt (β.substNum zv (numSucc y))) (SOProof.weakL hSub1 p₁)) ?_
        let Γpos1 := SigmaB0Form.eq (.len X₀) t ::
          (φ.substNum x (numDbl y)).substStr X (strVarDef X₀) :: Γpos
        have hCutX₁ : CutFresh X X₁ t (φ.substNum x (numDbl1 y)) Γpos1 Δstep :=
          ⟨hX₁t, Or.inr (StrFresh.substNum hX₁φ
              (StrFreshT.add (StrFreshT.add (fun _ _ _ => rfl) (fun _ _ _ => rfl)) fun _ _ _ => rfl)),
            pfi_strFresh_cons (pfi_strFresh_lenEq (by dsimp only [X₀, X₁]; omega) hX₁t)
              (pfi_strFresh_cons (pfi_strFresh_substStr_var (by dsimp only [X₀, X₁]; omega)
                  (Or.inr (StrFresh.substNum hX₁φ (StrFreshT.add (fun _ _ _ => rfl) fun _ _ _ => rfl))))
                (hΓposF X₁ (by dsimp only [W, X₁]; omega))),
            hΔF X₁ (by dsimp only [W, X₁]; omega) hX₁Tt hX₁β⟩
        refine SOProof.cutS1 X X₁ t (φ.substNum x (numDbl1 y)) hCutX₁
          (SOProof.addR (.ex W Tt (β.substNum zv (numSucc y)))
            (SOProof.weakL (fun γ hγ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hSub1 γ hγ))) p₂)) ?_
        refine SOProof.exI W (pfiUpdateTable W X₀ X₁ y t Tt j k)
          (β.substNum zv (numSucc y)) [] fun ρ σ hΓ => ?_
        simp only [Γstep, List.mem_cons, forall_eq_or_imp] at hΓ
        rcases hΓ with ⟨hL1, hP1, hL0, hP0, _, _, _, hLW, hBY, _⟩
        rw [sat_substStr_var, satSigmaB0_substNum] at hP1 hP0
        have hβy := (pfi_sat_stageForm_subst x X W zv e j t (.var y) φ
          hzvφ hzvt heφ het hjt hej ρ σ).mp hBY
        let W' := (pfiUpdateTable W X₀ X₁ y t Tt j k).eval ρ σ
        have hlenW' : W'.length = Tt.eval ρ σ := SigmaB0StrDef.eval_length ρ σ _
        have htW' : t.eval ρ (updateEnv σ W W') = t.eval ρ σ := hWt ρ σ W'
        rw [pfi_sat_stageForm_subst x X W zv e j t (numSucc y) φ hzvφ hzvt heφ het hjt hej]
        have hfit0 : (0 + 1) * t.eval ρ σ ≤ Tt.eval ρ σ :=
          Nat.mul_le_mul_right _ (by show 0 + 1 ≤ s.eval ρ σ + 1; omega)
        refine ⟨?_, fun e₀ he₀ hfit => ?_⟩
        · rw [updateEnv_same, htW', updateEnv_comm σ _ _ hWX, hWφ]
          by_cases hy0 : ρ y = 0
          · have hw := pfi_rowOf_updateTable_written W X₀ X₁ y t Tt j k hjt hkt hyj hyk hjk ρ σ
              false (of_decide_eq_true hL0)
              (by dsimp only [cond]; rw [Nat.add_zero, show ρ y + ρ y = 0 by omega]; exact hfit0)
            dsimp only [cond] at hw; rw [Nat.add_zero, show ρ y + ρ y = 0 by omega] at hw
            rw [hw, show (0 : Nat) = ρ y + ρ y by omega]; exact hP0
          · rw [pfi_rowOf_updateTable_other W X₀ X₁ y t Tt j k hjt hkt hyj hyk hjk ρ σ 0
              (by omega) (by omega) hfit0]; exact hβy.1
        · rw [updateEnv_same, htW', hlenW'] at hfit
          rw [updateEnv_same, htW', updateEnv_comm σ _ _ hWX, hWφ]
          have he₀' : e₀ < (ρ y + 1) + (ρ y + 1) := he₀
          by_cases h0 : e₀ = ρ y + ρ y
          · subst h0
            have hw := pfi_rowOf_updateTable_written W X₀ X₁ y t Tt j k hjt hkt hyj hyk hjk ρ σ
              false (of_decide_eq_true hL0) (by dsimp only [cond]; rw [Nat.add_zero]; exact hfit)
            dsimp only [cond] at hw; rw [Nat.add_zero] at hw; rw [hw]; exact hP0
          · by_cases h1 : e₀ = ρ y + ρ y + 1
            · subst h1
              have hw := pfi_rowOf_updateTable_written W X₀ X₁ y t Tt j k hjt hkt hyj hyk hjk ρ σ
                true (of_decide_eq_true hL1) hfit
              dsimp only [cond] at hw; rw [hw]; exact hP1
            · rw [pfi_rowOf_updateTable_other W X₀ X₁ y t Tt j k hjt hkt hyj hyk hjk ρ σ
                e₀ h0 h1 hfit]
              exact hβy.2 e₀ (by show e₀ < ρ y + ρ y; omega)
                (by rw [show (σ W).length = Tt.eval ρ σ from of_decide_eq_true hLW]; exact hfit)
      · refine SOProof.exI W (copyDef W Tt j) (β.substNum zv (numSucc y)) [] fun ρ σ hΓ => ?_
        simp only [Γstep, List.mem_cons, forall_eq_or_imp] at hΓ
        rcases hΓ with ⟨hNW, _, hCM, hLW, hBY, _⟩
        have hNegω : satSigmaB0 ρ σ ω = false := by
          simp only [satSigmaB0, Bool.not_eq_true'] at hNW; exact hNW
        have hRowYFalse : satSigmaB0 ρ σ rowY = false := by
          rw [sat_substStr_var, updateEnv_self] at hCM; dsimp only [cutMat] at hCM
          simp only [satSigmaB0, hNegω, Bool.false_or, Bool.not_eq_true'] at hCM; exact hCM
        have hβy := (pfi_sat_stageForm_subst x X W zv e j t (.var y) φ
          hzvφ hzvt heφ het hjt hej ρ σ).mp hBY
        rw [copyDef_eval W j Tt ρ σ (of_decide_eq_true hLW), updateEnv_self,
          pfi_sat_stageForm_subst x X W zv e j t (numSucc y) φ hzvφ hzvt heφ het hjt hej]
        refine ⟨hβy.1, fun e₀ he₀ hfit => ?_⟩
        have he₀' : e₀ < (ρ y + 1) + (ρ y + 1) := he₀
        by_cases hlt : e₀ < ρ y + ρ y
        · exact hβy.2 e₀ hlt hfit
        · exfalso
          rw [pfi_sat_rowOK x X W y j t φ hjt hyj] at hRowYFalse
          by_cases hy0 : ρ y = 0
          · rw [hy0, hβy.1] at hRowYFalse; cases hRowYFalse
          · have hok := hβy.2 (ρ y) (by show ρ y < ρ y + ρ y; omega)
              (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hfit)
            rw [hok] at hRowYFalse; cases hRowYFalse
  have hfβ : IndFresh y W Tt s β Γ :=
    ⟨pfi_numFresh_stageForm hf.hφ hf.ht heφ het hjt hej (by dsimp only [zv, M]; omega),
      NumFreshT.mul (NumFreshT.add hf.hs fun _ _ _ => rfl) hf.ht, hf.hs, hf.hΓ, hWTt, hWs, hWΓ⟩
  have hInd : V12Proof Γ [.ex W Tt (β.substNum zv s)] := SOProof.ind rfl zv y W Tt s β hfβ hBase hStep
  refine SOProof.cutS1 W W Tt (β.substNum zv s)
    ⟨hWTt, Or.inl rfl, hWΓ, fun δ hδ => (List.mem_singleton.mp hδ) ▸
      ⟨Ne.symm hWX, hWt, StrFresh.substNum hWφ hWs⟩⟩
    (SOProof.addR (.ex X t (φ.substNum x s)) hInd) ?_
  refine SOProof.exI X (pfiRowDefTerm W j s t) (φ.substNum x s) [] fun ρ σ hΓ => ?_
  have hβs := (pfi_sat_stageForm_subst x X W zv e j t s φ hzvφ hzvt heφ het hjt hej ρ σ).mp
    (by have h := hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rwa [sat_substStr_var, updateEnv_self] at h)
  rw [pfi_rowDefTerm_eval W j s t ρ σ hjs hjt, satSigmaB0_substNum, hf.hsX]
  by_cases hs0 : s.eval ρ σ = 0
  · rw [hs0]; exact hβs.1
  · exact hβs.2 (s.eval ρ σ) (by omega)
      (by rw [show (σ W).length = Tt.eval ρ σ from of_decide_eq_true (hΓ _ List.mem_cons_self)]; rfl)

/-- **Syntactic inclusion `U¹₂ ⊆ V¹₂`.** Every `U¹₂` derivation translates constructively to a
`V¹₂` derivation of the same sequent by replacing each `Σ¹_1`-`PIND` inference with `pindViaInd`. -/
def u12_to_v12 {Γ : List SigmaB0Form} {Δ : List Sig11} : U12Proof Γ Δ → V12Proof Γ Δ
  | .ax φ Δ h => .ax φ Δ h
  | .weakL h q => .weakL h (u12_to_v12 q)
  | .weakR δ q => .weakR δ (u12_to_v12 q)
  | .exchR Δ₁ δ₁ δ₂ q => .exchR Δ₁ δ₁ δ₂ (u12_to_v12 q)
  | .contrR δ q => .contrR δ (u12_to_v12 q)
  | .negR φ q => .negR φ (u12_to_v12 q)
  | .cutS0 φ q₁ q₂ => .cutS0 φ (u12_to_v12 q₁) (u12_to_v12 q₂)
  | .exR X F φ q => .exR X F φ (u12_to_v12 q)
  | .cutS1 X Z t ψ hZ q₁ q₂ => .cutS1 X Z t ψ hZ (u12_to_v12 q₁) (u12_to_v12 q₂)
  | .pind _ x y X t s φ hf q₀ q₁ q₂ =>
      pindViaInd x y X t s φ hf (u12_to_v12 q₀) (u12_to_v12 q₁) (u12_to_v12 q₂)
  | .ind hT _ _ _ _ _ _ _ _ _ => nomatch hT

end PNP.SecondOrderPSpaceExpArith
