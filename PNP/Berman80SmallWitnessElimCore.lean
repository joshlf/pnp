/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Berman80LinearFormulaCore
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cooper Quantifier Elimination and Berman's Small-Witness Bound

This module develops the mathematical core of Cooper's (1972) quantifier elimination for
Presburger arithmetic together with the Ferrante–Rackoff (1975) / Berman (1980) small-witness
bound showing that every quantified variable in a closed prenex Presburger sentence of bit-size
`n` can be restricted to signed integers of doubly-exponential bit-width `2^{2^{O(n)}}` (and
polynomial bit-width for any fixed number of quantifiers) without altering truth.

## Main Results

1. **Positive LCM and Constant Folding (`lcmList`, `simpQF`, `disjList`):**
   Positive least common multiples over lists (`lcmList_pos`, `dvd_lcmList`, `lcmList_le_pow`),
   plus semantics-preserving constant folding (`simpQF`) that keeps concrete Cooper elimination
   compact and fast in the Lean kernel.
2. **Coefficient Unitization (`scaleForVar`, `unitizeVar`):**
   Scales every atom involving `v` by `M / |a_v|` where `M = lcmVarCoeffs v φ ≥ 1` and conjoins
   `M ∣ x_v`, reducing `∃ x_v, φ` to a unit-coefficient existential (`eval_unitizeVar_iff`).
3. **Cooper's Witness Theorem (`cooper_unit_exists_iff`, `cooper_unit_small_witness`):**
   For any `PosMod` quantifier-free NNF formula `ψ` whose `v`-coefficients lie in `{-1, 0, 1}` and
   whose divisibility moduli divide `L ≥ 1`, `∃ x ∈ ℤ, ψ(x)` holds iff either `minusInfForm v ψ`
   holds at some `j ∈ {1, ..., L}` or `ψ` holds at `b + j` for some lower bound `b` of `ψ` and
   `j ∈ {1, ..., L}`. Consequently, whenever all remaining terms evaluate in `[-R, R]`, there is
   a witness with `|x| ≤ R + 2 * L + 1`.
4. **Complete Computable Quantifier Elimination (`elimOneExists`, `elimOneForall`, `elimPrenex`):**
   Sound and complete elimination of arbitrary quantifier prefixes (`eval_elimPrenex_iff`).
5. **Exact Parameter Recurrence and Small-Witness Restriction (`berman80_small_witness_equiv`):**
   Tracks linear-form cardinality `U` and magnitude/modulus bound `B` across each elimination step
   (`U_{k+1} = 64 * U_k^2`, `B_{k+1} = B_k^{2 U_k + 4}`), solves the recurrence in closed form
   (`64 * recU U₀ k = (64 * U₀)^{2^k}`, `recB U₀ B₀ k ≤ B₀^{(64 * U₀)^{2^k - 1}}`), and proves
   exact equivalence between unbounded quantification over `ℤ` and bit-bounded quantification
   `|x_j| < 2^{j · stepWidth}`.
-/

namespace PNP.Berman80SmallWitnessElimCore

open PNP.Berman80LinearFormulaCore

/-! ## Section 1: Positive LCM Utilities and Constant Folding -/

/-- Least common multiple of all positive entries of a list (returns `1` on empty or all-zero
lists, so the result is always `≥ 1`). -/
def lcmList : List ℕ → ℕ
  | [] => 1
  | a :: rest => if a = 0 then lcmList rest else Nat.lcm a (lcmList rest)

/-- `lcmList` is always positive. -/
theorem lcmList_pos : ∀ xs : List ℕ, 1 ≤ lcmList xs
  | [] => Nat.le_refl 1
  | a :: rest => by
    have ih := lcmList_pos rest
    simp only [lcmList]
    split_ifs with ha
    · exact ih
    · exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero ha (Nat.ne_of_gt ih))

/-- Every nonzero element of `xs` divides `lcmList xs`. -/
theorem dvd_lcmList {a : ℕ} {xs : List ℕ} (ha : a ∈ xs) (hne : a ≠ 0) : a ∣ lcmList xs := by
  induction xs with
  | nil => simp at ha
  | cons b rest ih =>
    simp only [List.mem_cons] at ha
    simp only [lcmList]
    rcases ha with rfl | hrest
    · simp only [hne, ↓reduceIte]
      exact Nat.dvd_lcm_left a (lcmList rest)
    · split_ifs
      · exact ih hrest
      · exact dvd_trans (ih hrest) (Nat.dvd_lcm_right b (lcmList rest))

/-- If every nonzero element of `xs` divides `D`, then `lcmList xs ∣ D`. -/
theorem lcmList_dvd {xs : List ℕ} {D : ℕ} (h : ∀ a ∈ xs, a ≠ 0 → a ∣ D) : lcmList xs ∣ D := by
  induction xs with
  | nil => exact one_dvd D
  | cons b rest ih =>
    simp only [lcmList]
    split_ifs with hb
    · exact ih fun a ha hne => h a (List.mem_cons_of_mem _ ha) hne
    · exact Nat.lcm_dvd (h b (List.mem_cons_self ..) hb)
        (ih fun a ha hne => h a (List.mem_cons_of_mem _ ha) hne)

/-- If every nonzero element of `xs` also appears in `ys`, then `lcmList xs ∣ lcmList ys`. -/
theorem lcmList_dvd_of_subset {xs ys : List ℕ} (h : ∀ a ∈ xs, a ≠ 0 → a ∈ ys) :
    lcmList xs ∣ lcmList ys :=
  lcmList_dvd fun a ha hne => dvd_lcmList (h a ha hne) hne

/-- `lcmList xs ≤ C ^ xs.length` whenever `1 ≤ C` and every element is `≤ C`. -/
theorem lcmList_le_pow {xs : List ℕ} {C : ℕ} (hC : 1 ≤ C) (h : ∀ a ∈ xs, a ≤ C) :
    lcmList xs ≤ C ^ xs.length := by
  induction xs with
  | nil => simp [lcmList]
  | cons b rest ih =>
    have hb : b ≤ C := h b (List.mem_cons_self ..)
    have hrest := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    simp only [lcmList, List.length_cons, Nat.pow_succ']
    split_ifs with hb0
    · exact Nat.le_trans hrest (Nat.le_mul_of_pos_left _ hC)
    · have hlcm : Nat.lcm b (lcmList rest) ≤ b * lcmList rest :=
        Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hb0) (lcmList_pos rest))
          (Nat.lcm_dvd (dvd_mul_right b _) (dvd_mul_left _ b))
      exact Nat.le_trans hlcm (Nat.mul_le_mul hb hrest)

/-- Fold a constant atom (no variables) directly into `.top` or `.bot`. -/
def simpAtom (a : LinAtom) : QFForm :=
  if a.term.coeffs.isEmpty then
    if a.evalBool (fun _ => 0) then .top else .bot
  else
    .atom a

/-- `simpAtom` preserves exact atom semantics. -/
theorem eval_simpAtom (a : LinAtom) (ρ : ℕ → ℤ) :
    (simpAtom a).eval ρ ↔ a.eval ρ := by
  simp only [simpAtom]
  split_ifs with hempty hbool
  · have hnil : a.term.coeffs = [] := List.isEmpty_iff.mp hempty
    have h0 : a.eval (fun _ => 0) := (a.evalBool_eq_true_iff _).mp hbool
    have heq : a.eval ρ ↔ a.eval (fun _ => 0) :=
      LinAtom.eval_congr fun p hp => by rw [hnil] at hp; simp at hp
    simpa [QFForm.eval, heq] using h0
  · have hnil : a.term.coeffs = [] := List.isEmpty_iff.mp hempty
    have h0 : ¬a.eval (fun _ => 0) := by
      intro h; exact hbool ((a.evalBool_eq_true_iff _).mpr h)
    have heq : a.eval ρ ↔ a.eval (fun _ => 0) :=
      LinAtom.eval_congr fun p hp => by rw [hnil] at hp; simp at hp
    simpa [QFForm.eval, heq] using h0
  · rfl

/-- Every atom surviving `simpAtom a` equals `a`. -/
theorem mem_atoms_simpAtom {a b : LinAtom} (hb : b ∈ (simpAtom a).atoms) : b = a := by
  simp only [simpAtom] at hb
  split_ifs at hb
  · simp [QFForm.atoms] at hb
  · simp [QFForm.atoms] at hb
  · simpa [QFForm.atoms] using hb

/-- Constant-folding conjunction on `QFForm`. -/
def simpAnd : QFForm → QFForm → QFForm
  | .bot, _ => .bot
  | _, .bot => .bot
  | .top, ψ => ψ
  | φ, .top => φ
  | φ, ψ => .and φ ψ

/-- Constant-folding disjunction on `QFForm`. -/
def simpOr : QFForm → QFForm → QFForm
  | .top, _ => .top
  | _, .top => .top
  | .bot, ψ => ψ
  | φ, .bot => φ
  | φ, ψ => .or φ ψ

/-- `simpAnd` preserves exact conjunction semantics. -/
@[simp] theorem eval_simpAnd (φ ψ : QFForm) (ρ : ℕ → ℤ) :
    (simpAnd φ ψ).eval ρ ↔ φ.eval ρ ∧ ψ.eval ρ := by
  cases φ <;> cases ψ <;> simp [simpAnd, QFForm.eval]

/-- `simpOr` preserves exact disjunction semantics. -/
@[simp] theorem eval_simpOr (φ ψ : QFForm) (ρ : ℕ → ℤ) :
    (simpOr φ ψ).eval ρ ↔ φ.eval ρ ∨ ψ.eval ρ := by
  cases φ <;> cases ψ <;> simp [simpOr, QFForm.eval]

/-- Atoms of `simpAnd φ ψ` are a subset of `φ.atoms ++ ψ.atoms`. -/
theorem mem_atoms_simpAnd {φ ψ : QFForm} {a : LinAtom} (ha : a ∈ (simpAnd φ ψ).atoms) :
    a ∈ φ.atoms ∨ a ∈ ψ.atoms := by
  cases φ <;> cases ψ <;> simp [simpAnd, QFForm.atoms] at ha ⊢ <;> tauto

/-- Atoms of `simpOr φ ψ` are a subset of `φ.atoms ++ ψ.atoms`. -/
theorem mem_atoms_simpOr {φ ψ : QFForm} {a : LinAtom} (ha : a ∈ (simpOr φ ψ).atoms) :
    a ∈ φ.atoms ∨ a ∈ ψ.atoms := by
  cases φ <;> cases ψ <;> simp [simpOr, QFForm.atoms] at ha ⊢ <;> tauto

/-- Constant-folding simplification pass on `QFForm`. -/
def simpQF : QFForm → QFForm
  | .top => .top
  | .bot => .bot
  | .atom a => simpAtom a
  | .and φ ψ => simpAnd (simpQF φ) (simpQF ψ)
  | .or φ ψ => simpOr (simpQF φ) (simpQF ψ)

/-- `simpQF` preserves exact semantics. -/
@[simp] theorem eval_simpQF (φ : QFForm) (ρ : ℕ → ℤ) :
    (simpQF φ).eval ρ ↔ φ.eval ρ := by
  induction φ with
  | top => rfl
  | bot => rfl
  | atom a => exact eval_simpAtom a ρ
  | and φ ψ ih₁ ih₂ => simp [simpQF, QFForm.eval, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [simpQF, QFForm.eval, ih₁, ih₂]

/-- Every atom in `simpQF φ` was already an atom in `φ`. -/
theorem mem_atoms_simpQF {φ : QFForm} {a : LinAtom} (ha : a ∈ (simpQF φ).atoms) :
    a ∈ φ.atoms := by
  induction φ with
  | top => simp [simpQF, QFForm.atoms] at ha
  | bot => simp [simpQF, QFForm.atoms] at ha
  | atom b =>
    have h := mem_atoms_simpAtom ha
    subst h; exact List.mem_singleton_self _
  | and φ ψ ih₁ ih₂ =>
    rcases mem_atoms_simpAnd ha with h | h
    · exact List.mem_append_left _ (ih₁ h)
    · exact List.mem_append_right _ (ih₂ h)
  | or φ ψ ih₁ ih₂ =>
    rcases mem_atoms_simpOr ha with h | h
    · exact List.mem_append_left _ (ih₁ h)
    · exact List.mem_append_right _ (ih₂ h)

/-- Constant-folding disjunction of a list of `QFForm`s. -/
def disjList : List QFForm → QFForm
  | [] => .bot
  | f :: fs => simpOr f (disjList fs)

/-- Semantics of `disjList`. -/
@[simp] theorem eval_disjList (fs : List QFForm) (ρ : ℕ → ℤ) :
    (disjList fs).eval ρ ↔ ∃ f ∈ fs, f.eval ρ := by
  induction fs with
  | nil => simp [disjList, QFForm.eval]
  | cons f fs ih =>
    simp only [disjList, eval_simpOr, ih, List.mem_cons]
    constructor
    · rintro (hf | ⟨g, hg, hge⟩)
      · exact ⟨f, Or.inl rfl, hf⟩
      · exact ⟨g, Or.inr hg, hge⟩
    · rintro ⟨g, rfl | hg, hge⟩
      · exact Or.inl hge
      · exact Or.inr ⟨g, hg, hge⟩

/-- Every atom of `disjList fs` belongs to some member of `fs`. -/
theorem mem_atoms_disjList {fs : List QFForm} {a : LinAtom} (ha : a ∈ (disjList fs).atoms) :
    ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [disjList, QFForm.atoms] at ha
  | cons f fs ih =>
    rcases mem_atoms_simpOr ha with hf | hfs
    · exact ⟨f, List.mem_cons_self .., hf⟩
    · obtain ⟨g, hg, hga⟩ := ih hfs
      exact ⟨g, List.mem_cons_of_mem _ hg, hga⟩

/-! ## Section 2: Coefficient Scaling and Unitization (`unitizeVar`) -/

/-- Positive LCM of all nonzero `v`-coefficient magnitudes occurring in `φ`. -/
def lcmVarCoeffs (v : ℕ) (φ : QFForm) : ℕ :=
  lcmList (φ.atoms.map fun a => (a.term.coeffOf v).natAbs)

/-- `lcmVarCoeffs v φ` is always positive. -/
theorem lcmVarCoeffs_pos (v : ℕ) (φ : QFForm) : 1 ≤ lcmVarCoeffs v φ :=
  lcmList_pos _

/-- Every nonzero `v`-coefficient in `φ` divides `lcmVarCoeffs v φ`. -/
theorem coeffOf_dvd_lcmVarCoeffs {v : ℕ} {φ : QFForm} {a : LinAtom}
    (ha : a ∈ φ.atoms) (hne : a.term.coeffOf v ≠ 0) :
    (a.term.coeffOf v).natAbs ∣ lcmVarCoeffs v φ :=
  dvd_lcmList (List.mem_map.mpr ⟨a, ha, rfl⟩) (Int.natAbs_ne_zero.mpr hne)

/-- Scale a linear term `t` so variable `v` receives unit coefficient `±1` (when `coeffOf v ≠ 0`),
multiplying the remainder by `k = M / |coeffOf v|` and maintaining canonical coefficients. -/
def scaleTermForVar (v M : ℕ) (t : LinTerm) : LinTerm :=
  if t.coeffOf v = 0 then t
  else
    ⟨((M / (t.coeffOf v).natAbs : ℕ) : ℤ) * t.const,
      insertCoeff v (if 0 < t.coeffOf v then 1 else -1)
        (scaleCoeffs ((M / (t.coeffOf v).natAbs : ℕ) : ℤ) (dropVarList v t.coeffs))⟩

/-- Scale a linear atom so variable `v` receives coefficient in `{-1, 0, 1}` under the
substitution `x' = M * x`. -/
def scaleAtomForVar (v M : ℕ) (a : LinAtom) : LinAtom :=
  if a.term.coeffOf v = 0 then a
  else
    match a with
    | .ltZero t => .ltZero (scaleTermForVar v M t)
    | .dvd d t => .dvd ((M / (t.coeffOf v).natAbs) * d) (scaleTermForVar v M t)
    | .ndvd d t => .ndvd ((M / (t.coeffOf v).natAbs) * d) (scaleTermForVar v M t)

/-- Unfolding `scaleTermForVar` when `t.coeffOf v = 0`. -/
theorem scaleTermForVar_of_zero {v M : ℕ} {t : LinTerm} (hc : t.coeffOf v = 0) :
    scaleTermForVar v M t = t := by
  simp [scaleTermForVar, hc]

/-- Unfolding `scaleTermForVar` when `t.coeffOf v ≠ 0`. -/
theorem scaleTermForVar_of_ne_zero {v M : ℕ} {t : LinTerm} (hc : t.coeffOf v ≠ 0) :
    scaleTermForVar v M t =
      ⟨((M / (t.coeffOf v).natAbs : ℕ) : ℤ) * t.const,
        insertCoeff v (if 0 < t.coeffOf v then 1 else -1)
          (scaleCoeffs ((M / (t.coeffOf v).natAbs : ℕ) : ℤ) (dropVarList v t.coeffs))⟩ := by
  simp [scaleTermForVar, hc]

/-- `scaleAtomForVar` acts on the underlying term via `scaleTermForVar`. -/
theorem term_scaleAtomForVar (v M : ℕ) (a : LinAtom) :
    (scaleAtomForVar v M a).term = scaleTermForVar v M a.term := by
  unfold scaleAtomForVar
  by_cases hc : a.term.coeffOf v = 0
  · simp [hc, scaleTermForVar]
  · simp only [hc, ↓reduceIte]
    cases a <;> rfl

/-- Exact evaluation identity for `scaleTermForVar` when `|coeffOf v| ∣ M`. -/
theorem eval_scaleTermForVar {v M : ℕ} {t : LinTerm}
    (hdvd : t.coeffOf v ≠ 0 → (t.coeffOf v).natAbs ∣ M) (ρ : ℕ → ℤ) (x : ℤ) :
    (scaleTermForVar v M t).eval (updateEnv ρ v ((M : ℤ) * x)) =
      (if t.coeffOf v = 0 then 1 else ((M / (t.coeffOf v).natAbs : ℕ) : ℤ)) *
        t.eval (updateEnv ρ v x) := by
  by_cases hc : t.coeffOf v = 0
  · simp only [scaleTermForVar_of_zero hc, hc, ↓reduceIte, one_mul]
    rw [t.eval_update, t.eval_update, hc]
    ring
  · rw [scaleTermForVar_of_ne_zero hc]
    simp only [hc, ↓reduceIte]
    set c := t.coeffOf v
    set k : ℕ := M / c.natAbs
    set sgn : ℤ := if 0 < c then 1 else -1
    have hmul_nat : k * c.natAbs = M := Nat.div_mul_cancel (hdvd hc)
    have hmul_int : (k : ℤ) * c = sgn * (M : ℤ) := by
      have hkM : (k : ℤ) * (c.natAbs : ℤ) = (M : ℤ) := by exact_mod_cast hmul_nat
      by_cases hpos : 0 < c
      · have hsgn : sgn = 1 := by simp [sgn, hpos]
        have habs : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg (by omega)
        rw [hsgn, one_mul, ← hkM, habs]
      · have hsgn : sgn = -1 := by simp [sgn, hpos]
        have habs : (c.natAbs : ℤ) = -c := by omega
        rw [hsgn, ← hkM, habs]; ring
    rw [t.eval_update]
    simp only [LinTerm.eval, evalCoeffs_insertCoeff, updateEnv_same, evalCoeffs_scaleCoeffs,
      evalCoeffs_dropVarList_update, LinTerm.dropVar]
    change (k : ℤ) * t.const + (sgn * ((M : ℤ) * x) + (k : ℤ) * evalCoeffs (dropVarList v t.coeffs) ρ) =
      (k : ℤ) * (c * x + (t.const + evalCoeffs (dropVarList v t.coeffs) ρ))
    have h1 : (k : ℤ) * (c * x + (t.const + evalCoeffs (dropVarList v t.coeffs) ρ)) =
        ((k : ℤ) * c) * x + (k : ℤ) * t.const + (k : ℤ) * evalCoeffs (dropVarList v t.coeffs) ρ := by
      ring
    rw [h1, hmul_int]; ring

/-- `scaleTermForVar` produces a `v`-coefficient in `{-1, 0, 1}`. -/
theorem coeffOf_scaleTermForVar (v M : ℕ) (t : LinTerm) :
    (scaleTermForVar v M t).coeffOf v =
      if t.coeffOf v = 0 then 0 else if 0 < t.coeffOf v then 1 else -1 := by
  by_cases hc : t.coeffOf v = 0
  · simp [scaleTermForVar_of_zero hc, hc]
  · rw [scaleTermForVar_of_ne_zero hc]
    have hc' : coeffOfList t.coeffs v ≠ 0 := hc
    simp only [LinTerm.coeffOf, hc', ↓reduceIte, coeffOfList_insertCoeff,
      coeffOfList_scaleCoeffs, coeffOfList_dropVarList_same, mul_zero, add_zero]

/-- `scaleTermForVar` preserves `CanonicalCoeffs`. -/
theorem canonical_scaleTermForVar (v M : ℕ) {t : LinTerm} (hcan : CanonicalCoeffs t.coeffs) :
    CanonicalCoeffs (scaleTermForVar v M t).coeffs := by
  by_cases hc : t.coeffOf v = 0
  · simpa [scaleTermForVar_of_zero hc] using hcan
  · rw [scaleTermForVar_of_ne_zero hc]
    exact canonical_insertCoeff (canonical_scaleCoeffs _ (canonical_dropVarList v hcan))

/-- `scaleAtomForVar` preserves exact truth under the substitution `x' = M * x`. -/
theorem eval_scaleAtomForVar {v M : ℕ} (hM : 1 ≤ M) {a : LinAtom}
    (hdvd : a.term.coeffOf v ≠ 0 → (a.term.coeffOf v).natAbs ∣ M) (ρ : ℕ → ℤ) (x : ℤ) :
    (scaleAtomForVar v M a).eval (updateEnv ρ v ((M : ℤ) * x)) ↔
      a.eval (updateEnv ρ v x) := by
  by_cases hc : a.term.coeffOf v = 0
  · simp only [scaleAtomForVar, hc, ↓reduceIte]
    cases a with
    | ltZero t =>
      dsimp only [LinAtom.term] at hc
      simp only [LinAtom.eval, t.eval_update, hc, zero_mul, zero_add]
    | dvd d t =>
      dsimp only [LinAtom.term] at hc
      simp only [LinAtom.eval, t.eval_update, hc, zero_mul, zero_add]
    | ndvd d t =>
      dsimp only [LinAtom.term] at hc
      simp only [LinAtom.eval, t.eval_update, hc, zero_mul, zero_add]
  · have hterm := eval_scaleTermForVar hdvd ρ x
    simp only [hc, ↓reduceIte] at hterm
    have hkpos : 0 < M / (a.term.coeffOf v).natAbs := by
      have hle : (a.term.coeffOf v).natAbs ≤ M := Nat.le_of_dvd hM (hdvd hc)
      have hcpos : 0 < (a.term.coeffOf v).natAbs := Int.natAbs_pos.mpr hc
      exact Nat.div_pos hle hcpos
    have hkint : (0 : ℤ) < ((M / (a.term.coeffOf v).natAbs : ℕ) : ℤ) := Int.natCast_pos.mpr hkpos
    have hkne : ((M / (a.term.coeffOf v).natAbs : ℕ) : ℤ) ≠ 0 := ne_of_gt hkint
    cases a with
    | ltZero t =>
      dsimp only [LinAtom.term] at hc hterm hkint
      simp only [scaleAtomForVar, LinAtom.term, hc, ↓reduceIte, LinAtom.eval, hterm]
      exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
    | dvd d t =>
      dsimp only [LinAtom.term] at hc hterm hkne
      simp only [scaleAtomForVar, LinAtom.term, hc, ↓reduceIte, LinAtom.eval, hterm, Nat.cast_mul]
      exact mul_dvd_mul_iff_left hkne
    | ndvd d t =>
      dsimp only [LinAtom.term] at hc hterm hkne
      simp only [scaleAtomForVar, LinAtom.term, hc, ↓reduceIte, LinAtom.eval, hterm, Nat.cast_mul]
      exact not_congr (mul_dvd_mul_iff_left hkne)

/-- Scale every atom in `φ` for variable `v` with common multiple `M`. -/
def scaleForVar (v M : ℕ) (φ : QFForm) : QFForm :=
  φ.bindAtoms fun a => .atom (scaleAtomForVar v M a)

/-- Unitize variable `v` in `φ`: scale all `v`-coefficients to `±1` using `M = lcmVarCoeffs v φ`
and conjoin `M ∣ x_v`. -/
def unitizeVar (v : ℕ) (φ : QFForm) : QFForm :=
  let M := lcmVarCoeffs v φ
  .and (.atom (.dvd M (LinTerm.var v))) (scaleForVar v M φ)

/-- Predicate asserting every atom of `φ` has `v`-coefficient in `{-1, 0, 1}`. -/
def UnitCoeff (v : ℕ) (φ : QFForm) : Prop :=
  ∀ a ∈ φ.atoms, a.term.coeffOf v = -1 ∨ a.term.coeffOf v = 0 ∨ a.term.coeffOf v = 1

/-- `unitizeVar v φ` has unit `v`-coefficients everywhere. -/
theorem unitCoeff_unitizeVar (v : ℕ) (φ : QFForm) : UnitCoeff v (unitizeVar v φ) := by
  intro b hb
  simp only [unitizeVar, QFForm.atoms, List.mem_append, List.mem_singleton] at hb
  rcases hb with rfl | hb'
  · right; right
    simp [LinAtom.term, LinTerm.var, LinTerm.coeffOf, coeffOfList]
  · obtain ⟨a, _, hba⟩ := QFForm.mem_atoms_bindAtoms hb'
    simp only [QFForm.atoms, List.mem_singleton] at hba
    subst hba
    rw [term_scaleAtomForVar, coeffOf_scaleTermForVar]
    split_ifs <;> simp

/-- `unitizeVar v φ` preserves `PosMod` and `Canonical`. -/
theorem posMod_canonical_unitizeVar (v : ℕ) {φ : QFForm} (hpm : φ.PosMod) (hcan : φ.Canonical) :
    (unitizeVar v φ).PosMod ∧ (unitizeVar v φ).Canonical := by
  have hM : 1 ≤ lcmVarCoeffs v φ := lcmVarCoeffs_pos v φ
  rw [QFForm.posMod_iff_forall_atoms] at hpm ⊢
  rw [QFForm.canonical_iff_forall_atoms] at hcan ⊢
  constructor
  · intro b hb
    simp only [unitizeVar, QFForm.atoms, List.mem_append, List.mem_singleton] at hb
    rcases hb with rfl | hb'
    · exact hM
    · obtain ⟨a, ha, hba⟩ := QFForm.mem_atoms_bindAtoms hb'
      simp only [QFForm.atoms, List.mem_singleton] at hba
      subst hba
      have hpa := hpm a ha
      unfold scaleAtomForVar
      split_ifs with hc
      · exact hpa
      · have hdvd := coeffOf_dvd_lcmVarCoeffs ha hc
        have hkpos : 1 ≤ lcmVarCoeffs v φ / (a.term.coeffOf v).natAbs :=
          Nat.div_pos (Nat.le_of_dvd hM hdvd) (Int.natAbs_pos.mpr hc)
        cases a with
        | ltZero t => trivial
        | dvd d t => exact Nat.mul_pos hkpos hpa
        | ndvd d t => exact Nat.mul_pos hkpos hpa
  · intro b hb
    simp only [unitizeVar, QFForm.atoms, List.mem_append, List.mem_singleton] at hb
    rcases hb with rfl | hb'
    · exact ⟨by decide, fun _ h => by simp at h, trivial⟩
    · obtain ⟨a, ha, hba⟩ := QFForm.mem_atoms_bindAtoms hb'
      simp only [QFForm.atoms, List.mem_singleton] at hba
      subst hba
      rw [term_scaleAtomForVar]
      exact canonical_scaleTermForVar v _ (hcan a ha)

/-- Exact existential equivalence of `unitizeVar`. -/
theorem eval_unitizeVar_iff (v : ℕ) (φ : QFForm) (ρ : ℕ → ℤ) :
    (∃ x : ℤ, φ.eval (updateEnv ρ v x)) ↔
      ∃ x' : ℤ, (unitizeVar v φ).eval (updateEnv ρ v x') := by
  set M := lcmVarCoeffs v φ
  have hM : 1 ≤ M := lcmVarCoeffs_pos v φ
  have hscale : ∀ x : ℤ,
      (scaleForVar v M φ).eval (updateEnv ρ v ((M : ℤ) * x)) ↔ φ.eval (updateEnv ρ v x) := by
    intro x
    exact (QFForm.eval_bindAtoms_iff fun a ha =>
      (eval_scaleAtomForVar hM (fun hc => coeffOf_dvd_lcmVarCoeffs ha hc) ρ x).symm).symm
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(M : ℤ) * x, ?_, (hscale x).mpr hx⟩
    simp only [QFForm.eval, LinAtom.eval, LinTerm.eval_var, updateEnv_same]
    exact ⟨x, rfl⟩
  · rintro ⟨x', hdvd, hψ⟩
    simp only [QFForm.eval, LinAtom.eval, LinTerm.eval_var, updateEnv_same] at hdvd
    rcases hdvd with ⟨x, rfl⟩
    exact ⟨x, (hscale x).mp hψ⟩

/-! ## Section 3: Cooper's Witness Theorem and Complete Quantifier Elimination -/

/-- Positive LCM of all divisibility moduli appearing in `φ`. -/
def lcmDivs (φ : QFForm) : ℕ :=
  lcmList (φ.atoms.map fun
    | .ltZero _ => 1
    | .dvd d _ => d
    | .ndvd d _ => d)

/-- `lcmDivs φ` is always positive. -/
theorem lcmDivs_pos (φ : QFForm) : 1 ≤ lcmDivs φ :=
  lcmList_pos _

/-- Every divisibility modulus in a `PosMod` formula divides `lcmDivs φ`. -/
theorem dvd_lcmDivs {φ : QFForm} (hpm : φ.PosMod) :
    ∀ a ∈ φ.atoms, match a with
      | .ltZero _ => True
      | .dvd d _ => d ∣ lcmDivs φ
      | .ndvd d _ => d ∣ lcmDivs φ := by
  rw [QFForm.posMod_iff_forall_atoms] at hpm
  intro a ha
  have hpa := hpm a ha
  cases a with
  | ltZero t => trivial
  | dvd d t =>
    exact dvd_lcmList (List.mem_map.mpr ⟨.dvd d t, ha, rfl⟩) (Nat.ne_of_gt hpa)
  | ndvd d t =>
    exact dvd_lcmList (List.mem_map.mpr ⟨.ndvd d t, ha, rfl⟩) (Nat.ne_of_gt hpa)

/-- Minus-infinity limit of a unit-coefficient atom in variable `v`: upper bounds `x + r < 0`
become `⊤`, lower bounds `-x + r < 0` become `⊥`, and divisibilities remain unchanged. -/
def minusInfAtom (v : ℕ) : LinAtom → QFForm
  | .ltZero t =>
    if t.coeffOf v = 1 then .top
    else if t.coeffOf v = -1 then .bot
    else .atom (.ltZero t)
  | .dvd d t => .atom (.dvd d t)
  | .ndvd d t => .atom (.ndvd d t)

/-- Minus-infinity projection of a unit-coefficient `QFForm`. -/
def minusInfForm (v : ℕ) (φ : QFForm) : QFForm :=
  φ.bindAtoms (minusInfAtom v)

/-- Strict lower-bound terms `b` arising from `-x_v + b < 0` (`b < x_v`) in `φ`. -/
def lowerBounds (v : ℕ) (φ : QFForm) : List LinTerm :=
  φ.atoms.filterMap fun
    | .ltZero t => if t.coeffOf v = -1 then some (t.dropVar v) else none
    | _ => none

/-- Substitute linear term `s` for variable `v` inside an atom. -/
def substVarAtom (v : ℕ) (s : LinTerm) : LinAtom → LinAtom
  | .ltZero t => .ltZero (t.substVar v s)
  | .dvd d t => .dvd d (t.substVar v s)
  | .ndvd d t => .ndvd d (t.substVar v s)

/-- `substVarAtom` matches evaluating in the updated environment. -/
@[simp] theorem eval_substVarAtom (v : ℕ) (s : LinTerm) (a : LinAtom) (ρ : ℕ → ℤ) :
    (substVarAtom v s a).eval ρ ↔ a.eval (updateEnv ρ v (s.eval ρ)) := by
  cases a <;> simp [substVarAtom, LinAtom.eval]

/-- Substitute linear term `s` for variable `v` throughout `φ` with constant folding. -/
def substVarQF (v : ℕ) (s : LinTerm) (φ : QFForm) : QFForm :=
  simpQF (φ.bindAtoms fun a => .atom (substVarAtom v s a))

/-- `substVarQF` matches evaluating in the updated environment. -/
@[simp] theorem eval_substVarQF (v : ℕ) (s : LinTerm) (φ : QFForm) (ρ : ℕ → ℤ) :
    (substVarQF v s φ).eval ρ ↔ φ.eval (updateEnv ρ v (s.eval ρ)) := by
  rw [substVarQF, eval_simpQF]
  exact (QFForm.eval_bindAtoms_iff fun a _ => (eval_substVarAtom v s a ρ).symm).symm

/-- Congruence mod `d` for any `d ∣ L` when `L ∣ (x - y)`. -/
private theorem dvd_eval_congr_mod {d L : ℕ} {t : LinTerm} {v : ℕ} {ρ : ℕ → ℤ} {x y : ℤ}
    (hdL : d ∣ L) (hxy : (L : ℤ) ∣ (x - y)) :
    ((d : ℤ) ∣ t.eval (updateEnv ρ v x)) ↔ ((d : ℤ) ∣ t.eval (updateEnv ρ v y)) := by
  have hdxy : (d : ℤ) ∣ (x - y) := dvd_trans (Int.ofNat_dvd.mpr hdL) hxy
  have hdiff : t.eval (updateEnv ρ v x) - t.eval (updateEnv ρ v y) = t.coeffOf v * (x - y) := by
    rw [t.eval_update, t.eval_update]; ring
  have hd_diff : (d : ℤ) ∣ (t.eval (updateEnv ρ v x) - t.eval (updateEnv ρ v y)) := by
    rw [hdiff]; exact dvd_mul_of_dvd_right hdxy _
  constructor
  · intro hx
    have hsub := Int.dvd_sub hx hd_diff
    have heq : t.eval (updateEnv ρ v x) -
        (t.eval (updateEnv ρ v x) - t.eval (updateEnv ρ v y)) = t.eval (updateEnv ρ v y) := by ring
    rwa [heq] at hsub
  · intro hy
    have hadd := Int.dvd_add hy hd_diff
    have heq : t.eval (updateEnv ρ v y) +
        (t.eval (updateEnv ρ v x) - t.eval (updateEnv ρ v y)) = t.eval (updateEnv ρ v x) := by ring
    rwa [heq] at hadd

/-- For any integer `z` and positive modulus `L ≥ 1`, there is a residue `j ∈ {1, ..., L}`
satisfying `L ∣ (z - j)`, and if `z > 0` then `j ≤ z`. -/
private theorem exists_pos_residue {L : ℕ} (hL : 1 ≤ L) (z : ℤ) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ L ∧ ((L : ℤ) ∣ (z - (j : ℤ))) ∧ (0 < z → (j : ℤ) ≤ z) := by
  have hLint : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr hL
  have hr_nonneg : 0 ≤ (z - 1) % (L : ℤ) := Int.emod_nonneg (z - 1) (ne_of_gt hLint)
  have hr_lt : (z - 1) % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos (z - 1) hLint
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hr_nonneg
  refine ⟨r + 1, by omega, by omega, ?_, ?_⟩
  · have hdiv : (z - 1) % (L : ℤ) = (z - 1) - (L : ℤ) * ((z - 1) / (L : ℤ)) :=
      Int.emod_def (z - 1) (L : ℤ)
    refine ⟨(z - 1) / (L : ℤ), ?_⟩
    push_cast
    linarith
  · intro hz
    have hpos : 0 ≤ z - 1 := by omega
    have hdiv : (z - 1) % (L : ℤ) = (z - 1) - (L : ℤ) * ((z - 1) / (L : ℤ)) :=
      Int.emod_def (z - 1) (L : ℤ)
    have hq : 0 ≤ (z - 1) / (L : ℤ) := Int.ediv_nonneg hpos (le_of_lt hLint)
    have hmul : 0 ≤ (L : ℤ) * ((z - 1) / (L : ℤ)) := mul_nonneg (le_of_lt hLint) hq
    push_cast
    linarith

/-- Maximum of a nonempty list of integers. -/
private theorem exists_max_of_list {α : Type} (f : α → ℤ) :
    ∀ (xs : List α), (∃ a ∈ xs, True) → ∃ m ∈ xs, ∀ a ∈ xs, f a ≤ f m
  | [], ⟨_, h, _⟩ => by simp at h
  | [x], _ => ⟨x, List.mem_singleton_self x, fun a ha => by
      simp only [List.mem_singleton] at ha; subst ha; exact le_refl _⟩
  | x :: y :: rest, _ => by
    obtain ⟨m, hm, hmax⟩ := exists_max_of_list f (y :: rest) ⟨y, List.mem_cons_self .., trivial⟩
    by_cases hxm : f x ≤ f m
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun a ha => ?_⟩
      simp only [List.mem_cons] at ha
      rcases ha with rfl | hrest
      · exact hxm
      · exact hmax a (List.mem_cons.mpr hrest)
    · refine ⟨x, List.mem_cons_self .., fun a ha => ?_⟩
      simp only [List.mem_cons] at ha
      rcases ha with rfl | hrest
      · exact le_refl _
      · exact le_trans (hmax a (List.mem_cons.mpr hrest)) (le_of_not_ge hxm)

/-- Identity for `bindAtoms` with `QFForm.atom`. -/
private theorem bindAtoms_atom (φ : QFForm) : φ.bindAtoms QFForm.atom = φ := by
  induction φ with
  | top => rfl
  | bot => rfl
  | atom _ => rfl
  | and _ _ ih₁ ih₂ => simp only [QFForm.bindAtoms, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp only [QFForm.bindAtoms, ih₁, ih₂]

/-- Every element of a natural-number list is bounded by its sum. -/
private theorem mem_le_sum_nat {a : ℕ} {xs : List ℕ} (ha : a ∈ xs) : a ≤ xs.sum := by
  induction xs with
  | nil => simp at ha
  | cons x rest ih =>
    simp only [List.mem_cons] at ha
    simp only [List.sum_cons]
    rcases ha with rfl | hrest
    · omega
    · exact Nat.le_trans (ih hrest) (Nat.le_add_left _ _)

/-- Given any `R : ℕ` bounding `|(a.term.dropVar v).eval ρ|` for all atoms of `φ` and any
`j ∈ {1, ..., L}`, evaluating `φ` at the concrete minus-infinity test point
`x = -((R / L + 2) * L) + j` agrees identically with `minusInfForm v φ` at `j`. -/
theorem eval_minusInf_concrete {v : ℕ} {φ : QFForm} (hpm : φ.PosMod) (hu : UnitCoeff v φ)
    {ρ : ℕ → ℤ} {R : ℕ} (hR : ∀ a ∈ φ.atoms, ((a.term.dropVar v).eval ρ).natAbs ≤ R)
    {j : ℕ} (_hj1 : 1 ≤ j) (hjL : j ≤ lcmDivs φ) :
    let L := lcmDivs φ
    let x : ℤ := -(((R / L + 2) * L : ℕ) : ℤ) + (j : ℤ)
    φ.eval (updateEnv ρ v x) ↔ (minusInfForm v φ).eval (updateEnv ρ v (j : ℤ)) := by
  set L := lcmDivs φ
  have hL : 1 ≤ L := lcmDivs_pos φ
  set K := R / L + 2
  set x : ℤ := -((K * L : ℕ) : ℤ) + (j : ℤ)
  have hKL : R + L < K * L := by
    have hdiv := Nat.div_add_mod R L
    have hmod : R % L < L := Nat.mod_lt R hL
    have hmul : K * L = L * (R / L) + L + L := by dsimp only [K]; ring
    omega
  have hx_lt : x < -(R : ℤ) := by
    have : (R : ℤ) + (L : ℤ) < ((K * L : ℕ) : ℤ) := by exact_mod_cast hKL
    have hj' : (j : ℤ) ≤ (L : ℤ) := by exact_mod_cast hjL
    omega
  have hmod : (L : ℤ) ∣ (x - (j : ℤ)) := ⟨-(K : ℤ), by push_cast [x]; ring⟩
  change φ.eval (updateEnv ρ v x) ↔ (minusInfForm v φ).eval (updateEnv ρ v (j : ℤ))
  apply QFForm.eval_bindAtoms_iff
  intro a ha
  have hRa : ((a.term.dropVar v).eval ρ).natAbs ≤ R := hR a ha
  have hra_le : (a.term.dropVar v).eval ρ ≤ (R : ℤ) := by omega
  have hra_ge : -(R : ℤ) ≤ (a.term.dropVar v).eval ρ := by omega
  have hdiv := dvd_lcmDivs hpm a ha
  have hcoeff := hu a ha
  cases a with
  | ltZero t =>
    dsimp only [LinAtom.term] at hRa hra_le hra_ge hcoeff
    simp only [minusInfAtom]
    rcases hcoeff with hneg | hzero | hpos
    · have hne : (-1 : ℤ) ≠ 1 := by decide
      simp only [hneg, hne, ↓reduceIte, QFForm.eval, LinAtom.eval]
      rw [t.eval_update, hneg]; dsimp only [x] at hx_lt ⊢
      exact iff_false_intro (by omega)
    · have hne1 : (0 : ℤ) ≠ 1 := by decide
      have hne2 : (0 : ℤ) ≠ -1 := by decide
      simp only [hzero, hne1, hne2, ↓reduceIte, QFForm.eval, LinAtom.eval]
      rw [t.eval_update, t.eval_update, hzero]; simp
    · simp only [hpos, ↓reduceIte, QFForm.eval, LinAtom.eval]
      rw [t.eval_update, hpos]; dsimp only [x] at hx_lt ⊢
      exact iff_true_intro (by omega)
  | dvd d t =>
    simp only [minusInfAtom, QFForm.eval, LinAtom.eval]
    exact dvd_eval_congr_mod hdiv hmod
  | ndvd d t =>
    simp only [minusInfAtom, QFForm.eval, LinAtom.eval]
    exact not_congr (dvd_eval_congr_mod hdiv hmod)

/-- **Cooper's Witness Theorem (1972) for unit-coefficient formulas:**
`∃ x ∈ ℤ, φ(x)` holds iff either `minusInfForm v φ` holds at some `j ∈ {1, ..., L}`, or `φ`
holds at `b + j` for some lower bound `b ∈ lowerBounds v φ` and `j ∈ {1, ..., L}`. -/
theorem cooper_unit_exists_iff {v : ℕ} {φ : QFForm} (hpm : φ.PosMod) (hu : UnitCoeff v φ)
    (ρ : ℕ → ℤ) :
    (∃ x : ℤ, φ.eval (updateEnv ρ v x)) ↔
      (∃ j : ℕ, 1 ≤ j ∧ j ≤ lcmDivs φ ∧ (minusInfForm v φ).eval (updateEnv ρ v (j : ℤ))) ∨
      (∃ b ∈ lowerBounds v φ, ∃ j : ℕ, 1 ≤ j ∧ j ≤ lcmDivs φ ∧
        φ.eval (updateEnv ρ v (b.eval ρ + (j : ℤ)))) := by
  set L := lcmDivs φ
  have hL : 1 ≤ L := lcmDivs_pos φ
  constructor
  · rintro ⟨x, hx⟩
    set active := (lowerBounds v φ).filter fun b => decide (b.eval ρ < x)
    by_cases hact : active = []
    · -- Case 1: no lower bound is strictly below `x`; project to `-∞` at residue `j ≡ x (mod L)`.
      left
      obtain ⟨j, hj1, hjL, hmod, _⟩ := exists_pos_residue hL x
      refine ⟨j, hj1, hjL, ?_⟩
      refine QFForm.eval_bindAtoms_of_imp (fun a ha haev => ?_) hx
      have hdiv := dvd_lcmDivs hpm a ha
      have hcoeff := hu a ha
      cases a with
      | ltZero t =>
        dsimp only [LinAtom.term] at hcoeff
        simp only [minusInfAtom]
        rcases hcoeff with hneg | hzero | hpos
        · exfalso
          have hbmem : t.dropVar v ∈ lowerBounds v φ :=
            List.mem_filterMap.mpr ⟨.ltZero t, ha, by simp [hneg]⟩
          have hlt : (t.dropVar v).eval ρ < x := by
            simp only [LinAtom.eval, t.eval_update, hneg] at haev; omega
          have hmem_act : t.dropVar v ∈ active :=
            List.mem_filter.mpr ⟨hbmem, decide_eq_true hlt⟩
          rw [hact] at hmem_act; simp at hmem_act
        · have hne1 : t.coeffOf v ≠ 1 := by omega
          have hne2 : t.coeffOf v ≠ -1 := by omega
          simp only [hne1, hne2, ↓reduceIte, QFForm.eval, LinAtom.eval] at haev ⊢
          rw [t.eval_update, hzero, zero_mul, zero_add] at haev ⊢
          exact haev
        · simp [hpos, QFForm.eval]
      | dvd d t =>
        simp only [minusInfAtom, QFForm.eval, LinAtom.eval] at haev ⊢
        exact (dvd_eval_congr_mod hdiv hmod).mp haev
      | ndvd d t =>
        simp only [minusInfAtom, QFForm.eval, LinAtom.eval] at haev ⊢
        exact (not_congr (dvd_eval_congr_mod hdiv hmod)).mp haev
    · -- Case 2: pick the maximum active lower bound `b*` and shift `x` down to `b* + j`.
      right
      have hne_act : ∃ b ∈ active, True := by
        cases h : active with
        | nil => exact absurd h hact
        | cons b _ => exact ⟨b, by simp, trivial⟩
      obtain ⟨bstar, hbstar_act, hmax⟩ := exists_max_of_list (fun b : LinTerm => b.eval ρ) active hne_act
      have hbstar_mem : bstar ∈ lowerBounds v φ := (List.mem_filter.mp hbstar_act).1
      have hbstar_lt : bstar.eval ρ < x := of_decide_eq_true (List.mem_filter.mp hbstar_act).2
      obtain ⟨j, hj1, hjL, hmod, hjle⟩ := exists_pos_residue hL (x - bstar.eval ρ)
      have hj_le_diff : (j : ℤ) ≤ x - bstar.eval ρ := hjle (by omega)
      set x' : ℤ := bstar.eval ρ + (j : ℤ)
      have hx'_le : x' ≤ x := by omega
      have hx'_gt : bstar.eval ρ < x' := by omega
      have hmod' : (L : ℤ) ∣ (x - x') := by
        have heq : x - x' = x - bstar.eval ρ - (j : ℤ) := by ring
        rw [heq]; exact hmod
      refine ⟨bstar, hbstar_mem, j, hj1, hjL, ?_⟩
      -- Monotonicity of positive Boolean combinations from `x` to `x'`.
      have hmono : ∀ a ∈ φ.atoms, a.eval (updateEnv ρ v x) → a.eval (updateEnv ρ v x') := by
        intro a ha haev
        have hdiv := dvd_lcmDivs hpm a ha
        have hcoeff := hu a ha
        cases a with
        | ltZero t =>
          dsimp only [LinAtom.term] at hcoeff
          simp only [LinAtom.eval, t.eval_update] at haev ⊢
          rcases hcoeff with hneg | hzero | hpos
          · rw [hneg] at haev ⊢
            have hbmem : t.dropVar v ∈ lowerBounds v φ :=
              List.mem_filterMap.mpr ⟨.ltZero t, ha, by simp [hneg]⟩
            have hlt : (t.dropVar v).eval ρ < x := by omega
            have hmem_act : t.dropVar v ∈ active :=
              List.mem_filter.mpr ⟨hbmem, decide_eq_true hlt⟩
            have hle_star : (t.dropVar v).eval ρ ≤ bstar.eval ρ := hmax _ hmem_act
            omega
          · rw [hzero] at haev ⊢; omega
          · rw [hpos] at haev ⊢; omega
        | dvd d t => exact (dvd_eval_congr_mod hdiv hmod').mp haev
        | ndvd d t => exact (not_congr (dvd_eval_congr_mod hdiv hmod')).mp haev
      rw [← bindAtoms_atom φ]
      exact QFForm.eval_bindAtoms_of_imp hmono hx
  · rintro (⟨j, hj1, hjL, hinf⟩ | ⟨b, _, j, _, _, hfin⟩)
    · -- Compute an explicit upper bound `R` on all remainder terms of `φ` under `ρ`.
      set R : ℕ := (φ.atoms.map fun a => ((a.term.dropVar v).eval ρ).natAbs).sum
      have hR : ∀ a ∈ φ.atoms, ((a.term.dropVar v).eval ρ).natAbs ≤ R := by
        intro a ha
        have hmem : ((a.term.dropVar v).eval ρ).natAbs ∈
            φ.atoms.map (fun b => ((b.term.dropVar v).eval ρ).natAbs) :=
          List.mem_map.mpr ⟨a, ha, rfl⟩
        exact mem_le_sum_nat hmem
      exact ⟨-(((R / L + 2) * L : ℕ) : ℤ) + (j : ℤ),
        (eval_minusInf_concrete hpm hu hR hj1 hjL).mpr hinf⟩
    · exact ⟨b.eval ρ + (j : ℤ), hfin⟩

/-- **Concrete Small-Witness Theorem for unit-coefficient formulas:**
If every remainder term `(a.term.dropVar v).eval ρ` has magnitude `≤ R`, then any existential
witness for `φ` can be replaced by a witness with `|x| ≤ R + 2 * lcmDivs φ + 1`. -/
theorem cooper_unit_small_witness {v : ℕ} {φ : QFForm} (hpm : φ.PosMod) (hu : UnitCoeff v φ)
    {ρ : ℕ → ℤ} {R : ℕ} (hR : ∀ a ∈ φ.atoms, ((a.term.dropVar v).eval ρ).natAbs ≤ R) :
    (∃ x : ℤ, φ.eval (updateEnv ρ v x)) ↔
      ∃ x : ℤ, x.natAbs ≤ R + 2 * lcmDivs φ + 1 ∧ φ.eval (updateEnv ρ v x) := by
  set L := lcmDivs φ
  have hL : 1 ≤ L := lcmDivs_pos φ
  constructor
  · intro hex
    rcases (cooper_unit_exists_iff hpm hu ρ).mp hex with
      ⟨j, hj1, hjL, hinf⟩ | ⟨b, hb, j, hj1, hjL, hfin⟩
    · set x : ℤ := -(((R / L + 2) * L : ℕ) : ℤ) + (j : ℤ)
      refine ⟨x, ?_, (eval_minusInf_concrete hpm hu hR hj1 hjL).mpr hinf⟩
      have hmul : (R / L) * L ≤ R := Nat.div_mul_le_self R L
      have hKL : (R / L + 2) * L ≤ R + 2 * L := by
        have : (R / L + 2) * L = (R / L) * L + 2 * L := by ring
        omega
      have hx_le : x.natAbs ≤ (R / L + 2) * L := by
        have h1 : (j : ℤ) ≤ ((R / L + 2) * L : ℕ) := by
          have : j ≤ (R / L + 2) * L :=
            Nat.le_trans hjL (Nat.le_mul_of_pos_left L (Nat.succ_pos (R / L + 1)))
          exact_mod_cast this
        omega
      omega
    · refine ⟨b.eval ρ + (j : ℤ), ?_, hfin⟩
      have hbR : (b.eval ρ).natAbs ≤ R := by
        obtain ⟨a, ha, hfa⟩ := List.mem_filterMap.mp hb
        cases a with
        | ltZero t =>
          simp only at hfa
          split_ifs at hfa with hneg
          · injection hfa with hbeq
            rw [← hbeq]
            exact hR (.ltZero t) ha
        | dvd _ _ => simp at hfa
        | ndvd _ _ => simp at hfa
      have hadd := Int.natAbs_add_le (b.eval ρ) (j : ℤ)
      simp only [Int.natAbs_natCast] at hadd
      omega
  · rintro ⟨x, _, hx⟩; exact ⟨x, hx⟩

/-- Computable single-existential elimination via Cooper's method with constant folding. -/
def elimOneExists (v : ℕ) (φ : QFForm) : QFForm :=
  let ψ := unitizeVar v φ
  let L := lcmDivs ψ
  let js : List ℕ := (List.range L).map (fun k => k + 1)
  let minf := minusInfForm v ψ
  let infDisj := disjList (js.map fun (j : ℕ) => substVarQF v (LinTerm.ofConst (j : ℤ)) minf)
  let bndDisj := disjList ((lowerBounds v ψ).flatMap fun b =>
    js.map fun (j : ℕ) => substVarQF v (b.addConst (j : ℤ)) ψ)
  simpOr infDisj bndDisj

/-- Computable single-universal elimination via duality `∀ x, φ ↔ ¬∃ x, ¬φ`. -/
def elimOneForall (v : ℕ) (φ : QFForm) : QFForm :=
  (elimOneExists v φ.neg).neg

/-- Eliminate a single quantifier (`∃` or `∀`) from a `QFForm`. -/
def elimOneQuant : Quant → QFForm → QFForm
  | .ex v, φ => elimOneExists v φ
  | .all v, φ => elimOneForall v φ

/-- Eliminate an entire quantifier prefix from innermost to outermost. -/
def elimPrefix : List Quant → QFForm → QFForm
  | [], φ => simpQF φ
  | q :: qs, φ => elimOneQuant q (elimPrefix qs φ)

/-- Eliminate all quantifiers from a `PrenexForm`. -/
def elimPrenex (pf : PrenexForm) : QFForm :=
  elimPrefix pf.quants pf.matrix

/-- Exact soundness and completeness of `elimOneExists`. -/
theorem eval_elimOneExists_iff (v : ℕ) {φ : QFForm} (hpm : φ.PosMod) (ρ : ℕ → ℤ) :
    (elimOneExists v φ).eval ρ ↔ ∃ x : ℤ, φ.eval (updateEnv ρ v x) := by
  set ψ := unitizeVar v φ
  have hpmψ : ψ.PosMod := by
    have hM : 1 ≤ lcmVarCoeffs v φ := lcmVarCoeffs_pos v φ
    rw [QFForm.posMod_iff_forall_atoms] at hpm ⊢
    intro b hb
    simp only [ψ, unitizeVar, QFForm.atoms, List.mem_append, List.mem_singleton] at hb
    rcases hb with rfl | hb'
    · exact hM
    · obtain ⟨a, ha, hba⟩ := QFForm.mem_atoms_bindAtoms hb'
      simp only [QFForm.atoms, List.mem_singleton] at hba
      subst hba
      have hpa := hpm a ha
      unfold scaleAtomForVar
      split_ifs with hc
      · exact hpa
      · have hdvd := coeffOf_dvd_lcmVarCoeffs ha hc
        have hkpos : 1 ≤ lcmVarCoeffs v φ / (a.term.coeffOf v).natAbs :=
          Nat.div_pos (Nat.le_of_dvd hM hdvd) (Int.natAbs_pos.mpr hc)
        cases a with
        | ltZero t => trivial
        | dvd d t => exact Nat.mul_pos hkpos hpa
        | ndvd d t => exact Nat.mul_pos hkpos hpa
  have huψ : UnitCoeff v ψ := unitCoeff_unitizeVar v φ
  rw [eval_unitizeVar_iff v φ ρ, cooper_unit_exists_iff hpmψ huψ ρ]
  simp only [elimOneExists, eval_simpOr, eval_disjList, List.mem_map, List.mem_range,
    List.mem_flatMap]
  apply or_congr
  · constructor
    · rintro ⟨f, ⟨j, ⟨k, hk, rfl⟩, rfl⟩, hf⟩
      rw [eval_substVarQF, LinTerm.eval_ofConst] at hf
      exact ⟨k + 1, by omega, by change k + 1 ≤ lcmDivs (unitizeVar v φ); omega, hf⟩
    · rintro ⟨j, hj1, hjL, hinf⟩
      refine ⟨substVarQF v (LinTerm.ofConst (j : ℤ)) (minusInfForm v ψ),
        ⟨j, ⟨j - 1, by change j - 1 < lcmDivs ψ; omega, by omega⟩, rfl⟩, ?_⟩
      rwa [eval_substVarQF, LinTerm.eval_ofConst]
  · constructor
    · rintro ⟨f, ⟨b, hb, j, ⟨k, hk, rfl⟩, rfl⟩, hf⟩
      rw [eval_substVarQF, LinTerm.eval_addConst] at hf
      exact ⟨b, hb, k + 1, by omega, by change k + 1 ≤ lcmDivs (unitizeVar v φ); omega, hf⟩
    · rintro ⟨b, hb, j, hj1, hjL, hfin⟩
      refine ⟨substVarQF v (b.addConst (j : ℤ)) ψ,
        ⟨b, hb, j, ⟨j - 1, by change j - 1 < lcmDivs ψ; omega, by omega⟩, rfl⟩, ?_⟩
      rwa [eval_substVarQF, LinTerm.eval_addConst]

/-- `elimOneExists` preserves `PosMod`. -/
theorem posMod_elimOneExists (v : ℕ) {φ : QFForm} (hpm : φ.PosMod) :
    (elimOneExists v φ).PosMod := by
  set ψ := unitizeVar v φ
  have hpmψ : ψ.PosMod := by
    have hM : 1 ≤ lcmVarCoeffs v φ := lcmVarCoeffs_pos v φ
    rw [QFForm.posMod_iff_forall_atoms] at hpm ⊢
    intro b hb
    simp only [ψ, unitizeVar, QFForm.atoms, List.mem_append, List.mem_singleton] at hb
    rcases hb with rfl | hb'
    · exact hM
    · obtain ⟨a, ha, hba⟩ := QFForm.mem_atoms_bindAtoms hb'
      simp only [QFForm.atoms, List.mem_singleton] at hba
      subst hba
      have hpa := hpm a ha
      unfold scaleAtomForVar
      split_ifs with hc
      · exact hpa
      · have hdvd := coeffOf_dvd_lcmVarCoeffs ha hc
        have hkpos : 1 ≤ lcmVarCoeffs v φ / (a.term.coeffOf v).natAbs :=
          Nat.div_pos (Nat.le_of_dvd hM hdvd) (Int.natAbs_pos.mpr hc)
        cases a with
        | ltZero t => trivial
        | dvd d t => exact Nat.mul_pos hkpos hpa
        | ndvd d t => exact Nat.mul_pos hkpos hpa
  have hsubst_pm : ∀ (s : LinTerm) (χ : QFForm), χ.PosMod → (substVarQF v s χ).PosMod := by
    intro s χ hχ
    rw [QFForm.posMod_iff_forall_atoms] at hχ ⊢
    intro a ha
    have ha' := mem_atoms_simpQF ha
    obtain ⟨b, hb, hba⟩ := QFForm.mem_atoms_bindAtoms ha'
    simp only [QFForm.atoms, List.mem_singleton] at hba
    subst hba
    have hpb := hχ b hb
    cases b <;> exact hpb
  have hminf_pm : (minusInfForm v ψ).PosMod := by
    rw [QFForm.posMod_iff_forall_atoms] at hpmψ ⊢
    intro a ha
    obtain ⟨b, hb, hba⟩ := QFForm.mem_atoms_bindAtoms ha
    have hpb := hpmψ b hb
    cases b with
    | ltZero t =>
      simp only [minusInfAtom] at hba
      split_ifs at hba <;> simp [QFForm.atoms] at hba
      subst hba; trivial
    | dvd d t =>
      simp only [minusInfAtom, QFForm.atoms, List.mem_singleton] at hba
      subst hba; exact hpb
    | ndvd d t =>
      simp only [minusInfAtom, QFForm.atoms, List.mem_singleton] at hba
      subst hba; exact hpb
  rw [QFForm.posMod_iff_forall_atoms]
  intro a ha
  dsimp only [elimOneExists] at ha
  rcases mem_atoms_simpOr ha with hinf | hbnd
  · obtain ⟨f, hf, haf⟩ := mem_atoms_disjList hinf
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
    exact (QFForm.posMod_iff_forall_atoms _).mp (hsubst_pm _ _ hminf_pm) a haf
  · obtain ⟨f, hf, haf⟩ := mem_atoms_disjList hbnd
    obtain ⟨b, _, hfj⟩ := List.mem_flatMap.mp hf
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hfj
    exact (QFForm.posMod_iff_forall_atoms _).mp (hsubst_pm _ _ hpmψ) a haf

/-- Exact soundness and completeness of `elimOneForall`. -/
theorem eval_elimOneForall_iff (v : ℕ) {φ : QFForm} (hpm : φ.PosMod) (ρ : ℕ → ℤ) :
    (elimOneForall v φ).eval ρ ↔ ∀ x : ℤ, φ.eval (updateEnv ρ v x) := by
  simp only [elimOneForall, QFForm.eval_neg, eval_elimOneExists_iff v (QFForm.posMod_neg hpm),
    not_exists, not_not]

/-- `elimOneForall` preserves `PosMod`. -/
theorem posMod_elimOneForall (v : ℕ) {φ : QFForm} (hpm : φ.PosMod) :
    (elimOneForall v φ).PosMod :=
  QFForm.posMod_neg (posMod_elimOneExists v (QFForm.posMod_neg hpm))

/-- `elimPrefix` preserves `PosMod`. -/
theorem posMod_elimPrefix : ∀ (qs : List Quant) {φ : QFForm}, φ.PosMod →
    (elimPrefix qs φ).PosMod
  | [], φ, hpm => by
    rw [QFForm.posMod_iff_forall_atoms] at hpm ⊢
    exact fun a ha => hpm a (mem_atoms_simpQF ha)
  | .ex v :: qs, φ, hpm => posMod_elimOneExists v (posMod_elimPrefix qs hpm)
  | .all v :: qs, φ, hpm => posMod_elimOneForall v (posMod_elimPrefix qs hpm)

/-- Exact soundness and completeness of `elimPrefix`. -/
theorem eval_elimPrefix_iff : ∀ (qs : List Quant) {φ : QFForm}, φ.PosMod → ∀ ρ,
    (elimPrefix qs φ).eval ρ ↔ PrenexForm.evalPrefix qs φ.eval ρ
  | [], φ, _, ρ => eval_simpQF φ ρ
  | .ex v :: qs, φ, hpm, ρ => by
    simp only [elimPrefix, elimOneQuant, PrenexForm.evalPrefix]
    rw [eval_elimOneExists_iff v (posMod_elimPrefix qs hpm)]
    exact exists_congr fun z => eval_elimPrefix_iff qs hpm (updateEnv ρ v z)
  | .all v :: qs, φ, hpm, ρ => by
    simp only [elimPrefix, elimOneQuant, PrenexForm.evalPrefix]
    rw [eval_elimOneForall_iff v (posMod_elimPrefix qs hpm)]
    exact forall_congr' fun z => eval_elimPrefix_iff qs hpm (updateEnv ρ v z)

/-- Exact soundness and completeness of `elimPrenex`. -/
theorem eval_elimPrenex_iff {pf : PrenexForm} (hpm : pf.matrix.PosMod) (ρ : ℕ → ℤ) :
    (elimPrenex pf).eval ρ ↔ pf.eval ρ :=
  eval_elimPrefix_iff pf.quants hpm ρ

/-! ## Section 4: Quantitative Recurrence and Berman (1980) Small-Witness Bound -/

/-- Structural parameter invariant for a quantifier-free NNF formula `φ`:
- `PosMod`, `Canonical`, and all variables strictly below `V`;
- `1 ≤ U` and `2 ≤ B`;
- all linear parts (`a.term.coeffs`) come from a finite cover list `L` of length `≤ U`;
- all constants and variable coefficients have magnitude `≤ B`;
- all divisibility moduli divide some common positive multiple `D ≤ B`. -/
structure QFBoundSpec (φ : QFForm) (U B V : ℕ) : Prop where
  -- Positive divisibility moduli.
  posMod : φ.PosMod
  -- Canonical strictly-sorted nonzero coefficient lists.
  canonical : φ.Canonical
  -- All variable indices are strictly below `V`.
  allVars : φ.AllVars (· < V)
  -- At least one linear-form slot.
  uPos : 1 ≤ U
  -- Base magnitude bound is at least `2`.
  bGeTwo : 2 ≤ B
  -- Finite cover of all linear coefficient lists appearing in `φ`.
  linCover : ∃ L : List (List (ℕ × ℤ)), L.length ≤ U ∧ ∀ a ∈ φ.atoms, a.term.coeffs ∈ L
  -- Constant and coefficient magnitude bounds.
  coeffBound : ∀ a ∈ φ.atoms,
    a.term.const.natAbs ≤ B ∧ ∀ p ∈ a.term.coeffs, p.2.natAbs ≤ B
  -- Common positive multiple `D ≤ B` of all divisibility moduli.
  divCover : ∃ D : ℕ, 1 ≤ D ∧ D ≤ B ∧
    ∀ a ∈ φ.atoms, match a with
      | .ltZero _ => True
      | .dvd d _ => d ∣ D
      | .ndvd d _ => d ∣ D

/-- Helper: `scaleTermForVar` linear part depends only on `t.coeffs`. -/
private def scaleLinearPart (v M : ℕ) (cs : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  if coeffOfList cs v = 0 then cs
  else
    insertCoeff v (if 0 < coeffOfList cs v then 1 else -1)
      (scaleCoeffs ((M / (coeffOfList cs v).natAbs : ℕ) : ℤ) (dropVarList v cs))

/-- `scaleTermForVar` matches `scaleLinearPart` on `coeffs`. -/
private theorem coeffs_scaleTermForVar (v M : ℕ) (t : LinTerm) :
    (scaleTermForVar v M t).coeffs = scaleLinearPart v M t.coeffs := by
  by_cases hc : t.coeffOf v = 0
  · rw [scaleTermForVar_of_zero hc]
    have hc' : coeffOfList t.coeffs v = 0 := hc
    simp [scaleLinearPart, hc']
  · rw [scaleTermForVar_of_ne_zero hc]
    have hc' : coeffOfList t.coeffs v ≠ 0 := hc
    simp only [scaleLinearPart, LinTerm.coeffOf, hc', ↓reduceIte]
    rfl

/-- Every variable in `scaleTermForVar v M t` already occurred in `t` (or equals `v` when
`t.coeffOf v ≠ 0`, in which case `v` already occurred in `t`). -/
private theorem vars_scaleTermForVar {v M V : ℕ} {t : LinTerm}
    (hv : ∀ p ∈ t.coeffs, p.1 < V) : ∀ p ∈ (scaleTermForVar v M t).coeffs, p.1 < V := by
  by_cases hc : t.coeffOf v = 0
  · simpa [scaleTermForVar, hc] using hv
  · have hv_lt : v < V := by
      have hex : ∃ p ∈ t.coeffs, p.1 = v := by
        by_contra hnone
        push Not at hnone
        have hzero : ∀ cs : List (ℕ × ℤ), (∀ p ∈ cs, p.1 ≠ v) → coeffOfList cs v = 0 := by
          intro cs
          induction cs with
          | nil => intro _; rfl
          | cons q rest ih =>
            intro hne
            rcases q with ⟨w, b⟩
            have hwv : w ≠ v := hne (w, b) (List.mem_cons_self ..)
            have hrest : coeffOfList rest v = 0 :=
              ih (fun r hr => hne r (List.mem_cons_of_mem _ hr))
            simp [coeffOfList, hwv, hrest]
        exact hc (hzero t.coeffs hnone)
      obtain ⟨p, hp, rfl⟩ := hex
      exact hv p hp
    intro p hp
    simp only [scaleTermForVar, hc, ↓reduceIte] at hp
    rcases mem_insertCoeff_var hp with hpv | ⟨q, hq, heq⟩
    · rw [hpv]; exact hv_lt
    · rw [heq]
      simp only [scaleCoeffs] at hq
      split_ifs at hq
      · simp at hq
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
        exact hv r (List.mem_filter.mp hr).1

/-- Every atom of `φ.neg` is the negation of some atom of `φ`. -/
private theorem mem_atoms_neg : ∀ {φ : QFForm} {a : LinAtom}, a ∈ φ.neg.atoms →
    ∃ b ∈ φ.atoms, a = b.neg
  | .top, _, ha => by simp [QFForm.neg, QFForm.atoms] at ha
  | .bot, _, ha => by simp [QFForm.neg, QFForm.atoms] at ha
  | .atom b, a, ha => by
    simp only [QFForm.neg, QFForm.atoms, List.mem_singleton] at ha
    exact ⟨b, List.mem_singleton_self b, ha⟩
  | .and φ ψ, a, ha => by
    simp only [QFForm.neg, QFForm.atoms, List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨b, hb, rfl⟩ := mem_atoms_neg ha; exact ⟨b, List.mem_append_left _ hb, rfl⟩
    · obtain ⟨b, hb, rfl⟩ := mem_atoms_neg ha; exact ⟨b, List.mem_append_right _ hb, rfl⟩
  | .or φ ψ, a, ha => by
    simp only [QFForm.neg, QFForm.atoms, List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨b, hb, rfl⟩ := mem_atoms_neg ha; exact ⟨b, List.mem_append_left _ hb, rfl⟩
    · obtain ⟨b, hb, rfl⟩ := mem_atoms_neg ha; exact ⟨b, List.mem_append_right _ hb, rfl⟩

/-- `QFBoundSpec` under `QFForm.neg`: doubles `U`, bumps `B` by `1` (actually `B + 1`), preserves
`D` and `V`. -/
private theorem qfBoundSpec_neg {φ : QFForm} {U B V : ℕ} (h : QFBoundSpec φ U B V) :
    QFBoundSpec φ.neg (2 * U) (B + 1) V := by
  obtain ⟨L, hLlen, hLcov⟩ := h.linCover
  obtain ⟨D, hD1, hDB, hDcov⟩ := h.divCover
  refine ⟨QFForm.posMod_neg h.posMod, QFForm.canonical_neg h.canonical,
    QFForm.allVars_neg h.allVars, by have := h.uPos; omega, by have := h.bGeTwo; omega,
    ⟨L ++ L.map negCoeffs, by simp; omega, fun a ha => ?_⟩,
    fun a ha => ?_,
    ⟨D, hD1, by omega, fun a ha => ?_⟩⟩
  · obtain ⟨b, hb, rfl⟩ := mem_atoms_neg ha
    have hbL := hLcov b hb
    cases b with
    | ltZero t =>
      exact List.mem_append_right _ (List.mem_map.mpr ⟨t.coeffs, hbL, rfl⟩)
    | dvd d t => exact List.mem_append_left _ hbL
    | ndvd d t => exact List.mem_append_left _ hbL
  · obtain ⟨b, hb, rfl⟩ := mem_atoms_neg ha
    obtain ⟨hconst, hco⟩ := h.coeffBound b hb
    cases b with
    | ltZero t =>
      dsimp only [LinAtom.term] at hconst hco
      refine ⟨?_, ?_⟩
      · simp only [LinAtom.neg, LinAtom.term, LinTerm.addConst, LinTerm.neg]
        have h1 : (-t.const + -1).natAbs ≤ t.const.natAbs + 1 := by
          have := Int.natAbs_add_le (-t.const) (-1); simpa using this
        omega
      · intro p hp
        simp only [LinAtom.neg, LinAtom.term, LinTerm.addConst, LinTerm.neg, negCoeffs,
          List.mem_map] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        have := hco q hq; simp; omega
    | dvd d t =>
      dsimp only [LinAtom.term] at hconst hco
      simp only [LinAtom.neg, LinAtom.term]
      exact ⟨by omega, fun p hp => by have := hco p hp; omega⟩
    | ndvd d t =>
      dsimp only [LinAtom.term] at hconst hco
      simp only [LinAtom.neg, LinAtom.term]
      exact ⟨by omega, fun p hp => by have := hco p hp; omega⟩
  · obtain ⟨b, hb, rfl⟩ := mem_atoms_neg ha
    have hd := hDcov b hb
    cases b <;> exact hd

/-- Every variable in `(t.substVar v s).coeffs` comes from `t` or `s`. -/
private theorem vars_substVar {v V : ℕ} {t s : LinTerm}
    (ht : ∀ p ∈ t.coeffs, p.1 < V) (hs : ∀ p ∈ s.coeffs, p.1 < V) :
    ∀ p ∈ (t.substVar v s).coeffs, p.1 < V := by
  intro p hp
  obtain ⟨q, hq, heq⟩ := mem_normalizeCoeffs_var hp
  rw [heq]
  simp only [List.mem_append] at hq
  rcases hq with hq | hq
  · exact ht q (List.mem_filter.mp hq).1
  · simp only [LinTerm.scale, scaleCoeffs] at hq
    split_ifs at hq
    · simp at hq
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      exact hs r hr

/-- Every entry in `normalizeCoeffs (cs₁ ++ cs₂)` has magnitude `≤ C₁ + C₂` when `cs₁` and `cs₂`
are canonical with bounds `C₁` and `C₂`. -/
private theorem coeff_bound_add_canonical {cs₁ cs₂ : List (ℕ × ℤ)}
    (hcan₁ : CanonicalCoeffs cs₁) (hcan₂ : CanonicalCoeffs cs₂) {C₁ C₂ : ℕ}
    (hC₁ : ∀ p ∈ cs₁, p.2.natAbs ≤ C₁) (hC₂ : ∀ p ∈ cs₂, p.2.natAbs ≤ C₂) :
    ∀ p ∈ normalizeCoeffs (cs₁ ++ cs₂), p.2.natAbs ≤ C₁ + C₂ := by
  intro p hp
  rcases p with ⟨u, a⟩
  have hca : coeffOfList (normalizeCoeffs (cs₁ ++ cs₂)) u = a :=
    coeffOfList_of_mem_canonical (canonical_normalizeCoeffs _) hp
  rw [coeffOfList_normalizeCoeffs, coeffOfList_append] at hca
  rw [← hca]
  have h1 := coeffOfList_natAbs_le_of_canonical hcan₁ hC₁ u
  have h2 := coeffOfList_natAbs_le_of_canonical hcan₂ hC₂ u
  have hadd := Int.natAbs_add_le (coeffOfList cs₁ u) (coeffOfList cs₂ u)
  omega

/-- Magnitude bound on `lcmVarCoeffs v φ` under `QFBoundSpec φ U B V`: `lcmVarCoeffs v φ ≤ B ^ U`. -/
theorem lcmVarCoeffs_le_pow {φ : QFForm} {U B V : ℕ} (h : QFBoundSpec φ U B V) (v : ℕ) :
    lcmVarCoeffs v φ ≤ B ^ U := by
  obtain ⟨L, hLlen, hLcov⟩ := h.linCover
  have hcan := (QFForm.canonical_iff_forall_atoms φ).mp h.canonical
  have hdvd : lcmVarCoeffs v φ ∣ lcmList (L.map fun cs => (coeffOfList cs v).natAbs) := by
    apply lcmList_dvd_of_subset
    intro a ha _
    obtain ⟨at_, hat, rfl⟩ := List.mem_map.mp ha
    exact List.mem_map.mpr ⟨at_.term.coeffs, hLcov at_ hat, rfl⟩
  -- Restrict `L` to lists that actually appear in `φ` so every coefficient is `≤ B`.
  set L' := L.filter fun cs => decide (∃ a ∈ φ.atoms, a.term.coeffs = cs)
  have hL'_len : L'.length ≤ U := Nat.le_trans (List.length_filter_le _ _) hLlen
  have hdvd' : lcmVarCoeffs v φ ∣ lcmList (L'.map fun cs => (coeffOfList cs v).natAbs) := by
    apply lcmList_dvd_of_subset
    intro a ha _
    obtain ⟨at_, hat, rfl⟩ := List.mem_map.mp ha
    have hmem' : at_.term.coeffs ∈ L' :=
      List.mem_filter.mpr ⟨hLcov at_ hat, decide_eq_true ⟨at_, hat, rfl⟩⟩
    exact List.mem_map.mpr ⟨at_.term.coeffs, hmem', rfl⟩
  have hle_lcm : lcmVarCoeffs v φ ≤ lcmList (L'.map fun cs => (coeffOfList cs v).natAbs) :=
    Nat.le_of_dvd (lcmList_pos _) hdvd'
  have hbound : ∀ x ∈ L'.map (fun cs => (coeffOfList cs v).natAbs), x ≤ B := by
    intro x hx
    obtain ⟨cs, hcs, rfl⟩ := List.mem_map.mp hx
    obtain ⟨at_, hat, hEq⟩ := of_decide_eq_true (List.mem_filter.mp hcs).2
    rw [← hEq]
    exact coeffOfList_natAbs_le_of_canonical (hcan at_ hat) (h.coeffBound at_ hat).2 v
  have hpow := lcmList_le_pow (by have := h.bGeTwo; omega) hbound
  rw [List.length_map] at hpow
  exact Nat.le_trans hle_lcm (Nat.le_trans hpow (Nat.pow_le_pow_right (by have := h.bGeTwo; omega) hL'_len))

/-- **Single-Step Parameter Growth for `elimOneExists`:**
Under `QFBoundSpec φ U B V` with `v < V`, eliminating `∃ v` yields a formula satisfying
`QFBoundSpec (elimOneExists v φ) (3 * (U + 1) ^ 2) (3 * B ^ (U + 1)) V`. -/
theorem qfBoundSpec_elimOneExists {φ : QFForm} {U B V : ℕ} (h : QFBoundSpec φ U B V)
    {v : ℕ} (hvV : v < V) :
    QFBoundSpec (elimOneExists v φ) (3 * (U + 1) ^ 2) (3 * B ^ (U + 1)) V := by
  set M := lcmVarCoeffs v φ
  have hM1 : 1 ≤ M := lcmVarCoeffs_pos v φ
  have hMB : M ≤ B ^ U := lcmVarCoeffs_le_pow h v
  have hB2 : 2 ≤ B := h.bGeTwo
  have hU1 : 1 ≤ U := h.uPos
  set ψ := unitizeVar v φ
  obtain ⟨hpmψ, hcanψ⟩ := posMod_canonical_unitizeVar v h.posMod h.canonical
  obtain ⟨L, hLlen, hLcov⟩ := h.linCover
  obtain ⟨D, hD1, hDB, hDcov⟩ := h.divCover
  have hvars_φ := (QFForm.allVars_iff_forall_atoms (· < V) φ).mp h.allVars
  have hcan_φ := (QFForm.canonical_iff_forall_atoms φ).mp h.canonical
  -- Step 1: bounds on `ψ = unitizeVar v φ`.
  set Lψ : List (List (ℕ × ℤ)) := [(v, 1)] :: L.map (scaleLinearPart v M)
  have hLψ_len : Lψ.length ≤ U + 1 := by simp [Lψ]; omega
  have hψ_spec : ∀ a ∈ ψ.atoms,
      a.term.coeffs ∈ Lψ ∧
      (∀ p ∈ a.term.coeffs, p.1 < V) ∧
      a.term.const.natAbs ≤ M * B ∧
      (∀ p ∈ a.term.coeffs, p.2.natAbs ≤ M * B) ∧
      (match a with | .ltZero _ => True | .dvd d _ => d ∣ M * D | .ndvd d _ => d ∣ M * D) := by
    intro b hb
    simp only [ψ, unitizeVar, QFForm.atoms, List.mem_append, List.mem_singleton] at hb
    rcases hb with rfl | hb'
    · refine ⟨List.mem_cons_self .., ?_, by simp [LinAtom.term, LinTerm.var], ?_, dvd_mul_right M D⟩
      · intro p hp; simp [LinAtom.term, LinTerm.var] at hp; rw [hp]; exact hvV
      · intro p hp
        simp [LinAtom.term, LinTerm.var] at hp; rw [hp]
        exact Nat.mul_pos hM1 (by omega)
    · obtain ⟨a, ha, hba⟩ := QFForm.mem_atoms_bindAtoms hb'
      simp only [QFForm.atoms, List.mem_singleton] at hba
      subst hba
      obtain ⟨hconst, hco⟩ := h.coeffBound a ha
      have hterm_eq : (scaleAtomForVar v M a).term = scaleTermForVar v M a.term :=
        term_scaleAtomForVar v M a
      have hcov_b : (scaleAtomForVar v M a).term.coeffs ∈ Lψ := by
        rw [hterm_eq, coeffs_scaleTermForVar]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a.term.coeffs, hLcov a ha, rfl⟩)
      have hvars_b : ∀ p ∈ (scaleAtomForVar v M a).term.coeffs, p.1 < V := by
        rw [hterm_eq]
        exact vars_scaleTermForVar (hvars_φ a ha)
      have hconst_b : (scaleAtomForVar v M a).term.const.natAbs ≤ M * B := by
        rw [hterm_eq]
        by_cases hc : a.term.coeffOf v = 0
        · simp only [scaleTermForVar, hc, ↓reduceIte]
          exact Nat.le_trans hconst (Nat.le_mul_of_pos_left B hM1)
        · simp only [scaleTermForVar, hc, ↓reduceIte]
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul (Nat.div_le_self M _) hconst
      have hco_b : ∀ p ∈ (scaleAtomForVar v M a).term.coeffs, p.2.natAbs ≤ M * B := by
        rw [hterm_eq]
        by_cases hc : a.term.coeffOf v = 0
        · simp only [scaleTermForVar, hc, ↓reduceIte]
          intro p hp; exact Nat.le_trans (hco p hp) (Nat.le_mul_of_pos_left B hM1)
        · intro p hp
          simp only [scaleTermForVar, hc, ↓reduceIte] at hp
          rcases p with ⟨u, c⟩
          have hcan_t := canonical_scaleTermForVar v M (hcan_φ a ha)
          simp only [scaleTermForVar, hc, ↓reduceIte] at hcan_t
          have hcu := coeffOfList_of_mem_canonical hcan_t hp
          rw [coeffOfList_insertCoeff, coeffOfList_scaleCoeffs] at hcu
          by_cases huv : u = v
          · subst huv
            simp only [↓reduceIte, coeffOfList_dropVarList_same, mul_zero, add_zero] at hcu
            rw [← hcu]
            have hsgn : (if 0 < a.term.coeffOf u then (1 : ℤ) else -1).natAbs = 1 := by
              split_ifs <;> rfl
            rw [hsgn]
            exact Nat.mul_pos hM1 (by omega)
          · simp only [huv, ↓reduceIte, zero_add, coeffOfList_dropVarList_other huv] at hcu
            rw [← hcu, Int.natAbs_mul, Int.natAbs_natCast]
            have hcu_le := coeffOfList_natAbs_le_of_canonical (hcan_φ a ha) hco u
            exact Nat.mul_le_mul (Nat.div_le_self M _) hcu_le
      have hdiv_b : match scaleAtomForVar v M a with
          | .ltZero _ => True | .dvd d _ => d ∣ M * D | .ndvd d _ => d ∣ M * D := by
        have hda := hDcov a ha
        unfold scaleAtomForVar
        split_ifs with hc
        · cases a with
          | ltZero _ => trivial
          | dvd d _ => exact dvd_mul_of_dvd_right hda M
          | ndvd d _ => exact dvd_mul_of_dvd_right hda M
        · have hkM : M / (a.term.coeffOf v).natAbs ∣ M :=
            Nat.div_dvd_of_dvd (coeffOf_dvd_lcmVarCoeffs ha hc)
          cases a with
          | ltZero _ => trivial
          | dvd d _ => exact mul_dvd_mul hkM hda
          | ndvd d _ => exact mul_dvd_mul hkM hda
      exact ⟨hcov_b, hvars_b, hconst_b, hco_b, hdiv_b⟩
  -- Step 2: `Ldiv := lcmDivs ψ` divides `M * D`, hence `Ldiv ≤ M * B`.
  set Ldiv := lcmDivs ψ
  have hLdiv_dvd : Ldiv ∣ M * D := by
    apply lcmList_dvd
    intro d hd _
    obtain ⟨a, ha, hda⟩ := List.mem_map.mp hd
    have hspec := (hψ_spec a ha).2.2.2.2
    cases a with
    | ltZero _ => simp only at hda; rw [← hda]; exact one_dvd _
    | dvd d' _ => simp only at hda; rw [← hda]; exact hspec
    | ndvd d' _ => simp only at hda; rw [← hda]; exact hspec
  have hLdiv_le : Ldiv ≤ M * B :=
    Nat.le_trans (Nat.le_of_dvd (Nat.mul_pos hM1 hD1) hLdiv_dvd) (Nat.mul_le_mul_left M hDB)
  -- Step 3: linear-form cover after substituting `x' = j` or `x' = b + j`.
  set Ldrop : List (List (ℕ × ℤ)) := Lψ.map (dropVarList v)
  have hLdrop_len : Ldrop.length ≤ U + 1 := by simp [Ldrop]; exact hLψ_len
  set Lnext : List (List (ℕ × ℤ)) :=
    Ldrop ++
    (Ldrop.flatMap fun c₁ => Ldrop.map fun c₂ => normalizeCoeffs (c₁ ++ c₂)) ++
    (Ldrop.flatMap fun c₁ => Ldrop.map fun c₂ => normalizeCoeffs (c₁ ++ negCoeffs c₂))
  have hLnext_len : Lnext.length ≤ 3 * (U + 1) ^ 2 := by
    have hflat : ∀ f : List (ℕ × ℤ) → List (ℕ × ℤ) → List (ℕ × ℤ),
        (Ldrop.flatMap fun c₁ => Ldrop.map fun c₂ => f c₁ c₂).length = Ldrop.length * Ldrop.length := by
      intro f
      have hgen : ∀ xs : List (List (ℕ × ℤ)),
          (xs.flatMap fun c₁ => Ldrop.map fun c₂ => f c₁ c₂).length = xs.length * Ldrop.length := by
        intro xs
        induction xs with
        | nil => simp
        | cons x rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
          ring
      exact hgen Ldrop
    simp only [Lnext, List.length_append, hflat]
    nlinarith
  -- Step 4: verify every atom of `elimOneExists v φ` obeys the new bounds.
  have hcan_ψ := (QFForm.canonical_iff_forall_atoms ψ).mp hcanψ
  have hu_ψ := unitCoeff_unitizeVar v φ
  have hsubst_atom_spec : ∀ (a : LinAtom) (ha : a ∈ ψ.atoms) (s : LinTerm),
      (s.coeffs = [] ∨ s.coeffs ∈ Ldrop) →
      CanonicalCoeffs s.coeffs →
      (∀ p ∈ s.coeffs, p.1 < V) →
      s.const.natAbs ≤ M * B + Ldiv →
      (∀ p ∈ s.coeffs, p.2.natAbs ≤ M * B) →
      let b := substVarAtom v s a
      b.term.coeffs ∈ Lnext ∧
      CanonicalCoeffs b.term.coeffs ∧
      (∀ p ∈ b.term.coeffs, p.1 < V) ∧
      b.term.const.natAbs ≤ 3 * B ^ (U + 1) ∧
      (∀ p ∈ b.term.coeffs, p.2.natAbs ≤ 3 * B ^ (U + 1)) ∧
      (match b with | .ltZero _ => True | .dvd d _ => d ∣ M * D | .ndvd d _ => d ∣ M * D) := by
    intro a ha s hs_cov hs_can hs_vars hs_const hs_co
    obtain ⟨ha_cov, ha_vars, ha_const, ha_co, ha_div⟩ := hψ_spec a ha
    have hterm_b : (substVarAtom v s a).term = a.term.substVar v s := by cases a <;> rfl
    have hcoeff_a := hu_ψ a ha
    have hdrop_mem : dropVarList v a.term.coeffs ∈ Ldrop :=
      List.mem_map.mpr ⟨a.term.coeffs, ha_cov, rfl⟩
    have hdrop_can : CanonicalCoeffs (dropVarList v a.term.coeffs) :=
      canonical_dropVarList v (hcan_ψ a ha)
    have hdrop_co : ∀ p ∈ dropVarList v a.term.coeffs, p.2.natAbs ≤ M * B :=
      fun p hp => ha_co p (List.mem_filter.mp hp).1
    have hMB_le : M * B ≤ B ^ (U + 1) := by
      rw [Nat.pow_succ]; exact Nat.mul_le_mul_right B hMB
    have hcoeffs_mem : (a.term.substVar v s).coeffs ∈ Lnext := by
      simp only [LinTerm.substVar, LinTerm.add, LinTerm.dropVar, LinTerm.scale]
      rcases hcoeff_a with hneg | hzero | hpos
      · rw [hneg]
        have hsc : scaleCoeffs (-1) s.coeffs = negCoeffs s.coeffs := by
          simp only [scaleCoeffs, negCoeffs, show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte]
          apply List.map_congr_left; intro p _; simp
        rw [hsc]
        rcases hs_cov with hnil | hs_drop
        · rw [hnil, negCoeffs, List.map_nil, List.append_nil]
          have hnorm : normalizeCoeffs (dropVarList v a.term.coeffs) = dropVarList v a.term.coeffs := by
            suffices ∀ cs, CanonicalCoeffs cs → normalizeCoeffs cs = cs from this _ hdrop_can
            intro cs hcs
            induction cs with
            | nil => rfl
            | cons p rest ih =>
              rcases p with ⟨w, c⟩
              obtain ⟨hc, hgt, hrest⟩ := hcs
              change insertCoeff w c (normalizeCoeffs rest) = (w, c) :: rest
              rw [ih hrest]
              cases rest with
              | nil => simp [insertCoeff, hc]
              | cons q r =>
                have hlt : w < q.1 := hgt q (List.mem_cons_self ..)
                simp [insertCoeff, hlt, hc]
          rw [hnorm]
          exact List.mem_append_left _ (List.mem_append_left _ hdrop_mem)
        · exact List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨dropVarList v a.term.coeffs, hdrop_mem, List.mem_map.mpr ⟨s.coeffs, hs_drop, rfl⟩⟩)
      · rw [hzero]
        simp only [scaleCoeffs, ↓reduceIte, List.append_nil]
        have hnorm : normalizeCoeffs (dropVarList v a.term.coeffs) = dropVarList v a.term.coeffs := by
          suffices ∀ cs, CanonicalCoeffs cs → normalizeCoeffs cs = cs from this _ hdrop_can
          intro cs hcs
          induction cs with
          | nil => rfl
          | cons p rest ih =>
            rcases p with ⟨w, c⟩
            obtain ⟨hc, hgt, hrest⟩ := hcs
            change insertCoeff w c (normalizeCoeffs rest) = (w, c) :: rest
            rw [ih hrest]
            cases rest with
            | nil => simp [insertCoeff, hc]
            | cons q r =>
              have hlt : w < q.1 := hgt q (List.mem_cons_self ..)
              simp [insertCoeff, hlt, hc]
        rw [hnorm]
        exact List.mem_append_left _ (List.mem_append_left _ hdrop_mem)
      · rw [hpos]
        have hsc : scaleCoeffs 1 s.coeffs = s.coeffs := by
          simp only [scaleCoeffs, one_ne_zero, ↓reduceIte]
          induction s.coeffs with
          | nil => rfl
          | cons p rest _ => simp
        rw [hsc]
        rcases hs_cov with hnil | hs_drop
        · rw [hnil, List.append_nil]
          have hnorm : normalizeCoeffs (dropVarList v a.term.coeffs) = dropVarList v a.term.coeffs := by
            suffices ∀ cs, CanonicalCoeffs cs → normalizeCoeffs cs = cs from this _ hdrop_can
            intro cs hcs
            induction cs with
            | nil => rfl
            | cons p rest ih =>
              rcases p with ⟨w, c⟩
              obtain ⟨hc, hgt, hrest⟩ := hcs
              change insertCoeff w c (normalizeCoeffs rest) = (w, c) :: rest
              rw [ih hrest]
              cases rest with
              | nil => simp [insertCoeff, hc]
              | cons q r =>
                have hlt : w < q.1 := hgt q (List.mem_cons_self ..)
                simp [insertCoeff, hlt, hc]
          rw [hnorm]
          exact List.mem_append_left _ (List.mem_append_left _ hdrop_mem)
        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨dropVarList v a.term.coeffs, hdrop_mem, List.mem_map.mpr ⟨s.coeffs, hs_drop, rfl⟩⟩))
    have hconst_b : (a.term.substVar v s).const.natAbs ≤ 3 * B ^ (U + 1) := by
      simp only [LinTerm.substVar, LinTerm.add, LinTerm.dropVar, LinTerm.scale]
      have h1 := Int.natAbs_add_le a.term.const (a.term.coeffOf v * s.const)
      have hc1 : (a.term.coeffOf v).natAbs ≤ 1 := by
        rcases hcoeff_a with h1 | h1 | h1 <;> simp [h1]
      have h2 : (a.term.coeffOf v * s.const).natAbs ≤ s.const.natAbs := by
        rw [Int.natAbs_mul]
        exact Nat.le_trans (Nat.mul_le_mul_right _ hc1) (by simp)
      omega
    have hco_b : ∀ p ∈ (a.term.substVar v s).coeffs, p.2.natAbs ≤ 3 * B ^ (U + 1) := by
      intro p hp
      have hsc_can : CanonicalCoeffs (scaleCoeffs (a.term.coeffOf v) s.coeffs) :=
        canonical_scaleCoeffs _ hs_can
      have hsc_co : ∀ q ∈ scaleCoeffs (a.term.coeffOf v) s.coeffs, q.2.natAbs ≤ M * B := by
        intro q hq
        simp only [scaleCoeffs] at hq
        split_ifs at hq
        · simp at hq
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
          have hc1 : (a.term.coeffOf v).natAbs ≤ 1 := by
            rcases hcoeff_a with h1 | h1 | h1 <;> simp [h1]
          have hm : (a.term.coeffOf v * r.2).natAbs ≤ r.2.natAbs := by
            rw [Int.natAbs_mul]
            exact Nat.le_trans (Nat.mul_le_mul_right _ hc1) (by simp)
          exact Nat.le_trans hm (hs_co r hr)
      have h2 := coeff_bound_add_canonical hdrop_can hsc_can hdrop_co hsc_co p hp
      omega
    have hdiv_b : match substVarAtom v s a with
        | .ltZero _ => True | .dvd d _ => d ∣ M * D | .ndvd d _ => d ∣ M * D := by
      cases a <;> exact ha_div
    refine ⟨hterm_b ▸ hcoeffs_mem, hterm_b ▸ canonical_normalizeCoeffs _,
      hterm_b ▸ vars_substVar ha_vars hs_vars, hterm_b ▸ hconst_b, hterm_b ▸ hco_b, hdiv_b⟩
  -- Assemble the `QFBoundSpec` for `elimOneExists v φ`.
  have hatom_all : ∀ c ∈ (elimOneExists v φ).atoms,
      c.term.coeffs ∈ Lnext ∧
      CanonicalCoeffs c.term.coeffs ∧
      (∀ p ∈ c.term.coeffs, p.1 < V) ∧
      c.term.const.natAbs ≤ 3 * B ^ (U + 1) ∧
      (∀ p ∈ c.term.coeffs, p.2.natAbs ≤ 3 * B ^ (U + 1)) ∧
      (match c with | .ltZero _ => True | .dvd d _ => d ∣ M * D | .ndvd d _ => d ∣ M * D) := by
    intro c hc
    dsimp only [elimOneExists] at hc
    rcases mem_atoms_simpOr hc with hinf | hbnd
    · obtain ⟨f, hf, hcf⟩ := mem_atoms_disjList hinf
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
      have hk_lt : k < Ldiv := List.mem_range.mp hk
      have hcf' := mem_atoms_simpQF hcf
      obtain ⟨a, ha_minf, hca⟩ := QFForm.mem_atoms_bindAtoms hcf'
      simp only [QFForm.atoms, List.mem_singleton] at hca
      subst hca
      obtain ⟨a₀, ha₀, ha_from⟩ := QFForm.mem_atoms_bindAtoms ha_minf
      have ha_mem : a ∈ ψ.atoms := by
        cases a₀ with
        | ltZero t =>
          simp only [minusInfAtom] at ha_from
          split_ifs at ha_from <;> simp [QFForm.atoms] at ha_from
          subst ha_from; exact ha₀
        | dvd d t =>
          simp only [minusInfAtom, QFForm.atoms, List.mem_singleton] at ha_from
          subst ha_from; exact ha₀
        | ndvd d t =>
          simp only [minusInfAtom, QFForm.atoms, List.mem_singleton] at ha_from
          subst ha_from; exact ha₀
      exact hsubst_atom_spec a ha_mem (LinTerm.ofConst ((k + 1 : ℕ) : ℤ))
        (Or.inl rfl) trivial (fun _ hp => by simp [LinTerm.ofConst] at hp)
        (by simp [LinTerm.ofConst]; omega) (fun _ hp => by simp [LinTerm.ofConst] at hp)
    · obtain ⟨f, hf, hcf⟩ := mem_atoms_disjList hbnd
      obtain ⟨b, hb, hf'⟩ := List.mem_flatMap.mp hf
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf'
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
      have hk_lt : k < Ldiv := List.mem_range.mp hk
      have hcf' := mem_atoms_simpQF hcf
      obtain ⟨a, ha, hca⟩ := QFForm.mem_atoms_bindAtoms hcf'
      simp only [QFForm.atoms, List.mem_singleton] at hca
      subst hca
      -- Extract `b = t.dropVar v` from some `ltZero t ∈ ψ.atoms`.
      obtain ⟨a₀, ha₀, hfa₀⟩ := List.mem_filterMap.mp hb
      have hb_props : b.coeffs ∈ Ldrop ∧ CanonicalCoeffs b.coeffs ∧
          (∀ p ∈ b.coeffs, p.1 < V) ∧ b.const.natAbs ≤ M * B ∧
          (∀ p ∈ b.coeffs, p.2.natAbs ≤ M * B) := by
        cases a₀ with
        | ltZero t =>
          simp only at hfa₀
          split_ifs at hfa₀
          · injection hfa₀ with hbeq
            rw [← hbeq]
            obtain ⟨hcov₀, hvars₀, hconst₀, hco₀, _⟩ := hψ_spec (.ltZero t) ha₀
            exact ⟨List.mem_map.mpr ⟨t.coeffs, hcov₀, rfl⟩,
              canonical_dropVarList v (hcan_ψ (.ltZero t) ha₀),
              fun p hp => hvars₀ p (List.mem_filter.mp hp).1,
              hconst₀,
              fun p hp => hco₀ p (List.mem_filter.mp hp).1⟩
        | dvd _ _ => simp at hfa₀
        | ndvd _ _ => simp at hfa₀
      obtain ⟨hb_cov, hb_can, hb_vars, hb_const, hb_co⟩ := hb_props
      have hs_const : (b.addConst ((k + 1 : ℕ) : ℤ)).const.natAbs ≤ M * B + Ldiv := by
        simp only [LinTerm.addConst]
        have h1 := Int.natAbs_add_le b.const ((k + 1 : ℕ) : ℤ)
        simp only [Int.natAbs_natCast] at h1
        omega
      exact hsubst_atom_spec a ha (b.addConst ((k + 1 : ℕ) : ℤ))
        (Or.inr hb_cov) hb_can hb_vars hs_const hb_co
  have hMD_le : M * D ≤ 3 * B ^ (U + 1) := by
    have h1 : M * D ≤ M * B := Nat.mul_le_mul_left M hDB
    have h2 : M * B ≤ B ^ (U + 1) := by rw [Nat.pow_succ]; exact Nat.mul_le_mul_right B hMB
    omega
  refine ⟨posMod_elimOneExists v h.posMod,
    (QFForm.canonical_iff_forall_atoms _).mpr (fun c hc => (hatom_all c hc).2.1),
    (QFForm.allVars_iff_forall_atoms _ _).mpr (fun c hc => (hatom_all c hc).2.2.1),
    by nlinarith,
    by have : 1 ≤ B ^ (U + 1) := Nat.one_le_pow _ _ (by omega); omega,
    ⟨Lnext, hLnext_len, fun c hc => (hatom_all c hc).1⟩,
    fun c hc => ⟨(hatom_all c hc).2.2.2.1, (hatom_all c hc).2.2.2.2.1⟩,
    ⟨M * D, Nat.mul_pos hM1 hD1, hMD_le, fun c hc => (hatom_all c hc).2.2.2.2.2⟩⟩

/-- Weakening `QFBoundSpec` to larger `U' ≥ U` and `B' ≥ B`. -/
theorem qfBoundSpec_mono {φ : QFForm} {U B U' B' V : ℕ} (h : QFBoundSpec φ U B V)
    (hU : U ≤ U') (hB : B ≤ B') : QFBoundSpec φ U' B' V := by
  obtain ⟨L, hLlen, hLcov⟩ := h.linCover
  obtain ⟨D, hD1, hDB, hDcov⟩ := h.divCover
  exact ⟨h.posMod, h.canonical, h.allVars, Nat.le_trans h.uPos hU, Nat.le_trans h.bGeTwo hB,
    ⟨L, Nat.le_trans hLlen hU, hLcov⟩,
    fun a ha => ⟨Nat.le_trans (h.coeffBound a ha).1 hB,
      fun p hp => Nat.le_trans ((h.coeffBound a ha).2 p hp) hB⟩,
    ⟨D, hD1, Nat.le_trans hDB hB, hDcov⟩⟩

/-- **Unified Single-Step Parameter Growth for ANY Quantifier (`∃` or `∀`):**
Under `QFBoundSpec φ U B V` with `q.var < V`, `elimOneQuant q φ` satisfies
`QFBoundSpec (elimOneQuant q φ) (64 * U ^ 2) (B ^ (4 * U + 4)) V`. -/
theorem qfBoundSpec_elimOneQuant {φ : QFForm} {U B V : ℕ} (h : QFBoundSpec φ U B V)
    {q : Quant} (hqV : q.var < V) :
    QFBoundSpec (elimOneQuant q φ) (64 * U ^ 2) (B ^ (4 * U + 4)) V := by
  have hU1 : 1 ≤ U := h.uPos
  have hB2 : 2 ≤ B := h.bGeTwo
  cases q with
  | ex v =>
    have hex := qfBoundSpec_elimOneExists h hqV
    have hU_le : 3 * (U + 1) ^ 2 ≤ 64 * U ^ 2 := by nlinarith
    have hB_le : 3 * B ^ (U + 1) ≤ B ^ (4 * U + 4) := by
      have h3 : 3 ≤ B ^ 2 := by nlinarith
      have hpow : B ^ (U + 1) ≤ B ^ (4 * U + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      calc 3 * B ^ (U + 1) ≤ B ^ 2 * B ^ (4 * U + 2) := Nat.mul_le_mul h3 hpow
        _ = B ^ (4 * U + 4) := by rw [← Nat.pow_add]; ring_nf
    exact qfBoundSpec_mono hex hU_le hB_le
  | all v =>
    have hneg1 := qfBoundSpec_neg h
    have hex := qfBoundSpec_elimOneExists hneg1 hqV
    have hneg2 := qfBoundSpec_neg hex
    have hU_le : 2 * (3 * (2 * U + 1) ^ 2) ≤ 64 * U ^ 2 := by nlinarith
    have hB1_le : B + 1 ≤ B ^ 2 := by nlinarith
    have hpow : (B + 1) ^ (2 * U + 1) ≤ B ^ (4 * U + 2) := by
      calc (B + 1) ^ (2 * U + 1) ≤ (B ^ 2) ^ (2 * U + 1) := Nat.pow_le_pow_left hB1_le _
        _ = B ^ (2 * (2 * U + 1)) := by rw [← Nat.pow_mul]
        _ = B ^ (4 * U + 2) := by ring_nf
    have hB_le : 3 * (B + 1) ^ (2 * U + 1) + 1 ≤ B ^ (4 * U + 4) := by
      have h4B : 4 ≤ B ^ 2 := by nlinarith
      have hpos : 1 ≤ (B + 1) ^ (2 * U + 1) := Nat.one_le_pow _ _ (by omega)
      calc 3 * (B + 1) ^ (2 * U + 1) + 1
          ≤ 4 * (B + 1) ^ (2 * U + 1) := by omega
        _ ≤ B ^ 2 * B ^ (4 * U + 2) := Nat.mul_le_mul h4B hpow
        _ = B ^ (4 * U + 4) := by rw [← Nat.pow_add]; ring_nf
    exact qfBoundSpec_mono hneg2 hU_le hB_le

/-- Recurrence for linear-form cover size after `k` quantifier eliminations:
`U_{k+1} = 64 * U_k^2`. -/
def recU (U₀ : ℕ) : ℕ → ℕ
  | 0 => U₀
  | k + 1 => 64 * (recU U₀ k) ^ 2

/-- Recurrence for coefficient/constant/modulus magnitude bound after `k` quantifier eliminations:
`B_{k+1} = B_k^{4 * U_k + 4}`. -/
def recB (U₀ B₀ : ℕ) : ℕ → ℕ
  | 0 => B₀
  | k + 1 => (recB U₀ B₀ k) ^ (4 * recU U₀ k + 4)

/-- Exact closed form for `recU`: `64 * recU U₀ k = (64 * U₀) ^ (2 ^ k)`. -/
theorem recU_closed_form (U₀ : ℕ) : ∀ k : ℕ, 64 * recU U₀ k = (64 * U₀) ^ (2 ^ k)
  | 0 => by simp [recU]
  | k + 1 => by
    have ih := recU_closed_form U₀ k
    simp only [recU]
    calc 64 * (64 * recU U₀ k ^ 2)
        = (64 * recU U₀ k) ^ 2 := by ring
      _ = ((64 * U₀) ^ (2 ^ k)) ^ 2 := by rw [ih]
      _ = (64 * U₀) ^ (2 ^ k * 2) := by rw [← Nat.pow_mul]
      _ = (64 * U₀) ^ (2 ^ (k + 1)) := by rw [Nat.pow_succ]

/-- `recU` stays positive when `1 ≤ U₀`. -/
theorem recU_pos {U₀ : ℕ} (hU : 1 ≤ U₀) : ∀ k : ℕ, 1 ≤ recU U₀ k
  | 0 => hU
  | k + 1 => by
    have ih := recU_pos hU k
    simp only [recU]; nlinarith

/-- `recB` stays `≥ 2` when `2 ≤ B₀`. -/
theorem recB_ge_two {U₀ B₀ : ℕ} (hB : 2 ≤ B₀) : ∀ k : ℕ, 2 ≤ recB U₀ B₀ k
  | 0 => hB
  | k + 1 => by
    have ih := recB_ge_two (U₀ := U₀) hB k
    simp only [recB]
    exact Nat.le_trans ih (Nat.le_self_pow (by omega) _)

/-- `recB` is monotone in the elimination step `k`. -/
theorem recB_mono {U₀ B₀ : ℕ} {j k : ℕ} (hjk : j ≤ k) :
    recB U₀ B₀ j ≤ recB U₀ B₀ k := by
  induction hjk with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    exact Nat.le_trans ih (Nat.le_self_pow (by omega) (recB U₀ B₀ m))

/-- Closed-form doubly-exponential exponent bound for `recB`:
`recB U₀ B₀ k ≤ B₀ ^ ((64 * U₀) ^ (2 ^ k - 1))`. -/
theorem recB_le_closed_form {U₀ B₀ : ℕ} (hU : 1 ≤ U₀) (hB : 2 ≤ B₀) :
    ∀ k : ℕ, recB U₀ B₀ k ≤ B₀ ^ ((64 * U₀) ^ (2 ^ k - 1))
  | 0 => by simp [recB]
  | k + 1 => by
    have ih := recB_le_closed_form hU hB k
    have hUk : 1 ≤ recU U₀ k := recU_pos hU k
    have hexp : 4 * recU U₀ k + 4 ≤ (64 * U₀) ^ (2 ^ k) := by
      rw [← recU_closed_form U₀ k]; omega
    have hpow1 : recB U₀ B₀ (k + 1) ≤ (B₀ ^ ((64 * U₀) ^ (2 ^ k - 1))) ^ (4 * recU U₀ k + 4) :=
      Nat.pow_le_pow_left ih _
    have hpow2 : (B₀ ^ ((64 * U₀) ^ (2 ^ k - 1))) ^ (4 * recU U₀ k + 4) ≤
        (B₀ ^ ((64 * U₀) ^ (2 ^ k - 1))) ^ ((64 * U₀) ^ (2 ^ k)) :=
      Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hexp
    have hadd : 2 ^ k - 1 + 2 ^ k = 2 ^ (k + 1) - 1 := by
      have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega
    calc recB U₀ B₀ (k + 1)
        ≤ (B₀ ^ ((64 * U₀) ^ (2 ^ k - 1))) ^ ((64 * U₀) ^ (2 ^ k)) := Nat.le_trans hpow1 hpow2
      _ = B₀ ^ ((64 * U₀) ^ (2 ^ k - 1) * (64 * U₀) ^ (2 ^ k)) := by rw [← Nat.pow_mul]
      _ = B₀ ^ ((64 * U₀) ^ (2 ^ k - 1 + 2 ^ k)) := by rw [← Nat.pow_add]
      _ = B₀ ^ ((64 * U₀) ^ (2 ^ (k + 1) - 1)) := by rw [hadd]

/-- Single-step small-witness bound for ANY quantifier (`∃` or `∀`) under `QFBoundSpec φ U B V`:
whenever all variables `< V` satisfy `|ρ u| ≤ R`, any witness or counterexample lies within
`|x| ≤ B ^ (4 * U + 4) * (V * R + 1)`. -/
theorem cooper_small_witness_one_step {φ : QFForm} {U B V R : ℕ} (h : QFBoundSpec φ U B V)
    {q : Quant} (hqV : q.var < V) {ρ : ℕ → ℤ} (hρ : ∀ u < V, (ρ u).natAbs ≤ R) :
    match q with
    | .ex v =>
      (∃ x : ℤ, φ.eval (updateEnv ρ v x)) ↔
        ∃ x : ℤ, x.natAbs ≤ B ^ (4 * U + 4) * (V * R + 1) ∧ φ.eval (updateEnv ρ v x)
    | .all v =>
      (∀ x : ℤ, φ.eval (updateEnv ρ v x)) ↔
        ∀ x : ℤ, x.natAbs ≤ B ^ (4 * U + 4) * (V * R + 1) → φ.eval (updateEnv ρ v x) := by
  -- Helper for an existential quantifier under `QFBoundSpec χ U' B' V`.
  have hex_bound : ∀ {χ : QFForm} {U' B' : ℕ} (_hχ : QFBoundSpec χ U' B' V) (v : ℕ),
      v < V →
      ((∃ x : ℤ, χ.eval (updateEnv ρ v x)) ↔
        ∃ x : ℤ, x.natAbs ≤ 4 * B' ^ (U' + 1) * (V * R + 1) ∧ χ.eval (updateEnv ρ v x)) := by
    intro χ U' B' hχ v hvV
    set M := lcmVarCoeffs v χ
    have hM1 : 1 ≤ M := lcmVarCoeffs_pos v χ
    have hMB : M ≤ B' ^ U' := lcmVarCoeffs_le_pow hχ v
    set ψ := unitizeVar v χ
    obtain ⟨hpmψ, hcanψ⟩ := posMod_canonical_unitizeVar v hχ.posMod hχ.canonical
    have huψ := unitCoeff_unitizeVar v χ
    obtain ⟨D, hD1, hDB, hDcov⟩ := hχ.divCover
    have hcan_χ := (QFForm.canonical_iff_forall_atoms χ).mp hχ.canonical
    have hvars_χ := (QFForm.allVars_iff_forall_atoms (· < V) χ).mp hχ.allVars
    -- Bound every remainder `(a.term.dropVar v).eval ρ` in `ψ` by `M * B' * (V * R + 1)`.
    set Rψ := M * B' * (V * R + 1)
    have hRψ : ∀ a ∈ ψ.atoms, ((a.term.dropVar v).eval ρ).natAbs ≤ Rψ := by
      intro b hb
      simp only [ψ, unitizeVar, QFForm.atoms, List.mem_append, List.mem_singleton] at hb
      rcases hb with rfl | hb'
      · simp [LinAtom.term, LinTerm.dropVar, LinTerm.var, dropVarList, LinTerm.eval, evalCoeffs]
      · obtain ⟨a, ha, hba⟩ := QFForm.mem_atoms_bindAtoms hb'
        simp only [QFForm.atoms, List.mem_singleton] at hba
        subst hba
        obtain ⟨hconst, hco⟩ := hχ.coeffBound a ha
        rw [term_scaleAtomForVar]
        have hdrop_can : CanonicalCoeffs ((scaleTermForVar v M a.term).dropVar v).coeffs :=
          canonical_dropVarList v (canonical_scaleTermForVar v M (hcan_χ a ha))
        have hdrop_vars : ∀ p ∈ ((scaleTermForVar v M a.term).dropVar v).coeffs, p.1 < V :=
          fun p hp => vars_scaleTermForVar (hvars_χ a ha) p (List.mem_filter.mp hp).1
        have hdrop_len : ((scaleTermForVar v M a.term).dropVar v).coeffs.length ≤ V :=
          canonical_length_le hdrop_can hdrop_vars
        have hdrop_const : ((scaleTermForVar v M a.term).dropVar v).const.natAbs ≤ M * B' := by
          by_cases hc : a.term.coeffOf v = 0
          · simp only [LinTerm.dropVar, scaleTermForVar, hc, ↓reduceIte]
            exact Nat.le_trans hconst (Nat.le_mul_of_pos_left B' hM1)
          · simp only [LinTerm.dropVar, scaleTermForVar, hc, ↓reduceIte]
            rw [Int.natAbs_mul, Int.natAbs_natCast]
            exact Nat.mul_le_mul (Nat.div_le_self M _) hconst
        have hdrop_co : ∀ p ∈ ((scaleTermForVar v M a.term).dropVar v).coeffs,
            p.2.natAbs ≤ M * B' := by
          intro p hp
          have hmem_s : p ∈ (scaleTermForVar v M a.term).coeffs := (List.mem_filter.mp hp).1
          have hne_v : p.1 ≠ v := by
            have := (List.mem_filter.mp hp).2; exact bne_iff_ne.mp this
          by_cases hc : a.term.coeffOf v = 0
          · simp only [scaleTermForVar, hc, ↓reduceIte] at hmem_s
            exact Nat.le_trans (hco p hmem_s) (Nat.le_mul_of_pos_left B' hM1)
          · rcases p with ⟨u, c⟩
            have hcan_t := canonical_scaleTermForVar v M (hcan_χ a ha)
            have hcu := coeffOfList_of_mem_canonical hcan_t hmem_s
            simp only [scaleTermForVar, hc, ↓reduceIte] at hcu
            dsimp only at hne_v
            simp only [coeffOfList_insertCoeff, coeffOfList_scaleCoeffs, hne_v, ↓reduceIte,
              zero_add, coeffOfList_dropVarList_other hne_v] at hcu
            rw [← hcu, Int.natAbs_mul, Int.natAbs_natCast]
            exact Nat.mul_le_mul (Nat.div_le_self M _)
              (coeffOfList_natAbs_le_of_canonical (hcan_χ a ha) hco u)
        have hev := LinTerm.eval_natAbs_le ((scaleTermForVar v M a.term).dropVar v) ρ
          hdrop_const hdrop_co hdrop_len (fun p hp => hρ p.1 (hdrop_vars p hp))
        calc (((scaleTermForVar v M a.term).dropVar v).eval ρ).natAbs
            ≤ M * B' + V * (M * B') * R := hev
          _ = M * B' * (V * R + 1) := by ring
    -- Bound `lcmDivs ψ ≤ M * B'`.
    have hLdiv_le : lcmDivs ψ ≤ M * B' := by
      have hdvd : lcmDivs ψ ∣ M * D := by
        apply lcmList_dvd
        intro d hd _
        obtain ⟨b, hb, hdb⟩ := List.mem_map.mp hd
        simp only [ψ, unitizeVar, QFForm.atoms, List.mem_append, List.mem_singleton] at hb
        rcases hb with rfl | hb'
        · simp only at hdb; rw [← hdb]; exact dvd_mul_right M D
        · obtain ⟨a, ha, hba⟩ := QFForm.mem_atoms_bindAtoms hb'
          simp only [QFForm.atoms, List.mem_singleton] at hba
          subst hba
          have hda := hDcov a ha
          unfold scaleAtomForVar at hdb
          split_ifs at hdb with hc
          · cases a with
            | ltZero _ => simp only at hdb; rw [← hdb]; exact one_dvd _
            | dvd d' _ => simp only at hdb; rw [← hdb]; exact dvd_mul_of_dvd_right hda M
            | ndvd d' _ => simp only at hdb; rw [← hdb]; exact dvd_mul_of_dvd_right hda M
          · have hkM : M / (a.term.coeffOf v).natAbs ∣ M :=
              Nat.div_dvd_of_dvd (coeffOf_dvd_lcmVarCoeffs ha hc)
            cases a with
            | ltZero _ => simp only at hdb; rw [← hdb]; exact one_dvd _
            | dvd d' _ => simp only at hdb; rw [← hdb]; exact mul_dvd_mul hkM hda
            | ndvd d' _ => simp only at hdb; rw [← hdb]; exact mul_dvd_mul hkM hda
      exact Nat.le_trans (Nat.le_of_dvd (Nat.mul_pos hM1 hD1) hdvd) (Nat.mul_le_mul_left M hDB)
    -- Transfer bounded witness from `ψ` (`x' = M * x`) back to `χ` (`|x| ≤ |x'|`).
    constructor
    · intro hex
      obtain ⟨x', hx'_abs, hx'_ev⟩ :=
        (cooper_unit_small_witness hpmψ huψ hRψ).mp ((eval_unitizeVar_iff v χ ρ).mp hex)
      obtain ⟨hdvd_x', hscale_x'⟩ := hx'_ev
      simp only [QFForm.eval, LinAtom.eval, LinTerm.eval_var, updateEnv_same] at hdvd_x'
      rcases hdvd_x' with ⟨x, rfl⟩
      have hx_le_x' : x.natAbs ≤ ((M : ℤ) * x).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.le_mul_of_pos_left x.natAbs hM1
      have hscale : (scaleForVar v M χ).eval (updateEnv ρ v ((M : ℤ) * x)) ↔
          χ.eval (updateEnv ρ v x) :=
        (QFForm.eval_bindAtoms_iff fun a ha =>
          (eval_scaleAtomForVar hM1 (fun hc => coeffOf_dvd_lcmVarCoeffs ha hc) ρ x).symm).symm
      have hMB_pow : M * B' ≤ B' ^ (U' + 1) := by
        rw [Nat.pow_succ]; exact Nat.mul_le_mul_right B' hMB
      have hMB1 : 1 ≤ M * B' := Nat.mul_pos hM1 (by have := hχ.bGeTwo; omega)
      have hrad : Rψ + 2 * lcmDivs ψ + 1 ≤ 4 * B' ^ (U' + 1) * (V * R + 1) := by
        have h1 : Rψ + 2 * lcmDivs ψ + 1 ≤ M * B' * (V * R + 1) + 2 * (M * B') + M * B' := by omega
        have h2 : M * B' * (V * R + 1) + 2 * (M * B') + M * B' ≤ 4 * (M * B') * (V * R + 1) := by
          have h3 : 3 * (M * B') ≤ 3 * (M * B') * (V * R + 1) :=
            Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          have h4 : 4 * (M * B') * (V * R + 1) =
              M * B' * (V * R + 1) + 3 * (M * B') * (V * R + 1) := by ring
          omega
        have h3 : 4 * (M * B') * (V * R + 1) ≤ 4 * B' ^ (U' + 1) * (V * R + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hMB_pow)
        omega
      exact ⟨x, Nat.le_trans hx_le_x' (Nat.le_trans hx'_abs hrad), hscale.mp hscale_x'⟩
    · rintro ⟨x, _, hx⟩; exact ⟨x, hx⟩
  have hB2 : 2 ≤ B := h.bGeTwo
  have hU1 : 1 ≤ U := h.uPos
  cases q with
  | ex v =>
    have h4 : 4 * B ^ (U + 1) ≤ B ^ (4 * U + 4) := by
      have h4B : 4 ≤ B ^ 2 := by nlinarith
      have hpow : B ^ (U + 1) ≤ B ^ (4 * U + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      calc 4 * B ^ (U + 1) ≤ B ^ 2 * B ^ (4 * U + 2) := Nat.mul_le_mul h4B hpow
        _ = B ^ (4 * U + 4) := by rw [← Nat.pow_add]; ring_nf
    constructor
    · intro hex
      obtain ⟨x, hxabs, hxev⟩ := (hex_bound h v hqV).mp hex
      exact ⟨x, Nat.le_trans hxabs (Nat.mul_le_mul_right _ h4), hxev⟩
    · rintro ⟨x, _, hx⟩; exact ⟨x, hx⟩
  | all v =>
    have hneg := qfBoundSpec_neg h
    have hB1_le : B + 1 ≤ B ^ 2 := by nlinarith
    have h4 : 4 * (B + 1) ^ (2 * U + 1) ≤ B ^ (4 * U + 4) := by
      have h4B : 4 ≤ B ^ 2 := by nlinarith
      have hpow : (B + 1) ^ (2 * U + 1) ≤ B ^ (4 * U + 2) := by
        calc (B + 1) ^ (2 * U + 1) ≤ (B ^ 2) ^ (2 * U + 1) := Nat.pow_le_pow_left hB1_le _
          _ = B ^ (2 * (2 * U + 1)) := by rw [← Nat.pow_mul]
          _ = B ^ (4 * U + 2) := by ring_nf
      calc 4 * (B + 1) ^ (2 * U + 1) ≤ B ^ 2 * B ^ (4 * U + 2) := Nat.mul_le_mul h4B hpow
        _ = B ^ (4 * U + 4) := by rw [← Nat.pow_add]; ring_nf
    constructor
    · intro hall x _; exact hall x
    · intro hbd
      by_contra hnot
      push Not at hnot
      have hex_neg : ∃ x : ℤ, φ.neg.eval (updateEnv ρ v x) := by
        obtain ⟨x, hx⟩ := hnot; exact ⟨x, by simpa using hx⟩
      obtain ⟨x, hxabs, hxev⟩ := (hex_bound hneg v hqV).mp hex_neg
      have hle : x.natAbs ≤ B ^ (4 * U + 4) * (V * R + 1) :=
        Nat.le_trans hxabs (Nat.mul_le_mul_right _ h4)
      exact (QFForm.eval_neg φ _).mp hxev (hbd x hle)

/-- `elimPrefix` satisfies the `(recU, recB)` recurrence. -/
theorem qfBoundSpec_elimPrefix :
    ∀ (qs : List Quant) {φ : QFForm} {U₀ B₀ V : ℕ},
      QFBoundSpec φ U₀ B₀ V → (∀ q ∈ qs, q.var < V) →
      QFBoundSpec (elimPrefix qs φ) (recU U₀ qs.length) (recB U₀ B₀ qs.length) V
  | [], φ, U₀, B₀, V, h, _ => by
    obtain ⟨L, hLlen, hLcov⟩ := h.linCover
    obtain ⟨D, hD1, hDB, hDcov⟩ := h.divCover
    refine ⟨posMod_elimPrefix [] h.posMod,
      (QFForm.canonical_iff_forall_atoms _).mpr
        (fun a ha => (QFForm.canonical_iff_forall_atoms φ).mp h.canonical a (mem_atoms_simpQF ha)),
      (QFForm.allVars_iff_forall_atoms _ _).mpr
        (fun a ha => (QFForm.allVars_iff_forall_atoms _ φ).mp h.allVars a (mem_atoms_simpQF ha)),
      h.uPos, h.bGeTwo,
      ⟨L, hLlen, fun a ha => hLcov a (mem_atoms_simpQF ha)⟩,
      fun a ha => h.coeffBound a (mem_atoms_simpQF ha),
      ⟨D, hD1, hDB, fun a ha => hDcov a (mem_atoms_simpQF ha)⟩⟩
  | q :: qs, φ, U₀, B₀, V, h, hqV => by
    have ih := qfBoundSpec_elimPrefix qs h (fun q' hq' => hqV q' (List.mem_cons_of_mem _ hq'))
    have hq0 : q.var < V := hqV q (List.mem_cons_self ..)
    exact qfBoundSpec_elimOneQuant ih hq0

/-- Per-quantifier bit-bounded semantics: quantifier `(q, w)` ranges over signed integers `x`
with `x.natAbs < 2 ^ w` (exact range of a sign bit plus `w` magnitude bits). -/
def evalPrefixBitBounded : List (Quant × ℕ) → ((ℕ → ℤ) → Prop) → (ℕ → ℤ) → Prop
  | [], P, ρ => P ρ
  | (.ex v, w) :: qs, P, ρ =>
    ∃ x : ℤ, x.natAbs < 2 ^ w ∧ evalPrefixBitBounded qs P (updateEnv ρ v x)
  | (.all v, w) :: qs, P, ρ =>
    ∀ x : ℤ, x.natAbs < 2 ^ w → evalPrefixBitBounded qs P (updateEnv ρ v x)

/-- Uniform step bit-width `stepBitWidth q U₀ B₀ V` for a `q`-quantifier prenex sentence. -/
def stepBitWidth (q U₀ B₀ V : ℕ) : ℕ :=
  Nat.log2 ((V + 1) * recB U₀ B₀ q) + 2

/-- Assign increasing bit-widths `w_j = (offset + j) * stepW` to a quantifier prefix. -/
def mkWidthSchedule (stepW : ℕ) : ℕ → List Quant → List (Quant × ℕ)
  | _, [] => []
  | idx, q :: qs => (q, (idx + 1) * stepW) :: mkWidthSchedule stepW (idx + 1) qs

/-- **Berman (1980) / Ferrante–Rackoff (1975) Small-Witness Bounded-Quantifier Theorem:**
For any prenex formula `pf = ⟨qs, m⟩` whose matrix satisfies `QFBoundSpec m U₀ B₀ V` with all
quantified variables `< V`, and any outer environment `ρ` with `|ρ u| < 2 ^ (idx * stepW)` for all
`u < V` (where `stepW = stepBitWidth (idx + qs.length) U₀ B₀ V`), unbounded quantification over `ℤ`
is equivalent to bit-bounded quantification with schedule `mkWidthSchedule stepW idx qs`. -/
theorem berman80_small_witness_equiv_aux (U₀ B₀ V stepW : ℕ) :
    ∀ (qs : List Quant) (m : QFForm) (idx : ℕ) (ρ : ℕ → ℤ),
      QFBoundSpec m U₀ B₀ V →
      (∀ q ∈ qs, q.var < V) →
      (V + 1) * recB U₀ B₀ qs.length < 2 ^ stepW →
      (∀ u < V, (ρ u).natAbs < 2 ^ (idx * stepW)) →
      (PrenexForm.evalPrefix qs m.eval ρ ↔
        evalPrefixBitBounded (mkWidthSchedule stepW idx qs) m.eval ρ)
  | [], m, _, ρ, _, _, _, _ => Iff.rfl
  | q :: qs, m, idx, ρ, hm, hqV, hstep, hρ => by
    have hq0 : q.var < V := hqV q (List.mem_cons_self ..)
    have hqsV : ∀ q' ∈ qs, q'.var < V := fun q' hq' => hqV q' (List.mem_cons_of_mem _ hq')
    have hspec_tail : QFBoundSpec (elimPrefix qs m) (recU U₀ qs.length) (recB U₀ B₀ qs.length) V :=
      qfBoundSpec_elimPrefix qs hm hqsV
    have hB_next : recB U₀ B₀ (qs.length + 1) =
        (recB U₀ B₀ qs.length) ^ (4 * recU U₀ qs.length + 4) := rfl
    have hrad_lt : (recB U₀ B₀ qs.length) ^ (4 * recU U₀ qs.length + 4) *
        (V * 2 ^ (idx * stepW) + 1) < 2 ^ ((idx + 1) * stepW) := by
      rw [← hB_next]
      have h2pos : 1 ≤ 2 ^ (idx * stepW) := Nat.one_le_two_pow
      have h1 : V * 2 ^ (idx * stepW) + 1 ≤ (V + 1) * 2 ^ (idx * stepW) := by
        have : (V + 1) * 2 ^ (idx * stepW) = V * 2 ^ (idx * stepW) + 2 ^ (idx * stepW) := by ring
        omega
      have h2 : recB U₀ B₀ (qs.length + 1) * (V * 2 ^ (idx * stepW) + 1) ≤
          (V + 1) * recB U₀ B₀ (qs.length + 1) * 2 ^ (idx * stepW) := by
        calc recB U₀ B₀ (qs.length + 1) * (V * 2 ^ (idx * stepW) + 1)
            ≤ recB U₀ B₀ (qs.length + 1) * ((V + 1) * 2 ^ (idx * stepW)) :=
              Nat.mul_le_mul_left _ h1
          _ = (V + 1) * recB U₀ B₀ (qs.length + 1) * 2 ^ (idx * stepW) := by ring
      have h3 : (V + 1) * recB U₀ B₀ (qs.length + 1) * 2 ^ (idx * stepW) <
          2 ^ stepW * 2 ^ (idx * stepW) :=
        Nat.mul_lt_mul_of_pos_right hstep (Nat.pos_of_ne_zero (by positivity))
      have h4 : 2 ^ stepW * 2 ^ (idx * stepW) = 2 ^ ((idx + 1) * stepW) := by
        rw [← Nat.pow_add]; congr 1; ring
      omega
    have hstep_tail : (V + 1) * recB U₀ B₀ qs.length < 2 ^ stepW :=
      Nat.lt_of_le_of_lt
        (Nat.mul_le_mul_left _ (recB_mono (Nat.le_succ _))) hstep
    have hρ_le : ∀ u < V, (ρ u).natAbs ≤ 2 ^ (idx * stepW) := fun u hu => Nat.le_of_lt (hρ u hu)
    have hstep1 := cooper_small_witness_one_step hspec_tail hq0 hρ_le
    have h_ih : ∀ (v : ℕ) (x : ℤ), x.natAbs < 2 ^ ((idx + 1) * stepW) →
        (PrenexForm.evalPrefix qs m.eval (updateEnv ρ v x) ↔
          evalPrefixBitBounded (mkWidthSchedule stepW (idx + 1) qs) m.eval (updateEnv ρ v x)) := by
      intro v x hx
      refine berman80_small_witness_equiv_aux U₀ B₀ V stepW qs m (idx + 1) (updateEnv ρ v x)
        hm hqsV hstep_tail ?_
      intro u hu
      by_cases huv : u = v
      · subst huv; simpa using hx
      · rw [updateEnv_other ρ huv]
        exact Nat.lt_of_lt_of_le (hρ u hu)
          (Nat.pow_le_pow_right (by omega) (by nlinarith))
    cases q with
    | ex v =>
      simp only [PrenexForm.evalPrefix, mkWidthSchedule, evalPrefixBitBounded]
      constructor
      · rintro ⟨x, hx⟩
        have hex_elim : ∃ y : ℤ, (elimPrefix qs m).eval (updateEnv ρ v y) :=
          ⟨x, (eval_elimPrefix_iff qs hm.posMod _).mpr hx⟩
        obtain ⟨y, hyabs, hyev⟩ := hstep1.mp hex_elim
        have hylt : y.natAbs < 2 ^ ((idx + 1) * stepW) := Nat.lt_of_le_of_lt hyabs hrad_lt
        exact ⟨y, hylt, (h_ih v y hylt).mp ((eval_elimPrefix_iff qs hm.posMod _).mp hyev)⟩
      · rintro ⟨x, hxlt, hxbd⟩
        exact ⟨x, (h_ih v x hxlt).mpr hxbd⟩
    | all v =>
      simp only [PrenexForm.evalPrefix, mkWidthSchedule, evalPrefixBitBounded]
      constructor
      · intro hall x hxlt
        exact (h_ih v x hxlt).mp (hall x)
      · intro hbd
        have hall_bd : ∀ x : ℤ,
            x.natAbs ≤ (recB U₀ B₀ qs.length) ^ (4 * recU U₀ qs.length + 4) *
              (V * 2 ^ (idx * stepW) + 1) →
            (elimPrefix qs m).eval (updateEnv ρ v x) := by
          intro x hxabs
          have hxlt : x.natAbs < 2 ^ ((idx + 1) * stepW) := Nat.lt_of_le_of_lt hxabs hrad_lt
          exact (eval_elimPrefix_iff qs hm.posMod _).mpr ((h_ih v x hxlt).mpr (hbd x hxlt))
        intro x
        exact (eval_elimPrefix_iff qs hm.posMod _).mp (hstep1.mpr hall_bd x)

/-- **Berman (1980) Closed-Sentence Small-Witness Equivalence:**
At the zero base environment `ρ = fun _ => 0`, any prenex formula `pf` satisfying
`QFBoundSpec pf.matrix U₀ B₀ V` (with all quantifier variables `< V`) has the exact same truth value
when every quantifier `x_j` (`1 ≤ j ≤ q`) is restricted to signed `j · stepBitWidth`-bit integers. -/
theorem berman80_small_witness_equiv {pf : PrenexForm} {U₀ B₀ V : ℕ}
    (hm : QFBoundSpec pf.matrix U₀ B₀ V) (hqV : ∀ q ∈ pf.quants, q.var < V) :
    pf.eval (fun _ => 0) ↔
      evalPrefixBitBounded
        (mkWidthSchedule (stepBitWidth pf.quants.length U₀ B₀ V) 0 pf.quants)
        pf.matrix.eval (fun _ => 0) := by
  have hlt : (V + 1) * recB U₀ B₀ pf.quants.length <
      2 ^ stepBitWidth pf.quants.length U₀ B₀ V := by
    have h1 := lt_two_pow_log2_succ ((V + 1) * recB U₀ B₀ pf.quants.length)
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by simp [stepBitWidth]))
  exact berman80_small_witness_equiv_aux U₀ B₀ V (stepBitWidth pf.quants.length U₀ B₀ V)
    pf.quants pf.matrix 0 (fun _ => 0) hm hqV hlt (fun _ _ => by simp)

/-- Initial `QFBoundSpec` derived directly from `toPrenexNNF φ` for any `PresForm` `φ`:
`U₀ = 2 * φ.bitSize`, `B₀ = 2 ^ φ.bitSize`, `V = φ.varBound + φ.qCount`. -/
theorem qfBoundSpec_toPrenexNNF (φ : PresForm) :
    QFBoundSpec (toPrenexNNF φ).matrix (2 * φ.bitSize) (2 ^ φ.bitSize)
      (φ.varBound + φ.qCount) := by
  obtain ⟨hpm, hcan⟩ := posMod_canonical_toPrenexNNF φ
  have hvars := allVars_toPrenexNNF φ
  obtain ⟨hdiv, hatoms⟩ := toPrenexNNF_param_bounds φ
  have hbs : 1 ≤ φ.bitSize := φ.bitSize_pos
  have hB2 : 2 ≤ 2 ^ φ.bitSize := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ φ.bitSize := Nat.pow_le_pow_right (by omega) hbs
  refine ⟨hpm, hcan, hvars, by omega, hB2,
    ⟨(toPrenexNNF φ).matrix.atoms.map (fun a => a.term.coeffs),
      by rw [List.length_map, QFForm.length_atoms]; exact atomCount_toPrenexNNF_le φ,
      fun a ha => List.mem_map.mpr ⟨a, ha, rfl⟩⟩,
    fun a ha => ⟨(hatoms a ha).1, (hatoms a ha).2.1⟩,
    ⟨(toPrenexNNF φ).matrix.divProd, QFForm.divProd_pos _, hdiv, QFForm.dvd_divProd hpm⟩⟩

end PNP.Berman80SmallWitnessElimCore
