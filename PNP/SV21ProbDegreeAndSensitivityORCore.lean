/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Tarui93ProbIntPolyCore
import PNP.BBCMWQuantumQueryPolyCore
import PNP.BBCMWBlockSensitivityDegreeCore
import PNP.SpectralSensitivityAdv1EquivCore

/-!
# Probabilistic Degree Foundations, Tarui OR Bridge, and Sensitivity-to-OR Reduction (SV21)
Formalizes Sections 1–3.1 (`Definition 2`, `Definition 3`, `Fact 9(1–4)`, `Theorem 10`, `Lemma 15`,
and `Lemma 14`) of Srikanth Srinivasan and S. Venkitesh, *"On the Probabilistic Degree of an
`n`-variate Boolean Function"*, *APPROX/RANDOM 2021*, LIPIcs Vol. 207, pp. 42:1–42:18
(`https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2021.42`; `arXiv:2107.03171v1`,
`https://doi.org/10.48550/arXiv.2107.03171`).
-/
set_option autoImplicit false
namespace PNP.SV21ProbDegreeAndSensitivityORCore
open scoped BigOperators
open Finset
open PNP.FiniteSearch (Assignment)
open PNP.BBCMWQuantumQueryPolyCore (bitVal mono mono_mul DegLe)
open PNP.BBCMWBlockSensitivityDegreeCore (orFn andFn unitVec)
open PNP.SpectralSensitivityAdv1EquivCore (flipBit flipBit_self flipBit_ne_coord sensAt maxSens)
open PNP.Tarui93ProbIntPolyCore (IntPolyExpr ProbIntPoly boolPt allWords length_allWords
  wcount wcount_eq_sum taruiOrPoly tarui93_or_poly)

/-! ## Section 1: Truly `n`-Variate Functions and Multilinear Polynomials (`MLPoly`) -/

/-- Truly `n`-variate Boolean function (`SV21` Definition 2): every coordinate is influential. -/
def TrulyNVariate {n : ℕ} (f : Assignment n → Bool) : Prop := ∀ i : Fin n, ∃ a : Assignment n, f (flipBit a i) ≠ f a
/-- Every truly `n`-variate function with `n ≥ 1` has `maxSens f ≥ 1`. -/
theorem one_le_maxSens_of_trulyNVariate {n : ℕ} (hn : 1 ≤ n) {f : Assignment n → Bool}
    (hf : TrulyNVariate f) : 1 ≤ maxSens f := by
  let i0 : Fin n := ⟨0, by omega⟩
  obtain ⟨a, ha⟩ := hf i0
  have h1 : 1 ≤ sensAt f a := Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  exact h1.trans (Finset.le_sup' (f := fun x : Assignment n => sensAt f x) (Finset.mem_univ a))
/-- Real multilinear polynomial in `n` variables, stored by its coefficient map on `Finset (Fin n)`. -/
structure MLPoly (n : ℕ) where
  -- Coefficient of the multilinear monomial `∏ i ∈ S, x_i`.
  coeff : Finset (Fin n) → ℝ
namespace MLPoly
variable {n : ℕ}
/-- Degree bound `deg(p) ≤ d`. -/
def degLe (p : MLPoly n) (d : ℕ) : Prop := ∀ S : Finset (Fin n), d < S.card → p.coeff S = 0
/-- Monotonicity of `degLe`. -/
theorem degLe_mono {p : MLPoly n} {d₁ d₂ : ℕ} (hp : p.degLe d₁) (hle : d₁ ≤ d₂) : p.degLe d₂ :=
  fun S hS => hp S (lt_of_le_of_lt hle hS)
/-- Evaluate `p` on an arbitrary real vector `z : Fin n → ℝ`. -/
def evalR (p : MLPoly n) (z : Fin n → ℝ) : ℝ := ∑ S : Finset (Fin n), p.coeff S * ∏ i ∈ S, z i
/-- Evaluate `p` on a Boolean assignment `x : Assignment n`. -/
def eval (p : MLPoly n) (x : Assignment n) : ℝ := p.evalR (fun i => bitVal ℝ (x i))
/-- Bridge from `MLPoly.degLe` to `BBCMWQuantumQueryPolyCore.DegLe`. -/
theorem degLe_to_bbcmw {p : MLPoly n} {d : ℕ} (hp : p.degLe d) : DegLe ℝ p.eval d := ⟨p.coeff, hp, fun _ => rfl⟩
/-- Constant multilinear polynomial `c`. -/
def const (c : ℝ) : MLPoly n := ⟨fun S => if S = ∅ then c else 0⟩
/-- Coordinate variable polynomial `x_i`. -/
def var (i : Fin n) : MLPoly n := ⟨fun S => if S = {i} then 1 else 0⟩
/-- Pointwise sum `p + q`. -/
def add (p q : MLPoly n) : MLPoly n := ⟨fun S => p.coeff S + q.coeff S⟩
/-- Scalar multiple `c • p`. -/
def smul (c : ℝ) (p : MLPoly n) : MLPoly n := ⟨fun S => c * p.coeff S⟩
/-- Complement `1 - p`. -/
def oneMinus (p : MLPoly n) : MLPoly n := ⟨fun S => (const 1).coeff S - p.coeff S⟩
/-- Multilinear product on `{0, 1}^n` reducing `x_i^2 = x_i` via `S ∪ T`. -/
def mul (p q : MLPoly n) : MLPoly n := ⟨fun U => ∑ S, ∑ T, if S ∪ T = U then p.coeff S * q.coeff T else 0⟩
/-- Finite sum of multilinear polynomials. -/
def sumFinset {ι : Type*} (s : Finset ι) (f : ι → MLPoly n) : MLPoly n := ⟨fun S => ∑ i ∈ s, (f i).coeff S⟩
/-- Finite product of multilinear polynomials via `MLPoly.mul`. -/
noncomputable def prodFinset {ι : Type*} (s : Finset ι) (f : ι → MLPoly n) : MLPoly n :=
  s.toList.foldr (fun i acc => (f i).mul acc) (const 1)
/-- Evaluate `const c`. -/
@[simp] theorem eval_const (c : ℝ) (x : Assignment n) : (const c).eval x = c := by simp [eval, evalR, const]
/-- Evaluate `var i`. -/
@[simp] theorem eval_var (i : Fin n) (x : Assignment n) : (var i).eval x = bitVal ℝ (x i) := by simp [eval, evalR, var]
/-- Evaluate `add`. -/
@[simp] theorem eval_add (p q : MLPoly n) (x : Assignment n) : (p.add q).eval x = p.eval x + q.eval x := by
  simp [eval, evalR, add, add_mul, Finset.sum_add_distrib]
/-- Evaluate `smul`. -/
@[simp] theorem eval_smul (c : ℝ) (p : MLPoly n) (x : Assignment n) : (p.smul c).eval x = c * p.eval x := by
  simp [eval, evalR, smul, Finset.mul_sum, mul_assoc]
/-- Evaluate `oneMinus`. -/
@[simp] theorem eval_oneMinus (p : MLPoly n) (x : Assignment n) : p.oneMinus.eval x = 1 - p.eval x := by
  have h1 := eval_const (n := n) 1 x; simp only [eval, evalR, oneMinus, sub_mul, sum_sub_distrib] at h1 ⊢; linarith
/-- Evaluate `sumFinset`. -/
theorem eval_sumFinset {ι : Type*} (s : Finset ι) (f : ι → MLPoly n) (x : Assignment n) :
    (sumFinset s f).eval x = ∑ i ∈ s, (f i).eval x := by simp only [eval, evalR, sumFinset, sum_mul]; rw [sum_comm]
/-- Degree bound for `const c`. -/
theorem degLe_const (c : ℝ) : (const c : MLPoly n).degLe 0 := fun S hS => by
  simp [const, show S ≠ ∅ from fun h => by subst h; simp at hS]
/-- Degree bound for `var i`. -/
theorem degLe_var (i : Fin n) : (var i : MLPoly n).degLe 1 := fun S hS => by
  simp [var, show S ≠ {i} from fun h => by subst h; simp at hS]
/-- Degree bound for `add`. -/
theorem degLe_add {p q : MLPoly n} {d : ℕ} (hp : p.degLe d) (hq : q.degLe d) : (p.add q).degLe d :=
  fun S hS => by simp [add, hp S hS, hq S hS]
/-- Degree bound for `smul`. -/
theorem degLe_smul (c : ℝ) {p : MLPoly n} {d : ℕ} (hp : p.degLe d) : (p.smul c).degLe d :=
  fun S hS => by simp [smul, hp S hS]
/-- Degree bound for `oneMinus`. -/
theorem degLe_oneMinus {p : MLPoly n} {d : ℕ} (hp : p.degLe d) : p.oneMinus.degLe d := fun S hS => by
  simp [oneMinus, degLe_mono (degLe_const 1) (Nat.zero_le d) S hS, hp S hS]
/-- Degree bound for `sumFinset`. -/
theorem degLe_sumFinset {ι : Type*} {s : Finset ι} {f : ι → MLPoly n} {d : ℕ} (hf : ∀ i ∈ s, (f i).degLe d) :
    (sumFinset s f).degLe d := fun S hS => Finset.sum_eq_zero fun i hi => hf i hi S hS
/-- Evaluate `mul` on Boolean inputs. -/
@[simp] theorem eval_mul (p q : MLPoly n) (x : Assignment n) : (p.mul q).eval x = p.eval x * q.eval x := by
  change ∑ U : Finset (Fin n), (∑ S, ∑ T, if S ∪ T = U then p.coeff S * q.coeff T else 0) * mono ℝ U x =
    (∑ S, p.coeff S * mono ℝ S x) * ∑ T, q.coeff T * mono ℝ T x
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => Finset.sum_eq_single (S ∪ T)
    (fun U _ hU => by rw [ite_eq_right (Ne.symm hU), zero_mul]) (fun h => (h (Finset.mem_univ _)).elim) |>.trans ?_
  simp only [↓reduceIte, ← mono_mul]; ring
/-- Degree bound for `mul`. -/
theorem degLe_mul {p q : MLPoly n} {d₁ d₂ : ℕ} (hp : p.degLe d₁) (hq : q.degLe d₂) : (p.mul q).degLe (d₁ + d₂) := by
  intro U hU; unfold mul; dsimp only; refine Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun T _ => ?_
  split_ifs with hST
  · by_cases hS : d₁ < S.card
    · simp [hp S hS]
    · by_cases hT : d₂ < T.card
      · simp [hq T hT]
      · have := hST ▸ Finset.card_union_le S T; omega
  · rfl
/-- Evaluate `prodFinset` on Boolean inputs. -/
theorem eval_prodFinset {ι : Type*} (s : Finset ι) (f : ι → MLPoly n) (x : Assignment n) :
    (prodFinset s f).eval x = ∏ i ∈ s, (f i).eval x := by
  have hfold : ∀ l : List ι, (l.foldr (fun i acc => (f i).mul acc) (const 1)).eval x =
      (l.map fun i => (f i).eval x).prod := fun l => by induction l with | nil => simp | cons _ _ ih => simp [ih]
  unfold prodFinset; rw [hfold]; change ((s.toList.map fun i => (f i).eval x : Multiset ℝ)).prod = _
  rw [← Multiset.map_coe, Finset.coe_toList]; rfl
/-- Degree bound for `prodFinset`. -/
theorem degLe_prodFinset {ι : Type*} {s : Finset ι} {f : ι → MLPoly n} {d : ℕ}
    (hf : ∀ i ∈ s, (f i).degLe d) : (prodFinset s f).degLe (s.card * d) := by
  have hfold : ∀ l : List ι, (∀ i ∈ l, (f i).degLe d) →
      (l.foldr (fun i acc => (f i).mul acc) (const 1)).degLe (l.length * d) := fun l => by
    induction l with
    | nil => intro _; simpa using degLe_const (n := n) 1
    | cons a l ih =>
      intro hl; simpa [List.foldr_cons, List.length_cons, show d + l.length * d = (l.length + 1) * d by ring] using
        degLe_mul (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))
  unfold prodFinset; rw [← Finset.length_toList s]; exact hfold s.toList fun i hi => hf i (Finset.mem_toList.mp hi)
/-- Multilinear composition `P(Q_0, ..., Q_{k-1})` in `MLPoly n`. -/
noncomputable def comp {k : ℕ} (P : MLPoly k) (Q : Fin k → MLPoly n) : MLPoly n :=
  sumFinset Finset.univ fun S => (prodFinset S Q).smul (P.coeff S)
/-- Evaluating `P.comp Q` on `x` equals `P.evalR` on `(Q i).eval x`. -/
theorem eval_comp {k : ℕ} (P : MLPoly k) (Q : Fin k → MLPoly n) (x : Assignment n) :
    (P.comp Q).eval x = P.evalR (fun i => (Q i).eval x) := by
  unfold comp evalR; rw [eval_sumFinset]; exact Finset.sum_congr rfl fun S _ => by rw [eval_smul, eval_prodFinset]
/-- Degree bound for `comp`: `deg(P ∘ Q) ≤ d₁ * d₂`. -/
theorem degLe_comp {k : ℕ} {P : MLPoly k} {Q : Fin k → MLPoly n} {d₁ d₂ : ℕ}
    (hP : P.degLe d₁) (hQ : ∀ i, (Q i).degLe d₂) : (P.comp Q).degLe (d₁ * d₂) :=
  degLe_sumFinset fun S _ => by
    by_cases hS : d₁ < S.card
    · intro U _; simp [smul, hP S hS]
    · exact degLe_mono (degLe_smul _ (degLe_prodFinset fun i _ => hQ i)) (Nat.mul_le_mul_right d₂ (Nat.le_of_not_lt hS))
private noncomputable def indicator (a : Assignment n) : MLPoly n :=
  prodFinset Finset.univ fun i => if a i then var i else oneMinus (var i)
private theorem eval_indicator (a x : Assignment n) : (indicator a).eval x = if x = a then 1 else 0 := by
  rw [indicator, eval_prodFinset]
  by_cases hxa : x = a
  · subst hxa; rw [ite_eq_left rfl]; exact Finset.prod_eq_one fun i _ => by cases h : x i <;> simp [h]
  · rw [ite_eq_right hxa]; obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ a i := by by_contra h; push Not at h; exact hxa (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by cases hx : x i₀ <;> cases ha : a i₀ <;> simp_all)
/-- Exact multilinear interpolation polynomial (`SV21` Fact 9(1)). -/
noncomputable def interp (g : Assignment n → ℝ) : MLPoly n := sumFinset Finset.univ fun a => (indicator a).smul (g a)
/-- `interp g` agrees identically with `g` on `{0, 1}^n`. -/
theorem eval_interp (g : Assignment n → ℝ) (x : Assignment n) : (interp g).eval x = g x := by
  unfold interp; rw [eval_sumFinset]; simp_rw [eval_smul, eval_indicator]; simp
/-- `interp g` has degree at most `n` (`SV21` Fact 9(1)). -/
theorem degLe_interp (g : Assignment n → ℝ) : (interp g).degLe n := degLe_sumFinset fun a _ => degLe_smul _ <| by
    simpa [indicator] using degLe_prodFinset (s := Finset.univ)
      (f := fun i : Fin n => if a i then var i else oneMinus (var i)) (d := 1) fun i _ => by
        cases a i
        · simpa using degLe_oneMinus (degLe_var i)
        · simpa using degLe_var i
private theorem evalR_affine (p : MLPoly n) (z : Fin n → ℝ) (j : Fin n) :
    p.evalR z = (1 - z j) * p.evalR (Function.update z j 0) + z j * p.evalR (Function.update z j 1) := by
  simp only [evalR, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hj : j ∈ S
  · rw [Finset.prod_eq_zero hj (by simp : Function.update z j 0 j = 0),
      ← Finset.mul_prod_erase S (Function.update z j 1) hj, Function.update_self, one_mul,
      Finset.prod_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) 1 z,
      ← Finset.mul_prod_erase S z hj]; ring
  · have hu : ∀ c, ∏ i ∈ S, Function.update z j c i = ∏ i ∈ S, z i := fun c =>
      Finset.prod_congr rfl fun i hi => by simp [show i ≠ j from fun h => hj (h ▸ hi)]
    rw [hu 0, hu 1]; ring
/-- Multilinear subcube constancy: if `p = v` on Boolean inputs matching `b` on `S`, `p.evalR z = v` on `ℝ^n`. -/
theorem evalR_eq_const_of_subcube {p : MLPoly n} {S : Finset (Fin n)} {b : Fin n → Bool} {v : ℝ}
    (hconst : ∀ w : Assignment n, (∀ i ∈ S, w i = b i) → p.eval w = v)
    (z : Fin n → ℝ) (hz : ∀ i ∈ S, z i = bitVal ℝ (b i)) : p.evalR z = v := by
  classical
  induction hm : (Finset.univ.filter fun i : Fin n => z i ≠ 0 ∧ z i ≠ 1).card generalizing z with
  | zero =>
    let w : Assignment n := fun i => decide (z i = 1)
    have hzw : z = fun i => bitVal ℝ (w i) := funext fun i => by
      have hnot : ¬ (z i ≠ 0 ∧ z i ≠ 1) := fun h => by
        have : 0 < (univ.filter fun j => z j ≠ 0 ∧ z j ≠ 1).card := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩
        omega
      by_cases h1 : z i = 1 <;> [simp [w, h1]; simp [w, show z i = 0 by tauto]]
    rw [hzw]; exact hconst w fun i hi => by
      have hbi := hz i hi; cases hb : b i <;> rw [hb] at hbi <;> norm_num [w, hbi, bitVal]
  | succ k ih =>
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun i : Fin n => z i ≠ 0 ∧ z i ≠ 1).card)
    have hjS : j ∉ S := fun hjS => by
      have h1 := (Finset.mem_filter.mp hj).2; have h2 := hz j hjS; cases b j <;> simp_all [bitVal]
    have hcard : ∀ c : ℝ, c = 0 ∨ c = 1 → (Finset.univ.filter fun i : Fin n =>
        Function.update z j c i ≠ 0 ∧ Function.update z j c i ≠ 1).card = k := fun c hc => by
      rw [show (Finset.univ.filter fun i : Fin n => Function.update z j c i ≠ 0 ∧ Function.update z j c i ≠ 1) =
          (Finset.univ.filter fun i : Fin n => z i ≠ 0 ∧ z i ≠ 1).erase j by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hij : i = j
        · subst hij; simp [Function.update_self]; rcases hc with rfl | rfl <;> simp
        · simp [hij, Function.update_of_ne], Finset.card_erase_of_mem hj, hm]; simp
    have hz_upd : ∀ c : ℝ, ∀ i ∈ S, Function.update z j c i = bitVal ℝ (b i) := fun c i hi => by
      rw [Function.update_of_ne (fun h => hjS (by rwa [← h]))]; exact hz i hi
    rw [evalR_affine p z j, ih _ (hz_upd 0) (hcard 0 (Or.inl rfl)), ih _ (hz_upd 1) (hcard 1 (Or.inr rfl))]; ring
end MLPoly

/-! ## Section 2: Finite-Support Probabilistic Polynomials and `Fact 9(1–4)` -/

private theorem sum_pi_prod_single {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (w : ∀ i, α i → ℝ) (hw : ∀ i, ∑ u, w i u = 1) (i₀ : ι) (g : α i₀ → ℝ) :
    (∑ f : ∀ i, α i, g (f i₀) * ∏ i, w i (f i)) = ∑ u, g u * w i₀ u := by
  let F : ∀ i, α i → ℝ := fun i u => if h : i = i₀ then g (h ▸ u) * w i u else w i u
  have hrew : ∀ f : ∀ i, α i, g (f i₀) * ∏ i, w i (f i) = ∏ i, F i (f i) := fun f => by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => w i (f i)) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun i => F i (f i)) (Finset.mem_univ i₀), ← mul_assoc]
    congr 1
    · simp [F]
    · exact Finset.prod_congr rfl fun i hi => by simp [F, Finset.ne_of_mem_erase hi]
  simp_rw [hrew]; rw [← Fintype.prod_sum F, Finset.prod_eq_single i₀]
  · simp [F]
  · intro i _ hi; simp [F, hi, hw i]
  · intro h; exact (h (Finset.mem_univ i₀)).elim
/-- A finite-support probabilistic polynomial over `ℝ` in `n` variables (`SV21` Definition 3). -/
structure ProbPoly (n : ℕ) where
  -- Number of atoms, nonnegative weights summing to `1`, polynomials, and degree bound.
  supp : ℕ
  weight : Fin supp → ℝ
  poly : Fin supp → MLPoly n
  degBound : ℕ
  weight_nonneg : ∀ ω, 0 ≤ weight ω
  sum_weight : ∑ ω : Fin supp, weight ω = 1
  deg_le : ∀ ω, (poly ω).degLe degBound
namespace ProbPoly
variable {n : ℕ}
/-- Pointwise error probability `Pr_P[P(a) ≠ f(a)]`. -/
noncomputable def errProb (P : ProbPoly n) (f : Assignment n → Bool) (a : Assignment n) : ℝ :=
  ∑ ω : Fin P.supp, if (P.poly ω).eval a ≠ bitVal ℝ (f a) then P.weight ω else 0
/-- `P` is an `ε`-error probabilistic polynomial for `f` (`SV21` Definition 3). -/
def Computes (P : ProbPoly n) (f : Assignment n → Bool) (ε : ℝ) : Prop := ∀ a, P.errProb f a ≤ ε
/-- Construct a `ProbPoly n` from any `[Fintype Ω]`. -/
noncomputable def ofFintype {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (p : Ω → MLPoly n) (d : ℕ)
    (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω : Ω, w ω = 1) (hdeg : ∀ ω, (p ω).degLe d) : ProbPoly n :=
  { supp := Fintype.card Ω, weight := fun i => w ((Fintype.equivFin Ω).symm i),
    poly := fun i => p ((Fintype.equivFin Ω).symm i), degBound := d, weight_nonneg := fun _ => hw _,
    sum_weight := by rw [Equiv.sum_comp (Fintype.equivFin Ω).symm w]; exact hsum, deg_le := fun _ => hdeg _ }
/-- `errProb` of `ofFintype` equals the sum over `Ω`. -/
theorem errProb_ofFintype {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (p : Ω → MLPoly n) (d : ℕ)
    (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω : Ω, w ω = 1) (hdeg : ∀ ω, (p ω).degLe d)
    (f : Assignment n → Bool) (a : Assignment n) :
    (ofFintype w p d hw hsum hdeg).errProb f a = ∑ ω : Ω, if (p ω).eval a ≠ bitVal ℝ (f a) then w ω else 0 :=
  Equiv.sum_comp (Fintype.equivFin Ω).symm (fun ω => if (p ω).eval a ≠ bitVal ℝ (f a) then w ω else 0)
/-- Monotonicity of `Computes` in `ε`. -/
theorem computes_mono {P : ProbPoly n} {f : Assignment n → Bool} {ε₁ ε₂ : ℝ}
    (hP : P.Computes f ε₁) (hε : ε₁ ≤ ε₂) : P.Computes f ε₂ := fun a => (hP a).trans hε
/-- Map every atom of `P` through a polynomial transformation `F`. -/
def mapPoly {m : ℕ} (P : ProbPoly n) (F : MLPoly n → MLPoly m) (d' : ℕ)
    (hF : ∀ p : MLPoly n, p.degLe P.degBound → (F p).degLe d') : ProbPoly m :=
  { supp := P.supp, weight := P.weight, poly := fun ω => F (P.poly ω), degBound := d',
    weight_nonneg := P.weight_nonneg, sum_weight := P.sum_weight, deg_le := fun ω => hF (P.poly ω) (P.deg_le ω) }
end ProbPoly
/-- Predicate `HasProbDeg f ε d`: `f` has an `ε`-error probabilistic polynomial of degree `≤ d`. -/
def HasProbDeg {n : ℕ} (f : Assignment n → Bool) (ε : ℝ) (d : ℕ) : Prop :=
  ∃ P : ProbPoly n, P.degBound ≤ d ∧ P.Computes f ε
/-- **`Fact 9(1)` (Interpolation):** every Boolean function has a `0`-error polynomial of degree `≤ n`. -/
theorem sv21_fact9_1_hasProbDeg_zero {n : ℕ} (f : Assignment n → Bool) : HasProbDeg f 0 n :=
  ⟨ProbPoly.ofFintype (Ω := Unit) (fun _ => 1) (fun _ => MLPoly.interp fun x => bitVal ℝ (f x)) n
    (fun _ => by norm_num) (by simp) (fun _ => MLPoly.degLe_interp _), le_rfl,
    fun a => by rw [ProbPoly.errProb_ofFintype]; simp [MLPoly.eval_interp]⟩
/-- The `ε`-error probabilistic degree `pdeg_ε(f)` (`SV21` Definition 3). -/
noncomputable def pdegEps {n : ℕ} (f : Assignment n → Bool) (ε : ℝ) : ℕ := by
  classical
  exact if h : ∃ d, HasProbDeg f ε d then Nat.find h else n
/-- The `(1/3)`-error probabilistic degree `pdeg(f) := pdeg_{1/3}(f)`. -/
noncomputable def pdeg {n : ℕ} (f : Assignment n → Bool) : ℕ := pdegEps f (1 / 3)
/-- `HasProbDeg f ε (pdegEps f ε)` holds whenever `0 ≤ ε`. -/
theorem hasProbDeg_pdegEps {n : ℕ} (f : Assignment n → Bool) {ε : ℝ} (hε : 0 ≤ ε) : HasProbDeg f ε (pdegEps f ε) := by
  classical
  obtain ⟨P, hd, hP⟩ := sv21_fact9_1_hasProbDeg_zero f
  have hex : ∃ d, HasProbDeg f ε d := ⟨n, P, hd, P.computes_mono hP hε⟩
  simpa [pdegEps, hex] using Nat.find_spec hex
/-- `pdegEps f ε ≤ d` whenever `HasProbDeg f ε d`. -/
theorem pdegEps_le_of_hasProbDeg {n : ℕ} {f : Assignment n → Bool} {ε : ℝ} {d : ℕ}
    (h : HasProbDeg f ε d) : pdegEps f ε ≤ d := by
  classical
  have hex : ∃ k, HasProbDeg f ε k := ⟨d, h⟩; simpa [pdegEps, hex] using Nat.find_min' hex h
/-- **`Fact 9(1)`:** `pdegEps f ε ≤ n` for all `ε ≥ 0`. -/
theorem sv21_fact9_1_pdegEps_le_n {n : ℕ} (f : Assignment n → Bool) {ε : ℝ} (hε : 0 ≤ ε) : pdegEps f ε ≤ n := by
  obtain ⟨P, hd, hP⟩ := sv21_fact9_1_hasProbDeg_zero f; exact pdegEps_le_of_hasProbDeg ⟨P, hd, P.computes_mono hP hε⟩
/-- Monotonicity of `pdegEps` in `ε`. -/
theorem pdegEps_mono_err {n : ℕ} (f : Assignment n → Bool) {ε₁ ε₂ : ℝ}
    (h1 : 0 ≤ ε₁) (h12 : ε₁ ≤ ε₂) : pdegEps f ε₂ ≤ pdegEps f ε₁ := by
  obtain ⟨P, hd, hP⟩ := hasProbDeg_pdegEps f h1; exact pdegEps_le_of_hasProbDeg ⟨P, hd, P.computes_mono hP h12⟩
/-- Pullback of `HasProbDeg` along any degree-`≤ 1` coordinate map `Q` (`SV21` Fact 9(2)). -/
theorem hasProbDeg_pullback_degOne {n m : ℕ} {f : Assignment n → Bool} {g : Assignment m → Bool}
    {ε : ℝ} {d : ℕ} (Q : Fin n → MLPoly m) (hQdeg : ∀ i, (Q i).degLe 1)
    (hpull : ∀ x : Assignment m, ∃ y : Assignment n, (∀ i, (Q i).eval x = bitVal ℝ (y i)) ∧ g x = f y)
    (hf : HasProbDeg f ε d) : HasProbDeg g ε d := by
  obtain ⟨P, hPdeg, hPcomp⟩ := hf
  have hF : ∀ p : MLPoly n, p.degLe P.degBound → (p.comp Q).degLe P.degBound := fun p hp => by
    simpa [Nat.mul_one] using MLPoly.degLe_comp hp hQdeg
  refine ⟨P.mapPoly (fun p => p.comp Q) P.degBound hF, hPdeg, fun x => ?_⟩
  obtain ⟨y, hyQ, hgf⟩ := hpull x
  exact (Finset.sum_congr rfl fun ω _ => by
    have hev : ((P.poly ω).comp Q).eval x = (P.poly ω).eval y := by
      rw [MLPoly.eval_comp]; exact congrArg (P.poly ω).evalR (funext hyQ)
    simp only [ProbPoly.mapPoly, hev, hgf]).trans_le (hPcomp y)
/-- **`Fact 9(2)` (Negation):** `pdegEps (fun x => !f x) ε = pdegEps f ε`. -/
theorem sv21_fact9_2_neg {n : ℕ} (f : Assignment n → Bool) {ε : ℝ} (hε : 0 ≤ ε) :
    pdegEps (fun x => !f x) ε = pdegEps f ε := by
  have hle : ∀ h : Assignment n → Bool, pdegEps (fun x => !h x) ε ≤ pdegEps h ε := fun h => by
    obtain ⟨P, hPdeg, hPcomp⟩ := hasProbDeg_pdegEps h hε
    refine pdegEps_le_of_hasProbDeg ⟨P.mapPoly MLPoly.oneMinus P.degBound
      (fun _ hp => MLPoly.degLe_oneMinus hp), hPdeg, fun a => (Finset.sum_congr rfl fun ω _ => by
        have hiff : (1 - (P.poly ω).eval a ≠ bitVal ℝ (!h a)) ↔ ((P.poly ω).eval a ≠ bitVal ℝ (h a)) := by
          cases h a <;> simp only [Bool.not_false, Bool.not_true, bitVal, Bool.false_eq_true, ↓reduceIte] <;>
            exact ⟨fun h1 h2 => h1 (by linarith), fun h1 h2 => h1 (by linarith)⟩
        simp only [ProbPoly.mapPoly, MLPoly.eval_oneMinus, hiff]).trans_le (hPcomp a)⟩
  refine le_antisymm (hle f) ?_
  have h2 := hle (fun x => !f x); rwa [show (fun x => !(!f x)) = f from funext fun x => Bool.not_not (f x)] at h2
/-- **`Fact 9(2)` (XOR shift):** `pdegEps (fun x => f (x ⊕ y)) ε = pdegEps f ε`. -/
theorem sv21_fact9_2_shift {n : ℕ} (f : Assignment n → Bool) (y : Assignment n) {ε : ℝ} (hε : 0 ≤ ε) :
    pdegEps (fun x => f fun i => xor (x i) (y i)) ε = pdegEps f ε := by
  have hle : ∀ g : Assignment n → Bool, pdegEps (fun x => g fun i => xor (x i) (y i)) ε ≤ pdegEps g ε := fun g =>
    pdegEps_le_of_hasProbDeg (hasProbDeg_pullback_degOne
      (Q := fun i => if y i then MLPoly.oneMinus (MLPoly.var i) else MLPoly.var i)
      (fun i => by cases y i <;> [exact MLPoly.degLe_var _; exact MLPoly.degLe_oneMinus (MLPoly.degLe_var _)])
      (fun x => ⟨fun i => xor (x i) (y i), fun i => by cases hx : x i <;> cases hy : y i <;> simp [hx, hy], rfl⟩)
      (hasProbDeg_pdegEps g hε))
  refine le_antisymm (hle f) ?_; have h2 := hle (fun x => f fun i => xor (x i) (y i))
  rwa [show (fun x : Assignment n => f fun i => xor (xor (x i) (y i)) (y i)) = f from
    funext fun x => congrArg f (funext fun i => by cases x i <;> cases y i <;> rfl)] at h2
/-- **`Fact 9(2)` (Restriction):** partial fixing and projection never increase `pdegEps`. -/
theorem sv21_fact9_2_restrict {n m : ℕ} (f : Assignment n → Bool) (σ : Fin n → Sum (Fin m) Bool) {ε : ℝ} (hε : 0 ≤ ε) :
    pdegEps (fun x : Assignment m => f (fun i => match σ i with | .inl j => x j | .inr b => b)) ε ≤ pdegEps f ε :=
  pdegEps_le_of_hasProbDeg (hasProbDeg_pullback_degOne
    (Q := fun i => match σ i with | .inl j => MLPoly.var j | .inr b => MLPoly.const (bitVal ℝ b))
    (fun i => by cases σ i <;> [exact MLPoly.degLe_var _; exact MLPoly.degLe_mono (MLPoly.degLe_const _) (by omega)])
    (fun x => ⟨fun i => match σ i with | .inl j => x j | .inr b => b,
      fun i => by cases hσ : σ i <;> simp [hσ], rfl⟩) (hasProbDeg_pdegEps f hε))
/-- **`Fact 9(2)` (Projection):** `pdegEps (fun x => f (x ∘ ν)) ε ≤ pdegEps f ε`. -/
theorem sv21_fact9_2_project {n m : ℕ} (f : Assignment n → Bool) (ν : Fin n → Fin m) {ε : ℝ} (hε : 0 ≤ ε) :
    pdegEps (fun x : Assignment m => f (fun i => x (ν i))) ε ≤ pdegEps f ε :=
  sv21_fact9_2_restrict f (fun i => .inl (ν i)) hε
/-- **`Fact 9(4)` (Composition):** composing `P` with independent `Q_i` gives error `≤ ε + ∑ δ_i`. -/
theorem sv21_fact9_4_comp {k m : ℕ} (f : Assignment k → Bool) (g : Fin k → Assignment m → Bool)
    (P : ProbPoly k) (Q : Fin k → ProbPoly m) (ε : ℝ) (δ : Fin k → ℝ) (dQ : ℕ)
    (hP : P.Computes f ε) (hQ : ∀ i, (Q i).Computes (g i) (δ i)) (hQd : ∀ i, (Q i).degBound ≤ dQ) :
    HasProbDeg (fun x => f (fun i => g i x)) (ε + ∑ i : Fin k, δ i) (P.degBound * dQ) := by
  let Ω := Fin P.supp × (∀ i : Fin k, Fin (Q i).supp)
  let w : Ω → ℝ := fun ω => P.weight ω.1 * ∏ i : Fin k, (Q i).weight (ω.2 i)
  let poly : Ω → MLPoly m := fun ω => (P.poly ω.1).comp (fun i => (Q i).poly (ω.2 i))
  have hw_nn : ∀ ω : Ω, 0 ≤ w ω := fun ω =>
    mul_nonneg (P.weight_nonneg ω.1) (Finset.prod_nonneg fun i _ => (Q i).weight_nonneg (ω.2 i))
  have hprod_sum : ∑ ωQ : (∀ i : Fin k, Fin (Q i).supp), ∏ i : Fin k, (Q i).weight (ωQ i) = 1 := by
    rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun i _ => (Q i).sum_weight
  have hw_sum : ∑ ω : Ω, w ω = 1 := by
    rw [Fintype.sum_prod_type]; simp_rw [w, ← Finset.mul_sum, hprod_sum, mul_one]; exact P.sum_weight
  refine ⟨ProbPoly.ofFintype w poly (P.degBound * dQ) hw_nn hw_sum (fun ω =>
    MLPoly.degLe_comp (P.deg_le ω.1) fun i => MLPoly.degLe_mono ((Q i).deg_le (ω.2 i)) (hQd i)), le_rfl, fun a => ?_⟩
  rw [ProbPoly.errProb_ofFintype]; let gx : Assignment k := fun i => g i a
  have hpt : ∀ ω : Ω, (if (poly ω).eval a ≠ bitVal ℝ (f gx) then w ω else 0) ≤
      (if (P.poly ω.1).eval gx ≠ bitVal ℝ (f gx) then w ω else 0) +
        ∑ i : Fin k, if ((Q i).poly (ω.2 i)).eval a ≠ bitVal ℝ (g i a) then w ω else 0 := fun ω => by
    have hnn1 : 0 ≤ if (P.poly ω.1).eval gx ≠ bitVal ℝ (f gx) then w ω else 0 := by
      by_cases h : (P.poly ω.1).eval gx ≠ bitVal ℝ (f gx) <;> simp [h, hw_nn ω]
    have hnn2 : 0 ≤ ∑ i : Fin k, if ((Q i).poly (ω.2 i)).eval a ≠ bitVal ℝ (g i a) then w ω else 0 :=
      Finset.sum_nonneg fun i _ => by by_cases h : ((Q i).poly (ω.2 i)).eval a ≠ bitVal ℝ (g i a) <;> simp [h, hw_nn ω]
    by_cases hbad : (poly ω).eval a ≠ bitVal ℝ (f gx)
    · rw [ite_eq_left hbad]
      by_cases hQok : ∀ i : Fin k, ((Q i).poly (ω.2 i)).eval a = bitVal ℝ (g i a)
      · rw [ite_eq_left (fun hEq => hbad <| by
          rw [MLPoly.eval_comp, show (fun i => ((Q i).poly (ω.2 i)).eval a) = fun i => bitVal ℝ (gx i) from funext hQok]
          exact hEq)]; linarith
      · push Not at hQok; obtain ⟨i₀, hi₀⟩ := hQok
        have hle := Finset.single_le_sum (f := fun i : Fin k => if ((Q i).poly (ω.2 i)).eval a ≠
          bitVal ℝ (g i a) then w ω else 0)
          (fun i _ => by by_cases h : ((Q i).poly (ω.2 i)).eval a ≠ bitVal ℝ (g i a) <;> simp [h, hw_nn ω])
          (Finset.mem_univ i₀); rw [ite_eq_left hi₀] at hle; linarith
    · rw [ite_eq_right hbad]; linarith
  have hsum1 : ∑ ω : Ω, (if (P.poly ω.1).eval gx ≠ bitVal ℝ (f gx) then w ω else 0) = P.errProb f gx := by
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun ωP _ => ?_
    by_cases hc : (P.poly ωP).eval gx ≠ bitVal ℝ (f gx)
    · rw [ite_eq_left hc]; simp_rw [ite_eq_left hc]; dsimp only [w]; rw [← Finset.mul_sum, hprod_sum, mul_one]
    · simp [hc]
  have hsum2 : ∀ i : Fin k, ∑ ω : Ω, (if ((Q i).poly (ω.2 i)).eval a ≠ bitVal ℝ (g i a) then w ω else 0) =
      (Q i).errProb (g i) a := fun i => by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ ωP, (∑ ωQ : (∀ j : Fin k, Fin (Q j).supp),
        if ((Q i).poly (ωQ i)).eval a ≠ bitVal ℝ (g i a) then w (ωP, ωQ) else 0) =
        P.weight ωP * (Q i).errProb (g i) a := fun ωP => by
      let ind : Fin (Q i).supp → ℝ := fun u => if ((Q i).poly u).eval a ≠ bitVal ℝ (g i a) then 1 else 0
      simp_rw [show ∀ ωQ, (if ((Q i).poly (ωQ i)).eval a ≠ bitVal ℝ (g i a) then w (ωP, ωQ) else 0) =
          P.weight ωP * (ind (ωQ i) * ∏ j : Fin k, (Q j).weight (ωQ j)) from
        fun ωQ => by dsimp only [w, ind]; split_ifs <;> ring]
      rw [← Finset.mul_sum, sum_pi_prod_single (fun j u => (Q j).weight u) (fun j => (Q j).sum_weight) i ind]
      exact congrArg (P.weight ωP * ·) (Finset.sum_congr rfl fun u _ => by dsimp only [ind]; split_ifs <;> ring)
    simp_rw [hinner, ← Finset.sum_mul, P.sum_weight, one_mul]
  exact (Finset.sum_le_sum fun ω _ => hpt ω).trans <| by
    rw [Finset.sum_add_distrib, hsum1, Finset.sum_comm, Finset.sum_congr rfl fun i _ => hsum2 i]
    exact add_le_add (hP gx) (Finset.sum_le_sum fun i _ => hQ i a)
/-- Odd-length Boolean majority `Maj_{2m + 1}`. -/
def oddMajFn (m : ℕ) (x : Assignment (2 * m + 1)) : Bool :=
  decide (m < (Finset.univ.filter fun i : Fin (2 * m + 1) => x i = true).card)
/-- **Rational Exponential-Tilting Markov Tail (`SV21` Fact 9(3)):** `(2m+1)`-majority error bound. -/
theorem sv21_fact9_3_majority_markov {n : ℕ} (f : Assignment n → Bool) (P : ProbPoly n)
    (m : ℕ) {ε t : ℝ} (ht : 1 ≤ t) (hP : P.Computes f ε) :
    HasProbDeg f (((1 + (t - 1) * ε) ^ (2 * m + 1)) / (t ^ (m + 1))) ((2 * m + 1) * P.degBound) := by
  let M : MLPoly (2 * m + 1) := MLPoly.interp fun x => bitVal ℝ (oddMajFn m x)
  let Ω := Fin (2 * m + 1) → Fin P.supp
  let w : Ω → ℝ := fun ω => ∏ i : Fin (2 * m + 1), P.weight (ω i)
  let poly : Ω → MLPoly n := fun ω => M.comp fun i => P.poly (ω i)
  have hw_nn : ∀ ω : Ω, 0 ≤ w ω := fun ω => Finset.prod_nonneg fun i _ => P.weight_nonneg (ω i)
  have hw_sum : ∑ ω : Ω, w ω = 1 := by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ => P.sum_weight
  refine ⟨ProbPoly.ofFintype w poly ((2 * m + 1) * P.degBound) hw_nn hw_sum
    (fun ω => MLPoly.degLe_comp (MLPoly.degLe_interp _) fun i => P.deg_le (ω i)), le_rfl, fun a => ?_⟩
  rw [ProbPoly.errProb_ofFintype]; have ht_pos : (0 : ℝ) < t := by linarith
  let bad : Fin P.supp → Prop := fun u => (P.poly u).eval a ≠ bitVal ℝ (f a)
  let badSet : Ω → Finset (Fin (2 * m + 1)) := fun ω => Finset.univ.filter fun i => bad (ω i)
  have hmaj_ok : ∀ ω : Ω, (badSet ω).card ≤ m → (poly ω).eval a = bitVal ℝ (f a) := fun ω hcard => by
    rw [MLPoly.eval_comp]; let goodSet : Finset (Fin (2 * m + 1)) := Finset.univ \ badSet ω
    have hgood : m + 1 ≤ goodSet.card := by
      dsimp only [goodSet]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
    refine MLPoly.evalR_eq_const_of_subcube (S := goodSet) (b := fun _ => f a) ?_ _ fun i hi =>
      not_not.mp fun hb => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
    intro x hx; rw [MLPoly.eval_interp]; congr 1
    cases hfa : f a
    · have hsub : (Finset.univ.filter fun i => x i = true) ⊆ badSet ω := fun i hi => by
        by_contra hnb; have hxi := hx i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnb⟩)
        have hxt := (Finset.mem_filter.mp hi).2; rw [hfa] at hxi; simp_all
      simp [oddMajFn, Nat.not_lt.mpr ((Finset.card_le_card hsub).trans hcard)]
    · have hc := hgood.trans (Finset.card_le_card (show goodSet ⊆ Finset.univ.filter fun i => x i = true from
        fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hfa] using hx i hi⟩))
      simp [oddMajFn, show m < (Finset.univ.filter fun i => x i = true).card by omega]
  have hmgf_eq : ∑ ω : Ω, w ω * t ^ (badSet ω).card =
      (∑ u : Fin P.supp, P.weight u * (if bad u then t else 1)) ^ (2 * m + 1) := by
    simp_rw [show ∀ ω : Ω, w ω * t ^ (badSet ω).card =
        ∏ i : Fin (2 * m + 1), (P.weight (ω i) * if bad (ω i) then t else 1) from fun ω => by
      rw [Finset.prod_mul_distrib]; congr 1; rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]]
    rw [← Fintype.prod_sum (fun (_ : Fin (2 * m + 1)) u => P.weight u * if bad u then t else 1)]; simp
  have hmgf_single : ∑ u : Fin P.supp, P.weight u * (if bad u then t else 1) ≤ 1 + (t - 1) * ε := by
    simp_rw [show ∀ u, P.weight u * (if bad u then t else 1) =
        P.weight u + (t - 1) * (if bad u then P.weight u else 0) from fun u => by split_ifs <;> ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, P.sum_weight]
    have herr_le : (∑ u : Fin P.supp, if bad u then P.weight u else 0) ≤ ε := hP a; nlinarith
  rw [le_div_iff₀ (pow_pos ht_pos _), mul_comm, Finset.mul_sum]
  refine (Finset.sum_le_sum fun ω _ => ?_).trans (hmgf_eq ▸ pow_le_pow_left₀
    (Finset.sum_nonneg fun u _ => mul_nonneg (P.weight_nonneg u) (by split_ifs <;> linarith)) hmgf_single _)
  by_cases herr : (poly ω).eval a ≠ bitVal ℝ (f a)
  · rw [ite_eq_left herr, mul_comm (w ω)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by by_contra; exact herr (hmaj_ok _ (by omega)))) (hw_nn ω)
  · rw [ite_eq_right herr, mul_zero]; exact mul_nonneg (hw_nn ω) (pow_nonneg ht_pos.le _)
/-- Exact rational inequality `(8 / 9) ^ 20 < 1 / 10` certifying `ℓ = 41` error reduction. -/
theorem eight_ninths_pow_twenty_lt_one_tenth : (8 / 9 : ℝ) ^ 20 < 1 / 10 := by norm_num
/-- **`Fact 9(3)` (`1/3 → (8/9)^m`):** odd-`(2m + 1)` majority amplifies `1/3` error to `(8/9)^m`. -/
theorem sv21_fact9_3_one_third_to_eight_ninths {n : ℕ} (f : Assignment n → Bool) (m : ℕ) :
    pdegEps f ((8 / 9 : ℝ) ^ m) ≤ (2 * m + 1) * pdeg f := by
  obtain ⟨P, hPdeg, hPcomp⟩ := hasProbDeg_pdegEps f (ε := 1 / 3) (by norm_num)
  obtain ⟨Q, hQdeg, hQcomp⟩ := sv21_fact9_3_majority_markov f P m (t := 2) (by norm_num) hPcomp
  have herr : ((1 + (2 - 1) * (1 / 3 : ℝ)) ^ (2 * m + 1)) / ((2 : ℝ) ^ (m + 1)) ≤ (8 / 9 : ℝ) ^ m := by
    have hcalc : ((4 / 3 : ℝ) ^ (2 * m + 1)) / ((2 : ℝ) ^ (m + 1)) = (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ m := by
      rw [pow_add, pow_mul, pow_one, pow_add, pow_one, show (4 / 3 : ℝ) ^ 2 = 16 / 9 by norm_num,
        show ((16 / 9 : ℝ) ^ m * (4 / 3)) / (2 ^ m * 2) = ((16 / 9 : ℝ) ^ m / 2 ^ m) * (2 / 3) by ring, ← div_pow]
      norm_num; ring
    rw [show (1 + (2 - 1) * (1 / 3 : ℝ)) = 4 / 3 by norm_num, hcalc]
    nlinarith [show (0 : ℝ) ≤ (8 / 9 : ℝ) ^ m by positivity]
  exact pdegEps_le_of_hasProbDeg ⟨Q, hQdeg.trans (Nat.mul_le_mul_left _ hPdeg), Q.computes_mono hQcomp herr⟩
/-- **`Fact 9(3)` (`1/3 → 1/10` at `ℓ = 41`):** `pdeg_{1/10}(f) ≤ 41 * pdeg(f)`. -/
theorem sv21_fact9_3_one_tenth_le_41_pdeg {n : ℕ} (f : Assignment n → Bool) : pdegEps f (1 / 10) ≤ 41 * pdeg f :=
  (pdegEps_mono_err f (by positivity) eight_ninths_pow_twenty_lt_one_tenth.le).trans
    (by simpa using sv21_fact9_3_one_third_to_eight_ninths f 20)
/-- **`Fact 9(3)` (`1/3 → 1/D`):** for `D ≥ 1`, `pdeg_{1/D}(f) ≤ (12 * Nat.clog 2 D + 1) * pdeg(f)`. -/
theorem sv21_fact9_3_inv_nat {n : ℕ} (f : Assignment n → Bool) {D : ℕ} (hD : 1 ≤ D) :
    pdegEps f (1 / (D : ℝ)) ≤ (12 * Nat.clog 2 D + 1) * pdeg f := by
  let k := Nat.clog 2 D; have h1 := sv21_fact9_3_one_third_to_eight_ninths f (6 * k)
  have hpow : (8 / 9 : ℝ) ^ (6 * k) ≤ 1 / (D : ℝ) := by
    rw [pow_mul]
    have h2 : ((8 / 9 : ℝ) ^ 6) ^ k ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) (by norm_num : (8 / 9 : ℝ) ^ 6 ≤ 1 / 2) k
    have hDle : (D : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) D
    exact h2.trans (by rw [one_div_pow, one_div_le_one_div (by positivity) (by exact_mod_cast hD)]; exact hDle)
  rw [show 2 * (6 * k) + 1 = 12 * k + 1 by ring] at h1
  exact (pdegEps_mono_err f (by positivity) hpow).trans h1

/-! ## Section 3: Unconditional `Theorem 10` via `Tarui93ProbIntPolyCore` -/

private def intPolyToML {n : ℕ} : IntPolyExpr n → MLPoly n
  | .const c => MLPoly.const (c : ℝ) | .var i => MLPoly.var i
  | .add p q => (intPolyToML p).add (intPolyToML q) | .mul p q => (intPolyToML p).mul (intPolyToML q)
private theorem eval_intPolyToML {n : ℕ} (e : IntPolyExpr n) (x : Assignment n) :
    (intPolyToML e).eval x = (e.eval (boolPt x) : ℝ) := by
  induction e with
  | const c => simp [intPolyToML, IntPolyExpr.eval]
  | var i => cases h : x i <;> simp [intPolyToML, IntPolyExpr.eval, boolPt, bitVal, h]
  | add _ _ ihp ihq => simp [intPolyToML, IntPolyExpr.eval, ihp, ihq]
  | mul _ _ ihp ihq => simp [intPolyToML, IntPolyExpr.eval, ihp, ihq]
private theorem degLe_intPolyToML {n : ℕ} (e : IntPolyExpr n) : (intPolyToML e).degLe e.totalDeg := by
  induction e with
  | const _ => exact MLPoly.degLe_const _ | var i => exact MLPoly.degLe_var i
  | add _ _ ihp ihq =>
    exact MLPoly.degLe_add (MLPoly.degLe_mono ihp (le_max_left _ _)) (MLPoly.degLe_mono ihq (le_max_right _ _))
  | mul _ _ ihp ihq => exact MLPoly.degLe_mul ihp ihq
/-- Lift `Tarui93ProbIntPolyCore.ProbIntPoly n` into `ProbPoly n`. -/
noncomputable def probIntPolyToProbPoly {n : ℕ} (P : ProbIntPoly n) : ProbPoly n :=
  { supp := (allWords P.coinLen).length, weight := fun _ => 1 / (2 : ℝ) ^ P.coinLen,
    poly := fun i => intPolyToML (P.poly ((allWords P.coinLen).get i)), degBound := P.degBound,
    weight_nonneg := fun _ => by positivity,
    sum_weight := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, length_allWords]
      push_cast; exact mul_one_div_cancel (by positivity),
    deg_le := fun _ => MLPoly.degLe_mono (degLe_intPolyToML _) (P.deg_le _) }
private theorem sum_fin_list_ite {α : Type*} (l : List α) (P : α → Bool) (c : ℝ) :
    (∑ i : Fin l.length, if P (l.get i) = true then c else 0) =
      ((l.map fun a => if P a then 1 else 0).sum : ℕ) * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hsucc := Fin.sum_univ_succ (n := l.length) fun i : Fin (l.length + 1) =>
      if P ((a :: l).get i) = true then c else 0
    change (∑ i : Fin (l.length + 1), if P ((a :: l).get i) = true then c else 0) = _
    rw [hsucc]; change (if P a = true then c else 0) + (∑ i : Fin l.length, if P (l.get i) = true then c else 0) = _
    rw [ih, List.map_cons, List.sum_cons]; cases P a <;> simp [add_mul]
private theorem errProb_probIntPolyToProbPoly {n : ℕ} (P : ProbIntPoly n) (f : Assignment n → Bool)
    (x : Assignment n) : (probIntPolyToProbPoly P).errProb f x =
      (wcount P.coinLen (fun w => decide ((P.poly w).eval (boolPt x) ≠ if f x then (1 : ℤ) else 0)) : ℝ) /
      (2 : ℝ) ^ P.coinLen := by
  unfold ProbPoly.errProb probIntPolyToProbPoly; dsimp only
  let pred : List Bool → Bool := fun w => decide ((P.poly w).eval (boolPt x) ≠ if f x then (1 : ℤ) else 0)
  simp_rw [show ∀ i : Fin (allWords P.coinLen).length,
      (if (intPolyToML (P.poly ((allWords P.coinLen).get i))).eval x ≠ bitVal ℝ (f x) then
          1 / (2 : ℝ) ^ P.coinLen else 0) =
        if pred ((allWords P.coinLen).get i) = true then 1 / (2 : ℝ) ^ P.coinLen else 0 from fun i => by
    rw [eval_intPolyToML]
    have hiff : (((P.poly ((allWords P.coinLen).get i)).eval (boolPt x) : ℝ) ≠ bitVal ℝ (f x)) ↔
        ((P.poly ((allWords P.coinLen).get i)).eval (boolPt x) ≠ if f x then (1 : ℤ) else 0) := by
      cases f x <;> simp [bitVal]
    simp only [pred, hiff, decide_eq_true_eq]]
  exact (sum_fin_list_ite (allWords P.coinLen) pred (1 / (2 : ℝ) ^ P.coinLen)).trans
    (by rw [← wcount_eq_sum, mul_one_div])
/-- **`Theorem 10` (`Tarui93` `OR_m` Bridge):** `HasProbDeg (orFn m) ((7/8)^t) (t * (Nat.log 2 m + 1))`. -/
theorem sv21_thm10_tarui93_or (m t : ℕ) : HasProbDeg (orFn m) ((7 / 8 : ℝ) ^ t) (t * (Nat.log 2 m + 1)) := by
  refine ⟨probIntPolyToProbPoly (taruiOrPoly m t), le_rfl, fun x => ?_⟩
  rw [errProb_probIntPolyToProbPoly]; have htarui := (tarui93_or_poly m t).2.2.2 x
  simp_rw [show (if orFn m x = true then (1 : ℤ) else 0) = (if ∃ i : Fin m, x i = true then (1 : ℤ) else 0) by
    simp [orFn]]
  have hreal : ((8 : ℝ) ^ t) * (wcount (taruiOrPoly m t).coinLen
        (fun w => decide (((taruiOrPoly m t).poly w).eval (boolPt x) ≠
          if ∃ i, x i = true then (1 : ℤ) else 0)) : ℝ) ≤
      (7 : ℝ) ^ t * (2 : ℝ) ^ (taruiOrPoly m t).coinLen := by exact_mod_cast htarui
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
/-- Unconditional `Tarui93` `1/3`-error bound: `pdeg (orFn m) ≤ 9 * (Nat.log 2 m + 1)`. -/
theorem sv21_thm10_tarui93_or_one_third (m : ℕ) : pdeg (orFn m) ≤ 9 * (Nat.log 2 m + 1) :=
  (pdegEps_mono_err (orFn m) (by positivity) (by norm_num : (7 / 8 : ℝ) ^ 9 ≤ 1 / 3)).trans
    (pdegEps_le_of_hasProbDeg (sv21_thm10_tarui93_or m 9))
/-- Unconditional `Tarui93` `1/10`-error bound: `pdeg_{1/10}(OR_m) ≤ 18 * (Nat.log 2 m + 1)`. -/
theorem sv21_thm10_tarui93_or_one_tenth (m : ℕ) : pdegEps (orFn m) (1 / 10) ≤ 18 * (Nat.log 2 m + 1) :=
  (pdegEps_mono_err (orFn m) (by positivity) (by norm_num : (7 / 8 : ℝ) ^ 18 ≤ 1 / 10)).trans
    (pdegEps_le_of_hasProbDeg (sv21_thm10_tarui93_or m 18))
/-- De Morgan duality for `AND_m` and `OR_m`: `pdegEps (andFn m) ε = pdegEps (orFn m) ε`. -/
theorem pdegEps_andFn_eq_orFn (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : pdegEps (andFn m) ε = pdegEps (orFn m) ε := by
  have hdemorgan : andFn m = fun x => !(orFn m (fun i => xor (x i) true)) := funext fun x => by
    by_cases h : ∀ i : Fin m, x i = true
    · simp [andFn, orFn, h]
    · push Not at h; obtain ⟨i, hi⟩ := h; have hxf : x i = false := Bool.eq_false_iff.mpr hi
      rw [show andFn m x = false by simp [andFn]; exact ⟨i, hxf⟩,
        show orFn m (fun j => xor (x j) true) = true from decide_eq_true ⟨i, by simp [hxf]⟩]; rfl
  rw [hdemorgan, sv21_fact9_2_neg _ hε, sv21_fact9_2_shift (orFn m) (fun _ => true) hε]

/-! ## Section 4: Repaired `Lemma 15` (`i ∈ {0..⌈log₂ s⌉}`, `p = 13`) and `Lemma 14` -/

/-- Isolation lower bound `(1 - 1 / m) ^ (m - 1) ≥ 1 / 3` for every `m ≥ 2`. -/
theorem one_sub_inv_pow_ge_one_third {m : ℕ} (hm : 2 ≤ m) : (1 / 3 : ℝ) ≤ (1 - 1 / (m : ℝ)) ^ (m - 1) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
  have hinv : (1 - 1 / (m : ℝ))⁻¹ = 1 + 1 / ((m - 1 : ℕ) : ℝ) := by rw [hcast]; field_simp [hmpos.ne', hm1.ne']; ring
  have hle : (1 + 1 / ((m - 1 : ℕ) : ℝ)) ^ (m - 1) ≤ 3 := by
    have h2 : (1 + 1 / ((m - 1 : ℕ) : ℝ)) ^ (m - 1) ≤ (Real.exp (1 / ((m - 1 : ℕ) : ℝ))) ^ (m - 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / ((m - 1 : ℕ) : ℝ))]) _
    rw [← Real.exp_nat_mul, mul_one_div_cancel (by rw [hcast]; exact hm1.ne')] at h2; linarith [Real.exp_one_lt_d9]
  rw [← hinv, inv_pow] at hle
  have hpos : (0 : ℝ) < (1 - 1 / (m : ℝ)) ^ (m - 1) := pow_pos (by
    have : 1 / (m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm2; linarith) _
  rw [one_div_le (by norm_num) hpos]; simpa [one_div] using hle
/-- Exact rational inequality `(5 / 6) ^ 13 < 1 / 10` certifying `p = 13` trials in `Lemma 15`. -/
theorem five_sixths_pow_thirteen_lt_one_tenth : (5 / 6 : ℝ) ^ 13 < 1 / 10 := by norm_num
/-- `[SV21-E1]` Refutation witness: restricting `i ∈ {1..⌊log₂ s⌋}` misses `t = 1` and `s = 3`. -/
theorem sv21_e1_lem15_misses_t1_and_nonpow2 : (∀ i : ℕ, 1 ≤ i → ¬ (2 ^ (i - 1) < 1 ∧ 1 ≤ 2 ^ i)) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ Nat.log 2 3 → ¬ (2 ^ (i - 1) < 3 ∧ 3 ≤ 2 ^ i)) := by
  refine ⟨fun i _ h => ?_, fun i hi hle h => ?_⟩
  · have : 1 ≤ 2 ^ (i - 1) := Nat.one_le_pow _ _ (by decide); omega
  · have hlog : Nat.log 2 3 = 1 := by decide
    have hi1 : i = 1 := by omega
    subst hi1; norm_num at h
/-- Independent `p`-Bernoulli weight on alive-coordinate masks `u : Assignment s`. -/
def bernWeight {s : ℕ} (p : ℝ) (u : Assignment s) : ℝ := ∏ k : Fin s, if u k then p else 1 - p
private theorem bernWeight_nonneg {s : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (u : Assignment s) :
    0 ≤ bernWeight p u := Finset.prod_nonneg fun k _ => by cases u k <;> simp <;> linarith
private theorem sum_bernWeight {s : ℕ} (p : ℝ) : ∑ u : Assignment s, bernWeight p u = 1 := by
  unfold bernWeight; rw [← Fintype.prod_sum (fun (_ : Fin s) (b : Bool) => if b then p else 1 - p)]
  exact Finset.prod_eq_one fun _ _ => by simp
/-- Apply an alive-coordinate mask `u` as a zero-restriction to `a : Assignment s`. -/
def maskRestrict {s : ℕ} (u a : Assignment s) : Assignment s := fun k => u k && a k
private theorem sum_bernWeight_isolates {s : ℕ} (p : ℝ) (S : Finset (Fin s)) :
    (∑ u : Assignment s, if (S.filter fun k => u k = true).card = 1 then bernWeight p u else 0) =
      (S.card : ℝ) * p * (1 - p) ^ (S.card - 1) := by
  classical
  have hpart : ∀ u : Assignment s, (if (S.filter fun k => u k = true).card = 1 then bernWeight p u else 0) =
      ∑ k₀ ∈ S, if ∀ k ∈ S, u k = decide (k = k₀) then bernWeight p u else 0 := fun u => by
    have hiff : ∀ k₀ ∈ S, (∀ k ∈ S, u k = decide (k = k₀)) ↔ S.filter (fun k => u k = true) = {k₀} :=
      fun k₀ hk₀ => ⟨fun h => by
        ext k; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hkS, huk⟩ => of_decide_eq_true ((h k hkS).symm.trans huk), fun e => e ▸ ⟨hk₀, by simp [h k₀ hk₀]⟩⟩,
        fun h k hkS => by
          have hm : (k ∈ S ∧ u k = true) ↔ k = k₀ := by
            simpa [Finset.mem_filter, Finset.mem_singleton] using congrArg (k ∈ ·) h
          by_cases hk : k = k₀
          · subst hk; simp [(hm.mpr rfl).2]
          · simp [hk, Bool.eq_false_iff.mpr fun ht => hk (hm.mp ⟨hkS, ht⟩)]⟩
    by_cases h1 : (S.filter fun k => u k = true).card = 1
    · rw [ite_eq_left h1]; obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp h1
      have hk₀S : k₀ ∈ S := (Finset.mem_filter.mp (hk₀ ▸ Finset.mem_singleton_self k₀)).1
      rw [Finset.sum_eq_single k₀]
      · exact (ite_eq_left ((hiff k₀ hk₀S).mpr hk₀)).symm
      · intro k hk hne; exact ite_eq_right fun h => hne (Finset.singleton_injective (((hiff k hk).mp h).symm.trans hk₀))
      · intro h; exact (h hk₀S).elim
    · rw [ite_eq_right h1]
      exact (Finset.sum_eq_zero fun k₀ hk₀ => ite_eq_right fun h => h1 (by rw [(hiff k₀ hk₀).mp h]; simp)).symm
  simp_rw [hpart]; rw [Finset.sum_comm]
  have hsingle : ∀ k₀ ∈ S, (∑ u : Assignment s, if ∀ k ∈ S, u k = decide (k = k₀) then bernWeight p u else 0) =
      p * (1 - p) ^ (S.card - 1) := fun k₀ hk₀ => by
    let f : Fin s → Bool → ℝ := fun k b =>
      (if k ∈ S then (if b = decide (k = k₀) then 1 else 0) else 1) * (if b then p else 1 - p)
    have hrew : ∀ u : Assignment s, (if ∀ k ∈ S, u k = decide (k = k₀) then bernWeight p u else 0) =
        ∏ k : Fin s, f k (u k) := fun u => by
      by_cases hc : ∀ k ∈ S, u k = decide (k = k₀)
      · rw [ite_eq_left hc]; refine Finset.prod_congr rfl fun k _ => ?_
        by_cases hkS : k ∈ S <;> [simp [f, hkS, hc k hkS]; simp [f, hkS]]
      · rw [ite_eq_right hc]; push Not at hc; obtain ⟨k, hkS, hne⟩ := hc
        exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [f, hkS, hne])).symm
    simp_rw [hrew]; rw [← Fintype.prod_sum f]
    have hfk : ∀ k : Fin s, (∑ b : Bool, f k b) = if k = k₀ then p else if k ∈ S then 1 - p else 1 := fun k => by
      by_cases h1 : k = k₀
      · subst h1; simp [f, hk₀]
      · by_cases h2 : k ∈ S <;> simp [f, h1, h2]
    simp_rw [hfk, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k => k ∈ S)]
    rw [show Finset.univ.filter (fun k : Fin s => k ∈ S) = S by ext k; simp, ← Finset.mul_prod_erase S _ hk₀,
      ite_eq_left rfl]
    have h1 : (∏ k ∈ S.erase k₀, if k = k₀ then p else if k ∈ S then 1 - p else 1) = (1 - p) ^ (S.card - 1) := by
      rw [Finset.prod_congr rfl (g := fun _ => 1 - p) fun k hk => by
        simp [Finset.ne_of_mem_erase hk, Finset.mem_of_mem_erase hk], Finset.prod_const, Finset.card_erase_of_mem hk₀]
    have h2 : (∏ k ∈ Finset.univ.filter (fun k : Fin s => k ∉ S),
        if k = k₀ then p else if k ∈ S then 1 - p else 1) = 1 :=
      Finset.prod_eq_one fun k hk => by
        have hkS : k ∉ S := (Finset.mem_filter.mp hk).2; simp [show k ≠ k₀ from fun h => hkS (h ▸ hk₀), hkS]
    rw [h1, h2, mul_one]
  rw [Finset.sum_congr rfl hsingle, Finset.sum_const, nsmul_eq_mul, mul_assoc]
/-- Sample space of `Lemma 15`: `13` independent masks at each scale `i ∈ {0..⌈log₂ s⌉}`. -/
abbrev Lem15Sample (s : ℕ) := Fin (Nat.clog 2 s + 1) → Fin 13 → Assignment s
/-- Product probability weight on `Lem15Sample s` with `p_i = 2 ^ (-i)`. -/
noncomputable def lem15Weight (s : ℕ) (ω : Lem15Sample s) : ℝ :=
  ∏ i : Fin (Nat.clog 2 s + 1), ∏ j : Fin 13, bernWeight (1 / (2 : ℝ) ^ i.val) (ω i j)
private theorem lem15Weight_nonneg (s : ℕ) (ω : Lem15Sample s) : 0 ≤ lem15Weight s ω :=
  Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun _ _ => bernWeight_nonneg (by positivity)
    (by rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_pow i.val 2 (by decide)) _
private theorem sum_lem15Weight (s : ℕ) : ∑ ω : Lem15Sample s, lem15Weight s ω = 1 := by
  let F : Fin (Nat.clog 2 s + 1) → (Fin 13 → Assignment s) → ℝ :=
    fun i u => ∏ j : Fin 13, bernWeight (1 / (2 : ℝ) ^ i.val) (u j)
  change ∑ ω : Lem15Sample s, ∏ i, F i (ω i) = 1; rw [← Fintype.prod_sum F]
  exact Finset.prod_eq_one fun i _ => by
    change ∑ u : Fin 13 → Assignment s, ∏ j, bernWeight (1 / (2 : ℝ) ^ i.val) (u j) = 1
    rw [← Fintype.prod_sum (fun (_ : Fin 13) (v : Assignment s) => bernWeight (1 / (2 : ℝ) ^ i.val) v)]
    exact Finset.prod_eq_one fun _ _ => sum_bernWeight _
/-- **`Lemma 15` (`[SV21-E1]` Repaired, `i ∈ {0..⌈log₂ s⌉}`, `p = 13`):** `Pr[OR_ℓ(g_{i,j}(a)) ≠ OR_s(a)] ≤ 1/10`. -/
theorem sv21_lem15_or_from_zero_restrictions {s : ℕ} (g : Assignment s → Bool)
    (hg0 : g (fun _ => false) = false) (hg1 : ∀ j : Fin s, g (unitVec j) = true) :
    ∀ a : Assignment s,
      (∑ ω : Lem15Sample s, if decide (∃ i : Fin (Nat.clog 2 s + 1), ∃ j : Fin 13,
          g (maskRestrict (ω i j) a) = true) ≠ orFn s a then lem15Weight s ω else 0) ≤ 1 / 10 := by
  classical
  intro a
  by_cases ha0 : ∀ k : Fin s, a k = false
  · simp_rw [show ∀ ω : Lem15Sample s, (if decide (∃ i : Fin (Nat.clog 2 s + 1), ∃ j : Fin 13,
        g (maskRestrict (ω i j) a) = true) ≠ orFn s a then lem15Weight s ω else 0) = 0 from fun ω =>
      ite_eq_right (not_not.mpr <| by
        rw [show orFn s a = false by simp [orFn, ha0]]
        exact decide_eq_false fun ⟨i, j, hij⟩ => Bool.false_ne_true <| by
          rwa [show maskRestrict (ω i j) a = fun _ => false from funext fun k => by simp [maskRestrict, ha0 k],
            hg0] at hij)]; norm_num
  · push Not at ha0; let S : Finset (Fin s) := Finset.univ.filter fun k => a k = true
    have hSne : S.Nonempty := by
      obtain ⟨k₀, hk₀⟩ := ha0
      exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hk₀⟩⟩
    have hor1 : orFn s a = true := by
      obtain ⟨k₀, hk₀⟩ := hSne; exact decide_eq_true ⟨k₀, (Finset.mem_filter.mp hk₀).2⟩
    let i₀ : Fin (Nat.clog 2 s + 1) :=
      ⟨Nat.clog 2 S.card, Nat.lt_succ_of_le (Nat.clog_mono_right 2 (by simpa using Finset.card_le_univ S))⟩
    let p₀ : ℝ := 1 / (2 : ℝ) ^ i₀.val
    let badU : Assignment s → Prop := fun u => (S.filter fun k => u k = true).card ≠ 1
    have hpt : ∀ ω : Lem15Sample s, (if decide (∃ i, ∃ j, g (maskRestrict (ω i j) a) = true) ≠ orFn s a
        then lem15Weight s ω else 0) ≤ (if ∀ j : Fin 13, badU (ω i₀ j) then lem15Weight s ω else 0) := fun ω => by
      by_cases herr : decide (∃ i, ∃ j, g (maskRestrict (ω i j) a) = true) ≠ orFn s a
      · rw [ite_eq_left herr, ite_eq_left fun j hiso => herr ?_]
        rw [hor1]; refine decide_eq_true ⟨i₀, j, ?_⟩; obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hiso
        rw [show maskRestrict (ω i₀ j) a = unitVec k₀ from funext fun k => by
          have hiff : (k ∈ S ∧ ω i₀ j k = true) ↔ k = k₀ := by
            simpa [Finset.mem_filter, Finset.mem_singleton] using congrArg (k ∈ ·) hk₀
          by_cases hk : k = k₀
          · subst hk; simp [maskRestrict, unitVec, (Finset.mem_filter.mp (hiff.mpr rfl).1).2, (hiff.mpr rfl).2]
          · simp only [maskRestrict, unitVec, decide_eq_false hk]
            cases hu : ω i₀ j k <;> cases ha' : a k <;> try rfl
            exact (hk (hiff.mp ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩, hu⟩)).elim]; exact hg1 k₀
      · rw [ite_eq_right herr]; by_cases h : ∀ j : Fin 13, badU (ω i₀ j) <;> simp [h, lem15Weight_nonneg s ω]
    have hbad_eq : (∑ ω : Lem15Sample s, if ∀ j : Fin 13, badU (ω i₀ j) then lem15Weight s ω else 0) =
        (1 - (S.card : ℝ) * p₀ * (1 - p₀) ^ (S.card - 1)) ^ 13 := by
      let wi : Fin (Nat.clog 2 s + 1) → (Fin 13 → Assignment s) → ℝ :=
        fun i v => ∏ j : Fin 13, bernWeight (1 / (2 : ℝ) ^ i.val) (v j)
      have hwi : ∀ i, ∑ v, wi i v = 1 := fun i => by
        rw [← Fintype.prod_sum (fun (_ : Fin 13) u => bernWeight (1 / (2 : ℝ) ^ i.val) u)]
        exact Finset.prod_eq_one fun _ _ => sum_bernWeight _
      let ind : (Fin 13 → Assignment s) → ℝ := fun v => if ∀ j : Fin 13, badU (v j) then 1 else 0
      rw [Finset.sum_congr rfl (g := fun ω => ind (ω i₀) * ∏ i, wi i (ω i)) fun ω _ => by
        unfold lem15Weight; dsimp only [ind, wi]
        by_cases h : ∀ j : Fin 13, badU (ω i₀ j)
        · rw [ite_eq_left h, ite_eq_left h]; ring
        · rw [ite_eq_right h, ite_eq_right h]; ring, sum_pi_prod_single wi hwi i₀ ind]
      rw [Finset.sum_congr rfl (g := fun v => ∏ j : Fin 13, if badU (v j) then bernWeight p₀ (v j) else 0) fun v _ => by
        dsimp only [ind, wi, p₀]; by_cases hall : ∀ j : Fin 13, badU (v j)
        · rw [ite_eq_left hall, one_mul]; exact Finset.prod_congr rfl fun j _ => (ite_eq_left (hall j)).symm
        · rw [ite_eq_right hall, zero_mul]; push Not at hall; obtain ⟨j₀, hj₀⟩ := hall
          exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hj₀)).symm,
        ← Fintype.prod_sum (fun (_ : Fin 13) u => if badU u then bernWeight p₀ u else 0),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]; congr 1
      have hcomp : (∑ u : Assignment s, if badU u then bernWeight p₀ u else 0) +
          (∑ u : Assignment s, if (S.filter fun k => u k = true).card = 1 then bernWeight p₀ u else 0) = 1 := by
        rw [← Finset.sum_add_distrib, ← sum_bernWeight p₀]
        exact sum_congr rfl fun u _ => by by_cases h1 : (S.filter fun k => u k = true).card = 1 <;> simp [badU, h1]
      rw [sum_bernWeight_isolates p₀ S] at hcomp; linarith
    refine (Finset.sum_le_sum fun ω _ => hpt ω).trans (hbad_eq ▸ ?_)
    have hp_le1 : p₀ ≤ 1 := by
      dsimp only [p₀]; rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_pow i₀.val 2 (by decide)
    have hnn : 0 ≤ 1 - (S.card : ℝ) * p₀ * (1 - p₀) ^ (S.card - 1) := by
      have hle : (S.card : ℝ) * p₀ * (1 - p₀) ^ (S.card - 1) ≤ 1 := by
        rw [← sum_bernWeight_isolates p₀ S, ← sum_bernWeight p₀]; exact Finset.sum_le_sum fun u _ => by
          by_cases h : (S.filter fun k => u k = true).card = 1 <;> simp [h, bernWeight_nonneg (by positivity) hp_le1 u]
      linarith
    by_cases hS1 : S.card = 1
    · have hi0 : i₀.val = 0 := by change Nat.clog 2 S.card = 0; rw [hS1]; simp
      rw [hS1]; simp only [p₀, hi0]; norm_num
    · have hS2 : 2 ≤ S.card := by have := Finset.card_pos.mpr hSne; omega
      have hi_pos : 1 ≤ i₀.val := by
        by_contra h0; have hz : Nat.clog 2 S.card = 0 := by change ¬ 1 ≤ Nat.clog 2 S.card at h0; omega
        have hle := Nat.le_pow_clog (by decide : 1 < 2) S.card; rw [hz] at hle; omega
      have hm : 2 ≤ 2 ^ i₀.val := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hi_pos
      have hlo : 2 ^ (i₀.val - 1) < S.card := Nat.pow_pred_clog_lt_self (by decide) (by omega)
      have hhi : S.card ≤ 2 ^ i₀.val := Nat.le_pow_clog (by decide) S.card
      have hhalf : (1 / 2 : ℝ) ≤ (S.card : ℝ) * p₀ := by
        dsimp only [p₀]; rw [mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity), one_mul]
        have h2 : 2 ^ i₀.val = 2 * 2 ^ (i₀.val - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hi_pos, pow_succ']
        exact_mod_cast (by omega : 2 ^ i₀.val ≤ S.card * 2)
      have hpow_ge : (1 / 3 : ℝ) ≤ (1 - p₀) ^ (S.card - 1) := by
        have hcast : ((2 ^ i₀.val : ℕ) : ℝ) = (2 : ℝ) ^ i₀.val := by push_cast; rfl
        have h13 : (1 / 3 : ℝ) ≤ (1 - p₀) ^ (2 ^ i₀.val - 1) := by
          simpa only [p₀, hcast] using one_sub_inv_pow_ge_one_third hm
        exact h13.trans (pow_le_pow_of_le_one (by linarith) (by linarith [show (0 : ℝ) ≤ p₀ by positivity])
          (Nat.sub_le_sub_right hhi 1))
      have h16 := (by norm_num : (1 / 6 : ℝ) = 1 / 2 * (1 / 3)) ▸ mul_le_mul hhalf hpow_ge (by norm_num) (by positivity)
      exact (pow_le_pow_left₀ hnn (by linarith) 13).trans five_sixths_pow_thirteen_lt_one_tenth.le
/-- **`Lemma 14` (Sensitivity-to-`OR_s` Reduction):** `pdeg(OR_s) ≤ O((log log s)^2) * pdeg(f)` when `s(f) ≥ s`. -/
theorem sv21_lem14_or_pdeg_le_sens {n s : ℕ} (f : Assignment n → Bool) (hs : ∃ a : Assignment n, s ≤ sensAt f a) :
    let ℓ := 13 * (Nat.clog 2 s + 1)
    pdeg (orFn s) ≤ 18 * (Nat.log 2 ℓ + 1) * (12 * Nat.clog 2 (10 * ℓ) + 1) * pdeg f := by
  classical
  intro ℓ; obtain ⟨a, ha⟩ := hs
  let f1 : Assignment n → Bool := fun x =>
    if f a then !(f (fun i => xor (x i) (a i))) else f (fun i => xor (x i) (a i))
  have hf1_deg : pdeg f1 ≤ pdeg f := by
    unfold pdeg; cases hfa : f a
    · simpa [f1, hfa] using (sv21_fact9_2_shift f a (by norm_num)).le
    · simp only [f1, hfa, ↓reduceIte]; rw [sv21_fact9_2_neg _ (by norm_num), sv21_fact9_2_shift f a (by norm_num)]
  obtain ⟨Ssub, hSsub, hScard⟩ := Finset.exists_subset_card_eq ha
  let e : Fin s ≃ Ssub := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let σ : Fin n → Sum (Fin s) Bool := fun i => if h : i ∈ Ssub then .inl (e.symm ⟨i, h⟩) else .inr false
  let g : Assignment s → Bool := fun x => f1 (fun i => match σ i with | .inl j => x j | .inr b => b)
  have hg_deg : pdeg g ≤ pdeg f := (sv21_fact9_2_restrict f1 σ (by norm_num)).trans hf1_deg
  have hg0 : g (fun _ => false) = false := by
    have harg : (fun i : Fin n => xor (match σ i with | .inl _ => false | .inr b => b) (a i)) = a :=
      funext fun i => by dsimp only [σ]; split_ifs <;> cases a i <;> rfl
    dsimp only [g, f1]; rw [harg]; cases f a <;> rfl
  have hg1 : ∀ j : Fin s, g (unitVec j) = true := fun j => by
    let idx : Fin n := (e j).val; have hidxS : idx ∈ Ssub := (e j).property
    have hidxSens : f (flipBit a idx) ≠ f a := (Finset.mem_filter.mp (hSsub hidxS)).2
    have harg : (fun i : Fin n => xor (match σ i with | .inl k => unitVec j k | .inr b => b) (a i)) =
        flipBit a idx := funext fun i => by
      by_cases hi : i = idx
      · subst hi; have hσ : σ idx = .inl j := by
          dsimp only [σ]; rw [dite_eq_left hidxS]; exact congrArg Sum.inl ((Equiv.symm_apply_eq e).mpr rfl)
        rw [hσ, flipBit_self]; simp only [unitVec]; cases a idx <;> rfl
      · rw [flipBit_ne_coord a hi]; dsimp only [σ]; split_ifs with hmem
        · have hne : e.symm ⟨i, hmem⟩ ≠ j := fun heq => hi (congrArg Subtype.val ((Equiv.symm_apply_eq e).mp heq))
          simp only [unitVec, decide_eq_false hne]; cases a i <;> rfl
        · cases a i <;> rfl
    dsimp only [g, f1]; rw [harg]
    cases hfa : f a <;> rw [hfa] at hidxSens <;>
      [simp [Bool.eq_true_of_not_eq_false hidxSens]; simp [Bool.eq_false_iff.mpr hidxSens]]
  let idxEquiv : Fin ℓ ≃ Fin (Nat.clog 2 s + 1) × Fin 13 :=
    (finProdFinEquiv (m := 13) (n := Nat.clog 2 s + 1)).symm.trans (Equiv.prodComm _ _)
  let dO : ℕ := 18 * (Nat.log 2 ℓ + 1); let dG : ℕ := (12 * Nat.clog 2 (10 * ℓ) + 1) * pdeg f
  have hper_ω : ∀ ω : Lem15Sample s, HasProbDeg (fun x : Assignment s =>
      orFn ℓ (fun u : Fin ℓ => g (maskRestrict (ω (idxEquiv u).1 (idxEquiv u).2) x)))
      (1 / 10 + 1 / 10) (dO * dG) := fun ω => by
    obtain ⟨O, hOdeg, hOcomp⟩ := hasProbDeg_pdegEps (orFn ℓ) (ε := 1 / 10) (by norm_num)
    let gu : Fin ℓ → Assignment s → Bool := fun u x => g (maskRestrict (ω (idxEquiv u).1 (idxEquiv u).2) x)
    have hgu_has : ∀ u : Fin ℓ, HasProbDeg (gu u) (1 / (10 * ℓ : ℝ)) dG := fun u => by
      let σu : Fin s → Sum (Fin s) Bool := fun k => if ω (idxEquiv u).1 (idxEquiv u).2 k then .inl k else .inr false
      have hgu_pdeg : pdeg (gu u) ≤ pdeg g := by
        rw [show gu u = fun x => g (fun k => match σu k with | .inl j => x j | .inr b => b) from
          funext fun x => congrArg g (funext fun k => by
            dsimp only [σu, maskRestrict]; cases ω (idxEquiv u).1 (idxEquiv u).2 k <;> simp)]
        exact sv21_fact9_2_restrict g σu (by norm_num)
      obtain ⟨Q, hQdeg, hQcomp⟩ := hasProbDeg_pdegEps (gu u) (ε := 1 / ((10 * ℓ : ℕ) : ℝ)) (by positivity)
      exact ⟨Q, hQdeg.trans ((sv21_fact9_3_inv_nat (gu u) (by dsimp only [ℓ]; omega : 1 ≤ 10 * ℓ)).trans
        (Nat.mul_le_mul_left _ (hgu_pdeg.trans hg_deg))), by simpa using hQcomp⟩
    choose Q hQdeg hQcomp using hgu_has
    obtain ⟨R, hRdeg, hRcomp⟩ := sv21_fact9_4_comp (orFn ℓ) gu O Q (1 / 10)
      (fun _ => 1 / (10 * ℓ : ℝ)) dG hOcomp hQcomp hQdeg
    have hsumδ : (∑ _u : Fin ℓ, (1 / (10 * ℓ : ℝ))) = 1 / 10 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [show (ℓ : ℝ) ≠ 0 by exact_mod_cast (show ℓ ≠ 0 by dsimp only [ℓ]; omega)]
    rw [hsumδ] at hRcomp
    exact ⟨R, hRdeg.trans (Nat.mul_le_mul_right dG (hOdeg.trans (sv21_thm10_tarui93_or_one_tenth ℓ))), hRcomp⟩
  choose Rω hRdeg hRcomp using hper_ω
  let Ω := Σ ω : Lem15Sample s, Fin (Rω ω).supp
  let w : Ω → ℝ := fun x => lem15Weight s x.1 * (Rω x.1).weight x.2
  have hw_nn : ∀ x : Ω, 0 ≤ w x := fun x => mul_nonneg (lem15Weight_nonneg s x.1) ((Rω x.1).weight_nonneg x.2)
  have hw_sum : ∑ x : Ω, w x = 1 := by
    rw [Fintype.sum_sigma]; simp_rw [w, ← Finset.mul_sum, (Rω _).sum_weight, mul_one]; exact sum_lem15Weight s
  refine pdegEps_le_of_hasProbDeg ⟨ProbPoly.ofFintype w (fun x => (Rω x.1).poly x.2) (dO * dG) hw_nn hw_sum
    (fun x => MLPoly.degLe_mono ((Rω x.1).deg_le x.2) (hRdeg x.1)),
    by change dO * dG ≤ _; dsimp only [dO, dG]; exact le_of_eq (by ring), fun x => ?_⟩
  rw [ProbPoly.errProb_ofFintype, Fintype.sum_sigma]
  let target : Lem15Sample s → Bool := fun ω =>
    orFn ℓ (fun u : Fin ℓ => g (maskRestrict (ω (idxEquiv u).1 (idxEquiv u).2) x))
  have htarget_eq : ∀ ω : Lem15Sample s, target ω = decide (∃ i : Fin (Nat.clog 2 s + 1),
      ∃ j : Fin 13, g (maskRestrict (ω i j) x) = true) := fun ω => by
    simp only [target, orFn]; congr 1; apply propext
    exact ⟨fun ⟨u, hu⟩ => ⟨(idxEquiv u).1, (idxEquiv u).2, hu⟩,
      fun ⟨i, j, hij⟩ => ⟨idxEquiv.symm (i, j), by simpa using hij⟩⟩
  have hinner : ∀ ω : Lem15Sample s, (∑ u : Fin (Rω ω).supp,
      if ((Rω ω).poly u).eval x ≠ bitVal ℝ (orFn s x) then w ⟨ω, u⟩ else 0) ≤
      (if target ω ≠ orFn s x then lem15Weight s ω else 0) + lem15Weight s ω * (1 / 10 + 1 / 10) := fun ω => by
    by_cases hmatch : target ω = orFn s x
    · rw [ite_eq_right (not_not.mpr hmatch), zero_add]
      have hrew : (∑ u : Fin (Rω ω).supp, if ((Rω ω).poly u).eval x ≠ bitVal ℝ (orFn s x) then w ⟨ω, u⟩ else 0) =
          lem15Weight s ω * (Rω ω).errProb (fun z =>
            orFn ℓ (fun u : Fin ℓ => g (maskRestrict (ω (idxEquiv u).1 (idxEquiv u).2) z))) x := by
        dsimp only [w, ProbPoly.errProb]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by rw [← hmatch]; split_ifs <;> ring
      rw [hrew]; exact mul_le_mul_of_nonneg_left (hRcomp ω x) (lem15Weight_nonneg s ω)
    · rw [ite_eq_left hmatch]
      have hstep : (∑ u : Fin (Rω ω).supp, if ((Rω ω).poly u).eval x ≠ bitVal ℝ (orFn s x) then w ⟨ω, u⟩ else 0) ≤
          ∑ u : Fin (Rω ω).supp, w ⟨ω, u⟩ := Finset.sum_le_sum fun u _ => by
        by_cases h : ((Rω ω).poly u).eval x ≠ bitVal ℝ (orFn s x) <;> simp [h, hw_nn _]
      have htot : (∑ u : Fin (Rω ω).supp, w ⟨ω, u⟩) = lem15Weight s ω := by
        dsimp only [w]; rw [← Finset.mul_sum, (Rω ω).sum_weight, mul_one]
      linarith [mul_nonneg (lem15Weight_nonneg s ω) (by norm_num : (0 : ℝ) ≤ 1 / 10 + 1 / 10)]
  refine (Finset.sum_le_sum fun ω _ => hinner ω).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_lem15Weight s, one_mul]
  linarith [show (∑ ω, if target ω ≠ orFn s x then lem15Weight s ω else 0) ≤ 1 / 10 by
    simpa only [htarget_eq] using sv21_lem15_or_from_zero_restrictions g hg0 hg1 x]
end PNP.SV21ProbDegreeAndSensitivityORCore
