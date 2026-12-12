/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BHMS18HyperplaneCoveringAndORUpperCore
import PNP.MZ13DecisionTreeRegularityCore
/-!
# Alon–Füredi Non-Zero Lemma, Boolean Littlewood–Offord, & `(0, *)`-Restrictions (`BHMS18`)
Formalizes Section 2.2 and Section 4 foundations of Siddharth Bhandari, Prahladh Harsha,
Tulasimohan Molli, and Srikanth Srinivasan, *"On the Probabilistic Degree of OR over the Reals"*,
*FSTTCS 2018*, LIPIcs 122, 5:1–5:12 (`doi:10.4230/LIPIcs.FSTTCS.2018.5`) / *Random Structures &
Algorithms* **59**(1):53–67, 2021 (`doi:10.1002/rsa.20991`) / `arXiv:1812.01982v2`
(`doi:10.48550/arXiv.1812.01982`):
1. Coordinate-difference degree `IsCubeDegLe` and inductive Alon–Füredi (`Lemma 2.5`).
2. `{0, 1} ↔ {-1, +1}` Littlewood–Offord (`Lemma 2.6`) and fiber-conditioned anti-concentration.
3. `(0, *)`-restrictions (`Definitions 4.1–4.3`), `μ_p = μ_{1/2} ∘ ρ_{2p}`, and `Claim 4.4`.
-/
set_option autoImplicit false
namespace PNP.BHMS18AlonFurediAndLittlewoodOffordCore
open scoped BigOperators
open PNP.NisanZuckermanExtractorCore PNP.MZ13RegularPTFAndInvarianceCore
open PNP.MZ13DecisionTreeRegularityCore PNP.PaturiSymApprox PNP.BHMS18HyperplaneCoveringAndORUpperCore
/-! ## Section 1: Boolean-Cube Multilinear Degree & Inductive Alon–Füredi (`Lemma 2.5`) -/
/-- Inductive multilinear degree `≤ d` predicate on Boolean-cube functions `(Fin n → Bool) → ℝ`. -/
def IsCubeDegLe : ∀ {n : ℕ}, ((Fin n → Bool) → ℝ) → ℕ → Prop
  | 0, _, _ => True
  | _ + 1, f, 0 => IsCubeDegLe (fun y => f (Fin.cons false y)) 0 ∧
      ∀ y, f (Fin.cons true y) = f (Fin.cons false y)
  | _ + 1, f, d + 1 => IsCubeDegLe (fun y => f (Fin.cons false y)) (d + 1) ∧
      IsCubeDegLe (fun y => f (Fin.cons true y) - f (Fin.cons false y)) d
/-- Constant functions on `{0, 1}^n` have `IsCubeDegLe _ d` for every `d`. -/
theorem IsCubeDegLe.const {n : ℕ} (c : ℝ) (d : ℕ) : IsCubeDegLe (fun _ : Fin n → Bool => c) d := by
  induction n generalizing c d with
  | zero => trivial
  | succ n ih =>
    cases d with
    | zero => exact ⟨ih c 0, fun _ => rfl⟩
    | succ d => exact ⟨ih c (d + 1), by dsimp only; simpa [sub_self] using ih 0 d⟩
/-- Monotonicity of `IsCubeDegLe f d` in `d`. -/
theorem IsCubeDegLe.mono {n : ℕ} {f : (Fin n → Bool) → ℝ} {d₁ d₂ : ℕ}
    (hf : IsCubeDegLe f d₁) (hd : d₁ ≤ d₂) : IsCubeDegLe f d₂ := by
  induction n generalizing d₁ d₂ with
  | zero => trivial
  | succ n ih =>
    cases d₁ with
    | zero =>
      rcases hf with ⟨hf0, hfeq⟩
      cases d₂ with
      | zero => exact ⟨hf0, hfeq⟩
      | succ d₂ =>
        refine ⟨ih hf0 (Nat.zero_le _), ?_⟩
        simpa [hfeq, sub_self] using IsCubeDegLe.const (n := n) 0 d₂
    | succ d₁ =>
      cases d₂ with
      | zero => omega
      | succ d₂ => exact ⟨ih hf.1 (by omega), ih hf.2 (by omega)⟩
/-- Scalar multiplication preserves `IsCubeDegLe`. -/
theorem IsCubeDegLe.smul {n : ℕ} (c : ℝ) {f : (Fin n → Bool) → ℝ} {d : ℕ} (hf : IsCubeDegLe f d) :
    IsCubeDegLe (fun x => c * f x) d := by
  induction n generalizing d with
  | zero => trivial
  | succ n ih =>
    cases d with
    | zero => exact ⟨ih hf.1, fun y => by dsimp only; rw [hf.2 y]⟩
    | succ d => exact ⟨ih hf.1, by dsimp only; simpa [mul_sub] using ih hf.2⟩
/-- Negation preserves `IsCubeDegLe`. -/
theorem IsCubeDegLe.neg {n : ℕ} {f : (Fin n → Bool) → ℝ} {d : ℕ} (hf : IsCubeDegLe f d) :
    IsCubeDegLe (fun x => -f x) d := by simpa using hf.smul (-1)
/-- Pointwise addition preserves `IsCubeDegLe`. -/
theorem IsCubeDegLe.add {n : ℕ} {f g : (Fin n → Bool) → ℝ} {d : ℕ}
    (hf : IsCubeDegLe f d) (hg : IsCubeDegLe g d) : IsCubeDegLe (fun x => f x + g x) d := by
  induction n generalizing d with
  | zero => trivial
  | succ n ih =>
    cases d with
    | zero => exact ⟨ih hf.1 hg.1, fun y => by dsimp only; rw [hf.2 y, hg.2 y]⟩
    | succ d =>
      refine ⟨ih hf.1 hg.1, ?_⟩
      dsimp only
      have heq : (fun y => (f (Fin.cons true y) + g (Fin.cons true y)) -
          (f (Fin.cons false y) + g (Fin.cons false y))) =
          (fun y => (f (Fin.cons true y) - f (Fin.cons false y)) +
            (g (Fin.cons true y) - g (Fin.cons false y))) := by funext y; ring
      rw [heq]; exact ih hf.2 hg.2
/-- Restricting the head coordinate to `true` preserves `IsCubeDegLe`. -/
theorem IsCubeDegLe.cons_true {n : ℕ} {f : (Fin (n + 1) → Bool) → ℝ} {d : ℕ} (hf : IsCubeDegLe f d) :
    IsCubeDegLe (fun y => f (Fin.cons true y)) d := by
  cases d with
  | zero =>
    have heq : (fun y => f (Fin.cons true y)) = (fun y => f (Fin.cons false y)) := funext hf.2
    rw [heq]; exact hf.1
  | succ d =>
    have heq : (fun y => f (Fin.cons true y)) =
        (fun y => f (Fin.cons false y) + (f (Fin.cons true y) - f (Fin.cons false y))) := by
      funext y; ring
    rw [heq]; exact hf.1.add (hf.2.mono (Nat.le_succ d))
/-- Pointwise multiplication adds `IsCubeDegLe` bounds (`x_i^2 = x_i` on `{0, 1}^n`). -/
theorem IsCubeDegLe.mul {n : ℕ} {f g : (Fin n → Bool) → ℝ} {d₁ d₂ : ℕ}
    (hf : IsCubeDegLe f d₁) (hg : IsCubeDegLe g d₂) : IsCubeDegLe (fun x => f x * g x) (d₁ + d₂) := by
  induction n generalizing d₁ d₂ with
  | zero => trivial
  | succ n ih =>
    cases d₁ with
    | zero =>
      cases d₂ with
      | zero => exact ⟨ih hf.1 hg.1, fun y => by dsimp only; rw [hf.2 y, hg.2 y]⟩
      | succ d₂ =>
        suffices h : IsCubeDegLe (fun x => f x * g x) (d₂ + 1) by
          simpa only [Nat.zero_add] using h
        refine ⟨by simpa using ih hf.1 hg.1, ?_⟩
        dsimp only
        have heq : (fun y => f (Fin.cons true y) * g (Fin.cons true y) -
            f (Fin.cons false y) * g (Fin.cons false y)) =
            (fun y => f (Fin.cons false y) * (g (Fin.cons true y) - g (Fin.cons false y))) := by
          funext y; rw [hf.2 y]; ring
        rw [heq]; simpa using ih hf.1 hg.2
    | succ d₁ =>
      cases d₂ with
      | zero =>
        refine ⟨by simpa using ih hf.1 hg.1, ?_⟩
        dsimp only
        have heq : (fun y => f (Fin.cons true y) * g (Fin.cons true y) -
            f (Fin.cons false y) * g (Fin.cons false y)) =
            (fun y => (f (Fin.cons true y) - f (Fin.cons false y)) * g (Fin.cons false y)) := by
          funext y; rw [hg.2 y]; ring
        rw [heq]; simpa using ih hf.2 hg.1
      | succ d₂ =>
        have hsum : d₁ + 1 + (d₂ + 1) = (d₁ + d₂ + 1) + 1 := by omega
        rw [hsum]; refine ⟨by simpa [hsum] using ih hf.1 hg.1, ?_⟩
        dsimp only
        have heq : (fun y => f (Fin.cons true y) * g (Fin.cons true y) -
            f (Fin.cons false y) * g (Fin.cons false y)) =
            (fun y => f (Fin.cons false y) * (g (Fin.cons true y) - g (Fin.cons false y)) +
              (f (Fin.cons true y) - f (Fin.cons false y)) * g (Fin.cons true y)) := by
          funext y; ring
        rw [heq]
        have h1 : IsCubeDegLe (fun y => f (Fin.cons false y) *
            (g (Fin.cons true y) - g (Fin.cons false y))) (d₁ + d₂ + 1) :=
          (ih hf.1 hg.2).mono (by omega)
        have h2 : IsCubeDegLe (fun y => (f (Fin.cons true y) - f (Fin.cons false y)) *
            g (Fin.cons true y)) (d₁ + d₂ + 1) :=
          (ih hf.2 hg.cons_true).mono (by omega)
        exact h1.add h2
/-- Single Boolean coordinate `x ↦ boolVec x i` has `IsCubeDegLe _ 1`. -/
theorem IsCubeDegLe.coord {n : ℕ} (i : Fin n) : IsCubeDegLe (fun x => boolVec x i) 1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨?_, ?_⟩
      · simpa [boolVec] using IsCubeDegLe.const (n := n) 0 1
      · simpa [boolVec] using IsCubeDegLe.const (n := n) 1 0
    · refine ⟨ih j, ?_⟩
      simpa [boolVec] using IsCubeDegLe.const (n := n) 0 0
/-- Finite sums preserve `IsCubeDegLe`. -/
theorem IsCubeDegLe.finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → (Fin n → Bool) → ℝ)
    {d : ℕ} (hF : ∀ a ∈ s, IsCubeDegLe (F a) d) : IsCubeDegLe (fun x => ∑ a ∈ s, F a x) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsCubeDegLe.const 0 d
  | @insert a s ha ih =>
    have heq : (fun x => ∑ b ∈ insert a s, F b x) = (fun x => F a x + ∑ b ∈ s, F b x) := by
      funext x; exact Finset.sum_insert ha
    rw [heq]; exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))
/-- Finite products sum `IsCubeDegLe` bounds. -/
theorem IsCubeDegLe.finset_prod {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → (Fin n → Bool) → ℝ)
    (D : ι → ℕ) (hF : ∀ a ∈ s, IsCubeDegLe (F a) (D a)) :
    IsCubeDegLe (fun x => ∏ a ∈ s, F a x) (∑ a ∈ s, D a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsCubeDegLe.const 1 0
  | @insert a s ha ih =>
    have heq : (fun x => ∏ b ∈ insert a s, F b x) = (fun x => F a x * ∏ b ∈ s, F b x) := by
      funext x; exact Finset.prod_insert ha
    rw [heq, Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))
/-- Powers `f ^ e` multiply `IsCubeDegLe` by `e`. -/
theorem IsCubeDegLe.pow {n : ℕ} {f : (Fin n → Bool) → ℝ} {d : ℕ} (hf : IsCubeDegLe f d) (e : ℕ) :
    IsCubeDegLe (fun x => f x ^ e) (e * d) := by
  induction e with
  | zero => simpa using IsCubeDegLe.const 1 0
  | succ e ih =>
    have heq : (fun x => f x ^ (e + 1)) = (fun x => f x * f x ^ e) := by funext x; rw [pow_succ']
    rw [heq, show (e + 1) * d = d + e * d by ring]; exact hf.mul ih
/-- Every `Q : MvPolynomial (Fin n) ℝ` evaluates on `{0, 1}^n` to a function with `IsCubeDegLe _ Q.totalDegree`. -/
theorem IsCubeDegLe.of_mvPolynomial {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) :
    IsCubeDegLe (fun x => MvPolynomial.eval (boolVec x) Q) Q.totalDegree := by
  have hexp : (fun x : Fin n → Bool => MvPolynomial.eval (boolVec x) Q) =
      (fun x => ∑ m ∈ Q.support, Q.coeff m * ∏ i : Fin n, (boolVec x i) ^ (m i)) := by
    funext x; simp [MvPolynomial.eval_eq']
  rw [hexp]
  refine IsCubeDegLe.finset_sum Q.support _ fun m hm => IsCubeDegLe.smul (Q.coeff m) ?_
  have hprod := IsCubeDegLe.finset_prod (Finset.univ : Finset (Fin n))
    (fun i x => (boolVec x i) ^ (m i)) (fun i => m i * 1)
    (fun i _ => (IsCubeDegLe.coord i).pow (m i))
  refine hprod.mono ?_
  simp only [mul_one]
  have hsum : (∑ i : Fin n, m i) = m.sum (fun _ e => e) :=
    (Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)).symm
  rw [hsum]; exact MvPolynomial.le_totalDegree hm
/-- Uniform-cube head/tail probability decomposition on `Fin (n + 1) → Bool`. -/
theorem probEventR_unifDist_succ {n : ℕ} (E : (Fin (n + 1) → Bool) → Bool) :
    probEventR (unifDist (Fin (n + 1) → Bool)) E =
      (probEventR (unifDist (Fin n → Bool)) (fun y => E (Fin.cons false y)) +
       probEventR (unifDist (Fin n → Bool)) (fun y => E (Fin.cons true y))) / 2 := by
  let ec : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun bs => Fin.cons bs.1 bs.2, invFun := fun s => (s 0, Fin.tail s)
      left_inv := fun ⟨b, s⟩ => Prod.ext (Fin.cons_zero (α := fun _ => Bool) b s)
        (funext fun i => Fin.cons_succ (α := fun _ => Bool) b s i)
      right_inv := fun s => Fin.cons_self_tail s }
  rw [probEventR_eq_expectR, probEventR_eq_expectR, probEventR_eq_expectR,
    expectR_unifDist, expectR_unifDist, expectR_unifDist]
  have hcard : (Fintype.card (Fin (n + 1) → Bool) : ℝ) = 2 * (Fintype.card (Fin n → Bool) : ℝ) := by
    simp [Fintype.card_pi, pow_succ']
  rw [← Equiv.sum_comp ec, Fintype.sum_prod_type, Fintype.sum_bool, hcard]
  have hec : ∀ b y, ec (b, y) = Fin.cons b y := fun _ _ => rfl
  simp_rw [hec]; ring
/-- **Inductive Alon–Füredi Non-Zero Lemma on `IsCubeDegLe` (`Lemma 2.5` Core):** Any `f : (Fin n → Bool) → ℝ` with
`IsCubeDegLe f d` and `∃ x, f x ≠ 0` satisfies `Pr_{x ~ U_n}[f x ≠ 0] ≥ 1 / 2^d`. -/
theorem alon_furedi_isCubeDegLe {n d : ℕ} {f : (Fin n → Bool) → ℝ}
    (hdeg : IsCubeDegLe f d) (hnz : ∃ x, f x ≠ 0) :
    letI := Classical.decEq ℝ
    (1 / (2 : ℝ) ^ d) ≤ probEventR (unifDist (Fin n → Bool)) (fun x => decide (f x ≠ 0)) := by
  classical
  induction n generalizing d with
  | zero =>
    rcases hnz with ⟨x₀, hx₀⟩
    have hall : ∀ x : Fin 0 → Bool, f x ≠ 0 := fun x => by
      rw [Subsingleton.elim x x₀]; exact hx₀
    have hp1 : probEventR (unifDist (Fin 0 → Bool)) (fun x => decide (f x ≠ 0)) = 1 := by
      rw [probEventR_eq_expectR, expectR_unifDist]; simp [hall]
    rw [hp1, div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  | succ n ih =>
    let f₀ : (Fin n → Bool) → ℝ := fun y => f (Fin.cons false y)
    let f₁ : (Fin n → Bool) → ℝ := fun y => f (Fin.cons true y)
    rw [probEventR_unifDist_succ]
    change (1 / (2 : ℝ) ^ d) ≤
      (probEventR (unifDist (Fin n → Bool)) (fun y => decide (f₀ y ≠ 0)) +
       probEventR (unifDist (Fin n → Bool)) (fun y => decide (f₁ y ≠ 0))) / 2
    have hnn : ∀ E : (Fin n → Bool) → Bool, 0 ≤ probEventR (unifDist (Fin n → Bool)) E := fun E => by
      rw [probEventR_eq_expectR, expectR_unifDist]
      exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)
    have hnn0 := hnn (fun y => decide (f₀ y ≠ 0))
    have hnn1 := hnn (fun y => decide (f₁ y ≠ 0))
    have hex01 : (∃ y, f₀ y ≠ 0) ∨ (∃ y, f₁ y ≠ 0) := by
      rcases hnz with ⟨x, hx⟩
      rw [← Fin.cons_self_tail x] at hx
      cases hb : x 0
      · rw [hb] at hx; exact Or.inl ⟨Fin.tail x, hx⟩
      · rw [hb] at hx; exact Or.inr ⟨Fin.tail x, hx⟩
    cases d with
    | zero =>
      rcases hdeg with ⟨hd0, heq⟩
      have hf10 : f₁ = f₀ := funext heq
      have hex0 : ∃ y, f₀ y ≠ 0 := by rcases hex01 with h | h; exact h; rwa [hf10] at h
      have h0 := ih hd0 hex0
      rw [hf10]; norm_num at h0 ⊢; linarith
    | succ d =>
      have hd1 : IsCubeDegLe f₁ (d + 1) := hdeg.cons_true
      rcases hdeg with ⟨hd0, hddiff⟩
      by_cases hz0 : ∃ y, f₀ y ≠ 0
      · by_cases hz1 : ∃ y, f₁ y ≠ 0
        · have h0 := ih hd0 hz0; have h1 := ih hd1 hz1
          linarith
        · push Not at hz1
          have hf0_eq : f₀ = fun y => -(f₁ y - f₀ y) := by funext y; rw [hz1 y]; ring
          have hd0' : IsCubeDegLe f₀ d := by rw [hf0_eq]; exact hddiff.neg
          have h0 := ih hd0' hz0
          have : (1 / (2 : ℝ) ^ (d + 1)) = (1 / (2 : ℝ) ^ d) / 2 := by rw [pow_succ]; ring
          linarith
      · have hz1 : ∃ y, f₁ y ≠ 0 := by rcases hex01 with h | h; exact False.elim (hz0 h); exact h
        push Not at hz0
        have hf1_eq : f₁ = fun y => f₁ y - f₀ y := by funext y; rw [hz0 y]; ring
        have hd1' : IsCubeDegLe f₁ d := by rw [hf1_eq]; exact hddiff
        have h1 := ih hd1' hz1
        have : (1 / (2 : ℝ) ^ (d + 1)) = (1 / (2 : ℝ) ^ d) / 2 := by rw [pow_succ]; ring
        linarith
/-- **Lemma 2.5 (`bhms18_lem2_5_alon_furedi` — Alon–Füredi Non-Zero Lemma on `{0, 1}^n`):** If `Q : MvPolynomial (Fin
n) ℝ` has `Q.totalDegree ≤ d` and evaluates non-zero at some point of `{0, 1}^n`, then `Pr_{x ~ U_n}[Q(x) ≠ 0] ≥ 1 /
2^d`. -/
theorem bhms18_lem2_5_alon_furedi {n d : ℕ} (Q : MvPolynomial (Fin n) ℝ)
    (hdeg : Q.totalDegree ≤ d) (hnz : ∃ x : Fin n → Bool, MvPolynomial.eval (boolVec x) Q ≠ 0) :
    letI := Classical.decEq ℝ
    (1 / (2 : ℝ) ^ d) ≤
      probEventR (unifDist (Fin n → Bool)) (fun x => decide (MvPolynomial.eval (boolVec x) Q ≠ 0)) :=
  alon_furedi_isCubeDegLe ((IsCubeDegLe.of_mvPolynomial Q).mono hdeg) hnz
/-- **Alon–Füredi for Affine Complement Products (`alon_furedi_hcPoly_prodOneMinus`):** For any `P : HCPoly n` with
`P.deg ≤ d` (`1 - P(x) = ∏_{L ∈ P.forms} (1 - L(x))`), since `(1 - P)(0^n) = 1 ≠ 0`, `Pr_{x ~ U_n}[P(x) ≠ 1] = Pr_{x ~
U_n}[1 - P(x) ≠ 0] ≥ 1 / 2^d`. -/
theorem alon_furedi_hcPoly_prodOneMinus {n d : ℕ} (P : HCPoly n) (hdeg : P.deg ≤ d) :
    letI := Classical.decEq ℝ
    (1 / (2 : ℝ) ^ d) ≤
      probEventR (unifDist (Fin n → Bool)) (fun x => decide (P.prodOneMinus (boolVec x) ≠ 0)) := by
  classical
  let Q : MvPolynomial (Fin n) ℝ := 1 - P.toMvPoly
  have hQdeg : Q.totalDegree ≤ d := by
    have hc1 : ((1 : MvPolynomial (Fin n) ℝ)).totalDegree ≤ 0 := by
      change (MvPolynomial.C (1 : ℝ)).totalDegree ≤ 0; simp
    exact ((MvPolynomial.totalDegree_sub _ _).trans
      (max_le (hc1.trans (Nat.zero_le _)) P.toMvPoly_spec.1)).trans hdeg
  have hQev : ∀ x : Fin n → Bool, MvPolynomial.eval (boolVec x) Q = P.prodOneMinus (boolVec x) :=
    fun x => by unfold Q; rw [map_sub, map_one, P.toMvPoly_spec.2 (boolVec x), HCPoly.eval]; ring
  have hnz : ∃ x : Fin n → Bool, MvPolynomial.eval (boolVec x) Q ≠ 0 := by
    refine ⟨fun _ => false, ?_⟩
    rw [hQev]
    have h0 := P.evalBool_all_false
    unfold HCPoly.evalBool HCPoly.eval at h0; linarith
  have h := bhms18_lem2_5_alon_furedi Q hQdeg hnz
  simpa only [hQev] using h
/-! ## Section 2: `{0, 1} ↔ {-1, +1}` Littlewood–Offord (`Lemma 2.6`) & Fiber Conditioning -/
/-- Merges assignments on `U : Finset (Fin n)` and `Uᶜ` into a total assignment `Fin n → Bool`. -/
def mergeFinset {n : ℕ} (U : Finset (Fin n)) (u : ↑U → Bool) (w : ↑(Uᶜ) → Bool) (i : Fin n) : Bool :=
  if h : i ∈ U then u ⟨i, h⟩ else w ⟨i, Finset.mem_compl.mpr h⟩
/-- Canonical bijection `((↑U → Bool) × (↑(Uᶜ) → Bool)) ≃ (Fin n → Bool)`. -/
def splitFinsetEquiv {n : ℕ} (U : Finset (Fin n)) :
    ((↑U → Bool) × (↑(Uᶜ) → Bool)) ≃ (Fin n → Bool) where
  toFun uw := mergeFinset U uw.1 uw.2
  invFun x := (fun i => x i.1, fun j => x j.1)
  left_inv := fun ⟨u, w⟩ => by
    apply Prod.ext
    · funext ⟨i, hi⟩; simp [mergeFinset, hi]
    · funext ⟨j, hj⟩; have hnj : j ∉ U := Finset.mem_compl.mp hj; simp [mergeFinset, hnj]
  right_inv x := by funext i; by_cases hi : i ∈ U <;> simp [mergeFinset, hi]
/-- Fubini decomposition of `probEventR (unifDist (Fin n → Bool))` across `U` and `Uᶜ`. -/
theorem probEventR_unifDist_splitFinset {n : ℕ} (U : Finset (Fin n)) (E : (Fin n → Bool) → Bool) :
    probEventR (unifDist (Fin n → Bool)) E =
      expectR (unifDist (↑U → Bool)) (fun u =>
        probEventR (unifDist (↑(Uᶜ) → Bool)) (fun w => E (mergeFinset U u w))) := by
  let e := splitFinsetEquiv U
  rw [probEventR_eq_expectR, expectR_unifDist, expectR_unifDist]
  simp_rw [probEventR_eq_expectR, expectR_unifDist]
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) =
      (Fintype.card (↑U → Bool) : ℝ) * (Fintype.card (↑(Uᶜ) → Bool) : ℝ) := by
    exact_mod_cast (Fintype.card_congr e.symm).trans (Fintype.card_prod _ _)
  have hcomp := (Equiv.sum_comp e (fun x : Fin n → Bool => if E x = true then (1 : ℝ) else 0)).symm
  rw [hcomp, Fintype.sum_prod_type (fun uw : (↑U → Bool) × (↑(Uᶜ) → Bool) =>
    if E (e uw) = true then (1 : ℝ) else 0), hcard, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [div_div, mul_comm (Fintype.card (↑U → Bool) : ℝ)]; rfl
/-- **Lemma 2.6 (`bhms18_lem2_6_littlewood_offord_bool` — Boolean Littlewood–Offord Bound):** For any `L : LinearForm
n` with `1 ≤ k ≤ L.support.card` and any `a : ℝ`, `Pr_{x ~ U_n}[L(x) = a] ≤ 1 / √k`. -/
theorem bhms18_lem2_6_littlewood_offord_bool {n k : ℕ} (L : LinearForm n)
    (hk1 : 1 ≤ k) (hks : k ≤ L.support.card) (a : ℝ) :
    letI := Classical.decEq ℝ
    probEventR (unifDist (Fin n → Bool)) (fun x => decide (L.evalBool x = a)) ≤ 1 / Real.sqrt k := by
  classical
  set S := L.support; set r := S.card; have hr1 : 1 ≤ r := hk1.trans hks
  let eS : Fin r ≃ ↑S := ((Fintype.equivFin ↑S).trans (finCongr (Fintype.card_coe S))).symm
  let v : Fin r → ℝ := fun j => L.coeff (eS j).1 / 2
  have hv_pos : ∀ j : Fin r, 0 < |v j| := fun j => by
    have hmem : (eS j).1 ∈ L.support := (eS j).2; rw [L.mem_support_iff] at hmem
    exact abs_pos.mpr (div_ne_zero hmem (by norm_num))
  have hne : (Finset.univ : Finset (Fin r)).Nonempty :=
    letI : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩; Finset.univ_nonempty
  set B : ℝ := Finset.univ.inf' hne (fun j => |v j|)
  have hB_pos : 0 < B := (Finset.lt_inf'_iff hne).mpr fun j _ => hv_pos j
  have hv_ge : ∀ j : Fin r, B ≤ |v j| := fun j => Finset.inf'_le _ (Finset.mem_univ j)
  set θ : ℝ := a - ∑ j : Fin r, v j
  rw [probEventR_unifDist_splitFinset S (fun x => decide (L.evalBool x = a))]
  have hconst_w : ∀ (u : ↑S → Bool) (w : ↑(Sᶜ) → Bool),
      L.evalBool (mergeFinset S u w) = (∑ j : Fin r, v j) + ∑ j : Fin r, v j * pm (u (eS j)) := fun u w => by
    unfold LinearForm.evalBool LinearForm.eval; rw [← Finset.sum_add_sum_compl S]
    have hcompl0 : ∑ i ∈ Sᶜ, L.coeff i * boolVec (mergeFinset S u w) i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hni : i ∉ L.support := Finset.mem_compl.mp hi
        rw [L.mem_support_iff, not_not] at hni; simp [hni]
    rw [hcompl0, add_zero, ← Finset.sum_coe_sort S, ← Equiv.sum_comp eS, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hbv : boolVec (mergeFinset S u w) (eS j).1 = (1 + pm (u (eS j))) / 2 := by
      unfold boolVec; simp only [mergeFinset, (eS j).2, ↓reduceDIte]; cases u (eS j) <;> norm_num [pm]
    rw [hbv]; dsimp only [v]; ring
  let eu : (Fin r → Bool) ≃ (↑S → Bool) := Equiv.arrowCongr eS (Equiv.refl Bool)
  have hexp_eq : expectR (unifDist (↑S → Bool)) (fun u =>
      probEventR (unifDist (↑(Sᶜ) → Bool)) (fun w => decide (L.evalBool (mergeFinset S u w) = a))) =
      probEventR (unifDist (Fin r → Bool)) (fun z => decide (∑ j : Fin r, v j * pm (z j) = θ)) := by
    rw [expectR_unifDist, probEventR_eq_expectR, expectR_unifDist]
    have hcard_eq : (Fintype.card (↑S → Bool) : ℝ) = (Fintype.card (Fin r → Bool) : ℝ) := by
      exact_mod_cast Fintype.card_congr eu.symm
    rw [← hcard_eq, ← Equiv.sum_comp eu]; congr 1; refine Finset.sum_congr rfl fun z _ => ?_
    have hiff : ((∑ j : Fin r, v j) + ∑ j : Fin r, v j * pm (eu z (eS j)) = a) ↔
        (∑ j : Fin r, v j * pm (z j) = θ) := by
      have heu : ∀ j, eu z (eS j) = z j := fun j => by simp [eu, Equiv.arrowCongr]
      simp_rw [heu]; dsimp only [θ]; constructor <;> intro h <;> linarith
    simp_rw [hconst_w (eu z)]
    by_cases h : ∑ j : Fin r, v j * pm (z j) = θ
    · rw [decide_eq_true h]; simp only [hiff.mpr h, decide_true, probEventR_eq_expectR, expectR_unifDist]; simp
    · rw [decide_eq_false h]; simp only [mt hiff.mp h, decide_false]; unfold probEventR probEvent; simp
  rw [hexp_eq]
  have hsub : probEventR (unifDist (Fin r → Bool))
      (fun z => decide (∑ j : Fin r, v j * pm (z j) = θ)) ≤
      probEventR (unifDist (Fin r → Bool))
        (fun z => decide (|∑ j : Fin r, v j * pm (z j) - θ| ≤ B / 2)) := by
    rw [probEventR_eq_expectR, probEventR_eq_expectR, expectR_unifDist, expectR_unifDist]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ => ?_) (by positivity)
    by_cases h : ∑ j : Fin r, v j * pm (z j) = θ
    · have habs : |∑ j : Fin r, v j * pm (z j) - θ| ≤ B / 2 := by rw [h, sub_self, abs_zero]; linarith
      rw [decide_eq_true h, decide_eq_true habs]
    · rw [decide_eq_false h]
      by_cases habs : |∑ j : Fin r, v j * pm (z j) - θ| ≤ B / 2 <;> simp [habs]
  have hlo := littlewood_offord_anticonc hr1 v hB_pos hv_ge θ
  have hsqrt_le : (1 : ℝ) / Real.sqrt r ≤ 1 / Real.sqrt k := by
    refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k))) ?_
    exact Real.sqrt_le_sqrt (by exact_mod_cast hks)
  exact hsub.trans (hlo.trans hsqrt_le)
/-- **Subset-Conditioned Boolean Littlewood–Offord Bound (`littlewood_offord_bool_conditioned`):** If `U : Finset (Fin
n)` and `1 ≤ k ≤ (L.support \ U).card`, then for EVERY fixed assignment `u : ↑U → Bool` and target `a : ℝ`, `Pr_{w ~
U_{Uᶜ}}[L(mergeFinset U u w) = a] ≤ 1 / √k`. -/
theorem littlewood_offord_bool_conditioned {n k : ℕ} (L : LinearForm n) (U : Finset (Fin n))
    (hk1 : 1 ≤ k) (hks : k ≤ (L.support \ U).card) (u : ↑U → Bool) (a : ℝ) :
    letI := Classical.decEq ℝ
    probEventR (unifDist (↑(Uᶜ) → Bool))
      (fun w => decide (L.evalBool (mergeFinset U u w) = a)) ≤ 1 / Real.sqrt k := by
  classical
  let L' : LinearForm n := ⟨fun i => if i ∈ U then 0 else L.coeff i⟩
  have hsupp : L'.support = L.support \ U := by
    ext i; rw [L'.mem_support_iff, Finset.mem_sdiff, L.mem_support_iff]
    by_cases hi : i ∈ U <;> simp [L', hi]
  set cU : ℝ := L.evalBool (mergeFinset U u (fun _ => false))
  have hshift : ∀ (u' : ↑U → Bool) (w : ↑(Uᶜ) → Bool),
      L.evalBool (mergeFinset U u w) = cU + L'.evalBool (mergeFinset U u' w) := fun u' w => by
    unfold cU LinearForm.evalBool LinearForm.eval boolVec
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ U <;> simp [L', mergeFinset, hi]
  have heq_prob : probEventR (unifDist (Fin n → Bool)) (fun x => decide (L'.evalBool x = a - cU)) =
      probEventR (unifDist (↑(Uᶜ) → Bool)) (fun w => decide (L.evalBool (mergeFinset U u w) = a)) := by
    rw [probEventR_unifDist_splitFinset U]
    have hcongr : ∀ u' : ↑U → Bool,
        probEventR (unifDist (↑(Uᶜ) → Bool))
          (fun w => decide (L'.evalBool (mergeFinset U u' w) = a - cU)) =
        probEventR (unifDist (↑(Uᶜ) → Bool))
          (fun w => decide (L.evalBool (mergeFinset U u w) = a)) := fun u' => by
      congr 1; funext w; rw [hshift u' w]
      exact decide_eq_decide.mpr ⟨fun h => by linarith, fun h => by linarith⟩
    simp_rw [hcongr, expectR_unifDist]
    simp
  rw [← heq_prob]
  exact bhms18_lem2_6_littlewood_offord_bool L' hk1 (by rwa [hsupp]) (a - cU)
/-- When `A` depends only on coordinates in `U` and `Pr_{w ~ U_{Uᶜ}}[B(u, w)] ≥ c` for every `u`, `Pr_{x ~ U_n}[A x &&
B x] ≥ c * Pr_{x ~ U_n}[A x]`. -/
theorem probEventR_and_ge_of_conditioned_compl {n : ℕ} (U : Finset (Fin n))
    (A B : (Fin n → Bool) → Bool) {c : ℝ}
    (hA : ∀ (u : ↑U → Bool) (w₁ w₂ : ↑(Uᶜ) → Bool),
      A (mergeFinset U u w₁) = A (mergeFinset U u w₂))
    (hB : ∀ u : ↑U → Bool,
      c ≤ probEventR (unifDist (↑(Uᶜ) → Bool)) (fun w => B (mergeFinset U u w))) :
    c * probEventR (unifDist (Fin n → Bool)) A ≤
      probEventR (unifDist (Fin n → Bool)) (fun x => A x && B x) := by
  rw [probEventR_unifDist_splitFinset U A, probEventR_unifDist_splitFinset U (fun x => A x && B x),
    expectR_unifDist, expectR_unifDist, ← mul_div_assoc, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => ?_) (by positivity)
  let w₀ : ↑(Uᶜ) → Bool := fun _ => false
  have hAu : ∀ w, A (mergeFinset U u w) = A (mergeFinset U u w₀) := fun w => hA u w w₀
  simp_rw [hAu]
  cases hval : A (mergeFinset U u w₀)
  · have hz : probEventR (unifDist (↑(Uᶜ) → Bool)) (fun _ => false) = 0 := by
      unfold probEventR probEvent; simp
    simp [hz]
  · have h1 : probEventR (unifDist (↑(Uᶜ) → Bool)) (fun _ => true) = 1 := by
      rw [probEventR_eq_expectR, expectR_unifDist]; simp
    simpa [h1] using hB u
/-! ## Section 3: `(0, *)`-Restrictions (`Def 4.1–4.3`) & Hard Distribution (`Claim 4.4`) -/
/-- Two-symbol `(0, *)`-restriction alphabet (`0` fixes coordinate to `0`; `*` leaves it free). -/
inductive ZeroStar : Type
  | zero : ZeroStar
  | star : ZeroStar
  deriving DecidableEq
/-- `Fintype` instance on `ZeroStar = {zero, star}`. -/
instance : Fintype ZeroStar where
  elems := {.zero, .star}
  complete r := by cases r <;> simp
/-- Applies a single `(0, *)` symbol to a Boolean input bit. -/
def applyZeroStarCoord (r : ZeroStar) (b : Bool) : Bool :=
  match r with
  | .zero => false
  | .star => b
/-- Applies `ρ : Fin n → ZeroStar` coordinatewise to `x : Fin n → Bool`. -/
def applyZeroStar {n : ℕ} (ρ : Fin n → ZeroStar) (x : Fin n → Bool) (i : Fin n) : Bool :=
  applyZeroStarCoord (ρ i) (x i)
/-- **Definition 4.1 (`restrictLinForm`):** Restricted linear form `L|_ρ`. -/
def restrictLinForm {n : ℕ} (L : LinearForm n) (ρ : Fin n → ZeroStar) : LinearForm n :=
  ⟨fun i => if ρ i = .star then L.coeff i else 0⟩
/-- `(restrictLinForm L ρ)` evaluates to `L(applyZeroStar ρ x)` and has support `{i ∈ supp(L) | ρ i = *}`. -/
theorem restrictLinForm_spec {n : ℕ} (L : LinearForm n) (ρ : Fin n → ZeroStar) :
    (∀ x : Fin n → Bool, (restrictLinForm L ρ).evalBool x = L.evalBool (applyZeroStar ρ x)) ∧
    (restrictLinForm L ρ).support = L.support.filter (fun i => ρ i = .star) := by
  refine ⟨fun x => ?_, ?_⟩
  · unfold LinearForm.evalBool LinearForm.eval restrictLinForm applyZeroStar applyZeroStarCoord boolVec
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hρ : ρ i <;> cases hx : x i <;> simp [hρ, hx]
  · ext i; rw [LinearForm.mem_support_iff, Finset.mem_filter, LinearForm.mem_support_iff]
    unfold restrictLinForm; cases hρ : ρ i <;> simp [hρ]
/-- **Definition 4.1 (`restrictHCPoly`):** Restricted hyperplane-covering polynomial `P|_ρ`. -/
def restrictHCPoly {n : ℕ} (P : HCPoly n) (ρ : Fin n → ZeroStar) : HCPoly n :=
  ⟨P.forms.map fun L => restrictLinForm L ρ⟩
/-- `(restrictHCPoly P ρ).deg = P.deg` and `(restrictHCPoly P ρ).evalBool x = P.evalBool (applyZeroStar ρ x)`. -/
theorem restrictHCPoly_spec {n : ℕ} (P : HCPoly n) (ρ : Fin n → ZeroStar) :
    (restrictHCPoly P ρ).deg = P.deg ∧
    ∀ x : Fin n → Bool, (restrictHCPoly P ρ).evalBool x = P.evalBool (applyZeroStar ρ x) := by
  refine ⟨by simp [restrictHCPoly, HCPoly.deg], fun x => ?_⟩
  unfold restrictHCPoly HCPoly.evalBool HCPoly.eval HCPoly.prodOneMinus
  rw [List.map_map]; congr 2
  exact List.map_congr_left fun L _ => by
    change 1 - (restrictLinForm L ρ).evalBool x = 1 - L.evalBool (applyZeroStar ρ x)
    rw [(restrictLinForm_spec L ρ).1 x]
/-- **Definition 4.2 (`restrictDist n q`):** `(0, *)`-restriction distribution `ρ_q` setting each coordinate
independently to `*` w.p. `q` and `0` w.p. `1 - q`. -/
def restrictDist (n : ℕ) (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : FinDist (Fin n → ZeroStar) where
  p ρ := ∏ i : Fin n, if ρ i = .star then q else 1 - q
  nonneg _ := Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith
  sum_one := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (r : ZeroStar) => if r = .star then q else 1 - q)]
    refine Finset.prod_eq_one fun _ _ => ?_
    have : (Finset.univ : Finset ZeroStar) = {.zero, .star} := rfl
    rw [this, Finset.sum_pair (by decide)]; simp
/-- **Definition 4.2 (`restrict_unif_eq_bernoulliMask`):** Exact measure factorization `μ_p = μ_{1/2} ∘ ρ_{2p}` for
every `0 ≤ p` with `2 * p ≤ 1`. -/
theorem restrict_unif_eq_bernoulliMask (n : ℕ) (p : ℚ) (hp0 : 0 ≤ p) (h2p1 : 2 * p ≤ 1) :
    mapDist (fun ρx : (Fin n → ZeroStar) × (Fin n → Bool) => applyZeroStar ρx.1 ρx.2)
      (prodDist (restrictDist n (2 * p) (by linarith) h2p1) (unifDist (Fin n → Bool))) =
      bernoulliMaskDist n p hp0 (by linarith) := by
  ext z
  unfold mapDist prodDist restrictDist unifDist bernoulliMaskDist; dsimp only
  let ep : (Fin n → ZeroStar × Bool) ≃ (Fin n → ZeroStar) × (Fin n → Bool) :=
    { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      invFun := fun fg i => (fg.1 i, fg.2 i)
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hcard : ((Fintype.card (Fin n → Bool) : ℕ) : ℚ) = (2 : ℚ) ^ n := by
    simp [Fintype.card_pi]
  have hinv_prod : ((2 : ℚ) ^ n)⁻¹ = ∏ _i : Fin n, (1 / 2 : ℚ) := by simp
  rw [hcard, hinv_prod, ← Equiv.sum_comp ep]
  have hterm : ∀ f : Fin n → ZeroStar × Bool,
      (if (applyZeroStar (ep f).1 (ep f).2 = z) then
        (∏ i : Fin n, if (ep f).1 i = .star then 2 * p else 1 - 2 * p) *
          (∏ _i : Fin n, (1 / 2 : ℚ)) else 0) =
      ∏ i : Fin n, (if applyZeroStarCoord (f i).1 (f i).2 = z i then
        (if (f i).1 = .star then 2 * p else 1 - 2 * p) * (1 / 2) else 0) := fun f => by
    rw [← Finset.prod_mul_distrib]
    by_cases h : applyZeroStar (ep f).1 (ep f).2 = z
    · have hi : ∀ i, applyZeroStarCoord (f i).1 (f i).2 = z i := fun i => congrFun h i
      simp only [h, hi, ↓reduceIte]; rfl
    · have hex : ∃ i, applyZeroStarCoord (f i).1 (f i).2 ≠ z i := by
        by_contra hall; push Not at hall; exact h (funext hall)
      rcases hex with ⟨i₀, hi₀⟩
      simp only [h, ↓reduceIte]; symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin n) (rb : ZeroStar × Bool) =>
    if applyZeroStarCoord rb.1 rb.2 = z i then
      (if rb.1 = .star then 2 * p else 1 - 2 * p) * (1 / 2) else 0)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  have hzs : (Finset.univ : Finset ZeroStar) = {.zero, .star} := rfl
  rw [hzs, Finset.sum_pair (by decide), Fintype.sum_bool, Fintype.sum_bool]
  cases z i <;> simp [applyZeroStarCoord] <;> ring
/-- Event-probability form of `μ_p = μ_{1/2} ∘ ρ_{2p}`: `Pr_{x ~ μ_p}[E x] = 𝔼_{ρ ~ ρ_{2p}}[Pr_{x ~
U_n}[E(applyZeroStar ρ x)]]`. -/
theorem probEventR_bernoulliMask_eq_expectR_restrict (n : ℕ) (p : ℚ) (hp0 : 0 ≤ p) (h2p1 : 2 * p ≤ 1)
    (E : (Fin n → Bool) → Bool) :
    probEventR (bernoulliMaskDist n p hp0 (by linarith)) E =
      expectR (restrictDist n (2 * p) (by linarith) h2p1) (fun ρ =>
        probEventR (unifDist (Fin n → Bool)) (fun x => E (applyZeroStar ρ x))) := by
  rw [← restrict_unif_eq_bernoulliMask n p hp0 h2p1, probEventR_eq_expectR]
  unfold expectR mapDist prodDist; dsimp only
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h1 : (∑ y : (Fin n → ZeroStar) × (Fin n → Bool),
      ∑ x : Fin n → Bool,
        ((if applyZeroStar y.1 y.2 = x then
          (restrictDist n (2 * p) (by linarith) h2p1).p y.1 * (unifDist (Fin n → Bool)).p y.2
        else 0 : ℚ) : ℝ) * (if E x = true then 1 else 0)) =
      ∑ y : (Fin n → ZeroStar) × (Fin n → Bool),
        (((restrictDist n (2 * p) (by linarith) h2p1).p y.1 : ℝ) *
          ((unifDist (Fin n → Bool)).p y.2 : ℝ)) *
          (if E (applyZeroStar y.1 y.2) = true then 1 else 0) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (applyZeroStar y.1 y.2)]
    · simp
    · intro x _ hne; simp [Ne.symm hne]
    · intro habs; exact False.elim (habs (Finset.mem_univ _))
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [probEventR_eq_expectR]; unfold expectR
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
  push_cast; ring
/-- **Definition 4.3 (`hardMaxLevel`):** Maximum dyadic epoch `L_max = Nat.log 2 (n / (⌊log₂(1/ε)⌋ + 1))` of the hard
distribution `D_ε` (so `I_ε = {1, ..., L_max}` has cardinality `L_max`). -/
noncomputable def hardMaxLevel (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.log 2 (n / (log2FloorInv ε + 1))
/-- **Definition 4.3 (`hardDist n M`):** Uniform mixture `D = (1 / M) ∑_{ℓ=1}^M μ_{1 / 2^ℓ}` over dyadic densities `p
= 1 / 2^ℓ` for `ℓ ∈ {1, ..., M}` (`1 ≤ M`). -/
def hardDist (n M : ℕ) (hM : 1 ≤ M) : FinDist (Fin n → Bool) where
  p x := (1 / (M : ℚ)) * ∑ ℓ ∈ Finset.Icc 1 M,
    (bernoulliMaskDist n (1 / (2 : ℚ) ^ ℓ) (by positivity)
      (by rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_pow ℓ 2 (by norm_num))).p x
  nonneg x := mul_nonneg (by positivity) (Finset.sum_nonneg fun ℓ _ =>
    (bernoulliMaskDist n (1 / (2 : ℚ) ^ ℓ) _ _).nonneg x)
  sum_one := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [(bernoulliMaskDist n _ _ _).sum_one]
    have hcard : (Finset.Icc 1 M).card = M := by simp
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
    exact one_div_mul_cancel (by exact_mod_cast (by omega : M ≠ 0))
/-- Event probability under `hardDist n M hM` decomposed via `(0, *)`-restrictions `ρ_{1 / 2^{ℓ-1}}`. -/
theorem probEventR_hardDist_eq_avg_restrict (n M : ℕ) (hM : 1 ≤ M) (E : (Fin n → Bool) → Bool) :
    probEventR (hardDist n M hM) E =
      (1 / (M : ℝ)) * ∑ ℓ ∈ Finset.Icc 1 M,
        expectR (restrictDist n (1 / (2 : ℚ) ^ (ℓ - 1)) (by positivity)
          (by rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_pow (ℓ - 1) 2 (by norm_num)))
          (fun ρ => probEventR (unifDist (Fin n → Bool)) (fun x => E (applyZeroStar ρ x))) := by
  have h1 : probEventR (hardDist n M hM) E =
      (1 / (M : ℝ)) * ∑ ℓ ∈ Finset.Icc 1 M,
        probEventR (bernoulliMaskDist n (1 / (2 : ℚ) ^ ℓ) (by positivity)
          (by rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_pow ℓ 2 (by norm_num))) E := by
    unfold probEventR probEvent hardDist; dsimp only
    have hite : ∀ x : Fin n → Bool,
        (if E x = true then (1 / (M : ℚ)) * ∑ ℓ ∈ Finset.Icc 1 M,
          (bernoulliMaskDist n (1 / (2 : ℚ) ^ ℓ) (by positivity)
            (by rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_pow ℓ 2 (by norm_num))).p x
        else 0) =
        (1 / (M : ℚ)) * ∑ ℓ ∈ Finset.Icc 1 M,
          if E x = true then (bernoulliMaskDist n (1 / (2 : ℚ) ^ ℓ) (by positivity)
            (by rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_pow ℓ 2 (by norm_num))).p x
          else 0 := fun x => by cases E x <;> simp [Finset.mul_sum]
    simp_rw [hite, ← Finset.mul_sum]
    rw [Finset.sum_comm]; push_cast; rfl
  rw [h1]; congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
  have h2p : 2 * (1 / (2 : ℚ) ^ ℓ) = 1 / (2 : ℚ) ^ (ℓ - 1) := by
    conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ']
    field_simp
  have h2p_le1 : 2 * (1 / (2 : ℚ) ^ ℓ) ≤ 1 := by
    rw [h2p, div_le_one (by positivity)]; exact_mod_cast Nat.one_le_pow (ℓ - 1) 2 (by norm_num)
  rw [probEventR_bernoulliMask_eq_expectR_restrict n (1 / (2 : ℚ) ^ ℓ) (by positivity) h2p_le1 E]
  congr 1; ext ρ; unfold restrictDist; dsimp only; simp_rw [h2p]
/-- **Claim 4.4 (`bhms18_claim4_4_hardDist_zero_lt` — Strict Zero-Atom Bound `D_ε(0^n) < ε`):** Whenever `0 < ε ≤ 1`
and `1 ≤ hardMaxLevel n ε` (e.g. `2 * (log2FloorInv ε + 1) ≤ n`), the hard distribution `D_ε = hardDist n
(hardMaxLevel n ε)` puts strictly less than `ε` mass on `0^n`. -/
theorem bhms18_claim4_4_hardDist_zero_lt {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hM : 1 ≤ hardMaxLevel n ε) :
    (((hardDist n (hardMaxLevel n ε) hM).p (fun _ => false) : ℚ) : ℝ) < ε := by
  set M := hardMaxLevel n ε
  set k := log2FloorInv ε
  have hterm_lt : ∀ ℓ ∈ Finset.Icc 1 M,
      (((bernoulliMaskDist n (1 / (2 : ℚ) ^ ℓ) (by positivity)
        (by rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_pow ℓ 2 (by norm_num))).p
          (fun _ => false) : ℚ) : ℝ) < ε := by
    intro ℓ hℓ
    have hℓM : ℓ ≤ M := (Finset.mem_Icc.mp hℓ).2
    have hpowM : 2 ^ M ≤ n / (k + 1) :=
      Nat.pow_log_le_self 2 (by by_contra hz; simp [M, hardMaxLevel, hz] at hM)
    have hmul_le : (k + 1) * 2 ^ ℓ ≤ n := by
      have h1 : 2 ^ ℓ ≤ n / (k + 1) := (Nat.pow_le_pow_right (by norm_num) hℓM).trans hpowM
      exact (Nat.mul_comm _ _).trans_le ((Nat.mul_le_mul_right (k + 1) h1).trans (Nat.div_mul_le_self n _))
    have hp_val : (((bernoulliMaskDist n (1 / (2 : ℚ) ^ ℓ) (by positivity)
        (by rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_pow ℓ 2 (by norm_num))).p
          (fun _ => false) : ℚ) : ℝ) = (1 - 1 / (2 : ℝ) ^ ℓ) ^ n := by
      unfold bernoulliMaskDist; simp
    rw [hp_val]
    have hx0 : (0 : ℝ) < 1 / (2 : ℝ) ^ ℓ := by positivity
    have hx1 : 1 / (2 : ℝ) ^ ℓ ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hceil : Nat.ceil (1 / (1 / (2 : ℝ) ^ ℓ)) = 2 ^ ℓ := by
      rw [one_div_one_div, show (2 : ℝ) ^ ℓ = ((2 ^ ℓ : ℕ) : ℝ) by push_cast; rfl, Nat.ceil_natCast]
    have hdecay : (1 - 1 / (2 : ℝ) ^ ℓ) ^ (2 ^ ℓ) ≤ 1 / 2 := by
      have h := one_sub_pow_ceil_inv_le_half hx0 hx1
      rwa [hceil] at h
    have hle1 : (1 - 1 / (2 : ℝ) ^ ℓ) ^ n ≤ (1 - 1 / (2 : ℝ) ^ ℓ) ^ ((k + 1) * 2 ^ ℓ) :=
      pow_le_pow_of_le_one (by linarith) (by linarith) hmul_le
    have hle2 : (1 - 1 / (2 : ℝ) ^ ℓ) ^ ((k + 1) * 2 ^ ℓ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      rw [Nat.mul_comm, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (by linarith) _) hdecay (k + 1)
    have hlt_eps : (1 / 2 : ℝ) ^ (k + 1) < ε := by
      have hhi := (log2FloorInv_bounds hε0 hε1).2
      rw [one_div_pow, div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hε0).mp hhi; dsimp only [k]; linarith
    exact (hle1.trans hle2).trans_lt hlt_eps
  unfold hardDist; dsimp only; push_cast
  have hne : (Finset.Icc 1 M).Nonempty := Finset.nonempty_Icc.mpr hM
  have hsum_lt : (∑ ℓ ∈ Finset.Icc 1 M,
      (((bernoulliMaskDist n (1 / (2 : ℚ) ^ ℓ) (by positivity)
        (by rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_pow ℓ 2 (by norm_num))).p
          (fun _ => false) : ℚ) : ℝ)) < ∑ _ℓ ∈ Finset.Icc 1 M, ε :=
    Finset.sum_lt_sum_of_nonempty hne hterm_lt
  have hcard : (Finset.Icc 1 M).card = M := by simp
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum_lt
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  calc (1 / (M : ℝ)) * _ < (1 / (M : ℝ)) * ((M : ℝ) * ε) :=
        mul_lt_mul_of_pos_left hsum_lt (by positivity)
    _ = ε := by field_simp
end PNP.BHMS18AlonFurediAndLittlewoodOffordCore
