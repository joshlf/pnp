/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ErmelWalter18OrderedParityCore

/-!
# Gluing Lemma and Outer Descriptions for Ordered Parity Polytopes (`ErmelWalter18`, Section 3)

This module formalizes Section 3 of Dominik Ermel and Matthias Walter,
*Parity Polytopes and Binarization* (arXiv:1803.10561v2, *Discrete Applied Mathematics* 2020):

- `lemma2_gluing`: Constructive **Gluing Lemma (Lemma 2)** over `ℚ^ι₁ × ℚ^ι₂` along a
  pair of `0/1`-valued affine functionals `g₁(x₁) = g₂(x₂)` (`0`-BB, without Mathlib).
- `jeroslow_even_parity_outer` and `jeroslow_odd_parity_outer`: Constructive **0-BB
  proof of Jeroslow's outer description** of the binary parity polytopes `P_even^{1_n}`
  and `P_odd^{1_n}` by lexicographic strong induction on `(fracCount x, 2^n - tightOddCount x)`,
  eliminating any black-boxed reference to Jeroslow `[4]`.
- `thm1_pEven_outer` and `cor3_pOdd_outer`: **Theorem 1** and **Corollary 3** characterizing
  `P_even^r` and `P_odd^r` via the ordering constraints `POrdQ (x i)` and parity cuts on
  `altParityFn (x i)`, guarded by `∀ i, 1 ≤ r i` (`[EW18-E4]`).
- `ew18_e4_r_zero_empty_witness`: Negative control witness for `[EW18-E4]` showing that
  `P_odd^{(0)}` is empty when `r = ![0]` while its unique block satisfies `POrdQ` and fails
  the `F = Fin.elim0` parity cut (`0 < 1`).
-/

namespace PNP.ErmelWalter18GluingAndOuterDescTheorem

open PNP.ErmelWalter18OrderedParityCore

/-! ## Section 1: Product Convex Hulls and Block Parity Polytopes -/

/-- Total number of `1`-entries across all ordered blocks of `z : (Σ i, Fin (r i)) → ℚ`. -/
def blockSumOnes {k : Nat} (r : Fin k → Nat) (z : (Σ i : Fin k, Fin (r i)) → Rat) : Nat :=
  PNP.FMP82FullBasisFormulaCore.finSum (fun i =>
    PNP.FMP82FullBasisFormulaCore.finCount (fun j => decide (z ⟨i, j⟩ = 1)))

/-- Admissible `0/1` vertices `X_even^r` (`XOrd` per block, even total `1`-count). -/
def XEvenBlock {k : Nat} (r : Fin k → Nat) (z : (Σ i : Fin k, Fin (r i)) → Rat) : Prop :=
  (∀ i, XOrd (fun j => z ⟨i, j⟩)) ∧ blockSumOnes r z % 2 = 0

/-- Admissible `0/1` vertices `X_odd^r` (`XOrd` per block, odd total `1`-count). -/
def XOddBlock {k : Nat} (r : Fin k → Nat) (z : (Σ i : Fin k, Fin (r i)) → Rat) : Prop :=
  (∀ i, XOrd (fun j => z ⟨i, j⟩)) ∧ blockSumOnes r z % 2 = 1

/-- Ordered even-parity polytope `P_even^r = conv(X_even^r)`. -/
def PEven {k : Nat} (r : Fin k → Nat) (x : (i : Fin k) → Fin (r i) → Rat) : Prop :=
  InConvHull (XEvenBlock r) (fun p => x p.1 p.2)

/-- Ordered odd-parity polytope `P_odd^r = conv(X_odd^r)`. -/
def POdd {k : Nat} (r : Fin k → Nat) (x : (i : Fin k) → Fin (r i) → Rat) : Prop :=
  InConvHull (XOddBlock r) (fun p => x p.1 p.2)

/-- Hamming weight of a `0/1` rational vector `v : Fin n → ℚ`. -/
def boolOnes {n : Nat} (v : Fin n → Rat) : Nat :=
  PNP.FMP82FullBasisFormulaCore.finCount (fun i => decide (v i = 1))

/-- Even binary vectors `X_even^{1_n}` (`IsBoolVec` and even number of `1`s). -/
def XEvenBool (n : Nat) (v : Fin n → Rat) : Prop :=
  IsBoolVec v ∧ boolOnes v % 2 = 0

/-- Odd binary vectors `X_odd^{1_n}` (`IsBoolVec` and odd number of `1`s). -/
def XOddBool (n : Nat) (v : Fin n → Rat) : Prop :=
  IsBoolVec v ∧ boolOnes v % 2 = 1

/-- Even binary parity polytope `P_even^{1_n} = conv(X_even^{1_n})`. -/
def PEvenBool (n : Nat) (x : Fin n → Rat) : Prop :=
  InConvHull (XEvenBool n) x

/-- Odd binary parity polytope `P_odd^{1_n} = conv(X_odd^{1_n})`. -/
def POddBool (n : Nat) (x : Fin n → Rat) : Prop :=
  InConvHull (XOddBool n) x

/-- Parity cut linear expression `∑_{i ∈ F} (1 - z_i) + ∑_{i ∉ F} z_i` over `z : Fin n → ℚ`. -/
def parityCutVal {n : Nat} (z : Fin n → Rat) (F : Fin n → Bool) : Rat :=
  ratFinSum (fun i => if F i then 1 - z i else z i)

-- Helper: positive rational product and inverse positivity
private theorem rat_mul_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have hnn : 0 ≤ a * b := Rat.mul_nonneg (Rat.le_of_lt ha) (Rat.le_of_lt hb)
  refine Rat.lt_of_le_of_ne hnn ?_
  intro h0
  have ha_ne : a ≠ 0 := fun h => by rw [h] at ha; exact absurd ha (by decide)
  have hb_ne : b ≠ 0 := fun h => by rw [h] at hb; exact absurd hb (by decide)
  have h1 : (a * b) * (b⁻¹ * a⁻¹) = 0 := by rw [← h0]; exact Rat.zero_mul _
  have h2 : (a * b) * (b⁻¹ * a⁻¹) = 1 := by
    calc
      (a * b) * (b⁻¹ * a⁻¹) = a * (b * b⁻¹) * a⁻¹ := by grind
      _ = a * 1 * a⁻¹ := by rw [Rat.mul_inv_cancel b hb_ne]
      _ = a * a⁻¹ := by rw [Rat.mul_one]
      _ = 1 := Rat.mul_inv_cancel a ha_ne
  rw [h2] at h1
  exact absurd h1 (by decide)

-- Helper: `InConvHull` transports cleanly across bijections of coordinate index types
private theorem inConvHull_equiv {ι₁ ι₂ : Type} (e₁ : ι₁ → ι₂) (e₂ : ι₂ → ι₁)
    (h12 : ∀ a, e₂ (e₁ a) = a) (_h21 : ∀ b, e₁ (e₂ b) = b)
    {S₁ : (ι₁ → Rat) → Prop} {S₂ : (ι₂ → Rat) → Prop}
    (hS : ∀ v, S₁ v ↔ S₂ (fun b => v (e₂ b))) (x : ι₁ → Rat) :
    InConvHull S₁ x ↔ InConvHull S₂ (fun b => x (e₂ b)) := by
  constructor
  · rintro ⟨m, lam, v, hw, hv, rfl⟩
    refine ⟨m, lam, fun q b => v q (e₂ b), hw, fun q => (hS (v q)).mp (hv q), ?_⟩
    funext b
    rfl
  · rintro ⟨m, lam, u, hw, hu, hxeq⟩
    refine ⟨m, lam, fun q a => u q (e₁ a), hw, fun q => (hS (fun a => u q (e₁ a))).mpr ?_, ?_⟩
    · have huq : (fun b => u q (e₁ (e₂ b))) = u q := funext (fun b => by rw [_h21 b])
      rw [huq]
      exact hu q
    · funext a
      have hval := congrFun hxeq (e₁ a)
      rw [h12 a] at hval
      exact hval

-- Helper: `InConvHull` projects onto `.inl` under a structural inclusion
private theorem inConvHull_proj_inl {ι₁ ι₂ : Type} {S : (ι₁ ⊕ ι₂ → Rat) → Prop}
    {T : (ι₁ → Rat) → Prop} (hST : ∀ z, S z → T (fun i => z (.inl i)))
    {x : ι₁ → Rat} {y : ι₂ → Rat} (hxy : InConvHull S (Sum.elim x y)) :
    InConvHull T x := by
  rcases hxy with ⟨m, lam, v, hw, hv, hxeq⟩
  refine ⟨m, lam, fun q i => v q (.inl i), hw, fun q => hST (v q) (hv q), ?_⟩
  funext i
  exact congrFun hxeq (.inl i)

/-- **Cartesian Product of Convex Hulls (`0`-BB):** If `x₁ ∈ conv(S₁)` and `x₂ ∈ conv(S₂)`,
then `Sum.elim x₁ x₂ ∈ conv(S₁ × S₂)`. -/
theorem inConvHull_prod {ι₁ ι₂ : Type} {S₁ : (ι₁ → Rat) → Prop} {S₂ : (ι₂ → Rat) → Prop}
    {x₁ : ι₁ → Rat} {x₂ : ι₂ → Rat} (hx₁ : InConvHull S₁ x₁) (hx₂ : InConvHull S₂ x₂) :
    InConvHull (fun z : ι₁ ⊕ ι₂ → Rat => S₁ (fun i => z (.inl i)) ∧ S₂ (fun j => z (.inr j)))
      (Sum.elim x₁ x₂) := by
  let Sprod : (ι₁ ⊕ ι₂ → Rat) → Prop :=
    fun z => S₁ (fun i => z (.inl i)) ∧ S₂ (fun j => z (.inr j))
  have hpoint : ∀ v₁, S₁ v₁ → InConvHull Sprod (Sum.elim v₁ x₂) := by
    intro v₁ hv₁
    rcases hx₂ with ⟨m₂, l₂, v₂, hw₂, hv₂, rfl⟩
    refine ⟨m₂, l₂, fun q => Sum.elim v₁ (v₂ q), hw₂, fun q => ⟨hv₁, hv₂ q⟩, ?_⟩
    funext s
    cases s with
    | inl i =>
      simp only [Sum.elim_inl, convCombo]
      have hc : (fun q : Fin m₂ => l₂ q * v₁ i) = (fun q => l₂ q * v₁ i) := rfl
      rw [hc, ratFinSum_mul_right, hw₂.2, Rat.one_mul]
    | inr j => rfl
  rcases hx₁ with ⟨m₁, l₁, v₁, hw₁, hv₁, rfl⟩
  induction m₁ with
  | zero =>
    exfalso
    have h0 := hw₁.2
    simp at h0
  | succ m₁ ih =>
    rcases hw₁ with ⟨hnn, hsum⟩
    have hcons := ratFinSum_cons l₁
    rw [hsum] at hcons
    let lam0 := l₁ ⟨0, Nat.zero_lt_succ m₁⟩
    let sTail := ratFinSum (fun j : Fin m₁ => l₁ j.succ)
    have hlam0_nn : 0 ≤ lam0 := hnn ⟨0, Nat.zero_lt_succ m₁⟩
    have hsTail_nn : 0 ≤ sTail := ratFinSum_nonneg (fun j => hnn j.succ)
    have h1eq : lam0 + sTail = 1 := hcons.symm
    by_cases ht : sTail = 0
    · have hz : ∀ j : Fin m₁, l₁ j.succ = 0 :=
        fun j => ratFinSum_eq_zero_of_nonneg (fun k => hnn k.succ) ht j
      have hlam0 : lam0 = 1 := by grind
      have hconv0 : convCombo l₁ v₁ = v₁ ⟨0, Nat.zero_lt_succ m₁⟩ := by
        funext i
        simp only [convCombo, ratFinSum_cons]
        have htail0 : ratFinSum (fun j : Fin m₁ => l₁ j.succ * v₁ j.succ i) = 0 := by
          rw [ratFinSum_congr (g := fun _ => 0)]
          · exact ratFinSum_zero
          · intro j; rw [hz j, Rat.zero_mul]
        rw [htail0, Rat.add_zero]
        have h0' : l₁ ⟨0, Nat.zero_lt_succ m₁⟩ = 1 := hlam0
        rw [h0', Rat.one_mul]
      rw [hconv0]
      exact hpoint (v₁ ⟨0, Nat.zero_lt_succ m₁⟩) (hv₁ ⟨0, Nat.zero_lt_succ m₁⟩)
    · have hsTail_pos : 0 < sTail := Rat.lt_of_le_of_ne hsTail_nn (Ne.symm ht)
      have hsTail_le : sTail ≤ 1 := by grind
      let l' : Fin m₁ → Rat := fun j => l₁ j.succ * sTail⁻¹
      let v' : Fin m₁ → ι₁ → Rat := fun j => v₁ j.succ
      have hwl' : IsConvexWeights l' := by
        refine ⟨fun j => Rat.mul_nonneg (hnn j.succ) (Rat.le_of_lt (Rat.inv_pos.mpr hsTail_pos)), ?_⟩
        simp only [l']
        rw [ratFinSum_mul_right]
        exact Rat.mul_inv_cancel sTail ht
      have htail := ih l' v' hwl' (fun j => hv₁ j.succ)
      have hhead := hpoint (v₁ ⟨0, Nat.zero_lt_succ m₁⟩) (hv₁ ⟨0, Nat.zero_lt_succ m₁⟩)
      have hcomb := inConvHull_convex2 hhead htail hsTail_nn hsTail_le
      have heq : (fun s => (1 - sTail) * Sum.elim (v₁ ⟨0, Nat.zero_lt_succ m₁⟩) x₂ s +
          sTail * Sum.elim (convCombo l' v') x₂ s) = Sum.elim (convCombo l₁ v₁) x₂ := by
        funext s
        cases s with
        | inl i =>
          simp only [Sum.elim_inl, convCombo, ratFinSum_cons]
          have h1s : 1 - sTail = lam0 := by grind
          rw [h1s, ← ratFinSum_mul_left]
          congr 1
          apply ratFinSum_congr
          intro j
          simp only [l', v']
          calc
            sTail * (l₁ j.succ * sTail⁻¹ * v₁ j.succ i) =
                (sTail * sTail⁻¹) * (l₁ j.succ * v₁ j.succ i) := by grind
            _ = 1 * (l₁ j.succ * v₁ j.succ i) := by rw [Rat.mul_inv_cancel sTail ht]
            _ = l₁ j.succ * v₁ j.succ i := Rat.one_mul _
        | inr j =>
          simp only [Sum.elim_inr]
          grind
      rw [heq] at hcomb
      exact hcomb

/-! ## Section 2: Gluing Lemma (`Lemma 2` of `ErmelWalter18`) -/

-- Helper: split a convex combination along a `0/1`-valued affine functional `g`
private theorem split_convHull_01 {ι : Type} {S : (ι → Rat) → Prop} {g : (ι → Rat) → Rat}
    (hg_aff : ∀ (m : Nat) (lam : Fin m → Rat) (v : Fin m → ι → Rat),
      IsConvexWeights lam → g (convCombo lam v) = ratFinSum (fun q => lam q * g (v q)))
    (hg01 : ∀ v, S v → g v = 0 ∨ g v = 1) {x : ι → Rat} (hx : InConvHull S x) :
    (g x = 0 → InConvHull (fun v => S v ∧ g v = 0) x) ∧
    (g x = 1 → InConvHull (fun v => S v ∧ g v = 1) x) ∧
    (0 < g x → g x < 1 →
      ∃ x₀ x₁ : ι → Rat,
        InConvHull (fun v => S v ∧ g v = 0) x₀ ∧
        InConvHull (fun v => S v ∧ g v = 1) x₁ ∧
        x = fun i => (1 - g x) * x₀ i + g x * x₁ i) := by
  rcases hx with ⟨m, lam, v, hw, hv, rfl⟩
  have hgx : g (convCombo lam v) = ratFinSum (fun q => lam q * g (v q)) := hg_aff m lam v hw
  have h1gx : 1 - g (convCombo lam v) = ratFinSum (fun q => lam q * (1 - g (v q))) := by
    have h1 : 1 - g (convCombo lam v) =
        ratFinSum lam - ratFinSum (fun q => lam q * g (v q)) := by
      rw [hgx, hw.2]
    rw [h1, ← ratFinSum_sub]
    exact ratFinSum_congr (fun q => by grind)
  have hnn_g : ∀ q : Fin m, 0 ≤ lam q * g (v q) := fun q => by
    rcases hg01 (v q) (hv q) with h0 | h1
    · rw [h0, Rat.mul_zero]; exact Rat.le_refl
    · rw [h1, Rat.mul_one]; exact hw.1 q
  have hnn_1g : ∀ q : Fin m, 0 ≤ lam q * (1 - g (v q)) := fun q => by
    rcases hg01 (v q) (hv q) with h0 | h1
    · rw [h0]; have := hw.1 q; grind
    · rw [h1]; grind
  refine ⟨fun hx0 => ?_, fun hx1 => ?_, fun hgt0 hlt1 => ?_⟩
  · have hz_all : ∀ q : Fin m, lam q * g (v q) = 0 := by
      have hs : ratFinSum (fun q => lam q * g (v q)) = 0 := by rw [← hgx, hx0]
      exact ratFinSum_eq_zero_of_nonneg hnn_g hs
    have hex0 : ∃ q0 : Fin m, g (v q0) = 0 := by
      by_cases hex : ∃ q0 : Fin m, g (v q0) = 0
      · exact hex
      · exfalso
        have hall1 : ∀ q : Fin m, g (v q) = 1 := fun q => by
          rcases hg01 (v q) (hv q) with h0 | h1
          · exact absurd ⟨q, h0⟩ hex
          · exact h1
        have hs1 : ratFinSum (fun q => lam q * g (v q)) = 1 := by
          rw [ratFinSum_congr (fun q => by rw [hall1 q, Rat.mul_one]), hw.2]
        rw [← hgx, hx0] at hs1
        exact absurd hs1 (by decide)
    rcases hex0 with ⟨q0, hq0⟩
    let v' : Fin m → ι → Rat := fun q => if g (v q) = 0 then v q else v q0
    refine ⟨m, lam, v', hw, fun q => ?_, ?_⟩
    · by_cases hq : g (v q) = 0
      · have hvq : v' q = v q := by simp [v', hq]
        rw [hvq]; exact ⟨hv q, hq⟩
      · have hvq : v' q = v q0 := by simp [v', hq]
        rw [hvq]; exact ⟨hv q0, hq0⟩
    · funext i
      simp only [convCombo]
      apply ratFinSum_congr
      intro q
      by_cases hq : g (v q) = 0
      · simp only [v', hq, ↓reduceIte]
      · have hvq : v' q = v q0 := by simp [v', hq]
        rw [hvq]
        have hq1 : g (v q) = 1 := by
          rcases hg01 (v q) (hv q) with h0 | h1
          · exact absurd h0 hq
          · exact h1
        have hzq := hz_all q
        rw [hq1, Rat.mul_one] at hzq
        rw [hzq, Rat.zero_mul, Rat.zero_mul]
  · have hz_all : ∀ q : Fin m, lam q * (1 - g (v q)) = 0 := by
      have hs : ratFinSum (fun q => lam q * (1 - g (v q))) = 0 := by
        rw [← h1gx, hx1]; grind
      exact ratFinSum_eq_zero_of_nonneg hnn_1g hs
    have hex1 : ∃ q1 : Fin m, g (v q1) = 1 := by
      by_cases hex : ∃ q1 : Fin m, g (v q1) = 1
      · exact hex
      · exfalso
        have hall0 : ∀ q : Fin m, g (v q) = 0 := fun q => by
          rcases hg01 (v q) (hv q) with h0 | h1
          · exact h0
          · exact absurd ⟨q, h1⟩ hex
        have hs0 : ratFinSum (fun q => lam q * g (v q)) = 0 := by
          rw [ratFinSum_congr (fun q => by rw [hall0 q, Rat.mul_zero]), ratFinSum_zero]
        rw [← hgx, hx1] at hs0
        exact absurd hs0 (by decide)
    rcases hex1 with ⟨q1, hq1⟩
    let v' : Fin m → ι → Rat := fun q => if g (v q) = 1 then v q else v q1
    refine ⟨m, lam, v', hw, fun q => ?_, ?_⟩
    · by_cases hq : g (v q) = 1
      · have hvq : v' q = v q := by simp [v', hq]
        rw [hvq]; exact ⟨hv q, hq⟩
      · have hvq : v' q = v q1 := by simp [v', hq]
        rw [hvq]; exact ⟨hv q1, hq1⟩
    · funext i
      simp only [convCombo]
      apply ratFinSum_congr
      intro q
      by_cases hq : g (v q) = 1
      · simp only [v', hq, ↓reduceIte]
      · have hvq : v' q = v q1 := by simp [v', hq]
        rw [hvq]
        have hq0 : g (v q) = 0 := by
          rcases hg01 (v q) (hv q) with h0 | h1
          · exact h0
          · exact absurd h1 hq
        have hzq := hz_all q
        rw [hq0] at hzq
        have hlamq : lam q = 0 := by grind
        rw [hlamq, Rat.zero_mul, Rat.zero_mul]
  · let t := g (convCombo lam v)
    have hex0 : ∃ q0 : Fin m, g (v q0) = 0 := by
      by_cases hex : ∃ q0 : Fin m, g (v q0) = 0
      · exact hex
      · exfalso
        have hall1 : ∀ q : Fin m, g (v q) = 1 := fun q => by
          rcases hg01 (v q) (hv q) with h0 | h1
          · exact absurd ⟨q, h0⟩ hex
          · exact h1
        have ht1 : g (convCombo lam v) = 1 := by
          rw [hgx, ratFinSum_congr (fun q => by rw [hall1 q, Rat.mul_one]), hw.2]
        have hne : g (convCombo lam v) ≠ 1 := by
          intro heq; rw [heq] at hlt1; exact absurd hlt1 (by decide)
        exact hne ht1
    have hex1 : ∃ q1 : Fin m, g (v q1) = 1 := by
      by_cases hex : ∃ q1 : Fin m, g (v q1) = 1
      · exact hex
      · exfalso
        have hall0 : ∀ q : Fin m, g (v q) = 0 := fun q => by
          rcases hg01 (v q) (hv q) with h0 | h1
          · exact h0
          · exact absurd ⟨q, h1⟩ hex
        have ht0 : g (convCombo lam v) = 0 := by
          rw [hgx, ratFinSum_congr (fun q => by rw [hall0 q, Rat.mul_zero]), ratFinSum_zero]
        have hne : g (convCombo lam v) ≠ 0 := by
          intro heq; rw [heq] at hgt0; exact absurd hgt0 (by decide)
        exact hne ht0
    rcases hex0 with ⟨q0, hq0⟩
    rcases hex1 with ⟨q1, hq1⟩
    have h1t_pos : 0 < 1 - t := by grind
    have h1t_ne : 1 - t ≠ 0 := fun h => by
      change 1 - g (convCombo lam v) = 0 at h
      have : g (convCombo lam v) = 1 := by grind
      rw [this] at hlt1; exact absurd hlt1 (by decide)
    have ht_ne : t ≠ 0 := fun h => by
      change g (convCombo lam v) = 0 at h
      rw [h] at hgt0; exact absurd hgt0 (by decide)
    let lam0 : Fin m → Rat := fun q => if g (v q) = 0 then lam q * (1 - t)⁻¹ else 0
    let v0 : Fin m → ι → Rat := fun q => if g (v q) = 0 then v q else v q0
    let lam1 : Fin m → Rat := fun q => if g (v q) = 1 then lam q * t⁻¹ else 0
    let v1 : Fin m → ι → Rat := fun q => if g (v q) = 1 then v q else v q1
    have hw0 : IsConvexWeights lam0 := by
      refine ⟨fun q => ?_, ?_⟩
      · by_cases hq : g (v q) = 0
        · simp only [lam0, hq, ↓reduceIte]
          exact Rat.mul_nonneg (hw.1 q) (Rat.le_of_lt (Rat.inv_pos.mpr h1t_pos))
        · simp only [lam0, hq, ↓reduceIte]; exact Rat.le_refl
      · have hsplit0 : ratFinSum lam0 =
            ratFinSum (fun q => lam q * (1 - g (v q))) * (1 - t)⁻¹ := by
          rw [← ratFinSum_mul_right]
          apply ratFinSum_congr
          intro q
          rcases hg01 (v q) (hv q) with h0 | h1
          · simp only [lam0, h0, ↓reduceIte]; grind
          · have hne : (1 : Rat) ≠ 0 := by decide
            simp only [lam0, h1, hne, ↓reduceIte]; grind
        rw [hsplit0, ← h1gx]
        exact Rat.mul_inv_cancel (1 - t) h1t_ne
    have hw1 : IsConvexWeights lam1 := by
      refine ⟨fun q => ?_, ?_⟩
      · by_cases hq : g (v q) = 1
        · simp only [lam1, hq, ↓reduceIte]
          exact Rat.mul_nonneg (hw.1 q) (Rat.le_of_lt (Rat.inv_pos.mpr hgt0))
        · simp only [lam1, hq, ↓reduceIte]; exact Rat.le_refl
      · have hsplit1 : ratFinSum lam1 =
            ratFinSum (fun q => lam q * g (v q)) * t⁻¹ := by
          rw [← ratFinSum_mul_right]
          apply ratFinSum_congr
          intro q
          rcases hg01 (v q) (hv q) with h0 | h1
          · have hne : (0 : Rat) ≠ 1 := by decide
            simp only [lam1, h0, hne, ↓reduceIte]; grind
          · simp only [lam1, h1, ↓reduceIte]; grind
        rw [hsplit1, ← hgx]
        exact Rat.mul_inv_cancel t ht_ne
    refine ⟨convCombo lam0 v0, convCombo lam1 v1, ?_, ?_, ?_⟩
    · refine ⟨m, lam0, v0, hw0, fun q => ?_, rfl⟩
      by_cases hq : g (v q) = 0
      · have hvq : v0 q = v q := by simp [v0, hq]
        rw [hvq]; exact ⟨hv q, hq⟩
      · have hvq : v0 q = v q0 := by simp [v0, hq]
        rw [hvq]; exact ⟨hv q0, hq0⟩
    · refine ⟨m, lam1, v1, hw1, fun q => ?_, rfl⟩
      by_cases hq : g (v q) = 1
      · have hvq : v1 q = v q := by simp [v1, hq]
        rw [hvq]; exact ⟨hv q, hq⟩
      · have hvq : v1 q = v q1 := by simp [v1, hq]
        rw [hvq]; exact ⟨hv q1, hq1⟩
    · funext i
      simp only [convCombo]
      rw [← ratFinSum_mul_left, ← ratFinSum_mul_left, ← ratFinSum_add]
      apply ratFinSum_congr
      intro q
      rcases hg01 (v q) (hv q) with h0 | h1
      · have hne : (0 : Rat) ≠ 1 := by decide
        simp only [lam0, v0, lam1, v1, h0, hne, ↓reduceIte, Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
        symm
        change (1 - t) * (lam q * (1 - t)⁻¹ * v q i) = lam q * v q i
        calc
          (1 - t) * (lam q * (1 - t)⁻¹ * v q i) =
              ((1 - t) * (1 - t)⁻¹) * (lam q * v q i) := by grind
          _ = 1 * (lam q * v q i) := by rw [Rat.mul_inv_cancel (1 - t) h1t_ne]
          _ = lam q * v q i := Rat.one_mul _
      · have hne : (1 : Rat) ≠ 0 := by decide
        simp only [lam0, v0, lam1, v1, h1, hne, ↓reduceIte, Rat.zero_mul, Rat.mul_zero, Rat.zero_add]
        symm
        change t * (lam q * t⁻¹ * v q i) = lam q * v q i
        calc
          t * (lam q * t⁻¹ * v q i) = (t * t⁻¹) * (lam q * v q i) := by grind
          _ = 1 * (lam q * v q i) := by rw [Rat.mul_inv_cancel t ht_ne]
          _ = lam q * v q i := Rat.one_mul _

/-- **Gluing Lemma (`Lemma 2` of `ErmelWalter18`, `0`-BB):**
Suppose `g₁ : ℚ^ι₁ → ℚ` and `g₂ : ℚ^ι₂ → ℚ` are affine functionals taking values in
`{0, 1}` on `S₁` and `S₂`, respectively. Then `Sum.elim x₁ x₂` belongs to
`conv({(v₁, v₂) ∈ S₁ × S₂ : g₁ v₁ = g₂ v₂})` iff `x₁ ∈ conv(S₁)`, `x₂ ∈ conv(S₂)`,
and `g₁ x₁ = g₂ x₂`. -/
theorem lemma2_gluing {ι₁ ι₂ : Type} {S₁ : (ι₁ → Rat) → Prop} {S₂ : (ι₂ → Rat) → Prop}
    {g₁ : (ι₁ → Rat) → Rat} {g₂ : (ι₂ → Rat) → Rat}
    (hg₁_aff : ∀ (m : Nat) (lam : Fin m → Rat) (v : Fin m → ι₁ → Rat),
      IsConvexWeights lam → g₁ (convCombo lam v) = ratFinSum (fun q => lam q * g₁ (v q)))
    (hg₂_aff : ∀ (m : Nat) (lam : Fin m → Rat) (v : Fin m → ι₂ → Rat),
      IsConvexWeights lam → g₂ (convCombo lam v) = ratFinSum (fun q => lam q * g₂ (v q)))
    (hg₁01 : ∀ v₁, S₁ v₁ → g₁ v₁ = 0 ∨ g₁ v₁ = 1)
    (hg₂01 : ∀ v₂, S₂ v₂ → g₂ v₂ = 0 ∨ g₂ v₂ = 1)
    (x₁ : ι₁ → Rat) (x₂ : ι₂ → Rat) :
    InConvHull (fun z : ι₁ ⊕ ι₂ → Rat =>
        S₁ (fun i => z (.inl i)) ∧ S₂ (fun j => z (.inr j)) ∧
        g₁ (fun i => z (.inl i)) = g₂ (fun j => z (.inr j)))
      (Sum.elim x₁ x₂) ↔
      InConvHull S₁ x₁ ∧ InConvHull S₂ x₂ ∧ g₁ x₁ = g₂ x₂ := by
  let Sglued : (ι₁ ⊕ ι₂ → Rat) → Prop := fun z =>
    S₁ (fun i => z (.inl i)) ∧ S₂ (fun j => z (.inr j)) ∧
    g₁ (fun i => z (.inl i)) = g₂ (fun j => z (.inr j))
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · exact inConvHull_proj_inl (fun z hz => hz.1) h
    · rcases h with ⟨m, lam, v, hw, hv, hxeq⟩
      refine ⟨m, lam, fun q j => v q (.inr j), hw, fun q => (hv q).2.1, ?_⟩
      funext j; exact congrFun hxeq (.inr j)
    · rcases h with ⟨m, lam, v, hw, hv, hxeq⟩
      have hx₁ : x₁ = convCombo lam (fun q i => v q (.inl i)) :=
        funext (fun i => congrFun hxeq (.inl i))
      have hx₂ : x₂ = convCombo lam (fun q j => v q (.inr j)) :=
        funext (fun j => congrFun hxeq (.inr j))
      rw [hx₁, hx₂, hg₁_aff m lam _ hw, hg₂_aff m lam _ hw]
      exact ratFinSum_congr (fun q => by rw [(hv q).2.2])
  · rintro ⟨hx₁, hx₂, hgeq⟩
    have hsp₁ := split_convHull_01 hg₁_aff hg₁01 hx₁
    have hsp₂ := split_convHull_01 hg₂_aff hg₂01 hx₂
    have h1_bounds : 0 ≤ g₁ x₁ ∧ g₁ x₁ ≤ 1 := by
      rcases hx₁ with ⟨m, lam, v, hw, hv, rfl⟩
      rw [hg₁_aff m lam v hw]
      have h0 : ratFinSum (fun q => lam q * 0) ≤ ratFinSum (fun q => lam q * g₁ (v q)) :=
        ratFinSum_le (fun q => Rat.mul_le_mul_of_nonneg_left (by
          rcases hg₁01 (v q) (hv q) with h | h
          · rw [h]; exact Rat.le_refl
          · rw [h]; decide) (hw.1 q))
      have h1 : ratFinSum (fun q => lam q * g₁ (v q)) ≤ ratFinSum (fun q => lam q * 1) :=
        ratFinSum_le (fun q => Rat.mul_le_mul_of_nonneg_left (by
          rcases hg₁01 (v q) (hv q) with h | h
          · rw [h]; decide
          · rw [h]; exact Rat.le_refl) (hw.1 q))
      rw [ratFinSum_mul_right, Rat.mul_zero] at h0
      rw [ratFinSum_mul_right, Rat.mul_one, hw.2] at h1
      exact ⟨h0, h1⟩
    by_cases ht0 : g₁ x₁ = 0
    · have ht0' : g₂ x₂ = 0 := by rw [← hgeq, ht0]
      exact inConvHull_mono (fun z hz => ⟨hz.1.1, hz.2.1, hz.1.2.trans hz.2.2.symm⟩)
        (inConvHull_prod (hsp₁.1 ht0) (hsp₂.1 ht0'))
    · by_cases ht1 : g₁ x₁ = 1
      · have ht1' : g₂ x₂ = 1 := by rw [← hgeq, ht1]
        exact inConvHull_mono (fun z hz => ⟨hz.1.1, hz.2.1, hz.1.2.trans hz.2.2.symm⟩)
          (inConvHull_prod (hsp₁.2.1 ht1) (hsp₂.2.1 ht1'))
      · have hgt0 : 0 < g₁ x₁ := Rat.lt_of_le_of_ne h1_bounds.1 (Ne.symm ht0)
        have hlt1 : g₁ x₁ < 1 := Rat.lt_of_le_of_ne h1_bounds.2 ht1
        have hgt0' : 0 < g₂ x₂ := by rw [← hgeq]; exact hgt0
        have hlt1' : g₂ x₂ < 1 := by rw [← hgeq]; exact hlt1
        obtain ⟨x10, x11, hx10, hx11, hdecomp₁⟩ := hsp₁.2.2 hgt0 hlt1
        obtain ⟨x20, x21, hx20, hx21, hdecomp₂⟩ := hsp₂.2.2 hgt0' hlt1'
        have hp0 : InConvHull Sglued (Sum.elim x10 x20) :=
          inConvHull_mono (fun z hz => ⟨hz.1.1, hz.2.1, hz.1.2.trans hz.2.2.symm⟩)
            (inConvHull_prod hx10 hx20)
        have hp1 : InConvHull Sglued (Sum.elim x11 x21) :=
          inConvHull_mono (fun z hz => ⟨hz.1.1, hz.2.1, hz.1.2.trans hz.2.2.symm⟩)
            (inConvHull_prod hx11 hx21)
        have hcomb := inConvHull_convex2 hp0 hp1 (Rat.le_of_lt hgt0) h1_bounds.2
        have heq : (fun s => (1 - g₁ x₁) * Sum.elim x10 x20 s +
            g₁ x₁ * Sum.elim x11 x21 s) = Sum.elim x₁ x₂ := by
          funext s
          cases s with
          | inl i => simpa [Sum.elim_inl] using (congrFun hdecomp₁ i).symm
          | inr j => simpa [Sum.elim_inr, hgeq] using (congrFun hdecomp₂ j).symm
        rw [heq] at hcomb
        exact hcomb

/-! ## Section 3: Constructive `0`-BB Proof of Jeroslow's Theorem for `P_even^{1_n}` -/

-- Extension of a `Fin n → Bool` vector by appending one Boolean coordinate `b`
private def boolSnoc {n : Nat} (f : Fin n → Bool) (b : Bool) : Fin (n + 1) → Bool :=
  fun i => if h : i.val < n then f ⟨i.val, h⟩ else b

-- Complete explicit enumeration of all `2^n` vectors in `Fin n → Bool`
private def allBoolVecs : (n : Nat) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n + 1 =>
    (allBoolVecs n).map (fun f => boolSnoc f false) ++
    (allBoolVecs n).map (fun f => boolSnoc f true)

private theorem mem_allBoolVecs {n : Nat} (F : Fin n → Bool) : F ∈ allBoolVecs n := by
  induction n with
  | zero =>
    have h : F = Fin.elim0 := funext (fun i => Fin.elim0 i)
    subst h
    simp [allBoolVecs]
  | succ n ih =>
    let f : Fin n → Bool := fun i => F i.castSucc
    let b : Bool := F ⟨n, Nat.lt_succ_self n⟩
    have hF : F = boolSnoc f b := by
      funext i
      by_cases hi : i.val < n
      · simp [boolSnoc, f, hi]
      · have hin : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; omega)
        subst hin
        simp [boolSnoc, b]
    rw [hF]
    cases hb : b
    · apply List.mem_append_left
      exact List.mem_map_of_mem (ih f)
    · apply List.mem_append_right
      exact List.mem_map_of_mem (ih f)

private theorem finSum_snoc {n : Nat} (f : Fin (n + 1) → Nat) :
    PNP.FMP82FullBasisFormulaCore.finSum f =
      PNP.FMP82FullBasisFormulaCore.finSum (fun i : Fin n => f i.castSucc) +
      f ⟨n, Nat.lt_succ_self n⟩ := by
  apply Rat.natCast_inj.mp
  have hs := ratFinSum_snoc (fun i : Fin (n + 1) => (f i : Rat))
  rw [ratFinSum_natCast] at hs
  rw [Rat.natCast_add, hs, ratFinSum_natCast]

private theorem boolWeight_xor_even {n : Nat} (F₁ F₂ : Fin n → Bool)
    (hpar : PNP.FMP82FullBasisFormulaCore.finCount F₁ % 2 =
            PNP.FMP82FullBasisFormulaCore.finCount F₂ % 2) :
    PNP.FMP82FullBasisFormulaCore.finCount (fun i => xor (F₁ i) (F₂ i)) % 2 = 0 := by
  suffices ∀ (k : Nat) (A B : Fin k → Bool),
      (PNP.FMP82FullBasisFormulaCore.finCount A + PNP.FMP82FullBasisFormulaCore.finCount B +
        PNP.FMP82FullBasisFormulaCore.finCount (fun i => xor (A i) (B i))) % 2 = 0 by
    have h := this n F₁ F₂
    omega
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro A B
    let A' : Fin k → Bool := fun i => A i.castSucc
    let B' : Fin k → Bool := fun i => B i.castSucc
    have ih' := ih A' B'
    have hsplit : ∀ (p : Fin (k + 1) → Bool),
        PNP.FMP82FullBasisFormulaCore.finCount p =
          PNP.FMP82FullBasisFormulaCore.finCount (fun i : Fin k => p i.castSucc) +
          if p ⟨k, Nat.lt_succ_self k⟩ then 1 else 0 := by
      intro p
      unfold PNP.FMP82FullBasisFormulaCore.finCount
      rw [finSum_snoc]
    rw [hsplit A, hsplit B, hsplit (fun i => xor (A i) (B i))]
    change (PNP.FMP82FullBasisFormulaCore.finCount A' + (if A ⟨k, _⟩ then 1 else 0) +
      (PNP.FMP82FullBasisFormulaCore.finCount B' + (if B ⟨k, _⟩ then 1 else 0)) +
      (PNP.FMP82FullBasisFormulaCore.finCount (fun i => xor (A' i) (B' i)) +
        if xor (A ⟨k, _⟩) (B ⟨k, _⟩) then 1 else 0)) % 2 = 0
    cases A ⟨k, Nat.lt_succ_self k⟩ <;> cases B ⟨k, Nat.lt_succ_self k⟩ <;> simp <;> omega

-- Helper: list filter count monotonicity and strict increase
private theorem list_filter_length_le {α : Type} (l : List α) (p q : α → Bool)
    (hsub : ∀ a ∈ l, p a = true → q a = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons y l ih =>
    have hsub' : ∀ a ∈ l, p a = true → q a = true := fun a ha => hsub a (by simp [ha])
    have hy := hsub y (by simp)
    have hrec := ih hsub'
    cases hpy : p y
    · cases hqy : q y <;> simp [List.filter, hpy, hqy] <;> omega
    · have hqy := hy hpy
      simp [List.filter, hpy, hqy, hrec]

private theorem list_filter_length_lt {α : Type} (l : List α) (p q : α → Bool)
    (hsub : ∀ a ∈ l, p a = true → q a = true) {a0 : α} (ha0 : a0 ∈ l)
    (hp0 : p a0 = false) (hq0 : q a0 = true) :
    (l.filter p).length < (l.filter q).length := by
  revert hsub ha0
  induction l with
  | nil => intro _ ha0; cases ha0
  | cons x l ih =>
    intro hsub ha0
    simp only [List.mem_cons] at ha0
    have hsub' : ∀ a ∈ l, p a = true → q a = true := fun a ha => hsub a (by simp [ha])
    rcases ha0 with rfl | ha0'
    · have hle := list_filter_length_le l p q hsub'
      simp [List.filter, hp0, hq0]
      omega
    · have hrec := ih hsub' ha0'
      have hx := hsub x (by simp)
      cases hpx : p x
      · cases hqx : q x <;> simp [List.filter, hpx, hqx] <;> omega
      · have hqx := hx hpx
        simp [List.filter, hpx, hqx, hrec]

-- Minimum over a `List Rat` starting from `init`
private def ratListMin (init : Rat) : List Rat → Rat
  | [] => init
  | a :: l => min a (ratListMin init l)

private theorem ratListMin_le_init (init : Rat) (l : List Rat) : ratListMin init l ≤ init := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih => simp only [ratListMin]; grind

private theorem ratListMin_le_mem (init : Rat) (l : List Rat) {u : Rat} (hu : u ∈ l) :
    ratListMin init l ≤ u := by
  induction l with
  | nil => cases hu
  | cons a l ih =>
    simp only [List.mem_cons] at hu
    simp only [ratListMin]
    rcases hu with rfl | hu'
    · grind
    · have := ih hu'; grind

private theorem ratListMin_pos (init : Rat) (l : List Rat) (h0 : 0 < init)
    (hl : ∀ u ∈ l, 0 < u) : 0 < ratListMin init l := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    simp only [ratListMin]
    have ha := hl a (by simp)
    have hrec := ih (fun u hu => hl u (by simp [hu]))
    grind

private theorem ratListMin_mem (init : Rat) (l : List Rat) :
    ratListMin init l = init ∨ ∃ u ∈ l, ratListMin init l = u := by
  induction l with
  | nil => left; rfl
  | cons a l ih =>
    simp only [ratListMin]
    by_cases h : a ≤ ratListMin init l
    · right; refine ⟨a, by simp, by grind⟩
    · have hm : min a (ratListMin init l) = ratListMin init l := by grind
      rw [hm]
      rcases ih with h0 | ⟨u, hu, heq⟩
      · left; exact h0
      · right; exact ⟨u, by simp [hu], heq⟩

-- Fractional coordinate indicator and counts for constructive Jeroslow induction
private def isFrac {n : Nat} (x : Fin n → Rat) (i : Fin n) : Bool :=
  decide (0 < x i ∧ x i < 1)

private def fracCount {n : Nat} (x : Fin n → Rat) : Nat :=
  PNP.FMP82FullBasisFormulaCore.finCount (isFrac x)

private def oddVecsList (n : Nat) : List (Fin n → Bool) :=
  (allBoolVecs n).filter (fun F => decide (PNP.FMP82FullBasisFormulaCore.finCount F % 2 = 1))

private def tightOddCount {n : Nat} (x : Fin n → Rat) : Nat :=
  ((oddVecsList n).filter (fun F => decide (parityCutVal x F = 1))).length

private def jeroslowMeasure {n : Nat} (x : Fin n → Rat) : Nat :=
  fracCount x * ((oddVecsList n).length + 1) + ((oddVecsList n).length - tightOddCount x)

-- Cross-pair obstruction: `(T10 ∪ T01)` and `(T11 ∪ T00)` cannot simultaneously hold tight cuts
private theorem jeroslow_no_cross_pair {n : Nat} {x : Fin n → Rat}
    (h01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) {a b : Fin n} (hab : a ≠ b)
    (ha : 0 < x a ∧ x a < 1) (hb : 0 < x b ∧ x b < 1)
    {F₁ F₂ : Fin n → Bool}
    (hodd₁ : PNP.FMP82FullBasisFormulaCore.finCount F₁ % 2 = 1)
    (hodd₂ : PNP.FMP82FullBasisFormulaCore.finCount F₂ % 2 = 1)
    (ht₁ : parityCutVal x F₁ = 1) (ht₂ : parityCutVal x F₂ = 1)
    (hdiff₁ : F₁ a ≠ F₁ b) (hsame₂ : F₂ a = F₂ b) : False := by
  let d : Fin n → Bool := fun i => xor (F₁ i) (F₂ i)
  have hev : PNP.FMP82FullBasisFormulaCore.finCount d % 2 = 0 :=
    boolWeight_xor_even F₁ F₂ (by omega)
  have h1ab : d a = true ∨ d b = true := by
    cases ha1 : F₁ a <;> cases ha2 : F₂ a <;> cases hb1 : F₁ b <;> cases hb2 : F₂ b <;>
      simp_all [d]
  have hd_pos : 1 ≤ PNP.FMP82FullBasisFormulaCore.finCount d := by
    rcases h1ab with hda | hdb
    · exact PNP.FMP82FullBasisFormulaCore.finCount_pos_of_mem d hda
    · exact PNP.FMP82FullBasisFormulaCore.finCount_pos_of_mem d hdb
  have hd_ge2 : 2 ≤ PNP.FMP82FullBasisFormulaCore.finCount d := by omega
  have hex_c : ∃ c : Fin n, c ≠ a ∧ c ≠ b ∧ d c = true := by
    by_cases hc : ∃ c : Fin n, c ≠ a ∧ c ≠ b ∧ d c = true
    · exact hc
    · exfalso
      have hle : PNP.FMP82FullBasisFormulaCore.finCount d ≤
          PNP.FMP82FullBasisFormulaCore.finCount (fun i : Fin n => decide (i = a) || decide (i = b)) := by
        apply PNP.FMP82FullBasisFormulaCore.finCount_le_finCount
        intro i hi
        by_cases hia : i = a
        · simp [hia]
        · by_cases hib : i = b
          · simp [hib]
          · exact absurd ⟨i, hia, hib, hi⟩ hc
      have hle2 : PNP.FMP82FullBasisFormulaCore.finCount (fun i : Fin n => decide (i = a) || decide (i = b)) ≤
          1 + 1 := by
        have hp : ∀ i : Fin n, (if decide (i = a) || decide (i = b) then 1 else 0) ≤
            (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
          intro i
          by_cases hia : i = a <;> by_cases hib : i = b <;> simp [hia, hib]
        unfold PNP.FMP82FullBasisFormulaCore.finCount
        have hs1 := PNP.FMP82FullBasisFormulaCore.finSum_le_finSum hp
        rw [PNP.FMP82FullBasisFormulaCore.finSum_add,
            PNP.FMP82FullBasisFormulaCore.finSum_indicator,
            PNP.FMP82FullBasisFormulaCore.finSum_indicator] at hs1
        exact hs1
      -- Exactly one of `d a, d b` is `true` because `F₁ a ≠ F₁ b` and `F₂ a = F₂ b`
      have h1only : (if d a then 1 else 0) + (if d b then 1 else 0) = 1 := by
        cases ha1 : F₁ a <;> cases ha2 : F₂ a <;> cases hb1 : F₁ b <;> cases hb2 : F₂ b <;>
          simp_all [d]
      have hd1 : PNP.FMP82FullBasisFormulaCore.finCount d ≤ 1 := by
        unfold PNP.FMP82FullBasisFormulaCore.finCount
        have hle_ab : ∀ i : Fin n, (if d i then 1 else 0) ≤
            (if i = a then (if d a then 1 else 0) else 0) +
            (if i = b then (if d b then 1 else 0) else 0) := by
          intro i
          by_cases hia : i = a
          · subst hia; simp [hab]
          · by_cases hib : i = b
            · subst hib; simp [hia]
            · have hdi : d i = false := by
                cases h : d i
                · rfl
                · exact absurd ⟨i, hia, hib, h⟩ hc
              simp [hia, hib, hdi]
        have hs1 := PNP.FMP82FullBasisFormulaCore.finSum_le_finSum hle_ab
        rw [PNP.FMP82FullBasisFormulaCore.finSum_add] at hs1
        have hsA : PNP.FMP82FullBasisFormulaCore.finSum (fun i : Fin n => if i = a then (if d a then 1 else 0) else 0) =
            if d a then 1 else 0 := by
          by_cases hda : d a
          · simp [hda, PNP.FMP82FullBasisFormulaCore.finSum_indicator]
          · simp only [hda]
            rw [PNP.FMP82FullBasisFormulaCore.finSum_congr (g := fun _ => 0)]
            · exact PNP.FMP82FullBasisFormulaCore.finSum_zero
            · intro i; by_cases h : i = a <;> simp [h]
        have hsB : PNP.FMP82FullBasisFormulaCore.finSum (fun i : Fin n => if i = b then (if d b then 1 else 0) else 0) =
            if d b then 1 else 0 := by
          by_cases hdb : d b
          · simp [hdb, PNP.FMP82FullBasisFormulaCore.finSum_indicator]
          · simp only [hdb]
            rw [PNP.FMP82FullBasisFormulaCore.finSum_congr (g := fun _ => 0)]
            · exact PNP.FMP82FullBasisFormulaCore.finSum_zero
            · intro i; by_cases h : i = b <;> simp [h]
        rw [hsA, hsB, h1only] at hs1
        exact hs1
      omega
  rcases hex_c with ⟨c, hca, hcb, hdc⟩
  let term : Fin n → Rat := fun i =>
    (if F₁ i then 1 - x i else x i) + (if F₂ i then 1 - x i else x i)
  have hterm_nn : ∀ i, 0 ≤ term i := fun i => by
    have hi := h01 i
    cases F₁ i <;> cases F₂ i <;> simp only [term] <;> grind
  have hdiff_one : ∀ i, F₁ i ≠ F₂ i → term i = 1 := fun i hne => by
    cases h1 : F₁ i <;> cases h2 : F₂ i <;> simp only [term, h1, h2] at * <;>
      first | exact absurd (h1.trans h2.symm) hne | grind
  have hterm_c : term c = 1 := hdiff_one c (by cases h1 : F₁ c <;> cases h2 : F₂ c <;> simp_all [d])
  have hsum_ab : 1 < term a + term b := by
    have ha_sum : F₁ a ≠ F₂ a ∨ F₁ b ≠ F₂ b := by
      cases ha1 : F₁ a <;> cases ha2 : F₂ a <;> cases hb1 : F₁ b <;> cases hb2 : F₂ b <;>
        simp_all
    by_cases hda : F₁ a ≠ F₂ a
    · have hta : term a = 1 := hdiff_one a hda
      have hsb : F₁ b = F₂ b := by
        cases ha1 : F₁ a <;> cases ha2 : F₂ a <;> cases hb1 : F₁ b <;> cases hb2 : F₂ b <;>
          simp_all
      have htb_pos : 0 < term b := by
        cases h1b : F₁ b <;> simp only [term, h1b, ← hsb] <;> grind
      grind
    · have hdb : F₁ b ≠ F₂ b := by rcases ha_sum with h | h; exact absurd h hda; exact h
      have htb : term b = 1 := hdiff_one b hdb
      have hsa : F₁ a = F₂ a := by cases h : F₁ a == F₂ a <;> simp_all
      have hta_pos : 0 < term a := by
        cases h1a : F₁ a <;> simp only [term, h1a, ← hsa] <;> grind
      grind
  have hlow : ∀ i : Fin n,
      (if i = a then term a else if i = b then term b else if i = c then term c else 0) ≤ term i := by
    intro i
    by_cases hia : i = a
    · subst hia; simp
    · by_cases hib : i = b
      · subst hib; simp [hia]
      · by_cases hic : i = c
        · subst hic; simp [hia, hib]
        · simp [hia, hib, hic]; exact hterm_nn i
  have hsum1 := ratFinSum_le hlow
  have hsum_3 : ratFinSum (fun i : Fin n =>
      if i = a then term a else if i = b then term b else if i = c then term c else 0) =
      term a + term b + term c := by
    have heq : (fun i : Fin n =>
        if i = a then term a else if i = b then term b else if i = c then term c else 0) =
        fun i : Fin n =>
          (if i = a then term a else 0) + (if i = b then term b else 0) +
          (if i = c then term c else 0) := by
      funext i
      by_cases hia : i = a <;> by_cases hib : i = b <;> by_cases hic : i = c <;>
        simp [hia, hib, hic, hab, hca.symm, hcb.symm] <;> grind
    rw [heq, ratFinSum_add, ratFinSum_add]
    have hsA : ratFinSum (fun i : Fin n => if i = a then term a else 0) = term a := by
      have hi : (fun i : Fin n => if i = a then term a else 0) =
          fun i : Fin n => (if i = a then 1 else 0) * term a := by
        funext i; by_cases h : i = a <;> simp [h, Rat.one_mul, Rat.zero_mul]
      rw [hi, ratFinSum_mul_right, ratFinSum_indicator, Rat.one_mul]
    have hsB : ratFinSum (fun i : Fin n => if i = b then term b else 0) = term b := by
      have hi : (fun i : Fin n => if i = b then term b else 0) =
          fun i : Fin n => (if i = b then 1 else 0) * term b := by
        funext i; by_cases h : i = b <;> simp [h, Rat.one_mul, Rat.zero_mul]
      rw [hi, ratFinSum_mul_right, ratFinSum_indicator, Rat.one_mul]
    have hsC : ratFinSum (fun i : Fin n => if i = c then term c else 0) = term c := by
      have hi : (fun i : Fin n => if i = c then term c else 0) =
          fun i : Fin n => (if i = c then 1 else 0) * term c := by
        funext i; by_cases h : i = c <;> simp [h, Rat.one_mul, Rat.zero_mul]
      rw [hi, ratFinSum_mul_right, ratFinSum_indicator, Rat.one_mul]
    rw [hsA, hsB, hsC]
  have htot : ratFinSum term = parityCutVal x F₁ + parityCutVal x F₂ := by
    unfold parityCutVal
    rw [← ratFinSum_add]
  rw [hsum_3, htot, ht₁, ht₂] at hsum1
  grind

-- Perturbation vector `e_a + s e_b` (`s ∈ {-1, 1}`) and slope of `parityCutVal (·) F`
private def deltaVec {n : Nat} (a b : Fin n) (s : Rat) (i : Fin n) : Rat :=
  if i = a then 1 else if i = b then s else 0

private def cutSlope {n : Nat} (a b : Fin n) (s : Rat) (F : Fin n → Bool) : Rat :=
  (if F a then (-1 : Rat) else 1) + s * (if F b then (-1 : Rat) else 1)

private theorem parityCutVal_perturb {n : Nat} (x : Fin n → Rat) {a b : Fin n} (hab : a ≠ b)
    (s t : Rat) (F : Fin n → Bool) :
    parityCutVal (fun i => x i + t * deltaVec a b s i) F =
      parityCutVal x F + t * cutSlope a b s F := by
  unfold parityCutVal
  have hdiff : ratFinSum (fun i => if F i then 1 - (x i + t * deltaVec a b s i) else x i + t * deltaVec a b s i) -
      ratFinSum (fun i => if F i then 1 - x i else x i) =
      ratFinSum (fun i : Fin n =>
        (if i = a then t * (if F a then (-1 : Rat) else 1) else 0) +
        (if i = b then t * (s * (if F b then (-1 : Rat) else 1)) else 0)) := by
    rw [← ratFinSum_sub]
    apply ratFinSum_congr
    intro i
    by_cases hia : i = a
    · subst hia
      cases hfa : F i <;> simp [deltaVec, hab, Rat.add_zero] <;> grind
    · by_cases hib : i = b
      · subst hib
        cases hfb : F i <;> simp [deltaVec, hia, Rat.zero_add] <;> grind
      · cases hfi : F i <;> simp [deltaVec, hia, hib, Rat.mul_zero, Rat.add_zero] <;> grind
  rw [ratFinSum_add] at hdiff
  have hsA : ratFinSum (fun i : Fin n => if i = a then t * (if F a then (-1 : Rat) else 1) else 0) =
      t * (if F a then (-1 : Rat) else 1) := by
    have hi : (fun i : Fin n => if i = a then t * (if F a then (-1 : Rat) else 1) else 0) =
        fun i => (if i = a then 1 else 0) * (t * (if F a then (-1 : Rat) else 1)) := by
      funext i; by_cases h : i = a <;> simp [h, Rat.one_mul, Rat.zero_mul]
    rw [hi, ratFinSum_mul_right, ratFinSum_indicator, Rat.one_mul]
  have hsB : ratFinSum (fun i : Fin n => if i = b then t * (s * (if F b then (-1 : Rat) else 1)) else 0) =
      t * (s * (if F b then (-1 : Rat) else 1)) := by
    have hi : (fun i : Fin n => if i = b then t * (s * (if F b then (-1 : Rat) else 1)) else 0) =
        fun i => (if i = b then 1 else 0) * (t * (s * (if F b then (-1 : Rat) else 1))) := by
      funext i; by_cases h : i = b <;> simp [h, Rat.one_mul, Rat.zero_mul]
    rw [hi, ratFinSum_mul_right, ratFinSum_indicator, Rat.one_mul]
  rw [hsA, hsB] at hdiff
  unfold cutSlope
  grind

-- Single Jeroslow split step at `(a, b, s)` reducing `jeroslowMeasure` on both endpoints
private theorem jeroslow_split_step {n : Nat} {x : Fin n → Rat}
    (h01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hcut : ∀ F : Fin n → Bool, PNP.FMP82FullBasisFormulaCore.finCount F % 2 = 1 →
      1 ≤ parityCutVal x F)
    {a b : Fin n} (hab : a ≠ b) (ha : 0 < x a ∧ x a < 1) (hb : 0 < x b ∧ x b < 1)
    {s : Rat} (hs : s = -1 ∨ s = 1)
    (hno_tight : ∀ F : Fin n → Bool, PNP.FMP82FullBasisFormulaCore.finCount F % 2 = 1 →
      cutSlope a b s F ≠ 0 → parityCutVal x F ≠ 1) :
    ∃ (xPos xNeg : Fin n → Rat) (lam : Rat),
      0 ≤ lam ∧ lam ≤ 1 ∧
      x = (fun i => (1 - lam) * xPos i + lam * xNeg i) ∧
      (∀ i, 0 ≤ xPos i ∧ xPos i ≤ 1) ∧
      (∀ F, PNP.FMP82FullBasisFormulaCore.finCount F % 2 = 1 → 1 ≤ parityCutVal xPos F) ∧
      jeroslowMeasure xPos < jeroslowMeasure x ∧
      (∀ i, 0 ≤ xNeg i ∧ xNeg i ≤ 1) ∧
      (∀ F, PNP.FMP82FullBasisFormulaCore.finCount F % 2 = 1 → 1 ≤ parityCutVal xNeg F) ∧
      jeroslowMeasure xNeg < jeroslowMeasure x := by
  let half : Rat := (2 : Rat)⁻¹
  have h2ne : (2 : Rat) ≠ 0 := by decide
  have h2half : (2 : Rat) * half = 1 := Rat.mul_inv_cancel (2 : Rat) h2ne
  have hhalf_pos : 0 < half := Rat.inv_pos.mpr (by decide : (0 : Rat) < 2)
  let oddNeg := (oddVecsList n).filter (fun F => decide (cutSlope a b s F = -2))
  let oddPos := (oddVecsList n).filter (fun F => decide (cutSlope a b s F = 2))
  let slacksNeg := oddNeg.map (fun F => (parityCutVal x F - 1) * half)
  let slacksPos := oddPos.map (fun F => (parityCutVal x F - 1) * half)
  let capA_pos : Rat := 1 - x a
  let capB_pos : Rat := if s = 1 then 1 - x b else x b
  let tPos : Rat := ratListMin (min capA_pos capB_pos) slacksNeg
  let capA_neg : Rat := x a
  let capB_neg : Rat := if s = 1 then x b else 1 - x b
  let tNeg : Rat := ratListMin (min capA_neg capB_neg) slacksPos
  have hcap_pos_gt : 0 < min capA_pos capB_pos := by
    by_cases hs1 : s = 1
    · simp only [capA_pos, capB_pos, hs1, ↓reduceIte]; grind
    · have hs' : s = -1 := by rcases hs with h | h; exact h; exact absurd h hs1
      simp only [capA_pos, capB_pos, hs1, ↓reduceIte]; grind
  have hcap_neg_gt : 0 < min capA_neg capB_neg := by
    by_cases hs1 : s = 1
    · simp only [capA_neg, capB_neg, hs1, ↓reduceIte]; grind
    · simp only [capA_neg, capB_neg, hs1, ↓reduceIte]; grind
  have hslNeg_pos : ∀ u ∈ slacksNeg, 0 < u := by
    intro u hu
    simp only [slacksNeg, List.mem_map] at hu
    rcases hu with ⟨F, hF, rfl⟩
    simp only [oddNeg, List.mem_filter, oddVecsList, decide_eq_true_eq] at hF
    have hge1 := hcut F hF.1.2
    have hne1 := hno_tight F hF.1.2 (by rw [hF.2]; decide)
    have hgt1 : 1 < parityCutVal x F := Rat.lt_of_le_of_ne hge1 (Ne.symm hne1)
    exact rat_mul_pos (by grind) hhalf_pos
  have hslPos_pos : ∀ u ∈ slacksPos, 0 < u := by
    intro u hu
    simp only [slacksPos, List.mem_map] at hu
    rcases hu with ⟨F, hF, rfl⟩
    simp only [oddPos, List.mem_filter, oddVecsList, decide_eq_true_eq] at hF
    have hge1 := hcut F hF.1.2
    have hne1 := hno_tight F hF.1.2 (by rw [hF.2]; decide)
    have hgt1 : 1 < parityCutVal x F := Rat.lt_of_le_of_ne hge1 (Ne.symm hne1)
    exact rat_mul_pos (by grind) hhalf_pos
  have htPos_pos : 0 < tPos := ratListMin_pos _ _ hcap_pos_gt hslNeg_pos
  have htNeg_pos : 0 < tNeg := ratListMin_pos _ _ hcap_neg_gt hslPos_pos
  let xPos : Fin n → Rat := fun i => x i + tPos * deltaVec a b s i
  let xNeg : Fin n → Rat := fun i => x i - tNeg * deltaVec a b s i
  have hxNeg_eq : xNeg = fun i => x i + (-tNeg) * deltaVec a b s i := by
    funext i; simp only [xNeg]; grind
  have hsum_t_pos : 0 < tPos + tNeg := by grind
  have hsum_t_ne : tPos + tNeg ≠ 0 := fun h => by rw [h] at hsum_t_pos; exact absurd hsum_t_pos (by decide)
  let lamW : Rat := tPos * (tPos + tNeg)⁻¹
  have hlam_bounds : 0 ≤ lamW ∧ lamW ≤ 1 := by
    have hinv := Rat.inv_pos.mpr hsum_t_pos
    have h0 : 0 ≤ lamW := Rat.mul_nonneg (Rat.le_of_lt htPos_pos) (Rat.le_of_lt hinv)
    have h1 : lamW ≤ 1 := by
      have hm : tPos * (tPos + tNeg)⁻¹ ≤ (tPos + tNeg) * (tPos + tNeg)⁻¹ :=
        Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt hinv)
      rwa [Rat.mul_inv_cancel (tPos + tNeg) hsum_t_ne] at hm
    exact ⟨h0, h1⟩
  have hx_comb : x = fun i => (1 - lamW) * xPos i + lamW * xNeg i := by
    funext i
    have h1w : 1 - lamW = tNeg * (tPos + tNeg)⁻¹ := by
      calc
        1 - tPos * (tPos + tNeg)⁻¹ = (tPos + tNeg) * (tPos + tNeg)⁻¹ - tPos * (tPos + tNeg)⁻¹ := by
          rw [Rat.mul_inv_cancel (tPos + tNeg) hsum_t_ne]
        _ = tNeg * (tPos + tNeg)⁻¹ := by grind
    rw [h1w]
    simp only [xPos, xNeg]
    symm
    calc
      tNeg * (tPos + tNeg)⁻¹ * (x i + tPos * deltaVec a b s i) +
          tPos * (tPos + tNeg)⁻¹ * (x i - tNeg * deltaVec a b s i) =
          (tPos + tNeg) * (tPos + tNeg)⁻¹ * x i := by grind
      _ = 1 * x i := by rw [Rat.mul_inv_cancel (tPos + tNeg) hsum_t_ne]
      _ = x i := Rat.one_mul _
  have hslope_cases : ∀ F : Fin n → Bool,
      cutSlope a b s F = 0 ∨ cutSlope a b s F = -2 ∨ cutSlope a b s F = 2 := by
    intro F
    unfold cutSlope
    rcases hs with rfl | rfl <;> cases F a <;> cases F b <;> simp <;> grind
  have htPos_cap : tPos ≤ capA_pos ∧ tPos ≤ capB_pos := by
    have hmin := ratListMin_le_init (min capA_pos capB_pos) slacksNeg
    exact ⟨by grind, by grind⟩
  have htNeg_cap : tNeg ≤ capA_neg ∧ tNeg ≤ capB_neg := by
    have hmin := ratListMin_le_init (min capA_neg capB_neg) slacksPos
    exact ⟨by grind, by grind⟩
  have hxPos_01 : ∀ i, 0 ≤ xPos i ∧ xPos i ≤ 1 := by
    intro i
    by_cases hia : i = a
    · subst hia; simp only [xPos, deltaVec, ↓reduceIte, Rat.mul_one]
      have := htPos_cap.1; simp only [capA_pos] at this; grind
    · by_cases hib : i = b
      · subst hib; simp only [xPos, deltaVec, hia, ↓reduceIte]
        have := htPos_cap.2
        rcases hs with rfl | rfl
        · have hne : (-1 : Rat) ≠ 1 := by decide
          simp only [capB_pos, hne, ↓reduceIte] at this; grind
        · simp only [capB_pos, ↓reduceIte] at this; grind
      · simp only [xPos, deltaVec, hia, hib, ↓reduceIte, Rat.mul_zero, Rat.add_zero]
        exact h01 i
  have hxNeg_01 : ∀ i, 0 ≤ xNeg i ∧ xNeg i ≤ 1 := by
    intro i
    by_cases hia : i = a
    · subst hia; simp only [xNeg, deltaVec, ↓reduceIte, Rat.mul_one]
      have := htNeg_cap.1; simp only [capA_neg] at this; grind
    · by_cases hib : i = b
      · subst hib; simp only [xNeg, deltaVec, hia, ↓reduceIte]
        have := htNeg_cap.2
        rcases hs with rfl | rfl
        · have hne : (-1 : Rat) ≠ 1 := by decide
          simp only [capB_neg, hne, ↓reduceIte] at this; grind
        · simp only [capB_neg, ↓reduceIte] at this; grind
      · simp only [xNeg, deltaVec, hia, hib, ↓reduceIte, Rat.mul_zero]; grind
  have hxPos_cut : ∀ F, PNP.FMP82FullBasisFormulaCore.finCount F % 2 = 1 → 1 ≤ parityCutVal xPos F := by
    intro F hF
    rw [parityCutVal_perturb x hab s tPos F]
    rcases hslope_cases F with h0 | hm2 | hp2
    · rw [h0, Rat.mul_zero, Rat.add_zero]; exact hcut F hF
    · have hmem : F ∈ oddNeg := by
        simp only [oddNeg, List.mem_filter, oddVecsList, decide_eq_true_eq]
        exact ⟨⟨mem_allBoolVecs F, hF⟩, hm2⟩
      have hle := ratListMin_le_mem (min capA_pos capB_pos) slacksNeg
        (List.mem_map_of_mem hmem)
      have hle2 : 2 * tPos ≤ parityCutVal x F - 1 := by
        have hm := Rat.mul_le_mul_of_nonneg_left hle (by decide : (0 : Rat) ≤ 2)
        have hcalc : (2 : Rat) * ((parityCutVal x F - 1) * half) = parityCutVal x F - 1 := by
          calc
            (2 : Rat) * ((parityCutVal x F - 1) * half) =
                (parityCutVal x F - 1) * ((2 : Rat) * half) := by grind
            _ = (parityCutVal x F - 1) * 1 := by rw [h2half]
            _ = parityCutVal x F - 1 := Rat.mul_one _
        rw [hcalc] at hm
        exact hm
      rw [hm2]; grind
    · rw [hp2]; have := hcut F hF; grind
  have hxNeg_cut : ∀ F, PNP.FMP82FullBasisFormulaCore.finCount F % 2 = 1 → 1 ≤ parityCutVal xNeg F := by
    intro F hF
    rw [hxNeg_eq, parityCutVal_perturb x hab s (-tNeg) F]
    rcases hslope_cases F with h0 | hm2 | hp2
    · rw [h0, Rat.mul_zero, Rat.add_zero]; exact hcut F hF
    · rw [hm2]; have := hcut F hF; grind
    · have hmem : F ∈ oddPos := by
        simp only [oddPos, List.mem_filter, oddVecsList, decide_eq_true_eq]
        exact ⟨⟨mem_allBoolVecs F, hF⟩, hp2⟩
      have hle := ratListMin_le_mem (min capA_neg capB_neg) slacksPos
        (List.mem_map_of_mem hmem)
      have hle2 : 2 * tNeg ≤ parityCutVal x F - 1 := by
        have hm := Rat.mul_le_mul_of_nonneg_left hle (by decide : (0 : Rat) ≤ 2)
        have hcalc : (2 : Rat) * ((parityCutVal x F - 1) * half) = parityCutVal x F - 1 := by
          calc
            (2 : Rat) * ((parityCutVal x F - 1) * half) =
                (parityCutVal x F - 1) * ((2 : Rat) * half) := by grind
            _ = (parityCutVal x F - 1) * 1 := by rw [h2half]
            _ = parityCutVal x F - 1 := Rat.mul_one _
        rw [hcalc] at hm
        exact hm
      rw [hp2]; grind
  -- Measure strictly decreases whenever an endpoint either drops a fractional coordinate or tightens a new cut
  have hmeas_drop : ∀ (z : Fin n → Rat) (t : Rat) (hz : z = fun i => x i + t * deltaVec a b s i),
      (∀ i, 0 ≤ z i ∧ z i ≤ 1) →
      (∀ F, PNP.FMP82FullBasisFormulaCore.finCount F % 2 = 1 →
        cutSlope a b s F = 0 → parityCutVal z F = parityCutVal x F) →
      ((isFrac z a = false) ∨ (isFrac z b = false) ∨
        ∃ F0 ∈ oddVecsList n, parityCutVal x F0 ≠ 1 ∧ parityCutVal z F0 = 1) →
      jeroslowMeasure z < jeroslowMeasure x := by
    intro z t hz hz01 hinv hevt
    have hfrac_le : ∀ i : Fin n, isFrac z i = true → isFrac x i = true := by
      intro i hfi
      by_cases hia : i = a
      · subst hia; simp [isFrac, ha]
      · by_cases hib : i = b
        · subst hib; simp [isFrac, hb]
        · have hzi : z i = x i := by simp [hz, deltaVec, hia, hib, Rat.mul_zero, Rat.add_zero]
          simpa [isFrac, hzi] using hfi
    have hfc_le : fracCount z ≤ fracCount x :=
      PNP.FMP82FullBasisFormulaCore.finCount_le_finCount hfrac_le
    rcases hevt with hfa | hfb | ⟨F0, hF0, hF0_x, hF0_z⟩
    · have hlt : fracCount z + 1 ≤ fracCount x := by
        have ha_true : isFrac x a = true := by simp [isFrac, ha]
        unfold fracCount
        rw [← PNP.FMP82FullBasisFormulaCore.finCount_update_true (isFrac z) a hfa]
        apply PNP.FMP82FullBasisFormulaCore.finCount_le_finCount
        intro i hi
        by_cases hia : i = a
        · subst hia; exact ha_true
        · simp only [hia, ↓reduceIte] at hi
          exact hfrac_le i hi
      unfold jeroslowMeasure
      have hbound : (oddVecsList n).length - tightOddCount z ≤ (oddVecsList n).length := Nat.sub_le _ _
      have hmul := Nat.mul_le_mul_right ((oddVecsList n).length + 1) hlt
      rw [Nat.succ_mul] at hmul
      omega
    · have hlt : fracCount z + 1 ≤ fracCount x := by
        have hb_true : isFrac x b = true := by simp [isFrac, hb]
        unfold fracCount
        rw [← PNP.FMP82FullBasisFormulaCore.finCount_update_true (isFrac z) b hfb]
        apply PNP.FMP82FullBasisFormulaCore.finCount_le_finCount
        intro i hi
        by_cases hib : i = b
        · subst hib; exact hb_true
        · simp only [hib, ↓reduceIte] at hi
          exact hfrac_le i hi
      unfold jeroslowMeasure
      have hbound : (oddVecsList n).length - tightOddCount z ≤ (oddVecsList n).length := Nat.sub_le _ _
      have hmul := Nat.mul_le_mul_right ((oddVecsList n).length + 1) hlt
      rw [Nat.succ_mul] at hmul
      omega
    · have htight_lt : tightOddCount x < tightOddCount z := by
        unfold tightOddCount
        apply list_filter_length_lt (oddVecsList n)
          (fun F => decide (parityCutVal x F = 1)) (fun F => decide (parityCutVal z F = 1))
        · intro F hF hFx
          simp only [oddVecsList, List.mem_filter, decide_eq_true_eq] at hF hFx ⊢
          have h0 : cutSlope a b s F = 0 := by
            by_cases hc0 : cutSlope a b s F = 0
            · exact hc0
            · exact absurd hFx (hno_tight F hF.2 hc0)
          rw [hinv F hF.2 h0, hFx]
        · exact hF0
        · simp [hF0_x]
        · simp [hF0_z]
      have htight_le : tightOddCount z ≤ (oddVecsList n).length := List.length_filter_le _ _
      unfold jeroslowMeasure
      have hmul := Nat.mul_le_mul_right ((oddVecsList n).length + 1) hfc_le
      omega
  have hxPos_drop : jeroslowMeasure xPos < jeroslowMeasure x := by
    apply hmeas_drop xPos tPos rfl hxPos_01
    · intro F _ h0; rw [parityCutVal_perturb x hab s tPos F, h0, Rat.mul_zero, Rat.add_zero]
    · rcases ratListMin_mem (min capA_pos capB_pos) slacksNeg with hmin | ⟨u, hu, heq⟩
      · by_cases hle : capA_pos ≤ capB_pos
        · left
          have ht : tPos = 1 - x a := by simp only [tPos, hmin, capA_pos]; grind
          have hxa : xPos a = 1 := by simp only [xPos, deltaVec, ↓reduceIte, Rat.mul_one, ht]; grind
          simp [isFrac, hxa]
        · right; left
          have ht : tPos = capB_pos := by simp only [tPos, hmin]; grind
          rcases hs with rfl | rfl
          · have hne : (-1 : Rat) ≠ 1 := by decide
            have hxb : xPos b = 0 := by
              simp only [xPos, deltaVec, hab.symm, ↓reduceIte]
              simp only [capB_pos, hne, ↓reduceIte] at ht
              rw [ht]; grind
            simp [isFrac, hxb]
          · have hxb : xPos b = 1 := by
              simp only [xPos, deltaVec, hab.symm, ↓reduceIte]
              simp only [capB_pos, ↓reduceIte] at ht
              rw [ht]; grind
            simp [isFrac, hxb]
      · right; right
        simp only [slacksNeg, List.mem_map] at hu
        rcases hu with ⟨F0, hF0, rfl⟩
        simp only [oddNeg, List.mem_filter, decide_eq_true_eq] at hF0
        refine ⟨F0, hF0.1, ?_, ?_⟩
        · have hodd0 := hF0.1
          simp only [oddVecsList, List.mem_filter, decide_eq_true_eq] at hodd0
          exact hno_tight F0 hodd0.2 (by rw [hF0.2]; decide)
        · have ht : tPos = (parityCutVal x F0 - 1) * half := heq
          rw [parityCutVal_perturb x hab s tPos F0, hF0.2, ht]
          have hcalc : (-2 : Rat) * ((parityCutVal x F0 - 1) * half) = -(parityCutVal x F0 - 1) := by
            calc
              (-2 : Rat) * ((parityCutVal x F0 - 1) * half) =
                  -(parityCutVal x F0 - 1) * ((2 : Rat) * half) := by grind
              _ = -(parityCutVal x F0 - 1) * 1 := by rw [h2half]
              _ = -(parityCutVal x F0 - 1) := Rat.mul_one _
          calc
            parityCutVal x F0 + (parityCutVal x F0 - 1) * half * -2 =
                parityCutVal x F0 + (-2 : Rat) * ((parityCutVal x F0 - 1) * half) := by grind
            _ = parityCutVal x F0 + -(parityCutVal x F0 - 1) := by rw [hcalc]
            _ = 1 := by grind
  have hxNeg_drop : jeroslowMeasure xNeg < jeroslowMeasure x := by
    apply hmeas_drop xNeg (-tNeg) hxNeg_eq hxNeg_01
    · intro F _ h0; rw [hxNeg_eq, parityCutVal_perturb x hab s (-tNeg) F, h0, Rat.mul_zero, Rat.add_zero]
    · rcases ratListMin_mem (min capA_neg capB_neg) slacksPos with hmin | ⟨u, hu, heq⟩
      · by_cases hle : capA_neg ≤ capB_neg
        · left
          have ht : tNeg = x a := by simp only [tNeg, hmin, capA_neg]; grind
          have hxa : xNeg a = 0 := by simp only [xNeg, deltaVec, ↓reduceIte, Rat.mul_one, ht]; grind
          simp [isFrac, hxa]
        · right; left
          have ht : tNeg = capB_neg := by simp only [tNeg, hmin]; grind
          rcases hs with rfl | rfl
          · have hne : (-1 : Rat) ≠ 1 := by decide
            have hxb : xNeg b = 1 := by
              simp only [xNeg, deltaVec, hab.symm, ↓reduceIte]
              simp only [capB_neg, hne, ↓reduceIte] at ht
              rw [ht]; grind
            simp [isFrac, hxb]
          · have hxb : xNeg b = 0 := by
              simp only [xNeg, deltaVec, hab.symm, ↓reduceIte]
              simp only [capB_neg, ↓reduceIte] at ht
              rw [ht]; grind
            simp [isFrac, hxb]
      · right; right
        simp only [slacksPos, List.mem_map] at hu
        rcases hu with ⟨F0, hF0, rfl⟩
        simp only [oddPos, List.mem_filter, decide_eq_true_eq] at hF0
        refine ⟨F0, hF0.1, ?_, ?_⟩
        · have hodd0 := hF0.1
          simp only [oddVecsList, List.mem_filter, decide_eq_true_eq] at hodd0
          exact hno_tight F0 hodd0.2 (by rw [hF0.2]; decide)
        · have ht : tNeg = (parityCutVal x F0 - 1) * half := heq
          rw [hxNeg_eq, parityCutVal_perturb x hab s (-tNeg) F0, hF0.2, ht]
          have hcalc : (2 : Rat) * ((parityCutVal x F0 - 1) * half) = parityCutVal x F0 - 1 := by
            calc
              (2 : Rat) * ((parityCutVal x F0 - 1) * half) =
                  (parityCutVal x F0 - 1) * ((2 : Rat) * half) := by grind
              _ = (parityCutVal x F0 - 1) * 1 := by rw [h2half]
              _ = parityCutVal x F0 - 1 := Rat.mul_one _
          calc
            parityCutVal x F0 + -((parityCutVal x F0 - 1) * half) * 2 =
                parityCutVal x F0 - (2 : Rat) * ((parityCutVal x F0 - 1) * half) := by grind
            _ = parityCutVal x F0 - (parityCutVal x F0 - 1) := by rw [hcalc]
            _ = 1 := by grind
  exact ⟨xPos, xNeg, lamW, hlam_bounds.1, hlam_bounds.2, hx_comb,
    hxPos_01, hxPos_cut, hxPos_drop, hxNeg_01, hxNeg_cut, hxNeg_drop⟩

/-- **Jeroslow's Outer Description for `P_even^{1_n}` (`0`-BB):**
`x ∈ P_even^{1_n}` iff `0 ≤ x_i ≤ 1` for all `i` and every odd subset `F ⊆ [n]` satisfies
`∑_{i ∈ F} (1 - x_i) + ∑_{i ∉ F} x_i ≥ 1`. -/
theorem jeroslow_even_parity_outer {n : Nat} (x : Fin n → Rat) :
    PEvenBool n x ↔
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      (∀ F : Fin n → Bool, PNP.FMP82FullBasisFormulaCore.finCount F % 2 = 1 →
        1 ≤ parityCutVal x F) := by
  constructor
  · intro hx
    refine ⟨inConvHull_coord_bounds (fun v hv i => by
      rcases hv.1 i with h0 | h1
      · rw [h0]; decide
      · rw [h1]; decide) hx, fun F hF => ?_⟩
    -- Soundness: `parityCutVal` is valid (`≥ 1`) on every `v ∈ X_even^{1_n}`
    rcases hx with ⟨m, lam, v, hw, hv, rfl⟩
    unfold parityCutVal
    have hsplit : ratFinSum (fun i : Fin n =>
          if F i then 1 - convCombo lam v i else convCombo lam v i) =
        ratFinSum (fun q : Fin m => lam q * parityCutVal (v q) F) := by
      have hterm : ∀ i : Fin n,
          (if F i then 1 - convCombo lam v i else convCombo lam v i) =
          ratFinSum (fun q : Fin m => lam q * (if F i then 1 - v q i else v q i)) := by
        intro i
        by_cases hfi : F i
        · simp only [hfi, convCombo]
          have h1 : (1 : Rat) - ratFinSum (fun j => lam j * v j i) =
              ratFinSum lam - ratFinSum (fun j => lam j * v j i) := by rw [hw.2]
          rw [h1, ← ratFinSum_sub]
          exact ratFinSum_congr (fun q => by grind)
        · simp only [hfi, convCombo]
          rfl
      rw [ratFinSum_congr hterm, ratFinSum_swap]
      apply ratFinSum_congr
      intro q
      rw [ratFinSum_mul_left]
      rfl
    rw [hsplit]
    have hver : ∀ q : Fin m, 1 ≤ parityCutVal (v q) F := by
      intro q
      by_cases hge : 1 ≤ parityCutVal (v q) F
      · exact hge
      · exfalso
        have hnn : ∀ i : Fin n, 0 ≤ (if F i then 1 - v q i else v q i) := by
          intro i
          rcases (hv q).1 i with h | h <;> cases F i <;> simp [h] <;> grind
        have hall0 : ∀ i : Fin n, (if F i then 1 - v q i else v q i) = 0 := by
          intro i
          by_cases h0 : (if F i then 1 - v q i else v q i) = 0
          · exact h0
          · have hge1 : 1 ≤ (if F i then 1 - v q i else v q i) := by
              rcases (hv q).1 i with h | h <;> cases hfi : F i <;> simp [h, hfi] at h0 ⊢ <;> grind
            have hle_sum := le_ratFinSum_of_nonneg hnn i
            change _ ≤ parityCutVal (v q) F at hle_sum
            exact absurd (Rat.le_trans hge1 hle_sum) hge
        have hFeq : F = fun i => decide (v q i = 1) := by
          funext i
          have hi := hall0 i
          rcases (hv q).1 i with h | h <;> cases hfi : F i <;> simp [h, hfi] at hi ⊢ <;> grind
        rw [hFeq] at hF
        change boolOnes (v q) % 2 = 1 at hF
        have hev := (hv q).2
        omega
    have hle := ratFinSum_le (fun q => Rat.mul_le_mul_of_nonneg_left (hver q) (hw.1 q))
    rw [ratFinSum_mul_right, hw.2, Rat.one_mul] at hle
    exact hle
  · rintro ⟨h01, hcut⟩
    suffices ∀ (M : Nat) (x : Fin n → Rat),
        jeroslowMeasure x ≤ M →
        (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
        (∀ F : Fin n → Bool, PNP.FMP82FullBasisFormulaCore.finCount F % 2 = 1 →
          1 ≤ parityCutVal x F) →
        PEvenBool n x by
      exact this (jeroslowMeasure x) x (Nat.le_refl _) h01 hcut
    intro M
    induction M with
    | zero =>
      intro x hxM hx01 hxcut
      have hx_bool : IsBoolVec x := by
        intro i
        by_cases hfi : isFrac x i = true
        · exfalso
          have hpos := PNP.FMP82FullBasisFormulaCore.finCount_pos_of_mem (isFrac x) hfi
          have hpos' : 1 ≤ fracCount x := hpos
          have hm1 : 1 ≤ fracCount x * ((oddVecsList n).length + 1) :=
            Nat.mul_pos hpos' (Nat.succ_pos _)
          have hm : 0 < jeroslowMeasure x := by unfold jeroslowMeasure; omega
          omega
        · have hne : ¬ (0 < x i ∧ x i < 1) := by simpa [isFrac] using hfi
          have := hx01 i
          grind
      have hx_even : boolOnes x % 2 = 0 := by
        by_cases hev : boolOnes x % 2 = 0
        · exact hev
        · exfalso
          have hodd : boolOnes x % 2 = 1 := by omega
          let F : Fin n → Bool := fun i => decide (x i = 1)
          have hcutF := hxcut F hodd
          have hz : parityCutVal x F = 0 := by
            unfold parityCutVal
            rw [ratFinSum_congr (g := fun _ => 0)]
            · exact ratFinSum_zero
            · intro i
              rcases hx_bool i with h | h <;> simp [F, h] <;> grind
          rw [hz] at hcutF
          exact absurd hcutF (by decide)
      exact mem_inConvHull ⟨hx_bool, hx_even⟩
    | succ M ih =>
      intro x hxM hx01 hxcut
      by_cases hf0 : fracCount x = 0
      · have hx_bool : IsBoolVec x := by
          intro i
          by_cases hfi : isFrac x i = true
          · have hpos := PNP.FMP82FullBasisFormulaCore.finCount_pos_of_mem (isFrac x) hfi
            change 0 < fracCount x at hpos
            omega
          · have hne : ¬ (0 < x i ∧ x i < 1) := by simpa [isFrac] using hfi
            have := hx01 i
            grind
        have hx_even : boolOnes x % 2 = 0 := by
          by_cases hev : boolOnes x % 2 = 0
          · exact hev
          · exfalso
            let F : Fin n → Bool := fun i => decide (x i = 1)
            have hodd : boolOnes x % 2 = 1 := by omega
            have hcutF := hxcut F hodd
            have hz : parityCutVal x F = 0 := by
              unfold parityCutVal
              rw [ratFinSum_congr (g := fun _ => 0)]
              · exact ratFinSum_zero
              · intro i; rcases hx_bool i with h | h <;> simp [F, h] <;> grind
            rw [hz] at hcutF
            exact absurd hcutF (by decide)
        exact mem_inConvHull ⟨hx_bool, hx_even⟩
      · have hf_pos : ∃ a : Fin n, isFrac x a = true := by
          by_cases hex : ∃ a : Fin n, isFrac x a = true
          · exact hex
          · exfalso
            have hz : fracCount x = 0 := by
              unfold fracCount PNP.FMP82FullBasisFormulaCore.finCount
              rw [PNP.FMP82FullBasisFormulaCore.finSum_congr (g := fun _ => 0)]
              · exact PNP.FMP82FullBasisFormulaCore.finSum_zero
              · intro i
                cases h : isFrac x i
                · rfl
                · exact absurd ⟨i, h⟩ hex
            exact hf0 hz
        rcases hf_pos with ⟨a, ha_frac⟩
        have ha : 0 < x a ∧ x a < 1 := by simpa [isFrac] using ha_frac
        by_cases hf_ge2 : ∃ b : Fin n, b ≠ a ∧ isFrac x b = true
        · rcases hf_ge2 with ⟨b, hba, hb_frac⟩
          have hb : 0 < x b ∧ x b < 1 := by simpa [isFrac] using hb_frac
          have hno_cross : (∀ F : Fin n → Bool,
              PNP.FMP82FullBasisFormulaCore.finCount F % 2 = 1 →
              cutSlope a b (-1) F ≠ 0 → parityCutVal x F ≠ 1) ∨
              (∀ F : Fin n → Bool,
              PNP.FMP82FullBasisFormulaCore.finCount F % 2 = 1 →
              cutSlope a b 1 F ≠ 0 → parityCutVal x F ≠ 1) := by
            by_cases h1 : ∀ F : Fin n → Bool,
                PNP.FMP82FullBasisFormulaCore.finCount F % 2 = 1 →
                cutSlope a b (-1) F ≠ 0 → parityCutVal x F ≠ 1
            · left; exact h1
            · right
              intro F₂ hodd₂ hne0₂ hcut2
              by_cases h1_ex : ∃ F₁ : Fin n → Bool,
                  PNP.FMP82FullBasisFormulaCore.finCount F₁ % 2 = 1 ∧
                  cutSlope a b (-1) F₁ ≠ 0 ∧ parityCutVal x F₁ = 1
              · rcases h1_ex with ⟨F₁, hodd₁, hne0₁, hcut1⟩
                have hdiff₁ : F₁ a ≠ F₁ b := by
                  cases ha1 : F₁ a <;> cases hb1 : F₁ b <;>
                    simp [cutSlope, ha1, hb1] at hne0₁ <;> grind
                have hsame₂ : F₂ a = F₂ b := by
                  cases ha2 : F₂ a <;> cases hb2 : F₂ b <;>
                    simp [cutSlope, ha2, hb2] at hne0₂ <;> grind
                exact jeroslow_no_cross_pair hx01 hba.symm ha hb hodd₁ hodd₂ hcut1 hcut2 hdiff₁ hsame₂
              · exact h1 (fun F hF hne ht => h1_ex ⟨F, hF, hne, ht⟩)
          rcases hno_cross with hneg1 | hpos1
          · obtain ⟨xP, xN, lam, hl0, hl1, hx_eq, hP01, hPcut, hPm, hN01, hNcut, hNm⟩ :=
              jeroslow_split_step hx01 hxcut hba.symm ha hb (Or.inl rfl) hneg1
            rw [hx_eq]
            exact inConvHull_convex2 (ih xP (by omega) hP01 hPcut) (ih xN (by omega) hN01 hNcut) hl0 hl1
          · obtain ⟨xP, xN, lam, hl0, hl1, hx_eq, hP01, hPcut, hPm, hN01, hNcut, hNm⟩ :=
              jeroslow_split_step hx01 hxcut hba.symm ha hb (Or.inr rfl) hpos1
            rw [hx_eq]
            exact inConvHull_convex2 (ih xP (by omega) hP01 hPcut) (ih xN (by omega) hN01 hNcut) hl0 hl1
        · -- `fracCount x = 1` violates the odd-cut inequality on `F₀` or `F₁`
          exfalso
          have hbool_ne : ∀ i : Fin n, i ≠ a → x i = 0 ∨ x i = 1 := by
            intro i hia
            have hnf : isFrac x i = false := by
              cases h : isFrac x i
              · rfl
              · exact absurd ⟨i, hia, h⟩ hf_ge2
            have hne : ¬ (0 < x i ∧ x i < 1) := by simpa [isFrac] using hnf
            have := hx01 i
            grind
          let F0 : Fin n → Bool := fun i => if i = a then false else decide (x i = 1)
          let F1 : Fin n → Bool := fun i => if i = a then true else decide (x i = 1)
          have hwt1 : PNP.FMP82FullBasisFormulaCore.finCount F1 =
              PNP.FMP82FullBasisFormulaCore.finCount F0 + 1 := by
            have hupd := PNP.FMP82FullBasisFormulaCore.finCount_update_true F0 a (by simp [F0])
            have heq : (fun i : Fin n => if i = a then true else F0 i) = F1 := by
              funext i; by_cases h : i = a <;> simp [F0, F1, h]
            rw [heq] at hupd
            exact hupd
          have hrest0 : ∀ i : Fin n, i ≠ a → (if F0 i then 1 - x i else x i) = 0 := by
            intro i hia
            rcases hbool_ne i hia with h | h <;> simp [F0, hia, h] <;> grind
          have hrest1 : ∀ i : Fin n, i ≠ a → (if F1 i then 1 - x i else x i) = 0 := by
            intro i hia
            rcases hbool_ne i hia with h | h <;> simp [F1, hia, h] <;> grind
          have hcut0 : parityCutVal x F0 = x a := by
            unfold parityCutVal
            have heq : (fun i : Fin n => if F0 i then 1 - x i else x i) =
                fun i => (if i = a then 1 else 0) * x a := by
              funext i
              by_cases hia : i = a
              · subst hia; simp [F0, Rat.one_mul]
              · simp [hia, hrest0 i hia, Rat.zero_mul]
            rw [heq, ratFinSum_mul_right, ratFinSum_indicator, Rat.one_mul]
          have hcut1 : parityCutVal x F1 = 1 - x a := by
            unfold parityCutVal
            have heq : (fun i : Fin n => if F1 i then 1 - x i else x i) =
                fun i => (if i = a then 1 else 0) * (1 - x a) := by
              funext i
              by_cases hia : i = a
              · subst hia; simp [F1, Rat.one_mul]
              · simp [hia, hrest1 i hia, Rat.zero_mul]
            rw [heq, ratFinSum_mul_right, ratFinSum_indicator, Rat.one_mul]
          by_cases hp : PNP.FMP82FullBasisFormulaCore.finCount F0 % 2 = 1
          · have hc := hxcut F0 hp
            rw [hcut0] at hc
            grind
          · have hp1 : PNP.FMP82FullBasisFormulaCore.finCount F1 % 2 = 1 := by omega
            have hc := hxcut F1 hp1
            rw [hcut1] at hc
            grind

-- Coordinate-0 flip involution mapping `X_odd^{1_n}` to `X_even^{1_n}` for `1 ≤ n`
private def flip0 {n : Nat} (x : Fin n → Rat) : Fin n → Rat :=
  fun i => if i.val = 0 then 1 - x i else x i

private theorem flip0_invol {n : Nat} (x : Fin n → Rat) : flip0 (flip0 x) = x := by
  funext i
  by_cases h : i.val = 0 <;> simp [flip0, h]; grind

private theorem pOddBool_iff_pEvenBool_flip0 {n : Nat} (hn : 1 ≤ n) (x : Fin n → Rat) :
    POddBool n x ↔ PEvenBool n (flip0 x) := by
  have hflip_even_odd : ∀ v : Fin n → Rat, XOddBool n v ↔ XEvenBool n (flip0 v) := by
    intro v
    have hb : IsBoolVec v ↔ IsBoolVec (flip0 v) := by
      constructor <;> intro hv i <;> by_cases h0 : i.val = 0
      · rcases hv i with h | h
        · simp [flip0, h0, h]; right; grind
        · simp [flip0, h0, h]; left; grind
      · simpa [flip0, h0] using hv i
      · rcases hv i with h | h
        · simp [flip0, h0] at h; right; grind
        · simp [flip0, h0] at h; left; grind
      · simpa [flip0, h0] using hv i
    have hcnt : ∀ (u : Fin n → Rat), IsBoolVec u →
        boolOnes (flip0 u) % 2 = (boolOnes u + 1) % 2 := by
      intro u hu
      let i0 : Fin n := ⟨0, hn⟩
      let p : Fin n → Bool := fun i => decide (u i = 1)
      let p' : Fin n → Bool := fun i => decide (flip0 u i = 1)
      have hp_agree : ∀ i : Fin n, i ≠ i0 → p' i = p i := by
        intro i hi
        have h0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [p, p', flip0, h0]
      rcases hu i0 with h0 | h1
      · have hp0 : p i0 = false := by simp [p, h0]
        have hp'1 : p' i0 = true := by
          have h10 : 1 - u i0 = 1 := by grind
          simp [p', flip0, i0, h10]
        have hpeq : p' = fun i => if i = i0 then true else p i := by
          funext i
          by_cases hi : i = i0
          · subst hi; exact hp'1
          · simp [hi, hp_agree i hi]
        change PNP.FMP82FullBasisFormulaCore.finCount p' % 2 =
          (PNP.FMP82FullBasisFormulaCore.finCount p + 1) % 2
        rw [hpeq, PNP.FMP82FullBasisFormulaCore.finCount_update_true p i0 hp0]
      · have hp1 : p i0 = true := by simp [p, h1]
        have hp'0 : p' i0 = false := by
          have hne : 1 - u i0 ≠ 1 := by grind
          simp [p', flip0, i0, hne]
        have hpeq : p = fun i => if i = i0 then true else p' i := by
          funext i
          by_cases hi : i = i0
          · subst hi; exact hp1
          · simp [hi, hp_agree i hi]
        have hu2 := PNP.FMP82FullBasisFormulaCore.finCount_update_true p' i0 hp'0
        rw [← hpeq] at hu2
        change PNP.FMP82FullBasisFormulaCore.finCount p' % 2 =
          (PNP.FMP82FullBasisFormulaCore.finCount p + 1) % 2
        omega
    constructor <;> rintro ⟨hv, hmod⟩
    · refine ⟨hb.mp hv, ?_⟩; rw [hcnt v hv]; omega
    · have hv' := hb.mpr hv; refine ⟨hv', ?_⟩
      have hc := hcnt v hv'
      omega
  have hconv : ∀ {A B : (Fin n → Rat) → Prop},
      (∀ v, A v ↔ B (flip0 v)) → ∀ y : Fin n → Rat, InConvHull A y ↔ InConvHull B (flip0 y) := by
    intro A B hAB y
    constructor
    · rintro ⟨m, lam, v, hw, hv, rfl⟩
      refine ⟨m, lam, fun q => flip0 (v q), hw, fun q => (hAB (v q)).mp (hv q), ?_⟩
      funext i
      by_cases h0 : i.val = 0
      · simp only [flip0, h0, ↓reduceIte, convCombo]
        have h1 : (1 : Rat) - ratFinSum (fun j => lam j * v j i) =
            ratFinSum lam - ratFinSum (fun j => lam j * v j i) := by rw [hw.2]
        rw [h1, ← ratFinSum_sub]
        exact ratFinSum_congr (fun q => by grind)
      · simp [flip0, h0, convCombo]
    · rintro ⟨m, lam, v, hw, hv, hyeq⟩
      refine ⟨m, lam, fun q => flip0 (v q), hw, fun q => (hAB (flip0 (v q))).mpr ?_, ?_⟩
      · rw [flip0_invol]; exact hv q
      · rw [← flip0_invol y, hyeq]
        funext i
        by_cases h0 : i.val = 0
        · simp only [flip0, h0, ↓reduceIte, convCombo]
          have h1 : (1 : Rat) - ratFinSum (fun j => lam j * v j i) =
              ratFinSum lam - ratFinSum (fun j => lam j * v j i) := by rw [hw.2]
          rw [h1, ← ratFinSum_sub]
          exact ratFinSum_congr (fun q => by grind)
        · simp [flip0, h0, convCombo]
  exact hconv hflip_even_odd x

private theorem finCount_flip0_parity {n : Nat} (F : Fin (n + 1) → Bool) :
    (PNP.FMP82FullBasisFormulaCore.finCount (fun i => if i.val = 0 then !F i else F i) +
      PNP.FMP82FullBasisFormulaCore.finCount F) % 2 = 1 := by
  let F' : Fin (n + 1) → Bool := fun i => if i.val = 0 then !F i else F i
  let i0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  have heq0 : ∀ i : Fin (n + 1), i = i0 ↔ i.val = 0 :=
    fun i => ⟨fun h => by rw [h], fun h => Fin.ext h⟩
  cases hF0 : F i0
  · have hupd := PNP.FMP82FullBasisFormulaCore.finCount_update_true F i0 hF0
    have heq : F' = fun i => if i = i0 then true else F i := by
      funext i
      by_cases h : i = i0
      · have h0 : i0.val = 0 := rfl
        rw [h]; dsimp only [F']; simp only [h0, ↓reduceIte, hF0, Bool.not_false]
      · have hne0 : i.val ≠ 0 := fun hi0 => h ((heq0 i).mpr hi0)
        dsimp only [F']
        simp only [hne0, ↓reduceIte, h]
    change (PNP.FMP82FullBasisFormulaCore.finCount F' +
      PNP.FMP82FullBasisFormulaCore.finCount F) % 2 = 1
    rw [heq, hupd]; omega
  · have hFi0' : F' i0 = false := by
      dsimp only [F']
      have h0 : i0.val = 0 := rfl
      simp only [h0, ↓reduceIte, hF0, Bool.not_true]
    have hupd := PNP.FMP82FullBasisFormulaCore.finCount_update_true F' i0 hFi0'
    have heq : F = fun i => if i = i0 then true else F' i := by
      funext i
      by_cases h : i = i0
      · subst h; simp only [↓reduceIte, hF0]
      · have hne0 : i.val ≠ 0 := fun hi0 => h ((heq0 i).mpr hi0)
        dsimp only [F']
        simp only [hne0, ↓reduceIte, h]
    change (PNP.FMP82FullBasisFormulaCore.finCount F' +
      PNP.FMP82FullBasisFormulaCore.finCount F) % 2 = 1
    rw [← heq] at hupd; omega

/-- **Jeroslow's Outer Description for `P_odd^{1_n}` (`0`-BB):**
`x ∈ P_odd^{1_n}` iff `0 ≤ x_i ≤ 1` for all `i` and every even subset `F ⊆ [n]` satisfies
`∑_{i ∈ F} (1 - x_i) + ∑_{i ∉ F} x_i ≥ 1` (vacuously infeasible at `n = 0` via `F = Fin.elim0`). -/
theorem jeroslow_odd_parity_outer {n : Nat} (x : Fin n → Rat) :
    POddBool n x ↔
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      (∀ F : Fin n → Bool, PNP.FMP82FullBasisFormulaCore.finCount F % 2 = 0 →
        1 ≤ parityCutVal x F) := by
  cases n with
  | zero =>
    constructor
    · rintro ⟨m, lam, v, hw, hv, _⟩
      exfalso
      have hm0 : ∀ q : Fin m, False := fun q => by
        have h1 := (hv q).2
        have h0 : boolOnes (v q) = 0 := rfl
        omega
      cases m with
      | zero => have h1 := hw.2; simp at h1
      | succ m => exact hm0 ⟨0, Nat.zero_lt_succ m⟩
    · rintro ⟨_, hcut⟩
      exfalso
      have hc := hcut Fin.elim0 rfl
      have hz : parityCutVal x Fin.elim0 = 0 := rfl
      rw [hz] at hc
      exact absurd hc (by decide)
  | succ n =>
    have hn : 1 ≤ n + 1 := Nat.le_add_left 1 n
    rw [pOddBool_iff_pEvenBool_flip0 hn x, jeroslow_even_parity_outer]
    have hcut_eq : ∀ F : Fin (n + 1) → Bool,
        parityCutVal (flip0 x) F =
          parityCutVal x (fun i => if i.val = 0 then !F i else F i) := by
      intro F
      unfold parityCutVal
      apply ratFinSum_congr
      intro i
      by_cases h0 : i.val = 0
      · cases hfi : F i <;> simp [flip0, h0, hfi] <;> grind
      · simp [flip0, h0]
    constructor
    · rintro ⟨h01, hcut⟩
      refine ⟨fun i => ?_, fun F hFe => ?_⟩
      · by_cases h0 : i.val = 0
        · have := h01 i; simp [flip0, h0] at this; grind
        · simpa [flip0, h0] using h01 i
      · let F' : Fin (n + 1) → Bool := fun i => if i.val = 0 then !F i else F i
        have hF'o : PNP.FMP82FullBasisFormulaCore.finCount F' % 2 = 1 := by
          have hp := finCount_flip0_parity F
          dsimp only [F']; omega
        have hc := hcut F' hF'o
        rw [hcut_eq] at hc
        have hinv : (fun i : Fin (n + 1) => if i.val = 0 then !F' i else F' i) = F := by
          funext i
          by_cases h0 : i.val = 0
          · simp only [F', h0, ↓reduceIte, Bool.not_not]
          · simp only [F', h0, ↓reduceIte]
        rwa [hinv] at hc
    · rintro ⟨h01, hcut⟩
      refine ⟨fun i => ?_, fun F hFo => ?_⟩
      · by_cases h0 : i.val = 0
        · have := h01 i; simp [flip0, h0]; grind
        · simpa [flip0, h0] using h01 i
      · let F' : Fin (n + 1) → Bool := fun i => if i.val = 0 then !F i else F i
        have hF'e : PNP.FMP82FullBasisFormulaCore.finCount F' % 2 = 0 := by
          have hp := finCount_flip0_parity F
          dsimp only [F']; omega
        rw [hcut_eq]
        exact hcut F' hF'e

/-! ## Section 4: Theorem 1 & Corollary 3 of `ErmelWalter18` (`[EW18-E4]` Guarded) -/

-- Helper: `altParityFn v` on `v ∈ X_ord^m` matches `finCount (decide (v j = 1)) % 2`
private theorem altParityFn_xOrd_eq_ones_mod {m : Nat} {v : Fin m → Rat} (hv : XOrd v) :
    altParityFn v = if PNP.FMP82FullBasisFormulaCore.finCount (fun j => decide (v j = 1)) % 2 = 1
      then 1 else 0 := by
  obtain ⟨w, hw, rfl⟩ := (xOrd_iff_exists_prefixVecQ v).mp hv
  rw [altParityFn_prefixVecQ m w hw]
  have hbool : (fun j : Fin m => decide (prefixVecQ m w j = 1)) =
      PNP.FMP82FullBasisFormulaCore.prefixOnes m w := by
    funext j
    by_cases h : j.val < w <;> simp [prefixVecQ, PNP.FMP82FullBasisFormulaCore.prefixOnes, h]
  rw [hbool, ← PNP.FMP82FullBasisFormulaCore.hammingWeight,
      PNP.FMP82FullBasisFormulaCore.hammingWeight_prefixOnes m w hw]

-- Inductive gluing lift connecting `X_even^r` / `X_odd^r` with `PEvenBool` / `POddBool`
private theorem gluing_lift_parity {k : Nat} (r : Fin k → Nat) (pMod : Nat)
    (_hpMod : pMod = 0 ∨ pMod = 1) (x : (i : Fin k) → Fin (r i) → Rat) :
    InConvHull (fun z : (Σ i : Fin k, Fin (r i)) → Rat =>
        (∀ i, XOrd (fun j => z ⟨i, j⟩)) ∧ blockSumOnes r z % 2 = pMod)
      (fun p => x p.1 p.2) ↔
      (∀ i, POrdQ (x i)) ∧
      InConvHull (fun b : Fin k → Rat => IsBoolVec b ∧ boolOnes b % 2 = pMod)
        (fun i => altParityFn (x i)) := by
  let S_z : (Fin k → Rat) → Prop := fun b => IsBoolVec b ∧ boolOnes b % 2 = pMod
  let GluedIdx (t : Nat) (ht : t ≤ k) : Type :=
    (Fin k) ⊕ (Σ i : Fin t, Fin (r ⟨i.val, by omega⟩))
  let GluedS (t : Nat) (ht : t ≤ k) : (GluedIdx t ht → Rat) → Prop := fun w =>
    S_z (fun i => w (.inl i)) ∧
    (∀ i : Fin t, XOrd (fun j => w (.inr ⟨i, j⟩))) ∧
    (∀ i : Fin t, altParityFn (fun j => w (.inr ⟨i, j⟩)) = w (.inl ⟨i.val, by omega⟩))
  let gluedPt (t : Nat) (ht : t ≤ k) : GluedIdx t ht → Rat := fun s =>
    match s with
    | .inl i => altParityFn (x i)
    | .inr p => x ⟨p.1.val, by omega⟩ p.2
  have hstep : ∀ (t : Nat) (ht : t ≤ k),
      (InConvHull (GluedS t ht) (gluedPt t ht)) ↔
      ((∀ i : Fin t, POrdQ (x ⟨i.val, by omega⟩)) ∧
        InConvHull S_z (fun i => altParityFn (x i))) := by
    intro t
    induction t with
    | zero =>
      intro ht
      let e₁ : Fin k → GluedIdx 0 ht := fun i => .inl i
      let e₂ : GluedIdx 0 ht → Fin k := fun s =>
        match s with
        | .inl i => i
        | .inr p => Fin.elim0 p.1
      have h12 : ∀ a, e₂ (e₁ a) = a := fun _ => rfl
      have h21 : ∀ b, e₁ (e₂ b) = b := fun b => by
        cases b with
        | inl _ => rfl
        | inr p => exact Fin.elim0 p.1
      have heqS : ∀ b : Fin k → Rat,
          S_z b ↔ GluedS 0 ht (fun s => b (e₂ s)) := by
        intro b
        constructor
        · intro hb; refine ⟨hb, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
        · intro hw; exact hw.1
      have heqPt : (fun s => gluedPt 0 ht s) = (fun s => altParityFn (x (e₂ s))) := by
        funext s
        cases s with
        | inl _ => rfl
        | inr p => exact Fin.elim0 p.1
      have hiff := (inConvHull_equiv e₁ e₂ h12 h21 heqS (fun i => altParityFn (x i))).symm
      rw [← heqPt] at hiff
      constructor
      · intro hg; exact ⟨fun i => Fin.elim0 i, hiff.mp hg⟩
      · intro ⟨_, hz⟩; exact hiff.mpr hz
    | succ t ih =>
      intro ht1
      have ht : t ≤ k := by omega
      have htk : t < k := by omega
      have hglue := lemma2_gluing
        (S₁ := GluedS t ht) (S₂ := XOrd (m := r ⟨t, htk⟩))
        (g₁ := fun w => w (.inl ⟨t, htk⟩))
        (g₂ := fun u => altParityFn u)
        (fun m lam v _ => rfl)
        (fun m lam v _ => altParityFn_convCombo lam v)
        (fun w hw => hw.1.1 ⟨t, htk⟩)
        (fun u hu => by
          obtain ⟨w, hw, rfl⟩ := (xOrd_iff_exists_prefixVecQ u).mp hu
          rw [altParityFn_prefixVecQ _ w hw]
          by_cases hodd : w % 2 = 1 <;> simp [hodd])
        (gluedPt t ht) (x ⟨t, htk⟩)
      -- Reindex `GluedIdx t ht ⊕ Fin (r ⟨t, htk⟩)` bijectively onto `GluedIdx (t + 1) ht1`
      let e₁ : (GluedIdx t ht ⊕ Fin (r ⟨t, htk⟩)) → GluedIdx (t + 1) ht1 := fun s =>
        match s with
        | .inl (.inl i) => .inl i
        | .inl (.inr ⟨i, j⟩) => .inr ⟨⟨i.val, by omega⟩, j⟩
        | .inr j => .inr ⟨⟨t, Nat.lt_succ_self t⟩, j⟩
      let e₂ : GluedIdx (t + 1) ht1 → (GluedIdx t ht ⊕ Fin (r ⟨t, htk⟩)) := fun s =>
        match s with
        | .inl i => .inl (.inl i)
        | .inr ⟨i, j⟩ =>
          if hi : i.val < t then .inl (.inr ⟨⟨i.val, hi⟩, j⟩)
          else .inr ⟨j.val, by
            have hit : i.val = t := by omega
            have hj := j.isLt
            have hfin : (⟨i.val, by omega⟩ : Fin k) = ⟨t, htk⟩ := Fin.ext hit
            simpa [hfin] using hj⟩
      have h12 : ∀ a, e₂ (e₁ a) = a := by
        intro a
        rcases a with ⟨i | ⟨i, j⟩⟩ | j
        · rfl
        · simp [e₁, e₂, i.isLt]
        · have hnot : ¬ (t < t) := Nat.lt_irrefl t
          simp [e₁, e₂, hnot]
      have h21 : ∀ b, e₁ (e₂ b) = b := by
        intro b
        rcases b with i | ⟨i, j⟩
        · rfl
        · by_cases hi : i.val < t
          · simp [e₁, e₂, hi]
          · have hit : i.val = t := by omega
            have him : i = ⟨t, Nat.lt_succ_self t⟩ := Fin.ext hit
            subst him
            simp only [e₂, hi, ↓reduceDIte, e₁]
      have heqS : ∀ (w : (GluedIdx t ht ⊕ Fin (r ⟨t, htk⟩)) → Rat),
          (GluedS t ht (fun a => w (.inl a)) ∧ XOrd (fun j => w (.inr j)) ∧
            w (.inl (.inl ⟨t, htk⟩)) = altParityFn (fun j => w (.inr j))) ↔
          GluedS (t + 1) ht1 (fun b => w (e₂ b)) := by
        intro w
        constructor
        · rintro ⟨⟨hSz, hX, hpar⟩, hXt, hpart⟩
          refine ⟨hSz, fun i => ?_, fun i => ?_⟩
          · by_cases hi : i.val < t
            · simpa [e₂, hi] using hX ⟨i.val, hi⟩
            · have hit : i.val = t := by omega
              have him : i = ⟨t, Nat.lt_succ_self t⟩ := Fin.ext hit
              subst him
              simpa [e₂, hi] using hXt
          · by_cases hi : i.val < t
            · simpa [e₂, hi] using hpar ⟨i.val, hi⟩
            · have hit : i.val = t := by omega
              have him : i = ⟨t, Nat.lt_succ_self t⟩ := Fin.ext hit
              subst him
              simpa [e₂, hi] using hpart.symm
        · intro hw
          refine ⟨⟨hw.1, fun i => ?_, fun i => ?_⟩, ?_, ?_⟩
          · have hi := hw.2.1 ⟨i.val, by omega⟩
            simpa [e₂, i.isLt] using hi
          · have hp := hw.2.2 ⟨i.val, by omega⟩
            simpa [e₂, i.isLt] using hp
          · have ht0 := hw.2.1 ⟨t, Nat.lt_succ_self t⟩
            have hnot : ¬ (t < t) := Nat.lt_irrefl t
            simpa [e₂, hnot] using ht0
          · have hp0 := hw.2.2 ⟨t, Nat.lt_succ_self t⟩
            have hnot : ¬ (t < t) := Nat.lt_irrefl t
            simpa [e₂, hnot] using hp0.symm
      have heqPt : Sum.elim (gluedPt t ht) (x ⟨t, htk⟩) = fun s => gluedPt (t + 1) ht1 (e₁ s) := by
        funext s
        rcases s with ⟨i | ⟨i, j⟩⟩ | j <;> simp [e₁, gluedPt]
      have heqv := inConvHull_equiv e₁ e₂ h12 h21 heqS (Sum.elim (gluedPt t ht) (x ⟨t, htk⟩))
      have heqPt2 : (fun b => Sum.elim (gluedPt t ht) (x ⟨t, htk⟩) (e₂ b)) = gluedPt (t + 1) ht1 := by
        funext b; rw [congrFun heqPt (e₂ b), h21 b]
      rw [heqPt2] at heqv
      have hcomb := hglue.symm.trans heqv
      -- Compare RHS with IH
      have hih := ih ht
      constructor
      · intro hg
        obtain ⟨hL, hRt, hEq⟩ := hcomb.mpr hg
        obtain ⟨hP, hSz⟩ := hih.mp hL
        refine ⟨fun i => ?_, hSz⟩
        by_cases hi : i.val < t
        · exact hP ⟨i.val, hi⟩
        · have hit : i.val = t := by omega
          have hfin : (⟨i.val, by omega⟩ : Fin k) = ⟨t, htk⟩ := Fin.ext hit
          rw [hfin]; exact (pOrdQ_iff_inConvHull_xOrd _).mpr hRt
      · intro ⟨hP, hSz⟩
        apply hcomb.mp
        refine ⟨hih.mpr ⟨fun i => hP ⟨i.val, by omega⟩, hSz⟩,
          (pOrdQ_iff_inConvHull_xOrd _).mp (hP ⟨t, Nat.lt_succ_self t⟩), rfl⟩
  have hfull := hstep k (Nat.le_refl k)
  -- Connect `GluedS k (Nat.le_refl k)` to the `.inr`-only even/odd block parity condition
  have hparity_eq : ∀ (z : (Σ i : Fin k, Fin (r i)) → Rat) (b : Fin k → Rat),
      (∀ i, XOrd (fun j => z ⟨i, j⟩)) →
      (∀ i, altParityFn (fun j => z ⟨i, j⟩) = b i) →
      blockSumOnes r z % 2 = boolOnes b % 2 := by
    intro z b hXz hbz
    suffices (blockSumOnes r z + boolOnes b) % 2 = 0 by omega
    unfold blockSumOnes boolOnes PNP.FMP82FullBasisFormulaCore.finCount
    have hsum : ∀ i : Fin k,
        (PNP.FMP82FullBasisFormulaCore.finSum (fun j : Fin (r i) =>
          if decide (z ⟨i, j⟩ = 1) then 1 else 0) +
          if decide (b i = 1) then 1 else 0) % 2 = 0 := by
      intro i
      have ha := altParityFn_xOrd_eq_ones_mod (hXz i)
      rw [hbz i] at ha
      change _ = if PNP.FMP82FullBasisFormulaCore.finCount (fun j => decide (z ⟨i, j⟩ = 1)) % 2 = 1
        then 1 else 0 at ha
      by_cases hp : PNP.FMP82FullBasisFormulaCore.finCount (fun j => decide (z ⟨i, j⟩ = 1)) % 2 = 1
      · simp only [hp, ↓reduceIte] at ha
        have hb1 : decide (b i = 1) = true := decide_eq_true ha
        change (PNP.FMP82FullBasisFormulaCore.finCount (fun j => decide (z ⟨i, j⟩ = 1)) +
          if decide (b i = 1) then 1 else 0) % 2 = 0
        rw [hb1]; simp; omega
      · simp only [hp, ↓reduceIte] at ha
        have hb0 : decide (b i = 1) = false := by
          cases h : decide (b i = 1)
          · rfl
          · have h1 := of_decide_eq_true h
            rw [h1] at ha
            exact absurd ha (by decide)
        change (PNP.FMP82FullBasisFormulaCore.finCount (fun j => decide (z ⟨i, j⟩ = 1)) +
          if decide (b i = 1) then 1 else 0) % 2 = 0
        rw [hb0]; simp; omega
    -- Sum of per-block even integers is even
    have hmod_sum : ∀ (m : Nat) (f g : Fin m → Nat),
        (∀ i, (f i + g i) % 2 = 0) →
        (PNP.FMP82FullBasisFormulaCore.finSum f + PNP.FMP82FullBasisFormulaCore.finSum g) % 2 = 0 := by
      intro m
      induction m with
      | zero => intro _ _ _; rfl
      | succ m ihm =>
        intro f g hfg
        rw [finSum_snoc, finSum_snoc]
        have h1 := ihm (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => hfg i.castSucc)
        have h2 := hfg ⟨m, Nat.lt_succ_self m⟩
        omega
    exact hmod_sum k _ _ hsum
  constructor
  · intro hx
    have hord : ∀ i, POrdQ (x i) := fun i => by
      rw [pOrdQ_iff_inConvHull_xOrd]
      rcases hx with ⟨m, lam, v, hw, hv, hxeq⟩
      refine ⟨m, lam, fun q j => v q ⟨i, j⟩, hw, fun q => (hv q).1 i, ?_⟩
      funext j; exact congrFun hxeq ⟨i, j⟩
    have hSz : InConvHull S_z (fun i => altParityFn (x i)) := by
      rcases hx with ⟨m, lam, v, hw, hv, hxeq⟩
      refine ⟨m, lam, fun q i => altParityFn (fun j => v q ⟨i, j⟩), hw, fun q => ?_, ?_⟩
      · refine ⟨fun i => ?_, ?_⟩
        · obtain ⟨w, hw0, hvw⟩ := (xOrd_iff_exists_prefixVecQ (fun j => v q ⟨i, j⟩)).mp ((hv q).1 i)
          dsimp only
          rw [hvw, altParityFn_prefixVecQ (r i) w hw0]
          by_cases hodd : w % 2 = 1 <;> simp [hodd]
        · have heq := hparity_eq (v q) (fun i => altParityFn (fun j => v q ⟨i, j⟩))
            (hv q).1 (fun _ => rfl)
          rw [← heq]
          exact (hv q).2
      · funext i
        have hxi : x i = convCombo lam (fun q j => v q ⟨i, j⟩) := by
          funext j; exact congrFun hxeq ⟨i, j⟩
        rw [hxi, altParityFn_convCombo]
        rfl
    exact ⟨hord, hSz⟩
  · intro rhs
    have hgl := hfull.mpr rhs
    rcases hgl with ⟨m, lam, w, hw, hwg, hweq⟩
    refine ⟨m, lam, fun q p => w q (.inr p), hw, fun q => ?_, ?_⟩
    · refine ⟨(hwg q).2.1, ?_⟩
      have heq := hparity_eq (fun p => w q (.inr p)) (fun i => w q (.inl i))
        (hwg q).2.1 (hwg q).2.2
      rw [heq]
      exact (hwg q).1.2
    · funext ⟨i, j⟩
      exact congrFun hweq (.inr ⟨i, j⟩)

/-- **Theorem 1 of `ErmelWalter18` (`0`-BB, `[EW18-E4]` Guarded):**
Assuming positive block sizes `∀ i, 1 ≤ r i`, a vector `x` lies in `P_even^r` iff each block
`x i` satisfies `POrdQ (x i)` and for every odd subset `F ⊆ [k]`,
`∑_{i ∈ F} (1 - altParityFn (x i)) + ∑_{i ∉ F} altParityFn (x i) ≥ 1`. -/
theorem thm1_pEven_outer {k : Nat} {r : Fin k → Nat} (_hr : ∀ i, 1 ≤ r i)
    (x : (i : Fin k) → Fin (r i) → Rat) :
    PEven r x ↔
      (∀ i, POrdQ (x i)) ∧
      (∀ F : Fin k → Bool, PNP.FMP82FullBasisFormulaCore.finCount F % 2 = 1 →
        1 ≤ parityCutVal (fun i => altParityFn (x i)) F) := by
  have h1 := gluing_lift_parity r 0 (Or.inl rfl) x
  have h2 := jeroslow_even_parity_outer (fun i => altParityFn (x i))
  change PEven r x ↔ (∀ i, POrdQ (x i)) ∧ PEvenBool k (fun i => altParityFn (x i)) at h1
  rw [h1]
  constructor
  · rintro ⟨hord, hz⟩
    exact ⟨hord, (h2.mp hz).2⟩
  · rintro ⟨hord, hcut⟩
    refine ⟨hord, h2.mpr ⟨fun i => altParityFn_bounds_of_pOrdQ (hord i), hcut⟩⟩

/-- **Corollary 3 of `ErmelWalter18` (`0`-BB, `[EW18-E4]` Guarded):**
Assuming `∀ i, 1 ≤ r i`, a vector `x` lies in `P_odd^r` iff each block `x i` satisfies
`POrdQ (x i)` and for every even subset `F ⊆ [k]`,
`∑_{i ∈ F} (1 - altParityFn (x i)) + ∑_{i ∉ F} altParityFn (x i) ≥ 1`. -/
theorem cor3_pOdd_outer {k : Nat} {r : Fin k → Nat} (_hr : ∀ i, 1 ≤ r i)
    (x : (i : Fin k) → Fin (r i) → Rat) :
    POdd r x ↔
      (∀ i, POrdQ (x i)) ∧
      (∀ F : Fin k → Bool, PNP.FMP82FullBasisFormulaCore.finCount F % 2 = 0 →
        1 ≤ parityCutVal (fun i => altParityFn (x i)) F) := by
  have h1 := gluing_lift_parity r 1 (Or.inr rfl) x
  have h2 := jeroslow_odd_parity_outer (fun i => altParityFn (x i))
  change POdd r x ↔ (∀ i, POrdQ (x i)) ∧ POddBool k (fun i => altParityFn (x i)) at h1
  rw [h1]
  constructor
  · rintro ⟨hord, hz⟩
    exact ⟨hord, (h2.mp hz).2⟩
  · rintro ⟨hord, hcut⟩
    refine ⟨hord, h2.mpr ⟨fun i => altParityFn_bounds_of_pOrdQ (hord i), hcut⟩⟩

/-- **`[EW18-E4]` Negative Control (`r_i = 0` Degeneracy Witness):**
When `k = 1` and `r = ![0]`, `P_odd^r` is empty, while the unique point `x₀ : Fin 1 → Fin 0 → ℚ`
satisfies `∀ i, POrdQ (x₀ i)` and fails the even-cut inequality at `F = Fin.elim0` (`0 < 1`).
Also shows `∀ i, 1 ≤ r i` fails at `r = ![0]`. -/
theorem ew18_e4_r_zero_empty_witness :
    let r0 : Fin 1 → Nat := fun _ => 0
    let x0 : (i : Fin 1) → Fin (r0 i) → Rat := fun _ j => Fin.elim0 j
    (¬ ∀ i, 1 ≤ r0 i) ∧
    (∀ x, ¬ POdd r0 x) ∧
    (∀ i, POrdQ (x0 i)) ∧
    parityCutVal (fun i => altParityFn (x0 i)) (fun _ => false) = 0 := by
  intro r0 x0
  refine ⟨fun h => by have h0 := h ⟨0, Nat.zero_lt_one⟩; dsimp [r0] at h0; omega, ?_, ?_, ?_⟩
  · intro x hodd
    rcases hodd with ⟨m, lam, v, hw, hv, _⟩
    cases m with
    | zero => have hsum := hw.2; simp at hsum
    | succ m =>
      have h1 := (hv ⟨0, Nat.zero_lt_succ m⟩).2
      have h0 : blockSumOnes r0 (v ⟨0, Nat.zero_lt_succ m⟩) = 0 := rfl
      omega
  · intro i
    refine ⟨fun j => Fin.elim0 j, fun j hj => by exfalso; dsimp [r0] at hj; omega⟩
  · simp [parityCutVal, altParityFn, ratFinSum, List.finRange, ratListSum]; grind

end PNP.ErmelWalter18GluingAndOuterDescTheorem
