/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Borodin72GapOperatorCore
import Mathlib.Computability.Ackermann
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Prod

/-!
# Borodin (1972) Gap Theorem & Operator Gap Constructions

This module constructively proves Allan Borodin's flagship complexity gap theorems over any
concrete Blum complexity measure `M : BlumMeasure` (including the concrete `evalnMeasure` over
`Nat.Partrec.Code`):

1. **Flagship Theorem 1 — Borodin's Classic Gap Theorem (Borodin 1972, Theorem 2.1):**
   - For any total computable inflationary gap function `r : ℕ × ℕ → ℕ` (`r (x, y) ≥ y`) and any
     total computable lower floor `f : ℕ → ℕ`, constructs:
     * `gapBound M r f : ℕ → ℕ`: the **least** `y ≥ f x` satisfying `HasGapAt M r x y`, bounded
       above by `gapIter r x (f x) (x + 1)` via `exists_gap_level`.
     * `iterGapBound M r f : ℕ → ℕ`: the direct `≤ x + 2`-iteration level `findGapLevel`.
   - Proves `gapBound_computable`, `gapBound_ge_floor`, `gapBound_hasGap`, `gapBound_least`,
     `gapBound_le_iterGapBound`, and **`borodin72_gap_theorem`**:
     `ComplexityClass M (gapBound M r f) = ComplexityClass M (fun x => r (x, gapBound M r f x))`.
   - Instantiates concretely on `evalnMeasure` (`borodin72_gap_theorem_evaln`).

2. **Exponential, Doubly-Exponential, Arbitrary-Tower, and Ackermann Gap Corollaries
   (`borodin72_exponential_and_tower_gaps`):**
   - Proves there exist total computable `t(x) ≥ x` such that `C_Φ(t) = C_Φ(2^{t})`,
     `C_Φ(t) = C_Φ(2^{2^{t}})`, `C_Φ(t) = C_Φ(tower2 k ∘ t)` for arbitrary `k : ℕ`, and
     `C_Φ(t) = C_Φ(fun x => ack (t x) (t x))` using Mathlib's `ack` and `computable₂_ack`.

3. **Flagship Theorem 2 — Borodin–Constable Operator Gap Theorems:**
   - **Causal / Prefix-History Recursive Operators (`borodin72_causal_operator_gap`):**
     For any total computable causal operator `G x [t 0, ..., t (x - 1)] (t x) ≥ t x`, constructs
     a total computable `t ≥ f` via course-of-values prefix recursion such that
     `C_Φ(t) = C_Φ(op.apply t)`. Immediately yields the cumulative prefix-sum operator gap
     `F(t)(x) = ∑_{u ≤ x} r (u, t u)` (`borodin72_prefix_sum_operator_gap`).
   - **Bounded-Lookahead Operators (`borodin72_lookahead_operator_gap`):**
     For the lookahead operator `F(t)(x) = r (x, t (x + 1))` (for any computable inflationary `r`),
     constructs a total computable block-plateau bound `lookaheadGapBound M r f` via 2D finite
     pigeonhole (`(k + 1) * (k + 2) + 1` disjoint intervals) plus active-index elimination
     (`allActiveStopAt`), proving `∀ x, f x ≤ t x` and `C_Φ(t) = C_Φ(fun x => r (x, t (x + 1)))`.
-/

namespace PNP.Borodin72GapConstructionCore

open PNP.Borodin72GapOperatorCore

/-- Congruence for `existsBelow` across different parameter types `α, β`. -/
private theorem existsBelow_congr {α β : Type} {p : α → ℕ → Bool} {q : β → ℕ → Bool}
    {a : α} {b : β} : ∀ {n : ℕ}, (∀ k < n, p a k = q b k) →
    existsBelow p a n = existsBelow q b n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [existsBelow, existsBelow_congr (fun k hk => h k (Nat.lt_succ_of_lt hk)),
      h n (Nat.lt_succ_self n)]

/-- Congruence for `forallBelow` across different parameter types `α, β`. -/
private theorem forallBelow_congr {α β : Type} {p : α → ℕ → Bool} {q : β → ℕ → Bool}
    {a : α} {b : β} {n : ℕ} (h : ∀ k < n, p a k = q b k) :
    forallBelow p a n = forallBelow q b n :=
  congrArg (! ·) (existsBelow_congr fun k hk => congrArg (! ·) (h k hk))

/-- Congruence for `findFirstBelow` across different parameter types `α, β`. -/
private theorem findFirstBelow_congr {α β : Type} {p : α → ℕ → Bool} {q : β → ℕ → Bool}
    {a : α} {b : β} : ∀ {n : ℕ}, (∀ k < n, p a k = q b k) →
    findFirstBelow p a n = findFirstBelow q b n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [findFirstBelow, findFirstBelow_congr (fun k hk => h k (Nat.lt_succ_of_lt hk)),
      h n (Nat.lt_succ_self n)]

/-- Helper for composition with explicit pointwise equality, avoiding `whnf` unfolding of
recursively defined computable functions during unification. -/
private theorem computable_comp_eq {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : β → γ} {g : α → β} {h : α → γ}
    (hf : Computable f) (hg : Computable g) (heq : ∀ a, f (g a) = h a) : Computable h :=
  (hf.comp hg).of_eq heq

/-! ## Section 1: Borodin's Classic Gap Theorem (`gapBound` & `borodin72_gap_theorem`) -/

/-- Borodin's minimal gap bound `gapBound M r f x`: the least `y ≥ f x` such that
`HasGapAt M r x y` holds, found by bounded search up to `gapIter r x (f x) (x + 1)`. -/
def gapBound (M : BlumMeasure) (r : ℕ × ℕ → ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  let lo := f x
  let hi := gapIter r x lo (x + 1)
  lo + findFirstBelow (fun p d => gapFreeBool M.check r p.1 (p.2 + d)) (x, lo) (hi + 1 - lo)

/-- Borodin's direct `≤ x + 2`-iteration gap bound `iterGapBound M r f x`. -/
def iterGapBound (M : BlumMeasure) (r : ℕ × ℕ → ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  findGapLevel M.check r x (f x)

/-- Every iterate `gapIter r x floor m` for `m ≤ n` is bounded above by `gapIter r x floor n`
whenever `r (x, ·)` is inflationary. -/
theorem gapIter_le_of_le {r : ℕ × ℕ → ℕ} {x : ℕ} (floor : ℕ) (hr : ∀ y, y ≤ r (x, y))
    {m n : ℕ} (hmn : m ≤ n) : gapIter r x floor m ≤ gapIter r x floor n := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.le_zero.mp hmn
    subst hm
    exact le_rfl
  | succ k ih =>
    rcases Nat.le_succ_iff.mp hmn with hmk | rfl
    · have h1 := ih hmk
      have h2 := hr (gapIter r x floor k)
      simp only [gapIter]
      omega
    · exact le_rfl

/-- `gapBound M r f x` always lies at or above the floor `f x`. -/
theorem gapBound_ge_floor (M : BlumMeasure) (r : ℕ × ℕ → ℕ) (f : ℕ → ℕ) (x : ℕ) :
    f x ≤ gapBound M r f x :=
  Nat.le_add_right _ _

/-- `gapBound M r f` satisfies `HasGapAt M r x (gapBound M r f x)` at every `x` and is the
least `y ≥ f x` with that property. -/
theorem gapBound_spec (M : BlumMeasure) (r : ℕ × ℕ → ℕ) (f : ℕ → ℕ) (x : ℕ)
    (hr : ∀ y, y ≤ r (x, y)) :
    HasGapAt M r x (gapBound M r f x) ∧
    ∀ y, f x ≤ y → HasGapAt M r x y → gapBound M r f x ≤ y := by
  set lo := f x
  set hi := gapIter r x lo (x + 1)
  obtain ⟨m, hm, hge, hgap⟩ := exists_gap_level M r x lo hr
  have hle_hi : gapIter r x lo m ≤ hi := gapIter_le_of_le lo hr hm
  have hex : ∃ d < hi + 1 - lo, gapFreeBool M.check r x (lo + d) = true := by
    refine ⟨gapIter r x lo m - lo, by omega, ?_⟩
    have heq : lo + (gapIter r x lo m - lo) = gapIter r x lo m := Nat.add_sub_of_le hge
    rw [heq]
    exact (gapFreeBool_eq_true_iff M r x _).mpr hgap
  obtain ⟨_, hsat, hmin⟩ :=
    findFirstBelow_spec (fun p d => gapFreeBool M.check r p.1 (p.2 + d)) (x, lo) (hi + 1 - lo) hex
  refine ⟨(gapFreeBool_eq_true_iff M r x _).mp hsat, fun y hfy hy => ?_⟩
  by_contra hlt
  push Not at hlt
  have hd_lt : y - lo <
      findFirstBelow (fun p d => gapFreeBool M.check r p.1 (p.2 + d)) (x, lo) (hi + 1 - lo) := by
    change lo + findFirstBelow (fun p d => gapFreeBool M.check r p.1 (p.2 + d)) (x, lo)
      (hi + 1 - lo) > y at hlt
    omega
  have hfalse := hmin (y - lo) hd_lt
  have heq : lo + (y - lo) = y := Nat.add_sub_of_le hfy
  have htrue : gapFreeBool M.check r x (lo + (y - lo)) = true := by
    rw [heq]
    exact (gapFreeBool_eq_true_iff M r x y).mpr hy
  rw [htrue] at hfalse
  cases hfalse

/-- `gapBound M r f` has a global empty `r`-gap (`HasGap M (gapBound M r f) r`). -/
theorem gapBound_hasGap (M : BlumMeasure) (r : ℕ × ℕ → ℕ) (f : ℕ → ℕ)
    (hr : ∀ x y, y ≤ r (x, y)) : HasGap M (gapBound M r f) r :=
  fun x => (gapBound_spec M r f x (hr x)).1

/-- Minimality of `gapBound M r f x`: no smaller `y ≥ f x` can have an empty `r`-gap at `x`. -/
theorem gapBound_least (M : BlumMeasure) (r : ℕ × ℕ → ℕ) (f : ℕ → ℕ) (x y : ℕ)
    (hr : ∀ y, y ≤ r (x, y)) (hfy : f x ≤ y) (hgap : HasGapAt M r x y) :
    gapBound M r f x ≤ y :=
  (gapBound_spec M r f x hr).2 y hfy hgap

/-- `gapBound` is always bounded above by the `≤ x + 2`-iteration bound `iterGapBound`. -/
theorem gapBound_le_iterGapBound (M : BlumMeasure) (r : ℕ × ℕ → ℕ) (f : ℕ → ℕ) (x : ℕ)
    (hr : ∀ y, y ≤ r (x, y)) : gapBound M r f x ≤ iterGapBound M r f x := by
  obtain ⟨_, hge, hgap⟩ := findGapLevel_spec M r x (f x) hr
  exact gapBound_least M r f x (iterGapBound M r f x) hr hge hgap

/-- `gapBound M r f` is total computable whenever `r` and `f` are computable. -/
theorem gapBound_computable (M : BlumMeasure) {r : ℕ × ℕ → ℕ} {f : ℕ → ℕ}
    (hr : Computable r) (hf : Computable f) : Computable (gapBound M r f) := by
  have hhi : Computable (fun x : ℕ => gapIter r x (f x) (x + 1)) :=
    (computable_gapIter hr).comp
      ((Computable.id.pair hf).pair (Primrec.succ.to_comp))
  have hp : Computable₂ (fun (p : ℕ × ℕ) (d : ℕ) => gapFreeBool M.check r p.1 (p.2 + d)) := by
    have harg : Computable (fun q : (ℕ × ℕ) × ℕ => (q.1.1, q.1.2 + q.2)) :=
      (Computable.fst.comp Computable.fst).pair
        (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
    exact ((computable_gapFreeBool M hr).comp harg).to₂
  have hlen : Computable (fun x : ℕ => gapIter r x (f x) (x + 1) + 1 - f x) :=
    Primrec.nat_sub.to_comp.comp (Primrec.succ.to_comp.comp hhi) hf
  have hfind : Computable (fun x : ℕ =>
      findFirstBelow (fun p d => gapFreeBool M.check r p.1 (p.2 + d))
        (x, f x) (gapIter r x (f x) (x + 1) + 1 - f x)) := by
    have hp' : Computable₂ (fun (x : ℕ) (d : ℕ) => gapFreeBool M.check r x (f x + d)) :=
      (hp.comp (Computable.fst.pair (hf.comp Computable.fst)) Computable.snd).to₂
    exact (computable_findFirstBelow hp' hlen).of_eq fun x => by
      induction gapIter r x (f x) (x + 1) + 1 - f x with
      | zero => rfl
      | succ k ih => simp [findFirstBelow, ih]
  exact (Primrec.nat_add.to_comp.comp hf hfind).of_eq fun x => rfl

/-- `iterGapBound M r f` is total computable whenever `r` and `f` are computable. -/
theorem iterGapBound_computable (M : BlumMeasure) {r : ℕ × ℕ → ℕ} {f : ℕ → ℕ}
    (hr : Computable r) (hf : Computable f) : Computable (iterGapBound M r f) :=
  (computable_findGapLevel M hr).comp (Computable.id.pair hf)

/-- `iterGapBound M r f` satisfies `f x ≤ iterGapBound M r f x` and `HasGap`. -/
theorem iterGapBound_spec (M : BlumMeasure) (r : ℕ × ℕ → ℕ) (f : ℕ → ℕ)
    (hr : ∀ x y, y ≤ r (x, y)) :
    (∀ x, f x ≤ iterGapBound M r f x) ∧ HasGap M (iterGapBound M r f) r :=
  ⟨fun x => (findGapLevel_spec M r x (f x) (hr x)).2.1,
   fun x => (findGapLevel_spec M r x (f x) (hr x)).2.2⟩

/-- **Flagship Theorem 1 (Borodin's Classic Gap Theorem, Borodin 1972 Theorem 2.1):**
For any Blum complexity measure `M`, any total computable inflationary `r : ℕ × ℕ → ℕ`, and any
total computable lower floor `f : ℕ → ℕ`, the constructively defined `gapBound M r f` is total
computable, lies everywhere above `f`, has an empty `r`-gap, and collapses
`ComplexityClass M (gapBound M r f) = ComplexityClass M (fun x => r (x, gapBound M r f x))`. -/
theorem borodin72_gap_theorem (M : BlumMeasure) {r : ℕ × ℕ → ℕ} {f : ℕ → ℕ}
    (hr_comp : Computable r) (hr_ge : ∀ x y, y ≤ r (x, y)) (hf_comp : Computable f) :
    Computable (gapBound M r f) ∧
    (∀ x, f x ≤ gapBound M r f x) ∧
    HasGap M (gapBound M r f) r ∧
    ComplexityClass M (gapBound M r f) =
      ComplexityClass M (fun x => r (x, gapBound M r f x)) :=
  ⟨gapBound_computable M hr_comp hf_comp,
   gapBound_ge_floor M r f,
   gapBound_hasGap M r f hr_ge,
   complexityClass_eq_of_hasGap hr_ge (gapBound_hasGap M r f hr_ge)⟩

/-- Concrete instantiation of Borodin's Gap Theorem on Mathlib's verified `evalnMeasure`
with zero axioms or stubs. -/
theorem borodin72_gap_theorem_evaln {r : ℕ × ℕ → ℕ} {f : ℕ → ℕ}
    (hr_comp : Computable r) (hr_ge : ∀ x y, y ≤ r (x, y)) (hf_comp : Computable f) :
    Computable (gapBound evalnMeasure r f) ∧
    (∀ x, f x ≤ gapBound evalnMeasure r f x) ∧
    HasGap evalnMeasure (gapBound evalnMeasure r f) r ∧
    ComplexityClass evalnMeasure (gapBound evalnMeasure r f) =
      ComplexityClass evalnMeasure (fun x => r (x, gapBound evalnMeasure r f x)) :=
  borodin72_gap_theorem evalnMeasure hr_comp hr_ge hf_comp

/-! ## Section 2: Exponential, Doubly-Exponential, Tower, and Ackermann Gap Corollaries -/

/-- `k`-fold base-2 exponential tower: `tower2 0 y = y`, `tower2 (k + 1) y = 2 ^ tower2 k y`. -/
def tower2 : ℕ → ℕ → ℕ
  | 0, y => y
  | k + 1, y => 2 ^ tower2 k y

/-- `y ≤ tower2 k y` for every height `k` and input `y`. -/
theorem tower2_ge_self : ∀ k y : ℕ, y ≤ tower2 k y
  | 0, _ => le_rfl
  | k + 1, y => le_trans (tower2_ge_self k y) (Nat.le_of_lt Nat.lt_two_pow_self)

/-- Base-2 exponentiation `fun y => 2 ^ y` is primitive recursive. -/
theorem primrec_two_pow : Primrec (fun y : ℕ => 2 ^ y) := by
  have hstep : Primrec₂ (fun (_ : ℕ) (acc : ℕ) => 2 * acc) :=
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂
  refine (Primrec.nat_rec₁ 1 hstep).of_eq fun y => ?_
  induction y with
  | zero => rfl
  | succ k ih =>
    change 2 * Nat.rec 1 (fun _ acc => 2 * acc) k = 2 ^ (k + 1)
    rw [ih, pow_succ, mul_comm]

/-- For every fixed height `k`, `tower2 k` is primitive recursive. -/
theorem primrec_tower2 : ∀ k : ℕ, Primrec (tower2 k)
  | 0 => Primrec.id
  | k + 1 => primrec_two_pow.comp (primrec_tower2 k)

/-- **Spectacular Corollaries (`borodin72_exponential_and_tower_gaps`):**
In any Blum complexity measure `M`:
1. There exists total computable `t ≥ id` with `C_Φ(t) = C_Φ(2^{t})`.
2. There exists total computable `t ≥ id` with `C_Φ(t) = C_Φ(2^{2^{t}})`.
3. For every `k : ℕ`, there exists total computable `t ≥ id` with `C_Φ(t) = C_Φ(tower2 k ∘ t)`.
4. There exists total computable `t ≥ id` with `C_Φ(t) = C_Φ(fun x => ack (t x) (t x))`. -/
theorem borodin72_exponential_and_tower_gaps (M : BlumMeasure) :
    (∃ t : ℕ → ℕ, Computable t ∧ (∀ x, x ≤ t x) ∧
      ComplexityClass M t = ComplexityClass M (fun x => 2 ^ t x)) ∧
    (∃ t : ℕ → ℕ, Computable t ∧ (∀ x, x ≤ t x) ∧
      ComplexityClass M t = ComplexityClass M (fun x => 2 ^ (2 ^ t x))) ∧
    (∀ k : ℕ, ∃ t : ℕ → ℕ, Computable t ∧ (∀ x, x ≤ t x) ∧
      ComplexityClass M t = ComplexityClass M (fun x => tower2 k (t x))) ∧
    (∃ t : ℕ → ℕ, Computable t ∧ (∀ x, x ≤ t x) ∧
      ComplexityClass M t = ComplexityClass M (fun x => ack (t x) (t x))) := by
  have h1 : ∃ t : ℕ → ℕ, Computable t ∧ (∀ x, x ≤ t x) ∧
      ComplexityClass M t = ComplexityClass M (fun x => 2 ^ t x) := by
    have hr : Computable (fun p : ℕ × ℕ => 2 ^ p.2) :=
      (primrec_two_pow.comp Primrec.snd).to_comp
    obtain ⟨hc, hf, _, heq⟩ := borodin72_gap_theorem M hr
      (fun _ y => Nat.le_of_lt Nat.lt_two_pow_self) Computable.id
    exact ⟨_, hc, hf, heq⟩
  have h2 : ∃ t : ℕ → ℕ, Computable t ∧ (∀ x, x ≤ t x) ∧
      ComplexityClass M t = ComplexityClass M (fun x => 2 ^ (2 ^ t x)) := by
    have hr : Computable (fun p : ℕ × ℕ => 2 ^ (2 ^ p.2)) :=
      (primrec_two_pow.comp (primrec_two_pow.comp Primrec.snd)).to_comp
    have hge : ∀ x y : ℕ, y ≤ 2 ^ (2 ^ y) := fun _ y =>
      le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_of_lt Nat.lt_two_pow_self)
    obtain ⟨hc, hf, _, heq⟩ := borodin72_gap_theorem M hr hge Computable.id
    exact ⟨_, hc, hf, heq⟩
  have h3 : ∀ k : ℕ, ∃ t : ℕ → ℕ, Computable t ∧ (∀ x, x ≤ t x) ∧
      ComplexityClass M t = ComplexityClass M (fun x => tower2 k (t x)) := by
    intro k
    have hr : Computable (fun p : ℕ × ℕ => tower2 k p.2) :=
      ((primrec_tower2 k).comp Primrec.snd).to_comp
    obtain ⟨hc, hf, _, heq⟩ := borodin72_gap_theorem M hr
      (fun _ y => tower2_ge_self k y) Computable.id
    exact ⟨_, hc, hf, heq⟩
  have h4 : ∃ t : ℕ → ℕ, Computable t ∧ (∀ x, x ≤ t x) ∧
      ComplexityClass M t = ComplexityClass M (fun x => ack (t x) (t x)) := by
    have hr : Computable (fun p : ℕ × ℕ => ack p.2 p.2) :=
      computable₂_ack.comp Computable.snd Computable.snd
    have hge : ∀ x y : ℕ, y ≤ ack y y := fun _ y => Nat.le_of_lt (lt_ack_right y y)
    obtain ⟨hc, hf, _, heq⟩ := borodin72_gap_theorem M hr hge Computable.id
    exact ⟨_, hc, hf, heq⟩
  exact ⟨h1, h2, h3, h4⟩

/-- Concrete instantiation of exponential, tower, and Ackermann gaps on `evalnMeasure`. -/
theorem borodin72_exponential_and_tower_gaps_evaln :
    (∃ t : ℕ → ℕ, Computable t ∧ (∀ x, x ≤ t x) ∧
      ComplexityClass evalnMeasure t = ComplexityClass evalnMeasure (fun x => 2 ^ t x)) ∧
    (∃ t : ℕ → ℕ, Computable t ∧ (∀ x, x ≤ t x) ∧
      ComplexityClass evalnMeasure t = ComplexityClass evalnMeasure (fun x => 2 ^ (2 ^ t x))) ∧
    (∀ k : ℕ, ∃ t : ℕ → ℕ, Computable t ∧ (∀ x, x ≤ t x) ∧
      ComplexityClass evalnMeasure t = ComplexityClass evalnMeasure (fun x => tower2 k (t x))) ∧
    (∃ t : ℕ → ℕ, Computable t ∧ (∀ x, x ≤ t x) ∧
      ComplexityClass evalnMeasure t = ComplexityClass evalnMeasure (fun x => ack (t x) (t x))) :=
  borodin72_exponential_and_tower_gaps evalnMeasure

/-! ## Section 3: Causal / Prefix-History Recursive Operator Gap Theorem -/

/-- A causal (prefix-history) recursive operator `F(t)(x) = eval x [t 0, ..., t (x - 1)] (t x)`
with inflationary guarantee `y ≤ eval x hist y`. Covers cumulative prefix-sum operators
`∑_{u ≤ x} r (u, t u)` and arbitrary online functionals of the history `t(0), ..., t(x)`. -/
structure CausalGapOp where
  -- Step functional receiving `(x, prefixHistory, candidateY)`.
  eval : ℕ → List ℕ → ℕ → ℕ
  -- Inflationary: `y ≤ eval x hist y` for every `x`, prefix history `hist`, and `y`.
  le_self : ∀ x hist y, y ≤ eval x hist y
  -- Total computability of `eval`.
  computable : Computable (fun p : (ℕ × List ℕ) × ℕ => eval p.1.1 p.1.2 p.2)

/-- Application of a causal operator `op` to a resource bound `t : ℕ → ℕ`. -/
def CausalGapOp.apply (op : CausalGapOp) (t : ℕ → ℕ) (x : ℕ) : ℕ :=
  op.eval x ((List.range x).map t) (t x)

/-- Course-of-values prefix builder for a causal operator gap bound:
produces `[t 0, ..., t (n - 1)]` by choosing each `t k` using `findGapLevel` against the
already-fixed history `hist = [t 0, ..., t (k - 1)]`. -/
def causalGapPrefix (M : BlumMeasure) (op : CausalGapOp) (f : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let hist := causalGapPrefix M op f n
    let val := findGapLevel M.check (fun p => op.eval p.1 hist p.2) n (f n)
    hist ++ [val]

/-- The causal operator gap bound `causalGapBound M op f x`. -/
def causalGapBound (M : BlumMeasure) (op : CausalGapOp) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  findGapLevel M.check (fun p => op.eval p.1 (causalGapPrefix M op f x) p.2) x (f x)

/-- Length invariant: `(causalGapPrefix M op f n).length = n`. -/
theorem causalGapPrefix_length (M : BlumMeasure) (op : CausalGapOp) (f : ℕ → ℕ) :
    ∀ n : ℕ, (causalGapPrefix M op f n).length = n
  | 0 => rfl
  | n + 1 => by simp [causalGapPrefix, causalGapPrefix_length M op f n]

/-- Exact prefix invariant: `causalGapPrefix M op f n = (List.range n).map (causalGapBound M op f)`. -/
theorem causalGapPrefix_eq_map (M : BlumMeasure) (op : CausalGapOp) (f : ℕ → ℕ) :
    ∀ n : ℕ, causalGapPrefix M op f n = (List.range n).map (causalGapBound M op f)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton]
    simp only [causalGapPrefix, causalGapBound, causalGapPrefix_eq_map M op f n]

/-- Parameterized `gapIter` for a causal operator with fixed history `hist`. -/
private def causalGapIter (op : CausalGapOp) (x : ℕ) (hist : List ℕ) (floor : ℕ) : ℕ → ℕ
  | 0 => floor
  | m + 1 => op.eval x hist (causalGapIter op x hist floor m) + 1

private theorem causalGapIter_eq (op : CausalGapOp) (x : ℕ) (hist : List ℕ) (floor : ℕ) :
    ∀ m : ℕ, causalGapIter op x hist floor m = gapIter (fun p => op.eval p.1 hist p.2) x floor m
  | 0 => rfl
  | m + 1 => by simp [causalGapIter, gapIter, causalGapIter_eq op x hist floor m]

private theorem computable_causalGapStep (M : BlumMeasure) (op : CausalGapOp)
    {f : ℕ → ℕ} (hf : Computable f) :
    Computable (fun q : ℕ × List ℕ =>
      findGapLevel M.check (fun p => op.eval p.1 q.2 p.2) q.1 (f q.1)) := by
  have hiter : Computable (fun p : (ℕ × List ℕ) × ℕ =>
      causalGapIter op p.1.1 p.1.2 (f p.1.1) p.2) := by
    have hstep : Computable₂ (fun (p : (ℕ × List ℕ) × ℕ) (s : ℕ × ℕ) =>
        op.eval p.1.1 p.1.2 s.2 + 1) :=
      (Primrec.succ.to_comp.comp
        (op.computable.comp
          ((Computable.fst.comp Computable.fst).pair (Computable.snd.comp Computable.snd)))).to₂
    refine (Computable.nat_rec Computable.snd
      (hf.comp (Computable.fst.comp Computable.fst)) hstep).of_eq fun p => ?_
    induction p.2 with
    | zero => rfl
    | succ k ih => simpa [causalGapIter] using congrArg (fun v => op.eval p.1.1 p.1.2 v + 1) ih
  have hgapCheck : Computable₂ (fun (q : ℕ × List ℕ) (m : ℕ) =>
      gapFreeBool M.check (fun p => op.eval p.1 q.2 p.2) q.1 (causalGapIter op q.1 q.2 (f q.1) m)) := by
    have hinner : Computable₂ (fun (r : (ℕ × List ℕ) × ℕ) (i : ℕ) =>
        !inRangeCheckOf M.check i r.1.1 (causalGapIter op r.1.1 r.1.2 (f r.1.1) r.2)
          (op.eval r.1.1 r.1.2 (causalGapIter op r.1.1 r.1.2 (f r.1.1) r.2))) := by
      have hy : Computable (fun s : ((ℕ × List ℕ) × ℕ) × ℕ =>
          causalGapIter op s.1.1.1 s.1.1.2 (f s.1.1.1) s.1.2) :=
        hiter.comp Computable.fst
      have htop : Computable (fun s : ((ℕ × List ℕ) × ℕ) × ℕ =>
          op.eval s.1.1.1 s.1.1.2 (causalGapIter op s.1.1.1 s.1.1.2 (f s.1.1.1) s.1.2)) :=
        op.computable.comp ((Computable.fst.comp Computable.fst).pair hy)
      have hx : Computable (fun s : ((ℕ × List ℕ) × ℕ) × ℕ => s.1.1.1) :=
        Computable.fst.comp (Computable.fst.comp Computable.fst)
      have hi : Computable (fun s : ((ℕ × List ℕ) × ℕ) × ℕ => s.2) := Computable.snd
      have harg : Computable (fun s : ((ℕ × List ℕ) × ℕ) × ℕ =>
          ((s.2, s.1.1.1),
            (causalGapIter op s.1.1.1 s.1.1.2 (f s.1.1.1) s.1.2,
             op.eval s.1.1.1 s.1.1.2 (causalGapIter op s.1.1.1 s.1.1.2 (f s.1.1.1) s.1.2)))) :=
        (hi.pair hx).pair (hy.pair htop)
      exact (Primrec.not.to_comp.comp ((computable_inRangeCheckOf M).comp harg)).to₂
    have hn : Computable (fun r : (ℕ × List ℕ) × ℕ => r.1.1 + 1) :=
      Primrec.succ.to_comp.comp (Computable.fst.comp Computable.fst)
    have hfb := computable_forallBelow hinner hn
    have hgf : Computable (fun r : (ℕ × List ℕ) × ℕ =>
        gapFreeBool M.check (fun p => op.eval p.1 r.1.2 p.2) r.1.1
          (causalGapIter op r.1.1 r.1.2 (f r.1.1) r.2)) :=
      hfb.of_eq fun r => by
        unfold gapFreeBool
        exact forallBelow_congr fun _ _ => rfl
    exact hgf.to₂
  have hidx : Computable (fun q : ℕ × List ℕ =>
      findFirstBelow (fun r m =>
        gapFreeBool M.check (fun p => op.eval p.1 r.2 p.2) r.1
          (causalGapIter op r.1 r.2 (f r.1) m)) q (q.1 + 2)) :=
    computable_findFirstBelow hgapCheck
      (Primrec.nat_add.to_comp.comp Computable.fst (Computable.const 2))
  refine (hiter.comp (Computable.id.pair hidx)).of_eq fun q => ?_
  simp only [findGapLevel, findGapIndex]
  rw [causalGapIter_eq]
  congr 1
  exact findFirstBelow_congr fun k _ => by rw [causalGapIter_eq]

/-- `causalGapPrefix M op f` is computable whenever `f` is computable. -/
theorem computable_causalGapPrefix (M : BlumMeasure) (op : CausalGapOp)
    {f : ℕ → ℕ} (hf : Computable f) : Computable (causalGapPrefix M op f) := by
  have hval : Computable (fun q : ℕ × List ℕ =>
      findGapLevel M.check (fun p => op.eval p.1 q.2 p.2) q.1 (f q.1)) :=
    computable_causalGapStep M op hf
  have hstep : Computable₂ (fun (_ : ℕ) (q : ℕ × List ℕ) =>
      q.2 ++ [findGapLevel M.check (fun p => op.eval p.1 q.2 p.2) q.1 (f q.1)]) :=
    (Primrec.list_concat.to_comp.comp (Computable.snd.comp Computable.snd)
      (hval.comp Computable.snd)).to₂
  refine (Computable.nat_rec Computable.id (Computable.const ([] : List ℕ)) hstep).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ k ih => simpa [causalGapPrefix] using congrArg (fun h =>
      h ++ [findGapLevel M.check (fun p => op.eval p.1 h p.2) k (f k)]) ih

/-- `causalGapBound M op f` is total computable whenever `f` is computable. -/
theorem causalGapBound_computable (M : BlumMeasure) (op : CausalGapOp)
    {f : ℕ → ℕ} (hf : Computable f) : Computable (causalGapBound M op f) :=
  (computable_causalGapStep M op hf).comp (Computable.id.pair (computable_causalGapPrefix M op hf))

/-- **Flagship Theorem 2A (Causal Recursive Operator Gap Theorem):**
For any Blum measure `M`, any causal recursive operator `op : CausalGapOp`, and any computable
floor `f`, `t := causalGapBound M op f` is total computable, satisfies `∀ x, f x ≤ t x`, and
collapses `ComplexityClass M t = ComplexityClass M (op.apply t)`. -/
theorem borodin72_causal_operator_gap (M : BlumMeasure) (op : CausalGapOp)
    {f : ℕ → ℕ} (hf : Computable f) :
    let t := causalGapBound M op f
    Computable t ∧
    (∀ x, f x ≤ t x) ∧
    ComplexityClass M t = ComplexityClass M (op.apply t) := by
  refine ⟨causalGapBound_computable M op hf, fun x => ?_, ?_⟩
  · exact (findGapLevel_spec M (fun p => op.eval p.1 (causalGapPrefix M op f x) p.2) x (f x)
      (fun y => op.le_self x _ y)).2.1
  · apply Set.Subset.antisymm
    · exact complexityClass_mono fun x => op.le_self x ((List.range x).map (causalGapBound M op f))
        (causalGapBound M op f x)
    · rintro g ⟨e, hcomp, N, hN⟩
      refine ⟨e, hcomp, max N e, fun x hx => ?_⟩
      obtain ⟨s, hs, hsr⟩ := hN x (le_trans (le_max_left _ _) hx)
      have hgap := (findGapLevel_spec M (fun p => op.eval p.1 (causalGapPrefix M op f x) p.2)
        x (f x) (fun y => op.le_self x _ y)).2.2
      have hgap' : HasGapAt M (fun p => op.eval p.1 ((List.range x).map (causalGapBound M op f)) p.2)
          x (causalGapBound M op f x) := by
        simpa [causalGapBound, causalGapPrefix_eq_map] using hgap
      rcases hgap' e (le_trans (le_max_right _ _) hx) s hs with hlt | hgt
      · exact ⟨s, hs, Nat.le_of_lt hlt⟩
      · exact False.elim (not_lt_of_ge hsr hgt)

/-- Prefix-sum value `∑_{u < hist.length} r (u, hist[u])` computed recursively on `hist`. -/
def prefixSumAux (r : ℕ × ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | l =>
    let rec go (idx : ℕ) : List ℕ → ℕ
      | [] => 0
      | v :: vs => r (idx, v) + go (idx + 1) vs
    go 0 l

/-- Explicit indexed sum `∑_{u < n} r (u, hist.getD u 0)` for straightforward `Computable` proof. -/
def prefixSumList (r : ℕ × ℕ → ℕ) (hist : List ℕ) : ℕ :=
  let rec loop : ℕ → ℕ
    | 0 => 0
    | k + 1 => loop k + r (k, hist.getD k 0)
  loop hist.length

/-- `prefixSumList r ((List.range x).map t)` equals `((List.range x).map (fun u => r (u, t u))).sum`. -/
theorem prefixSumList_map_range (r : ℕ × ℕ → ℕ) (t : ℕ → ℕ) (x : ℕ) :
    prefixSumList r ((List.range x).map t) =
      ((List.range x).map (fun u => r (u, t u))).sum := by
  have hloop : ∀ k ≤ x,
      prefixSumList.loop r ((List.range x).map t) k =
        ((List.range k).map (fun u => r (u, t u))).sum := by
    intro k hk
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [prefixSumList.loop, ih (Nat.le_of_succ_le hk), List.range_succ, List.map_append,
        List.map_singleton, List.sum_append, List.sum_singleton]
      congr 2
      have hlen : m < ((List.range x).map t).length := by simp; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
      simp [List.getElem_map, List.getElem_range]
  simpa [prefixSumList] using hloop x le_rfl

/-- `prefixSumList r` is computable whenever `r` is computable. -/
theorem computable_prefixSumList {r : ℕ × ℕ → ℕ} (hr : Computable r) :
    Computable (prefixSumList r) := by
  have hstep : Computable₂ (fun (hist : List ℕ) (q : ℕ × ℕ) =>
      q.2 + r (q.1, hist.getD q.1 0)) := by
    have hget : Computable (fun s : List ℕ × (ℕ × ℕ) => s.1.getD s.2.1 0) :=
      (Primrec.list_getD 0).to_comp.comp Computable.fst (Computable.fst.comp Computable.snd)
    have hrval : Computable (fun s : List ℕ × (ℕ × ℕ) => r (s.2.1, s.1.getD s.2.1 0)) :=
      hr.comp ((Computable.fst.comp Computable.snd).pair hget)
    exact (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd) hrval).to₂
  refine (Computable.nat_rec Primrec.list_length.to_comp (Computable.const 0) hstep).of_eq fun l => ?_
  change Nat.rec 0 (fun k acc => acc + r (k, l.getD k 0)) l.length = prefixSumList.loop r l l.length
  induction l.length with
  | zero => rfl
  | succ k ih => simpa [prefixSumList.loop] using congrArg (· + r (k, l.getD k 0)) ih

/-- Cumulative prefix-sum operator `F(t)(x) = ∑_{u ≤ x} r (u, t u)`. -/
def prefixSumOp (r : ℕ × ℕ → ℕ) (t : ℕ → ℕ) (x : ℕ) : ℕ :=
  ((List.range (x + 1)).map (fun u => r (u, t u))).sum

/-- **Cumulative Prefix-Sum Operator Gap Corollary (`borodin72_prefix_sum_operator_gap`):**
For any Blum measure `M`, any computable inflationary `r`, and any computable floor `f`, there
exists total computable `t ≥ f` such that `C_Φ(t) = C_Φ(fun x => ∑_{u ≤ x} r (u, t u))`. -/
theorem borodin72_prefix_sum_operator_gap (M : BlumMeasure) {r : ℕ × ℕ → ℕ} {f : ℕ → ℕ}
    (hr_comp : Computable r) (hr_ge : ∀ x y, y ≤ r (x, y)) (hf_comp : Computable f) :
    ∃ t : ℕ → ℕ, Computable t ∧ (∀ x, f x ≤ t x) ∧
      ComplexityClass M t = ComplexityClass M (prefixSumOp r t) := by
  let op : CausalGapOp :=
    { eval := fun x hist y => prefixSumList r hist + r (x, y)
      le_self := fun x hist y => le_trans (hr_ge x y) (Nat.le_add_left _ _)
      computable := Primrec.nat_add.to_comp.comp
        ((computable_prefixSumList hr_comp).comp (Computable.snd.comp Computable.fst))
        (hr_comp.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)) }
  obtain ⟨hcomp, hfloor, heq⟩ := borodin72_causal_operator_gap M op hf_comp
  refine ⟨causalGapBound M op f, hcomp, hfloor, ?_⟩
  have hop_eq : op.apply (causalGapBound M op f) = prefixSumOp r (causalGapBound M op f) := by
    funext x
    simp only [CausalGapOp.apply, op, prefixSumOp, List.range_succ, List.map_append,
      List.map_singleton, List.sum_append, List.sum_singleton]
    rw [prefixSumList_map_range]
  simpa [hop_eq] using heq

/-! ## Section 4: Bounded-Lookahead Operator Gap Theorem (`F(t)(x) = r (x, t (x + 1))`) -/

/-- Maximum of `g` on the finite range `[a, a + len)`, defined by primitive recursion on `len`. -/
def maxOnRange (g : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => max (maxOnRange g a n) (g (a + n))

/-- Every point `a + d` (`d < len`) is bounded above by `maxOnRange g a len`. -/
theorem le_maxOnRange (g : ℕ → ℕ) (a : ℕ) :
    ∀ {len d : ℕ}, d < len → g (a + d) ≤ maxOnRange g a len
  | 0, _, hd => by omega
  | n + 1, d, hd => by
    simp only [maxOnRange]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hlt | rfl
    · exact le_trans (le_maxOnRange g a hlt) (le_max_left _ _)
    · exact le_max_right _ _

/-- `Primrec` for `Nat.max` via `Nat.max a b = if a ≤ b then b else a`. -/
theorem primrec_nat_max : Primrec₂ (max : ℕ → ℕ → ℕ) :=
  (Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst).of_eq
    fun p => by
      by_cases h : p.1 ≤ p.2
      · simp [h]
      · have hgt : p.2 ≤ p.1 := by omega
        simp [h, max_eq_left hgt]

/-- `maxOnRange` preserves `Computable` for parameterized functions `g : α → ℕ → ℕ`. -/
theorem computable_maxOnRange {α : Type} [Primcodable α] {g : α → ℕ → ℕ} {a len : α → ℕ}
    (hg : Computable₂ g) (ha : Computable a) (hlen : Computable len) :
    Computable (fun u => maxOnRange (g u) (a u) (len u)) := by
  have hstep : Computable₂ (fun (u : α) (q : ℕ × ℕ) => max q.2 (g u (a u + q.1))) :=
    (primrec_nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (hg.comp Computable.fst
        (Primrec.nat_add.to_comp.comp (ha.comp Computable.fst)
          (Computable.fst.comp Computable.snd)))).to₂
  refine (Computable.nat_rec hlen (Computable.const 0) hstep).of_eq fun u => ?_
  induction len u with
  | zero => rfl
  | succ k ih => simpa [maxOnRange] using congrArg (fun v => max v (g u (a u + k))) ih

/-- Block-wide upper envelope `blockR r a k y = max_{d < k + 2} r (a + d, y)`. -/
def blockR (r : ℕ × ℕ → ℕ) (a k y : ℕ) : ℕ :=
  maxOnRange (fun x => r (x, y)) a (k + 2)

/-- Block-wide lower floor `blockFloor f a k = max_{d < k + 2} f (a + d)`. -/
def blockFloor (f : ℕ → ℕ) (a k : ℕ) : ℕ :=
  maxOnRange f a (k + 2)

/-- `blockR` dominates `r (a + d, y)` for all `d < k + 2`, hence is inflationary. -/
theorem le_blockR (r : ℕ × ℕ → ℕ) (a k y d : ℕ) (hd : d < k + 2) :
    r (a + d, y) ≤ blockR r a k y :=
  le_maxOnRange (fun x => r (x, y)) a hd

/-- `blockR` is inflationary (`y ≤ blockR r a k y`) whenever `r` is inflationary. -/
theorem blockR_ge_self {r : ℕ × ℕ → ℕ} (hr : ∀ x y, y ≤ r (x, y)) (a k y : ℕ) :
    y ≤ blockR r a k y :=
  le_trans (hr (a + 0) y) (le_blockR r a k y 0 (by omega))

/-- Disjoint block-level iteration sequence starting at `blockFloor f a k`. -/
def blockIter (r : ℕ × ℕ → ℕ) (a k floor : ℕ) : ℕ → ℕ
  | 0 => floor
  | m + 1 => blockR r a k (blockIter r a k floor m) + 1

/-- Every `blockIter` value lies at or above `floor`. -/
theorem blockIter_ge_floor {r : ℕ × ℕ → ℕ} (hr : ∀ x y, y ≤ r (x, y))
    (a k floor : ℕ) : ∀ m : ℕ, floor ≤ blockIter r a k floor m
  | 0 => le_rfl
  | m + 1 =>
    le_trans (blockIter_ge_floor hr a k floor m)
      (le_trans (blockR_ge_self hr a k _) (Nat.le_succ _))

/-- Strict separation of `blockIter` intervals `[y_{m₁}, blockR y_{m₁}]` and
`[y_{m₂}, blockR y_{m₂}]` for `m₁ < m₂`. -/
theorem blockIter_strict_sep {r : ℕ × ℕ → ℕ} (hr : ∀ x y, y ≤ r (x, y))
    (a k floor : ℕ) :
    ∀ {m₁ m₂ : ℕ}, m₁ < m₂ →
      blockR r a k (blockIter r a k floor m₁) < blockIter r a k floor m₂ := by
  intro m₁ m₂ hlt
  induction m₂ with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
    · have h1 := ih hlt'
      have h2 := blockR_ge_self hr a k (blockIter r a k floor j)
      simp only [blockIter]
      omega
    · simp only [blockIter]
      omega

/-- Boolean test verifying that candidate plateau height `v` avoids `[v, r (a + d, v)]` for
every index `i ≤ k` and every offset `d < k + 2` in block `k`. -/
def blockGapFreeBool (check : ℕ → ℕ → ℕ → Bool) (r : ℕ × ℕ → ℕ) (a k v : ℕ) : Bool :=
  forallBelow (fun p i =>
    forallBelow (fun q d =>
      !inRangeCheckOf check q.2 (q.1.1 + d) q.1.2 (r (q.1.1 + d, q.1.2)))
      (p, i) (k + 2)) (a, v) (k + 1)

/-- Specification of `blockGapFreeBool M.check r a k v = true`. -/
theorem blockGapFreeBool_eq_true_iff (M : BlumMeasure) (r : ℕ × ℕ → ℕ) (a k v : ℕ) :
    blockGapFreeBool M.check r a k v = true ↔
      ∀ i ≤ k, ∀ d < k + 2, ∀ s ∈ M.cost i (a + d), s < v ∨ r (a + d, v) < s := by
  simp only [blockGapFreeBool, forallBelow_eq_true_iff]
  constructor
  · intro h i hi d hd s hs
    have hnot := h i (Nat.lt_succ_of_le hi) d hd
    simp only [Bool.not_eq_true'] at hnot
    by_contra hmid
    push Not at hmid
    have hci : costInInterval M i (a + d) v (r (a + d, v)) := ⟨s, hs, hmid.1, hmid.2⟩
    have htrue := (inRangeCheckOf_eq_true_iff M i (a + d) v (r (a + d, v))).mpr hci
    rw [hnot] at htrue
    cases htrue
  · intro h i hi d hd
    simp only [Bool.not_eq_true']
    cases hval : inRangeCheckOf M.check i (a + d) v (r (a + d, v)) with
    | false => rfl
    | true =>
      obtain ⟨s, hs, hlo, hhi⟩ := (inRangeCheckOf_eq_true_iff M i (a + d) v (r (a + d, v))).mp hval
      rcases h i (Nat.lt_succ_iff.mp hi) d hd s hs with hlt | hgt <;> omega

/-- **2D Finite Pigeonhole Lemma (`exists_block_gap_level`):**
Among `(k + 1) * (k + 2) + 1` disjoint block intervals `[y_m, blockR y_m]`, at least one `m`
avoids all `(k + 1) * (k + 2)` runtimes `{Φ_i(a + d) | i ≤ k, d < k + 2}`. -/
theorem exists_block_gap_level (M : BlumMeasure) (r : ℕ × ℕ → ℕ) (a k floor : ℕ)
    (hr : ∀ x y, y ≤ r (x, y)) :
    ∃ m < (k + 1) * (k + 2) + 1,
      blockGapFreeBool M.check r a k (blockIter r a k floor m) = true := by
  by_contra hall
  push Not at hall
  have hhit : ∀ m : ℕ, ∃ p : ℕ × ℕ, m < (k + 1) * (k + 2) + 1 →
      p ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 2) ∧
      ∃ s ∈ M.cost p.1 (a + p.2),
        blockIter r a k floor m ≤ s ∧ s ≤ blockR r a k (blockIter r a k floor m) := by
    intro m
    by_cases hm : m < (k + 1) * (k + 2) + 1
    · have hfalse : ¬ (blockGapFreeBool M.check r a k (blockIter r a k floor m) = true) :=
        hall m hm
      rw [blockGapFreeBool_eq_true_iff] at hfalse
      push Not at hfalse
      obtain ⟨i, hi, d, hd, s, hs, hlo, hhi⟩ := hfalse
      refine ⟨(i, d), fun _ => ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi),
        Finset.mem_range.mpr hd⟩, s, hs, hlo, le_trans hhi (le_blockR r a k _ d hd)⟩⟩
    · exact ⟨(0, 0), fun h => False.elim (hm h)⟩
  choose f hf using hhit
  have hcard : (Finset.range (k + 1) ×ˢ Finset.range (k + 2)).card <
      (Finset.range ((k + 1) * (k + 2) + 1)).card := by
    simp
  have hmaps : ∀ m ∈ Finset.range ((k + 1) * (k + 2) + 1),
      f m ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 2) :=
    fun m hm => (hf m (Finset.mem_range.mp hm)).1
  obtain ⟨m₁, hm₁, m₂, hm₂, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  obtain ⟨s₁, hs₁_mem, hs₁_lo, hs₁_hi⟩ := (hf m₁ (Finset.mem_range.mp hm₁)).2
  obtain ⟨s₂, hs₂_mem, hs₂_lo, hs₂_hi⟩ := (hf m₂ (Finset.mem_range.mp hm₂)).2
  rw [hfeq] at hs₁_mem
  have hseq : s₁ = s₂ := Part.mem_unique hs₁_mem hs₂_mem
  subst hseq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := blockIter_strict_sep hr a k floor hlt
    omega
  · have := blockIter_strict_sep hr a k floor hgt
    omega

/-- Plateau height chosen for block `k` starting at `a`. -/
def blockVal (check : ℕ → ℕ → ℕ → Bool) (r : ℕ × ℕ → ℕ) (f : ℕ → ℕ) (k a : ℕ) : ℕ :=
  let fl := blockFloor f a k
  let m := findFirstBelow
    (fun p j => blockGapFreeBool check r p.1 p.2 (blockIter r p.1 p.2 (blockFloor f p.1 p.2) j))
    (a, k) ((k + 1) * (k + 2) + 1)
  blockIter r a k fl m

/-- Active-index predicate at offset `d` in block starting at `a` with height `v`:
index `i` is still active iff `Φ_i(a + u) ≤ v` for every earlier offset `u < d`. -/
def activeAt (check : ℕ → ℕ → ℕ → Bool) (a v d i : ℕ) : Bool :=
  forallBelow (fun p u => leCheckOf check p.2.2 (p.1 + u) p.2.1) (a, (v, i)) d

/-- Stopping predicate at offset `d`: every active index `i ≤ k` satisfies `Φ_i(a + d) ≤ v`. -/
def allActiveStopAt (check : ℕ → ℕ → ℕ → Bool) (k a v d : ℕ) : Bool :=
  forallBelow (fun p i => !activeAt check p.1 p.2.1 p.2.2 i || leCheckOf check i (p.1 + p.2.2) p.2.1)
    (a, (v, d)) (k + 1)

/-- Pigeonhole termination of `allActiveStopAt`: among the `k + 2` offsets `d ∈ {0, ..., k + 1}`,
at least one satisfies `allActiveStopAt`, because each non-stopping offset eliminates at least one
previously active index from `{0, ..., k}`. -/
theorem exists_block_stop (check : ℕ → ℕ → ℕ → Bool) (k a v : ℕ) :
    ∃ d < k + 2, allActiveStopAt check k a v d = true := by
  by_contra hall
  push Not at hall
  have hfail : ∀ d : ℕ, ∃ i : ℕ, d < k + 2 →
      i ∈ Finset.range (k + 1) ∧
      activeAt check a v d i = true ∧
      leCheckOf check i (a + d) v = false := by
    intro d
    by_cases hd : d < k + 2
    · have hne : ¬ (allActiveStopAt check k a v d = true) := hall d hd
      rw [allActiveStopAt, forallBelow_eq_true_iff] at hne
      push Not at hne
      obtain ⟨i, hi, hbad⟩ := hne
      cases hact : activeAt check a v d i with
      | false =>
        exfalso
        apply hbad
        simp [hact]
      | true =>
        cases hle : leCheckOf check i (a + d) v with
        | true =>
          exfalso
          apply hbad
          simp [hle]
        | false =>
          exact ⟨i, fun _ => ⟨Finset.mem_range.mpr hi, hact, hle⟩⟩
    · exact ⟨0, fun h => False.elim (hd h)⟩
  choose f hf using hfail
  have hcard : (Finset.range (k + 1)).card < (Finset.range (k + 2)).card := by simp
  have hmaps : ∀ d ∈ Finset.range (k + 2), f d ∈ Finset.range (k + 1) :=
    fun d hd => (hf d (Finset.mem_range.mp hd)).1
  obtain ⟨d₁, hd₁, d₂, hd₂, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  obtain ⟨_, hact₁, hle₁⟩ := hf d₁ (Finset.mem_range.mp hd₁)
  obtain ⟨_, hact₂, hle₂⟩ := hf d₂ (Finset.mem_range.mp hd₂)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [activeAt, forallBelow_eq_true_iff] at hact₂
    have htrue := hact₂ d₁ hlt
    rw [← hfeq] at htrue
    rw [hle₁] at htrue
    cases htrue
  · rw [activeAt, forallBelow_eq_true_iff] at hact₁
    have htrue := hact₁ d₂ hgt
    rw [hfeq] at htrue
    rw [hle₂] at htrue
    cases htrue

/-- Offset `d_stop ≤ k + 1` where block `k` stops. -/
def blockStopOffset (check : ℕ → ℕ → ℕ → Bool) (k a v : ℕ) : ℕ :=
  findFirstBelow (fun p d => allActiveStopAt check p.1 p.2.1 p.2.2 d) (k, (a, v)) (k + 2)

/-- Start index `a_k` of block `k`, defined recursively with `a_0 = 0` and
`a_{k+1} = a_k + blockStopOffset + 1`. -/
def blockStart (check : ℕ → ℕ → ℕ → Bool) (r : ℕ × ℕ → ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let a := blockStart check r f k
    let v := blockVal check r f k a
    a + blockStopOffset check k a v + 1

/-- Strictly increasing invariant: `blockStart k < blockStart (k + 1)` and `k ≤ blockStart k`. -/
theorem blockStart_lt_succ (check : ℕ → ℕ → ℕ → Bool) (r : ℕ × ℕ → ℕ) (f : ℕ → ℕ) (k : ℕ) :
    blockStart check r f k < blockStart check r f (k + 1) := by
  simp only [blockStart]
  omega

/-- Linear lower bound: `k ≤ blockStart check r f k` for every `k`. -/
theorem le_blockStart (check : ℕ → ℕ → ℕ → Bool) (r : ℕ × ℕ → ℕ) (f : ℕ → ℕ) :
    ∀ k : ℕ, k ≤ blockStart check r f k
  | 0 => le_rfl
  | k + 1 =>
    have h1 := le_blockStart check r f k
    have h2 := blockStart_lt_succ check r f k
    by omega

/-- Monotonicity of `blockStart`. -/
theorem blockStart_mono (check : ℕ → ℕ → ℕ → Bool) (r : ℕ × ℕ → ℕ) (f : ℕ → ℕ)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) : blockStart check r f k₁ ≤ blockStart check r f k₂ := by
  induction k₂ with
  | zero =>
    have hk : k₁ = 0 := Nat.le_zero.mp hle
    subst hk
    exact le_rfl
  | succ j ih =>
    rcases Nat.le_succ_iff.mp hle with hle' | rfl
    · exact le_trans (ih hle') (Nat.le_of_lt (blockStart_lt_succ check r f j))
    · exact le_rfl

/-- Unique block index `k ≤ x` containing `x`, i.e., `blockStart k ≤ x < blockStart (k + 1)`. -/
def blockOf (check : ℕ → ℕ → ℕ → Bool) (r : ℕ × ℕ → ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  findFirstBelow (fun y k => decide (y < blockStart check r f (k + 1))) x (x + 1)

/-- Specification of `blockOf`: `blockStart (blockOf x) ≤ x < blockStart (blockOf x + 1)`. -/
theorem blockOf_spec (check : ℕ → ℕ → ℕ → Bool) (r : ℕ × ℕ → ℕ) (f : ℕ → ℕ) (x : ℕ) :
    blockStart check r f (blockOf check r f x) ≤ x ∧
    x < blockStart check r f (blockOf check r f x + 1) := by
  have hex : ∃ k < x + 1, decide (x < blockStart check r f (k + 1)) = true := by
    refine ⟨x, Nat.lt_succ_self x, decide_eq_true ?_⟩
    have := le_blockStart check r f (x + 1)
    omega
  obtain ⟨_, hsat, hmin⟩ :=
    findFirstBelow_spec (fun y k => decide (y < blockStart check r f (k + 1))) x (x + 1) hex
  refine ⟨?_, of_decide_eq_true hsat⟩
  cases hk : blockOf check r f x with
  | zero => simp [blockStart]
  | succ j =>
    have hlt : j < blockOf check r f x := by omega
    have hfalse := hmin j hlt
    have hnot : ¬ (x < blockStart check r f (j + 1)) := by
      intro h
      rw [decide_eq_true h] at hfalse
      cases hfalse
    omega

/-- Uniqueness of the block containing `x`. -/
theorem blockOf_eq_of_mem (check : ℕ → ℕ → ℕ → Bool) (r : ℕ × ℕ → ℕ) (f : ℕ → ℕ) {x k : ℕ}
    (hlo : blockStart check r f k ≤ x) (hhi : x < blockStart check r f (k + 1)) :
    blockOf check r f x = k := by
  set k' := blockOf check r f x
  obtain ⟨hlo', hhi'⟩ := blockOf_spec check r f x
  have hlo'' : blockStart check r f k' ≤ x := hlo'
  have hhi'' : x < blockStart check r f (k' + 1) := hhi'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : blockStart check r f (k' + 1) ≤ blockStart check r f k :=
      blockStart_mono check r f (Nat.succ_le_of_lt hlt)
    omega
  · have hmono : blockStart check r f (k + 1) ≤ blockStart check r f k' :=
      blockStart_mono check r f (Nat.succ_le_of_lt hgt)
    omega

/-- The bounded-lookahead operator gap bound `lookaheadGapBound M r f x`: constant plateau
height `blockVal` on each block `[blockStart k, blockStart (k + 1))`. -/
def lookaheadGapBound (M : BlumMeasure) (r : ℕ × ℕ → ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  let k := blockOf M.check r f x
  blockVal M.check r f k (blockStart M.check r f k)

/-- `lookaheadGapBound M r f` dominates the floor `f` everywhere. -/
theorem lookaheadGapBound_ge_floor (M : BlumMeasure) (r : ℕ × ℕ → ℕ) (f : ℕ → ℕ)
    (hr : ∀ x y, y ≤ r (x, y)) (x : ℕ) : f x ≤ lookaheadGapBound M r f x := by
  set k := blockOf M.check r f x
  obtain ⟨hlo, hhi⟩ := blockOf_spec M.check r f x
  change blockStart M.check r f k ≤ x at hlo
  change x < blockStart M.check r f (k + 1) at hhi
  set a := blockStart M.check r f k
  set v := blockVal M.check r f k a
  have hstop_le : blockStopOffset M.check k a v < k + 2 :=
    (findFirstBelow_spec (fun p d => allActiveStopAt M.check p.1 p.2.1 p.2.2 d) (k, (a, v)) (k + 2)
      (exists_block_stop M.check k a v)).1
  have hhi' : x < a + blockStopOffset M.check k a v + 1 := by
    simpa [blockStart, a, v] using hhi
  have hd : x - a < k + 2 := by omega
  have hfl : f x ≤ blockFloor f a k := by
    unfold blockFloor
    have hle := le_maxOnRange f a hd
    simpa [Nat.add_sub_of_le hlo] using hle
  exact le_trans hfl (blockIter_ge_floor hr _ _ _ _)

private theorem computable_blockR {r : ℕ × ℕ → ℕ} (hr : Computable r) :
    Computable (fun p : (ℕ × ℕ) × ℕ => blockR r p.1.1 p.1.2 p.2) := by
  have hg : Computable₂ (fun (p : (ℕ × ℕ) × ℕ) (x : ℕ) => r (x, p.2)) :=
    (hr.comp (Computable.snd.pair (Computable.snd.comp Computable.fst))).to₂
  have ha : Computable (fun p : (ℕ × ℕ) × ℕ => p.1.1) :=
    Computable.fst.comp Computable.fst
  have hlen : Computable (fun p : (ℕ × ℕ) × ℕ => p.1.2 + 2) :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.fst) (Computable.const 2)
  exact computable_maxOnRange hg ha hlen

private theorem computable_blockFloor {f : ℕ → ℕ} (hf : Computable f) :
    Computable (fun p : ℕ × ℕ => blockFloor f p.1 p.2) := by
  have hg : Computable₂ (fun (_ : ℕ × ℕ) (x : ℕ) => f x) :=
    (hf.comp Computable.snd).to₂
  have hlen : Computable (fun p : ℕ × ℕ => p.2 + 2) :=
    Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 2)
  exact computable_maxOnRange hg Computable.fst hlen

private theorem computable_blockIter {r : ℕ × ℕ → ℕ} (hr : Computable r) :
    Computable (fun p : ((ℕ × ℕ) × ℕ) × ℕ => blockIter r p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  have hstep : Computable₂ (fun (p : ((ℕ × ℕ) × ℕ) × ℕ) (q : ℕ × ℕ) =>
      blockR r p.1.1.1 p.1.1.2 q.2 + 1) :=
    (Primrec.succ.to_comp.comp
      ((computable_blockR hr).comp
        ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
          (Computable.snd.comp Computable.snd)))).to₂
  refine (Computable.nat_rec Computable.snd (Computable.snd.comp Computable.fst) hstep).of_eq fun p => ?_
  induction p.2 with
  | zero => rfl
  | succ m ih => simpa [blockIter] using congrArg (fun v => blockR r p.1.1.1 p.1.1.2 v + 1) ih

private theorem computable_blockGapFreeBool (M : BlumMeasure) {r : ℕ × ℕ → ℕ} (hr : Computable r) :
    Computable (fun p : (ℕ × ℕ) × ℕ => blockGapFreeBool M.check r p.1.1 p.1.2 p.2) := by
  have hinner : Computable₂ (fun (q : ((ℕ × ℕ) × ℕ) × ℕ) (d : ℕ) =>
      !inRangeCheckOf M.check q.2 (q.1.1.1 + d) q.1.2 (r (q.1.1.1 + d, q.1.2))) := by
    have hx : Computable (fun s : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => s.1.1.1.1 + s.2) :=
      Primrec.nat_add.to_comp.comp
        (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
        Computable.snd
    have hv : Computable (fun s : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => s.1.1.2) :=
      Computable.snd.comp (Computable.fst.comp Computable.fst)
    have hi : Computable (fun s : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => s.1.2) :=
      Computable.snd.comp Computable.fst
    have harg : Computable (fun s : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        ((s.1.2, s.1.1.1.1 + s.2), (s.1.1.2, r (s.1.1.1.1 + s.2, s.1.1.2)))) :=
      (hi.pair hx).pair (hv.pair (hr.comp (hx.pair hv)))
    exact (Primrec.not.to_comp.comp ((computable_inRangeCheckOf M).comp harg)).to₂
  have hlen1 : Computable (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.2 + 2) :=
    Primrec.nat_add.to_comp.comp
      (Computable.snd.comp (Computable.fst.comp Computable.fst)) (Computable.const 2)
  have houter : Computable₂ (fun (p : (ℕ × ℕ) × ℕ) (i : ℕ) =>
      forallBelow (fun (q : ((ℕ × ℕ) × ℕ) × ℕ) d =>
        !inRangeCheckOf M.check q.2 (q.1.1.1 + d) q.1.2 (r (q.1.1.1 + d, q.1.2)))
        (p, i) (p.1.2 + 2)) :=
    (computable_forallBelow hinner hlen1).to₂
  have hlen2 : Computable (fun p : (ℕ × ℕ) × ℕ => p.1.2 + 1) :=
    Primrec.succ.to_comp.comp (Computable.snd.comp Computable.fst)
  refine (computable_forallBelow houter hlen2).of_eq fun p => ?_
  exact forallBelow_congr fun _ _ => forallBelow_congr fun _ _ => rfl

private theorem computable_blockVal (M : BlumMeasure) {r : ℕ × ℕ → ℕ} {f : ℕ → ℕ}
    (hr : Computable r) (hf : Computable f) :
    Computable (fun p : ℕ × ℕ => blockVal M.check r f p.1 p.2) := by
  have hsw0 : Computable (fun p : ℕ × ℕ => (p.2, p.1)) :=
    Computable.snd.pair Computable.fst
  have hfl : Computable (fun p : ℕ × ℕ => blockFloor f p.2 p.1) :=
    computable_comp_eq (computable_blockFloor hf) hsw0 (fun _ => rfl)
  have hswap : Computable (fun q : (ℕ × ℕ) × ℕ => (q.1.2, q.1.1)) :=
    computable_comp_eq hsw0 Computable.fst (fun _ => rfl)
  have hfl1 : Computable (fun q : (ℕ × ℕ) × ℕ => blockFloor f q.1.2 q.1.1) :=
    computable_comp_eq hfl Computable.fst (fun _ => rfl)
  have hiter : Computable (fun q : (ℕ × ℕ) × ℕ =>
      blockIter r q.1.2 q.1.1 (blockFloor f q.1.2 q.1.1) q.2) :=
    computable_comp_eq (computable_blockIter hr)
      ((hswap.pair hfl1).pair Computable.snd) (fun _ => rfl)
  have hp : Computable₂ (fun (p : ℕ × ℕ) (j : ℕ) =>
      blockGapFreeBool M.check r p.2 p.1 (blockIter r p.2 p.1 (blockFloor f p.2 p.1) j)) :=
    (computable_comp_eq (computable_blockGapFreeBool M hr) (hswap.pair hiter) (fun _ => rfl)).to₂
  have hbound : Computable (fun p : ℕ × ℕ => (p.1 + 1) * (p.1 + 2) + 1) :=
    Primrec.succ.to_comp.comp
      (Primrec.nat_mul.to_comp.comp
        (Primrec.succ.to_comp.comp Computable.fst)
        (Primrec.nat_add.to_comp.comp Computable.fst (Computable.const 2)))
  have hm : Computable (fun p : ℕ × ℕ =>
      findFirstBelow
        (fun q j => blockGapFreeBool M.check r q.2 q.1 (blockIter r q.2 q.1 (blockFloor f q.2 q.1) j))
        p ((p.1 + 1) * (p.1 + 2) + 1)) :=
    computable_findFirstBelow hp hbound
  refine computable_comp_eq hiter (Computable.id.pair hm) fun p => ?_
  dsimp only [blockVal]
  congr 1
  exact findFirstBelow_congr fun _ _ => rfl

private theorem computable_activeAt (M : BlumMeasure) :
    Computable (fun p : ((ℕ × ℕ) × ℕ) × ℕ => activeAt M.check p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  have hstep : Computable₂ (fun (p : ((ℕ × ℕ) × ℕ) × ℕ) (u : ℕ) =>
      leCheckOf M.check p.2 (p.1.1.1 + u) p.1.1.2) := by
    have ha : Computable (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1) :=
      Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
    have hv : Computable (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2) :=
      Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
    have hi : Computable (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.2) :=
      Computable.snd.comp Computable.fst
    have hu : Computable (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.2) := Computable.snd
    have harg : Computable (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        ((q.1.2, q.1.1.1.1 + q.2), q.1.1.1.2)) :=
      (hi.pair (Primrec.nat_add.to_comp.comp ha hu)).pair hv
    exact (computable_comp_eq (computable_leCheckOf M) harg (fun _ => rfl)).to₂
  have hlen : Computable (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.2) :=
    Computable.snd.comp Computable.fst
  refine (computable_forallBelow hstep hlen).of_eq fun p => ?_
  unfold activeAt
  exact forallBelow_congr fun _ _ => rfl

private theorem computable_allActiveStopAt (M : BlumMeasure) :
    Computable (fun p : (ℕ × (ℕ × ℕ)) × ℕ => allActiveStopAt M.check p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  have hp : Computable₂ (fun (p : (ℕ × (ℕ × ℕ)) × ℕ) (i : ℕ) =>
      !activeAt M.check p.1.2.1 p.1.2.2 p.2 i || leCheckOf M.check i (p.1.2.1 + p.2) p.1.2.2) := by
    have ha : Computable (fun q : ((ℕ × (ℕ × ℕ)) × ℕ) × ℕ => q.1.1.2.1) :=
      Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
    have hv : Computable (fun q : ((ℕ × (ℕ × ℕ)) × ℕ) × ℕ => q.1.1.2.2) :=
      Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
    have hd : Computable (fun q : ((ℕ × (ℕ × ℕ)) × ℕ) × ℕ => q.1.2) :=
      Computable.snd.comp Computable.fst
    have hi : Computable (fun q : ((ℕ × (ℕ × ℕ)) × ℕ) × ℕ => q.2) := Computable.snd
    have harg1 : Computable (fun q : ((ℕ × (ℕ × ℕ)) × ℕ) × ℕ =>
        (((q.1.1.2.1, q.1.1.2.2), q.1.2), q.2)) :=
      ((ha.pair hv).pair hd).pair hi
    have hact0 : Computable (fun q : ((ℕ × (ℕ × ℕ)) × ℕ) × ℕ =>
        activeAt M.check q.1.1.2.1 q.1.1.2.2 q.1.2 q.2) :=
      computable_comp_eq (computable_activeAt M) harg1 (fun _ => rfl)
    have hact : Computable (fun q : ((ℕ × (ℕ × ℕ)) × ℕ) × ℕ =>
        !activeAt M.check q.1.1.2.1 q.1.1.2.2 q.1.2 q.2) :=
      computable_comp_eq Primrec.not.to_comp hact0 (fun _ => rfl)
    have harg2 : Computable (fun q : ((ℕ × (ℕ × ℕ)) × ℕ) × ℕ =>
        ((q.2, q.1.1.2.1 + q.1.2), q.1.1.2.2)) :=
      (hi.pair (Primrec.nat_add.to_comp.comp ha hd)).pair hv
    have hle : Computable (fun q : ((ℕ × (ℕ × ℕ)) × ℕ) × ℕ =>
        leCheckOf M.check q.2 (q.1.1.2.1 + q.1.2) q.1.1.2.2) :=
      computable_comp_eq (computable_leCheckOf M) harg2 (fun _ => rfl)
    exact (Primrec.or.to_comp.comp hact hle).to₂
  have hlen : Computable (fun p : (ℕ × (ℕ × ℕ)) × ℕ => p.1.1 + 1) :=
    Primrec.succ.to_comp.comp (Computable.fst.comp Computable.fst)
  refine (computable_forallBelow hp hlen).of_eq fun p => ?_
  unfold allActiveStopAt
  exact forallBelow_congr fun _ _ => rfl

private theorem computable_blockStopOffset (M : BlumMeasure) :
    Computable (fun p : ℕ × (ℕ × ℕ) => blockStopOffset M.check p.1 p.2.1 p.2.2) :=
  computable_findFirstBelow (computable_allActiveStopAt M).to₂
    (Primrec.nat_add.to_comp.comp Computable.fst (Computable.const 2))

private theorem computable_blockStart (M : BlumMeasure) {r : ℕ × ℕ → ℕ} {f : ℕ → ℕ}
    (hr : Computable r) (hf : Computable f) : Computable (blockStart M.check r f) := by
  have hstep_inner : Computable (fun q : ℕ × ℕ =>
      q.2 + blockStopOffset M.check q.1 q.2 (blockVal M.check r f q.1 q.2) + 1) := by
    have hk : Computable (fun q : ℕ × ℕ => q.1) := Computable.fst
    have ha : Computable (fun q : ℕ × ℕ => q.2) := Computable.snd
    have hv : Computable (fun q : ℕ × ℕ => blockVal M.check r f q.1 q.2) :=
      computable_blockVal M hr hf
    have harg : Computable (fun q : ℕ × ℕ => (q.1, (q.2, blockVal M.check r f q.1 q.2))) :=
      hk.pair (ha.pair hv)
    have hoff : Computable (fun q : ℕ × ℕ =>
        blockStopOffset M.check q.1 q.2 (blockVal M.check r f q.1 q.2)) :=
      computable_comp_eq (computable_blockStopOffset M) harg (fun _ => rfl)
    exact Primrec.succ.to_comp.comp (Primrec.nat_add.to_comp.comp ha hoff)
  have hstep : Computable₂ (fun (_ : ℕ) (q : ℕ × ℕ) =>
      q.2 + blockStopOffset M.check q.1 q.2 (blockVal M.check r f q.1 q.2) + 1) :=
    (hstep_inner.comp Computable.snd).to₂
  refine (Computable.nat_rec Computable.id (Computable.const 0) hstep).of_eq fun k => ?_
  induction k with
  | zero => rfl
  | succ j ih =>
    simpa [blockStart] using congrArg
      (fun a => a + blockStopOffset M.check j a (blockVal M.check r f j a) + 1) ih

/-- `lookaheadGapBound M r f` is total computable whenever `r` and `f` are computable. -/
theorem lookaheadGapBound_computable (M : BlumMeasure) {r : ℕ × ℕ → ℕ} {f : ℕ → ℕ}
    (hr : Computable r) (hf : Computable f) : Computable (lookaheadGapBound M r f) := by
  have hbs := computable_blockStart M hr hf
  have hp : Computable₂ (fun (y k : ℕ) => decide (y < blockStart M.check r f (k + 1))) :=
    ((Primrec.nat_lt.decide).to_comp.comp Computable.fst
      (hbs.comp (Primrec.succ.to_comp.comp Computable.snd))).to₂
  have hbo : Computable (blockOf M.check r f) :=
    computable_findFirstBelow hp Primrec.succ.to_comp
  exact (computable_blockVal M hr hf).comp (hbo.pair (hbs.comp hbo))

/-- **Flagship Theorem 2B (Borodin–Constable Bounded-Lookahead Operator Gap Theorem):**
For any Blum measure `M`, any total computable inflationary `r : ℕ × ℕ → ℕ` (`r (x, y) ≥ y`),
and any total computable lower floor `f : ℕ → ℕ`, the block-plateau bound
`t := lookaheadGapBound M r f` is total computable, dominates `f`, and collapses
`ComplexityClass M t = ComplexityClass M (fun x => max (t x) (r (x, t (x + 1))))`
as well as `ComplexityClass M (fun x => r (x, t (x + 1))) ⊆ ComplexityClass M t`. -/
theorem borodin72_lookahead_operator_gap (M : BlumMeasure) {r : ℕ × ℕ → ℕ} {f : ℕ → ℕ}
    (hr_comp : Computable r) (hr_ge : ∀ x y, y ≤ r (x, y)) (hf_comp : Computable f) :
    let t := lookaheadGapBound M r f
    Computable t ∧
    (∀ x, f x ≤ t x) ∧
    ComplexityClass M (fun x => r (x, t (x + 1))) ⊆ ComplexityClass M t ∧
    ComplexityClass M t = ComplexityClass M (fun x => max (t x) (r (x, t (x + 1)))) := by
  intro t
  have hcomp : Computable t := lookaheadGapBound_computable M hr_comp hf_comp
  have hfloor : ∀ x, f x ≤ t x := lookaheadGapBound_ge_floor M r f hr_ge
  have hsub_core : ∀ (e N : ℕ),
      (∀ x ≥ N, costLe M e x (r (x, t (x + 1))) ∨ costLe M e x (t x)) →
      ∀ x ≥ blockStart M.check r f (max N e), costLe M e x (t x) := by
    intro e N hN x hx
    set k := blockOf M.check r f x
    obtain ⟨hlo, hhi⟩ := blockOf_spec M.check r f x
    change blockStart M.check r f k ≤ x at hlo
    change x < blockStart M.check r f (k + 1) at hhi
    have hk_ge : max N e ≤ k := by
      by_contra hlt
      push Not at hlt
      have hle_succ : k + 1 ≤ max N e := by omega
      have hbm := blockStart_mono M.check r f hle_succ
      omega
    have he_le_k : e ≤ k := le_trans (le_max_right _ _) hk_ge
    set a := blockStart M.check r f k
    set v := blockVal M.check r f k a
    set dstop := blockStopOffset M.check k a v
    have hhi_eq : blockStart M.check r f (k + 1) = a + dstop + 1 := rfl
    have hx_le : x ≤ a + dstop := by omega
    have ht_on_block : ∀ u, a ≤ u → u ≤ a + dstop → t u = v := by
      intro u hu_lo hu_hi
      have hbo : blockOf M.check r f u = k :=
        blockOf_eq_of_mem M.check r f hu_lo (by omega)
      simp only [t, lookaheadGapBound, hbo, a, v]
    have hgap_block : ∀ i ≤ k, ∀ d < k + 2, ∀ s ∈ M.cost i (a + d),
        s < v ∨ r (a + d, v) < s := by
      have hex := exists_block_gap_level M r a k (blockFloor f a k) hr_ge
      obtain ⟨_, hsat, _⟩ := findFirstBelow_spec
        (fun p j => blockGapFreeBool M.check r p.1 p.2 (blockIter r p.1 p.2 (blockFloor f p.1 p.2) j))
        (a, k) ((k + 1) * (k + 2) + 1) hex
      exact (blockGapFreeBool_eq_true_iff M r a k v).mp hsat
    have hdstop_spec := findFirstBelow_spec
      (fun p d => allActiveStopAt M.check p.1 p.2.1 p.2.2 d) (k, (a, v)) (k + 2)
      (exists_block_stop M.check k a v)
    have hdstop_lt : dstop < k + 2 := hdstop_spec.1
    have hinterior : ∀ u < dstop, costLe M e (a + u) v := by
      intro u hu
      have hgeN : N ≤ a + u := by
        have h1 : N ≤ k := le_trans (le_max_left _ _) hk_ge
        have h2 : k ≤ a := le_blockStart M.check r f k
        omega
      have ht_u : t (a + u) = v := ht_on_block (a + u) (Nat.le_add_right _ _) (by omega)
      have ht_u1 : t (a + u + 1) = v := ht_on_block (a + u + 1) (by omega) (by omega)
      rcases hN (a + u) hgeN with hlook | hcur
      · rw [ht_u1] at hlook
        obtain ⟨s, hs, hsr⟩ := hlook
        rcases hgap_block e he_le_k u (by omega) s hs with hlt | hgt
        · exact ⟨s, hs, Nat.le_of_lt hlt⟩
        · exact False.elim (not_lt_of_ge hsr hgt)
      · simpa [ht_u] using hcur
    have hact_stop : activeAt M.check a v dstop e = true := by
      rw [activeAt, forallBelow_eq_true_iff]
      intro u hu
      exact (leCheckOf_eq_true_iff M e (a + u) v).mpr (hinterior u hu)
    have hstop_all := (forallBelow_eq_true_iff _ _ _).mp hdstop_spec.2.1
    have hstop_e := hstop_all e (Nat.lt_succ_of_le he_le_k)
    change (!activeAt M.check a v dstop e || leCheckOf M.check e (a + dstop) v) = true at hstop_e
    have hboundary : costLe M e (a + dstop) v := by
      rw [hact_stop] at hstop_e
      simp only [Bool.not_true, Bool.false_or] at hstop_e
      exact (leCheckOf_eq_true_iff M e (a + dstop) v).mp hstop_e
    have ht_x : t x = v := ht_on_block x hlo hx_le
    rw [ht_x]
    rcases lt_or_eq_of_le hx_le with hlt | heq
    · have := hinterior (x - a) (by omega)
      simpa [Nat.add_sub_of_le hlo] using this
    · simpa [heq] using hboundary
  have hsub1 : ComplexityClass M (fun x => r (x, t (x + 1))) ⊆ ComplexityClass M t := by
    rintro g ⟨e, hcomp_e, N, hN⟩
    exact ⟨e, hcomp_e, blockStart M.check r f (max N e),
      hsub_core e N (fun x hx => Or.inl (hN x hx))⟩
  have hmax_eq : ComplexityClass M t = ComplexityClass M (fun x => max (t x) (r (x, t (x + 1)))) := by
    apply Set.Subset.antisymm
    · exact complexityClass_mono (fun x => le_max_left _ _)
    · rintro g ⟨e, hcomp_e, N, hN⟩
      refine ⟨e, hcomp_e, blockStart M.check r f (max N e), hsub_core e N fun x hx => ?_⟩
      obtain ⟨s, hs, hsm⟩ := hN x hx
      rcases le_max_iff.mp hsm with h1 | h2
      · exact Or.inr ⟨s, hs, h1⟩
      · exact Or.inl ⟨s, hs, h2⟩
  exact ⟨hcomp, hfloor, hsub1, hmax_eq⟩

end PNP.Borodin72GapConstructionCore
