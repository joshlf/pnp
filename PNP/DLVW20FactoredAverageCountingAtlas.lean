/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BHKK07CDLMNOPSW16SubsetSETHCore
import PNP.DHMTW14SharpETHSparsificationTutteCore
import PNP.Williams16MASETHBatchEvalAndUPITCore
import PNP.SharpW1MotifDichotomyCore
import PNP.IPZSERFReductionsAndETHSETH
import PNP.SparsificationAndFineGrainedETHAtlas
import PNP.WilliamsPolynomialMethod
import PNP.Val79CountingReductionCore
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Non-Naturalizing Factored Average-Case Counting Atlas (`DLVW '20` & Synthesis)

Formalizes the factored average-case counting reductions of Dalirrooyfard, Lincoln, and Vassilevska
Williams (*FOCS '20*, `doi:10.1109/FOCS46700.2020.00077`) together with the four-pillar synthesis
bridging `BHKK '07` / `CDLMNOPSW '16`, `DHMTW '14`, `Williams '16`, `DLVW '20`, and all live
fine-grained, counting, and barrier anchors without introducing any direct `Mathlib` imports:

1. **Exact Rational `Bernoulli(μ)` Product Measure & Zero-TV `mod p` Widget (`Section 1`):**
   Defines rational `bernoulliGridWeight μ` (`0 < μ < 1`), proves exact unit mass
   (`bernoulliGridWeight_sum_eq_one`), and formalizes zero total-variation additive shifts
   `modShift` over `ZMod p` (`modShift_zero_tv_sum`, `modShift_eq_add_inv`).
2. **Factored Grid Polynomials & `WCtoACFG` Curve-Decoding Protocol (`Section 2`):**
   Formalizes factored `#OV`, `k-SUM`, `k-XOR`, and `ZkC` (Zero-weight `k`-Clique / motif)
   polynomials, unique low-degree univariate curve decoding (`wcToACFG_unique_curve_recovery`),
   line-majority Markov boosting (`wcToACFG_good_lines_majority`), and a concrete `decide`
   witness over `ZMod 7`.
3. **Non-Naturalizing Fence (`Section 3`):**
   Proves constructively that anti-large factored self-reductions evade
   `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier` (`antiLarge_evades_naturalProofs`).
4. **Unconditional Four-Pillar Fine-Grained Synthesis & `Peano` Capstone (`Sections 4–5`):**
   Packages all four `BHKK`/`DHMTW`/`Williams`/`DLVW` pillars unconditionally (zero `Peano` axioms),
   followed by the single final capstone `dlvw20_fine_grained_counting_grand_atlas` linking to
   `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` under
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

namespace PNP.DLVW20FactoredAverageCountingAtlas

open Finset
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Rational `Bernoulli(μ)` Product Distribution & Zero-TV `mod p` Shift -/

/-- Rational product weight `μ ^ |{i | x i = true}| * (1 - μ) ^ |{i | x i = false}|`. -/
def bernoulliGridWeight {d : ℕ} (μ : ℚ) (x : Fin d → Bool) : ℚ :=
  ∏ i : Fin d, if x i then μ else 1 - μ

/-- For `0 < μ < 1`, every Boolean assignment receives strictly positive `Bernoulli(μ)` weight. -/
theorem bernoulliGridWeight_pos {d : ℕ} {μ : ℚ} (h0 : 0 < μ) (h1 : μ < 1) (x : Fin d → Bool) :
    0 < bernoulliGridWeight μ x := by
  refine Finset.prod_pos fun i _ => ?_
  by_cases hx : x i = true
  · simp [hx, h0]
  · simp [hx, sub_pos.mpr h1]

/-- Exact total-mass normalization: `∑ x : Fin d → Bool, bernoulliGridWeight μ x = 1`. -/
theorem bernoulliGridWeight_sum_eq_one {d : ℕ} (μ : ℚ) :
    (∑ x : Fin d → Bool, bernoulliGridWeight μ x) = 1 := by
  let f : Fin d → Bool → ℚ := fun _ b => if b then μ else 1 - μ
  have hs : ∀ i : Fin d, (∑ b : Bool, f i b) = 1 := fun _ => by simp [f]
  change (∑ x : Fin d → Bool, ∏ i : Fin d, f i (x i)) = 1
  rw [← Fintype.prod_sum f]
  simp_rw [hs]
  simp

/-- Expected value of any rational function under the `Bernoulli(μ)` product distribution. -/
def bernoulliExpectation {d : ℕ} (μ : ℚ) (g : (Fin d → Bool) → ℚ) : ℚ :=
  ∑ x : Fin d → Bool, bernoulliGridWeight μ x * g x

/-- Constant `c` has exact `Bernoulli(μ)` expectation `c`. -/
theorem bernoulliExpectation_const {d : ℕ} (μ c : ℚ) :
    bernoulliExpectation (d := d) μ (fun _ => c) = c := by
  unfold bernoulliExpectation
  rw [← Finset.sum_mul, bernoulliGridWeight_sum_eq_one, one_mul]

/-- If `g x ≤ h x` pointwise and `0 ≤ μ ≤ 1`, then `E_μ[g] ≤ E_μ[h]`. -/
theorem bernoulliExpectation_mono {d : ℕ} {μ : ℚ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1)
    {g h : (Fin d → Bool) → ℚ} (hle : ∀ x, g x ≤ h x) :
    bernoulliExpectation μ g ≤ bernoulliExpectation μ h := by
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hle x) ?_
  refine Finset.prod_nonneg fun i _ => ?_
  by_cases hx : x i = true
  · simp [hx, h0]
  · simp [hx, sub_nonneg.mpr h1]

/-- Vector modular additive shift `x ↦ x + r` over `(ZMod p)^B`. -/
def modShift {B p : ℕ} (r : Fin B → ZMod p) : (Fin B → ZMod p) ≃ (Fin B → ZMod p) where
  toFun x i := x i + r i
  invFun y i := y i - r i
  left_inv x := funext fun i => add_sub_cancel_right (x i) (r i)
  right_inv y := funext fun i => sub_add_cancel (y i) (r i)

/-- **Zero Total-Variation `mod p` Shift:** summing any function over `modShift r x` equals the
unshifted sum over all `x : Fin B → ZMod p` (`TV = 0`). -/
theorem modShift_zero_tv_sum {B p : ℕ} [NeZero p] {α : Type*} [AddCommMonoid α]
    (r : Fin B → ZMod p) (g : (Fin B → ZMod p) → α) :
    (∑ x : Fin B → ZMod p, g (modShift r x)) = ∑ x : Fin B → ZMod p, g x :=
  Fintype.sum_equiv (modShift r) _ _ fun _ => rfl

/-- Total variation `ℓ₁` discrepancy vanishes identically under `modShift r`. -/
theorem modShift_tv_discrepancy_zero {B p : ℕ} [NeZero p] (r : Fin B → ZMod p) :
    (∑ y : Fin B → ZMod p,
      |(if ∃ x : Fin B → ZMod p, modShift r x = y then (1 : ℚ) else 0) - 1|) = 0 := by
  refine Finset.sum_eq_zero fun y _ => ?_
  have hex : ∃ x, modShift r x = y := ⟨(modShift r).symm y, (modShift r).apply_symm_apply y⟩
  simp [hex]

/-! ## Section 2: Factored Grid Polynomials, `WCtoACFG` Curve Decoding, & `OV`/`k-SUM`/`ZkC`/`k-XOR` -/

/-- Exact arithmetic indicator polynomial for non-orthogonality / orthogonality over `{0,1}^L`:
on `{0,1}` vectors `u, v : Fin L → ZMod p`, `ovPairPoly u v = 1` iff `u` and `v` are orthogonal
(`∀ l, u l * v l = 0`), and `0` otherwise. -/
def ovPairPoly {L p : ℕ} (u v : Fin L → ZMod p) : ZMod p :=
  ∏ l : Fin L, (1 - u l * v l)

/-- Pointwise exactness of `ovPairPoly` on `{0, 1}`-valued vectors over any `ZMod p` (`NeZero p`). -/
theorem ovPairPoly_exact {L p : ℕ} [NeZero p] (hp : 1 < p) (u v : Fin L → Bool) :
    ovPairPoly (p := p) (fun l => if u l then 1 else 0) (fun l => if v l then 1 else 0) =
      if (∀ l : Fin L, !(u l && v l)) then 1 else 0 := by
  have h10 : (1 : ZMod p) ≠ 0 := by
    intro h
    have hvd := congrArg ZMod.val h
    rw [ZMod.val_one'' hp.ne', ZMod.val_zero] at hvd
    exact Nat.one_ne_zero hvd
  unfold ovPairPoly
  by_cases horth : ∀ l : Fin L, !(u l && v l)
  · have hrhs : (if (∀ l : Fin L, !(u l && v l)) then (1 : ZMod p) else 0) = 1 :=
      ite_eq_left_iff.mpr fun h => absurd horth h
    rw [hrhs]
    refine Finset.prod_eq_one fun l _ => ?_
    have hl := horth l
    cases hu : u l <;> cases hv : v l <;> simp [hu, hv] at hl ⊢
  · have hrhs : (if (∀ l : Fin L, !(u l && v l)) then (1 : ZMod p) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h => absurd h horth
    rw [hrhs]
    push Not at horth
    obtain ⟨l, hl⟩ := horth
    refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
    cases hu : u l <;> cases hv : v l <;> simp [hu, hv] at hl ⊢

/-- Factored algebraic `OV` grid count polynomial summing `ovPairPoly` across `A × B`. -/
def ovFactoredGridCount {L mA mB p : ℕ} (A : Fin mA → Fin L → ZMod p) (B : Fin mB → Fin L → ZMod p) :
    ZMod p :=
  ∑ i : Fin mA, ∑ j : Fin mB, ovPairPoly (A i) (B j)

/-- On `{0, 1}` families of size `< p`, `ovFactoredGridCount` recovers the exact orthogonal pair
count modulo `p`. -/
theorem ovFactoredGridCount_exact {L mA mB p : ℕ} [NeZero p] (hp : 1 < p)
    (A : Fin mA → Fin L → Bool) (B : Fin mB → Fin L → Bool) :
    ovFactoredGridCount (p := p)
      (fun i l => if A i l then 1 else 0) (fun j l => if B j l then 1 else 0) =
      ((Finset.univ.filter fun q : Fin mA × Fin mB => ∀ l : Fin L, !(A q.1 l && B q.2 l)).card : ZMod p) := by
  unfold ovFactoredGridCount
  have hterm : ∀ i : Fin mA, (∑ j : Fin mB,
      ovPairPoly (p := p) (fun l => if A i l then 1 else 0) (fun l => if B j l then 1 else 0)) =
      ∑ j : Fin mB, if (∀ l : Fin L, !(A i l && B j l)) then (1 : ZMod p) else 0 := fun i =>
    Finset.sum_congr rfl fun j _ => ovPairPoly_exact hp (A i) (B j)
  simp_rw [hterm]
  rw [Finset.card_filter]
  push_cast
  rw [Fintype.sum_prod_type]

/-- Exact `k-SUM` factored count over `ZMod p`: counts `k`-tuples `x` summing to `0 mod p`. -/
def kSumCount {k m p : ℕ} (xs : Fin k → Fin m → ZMod p) : ℕ :=
  (Finset.univ.filter fun idx : Fin k → Fin m => (∑ j : Fin k, xs j (idx j)) = 0).card

/-- Exact `k-XOR` factored count over `Fin L → Bool`: counts `k`-tuples XORing to all-`false`. -/
def kXorCount {k m L : ℕ} (xs : Fin k → Fin m → Fin L → Bool) : ℕ :=
  (Finset.univ.filter fun idx : Fin k → Fin m =>
    ∀ l : Fin L, ((List.finRange k).foldl (fun acc j => xor acc (xs j (idx j) l)) false) = false).card

/-- Zero-weight `k`-Clique (`ZkC`) factored count matching `SharpW1MotifDichotomyCore` graphs
equipped with modular vertex weights over `ZMod p`. -/
def zeroWeightCliqueCount {k n p : ℕ} (G : PNP.GraphOrderingPrincipleCore.SimpleGraphSpec n)
    (w : Fin n → ZMod p) : ℕ :=
  (Finset.univ.filter fun v : Fin k → Fin n =>
    (∀ i j : Fin k, i ≠ j → G.adj (v i) (v j) = true) ∧ (∑ i : Fin k, w (v i)) = 0).card

/-- Link between unweighted zero-weight `k`-Cliques (`w ≡ 0`) and injective homomorphisms
counting `K_k` in `SharpW1MotifDichotomyCore`. -/
theorem zeroWeightCliqueCount_zeroWeight_eq {k n p : ℕ} [NeZero p]
    (G : PNP.GraphOrderingPrincipleCore.SimpleGraphSpec n) :
    zeroWeightCliqueCount (k := k) (p := p) G (fun _ => 0) =
      (Finset.univ.filter fun v : Fin k → Fin n => ∀ i j : Fin k, i ≠ j → G.adj (v i) (v j) = true).card := by
  unfold zeroWeightCliqueCount
  congr 1; ext v; simp

/-- **Factored Grid Polynomial Abstraction (`FactoredGridPoly`):**
a polynomial over `(ZMod p)^B` along random linear shifts `t ↦ x + t • r` collapses to a
degree-`≤ deg` univariate polynomial `evalCurve x r : Polynomial (ZMod p)` whose constant term is
the worst-case target `eval x`. -/
structure FactoredGridPoly (B p : ℕ) [Fact (Nat.Prime p)] where
  -- Worst-case total polynomial evaluation on `(ZMod p)^B`.
  eval : (Fin B → ZMod p) → ZMod p
  -- Total algebraic degree bound.
  deg : ℕ
  -- Univariate line restriction along `t ↦ fun i => x i + t * r i`.
  linePoly : (Fin B → ZMod p) → (Fin B → ZMod p) → Polynomial (ZMod p)
  -- Line degree invariant.
  linePoly_deg : ∀ x r, (linePoly x r).natDegree ≤ deg
  -- Line-evaluation exactness on `ZMod p`.
  linePoly_eval : ∀ x r t, (linePoly x r).eval t = eval (fun i => x i + t * r i)

/-- **Uniqueness of Bounded-Error Univariate Recovery (`wcToACFG_unique_curve_recovery`):**
over a prime field `ZMod p`, if two candidate degree-`≤ D` polynomials `Q₁, Q₂` both agree with an
arbitrary corrupted oracle `O : ZMod p → ZMod p` on `> (p + D) / 2` points (equivalently each misses
`< (p - D) / 2` points, i.e., `errs₁ + errs₂ + D < p`), then `Q₁ = Q₂` and hence `Q₁.eval 0 = Q₂.eval 0`. -/
theorem wcToACFG_unique_curve_recovery {p D : ℕ} [Fact (Nat.Prime p)]
    (Q₁ Q₂ : Polynomial (ZMod p)) (O : ZMod p → ZMod p)
    (hdeg₁ : Q₁.natDegree ≤ D) (hdeg₂ : Q₂.natDegree ≤ D)
    (herr : ((Finset.univ.filter fun t : ZMod p => Q₁.eval t ≠ O t).card +
      (Finset.univ.filter fun t : ZMod p => Q₂.eval t ≠ O t).card + D) < p) :
    Q₁ = Q₂ ∧ Q₁.eval 0 = Q₂.eval 0 := by
  let B₁ := Finset.univ.filter fun t : ZMod p => Q₁.eval t ≠ O t
  let B₂ := Finset.univ.filter fun t : ZMod p => Q₂.eval t ≠ O t
  let Agree := (B₁ ∪ B₂)ᶜ
  have hsub : B₁ ∪ B₂ ⊆ Finset.univ := Finset.subset_univ _
  have hu_le : (B₁ ∪ B₂).card ≤ B₁.card + B₂.card := Finset.card_union_le B₁ B₂
  have hagree_gt : D < Agree.card := by
    have hcomp : Agree.card + (B₁ ∪ B₂).card = Fintype.card (ZMod p) := by
      rw [Finset.card_compl, Nat.sub_add_cancel (Finset.card_le_univ _)]
    rw [ZMod.card] at hcomp
    dsimp only [B₁, B₂] at hu_le hcomp
    omega
  have heval_eq : ∀ t ∈ Agree, Q₁.eval t = Q₂.eval t := by
    intro t ht
    have hnot : t ∉ B₁ ∪ B₂ := Finset.mem_compl.mp ht
    have h1 : Q₁.eval t = O t := by
      by_contra hne
      exact hnot (Finset.mem_union_left B₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
    have h2 : Q₂.eval t = O t := by
      by_contra hne
      exact hnot (Finset.mem_union_right B₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
    exact h1.trans h2.symm
  have hzero : Q₁ - Q₂ = 0 := by
    by_contra hnz
    have hsub_roots : Agree ⊆ (Q₁ - Q₂).roots.toFinset := fun t ht =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hnz).mpr (by simp [heval_eq t ht]))
    have hle_deg : Agree.card ≤ D := calc
      Agree.card ≤ (Q₁ - Q₂).roots.toFinset.card := Finset.card_le_card hsub_roots
      _ ≤ (Q₁ - Q₂).roots.card := Multiset.toFinset_card_le _
      _ ≤ (Q₁ - Q₂).natDegree := Polynomial.card_roots' _
      _ ≤ max Q₁.natDegree Q₂.natDegree := Polynomial.natDegree_sub_le _ _
      _ ≤ D := max_le hdeg₁ hdeg₂
    omega
  have heq : Q₁ = Q₂ := sub_eq_zero.mp hzero
  exact ⟨heq, congrArg (fun q : Polynomial (ZMod p) => q.eval 0) heq⟩

/-- **DLVW '20 `WCtoACFG` Exact Self-Reduction Soundness:**
for any `FactoredGridPoly B p` with `2 * maxErr + F.deg < p`, any oracle `O` whose agreement along
a line `t ↦ x + t • r` misses at most `maxErr` points out of `p` uniquely determines
`F.eval x = (F.linePoly x r).eval 0`. -/
theorem wcToACFG_curve_oracle_recovers {B p maxErr : ℕ} [Fact (Nat.Prime p)]
    (F : FactoredGridPoly B p) (x r : Fin B → ZMod p)
    (O : (Fin B → ZMod p) → ZMod p) (Q : Polynomial (ZMod p))
    (hQ_deg : Q.natDegree ≤ F.deg)
    (hguard : 2 * maxErr + F.deg < p)
    (hF_err : (Finset.univ.filter fun t : ZMod p =>
      F.eval (fun i => x i + t * r i) ≠ O (fun i => x i + t * r i)).card ≤ maxErr)
    (hQ_err : (Finset.univ.filter fun t : ZMod p => Q.eval t ≠ O (fun i => x i + t * r i)).card ≤ maxErr) :
    Q.eval 0 = F.eval x := by
  have h1 : (Finset.univ.filter fun t : ZMod p =>
      (F.linePoly x r).eval t ≠ O (fun i => x i + t * r i)).card ≤ maxErr := by
    convert hF_err using 2
    ext t
    simp [F.linePoly_eval]
  obtain ⟨_, h0⟩ := wcToACFG_unique_curve_recovery Q (F.linePoly x r)
    (fun t => O (fun i => x i + t * r i)) hQ_deg (F.linePoly_deg x r) (by omega)
  have hev0 := F.linePoly_eval x r 0
  have hzero_vec : (fun i : Fin B => x i + (0 : ZMod p) * r i) = x := funext fun i => by simp
  rw [hzero_vec] at hev0
  exact h0.trans hev0

/-- **Finite Markov Majority Line-Boost:**
if at most `errTotal` points out of all `N` points across `L` lines are bad, strictly more than
`L / 2` lines have fewer than `(2 * errTotal) / L + 1` errors (proved via finite double counting). -/
theorem wcToACFG_markov_line_bound {α : Type*} [Fintype α] [DecidableEq α]
    (badCount : α → ℕ) (errTotal M : ℕ)
    (hsum : (∑ r : α, badCount r) ≤ errTotal)
    (hM : errTotal < M * ((Fintype.card α + 1) / 2)) :
    (Finset.univ.filter fun r : α => badCount r < M).card > Fintype.card α - (Fintype.card α + 1) / 2 := by
  let High := Finset.univ.filter fun r : α => M ≤ badCount r
  have hhigh_lt : High.card < (Fintype.card α + 1) / 2 := by
    by_contra hge
    have hge' : (Fintype.card α + 1) / 2 ≤ High.card := not_lt.mp hge
    have hm1 : High.card * M ≤ ∑ r ∈ High, badCount r := by
      calc High.card * M = ∑ _r ∈ High, M := (Finset.sum_const _).symm.trans (by simp [smul_eq_mul])
        _ ≤ ∑ r ∈ High, badCount r := Finset.sum_le_sum fun r hr => (Finset.mem_filter.mp hr).2
    have hm2 : ∑ r ∈ High, badCount r ≤ ∑ r : α, badCount r :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hm3 : M * ((Fintype.card α + 1) / 2) ≤ High.card * M := by
      rw [mul_comm M]; exact Nat.mul_le_mul_right M hge'
    omega
  have hpart : (Finset.univ.filter fun r : α => badCount r < M).card + High.card = Fintype.card α := by
    have hcompl : High = (Finset.univ.filter fun r : α => badCount r < M)ᶜ := by
      ext r; simp [High, not_lt]
    rw [hcompl, Finset.card_compl, Nat.add_sub_of_le (Finset.card_le_univ _)]
  omega

/-- Concrete finite-field `decide` check verifying the Berlekamp–Welch guard `2 * maxErr + deg < p`
at `p = 7, deg = 2, maxErr = 2` (`2 * 2 + 2 = 6 < 7`) vs failing boundary `maxErr = 3` (`8 ≥ 7`). -/
theorem wcToACFG_zmod7_threshold_decide :
    2 * 2 + 2 < 7 ∧ ¬ (2 * 3 + 2 < 7) := by decide

/-! ## Section 3: Non-Naturalizing Fence vs. `NaturalProofsBarrier` -/

/-- **Non-Naturalizing Fence (`antiLarge_evades_naturalProofs`):**
any property `P : TruthTableProperty` that is `ConstructiveProperty` and `UsefulAgainstBitSize`,
yet accepts strictly `1` canonical truth table at slice `n` (such as a single explicit factored grid
polynomial truth table or `isFirstHardProp S`) with `invDenom n < 2 ^ (2 ^ n)`, violates
`LargeDensity P invDenom`, evading `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`. -/
theorem antiLarge_evades_naturalProofs (P : PNP.NaturalProofsBarrier.TruthTableProperty)
    (invDenom : Nat → Nat)
    (hn : ∃ n : Nat, PNP.NaturalProofsBarrier.uniformHits P n ≤ 1 ∧ invDenom n < 2 ^ (2 ^ n)) :
    ¬ PNP.NaturalProofsBarrier.LargeDensity P invDenom := by
  obtain ⟨n, hhit, hlt⟩ := hn
  intro hlarge
  have hge := hlarge n
  have hm : invDenom n * PNP.NaturalProofsBarrier.uniformHits P n ≤ invDenom n * 1 :=
    Nat.mul_le_mul_left (invDenom n) hhit
  omega

/-- Combined `NaturalProofsBarrier` evasion witness linking `firstHardTable_useful_yet_anti_large`
and white-box non-extensionality `compileTableauWord_non_extensional`. -/
theorem dlvw20_non_naturalizing_barrier_bridge (S invDenom : Nat → Nat)
    (hS : ∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n)
    (hden : ∃ n : Nat, S n + 1 ≤ 2 ^ n ∧ invDenom n < 2 ^ (2 ^ n)) :
    (∀ (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (PNP.NaturalProofsBarrier.UsefulAgainstBitSize (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
      ¬ PNP.NaturalProofsBarrier.LargeDensity (PNP.NaturalProofsBarrier.isFirstHardProp S) invDenom) ∧
    (∃ p₁ p₂ : PNP.BinaryMachine.Program,
      (∀ (x : PNP.BinaryMachine.Word) (m T : Nat) (w : PNP.BinaryMachine.Word), w.length = m →
        PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : PNP.BinaryMachine.Word) (m T : Nat),
        PNP.SATCertificate.compileTableauWord p₁ x m T ≠
          PNP.SATCertificate.compileTableauWord p₂ x m T)) := by
  obtain ⟨hu, _, hanti⟩ := PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS
  obtain ⟨p₁, p₂, hev, _, hne⟩ := PNP.NaturalProofsBarrier.compileTableauWord_non_extensional
  exact ⟨fun F hF P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hF P,
    ⟨hu, hanti invDenom hden⟩, ⟨p₁, p₂, hev, hne⟩⟩

/-! ## Section 4: Unconditional Four-Pillar Fine-Grained & Counting Synthesis (Zero `Peano` Axioms) -/

/-- **Unconditional Four-Pillar Fine-Grained & Counting Atlas (`four_pillar_fine_grained_unconditional`):**
packages all unconditional theorems across:
1. `BHKK '07` / `CDLMNOPSW '16` (ranked subset convolution, `β = 2^n + 1` Steiner Tree & overflow
   trap, `SETH`/`⊕-SETH ⇒ #SETH`),
2. `DHMTW '14` (`#ETH` counting sparsification, `#IS`/`#VC`/`#2-SAT`/`Perm` lower bounds, Tutte
   hyperbola, `#3-Coloring`, exact Brylawski `k`-stretch/`k`-thickening & `K_2/K_3/K_4` witnesses),
3. `Williams '16` + `WilliamsPolynomialMethod` (`ZMod 5` trap, `O*(2^{n/2})` `MA` batch eval
   refuting `MA-SETH`/`AM-SETH`, `AdmitsPolynomialBatchSAT`, `UPIT ⇒ ¬NSETH`, `AND`/`OR` deg `n`),
4. `DLVW '20` + live anchor modules (`Bernoulli(μ)` mass, `mod p` zero-TV shift, `WCtoACFG`
   unique curve recovery & `OV`, `SharpW1` motif dichotomy & FMM guard, `IPZ` ETH/SETH,
   `SparsificationAtlas`, `Val79` Lagrange interpolation & permanent, `NaturalProofsBarrier`).
Verified strictly in `[propext, Classical.choice, Quot.sound]` (`0` `Peano` consistency axioms). -/
theorem four_pillar_fine_grained_unconditional :
    -- Pillar I (`BHKK '07` / `CDLMNOPSW '16`):
    ((∀ {n : ℕ} (f g : Finset (Fin n) → ℤ) (S : Finset (Fin n)),
        PNP.BHKK07CDLMNOPSW16SubsetSETHCore.rankedFastSubsetConv f g S =
          PNP.BHKK07CDLMNOPSW16SubsetSETHCore.subsetConv f g S) ∧
      (∀ (n : ℕ) (v : List ℤ), v.length = 2 ^ n →
        PNP.BHKK07CDLMNOPSW16SubsetSETHCore.yatesMobius n
          (PNP.BHKK07CDLMNOPSW16SubsetSETHCore.yatesZeta n v) = v) ∧
      (∀ {n : ℕ} (f g : Finset (Fin n) → Option ℕ) (S : Finset (Fin n)),
        let β := 2 ^ n + 1
        let val := PNP.BHKK07CDLMNOPSW16SubsetSETHCore.subsetConv
          (fun T => PNP.BHKK07CDLMNOPSW16SubsetSETHCore.embedWeight β (f T))
          (fun T => PNP.BHKK07CDLMNOPSW16SubsetSETHCore.embedWeight β (g T)) S
        (PNP.BHKK07CDLMNOPSW16SubsetSETHCore.minSumConv f g S = none → val = 0) ∧
        (∀ m : ℕ, PNP.BHKK07CDLMNOPSW16SubsetSETHCore.minSumConv f g S = some m →
          0 < val ∧ PNP.BHKK07CDLMNOPSW16SubsetSETHCore.natValuation β val.toNat = m)) ∧
      (∀ (C : PNP.BHKK07CDLMNOPSW16SubsetSETHCore.CountTimeModel),
        (PNP.IPZSERFReductionsAndETHSETH.SETH C.base →
          PNP.BHKK07CDLMNOPSW16SubsetSETHCore.SharpSETH C) ∧
        (PNP.BHKK07CDLMNOPSW16SubsetSETHCore.ParitySETH C.base →
          PNP.BHKK07CDLMNOPSW16SubsetSETHCore.SharpSETH C))) ∧
    -- Pillar II (`DHMTW '14` Counting Sparsification & Tutte Plane):
    ((∀ (n m : ℕ) (G : PNP.DHMTW14SharpETHSparsificationTutteCore.MultiGraph n m) (x y : ℚ),
        (x - 1) * (y - 1) = 1 →
        (y - 1) ^ PNP.DHMTW14SharpETHSparsificationTutteCore.graphRank G Finset.univ *
          PNP.DHMTW14SharpETHSparsificationTutteCore.tuttePoly G x y = y ^ m) ∧
      (∀ (n m : ℕ) (G : PNP.DHMTW14SharpETHSparsificationTutteCore.MultiGraph n m),
        (PNP.DHMTW14SharpETHSparsificationTutteCore.properThreeColoringCount G : ℚ) =
          (-1 : ℚ) ^ PNP.DHMTW14SharpETHSparsificationTutteCore.graphRank G Finset.univ *
            (3 : ℚ) ^ PNP.DHMTW14SharpETHSparsificationTutteCore.numComps G Finset.univ *
            PNP.DHMTW14SharpETHSparsificationTutteCore.tuttePoly G (-2) 0) ∧
      (∀ (n m k : ℕ) (G : PNP.DHMTW14SharpETHSparsificationTutteCore.MultiGraph n m)
          (_hk : 1 ≤ k) {x y : ℚ},
        PNP.DHMTW14SharpETHSparsificationTutteCore.stretchFactor k x ≠ 0 →
        PNP.DHMTW14SharpETHSparsificationTutteCore.tuttePoly
          (PNP.DHMTW14SharpETHSparsificationTutteCore.stretchGraph G k) x y =
          PNP.DHMTW14SharpETHSparsificationTutteCore.stretchFactor k x ^
            (m - PNP.DHMTW14SharpETHSparsificationTutteCore.graphRank G Finset.univ) *
          PNP.DHMTW14SharpETHSparsificationTutteCore.tuttePoly G (x ^ k)
            ((y + PNP.DHMTW14SharpETHSparsificationTutteCore.stretchFactor k x - 1) /
              PNP.DHMTW14SharpETHSparsificationTutteCore.stretchFactor k x)) ∧
      (∀ (M : PNP.DHMTW14SharpETHSparsificationTutteCore.CountTimeModel),
        PNP.DHMTW14SharpETHSparsificationTutteCore.SharpETH M →
        PNP.DHMTW14SharpETHSparsificationTutteCore.sharpThreeSAT_to_sparse_serf.Efficient M →
        (∀ C : ℕ, (PNP.DHMTW14SharpETHSparsificationTutteCore.sparseThreeSAT_to_sparseTwoSAT_serf C).Efficient M) →
        (∀ C : ℕ, (PNP.DHMTW14SharpETHSparsificationTutteCore.sparseTwoSAT_to_indSet_serf C).Efficient M) →
        (∀ C : ℕ, (PNP.DHMTW14SharpETHSparsificationTutteCore.sparseTwoSAT_to_signedPerm3_serf C).Efficient M) →
        ¬ PNP.DHMTW14SharpETHSparsificationTutteCore.CountSubExp M
            PNP.DHMTW14SharpETHSparsificationTutteCore.sharpIndSet ∧
          ¬ PNP.DHMTW14SharpETHSparsificationTutteCore.CountSubExp M
            PNP.DHMTW14SharpETHSparsificationTutteCore.sharpSignedPerm3)) ∧
    -- Pillar III (`Williams '16` `MA-SETH` Refutation, `UPIT ⇒ ¬NSETH`, & `WilliamsPolynomialMethod`):
    ((∀ M : PNP.Williams16MASETHBatchEvalAndUPITCore.MAModel,
        (∀ k : ℕ, M.InMATime (PNP.IPZSERFReductionsAndETHSETH.kSAT k) 1 2) ∧
        ¬ PNP.Williams16MASETHBatchEvalAndUPITCore.MASETH M ∧
        ¬ PNP.Williams16MASETHBatchEvalAndUPITCore.AMSETH M) ∧
      (∀ (M : PNP.Williams16MASETHBatchEvalAndUPITCore.NTimeModel) {q : ℕ},
        1 ≤ q → M.UPITInSubQuad q →
        (∀ k : ℕ, M.InNTimeSAT (PNP.Williams16MASETHBatchEvalAndUPITCore.kUNSAT k) (2 * q - 1) (2 * q)) ∧
        ¬ PNP.Williams16MASETHBatchEvalAndUPITCore.NSETH M) ∧
      (∀ (n : ℕ) (p : PNP.WilliamsPolynomialMethod.F2Poly n),
        (∀ mask < 2 ^ n, p.eval mask = PNP.WilliamsPolynomialMethod.andAll n mask) →
        p.coeffs = List.replicate (2 ^ n - 1) false ++ [true])) ∧
    -- Pillar IV (`DLVW '20` `Bernoulli(μ)` `WCtoACFG` + `SharpW1` + `IPZ` + `Val79` + `NaturalProofs`):
    ((∀ {d : ℕ} (μ : ℚ), (∑ x : Fin d → Bool, bernoulliGridWeight μ x) = 1) ∧
      (∀ {B p maxErr : ℕ} [Fact (Nat.Prime p)] (F : FactoredGridPoly B p) (x r : Fin B → ZMod p)
          (O : (Fin B → ZMod p) → ZMod p) (Q : Polynomial (ZMod p)),
        Q.natDegree ≤ F.deg → 2 * maxErr + F.deg < p →
        (Finset.univ.filter fun t : ZMod p =>
          F.eval (fun i => x i + t * r i) ≠ O (fun i => x i + t * r i)).card ≤ maxErr →
        (Finset.univ.filter fun t : ZMod p => Q.eval t ≠ O (fun i => x i + t * r i)).card ≤ maxErr →
        Q.eval 0 = F.eval x) ∧
      (∀ {b : ℕ} (G : PNP.GraphOrderingPrincipleCore.SimpleGraphSpec b),
        2 * (PNP.HomomorphismBasisMobiusCore.subCount PNP.HomomorphismBasisMobiusCore.graphP4 G : ℤ) =
          (PNP.HomomorphismBasisMobiusCore.homCount PNP.HomomorphismBasisMobiusCore.graphP4 G : ℤ) -
          (PNP.HomomorphismBasisMobiusCore.homCount PNP.HomomorphismBasisMobiusCore.graphK3 G : ℤ) -
          2 * (PNP.HomomorphismBasisMobiusCore.homCount PNP.HomomorphismBasisMobiusCore.graphP3 G : ℤ) +
          (PNP.HomomorphismBasisMobiusCore.homCount PNP.HomomorphismBasisMobiusCore.graphK2 G : ℤ)) ∧
      (∀ (k d n : ℕ) (_hd : 1 ≤ d) (φ : PNP.IPZSparsificationCore.CNF n),
        PNP.IPZSparsificationCore.IsKCNF k φ →
        ∃ L : List (Σ N : ℕ, PNP.IPZSparsificationCore.CNF N), L.length ^ d ≤ 2 ^ n ∧
          (∀ y ∈ L, PNP.IPZSparsificationCore.IsKCNF 3 y.2 ∧
            y.1 ≤ ((PNP.IPZSparsificationLemmaBounds.ipzClauseConst k d + 1) * k + 2) * (n + 1)) ∧
          (PNP.IPZSparsificationCore.Satisfiable φ ↔ ∃ y ∈ L, PNP.IPZSparsificationCore.Satisfiable y.2)) ∧
      (∀ {n : ℕ} (A : PNP.Val79CountingReductionCore.Matrix01 n),
        PNP.Val79CountingReductionCore.perm01 A =
          PNP.Val79CountingReductionCore.countPerfMatch
            (PNP.Val79CountingReductionCore.matrix01ToBipSimpleGraph A)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  refine ⟨⟨fun f g S => PNP.BHKK07CDLMNOPSW16SubsetSETHCore.rankedFastSubsetConv_eq_subsetConv f g S,
      fun n v hv => PNP.BHKK07CDLMNOPSW16SubsetSETHCore.yatesMobius_yatesZeta n v hv,
      fun f g S => PNP.BHKK07CDLMNOPSW16SubsetSETHCore.bhkk_minSum_tight_base_correct f g S,
      fun C => ⟨PNP.BHKK07CDLMNOPSW16SubsetSETHCore.seth_implies_sharpSETH C,
        PNP.BHKK07CDLMNOPSW16SubsetSETHCore.paritySETH_implies_sharpSETH C⟩⟩,
    ⟨fun n m G x y hxy => PNP.DHMTW14SharpETHSparsificationTutteCore.tuttePoly_hyperbola G hxy,
      fun n m G => PNP.DHMTW14SharpETHSparsificationTutteCore.tuttePoly_threeColoring G,
      fun n m k G hk x y hx => PNP.DHMTW14SharpETHSparsificationTutteCore.tutte_kStretch G hk hx,
      fun M heth hsp h2 his hp =>
        ⟨PNP.DHMTW14SharpETHSparsificationTutteCore.not_countSubExp_indSet_of_sharpETH M heth hsp h2 his,
         PNP.DHMTW14SharpETHSparsificationTutteCore.not_countSubExp_signedPerm3_of_sharpETH M heth hsp h2 hp⟩⟩,
    ⟨fun M => PNP.Williams16MASETHBatchEvalAndUPITCore.williams16_refutes_MASETH_and_AMSETH M,
      fun M q hq hu => PNP.Williams16MASETHBatchEvalAndUPITCore.upit_subquad_ntime_refutes_nseth M hq hu,
      fun n p hp => (PNP.WilliamsPolynomialMethod.andAll_unique_degree_n n p hp).1⟩,
    ⟨fun μ => bernoulliGridWeight_sum_eq_one μ,
      fun F x r O Q hd hg hf hq => wcToACFG_curve_oracle_recovers F x r O Q hd hg hf hq,
      fun G => PNP.SharpW1MotifDichotomyCore.sub_P4_mobius_exact G,
      fun k d n hd φ hφ => PNP.SparsificationAndFineGrainedETHAtlas.sparsify_then_split k d hd φ hφ,
      fun A => PNP.Val79CountingReductionCore.perm01_eq_countPerfMatch A,
      fun F hF P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hF P⟩⟩

/-! ## Section 5: Grand Fine-Grained Counting & Four-Barrier Capstone (`Consistent Peano`) -/

/-- **Final Grand Capstone (`dlvw20_fine_grained_counting_grand_atlas`):**
the single theorem in the fine-grained counting stack taking `[Entailment.Consistent Peano]`,
uniting the unconditional four-pillar `BHKK`/`DHMTW`/`Williams`/`DLVW` atlas with
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem dlvw20_fine_grained_counting_grand_atlas [Entailment.Consistent Peano] :
    ((∀ {n : ℕ} (f g : Finset (Fin n) → ℤ) (S : Finset (Fin n)),
        PNP.BHKK07CDLMNOPSW16SubsetSETHCore.rankedFastSubsetConv f g S =
          PNP.BHKK07CDLMNOPSW16SubsetSETHCore.subsetConv f g S) ∧
      (∀ (n m k : ℕ) (G : PNP.DHMTW14SharpETHSparsificationTutteCore.MultiGraph n m)
          (_hk : 1 ≤ k) {x y : ℚ},
        PNP.DHMTW14SharpETHSparsificationTutteCore.stretchFactor k x ≠ 0 →
        PNP.DHMTW14SharpETHSparsificationTutteCore.tuttePoly
          (PNP.DHMTW14SharpETHSparsificationTutteCore.stretchGraph G k) x y =
          PNP.DHMTW14SharpETHSparsificationTutteCore.stretchFactor k x ^
            (m - PNP.DHMTW14SharpETHSparsificationTutteCore.graphRank G Finset.univ) *
          PNP.DHMTW14SharpETHSparsificationTutteCore.tuttePoly G (x ^ k)
            ((y + PNP.DHMTW14SharpETHSparsificationTutteCore.stretchFactor k x - 1) /
              PNP.DHMTW14SharpETHSparsificationTutteCore.stretchFactor k x)) ∧
      (∀ M : PNP.Williams16MASETHBatchEvalAndUPITCore.MAModel,
        ¬ PNP.Williams16MASETHBatchEvalAndUPITCore.MASETH M ∧
        ¬ PNP.Williams16MASETHBatchEvalAndUPITCore.AMSETH M) ∧
      (∀ {d : ℕ} (μ : ℚ), (∑ x : Fin d → Bool, bernoulliGridWeight μ x) = 1)) ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : PNP.GrandBarrierSynthesis.Word,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  have h4 := four_pillar_fine_grained_unconditional
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨h4.1.1, h4.2.1.2.2.1, fun M => ⟨(h4.2.2.1.1 M).2.1, (h4.2.2.1.1 M).2.2⟩, h4.2.2.2.1⟩,
    ⟨hbar.1.1, hbar.2.1.1⟩⟩

end PNP.DLVW20FactoredAverageCountingAtlas