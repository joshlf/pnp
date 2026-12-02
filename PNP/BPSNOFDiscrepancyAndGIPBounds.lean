/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MultipartyNOFAndLSProtocolCore

/-!
# Babai–Nisan–Szegedy Multiparty NOF Discrepancy, `GIP_{n,k}`, and `DISJ_{k,N}` Lower Bounds

This module formalizes the finite combinatorial multiparty number-on-the-forehead (NOF)
discrepancy method of Babai, Nisan, and Szegedy (1992) and Chung and Tetali (1993), together
with exact unconditional `k`-party NOF communication lower bounds for both the Generalized Inner
Product (`GIP_{n,k}`) and `k`-party Set Disjointness (`DISJ_{k,N}`):

1. **Exact Finite NOF Discrepancy & Generalized Discrepancy Lower Bounds (`Section 1`):**
   - Defines sign encoding `sgn`, integer cylinder correlation `cylCorr`, rational weighted
     cylinder correlation `cylCorrQ`, and cylinder-discrepancy bounds `HasCylDiscBound`.
   - Proves the exact and error-tolerant NOF discrepancy lower bounds
     (`nof_approx_comm_lb_of_discrepancy`, `nof_comm_lb_of_discrepancy`) and the weighted
     generalized discrepancy lower bound (`nof_generalized_disc_lb`).

2. **Iterated Cauchy–Schwarz & BNS Box-Norm Bound (`Section 2`):**
   - Proves elementary integer Cauchy–Schwarz (`sq_sum_int_le_card_mul_sum_sq`) and iterated
     `2^m`-power Jensen (`nat_sum_pow_two_pow_le`) purely over `Nat`/`Int`.
   - Defines the recursive `m`-step BNS half-cube sum `bnsHalfCubeSum`, establishes its exact
     closed-form cube identity (`bnsHalfCubeSum_eq_cube`), proves coordinate-permutation
     invariance (`cylCorr_reindex`), and proves the general `k`-party Babai–Nisan–Szegedy
     box-norm bound (`bns_box_norm_bound` and `bns_box_norm_bound_at_zero`).

3. **Unconditional `GIP_{n,k}` Discrepancy & Communication Lower Bounds (`Section 3`):**
   - Evaluates `bnsHalfCubeSum` on `gip (m + 1) n` exactly as `(2^m · (2^m - 1))^n · 2^n`
     (`bnsHalfCubeSum_gip_eq`).
   - Proves the exact integer BNS discrepancy bound (`gip_bns_discrepancy_bound`) and deduces:
     - `k = 2` (Lindsey's Lemma / `IP_n`): `n ≤ 2 * π.cost` (`ip_nof_comm_lb`);
     - `k = 3` (`GIP_{n,3}`): `n ≤ 12 * π.cost + 2` (`gip3_nof_comm_lb`);
     - General `k = m + 1 ≥ 2`: `n < 4 ^ m * (π.cost + 1)` (`gip_nof_comm_lb`).

4. **Explicit Dual Polynomial & Unconditional `k`-Party `DISJ_{k,N}` Lower Bound (`Section 4`):**
   - Constructs explicit binomial dual weights `orDualW d` supported on `{0, 1^2, ..., d^2}`
     with `∑ |orDualW d j| = 2^{2d}`, `orDualW d 0 = C(2d, d)`, and exact orthogonality to all
     polynomials of degree `< d` via `2d`-th finite differences (`finDiff_pow_eq_zero`).
   - Lifts `orDualFn d` through the `k`-party indexing gadget `indEval` and applies
     `bns_box_norm_bound_at_zero` to every Walsh character `χ_S ∘ indEval` (`|S| ≥ d`), proving
     unconditional `d ≤ π.cost` for `OR_{d^2} ∘ indEval` (`indGadget_or_nof_comm_lb`) and
     embedding into `k`-party Set Disjointness (`disj_nof_comm_lb`, `disj3_nof_comm_lb`:
     `d ≤ π.cost` for 3-party `DISJ_{3, 262144 · d^{18}}`, i.e., `Ω(N^{1/18})`).

## References

- László Babai, Noam Nisan, and Márió Szegedy, *Multiparty protocols, pseudorandom generators
  for logspace, and time-space trade-offs*, J. Comput. System Sci. 45(2):204–232, 1992.
- Fan R. K. Chung and Prasad Tetali, *Communication complexity and quasi randomness*,
  SIAM J. Discrete Math. 6(1):110–123, 1993.
- Arkadev Chattopadhyay and Anil Ada, *Multiparty communication complexity of disjointness*,
  ECCC TR08-002, 2008; Troy Lee and Adi Shraibman, *Disjointness is hard in the multiparty
  number-on-the-forehead model*, FOCS 2008; Alexander A. Sherstov, *The multiparty
  communication complexity of set disjointness*, STOC 2012 / SIAM J. Comput. 2014.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BPSNOFDiscrepancyAndGIPBounds

open scoped BigOperators
open PNP.DegreeKThresholdAndCCProofCore
open PNP.MultipartyNOFAndLSProtocolCore

/-! ## Section 1: Signs, Cylinder Correlations, and Fundamental Discrepancy Lower Bounds -/

/-- Exact `{±1}` sign encoding of a Boolean: `false ↦ +1`, `true ↦ -1`. -/
def sgn (b : Bool) : Int :=
  if b then -1 else 1

/-- `sgn` turns Boolean XOR into integer multiplication. -/
@[simp] theorem sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> rfl

/-- Squaring `sgn b` always equals `1`. -/
@[simp] theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> rfl

/-- The absolute value of `sgn b` is always `1`. -/
@[simp] theorem sgn_natAbs (b : Bool) : (sgn b).natAbs = 1 := by
  cases b <;> rfl

/-- The rational absolute value of `(sgn b : ℚ)` is `1`. -/
@[simp] theorem abs_sgn_rat (b : Bool) : |(sgn b : ℚ)| = 1 := by
  cases b <;> simp [sgn]

/-- Unnormalized integer cylinder correlation of `f` on cylinder intersection `C`. -/
def cylCorr {k : Nat} {X : Fin k → Type} [∀ j, Fintype (X j)]
    (f : NOFDomain k X → Bool) (C : CylPred k X) : Int :=
  ∑ x : NOFDomain k X, if cylInterEval C x = true then sgn (f x) else 0

/-- Unnormalized rational weighted cylinder correlation of `ψ` on cylinder intersection `C`. -/
def cylCorrQ {k : Nat} {X : Fin k → Type} [∀ j, Fintype (X j)]
    (ψ : NOFDomain k X → ℚ) (C : CylPred k X) : ℚ :=
  ∑ x : NOFDomain k X, if cylInterEval C x = true then ψ x else 0

/-- Every `k`-party cylinder intersection has correlation magnitude at most `D` with `f`. -/
def HasCylDiscBound {k : Nat} {X : Fin k → Type} [∀ j, Fintype (X j)]
    (f : NOFDomain k X → Bool) (D : Nat) : Prop :=
  ∀ C : CylPred k X, (cylCorr f C).natAbs ≤ D

/-- Triangle inequality for `Int.natAbs` over finite sums. -/
theorem natAbs_sum_le {α : Type} (s : Finset α) (g : α → Int) :
    (∑ a ∈ s, g a).natAbs ≤ ∑ a ∈ s, (g a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

/-- **Error-Tolerant NOF Discrepancy Lower Bound (`nof_approx_comm_lb_of_discrepancy`):**
For any `k`-party NOF protocol `π` and any function `f` with cylinder discrepancy bound `D`,
the total correlation `|∑ x, sgn (π.eval x) * sgn (f x)|` is at most `2 ^ π.cost * D`. -/
theorem nof_approx_comm_lb_of_discrepancy {k : Nat} {X : Fin k → Type} [∀ j, Fintype (X j)]
    {f : NOFDomain k X → Bool} {D : Nat} (hdisc : HasCylDiscBound f D)
    (π : NOFProtocol k X Bool) :
    (∑ x : NOFDomain k X, sgn (π.eval x) * sgn (f x)).natAbs ≤ 2 ^ π.cost * D := by
  rw [nofProtocol_partition_sum π (fun x a => sgn a * sgn (f x))]
  have htri := natAbs_sum_le (Finset.univ : Finset (Fin (nofLeaves π).length))
    (fun idx => ∑ x : NOFDomain k X,
      if cylInterEval ((nofLeaves π).get idx).1 x = true
      then sgn ((nofLeaves π).get idx).2 * sgn (f x) else 0)
  have hterm : ∀ idx : Fin (nofLeaves π).length,
      (∑ x : NOFDomain k X,
        if cylInterEval ((nofLeaves π).get idx).1 x = true
        then sgn ((nofLeaves π).get idx).2 * sgn (f x) else 0).natAbs ≤ D := by
    intro idx
    have hfac : (∑ x : NOFDomain k X,
        if cylInterEval ((nofLeaves π).get idx).1 x = true
        then sgn ((nofLeaves π).get idx).2 * sgn (f x) else 0) =
        sgn ((nofLeaves π).get idx).2 * cylCorr f ((nofLeaves π).get idx).1 := by
      rw [cylCorr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    rw [hfac, Int.natAbs_mul, sgn_natAbs, Nat.one_mul]
    exact hdisc ((nofLeaves π).get idx).1
  have hsum_le : (∑ idx : Fin (nofLeaves π).length,
      (∑ x : NOFDomain k X,
        if cylInterEval ((nofLeaves π).get idx).1 x = true
        then sgn ((nofLeaves π).get idx).2 * sgn (f x) else 0).natAbs) ≤
      (nofLeaves π).length * D := by
    calc
      _ ≤ ∑ _idx : Fin (nofLeaves π).length, D := Finset.sum_le_sum (fun idx _ => hterm idx)
      _ = (nofLeaves π).length * D := by simp
  exact Nat.le_trans htri (Nat.le_trans hsum_le
    (Nat.mul_le_mul_right D (nofLeaves_length_le_two_pow_cost π)))

/-- **Fundamental Exact NOF Discrepancy Lower Bound (`nof_comm_lb_of_discrepancy`):**
Any `k`-party NOF protocol `π` computing `f` with cylinder discrepancy bound `D` satisfies
`Fintype.card (NOFDomain k X) ≤ 2 ^ π.cost * D`. -/
theorem nof_comm_lb_of_discrepancy {k : Nat} {X : Fin k → Type} [∀ j, Fintype (X j)]
    {f : NOFDomain k X → Bool} {D : Nat} (hdisc : HasCylDiscBound f D)
    (π : NOFProtocol k X Bool) (hcomp : ∀ x, π.eval x = f x) :
    Fintype.card (NOFDomain k X) ≤ 2 ^ π.cost * D := by
  have h := nof_approx_comm_lb_of_discrepancy hdisc π
  have heq : (∑ x : NOFDomain k X, sgn (π.eval x) * sgn (f x)) =
      (Fintype.card (NOFDomain k X) : Int) := by
    have : ∀ x : NOFDomain k X, sgn (π.eval x) * sgn (f x) = 1 := fun x => by
      rw [hcomp x, sgn_mul_self]
    simp [this]
  rw [heq, Int.natAbs_natCast] at h
  exact h

/-- **Weighted Generalized NOF Discrepancy Lower Bound (`nof_generalized_disc_lb`):**
For any rational signed measure `ψ` whose cylinder correlations satisfy `|cylCorrQ ψ C| ≤ M`
(with `0 ≤ M`), every `k`-party NOF protocol `π` computing `f` satisfies
`|∑ x, ψ x * (sgn (f x) : ℚ)| ≤ (2 ^ π.cost : ℚ) * M`. -/
theorem nof_generalized_disc_lb {k : Nat} {X : Fin k → Type} [∀ j, Fintype (X j)]
    {f : NOFDomain k X → Bool} (ψ : NOFDomain k X → ℚ) {M : ℚ} (hM : 0 ≤ M)
    (hdisc : ∀ C : CylPred k X, |cylCorrQ ψ C| ≤ M)
    (π : NOFProtocol k X Bool) (hcomp : ∀ x, π.eval x = f x) :
    |∑ x : NOFDomain k X, ψ x * (sgn (f x) : ℚ)| ≤ (2 ^ π.cost : ℚ) * M := by
  have heq : (∑ x : NOFDomain k X, ψ x * (sgn (f x) : ℚ)) =
      ∑ x : NOFDomain k X, ψ x * (sgn (π.eval x) : ℚ) :=
    Finset.sum_congr rfl fun x _ => by rw [hcomp x]
  rw [heq, nofProtocol_partition_sum π (fun x a => ψ x * (sgn a : ℚ))]
  calc
    |∑ idx : Fin (nofLeaves π).length,
        ∑ x : NOFDomain k X,
          if cylInterEval ((nofLeaves π).get idx).1 x = true
          then ψ x * (sgn ((nofLeaves π).get idx).2 : ℚ) else 0|
      ≤ ∑ idx : Fin (nofLeaves π).length,
          |∑ x : NOFDomain k X,
            if cylInterEval ((nofLeaves π).get idx).1 x = true
            then ψ x * (sgn ((nofLeaves π).get idx).2 : ℚ) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _idx : Fin (nofLeaves π).length, M := by
        refine Finset.sum_le_sum fun idx _ => ?_
        have hfac : (∑ x : NOFDomain k X,
            if cylInterEval ((nofLeaves π).get idx).1 x = true
            then ψ x * (sgn ((nofLeaves π).get idx).2 : ℚ) else 0) =
            cylCorrQ ψ ((nofLeaves π).get idx).1 * (sgn ((nofLeaves π).get idx).2 : ℚ) := by
          rw [cylCorrQ, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs <;> simp
        rw [hfac, abs_mul, abs_sgn_rat, mul_one]
        exact hdisc ((nofLeaves π).get idx).1
    _ = ((nofLeaves π).length : ℚ) * M := by simp
    _ ≤ (2 ^ π.cost : ℚ) * M := by
        have hle : ((nofLeaves π).length : ℚ) ≤ (2 ^ π.cost : ℚ) := by
          exact_mod_cast nofLeaves_length_le_two_pow_cost π
        exact mul_le_mul_of_nonneg_right hle hM

/-! ## Section 2: Iterated Cauchy–Schwarz and the BNS Box-Norm Bound -/

/-- Elementary integer Cauchy–Schwarz inequality:
`(∑ a ∈ s, g a)^2 ≤ s.card * ∑ a ∈ s, (g a)^2`. -/
theorem sq_sum_int_le_card_mul_sum_sq {α : Type} (s : Finset α) (g : α → Int) :
    (∑ a ∈ s, g a) ^ 2 ≤ (s.card : Int) * ∑ a ∈ s, (g a) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : Int)) g
  simpa using h

/-- Elementary natural-number Cauchy–Schwarz inequality:
`(∑ a ∈ s, g a)^2 ≤ s.card * ∑ a ∈ s, (g a)^2`. -/
theorem sq_sum_nat_le_card_mul_sum_sq {α : Type} (s : Finset α) (g : α → Nat) :
    (∑ a ∈ s, g a) ^ 2 ≤ s.card * ∑ a ∈ s, (g a) ^ 2 := by
  have h := sq_sum_int_le_card_mul_sum_sq s (fun a => (g a : Int))
  exact_mod_cast h

/-- Iterated `2^m`-power Cauchy–Schwarz (Jensen) inequality over `Nat`:
`(∑ a ∈ s, g a)^(2^m) ≤ s.card^(2^m - 1) * ∑ a ∈ s, (g a)^(2^m)`. -/
theorem nat_sum_pow_two_pow_le {α : Type} (s : Finset α) (g : α → Nat) :
    ∀ m : Nat, (∑ a ∈ s, g a) ^ (2 ^ m) ≤ s.card ^ (2 ^ m - 1) * ∑ a ∈ s, (g a) ^ (2 ^ m)
  | 0 => by simp
  | m + 1 => by
      have ih := nat_sum_pow_two_pow_le s g m
      have hsq := sq_sum_nat_le_card_mul_sum_sq s (fun a => (g a) ^ (2 ^ m))
      have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [Nat.pow_succ]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hexp : 2 * (2 ^ m - 1) + 1 = 2 ^ (m + 1) - 1 := by
        rw [Nat.pow_succ]; omega
      calc
        (∑ a ∈ s, g a) ^ (2 ^ (m + 1))
          = ((∑ a ∈ s, g a) ^ (2 ^ m)) ^ 2 := by rw [hpow, Nat.pow_mul]
        _ ≤ (s.card ^ (2 ^ m - 1) * ∑ a ∈ s, (g a) ^ (2 ^ m)) ^ 2 := Nat.pow_le_pow_left ih 2
        _ = s.card ^ (2 * (2 ^ m - 1)) * (∑ a ∈ s, (g a) ^ (2 ^ m)) ^ 2 := by
              rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (2 ^ m - 1) 2]
        _ ≤ s.card ^ (2 * (2 ^ m - 1)) * (s.card * ∑ a ∈ s, ((g a) ^ (2 ^ m)) ^ 2) :=
              Nat.mul_le_mul_left _ hsq
        _ = s.card ^ (2 * (2 ^ m - 1) + 1) * ∑ a ∈ s, (g a) ^ (2 ^ (m + 1)) := by
              rw [← Nat.mul_assoc, ← Nat.pow_succ]
              congr 1
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Nat.pow_mul, ← hpow]
        _ = s.card ^ (2 ^ (m + 1) - 1) * ∑ a ∈ s, (g a) ^ (2 ^ (m + 1)) := by rw [hexp]

/-- Tail coordinate family obtained by dropping coordinate `0`. -/
abbrev tailFam {m : Nat} (X : Fin (m + 1) → Type) : Fin m → Type :=
  fun i => X i.succ

/-- Initial coordinate family obtained by dropping the last coordinate `Fin.last m`. -/
abbrev initFam {m : Nat} (X : Fin (m + 1) → Type) : Fin m → Type :=
  fun i => X i.castSucc

/-- Explicit equivalence splitting `NOFDomain (m + 1) X` into `X 0 × NOFDomain m (tailFam X)`. -/
def headTailEquiv {m : Nat} (X : Fin (m + 1) → Type) :
    NOFDomain (m + 1) X ≃ X 0 × NOFDomain m (tailFam X) where
  toFun x := (x 0, fun i => x i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv x := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  right_inv p := by
    cases p
    rfl

/-- Explicit equivalence splitting `NOFDomain (m + 1) X` into
`NOFDomain m (initFam X) × X (Fin.last m)`. -/
def initLastEquiv {m : Nat} (X : Fin (m + 1) → Type) :
    NOFDomain (m + 1) X ≃ NOFDomain m (initFam X) × X (Fin.last m) where
  toFun x := (fun i => x i.castSucc, x (Fin.last m))
  invFun p := Fin.lastCases p.2 p.1
  left_inv x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv p := by
    rcases p with ⟨u, z⟩
    exact Prod.ext (funext fun i => Fin.lastCases_castSucc i) Fin.lastCases_last

/-- Product of cardinalities of the first `m` coordinate spaces `X 0, ..., X (m - 1)`. -/
def prefixCard (m : Nat) (X : Fin (m + 1) → Type) [∀ j, Fintype (X j)] : Nat :=
  ∏ i : Fin m, Fintype.card (X i.castSucc)

/-- Cardinality of the last coordinate space `X (Fin.last m)`. -/
def lastCard (m : Nat) (X : Fin (m + 1) → Type) [∀ j, Fintype (X j)] : Nat :=
  Fintype.card (X (Fin.last m))

/-- Splitting `Fintype.card (NOFDomain (m + 2) X)` into head times tail. -/
theorem card_nofDomain_succ {m : Nat} (X : Fin (m + 2) → Type) [∀ j, Fintype (X j)] :
    Fintype.card (NOFDomain (m + 2) X) =
      Fintype.card (X 0) * Fintype.card (NOFDomain (m + 1) (tailFam X)) := by
  rw [Fintype.card_congr (headTailEquiv X), Fintype.card_prod]

/-- Splitting `prefixCard (m + 1) X` into `|X 0| * prefixCard m (tailFam X)`. -/
theorem prefixCard_succ {m : Nat} (X : Fin (m + 2) → Type) [∀ j, Fintype (X j)] :
    prefixCard (m + 1) X = Fintype.card (X 0) * prefixCard m (tailFam X) := by
  simp only [prefixCard, Fin.prod_univ_succ]
  rfl

/-- `lastCard (m + 1) X` equals `lastCard m (tailFam X)`. -/
theorem lastCard_succ {m : Nat} (X : Fin (m + 2) → Type) [∀ j, Fintype (X j)] :
    lastCard (m + 1) X = lastCard m (tailFam X) := rfl

/-- Recursive `m`-step BNS half-cube sum: peels off the first `m` coordinates by doubling them
and takes the absolute value of the inner sum over the last coordinate `X (Fin.last m)`. -/
def bnsHalfCubeSum : (m : Nat) → (X : Fin (m + 1) → Type) → [∀ j, Fintype (X j)] →
    (NOFDomain (m + 1) X → Bool) → Nat
  | 0, X, _, f => (∑ x : NOFDomain 1 X, sgn (f x)).natAbs
  | m + 1, X, _, f =>
      ∑ a₀ : X 0, ∑ a₁ : X 0,
        bnsHalfCubeSum m (tailFam X)
          (fun y => xor (f (Fin.cases a₀ y)) (f (Fin.cases a₁ y)))

/-- Select coordinate `i` from `u₁` if `ε i = true`, else from `u₀`. -/
def cubeCorner {m : Nat} {Y : Fin m → Type} (u₀ u₁ : NOFDomain m Y) (ε : Fin m → Bool) :
    NOFDomain m Y :=
  fun i => if ε i then u₁ i else u₀ i

private theorem eqRec_heq' {α : Type} {P : α → Type} {a b : α} (h : a = b) (v : P a) :
    (h ▸ v : P b) ≍ v := by
  subst h; rfl

private theorem fun_apply_heq {α : Type} {P : α → Type} (f : ∀ a, P a) {a b : α} (h : a = b) :
    f a ≍ f b := by
  subst h; rfl

/-- **Closed-Form Cube Identity (`bnsHalfCubeSum_eq_cube`):**
`bnsHalfCubeSum m X f` equals the sum over all pairs `u₀, u₁` in the first `m` coordinates of
the absolute value of the inner sum over `z : X (Fin.last m)` of the `2^m`-corner sign product. -/
theorem bnsHalfCubeSum_eq_cube :
    ∀ (m : Nat) (X : Fin (m + 1) → Type) [∀ j, Fintype (X j)] (f : NOFDomain (m + 1) X → Bool),
      bnsHalfCubeSum m X f =
        ∑ u₀ : NOFDomain m (initFam X), ∑ u₁ : NOFDomain m (initFam X),
          (∑ z : X (Fin.last m),
            ∏ ε : Fin m → Bool,
              sgn (f (Fin.lastCases z (cubeCorner u₀ u₁ ε)))).natAbs
  | 0, X, _, f => by
      let uEmpty : NOFDomain 0 (initFam X) := fun i => i.elim0
      have heq0 : (∑ u₀ : NOFDomain 0 (initFam X), ∑ u₁ : NOFDomain 0 (initFam X),
          (∑ z : X (Fin.last 0),
            ∏ ε : Fin 0 → Bool, sgn (f (Fin.lastCases z (cubeCorner u₀ u₁ ε)))).natAbs) =
          (∑ z : X (Fin.last 0), sgn (f (Fin.lastCases z uEmpty))).natAbs := by
        rw [Fintype.sum_unique, Fintype.sum_unique]
        congr 1
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Fintype.prod_unique]
        congr 1
      rw [bnsHalfCubeSum, heq0]
      congr 1
      let e : NOFDomain 1 X ≃ X (Fin.last 0) :=
        { toFun := fun x => x (Fin.last 0)
          invFun := fun z => Fin.lastCases z uEmpty
          left_inv := fun x => funext fun i =>
            Fin.lastCases (by exact Fin.lastCases_last) (fun j => j.elim0) i
          right_inv := fun z => Fin.lastCases_last }
      exact Fintype.sum_equiv e _ _ (fun x => by
        congr 1
        congr 1
        funext i
        refine Fin.lastCases ?_ (fun j => j.elim0) i
        exact Fin.lastCases_last.symm)
  | m + 1, X, _, f => by
      simp only [bnsHalfCubeSum]
      have hih : ∀ a₀ a₁ : X 0,
          bnsHalfCubeSum m (tailFam X) (fun y => xor (f (Fin.cases a₀ y)) (f (Fin.cases a₁ y))) =
          ∑ v₀ : NOFDomain m (initFam (tailFam X)), ∑ v₁ : NOFDomain m (initFam (tailFam X)),
            (∑ z : X (Fin.last (m + 1)),
              ∏ ε' : Fin m → Bool,
                sgn (f (Fin.cases a₀ (Fin.lastCases z (cubeCorner v₀ v₁ ε')))) *
                sgn (f (Fin.cases a₁ (Fin.lastCases z (cubeCorner v₀ v₁ ε'))))).natAbs := by
        intro a₀ a₁
        rw [bnsHalfCubeSum_eq_cube m (tailFam X)]
        refine Finset.sum_congr rfl fun v₀ _ => Finset.sum_congr rfl fun v₁ _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun z _ => Finset.prod_congr rfl fun ε' _ => sgn_xor _ _
      simp_rw [hih]
      have hsum_u : ∀ (G : NOFDomain (m + 1) (initFam X) → NOFDomain (m + 1) (initFam X) → Nat),
          (∑ u₀ : NOFDomain (m + 1) (initFam X), ∑ u₁ : NOFDomain (m + 1) (initFam X), G u₀ u₁) =
          ∑ a₀ : X 0, ∑ a₁ : X 0,
            ∑ v₀ : NOFDomain m (initFam (tailFam X)), ∑ v₁ : NOFDomain m (initFam (tailFam X)),
              G (Fin.cases a₀ v₀) (Fin.cases a₁ v₁) := by
        intro G
        rw [Fintype.sum_equiv (headTailEquiv (initFam X)) _
          (fun p => ∑ u₁, G (Fin.cases p.1 p.2) u₁)
          (fun u₀ => by
            have hu : (Fin.cases (u₀ 0) (fun i => u₀ i.succ) : NOFDomain (m + 1) (initFam X)) =
                u₀ := (headTailEquiv (initFam X)).left_inv u₀
            change (∑ u₁, G u₀ u₁) = ∑ u₁, G (Fin.cases (u₀ 0) (fun i => u₀ i.succ)) u₁
            rw [hu])]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a₀ _ => ?_
        have hinner : ∀ v₀ : NOFDomain m (initFam (tailFam X)),
            (∑ u₁ : NOFDomain (m + 1) (initFam X), G (Fin.cases a₀ v₀) u₁) =
            ∑ a₁ : X 0, ∑ v₁ : NOFDomain m (initFam (tailFam X)),
              G (Fin.cases a₀ v₀) (Fin.cases a₁ v₁) := by
          intro v₀
          rw [Fintype.sum_equiv (headTailEquiv (initFam X)) _
            (fun q => G (Fin.cases a₀ v₀) (Fin.cases q.1 q.2))
            (fun u₁ => by
              have hu : (Fin.cases (u₁ 0) (fun i => u₁ i.succ) : NOFDomain (m + 1) (initFam X)) =
                  u₁ := (headTailEquiv (initFam X)).left_inv u₁
              change G _ u₁ = G _ (Fin.cases (u₁ 0) (fun i => u₁ i.succ))
              rw [hu])]
          exact Fintype.sum_prod_type _
        simp_rw [hinner]
        exact Finset.sum_comm
      rw [hsum_u]
      refine Finset.sum_congr rfl fun a₀ _ => Finset.sum_congr rfl fun a₁ _ =>
        Finset.sum_congr rfl fun v₀ _ => Finset.sum_congr rfl fun v₁ _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      let eB : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) := headTailEquiv (fun _ => Bool)
      rw [Fintype.prod_equiv eB _
        (fun p => sgn (f (Fin.lastCases z (cubeCorner (Fin.cases a₀ v₀) (Fin.cases a₁ v₁)
          (Fin.cases p.1 p.2)))))
        (fun ε => by
          have hε : (Fin.cases (ε 0) (fun i => ε i.succ) : Fin (m + 1) → Bool) = ε :=
            (headTailEquiv (fun _ => Bool)).left_inv ε
          change sgn (f (Fin.lastCases z (cubeCorner _ _ ε))) =
            sgn (f (Fin.lastCases z (cubeCorner _ _ (Fin.cases (ε 0) (fun i => ε i.succ)))))
          rw [hε])]
      rw [Fintype.prod_prod_type, Fintype.prod_bool, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ε' _ => ?_
      have hF : (Fin.cases a₀ (Fin.lastCases z (cubeCorner v₀ v₁ ε')) : NOFDomain (m + 2) X) =
          (Fin.lastCases z (cubeCorner (Fin.cases a₀ v₀) (Fin.cases a₁ v₁)
            (Fin.cases false ε')) : NOFDomain (m + 2) X) := by
        let gF : NOFDomain (m + 2) X := Fin.lastCases z
          (cubeCorner (Fin.cases a₀ v₀) (Fin.cases a₁ v₁) (Fin.cases false ε'))
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [Fin.cases_zero]
          refine eq_of_heq ((fun_apply_heq gF Fin.castSucc_zero.symm).trans ?_).symm
          dsimp only [gF]
          rw [Fin.lastCases_castSucc]
          simp only [cubeCorner, Fin.cases_zero, Bool.false_eq_true, ↓reduceIte]
          exact heq_of_eq Fin.cases_zero
        · rw [Fin.cases_succ]
          refine Fin.lastCases ?_ (fun r => ?_) j
          · rw [Fin.lastCases_last]
            refine eq_of_heq ((fun_apply_heq gF (Fin.succ_last m)).trans ?_).symm
            dsimp only [gF]
            rw [Fin.lastCases_last]
          · rw [Fin.lastCases_castSucc]
            refine eq_of_heq ((fun_apply_heq gF (Fin.castSucc_succ r).symm).trans ?_).symm
            dsimp only [gF]
            rw [Fin.lastCases_castSucc]
            simp only [cubeCorner, Fin.cases_succ]
            by_cases hε : ε' r = true
            · simp only [hε, ↓reduceIte]
              exact heq_of_eq (Fin.cases_succ r)
            · simp only [hε, ↓reduceIte]
              exact heq_of_eq (Fin.cases_succ r)
      have hT : (Fin.cases a₁ (Fin.lastCases z (cubeCorner v₀ v₁ ε')) : NOFDomain (m + 2) X) =
          (Fin.lastCases z (cubeCorner (Fin.cases a₀ v₀) (Fin.cases a₁ v₁)
            (Fin.cases true ε')) : NOFDomain (m + 2) X) := by
        let gT : NOFDomain (m + 2) X := Fin.lastCases z
          (cubeCorner (Fin.cases a₀ v₀) (Fin.cases a₁ v₁) (Fin.cases true ε'))
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [Fin.cases_zero]
          refine eq_of_heq ((fun_apply_heq gT Fin.castSucc_zero.symm).trans ?_).symm
          dsimp only [gT]
          rw [Fin.lastCases_castSucc]
          simp only [cubeCorner, Fin.cases_zero, ↓reduceIte]
          exact heq_of_eq Fin.cases_zero
        · rw [Fin.cases_succ]
          refine Fin.lastCases ?_ (fun r => ?_) j
          · rw [Fin.lastCases_last]
            refine eq_of_heq ((fun_apply_heq gT (Fin.succ_last m)).trans ?_).symm
            dsimp only [gT]
            rw [Fin.lastCases_last]
          · rw [Fin.lastCases_castSucc]
            refine eq_of_heq ((fun_apply_heq gT (Fin.castSucc_succ r).symm).trans ?_).symm
            dsimp only [gT]
            rw [Fin.lastCases_castSucc]
            simp only [cubeCorner, Fin.cases_succ]
            by_cases hε : ε' r = true
            · simp only [hε, ↓reduceIte]
              exact heq_of_eq (Fin.cases_succ r)
            · simp only [hε, ↓reduceIte]
              exact heq_of_eq (Fin.cases_succ r)
      rw [mul_comm]
      change sgn (f (Fin.cases a₁ _)) * sgn (f (Fin.cases a₀ _)) = _
      rw [hF, hT]

/-- Helper: restrict a `(m + 2)`-party cylinder intersection to the tail `(m + 1)` coordinates by
plugging `a₀` and `a₁` into coordinate `0` and intersecting the two resulting cylinders. -/
def restrictCylPair {m : Nat} {X : Fin (m + 2) → Type} (C : CylPred (m + 2) X)
    (a₀ a₁ : X 0) : CylPred (m + 1) (tailFam X) :=
  fun j w =>
    C j.succ (fun i hi =>
      Fin.cases (motive := fun t => t ≠ j.succ → X t)
        (fun _ => a₀) (fun r hr => w r (fun h => hr (congrArg Fin.succ h))) i hi) &&
    C j.succ (fun i hi =>
      Fin.cases (motive := fun t => t ≠ j.succ → X t)
        (fun _ => a₁) (fun r hr => w r (fun h => hr (congrArg Fin.succ h))) i hi)

/-- Evaluating `restrictCylPair C a₀ a₁` equals the conjunction of the tail cylinders at `a₀`
and `a₁`. -/
theorem cylInterEval_restrictCylPair {m : Nat} {X : Fin (m + 2) → Type}
    (C : CylPred (m + 2) X) (a₀ a₁ : X 0) (y : NOFDomain (m + 1) (tailFam X)) :
    cylInterEval (restrictCylPair C a₀ a₁) y =
      ((List.finRange (m + 1)).all (fun j => C j.succ (nofViewOf j.succ (Fin.cases a₀ y))) &&
       (List.finRange (m + 1)).all (fun j => C j.succ (nofViewOf j.succ (Fin.cases a₁ y)))) := by
  have hview : ∀ (a : X 0) (j : Fin (m + 1)),
      (fun i (hi : i ≠ j.succ) =>
        Fin.cases (motive := fun t => t ≠ j.succ → X t)
          (fun _ => a)
          (fun r hr => nofViewOf j y r (fun h => hr (congrArg Fin.succ h))) i hi) =
      nofViewOf j.succ (Fin.cases a y) := by
    intro a j
    funext i hi
    induction i using Fin.cases with
    | zero => simp [nofViewOf]
    | succ r => simp [nofViewOf]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, cylInterEval_eq_true_iff, List.all_eq_true, List.mem_finRange,
    forall_const, restrictCylPair, hview]
  exact ⟨fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩, fun ⟨h0, h1⟩ j => ⟨h0 j, h1 j⟩⟩

/-- Single-step Cauchy–Schwarz peeling off party `0` from `cylCorr`. -/
theorem cylCorr_peel_step {m : Nat} {X : Fin (m + 2) → Type} [∀ j, Fintype (X j)]
    (f : NOFDomain (m + 2) X → Bool) (C : CylPred (m + 2) X) :
    (cylCorr f C).natAbs ^ 2 ≤
      Fintype.card (NOFDomain (m + 1) (tailFam X)) *
        ∑ a₀ : X 0, ∑ a₁ : X 0,
          (cylCorr (fun y => xor (f (Fin.cases a₀ y)) (f (Fin.cases a₁ y)))
            (restrictCylPair C a₀ a₁)).natAbs := by
  let Y := NOFDomain (m + 1) (tailFam X)
  let tailC (a : X 0) (y : Y) : Bool :=
    (List.finRange (m + 1)).all (fun j => C j.succ (nofViewOf j.succ (Fin.cases a y)))
  let c0 (y : Y) : Bool :=
    C 0 (fun i hi => Fin.cases (motive := fun t => t ≠ 0 → X t)
      (fun h => absurd rfl h) (fun r _ => y r) i hi)
  have hsplit_cyl : ∀ (a : X 0) (y : Y),
      cylInterEval C (Fin.cases a y) = (c0 y && tailC a y) := by
    intro a y
    have hv0 : (fun i (hi : i ≠ 0) =>
        Fin.cases (motive := fun t => t ≠ 0 → X t) (fun h => absurd rfl h) (fun r _ => y r) i hi) =
        nofViewOf 0 (Fin.cases a y) := by
      funext i hi
      induction i using Fin.cases with
      | zero => exact absurd rfl hi
      | succ r => simp [nofViewOf]
    have hc0 : c0 y = C 0 (nofViewOf 0 (Fin.cases a y)) := congrArg (C 0) hv0
    apply Bool.eq_iff_iff.mpr
    simp only [cylInterEval_eq_true_iff, Bool.and_eq_true, tailC, List.all_eq_true,
      List.mem_finRange, forall_const, hc0]
    exact ⟨fun h => ⟨h 0, fun j => h j.succ⟩, fun ⟨h0, ht⟩ j => Fin.cases h0 ht j⟩
  let inner (y : Y) : Int :=
    ∑ a : X 0, if tailC a y = true then sgn (f (Fin.cases a y)) else 0
  have hcorr_eq : cylCorr f C = ∑ y : Y, if c0 y = true then inner y else 0 := by
    rw [cylCorr, Fintype.sum_equiv (headTailEquiv X) _
      (fun p => if cylInterEval C (Fin.cases p.1 p.2) = true
        then sgn (f (Fin.cases p.1 p.2)) else 0)
      (fun x => by
        have hx : (Fin.cases (x 0) (fun i => x i.succ) : NOFDomain (m + 2) X) = x :=
          (headTailEquiv X).left_inv x
        change (if cylInterEval C x = true then sgn (f x) else 0) =
          if cylInterEval C (Fin.cases (x 0) (fun i => x i.succ)) = true
          then sgn (f (Fin.cases (x 0) (fun i => x i.succ))) else 0
        rw [hx])]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hsplit_cyl, inner]
    cases hc : c0 y <;> simp [hc]
  have hcs := sq_sum_int_le_card_mul_sum_sq (Finset.univ : Finset Y)
    (fun y => if c0 y = true then inner y else 0)
  rw [← hcorr_eq] at hcs
  have hdrop : (∑ y : Y, (if c0 y = true then inner y else 0) ^ 2) ≤ ∑ y : Y, (inner y) ^ 2 := by
    refine Finset.sum_le_sum fun y _ => ?_
    split_ifs
    · exact le_rfl
    · simp [sq_nonneg]
  have hsq_exp : (∑ y : Y, (inner y) ^ 2) =
      ∑ a₀ : X 0, ∑ a₁ : X 0,
        cylCorr (fun y => xor (f (Fin.cases a₀ y)) (f (Fin.cases a₁ y)))
          (restrictCylPair C a₀ a₁) := by
    have h1 : ∀ y : Y, (inner y) ^ 2 =
        ∑ a₀ : X 0, ∑ a₁ : X 0,
          if cylInterEval (restrictCylPair C a₀ a₁) y = true
          then sgn (xor (f (Fin.cases a₀ y)) (f (Fin.cases a₁ y))) else 0 := by
      intro y
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₀ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [cylInterEval_restrictCylPair, sgn_xor]
      change (if tailC a₀ y = true then sgn (f (Fin.cases a₀ y)) else 0) *
        (if tailC a₁ y = true then sgn (f (Fin.cases a₁ y)) else 0) =
        if (tailC a₀ y && tailC a₁ y) = true then _ else 0
      cases tailC a₀ y <;> cases tailC a₁ y <;> simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₀ _ => ?_
    rw [Finset.sum_comm]
    rfl
  have hint_le : (cylCorr f C) ^ 2 ≤
      (Fintype.card Y : Int) *
        ∑ a₀ : X 0, ∑ a₁ : X 0,
          ((cylCorr (fun y => xor (f (Fin.cases a₀ y)) (f (Fin.cases a₁ y)))
            (restrictCylPair C a₀ a₁)).natAbs : Int) := by
    have hle1 : (cylCorr f C) ^ 2 ≤ (Fintype.card Y : Int) * ∑ y : Y, (inner y) ^ 2 :=
      le_trans hcs (Int.mul_le_mul_of_nonneg_left hdrop (Int.natCast_nonneg _))
    rw [hsq_exp] at hle1
    refine le_trans hle1 (Int.mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _))
    refine Finset.sum_le_sum fun a₀ _ => Finset.sum_le_sum fun a₁ _ => ?_
    exact Int.le_natAbs
  have hcast : ((cylCorr f C).natAbs ^ 2 : Int) = (cylCorr f C) ^ 2 := by
    rw [Int.natAbs_sq]
  rw [← hcast] at hint_le
  exact_mod_cast hint_le

/-- **Babai–Nisan–Szegedy (1992) Iterated Cauchy–Schwarz Box-Norm Bound (`bns_box_norm_bound`):**
For every `m : Nat` (`k = m + 1` parties), finite domain `X : Fin (m + 1) → Type`, Boolean
function `f`, and cylinder intersection `C`:
`(|cylCorr f C|)^{2^m} · (prefixCard m X)^2 · lastCard m X ≤ |Ω|^{2^m} · bnsHalfCubeSum m X f`. -/
theorem bns_box_norm_bound :
    ∀ (m : Nat) (X : Fin (m + 1) → Type) [∀ j, Fintype (X j)]
      (f : NOFDomain (m + 1) X → Bool) (C : CylPred (m + 1) X),
      (cylCorr f C).natAbs ^ (2 ^ m) * ((prefixCard m X) ^ 2 * lastCard m X) ≤
        (Fintype.card (NOFDomain (m + 1) X)) ^ (2 ^ m) * bnsHalfCubeSum m X f := by
  intro m
  induction m with
  | zero =>
      intro X _ f C
      let uEmpty : NOFDomain 0 (initFam X) := fun i => i.elim0
      have hcard : Fintype.card (NOFDomain 1 X) = lastCard 0 X := by
        rw [lastCard]
        let e : NOFDomain 1 X ≃ X (Fin.last 0) :=
          { toFun := fun x => x (Fin.last 0)
            invFun := fun z => Fin.lastCases z uEmpty
            left_inv := fun x => funext fun i =>
              Fin.lastCases (by exact Fin.lastCases_last) (fun j => j.elim0) i
            right_inv := fun z => Fin.lastCases_last }
        exact Fintype.card_congr e
      have hpref : prefixCard 0 X = 1 := by simp [prefixCard]
      have hdisc : (cylCorr f C).natAbs ≤ bnsHalfCubeSum 0 X f := by
        let w0 : NOFView 1 X 0 := fun i hi => absurd (Fin.eq_zero i) hi
        have hconst : ∀ x : NOFDomain 1 X, cylInterEval C x = C 0 w0 := by
          intro x
          apply Bool.eq_iff_iff.mpr
          simp only [cylInterEval_eq_true_iff]
          constructor
          · intro h
            have h0 := h 0
            convert h0 using 2
            funext i hi
            exact absurd (Fin.eq_zero i) hi
          · intro h j
            have hj : j = 0 := Fin.eq_zero j
            subst hj
            convert h using 2
            funext i hi
            exact absurd (Fin.eq_zero i) hi
        rw [cylCorr, bnsHalfCubeSum]
        cases hb : C 0 w0
        · have hzero : (∑ x : NOFDomain 1 X,
              if cylInterEval C x = true then sgn (f x) else 0) = 0 := by
            simp [hconst, hb]
          rw [hzero]; exact Nat.zero_le _
        · have hall : (∑ x : NOFDomain 1 X,
              if cylInterEval C x = true then sgn (f x) else 0) =
              ∑ x : NOFDomain 1 X, sgn (f x) := by
            simp [hconst, hb]
          rw [hall]
      rw [hpref, hcard]
      simp only [Nat.pow_zero, Nat.pow_one, one_pow, Nat.one_mul]
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ hdisc
  | succ m ih =>
      intro X _ f C
      let Y := NOFDomain (m + 1) (tailFam X)
      let S (p : X 0 × X 0) : Nat :=
        (cylCorr (fun y => xor (f (Fin.cases p.1 y)) (f (Fin.cases p.2 y)))
          (restrictCylPair C p.1 p.2)).natAbs
      have hpeel : (cylCorr f C).natAbs ^ 2 ≤ Fintype.card Y * ∑ p : X 0 × X 0, S p := by
        rw [Fintype.sum_prod_type]
        exact cylCorr_peel_step f C
      have hjensen := nat_sum_pow_two_pow_le (Finset.univ : Finset (X 0 × X 0)) S m
      have hcard_prod : (Finset.univ : Finset (X 0 × X 0)).card = Fintype.card (X 0) ^ 2 := by
        simp [sq]
      rw [hcard_prod] at hjensen
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hpow_succ : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      have hstep1 : (cylCorr f C).natAbs ^ (2 ^ (m + 1)) ≤
          Fintype.card Y ^ (2 ^ m) *
            ((Fintype.card (X 0) ^ 2) ^ (2 ^ m - 1) * ∑ p : X 0 × X 0, (S p) ^ (2 ^ m)) := by
        calc
          (cylCorr f C).natAbs ^ (2 ^ (m + 1))
            = ((cylCorr f C).natAbs ^ 2) ^ (2 ^ m) := by rw [hpow_succ, Nat.pow_mul]
          _ ≤ (Fintype.card Y * ∑ p : X 0 × X 0, S p) ^ (2 ^ m) :=
                Nat.pow_le_pow_left hpeel (2 ^ m)
          _ = Fintype.card Y ^ (2 ^ m) * (∑ p : X 0 × X 0, S p) ^ (2 ^ m) := Nat.mul_pow _ _ _
          _ ≤ _ := Nat.mul_le_mul_left _ hjensen
      have hih_sum : (∑ p : X 0 × X 0, (S p) ^ (2 ^ m)) *
            ((prefixCard m (tailFam X)) ^ 2 * lastCard m (tailFam X)) ≤
          Fintype.card Y ^ (2 ^ m) * bnsHalfCubeSum (m + 1) X f := by
        rw [Finset.sum_mul, Fintype.sum_prod_type, bnsHalfCubeSum, Finset.mul_sum]
        refine Finset.sum_le_sum fun a₀ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a₁ _ => ?_
        have hih_a := ih (tailFam X)
          (fun y => xor (f (Fin.cases a₀ y)) (f (Fin.cases a₁ y))) (restrictCylPair C a₀ a₁)
        dsimp only [S, Y]
        convert hih_a using 2
      have hcard_eq := card_nofDomain_succ X
      have hpref_eq := prefixCard_succ X
      have hlast_eq := lastCard_succ X
      have hx0_exp : (Fintype.card (X 0) ^ 2) ^ (2 ^ m - 1) * Fintype.card (X 0) ^ 2 =
          Fintype.card (X 0) ^ (2 ^ (m + 1)) := by
        have hadd : (2 ^ m - 1) + 1 = 2 ^ m := Nat.sub_add_cancel h1
        rw [← Nat.pow_succ, Nat.succ_eq_add_one, hadd, ← Nat.pow_mul, ← hpow_succ]
      have hy_exp : Fintype.card Y ^ (2 ^ m) * Fintype.card Y ^ (2 ^ m) =
          Fintype.card Y ^ (2 ^ (m + 1)) := by
        rw [← Nat.pow_add, ← Nat.two_mul, ← hpow_succ]
      rw [hpref_eq, hlast_eq, hcard_eq, Nat.mul_pow, Nat.mul_pow]
      calc
        (cylCorr f C).natAbs ^ (2 ^ (m + 1)) *
            (Fintype.card (X 0) ^ 2 * prefixCard m (tailFam X) ^ 2 * lastCard m (tailFam X))
          ≤ (Fintype.card Y ^ (2 ^ m) *
              ((Fintype.card (X 0) ^ 2) ^ (2 ^ m - 1) * ∑ p : X 0 × X 0, (S p) ^ (2 ^ m))) *
            (Fintype.card (X 0) ^ 2 * (prefixCard m (tailFam X) ^ 2 * lastCard m (tailFam X))) := by
              rw [Nat.mul_assoc (Fintype.card (X 0) ^ 2)]
              exact Nat.mul_le_mul_right _ hstep1
        _ = Fintype.card Y ^ (2 ^ m) *
            (((Fintype.card (X 0) ^ 2) ^ (2 ^ m - 1) * Fintype.card (X 0) ^ 2) *
              ((∑ p : X 0 × X 0, (S p) ^ (2 ^ m)) *
                (prefixCard m (tailFam X) ^ 2 * lastCard m (tailFam X)))) := by ring
        _ ≤ Fintype.card Y ^ (2 ^ m) *
            (Fintype.card (X 0) ^ (2 ^ (m + 1)) *
              (Fintype.card Y ^ (2 ^ m) * bnsHalfCubeSum (m + 1) X f)) := by
              rw [hx0_exp]
              exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hih_sum)
        _ = Fintype.card (X 0) ^ (2 ^ (m + 1)) *
            (Fintype.card Y ^ (2 ^ m) * Fintype.card Y ^ (2 ^ m)) *
            bnsHalfCubeSum (m + 1) X f := by ring
        _ = Fintype.card (X 0) ^ (2 ^ (m + 1)) * Fintype.card Y ^ (2 ^ (m + 1)) *
            bnsHalfCubeSum (m + 1) X f := by rw [hy_exp]

/-- Permuting party indices along `σ : Fin k ≃ Fin k` preserves `cylCorr`. -/
theorem cylCorr_reindex {k : Nat} {X : Fin k → Type} [∀ j, Fintype (X j)]
    (σ : Fin k ≃ Fin k) (f : NOFDomain k X → Bool) (C : CylPred k X) :
    ∃ C' : CylPred k (fun i => X (σ i)),
      cylCorr f C = cylCorr (fun y => f (fun j => σ.apply_symm_apply j ▸ y (σ.symm j))) C' := by
  let X' : Fin k → Type := fun i => X (σ i)
  let eDom : NOFDomain k X' ≃ NOFDomain k X :=
    { toFun := fun y j => σ.apply_symm_apply j ▸ y (σ.symm j)
      invFun := fun x i => x (σ i)
      left_inv := fun y => funext fun i =>
        eq_of_heq ((eqRec_heq' (P := X) (σ.apply_symm_apply (σ i)) (y (σ.symm (σ i)))).trans
          (fun_apply_heq y (σ.symm_apply_apply i)))
      right_inv := fun x => funext fun j =>
        eq_of_heq ((eqRec_heq' (P := X) (σ.apply_symm_apply j) (x (σ (σ.symm j)))).trans
          (fun_apply_heq x (σ.apply_symm_apply j))) }
  let C' : CylPred k X' := fun i w =>
    C (σ i) (fun j hj =>
      σ.apply_symm_apply j ▸ w (σ.symm j) (fun heq => hj (by rw [← heq, σ.apply_symm_apply])))
  refine ⟨C', ?_⟩
  rw [cylCorr, cylCorr]
  symm
  refine Fintype.sum_equiv eDom _ _ fun y => ?_
  have hcyl : cylInterEval C' y = cylInterEval C (eDom y) := by
    apply Bool.eq_iff_iff.mpr
    simp only [cylInterEval_eq_true_iff]
    constructor
    · intro h j
      have hi := h (σ.symm j)
      have hσ : σ (σ.symm j) = j := σ.apply_symm_apply j
      generalize_proofs hp at hi
      dsimp only [C'] at hi
      revert hi
      generalize hsym : σ.symm j = i
      have hj : σ i = j := by rw [← hsym, σ.apply_symm_apply]
      subst hj
      intro hi
      convert hi using 2
      funext r hr
      simp [eDom, nofViewOf]
    · intro h i
      have hj := h (σ i)
      convert hj using 2
      funext r hr
      simp [eDom, nofViewOf]
  rw [hcyl]
  rfl

/-- Cyclic permutation sending `Fin.last m` to `0` and `i.castSucc` to `i.succ`. -/
def cycleLastToZero (m : Nat) : Fin (m + 1) ≃ Fin (m + 1) where
  toFun := Fin.lastCases 0 Fin.succ
  invFun := Fin.cases (Fin.last m) Fin.castSucc
  left_inv i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  right_inv i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp

/-- `Fintype` instance for a `Fin.cases` type family `Fin.cases T (fun _ => U)`. -/
instance instFintypeFinCasesConst {m : Nat} (T U : Type) [hT : Fintype T] [hU : Fintype U]
    (j : Fin (m + 1)) : Fintype (Fin.cases (motive := fun _ => Type) T (fun _ => U) j) :=
  Fin.cases (motive := fun i => Fintype (Fin.cases (motive := fun _ => Type) T (fun _ => U) i))
    (by simpa only [Fin.cases_zero] using hT)
    (fun i => by simpa only [Fin.cases_succ] using hU)
    j

/-- **BNS Box-Norm Bound Keeping Coordinate `0` Inside the Inner Sum
(`bns_box_norm_bound_at_zero`):**
For `X := Fin.cases T (fun _ => U)` (so coordinate `0` has type `T` and coordinates `1..m` have
type `U`), every cylinder intersection `C` satisfies the exact BNS bound with `z : T` inside the
inner absolute value and `u₀, u₁ : Fin m → U` outside. -/
theorem bns_box_norm_bound_at_zero (m : Nat) (T U : Type) [Fintype T] [Fintype U]
    (f : NOFDomain (m + 1) (Fin.cases T (fun _ => U)) → Bool)
    (C : CylPred (m + 1) (Fin.cases T (fun _ => U))) :
    (cylCorr f C).natAbs ^ (2 ^ m) * ((Fintype.card U ^ m) ^ 2 * Fintype.card T) ≤
      (Fintype.card T * Fintype.card U ^ m) ^ (2 ^ m) *
        ∑ u₀ : Fin m → U, ∑ u₁ : Fin m → U,
          (∑ z : T, ∏ ε : Fin m → Bool,
            sgn (f (Fin.cases z (fun i => if ε i then u₁ i else u₀ i)))).natAbs := by
  let X : Fin (m + 1) → Type := Fin.cases T (fun _ => U)
  let σ := cycleLastToZero m
  obtain ⟨C', hcorr⟩ := cylCorr_reindex σ f C
  let X' : Fin (m + 1) → Type := fun i => X (σ i)
  let f' : NOFDomain (m + 1) X' → Bool := fun y => f (fun j => σ.apply_symm_apply j ▸ y (σ.symm j))
  have hbns := bns_box_norm_bound m X' f' C'
  rw [bnsHalfCubeSum_eq_cube] at hbns
  have hX'_cast : ∀ i : Fin m, initFam X' i = U := fun i => by
    simp only [initFam, X', σ, cycleLastToZero, Equiv.coe_fn_mk, Fin.lastCases_castSucc, X,
      Fin.cases_succ]
  have hX'_last : X' (Fin.last m) = T := by
    simp only [X', σ, cycleLastToZero, Equiv.coe_fn_mk, Fin.lastCases_last, X, Fin.cases_zero]
  let eU_i (i : Fin m) : initFam X' i ≃ U := Equiv.cast (hX'_cast i)
  let eU : NOFDomain m (initFam X') ≃ (Fin m → U) :=
    { toFun := fun u i => eU_i i (u i)
      invFun := fun u i => (eU_i i).symm (u i)
      left_inv := fun u => funext fun i => (eU_i i).symm_apply_apply (u i)
      right_inv := fun u => funext fun i => (eU_i i).apply_symm_apply (u i) }
  let eT : X' (Fin.last m) ≃ T := Equiv.cast hX'_last
  have hpref : prefixCard m X' = Fintype.card U ^ m := by
    rw [prefixCard]
    have h1 : ∀ i : Fin m, Fintype.card (X' i.castSucc) = Fintype.card U :=
      fun i => Fintype.card_congr (eU_i i)
    simp [h1]
  have hlast : lastCard m X' = Fintype.card T := Fintype.card_congr eT
  have hcard : Fintype.card (NOFDomain (m + 1) X') = Fintype.card T * Fintype.card U ^ m := by
    rw [Fintype.card_congr (initLastEquiv X'), Fintype.card_prod, Fintype.card_congr eT,
      Nat.mul_comm]
    congr 1
    rw [Fintype.card_congr eU, Fintype.card_fun, Fintype.card_fin]
  have hsum : (∑ u₀ : NOFDomain m (initFam X'), ∑ u₁ : NOFDomain m (initFam X'),
        (∑ z : X' (Fin.last m),
          ∏ ε : Fin m → Bool, sgn (f' (Fin.lastCases z (cubeCorner u₀ u₁ ε)))).natAbs) =
      ∑ u₀ : Fin m → U, ∑ u₁ : Fin m → U,
        (∑ z : T, ∏ ε : Fin m → Bool,
          sgn (f (Fin.cases z (fun i => if ε i then u₁ i else u₀ i)))).natAbs := by
    refine Fintype.sum_equiv eU _ _ fun u₀ => ?_
    refine Fintype.sum_equiv eU _ _ fun u₁ => ?_
    congr 1
    refine Fintype.sum_equiv eT _ _ fun z => ?_
    refine Finset.prod_congr rfl fun ε _ => ?_
    dsimp only [f']
    congr 2
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · refine eq_of_heq ((eqRec_heq' (P := X) _ _).trans ?_)
      have hsym : σ.symm 0 = Fin.last m := by
        simp only [σ, cycleLastToZero, Equiv.symm_mk, Equiv.coe_fn_mk, Fin.cases_zero]
      refine (fun_apply_heq (Fin.lastCases z (cubeCorner u₀ u₁ ε)) hsym).trans ?_
      rw [Fin.lastCases_last]
      have hc0 : Fin.cases (motive := X) (eT z)
          (fun i => if ε i then eU u₁ i else eU u₀ i) 0 = eT z := Fin.cases_zero
      exact (cast_heq hX'_last z).symm.trans (heq_of_eq hc0).symm
    · refine eq_of_heq ((eqRec_heq' (P := X) _ _).trans ?_)
      have hsym : σ.symm i.succ = i.castSucc := by
        simp only [σ, cycleLastToZero, Equiv.symm_mk, Equiv.coe_fn_mk, Fin.cases_succ]
      refine (fun_apply_heq (Fin.lastCases z (cubeCorner u₀ u₁ ε)) hsym).trans ?_
      rw [Fin.lastCases_castSucc]
      dsimp only [cubeCorner]
      have hcs : Fin.cases (motive := X) (eT z)
          (fun i => if ε i then eU u₁ i else eU u₀ i) i.succ =
          if ε i then eU u₁ i else eU u₀ i := Fin.cases_succ i
      cases hε : ε i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hcs' : Fin.cases (motive := X) (eT z)
            (fun i => if ε i then eU u₁ i else eU u₀ i) i.succ = eU u₀ i := by
          rw [hcs, hε]; rfl
        exact (cast_heq (hX'_cast i) (u₀ i)).symm.trans (heq_of_eq hcs').symm
      · simp only [↓reduceIte]
        have hcs' : Fin.cases (motive := X) (eT z)
            (fun i => if ε i then eU u₁ i else eU u₀ i) i.succ = eU u₁ i := by
          rw [hcs, hε]; rfl
        exact (cast_heq (hX'_cast i) (u₁ i)).symm.trans (heq_of_eq hcs').symm
  rw [hcorr]
  rw [hpref, hlast, hcard, hsum] at hbns
  exact hbns

/-! ## Section 3: Generalized Inner Product `GIP_{n,k}` and Unconditional BNS Lower Bounds -/

/-- Any product of `{±1}` signs is either `1` or `-1`. -/
theorem prod_sgn_eq_one_or_neg_one {α : Type} (S : Finset α) (g : α → Bool) :
    (∏ a ∈ S, sgn (g a)) = 1 ∨ (∏ a ∈ S, sgn (g a)) = -1 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact Or.inl rfl
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      rcases ih with h | h
      · rw [h]; cases g a <;> simp [sgn]
      · rw [h]; cases g a <;> simp [sgn]

/-- Boolean XOR of a predicate over a finite set `S : Finset α`. -/
def xorFinset {α : Type} (S : Finset α) (g : α → Bool) : Bool :=
  decide ((∏ a ∈ S, sgn (g a)) = -1)

/-- `sgn (xorFinset S g)` equals `∏ a ∈ S, sgn (g a)`. -/
theorem sgn_xorFinset {α : Type} (S : Finset α) (g : α → Bool) :
    sgn (xorFinset S g) = ∏ a ∈ S, sgn (g a) := by
  rcases prod_sgn_eq_one_or_neg_one S g with h | h
  · rw [xorFinset, h]; decide
  · rw [xorFinset, h]; decide

/-- The `k`-party Generalized Inner Product function `GIP_{n,k}`:
`GIP_{n,k}(x_0, ..., x_{k-1}) = ⨁_{r : Fin n} (⋀_{j : Fin k} x_j r)`. -/
def gip (k n : Nat) (x : NOFDomain k (fun _ => Fin n → Bool)) : Bool :=
  xorFinset (Finset.univ : Finset (Fin n)) (fun r => (List.finRange k).all (fun j => x j r))

/-- Evaluating `sgn (gip (m + 1) n (Fin.lastCases z u))` splits as a product over `r : Fin n`. -/
theorem sgn_gip_lastCases (m n : Nat) (u : NOFDomain m (fun _ => Fin n → Bool))
    (z : Fin n → Bool) :
    sgn (gip (m + 1) n (Fin.lastCases z u)) =
      ∏ r : Fin n, sgn (((List.finRange m).all (fun j => u j r)) && z r) := by
  rw [gip, sgn_xorFinset]
  refine Finset.prod_congr rfl fun r _ => ?_
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true]
  constructor
  · intro h
    refine ⟨fun j => ?_, ?_⟩
    · have := h j.castSucc; simpa using this
    · have := h (Fin.last m); simpa using this
  · rintro ⟨hu, hz⟩ j
    refine Fin.lastCases (by simpa using hz) (fun i => by simpa using hu i) j

/-- For a fixed bit pair `(u₀, u₁)` across `m` parties at a single coordinate, the corner product
`∏ ε : Fin m → Bool, sgn ((∀ j, (if ε j then u₁ j else u₀ j)) && b)` equals `sgn b` iff
`∀ j, u₀ j ≠ u₁ j`, and `1` otherwise. -/
theorem gip_single_coord_corner_prod :
    ∀ (m : Nat) (u₀ u₁ : Fin m → Bool) (b : Bool),
      (∏ ε : Fin m → Bool,
        sgn (((List.finRange m).all (fun j => if ε j then u₁ j else u₀ j)) && b)) =
      if ∀ j : Fin m, u₀ j ≠ u₁ j then sgn b else 1
  | 0, u₀, u₁, b => by
      rw [Fintype.prod_unique]
      have h : ∀ j : Fin 0, u₀ j ≠ u₁ j := fun j => j.elim0
      simp [h]
  | m + 1, u₀, u₁, b => by
      let eB : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) := headTailEquiv (fun _ => Bool)
      rw [Fintype.prod_equiv eB _
        (fun p => sgn (((List.finRange (m + 1)).all
          (fun j => if (Fin.cases p.1 p.2 j : Bool) = true then u₁ j else u₀ j)) && b))
        (fun ε => by
          have hε : (Fin.cases (ε 0) (fun i => ε i.succ) : Fin (m + 1) → Bool) = ε :=
            (headTailEquiv (fun _ => Bool)).left_inv ε
          change sgn (((List.finRange (m + 1)).all (fun j => if ε j = true then u₁ j else u₀ j)) && b) =
            sgn (((List.finRange (m + 1)).all
              (fun j => if (Fin.cases (ε 0) (fun i => ε i.succ) j : Bool) = true
                then u₁ j else u₀ j)) && b)
          simp_rw [show ∀ j, Fin.cases (ε 0) (fun i => ε i.succ) j = ε j from
            fun j => congrFun hε j])]
      rw [Fintype.prod_prod_type, Fintype.prod_bool]
      have hall_split : ∀ (c : Bool) (ε' : Fin m → Bool),
          (List.finRange (m + 1)).all
            (fun j => if (Fin.cases c ε' j : Bool) = true then u₁ j else u₀ j) =
          ((if c = true then u₁ 0 else u₀ 0) &&
            (List.finRange m).all (fun j => if ε' j = true then u₁ j.succ else u₀ j.succ)) := by
        intro c ε'
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true]
        constructor
        · intro h
          refine ⟨?_, fun j => ?_⟩
          · have h0 := h 0; cases c <;> simpa using h0
          · have hj := h j.succ; cases hε : ε' j <;> simpa [hε] using hj
        · rintro ⟨h0, hs⟩ j
          refine Fin.cases ?_ (fun r => ?_) j
          · cases c <;> simpa using h0
          · have hr := hs r; cases hε : ε' r <;> simpa [hε] using hr
      simp_rw [hall_split]
      have hrec : ∀ (b0 : Bool),
          (∏ ε' : Fin m → Bool,
            sgn ((b0 &&
              (List.finRange m).all (fun j => if ε' j = true then u₁ j.succ else u₀ j.succ)) && b)) =
          if b0 = true then
            if ∀ j : Fin m, u₀ j.succ ≠ u₁ j.succ then sgn b else 1
          else 1 := by
        intro b0
        cases b0
        · simp [sgn]
        · simp only [Bool.true_and, ↓reduceIte]
          exact gip_single_coord_corner_prod m (fun j => u₀ j.succ) (fun j => u₁ j.succ) b
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [hrec (u₁ 0), hrec (u₀ 0)]
      have hiff : (∀ j : Fin (m + 1), u₀ j ≠ u₁ j) ↔
          (u₀ 0 ≠ u₁ 0 ∧ ∀ j : Fin m, u₀ j.succ ≠ u₁ j.succ) :=
        ⟨fun h => ⟨h 0, fun j => h j.succ⟩, fun ⟨h0, hs⟩ j => Fin.cases h0 hs j⟩
      simp only [hiff]
      cases hu0 : u₀ 0 <;> cases hu1 : u₁ 0 <;>
        by_cases htail : ∀ j : Fin m, u₀ j.succ ≠ u₁ j.succ <;> simp [htail, sgn_mul_self]

/-- Summing a product of signs `∏ r ∈ S, sgn (z r)` over all `z : Fin n → Bool` vanishes whenever
`S` is nonempty, and equals `2 ^ n` when `S = ∅`. -/
theorem sum_prod_sgn_bool_vec {n : Nat} (p : Fin n → Bool) :
    (∑ z : Fin n → Bool, ∏ r : Fin n, if p r = true then sgn (z r) else 1) =
      if ∀ r : Fin n, p r = false then (2 ^ n : Int) else 0 := by
  by_cases hall : ∀ r : Fin n, p r = false
  · simp only [hall, ↓reduceIte]
    have h1 : ∀ z : Fin n → Bool,
        (∏ r : Fin n, if p r = true then sgn (z r) else 1) = 1 := fun z =>
      Finset.prod_eq_one fun r _ => by simp [hall r]
    simp [h1]
  · simp only [hall, ↓reduceIte]
    push Not at hall
    obtain ⟨r₀, hr₀⟩ := hall
    have hr₀t : p r₀ = true := by cases h : p r₀ <;> simp_all
    let flip (z : Fin n → Bool) : Fin n → Bool := fun r => if r = r₀ then !z r else z r
    have hinv : ∀ z : Fin n → Bool, flip (flip z) = z := fun z => by
      funext r; dsimp only [flip]; split_ifs <;> simp
    have hneg : ∀ z : Fin n → Bool,
        (∏ r : Fin n, if p r = true then sgn (flip z r) else 1) =
        -(∏ r : Fin n, if p r = true then sgn (z r) else 1) := by
      intro z
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀)]
      have hrest : (∏ r ∈ Finset.univ.erase r₀, if p r = true then sgn (flip z r) else 1) =
          ∏ r ∈ Finset.univ.erase r₀, if p r = true then sgn (z r) else 1 := by
        refine Finset.prod_congr rfl fun r hr => ?_
        have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
        simp [flip, hne]
      rw [hrest, hr₀t]
      have hfl : sgn (flip z r₀) = -sgn (z r₀) := by
        simp only [flip, ↓reduceIte]; cases z r₀ <;> rfl
      simp [hfl]
    let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := flip, invFun := flip, left_inv := hinv, right_inv := hinv }
    have hsum_eq : (∑ z : Fin n → Bool, ∏ r : Fin n, if p r = true then sgn (z r) else 1) =
        -(∑ z : Fin n → Bool, ∏ r : Fin n, if p r = true then sgn (z r) else 1) := by
      conv_lhs => rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
      simp_rw [e, Equiv.coe_fn_mk, hneg, Finset.sum_neg_distrib]
    omega

/-- Counting coordinate-wise surviving `(u₀, u₁)` pairs for `GIP_{n, m + 1}`:
exactly `(2 ^ m * (2 ^ m - 1)) ^ n` pairs have no all-different coordinate `r`. -/
theorem card_gip_surviving_pairs (m n : Nat) :
    (Finset.univ.filter (fun p : (NOFDomain m (fun _ => Fin n → Bool)) ×
        (NOFDomain m (fun _ => Fin n → Bool)) =>
      ∀ r : Fin n, ¬∀ j : Fin m, p.1 j r ≠ p.2 j r)).card =
      (2 ^ m * (2 ^ m - 1)) ^ n := by
  let e : (NOFDomain m (fun _ => Fin n → Bool)) × (NOFDomain m (fun _ => Fin n → Bool)) ≃
      (Fin n → (Fin m → Bool) × (Fin m → Bool)) :=
    { toFun := fun p r => (fun j => p.1 j r, fun j => p.2 j r)
      invFun := fun q => (fun j r => (q r).1 j, fun j r => (q r).2 j)
      left_inv := fun ⟨u₀, u₁⟩ => rfl
      right_inv := fun q => rfl }
  have h1 : (Finset.univ.filter (fun p : (NOFDomain m (fun _ => Fin n → Bool)) ×
        (NOFDomain m (fun _ => Fin n → Bool)) =>
      ∀ r : Fin n, ¬∀ j : Fin m, p.1 j r ≠ p.2 j r)).card =
      (Finset.univ.filter (fun q : Fin n → (Fin m → Bool) × (Fin m → Bool) =>
        ∀ r : Fin n, ¬∀ j : Fin m, (q r).1 j ≠ (q r).2 j)).card := by
    refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h; exact e.injective h
    · intro q hq
      refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq
  rw [h1]
  let S : Finset ((Fin m → Bool) × (Fin m → Bool)) :=
    Finset.univ.filter (fun v => ¬∀ j : Fin m, v.1 j ≠ v.2 j)
  have hpi : (Finset.univ.filter (fun q : Fin n → (Fin m → Bool) × (Fin m → Bool) =>
      ∀ r : Fin n, ¬∀ j : Fin m, (q r).1 j ≠ (q r).2 j)) =
      Fintype.piFinset (fun _ : Fin n => S) := by
    ext q
    simp [S, Fintype.mem_piFinset]
  rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  let Sc : Finset ((Fin m → Bool) × (Fin m → Bool)) :=
    Finset.univ.filter (fun v => ∀ j : Fin m, v.1 j ≠ v.2 j)
  have hdisj : S.card + Sc.card = Fintype.card ((Fin m → Bool) × (Fin m → Bool)) := by
    simpa [S, Sc] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun v : (Fin m → Bool) × (Fin m → Bool) => ¬∀ j : Fin m, v.1 j ≠ v.2 j))
  have hSc : Sc.card = 2 ^ m := by
    have hbij : Sc.card = Fintype.card (Fin m → Bool) := by
      refine Finset.card_bij (fun v _ => v.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro v₁ hv₁ v₂ hv₂ heq
        simp only [Sc, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
        ext j
        · exact congrFun heq j
        · have h1 := hv₁ j; have h2 := hv₂ j; have hj := congrFun heq j
          cases hv1a : v₁.1 j <;> cases hv1b : v₁.2 j <;> cases hv2b : v₂.2 j <;> simp_all
      · intro a _
        refine ⟨(a, fun j => !a j), ?_, rfl⟩
        simp only [Sc, Finset.mem_filter, Finset.mem_univ, true_and]
        intro j; cases a j <;> simp
    simpa using hbij
  have htot : Fintype.card ((Fin m → Bool) × (Fin m → Bool)) = 2 ^ m * 2 ^ m := by
    simp
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [htot, hSc] at hdisj
  have hmul : 2 ^ m * (2 ^ m - 1) + 2 ^ m = 2 ^ m * 2 ^ m := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have : 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.le_mul_of_pos_right _ hpos
    omega
  omega

/-- **Exact BNS Half-Cube Evaluation for `GIP_{n, m + 1}` (`bnsHalfCubeSum_gip_eq`):**
`bnsHalfCubeSum m (fun _ => Fin n → Bool) (gip (m + 1) n) = (2 ^ m * (2 ^ m - 1)) ^ n * 2 ^ n`. -/
theorem bnsHalfCubeSum_gip_eq (m n : Nat) :
    bnsHalfCubeSum m (fun _ => Fin n → Bool) (gip (m + 1) n) =
      (2 ^ m * (2 ^ m - 1)) ^ n * 2 ^ n := by
  rw [bnsHalfCubeSum_eq_cube]
  have hinner : ∀ u₀ u₁ : NOFDomain m (fun _ => Fin n → Bool),
      (∑ z : Fin n → Bool,
        ∏ ε : Fin m → Bool,
          sgn (gip (m + 1) n (Fin.lastCases z (cubeCorner u₀ u₁ ε)))).natAbs =
      if ∀ r : Fin n, ¬∀ j : Fin m, u₀ j r ≠ u₁ j r then 2 ^ n else 0 := by
    intro u₀ u₁
    have hprod : ∀ z : Fin n → Bool,
        (∏ ε : Fin m → Bool,
          sgn (gip (m + 1) n (Fin.lastCases z (cubeCorner u₀ u₁ ε)))) =
        ∏ r : Fin n,
          if decide (∀ j : Fin m, u₀ j r ≠ u₁ j r) = true then sgn (z r) else 1 := by
      intro z
      simp_rw [sgn_gip_lastCases]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun r _ => ?_
      have hsc := gip_single_coord_corner_prod m (fun j => u₀ j r) (fun j => u₁ j r) (z r)
      have hlhs : (∏ ε : Fin m → Bool,
            sgn (((List.finRange m).all (fun j => cubeCorner u₀ u₁ ε j r)) && z r)) =
          ∏ ε : Fin m → Bool,
            sgn (((List.finRange m).all (fun j => if ε j = true then u₁ j r else u₀ j r)) && z r) := by
        refine Finset.prod_congr rfl fun ε _ => ?_
        congr 2
        refine List.all_congr rfl fun j => ?_
        dsimp only [cubeCorner]
        cases ε j <;> rfl
      rw [hlhs, hsc]
      simp
    simp_rw [hprod]
    rw [sum_prod_sgn_bool_vec]
    have hiff : (∀ r : Fin n, decide (∀ j : Fin m, u₀ j r ≠ u₁ j r) = false) ↔
        (∀ r : Fin n, ¬∀ j : Fin m, u₀ j r ≠ u₁ j r) := by
      simp
    by_cases hB : ∀ r : Fin n, ¬∀ j : Fin m, u₀ j r ≠ u₁ j r
    · have hA : ∀ r : Fin n, decide (∀ j : Fin m, u₀ j r ≠ u₁ j r) = false := hiff.mpr hB
      rw [ite_eq_left_of_eq_true _ _ (eq_true hA), ite_eq_left_of_eq_true _ _ (eq_true hB)]
      norm_cast
    · have hA : ¬∀ r : Fin n, decide (∀ j : Fin m, u₀ j r ≠ u₁ j r) = false :=
        fun hc => hB (hiff.mp hc)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hA), ite_eq_right_of_eq_false _ _ (eq_false hB)]
      rfl
  simp_rw [hinner]
  have hprod_sum : (∑ u₀ : NOFDomain m (fun _ => Fin n → Bool),
        ∑ u₁ : NOFDomain m (fun _ => Fin n → Bool),
          if ∀ r : Fin n, ¬∀ j : Fin m, u₀ j r ≠ u₁ j r then 2 ^ n else 0) =
      ∑ p : (NOFDomain m (fun _ => Fin n → Bool)) ×
          (NOFDomain m (fun _ => Fin n → Bool)),
        if ∀ r : Fin n, ¬∀ j : Fin m, p.1 j r ≠ p.2 j r then 2 ^ n else 0 :=
    (Fintype.sum_prod_type (fun p : (NOFDomain m (fun _ => Fin n → Bool)) ×
        (NOFDomain m (fun _ => Fin n → Bool)) =>
      if ∀ r : Fin n, ¬∀ j : Fin m, p.1 j r ≠ p.2 j r then 2 ^ n else 0)).symm
  rw [hprod_sum, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, card_gip_surviving_pairs]

/-- **Exact Integer BNS Discrepancy Bound for `GIP_{n, m + 1}` (`gip_bns_discrepancy_bound`):**
For every `m, n : Nat` and every `(m + 1)`-party cylinder intersection `C`:
`(|cylCorr (gip (m + 1) n) C|)^{2^m} · (2^m)^n ≤ (2^{(m + 1) n})^{2^m} · (2^m - 1)^n`. -/
theorem gip_bns_discrepancy_bound (m n : Nat)
    (C : CylPred (m + 1) (fun _ => Fin n → Bool)) :
    (cylCorr (gip (m + 1) n) C).natAbs ^ (2 ^ m) * (2 ^ m) ^ n ≤
      (2 ^ ((m + 1) * n)) ^ (2 ^ m) * (2 ^ m - 1) ^ n := by
  have hbns := bns_box_norm_bound m (fun _ => Fin n → Bool) (gip (m + 1) n) C
  rw [bnsHalfCubeSum_gip_eq] at hbns
  have hcard : Fintype.card (NOFDomain (m + 1) (fun _ => Fin n → Bool)) = 2 ^ ((m + 1) * n) := by
    simp [NOFDomain, ← Nat.pow_mul, Nat.mul_comm]
  have hpref : prefixCard m (fun _ => Fin n → Bool) = (2 ^ m) ^ n := by
    simp [prefixCard, ← Nat.pow_mul, Nat.mul_comm]
  have hlast : lastCard m (fun _ => Fin n → Bool) = 2 ^ n := by
    simp [lastCard]
  rw [hcard, hpref, hlast] at hbns
  have hpos : 0 < (2 ^ m) ^ n * 2 ^ n := Nat.mul_pos (Nat.pow_pos Nat.one_le_two_pow)
    Nat.one_le_two_pow
  have hmul : ((cylCorr (gip (m + 1) n) C).natAbs ^ (2 ^ m) * (2 ^ m) ^ n) *
        ((2 ^ m) ^ n * 2 ^ n) ≤
      ((2 ^ ((m + 1) * n)) ^ (2 ^ m) * (2 ^ m - 1) ^ n) * ((2 ^ m) ^ n * 2 ^ n) := by
    calc
      ((cylCorr (gip (m + 1) n) C).natAbs ^ (2 ^ m) * (2 ^ m) ^ n) * ((2 ^ m) ^ n * 2 ^ n)
        = (cylCorr (gip (m + 1) n) C).natAbs ^ (2 ^ m) * (((2 ^ m) ^ n) ^ 2 * 2 ^ n) := by ring
      _ ≤ (2 ^ ((m + 1) * n)) ^ (2 ^ m) * ((2 ^ m * (2 ^ m - 1)) ^ n * 2 ^ n) := hbns
      _ = ((2 ^ ((m + 1) * n)) ^ (2 ^ m) * (2 ^ m - 1) ^ n) * ((2 ^ m) ^ n * 2 ^ n) := by
            rw [Nat.mul_pow]; ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

/-- **Core Exponential Communication Inequality for `GIP_{n, m + 1}` (`gip_nof_exp_ineq`):**
Every `(m + 1)`-party NOF protocol `π` computing `gip (m + 1) n` satisfies
`(2 ^ m) ^ n ≤ 2 ^ (2 ^ m * π.cost) * (2 ^ m - 1) ^ n`. -/
theorem gip_nof_exp_ineq (m n : Nat)
    (π : NOFProtocol (m + 1) (fun _ => Fin n → Bool) Bool)
    (hcomp : ∀ x, π.eval x = gip (m + 1) n x) :
    (2 ^ m) ^ n ≤ 2 ^ (2 ^ m * π.cost) * (2 ^ m - 1) ^ n := by
  let Ω := NOFDomain (m + 1) (fun _ => Fin n → Bool)
  have hcard : Fintype.card Ω = 2 ^ ((m + 1) * n) := by
    simp [Ω, NOFDomain, ← Nat.pow_mul, Nat.mul_comm]
  have hpart : Fintype.card Ω ≤ ∑ idx : Fin (nofLeaves π).length,
      (cylCorr (gip (m + 1) n) ((nofLeaves π).get idx).1).natAbs := by
    have hsum : (∑ x : Ω, sgn (π.eval x) * sgn (gip (m + 1) n x)) = (Fintype.card Ω : Int) := by
      have : ∀ x : Ω, sgn (π.eval x) * sgn (gip (m + 1) n x) = 1 := fun x => by
        rw [hcomp x, sgn_mul_self]
      simp [this]
    rw [nofProtocol_partition_sum π (fun x a => sgn a * sgn (gip (m + 1) n x))] at hsum
    have hle := natAbs_sum_le (Finset.univ : Finset (Fin (nofLeaves π).length))
      (fun idx => ∑ x : Ω,
        if cylInterEval ((nofLeaves π).get idx).1 x = true
        then sgn ((nofLeaves π).get idx).2 * sgn (gip (m + 1) n x) else 0)
    rw [hsum, Int.natAbs_natCast] at hle
    refine Nat.le_trans hle (Finset.sum_le_sum fun idx _ => ?_)
    have hfac : (∑ x : Ω,
        if cylInterEval ((nofLeaves π).get idx).1 x = true
        then sgn ((nofLeaves π).get idx).2 * sgn (gip (m + 1) n x) else 0) =
        sgn ((nofLeaves π).get idx).2 * cylCorr (gip (m + 1) n) ((nofLeaves π).get idx).1 := by
      rw [cylCorr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    rw [hfac, Int.natAbs_mul, sgn_natAbs, Nat.one_mul]
  let maxD : Nat :=
    ((Finset.univ : Finset (Fin (nofLeaves π).length)).image
      (fun idx => (cylCorr (gip (m + 1) n) ((nofLeaves π).get idx).1).natAbs)).sup id
  have hmax_le : ∀ idx : Fin (nofLeaves π).length,
      (cylCorr (gip (m + 1) n) ((nofLeaves π).get idx).1).natAbs ≤ maxD := fun idx =>
    Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_univ idx))
  have hmax_pow : maxD ^ (2 ^ m) * (2 ^ m) ^ n ≤ (2 ^ ((m + 1) * n)) ^ (2 ^ m) * (2 ^ m - 1) ^ n := by
    by_cases hne : (nofLeaves π).length = 0
    · have h0 : Fintype.card Ω = 0 := by
        have := Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin (nofLeaves π).length)))
          (f := fun idx => (cylCorr (gip (m + 1) n) ((nofLeaves π).get idx).1).natAbs)
          (fun idx _ => absurd idx.isLt (by omega))
        omega
      rw [hcard] at h0
      exact absurd h0 (Nat.ne_of_gt Nat.one_le_two_pow)
    · have hne' : ((Finset.univ : Finset (Fin (nofLeaves π).length)).image
          (fun idx => (cylCorr (gip (m + 1) n) ((nofLeaves π).get idx).1).natAbs)).Nonempty :=
        Finset.image_nonempty.mpr ⟨⟨0, Nat.pos_of_ne_zero hne⟩, Finset.mem_univ _⟩
      obtain ⟨v, hv, hveq⟩ := Finset.exists_mem_eq_sup _ hne' id
      obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hv
      have hdm : maxD = (cylCorr (gip (m + 1) n) ((nofLeaves π).get idx).1).natAbs := hveq
      rw [hdm]
      exact gip_bns_discrepancy_bound m n ((nofLeaves π).get idx).1
  have hcard_le : 2 ^ ((m + 1) * n) ≤ 2 ^ π.cost * maxD := by
    rw [← hcard]
    calc
      Fintype.card Ω ≤ ∑ _idx : Fin (nofLeaves π).length, maxD :=
        Nat.le_trans hpart (Finset.sum_le_sum fun idx _ => hmax_le idx)
      _ = (nofLeaves π).length * maxD := by simp
      _ ≤ 2 ^ π.cost * maxD := Nat.mul_le_mul_right maxD (nofLeaves_length_le_two_pow_cost π)
  have hstep : (2 ^ ((m + 1) * n)) ^ (2 ^ m) * (2 ^ m) ^ n ≤
      (2 ^ ((m + 1) * n)) ^ (2 ^ m) * (2 ^ (2 ^ m * π.cost) * (2 ^ m - 1) ^ n) := by
    calc
      (2 ^ ((m + 1) * n)) ^ (2 ^ m) * (2 ^ m) ^ n
        ≤ (2 ^ π.cost * maxD) ^ (2 ^ m) * (2 ^ m) ^ n :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcard_le _)
      _ = 2 ^ (2 ^ m * π.cost) * (maxD ^ (2 ^ m) * (2 ^ m) ^ n) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm π.cost (2 ^ m), Nat.mul_assoc]
      _ ≤ 2 ^ (2 ^ m * π.cost) * ((2 ^ ((m + 1) * n)) ^ (2 ^ m) * (2 ^ m - 1) ^ n) :=
          Nat.mul_le_mul_left _ hmax_pow
      _ = (2 ^ ((m + 1) * n)) ^ (2 ^ m) * (2 ^ (2 ^ m * π.cost) * (2 ^ m - 1) ^ n) := by ring
  exact Nat.le_of_mul_le_mul_left hstep (Nat.pow_pos Nat.one_le_two_pow)

/-- **Lindsey's Lemma / 2-Party Inner Product Lower Bound (`ip_nof_comm_lb`):**
Every 2-party NOF protocol computing `IP_n = gip 2 n` has cost at least `n / 2` (`n ≤ 2 * π.cost`). -/
theorem ip_nof_comm_lb (n : Nat)
    (π : NOFProtocol 2 (fun _ => Fin n → Bool) Bool)
    (hcomp : ∀ x, π.eval x = gip 2 n x) :
    n ≤ 2 * π.cost := by
  have h := gip_nof_exp_ineq 1 n π hcomp
  have h1 : (2 ^ 1 - 1 : Nat) = 1 := rfl
  rw [h1, one_pow, Nat.mul_one, Nat.pow_one] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

/-- **Unconditional `Ω(n)` 3-Party NOF Lower Bound for `GIP_{n,3}` (`gip3_nof_comm_lb`):**
Every 3-party NOF protocol computing `gip 3 n` satisfies `n ≤ 12 * π.cost + 2` (and `n / 12 ≤ π.cost`). -/
theorem gip3_nof_comm_lb (n : Nat)
    (π : NOFProtocol 3 (fun _ => Fin n → Bool) Bool)
    (hcomp : ∀ x, π.eval x = gip 3 n x) :
    n ≤ 12 * π.cost + 2 := by
  have h := gip_nof_exp_ineq 2 n π hcomp
  change 4 ^ n ≤ 2 ^ (4 * π.cost) * 3 ^ n at h
  have h3 : 2 * 3 ^ 3 ≤ 4 ^ 3 := by decide
  set q := n / 3
  have h3q : 3 * q ≤ n := Nat.mul_div_le n 3
  have hq_ineq : 2 ^ q * 3 ^ (3 * q) ≤ 4 ^ (3 * q) := by
    calc
      2 ^ q * 3 ^ (3 * q) = (2 * 3 ^ 3) ^ q := by rw [Nat.mul_pow, ← Nat.pow_mul]
      _ ≤ (4 ^ 3) ^ q := Nat.pow_le_pow_left h3 q
      _ = 4 ^ (3 * q) := (Nat.pow_mul 4 3 q).symm
  have hmul : 2 ^ q * 3 ^ n ≤ 4 ^ n := by
    have hr : n = 3 * q + (n - 3 * q) := (Nat.add_sub_of_le h3q).symm
    conv_lhs => rw [hr, Nat.pow_add]
    conv_rhs => rw [hr, Nat.pow_add]
    calc
      2 ^ q * (3 ^ (3 * q) * 3 ^ (n - 3 * q))
        = (2 ^ q * 3 ^ (3 * q)) * 3 ^ (n - 3 * q) := by ring
      _ ≤ 4 ^ (3 * q) * 4 ^ (n - 3 * q) :=
          Nat.mul_le_mul hq_ineq (Nat.pow_le_pow_left (by decide) _)
  have hpow_le : 2 ^ q ≤ 2 ^ (4 * π.cost) :=
    Nat.le_of_mul_le_mul_right (Nat.le_trans hmul h) (Nat.pow_pos (by decide : 0 < 3))
  have hq_le : q ≤ 4 * π.cost := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_le
  omega

/-- Elementary binomial lower bound: for every `M ≥ 2`, `2 * (M - 1) ^ M ≤ M ^ M`. -/
theorem two_mul_pred_pow_le_pow {M : Nat} (hM : 2 ≤ M) :
    2 * (M - 1) ^ M ≤ M ^ M := by
  have h1 : M = (M - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  have hbin : (M - 1) ^ M + M * (M - 1) ^ (M - 1) ≤ ((M - 1) + 1) ^ M := by
    rw [add_pow]
    have hmem1 : M ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_self M)
    have hmem2 : M - 1 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    have hne : M ≠ M - 1 := by omega
    have hsub : ({M, M - 1} : Finset Nat) ⊆ Finset.range (M + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum := Finset.sum_le_sum_of_subset (f := fun i => (M - 1) ^ i * 1 ^ (M - i) * M.choose i)
      hsub
    rw [Finset.sum_pair hne] at hsum
    have hc1 : M.choose M = 1 := Nat.choose_self M
    have hc2 : M.choose (M - 1) = M := by
      have hsym := Nat.choose_symm (by omega : M - 1 ≤ M)
      have hsub' : M - (M - 1) = 1 := by omega
      rw [hsub', Nat.choose_one_right] at hsym
      exact hsym.symm
    simp only [one_pow, Nat.mul_one, hc1, hc2] at hsum
    simpa [Nat.mul_comm] using hsum
  rw [← h1] at hbin
  have hstep : (M - 1) ^ M ≤ M * (M - 1) ^ (M - 1) := by
    have hexp : (M - 1) ^ M = (M - 1) * (M - 1) ^ (M - 1) := by
      calc
        (M - 1) ^ M = (M - 1) ^ ((M - 1) + 1) := congrArg ((M - 1) ^ ·) h1
        _ = (M - 1) ^ (M - 1) * (M - 1) := Nat.pow_succ _ _
        _ = (M - 1) * (M - 1) ^ (M - 1) := Nat.mul_comm _ _
    rw [hexp]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- **Unconditional General `k`-Party BNS Lower Bound for `GIP_{n, k}` (`gip_nof_comm_lb`):**
For every `m ≥ 1` (`k = m + 1` parties) and `n : Nat`, every `k`-party NOF protocol computing
`gip (m + 1) n` satisfies `n < 4 ^ m * (π.cost + 1)` (i.e. `n / 4 ^ m ≤ π.cost`). -/
theorem gip_nof_comm_lb {m : Nat} (hm : 1 ≤ m) (n : Nat)
    (π : NOFProtocol (m + 1) (fun _ => Fin n → Bool) Bool)
    (hcomp : ∀ x, π.eval x = gip (m + 1) n x) :
    n < 4 ^ m * (π.cost + 1) := by
  have h := gip_nof_exp_ineq m n π hcomp
  set M := 2 ^ m
  have hM2 : 2 ≤ M := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hstep := two_mul_pred_pow_le_pow hM2
  set q := n / M
  have hMq : M * q ≤ n := Nat.mul_div_le n M
  have hq_ineq : 2 ^ q * (M - 1) ^ (M * q) ≤ M ^ (M * q) := by
    calc
      2 ^ q * (M - 1) ^ (M * q) = (2 * (M - 1) ^ M) ^ q := by rw [Nat.mul_pow, ← Nat.pow_mul]
      _ ≤ (M ^ M) ^ q := Nat.pow_le_pow_left hstep q
      _ = M ^ (M * q) := (Nat.pow_mul M M q).symm
  have hmul : 2 ^ q * (M - 1) ^ n ≤ M ^ n := by
    have hr : n = M * q + (n - M * q) := (Nat.add_sub_of_le hMq).symm
    conv_lhs => rw [hr, Nat.pow_add]
    conv_rhs => rw [hr, Nat.pow_add]
    calc
      2 ^ q * ((M - 1) ^ (M * q) * (M - 1) ^ (n - M * q))
        = (2 ^ q * (M - 1) ^ (M * q)) * (M - 1) ^ (n - M * q) := by ring
      _ ≤ M ^ (M * q) * M ^ (n - M * q) :=
          Nat.mul_le_mul hq_ineq (Nat.pow_le_pow_left (by omega) _)
  have hpow_le : 2 ^ q ≤ 2 ^ (M * π.cost) :=
    Nat.le_of_mul_le_mul_right (Nat.le_trans hmul h) (Nat.pow_pos (by omega : 0 < M - 1))
  have hq_le : q ≤ M * π.cost := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_le
  have h4 : 4 ^ m = M * M := by
    change 4 ^ m = 2 ^ m * 2 ^ m
    rw [← Nat.mul_pow]
  have hlt : n < M * (q + 1) := by
    have := Nat.lt_div_mul_add (a := n) (b := M) (by omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm M q]
    omega
  have hle1 : M * (q + 1) ≤ M * (M * π.cost + 1) := Nat.mul_le_mul_left M (Nat.add_le_add_right hq_le 1)
  have hle2 : M * (M * π.cost + 1) ≤ M * M * (π.cost + 1) := by
    have : M ≤ M * M := Nat.le_mul_of_pos_right M (by omega)
    nlinarith
  rw [h4]
  exact lt_of_lt_of_le hlt (Nat.le_trans hle1 hle2)

/-! ## Section 4: Explicit Dual Polynomial & Unconditional `k`-Party `DISJ_{k,N}` Lower Bound -/

/-- The `N`-th finite difference of any monomial `i ↦ i^r` with `r < N` vanishes identically. -/
theorem finDiff_pow_eq_zero :
    ∀ (N r : Nat), r < N →
      (∑ i ∈ Finset.range (N + 1),
        ((-1 : ℚ) ^ i * (Nat.choose N i : ℚ)) * ((i : ℚ) ^ r)) = 0
  | 0, r, hr => by omega
  | N + 1, 0, _ => by
      have h := add_pow (-1 : ℚ) (1 : ℚ) (N + 1)
      simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero N), one_pow, mul_one] at h
      simpa [mul_comm] using h.symm
  | N + 1, r + 1, hr => by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero r), mul_zero, add_zero]
      have hsplit : (∑ i ∈ Finset.range (N + 1),
          ((-1 : ℚ) ^ (i + 1) * (Nat.choose (N + 1) (i + 1) : ℚ)) * (((i + 1 : Nat) : ℚ) ^ (r + 1))) =
          -(∑ i ∈ Finset.range (N + 1),
            ((-1 : ℚ) ^ i * (Nat.choose N i : ℚ)) * (((i + 1 : ℚ) ^ (r + 1)) - (i : ℚ) ^ (r + 1))) := by
        have h1 : ∀ i ∈ Finset.range (N + 1),
            ((-1 : ℚ) ^ (i + 1) * (Nat.choose (N + 1) (i + 1) : ℚ)) * (((i + 1 : Nat) : ℚ) ^ (r + 1)) =
            -(((-1 : ℚ) ^ i * (Nat.choose N i : ℚ)) * ((i + 1 : ℚ) ^ (r + 1))) +
            (((-1 : ℚ) ^ (i + 1) * (Nat.choose N (i + 1) : ℚ)) * ((i + 1 : ℚ) ^ (r + 1))) := by
          intro i _
          rw [Nat.choose_succ_succ, Nat.cast_add, Nat.cast_add, Nat.cast_one, pow_succ]
          ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
        have hshift : (∑ i ∈ Finset.range (N + 1),
            ((-1 : ℚ) ^ (i + 1) * (Nat.choose N (i + 1) : ℚ)) * ((i + 1 : ℚ) ^ (r + 1))) =
            ∑ i ∈ Finset.range (N + 1),
              ((-1 : ℚ) ^ i * (Nat.choose N i : ℚ)) * ((i : ℚ) ^ (r + 1)) := by
          have htop : Nat.choose N (N + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self N)
          rw [Finset.sum_range_succ, htop]
          simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
          conv_rhs => rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero r), mul_zero, add_zero,
            Nat.cast_add, Nat.cast_one]
        rw [hshift, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsplit]
      have hdiff : ∀ i : ℚ, (i + 1) ^ (r + 1) - i ^ (r + 1) =
          ∑ k ∈ Finset.range (r + 1), ((Nat.choose (r + 1) k : ℚ) * i ^ k) := by
        intro i
        rw [add_pow, Finset.sum_range_succ, Nat.choose_self]
        simp only [one_pow, mul_one, Nat.cast_one, add_sub_cancel_right]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hdiff, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hzero : ∀ k ∈ Finset.range (r + 1),
          (∑ i ∈ Finset.range (N + 1),
            ((-1 : ℚ) ^ i * (Nat.choose N i : ℚ)) * ((Nat.choose (r + 1) k : ℚ) * (i : ℚ) ^ k)) = 0 := by
        intro k hk
        have hkn : k < N := by
          have := Finset.mem_range.mp hk; omega
        have hpull : (∑ i ∈ Finset.range (N + 1),
            ((-1 : ℚ) ^ i * (Nat.choose N i : ℚ)) * ((Nat.choose (r + 1) k : ℚ) * (i : ℚ) ^ k)) =
            (Nat.choose (r + 1) k : ℚ) *
              ∑ i ∈ Finset.range (N + 1), ((-1 : ℚ) ^ i * (Nat.choose N i : ℚ)) * (i : ℚ) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hpull, finDiff_pow_eq_zero N k hkn, mul_zero]
      rw [Finset.sum_eq_zero hzero, neg_zero]

/-- Explicit binomial dual weights `orDualW d` supported on the squares `{0, 1^2, ..., d^2}`. -/
def orDualW (d : Nat) (j : Fin (d + 1)) : ℚ :=
  (-1 : ℚ) ^ j.val *
    (if j.val = 0 then (Nat.choose (2 * d) d : ℚ) else 2 * (Nat.choose (2 * d) (d - j.val) : ℚ))

/-- Folding a symmetric function of `|i - d|` over `i ∈ Finset.range (2 * d + 1)` into a sum over
`j : Fin (d + 1)` weighted by `orDualW d j`. -/
theorem sum_orDualW_eq_finDiff (d : Nat) (h : Nat → ℚ) :
    (∑ j : Fin (d + 1), orDualW d j * h j.val) =
      (-1 : ℚ) ^ d *
        ∑ i ∈ Finset.range (2 * d + 1),
          ((-1 : ℚ) ^ i * (Nat.choose (2 * d) i : ℚ)) *
            h (if i ≤ d then d - i else i - d) := by
  have hsplit : Finset.range (2 * d + 1) =
      Finset.range d ∪ ({d} ∪ (Finset.range d).image (fun k => d + 1 + k)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
    constructor
    · intro hi
      by_cases hlt : i < d
      · exact Or.inl hlt
      · by_cases heq : i = d
        · exact Or.inr (Or.inl heq)
        · exact Or.inr (Or.inr ⟨i - d - 1, by omega, by omega⟩)
    · rintro (h1 | rfl | ⟨k, hk, rfl⟩) <;> omega
  have hdisj1 : Disjoint (Finset.range d) ({d} ∪ (Finset.range d).image (fun k => d + 1 + k)) := by
    rw [Finset.disjoint_left]
    intro i hi h2
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_range] at h2
    rcases h2 with rfl | ⟨k, _, rfl⟩ <;> omega
  have hdisj2 : Disjoint ({d} : Finset Nat) ((Finset.range d).image (fun k => d + 1 + k)) := by
    rw [Finset.disjoint_left]
    intro i hi h2
    simp only [Finset.mem_singleton] at hi; subst hi
    simp only [Finset.mem_image, Finset.mem_range] at h2
    rcases h2 with ⟨k, _, hk⟩; omega
  rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
  have himg : (∑ i ∈ (Finset.range d).image (fun k => d + 1 + k),
      ((-1 : ℚ) ^ i * (Nat.choose (2 * d) i : ℚ)) * h (if i ≤ d then d - i else i - d)) =
      ∑ k ∈ Finset.range d,
        ((-1 : ℚ) ^ (d + 1 + k) * (Nat.choose (2 * d) (d - (k + 1)) : ℚ)) * h (k + 1) := by
    rw [Finset.sum_image (fun a _ b _ hab => by omega)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have hnot : ¬ (d + 1 + k ≤ d) := by omega
    have hsub : d + 1 + k - d = k + 1 := by omega
    have hsym : Nat.choose (2 * d) (d + 1 + k) = Nat.choose (2 * d) (d - (k + 1)) := by
      have hs := Nat.choose_symm (by omega : d + 1 + k ≤ 2 * d)
      have h2 : 2 * d - (d + 1 + k) = d - (k + 1) := by omega
      rw [h2] at hs
      exact hs.symm
    simp only [hnot, ↓reduceIte, hsub, hsym]
  have hleft : (∑ i ∈ Finset.range d,
      ((-1 : ℚ) ^ i * (Nat.choose (2 * d) i : ℚ)) * h (if i ≤ d then d - i else i - d)) =
      ∑ k ∈ Finset.range d,
        ((-1 : ℚ) ^ (d - (k + 1)) * (Nat.choose (2 * d) (d - (k + 1)) : ℚ)) * h (k + 1) := by
    refine Finset.sum_bij (fun i _ => d - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
    · intro a ha b hb hab
      simp only [Finset.mem_range] at ha hb; omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      exact ⟨d - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      simp only [Finset.mem_range] at hi
      have hle : i ≤ d := by omega
      have h1 : d - (d - 1 - i + 1) = i := by omega
      have h2 : d - 1 - i + 1 = d - i := by omega
      simp only [hle, ↓reduceIte]
      rw [h1, h2]
  rw [himg, hleft]
  rw [Fin.sum_univ_succ]
  have hmid : (if d ≤ d then d - d else d - d) = 0 := by simp
  rw [hmid]
  have htail : (∑ k : Fin d, orDualW d k.succ * h k.succ.val) =
      ∑ k ∈ Finset.range d,
        (-1 : ℚ) ^ (k + 1) * (2 * (Nat.choose (2 * d) (d - (k + 1)) : ℚ)) * h (k + 1) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [orDualW]
  rw [htail]
  have h0 : orDualW d 0 * h 0 = (-1 : ℚ) ^ d * (((-1 : ℚ) ^ d * (Nat.choose (2 * d) d : ℚ)) * h 0) := by
    have hsq : (-1 : ℚ) ^ d * (-1 : ℚ) ^ d = 1 := by
      rw [← mul_pow]; norm_num
    simp only [orDualW, Fin.val_zero, pow_zero, one_mul, ↓reduceIte]
    calc
      (Nat.choose (2 * d) d : ℚ) * h 0 = 1 * ((Nat.choose (2 * d) d : ℚ) * h 0) := by ring
      _ = ((-1 : ℚ) ^ d * (-1 : ℚ) ^ d) * ((Nat.choose (2 * d) d : ℚ) * h 0) := by rw [hsq]
      _ = _ := by ring
  rw [mul_add, mul_add, ← h0]
  have hcomb : (-1 : ℚ) ^ d *
        (∑ k ∈ Finset.range d,
          ((-1 : ℚ) ^ (d - (k + 1)) * (Nat.choose (2 * d) (d - (k + 1)) : ℚ)) * h (k + 1)) +
      (-1 : ℚ) ^ d *
        (∑ k ∈ Finset.range d,
          ((-1 : ℚ) ^ (d + 1 + k) * (Nat.choose (2 * d) (d - (k + 1)) : ℚ)) * h (k + 1)) =
      ∑ k ∈ Finset.range d,
        (-1 : ℚ) ^ (k + 1) * (2 * (Nat.choose (2 * d) (d - (k + 1)) : ℚ)) * h (k + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have hp1 : (-1 : ℚ) ^ d * (-1 : ℚ) ^ (d - (k + 1)) = (-1 : ℚ) ^ (k + 1) := by
      have hsub : d = (d - (k + 1)) + (k + 1) := by omega
      conv_lhs => arg 1; rw [hsub, pow_add]
      have hsq : (-1 : ℚ) ^ (d - (k + 1)) * (-1 : ℚ) ^ (d - (k + 1)) = 1 := by
        rw [← mul_pow]; norm_num
      calc
        (-1 : ℚ) ^ (d - (k + 1)) * (-1 : ℚ) ^ (k + 1) * (-1 : ℚ) ^ (d - (k + 1))
          = ((-1 : ℚ) ^ (d - (k + 1)) * (-1 : ℚ) ^ (d - (k + 1))) * (-1 : ℚ) ^ (k + 1) := by ring
        _ = (-1 : ℚ) ^ (k + 1) := by rw [hsq, one_mul]
    have hp2 : (-1 : ℚ) ^ d * (-1 : ℚ) ^ (d + 1 + k) = (-1 : ℚ) ^ (k + 1) := by
      have hadd : d + 1 + k = d + (k + 1) := by omega
      rw [hadd, pow_add]
      have hsq : (-1 : ℚ) ^ d * (-1 : ℚ) ^ d = 1 := by
        rw [← mul_pow]; norm_num
      calc
        (-1 : ℚ) ^ d * ((-1 : ℚ) ^ d * (-1 : ℚ) ^ (k + 1))
          = ((-1 : ℚ) ^ d * (-1 : ℚ) ^ d) * (-1 : ℚ) ^ (k + 1) := by ring
        _ = (-1 : ℚ) ^ (k + 1) := by rw [hsq, one_mul]
    calc
      (-1 : ℚ) ^ d * (((-1 : ℚ) ^ (d - (k + 1)) * (Nat.choose (2 * d) (d - (k + 1)) : ℚ)) * h (k + 1)) +
      (-1 : ℚ) ^ d * (((-1 : ℚ) ^ (d + 1 + k) * (Nat.choose (2 * d) (d - (k + 1)) : ℚ)) * h (k + 1))
        = ((-1 : ℚ) ^ d * (-1 : ℚ) ^ (d - (k + 1))) * (Nat.choose (2 * d) (d - (k + 1)) : ℚ) * h (k + 1) +
          ((-1 : ℚ) ^ d * (-1 : ℚ) ^ (d + 1 + k)) * (Nat.choose (2 * d) (d - (k + 1)) : ℚ) * h (k + 1) := by ring
      _ = _ := by rw [hp1, hp2]; ring
  simp only [Fin.val_zero]
  linarith

/-- Total `L₁` norm of `orDualW d` equals `2 ^ (2 * d)`. -/
theorem sum_abs_orDualW (d : Nat) :
    (∑ j : Fin (d + 1), |orDualW d j|) = (2 ^ (2 * d) : ℚ) := by
  have h1 : ∀ j : Fin (d + 1), |orDualW d j| =
      if j.val = 0 then (Nat.choose (2 * d) d : ℚ) else 2 * (Nat.choose (2 * d) (d - j.val) : ℚ) := by
    intro j
    rw [orDualW, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    split_ifs
    · exact abs_of_nonneg (Nat.cast_nonneg _)
    · exact abs_of_nonneg (by positivity)
  simp_rw [h1]
  have hbin : (∑ i ∈ Finset.range (2 * d + 1), (Nat.choose (2 * d) i : ℚ)) = (2 ^ (2 * d) : ℚ) := by
    have h := add_pow (1 : ℚ) (1 : ℚ) (2 * d)
    norm_num at h
    exact h.symm
  rw [← hbin]
  have hsplit : Finset.range (2 * d + 1) =
      Finset.range d ∪ ({d} ∪ (Finset.range d).image (fun k => d + 1 + k)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
    constructor
    · intro hi
      by_cases hlt : i < d
      · exact Or.inl hlt
      · by_cases heq : i = d
        · exact Or.inr (Or.inl heq)
        · exact Or.inr (Or.inr ⟨i - d - 1, by omega, by omega⟩)
    · rintro (h1 | rfl | ⟨k, hk, rfl⟩) <;> omega
  have hdisj1 : Disjoint (Finset.range d) ({d} ∪ (Finset.range d).image (fun k => d + 1 + k)) := by
    rw [Finset.disjoint_left]
    intro i hi h2
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_range] at h2
    rcases h2 with rfl | ⟨k, _, rfl⟩ <;> omega
  have hdisj2 : Disjoint ({d} : Finset Nat) ((Finset.range d).image (fun k => d + 1 + k)) := by
    rw [Finset.disjoint_left]
    intro i hi h2
    simp only [Finset.mem_singleton] at hi; subst hi
    simp only [Finset.mem_image, Finset.mem_range] at h2
    rcases h2 with ⟨k, _, hk⟩; omega
  rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton,
    Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]
  have himg : (∑ i ∈ (Finset.range d).image (fun k => d + 1 + k), (Nat.choose (2 * d) i : ℚ)) =
      ∑ k ∈ Finset.range d, (Nat.choose (2 * d) (d - (k + 1)) : ℚ) := by
    rw [Finset.sum_image (fun a _ b _ hab => by omega)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have hsym : Nat.choose (2 * d) (d + 1 + k) = Nat.choose (2 * d) (d - (k + 1)) := by
      have hs := Nat.choose_symm (by omega : d + 1 + k ≤ 2 * d)
      have h2 : 2 * d - (d + 1 + k) = d - (k + 1) := by omega
      rw [h2] at hs
      exact hs.symm
    rw [hsym]
  have hleft : (∑ i ∈ Finset.range d, (Nat.choose (2 * d) i : ℚ)) =
      ∑ k ∈ Finset.range d, (Nat.choose (2 * d) (d - (k + 1)) : ℚ) := by
    refine Finset.sum_bij (fun i _ => d - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_range] at ha hb; omega
    · intro k hk; simp only [Finset.mem_range] at hk
      exact ⟨d - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi; simp only [Finset.mem_range] at hi
      have : d - (d - 1 - i + 1) = i := by omega
      rw [this]
  rw [himg, hleft, ← Fin.sum_univ_eq_sum_range, ← Finset.mul_sum]
  ring

/-- `orDualW d` is orthogonal to every monomial `j ↦ (j^2)^r` with `r < d`. -/
theorem orDualW_orth_pow (d r : Nat) (hr : r < d) :
    (∑ j : Fin (d + 1), orDualW d j * ((j.val ^ 2 : Nat) : ℚ) ^ r) = 0 := by
  have heq := sum_orDualW_eq_finDiff d (fun t => ((t ^ 2 : Nat) : ℚ) ^ r)
  rw [heq]
  suffices hinner : (∑ i ∈ Finset.range (2 * d + 1),
      ((-1 : ℚ) ^ i * (Nat.choose (2 * d) i : ℚ)) *
        (((if i ≤ d then d - i else i - d) ^ 2 : Nat) : ℚ) ^ r) = 0 by
    rw [hinner, mul_zero]
  have hsq : ∀ i : Nat,
      ((((if i ≤ d then d - i else i - d) ^ 2 : Nat) : ℚ) ^ r) =
      ((i : ℚ) - (d : ℚ)) ^ (2 * r) := by
    intro i
    have h1 : (((if i ≤ d then d - i else i - d) : Nat) : ℚ) ^ 2 = ((i : ℚ) - (d : ℚ)) ^ 2 := by
      split_ifs with hle
      · rw [Nat.cast_sub hle]; ring
      · have hle' : d ≤ i := by omega
        rw [Nat.cast_sub hle']
    rw [Nat.cast_pow, h1, ← pow_mul]
  simp_rw [hsq]
  have hexp : ∀ i : Nat, ((i : ℚ) - (d : ℚ)) ^ (2 * r) =
      ∑ k ∈ Finset.range (2 * r + 1),
        ((Nat.choose (2 * r) k : ℚ) * (-(d : ℚ)) ^ (2 * r - k)) * (i : ℚ) ^ k := by
    intro i
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hkd : k < 2 * d := by have := Finset.mem_range.mp hk; omega
  have hpull : (∑ i ∈ Finset.range (2 * d + 1),
      ((-1 : ℚ) ^ i * (Nat.choose (2 * d) i : ℚ)) *
        (((Nat.choose (2 * r) k : ℚ) * (-(d : ℚ)) ^ (2 * r - k)) * (i : ℚ) ^ k)) =
      ((Nat.choose (2 * r) k : ℚ) * (-(d : ℚ)) ^ (2 * r - k)) *
        ∑ i ∈ Finset.range (2 * d + 1),
          ((-1 : ℚ) ^ i * (Nat.choose (2 * d) i : ℚ)) * (i : ℚ) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hpull, finDiff_pow_eq_zero (2 * d) k hkd, mul_zero]

/-- `orDualW d` is orthogonal to every falling factorial `j ↦ Nat.descFactorial (j^2) s` with
`s < d`. -/
theorem orDualW_orth_descFactorial (d : Nat) :
    ∀ (s : Nat), s < d →
      (∑ j : Fin (d + 1), orDualW d j * (Nat.descFactorial (j.val ^ 2) s : ℚ)) = 0 := by
  have hpoly : ∀ (s : Nat),
      ∃ c : Fin (s + 1) → ℚ, ∀ y : Nat,
        (Nat.descFactorial y s : ℚ) = ∑ r : Fin (s + 1), c r * (y : ℚ) ^ r.val := by
    intro s
    induction s with
    | zero =>
        refine ⟨fun _ => 1, fun y => by simp⟩
    | succ s ih =>
        obtain ⟨c, hc⟩ := ih
        let c' : Fin (s + 2) → ℚ := fun r =>
          (if h : r.val = 0 then 0 else c ⟨r.val - 1, by omega⟩) -
          (if h : r.val ≤ s then (s : ℚ) * c ⟨r.val, by omega⟩ else 0)
        refine ⟨c', fun y => ?_⟩
        have hstep : (Nat.descFactorial y (s + 1) : ℚ) =
            ((y : ℚ) - (s : ℚ)) * (Nat.descFactorial y s : ℚ) := by
          by_cases hys : s ≤ y
          · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hys]
          · have h0 : y < s := by omega
            have h1 : Nat.descFactorial y s = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr h0
            have h2 : Nat.descFactorial y (s + 1) = 0 :=
              Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
            simp [h1, h2]
        rw [hstep, hc y, sub_mul, Finset.mul_sum, Finset.mul_sum]
        have hsum1 : (∑ r : Fin (s + 1), (y : ℚ) * (c r * (y : ℚ) ^ r.val)) =
            ∑ r : Fin (s + 2),
              (if h : r.val = 0 then (0 : ℚ) else c ⟨r.val - 1, by omega⟩) * (y : ℚ) ^ r.val := by
          conv_rhs => rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, ↓reduceDIte, zero_mul, zero_add, Fin.val_succ,
            Nat.succ_ne_zero, Nat.add_sub_cancel]
          refine Finset.sum_congr rfl fun r _ => by rw [pow_succ]; ring
        have hsum2 : (∑ r : Fin (s + 1), (s : ℚ) * (c r * (y : ℚ) ^ r.val)) =
            ∑ r : Fin (s + 2),
              (if h : r.val ≤ s then (s : ℚ) * c ⟨r.val, by omega⟩ else 0) * (y : ℚ) ^ r.val := by
          conv_rhs => rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, Nat.not_succ_le_self, ↓reduceDIte, zero_mul,
            add_zero]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hr : r.val ≤ s := Nat.le_of_lt_succ r.isLt
          simp only [hr, ↓reduceDIte]
          ring
        rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => by simp only [c']; ring
  intro s hs
  obtain ⟨c, hc⟩ := hpoly s
  simp_rw [hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hr : r.val < d := by omega
  have hpull : (∑ j : Fin (d + 1), orDualW d j * (c r * ((j.val ^ 2 : Nat) : ℚ) ^ r.val)) =
      c r * ∑ j : Fin (d + 1), orDualW d j * ((j.val ^ 2 : Nat) : ℚ) ^ r.val := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hpull, orDualW_orth_pow d r.val hr, mul_zero]

/-- Exact correlation of `orDualW d` with `sgn (OR)` equals `2 * C(2 * d, d)`. -/
theorem orDualW_corr_or {d : Nat} (hd : 1 ≤ d) :
    (∑ j : Fin (d + 1), orDualW d j * (if j.val = 0 then (1 : ℚ) else -1)) =
      2 * (Nat.choose (2 * d) d : ℚ) := by
  have hzero : (∑ j : Fin (d + 1), orDualW d j) = 0 := by
    have h := orDualW_orth_pow d 0 hd
    simpa using h
  rw [Fin.sum_univ_succ] at hzero ⊢
  simp only [Fin.val_zero, ↓reduceIte, mul_one, Fin.val_succ, Nat.succ_ne_zero, mul_neg,
    Finset.sum_neg_distrib]
  have h0 : orDualW d 0 = (Nat.choose (2 * d) d : ℚ) := by simp [orDualW]
  linarith

/-- Hamming weight of a Boolean vector `z : Fin m → Bool`. -/
def hammingWeight {m : Nat} (z : Fin m → Bool) : Nat :=
  (Finset.univ.filter (fun r : Fin m => z r = true)).card

/-- Boolean `OR` of a vector `z : Fin m → Bool`. -/
def orBool {m : Nat} (z : Fin m → Bool) : Bool :=
  decide (∃ r : Fin m, z r = true)

/-- `orBool z = false` iff `hammingWeight z = 0`. -/
theorem orBool_eq_false_iff_weight_zero {m : Nat} (z : Fin m → Bool) :
    orBool z = false ↔ hammingWeight z = 0 := by
  simp only [orBool, hammingWeight, decide_eq_false_iff_not, not_exists, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]

/-- Walsh character `χ_S(z) = ∏ r ∈ S, sgn (z r)`. -/
def walshChi {m : Nat} (S : Finset (Fin m)) (z : Fin m → Bool) : Int :=
  ∏ r ∈ S, sgn (z r)

/-- Exact Fourier inversion identity on `{0, 1}^m`:
`∑_{S : Finset (Fin m)} χ_S(z) * χ_S(z') = if z = z' then 2 ^ m else 0`. -/
theorem sum_walshChi_mul {m : Nat} (z z' : Fin m → Bool) :
    (∑ S : Finset (Fin m), walshChi S z * walshChi S z') =
      if z = z' then (2 ^ m : Int) else 0 := by
  have hprod : (∑ S : Finset (Fin m), walshChi S z * walshChi S z') =
      ∏ r : Fin m, (1 + sgn (z r) * sgn (z' r)) := by
    rw [Finset.prod_one_add]
    have huniv : (Finset.univ : Finset (Fin m)).powerset = Finset.univ := by
      ext S; simp
    rw [huniv]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp [walshChi, Finset.prod_mul_distrib]
  rw [hprod]
  by_cases heq : z = z'
  · subst heq
    simp [sgn_mul_self]
  · simp only [heq, ↓reduceIte]
    have hex : ∃ r : Fin m, z r ≠ z' r := by
      by_contra h; push Not at h; exact heq (funext h)
    obtain ⟨r₀, hr₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
    cases hz : z r₀ <;> cases hz' : z' r₀ <;> simp_all [sgn]

/-- Exact Boolean-cube Fourier expansion for any rational function `ψ : (Fin m → Bool) → ℚ`. -/
theorem fourier_expansion_rat {m : Nat} (ψ : (Fin m → Bool) → ℚ) (z : Fin m → Bool) :
    (2 ^ m : ℚ) * ψ z =
      ∑ S : Finset (Fin m),
        (∑ z' : Fin m → Bool, ψ z' * (walshChi S z' : ℚ)) * (walshChi S z : ℚ) := by
  have h1 : (∑ S : Finset (Fin m),
      (∑ z' : Fin m → Bool, ψ z' * (walshChi S z' : ℚ)) * (walshChi S z : ℚ)) =
      ∑ z' : Fin m → Bool, ψ z' *
        ((∑ S : Finset (Fin m), walshChi S z' * walshChi S z : Int) : ℚ) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => by push_cast; ring
  rw [h1]
  have h2 : ∀ z' : Fin m → Bool,
      ψ z' * ((∑ S : Finset (Fin m), walshChi S z' * walshChi S z : Int) : ℚ) =
      if z' = z then (2 ^ m : ℚ) * ψ z else 0 := by
    intro z'
    rw [sum_walshChi_mul z' z]
    split_ifs with h
    · subst h; push_cast; ring
    · simp
  simp_rw [h2]
  simp

/-- Counting Boolean vectors `z : Fin m → Bool` of Hamming weight `t` that are `true` on every
coordinate in `T : Finset (Fin m)`. -/
theorem card_weight_superset {m : Nat} (T : Finset (Fin m)) (t : Nat) :
    (Finset.univ.filter (fun z : Fin m → Bool =>
      hammingWeight z = t ∧ ∀ r ∈ T, z r = true)).card =
      if t < T.card then 0 else Nat.choose (m - T.card) (t - T.card) := by
  let e : (Fin m → Bool) ≃ Finset (Fin m) :=
    { toFun := fun z => Finset.univ.filter (fun r => z r = true)
      invFun := fun A r => decide (r ∈ A)
      left_inv := fun z => funext fun r => by cases h : z r <;> simp [h]
      right_inv := fun A => by ext r; simp }
  have hbij : (Finset.univ.filter (fun z : Fin m → Bool =>
      hammingWeight z = t ∧ ∀ r ∈ T, z r = true)).card =
      (Finset.univ.filter (fun A : Finset (Fin m) => A.card = t ∧ T ⊆ A)).card := by
    refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      refine ⟨hz.1, fun r hr => ?_⟩
      simp [e, hz.2 r hr]
    · intro z₁ _ z₂ _ h; exact e.injective h
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      refine ⟨e.symm A, ?_, e.apply_symm_apply A⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · have hcard : (Finset.univ.filter (fun r : Fin m => e.symm A r = true)) = A := by
          ext r; simp [e]
        dsimp only [hammingWeight]; rw [hcard]; exact hA.1
      · intro r hr; simp [e, hA.2 hr]
  rw [hbij]
  by_cases hlt : t < T.card
  · simp only [hlt, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro A _ ⟨hc, hsub⟩
    have := Finset.card_le_card hsub
    omega
  · simp only [hlt, ↓reduceIte]
    have hcomp : (Finset.univ.filter (fun A : Finset (Fin m) => A.card = t ∧ T ⊆ A)).card =
        (Finset.powersetCard (t - T.card) (Finset.univ \ T)).card := by
      refine Finset.card_bij (fun A _ => A \ T) ?_ ?_ ?_
      · intro A hA
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
        rw [Finset.mem_powersetCard]
        refine ⟨fun x hx => ?_, ?_⟩
        · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
          exact hx.2
        · rw [Finset.card_sdiff_of_subset hA.2, hA.1]
      · intro A₁ hA₁ A₂ hA₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA₁ hA₂
        rw [← Finset.sdiff_union_of_subset hA₁.2, ← Finset.sdiff_union_of_subset hA₂.2, heq]
      · intro B hB
        rw [Finset.mem_powersetCard] at hB
        have hdisj : Disjoint B T := by
          rw [Finset.disjoint_left]
          intro x hx
          exact (Finset.mem_sdiff.mp (hB.1 hx)).2
        refine ⟨B ∪ T, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by rw [Finset.card_union_of_disjoint hdisj, hB.2]; omega, Finset.subset_union_right⟩
        · rw [Finset.union_sdiff_cancel_right hdisj]
    rw [hcomp, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ T),
      Finset.card_univ, Fintype.card_fin]

/-- Exact falling-factorial / binomial ratio identity:
`(if t < s then 0 else C(m - s, t - s)) * descFactorial m s = C(m, t) * descFactorial t s`. -/
theorem choose_sub_mul_descFactorial (m s t : Nat) (hs : s ≤ m) (ht : t ≤ m) :
    (if t < s then 0 else Nat.choose (m - s) (t - s)) * Nat.descFactorial m s =
      Nat.choose m t * Nat.descFactorial t s := by
  by_cases hlt : t < s
  · simp [hlt, Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
  · simp only [hlt, ↓reduceIte]
    have hst : s ≤ t := by omega
    have h1 := Nat.choose_mul_factorial_mul_factorial ht
    have h2 := Nat.choose_mul_factorial_mul_factorial (show t - s ≤ m - s by omega)
    have h3 := Nat.factorial_mul_descFactorial hs
    have h4 := Nat.factorial_mul_descFactorial hst
    have hsub : m - s - (t - s) = m - t := by omega
    rw [hsub] at h2
    have hpos : 0 < (m - s).factorial * (t - s).factorial * (m - t).factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc
      (m - s).choose (t - s) * m.descFactorial s *
          ((m - s).factorial * (t - s).factorial * (m - t).factorial)
        = ((m - s).choose (t - s) * (t - s).factorial * (m - t).factorial) *
            ((m - s).factorial * m.descFactorial s) := by ring
      _ = (m - s).factorial * m.factorial := by rw [h2, h3]
      _ = (m - s).factorial * (m.choose t * t.factorial * (m - t).factorial) := by rw [← h1]
      _ = (m - s).factorial * (m.choose t * ((t - s).factorial * t.descFactorial s) *
            (m - t).factorial) := by rw [← h4]
      _ = m.choose t * t.descFactorial s *
            ((m - s).factorial * (t - s).factorial * (m - t).factorial) := by ring

/-- The Boolean-cube dual function `orDualFn d` on `{0, 1}^{d^2}`: distributes weight `orDualW d j`
uniformly across all strings of Hamming weight `j^2`. -/
def orDualFn (d : Nat) (z : Fin (d ^ 2) → Bool) : ℚ :=
  (∑ j : Fin (d + 1), if hammingWeight z = j.val ^ 2 then orDualW d j else 0) /
    (Nat.choose (d ^ 2) (hammingWeight z) : ℚ)

/-- Total `L₁` norm of `orDualFn d` on `{0, 1}^{d^2}` equals `2 ^ (2 * d)`. -/
theorem sum_abs_orDualFn (d : Nat) :
    (∑ z : Fin (d ^ 2) → Bool, |orDualFn d z|) = (2 ^ (2 * d) : ℚ) := by
  have hcard_w : ∀ t : Nat,
      (Finset.univ.filter (fun z : Fin (d ^ 2) → Bool => hammingWeight z = t)).card =
        Nat.choose (d ^ 2) t := by
    intro t
    have h := card_weight_superset (m := d ^ 2) ∅ t
    simpa using h
  have h1 : ∀ z : Fin (d ^ 2) → Bool,
      |orDualFn d z| =
      ∑ j : Fin (d + 1),
        if hammingWeight z = j.val ^ 2 then
          |orDualW d j| / (Nat.choose (d ^ 2) (j.val ^ 2) : ℚ)
        else 0 := by
    intro z
    rw [orDualFn, abs_div,
      abs_of_nonneg (a := (Nat.choose (d ^ 2) (hammingWeight z) : ℚ)) (Nat.cast_nonneg _)]
    by_cases hex : ∃ j : Fin (d + 1), hammingWeight z = j.val ^ 2
    · obtain ⟨j₀, hj₀⟩ := hex
      have huniq : ∀ j : Fin (d + 1), hammingWeight z = j.val ^ 2 → j = j₀ := fun j hj => by
        have hsq : j.val ^ 2 = j₀.val ^ 2 := hj.symm.trans hj₀
        have heq : j.val = j₀.val := by nlinarith
        exact Fin.ext heq
      rw [Finset.sum_eq_single j₀
            (fun j _ hne => by simp only [show ¬hammingWeight z = j.val ^ 2 from fun h => hne (huniq j h), ↓reduceIte])
            (fun h => absurd (Finset.mem_univ j₀) h)]
      rw [Finset.sum_eq_single j₀
            (fun j _ hne => by simp only [show ¬hammingWeight z = j.val ^ 2 from fun h => hne (huniq j h), ↓reduceIte])
            (fun h => absurd (Finset.mem_univ j₀) h)]
      simp [hj₀]
    · push Not at hex
      simp [hex]
  simp_rw [h1]
  rw [Finset.sum_comm]
  rw [← sum_abs_orDualW d]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_w]
  have hle : j.val ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt_succ j.isLt) 2
  have hpos : (Nat.choose (d ^ 2) (j.val ^ 2) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hle))
  field_simp [hpos]

/-- Exact correlation of `orDualFn d` with `sgn (orBool z)` equals `2 * C(2 * d, d)`. -/
theorem orDualFn_corr_or {d : Nat} (hd : 1 ≤ d) :
    (∑ z : Fin (d ^ 2) → Bool, orDualFn d z * (sgn (orBool z) : ℚ)) =
      2 * (Nat.choose (2 * d) d : ℚ) := by
  have hcard_w : ∀ t : Nat,
      (Finset.univ.filter (fun z : Fin (d ^ 2) → Bool => hammingWeight z = t)).card =
        Nat.choose (d ^ 2) t := fun t => by simpa using card_weight_superset (m := d ^ 2) ∅ t
  have h1 : ∀ z : Fin (d ^ 2) → Bool,
      orDualFn d z * (sgn (orBool z) : ℚ) =
      ∑ j : Fin (d + 1),
        if hammingWeight z = j.val ^ 2 then
          (orDualW d j * (if j.val = 0 then (1 : ℚ) else -1)) /
            (Nat.choose (d ^ 2) (j.val ^ 2) : ℚ)
        else 0 := by
    intro z
    rw [orDualFn, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hz : hammingWeight z = j.val ^ 2
    · by_cases hj : j.val = 0
      · have hw : hammingWeight z = 0 := by rw [hz, hj]; simp
        have hor : orBool z = false := (orBool_eq_false_iff_weight_zero z).mpr hw
        simp [hz, hj, hor, sgn]
      · have hw : hammingWeight z ≠ 0 := by rw [hz]; exact pow_ne_zero 2 hj
        have hor : orBool z = true := by
          cases h : orBool z
          · exact absurd ((orBool_eq_false_iff_weight_zero z).mp h) hw
          · rfl
        simp [hz, hj, hor, sgn]
    · simp [hz]
  simp_rw [h1]
  rw [Finset.sum_comm, ← orDualW_corr_or hd]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_w]
  have hle : j.val ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt_succ j.isLt) 2
  have hpos : (Nat.choose (d ^ 2) (j.val ^ 2) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hle))
  field_simp [hpos]

/-- Every Walsh-Fourier coefficient of `orDualFn d` at degree `< d` vanishes identically. -/
theorem orDualFn_fourier_zero {d : Nat} (hd : 1 ≤ d) (S : Finset (Fin (d ^ 2)))
    (hS : S.card < d) :
    (∑ z : Fin (d ^ 2) → Bool, orDualFn d z * (walshChi S z : ℚ)) = 0 := by
  have hmon : ∀ T : Finset (Fin (d ^ 2)), T.card < d →
      (∑ z : Fin (d ^ 2) → Bool,
        orDualFn d z * (if ∀ r ∈ T, z r = true then (1 : ℚ) else 0)) = 0 := by
    intro T hT
    have hTle : T.card ≤ d ^ 2 := by nlinarith
    have hdesc_pos : (Nat.descFactorial (d ^ 2) T.card : ℚ) ≠ 0 := by
      apply Nat.cast_ne_zero.mpr
      exact Nat.ne_of_gt (Nat.descFactorial_pos.mpr hTle)
    have h1 : ∀ z : Fin (d ^ 2) → Bool,
        orDualFn d z * (if ∀ r ∈ T, z r = true then (1 : ℚ) else 0) =
        ∑ j : Fin (d + 1),
          if hammingWeight z = j.val ^ 2 ∧ ∀ r ∈ T, z r = true then
            orDualW d j / (Nat.choose (d ^ 2) (j.val ^ 2) : ℚ)
          else 0 := by
      intro z
      rw [orDualFn, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp_all
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin (d + 1),
        (∑ z : Fin (d ^ 2) → Bool,
          if hammingWeight z = j.val ^ 2 ∧ ∀ r ∈ T, z r = true then
            orDualW d j / (Nat.choose (d ^ 2) (j.val ^ 2) : ℚ)
          else 0) =
        (orDualW d j * (Nat.descFactorial (j.val ^ 2) T.card : ℚ)) /
          (Nat.descFactorial (d ^ 2) T.card : ℚ) := by
      intro j
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_weight_superset]
      have hjle : j.val ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt_succ j.isLt) 2
      have hch_pos : (Nat.choose (d ^ 2) (j.val ^ 2) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hjle))
      have hid : ((if j.val ^ 2 < T.card then 0 else Nat.choose (d ^ 2 - T.card) (j.val ^ 2 - T.card) : Nat) : ℚ) *
            (Nat.descFactorial (d ^ 2) T.card : ℚ) =
          (Nat.choose (d ^ 2) (j.val ^ 2) : ℚ) * (Nat.descFactorial (j.val ^ 2) T.card : ℚ) := by
        exact_mod_cast choose_sub_mul_descFactorial (d ^ 2) T.card (j.val ^ 2) hTle hjle
      field_simp [hch_pos, hdesc_pos]
      calc
        ((if j.val ^ 2 < T.card then 0 else (d ^ 2 - T.card).choose (j.val ^ 2 - T.card) : Nat) : ℚ) *
            orDualW d j * (Nat.descFactorial (d ^ 2) T.card : ℚ)
          = orDualW d j *
              (((if j.val ^ 2 < T.card then 0 else (d ^ 2 - T.card).choose (j.val ^ 2 - T.card) : Nat) : ℚ) *
                (Nat.descFactorial (d ^ 2) T.card : ℚ)) := by ring
        _ = orDualW d j * ((Nat.choose (d ^ 2) (j.val ^ 2) : ℚ) *
              (Nat.descFactorial (j.val ^ 2) T.card : ℚ)) := by rw [hid]
        _ = _ := by ring
    simp_rw [hterm]
    rw [← Finset.sum_div, orDualW_orth_descFactorial d T.card hT, zero_div]
  have hchi : ∀ z : Fin (d ^ 2) → Bool,
      (walshChi S z : ℚ) =
        ∑ T ∈ S.powerset, (-2 : ℚ) ^ T.card * (if ∀ r ∈ T, z r = true then (1 : ℚ) else 0) := by
    intro z
    have hsgn : ∀ r : Fin (d ^ 2), (sgn (z r) : ℚ) = 1 + (-2 : ℚ) * (if z r = true then 1 else 0) := by
      intro r; cases z r <;> simp [sgn]; norm_num
    rw [walshChi, Int.cast_prod]
    simp_rw [hsgn]
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    congr 1
    by_cases hall : ∀ r ∈ T, z r = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
      exact Finset.prod_eq_one fun r hr => by simp [hall r hr]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]
      push Not at hall
      obtain ⟨r₀, hr₀, hzr₀⟩ := hall
      exact Finset.prod_eq_zero hr₀ (by simp [hzr₀])
  simp_rw [hchi, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun T hT => ?_
  have hTlt : T.card < d :=
    lt_of_le_of_lt (Finset.card_le_card (Finset.mem_powerset.mp hT)) hS
  have hpull : (∑ z : Fin (d ^ 2) → Bool,
      orDualFn d z * ((-2 : ℚ) ^ T.card * (if ∀ r ∈ T, z r = true then (1 : ℚ) else 0))) =
      (-2 : ℚ) ^ T.card *
        ∑ z : Fin (d ^ 2) → Bool, orDualFn d z * (if ∀ r ∈ T, z r = true then (1 : ℚ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [hpull, hmon T hTlt, mul_zero]

/-- Every Walsh-Fourier coefficient of `orDualFn d` has magnitude at most `2 ^ (2 * d)`. -/
theorem orDualFn_fourier_abs_le (d : Nat) (S : Finset (Fin (d ^ 2))) :
    |∑ z : Fin (d ^ 2) → Bool, orDualFn d z * (walshChi S z : ℚ)| ≤ (2 ^ (2 * d) : ℚ) := by
  calc
    |∑ z : Fin (d ^ 2) → Bool, orDualFn d z * (walshChi S z : ℚ)|
      ≤ ∑ z : Fin (d ^ 2) → Bool, |orDualFn d z * (walshChi S z : ℚ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z : Fin (d ^ 2) → Bool, |orDualFn d z| := by
        refine Finset.sum_congr rfl fun z _ => ?_
        have hchi : |(walshChi S z : ℚ)| = 1 := by
          rw [walshChi, Int.cast_prod, Finset.abs_prod]
          exact Finset.prod_eq_one fun r _ => abs_sgn_rat (z r)
        rw [abs_mul, hchi, mul_one]
    _ = (2 ^ (2 * d) : ℚ) := sum_abs_orDualFn d

/-- Coordinate spaces of the `(m_p + 1)`-party `m`-block indexing gadget with alphabet `Fin L`:
party `0` holds `m` Boolean tables `(Fin m_p → Fin L) → Bool`, and parties `1, ..., m_p` hold
index vectors `Fin m → Fin L`. -/
abbrev IndX (m_p m L : Nat) : Fin (m_p + 1) → Type :=
  Fin.cases (Fin m → ((Fin m_p → Fin L) → Bool)) (fun _ => Fin m → Fin L)

/-- `Fintype` instances on `IndX m_p m L`. -/
instance instFintypeIndX (m_p m L : Nat) (j : Fin (m_p + 1)) : Fintype (IndX m_p m L j) :=
  Fin.cases (motive := fun i => Fintype (IndX m_p m L i))
    inferInstance (fun _ => inferInstance) j

/-- Evaluate the `(m_p + 1)`-party indexing gadget at input `x`: returns the `m`-bit vector
`r ↦ M r (fun j => p j r)`. -/
def indEval {m_p m L : Nat} (x : NOFDomain (m_p + 1) (IndX m_p m L)) : Fin m → Bool :=
  fun r => x 0 r (fun j => x j.succ r)

/-- Exact evaluation of `indEval` on a `Fin.cases` input `M, u`. -/
private theorem indEval_mkInd {m_p m L : Nat}
    (M : Fin m → ((Fin m_p → Fin L) → Bool)) (u : Fin m_p → Fin m → Fin L) (r : Fin m) :
    indEval (Fin.cases (motive := IndX m_p m L) M u) r = M r (fun j => u j r) := by
  dsimp only [indEval]
  have h0 : Fin.cases (motive := IndX m_p m L) M u 0 = M := Fin.cases_zero
  have hs : ∀ j : Fin m_p, Fin.cases (motive := IndX m_p m L) M u j.succ = u j :=
    fun j => Fin.cases_succ j
  rw [h0]
  simp_rw [hs]

/-- Explicit equivalence splitting `NOFDomain (m_p + 1) (IndX m_p m L)` into tables and pointers. -/
private def indDomainEquiv (m_p m L : Nat) :
    NOFDomain (m_p + 1) (IndX m_p m L) ≃
      (Fin m → ((Fin m_p → Fin L) → Bool)) × (Fin m_p → (Fin m → Fin L)) :=
  let hT0 : IndX m_p m L 0 = (Fin m → ((Fin m_p → Fin L) → Bool)) := Fin.cases_zero
  let hUs : ∀ j : Fin m_p, IndX m_p m L j.succ = (Fin m → Fin L) := fun j => Fin.cases_succ j
  { toFun := fun x => (cast hT0 (x 0), fun j => cast (hUs j) (x j.succ))
    invFun := fun p => Fin.cases (motive := IndX m_p m L) p.1 p.2
    left_inv := fun x => funext fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · have h0 : Fin.cases (motive := IndX m_p m L) (cast hT0 (x 0))
            (fun j => cast (hUs j) (x j.succ)) 0 = cast hT0 (x 0) := Fin.cases_zero
        exact eq_of_heq ((heq_of_eq h0).trans (cast_heq hT0 (x 0)))
      · have hs : Fin.cases (motive := IndX m_p m L) (cast hT0 (x 0))
            (fun j => cast (hUs j) (x j.succ)) j.succ = cast (hUs j) (x j.succ) := Fin.cases_succ j
        exact eq_of_heq ((heq_of_eq hs).trans (cast_heq (hUs j) (x j.succ)))
    right_inv := fun ⟨M, u⟩ => Prod.ext
      (by
        have h0 : Fin.cases (motive := IndX m_p m L) M u 0 = M := Fin.cases_zero
        exact eq_of_heq ((cast_heq hT0 _).trans (heq_of_eq h0)))
      (funext fun j => by
        have hs : Fin.cases (motive := IndX m_p m L) M u j.succ = u j := Fin.cases_succ j
        exact eq_of_heq ((cast_heq (hUs j) _).trans (heq_of_eq hs))) }

/-- Exact uniformity of `indEval`: for every fixed index tuple `u`, as the table `M` varies over
all Boolean tables, every output vector `z : Fin m → Bool` appears equally often. -/
theorem sum_indEval_eq_scaled (m_p m L : Nat) (F : (Fin m → Bool) → ℚ) :
    (∑ x : NOFDomain (m_p + 1) (IndX m_p m L), F (indEval x)) * (2 ^ m : ℚ) =
      (Fintype.card (NOFDomain (m_p + 1) (IndX m_p m L)) : ℚ) *
        ∑ z : Fin m → Bool, F z := by
  let T := Fin m → ((Fin m_p → Fin L) → Bool)
  let U := Fin m_p → (Fin m → Fin L)
  let eInd := indDomainEquiv m_p m L
  have hsplit : (∑ x : NOFDomain (m_p + 1) (IndX m_p m L), F (indEval x)) =
      ∑ u : U, ∑ M : T, F (fun r => M r (fun j => u j r)) := by
    have h1 := Fintype.sum_equiv eInd (fun x => F (indEval x))
      (fun p : T × U => F (fun r => p.1 r (fun j => p.2 j r)))
      (fun x => by
        have hx := eInd.left_inv x
        conv_lhs => rw [← hx]
        dsimp only [eInd, indDomainEquiv, Equiv.coe_fn_mk]
        congr 1)
    rw [h1, Fintype.sum_prod_type, Finset.sum_comm]
  have hcard_split : Fintype.card (NOFDomain (m_p + 1) (IndX m_p m L)) =
      Fintype.card U * Fintype.card T := by
    rw [Fintype.card_congr eInd, Fintype.card_prod, Nat.mul_comm]
  rw [hsplit, hcard_split, Nat.cast_mul, Finset.sum_mul, mul_assoc]
  have hconst : ∀ u : U,
      (∑ M : T, F (fun r => M r (fun j => u j r))) * (2 ^ m : ℚ) =
      (Fintype.card T : ℚ) * ∑ z : Fin m → Bool, F z := by
    intro u
    let sel (r : Fin m) : Fin m_p → Fin L := fun j => u j r
    let Rest := ∀ r : Fin m, { v : Fin m_p → Fin L // v ≠ sel r } → Bool
    let eT : T ≃ (Fin m → Bool) × Rest :=
      { toFun := fun M => (fun r => M r (sel r), fun r v => M r v.1)
        invFun := fun p r v => if h : v = sel r then p.1 r else p.2 r ⟨v, h⟩
        left_inv := fun M => by
          funext r v
          by_cases h : v = sel r
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨z, R⟩ => by
          refine Prod.ext (funext fun r => by simp) (funext fun r => funext fun v => by simp [v.2]) }
    have hsumM : (∑ M : T, F (fun r => M r (sel r))) =
        (Fintype.card Rest : ℚ) * ∑ z : Fin m → Bool, F z := by
      have heq := Fintype.sum_equiv eT (fun M : T => F (fun r => M r (sel r)))
        (fun p : (Fin m → Bool) × Rest => F p.1) (fun _ => rfl)
      rw [heq, Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have hcardT : Fintype.card T = 2 ^ m * Fintype.card Rest := by
      rw [Fintype.card_congr eT, Fintype.card_prod]
      simp
    rw [hsumM, hcardT, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  simp_rw [hconst]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- Counting pairs `(u₀, u₁)` in `(Fin m_p → Fin m → Fin L)` that have a collision on every
coordinate `r ∈ S`. -/
theorem card_ind_collision_pairs_le (m_p m L : Nat) (S : Finset (Fin m)) :
    (Finset.univ.filter (fun p : (Fin m_p → Fin m → Fin L) × (Fin m_p → Fin m → Fin L) =>
      ∀ r ∈ S, ∃ j : Fin m_p, p.1 j r = p.2 j r)).card * L ^ S.card ≤
      ((L ^ m) ^ m_p) ^ 2 * m_p ^ S.card := by
  let e : (Fin m_p → Fin m → Fin L) × (Fin m_p → Fin m → Fin L) ≃
      (Fin m → (Fin m_p → Fin L) × (Fin m_p → Fin L)) :=
    { toFun := fun p r => (fun j => p.1 j r, fun j => p.2 j r)
      invFun := fun q => (fun j r => (q r).1 j, fun j r => (q r).2 j)
      left_inv := fun ⟨u₀, u₁⟩ => rfl
      right_inv := fun q => rfl }
  have hbij : (Finset.univ.filter (fun p : (Fin m_p → Fin m → Fin L) × (Fin m_p → Fin m → Fin L) =>
      ∀ r ∈ S, ∃ j : Fin m_p, p.1 j r = p.2 j r)).card =
      (Finset.univ.filter (fun q : Fin m → (Fin m_p → Fin L) × (Fin m_p → Fin L) =>
        ∀ r : Fin m, r ∈ S → ∃ j : Fin m_p, (q r).1 j = (q r).2 j)).card := by
    refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h; exact e.injective h
    · intro q hq
      refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq
  rw [hbij]
  let good : Finset ((Fin m_p → Fin L) × (Fin m_p → Fin L)) :=
    Finset.univ.filter (fun v => ∃ j : Fin m_p, v.1 j = v.2 j)
  let fiber (r : Fin m) : Finset ((Fin m_p → Fin L) × (Fin m_p → Fin L)) :=
    if r ∈ S then good else Finset.univ
  have hpi : (Finset.univ.filter (fun q : Fin m → (Fin m_p → Fin L) × (Fin m_p → Fin L) =>
      ∀ r : Fin m, r ∈ S → ∃ j : Fin m_p, (q r).1 j = (q r).2 j)) =
      Fintype.piFinset fiber := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, fiber, good]
    constructor
    · intro h r; split_ifs with hr
      · simp [h r hr]
      · exact Finset.mem_univ _
    · intro h r hr
      have := h r; simp [hr] at this; exact this
  rw [hpi, Fintype.card_piFinset]
  have hgood_le : good.card * L ≤ (L ^ m_p) ^ 2 * m_p := by
    have hunion : good ⊆ Finset.univ.biUnion (fun j : Fin m_p =>
        Finset.univ.filter (fun v : (Fin m_p → Fin L) × (Fin m_p → Fin L) => v.1 j = v.2 j)) := by
      intro v hv
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨j, hj⟩ := hv
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hj⟩⟩
    have hcard_j : ∀ j : Fin m_p,
        (Finset.univ.filter (fun v : (Fin m_p → Fin L) × (Fin m_p → Fin L) => v.1 j = v.2 j)).card * L =
        (L ^ m_p) ^ 2 := by
      intro j
      let ej : { v : (Fin m_p → Fin L) × (Fin m_p → Fin L) // v.1 j = v.2 j } × Fin L ≃
          (Fin m_p → Fin L) × (Fin m_p → Fin L) :=
        { toFun := fun p => (p.1.1.1, fun i => if i = j then p.2 else p.1.1.2 i)
          invFun := fun v => (⟨(v.1, fun i => if i = j then v.1 j else v.2 i), by simp⟩, v.2 j)
          left_inv := fun ⟨⟨⟨a, b⟩, hab⟩, c⟩ => by
            ext i
            · rfl
            · dsimp only; split_ifs with hi
              · subst hi; exact congrArg Fin.val hab
              · rfl
            · simp
          right_inv := fun ⟨a, b⟩ => by
            ext i
            · rfl
            · dsimp only; split_ifs with hi
              · subst hi; rfl
              · rfl }
      have hc := Fintype.card_congr ej
      simp only [Fintype.card_prod, Fintype.card_subtype, Fintype.card_fin, Fintype.card_fun] at hc
      simpa [sq] using hc
    calc
      good.card * L
        ≤ (Finset.univ.biUnion (fun j : Fin m_p =>
            Finset.univ.filter (fun v : (Fin m_p → Fin L) × (Fin m_p → Fin L) => v.1 j = v.2 j))).card * L :=
          Nat.mul_le_mul_right L (Finset.card_le_card hunion)
      _ ≤ (∑ j : Fin m_p, (Finset.univ.filter (fun v : (Fin m_p → Fin L) × (Fin m_p → Fin L) =>
            v.1 j = v.2 j)).card) * L :=
          Nat.mul_le_mul_right L Finset.card_biUnion_le
      _ = ∑ j : Fin m_p, (Finset.univ.filter (fun v : (Fin m_p → Fin L) × (Fin m_p → Fin L) =>
            v.1 j = v.2 j)).card * L := Finset.sum_mul _ _ _
      _ = ∑ _j : Fin m_p, (L ^ m_p) ^ 2 := Finset.sum_congr rfl fun j _ => hcard_j j
      _ = (L ^ m_p) ^ 2 * m_p := by simp [Nat.mul_comm]
  have hcardU : ((L ^ m) ^ m_p) ^ 2 = ∏ _r : Fin m, (L ^ m_p) ^ 2 := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
    congr 1; ring
  rw [hcardU]
  have hLprod : L ^ S.card = ∏ r : Fin m, if r ∈ S then L else 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 2; ext r; simp
  have hmprod : m_p ^ S.card = ∏ r : Fin m, if r ∈ S then m_p else 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 2; ext r; simp
  rw [hLprod, hmprod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun r _ => ?_
  by_cases hr : r ∈ S
  · simp only [fiber, hr, ↓reduceIte]
    exact hgood_le
  · simp only [fiber, hr, ↓reduceIte, Nat.mul_one, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fin, sq, le_refl]

/-- **Fourier-BNS Discrepancy Bound for `χ_S ∘ indEval` (`indGadget_walsh_bns_bound`):**
For every `S : Finset (Fin m)` and every `(m_p + 1)`-party cylinder intersection `C`:
`(|cylCorr (xorFinset S ∘ indEval) C|)^{2^{m_p}} · L^{|S|} ≤ |Ω|^{2^{m_p}} · m_p^{|S|}`. -/
theorem indGadget_walsh_bns_bound (m_p m L : Nat) (hL : 0 < L) (S : Finset (Fin m))
    (C : CylPred (m_p + 1) (IndX m_p m L)) :
    (cylCorr (fun x => xorFinset S (indEval x)) C).natAbs ^ (2 ^ m_p) * L ^ S.card ≤
      (Fintype.card (NOFDomain (m_p + 1) (IndX m_p m L))) ^ (2 ^ m_p) * m_p ^ S.card := by
  let T := Fin m → ((Fin m_p → Fin L) → Bool)
  let U := Fin m → Fin L
  let mkInd (M : T) (u : Fin m_p → U) : NOFDomain (m_p + 1) (IndX m_p m L) := Fin.cases M u
  have hbns := bns_box_norm_bound_at_zero m_p T U (fun x => xorFinset S (indEval x)) C
  have hinner : ∀ u₀ u₁ : Fin m_p → U,
      (∑ M : T, ∏ ε : Fin m_p → Bool,
        sgn (xorFinset S (indEval (mkInd M (fun i => if ε i then u₁ i else u₀ i))))).natAbs ≤
      if ∀ r ∈ S, ∃ j : Fin m_p, u₀ j r = u₁ j r then Fintype.card T else 0 := by
    intro u₀ u₁
    split_ifs with hcoll
    · calc
        _ ≤ ∑ M : T, (∏ ε : Fin m_p → Bool,
              sgn (xorFinset S (indEval (mkInd M (fun i => if ε i then u₁ i else u₀ i))))).natAbs :=
          natAbs_sum_le _ _
        _ = ∑ _M : T, 1 := by
            refine Finset.sum_congr rfl fun M _ => ?_
            have hp : ∀ (s : Finset (Fin m_p → Bool)) (g : (Fin m_p → Bool) → Int),
                (∀ a ∈ s, (g a).natAbs = 1) → (∏ a ∈ s, g a).natAbs = 1 := by
              intro s g hg
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                  rw [Finset.prod_insert ha, Int.natAbs_mul, hg a (Finset.mem_insert_self a s),
                    ih (fun b hb => hg b (Finset.mem_insert_of_mem hb))]
            exact hp _ _ (fun _ _ => sgn_natAbs _)
        _ = Fintype.card T := by simp
    · rw [Nat.le_zero]
      push Not at hcoll
      obtain ⟨r₀, hr₀S, hdiff⟩ := hcoll
      let v₀ : Fin m_p → Fin L := fun j => u₀ j r₀
      let flipM (M : T) : T :=
        fun r v => if r = r₀ ∧ v = v₀ then !(M r v) else M r v
      have hinv : ∀ M : T, flipM (flipM M) = M := fun M => by
        funext r v; dsimp only [flipM]; split_ifs <;> simp
      have hneg : ∀ M : T,
          (∏ ε : Fin m_p → Bool,
            sgn (xorFinset S (indEval (mkInd (flipM M) (fun i => if ε i then u₁ i else u₀ i))))) =
          -(∏ ε : Fin m_p → Bool,
            sgn (xorFinset S (indEval (mkInd M (fun i => if ε i then u₁ i else u₀ i))))) := by
        intro M
        let ε₀ : Fin m_p → Bool := fun _ => false
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ε₀),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ ε₀)]
        have hother : ∀ ε ∈ Finset.univ.erase ε₀,
            sgn (xorFinset S (indEval (mkInd (flipM M) (fun i => if ε i then u₁ i else u₀ i)))) =
            sgn (xorFinset S (indEval (mkInd M (fun i => if ε i then u₁ i else u₀ i)))) := by
          intro ε hε
          have hne : ε ≠ ε₀ := (Finset.mem_erase.mp hε).1
          have hexT : ∃ j : Fin m_p, ε j = true := by
            by_contra h; push Not at h
            exact hne (funext fun j => by cases hj : ε j <;> simp_all [ε₀])
          obtain ⟨j₀, hj₀⟩ := hexT
          rw [sgn_xorFinset, sgn_xorFinset]
          refine Finset.prod_congr rfl fun r _ => ?_
          congr 1
          dsimp only [mkInd]
          rw [indEval_mkInd, indEval_mkInd]
          dsimp only [flipM]
          split_ifs with hc
          · exfalso
            obtain ⟨rfl, hv⟩ := hc
            have hj := congrFun hv j₀
            simp only [hj₀, ↓reduceIte, v₀] at hj
            exact hdiff j₀ hj.symm
          · rfl
        rw [Finset.prod_congr rfl hother]
        have hzero_neg :
            sgn (xorFinset S (indEval (mkInd (flipM M) (fun i => if ε₀ i then u₁ i else u₀ i)))) =
            -sgn (xorFinset S (indEval (mkInd M (fun i => if ε₀ i then u₁ i else u₀ i)))) := by
          rw [sgn_xorFinset, sgn_xorFinset,
            ← Finset.mul_prod_erase _ _ hr₀S, ← Finset.mul_prod_erase _ _ hr₀S]
          have hrest : (∏ r ∈ S.erase r₀,
              sgn (indEval (mkInd (flipM M) (fun i => if ε₀ i then u₁ i else u₀ i)) r)) =
              ∏ r ∈ S.erase r₀,
                sgn (indEval (mkInd M (fun i => if ε₀ i then u₁ i else u₀ i)) r) := by
            refine Finset.prod_congr rfl fun r hr => ?_
            have hrne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
            dsimp only [mkInd]
            rw [indEval_mkInd, indEval_mkInd]
            simp [flipM, hrne]
          rw [hrest]
          have hfl : sgn (indEval (mkInd (flipM M) (fun i => if ε₀ i then u₁ i else u₀ i)) r₀) =
              -sgn (indEval (mkInd M (fun i => if ε₀ i then u₁ i else u₀ i)) r₀) := by
            have heqv : (fun j : Fin m_p => (if ε₀ j then u₁ j else u₀ j) r₀) = v₀ := by
              funext j; simp [ε₀, v₀]
            dsimp only [mkInd]
            rw [indEval_mkInd, indEval_mkInd, heqv]
            simp only [flipM, and_self, ↓reduceIte]
            cases M r₀ v₀ <;> rfl
          rw [hfl, neg_mul]
        rw [hzero_neg, neg_mul]
      let eM : T ≃ T := { toFun := flipM, invFun := flipM, left_inv := hinv, right_inv := hinv }
      have hsum_eq : (∑ M : T, ∏ ε : Fin m_p → Bool,
            sgn (xorFinset S (indEval (mkInd M (fun i => if ε i then u₁ i else u₀ i))))) =
          -(∑ M : T, ∏ ε : Fin m_p → Bool,
            sgn (xorFinset S (indEval (mkInd M (fun i => if ε i then u₁ i else u₀ i))))) := by
        conv_lhs => rw [← Fintype.sum_equiv eM _ _ (fun _ => rfl)]
        simp_rw [eM, Equiv.coe_fn_mk, hneg, Finset.sum_neg_distrib]
      have hz : (∑ M : T, ∏ ε : Fin m_p → Bool,
          sgn (xorFinset S (indEval (mkInd M (fun i => if ε i then u₁ i else u₀ i))))) = 0 := by
        omega
      simp [hz]
  have hsum_bound : (∑ u₀ : Fin m_p → U, ∑ u₁ : Fin m_p → U,
      (∑ M : T, ∏ ε : Fin m_p → Bool,
        sgn (xorFinset S (indEval (mkInd M (fun i => if ε i then u₁ i else u₀ i))))).natAbs) ≤
      (Finset.univ.filter (fun p : (Fin m_p → U) × (Fin m_p → U) =>
        ∀ r ∈ S, ∃ j : Fin m_p, p.1 j r = p.2 j r)).card * Fintype.card T := by
    calc
      _ ≤ ∑ u₀ : Fin m_p → U, ∑ u₁ : Fin m_p → U,
            if ∀ r ∈ S, ∃ j : Fin m_p, u₀ j r = u₁ j r then Fintype.card T else 0 :=
          Finset.sum_le_sum fun u₀ _ => Finset.sum_le_sum fun u₁ _ => hinner u₀ u₁
      _ = ∑ p : (Fin m_p → U) × (Fin m_p → U),
            if ∀ r ∈ S, ∃ j : Fin m_p, p.1 j r = p.2 j r then Fintype.card T else 0 :=
          (Fintype.sum_prod_type (fun p : (Fin m_p → U) × (Fin m_p → U) =>
            if ∀ r ∈ S, ∃ j : Fin m_p, p.1 j r = p.2 j r then Fintype.card T else 0)).symm
      _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hcardU : Fintype.card U = L ^ m := by simp [U]
  have hcardDom : Fintype.card (NOFDomain (m_p + 1) (IndX m_p m L)) =
      Fintype.card T * Fintype.card U ^ m_p := by
    rw [Fintype.card_congr (indDomainEquiv m_p m L), Fintype.card_prod]
    congr 1
    rw [Fintype.card_fun, Fintype.card_fin]
  have hposU : 0 < (L ^ m) ^ m_p := Nat.pow_pos (Nat.pow_pos hL)
  have hposT : 0 < Fintype.card T := by
    have : Nonempty T := ⟨fun _ _ => false⟩
    exact Fintype.card_pos
  have hposUT : 0 < ((L ^ m) ^ m_p) ^ 2 * Fintype.card T := Nat.mul_pos (Nat.pow_pos hposU) hposT
  have hcoll_le := card_ind_collision_pairs_le m_p m L S
  rw [← hcardDom, hcardU] at hbns
  have hmul : ((cylCorr (fun x => xorFinset S (indEval x)) C).natAbs ^ (2 ^ m_p) * L ^ S.card) *
        (((L ^ m) ^ m_p) ^ 2 * Fintype.card T) ≤
      ((Fintype.card (NOFDomain (m_p + 1) (IndX m_p m L))) ^ (2 ^ m_p) * m_p ^ S.card) *
        (((L ^ m) ^ m_p) ^ 2 * Fintype.card T) := by
    calc
      ((cylCorr (fun x => xorFinset S (indEval x)) C).natAbs ^ (2 ^ m_p) * L ^ S.card) *
          (((L ^ m) ^ m_p) ^ 2 * Fintype.card T)
        = ((cylCorr (fun x => xorFinset S (indEval x)) C).natAbs ^ (2 ^ m_p) *
            (((L ^ m) ^ m_p) ^ 2 * Fintype.card T)) * L ^ S.card := by ring
      _ ≤ ((Fintype.card (NOFDomain (m_p + 1) (IndX m_p m L))) ^ (2 ^ m_p) *
            ((Finset.univ.filter (fun p : (Fin m_p → U) × (Fin m_p → U) =>
              ∀ r ∈ S, ∃ j : Fin m_p, p.1 j r = p.2 j r)).card * Fintype.card T)) * L ^ S.card :=
            Nat.mul_le_mul_right _ (Nat.le_trans hbns (Nat.mul_le_mul_left _ hsum_bound))
      _ = (Fintype.card (NOFDomain (m_p + 1) (IndX m_p m L))) ^ (2 ^ m_p) * Fintype.card T *
            ((Finset.univ.filter (fun p : (Fin m_p → U) × (Fin m_p → U) =>
              ∀ r ∈ S, ∃ j : Fin m_p, p.1 j r = p.2 j r)).card * L ^ S.card) := by ring
      _ ≤ (Fintype.card (NOFDomain (m_p + 1) (IndX m_p m L))) ^ (2 ^ m_p) * Fintype.card T *
            (((L ^ m) ^ m_p) ^ 2 * m_p ^ S.card) :=
            Nat.mul_le_mul_left _ hcoll_le
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hmul hposUT

/-- Chosen indexing alphabet size `bpsAlphaL m_p d := m_p * (4 * d ^ 2) ^ (2 ^ m_p)`. -/
def bpsAlphaL (m_p d : Nat) : Nat :=
  m_p * (4 * d ^ 2) ^ (2 ^ m_p)

/-- Total coordinate count `bpsDisjN m_p d := d ^ 2 * (bpsAlphaL m_p d) ^ m_p` for the
`(m_p + 1)`-party Disjointness lower bound at degree parameter `d`. -/
def bpsDisjN (m_p d : Nat) : Nat :=
  d ^ 2 * (bpsAlphaL m_p d) ^ m_p

/-- For `m_p = 2` (3-party NOF), `bpsDisjN 2 d = 262144 * d ^ 18`. -/
theorem bpsDisjN_two (d : Nat) : bpsDisjN 2 d = 262144 * d ^ 18 := by
  dsimp only [bpsDisjN, bpsAlphaL]
  ring

/-- Elementary geometric tail bound: `∑_{k=0}^{n-1} (1/4 : ℚ)^k ≤ 2`. -/
theorem sum_quarter_pow_le_two (n : Nat) :
    (∑ k ∈ Finset.range n, (1 / 4 : ℚ) ^ k) ≤ 2 := by
  have h : ∀ k : Nat, (∑ i ∈ Finset.range k, (1 / 4 : ℚ) ^ i) =
      4 / 3 - (4 / 3) * (1 / 4 : ℚ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
  rw [h n]
  have hnn : (0 : ℚ) ≤ (4 / 3) * (1 / 4 : ℚ) ^ n := by positivity
  linarith

/-- **Unconditional `k`-Party NOF Lower Bound for `OR_{d^2} ∘ indEval` (`indGadget_or_nof_comm_lb`):**
For every `m_p ≥ 1` and `d ≥ 1`, every `(m_p + 1)`-party NOF protocol computing
`orBool ∘ indEval` over `IndX m_p (d ^ 2) (bpsAlphaL m_p d)` satisfies
`Nat.choose (2 * d) d ≤ 2 ^ π.cost` (and hence `d ≤ π.cost` whenever `4 ≤ d`). -/
theorem indGadget_or_nof_comm_lb {m_p d : Nat} (hm : 1 ≤ m_p) (hd : 1 ≤ d)
    (π : NOFProtocol (m_p + 1) (IndX m_p (d ^ 2) (bpsAlphaL m_p d)) Bool)
    (hcomp : ∀ x, π.eval x = orBool (indEval x)) :
    Nat.choose (2 * d) d ≤ 2 ^ π.cost := by
  let m := d ^ 2
  let L := bpsAlphaL m_p d
  have hm_pos : 0 < m := by dsimp only [m]; positivity
  have hL_pos : 0 < L := by
    dsimp only [L, bpsAlphaL]
    exact Nat.mul_pos hm (Nat.pow_pos (by omega))
  let Ω := NOFDomain (m_p + 1) (IndX m_p m L)
  have hcard_pos : (0 : ℚ) < (Fintype.card Ω : ℚ) := by
    have hne : Nonempty Ω :=
      ⟨Fin.cases (motive := IndX m_p m L) (fun _ _ => false) (fun _ _ => ⟨0, hL_pos⟩)⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hwalsh_le : ∀ (S : Finset (Fin m)) (C : CylPred (m_p + 1) (IndX m_p m L)),
      (cylCorr (fun x => xorFinset S (indEval x)) C).natAbs * (4 * m) ^ S.card ≤
        Fintype.card Ω := by
    intro S C
    have hb := indGadget_walsh_bns_bound m_p m L hL_pos S C
    have hL_pow : L ^ S.card = m_p ^ S.card * ((4 * m) ^ (2 ^ m_p)) ^ S.card := by
      dsimp only [L, bpsAlphaL, m]
      exact Nat.mul_pow _ _ _
    rw [hL_pow] at hb
    have hmp_pos : 0 < m_p ^ S.card := Nat.pow_pos hm
    have hpow_le : ((cylCorr (fun x => xorFinset S (indEval x)) C).natAbs * (4 * m) ^ S.card) ^
          (2 ^ m_p) ≤ (Fintype.card Ω) ^ (2 ^ m_p) := by
      apply Nat.le_of_mul_le_mul_right _ hmp_pos
      calc
        ((cylCorr (fun x => xorFinset S (indEval x)) C).natAbs * (4 * m) ^ S.card) ^ (2 ^ m_p) *
            m_p ^ S.card
          = (cylCorr (fun x => xorFinset S (indEval x)) C).natAbs ^ (2 ^ m_p) *
              (m_p ^ S.card * ((4 * m) ^ (2 ^ m_p)) ^ S.card) := by
            rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm S.card (2 ^ m_p)]
            ring
        _ ≤ (Fintype.card Ω) ^ (2 ^ m_p) * m_p ^ S.card := hb
    exact (Nat.pow_le_pow_iff_left (Nat.ne_of_gt Nat.one_le_two_pow)).mp hpow_le
  have hdisc : ∀ C : CylPred (m_p + 1) (IndX m_p m L),
      |cylCorrQ (fun x => orDualFn d (indEval x)) C| ≤
        (2 / (2 ^ m : ℚ)) * (Fintype.card Ω : ℚ) := by
    intro C
    have hexp : (2 ^ m : ℚ) * cylCorrQ (fun x => orDualFn d (indEval x)) C =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => d ≤ S.card),
          (∑ z' : Fin m → Bool, orDualFn d z' * (walshChi S z' : ℚ)) *
            (cylCorr (fun x => xorFinset S (indEval x)) C : ℚ) := by
      rw [cylCorrQ, Finset.mul_sum]
      have hterm : ∀ x : Ω,
          (2 ^ m : ℚ) * (if cylInterEval C x = true then orDualFn d (indEval x) else 0) =
          ∑ S : Finset (Fin m),
            (∑ z' : Fin m → Bool, orDualFn d z' * (walshChi S z' : ℚ)) *
              (if cylInterEval C x = true then (walshChi S (indEval x) : ℚ) else 0) := by
        intro x
        split_ifs with hCx
        · exact fourier_expansion_rat (orDualFn d) (indEval x)
        · simp
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hvanish : ∀ S : Finset (Fin m), ¬ (d ≤ S.card) →
          (∑ x : Ω, (∑ z' : Fin m → Bool, orDualFn d z' * (walshChi S z' : ℚ)) *
            (if cylInterEval C x = true then (walshChi S (indEval x) : ℚ) else 0)) = 0 := by
        intro S hS
        have hlt : S.card < d := by omega
        rw [orDualFn_fourier_zero hd S hlt]
        simp
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun S : Finset (Fin m) => d ≤ S.card)]
      have hzero_rest : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => ¬ d ≤ S.card),
          ∑ x : Ω, (∑ z' : Fin m → Bool, orDualFn d z' * (walshChi S z' : ℚ)) *
            (if cylInterEval C x = true then (walshChi S (indEval x) : ℚ) else 0)) = 0 :=
        Finset.sum_eq_zero fun S hS => hvanish S (Finset.mem_filter.mp hS).2
      rw [hzero_rest, add_zero]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [cylCorr, Int.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · rw [sgn_xorFinset]; rfl
      · simp
    have hbound : |(2 ^ m : ℚ) * cylCorrQ (fun x => orDualFn d (indEval x)) C| ≤
        2 * (Fintype.card Ω : ℚ) := by
      rw [hexp]
      calc
        |∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => d ≤ S.card),
            (∑ z' : Fin m → Bool, orDualFn d z' * (walshChi S z' : ℚ)) *
              (cylCorr (fun x => xorFinset S (indEval x)) C : ℚ)|
          ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => d ≤ S.card),
              |(∑ z' : Fin m → Bool, orDualFn d z' * (walshChi S z' : ℚ)) *
                (cylCorr (fun x => xorFinset S (indEval x)) C : ℚ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => d ≤ S.card),
              (2 ^ (2 * d) : ℚ) * ((Fintype.card Ω : ℚ) / ((4 * m : ℚ) ^ S.card)) := by
            refine Finset.sum_le_sum fun S _ => ?_
            rw [abs_mul]
            have h1 := orDualFn_fourier_abs_le d S
            have h2 : |(cylCorr (fun x => xorFinset S (indEval x)) C : ℚ)| ≤
                (Fintype.card Ω : ℚ) / ((4 * m : ℚ) ^ S.card) := by
              have h4m : (0 : ℚ) < (4 * m : ℚ) ^ S.card := by positivity
              rw [le_div_iff₀ h4m]
              have habs : |(cylCorr (fun x => xorFinset S (indEval x)) C : ℚ)| =
                  ((cylCorr (fun x => xorFinset S (indEval x)) C).natAbs : ℚ) := by
                rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
              rw [habs]
              exact_mod_cast hwalsh_le S C
            exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = (2 ^ (2 * d) : ℚ) * (Fintype.card Ω : ℚ) *
              ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => d ≤ S.card),
                (1 / ((4 * m : ℚ) ^ S.card)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ => by ring
        _ ≤ (2 ^ (2 * d) : ℚ) * (Fintype.card Ω : ℚ) * (2 * (1 / 4 : ℚ) ^ d) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hgroup : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => d ≤ S.card),
                (1 / ((4 * m : ℚ) ^ S.card))) =
                ∑ s ∈ (Finset.range (m + 1)).filter (fun s => d ≤ s),
                  (Nat.choose m s : ℚ) / ((4 * m : ℚ) ^ s) := by
              have hpart : ∀ s ∈ (Finset.range (m + 1)).filter (fun s => d ≤ s),
                  (∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin m)),
                    (1 / ((4 * m : ℚ) ^ S.card))) =
                  (Nat.choose m s : ℚ) / ((4 * m : ℚ) ^ s) := by
                intro s _
                have hcongr : (∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin m)),
                    (1 / ((4 * m : ℚ) ^ S.card))) =
                    ∑ _S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin m)),
                      (1 / ((4 * m : ℚ) ^ s)) :=
                  Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
                rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul, mul_one_div]
              rw [← Finset.sum_congr rfl hpart]
              rw [← Finset.sum_biUnion]
              · congr 1
                ext S
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
                  Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
                constructor
                · intro h; exact ⟨S.card, ⟨Nat.lt_succ_of_le (by simpa using S.card_le_univ), h⟩, rfl⟩
                · rintro ⟨s, ⟨_, hs⟩, rfl⟩; exact hs
              · intro s₁ _ s₂ _ hne
                show Disjoint _ _
                rw [Finset.disjoint_left]
                intro S h1 h2
                exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans
                  (Finset.mem_powersetCard.mp h2).2)
            rw [hgroup]
            calc
              (∑ s ∈ (Finset.range (m + 1)).filter (fun s => d ≤ s),
                  (Nat.choose m s : ℚ) / ((4 * m : ℚ) ^ s))
                ≤ ∑ s ∈ (Finset.range (m + 1)).filter (fun s => d ≤ s), (1 / 4 : ℚ) ^ s := by
                  refine Finset.sum_le_sum fun s _ => ?_
                  have hch : (Nat.choose m s : ℚ) ≤ (m : ℚ) ^ s := by
                    exact_mod_cast Nat.choose_le_pow m s
                  have hm4 : (4 * m : ℚ) ^ s = (4 : ℚ) ^ s * (m : ℚ) ^ s := mul_pow _ _ _
                  rw [hm4, one_div, inv_pow]
                  have hm_pos' : (0 : ℚ) < (m : ℚ) ^ s := by positivity
                  have h4_pos : (0 : ℚ) < (4 : ℚ) ^ s := by positivity
                  rw [div_le_iff₀ (mul_pos h4_pos hm_pos')]
                  calc
                    (Nat.choose m s : ℚ) ≤ (m : ℚ) ^ s := hch
                    _ = ((4 : ℚ) ^ s)⁻¹ * ((4 : ℚ) ^ s * (m : ℚ) ^ s) := by field_simp
              _ ≤ ∑ k ∈ Finset.range (m + 1), (1 / 4 : ℚ) ^ (d + k) := by
                  have hsub : ((Finset.range (m + 1)).filter (fun s => d ≤ s)) ⊆
                      (Finset.range (m + 1)).image (fun k => d + k) := by
                    intro s hs
                    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hs ⊢
                    exact ⟨s - d, by omega, by omega⟩
                  calc
                    _ ≤ ∑ s ∈ (Finset.range (m + 1)).image (fun k => d + k), (1 / 4 : ℚ) ^ s :=
                      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
                    _ = _ := Finset.sum_image (fun a _ b _ h => by omega)
              _ = (1 / 4 : ℚ) ^ d * ∑ k ∈ Finset.range (m + 1), (1 / 4 : ℚ) ^ k := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ => pow_add _ _ _
              _ ≤ (1 / 4 : ℚ) ^ d * 2 :=
                  mul_le_mul_of_nonneg_left (sum_quarter_pow_le_two _) (by positivity)
              _ = 2 * (1 / 4 : ℚ) ^ d := mul_comm _ _
        _ = 2 * (Fintype.card Ω : ℚ) := by
            have h4 : (2 ^ (2 * d) : ℚ) * (1 / 4 : ℚ) ^ d = 1 := by
              rw [pow_mul]
              norm_num [← mul_pow]
            calc
              (2 ^ (2 * d) : ℚ) * (Fintype.card Ω : ℚ) * (2 * (1 / 4 : ℚ) ^ d)
                = ((2 ^ (2 * d) : ℚ) * (1 / 4 : ℚ) ^ d) * (2 * (Fintype.card Ω : ℚ)) := by ring
              _ = 2 * (Fintype.card Ω : ℚ) := by rw [h4, one_mul]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < (2 ^ m : ℚ))] at hbound
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℚ) < (2 ^ m : ℚ))]
    linarith
  have hgen := nof_generalized_disc_lb (fun x => orDualFn d (indEval x)) (by positivity)
    hdisc π hcomp
  have hcorr : (∑ x : Ω, orDualFn d (indEval x) * (sgn (orBool (indEval x)) : ℚ)) * (2 ^ m : ℚ) =
      (Fintype.card Ω : ℚ) * (2 * (Nat.choose (2 * d) d : ℚ)) := by
    have hs := sum_indEval_eq_scaled m_p m L (fun z => orDualFn d z * (sgn (orBool z) : ℚ))
    rw [orDualFn_corr_or hd] at hs
    exact hs
  have hcorr_pos : 0 ≤ ∑ x : Ω, orDualFn d (indEval x) * (sgn (orBool (indEval x)) : ℚ) := by
    have : 0 ≤ (∑ x : Ω, orDualFn d (indEval x) * (sgn (orBool (indEval x)) : ℚ)) * (2 ^ m : ℚ) := by
      rw [hcorr]; positivity
    exact nonneg_of_mul_nonneg_left this (by positivity)
  rw [abs_of_nonneg hcorr_pos] at hgen
  have hfinal : (Fintype.card Ω : ℚ) * (2 * (Nat.choose (2 * d) d : ℚ)) ≤
      (Fintype.card Ω : ℚ) * (2 * (2 ^ π.cost : ℚ)) := by
    have hmul := mul_le_mul_of_nonneg_right hgen (by positivity : (0 : ℚ) ≤ (2 ^ m : ℚ))
    rw [hcorr] at hmul
    have hrhs : (2 ^ π.cost : ℚ) * (2 / (2 ^ m : ℚ) * (Fintype.card Ω : ℚ)) * (2 ^ m : ℚ) =
        (Fintype.card Ω : ℚ) * (2 * (2 ^ π.cost : ℚ)) := by
      field_simp
    linarith
  have hch_rat : (Nat.choose (2 * d) d : ℚ) ≤ (2 ^ π.cost : ℚ) := by
    have h2 : 2 * (Nat.choose (2 * d) d : ℚ) ≤ 2 * (2 ^ π.cost : ℚ) :=
      le_of_mul_le_mul_left hfinal hcard_pos
    linarith
  exact_mod_cast hch_rat

/-- Middle binomial coefficient bound: `2 ^ (2 * d) ≤ (2 * d + 1) * Nat.choose (2 * d) d`. -/
theorem two_pow_le_choose_middle (d : Nat) :
    2 ^ (2 * d) ≤ (2 * d + 1) * Nat.choose (2 * d) d := by
  have hsum : ∑ i ∈ Finset.range (2 * d + 1), Nat.choose (2 * d) i = 2 ^ (2 * d) := by
    simpa using Nat.sum_range_choose (2 * d)
  rw [← hsum]
  calc
    ∑ i ∈ Finset.range (2 * d + 1), Nat.choose (2 * d) i
      ≤ ∑ _i ∈ Finset.range (2 * d + 1), Nat.choose (2 * d) d :=
        Finset.sum_le_sum fun i _ => by
          have hmid : 2 * d / 2 = d := by omega
          simpa only [hmid] using Nat.choose_le_middle i (2 * d)
    _ = (2 * d + 1) * Nat.choose (2 * d) d := by simp

/-- For every `d ≥ 4`, `2 ^ d ≤ Nat.choose (2 * d) d`. -/
theorem two_pow_le_choose_of_four_le {d : Nat} (hd : 4 ≤ d) :
    2 ^ d ≤ Nat.choose (2 * d) d := by
  have hlin : 2 * d + 1 ≤ 2 ^ d := by
    induction d, hd using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [Nat.pow_succ]; omega
  have hmid := two_pow_le_choose_middle d
  have hpow : 2 ^ (2 * d) = 2 ^ d * 2 ^ d := by rw [Nat.two_mul, Nat.pow_add]
  rw [hpow] at hmid
  have hle : (2 * d + 1) * 2 ^ d ≤ (2 * d + 1) * Nat.choose (2 * d) d :=
    Nat.le_trans (Nat.mul_le_mul_right _ hlin) hmid
  exact Nat.le_of_mul_le_mul_left hle (by omega)

/-- The `k`-party Set Disjointness (intersection) predicate `DISJ_{k, N}`: returns `true` iff
there is a coordinate `i : Fin N` where every party holds `true`. -/
def disj (k N : Nat) (x : NOFDomain k (fun _ => Fin N → Bool)) : Bool :=
  decide (∃ i : Fin N, ∀ j : Fin k, x j i = true)

/-- Explicit bijection between `Fin m × (Fin m_p → Fin L)` and `Fin (m * L ^ m_p)`. -/
noncomputable def blockTupleEquiv (m_p m L : Nat) :
    Fin m × (Fin m_p → Fin L) ≃ Fin (m * L ^ m_p) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, Fintype.card_fun])

/-- Coordinate-wise embedding of `IndX m_p m L` into `(m_p + 1)`-party `DISJ_{m_p + 1, m * L^{m_p}}`:
party `0` writes the Boolean tables `M r u`, and each pointer party `j.succ` one-hot encodes
`p j r`. -/
noncomputable def indToDisjCoord (m_p m L : Nat) (j : Fin (m_p + 1)) :
    IndX m_p m L j → (Fin (m * L ^ m_p) → Bool) :=
  Fin.cases
    (motive := fun t => IndX m_p m L t → (Fin (m * L ^ m_p) → Bool))
    (fun M idx => let p := (blockTupleEquiv m_p m L).symm idx; M p.1 p.2)
    (fun j₀ p idx => let q := (blockTupleEquiv m_p m L).symm idx; decide (q.2 j₀ = p q.1))
    j

/-- `indToDisjCoord` reduces `orBool ∘ indEval` exactly to `disj (m_p + 1) (m * L ^ m_p)`. -/
theorem disj_indToDisjCoord (m_p m L : Nat) (x : NOFDomain (m_p + 1) (IndX m_p m L)) :
    disj (m_p + 1) (m * L ^ m_p) (fun j => indToDisjCoord m_p m L j (x j)) =
      orBool (indEval x) := by
  have h0f : indToDisjCoord m_p m L 0 =
      fun M idx => M ((blockTupleEquiv m_p m L).symm idx).1
        ((blockTupleEquiv m_p m L).symm idx).2 := Fin.cases_zero
  have hsf : ∀ j₀ : Fin m_p, indToDisjCoord m_p m L j₀.succ =
      fun p idx => decide (((blockTupleEquiv m_p m L).symm idx).2 j₀ =
        p ((blockTupleEquiv m_p m L).symm idx).1) := fun j₀ => Fin.cases_succ j₀
  apply Bool.eq_iff_iff.mpr
  simp only [disj, orBool, decide_eq_true_eq]
  constructor
  · rintro ⟨idx, hall⟩
    let q := (blockTupleEquiv m_p m L).symm idx
    refine ⟨q.1, ?_⟩
    have hM := hall 0
    rw [h0f] at hM
    have hq2 : q.2 = fun j₀ : Fin m_p => x j₀.succ q.1 := by
      funext j₀
      have hj := hall j₀.succ
      rw [hsf] at hj
      exact decide_eq_true_eq.mp hj
    show x 0 q.1 (fun j₀ => x j₀.succ q.1) = true
    rw [← hq2]
    exact hM
  · rintro ⟨r, hr⟩
    let q : Fin m × (Fin m_p → Fin L) := (r, fun j₀ => x j₀.succ r)
    refine ⟨blockTupleEquiv m_p m L q, fun j => ?_⟩
    refine Fin.cases ?_ (fun j₀ => ?_) j
    · rw [h0f]
      dsimp only
      rw [Equiv.symm_apply_apply]
      exact hr
    · rw [hsf]
      dsimp only
      rw [Equiv.symm_apply_apply, decide_eq_true_eq]

/-- **Unconditional `k`-Party NOF Set Disjointness Lower Bound (`disj_nof_comm_lb`):**
For every `m_p ≥ 1` (`k = m_p + 1` parties) and `d ≥ 4`, every `k`-party NOF protocol computing
`disj (m_p + 1) (bpsDisjN m_p d)` has communication cost at least `d`
(`Ω(N^{1 / (2 + 2(k - 1) 2^{k - 1})})`). -/
theorem disj_nof_comm_lb {m_p d : Nat} (hm : 1 ≤ m_p) (hd : 4 ≤ d)
    (π : NOFProtocol (m_p + 1) (fun _ => Fin (bpsDisjN m_p d) → Bool) Bool)
    (hcomp : ∀ x, π.eval x = disj (m_p + 1) (bpsDisjN m_p d) x) :
    d ≤ π.cost := by
  let π₀ : NOFProtocol (m_p + 1) (fun _ => Fin (d ^ 2 * bpsAlphaL m_p d ^ m_p) → Bool) Bool := π
  let π' : NOFProtocol (m_p + 1) (IndX m_p (d ^ 2) (bpsAlphaL m_p d)) Bool :=
    nofPull (indToDisjCoord m_p (d ^ 2) (bpsAlphaL m_p d)) π₀
  have hcomp' : ∀ x, π'.eval x = orBool (indEval x) := fun x => by
    change (nofPull (indToDisjCoord m_p (d ^ 2) (bpsAlphaL m_p d)) π₀).eval x = orBool (indEval x)
    rw [nofPull_eval]
    exact (hcomp _).trans (disj_indToDisjCoord m_p (d ^ 2) (bpsAlphaL m_p d) x)
  have hch := indGadget_or_nof_comm_lb hm (by omega) π' hcomp'
  have h2d := two_pow_le_choose_of_four_le hd
  have hpow : 2 ^ d ≤ 2 ^ π.cost := by
    have hle := Nat.le_trans h2d hch
    have hcost : π'.cost = π.cost := nofPull_cost _ _
    rw [hcost] at hle
    exact hle
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow

/-- **Unconditional 3-Party NOF Set Disjointness Lower Bound (`disj3_nof_comm_lb`):**
For every `d ≥ 4`, every 3-party NOF protocol computing `disj 3 (262144 * d ^ 18)` has
communication cost at least `d` (`Ω(N^{1/18})`). -/
theorem disj3_nof_comm_lb {d : Nat} (hd : 4 ≤ d)
    (π : NOFProtocol 3 (fun _ => Fin (262144 * d ^ 18) → Bool) Bool)
    (hcomp : ∀ x, π.eval x = disj 3 (262144 * d ^ 18) x) :
    d ≤ π.cost := by
  have hN : bpsDisjN 2 d = 262144 * d ^ 18 := bpsDisjN_two d
  let g : ∀ _ : Fin 3, (Fin (bpsDisjN 2 d) → Bool) → (Fin (262144 * d ^ 18) → Bool) :=
    fun _ v i => v (Fin.cast hN.symm i)
  let π' : NOFProtocol 3 (fun _ => Fin (bpsDisjN 2 d) → Bool) Bool := nofPull g π
  have hcomp' : ∀ x, π'.eval x = disj 3 (bpsDisjN 2 d) x := fun x => by
    change (nofPull g π).eval x = disj 3 (bpsDisjN 2 d) x
    rw [nofPull_eval, hcomp]
    apply Bool.eq_iff_iff.mpr
    simp only [disj, g, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨Fin.cast hN.symm i, hi⟩
    · rintro ⟨i, hi⟩
      refine ⟨Fin.cast hN i, fun j => ?_⟩
      simpa using hi j
  have hlb := disj_nof_comm_lb (m_p := 2) (by decide) hd π' hcomp'
  have hcost : π'.cost = π.cost := nofPull_cost _ _
  rw [hcost] at hlb
  exact hlb

end PNP.BPSNOFDiscrepancyAndGIPBounds
