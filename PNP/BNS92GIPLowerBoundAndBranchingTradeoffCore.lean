/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BNS92CylinderIntersectionsAndDiscrepancyCore

/-!
# Generalized Inner Product (`GIP_{k, n}`), Multi-Pass Branching Programs, and the BNS92 PRG

This module is the second of four modules formalizing László Babai, Noam Nisan, and Mario Szegedy,
*Multiparty Protocols, Pseudorandom Generators for Logspace, and Time-Space Trade-offs*,
*Journal of Computer and System Sciences* **45**(2):204–232, 1992
(`doi:10.1016/0022-0000(92)90047-m`).

Building directly on the multiparty NOF model and iterated Cauchy–Schwarz cylinder-elimination
lemma of `PNP.BNS92CylinderIntersectionsAndDiscrepancyCore`, it proves the three main technical
results of BNS92:

1. **Exact Cube-Sum Evaluation & Exponential Discrepancy Decay for `GIP_{k, n}` (`gip`,
   `prod_boolSign_colAnd_cubePt`, `cubeSum_gip_eq`, `gip_maxCylDisc_pow_le`,
   `gip_nof_cost_lower_bound`):**
   - Defines `gip k n X` as the parity of the number of all-`1` columns across the `k` parties'
     `n`-bit inputs `X : Fin k → Fin n → Bool`.
   - Proves the exact column-wise cube identity
     `∏_{b : Fin m → Bool} (-1)^{colAnd (cubePt P b y) i} = (-1)^{y i ∧ colAllDistinct P i}`,
     giving the closed-form cube sum `cubeSum (gip (m + 1) n) = (2 ^ (m + 1) · (2 ^ m - 1)) ^ n`.
   - Deduces the exact BNS92 exponential discrepancy bound
     `(maxCylDisc (gip (m + 1) n)) ^ (2 ^ m) ≤ ((2 ^ m - 1) / 2 ^ m) ^ n`, the correlation
     ceiling `gip_nof_corrFrac_pow_le`, and the unconditional `k`-party NOF lower bounds:
     - General `k = m + 1 ≥ 2`: `n / 4 ^ m ≤ π.cost` (`gip_nof_cost_lower_bound`),
     - `k = 2` (`IP_2`, Lindsey's Lemma): `n ≤ 2 * π.cost` (`ip2_nof_cost_lower_bound`),
     - `k = 3` (`GIP_3`): `n / 10 ≤ π.cost` (`gip3_nof_cost_lower_bound`).
2. **Multi-Pass Oblivious Branching Program Time-Space Trade-Offs (`ObliviousBP`,
   `obliviousBP_to_nofProtocol`, `bns_bp_timespace_lower_bound`, `bns_one_pass_bp_space_lower_bound`):**
   - Models oblivious space-`S` (width `2 ^ S`) branching programs (`ObliviousBP k S n`) over
     `k`-block inputs of `n` bits per block.
   - Simulates any `L`-step oblivious BP (`k ≥ 2`) by a `k`-party NOF protocol via chunking into
     `(k - 1)`-block phases (each missing at least one party by pigeonhole), achieving cost
     `≤ ((L + k - 2) / (k - 1) - 1) * S + 1`, hence `≤ (2 * t - 1) * S + 1` for `t` passes and
     `≤ S + 1` for `1` pass.
   - Obtains the unconditional BNS92 time-space lower bound `n / 4 ^ m ≤ (2 * t - 1) * S + 1`
     (and `n ≤ 2 * (S + 1)` for `1`-pass `IP_2`, `n / 10 ≤ S + 1` for `1`-pass `GIP_3`).
3. **BNS92 Logspace PRG Construction & Yao Hybrid Reduction (`bnsSingleBitPRG`, `bnsPRG`,
   `MultiPassBitBP`, `bns92_prg_fools_t_pass_bp`, `bns92_prg_fools_one_pass_bp`,
   `bns92_prg_nontrivial_stretch_exists`):**
   - Formalizes both the single-bit-stretch generator `(X, gip k n X)` and BNS92's multi-bit
     lexicographic product generator `bnsPRG k q n : (Fin k → Fin q → Fin n → Bool) → (Fin (q ^ k) → Bool)`,
     stretching `k * q * n` seed bits to `q ^ k` pseudorandom output bits.
   - Proves via Yao's hybrid lemma, fixed-outside block averaging, and the `k`-interval
     lexicographic cut decomposition (`0 = lexCut 0 ≤ lexCut 1 ≤ … ≤ lexCut k = target`, where
     party `r` sees every output bit in `[lexCut r, lexCut (r + 1))`) that any `t`-pass space-`S`
     oblivious branching program distinguishing `bnsPRG (m + 1) q n` from uniform induces a
     `(m + 1)`-party NOF protocol of cost `≤ (t * (m + 1) - 1) * S + 1`, yielding an
     unconditional exponential distinguishing bound and explicit strict-stretch parameters
     `(m + 1) * q * n < q ^ (m + 1)`.
-/

set_option autoImplicit false

namespace PNP.BNS92GIPLowerBoundAndBranchingTradeoffCore

open scoped BigOperators
open PNP.BNS92CylinderIntersectionsAndDiscrepancyCore

/-! ## Section 1: Generalized Inner Product `GIP_{k, n}` and Exact Cube-Sum Evaluation -/

section GIPAndCubeSum

/-- Column-wise conjunction of all `k` parties' `i`-th bits: `true` iff every party has `true`
in column `i`. -/
def colAnd {k n : Nat} (X : Fin k → Fin n → Bool) (i : Fin n) : Bool :=
  decide (∀ j : Fin k, X j i = true)

/-- Generalized Inner Product `GIP_{k, n}`: parity (XOR) of the number of all-`1` columns across
the `k` parties' `n`-bit inputs. -/
def gip (k n : Nat) (X : Fin k → Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun acc i => xor acc (colAnd X i)) false

/-- Helper: `boolSign` converts a `foldl xor` over any list into a product of signs. -/
private theorem boolSign_foldl_xor {ι : Type*} (g : ι → Bool) :
    ∀ (l : List ι) (init : Bool),
      boolSign (l.foldl (fun acc i => xor acc (g i)) init) =
        boolSign init * (l.map fun i => boolSign (g i)).prod
  | [], init => by simp
  | a :: xs, init => by
      simp only [List.foldl_cons, List.map_cons, List.prod_cons,
        boolSign_foldl_xor g xs (xor init (g a)), boolSign_xor, mul_assoc]

/-- Helper: product over a duplicate-free list equals the `Finset.prod` over its `toFinset`. -/
private theorem list_prod_map_eq_finset_prod {ι : Type*} [DecidableEq ι] (f : ι → ℤ) :
    ∀ (l : List ι), l.Nodup → (l.map f).prod = ∏ i ∈ l.toFinset, f i
  | [], _ => by simp
  | a :: xs, hnd => by
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.prod_cons, List.toFinset_cons,
        Finset.prod_insert (by simpa [List.mem_toFinset] using hnd.1),
        list_prod_map_eq_finset_prod f xs hnd.2]

/-- Exact sign-product representation of `GIP_{k, n}`:
`(-1)^{gip k n X} = ∏_{i : Fin n} (-1)^{colAnd X i}`. -/
theorem boolSign_gip {k n : Nat} (X : Fin k → Fin n → Bool) :
    boolSign (gip k n X) = ∏ i : Fin n, boolSign (colAnd X i) := by
  unfold gip
  rw [boolSign_foldl_xor, boolSign_false, one_mul,
    list_prod_map_eq_finset_prod _ _ (List.nodup_finRange n)]
  have htoFinset : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by
    ext i; simp
  rw [htoFinset]

/-- `colAnd` peels off coordinate `0` under `Fin.cons` as Boolean conjunction. -/
theorem colAnd_cons {m n : Nat} (x₀ : Fin n → Bool) (X' : Fin m → Fin n → Bool) (i : Fin n) :
    colAnd (Fin.cons x₀ X') i = (x₀ i && colAnd X' i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [colAnd, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro hall
    exact ⟨hall 0, fun j => hall j.succ⟩
  · rintro ⟨h0, hrest⟩ j
    refine Fin.cases ?_ ?_ j
    · exact h0
    · exact hrest

/-- Column `i` is all-distinct across the `m` vertex pairs `P` iff `(P r).1 i ≠ (P r).2 i` for
every coordinate `r : Fin m`. -/
def colAllDistinct {m n : Nat} (P : Fin m → (Fin n → Bool) × (Fin n → Bool)) (i : Fin n) : Bool :=
  decide (∀ r : Fin m, (P r).1 i ≠ (P r).2 i)

/-- Peeling off coordinate `0` of `colAllDistinct`: `colAllDistinct P i` holds iff
`(P 0).1 i ≠ (P 0).2 i` and `colAllDistinct (Fin.tail P) i`. -/
theorem colAllDistinct_succ {m n : Nat}
    (P : Fin (m + 1) → (Fin n → Bool) × (Fin n → Bool)) (i : Fin n) :
    colAllDistinct P i = (xor ((P 0).1 i) ((P 0).2 i) && colAllDistinct (Fin.tail P) i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [colAllDistinct, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro hall
    refine ⟨?_, fun r => hall r.succ⟩
    have h0 := hall 0
    cases h1 : (P 0).1 i <;> cases h2 : (P 0).2 i <;> simp_all
  · rintro ⟨h0, hrest⟩ r
    refine Fin.cases ?_ ?_ r
    · cases h1 : (P 0).1 i <;> cases h2 : (P 0).2 i <;> simp_all
    · exact hrest

/-- **Exact Single-Column Cube Identity (BNS92 Core Algebraic Identity):**
For every `m`, every `m`-tuple of vertex pairs `P`, every final vector `y`, and every column `i`:
`∏_{b : Fin m → Bool} (-1)^{colAnd (cubePt P b y) i} = (-1)^{y i ∧ colAllDistinct P i}`. -/
theorem prod_boolSign_colAnd_cubePt {n : Nat} :
    ∀ {m : Nat} (P : Fin m → (Fin n → Bool) × (Fin n → Bool)) (y : Fin n → Bool) (i : Fin n),
      (∏ b : Fin m → Bool, boolSign (colAnd (cubePt P b y) i)) =
        boolSign (y i && colAllDistinct P i)
  | 0, P, y, i => by
      have hcard : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
        ext b
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext r
        exact Fin.elim0 r
      rw [hcard, Finset.prod_singleton]
      have hcol : colAnd (cubePt P Fin.elim0 y) i = y i := by
        apply Bool.eq_iff_iff.mpr
        unfold colAnd
        rw [decide_eq_true_eq]
        exact ⟨fun h => h 0, fun h _ => h⟩
      have hdist : colAllDistinct P i = true := by
        simp [colAllDistinct]
      rw [hcol, hdist, Bool.and_true]
  | m + 1, P, y, i => by
      rw [← Fintype.prod_equiv (finConsEquiv m Bool) _ _ (fun _ => rfl)]
      rw [Fintype.prod_prod_type, Fintype.prod_bool]
      have hT : ∀ b' : Fin m → Bool,
          colAnd (cubePt P (finConsEquiv m Bool (true, b')) y) i =
            ((P 0).2 i && colAnd (cubePt (Fin.tail P) b' y) i) := by
        intro b'
        have hpt : cubePt P (finConsEquiv m Bool (true, b')) y =
            Fin.cons (P 0).2 (cubePt (Fin.tail P) b' y) := by
          simp [cubePt, finConsEquiv, Fin.tail_cons]
        rw [hpt, colAnd_cons]
      have hF : ∀ b' : Fin m → Bool,
          colAnd (cubePt P (finConsEquiv m Bool (false, b')) y) i =
            ((P 0).1 i && colAnd (cubePt (Fin.tail P) b' y) i) := by
        intro b'
        have hpt : cubePt P (finConsEquiv m Bool (false, b')) y =
            Fin.cons (P 0).1 (cubePt (Fin.tail P) b' y) := by
          simp [cubePt, finConsEquiv, Fin.tail_cons]
        rw [hpt, colAnd_cons]
      simp_rw [hT, hF]
      rw [colAllDistinct_succ]
      have ih := prod_boolSign_colAnd_cubePt (Fin.tail P) y i
      cases h1 : (P 0).1 i <;> cases h2 : (P 0).2 i
      · simp
      · simp [ih]
      · simp [ih]
      · simp [ih]

/-- Exact inner sum over `y : Fin n → Bool` for `gip (m + 1) n`:
equals `2 ^ n` if no column is all-distinct across `P`, and `0` if some column is all-distinct. -/
theorem sum_y_cube_gip {m n : Nat} (P : Fin m → (Fin n → Bool) × (Fin n → Bool)) :
    (∑ y : Fin n → Bool, ∏ b : Fin m → Bool, boolSign (gip (m + 1) n (cubePt P b y))) =
      ∏ i : Fin n, if colAllDistinct P i then (0 : ℤ) else 2 := by
  have h1 : ∀ y : Fin n → Bool,
      (∏ b : Fin m → Bool, boolSign (gip (m + 1) n (cubePt P b y))) =
        ∏ i : Fin n, boolSign (y i && colAllDistinct P i) := by
    intro y
    simp_rw [boolSign_gip]
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro i _
    exact prod_boolSign_colAnd_cubePt P y i
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun (i : Fin n) (c : Bool) => boolSign (c && colAllDistinct P i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  cases colAllDistinct P i <;> norm_num

/-- Column-transposition equivalence between `m`-tuples of `n`-bit vector pairs and `n`-tuples
of `m`-party single-column bit pairs. -/
def colSwapEquiv (m n : Nat) :
    (Fin m → (Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Fin m → Bool × Bool) where
  toFun P i r := ((P r).1 i, (P r).2 i)
  invFun Q r := (fun i => (Q i r).1, fun i => (Q i r).2)
  left_inv P := by ext r i <;> rfl
  right_inv Q := by ext i r <;> rfl

/-- Single-column count: among all `4 ^ m` assignments `q : Fin m → Bool × Bool`, exactly
`2 ^ m` have `(q r).1 ≠ (q r).2` for all `r : Fin m`. -/
private theorem card_allDistinct_col (m : Nat) :
    ((Finset.univ : Finset (Fin m → Bool × Bool)).filter
      fun q => ∀ r : Fin m, (q r).1 ≠ (q r).2).card = 2 ^ m := by
  have hbij :
      ((Finset.univ : Finset (Fin m → Bool × Bool)).filter
        fun q => ∀ r : Fin m, (q r).1 ≠ (q r).2).card =
        (Finset.univ : Finset (Fin m → Bool)).card := by
    refine Finset.card_bij (fun q _ r => (q r).1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro q₁ hq₁ q₂ hq₂ heq
      have hd1 := (Finset.mem_filter.mp hq₁).2
      have hd2 := (Finset.mem_filter.mp hq₂).2
      funext r
      have hfst : (q₁ r).1 = (q₂ r).1 := congrFun heq r
      have hsnd : (q₁ r).2 = (q₂ r).2 := by
        have h1 := hd1 r
        have h2 := hd2 r
        cases a1 : (q₁ r).1 <;> cases b1 : (q₁ r).2 <;>
          cases a2 : (q₂ r).1 <;> cases b2 : (q₂ r).2 <;> simp_all
      exact Prod.ext hfst hsnd
    · intro b _
      refine ⟨fun r => (b r, !b r), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro r
        cases b r <;> decide
      · rfl
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Helper: complementary filter cardinalities sum to `Fintype.card ι`. -/
private theorem card_filter_add_not {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card + (Finset.univ.filter fun x => ¬p x).card = Fintype.card ι := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h hn => hn h)]
  have hun : (Finset.univ.filter p) ∪ (Finset.univ.filter fun x => ¬p x) = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em (p x)
  rw [hun, Finset.card_univ]

/-- Helper: finite product of nonnegative integers is nonnegative. -/
private theorem finset_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact mul_nonneg (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Single-column sum over `q : Fin m → Bool × Bool`:
`∑ q, (if ∀ r, (q r).1 ≠ (q r).2 then 0 else 2) = 2 ^ (m + 1) * (2 ^ m - 1)`. -/
private theorem sum_single_col_gip (m : Nat) :
    (∑ q : Fin m → Bool × Bool,
      if decide (∀ r : Fin m, (q r).1 ≠ (q r).2) then (0 : ℤ) else 2) =
      (2 : ℤ) ^ (m + 1) * ((2 : ℤ) ^ m - 1) := by
  let S := (Finset.univ : Finset (Fin m → Bool × Bool)).filter
    (fun q => ∀ r : Fin m, (q r).1 ≠ (q r).2)
  let Sc := (Finset.univ : Finset (Fin m → Bool × Bool)).filter
    (fun q => ¬∀ r : Fin m, (q r).1 ≠ (q r).2)
  have hsum :
      (∑ q : Fin m → Bool × Bool,
        if decide (∀ r : Fin m, (q r).1 ≠ (q r).2) then (0 : ℤ) else 2) =
        2 * (Sc.card : ℤ) := by
    have hite : ∀ q : Fin m → Bool × Bool,
        (if decide (∀ r : Fin m, (q r).1 ≠ (q r).2) then (0 : ℤ) else 2) =
          if ¬∀ r : Fin m, (q r).1 ≠ (q r).2 then (2 : ℤ) else 0 := by
      intro q
      by_cases h : ∀ r : Fin m, (q r).1 ≠ (q r).2 <;> simp [h]
    dsimp only [Sc]
    simp_rw [hite, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_comm]
  have hpart : S.card + Sc.card = Fintype.card (Fin m → Bool × Bool) :=
    card_filter_add_not (fun q : Fin m → Bool × Bool => ∀ r : Fin m, (q r).1 ≠ (q r).2)
  have huniv : Fintype.card (Fin m → Bool × Bool) = 2 ^ m * 2 ^ m := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    exact Nat.mul_pow 2 2 m
  have hScard : S.card = 2 ^ m := card_allDistinct_col m
  have hSc_int : (Sc.card : ℤ) = (2 : ℤ) ^ m * ((2 : ℤ) ^ m - 1) := by
    have hnat : (S.card : ℤ) + (Sc.card : ℤ) = (2 : ℤ) ^ m * (2 : ℤ) ^ m := by
      exact_mod_cast (hpart.trans huniv)
    have hS_int : (S.card : ℤ) = (2 : ℤ) ^ m := by exact_mod_cast hScard
    linarith
  rw [hsum, hSc_int]
  ring

/-- **Exact Closed-Form BNS92 Cube Sum for `GIP_{k, n}`:**
`cubeSum (gip (m + 1) n) = (2 ^ (m + 1) * (2 ^ m - 1)) ^ n`. -/
theorem cubeSum_gip_eq (m n : Nat) :
    cubeSum (gip (m + 1) n) = ((2 : ℤ) ^ (m + 1) * ((2 : ℤ) ^ m - 1)) ^ n := by
  unfold cubeSum
  simp_rw [sum_y_cube_gip]
  have hnonneg : ∀ P : Fin m → (Fin n → Bool) × (Fin n → Bool),
      0 ≤ ∏ i : Fin n, if colAllDistinct P i then (0 : ℤ) else 2 := by
    intro P
    apply finset_prod_nonneg
    intro i _
    by_cases h : colAllDistinct P i = true <;> simp [h]
  have habs : ∀ P : Fin m → (Fin n → Bool) × (Fin n → Bool),
      |∏ i : Fin n, if colAllDistinct P i then (0 : ℤ) else 2| =
        ∏ i : Fin n, if colAllDistinct P i then (0 : ℤ) else 2 :=
    fun P => abs_of_nonneg (hnonneg P)
  simp_rw [habs]
  rw [Fintype.sum_equiv (colSwapEquiv m n)
    (fun P => ∏ i : Fin n, if colAllDistinct P i then (0 : ℤ) else 2)
    (fun Q => ∏ i : Fin n, if decide (∀ r : Fin m, (Q i r).1 ≠ (Q i r).2) then (0 : ℤ) else 2)
    (fun P => by
      apply Finset.prod_congr rfl
      intro i _
      rfl)]
  rw [← Fintype.prod_sum
    (fun (_ : Fin n) (q : Fin m → Bool × Bool) =>
      if decide (∀ r : Fin m, (q r).1 ≠ (q r).2) then (0 : ℤ) else 2)]
  simp_rw [sum_single_col_gip m]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end GIPAndCubeSum

/-! ## Section 2: Exponential Discrepancy Decay and `Ω(n / 4 ^ (k - 1))` NOF Lower Bound -/

section GIPDiscrepancyAndNOFLowerBound

/-- **Exact Integer Discrepancy Bound for `GIP_{m + 1, n}` (BNS92 Theorem 1):**
For every `m`, `n`, and every cylinder intersection `C`:
`(2 ^ m) ^ n · (discSum (gip (m + 1) n) C) ^ (2 ^ m) ≤ (2 ^ ((m + 1) * n)) ^ (2 ^ m) · (2 ^ m - 1) ^ n`. -/
theorem gip_discSum_pow_le (m n : Nat) {C : (Fin (m + 1) → Fin n → Bool) → Bool}
    (hC : IsCylinderIntersection C) :
    ((2 : ℤ) ^ m) ^ n * (discSum (gip (m + 1) n) C) ^ (2 ^ m) ≤
      ((2 : ℤ) ^ ((m + 1) * n)) ^ (2 ^ m) * ((2 : ℤ) ^ m - 1) ^ n := by
  have hbns := bns_iterated_cauchy_schwarz_int (gip (m + 1) n) hC
  rw [cubeSum_gip_eq m n] at hbns
  have hcard : (Fintype.card (Fin n → Bool) : ℤ) = (2 : ℤ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_cast
  rw [hcard] at hbns
  have hlhs : ((2 : ℤ) ^ n) ^ (2 * m + 1) =
      ((2 : ℤ) ^ (m + 1)) ^ n * ((2 : ℤ) ^ m) ^ n := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  have hrhs1 : ((2 : ℤ) ^ n) ^ (m + 1) = (2 : ℤ) ^ ((m + 1) * n) := by
    rw [← pow_mul, Nat.mul_comm]
  have hrhs2 : ((2 : ℤ) ^ (m + 1) * ((2 : ℤ) ^ m - 1)) ^ n =
      ((2 : ℤ) ^ (m + 1)) ^ n * ((2 : ℤ) ^ m - 1) ^ n := mul_pow _ _ _
  rw [hlhs, hrhs1, hrhs2] at hbns
  have hpos : (0 : ℤ) < ((2 : ℤ) ^ (m + 1)) ^ n := by positivity
  have hrew : ((2 : ℤ) ^ (m + 1)) ^ n *
        (((2 : ℤ) ^ m) ^ n * (discSum (gip (m + 1) n) C) ^ (2 ^ m)) ≤
      ((2 : ℤ) ^ (m + 1)) ^ n *
        (((2 : ℤ) ^ ((m + 1) * n)) ^ (2 ^ m) * ((2 : ℤ) ^ m - 1) ^ n) := by
    linarith
  exact le_of_mul_le_mul_left hrew hpos

/-- **Exact Rational Discrepancy Decay for `GIP_{m + 1, n}`:**
`(maxCylDisc (gip (m + 1) n)) ^ (2 ^ m) ≤ ((2 ^ m - 1) / 2 ^ m) ^ n`. -/
theorem gip_maxCylDisc_pow_le (m n : Nat) :
    (maxCylDisc (gip (m + 1) n)) ^ (2 ^ m) ≤
      (((2 : ℚ) ^ m - 1) / ((2 : ℚ) ^ m)) ^ n := by
  obtain ⟨C, hC, hCeq⟩ := maxCylDiscSum_attained (gip (m + 1) n)
  unfold maxCylDisc
  rw [hCeq]
  have hcard : (Fintype.card (Fin n → Bool) : ℚ) = (2 : ℚ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_cast
  rw [hcard, div_pow, div_pow]
  have hd1 : (0 : ℚ) < (((2 : ℚ) ^ n) ^ (m + 1)) ^ (2 ^ m) := by positivity
  have hd2 : (0 : ℚ) < ((2 : ℚ) ^ m) ^ n := by positivity
  rw [div_le_div_iff₀ hd1 hd2]
  have hint := gip_discSum_pow_le m n hC
  have hq :
      ((2 : ℚ) ^ m) ^ n * (discSum (gip (m + 1) n) C : ℚ) ^ (2 ^ m) ≤
        ((2 : ℚ) ^ ((m + 1) * n)) ^ (2 ^ m) * ((2 : ℚ) ^ m - 1) ^ n := by
    exact_mod_cast hint
  have hpow : ((2 : ℚ) ^ n) ^ (m + 1) = (2 : ℚ) ^ ((m + 1) * n) := by
    rw [← pow_mul, Nat.mul_comm]
  rw [hpow]
  linarith

/-- **General Correlation Upper Bound for `k`-Party NOF Protocols on `GIP_{k, n}`:**
`(corrFrac π (gip (m + 1) n)) ^ (2 ^ m) ≤ (2 ^ π.cost) ^ (2 ^ m) · ((2 ^ m - 1) / 2 ^ m) ^ n`. -/
theorem gip_nof_corrFrac_pow_le (m n : Nat) (π : NOFProtocol (m + 1) (Fin n → Bool)) :
    (corrFrac π (gip (m + 1) n)) ^ (2 ^ m) ≤
      ((2 : ℚ) ^ π.cost) ^ (2 ^ m) * (((2 : ℚ) ^ m - 1) / ((2 : ℚ) ^ m)) ^ n := by
  have hdisc := nof_discrepancy_lower_bound π (gip (m + 1) n)
  have hcorr_nn : 0 ≤ corrFrac π (gip (m + 1) n) := by
    unfold corrFrac
    positivity
  have hpow := pow_le_pow_left₀ hcorr_nn hdisc (2 ^ m)
  rw [mul_pow] at hpow
  exact le_trans hpow (mul_le_mul_of_nonneg_left (gip_maxCylDisc_pow_le m n) (by positivity))

/-- **Exact-Computation Exponential NOF Bound for `GIP_{m + 1, n}` (Pure `ℕ` Form):**
Any `(m + 1)`-party NOF protocol computing `gip (m + 1) n` satisfies
`(2 ^ m) ^ n ≤ (2 ^ m - 1) ^ n * 2 ^ (2 ^ m * π.cost)`. -/
theorem gip_nof_exact_pow_bound (m n : Nat) (π : NOFProtocol (m + 1) (Fin n → Bool))
    (heq : ∀ X : Fin (m + 1) → Fin n → Bool, π.eval X = gip (m + 1) n X) :
    (2 ^ m) ^ n ≤ (2 ^ m - 1) ^ n * 2 ^ (2 ^ m * π.cost) := by
  have h1 := nof_exact_discrepancy_lower_bound π (gip (m + 1) n) heq
  have hpow1 : (1 : ℚ) ≤ ((2 : ℚ) ^ π.cost) ^ (2 ^ m) * (maxCylDisc (gip (m + 1) n)) ^ (2 ^ m) := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 1) h1 (2 ^ m)
    simpa [mul_pow] using this
  have h2 : (1 : ℚ) ≤ ((2 : ℚ) ^ π.cost) ^ (2 ^ m) * (((2 : ℚ) ^ m - 1) / ((2 : ℚ) ^ m)) ^ n :=
    le_trans hpow1 (mul_le_mul_of_nonneg_left (gip_maxCylDisc_pow_le m n) (by positivity))
  rw [div_pow] at h2
  have hden : (0 : ℚ) < ((2 : ℚ) ^ m) ^ n := by positivity
  have h3 : ((2 : ℚ) ^ m) ^ n ≤ ((2 : ℚ) ^ π.cost) ^ (2 ^ m) * ((2 : ℚ) ^ m - 1) ^ n := by
    have hm := mul_le_mul_of_nonneg_right h2 (le_of_lt hden)
    rw [one_mul, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hden)] at hm
    exact hm
  have hcast : ((2 ^ m - 1 : Nat) : ℚ) = (2 : ℚ) ^ m - 1 := by
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [Nat.cast_sub hpos]
    norm_cast
  have hpow2 : ((2 : ℚ) ^ π.cost) ^ (2 ^ m) = (2 : ℚ) ^ (2 ^ m * π.cost) := by
    rw [← pow_mul, Nat.mul_comm]
  rw [← hcast, hpow2] at h3
  have hnat : (((2 ^ m) ^ n : Nat) : ℚ) ≤ (((2 ^ m - 1) ^ n * 2 ^ (2 ^ m * π.cost) : Nat) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast hnat

/-- Elementary Bernoulli inequality in `ℕ`: for all `K ≥ 1` and `r ≥ 1`,
`K ^ r + r * K ^ (r - 1) ≤ (K + 1) ^ r`. -/
private theorem bernoulli_nat_aux (K : Nat) :
    ∀ r : Nat, 1 ≤ r → K ^ r + r * K ^ (r - 1) ≤ (K + 1) ^ r
  | 0, hr => by omega
  | 1, _ => by simp
  | r + 2, _ => by
      have ih := bernoulli_nat_aux K (r + 1) (by omega)
      have hsub1 : r + 1 - 1 = r := by omega
      have hsub2 : r + 2 - 1 = r + 1 := by omega
      rw [hsub1] at ih
      rw [hsub2]
      calc
        K ^ (r + 2) + (r + 2) * K ^ (r + 1)
            ≤ (K + 1) * (K ^ (r + 1) + (r + 1) * K ^ r) := by
              have h1 : (K + 1) * (K ^ (r + 1) + (r + 1) * K ^ r) =
                  K ^ (r + 2) + (r + 2) * K ^ (r + 1) + (r + 1) * K ^ r := by ring
              omega
        _ ≤ (K + 1) * (K + 1) ^ (r + 1) := Nat.mul_le_mul_left (K + 1) ih
        _ = (K + 1) ^ (r + 2) := by ring

/-- Elementary exponential bound: for every `M ≥ 2`, `2 * (M - 1) ^ M ≤ M ^ M`. -/
theorem two_mul_pred_pow_le {M : Nat} (hM : 2 ≤ M) : 2 * (M - 1) ^ M ≤ M ^ M := by
  let K := M - 1
  have hMK : M = K + 1 := by omega
  have hb := bernoulli_nat_aux K (K + 1) (by omega)
  have hsub : K + 1 - 1 = K := by omega
  rw [hsub] at hb
  have h1 : K ^ (K + 1) ≤ (K + 1) * K ^ K := by
    have hpow : K ^ (K + 1) = K * K ^ K := by ring
    rw [hpow]
    exact Nat.mul_le_mul_right _ (by omega)
  have h2 : 2 * K ^ (K + 1) ≤ (K + 1) ^ (K + 1) := by omega
  simpa [K, ← hMK] using h2

/-- **Unconditional BNS92 `k`-Party NOF Lower Bound (`Ω(n / 4 ^ (k - 1))`):**
For every `m ≥ 1` (`k = m + 1 ≥ 2`), every `n`, and every `(m + 1)`-party NOF protocol `π`
computing `gip (m + 1) n`: `n / 4 ^ m ≤ π.cost`. -/
theorem gip_nof_cost_lower_bound {m : Nat} (hm : 1 ≤ m) (n : Nat)
    (π : NOFProtocol (m + 1) (Fin n → Bool))
    (heq : ∀ X : Fin (m + 1) → Fin n → Bool, π.eval X = gip (m + 1) n X) :
    n / 4 ^ m ≤ π.cost := by
  let M := 2 ^ m
  have hM : 2 ≤ M := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    simpa [M] using this
  have hMpos : 0 < M := by omega
  have hpred_pos : 0 < M - 1 := by omega
  have hbound := gip_nof_exact_pow_bound m n π heq
  let q := n / M
  let r := n % M
  have hnr : n = M * q + r := (Nat.div_add_mod n M).symm
  have hstep : 2 * (M - 1) ^ M ≤ M ^ M := two_mul_pred_pow_le hM
  have hqpow : 2 ^ q * (M - 1) ^ (M * q) ≤ M ^ (M * q) := by
    calc
      2 ^ q * (M - 1) ^ (M * q)
          = 2 ^ q * ((M - 1) ^ M) ^ q := by rw [Nat.pow_mul]
      _ = (2 * (M - 1) ^ M) ^ q := (Nat.mul_pow _ _ _).symm
      _ ≤ (M ^ M) ^ q := Nat.pow_le_pow_left hstep q
      _ = M ^ (M * q) := (Nat.pow_mul _ _ _).symm
  have hrpow : (M - 1) ^ r ≤ M ^ r := Nat.pow_le_pow_left (by omega) r
  have hfull : 2 ^ q * (M - 1) ^ n ≤ M ^ n := by
    rw [hnr, Nat.pow_add, Nat.pow_add]
    calc
      2 ^ q * ((M - 1) ^ (M * q) * (M - 1) ^ r)
          = (2 ^ q * (M - 1) ^ (M * q)) * (M - 1) ^ r := by ring
      _ ≤ M ^ (M * q) * M ^ r := Nat.mul_le_mul hqpow hrpow
  have hcomb : (M - 1) ^ n * 2 ^ q ≤ (M - 1) ^ n * 2 ^ (M * π.cost) := by
    calc
      (M - 1) ^ n * 2 ^ q = 2 ^ q * (M - 1) ^ n := Nat.mul_comm _ _
      _ ≤ M ^ n := hfull
      _ ≤ (M - 1) ^ n * 2 ^ (M * π.cost) := hbound
  have hpow_le : 2 ^ q ≤ 2 ^ (M * π.cost) :=
    Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos hpred_pos)
  have hq_le : q ≤ M * π.cost := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow_le
  -- Convert `n / 2 ^ m ≤ 2 ^ m * π.cost` into `n / 4 ^ m ≤ π.cost`.
  have h4m : 4 ^ m = M * M := by
    change (2 * 2) ^ m = 2 ^ m * 2 ^ m
    exact Nat.mul_pow 2 2 m
  rw [h4m]
  have hdiv : n / (M * M) = q / M := (Nat.div_div_eq_div_mul n M M).symm
  rw [hdiv]
  exact Nat.div_le_of_le_mul (Nat.mul_comm M π.cost ▸ hq_le)

/-- **Sharp `k = 2` (`IP_2`, Lindsey's Lemma) NOF Lower Bound:**
Every `2`-party protocol computing `gip 2 n` (`IP_2`) satisfies `n ≤ 2 * π.cost`. -/
theorem ip2_nof_cost_lower_bound (n : Nat) (π : NOFProtocol 2 (Fin n → Bool))
    (heq : ∀ X : Fin 2 → Fin n → Bool, π.eval X = gip 2 n X) :
    n ≤ 2 * π.cost := by
  have h := gip_nof_exact_pow_bound 1 n π heq
  simp only [pow_one, Nat.reduceSub, one_pow, one_mul] at h
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h

/-- **Sharp `k = 3` (`GIP_3`) NOF Lower Bound:**
Every `3`-party NOF protocol computing `gip 3 n` satisfies `4 ^ n ≤ 3 ^ n * 2 ^ (4 * π.cost)`
and `n / 10 ≤ π.cost`. -/
theorem gip3_nof_cost_lower_bound (n : Nat) (π : NOFProtocol 3 (Fin n → Bool))
    (heq : ∀ X : Fin 3 → Fin n → Bool, π.eval X = gip 3 n X) :
    4 ^ n ≤ 3 ^ n * 2 ^ (4 * π.cost) ∧ n / 10 ≤ π.cost := by
  have h := gip_nof_exact_pow_bound 2 n π heq
  have hclean : 4 ^ n ≤ 3 ^ n * 2 ^ (4 * π.cost) := by
    simpa using h
  refine ⟨hclean, ?_⟩
  let q := n / 10
  let r := n % 10
  have hnr : n = 10 * q + r := (Nat.div_add_mod n 10).symm
  have h10 : 16 * 3 ^ 10 ≤ 4 ^ 10 := by norm_num
  have hqpow : 16 ^ q * 3 ^ (10 * q) ≤ 4 ^ (10 * q) := by
    calc
      16 ^ q * 3 ^ (10 * q)
          = 16 ^ q * (3 ^ 10) ^ q := by rw [Nat.pow_mul]
      _ = (16 * 3 ^ 10) ^ q := (Nat.mul_pow _ _ _).symm
      _ ≤ (4 ^ 10) ^ q := Nat.pow_le_pow_left h10 q
      _ = 4 ^ (10 * q) := (Nat.pow_mul _ _ _).symm
  have hrpow : 3 ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by omega) r
  have hfull : 2 ^ (4 * q) * 3 ^ n ≤ 4 ^ n := by
    have h16 : 2 ^ (4 * q) = 16 ^ q := by
      rw [Nat.pow_mul]
    rw [h16, hnr, Nat.pow_add, Nat.pow_add]
    calc
      16 ^ q * (3 ^ (10 * q) * 3 ^ r) = (16 ^ q * 3 ^ (10 * q)) * 3 ^ r := by ring
      _ ≤ 4 ^ (10 * q) * 4 ^ r := Nat.mul_le_mul hqpow hrpow
  have hcomb : 3 ^ n * 2 ^ (4 * q) ≤ 3 ^ n * 2 ^ (4 * π.cost) := by
    calc
      3 ^ n * 2 ^ (4 * q) = 2 ^ (4 * q) * 3 ^ n := Nat.mul_comm _ _
      _ ≤ 4 ^ n := hfull
      _ ≤ 3 ^ n * 2 ^ (4 * π.cost) := hclean
  have hpow : 2 ^ (4 * q) ≤ 2 ^ (4 * π.cost) :=
    Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (by omega))
  have h4le : 4 * q ≤ 4 * π.cost := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow
  omega

end GIPDiscrepancyAndNOFLowerBound

/-! ## Section 3: Multi-Pass Oblivious Branching Programs and BNS92 Time-Space Trade-Offs -/

section BranchingProgramTradeoff

/-- An oblivious branching program of space `S` (state space `Fin (2 ^ S)`) reading a `k`-block
input `X : Fin k → Fin n → Bool` along an oblivious list of block accesses. Each step specifies
which block `j : Fin k` is read and the state transition function depending on `X j`. -/
structure ObliviousBP (k S n : Nat) where
  -- Initial state in `Fin (2 ^ S)`.
  start : Fin (2 ^ S)
  -- Sequence of oblivious `(blockIndex, transition)` steps.
  steps : List (Fin k × (Fin (2 ^ S) → (Fin n → Bool) → Fin (2 ^ S)))
  -- Final acceptance predicate on `Fin (2 ^ S)`.
  accept : Fin (2 ^ S) → Bool

/-- Executes a list of oblivious block-access steps from initial state `st` on input `X`. -/
def ObliviousBP.runSteps {k S n : Nat} (st : Fin (2 ^ S))
    (steps : List (Fin k × (Fin (2 ^ S) → (Fin n → Bool) → Fin (2 ^ S))))
    (X : Fin k → Fin n → Bool) : Fin (2 ^ S) :=
  steps.foldl (fun s step => step.2 s (X step.1)) st

/-- Concatenating step lists composes `ObliviousBP.runSteps`. -/
theorem ObliviousBP.runSteps_append {k S n : Nat} (st : Fin (2 ^ S))
    (l₁ l₂ : List (Fin k × (Fin (2 ^ S) → (Fin n → Bool) → Fin (2 ^ S))))
    (X : Fin k → Fin n → Bool) :
    ObliviousBP.runSteps st (l₁ ++ l₂) X =
      ObliviousBP.runSteps (ObliviousBP.runSteps st l₁ X) l₂ X :=
  List.foldl_append

/-- Evaluates an `ObliviousBP k S n` on input `X : Fin k → Fin n → Bool`. -/
def ObliviousBP.eval {k S n : Nat} (bp : ObliviousBP k S n) (X : Fin k → Fin n → Bool) : Bool :=
  bp.accept (ObliviousBP.runSteps bp.start bp.steps X)

/-- If no step in `seg` reads block `p`, then `runSteps st seg` is a `p`-cylinder. -/
theorem ObliviousBP.runSteps_isCylinder {k S n : Nat} (p : Fin k) (st : Fin (2 ^ S))
    (seg : List (Fin k × (Fin (2 ^ S) → (Fin n → Bool) → Fin (2 ^ S))))
    (hmiss : ∀ s ∈ seg, s.1 ≠ p) :
    IsCylinder p (fun X : Fin k → Fin n → Bool => ObliviousBP.runSteps st seg X) := by
  induction seg generalizing st with
  | nil => intro _ _ _; rfl
  | cons a rest ih =>
      intro X Y hXY
      simp only [ObliviousBP.runSteps, List.foldl_cons]
      have ha : a.1 ≠ p := hmiss a (List.mem_cons_self ..)
      have hax : X a.1 = Y a.1 := hXY a.1 ha
      rw [hax]
      exact ih (a.2 st (Y a.1)) (fun s hs => hmiss s (List.mem_cons_of_mem a hs)) X Y hXY

/-- Any list of at most `m + 1` elements in `Fin (m + 2)` omits at least one element of
`Fin (m + 2)` (pigeonhole principle). -/
private theorem exists_omitted_party {m : Nat} {β : Type}
    (seg : List (Fin (m + 2) × β)) (hlen : seg.length ≤ m + 1) :
    ∃ p : Fin (m + 2), ∀ s ∈ seg, s.1 ≠ p := by
  let seen : Finset (Fin (m + 2)) := (seg.map Prod.fst).toFinset
  have hcard : seen.card < (Finset.univ : Finset (Fin (m + 2))).card := by
    have hle : seen.card ≤ (seg.map Prod.fst).length := List.toFinset_card_le _
    rw [List.length_map] at hle
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hssub : seen ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ _, fun heq => by rw [heq] at hcard; exact lt_irrefl _ hcard⟩
  obtain ⟨p, _, hp_not⟩ := Finset.exists_of_ssubset hssub
  refine ⟨p, fun s hs heq => hp_not ?_⟩
  rw [List.mem_toFinset]
  exact List.mem_map.mpr ⟨s, hs, heq⟩

/-- Splits a list into consecutive nonempty chunks of length at most `c` (`c ≥ 1`). -/
def chunkList {α : Type} (c : Nat) (hc : 1 ≤ c) : List α → List (List α)
  | [] => []
  | a :: xs =>
      let taken := (a :: xs).take c
      let rest := (a :: xs).drop c
      taken :: chunkList c hc rest
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- Flattening `chunkList c hc l` recovers `l` identically. -/
theorem flatten_chunkList {α : Type} (c : Nat) (hc : 1 ≤ c) :
    ∀ l : List α, (chunkList c hc l).flatten = l
  | [] => by simp [chunkList]
  | a :: xs => by
      rw [chunkList, List.flatten_cons, flatten_chunkList c hc ((a :: xs).drop c),
        List.take_append_drop]
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- Every chunk returned by `chunkList c hc l` has length at most `c`. -/
theorem mem_chunkList_length_le {α : Type} (c : Nat) (hc : 1 ≤ c) :
    ∀ (l : List α), ∀ seg ∈ chunkList c hc l, seg.length ≤ c
  | [], seg, h => by simp [chunkList] at h
  | a :: xs, seg, h => by
      rw [chunkList, List.mem_cons] at h
      rcases h with rfl | hrest
      · exact List.length_take_le c (a :: xs)
      · exact mem_chunkList_length_le c hc ((a :: xs).drop c) seg hrest
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- Upper bound on the number of chunks produced by `chunkList c hc l`:
`(chunkList c hc l).length ≤ (l.length + c - 1) / c`. -/
theorem chunkList_length_le {α : Type} (c : Nat) (hc : 1 ≤ c) :
    ∀ l : List α, (chunkList c hc l).length ≤ (l.length + c - 1) / c
  | [] => by simp [chunkList]
  | a :: xs => by
      rw [chunkList, List.length_cons]
      by_cases hlt : (a :: xs).length ≤ c
      · have hdrop : (a :: xs).drop c = [] := List.drop_eq_nil_of_le hlt
        rw [hdrop, chunkList, List.length_nil]
        have hpos : c ≤ (a :: xs).length + c - 1 := by simp only [List.length_cons]; omega
        calc
          0 + 1 = c / c := by rw [Nat.zero_add, Nat.div_self hc]
          _ ≤ ((a :: xs).length + c - 1) / c := Nat.div_le_div_right hpos
      · have hgt : c < (a :: xs).length := by omega
        have hih := chunkList_length_le c hc ((a :: xs).drop c)
        rw [List.length_drop] at hih
        have hstep :
            ((a :: xs).length - c + c - 1) / c + 1 = ((a :: xs).length + c - 1) / c := by
          have hsub : (a :: xs).length - c + c - 1 = (a :: xs).length - 1 := by omega
          have hadd : (a :: xs).length + c - 1 = ((a :: xs).length - 1) + c := by omega
          rw [hsub, hadd, Nat.add_div_right _ hc]
        omega
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- A phase-annotated transition function for a `k`-party NOF simulation of a space-`S` BP:
speaker `speaker` computes `trans st X` without seeing `X speaker`. -/
structure NOFPhase (k S : Nat) (α : Type) where
  -- Speaker responsible for simulating this phase.
  speaker : Fin k
  -- State transition function for the phase.
  trans : Fin (2 ^ S) → (Fin k → α) → Fin (2 ^ S)
  -- Cylinder invariance: `trans st` does not depend on coordinate `speaker`.
  indep : ∀ st : Fin (2 ^ S), IsCylinder speaker (fun X => trans st X)

/-- Executes a list of `NOFPhase`s sequentially from initial state `st`. -/
def runNOFPhases {k S : Nat} {α : Type} (st : Fin (2 ^ S))
    (phases : List (NOFPhase k S α)) (X : Fin k → α) : Fin (2 ^ S) :=
  phases.foldl (fun s ph => ph.trans s X) st

/-- Compiles a list of `NOFPhase`s into a `NOFProtocol k α`:
- `0` phases → cost `0`,
- `r ≥ 1` phases → cost `≤ (r - 1) * S + 1` (each non-final speaker sends `S` bits for the state,
  and the final speaker sends `1` bit for `accept`). -/
def compileNOFPhases {k S : Nat} {α : Type} (accept : Fin (2 ^ S) → Bool) :
    Fin (2 ^ S) → List (NOFPhase k S α) → NOFProtocol k α
  | st, [] => NOFProtocol.leaf (accept st)
  | st, [ph] =>
      NOFProtocol.send ph.speaker (fun X => accept (ph.trans st X))
        (isCylinder_comp accept (ph.indep st))
        (NOFProtocol.leaf false) (NOFProtocol.leaf true)
  | st, ph :: ph' :: rest =>
      NOFProtocol.sendBits ph.speaker (fun X => (ph.trans st X).val)
        (isCylinder_comp Fin.val (ph.indep st)) S
        (fun nextSt => compileNOFPhases accept nextSt (ph' :: rest))

/-- `compileNOFPhases` evaluates identically to `accept (runNOFPhases st phases X)`. -/
theorem eval_compileNOFPhases {k S : Nat} {α : Type} (accept : Fin (2 ^ S) → Bool) :
    ∀ (phases : List (NOFPhase k S α)) (st : Fin (2 ^ S)) (X : Fin k → α),
      (compileNOFPhases accept st phases).eval X = accept (runNOFPhases st phases X)
  | [], st, X => rfl
  | [ph], st, X => by
      simp only [compileNOFPhases, NOFProtocol.eval, runNOFPhases, List.foldl_cons, List.foldl_nil]
      cases accept (ph.trans st X) <;> rfl
  | ph :: ph' :: rest, st, X => by
      simp only [compileNOFPhases, runNOFPhases, List.foldl_cons]
      rw [NOFProtocol.eval_sendBits]
      have hmod : (ph.trans st X).val % 2 ^ S = (ph.trans st X).val :=
        Nat.mod_eq_of_lt (ph.trans st X).isLt
      have hfin : (⟨(ph.trans st X).val % 2 ^ S, Nat.mod_lt _ (Nat.pow_pos (by omega))⟩ :
          Fin (2 ^ S)) = ph.trans st X := Fin.ext hmod
      rw [hfin]
      exact eval_compileNOFPhases accept (ph' :: rest) (ph.trans st X) X

/-- Cost bound for `compileNOFPhases`: `r` phases take at most `(r - 1) * S + 1` bits
(and `0` bits when `r = 0`). -/
theorem cost_compileNOFPhases_le {k S : Nat} {α : Type} (accept : Fin (2 ^ S) → Bool) :
    ∀ (phases : List (NOFPhase k S α)) (st : Fin (2 ^ S)),
      (compileNOFPhases accept st phases).cost ≤
        if phases.length = 0 then 0 else (phases.length - 1) * S + 1
  | [], st => by simp [compileNOFPhases, NOFProtocol.cost]
  | [ph], st => by simp [compileNOFPhases, NOFProtocol.cost]
  | ph :: ph' :: rest, st => by
      simp only [compileNOFPhases, List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, Nat.add_sub_cancel]
      have hrec := NOFProtocol.cost_sendBits_le ph.speaker
        (fun X => (ph.trans st X).val)
        (isCylinder_comp Fin.val (ph.indep st)) S
        (rest.length * S + 1)
        (fun nextSt => compileNOFPhases accept nextSt (ph' :: rest))
        (fun nextSt => by
          have h := cost_compileNOFPhases_le accept (ph' :: rest) nextSt
          simpa using h)
      calc
        (NOFProtocol.sendBits ph.speaker _ _ S _).cost
            ≤ S + (rest.length * S + 1) := hrec
        _ = (rest.length + 1) * S + 1 := by ring

/-- **BNS92 Oblivious Branching Program Simulation by `k`-Party NOF Protocols:**
Any `ObliviousBP (m + 2) S n` with `L = bp.steps.length` block-access steps is simulated exactly
by a `(m + 2)`-party NOF protocol of cost at most
`((L + m) / (m + 1) - 1) * S + 1` (and `0` if `L = 0`). -/
theorem obliviousBP_to_nofProtocol {m S n : Nat} (bp : ObliviousBP (m + 2) S n) :
    ∃ π : NOFProtocol (m + 2) (Fin n → Bool),
      (∀ X : Fin (m + 2) → Fin n → Bool, π.eval X = bp.eval X) ∧
      π.cost ≤
        if bp.steps.length = 0 then 0
        else ((bp.steps.length + m) / (m + 1) - 1) * S + 1 := by
  classical
  let chunks := chunkList (m + 1) (by omega) bp.steps
  have hflat : chunks.flatten = bp.steps := flatten_chunkList (m + 1) (by omega) bp.steps
  have hlen_each : ∀ seg ∈ chunks, seg.length ≤ m + 1 :=
    mem_chunkList_length_le (m + 1) (by omega) bp.steps
  have hchunks_len : chunks.length ≤ (bp.steps.length + m) / (m + 1) := by
    have h := chunkList_length_le (m + 1) (by omega) bp.steps
    simpa [Nat.add_sub_assoc (by omega : 1 ≤ m + 1)] using h
  -- Convert each chunk into a `NOFPhase` by picking an omitted party via pigeonhole.
  have hphases_exists :
      ∀ (cs : List (List (Fin (m + 2) × (Fin (2 ^ S) → (Fin n → Bool) → Fin (2 ^ S))))),
        (∀ seg ∈ cs, seg.length ≤ m + 1) →
        ∃ ps : List (NOFPhase (m + 2) S (Fin n → Bool)),
          ps.length = cs.length ∧
          ∀ (st : Fin (2 ^ S)) (X : Fin (m + 2) → Fin n → Bool),
            runNOFPhases st ps X = ObliviousBP.runSteps st cs.flatten X := by
    intro cs
    induction cs with
    | nil =>
        intro _
        exact ⟨[], rfl, fun _ _ => rfl⟩
    | cons seg rest ih =>
        intro hall
        have hseg_len : seg.length ≤ m + 1 := hall seg (List.mem_cons_self ..)
        obtain ⟨p, hp⟩ := exists_omitted_party seg hseg_len
        obtain ⟨ps_rest, hps_len, hps_eval⟩ :=
          ih (fun s hs => hall s (List.mem_cons_of_mem seg hs))
        let ph : NOFPhase (m + 2) S (Fin n → Bool) :=
          { speaker := p
            trans := fun st X => ObliviousBP.runSteps st seg X
            indep := fun st => ObliviousBP.runSteps_isCylinder p st seg hp }
        refine ⟨ph :: ps_rest, by simp [hps_len], fun st X => ?_⟩
        simp only [runNOFPhases, List.foldl_cons, List.flatten_cons,
          ObliviousBP.runSteps_append]
        exact hps_eval (ObliviousBP.runSteps st seg X) X
  obtain ⟨ps, hps_len, hps_eval⟩ := hphases_exists chunks hlen_each
  let π := compileNOFPhases bp.accept bp.start ps
  refine ⟨π, ?_, ?_⟩
  · intro X
    dsimp only [π]
    rw [eval_compileNOFPhases, hps_eval, hflat]
    rfl
  · have hcost := cost_compileNOFPhases_le bp.accept ps bp.start
    by_cases h0 : bp.steps.length = 0
    · have hnil : bp.steps = [] := List.eq_nil_of_length_eq_zero h0
      have hcnil : chunks = [] := by simp [chunks, hnil, chunkList]
      have hps0 : ps.length = 0 := by rw [hps_len, hcnil, List.length_nil]
      simpa [π, h0, hps0] using hcost
    · simp only [h0, ↓reduceIte]
      by_cases hp0 : ps.length = 0
      · simp only [hp0, ↓reduceIte] at hcost
        exact le_trans hcost (Nat.zero_le _)
      · simp only [hp0, ↓reduceIte] at hcost
        have hle : ps.length ≤ (bp.steps.length + m) / (m + 1) := by
          rw [hps_len]; exact hchunks_len
        have hsub : ps.length - 1 ≤ (bp.steps.length + m) / (m + 1) - 1 :=
          Nat.sub_le_sub_right hle 1
        have hmul : (ps.length - 1) * S ≤ ((bp.steps.length + m) / (m + 1) - 1) * S :=
          Nat.mul_le_mul_right S hsub
        exact le_trans hcost (Nat.add_le_add_right hmul 1)

/-- Arithmetic helper: for `t` passes over `m + 2` blocks, chunking by `m + 1` produces
at most `2 * t` chunks. -/
private theorem passes_chunk_bound {m t : Nat} :
    (t * (m + 2) + m) / (m + 1) ≤ 2 * t := by
  have hlt : t * (m + 2) + m < (2 * t + 1) * (m + 1) := by
    have : t * m ≤ 2 * t * m := by nlinarith
    nlinarith
  have hdiv : (t * (m + 2) + m) / (m + 1) < 2 * t + 1 :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < m + 1)).mpr hlt
  omega

/-- **BNS92 Multi-Pass Oblivious Branching-Program Time-Space Trade-Off (`t · S = Ω(n / 4 ^ k)`):**
For every `m ≥ 1` (`k = m + 1 ≥ 2`), every `t ≥ 1`, and every space-`S` oblivious branching
program `bp` making at most `t * (m + 1)` block accesses and computing `gip (m + 1) n`:
`n / 4 ^ m ≤ (2 * t - 1) * S + 1`. -/
theorem bns_bp_timespace_lower_bound {m t S n : Nat} (hm : 1 ≤ m) (_ht : 1 ≤ t)
    (bp : ObliviousBP (m + 1) S n)
    (hsteps : bp.steps.length ≤ t * (m + 1))
    (heq : ∀ X : Fin (m + 1) → Fin n → Bool, bp.eval X = gip (m + 1) n X) :
    n / 4 ^ m ≤ (2 * t - 1) * S + 1 := by
  cases m with
  | zero => omega
  | succ m' =>
      obtain ⟨π, hπ_eval, hπ_cost⟩ := obliviousBP_to_nofProtocol bp
      have hlb := gip_nof_cost_lower_bound (m := m' + 1) (by omega) n π
        (fun X => (hπ_eval X).trans (heq X))
      by_cases h0 : bp.steps.length = 0
      · simp only [h0, ↓reduceIte] at hπ_cost
        omega
      · simp only [h0, ↓reduceIte] at hπ_cost
        have hchunks : (bp.steps.length + m') / (m' + 1) ≤ 2 * t :=
          le_trans (Nat.div_le_div_right (Nat.add_le_add_right hsteps m'))
            (passes_chunk_bound (m := m'))
        have hsub : (bp.steps.length + m') / (m' + 1) - 1 ≤ 2 * t - 1 :=
          Nat.sub_le_sub_right hchunks 1
        have hmul : ((bp.steps.length + m') / (m' + 1) - 1) * S ≤ (2 * t - 1) * S :=
          Nat.mul_le_mul_right S hsub
        omega

/-- **BNS92 `1`-Pass Branching-Program Space Lower Bounds:**
For any `1`-pass space-`S` oblivious branching program (`bp.steps.length ≤ k`) computing:
1. `gip (m + 1) n` (`m ≥ 1`): `n / 4 ^ m ≤ S + 1`;
2. `gip 2 n` (`IP_2`): `n ≤ 2 * (S + 1)`;
3. `gip 3 n` (`GIP_3`): `n / 10 ≤ S + 1`. -/
theorem bns_one_pass_bp_space_lower_bound :
    (∀ {m S n : Nat}, 1 ≤ m → ∀ bp : ObliviousBP (m + 1) S n,
      bp.steps.length ≤ m + 1 →
      (∀ X, bp.eval X = gip (m + 1) n X) → n / 4 ^ m ≤ S + 1) ∧
    (∀ {S n : Nat} (bp : ObliviousBP 2 S n),
      bp.steps.length ≤ 2 →
      (∀ X, bp.eval X = gip 2 n X) → n ≤ 2 * (S + 1)) ∧
    (∀ {S n : Nat} (bp : ObliviousBP 3 S n),
      bp.steps.length ≤ 3 →
      (∀ X, bp.eval X = gip 3 n X) → n / 10 ≤ S + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m S n hm bp hlen heq
    have h := bns_bp_timespace_lower_bound hm (t := 1) (by omega) bp (by simpa using hlen) heq
    simpa using h
  · intro S n bp hlen heq
    obtain ⟨π, hπ_eval, hπ_cost⟩ := obliviousBP_to_nofProtocol (m := 0) bp
    have hlb := ip2_nof_cost_lower_bound n π (fun X => (hπ_eval X).trans (heq X))
    by_cases h0 : bp.steps.length = 0
    · simp only [h0, ↓reduceIte] at hπ_cost
      omega
    · simp only [h0, ↓reduceIte, Nat.add_zero, Nat.zero_add, Nat.div_one] at hπ_cost
      have hsub : bp.steps.length - 1 ≤ 1 := by omega
      have hmul : (bp.steps.length - 1) * S ≤ 1 * S := Nat.mul_le_mul_right S hsub
      omega
  · intro S n bp hlen heq
    obtain ⟨π, hπ_eval, hπ_cost⟩ := obliviousBP_to_nofProtocol (m := 1) bp
    have hlb := (gip3_nof_cost_lower_bound n π (fun X => (hπ_eval X).trans (heq X))).2
    by_cases h0 : bp.steps.length = 0
    · simp only [h0, ↓reduceIte] at hπ_cost
      omega
    · simp only [h0, ↓reduceIte] at hπ_cost
      have hsub : (bp.steps.length + 1) / (1 + 1) - 1 ≤ 1 := by omega
      have hmul : ((bp.steps.length + 1) / (1 + 1) - 1) * S ≤ 1 * S :=
        Nat.mul_le_mul_right S hsub
      omega

end BranchingProgramTradeoff

/-! ## Section 4: BNS92 Logspace PRG Construction and Yao Hybrid Security Proof -/

section BNS92PRG

/-- Exact uniform acceptance probability of predicate `E` on a finite domain `β`. -/
def unifProbFin {β : Type} [Fintype β] (E : β → Bool) : ℚ :=
  ((Finset.univ.filter fun y : β => E y = true).card : ℚ) / (Fintype.card β : ℚ)

/-- Exact generator acceptance probability `Pr_{z ← α}[E (G z) = true]`. -/
def genProbFin {α β : Type} [Fintype α] (G : α → β) (E : β → Bool) : ℚ :=
  unifProbFin (fun z : α => E (G z))

/-- Exact rational distinguishing advantage `|Pr[E (G z)] - Pr[E y]|`. -/
def distAdvFin {α β : Type} [Fintype α] [Fintype β] (G : α → β) (E : β → Bool) : ℚ :=
  |genProbFin G E - unifProbFin E|

/-- `distAdvFin` is always nonnegative. -/
theorem distAdvFin_nonneg {α β : Type} [Fintype α] [Fintype β] (G : α → β) (E : β → Bool) :
    0 ≤ distAdvFin G E :=
  abs_nonneg _

/-- Finite averaging principle: for any nonempty `Finset s` and `f : ι → ℚ`, there exists
`x ∈ s` with `∑ i ∈ s, f i ≤ s.card * f x`. -/
private theorem exists_mem_ge_avg_rat {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℚ) :
    ∃ x ∈ s, ∑ i ∈ s, f i ≤ (s.card : ℚ) * f x := by
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image s f hs
  refine ⟨x, hx, ?_⟩
  calc
    ∑ i ∈ s, f i ≤ ∑ _i ∈ s, f x := Finset.sum_le_sum fun i hi => hmax i hi
    _ = (s.card : ℚ) * f x := by simp

/-- **Single-Bit-Stretch BNS92 Generator (`bnsSingleBitPRG`):**
Maps a `k`-block seed `X : Fin k → Fin n → Bool` (`k * n` bits) to `(X, gip k n X)`
(`k * n + 1` bits). -/
def bnsSingleBitPRG (k n : Nat) (X : Fin k → Fin n → Bool) :
    (Fin k → Fin n → Bool) × Bool :=
  (X, gip k n X)

/-- Any `t`-pass space-`S` oblivious BP distinguisher `D(X, b)` (modeled as a pair of `t`-pass
BPs `bpFalse`, `bpTrue` for the final bit `b ∈ {false, true}`) distinguishes `bnsSingleBitPRG`
from uniform by at most `2 ^ ((2 * t - 1) * S) · ((2 ^ m - 1) / 2 ^ m) ^ (n / 2 ^ m)`. -/
theorem bnsSingleBitPRG_fools_obliviousBP {m t S n : Nat} (_ht : 1 ≤ t)
    (bpOfBit : Bool → ObliviousBP (m + 2) S n)
    (hsteps : ∀ b : Bool, (bpOfBit b).steps.length ≤ t * (m + 2)) :
    (distAdvFin (bnsSingleBitPRG (m + 2) n) (fun p => (bpOfBit p.2).eval p.1)) ^ (2 ^ (m + 1)) ≤
      ((2 : ℚ) ^ ((2 * t - 1) * S)) ^ (2 ^ (m + 1)) *
        (((2 : ℚ) ^ (m + 1) - 1) / ((2 : ℚ) ^ (m + 1))) ^ n := by
  let E : (Fin (m + 2) → Fin n → Bool) × Bool → Bool := fun p => (bpOfBit p.2).eval p.1
  let G := bnsSingleBitPRG (m + 2) n
  let N : ℚ := (Fintype.card (Fin (m + 2) → Fin n → Bool) : ℚ)
  have hNpos : (0 : ℚ) < N := by
    dsimp only [N]
    have : 0 < Fintype.card (Fin (m + 2) → Fin n → Bool) := Fintype.card_pos
    exact_mod_cast this
  -- Relate `genProbFin G E - unifProbFin E` directly to `corrFrac` of `bpOfBit false` and
  -- `bpOfBit true` against `gip (m + 2) n`.
  let pred : Bool → (Fin (m + 2) → Fin n → Bool) → Bool :=
    fun u X => xor (E (X, u)) (!u)
  have hdiff_eq :
      2 * (genProbFin G E - unifProbFin E) =
        ((∑ X : Fin (m + 2) → Fin n → Bool,
            if E (X, gip (m + 2) n X) = true then (1 : ℚ) else 0) -
          (∑ X : Fin (m + 2) → Fin n → Bool,
            if E (X, !gip (m + 2) n X) = true then (1 : ℚ) else 0)) / N := by
    unfold genProbFin unifProbFin
    have hcard_prod :
        (Fintype.card ((Fin (m + 2) → Fin n → Bool) × Bool) : ℚ) = 2 * N := by
      rw [Fintype.card_prod, Fintype.card_bool]
      push_cast [N]
      ring
    rw [hcard_prod]
    have h1 :
        ((Finset.univ.filter fun X : Fin (m + 2) → Fin n → Bool => E (G X) = true).card : ℚ) =
          ∑ X : Fin (m + 2) → Fin n → Bool, if E (X, gip (m + 2) n X) = true then (1 : ℚ) else 0 := by
      rw [Finset.sum_boole]
      rfl
    have h2 :
        ((Finset.univ.filter fun p : (Fin (m + 2) → Fin n → Bool) × Bool => E p = true).card : ℚ) =
          (∑ X : Fin (m + 2) → Fin n → Bool,
            if E (X, gip (m + 2) n X) = true then (1 : ℚ) else 0) +
          (∑ X : Fin (m + 2) → Fin n → Bool,
            if E (X, !gip (m + 2) n X) = true then (1 : ℚ) else 0) := by
      rw [← Finset.sum_add_distrib]
      have hsum_all :
          ((Finset.univ.filter fun p : (Fin (m + 2) → Fin n → Bool) × Bool => E p = true).card : ℚ) =
            ∑ p : (Fin (m + 2) → Fin n → Bool) × Bool, if E p = true then (1 : ℚ) else 0 := by
        rw [Finset.sum_boole]
      rw [hsum_all, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro X _
      rw [Fintype.sum_bool]
      cases gip (m + 2) n X <;> simp [add_comm]
    rw [h1, h2]
    have hNne : N ≠ 0 := ne_of_gt hNpos
    field_simp [hNne]
    ring
  have hsum_u :
      (∑ X : Fin (m + 2) → Fin n → Bool,
          if E (X, gip (m + 2) n X) = true then (1 : ℚ) else 0) -
        (∑ X : Fin (m + 2) → Fin n → Bool,
          if E (X, !gip (m + 2) n X) = true then (1 : ℚ) else 0) =
      (1 / 2 : ℚ) *
        ((∑ X : Fin (m + 2) → Fin n → Bool,
            (boolSign (pred false X) * boolSign (gip (m + 2) n X) : ℚ)) +
          (∑ X : Fin (m + 2) → Fin n → Bool,
            (boolSign (pred true X) * boolSign (gip (m + 2) n X) : ℚ))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro X _
    dsimp only [pred]
    cases hg : gip (m + 2) n X <;> cases h0 : E (X, false) <;> cases h1 : E (X, true) <;>
      simp [h0, h1, boolSign] <;> norm_num
  -- Pick the better of `u = false` and `u = true` by triangle inequality.
  have hchoose : ∃ u : Bool,
      2 * distAdvFin G E ≤
        |(∑ X : Fin (m + 2) → Fin n → Bool,
            (boolSign (pred u X) * boolSign (gip (m + 2) n X) : ℚ))| / N := by
    let sF : ℚ := ∑ X, (boolSign (pred false X) * boolSign (gip (m + 2) n X) : ℚ)
    let sT : ℚ := ∑ X, (boolSign (pred true X) * boolSign (gip (m + 2) n X) : ℚ)
    have htri : 2 * distAdvFin G E ≤ (|sF| + |sT|) / (2 * N) := by
      unfold distAdvFin
      have h2eq : 2 * |genProbFin G E - unifProbFin E| = |2 * (genProbFin G E - unifProbFin E)| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 2)]
      rw [h2eq, hdiff_eq, hsum_u, abs_div, abs_of_pos hNpos, abs_mul,
        abs_of_pos (by norm_num : (0 : ℚ) < 1 / 2)]
      have habs : |sF + sT| ≤ |sF| + |sT| := abs_add_le sF sT
      have hdiv : ((1 / 2 : ℚ) * |sF + sT|) / N = |sF + sT| / (2 * N) := by ring
      rw [hdiv]
      exact div_le_div_of_nonneg_right habs (by positivity)
    by_cases hle : |sF| ≤ |sT|
    · refine ⟨true, le_trans htri ?_⟩
      have h1 : (|sF| + |sT|) / (2 * N) ≤ (|sT| + |sT|) / (2 * N) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h2 : (|sT| + |sT|) / (2 * N) = |sT| / N := by
        have hNne : N ≠ 0 := ne_of_gt hNpos
        field_simp [hNne]
        ring
      exact h2 ▸ h1
    · refine ⟨false, le_trans htri ?_⟩
      have h1 : (|sF| + |sT|) / (2 * N) ≤ (|sF| + |sF|) / (2 * N) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h2 : (|sF| + |sF|) / (2 * N) = |sF| / N := by
        have hNne : N ≠ 0 := ne_of_gt hNpos
        field_simp [hNne]
        ring
      exact h2 ▸ h1
  obtain ⟨u, hu⟩ := hchoose
  obtain ⟨π₀, hπ₀_eval, hπ₀_cost⟩ := obliviousBP_to_nofProtocol (bpOfBit u)
  let π : NOFProtocol (m + 2) (Fin n → Bool) := if u then π₀ else π₀.neg
  have hπ_eval : ∀ X, π.eval X = pred u X := by
    intro X
    cases u <;> simp [π, pred, E, hπ₀_eval]
  have hπ_cost : π.cost ≤ (2 * t - 1) * S + 1 := by
    have hc : π.cost = π₀.cost := by cases u <;> simp [π]
    rw [hc]
    by_cases h0 : (bpOfBit u).steps.length = 0
    · simp only [h0, ↓reduceIte] at hπ₀_cost
      omega
    · simp only [h0, ↓reduceIte] at hπ₀_cost
      have hch : ((bpOfBit u).steps.length + m) / (m + 1) ≤ 2 * t :=
        le_trans (Nat.div_le_div_right (Nat.add_le_add_right (hsteps u) m))
          (passes_chunk_bound (m := m))
      have hsub : ((bpOfBit u).steps.length + m) / (m + 1) - 1 ≤ 2 * t - 1 :=
        Nat.sub_le_sub_right hch 1
      have hmul : (((bpOfBit u).steps.length + m) / (m + 1) - 1) * S ≤ (2 * t - 1) * S :=
        Nat.mul_le_mul_right S hsub
      exact le_trans hπ₀_cost (Nat.add_le_add_right hmul 1)
  have hcorr_eq :
      |(∑ X : Fin (m + 2) → Fin n → Bool,
          (boolSign (pred u X) * boolSign (gip (m + 2) n X) : ℚ))| / N =
        corrFrac π (gip (m + 2) n) := by
    unfold corrFrac corrSum
    have hNeq : N = (Fintype.card (Fin n → Bool) : ℚ) ^ (m + 2) := by
      dsimp only [N]
      rw [Fintype.card_fun, Fintype.card_fin]
      norm_cast
    rw [hNeq]
    congr 1
    simp_rw [← hπ_eval]
    push_cast
    rfl
  rw [hcorr_eq] at hu
  have hcorr_bd := gip_nof_corrFrac_pow_le (m + 1) n π
  have h2pow : (2 * distAdvFin G E) ^ (2 ^ (m + 1)) ≤
      ((2 : ℚ) ^ π.cost) ^ (2 ^ (m + 1)) *
        (((2 : ℚ) ^ (m + 1) - 1) / ((2 : ℚ) ^ (m + 1))) ^ n :=
    le_trans (pow_le_pow_left₀ (mul_nonneg (by norm_num) (distAdvFin_nonneg G E)) hu _) hcorr_bd
  have hcost_pow : (2 : ℚ) ^ π.cost ≤ (2 : ℚ) ^ ((2 * t - 1) * S + 1) :=
    pow_le_pow_right₀ (by norm_num) hπ_cost
  have hcost_mul :
      ((2 : ℚ) ^ π.cost) ^ (2 ^ (m + 1)) ≤
        (2 : ℚ) ^ (2 ^ (m + 1)) * ((2 : ℚ) ^ ((2 * t - 1) * S)) ^ (2 ^ (m + 1)) := by
    have h1 := pow_le_pow_left₀ (by positivity) hcost_pow (2 ^ (m + 1))
    have h2 : ((2 : ℚ) ^ ((2 * t - 1) * S + 1)) ^ (2 ^ (m + 1)) =
        (2 : ℚ) ^ (2 ^ (m + 1)) * ((2 : ℚ) ^ ((2 * t - 1) * S)) ^ (2 ^ (m + 1)) := by
      rw [pow_succ, mul_pow, mul_comm]
    exact h2 ▸ h1
  have hfactor :
      (2 : ℚ) ^ (2 ^ (m + 1)) * (distAdvFin G E) ^ (2 ^ (m + 1)) ≤
        (2 : ℚ) ^ (2 ^ (m + 1)) *
          (((2 : ℚ) ^ ((2 * t - 1) * S)) ^ (2 ^ (m + 1)) *
            (((2 : ℚ) ^ (m + 1) - 1) / ((2 : ℚ) ^ (m + 1))) ^ n) := by
    rw [← mul_pow]
    refine le_trans h2pow ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcost_mul (by
      have hnn : (0 : ℚ) ≤ ((2 : ℚ) ^ (m + 1) - 1) / (2 : ℚ) ^ (m + 1) := by
        apply div_nonneg _ (by positivity)
        have : (1 : ℚ) ≤ (2 : ℚ) ^ (m + 1) := one_le_pow₀ (by norm_num)
        linarith
      exact pow_nonneg hnn n)
  exact le_of_mul_le_mul_left hfactor (by positivity)

/-! ### Multi-Bit Lexicographic Product Generator (`bnsPRG`) and Multi-Pass Bit BPs -/

/-- Most-significant-first base-`q` digit extraction for `idx : Fin (q ^ k)` at coordinate
`j : Fin k`. -/
def baseQDigit (q k : Nat) (hq : 0 < q) (j : Fin k) (idx : Fin (q ^ k)) : Fin q :=
  ⟨(idx.val / q ^ (k - 1 - j.val)) % q, Nat.mod_lt _ hq⟩

/-- **BNS92 Multi-Bit Logspace PRG (`bnsPRG` — Babai–Nisan–Szegedy 1992, Section 5):**
Stretches a seed `w : Fin k → Fin q → Fin n → Bool` (`k * q * n` bits) to `q ^ k` pseudorandom
output bits, outputting `gip k n (fun j => w j (baseQDigit q k hq j idx))` in lexicographic
order of `(a_0, …, a_{k-1}) ∈ (Fin q)^k`. -/
def bnsPRG (k q n : Nat) (hq : 0 < q)
    (w : Fin k → Fin q → Fin n → Bool) (idx : Fin (q ^ k)) : Bool :=
  gip k n (fun j => w j (baseQDigit q k hq j idx))

/-- Lexicographic prefix cut threshold `lexCut q k target r = (target / q ^ (k - r)) * q ^ (k - r)`,
partitioning `[0, target)` into `k` contiguous intervals `[lexCut r, lexCut (r + 1))`. -/
def lexCut (q k target r : Nat) : Nat :=
  (target / q ^ (k - r)) * q ^ (k - r)

/-- `lexCut` starts at `0` whenever `target < q ^ k`. -/
theorem lexCut_zero {q k target : Nat} (ht : target < q ^ k) :
    lexCut q k target 0 = 0 := by
  unfold lexCut
  rw [Nat.sub_zero, Nat.div_eq_of_lt ht, Nat.zero_mul]

/-- `lexCut` ends at `target` at step `r = k`. -/
theorem lexCut_top (q k target : Nat) :
    lexCut q k target k = target := by
  unfold lexCut
  rw [Nat.sub_self, Nat.pow_zero, Nat.div_one, Nat.mul_one]

/-- `lexCut` is monotonically nondecreasing in `r ≤ k`. -/
theorem lexCut_mono {q k target r : Nat} (hr : r < k) :
    lexCut q k target r ≤ lexCut q k target (r + 1) := by
  unfold lexCut
  have hexp : k - r = (k - (r + 1)) + 1 := by omega
  rw [hexp, Nat.pow_succ]
  set B := q ^ (k - (r + 1))
  have hdiv : target / (B * q) = (target / B) / q := (Nat.div_div_eq_div_mul target B q).symm
  rw [hdiv]
  have hmul : (target / B) / q * (B * q) = ((target / B) / q * q) * B := by ring
  rw [hmul]
  exact Nat.mul_le_mul_right B (by rw [Nat.mul_comm]; exact Nat.mul_div_le (target / B) q)

/-- Every index `idx` inside the `r`-th lexicographic interval `[lexCut r, lexCut (r + 1))`
has strictly smaller `r`-th base-`q` digit than `target`, and in particular differs from
`target` at digit `r`. -/
theorem baseQDigit_ne_of_mem_lexInterval {q k : Nat} (hq : 0 < q)
    (target idx : Fin (q ^ k)) {r : Nat} (hr : r < k)
    (hlo : lexCut q k target.val r ≤ idx.val)
    (hhi : idx.val < lexCut q k target.val (r + 1)) :
    baseQDigit q k hq ⟨r, hr⟩ idx ≠ baseQDigit q k hq ⟨r, hr⟩ target := by
  intro heq
  have hval : (idx.val / q ^ (k - 1 - r)) % q = (target.val / q ^ (k - 1 - r)) % q :=
    congrArg Fin.val heq
  set B := q ^ (k - 1 - r)
  have hBpos : 0 < B := Nat.pow_pos hq
  have hsub1 : k - (r + 1) = k - 1 - r := by omega
  have hsub0 : k - r = (k - 1 - r) + 1 := by omega
  unfold lexCut at hlo hhi
  rw [hsub0, Nat.pow_succ] at hlo
  rw [hsub1] at hhi
  change (target.val / (B * q)) * (B * q) ≤ idx.val at hlo
  change idx.val < (target.val / B) * B at hhi
  change (idx.val / B) % q = (target.val / B) % q at hval
  have hdiv0 : target.val / (B * q) = (target.val / B) / q :=
    (Nat.div_div_eq_div_mul target.val B q).symm
  rw [hdiv0] at hlo
  have hlo' : ((target.val / B) / q * q) * B ≤ idx.val := by
    have hmul : (target.val / B) / q * (B * q) = ((target.val / B) / q * q) * B := by ring
    exact hmul ▸ hlo
  have hge_div : (target.val / B) / q * q ≤ idx.val / B :=
    (Nat.le_div_iff_mul_le hBpos).mpr hlo'
  have hlt_div : idx.val / B < target.val / B := by
    by_contra hnot
    have hge : target.val / B ≤ idx.val / B := by omega
    have hmul : (target.val / B) * B ≤ (idx.val / B) * B := Nat.mul_le_mul_right B hge
    have hle : (idx.val / B) * B ≤ idx.val := by rw [Nat.mul_comm]; exact Nat.mul_div_le idx.val B
    omega
  have hdecomp : target.val / B = q * ((target.val / B) / q) + (target.val / B) % q :=
    (Nat.div_add_mod (target.val / B) q).symm
  have hcomm : (target.val / B) / q * q = q * ((target.val / B) / q) := Nat.mul_comm _ _
  have hrem_lt : (target.val / B) % q < q := Nat.mod_lt _ hq
  have hdiff_lt : idx.val / B - q * ((target.val / B) / q) < q := by omega
  have hidx_mod : (idx.val / B) % q = idx.val / B - q * ((target.val / B) / q) := by
    have hadd : idx.val / B =
        q * ((target.val / B) / q) + (idx.val / B - q * ((target.val / B) / q)) := by
      omega
    conv_lhs => rw [hadd]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hdiff_lt]
  omega

/-- A `t`-pass oblivious bit branching program of space `S` (width `2 ^ S`) making `t` sequential
passes over an `M`-bit input `y : Fin M → Bool` (`0, 1, …, M - 1` per pass). -/
structure MultiPassBitBP (t S M : Nat) where
  -- Initial state in `Fin (2 ^ S)`.
  start : Fin (2 ^ S)
  -- Per-pass transition reading bit `i : Fin M`.
  step : Fin t → Fin M → Fin (2 ^ S) → Bool → Fin (2 ^ S)
  -- Final acceptance predicate on `Fin (2 ^ S)`.
  accept : Fin (2 ^ S) → Bool

/-- Executes a single pass's transition function over an arbitrary list of bit indices. -/
def runBitSlice {S M : Nat} (step : Fin M → Fin (2 ^ S) → Bool → Fin (2 ^ S))
    (st : Fin (2 ^ S)) (y : Fin M → Bool) (idxs : List (Fin M)) : Fin (2 ^ S) :=
  idxs.foldl (fun s i => step i s (y i)) st

/-- Concatenating index lists composes `runBitSlice`. -/
theorem runBitSlice_append {S M : Nat} (step : Fin M → Fin (2 ^ S) → Bool → Fin (2 ^ S))
    (st : Fin (2 ^ S)) (y : Fin M → Bool) (xs ys : List (Fin M)) :
    runBitSlice step st y (xs ++ ys) = runBitSlice step (runBitSlice step st y xs) y ys :=
  List.foldl_append

/-- Evaluates a `MultiPassBitBP t S M` on input `y : Fin M → Bool` across all `t` passes. -/
def MultiPassBitBP.eval {t S M : Nat} (B : MultiPassBitBP t S M) (y : Fin M → Bool) : Bool :=
  B.accept ((List.finRange t).foldl
    (fun st p => runBitSlice (B.step p) st y (List.finRange M)) B.start)

/-- Contiguous slice of `Fin M` indices in `[lo, hi)` (for `hi ≤ M`). -/
def finSlice (M lo hi : Nat) (hhi : hi ≤ M) : List (Fin M) :=
  (List.range (hi - lo)).attach.map fun ⟨d, hd⟩ =>
    ⟨lo + d, by
      have hlt : d < hi - lo := List.mem_range.mp hd
      omega⟩

/-- Every index in `finSlice M lo hi hhi` lies in `[lo, hi)`. -/
theorem mem_finSlice_bounds {M lo hi : Nat} (hhi : hi ≤ M) {i : Fin M}
    (hi_mem : i ∈ finSlice M lo hi hhi) :
    lo ≤ i.val ∧ i.val < hi := by
  unfold finSlice at hi_mem
  rw [List.mem_map] at hi_mem
  obtain ⟨⟨d, hd⟩, _, rfl⟩ := hi_mem
  have hlt : d < hi - lo := List.mem_range.mp hd
  dsimp only
  exact ⟨by omega, by omega⟩

/-- Auxiliary: `finSlice M lo hi` mapped by `Fin.val` is `(List.range (hi - lo)).map (lo + ·)`. -/
private theorem map_val_finSlice {M lo hi : Nat} (hhi : hi ≤ M) :
    (finSlice M lo hi hhi).map Fin.val = (List.range (hi - lo)).map (fun d => lo + d) := by
  unfold finSlice
  rw [List.map_map]
  have hcomp :
      (Fin.val ∘ fun x : {d // d ∈ List.range (hi - lo)} =>
        (⟨lo + x.1, by have hlt : x.1 < hi - lo := List.mem_range.mp x.2; omega⟩ : Fin M)) =
        fun x => lo + x.1 := by
    funext ⟨d, hd⟩; rfl
  rw [hcomp]
  exact List.map_attach_eq_pmap.trans (by
    rw [List.pmap_eq_map])

/-- Splitting `finSlice` at an intermediate boundary `lo ≤ mid ≤ hi`. -/
theorem finSlice_append {M lo mid hi : Nat} (h1 : lo ≤ mid) (h2 : mid ≤ hi) (hhi : hi ≤ M) :
    finSlice M lo mid (le_trans h2 hhi) ++ finSlice M mid hi hhi = finSlice M lo hi hhi := by
  apply List.map_injective_iff.mpr Fin.val_injective
  rw [List.map_append, map_val_finSlice, map_val_finSlice, map_val_finSlice]
  have hsub : hi - lo = (mid - lo) + (hi - mid) := by omega
  rw [hsub, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro d _
  simp only [Function.comp]
  omega

/-- `finSlice M 0 M le_rfl` is identically `List.finRange M`. -/
theorem finSlice_full (M : Nat) : finSlice M 0 M le_rfl = List.finRange M := by
  apply List.map_injective_iff.mpr Fin.val_injective
  rw [map_val_finSlice, Nat.sub_zero]
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp

/-- Yao hybrid splicing distribution: takes `G z` on indices `< idx` and uniform `r` on `≥ idx`. -/
def bnsHybrid {α : Type} {M : Nat} (G : α → Fin M → Bool) (idx : Nat)
    (z : α) (r : Fin M → Bool) : Fin M → Bool :=
  fun j => if j.val < idx then G z j else r j

/-- Exact hybrid acceptance probability `Pr_{z, r}[E (bnsHybrid G idx z r) = true]`. -/
def bnsHybridProb {α : Type} [Fintype α] {M : Nat} (G : α → Fin M → Bool)
    (idx : Nat) (E : (Fin M → Bool) → Bool) : ℚ :=
  unifProbFin (fun p : α × (Fin M → Bool) => E (bnsHybrid G idx p.1 p.2))

/-- At `idx = 0`, `bnsHybridProb` equals `unifProbFin E`. -/
theorem bnsHybridProb_zero {α : Type} [Fintype α] [Nonempty α] {M : Nat}
    (G : α → Fin M → Bool) (E : (Fin M → Bool) → Bool) :
    bnsHybridProb G 0 E = unifProbFin E := by
  unfold bnsHybridProb unifProbFin
  have hfilt :
      (Finset.univ.filter fun p : α × (Fin M → Bool) => E (bnsHybrid G 0 p.1 p.2) = true) =
        (Finset.univ : Finset α) ×ˢ
          (Finset.univ.filter fun r : Fin M → Bool => E r = true) := by
    ext ⟨z, r⟩
    have hhyb : bnsHybrid G 0 z r = r := by funext j; simp [bnsHybrid]
    simp [hhyb]
  rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_prod]
  have hα : (Fintype.card α : ℚ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Fintype.card_pos (α := α)))
  push_cast
  field_simp [hα]

/-- At `idx = M`, `bnsHybridProb` equals `genProbFin G E`. -/
theorem bnsHybridProb_full {α : Type} [Fintype α] {M : Nat}
    (G : α → Fin M → Bool) (E : (Fin M → Bool) → Bool) :
    bnsHybridProb G M E = genProbFin G E := by
  unfold bnsHybridProb genProbFin unifProbFin
  have hfilt :
      (Finset.univ.filter fun p : α × (Fin M → Bool) => E (bnsHybrid G M p.1 p.2) = true) =
        (Finset.univ.filter fun z : α => E (G z) = true) ×ˢ
          (Finset.univ : Finset (Fin M → Bool)) := by
    ext ⟨z, r⟩
    have hhyb : bnsHybrid G M z r = G z := by funext j; simp [bnsHybrid, j.isLt]
    simp [hhyb]
  rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_prod]
  have hβ : (Fintype.card (Fin M → Bool) : ℚ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Fintype.card_pos (α := Fin M → Bool)))
  push_cast
  field_simp [hβ]

/-- Yao telescoping identity: `genProbFin G E - unifProbFin E` equals the sum of the `M`
adjacent hybrid differences. -/
theorem genProb_sub_unifProb_eq_sum_hybrid {α : Type} [Fintype α] [Nonempty α] {M : Nat}
    (G : α → Fin M → Bool) (E : (Fin M → Bool) → Bool) :
    genProbFin G E - unifProbFin E =
      ∑ i : Fin M, (bnsHybridProb G (i.val + 1) E - bnsHybridProb G i.val E) := by
  rw [← bnsHybridProb_full G E, ← bnsHybridProb_zero G E]
  have htel : ∀ k : Nat,
      bnsHybridProb G k E - bnsHybridProb G 0 E =
        ∑ i : Fin k, (bnsHybridProb G (i.val + 1) E - bnsHybridProb G i.val E) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hsplit :
            (∑ i : Fin (k + 1), (bnsHybridProb G (i.val + 1) E - bnsHybridProb G i.val E)) =
              (∑ i : Fin k, (bnsHybridProb G (i.val + 1) E - bnsHybridProb G i.val E)) +
                (bnsHybridProb G (k + 1) E - bnsHybridProb G k E) := by
          let e : Option (Fin k) ≃ Fin (k + 1) :=
            { toFun := fun o => o.elim (Fin.last k) Fin.castSucc
              invFun := fun i =>
                if h : i.val < k then some ⟨i.val, h⟩ else none
              left_inv := fun o => by
                cases o with
                | none => simp
                | some j => simp [j.isLt]
              right_inv := fun i => by
                by_cases h : i.val < k
                · simp [h]
                · have hk : (Fin.last k).val = i.val := by simp; omega
                  simp [h, Fin.ext hk] }
          rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_option, add_comm]
          rfl
        rw [hsplit, ← ih]
        ring
  exact htel M

/-- Yao next-bit predictor derived from distinguisher `E`, polarity bit `flip`, target index `i`,
and fixed suffix `r` (depends on `y` ONLY at coordinates `< i`). -/
def bnsNextBitPred {M : Nat} (E : (Fin M → Bool) → Bool) (flip : Bool)
    (i : Fin M) (r y : Fin M → Bool) : Bool :=
  xor (xor (E (fun j => if j.val < i.val then y j else r j)) flip) (!r i)

/-- Exact identity relating one hybrid step `bnsHybridProb (i+1) - bnsHybridProb i` to the
averaged next-bit prediction advantage over `r`. -/
private theorem yao_hybrid_step_identity {α : Type} [Fintype α] [Nonempty α] {M : Nat}
    (G : α → Fin M → Bool) (E : (Fin M → Bool) → Bool) (flip : Bool) (i : Fin M) :
    bnsHybridProb G (i.val + 1) (fun y => xor (E y) flip) -
      bnsHybridProb G i.val (fun y => xor (E y) flip) =
    unifProbFin (fun p : α × (Fin M → Bool) =>
      bnsNextBitPred E flip i p.2 (G p.1) == G p.1 i) - 1 / 2 := by
  let E' : (Fin M → Bool) → Bool := fun y => xor (E y) flip
  let dom := α × (Fin M → Bool)
  let N : ℚ := (Fintype.card dom : ℚ)
  have hNpos : (0 : ℚ) < N := by
    dsimp only [N]
    have : 0 < Fintype.card dom := Fintype.card_pos
    exact_mod_cast this
  -- Involution flipping bit `i` of `r`.
  let flipR : dom → dom := fun p => (p.1, Function.update p.2 i (!p.2 i))
  have hflipR_inv : ∀ p : dom, flipR (flipR p) = p := by
    intro ⟨z, r⟩
    apply Prod.ext
    · rfl
    · funext j
      by_cases hj : j = i
      · subst hj; simp [flipR]
      · simp [flipR, hj]
  -- Re-express `bnsHybridProb G i.val E'` as half the sum of `r i = G z i` and `r i = !G z i`.
  have hsame : ∀ p : dom,
      (if p.2 i = G p.1 i then bnsHybrid G i.val p.1 p.2 else bnsHybrid G i.val p.1 (flipR p).2) =
        bnsHybrid G (i.val + 1) p.1 p.2 := by
    intro ⟨z, r⟩
    funext j
    by_cases hlt : j.val < i.val
    · have hlt' : j.val < i.val + 1 := by omega
      split_ifs <;> simp [bnsHybrid, hlt, hlt']
    · by_cases heq : j = i
      · subst heq
        split_ifs with h
        · simp only [bnsHybrid, lt_irrefl, ↓reduceIte, Nat.lt_add_one]
          exact h
        · simp [bnsHybrid, flipR]
          cases hri : r j <;> cases hgi : G z j <;> simp_all
      · have hgt : ¬(j.val < i.val + 1) := by
          have : j.val ≠ i.val := fun h => heq (Fin.ext h)
          omega
        split_ifs <;> simp [bnsHybrid, hlt, hgt, flipR, heq]
  -- Count directly via `∑ p : dom` paired with `flipR p`.
  let ind : Bool → ℚ := fun b => if b then 1 else 0
  have hprob_sum : ∀ P : dom → Bool, unifProbFin P = (∑ p : dom, ind (P p)) / N := by
    intro P
    unfold unifProbFin
    rw [Finset.sum_boole]
  have h1 : bnsHybridProb G (i.val + 1) E' =
      (∑ p : dom, ind (E' (bnsHybrid G (i.val + 1) p.1 p.2))) / N := hprob_sum _
  have h2 : bnsHybridProb G i.val E' =
      (∑ p : dom, ind (E' (bnsHybrid G i.val p.1 p.2))) / N := hprob_sum _
  have h3 : unifProbFin (fun p : dom => bnsNextBitPred E flip i p.2 (G p.1) == G p.1 i) =
      (∑ p : dom, ind (bnsNextBitPred E flip i p.2 (G p.1) == G p.1 i)) / N := hprob_sum _
  -- Rewrite `∑ p, ind (E' (bnsHybrid (i+1)))` using the involution `p ↦ if r i = G z i then p else flipR p`
  -- by observing that `bnsHybrid (i+1) z r` does not depend on `r i`!
  have hindep_ri : ∀ p : dom,
      bnsHybrid G (i.val + 1) p.1 (flipR p).2 = bnsHybrid G (i.val + 1) p.1 p.2 := by
    intro ⟨z, r⟩
    funext j
    by_cases hlt : j.val < i.val + 1
    · simp [bnsHybrid, hlt]
    · have hne : j ≠ i := fun h => by subst h; omega
      simp [bnsHybrid, hlt, flipR, hne]
  have h2_avg :
      ∑ p : dom, ind (E' (bnsHybrid G i.val p.1 p.2)) =
        (1 / 2 : ℚ) * ∑ p : dom,
          (ind (E' (bnsHybrid G i.val p.1 p.2)) + ind (E' (bnsHybrid G i.val p.1 (flipR p).2))) := by
    have hbij :
        ∑ p : dom, ind (E' (bnsHybrid G i.val p.1 (flipR p).2)) =
          ∑ p : dom, ind (E' (bnsHybrid G i.val p.1 p.2)) := by
      let e : dom ≃ dom :=
        { toFun := flipR, invFun := flipR, left_inv := hflipR_inv, right_inv := hflipR_inv }
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [Finset.sum_add_distrib, hbij]
    ring
  have hpred_eq :
      ∑ p : dom, ind (bnsNextBitPred E flip i p.2 (G p.1) == G p.1 i) =
        (1 / 2 : ℚ) * ∑ p : dom,
          (ind (bnsNextBitPred E flip i p.2 (G p.1) == G p.1 i) +
            ind (bnsNextBitPred E flip i (flipR p).2 (G p.1) == G p.1 i)) := by
    have hbij :
        ∑ p : dom, ind (bnsNextBitPred E flip i (flipR p).2 (G p.1) == G p.1 i) =
          ∑ p : dom, ind (bnsNextBitPred E flip i p.2 (G p.1) == G p.1 i) := by
      let e : dom ≃ dom :=
        { toFun := flipR, invFun := flipR, left_inv := hflipR_inv, right_inv := hflipR_inv }
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [Finset.sum_add_distrib, hbij]
    ring
  have hpointwise : ∀ p : dom,
      ind (E' (bnsHybrid G (i.val + 1) p.1 p.2)) -
        (1 / 2 : ℚ) *
          (ind (E' (bnsHybrid G i.val p.1 p.2)) + ind (E' (bnsHybrid G i.val p.1 (flipR p).2))) =
      (1 / 2 : ℚ) *
        (ind (bnsNextBitPred E flip i p.2 (G p.1) == G p.1 i) +
          ind (bnsNextBitPred E flip i (flipR p).2 (G p.1) == G p.1 i)) - 1 / 2 := by
    intro ⟨z, r⟩
    have hhyb_eq : bnsHybrid G i.val z r = fun j => if j.val < i.val then G z j else r j := rfl
    have hhyb_flip : bnsHybrid G i.val z (flipR (z, r)).2 =
        fun j => if j.val < i.val then G z j else (flipR (z, r)).2 j := rfl
    have h1 := hsame (z, r)
    by_cases hri : r i = G z i
    · have hA : bnsHybrid G i.val z r = bnsHybrid G (i.val + 1) z r := by
        simpa [hri] using h1
      have hflip_ri : (flipR (z, r)).2 i = !G z i := by simp [flipR, hri]
      dsimp only [bnsNextBitPred, E', ind]
      rw [← hhyb_eq, ← hhyb_flip, hA]
      rw [hri, hflip_ri]
      cases E (bnsHybrid G (i.val + 1) z r) <;>
        cases E (bnsHybrid G i.val z (flipR (z, r)).2) <;>
        cases flip <;> cases G z i <;> norm_num
    · have hA : bnsHybrid G i.val z (flipR (z, r)).2 = bnsHybrid G (i.val + 1) z r := by
        simpa [hri] using h1
      have hri' : r i = !G z i := by
        cases hr : r i <;> cases hg : G z i <;> simp_all
      have hflip_ri : (flipR (z, r)).2 i = G z i := by simp [flipR, hri']
      dsimp only [bnsNextBitPred, E', ind]
      rw [← hhyb_eq, ← hhyb_flip, hA]
      rw [hri', hflip_ri]
      cases E (bnsHybrid G (i.val + 1) z r) <;>
        cases E (bnsHybrid G i.val z r) <;>
        cases flip <;> cases G z i <;> norm_num
  rw [h1, h2, h3, h2_avg, hpred_eq]
  have hNne : N ≠ 0 := ne_of_gt hNpos
  have hhalf : (1 / 2 : ℚ) = (∑ _p : dom, (1 / 2 : ℚ)) / N := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [N]
    have hc : (Fintype.card dom : ℚ) ≠ 0 := hNne
    field_simp [hc]
  conv_rhs => arg 2; rw [hhalf]
  rw [← sub_div, ← sub_div]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  exact hpointwise p

/-- **Yao Hybrid Next-Bit Predictor Extraction:**
For any generator `G : α → Fin M → Bool` (`0 < M`) and distinguisher `E : (Fin M → Bool) → Bool`,
there exist `i : Fin M`, `flip : Bool`, and fixed suffix `r₀ : Fin M → Bool` such that
`distAdvFin G E / M ≤ genProbFin G (fun y => bnsNextBitPred E flip i r₀ y == y i) - 1 / 2`. -/
theorem bns_yao_hybrid_predictor {α : Type} [Fintype α] [Nonempty α] {M : Nat} (hM : 0 < M)
    (G : α → Fin M → Bool) (E : (Fin M → Bool) → Bool) :
    ∃ (i : Fin M) (flip : Bool) (r₀ : Fin M → Bool),
      distAdvFin G E / (M : ℚ) ≤
        genProbFin G (fun y => bnsNextBitPred E flip i r₀ y == y i) - 1 / 2 := by
  have hflip_exists :
      ∃ flip : Bool,
        distAdvFin G E =
          genProbFin G (fun y => xor (E y) flip) - unifProbFin (fun y => xor (E y) flip) := by
    unfold distAdvFin
    by_cases hge : 0 ≤ genProbFin G E - unifProbFin E
    · refine ⟨false, ?_⟩
      rw [abs_of_nonneg hge]
      simp
    · refine ⟨true, ?_⟩
      rw [abs_of_neg (lt_of_not_ge hge)]
      have hneg_unif : ∀ {γ : Type} [Fintype γ] [Nonempty γ] (P : γ → Bool),
          unifProbFin (fun x => !P x) = 1 - unifProbFin P := by
        intro γ _ _ P
        unfold unifProbFin
        have hpart := card_filter_add_not (fun x : γ => P x = true)
        have hcomp :
            (Finset.univ.filter fun x : γ => (!P x) = true) =
              Finset.univ.filter (fun x : γ => ¬(P x = true)) := by
          ext x; cases P x <;> simp
        rw [hcomp]
        have hq :
            ((Finset.univ.filter fun x : γ => P x = true).card : ℚ) +
              ((Finset.univ.filter fun x : γ => ¬(P x = true)).card : ℚ) =
              (Fintype.card γ : ℚ) := by
          exact_mod_cast hpart
        have hγ : (Fintype.card γ : ℚ) ≠ 0 := by
          exact_mod_cast (ne_of_gt (Fintype.card_pos (α := γ)))
        field_simp [hγ]
        linarith
      have h1 : genProbFin G (fun y => xor (E y) true) = 1 - genProbFin G E := by
        simpa [genProbFin] using hneg_unif (fun z => E (G z))
      have h2 : unifProbFin (fun y => xor (E y) true) = 1 - unifProbFin E := by
        simpa using hneg_unif E
      rw [h1, h2]
      ring
  obtain ⟨flip, hflip⟩ := hflip_exists
  let E' : (Fin M → Bool) → Bool := fun y => xor (E y) flip
  have hne_fin : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := exists_mem_ge_avg_rat hne_fin
    (fun i : Fin M => bnsHybridProb G (i.val + 1) E' - bnsHybridProb G i.val E')
  rw [← genProb_sub_unifProb_eq_sum_hybrid, ← hflip, Finset.card_univ, Fintype.card_fin] at hi
  have hy := yao_hybrid_step_identity G E flip i
  let accOf : (Fin M → Bool) → ℚ := fun r =>
    genProbFin G (fun y => bnsNextBitPred E flip i r y == y i)
  have havg_r :
      (∑ r : Fin M → Bool, accOf r) / (Fintype.card (Fin M → Bool) : ℚ) =
        unifProbFin (fun p : α × (Fin M → Bool) =>
          bnsNextBitPred E flip i p.2 (G p.1) == G p.1 i) := by
    unfold accOf genProbFin unifProbFin
    rw [← Finset.sum_div, div_div, Fintype.card_prod, Nat.cast_mul, mul_comm (Fintype.card α : ℚ)]
    congr 1
    have hnat :
        ∑ r : Fin M → Bool,
            (Finset.univ.filter fun z : α => (bnsNextBitPred E flip i r (G z) == G z i) = true).card =
          (Finset.univ.filter fun p : α × (Fin M → Bool) =>
            (bnsNextBitPred E flip i p.2 (G p.1) == G p.1 i) = true).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun p : α × (Fin M → Bool) =>
          (bnsNextBitPred E flip i p.2 (G p.1) == G p.1 i) = true)
        (t := (Finset.univ : Finset (Fin M → Bool)))
        (f := Prod.snd) (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      apply Finset.sum_congr rfl
      intro r _
      refine Finset.card_bij (fun z _ => (z, r)) ?_ ?_ ?_
      · intro z hz
        have hzt := (Finset.mem_filter.mp hz).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzt⟩, rfl⟩
      · intro z₁ _ z₂ _ h; exact (Prod.mk.inj h).1
      · intro ⟨z, r'⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨h1, rfl⟩
        exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
    exact_mod_cast hnat
  have hne_r : (Finset.univ : Finset (Fin M → Bool)).Nonempty :=
    ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨r₀, _, hr₀⟩ := exists_mem_ge_avg_rat hne_r accOf
  rw [Finset.card_univ] at hr₀
  have hr_pos : (0 : ℚ) < (Fintype.card (Fin M → Bool) : ℚ) := by
    exact_mod_cast (Fintype.card_pos (α := Fin M → Bool))
  have hr₀_ge : (∑ r : Fin M → Bool, accOf r) / (Fintype.card (Fin M → Bool) : ℚ) ≤ accOf r₀ := by
    rw [div_le_iff₀ hr_pos]
    simpa [mul_comm] using hr₀
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  refine ⟨i, flip, r₀, ?_⟩
  rw [div_le_iff₀ hMpos]
  have h1 : bnsHybridProb G (i.val + 1) E' - bnsHybridProb G i.val E' ≤ accOf r₀ - 1 / 2 := by
    rw [hy, ← havg_r]; linarith
  have h2 : (M : ℚ) * (bnsHybridProb G (i.val + 1) E' - bnsHybridProb G i.val E') ≤
      (M : ℚ) * (accOf r₀ - 1 / 2) :=
    mul_le_mul_of_nonneg_left h1 (le_of_lt hMpos)
  linarith

/-- Merges a `k`-party NOF input `X : Fin k → Fin n → Bool` into the seed table `w` at the
exact slots `baseQDigit q k hq j target`, leaving all other slots equal to `w_out`. -/
def mergeSeedBlocks {k q n : Nat} (hq : 0 < q) (target : Fin (q ^ k))
    (w_out : Fin k → Fin q → Fin n → Bool) (X : Fin k → Fin n → Bool) :
    Fin k → Fin q → Fin n → Bool :=
  fun j c => if c = baseQDigit q k hq j target then X j else w_out j c

/-- Extracting the target `k`-tuple from `mergeSeedBlocks` recovers `X` identically. -/
theorem mergeSeedBlocks_at_target {k q n : Nat} (hq : 0 < q) (target : Fin (q ^ k))
    (w_out : Fin k → Fin q → Fin n → Bool) (X : Fin k → Fin n → Bool) :
    bnsPRG k q n hq (mergeSeedBlocks hq target w_out X) target = gip k n X := by
  unfold bnsPRG mergeSeedBlocks
  congr 1
  funext j
  simp

/-- Any output bit `idx` whose `r`-th digit differs from `target`'s `r`-th digit does NOT
depend on party `r`'s block `X r` under `mergeSeedBlocks`. -/
theorem bnsPRG_mergeSeedBlocks_isCylinder {k q n : Nat} (hq : 0 < q) (target idx : Fin (q ^ k))
    (w_out : Fin k → Fin q → Fin n → Bool) (r : Fin k)
    (hne : baseQDigit q k hq r idx ≠ baseQDigit q k hq r target) :
    IsCylinder r (fun X : Fin k → Fin n → Bool =>
      bnsPRG k q n hq (mergeSeedBlocks hq target w_out X) idx) := by
  intro X Y hXY
  have harg :
      (fun j : Fin k => mergeSeedBlocks hq target w_out X j (baseQDigit q k hq j idx)) =
        (fun j : Fin k => mergeSeedBlocks hq target w_out Y j (baseQDigit q k hq j idx)) := by
    funext j
    unfold mergeSeedBlocks
    by_cases hj : j = r
    · subst hj
      simp only [hne, ↓reduceIte]
    · rw [hXY j hj]
  exact congrArg (gip k n) harg

/-- Fixed-outside averaging over all non-target blocks: for any predicate `Q` on seeds, there
exists a fixing `w_out` such that averaging `Q (mergeSeedBlocks hq target w_out X)` over `X`
is at least `unifProbFin Q`. -/
theorem exists_fixed_outside_blocks_ge {k q n : Nat} (hq : 0 < q) (target : Fin (q ^ k))
    (Q : (Fin k → Fin q → Fin n → Bool) → Bool) :
    ∃ w_out : Fin k → Fin q → Fin n → Bool,
      unifProbFin Q ≤
        unifProbFin (fun X : Fin k → Fin n → Bool => Q (mergeSeedBlocks hq target w_out X)) := by
  let Seed := Fin k → Fin q → Fin n → Bool
  let Inp := Fin k → Fin n → Bool
  let inv : Seed × Inp → Seed × Inp :=
    fun p => (mergeSeedBlocks hq target p.1 p.2, fun j => p.1 j (baseQDigit q k hq j target))
  have hinv : ∀ p : Seed × Inp, inv (inv p) = p := by
    intro ⟨w, X⟩
    apply Prod.ext
    · funext j c
      by_cases hc : c = baseQDigit q k hq j target
      · subst hc; simp [inv, mergeSeedBlocks]
      · simp [inv, mergeSeedBlocks, hc]
    · funext j
      simp [inv, mergeSeedBlocks]
  have hnat :
      ∑ w_out : Seed,
          (Finset.univ.filter fun X : Inp => Q (mergeSeedBlocks hq target w_out X) = true).card =
        Fintype.card Inp * (Finset.univ.filter fun w : Seed => Q w = true).card := by
    have hlhs :
        ∑ w_out : Seed,
            (Finset.univ.filter fun X : Inp => Q (mergeSeedBlocks hq target w_out X) = true).card =
          (Finset.univ.filter fun p : Seed × Inp => Q (inv p).1 = true).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun p : Seed × Inp => Q (inv p).1 = true)
        (t := (Finset.univ : Finset Seed))
        (f := Prod.fst) (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      apply Finset.sum_congr rfl
      intro w _
      refine Finset.card_bij (fun X _ => (w, X)) ?_ ?_ ?_
      · intro X hX
        have hXt := (Finset.mem_filter.mp hX).2
        simp [inv, hXt]
      · intro X₁ _ X₂ _ h; exact (Prod.mk.inj h).2
      · intro ⟨w', X⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨h1, rfl⟩
        exact ⟨X, by simp [inv] at h1; simp [h1], rfl⟩
    have hbij :
        (Finset.univ.filter fun p : Seed × Inp => Q (inv p).1 = true).card =
          (Finset.univ.filter fun p : Seed × Inp => Q p.1 = true).card := by
      refine Finset.card_bij (fun p _ => inv p) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro a _ b _ h
        have := congrArg inv h
        rwa [hinv, hinv] at this
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact ⟨inv b, by simp [hinv, hb], hinv b⟩
    have hrhs :
        (Finset.univ.filter fun p : Seed × Inp => Q p.1 = true).card =
          Fintype.card Inp * (Finset.univ.filter fun w : Seed => Q w = true).card := by
      have heq :
          (Finset.univ.filter fun p : Seed × Inp => Q p.1 = true) =
            (Finset.univ.filter fun w : Seed => Q w = true) ×ˢ (Finset.univ : Finset Inp) := by
        ext ⟨w, X⟩; simp
      rw [heq, Finset.card_product, Finset.card_univ, Nat.mul_comm]
    rw [hlhs, hbij, hrhs]
  have hne : (Finset.univ : Finset Seed).Nonempty := ⟨fun _ _ _ => false, Finset.mem_univ _⟩
  obtain ⟨w_out, _, hw⟩ := exists_mem_ge_avg_rat hne
    (fun w => unifProbFin (fun X : Inp => Q (mergeSeedBlocks hq target w X)))
  rw [Finset.card_univ] at hw
  have hsum_q :
      ∑ w : Seed, unifProbFin (fun X : Inp => Q (mergeSeedBlocks hq target w X)) =
        (Fintype.card Seed : ℚ) * unifProbFin Q := by
    unfold unifProbFin
    rw [← Finset.sum_div]
    have hq_nat :
        (∑ w : Seed,
          ((Finset.univ.filter fun X : Inp => Q (mergeSeedBlocks hq target w X) = true).card : ℚ)) =
          (Fintype.card Inp : ℚ) *
            ((Finset.univ.filter fun w : Seed => Q w = true).card : ℚ) := by
      exact_mod_cast hnat
    rw [hq_nat]
    have hI : (Fintype.card Inp : ℚ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Fintype.card_pos (α := Inp)))
    have hS : (Fintype.card Seed : ℚ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Fintype.card_pos (α := Seed)))
    dsimp only [Seed] at hS ⊢
    field_simp [hI, hS]
  rw [hsum_q] at hw
  have hSpos : (0 : ℚ) < (Fintype.card Seed : ℚ) := by
    exact_mod_cast (Fintype.card_pos (α := Seed))
  exact ⟨w_out, le_of_mul_le_mul_left hw hSpos⟩

/-- Compiles a single pass of a space-`S` `MultiPassBitBP` over the hybrid input
`y_X j := if j < target then bnsPRG (mergeSeedBlocks w_out X) j else r₀ j` into `m + 1`
`NOFPhase`s (one per party `0, …, m`), absorbing the constant suffix `[target, q ^ (m + 1))`
into party `m`'s final phase. -/
private def compileOnePassHybridPhases {m q n S : Nat} (hq : 0 < q)
    (target : Fin (q ^ (m + 1))) (w_out : Fin (m + 1) → Fin q → Fin n → Bool)
    (r₀ : Fin (q ^ (m + 1)) → Bool)
    (step : Fin (q ^ (m + 1)) → Fin (2 ^ S) → Bool → Fin (2 ^ S)) :
    List (NOFPhase (m + 1) S (Fin n → Bool)) :=
  let yOf : (Fin (m + 1) → Fin n → Bool) → Fin (q ^ (m + 1)) → Bool := fun X j =>
    if j.val < target.val then bnsPRG (m + 1) q n hq (mergeSeedBlocks hq target w_out X) j
    else r₀ j
  let prefixSlices : List (NOFPhase (m + 1) S (Fin n → Bool)) :=
    (List.finRange m).map fun (r : Fin m) =>
      have hcut_le : lexCut q (m + 1) target.val (r.val + 1) ≤ q ^ (m + 1) := by
        have hle : lexCut q (m + 1) target.val (r.val + 1) ≤ target.val := by
          unfold lexCut
          rw [Nat.mul_comm]
          exact Nat.mul_div_le _ _
        exact le_trans hle (le_of_lt target.isLt)
      let sl := finSlice (q ^ (m + 1))
        (lexCut q (m + 1) target.val r.val)
        (lexCut q (m + 1) target.val (r.val + 1)) hcut_le
      { speaker := r.castSucc
        trans := fun st X => runBitSlice step st (yOf X) sl
        indep := fun st X Y hXY => by
          unfold runBitSlice
          suffices hagree : ∀ (l : List (Fin (q ^ (m + 1)))) (s : Fin (2 ^ S)),
              (∀ j ∈ l, yOf X j = yOf Y j) →
              l.foldl (fun s i => step i s (yOf X i)) s =
                l.foldl (fun s i => step i s (yOf Y i)) s by
            apply hagree sl st
            intro j hj
            obtain ⟨hlo, hhi⟩ := mem_finSlice_bounds hcut_le hj
            have hne := baseQDigit_ne_of_mem_lexInterval hq target j
              (by omega : r.val < m + 1) hlo hhi
            have hcyl := bnsPRG_mergeSeedBlocks_isCylinder hq target j w_out r.castSucc hne X Y hXY
            dsimp only [yOf]
            split_ifs
            · exact hcyl
            · rfl
          intro l
          induction l with
          | nil => intro _ _; rfl
          | cons a xs ih =>
              intro s hall
              simp only [List.foldl_cons, hall a (List.mem_cons_self ..)]
              exact ih _ (fun j hj => hall j (List.mem_cons_of_mem a hj)) }
  let lastPhase : NOFPhase (m + 1) S (Fin n → Bool) :=
    let slLast := finSlice (q ^ (m + 1))
      (lexCut q (m + 1) target.val m) (q ^ (m + 1)) le_rfl
    { speaker := Fin.last m
      trans := fun st X => runBitSlice step st (yOf X) slLast
      indep := fun st X Y hXY => by
        unfold runBitSlice
        suffices hagree : ∀ (l : List (Fin (q ^ (m + 1)))) (s : Fin (2 ^ S)),
            (∀ j ∈ l, yOf X j = yOf Y j) →
            l.foldl (fun s i => step i s (yOf X i)) s =
              l.foldl (fun s i => step i s (yOf Y i)) s by
          apply hagree slLast st
          intro j hj
          obtain ⟨hlo, _⟩ := mem_finSlice_bounds le_rfl hj
          dsimp only [yOf]
          split_ifs with hlt
          · have htop : lexCut q (m + 1) target.val (m + 1) = target.val :=
              lexCut_top q (m + 1) target.val
            have hne := baseQDigit_ne_of_mem_lexInterval hq target j
              (by omega : m < m + 1) hlo (by rwa [htop])
            exact bnsPRG_mergeSeedBlocks_isCylinder hq target j w_out (Fin.last m) hne X Y hXY
          · rfl
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons a xs ih =>
            intro s hall
            simp only [List.foldl_cons, hall a (List.mem_cons_self ..)]
            exact ih _ (fun j hj => hall j (List.mem_cons_of_mem a hj)) }
  prefixSlices ++ [lastPhase]

/-- `compileOnePassHybridPhases` has exact length `m + 1` and evaluates identically to one
full pass `runBitSlice step st yOf (List.finRange (q ^ (m + 1)))`. -/
private theorem compileOnePassHybridPhases_spec {m q n S : Nat} (hq : 0 < q)
    (target : Fin (q ^ (m + 1))) (w_out : Fin (m + 1) → Fin q → Fin n → Bool)
    (r₀ : Fin (q ^ (m + 1)) → Bool)
    (step : Fin (q ^ (m + 1)) → Fin (2 ^ S) → Bool → Fin (2 ^ S)) :
    (compileOnePassHybridPhases hq target w_out r₀ step).length = m + 1 ∧
      ∀ (st : Fin (2 ^ S)) (X : Fin (m + 1) → Fin n → Bool),
        runNOFPhases st (compileOnePassHybridPhases hq target w_out r₀ step) X =
          runBitSlice step st
            (fun j => if j.val < target.val
              then bnsPRG (m + 1) q n hq (mergeSeedBlocks hq target w_out X) j
              else r₀ j)
            (List.finRange (q ^ (m + 1))) := by
  let M := q ^ (m + 1)
  let yOf : (Fin (m + 1) → Fin n → Bool) → Fin M → Bool := fun X j =>
    if j.val < target.val then bnsPRG (m + 1) q n hq (mergeSeedBlocks hq target w_out X) j
    else r₀ j
  refine ⟨by simp [compileOnePassHybridPhases], fun st X => ?_⟩
  -- Prove by induction on `u ≤ m` that running the first `u` prefix phases equals `finSlice M 0 (lexCut u)`.
  have hcut_le_M : ∀ u : Nat, u ≤ m + 1 → lexCut q (m + 1) target.val u ≤ M := by
    intro u _
    have hle : lexCut q (m + 1) target.val u ≤ target.val := by
      unfold lexCut; rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
    exact le_trans hle (le_of_lt target.isLt)
  have hpref : ∀ (u : Nat) (hu : u ≤ m),
      ((List.finRange u).map fun r : Fin u =>
          finSlice M (lexCut q (m + 1) target.val r.val)
            (lexCut q (m + 1) target.val (r.val + 1)) (hcut_le_M (r.val + 1) (by omega))).flatten =
        finSlice M 0 (lexCut q (m + 1) target.val u) (hcut_le_M u (by omega)) := by
    intro u
    induction u with
    | zero =>
        intro _
        simp only [List.finRange_zero, List.map_nil, List.flatten_nil]
        have hz : lexCut q (m + 1) target.val 0 = 0 := lexCut_zero target.isLt
        unfold finSlice
        simp [hz]
    | succ u ih =>
        intro hu
        rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.flatten_append,
          List.flatten_singleton, List.map_map]
        have hih := ih (by omega)
        have heq_map :
            (List.finRange u).map
              ((fun r : Fin (u + 1) =>
                  finSlice M (lexCut q (m + 1) target.val r.val)
                    (lexCut q (m + 1) target.val (r.val + 1)) (hcut_le_M (r.val + 1) (by omega))) ∘
                Fin.castSucc) =
              (List.finRange u).map fun r : Fin u =>
                finSlice M (lexCut q (m + 1) target.val r.val)
                  (lexCut q (m + 1) target.val (r.val + 1)) (hcut_le_M (r.val + 1) (by omega)) := by
          apply List.map_congr_left
          intro r _
          rfl
        rw [heq_map, hih]
        exact finSlice_append (Nat.zero_le _)
          (lexCut_mono (by omega : u < m + 1)) (hcut_le_M (u + 1) (by omega))
  -- Relate `runNOFPhases` on `compileOnePassHybridPhases` to `runBitSlice` on the flattened slices.
  have hfold_map : ∀ (l : List (List (Fin M))) (s : Fin (2 ^ S)),
      l.foldl (fun acc sl => runBitSlice step acc (yOf X) sl) s =
        runBitSlice step s (yOf X) l.flatten := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons sl rest ih =>
        intro s
        simp only [List.foldl_cons, List.flatten_cons, runBitSlice_append]
        exact ih _
  unfold compileOnePassHybridPhases runNOFPhases
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
  have hfold_eq :
      (List.finRange m).foldl
          (fun s (r : Fin m) =>
            runBitSlice step s (yOf X)
              (finSlice M (lexCut q (m + 1) target.val r.val)
                (lexCut q (m + 1) target.val (r.val + 1)) (hcut_le_M (r.val + 1) (by omega)))) st =
        runBitSlice step st (yOf X)
          ((List.finRange m).map fun r : Fin m =>
            finSlice M (lexCut q (m + 1) target.val r.val)
              (lexCut q (m + 1) target.val (r.val + 1)) (hcut_le_M (r.val + 1) (by omega))).flatten := by
    rw [← hfold_map, List.foldl_map]
  change runBitSlice step
      ((List.finRange m).foldl
        (fun s (r : Fin m) =>
          runBitSlice step s (yOf X)
            (finSlice M (lexCut q (m + 1) target.val r.val)
              (lexCut q (m + 1) target.val (r.val + 1)) (hcut_le_M (r.val + 1) (by omega)))) st)
      (yOf X) (finSlice M (lexCut q (m + 1) target.val m) M le_rfl) =
    runBitSlice step st (yOf X) (List.finRange M)
  rw [hfold_eq, hpref m le_rfl, ← runBitSlice_append,
    finSlice_append (Nat.zero_le _) (hcut_le_M m (by omega)) le_rfl, finSlice_full]

/-- **BNS92 Logspace PRG Theorem for `t`-Pass Space-`S` Oblivious Branching Programs
(Babai–Nisan–Szegedy 1992, Theorem 2):**
For every `m : Nat` (`k = m + 1`), `q ≥ 1`, `n : Nat`, `t ≥ 1`, space `S`, and every `t`-pass
space-`S` oblivious bit branching program `B` on `q ^ (m + 1)` bits:
`(distAdvFin (bnsPRG (m + 1) q n hq) B.eval) ^ (2 ^ m) ≤
  (q ^ (m + 1) · 2 ^ ((t * (m + 1) - 1) * S)) ^ (2 ^ m) · ((2 ^ m - 1) / 2 ^ m) ^ n`. -/
theorem bns92_prg_fools_t_pass_bp {m q n t S : Nat} (hq : 0 < q) (ht : 1 ≤ t)
    (B : MultiPassBitBP t S (q ^ (m + 1))) :
    (distAdvFin (bnsPRG (m + 1) q n hq) B.eval) ^ (2 ^ m) ≤
      (((q ^ (m + 1) : Nat) : ℚ) * ((2 : ℚ) ^ ((t * (m + 1) - 1) * S))) ^ (2 ^ m) *
        (((2 : ℚ) ^ m - 1) / ((2 : ℚ) ^ m)) ^ n := by
  let M := q ^ (m + 1)
  have hMpos : 0 < M := Nat.pow_pos hq
  -- Step 1: Yao hybrid next-bit predictor extraction.
  obtain ⟨target, flip, r₀, hyao⟩ :=
    bns_yao_hybrid_predictor hMpos (bnsPRG (m + 1) q n hq) B.eval
  -- Step 2: Fix all outside blocks `w_out` preserving prediction probability.
  obtain ⟨w_out, hout⟩ :=
    exists_fixed_outside_blocks_ge hq target
      (fun w => bnsNextBitPred B.eval flip target r₀ (bnsPRG (m + 1) q n hq w) ==
        bnsPRG (m + 1) q n hq w target)
  have hpred_adv :
      distAdvFin (bnsPRG (m + 1) q n hq) B.eval / (M : ℚ) ≤
        unifProbFin (fun X : Fin (m + 1) → Fin n → Bool =>
          bnsNextBitPred B.eval flip target r₀
            (bnsPRG (m + 1) q n hq (mergeSeedBlocks hq target w_out X)) == gip (m + 1) n X) -
          1 / 2 := by
    have heq_gip :
        (fun X : Fin (m + 1) → Fin n → Bool =>
          bnsNextBitPred B.eval flip target r₀
            (bnsPRG (m + 1) q n hq (mergeSeedBlocks hq target w_out X)) ==
              bnsPRG (m + 1) q n hq (mergeSeedBlocks hq target w_out X) target) =
        (fun X : Fin (m + 1) → Fin n → Bool =>
          bnsNextBitPred B.eval flip target r₀
            (bnsPRG (m + 1) q n hq (mergeSeedBlocks hq target w_out X)) == gip (m + 1) n X) := by
      funext X
      rw [mergeSeedBlocks_at_target]
    rw [← heq_gip]
    exact le_trans hyao (sub_le_sub_right hout _)
  -- Step 3: Compile the `t`-pass hybrid predictor into a `(m + 1)`-party NOF protocol of
  -- cost `≤ (t * (m + 1) - 1) * S + 1`.
  let allPhases : List (NOFPhase (m + 1) S (Fin n → Bool)) :=
    ((List.finRange t).map fun p =>
      compileOnePassHybridPhases hq target w_out r₀ (B.step p)).flatten
  let outPred : Fin (2 ^ S) → Bool := fun st => xor (xor (B.accept st) flip) (!r₀ target)
  let π := compileNOFPhases outPred B.start allPhases
  have hphases_len : allPhases.length = t * (m + 1) := by
    unfold allPhases
    rw [List.length_flatten, List.map_map]
    have heach :
        (List.finRange t).map
            (List.length ∘ fun p => compileOnePassHybridPhases hq target w_out r₀ (B.step p)) =
          List.replicate t (m + 1) := by
      apply List.ext_getElem (by simp)
      intro j hj1 hj2
      simp only [List.getElem_map, Function.comp, List.getElem_replicate]
      exact (compileOnePassHybridPhases_spec hq target w_out r₀ _).1
    rw [heach, List.sum_replicate]
    rfl
  have hπ_cost : π.cost ≤ (t * (m + 1) - 1) * S + 1 := by
    have hc := cost_compileNOFPhases_le outPred allPhases B.start
    rw [hphases_len] at hc
    have hpos : t * (m + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero m)
    simp only [hpos, ↓reduceIte] at hc
    exact hc
  have hπ_eval : ∀ X : Fin (m + 1) → Fin n → Bool,
      π.eval X = bnsNextBitPred B.eval flip target r₀
        (bnsPRG (m + 1) q n hq (mergeSeedBlocks hq target w_out X)) := by
    intro X
    dsimp only [π]
    rw [eval_compileNOFPhases]
    let yX : Fin M → Bool := fun j =>
      if j.val < target.val
      then bnsPRG (m + 1) q n hq (mergeSeedBlocks hq target w_out X) j
      else r₀ j
    have hrun :
        runNOFPhases B.start allPhases X =
          (List.finRange t).foldl
            (fun st p => runBitSlice (B.step p) st yX (List.finRange M)) B.start := by
      unfold allPhases runNOFPhases
      have hflat_fold :
          ∀ (l : List (Fin t)) (s : Fin (2 ^ S)),
            ((l.map fun p => compileOnePassHybridPhases hq target w_out r₀ (B.step p)).flatten).foldl
              (fun acc ph => ph.trans acc X) s =
            l.foldl (fun acc p => runBitSlice (B.step p) acc yX (List.finRange M)) s := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons p rest ih =>
            intro s
            simp only [List.map_cons, List.flatten_cons, List.foldl_append, List.foldl_cons]
            have h1 := (compileOnePassHybridPhases_spec hq target w_out r₀ (B.step p)).2 s X
            change (((rest.map fun p =>
              compileOnePassHybridPhases hq target w_out r₀ (B.step p)).flatten).foldl
              (fun acc ph => ph.trans acc X)
              (runNOFPhases s (compileOnePassHybridPhases hq target w_out r₀ (B.step p)) X)) = _
            rw [h1]
            exact ih _
      exact hflat_fold (List.finRange t) B.start
    dsimp only [outPred, bnsNextBitPred, MultiPassBitBP.eval]
    rw [hrun]
  -- Step 4: Connect prediction advantage to `corrFrac π (gip (m + 1) n)` and apply BNS92 bound.
  have hcorr_ge :
      2 * (distAdvFin (bnsPRG (m + 1) q n hq) B.eval / (M : ℚ)) ≤
        corrFrac π (gip (m + 1) n) := by
    rw [corrFrac_eq_two_mul_adv]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine le_trans hpred_adv (le_trans ?_ (le_abs_self _))
    have hcard_eq :
        (Finset.univ.filter fun X : Fin (m + 1) → Fin n → Bool =>
            (bnsNextBitPred B.eval flip target r₀
              (bnsPRG (m + 1) q n hq (mergeSeedBlocks hq target w_out X)) ==
                gip (m + 1) n X) = true) =
          Finset.univ.filter fun X : Fin (m + 1) → Fin n → Bool =>
            π.eval X = gip (m + 1) n X := by
      ext X
      simp [hπ_eval X]
    unfold unifProbFin
    rw [hcard_eq, Fintype.card_fun, Fintype.card_fin]
    norm_cast
  have hcorr_bd := gip_nof_corrFrac_pow_le m n π
  have hMpos_q : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hMpos
  have hpow := le_trans
    (pow_le_pow_left₀
      (mul_nonneg (by norm_num) (div_nonneg (distAdvFin_nonneg _ _) (le_of_lt hMpos_q)))
      hcorr_ge (2 ^ m)) hcorr_bd
  have hcost_pow : (2 : ℚ) ^ π.cost ≤ (2 : ℚ) ^ ((t * (m + 1) - 1) * S + 1) :=
    pow_le_pow_right₀ (by norm_num) hπ_cost
  have hbase_nn : (0 : ℚ) ≤ ((2 : ℚ) ^ m - 1) / ((2 : ℚ) ^ m) := by
    apply div_nonneg _ (by positivity)
    have : (1 : ℚ) ≤ (2 : ℚ) ^ m := one_le_pow₀ (by norm_num)
    linarith
  have hcancel :
      (distAdvFin (bnsPRG (m + 1) q n hq) B.eval / (M : ℚ)) ^ (2 ^ m) ≤
        ((2 : ℚ) ^ ((t * (m + 1) - 1) * S)) ^ (2 ^ m) *
          (((2 : ℚ) ^ m - 1) / ((2 : ℚ) ^ m)) ^ n := by
    have hstep1 :
        (2 : ℚ) ^ (2 ^ m) * (distAdvFin (bnsPRG (m + 1) q n hq) B.eval / (M : ℚ)) ^ (2 ^ m) ≤
          (2 : ℚ) ^ (2 ^ m) *
            (((2 : ℚ) ^ ((t * (m + 1) - 1) * S)) ^ (2 ^ m) *
              (((2 : ℚ) ^ m - 1) / ((2 : ℚ) ^ m)) ^ n) := by
      rw [← mul_pow]
      refine le_trans hpow ?_
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hbase_nn n)
      have h1 := pow_le_pow_left₀ (by positivity) hcost_pow (2 ^ m)
      have h2 : ((2 : ℚ) ^ ((t * (m + 1) - 1) * S + 1)) ^ (2 ^ m) =
          (2 : ℚ) ^ (2 ^ m) * ((2 : ℚ) ^ ((t * (m + 1) - 1) * S)) ^ (2 ^ m) := by
        rw [pow_succ, mul_pow, mul_comm]
      exact h2 ▸ h1
    exact le_of_mul_le_mul_left hstep1 (by positivity)
  rw [div_pow, div_le_iff₀ (pow_pos hMpos_q (2 ^ m))] at hcancel
  calc
    (distAdvFin (bnsPRG (m + 1) q n hq) B.eval) ^ (2 ^ m)
        ≤ ((2 : ℚ) ^ ((t * (m + 1) - 1) * S)) ^ (2 ^ m) *
            (((2 : ℚ) ^ m - 1) / ((2 : ℚ) ^ m)) ^ n * (M : ℚ) ^ (2 ^ m) := hcancel
    _ = ((M : ℚ) * (2 : ℚ) ^ ((t * (m + 1) - 1) * S)) ^ (2 ^ m) *
          (((2 : ℚ) ^ m - 1) / ((2 : ℚ) ^ m)) ^ n := by
          rw [mul_pow]; ring

/-- **BNS92 `1`-Pass Logspace PRG Specialization (`t = 1`):**
For every `m : Nat`, `q ≥ 1`, `n`, space `S`, and `1`-pass space-`S` oblivious branching
program `B` on `q ^ (m + 1)` bits:
`(distAdvFin (bnsPRG (m + 1) q n hq) B.eval) ^ (2 ^ m) ≤
  (q ^ (m + 1) · 2 ^ (m * S)) ^ (2 ^ m) · ((2 ^ m - 1) / 2 ^ m) ^ n`. -/
theorem bns92_prg_fools_one_pass_bp {m q n S : Nat} (hq : 0 < q)
    (B : MultiPassBitBP 1 S (q ^ (m + 1))) :
    (distAdvFin (bnsPRG (m + 1) q n hq) B.eval) ^ (2 ^ m) ≤
      (((q ^ (m + 1) : Nat) : ℚ) * ((2 : ℚ) ^ (m * S))) ^ (2 ^ m) *
        (((2 : ℚ) ^ m - 1) / ((2 : ℚ) ^ m)) ^ n := by
  have h := bns92_prg_fools_t_pass_bp (m := m) (q := q) (n := n) (t := 1) (S := S) hq (by omega) B
  simpa using h

/-- **Explicit Strict-Stretch BNS92 PRG Existence (`seedLen < outputLen`, error `< 1 / E`):**
For every `m ≥ 1` (`k = m + 1 ≥ 2`), space bound `S`, and inverse error `E ≥ 1`, there exist
parameters `q ≥ 1` and `n` such that `bnsPRG (m + 1) q n` strictly stretches `(m + 1) * q * n`
seed bits to `q ^ (m + 1)` output bits while fooling every `1`-pass space-`S` oblivious
branching program to distinguishing advantage `< 1 / E`. -/
theorem bns92_prg_nontrivial_stretch_exists {m S E : Nat} (hm : 1 ≤ m) (hE : 1 ≤ E) :
    ∃ (q n : Nat) (hq : 0 < q),
      (m + 1) * q * n < q ^ (m + 1) ∧
      ∀ B : MultiPassBitBP 1 S (q ^ (m + 1)),
        distAdvFin (bnsPRG (m + 1) q n hq) B.eval < 1 / (E : ℚ) := by
  -- Choose `q = 2 ^ c` large enough that `q ^ m > (m + 1) * n` where `n` grows linearly in `c`.
  let M := 2 ^ m
  have hM : 2 ≤ M := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    simpa [M] using this
  -- Fix `c` so that `2 ^ c > (m + 1) * (4 ^ m * (m * S + E + 1) + 4 ^ m * (m + 1) * c + 1)`.
  let A := (m + 1) * (4 ^ m * (m * S + E + 2))
  let Bcoef := (m + 1) * (4 ^ m * (m + 1))
  have hlin_pow : ∀ u : Nat, 2 * u + 1 ≤ 2 ^ (u + 2) := by
    intro u
    induction u with
    | zero => norm_num
    | succ u ih =>
        have hpos : 2 ≤ 2 ^ (u + 2) := by
          have : 2 ^ 1 ≤ 2 ^ (u + 2) := Nat.pow_le_pow_right (by omega) (by omega)
          simpa using this
        rw [Nat.pow_succ, Nat.mul_two]
        omega
  have hsq_le_pow : ∀ u : Nat, u * u < 2 ^ (u + 2) := by
    intro u
    induction u with
    | zero => norm_num
    | succ u ih =>
        rw [Nat.pow_succ, Nat.mul_two]
        have hl := hlin_pow u
        nlinarith
  let c := A + Bcoef + 5
  let q := 2 ^ c
  have hq : 0 < q := Nat.pow_pos (by omega)
  let bits := (m + 1) * c + m * S + E + 1
  let n := 4 ^ m * bits
  refine ⟨q, n, hq, ?_, ?_⟩
  · -- Prove `(m + 1) * q * n < q ^ (m + 1)`, i.e. `(m + 1) * n < q ^ m`.
    have hq_pow : q ^ (m + 1) = q * q ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hqm : q ≤ q ^ m := by
      conv_lhs => rw [← Nat.pow_one q]
      exact Nat.pow_le_pow_right hq hm
    have hlin_lt : (m + 1) * n < q := by
      have h1 : (m + 1) * n ≤ A + Bcoef * c := by
        dsimp only [n, bits, A, Bcoef]
        have : (m + 1) * (4 ^ m * ((m + 1) * c + m * S + E + 1)) =
            (m + 1) * (4 ^ m * (m * S + E + 1)) + (m + 1) * (4 ^ m * (m + 1)) * c := by ring
        rw [this]
        have hle : (m + 1) * (4 ^ m * (m * S + E + 1)) ≤ (m + 1) * (4 ^ m * (m * S + E + 2)) := by
          gcongr; omega
        omega
      have h2 : A + Bcoef * c ≤ (A + Bcoef + 3) * (A + Bcoef + 3) := by
        dsimp only [c]
        nlinarith
      have h3 : (A + Bcoef + 3) * (A + Bcoef + 3) < 2 ^ c := hsq_le_pow (A + Bcoef + 3)
      exact lt_of_le_of_lt (le_trans h1 h2) h3
    rw [hq_pow]
    calc
      (m + 1) * q * n = q * ((m + 1) * n) := by ring
      _ < q * q := Nat.mul_lt_mul_of_pos_left hlin_lt hq
      _ ≤ q * q ^ m := Nat.mul_le_mul_left q hqm
  · -- Prove `distAdvFin < 1 / E` from `bns92_prg_fools_one_pass_bp`.
    intro B
    have hbd := bns92_prg_fools_one_pass_bp (m := m) (q := q) (n := n) (S := S) hq B
    have hEpos : (0 : ℚ) < (E : ℚ) := by exact_mod_cast hE
    -- Show `((q ^ (m + 1) * 2 ^ (m * S) * E) ^ (2 ^ m)) * ((M - 1) / M) ^ n < 1`.
    have hE_le : E ≤ 2 ^ E := le_of_lt Nat.lt_two_pow_self
    have hprod_le : (q ^ (m + 1) : ℚ) * (2 : ℚ) ^ (m * S) * (E : ℚ) < (2 : ℚ) ^ bits := by
      have hq_eq : (q ^ (m + 1) : ℚ) = (2 : ℚ) ^ ((m + 1) * c) := by
        have hnat : q ^ (m + 1) = 2 ^ ((m + 1) * c) := by
          dsimp only [q]
          rw [← Nat.pow_mul, Nat.mul_comm]
        exact_mod_cast hnat
      rw [hq_eq]
      have hEq : (E : ℚ) ≤ (2 : ℚ) ^ E := by exact_mod_cast hE_le
      have h1 : (2 : ℚ) ^ ((m + 1) * c) * (2 : ℚ) ^ (m * S) * (E : ℚ) ≤
          (2 : ℚ) ^ ((m + 1) * c) * (2 : ℚ) ^ (m * S) * (2 : ℚ) ^ E :=
        mul_le_mul_of_nonneg_left hEq (by positivity)
      have h2 : (2 : ℚ) ^ ((m + 1) * c) * (2 : ℚ) ^ (m * S) * (2 : ℚ) ^ E =
          (2 : ℚ) ^ ((m + 1) * c + m * S + E) := by
        rw [← pow_add, ← pow_add]
      have h3 : (2 : ℚ) ^ ((m + 1) * c + m * S + E) < (2 : ℚ) ^ bits := by
        dsimp only [bits]
        exact pow_lt_pow_right₀ (by norm_num) (by omega)
      linarith
    have hbernoulli : (2 : ℚ) * ((M : ℚ) - 1) ^ M ≤ (M : ℚ) ^ M := by
      have hnat := two_mul_pred_pow_le hM
      have hcast : ((M - 1 : Nat) : ℚ) = (M : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ M)]
        norm_cast
      rw [← hcast]
      exact_mod_cast hnat
    have hdecay : (((M : ℚ) - 1) / (M : ℚ)) ^ n ≤ 1 / ((2 : ℚ) ^ (M * bits)) := by
      have hn_eq : n = M * (M * bits) := by
        dsimp only [n, M]
        have h4 : 4 ^ m = 2 ^ m * 2 ^ m := Nat.mul_pow 2 2 m
        rw [h4, Nat.mul_assoc]
      rw [hn_eq, pow_mul]
      have hbase : (((M : ℚ) - 1) / (M : ℚ)) ^ M ≤ 1 / 2 := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℚ) < 2)]
        linarith
      have hnn : (0 : ℚ) ≤ (((M : ℚ) - 1) / (M : ℚ)) ^ M := by
        apply pow_nonneg
        apply div_nonneg _ (by positivity)
        have : (1 : ℚ) ≤ (M : ℚ) := by exact_mod_cast (by omega : 1 ≤ M)
        linarith
      have hpow := pow_le_pow_left₀ hnn hbase (M * bits)
      simpa [one_div, inv_pow] using hpow
    have hlt_pow :
        (distAdvFin (bnsPRG (m + 1) q n hq) B.eval) ^ M < (1 / (E : ℚ)) ^ M := by
      have hM_eq : (2 : ℚ) ^ m = (M : ℚ) := by norm_cast
      rw [hM_eq] at hbd
      have h1 :
          (((q ^ (m + 1) : Nat) : ℚ) * (2 : ℚ) ^ (m * S)) ^ M *
            (((M : ℚ) - 1) / (M : ℚ)) ^ n * (E : ℚ) ^ M < 1 := by
        have hlhs_eq :
            (((q ^ (m + 1) : Nat) : ℚ) * (2 : ℚ) ^ (m * S)) ^ M *
                (((M : ℚ) - 1) / (M : ℚ)) ^ n * (E : ℚ) ^ M =
              (((q ^ (m + 1) : ℚ) * (2 : ℚ) ^ (m * S) * (E : ℚ)) ^ M) *
                (((M : ℚ) - 1) / (M : ℚ)) ^ n := by
          push_cast
          rw [mul_pow, mul_pow]
          ring
        rw [hlhs_eq]
        have hpow_lt :
            ((q ^ (m + 1) : ℚ) * (2 : ℚ) ^ (m * S) * (E : ℚ)) ^ M <
              ((2 : ℚ) ^ bits) ^ M :=
          pow_lt_pow_left₀ hprod_le (by positivity) (by omega)
        have h2eq : ((2 : ℚ) ^ bits) ^ M = (2 : ℚ) ^ (M * bits) := by
          rw [← pow_mul, Nat.mul_comm]
        rw [h2eq] at hpow_lt
        have hdec_pos : (0 : ℚ) < (((M : ℚ) - 1) / (M : ℚ)) ^ n := by
          apply pow_pos
          apply div_pos _ (by positivity)
          have : (2 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
          linarith
        calc
          ((q ^ (m + 1) : ℚ) * (2 : ℚ) ^ (m * S) * (E : ℚ)) ^ M *
              (((M : ℚ) - 1) / (M : ℚ)) ^ n
              < (2 : ℚ) ^ (M * bits) * (((M : ℚ) - 1) / (M : ℚ)) ^ n :=
                mul_lt_mul_of_pos_right hpow_lt hdec_pos
          _ ≤ (2 : ℚ) ^ (M * bits) * (1 / (2 : ℚ) ^ (M * bits)) :=
                mul_le_mul_of_nonneg_left hdecay (by positivity)
          _ = 1 := by field_simp
      have h2 : (distAdvFin (bnsPRG (m + 1) q n hq) B.eval) ^ M * (E : ℚ) ^ M < 1 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hbd (by positivity)) h1
      have hEpow_pos : (0 : ℚ) < (E : ℚ) ^ M := by positivity
      rw [div_pow, one_pow, lt_div_iff₀ hEpow_pos]
      exact h2
    by_contra hnot
    have hge : 1 / (E : ℚ) ≤ distAdvFin (bnsPRG (m + 1) q n hq) B.eval := le_of_not_gt hnot
    have hpow_ge := pow_le_pow_left₀ (by positivity) hge M
    linarith

end BNS92PRG

end PNP.BNS92GIPLowerBoundAndBranchingTradeoffCore
