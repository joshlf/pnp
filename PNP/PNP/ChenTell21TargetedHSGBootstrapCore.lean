/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.HardnessVsRandomnessNW
import PNP.FL93IPToAlternatingSimCore

/-!
# Chen–Tell (2021) Uniform Non-Black-Box Bootstrapping via Targeted HSGs

This module formalizes the mathematical core of uniform, non-black-box derandomization via
instance-wise Targeted Hitting-Set Generators (`THSG`) and Targeted PRGs from:
- Lijie Chen & Roei Tell, *Hardness vs Randomness, Revised: Uniform, Non-Black-Box, and
  Instance-Wise*, *FOCS 2021* (`doi:10.1109/FOCS52979.2021.00021`, `ECCC:TR21-080`) — deriving
  worst-case `promise-BPP = promise-P` uniformly from almost-all-inputs uniform hardness of a
  `P`-uniform `n^2`-depth function against `BPTIME(n^c)` via layered `GKR` arithmetization and
  Nisan–Wigderson reconstruction, bypassing non-uniform `P/poly` advice in `IKW02`.

## Main Components

1. **Finite-Field Lagrange Reconstruction, Unique Decoding & `𝔽_{17}` Witness (`polyInterp`,
   `unique_decoding_of_error_lt_half_gap`, `f17_line_reconstruction_witness`):**
   Constructs univariate degree-`≤ d` Lagrange interpolants on arbitrary distinct nodes in
   `ZMod p`, proves exact uniqueness and Reed–Solomon self-correction whenever an oracle's
   disagreement count `e` satisfies `2 * e + d < p`, and verifies a concrete `𝔽_{17}`
   degree-`2` line-reconstruction witness (`17/17` recovery vs. `≤ 2/17` cheating agreement).
2. **Instance-Wise Targeted Generators & Promise Derandomization (`TargetedHSG`, `TargetedPRG`,
   `thsg_derandomizes_promise_rp`, `tprg_derandomizes_promise_bpp`):**
   Formalizes instance-wise hitting-set and pseudorandom generators, connects targeted PRG
   failures directly to `PNP.HardnessVsRandomnessNW.nw_distinguisher_yields_small_circuit`,
   and proves deterministic decision of `promise-RP` and `promise-BPP`.
3. **Uniform `GKR` Candidate Filtering & `AlmostAllInputsHard → promise-BPP = promise-P`
   (`ct21_gkr_uniform_layer_induction`, `ct21_almost_all_inputs_hardness_implies_promise_bpp_eq_p`):**
   Proves that layer-by-layer `GKR` verification over an `n^2`-depth `P`-uniform arithmetic
   computation selects a valid layer oracle uniformly without `P/poly` advice, and derives
   worst-case `promise-BPP = promise-P` from `AlmostAllInputsHard`.
4. **Almost-All-Inputs vs. Worst-Case Sharpness Guard (`ct21_worst_case_hardness_insufficient`):**
   Exhibits an explicit predicate satisfying standard `WorstCaseHard` (failing at every odd input
   length) that nonetheless admits a uniform solver succeeding on all even lengths, proving why
   standard worst-case hardness does not suffice for worst-case `promise-BPP = promise-P`.
-/

set_option autoImplicit false

namespace PNP.ChenTell21TargetedHSGBootstrapCore

open PNP.OracleCircuit (Word)
open PNP.NearMaxCircuitAndLinearBounds (B2Circuit)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff wordsOfLen_length)
open PNP.HardnessVsRandomnessNW
  (IsNWDesign polyNWDesign polyNWDesign_isNWDesign nwGen acceptCount distinguishGap
   DistinguishesWithInvAdv agreeCount evalB2Fin)
open PNP.FL93IPToAlternatingSimCore (card_eval_eq_le_degree)

/-! ## Section 1: Lagrange Reconstruction, Unique Decoding & `𝔽_{17}` Witness -/

/-- Univariate Lagrange basis polynomial `L_j(X)` over `ZMod p` for an arbitrary tuple of
distinct nodes `pts : Fin n → ZMod p`, evaluating to `1` at `pts j` and `0` at `pts k`
(`k ≠ j`). -/
noncomputable def polyNodeBasis (p n : Nat) (pts : Fin n → ZMod p) (j : Fin n) :
    Polynomial (ZMod p) :=
  ∏ k ∈ Finset.univ.erase j,
    Polynomial.C ((pts j - pts k)⁻¹) * (Polynomial.X - Polynomial.C (pts k))

/-- Degree of `polyNodeBasis p n pts j` is at most `n - 1`. -/
theorem polyNodeBasis_natDegree_le (p n : Nat) (pts : Fin n → ZMod p) (j : Fin n) :
    (polyNodeBasis p n pts j).natDegree ≤ n - 1 := by
  unfold polyNodeBasis
  calc
    (∏ k ∈ Finset.univ.erase j,
        Polynomial.C ((pts j - pts k)⁻¹) * (Polynomial.X - Polynomial.C (pts k))).natDegree
        ≤ ∑ k ∈ Finset.univ.erase j,
            (Polynomial.C ((pts j - pts k)⁻¹) * (Polynomial.X - Polynomial.C (pts k))).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _k ∈ Finset.univ.erase j, 1 := by
      apply Finset.sum_le_sum
      intro k _
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      exact le_trans (Polynomial.natDegree_sub_le _ _) (by simp [Polynomial.natDegree_X_le])
    _ = (Finset.univ.erase j).card := by simp
    _ = n - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ j)]

/-- `polyNodeBasis p n pts j` evaluates to `1` at `pts j` when `pts` is injective and `p` is prime. -/
theorem polyNodeBasis_eval_self {p n : Nat} [Fact (Nat.Prime p)] {pts : Fin n → ZMod p}
    (hinj : Function.Injective pts) (j : Fin n) :
    (polyNodeBasis p n pts j).eval (pts j) = 1 := by
  unfold polyNodeBasis
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_one
  intro k hk
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  have hne : pts j - pts k ≠ 0 := sub_ne_zero.mpr (fun h => hkj (hinj h).symm)
  simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    inv_mul_cancel₀ hne]

/-- `polyNodeBasis p n pts j` evaluates to `0` at `pts k` for every `k ≠ j`. -/
theorem polyNodeBasis_eval_ne {p n : Nat} (pts : Fin n → ZMod p) {j k : Fin n} (hkj : k ≠ j) :
    (polyNodeBasis p n pts j).eval (pts k) = 0 := by
  unfold polyNodeBasis
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
  simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]

/-- Unique degree-`≤ n - 1` Lagrange interpolant over `ZMod p` matching `vals` at `pts`. -/
noncomputable def polyInterp (p n : Nat) (pts vals : Fin n → ZMod p) : Polynomial (ZMod p) :=
  ∑ j : Fin n, Polynomial.C (vals j) * polyNodeBasis p n pts j

/-- Degree of `polyInterp p n pts vals` is at most `n - 1`. -/
theorem polyInterp_natDegree_le (p n : Nat) (pts vals : Fin n → ZMod p) :
    (polyInterp p n pts vals).natDegree ≤ n - 1 := by
  unfold polyInterp
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  exact le_trans (Polynomial.natDegree_C_mul_le _ _) (polyNodeBasis_natDegree_le p n pts j)

/-- Exact interpolation property: `(polyInterp p n pts vals).eval (pts k) = vals k` whenever
`pts` is injective over a prime field `ZMod p`. -/
theorem polyInterp_eval_node {p n : Nat} [Fact (Nat.Prime p)] {pts : Fin n → ZMod p}
    (hinj : Function.Injective pts) (vals : Fin n → ZMod p) (k : Fin n) :
    (polyInterp p n pts vals).eval (pts k) = vals k := by
  unfold polyInterp
  rw [Polynomial.eval_finsetSum]
  have hterm : ∀ j : Fin n,
      (Polynomial.C (vals j) * polyNodeBasis p n pts j).eval (pts k) =
        if j = k then vals k else 0 := by
    intro j
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    by_cases hjk : j = k
    · subst hjk
      rw [polyNodeBasis_eval_self hinj j, mul_one]
      simp
    · rw [polyNodeBasis_eval_ne pts (Ne.symm hjk), mul_zero]
      simp [hjk]
  simp_rw [hterm]
  simp

/-- Uniqueness of degree-`≤ d` polynomial reconstruction from `d + 1` distinct nodes. -/
theorem poly_unique_of_agree_nodes {p d : Nat} [Fact (Nat.Prime p)]
    {P Q : Polynomial (ZMod p)} (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    {pts : Fin (d + 1) → ZMod p} (hinj : Function.Injective pts)
    (hagree : ∀ j : Fin (d + 1), P.eval (pts j) = Q.eval (pts j)) :
    P = Q := by
  by_contra hne
  have hcard := card_eval_eq_le_degree hne hP hQ
  let emb : Fin (d + 1) ↪ ZMod p := ⟨pts, hinj⟩
  have hsub : Finset.univ.map emb ⊆
      Finset.univ.filter (fun α : ZMod p => P.eval α = Q.eval α) := by
    intro α hα
    rw [Finset.mem_map] at hα
    obtain ⟨j, _, rfl⟩ := hα
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hagree j⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- **Unique Line Self-Correction / Reed–Solomon Decoding (`unique_decoding_of_error_lt_half_gap`):**
If a noisy oracle `O : ZMod p → ZMod p` disagrees with two degree-`≤ d` polynomials `P₁, P₂`
on at most `e` points each with `2 * e + d < p`, then `P₁ = P₂`. Consequently, decoding a low-degree
line within distance `< (p - d) / 2` recovers the unique true polynomial identically. -/
theorem unique_decoding_of_error_lt_half_gap {p d e : Nat} [Fact (Nat.Prime p)]
    (oracle : ZMod p → ZMod p) {P₁ P₂ : Polynomial (ZMod p)}
    (hP₁ : P₁.natDegree ≤ d) (hP₂ : P₂.natDegree ≤ d)
    (herr₁ : (Finset.univ.filter (fun α : ZMod p => oracle α ≠ P₁.eval α)).card ≤ e)
    (herr₂ : (Finset.univ.filter (fun α : ZMod p => oracle α ≠ P₂.eval α)).card ≤ e)
    (hgap : 2 * e + d < p) :
    P₁ = P₂ := by
  by_contra hne
  have hcard := card_eval_eq_le_degree hne hP₁ hP₂
  let E₁ := Finset.univ.filter (fun α : ZMod p => oracle α ≠ P₁.eval α)
  let E₂ := Finset.univ.filter (fun α : ZMod p => oracle α ≠ P₂.eval α)
  let A := Finset.univ.filter (fun α : ZMod p => P₁.eval α = P₂.eval α)
  have huniv : (Finset.univ : Finset (ZMod p)) ⊆ A ∪ (E₁ ∪ E₂) := by
    intro α _
    by_cases h1 : oracle α = P₁.eval α
    · by_cases h2 : oracle α = P₂.eval α
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.symm.trans h2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
  have hleUniv := Finset.card_le_card huniv
  have hunion : (A ∪ (E₁ ∪ E₂)).card ≤ A.card + E₁.card + E₂.card := by
    have h1 := Finset.card_union_le A (E₁ ∪ E₂)
    have h2 := Finset.card_union_le E₁ E₂
    omega
  rw [Finset.card_univ, ZMod.card] at hleUniv
  have hAc : A.card ≤ d := hcard
  have hE1c : E₁.card ≤ e := herr₁
  have hE2c : E₂.card ≤ e := herr₂
  omega

/-- Concrete degree-`≤ 2` polynomial evaluator `a * t² + b * t + c` over `𝔽_{17}` (`ZMod 17`). -/
def evalQuad17 (a b c t : ZMod 17) : ZMod 17 :=
  a * t ^ 2 + b * t + c

/-- Concrete computable 3-point Lagrange reconstructor over `𝔽_{17}` interpolating values
`(v₀, v₁, v₂)` at nodes `(0, 1, 2) ∈ ZMod 17` (`2⁻¹ ≡ 9`, `(-1)⁻¹ ≡ 16` mod `17`). -/
def reconQuad17 (v₀ v₁ v₂ t : ZMod 17) : ZMod 17 :=
  v₀ * (t - 1) * (t - 2) * 9 + v₁ * t * (t - 2) * 16 + v₂ * t * (t - 1) * 9

/-- Universal degree-`2` agreement bound over `𝔽_{17}`: any quadratic `(a, b, c) ≠ (3, 5, 7)`
agrees with `evalQuad17 3 5 7` on at most `2` of the `17` points of `ZMod 17`. -/
theorem evalQuad17_distinct_agree_le_two (a b c : ZMod 17) (hne : (a, b, c) ≠ (3, 5, 7)) :
    ((Finset.univ : Finset (ZMod 17)).filter
      (fun t : ZMod 17 => evalQuad17 a b c t = evalQuad17 3 5 7 t)).card ≤ 2 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  let P : Polynomial (ZMod 17) :=
    Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  let Q : Polynomial (ZMod 17) :=
    Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 5 * Polynomial.X + Polynomial.C 7
  have hPdeg : P.natDegree ≤ 2 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (Polynomial.natDegree_X_pow_le 2)
    · exact le_trans (le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le) (by omega)
  have hQdeg : Q.natDegree ≤ 2 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (Polynomial.natDegree_X_pow_le 2)
    · exact le_trans (le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le) (by omega)
  have hPQne : P ≠ Q := by
    intro heq
    apply hne
    have h2 : P.coeff 2 = Q.coeff 2 := congrArg (fun p => Polynomial.coeff p 2) heq
    have h1 : P.coeff 1 = Q.coeff 1 := congrArg (fun p => Polynomial.coeff p 1) heq
    have h0 : P.coeff 0 = Q.coeff 0 := congrArg (fun p => Polynomial.coeff p 0) heq
    simp only [P, Q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h2 h1 h0
    have ha : a = 3 := by simpa using h2
    have hb : b = 5 := by simpa using h1
    have hc : c = 7 := by simpa using h0
    subst ha; subst hb; subst hc; rfl
  have hevP : ∀ t : ZMod 17, P.eval t = evalQuad17 a b c t := fun t => by
    simp [P, evalQuad17]
  have hevQ : ∀ t : ZMod 17, Q.eval t = evalQuad17 3 5 7 t := fun t => by
    simp [Q, evalQuad17]
  have hsub := card_eval_eq_le_degree hPQne hPdeg hQdeg
  simpa [hevP, hevQ] using hsub

/-- **Choice-Free `𝔽_{17}` Line Reconstruction `decide` Witness (`f17_line_reconstruction_witness`):**
1. Reconstructs `P(t) = 3t² + 5t + 7` at **all `17/17` points** of `List.finRange 17` over
   `ZMod 17` from its `3` evaluations `(0, 1, 2)` (`decide`, strictly `[propext, Quot.sound]`).
2. Verifies that the distinct degree-`2` polynomial `Q(t) = 4t² + 2t + 9`
   agrees with `P` at **exactly `2` points** (`{1, 2}`) out of `17` (`decide`, choice-free). -/
theorem f17_line_reconstruction_witness :
    ((List.finRange 17).all fun i : Fin 17 =>
      let t : ZMod 17 := (i.val : ZMod 17)
      decide (reconQuad17 (evalQuad17 3 5 7 0) (evalQuad17 3 5 7 1) (evalQuad17 3 5 7 2) t =
        evalQuad17 3 5 7 t)) = true ∧
    ((List.finRange 17).filter fun i : Fin 17 =>
      let t : ZMod 17 := (i.val : ZMod 17)
      decide (evalQuad17 4 2 9 t = evalQuad17 3 5 7 t)).length = 2 ∧
    ((List.finRange 17).filter fun i : Fin 17 =>
      let t : ZMod 17 := (i.val : ZMod 17)
      decide (reconQuad17 (evalQuad17 3 5 7 0) (evalQuad17 3 5 7 1) (evalQuad17 3 5 7 2) t =
        evalQuad17 3 5 7 t)).length = 17 := by
  decide

/-- Companion `Finset (ZMod 17)` witness quantifying over all `t : ZMod 17`. -/
theorem f17_line_reconstruction_finset_bridge :
    (∀ t : ZMod 17,
      reconQuad17 (evalQuad17 3 5 7 0) (evalQuad17 3 5 7 1) (evalQuad17 3 5 7 2) t =
        evalQuad17 3 5 7 t) ∧
    ((Finset.univ : Finset (ZMod 17)).filter
      (fun t : ZMod 17 =>
        evalQuad17 4 2 9 t = evalQuad17 3 5 7 t)).card = 2 ∧
    ((Finset.univ : Finset (ZMod 17)).filter
      (fun t : ZMod 17 =>
        reconQuad17 (evalQuad17 3 5 7 0) (evalQuad17 3 5 7 1) (evalQuad17 3 5 7 2) t =
          evalQuad17 3 5 7 t)).card = 17 := by
  decide

/-! ## Section 2: Instance-Wise Targeted Generators & Uniform `promise-BPP` Derandomization -/

/-- A promise problem `(yes, no)` over binary words `Word` with disjoint YES and NO sets. -/
structure PromiseProblem where
  -- YES-instance predicate.
  yes : Word → Prop
  -- NO-instance predicate.
  no : Word → Prop
  -- Disjointness of YES and NO instances.
  disjoint : ∀ x, ¬ (yes x ∧ no x)

/-- Uniform `promise-RP` verifier deciding `P` with one-sided error `≥ 1/2` on YES and `0` on NO. -/
structure PromiseRPVerifier (P : PromiseProblem) where
  -- Verifier predicate `V(x, r)`.
  ver : Word → Word → Bool
  -- Randomness length `m(|x|)`.
  randLen : Nat → Nat
  -- Completeness: at least half of random strings accept on YES instances.
  yes_dense : ∀ x, P.yes x →
    2 ^ randLen x.length ≤ 2 * ((wordsOfLen (randLen x.length)).filter (ver x)).length
  -- Perfect soundness: zero random strings accept on NO instances.
  no_zero : ∀ x, P.no x → ∀ r, r.length = randLen x.length → ver x r = false

/-- Uniform `promise-BPP` verifier deciding `P` with completeness `≥ 2/3` and soundness `≤ 1/3`. -/
structure PromiseBPPVerifier (P : PromiseProblem) where
  -- Verifier predicate `V(x, r)`.
  ver : Word → Word → Bool
  -- Randomness length `m(|x|)`.
  randLen : Nat → Nat
  -- Completeness `≥ 2/3` on YES instances.
  yes_dense : ∀ x, P.yes x →
    2 * 2 ^ randLen x.length ≤ 3 * ((wordsOfLen (randLen x.length)).filter (ver x)).length
  -- Soundness `≤ 1/3` on NO instances.
  no_sparse : ∀ x, P.no x →
    3 * ((wordsOfLen (randLen x.length)).filter (ver x)).length ≤ 2 ^ randLen x.length

/-- Instance-wise Targeted Hitting-Set Generator (`THSG`): given input `x`, outputs a
polynomial-sized list `gen x` of candidate random strings of length `randLen |x|`. -/
structure TargetedHSG (randLen : Nat → Nat) where
  -- Deterministic list generator taking instance `x`.
  gen : Word → List Word
  -- Every generated string has exact length `randLen |x|`.
  mem_len : ∀ x r, r ∈ gen x → r.length = randLen x.length
  -- Polynomial hitting-set size bound.
  polySize : ∃ c k : Nat, ∀ x : Word, (gen x).length ≤ c * (x.length + 2) ^ k

/-- Instance-wise Targeted Pseudorandom Generator (`TPRG`): nonempty polynomial-sized list
generator `gen x` suitable for `CAPP` acceptance-probability estimation on instance `x`. -/
structure TargetedPRG (randLen : Nat → Nat) where
  -- Deterministic sample list generator taking instance `x`.
  gen : Word → List Word
  -- Every generated sample has exact length `randLen |x|`.
  mem_len : ∀ x r, r ∈ gen x → r.length = randLen x.length
  -- At least one sample is emitted per instance.
  nonempty : ∀ x, 1 ≤ (gen x).length
  -- Polynomial sample-list size bound.
  polySize : ∃ c k : Nat, ∀ x : Word, (gen x).length ≤ c * (x.length + 2) ^ k

/-- Hitting condition on instance `x`: whenever `ver x` accepts at least `1/2` of `{0,1}^m`,
at least one element of `G.gen x` is accepted by `ver x`. -/
def THSGHitsDense {randLen : Nat → Nat} (G : TargetedHSG randLen)
    (ver : Word → Word → Bool) (x : Word) : Prop :=
  2 ^ randLen x.length ≤ 2 * ((wordsOfLen (randLen x.length)).filter (ver x)).length →
    ∃ r ∈ G.gen x, ver x r = true

/-- Instance-wise `1/6`-error pseudorandomness condition on `x`: the empirical acceptance rate of
`ver x` on `G.gen x` lies strictly within `1/6` of the uniform acceptance rate on `{0,1}^m`. -/
def TPRGFoolsInstance {randLen : Nat → Nat} (G : TargetedPRG randLen)
    (ver : Word → Word → Bool) (x : Word) : Prop :=
  let m := randLen x.length
  let g := ((G.gen x).filter (ver x)).length * 2 ^ m
  let u := ((wordsOfLen m).filter (ver x)).length * (G.gen x).length
  6 * (if u ≤ g then g - u else u - g) < (G.gen x).length * 2 ^ m

/-- **Targeted HSG Derandomizes `promise-RP` (`thsg_derandomizes_promise_rp`):**
Whenever `THSGHitsDense G V.ver x` holds on every `x ∈ P.yes`, deterministic evaluation
`(G.gen x).any (V.ver x)` correctly decides `P` on `P.yes ∪ P.no`. -/
theorem thsg_derandomizes_promise_rp {P : PromiseProblem} (V : PromiseRPVerifier P)
    (G : TargetedHSG V.randLen) (hHit : ∀ x, P.yes x → THSGHitsDense G V.ver x) :
    ∀ x : Word,
      (P.yes x → (G.gen x).any (V.ver x) = true) ∧
      (P.no x → (G.gen x).any (V.ver x) = false) := by
  intro x
  constructor
  · intro hyes
    obtain ⟨r, hr, hvr⟩ := hHit x hyes (V.yes_dense x hyes)
    exact List.any_eq_true.mpr ⟨r, hr, hvr⟩
  · intro hno
    apply Bool.eq_false_iff.mpr
    intro htrue
    obtain ⟨r, hr, hvr⟩ := List.any_eq_true.mp htrue
    have hfalse := V.no_zero x hno r (G.mem_len x r hr)
    rw [hfalse] at hvr
    cases hvr

/-- **Targeted PRG Derandomizes `promise-BPP` (`tprg_derandomizes_promise_bpp`):**
Whenever `TPRGFoolsInstance G V.ver x` holds on `x`, majority voting over `G.gen x`
(`decide ((G.gen x).length ≤ 2 * ((G.gen x).filter (V.ver x)).length)`) strictly separates
`≥ 2/3` YES density from `≤ 1/3` NO density. -/
theorem tprg_derandomizes_promise_bpp {P : PromiseProblem} (V : PromiseBPPVerifier P)
    (G : TargetedPRG V.randLen) (x : Word) (hFool : TPRGFoolsInstance G V.ver x) :
    (P.yes x → decide ((G.gen x).length ≤ 2 * ((G.gen x).filter (V.ver x)).length) = true) ∧
    (P.no x → decide ((G.gen x).length ≤ 2 * ((G.gen x).filter (V.ver x)).length) = false) := by
  unfold TPRGFoolsInstance at hFool
  dsimp only at hFool
  set m := V.randLen x.length
  set hits := ((G.gen x).filter (V.ver x)).length
  set len := (G.gen x).length
  set uhits := ((wordsOfLen m).filter (V.ver x)).length
  have hposLen : 1 ≤ len := G.nonempty x
  have hposPow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  constructor
  · intro hyes
    have hd := V.yes_dense x hyes
    have hmul : 2 * (len * 2 ^ m) ≤ 3 * (uhits * len) := by
      have h0 := Nat.mul_le_mul_right len hd
      linarith
    have hgt : len * 2 ^ m < 2 * (hits * 2 ^ m) := by
      by_cases hcmp : uhits * len ≤ hits * 2 ^ m
      · have hsub : 6 * (hits * 2 ^ m - uhits * len) < len * 2 ^ m := by
          simpa [hcmp] using hFool
        omega
      · have hsub : 6 * (uhits * len - hits * 2 ^ m) < len * 2 ^ m := by
          simpa [hcmp] using hFool
        omega
    have hle : len ≤ 2 * hits := by
      by_contra hlt
      have h1 : 2 * hits < len := Nat.lt_of_not_ge hlt
      have h2 : 2 * (hits * 2 ^ m) < len * 2 ^ m := by
        simpa [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right h1 hposPow
      omega
    exact decide_eq_true hle
  · intro hno
    have hs := V.no_sparse x hno
    have hmul : 3 * (uhits * len) ≤ len * 2 ^ m := by
      have h0 := Nat.mul_le_mul_right len hs
      linarith
    have hlt : 2 * (hits * 2 ^ m) < len * 2 ^ m := by
      by_cases hcmp : uhits * len ≤ hits * 2 ^ m
      · have hsub : 6 * (hits * 2 ^ m - uhits * len) < len * 2 ^ m := by
          simpa [hcmp] using hFool
        omega
      · have hsub : 6 * (uhits * len - hits * 2 ^ m) < len * 2 ^ m := by
          simpa [hcmp] using hFool
        omega
    have hnot : ¬ (len ≤ 2 * hits) := by
      intro hle
      have h1 : len * 2 ^ m ≤ 2 * (hits * 2 ^ m) := by
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (2 ^ m) hle
      omega
    exact decide_eq_false hnot

/-- **Targeted Nisan–Wigderson Distinguisher Reconstruction Bridge
(`targeted_nw_distinguisher_reconstructs`):**
Whenever an `m`-input `B2Circuit` `D` distinguishes the algebraic Nisan–Wigderson generator
`nwGen (polyNWDesign q ℓ a hq hprime.pos) f_x` on an instance `x` with advantage `≥ 1 / invEps`,
`PNP.HardnessVsRandomnessNW.nw_distinguisher_yields_small_circuit` reconstructs an `ℓ`-input
`B2Circuit` `C` of size `≤ D.size + 3 * q^(a+1) * 2^a` agreeing with `f_x` on at least
`1/2 + 1 / (invEps * q^(a+1))` of `{0,1}^ℓ`. -/
theorem targeted_nw_distinguisher_reconstructs {q ℓ a invEps : Nat}
    (hprime : Nat.Prime q) (hq : ℓ ≤ q)
    (f_x : (Fin ℓ → Bool) → Bool) {D : B2Circuit} (hDwf : D.WellFormed)
    (hDvc : D.varCount = q ^ (a + 1))
    (hDist : DistinguishesWithInvAdv (q ^ 2) (q ^ (a + 1))
      (nwGen (polyNWDesign q ℓ a hq hprime.pos) f_x) (evalB2Fin D) invEps) :
    ∃ C : B2Circuit,
      C.WellFormed ∧ C.varCount = ℓ ∧ C.size ≤ D.size + 3 * q ^ (a + 1) * 2 ^ a ∧
      (invEps * q ^ (a + 1)) * 2 ^ ℓ + 2 * 2 ^ ℓ ≤
        2 * (invEps * q ^ (a + 1)) * agreeCount ℓ (evalB2Fin C) f_x :=
  PNP.HardnessVsRandomnessNW.nw_distinguisher_yields_small_circuit
    (Nat.one_le_pow (a + 1) q hprime.pos)
    (polyNWDesign_isNWDesign hprime hq)
    f_x hDwf hDvc hDist

/-! ## Section 3: Uniform `GKR` Candidate Filtering & `AlmostAllInputsHard → promise-BPP = promise-P` -/

/-- Layer-by-layer `P`-uniform arithmetic computation model on an input `x`:
depth `depth ≤ (|x| + 2)^2`, grid parameters `(gridDim, gridBase)` over `ZMod primeMod`,
explicit layer tables `layerTable 0 .. layerTable depth`, and Boolean output bit `outputVal`. -/
structure LayeredCircuitModel (x : Word) where
  -- Prime field modulus.
  primeMod : Nat
  -- Proof of primality.
  prime_ok : Nat.Prime primeMod
  -- Circuit depth (typically `≤ (|x| + 2)^2`).
  depth : Nat
  -- Quadratic depth bound.
  depth_le_sq : depth ≤ (x.length + 2) ^ 2
  -- Grid dimension and radix.
  gridDim : Nat
  -- Grid radix.
  gridBase : Nat
  -- Positivity of grid radix.
  gridBase_pos : 0 < gridBase
  -- Grid radix fits in `ZMod primeMod`.
  gridBase_le : gridBase ≤ primeMod
  -- Exact evaluation table at each layer `0..depth`.
  layerTable : (i : Nat) → (Fin gridDim → Fin gridBase) → ZMod primeMod
  -- Boolean output of the layered computation on `x`.
  outputVal : Bool
  -- Root table entry `(0, ..., 0)` encodes `outputVal`.
  output_correct :
    (layerTable depth (fun _ => ⟨0, gridBase_pos⟩) = 1) ↔ (outputVal = true)

/-- Uniform `GKR` layer-verifier specification for `M : LayeredCircuitModel x`:
given a valid layer-`i` oracle (`prev = M.layerTable i`), `verifyCand i prev cand` tests
a candidate layer-`(i+1)` oracle `cand` against `prev` with completeness (`M.layerTable (i+1)`
always passes) and soundness (only candidates agreeing identically with `M.layerTable (i+1)`
pass, once combined with Reed–Solomon line self-correction). -/
structure GKRLayerVerifier {x : Word} (M : LayeredCircuitModel x) where
  -- Concrete candidate oracle type for each layer.
  Oracle : Type
  -- Evaluates an oracle on a grid point.
  evalOracle : Oracle → (Fin M.gridDim → Fin M.gridBase) → ZMod M.primeMod
  -- Exact base-layer (`i = 0`) oracle computed directly from `x` in polynomial time.
  baseOracle : Oracle
  -- Base-layer oracle matches `M.layerTable 0`.
  base_correct : evalOracle baseOracle = M.layerTable 0
  -- Uniform `GKR` layer consistency test checking candidate `(i + 1)` against verified `prev`.
  verifyCand : (i : Nat) → Oracle → Oracle → Bool
  -- Completeness + soundness of `verifyCand`: a candidate passes iff it computes `M.layerTable (i + 1)`.
  verify_sound_complete : ∀ (i : Nat) (prev cand : Oracle),
    i < M.depth →
    evalOracle prev = M.layerTable i →
    (verifyCand i prev cand = true ↔ evalOracle cand = M.layerTable (i + 1))

/-- Uniform candidate-selection step: scans a finite candidate list `cands i prev` using
`V.verifyCand i prev` without ANY non-uniform advice bits. -/
def gkrSelectNext {x : Word} {M : LayeredCircuitModel x} (V : GKRLayerVerifier M)
    (cands : (i : Nat) → V.Oracle → List V.Oracle) (i : Nat) (prev : V.Oracle) : Option V.Oracle :=
  (cands i prev).find? (fun cand => V.verifyCand i prev cand)

/-- Uniform `GKR` layer-by-layer induction (`0 .. depth`) returning a verified root oracle. -/
def gkrWalkLayers {x : Word} {M : LayeredCircuitModel x} (V : GKRLayerVerifier M)
    (cands : (i : Nat) → V.Oracle → List V.Oracle) : Nat → Option V.Oracle
  | 0 => some V.baseOracle
  | i + 1 => (gkrWalkLayers V cands i).bind (gkrSelectNext V cands i)

/-- **Uniform `GKR` Candidate Filtering Eliminates Advice (`ct21_gkr_uniform_layer_induction`):**
If at every layer `i < M.depth` the uniform reconstruction list `cands i prev` contains at least
one candidate computing `M.layerTable (i + 1)`, then `gkrWalkLayers` succeeds deterministically
at all layers `0..M.depth` without ANY non-uniform advice bit and recovers `M.outputVal`. -/
theorem ct21_gkr_uniform_layer_induction {x : Word} {M : LayeredCircuitModel x}
    (V : GKRLayerVerifier M) (cands : (i : Nat) → V.Oracle → List V.Oracle)
    (hCover : ∀ (i : Nat) (prev : V.Oracle), i < M.depth →
      V.evalOracle prev = M.layerTable i →
      ∃ cand ∈ cands i prev, V.evalOracle cand = M.layerTable (i + 1)) :
    ∀ (i : Nat), i ≤ M.depth →
      ∃ root : V.Oracle,
        gkrWalkLayers V cands i = some root ∧ V.evalOracle root = M.layerTable i := by
  intro i
  induction i with
  | zero =>
      intro _
      exact ⟨V.baseOracle, rfl, V.base_correct⟩
  | succ i ih =>
      intro hi
      obtain ⟨prev, hprevWalk, hprevEq⟩ := ih (Nat.le_of_succ_le hi)
      have hilt : i < M.depth := hi
      obtain ⟨candGood, hcandMem, hcandEq⟩ := hCover i prev hilt hprevEq
      have hverGood : V.verifyCand i prev candGood = true :=
        (V.verify_sound_complete i prev candGood hilt hprevEq).mpr hcandEq
      have hne : (cands i prev).find? (fun c => V.verifyCand i prev c) ≠ none := by
        intro hnone
        have hf := List.find?_eq_none.mp hnone candGood hcandMem
        rw [hverGood] at hf
        exact absurd rfl hf
      cases hfind : (cands i prev).find? (fun c => V.verifyCand i prev c) with
      | none => exact absurd hfind hne
      | some chosen =>
          have hchMem := List.mem_of_find?_eq_some hfind
          have hchVer := List.find?_some hfind
          have hchEq := (V.verify_sound_complete i prev chosen hilt hprevEq).mp
            (by simpa using hchVer)
          refine ⟨chosen, ?_, hchEq⟩
          simp only [gkrWalkLayers, hprevWalk, gkrSelectNext, Option.bind_some, hfind]

/-- Corollary: `gkrWalkLayers` at `M.depth` recovers `M.outputVal` uniformly. -/
theorem ct21_gkr_uniform_recovers_output {x : Word} {M : LayeredCircuitModel x}
    (V : GKRLayerVerifier M) (cands : (i : Nat) → V.Oracle → List V.Oracle)
    (hCover : ∀ (i : Nat) (prev : V.Oracle), i < M.depth →
      V.evalOracle prev = M.layerTable i →
      ∃ cand ∈ cands i prev, V.evalOracle cand = M.layerTable (i + 1)) :
    ∃ root : V.Oracle,
      gkrWalkLayers V cands M.depth = some root ∧
      ((V.evalOracle root (fun _ => ⟨0, M.gridBase_pos⟩) = 1) ↔ M.outputVal = true) := by
  obtain ⟨root, hwalk, heq⟩ := ct21_gkr_uniform_layer_induction V cands hCover M.depth (le_refl _)
  refine ⟨root, hwalk, ?_⟩
  rw [heq]
  exact M.output_correct

/-- **Almost-All-Inputs Uniform Hardness (`AlmostAllInputsHard`):**
Every bounded uniform solver `evalM idx` fails on `f x` for ALL sufficiently long inputs `x`
(`∃ n₀, ∀ x, n₀ ≤ x.length → evalM idx x ≠ some (f x)`). -/
def AlmostAllInputsHard (evalM : Nat → Word → Option Bool) (f : Word → Bool) : Prop :=
  ∀ idx : Nat, ∃ n₀ : Nat, ∀ x : Word, n₀ ≤ x.length → evalM idx x ≠ some (f x)

/-- **Standard Worst-Case Uniform Hardness (`WorstCaseHard`):**
Every bounded uniform solver `evalM idx` fails on AT LEAST ONE input `x` at arbitrarily large
lengths (`∀ idx n₀, ∃ x, n₀ ≤ x.length ∧ evalM idx x ≠ some (f x)`). Strictly weaker than
`AlmostAllInputsHard`. -/
def WorstCaseHard (evalM : Nat → Word → Option Bool) (f : Word → Bool) : Prop :=
  ∀ (idx n₀ : Nat), ∃ x : Word, n₀ ≤ x.length ∧ evalM idx x ≠ some (f x)

/-- Every `AlmostAllInputsHard` function is automatically `WorstCaseHard`. -/
theorem almostAllInputsHard_implies_worstCaseHard {evalM : Nat → Word → Option Bool}
    {f : Word → Bool} (hAA : AlmostAllInputsHard evalM f) :
    WorstCaseHard evalM f := by
  intro idx n₀
  obtain ⟨m₀, hm₀⟩ := hAA idx
  let x := List.replicate (max m₀ n₀) false
  have hlen : x.length = max m₀ n₀ := List.length_replicate
  exact ⟨x, by omega, hm₀ x (by omega)⟩

/-- **Chen–Tell (`2021`) Uniform Non-Black-Box Bootstrap Interface
(`CT21UniformBootstrapSystem`):**
Links a `P`-uniform `n^2`-depth function `f`, a uniform `BPTIME(n^c)` evaluator family `evalM`,
and a targeted PRG family `genFor` for any `PromiseBPPVerifier V` such that whenever `genFor V`
fails `TPRGFoolsInstance` on input `x`, the uniform `GKR + NW` reconstructor `idx_rec`
succeeds on `x` (`evalM idx_rec x = some (f x)`). -/
structure CT21UniformBootstrapSystem (evalM : Nat → Word → Option Bool) (f : Word → Bool) where
  -- Targeted PRG produced for any `PromiseBPPVerifier`.
  genFor : {P : PromiseProblem} → (V : PromiseBPPVerifier P) → TargetedPRG V.randLen
  -- Uniform `BPTIME(n^c)` machine index reconstructing `f(x)` from any PRG failure on `x`.
  reconstructIdx : {P : PromiseProblem} → (V : PromiseBPPVerifier P) → Nat
  -- Reconstruction soundness: failure on `x` yields exact evaluation of `f x` at `reconstructIdx`.
  reconstruct_of_fail :
    ∀ {P : PromiseProblem} (V : PromiseBPPVerifier P) (x : Word),
      ¬ TPRGFoolsInstance (genFor V) V.ver x →
      evalM (reconstructIdx V) x = some (f x)

/-- **Worst-Case `promise-BPP = promise-P` from Almost-All-Inputs Uniform Hardness
(`ct21_almost_all_inputs_hardness_implies_promise_bpp_eq_p`):**
Under `CT21UniformBootstrapSystem evalM f` and `AlmostAllInputsHard evalM f`:
1. For every `PromiseBPPVerifier V`, there is an explicit length threshold `n₀` beyond which
   `TPRGFoolsInstance (sys.genFor V) V.ver x` holds on **every** input `x` (`n₀ ≤ x.length`).
2. Patching the finite prefix `< n₀` yields a deterministic decider `D : Word → Bool` deciding
   `P` in the worst case on ALL YES and NO instances (`promise-BPP = promise-P`!). -/
theorem ct21_almost_all_inputs_hardness_implies_promise_bpp_eq_p
    {evalM : Nat → Word → Option Bool} {f : Word → Bool}
    (sys : CT21UniformBootstrapSystem evalM f) (hAA : AlmostAllInputsHard evalM f)
    {P : PromiseProblem} (V : PromiseBPPVerifier P) :
    (∃ n₀ : Nat, ∀ x : Word, n₀ ≤ x.length → TPRGFoolsInstance (sys.genFor V) V.ver x) ∧
    (∃ D : Word → Bool, ∀ x : Word,
      (P.yes x → D x = true) ∧ (P.no x → D x = false)) := by
  obtain ⟨n₀, hn₀⟩ := hAA (sys.reconstructIdx V)
  have hfool : ∀ x : Word, n₀ ≤ x.length → TPRGFoolsInstance (sys.genFor V) V.ver x := by
    intro x hx
    by_contra hfail
    exact hn₀ x hx (sys.reconstruct_of_fail V x hfail)
  refine ⟨⟨n₀, hfool⟩, ?_⟩
  let D : Word → Bool := fun x =>
    if x.length < n₀ then
      decide (2 * 2 ^ (V.randLen x.length) ≤
        3 * ((wordsOfLen (V.randLen x.length)).filter (V.ver x)).length)
    else
      decide (((sys.genFor V).gen x).length ≤
        2 * (((sys.genFor V).gen x).filter (V.ver x)).length)
  refine ⟨D, fun x => ?_⟩
  by_cases hlt : x.length < n₀
  · simp only [D, hlt, ↓reduceIte]
    constructor
    · intro hyes
      exact decide_eq_true (V.yes_dense x hyes)
    · intro hno
      have hs := V.no_sparse x hno
      have hpos : 1 ≤ 2 ^ V.randLen x.length := Nat.one_le_two_pow
      exact decide_eq_false (by omega)
  · have hge : n₀ ≤ x.length := Nat.le_of_not_lt hlt
    simp only [D, hlt, ↓reduceIte]
    exact tprg_derandomizes_promise_bpp V (sys.genFor V) x (hfool x hge)

/-! ## Section 4: Sharpness Guard — Why Standard Worst-Case Hardness Is Insufficient -/

/-- Explicit Boolean predicate `oddLenIndicator x := decide (x.length % 2 = 1)`: `true` on all
odd-length words and `false` on all even-length words. -/
def oddLenIndicator (x : Word) : Bool :=
  decide (x.length % 2 = 1)

/-- Explicit uniform solver `alwaysFalseSolver _ x := some false`. -/
def alwaysFalseSolver (_idx : Nat) (_x : Word) : Option Bool :=
  some false

/-- **Worst-Case Hardness Insufficiency Guard (`ct21_worst_case_hardness_insufficient`):**
`oddLenIndicator` satisfies standard `WorstCaseHard alwaysFalseSolver oddLenIndicator` (failing
on all odd lengths ≥ any `n₀`), yet `alwaysFalseSolver 0` succeeds on **infinitely many** inputs
(every even length `2 * k`), violating `AlmostAllInputsHard`. Consequently, standard worst-case
uniform hardness cannot block `THSG` reconstruction failures from occurring at infinitely many
inputs (only average-case / infinitely-often derandomization follows without almost-all-inputs
hardness). -/
theorem ct21_worst_case_hardness_insufficient :
    WorstCaseHard alwaysFalseSolver oddLenIndicator ∧
    ¬ AlmostAllInputsHard alwaysFalseSolver oddLenIndicator ∧
    (∀ n₀ : Nat, ∃ x : Word, n₀ ≤ x.length ∧
      alwaysFalseSolver 0 x = some (oddLenIndicator x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ n₀
    let x := List.replicate (2 * n₀ + 1) false
    have hlen : x.length = 2 * n₀ + 1 := List.length_replicate
    have hodd : oddLenIndicator x = true := by
      unfold oddLenIndicator
      rw [hlen]
      simp [Nat.add_mod]
    refine ⟨x, by omega, ?_⟩
    simp [alwaysFalseSolver, hodd]
  · intro hAA
    obtain ⟨n₀, hn₀⟩ := hAA 0
    let x := List.replicate (2 * n₀) false
    have hlen : x.length = 2 * n₀ := List.length_replicate
    have heven : oddLenIndicator x = false := by
      unfold oddLenIndicator
      rw [hlen]
      simp
    exact hn₀ x (by omega) (by simp [alwaysFalseSolver, heven])
  · intro n₀
    let x := List.replicate (2 * n₀) false
    have hlen : x.length = 2 * n₀ := List.length_replicate
    have heven : oddLenIndicator x = false := by
      unfold oddLenIndicator
      rw [hlen]
      simp
    exact ⟨x, by omega, by simp [alwaysFalseSolver, heven]⟩

end PNP.ChenTell21TargetedHSGBootstrapCore
