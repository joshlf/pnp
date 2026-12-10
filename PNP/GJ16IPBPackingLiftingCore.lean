/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log
import PNP.ConicalJuntaAndNonnegRankCore
import PNP.LowDiscrepancyGadgetCore
import PNP.GJ16ConicalJuntaCompositionCore

/-!
# GJ '16 Module 3: Self-Contained GLMWZ `TR14-147` §2 `IP_b` Junta Theorem (`[GJ16-E5]`)

This module gives a self-contained, zero-black-box mechanization of Section 2 (*"Proof of the
Junta Theorem"*) of Mika Göös, Shachar Lovett, Raghu Meka, Thomas Watson, and David Zuckerman,
*"Rectangles Are Nonnegative Juntas"* (*ECCC* TR14-147; *STOC 2015*, pp. 257–266,
`https://doi.org/10.1145/2746539.2746596`; *SIAM J. Comput.* 45(5):1835–1869, 2016,
`https://doi.org/10.1137/15m103145x`), instantiated explicitly for the inner-product gadget
`IP_b(u, v) = ⟨u, v⟩ mod 2` at logarithmic block length `b = 200 · L`
(`L = ⌈log₂(n + 2)⌉ + 4`, `b = 200 · ⌈log₂(n + 2)⌉ + 800`), as required by Section 7 of Mika Göös
and T. S. Jayram, *"A Composition Theorem for Conical Juntas"* (*CCC 2016*,
`https://doi.org/10.4230/LIPIcs.CCC.2016.5`):

1. **Exact `IP_b` Fiber Counting, Distributional Block Lindsey, & `Lemma 13` (`Section 1`):**
   - Computes exact single-block preimage cardinalities `2 · |IP_b⁻¹(bit)| = 2^{2b} ± 2^b`
     (`two_mul_ipBlockFiber_card`), deduces `|IP_b⁻¹(bit)| ≥ 2^{2b - 2}` (`ipBlockFiber_card_ge`),
     proves multi-block tensor factorization `|G⁻¹(z)| = ∏_i |IP_b⁻¹(z_i)|`
     (`ipGlobalFiber_card`), and establishes the fixed-cylinder preimage upper bound
     `accSet (fixedCyl I α β) z ≤ 2^{-(2b - 2)|I|}` (`accSet_fixedCyl_le`, `TR14-147` Eq. `(6)`).
   - Proves the distributional Block Lindsey bound (`dist_block_lindsey_sq`) and **`TR14-147`
     Lemma 13** (`tr14_lemma13_ip_extractor_on`, `tr14_lemma13_ip_extractor`): independent
     `(0.6 · b)`-blockwise-dense (`120 · L`-dense) sources extract `2^{-b/20}`-multiplicatively
     uniform (`2^{-10 · L}`-uniform) bits under `IP_b^J`.
2. **Conjunction Rectangles (`Definition 10`) & `Corollary 14` / `Proposition 17` (`Section 2`):**
   - Proves **`tr14_cor14_prop17_conj_rect`**: every rectangle `X × Y` fixed on `I ⊆ [n]` whose
     free marginals on `[n] \ I` are `(0.6 · b)`-dense under the uniform distribution is an
     `(|I|, 2^{-b/100})`-conjunction rectangle (`epsPack L = 2^{-2 · L}`).
3. **Lifted Distributions (`Definition 15`), Figure 2 `Partition`, `Claim 20`, & `Lemma 18`
   (`Section 3`):**
   - Executes the `n + 1`-round Figure 2 core packing algorithm (`partitionLoop`,
     `runPackingRounds`) with threshold `δ = 2^{-b/100} / (2 (n + 1))`, proving **`Claim 20`**
     (`D(R_out | R_in) ≥ 2^{-1.9 · b |I|}`) and **`Lemma 18`** (`tr14_lemma18_core_packing`):
     whenever `D(L) ≥ 2^{-d b / 20}`, `L` admits a disjoint packing `C₀` covering `(1 - 2^{-b/100})`
     of `D(· | L)` with `|fix_R| ≤ d` and `(0.8 · b, D)`-dense free marginals.
4. **Greedy Forbidden-Pattern Pruning, `Claim 21`, `Lemma 19`, & `Theorem 16` (`Section 4`):**
   - Executes greedy marginal pruning (`pruneLoop`), proves **`Claim 21`**
     (`|F_s| ≤ 2^{0.7 · b s} = 2^{140 · L s}`, `tr14_claim21_forbidden_count`) via elementary
     rational Bernoulli bounds (zero transcendental `Real.exp`/`Real.log`), proves **`Lemma 19`**
     (`tr14_lemma19_pruning`), and combines Lemmas 18–19 with Proposition 17 to obtain
     **`Theorem 16`** (`tr14_thm16_packing_with_conjunctions`, `tr14_thm16_junta_for_liftedDist`).
5. **Finite Minimax Separation via `farkas_cone_dichotomy` & `Theorem 1` (`Section 5`):**
   - Applies finite-dimensional polyhedral cone separation
     (`ConicalJuntaAndNonnegRankCore.farkas_cone_dichotomy`) over `allCubes n d` to convert
     `Theorem 16` directly into **`TR14-147` Theorem 1 (`tr14_thm1_ip_junta_theorem_gen`,
     `tr14_thm1_ip_junta_theorem`)**: every rectangle `X_L × Y_L` is approximated by a width-`≤ d`
     nonnegative conical junta `J` with
     `(1 - 2^{-b/100}) · J(z) ≤ acc_L(z) ≤ (1 + 4 · 2^{-b/100}) · J(z) + 2^{-d b / 20}` for all
     `z ∈ {0, 1}^n`.

## References

- Mika Göös, Shachar Lovett, Raghu Meka, Thomas Watson, and David Zuckerman (2015 / 2016),
  *Rectangles are nonnegative juntas*, *STOC 2015*, pp. 257–266,
  `https://doi.org/10.1145/2746539.2746596`; *SIAM J. Comput.* 45(5):1835–1869 (2016),
  `https://doi.org/10.1137/15m103145x` (Full version: *ECCC* TR14-147, §2).
- Mika Göös and T. S. Jayram (2016), *A Composition Theorem for Conical Juntas*, *CCC 2016*,
  LIPIcs Vol. 50, pp. 5:1–5:16, `https://doi.org/10.4230/LIPIcs.CCC.2016.5`.
- Arkadev Chattopadhyay, Yuval Filmus, Sajin Koroth, Or Meir, and Toniann Pitassi (2021),
  *Query-to-communication lifting using low-discrepancy gadgets*, *SIAM J. Comput.* 50(1):171–210,
  `https://doi.org/10.1137/19m1310153`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.GJ16IPBPackingLiftingCore

open Finset
open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (allAssignments)
open PNP.ConicalJuntaAndNonnegRankCore
open PNP.LowDiscrepancyGadgetCore
open PNP.GJ16ConicalJuntaCompositionCore (PatCube)

private theorem ite_pos_any {α : Sort*} {c : Prop} (inst : Decidable c) (hc : c)
    (a b : α) : @ite α c inst a b = a := by
  cases inst with
  | isFalse h => exact False.elim (h hc)
  | isTrue _ => rfl

private theorem ite_neg_any {α : Sort*} {c : Prop} (inst : Decidable c) (hnc : ¬c)
    (a b : α) : @ite α c inst a b = b := by
  cases inst with
  | isFalse _ => rfl
  | isTrue h => exact False.elim (hnc h)

private theorem dite_pos_any {α : Type*} {c : Prop} (inst : Decidable c) (hc : c)
    (t : c → α) (e : ¬c → α) : @dite α c inst t e = t hc := by
  cases inst with
  | isFalse h => exact False.elim (h hc)
  | isTrue _ => rfl

private theorem dite_neg_any {α : Type*} {c : Prop} (inst : Decidable c) (hnc : ¬c)
    (t : c → α) (e : ¬c → α) : @dite α c inst t e = e hnc := by
  cases inst with
  | isFalse _ => rfl
  | isTrue h => exact False.elim (hnc h)

private theorem filter_ext_eq {α : Type} (s : Finset α) {p q : α → Prop}
    {inst₁ : DecidablePred p} {inst₂ : DecidablePred q}
    (h : ∀ x ∈ s, p x ↔ q x) :
    @Finset.filter α p inst₁ s = @Finset.filter α q inst₂ s := by
  ext x
  simp only [Finset.mem_filter]
  exact and_congr_right (h x)

private theorem filter_partition_any {α : Type} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [inst₁ : DecidablePred p] [inst₂ : DecidablePred (fun x => ¬p x)] :
    (@Finset.filter α p inst₁ s) ∪ (@Finset.filter α (fun x => ¬p x) inst₂ s) = s ∧
    Disjoint (@Finset.filter α p inst₁ s) (@Finset.filter α (fun x => ¬p x) inst₂ s) := by
  refine ⟨?_, Finset.disjoint_left.mpr fun x h1 h2 =>
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2⟩
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  by_cases hp : p x <;> simp [hp]

private theorem finset_sum_toList {α M : Type*} [AddCommMonoid M] (s : Finset α) (f : α → M) :
    (s.toList.map f).sum = s.sum f := by
  calc (s.toList.map f).sum
      = (↑(s.toList.map f) : Multiset M).sum := by simp
    _ = ((↑s.toList : Multiset α).map f).sum := by simp
    _ = (s.1.map f).sum := by rw [s.coe_toList]
    _ = s.sum f := rfl

/-! ## Section 1: `IP_b` Fiber Cardinalities, Distributional Block Lindsey, & `TR14-147` Lemma 13 -/

/-- Block-structured party input `(Fin n → Fin b → Bool)` for `n` independent `b`-bit `IP_b` blocks. -/
abbrev IPInput (n b : Nat) := Fin n → Fin b → Bool

/-- Multiplicative uniformity error `2^{-10 L} = 2^{-b / 20}` (`b = 200 · L`, `TR14-147` Lemma 13). -/
noncomputable def epsUnif (L : Nat) : ℝ :=
  ((2 : ℝ) ^ (10 * L))⁻¹

/-- Packing and conjunction approximation error `2^{-2 L} = 2^{-b / 100}` (`b = 200 · L`,
`TR14-147` §2.4). -/
noncomputable def epsPack (L : Nat) : ℝ :=
  ((2 : ℝ) ^ (2 * L))⁻¹

/-- Canonical logarithmic block scale `L(n) = ⌈log₂(n + 2)⌉ + 4`. -/
def ipScale (n : Nat) : Nat :=
  Nat.clog 2 (n + 2) + 4

/-- Canonical logarithmic inner-product block length `b(n) = 200 · ⌈log₂(n + 2)⌉ + 800`
(`= 200 · ipScale n`, `[GJ16-E5]`). -/
def ipBlockLen (n : Nat) : Nat :=
  200 * ipScale n

/-- Explicit expansion `ipBlockLen n = 200 * Nat.clog 2 (n + 2) + 800`. -/
theorem ipBlockLen_eq (n : Nat) :
    ipBlockLen n = 200 * Nat.clog 2 (n + 2) + 800 := by
  dsimp only [ipBlockLen, ipScale]
  ring

/-- Canonical scale `ipScale n` satisfies `4 ≤ ipScale n` and `16 * (n + 2) ≤ 2 ^ ipScale n`. -/
theorem ipScale_bounds (n : Nat) :
    4 ≤ ipScale n ∧ 16 * (n + 2) ≤ 2 ^ ipScale n := by
  dsimp only [ipScale]
  refine ⟨by omega, ?_⟩
  have hclog : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by decide) (n + 2)
  have hpow : 2 ^ (Nat.clog 2 (n + 2) + 4) = 16 * 2 ^ Nat.clog 2 (n + 2) := by
    rw [Nat.pow_add]; ring
  rw [hpow]
  exact Nat.mul_le_mul_left 16 hclog

/-- Basic positivity and numerical bounds for `epsUnif L` and `epsPack L` when `4 ≤ L`. -/
theorem epsUnif_epsPack_bounds {L : Nat} (hL : 4 ≤ L) :
    0 < epsUnif L ∧ 0 < epsPack L ∧
    3 * epsUnif L ≤ epsPack L ∧ epsPack L ≤ 1 / 256 := by
  dsimp only [epsUnif, epsPack]
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · have hpow : (2 : ℝ) ^ (2 * L + 2) ≤ (2 : ℝ) ^ (10 * L) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h4 : (4 : ℝ) * (2 : ℝ) ^ (2 * L) = (2 : ℝ) ^ (2 * L + 2) := by
      rw [pow_add]; norm_num; ring
    have hp1 : (0 : ℝ) < (2 : ℝ) ^ (10 * L) := by positivity
    have hp2 : (0 : ℝ) < (2 : ℝ) ^ (2 * L) := by positivity
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hp1 hp2]
    linarith
  · have hpow : (256 : ℝ) ≤ (2 : ℝ) ^ (2 * L) := by
      calc (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
        _ ≤ (2 : ℝ) ^ (2 * L) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hpow

/-- Single-block `IP_b` preimage fiber `{(u, v) ∈ {0, 1}^b × {0, 1}^b : ip u v = bit}`. -/
def ipBlockFiber (b : Nat) (bit : Bool) : Finset ((Fin b → Bool) × (Fin b → Bool)) :=
  univ.filter fun p => ip p.1 p.2 = bit

/-- Exact single-block `IP_b` preimage cardinality identity:
`2 · |ipBlockFiber b bit| = 2^{2b} + sgn(bit) · 2^b`. -/
theorem two_mul_ipBlockFiber_card (b : Nat) (bit : Bool) :
    2 * ((ipBlockFiber b bit).card : ℝ) =
      (2 : ℝ) ^ (2 * b) + sgn bit * (2 : ℝ) ^ b := by
  dsimp only [ipBlockFiber]
  rw [Finset.natCast_card_filter, Finset.mul_sum]
  have hpt : ∀ p : (Fin b → Bool) × (Fin b → Bool),
      (2 : ℝ) * (if ip p.1 p.2 = bit then 1 else 0) = 1 + sgn bit * chi p.1 p.2 := by
    intro p
    rw [chi_eq_sgn_ip, one_add_sgn_mul]
    by_cases h : ip p.1 p.2 = bit <;> simp [h]
  simp_rw [hpt]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_chi]
  have hcard : Fintype.card (Fin b → Bool) = 2 ^ b := by
    simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hconst : ∑ _u : Fin b → Bool, ∑ _v : Fin b → Bool, (1 : ℝ) = (2 : ℝ) ^ (2 * b) := by
    simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one]
    push_cast
    rw [show 2 * b = b + b by omega, pow_add]
  simp only [Fintype.card_fin]
  have hzero : (∑ x : Fin b → Bool, if x = zeroVec then (2 : ℝ) ^ b else 0) = (2 : ℝ) ^ b := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (zeroVec (ι := Fin b))), ite_pos_any _ rfl]
    have h0 : ∑ x ∈ (univ : Finset (Fin b → Bool)).erase zeroVec,
        (if x = zeroVec then (2 : ℝ) ^ b else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => ite_neg_any _ (Finset.mem_erase.mp hx).1 _ _
    rw [h0, add_zero]
  rw [hconst, hzero]

/-- For `2 ≤ b`, both `0`- and `1`-fibers of `IP_b` have size at least `2^{2b - 2}` (and `> 0`). -/
theorem ipBlockFiber_card_ge (b : Nat) (hb : 2 ≤ b) (bit : Bool) :
    2 ^ (2 * b - 2) ≤ (ipBlockFiber b bit).card ∧ 0 < (ipBlockFiber b bit).card := by
  have h2 := two_mul_ipBlockFiber_card b bit
  have hpow1 : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (2 * b - 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hsplit : (2 : ℝ) ^ (2 * b) = 2 * (2 : ℝ) ^ (2 * b - 1) := by
    conv_lhs => rw [show 2 * b = (2 * b - 1) + 1 by omega, pow_succ]
    ring
  have hsplit2 : (2 : ℝ) ^ (2 * b - 1) = 2 * (2 : ℝ) ^ (2 * b - 2) := by
    conv_lhs => rw [show 2 * b - 1 = (2 * b - 2) + 1 by omega, pow_succ]
    ring
  have hsgn : -((2 : ℝ) ^ b) ≤ sgn bit * (2 : ℝ) ^ b := by
    cases bit <;>
      (simp only [sgn, Bool.false_eq_true, ↓reduceIte];
       linarith [(by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ b)])
  have hreal : (2 : ℝ) * ((2 : ℝ) ^ (2 * b - 2)) ≤ 2 * ((ipBlockFiber b bit).card : ℝ) := by
    linarith
  have hleR : ((2 ^ (2 * b - 2) : Nat) : ℝ) ≤ ((ipBlockFiber b bit).card : ℝ) := by
    push_cast; linarith
  have hle : 2 ^ (2 * b - 2) ≤ (ipBlockFiber b bit).card := Nat.cast_le.mp hleR
  exact ⟨hle, Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hle⟩

/-- Global `n`-block preimage fiber `G⁻¹(z) = {(x, y) : liftIP x y = z}`. -/
def ipGlobalFiber (n b : Nat) (z : Assignment n) : Finset (IPInput n b × IPInput n b) :=
  univ.filter fun p => liftIP p.1 p.2 = z

/-- Cylinder `Q(I, α, β) = {(x, y) : ∀ i ∈ I, x_i = α_i ∧ y_i = β_i}` fixing coordinates `I`. -/
def fixedCyl {n b : Nat} (I : Finset (Fin n)) (α β : IPInput n b) :
    Finset (IPInput n b × IPInput n b) :=
  univ.filter fun p => ∀ i ∈ I, p.1 i = α i ∧ p.2 i = β i

/-- Block-coordinate transposition equivalence `(IPInput n b × IPInput n b) ≃ ∀ i, BlockPair`. -/
def ipPairBlockEquiv (n b : Nat) :
    (IPInput n b × IPInput n b) ≃ (Fin n → (Fin b → Bool) × (Fin b → Bool)) where
  toFun p i := (p.1 i, p.2 i)
  invFun f := (fun i => (f i).1, fun i => (f i).2)
  left_inv p := by cases p; rfl
  right_inv f := by funext i; exact Prod.ext rfl rfl

/-- Exact tensor-product cardinality `|G⁻¹(z)| = ∏_{i < n} |ipBlockFiber b (z i)|`. -/
theorem ipGlobalFiber_card (n b : Nat) (z : Assignment n) :
    (ipGlobalFiber n b z).card = ∏ i : Fin n, (ipBlockFiber b (z i)).card := by
  let target : Finset (∀ i : Fin n, (Fin b → Bool) × (Fin b → Bool)) :=
    Fintype.piFinset fun i => ipBlockFiber b (z i)
  have hbij : (ipGlobalFiber n b z).map (ipPairBlockEquiv n b).toEmbedding = target := by
    ext f
    simp only [Finset.mem_map_equiv, ipGlobalFiber, Finset.mem_filter, Finset.mem_univ, true_and,
      target, Fintype.mem_piFinset, ipBlockFiber]
    constructor
    · intro h i
      have hi := congrFun h i
      simpa [ipPairBlockEquiv, liftIP] using hi
    · intro h
      funext i
      exact h i
  have hc := congrArg Finset.card hbij
  rw [Finset.card_map, Fintype.card_piFinset] at hc
  exact hc

/-- Positivity of `|G⁻¹(z)|` whenever `2 ≤ b`. -/
theorem ipGlobalFiber_pos {n b : Nat} (hb : 2 ≤ b) (z : Assignment n) :
    0 < (ipGlobalFiber n b z).card := by
  rw [ipGlobalFiber_card]
  exact Finset.prod_pos fun i _ => (ipBlockFiber_card_ge b hb (z i)).2

/-- Exact cardinality of `G⁻¹(z) ∩ fixedCyl I α β`: vanishes if `(α, β)` disagrees with `z` on `I`,
and otherwise equals `∏_{i ∉ I} |ipBlockFiber b (z i)|`. -/
theorem ipGlobalFiber_inter_fixedCyl_card {n b : Nat} (I : Finset (Fin n))
    (α β : IPInput n b) (z : Assignment n) :
    (ipGlobalFiber n b z ∩ fixedCyl I α β).card =
      if ∀ i ∈ I, ip (α i) (β i) = z i then
        ∏ i ∈ univ \ I, (ipBlockFiber b (z i)).card
      else 0 := by
  by_cases hcons : ∀ i ∈ I, ip (α i) (β i) = z i
  · rw [ite_of_pos hcons]
    let slots : Fin n → Finset ((Fin b → Bool) × (Fin b → Bool)) :=
      fun i => if i ∈ I then {(α i, β i)} else ipBlockFiber b (z i)
    have hbij : ((ipGlobalFiber n b z ∩ fixedCyl I α β).map (ipPairBlockEquiv n b).toEmbedding) =
        Fintype.piFinset slots := by
      ext f
      simp only [Finset.mem_map_equiv, Finset.mem_inter, ipGlobalFiber, fixedCyl,
        Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, slots, ipBlockFiber]
      constructor
      · rintro ⟨hlift, hfix⟩ i
        by_cases hi : i ∈ I
        · obtain ⟨h1, h2⟩ := hfix i hi
          simp only [hi, ↓reduceIte, Finset.mem_singleton]
          exact Prod.ext h1 h2
        · simp only [hi, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
          have hli := congrFun hlift i
          simpa [ipPairBlockEquiv, liftIP] using hli
      · intro hf
        refine ⟨funext fun i => ?_, fun i hi => ?_⟩
        · have hfi := hf i
          by_cases hi : i ∈ I
          · simp only [hi, ↓reduceIte, Finset.mem_singleton] at hfi
            have h1 : ((ipPairBlockEquiv n b).symm f).1 i = α i := congrArg Prod.fst hfi
            have h2 : ((ipPairBlockEquiv n b).symm f).2 i = β i := congrArg Prod.snd hfi
            dsimp only [liftIP]
            rw [h1, h2, hcons i hi]
          · simp only [hi, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hfi
            exact hfi
        · have hfi := hf i
          simp only [hi, ↓reduceIte, Finset.mem_singleton] at hfi
          exact ⟨congrArg Prod.fst hfi, congrArg Prod.snd hfi⟩
    have hc := congrArg Finset.card hbij
    rw [Finset.card_map, Fintype.card_piFinset] at hc
    rw [hc]
    rw [← Finset.prod_sdiff (Finset.subset_univ I)]
    have hI1 : ∏ i ∈ I, (slots i).card = 1 :=
      Finset.prod_eq_one fun i hi => by simp [slots, hi]
    have hIc : ∏ i ∈ univ \ I, (slots i).card = ∏ i ∈ univ \ I, (ipBlockFiber b (z i)).card :=
      Finset.prod_congr rfl fun i hi => by
        have hni : i ∉ I := (Finset.mem_sdiff.mp hi).2
        simp [slots, hni]
    rw [hI1, hIc, mul_one]
  · rw [ite_of_neg hcons]
    push Not at hcons
    obtain ⟨i, hi, hne⟩ := hcons
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_)
    simp only [Finset.mem_inter, ipGlobalFiber, fixedCyl, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp
    obtain ⟨h1, h2⟩ := hp.2 i hi
    have hli := congrFun hp.1 i
    dsimp only [liftIP] at hli
    rw [h1, h2] at hli
    exact hne hli

/-- Normalized fiber acceptance probability `U_z(E) = |G⁻¹(z) ∩ E| / |G⁻¹(z)|` of an event `E` on
outer assignment `z : Assignment n`. -/
noncomputable def accSet {n b : Nat} (E : Finset (IPInput n b × IPInput n b))
    (z : Assignment n) : ℝ :=
  ((ipGlobalFiber n b z ∩ E).card : ℝ) / ((ipGlobalFiber n b z).card : ℝ)

/-- Normalized fiber acceptance probability `acc_{X × Y}(z) = |G⁻¹(z) ∩ (X × Y)| / |G⁻¹(z)|` of a
combinatorial rectangle `X × Y` (`TR14-147` §2). -/
noncomputable def accRect {n b : Nat} (X Y : Finset (IPInput n b)) (z : Assignment n) : ℝ :=
  accSet (X ×ˢ Y) z

/-- Basic nonnegativity, upper bound `≤ 1`, monotonicity, and disjoint additivity of `accSet`. -/
theorem accSet_props {n b : Nat} (hb : 2 ≤ b) (z : Assignment n) :
    (∀ E, 0 ≤ accSet (b := b) E z ∧ accSet E z ≤ 1) ∧
    (∀ {E₁ E₂}, E₁ ⊆ E₂ → accSet (b := b) E₁ z ≤ accSet E₂ z) ∧
    (∀ {E₁ E₂}, Disjoint E₁ E₂ → accSet (b := b) (E₁ ∪ E₂) z = accSet E₁ z + accSet E₂ z) ∧
    accSet (b := b) univ z = 1 := by
  have hpos : (0 : ℝ) < ((ipGlobalFiber n b z).card : ℝ) :=
    Nat.cast_pos.mpr (ipGlobalFiber_pos hb z)
  refine ⟨fun E => ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, ?_⟩,
    fun hsub => ?_, fun hdisj => ?_, ?_⟩
  · dsimp only [accSet]
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  · exact div_le_div_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_left hsub)) hpos.le
  · dsimp only [accSet]
    rw [Finset.inter_union_distrib_left]
    have hd : Disjoint (ipGlobalFiber n b z ∩ _) (ipGlobalFiber n b z ∩ _) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [Finset.card_union_of_disjoint hd, Nat.cast_add, add_div]
  · dsimp only [accSet]
    rw [Finset.inter_univ, div_self (ne_of_gt hpos)]

/-- **`TR14-147` Eq. `(6)` (`accSet_fixedCyl_le`):**
For `2 ≤ b`, fixing both Alice and Bob on a block subset `I` restricts fiber acceptance on every
`z : Assignment n` to at most `2^{-(2b - 2) |I|}`. -/
theorem accSet_fixedCyl_le {n b : Nat} (hb : 2 ≤ b) (I : Finset (Fin n))
    (α β : IPInput n b) (z : Assignment n) :
    accSet (fixedCyl I α β) z ≤ (((2 : ℝ) ^ (2 * b - 2)) ^ I.card)⁻¹ := by
  dsimp only [accSet]
  rw [ipGlobalFiber_inter_fixedCyl_card, ipGlobalFiber_card]
  by_cases hcons : ∀ i ∈ I, ip (α i) (β i) = z i
  · rw [ite_of_pos hcons]
    rw [← Finset.prod_sdiff (Finset.subset_univ I)]
    push_cast
    have hfree_pos : (0 : ℝ) < ∏ i ∈ univ \ I, ((ipBlockFiber b (z i)).card : ℝ) :=
      Finset.prod_pos fun i _ => Nat.cast_pos.mpr (ipBlockFiber_card_ge b hb (z i)).2
    have hfix_ge : ((2 : ℝ) ^ (2 * b - 2)) ^ I.card ≤
        ∏ i ∈ I, ((ipBlockFiber b (z i)).card : ℝ) := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ =>
        by exact_mod_cast (ipBlockFiber_card_ge b hb (z i)).1
    have hcancel : (∏ x ∈ univ \ I, ((ipBlockFiber b (z x)).card : ℝ)) /
        ((∏ x ∈ univ \ I, ((ipBlockFiber b (z x)).card : ℝ)) *
          ∏ x ∈ I, ((ipBlockFiber b (z x)).card : ℝ)) =
        (∏ x ∈ I, ((ipBlockFiber b (z x)).card : ℝ))⁻¹ := by
      have hne : (∏ x ∈ univ \ I, ((ipBlockFiber b (z x)).card : ℝ)) ≠ 0 := ne_of_gt hfree_pos
      rw [div_mul_eq_div_div, div_self hne, one_div]
    rw [hcancel]
    exact inv_anti₀ (by positivity) hfix_ge
  · rw [ite_of_neg hcons, Nat.cast_zero, zero_div]
    positivity

/-- Marginal probability mass of `μ : IPInput n b → ℝ` projecting to `v` on block set `S`. -/
def margMass {n b : Nat} (S : Finset (Fin n)) (μ : IPInput n b → ℝ) (v : IPInput n b) : ℝ :=
  ∑ x ∈ univ.filter (fun x => projOn S x = v), μ x

/-- Distributional blockwise min-entropy predicate (`TR14-147` Definition 11): `μ` is a probability
distribution on `IPInput n b` whose marginal on every `S ⊆ J` has max-probability `≤ 2^{-k |S|}`. -/
def IsDistBlockDense {n b : Nat} (J : Finset (Fin n)) (k : Nat) (μ : IPInput n b → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ (∑ x : IPInput n b, μ x = 1) ∧
  ∀ S ⊆ J, ∀ v : IPInput n b, margMass S μ v ≤ ((2 : ℝ) ^ (k * S.card))⁻¹

/-- Weighted character transform `(distCharSum S μ v) = ∑_x μ(x) χ_S(x, v)`. -/
def distCharSum {n b : Nat} (S : Finset (Fin n)) (μ : IPInput n b → ℝ) (v : IPInput n b) : ℝ :=
  ∑ x : IPInput n b, μ x * chiS S x v

/-- Expected blockwise character correlation `E_{μX × μY}[χ_S(x, y)]`. -/
def distCorr {n b : Nat} (S : Finset (Fin n)) (μX μY : IPInput n b → ℝ) : ℝ :=
  ∑ x : IPInput n b, ∑ y : IPInput n b, μX x * μY y * chiS S x y

/-- Fiberwise regrouping of `∑_y μ(y) F(projOn S y)` over `cubeSlots S`. -/
theorem sum_dist_projOn {n b : Nat} (S : Finset (Fin n)) (μ : IPInput n b → ℝ)
    (F : IPInput n b → ℝ) :
    (∑ y : IPInput n b, μ y * F (projOn S y)) =
      ∑ v ∈ Fintype.piFinset (cubeSlots (ι := Fin b) S), margMass S μ v * F v := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (fun y _ => projOn_mem S y)]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h1 : (∑ y ∈ univ.filter (fun y => projOn S y = v), μ y * F (projOn S y)) =
      ∑ y ∈ univ.filter (fun y => projOn S y = v), μ y * F v :=
    Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]
  rw [h1, ← Finset.sum_mul]
  rfl

/-- Parseval identity on `cubeSlots S` for any real weight function `μ : IPInput n b → ℝ`. -/
theorem sum_distCharSum_sq_cube {n b : Nat} (S : Finset (Fin n)) (μ : IPInput n b → ℝ) :
    (∑ v ∈ Fintype.piFinset (cubeSlots (ι := Fin b) S), (distCharSum S μ v) ^ 2) =
      ((2 : ℝ) ^ b) ^ S.card *
        ∑ v ∈ Fintype.piFinset (cubeSlots (ι := Fin b) S), (margMass S μ v) ^ 2 := by
  dsimp only [distCharSum]
  rw [sum_sq_eq_double]
  have hterm : ∀ x x' : IPInput n b,
      (∑ v ∈ Fintype.piFinset (cubeSlots (ι := Fin b) S),
        (μ x * chiS S x v) * (μ x' * chiS S x' v)) =
      μ x * μ x' *
        (if projOn S x' = projOn S x then ((2 : ℝ) ^ b) ^ S.card else 0) := by
    intro x x'
    have hrew : ∀ v, (μ x * chiS S x v) * (μ x' * chiS S x' v) =
        (μ x * μ x') * chiS S (fun i => xorVec (x i) (x' i)) v := fun v => by
      rw [← chiS_mul]; ring
    simp_rw [hrew, ← Finset.mul_sum, sum_chiS_cube, Fintype.card_fin]
    congr 1
    have hiff : (∀ i ∈ S, xorVec (x i) (x' i) = zeroVec) ↔ projOn S x' = projOn S x := by
      rw [projOn_eq_iff]
      refine ⟨fun h i hi => ((xorVec_eq_zero_iff _ _).mp (h i hi)).symm,
        fun h i hi => (xorVec_eq_zero_iff _ _).mpr (h i hi).symm⟩
    by_cases h : projOn S x' = projOn S x
    · rw [ite_of_pos (hiff.mpr h), ite_of_pos h]
    · rw [ite_of_neg (fun hc => h (hiff.mp hc)), ite_of_neg h]
  simp_rw [hterm]
  have hpull : (∑ x : IPInput n b, ∑ x' : IPInput n b,
      μ x * μ x' * (if projOn S x' = projOn S x then ((2 : ℝ) ^ b) ^ S.card else 0)) =
      ((2 : ℝ) ^ b) ^ S.card * ∑ x : IPInput n b, μ x * margMass S μ (projOn S x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [margMass]
    rw [Finset.sum_filter]
    have h1 : ∀ x' : IPInput n b,
        μ x * μ x' * (if projOn S x' = projOn S x then ((2 : ℝ) ^ b) ^ S.card else 0) =
        ((2 : ℝ) ^ b) ^ S.card * (μ x * if projOn S x' = projOn S x then μ x' else 0) := by
      intro x'
      by_cases h : projOn S x' = projOn S x <;> (simp [h]; try ring)
    simp_rw [h1, ← Finset.mul_sum]
  rw [hpull, sum_dist_projOn]
  congr 1
  exact Finset.sum_congr rfl fun v _ => (sq (margMass S μ v)).symm

/-- **Distributional Block Lindsey Bound (`dist_block_lindsey_sq`):**
For any real distributions `μX, μY` on `IPInput n b` and block subset `S ⊆ [n]`,
`(E_{μX × μY}[χ_S(x, y)])² ≤ 2^{b |S|} · (∑_v μX_S(v)²) · (∑_v μY_S(v)²)`. -/
theorem dist_block_lindsey_sq {n b : Nat} (S : Finset (Fin n))
    (μX μY : IPInput n b → ℝ) :
    (distCorr S μX μY) ^ 2 ≤
      ((2 : ℝ) ^ b) ^ S.card *
        (∑ v ∈ Fintype.piFinset (cubeSlots (ι := Fin b) S), (margMass S μX v) ^ 2) *
        (∑ v ∈ Fintype.piFinset (cubeSlots (ι := Fin b) S), (margMass S μY v) ^ 2) := by
  have h1 : distCorr S μX μY =
      ∑ v ∈ Fintype.piFinset (cubeSlots (ι := Fin b) S),
        margMass S μY v * distCharSum S μX v := by
    dsimp only [distCorr]
    rw [Finset.sum_comm]
    have hinner : ∀ y : IPInput n b,
        (∑ x : IPInput n b, μX x * μY y * chiS S x y) =
          μY y * distCharSum S μX (projOn S y) := fun y => by
      dsimp only [distCharSum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [chiS_projOn]; ring
    simp_rw [hinner]
    exact sum_dist_projOn S μY (distCharSum S μX)
  calc (distCorr S μX μY) ^ 2
      = (∑ v ∈ Fintype.piFinset (cubeSlots (ι := Fin b) S),
          margMass S μY v * distCharSum S μX v) ^ 2 := by rw [h1]
    _ ≤ (∑ v ∈ Fintype.piFinset (cubeSlots (ι := Fin b) S), (margMass S μY v) ^ 2) *
        (∑ v ∈ Fintype.piFinset (cubeSlots (ι := Fin b) S), (distCharSum S μX v) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [sum_distCharSum_sq_cube]; ring

/-- Character bias bound for independent `(120 · L)`-dense (`0.6 · b`-dense) distributions at
`b = 200 · L`: `|E[χ_S(x, y)]| ≤ 2^{-20 L |S|}` for every `S ⊆ J`. -/
theorem distCorr_abs_le_of_dense {n L : Nat} {J S : Finset (Fin n)} (hSJ : S ⊆ J)
    {μX μY : IPInput n (200 * L) → ℝ}
    (hX : IsDistBlockDense J (120 * L) μX) (hY : IsDistBlockDense J (120 * L) μY) :
    |distCorr S μX μY| ≤ (((2 : ℝ) ^ (20 * L))⁻¹) ^ S.card := by
  have hcoll : ∀ {μ : IPInput n (200 * L) → ℝ}, IsDistBlockDense J (120 * L) μ →
      (∑ v ∈ Fintype.piFinset (cubeSlots (ι := Fin (200 * L)) S), (margMass S μ v) ^ 2) ≤
        ((2 : ℝ) ^ (120 * L * S.card))⁻¹ := by
    intro μ hμ
    have hsum1 : (∑ v ∈ Fintype.piFinset (cubeSlots (ι := Fin (200 * L)) S), margMass S μ v) = 1 := by
      have h := sum_dist_projOn S μ (fun _ => (1 : ℝ))
      simp only [mul_one] at h
      rw [← h, hμ.2.1]
    calc ∑ v ∈ Fintype.piFinset (cubeSlots (ι := Fin (200 * L)) S), (margMass S μ v) ^ 2
        ≤ ∑ v ∈ Fintype.piFinset (cubeSlots (ι := Fin (200 * L)) S),
            ((2 : ℝ) ^ (120 * L * S.card))⁻¹ * margMass S μ v := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [sq]
          have hnn : 0 ≤ margMass S μ v := Finset.sum_nonneg fun x _ => hμ.1 x
          exact mul_le_mul_of_nonneg_right (hμ.2.2 S hSJ v) hnn
      _ = ((2 : ℝ) ^ (120 * L * S.card))⁻¹ := by rw [← Finset.mul_sum, hsum1, mul_one]
  have hcX := hcoll hX
  have hcY := hcoll hY
  have hL := dist_block_lindsey_sq S μX μY
  have hcY_nn : 0 ≤ ∑ v ∈ Fintype.piFinset (cubeSlots (ι := Fin (200 * L)) S),
      (margMass S μY v) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : (distCorr S μX μY) ^ 2 ≤ ((((2 : ℝ) ^ (20 * L))⁻¹) ^ S.card) ^ 2 := by
    calc (distCorr S μX μY) ^ 2
        ≤ ((2 : ℝ) ^ (200 * L)) ^ S.card *
            ((2 : ℝ) ^ (120 * L * S.card))⁻¹ * ((2 : ℝ) ^ (120 * L * S.card))⁻¹ := by
          have h1 : ((2 : ℝ) ^ (200 * L)) ^ S.card *
              (∑ v ∈ Fintype.piFinset (cubeSlots (ι := Fin (200 * L)) S), (margMass S μX v) ^ 2) ≤
              ((2 : ℝ) ^ (200 * L)) ^ S.card * ((2 : ℝ) ^ (120 * L * S.card))⁻¹ :=
            mul_le_mul_of_nonneg_left hcX (by positivity)
          exact le_trans hL (mul_le_mul h1 hcY hcY_nn (by positivity))
      _ = ((((2 : ℝ) ^ (20 * L))⁻¹) ^ S.card) ^ 2 := by
          rw [← pow_mul, inv_pow, inv_pow, ← pow_mul, ← pow_mul]
          have hexp : 240 * L * S.card = 200 * L * S.card + 40 * L * S.card := by ring
          have h120 : (2 : ℝ) ^ (120 * L * S.card) * (2 : ℝ) ^ (120 * L * S.card) =
              (2 : ℝ) ^ (240 * L * S.card) := by
            rw [← pow_add]; congr 1; ring
          have h20 : (2 : ℝ) ^ (20 * L * (S.card * 2)) = (2 : ℝ) ^ (40 * L * S.card) := by
            congr 1; ring
          rw [h20, mul_assoc, ← mul_inv, h120, hexp, pow_add, mul_inv]
          have hne : (2 : ℝ) ^ (200 * L * S.card) ≠ 0 := by positivity
          field_simp [hne]
  exact abs_le_of_sq_le_sq hsq (by positivity)

/-- **`TR14-147` Lemma 13 on an Arbitrary Coordinate Subset `J ⊆ [n]`
(`tr14_lemma13_ip_extractor_on`):**
If `4 ≤ L`, `16 * (n + 2) ≤ 2 ^ L`, and `μX, μY` are independent `(120 · L)`-dense distributions on
`J ⊆ [n]` (`b = 200 · L`), then `(IP_b(x_i, y_i))_{i ∈ J}` is `epsUnif L`-uniform (`2^{-b/20}`-uniform)
on `{0, 1}^J`. -/
theorem tr14_lemma13_ip_extractor_on {n L : Nat} (hL : 4 ≤ L) (hn : 16 * (n + 2) ≤ 2 ^ L)
    (J : Finset (Fin n)) {μX μY : IPInput n (200 * L) → ℝ}
    (hX : IsDistBlockDense J (120 * L) μX) (hY : IsDistBlockDense J (120 * L) μY)
    (z : Assignment n) :
    |(∑ x : IPInput n (200 * L), ∑ y : IPInput n (200 * L),
        if ∀ i ∈ J, ip (x i) (y i) = z i then μX x * μY y else 0) -
      ((2 : ℝ) ^ J.card)⁻¹| ≤
      epsUnif L * ((2 : ℝ) ^ J.card)⁻¹ := by
  set probZ : ℝ := ∑ x : IPInput n (200 * L), ∑ y : IPInput n (200 * L),
    if ∀ i ∈ J, ip (x i) (y i) = z i then μX x * μY y else 0
  have hid : (2 : ℝ) ^ J.card * probZ =
      1 + ∑ S ∈ J.powerset.erase ∅, signOn S z * distCorr S μX μY := by
    dsimp only [probZ]
    rw [Finset.mul_sum]
    have hpt : ∀ x : IPInput n (200 * L),
        (2 : ℝ) ^ J.card *
          (∑ y : IPInput n (200 * L),
            if ∀ i ∈ J, ip (x i) (y i) = z i then μX x * μY y else 0) =
        ∑ y : IPInput n (200 * L),
          μX x * μY y * ∑ S ∈ J.powerset, signOn S z * chiS S x y := by
      intro x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← indicator_expand J z x y]
      by_cases h : ∀ i ∈ J, ip (x i) (y i) = z i <;> (simp [h]; try ring)
    simp_rw [hpt, Finset.mul_sum]
    have hswap : (∑ x : IPInput n (200 * L), ∑ y : IPInput n (200 * L),
        ∑ S ∈ J.powerset, μX x * μY y * (signOn S z * chiS S x y)) =
        ∑ S ∈ J.powerset, signOn S z * distCorr S μX μY := by
      rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      dsimp only [distCorr]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hswap, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset J)]
    congr 1
    simp only [signOn, Finset.prod_empty, one_mul, distCorr, chiS_empty, mul_one]
    have hy : ∀ x : IPInput n (200 * L),
        (∑ y : IPInput n (200 * L), μX x * μY y) = μX x := fun x => by
      rw [← Finset.mul_sum, hY.2.1, mul_one]
    simp_rw [hy, hX.2.1]
  set t : ℝ := ((2 : ℝ) ^ (20 * L))⁻¹
  have ht : 0 ≤ t := by positivity
  have hJle : J.card ≤ n := by
    have h1 := Finset.card_le_univ J
    simpa [Fintype.card_fin] using h1
  have h2Jt : 2 * (J.card : ℝ) * t ≤ epsUnif L := by
    dsimp only [t, epsUnif]
    have h2J : 2 * J.card ≤ 2 ^ L := by omega
    have h2JR : (2 : ℝ) * (J.card : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast h2J
    have hpow : (2 : ℝ) ^ L * (2 : ℝ) ^ (10 * L) ≤ (2 : ℝ) ^ (20 * L) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hp20 : (0 : ℝ) < (2 : ℝ) ^ (20 * L) := by positivity
    have hp10 : (0 : ℝ) < (2 : ℝ) ^ (10 * L) := by positivity
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hp20 hp10]
    nlinarith
  have heps_le1 : epsUnif L ≤ 1 := by
    dsimp only [epsUnif]
    rw [inv_eq_one_div]
    exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have herr : |∑ S ∈ J.powerset.erase ∅, signOn S z * distCorr S μX μY| ≤ epsUnif L := by
    calc |∑ S ∈ J.powerset.erase ∅, signOn S z * distCorr S μX μY|
        ≤ ∑ S ∈ J.powerset.erase ∅, |signOn S z * distCorr S μX μY| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ J.powerset.erase ∅, t ^ S.card := by
          refine Finset.sum_le_sum fun S hS => ?_
          rw [abs_mul, abs_signOn, one_mul]
          exact distCorr_abs_le_of_dense
            (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)) hX hY
      _ = (1 + t) ^ J.card - 1 := sum_nonempty_pow J t
      _ ≤ 2 * (J.card : ℝ) * t := by
          have h := one_add_pow_le t ht J.card (le_trans h2Jt heps_le1)
          linarith
      _ ≤ epsUnif L := h2Jt
  have hdiff : probZ - ((2 : ℝ) ^ J.card)⁻¹ =
      ((2 : ℝ) ^ J.card)⁻¹ * (∑ S ∈ J.powerset.erase ∅, signOn S z * distCorr S μX μY) := by
    have hpJ : (2 : ℝ) ^ J.card ≠ 0 := by positivity
    apply mul_left_cancel₀ hpJ
    calc (2 : ℝ) ^ J.card * (probZ - ((2 : ℝ) ^ J.card)⁻¹)
        = (2 : ℝ) ^ J.card * probZ - (2 : ℝ) ^ J.card * ((2 : ℝ) ^ J.card)⁻¹ := mul_sub _ _ _
      _ = (2 : ℝ) ^ J.card * probZ - 1 := by rw [mul_inv_cancel₀ hpJ]
      _ = ∑ S ∈ J.powerset.erase ∅, signOn S z * distCorr S μX μY := by linarith [hid]
      _ = (2 : ℝ) ^ J.card * (((2 : ℝ) ^ J.card)⁻¹ *
            ∑ S ∈ J.powerset.erase ∅, signOn S z * distCorr S μX μY) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpJ, one_mul]
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ J.card)⁻¹), mul_comm]
  exact mul_le_mul_of_nonneg_right herr (by positivity)

/-- **`TR14-147` Lemma 13 (`tr14_lemma13_ip_extractor`):**
Full `[n]`-block two-source extraction: independent `(0.6 · b)`-dense distributions `μX, μY` on
`IPInput n (200 * L)` (`4 ≤ L`, `16 * (n + 2) ≤ 2 ^ L`) produce a `2^{-b/20}`-uniform (`epsUnif L`)
output distribution under `liftIP`. -/
theorem tr14_lemma13_ip_extractor {n L : Nat} (hL : 4 ≤ L) (hn : 16 * (n + 2) ≤ 2 ^ L)
    {μX μY : IPInput n (200 * L) → ℝ}
    (hX : IsDistBlockDense univ (120 * L) μX) (hY : IsDistBlockDense univ (120 * L) μY)
    (z : Assignment n) :
    |(∑ x : IPInput n (200 * L), ∑ y : IPInput n (200 * L),
        if liftIP x y = z then μX x * μY y else 0) -
      ((2 : ℝ) ^ n)⁻¹| ≤
      epsUnif L * ((2 : ℝ) ^ n)⁻¹ := by
  have h := tr14_lemma13_ip_extractor_on hL hn univ hX hY z
  simp only [Finset.card_univ, Fintype.card_fin] at h
  have hiff : ∀ x y : IPInput n (200 * L),
      (∀ i : Fin n, ip (x i) (y i) = z i) ↔ liftIP x y = z :=
    fun _ _ => ⟨fun h1 => funext h1, fun h1 i => congrFun h1 i⟩
  simpa [hiff] using h

/-- Flat (uniform) probability distribution on a finite subset `A : Finset (IPInput n b)`. -/
noncomputable def flatDist {n b : Nat} (A : Finset (IPInput n b)) (x : IPInput n b) : ℝ :=
  if x ∈ A then (A.card : ℝ)⁻¹ else 0

/-- Any nonempty finite set `A` satisfying `DenseOn J k 1 A` induces an `IsDistBlockDense J k`
flat distribution `flatDist A`. -/
theorem flatDist_isDistBlockDense {n b k : Nat} {J : Finset (Fin n)} {A : Finset (IPInput n b)}
    (hAne : A.Nonempty) (hA : DenseOn J k 1 A) :
    IsDistBlockDense J k (flatDist A) := by
  have hpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  refine ⟨fun x => by dsimp only [flatDist]; split_ifs <;> positivity, ?_, fun S hSJ v => ?_⟩
  · dsimp only [flatDist]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hpos)]
  · dsimp only [margMass, flatDist]
    have hrew : (∑ x ∈ univ.filter (fun x => projOn S x = v),
        if x ∈ A then (A.card : ℝ)⁻¹ else 0) =
        ((A.filter fun x => projOn S x = v).card : ℝ) * (A.card : ℝ)⁻¹ := by
      rw [← Finset.sum_filter]
      have hfeq : (univ.filter (fun x => projOn S x = v)).filter (fun x => x ∈ A) =
          A.filter (fun x => projOn S x = v) := by
        ext x; simp [and_comm]
      rw [hfeq, Finset.sum_const, nsmul_eq_mul]
    rw [hrew]
    by_cases hne : (A.filter fun x => projOn S x = v).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      obtain ⟨hx₀A, rfl⟩ := Finset.mem_filter.mp hx₀
      have hcard_eq : (A.filter fun x => projOn S x = projOn S x₀).card = fibc S A x₀ := by
        dsimp only [fibc, fiberOn]
        exact congrArg Finset.card (filter_ext_eq A fun x _ => projOn_eq_iff S x₀ x)
      rw [hcard_eq]
      have hd := hA S hSJ x₀ hx₀A
      rw [one_mul] at hd
      have hdR : (fibc S A x₀ : ℝ) * (2 : ℝ) ^ (k * S.card) ≤ (A.card : ℝ) := by
        exact_mod_cast hd
      have hp2 : (0 : ℝ) < (2 : ℝ) ^ (k * S.card) := by positivity
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hpos hp2]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, zero_mul]
      positivity

/-- The full input cube `univ : Finset (IPInput n b)` satisfies `DenseOn univ b 1 univ`
(and hence `DenseOn J k 1 univ` for every `k ≤ b` and `J`). -/
theorem denseOn_univ_ipInput {n b k : Nat} (hk : k ≤ b) (J : Finset (Fin n)) :
    DenseOn J k 1 (univ : Finset (IPInput n b)) := by
  intro S _ x _
  rw [one_mul]
  let freeSlots : Fin n → Finset (Fin b → Bool) :=
    fun i => if i ∈ S then {x i} else univ
  have hfib : fiberOn S (univ : Finset (IPInput n b)) x = Fintype.piFinset freeSlots := by
    ext x'
    simp only [fiberOn, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      freeSlots]
    refine ⟨fun h i => by
        by_cases hi : i ∈ S
        · simp [hi, h i hi]
        · simp [hi],
      fun h i hi => by have := h i; simpa [hi] using this⟩
  dsimp only [fibc]
  rw [hfib, Fintype.card_piFinset]
  have hprod : (∏ i : Fin n, (freeSlots i).card) * (2 ^ b) ^ S.card =
      (univ : Finset (IPInput n b)).card := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    have hS1 : ∏ i ∈ S, (freeSlots i).card = 1 :=
      Finset.prod_eq_one fun i hi => by simp [freeSlots, hi]
    have hSc : ∏ i ∈ univ \ S, (freeSlots i).card = (2 ^ b) ^ (univ \ S).card := by
      have hcongr : ∏ i ∈ univ \ S, (freeSlots i).card = ∏ _i ∈ univ \ S, 2 ^ b :=
        Finset.prod_congr rfl fun i hi => by
          have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
          simp [freeSlots, hni, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [hcongr, Finset.prod_const]
    rw [hS1, mul_one, hSc, ← pow_add, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)]
    simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hle : 2 ^ (k * S.card) ≤ (2 ^ b) ^ S.card := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hk)
  calc (∏ i : Fin n, (freeSlots i).card) * 2 ^ (k * S.card)
      ≤ (∏ i : Fin n, (freeSlots i).card) * (2 ^ b) ^ S.card := Nat.mul_le_mul_left _ hle
    _ = (univ : Finset (IPInput n b)).card := hprod

/-- Multiplicative `epsUnif L`-uniformity of global `IP_b^n` preimage sizes `|G⁻¹(z)|`
(`TR14-147` Corollary 14 proof, direct consequence of Lemma 13 applied to `flatDist univ`). -/
theorem ipGlobalFiber_card_approx {n L : Nat} (hL : 4 ≤ L) (hn : 16 * (n + 2) ≤ 2 ^ L)
    (z : Assignment n) :
    (1 - epsUnif L) * (((2 : ℝ) ^ (2 * (200 * L) * n)) / (2 : ℝ) ^ n) ≤
      ((ipGlobalFiber n (200 * L) z).card : ℝ) ∧
    ((ipGlobalFiber n (200 * L) z).card : ℝ) ≤
      (1 + epsUnif L) * (((2 : ℝ) ^ (2 * (200 * L) * n)) / (2 : ℝ) ^ n) := by
  have huniv_ne : (univ : Finset (IPInput n (200 * L))).Nonempty :=
    ⟨fun _ _ => false, Finset.mem_univ _⟩
  have hD : IsDistBlockDense univ (120 * L) (flatDist (univ : Finset (IPInput n (200 * L)))) :=
    flatDist_isDistBlockDense huniv_ne (denseOn_univ_ipInput (by omega) univ)
  have h13 := tr14_lemma13_ip_extractor hL hn hD hD z
  have hcardU : ((univ : Finset (IPInput n (200 * L))).card : ℝ) = (2 : ℝ) ^ ((200 * L) * n) := by
    have hc : (univ : Finset (IPInput n (200 * L))).card = (2 ^ (200 * L)) ^ n := by
      simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [hc, ← pow_mul]
    push_cast
    rfl
  set U : ℝ := (2 : ℝ) ^ (2 * (200 * L) * n)
  have hUpos : 0 < U := by positivity
  have hU_eq : ((univ : Finset (IPInput n (200 * L))).card : ℝ) *
      ((univ : Finset (IPInput n (200 * L))).card : ℝ) = U := by
    rw [hcardU, ← pow_add]
    dsimp only [U]
    congr 1; ring
  have hprob_eq : (∑ x : IPInput n (200 * L), ∑ y : IPInput n (200 * L),
      if liftIP x y = z then
        flatDist (univ : Finset (IPInput n (200 * L))) x *
        flatDist (univ : Finset (IPInput n (200 * L))) y
      else 0) = ((ipGlobalFiber n (200 * L) z).card : ℝ) / U := by
    dsimp only [flatDist, ipGlobalFiber]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [Finset.natCast_card_filter, Fintype.sum_prod_type]
    have hpt : ∀ x y : IPInput n (200 * L),
        (if liftIP x y = z then
          ((univ : Finset (IPInput n (200 * L))).card : ℝ)⁻¹ *
          ((univ : Finset (IPInput n (200 * L))).card : ℝ)⁻¹
        else 0) =
        (if liftIP x y = z then (1 : ℝ) else 0) * U⁻¹ := by
      intro x y
      rw [← mul_inv, hU_eq]
      by_cases h : liftIP x y = z <;> simp [h]
    simp_rw [hpt, ← Finset.sum_mul, div_eq_mul_inv]
  rw [hprob_eq] at h13
  obtain ⟨hhi, hlo⟩ := abs_sub_le_iff.mp h13
  have hm2 := mul_le_mul_of_nonneg_left hhi hUpos.le
  have hcancel : U * (((ipGlobalFiber n (200 * L) z).card : ℝ) / U - ((2 : ℝ) ^ n)⁻¹) =
      ((ipGlobalFiber n (200 * L) z).card : ℝ) - U / (2 : ℝ) ^ n := by
    have hne : U ≠ 0 := ne_of_gt hUpos
    field_simp [hne]
  have hcancel2 : U * (((ipGlobalFiber n (200 * L) z).card : ℝ) / U) =
      ((ipGlobalFiber n (200 * L) z).card : ℝ) := mul_div_cancel₀ _ (ne_of_gt hUpos)
  constructor
  · have hm := mul_le_mul_of_nonneg_left hlo hUpos.le
    rw [mul_sub, hcancel2] at hm
    have hUdiv : U * ((2 : ℝ) ^ n)⁻¹ = U / (2 : ℝ) ^ n := (div_eq_mul_inv U _).symm
    have hUeps : U * (epsUnif L * ((2 : ℝ) ^ n)⁻¹) = epsUnif L * (U / (2 : ℝ) ^ n) := by
      rw [div_eq_mul_inv]; ring
    linarith
  · rw [hcancel] at hm2
    have hUeps : U * (epsUnif L * ((2 : ℝ) ^ n)⁻¹) = epsUnif L * (U / (2 : ℝ) ^ n) := by
      rw [div_eq_mul_inv]; ring
    linarith

/-! ## Section 2: Conjunction Rectangles (`Definition 10`) & `Corollary 14` / `Proposition 17` -/

/-- Canonical conjunction `Cube n` fixing each coordinate `i ∈ I` to `ip (α i) (β i)`. -/
def fixedCube {n b : Nat} (I : Finset (Fin n)) (α β : IPInput n b) : Cube n :=
  Cube.ofPat fun i => if i ∈ I then some (ip (α i) (β i)) else none

/-- Width of `fixedCube I α β` equals `I.card`. -/
theorem fixedCube_width {n b : Nat} (I : Finset (Fin n)) (α β : IPInput n b) :
    (fixedCube I α β).width = I.card := by
  dsimp only [fixedCube]
  rw [← (Cube.ofPat _).toPat_width, Cube.toPat_ofPat]
  dsimp only [PatCube.width]
  congr 1
  ext i
  by_cases hi : i ∈ I <;> simp [hi]

/-- Membership characterization for `fixedCube I α β`: `z` satisfies `fixedCube I α β` iff
`∀ i ∈ I, z i = ip (α i) (β i)`. -/
theorem fixedCube_mem_iff {n b : Nat} (I : Finset (Fin n)) (α β : IPInput n b)
    (z : Assignment n) :
    (fixedCube I α β).mem z = true ↔ ∀ i ∈ I, z i = ip (α i) (β i) := by
  dsimp only [fixedCube]
  rw [Cube.ofPat_mem]
  dsimp only [PatCube.mem]
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    have hi' := h i (List.mem_finRange i)
    simpa [hi] using hi'
  · intro h i _
    by_cases hi : i ∈ I
    · simp [hi, h i hi]
    · simp [hi]

/-- **`TR14-147` Definition 10 (`IsConjRect`):**
A combinatorial rectangle `X × Y` is a `(d, ε)`-conjunction rectangle if there exist `a ≥ 0` and
`C : Cube n` of width `≤ d` such that `accRect X Y z ∈ [1 - ε, 1 + ε] · a · C.ind ℝ z` for all `z`. -/
def IsConjRect {n b : Nat} (d : Nat) (ε : ℝ) (X Y : Finset (IPInput n b)) : Prop :=
  ∃ (a : ℝ) (C : Cube n),
    0 ≤ a ∧ C.width ≤ d ∧
    ∀ z : Assignment n,
      (1 - ε) * (a * C.ind ℝ z) ≤ accRect X Y z ∧
      accRect X Y z ≤ (1 + ε) * (a * C.ind ℝ z)

/-- **`TR14-147` Corollary 14 / Proposition 17 (`tr14_cor14_prop17_conj_rect`):**
If `X` and `Y` are fixed to `(α, β)` on `I ⊆ [n]` and `(0.6 · b)`-dense (`120 · L`-dense) on the
free coordinates `[n] \ I` (`b = 200 · L`, `4 ≤ L`, `16 * (n + 2) ≤ 2 ^ L`), then `X × Y` is an
`(|I|, epsPack L)`-conjunction rectangle (`epsPack L = 2^{-b / 100}`). -/
theorem tr14_cor14_prop17_conj_rect {n L : Nat} (hL : 4 ≤ L) (hn : 16 * (n + 2) ≤ 2 ^ L)
    (I : Finset (Fin n)) (α β : IPInput n (200 * L))
    (X Y : Finset (IPInput n (200 * L)))
    (hXfix : ∀ x ∈ X, ∀ i ∈ I, x i = α i)
    (hYfix : ∀ y ∈ Y, ∀ i ∈ I, y i = β i)
    (hXdense : DenseOn (univ \ I) (120 * L) 1 X)
    (hYdense : DenseOn (univ \ I) (120 * L) 1 Y) :
    IsConjRect I.card (epsPack L) X Y := by
  obtain ⟨hu_pos, hp_pos, h3u, hp_small⟩ := epsUnif_epsPack_bounds hL
  by_cases hXne : X.Nonempty
  · by_cases hYne : Y.Nonempty
    · let J := univ \ I
      let D0 : ℝ := ((2 : ℝ) ^ (2 * (200 * L) * n)) / (2 : ℝ) ^ n
      let N0 : ℝ := ((X.card : ℝ) * (Y.card : ℝ)) / (2 : ℝ) ^ J.card
      let a : ℝ := N0 / D0
      refine ⟨a, fixedCube I α β, by dsimp only [a, N0, D0]; positivity,
        le_of_eq (fixedCube_width I α β), fun z => ?_⟩
      by_cases hmem : (fixedCube I α β).mem z = true
      · have hC1 : (fixedCube I α β).ind ℝ z = 1 := by simp [Cube.ind, hmem]
        rw [hC1, mul_one]
        have hIag := (fixedCube_mem_iff I α β z).mp hmem
        have hDX := flatDist_isDistBlockDense hXne hXdense
        have hDY := flatDist_isDistBlockDense hYne hYdense
        have h13 := tr14_lemma13_ip_extractor_on hL hn J hDX hDY z
        have hXYpos : (0 : ℝ) < (X.card : ℝ) * (Y.card : ℝ) :=
          mul_pos (Nat.cast_pos.mpr hXne.card_pos) (Nat.cast_pos.mpr hYne.card_pos)
        have hprob_eq : (∑ x : IPInput n (200 * L), ∑ y : IPInput n (200 * L),
            if ∀ i ∈ J, ip (x i) (y i) = z i then flatDist X x * flatDist Y y else 0) =
            ((ipGlobalFiber n (200 * L) z ∩ (X ×ˢ Y)).card : ℝ) /
              ((X.card : ℝ) * (Y.card : ℝ)) := by
          have hinter : ipGlobalFiber n (200 * L) z ∩ (X ×ˢ Y) =
              (X ×ˢ Y).filter (fun p => ∀ i ∈ J, ip (p.1 i) (p.2 i) = z i) := by
            ext p
            simp only [Finset.mem_inter, ipGlobalFiber, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_product]
            refine ⟨fun ⟨hl, hx, hy⟩ => ⟨⟨hx, hy⟩, fun i _ => congrFun hl i⟩,
              fun ⟨⟨hx, hy⟩, hJ⟩ => ⟨funext fun i => ?_, hx, hy⟩⟩
            by_cases hi : i ∈ I
            · dsimp only [liftIP]
              rw [hXfix p.1 hx i hi, hYfix p.2 hy i hi, (hIag i hi).symm]
            · exact hJ i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)
          rw [hinter, Finset.natCast_card_filter, Finset.sum_product]
          dsimp only [flatDist]
          have hrow : (∑ x : IPInput n (200 * L), ∑ y : IPInput n (200 * L),
              if ∀ i ∈ J, ip (x i) (y i) = z i then
                (if x ∈ X then (X.card : ℝ)⁻¹ else 0) * (if y ∈ Y then (Y.card : ℝ)⁻¹ else 0)
              else 0) =
              ∑ x ∈ X, ∑ y ∈ Y,
                (if ∀ i ∈ J, ip (x i) (y i) = z i then (1 : ℝ) else 0) *
                  ((X.card : ℝ)⁻¹ * (Y.card : ℝ)⁻¹) := by
            rw [← Finset.sum_subset (Finset.subset_univ X)]
            · refine Finset.sum_congr rfl fun x hx => ?_
              rw [← Finset.sum_subset (Finset.subset_univ Y)]
              · refine Finset.sum_congr rfl fun y hy => ?_
                by_cases h : ∀ i ∈ J, ip (x i) (y i) = z i <;> simp [hx, hy, h]
              · intro y _ hy; simp [hy]
            · intro x _ hx; simp [hx]
          rw [hrow]
          simp_rw [← Finset.sum_mul, ← mul_inv, ← div_eq_mul_inv]
        rw [hprob_eq] at h13
        obtain ⟨hhi_p, hlo_p⟩ := abs_sub_le_iff.mp h13
        have hnum_lo : (1 - epsUnif L) * N0 ≤
            ((ipGlobalFiber n (200 * L) z ∩ (X ×ˢ Y)).card : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left hlo_p hXYpos.le
          have hc1 : ((X.card : ℝ) * (Y.card : ℝ)) *
              (((ipGlobalFiber n (200 * L) z ∩ (X ×ˢ Y)).card : ℝ) /
                ((X.card : ℝ) * (Y.card : ℝ))) =
              ((ipGlobalFiber n (200 * L) z ∩ (X ×ˢ Y)).card : ℝ) :=
            mul_div_cancel₀ _ (ne_of_gt hXYpos)
          rw [mul_sub, hc1] at hm
          dsimp only [N0]
          rw [div_eq_mul_inv]
          nlinarith
        have hnum_hi : ((ipGlobalFiber n (200 * L) z ∩ (X ×ˢ Y)).card : ℝ) ≤
            (1 + epsUnif L) * N0 := by
          have hm := mul_le_mul_of_nonneg_left hhi_p hXYpos.le
          have hc1 : ((X.card : ℝ) * (Y.card : ℝ)) *
              (((ipGlobalFiber n (200 * L) z ∩ (X ×ˢ Y)).card : ℝ) /
                ((X.card : ℝ) * (Y.card : ℝ))) =
              ((ipGlobalFiber n (200 * L) z ∩ (X ×ˢ Y)).card : ℝ) :=
            mul_div_cancel₀ _ (ne_of_gt hXYpos)
          rw [mul_sub, hc1] at hm
          dsimp only [N0]
          rw [div_eq_mul_inv]
          nlinarith
        obtain ⟨hden_lo, hden_hi⟩ := ipGlobalFiber_card_approx hL hn z
        have hD0_pos : 0 < D0 := by dsimp only [D0]; positivity
        have hN0_nn : 0 ≤ N0 := by dsimp only [N0]; positivity
        have h1mu_pos : 0 < 1 - epsUnif L := by linarith
        have hden_pos : 0 < ((ipGlobalFiber n (200 * L) z).card : ℝ) :=
          lt_of_lt_of_le (mul_pos h1mu_pos hD0_pos) hden_lo
        dsimp only [accRect, accSet, a]
        constructor
        · rw [le_div_iff₀ hden_pos]
          calc (1 - epsPack L) * (N0 / D0) * ((ipGlobalFiber n (200 * L) z).card : ℝ)
              ≤ (1 - 3 * epsUnif L) * (N0 / D0) * ((1 + epsUnif L) * D0) := by
                have h1 : (1 - epsPack L) * (N0 / D0) ≤ (1 - 3 * epsUnif L) * (N0 / D0) :=
                  mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hN0_nn hD0_pos.le)
                exact mul_le_mul h1 hden_hi hden_pos.le
                  (mul_nonneg (by linarith) (div_nonneg hN0_nn hD0_pos.le))
            _ = (1 - 3 * epsUnif L) * (1 + epsUnif L) * N0 := by
                have hne : D0 ≠ 0 := ne_of_gt hD0_pos
                field_simp [hne]
            _ ≤ (1 - epsUnif L) * N0 := by nlinarith [sq_nonneg (epsUnif L)]
            _ ≤ ((ipGlobalFiber n (200 * L) z ∩ (X ×ˢ Y)).card : ℝ) := hnum_lo
        · rw [div_le_iff₀ hden_pos]
          calc ((ipGlobalFiber n (200 * L) z ∩ (X ×ˢ Y)).card : ℝ)
              ≤ (1 + epsUnif L) * N0 := hnum_hi
            _ ≤ (1 + 3 * epsUnif L) * (1 - epsUnif L) * N0 := by
                have hsq : 3 * (epsUnif L) ^ 2 ≤ epsUnif L := by nlinarith
                nlinarith
            _ = (1 + 3 * epsUnif L) * (N0 / D0) * ((1 - epsUnif L) * D0) := by
                have hne : D0 ≠ 0 := ne_of_gt hD0_pos
                field_simp [hne]
            _ ≤ (1 + epsPack L) * (N0 / D0) * ((ipGlobalFiber n (200 * L) z).card : ℝ) := by
                have h1 : (1 + 3 * epsUnif L) * (N0 / D0) ≤ (1 + epsPack L) * (N0 / D0) :=
                  mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hN0_nn hD0_pos.le)
                exact mul_le_mul h1 hden_lo (mul_nonneg h1mu_pos.le hD0_pos.le)
                  (mul_nonneg (by linarith) (div_nonneg hN0_nn hD0_pos.le))
      · have hCf : (fixedCube I α β).mem z = false := Bool.eq_false_iff.mpr hmem
        have hC0 : (fixedCube I α β).ind ℝ z = 0 := by simp [Cube.ind, hCf]
        have hempty : ipGlobalFiber n (200 * L) z ∩ (X ×ˢ Y) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          apply hmem
          rw [fixedCube_mem_iff]
          simp only [Finset.mem_inter, ipGlobalFiber, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_product] at hp
          intro i hi
          have hli := congrFun hp.1 i
          dsimp only [liftIP] at hli
          rw [hXfix p.1 hp.2.1 i hi, hYfix p.2 hp.2.2 i hi] at hli
          exact hli.symm
        dsimp only [accRect, accSet]
        simp only [hC0, hempty, Finset.card_empty, Nat.cast_zero, zero_div, mul_zero]
        exact ⟨le_rfl, le_rfl⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hYne
      subst hYne
      refine ⟨0, fixedCube I α β, le_rfl, le_of_eq (fixedCube_width I α β), fun z => ?_⟩
      simp [accRect, accSet]
  · rw [Finset.not_nonempty_iff_eq_empty] at hXne
    subst hXne
    refine ⟨0, fixedCube I α β, le_rfl, le_of_eq (fixedCube_width I α β), fun z => ?_⟩
    simp [accRect, accSet]

/-! ## Section 3: Lifted Distributions (`Definition 15`), Figure 2 `Partition`, `Claim 20`, &
`Lemma 18` -/

/-- Lifted probability mass `D(E) = ∑_z μ(z) · accSet E z` of an event `E` under the uniform-fiber
lift of an outer distribution `μ : Assignment n → ℝ` (`TR14-147` Definition 15). -/
noncomputable def liftedMass {n b : Nat} (μ : Assignment n → ℝ)
    (E : Finset (IPInput n b × IPInput n b)) : ℝ :=
  ∑ z : Assignment n, μ z * accSet E z

/-- Nonnegativity, monotonicity, disjoint additivity, and cylinder upper bound (`Eq. (6)`) for
`liftedMass`. -/
theorem liftedMass_props {n b : Nat} (hb : 2 ≤ b) {μ : Assignment n → ℝ}
    (hμ_nn : ∀ z, 0 ≤ μ z) (hμ_sum : ∑ z : Assignment n, μ z = 1) :
    liftedMass (b := b) μ ∅ = 0 ∧
    (∀ E, 0 ≤ liftedMass (b := b) μ E ∧ liftedMass μ E ≤ 1) ∧
    (∀ {E₁ E₂}, E₁ ⊆ E₂ → liftedMass (b := b) μ E₁ ≤ liftedMass μ E₂) ∧
    (∀ {E₁ E₂}, Disjoint E₁ E₂ →
      liftedMass (b := b) μ (E₁ ∪ E₂) = liftedMass μ E₁ + liftedMass μ E₂) ∧
    (∀ (I : Finset (Fin n)) (α β : IPInput n b),
      liftedMass μ (fixedCyl I α β) ≤ (((2 : ℝ) ^ (2 * b - 2)) ^ I.card)⁻¹) := by
  refine ⟨by simp [liftedMass, accSet],
    fun E => ⟨Finset.sum_nonneg fun z _ => mul_nonneg (hμ_nn z) ((accSet_props hb z).1 E).1, ?_⟩,
    fun hsub => Finset.sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left ((accSet_props hb z).2.1 hsub) (hμ_nn z),
    fun hdisj => ?_, fun I α β => ?_⟩
  · calc ∑ z : Assignment n, μ z * accSet E z
        ≤ ∑ z : Assignment n, μ z * 1 :=
          Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left ((accSet_props hb z).1 E).2 (hμ_nn z)
      _ = 1 := by simp [hμ_sum]
  · dsimp only [liftedMass]
    simp_rw [(accSet_props hb _).2.2.1 hdisj, mul_add, Finset.sum_add_distrib]
  · calc ∑ z : Assignment n, μ z * accSet (fixedCyl I α β) z
        ≤ ∑ z : Assignment n, μ z * (((2 : ℝ) ^ (2 * b - 2)) ^ I.card)⁻¹ :=
          Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (accSet_fixedCyl_le hb I α β z) (hμ_nn z)
      _ = (((2 : ℝ) ^ (2 * b - 2)) ^ I.card)⁻¹ := by rw [← Finset.sum_mul, hμ_sum, one_mul]

/-- List-level disjoint union additivity and subadditivity inside an ambient set `U` for
`liftedMass`. -/
theorem liftedMass_list_disjoint_le {n b : Nat} (hb : 2 ≤ b) {μ : Assignment n → ℝ}
    (hμ_nn : ∀ z, 0 ≤ μ z) (hμ_sum : ∑ z : Assignment n, μ z = 1) :
    ∀ (L : List (Finset (IPInput n b × IPInput n b)))
      (U : Finset (IPInput n b × IPInput n b)),
      L.Pairwise Disjoint →
      (∀ E ∈ L, E ⊆ U) →
      (L.map (liftedMass μ)).sum = liftedMass μ (L.foldr (· ∪ ·) ∅) ∧
      (L.map (liftedMass μ)).sum ≤ liftedMass μ U
  | [], U, _, _ => by
      simp only [List.map_nil, List.sum_nil, List.foldr_nil,
        (liftedMass_props hb hμ_nn hμ_sum).1, true_and]
      exact ((liftedMass_props hb hμ_nn hμ_sum).2.1 U).1
  | E :: Es, U, hpw, hsub => by
      obtain ⟨hdisj_head, hpw_tail⟩ := List.pairwise_cons.mp hpw
      have hdisj_union : Disjoint E (Es.foldr (· ∪ ·) ∅) := by
        clear hpw hpw_tail hsub
        induction Es with
        | nil => simp
        | cons F Fs ih =>
            simp only [List.foldr_cons, Finset.disjoint_union_right]
            exact ⟨hdisj_head F List.mem_cons_self,
              ih fun G hG => hdisj_head G (List.mem_cons_of_mem F hG)⟩
      have ih := liftedMass_list_disjoint_le hb hμ_nn hμ_sum Es U hpw_tail
        (fun F hF => hsub F (List.mem_cons_of_mem E hF))
      have hunion_sub : E ∪ Es.foldr (· ∪ ·) ∅ ⊆ U := by
        have hsub_tail : ∀ G ∈ Es, G ⊆ U := fun G hG => hsub G (List.mem_cons_of_mem E hG)
        refine Finset.union_subset (hsub E List.mem_cons_self) ?_
        clear hpw hdisj_head hpw_tail hdisj_union ih hsub
        induction Es with
        | nil => exact Finset.empty_subset U
        | cons F Fs ihs =>
            exact Finset.union_subset (hsub_tail F List.mem_cons_self)
              (ihs fun G hG => hsub_tail G (List.mem_cons_of_mem F hG))
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      have hadd := (liftedMass_props hb hμ_nn hμ_sum).2.2.2.1 hdisj_union
      rw [ih.1, ← hadd]
      exact ⟨rfl, (liftedMass_props hb hμ_nn hμ_sum).2.2.1 hunion_sub⟩

/-- Division-free conditional `(k, D)`-density of Alice's marginal `X` on coordinate set `J`. -/
def IsCondXDense {n b : Nat} (μ : Assignment n → ℝ) (J : Finset (Fin n)) (k : Nat)
    (X Y : Finset (IPInput n b)) : Prop :=
  ∀ S ⊆ J, ∀ v : IPInput n b,
    liftedMass μ ((X.filter fun x => projOn S x = v) ×ˢ Y) ≤
      ((2 : ℝ) ^ (k * S.card))⁻¹ * liftedMass μ (X ×ˢ Y)

/-- Division-free conditional `(k, D)`-density of Bob's marginal `Y` on coordinate set `J`. -/
def IsCondYDense {n b : Nat} (μ : Assignment n → ℝ) (J : Finset (Fin n)) (k : Nat)
    (X Y : Finset (IPInput n b)) : Prop :=
  ∀ S ⊆ J, ∀ v : IPInput n b,
    liftedMass μ (X ×ˢ (Y.filter fun y => projOn S y = v)) ≤
      ((2 : ℝ) ^ (k * S.card))⁻¹ * liftedMass μ (X ×ˢ Y)

/-- Vacuous conditional density when `J = ∅` (`fixR = univ`). -/
theorem isCondDense_empty {n b k : Nat} (hb : 2 ≤ b) {μ : Assignment n → ℝ}
    (hμ_nn : ∀ z, 0 ≤ μ z) (hμ_sum : ∑ z : Assignment n, μ z = 1)
    (X Y : Finset (IPInput n b)) :
    IsCondXDense μ ∅ k X Y ∧ IsCondYDense μ ∅ k X Y := by
  constructor <;> intro S hS v
  · rw [Finset.subset_empty.mp hS]
    simp only [Finset.card_empty, Nat.mul_zero, pow_zero, inv_one, one_mul]
    exact (liftedMass_props hb hμ_nn hμ_sum).2.2.1
      (Finset.product_subset_product (Finset.filter_subset _ _) (Finset.Subset.refl Y))
  · rw [Finset.subset_empty.mp hS]
    simp only [Finset.card_empty, Nat.mul_zero, pow_zero, inv_one, one_mul]
    exact (liftedMass_props hb hμ_nn hμ_sum).2.2.1
      (Finset.product_subset_product (Finset.Subset.refl X) (Finset.filter_subset _ _))

/-- Tagged subrectangle state maintained by the Figure 2 `Packing Algorithm` (`TR14-147` §2.4.1). -/
structure TaggedRect (n b : Nat) where
  -- Alice side of the subrectangle.
  X : Finset (IPInput n b)
  -- Bob side of the subrectangle.
  Y : Finset (IPInput n b)
  -- Fixed block indices `fix_R ⊆ [n]`.
  fixR : Finset (Fin n)
  -- Fixed Alice block values on `fixR`.
  α : IPInput n b
  -- Fixed Bob block values on `fixR`.
  β : IPInput n b
  -- Boolean tag: `true` for `dense`, `false` for `live`.
  isDense : Bool

/-- Figure 2 per-round error parameter `δ = epsPack L / (2 * (n + 1))`. -/
noncomputable def partDelta (n L : Nat) : ℝ :=
  epsPack L / (2 * ((n : ℝ) + 1))

/-- **`TR14-147` Claim 20 Arithmetic Core (`tr14_claim20_live_density_arith`):**
For `4 ≤ L`, `16 * (n + 2) ≤ 2 ^ L`, and `1 ≤ s`,
`2^{-380 L s} ≤ 2^{-160 L s} · 2^{-200 L s} · (partDelta n L)²`. -/
theorem tr14_claim20_live_density_arith {n L s : Nat} (hL : 4 ≤ L)
    (hn : 16 * (n + 2) ≤ 2 ^ L) (hs : 1 ≤ s) :
    ((2 : ℝ) ^ (380 * L * s))⁻¹ ≤
      ((2 : ℝ) ^ (160 * L * s))⁻¹ * ((2 : ℝ) ^ (200 * L * s))⁻¹ * (partDelta n L) ^ 2 := by
  dsimp only [partDelta, epsPack]
  have h2n : 2 * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ L := by
    have hNat : 2 * (n + 1) ≤ 2 ^ L := by omega
    exact_mod_cast hNat
  have hsq_den : (2 * ((n : ℝ) + 1)) ^ 2 ≤ (2 : ℝ) ^ (2 * L) := by
    calc (2 * ((n : ℝ) + 1)) ^ 2 ≤ ((2 : ℝ) ^ L) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2n 2
      _ = (2 : ℝ) ^ (2 * L) := by rw [← pow_mul]; congr 1; ring
  have hdelta_ge : ((2 : ℝ) ^ (6 * L))⁻¹ ≤
      (((2 : ℝ) ^ (2 * L))⁻¹ / (2 * ((n : ℝ) + 1))) ^ 2 := by
    rw [div_pow, inv_pow, ← pow_mul, div_eq_mul_inv]
    have h1 : ((2 : ℝ) ^ (2 * L))⁻¹ ≤ ((2 * ((n : ℝ) + 1)) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hsq_den
    calc ((2 : ℝ) ^ (6 * L))⁻¹
        = ((2 : ℝ) ^ (2 * L * 2))⁻¹ * ((2 : ℝ) ^ (2 * L))⁻¹ := by
          rw [← mul_inv, ← pow_add]; congr 2; ring
      _ ≤ ((2 : ℝ) ^ (2 * L * 2))⁻¹ * ((2 * ((n : ℝ) + 1)) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  calc ((2 : ℝ) ^ (380 * L * s))⁻¹
      ≤ ((2 : ℝ) ^ (360 * L * s + 6 * L))⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by nlinarith))
    _ = ((2 : ℝ) ^ (160 * L * s))⁻¹ * ((2 : ℝ) ^ (200 * L * s))⁻¹ * ((2 : ℝ) ^ (6 * L))⁻¹ := by
        rw [← mul_inv, ← mul_inv, ← pow_add, ← pow_add]; congr 2; ring
    _ ≤ ((2 : ℝ) ^ (160 * L * s))⁻¹ * ((2 : ℝ) ^ (200 * L * s))⁻¹ *
          ((((2 : ℝ) ^ (2 * L))⁻¹ / (2 * ((n : ℝ) + 1))) ^ 2) :=
        mul_le_mul_of_nonneg_left hdelta_ge (by positivity)

/-- **`TR14-147` Eq. `(6)` vs. Eq. `(7)` Width Deduction (`fixR_card_le_of_live_mass`):**
If `(X, Y)` is fixed on `I` (`X × Y ⊆ fixedCyl I α β`), `D(L) ≥ 2^{-10 L d}`, and
`D(X × Y) ≥ 2^{-380 L |I|} · D(L)`, then `|I| ≤ d`. -/
theorem fixR_card_le_of_live_mass {n L d : Nat} (hL : 4 ≤ L)
    {μ : Assignment n → ℝ} (hμ_nn : ∀ z, 0 ≤ μ z) (hμ_sum : ∑ z : Assignment n, μ z = 1)
    {X_L Y_L X Y : Finset (IPInput n (200 * L))}
    {I : Finset (Fin n)} {α β : IPInput n (200 * L)}
    (hXfix : ∀ x ∈ X, ∀ i ∈ I, x i = α i)
    (hYfix : ∀ y ∈ Y, ∀ i ∈ I, y i = β i)
    (hDL : ((2 : ℝ) ^ (10 * L * d))⁻¹ ≤ liftedMass μ (X_L ×ˢ Y_L))
    (hlive : ((2 : ℝ) ^ (380 * L * I.card))⁻¹ * liftedMass μ (X_L ×ˢ Y_L) ≤
      liftedMass μ (X ×ˢ Y)) :
    I.card ≤ d := by
  have hb : 2 ≤ 200 * L := by omega
  have hsub : X ×ˢ Y ⊆ fixedCyl I α β := by
    intro p hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, fun i hi => ⟨hXfix p.1 hx i hi, hYfix p.2 hy i hi⟩⟩
  have h6 : liftedMass μ (X ×ˢ Y) ≤ (((2 : ℝ) ^ (2 * (200 * L) - 2)) ^ I.card)⁻¹ :=
    le_trans ((liftedMass_props hb hμ_nn hμ_sum).2.2.1 hsub)
      ((liftedMass_props hb hμ_nn hμ_sum).2.2.2.2 I α β)
  have h7 : ((2 : ℝ) ^ (380 * L * I.card + 10 * L * d))⁻¹ ≤ liftedMass μ (X ×ˢ Y) := by
    calc ((2 : ℝ) ^ (380 * L * I.card + 10 * L * d))⁻¹
        = ((2 : ℝ) ^ (380 * L * I.card))⁻¹ * ((2 : ℝ) ^ (10 * L * d))⁻¹ := by
          rw [pow_add, mul_inv]
      _ ≤ ((2 : ℝ) ^ (380 * L * I.card))⁻¹ * liftedMass μ (X_L ×ˢ Y_L) :=
          mul_le_mul_of_nonneg_left hDL (by positivity)
      _ ≤ liftedMass μ (X ×ˢ Y) := hlive
  have hchain : ((2 : ℝ) ^ (380 * L * I.card + 10 * L * d))⁻¹ ≤
      ((2 : ℝ) ^ ((2 * (200 * L) - 2) * I.card))⁻¹ := by
    rw [← pow_mul] at h6
    exact le_trans h7 h6
  have hpow_le : (2 : ℝ) ^ ((2 * (200 * L) - 2) * I.card) ≤
      (2 : ℝ) ^ (380 * L * I.card + 10 * L * d) := by
    by_contra hgt
    push Not at hgt
    have hinv_lt2 : ((2 : ℝ) ^ ((2 * (200 * L) - 2) * I.card))⁻¹ <
        ((2 : ℝ) ^ (380 * L * I.card + 10 * L * d))⁻¹ :=
      inv_strictAnti₀ (by positivity) hgt
    linarith
  have hexp_le : (2 * (200 * L) - 2) * I.card ≤ 380 * L * I.card + 10 * L * d := by
    by_contra hgt
    push Not at hgt
    have hstrict : (2 : ℝ) ^ (380 * L * I.card + 10 * L * d) <
        (2 : ℝ) ^ ((2 * (200 * L) - 2) * I.card) :=
      pow_lt_pow_right₀ (by norm_num) hgt
    linarith
  have h400 : (2 * (200 * L) - 2) + 2 = 400 * L := by omega
  have hmul400 : (2 * (200 * L) - 2) * I.card + 2 * I.card = 400 * L * I.card := by
    calc (2 * (200 * L) - 2) * I.card + 2 * I.card
        = ((2 * (200 * L) - 2) + 2) * I.card := (Nat.add_mul _ _ _).symm
      _ = 400 * L * I.card := by rw [h400]
  nlinarith

/-- Partition a finite set `Z` by `projOn I` across `Fintype.piFinset (cubeSlots I)`:
pairwise disjointness and exact union `Z`. -/
theorem filter_projOn_partition {n b : Nat} (I : Finset (Fin n)) (Z : Finset (IPInput n b)) :
    let W := Fintype.piFinset (cubeSlots (ι := Fin b) I)
    W.biUnion (fun w => Z.filter fun z => projOn I z = w) = Z ∧
    ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ →
      Disjoint (Z.filter fun z => projOn I z = w₁) (Z.filter fun z => projOn I z = w₂) := by
  intro W
  refine ⟨?_, fun w₁ _ w₂ _ hne => ?_⟩
  · ext z
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hz, _⟩ => hz, fun hz => ⟨projOn I z, projOn_mem I z, hz, rfl⟩⟩
  · rw [Finset.disjoint_filter]
    intro z _ h1 h2
    exact hne (h1.symm.trans h2)

/-- Additive decomposition of `liftedMass μ (X ×ˢ Y)` over `projOn I` slices on Bob's side
(and symmetrically on Alice's side). -/
theorem liftedMass_sum_projOn_Y {n b : Nat} (hb : 2 ≤ b) {μ : Assignment n → ℝ}
    (hμ_nn : ∀ z, 0 ≤ μ z) (hμ_sum : ∑ z : Assignment n, μ z = 1)
    (I : Finset (Fin n)) (X Y : Finset (IPInput n b)) :
    (∑ w ∈ Fintype.piFinset (cubeSlots (ι := Fin b) I),
      liftedMass μ (X ×ˢ (Y.filter fun y => projOn I y = w))) =
      liftedMass μ (X ×ˢ Y) := by
  classical
  obtain ⟨hU, hdisj⟩ := filter_projOn_partition I Y
  set W := Fintype.piFinset (cubeSlots (ι := Fin b) I)
  have hgen : ∀ S : Finset (IPInput n b), (S : Finset _) ⊆ W →
      (∑ w ∈ S, liftedMass μ (X ×ˢ (Y.filter fun y => projOn I y = w))) =
        liftedMass μ (X ×ˢ S.biUnion (fun w => Y.filter fun y => projOn I y = w)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro _
        simp [(liftedMass_props hb hμ_nn hμ_sum).1]
    | @insert w₀ S hw₀ ih =>
        intro hSW
        rw [Finset.sum_insert hw₀, Finset.biUnion_insert, Finset.product_union]
        have hdY : Disjoint (Y.filter fun y => projOn I y = w₀)
            (S.biUnion fun w => Y.filter fun y => projOn I y = w) := by
          rw [Finset.disjoint_biUnion_right]
          intro w hw
          exact hdisj w₀ (hSW (Finset.mem_insert_self w₀ S))
            w (hSW (Finset.mem_insert_of_mem hw)) (fun h => hw₀ (h ▸ hw))
        have hdXY : Disjoint (X ×ˢ (Y.filter fun y => projOn I y = w₀))
            (X ×ˢ S.biUnion fun w => Y.filter fun y => projOn I y = w) := by
          rw [Finset.disjoint_iff_ne]
          rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
          cases heq
          exact Finset.disjoint_left.mp hdY (Finset.mem_product.mp hp₁).2
            (Finset.mem_product.mp hp₂).2
        rw [(liftedMass_props hb hμ_nn hμ_sum).2.2.2.1 hdXY,
          ih (Finset.Subset.trans (Finset.subset_insert w₀ S) hSW)]
  rw [hgen W (Finset.Subset.refl W), hU]

/-- Additive decomposition of `liftedMass μ (X ×ˢ Y)` over `projOn I` slices on Alice's side. -/
theorem liftedMass_sum_projOn_X {n b : Nat} (hb : 2 ≤ b) {μ : Assignment n → ℝ}
    (hμ_nn : ∀ z, 0 ≤ μ z) (hμ_sum : ∑ z : Assignment n, μ z = 1)
    (I : Finset (Fin n)) (X Y : Finset (IPInput n b)) :
    (∑ v ∈ Fintype.piFinset (cubeSlots (ι := Fin b) I),
      liftedMass μ ((X.filter fun x => projOn I x = v) ×ˢ Y)) =
      liftedMass μ (X ×ˢ Y) := by
  classical
  obtain ⟨hU, hdisj⟩ := filter_projOn_partition I X
  set W := Fintype.piFinset (cubeSlots (ι := Fin b) I)
  have hgen : ∀ S : Finset (IPInput n b), (S : Finset _) ⊆ W →
      (∑ v ∈ S, liftedMass μ ((X.filter fun x => projOn I x = v) ×ˢ Y)) =
        liftedMass μ (S.biUnion (fun v => X.filter fun x => projOn I x = v) ×ˢ Y) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro _
        simp [(liftedMass_props hb hμ_nn hμ_sum).1]
    | @insert v₀ S hv₀ ih =>
        intro hSW
        rw [Finset.sum_insert hv₀, Finset.biUnion_insert, Finset.union_product]
        have hdX : Disjoint (X.filter fun x => projOn I x = v₀)
            (S.biUnion fun v => X.filter fun x => projOn I x = v) := by
          rw [Finset.disjoint_biUnion_right]
          intro v hv
          exact hdisj v₀ (hSW (Finset.mem_insert_self v₀ S))
            v (hSW (Finset.mem_insert_of_mem hv)) (fun h => hv₀ (h ▸ hv))
        have hdXY : Disjoint ((X.filter fun x => projOn I x = v₀) ×ˢ Y)
            ((S.biUnion fun v => X.filter fun x => projOn I x = v) ×ˢ Y) := by
          rw [Finset.disjoint_iff_ne]
          rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
          cases heq
          exact Finset.disjoint_left.mp hdX (Finset.mem_product.mp hp₁).1
            (Finset.mem_product.mp hp₂).1
        rw [(liftedMass_props hb hμ_nn hμ_sum).2.2.2.1 hdXY,
          ih (Finset.Subset.trans (Finset.subset_insert v₀ S) hSW)]
  rw [hgen W (Finset.Subset.refl W), hU]

section
open Classical

/-- Figure 2 Subroutine `Partition` (`TR14-147` §2.4.1) executed by structural recursion on
`fuel ≥ X.card + Y.card + 1`. -/
noncomputable def partitionLoop {n L : Nat} (μ : Assignment n → ℝ)
    (r : TaggedRect n (200 * L)) :
    Nat → Finset (IPInput n (200 * L)) → Finset (IPInput n (200 * L)) →
      List (TaggedRect n (200 * L))
  | 0, _, _ => []
  | fuel + 1, X, Y =>
      let δ := partDelta n L
      let freeR := univ \ r.fixR
      if liftedMass μ (X ×ˢ Y) ≤ δ * liftedMass μ (r.X ×ˢ r.Y) then
        []
      else if hXD : ¬ IsCondXDense μ freeR (160 * L) X Y then
        have hex : ∃ I, I ⊆ freeR ∧ ∃ v : IPInput n (200 * L),
            ((2 : ℝ) ^ (160 * L * I.card))⁻¹ * liftedMass μ (X ×ˢ Y) <
              liftedMass μ ((X.filter fun x => projOn I x = v) ×ˢ Y) := by
          dsimp only [IsCondXDense] at hXD
          push Not at hXD
          obtain ⟨I, hI, v, hv⟩ := hXD
          exact ⟨I, hI, v, hv⟩
        let I := Classical.choose hex
        let v := Classical.choose (Classical.choose_spec hex).2
        let Xv := X.filter fun x => projOn I x = v
        let Xrem := X.filter fun x => projOn I x ≠ v
        let W := Fintype.piFinset (cubeSlots (ι := Fin (200 * L)) I)
        let Bgood := W.filter fun w =>
          δ * ((2 : ℝ) ^ (200 * L * I.card))⁻¹ * liftedMass μ (Xv ×ˢ Y) <
            liftedMass μ (Xv ×ˢ (Y.filter fun y => projOn I y = w))
        let liveRects : List (TaggedRect n (200 * L)) :=
          Bgood.toList.map fun w =>
            { X := Xv
              Y := Y.filter fun y => projOn I y = w
              fixR := r.fixR ∪ I
              α := fun i => if i ∈ I then v i else r.α i
              β := fun i => if i ∈ I then w i else r.β i
              isDense := false }
        liveRects ++ partitionLoop μ r fuel Xrem Y
      else if hYD : ¬ IsCondYDense μ freeR (160 * L) X Y then
        have hex : ∃ I, I ⊆ freeR ∧ ∃ w : IPInput n (200 * L),
            ((2 : ℝ) ^ (160 * L * I.card))⁻¹ * liftedMass μ (X ×ˢ Y) <
              liftedMass μ (X ×ˢ (Y.filter fun y => projOn I y = w)) := by
          dsimp only [IsCondYDense] at hYD
          push Not at hYD
          obtain ⟨I, hI, w, hw⟩ := hYD
          exact ⟨I, hI, w, hw⟩
        let I := Classical.choose hex
        let w := Classical.choose (Classical.choose_spec hex).2
        let Yw := Y.filter fun y => projOn I y = w
        let Yrem := Y.filter fun y => projOn I y ≠ w
        let W := Fintype.piFinset (cubeSlots (ι := Fin (200 * L)) I)
        let Agood := W.filter fun v =>
          δ * ((2 : ℝ) ^ (200 * L * I.card))⁻¹ * liftedMass μ (X ×ˢ Yw) <
            liftedMass μ ((X.filter fun x => projOn I x = v) ×ˢ Yw)
        let liveRects : List (TaggedRect n (200 * L)) :=
          Agood.toList.map fun v =>
            { X := X.filter fun x => projOn I x = v
              Y := Yw
              fixR := r.fixR ∪ I
              α := fun i => if i ∈ I then v i else r.α i
              β := fun i => if i ∈ I then w i else r.β i
              isDense := false }
        liveRects ++ partitionLoop μ r fuel X Yrem
      else
        [{ X := X, Y := Y, fixR := r.fixR, α := r.α, β := r.β, isDense := true }]

end

/-- Output invariant of a single child rectangle `c` produced by `partitionLoop μ r`. -/
def ValidChild {n L : Nat} (μ : Assignment n → ℝ) (r c : TaggedRect n (200 * L))
    (X Y : Finset (IPInput n (200 * L))) : Prop :=
  c.X ⊆ X ∧ c.Y ⊆ Y ∧
  0 < liftedMass μ (c.X ×ˢ c.Y) ∧
  (∀ x ∈ c.X, ∀ i ∈ c.fixR, x i = c.α i) ∧
  (∀ y ∈ c.Y, ∀ i ∈ c.fixR, y i = c.β i) ∧
  (if c.isDense then
      c.fixR = r.fixR ∧
      IsCondXDense μ (univ \ c.fixR) (160 * L) c.X c.Y ∧
      IsCondYDense μ (univ \ c.fixR) (160 * L) c.X c.Y
   else
      r.fixR ⊆ c.fixR ∧ r.fixR.card + 1 ≤ c.fixR.card ∧
      ((2 : ℝ) ^ (380 * L * (c.fixR.card - r.fixR.card)))⁻¹ * liftedMass μ (r.X ×ˢ r.Y) ≤
        liftedMass μ (c.X ×ˢ c.Y))

/-- Full soundness, disjointness, Claim 20 live-density progress, and telescopic `(1 - 2 δ)` mass
preservation of Figure 2 `partitionLoop`. -/
theorem partitionLoop_spec {n L : Nat} (hL : 4 ≤ L) (hn : 16 * (n + 2) ≤ 2 ^ L)
    {μ : Assignment n → ℝ} (hμ_nn : ∀ z, 0 ≤ μ z) (hμ_sum : ∑ z : Assignment n, μ z = 1)
    (r : TaggedRect n (200 * L))
    (hr_pos : 0 < liftedMass μ (r.X ×ˢ r.Y))
    (hrX : ∀ x ∈ r.X, ∀ i ∈ r.fixR, x i = r.α i)
    (hrY : ∀ y ∈ r.Y, ∀ i ∈ r.fixR, y i = r.β i) :
    ∀ (fuel : Nat) (X Y : Finset (IPInput n (200 * L))),
      X ⊆ r.X → Y ⊆ r.Y → X.card + Y.card < fuel →
      let out := partitionLoop μ r fuel X Y
      (∀ c ∈ out, ValidChild μ r c X Y) ∧
      (out.map fun c => c.X ×ˢ c.Y).Pairwise Disjoint ∧
      (1 - partDelta n L) * liftedMass μ (X ×ˢ Y) - partDelta n L * liftedMass μ (r.X ×ˢ r.Y) ≤
        (out.map fun c => liftedMass μ (c.X ×ˢ c.Y)).sum := by
  classical
  have hb : 2 ≤ 200 * L := by omega
  have hδ_pos : 0 < partDelta n L := by
    dsimp only [partDelta]
    exact div_pos (epsUnif_epsPack_bounds hL).2.1 (by positivity)
  have hδ_le1 : partDelta n L ≤ 1 := by
    dsimp only [partDelta]
    have hp0 := (epsUnif_epsPack_bounds hL).2.1
    have hp := (epsUnif_epsPack_bounds hL).2.2.2
    have hden : (1 : ℝ) ≤ 2 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact le_trans (div_le_self hp0.le hden) (by linarith)
  intro fuel
  induction fuel with
  | zero =>
      intro X Y _ _ hlt
      omega
  | succ fuel ih =>
      intro X Y hXr hYr hfuel
      dsimp only [partitionLoop]
      by_cases hC1 : liftedMass μ (X ×ˢ Y) ≤ partDelta n L * liftedMass μ (r.X ×ˢ r.Y)
      · rw [ite_pos_any _ hC1]
        refine ⟨fun _ h => False.elim (List.not_mem_nil h), List.Pairwise.nil, ?_⟩
        simp only [List.map_nil, List.sum_nil]
        have hnnXY : 0 ≤ liftedMass μ (X ×ˢ Y) := ((liftedMass_props hb hμ_nn hμ_sum).2.1 _).1
        nlinarith
      · rw [ite_neg_any _ hC1]
        push Not at hC1
        by_cases hXD : ¬ IsCondXDense μ (univ \ r.fixR) (160 * L) X Y
        · rw [dite_pos_any _ hXD]
          have hex : ∃ I, I ⊆ univ \ r.fixR ∧ ∃ v : IPInput n (200 * L),
            ((2 : ℝ) ^ (160 * L * I.card))⁻¹ * liftedMass μ (X ×ˢ Y) <
              liftedMass μ ((X.filter fun x => projOn I x = v) ×ˢ Y) := by
            dsimp only [IsCondXDense] at hXD
            push Not at hXD
            obtain ⟨I, hI, v, hv⟩ := hXD
            exact ⟨I, hI, v, hv⟩
          set I := Classical.choose hex
          have hI_sub : I ⊆ univ \ r.fixR := (Classical.choose_spec hex).1
          set v := Classical.choose (Classical.choose_spec hex).2
          have hv_heavy : ((2 : ℝ) ^ (160 * L * I.card))⁻¹ * liftedMass μ (X ×ˢ Y) <
              liftedMass μ ((X.filter fun x => projOn I x = v) ×ˢ Y) :=
            Classical.choose_spec (Classical.choose_spec hex).2
          set Xv := X.filter fun x => projOn I x = v
          set Xrem := X.filter fun x => projOn I x ≠ v
          have hIne : 1 ≤ I.card := by
            by_contra h0
            have hI0 : I = ∅ := Finset.card_eq_zero.mp (by omega)
            rw [hI0] at hv_heavy
            simp only [Finset.card_empty, Nat.mul_zero, pow_zero, inv_one, one_mul] at hv_heavy
            have hle : liftedMass μ (Xv ×ˢ Y) ≤ liftedMass μ (X ×ˢ Y) :=
              (liftedMass_props hb hμ_nn hμ_sum).2.2.1
                (Finset.product_subset_product (Finset.filter_subset _ X) (Finset.Subset.refl Y))
            linarith
          have hXv_pos : 0 < liftedMass μ (Xv ×ˢ Y) :=
            lt_trans (mul_pos (by positivity) (lt_trans (mul_pos hδ_pos hr_pos) hC1)) hv_heavy
          have hXv_ne : Xv.Nonempty := by
            by_contra hem
            rw [Finset.not_nonempty_iff_eq_empty] at hem
            have h0 : liftedMass μ (Xv ×ˢ Y) = 0 := by
              rw [hem, Finset.empty_product, (liftedMass_props hb hμ_nn hμ_sum).1]
            linarith
          have hXpart : Xv ∪ Xrem = X ∧ Disjoint Xv Xrem :=
            filter_partition_any X (fun x => projOn I x = v)
          have hXrem_lt : Xrem.card < X.card := by
            have hc := Finset.card_union_of_disjoint hXpart.2
            rw [hXpart.1] at hc
            have hp := hXv_ne.card_pos
            omega
          set W := Fintype.piFinset (cubeSlots (ι := Fin (200 * L)) I)
          set Bgood := W.filter fun w =>
            partDelta n L * ((2 : ℝ) ^ (200 * L * I.card))⁻¹ * liftedMass μ (Xv ×ˢ Y) <
              liftedMass μ (Xv ×ˢ (Y.filter fun y => projOn I y = w))
          have hWcard : (W.card : ℝ) = (2 : ℝ) ^ (200 * L * I.card) := by
            dsimp only [W]
            rw [Fintype.card_piFinset]
            rw [← Finset.prod_sdiff (Finset.subset_univ I)]
            have h1 : ∏ i ∈ I, (cubeSlots (ι := Fin (200 * L)) I i).card =
                (2 ^ (200 * L)) ^ I.card := by
              have hc : ∏ i ∈ I, (cubeSlots (ι := Fin (200 * L)) I i).card =
                  ∏ _i ∈ I, 2 ^ (200 * L) :=
                Finset.prod_congr rfl fun i hi => by
                  simp [cubeSlots, hi, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
              rw [hc, Finset.prod_const]
            have h2 : ∏ i ∈ univ \ I, (cubeSlots (ι := Fin (200 * L)) I i).card = 1 :=
              Finset.prod_eq_one fun i hi => by
                have hni : i ∉ I := (Finset.mem_sdiff.mp hi).2
                simp [cubeSlots, hni]
            rw [h1, h2, one_mul, ← pow_mul]
            push_cast; rfl
          have hIdisj : Disjoint r.fixR I := Finset.disjoint_iff_ne.mpr fun i hi j hj heq => by
            subst heq
            exact (Finset.mem_sdiff.mp (hI_sub hj)).2 hi
          have hcard_union : (r.fixR ∪ I).card = r.fixR.card + I.card :=
            Finset.card_union_of_disjoint hIdisj
          obtain ⟨ih_val, ih_pw, ih_mass⟩ := ih Xrem Y (Finset.Subset.trans (Finset.filter_subset _ _) hXr)
            hYr (by omega)
          set liveRects : List (TaggedRect n (200 * L)) :=
            Bgood.toList.map fun w =>
              { X := Xv
                Y := Y.filter fun y => projOn I y = w
                fixR := r.fixR ∪ I
                α := fun i => if i ∈ I then v i else r.α i
                β := fun i => if i ∈ I then w i else r.β i
                isDense := false }
          refine ⟨?_, ?_, ?_⟩
          · intro c hc
            rcases List.mem_append.mp hc with hlive | hrec
            · obtain ⟨w, hw_mem, rfl⟩ := List.mem_map.mp hlive
              have hwB : w ∈ Bgood := Finset.mem_toList.mp hw_mem
              have hw_gt := (Finset.mem_filter.mp hwB).2
              have hc_mass : ((2 : ℝ) ^ (380 * L * I.card))⁻¹ * liftedMass μ (r.X ×ˢ r.Y) ≤
                  liftedMass μ (Xv ×ˢ (Y.filter fun y => projOn I y = w)) := by
                have hclm20 := tr14_claim20_live_density_arith (n := n) hL hn hIne
                calc ((2 : ℝ) ^ (380 * L * I.card))⁻¹ * liftedMass μ (r.X ×ˢ r.Y)
                    ≤ (((2 : ℝ) ^ (160 * L * I.card))⁻¹ * ((2 : ℝ) ^ (200 * L * I.card))⁻¹ *
                        (partDelta n L) ^ 2) * liftedMass μ (r.X ×ˢ r.Y) :=
                      mul_le_mul_of_nonneg_right hclm20 hr_pos.le
                  _ = (partDelta n L * ((2 : ℝ) ^ (200 * L * I.card))⁻¹) *
                        (((2 : ℝ) ^ (160 * L * I.card))⁻¹ *
                          (partDelta n L * liftedMass μ (r.X ×ˢ r.Y))) := by ring
                  _ ≤ (partDelta n L * ((2 : ℝ) ^ (200 * L * I.card))⁻¹) *
                        (((2 : ℝ) ^ (160 * L * I.card))⁻¹ * liftedMass μ (X ×ˢ Y)) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left hC1.le (by positivity)) (by positivity)
                  _ ≤ (partDelta n L * ((2 : ℝ) ^ (200 * L * I.card))⁻¹) * liftedMass μ (Xv ×ˢ Y) :=
                      mul_le_mul_of_nonneg_left hv_heavy.le (by positivity)
                  _ ≤ liftedMass μ (Xv ×ˢ (Y.filter fun y => projOn I y = w)) := by
                      linarith
              refine ⟨Finset.filter_subset _ X, Finset.filter_subset _ Y,
                lt_of_lt_of_le (mul_pos (by positivity) hr_pos) hc_mass, ?_, ?_, ?_⟩
              · intro x hx i hi
                rcases Finset.mem_union.mp hi with hir | hiI
                · have hni : i ∉ I := fun hc => Finset.disjoint_left.mp hIdisj hir hc
                  simp only [hni, ↓reduceIte]
                  exact hrX x (hXr (Finset.filter_subset _ X hx)) i hir
                · simp only [hiI, ↓reduceIte]
                  have hpx := congrFun (Finset.mem_filter.mp hx).2 i
                  simpa [projOn, hiI] using hpx
              · intro y hy i hi
                rcases Finset.mem_union.mp hi with hir | hiI
                · have hni : i ∉ I := fun hc => Finset.disjoint_left.mp hIdisj hir hc
                  simp only [hni, ↓reduceIte]
                  exact hrY y (hYr (Finset.filter_subset _ Y hy)) i hir
                · simp only [hiI, ↓reduceIte]
                  have hpy := congrFun (Finset.mem_filter.mp hy).2 i
                  simpa [projOn, hiI] using hpy
              · simp only [Bool.false_eq_true, ↓reduceIte, hcard_union, Nat.add_sub_cancel_left]
                exact ⟨Finset.subset_union_left, by omega, hc_mass⟩
            · have hvc := ih_val c hrec
              exact ⟨Finset.Subset.trans hvc.1 (Finset.filter_subset _ X), hvc.2⟩
          · rw [List.map_append, List.pairwise_append]
            refine ⟨?_, ih_pw, fun A hA B hB => ?_⟩
            · rw [List.map_map]
              change List.Pairwise Disjoint
                (Bgood.toList.map fun w => Xv ×ˢ (Y.filter fun y => projOn I y = w))
              refine List.pairwise_map.mpr ((Finset.nodup_toList Bgood).imp fun {w₁ w₂} hne => ?_)
              rw [Finset.disjoint_iff_ne]
              rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
              cases heq
              have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).2
              have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).2
              exact hne (h1.symm.trans h2)
            · obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp hA
              obtain ⟨w, _, rfl⟩ := List.mem_map.mp hc₁
              obtain ⟨c₂, hc₂, rfl⟩ := List.mem_map.mp hB
              have hc₂X : c₂.X ⊆ Xrem := (ih_val c₂ hc₂).1
              rw [Finset.disjoint_iff_ne]
              rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
              cases heq
              exact Finset.disjoint_left.mp hXpart.2 (Finset.mem_product.mp hp₁).1
                (hc₂X (Finset.mem_product.mp hp₂).1)
          · rw [List.map_append, List.sum_append]
            have hlive_sum : (liveRects.map fun c => liftedMass μ (c.X ×ˢ c.Y)).sum =
                ∑ w ∈ Bgood, liftedMass μ (Xv ×ˢ (Y.filter fun y => projOn I y = w)) := by
              dsimp only [liveRects]
              rw [List.map_map]
              change (Bgood.toList.map fun w =>
                liftedMass μ (Xv ×ˢ (Y.filter fun y => projOn I y = w))).sum = _
              exact finset_sum_toList _ _
            rw [hlive_sum]
            have hsplitW : (∑ w ∈ Bgood, liftedMass μ (Xv ×ˢ (Y.filter fun y => projOn I y = w))) +
                (∑ w ∈ W \ Bgood, liftedMass μ (Xv ×ˢ (Y.filter fun y => projOn I y = w))) =
                liftedMass μ (Xv ×ˢ Y) := by
              rw [Finset.sum_sdiff_eq_sub (Finset.filter_subset _ W), add_sub_cancel,
                liftedMass_sum_projOn_Y hb hμ_nn hμ_sum I Xv Y]
            have hbad_le : (∑ w ∈ W \ Bgood, liftedMass μ (Xv ×ˢ (Y.filter fun y => projOn I y = w))) ≤
                partDelta n L * liftedMass μ (Xv ×ˢ Y) := by
              calc ∑ w ∈ W \ Bgood, liftedMass μ (Xv ×ˢ (Y.filter fun y => projOn I y = w))
                  ≤ ∑ _w ∈ W \ Bgood,
                      partDelta n L * ((2 : ℝ) ^ (200 * L * I.card))⁻¹ * liftedMass μ (Xv ×ˢ Y) := by
                    refine Finset.sum_le_sum fun w hw => ?_
                    have hnot := (Finset.mem_sdiff.mp hw).2
                    have hwW := (Finset.mem_sdiff.mp hw).1
                    by_contra hgt
                    exact hnot (Finset.mem_filter.mpr ⟨hwW, lt_of_not_ge hgt⟩)
                _ ≤ (W.card : ℝ) *
                      (partDelta n L * ((2 : ℝ) ^ (200 * L * I.card))⁻¹ * liftedMass μ (Xv ×ˢ Y)) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                    exact mul_le_mul_of_nonneg_right
                      (by exact_mod_cast Finset.card_le_card sdiff_subset) (by positivity)
                _ = partDelta n L * liftedMass μ (Xv ×ˢ Y) := by
                    rw [hWcard]
                    have hne : (2 : ℝ) ^ (200 * L * I.card) ≠ 0 := by positivity
                    field_simp [hne]
            have hXY_split : liftedMass μ (X ×ˢ Y) =
                liftedMass μ (Xv ×ˢ Y) + liftedMass μ (Xrem ×ˢ Y) := by
              conv_lhs => rw [← hXpart.1, Finset.union_product]
              refine (liftedMass_props hb hμ_nn hμ_sum).2.2.2.1 ?_
              rw [Finset.disjoint_iff_ne]
              rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
              cases heq
              exact Finset.disjoint_left.mp hXpart.2 (Finset.mem_product.mp hp₁).1
                (Finset.mem_product.mp hp₂).1
            have hd1 : (1 - partDelta n L) * liftedMass μ (X ×ˢ Y) =
                (1 - partDelta n L) * liftedMass μ (Xv ×ˢ Y) +
                (1 - partDelta n L) * liftedMass μ (Xrem ×ˢ Y) := by
              rw [hXY_split]; ring
            have hd2 : (1 - partDelta n L) * liftedMass μ (Xv ×ˢ Y) =
                liftedMass μ (Xv ×ˢ Y) - partDelta n L * liftedMass μ (Xv ×ˢ Y) := by ring
            linarith
        · rw [dite_neg_any _ hXD]
          by_cases hYD : ¬ IsCondYDense μ (univ \ r.fixR) (160 * L) X Y
          · rw [dite_pos_any _ hYD]
            have hex : ∃ I, I ⊆ univ \ r.fixR ∧ ∃ w : IPInput n (200 * L),
              ((2 : ℝ) ^ (160 * L * I.card))⁻¹ * liftedMass μ (X ×ˢ Y) <
                liftedMass μ (X ×ˢ (Y.filter fun y => projOn I y = w)) := by
              dsimp only [IsCondYDense] at hYD
              push Not at hYD
              obtain ⟨I, hI, w, hw⟩ := hYD
              exact ⟨I, hI, w, hw⟩
            set I := Classical.choose hex
            have hI_sub : I ⊆ univ \ r.fixR := (Classical.choose_spec hex).1
            set w := Classical.choose (Classical.choose_spec hex).2
            have hw_heavy : ((2 : ℝ) ^ (160 * L * I.card))⁻¹ * liftedMass μ (X ×ˢ Y) <
                liftedMass μ (X ×ˢ (Y.filter fun y => projOn I y = w)) :=
              Classical.choose_spec (Classical.choose_spec hex).2
            set Yw := Y.filter fun y => projOn I y = w
            set Yrem := Y.filter fun y => projOn I y ≠ w
            have hIne : 1 ≤ I.card := by
              by_contra h0
              have hI0 : I = ∅ := Finset.card_eq_zero.mp (by omega)
              rw [hI0] at hw_heavy
              simp only [Finset.card_empty, Nat.mul_zero, pow_zero, inv_one, one_mul] at hw_heavy
              have hle : liftedMass μ (X ×ˢ Yw) ≤ liftedMass μ (X ×ˢ Y) :=
                (liftedMass_props hb hμ_nn hμ_sum).2.2.1
                  (Finset.product_subset_product (Finset.Subset.refl X) (Finset.filter_subset _ Y))
              linarith
            have hYw_pos : 0 < liftedMass μ (X ×ˢ Yw) :=
              lt_trans (mul_pos (by positivity) (lt_trans (mul_pos hδ_pos hr_pos) hC1)) hw_heavy
            have hYw_ne : Yw.Nonempty := by
              by_contra hem
              rw [Finset.not_nonempty_iff_eq_empty] at hem
              have h0 : liftedMass μ (X ×ˢ Yw) = 0 := by
                rw [hem, Finset.product_empty, (liftedMass_props hb hμ_nn hμ_sum).1]
              linarith
            have hYpart : Yw ∪ Yrem = Y ∧ Disjoint Yw Yrem :=
              filter_partition_any Y (fun y => projOn I y = w)
            have hYrem_lt : Yrem.card < Y.card := by
              have hc := Finset.card_union_of_disjoint hYpart.2
              rw [hYpart.1] at hc
              have hp := hYw_ne.card_pos
              omega
            set W := Fintype.piFinset (cubeSlots (ι := Fin (200 * L)) I)
            set Agood := W.filter fun v =>
              partDelta n L * ((2 : ℝ) ^ (200 * L * I.card))⁻¹ * liftedMass μ (X ×ˢ Yw) <
                liftedMass μ ((X.filter fun x => projOn I x = v) ×ˢ Yw)
            have hWcard : (W.card : ℝ) = (2 : ℝ) ^ (200 * L * I.card) := by
              dsimp only [W]
              rw [Fintype.card_piFinset]
              rw [← Finset.prod_sdiff (Finset.subset_univ I)]
              have h1 : ∏ i ∈ I, (cubeSlots (ι := Fin (200 * L)) I i).card =
                  (2 ^ (200 * L)) ^ I.card := by
                have hc : ∏ i ∈ I, (cubeSlots (ι := Fin (200 * L)) I i).card =
                    ∏ _i ∈ I, 2 ^ (200 * L) :=
                  Finset.prod_congr rfl fun i hi => by
                    simp [cubeSlots, hi, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
                rw [hc, Finset.prod_const]
              have h2 : ∏ i ∈ univ \ I, (cubeSlots (ι := Fin (200 * L)) I i).card = 1 :=
                Finset.prod_eq_one fun i hi => by
                  have hni : i ∉ I := (Finset.mem_sdiff.mp hi).2
                  simp [cubeSlots, hni]
              rw [h1, h2, one_mul, ← pow_mul]
              push_cast; rfl
            have hIdisj : Disjoint r.fixR I := Finset.disjoint_iff_ne.mpr fun i hi j hj heq => by
              subst heq
              exact (Finset.mem_sdiff.mp (hI_sub hj)).2 hi
            have hcard_union : (r.fixR ∪ I).card = r.fixR.card + I.card :=
              Finset.card_union_of_disjoint hIdisj
            obtain ⟨ih_val, ih_pw, ih_mass⟩ := ih X Yrem hXr
              (Finset.Subset.trans (Finset.filter_subset _ _) hYr) (by omega)
            set liveRects : List (TaggedRect n (200 * L)) :=
              Agood.toList.map fun v =>
                { X := X.filter fun x => projOn I x = v
                  Y := Yw
                  fixR := r.fixR ∪ I
                  α := fun i => if i ∈ I then v i else r.α i
                  β := fun i => if i ∈ I then w i else r.β i
                  isDense := false }
            refine ⟨?_, ?_, ?_⟩
            · intro c hc
              rcases List.mem_append.mp hc with hlive | hrec
              · obtain ⟨v, hv_mem, rfl⟩ := List.mem_map.mp hlive
                have hvA : v ∈ Agood := Finset.mem_toList.mp hv_mem
                have hv_gt := (Finset.mem_filter.mp hvA).2
                have hc_mass : ((2 : ℝ) ^ (380 * L * I.card))⁻¹ * liftedMass μ (r.X ×ˢ r.Y) ≤
                    liftedMass μ ((X.filter fun x => projOn I x = v) ×ˢ Yw) := by
                  have hclm20 := tr14_claim20_live_density_arith (n := n) hL hn hIne
                  calc ((2 : ℝ) ^ (380 * L * I.card))⁻¹ * liftedMass μ (r.X ×ˢ r.Y)
                      ≤ (((2 : ℝ) ^ (160 * L * I.card))⁻¹ * ((2 : ℝ) ^ (200 * L * I.card))⁻¹ *
                          (partDelta n L) ^ 2) * liftedMass μ (r.X ×ˢ r.Y) :=
                        mul_le_mul_of_nonneg_right hclm20 hr_pos.le
                    _ = (partDelta n L * ((2 : ℝ) ^ (200 * L * I.card))⁻¹) *
                          (((2 : ℝ) ^ (160 * L * I.card))⁻¹ *
                            (partDelta n L * liftedMass μ (r.X ×ˢ r.Y))) := by ring
                    _ ≤ (partDelta n L * ((2 : ℝ) ^ (200 * L * I.card))⁻¹) *
                          (((2 : ℝ) ^ (160 * L * I.card))⁻¹ * liftedMass μ (X ×ˢ Y)) :=
                        mul_le_mul_of_nonneg_left
                          (mul_le_mul_of_nonneg_left hC1.le (by positivity)) (by positivity)
                    _ ≤ (partDelta n L * ((2 : ℝ) ^ (200 * L * I.card))⁻¹) * liftedMass μ (X ×ˢ Yw) :=
                        mul_le_mul_of_nonneg_left hw_heavy.le (by positivity)
                    _ ≤ liftedMass μ ((X.filter fun x => projOn I x = v) ×ˢ Yw) := by
                        linarith
                refine ⟨Finset.filter_subset _ X, Finset.filter_subset _ Y,
                  lt_of_lt_of_le (mul_pos (by positivity) hr_pos) hc_mass, ?_, ?_, ?_⟩
                · intro x hx i hi
                  rcases Finset.mem_union.mp hi with hir | hiI
                  · have hni : i ∉ I := fun hc => Finset.disjoint_left.mp hIdisj hir hc
                    simp only [hni, ↓reduceIte]
                    exact hrX x (hXr (Finset.filter_subset _ X hx)) i hir
                  · simp only [hiI, ↓reduceIte]
                    have hpx := congrFun (Finset.mem_filter.mp hx).2 i
                    simpa [projOn, hiI] using hpx
                · intro y hy i hi
                  rcases Finset.mem_union.mp hi with hir | hiI
                  · have hni : i ∉ I := fun hc => Finset.disjoint_left.mp hIdisj hir hc
                    simp only [hni, ↓reduceIte]
                    exact hrY y (hYr (Finset.filter_subset _ Y hy)) i hir
                  · simp only [hiI, ↓reduceIte]
                    have hpy := congrFun (Finset.mem_filter.mp hy).2 i
                    simpa [projOn, hiI] using hpy
                · simp only [Bool.false_eq_true, ↓reduceIte, hcard_union, Nat.add_sub_cancel_left]
                  exact ⟨Finset.subset_union_left, by omega, hc_mass⟩
              · have hvc := ih_val c hrec
                exact ⟨hvc.1, Finset.Subset.trans hvc.2.1 (Finset.filter_subset _ Y), hvc.2.2⟩
            · rw [List.map_append, List.pairwise_append]
              refine ⟨?_, ih_pw, fun A hA B hB => ?_⟩
              · rw [List.map_map]
                change List.Pairwise Disjoint
                  (Agood.toList.map fun v => (X.filter fun x => projOn I x = v) ×ˢ Yw)
                refine List.pairwise_map.mpr ((Finset.nodup_toList Agood).imp fun {v₁ v₂} hne => ?_)
                rw [Finset.disjoint_iff_ne]
                rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
                cases heq
                have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
                have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2
                exact hne (h1.symm.trans h2)
              · obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp hA
                obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc₁
                obtain ⟨c₂, hc₂, rfl⟩ := List.mem_map.mp hB
                have hc₂Y : c₂.Y ⊆ Yrem := (ih_val c₂ hc₂).2.1
                rw [Finset.disjoint_iff_ne]
                rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
                cases heq
                exact Finset.disjoint_left.mp hYpart.2 (Finset.mem_product.mp hp₁).2
                  (hc₂Y (Finset.mem_product.mp hp₂).2)
            · rw [List.map_append, List.sum_append]
              have hlive_sum : (liveRects.map fun c => liftedMass μ (c.X ×ˢ c.Y)).sum =
                  ∑ v ∈ Agood, liftedMass μ ((X.filter fun x => projOn I x = v) ×ˢ Yw) := by
                dsimp only [liveRects]
                rw [List.map_map]
                change (Agood.toList.map fun v =>
                  liftedMass μ ((X.filter fun x => projOn I x = v) ×ˢ Yw)).sum = _
                exact finset_sum_toList _ _
              rw [hlive_sum]
              have hsplitW : (∑ v ∈ Agood, liftedMass μ ((X.filter fun x => projOn I x = v) ×ˢ Yw)) +
                  (∑ v ∈ W \ Agood, liftedMass μ ((X.filter fun x => projOn I x = v) ×ˢ Yw)) =
                  liftedMass μ (X ×ˢ Yw) := by
                rw [Finset.sum_sdiff_eq_sub (Finset.filter_subset _ W), add_sub_cancel,
                  liftedMass_sum_projOn_X hb hμ_nn hμ_sum I X Yw]
              have hbad_le : (∑ v ∈ W \ Agood, liftedMass μ ((X.filter fun x => projOn I x = v) ×ˢ Yw)) ≤
                  partDelta n L * liftedMass μ (X ×ˢ Yw) := by
                calc ∑ v ∈ W \ Agood, liftedMass μ ((X.filter fun x => projOn I x = v) ×ˢ Yw)
                    ≤ ∑ _v ∈ W \ Agood,
                        partDelta n L * ((2 : ℝ) ^ (200 * L * I.card))⁻¹ * liftedMass μ (X ×ˢ Yw) := by
                      refine Finset.sum_le_sum fun v hv => ?_
                      have hnot := (Finset.mem_sdiff.mp hv).2
                      have hvW := (Finset.mem_sdiff.mp hv).1
                      by_contra hgt
                      exact hnot (Finset.mem_filter.mpr ⟨hvW, lt_of_not_ge hgt⟩)
                  _ ≤ (W.card : ℝ) *
                        (partDelta n L * ((2 : ℝ) ^ (200 * L * I.card))⁻¹ * liftedMass μ (X ×ˢ Yw)) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                      exact mul_le_mul_of_nonneg_right
                        (by exact_mod_cast Finset.card_le_card sdiff_subset) (by positivity)
                  _ = partDelta n L * liftedMass μ (X ×ˢ Yw) := by
                      rw [hWcard]
                      have hne : (2 : ℝ) ^ (200 * L * I.card) ≠ 0 := by positivity
                      field_simp [hne]
              have hXY_split : liftedMass μ (X ×ˢ Y) =
                  liftedMass μ (X ×ˢ Yw) + liftedMass μ (X ×ˢ Yrem) := by
                conv_lhs => rw [← hYpart.1, Finset.product_union]
                refine (liftedMass_props hb hμ_nn hμ_sum).2.2.2.1 ?_
                rw [Finset.disjoint_iff_ne]
                rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
                cases heq
                exact Finset.disjoint_left.mp hYpart.2 (Finset.mem_product.mp hp₁).2
                  (Finset.mem_product.mp hp₂).2
              have hd1 : (1 - partDelta n L) * liftedMass μ (X ×ˢ Y) =
                  (1 - partDelta n L) * liftedMass μ (X ×ˢ Yw) +
                  (1 - partDelta n L) * liftedMass μ (X ×ˢ Yrem) := by
                rw [hXY_split]; ring
              have hd2 : (1 - partDelta n L) * liftedMass μ (X ×ˢ Yw) =
                  liftedMass μ (X ×ˢ Yw) - partDelta n L * liftedMass μ (X ×ˢ Yw) := by ring
              linarith
          · rw [dite_neg_any _ hYD]
            push Not at hXD hYD
            refine ⟨fun c hc => ?_, List.pairwise_singleton _ _, ?_⟩
            · rcases List.mem_singleton.mp hc with rfl
              refine ⟨Finset.Subset.refl X, Finset.Subset.refl Y,
                lt_trans (mul_pos hδ_pos hr_pos) hC1,
                fun x hx i hi => hrX x (hXr hx) i hi,
                fun y hy i hi => hrY y (hYr hy) i hi, ?_⟩
              dsimp only
              exact ⟨rfl, hXD, hYD⟩
            · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              have hnn : 0 ≤ liftedMass μ (X ×ˢ Y) := ((liftedMass_props hb hμ_nn hμ_sum).2.1 _).1
              nlinarith

/-- One round of the Figure 2 `Packing Algorithm` across a pool of tagged subrectangles. -/
noncomputable def roundStep {n L : Nat} (μ : Assignment n → ℝ)
    (r : TaggedRect n (200 * L)) : List (TaggedRect n (200 * L)) :=
  if r.isDense then [r]
  else partitionLoop μ r (r.X.card + r.Y.card + 1) r.X r.Y

/-- Execute `rounds` rounds of the Figure 2 `Packing Algorithm` starting from `L = X_L × Y_L`. -/
noncomputable def runPackingRounds {n L : Nat} (μ : Assignment n → ℝ)
    (X_L Y_L : Finset (IPInput n (200 * L))) :
    Nat → List (TaggedRect n (200 * L))
  | 0 => [{ X := X_L, Y := Y_L, fixR := ∅, α := fun _ _ => false,
            β := fun _ _ => false, isDense := false }]
  | k + 1 => (runPackingRounds μ X_L Y_L k).flatMap (roundStep μ)

/-- Pool invariant maintained after `k` rounds of `runPackingRounds`. -/
def PoolRectValid {n L d : Nat} (μ : Assignment n → ℝ)
    (X_L Y_L : Finset (IPInput n (200 * L))) (k : Nat)
    (r : TaggedRect n (200 * L)) : Prop :=
  r.X ⊆ X_L ∧ r.Y ⊆ Y_L ∧
  0 < liftedMass μ (r.X ×ˢ r.Y) ∧
  r.fixR.card ≤ d ∧
  (∀ x ∈ r.X, ∀ i ∈ r.fixR, x i = r.α i) ∧
  (∀ y ∈ r.Y, ∀ i ∈ r.fixR, y i = r.β i) ∧
  (if r.isDense then
      IsCondXDense μ (univ \ r.fixR) (160 * L) r.X r.Y ∧
      IsCondYDense μ (univ \ r.fixR) (160 * L) r.X r.Y
   else
      k ≤ r.fixR.card ∧
      ((2 : ℝ) ^ (380 * L * r.fixR.card))⁻¹ * liftedMass μ (X_L ×ˢ Y_L) ≤
        liftedMass μ (r.X ×ˢ r.Y))

/-- Bernoulli lower bound `1 - m * t ≤ (1 - t) ^ m` for `0 ≤ t ≤ 1`. -/
theorem one_sub_mul_le_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ m : Nat, 1 - (m : ℝ) * t ≤ (1 - t) ^ m
  | 0 => by simp
  | m + 1 => by
      have ih := one_sub_mul_le_pow ht0 ht1 m
      rw [pow_succ]
      have h1 : (1 - (m : ℝ) * t) * (1 - t) ≤ (1 - t) ^ m * (1 - t) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have hmt : 0 ≤ (m : ℝ) * t ^ 2 := by positivity
      push_cast
      linarith

/-- **`TR14-147` Lemma 18 (`tr14_lemma18_core_packing`):**
For `4 ≤ L`, `16 * (n + 2) ≤ 2 ^ L`, any lifted distribution `μ` with
`D(X_L × Y_L) ≥ 2^{-10 L d}` (`= 2^{-d b / 20}`), running `n + 1` rounds of Figure 2 produces a
pairwise-disjoint packing `C₀` of subrectangles of `X_L × Y_L` covering at least
`(1 - epsPack L) · D(X_L × Y_L)` such that every `r ∈ C₀` has `|r.fixR| ≤ d`, `0 < D(r)`, and
`(160 · L, D)`-dense (`0.8 · b, D`-dense) free marginals. -/
theorem tr14_lemma18_core_packing {n L d : Nat} (hL : 4 ≤ L) (hn : 16 * (n + 2) ≤ 2 ^ L)
    {μ : Assignment n → ℝ} (hμ_nn : ∀ z, 0 ≤ μ z) (hμ_sum : ∑ z : Assignment n, μ z = 1)
    (X_L Y_L : Finset (IPInput n (200 * L)))
    (hDL : ((2 : ℝ) ^ (10 * L * d))⁻¹ ≤ liftedMass μ (X_L ×ˢ Y_L)) :
    let C₀ := runPackingRounds μ X_L Y_L (n + 1)
    (∀ r ∈ C₀,
      r.X ⊆ X_L ∧ r.Y ⊆ Y_L ∧
      0 < liftedMass μ (r.X ×ˢ r.Y) ∧
      r.fixR.card ≤ d ∧
      (∀ x ∈ r.X, ∀ i ∈ r.fixR, x i = r.α i) ∧
      (∀ y ∈ r.Y, ∀ i ∈ r.fixR, y i = r.β i) ∧
      IsCondXDense μ (univ \ r.fixR) (160 * L) r.X r.Y ∧
      IsCondYDense μ (univ \ r.fixR) (160 * L) r.X r.Y) ∧
    (C₀.map fun r => r.X ×ˢ r.Y).Pairwise Disjoint ∧
    (1 - epsPack L) * liftedMass μ (X_L ×ˢ Y_L) ≤
      (C₀.map fun r => liftedMass μ (r.X ×ˢ r.Y)).sum := by
  have hDL_pos : 0 < liftedMass μ (X_L ×ˢ Y_L) := lt_of_lt_of_le (by positivity) hDL
  have h2δ_nn : 0 ≤ 2 * partDelta n L := by
    dsimp only [partDelta]
    have hp := (epsUnif_epsPack_bounds hL).2.1
    positivity
  have h2δ_le1 : 2 * partDelta n L ≤ 1 := by
    dsimp only [partDelta]
    have hp0 := (epsUnif_epsPack_bounds hL).2.1
    have hp := (epsUnif_epsPack_bounds hL).2.2.2
    have hden : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    calc 2 * (epsPack L / (2 * ((n : ℝ) + 1)))
        = epsPack L / ((n : ℝ) + 1) := by field_simp
      _ ≤ epsPack L := div_le_self hp0.le hden
      _ ≤ 1 := by linarith
  have hround_inv : ∀ k : Nat,
      let P := runPackingRounds μ X_L Y_L k
      (∀ r ∈ P, PoolRectValid (d := d) μ X_L Y_L k r) ∧
      (P.map fun r => r.X ×ˢ r.Y).Pairwise Disjoint ∧
      (1 - 2 * partDelta n L) ^ k * liftedMass μ (X_L ×ˢ Y_L) ≤
        (P.map fun r => liftedMass μ (r.X ×ˢ r.Y)).sum := by
    intro k
    induction k with
    | zero =>
        refine ⟨fun r hr => ?_, List.pairwise_singleton _ _, ?_⟩
        · rcases List.mem_singleton.mp hr with rfl
          refine ⟨Finset.Subset.refl X_L, Finset.Subset.refl Y_L, hDL_pos, Nat.zero_le d,
            fun _ _ _ h => False.elim (Finset.notMem_empty _ h),
            fun _ _ _ h => False.elim (Finset.notMem_empty _ h), ?_⟩
          simp
        · simp [runPackingRounds]
    | succ k ih =>
        obtain ⟨ih_val, ih_pw, ih_mass⟩ := ih
        set P := runPackingRounds μ X_L Y_L k
        have hstep : ∀ r ∈ P,
            (∀ c ∈ roundStep μ r, PoolRectValid (d := d) μ X_L Y_L (k + 1) c ∧
              c.X ×ˢ c.Y ⊆ r.X ×ˢ r.Y) ∧
            ((roundStep μ r).map fun c => c.X ×ˢ c.Y).Pairwise Disjoint ∧
            (1 - 2 * partDelta n L) * liftedMass μ (r.X ×ˢ r.Y) ≤
              ((roundStep μ r).map fun c => liftedMass μ (c.X ×ˢ c.Y)).sum := by
          intro r hr
          obtain ⟨hrXL, hrYL, hr_pos, hr_d, hrX, hrY, hr_tag⟩ := ih_val r hr
          dsimp only [roundStep]
          by_cases hd : r.isDense = true
          · simp only [hd, ↓reduceIte] at hr_tag ⊢
            refine ⟨fun c hc => ?_, List.pairwise_singleton _ _, ?_⟩
            · rcases List.mem_singleton.mp hc with rfl
              refine ⟨⟨hrXL, hrYL, hr_pos, hr_d, hrX, hrY, ?_⟩, Finset.Subset.refl _⟩
              simp [hd, hr_tag.1, hr_tag.2]
            · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              nlinarith
          · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hr_tag ⊢
            obtain ⟨hk_le, hr_live⟩ := hr_tag
            obtain ⟨hp_val, hp_pw, hp_mass⟩ :=
              partitionLoop_spec hL hn hμ_nn hμ_sum r hr_pos hrX hrY
                (r.X.card + r.Y.card + 1) r.X r.Y
                (Finset.Subset.refl r.X) (Finset.Subset.refl r.Y) (by omega)
            refine ⟨fun c hc => ?_, hp_pw, by linarith⟩
            obtain ⟨hcX, hcY, hc_pos, hcXfix, hcYfix, hctag⟩ := hp_val c hc
            refine ⟨⟨Finset.Subset.trans hcX hrXL, Finset.Subset.trans hcY hrYL,
              hc_pos, ?_, hcXfix, hcYfix, ?_⟩, Finset.product_subset_product hcX hcY⟩
            · by_cases hcd : c.isDense = true
              · simp only [hcd, ↓reduceIte] at hctag
                rw [hctag.1]; exact hr_d
              · simp only [hcd, Bool.false_eq_true, ↓reduceIte] at hctag
                obtain ⟨hsub_fix, _, hcmass⟩ := hctag
                have htotal_live : ((2 : ℝ) ^ (380 * L * c.fixR.card))⁻¹ *
                    liftedMass μ (X_L ×ˢ Y_L) ≤ liftedMass μ (c.X ×ˢ c.Y) := by
                  have hsplit_add : (c.fixR.card - r.fixR.card) + r.fixR.card = c.fixR.card :=
                    Nat.sub_add_cancel (Finset.card_le_card hsub_fix)
                  calc ((2 : ℝ) ^ (380 * L * c.fixR.card))⁻¹ * liftedMass μ (X_L ×ˢ Y_L)
                      = ((2 : ℝ) ^ (380 * L * (c.fixR.card - r.fixR.card)))⁻¹ *
                          (((2 : ℝ) ^ (380 * L * r.fixR.card))⁻¹ *
                            liftedMass μ (X_L ×ˢ Y_L)) := by
                        conv_lhs => rw [← hsplit_add]
                        rw [Nat.mul_add, pow_add, mul_inv, mul_assoc]
                    _ ≤ ((2 : ℝ) ^ (380 * L * (c.fixR.card - r.fixR.card)))⁻¹ *
                          liftedMass μ (r.X ×ˢ r.Y) :=
                        mul_le_mul_of_nonneg_left hr_live (by positivity)
                    _ ≤ liftedMass μ (c.X ×ˢ c.Y) := hcmass
                exact fixR_card_le_of_live_mass hL hμ_nn hμ_sum hcXfix hcYfix hDL htotal_live
            · by_cases hcd : c.isDense = true
              · simp only [hcd, ↓reduceIte] at hctag ⊢
                exact hctag.2
              · simp only [hcd, Bool.false_eq_true, ↓reduceIte] at hctag ⊢
                obtain ⟨hsub_fix, hinc, hcmass⟩ := hctag
                refine ⟨by omega, ?_⟩
                have hsplit_add : (c.fixR.card - r.fixR.card) + r.fixR.card = c.fixR.card :=
                  Nat.sub_add_cancel (Finset.card_le_card hsub_fix)
                calc ((2 : ℝ) ^ (380 * L * c.fixR.card))⁻¹ * liftedMass μ (X_L ×ˢ Y_L)
                    = ((2 : ℝ) ^ (380 * L * (c.fixR.card - r.fixR.card)))⁻¹ *
                        (((2 : ℝ) ^ (380 * L * r.fixR.card))⁻¹ *
                          liftedMass μ (X_L ×ˢ Y_L)) := by
                      conv_lhs => rw [← hsplit_add]
                      rw [Nat.mul_add, pow_add, mul_inv, mul_assoc]
                  _ ≤ ((2 : ℝ) ^ (380 * L * (c.fixR.card - r.fixR.card)))⁻¹ *
                        liftedMass μ (r.X ×ˢ r.Y) :=
                      mul_le_mul_of_nonneg_left hr_live (by positivity)
                  _ ≤ liftedMass μ (c.X ×ˢ c.Y) := hcmass
        -- Lift `hstep` across `P.flatMap (roundStep μ)` by induction on `L_list : List TaggedRect`:
        have hflat : ∀ (Qs : List (TaggedRect n (200 * L))),
            (∀ r ∈ Qs, r ∈ P) →
            (Qs.map fun r => r.X ×ˢ r.Y).Pairwise Disjoint →
            (∀ c ∈ Qs.flatMap (roundStep μ), PoolRectValid (d := d) μ X_L Y_L (k + 1) c) ∧
            ((Qs.flatMap (roundStep μ)).map fun c => c.X ×ˢ c.Y).Pairwise Disjoint ∧
            (1 - 2 * partDelta n L) * (Qs.map fun r => liftedMass μ (r.X ×ˢ r.Y)).sum ≤
              ((Qs.flatMap (roundStep μ)).map fun c => liftedMass μ (c.X ×ˢ c.Y)).sum := by
          intro Qs
          induction Qs with
          | nil => simp
          | cons r rs ihr =>
              intro hmemP hpwQ
              obtain ⟨hd_head, hpw_tail⟩ := List.pairwise_cons.mp hpwQ
              have hr_st := hstep r (hmemP r List.mem_cons_self)
              have ihr' := ihr (fun q hq => hmemP q (List.mem_cons_of_mem r hq)) hpw_tail
              simp only [List.flatMap_cons, List.map_cons, List.sum_cons, mul_add]
              refine ⟨fun c hc => ?_, ?_, ?_⟩
              · rcases List.mem_append.mp hc with h1 | h2
                · exact (hr_st.1 c h1).1
                · exact ihr'.1 c h2
              · rw [List.map_append, List.pairwise_append]
                refine ⟨hr_st.2.1, ihr'.2.1, fun A hA B hB => ?_⟩
                obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp hA
                obtain ⟨c₂, hc₂, rfl⟩ := List.mem_map.mp hB
                obtain ⟨q, hq_rs, hcq⟩ := List.mem_flatMap.mp hc₂
                have hdisj_rq : Disjoint (r.X ×ˢ r.Y) (q.X ×ˢ q.Y) :=
                  hd_head (q.X ×ˢ q.Y) (List.mem_map.mpr ⟨q, hq_rs, rfl⟩)
                exact hdisj_rq.mono (hr_st.1 c₁ hc₁).2
                  ((hstep q (hmemP q (List.mem_cons_of_mem r hq_rs))).1 c₂ hcq).2
              · rw [List.map_append, List.sum_append]
                linarith [hr_st.2.2, ihr'.2.2]
        obtain ⟨hf1, hf2, hf3⟩ := hflat P (fun _ h => h) ih_pw
        refine ⟨hf1, hf2, ?_⟩
        calc (1 - 2 * partDelta n L) ^ (k + 1) * liftedMass μ (X_L ×ˢ Y_L)
            = (1 - 2 * partDelta n L) *
                ((1 - 2 * partDelta n L) ^ k * liftedMass μ (X_L ×ˢ Y_L)) := by
              rw [pow_succ]; ring
          _ ≤ (1 - 2 * partDelta n L) * (P.map fun r => liftedMass μ (r.X ×ˢ r.Y)).sum :=
              mul_le_mul_of_nonneg_left ih_mass (by linarith)
          _ ≤ ((P.flatMap (roundStep μ)).map fun c => liftedMass μ (c.X ×ˢ c.Y)).sum := hf3
  obtain ⟨hval, hpw, hmass⟩ := hround_inv (n + 1)
  refine ⟨fun r hr => ?_, hpw, ?_⟩
  · obtain ⟨hrX, hrY, hr_pos, hr_d, hfixX, hfixY, htag⟩ := hval r hr
    have hd : r.isDense = true := by
      by_contra hnd
      simp only [hnd, Bool.false_eq_true, ↓reduceIte] at htag
      have hcard_le : r.fixR.card ≤ n := by
        have h := Finset.card_le_univ r.fixR
        simpa [Fintype.card_fin] using h
      omega
    simp only [hd, ↓reduceIte] at htag
    exact ⟨hrX, hrY, hr_pos, hr_d, hfixX, hfixY, htag.1, htag.2⟩
  · have hbern := one_sub_mul_le_pow h2δ_nn h2δ_le1 (n + 1)
    have hprod_eq : (((n + 1 : Nat) : ℝ)) * (2 * partDelta n L) = epsPack L := by
      dsimp only [partDelta]
      push_cast
      have hne : (n : ℝ) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      field_simp [hne]
    rw [hprod_eq] at hbern
    exact le_trans (mul_le_mul_of_nonneg_right hbern hDL_pos.le) hmass

/-! ## Section 4: Greedy Marginal Pruning, `Claim 21`, `Lemma 19`, & `Theorem 16` -/

/-- Elementary Bernoulli inequality `1 + (m : ℝ) * t ≤ (1 + t) ^ m` for `0 ≤ t`. -/
theorem one_add_nat_mul_le_pow {t : ℝ} (ht : 0 ≤ t) :
    ∀ m : Nat, 1 + (m : ℝ) * t ≤ (1 + t) ^ m
  | 0 => by simp
  | m + 1 => by
      have ih := one_add_nat_mul_le_pow ht m
      rw [pow_succ]
      have h1 := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + t)
      have hmt : 0 ≤ (m : ℝ) * t ^ 2 := by positivity
      push_cast
      nlinarith

/-- Rational exponential-decay bound `(1 - K⁻¹) ^ (2 * K) ≤ 1 / 2` for every `2 ≤ K`
(avoiding transcendental `Real.exp`/`Real.log`). -/
theorem one_sub_inv_pow_two_mul_le_half {K : Nat} (hK : 2 ≤ K) :
    (1 - ((K : ℝ))⁻¹) ^ (2 * K) ≤ 1 / 2 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  set t : ℝ := ((K : ℝ))⁻¹
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 2 := by
    dsimp only [t]
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hK)
  have hprod_le1 : ((1 - t) * (1 + t)) ^ (2 * K) ≤ 1 := by
    have h1 : (1 - t) * (1 + t) ≤ 1 := by nlinarith [sq_nonneg t]
    have h0 : 0 ≤ (1 - t) * (1 + t) := by nlinarith
    exact pow_le_one₀ h0 h1
  rw [mul_pow] at hprod_le1
  have h3 : 3 ≤ (1 + t) ^ (2 * K) := by
    have hb := one_add_nat_mul_le_pow ht0 (2 * K)
    have h2Kt : ((2 * K : Nat) : ℝ) * t = 2 := by
      dsimp only [t]
      push_cast
      have hne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
      field_simp [hne]
    linarith
  have hpow_nn : 0 ≤ (1 - t) ^ (2 * K) := pow_nonneg (by linarith) _
  have h3mul : (1 - t) ^ (2 * K) * 3 ≤ (1 - t) ^ (2 * K) * (1 + t) ^ (2 * K) :=
    mul_le_mul_of_nonneg_left h3 hpow_nn
  linarith

section
open Classical

/-- Greedy forbidden-pattern pruning loop (`TR14-147` §2.4.2): iteratively removes any nonempty
block pattern `(S, v)` with `S ⊆ J` whose uniform fiber in `cur` exceeds `|cur| / 2^{120 L |S|}`,
recording the list of removed conditions `(S, v)`. -/
noncomputable def pruneLoop {n L : Nat} (J : Finset (Fin n)) :
    Nat → Finset (IPInput n (200 * L)) →
      Finset (IPInput n (200 * L)) × List (Finset (Fin n) × IPInput n (200 * L))
  | 0, cur => (cur, [])
  | fuel + 1, cur =>
      if hD : DenseOn J (120 * L) 1 cur then
        (cur, [])
      else
        have hex : ∃ S, S ⊆ J ∧ ∃ x₀ ∈ cur,
            1 * cur.card < fibc S cur x₀ * 2 ^ (120 * L * S.card) := by
          dsimp only [DenseOn] at hD
          push Not at hD
          obtain ⟨S, hSJ, x₀, hx₀, hgt⟩ := hD
          exact ⟨S, hSJ, x₀, hx₀, hgt⟩
        let S := Classical.choose hex
        let x₀ := Classical.choose (Classical.choose_spec hex).2
        let v := projOn S x₀
        let next := cur.filter fun x => projOn S x ≠ v
        let res := pruneLoop J fuel next
        (res.1, (S, v) :: res.2)

end

/-- Structural properties and shrinkage tracking of `pruneLoop`. -/
theorem pruneLoop_trace {n L : Nat} (J : Finset (Fin n)) :
    ∀ (fuel : Nat) (cur : Finset (IPInput n (200 * L))),
      cur.card < fuel →
      let res := pruneLoop (L := L) J fuel cur
      res.1 ⊆ cur ∧
      DenseOn J (120 * L) 1 res.1 ∧
      (∀ p ∈ res.2, p.1 ⊆ J ∧ 1 ≤ p.1.card) ∧
      (∀ x ∈ cur \ res.1, ∃ p ∈ res.2, projOn p.1 x = p.2) ∧
      (∀ s : Nat, 1 ≤ s →
        let k := (res.2.filter fun p => decide (p.1.card = s)).length
        1 ≤ k →
        (1 : ℝ) ≤ (1 - ((2 : ℝ) ^ (120 * L * s))⁻¹) ^ (k - 1) * (cur.card : ℝ)) := by
  intro fuel
  induction fuel with
  | zero =>
      intro cur hlt; omega
  | succ fuel ih =>
      intro cur hfuel
      dsimp only [pruneLoop]
      by_cases hD : DenseOn J (120 * L) 1 cur
      · rw [dite_pos_any _ hD]
        refine ⟨Finset.Subset.refl cur, hD,
          fun _ h => False.elim (List.not_mem_nil h),
          fun x hx => by simp at hx,
          fun s _ hk => by simp at hk⟩
      · rw [dite_neg_any _ hD]
        have hex : ∃ S, S ⊆ J ∧ ∃ x₀ ∈ cur,
            1 * cur.card < fibc S cur x₀ * 2 ^ (120 * L * S.card) := by
          dsimp only [DenseOn] at hD
          push Not at hD
          obtain ⟨S, hSJ, x₀, hx₀, hgt⟩ := hD
          exact ⟨S, hSJ, x₀, hx₀, hgt⟩
        set S := Classical.choose hex
        have hSJ : S ⊆ J := (Classical.choose_spec hex).1
        set x₀ := Classical.choose (Classical.choose_spec hex).2
        have hx₀_cur : x₀ ∈ cur := (Classical.choose_spec (Classical.choose_spec hex).2).1
        have hheavy : cur.card < fibc S cur x₀ * 2 ^ (120 * L * S.card) := by
          have h0 : 1 * cur.card < fibc S cur x₀ * 2 ^ (120 * L * S.card) :=
            (Classical.choose_spec (Classical.choose_spec hex).2).2
          omega
        set v := projOn S x₀
        set next := cur.filter fun x => projOn S x ≠ v
        have hSne : 1 ≤ S.card := by
          by_contra h0
          have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
          rw [hS0] at hheavy
          simp only [fibc, fiberOn_empty, Finset.card_empty, Nat.mul_zero, pow_zero,
            Nat.mul_one] at hheavy
          omega
        have hfib_eq : (cur.filter fun x => projOn S x = v).card = fibc S cur x₀ := by
          dsimp only [fibc, fiberOn, v]
          exact congrArg Finset.card (filter_ext_eq cur fun x _ => projOn_eq_iff S x₀ x)
        have hpart_card : (cur.filter fun x => projOn S x = v).card + next.card = cur.card := by
          have hp := filter_partition_any cur (fun x => projOn S x = v)
          have hc := Finset.card_union_of_disjoint hp.2
          rw [hp.1] at hc
          exact hc.symm
        have hx₀_in_v : x₀ ∈ cur.filter (fun x => projOn S x = v) :=
          Finset.mem_filter.mpr ⟨hx₀_cur, rfl⟩
        have hv_pos : 0 < (cur.filter fun x => projOn S x = v).card :=
          Finset.card_pos.mpr ⟨x₀, hx₀_in_v⟩
        have hnext_lt : next.card < cur.card := by omega
        have hshrink : (next.card : ℝ) ≤
            (1 - ((2 : ℝ) ^ (120 * L * S.card))⁻¹) * (cur.card : ℝ) := by
          have hheavyR : (cur.card : ℝ) <
              ((cur.filter fun x => projOn S x = v).card : ℝ) * (2 : ℝ) ^ (120 * L * S.card) := by
            rw [hfib_eq]
            exact_mod_cast hheavy
          have hp2 : (0 : ℝ) < (2 : ℝ) ^ (120 * L * S.card) := by positivity
          have hdiv : ((2 : ℝ) ^ (120 * L * S.card))⁻¹ * (cur.card : ℝ) ≤
              ((cur.filter fun x => projOn S x = v).card : ℝ) := by
            rw [← div_eq_inv_mul, div_le_iff₀ hp2]
            exact hheavyR.le
          have hpartR : ((cur.filter fun x => projOn S x = v).card : ℝ) + (next.card : ℝ) =
              (cur.card : ℝ) := by exact_mod_cast hpart_card
          linarith
        obtain ⟨ih_sub, ih_dense, ih_forb, ih_cov, ih_cnt⟩ := ih next (by omega)
        set res := pruneLoop (L := L) J fuel next
        change res.1 ⊆ cur ∧ DenseOn J (120 * L) 1 res.1 ∧
          (∀ p ∈ (S, v) :: res.2, p.1 ⊆ J ∧ 1 ≤ p.1.card) ∧
          (∀ x ∈ cur \ res.1, ∃ p ∈ (S, v) :: res.2, projOn p.1 x = p.2) ∧
          (∀ s : Nat, 1 ≤ s →
            1 ≤ (((S, v) :: res.2).filter fun p => decide (p.1.card = s)).length →
            (1 : ℝ) ≤ (1 - ((2 : ℝ) ^ (120 * L * s))⁻¹) ^
              ((((S, v) :: res.2).filter fun p => decide (p.1.card = s)).length - 1) *
              (cur.card : ℝ))
        refine ⟨Finset.Subset.trans ih_sub (Finset.filter_subset _ cur), ih_dense,
          fun p hp => ?_, fun x hx => ?_, fun s hs => ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hrest
          · exact ⟨hSJ, hSne⟩
          · exact ih_forb p hrest
        · obtain ⟨hx_cur, hx_not_res⟩ := Finset.mem_sdiff.mp hx
          by_cases hxv : projOn S x = v
          · exact ⟨(S, v), List.mem_cons_self, hxv⟩
          · have hx_next : x ∈ next \ res.1 :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hx_cur, hxv⟩, hx_not_res⟩
            obtain ⟨p, hp, hpv⟩ := ih_cov x hx_next
            exact ⟨p, List.mem_cons_of_mem _ hp, hpv⟩
        · set k_rest := (res.2.filter fun p => decide (p.1.card = s)).length
          have h1mr_nn : 0 ≤ 1 - ((2 : ℝ) ^ (120 * L * s))⁻¹ := by
            have h1 : ((2 : ℝ) ^ (120 * L * s))⁻¹ ≤ 1 := by
              rw [inv_eq_one_div]
              exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
            linarith
          by_cases hSs : S.card = s
          · have hfilt_len : (((S, v) :: res.2).filter fun p => decide (p.1.card = s)).length =
                k_rest + 1 := by
              simp [k_rest, hSs]
            rw [hfilt_len, Nat.add_sub_cancel]
            intro _
            by_cases hk0 : k_rest = 0
            · rw [hk0, pow_zero, one_mul]
              have hcur1 : 1 ≤ cur.card := by omega
              exact_mod_cast hcur1
            · have hk1 : 1 ≤ k_rest := by omega
              have hih_s : (1 : ℝ) ≤
                  (1 - ((2 : ℝ) ^ (120 * L * s))⁻¹) ^ (k_rest - 1) * (next.card : ℝ) :=
                ih_cnt s hs hk1
              have hshrink_s : (next.card : ℝ) ≤
                  (1 - ((2 : ℝ) ^ (120 * L * s))⁻¹) * (cur.card : ℝ) := by
                simpa [hSs] using hshrink
              have hm1 : k_rest = (k_rest - 1) + 1 := by omega
              calc (1 : ℝ) ≤ (1 - ((2 : ℝ) ^ (120 * L * s))⁻¹) ^ (k_rest - 1) *
                      (next.card : ℝ) := hih_s
                _ ≤ (1 - ((2 : ℝ) ^ (120 * L * s))⁻¹) ^ (k_rest - 1) *
                      ((1 - ((2 : ℝ) ^ (120 * L * s))⁻¹) * (cur.card : ℝ)) :=
                    mul_le_mul_of_nonneg_left hshrink_s (pow_nonneg h1mr_nn _)
                _ = (1 - ((2 : ℝ) ^ (120 * L * s))⁻¹) ^ k_rest * (cur.card : ℝ) := by
                    conv_rhs => rw [hm1, pow_succ]
                    ring
          · have hfilt_len : (((S, v) :: res.2).filter fun p => decide (p.1.card = s)).length =
                k_rest := by
              simp [k_rest, hSs]
            rw [hfilt_len]
            intro hk1
            have hih_s : (1 : ℝ) ≤
                (1 - ((2 : ℝ) ^ (120 * L * s))⁻¹) ^ (k_rest - 1) * (next.card : ℝ) :=
              ih_cnt s hs hk1
            have hle_card : (next.card : ℝ) ≤ (cur.card : ℝ) := by exact_mod_cast hnext_lt.le
            exact le_trans hih_s (mul_le_mul_of_nonneg_left hle_card (pow_nonneg h1mr_nn _))

/-- **`TR14-147` Claim 21 (`tr14_claim21_forbidden_count`):**
For `4 ≤ L`, `16 * (n + 2) ≤ 2 ^ L`, and `1 ≤ s`, greedy pruning of any `X ⊆ IPInput n (200 * L)`
records at most `2^{140 L s}` (`= 2^{0.7 · b s}`) forbidden conditions of block-size `s`. -/
theorem tr14_claim21_forbidden_count {n L : Nat} (hL : 4 ≤ L) (hn : 16 * (n + 2) ≤ 2 ^ L)
    (J : Finset (Fin n)) (X : Finset (IPInput n (200 * L)))
    {s : Nat} (hs : 1 ≤ s) :
    (((pruneLoop (L := L) J (X.card + 1) X).2.filter fun p => decide (p.1.card = s)).length) ≤
      2 ^ (140 * L * s) := by
  set forb := (pruneLoop (L := L) J (X.card + 1) X).2
  set k := (forb.filter fun p => decide (p.1.card = s)).length
  by_cases hk0 : k = 0
  · rw [hk0]; exact Nat.zero_le _
  · have hk1 : 1 ≤ k := by omega
    have htrace := (pruneLoop_trace (L := L) J (X.card + 1) X (by omega)).2.2.2.2 s hs hk1
    have hX_le : (X.card : ℝ) ≤ (2 : ℝ) ^ (200 * L * n) := by
      have hc := Finset.card_le_univ X
      have hU : Fintype.card (IPInput n (200 * L)) = 2 ^ (200 * L * n) := by
        simp only [IPInput, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul]
      rw [hU] at hc
      exact_mod_cast hc
    set K : Nat := 2 ^ (120 * L * s)
    have hK2 : 2 ≤ K := by
      have h1 : 2 ^ 1 ≤ 2 ^ (120 * L * s) := Nat.pow_le_pow_right (by decide) (by nlinarith)
      exact h1
    have hdecay := one_sub_inv_pow_two_mul_le_half hK2
    have hKcast : ((K : ℝ))⁻¹ = ((2 : ℝ) ^ (120 * L * s))⁻¹ := by
      dsimp only [K]; push_cast; rfl
    rw [hKcast] at hdecay
    have h1mr_nn : 0 ≤ 1 - ((2 : ℝ) ^ (120 * L * s))⁻¹ := by
      have h1 : ((2 : ℝ) ^ (120 * L * s))⁻¹ ≤ 1 := by
        rw [inv_eq_one_div]
        exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
      linarith
    have h1mr_le1 : 1 - ((2 : ℝ) ^ (120 * L * s))⁻¹ ≤ 1 := by
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ (120 * L * s))⁻¹ := by positivity
      linarith
    have hkm1_lt : k - 1 < (2 * K) * (200 * L * n + 1) := by
      by_contra hge
      push Not at hge
      have hpow_anti : (1 - ((2 : ℝ) ^ (120 * L * s))⁻¹) ^ (k - 1) ≤
          (1 - ((2 : ℝ) ^ (120 * L * s))⁻¹) ^ ((2 * K) * (200 * L * n + 1)) :=
        pow_le_pow_of_le_one h1mr_nn h1mr_le1 hge
      have hblock : (1 - ((2 : ℝ) ^ (120 * L * s))⁻¹) ^ ((2 * K) * (200 * L * n + 1)) ≤
          ((1 / 2 : ℝ)) ^ (200 * L * n + 1) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (pow_nonneg h1mr_nn _) hdecay _
      have hprod : ((1 / 2 : ℝ)) ^ (200 * L * n + 1) * (2 : ℝ) ^ (200 * L * n) = 1 / 2 := by
        rw [pow_succ, mul_comm ((1 / 2 : ℝ) ^ _), mul_assoc, ← mul_pow]
        norm_num
      have h1_le_half : (1 : ℝ) ≤ 1 / 2 := by
        calc (1 : ℝ) ≤ (1 - ((2 : ℝ) ^ (120 * L * s))⁻¹) ^ (k - 1) * (X.card : ℝ) := htrace
          _ ≤ ((1 / 2 : ℝ)) ^ (200 * L * n + 1) * (2 : ℝ) ^ (200 * L * n) :=
              mul_le_mul (le_trans hpow_anti hblock) hX_le (Nat.cast_nonneg _) (by positivity)
          _ = 1 / 2 := hprod
      linarith
    have hcomm : (2 * K) * (200 * L * n + 1) = 2 * (200 * L * n + 1) * K := by ring
    have hk_le : k ≤ 2 * (200 * L * n + 1) * K := by omega
    have hcoef_le : 2 * (200 * L * n + 1) ≤ 2 ^ (20 * L * s) := by
      have hn_lt : n < 2 ^ L := by omega
      have hL_lt : L < 2 ^ L := Nat.lt_two_pow_self
      have h1 : 2 * (200 * L * n + 1) ≤ 512 * 2 ^ L * 2 ^ L := by nlinarith
      have h2 : 512 * 2 ^ L * 2 ^ L = 2 ^ (2 * L + 9) := by
        have h512 : 512 = 2 ^ 9 := by decide
        rw [h512, ← Nat.pow_add, ← Nat.pow_add]
        congr 1; omega
      have h3 : 2 ^ (2 * L + 9) ≤ 2 ^ (20 * L * s) :=
        Nat.pow_le_pow_right (by decide) (by nlinarith)
      omega
    calc k ≤ 2 * (200 * L * n + 1) * K := hk_le
      _ ≤ 2 ^ (20 * L * s) * 2 ^ (120 * L * s) := Nat.mul_le_mul_right _ hcoef_le
      _ = 2 ^ (140 * L * s) := by rw [← Nat.pow_add]; congr 1; ring

/-- Generic one-marginal pruning lemma (`pruneMarginal_spec`): given nonnegative weights `wt` on
`X` that are `(160 · L)`-dense on `J`, `pruneLoop` outputs `X' ⊆ X` satisfying
`DenseOn J (120 * L) 1 X'` while discarding at most `(epsPack L / 2)` of the total `wt`-mass. -/
theorem pruneMarginal_spec {n L : Nat} (hL : 4 ≤ L) (hn : 16 * (n + 2) ≤ 2 ^ L)
    (J : Finset (Fin n)) (X : Finset (IPInput n (200 * L)))
    (wt : IPInput n (200 * L) → ℝ)
    (hwt_nn : ∀ x ∈ X, 0 ≤ wt x)
    (hdense : ∀ S ⊆ J, ∀ v : IPInput n (200 * L),
      (∑ x ∈ X.filter (fun x => projOn S x = v), wt x) ≤
        ((2 : ℝ) ^ (160 * L * S.card))⁻¹ * (∑ x ∈ X, wt x)) :
    let X' := (pruneLoop (L := L) J (X.card + 1) X).1
    X' ⊆ X ∧
    DenseOn J (120 * L) 1 X' ∧
    (1 - epsPack L / 2) * (∑ x ∈ X, wt x) ≤ ∑ x ∈ X', wt x := by
  classical
  set res := pruneLoop (L := L) J (X.card + 1) X
  obtain ⟨hsub, hD_out, hforb_meta, hcov, _⟩ :=
    pruneLoop_trace (L := L) J (X.card + 1) X (by omega)
  refine ⟨hsub, hD_out, ?_⟩
  set Wtot : ℝ := ∑ x ∈ X, wt x
  have hW_nn : 0 ≤ Wtot := Finset.sum_nonneg hwt_nn
  have hsplit : (∑ x ∈ res.1, wt x) + (∑ x ∈ X \ res.1, wt x) = Wtot := by
    have hs := Finset.sum_sdiff_eq_sub (f := wt) hsub
    dsimp only [Wtot]
    linarith
  -- Union bound over `p ∈ res.2`:
  have hunion : (∑ x ∈ X \ res.1, wt x) ≤
      (res.2.map fun p => ∑ x ∈ X.filter (fun x => projOn p.1 x = p.2), wt x).sum := by
    have haux : ∀ (L_f : List (Finset (Fin n) × IPInput n (200 * L)))
        (D_rem : Finset (IPInput n (200 * L))),
        D_rem ⊆ X →
        (∀ x ∈ D_rem, ∃ p ∈ L_f, projOn p.1 x = p.2) →
        (∑ x ∈ D_rem, wt x) ≤
          (L_f.map fun p => ∑ x ∈ X.filter (fun x => projOn p.1 x = p.2), wt x).sum := by
      intro L_f
      induction L_f with
      | nil =>
          intro D_rem _ hcov0
          have hem : D_rem = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
            obtain ⟨_, hp, _⟩ := hcov0 x hx; exact List.not_mem_nil hp
          rw [hem]; simp
      | cons p ps ih =>
          intro D_rem hDX hcov_p
          let D_hit := D_rem.filter fun x => projOn p.1 x = p.2
          let D_miss := D_rem.filter fun x => projOn p.1 x ≠ p.2
          have hD_part : (∑ x ∈ D_rem, wt x) = (∑ x ∈ D_hit, wt x) + (∑ x ∈ D_miss, wt x) := by
            have hp := filter_partition_any D_rem (fun x => projOn p.1 x = p.2)
            conv_lhs => rw [← hp.1]
            exact Finset.sum_union hp.2
          have hhit_le : (∑ x ∈ D_hit, wt x) ≤ ∑ x ∈ X.filter (fun x => projOn p.1 x = p.2), wt x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hDX)
              fun x hx _ => hwt_nn x (Finset.mem_of_mem_filter x hx)
          have hmiss_le := ih D_miss (Finset.Subset.trans (Finset.filter_subset _ _) hDX)
            fun x hx => by
              obtain ⟨hxD, hne⟩ := Finset.mem_filter.mp hx
              obtain ⟨q, hq, hqx⟩ := hcov_p x hxD
              rcases List.mem_cons.mp hq with rfl | hq_ps
              · exact False.elim (hne hqx)
              · exact ⟨q, hq_ps, hqx⟩
          simp only [List.map_cons, List.sum_cons]
          linarith
    exact haux res.2 (X \ res.1) sdiff_subset hcov
  -- Group `res.2` by size `s = p.1.card ∈ Icc 1 n`:
  have hJle : J.card ≤ n := by
    have h := Finset.card_le_univ J
    simpa [Fintype.card_fin] using h
  have hlist_le : (res.2.map fun p => ∑ x ∈ X.filter (fun x => projOn p.1 x = p.2), wt x).sum ≤
      (res.2.map fun p => ((2 : ℝ) ^ (160 * L * p.1.card))⁻¹ * Wtot).sum := by
    have haux : ∀ ls : List (Finset (Fin n) × IPInput n (200 * L)),
        (∀ p ∈ ls, p.1 ⊆ J) →
        (ls.map fun p => ∑ x ∈ X.filter (fun x => projOn p.1 x = p.2), wt x).sum ≤
          (ls.map fun p => ((2 : ℝ) ^ (160 * L * p.1.card))⁻¹ * Wtot).sum := by
      intro ls
      induction ls with
      | nil => intro _; simp
      | cons p ps ih =>
          intro hps
          simp only [List.map_cons, List.sum_cons]
          have h1 := hdense p.1 (hps p List.mem_cons_self) p.2
          have h2 := ih fun q hq => hps q (List.mem_cons_of_mem p hq)
          linarith
    exact haux res.2 fun p hp => (hforb_meta p hp).1
  have hgroup : (res.2.map fun p => ((2 : ℝ) ^ (160 * L * p.1.card))⁻¹ * Wtot).sum =
      ∑ s ∈ Finset.Icc 1 n,
        (((res.2.filter fun p => decide (p.1.card = s)).length : ℝ) *
          (((2 : ℝ) ^ (160 * L * s))⁻¹ * Wtot)) := by
    have hrange : ∀ p ∈ res.2, p.1.card ∈ Finset.Icc 1 n := fun p hp => by
      obtain ⟨hpJ, hs1⟩ := hforb_meta p hp
      have hle : p.1.card ≤ n := Nat.le_trans (Finset.card_le_card hpJ) hJle
      exact Finset.mem_Icc.mpr ⟨hs1, hle⟩
    have hgroup_aux : ∀ ls : List (Finset (Fin n) × IPInput n (200 * L)),
        (∀ p ∈ ls, p.1.card ∈ Finset.Icc 1 n) →
        (ls.map fun p => ((2 : ℝ) ^ (160 * L * p.1.card))⁻¹ * Wtot).sum =
          ∑ s ∈ Finset.Icc 1 n,
            (((ls.filter fun p => decide (p.1.card = s)).length : ℝ) *
              (((2 : ℝ) ^ (160 * L * s))⁻¹ * Wtot)) := by
      intro ls
      induction ls with
      | nil => intro _; simp
      | cons p ps ih =>
          intro hr_ls
          have hp_in : p.1.card ∈ Finset.Icc 1 n := hr_ls p List.mem_cons_self
          have ih' := ih fun q hq => hr_ls q (List.mem_cons_of_mem p hq)
          simp only [List.map_cons, List.sum_cons, ih']
          rw [← Finset.add_sum_erase _ _ hp_in]
          have hhead : ((p :: ps).filter fun q => decide (q.1.card = p.1.card)).length =
              (ps.filter fun q => decide (q.1.card = p.1.card)).length + 1 := by
            simp
          have htail : ∀ s ∈ (Finset.Icc 1 n).erase p.1.card,
              ((p :: ps).filter fun q => decide (q.1.card = s)).length =
                (ps.filter fun q => decide (q.1.card = s)).length := fun s hs => by
            have hne : p.1.card ≠ s := (Finset.mem_erase.mp hs).1.symm
            simp [hne]
          have hsum_eq :
              (∑ s ∈ (Finset.Icc 1 n).erase p.1.card,
                ((((p :: ps).filter fun q => decide (q.1.card = s)).length : ℝ) *
                  (((2 : ℝ) ^ (160 * L * s))⁻¹ * Wtot))) =
              ∑ s ∈ (Finset.Icc 1 n).erase p.1.card,
                (((ps.filter fun q => decide (q.1.card = s)).length : ℝ) *
                  (((2 : ℝ) ^ (160 * L * s))⁻¹ * Wtot)) :=
            Finset.sum_congr rfl fun s hs => by rw [htail s hs]
          conv_rhs => rw [← Finset.add_sum_erase _ _ hp_in]
          rw [hhead, hsum_eq]
          push_cast; ring
    exact hgroup_aux res.2 hrange
  have hsum_le : (∑ s ∈ Finset.Icc 1 n,
      (((res.2.filter fun p => decide (p.1.card = s)).length : ℝ) *
        (((2 : ℝ) ^ (160 * L * s))⁻¹ * Wtot))) ≤ (epsPack L / 2) * Wtot := by
    calc ∑ s ∈ Finset.Icc 1 n,
          (((res.2.filter fun p => decide (p.1.card = s)).length : ℝ) *
            (((2 : ℝ) ^ (160 * L * s))⁻¹ * Wtot))
        ≤ ∑ _s ∈ Finset.Icc 1 n, ((2 : ℝ) ^ (20 * L))⁻¹ * Wtot := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
          have hclm21 : ((res.2.filter fun p => decide (p.1.card = s)).length : ℝ) ≤
              (2 : ℝ) ^ (140 * L * s) := by
            exact_mod_cast tr14_claim21_forbidden_count hL hn J X hs1
          have hprod_s : (2 : ℝ) ^ (140 * L * s) * ((2 : ℝ) ^ (160 * L * s))⁻¹ ≤
              ((2 : ℝ) ^ (20 * L))⁻¹ := by
            have heq : (2 : ℝ) ^ (140 * L * s) * ((2 : ℝ) ^ (160 * L * s))⁻¹ =
                ((2 : ℝ) ^ (20 * L * s))⁻¹ := by
              have h160 : (2 : ℝ) ^ (160 * L * s) =
                  (2 : ℝ) ^ (140 * L * s) * (2 : ℝ) ^ (20 * L * s) := by
                rw [← pow_add]; congr 1; ring
              rw [h160, mul_inv, ← mul_assoc,
                mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ (140 * L * s) ≠ 0), one_mul]
            rw [heq]
            exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by nlinarith))
          calc ((res.2.filter fun p => decide (p.1.card = s)).length : ℝ) *
                (((2 : ℝ) ^ (160 * L * s))⁻¹ * Wtot)
              ≤ (2 : ℝ) ^ (140 * L * s) * (((2 : ℝ) ^ (160 * L * s))⁻¹ * Wtot) :=
                mul_le_mul_of_nonneg_right hclm21 (by positivity)
            _ = ((2 : ℝ) ^ (140 * L * s) * ((2 : ℝ) ^ (160 * L * s))⁻¹) * Wtot := by ring
            _ ≤ ((2 : ℝ) ^ (20 * L))⁻¹ * Wtot := mul_le_mul_of_nonneg_right hprod_s hW_nn
      _ = (n : ℝ) * ((2 : ℝ) ^ (20 * L))⁻¹ * Wtot := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          ring
      _ ≤ (epsPack L / 2) * Wtot := by
          refine mul_le_mul_of_nonneg_right ?_ hW_nn
          dsimp only [epsPack]
          have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ L := by
            have hnNat : n ≤ 2 ^ L := by omega
            exact_mod_cast hnNat
          have hpow : (2 : ℝ) ^ L * (2 : ℝ) ^ (2 * L + 1) ≤ (2 : ℝ) ^ (20 * L) := by
            rw [← pow_add]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          have hdiv : ((2 : ℝ) ^ (2 * L))⁻¹ / 2 = ((2 : ℝ) ^ (2 * L + 1))⁻¹ := by
            rw [pow_succ, mul_inv, div_eq_mul_inv]
          rw [hdiv, ← div_eq_mul_inv, inv_eq_one_div,
            div_le_div_iff₀ (by positivity) (by positivity)]
          calc (n : ℝ) * (2 : ℝ) ^ (2 * L + 1)
              ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (2 * L + 1) :=
                mul_le_mul_of_nonneg_right hn2 (by positivity)
            _ ≤ 1 * (2 : ℝ) ^ (20 * L) := by linarith
  linarith

/-- **`TR14-147` Lemma 19 (`tr14_lemma19_pruning`):**
Given any subrectangle `(X, Y)` fixed on `I` whose free marginals on `univ \ I` are
`(160 · L, D)`-dense (`0.8 · b, D`-dense), pruning `X` and `Y` independently yields `X' ⊆ X` and
`Y' ⊆ Y` (still fixed on `I`) whose free marginals are `(120 · L, U)`-dense (`0.6 · b`-dense under
the uniform distribution) with `D(X' × Y') ≥ (1 - epsPack L) · D(X × Y)`. -/
theorem tr14_lemma19_pruning {n L : Nat} (hL : 4 ≤ L) (hn : 16 * (n + 2) ≤ 2 ^ L)
    {μ : Assignment n → ℝ} (hμ_nn : ∀ z, 0 ≤ μ z) (hμ_sum : ∑ z : Assignment n, μ z = 1)
    (I : Finset (Fin n)) (α β : IPInput n (200 * L))
    (X Y : Finset (IPInput n (200 * L)))
    (hXfix : ∀ x ∈ X, ∀ i ∈ I, x i = α i)
    (hYfix : ∀ y ∈ Y, ∀ i ∈ I, y i = β i)
    (hXD : IsCondXDense μ (univ \ I) (160 * L) X Y)
    (hYD : IsCondYDense μ (univ \ I) (160 * L) X Y) :
    ∃ (X' Y' : Finset (IPInput n (200 * L))),
      X' ⊆ X ∧ Y' ⊆ Y ∧
      (∀ x ∈ X', ∀ i ∈ I, x i = α i) ∧
      (∀ y ∈ Y', ∀ i ∈ I, y i = β i) ∧
      DenseOn (univ \ I) (120 * L) 1 X' ∧
      DenseOn (univ \ I) (120 * L) 1 Y' ∧
      (1 - epsPack L) * liftedMass μ (X ×ˢ Y) ≤ liftedMass μ (X' ×ˢ Y') := by
  have hb : 2 ≤ 200 * L := by omega
  let wtX : IPInput n (200 * L) → ℝ := fun x => liftedMass μ ({x} ×ˢ Y)
  let wtY : IPInput n (200 * L) → ℝ := fun y => liftedMass μ (X ×ˢ {y})
  have hsumX : ∀ A : Finset (IPInput n (200 * L)), (∑ x ∈ A, wtX x) = liftedMass μ (A ×ˢ Y) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp [(liftedMass_props hb hμ_nn hμ_sum).1]
    | @insert a A ha ih =>
        rw [Finset.sum_insert ha, ih]
        have heq : insert a A ×ˢ Y = ({a} ×ˢ Y) ∪ (A ×ˢ Y) := by
          rw [← Finset.union_product, Finset.singleton_union]
        have hd : Disjoint ({a} ×ˢ Y) (A ×ˢ Y) := by
          rw [Finset.disjoint_iff_ne]
          rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ h
          cases h
          have hx1 : x₁ = a := Finset.mem_singleton.mp (Finset.mem_product.mp hp₁).1
          subst hx1
          exact ha (Finset.mem_product.mp hp₂).1
        rw [heq, (liftedMass_props hb hμ_nn hμ_sum).2.2.2.1 hd]
  have hsumY : ∀ B : Finset (IPInput n (200 * L)), (∑ y ∈ B, wtY y) = liftedMass μ (X ×ˢ B) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp [(liftedMass_props hb hμ_nn hμ_sum).1]
    | @insert b₀ B hb₀ ih =>
        rw [Finset.sum_insert hb₀, ih]
        have heq : X ×ˢ insert b₀ B = (X ×ˢ {b₀}) ∪ (X ×ˢ B) := by
          rw [← Finset.product_union, Finset.singleton_union]
        have hd : Disjoint (X ×ˢ {b₀}) (X ×ˢ B) := by
          rw [Finset.disjoint_iff_ne]
          rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ h
          cases h
          have hy1 : y₁ = b₀ := Finset.mem_singleton.mp (Finset.mem_product.mp hp₁).2
          subst hy1
          exact hb₀ (Finset.mem_product.mp hp₂).2
        rw [heq, (liftedMass_props hb hμ_nn hμ_sum).2.2.2.1 hd]
  have hpX := pruneMarginal_spec hL hn (univ \ I) X wtX
    (fun x _ => ((liftedMass_props hb hμ_nn hμ_sum).2.1 _).1)
    (fun S hSJ v => by rw [hsumX, hsumX]; exact hXD S hSJ v)
  have hpY := pruneMarginal_spec hL hn (univ \ I) Y wtY
    (fun y _ => ((liftedMass_props hb hμ_nn hμ_sum).2.1 _).1)
    (fun S hSJ v => by rw [hsumY, hsumY]; exact hYD S hSJ v)
  set X' := (pruneLoop (L := L) (univ \ I) (X.card + 1) X).1
  set Y' := (pruneLoop (L := L) (univ \ I) (Y.card + 1) Y).1
  obtain ⟨hX'sub, hX'dense, hX'mass⟩ := hpX
  obtain ⟨hY'sub, hY'dense, hY'mass⟩ := hpY
  rw [hsumX, hsumX] at hX'mass
  rw [hsumY, hsumY] at hY'mass
  refine ⟨X', Y', hX'sub, hY'sub,
    fun x hx => hXfix x (hX'sub hx),
    fun y hy => hYfix y (hY'sub hy),
    hX'dense, hY'dense, ?_⟩
  -- Union bound: `D(X × Y) = D(X' × Y') + D(X' × (Y \ Y')) + D((X \ X') × Y)`:
  have h1 : liftedMass μ (X ×ˢ Y) = liftedMass μ (X' ×ˢ Y) + liftedMass μ ((X \ X') ×ˢ Y) := by
    conv_lhs => rw [← Finset.union_sdiff_of_subset hX'sub, Finset.union_product]
    refine (liftedMass_props hb hμ_nn hμ_sum).2.2.2.1 ?_
    rw [Finset.disjoint_iff_ne]
    rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
    cases heq
    exact (Finset.mem_sdiff.mp (Finset.mem_product.mp hp₂).1).2 (Finset.mem_product.mp hp₁).1
  have h2 : liftedMass μ (X' ×ˢ Y) = liftedMass μ (X' ×ˢ Y') + liftedMass μ (X' ×ˢ (Y \ Y')) := by
    conv_lhs => rw [← Finset.union_sdiff_of_subset hY'sub, Finset.product_union]
    refine (liftedMass_props hb hμ_nn hμ_sum).2.2.2.1 ?_
    rw [Finset.disjoint_iff_ne]
    rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
    cases heq
    exact (Finset.mem_sdiff.mp (Finset.mem_product.mp hp₂).2).2 (Finset.mem_product.mp hp₁).2
  have h3 : liftedMass μ (X ×ˢ Y) = liftedMass μ (X ×ˢ Y') + liftedMass μ (X ×ˢ (Y \ Y')) := by
    conv_lhs => rw [← Finset.union_sdiff_of_subset hY'sub, Finset.product_union]
    refine (liftedMass_props hb hμ_nn hμ_sum).2.2.2.1 ?_
    rw [Finset.disjoint_iff_ne]
    rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
    cases heq
    exact (Finset.mem_sdiff.mp (Finset.mem_product.mp hp₂).2).2 (Finset.mem_product.mp hp₁).2
  have h4 : liftedMass μ (X' ×ˢ (Y \ Y')) ≤ liftedMass μ (X ×ˢ (Y \ Y')) :=
    (liftedMass_props hb hμ_nn hμ_sum).2.2.1
      (Finset.product_subset_product hX'sub (Finset.Subset.refl _))
  linarith

/-- **`TR14-147` Theorem 16 (`tr14_thm16_packing_with_conjunctions`):**
For `4 ≤ L`, `16 * (n + 2) ≤ 2 ^ L`, any `d : Nat`, rectangle `X_L × Y_L`, and lifted distribution
`μ` with `D(X_L × Y_L) ≥ 2^{-10 L d}` (`= 2^{-d b / 20}`), there exists a pairwise-disjoint
packing `C` of `(d, epsPack L)`-conjunction subrectangles of `X_L × Y_L` covering at least
`(1 - 2 * epsPack L) · D(X_L × Y_L)`. -/
theorem tr14_thm16_packing_with_conjunctions {n L d : Nat} (hL : 4 ≤ L)
    (hn : 16 * (n + 2) ≤ 2 ^ L)
    {μ : Assignment n → ℝ} (hμ_nn : ∀ z, 0 ≤ μ z) (hμ_sum : ∑ z : Assignment n, μ z = 1)
    (X_L Y_L : Finset (IPInput n (200 * L)))
    (hDL : ((2 : ℝ) ^ (10 * L * d))⁻¹ ≤ liftedMass μ (X_L ×ˢ Y_L)) :
    ∃ C : List (Finset (IPInput n (200 * L)) × Finset (IPInput n (200 * L))),
      (∀ R ∈ C, R.1 ⊆ X_L ∧ R.2 ⊆ Y_L ∧ IsConjRect d (epsPack L) R.1 R.2) ∧
      (C.map fun R => R.1 ×ˢ R.2).Pairwise Disjoint ∧
      (1 - 2 * epsPack L) * liftedMass μ (X_L ×ˢ Y_L) ≤
        (C.map fun R => liftedMass μ (R.1 ×ˢ R.2)).sum := by
  obtain ⟨hC0_val, hC0_pw, hC0_mass⟩ :=
    tr14_lemma18_core_packing hL hn hμ_nn hμ_sum X_L Y_L hDL
  set C₀ := runPackingRounds μ X_L Y_L (n + 1)
  have hprune_each : ∀ r : TaggedRect n (200 * L),
      ∃ R : Finset (IPInput n (200 * L)) × Finset (IPInput n (200 * L)),
        r ∈ C₀ →
        R.1 ⊆ r.X ∧ R.2 ⊆ r.Y ∧
        IsConjRect d (epsPack L) R.1 R.2 ∧
        (1 - epsPack L) * liftedMass μ (r.X ×ˢ r.Y) ≤ liftedMass μ (R.1 ×ˢ R.2) := by
    intro r
    by_cases hr : r ∈ C₀
    · obtain ⟨_, _, _, hr_d, hfixX, hfixY, hXD, hYD⟩ := hC0_val r hr
      obtain ⟨X', Y', hX'sub, hY'sub, hX'fix, hY'fix, hX'D, hY'D, hmass'⟩ :=
        tr14_lemma19_pruning hL hn hμ_nn hμ_sum r.fixR r.α r.β r.X r.Y hfixX hfixY hXD hYD
      obtain ⟨a, cube, ha, hcw, hconj⟩ :=
        tr14_cor14_prop17_conj_rect hL hn r.fixR r.α r.β X' Y' hX'fix hY'fix hX'D hY'D
      exact ⟨(X', Y'), fun _ => ⟨hX'sub, hY'sub, ⟨a, cube, ha, Nat.le_trans hcw hr_d, hconj⟩, hmass'⟩⟩
    · exact ⟨(∅, ∅), fun h => False.elim (hr h)⟩
  choose pruneOf hpruneOf using hprune_each
  let C := C₀.map pruneOf
  refine ⟨C, fun R hR => ?_, ?_, ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hR
    obtain ⟨h1, h2, h3, _⟩ := hpruneOf r hr
    obtain ⟨hrXL, hrYL, _⟩ := hC0_val r hr
    exact ⟨Finset.Subset.trans h1 hrXL, Finset.Subset.trans h2 hrYL, h3⟩
  · have haux : ∀ rs : List (TaggedRect n (200 * L)),
        (∀ r ∈ rs, r ∈ C₀) →
        (rs.map fun r => r.X ×ˢ r.Y).Pairwise Disjoint →
        ((rs.map pruneOf).map fun R => R.1 ×ˢ R.2).Pairwise Disjoint := by
      intro rs
      induction rs with
      | nil => simp
      | cons r rest ih =>
          intro hmem hpw
          obtain ⟨hd_head, hpw_tail⟩ := List.pairwise_cons.mp hpw
          simp only [List.map_cons, List.pairwise_cons]
          refine ⟨fun B hB => ?_, ih (fun q hq => hmem q (List.mem_cons_of_mem r hq)) hpw_tail⟩
          obtain ⟨R', hR', rfl⟩ := List.mem_map.mp hB
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hR'
          have hdrq := hd_head (q.X ×ˢ q.Y) (List.mem_map.mpr ⟨q, hq, rfl⟩)
          obtain ⟨hr1, hr2, _⟩ := hpruneOf r (hmem r List.mem_cons_self)
          obtain ⟨hq1, hq2, _⟩ := hpruneOf q (hmem q (List.mem_cons_of_mem r hq))
          exact hdrq.mono (Finset.product_subset_product hr1 hr2)
            (Finset.product_subset_product hq1 hq2)
    exact haux C₀ (fun _ h => h) hC0_pw
  · have hsum_le : (1 - epsPack L) * (C₀.map fun r => liftedMass μ (r.X ×ˢ r.Y)).sum ≤
        (C.map fun R => liftedMass μ (R.1 ×ˢ R.2)).sum := by
      dsimp only [C]
      have haux : ∀ rs : List (TaggedRect n (200 * L)),
          (∀ r ∈ rs, r ∈ C₀) →
          (1 - epsPack L) * (rs.map fun r => liftedMass μ (r.X ×ˢ r.Y)).sum ≤
            ((rs.map pruneOf).map fun R => liftedMass μ (R.1 ×ˢ R.2)).sum := by
        intro rs
        induction rs with
        | nil => simp
        | cons r rest ih =>
            intro hmem
            simp only [List.map_cons, List.sum_cons, mul_add]
            have h1 := (hpruneOf r (hmem r List.mem_cons_self)).2.2.2
            have h2 := ih fun q hq => hmem q (List.mem_cons_of_mem r hq)
            linarith
      exact haux C₀ (fun _ h => h)
    have hp_nn : 0 ≤ 1 - epsPack L := by
      have hp := (epsUnif_epsPack_bounds hL).2.2.2
      linarith
    have hDL_nn : 0 ≤ liftedMass μ (X_L ×ˢ Y_L) := le_trans (by positivity) hDL
    have h1m2 : (1 - 2 * epsPack L) * liftedMass μ (X_L ×ˢ Y_L) ≤
        (1 - epsPack L) * ((1 - epsPack L) * liftedMass μ (X_L ×ˢ Y_L)) := by
      have hsq : 1 - 2 * epsPack L ≤ (1 - epsPack L) * (1 - epsPack L) := by
        nlinarith [sq_nonneg (epsPack L)]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hsq hDL_nn
    exact le_trans h1m2 (le_trans (mul_le_mul_of_nonneg_left hC0_mass hp_nn) hsum_le)

/-- Conical-junta corollary of `Theorem 16` (`tr14_thm16_junta_for_liftedDist`): for any lifted
distribution `μ` with `D(X_L × Y_L) ≥ 2^{-10 L d}`, there exists `J : ConicalJunta n ℝ` of width
`≤ d` satisfying `(1 - epsPack L) * J.eval z ≤ accRect X_L Y_L z` everywhere and
`(1 - 3 * epsPack L) * ∑_z μ(z) acc_L(z) ≤ ∑_z μ(z) J.eval z`. -/
theorem tr14_thm16_junta_for_liftedDist {n L d : Nat} (hL : 4 ≤ L)
    (hn : 16 * (n + 2) ≤ 2 ^ L)
    {μ : Assignment n → ℝ} (hμ_nn : ∀ z, 0 ≤ μ z) (hμ_sum : ∑ z : Assignment n, μ z = 1)
    (X_L Y_L : Finset (IPInput n (200 * L)))
    (hDL : ((2 : ℝ) ^ (10 * L * d))⁻¹ ≤ liftedMass μ (X_L ×ˢ Y_L)) :
    ∃ J : ConicalJunta n ℝ,
      J.width ≤ d ∧
      (∀ z : Assignment n, (1 - epsPack L) * J.eval z ≤ accRect X_L Y_L z) ∧
      (1 - 3 * epsPack L) * (∑ z : Assignment n, μ z * accRect X_L Y_L z) ≤
        ∑ z : Assignment n, μ z * J.eval z := by
  have hb : 2 ≤ 200 * L := by omega
  obtain ⟨C, hC_val, hC_pw, hC_mass⟩ :=
    tr14_thm16_packing_with_conjunctions (d := d) hL hn hμ_nn hμ_sum X_L Y_L hDL
  have hterm : ∀ R : Finset (IPInput n (200 * L)) × Finset (IPInput n (200 * L)),
      ∃ ct : ConicalTerm n ℝ,
        0 ≤ ct.weight ∧ ct.cube.width ≤ d ∧
        (R ∈ C → ∀ z : Assignment n,
          (1 - epsPack L) * (ct.weight * ct.cube.ind ℝ z) ≤ accRect R.1 R.2 z ∧
          accRect R.1 R.2 z ≤ (1 + epsPack L) * (ct.weight * ct.cube.ind ℝ z)) := by
    intro R
    by_cases hR : R ∈ C
    · obtain ⟨_, _, a, cube, ha, hcw, hconj⟩ := hC_val R hR
      exact ⟨⟨a, cube⟩, ha, hcw, fun _ => hconj⟩
    · exact ⟨⟨0, fixedCube (b := 200 * L) ∅ (fun _ _ => false) (fun _ _ => false)⟩,
        le_rfl, by rw [fixedCube_width]; exact Nat.zero_le d, fun h => False.elim (hR h)⟩
  choose termOf htermOf using hterm
  let J : ConicalJunta n ℝ :=
    { terms := C.map termOf
      nonneg := fun ct hct => by
        obtain ⟨R, _, rfl⟩ := List.mem_map.mp hct
        exact (htermOf R).1 }
  refine ⟨J, ConicalJunta.width_le_of_all J d fun ct hct => ?_, fun z => ?_, ?_⟩
  · obtain ⟨R, _, rfl⟩ := List.mem_map.mp hct
    exact (htermOf R).2.1
  · -- Pointwise upper safety `(1 - epsPack L) * J.eval z ≤ ∑_{R ∈ C} accRect R z ≤ accRect X_L Y_L z`:
    dsimp only [ConicalJunta.eval, J]
    rw [listSum_map, ← listSum_mul_left]
    have hacc_disj : ∀ (Rs : List (Finset (IPInput n (200 * L)) × Finset (IPInput n (200 * L)))),
        (∀ R ∈ Rs, R ∈ C) →
        (Rs.map fun R => R.1 ×ˢ R.2).Pairwise Disjoint →
        listSum Rs (fun R => (1 - epsPack L) * ((termOf R).weight * (termOf R).cube.ind ℝ z)) ≤
          accSet (Rs.foldr (fun R acc => (R.1 ×ˢ R.2) ∪ acc) ∅) z ∧
        Rs.foldr (fun R acc => (R.1 ×ˢ R.2) ∪ acc) ∅ ⊆ X_L ×ˢ Y_L := by
      intro Rs
      induction Rs with
      | nil =>
          intro _ _
          simp [accSet]
      | cons R rest ihr =>
          intro hmem hpw
          obtain ⟨hd_head, hpw_tail⟩ := List.pairwise_cons.mp hpw
          obtain ⟨ih_le, ih_sub⟩ :=
            ihr (fun Q hQ => hmem Q (List.mem_cons_of_mem R hQ)) hpw_tail
          have hd_union : Disjoint (R.1 ×ˢ R.2)
              (rest.foldr (fun Q acc => (Q.1 ×ˢ Q.2) ∪ acc) ∅) := by
            clear hpw hpw_tail ih_le ih_sub hmem ihr
            induction rest with
            | nil => simp
            | cons Q qs ihq =>
                simp only [List.foldr_cons, Finset.disjoint_union_right]
                exact ⟨hd_head (Q.1 ×ˢ Q.2) (List.mem_map.mpr ⟨Q, List.mem_cons_self, rfl⟩),
                  ihq fun P hP => hd_head P (List.mem_cons_of_mem _ hP)⟩
          obtain ⟨hR1, hR2, _⟩ := hC_val R (hmem R List.mem_cons_self)
          have hR_le := ((htermOf R).2.2 (hmem R List.mem_cons_self) z).1
          simp only [listSum_cons, List.foldr_cons]
          rw [(accSet_props hb z).2.2.1 hd_union]
          exact ⟨add_le_add hR_le ih_le,
            Finset.union_subset (Finset.product_subset_product hR1 hR2) ih_sub⟩
    obtain ⟨h1, h2⟩ := hacc_disj C (fun _ h => h) hC_pw
    exact le_trans h1 ((accSet_props hb z).2.1 h2)
  · -- Lifted coverage `(1 - 3 * epsPack L) * D(L) ≤ ∑_z μ z * J.eval z`:
    have hub_sum : (C.map fun R => liftedMass μ (R.1 ×ˢ R.2)).sum ≤
        (1 + epsPack L) * (∑ z : Assignment n, μ z * J.eval z) := by
      have haux : ∀ Rs : List (Finset (IPInput n (200 * L)) × Finset (IPInput n (200 * L))),
          (∀ R ∈ Rs, R ∈ C) →
          (Rs.map fun R => liftedMass μ (R.1 ×ˢ R.2)).sum ≤
            (1 + epsPack L) *
              (∑ z : Assignment n, μ z *
                listSum Rs (fun R => (termOf R).weight * (termOf R).cube.ind ℝ z)) := by
        intro Rs
        induction Rs with
        | nil => simp
        | cons R rest ihr =>
            intro hmem
            simp only [List.map_cons, List.sum_cons, listSum_cons, mul_add,
              Finset.sum_add_distrib]
            have hR_ub : liftedMass μ (R.1 ×ˢ R.2) ≤
                (1 + epsPack L) *
                  (∑ z : Assignment n, μ z * ((termOf R).weight * (termOf R).cube.ind ℝ z)) := by
              dsimp only [liftedMass]
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun z _ => ?_
              have hz_ub := ((htermOf R).2.2 (hmem R List.mem_cons_self) z).2
              calc μ z * accSet (R.1 ×ˢ R.2) z
                  ≤ μ z * ((1 + epsPack L) * ((termOf R).weight * (termOf R).cube.ind ℝ z)) :=
                    mul_le_mul_of_nonneg_left hz_ub (hμ_nn z)
                _ = (1 + epsPack L) *
                      (μ z * ((termOf R).weight * (termOf R).cube.ind ℝ z)) := by ring
            have hrest := ihr fun Q hQ => hmem Q (List.mem_cons_of_mem R hQ)
            linarith
      have hC := haux C (fun _ h => h)
      dsimp only [ConicalJunta.eval, J]
      simp_rw [listSum_map]
      exact hC
    have hcomb := le_trans hC_mass hub_sum
    have hp_pos := (epsUnif_epsPack_bounds hL).2.1
    have h1pe_pos : 0 < 1 + epsPack L := by linarith
    have hDL_nn : 0 ≤ liftedMass μ (X_L ×ˢ Y_L) := le_trans (by positivity) hDL
    have hratio : (1 - 3 * epsPack L) * (1 + epsPack L) ≤ 1 - 2 * epsPack L := by
      nlinarith [sq_nonneg (epsPack L)]
    have hstep1 : (1 - 3 * epsPack L) * (1 + epsPack L) * liftedMass μ (X_L ×ˢ Y_L) ≤
        (1 + epsPack L) * (∑ z : Assignment n, μ z * J.eval z) :=
      le_trans (mul_le_mul_of_nonneg_right hratio hDL_nn) hcomb
    have hrew : (1 - 3 * epsPack L) * (1 + epsPack L) * liftedMass μ (X_L ×ˢ Y_L) =
        (1 + epsPack L) * ((1 - 3 * epsPack L) * (∑ z : Assignment n, μ z * accRect X_L Y_L z)) := by
      dsimp only [liftedMass, accRect]
      ring
    rw [hrew] at hstep1
    exact le_of_mul_le_mul_left hstep1 h1pe_pos

/-! ## Section 5: Finite Minimax via `farkas_cone_dichotomy` & `TR14-147` Theorem 1 -/

/-- Left-half coordinate embedding `Fin M → Fin (M + M)` (`i ↦ i`). -/
def finInl {M : Nat} (i : Fin M) : Fin (M + M) :=
  ⟨i.val, by omega⟩

/-- Right-half coordinate embedding `Fin M → Fin (M + M)` (`i ↦ M + i`). -/
def finInr {M : Nat} (i : Fin M) : Fin (M + M) :=
  ⟨M + i.val, by omega⟩

/-- Decomposition of `vecDot u v` on `Fin (M + M)` into left and right `Fin M` sums. -/
theorem vecDot_split_add {M : Nat} (u v : Fin (M + M) → ℝ) :
    vecDot u v =
      (∑ i : Fin M, u (finInl i) * v (finInl i)) +
      (∑ i : Fin M, u (finInr i) * v (finInr i)) := by
  dsimp only [vecDot]
  let e : (Fin M ⊕ Fin M) ≃ Fin (M + M) := finSumFinEquiv
  rw [← Fintype.sum_equiv e (fun s => u (e s) * v (e s)) (fun k => u k * v k) (fun _ => rfl),
    Fintype.sum_sum_type]
  rfl

/-- **`TR14-147` Theorem 1 (Parameterized `IP_b` Junta Theorem, `tr14_thm1_ip_junta_theorem_gen`):**
For any `4 ≤ L`, `16 * (n + 2) ≤ 2 ^ L`, `d : Nat`, and combinatorial rectangle
`X_L × Y_L ⊆ IPInput n (200 * L) × IPInput n (200 * L)`, there exists a nonnegative conical junta
`J : ConicalJunta n ℝ` of width `J.width ≤ d` such that for all `z : Assignment n`:
1. `(1 - epsPack L) * J.eval z ≤ accRect X_L Y_L z` (and `(1 - 2 * epsPack L) * J.eval z ≤ accRect X_L Y_L z`),
2. `accRect X_L Y_L z ≤ (1 + 4 * epsPack L) * J.eval z + ((2 : ℝ) ^ (10 * L * d))⁻¹`. -/
theorem tr14_thm1_ip_junta_theorem_gen {n L : Nat} (hL : 4 ≤ L) (hn : 16 * (n + 2) ≤ 2 ^ L)
    (d : Nat) (X_L Y_L : Finset (IPInput n (200 * L))) :
    ∃ J : ConicalJunta n ℝ,
      J.width ≤ d ∧
      (∀ z : Assignment n,
        (1 - epsPack L) * J.eval z ≤ accRect X_L Y_L z ∧
        (1 - 2 * epsPack L) * J.eval z ≤ accRect X_L Y_L z ∧
        accRect X_L Y_L z ≤ (1 + 4 * epsPack L) * J.eval z + ((2 : ℝ) ^ (10 * L * d))⁻¹) := by
  classical
  have hb : 2 ≤ 200 * L := by omega
  obtain ⟨_, hp_pos, _, hp_small⟩ := epsUnif_epsPack_bounds hL
  set ε := epsPack L
  set τ : ℝ := ((2 : ℝ) ^ (10 * L * d))⁻¹
  set Z : Finset (Assignment n) := univ.filter fun z => τ ≤ accRect X_L Y_L z
  set M := (allAssignments n).length
  let e : Assignment n ≃ Fin M := assignmentFinEquiv n
  let cubeGen (c : Cube n) : Fin (M + M) → ℝ := fun k =>
    if hk : k.val < M then
      (1 - ε) * c.ind ℝ (e.symm ⟨k.val, hk⟩)
    else
      let i : Fin M := ⟨k.val - M, by omega⟩
      if e.symm i ∈ Z then -c.ind ℝ (e.symm i) else 0
  let slackL (j : Fin M) : Fin (M + M) → ℝ := fun k =>
    if k = finInl j then 1 else 0
  let slackR (j : Fin M) : Fin (M + M) → ℝ := fun k =>
    if k = finInr j then 1 else 0
  let genCubes := (allCubes n d).map cubeGen
  let genSL := (List.finRange M).map slackL
  let genSR := (List.finRange M).map slackR
  let W : List (Fin (M + M) → ℝ) := genCubes ++ genSL ++ genSR
  let target : Fin (M + M) → ℝ := fun k =>
    if hk : k.val < M then
      accRect X_L Y_L (e.symm ⟨k.val, hk⟩)
    else
      let i : Fin M := ⟨k.val - M, by omega⟩
      if e.symm i ∈ Z then -(1 - 3 * ε) * accRect X_L Y_L (e.symm i) else 0
  -- Prove `InCone ℝ W target` by `farkas_cone_dichotomy` + `tr14_thm16_junta_for_liftedDist`:
  have hInCone : InCone ℝ W target := by
    rw [farkas_cone_dichotomy]
    rintro ⟨ψ, hW_le, htarget_pos⟩
    let α : Assignment n → ℝ := fun z => -ψ (finInl (e z))
    let β : Assignment n → ℝ := fun z => if z ∈ Z then -ψ (finInr (e z)) else 0
    have hα_nn : ∀ z, 0 ≤ α z := fun z => by
      have hm : slackL (e z) ∈ W :=
        List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨e z, List.mem_finRange _, rfl⟩))
      have hle := hW_le _ hm
      dsimp only [vecDot, slackL] at hle
      simp only [ite_mul, one_mul, zero_mul] at hle
      rw [Finset.sum_ite_eq', ite_of_pos (Finset.mem_univ _)] at hle
      dsimp only [α]; linarith
    have hβ_nn : ∀ z, 0 ≤ β z := fun z => by
      dsimp only [β]
      by_cases hz : z ∈ Z
      · simp only [hz, ↓reduceIte]
        have hm : slackR (e z) ∈ W :=
          List.mem_append_right _ (List.mem_map.mpr ⟨e z, List.mem_finRange _, rfl⟩)
        have hle := hW_le _ hm
        dsimp only [vecDot, slackR] at hle
        simp only [ite_mul, one_mul, zero_mul] at hle
        rw [Finset.sum_ite_eq', ite_of_pos (Finset.mem_univ _)] at hle
        linarith
      · simp [hz]
    have hcube_ineq : ∀ c ∈ allCubes n d,
        (∑ z : Assignment n, β z * c.ind ℝ z) ≤
          (1 - ε) * (∑ z : Assignment n, α z * c.ind ℝ z) := by
      intro c hc
      have hm : cubeGen c ∈ W :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
      have hle := hW_le _ hm
      rw [vecDot_split_add] at hle
      have hL_sum : (∑ i : Fin M, cubeGen c (finInl i) * ψ (finInl i)) =
          -(1 - ε) * (∑ z : Assignment n, α z * c.ind ℝ z) := by
        rw [← Fintype.sum_equiv e (fun z => cubeGen c (finInl (e z)) * ψ (finInl (e z)))
          (fun i => cubeGen c (finInl i) * ψ (finInl i)) (fun _ => rfl)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hlt : (finInl (e z)).val < M := (e z).isLt
        dsimp only [cubeGen, α]
        rw [dite_pos_any _ hlt]
        have hidx : (⟨(finInl (e z)).val, hlt⟩ : Fin M) = e z := Fin.ext rfl
        rw [hidx, e.symm_apply_apply]
        ring
      have hR_sum : (∑ i : Fin M, cubeGen c (finInr i) * ψ (finInr i)) =
          ∑ z : Assignment n, β z * c.ind ℝ z := by
        rw [← Fintype.sum_equiv e (fun z => cubeGen c (finInr (e z)) * ψ (finInr (e z)))
          (fun i => cubeGen c (finInr i) * ψ (finInr i)) (fun _ => rfl)]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hnlt : ¬ (finInr (e z)).val < M := by dsimp only [finInr]; omega
        dsimp only [cubeGen, β]
        rw [dite_neg_any _ hnlt]
        have hidx : (⟨(finInr (e z)).val - M, by omega⟩ : Fin M) = e z := by
          apply Fin.ext; dsimp only [finInr]; omega
        rw [hidx, e.symm_apply_apply]
        by_cases hz : z ∈ Z <;> (simp [hz]; try ring)
      rw [hL_sum, hR_sum] at hle
      linarith
    have hstrict : (∑ z : Assignment n, α z * accRect X_L Y_L z) <
        (1 - 3 * ε) * (∑ z : Assignment n, β z * accRect X_L Y_L z) := by
      rw [vecDot_split_add] at htarget_pos
      have hL_sum : (∑ i : Fin M, target (finInl i) * ψ (finInl i)) =
          -(∑ z : Assignment n, α z * accRect X_L Y_L z) := by
        rw [← Fintype.sum_equiv e (fun z => target (finInl (e z)) * ψ (finInl (e z)))
          (fun i => target (finInl i) * ψ (finInl i)) (fun _ => rfl)]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hlt : (finInl (e z)).val < M := (e z).isLt
        dsimp only [target, α]
        rw [dite_pos_any _ hlt]
        have hidx : (⟨(finInl (e z)).val, hlt⟩ : Fin M) = e z := Fin.ext rfl
        rw [hidx, e.symm_apply_apply]; ring
      have hR_sum : (∑ i : Fin M, target (finInr i) * ψ (finInr i)) =
          (1 - 3 * ε) * (∑ z : Assignment n, β z * accRect X_L Y_L z) := by
        rw [← Fintype.sum_equiv e (fun z => target (finInr (e z)) * ψ (finInr (e z)))
          (fun i => target (finInr i) * ψ (finInr i)) (fun _ => rfl)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hnlt : ¬ (finInr (e z)).val < M := by dsimp only [finInr]; omega
        dsimp only [target, β]
        rw [dite_neg_any _ hnlt]
        have hidx : (⟨(finInr (e z)).val - M, by omega⟩ : Fin M) = e z := by
          apply Fin.ext; dsimp only [finInr]; omega
        rw [hidx, e.symm_apply_apply]
        by_cases hz : z ∈ Z <;> (simp [hz]; try ring)
      rw [hL_sum, hR_sum] at htarget_pos
      linarith
    have hα_acc_nn : 0 ≤ ∑ z : Assignment n, α z * accRect X_L Y_L z :=
      Finset.sum_nonneg fun z _ => mul_nonneg (hα_nn z) ((accSet_props hb z).1 _).1
    have hSβ_pos : 0 < ∑ z : Assignment n, β z := by
      have hnn : 0 ≤ ∑ z : Assignment n, β z := Finset.sum_nonneg fun z _ => hβ_nn z
      by_contra hnp
      have h0 : ∑ z : Assignment n, β z = 0 := le_antisymm (le_of_not_gt hnp) hnn
      have hβ0 : ∀ z, β z = 0 := fun z =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hβ_nn y)).mp h0 z (Finset.mem_univ z)
      have hsum0 : (∑ z : Assignment n, β z * accRect X_L Y_L z) = 0 :=
        Finset.sum_eq_zero fun z _ => by rw [hβ0 z, zero_mul]
      rw [hsum0, mul_zero] at hstrict
      linarith
    set Sβ : ℝ := ∑ z : Assignment n, β z
    let μ₀ : Assignment n → ℝ := fun z => β z / Sβ
    have hμ₀_nn : ∀ z, 0 ≤ μ₀ z := fun z => div_nonneg (hβ_nn z) hSβ_pos.le
    have hμ₀_sum : ∑ z : Assignment n, μ₀ z = 1 := by
      dsimp only [μ₀]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ (ne_of_gt hSβ_pos)
    have hμ₀_DL : τ ≤ liftedMass μ₀ (X_L ×ˢ Y_L) := by
      dsimp only [liftedMass, μ₀]
      have hpt : ∀ z : Assignment n, β z * τ ≤ β z * accSet (X_L ×ˢ Y_L) z := fun z => by
        by_cases hz : z ∈ Z
        · exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hz).2 (hβ_nn z)
        · have hβz : β z = 0 := by simp [β, hz]
          rw [hβz, zero_mul, zero_mul]
      calc τ = (∑ z : Assignment n, β z * τ) / Sβ := by
            rw [← Finset.sum_mul, mul_comm, mul_div_cancel_right₀ _ (ne_of_gt hSβ_pos)]
        _ ≤ (∑ z : Assignment n, β z * accSet (X_L ×ˢ Y_L) z) / Sβ :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ => hpt z) hSβ_pos.le
        _ = ∑ z : Assignment n, (β z / Sβ) * accSet (X_L ×ˢ Y_L) z := by
            rw [div_eq_mul_inv, Finset.sum_mul]
            exact Finset.sum_congr rfl fun z _ => by rw [div_eq_mul_inv]; ring
    obtain ⟨J₀, hJ₀w, hJ₀_ub, hJ₀_lb⟩ :=
      tr14_thm16_junta_for_liftedDist (d := d) hL hn hμ₀_nn hμ₀_sum X_L Y_L hμ₀_DL
    -- Coalesce `J₀` onto `allCubes n d` so every term's cube lies in `allCubes n d`:
    obtain ⟨_, _, hJc_mem, hJc_ev⟩ :=
      PNP.ConicalJuntaAndNonnegRankCore.coalesceConicalJunta_spec (d := d) J₀ hJ₀w
    let Jc := PNP.ConicalJuntaAndNonnegRankCore.coalesceConicalJunta (d := d) J₀
    have hβ_Jc_le : (∑ z : Assignment n, β z * Jc.eval z) ≤
        (1 - ε) * (∑ z : Assignment n, α z * Jc.eval z) := by
      dsimp only [ConicalJunta.eval]
      have hswap : ∀ γ : Assignment n → ℝ,
          (∑ z : Assignment n, γ z * listSum Jc.terms (fun t => t.weight * t.cube.ind ℝ z)) =
            listSum Jc.terms (fun t => t.weight * (∑ z : Assignment n, γ z * t.cube.ind ℝ z)) := by
        intro γ
        clear * -
        induction Jc.terms with
        | nil => simp
        | cons t ts ih =>
            simp only [listSum_cons, mul_add, Finset.sum_add_distrib, ih]
            congr 1
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => by ring
      rw [hswap β, hswap α, ← listSum_mul_left]
      refine listSum_le_listSum fun t ht => ?_
      have hc := hcube_ineq t.cube (hJc_mem t ht)
      calc t.weight * (∑ z : Assignment n, β z * t.cube.ind ℝ z)
          ≤ t.weight * ((1 - ε) * (∑ z : Assignment n, α z * t.cube.ind ℝ z)) :=
            mul_le_mul_of_nonneg_left hc (Jc.nonneg t ht)
        _ = (1 - ε) * (t.weight * (∑ z : Assignment n, α z * t.cube.ind ℝ z)) := by ring
    have hα_Jc_le : (1 - ε) * (∑ z : Assignment n, α z * Jc.eval z) ≤
        ∑ z : Assignment n, α z * accRect X_L Y_L z := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [hJc_ev z]
      calc (1 - ε) * (α z * J₀.eval z)
          = α z * ((1 - ε) * J₀.eval z) := by ring
        _ ≤ α z * accRect X_L Y_L z := mul_le_mul_of_nonneg_left (hJ₀_ub z) (hα_nn z)
    have hβ_Jc_ge : (1 - 3 * ε) * (∑ z : Assignment n, β z * accRect X_L Y_L z) ≤
        ∑ z : Assignment n, β z * Jc.eval z := by
      have hm := mul_le_mul_of_nonneg_left hJ₀_lb hSβ_pos.le
      have h1 : Sβ * ((1 - 3 * ε) * (∑ z : Assignment n, μ₀ z * accRect X_L Y_L z)) =
          (1 - 3 * ε) * (∑ z : Assignment n, β z * accRect X_L Y_L z) := by
        dsimp only [μ₀]
        rw [← mul_assoc, mul_comm Sβ (1 - 3 * ε), mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hSβ_pos)]
      have h2 : Sβ * (∑ z : Assignment n, μ₀ z * J₀.eval z) =
          ∑ z : Assignment n, β z * Jc.eval z := by
        dsimp only [μ₀]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← hJc_ev z, ← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hSβ_pos)]
      linarith
    linarith
  -- Extract nonnegative weights from `InCone ℝ W target` to build `J : ConicalJunta n ℝ`:
  obtain ⟨cs, hcs_nn, hcs_sum⟩ := (inCone_iff_exists_fin_weights W target).mp hInCone
  have hlenC : genCubes.length = (allCubes n d).length := List.length_map _
  have hC_le_W : (allCubes n d).length ≤ W.length := by
    dsimp only [W]
    rw [List.length_append, List.length_append, hlenC]
    omega
  let J : ConicalJunta n ℝ :=
    { terms := (List.finRange (allCubes n d).length).map fun i =>
        { weight := cs ⟨i.val, Nat.lt_of_lt_of_le i.isLt hC_le_W⟩
          cube := listAt (allCubes n d) i }
      nonneg := fun ct hct => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hct
        exact hcs_nn _ }
  -- Helper: evaluate `(listSum (List.finRange W.length) fun k => cs k • listAt W k)` at coordinate `p`:
  have hlistSum_apply : ∀ (ls : List (Fin W.length)) (p : Fin (M + M)),
      (listSum ls fun k => cs k • listAt W k) p =
        listSum ls fun k => cs k * (listAt W k p) := by
    intro ls p
    induction ls with
    | nil => simp
    | cons k ks ih => simp [listSum_cons, ih]
  refine ⟨J, ConicalJunta.width_le_of_all J d fun ct hct => ?_, fun z => ?_⟩
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hct
    exact allCubes_width_le (List.getElem_mem i.isLt)
  · -- Coordinate `finInl (e z)` gives `(1 - ε) * J.eval z + slack₁ = accRect X_L Y_L z`:
    have hcoordL := congrFun hcs_sum (finInl (e z))
    rw [hlistSum_apply] at hcoordL
    have hJeval : J.eval z = listSum (List.finRange (allCubes n d).length) fun i =>
        cs ⟨i.val, Nat.lt_of_lt_of_le i.isLt hC_le_W⟩ *
          (listAt (allCubes n d) i).ind ℝ z := by
      dsimp only [ConicalJunta.eval, J]
      rw [listSum_map]
    have hWL : listSum (List.finRange W.length) (fun k => cs k * listAt W k (finInl (e z))) =
        (1 - ε) * J.eval z +
          listSum ((List.finRange W.length).drop (allCubes n d).length)
            (fun k => cs k * listAt W k (finInl (e z))) := by
      conv_lhs => rw [← List.take_append_drop (allCubes n d).length (List.finRange W.length),
        listSum_append]
      congr 1
      rw [hJeval, ← listSum_mul_left]
      have htake : (List.finRange W.length).take (allCubes n d).length =
          (List.finRange (allCubes n d).length).map
            (fun i => (⟨i.val, Nat.lt_of_lt_of_le i.isLt hC_le_W⟩ : Fin W.length)) := by
        apply List.ext_getElem
        · simp [hC_le_W]
        · intro m hm1 hm2
          simp
      rw [htake, listSum_map]
      refine listSum_congr fun i _ => ?_
      have hget : listAt W ⟨i.val, Nat.lt_of_lt_of_le i.isLt hC_le_W⟩ =
          cubeGen (listAt (allCubes n d) i) := by
        dsimp only [listAt, W]
        rw [List.getElem_append_left (by rw [List.length_append, hlenC]; omega),
          List.getElem_append_left (by rw [hlenC]; exact i.isLt)]
        dsimp only [genCubes]
        exact List.getElem_map _
      rw [hget]
      have hlt : (finInl (e z)).val < M := (e z).isLt
      dsimp only [cubeGen]
      rw [dite_pos_any _ hlt]
      have hidx : (⟨(finInl (e z)).val, hlt⟩ : Fin M) = e z := Fin.ext rfl
      rw [hidx, e.symm_apply_apply]
      ring
    have hslackL_nn : 0 ≤ listSum ((List.finRange W.length).drop (allCubes n d).length)
        (fun k => cs k * listAt W k (finInl (e z))) := by
      refine listSum_nonneg fun k hk => ?_
      have hk_ge : (allCubes n d).length ≤ k.val := by
        obtain ⟨idx, _, hget⟩ := List.mem_iff_getElem.mp hk
        simp only [List.getElem_drop, List.getElem_finRange] at hget
        have hv : (allCubes n d).length + idx = k.val := congrArg Fin.val hget
        omega
      refine mul_nonneg (hcs_nn k) ?_
      dsimp only [listAt, W]
      by_cases hk2 : k.val < (genCubes ++ genSL).length
      · rw [List.getElem_append_left hk2,
          List.getElem_append_right (by rw [hlenC]; exact hk_ge)]
        dsimp only [genSL]
        rw [List.getElem_map]
        dsimp only [slackL]
        split_ifs <;> norm_num
      · rw [List.getElem_append_right (Nat.le_of_not_lt hk2)]
        dsimp only [genSR]
        rw [List.getElem_map]
        dsimp only [slackR]
        split_ifs <;> norm_num
    have htargetL : target (finInl (e z)) = accRect X_L Y_L z := by
      have hlt : (finInl (e z)).val < M := (e z).isLt
      dsimp only [target]
      rw [dite_pos_any _ hlt]
      have hidx : (⟨(finInl (e z)).val, hlt⟩ : Fin M) = e z := Fin.ext rfl
      rw [hidx, e.symm_apply_apply]
    rw [hWL, htargetL] at hcoordL
    have hub1 : (1 - ε) * J.eval z ≤ accRect X_L Y_L z := by linarith
    have hJ_nn : 0 ≤ J.eval z := J.eval_nonneg z
    have hub2 : (1 - 2 * ε) * J.eval z ≤ accRect X_L Y_L z :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) hJ_nn) hub1
    refine ⟨hub1, hub2, ?_⟩
    -- Coordinate `finInr (e z)` when `z ∈ Z`, trivial `< τ` bound when `z ∉ Z`:
    by_cases hz : z ∈ Z
    · have hcoordR := congrFun hcs_sum (finInr (e z))
      rw [hlistSum_apply] at hcoordR
      have hWR : listSum (List.finRange W.length) (fun k => cs k * listAt W k (finInr (e z))) =
          -J.eval z +
            listSum ((List.finRange W.length).drop (allCubes n d).length)
              (fun k => cs k * listAt W k (finInr (e z))) := by
        conv_lhs => rw [← List.take_append_drop (allCubes n d).length (List.finRange W.length),
          listSum_append]
        congr 1
        have hnegJ : -J.eval z = (-1 : ℝ) * J.eval z := by ring
        rw [hnegJ, hJeval, ← listSum_mul_left]
        have htake : (List.finRange W.length).take (allCubes n d).length =
            (List.finRange (allCubes n d).length).map
              (fun i => (⟨i.val, Nat.lt_of_lt_of_le i.isLt hC_le_W⟩ : Fin W.length)) := by
          apply List.ext_getElem
          · simp [hC_le_W]
          · intro m hm1 hm2
            simp
        rw [htake, listSum_map]
        refine listSum_congr fun i _ => ?_
        have hget : listAt W ⟨i.val, Nat.lt_of_lt_of_le i.isLt hC_le_W⟩ =
            cubeGen (listAt (allCubes n d) i) := by
          dsimp only [listAt, W]
          rw [List.getElem_append_left (by rw [List.length_append, hlenC]; omega),
            List.getElem_append_left (by rw [hlenC]; exact i.isLt)]
          dsimp only [genCubes]
          exact List.getElem_map _
        rw [hget]
        have hnlt : ¬ (finInr (e z)).val < M := by dsimp only [finInr]; omega
        dsimp only [cubeGen]
        rw [dite_neg_any _ hnlt]
        have hidx : (⟨(finInr (e z)).val - M, by omega⟩ : Fin M) = e z := by
          apply Fin.ext; dsimp only [finInr]; omega
        rw [hidx, e.symm_apply_apply, ite_of_pos hz]
        ring
      have hslackR_nn : 0 ≤ listSum ((List.finRange W.length).drop (allCubes n d).length)
          (fun k => cs k * listAt W k (finInr (e z))) := by
        refine listSum_nonneg fun k hk => ?_
        have hk_ge : (allCubes n d).length ≤ k.val := by
          obtain ⟨idx, _, hget⟩ := List.mem_iff_getElem.mp hk
          simp only [List.getElem_drop, List.getElem_finRange] at hget
          have hv : (allCubes n d).length + idx = k.val := congrArg Fin.val hget
          omega
        refine mul_nonneg (hcs_nn k) ?_
        dsimp only [listAt, W]
        by_cases hk2 : k.val < (genCubes ++ genSL).length
        · rw [List.getElem_append_left hk2,
            List.getElem_append_right (by rw [hlenC]; exact hk_ge)]
          dsimp only [genSL]
          rw [List.getElem_map]
          dsimp only [slackL]
          split_ifs <;> norm_num
        · rw [List.getElem_append_right (Nat.le_of_not_lt hk2)]
          dsimp only [genSR]
          rw [List.getElem_map]
          dsimp only [slackR]
          split_ifs <;> norm_num
      have htargetR : target (finInr (e z)) = -(1 - 3 * ε) * accRect X_L Y_L z := by
        have hnlt : ¬ (finInr (e z)).val < M := by dsimp only [finInr]; omega
        dsimp only [target]
        rw [dite_neg_any _ hnlt]
        have hidx : (⟨(finInr (e z)).val - M, by omega⟩ : Fin M) = e z := by
          apply Fin.ext; dsimp only [finInr]; omega
        rw [hidx, e.symm_apply_apply, ite_of_pos hz]
      rw [hWR, htargetR] at hcoordR
      have hlb_z : (1 - 3 * ε) * accRect X_L Y_L z ≤ J.eval z := by linarith
      have hacc_nn : 0 ≤ accRect X_L Y_L z := ((accSet_props hb z).1 _).1
      have h14 : accRect X_L Y_L z ≤ (1 + 4 * ε) * J.eval z := by
        have hprod : 1 ≤ (1 + 4 * ε) * (1 - 3 * ε) := by nlinarith
        calc accRect X_L Y_L z
            ≤ ((1 + 4 * ε) * (1 - 3 * ε)) * accRect X_L Y_L z :=
              le_mul_of_one_le_left hacc_nn hprod
          _ = (1 + 4 * ε) * ((1 - 3 * ε) * accRect X_L Y_L z) := by ring
          _ ≤ (1 + 4 * ε) * J.eval z := mul_le_mul_of_nonneg_left hlb_z (by linarith)
      have hτ_nn : 0 ≤ τ := by dsimp only [τ]; positivity
      linarith
    · have hlt_τ : accRect X_L Y_L z < τ := by
        by_contra hge
        exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_of_not_gt hge⟩)
      have h14_nn : 0 ≤ (1 + 4 * ε) * J.eval z := mul_nonneg (by linarith) hJ_nn
      linarith

/-- **`TR14-147` Theorem 1 at Canonical Block Length `b = ipBlockLen n = 200⌈log₂(n+2)⌉ + 800`
(`tr14_thm1_ip_junta_theorem`, `[GJ16-E5]`):**
For every `n d : Nat` and rectangle `X_L × Y_L ⊆ IPInput n (ipBlockLen n)²`, there exists a
width-`≤ d` nonnegative conical junta `J : ConicalJunta n ℝ` such that for all `z : Assignment n`:
`(1 - 2^{-(ipBlockLen n / 100)}) · J(z) ≤ acc_L(z)` and
`acc_L(z) ≤ (1 + 4 · 2^{-(ipBlockLen n / 100)}) · J(z) + 2^{-d · (ipBlockLen n / 20)}`. -/
theorem tr14_thm1_ip_junta_theorem (n d : Nat)
    (X_L Y_L : Finset (IPInput n (ipBlockLen n))) :
    ∃ J : ConicalJunta n ℝ,
      J.width ≤ d ∧
      (∀ z : Assignment n,
        (1 - ((2 : ℝ) ^ (ipBlockLen n / 100))⁻¹) * J.eval z ≤ accRect X_L Y_L z ∧
        accRect X_L Y_L z ≤
          (1 + 4 * ((2 : ℝ) ^ (ipBlockLen n / 100))⁻¹) * J.eval z +
            ((2 : ℝ) ^ (d * (ipBlockLen n / 20)))⁻¹) := by
  obtain ⟨hL4, hLpow⟩ := ipScale_bounds n
  obtain ⟨J, hJw, hJ⟩ := tr14_thm1_ip_junta_theorem_gen hL4 hLpow d X_L Y_L
  have h100 : ipBlockLen n / 100 = 2 * ipScale n := by
    dsimp only [ipBlockLen]; omega
  have hdiv20 : ipBlockLen n / 20 = 10 * ipScale n := by
    dsimp only [ipBlockLen]; omega
  have h20 : d * (ipBlockLen n / 20) = 10 * ipScale n * d := by
    rw [hdiv20]; ring
  refine ⟨J, hJw, fun z => ?_⟩
  obtain ⟨h1, _, h3⟩ := hJ z
  rw [h100, h20]
  exact ⟨h1, h3⟩

end PNP.GJ16IPBPackingLiftingCore
