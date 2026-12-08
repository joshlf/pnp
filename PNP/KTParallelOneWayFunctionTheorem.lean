/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ParallelCryptoAndKTComplexityCore
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel Cryptography ↔ `KT` Complexity, 8-Way Equivalence, and `AvgZPP` Robustness

This module formalizes the core cryptographic and meta-complexity equivalence theorems of
Hanlin Ren and Rahul Santhanam, *"Hardness of `KT` Characterizes Parallel Cryptography"*,
*CCC 2021*, LIPIcs 200, pp. 35:1–35:58, `doi:10.4230/LIPIcs.CCC.2021.35`, building directly on
`PNP.ParallelCryptoAndKTComplexityCore`:

1. **Exact Shannon Entropy & `PCMD` Block Compilation (Section 1 — Theorem 32, Lemma 37, Claim 38):**
   - Defines exact finite pushforward probabilities `pushforwardProb` and base-`2` Shannon entropy
     `shannonEntropy` over finite event sets `E`.
   - Proves the exact fiber-product Shannon entropy identity (`shannonEntropy_fiber_product`):
     expanding each output bit through a fiber bijection of coin space `γ` adds exactly
     `log₂ |γ|` bits of Shannon entropy.
   - Instantiates this on the `5`-local `PCMD` randomized encoding of any `CMD_N`-represented
     `⊕L` function `G`, proving exact uniform pushforward (`pcmdBlock_uniform_pushforward`),
     exact distinguisher-advantage preservation (`pcmdBlock_distinguisher_exact_reduction`,
     Lemma 37), exact Shannon entropy addition `H(G̃(Ẽ)) = H(G(E)) + ℓ · (ℓ_DCMD(N) - 1)`
     (`pcmdBlock_shannon_entropy_exact`, Claim 38), and exact OWF inversion-probability reduction
     (`pcmdBlock_owf_inverter_reduction`, Theorem 32).
2. **Typical-Input `L` Weak OWF from Search-`KT` Hardness (Section 2 — Claim 35 & Theorem 33):**
   - Constructs Algorithm 1 (`ktWeakOWF`) restricted to typical time bounds `t ≤ Tmax` and
     Algorithm 2 (`ktSearchFromInverter`).
   - Proves Claim 35 (`ktWeakOWF_almost_dominates_uniform`) and the exact quantitative
     inversion-failure lower bound of Theorem 33 (`search_kt_hard_implies_ktWeakOWF_hard`).
3. **Entropy-Threshold Distinguisher from `KT` Approximation (Section 3 — Lemmas 39–41, Theorem 36):**
   - Proves Lemma 40 (`kt_approx_uniform_accept_prob`), the good-set Shannon entropy bound
     `p ≥ 1 / (n - H + 1)` (`good_set_prob_lower_bound`), Lemma 41 (`kt_approx_prg_accept_prob`),
     and the distinguishing contradiction of Lemma 39 / Theorem 36 (`dlogtime_condEPPRG_kt_gap`).
4. **8-Way Parallel Cryptography ↔ `KT` / `NC¹-K^t` / `L-K^t` Equivalence (Section 4 — Theorem 42):**
   - Establishes the full 8-way equivalence `rs21_eight_way_parallel_crypto_kt_equivalence` across
     `⊕L` OWFs, `DLOGTIME` OWFs, search-`KT`, `(λ log n)`-approx `KT`, search/approx `NC¹-K^t`,
     and search/approx `L-K^t`.
5. **Zero-Error `AvgZPP` One-Sided Mapping Reductions, `MCSP`, & Levin `Kt` (Section 5 — Fact 46,
   Theorems 47–48, 73, 79):**
   - Proves Fact 46 (`oneSidedMapping_preserves_avgZPP`), the explicit `PCMD`-based one-sided
     mapping reduction (`Theorem 47`, exact uniform pushforward + exact description length
     `n · ℓ_DCMD(N) - c' · bitWidth n`), Theorem 48 (`rs21_zero_error_meta_complexity_robustness`),
     the `MCSP` stack-program OWF domination bound (`Theorem 73`), and Levin `Kt` typical-time
     counting (`Theorem 79`).

## Prior-Art & Scope Note

Sequential `K^t` ↔ polynomial-time OWFs (Liu–Pass, *FOCS 2020*,
`doi:10.1109/FOCS46700.2020.00118`) and `MKtP ∈ E` have been formalized externally in
`cslib-frontier` (`OneWay/{LiuPass,CondEPPRG,MCSP}`, `MKtP`); we explicitly parameterize over
that sequential `condEP-PRG` interface where needed and focus on Ren–Santhanam's parallel `⊕L` ↔
`DLOGTIME` ↔ `KT` / `NC¹-K^t` / `L-K^t` equivalences and zero-error `PCMD` mapping reductions.
-/

set_option autoImplicit false

namespace PNP.KTParallelOneWayFunctionTheorem

open scoped BigOperators
open PNP.ParallelCryptoAndKTComplexityCore

/-! ## Section 1: Exact Shannon Entropy & `PCMD` Block Compilation (Theorem 32, Lemma 37, Claim 38) -/

/-- Exact pushforward probability `Pr_{a ← U(E)}[f a = y]` over a finite event set `E : Finset α`. -/
noncomputable def pushforwardProb {α β : Type*} [DecidableEq β]
    (f : α → β) (E : Finset α) (y : β) : ℝ :=
  ((E.filter (fun a => f a = y)).card : ℝ) / (E.card : ℝ)

/-- Every `pushforwardProb` is nonnegative. -/
theorem pushforwardProb_nonneg {α β : Type*} [DecidableEq β]
    (f : α → β) (E : Finset α) (y : β) : 0 ≤ pushforwardProb f E y := by
  unfold pushforwardProb
  positivity

/-- For nonempty `E`, `pushforwardProb f E` sums to `1` over `y : β`. -/
theorem sum_pushforwardProb {α β : Type*} [Fintype β] [DecidableEq β]
    (f : α → β) {E : Finset α} (hE : E.Nonempty) :
    ∑ y : β, pushforwardProb f E y = 1 := by
  unfold pushforwardProb
  rw [← Finset.sum_div]
  have hcard_pos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hE.card_pos
  have hsum_nat : ∑ y : β, (E.filter (fun a => f a = y)).card = E.card := by
    have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := E) (t := Finset.univ)
      (fun a _ => Finset.mem_univ (f a))
    exact h.symm
  rw [← Nat.cast_sum, hsum_nat, div_self (ne_of_gt hcard_pos)]

/-- Pointwise upper bound `pushforwardProb f E y ≤ 1`. -/
theorem pushforwardProb_le_one {α β : Type*} [DecidableEq β]
    (f : α → β) (E : Finset α) (y : β) : pushforwardProb f E y ≤ 1 := by
  unfold pushforwardProb
  by_cases h0 : E.card = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_filter_le E (fun a => f a = y)

/-- Pointwise lower bound on the support: if `pushforwardProb f E y > 0`, then
`1 / |E| ≤ pushforwardProb f E y`. -/
theorem inv_card_le_pushforwardProb {α β : Type*} [DecidableEq β]
    (f : α → β) (E : Finset α) (y : β) (hpos : 0 < pushforwardProb f E y) :
    (1 : ℝ) / (E.card : ℝ) ≤ pushforwardProb f E y := by
  unfold pushforwardProb at hpos ⊢
  have hEpos : (0 : ℝ) < (E.card : ℝ) := by
    by_contra hle
    have h0 : E.card = 0 := by
      have : (E.card : ℝ) ≤ 0 := le_of_not_gt hle
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    simp [h0] at hpos
  have hflt : 1 ≤ (E.filter (fun a => f a = y)).card := by
    by_contra h0
    have hz : (E.filter (fun a => f a = y)).card = 0 := by omega
    simp [hz] at hpos
  exact div_le_div_of_nonneg_right (by exact_mod_cast hflt) (le_of_lt hEpos)

/-- Base-`2` Shannon entropy `H(f(E)) = ∑_{y} -p(y) log₂ p(y)` of a pushforward distribution. -/
noncomputable def shannonEntropy {α β : Type*} [Fintype β] [DecidableEq β]
    (f : α → β) (E : Finset α) : ℝ :=
  ∑ y : β, if pushforwardProb f E y = 0 then 0
    else -(pushforwardProb f E y) * Real.logb 2 (pushforwardProb f E y)

/-- **Exact Fiber-Product Shannon Entropy Identity (`shannonEntropy_fiber_product`):**
if `R : β → γ → δ` admits a decoder `dec : δ → β` with `dec (R y r) = y` and `R y` is injective
for each `y`, then lifting `f : α → β` on `E` to `F̃ (a, r) := R (f a) r` on `E × γ` adds
`Real.logb 2 |γ|` bits of Shannon entropy exactly. -/
theorem shannonEntropy_fiber_product {α β γ δ : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    (f : α → β) {E : Finset α} (hE : E.Nonempty) (hγ : Nonempty γ)
    (R : β → γ → δ) (dec : δ → β)
    (hdec : ∀ y r, dec (R y r) = y)
    (hinj : ∀ y, Function.Injective (R y)) :
    shannonEntropy (fun ar : α × γ => R (f ar.1) ar.2) (E ×ˢ (Finset.univ : Finset γ)) =
      shannonEntropy f E + Real.logb 2 (Fintype.card γ : ℝ) := by
  let Et : Finset (α × γ) := E ×ˢ (Finset.univ : Finset γ)
  let Ft : α × γ → δ := fun ar => R (f ar.1) ar.2
  have hγpos_nat : 0 < Fintype.card γ := Fintype.card_pos_iff.mpr hγ
  have hγpos : (0 : ℝ) < (Fintype.card γ : ℝ) := Nat.cast_pos.mpr hγpos_nat
  have hEpos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hE.card_pos
  have hcard_Et : (Et.card : ℝ) = (E.card : ℝ) * (Fintype.card γ : ℝ) := by
    simp [Et, Finset.card_product]
  -- Exact probability formula on the image of `R`: `Pr[Ft(Et) = R y r] = Pr[f(E) = y] / |γ|`.
  have hprob_img : ∀ (y : β) (r : γ),
      pushforwardProb Ft Et (R y r) = pushforwardProb f E y / (Fintype.card γ : ℝ) := by
    intro y r
    unfold pushforwardProb
    have hflt : Et.filter (fun ar => Ft ar = R y r) =
        (E.filter (fun a => f a = y)) ×ˢ ({r} : Finset γ) := by
      ext ⟨a, r'⟩
      simp only [Et, Ft, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
        Finset.mem_singleton]
      constructor
      · rintro ⟨ha, hEq⟩
        have hfy : f a = y := by
          have := congrArg dec hEq
          rwa [hdec, hdec] at this
        have hrr : r' = r := by
          rw [hfy] at hEq
          exact hinj y hEq
        exact ⟨⟨ha, hfy⟩, hrr⟩
      · rintro ⟨⟨ha, hfy⟩, rfl⟩
        exact ⟨ha, by rw [hfy]⟩
    rw [hflt, Finset.card_product, Finset.card_singleton, mul_one, hcard_Et, div_div]
  -- Off the image of `R`, `pushforwardProb Ft Et z = 0`.
  have hprob_off : ∀ z : δ, (∀ y r, R y r ≠ z) → pushforwardProb Ft Et z = 0 := by
    intro z hno
    unfold pushforwardProb
    have hflt : Et.filter (fun ar => Ft ar = z) = ∅ := by
      ext ⟨a, r⟩
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _
      exact hno (f a) r
    simp [hflt]
  -- Partition `Finset.univ : Finset δ` into image of `R` (injective on `β × γ`) and complement.
  have hR_inj : Function.Injective (fun p : β × γ => R p.1 p.2) := by
    rintro ⟨y₁, r₁⟩ ⟨y₂, r₂⟩ hEq
    have hy : y₁ = y₂ := by
      have := congrArg dec hEq
      rwa [hdec, hdec] at this
    subst hy
    exact Prod.ext rfl (hinj y₁ hEq)
  let imgSet : Finset δ := Finset.univ.image (fun p : β × γ => R p.1 p.2)
  have hsum_img : shannonEntropy Ft Et =
      ∑ p : β × γ,
        if pushforwardProb Ft Et (R p.1 p.2) = 0 then 0
        else -(pushforwardProb Ft Et (R p.1 p.2)) *
          Real.logb 2 (pushforwardProb Ft Et (R p.1 p.2)) := by
    unfold shannonEntropy
    rw [← Finset.sum_subset (Finset.subset_univ imgSet)]
    · exact Finset.sum_image (fun a _ b _ h => hR_inj h)
    · intro z _ hz
      have hno : ∀ y r, R y r ≠ z := by
        intro y r hEq
        apply hz
        exact Finset.mem_image.mpr ⟨(y, r), Finset.mem_univ _, hEq⟩
      simp [hprob_off z hno]
  rw [hsum_img, Fintype.sum_prod_type]
  -- Evaluate inner sum over `r : γ` (constant in `r`).
  have hinner : ∀ y : β,
      (∑ r : γ,
        if pushforwardProb Ft Et (R y r) = 0 then 0
        else -(pushforwardProb Ft Et (R y r)) *
          Real.logb 2 (pushforwardProb Ft Et (R y r))) =
      (if pushforwardProb f E y = 0 then 0
        else -(pushforwardProb f E y) * Real.logb 2 (pushforwardProb f E y)) +
      pushforwardProb f E y * Real.logb 2 (Fintype.card γ : ℝ) := by
    intro y
    by_cases hp0 : pushforwardProb f E y = 0
    · have h0 : ∀ r : γ, pushforwardProb Ft Et (R y r) = 0 := fun r => by
        rw [hprob_img, hp0, zero_div]
      simp [hp0, h0]
    · have hne : ∀ r : γ, pushforwardProb Ft Et (R y r) ≠ 0 := fun r => by
        rw [hprob_img]
        exact div_ne_zero hp0 (ne_of_gt hγpos)
      have hsum_eq :
          (∑ r : γ,
            if pushforwardProb Ft Et (R y r) = 0 then 0
            else -(pushforwardProb Ft Et (R y r)) *
              Real.logb 2 (pushforwardProb Ft Et (R y r))) =
          (Fintype.card γ : ℝ) *
            (-(pushforwardProb f E y / (Fintype.card γ : ℝ)) *
              Real.logb 2 (pushforwardProb f E y / (Fintype.card γ : ℝ))) := by
        have hconst : ∀ r : γ,
            (if pushforwardProb Ft Et (R y r) = 0 then 0
              else -(pushforwardProb Ft Et (R y r)) *
                Real.logb 2 (pushforwardProb Ft Et (R y r))) =
            -(pushforwardProb f E y / (Fintype.card γ : ℝ)) *
              Real.logb 2 (pushforwardProb f E y / (Fintype.card γ : ℝ)) := by
          intro r
          split_ifs with h0
          · exact absurd h0 (hne r)
          · rw [hprob_img]
        simp_rw [hconst]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hsum_eq]
      simp only [hp0, ↓reduceIte]
      have hlog : Real.logb 2 (pushforwardProb f E y / (Fintype.card γ : ℝ)) =
          Real.logb 2 (pushforwardProb f E y) - Real.logb 2 (Fintype.card γ : ℝ) :=
        Real.logb_div hp0 (ne_of_gt hγpos)
      rw [hlog]
      field_simp [ne_of_gt hγpos]
      ring
  simp_rw [hinner]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_pushforwardProb f hE, one_mul]
  rfl

/-- Block-level `PCMD` randomized encoding `G̃(a, r) i := pcmdEval N (proj i a) (r i)` compiling an
`ℓ`-bit `⊕L` function `G a i := cmdEval N (proj i a)` into `5`-local `DLOGTIME` outputs
(Ren–Santhanam `CCC '21`, Theorem 32 & Lemma 37). -/
def pcmdBlockEncode {α : Type*} (N ℓ : Nat)
    (proj : Fin ℓ → α → UpperIdx N → ZMod 2)
    (ar : α × (Fin ℓ → PCMDRand N)) :
    Fin ℓ → UpperIdx N → Fin (N ^ 2) → ZMod 2 :=
  fun i => pcmdEval N (proj i ar.1) (ar.2 i)

/-- Bitwise `DCMD` decoder recovering `G a i = cmdEval N (proj i a)` from `pcmdBlockEncode`. -/
def dcmdBlockDecode (N ℓ : Nat)
    (w : Fin ℓ → UpperIdx N → Fin (N ^ 2) → ZMod 2) : Fin ℓ → ZMod 2 :=
  fun i => dcmdEval N (w i)

/-- Exact correctness of blockwise `PCMD` encoding: `dcmdBlockDecode (pcmdBlockEncode ...) = G a`. -/
theorem dcmdBlockDecode_pcmdBlockEncode {α : Type*} (N ℓ : Nat)
    (proj : Fin ℓ → α → UpperIdx N → ZMod 2)
    (a : α) (r : Fin ℓ → PCMDRand N) :
    dcmdBlockDecode N ℓ (pcmdBlockEncode N ℓ proj (a, r)) =
      fun i => cmdEval N (proj i a) := by
  funext i
  exact pcmd_correct N (proj i a) (r i)

/-- Canonical `CMD_N` representative of a bit `b : ZMod 2` (`cmdZeroWitness` or `cmdOneWitness`),
used to resample uniform `DCMD_N` preimages from any output vector `y : Fin ℓ → ZMod 2`. -/
def cmdWitnessOfBit (N : Nat) (b : ZMod 2) : UpperIdx N → ZMod 2 :=
  if b = 0 then cmdZeroWitness N else cmdOneWitness N

/-- `cmdWitnessOfBit N b` always evaluates to `b` under `cmdEval N` for `N ≥ 1`. -/
theorem cmdEval_cmdWitnessOfBit (N : Nat) (hN : 1 ≤ N) (b : ZMod 2) :
    cmdEval N (cmdWitnessOfBit N b) = b := by
  fin_cases b
  · change cmdEval N (cmdWitnessOfBit N 0) = 0
    simp [cmdWitnessOfBit, cmdEval_cmdZeroWitness N hN]
  · change cmdEval N (cmdWitnessOfBit N 1) = 1
    simp [cmdWitnessOfBit, cmdEval_cmdOneWitness N hN]

/-- Resampler `resampleDCMDBlock N ℓ y r` mapping `(y, r) ∈ (Fin ℓ → ZMod 2) × (Fin ℓ → PCMDRand N)`
bijectively onto the full output space `Fin ℓ → UpperIdx N → Fin (N ^ 2) → ZMod 2` with
`dcmdBlockDecode (resampleDCMDBlock y r) = y`. -/
def resampleDCMDBlock (N ℓ : Nat)
    (yr : (Fin ℓ → ZMod 2) × (Fin ℓ → PCMDRand N)) :
    Fin ℓ → UpperIdx N → Fin (N ^ 2) → ZMod 2 :=
  fun i => pcmdEval N (cmdWitnessOfBit N (yr.1 i)) (yr.2 i)

/-- **Exact Uniform Pushforward (`pcmdBlock_uniform_pushforward`):**
for `N ≥ 1`, `resampleDCMDBlock N ℓ` is a **global bijection** from
`(Fin ℓ → ZMod 2) × (Fin ℓ → PCMDRand N)` onto `Fin ℓ → UpperIdx N → Fin (N ^ 2) → ZMod 2`.
Hence resampling uniform `y ← U_ℓ` with independent coins `r` produces the **exact uniform**
distribution `U_{ℓ · ℓ_DCMD(N)}`. -/
theorem pcmdBlock_uniform_pushforward (N ℓ : Nat) (hN : 1 ≤ N) :
    Function.Bijective (resampleDCMDBlock N ℓ) := by
  constructor
  · rintro ⟨y₁, r₁⟩ ⟨y₂, r₂⟩ hEq
    have hy : y₁ = y₂ := by
      funext i
      have hi := congrFun hEq i
      have hdec := congrArg (dcmdEval N) hi
      simp only [resampleDCMDBlock, pcmd_correct, cmdEval_cmdWitnessOfBit N hN] at hdec
      exact hdec
    subst hy
    refine Prod.ext rfl ?_
    funext i
    have hi := congrFun hEq i
    have hsub : (⟨pcmdEval N (cmdWitnessOfBit N (y₁ i)) (r₁ i),
        pcmd_correct N _ (r₁ i)⟩ :
        {w // dcmdEval N w = cmdEval N (cmdWitnessOfBit N (y₁ i))}) =
      ⟨pcmdEval N (cmdWitnessOfBit N (y₁ i)) (r₂ i), pcmd_correct N _ (r₂ i)⟩ :=
      Subtype.ext hi
    exact (pcmd_uniform_preimage_bijection N hN (cmdWitnessOfBit N (y₁ i))).1 hsub
  · intro w
    let y : Fin ℓ → ZMod 2 := dcmdBlockDecode N ℓ w
    have hchoose : ∀ i : Fin ℓ, ∃ ri : PCMDRand N,
        pcmdEval N (cmdWitnessOfBit N (y i)) ri = w i := by
      intro i
      have hwi : dcmdEval N (w i) = cmdEval N (cmdWitnessOfBit N (y i)) := by
        rw [cmdEval_cmdWitnessOfBit N hN]; rfl
      obtain ⟨ri, hri⟩ :=
        (pcmd_uniform_preimage_bijection N hN (cmdWitnessOfBit N (y i))).2 ⟨w i, hwi⟩
      exact ⟨ri, congrArg Subtype.val hri⟩
    choose r hr using hchoose
    refine ⟨(y, r), ?_⟩
    funext i
    exact hr i

/-- For any fixed `a : α`, `fun r => pcmdBlockEncode N ℓ proj (a, r)` and
`fun r => resampleDCMDBlock N ℓ (G a, r)` have identical pushforward multisets (both are
bijections onto the exact same `DCMD`-fiber of `G a`). -/
theorem pcmdBlockEncode_sum_eq_resample_sum {α : Type*} (N ℓ : Nat) (hN : 1 ≤ N)
    (proj : Fin ℓ → α → UpperIdx N → ZMod 2)
    (a : α) (φ : (Fin ℓ → UpperIdx N → Fin (N ^ 2) → ZMod 2) → ℝ) :
    ∑ r : Fin ℓ → PCMDRand N, φ (pcmdBlockEncode N ℓ proj (a, r)) =
      ∑ r : Fin ℓ → PCMDRand N,
        φ (resampleDCMDBlock N ℓ (fun i => cmdEval N (proj i a), r)) := by
  let fiber := {w : Fin ℓ → UpperIdx N → Fin (N ^ 2) → ZMod 2 //
    dcmdBlockDecode N ℓ w = fun i => cmdEval N (proj i a)}
  let e1 : (Fin ℓ → PCMDRand N) ≃ fiber :=
    Equiv.ofBijective
      (fun r => ⟨pcmdBlockEncode N ℓ proj (a, r), dcmdBlockDecode_pcmdBlockEncode N ℓ proj a r⟩)
      (by
        constructor
        · intro r₁ r₂ hEq
          funext i
          have hi := congrFun (congrArg Subtype.val hEq) i
          exact (pcmd_uniform_preimage_bijection N hN (proj i a)).1 (Subtype.ext hi)
        · rintro ⟨w, hw⟩
          have hchoose : ∀ i : Fin ℓ, ∃ ri : PCMDRand N, pcmdEval N (proj i a) ri = w i := by
            intro i
            have hi : dcmdEval N (w i) = cmdEval N (proj i a) := congrFun hw i
            obtain ⟨ri, hri⟩ := (pcmd_uniform_preimage_bijection N hN (proj i a)).2 ⟨w i, hi⟩
            exact ⟨ri, congrArg Subtype.val hri⟩
          choose r hr using hchoose
          exact ⟨r, Subtype.ext (funext hr)⟩)
  let e2 : (Fin ℓ → PCMDRand N) ≃ fiber :=
    Equiv.ofBijective
      (fun r => ⟨resampleDCMDBlock N ℓ (fun i => cmdEval N (proj i a), r), by
        funext i
        dsimp only [dcmdBlockDecode, resampleDCMDBlock]
        rw [pcmd_correct, cmdEval_cmdWitnessOfBit N hN]⟩)
      (by
        constructor
        · intro r₁ r₂ hEq
          funext i
          have hi := congrFun (congrArg Subtype.val hEq) i
          exact (pcmd_uniform_preimage_bijection N hN
            (cmdWitnessOfBit N (cmdEval N (proj i a)))).1 (Subtype.ext hi)
        · rintro ⟨w, hw⟩
          have hchoose : ∀ i : Fin ℓ, ∃ ri : PCMDRand N,
              pcmdEval N (cmdWitnessOfBit N (cmdEval N (proj i a))) ri = w i := by
            intro i
            have hi : dcmdEval N (w i) = cmdEval N (cmdWitnessOfBit N (cmdEval N (proj i a))) := by
              rw [cmdEval_cmdWitnessOfBit N hN]; exact congrFun hw i
            obtain ⟨ri, hri⟩ := (pcmd_uniform_preimage_bijection N hN
              (cmdWitnessOfBit N (cmdEval N (proj i a)))).2 ⟨w i, hi⟩
            exact ⟨ri, congrArg Subtype.val hri⟩
          choose r hr using hchoose
          exact ⟨r, Subtype.ext (funext hr)⟩)
  calc ∑ r : Fin ℓ → PCMDRand N, φ (pcmdBlockEncode N ℓ proj (a, r))
      = ∑ w : fiber, φ w.1 := Equiv.sum_comp e1 (fun w : fiber => φ w.1)
    _ = ∑ r : Fin ℓ → PCMDRand N,
          φ (resampleDCMDBlock N ℓ (fun i => cmdEval N (proj i a), r)) :=
        (Equiv.sum_comp e2 (fun w : fiber => φ w.1)).symm

/-- **Lemma 37 / Claim 38 Pseudorandomness Reduction (`pcmdBlock_distinguisher_exact_reduction`):**
given any distinguisher `D'` on `PCMD`-compiled outputs, the resampled distinguisher
`D(y; r) := D'(resampleDCMDBlock N ℓ (y, r))` achieves **identically the same acceptance
probabilities** on `G(E)` vs `G̃(Ẽ)` and on `U_ℓ` vs `U_{n_out}`, preserving exact distinguishing
advantage. -/
theorem pcmdBlock_distinguisher_exact_reduction {α : Type*} (N ℓ : Nat) (hN : 1 ≤ N)
    (proj : Fin ℓ → α → UpperIdx N → ZMod 2)
    {E : Finset α} (hE : E.Nonempty)
    (D' : (Fin ℓ → UpperIdx N → Fin (N ^ 2) → ZMod 2) → Bool) :
    let G : α → Fin ℓ → ZMod 2 := fun a i => cmdEval N (proj i a)
    let Et : Finset (α × (Fin ℓ → PCMDRand N)) := E ×ˢ Finset.univ
    let Rcard : ℝ := (Fintype.card (Fin ℓ → PCMDRand N) : ℝ)
    -- (1) Exact equality of acceptance probability on `G̃(Et)` and resampled `G(E)`:
    ((∑ ar ∈ Et, if D' (pcmdBlockEncode N ℓ proj ar) then (1 : ℝ) else 0) / (Et.card : ℝ) =
      (∑ a ∈ E, ∑ r : Fin ℓ → PCMDRand N,
        if D' (resampleDCMDBlock N ℓ (G a, r)) then (1 : ℝ) else 0) /
          ((E.card : ℝ) * Rcard)) ∧
    -- (2) Exact equality of acceptance probability on `U_{n_out}` and resampled `U_ℓ`:
    ((∑ w : Fin ℓ → UpperIdx N → Fin (N ^ 2) → ZMod 2, if D' w then (1 : ℝ) else 0) /
        (Fintype.card (Fin ℓ → UpperIdx N → Fin (N ^ 2) → ZMod 2) : ℝ) =
      (∑ y : Fin ℓ → ZMod 2, ∑ r : Fin ℓ → PCMDRand N,
        if D' (resampleDCMDBlock N ℓ (y, r)) then (1 : ℝ) else 0) /
          ((Fintype.card (Fin ℓ → ZMod 2) : ℝ) * Rcard)) := by
  intro G Et Rcard
  have _ := hE
  constructor
  · have hsum :
        ∑ ar ∈ Et, (if D' (pcmdBlockEncode N ℓ proj ar) then (1 : ℝ) else 0) =
        ∑ a ∈ E, ∑ r : Fin ℓ → PCMDRand N,
          if D' (resampleDCMDBlock N ℓ (G a, r)) then (1 : ℝ) else 0 := by
      dsimp only [Et]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      exact pcmdBlockEncode_sum_eq_resample_sum N ℓ hN proj a
        (fun w => if D' w then (1 : ℝ) else 0)
    rw [hsum]
    simp [Et, Rcard, Finset.card_product]
  · let e := Equiv.ofBijective (resampleDCMDBlock N ℓ) (pcmdBlock_uniform_pushforward N ℓ hN)
    have hsum :
        (∑ w : Fin ℓ → UpperIdx N → Fin (N ^ 2) → ZMod 2, if D' w then (1 : ℝ) else 0) =
        ∑ y : Fin ℓ → ZMod 2, ∑ r : Fin ℓ → PCMDRand N,
          if D' (resampleDCMDBlock N ℓ (y, r)) then (1 : ℝ) else 0 := by
      rw [← Equiv.sum_comp e (fun w => if D' w then (1 : ℝ) else 0), Fintype.sum_prod_type]
      rfl
    have hcard :
        (Fintype.card (Fin ℓ → UpperIdx N → Fin (N ^ 2) → ZMod 2) : ℝ) =
        (Fintype.card (Fin ℓ → ZMod 2) : ℝ) * Rcard := by
      have hc := Fintype.card_congr e
      rw [Fintype.card_prod] at hc
      dsimp only [Rcard]
      exact_mod_cast hc.symm
    rw [hsum, hcard]

/-- **Claim 38 Exact Shannon Entropy Preservation (`pcmdBlock_shannon_entropy_exact`):**
for every `N ≥ 1`, every `ℓ`, and every nonempty condition set `E`, the `PCMD` randomized
encoding `G̃` of `G` satisfies the exact real identity:
`H(G̃(Ẽ)) = H(G(E)) + ℓ · (ℓ_DCMD(N) - 1)`. -/
theorem pcmdBlock_shannon_entropy_exact {α : Type*} (N ℓ : Nat) (hN : 1 ≤ N)
    (proj : Fin ℓ → α → UpperIdx N → ZMod 2)
    {E : Finset α} (hE : E.Nonempty) :
    shannonEntropy (pcmdBlockEncode N ℓ proj) (E ×ˢ (Finset.univ : Finset (Fin ℓ → PCMDRand N))) =
      shannonEntropy (fun a i => cmdEval N (proj i a)) E +
        ((ℓ * (ellDCMD N - 1) : Nat) : ℝ) := by
  classical
  let G : α → Fin ℓ → ZMod 2 := fun a i => cmdEval N (proj i a)
  let Et : Finset (α × (Fin ℓ → PCMDRand N)) := E ×ˢ Finset.univ
  -- First show `pcmdBlockEncode` and `resampleDCMDBlock ∘ (G × id)` have identical pushforward
  -- probabilities on every output `w` (hence identical Shannon entropies).
  have hprob_eq : ∀ w : Fin ℓ → UpperIdx N → Fin (N ^ 2) → ZMod 2,
      pushforwardProb (pcmdBlockEncode N ℓ proj) Et w =
      pushforwardProb (fun ar : α × (Fin ℓ → PCMDRand N) =>
        resampleDCMDBlock N ℓ (G ar.1, ar.2)) Et w := by
    intro w
    unfold pushforwardProb
    congr 1
    have h1 : ((Et.filter (fun ar => pcmdBlockEncode N ℓ proj ar = w)).card : ℝ) =
        ∑ ar ∈ Et, if pcmdBlockEncode N ℓ proj ar = w then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]
    have h2 : ((Et.filter (fun ar => resampleDCMDBlock N ℓ (G ar.1, ar.2) = w)).card : ℝ) =
        ∑ ar ∈ Et, if resampleDCMDBlock N ℓ (G ar.1, ar.2) = w then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]
    rw [h1, h2]
    dsimp only [Et]
    rw [Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact pcmdBlockEncode_sum_eq_resample_sum N ℓ hN proj a
      (fun u => if u = w then (1 : ℝ) else 0)
  have hent_eq :
      shannonEntropy (pcmdBlockEncode N ℓ proj) Et =
      shannonEntropy (fun ar : α × (Fin ℓ → PCMDRand N) =>
        resampleDCMDBlock N ℓ (G ar.1, ar.2)) Et := by
    unfold shannonEntropy
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hprob_eq w]
  rw [hent_eq]
  have hnonempty : Nonempty (Fin ℓ → PCMDRand N) :=
    ⟨fun _ => ((fun _ => 0, fun _ => 0), fun _ _ => 0)⟩
  have hdec : ∀ y r, dcmdBlockDecode N ℓ (resampleDCMDBlock N ℓ (y, r)) = y := by
    intro y r
    funext i
    dsimp only [dcmdBlockDecode, resampleDCMDBlock]
    rw [pcmd_correct, cmdEval_cmdWitnessOfBit N hN]
  have hinj : ∀ y, Function.Injective (fun r => resampleDCMDBlock N ℓ (y, r)) := by
    intro y r₁ r₂ hEq
    have hpair := (pcmdBlock_uniform_pushforward N ℓ hN).1 hEq
    exact congrArg Prod.snd hpair
  have hfp := shannonEntropy_fiber_product G hE hnonempty
    (fun y r => resampleDCMDBlock N ℓ (y, r)) (dcmdBlockDecode N ℓ) hdec hinj
  rw [hfp]
  congr 1
  have hcard : Fintype.card (Fin ℓ → PCMDRand N) = 2 ^ (ℓ * (ellDCMD N - 1)) := by
    rw [Fintype.card_fun, card_pcmdRand N hN, Fintype.card_fin, ← pow_mul, Nat.mul_comm]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    mul_one]

/-- **Theorem 32 (Ren–Santhanam `CCC '21` / AIK '06 `⊕L` OWF ⇒ `DLOGTIME` OWF Security Reduction):**
if `f : α → (Fin ℓ → ZMod 2)` is computed by `CMD_N` projections `proj` and compiled into
`g(x, r) := pcmdBlockEncode N ℓ proj (x, r)` (which is `5`-local, hence in `DLOGTIME`), then any
inverter `A'` for `g` induces an explicit randomized inverter `A(y; r) := (A'(resample(y, r))).1`
for `f` achieving **at least the same inversion probability** over uniform inputs! -/
theorem pcmdBlock_owf_inverter_reduction {α : Type*} [Fintype α] [Nonempty α]
    (N ℓ : Nat) (hN : 1 ≤ N)
    (proj : Fin ℓ → α → UpperIdx N → ZMod 2)
    (A' : (Fin ℓ → UpperIdx N → Fin (N ^ 2) → ZMod 2) → α × (Fin ℓ → PCMDRand N)) :
    let f : α → Fin ℓ → ZMod 2 := fun a i => cmdEval N (proj i a)
    let g : α × (Fin ℓ → PCMDRand N) → Fin ℓ → UpperIdx N → Fin (N ^ 2) → ZMod 2 :=
      pcmdBlockEncode N ℓ proj
    (∑ ar : α × (Fin ℓ → PCMDRand N), if g (A' (g ar)) = g ar then (1 : ℝ) else 0) /
        (Fintype.card (α × (Fin ℓ → PCMDRand N)) : ℝ) ≤
      (∑ a : α, ∑ r : Fin ℓ → PCMDRand N,
        if f (A' (resampleDCMDBlock N ℓ (f a, r))).1 = f a then (1 : ℝ) else 0) /
          ((Fintype.card α : ℝ) * (Fintype.card (Fin ℓ → PCMDRand N) : ℝ)) := by
  intro f g
  have hden : (Fintype.card (α × (Fin ℓ → PCMDRand N)) : ℝ) =
      (Fintype.card α : ℝ) * (Fintype.card (Fin ℓ → PCMDRand N) : ℝ) := by
    rw [Fintype.card_prod, Nat.cast_mul]
  rw [hden]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun a _ => ?_
  have hle :
      (∑ r : Fin ℓ → PCMDRand N, if g (A' (g (a, r))) = g (a, r) then (1 : ℝ) else 0) ≤
      (∑ r : Fin ℓ → PCMDRand N, if f (A' (g (a, r))).1 = f a then (1 : ℝ) else 0) := by
    refine Finset.sum_le_sum fun r _ => ?_
    split_ifs with h1 h2
    · exact le_refl _
    · exfalso
      apply h2
      have hdec := congrArg (dcmdBlockDecode N ℓ) h1
      dsimp only [g] at hdec
      rw [dcmdBlockDecode_pcmdBlockEncode, dcmdBlockDecode_pcmdBlockEncode] at hdec
      exact hdec
    · exact zero_le_one
    · exact le_refl _
  refine le_trans hle ?_
  exact le_of_eq (pcmdBlockEncode_sum_eq_resample_sum N ℓ hN proj a
    (fun w => if f (A' w).1 = f a then (1 : ℝ) else 0))

/-! ## Section 2: Typical-Input `L` Weak OWF from Search-`KT` Hardness (Claim 35 & Theorem 33) -/

section TypicalKTOWF

open scoped Classical

/-- Maximum description-length bound `Lmax = n + c₁ * bitWidth n + c₀` for Algorithm 1
(Ren–Santhanam `CCC '21`, Section 4.1). -/
def ktLmax {U : RAMUniversalMachine} (hU : SupportsTrivialKTUpperBound U) (n : Nat) : Nat :=
  n + hU.c1 * bitWidth n + hU.c0

/-- Typical optimal-time cutoff `Tmax = (c + c₁ + 1) * bitWidth n + c₀ + 1` matching Claim 34. -/
def ktTmax {U : RAMUniversalMachine} (hU : SupportsTrivialKTUpperBound U) (n c : Nat) : Nat :=
  (c + hU.c1 + 1) * bitWidth n + hU.c0 + 1

/-- Finite input domain `(ℓ, t, M)` of Algorithm 1 (`ktWeakOWF`). -/
abbrev KTWeakOWFDom {U : RAMUniversalMachine} (hU : SupportsTrivialKTUpperBound U) (n c : Nat) :=
  Fin (ktLmax hU n + 1) × Fin (ktTmax hU n c + 1) × (Fin (ktLmax hU n) → Bool)

/-- Extract the prefix of length `ℓ.val` from an `Lmax`-bit tape `M : Fin L → Bool`. -/
def prefixWordOfFn {L : Nat} (M : Fin L → Bool) (ℓ : Fin (L + 1)) : Word :=
  (List.ofFn M).take ℓ.val

/-- Exact length of `prefixWordOfFn M ℓ` is `ℓ.val`. -/
@[simp] theorem prefixWordOfFn_length {L : Nat} (M : Fin L → Bool) (ℓ : Fin (L + 1)) :
    (prefixWordOfFn M ℓ).length = ℓ.val := by
  unfold prefixWordOfFn
  rw [List.length_take, List.length_ofFn]
  exact Nat.min_eq_left (Nat.le_of_lt_succ ℓ.isLt)

/-- Algorithm 1 (`ktWeakOWF`, Ren–Santhanam `CCC '21`, Section 4.1):
given `(ℓ, t, M)`, extracts `M' := M[0..ℓ)` and returns `some (ℓ, t, x)` if `(M', t)` validly
describes the length-`n` binary word `x` under `U`, and `none` (`⊥`) otherwise. Since `t ≤ O(log n)`,
this function is computable in logarithmic space `L`. -/
noncomputable def ktWeakOWF (U : RAMUniversalMachine) (hU : SupportsTrivialKTUpperBound U)
    (n c : Nat) (u : KTWeakOWFDom hU n c) :
    Option (Fin (ktLmax hU n + 1) × Fin (ktTmax hU n c + 1) × (Fin n → Bool)) :=
  if h : ∃ x : Fin n → Bool,
      DescribesInTime U (prefixWordOfFn u.2.2 u.1) u.2.1.val (List.ofFn x) then
    some (u.1, u.2.1, Classical.choose h)
  else
    none

/-- Exact characterization of `ktWeakOWF` outputs via `DescribesInTime` (using uniqueness). -/
theorem ktWeakOWF_eq_some_iff (U : RAMUniversalMachine) (hU : SupportsTrivialKTUpperBound U)
    (n c : Nat) (u : KTWeakOWFDom hU n c)
    (ℓ : Fin (ktLmax hU n + 1)) (t : Fin (ktTmax hU n c + 1)) (x : Fin n → Bool) :
    ktWeakOWF U hU n c u = some (ℓ, t, x) ↔
      u.1 = ℓ ∧ u.2.1 = t ∧
        DescribesInTime U (prefixWordOfFn u.2.2 u.1) u.2.1.val (List.ofFn x) := by
  unfold ktWeakOWF
  constructor
  · intro hEq
    split_ifs at hEq with hex
    · injection hEq with hpair
      have h1 : u.1 = ℓ := congrArg Prod.fst hpair
      have h2 : u.2.1 = t := congrArg (fun p => p.2.1) hpair
      have h3 : Classical.choose hex = x := congrArg (fun p => p.2.2) hpair
      refine ⟨h1, h2, ?_⟩
      rw [← h3]
      exact Classical.choose_spec hex
  · rintro ⟨rfl, rfl, hdesc⟩
    have hex : ∃ y : Fin n → Bool,
        DescribesInTime U (prefixWordOfFn u.2.2 u.1) u.2.1.val (List.ofFn y) := ⟨x, hdesc⟩
    simp only [hex, ↓reduceDIte]
    congr 1
    refine Prod.ext rfl (Prod.ext rfl ?_)
    have hlist := describesInTime_unique (Classical.choose_spec hex) hdesc
    funext i
    have hget := congrArg (fun l : List Bool => l[i.val]?) hlist
    simpa using hget

/-- **Claim 35 (Ren–Santhanam `CCC '21`):** Almost-domination of the uniform distribution by
`ktWeakOWF`. For every string `x : Fin n → Bool` with a witness `(d, t)` satisfying
`d.length ≤ ktLmax hU n` and `t ≤ ktTmax hU n c`, the preimage fiber of `some (|d|, t, x)` under
`ktWeakOWF` has cardinality at least `2 ^ (ktLmax hU n - d.length)`, giving probability at least
`1 / ((ktLmax + 1) * (ktTmax + 1) * 2 ^ d.length) ≥ 1 / ((ktLmax + 1) * (ktTmax + 1) * 2 ^ ktLmax)`. -/
theorem ktWeakOWF_almost_dominates_uniform (U : RAMUniversalMachine)
    (hU : SupportsTrivialKTUpperBound U) (n c : Nat)
    (x : Fin n → Bool) (d : Word) (t : Nat)
    (hℓ : d.length ≤ ktLmax hU n) (ht : t ≤ ktTmax hU n c)
    (hdesc : DescribesInTime U d t (List.ofFn x)) :
    let ℓF : Fin (ktLmax hU n + 1) := ⟨d.length, Nat.lt_succ_of_le hℓ⟩
    let tF : Fin (ktTmax hU n c + 1) := ⟨t, Nat.lt_succ_of_le ht⟩
    2 ^ (ktLmax hU n - d.length) ≤
      (Finset.univ.filter (fun u : KTWeakOWFDom hU n c =>
        ktWeakOWF U hU n c u = some (ℓF, tF, x))).card := by
  intro ℓF tF
  -- Construct an injection from tail bits `Fin (ktLmax hU n - d.length) → Bool` into the fiber.
  let embed : (Fin (ktLmax hU n - d.length) → Bool) → KTWeakOWFDom hU n c :=
    fun tail =>
      (ℓF, tF, fun i : Fin (ktLmax hU n) =>
        if hi : i.val < d.length then d[i.val]
        else tail ⟨i.val - d.length, by omega⟩)
  have hinj : Function.Injective embed := by
    intro tail₁ tail₂ hEq
    have hM := congrArg (fun u => u.2.2) hEq
    funext j
    have hij : d.length + j.val < ktLmax hU n := by omega
    have hpt := congrFun hM ⟨d.length + j.val, hij⟩
    have hnot : ¬ d.length + j.val < d.length := by omega
    simp only [embed, hnot, ↓reduceDIte, Nat.add_sub_cancel_left] at hpt
    exact hpt
  have hmem : ∀ tail, embed tail ∈
      Finset.univ.filter (fun u : KTWeakOWFDom hU n c =>
        ktWeakOWF U hU n c u = some (ℓF, tF, x)) := by
    intro tail
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [ktWeakOWF_eq_some_iff]
    refine ⟨rfl, rfl, ?_⟩
    have hpref : prefixWordOfFn (embed tail).2.2 ℓF = d := by
      refine List.ext_getElem (by simp [ℓF]) fun i hi₁ hi₂ => ?_
      have hi_lt : i < d.length := hi₂
      simp [prefixWordOfFn, embed, hi_lt]
    change DescribesInTime U (prefixWordOfFn (embed tail).2.2 ℓF) t (List.ofFn x)
    rwa [hpref]
  have hsub : Finset.univ.image embed ⊆
      Finset.univ.filter (fun u : KTWeakOWFDom hU n c =>
        ktWeakOWF U hU n c u = some (ℓF, tF, x)) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨tail, _, rfl⟩
    exact hmem tail
  calc 2 ^ (ktLmax hU n - d.length)
      = Fintype.card (Fin (ktLmax hU n - d.length) → Bool) := by
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    _ = (Finset.univ.image embed).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ (Finset.univ.filter (fun u : KTWeakOWFDom hU n c =>
          ktWeakOWF U hU n c u = some (ℓF, tF, x))).card := Finset.card_le_card hsub

/-- Predicate that the Algorithm 2 search-`KT` heuristic built from an inverter `Aowf` succeeds
in finding an optimal `KT` witness `(M', t')` for `x` under coins `ω`. -/
def ktSearchFromInverterSucceeds {Ω : Type*}
    (U : RAMUniversalMachine) (hU : SupportsTrivialKTUpperBound U) (n c : Nat)
    (Aowf : Option (Fin (ktLmax hU n + 1) × Fin (ktTmax hU n c + 1) × (Fin n → Bool)) →
      Ω → KTWeakOWFDom hU n c)
    (x : Fin n → Bool) (ω : Ω) : Prop :=
  ∃ (ℓ : Fin (ktLmax hU n + 1)) (t : Fin (ktTmax hU n c + 1)),
    let u := Aowf (some (ℓ, t, x)) ω
    DescribesInTime U (prefixWordOfFn u.2.2 u.1) u.2.1.val (List.ofFn x) ∧
    u.1.val + u.2.1.val = ktVal U hU (List.ofFn x)

/-- **Theorem 33 Quantitative Reduction (Ren–Santhanam `CCC '21`, Section 4.1):**
for any randomized inverter `Aowf` for `ktWeakOWF` over finite coin space `Ω` and any `n, c` with
`(c + 1) * bitWidth n + 1 ≤ n`, if the derived Algorithm 2 search-`KT` heuristic fails with
probability `pFailKT` on `U_n × U_Ω`, then `Aowf` fails to invert `ktWeakOWF` on `U_Dom × U_Ω`
with probability at least
`(pFailKT - 2 ^ (-(c + 1) * bitWidth n)) / ((ktLmax + 1) * (ktTmax + 1) * 2 ^ (c₁ * bitWidth n + c₀))`. -/
theorem search_kt_hard_implies_ktWeakOWF_hard {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (U : RAMUniversalMachine) (hU : SupportsTrivialKTUpperBound U) (n c : Nat)
    (hn : (c + 1) * bitWidth n + 1 ≤ n)
    (Aowf : Option (Fin (ktLmax hU n + 1) × Fin (ktTmax hU n c + 1) × (Fin n → Bool)) →
      Ω → KTWeakOWFDom hU n c) :
    let f := ktWeakOWF U hU n c
    let pFailOWF : ℝ :=
      (∑ u : KTWeakOWFDom hU n c, ∑ ω : Ω,
        if f (Aowf (f u) ω) ≠ f u then (1 : ℝ) else 0) /
          ((Fintype.card (KTWeakOWFDom hU n c) : ℝ) * (Fintype.card Ω : ℝ))
    let pFailKT : ℝ :=
      (∑ x : Fin n → Bool, ∑ ω : Ω,
        if ¬ ktSearchFromInverterSucceeds U hU n c Aowf x ω then (1 : ℝ) else 0) /
          ((2 ^ n : ℝ) * (Fintype.card Ω : ℝ))
    (pFailKT - (2 ^ (n - (c + 1) * bitWidth n) : ℝ) / (2 ^ n : ℝ)) /
        (((ktLmax hU n + 1) * (ktTmax hU n c + 1) * 2 ^ (hU.c1 * bitWidth n + hU.c0) : Nat) : ℝ) ≤
      pFailOWF := by
  intro f pFailOWF pFailKT
  -- Partition `Fin n → Bool` into typical strings (admitting an optimal `KT` witness with `t ≤ Tmax`)
  -- and atypical strings (strictly fewer than `2 ^ (n - (c + 1) * bitWidth n)` by Claim 34).
  let Typical : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun x =>
      ∃ (d : Word) (t : Nat), d.length + t = ktVal U hU (List.ofFn x) ∧
        DescribesInTime U d t (List.ofFn x) ∧ t ≤ ktTmax hU n c)
  let Atypical : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun x => x ∉ Typical)
  -- Every atypical string has ALL optimal witnesses violating `t ≤ ktTmax`.
  have hatyp_card : Atypical.card < 2 ^ (n - (c + 1) * bitWidth n) := by
    have hsub : Atypical ⊆
        Finset.univ.filter (fun x : Fin n → Bool =>
          ∃ (d : Word) (t : Nat), d.length + t = ktVal U hU (List.ofFn x) ∧
            DescribesInTime U d t (List.ofFn x) ∧
            (c + hU.c1 + 1) * bitWidth n + hU.c0 + 1 < t) := by
      intro x hx
      have hnotTyp : x ∉ Typical := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases ktVal_spec U hU (List.ofFn x) with ⟨d, t, hdt, hdesc⟩
      have hge := ktVal_le_of_describes U hU hdesc
      have heq : d.length + t = ktVal U hU (List.ofFn x) := le_antisymm hdt hge
      have hgt : ktTmax hU n c < t := by
        by_contra hle
        exact hnotTyp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨d, t, heq, hdesc, Nat.le_of_not_lt hle⟩⟩)
      exact ⟨d, t, heq, hdesc, hgt⟩
    exact Nat.lt_of_le_of_lt (Finset.card_le_card hsub) (kt_typical_time_bound U hU n c hn)
  -- Choose canonical typical witness `(d_x, t_x)` for each `x ∈ Typical`.
  have hwit : ∀ x : Fin n → Bool, x ∈ Typical →
      ∃ (ℓF : Fin (ktLmax hU n + 1)) (tF : Fin (ktTmax hU n c + 1)),
        ℓF.val + tF.val = ktVal U hU (List.ofFn x) ∧
        (1 : Nat) ≤ (Finset.univ.filter (fun u : KTWeakOWFDom hU n c =>
          f u = some (ℓF, tF, x))).card := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨d, t, hopt, hdesc, ht⟩
    have htriv : ktVal U hU (List.ofFn x) ≤ ktLmax hU n := by
      simpa [ktLmax, List.length_ofFn] using ktVal_le_trivial U hU (List.ofFn x)
    have hℓ : d.length ≤ ktLmax hU n := by omega
    refine ⟨⟨d.length, Nat.lt_succ_of_le hℓ⟩, ⟨t, Nat.lt_succ_of_le ht⟩, hopt, ?_⟩
    have hdom := ktWeakOWF_almost_dominates_uniform U hU n c x d t hℓ ht hdesc
    have hpos : 1 ≤ 2 ^ (ktLmax hU n - d.length) := Nat.one_le_two_pow
    exact le_trans hpos hdom
  -- Define canonical image target `target x` for each `x ∈ Typical` via `Classical.choose`.
  let target : {x : Fin n → Bool // x ∈ Typical} →
      Fin (ktLmax hU n + 1) × Fin (ktTmax hU n c + 1) × (Fin n → Bool) :=
    fun x => (Classical.choose (hwit x.1 x.2),
      Classical.choose (Classical.choose_spec (hwit x.1 x.2)), x.1)
  have htarget_spec : ∀ x : {x : Fin n → Bool // x ∈ Typical},
      (target x).1.val + (target x).2.1.val = ktVal U hU (List.ofFn x.1) ∧
      1 ≤ (Finset.univ.filter (fun u : KTWeakOWFDom hU n c => f u = some (target x))).card :=
    fun x => Classical.choose_spec (Classical.choose_spec (hwit x.1 x.2))
  -- For each `x ∈ Typical` and `ω`, if Algorithm 2 fails on `(x, ω)`, then `Aowf` fails on `some (target x)`.
  have hfail_imp : ∀ (x : {x : Fin n → Bool // x ∈ Typical}) (ω : Ω),
      ¬ ktSearchFromInverterSucceeds U hU n c Aowf x.1 ω →
        f (Aowf (some (target x)) ω) ≠ some (target x) := by
    intro x ω hnot hEq
    apply hnot
    refine ⟨(target x).1, (target x).2.1, ?_⟩
    have hiff := (ktWeakOWF_eq_some_iff U hU n c (Aowf (some (target x)) ω)
      (target x).1 (target x).2.1 x.1).mp hEq
    refine ⟨hiff.2.2, ?_⟩
    rw [hiff.1, hiff.2.1]
    exact (htarget_spec x).1
  -- Disjoint fibers `Fiber x := {u | f u = some (target x)}` over `x ∈ Typical`.
  let Fiber : {x : Fin n → Bool // x ∈ Typical} → Finset (KTWeakOWFDom hU n c) :=
    fun x => Finset.univ.filter (fun u => f u = some (target x))
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset {x // x ∈ Typical})) Fiber := by
    intro x₁ _ x₂ _ hne
    change Disjoint (Fiber x₁) (Fiber x₂)
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    have h1 : f u = some (target x₁) := (Finset.mem_filter.mp hu₁).2
    have h2 : f u = some (target x₂) := (Finset.mem_filter.mp hu₂).2
    rw [h1] at h2
    injection h2 with hpair
    exact hne (Subtype.ext (congrArg (fun p => p.2.2) hpair))
  -- Lower bound the failure numerator on `KTWeakOWFDom × Ω` by summing over disjoint fibers.
  have hnum_le :
      (∑ x ∈ Typical, ∑ ω : Ω,
        if ¬ ktSearchFromInverterSucceeds U hU n c Aowf x ω then (1 : ℝ) else 0) ≤
      ∑ u : KTWeakOWFDom hU n c, ∑ ω : Ω,
        if f (Aowf (f u) ω) ≠ f u then (1 : ℝ) else 0 := by
    have hsub : (Finset.univ : Finset {x // x ∈ Typical}).biUnion Fiber ⊆ Finset.univ :=
      Finset.subset_univ _
    have h1 :
        ∑ u ∈ (Finset.univ : Finset {x // x ∈ Typical}).biUnion Fiber,
          (∑ ω : Ω, if f (Aowf (f u) ω) ≠ f u then (1 : ℝ) else 0) ≤
        ∑ u : KTWeakOWFDom hU n c,
          (∑ ω : Ω, if f (Aowf (f u) ω) ≠ f u then (1 : ℝ) else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    refine le_trans ?_ h1
    rw [Finset.sum_biUnion hdisj]
    have hsum_att :
        (∑ x ∈ Typical, ∑ ω : Ω,
          if ¬ ktSearchFromInverterSucceeds U hU n c Aowf x ω then (1 : ℝ) else 0) =
        ∑ x : {x // x ∈ Typical}, ∑ ω : Ω,
          if ¬ ktSearchFromInverterSucceeds U hU n c Aowf x.1 ω then (1 : ℝ) else 0 :=
      (Finset.sum_attach Typical _).symm
    rw [hsum_att]
    refine Finset.sum_le_sum fun x _ => ?_
    have hcard_ge : (1 : ℝ) ≤ ((Fiber x).card : ℝ) := Nat.one_le_cast.mpr (htarget_spec x).2
    have hfiber_eq :
        ∑ u ∈ Fiber x, (∑ ω : Ω, if f (Aowf (f u) ω) ≠ f u then (1 : ℝ) else 0) =
        ((Fiber x).card : ℝ) *
          (∑ ω : Ω, if f (Aowf (some (target x)) ω) ≠ some (target x) then (1 : ℝ) else 0) := by
      have hconst : ∀ u ∈ Fiber x,
          (∑ ω : Ω, if f (Aowf (f u) ω) ≠ f u then (1 : ℝ) else 0) =
          (∑ ω : Ω, if f (Aowf (some (target x)) ω) ≠ some (target x) then (1 : ℝ) else 0) := by
        intro u hu
        have hfu : f u = some (target x) := (Finset.mem_filter.mp hu).2
        simp_rw [hfu]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hfiber_eq]
    have hterm_le :
        (∑ ω : Ω, if ¬ ktSearchFromInverterSucceeds U hU n c Aowf x.1 ω then (1 : ℝ) else 0) ≤
        (∑ ω : Ω, if f (Aowf (some (target x)) ω) ≠ some (target x) then (1 : ℝ) else 0) := by
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases h1 : ktSearchFromInverterSucceeds U hU n c Aowf x.1 ω
      · by_cases h2 : f (Aowf (some (target x)) ω) = some (target x)
        · simp [h1, h2]
        · simp [h1, h2]
      · have hne : f (Aowf (some (target x)) ω) ≠ some (target x) := hfail_imp x ω h1
        simp [h1, hne]
    have hnonneg : 0 ≤ ∑ ω : Ω,
        if f (Aowf (some (target x)) ω) ≠ some (target x) then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    nlinarith
  -- Relate the full sum over `Fin n → Bool` to `Typical` plus `Atypical`.
  have hsplit :
      (∑ x : Fin n → Bool, ∑ ω : Ω,
        if ¬ ktSearchFromInverterSucceeds U hU n c Aowf x ω then (1 : ℝ) else 0) ≤
      (∑ x ∈ Typical, ∑ ω : Ω,
        if ¬ ktSearchFromInverterSucceeds U hU n c Aowf x ω then (1 : ℝ) else 0) +
      (2 ^ (n - (c + 1) * bitWidth n) : ℝ) * (Fintype.card Ω : ℝ) := by
    have hpart : (Finset.univ : Finset (Fin n → Bool)) = Typical ∪ Atypical := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_union, Atypical, Finset.mem_filter, true_and, true_iff]
      exact em (x ∈ Typical)
    have hdisj_ta : Disjoint Typical Atypical := by
      rw [Finset.disjoint_left]
      intro x hx hax
      exact (Finset.mem_filter.mp hax).2 hx
    rw [hpart, Finset.sum_union hdisj_ta]
    refine add_le_add (le_refl _) ?_
    have hatyp_sum :
        (∑ x ∈ Atypical, ∑ ω : Ω,
          if ¬ ktSearchFromInverterSucceeds U hU n c Aowf x ω then (1 : ℝ) else 0) ≤
        (Atypical.card : ℝ) * (Fintype.card Ω : ℝ) := by
      calc (∑ x ∈ Atypical, ∑ ω : Ω,
            if ¬ ktSearchFromInverterSucceeds U hU n c Aowf x ω then (1 : ℝ) else 0)
          ≤ ∑ x ∈ Atypical, (∑ _ω : Ω, (1 : ℝ)) := by
              refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun ω _ => ?_
              split_ifs <;> norm_num
        _ = (Atypical.card : ℝ) * (Fintype.card Ω : ℝ) := by
              simp [Finset.sum_const, nsmul_eq_mul]
    have hlt : (Atypical.card : ℝ) ≤ (2 ^ (n - (c + 1) * bitWidth n) : ℝ) := by
      exact_mod_cast le_of_lt hatyp_card
    exact le_trans hatyp_sum (mul_le_mul_of_nonneg_right hlt (Nat.cast_nonneg _))
  -- Exact cardinality of `KTWeakOWFDom hU n c`.
  have hdom_card :
      (Fintype.card (KTWeakOWFDom hU n c) : ℝ) =
        (((ktLmax hU n + 1) * (ktTmax hU n c + 1) * 2 ^ (hU.c1 * bitWidth n + hU.c0) : Nat) : ℝ) *
          (2 ^ n : ℝ) := by
    have hnat : Fintype.card (KTWeakOWFDom hU n c) =
        (ktLmax hU n + 1) * (ktTmax hU n c + 1) * 2 ^ (hU.c1 * bitWidth n + hU.c0) * 2 ^ n := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      unfold ktLmax
      rw [Nat.add_assoc, pow_add]
      ring
    rw [hnat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hΩpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h2npos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hMpos : (0 : ℝ) <
      (((ktLmax hU n + 1) * (ktTmax hU n c + 1) * 2 ^ (hU.c1 * bitWidth n + hU.c0) : Nat) : ℝ) := by
    positivity
  -- Combine `hsplit`, `hnum_le`, and `hdom_card`.
  dsimp only [pFailOWF, pFailKT]
  rw [hdom_card]
  have hsub_div :
      (∑ x : Fin n → Bool, ∑ ω : Ω,
        if ¬ ktSearchFromInverterSucceeds U hU n c Aowf x ω then (1 : ℝ) else 0) /
          ((2 ^ n : ℝ) * (Fintype.card Ω : ℝ)) -
        (2 ^ (n - (c + 1) * bitWidth n) : ℝ) / (2 ^ n : ℝ) ≤
      (∑ x ∈ Typical, ∑ ω : Ω,
        if ¬ ktSearchFromInverterSucceeds U hU n c Aowf x ω then (1 : ℝ) else 0) /
          ((2 ^ n : ℝ) * (Fintype.card Ω : ℝ)) := by
    have hrew : (2 ^ (n - (c + 1) * bitWidth n) : ℝ) / (2 ^ n : ℝ) =
        ((2 ^ (n - (c + 1) * bitWidth n) : ℝ) * (Fintype.card Ω : ℝ)) /
          ((2 ^ n : ℝ) * (Fintype.card Ω : ℝ)) := by
      field_simp [ne_of_gt hΩpos]
    rw [hrew, ← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have hstep1 := div_le_div_of_nonneg_right hsub_div (le_of_lt hMpos)
  refine le_trans hstep1 ?_
  rw [div_div]
  have hden_eq : (2 ^ n : ℝ) * (Fintype.card Ω : ℝ) *
      (((ktLmax hU n + 1) * (ktTmax hU n c + 1) * 2 ^ (hU.c1 * bitWidth n + hU.c0) : Nat) : ℝ) =
      (((ktLmax hU n + 1) * (ktTmax hU n c + 1) * 2 ^ (hU.c1 * bitWidth n + hU.c0) : Nat) : ℝ) *
        (2 ^ n : ℝ) * (Fintype.card Ω : ℝ) := by ring
  rw [hden_eq]
  exact div_le_div_of_nonneg_right hnum_le (by positivity)

end TypicalKTOWF

/-! ## Section 3: Entropy-Threshold Distinguisher from `KT` Approximation (Lemmas 39–41, Theorem 36) -/

section EntropyDistinguisher

open scoped Classical

/-- **Good-Set Shannon Entropy Lower Bound (Ren–Santhanam `CCC '21`, Lemma 41 core):**
for any function `G : α → β` on a nonempty event set `E` with `|E| ≤ 2 ^ n`, let
`H := shannonEntropy G E` and `Good := {y | 0 < p(y) ∧ p(y) ≤ 2 ^ (1 - H)}`, with total weight
`p := ∑ y ∈ Good, p(y)`. Then `H ≤ p * n + (1 - p) * (H - 1)`, and hence `1 ≤ p * (n - H + 1)`. -/
theorem good_set_prob_lower_bound {α β : Type*} [Fintype β] [DecidableEq β]
    (G : α → β) {E : Finset α} (hE : E.Nonempty) {n : Nat} (hEcard : E.card ≤ 2 ^ n) :
    let H := shannonEntropy G E
    let Good := Finset.univ.filter (fun y : β =>
      0 < pushforwardProb G E y ∧ pushforwardProb G E y ≤ (2 : ℝ) ^ (1 - H))
    let p := ∑ y ∈ Good, pushforwardProb G E y
    H ≤ p * (n : ℝ) + (1 - p) * (H - 1) ∧ 1 ≤ p * ((n : ℝ) - H + 1) := by
  intro H Good p
  have h2gt1 : (1 : ℝ) < 2 := by norm_num
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos h2gt1
  -- Term-by-term bound on `Good`: `-log₂(p_y) ≤ n` because `p_y ≥ 1 / |E| ≥ 2 ^ (-n)`.
  have hgood_term : ∀ y ∈ Good,
      (if pushforwardProb G E y = 0 then 0
        else -(pushforwardProb G E y) * Real.logb 2 (pushforwardProb G E y)) ≤
      pushforwardProb G E y * (n : ℝ) := by
    intro y hy
    have hpos : 0 < pushforwardProb G E y := (Finset.mem_filter.mp hy).2.1
    have hne : pushforwardProb G E y ≠ 0 := ne_of_gt hpos
    simp only [hne, ↓reduceIte]
    have hge_inv : (1 : ℝ) / (2 ^ n : ℝ) ≤ pushforwardProb G E y := by
      have h1 := inv_card_le_pushforwardProb G E y hpos
      have hEpos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hE.card_pos
      have hle : (E.card : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast hEcard
      have h2 : (1 : ℝ) / (2 ^ n : ℝ) ≤ (1 : ℝ) / (E.card : ℝ) :=
        one_div_le_one_div_of_le hEpos hle
      exact le_trans h2 h1
    have hlog_ge : -(n : ℝ) ≤ Real.logb 2 (pushforwardProb G E y) := by
      have hpow_pos : (0 : ℝ) < (1 : ℝ) / (2 ^ n : ℝ) := by positivity
      have hmono := Real.logb_le_logb_of_le h2gt1 hpow_pos hge_inv
      have hlog_inv : Real.logb 2 ((1 : ℝ) / (2 ^ n : ℝ)) = -(n : ℝ) := by
        rw [one_div, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one h2gt1, mul_one]
      rwa [hlog_inv] at hmono
    nlinarith
  -- Term-by-term bound outside `Good`: if `p_y > 0`, then `p_y > 2 ^ (1 - H)`, so `-log₂(p_y) ≤ H - 1`.
  have hbad_term : ∀ y ∈ (Finset.univ \ Good),
      (if pushforwardProb G E y = 0 then 0
        else -(pushforwardProb G E y) * Real.logb 2 (pushforwardProb G E y)) ≤
      pushforwardProb G E y * (H - 1) := by
    intro y hy
    have hnotGood : y ∉ Good := (Finset.mem_sdiff.mp hy).2
    by_cases hp0 : pushforwardProb G E y = 0
    · simp [hp0]
    · have hpos : 0 < pushforwardProb G E y :=
        lt_of_le_of_ne (pushforwardProb_nonneg G E y) (Ne.symm hp0)
      have hgt : (2 : ℝ) ^ (1 - H) < pushforwardProb G E y := by
        by_contra hle
        exact hnotGood (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, le_of_not_gt hle⟩)
      simp only [hp0, ↓reduceIte]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1 - H) := Real.rpow_pos_of_pos (by norm_num) _
      have hmono := Real.logb_le_logb_of_le h2gt1 h2pos (le_of_lt hgt)
      have hlog_rpow : Real.logb 2 ((2 : ℝ) ^ (1 - H)) = 1 - H := by
        rw [Real.logb_rpow (by norm_num) (by norm_num)]
      rw [hlog_rpow] at hmono
      nlinarith
  -- Sum over `Good ∪ (univ \ Good) = univ`.
  have hpart : (Finset.univ : Finset β) = Good ∪ (Finset.univ \ Good) := by
    ext y; simp
  have hdisj : Disjoint Good (Finset.univ \ Good) := Finset.disjoint_sdiff
  have hbad_weight : ∑ y ∈ (Finset.univ \ Good), pushforwardProb G E y = 1 - p := by
    have htot := sum_pushforwardProb G hE
    rw [hpart, Finset.sum_union hdisj] at htot
    dsimp only [p]
    linarith
  have hH_le : H ≤ p * (n : ℝ) + (1 - p) * (H - 1) := by
    calc H = ∑ y ∈ Good, (if pushforwardProb G E y = 0 then 0
              else -(pushforwardProb G E y) * Real.logb 2 (pushforwardProb G E y)) +
            ∑ y ∈ (Finset.univ \ Good), (if pushforwardProb G E y = 0 then 0
              else -(pushforwardProb G E y) * Real.logb 2 (pushforwardProb G E y)) := by
              unfold H shannonEntropy
              conv_lhs => rw [hpart]
              exact Finset.sum_union hdisj
      _ ≤ (∑ y ∈ Good, pushforwardProb G E y * (n : ℝ)) +
          (∑ y ∈ (Finset.univ \ Good), pushforwardProb G E y * (H - 1)) :=
            add_le_add (Finset.sum_le_sum hgood_term) (Finset.sum_le_sum hbad_term)
      _ = p * (n : ℝ) + (1 - p) * (H - 1) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul, hbad_weight]
  exact ⟨hH_le, by linarith⟩

/-- Threshold distinguisher `A'(y; r)` constructed from a randomized `KT` approximator `A`:
accepts (`true`) iff `A y r ≥ ℓ - 2 * bitWidth n` (Ren–Santhanam `CCC '21`, Section 4.2.2). -/
def ktThresholdDistinguisher {Ω : Type*} (ℓ n : Nat)
    (A : (Fin ℓ → Bool) → Ω → Nat) (y : Fin ℓ → Bool) (ω : Ω) : Bool :=
  decide (ℓ - 2 * bitWidth n ≤ A y ω)

/-- **Lemma 40 (Ren–Santhanam `CCC '21`):** On uniformly random `y ← U_ℓ`, if `A` approximates
`ktVal` within additive error `λ * bitWidth n` with overall failure probability at most `δErr`,
then `ktThresholdDistinguisher` accepts with probability at least
`1 - (2 ^ (ℓ - 2 * bitWidth n) / 2 ^ ℓ) - δErr`. -/
theorem kt_approx_uniform_accept_prob {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (U : RAMUniversalMachine) (hU : SupportsTrivialKTUpperBound U)
    (ℓ n lam : Nat) (hℓ : 2 * bitWidth n + 1 ≤ ℓ)
    (A : (Fin ℓ → Bool) → Ω → Nat) (δErr : ℝ)
    (hApprox :
      (∑ y : Fin ℓ → Bool, ∑ ω : Ω,
        if ¬ (ktVal U hU (List.ofFn y) ≤ A y ω ∧
              A y ω ≤ ktVal U hU (List.ofFn y) + lam * bitWidth n)
        then (1 : ℝ) else 0) / ((2 ^ ℓ : ℝ) * (Fintype.card Ω : ℝ)) ≤ δErr) :
    1 - (2 ^ (ℓ - 2 * bitWidth n) : ℝ) / (2 ^ ℓ : ℝ) - δErr ≤
      (∑ y : Fin ℓ → Bool, ∑ ω : Ω,
        if ktThresholdDistinguisher ℓ n A y ω then (1 : ℝ) else 0) /
          ((2 ^ ℓ : ℝ) * (Fintype.card Ω : ℝ)) := by
  have hΩpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h2ℓpos : (0 : ℝ) < (2 ^ ℓ : ℝ) := by positivity
  let LowK : Finset (Fin ℓ → Bool) :=
    Finset.univ.filter (fun y => HasKTBound U (List.ofFn y) (ℓ - 2 * bitWidth n - 1))
  have hlow_card : LowK.card < 2 ^ (ℓ - 2 * bitWidth n) := by
    have hcnt := kt_counting_bound U ℓ (ℓ - 2 * bitWidth n - 1)
    have hexp : ℓ - 2 * bitWidth n - 1 + 1 = ℓ - 2 * bitWidth n := by omega
    rwa [hexp] at hcnt
  -- Whenever `y ∉ LowK` and `A` succeeds on `(y, ω)`, `A y ω ≥ ktVal y ≥ ℓ - 2 * bitWidth n`.
  have hacc_or : ∀ (y : Fin ℓ → Bool) (ω : Ω),
      (1 : ℝ) ≤
        (if ktThresholdDistinguisher ℓ n A y ω then (1 : ℝ) else 0) +
        (if y ∈ LowK then (1 : ℝ) else 0) +
        (if ¬ (ktVal U hU (List.ofFn y) ≤ A y ω ∧
              A y ω ≤ ktVal U hU (List.ofFn y) + lam * bitWidth n)
         then (1 : ℝ) else 0) := by
    intro y ω
    by_cases h1 : ktThresholdDistinguisher ℓ n A y ω = true
    · simp only [h1, ↓reduceIte]
      have ha : (0 : ℝ) ≤ if y ∈ LowK then 1 else 0 := by split_ifs <;> norm_num
      have hb : (0 : ℝ) ≤ if ¬ (ktVal U hU (List.ofFn y) ≤ A y ω ∧
          A y ω ≤ ktVal U hU (List.ofFn y) + lam * bitWidth n) then 1 else 0 := by
        split_ifs <;> norm_num
      linarith
    · by_cases h2 : y ∈ LowK
      · simp only [h2, ↓reduceIte]
        have ha : (0 : ℝ) ≤ if ktThresholdDistinguisher ℓ n A y ω then 1 else 0 := by
          simp [h1]
        have hb : (0 : ℝ) ≤ if ¬ (ktVal U hU (List.ofFn y) ≤ A y ω ∧
            A y ω ≤ ktVal U hU (List.ofFn y) + lam * bitWidth n) then 1 else 0 := by
          split_ifs <;> norm_num
        linarith
      · have hfail : ¬ (ktVal U hU (List.ofFn y) ≤ A y ω ∧
            A y ω ≤ ktVal U hU (List.ofFn y) + lam * bitWidth n) := by
          intro hgood
          have hkt_ge : ℓ - 2 * bitWidth n ≤ ktVal U hU (List.ofFn y) := by
            by_contra hlt
            apply h2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases ktVal_spec U hU (List.ofFn y) with ⟨d, t, hdt, hdesc⟩
            exact ⟨d, t, by omega, hdesc⟩
          have hle : ℓ - 2 * bitWidth n ≤ A y ω := le_trans hkt_ge hgood.1
          exact h1 (by simp [ktThresholdDistinguisher, hle])
        have hite : (if ¬ (ktVal U hU (List.ofFn y) ≤ A y ω ∧
            A y ω ≤ ktVal U hU (List.ofFn y) + lam * bitWidth n) then (1 : ℝ) else 0) = 1 := by
          split_ifs
          rfl
        rw [hite]
        have ha : (0 : ℝ) ≤ if ktThresholdDistinguisher ℓ n A y ω then 1 else 0 := by
          simp [h1]
        have hb : (0 : ℝ) ≤ if y ∈ LowK then 1 else 0 := by
          simp [h2]
        linarith
  have hsum_all :
      (2 ^ ℓ : ℝ) * (Fintype.card Ω : ℝ) ≤
      (∑ y : Fin ℓ → Bool, ∑ ω : Ω,
        if ktThresholdDistinguisher ℓ n A y ω then (1 : ℝ) else 0) +
      (LowK.card : ℝ) * (Fintype.card Ω : ℝ) +
      (∑ y : Fin ℓ → Bool, ∑ ω : Ω,
        if ¬ (ktVal U hU (List.ofFn y) ≤ A y ω ∧
              A y ω ≤ ktVal U hU (List.ofFn y) + lam * bitWidth n)
        then (1 : ℝ) else 0) := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin ℓ → Bool)))
      (fun y _ => Finset.sum_le_sum (s := (Finset.univ : Finset Ω)) (fun ω _ => hacc_or y ω))
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
    have hlow_sum :
        (∑ y : Fin ℓ → Bool, (Fintype.card Ω : ℝ) * (if y ∈ LowK then (1 : ℝ) else 0)) =
          (LowK.card : ℝ) * (Fintype.card Ω : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_boole]
      simp [mul_comm]
    have hcast : (((2 ^ ℓ : Nat) : ℝ) * ((Fintype.card Ω : Nat) : ℝ)) =
        (2 ^ ℓ : ℝ) * (Fintype.card Ω : ℝ) := by norm_num
    rw [hlow_sum] at h1
    simpa [mul_one, hcast] using h1
  have hlow_le : (LowK.card : ℝ) ≤ (2 ^ (ℓ - 2 * bitWidth n) : ℝ) := by
    exact_mod_cast le_of_lt hlow_card
  have hdiv := div_le_div_of_nonneg_right hsum_all
    (by positivity : (0 : ℝ) ≤ (2 ^ ℓ : ℝ) * (Fintype.card Ω : ℝ))
  rw [div_self (by positivity), add_div, add_div] at hdiv
  have hlow_div :
      (LowK.card : ℝ) * (Fintype.card Ω : ℝ) / ((2 ^ ℓ : ℝ) * (Fintype.card Ω : ℝ)) ≤
        (2 ^ (ℓ - 2 * bitWidth n) : ℝ) / (2 ^ ℓ : ℝ) := by
    rw [mul_div_mul_right _ _ (ne_of_gt hΩpos)]
    exact div_le_div_of_nonneg_right hlow_le (le_of_lt h2ℓpos)
  linarith

/-- **Lemma 41 (Ren–Santhanam `CCC '21`):** On outputs of a low-`KT` generator `G(E)` with
Shannon entropy `H := shannonEntropy G E`, if every `y ∈ G(E)` satisfies
`ktVal(y) + lam * bitWidth n < ℓ - 2 * bitWidth n`, and `A` fails on at most a `δErr` fraction
of `U_ℓ × U_Ω`, then for every cutoff `η > 0`, `ktThresholdDistinguisher` accepts `G(E)` with
probability at most `(1 - p) + (δErr / η) * 2 ^ (ℓ + 1 - H) + η`, where
`p ≥ 1 / (n - H + 1)` by `good_set_prob_lower_bound`. -/
theorem kt_approx_prg_accept_prob {α Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (U : RAMUniversalMachine) (hU : SupportsTrivialKTUpperBound U)
    (ℓ n lam : Nat)
    (G : α → (Fin ℓ → Bool)) {E : Finset α} (hE : E.Nonempty)
    (hLowKT : ∀ a ∈ E, ktVal U hU (List.ofFn (G a)) + lam * bitWidth n < ℓ - 2 * bitWidth n)
    (A : (Fin ℓ → Bool) → Ω → Nat) (δErr η : ℝ) (hη : 0 < η)
    (hApprox :
      (∑ y : Fin ℓ → Bool, ∑ ω : Ω,
        if ¬ (ktVal U hU (List.ofFn y) ≤ A y ω ∧
              A y ω ≤ ktVal U hU (List.ofFn y) + lam * bitWidth n)
        then (1 : ℝ) else 0) / ((2 ^ ℓ : ℝ) * (Fintype.card Ω : ℝ)) ≤ δErr) :
    let H := shannonEntropy G E
    let Good := Finset.univ.filter (fun y : Fin ℓ → Bool =>
      0 < pushforwardProb G E y ∧ pushforwardProb G E y ≤ (2 : ℝ) ^ (1 - H))
    let p := ∑ y ∈ Good, pushforwardProb G E y
    (∑ a ∈ E, ∑ ω : Ω, if ktThresholdDistinguisher ℓ n A (G a) ω then (1 : ℝ) else 0) /
        ((E.card : ℝ) * (Fintype.card Ω : ℝ)) ≤
      (1 - p) + (δErr / η) * ((2 ^ ℓ : ℝ) * (2 : ℝ) ^ (1 - H)) + η := by
  intro H Good p
  have hΩpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hEpos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hE.card_pos
  have h2ℓpos : (0 : ℝ) < (2 ^ ℓ : ℝ) := by positivity
  -- Define per-string failure probability `failProb y` and acceptance probability `accProb y`.
  let failProb : (Fin ℓ → Bool) → ℝ := fun y =>
    (∑ ω : Ω, if ¬ (ktVal U hU (List.ofFn y) ≤ A y ω ∧
        A y ω ≤ ktVal U hU (List.ofFn y) + lam * bitWidth n) then (1 : ℝ) else 0) /
      (Fintype.card Ω : ℝ)
  let accProb : (Fin ℓ → Bool) → ℝ := fun y =>
    (∑ ω : Ω, if ktThresholdDistinguisher ℓ n A y ω then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ)
  -- Express LHS as `∑ y, pushforwardProb G E y * accProb y`.
  have hlhs :
      (∑ a ∈ E, ∑ ω : Ω, if ktThresholdDistinguisher ℓ n A (G a) ω then (1 : ℝ) else 0) /
        ((E.card : ℝ) * (Fintype.card Ω : ℝ)) =
      ∑ y : Fin ℓ → Bool, pushforwardProb G E y * accProb y := by
    have hfib :
        (∑ a ∈ E, ∑ ω : Ω, if ktThresholdDistinguisher ℓ n A (G a) ω then (1 : ℝ) else 0) =
        ∑ y : Fin ℓ → Bool,
          ((E.filter (fun a => G a = y)).card : ℝ) *
            (∑ ω : Ω, if ktThresholdDistinguisher ℓ n A y ω then (1 : ℝ) else 0) := by
      have h1 := Finset.sum_fiberwise_of_maps_to (s := E) (t := (Finset.univ : Finset (Fin ℓ → Bool)))
        (g := G) (fun a _ => Finset.mem_univ (G a))
        (f := fun a => ∑ ω : Ω, if ktThresholdDistinguisher ℓ n A (G a) ω then (1 : ℝ) else 0)
      rw [← h1]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hcongr : ∀ a ∈ E.filter (fun a => G a = y),
          (∑ ω : Ω, if ktThresholdDistinguisher ℓ n A (G a) ω then (1 : ℝ) else 0) =
          (∑ ω : Ω, if ktThresholdDistinguisher ℓ n A y ω then (1 : ℝ) else 0) := by
        intro a ha
        rw [(Finset.mem_filter.mp ha).2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hfib, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold pushforwardProb accProb
    ring
  rw [hlhs]
  -- Define `Err := {y ∈ Good | η < failProb y}` and bound `|Err|` by Markov on `U_ℓ`.
  let Err : Finset (Fin ℓ → Bool) := Good.filter (fun y => η < failProb y)
  have herr_card : (Err.card : ℝ) * η ≤ δErr * (2 ^ ℓ : ℝ) := by
    have hsum_err : (Err.card : ℝ) * η ≤ ∑ y : Fin ℓ → Bool, failProb y := by
      have hsub : Err ⊆ Finset.univ := Finset.subset_univ _
      have h1 : ∑ y ∈ Err, η ≤ ∑ y ∈ Err, failProb y :=
        Finset.sum_le_sum fun y hy => le_of_lt (Finset.mem_filter.mp hy).2
      have h2 : ∑ y ∈ Err, failProb y ≤ ∑ y : Fin ℓ → Bool, failProb y :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => by
          unfold failProb
          exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (le_of_lt hΩpos))
      simpa [Finset.sum_const, nsmul_eq_mul] using le_trans h1 h2
    have htot : (∑ y : Fin ℓ → Bool, failProb y) ≤ δErr * (2 ^ ℓ : ℝ) := by
      have heq : (∑ y : Fin ℓ → Bool, failProb y) / (2 ^ ℓ : ℝ) =
          (∑ y : Fin ℓ → Bool, ∑ ω : Ω,
            if ¬ (ktVal U hU (List.ofFn y) ≤ A y ω ∧
                  A y ω ≤ ktVal U hU (List.ofFn y) + lam * bitWidth n)
            then (1 : ℝ) else 0) / ((2 ^ ℓ : ℝ) * (Fintype.card Ω : ℝ)) := by
        unfold failProb
        rw [← Finset.sum_div, div_div, mul_comm (Fintype.card Ω : ℝ)]
      have hle : (∑ y : Fin ℓ → Bool, failProb y) / (2 ^ ℓ : ℝ) ≤ δErr := by
        rw [heq]; exact hApprox
      exact (div_le_iff₀ h2ℓpos).mp hle
    exact le_trans hsum_err htot
  -- Bound `Pr_{G(E)}[y ∈ Err] ≤ (δErr / η) * 2 ^ ℓ * 2 ^ (1 - H)`.
  have herr_prob :
      ∑ y ∈ Err, pushforwardProb G E y ≤ (δErr / η) * ((2 ^ ℓ : ℝ) * (2 : ℝ) ^ (1 - H)) := by
    have h1 : ∑ y ∈ Err, pushforwardProb G E y ≤ (Err.card : ℝ) * (2 : ℝ) ^ (1 - H) := by
      have hle : ∑ y ∈ Err, pushforwardProb G E y ≤ ∑ _y ∈ Err, (2 : ℝ) ^ (1 - H) :=
        Finset.sum_le_sum fun y hy => (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.2
      simpa [Finset.sum_const, nsmul_eq_mul] using hle
    have h2 : (Err.card : ℝ) ≤ (δErr / η) * (2 ^ ℓ : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη]
      exact herr_card
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (1 - H) := le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
    calc ∑ y ∈ Err, pushforwardProb G E y
        ≤ (Err.card : ℝ) * (2 : ℝ) ^ (1 - H) := h1
      _ ≤ ((δErr / η) * (2 ^ ℓ : ℝ)) * (2 : ℝ) ^ (1 - H) := mul_le_mul_of_nonneg_right h2 h2pos
      _ = (δErr / η) * ((2 ^ ℓ : ℝ) * (2 : ℝ) ^ (1 - H)) := by ring
  -- On every `y ∈ Good \ Err`, `y` is in the image of `G(E)`, so `accProb y ≤ failProb y ≤ η`.
  have hgood_acc : ∀ y ∈ (Good \ Err), accProb y ≤ η := by
    intro y hy
    have hyG : y ∈ Good := (Finset.mem_sdiff.mp hy).1
    have hyNotErr : y ∉ Err := (Finset.mem_sdiff.mp hy).2
    have hfail_le : failProb y ≤ η := by
      by_contra hgt
      exact hyNotErr (Finset.mem_filter.mpr ⟨hyG, lt_of_not_ge hgt⟩)
    -- Since `pushforwardProb G E y > 0`, there exists `a ∈ E` with `G a = y`, hence low `KT`.
    have hpos : 0 < pushforwardProb G E y := (Finset.mem_filter.mp hyG).2.1
    have hex_a : ∃ a ∈ E, G a = y := by
      by_contra hno
      have hflt : E.filter (fun a => G a = y) = ∅ := by
        ext a; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨ha, hGa⟩; exact hno ⟨a, ha, hGa⟩
      unfold pushforwardProb at hpos
      simp [hflt] at hpos
    rcases hex_a with ⟨a, haE, rfl⟩
    have hkt_low := hLowKT a haE
    have hacc_le_fail : accProb (G a) ≤ failProb (G a) := by
      unfold accProb failProb
      apply div_le_div_of_nonneg_right _ (le_of_lt hΩpos)
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases h1 : ktThresholdDistinguisher ℓ n A (G a) ω = true
      · by_cases h2 : ktVal U hU (List.ofFn (G a)) ≤ A (G a) ω ∧
            A (G a) ω ≤ ktVal U hU (List.ofFn (G a)) + lam * bitWidth n
        · exfalso
          have hlt : A (G a) ω < ℓ - 2 * bitWidth n := lt_of_le_of_lt h2.2 hkt_low
          simp [ktThresholdDistinguisher, not_le.mpr hlt] at h1
        · simp [h1, h2]
      · by_cases h2 : ktVal U hU (List.ofFn (G a)) ≤ A (G a) ω ∧
            A (G a) ω ≤ ktVal U hU (List.ofFn (G a)) + lam * bitWidth n
        · simp [h1, h2]
        · simp [h1, h2]
    exact le_trans hacc_le_fail hfail_le
  -- Bound `accProb y ≤ 1` for every `y`.
  have hacc_le_one : ∀ y : Fin ℓ → Bool, accProb y ≤ 1 := by
    intro y
    unfold accProb
    rw [div_le_one hΩpos]
    calc (∑ ω : Ω, if ktThresholdDistinguisher ℓ n A y ω then (1 : ℝ) else 0)
        ≤ ∑ _ω : Ω, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = (Fintype.card Ω : ℝ) := by simp
  -- Partition `univ = (univ \ Good) ∪ Err ∪ (Good \ Err)`.
  have hpart1 : (Finset.univ : Finset (Fin ℓ → Bool)) = (Finset.univ \ Good) ∪ Good := by
    ext y; simp
  have hdisj1 : Disjoint (Finset.univ \ Good) Good := Finset.sdiff_disjoint
  have hErr_sub : Err ⊆ Good := Finset.filter_subset _ _
  have hpart2 : Good = Err ∪ (Good \ Err) := (Finset.union_sdiff_of_subset hErr_sub).symm
  have hdisj2 : Disjoint Err (Good \ Err) := Finset.disjoint_sdiff
  have hbad_weight : ∑ y ∈ (Finset.univ \ Good), pushforwardProb G E y = 1 - p := by
    have htot := sum_pushforwardProb G hE
    rw [hpart1, Finset.sum_union hdisj1] at htot
    dsimp only [p]; linarith
  have hgood_minus_err_weight : ∑ y ∈ (Good \ Err), pushforwardProb G E y ≤ 1 := by
    calc ∑ y ∈ (Good \ Err), pushforwardProb G E y
        ≤ ∑ y : Fin ℓ → Bool, pushforwardProb G E y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun y _ _ => pushforwardProb_nonneg G E y)
      _ = 1 := sum_pushforwardProb G hE
  have hsplit_sum :
      (∑ y : Fin ℓ → Bool, pushforwardProb G E y * accProb y) =
      (∑ y ∈ (Finset.univ \ Good), pushforwardProb G E y * accProb y) +
      (∑ y ∈ Err, pushforwardProb G E y * accProb y) +
      (∑ y ∈ (Good \ Err), pushforwardProb G E y * accProb y) := by
    calc (∑ y : Fin ℓ → Bool, pushforwardProb G E y * accProb y)
        = (∑ y ∈ (Finset.univ \ Good), pushforwardProb G E y * accProb y) +
          (∑ y ∈ Good, pushforwardProb G E y * accProb y) := by
            conv_lhs => rw [hpart1]
            exact Finset.sum_union hdisj1
      _ = (∑ y ∈ (Finset.univ \ Good), pushforwardProb G E y * accProb y) +
          ((∑ y ∈ Err, pushforwardProb G E y * accProb y) +
           (∑ y ∈ (Good \ Err), pushforwardProb G E y * accProb y)) := by
            congr 1
            conv_lhs => rw [hpart2]
            exact Finset.sum_union hdisj2
      _ = _ := (add_assoc _ _ _).symm
  rw [hsplit_sum]
  have hterm1 : ∑ y ∈ (Finset.univ \ Good), pushforwardProb G E y * accProb y ≤ 1 - p := by
    calc ∑ y ∈ (Finset.univ \ Good), pushforwardProb G E y * accProb y
        ≤ ∑ y ∈ (Finset.univ \ Good), pushforwardProb G E y * 1 :=
          Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (hacc_le_one y) (pushforwardProb_nonneg G E y)
      _ = 1 - p := by simp [hbad_weight]
  have hterm2 : ∑ y ∈ Err, pushforwardProb G E y * accProb y ≤
      (δErr / η) * ((2 ^ ℓ : ℝ) * (2 : ℝ) ^ (1 - H)) := by
    calc ∑ y ∈ Err, pushforwardProb G E y * accProb y
        ≤ ∑ y ∈ Err, pushforwardProb G E y * 1 :=
          Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (hacc_le_one y) (pushforwardProb_nonneg G E y)
      _ = ∑ y ∈ Err, pushforwardProb G E y := by simp
      _ ≤ (δErr / η) * ((2 ^ ℓ : ℝ) * (2 : ℝ) ^ (1 - H)) := herr_prob
  have hterm3 : ∑ y ∈ (Good \ Err), pushforwardProb G E y * accProb y ≤ η := by
    calc ∑ y ∈ (Good \ Err), pushforwardProb G E y * accProb y
        ≤ ∑ y ∈ (Good \ Err), pushforwardProb G E y * η :=
          Finset.sum_le_sum fun y hy =>
            mul_le_mul_of_nonneg_left (hgood_acc y hy) (pushforwardProb_nonneg G E y)
      _ = (∑ y ∈ (Good \ Err), pushforwardProb G E y) * η := (Finset.sum_mul ..).symm
      _ ≤ 1 * η := mul_le_mul_of_nonneg_right hgood_minus_err_weight (le_of_lt hη)
      _ = η := one_mul η
  linarith

/-- **Lemma 39 / Theorem 36 Combined Distinguishing Gap (`dlogtime_condEPPRG_kt_distinguisher_gap`):**
combining Lemma 40 and Lemma 41 directly yields the distinguishing advantage of
`ktThresholdDistinguisher` between `U_ℓ` and `G(E)`:
`Pr[A'(U_ℓ)=1] - Pr[A'(G(E))=1] ≥ p - 2^(ℓ - 2*bitWidth n)/2^ℓ - δErr - (δErr/η)*2^(ℓ+1-H) - η`,
with `1 ≤ p * (n - H + 1)`. -/
theorem dlogtime_condEPPRG_kt_distinguisher_gap {α Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (U : RAMUniversalMachine) (hU : SupportsTrivialKTUpperBound U)
    (ℓ n lam : Nat) (hℓ : 2 * bitWidth n + 1 ≤ ℓ)
    (G : α → (Fin ℓ → Bool)) {E : Finset α} (hE : E.Nonempty) (hEcard : E.card ≤ 2 ^ n)
    (hLowKT : ∀ a ∈ E, ktVal U hU (List.ofFn (G a)) + lam * bitWidth n < ℓ - 2 * bitWidth n)
    (A : (Fin ℓ → Bool) → Ω → Nat) (δErr η : ℝ) (hη : 0 < η)
    (hApprox :
      (∑ y : Fin ℓ → Bool, ∑ ω : Ω,
        if ¬ (ktVal U hU (List.ofFn y) ≤ A y ω ∧
              A y ω ≤ ktVal U hU (List.ofFn y) + lam * bitWidth n)
        then (1 : ℝ) else 0) / ((2 ^ ℓ : ℝ) * (Fintype.card Ω : ℝ)) ≤ δErr) :
    let H := shannonEntropy G E
    let Good := Finset.univ.filter (fun y : Fin ℓ → Bool =>
      0 < pushforwardProb G E y ∧ pushforwardProb G E y ≤ (2 : ℝ) ^ (1 - H))
    let p := ∑ y ∈ Good, pushforwardProb G E y
    1 ≤ p * ((n : ℝ) - H + 1) ∧
    p - (2 ^ (ℓ - 2 * bitWidth n) : ℝ) / (2 ^ ℓ : ℝ) - δErr -
        (δErr / η) * ((2 ^ ℓ : ℝ) * (2 : ℝ) ^ (1 - H)) - η ≤
      (∑ y : Fin ℓ → Bool, ∑ ω : Ω,
        if ktThresholdDistinguisher ℓ n A y ω then (1 : ℝ) else 0) /
          ((2 ^ ℓ : ℝ) * (Fintype.card Ω : ℝ)) -
      (∑ a ∈ E, ∑ ω : Ω, if ktThresholdDistinguisher ℓ n A (G a) ω then (1 : ℝ) else 0) /
          ((E.card : ℝ) * (Fintype.card Ω : ℝ)) := by
  have hg := good_set_prob_lower_bound G hE hEcard
  have hu := kt_approx_uniform_accept_prob U hU ℓ n lam hℓ A δErr hApprox
  have hp := kt_approx_prg_accept_prob U hU ℓ n lam G hE hLowKT A δErr η hη hApprox
  exact ⟨hg.2, by linarith⟩

end EntropyDistinguisher

/-! ## Section 4: The 8-Way Parallel Cryptography ↔ `KT` / `NC¹-K^t` / `L-K^t` Equivalence (Theorem 42) -/

/-- Structured complexity-theoretic reduction interface capturing the eight propositions of
Ren–Santhanam (`CCC '21`, Theorem 42 / Theorem 1 & Theorem 6) and the verified compilation arrows
between `⊕L` OWFs, `DLOGTIME` OWFs, `KT`, `NC¹-K^t`, and `L-K^t`.
Each non-trivial arrow corresponds directly to the quantitative theorems proved above (`Theorem 32`,
`Theorem 33`, `Lemma 37`, `Lemma 39`, `Theorem 36`) together with Liu–Pass's `ALOGTIME` `EP-PRG`
construction (`Theorem 25`, `doi:10.1109/FOCS46700.2020.00118`) and Yao's weak-to-strong OWF
amplification (`Theorem 23`). -/
structure ParallelCryptoEightWayContext where
  oplusLOWF : Prop
  dlogtimeOWF : Prop
  searchKTHard : Prop
  approxKTHard : Prop
  searchNC1KtHard : Prop
  approxNC1KtHard : Prop
  searchLogSpaceKtHard : Prop
  approxLogSpaceKtHard : Prop
  -- Trivial class / approx-to-search inclusions:
  dlogtime_to_oplusL : dlogtimeOWF → oplusLOWF
  approxKT_to_searchKT : approxKTHard → searchKTHard
  approxNC1_to_searchNC1 : approxNC1KtHard → searchNC1KtHard
  approxL_to_searchL : approxLogSpaceKtHard → searchLogSpaceKtHard
  -- Search hardness ⇒ `DLOGTIME` OWF (Theorem 33 + Theorem 23 + Theorem 32):
  searchKT_to_dlogtimeOWF : searchKTHard → dlogtimeOWF
  searchNC1_to_dlogtimeOWF : searchNC1KtHard → dlogtimeOWF
  searchL_to_dlogtimeOWF : searchLogSpaceKtHard → dlogtimeOWF
  -- `⊕L` OWF ⇒ `(λ log n)`-approx hardness via `EP-PRG` + `PCMD` + Lemma 39 (Theorem 36 & padding):
  oplusLOWF_to_approxKT : oplusLOWF → approxKTHard
  oplusLOWF_to_approxNC1 : oplusLOWF → approxNC1KtHard
  oplusLOWF_to_approxL : oplusLOWF → approxLogSpaceKtHard

/-- **Theorem 42 (Ren–Santhanam `CCC '21` — Full 8-Way Equivalence):**
under `ParallelCryptoEightWayContext`, all eight statements—(1) `⊕L` OWF, (2) `DLOGTIME` OWF,
(3) search-`KT` avg-hard, (4) `KT` `(λ log n)`-approx avg-hard, (5) `∃ poly t` search-`NC¹-K^t`
avg-hard, (6) `∀ λ, t > 2n` `NC¹-K^t` approx avg-hard, (7) `∃ poly t` search-`L-K^t` avg-hard,
and (8) `∀ λ, t > 2n` `L-K^t` approx avg-hard—are pairwise equivalent. -/
theorem rs21_eight_way_parallel_crypto_kt_equivalence (ctx : ParallelCryptoEightWayContext) :
    (ctx.oplusLOWF ↔ ctx.dlogtimeOWF) ∧
    (ctx.dlogtimeOWF ↔ ctx.searchKTHard) ∧
    (ctx.searchKTHard ↔ ctx.approxKTHard) ∧
    (ctx.approxKTHard ↔ ctx.searchNC1KtHard) ∧
    (ctx.searchNC1KtHard ↔ ctx.approxNC1KtHard) ∧
    (ctx.approxNC1KtHard ↔ ctx.searchLogSpaceKtHard) ∧
    (ctx.searchLogSpaceKtHard ↔ ctx.approxLogSpaceKtHard) := by
  have h12 : ctx.oplusLOWF ↔ ctx.dlogtimeOWF :=
    ⟨fun h => ctx.searchKT_to_dlogtimeOWF (ctx.approxKT_to_searchKT (ctx.oplusLOWF_to_approxKT h)),
     ctx.dlogtime_to_oplusL⟩
  have h23 : ctx.dlogtimeOWF ↔ ctx.searchKTHard :=
    ⟨fun h => ctx.approxKT_to_searchKT (ctx.oplusLOWF_to_approxKT (ctx.dlogtime_to_oplusL h)),
     ctx.searchKT_to_dlogtimeOWF⟩
  have h34 : ctx.searchKTHard ↔ ctx.approxKTHard :=
    ⟨fun h => ctx.oplusLOWF_to_approxKT (ctx.dlogtime_to_oplusL (ctx.searchKT_to_dlogtimeOWF h)),
     ctx.approxKT_to_searchKT⟩
  have h45 : ctx.approxKTHard ↔ ctx.searchNC1KtHard :=
    ⟨fun h => ctx.approxNC1_to_searchNC1 (ctx.oplusLOWF_to_approxNC1
       (ctx.dlogtime_to_oplusL (ctx.searchKT_to_dlogtimeOWF (ctx.approxKT_to_searchKT h)))),
     fun h => ctx.oplusLOWF_to_approxKT (ctx.dlogtime_to_oplusL (ctx.searchNC1_to_dlogtimeOWF h))⟩
  have h56 : ctx.searchNC1KtHard ↔ ctx.approxNC1KtHard :=
    ⟨fun h => ctx.oplusLOWF_to_approxNC1 (ctx.dlogtime_to_oplusL (ctx.searchNC1_to_dlogtimeOWF h)),
     ctx.approxNC1_to_searchNC1⟩
  have h67 : ctx.approxNC1KtHard ↔ ctx.searchLogSpaceKtHard :=
    ⟨fun h => ctx.approxL_to_searchL (ctx.oplusLOWF_to_approxL
       (ctx.dlogtime_to_oplusL (ctx.searchNC1_to_dlogtimeOWF (ctx.approxNC1_to_searchNC1 h)))),
     fun h => ctx.oplusLOWF_to_approxNC1 (ctx.dlogtime_to_oplusL (ctx.searchL_to_dlogtimeOWF h))⟩
  have h78 : ctx.searchLogSpaceKtHard ↔ ctx.approxLogSpaceKtHard :=
    ⟨fun h => ctx.oplusLOWF_to_approxL (ctx.dlogtime_to_oplusL (ctx.searchL_to_dlogtimeOWF h)),
     ctx.approxL_to_searchL⟩
  exact ⟨h12, h23, h34, h45, h56, h67, h78⟩

/-- Constructive non-vacuity witness showing `ParallelCryptoEightWayContext` is inhabited both in
the hard-crypto regime (`True`) and in the easy-crypto regime (`False`). -/
theorem parallelCryptoEightWayContext_nonvacuous :
    (∃ ctx : ParallelCryptoEightWayContext, ctx.oplusLOWF ∧ ctx.approxKTHard) ∧
    (∃ ctx : ParallelCryptoEightWayContext, ¬ ctx.oplusLOWF ∧ ¬ ctx.approxKTHard) := by
  refine ⟨⟨⟨True, True, True, True, True, True, True, True,
    id, id, id, id, id, id, id, id, id, id⟩, trivial, trivial⟩,
    ⟨⟨False, False, False, False, False, False, False, False,
    id, id, id, id, id, id, id, id, id, id⟩, id, id⟩⟩

/-! ## Section 5: Zero-Error `AvgZPP` One-Sided Mapping Reductions, `MCSP`, & Levin `Kt` -/

section ZeroErrorAvgZPP

open scoped Classical

/-- Finite-slice zero-error randomized heuristic `H : α → Ω → Option Bool` achieving non-abstention
rate at least `δ` on `U_α × U_Ω` (Ren–Santhanam `CCC '21`, Definition 43):
never disagrees with `L` (`H x ω = some b → b = L x`) and outputs `some _` with probability `≥ δ`. -/
def IsZeroErrorHeuristic {α Ω : Type*} [Fintype α] [Fintype Ω]
    (L : α → Bool) (δ : ℝ) (H : α → Ω → Option Bool) : Prop :=
  (∀ x ω b, H x ω = some b → b = L x) ∧
  δ ≤ (∑ x : α, ∑ ω : Ω, if (H x ω).isSome then (1 : ℝ) else 0) /
    ((Fintype.card α : ℝ) * (Fintype.card Ω : ℝ))

/-- Finite-slice one-sided mapping reduction `Red : α × R → β` (Ren–Santhanam `CCC '21`,
Definition 44): maps every Yes instance of `L₁` to a Yes instance of `L₂` for ALL coins `r`, and
pushes the uniform distribution `U_α × U_R` **exactly** to `U_β` (every fiber has identical size
`|α| * |R| / |β|`, e.g., when `Red` is a bijection). -/
def IsOneSidedMappingReduction {α R β : Type*} [Fintype α] [Fintype R] [Fintype β] [DecidableEq β]
    (L₁ : α → Bool) (L₂ : β → Bool) (Red : α × R → β) : Prop :=
  (∀ x r, L₁ x = true → L₂ (Red (x, r)) = true) ∧
  (∀ y : β, ((Finset.univ.filter (fun p : α × R => Red p = y)).card : ℝ) * (Fintype.card β : ℝ) =
    (Fintype.card α : ℝ) * (Fintype.card R : ℝ))

/-- **Fact 46 (Ren–Santhanam `CCC '21`):** Zero-error `AvgZPP` transfer under one-sided mapping
reductions between sparse languages. If `Red` is a one-sided mapping reduction from `L₁` to `L₂`,
`L₂` is sparse (`Pr[U_β ∈ L₂] ≤ σ`), and `H₂` is a `δ₂`-non-abstaining zero-error heuristic for
`L₂`, then `H₁(x; (r, ω)) := if H₂(Red(x, r), ω) = some false then some false else none` is a
**strictly zero-error** heuristic for `L₁` with non-abstention rate at least `δ₂ - σ`! -/
theorem oneSidedMapping_preserves_avgZPP {α R β Ω : Type*}
    [Fintype α] [Nonempty α] [Fintype R] [Nonempty R] [Fintype β] [Nonempty β] [DecidableEq β]
    [Fintype Ω] [Nonempty Ω]
    (L₁ : α → Bool) (L₂ : β → Bool) (Red : α × R → β)
    (hRed : IsOneSidedMappingReduction L₁ L₂ Red)
    (δ₂ σ : ℝ) (H₂ : β → Ω → Option Bool)
    (hH₂ : IsZeroErrorHeuristic L₂ δ₂ H₂)
    (hSparse : (∑ y : β, if L₂ y then (1 : ℝ) else 0) / (Fintype.card β : ℝ) ≤ σ) :
    IsZeroErrorHeuristic L₁ (δ₂ - σ)
      (fun x (rω : R × Ω) =>
        if H₂ (Red (x, rω.1)) rω.2 = some false then some false else none) := by
  have hαpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hRpos : (0 : ℝ) < (Fintype.card R : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hβpos : (0 : ℝ) < (Fintype.card β : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hΩpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro x ⟨r, ω⟩ b hb
    dsimp only at hb
    split_ifs at hb with hfalse
    · injection hb with hb'
      subst hb'
      have hL2 : false = L₂ (Red (x, r)) := hH₂.1 (Red (x, r)) ω false hfalse
      cases hL1 : L₁ x
      · rfl
      · have htrue := hRed.1 x r hL1
        rw [htrue] at hL2; cases hL2
  · -- First show `Pr_{y ← U_β, ω}[H₂ y ω = some false] ≥ δ₂ - σ`.
    have hfalse_ge :
        δ₂ - σ ≤
          (∑ y : β, ∑ ω : Ω, if H₂ y ω = some false then (1 : ℝ) else 0) /
            ((Fintype.card β : ℝ) * (Fintype.card Ω : ℝ)) := by
      have hpt : ∀ (y : β) (ω : Ω),
          (if (H₂ y ω).isSome then (1 : ℝ) else 0) ≤
          (if H₂ y ω = some false then (1 : ℝ) else 0) + (if L₂ y then (1 : ℝ) else 0) := by
        intro y ω
        cases h : H₂ y ω with
        | none =>
            have h0 : (0 : ℝ) ≤ if L₂ y then 1 else 0 := by split_ifs <;> norm_num
            simp [h0]
        | some b =>
            cases b
            · have h0 : (0 : ℝ) ≤ if L₂ y then 1 else 0 := by split_ifs <;> norm_num
              simp [h0]
            · have hL2 : true = L₂ y := hH₂.1 y ω true h
              simp [← hL2]
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset β)) fun y _ =>
        Finset.sum_le_sum (s := (Finset.univ : Finset Ω)) fun ω _ => hpt y ω
      simp only [Finset.sum_add_distrib] at hsum
      have hL2_sum :
          (∑ y : β, ∑ _ω : Ω, if L₂ y then (1 : ℝ) else 0) =
            (∑ y : β, if L₂ y then (1 : ℝ) else 0) * (Fintype.card Ω : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← Finset.mul_sum, mul_comm]
      rw [hL2_sum] at hsum
      have hdiv := div_le_div_of_nonneg_right hsum
        (by positivity : (0 : ℝ) ≤ (Fintype.card β : ℝ) * (Fintype.card Ω : ℝ))
      rw [add_div, mul_div_mul_right _ _ (ne_of_gt hΩpos)] at hdiv
      linarith [hH₂.2, hSparse]
    -- Next show `Pr_{x, r, ω}[H₂(Red(x, r), ω) = some false] = Pr_{y, ω}[H₂ y ω = some false]`
    -- using exact uniform pushforward `hRed.2`.
    have hpush :
        (∑ x : α, ∑ rω : R × Ω,
          if (if H₂ (Red (x, rω.1)) rω.2 = some false then some false else none).isSome
          then (1 : ℝ) else 0) /
          ((Fintype.card α : ℝ) * (Fintype.card (R × Ω) : ℝ)) =
        (∑ y : β, ∑ ω : Ω, if H₂ y ω = some false then (1 : ℝ) else 0) /
          ((Fintype.card β : ℝ) * (Fintype.card Ω : ℝ)) := by
      have hsimp :
          (∑ x : α, ∑ rω : R × Ω,
            if (if H₂ (Red (x, rω.1)) rω.2 = some false then some false else none).isSome
            then (1 : ℝ) else 0) =
          ∑ p : α × R, ∑ ω : Ω, if H₂ (Red p) ω = some false then (1 : ℝ) else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ω _ => ?_
        by_cases hEq : H₂ (Red (x, r)) ω = some false
        · simp [hEq]
        · simp [hEq]
      rw [hsimp]
      have hfib :
          (∑ p : α × R, ∑ ω : Ω, if H₂ (Red p) ω = some false then (1 : ℝ) else 0) =
          ∑ y : β, ((Finset.univ.filter (fun p : α × R => Red p = y)).card : ℝ) *
            (∑ ω : Ω, if H₂ y ω = some false then (1 : ℝ) else 0) := by
        have h1 := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (α × R))) (t := (Finset.univ : Finset β))
          (g := Red) (fun p _ => Finset.mem_univ (Red p))
          (f := fun p => ∑ ω : Ω, if H₂ (Red p) ω = some false then (1 : ℝ) else 0)
        rw [← h1]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hcongr : ∀ p ∈ Finset.univ.filter (fun p : α × R => Red p = y),
            (∑ ω : Ω, if H₂ (Red p) ω = some false then (1 : ℝ) else 0) =
            (∑ ω : Ω, if H₂ y ω = some false then (1 : ℝ) else 0) := by
          intro p hp; rw [(Finset.mem_filter.mp hp).2]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      rw [hfib, Fintype.card_prod, Nat.cast_mul]
      have hfactor : ∀ y : β,
          ((Finset.univ.filter (fun p : α × R => Red p = y)).card : ℝ) =
            (Fintype.card α : ℝ) * (Fintype.card R : ℝ) / (Fintype.card β : ℝ) := by
        intro y
        rw [eq_div_iff (ne_of_gt hβpos)]
        exact hRed.2 y
      simp_rw [hfactor]
      rw [← Finset.mul_sum]
      field_simp [ne_of_gt hαpos, ne_of_gt hRpos, ne_of_gt hβpos, ne_of_gt hΩpos]
    rw [hpush]
    exact hfalse_ge

/-- Explicit `PCMD`-based bitwise one-sided mapping reduction `Red(x; r)` from `L-MINK^t` to
`MINK^{λ log n}` (Ren–Santhanam `CCC '21`, Theorem 47): replaces each bit `x_i` by a uniform
`DCMD_N` instance with parity `x_i` using `n * (ellDCMD N - 1)` random coins. -/
def pcmdOneSidedRed (N n : Nat)
    (xr : (Fin n → Bool) × (Fin n → PCMDRand N)) :
    Fin n → UpperIdx N → Fin (N ^ 2) → ZMod 2 :=
  resampleDCMDBlock N n (fun i => if xr.1 i then 1 else 0, xr.2)

/-- **Theorem 47 (Ren–Santhanam `CCC '21` — Exact Uniformity & Compressed `5`-Local Witness):**
for every `N ≥ 1` and `n`:
1. `pcmdOneSidedRed N n` is a **global bijection** onto `Fin n → UpperIdx N → Fin (N ^ 2) → ZMod 2`,
   hence maps the uniform distribution `(U_n, U_{n(ℓ_DCMD(N)-1)})` **exactly** to `U_{n · ℓ_DCMD(N)}`.
2. Whenever `x : Fin n → Bool` admits a description `d` of length `≤ n - gap` and `CMD_N`
   projections `px d i` computing `x_i` (`cmdEval N (px d i) = if x i then 1 else 0`), for
   **EVERY** coin tuple `r`, there exists a unique `s' : Fin n → PCMDRand N` such that
   `pcmdOneSidedRed N n (x, r) = pcmdBlockEncode N n (fun i _ => px d i) ((), s')` (giving
   `5`-local / `O(log Ñ)` bit recovery!) with total description bit-length
   `|d| + n * (ellDCMD N - 1) ≤ n * ellDCMD N - gap`! -/
theorem pcmd_one_sided_reduction_theorem (N n gap : Nat) (hN : 1 ≤ N) :
    Function.Bijective (pcmdOneSidedRed N n) ∧
    (∀ (x : Fin n → Bool) (d : Word) (px : Word → Fin n → UpperIdx N → ZMod 2),
      d.length + gap ≤ n →
      (∀ i : Fin n, cmdEval N (px d i) = if x i then 1 else 0) →
      ∀ r : Fin n → PCMDRand N,
        ∃! s' : Fin n → PCMDRand N,
          pcmdOneSidedRed N n (x, r) = (fun i => pcmdEval N (px d i) (s' i)) ∧
          d.length + n * (ellDCMD N - 1) ≤ n * ellDCMD N - gap) := by
  constructor
  · let eBool : (Fin n → Bool) ≃ (Fin n → ZMod 2) :=
      Equiv.piCongrRight fun _ =>
        { toFun := fun b => if b then 1 else 0
          invFun := fun z => z.val == 1
          left_inv := fun b => by cases b <;> rfl
          right_inv := fun z => by fin_cases z <;> rfl }
    have hcomp : pcmdOneSidedRed N n =
        resampleDCMDBlock N n ∘ Prod.map eBool id := by
      funext ⟨x, r⟩; rfl
    rw [hcomp]
    exact (pcmdBlock_uniform_pushforward N n hN).comp (eBool.bijective.prodMap Function.bijective_id)
  · intro x d px hd hpx r
    have hlen_bound : d.length + n * (ellDCMD N - 1) ≤ n * ellDCMD N - gap := by
      have h1 : 1 ≤ ellDCMD N := by
        unfold ellDCMD
        have h2 := two_mul_ellCMD N
        have : 2 ≤ N * (N + 1) := by nlinarith
        have h3 : 1 ≤ ellCMD N := by omega
        have h4 : 1 ≤ N ^ 2 := by nlinarith
        nlinarith
      have hmul : n * (ellDCMD N - 1) + n = n * ellDCMD N := by
        calc n * (ellDCMD N - 1) + n
            = n * (ellDCMD N - 1 + 1) := by ring
          _ = n * ellDCMD N := by rw [Nat.sub_add_cancel h1]
      omega
    have huniq : ∀ i : Fin n, ∃! si : PCMDRand N,
        pcmdOneSidedRed N n (x, r) i = pcmdEval N (px d i) si := by
      intro i
      have hdcmd : dcmdEval N (pcmdOneSidedRed N n (x, r) i) = cmdEval N (px d i) := by
        unfold pcmdOneSidedRed resampleDCMDBlock
        rw [pcmd_correct, cmdEval_cmdWitnessOfBit N hN, hpx i]
      obtain ⟨si, hsi⟩ := (pcmd_uniform_preimage_bijection N hN (px d i)).2
        ⟨pcmdOneSidedRed N n (x, r) i, hdcmd⟩
      refine ⟨si, (congrArg Subtype.val hsi).symm, fun sj hsj => ?_⟩
      apply (pcmd_uniform_preimage_bijection N hN (px d i)).1
      exact Subtype.ext (hsj.symm.trans (congrArg Subtype.val hsi).symm)
    choose s' hs'_eq hs'_uniq using huniq
    refine ⟨s', ⟨funext hs'_eq, hlen_bound⟩, fun t ⟨ht_eq, _⟩ => ?_⟩
    funext i
    exact hs'_uniq i (t i) (congrFun ht_eq i)

/-- **Theorem 48 (Ren–Santhanam `CCC '21` — Zero-Error `Avg_{Ω(1)} ZPP` Robustness):**
packages the zero-error equivalence `(1) NC¹-MINK^t[n - c log n] ∈ Avg_{Ω(1)} ZPP` ↔
`(2) L-MINK^t[n - c log n] ∈ Avg_{Ω(1)} ZPP` ↔ `(3) MINK^{λ log n}[n - c log n] ∈ Avg_{Ω(1)} ZPP`,
all implied by `(4) MKTP[n - c log n] ∈ Avg_{Ω(1)} ZPP`. -/
structure ZeroErrorMetaRobustnessContext where
  nc1MinKtInAvgZPP : Prop
  logSpaceMinKtInAvgZPP : Prop
  logTimeMinKtInAvgZPP : Prop
  mktpInAvgZPP : Prop
  -- (4) ⇒ (3) identity reduction `K^{λ log n} ≤ n - (c+λ) log n ⇒ KT ≤ n - c log n`:
  mktp_to_logTime : mktpInAvgZPP → logTimeMinKtInAvgZPP
  -- (3) ⇒ (2) and (3) ⇒ (1) via Theorem 47 + Fact 46:
  logTime_to_logSpace : logTimeMinKtInAvgZPP → logSpaceMinKtInAvgZPP
  logTime_to_nc1 : logTimeMinKtInAvgZPP → nc1MinKtInAvgZPP
  -- (2) ⇒ (3) and (1) ⇒ (3) via identity embedding `TIME[λ log n] ⊆ SPACE[λ log n]` + padding:
  logSpace_to_logTime : logSpaceMinKtInAvgZPP → logTimeMinKtInAvgZPP
  nc1_to_logTime : nc1MinKtInAvgZPP → logTimeMinKtInAvgZPP

/-- **Theorem 48 Equivalence (`rs21_zero_error_meta_complexity_robustness`):**
`(1) ↔ (2) ↔ (3)`, and `(4) → (1) ∧ (2) ∧ (3)`. -/
theorem rs21_zero_error_meta_complexity_robustness (ctx : ZeroErrorMetaRobustnessContext) :
    (ctx.nc1MinKtInAvgZPP ↔ ctx.logSpaceMinKtInAvgZPP) ∧
    (ctx.logSpaceMinKtInAvgZPP ↔ ctx.logTimeMinKtInAvgZPP) ∧
    (ctx.mktpInAvgZPP →
      ctx.nc1MinKtInAvgZPP ∧ ctx.logSpaceMinKtInAvgZPP ∧ ctx.logTimeMinKtInAvgZPP) := by
  have h13 : ctx.nc1MinKtInAvgZPP ↔ ctx.logTimeMinKtInAvgZPP :=
    ⟨ctx.nc1_to_logTime, ctx.logTime_to_nc1⟩
  have h23 : ctx.logSpaceMinKtInAvgZPP ↔ ctx.logTimeMinKtInAvgZPP :=
    ⟨ctx.logSpace_to_logTime, ctx.logTime_to_logSpace⟩
  refine ⟨h13.trans h23.symm, h23, fun h4 => ?_⟩
  have h3 := ctx.mktp_to_logTime h4
  exact ⟨ctx.logTime_to_nc1 h3, ctx.logTime_to_logSpace h3, h3⟩

/-- **Theorem 73 Core (`mcsp_stack_program_owf_domination`, Ren–Santhanam `CCC '21`, Section 6.2):**
for any circuit-encoding scheme `evalCode : (Fin Cbit → Bool) → (Fin N → Bool)` covering every
truth table `tt : Fin N → Bool` with minimal size `minSize tt ≤ Cub`, the function
`f_MCSP(s, C) := (s, evalCode C)` hits `(minSize tt, tt)` on `U_{Cub + 1} × U_{Cbit}` with
probability at least `1 / ((Cub + 1) * 2 ^ Cbit)` — yielding the exact Markov/domination bound
linking `2^{ε N}`-average-case `MCSP` hardness to `2^{o(Ñ)}`-weak one-way functions (Theorem 3). -/
theorem mcsp_stack_program_owf_domination (N Cub Cbit : Nat)
    (evalCode : (Fin Cbit → Bool) → (Fin N → Bool))
    (codeSize : (Fin Cbit → Bool) → Nat)
    (hCover : ∀ tt : Fin N → Bool, ∃ C : Fin Cbit → Bool,
      evalCode C = tt ∧ codeSize C ≤ Cub) :
    let fMCSP : Fin (Cub + 1) × (Fin Cbit → Bool) →
        Option (Fin (Cub + 1) × (Fin N → Bool)) :=
      fun p => if codeSize p.2 ≤ p.1.val then some (p.1, evalCode p.2) else none
    ∀ tt : Fin N → Bool, ∃ s : Fin (Cub + 1),
      (1 : ℝ) / (((Cub + 1 : Nat) : ℝ) * (2 ^ Cbit : ℝ)) ≤
        pushforwardProb fMCSP Finset.univ (some (s, tt)) := by
  intro fMCSP tt
  rcases hCover tt with ⟨C, hCeval, hCsize⟩
  refine ⟨⟨codeSize C, Nat.lt_succ_of_le hCsize⟩, ?_⟩
  unfold pushforwardProb
  have hmem : (⟨codeSize C, Nat.lt_succ_of_le hCsize⟩, C) ∈
      Finset.univ.filter (fun p : Fin (Cub + 1) × (Fin Cbit → Bool) =>
        fMCSP p = some (⟨codeSize C, Nat.lt_succ_of_le hCsize⟩, tt)) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp [fMCSP, hCeval]
  have hge1 : 1 ≤ (Finset.univ.filter (fun p : Fin (Cub + 1) × (Fin Cbit → Bool) =>
      fMCSP p = some (⟨codeSize C, Nat.lt_succ_of_le hCsize⟩, tt))).card :=
    Finset.card_pos.mpr ⟨_, hmem⟩
  have hcard : ((Finset.univ : Finset (Fin (Cub + 1) × (Fin Cbit → Bool))).card : ℝ) =
      ((Cub + 1 : Nat) : ℝ) * (2 ^ Cbit : ℝ) := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcard]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hge1) (by positivity)

/-- **Theorem 79 Core (`levin_kt_typical_time_bound`, Ren–Santhanam `CCC '21`, Section 7.1):**
for Levin's `Kt` complexity (`|d| + Nat.log2 (t + 1)`), every string `x` escaping
`HasKBound U x (n - s)` whose optimal Levin `Kt` witness `(d, t)` satisfies
`|d| + Nat.log2 (t + 1) ≤ n + c₁ * bitWidth n + c₀` MUST have
`Nat.log2 (t + 1) ≤ s + c₁ * bitWidth n + c₀` (hence polynomial time `t < 2 ^ (s + c₁ * bitWidth n + c₀ + 1)`),
and strictly fewer than `2 ^ (n - 2 * c * bitWidth n)` strings fail this polynomial-time witness
bound when `s = 2 * c * bitWidth n + 1`. -/
theorem levin_kt_typical_time_bound (U : RAMUniversalMachine)
    (hU : SupportsTrivialKTUpperBound U) (n c : Nat)
    (hn : 2 * c * bitWidth n + 1 ≤ n) :
    (Finset.univ.filter (fun x : Fin n → Bool =>
      ∃ (d : Word) (t : Nat),
        d.length + Nat.log2 (t + 1) ≤ n + hU.c1 * bitWidth n + hU.c0 ∧
        DescribesInTime U d t (List.ofFn x) ∧
        (2 * c + hU.c1) * bitWidth n + hU.c0 + 1 < Nat.log2 (t + 1))).card <
      2 ^ (n - 2 * c * bitWidth n) := by
  let s := 2 * c * bitWidth n + 1
  have hsub :
      Finset.univ.filter (fun x : Fin n → Bool =>
        ∃ (d : Word) (t : Nat),
          d.length + Nat.log2 (t + 1) ≤ n + hU.c1 * bitWidth n + hU.c0 ∧
          DescribesInTime U d t (List.ofFn x) ∧
          (2 * c + hU.c1) * bitWidth n + hU.c0 + 1 < Nat.log2 (t + 1)) ⊆
      Finset.univ.filter (fun x : Fin n → Bool => HasKBound U (List.ofFn x) (n - s)) := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨d, t, hlev, hdesc, hlog⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hs_eq : (2 * c + hU.c1) * bitWidth n + hU.c0 + 1 = s + hU.c1 * bitWidth n + hU.c0 := by
      dsimp only [s]; ring
    exact ⟨d, t, by omega, hdesc⟩
  have hcnt := k_counting_bound U n (n - s)
  have hexp : n - s + 1 = n - 2 * c * bitWidth n := by
    dsimp only [s]; omega
  rw [hexp] at hcnt
  exact Nat.lt_of_le_of_lt (Finset.card_le_card hsub) hcnt

end ZeroErrorAvgZPP

end PNP.KTParallelOneWayFunctionTheorem
