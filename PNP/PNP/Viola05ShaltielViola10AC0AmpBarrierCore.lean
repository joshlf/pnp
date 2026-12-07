/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.AC0ParityLowerBound
import PNP.AC0AverageSensitivityBoppana97Atlas

/-!
# Constant-Depth Amplification Barriers (`Viola '05`, `Shaltiel–Viola '10`) & `AIK '06` `NC⁰` Foil

This module formalizes three tightly linked results governing the constant-depth complexity of
black-box hardness amplification and pseudorandom generators, together with the non-black-box
randomized-encoding escape route:

1. **Viola (2005) — Noise-Sensitivity Collapse of Black-Box `AC⁰` Amplification & PRGs (`Section 1`):**
   Following Emanuele Viola (*"The Complexity of Constructing Pseudorandom Generators from Hard
   Functions"*, *Comput. Complex.* 13(3–4):147–188, 2005, `doi:10.1007/s00037-004-0187-1`,
   `ECCC:TR04-020`; and *"On Constructing Parallel Pseudorandom Generators from One-Way Functions"*,
   *CCC 2005*, pp. 183–197, `doi:10.1109/CCC.2005.16`), we prove the exact finite hybrid-flip noise
   sensitivity inequality `noiseSens δ f ≤ δ * avgSens f` (`noiseSens_le_mul_avgSens`) for every
   Boolean function `f : (Fin N → Bool) → Bool` and noise rate `0 ≤ δ ≤ 1`. Composing with
   `Boppana97AC0AvgSensTheorem.boppana97_ac0_avgSens_bound` yields unconditional black-box collapse
   theorems for both constant-depth `AC⁰` hardness amplifiers (`viola05_ac0_amp_noise_collapse`)
   and constant-depth `AC⁰` PRGs (`viola05_ac0_prg_noise_collapse`): a `δ`-noisy oracle copy `f'`
   approximates the amplified function to error `≤ δ * (896 * (log₂ s + 1))^(d - 1)` and breaks the
   PRG with advantage `≥ 1 - 2^(-(m - ℓ)) - m * δ * (896 * (log₂ s + 1))^(d - 1)` without exposing
   the corrupted `δ`-fraction of `f`.
2. **Shaltiel & Viola (2010) — Coin-Distinguishing Reduction, `MAJ` Necessity, & `MAJ ∉ AC⁰[3]`
   (`Section 2`):**
   Following Ronen Shaltiel and Emanuele Viola (*"Hardness Amplification Proofs Require Majority"*,
   *SIAM J. Comput.* 39(7):3122–3154, 2010, `doi:10.1137/080735096`, `ECCC:TR07-130`), we formalize:
   - The exact non-adaptive noise-oracle-to-coin-distinguishing reduction
     (`shaltiel_viola_noise_oracle_to_coin_distinguisher`): any non-adaptive black-box reduction
     distinguishing a `(1/2 + ε)`-agreement noise oracle from a fair-coin oracle yields a circuit
     of the same depth/class distinguishing `Ber(1/2 + ε)^q` from `Ber(1/2)^q`.
   - The exact finite Neyman–Pearson optimality theorem over `ℚ` (`neyman_pearson_maj_optimal`):
     among all Boolean functions on `Fin q → Bool`, `majVec` maximizes `Ber(1/2 + ε)` vs.
     `Ber(1/2 - ε)` coin-distinguishing advantage.
   - The exact algebraic Margulis–Russo polynomial derivative identity over `Polynomial ℚ`
     (`margulis_russo_polynomial_identity`).
   - Exact finite rational witnesses at `ε = 1 / 10`, `q = 15` comparing `MAJ_15` against
     `Tribes_{5,3}` in both coin-distinguishing advantage and `p = 1 / 2` average sensitivity
     (`witness_sv10_maj15_vs_tribes53_coin_gap`, `witness_sv10_maj15_vs_tribes53_avgSens`).
   - An unconditional reduction from `parityWord` to `majWord` inside `AC⁰` (`+2` depth, linear
     overhead), compiling `PNP.AC0ParityLowerBound.parity_not_in_AC0` directly into
     **`majWord_not_in_AC0_mod3`**: `MAJ ∉ AC⁰[3]` (explaining why constant-depth `AC⁰[p]`
     reductions hit a wall while `TC⁰` bootstrapping succeeds via `MAJ` gates).
3. **Non-Black-Box Foil — Applebaum, Ishai, & Kushilevitz (`SICOMP '06`) `NC⁰_3` Randomized
   Encodings (`Section 3`):**
   Following Benny Applebaum, Yuval Ishai, and Eyal Kushilevitz (*"Cryptography in `NC⁰`"*,
   *SIAM J. Comput.* 36(4):845–888, 2006, `doi:10.1137/S0097539705446950`), we formalize
   stretch-preserving perfect randomized encodings (`StretchPreservingRE`), prove exact PRG
   security preservation (`aik06_re_preserves_prg_security`), construct the explicit locality-`3`
   (`NC⁰_3`) perfect randomized encoding of `PARITY` (`parityRE`, `parityRE_locality_le_three`,
   `parityRE_correct`, `parityRE_perfect_privacy`), and compile any parity-layer PRG into a
   stretch-preserving `NC⁰_3` PRG (`aik06_parity_layer_prg_to_nc0`).

## Prior Art & Scope Boundary
Related Lean 4 formalizations of computational cryptographic reductions (one-way functions,
PRGs, Naor–Yung UOWHFs, and garbled-circuit size lower bounds) exist in the open-source
`cslib-frontier` project (`https://github.com/cslib-community/cslib-frontier`, specifically
`Crypto/Computational/{OneWay/*,OneWayToPRG,PRGToOneWay,NaorYungUOWHF}` and
`Primitives/Garbling/SizeLowerBound.lean`). The present module focuses specifically on
constant-depth black-box amplification barriers (`Viola '05`, `Shaltiel–Viola '10`), `MAJ ∉ AC⁰[3]`,
and the `AIK '06` non-black-box `NC⁰` foil. All impossibility results are strictly black-box or
constant-depth (`AC⁰` / `AC⁰[3]`); we make zero claims of unrelativized `P ≠ NP` or non-black-box
impossibility.
-/

set_option autoImplicit false

namespace PNP.Viola05ShaltielViola10AC0AmpBarrierCore

open scoped BigOperators
open PNP.Boppana97AverageSensitivityCore
open PNP.Boppana97AC0AvgSensTheorem
open PNP.AC0ParityLowerBound hiding parityVec
open PNP.AC0AverageSensitivityBoppana97Atlas

/-! ## Section 1: Viola (2005) — Noise-Sensitivity Collapse of Black-Box `AC⁰` Amplification & PRGs -/

/-- Bitwise XOR of two Boolean vectors on `Fin N`. -/
def xorBoolVec {N : ℕ} (x e : Fin N → Bool) : Fin N → Bool :=
  fun i => xor (x i) (e i)

/-- Independent coordinate noise probability weight: each coordinate `e i = true` occurs with
probability `δ` and `e i = false` with probability `1 - δ`. -/
noncomputable def noiseMaskProb (N : ℕ) (δ : ℝ) (e : Fin N → Bool) : ℝ :=
  ∏ i : Fin N, if e i then δ else 1 - δ

/-- Exact finite `δ`-noise sensitivity of a Boolean function `f : (Fin N → Bool) → Bool`:
the probability over uniform `x` and `δ`-biased flip mask `e` that `f (x ⊕ e) ≠ f x`. -/
noncomputable def noiseSens {N : ℕ} (δ : ℝ) (f : (Fin N → Bool) → Bool) : ℝ :=
  (2 : ℝ)⁻¹ ^ N * ∑ x : Fin N → Bool, ∑ e : Fin N → Bool,
    noiseMaskProb N δ e * (if f (xorBoolVec x e) ≠ f x then (1 : ℝ) else 0)

/-- `k`-step hybrid between `x` (at `k = 0`) and `xorBoolVec x e` (at `k = N`), applying the noise
mask `e` strictly on coordinates `i.1 < k`. -/
def hybridXor {N : ℕ} (k : ℕ) (x e : Fin N → Bool) : Fin N → Bool :=
  fun i => if i.1 < k then xor (x i) (e i) else x i

private theorem hybridXor_zero {N : ℕ} (x e : Fin N → Bool) : hybridXor 0 x e = x := by
  funext i; simp [hybridXor]

private theorem hybridXor_full {N : ℕ} (x e : Fin N → Bool) :
    hybridXor N x e = xorBoolVec x e := by
  funext i; simp [hybridXor, xorBoolVec, i.2]

private theorem hybridXor_succ_false {N : ℕ} (x e : Fin N → Bool) (k : Fin N)
    (he : e k = false) : hybridXor (k.1 + 1) x e = hybridXor k.1 x e := by
  funext i
  by_cases hi : i.1 < k.1
  · have hlt : i.1 < k.1 + 1 := Nat.lt_succ_of_lt hi
    simp [hybridXor, hi, hlt]
  · by_cases heq : i.1 = k.1
    · have hik : i = k := Fin.ext heq
      subst hik
      simp [hybridXor, he]
    · have hge : ¬ (i.1 < k.1 + 1) := by omega
      simp [hybridXor, hi, hge]

private theorem hybridXor_succ_true {N : ℕ} (x e : Fin N → Bool) (k : Fin N)
    (he : e k = true) : hybridXor (k.1 + 1) x e = flipBit (hybridXor k.1 x e) k := by
  funext i
  by_cases hik : i = k
  · subst hik
    simp [hybridXor, flipBit, he]
  · have hne : i.1 ≠ k.1 := fun h => hik (Fin.ext h)
    have hiff : i.1 < k.1 + 1 ↔ i.1 < k.1 := by omega
    simp [hybridXor, flipBit, hik, hiff]

private def hybridXorEquiv {N : ℕ} (k : ℕ) (e : Fin N → Bool) :
    Equiv.Perm (Fin N → Bool) where
  toFun x := hybridXor k x e
  invFun x := hybridXor k x e
  left_inv x := by
    funext i
    by_cases hi : i.1 < k
    · simp [hybridXor, hi]
    · simp [hybridXor, hi]
  right_inv x := by
    funext i
    by_cases hi : i.1 < k
    · simp [hybridXor, hi]
    · simp [hybridXor, hi]

private theorem bool_ne_telescope {N : ℕ} (g : ℕ → Bool) :
    (if g N ≠ g 0 then (1 : ℝ) else 0) ≤
      ∑ k : Fin N, if g (k.1 + 1) ≠ g k.1 then (1 : ℝ) else 0 := by
  by_cases h : g N = g 0
  · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte]
    exact Finset.sum_nonneg (fun k _ => by split_ifs <;> norm_num)
  · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte]
    have hex : ∃ k : Fin N, g (k.1 + 1) ≠ g k.1 := by
      by_contra hall
      push Not at hall
      have hconst : ∀ m ≤ N, g m = g 0 := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ih =>
            have hlt : m < N := by omega
            exact (hall ⟨m, hlt⟩).trans (ih (by omega))
      exact h (hconst N le_rfl)
    obtain ⟨k₀, hk₀⟩ := hex
    have hsingle : (1 : ℝ) = if g (k₀.1 + 1) ≠ g k₀.1 then 1 else 0 := by
      simp [hk₀]
    calc (1 : ℝ) = if g (k₀.1 + 1) ≠ g k₀.1 then 1 else 0 := hsingle
      _ ≤ ∑ k : Fin N, if g (k.1 + 1) ≠ g k.1 then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun k : Fin N => if g (k.1 + 1) ≠ g k.1 then (1 : ℝ) else 0)
              (fun k _ => by split_ifs <;> norm_num) (Finset.mem_univ k₀)

private theorem sum_noiseMaskProb_eq_one (N : ℕ) (δ : ℝ) :
    ∑ e : Fin N → Bool, noiseMaskProb N δ e = 1 := by
  unfold noiseMaskProb
  rw [← Fintype.prod_sum (fun (_ : Fin N) (b : Bool) => if b then δ else 1 - δ)]
  simp

private theorem sum_noiseMaskProb_coord_true {N : ℕ} (δ : ℝ) (k : Fin N) :
    ∑ e : Fin N → Bool, (if e k = true then noiseMaskProb N δ e else 0) = δ := by
  have hsplit : ∀ e : Fin N → Bool,
      noiseMaskProb N δ e =
        (if e k then δ else 1 - δ) * (∏ j ∈ Finset.univ.erase k, if e j then δ else 1 - δ) := by
    intro e
    unfold noiseMaskProb
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have hsum_eq :
      ∑ e : Fin N → Bool, (if e k = true then noiseMaskProb N δ e else 0) =
        ∑ e : Fin N → Bool,
          (if e k then δ else 0) * (∏ j ∈ Finset.univ.erase k, if e j then δ else 1 - δ) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hsplit e]
    cases e k <;> simp
  rw [hsum_eq]
  let f : (i : Fin N) → Bool → ℝ := fun i b =>
    if i = k then (if b then δ else 0) else (if b then δ else 1 - δ)
  have hprod : ∀ e : Fin N → Bool,
      (if e k then δ else 0) * (∏ j ∈ Finset.univ.erase k, if e j then δ else 1 - δ) =
        ∏ i : Fin N, f i (e i) := by
    intro e
    rw [← Finset.mul_prod_erase Finset.univ (fun i => f i (e i)) (Finset.mem_univ k)]
    congr 1
    · simp [f]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ k := (Finset.mem_erase.mp hj).1
      simp [f, hne]
  simp_rw [hprod]
  rw [← Fintype.prod_sum f]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have hk_sum : ∑ b : Bool, f k b = δ := by simp [f]
  have hrest : ∀ j ∈ Finset.univ.erase k, ∑ b : Bool, f j b = 1 := by
    intro j hj
    have hne : j ≠ k := (Finset.mem_erase.mp hj).1
    simp [f, hne]
  rw [hk_sum, Finset.prod_eq_one hrest, mul_one]

/-- **Exact Hybrid-Telescoping Noise-Sensitivity Bound (`noiseSens_le_mul_avgSens`):**
For EVERY Boolean function `f : (Fin N → Bool) → Bool` and every noise rate `0 ≤ δ ≤ 1`,
`noiseSens δ f ≤ δ * avgSens f`. -/
theorem noiseSens_le_mul_avgSens {N : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (f : (Fin N → Bool) → Bool) :
    noiseSens δ f ≤ δ * avgSens f := by
  have hnn : ∀ e : Fin N → Bool, 0 ≤ noiseMaskProb N δ e := by
    intro e
    unfold noiseMaskProb
    exact Finset.prod_nonneg (fun i _ => by cases e i <;> simp <;> linarith)
  have htele : ∀ x e : Fin N → Bool,
      noiseMaskProb N δ e * (if f (xorBoolVec x e) ≠ f x then (1 : ℝ) else 0) ≤
        ∑ k : Fin N,
          noiseMaskProb N δ e * (if f (hybridXor (k.1 + 1) x e) ≠ f (hybridXor k.1 x e)
            then (1 : ℝ) else 0) := by
    intro x e
    rw [← Finset.mul_sum]
    have ht := bool_ne_telescope (N := N) (fun m => f (hybridXor m x e))
    rw [hybridXor_zero, hybridXor_full] at ht
    exact mul_le_mul_of_nonneg_left ht (hnn e)
  have hstep :
      noiseSens δ f ≤
        (2 : ℝ)⁻¹ ^ N * ∑ x : Fin N → Bool, ∑ e : Fin N → Bool, ∑ k : Fin N,
          noiseMaskProb N δ e * (if f (hybridXor (k.1 + 1) x e) ≠ f (hybridXor k.1 x e)
            then (1 : ℝ) else 0) := by
    unfold noiseSens
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun e _ => htele x e)
      (by positivity)
  have hswap :
      (2 : ℝ)⁻¹ ^ N * ∑ x : Fin N → Bool, ∑ e : Fin N → Bool, ∑ k : Fin N,
          noiseMaskProb N δ e * (if f (hybridXor (k.1 + 1) x e) ≠ f (hybridXor k.1 x e)
            then (1 : ℝ) else 0) =
        ∑ k : Fin N, δ * coordInf f k := by
    have hcomm1 :
        ∑ x : Fin N → Bool, ∑ e : Fin N → Bool, ∑ k : Fin N,
            noiseMaskProb N δ e * (if f (hybridXor (k.1 + 1) x e) ≠ f (hybridXor k.1 x e)
              then (1 : ℝ) else 0) =
          ∑ k : Fin N, ∑ e : Fin N → Bool, noiseMaskProb N δ e *
            ∑ x : Fin N → Bool,
              (if f (hybridXor (k.1 + 1) x e) ≠ f (hybridXor k.1 x e) then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm]
      trans (∑ e : Fin N → Bool, ∑ k : Fin N, ∑ x : Fin N → Bool,
          noiseMaskProb N δ e * (if f (hybridXor (k.1 + 1) x e) ≠ f (hybridXor k.1 x e)
            then (1 : ℝ) else 0))
      · refine Finset.sum_congr rfl fun e _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
    rw [hcomm1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hinner : ∀ e : Fin N → Bool,
        (2 : ℝ)⁻¹ ^ N * (noiseMaskProb N δ e *
          ∑ x : Fin N → Bool,
            (if f (hybridXor (k.1 + 1) x e) ≠ f (hybridXor k.1 x e) then (1 : ℝ) else 0)) =
          (if e k = true then noiseMaskProb N δ e else 0) * coordInf f k := by
      intro e
      cases he : e k with
      | false =>
          have h0 : ∀ x : Fin N → Bool,
              (if f (hybridXor (k.1 + 1) x e) ≠ f (hybridXor k.1 x e) then (1 : ℝ) else 0) = 0 := by
            intro x
            rw [hybridXor_succ_false x e k he]
            simp
          simp [h0]
      | true =>
          simp only [↓reduceIte]
          have hbij :
              ∑ x : Fin N → Bool,
                (if f (hybridXor (k.1 + 1) x e) ≠ f (hybridXor k.1 x e) then (1 : ℝ) else 0) =
              ∑ y : Fin N → Bool, (if f (flipBit y k) ≠ f y then (1 : ℝ) else 0) := by
            refine Fintype.sum_equiv (hybridXorEquiv k.1 e) _ _ fun x => ?_
            simp only [hybridXorEquiv, Equiv.coe_fn_mk, hybridXor_succ_true x e k he]
            rfl
          rw [hbij]
          have hcard :
              ∑ y : Fin N → Bool, (if f (flipBit y k) ≠ f y then (1 : ℝ) else 0) =
                ((Finset.univ.filter (fun y : Fin N → Bool => f (flipBit y k) ≠ f y)).card : ℝ) := by
            rw [Finset.card_filter]
            push_cast
            rfl
          rw [hcard]
          unfold coordInf
          ring
    rw [Finset.mul_sum]
    simp_rw [hinner]
    rw [← Finset.sum_mul, sum_noiseMaskProb_coord_true δ k]
  rw [hswap, ← Finset.mul_sum, ← avgSens_eq_sum_inf] at hstep
  exact hstep

/-- **Viola (2005, `ECCC:TR04-020`) Black-Box `AC⁰` Hardness Amplification Collapse
(`viola05_ac0_amp_noise_collapse`):**
Let `Amp : Fin M → DeMorganAC0 N` be ANY black-box `AC⁰` hardness amplifier (depth `≤ d`, size `≤ s`,
with `2 ≤ d`, `2 ≤ s`, `1 ≤ M`) computing an `M`-bit amplified truth table from an `N`-bit oracle `f`.
Under independent `δ`-noise (`0 ≤ δ ≤ 1`), the expected disagreement between `Amp^f` and the
corrupted-oracle predictor `Amp^{f ⊕ e}` satisfies:
1. Per-coordinate: `noiseSens δ (Amp y).eval ≤ δ * (896 * (Real.logb 2 s + 1)) ^ (d - 1)`;
2. Averaged over `y : Fin M`, there exists an oracle-noise pair `(f, e)` (in fact on average over
   uniform `f` and `δ`-noisy `e`) for which `Amp^{f ⊕ e}` disagrees with `Amp^f` on at most
   `δ * (896 * (Real.logb 2 s + 1)) ^ (d - 1)` fraction of outputs—blocking black-box `AC⁰`
   amplification beyond `1 / polylog(s)` error! -/
theorem viola05_ac0_amp_noise_collapse {N M d s : ℕ} (hM : 1 ≤ M) (hd : 2 ≤ d) (hs : 2 ≤ s)
    (Amp : Fin M → DeMorganAC0 N)
    (hwf : ∀ y, (Amp y).WellFormed) (hdep : ∀ y, (Amp y).depth ≤ d)
    (hlen : ∀ y, (Amp y).gates.length ≤ s)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (∀ y : Fin M, noiseSens δ (Amp y).eval ≤ δ * (896 * (Real.logb 2 (s : ℝ) + 1)) ^ (d - 1)) ∧
    ((∑ y : Fin M, noiseSens δ (Amp y).eval) / (M : ℝ) ≤
      δ * (896 * (Real.logb 2 (s : ℝ) + 1)) ^ (d - 1)) := by
  have hpt : ∀ y : Fin M,
      noiseSens δ (Amp y).eval ≤ δ * (896 * (Real.logb 2 (s : ℝ) + 1)) ^ (d - 1) := by
    intro y
    exact le_trans (noiseSens_le_mul_avgSens hδ0 hδ1 (Amp y).eval)
      (mul_le_mul_of_nonneg_left
        (boppana97_ac0_avgSens_bound hd hs (Amp y) (hwf y) (hdep y) (hlen y)) hδ0)
  refine ⟨hpt, ?_⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  rw [div_le_iff₀ hMpos]
  calc ∑ y : Fin M, noiseSens δ (Amp y).eval
    _ ≤ ∑ _y : Fin M, (δ * (896 * (Real.logb 2 (s : ℝ) + 1)) ^ (d - 1)) :=
          Finset.sum_le_sum (fun y _ => hpt y)
    _ = (M : ℝ) * (δ * (896 * (Real.logb 2 (s : ℝ) + 1)) ^ (d - 1)) := by
          simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_fin]
    _ = δ * (896 * (Real.logb 2 (s : ℝ) + 1)) ^ (d - 1) * (M : ℝ) := by ring

/-- Output vector of an `AC⁰` black-box PRG `G : Fin (2 ^ ℓ) → Fin m → DeMorganAC0 N` on oracle `f`
and seed `z`. -/
def ac0PRGOut {N ℓ m : ℕ} (G : Fin (2 ^ ℓ) → Fin m → DeMorganAC0 N)
    (f : Fin N → Bool) (z : Fin (2 ^ ℓ)) : Fin m → Bool :=
  fun j => (G z j).eval f

/-- Corrupted-oracle range distinguisher `D_{f'}` for an `AC⁰` PRG: accepts `w : Fin m → Bool`
iff `w` lies in the image of `ac0PRGOut G f'`. Depends ONLY on the corrupted oracle `f'`. -/
def ac0PRGNoisyDist {N ℓ m : ℕ} (G : Fin (2 ^ ℓ) → Fin m → DeMorganAC0 N)
    (f' : Fin N → Bool) (w : Fin m → Bool) : Bool :=
  decide (∃ z : Fin (2 ^ ℓ), ac0PRGOut G f' z = w)

/-- **Viola (2005, `CCC '05`) Black-Box `AC⁰` PRG Impossibility (`viola05_ac0_prg_noise_collapse`):**
Let `G : Fin (2 ^ ℓ) → Fin m → DeMorganAC0 N` be ANY black-box `AC⁰` PRG (depth `≤ d`, size `≤ s`,
`2 ≤ d`, `2 ≤ s`, `ℓ < m`) stretching `ℓ` seed bits to `m` output bits from an `N`-bit oracle `f`.
Then for EVERY noise rate `0 ≤ δ ≤ 1`:
1. For EVERY corrupted oracle `f'`, the `f'`-only distinguisher `ac0PRGNoisyDist G f'` accepts
   at most `2 ^ ℓ` out of `2 ^ m` uniform strings (acceptance rate `≤ (1/2) ^ (m - ℓ)`);
2. On any seed `z`, the `δ`-noise output disagreement probability `Pr_{f, e}[G^f(z) ≠ G^{f ⊕ e}(z)]`
   is at most `m * δ * (896 * (Real.logb 2 s + 1)) ^ (d - 1)`;
3. Hence the expected distinguishing advantage of `ac0PRGNoisyDist G (f ⊕ e)` on `G^f(z)` vs.
   uniform `U_m` is at least `1 - (1 / 2) ^ (m - ℓ) - m * δ * (896 * (Real.logb 2 s + 1)) ^ (d - 1)`. -/
theorem viola05_ac0_prg_noise_collapse {N ℓ m d s : ℕ} (hℓm : ℓ ≤ m) (hd : 2 ≤ d) (hs : 2 ≤ s)
    (G : Fin (2 ^ ℓ) → Fin m → DeMorganAC0 N)
    (hwf : ∀ z j, (G z j).WellFormed) (hdep : ∀ z j, (G z j).depth ≤ d)
    (hlen : ∀ z j, (G z j).gates.length ≤ s)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (∀ f' : Fin N → Bool,
      ((Finset.univ.filter (fun w : Fin m → Bool => ac0PRGNoisyDist G f' w = true)).card : ℝ) /
        ((2 ^ m : ℕ) : ℝ) ≤ (1 / 2 : ℝ) ^ (m - ℓ)) ∧
    (∀ z : Fin (2 ^ ℓ),
      (2 : ℝ)⁻¹ ^ N * ∑ f : Fin N → Bool, ∑ e : Fin N → Bool,
        noiseMaskProb N δ e * (if ac0PRGOut G (xorBoolVec f e) z ≠ ac0PRGOut G f z then (1 : ℝ) else 0) ≤
          (m : ℝ) * δ * (896 * (Real.logb 2 (s : ℝ) + 1)) ^ (d - 1)) ∧
    (∀ z : Fin (2 ^ ℓ),
      1 - (1 / 2 : ℝ) ^ (m - ℓ) - (m : ℝ) * δ * (896 * (Real.logb 2 (s : ℝ) + 1)) ^ (d - 1) ≤
        (2 : ℝ)⁻¹ ^ N * ∑ f : Fin N → Bool, ∑ e : Fin N → Bool,
          noiseMaskProb N δ e *
            ((if ac0PRGNoisyDist G (xorBoolVec f e) (ac0PRGOut G f z) = true then (1 : ℝ) else 0) -
              ((Finset.univ.filter (fun w : Fin m → Bool =>
                ac0PRGNoisyDist G (xorBoolVec f e) w = true)).card : ℝ) / ((2 ^ m : ℕ) : ℝ))) := by
  have hunif : ∀ f' : Fin N → Bool,
      ((Finset.univ.filter (fun w : Fin m → Bool => ac0PRGNoisyDist G f' w = true)).card : ℝ) /
        ((2 ^ m : ℕ) : ℝ) ≤ (1 / 2 : ℝ) ^ (m - ℓ) := by
    intro f'
    have hsub : Finset.univ.filter (fun w : Fin m → Bool => ac0PRGNoisyDist G f' w = true) ⊆
        Finset.univ.image (ac0PRGOut G f') := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ac0PRGNoisyDist,
        decide_eq_true_eq] at hw
      rcases hw with ⟨z, rfl⟩
      exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩
    have hcard : (Finset.univ.filter (fun w : Fin m → Bool =>
        ac0PRGNoisyDist G f' w = true)).card ≤ 2 ^ ℓ := by
      calc (Finset.univ.filter (fun w : Fin m → Bool => ac0PRGNoisyDist G f' w = true)).card
        _ ≤ (Finset.univ.image (ac0PRGOut G f')).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin (2 ^ ℓ))).card := Finset.card_image_le
        _ = 2 ^ ℓ := by simp [Fintype.card_fin]
    have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    rw [one_div, inv_pow, div_le_iff₀ h2m_pos]
    have hcard_r : ((Finset.univ.filter (fun w : Fin m → Bool =>
        ac0PRGNoisyDist G f' w = true)).card : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      exact_mod_cast hcard
    have hpow : ((2 ^ (m - ℓ) : ℝ)⁻¹) * ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ ℓ := by
      have hm : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - ℓ) * (2 : ℝ) ^ ℓ := by
        rw [← pow_add, Nat.sub_add_cancel hℓm]
      push_cast
      rw [hm, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    rw [hpow]
    exact hcard_r
  have hnn : ∀ e : Fin N → Bool, 0 ≤ noiseMaskProb N δ e := by
    intro e
    unfold noiseMaskProb
    exact Finset.prod_nonneg (fun i _ => by cases e i <;> simp <;> linarith)
  have hdis : ∀ z : Fin (2 ^ ℓ),
      (2 : ℝ)⁻¹ ^ N * ∑ f : Fin N → Bool, ∑ e : Fin N → Bool,
        noiseMaskProb N δ e * (if ac0PRGOut G (xorBoolVec f e) z ≠ ac0PRGOut G f z then (1 : ℝ) else 0) ≤
          (m : ℝ) * δ * (896 * (Real.logb 2 (s : ℝ) + 1)) ^ (d - 1) := by
    intro z
    have hpt : ∀ f e : Fin N → Bool,
        noiseMaskProb N δ e *
          (if ac0PRGOut G (xorBoolVec f e) z ≠ ac0PRGOut G f z then (1 : ℝ) else 0) ≤
          ∑ j : Fin m, noiseMaskProb N δ e *
            (if (G z j).eval (xorBoolVec f e) ≠ (G z j).eval f then (1 : ℝ) else 0) := by
      intro f e
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hnn e)
      by_cases hne : ac0PRGOut G (xorBoolVec f e) z = ac0PRGOut G f z
      · simp only [hne, ne_eq, not_true_eq_false, ↓reduceIte]
        exact Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)
      · simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte]
        have hex : ∃ j : Fin m, (G z j).eval (xorBoolVec f e) ≠ (G z j).eval f := by
          by_contra hall
          push Not at hall
          exact hne (funext hall)
        obtain ⟨j₀, hj₀⟩ := hex
        have h1 : (1 : ℝ) = if (G z j₀).eval (xorBoolVec f e) ≠ (G z j₀).eval f then 1 else 0 := by
          simp [hj₀]
        calc (1 : ℝ) = if (G z j₀).eval (xorBoolVec f e) ≠ (G z j₀).eval f then 1 else 0 := h1
          _ ≤ ∑ j : Fin m, if (G z j).eval (xorBoolVec f e) ≠ (G z j).eval f then (1 : ℝ) else 0 :=
                Finset.single_le_sum
                  (f := fun j : Fin m => if (G z j).eval (xorBoolVec f e) ≠ (G z j).eval f then (1 : ℝ) else 0)
                  (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j₀)
    have hsum1 :
        (2 : ℝ)⁻¹ ^ N * ∑ f : Fin N → Bool, ∑ e : Fin N → Bool,
          noiseMaskProb N δ e *
            (if ac0PRGOut G (xorBoolVec f e) z ≠ ac0PRGOut G f z then (1 : ℝ) else 0) ≤
        ∑ j : Fin m, noiseSens δ (G z j).eval := by
      have hcomm :
          (2 : ℝ)⁻¹ ^ N * ∑ f : Fin N → Bool, ∑ e : Fin N → Bool, ∑ j : Fin m,
            noiseMaskProb N δ e *
              (if (G z j).eval (xorBoolVec f e) ≠ (G z j).eval f then (1 : ℝ) else 0) =
          ∑ j : Fin m, noiseSens δ (G z j).eval := by
        unfold noiseSens
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        trans (∑ e : Fin N → Bool, ∑ j : Fin m, ∑ f : Fin N → Bool,
            noiseMaskProb N δ e *
              (if (G z j).eval (xorBoolVec f e) ≠ (G z j).eval f then (1 : ℝ) else 0))
        · refine Finset.sum_congr rfl fun e _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      rw [← hcomm]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun e _ => hpt f e) (by positivity)
    calc (2 : ℝ)⁻¹ ^ N * ∑ f : Fin N → Bool, ∑ e : Fin N → Bool,
          noiseMaskProb N δ e *
            (if ac0PRGOut G (xorBoolVec f e) z ≠ ac0PRGOut G f z then (1 : ℝ) else 0)
      _ ≤ ∑ j : Fin m, noiseSens δ (G z j).eval := hsum1
      _ ≤ ∑ _j : Fin m, (δ * (896 * (Real.logb 2 (s : ℝ) + 1)) ^ (d - 1)) :=
            Finset.sum_le_sum fun j _ =>
              le_trans (noiseSens_le_mul_avgSens hδ0 hδ1 (G z j).eval)
                (mul_le_mul_of_nonneg_left
                  (boppana97_ac0_avgSens_bound hd hs (G z j) (hwf z j) (hdep z j) (hlen z j)) hδ0)
      _ = (m : ℝ) * δ * (896 * (Real.logb 2 (s : ℝ) + 1)) ^ (d - 1) := by
            simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_fin, mul_assoc]
  refine ⟨hunif, hdis, ?_⟩
  intro z
  have htotal :
      (2 : ℝ)⁻¹ ^ N * ∑ _f : Fin N → Bool, ∑ e : Fin N → Bool, noiseMaskProb N δ e = 1 := by
    simp_rw [sum_noiseMaskProb_eq_one]
    simp
  have hpoint : ∀ f e : Fin N → Bool,
      noiseMaskProb N δ e *
        (1 - (1 / 2 : ℝ) ^ (m - ℓ) -
          (if ac0PRGOut G (xorBoolVec f e) z ≠ ac0PRGOut G f z then (1 : ℝ) else 0)) ≤
      noiseMaskProb N δ e *
        ((if ac0PRGNoisyDist G (xorBoolVec f e) (ac0PRGOut G f z) = true then (1 : ℝ) else 0) -
          ((Finset.univ.filter (fun w : Fin m → Bool =>
            ac0PRGNoisyDist G (xorBoolVec f e) w = true)).card : ℝ) / ((2 ^ m : ℕ) : ℝ)) := by
    intro f e
    refine mul_le_mul_of_nonneg_left ?_ (hnn e)
    have hu := hunif (xorBoolVec f e)
    by_cases heq : ac0PRGOut G (xorBoolVec f e) z = ac0PRGOut G f z
    · have hdist : ac0PRGNoisyDist G (xorBoolVec f e) (ac0PRGOut G f z) = true := by
        simp only [ac0PRGNoisyDist, decide_eq_true_eq]
        exact ⟨z, heq⟩
      simp only [ne_eq, heq, not_true_eq_false, ↓reduceIte, hdist]
      linarith
    · simp only [ne_eq, heq, not_false_eq_true, ↓reduceIte]
      have h01 : (0 : ℝ) ≤ if ac0PRGNoisyDist G (xorBoolVec f e) (ac0PRGOut G f z) = true
          then 1 else 0 := by split_ifs <;> norm_num
      linarith
  have hsum_ineq :
      (2 : ℝ)⁻¹ ^ N * ∑ f : Fin N → Bool, ∑ e : Fin N → Bool,
        noiseMaskProb N δ e *
          (1 - (1 / 2 : ℝ) ^ (m - ℓ) -
            (if ac0PRGOut G (xorBoolVec f e) z ≠ ac0PRGOut G f z then (1 : ℝ) else 0)) ≤
      (2 : ℝ)⁻¹ ^ N * ∑ f : Fin N → Bool, ∑ e : Fin N → Bool,
        noiseMaskProb N δ e *
          ((if ac0PRGNoisyDist G (xorBoolVec f e) (ac0PRGOut G f z) = true then (1 : ℝ) else 0) -
            ((Finset.univ.filter (fun w : Fin m → Bool =>
              ac0PRGNoisyDist G (xorBoolVec f e) w = true)).card : ℝ) / ((2 ^ m : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun e _ => hpoint f e)
      (by positivity)
  have hlhs :
      (2 : ℝ)⁻¹ ^ N * ∑ f : Fin N → Bool, ∑ e : Fin N → Bool,
        noiseMaskProb N δ e *
          (1 - (1 / 2 : ℝ) ^ (m - ℓ) -
            (if ac0PRGOut G (xorBoolVec f e) z ≠ ac0PRGOut G f z then (1 : ℝ) else 0)) =
      (1 - (1 / 2 : ℝ) ^ (m - ℓ)) -
        (2 : ℝ)⁻¹ ^ N * ∑ f : Fin N → Bool, ∑ e : Fin N → Bool,
          noiseMaskProb N δ e *
            (if ac0PRGOut G (xorBoolVec f e) z ≠ ac0PRGOut G f z then (1 : ℝ) else 0) := by
    have hrew : ∀ f e : Fin N → Bool,
        noiseMaskProb N δ e *
          (1 - (1 / 2 : ℝ) ^ (m - ℓ) -
            (if ac0PRGOut G (xorBoolVec f e) z ≠ ac0PRGOut G f z then (1 : ℝ) else 0)) =
        (1 - (1 / 2 : ℝ) ^ (m - ℓ)) * noiseMaskProb N δ e -
          noiseMaskProb N δ e *
            (if ac0PRGOut G (xorBoolVec f e) z ≠ ac0PRGOut G f z then (1 : ℝ) else 0) := by
      intro f e; ring
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]
    have h1 : (2 : ℝ)⁻¹ ^ N * ((1 - (1 / 2 : ℝ) ^ (m - ℓ)) *
        ∑ _f : Fin N → Bool, ∑ e : Fin N → Bool, noiseMaskProb N δ e) =
        1 - (1 / 2 : ℝ) ^ (m - ℓ) := by
      calc (2 : ℝ)⁻¹ ^ N * ((1 - (1 / 2 : ℝ) ^ (m - ℓ)) *
            ∑ _f : Fin N → Bool, ∑ e : Fin N → Bool, noiseMaskProb N δ e)
        _ = (1 - (1 / 2 : ℝ) ^ (m - ℓ)) *
            ((2 : ℝ)⁻¹ ^ N * ∑ _f : Fin N → Bool, ∑ e : Fin N → Bool, noiseMaskProb N δ e) := by
              ring
        _ = 1 - (1 / 2 : ℝ) ^ (m - ℓ) := by rw [htotal, mul_one]
    rw [h1]
  rw [hlhs] at hsum_ineq
  linarith [hdis z]

/-! ## Section 2: Shaltiel & Viola (2010) — Coin Problem, Neyman–Pearson `MAJ`, Margulis–Russo, & `MAJ ∉ AC⁰[3]` -/

/-- Exact rational `p`-biased Bernoulli product weight `∏ i, (if c i then p else 1 - p)`. -/
def bernoulliWeight {q : ℕ} (p : ℚ) (c : Fin q → Bool) : ℚ :=
  ∏ i : Fin q, if c i then p else 1 - p

/-- Exact rational acceptance probability `Pr_{c ~ Ber(p)^q}[g c = true]`. -/
def bernoulliProb {q : ℕ} (p : ℚ) (g : (Fin q → Bool) → Bool) : ℚ :=
  ∑ c : Fin q → Bool, if g c then bernoulliWeight p c else 0

/-- Sum of all `p`-biased Bernoulli weights on `Fin q → Bool` equals `1`. -/
theorem sum_bernoulliWeight_eq_one (q : ℕ) (p : ℚ) :
    ∑ c : Fin q → Bool, bernoulliWeight p c = 1 := by
  unfold bernoulliWeight
  rw [← Fintype.prod_sum (fun (_ : Fin q) (b : Bool) => if b then p else 1 - p)]
  simp

/-- Hamming weight of a Boolean vector `c : Fin q → Bool`. -/
def hammingWeight {q : ℕ} (c : Fin q → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin q => c i = true)).card

/-- Exact closed form of `bernoulliWeight p c` in terms of `hammingWeight c`. -/
theorem bernoulliWeight_eq_pow {q : ℕ} (p : ℚ) (c : Fin q → Bool) :
    bernoulliWeight p c = p ^ (hammingWeight c) * (1 - p) ^ (q - hammingWeight c) := by
  unfold bernoulliWeight hammingWeight
  let T := Finset.univ.filter (fun i : Fin q => c i = true)
  let F := Finset.univ.filter (fun i : Fin q => c i = false)
  have hpart : (Finset.univ : Finset (Fin q)) = T ∪ F := by
    ext i; simp only [T, F, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
    cases c i <;> simp
  have hdisj : Disjoint T F := by
    rw [Finset.disjoint_left]
    intro i hiT hiF
    have h1 := (Finset.mem_filter.mp hiT).2
    have h2 := (Finset.mem_filter.mp hiF).2
    rw [h1] at h2; exact Bool.noConfusion h2
  have hcardF : F.card = q - T.card := by
    have hsum : T.card + F.card = q := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hpart, Finset.card_univ, Fintype.card_fin]
    omega
  conv_lhs => rw [hpart, Finset.prod_union hdisj]
  have hT : ∏ i ∈ T, (if c i then p else 1 - p) = p ^ T.card := by
    calc ∏ i ∈ T, (if c i then p else 1 - p)
      _ = ∏ _i ∈ T, p := Finset.prod_congr rfl fun i hi => by
            simp [(Finset.mem_filter.mp hi).2]
      _ = p ^ T.card := Finset.prod_const p
  have hF : ∏ i ∈ F, (if c i then p else 1 - p) = (1 - p) ^ F.card := by
    calc ∏ i ∈ F, (if c i then p else 1 - p)
      _ = ∏ _i ∈ F, (1 - p) := Finset.prod_congr rfl fun i hi => by
            simp [(Finset.mem_filter.mp hi).2]
      _ = (1 - p) ^ F.card := Finset.prod_const (1 - p)
  rw [hT, hF, hcardF]

/-- **Shaltiel–Viola (2010) Noise-Oracle-to-Coin-Distinguishing Circuit (`coinDistFromNonAdaptiveRed`):**
Given a non-adaptive `q`-query reduction combiner `C : (Fin q → Bool) → Bool`, fixed oracle truth
values `target : Fin q → Bool` on the `q` queries, and target bit `b`, the derived coin circuit
flips each coin wire `i` according to `target i` and compares `C`'s output to `b`. -/
def coinDistFromNonAdaptiveRed {q : ℕ} (target : Fin q → Bool) (b : Bool)
    (C : (Fin q → Bool) → Bool) (c : Fin q → Bool) : Bool :=
  (C (fun i => if c i then target i else !target i)) == b

/-- Exact rational success probability of a non-adaptive reduction `C` when each of its `q` queries
receives `target i` independently with probability `p` (and `!target i` with probability `1 - p`). -/
def noiseOracleSuccessProb {q : ℕ} (p : ℚ) (target : Fin q → Bool) (b : Bool)
    (C : (Fin q → Bool) → Bool) : ℚ :=
  ∑ a : Fin q → Bool,
    (∏ i : Fin q, if a i = target i then p else 1 - p) * (if C a = b then 1 else 0)

/-- **Shaltiel–Viola (2010, `ECCC:TR07-130`) Noise-Oracle Coin-Distinguishing Reduction
(`shaltiel_viola_noise_oracle_to_coin_distinguisher`):**
The success probability of ANY non-adaptive `q`-query reduction `C` under the `p`-agreement noise
oracle equals `bernoulliProb p (coinDistFromNonAdaptiveRed target b C)`. Consequently, any
non-adaptive black-box amplification reduction achieving success `≥ α` at noise agreement `p₁`
versus `≤ β` at noise agreement `p₀` yields a coin distinguisher (differing from `C` only by input
and output negations) distinguishing `Ber(p₁)^q` from `Ber(p₀)^q` with advantage `≥ α - β`. -/
theorem shaltiel_viola_noise_oracle_to_coin_distinguisher {q : ℕ}
    (target : Fin q → Bool) (b : Bool) (C : (Fin q → Bool) → Bool) (p : ℚ) :
    noiseOracleSuccessProb p target b C =
      bernoulliProb p (coinDistFromNonAdaptiveRed target b C) := by
  let φ : Equiv.Perm (Fin q → Bool) :=
    { toFun := fun c i => if c i then target i else !target i
      invFun := fun a i => a i == target i
      left_inv := fun c => by funext i; cases hc : c i <;> cases ht : target i <;> simp [hc, ht]
      right_inv := fun a => by funext i; cases ha : a i <;> cases ht : target i <;> simp [ha, ht] }
  unfold noiseOracleSuccessProb bernoulliProb
  rw [← Fintype.sum_equiv φ.symm _ (fun c => if coinDistFromNonAdaptiveRed target b C c then
    bernoulliWeight p c else 0)]
  intro a
  have hwt : ∏ i : Fin q, (if a i = target i then p else 1 - p) = bernoulliWeight p (φ.symm a) := by
    unfold bernoulliWeight
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [φ, Equiv.coe_fn_symm_mk]
    by_cases h : a i = target i
    · simp [h]
    · simp [h]
  have hout : coinDistFromNonAdaptiveRed target b C (φ.symm a) = (C a == b) := by
    unfold coinDistFromNonAdaptiveRed
    have hphi : (fun i => if φ.symm a i then target i else !target i) = a := φ.apply_symm_apply a
    rw [hphi]
  rw [hwt, hout]
  cases C a <;> cases b <;> simp

/-- **Neyman–Pearson Optimality of `MAJ_q` (`neyman_pearson_maj_optimal`):**
For EVERY `q : ℕ`, EVERY bias `0 < ε` with `ε < 1 / 2`, and EVERY Boolean function
`g : (Fin q → Bool) → Bool`, `majVec` achieves the maximum possible distinguishing advantage
between `Ber(1/2 + ε)^q` and `Ber(1/2 - ε)^q`. -/
theorem neyman_pearson_maj_optimal {q : ℕ} {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (g : (Fin q → Bool) → Bool) :
    bernoulliProb (1 / 2 + ε) g - bernoulliProb (1 / 2 - ε) g ≤
      bernoulliProb (1 / 2 + ε) (@majVec q) - bernoulliProb (1 / 2 - ε) (@majVec q) := by
  unfold bernoulliProb
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  have hrew : ∀ h : Bool,
      (if h = true then bernoulliWeight (1 / 2 + ε) c else 0) -
        (if h = true then bernoulliWeight (1 / 2 - ε) c else 0) =
      if h = true then (bernoulliWeight (1 / 2 + ε) c - bernoulliWeight (1 / 2 - ε) c) else 0 := by
    intro h; cases h <;> simp
  rw [hrew (g c), hrew (majVec c)]
  have hp_pos : (0 : ℚ) < 1 / 2 - ε := by linarith
  have hp_lt : (1 / 2 - ε : ℚ) < 1 / 2 + ε := by linarith
  have h1m1 : (1 : ℚ) - (1 / 2 + ε) = 1 / 2 - ε := by ring
  have h1m2 : (1 : ℚ) - (1 / 2 - ε) = 1 / 2 + ε := by ring
  have hW1 : bernoulliWeight (1 / 2 + ε) c =
      (1 / 2 + ε) ^ hammingWeight c * (1 / 2 - ε) ^ (q - hammingWeight c) := by
    rw [bernoulliWeight_eq_pow, h1m1]
  have hW2 : bernoulliWeight (1 / 2 - ε) c =
      (1 / 2 - ε) ^ hammingWeight c * (1 / 2 + ε) ^ (q - hammingWeight c) := by
    rw [bernoulliWeight_eq_pow, h1m2]
  have hw_le_q : hammingWeight c ≤ q := by
    unfold hammingWeight
    exact (Finset.card_filter_le _ _).trans (by simp)
  cases hm : majVec c with
  | true =>
      have hw_gt : q - hammingWeight c ≤ hammingWeight c := by
        unfold majVec at hm
        rw [decide_eq_true_eq] at hm
        unfold hammingWeight at hw_le_q ⊢
        omega
      have hdiff_nn : 0 ≤ bernoulliWeight (1 / 2 + ε) c - bernoulliWeight (1 / 2 - ε) c := by
        rw [hW1, hW2]
        have hadd : q - hammingWeight c + (hammingWeight c - (q - hammingWeight c)) =
            hammingWeight c := Nat.add_sub_of_le hw_gt
        have hfac :
            (1 / 2 + ε) ^ hammingWeight c * (1 / 2 - ε) ^ (q - hammingWeight c) -
              (1 / 2 - ε) ^ hammingWeight c * (1 / 2 + ε) ^ (q - hammingWeight c) =
            ((1 / 2 + ε) ^ (q - hammingWeight c) * (1 / 2 - ε) ^ (q - hammingWeight c)) *
              ((1 / 2 + ε) ^ (hammingWeight c - (q - hammingWeight c)) -
                (1 / 2 - ε) ^ (hammingWeight c - (q - hammingWeight c))) := by
          have hp1 : (1 / 2 + ε) ^ hammingWeight c =
              (1 / 2 + ε) ^ (q - hammingWeight c) *
                (1 / 2 + ε) ^ (hammingWeight c - (q - hammingWeight c)) := by
            rw [← pow_add, hadd]
          have hp2 : (1 / 2 - ε) ^ hammingWeight c =
              (1 / 2 - ε) ^ (q - hammingWeight c) *
                (1 / 2 - ε) ^ (hammingWeight c - (q - hammingWeight c)) := by
            rw [← pow_add, hadd]
          rw [hp1, hp2]; ring
        rw [hfac]
        have hpow_le : (1 / 2 - ε) ^ (hammingWeight c - (q - hammingWeight c)) ≤
            (1 / 2 + ε) ^ (hammingWeight c - (q - hammingWeight c)) :=
          pow_le_pow_left₀ (le_of_lt hp_pos) (le_of_lt hp_lt) _
        have hpre : 0 ≤ (1 / 2 + ε) ^ (q - hammingWeight c) * (1 / 2 - ε) ^ (q - hammingWeight c) := by
          positivity
        exact mul_nonneg hpre (sub_nonneg.mpr hpow_le)
      cases g c
      · simpa using hdiff_nn
      · exact le_rfl
  | false =>
      have hw_le : hammingWeight c ≤ q - hammingWeight c := by
        unfold majVec at hm
        rw [decide_eq_false_iff_not] at hm
        unfold hammingWeight at hw_le_q ⊢
        omega
      have hdiff_np : bernoulliWeight (1 / 2 + ε) c - bernoulliWeight (1 / 2 - ε) c ≤ 0 := by
        rw [hW1, hW2]
        have hadd : hammingWeight c + (q - hammingWeight c - hammingWeight c) =
            q - hammingWeight c := Nat.add_sub_of_le hw_le
        have hfac :
            (1 / 2 - ε) ^ hammingWeight c * (1 / 2 + ε) ^ (q - hammingWeight c) -
              (1 / 2 + ε) ^ hammingWeight c * (1 / 2 - ε) ^ (q - hammingWeight c) =
            ((1 / 2 + ε) ^ hammingWeight c * (1 / 2 - ε) ^ hammingWeight c) *
              ((1 / 2 + ε) ^ (q - hammingWeight c - hammingWeight c) -
                (1 / 2 - ε) ^ (q - hammingWeight c - hammingWeight c)) := by
          have hp1 : (1 / 2 + ε) ^ (q - hammingWeight c) =
              (1 / 2 + ε) ^ hammingWeight c *
                (1 / 2 + ε) ^ (q - hammingWeight c - hammingWeight c) := by
            rw [← pow_add, hadd]
          have hp2 : (1 / 2 - ε) ^ (q - hammingWeight c) =
              (1 / 2 - ε) ^ hammingWeight c *
                (1 / 2 - ε) ^ (q - hammingWeight c - hammingWeight c) := by
            rw [← pow_add, hadd]
          rw [hp1, hp2]; ring
        have hpow_le : (1 / 2 - ε) ^ (q - hammingWeight c - hammingWeight c) ≤
            (1 / 2 + ε) ^ (q - hammingWeight c - hammingWeight c) :=
          pow_le_pow_left₀ (le_of_lt hp_pos) (le_of_lt hp_lt) _
        have hpre : 0 ≤ (1 / 2 + ε) ^ hammingWeight c * (1 / 2 - ε) ^ hammingWeight c := by
          positivity
        have hge : 0 ≤ (1 / 2 - ε) ^ hammingWeight c * (1 / 2 + ε) ^ (q - hammingWeight c) -
            (1 / 2 + ε) ^ hammingWeight c * (1 / 2 - ε) ^ (q - hammingWeight c) := by
          rw [hfac]; exact mul_nonneg hpre (sub_nonneg.mpr hpow_le)
        linarith
      cases g c
      · exact le_rfl
      · simpa using hdiff_np

/-! ### Exact Algebraic Margulis–Russo Polynomial Derivative Identity -/

/-- Exact univariate polynomial `P_g(X) ∈ ℚ[X]` whose evaluation at `p` equals `bernoulliProb p g`. -/
noncomputable def bernoulliPoly {q : ℕ} (g : (Fin q → Bool) → Bool) : Polynomial ℚ :=
  ∑ c : Fin q → Bool,
    if g c then ∏ i : Fin q, (if c i then Polynomial.X else (1 - Polynomial.X)) else 0

/-- Evaluating `bernoulliPoly g` at `p : ℚ` recovers `bernoulliProb p g` identically. -/
theorem eval_bernoulliPoly {q : ℕ} (g : (Fin q → Bool) → Bool) (p : ℚ) :
    (bernoulliPoly g).eval p = bernoulliProb p g := by
  unfold bernoulliPoly bernoulliProb bernoulliWeight
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases g c
  · simp
  · simp only [↓reduceIte, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases c i <;> simp

/-- Signed `p`-biased coordinate influence `Inf_i^{(p)}(g)` (for monotone `g`, strictly equals the
exact `p`-biased pivot probability). -/
def signedInfAt {q : ℕ} (p : ℚ) (g : (Fin q → Bool) → Bool) (i : Fin q) : ℚ :=
  ∑ c ∈ Finset.univ.filter (fun c : Fin q → Bool => c i = false),
    ((if g (Function.update c i true) then (1 : ℚ) else 0) - (if g c then 1 else 0)) *
      ∏ j ∈ Finset.univ.erase i, (if c j then p else 1 - p)

private theorem eval_deriv_prod_poly_finset {q : ℕ} (s : Finset (Fin q)) (c : Fin q → Bool) (p : ℚ) :
    (Polynomial.derivative (∏ i ∈ s,
      (if c i then Polynomial.X else (1 - Polynomial.X) : Polynomial ℚ))).eval p =
    ∑ i ∈ s, (if c i then (1 : ℚ) else -1) *
      ∏ j ∈ s.erase i, (if c j then p else 1 - p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Polynomial.derivative_mul, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha]
      have hda : (Polynomial.derivative
          (if c a then Polynomial.X else (1 - Polynomial.X) : Polynomial ℚ)).eval p =
          if c a then (1 : ℚ) else -1 := by
        cases c a <;> simp [Polynomial.derivative_X, Polynomial.derivative_sub, Polynomial.derivative_one]
      have ha_eval : (if c a then Polynomial.X else (1 - Polynomial.X) : Polynomial ℚ).eval p =
          if c a then p else 1 - p := by
        cases c a <;> simp
      have hprod_eval : (∏ i ∈ s,
          (if c i then Polynomial.X else (1 - Polynomial.X) : Polynomial ℚ)).eval p =
          ∏ j ∈ s, (if c j then p else 1 - p) := by
        rw [Polynomial.eval_prod]
        refine Finset.prod_congr rfl fun j _ => by cases c j <;> simp
      rw [hda, ha_eval, hprod_eval, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun heq => ha (heq ▸ hi)
      have ha_not_erase : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert ha_not_erase]
      ring

private theorem eval_deriv_prod_poly {q : ℕ} (c : Fin q → Bool) (p : ℚ) :
    (Polynomial.derivative (∏ i : Fin q,
      (if c i then Polynomial.X else (1 - Polynomial.X) : Polynomial ℚ))).eval p =
    ∑ i : Fin q, (if c i then (1 : ℚ) else -1) *
      ∏ j ∈ Finset.univ.erase i, (if c j then p else 1 - p) :=
  eval_deriv_prod_poly_finset Finset.univ c p

/-- **Exact Algebraic Margulis–Russo Identity (`margulis_russo_polynomial_identity`):**
For EVERY Boolean function `g : (Fin q → Bool) → Bool` and EVERY `p : ℚ`,
`(d/dp) bernoulliProb p g = ∑ i : Fin q, signedInfAt p g i`. -/
theorem margulis_russo_polynomial_identity {q : ℕ} (g : (Fin q → Bool) → Bool) (p : ℚ) :
    (Polynomial.derivative (bernoulliPoly g)).eval p = ∑ i : Fin q, signedInfAt p g i := by
  unfold bernoulliPoly
  rw [map_sum, Polynomial.eval_finsetSum]
  have hterm : ∀ c : Fin q → Bool,
      (Polynomial.derivative (if g c then
        ∏ i : Fin q, (if c i then Polynomial.X else (1 - Polynomial.X) : Polynomial ℚ) else 0)).eval p =
      ∑ i : Fin q, (if g c then (1 : ℚ) else 0) * (if c i then (1 : ℚ) else -1) *
        ∏ j ∈ Finset.univ.erase i, (if c j then p else 1 - p) := by
    intro c
    cases hgc : g c
    · simp
    · simp only [↓reduceIte, one_mul, eval_deriv_prod_poly]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold signedInfAt
  let S0 := Finset.univ.filter (fun c : Fin q → Bool => c i = false)
  let S1 := Finset.univ.filter (fun c : Fin q → Bool => c i = true)
  have hpart : (Finset.univ : Finset (Fin q → Bool)) = S0 ∪ S1 := by
    ext c; simp only [S0, S1, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
    cases c i <;> simp
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro c h0 h1
    have hc0 := (Finset.mem_filter.mp h0).2
    have hc1 := (Finset.mem_filter.mp h1).2
    rw [hc0] at hc1; exact Bool.noConfusion hc1
  conv_lhs => rw [hpart, Finset.sum_union hdisj]
  have hS1_eq :
      ∑ c ∈ S1, (if g c then (1 : ℚ) else 0) * (if c i then (1 : ℚ) else -1) *
        ∏ j ∈ Finset.univ.erase i, (if c j then p else 1 - p) =
      ∑ c ∈ S0, (if g (Function.update c i true) then (1 : ℚ) else 0) *
        ∏ j ∈ Finset.univ.erase i, (if c j then p else 1 - p) := by
    refine Finset.sum_nbij (fun c => Function.update c i false) ?_ ?_ ?_ ?_
    · intro c _
      simp [S0]
    · intro a ha b hb hab
      have ha1 := (Finset.mem_filter.mp ha).2
      have hb1 := (Finset.mem_filter.mp hb).2
      funext j
      by_cases hj : j = i
      · subst hj; exact ha1.trans hb1.symm
      · have h := congrFun hab j
        simpa [Function.update, hj] using h
    · intro c hc
      refine ⟨Function.update c i true, by simp [S1], ?_⟩
      funext j
      by_cases hj : j = i
      · subst hj; simp [(Finset.mem_filter.mp hc).2]
      · simp [Function.update, hj]
    · intro c hc
      have hc1 := (Finset.mem_filter.mp hc).2
      have hupd : Function.update (Function.update c i false) i true = c := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [hc1]
        · simp [Function.update, hj]
      rw [hupd, hc1]
      simp only [↓reduceIte, mul_one]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [Function.update, hne]
  have hS0_eq :
      ∑ c ∈ S0, (if g c then (1 : ℚ) else 0) * (if c i then (1 : ℚ) else -1) *
        ∏ j ∈ Finset.univ.erase i, (if c j then p else 1 - p) =
      ∑ c ∈ S0, -((if g c then (1 : ℚ) else 0) *
        ∏ j ∈ Finset.univ.erase i, (if c j then p else 1 - p)) := by
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc0 := (Finset.mem_filter.mp hc).2
    simp only [hc0, Bool.false_eq_true, ↓reduceIte]
    ring
  rw [hS1_eq, hS0_eq, ← Finset.sum_add_distrib]
  dsimp only [S0]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-! ### Exact Rational Closed Forms & `ε = 1/10, q = 15` `MAJ_15` vs. `Tribes_{5,3}` Witnesses -/

/-- Exact closed-form rational probability `Pr_{c ~ Ber(p)^q}[majVec c = true]`. -/
def majBinomProb (q : ℕ) (p : ℚ) : ℚ :=
  ∑ w ∈ Finset.range (q + 1),
    if q / 2 < w then (Nat.choose q w : ℚ) * p ^ w * (1 - p) ^ (q - w) else 0

/-- Exact agreement between `bernoulliProb p (@majVec q)` and `majBinomProb q p`. -/
theorem bernoulliProb_majVec_eq_binom (q : ℕ) (p : ℚ) :
    bernoulliProb p (@majVec q) = majBinomProb q p := by
  unfold bernoulliProb majBinomProb
  have hfiber :
      ∑ c : Fin q → Bool, (if majVec c then bernoulliWeight p c else 0) =
      ∑ w ∈ Finset.range (q + 1),
        ∑ c ∈ Finset.univ.filter (fun c : Fin q → Bool => hammingWeight c = w),
          if majVec c then bernoulliWeight p c else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := hammingWeight) (t := Finset.range (q + 1))]
    intro c _
    rw [Finset.mem_range]
    unfold hammingWeight
    have hle : (Finset.univ.filter (fun i : Fin q => c i = true)).card ≤ q :=
      (Finset.card_filter_le _ _).trans (by simp)
    omega
  rw [hfiber]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hw_le : w ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
  have hcard : (Finset.univ.filter (fun c : Fin q → Bool => hammingWeight c = w)).card =
      Nat.choose q w := by
    have hpow := Finset.card_powersetCard w (Finset.univ : Finset (Fin q))
    rw [Finset.card_univ, Fintype.card_fin] at hpow
    rw [← hpow]
    refine Finset.card_bij (fun c _ => Finset.univ.filter (fun i : Fin q => c i = true)) ?_ ?_ ?_
    · intro c hc
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hc).2⟩
    · intro a _ b _ hab
      funext i
      have hiff : a i = true ↔ b i = true := by
        have hmem : i ∈ Finset.univ.filter (fun j : Fin q => a j = true) ↔
            i ∈ Finset.univ.filter (fun j : Fin q => b j = true) := by rw [hab]
        simpa using hmem
      cases ha : a i <;> cases hb : b i <;> simp_all
    · intro s hs
      have hsc := (Finset.mem_powersetCard.mp hs).2
      refine ⟨fun i => decide (i ∈ s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · unfold hammingWeight
        have heq : Finset.univ.filter (fun i : Fin q => decide (i ∈ s) = true) = s := by
          ext i; simp
        rw [heq, hsc]
      · ext i; simp
  by_cases hgt : q / 2 < w
  · simp only [hgt, ↓reduceIte]
    have hconst : ∀ c ∈ Finset.univ.filter (fun c : Fin q → Bool => hammingWeight c = w),
        (if majVec c then bernoulliWeight p c else 0) = p ^ w * (1 - p) ^ (q - w) := by
      intro c hc
      have hwc : hammingWeight c = w := (Finset.mem_filter.mp hc).2
      have hmaj : majVec c = true := by
        unfold majVec
        rw [decide_eq_true_eq]
        change q / 2 < hammingWeight c
        rw [hwc]; exact hgt
      rw [hmaj]
      simp only [↓reduceIte, bernoulliWeight_eq_pow, hwc]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard]
    ring
  · simp only [hgt, ↓reduceIte]
    refine Finset.sum_eq_zero fun c hc => ?_
    have hwc : hammingWeight c = w := (Finset.mem_filter.mp hc).2
    have hmaj : majVec c = false := by
      unfold majVec
      rw [decide_eq_false_iff_not]
      change ¬ (q / 2 < hammingWeight c)
      rw [hwc]; exact hgt
    simp [hmaj]

/-- Exact closed-form rational probability `Pr_{c ~ Ber(p)^(m*w)}[tribesFn m w c = true] = 1 - (1 - p^w)^m`. -/
def tribesBinomProb (m w : ℕ) (p : ℚ) : ℚ :=
  1 - (1 - p ^ w) ^ m

/-- Exact agreement between `bernoulliProb p (tribesFn m w)` and `tribesBinomProb m w p`. -/
theorem bernoulliProb_tribesFn_eq_binom (m w : ℕ) (p : ℚ) :
    bernoulliProb p (tribesFn m w) = tribesBinomProb m w p := by
  unfold bernoulliProb tribesBinomProb
  have hcomp :
      ∑ c : Fin (m * w) → Bool, (if tribesFn m w c then bernoulliWeight p c else 0) =
      1 - ∑ c : Fin (m * w) → Bool, (if tribesFn m w c = false then bernoulliWeight p c else 0) := by
    have hadd :
        (∑ c : Fin (m * w) → Bool, (if tribesFn m w c then bernoulliWeight p c else 0)) +
          (∑ c : Fin (m * w) → Bool, (if tribesFn m w c = false then bernoulliWeight p c else 0)) =
        ∑ c : Fin (m * w) → Bool, bernoulliWeight p c := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      cases tribesFn m w c <;> simp
    rw [sum_bernoulliWeight_eq_one] at hadd
    linarith
  rw [hcomp]
  congr 1
  let e : (Fin (m * w) → Bool) ≃ (Fin m → (Fin w → Bool)) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry (Fin m) (Fin w) Bool)
  trans (∑ block : Fin m → (Fin w → Bool),
      ∏ j : Fin m, if (∀ r : Fin w, block j r = true) then 0 else bernoulliWeight p (block j))
  · refine Fintype.sum_equiv e _ _ fun c => ?_
    have hwt : bernoulliWeight p c = ∏ j : Fin m, bernoulliWeight p (e c j) := by
      unfold bernoulliWeight
      have h1 : ∏ i : Fin (m * w), (if c i then p else 1 - p) =
          ∏ p' : Fin m × Fin w, (if c (finProdFinEquiv p') then p else 1 - p) :=
        (Fintype.prod_equiv finProdFinEquiv _ (fun i => if c i then p else 1 - p)
          (fun _ => rfl)).symm
      rw [h1, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun r _ => ?_
      simp [e]
    by_cases htr : tribesFn m w c = false
    · simp only [htr, ↓reduceIte, hwt]
      have hno : ∀ j : Fin m, ¬ (∀ r : Fin w, e c j r = true) := by
        unfold tribesFn at htr
        rw [decide_eq_false_iff_not] at htr
        push Not at htr
        intro j
        obtain ⟨r, hr⟩ := htr j
        intro hall
        have := hall r
        simp [e] at this
        exact hr this
      refine Finset.prod_congr rfl fun j _ => by simp [hno j]
    · have htr' : tribesFn m w c = true := by cases h : tribesFn m w c <;> simp_all
      simp only [htr]
      unfold tribesFn at htr'
      rw [decide_eq_true_eq] at htr'
      obtain ⟨j₀, hj₀⟩ := htr'
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      have hall : ∀ r : Fin w, e c j₀ r = true := by
        intro r; simpa [e] using hj₀ r
      simp [hall]
  · rw [← Fintype.prod_sum (fun (_ : Fin m) (v : Fin w → Bool) =>
        if (∀ r : Fin w, v r = true) then 0 else bernoulliWeight p v)]
    have hblock :
        (∑ v : Fin w → Bool, if (∀ r : Fin w, v r = true) then 0 else bernoulliWeight p v) =
          1 - p ^ w := by
      have hall : (∑ v : Fin w → Bool,
          if (∀ r : Fin w, v r = true) then bernoulliWeight p v else 0) = p ^ w := by
        rw [Finset.sum_eq_single (fun _ : Fin w => true)]
        · simp [bernoulliWeight, Finset.prod_const, Fintype.card_fin]
        · intro v _ hne
          have hnot : ¬ (∀ r : Fin w, v r = true) := by
            intro hall; apply hne; funext r; exact hall r
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      have htot := sum_bernoulliWeight_eq_one w p
      have hsplit :
          (∑ v : Fin w → Bool, if (∀ r : Fin w, v r = true) then 0 else bernoulliWeight p v) +
            (∑ v : Fin w → Bool, if (∀ r : Fin w, v r = true) then bernoulliWeight p v else 0) =
          ∑ v : Fin w → Bool, bernoulliWeight p v := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : ∀ r : Fin w, v r = true <;> simp [hv]
      linarith
    rw [hblock]
    simp [Finset.prod_const, Fintype.card_fin]

/-- **Exact Rational Coin-Distinguishing Witness (`ε = 1/10, q = 15`):**
At `ε = 1 / 10` (`p_+ = 3/5`, `p_0 = 1/2`, `p_- = 2/5`) and `q = 15`:
1. `MAJ_15` achieves `Ber(3/5)` vs. `Ber(2/5)` advantage `> 1 / 2` and `Ber(3/5)` vs. `Ber(1/2)`
   advantage `> 1 / 4`;
2. `Tribes_{5,3}` (a depth-2 `AC⁰` function on the same `15` inputs) achieves strictly smaller
   advantage than `MAJ_15` on both pairs (`≈ 0.422 < 0.574` and `≈ 0.217 < 0.287`). -/
theorem witness_sv10_maj15_vs_tribes53_coin_gap :
    (1 / 2 : ℚ) < majBinomProb 15 (3 / 5) - majBinomProb 15 (2 / 5) ∧
    (1 / 4 : ℚ) < majBinomProb 15 (3 / 5) - majBinomProb 15 (1 / 2) ∧
    tribesBinomProb 5 3 (3 / 5) - tribesBinomProb 5 3 (2 / 5) <
      majBinomProb 15 (3 / 5) - majBinomProb 15 (2 / 5) ∧
    tribesBinomProb 5 3 (3 / 5) - tribesBinomProb 5 3 (1 / 2) <
      majBinomProb 15 (3 / 5) - majBinomProb 15 (1 / 2) := by
  have hm_hi : majBinomProb 15 (3 / 5) = 24014185101 / 30517578125 := by
    simp only [majBinomProb, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.choose]
  have hm_lo : majBinomProb 15 (2 / 5) = 6503393024 / 30517578125 := by
    simp only [majBinomProb, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.choose]
  have hm_mid : majBinomProb 15 (1 / 2) = 1 / 2 := by
    simp only [majBinomProb, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.choose]
  rw [hm_hi, hm_lo, hm_mid]
  unfold tribesBinomProb
  norm_num

/-- **Margulis–Russo Average-Sensitivity Comparison (`MAJ_15` vs. `Tribes_{5,3}`):**
At `p = 1/2` on `q = 15` inputs, `avgSens (tribesFn 5 3) = 36015 / 16384 < 6435 / 2048 = avgSens majVec`. -/
theorem witness_sv10_maj15_vs_tribes53_avgSens :
    avgSens (tribesFn 5 3) = (36015 / 16384 : ℝ) ∧
    avgSens (@majVec 15) = (6435 / 2048 : ℝ) ∧
    avgSens (tribesFn 5 3) < avgSens (@majVec 15) := by
  have ht := avgSens_tribesFn_exact (m := 5) (w := 3) (by omega) (by omega)
  have hm := avgSens_majVec_exact (n := 15) (by omega)
  have hch_nat : Nat.choose 14 7 = 3432 := by decide
  have ht_val : avgSens (tribesFn 5 3) = (36015 / 16384 : ℝ) := by
    rw [ht]; norm_num
  have hm_val : avgSens (@majVec 15) = (6435 / 2048 : ℝ) := by
    rw [hm]
    simp only [show 15 - 1 = 14 from rfl, show 15 / 2 = 7 from rfl, hch_nat]
    norm_num
  exact ⟨ht_val, hm_val, by rw [ht_val, hm_val]; norm_num⟩

/-! ### Unconditional `MAJ ∉ AC⁰[3]` from Razborov–Smolensky (`PNP.AC0ParityLowerBound.parity_not_in_AC0`) -/

/-- Relocate a single `AC0GateOp` from a `(2 * n + 1)`-input majority circuit to compute the exact
threshold predicate `Th_k(x)` (`k ≤ weight(x)`) on an `n`-bit input `x` by fixing the trailing
`n + 1` padding wires to `n + 1 - k` copies of `true` followed by `k` copies of `false`, and
shifting internal gate references by `offset`. -/
def padMajGateOp (n k offset : ℕ) : AC0GateOp → AC0GateOp
  | .const b => .const b
  | .input idx =>
      if idx < n then .input idx
      else if idx < n + (n + 1 - k) then .const true
      else .const false
  | .neg s => .neg (s + offset)
  | .andGate srcs => .andGate (srcs.map (· + offset))
  | .orGate srcs => .orGate (srcs.map (· + offset))
  | .mod3 srcs => .mod3 (srcs.map (· + offset))

private theorem lookup_append_shift (prev block : List Bool) (i : ℕ) :
    PNP.OracleCircuit.lookup (prev ++ block) (i + prev.length) =
      PNP.OracleCircuit.lookup block i := by
  unfold PNP.OracleCircuit.lookup
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]

private theorem padMajGateOp_eval (n k : ℕ) (x : PNP.OracleCircuit.Word) (hx : x.length = n)
    (prev block : List Bool) (g : AC0GateOp) :
    let w := x ++ List.replicate (n + 1 - k) true ++ List.replicate k false
    (padMajGateOp n k prev.length g).eval x (prev ++ block) = g.eval w block := by
  intro w
  cases g with
  | const b => rfl
  | input idx =>
      simp only [padMajGateOp, AC0GateOp.eval]
      by_cases h1 : idx < n
      · simp only [h1, ↓reduceIte, PNP.OracleCircuit.lookup]
        have h1' : idx < x.length := by omega
        have h1'' : idx < (x ++ List.replicate (n + 1 - k) true).length := by
          rw [List.length_append, List.length_replicate, hx]; omega
        rw [List.getElem?_append_left h1'', List.getElem?_append_left h1']
      · simp only [h1, ↓reduceIte]
        by_cases h2 : idx < n + (n + 1 - k)
        · simp only [h2, ↓reduceIte, PNP.OracleCircuit.lookup]
          have h2' : idx < (x ++ List.replicate (n + 1 - k) true).length := by
            rw [List.length_append, List.length_replicate, hx]; omega
          rw [List.getElem?_append_left h2', List.getElem?_append_right (by omega)]
          have hlt : idx - x.length < (List.replicate (n + 1 - k) true).length := by
            rw [List.length_replicate, hx]; omega
          rw [List.getElem?_eq_getElem hlt]
          simp
        · simp only [h2, ↓reduceIte, PNP.OracleCircuit.lookup]
          have hge : (x ++ List.replicate (n + 1 - k) true).length ≤ idx := by
            rw [List.length_append, List.length_replicate, hx]; omega
          rw [List.getElem?_append_right hge]
          by_cases h3 : idx - (x ++ List.replicate (n + 1 - k) true).length < k
          · have hlt : idx - (x ++ List.replicate (n + 1 - k) true).length <
                (List.replicate k false).length := by rw [List.length_replicate]; exact h3
            rw [List.getElem?_eq_getElem hlt]
            simp
          · have hge3 : (List.replicate k false).length ≤
                idx - (x ++ List.replicate (n + 1 - k) true).length := by
              rw [List.length_replicate]; omega
            rw [List.getElem?_eq_none hge3]; rfl
  | neg s =>
      simp only [padMajGateOp, AC0GateOp.eval, lookup_append_shift]
  | andGate srcs =>
      simp only [padMajGateOp, AC0GateOp.eval, List.all_map]
      congr 1; funext s; exact lookup_append_shift prev block s
  | orGate srcs =>
      simp only [padMajGateOp, AC0GateOp.eval, List.any_map]
      congr 1; funext s; exact lookup_append_shift prev block s
  | mod3 srcs =>
      simp only [padMajGateOp, AC0GateOp.eval, List.filter_map]
      have hcomp : (fun s => PNP.OracleCircuit.lookup (prev ++ block) (s + prev.length)) =
          (fun s => PNP.OracleCircuit.lookup block s) := by
        funext s; exact lookup_append_shift prev block s
      simp [Function.comp_def, lookup_append_shift]

private theorem ac0EvalGates_append_blocks (x : PNP.OracleCircuit.Word)
    (gs₁ gs₂ : List AC0GateOp) (prev : List Bool) :
    ac0EvalGates x (gs₁ ++ gs₂) prev = ac0EvalGates x gs₂ (ac0EvalGates x gs₁ prev) := by
  unfold ac0EvalGates
  exact List.foldl_append

private theorem ac0EvalGates_padMaj_eq (n k : ℕ) (x : PNP.OracleCircuit.Word) (hx : x.length = n)
    (gs : List AC0GateOp) (prev block : List Bool) :
    let w := x ++ List.replicate (n + 1 - k) true ++ List.replicate k false
    ac0EvalGates x (gs.map (padMajGateOp n k prev.length)) (prev ++ block) =
      prev ++ ac0EvalGates w gs block := by
  intro w
  induction gs generalizing block with
  | nil => simp [ac0EvalGates]
  | cons g gs ih =>
      simp only [List.map_cons, ac0EvalGates, List.foldl_cons]
      have h1 : (padMajGateOp n k prev.length g).eval x (prev ++ block) = g.eval w block :=
        padMajGateOp_eval n k x hx prev block g
      rw [h1, List.append_assoc]
      exact ih (block ++ [g.eval w block])

private theorem ac0Depths_append_prefix (gs₁ gs₂ : List AC0GateOp) :
    ∃ ds₂ : List ℕ, ac0Depths (gs₁ ++ gs₂) = ac0Depths gs₁ ++ ds₂ ∧ ds₂.length = gs₂.length := by
  unfold ac0Depths
  rw [List.foldl_append]
  suffices ∀ (gs : List AC0GateOp) (init : List ℕ),
      ∃ ds : List ℕ, gs.foldl (fun acc g => acc ++ [ac0GateDepth acc g]) init = init ++ ds ∧
        ds.length = gs.length by
    exact this gs₂ _
  intro gs
  induction gs with
  | nil => intro init; exact ⟨[], by simp, rfl⟩
  | cons g gs ih =>
      intro init
      simp only [List.foldl_cons]
      obtain ⟨ds, hds, hlen⟩ := ih (init ++ [ac0GateDepth init g])
      refine ⟨ac0GateDepth init g :: ds, ?_, by simp [hlen]⟩
      rw [hds, List.append_assoc]; rfl

private theorem list_foldl_max_le (l : List ℕ) (a b : ℕ) (ha : a ≤ b) (hl : ∀ x ∈ l, x ≤ b) :
    l.foldl max a ≤ b := by
  induction l generalizing a with
  | nil => exact ha
  | cons x xs ih =>
      simp only [List.foldl_cons]
      exact ih (max a x) (max_le ha (hl x (by simp))) (fun y hy => hl y (by simp [hy]))

private theorem ac0GateDepth_padMaj (n k : ℕ) (init ds : List ℕ) (g : AC0GateOp) :
    ac0GateDepth (init ++ ds) (padMajGateOp n k init.length g) = ac0GateDepth ds g := by
  have hget : ∀ s : ℕ, (init ++ ds).getD (s + init.length) 0 = ds.getD s 0 := by
    intro s
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (Nat.le_add_left init.length s), Nat.add_sub_cancel]
  cases g with
  | const _ => rfl
  | input idx =>
      simp only [padMajGateOp]
      split_ifs <;> rfl
  | neg s =>
      simp only [padMajGateOp, ac0GateDepth, hget]
  | andGate srcs =>
      simp only [padMajGateOp, ac0GateDepth, List.foldl_map]
      congr 1; congr 1; funext acc s; rw [hget]
  | orGate srcs =>
      simp only [padMajGateOp, ac0GateDepth, List.foldl_map]
      congr 1; congr 1; funext acc s; rw [hget]
  | mod3 srcs =>
      simp only [padMajGateOp, ac0GateDepth, List.foldl_map]
      congr 1; congr 1; funext acc s; rw [hget]

private theorem ac0Depths_padMaj_eq (n k : ℕ) (gs : List AC0GateOp) (init ds : List ℕ) :
    (gs.map (padMajGateOp n k init.length)).foldl (fun acc g => acc ++ [ac0GateDepth acc g])
      (init ++ ds) =
    init ++ gs.foldl (fun acc g => acc ++ [ac0GateDepth acc g]) ds := by
  induction gs generalizing ds with
  | nil => simp
  | cons g gs ih =>
      simp only [List.map_cons, List.foldl_cons]
      rw [ac0GateDepth_padMaj, List.append_assoc]
      exact ih (ds ++ [ac0GateDepth ds g])

private theorem ac0EvalGates_length_aux (x : PNP.OracleCircuit.Word) (gs : List AC0GateOp)
    (prev : List Bool) : (ac0EvalGates x gs prev).length = prev.length + gs.length := by
  unfold ac0EvalGates
  induction gs generalizing prev with
  | nil => simp
  | cons g gs ih =>
      simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem ac0Depths_length_aux (gs : List AC0GateOp) (init : List ℕ) :
    (gs.foldl (fun acc g => acc ++ [ac0GateDepth acc g]) init).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp
  | cons g gs ih =>
      simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- Build an exact `AC0Circuit` slice detecting `weight(x) = k` from a `(2 * n + 1)`-input
`MAJ` circuit `M`, appending `(2 * M.gates.length + 2)` gates to `prev` and returning the new
gate list together with the output wire index. -/
def emitExactWeightBlock (M : AC0Circuit) (n k : ℕ) (prev : List AC0GateOp) :
    List AC0GateOp × ℕ :=
  let off1 := prev.length
  let g1 := M.gates.map (padMajGateOp n k off1)
  let w1 := off1 + M.output
  let off2 := off1 + M.gates.length
  let g2 := M.gates.map (padMajGateOp n (k + 1) off2)
  let w2 := off2 + M.output
  let wNeg := off2 + M.gates.length
  let wAnd := wNeg + 1
  (prev ++ g1 ++ g2 ++ [.neg w2, .andGate [w1, wNeg]], wAnd)

/-- Compile a `(2 * n + 1)`-input `MAJ` `AC0Circuit` `M` into an `n`-input `AC0Circuit` computing
`parityWord` via `PARITY(x) = ⋁_{j < (n + 1) / 2} (weight(x) = 2 * j + 1)`. -/
def parityFromMajCircuit (M : AC0Circuit) (n : ℕ) : AC0Circuit :=
  let oddKs := (List.range ((n + 1) / 2)).map (fun j => 2 * j + 1)
  let res := oddKs.foldl (fun (acc : List AC0GateOp × List ℕ) k =>
    let step := emitExactWeightBlock M n k acc.1
    (step.1, acc.2 ++ [step.2])) ([], [])
  ⟨n, res.1 ++ [.orGate res.2], res.1.length⟩

private theorem majWord_pad_iff (n k : ℕ) (hk : k ≤ n + 1) (x : PNP.OracleCircuit.Word)
    (hx : x.length = n) :
    majWord (x ++ List.replicate (n + 1 - k) true ++ List.replicate k false) =
      decide (k ≤ x.count true) := by
  unfold majWord
  have hlen : (x ++ List.replicate (n + 1 - k) true ++ List.replicate k false).length =
      2 * n + 1 := by
    simp [List.length_append, hx]; omega
  have hcnt : (x ++ List.replicate (n + 1 - k) true ++ List.replicate k false).count true =
      x.count true + (n + 1 - k) := by
    simp [List.count_append, List.count_replicate]
  rw [hlen, hcnt]
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hdiv]
  have hiff : n < x.count true + (n + 1 - k) ↔ k ≤ x.count true := by omega
  simp [hiff]

private theorem parityWord_eq_count_mod2 (x : PNP.OracleCircuit.Word) :
    parityWord x = decide (x.count true % 2 = 1) := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
      rw [parityWord_cons, ih]
      cases b
      · simp
      · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, Bool.true_xor]
        cases h : xs.count true % 2 with
        | zero => simp [Nat.add_mod, h]
        | succ r =>
            have hr : r = 0 := by omega
            subst hr
            simp [Nat.add_mod, h]

private theorem odd_weight_exists_iff (n : ℕ) (x : PNP.OracleCircuit.Word) (hx : x.length = n) :
    (∃ k ∈ (List.range ((n + 1) / 2)).map (fun j => 2 * j + 1), x.count true = k) ↔
      x.count true % 2 = 1 := by
  have hle : x.count true ≤ n := by
    rw [← hx]; exact List.count_le_length
  constructor
  · rintro ⟨k, hk, heq⟩
    rcases List.mem_map.mp hk with ⟨j, _, rfl⟩
    omega
  · intro hodd
    refine ⟨x.count true, ?_, rfl⟩
    rw [List.mem_map]
    refine ⟨x.count true / 2, List.mem_range.mpr (by omega), by omega⟩

private theorem ac0GateOp_valid_padMaj (n k offset : ℕ) {vc pos : ℕ} (g : AC0GateOp)
    (hval : g.valid vc pos = true) :
    (padMajGateOp n k offset g).valid n (pos + offset) = true := by
  cases g with
  | const _ => rfl
  | input idx =>
      simp only [padMajGateOp]
      split_ifs with h1
      · simp [AC0GateOp.valid, h1]
      · rfl
      · rfl
  | neg s =>
      simp only [AC0GateOp.valid, decide_eq_true_eq] at hval
      simp only [padMajGateOp, AC0GateOp.valid, decide_eq_true_eq]
      omega
  | andGate srcs =>
      simp only [AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hval
      simp only [padMajGateOp, AC0GateOp.valid, List.all_map, List.all_eq_true, Function.comp_def,
        decide_eq_true_eq]
      intro s hs; have := hval s hs; omega
  | orGate srcs =>
      simp only [AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hval
      simp only [padMajGateOp, AC0GateOp.valid, List.all_map, List.all_eq_true, Function.comp_def,
        decide_eq_true_eq]
      intro s hs; have := hval s hs; omega
  | mod3 srcs =>
      simp only [AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hval
      simp only [padMajGateOp, AC0GateOp.valid, List.all_map, List.all_eq_true, Function.comp_def,
        decide_eq_true_eq]
      intro s hs; have := hval s hs; omega

private theorem foldl_max_ge_init (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons z zs ih =>
      simp only [List.foldl_cons]
      exact le_trans (le_max_left a z) (ih (max a z))

private theorem foldl_max_mem_le (l : List ℕ) (a x : ℕ) (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact absurd hx List.not_mem_nil
  | cons y ys ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hys
      · exact le_trans (le_max_right a x) (foldl_max_ge_init ys (max a x))
      · exact ih (max a y) hys

private theorem getD_mem_of_lt {l : List ℕ} {i : ℕ} (hi : i < l.length) : l.getD i 0 ∈ l := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

private theorem parityFromMajCircuit_spec (M : AC0Circuit) (n : ℕ)
    (hwf : M.WellFormed) (hvc : M.varCount = 2 * n + 1)
    (hcomp : ∀ w ∈ PNP.ConstructiveKarpLipton.wordsOfLen (2 * n + 1), M.eval w = majWord w) :
    let P := parityFromMajCircuit M n
    P.WellFormed ∧
    P.varCount = n ∧
    P.depth ≤ M.depth + 2 ∧
    P.gates.length ≤ (n + 1) * (2 * M.gates.length + 2) + 1 ∧
    ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n, P.eval x = parityWord x := by
  intro P
  let stepFn : (List AC0GateOp × List ℕ) → ℕ → List AC0GateOp × List ℕ := fun acc k =>
    let step := emitExactWeightBlock M n k acc.1
    (step.1, acc.2 ++ [step.2])
  have hinv : ∀ (ks : List ℕ), (∀ k ∈ ks, k ≤ n) →
      ∀ (initGs : List AC0GateOp) (initWs : List ℕ),
      (∀ i : Fin initGs.length, (initGs[i.1]).valid n i.1 = true) →
      (∀ w ∈ initWs, w < initGs.length) →
      (∀ d ∈ ac0Depths initGs, d ≤ M.depth + 1) →
      (∀ x : PNP.OracleCircuit.Word, x.length = n →
        ∀ w ∈ initWs, w < initGs.length) →
      let res := ks.foldl stepFn (initGs, initWs)
      (res.1.length = initGs.length + ks.length * (2 * M.gates.length + 2)) ∧
      (∀ i : Fin res.1.length, (res.1[i.1]).valid n i.1 = true) ∧
      (∀ w ∈ res.2, w < res.1.length) ∧
      (∀ d ∈ ac0Depths res.1, d ≤ M.depth + 1) ∧
      (∀ x : PNP.OracleCircuit.Word, x.length = n →
        ∃ suffix : List Bool,
          ac0EvalGates x res.1 [] = ac0EvalGates x initGs [] ++ suffix ∧
          (∀ w ∈ res.2, w ∈ initWs ∨
            ∃ k ∈ ks, PNP.OracleCircuit.lookup (ac0EvalGates x res.1 []) w =
              decide (x.count true = k)) ∧
          (∀ k ∈ ks, ∃ w ∈ res.2,
            PNP.OracleCircuit.lookup (ac0EvalGates x res.1 []) w =
              decide (x.count true = k))) := by
    intro ks
    induction ks with
    | nil =>
        intro _ initGs initWs hval hw hdep _
        refine ⟨by simp, hval, hw, hdep, fun x _ => ⟨[], by simp, fun w h => Or.inl h,
          fun _ h => absurd h List.not_mem_nil⟩⟩
    | cons k rest ih =>
        intro hks initGs initWs hval hw hdep _
        have hk_le : k ≤ n := hks k (by simp)
        have hrest_le : ∀ k' ∈ rest, k' ≤ n := fun k' hk' => hks k' (by simp [hk'])
        simp only [List.foldl_cons]
        -- Analyze one `emitExactWeightBlock` step
        let off1 := initGs.length
        let g1 := M.gates.map (padMajGateOp n k off1)
        let w1 := off1 + M.output
        let off2 := off1 + M.gates.length
        let g2 := M.gates.map (padMajGateOp n (k + 1) off2)
        let w2 := off2 + M.output
        let wNeg := off2 + M.gates.length
        let wAnd := wNeg + 1
        let gs1 := initGs ++ g1 ++ g2 ++ [.neg w2, .andGate [w1, wNeg]]
        have hgs1_len : gs1.length = initGs.length + (2 * M.gates.length + 2) := by
          simp only [gs1, g1, g2, off1, off2, List.length_append, List.length_map,
            List.length_cons, List.length_nil]
          omega
        have hw1_lt : w1 < wAnd := by have := hwf.1; omega
        have hw2_lt : w2 < wNeg := by have := hwf.1; omega
        have hwNeg_lt : wNeg < wAnd := by omega
        have hwAnd_lt : wAnd < gs1.length := by omega
        -- Well-formedness of `gs1`
        have hget_coll : ∀ {l₁ l₂ : List AC0GateOp} (he : l₁ = l₂) {idx : ℕ} (hi : idx < l₁.length),
            l₁[idx] = l₂[idx]'(he ▸ hi) := by
          rintro _ _ rfl _ _; rfl
        have hval1 : ∀ i : Fin gs1.length, (gs1[i.1]).valid n i.1 = true := by
          intro ⟨i, hi⟩
          have hgs1_def : gs1 = initGs ++ (g1 ++ (g2 ++ [.neg w2, .andGate [w1, wNeg]])) := by
            simp [gs1, List.append_assoc]
          by_cases hA : i < initGs.length
          · have hget : gs1[i] = initGs[i] := by
              rw [hget_coll hgs1_def hi, List.getElem_append_left hA]
            rw [hget]; exact hval ⟨i, hA⟩
          · by_cases hB : i < initGs.length + M.gates.length
            · have hi1 : i - initGs.length < M.gates.length := by omega
              have hget : gs1[i] = padMajGateOp n k off1 (M.gates[i - initGs.length]) := by
                rw [hget_coll hgs1_def hi, List.getElem_append_right (by omega),
                  List.getElem_append_left (by simp [g1]; omega)]
                simp [g1]
              rw [hget]
              have hv := ac0GateOp_valid_padMaj n k off1 (M.gates[i - initGs.length])
                (hwf.2 ⟨i - initGs.length, hi1⟩)
              have heq_pos : i - initGs.length + off1 = i := by omega
              rwa [heq_pos] at hv
            · by_cases hC : i < initGs.length + M.gates.length + M.gates.length
              · have hi2 : i - off2 < M.gates.length := by omega
                have hget : gs1[i] = padMajGateOp n (k + 1) off2 (M.gates[i - off2]) := by
                  rw [hget_coll hgs1_def hi, List.getElem_append_right (by omega),
                    List.getElem_append_right (by simp [g1]; omega),
                    List.getElem_append_left (by simp [g1, g2, off2]; omega)]
                  simp [g2, g1, off2, off1, Nat.sub_sub]
                rw [hget]
                have hv := ac0GateOp_valid_padMaj n (k + 1) off2 (M.gates[i - off2])
                  (hwf.2 ⟨i - off2, hi2⟩)
                have heq_pos : i - off2 + off2 = i := by omega
                rwa [heq_pos] at hv
              · by_cases hD : i = wNeg
                · have hget : gs1[i] = .neg w2 := by
                    rw [hget_coll hgs1_def hi, List.getElem_append_right (by omega),
                      List.getElem_append_right (by simp [g1]; omega),
                      List.getElem_append_right (by simp [g1, g2]; omega)]
                    have h0 : i - initGs.length - g1.length - g2.length = 0 := by
                      simp [g1, g2]; omega
                    simp [h0]
                  rw [hget]; simp [AC0GateOp.valid]; omega
                · have hE : i = wAnd := by omega
                  have hget : gs1[i] = .andGate [w1, wNeg] := by
                    rw [hget_coll hgs1_def hi, List.getElem_append_right (by omega),
                      List.getElem_append_right (by simp [g1]; omega),
                      List.getElem_append_right (by simp [g1, g2]; omega)]
                    have h1 : i - initGs.length - g1.length - g2.length = 1 := by
                      simp [g1, g2]; omega
                    simp [h1]
                  rw [hget]; simp [AC0GateOp.valid]; omega
        -- Wire bounds of `initWs ++ [wAnd]`
        have hw1 : ∀ w ∈ initWs ++ [wAnd], w < gs1.length := by
          intro w hw'
          rcases List.mem_append.mp hw' with h1 | h2
          · exact lt_of_lt_of_le (hw w h1) (by omega)
          · simp only [List.mem_singleton] at h2; subst h2; exact hwAnd_lt
        -- Depth bound of `gs1`
        have hdep1 : ∀ d ∈ ac0Depths gs1, d ≤ M.depth + 1 := by
          have hd_init_len : (ac0Depths initGs).length = off1 := by
            unfold ac0Depths; rw [ac0Depths_length_aux]; simp [off1]
          have hd_M_len : (ac0Depths M.gates).length = M.gates.length := by
            unfold ac0Depths; rw [ac0Depths_length_aux]; simp
          have hd_g1 : ac0Depths (initGs ++ g1) = ac0Depths initGs ++ ac0Depths M.gates := by
            unfold ac0Depths
            rw [List.foldl_append]
            have h := ac0Depths_padMaj_eq n k M.gates (ac0Depths initGs) []
            rw [hd_init_len, List.append_nil] at h
            exact h
          have hd_g12 : ac0Depths (initGs ++ g1 ++ g2) =
              (ac0Depths initGs ++ ac0Depths M.gates) ++ ac0Depths M.gates := by
            unfold ac0Depths
            rw [List.foldl_append]
            have hprev : (initGs ++ g1).foldl (fun acc g => acc ++ [ac0GateDepth acc g]) [] =
                ac0Depths initGs ++ ac0Depths M.gates := hd_g1
            rw [hprev]
            have hlen12 : (ac0Depths initGs ++ ac0Depths M.gates).length = off2 := by
              rw [List.length_append, hd_init_len, hd_M_len]
            have h := ac0Depths_padMaj_eq n (k + 1) M.gates
              (ac0Depths initGs ++ ac0Depths M.gates) []
            rw [hlen12, List.append_nil] at h
            exact h
          have hM_mem_le : ∀ d ∈ ac0Depths M.gates, d ≤ M.depth := by
            intro d hd
            exact foldl_max_mem_le (ac0Depths M.gates) 0 d hd
          let ds12 := (ac0Depths initGs ++ ac0Depths M.gates) ++ ac0Depths M.gates
          have hdw1 : ds12.getD w1 0 ≤ M.depth := by
            have hlt1 : w1 < (ac0Depths initGs ++ ac0Depths M.gates).length := by
              rw [List.length_append, hd_init_len, hd_M_len]; have := hwf.1; omega
            have hge1 : (ac0Depths initGs).length ≤ w1 := by rw [hd_init_len]; omega
            have hget : ds12.getD w1 0 = (ac0Depths M.gates).getD M.output 0 := by
              simp only [ds12, List.getD_eq_getElem?_getD, w1]
              rw [List.getElem?_append_left hlt1, List.getElem?_append_right hge1, hd_init_len,
                Nat.add_sub_cancel_left]
            rw [hget]
            exact hM_mem_le _ (getD_mem_of_lt (by rw [hd_M_len]; exact hwf.1))
          have hdw2 : ds12.getD w2 0 ≤ M.depth := by
            have hge2 : (ac0Depths initGs ++ ac0Depths M.gates).length ≤ w2 := by
              rw [List.length_append, hd_init_len, hd_M_len]; omega
            have hget : ds12.getD w2 0 = (ac0Depths M.gates).getD M.output 0 := by
              simp only [ds12, List.getD_eq_getElem?_getD, w2]
              rw [List.getElem?_append_right hge2, List.length_append, hd_init_len, hd_M_len,
                Nat.add_sub_cancel_left]
            rw [hget]
            exact hM_mem_le _ (getD_mem_of_lt (by rw [hd_M_len]; exact hwf.1))
          have hgs1_depths : ac0Depths gs1 =
              ds12 ++ [ds12.getD w2 0] ++ [1 + max (max 0 (ds12.getD w1 0)) (ds12.getD w2 0)] := by
            have hlen_ds12 : ds12.length = wNeg := by
              simp only [ds12, List.length_append, hd_init_len, hd_M_len, wNeg, off2]
            have h1 : ac0Depths gs1 =
                ([AC0GateOp.neg w2, AC0GateOp.andGate [w1, wNeg]]).foldl
                  (fun acc g => acc ++ [ac0GateDepth acc g]) ds12 := by
              unfold ac0Depths gs1
              rw [List.foldl_append]
              rw [show (initGs ++ g1 ++ g2).foldl (fun acc g => acc ++ [ac0GateDepth acc g]) [] =
                ds12 from hd_g12]
            rw [h1]
            simp only [List.foldl_cons, List.foldl_nil, ac0GateDepth]
            have hw1_get : (ds12 ++ [ds12.getD w2 0]).getD w1 0 = ds12.getD w1 0 := by
              simp only [List.getD_eq_getElem?_getD]
              have hlt1 : w1 < ds12.length := by rw [hlen_ds12]; have := hwf.1; omega
              rw [List.getElem?_append_left hlt1]
            have hwNeg_get : (ds12 ++ [ds12.getD w2 0]).getD wNeg 0 = ds12.getD w2 0 := by
              simp only [List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (by rw [hlen_ds12]), hlen_ds12, Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]
            rw [hw1_get, hwNeg_get]
          rw [hgs1_depths]
          intro d hd
          rcases List.mem_append.mp hd with h12 | hlast
          · rcases List.mem_append.mp h12 with hds | hneg
            · rcases List.mem_append.mp hds with h01 | hM2
              · rcases List.mem_append.mp h01 with h0 | hM1
                · exact hdep d h0
                · exact le_trans (hM_mem_le d hM1) (Nat.le_succ _)
              · exact le_trans (hM_mem_le d hM2) (Nat.le_succ _)
            · simp only [List.mem_singleton] at hneg; subst hneg
              exact le_trans hdw2 (Nat.le_succ _)
          · simp only [List.mem_singleton] at hlast; subst hlast
            omega
        -- Apply IH on `rest`
        obtain ⟨hlen_r, hval_r, hw_r, hdep_r, heval_r⟩ :=
          ih hrest_le gs1 (initWs ++ [wAnd]) hval1 hw1 hdep1 (fun _ _ w h => hw1 w h)
        let res1 := rest.foldl stepFn (gs1, initWs ++ [wAnd])
        change res1.1.length = initGs.length + (k :: rest).length * (2 * M.gates.length + 2) ∧
          (∀ i : Fin res1.1.length, (res1.1[i.1]).valid n i.1 = true) ∧
          (∀ w ∈ res1.2, w < res1.1.length) ∧
          (∀ d ∈ ac0Depths res1.1, d ≤ M.depth + 1) ∧
          (∀ x : PNP.OracleCircuit.Word, x.length = n →
            ∃ suffix : List Bool,
              ac0EvalGates x res1.1 [] = ac0EvalGates x initGs [] ++ suffix ∧
              (∀ w ∈ res1.2, w ∈ initWs ∨
                ∃ k' ∈ k :: rest, PNP.OracleCircuit.lookup (ac0EvalGates x res1.1 []) w =
                  decide (x.count true = k')) ∧
              (∀ k' ∈ k :: rest, ∃ w ∈ res1.2,
                PNP.OracleCircuit.lookup (ac0EvalGates x res1.1 []) w =
                  decide (x.count true = k')))
        refine ⟨?_, hval_r, hw_r, hdep_r, ?_⟩
        · change (rest.foldl stepFn (gs1, initWs ++ [wAnd])).1.length = _
          rw [hlen_r, hgs1_len, List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
        · intro x hx
          obtain ⟨suf_r, hsuf_r, hmem_r, hex_r⟩ := heval_r x hx
          -- Compute `ac0EvalGates x gs1 []` explicitly
          let ev0 := ac0EvalGates x initGs []
          have hev0_len : ev0.length = off1 := by
            simp [ev0, ac0EvalGates_length_aux, off1]
          let w_k := x ++ List.replicate (n + 1 - k) true ++ List.replicate k false
          let w_k1 := x ++ List.replicate (n + 1 - (k + 1)) true ++ List.replicate (k + 1) false
          have hev_g1 : ac0EvalGates x (initGs ++ g1) [] = ev0 ++ ac0EvalGates w_k M.gates [] := by
            rw [ac0EvalGates_append_blocks]
            have h := ac0EvalGates_padMaj_eq n k x hx M.gates ev0 []
            rw [hev0_len, List.append_nil] at h
            exact h
          have hev01_len : (ev0 ++ ac0EvalGates w_k M.gates []).length = off2 := by
            rw [List.length_append, hev0_len, ac0EvalGates_length_aux]; simp [off2]
          have hev_g12 : ac0EvalGates x (initGs ++ g1 ++ g2) [] =
              (ev0 ++ ac0EvalGates w_k M.gates []) ++ ac0EvalGates w_k1 M.gates [] := by
            rw [ac0EvalGates_append_blocks, hev_g1]
            have h := ac0EvalGates_padMaj_eq n (k + 1) x hx M.gates
              (ev0 ++ ac0EvalGates w_k M.gates []) []
            rw [hev01_len, List.append_nil] at h
            exact h
          let ev12 := (ev0 ++ ac0EvalGates w_k M.gates []) ++ ac0EvalGates w_k1 M.gates []
          have hev12_len : ev12.length = wNeg := by
            simp only [ev12, List.length_append, hev0_len, ac0EvalGates_length_aux, wNeg, off2,
              List.length_nil]
            omega
          have hw1_eval : PNP.OracleCircuit.lookup ev12 w1 = decide (k ≤ x.count true) := by
            have hlt1 : w1 < (ev0 ++ ac0EvalGates w_k M.gates []).length := by
              rw [List.length_append, hev0_len, ac0EvalGates_length_aux]; simp; have := hwf.1; omega
            have hge1 : ev0.length ≤ w1 := by rw [hev0_len]; omega
            have h1 : PNP.OracleCircuit.lookup ev12 w1 = M.eval w_k := by
              unfold AC0Circuit.eval PNP.OracleCircuit.lookup
              simp only [ev12, w1]
              rw [List.getElem?_append_left hlt1, List.getElem?_append_right hge1, hev0_len,
                Nat.add_sub_cancel_left]
            rw [h1, hcomp w_k ((PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff _ _).mpr (by
              simp [w_k, hx]; omega)),
              majWord_pad_iff n k (by omega) x hx]
          have hw2_eval : PNP.OracleCircuit.lookup ev12 w2 = decide (k + 1 ≤ x.count true) := by
            have hge2 : (ev0 ++ ac0EvalGates w_k M.gates []).length ≤ w2 := by
              rw [List.length_append, hev0_len, ac0EvalGates_length_aux]
              simp only [List.length_nil, Nat.zero_add]
              omega
            have h2 : PNP.OracleCircuit.lookup ev12 w2 = M.eval w_k1 := by
              unfold AC0Circuit.eval PNP.OracleCircuit.lookup
              simp only [ev12, w2]
              rw [List.getElem?_append_right hge2, List.length_append, hev0_len,
                ac0EvalGates_length_aux, List.length_nil, Nat.zero_add, Nat.add_sub_cancel_left]
            rw [h2, hcomp w_k1 ((PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff _ _).mpr (by
              simp [w_k1, hx]; omega)),
              majWord_pad_iff n (k + 1) (by omega) x hx]
          have hev_gs1 : ac0EvalGates x gs1 [] =
              ev12 ++ [!decide (k + 1 ≤ x.count true), decide (x.count true = k)] := by
            unfold gs1
            rw [ac0EvalGates_append_blocks, hev_g12]
            change ([AC0GateOp.neg w2, AC0GateOp.andGate [w1, wNeg]]).foldl
              (fun acc g => acc ++ [g.eval x acc]) ev12 = _
            simp only [List.foldl_cons, List.foldl_nil, AC0GateOp.eval, hw2_eval]
            have hl1 : PNP.OracleCircuit.lookup (ev12 ++ [!decide (k + 1 ≤ x.count true)]) w1 =
                decide (k ≤ x.count true) := by
              rw [← hw1_eval]
              unfold PNP.OracleCircuit.lookup
              rw [List.getElem?_append_left (by rw [hev12_len]; have := hwf.1; omega)]
            have hl2 : PNP.OracleCircuit.lookup (ev12 ++ [!decide (k + 1 ≤ x.count true)]) wNeg =
                !decide (k + 1 ≤ x.count true) := by
              unfold PNP.OracleCircuit.lookup
              rw [List.getElem?_append_right (by rw [hev12_len]), hev12_len, Nat.sub_self,
                List.getElem?_cons_zero]
              rfl
            have hand : (decide (k ≤ x.count true) && !decide (k + 1 ≤ x.count true)) =
                decide (x.count true = k) := by
              by_cases h1 : k ≤ x.count true <;> by_cases h2 : k + 1 ≤ x.count true
              · simp [h1, h2]; omega
              · simp [h1, h2]; omega
              · omega
              · simp [h1, h2]; omega
            simp only [List.all_cons, List.all_nil, Bool.and_true, hl1, hl2, hand,
              List.append_assoc, List.singleton_append]
          have hwAnd_in_res : PNP.OracleCircuit.lookup
              (ac0EvalGates x res1.1 []) wAnd =
              decide (x.count true = k) := by
            change PNP.OracleCircuit.lookup
              (ac0EvalGates x (rest.foldl stepFn (gs1, initWs ++ [wAnd])).1 []) wAnd = _
            rw [hsuf_r]
            unfold PNP.OracleCircuit.lookup
            rw [List.getElem?_append_left (by rw [hev_gs1, List.length_append, hev12_len]; simp; omega)]
            rw [hev_gs1, List.getElem?_append_right (by rw [hev12_len]; omega), hev12_len]
            have hidx : wAnd - wNeg = 1 := by omega
            rw [hidx]; rfl
          refine ⟨ac0EvalGates w_k M.gates [] ++ ac0EvalGates w_k1 M.gates [] ++
              [!decide (k + 1 ≤ x.count true), decide (x.count true = k)] ++ suf_r, ?_, ?_, ?_⟩
          · change ac0EvalGates x (rest.foldl stepFn (gs1, initWs ++ [wAnd])).1 [] = _
            rw [hsuf_r, hev_gs1]
            simp only [ev12, ev0, List.append_assoc]
          · intro w hw_res
            rcases hmem_r w hw_res with hinit | ⟨k', hk', heq⟩
            · rcases List.mem_append.mp hinit with h0 | hnew
              · exact Or.inl h0
              · simp only [List.mem_singleton] at hnew; subst hnew
                exact Or.inr ⟨k, by simp, hwAnd_in_res⟩
            · exact Or.inr ⟨k', by simp [hk'], heq⟩
          · intro k' hk'
            rcases List.mem_cons.mp hk' with rfl | hrest'
            · have hsub : ∀ (l : List ℕ) (accG : List AC0GateOp) (accW : List ℕ) (w : ℕ),
                  w ∈ accW → w ∈ (l.foldl stepFn (accG, accW)).2 := by
                intro l
                induction l with
                | nil => intro _ _ _ h; exact h
                | cons a as iha =>
                    intro accG accW w hw'
                    exact iha _ _ w (List.mem_append_left _ hw')
              exact ⟨wAnd, hsub rest gs1 (initWs ++ [wAnd]) wAnd (by simp), hwAnd_in_res⟩
            · exact hex_r k' hrest'
  let oddKs := (List.range ((n + 1) / 2)).map (fun j => 2 * j + 1)
  have hodd_le : ∀ k ∈ oddKs, k ≤ n := by
    intro k hk
    rcases List.mem_map.mp hk with ⟨j, hj, rfl⟩
    have := List.mem_range.mp hj
    omega
  obtain ⟨hlen_res, hval_res, hw_res, hdep_res, heval_res⟩ :=
    hinv oddKs hodd_le [] [] (fun i => absurd i.2 (Nat.not_lt_zero _))
      (fun _ h => absurd h List.not_mem_nil)
      (fun _ h => absurd h (by simp [ac0Depths]))
      (fun _ _ _ h => absurd h List.not_mem_nil)
  let res := oddKs.foldl stepFn ([], [])
  have hP_eq : P = ⟨n, res.1 ++ [.orGate res.2], res.1.length⟩ := rfl
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · -- WellFormed
    rw [hP_eq]
    refine ⟨by simp, ?_⟩
    intro ⟨i, hi⟩
    by_cases hlt : i < res.1.length
    · rw [List.getElem_append_left hlt]
      exact hval_res ⟨i, hlt⟩
    · have heq : i = res.1.length := by simp at hi; omega
      simp only [heq, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero, AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq]
      exact hw_res
  · -- Depth ≤ M.depth + 2
    rw [hP_eq]
    unfold AC0Circuit.depth ac0Depths
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, ac0GateDepth]
    apply list_foldl_max_le _ 0 (M.depth + 2) (Nat.zero_le _)
    intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · exact le_trans (hdep_res d h1) (Nat.le_succ _)
    · simp only [List.mem_singleton] at h2; subst h2
      have hfold : res.2.foldl (fun acc s => max acc ((ac0Depths res.1).getD s 0)) 0 ≤
          M.depth + 1 := by
        have hgen : ∀ (ws : List ℕ) (a : ℕ), a ≤ M.depth + 1 →
            (∀ w ∈ ws, w < res.1.length) →
            ws.foldl (fun acc s => max acc ((ac0Depths res.1).getD s 0)) a ≤ M.depth + 1 := by
          intro ws
          induction ws with
          | nil => intro a ha _; exact ha
          | cons w ws ihw =>
              intro a ha hws
              simp only [List.foldl_cons]
              have hw_lt : w < (ac0Depths res.1).length := by
                unfold ac0Depths; rw [ac0Depths_length_aux]; simp; exact hws w (by simp)
              have hdw : (ac0Depths res.1).getD w 0 ≤ M.depth + 1 :=
                hdep_res _ (getD_mem_of_lt hw_lt)
              exact ihw (max a ((ac0Depths res.1).getD w 0)) (max_le ha hdw)
                (fun u hu => hws u (by simp [hu]))
        exact hgen res.2 0 (Nat.zero_le _) hw_res
      change 1 + res.2.foldl (fun acc s => max acc ((ac0Depths res.1).getD s 0)) 0 ≤ M.depth + 2
      omega
  · -- Size ≤ (n + 1) * (2 * M.gates.length + 2) + 1
    rw [hP_eq]
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [hlen_res]
    have hodd_len : oddKs.length ≤ n + 1 := by simp [oddKs]; omega
    have hmul := Nat.mul_le_mul_right (2 * M.gates.length + 2) hodd_len
    simp at hmul ⊢
    omega
  · -- Exact evaluation equals `parityWord`
    intro x hx_mem
    have hx : x.length = n := (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mp hx_mem
    obtain ⟨_, _, hmem, hex⟩ := heval_res x hx
    rw [hP_eq]
    unfold AC0Circuit.eval
    rw [ac0EvalGates_append_blocks]
    change PNP.OracleCircuit.lookup
      (ac0EvalGates x res.1 [] ++ [(AC0GateOp.orGate res.2).eval x (ac0EvalGates x res.1 [])])
      res.1.length = parityWord x
    have hlen_ev : (ac0EvalGates x res.1 []).length = res.1.length := by
      rw [ac0EvalGates_length_aux]; simp
    unfold PNP.OracleCircuit.lookup
    rw [List.getElem?_append_right (by rw [hlen_ev]), hlen_ev, Nat.sub_self,
      List.getElem?_cons_zero]
    simp only [Option.getD_some, AC0GateOp.eval]
    rw [parityWord_eq_count_mod2]
    cases hodd : decide (x.count true % 2 = 1) with
    | true =>
        rw [decide_eq_true_eq] at hodd
        obtain ⟨k, hk, heq⟩ := (odd_weight_exists_iff n x hx).mpr hodd
        obtain ⟨w, hw, hlook⟩ := hex k hk
        rw [List.any_eq_true]
        exact ⟨w, hw, by rw [hlook, decide_eq_true_eq]; exact heq⟩
    | false =>
        rw [decide_eq_false_iff_not] at hodd
        rw [Bool.eq_false_iff]
        intro hany
        rw [List.any_eq_true] at hany
        obtain ⟨w, hw, hlook⟩ := hany
        rcases hmem w hw with hnil | ⟨k, hk, heq⟩
        · exact absurd hnil List.not_mem_nil
        · rw [heq, decide_eq_true_eq] at hlook
          exact hodd ((odd_weight_exists_iff n x hx).mp ⟨k, hk, hlook⟩)

/-- **Unconditional `MAJ ∉ AC⁰[3]` from Razborov–Smolensky (`majWord_not_in_AC0_mod3`):**
No constant-depth polynomial-size `AC0Circuit` family (with `AND`, `OR`, `NOT`, and `MOD_3` gates)
computes `majWord` on all input lengths. Paired with `shaltiel_viola_noise_oracle_to_coin_distinguisher`
and `neyman_pearson_maj_optimal`, this formalizes the Shaltiel–Viola (2010) `MAJ` barrier:
non-adaptive black-box hardness amplification beyond `1/2 - 1/polylog` requires computing `MAJ`,
which lies strictly outside `AC⁰[3]`. -/
theorem majWord_not_in_AC0_mod3 (d A k : ℕ) (M : ℕ → AC0Circuit)
    (hwf : ∀ m, (M m).WellFormed) (hvc : ∀ m, (M m).varCount = m)
    (hdepth : ∀ m, (M m).depth ≤ d) (hsize : ∀ m, (M m).gates.length ≤ A * (m + 2) ^ k) :
    ¬ (∀ m, ∀ w ∈ PNP.ConstructiveKarpLipton.wordsOfLen m, (M m).eval w = majWord w) := by
  intro hcomp
  let P : ℕ → AC0Circuit := fun n => parityFromMajCircuit (M (2 * n + 1)) n
  let A' : ℕ := (2 * A * 2 ^ k + 3)
  have hP_wf : ∀ n, (P n).WellFormed := fun n =>
    (parityFromMajCircuit_spec (M (2 * n + 1)) n (hwf _) (hvc _) (hcomp _)).1
  have hP_vc : ∀ n, (P n).varCount = n := fun n =>
    (parityFromMajCircuit_spec (M (2 * n + 1)) n (hwf _) (hvc _) (hcomp _)).2.1
  have hP_dep : ∀ n, (P n).depth ≤ d + 2 := fun n =>
    le_trans (parityFromMajCircuit_spec (M (2 * n + 1)) n (hwf _) (hvc _) (hcomp _)).2.2.1
      (Nat.add_le_add_right (hdepth _) 2)
  have hP_sz : ∀ n, (P n).gates.length ≤ A' * (n + 2) ^ (k + 1) := by
    intro n
    have hsp := (parityFromMajCircuit_spec (M (2 * n + 1)) n (hwf _) (hvc _) (hcomp _)).2.2.2.1
    have hMsz := hsize (2 * n + 1)
    have hbase : 2 * n + 1 + 2 ≤ 2 * (n + 2) := by omega
    have hpow : (2 * n + 1 + 2) ^ k ≤ 2 ^ k * (n + 2) ^ k :=
      (Nat.pow_le_pow_left hbase k).trans_eq (mul_pow 2 (n + 2) k)
    have hone : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
    have hinner : 2 * (M (2 * n + 1)).gates.length + 2 ≤ (2 * A * 2 ^ k + 2) * (n + 2) ^ k := by
      calc 2 * (M (2 * n + 1)).gates.length + 2
        _ ≤ 2 * (A * (2 * n + 1 + 2) ^ k) + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hMsz) 2
        _ ≤ 2 * (A * (2 ^ k * (n + 2) ^ k)) + 2 * (n + 2) ^ k :=
              Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left A hpow))
                (Nat.mul_le_mul_left 2 hone)
        _ = (2 * A * 2 ^ k + 2) * (n + 2) ^ k := by ring
    have hone_k1 : 1 ≤ (n + 2) ^ (k + 1) := Nat.pow_pos (by omega)
    calc (P n).gates.length
      _ ≤ (n + 1) * (2 * (M (2 * n + 1)).gates.length + 2) + 1 := hsp
      _ ≤ (n + 2) * ((2 * A * 2 ^ k + 2) * (n + 2) ^ k) + (n + 2) ^ (k + 1) :=
            Nat.add_le_add (Nat.mul_le_mul (by omega) hinner) hone_k1
      _ = A' * (n + 2) ^ (k + 1) := by
            dsimp only [A']; rw [pow_succ]; ring
  have hP_eval : ∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n, (P n).eval x = parityWord x :=
    fun n => (parityFromMajCircuit_spec (M (2 * n + 1)) n (hwf _) (hvc _) (hcomp _)).2.2.2.2
  exact PNP.AC0ParityLowerBound.parity_not_in_AC0 (d + 2) A' (k + 1) P
    hP_wf hP_vc hP_dep hP_sz hP_eval

/-! ## Section 3: Non-Black-Box Foil — Applebaum–Ishai–Kushilevitz (`SICOMP '06`) `NC⁰_3` PRGs -/

/-- Locality `≤ c` (`NC⁰_c`): every output bit `j : Fin m` of `g : (Fin n → Bool) → (Fin m → Bool)`
depends on at most `c` input coordinates. -/
def HasLocality {n m : ℕ} (c : ℕ) (g : (Fin n → Bool) → (Fin m → Bool)) : Prop :=
  ∀ j : Fin m, ∃ S : Finset (Fin n), S.card ≤ c ∧
    ∀ x y : Fin n → Bool, (∀ i ∈ S, x i = y i) → g x j = g y j

/-- **Stretch-Preserving Perfect Randomized Encoding (`StretchPreservingRE`):**
An encoding `G_hat : (Fin k → Bool) × (Fin ρ → Bool) → (Fin (k + m + ρ) → Bool)` of a base
generator `G : (Fin k → Bool) → (Fin (k + m) → Bool)` with a bijective simulator
`Sim : (Fin (k + m) → Bool) × (Fin ρ → Bool) ≃ (Fin (k + m + ρ) → Bool)` satisfying exact
pointwise pushforward privacy for every `x`. Both `G` and `G_hat` have exact stretch `m`. -/
structure StretchPreservingRE (k m ρ : ℕ) (G : (Fin k → Bool) → (Fin (k + m) → Bool)) where
  -- Encoded generator mapping `(x, r)` to `(k + m + ρ)` output bits.
  encode : (Fin k → Bool) × (Fin ρ → Bool) → (Fin (k + m + ρ) → Bool)
  -- Bijective simulator witnessing uniformity of `Sim(U_{k+m}, U_ρ)`.
  sim : (Fin (k + m) → Bool) × (Fin ρ → Bool) ≃ (Fin (k + m + ρ) → Bool)
  -- Exact perfect privacy: for every `x` and `z`, `encode(x, U_ρ)` matches `sim(G x, U_ρ)` in count.
  privacy : ∀ (x : Fin k → Bool) (z : Fin (k + m + ρ) → Bool),
    (Finset.univ.filter (fun r : Fin ρ → Bool => encode (x, r) = z)).card =
      (Finset.univ.filter (fun r' : Fin ρ → Bool => sim (G x, r') = z)).card

/-- Exact rational distinguishing advantage of a distinguisher `D` between `G(U_k)` and `U_out`. -/
def prgAdvQ {k out : ℕ} (G : (Fin k → Bool) → (Fin out → Bool))
    (D : (Fin out → Bool) → Bool) : ℚ :=
  ((Finset.univ.filter (fun x : Fin k → Bool => D (G x) = true)).card : ℚ) / ((2 ^ k : ℕ) : ℚ) -
    ((Finset.univ.filter (fun z : Fin out → Bool => D z = true)).card : ℚ) / ((2 ^ out : ℕ) : ℚ)

/-- **AIK '06 Theorem 4.1 — Exact PRG Security Preservation under Stretch-Preserving Perfect RE
(`aik06_re_preserves_prg_security`):**
If `RE` is a stretch-preserving perfect randomized encoding of `G : (Fin k → Bool) → (Fin (k + m) → Bool)`,
then for EVERY distinguisher `D` on `k + m + ρ` bits:
1. `prgAdvQ (fun p => RE.encode p) D` equals the exact average over `r' : Fin ρ → Bool` of
   `prgAdvQ G (fun y => D (RE.sim (y, r')))`;
2. Consequently, if `G` fools every simulator-composed distinguisher `D_{r'}(y) := D (RE.sim (y, r'))`
   with advantage `≤ ε`, then `RE.encode` fools `D` with advantage `≤ ε` (preserving exact stretch `m`!). -/
theorem aik06_re_preserves_prg_security {k m ρ : ℕ} {G : (Fin k → Bool) → (Fin (k + m) → Bool)}
    (RE : StretchPreservingRE k m ρ G) (D : (Fin (k + m + ρ) → Bool) → Bool) :
    let G_flat : (Fin (k + ρ) → Bool) → (Fin (k + m + ρ) → Bool) :=
      fun u => RE.encode (fun i => u ⟨i.1, by omega⟩, fun j => u ⟨k + j.1, by omega⟩)
    prgAdvQ G_flat D =
      (∑ r' : Fin ρ → Bool, prgAdvQ G (fun y => D (RE.sim (y, r')))) / ((2 ^ ρ : ℕ) : ℚ) ∧
    (∀ ε : ℚ, (∀ r' : Fin ρ → Bool, |prgAdvQ G (fun y => D (RE.sim (y, r')))| ≤ ε) →
      |prgAdvQ G_flat D| ≤ ε) := by
  intro G_flat
  let splitEquiv : (Fin (k + ρ) → Bool) ≃ (Fin k → Bool) × (Fin ρ → Bool) :=
    { toFun := fun u => (fun i => u ⟨i.1, by omega⟩, fun j => u ⟨k + j.1, by omega⟩)
      invFun := fun p t =>
        if h : t.1 < k then p.1 ⟨t.1, h⟩ else p.2 ⟨t.1 - k, by omega⟩
      left_inv := fun u => by
        funext ⟨t, ht⟩
        by_cases h : t < k
        · simp [h]
        · simp [h, Nat.add_sub_cancel' (le_of_not_gt h)]
      right_inv := fun ⟨x, r⟩ => by
        ext i
        · simp [i.2]
        · have h : ¬ (k + i.1 < k) := by omega
          simp [h] }
  have hsum_gen :
      ((Finset.univ.filter (fun u : Fin (k + ρ) → Bool => D (G_flat u) = true)).card : ℚ) =
      ∑ r' : Fin ρ → Bool,
        ((Finset.univ.filter (fun x : Fin k → Bool => D (RE.sim (G x, r')) = true)).card : ℚ) := by
    have h1 :
        (Finset.univ.filter (fun u : Fin (k + ρ) → Bool => D (G_flat u) = true)).card =
        ∑ x : Fin k → Bool, ∑ r : Fin ρ → Bool, if D (RE.encode (x, r)) = true then 1 else 0 := by
      rw [Finset.card_filter]
      exact (Fintype.sum_equiv splitEquiv _ (fun p => if D (RE.encode p) = true then 1 else 0)
        (fun _ => rfl)).trans (Fintype.sum_prod_type _)
    have h2 : ∀ x : Fin k → Bool,
        ∑ r : Fin ρ → Bool, (if D (RE.encode (x, r)) = true then 1 else 0) =
        ∑ r' : Fin ρ → Bool, (if D (RE.sim (G x, r')) = true then 1 else 0) := by
      intro x
      have hf1 : ∑ r : Fin ρ → Bool, (if D (RE.encode (x, r)) = true then 1 else 0) =
          ∑ z : Fin (k + m + ρ) → Bool,
            if D z = true then (Finset.univ.filter (fun r => RE.encode (x, r) = z)).card else 0 := by
        rw [← Finset.sum_fiberwise (g := fun r => RE.encode (x, r))]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : D z = true
        · simp only [hz, ↓reduceIte]
          calc ∑ r ∈ Finset.univ.filter (fun r => RE.encode (x, r) = z),
                (if D (RE.encode (x, r)) = true then 1 else 0)
            _ = ∑ _r ∈ Finset.univ.filter (fun r => RE.encode (x, r) = z), 1 :=
                  Finset.sum_congr rfl fun r hr => by
                    rw [(Finset.mem_filter.mp hr).2]; simp [hz]
            _ = (Finset.univ.filter (fun r => RE.encode (x, r) = z)).card := by simp
        · have hzf : D z = false := Bool.eq_false_iff.mpr hz
          simp only [hzf, Bool.false_eq_true, ↓reduceIte]
          exact Finset.sum_eq_zero fun r hr => by
            rw [(Finset.mem_filter.mp hr).2, hzf]
            rfl
      have hf2 : ∑ r' : Fin ρ → Bool, (if D (RE.sim (G x, r')) = true then 1 else 0) =
          ∑ z : Fin (k + m + ρ) → Bool,
            if D z = true then (Finset.univ.filter (fun r' => RE.sim (G x, r') = z)).card else 0 := by
        rw [← Finset.sum_fiberwise (g := fun r' => RE.sim (G x, r'))]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : D z = true
        · simp only [hz, ↓reduceIte]
          calc ∑ r' ∈ Finset.univ.filter (fun r' => RE.sim (G x, r') = z),
                (if D (RE.sim (G x, r')) = true then 1 else 0)
            _ = ∑ _r' ∈ Finset.univ.filter (fun r' => RE.sim (G x, r') = z), 1 :=
                  Finset.sum_congr rfl fun r' hr' => by
                    rw [(Finset.mem_filter.mp hr').2]; simp [hz]
            _ = (Finset.univ.filter (fun r' => RE.sim (G x, r') = z)).card := by simp
        · have hzf : D z = false := Bool.eq_false_iff.mpr hz
          simp only [hzf, Bool.false_eq_true, ↓reduceIte]
          exact Finset.sum_eq_zero fun r' hr' => by
            rw [(Finset.mem_filter.mp hr').2, hzf]
            rfl
      rw [hf1, hf2]
      refine Finset.sum_congr rfl fun z _ => by rw [RE.privacy x z]
    have hnat :
        (Finset.univ.filter (fun u : Fin (k + ρ) → Bool => D (G_flat u) = true)).card =
        ∑ r' : Fin ρ → Bool,
          (Finset.univ.filter (fun x : Fin k → Bool => D (RE.sim (G x, r')) = true)).card := by
      rw [h1]
      simp_rw [h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r' _ => ?_
      rw [Finset.card_filter]
    exact_mod_cast hnat
  have hsum_unif :
      ((Finset.univ.filter (fun z : Fin (k + m + ρ) → Bool => D z = true)).card : ℚ) =
      ∑ r' : Fin ρ → Bool,
        ((Finset.univ.filter (fun y : Fin (k + m) → Bool => D (RE.sim (y, r')) = true)).card : ℚ) := by
    have hnat :
        (Finset.univ.filter (fun z : Fin (k + m + ρ) → Bool => D z = true)).card =
        ∑ r' : Fin ρ → Bool,
          (Finset.univ.filter (fun y : Fin (k + m) → Bool => D (RE.sim (y, r')) = true)).card := by
      rw [Finset.card_filter]
      rw [← Fintype.sum_equiv RE.sim _ (fun z => if D z = true then 1 else 0) (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r' _ => ?_
      rw [Finset.card_filter]
    exact_mod_cast hnat
  have havg :
      prgAdvQ G_flat D =
        (∑ r' : Fin ρ → Bool, prgAdvQ G (fun y => D (RE.sim (y, r')))) / ((2 ^ ρ : ℕ) : ℚ) := by
    unfold prgAdvQ
    rw [hsum_gen, hsum_unif, Finset.sum_sub_distrib, sub_div]
    have hpow1 : ((2 ^ (k + ρ) : ℕ) : ℚ) = ((2 ^ k : ℕ) : ℚ) * ((2 ^ ρ : ℕ) : ℚ) := by
      rw [pow_add]; push_cast; rfl
    have hpow2 : ((2 ^ (k + m + ρ) : ℕ) : ℚ) = ((2 ^ (k + m) : ℕ) : ℚ) * ((2 ^ ρ : ℕ) : ℚ) := by
      rw [pow_add]; push_cast; rfl
    rw [hpow1, hpow2]
    have hterm1 : (∑ r' : Fin ρ → Bool,
        ((Finset.univ.filter (fun x : Fin k → Bool => D (RE.sim (G x, r')) = true)).card : ℚ)) /
        (((2 ^ k : ℕ) : ℚ) * ((2 ^ ρ : ℕ) : ℚ)) =
        (∑ r' : Fin ρ → Bool,
          ((Finset.univ.filter (fun x : Fin k → Bool => D (RE.sim (G x, r')) = true)).card : ℚ) /
            ((2 ^ k : ℕ) : ℚ)) / ((2 ^ ρ : ℕ) : ℚ) := by
      rw [← div_div, Finset.sum_div]
    have hterm2 : (∑ r' : Fin ρ → Bool,
        ((Finset.univ.filter (fun y : Fin (k + m) → Bool => D (RE.sim (y, r')) = true)).card : ℚ)) /
        (((2 ^ (k + m) : ℕ) : ℚ) * ((2 ^ ρ : ℕ) : ℚ)) =
        (∑ r' : Fin ρ → Bool,
          ((Finset.univ.filter (fun y : Fin (k + m) → Bool => D (RE.sim (y, r')) = true)).card : ℚ) /
            ((2 ^ (k + m) : ℕ) : ℚ)) / ((2 ^ ρ : ℕ) : ℚ) := by
      rw [← div_div, Finset.sum_div]
    rw [hterm1, hterm2]
  refine ⟨havg, ?_⟩
  intro ε hε
  rw [havg]
  have hpos : (0 : ℚ) < ((2 ^ ρ : ℕ) : ℚ) := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc |∑ r' : Fin ρ → Bool, prgAdvQ G (fun y => D (RE.sim (y, r')))|
    _ ≤ ∑ r' : Fin ρ → Bool, |prgAdvQ G (fun y => D (RE.sim (y, r')))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r' : Fin ρ → Bool, ε := Finset.sum_le_sum (fun r' _ => hε r')
    _ = ε * ((2 ^ ρ : ℕ) : ℚ) := by
          simp [mul_comm]

/-- **Concrete `AIK '06` Locality-`3` (`NC⁰_3`) Randomized Encoding of `PARITY_{d+1}` (`parityRE`):**
Encodes `x : Fin (d + 1) → Bool` with `d` random masking bits `r : Fin d → Bool` into `d + 1`
output bits `y_i = x_i ⊕ r_{i-1} ⊕ r_i` (with boundary terms omitted), so every output bit depends
on at most `3` input bits while `parityVec y = parityVec x` and `y` is uniformly random on the
hyperplane of matching parity. -/
def parityRE (d : ℕ) (x : Fin (d + 1) → Bool) (r : Fin d → Bool) (i : Fin (d + 1)) : Bool :=
  xor (x i)
    (xor (if h : 0 < i.1 then r ⟨i.1 - 1, by omega⟩ else false)
         (if h : i.1 < d then r ⟨i.1, h⟩ else false))

/-- Simulator for `parityRE`: given parity bit `b` and `r' : Fin d → Bool`, outputs `r'` on the
first `d` coordinates and `b ⊕ parityVec r'` on the final coordinate `d`. -/
def parityRESim (d : ℕ) : Bool × (Fin d → Bool) ≃ (Fin (d + 1) → Bool) where
  toFun p i :=
    if h : i.1 < d then p.2 ⟨i.1, h⟩
    else xor p.1 (parityVec p.2)
  invFun y := (parityVec y, fun j => y ⟨j.1, by omega⟩)
  left_inv p := by
    rcases p with ⟨b, r'⟩
    apply Prod.ext
    · simp only
      have hpar : ∀ (n : ℕ) (v : Fin (n + 1) → Bool),
          parityVec v = xor (parityVec (fun j : Fin n => v ⟨j.1, by omega⟩)) (v ⟨n, Nat.lt_succ_self n⟩) := by
        intro n v
        have h1 : ∀ (k : ℕ) (u : Fin k → Bool),
            parityVec u = parityWord (List.ofFn u) := by
          intro k u
          rw [parityWord_eq_count_mod2]
          unfold parityVec
          rw [count_true_ofFn u]
        rw [h1, h1, List.ofFn_succ', List.concat_eq_append]
        have happ : parityWord (List.ofFn (fun i : Fin n => v i.castSucc) ++ [v (Fin.last n)]) =
            xor (parityWord (List.ofFn (fun i : Fin n => v i.castSucc))) (v (Fin.last n)) := by
          rw [parityWord_append]; simp [parityWord]
        exact happ
      rw [hpar]
      have hfirst : (fun j : Fin d => if h : j.1 < d then r' ⟨j.1, h⟩ else xor b (parityVec r')) = r' := by
        funext j; simp [j.2]
      have hlast : ¬ (d < d) := Nat.lt_irrefl d
      rw [hfirst]
      simp only [hlast, ↓reduceDIte]
      cases b <;> cases parityVec r' <;> rfl
    · funext j
      simp [j.2]
  right_inv y := by
    funext i
    by_cases h : i.1 < d
    · simp [h]
    · have hi_lt : i.1 < d + 1 := i.2
      have hi_val : i.1 = d := by omega
      have hid : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hi_val
      subst hid
      have hnd : ¬ (d < d) := Nat.lt_irrefl d
      simp only [hnd, ↓reduceDIte]
      have h1 : ∀ (k : ℕ) (u : Fin k → Bool), parityVec u = parityWord (List.ofFn u) := by
        intro k u
        rw [parityWord_eq_count_mod2]
        unfold parityVec
        rw [count_true_ofFn u]
      have hpar : parityVec y =
          xor (parityVec (fun j : Fin d => y ⟨j.1, by omega⟩)) (y ⟨d, Nat.lt_succ_self d⟩) := by
        rw [h1, h1, List.ofFn_succ', List.concat_eq_append]
        have happ : parityWord (List.ofFn (fun i : Fin d => y i.castSucc) ++ [y (Fin.last d)]) =
            xor (parityWord (List.ofFn (fun i : Fin d => y i.castSucc))) (y (Fin.last d)) := by
          rw [parityWord_append]; simp [parityWord]
        exact happ
      rw [hpar]
      cases parityVec (fun j : Fin d => y ⟨j.1, by omega⟩) <;> cases y ⟨d, Nat.lt_succ_self d⟩ <;> rfl

/-- Exact prefix-sum inversion of `parityRE`: given `x` and `y` of matching parity, recovers the
unique masking vector `r : Fin d → Bool` with `parityRE d x r = y`. -/
def parityRERecoverMask (d : ℕ) (x y : Fin (d + 1) → Bool) (j : Fin d) : Bool :=
  (List.range (j.1 + 1)).foldl
    (fun acc t => if h : t < d + 1 then xor acc (xor (x ⟨t, h⟩) (y ⟨t, h⟩)) else acc) false

private theorem parityRERecoverMask_step (d : ℕ) (x y : Fin (d + 1) → Bool) (j : ℕ) (hj : j < d) :
    xor (if h : 0 < j then parityRERecoverMask d x y ⟨j - 1, by omega⟩ else false)
        (parityRERecoverMask d x y ⟨j, hj⟩) =
      xor (x ⟨j, by omega⟩) (y ⟨j, by omega⟩) := by
  unfold parityRERecoverMask
  cases j with
  | zero =>
      simp only [lt_self_iff_false, ↓reduceDIte, List.range_succ, List.range_zero, List.nil_append,
        List.foldl_cons, List.foldl_nil, Nat.zero_lt_succ, Bool.false_xor]
  | succ m =>
      have hpos : 0 < m + 1 := Nat.succ_pos m
      simp only [hpos, ↓reduceDIte, Nat.add_sub_cancel, List.range_succ, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      have hlt : m + 1 < d + 1 := by omega
      simp only [hlt, ↓reduceDIte]
      generalize (List.range (m + 1)).foldl
        (fun acc t => if h : t < d + 1 then xor acc (xor (x ⟨t, h⟩) (y ⟨t, h⟩)) else acc) false = acc
      cases acc <;> cases x ⟨m + 1, hlt⟩ <;> cases y ⟨m + 1, hlt⟩ <;> simp

private theorem parityVec_eq_foldl_xor {n : ℕ} (v : Fin n → Bool) :
    parityVec v = (List.range n).foldl
      (fun acc t => if h : t < n then xor acc (v ⟨t, h⟩) else acc) false := by
  have haux : ∀ k (hk : k ≤ n),
      (List.range k).foldl (fun acc t => if h : t < n then xor acc (v ⟨t, h⟩) else acc) false =
        decide ((Finset.univ.filter (fun i : Fin n => i.1 < k ∧ v i = true)).card % 2 = 1) := by
    intro k
    induction k with
    | zero =>
        intro _
        simp
    | succ k ih =>
        intro hk
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
        have hlt : k < n := by omega
        simp only [hlt, ↓reduceDIte]
        let S := Finset.univ.filter (fun i : Fin n => i.1 < k ∧ v i = true)
        let S' := Finset.univ.filter (fun i : Fin n => i.1 < k + 1 ∧ v i = true)
        change xor (decide (S.card % 2 = 1)) (v ⟨k, hlt⟩) = decide (S'.card % 2 = 1)
        cases hv : v ⟨k, hlt⟩ with
        | false =>
            have heq : S' = S := by
              ext i
              simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨h1, h2⟩
                refine ⟨?_, h2⟩
                by_contra hge
                have hki : i.1 = k := by omega
                have hik : i = ⟨k, hlt⟩ := Fin.ext hki
                rw [hik, hv] at h2; exact Bool.noConfusion h2
              · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
            rw [heq]; simp
        | true =>
            have hnot : (⟨k, hlt⟩ : Fin n) ∉ S := by simp [S]
            have hins : S' = insert ⟨k, hlt⟩ S := by
              ext i
              simp only [S', S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨h1, h2⟩
                by_cases hik : i = ⟨k, hlt⟩
                · exact Or.inl hik
                · exact Or.inr ⟨by have : i.1 ≠ k := fun h => hik (Fin.ext h); omega, h2⟩
              · rintro (rfl | ⟨h1, h2⟩)
                · exact ⟨Nat.lt_succ_self k, hv⟩
                · exact ⟨by omega, h2⟩
            rw [hins, Finset.card_insert_of_notMem hnot]
            cases hmod : S.card % 2 with
            | zero => simp [Nat.add_mod, hmod]
            | succ r =>
                have hr : r = 0 := by omega
                subst hr
                simp [Nat.add_mod, hmod]
  rw [haux n le_rfl]
  unfold parityVec
  have hfilt : Finset.univ.filter (fun i : Fin n => i.1 < n ∧ v i = true) =
      Finset.univ.filter (fun i : Fin n => v i = true) := by
    ext i; simp
  rw [hfilt]

/-- **Correctness & Perfect Privacy of `parityRE` (`parityRE_correct_and_private`):**
For every `x : Fin (d + 1) → Bool`:
1. `parityRE d x r` preserves exact parity (`parityVec (parityRE d x r) = parityVec x`);
2. `r ↦ parityRE d x r` is injective and hits every `y` with `parityVec y = parityVec x`, so its
   pushforward count matches `parityRESim d (parityVec x, ·)` identically! -/
theorem parityRE_correct_and_private (d : ℕ) (x : Fin (d + 1) → Bool) :
    (∀ r : Fin d → Bool, parityVec (parityRE d x r) = parityVec x) ∧
    (∀ y : Fin (d + 1) → Bool,
      (Finset.univ.filter (fun r : Fin d → Bool => parityRE d x r = y)).card =
        (Finset.univ.filter (fun r' : Fin d → Bool => parityRESim d (parityVec x, r') = y)).card) := by
  have hprefix : ∀ (r : Fin d → Bool) (k : ℕ) (hk : k ≤ d),
      (List.range k).foldl
        (fun acc t => if h : t < d + 1 then xor acc (xor (x ⟨t, h⟩) (parityRE d x r ⟨t, h⟩))
          else acc) false =
      if h : 0 < k then r ⟨k - 1, by omega⟩ else false := by
    intro r k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
        have hlt : k < d + 1 := by omega
        have hkd : k < d := by omega
        simp only [hlt, ↓reduceDIte, Nat.succ_pos, Nat.add_sub_cancel, parityRE, hkd]
        cases k with
        | zero =>
            simp only [lt_self_iff_false, ↓reduceDIte]
            cases x ⟨0, hlt⟩ <;> cases r ⟨0, hkd⟩ <;> rfl
        | succ m =>
            have hm : 0 < m + 1 := Nat.succ_pos m
            simp only [hm, ↓reduceDIte, Nat.add_sub_cancel]
            cases r ⟨m, by omega⟩ <;> cases x ⟨m + 1, hlt⟩ <;> cases r ⟨m + 1, hkd⟩ <;> rfl
  have hxor_total : ∀ (u v : Fin (d + 1) → Bool),
      (List.range (d + 1)).foldl
        (fun acc t => if h : t < d + 1 then xor acc (xor (u ⟨t, h⟩) (v ⟨t, h⟩)) else acc) false =
      xor (parityVec u) (parityVec v) := by
    intro u v
    rw [parityVec_eq_foldl_xor u, parityVec_eq_foldl_xor v]
    suffices ∀ k (a b : Bool),
        (List.range k).foldl
          (fun acc t => if h : t < d + 1 then xor acc (xor (u ⟨t, h⟩) (v ⟨t, h⟩)) else acc)
          (xor a b) =
        xor ((List.range k).foldl (fun acc t => if h : t < d + 1 then xor acc (u ⟨t, h⟩) else acc) a)
            ((List.range k).foldl (fun acc t => if h : t < d + 1 then xor acc (v ⟨t, h⟩) else acc) b) by
      simpa using this (d + 1) false false
    intro k
    induction k with
    | zero => intro a b; simp
    | succ k ih =>
        intro a b
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        by_cases h : k < d + 1
        · simp only [h, ↓reduceDIte]
          generalize (List.range k).foldl _ a = A
          generalize (List.range k).foldl _ b = B
          cases A <;> cases B <;> cases u ⟨k, h⟩ <;> cases v ⟨k, h⟩ <;> rfl
        · simp [h]
  have hcorr : ∀ r : Fin d → Bool, parityVec (parityRE d x r) = parityVec x := by
    intro r
    have h0 : xor (parityVec x) (parityVec (parityRE d x r)) = false := by
      rw [← hxor_total, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        hprefix r d le_rfl]
      have hlt : d < d + 1 := Nat.lt_succ_self d
      have hnd : ¬ (d < d) := Nat.lt_irrefl d
      simp only [hlt, ↓reduceDIte, parityRE, hnd]
      cases d with
      | zero =>
          simp only [lt_self_iff_false, ↓reduceDIte]
          cases x ⟨0, hlt⟩ <;> rfl
      | succ m =>
          simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
          cases r ⟨m, by omega⟩ <;> cases x ⟨m + 1, hlt⟩ <;> rfl
    cases h1 : parityVec x <;> cases h2 : parityVec (parityRE d x r) <;> simp_all
  refine ⟨hcorr, ?_⟩
  intro y
  by_cases hpy : parityVec y = parityVec x
  · have hleft : (Finset.univ.filter (fun r : Fin d → Bool => parityRE d x r = y)).card = 1 := by
      have huniq : Finset.univ.filter (fun r : Fin d → Bool => parityRE d x r = y) =
          {parityRERecoverMask d x y} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro heq
          subst heq
          funext j
          unfold parityRERecoverMask
          have hp := hprefix r (j.1 + 1) (by omega)
          simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel] at hp
          exact hp.symm
        · intro hr
          subst hr
          funext idx
          by_cases hid : idx.1 < d
          · have hidx_eq : idx = ⟨idx.1, idx.2⟩ := rfl
            rw [hidx_eq]
            simp only [parityRE, hid, ↓reduceDIte]
            have hst := parityRERecoverMask_step d x y idx.1 hid
            have hxor_canc : ∀ a b : Bool, xor a (xor a b) = b := by
              intro a b; cases a <;> cases b <;> rfl
            rw [hst, hxor_canc]
          · have hidx_lt : idx.1 < d + 1 := idx.2
            have hidx_val : idx.1 = d := by omega
            have hidx_last : idx = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hidx_val
            rw [hidx_last]
            have hnd : ¬ (d < d) := Nat.lt_irrefl d
            simp only [parityRE, hnd, ↓reduceDIte, Bool.xor_false]
            have htot := hxor_total x y
            rw [hpy, Bool.xor_self] at htot
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at htot
            simp only [Nat.lt_succ_self, ↓reduceDIte] at htot
            cases d with
            | zero =>
                simp only [lt_self_iff_false, ↓reduceDIte, List.range_zero, List.foldl_nil,
                  Bool.false_xor] at htot ⊢
                rw [Bool.xor_false]
                revert htot
                cases x ⟨0, Nat.lt_succ_self 0⟩ <;> cases y ⟨0, Nat.lt_succ_self 0⟩ <;>
                  intro h <;> first | rfl | exact Bool.noConfusion h
            | succ m =>
                have hm : 0 < m + 1 := Nat.succ_pos m
                simp only [hm, ↓reduceDIte, Nat.add_sub_cancel]
                change xor (x ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)
                  (parityRERecoverMask (m + 1) x y ⟨m, Nat.lt_succ_self m⟩) =
                  y ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
                unfold parityRERecoverMask
                generalize (List.range (m + 1)).foldl
                  (fun acc t => if h : t < m + 1 + 1 then xor acc (xor (x ⟨t, h⟩) (y ⟨t, h⟩)) else acc)
                  false = prev at htot ⊢
                cases prev <;> cases hx0 : x ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ <;>
                  cases hy0 : y ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ <;> simp_all
      rw [huniq, Finset.card_singleton]
    have hright : (Finset.univ.filter (fun r' : Fin d → Bool =>
        parityRESim d (parityVec x, r') = y)).card = 1 := by
      have huniq : Finset.univ.filter (fun r' : Fin d → Bool =>
          parityRESim d (parityVec x, r') = y) = {(parityRESim d).symm y |>.2} := by
        ext r'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro heq
          have hinv := congrArg (parityRESim d).symm heq
          rw [Equiv.symm_apply_apply] at hinv
          exact congrArg Prod.snd hinv
        · intro hr'
          subst hr'
          have hpair : (parityVec x, ((parityRESim d).symm y).2) = (parityRESim d).symm y := by
            apply Prod.ext
            · simp [parityRESim, hpy]
            · rfl
          rw [hpair, Equiv.apply_symm_apply]
      rw [huniq, Finset.card_singleton]
    rw [hleft, hright]
  · have hleft : Finset.univ.filter (fun r : Fin d → Bool => parityRE d x r = y) = ∅ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro heq
      exact hpy (by rw [← heq, hcorr r])
    have hright : Finset.univ.filter (fun r' : Fin d → Bool =>
        parityRESim d (parityVec x, r') = y) = ∅ := by
      ext r'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro heq
      have hinv := congrArg (fun p => ((parityRESim d).symm p).1) heq
      rw [Equiv.symm_apply_apply] at hinv
      exact hpy hinv.symm
    rw [hleft, hright]

/-- **Concrete Non-Black-Box `NC⁰_3` Compiler for Any Parity-Layer PRG
(`aik06_parity_layer_prg_to_nc0`):**
Given ANY parity-layer generator `G(x)_j = parityVec (fun i => x (sel j i))` mapping `k` seed bits
to `k + m` output bits (each output bit being the `PARITY` of `d + 1` selected seed bits), applying
`parityRE d` independently to every output bit produces a **stretch-preserving** (`k + (k + m)*d`
to `(k + m)*(d + 1) = k + (k + m)*d + m`, exact stretch `m`) **perfect randomized encoding** whose
flat evaluation has **locality `≤ 3` (`NC⁰_3`)** and **preserves PRG security identically** via
`aik06_re_preserves_prg_security`. -/
theorem aik06_parity_layer_prg_to_nc0 {k m d : ℕ}
    (sel : Fin (k + m) → Fin (d + 1) → Fin k) :
    let G : (Fin k → Bool) → (Fin (k + m) → Bool) :=
      fun x j => parityVec (fun i : Fin (d + 1) => x (sel j i))
    ∃ RE : StretchPreservingRE k m ((k + m) * d) G,
      HasLocality 3 (fun u : Fin (k + (k + m) * d) → Bool =>
        RE.encode (fun i => u ⟨i.1, by omega⟩, fun j => u ⟨k + j.1, by omega⟩)) ∧
      (∀ D : (Fin (k + m + (k + m) * d) → Bool) → Bool, ∀ ε : ℚ,
        (∀ r' : Fin ((k + m) * d) → Bool, |prgAdvQ G (fun y => D (RE.sim (y, r')))| ≤ ε) →
        |prgAdvQ (fun u : Fin (k + (k + m) * d) → Bool =>
          RE.encode (fun i => u ⟨i.1, by omega⟩, fun j => u ⟨k + j.1, by omega⟩)) D| ≤ ε) := by
  intro G
  let rEquiv : (Fin ((k + m) * d) → Bool) ≃ (Fin (k + m) → (Fin d → Bool)) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
      (Equiv.curry (Fin (k + m)) (Fin d) Bool)
  have hout_eq : k + m + (k + m) * d = (k + m) * (d + 1) := by ring
  let outEquiv : (Fin (k + m) → (Fin (d + 1) → Bool)) ≃ (Fin (k + m + (k + m) * d) → Bool) :=
    ((Equiv.curry (Fin (k + m)) (Fin (d + 1)) Bool).symm.trans
      (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))).trans
      (Equiv.arrowCongr (finCongr hout_eq.symm) (Equiv.refl Bool))
  let enc : (Fin k → Bool) × (Fin ((k + m) * d) → Bool) → (Fin (k + m + (k + m) * d) → Bool) :=
    fun p => outEquiv (fun j => parityRE d (fun i => p.1 (sel j i)) (rEquiv p.2 j))
  let simPair : (Fin (k + m) → Bool) × (Fin ((k + m) * d) → Bool) ≃
      (Fin (k + m) → (Bool × (Fin d → Bool))) :=
    { toFun := fun p j => (p.1 j, rEquiv p.2 j)
      invFun := fun f => (fun j => (f j).1, rEquiv.symm (fun j => (f j).2))
      left_inv := fun ⟨y, r⟩ => Prod.ext rfl (rEquiv.symm_apply_apply r)
      right_inv := fun f => funext fun j => Prod.ext rfl (congrFun (rEquiv.apply_symm_apply _) j) }
  let simFull : (Fin (k + m) → Bool) × (Fin ((k + m) * d) → Bool) ≃
      (Fin (k + m + (k + m) * d) → Bool) :=
    (simPair.trans (Equiv.piCongrRight (fun _ => parityRESim d))).trans outEquiv
  have hpriv : ∀ (x : Fin k → Bool) (z : Fin (k + m + (k + m) * d) → Bool),
      (Finset.univ.filter (fun r : Fin ((k + m) * d) → Bool => enc (x, r) = z)).card =
      (Finset.univ.filter (fun r' : Fin ((k + m) * d) → Bool => simFull (G x, r') = z)).card := by
    intro x z
    let Z : Fin (k + m) → Fin (d + 1) → Bool := outEquiv.symm z
    have hL : (Finset.univ.filter (fun r : Fin ((k + m) * d) → Bool => enc (x, r) = z)).card =
        ∏ j : Fin (k + m),
          (Finset.univ.filter (fun rj : Fin d → Bool =>
            parityRE d (fun i => x (sel j i)) rj = Z j)).card := by
      have h1 : (Finset.univ.filter (fun r : Fin ((k + m) * d) → Bool => enc (x, r) = z)).card =
          (Finset.univ.filter (fun rs : Fin (k + m) → (Fin d → Bool) =>
            ∀ j : Fin (k + m), parityRE d (fun i => x (sel j i)) (rs j) = Z j)).card := by
        refine Finset.card_bij (fun r _ => rEquiv r) ?_ ?_ ?_
        · intro r hr
          have h := (Finset.mem_filter.mp hr).2
          have h' : (fun j => parityRE d (fun i => x (sel j i)) (rEquiv r j)) = Z := by
            simpa [enc, Z] using congrArg outEquiv.symm h
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => congrFun h' j⟩
        · intro r₁ _ r₂ _ heq; exact rEquiv.injective heq
        · intro rs hrs
          refine ⟨rEquiv.symm rs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            rEquiv.apply_symm_apply rs⟩
          have hall := (Finset.mem_filter.mp hrs).2
          simp only [enc, rEquiv.apply_symm_apply]
          have heq : (fun j => parityRE d (fun i => x (sel j i)) (rs j)) = Z := funext hall
          rw [heq]; exact outEquiv.apply_symm_apply z
      rw [h1]
      have hpi : Finset.univ.filter (fun rs : Fin (k + m) → (Fin d → Bool) =>
            ∀ j : Fin (k + m), parityRE d (fun i => x (sel j i)) (rs j) = Z j) =
          Fintype.piFinset (fun j : Fin (k + m) =>
            Finset.univ.filter (fun rj : Fin d → Bool =>
              parityRE d (fun i => x (sel j i)) rj = Z j)) := by
        ext rs; simp [Fintype.mem_piFinset]
      rw [hpi, Fintype.card_piFinset]
    have hR : (Finset.univ.filter (fun r' : Fin ((k + m) * d) → Bool =>
        simFull (G x, r') = z)).card =
        ∏ j : Fin (k + m),
          (Finset.univ.filter (fun rj : Fin d → Bool =>
            parityRESim d (G x j, rj) = Z j)).card := by
      have hsim_app : ∀ (y : Fin (k + m) → Bool) (r : Fin ((k + m) * d) → Bool),
          simFull (y, r) = outEquiv (fun j => parityRESim d (y j, rEquiv r j)) :=
        fun _ _ => rfl
      have h1 : (Finset.univ.filter (fun r' : Fin ((k + m) * d) → Bool =>
          simFull (G x, r') = z)).card =
          (Finset.univ.filter (fun rs : Fin (k + m) → (Fin d → Bool) =>
            ∀ j : Fin (k + m), parityRESim d (G x j, rs j) = Z j)).card := by
        refine Finset.card_bij (fun r' _ => rEquiv r') ?_ ?_ ?_
        · intro r' hr'
          have h := (Finset.mem_filter.mp hr').2
          rw [hsim_app] at h
          have h' : (fun j => parityRESim d (G x j, rEquiv r' j)) = Z := by
            simpa [Z] using congrArg outEquiv.symm h
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => congrFun h' j⟩
        · intro r₁ _ r₂ _ heq; exact rEquiv.injective heq
        · intro rs hrs
          refine ⟨rEquiv.symm rs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            rEquiv.apply_symm_apply rs⟩
          have hall := (Finset.mem_filter.mp hrs).2
          have heq : (fun j => parityRESim d (G x j, rs j)) = Z := funext hall
          rw [hsim_app, rEquiv.apply_symm_apply, heq]
          exact outEquiv.apply_symm_apply z
      rw [h1]
      have hpi : Finset.univ.filter (fun rs : Fin (k + m) → (Fin d → Bool) =>
            ∀ j : Fin (k + m), parityRESim d (G x j, rs j) = Z j) =
          Fintype.piFinset (fun j : Fin (k + m) =>
            Finset.univ.filter (fun rj : Fin d → Bool =>
              parityRESim d (G x j, rj) = Z j)) := by
        ext rs; simp [Fintype.mem_piFinset]
      rw [hpi, Fintype.card_piFinset]
    rw [hL, hR]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact (parityRE_correct_and_private d (fun i => x (sel j i))).2 (Z j)
  let RE : StretchPreservingRE k m ((k + m) * d) G := ⟨enc, simFull, hpriv⟩
  refine ⟨RE, ?_, fun D ε hε => (aik06_re_preserves_prg_security RE D).2 ε hε⟩
  -- Locality ≤ 3 (`NC⁰_3`)
  intro idx
  let pair := finProdFinEquiv.symm (finCongr hout_eq idx)
  let j : Fin (k + m) := pair.1
  let i : Fin (d + 1) := pair.2
  have hi_lt : i.1 < d + 1 := i.2
  let idxX : Fin (k + (k + m) * d) := ⟨(sel j i).1, by have h := (sel j i).2; omega⟩
  let idxL : (0 < i.1) → Fin (k + (k + m) * d) := fun h =>
    let p : Fin ((k + m) * d) := finProdFinEquiv (j, ⟨i.1 - 1, by omega⟩)
    ⟨k + p.1, by have hp : p.1 < (k + m) * d := p.2; omega⟩
  let idxR : (i.1 < d) → Fin (k + (k + m) * d) := fun h =>
    let p : Fin ((k + m) * d) := finProdFinEquiv (j, ⟨i.1, h⟩)
    ⟨k + p.1, by have hp : p.1 < (k + m) * d := p.2; omega⟩
  let S1 : Finset (Fin (k + (k + m) * d)) := if h : 0 < i.1 then {idxL h} else ∅
  let S2 : Finset (Fin (k + (k + m) * d)) := if h : i.1 < d then {idxR h} else ∅
  let S : Finset (Fin (k + (k + m) * d)) := ({idxX} ∪ S1) ∪ S2
  refine ⟨S, ?_, ?_⟩
  · have h1 : S1.card ≤ 1 := by
      dsimp only [S1]; split_ifs <;> simp
    have h2 : S2.card ≤ 1 := by
      dsimp only [S2]; split_ifs <;> simp
    calc S.card
      _ ≤ ({idxX} ∪ S1).card + S2.card := Finset.card_union_le _ _
      _ ≤ ({idxX} : Finset _).card + S1.card + S2.card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 1 + 1 + 1 := by simp only [Finset.card_singleton]; omega
  · intro u₁ u₂ hagree
    have hEval : ∀ u : Fin (k + (k + m) * d) → Bool,
        RE.encode (fun t => u ⟨t.1, by omega⟩, fun t => u ⟨k + t.1, by omega⟩) idx =
        xor (u idxX)
          (xor (if h : 0 < i.1 then u (idxL h) else false)
               (if h : i.1 < d then u (idxR h) else false)) := by
      intro u
      simp only [RE, enc, outEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply,
        Equiv.curry_symm_apply, finCongr_symm]
      change parityRE d (fun i' => u ⟨(sel j i').1, by omega⟩)
        (rEquiv (fun t => u ⟨k + t.1, by omega⟩) j) i = _
      unfold parityRE
      rfl
    dsimp only
    rw [hEval u₁, hEval u₂]
    have hx : u₁ idxX = u₂ idxX := hagree idxX (by simp [S])
    have hl : (if h : 0 < i.1 then u₁ (idxL h) else false) =
        (if h : 0 < i.1 then u₂ (idxL h) else false) := by
      split_ifs with h
      · exact hagree (idxL h) (by simp [S, S1, h])
      · rfl
    have hr : (if h : i.1 < d then u₁ (idxR h) else false) =
        (if h : i.1 < d then u₂ (idxR h) else false) := by
      split_ifs with h
      · exact hagree (idxR h) (by simp [S, S2, h])
      · rfl
    rw [hx, hl, hr]

end PNP.Viola05ShaltielViola10AC0AmpBarrierCore
