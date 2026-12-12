/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.IK10MomentMethodChernoffCore
import PNP.Dinur23HellingerAndMissingElementCore
import PNP.LRT22EntropyAndInfoTheoryCore
import PNP.KLLRX12ZeroCommRelaxedPartCore
import PNP.KLLRX12RejectionCompressionCore

/-!
# Information Complexity Lower Bounds via Zero-Communication Protocols (`KLLRX12` §§1, 3.4, 4.2, 5)

This module is the third of four modules formalizing the zero-black-box core of Iordanis Kerenidis,
Sophie Laplante, Virginie Lerays, Jérémie Roland, and David Xiao, *"Lower Bounds on Information
Complexity via Zero-Communication Protocols and Applications"*, *FOCS 2012*, pp. 500–509
(`https://doi.org/10.1109/FOCS.2012.68`), *SIAM Journal on Computing* **44**(5):1550–1572, 2015
(`https://doi.org/10.1137/130928273`), and `arXiv:1204.1505v2`
(`https://doi.org/10.48550/arXiv.1204.1505`).

## Main Results

1. **`Protocol 4.4` Output Kernel, `Claim 4.6(3–5)`, `[KLLRX12-E1]`, `Theorem 1.1`, & `Corollary 3.5`
   (`Section 1`):**
   - `protocol44_output_kernel` and `claim4_6_protocol44_bounds` (`Claim 4.6(3–5)`).
   - `[KLLRX12-E1]` explicit 3-input Bayesian-tilt counterexample (`Pr[B_D | H] = 1/5 > 1/8` and
     `Pr[R | H] - Pr[R] = 17/30 > 1/2`), Repair (a) unconditioned `Pr[R ∧ H]` achieving exact
     `C = 64` in `Theorem 1.1` / `Corollary 3.5`, and Repair (b) standalone `Lemma 3.4` at
     `δ' = δ / 4` achieving `|Pr[R | H] - Pr[R]| ≤ (31 / 53) δ ≤ δ` via symmetric `R^c`.
2. **Conditional Shannon Entropy Bridge & Parametric Two-Call Relaxed Partition Reduction
   (`Section 2`):**
   - Exact identities between `internalInfoCost` and `FinDist` conditional Shannon entropies
     (`internalInfoCost_eq_condEntropy`), plus parametric two-call submultiplicativity
     `relaxedPart_twoCall_le_mul`.
-/

set_option autoImplicit false

namespace PNP.KLLRX12InfoBoundHierarchyTheorem

open scoped BigOperators Classical
open PNP.IK10MomentMethodChernoffCore (ProbDist unifProbDist)
open PNP.Dinur23HellingerAndMissingElementCore (piProbDist)
open PNP.LRT22EntropyAndInfoTheoryCore (FinDist log2 log_two_pos log_two_ne_zero log2_one log2_two
  log2_mul log2_div log2_pow log2_le_log2 negMulLog2 negMulLog2_nonneg binEntropy binEntropy_le_one
  entropyOf entropy condEntropy condEntropy_nonneg condEntropy_eq_entropy_pair_sub
  entropy_comp_equiv condEntropy_comp_equiv_right entropy_pair_comm condEntropy_le_entropy
  condEntropy_le_of_det)
open PNP.KLLRX12ZeroCommRelaxedPartCore
open PNP.KLLRX12RejectionCompressionCore

/-! ## Section 1: `Claim 4.6(3–5)`, `[KLLRX12-E1]`, `Lemma 3.4`, `Theorem 1.1`, & `Corollary 3.5` -/

section MainTheoremAndRepairs

/-- **`Protocol 4.4` Deterministic & Conditional Output Kernel (`protocol44_output_kernel`):**
Let `H w := ((protocol44Det cfg T k w).eval x y).isSome = true` and `BC := collEvent44 cfg x y`.
1. `H w → goodEvent44 cfg x y w ∨ BC w`;
2. `(H w ∧ ¬ BC w) ↔ (goodEvent44 cfg x y w ∧ ¬ BC w)`;
3. For every `SZ : Finset Z`, conditional on `H ∧ ¬ BC`, `Protocol 4.4`'s output has the exact same
   distribution as `π.out` under a single accepted experiment of `Protocol 4.1`. -/
theorem protocol44_output_kernel {X Y Z : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq Z]
    {π : TwoPartyProtocol X Y Z} {μ : ProbDist (X × Y)} {Δ : ℕ}
    (cfg : SingleExpConfig π μ Δ) (T k : ℕ) (x : X) (y : Y) :
    let D := protocol44Dist cfg T k
    let H := fun w : Protocol44Coin cfg T k => ((protocol44Det cfg T k w).eval x y).isSome = true
    let BC := collEvent44 cfg x y
    let pAB := probOf (singleCoinDist cfg) (fun c => aliceAccept41 cfg x c ∧ bobAccept41 cfg y c)
    (∀ w, H w → goodEvent44 cfg x y w ∨ BC w) ∧
    (∀ w, (H w ∧ ¬ BC w) ↔ (goodEvent44 cfg x y w ∧ ¬ BC w)) ∧
    (∀ SZ : Finset Z,
      probOf D (fun w => H w ∧ ¬ BC w ∧
          ∃ z ∈ SZ, (protocol44Det cfg T k w).eval x y = some z) * pAB =
        probOf D (fun w => H w ∧ ¬ BC w) *
          probOf (singleCoinDist cfg) (fun c =>
            aliceAccept41 cfg x c ∧ bobAccept41 cfg y c ∧ π.out c.1.1 c.1.2 ∈ SZ)) := by
  dsimp only
  set D := protocol44Dist cfg T k
  let H (w : Protocol44Coin cfg T k) : Prop := ((protocol44Det cfg T k w).eval x y).isSome = true
  let BC : Protocol44Coin cfg T k → Prop := collEvent44 cfg x y
  set pAB := probOf (singleCoinDist cfg) (fun c => aliceAccept41 cfg x c ∧ bobAccept41 cfg y c)
  have hH_imp : ∀ w, H w → goodEvent44 cfg x y w ∨ BC w := fun w hw => by
    dsimp only [H, DetZeroCommProtocol.eval, protocol44Det] at hw
    set SA := Finset.univ.filter fun l : Fin T => aliceAccept41 cfg x (w.1 l)
    set SB := Finset.univ.filter fun l : Fin T => bobAccept41 cfg y (w.1 l) ∧ w.2.1 l = w.2.2
    cases hA : finMinOption SA with
    | none => simp [hA] at hw
    | some i =>
        rw [hA] at hw
        have hSA : SA.Nonempty := by
          by_contra hne; simp [finMinOption, hne] at hA
        have hi_eq : SA.min' hSA = i := by
          simpa [finMinOption, hSA] using hA
        have hiA : aliceAccept41 cfg x (w.1 i) :=
          hi_eq ▸ (Finset.mem_filter.mp (Finset.min'_mem SA hSA)).2
        by_cases hhi : w.2.1 i = w.2.2
        · simp only [hhi, ↓reduceIte] at hw
          cases hB : finMinOption SB with
          | none => simp [hB] at hw
          | some j =>
              have hSB : SB.Nonempty := by
                by_contra hne; simp [finMinOption, hne] at hB
              have hj_eq : SB.min' hSB = j := by
                simpa [finMinOption, hSB] using hB
              have hjB := hj_eq ▸ (Finset.mem_filter.mp (Finset.min'_mem SB hSB)).2
              by_cases hij : i = j
              · refine Or.inl ⟨i, fun l hli ha => ?_, hiA, hij ▸ hjB.1, hhi⟩
                rw [← hi_eq] at hli
                exact not_lt.mpr (Finset.min'_le SA l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)) hli
              · exact Or.inr ⟨i, j, hij, Or.inl hiA, Or.inr hjB.1, hhi, hjB.2⟩
        · simp [hhi] at hw
  have hG_eval : ∀ w (i : Fin T),
      (∀ l : Fin T, l < i → ¬ aliceAccept41 cfg x (w.1 l)) →
      aliceAccept41 cfg x (w.1 i) → bobAccept41 cfg y (w.1 i) → w.2.1 i = w.2.2 → ¬ BC w →
      (protocol44Det cfg T k w).eval x y = some (π.out (w.1 i).1.1 (w.1 i).1.2) := by
    intro w i hlt ha hb hhi hnBC
    dsimp only [DetZeroCommProtocol.eval, protocol44Det, finMinOption]
    set SA := Finset.univ.filter fun l : Fin T => aliceAccept41 cfg x (w.1 l)
    set SB := Finset.univ.filter fun l : Fin T => bobAccept41 cfg y (w.1 l) ∧ w.2.1 l = w.2.2
    have hiSA : i ∈ SA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    have hiSB : i ∈ SB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, hhi⟩
    have hSA : SA.Nonempty := ⟨i, hiSA⟩
    have hSB : SB.Nonempty := ⟨i, hiSB⟩
    have hminA : SA.min' hSA = i := le_antisymm (Finset.min'_le SA i hiSA) (not_lt.mp fun h =>
      hlt (SA.min' hSA) h (Finset.mem_filter.mp (Finset.min'_mem SA hSA)).2)
    have hminB : SB.min' hSB = i := by
      by_contra hne
      have hj := (Finset.mem_filter.mp (Finset.min'_mem SB hSB)).2
      exact hnBC ⟨i, SB.min' hSB, Ne.symm hne, Or.inl ha, Or.inr hj.1, hhi, hj.2⟩
    simp [hSA, hSB, hminA, hminB, hhi]
  have hiff : ∀ w, (H w ∧ ¬ BC w) ↔ (goodEvent44 cfg x y w ∧ ¬ BC w) := fun w =>
    ⟨fun ⟨hH, hn⟩ => ⟨(hH_imp w hH).resolve_right hn, hn⟩,
     fun ⟨⟨i, hlt, ha, hb, hhi⟩, hn⟩ => ⟨by simp [H, hG_eval w i hlt ha hb hhi hn], hn⟩⟩
  refine ⟨hH_imp, hiff, fun SZ => ?_⟩
  let Ei (i : Fin T) (w : Protocol44Coin cfg T k) : Prop :=
    (∀ l : Fin T, l < i → ¬ aliceAccept41 cfg x (w.1 l)) ∧
    aliceAccept41 cfg x (w.1 i) ∧ bobAccept41 cfg y (w.1 i) ∧ w.2.1 i = w.2.2 ∧ ¬ BC w
  have hdisj : ∀ w i j, Ei i w → Ei j w → i = j := fun w i j hi hj => by
    rcases lt_trichotomy i j with h1 | h2 | h3
    · exact absurd hi.2.1 (hj.1 i h1)
    · exact h2
    · exact absurd hj.2.1 (hi.1 j h3)
  let Wi (i : Fin T) (hr : (Fin T → Fin (2 ^ k)) × Fin (2 ^ k)) (e : Fin T → SingleCoin cfg) : Prop :=
    (∀ l : Fin T, l < i → ¬ aliceAccept41 cfg x (e l)) ∧ hr.1 i = hr.2 ∧
    (∀ j : Fin T, j ≠ i → ¬ ((aliceAccept41 cfg x (e j) ∨ bobAccept41 cfg y (e j)) ∧ hr.1 j = hr.2))
  have hWi_indep : ∀ i hr (e₁ e₂ : Fin T → SingleCoin cfg),
      (∀ j ≠ i, e₁ j = e₂ j) → (Wi i hr e₁ ↔ Wi i hr e₂) := fun i hr e₁ e₂ heq => by
    dsimp only [Wi]
    refine ⟨fun ⟨h1, h2, h3⟩ => ⟨fun l hl => by rw [← heq l (ne_of_lt hl)]; exact h1 l hl, h2,
        fun j hj => by rw [← heq j hj]; exact h3 j hj⟩,
      fun ⟨h1, h2, h3⟩ => ⟨fun l hl => by rw [heq l (ne_of_lt hl)]; exact h1 l hl, h2,
        fun j hj => by rw [heq j hj]; exact h3 j hj⟩⟩
  have hEi_iff : ∀ i w, Ei i w ↔
      Wi i w.2 w.1 ∧ (aliceAccept41 cfg x (w.1 i) ∧ bobAccept41 cfg y (w.1 i)) := fun i w => by
    dsimp only [Ei, Wi, BC, collEvent44]
    refine ⟨fun ⟨hlt, ha, hb, hhi, hn⟩ => ⟨⟨hlt, hhi, fun j hj ⟨hab, hhj⟩ =>
        hn ⟨i, j, hj.symm, Or.inl ha, hab, hhi, hhj⟩⟩, ha, hb⟩,
      fun ⟨⟨hlt, hhi, hno⟩, ha, hb⟩ => ⟨hlt, ha, hb, hhi, fun ⟨a, b, hab, ha1, hb1, hha, hhb⟩ => ?_⟩⟩
    by_cases hai : a = i
    · exact hno b (fun hbi => hab (hai.trans hbi.symm)) ⟨hb1, hhb⟩
    · exact hno a hai ⟨ha1, hha⟩
  let DT := piProbDist (fun _ : Fin T => SingleCoin cfg) (fun _ => singleCoinDist cfg)
  have hslice : ∀ (i : Fin T) (V : SingleCoin cfg → Prop),
      probOf D (fun w => Wi i w.2 w.1 ∧ V (w.1 i)) =
        (∑ hr : (Fin T → Fin (2 ^ k)) × Fin (2 ^ k),
          (((2 : ℝ) ^ k)⁻¹ ^ T * ((2 : ℝ) ^ k)⁻¹) * probOf DT (Wi i hr)) *
        probOf (singleCoinDist cfg) V := fun i V => by
    have hsplit : ∀ hr : (Fin T → Fin (2 ^ k)) × Fin (2 ^ k),
        (∑ e : Fin T → SingleCoin cfg,
          if Wi i hr e ∧ V (e i) then D.p (e, hr) else 0) =
        (((2 : ℝ) ^ k)⁻¹ ^ T * ((2 : ℝ) ^ k)⁻¹) *
          (probOf DT (Wi i hr) * probOf (singleCoinDist cfg) V) := fun hr => by
      rw [← prob_pi_split_at (singleCoinDist cfg) i (Wi i hr) V (hWi_indep i hr)]
      unfold probOf; dsimp only [D, protocol44Dist, DT, piProbDist]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    conv_lhs => unfold probOf
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hsplit' : ∀ hr : (Fin T → Fin (2 ^ k)) × Fin (2 ^ k),
        (∑ e : Fin T → SingleCoin cfg,
          @ite ℝ ((fun w : Protocol44Coin cfg T k => Wi i w.2 w.1 ∧ V (w.1 i)) (e, hr))
            (Classical.propDecidable _) (D.p (e, hr)) 0) =
        (((2 : ℝ) ^ k)⁻¹ ^ T * ((2 : ℝ) ^ k)⁻¹) *
          (probOf DT (Wi i hr) * probOf (singleCoinDist cfg) V) := fun hr => by
      refine (Finset.sum_congr rfl fun e _ => ?_).trans (hsplit hr)
      dsimp only
      by_cases h : Wi i hr e ∧ V (e i) <;> simp [h]
    rw [show (∑ hr : (Fin T → Fin (2 ^ k)) × Fin (2 ^ k), ∑ e : Fin T → SingleCoin cfg,
        @ite ℝ ((fun w : Protocol44Coin cfg T k => Wi i w.2 w.1 ∧ V (w.1 i)) (e, hr))
          (Classical.propDecidable _) (D.p (e, hr)) 0) =
        ∑ hr : (Fin T → Fin (2 ^ k)) × Fin (2 ^ k),
          (((2 : ℝ) ^ k)⁻¹ ^ T * ((2 : ℝ) ^ k)⁻¹) *
            (probOf DT (Wi i hr) * probOf (singleCoinDist cfg) V) from
      Finset.sum_congr rfl fun hr _ => hsplit' hr]
    simp_rw [← mul_assoc]; rw [← Finset.sum_mul]
  let VSZ (c : SingleCoin cfg) : Prop :=
    aliceAccept41 cfg x c ∧ bobAccept41 cfg y c ∧ π.out c.1.1 c.1.2 ∈ SZ
  let VAB (c : SingleCoin cfg) : Prop := aliceAccept41 cfg x c ∧ bobAccept41 cfg y c
  have hLHS : probOf D (fun w => H w ∧ ¬ BC w ∧
        ∃ z ∈ SZ, (protocol44Det cfg T k w).eval x y = some z) =
      ∑ i : Fin T, probOf D (fun w => Wi i w.2 w.1 ∧ VSZ (w.1 i)) := by
    rw [probOf_congr D (Q := fun w => ∃ i : Fin T, Ei i w ∧ π.out (w.1 i).1.1 (w.1 i).1.2 ∈ SZ)
      fun w => by
        constructor
        · rintro ⟨hH, hn, z, hzSZ, hev⟩
          obtain ⟨i, hlt, ha, hb, hhi⟩ := ((hiff w).mp ⟨hH, hn⟩).1
          rw [hG_eval w i hlt ha hb hhi hn] at hev
          obtain ⟨rfl⟩ := Option.some.inj hev
          exact ⟨i, ⟨hlt, ha, hb, hhi, hn⟩, hzSZ⟩
        · rintro ⟨i, ⟨hlt, ha, hb, hhi, hn⟩, hzSZ⟩
          have hev := hG_eval w i hlt ha hb hhi hn
          exact ⟨by simp [H, hev], hn, _, hzSZ, hev⟩]
    rw [probOf_exists_unique D _ (fun w i j hi hj => hdisj w i j hi.1 hj.1)]
    refine Finset.sum_congr rfl fun i _ => probOf_congr D fun w => ?_
    rw [hEi_iff i w]; dsimp only [VSZ]; tauto
  have hRHS : probOf D (fun w => H w ∧ ¬ BC w) =
      ∑ i : Fin T, probOf D (fun w => Wi i w.2 w.1 ∧ VAB (w.1 i)) := by
    rw [probOf_congr D (Q := fun w => ∃ i : Fin T, Ei i w) fun w => by
      rw [hiff w]; unfold goodEvent44 Ei; exact ⟨fun ⟨⟨i, h1, h2, h3, h4⟩, hn⟩ =>
        ⟨i, h1, h2, h3, h4, hn⟩, fun ⟨i, h1, h2, h3, h4, hn⟩ => ⟨⟨i, h1, h2, h3, h4⟩, hn⟩⟩]
    rw [probOf_exists_unique D _ hdisj]
    exact Finset.sum_congr rfl fun i _ => probOf_congr D fun w => hEi_iff i w
  rw [hLHS, hRHS]; simp_rw [hslice, ← Finset.sum_mul]
  dsimp only [pAB, VAB, VSZ]; ring

/-- Bridge `ZeroCommProtocol.nonAbortProb` of `protocol44` to `probOf`. -/
theorem protocol44_nonAbortProb_eq {X Y Z : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq Z]
    {π : TwoPartyProtocol X Y Z} {μ : ProbDist (X × Y)} {Δ : ℕ}
    (cfg : SingleExpConfig π μ Δ) (T k : ℕ) (x : X) (y : Y) :
    (protocol44 cfg T k).nonAbortProb x y =
      probOf (protocol44Dist cfg T k)
        (fun w => ((protocol44Det cfg T k w).eval x y).isSome = true) := by
  unfold ZeroCommProtocol.nonAbortProb probOf; dsimp only [protocol44]
  exact Finset.sum_congr rfl fun w _ => by
    by_cases h : ((protocol44Det cfg T k w).eval x y).isSome = true <;> simp [h]

/-- Bridge `ZeroCommProtocol.outProb` of `protocol44` to `probOf`. -/
theorem protocol44_outProb_eq {X Y Z : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq Z]
    {π : TwoPartyProtocol X Y Z} {μ : ProbDist (X × Y)} {Δ : ℕ}
    (cfg : SingleExpConfig π μ Δ) (T k : ℕ) (x : X) (y : Y) (z : Z) :
    (protocol44 cfg T k).outProb x y z =
      probOf (protocol44Dist cfg T k) (fun w => (protocol44Det cfg T k w).eval x y = some z) := by
  unfold ZeroCommProtocol.outProb probOf; dsimp only [protocol44]
  exact Finset.sum_congr rfl fun w _ => by
    by_cases h : (protocol44Det cfg T k w).eval x y = some z <;> simp [h]

private theorem zeroComm_nonAbortProb_nonneg {X Y Z : Type} [DecidableEq Z]
    (π' : ZeroCommProtocol X Y Z) (x : X) (y : Y) : 0 ≤ π'.nonAbortProb x y :=
  (π'.nonAbortProb_bounds x y).1

private theorem zeroComm_acceptProb_nonneg {X Y Z : Type} [DecidableEq X] [DecidableEq Y]
    [DecidableEq Z] (π' : ZeroCommProtocol X Y Z) (f : PartialFn X Y Z) (x : X) (y : Y) :
    0 ≤ π'.acceptProb f x y := by
  unfold ZeroCommProtocol.acceptProb
  refine Finset.sum_nonneg fun w _ => ?_
  cases (π'.run w).eval x y with
  | none => exact le_rfl
  | some z => dsimp only; split_ifs <;> [exact π'.coinDist.nonneg w; exact le_rfl]

/-- Opaque-parameter core of `Claim 4.6(3–5)` avoiding `Nat.ceil` / `mkThresholdGrid` unfolding. -/
private theorem claim4_6_given_params {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [DecidableEq Z]
    (π : TwoPartyProtocol X Y Z) (μ : ProbDist (X × Y)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (Δ T k : ℕ) (cfg : SingleExpConfig π μ Δ)
    (hΔ_ge1 : 1 ≤ Δ) (hΔ_real : (4 / δ) * (8 * internalInfoCost π μ / δ + 1) ≤ (Δ : ℝ))
    (hT_ge : (Fintype.card (Transcript π) : ℝ) * (2 : ℝ) ^ Δ * Real.log (8 / δ) ≤ (T : ℝ))
    (hcoll : 4 * (T : ℝ) ^ 2 / (((Fintype.card (Transcript π) : ℝ) * (2 : ℝ) ^ Δ) ^ 2 *
        ((2 : ℝ) ^ k) ^ 2) ≤ (δ / 16) / (2 : ℝ) ^ (k + Δ)) :
    let π' := protocol44 cfg T k
    let η₀ := ((2 : ℝ) ^ (k + Δ))⁻¹
    (∀ x y, π'.nonAbortProb x y ≤ (1 + δ / 16) * η₀) ∧
    (∀ x y, 0 < μ.p (x, y) → (x, y) ∉ badDivSet π μ δ →
      (1 - 11 * δ / 16) * η₀ ≤ π'.nonAbortProb x y ∧
      0 < π'.nonAbortProb x y ∧
      ∀ SZ : Finset Z,
        |probOf (π.transcriptDist x y) (fun u => π.out u.1 u.2 ∈ SZ) -
          probOf (protocol44Dist cfg T k)
            (fun w => ∃ z ∈ SZ, (protocol44Det cfg T k w).eval x y = some z) /
            π'.nonAbortProb x y| ≤ 3 * δ / 4) := by
  dsimp only
  set D := protocol44Dist cfg T k
  set η₀ : ℝ := ((2 : ℝ) ^ (k + Δ))⁻¹
  have hη₀_pos : 0 < η₀ := by dsimp only [η₀]; positivity
  set Ucard : ℝ := (Fintype.card (Transcript π) : ℝ)
  have hUpos : 0 < Ucard := Nat.cast_pos.mpr Fintype.card_pos
  have h2Δpos : (0 : ℝ) < (2 : ℝ) ^ Δ := by positivity
  have h2kpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  set pA1 : ℝ := 1 / (Ucard * (2 : ℝ) ^ Δ)
  have hpA1_pos : 0 < pA1 := by dsimp only [pA1]; positivity
  have hη₀_eq : ((2 : ℝ) ^ Δ)⁻¹ * ((2 : ℝ) ^ k)⁻¹ = η₀ := by
    dsimp only [η₀]; rw [pow_add, mul_inv, mul_comm]
  have hBC_le : ∀ x y, probOf D (collEvent44 cfg x y) ≤ (δ / 16) * η₀ := fun x y =>
    (protocol44_coll_and_good_probs cfg T k x y).1.trans
      (hcoll.trans_eq (by dsimp only [η₀]; rw [div_eq_mul_inv]))
  have hub_all : ∀ x y, (protocol44 cfg T k).nonAbortProb x y ≤ (1 + δ / 16) * η₀ := fun x y => by
    rw [protocol44_nonAbortProb_eq]
    obtain ⟨hH_imp, _, _⟩ := protocol44_output_kernel cfg T k x y
    obtain ⟨_, hG_eq⟩ := protocol44_coll_and_good_probs cfg T k x y
    obtain ⟨_, hpAB_ub, _⟩ := claim4_2_both_accept_and_tv cfg x y
    have hH_le : probOf D (fun w => ((protocol44Det cfg T k w).eval x y).isSome = true) ≤
        probOf D (goodEvent44 cfg x y) + probOf D (collEvent44 cfg x y) :=
      (probOf_mono D hH_imp).trans (probOf_or_le D _ _)
    have hpA1_le1 : pA1 ≤ 1 := by
      dsimp only [pA1]
      have h1 : (1 : ℝ) ≤ Ucard := Nat.one_le_cast.mpr Fintype.card_pos
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ Δ := one_le_pow₀ (by norm_num)
      exact (div_le_one (by positivity)).mpr (by nlinarith)
    have h1m_le1 : 1 - (1 - pA1) ^ T ≤ 1 :=
      sub_le_self 1 (pow_nonneg (by linarith only [hpA1_le1]) T)
    have hrat_ub : probOf (singleCoinDist cfg)
        (fun c => aliceAccept41 cfg x c ∧ bobAccept41 cfg y c) / pA1 ≤ ((2 : ℝ) ^ Δ)⁻¹ := by
      rw [div_le_iff₀ hpA1_pos]
      refine hpAB_ub.trans_eq ?_
      dsimp only [pA1, Ucard]
      rw [show (2 : ℝ) ^ (2 * Δ) = (2 : ℝ) ^ Δ * (2 : ℝ) ^ Δ by rw [two_mul, pow_add]]
      field_simp [hUpos.ne', h2Δpos.ne']
    have hG_le : probOf D (goodEvent44 cfg x y) ≤ η₀ := by
      rw [hG_eq]
      have h1 : (1 - (1 - pA1) ^ T) *
          (probOf (singleCoinDist cfg) (fun c => aliceAccept41 cfg x c ∧ bobAccept41 cfg y c) / pA1) ≤
          1 * ((2 : ℝ) ^ Δ)⁻¹ :=
        mul_le_mul h1m_le1 hrat_ub (div_nonneg (probOf_nonneg _ _) hpA1_pos.le) zero_le_one
      exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by rw [one_mul, hη₀_eq])
    linarith only [hH_le, hG_le, hBC_le x y]
  refine ⟨hub_all, fun x y hμ hnotBD => ?_⟩
  have hle_div : klDiv2 (π.transcriptDist x y) (aliceMargDist π μ x) ≤
      8 * internalInfoCost π μ / δ ∧
      klDiv2 (π.transcriptDist x y) (bobMargDist π μ y) ≤ 8 * internalInfoCost π μ / δ := by
    simp only [badDivSet, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hnotBD
    exact hnotBD
  set τ := π.transcriptDist x y
  set BA := badSet τ (aliceMargDist π μ x) Δ
  set BB := badSet τ (bobMargDist π μ y) Δ
  have hBA_le : (∑ u ∈ BA, τ.p u) ≤ δ / 4 := by
    have h1 := lemma4_3_bad_set_prob_le τ (aliceMargDist π μ x) hΔ_ge1
      (fun u hu => (margDist_pos_of_pos π μ hμ hu).1)
    have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ_ge1
    refine h1.trans ((div_le_iff₀ hΔpos).mpr ?_)
    have hmul := mul_le_mul_of_nonneg_left hΔ_real (by positivity : 0 ≤ δ / 4)
    have hid : (δ / 4) * ((4 / δ) * (8 * internalInfoCost π μ / δ + 1)) =
        8 * internalInfoCost π μ / δ + 1 := by field_simp [hδ0.ne']
    linarith only [hle_div.1, hmul, hid]
  have hBB_le : (∑ u ∈ BB, τ.p u) ≤ δ / 4 := by
    have h1 := lemma4_3_bad_set_prob_le τ (bobMargDist π μ y) hΔ_ge1
      (fun u hu => (margDist_pos_of_pos π μ hμ hu).2)
    have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ_ge1
    refine h1.trans ((div_le_iff₀ hΔpos).mpr ?_)
    have hmul := mul_le_mul_of_nonneg_left hΔ_real (by positivity : 0 ≤ δ / 4)
    have hid : (δ / 4) * ((4 / δ) * (8 * internalInfoCost π μ / δ + 1)) =
        8 * internalInfoCost π μ / δ + 1 := by field_simp [hδ0.ne']
    linarith only [hle_div.2, hmul, hid]
  set γ := ∑ u ∈ BA ∪ BB, τ.p u
  have hγ_le : γ ≤ δ / 2 :=
    (sum_union_le_add BA BB τ.p τ.nonneg).trans (by linarith only [hBA_le, hBB_le])
  obtain ⟨hpAB_lb, _, hTV41⟩ := claim4_2_both_accept_and_tv cfg x y
  set pAB := probOf (singleCoinDist cfg) (fun c => aliceAccept41 cfg x c ∧ bobAccept41 cfg y c)
  have hpAB_pos : 0 < pAB := lt_of_lt_of_le
    (div_pos (by linarith only [hγ_le, hδ1]) (by positivity)) hpAB_lb
  have hpow_le : (1 - pA1) ^ T ≤ δ / 8 := by
    have hpA1_le1 : pA1 ≤ 1 := by
      dsimp only [pA1]
      have h1 : (1 : ℝ) ≤ Ucard := Nat.one_le_cast.mpr Fintype.card_pos
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ Δ := one_le_pow₀ (by norm_num)
      exact (div_le_one (by positivity)).mpr (by nlinarith)
    have hexp1 : 1 - pA1 ≤ Real.exp (-pA1) := by linarith [Real.add_one_le_exp (-pA1)]
    have hexpT : (1 - pA1) ^ T ≤ Real.exp (-(T : ℝ) * pA1) :=
      (pow_le_pow_left₀ (by linarith only [hpA1_le1]) hexp1 T).trans_eq
        (by rw [← Real.exp_nat_mul]; ring_nf)
    have hTp : Real.log (8 / δ) ≤ (T : ℝ) * pA1 := by
      dsimp only [pA1]; rw [mul_one_div, le_div_iff₀ (mul_pos hUpos h2Δpos)]; linarith only [hT_ge]
    refine hexpT.trans ((Real.exp_le_exp.mpr
      (by linarith only [hTp] : -(T : ℝ) * pA1 ≤ -Real.log (8 / δ))).trans_eq ?_)
    rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hδ0.ne']
  have hrat_lb : (1 - γ) * ((2 : ℝ) ^ Δ)⁻¹ ≤ pAB / pA1 := by
    rw [le_div_iff₀ hpA1_pos]
    refine le_trans (le_of_eq ?_) hpAB_lb
    dsimp only [pA1]
    rw [show (2 : ℝ) ^ (2 * Δ) = (2 : ℝ) ^ Δ * (2 : ℝ) ^ Δ by rw [two_mul, pow_add]]
    field_simp [hUpos.ne', h2Δpos.ne']; ring
  obtain ⟨_, hG_eq⟩ := protocol44_coll_and_good_probs cfg T k x y
  have hG_lb : (1 - 5 * δ / 8) * η₀ ≤ probOf D (goodEvent44 cfg x y) := by
    rw [hG_eq]
    have h1 : (1 - δ / 8) * ((1 - δ / 2) * ((2 : ℝ) ^ Δ)⁻¹) ≤
        (1 - (1 - pA1) ^ T) * (pAB / pA1) :=
      mul_le_mul (by linarith only [hpow_le])
        ((mul_le_mul_of_nonneg_right (by linarith only [hγ_le]) (by positivity)).trans hrat_lb)
        (mul_nonneg (by linarith only [hδ1]) (by positivity)) (by linarith only [hpow_le, hδ1])
    have h2 : ((1 - δ / 8) * ((1 - δ / 2) * ((2 : ℝ) ^ Δ)⁻¹)) * ((2 : ℝ) ^ k)⁻¹ ≤
        (1 - (1 - pA1) ^ T) * (pAB / pA1) * ((2 : ℝ) ^ k)⁻¹ :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    refine le_trans ?_ h2
    have hpoly : 1 - 5 * δ / 8 ≤ (1 - δ / 8) * (1 - δ / 2) := by nlinarith only [hδ0]
    refine (mul_le_mul_of_nonneg_right hpoly hη₀_pos.le).trans_eq ?_
    rw [← hη₀_eq]; ring
  let H (w : Protocol44Coin cfg T k) : Prop := ((protocol44Det cfg T k w).eval x y).isSome = true
  let BC : Protocol44Coin cfg T k → Prop := collEvent44 cfg x y
  obtain ⟨_, hiff, hkern⟩ := protocol44_output_kernel cfg T k x y
  have hH_minus_BC : (1 - 11 * δ / 16) * η₀ ≤ probOf D (fun w => H w ∧ ¬ BC w) := by
    rw [probOf_congr D hiff]
    have hsub := probOf_sub_le_and_not D (goodEvent44 cfg x y) BC
    linarith only [hsub, hG_lb, hBC_le x y]
  have hH_lb : (1 - 11 * δ / 16) * η₀ ≤ (protocol44 cfg T k).nonAbortProb x y := by
    rw [protocol44_nonAbortProb_eq]
    exact hH_minus_BC.trans (probOf_mono D fun _ h => h.1)
  have hH_minus_pos : 0 < probOf D (fun w => H w ∧ ¬ BC w) :=
    lt_of_lt_of_le (mul_pos (by linarith only [hδ1]) hη₀_pos) hH_minus_BC
  have hH_pos : 0 < (protocol44 cfg T k).nonAbortProb x y :=
    lt_of_lt_of_le (mul_pos (by linarith only [hδ1]) hη₀_pos) hH_lb
  refine ⟨hH_lb, hH_pos, fun SZ => ?_⟩
  let SU : Finset (Transcript π) := Finset.univ.filter fun u => π.out u.1 u.2 ∈ SZ
  have hτ_SU : (∑ u ∈ SU, τ.p u) = probOf τ (fun u => π.out u.1 u.2 ∈ SZ) := by
    dsimp only [SU, probOf]; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun u _ => by by_cases h : π.out u.1 u.2 ∈ SZ <;> simp [h]
  let zFallback : Z := π.out (Classical.arbitrary _) (Classical.arbitrary _)
  let obsZ (w : Protocol44Coin cfg T k) : Z :=
    ((protocol44Det cfg T k w).eval x y).getD zFallback
  have hobs_on_H : ∀ w, H w → (obsZ w ∈ SZ ↔ ∃ z ∈ SZ, (protocol44Det cfg T k w).eval x y = some z) := by
    intro w hw; dsimp only [H, obsZ] at hw ⊢
    cases hev : (protocol44Det cfg T k w).eval x y with
    | none => simp [hev] at hw
    | some z =>
        simp only [Option.getD_some]
        exact ⟨fun hz => ⟨z, hz, rfl⟩, fun ⟨z', hz', heq⟩ => Option.some.inj heq ▸ hz'⟩
  let τZ : ProbDist Z :=
    { p := fun z => probOf τ (fun u => π.out u.1 u.2 = z)
      nonneg := fun _ => probOf_nonneg _ _
      sum_one := by
        unfold probOf; dsimp only; rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun u _ => ?_).trans τ.sum_one
        rw [Finset.sum_eq_single (π.out u.1 u.2)]
        · simp
        · intro z _ hne; simp [hne.symm]
        · intro hn; exact absurd (Finset.mem_univ _) hn }
  have hτZ_eq : ∀ S' : Finset Z,
      (∑ z ∈ S', τZ.p z) = ∑ u ∈ Finset.univ.filter (fun u => π.out u.1 u.2 ∈ S'), τ.p u := fun S' => by
    dsimp only [τZ, probOf]; rw [Finset.sum_filter, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : π.out u.1 u.2 ∈ S'
    · simp only [h, ↓reduceIte]; rw [Finset.sum_eq_single (π.out u.1 u.2)]
      · simp
      · intro z _ hne; simp [hne.symm]
      · intro hn; exact absurd h hn
    · simp only [h, ↓reduceIte]
      exact Finset.sum_eq_zero fun z hz => by simp [show π.out u.1 u.2 ≠ z from fun heq => h (heq ▸ hz)]
  have hTV_E : ∀ S' : Finset Z,
      |(∑ z ∈ S', τZ.p z) -
        probOf D (fun w => H w ∧ ¬ BC w ∧ obsZ w ∈ S') /
          probOf D (fun w => H w ∧ ¬ BC w)| ≤ γ := fun S' => by
    let SU' : Finset (Transcript π) := Finset.univ.filter fun u => π.out u.1 u.2 ∈ S'
    have hobs' : probOf D (fun w => H w ∧ ¬ BC w ∧ obsZ w ∈ S') =
        probOf D (fun w => H w ∧ ¬ BC w ∧
          ∃ z ∈ S', (protocol44Det cfg T k w).eval x y = some z) :=
      probOf_congr D fun w => by
        refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩, fun ⟨h1, h2, z, hz, hev⟩ => ⟨h1, h2, ?_⟩⟩
        · dsimp only [H, obsZ] at h1 h3; cases hev : (protocol44Det cfg T k w).eval x y
          · simp [hev] at h1
          · rw [hev, Option.getD_some] at h3; exact ⟨_, h3, rfl⟩
        · dsimp only [obsZ]; rw [hev, Option.getD_some]; exact hz
    have hdiv_eq : probOf D (fun w => H w ∧ ¬ BC w ∧ obsZ w ∈ S') /
        probOf D (fun w => H w ∧ ¬ BC w) =
        probOf (singleCoinDist cfg)
          (fun c => aliceAccept41 cfg x c ∧ bobAccept41 cfg y c ∧ c.1 ∈ SU') / pAB := by
      rw [hobs', div_eq_div_iff hH_minus_pos.ne' hpAB_pos.ne']
      refine ((hkern S').trans (congrArg (probOf D (fun w => H w ∧ ¬ BC w) * ·)
        (probOf_congr _ fun c => ?_))).trans (mul_comm _ _)
      dsimp only [SU']; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hτZ_eq S', hdiv_eq]; exact hTV41 hpAB_pos SU'
  have h47 := (claim4_7_cond_tv_bound D H BC obsZ τZ hH_minus_pos hTV_E).2 SZ
  rw [hτZ_eq SZ, hτ_SU] at h47
  have hnum_eq : probOf D (fun w => H w ∧ obsZ w ∈ SZ) =
      probOf D (fun w => ∃ z ∈ SZ, (protocol44Det cfg T k w).eval x y = some z) :=
    probOf_congr D fun w => by
      constructor
      · rintro ⟨h1, h2⟩; exact (hobs_on_H w h1).mp h2
      · rintro ⟨z, hz, hev⟩; have h1 : H w := by simp [H, hev]
        exact ⟨h1, (hobs_on_H w h1).mpr ⟨z, hz, hev⟩⟩
  rw [hnum_eq, ← protocol44_nonAbortProb_eq] at h47
  have hrat_BC : probOf D BC / (protocol44 cfg T k).nonAbortProb x y ≤ δ / 4 := by
    rw [div_le_iff₀ hH_pos]
    have h1 : (5 / 16 : ℝ) * η₀ ≤ (protocol44 cfg T k).nonAbortProb x y :=
      (mul_le_mul_of_nonneg_right (by linarith only [hδ1]) hη₀_pos.le).trans hH_lb
    have h2 : (δ / 16) * η₀ ≤ (δ / 4) * ((5 / 16) * η₀) := by nlinarith only [hδ0, hη₀_pos]
    exact (hBC_le x y).trans (h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity)))
  exact h47.trans (by linarith only [hγ_le, hrat_BC])

/-- **`Claim 4.6(3–5)` Instantiated at Canonical Ceiling-Safe Parameters (`claim4_6_protocol44_bounds`):**
With `I = internalInfoCost π μ`, `Δ = paramDelta I δ`, `T = paramT |U| Δ δ`, `k = paramK Δ δ`,
and `cfg = mkSingleExpConfig π μ Δ` (`0 < δ ≤ 1`), `Protocol 4.4` satisfies:
- `Claim 4.6(4)`: `∀ (x, y), Pr[H] ≤ (1 + δ/16) · 2^{-(k + Δ)}`,
- `Claim 4.6(3)`: `∀ (x, y) ∉ B_D` (`μ(x, y) > 0`), `Pr[H] ≥ (1 - 11δ/16) · 2^{-(k + Δ)}`,
- `Claim 4.6(5)`: `∀ (x, y) ∉ B_D` (`μ(x, y) > 0`), `‖Π_{x,y} - Π'_{x,y|H}‖_TV ≤ 3δ/4`,
- `[KLLRX12-E2]`: `k + Δ ≤ 64 (I / δ² + 1 / δ)`. -/
theorem claim4_6_protocol44_bounds {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [DecidableEq Z]
    (π : TwoPartyProtocol X Y Z) (μ : ProbDist (X × Y)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let I := internalInfoCost π μ
    let Δ := paramDelta I δ
    let T := paramT (Fintype.card (Transcript π)) Δ δ
    let k := paramK Δ δ
    let cfg := mkSingleExpConfig π μ Δ
    let π' := protocol44 cfg T k
    let η₀ := ((2 : ℝ) ^ (k + Δ))⁻¹
    ((k + Δ : ℕ) : ℝ) ≤ 64 * (I / δ ^ 2 + 1 / δ) ∧
    (∀ x y, π'.nonAbortProb x y ≤ (1 + δ / 16) * η₀) ∧
    (∀ x y, 0 < μ.p (x, y) → (x, y) ∉ badDivSet π μ δ →
      (1 - 11 * δ / 16) * η₀ ≤ π'.nonAbortProb x y ∧
      0 < π'.nonAbortProb x y ∧
      ∀ SZ : Finset Z,
        |probOf (π.transcriptDist x y) (fun u => π.out u.1 u.2 ∈ SZ) -
          probOf (protocol44Dist cfg T k)
            (fun w => ∃ z ∈ SZ, (protocol44Det cfg T k w).eval x y = some z) /
            π'.nonAbortProb x y| ≤ 3 * δ / 4) := by
  dsimp only
  have hI : 0 ≤ internalInfoCost π μ := internalInfoCost_nonneg π μ
  have hU : 1 ≤ Fintype.card (Transcript π) := Fintype.card_pos
  obtain ⟨hΔ4, _, hT_ge, hcoll, hsum⟩ := e2_protocol44_param_bounds hI hδ0 hδ1 hU
  have hΔ_real : (4 / δ) * (8 * internalInfoCost π μ / δ + 1) ≤
      (paramDelta (internalInfoCost π μ) δ : ℝ) := Nat.le_ceil _
  obtain ⟨hub, hgood⟩ := claim4_6_given_params π μ hδ0 hδ1
    (paramDelta (internalInfoCost π μ) δ)
    (paramT (Fintype.card (Transcript π)) (paramDelta (internalInfoCost π μ) δ) δ)
    (paramK (paramDelta (internalInfoCost π μ) δ) δ)
    (mkSingleExpConfig π μ (paramDelta (internalInfoCost π μ) δ))
    (by omega) hΔ_real hT_ge hcoll
  exact ⟨hsum, hub, hgood⟩

/-- **`[KLLRX12-E1]` Explicit 3-Input Bayesian-Tilt Counterexample (`Lemma 3.4` Eqs. 8–9):**
At `δ = 1 / 2`, the 3-point input distribution `μ = (1/8, 17/24, 1/6)` (`B_D = {0}` with
`μ(B_D) = 1/8 ≤ δ/4`), non-abort rates `h = (17/16, 1/2, 17/16)` (`(1 - δ) ≤ h(i) ≤ (1 + δ/8)`),
and conditional acceptance probabilities `r = (0, 0, 1)`, `r_H = (1, 1/2, 1)` (`|r_H - r| ≤ δ` off
`B_D`) produce exact conditioned tilt `Pr[B_D | H] = 1/5 > 1/8 = δ/4` and conditioned error
`Pr[R | H] - Pr[R] = 17/30 > 1/2 = δ`, refuting the unscaled `δ' = δ` conditioned derivation. -/
theorem e1_bayesian_tilt_counterexample_exact :
    let δ : ℝ := 1 / 2
    let μ : Fin 3 → ℝ := ![1 / 8, 17 / 24, 1 / 6]
    let h : Fin 3 → ℝ := ![17 / 16, 1 / 2, 17 / 16]
    let r : Fin 3 → ℝ := ![0, 0, 1]
    let rH : Fin 3 → ℝ := ![1, 1 / 2, 1]
    (∑ i : Fin 3, μ i) = 1 ∧
    μ 0 ≤ δ / 4 ∧
    (∀ i : Fin 3, i ≠ 0 → 1 - δ ≤ h i ∧ h i ≤ 1 + δ ∧ |rH i - r i| ≤ δ) ∧
    (μ 0 * h 0) / (∑ i : Fin 3, μ i * h i) = 1 / 5 ∧
    δ / 4 < (μ 0 * h 0) / (∑ i : Fin 3, μ i * h i) ∧
    (∑ i : Fin 3, μ i * h i * rH i) / (∑ i : Fin 3, μ i * h i) - (∑ i : Fin 3, μ i * r i) =
      17 / 30 ∧
    δ < (∑ i : Fin 3, μ i * h i * rH i) / (∑ i : Fin 3, μ i * h i) -
      (∑ i : Fin 3, μ i * r i) := by
  simp only [Fin.sum_univ_three]
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  intro i hi; fin_cases i
  · exact absurd rfl hi
  · norm_num
  · norm_num

/-- **`[KLLRX12-E1]` Repair (a) — Unconditioned Joint Acceptance (`lemma3_4_repair_a_unconditioned`):**
For any protocol `π` with `errDist π f μ ≤ ε` (`0 ≤ ε`) and any `0 < δ ≤ 1`, `Protocol 4.4` yields a
zero-communication protocol `π'` and efficiency cap `η₀ > 0` satisfying:
1. `∀ xy, π'.nonAbortProb xy.1 xy.2 ≤ η₀` and `1 / η₀ ≤ 2^{k + Δ}` (`(k + Δ : ℝ) ≤ 64(I/δ² + 1/δ)`);
2. `(1 - (ε + 3 * δ)) * η₀ ≤ ∑ xy, μ.p xy * π'.acceptProb f xy.1 xy.2` (zero Bayesian-tilt loss!). -/
theorem lemma3_4_repair_a_unconditioned {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (π : TwoPartyProtocol X Y Z) (f : PartialFn X Y Z) (μ : ProbDist (X × Y))
    {ε δ : ℝ} (hε : 0 ≤ ε) (herr : π.errDist f μ ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (π' : ZeroCommProtocol X Y Z) (η₀ : ℝ) (M : ℕ),
      0 < η₀ ∧
      1 / η₀ ≤ (2 : ℝ) ^ M ∧
      (M : ℝ) ≤ 64 * (internalInfoCost π μ / δ ^ 2 + 1 / δ) ∧
      (∀ xy : X × Y, π'.nonAbortProb xy.1 xy.2 ≤ η₀) ∧
      (1 - (ε + 3 * δ)) * η₀ ≤ ∑ xy : X × Y, μ.p xy * π'.acceptProb f xy.1 xy.2 := by
  obtain ⟨hM, hub, hgood⟩ := claim4_6_protocol44_bounds π μ hδ0 hδ1
  set I := internalInfoCost π μ
  set Δ := paramDelta I δ
  set T := paramT (Fintype.card (Transcript π)) Δ δ
  set k := paramK Δ δ
  set cfg := mkSingleExpConfig π μ Δ
  set π' := protocol44 cfg T k
  set ηbase : ℝ := ((2 : ℝ) ^ (k + Δ))⁻¹
  have hηbase_pos : 0 < ηbase := by dsimp only [ηbase]; positivity
  set η₀ : ℝ := (1 + δ / 16) * ηbase
  have hη₀_pos : 0 < η₀ := mul_pos (by positivity) hηbase_pos
  have hinv_le : 1 / η₀ ≤ (2 : ℝ) ^ (k + Δ) := by
    rw [div_le_iff₀ hη₀_pos]
    dsimp only [η₀, ηbase]
    have hcancel : (2 : ℝ) ^ (k + Δ) * ((1 + δ / 16) * ((2 : ℝ) ^ (k + Δ))⁻¹) = 1 + δ / 16 := by
      field_simp
    linarith only [hcancel, hδ0]
  refine ⟨π', η₀, k + Δ, hη₀_pos, hinv_le, hM, fun xy => hub xy.1 xy.2, ?_⟩
  let accπ (xy : X × Y) : ℝ :=
    ∑ u : Transcript π, if f.accepts xy.1 xy.2 (π.out u.1 u.2) then (π.transcriptDist xy.1 xy.2).p u else 0
  have haccπ_le1 : ∀ xy, accπ xy ≤ 1 := fun xy =>
    (Finset.sum_le_sum fun u _ => by
      split_ifs <;> [exact le_rfl; exact (π.transcriptDist xy.1 xy.2).nonneg u]).trans_eq
      (π.transcriptDist xy.1 xy.2).sum_one
  have haccπ_tot : 1 - ε ≤ ∑ xy : X × Y, μ.p xy * accπ xy := by
    have h1 := π.acceptProb_eq_one_sub_errDist f μ
    dsimp only [accπ]; linarith only [h1, herr]
  set BD := badDivSet π μ δ
  have hBD_le : (∑ xy ∈ BD, μ.p xy) ≤ δ / 4 := claim4_6_1_badDiv_prob_le π μ hδ0
  have hgood_pt : ∀ xy ∈ Finset.univ \ BD,
      μ.p xy * ((accπ xy - 23 * δ / 16) * ηbase) ≤ μ.p xy * π'.acceptProb f xy.1 xy.2 := by
    intro xy hxy
    rcases (μ.nonneg xy).eq_or_lt with h0 | hpos
    · simp [← h0]
    · have hnotBD : xy ∉ BD := (Finset.mem_sdiff.mp hxy).2
      obtain ⟨hH_lb, hH_pos, hTV⟩ := hgood xy.1 xy.2 hpos hnotBD
      refine mul_le_mul_of_nonneg_left ?_ hpos.le
      by_cases hmem : xy ∈ f.promise
      · have hSZ := (abs_le.mp (hTV {f.val xy.1 xy.2})).2
        have h1 : probOf (π.transcriptDist xy.1 xy.2)
            (fun u => π.out u.1 u.2 ∈ ({f.val xy.1 xy.2} : Finset Z)) = accπ xy := by
          dsimp only [accπ, probOf, PartialFn.accepts]
          exact Finset.sum_congr rfl fun u _ => by
            by_cases heq : π.out u.1 u.2 = f.val xy.1 xy.2 <;> simp [hmem, heq]
        have h2 : probOf (protocol44Dist cfg T k)
            (fun w => ∃ z ∈ ({f.val xy.1 xy.2} : Finset Z),
              (protocol44Det cfg T k w).eval xy.1 xy.2 = some z) = π'.acceptProb f xy.1 xy.2 := by
          rw [π'.acceptProb_eq]; simp only [hmem, ↓reduceIte]; dsimp only [π']
          rw [protocol44_outProb_eq]
          exact probOf_congr _ fun w => by simp
        rw [h1, h2] at hSZ
        have hmul := (le_div_iff₀ hH_pos).mp (by linarith only [hSZ] :
          accπ xy - 3 * δ / 4 ≤ π'.acceptProb f xy.1 xy.2 / π'.nonAbortProb xy.1 xy.2)
        by_cases hpos_a : 0 ≤ accπ xy - 3 * δ / 4
        · have h3 := (mul_le_mul_of_nonneg_left hH_lb hpos_a).trans hmul
          have h4 : (accπ xy - 23 * δ / 16) * ηbase ≤
              (accπ xy - 3 * δ / 4) * ((1 - 11 * δ / 16) * ηbase) := by
            have hle1 := haccπ_le1 xy
            have hq : accπ xy - 23 * δ / 16 ≤ (accπ xy - 3 * δ / 4) * (1 - 11 * δ / 16) := by
              nlinarith only [hle1, hδ0]
            exact (mul_le_mul_of_nonneg_right hq hηbase_pos.le).trans_eq (by ring)
          exact h4.trans h3
        · have hacc_nn : 0 ≤ π'.acceptProb f xy.1 xy.2 := zeroComm_acceptProb_nonneg π' f xy.1 xy.2
          have hneg : (accπ xy - 23 * δ / 16) * ηbase ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith only [hpos_a, hδ0]) hηbase_pos.le
          exact hneg.trans hacc_nn
      · have heqH : π'.acceptProb f xy.1 xy.2 = π'.nonAbortProb xy.1 xy.2 := by
          rw [π'.acceptProb_eq]; simp [hmem]
        rw [heqH]
        have hle1 := haccπ_le1 xy
        exact (mul_le_mul_of_nonneg_right (by linarith only [hle1, hδ0]) hηbase_pos.le).trans hH_lb
  have hsum_good : (∑ xy ∈ Finset.univ \ BD, μ.p xy * ((accπ xy - 23 * δ / 16) * ηbase)) ≤
      ∑ xy : X × Y, μ.p xy * π'.acceptProb f xy.1 xy.2 :=
    (Finset.sum_le_sum hgood_pt).trans (Finset.sum_le_univ_sum_of_nonneg fun xy =>
      mul_nonneg (μ.nonneg xy) (zeroComm_acceptProb_nonneg π' f xy.1 xy.2))
  have hacc_sdiff : 1 - ε - δ / 4 ≤ ∑ xy ∈ Finset.univ \ BD, μ.p xy * accπ xy := by
    have hs := Finset.sum_sdiff (Finset.subset_univ BD) (f := fun xy => μ.p xy * accπ xy)
    have hBD_acc : (∑ xy ∈ BD, μ.p xy * accπ xy) ≤ δ / 4 :=
      (Finset.sum_le_sum fun xy _ =>
        (mul_le_mul_of_nonneg_left (haccπ_le1 xy) (μ.nonneg xy)).trans_eq (mul_one _)).trans hBD_le
    linarith only [hs, haccπ_tot, hBD_acc]
  have hμ_sdiff : (∑ xy ∈ Finset.univ \ BD, μ.p xy) ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg μ.nonneg).trans_eq μ.sum_one
  have hexpand : (∑ xy ∈ Finset.univ \ BD, μ.p xy * ((accπ xy - 23 * δ / 16) * ηbase)) =
      ((∑ xy ∈ Finset.univ \ BD, μ.p xy * accπ xy) -
        (23 * δ / 16) * (∑ xy ∈ Finset.univ \ BD, μ.p xy)) * ηbase := by
    simp_rw [show ∀ xy, μ.p xy * ((accπ xy - 23 * δ / 16) * ηbase) =
      (μ.p xy * accπ xy - (23 * δ / 16) * μ.p xy) * ηbase by intro xy; ring]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hlow : (1 - ε - 27 * δ / 16) * ηbase ≤
      ∑ xy ∈ Finset.univ \ BD, μ.p xy * ((accπ xy - 23 * δ / 16) * ηbase) := by
    rw [hexpand]
    refine mul_le_mul_of_nonneg_right ?_ hηbase_pos.le
    have h1 : (23 * δ / 16) * (∑ xy ∈ Finset.univ \ BD, μ.p xy) ≤ 23 * δ / 16 :=
      (mul_le_mul_of_nonneg_left hμ_sdiff (by positivity)).trans_eq (mul_one _)
    linarith only [hacc_sdiff, h1]
  have hmargin : (1 - (ε + 3 * δ)) * η₀ ≤ (1 - ε - 27 * δ / 16) * ηbase := by
    dsimp only [η₀]
    have hpoly : (1 - (ε + 3 * δ)) * (1 + δ / 16) ≤ 1 - ε - 27 * δ / 16 := by
      nlinarith only [hε, hδ0]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpoly hηbase_pos.le
  exact hmargin.trans (hlow.trans hsum_good)

/-- **`[KLLRX12-E1]` Repair (b) — Standalone `Lemma 3.4` at `δ' = δ / 4` (`≤ (31 / 53) δ`):**
Running `Protocol 4.4` at `δ' = δ / 4` (`0 < δ ≤ 1`) produces a zero-communication protocol `π'`
such that on the joint distribution `(X, Y) ∼ μ, w ∼ π'.coinDist`:
1. `0 < Pr[H]` and `∀ (x, y), π'.nonAbortProb x y ≤ (1 + δ / 64) · 2^{-M}`
   with `(M : ℝ) ≤ 1024 · (IC_μ(π) / δ² + 1 / δ)`;
2. For EVERY relation `R : X × Y → Z → Prop`, the conditioned Bayesian tilt is bounded on BOTH
   sides (applying the one-sided bound symmetrically to `R` and `R^c`) by
   `|Pr[R(X, Y, π'(X, Y)) | H] - Pr[R(X, Y, π(X, Y))]| ≤ (31 / 53) * δ ≤ δ`. -/
theorem lemma3_4_repair_b_standalone {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [DecidableEq Z]
    (π : TwoPartyProtocol X Y Z) (μ : ProbDist (X × Y)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let δ' := δ / 4
    let I := internalInfoCost π μ
    let Δ' := paramDelta I δ'
    let T' := paramT (Fintype.card (Transcript π)) Δ' δ'
    let k' := paramK Δ' δ'
    let cfg' := mkSingleExpConfig π μ Δ'
    let π' := protocol44 cfg' T' k'
    let PH := ∑ xy : X × Y, μ.p xy * π'.nonAbortProb xy.1 xy.2
    0 < PH ∧
    ((k' + Δ' : ℕ) : ℝ) ≤ 1024 * (I / δ ^ 2 + 1 / δ) ∧
    (∀ x y, π'.nonAbortProb x y ≤ (1 + δ / 64) * ((2 : ℝ) ^ (k' + Δ'))⁻¹) ∧
    (∀ R : X × Y → Z → Prop,
      let PR := ∑ xy : X × Y, μ.p xy *
        probOf (π.transcriptDist xy.1 xy.2) (fun u => R xy (π.out u.1 u.2))
      let PRH := ∑ xy : X × Y, μ.p xy *
        probOf (protocol44Dist cfg' T' k')
          (fun w => ∃ z, (protocol44Det cfg' T' k' w).eval xy.1 xy.2 = some z ∧ R xy z)
      |PRH / PH - PR| ≤ (31 / 53) * δ ∧ |PRH / PH - PR| ≤ δ) := by
  dsimp only
  set δ' : ℝ := δ / 4
  have hδ'0 : 0 < δ' := by dsimp only [δ']; positivity
  have hδ'4 : δ' ≤ 1 / 4 := by dsimp only [δ']; linarith only [hδ1]
  have hδ'1 : δ' ≤ 1 := by linarith only [hδ'4]
  obtain ⟨hM', hub', hgood'⟩ := claim4_6_protocol44_bounds π μ hδ'0 hδ'1
  set I := internalInfoCost π μ
  set Δ' := paramDelta I δ'
  set T' := paramT (Fintype.card (Transcript π)) Δ' δ'
  set k' := paramK Δ' δ'
  set cfg' := mkSingleExpConfig π μ Δ'
  set π' := protocol44 cfg' T' k'
  set η' : ℝ := ((2 : ℝ) ^ (k' + Δ'))⁻¹
  have hη'_pos : 0 < η' := by dsimp only [η']; positivity
  set BD' := badDivSet π μ δ'
  have hBD'_le : (∑ xy ∈ BD', μ.p xy) ≤ δ' / 4 := claim4_6_1_badDiv_prob_le π μ hδ'0
  set PH : ℝ := ∑ xy : X × Y, μ.p xy * π'.nonAbortProb xy.1 xy.2
  have hμ_good_lb : 1 - δ' / 4 ≤ ∑ xy ∈ Finset.univ \ BD', μ.p xy := by
    have hs := Finset.sum_sdiff (Finset.subset_univ BD') (f := μ.p)
    rw [μ.sum_one] at hs; linarith only [hs, hBD'_le]
  have hPH_lb : (1 - 15 * δ' / 16) * η' ≤ PH := by
    have h1 : ∑ xy ∈ Finset.univ \ BD', μ.p xy * ((1 - 11 * δ' / 16) * η') ≤ PH := by
      refine (Finset.sum_le_sum fun xy hxy => ?_).trans
        (Finset.sum_le_univ_sum_of_nonneg fun xy =>
          mul_nonneg (μ.nonneg xy) (Finset.sum_nonneg fun w _ => by
            split_ifs <;> [exact π'.coinDist.nonneg w; exact le_rfl]))
      rcases (μ.nonneg xy).eq_or_lt with h0 | hpos
      · simp [← h0]
      · exact mul_le_mul_of_nonneg_left (hgood' xy.1 xy.2 hpos (Finset.mem_sdiff.mp hxy).2).1 hpos.le
    rw [← Finset.sum_mul] at h1
    have h2 : (1 - 15 * δ' / 16) * η' ≤
        (∑ xy ∈ Finset.univ \ BD', μ.p xy) * ((1 - 11 * δ' / 16) * η') := by
      have h3 : 1 - 15 * δ' / 16 ≤ (1 - δ' / 4) * (1 - 11 * δ' / 16) := by nlinarith only [hδ'0]
      exact (mul_le_mul_of_nonneg_right h3 hη'_pos.le).trans
        ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_right hμ_good_lb (by nlinarith only [hδ'4, hη'_pos])))
    exact h2.trans h1
  have hPH_49 : (49 / 64 : ℝ) * η' ≤ PH :=
    (mul_le_mul_of_nonneg_right (by linarith only [hδ'4]) hη'_pos.le).trans hPH_lb
  have hPH_pos : 0 < PH := lt_of_lt_of_le (by positivity) hPH_49
  have hM_1024 : ((k' + Δ' : ℕ) : ℝ) ≤ 1024 * (I / δ ^ 2 + 1 / δ) := by
    refine hM'.trans ?_
    have hI : 0 ≤ I := internalInfoCost_nonneg π μ
    have h1 : 64 * (I / δ' ^ 2 + 1 / δ') = 1024 * (I / δ ^ 2) + 256 * (1 / δ) := by
      dsimp only [δ']; field_simp [hδ0.ne']; ring
    have h2 : 0 ≤ 1 / δ := by positivity
    linarith only [h1, h2]
  have hub_64 : ∀ x y, π'.nonAbortProb x y ≤ (1 + δ / 64) * η' := fun x y =>
    (hub' x y).trans_eq (by dsimp only [δ']; ring)
  have honeSided : ∀ R : X × Y → Z → Prop,
      (∑ xy : X × Y, μ.p xy * probOf (protocol44Dist cfg' T' k')
        (fun w => ∃ z, (protocol44Det cfg' T' k' w).eval xy.1 xy.2 = some z ∧ R xy z)) / PH -
      (∑ xy : X × Y, μ.p xy * probOf (π.transcriptDist xy.1 xy.2)
        (fun u => R xy (π.out u.1 u.2))) ≤ (31 / 53) * δ := fun R => by
    let pR (xy : X × Y) := probOf (π.transcriptDist xy.1 xy.2) (fun u => R xy (π.out u.1 u.2))
    let pH (xy : X × Y) := π'.nonAbortProb xy.1 xy.2
    let pRH (xy : X × Y) := probOf (protocol44Dist cfg' T' k')
      (fun w => ∃ z, (protocol44Det cfg' T' k' w).eval xy.1 xy.2 = some z ∧ R xy z)
    set PR := ∑ xy : X × Y, μ.p xy * pR xy
    set PRH := ∑ xy : X × Y, μ.p xy * pRH xy
    have hPR_bounds : 0 ≤ PR ∧ PR ≤ 1 :=
      ⟨Finset.sum_nonneg fun xy _ => mul_nonneg (μ.nonneg xy) (probOf_nonneg _ _),
       (Finset.sum_le_sum fun xy _ => (mul_le_mul_of_nonneg_left (probOf_le_one _ _)
         (μ.nonneg xy)).trans_eq (mul_one _)).trans_eq μ.sum_one⟩
    have hdecomp : PRH - PR * PH =
        (∑ xy : X × Y, μ.p xy * (pRH xy - pH xy * pR xy)) +
        (∑ xy : X × Y, μ.p xy * ((pH xy - η') * (pR xy - PR))) := by
      have hcenter : ∑ xy : X × Y, μ.p xy * (η' * (pR xy - PR)) = 0 := by
        simp_rw [show ∀ xy, μ.p xy * (η' * (pR xy - PR)) =
          η' * (μ.p xy * pR xy) - (η' * PR) * μ.p xy by intro xy; ring]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, μ.sum_one]; ring
      have hpt : (∑ xy : X × Y, μ.p xy * (pRH xy - pH xy * pR xy)) +
          (∑ xy : X × Y, μ.p xy * ((pH xy - η') * (pR xy - PR))) +
          (∑ xy : X × Y, μ.p xy * (η' * (pR xy - PR))) = PRH - PR * PH := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        simp_rw [show ∀ xy, μ.p xy * (pRH xy - pH xy * pR xy) +
          μ.p xy * ((pH xy - η') * (pR xy - PR)) + μ.p xy * (η' * (pR xy - PR)) =
          μ.p xy * pRH xy - PR * (μ.p xy * pH xy) by intro xy; ring]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith only [hcenter, hpt]
    have hterm1 : (∑ xy : X × Y, μ.p xy * (pRH xy - pH xy * pR xy)) ≤
        (3 * δ' / 4) * PH + (δ' / 4) * ((1 + δ' / 16) * η') := by
      rw [← Finset.sum_sdiff (Finset.subset_univ BD')]
      have hg : (∑ xy ∈ Finset.univ \ BD', μ.p xy * (pRH xy - pH xy * pR xy)) ≤
          ∑ xy : X × Y, μ.p xy * ((3 * δ' / 4) * pH xy) := by
        refine (Finset.sum_le_sum fun xy hxy => ?_).trans
          (Finset.sum_le_univ_sum_of_nonneg fun xy => mul_nonneg (μ.nonneg xy)
            (mul_nonneg (by positivity)
              (by dsimp only [pH]; rw [protocol44_nonAbortProb_eq]; exact probOf_nonneg _ _)))
        rcases (μ.nonneg xy).eq_or_lt with h0 | hpos
        · simp [← h0]
        · obtain ⟨_, hH_pos, hTV⟩ := hgood' xy.1 xy.2 hpos (Finset.mem_sdiff.mp hxy).2
          refine mul_le_mul_of_nonneg_left ?_ hpos.le
          let SZ : Finset Z := Finset.univ.filter fun z => R xy z
          have hSZ := (abs_le.mp (hTV SZ)).1
          have h1 : probOf (π.transcriptDist xy.1 xy.2) (fun u => π.out u.1 u.2 ∈ SZ) = pR xy :=
            probOf_congr _ fun u => by simp [SZ]
          have h2 : probOf (protocol44Dist cfg' T' k')
              (fun w => ∃ z ∈ SZ, (protocol44Det cfg' T' k' w).eval xy.1 xy.2 = some z) = pRH xy :=
            probOf_congr _ fun w => by simp [SZ, and_comm]
          rw [h1, h2] at hSZ
          have hm := (div_le_iff₀ hH_pos).mp (by linarith only [hSZ] :
            pRH xy / pH xy ≤ pR xy + 3 * δ' / 4)
          linarith only [hm]
      have hg_eq : (∑ xy : X × Y, μ.p xy * ((3 * δ' / 4) * pH xy)) = (3 * δ' / 4) * PH := by
        simp_rw [show ∀ xy, μ.p xy * ((3 * δ' / 4) * pH xy) = (3 * δ' / 4) * (μ.p xy * pH xy)
          by intro xy; ring]
        rw [← Finset.mul_sum]
      have hb : (∑ xy ∈ BD', μ.p xy * (pRH xy - pH xy * pR xy)) ≤
          (δ' / 4) * ((1 + δ' / 16) * η') := by
        refine (Finset.sum_le_sum (g := fun xy => μ.p xy * ((1 + δ' / 16) * η'))
          fun xy _ => mul_le_mul_of_nonneg_left ?_ (μ.nonneg xy)).trans ?_
        · have hleH : pRH xy ≤ pH xy := by
            dsimp only [pRH, pH]; rw [protocol44_nonAbortProb_eq]
            exact probOf_mono _ fun w ⟨z, hev, _⟩ => by simp [hev]
          have hnn : 0 ≤ pH xy * pR xy := mul_nonneg ((probOf_nonneg _ _).trans hleH) (probOf_nonneg _ _)
          linarith only [hleH, hnn, hub' xy.1 xy.2]
        · rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right hBD'_le (by positivity)
      linarith only [hg, hg_eq, hb]
    have hterm2 : (∑ xy : X × Y, μ.p xy * ((pH xy - η') * (pR xy - PR))) ≤ (15 * δ' / 16) * η' := by
      rw [← Finset.sum_sdiff (Finset.subset_univ BD')]
      have habs_pR : ∀ xy, |pR xy - PR| ≤ 1 := fun xy => abs_le.mpr
        ⟨by linarith only [probOf_nonneg (π.transcriptDist xy.1 xy.2) (fun u => R xy (π.out u.1 u.2)), hPR_bounds.2],
         by linarith only [probOf_le_one (π.transcriptDist xy.1 xy.2) (fun u => R xy (π.out u.1 u.2)), hPR_bounds.1]⟩
      have hg : (∑ xy ∈ Finset.univ \ BD', μ.p xy * ((pH xy - η') * (pR xy - PR))) ≤
          (11 * δ' / 16) * η' := by
        refine (Finset.sum_le_sum (g := fun xy => μ.p xy * ((11 * δ' / 16) * η'))
          fun xy hxy => ?_).trans ?_
        · rcases (μ.nonneg xy).eq_or_lt with h0 | hpos
          · simp [← h0]
          · refine mul_le_mul_of_nonneg_left ?_ hpos.le
            have hlb := (hgood' xy.1 xy.2 hpos (Finset.mem_sdiff.mp hxy).2).1
            have hub := hub' xy.1 xy.2
            have habsH : |pH xy - η'| ≤ (11 * δ' / 16) * η' := abs_le.mpr
              ⟨by linarith only [hlb], by nlinarith only [hub, hδ'0, hη'_pos]⟩
            exact (le_abs_self _).trans ((abs_mul _ _).le.trans
              ((mul_le_mul habsH (habs_pR xy) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)))
        · rw [← Finset.sum_mul]
          exact (mul_le_mul_of_nonneg_right
            ((Finset.sum_le_univ_sum_of_nonneg μ.nonneg).trans_eq μ.sum_one)
            (by positivity)).trans_eq (one_mul _)
      have hb : (∑ xy ∈ BD', μ.p xy * ((pH xy - η') * (pR xy - PR))) ≤ (δ' / 4) * η' := by
        refine (Finset.sum_le_sum (g := fun xy => μ.p xy * η')
          fun xy _ => mul_le_mul_of_nonneg_left ?_ (μ.nonneg xy)).trans
          ((Finset.sum_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hBD'_le hη'_pos.le))
        have hH0 : 0 ≤ pH xy := zeroComm_nonAbortProb_nonneg π' xy.1 xy.2
        have hH1 : pH xy - η' ≤ η' := by
          have hub := hub' xy.1 xy.2
          have h1 : (1 + δ' / 16) * η' ≤ 2 * η' :=
            mul_le_mul_of_nonneg_right (by linarith only [hδ'4]) hη'_pos.le
          linarith only [hub, h1]
        have habsH : |pH xy - η'| ≤ η' := abs_le.mpr ⟨by linarith only [hH0], hH1⟩
        exact (le_abs_self _).trans ((abs_mul _ _).le.trans
          ((mul_le_mul habsH (habs_pR xy) (abs_nonneg _) hη'_pos.le).trans_eq (mul_one _)))
      linarith only [hg, hb]
    have hη_le : η' ≤ (64 / 49 : ℝ) * PH := by linarith only [hPH_49]
    have h1 : (δ' / 4) * ((1 + δ' / 16) * η') + (15 * δ' / 16) * η' ≤ (305 / 256 : ℝ) * (δ' * η') := by
      have hq : (δ' / 4) * (1 + δ' / 16) + 15 * δ' / 16 ≤ (305 / 256 : ℝ) * δ' := by
        nlinarith only [hδ'0, hδ'4]
      exact (by ring_nf : (δ' / 4) * ((1 + δ' / 16) * η') + (15 * δ' / 16) * η' =
        ((δ' / 4) * (1 + δ' / 16) + 15 * δ' / 16) * η').le.trans
        ((mul_le_mul_of_nonneg_right hq hη'_pos.le).trans_eq (by ring))
    have h2 : (305 / 256 : ℝ) * (δ' * η') ≤ (305 / 196 : ℝ) * (δ' * PH) := by
      have hm := mul_le_mul_of_nonneg_left hη_le (by positivity : 0 ≤ (305 / 256 : ℝ) * δ')
      linarith only [hm]
    have hnum : PRH - PR * PH ≤ (31 / 53 : ℝ) * δ * PH := by
      have h3 : (3 * δ' / 4) * PH + (305 / 196 : ℝ) * (δ' * PH) = (113 / 196 : ℝ) * δ * PH := by
        dsimp only [δ']; ring
      have h4 : (113 / 196 : ℝ) * δ * PH ≤ (31 / 53 : ℝ) * δ * PH := by
        nlinarith only [hδ0, hPH_pos]
      linarith only [hdecomp, hterm1, hterm2, h1, h2, h3, h4]
    have hdiv := (div_le_iff₀ hPH_pos).mpr (by linarith only [hnum] :
      PRH ≤ (PR + (31 / 53) * δ) * PH)
    linarith only [hdiv]
  refine ⟨hPH_pos, hM_1024, hub_64, fun R => ?_⟩
  have hup := honeSided R
  let Rc (xy : X × Y) (z : Z) : Prop := ¬ R xy z
  have hdown_Rc := honeSided Rc
  have hPR_c : (∑ xy : X × Y, μ.p xy *
      probOf (π.transcriptDist xy.1 xy.2) (fun u => Rc xy (π.out u.1 u.2))) =
      1 - ∑ xy : X × Y, μ.p xy *
        probOf (π.transcriptDist xy.1 xy.2) (fun u => R xy (π.out u.1 u.2)) := by
    dsimp only [Rc]; simp_rw [probOf_not, mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, μ.sum_one]
  have hPRH_c : (∑ xy : X × Y, μ.p xy *
      probOf (protocol44Dist cfg' T' k')
        (fun w => ∃ z, (protocol44Det cfg' T' k' w).eval xy.1 xy.2 = some z ∧ Rc xy z)) =
      PH - ∑ xy : X × Y, μ.p xy *
        probOf (protocol44Dist cfg' T' k')
          (fun w => ∃ z, (protocol44Det cfg' T' k' w).eval xy.1 xy.2 = some z ∧ R xy z) := by
    have hpt : ∀ xy : X × Y,
        probOf (protocol44Dist cfg' T' k')
          (fun w => ∃ z, (protocol44Det cfg' T' k' w).eval xy.1 xy.2 = some z ∧ Rc xy z) +
        probOf (protocol44Dist cfg' T' k')
          (fun w => ∃ z, (protocol44Det cfg' T' k' w).eval xy.1 xy.2 = some z ∧ R xy z) =
        π'.nonAbortProb xy.1 xy.2 := fun xy => by
      dsimp only [π']; rw [protocol44_nonAbortProb_eq]; unfold probOf; dsimp only [Rc]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hnone : (protocol44Det cfg' T' k' w).eval xy.1 xy.2 = none
      · simp [hnone]
      · obtain ⟨z, hev⟩ := Option.ne_none_iff_exists'.mp hnone
        by_cases hR : R xy z <;> simp [hev, hR]
    have hsum : (∑ xy : X × Y, μ.p xy *
          probOf (protocol44Dist cfg' T' k')
            (fun w => ∃ z, (protocol44Det cfg' T' k' w).eval xy.1 xy.2 = some z ∧ Rc xy z)) +
        (∑ xy : X × Y, μ.p xy *
          probOf (protocol44Dist cfg' T' k')
            (fun w => ∃ z, (protocol44Det cfg' T' k' w).eval xy.1 xy.2 = some z ∧ R xy z)) = PH := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun xy _ => by rw [← mul_add, hpt xy]
    linarith only [hsum]
  rw [hPRH_c, hPR_c, sub_div, div_self hPH_pos.ne'] at hdown_Rc
  have habs : |(∑ xy : X × Y, μ.p xy *
        probOf (protocol44Dist cfg' T' k')
          (fun w => ∃ z, (protocol44Det cfg' T' k' w).eval xy.1 xy.2 = some z ∧ R xy z)) / PH -
      (∑ xy : X × Y, μ.p xy *
        probOf (π.transcriptDist xy.1 xy.2) (fun u => R xy (π.out u.1 u.2)))| ≤ (31 / 53) * δ :=
    abs_le.mpr ⟨by linarith only [hdown_Rc], hup⟩
  exact ⟨habs, habs.trans (by nlinarith only [hδ0])⟩

/-- **`Theorem 1.1` Per-Protocol Bound (`theorem1_1_protocol`, exact universal constant `C = 64`):**
For every two-party interactive protocol `π` computing `f : PartialFn X Y Z` under `μ` with
`errDist π f μ ≤ ε` (`0 ≤ ε`, `0 < δ ≤ 1`, `ε + 3 * δ < 1`):
`(δ² / 64) * (log₂(prt̄_{ε + 3δ}^μ(f)) - log₂ |Z|) - δ ≤ IC_μ(π)`. -/
theorem theorem1_1_protocol {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (π : TwoPartyProtocol X Y Z) (f : PartialFn X Y Z) (μ : ProbDist (X × Y))
    {ε δ : ℝ} (hε : 0 ≤ ε) (herr : π.errDist f μ ≤ ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε3δ : ε + 3 * δ < 1) :
    (δ ^ 2 / 64) * (log2 (relaxedPartDist f μ (ε + 3 * δ)) - log2 (Fintype.card Z : ℝ)) - δ ≤
      internalInfoCost π μ := by
  obtain ⟨π', η₀, M, hη₀_pos, hinv_le, hM_le, hpt, hcorr⟩ :=
    lemma3_4_repair_a_unconditioned π f μ hε herr hδ0 hδ1
  have hdef32 := zeroComm_to_def32_feasible f μ (ε + 3 * δ) η₀ π' hη₀_pos hpt hcorr
  obtain ⟨hprim, hobj⟩ := claimA2_def32_to_primalDist hdef32
  have hZpos : (0 : ℝ) < (Fintype.card Z : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hprt_le : relaxedPartDist f μ (ε + 3 * δ) ≤ (Fintype.card Z : ℝ) * (2 : ℝ) ^ M := by
    have hbdd : BddBelow {v : ℝ | ∃ w, IsPrimalDistFeasible f μ (ε + 3 * δ) w ∧ v = primalObj w} :=
      ⟨0, fun _ ⟨w, hw, hv⟩ => hv ▸ Finset.sum_nonneg fun R _ => Finset.sum_nonneg fun z _ => hw.nonneg R z⟩
    have hcs : relaxedPartDist f μ (ε + 3 * δ) ≤ 1 / (η₀ / (Fintype.card Z : ℝ)) :=
      csInf_le hbdd ⟨_, hprim, hobj.symm⟩
    have hrew : 1 / (η₀ / (Fintype.card Z : ℝ)) = (Fintype.card Z : ℝ) * (1 / η₀) := by
      field_simp [hη₀_pos.ne', hZpos.ne']
    exact hcs.trans (hrew ▸ mul_le_mul_of_nonneg_left hinv_le hZpos.le)
  have hprt_pos : 0 < relaxedPartDist f μ (ε + 3 * δ) := by
    have hne : {v : ℝ | ∃ w, IsPrimalDistFeasible f μ (ε + 3 * δ) w ∧ v = primalObj w}.Nonempty :=
      ⟨_, _, hprim, rfl⟩
    refine lt_of_lt_of_le (by linarith only [hε3δ] : 0 < 1 - (ε + 3 * δ)) (le_csInf hne ?_)
    rintro _ ⟨w, hw, rfl⟩
    refine hw.correct.trans ?_
    have h1 : (∑ xy ∈ f.promise, μ.p xy *
          ∑ R : Rect X Y, if rectMem R xy then w R (f.val xy.1 xy.2) else 0) ≤
        ∑ xy ∈ f.promise, μ.p xy * primalObj w :=
      Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum fun R _ => by split_ifs <;> [exact le_rfl; exact hw.nonneg R _]).trans
          (Finset.sum_le_sum fun R _ =>
            Finset.single_le_sum (fun z _ => hw.nonneg R z) (Finset.mem_univ _)))
        (μ.nonneg xy)
    have h2_pt : ∀ xy : X × Y,
        (∑ z : Z, ∑ R : Rect X Y, if rectMem R xy then w R z else 0) ≤ primalObj w := fun xy => by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun R _ => Finset.sum_le_sum fun z _ => by
        split_ifs <;> [exact le_rfl; exact hw.nonneg R z]
    have h2 : (∑ xy ∈ Finset.univ \ f.promise,
          μ.p xy * ∑ z : Z, ∑ R : Rect X Y, if rectMem R xy then w R z else 0) ≤
        ∑ xy ∈ Finset.univ \ f.promise, μ.p xy * primalObj w :=
      Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left (h2_pt xy) (μ.nonneg xy)
    have h3 : (∑ xy ∈ f.promise, μ.p xy * primalObj w) +
        (∑ xy ∈ Finset.univ \ f.promise, μ.p xy * primalObj w) = primalObj w := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ f.promise), ← Finset.sum_mul,
        μ.sum_one, one_mul]
    linarith only [h1, h2, h3]
  have hlog := log2_le_log2 hprt_pos hprt_le
  rw [log2_mul hZpos.ne' (by positivity), log2_pow, log2_two, mul_one] at hlog
  have hlog_sub : log2 (relaxedPartDist f μ (ε + 3 * δ)) - log2 (Fintype.card Z : ℝ) ≤
      64 * (internalInfoCost π μ / δ ^ 2 + 1 / δ) := (by linarith only [hlog] : _ ≤ (M : ℝ)).trans hM_le
  have hmul := mul_le_mul_of_nonneg_left hlog_sub (by positivity : 0 ≤ δ ^ 2 / 64)
  have hrhs : (δ ^ 2 / 64) * (64 * (internalInfoCost π μ / δ ^ 2 + 1 / δ)) =
      internalInfoCost π μ + δ := by field_simp [hδ0.ne']
  linarith only [hmul, hrhs]

/-- Constructive zero-error `TwoPartyProtocol` sending one-hot encodings of `(x, y)` (`C = |X| + |Y|`). -/
theorem exists_zero_error_protocol {X Y Z : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : PartialFn X Y Z) (μ : ProbDist (X × Y)) :
    ∃ π : TwoPartyProtocol X Y Z, π.errDist f μ = 0 := by
  let nX := Fintype.card X
  let nY := Fintype.card Y
  let eX : X ≃ Fin nX := Fintype.equivFin X
  let eY : Y ≃ Fin nY := Fintype.equivFin Y
  have hnX : 0 < nX := Fintype.card_pos
  have hnY : 0 < nY := Fintype.card_pos
  let π₀ : TwoPartyProtocol X Y Z :=
    { C := nX + nY
      Pub := PUnit
      PrivA := PUnit
      PrivB := PUnit
      pubDist := unifProbDist PUnit
      privADist := unifProbDist PUnit
      privBDist := unifProbDist PUnit
      owner := fun t _ _ => decide (nX ≤ t.val)
      aliceStep := fun t _ _ x _ => decide ((eX x).val = t.val)
      bobStep := fun t _ _ y _ => decide ((eY y).val = t.val - nX)
      out := fun _ τ =>
        let iX : Fin nX :=
          match finMinOption (Finset.univ.filter fun i : Fin nX =>
              τ ⟨i.val, Nat.lt_add_right nY i.isLt⟩ = true) with
          | some i => i
          | none => ⟨0, hnX⟩
        let iY : Fin nY :=
          match finMinOption (Finset.univ.filter fun j : Fin nY =>
              τ ⟨nX + j.val, Nat.add_lt_add_left j.isLt nX⟩ = true) with
          | some j => j
          | none => ⟨0, hnY⟩
        f.val (eX.symm iX) (eY.symm iY) }
  refine ⟨π₀, ?_⟩
  unfold TwoPartyProtocol.errDist probOf
  refine Finset.sum_eq_zero fun xy _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ => ?_)
  dsimp only
  split_ifs with hne
  · rcases ((π₀.transcriptDist xy.1 xy.2).nonneg u).eq_or_lt with h0 | hpos
    · exact h0.symm
    · exfalso
      dsimp only [TwoPartyProtocol.transcriptDist] at hpos
      have hex : ∃ rA rB, π₀.evalBits xy.1 xy.2 u.1 rA rB = u.2 := by
        by_contra hall; push Not at hall
        have h0 : (∑ rA : π₀.PrivA, ∑ rB : π₀.PrivB,
            if π₀.evalBits xy.1 xy.2 u.1 rA rB = u.2 then
              π₀.privADist.p rA * π₀.privBDist.p rB else 0) = 0 :=
          Finset.sum_eq_zero fun rA _ => Finset.sum_eq_zero fun rB _ => by simp [hall rA rB]
        rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
      obtain ⟨rA, rB, hev⟩ := hex
      obtain ⟨hA, hB⟩ := (π₀.evalBits_eq_iff xy.1 xy.2 u.1 rA rB u.2).mp hev
      have hτX : ∀ i : Fin nX, u.2 ⟨i.val, Nat.lt_add_right nY i.isLt⟩ = true ↔ i = eX xy.1 := by
        intro i
        have ht := hA ⟨i.val, Nat.lt_add_right nY i.isLt⟩
          (by dsimp only [π₀]; simp [not_le.mpr i.isLt])
        dsimp only [π₀] at ht; rw [← ht]; simp [Fin.ext_iff, eq_comm]
      have hτY : ∀ j : Fin nY, u.2 ⟨nX + j.val, Nat.add_lt_add_left j.isLt nX⟩ = true ↔ j = eY xy.2 := by
        intro j
        have ht := hB ⟨nX + j.val, Nat.add_lt_add_left j.isLt nX⟩ (by dsimp only [π₀]; simp)
        dsimp only [π₀] at ht; rw [← ht]; simp [Fin.ext_iff, eq_comm]
      have hSX : (Finset.univ.filter fun i : Fin nX =>
          u.2 ⟨i.val, Nat.lt_add_right nY i.isLt⟩ = true) = {eX xy.1} := by ext i; simp [hτX i]
      have hSY : (Finset.univ.filter fun j : Fin nY =>
          u.2 ⟨nX + j.val, Nat.add_lt_add_left j.isLt nX⟩ = true) = {eY xy.2} := by ext j; simp [hτY j]
      exact hne (by dsimp only [π₀, finMinOption]; simp [hSX, hSY])
  · rfl

/-- **Distributional Information Complexity `IC_μ(f, ε)` (`KLLRX12` Definition 2.2):**
`inf_{π : err_f(π; μ) ≤ ε} IC_μ(π)`. -/
noncomputable def infoComplexityDist {X Y Z : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : PartialFn X Y Z) (μ : ProbDist (X × Y)) (ε : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ π : TwoPartyProtocol X Y Z, π.errDist f μ ≤ ε ∧ v = internalInfoCost π μ}

/-- **`Theorem 1.1` (`theorem1_1_infoComplexity`, exact universal constant `C = 64`):**
For every partial function `f : PartialFn X Y Z`, distribution `μ`, `0 ≤ ε`, `0 < δ ≤ 1`, and
`ε + 3 * δ < 1`:
`(δ² / 64) * (log₂(prt̄_{ε + 3δ}^μ(f)) - log₂ |Z|) - δ ≤ IC_μ(f, ε)`. -/
theorem theorem1_1_infoComplexity {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : PartialFn X Y Z) (μ : ProbDist (X × Y))
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε3δ : ε + 3 * δ < 1) :
    (δ ^ 2 / 64) * (log2 (relaxedPartDist f μ (ε + 3 * δ)) - log2 (Fintype.card Z : ℝ)) - δ ≤
      infoComplexityDist f μ ε := by
  obtain ⟨π₀, h0⟩ := exists_zero_error_protocol f μ
  refine le_csInf ⟨internalInfoCost π₀ μ, π₀, h0 ▸ hε, rfl⟩ ?_
  rintro _ ⟨π, herr, rfl⟩
  exact theorem1_1_protocol π f μ hε herr hδ0 hδ1 hε3δ

/-- **`Corollary 3.5` (`corollary3_5_hierarchy`, Unifying `prt̄`, `srec`, `rec` / `Thm 5.4`, & `disc`):**
Combines `Theorem 1.1` (`C = 64`), `Lemma 3.3`, `Theorem 5.4` (`[KLLRX12-E6]`), and discrepancy
into unified lower bounds on `IC_μ(f, ε)` and worst-case `inf_μ`-free `IC_D(f, ε) := sup_μ IC_μ(f, ε)`. -/
theorem corollary3_5_hierarchy {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y]
    (F : X → Y → Bool) (μ : ProbDist (X × Y))
    {ε δ D : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε3δ : ε + 3 * δ < 1)
    (hD_pos : 0 < D)
    (hD : ∀ R : Rect X Y,
      |∑ xy : X × Y, if rectMem R xy then μ.p xy * boolSgn (F xy.1 xy.2) else 0| ≤ D) :
    (δ ^ 2 / 64) * (log2 (relaxedPartDist (totalPartialFn F) μ (ε + 3 * δ)) - 1) - δ ≤
      infoComplexityDist (totalPartialFn F) μ ε ∧
    (1 - 2 * (ε + 3 * δ)) / D ≤ relaxedPartDist (totalPartialFn F) μ (ε + 3 * δ) ∧
    (ε + 3 * δ < 1 / 2 →
      (δ ^ 2 / 64) * (log2 ((1 - 2 * (ε + 3 * δ)) / D) - 1) - δ ≤
        infoComplexityDist (totalPartialFn F) μ ε) := by
  have hcardB : log2 (Fintype.card Bool : ℝ) = 1 := by simp [Fintype.card_bool]
  have hthm := theorem1_1_infoComplexity (totalPartialFn F) μ hε hδ0 hδ1 hε3δ
  rw [hcardB] at hthm
  have hdisc := discrepancy_le_relaxedPartDist F μ (ε := ε + 3 * δ) hD_pos
    (by linarith only [hε, hδ0]) hD
  refine ⟨hthm, hdisc, fun h2 => ?_⟩
  have hpos : 0 < (1 - 2 * (ε + 3 * δ)) / D := div_pos (by linarith only [h2]) hD_pos
  have hlog := log2_le_log2 hpos hdisc
  have hmul := mul_le_mul_of_nonneg_left
    (by linarith only [hlog] : log2 ((1 - 2 * (ε + 3 * δ)) / D) - 1 ≤
      log2 (relaxedPartDist (totalPartialFn F) μ (ε + 3 * δ)) - 1)
    (by positivity : 0 ≤ δ ^ 2 / 64)
  linarith only [hmul, hthm]

end MainTheoremAndRepairs

/-! ## Section 2: `FinDist` Entropy Bridge, `IC_μ(π) ≤ π.C`, Inline `IC` Direct Sum, & `Cor 1.4` -/

section EntropyAndDirectSum

/-- Joint `FinDist` of `((X, Y), U)` induced by `μ` and `π.transcriptDist`. -/
noncomputable def protoJointFinDist {X Y Z : Type} [Fintype X] [Fintype Y]
    (π : TwoPartyProtocol X Y Z) (μ : ProbDist (X × Y)) :
    FinDist ((X × Y) × Transcript π) where
  prob ω := μ.p ω.1 * (π.transcriptDist ω.1.1 ω.1.2).p ω.2
  nonneg ω := mul_nonneg (μ.nonneg ω.1) ((π.transcriptDist ω.1.1 ω.1.2).nonneg ω.2)
  sum_one := by
    rw [Fintype.sum_prod_type]; dsimp only
    simp_rw [← Finset.mul_sum, (π.transcriptDist _ _).sum_one, mul_one]
    exact μ.sum_one

/-- `condEntropy` depends strictly on the joint pushforward `(X, Y)` distribution. -/
theorem condEntropy_eq_of_map_eq {Ω₁ Ω₂ α β : Type} [Fintype Ω₁] [Fintype Ω₂]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (D₁ : FinDist Ω₁) (D₂ : FinDist Ω₂) (X₁ : Ω₁ → α) (Y₁ : Ω₁ → β) (X₂ : Ω₂ → α) (Y₂ : Ω₂ → β)
    (heq : ∀ p : α × β,
      (D₁.map (fun ω => (X₁ ω, Y₁ ω))).prob p = (D₂.map (fun ω => (X₂ ω, Y₂ ω))).prob p) :
    condEntropy D₁ X₁ Y₁ = condEntropy D₂ X₂ Y₂ := by
  have hY : ∀ b : β, (D₁.map Y₁).prob b = (D₂.map Y₂).prob b := fun b => by
    rw [← FinDist.map_pair_snd D₁ X₁ Y₁ b, ← FinDist.map_pair_snd D₂ X₂ Y₂ b]
    exact Finset.sum_congr rfl fun a _ => heq (a, b)
  unfold condEntropy
  exact Finset.sum_congr rfl fun b _ => by
    rw [hY b]; congr 1; exact Finset.sum_congr rfl fun a _ => by rw [heq (a, b)]

/-- **Exact Bridge from `internalInfoCost` to `FinDist` Conditional Shannon Entropies:**
On `D = protoJointFinDist π μ`, `IC_μ(π)` equals both
`(H[Π | Y] - H[Π | X, Y]) + (H[Π | X] - H[Π | X, Y])` and
`(H[X | Y] - H[X | Y, Π]) + (H[Y | X] - H[Y | X, Π])`. -/
theorem internalInfoCost_eq_condEntropy {X Y Z : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y]
    (π : TwoPartyProtocol X Y Z) (μ : ProbDist (X × Y)) :
    let D := protoJointFinDist π μ
    internalInfoCost π μ =
      (condEntropy D Prod.snd (fun ω => ω.1.2) - condEntropy D Prod.snd Prod.fst) +
      (condEntropy D Prod.snd (fun ω => ω.1.1) - condEntropy D Prod.snd Prod.fst) ∧
    internalInfoCost π μ =
      (condEntropy D (fun ω => ω.1.1) (fun ω => ω.1.2) -
        condEntropy D (fun ω => ω.1.1) (fun ω => (ω.1.2, ω.2))) +
      (condEntropy D (fun ω => ω.1.2) (fun ω => ω.1.1) -
        condEntropy D (fun ω => ω.1.2) (fun ω => (ω.1.1, ω.2))) := by
  dsimp only
  set D := protoJointFinDist π μ
  have hmap_UXY : ∀ u (xy : X × Y),
      (D.map (fun ω => (ω.2, ω.1))).prob (u, xy) = μ.p xy * (π.transcriptDist xy.1 xy.2).p u := by
    intro u xy; unfold FinDist.map; dsimp only [D, protoJointFinDist]
    rw [Finset.sum_eq_single (xy, u)]
    · simp
    · intro ω _ hne; split_ifs with h
      · exact absurd (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) hne
      · rfl
    · intro hn; exact absurd (Finset.mem_univ _) hn
  have hmap_XY : ∀ xy : X × Y, (D.map Prod.fst).prob xy = μ.p xy := fun xy => by
    rw [← FinDist.map_pair_snd D Prod.snd Prod.fst xy]
    simp_rw [hmap_UXY, ← Finset.mul_sum, (π.transcriptDist xy.1 xy.2).sum_one, mul_one]
  have hmap_UX : ∀ u (x : X),
      (D.map (fun ω => (ω.2, ω.1.1))).prob (u, x) = margX μ x * (aliceMargDist π μ x).p u := by
    intro u x
    have h1 : (D.map (fun ω => (ω.2, ω.1.1))).prob (u, x) =
        ∑ y : Y, μ.p (x, y) * (π.transcriptDist x y).p u := by
      unfold FinDist.map; dsimp only [D, protoJointFinDist]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x]
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single u]
        · simp
        · intro u' _ hne; simp [hne]
        · intro hn; exact absurd (Finset.mem_univ _) hn
      · intro x' _ hne; exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun u' _ => by simp [hne]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    rw [h1]; dsimp only [aliceMargDist, guardedQA]
    split_ifs with hx
    · have hcancel : margX μ x *
          (π.aliceFactor x u * ((∑ y : Y, μ.p (x, y) * π.bobFactor y u) / margX μ x)) =
          π.aliceFactor x u * ∑ y : Y, μ.p (x, y) * π.bobFactor y u := by
        field_simp [hx.ne']
      rw [hcancel, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [twoParty_transcript_product]; ring
    · have hx0 : margX μ x = 0 := le_antisymm (not_lt.mp hx)
        (Finset.sum_nonneg fun y _ => μ.nonneg (x, y))
      rw [hx0, zero_mul]
      exact Finset.sum_eq_zero fun y _ => by
        have hy0 : μ.p (x, y) = 0 := le_antisymm
          ((Finset.single_le_sum (fun y' _ => μ.nonneg (x, y')) (Finset.mem_univ y)).trans_eq hx0)
          (μ.nonneg (x, y))
        rw [hy0, zero_mul]
  have hmap_X : ∀ x : X, (D.map (fun ω => ω.1.1)).prob x = margX μ x := fun x => by
    rw [← FinDist.map_pair_snd D Prod.snd (fun ω => ω.1.1) x]
    simp_rw [hmap_UX, ← Finset.mul_sum, (aliceMargDist π μ x).sum_one, mul_one]
  have hmap_UY : ∀ u (y : Y),
      (D.map (fun ω => (ω.2, ω.1.2))).prob (u, y) = margY μ y * (bobMargDist π μ y).p u := by
    intro u y
    have h1 : (D.map (fun ω => (ω.2, ω.1.2))).prob (u, y) =
        ∑ x : X, μ.p (x, y) * (π.transcriptDist x y).p u := by
      unfold FinDist.map; dsimp only [D, protoJointFinDist]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single u]
        · simp
        · intro u' _ hne; simp [hne]
        · intro hn; exact absurd (Finset.mem_univ _) hn
      · intro y' _ hne; exact Finset.sum_eq_zero fun u' _ => by simp [hne]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    rw [h1]; dsimp only [bobMargDist, guardedQB]
    split_ifs with hy
    · have hcancel : margY μ y *
          (π.bobFactor y u * ((∑ x : X, μ.p (x, y) * π.aliceFactor x u) / margY μ y)) =
          π.bobFactor y u * ∑ x : X, μ.p (x, y) * π.aliceFactor x u := by
        field_simp [hy.ne']
      rw [hcancel, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [twoParty_transcript_product]; ring
    · have hy0 : margY μ y = 0 := le_antisymm (not_lt.mp hy)
        (Finset.sum_nonneg fun x _ => μ.nonneg (x, y))
      rw [hy0, zero_mul]
      exact Finset.sum_eq_zero fun x _ => by
        have hx0 : μ.p (x, y) = 0 := le_antisymm
          ((Finset.single_le_sum (fun x' _ => μ.nonneg (x', y)) (Finset.mem_univ x)).trans_eq hy0)
          (μ.nonneg (x, y))
        rw [hx0, zero_mul]
  have hmap_Y : ∀ y : Y, (D.map (fun ω => ω.1.2)).prob y = margY μ y := fun y => by
    rw [← FinDist.map_pair_snd D Prod.snd (fun ω => ω.1.2) y]
    simp_rw [hmap_UY, ← Finset.mul_sum, (bobMargDist π μ y).sum_one, mul_one]
  have hH_UXY : condEntropy D Prod.snd Prod.fst =
      ∑ xy : X × Y, μ.p xy * ∑ u : Transcript π, negMulLog2 ((π.transcriptDist xy.1 xy.2).p u) := by
    unfold condEntropy; refine Finset.sum_congr rfl fun xy _ => ?_
    rw [hmap_XY xy]
    rcases (μ.nonneg xy).eq_or_lt with h0 | hpos
    · simp [← h0]
    · congr 1; exact Finset.sum_congr rfl fun u _ => by
        rw [hmap_UXY u xy, mul_div_cancel_left₀ _ hpos.ne']
  have hkl_gen : ∀ {γ : Type} [Fintype γ] [DecidableEq γ]
      (proj : X × Y → γ) (marg : γ → ℝ) (ν : γ → ProbDist (Transcript π))
      (hmarg : ∀ g, (D.map (fun ω => proj ω.1)).prob g = marg g)
      (hpair : ∀ u g, (D.map (fun ω => (ω.2, proj ω.1))).prob (u, g) = marg g * (ν g).p u)
      (hsum_fib : ∀ u g, marg g * (ν g).p u =
        ∑ xy ∈ Finset.univ.filter (fun xy => proj xy = g), μ.p xy * (π.transcriptDist xy.1 xy.2).p u)
      (hpos_ν : ∀ xy u, 0 < μ.p xy → 0 < (π.transcriptDist xy.1 xy.2).p u → 0 < (ν (proj xy)).p u),
      ∑ xy : X × Y, μ.p xy * klDiv2 (π.transcriptDist xy.1 xy.2) (ν (proj xy)) =
        condEntropy D Prod.snd (fun ω => proj ω.1) - condEntropy D Prod.snd Prod.fst := by
    intro γ _ _ proj marg ν hmarg hpair hsum_fib hpos_ν
    have hH_Ug : condEntropy D Prod.snd (fun ω => proj ω.1) =
        ∑ xy : X × Y, μ.p xy * ∑ u : Transcript π,
          if (π.transcriptDist xy.1 xy.2).p u ≤ 0 then 0
          else -(π.transcriptDist xy.1 xy.2).p u * log2 ((ν (proj xy)).p u) := by
      unfold condEntropy
      rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (fun xy _ => Finset.mem_univ (proj xy))]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [hmarg g]
      have hmg_nn : 0 ≤ marg g := hmarg g ▸ (D.map (fun ω => proj ω.1)).nonneg g
      rcases hmg_nn.eq_or_lt with hg0 | hgpos
      · rw [← hg0, zero_mul]; symm; refine Finset.sum_eq_zero fun xy hxy => ?_
        have hμ0 : μ.p xy = 0 := by
          have hs : (∑ xy' ∈ Finset.univ.filter (fun xy' => proj xy' = g), μ.p xy') = 0 := by
            have : (∑ u : Transcript π, marg g * (ν g).p u) =
                ∑ xy' ∈ Finset.univ.filter (fun xy' => proj xy' = g), μ.p xy' := by
              simp_rw [hsum_fib]; rw [Finset.sum_comm]
              simp_rw [← Finset.mul_sum, (π.transcriptDist _ _).sum_one, mul_one]
            rw [← this, ← hg0]; simp
          exact le_antisymm ((Finset.single_le_sum (fun a _ => μ.nonneg a) hxy).trans_eq hs) (μ.nonneg xy)
        simp [hμ0]
      · have hpt : ∀ u : Transcript π, marg g *
            negMulLog2 ((D.map (fun ω => (ω.2, proj ω.1))).prob (u, g) / marg g) =
            ∑ xy ∈ Finset.univ.filter (fun xy => proj xy = g), μ.p xy *
              (if (π.transcriptDist xy.1 xy.2).p u ≤ 0 then 0
               else -(π.transcriptDist xy.1 xy.2).p u * log2 ((ν (proj xy)).p u)) := fun u => by
          rw [hpair u g, mul_div_cancel_left₀ _ hgpos.ne']
          unfold negMulLog2; split_ifs with hnu
          · have hnu0 := le_antisymm hnu ((ν g).nonneg u)
            rw [mul_zero]; symm; refine Finset.sum_eq_zero fun xy hxy => ?_
            have hpg : proj xy = g := (Finset.mem_filter.mp hxy).2
            rcases (μ.nonneg xy).eq_or_lt with h0 | hμpos
            · simp [← h0]
            · split_ifs with hτ
              · simp
              · exact absurd (hpg ▸ hnu0) (hpos_ν xy u hμpos (not_le.mp hτ)).ne'
          · calc marg g * (-(ν g).p u * log2 ((ν g).p u))
                = -(marg g * (ν g).p u) * log2 ((ν g).p u) := by ring
              _ = ∑ xy ∈ Finset.univ.filter (fun xy => proj xy = g),
                    μ.p xy * (-(π.transcriptDist xy.1 xy.2).p u * log2 ((ν g).p u)) := by
                    rw [hsum_fib u g, ← Finset.sum_neg_distrib, Finset.sum_mul]
                    exact Finset.sum_congr rfl fun _ _ => by ring
              _ = _ := Finset.sum_congr rfl fun xy hxy => by
                    rw [(Finset.mem_filter.mp hxy).2]
                    split_ifs with hτ
                    · simp [le_antisymm hτ ((π.transcriptDist xy.1 xy.2).nonneg u)]
                    · rfl
        rw [Finset.mul_sum]; simp_rw [hpt]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    rw [hH_Ug, hH_UXY, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rcases (μ.nonneg xy).eq_or_lt with h0 | hμpos
    · simp [← h0]
    · rw [← mul_sub]; congr 1; unfold klDiv2; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold negMulLog2; split_ifs with hτ
      · ring
      · have hτpos : 0 < (π.transcriptDist xy.1 xy.2).p u := not_le.mp hτ
        rw [log2_div hτpos.ne' (hpos_ν xy u hμpos hτpos).ne']; ring
  have hkl_A := hkl_gen Prod.fst (margX μ) (aliceMargDist π μ) hmap_X hmap_UX
    (fun u x => by
      rw [← hmap_UX u x]; unfold FinDist.map; dsimp only [D, protoJointFinDist]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun xy _ => ?_
      by_cases hx : xy.1 = x
      · rw [Finset.sum_eq_single u]
        · simp [hx]
        · intro u' _ hne; simp [hx, hne]
        · intro hn; exact absurd (Finset.mem_univ _) hn
      · simp [hx])
    (fun xy u hμ hτ => (margDist_pos_of_pos π μ hμ hτ).1)
  have hkl_B := hkl_gen Prod.snd (margY μ) (bobMargDist π μ) hmap_Y hmap_UY
    (fun u y => by
      rw [← hmap_UY u y]; unfold FinDist.map; dsimp only [D, protoJointFinDist]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun xy _ => ?_
      by_cases hy : xy.2 = y
      · rw [Finset.sum_eq_single u]
        · simp [hy]
        · intro u' _ hne; simp [hy, hne]
        · intro hn; exact absurd (Finset.mem_univ _) hn
      · simp [hy])
    (fun xy u hμ hτ => (margDist_pos_of_pos π μ hμ hτ).2)
  have hid1 : internalInfoCost π μ =
      (condEntropy D Prod.snd (fun ω => ω.1.2) - condEntropy D Prod.snd Prod.fst) +
      (condEntropy D Prod.snd (fun ω => ω.1.1) - condEntropy D Prod.snd Prod.fst) := by
    unfold internalInfoCost; simp_rw [mul_add]; rw [Finset.sum_add_distrib, hkl_B, hkl_A]
  refine ⟨hid1, hid1.trans ?_⟩
  simp only [condEntropy_eq_entropy_pair_sub]
  have heXY : entropy D (fun ω => (ω.1.1, ω.1.2)) = entropy D Prod.fst := rfl
  have heYX : entropy D (fun ω => (ω.1.2, ω.1.1)) = entropy D Prod.fst := by
    rw [entropy_pair_comm]
  let e1 : (X × (Y × Transcript π)) ≃ (Transcript π × (X × Y)) :=
    { toFun := fun p => (p.2.2, (p.1, p.2.1))
      invFun := fun q => (q.2.1, (q.2.2, q.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e2 : (Y × (X × Transcript π)) ≃ (Transcript π × (X × Y)) :=
    { toFun := fun p => (p.2.2, (p.2.1, p.1))
      invFun := fun q => (q.2.2, (q.2.1, q.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : entropy D (fun ω => (ω.1.1, (ω.1.2, ω.2))) = entropy D (fun ω => (ω.2, ω.1)) := by
    have hfun : (fun ω : (X × Y) × Transcript π => (ω.2, ω.1)) =
      e1 ∘ (fun ω => (ω.1.1, (ω.1.2, ω.2))) := rfl
    rw [hfun, entropy_comp_equiv]
  have h2 : entropy D (fun ω => (ω.1.2, (ω.1.1, ω.2))) = entropy D (fun ω => (ω.2, ω.1)) := by
    have hfun : (fun ω : (X × Y) × Transcript π => (ω.2, ω.1)) =
      e2 ∘ (fun ω => (ω.1.2, (ω.1.1, ω.2))) := rfl
    rw [hfun, entropy_comp_equiv]
  have h3 : entropy D (fun ω => (ω.1.2, ω.2)) = entropy D (fun ω => (ω.2, ω.1.2)) :=
    entropy_pair_comm D _ _
  have h4 : entropy D (fun ω => (ω.1.1, ω.2)) = entropy D (fun ω => (ω.2, ω.1.1)) :=
    entropy_pair_comm D _ _
  linarith only [heXY, heYX, h1, h2, h3, h4]

/-- **Parametric Two-Call Relaxed Partition Submultiplicativity (`relaxedPart_twoCall_le_mul`):**
If `f : PartialFn X Y Z` reduces on its promise to combining `f₁` on `(a₁ x, b₁ y)` and `f₂` on
`(a₂ x, b₂ y)` via `comb : Z₁ → Z₂ → Z`, then for all `0 ≤ ε₁ ≤ 1` and `0 ≤ ε₂ ≤ 1`:
`prt̄_{ε₁ + ε₂}(f) ≤ prt̄_{ε₁}(f₁) · prt̄_{ε₂}(f₂)`. -/
theorem relaxedPart_twoCall_le_mul {X Y Z X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype X₁] [Fintype Y₁] [Fintype Z₁]
    [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    [Nonempty Z] [Nonempty Z₁] [Nonempty Z₂]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    [DecidableEq X₁] [DecidableEq Y₁] [DecidableEq Z₁]
    [DecidableEq X₂] [DecidableEq Y₂] [DecidableEq Z₂]
    (f : PartialFn X Y Z) (f₁ : PartialFn X₁ Y₁ Z₁) (f₂ : PartialFn X₂ Y₂ Z₂)
    (a₁ : X → X₁) (b₁ : Y → Y₁) (a₂ : X → X₂) (b₂ : Y → Y₂) (comb : Z₁ → Z₂ → Z)
    (hred : ∀ xy ∈ f.promise,
      (a₁ xy.1, b₁ xy.2) ∈ f₁.promise ∧ (a₂ xy.1, b₂ xy.2) ∈ f₂.promise ∧
      comb (f₁.val (a₁ xy.1) (b₁ xy.2)) (f₂.val (a₂ xy.1) (b₂ xy.2)) = f.val xy.1 xy.2)
    {ε₁ ε₂ : ℝ} (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    relaxedPart f (ε₁ + ε₂) ≤ relaxedPart f₁ ε₁ * relaxedPart f₂ ε₂ := by
  let S₁ := {v : ℝ | ∃ w₁, IsPrimalFeasible f₁ ε₁ w₁ ∧ v = primalObj w₁}
  let S₂ := {v : ℝ | ∃ w₂, IsPrimalFeasible f₂ ε₂ w₂ ∧ v = primalObj w₂}
  let S := {v : ℝ | ∃ w, IsPrimalFeasible f (ε₁ + ε₂) w ∧ v = primalObj w}
  obtain ⟨w₁₀, hw₁₀⟩ := exists_primalFeasible f₁ hε₁0
  obtain ⟨w₂₀, hw₂₀⟩ := exists_primalFeasible f₂ hε₂0
  have hne₁ : S₁.Nonempty := ⟨primalObj w₁₀, w₁₀, hw₁₀, rfl⟩
  have hne₂ : S₂.Nonempty := ⟨primalObj w₂₀, w₂₀, hw₂₀, rfl⟩
  have hbdd : BddBelow S := ⟨0, fun _ ⟨w, hw, hv⟩ =>
    hv ▸ Finset.sum_nonneg fun R _ => Finset.sum_nonneg fun z _ => hw.nonneg R z⟩
  have hpair_le : ∀ {w₁ w₂}, IsPrimalFeasible f₁ ε₁ w₁ → IsPrimalFeasible f₂ ε₂ w₂ →
      relaxedPart f (ε₁ + ε₂) ≤ primalObj w₁ * primalObj w₂ := by
    intro w₁ w₂ hw₁ hw₂
    let pullRect (R₁ : Rect X₁ Y₁) (R₂ : Rect X₂ Y₂) : Rect X Y :=
      (Finset.univ.filter (fun x => a₁ x ∈ R₁.1 ∧ a₂ x ∈ R₂.1),
       Finset.univ.filter (fun y => b₁ y ∈ R₁.2 ∧ b₂ y ∈ R₂.2))
    have hpull_mem : ∀ R₁ R₂ (xy : X × Y),
        rectMem (pullRect R₁ R₂) xy ↔ rectMem R₁ (a₁ xy.1, b₁ xy.2) ∧ rectMem R₂ (a₂ xy.1, b₂ xy.2) :=
      fun R₁ R₂ xy => by simp [pullRect, rectMem]; tauto
    let Idx := (Rect X₁ Y₁ × Z₁) × (Rect X₂ Y₂ × Z₂)
    let w (R : Rect X Y) (z : Z) : ℝ :=
      ∑ q : Idx,
        if pullRect q.1.1 q.2.1 = R ∧ comb q.1.2 q.2.2 = z then w₁ q.1.1 q.1.2 * w₂ q.2.1 q.2.2 else 0
    have hw_obj : primalObj w = primalObj w₁ * primalObj w₂ := by
      unfold primalObj; dsimp only [w]
      simp_rw [Finset.sum_comm (t := (Finset.univ : Finset Idx))]
      have h1 : ∀ q : Idx, (∑ R : Rect X Y, ∑ z : Z,
          if pullRect q.1.1 q.2.1 = R ∧ comb q.1.2 q.2.2 = z then
            w₁ q.1.1 q.1.2 * w₂ q.2.1 q.2.2 else 0) = w₁ q.1.1 q.1.2 * w₂ q.2.1 q.2.2 := fun q => by
        rw [Finset.sum_eq_single (pullRect q.1.1 q.2.1)]
        · rw [Finset.sum_eq_single (comb q.1.2 q.2.2)]
          · simp
          · intro z _ hne; simp [hne.symm]
          · intro hn; exact absurd (Finset.mem_univ _) hn
        · intro R _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
        · intro hn; exact absurd (Finset.mem_univ _) hn
      refine (Finset.sum_congr (s₁ := Finset.univ) rfl fun q _ => h1 q).trans ?_
      dsimp only [Idx]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      congr 1 <;> exact Fintype.sum_prod_type _
    have hsum_all : ∀ xy : X × Y,
        (∑ z : Z, ∑ R : Rect X Y, if rectMem R xy then w R z else 0) =
          (∑ z₁ : Z₁, ∑ R₁ : Rect X₁ Y₁, if rectMem R₁ (a₁ xy.1, b₁ xy.2) then w₁ R₁ z₁ else 0) *
          (∑ z₂ : Z₂, ∑ R₂ : Rect X₂ Y₂, if rectMem R₂ (a₂ xy.1, b₂ xy.2) then w₂ R₂ z₂ else 0) := by
      intro xy; dsimp only [w]
      simp_rw [show ∀ (R : Rect X Y) (z : Z),
        (if rectMem R xy then ∑ q : Idx,
          if pullRect q.1.1 q.2.1 = R ∧ comb q.1.2 q.2.2 = z then w₁ q.1.1 q.1.2 * w₂ q.2.1 q.2.2 else 0
         else 0) = ∑ q : Idx,
          if rectMem R xy ∧ pullRect q.1.1 q.2.1 = R ∧ comb q.1.2 q.2.2 = z then
            w₁ q.1.1 q.1.2 * w₂ q.2.1 q.2.2 else 0 by
        intro R z; split_ifs with h
        · exact Finset.sum_congr rfl fun _ _ => by simp [h]
        · symm; exact Finset.sum_eq_zero fun _ _ => by simp [h]]
      simp_rw [Finset.sum_comm (t := (Finset.univ : Finset Idx))]
      have h1 : ∀ q : Idx, (∑ z : Z, ∑ R : Rect X Y,
          if rectMem R xy ∧ pullRect q.1.1 q.2.1 = R ∧ comb q.1.2 q.2.2 = z then
            w₁ q.1.1 q.1.2 * w₂ q.2.1 q.2.2 else 0) =
          (if rectMem q.1.1 (a₁ xy.1, b₁ xy.2) then w₁ q.1.1 q.1.2 else 0) *
          (if rectMem q.2.1 (a₂ xy.1, b₂ xy.2) then w₂ q.2.1 q.2.2 else 0) := fun q => by
        rw [Finset.sum_eq_single (comb q.1.2 q.2.2)]
        · rw [Finset.sum_eq_single (pullRect q.1.1 q.2.1)]
          · simp only [and_true, hpull_mem]
            by_cases hA : rectMem q.1.1 (a₁ xy.1, b₁ xy.2) <;>
              by_cases hB : rectMem q.2.1 (a₂ xy.1, b₂ xy.2) <;> simp [hA, hB]
          · intro R _ hne; simp [hne.symm]
          · intro hn; exact absurd (Finset.mem_univ _) hn
        · intro z _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
        · intro hn; exact absurd (Finset.mem_univ _) hn
      refine (Finset.sum_congr (s₁ := Finset.univ) rfl fun q _ => h1 q).trans ?_
      dsimp only [Idx]; rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      congr 1 <;> exact (Fintype.sum_prod_type _).trans Finset.sum_comm
    have hfeas : IsPrimalFeasible f (ε₁ + ε₂) w :=
      { nonneg := fun R z => Finset.sum_nonneg fun q _ => by
          split_ifs <;> [exact mul_nonneg (hw₁.nonneg _ _) (hw₂.nonneg _ _); exact le_rfl]
        pointwise_le := fun xy => by
          rw [hsum_all xy]
          exact (mul_le_mul (hw₁.pointwise_le _) (hw₂.pointwise_le _)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
              split_ifs <;> [exact hw₂.nonneg _ _; exact le_rfl]) zero_le_one).trans_eq (one_mul 1)
        correct_promise := fun xy hxy => by
          obtain ⟨h1p, h2p, hcomb⟩ := hred xy hxy
          have hsub : (∑ R₁ : Rect X₁ Y₁, if rectMem R₁ (a₁ xy.1, b₁ xy.2) then
                w₁ R₁ (f₁.val (a₁ xy.1) (b₁ xy.2)) else 0) *
              (∑ R₂ : Rect X₂ Y₂, if rectMem R₂ (a₂ xy.1, b₂ xy.2) then
                w₂ R₂ (f₂.val (a₂ xy.1) (b₂ xy.2)) else 0) ≤
              ∑ R : Rect X Y, if rectMem R xy then w R (f.val xy.1 xy.2) else 0 := by
            dsimp only [w]
            simp_rw [show ∀ R : Rect X Y,
              (if rectMem R xy then ∑ q : Idx,
                if pullRect q.1.1 q.2.1 = R ∧ comb q.1.2 q.2.2 = f.val xy.1 xy.2 then
                  w₁ q.1.1 q.1.2 * w₂ q.2.1 q.2.2 else 0 else 0) =
              ∑ q : Idx, if rectMem R xy ∧ pullRect q.1.1 q.2.1 = R ∧ comb q.1.2 q.2.2 = f.val xy.1 xy.2
                then w₁ q.1.1 q.1.2 * w₂ q.2.1 q.2.2 else 0 by
              intro R; split_ifs with h
              · exact Finset.sum_congr rfl fun _ _ => by simp [h]
              · symm; exact Finset.sum_eq_zero fun _ _ => by simp [h]]
            rw [Finset.sum_comm]
            have hpt_ge : ∀ q : Idx,
                (if q.1.2 = f₁.val (a₁ xy.1) (b₁ xy.2) ∧ q.2.2 = f₂.val (a₂ xy.1) (b₂ xy.2) ∧
                  rectMem q.1.1 (a₁ xy.1, b₁ xy.2) ∧ rectMem q.2.1 (a₂ xy.1, b₂ xy.2) then
                  w₁ q.1.1 q.1.2 * w₂ q.2.1 q.2.2 else 0) ≤
                ∑ R : Rect X Y,
                  if rectMem R xy ∧ pullRect q.1.1 q.2.1 = R ∧ comb q.1.2 q.2.2 = f.val xy.1 xy.2
                  then w₁ q.1.1 q.1.2 * w₂ q.2.1 q.2.2 else 0 := fun q => by
              rw [Finset.sum_eq_single (pullRect q.1.1 q.2.1)]
              · simp only [true_and, hpull_mem]
                split_ifs with hL hR
                · exact le_rfl
                · exfalso; apply hR; exact ⟨⟨hL.2.2.1, hL.2.2.2⟩, by rw [← hcomb, hL.1, hL.2.1]⟩
                · exact mul_nonneg (hw₁.nonneg _ _) (hw₂.nonneg _ _)
                · exact le_rfl
              · intro R _ hne; simp [hne.symm]
              · intro hn; exact absurd (Finset.mem_univ _) hn
            refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun q _ => hpt_ge q)
            symm
            dsimp only [Idx]; rw [Fintype.sum_prod_type]
            have hprod_p : ∀ p₁ : Rect X₁ Y₁ × Z₁,
                (∑ p₂ : Rect X₂ Y₂ × Z₂,
                  if p₁.2 = f₁.val (a₁ xy.1) (b₁ xy.2) ∧ p₂.2 = f₂.val (a₂ xy.1) (b₂ xy.2) ∧
                    rectMem p₁.1 (a₁ xy.1, b₁ xy.2) ∧ rectMem p₂.1 (a₂ xy.1, b₂ xy.2) then
                    w₁ p₁.1 p₁.2 * w₂ p₂.1 p₂.2 else 0) =
                ∑ R₂ : Rect X₂ Y₂, ∑ z₂ : Z₂,
                  if p₁.2 = f₁.val (a₁ xy.1) (b₁ xy.2) ∧ z₂ = f₂.val (a₂ xy.1) (b₂ xy.2) ∧
                    rectMem p₁.1 (a₁ xy.1, b₁ xy.2) ∧ rectMem R₂ (a₂ xy.1, b₂ xy.2) then
                    w₁ p₁.1 p₁.2 * w₂ R₂ z₂ else 0 := fun _ => Fintype.sum_prod_type _
            refine (Finset.sum_congr (s₁ := Finset.univ) rfl fun p₁ _ => hprod_p p₁).trans ?_
            rw [Fintype.sum_prod_type]; dsimp only
            symm
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun R₁ _ => ?_
            rw [Finset.mul_sum]; symm
            rw [Finset.sum_eq_single (f₁.val (a₁ xy.1) (b₁ xy.2))]
            · refine Finset.sum_congr rfl fun R₂ _ => ?_
              rw [Finset.sum_eq_single (f₂.val (a₂ xy.1) (b₂ xy.2))]
              · by_cases hA : rectMem R₁ (a₁ xy.1, b₁ xy.2) <;>
                  by_cases hB : rectMem R₂ (a₂ xy.1, b₂ xy.2) <;> simp [hA, hB]
              · intro z₂ _ hne; simp [hne]
              · intro hn; exact absurd (Finset.mem_univ _) hn
            · intro z₁ _ hne
              exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro hn; exact absurd (Finset.mem_univ _) hn
          have hm := mul_le_mul (hw₁.correct_promise _ h1p) (hw₂.correct_promise _ h2p)
            (by linarith only [hε₂1]) (Finset.sum_nonneg fun _ _ => by
              split_ifs <;> [exact hw₁.nonneg _ _; exact le_rfl])
          exact (by nlinarith only [hε₁0, hε₂0] : 1 - (ε₁ + ε₂) ≤ (1 - ε₁) * (1 - ε₂)).trans
            (hm.trans hsub)
        correct_off := fun xy _ => by
          rw [hsum_all xy]
          have h1 : 1 - ε₁ ≤ ∑ z₁ : Z₁, ∑ R₁ : Rect X₁ Y₁,
              if rectMem R₁ (a₁ xy.1, b₁ xy.2) then w₁ R₁ z₁ else 0 := by
            by_cases hp1 : (a₁ xy.1, b₁ xy.2) ∈ f₁.promise
            · exact (hw₁.correct_promise _ hp1).trans
                (Finset.single_le_sum (f := fun z₁ => ∑ R₁ : Rect X₁ Y₁,
                  if rectMem R₁ (a₁ xy.1, b₁ xy.2) then w₁ R₁ z₁ else 0)
                  (fun z₁ _ => Finset.sum_nonneg fun _ _ => by
                    split_ifs <;> [exact hw₁.nonneg _ _; exact le_rfl])
                  (Finset.mem_univ (f₁.val (a₁ xy.1) (b₁ xy.2))))
            · exact hw₁.correct_off _ hp1
          have h2 : 1 - ε₂ ≤ ∑ z₂ : Z₂, ∑ R₂ : Rect X₂ Y₂,
              if rectMem R₂ (a₂ xy.1, b₂ xy.2) then w₂ R₂ z₂ else 0 := by
            by_cases hp2 : (a₂ xy.1, b₂ xy.2) ∈ f₂.promise
            · exact (hw₂.correct_promise _ hp2).trans
                (Finset.single_le_sum (f := fun z₂ => ∑ R₂ : Rect X₂ Y₂,
                  if rectMem R₂ (a₂ xy.1, b₂ xy.2) then w₂ R₂ z₂ else 0)
                  (fun z₂ _ => Finset.sum_nonneg fun _ _ => by
                    split_ifs <;> [exact hw₂.nonneg _ _; exact le_rfl])
                  (Finset.mem_univ (f₂.val (a₂ xy.1) (b₂ xy.2))))
            · exact hw₂.correct_off _ hp2
          exact (by nlinarith only [hε₁0, hε₂0] : 1 - (ε₁ + ε₂) ≤ (1 - ε₁) * (1 - ε₂)).trans
            (mul_le_mul h1 h2 (by linarith only [hε₂1]) (by linarith only [hε₁1, h1])) }
    exact (csInf_le hbdd ⟨w, hfeas, rfl⟩).trans_eq hw_obj
  have h1 : ∀ {w₁}, IsPrimalFeasible f₁ ε₁ w₁ →
      relaxedPart f (ε₁ + ε₂) ≤ primalObj w₁ * relaxedPart f₂ ε₂ := by
    intro w₁ hw₁
    have hW1 : 0 ≤ primalObj w₁ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hw₁.nonneg _ _
    rcases hW1.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
      exact (hpair_le hw₁ hw₂₀).trans_eq (by rw [← h0, zero_mul])
    · rw [← div_le_iff₀' hpos]
      refine le_csInf hne₂ ?_
      rintro _ ⟨w₂, hw₂, rfl⟩
      exact (div_le_iff₀' hpos).mpr (hpair_le hw₁ hw₂)
  have hR2 : 0 ≤ relaxedPart f₂ ε₂ :=
    le_csInf hne₂ fun _ ⟨w₂, hw₂, hv⟩ =>
      hv ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hw₂.nonneg _ _
  rcases hR2.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact (h1 hw₁₀).trans_eq (by rw [← h0, mul_zero])
  · rw [← div_le_iff₀ hpos]
    refine le_csInf hne₁ ?_
    rintro _ ⟨w₁, hw₁, rfl⟩
    exact (div_le_iff₀ hpos).mpr (h1 hw₁)

end EntropyAndDirectSum

end PNP.KLLRX12InfoBoundHierarchyTheorem


