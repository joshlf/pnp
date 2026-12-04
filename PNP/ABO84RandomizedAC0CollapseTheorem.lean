/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ABO84ProbAC0CircuitCore
import PNP.ABO84DepthAmplificationCore
import PNP.AC0ParityLowerBound
import PNP.HardnessVsRandomnessNW
import PNP.ThresholdAndNaturalProofsFrontier

/-!
# Randomized `AC⁰` Collapse (`RAC⁰ = AC⁰`), Approximate Majority, & Polylog Thresholds

This module proves the flagship theorems of Miklós Ajtai & Michael Ben-Or, *A theorem on
probabilistic constant depth computations*, *16th ACM STOC*, pp. 471–474, 1984
(`doi:10.1145/800057.808715`), together with exact separations and concrete verified witnesses:

1. **Flagship Theorem 1 — `RAC⁰ = AC⁰` (`abo84_rac0_eq_ac0`)**:
   - Proves unconditional collapse `InBPPAC0 L ↔ InAC0 L`, `InRPAC0 L ↔ InAC0 L`,
     `InRAC0Gap γ L ↔ InAC0 L` (for any constant `γ > 0`), `InMultGapRAC0 L ↔ InAC0 L`, and
     `InLogGapRAC0 L ↔ InAC0 L`.
2. **Flagship Theorem 2 — Approximate Majority in `AC⁰` (`abo84_approx_majority_in_ac0`)**:
   - Constructs a concrete depth-2 `coordSampler` circuit sampling a near-uniform input index,
     and applies Stage 2 constant-gap amplification + Stage 3 Adleman derandomization to produce
     a deterministic depth-`≤ 7`, size-`O_γ(n^5)` `AC0Circ n` deciding `(1/2 + γ, 1/2 - γ)`-Promise
     Approximate Majority for every `γ > 0`.
3. **Flagship Theorem 3 — `O(log n)` Thresholds in `AC⁰` (`abo84_polylog_threshold_in_ac0`)**:
   - For every constant `c` and `k ≤ c · log₂(n + 2)`, constructs a depth-2 random sampling circuit
     with `1 - accProb = (1 - 1/q)^{wt(x)}`, amplifies the `1 / O(log n)` gap via Stage 2–3 to a
     deterministic depth-`≤ 7`, polynomial-size `AC0Circ n` computing `Th_k^n`.
4. **Exact Compiler & `ApproxMaj` vs. `MAJ` Separation (`abo84_approx_maj_vs_exact_maj_separation`)**:
   - Compiles `AC0Circ n` linearly into `mod3`-free `AC0ParityLowerBound.AC0Circuit`, reduces
     `PARITY` to `MAJ` in `+2` depth to prove `majWord ∉ AC⁰` (`exact_maj_not_in_ac0`), proves
     impossibility of amplifying an arbitrary `1 / (4n + 2)` gap around `1/2` in `AC⁰`, and
     exhibits concrete witnesses (`AND_4(OR_3)`, depth-2 6-gate `approxMaj8Witness`, and single-layer
     `OR`/`AND` impossibility for `(1/3, 2/3)`).
-/

set_option autoImplicit false

namespace PNP.ABO84RandomizedAC0CollapseTheorem

open scoped BigOperators
open PNP.ABO84ProbAC0CircuitCore
open PNP.ABO84DepthAmplificationCore

/-! ## Section 1: `AC⁰` and `RAC⁰` Language Classes & `abo84_rac0_eq_ac0` -/

section CollapseTheorem

/-- Binary word type `List Bool`. -/
abbrev Word := PNP.AC0ParityLowerBound.Word

/-- Evaluate an `AC0Circ n` on a `Word` via `HardnessVsRandomnessNW.wordToFinVec`. -/
def evalWordCirc {n : Nat} (C : AC0Circ n) (w : Word) : Bool :=
  C.eval (HardnessVsRandomnessNW.wordToFinVec n w)

/-- Deterministic non-uniform `AC⁰` (`InAC0`): constant depth, polynomial gate count. -/
def InAC0 (L : Word → Bool) : Prop :=
  ∃ (d A k : Nat) (C : ∀ n : Nat, AC0Circ n),
    (∀ n, (C n).WellFormed) ∧
    (∀ n, (C n).depth ≤ d) ∧
    (∀ n, (C n).size ≤ A * (n + 2) ^ k) ∧
    (∀ n, ∀ w ∈ ConstructiveKarpLipton.wordsOfLen n, evalWordCirc (C n) w = L w)

/-- Bounded-error probabilistic `AC⁰` (`BPP-AC⁰`): `(1/3, 2/3)` error thresholds. -/
def InBPPAC0 (L : Word → Bool) : Prop :=
  ∃ (d A k : Nat) (r : Nat → Nat) (C : ∀ n : Nat, ProbAC0 n (r n)),
    (∀ n, (C n).WellFormed) ∧
    (∀ n, (C n).depth ≤ d) ∧
    (∀ n, (C n).size ≤ A * (n + 2) ^ k) ∧
    (∀ n, TwoSidedErr (C n) (fun x => L (HardnessVsRandomnessNW.finVecToWord x))
      ((1 : ℚ) / 3) ((2 : ℚ) / 3))

/-- One-sided error probabilistic `AC⁰` (`RP-AC⁰`): `≥ 1 / (B · (n + 2)^e)` on `L`, `0` on `Lᶜ`. -/
def InRPAC0 (L : Word → Bool) : Prop :=
  ∃ (d A k B e : Nat) (r : Nat → Nat) (C : ∀ n : Nat, ProbAC0 n (r n)),
    1 ≤ B ∧
    (∀ n, (C n).WellFormed) ∧
    (∀ n, (C n).depth ≤ d) ∧
    (∀ n, (C n).size ≤ A * (n + 2) ^ k) ∧
    (∀ n, OneSidedErr (C n) (fun x => L (HardnessVsRandomnessNW.finVecToWord x))
      ((1 : ℚ) / ((B * (n + 2) ^ e : Nat) : ℚ)))

/-- Constant-gap randomized `AC⁰` with additive threshold gap `γ ≤ p₁(n) - p₀(n)`. -/
def InRAC0Gap (γ : ℚ) (L : Word → Bool) : Prop :=
  ∃ (d A k : Nat) (r : Nat → Nat) (C : ∀ n : Nat, ProbAC0 n (r n)) (p₀ p₁ : Nat → ℚ),
    (∀ n, (C n).WellFormed) ∧
    (∀ n, (C n).depth ≤ d) ∧
    (∀ n, (C n).size ≤ A * (n + 2) ^ k) ∧
    (∀ n, 0 ≤ p₀ n ∧ p₁ n ≤ 1 ∧ γ ≤ p₁ n - p₀ n) ∧
    (∀ n, TwoSidedErr (C n) (fun x => L (HardnessVsRandomnessNW.finVecToWord x)) (p₀ n) (p₁ n))

/-- Multiplicative inverse-polynomial gap randomized `AC⁰`:
either `2 · p₀(n) ≤ p₁(n)` with `p₁(n) ≥ 1 / poly(n)`, or the dual condition on `1 - p`. -/
def InMultGapRAC0 (L : Word → Bool) : Prop :=
  ∃ (d A k B e : Nat) (r : Nat → Nat) (C : ∀ n : Nat, ProbAC0 n (r n)) (p₀ p₁ : Nat → ℚ),
    1 ≤ B ∧
    (∀ n, (C n).WellFormed) ∧
    (∀ n, (C n).depth ≤ d) ∧
    (∀ n, (C n).size ≤ A * (n + 2) ^ k) ∧
    (∀ n, 0 ≤ p₀ n ∧ p₁ n ≤ 1) ∧
    (∀ n, ((1 : ℚ) / ((B * (n + 2) ^ e : Nat) : ℚ) ≤ p₁ n ∧ 2 * p₀ n ≤ p₁ n) ∨
          ((1 : ℚ) / ((B * (n + 2) ^ e : Nat) : ℚ) ≤ 1 - p₀ n ∧ 2 * (1 - p₁ n) ≤ 1 - p₀ n)) ∧
    (∀ n, TwoSidedErr (C n) (fun x => L (HardnessVsRandomnessNW.finVecToWord x)) (p₀ n) (p₁ n))

/-- Logarithmic additive gap randomized `AC⁰`: `p₁(n) - p₀(n) ≥ 1 / (c · log₂(n + 2) + 1)`. -/
def InLogGapRAC0 (L : Word → Bool) : Prop :=
  ∃ (d A k c : Nat) (r : Nat → Nat) (C : ∀ n : Nat, ProbAC0 n (r n)) (p₀ p₁ : Nat → ℚ),
    (∀ n, (C n).WellFormed) ∧
    (∀ n, (C n).depth ≤ d) ∧
    (∀ n, (C n).size ≤ A * (n + 2) ^ k) ∧
    (∀ n, 0 ≤ p₀ n ∧ p₁ n ≤ 1 ∧
      (1 : ℚ) / ((c * Nat.log2 (n + 2) + 1 : Nat) : ℚ) ≤ p₁ n - p₀ n) ∧
    (∀ n, TwoSidedErr (C n) (fun x => L (HardnessVsRandomnessNW.finVecToWord x)) (p₀ n) (p₁ n))

private theorem appendVec_zero {n : Nat} (x : Fin n → Bool)
    (ρ : Fin 0 → Bool) : appendVec x ρ = x := by
  funext i
  simp [appendVec]

private theorem two_pow_n1_lt_two_pow_n (n : Nat) :
    (1 : ℚ) / 2 ^ (n + 1) < (1 : ℚ) / 2 ^ n := by
  have h1 : (0 : ℚ) < 2 ^ n := by positivity
  have h2 : (2 : ℚ) ^ n < 2 ^ (n + 1) := by
    rw [pow_succ]; linarith
  exact one_div_lt_one_div_of_lt h1 h2

private theorem ac0_to_exact_prob {L : Word → Bool} (hL : InAC0 L) :
    ∃ (d A k : Nat) (r : Nat → Nat) (C : ∀ n : Nat, ProbAC0 n (r n)),
      (∀ n, (C n).WellFormed) ∧
      (∀ n, (C n).depth ≤ d) ∧
      (∀ n, (C n).size ≤ A * (n + 2) ^ k) ∧
      (∀ n, ∀ x : Fin n → Bool,
        accProb (C n) x = if L (HardnessVsRandomnessNW.finVecToWord x) then 1 else 0) := by
  obtain ⟨d, A, k, C, hwf, hdep, hsz, heval⟩ := hL
  refine ⟨d, A, k, fun _ => 0, C, hwf, hdep, hsz, fun n x => ?_⟩
  rw [accProb_zero_coins]
  have hmem : HardnessVsRandomnessNW.finVecToWord x ∈ ConstructiveKarpLipton.wordsOfLen n :=
    (ConstructiveKarpLipton.mem_wordsOfLen_iff n _).mpr (HardnessVsRandomnessNW.finVecToWord_length x)
  have he := heval n _ hmem
  unfold evalWordCirc at he
  rw [HardnessVsRandomnessNW.wordToFinVec_finVecToWord] at he
  rw [appendVec_zero, he]

private theorem evalWord_from_fin {n : Nat} {D : AC0Circ n} {L : Word → Bool}
    (h : ∀ x : Fin n → Bool, D.eval x = L (HardnessVsRandomnessNW.finVecToWord x))
    {w : Word} (hw : w ∈ ConstructiveKarpLipton.wordsOfLen n) :
    evalWordCirc D w = L w := by
  unfold evalWordCirc
  rw [h (HardnessVsRandomnessNW.wordToFinVec n w),
    HardnessVsRandomnessNW.finVecToWord_wordToFinVec ((ConstructiveKarpLipton.mem_wordsOfLen_iff n w).mp hw)]

private theorem poly_size_mul_bound (c₁ A n k e : Nat) :
    c₁ * (A * (n + 2) ^ k + 1) ≤ (c₁ * (A + 1)) * (n + 2) ^ (k + e) := by
  have h1 : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
  have h2 : 1 ≤ (n + 2) ^ e := Nat.pow_pos (by omega)
  have hle1 : A * (n + 2) ^ k + 1 ≤ (A + 1) * (n + 2) ^ k := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left h1 _
  have hle2 : (A + 1) * (n + 2) ^ k ≤ (A + 1) * (n + 2) ^ (k + e) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ h2)
  calc c₁ * (A * (n + 2) ^ k + 1)
      ≤ c₁ * ((A + 1) * (n + 2) ^ (k + e)) := Nat.mul_le_mul_left _ (le_trans hle1 hle2)
    _ = (c₁ * (A + 1)) * (n + 2) ^ (k + e) := by rw [Nat.mul_assoc]

/-- Collapse of constant-gap randomized `AC⁰`: `InRAC0Gap γ L ↔ InAC0 L` for `0 < γ ≤ 1`. -/
theorem abo84_inRAC0Gap_eq_inAC0 {γ : ℚ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (L : Word → Bool) :
    InRAC0Gap γ L ↔ InAC0 L := by
  constructor
  · rintro ⟨d, A, k, r, C, p₀, p₁, hwf, hdep, hsz, hgap, herr⟩
    let k_sh := ratFloor (14 / γ) + 1
    let a_max := ratFloor (7 / (2 * γ ^ k_sh)) + 2
    have hamp : ∀ n : Nat, ∃ D : AC0Circ n,
        D.WellFormed ∧ D.depth ≤ d + 5 ∧
        D.size ≤ 2048 * (n + 2) ^ 4 * (a_max * (k_sh * (A * (n + 2) ^ k) + 1) + 2) ∧
        ∀ x : Fin n → Bool, D.eval x = L (HardnessVsRandomnessNW.finVecToWord x) := by
      intro n
      obtain ⟨hp₀, hp₁, hgp⟩ := hgap n
      obtain ⟨hamp_wf, hamp_dep, hamp_sz, hamp_err⟩ :=
        abo84_const_gap_amplification (hwf n) hp₀ hp₁ hγ0 hgp (herr n).toPromise (n + 1)
      dsimp only at hamp_wf hamp_dep hamp_sz hamp_err
      have hp0_lt : (1 : ℚ) / 2 ^ (n + 1) < (1 : ℚ) / 2 ^ n := two_pow_n1_lt_two_pow_n n
      have hp1_gt : 1 - (1 : ℚ) / 2 ^ n < 1 - (1 : ℚ) / 2 ^ (n + 1) := by linarith
      obtain ⟨ρ, hD_wf, hD_dep, hD_sz, hD_yes, hD_no⟩ :=
        abo84_derandomize_promise hamp_wf (fun x ⟨h1, h0⟩ => by rw [h1] at h0; cases h0)
          hp0_lt hp1_gt hamp_err
      refine ⟨_, hD_wf, hD_dep ▸ le_trans hamp_dep (Nat.add_le_add_right (hdep n) 5), ?_, fun x => ?_⟩
      · have hp₁_ge : γ ≤ p₁ n := by linarith
        have hp₁_pos : 0 < p₁ n := lt_of_lt_of_le hγ0 hp₁_ge
        have hpow_ge : γ ^ k_sh ≤ (p₁ n) ^ k_sh := pow_le_pow_left₀ hγ0.le hp₁_ge k_sh
        have hpow_pos : 0 < γ ^ k_sh := pow_pos hγ0 k_sh
        have hp₁'_pos : 0 < (p₁ n) ^ k_sh := lt_of_lt_of_le hpow_pos hpow_ge
        let a_n := if (1 : ℚ) / 2 ≤ (p₁ n) ^ k_sh then 2 else ratFloor (7 / (2 * (p₁ n) ^ k_sh))
        have ha_le : a_n ≤ a_max := by
          dsimp only [a_n, a_max]
          split_ifs with hh
          · omega
          · have h7 : 7 / (2 * (p₁ n) ^ k_sh) ≤ 7 / (2 * γ ^ k_sh) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
            have hfl1 := (ratFloor_spec (x := 7 / (2 * (p₁ n) ^ k_sh)) (by positivity)).1
            have hfl2 := (ratFloor_spec (x := 7 / (2 * γ ^ k_sh)) (by positivity)).2
            have hq : ((ratFloor (7 / (2 * (p₁ n) ^ k_sh)) : Nat) : ℚ) <
                ((ratFloor (7 / (2 * γ ^ k_sh)) + 1 : Nat) : ℚ) := by
              push_cast; linarith
            have hnat : ratFloor (7 / (2 * (p₁ n) ^ k_sh)) < ratFloor (7 / (2 * γ ^ k_sh)) + 1 := by
              exact_mod_cast hq
            omega
        have h1_sz : (gapShiftToThreeQuarters γ (p₁ n) (C n)).size ≤
            a_max * (k_sh * (A * (n + 2) ^ k) + 1) + 1 := by
          have hgs := (gapShiftToThreeQuarters_spec (hwf n) hp₀ hp₁ hγ0 hgp
            (herr n).toPromise).2.2.1
          dsimp only at hgs
          rw [hgs]
          have ha1 : (if (1 : ℚ) / 2 ≤ (p₁ n) ^ k_sh then 2
              else ratFloor (7 / (2 * (p₁ n) ^ k_sh))) ≤ a_max := ha_le
          have hCsz : (C n).size ≤ A * (n + 2) ^ k := hsz n
          exact Nat.add_le_add_right
            (Nat.mul_le_mul ha1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hCsz) 1)) 1
        rw [hD_sz]
        have hmul : 2048 * (n + 1 + 1) ^ 4 * ((gapShiftToThreeQuarters γ (p₁ n) (C n)).size + 1) ≤
            2048 * (n + 2) ^ 4 * (a_max * (k_sh * (A * (n + 2) ^ k) + 1) + 2) := by
          rw [show n + 1 + 1 = n + 2 by omega]
          exact Nat.mul_le_mul_left _ (Nat.add_le_add_right h1_sz 1)
        exact le_trans hamp_sz hmul
      · cases hx : L (HardnessVsRandomnessNW.finVecToWord x)
        · exact hD_no x hx
        · exact hD_yes x hx
    choose D hD_wf hD_dep hD_sz hD_ev using hamp
    refine ⟨d + 5, 2048 * (a_max * k_sh * A + a_max + 2), k + 4, D, hD_wf, hD_dep, fun n => ?_,
      fun n w hw => evalWord_from_fin (hD_ev n) hw⟩
    have h1 := hD_sz n
    have hpowk : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
    have hinner : a_max * (k_sh * (A * (n + 2) ^ k) + 1) + 2 ≤
        (a_max * k_sh * A + a_max + 2) * (n + 2) ^ k := by
      have hmul : a_max * (k_sh * (A * (n + 2) ^ k) + 1) + 2 =
          (a_max * k_sh * A) * (n + 2) ^ k + a_max + 2 := by ring
      rw [hmul]
      nlinarith
    calc (D n).size ≤ 2048 * (n + 2) ^ 4 * (a_max * (k_sh * (A * (n + 2) ^ k) + 1) + 2) := h1
      _ ≤ 2048 * (n + 2) ^ 4 * ((a_max * k_sh * A + a_max + 2) * (n + 2) ^ k) :=
          Nat.mul_le_mul_left _ hinner
      _ = (2048 * (a_max * k_sh * A + a_max + 2)) * (n + 2) ^ (k + 4) := by
          rw [Nat.pow_add]; ring
  · intro hAC0
    obtain ⟨d, A, k, r, C, hwf, hdep, hsz, hex⟩ := ac0_to_exact_prob hAC0
    refine ⟨d, A, k, r, C, fun _ => 0, fun _ => 1, hwf, hdep, hsz,
      fun _ => ⟨le_rfl, le_rfl, by linarith⟩, fun n x => ?_⟩
    rw [hex n x]
    constructor <;> intro hx <;> simp [hx]

/-- Collapse of bounded-error probabilistic `AC⁰`: `InBPPAC0 L ↔ InAC0 L`. -/
theorem abo84_inBPPAC0_eq_inAC0 (L : Word → Bool) : InBPPAC0 L ↔ InAC0 L := by
  have h13 : (0 : ℚ) < (1 : ℚ) / 3 := by norm_num
  have hle1 : (1 : ℚ) / 3 ≤ 1 := by norm_num
  rw [← abo84_inRAC0Gap_eq_inAC0 h13 hle1 L]
  constructor
  · rintro ⟨d, A, k, r, C, hwf, hdep, hsz, herr⟩
    exact ⟨d, A, k, r, C, fun _ => 1 / 3, fun _ => 2 / 3, hwf, hdep, hsz,
      fun _ => ⟨by norm_num, by norm_num, by norm_num⟩, herr⟩
  · intro hgap
    have hAC0 := (abo84_inRAC0Gap_eq_inAC0 h13 hle1 L).mp hgap
    obtain ⟨d, A, k, r, C, hwf, hdep, hsz, hex⟩ := ac0_to_exact_prob hAC0
    refine ⟨d, A, k, r, C, hwf, hdep, hsz, fun n x => ?_⟩
    rw [hex n x]
    constructor
    · intro hx; simp [hx]; norm_num
    · intro hx; simp [hx]

/-- Collapse of one-sided error `1 / poly` probabilistic `AC⁰`: `InRPAC0 L ↔ InAC0 L`. -/
theorem abo84_inRPAC0_eq_inAC0 (L : Word → Bool) : InRPAC0 L ↔ InAC0 L := by
  constructor
  · rintro ⟨d, A, k, B, e, r, C, hB, hwf, hdep, hsz, herr⟩
    have hamp : ∀ n : Nat, ∃ D : AC0Circ n,
        D.WellFormed ∧ D.depth ≤ d + 1 ∧
        D.size ≤ (B * (A + 1)) * (n + 2) ^ (k + e + 1) ∧
        ∀ x : Fin n → Bool, D.eval x = L (HardnessVsRandomnessNW.finVecToWord x) := by
      intro n
      let q := B * (n + 2) ^ e
      have hq_pos : 1 ≤ q := Nat.mul_pos hB (Nat.pow_pos (show 0 < n + 2 by omega))
      have h1s := oneSidedAmp_spec (n + 1) q hq_pos (hwf n) (herr n)
      have hwf_amp := oneSidedAmp_wellFormed (n + 1) q (hwf n)
      have hp0_lt : (0 : ℚ) < (1 : ℚ) / 2 ^ n := by positivity
      have hp1_gt : 1 - (1 : ℚ) / 2 ^ n < 1 - (1 : ℚ) / 2 ^ (n + 1) := by
        linarith [two_pow_n1_lt_two_pow_n n]
      obtain ⟨D, hD_wf, hD_dep, hD_sz, hD_ev⟩ :=
        abo84_derandomize_via_union_bound hwf_amp hp0_lt hp1_gt h1s.1
      refine ⟨D, hD_wf, hD_dep ▸ le_trans (oneSidedAmp_depth_le (n + 1) q (hwf n))
        (Nat.add_le_add_right (hdep n) 1), ?_, hD_ev⟩
      rw [hD_sz, oneSidedAmp_size (n + 1) q (hwf n)]
      have hCsz : (C n).size ≤ A * (n + 2) ^ k := hsz n
      have h1 : (n + 1) * q * (C n).size + 1 ≤ B * (n + 2) ^ (e + 1) * (A * (n + 2) ^ k) + 1 := by
        have hq_eq : (n + 1) * q ≤ B * (n + 2) ^ (e + 1) := by
          calc (n + 1) * q = (n + 1) * (B * (n + 2) ^ e) := rfl
            _ ≤ (n + 2) * (B * (n + 2) ^ e) := Nat.mul_le_mul_right _ (by omega)
            _ = B * (n + 2) ^ (e + 1) := by rw [Nat.pow_succ]; ring
        exact Nat.add_le_add_right (Nat.mul_le_mul hq_eq hCsz) 1
      have h2 : B * (n + 2) ^ (e + 1) * (A * (n + 2) ^ k) + 1 ≤
          (B * (A + 1)) * (n + 2) ^ (k + e + 1) := by
        have hpow : 1 ≤ (n + 2) ^ (k + e + 1) := Nat.pow_pos (by omega)
        have hpow2 : (n + 2) ^ (e + 1) * (n + 2) ^ k = (n + 2) ^ (k + e + 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        calc B * (n + 2) ^ (e + 1) * (A * (n + 2) ^ k) + 1
            = (B * A) * (n + 2) ^ (k + e + 1) + 1 := by rw [← hpow2]; ring
          _ ≤ (B * A) * (n + 2) ^ (k + e + 1) + B * (n + 2) ^ (k + e + 1) := by nlinarith
          _ = (B * (A + 1)) * (n + 2) ^ (k + e + 1) := by ring
      exact le_trans h1 h2
    choose D hD_wf hD_dep hD_sz hD_ev using hamp
    exact ⟨d + 1, B * (A + 1), k + e + 1, D, hD_wf, hD_dep, hD_sz,
      fun n w hw => evalWord_from_fin (hD_ev n) hw⟩
  · intro hAC0
    obtain ⟨d, A, k, r, C, hwf, hdep, hsz, hex⟩ := ac0_to_exact_prob hAC0
    refine ⟨d, A, k, 1, 0, r, C, le_rfl, hwf, hdep, hsz, fun n x => ?_⟩
    rw [hex n x]
    simp only [Nat.pow_zero, Nat.mul_one, Nat.cast_one, div_one]
    constructor <;> intro hx <;> simp [hx]

/-- Collapse of multiplicative `1 / poly` gap `RAC⁰`: `InMultGapRAC0 L ↔ InAC0 L`. -/
theorem abo84_inMultGapRAC0_eq_inAC0 (L : Word → Bool) : InMultGapRAC0 L ↔ InAC0 L := by
  constructor
  · rintro ⟨d, A, k, B, e, r, C, p₀, p₁, hB, hwf, hdep, hsz, hbd, hmult, herr⟩
    have hamp : ∀ n : Nat, ∃ D : AC0Circ n,
        D.WellFormed ∧ D.depth ≤ d + 5 ∧
        D.size ≤ (2048 * (16 * B ^ 4 * (A + 1) + 2)) * (n + 2) ^ (k + 4 * e + 4) ∧
        ∀ x : Fin n → Bool, D.eval x = L (HardnessVsRandomnessNW.finVecToWord x) := by
      intro n
      let q := B * (n + 2) ^ e
      have hq_pos : 1 ≤ q := Nat.mul_pos hB (Nat.pow_pos (show 0 < n + 2 by omega))
      obtain ⟨hp₀, hp₁⟩ := hbd n
      have hp0_lt : (1 : ℚ) / 2 ^ (n + 1) < (1 : ℚ) / 2 ^ n := two_pow_n1_lt_two_pow_n n
      have hp1_gt : 1 - (1 : ℚ) / 2 ^ n < 1 - (1 : ℚ) / 2 ^ (n + 1) := by linarith
      have hsz_bd : ∀ S : Nat, S ≤ 2048 * (n + 1 + 1) ^ 4 * (16 * q ^ 4 * ((C n).size + 1) + 2) →
          S ≤ (2048 * (16 * B ^ 4 * (A + 1) + 2)) * (n + 2) ^ (k + 4 * e + 4) := by
        intro S hS
        have hCsz : (C n).size + 1 ≤ (A + 1) * (n + 2) ^ k := by
          have h1 := hsz n
          have hpowk : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
          nlinarith
        have hq4 : q ^ 4 = B ^ 4 * (n + 2) ^ (4 * e) := by
          dsimp only [q]; rw [mul_pow, ← pow_mul, Nat.mul_comm e 4]
        have hpow_ek : (n + 2) ^ (4 * e) * (n + 2) ^ k = (n + 2) ^ (k + 4 * e) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hpow_ge1 : 1 ≤ (n + 2) ^ (k + 4 * e) := Nat.pow_pos (by omega)
        have hinner : 16 * q ^ 4 * ((C n).size + 1) + 2 ≤
            (16 * B ^ 4 * (A + 1) + 2) * (n + 2) ^ (k + 4 * e) := by
          calc 16 * q ^ 4 * ((C n).size + 1) + 2
              ≤ 16 * (B ^ 4 * (n + 2) ^ (4 * e)) * ((A + 1) * (n + 2) ^ k) + 2 := by
                  rw [hq4]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hCsz) 2
            _ = (16 * B ^ 4 * (A + 1)) * (n + 2) ^ (k + 4 * e) + 2 := by
                  rw [← hpow_ek]; ring
            _ ≤ (16 * B ^ 4 * (A + 1) + 2) * (n + 2) ^ (k + 4 * e) := by
                  nlinarith
        have hfull : 2048 * (n + 1 + 1) ^ 4 * (16 * q ^ 4 * ((C n).size + 1) + 2) ≤
            (2048 * (16 * B ^ 4 * (A + 1) + 2)) * (n + 2) ^ (k + 4 * e + 4) := by
          rw [show n + 1 + 1 = n + 2 by omega]
          calc 2048 * (n + 2) ^ 4 * (16 * q ^ 4 * ((C n).size + 1) + 2)
              ≤ 2048 * (n + 2) ^ 4 * ((16 * B ^ 4 * (A + 1) + 2) * (n + 2) ^ (k + 4 * e)) :=
                  Nat.mul_le_mul_left _ hinner
            _ = (2048 * (16 * B ^ 4 * (A + 1) + 2)) * (n + 2) ^ (k + 4 * e + 4) := by
                  have hp4 : (n + 2) ^ 4 * (n + 2) ^ (k + 4 * e) = (n + 2) ^ (k + 4 * e + 4) := by
                    rw [← Nat.pow_add]; congr 1; omega
                  calc 2048 * (n + 2) ^ 4 * ((16 * B ^ 4 * (A + 1) + 2) * (n + 2) ^ (k + 4 * e))
                      = (2048 * (16 * B ^ 4 * (A + 1) + 2)) *
                          ((n + 2) ^ 4 * (n + 2) ^ (k + 4 * e)) := by ring
                    _ = _ := by rw [hp4]
        exact le_trans hS hfull
      rcases hmult n with ⟨hinv, hm⟩ | ⟨hinv, hm⟩
      · obtain ⟨r', C', hwf', hdep', hsz', herr'⟩ :=
          abo84_mult_poly_gap_amplification hq_pos (hwf n) hp₀ hp₁ hinv hm
            (herr n).toPromise (n + 1)
        obtain ⟨ρ, hD_wf, hD_dep, hD_sz, hD_yes, hD_no⟩ :=
          abo84_derandomize_promise hwf' (fun x ⟨h1, h0⟩ => by rw [h1] at h0; cases h0)
            hp0_lt hp1_gt herr'
        refine ⟨_, hD_wf, hD_dep ▸ le_trans hdep' (Nat.add_le_add_right (hdep n) 5),
          hsz_bd _ (hD_sz ▸ hsz'), fun x => ?_⟩
        cases hx : L (HardnessVsRandomnessNW.finVecToWord x)
        · exact hD_no x hx
        · exact hD_yes x hx
      · have herr_neg : PromiseTwoSidedErr (C n).negate
            (fun x => L (HardnessVsRandomnessNW.finVecToWord x) = false)
            (fun x => L (HardnessVsRandomnessNW.finVecToWord x) = true)
            (1 - p₁ n) (1 - p₀ n) := by
          intro x
          rw [accProb_negate]
          constructor <;> intro hx
          · have := ((herr n) x).2 hx; linarith
          · have := ((herr n) x).1 hx; linarith
        obtain ⟨r', C', hwf', hdep', hsz', herr'⟩ :=
          abo84_mult_poly_gap_amplification hq_pos ((C n).negate_wellFormed (hwf n))
            (by linarith) (by linarith) hinv hm herr_neg (n + 1)
        obtain ⟨ρ, hD_wf, hD_dep, hD_sz, hD_yes, hD_no⟩ :=
          abo84_derandomize_promise hwf' (fun x ⟨h0, h1⟩ => by rw [h0] at h1; cases h1)
            hp0_lt hp1_gt herr'
        refine ⟨_, (C'.fixCoins ρ).negate_wellFormed hD_wf, ?_, ?_, fun x => ?_⟩
        · rw [AC0Circ.negate_depth, hD_dep]
          rw [AC0Circ.negate_depth] at hdep'
          exact le_trans hdep' (Nat.add_le_add_right (hdep n) 5)
        · rw [AC0Circ.negate_size, hD_sz]
          rw [AC0Circ.negate_size] at hsz'
          exact hsz_bd _ hsz'
        · rw [AC0Circ.negate_eval]
          cases hx : L (HardnessVsRandomnessNW.finVecToWord x)
          · simp [hD_yes x hx]
          · simp [hD_no x hx]
    choose D hD_wf hD_dep hD_sz hD_ev using hamp
    exact ⟨d + 5, 2048 * (16 * B ^ 4 * (A + 1) + 2), k + 4 * e + 4, D, hD_wf, hD_dep, hD_sz,
      fun n w hw => evalWord_from_fin (hD_ev n) hw⟩
  · intro hAC0
    obtain ⟨d, A, k, r, C, hwf, hdep, hsz, hex⟩ := ac0_to_exact_prob hAC0
    refine ⟨d, A, k, 1, 0, r, C, fun _ => 0, fun _ => 1, le_rfl, hwf, hdep, hsz,
      fun _ => ⟨le_rfl, le_rfl⟩, fun _ => Or.inl ⟨by norm_num, by norm_num⟩, fun n x => ?_⟩
    rw [hex n x]
    constructor <;> intro hx <;> simp [hx]

/-- Collapse of logarithmic-gap randomized `AC⁰`: `InLogGapRAC0 L ↔ InAC0 L`. -/
theorem abo84_inLogGapRAC0_eq_inAC0 (L : Word → Bool) : InLogGapRAC0 L ↔ InAC0 L := by
  constructor
  · rintro ⟨d, A, k, c, r, C, p₀, p₁, hwf, hdep, hsz, hgap, herr⟩
    have hamp : ∀ n : Nat, ∃ D : AC0Circ n,
        D.WellFormed ∧ D.depth ≤ d + 5 ∧
        D.size ≤ (2048 * (4 * 2 ^ 14 * (14 * (c + 1) * (A + 1) + 1) + 2)) *
          (n + 2) ^ (k + 14 * c + 6) ∧
        ∀ x : Fin n → Bool, D.eval x = L (HardnessVsRandomnessNW.finVecToWord x) := by
      intro n
      let q := c * Nat.log2 (n + 2) + 1
      have hq_pos : 1 ≤ q := by omega
      obtain ⟨hp₀, hp₁, hgp⟩ := hgap n
      obtain ⟨r', C', hwf', hdep', hsz', herr'⟩ :=
        abo84_poly_gap_amplification hq_pos (hwf n) hp₀ hp₁ hgp (herr n).toPromise (n + 1)
      have hp0_lt : (1 : ℚ) / 2 ^ (n + 1) < (1 : ℚ) / 2 ^ n := two_pow_n1_lt_two_pow_n n
      have hp1_gt : 1 - (1 : ℚ) / 2 ^ n < 1 - (1 : ℚ) / 2 ^ (n + 1) := by linarith
      obtain ⟨ρ, hD_wf, hD_dep, hD_sz, hD_yes, hD_no⟩ :=
        abo84_derandomize_promise hwf' (fun x ⟨h1, h0⟩ => by rw [h1] at h0; cases h0)
          hp0_lt hp1_gt herr'
      refine ⟨_, hD_wf, hD_dep ▸ le_trans hdep' (Nat.add_le_add_right (hdep n) 5), ?_, fun x => ?_⟩
      · have hlog_le : Nat.log2 (n + 2) ≤ n + 2 := by
          have h1 := Nat.log2_self_le (n := n + 2) (by omega)
          have h2 := nat_le_two_pow (Nat.log2 (n + 2))
          exact le_trans h2 h1
        have h2pow_log : 2 ^ Nat.log2 (n + 2) ≤ n + 2 := Nat.log2_self_le (by omega)
        have h2pow_q : 2 ^ (14 * q) ≤ 2 ^ 14 * (n + 2) ^ (14 * c) := by
          dsimp only [q]
          rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
          have hpowc : 2 ^ (14 * (c * Nat.log2 (n + 2))) =
              (2 ^ Nat.log2 (n + 2)) ^ (14 * c) := by
            rw [← Nat.pow_mul]; congr 1; ring
          rw [hpowc]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2pow_log (14 * c))
        have hq_le : q ≤ (c + 1) * (n + 2) := by
          dsimp only [q]
          have : c * Nat.log2 (n + 2) ≤ c * (n + 2) := Nat.mul_le_mul_left c hlog_le
          nlinarith
        have hCsz : (C n).size ≤ A * (n + 2) ^ k := hsz n
        have hpowk : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
        have hpow14c : 1 ≤ (n + 2) ^ (14 * c) := Nat.pow_pos (by omega)
        have hinner1 : 14 * q * (C n).size + 1 ≤
            (14 * (c + 1) * (A + 1) + 1) * (n + 2) ^ (k + 1) := by
          have h1 : 14 * q * (C n).size ≤ 14 * ((c + 1) * (n + 2)) * (A * (n + 2) ^ k) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 14 hq_le) hCsz
          have hp1 : (n + 2) * (n + 2) ^ k = (n + 2) ^ (k + 1) := by
            rw [Nat.pow_succ]; ring
          have hpowk1 : 1 ≤ (n + 2) ^ (k + 1) := Nat.pow_pos (by omega)
          calc 14 * q * (C n).size + 1
              ≤ (14 * (c + 1) * A) * (n + 2) ^ (k + 1) + 1 := by
                  have heq : 14 * ((c + 1) * (n + 2)) * (A * (n + 2) ^ k) =
                      (14 * (c + 1) * A) * ((n + 2) * (n + 2) ^ k) := by ring
                  rw [heq, hp1] at h1
                  omega
            _ ≤ (14 * (c + 1) * (A + 1) + 1) * (n + 2) ^ (k + 1) := by
                  nlinarith
        have hinner2 : 4 * 2 ^ (14 * q) * (14 * q * (C n).size + 1) + 2 ≤
            (4 * 2 ^ 14 * (14 * (c + 1) * (A + 1) + 1) + 2) * (n + 2) ^ (k + 14 * c + 1) := by
          have hp_sum : (n + 2) ^ (14 * c) * (n + 2) ^ (k + 1) =
              (n + 2) ^ (k + 14 * c + 1) := by
            rw [← Nat.pow_add]; congr 1; omega
          have hpow_ge : 1 ≤ (n + 2) ^ (k + 14 * c + 1) := Nat.pow_pos (by omega)
          calc 4 * 2 ^ (14 * q) * (14 * q * (C n).size + 1) + 2
              ≤ 4 * (2 ^ 14 * (n + 2) ^ (14 * c)) *
                  ((14 * (c + 1) * (A + 1) + 1) * (n + 2) ^ (k + 1)) + 2 :=
                  Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 4 h2pow_q) hinner1) 2
            _ = (4 * 2 ^ 14 * (14 * (c + 1) * (A + 1) + 1)) * (n + 2) ^ (k + 14 * c + 1) + 2 := by
                  rw [← hp_sum]; ring
            _ ≤ (4 * 2 ^ 14 * (14 * (c + 1) * (A + 1) + 1) + 2) *
                  (n + 2) ^ (k + 14 * c + 1) := by nlinarith
        rw [hD_sz]
        apply le_trans hsz'
        rw [show n + 1 + 1 = n + 2 by omega]
        have hp_fin : (n + 2) ^ 4 * (n + 2) ^ (k + 14 * c + 1) = (n + 2) ^ (k + 14 * c + 5) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hp_le : (n + 2) ^ (k + 14 * c + 5) ≤ (n + 2) ^ (k + 14 * c + 6) := by
          rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
        calc 2048 * (n + 2) ^ 4 * (4 * 2 ^ (14 * q) * (14 * q * (C n).size + 1) + 2)
            ≤ 2048 * (n + 2) ^ 4 *
                ((4 * 2 ^ 14 * (14 * (c + 1) * (A + 1) + 1) + 2) *
                  (n + 2) ^ (k + 14 * c + 1)) := Nat.mul_le_mul_left _ hinner2
          _ = (2048 * (4 * 2 ^ 14 * (14 * (c + 1) * (A + 1) + 1) + 2)) *
                (n + 2) ^ (k + 14 * c + 5) := by
                  rw [← hp_fin]; ring
          _ ≤ (2048 * (4 * 2 ^ 14 * (14 * (c + 1) * (A + 1) + 1) + 2)) *
                (n + 2) ^ (k + 14 * c + 6) := Nat.mul_le_mul_left _ hp_le
      · cases hx : L (HardnessVsRandomnessNW.finVecToWord x)
        · exact hD_no x hx
        · exact hD_yes x hx
    choose D hD_wf hD_dep hD_sz hD_ev using hamp
    exact ⟨d + 5, 2048 * (4 * 2 ^ 14 * (14 * (c + 1) * (A + 1) + 1) + 2),
      k + 14 * c + 6, D, hD_wf, hD_dep, hD_sz, fun n w hw => evalWord_from_fin (hD_ev n) hw⟩
  · intro hAC0
    obtain ⟨d, A, k, r, C, hwf, hdep, hsz, hex⟩ := ac0_to_exact_prob hAC0
    refine ⟨d, A, k, 0, r, C, fun _ => 0, fun _ => 1, hwf, hdep, hsz,
      fun n => ⟨le_rfl, le_rfl, by norm_num⟩, fun n x => ?_⟩
    rw [hex n x]
    constructor <;> intro hx <;> simp [hx]

/-- **Flagship Theorem 1 — `RAC⁰ = AC⁰` (`abo84_rac0_eq_ac0`):**
Every language decided by constant-depth polynomial-size probabilistic `AC⁰` circuits with
two-sided `(1/3, 2/3)` error (`InBPPAC0`), one-sided `1/poly` error (`InRPAC0`), constant
additive gap `0 < γ ≤ 1` (`InRAC0Gap γ`), multiplicative `1/poly` gap (`InMultGapRAC0`), or
`1/O(log n)` additive gap (`InLogGapRAC0`) is decided by deterministic polynomial-size
constant-depth `AC⁰` circuits (`InAC0`). -/
theorem abo84_rac0_eq_ac0 (L : Word → Bool) :
    (InBPPAC0 L ↔ InAC0 L) ∧
    (InRPAC0 L ↔ InAC0 L) ∧
    (∀ {γ : ℚ}, 0 < γ → γ ≤ 1 → (InRAC0Gap γ L ↔ InAC0 L)) ∧
    (InMultGapRAC0 L ↔ InAC0 L) ∧
    (InLogGapRAC0 L ↔ InAC0 L) :=
  ⟨abo84_inBPPAC0_eq_inAC0 L, abo84_inRPAC0_eq_inAC0 L,
   fun hγ0 hγ1 => abo84_inRAC0Gap_eq_inAC0 hγ0 hγ1 L,
   abo84_inMultGapRAC0_eq_inAC0 L, abo84_inLogGapRAC0_eq_inAC0 L⟩

end CollapseTheorem

/-! ## Section 2: Unconditional Approximate Majority in `AC⁰` (`abo84_approx_majority_in_ac0`) -/

section ApproxMajority

/-- Hamming weight of `x : Fin n → Bool`. -/
def wtVec {n : Nat} (x : Fin n → Bool) : Nat :=
  (Finset.univ.filter (fun i : Fin n => x i = true)).card

/-- Hamming weight of a `Word`. -/
def wtWord (w : Word) : Nat :=
  (w.filter (fun b => b)).length

/-- Promise YES predicate for `(1/2 + γ, 1/2 - γ)`-Approximate Majority on `Fin n → Bool`. -/
def HasMajorFraction (γ : ℚ) {n : Nat} (x : Fin n → Bool) : Prop :=
  ((1 : ℚ) / 2 + γ) * (n : ℚ) ≤ (wtVec x : ℚ)

/-- Promise NO predicate for `(1/2 + γ, 1/2 - γ)`-Approximate Majority on `Fin n → Bool`. -/
def HasMinorFraction (γ : ℚ) {n : Nat} (x : Fin n → Bool) : Prop :=
  (wtVec x : ℚ) ≤ ((1 : ℚ) / 2 - γ) * (n : ℚ)

instance instDecidableHasMajorFraction (γ : ℚ) {n : Nat} :
    DecidablePred (HasMajorFraction γ (n := n)) :=
  fun x => inferInstanceAs (Decidable (((1 : ℚ) / 2 + γ) * (n : ℚ) ≤ (wtVec x : ℚ)))

instance instDecidableHasMinorFraction (γ : ℚ) {n : Nat} :
    DecidablePred (HasMinorFraction γ (n := n)) :=
  fun x => inferInstanceAs (Decidable ((wtVec x : ℚ) ≤ ((1 : ℚ) / 2 - γ) * (n : ℚ)))

/-- Promise YES predicate on `Word`. -/
def HasMajorFractionWord (γ : ℚ) (w : Word) : Prop :=
  ((1 : ℚ) / 2 + γ) * (w.length : ℚ) ≤ (wtWord w : ℚ)

/-- Promise NO predicate on `Word`. -/
def HasMinorFractionWord (γ : ℚ) (w : Word) : Prop :=
  (wtWord w : ℚ) ≤ ((1 : ℚ) / 2 - γ) * (w.length : ℚ)

/-- `wtVec (wordToFinVec n w) = wtWord w` whenever `w.length = n`. -/
theorem wtVec_wordToFinVec {n : Nat} {w : Word} (hw : w.length = n) :
    wtVec (HardnessVsRandomnessNW.wordToFinVec n w) = wtWord w := by
  unfold wtVec wtWord
  have hnd : ((List.finRange n).filter (fun i : Fin n =>
      HardnessVsRandomnessNW.wordToFinVec n w i = true)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [show Finset.univ.filter (fun i : Fin n => HardnessVsRandomnessNW.wordToFinVec n w i = true) =
      ((List.finRange n).filter (fun i : Fin n =>
        HardnessVsRandomnessNW.wordToFinVec n w i = true)).toFinset by
      ext i; simp,
    List.toFinset_card_of_nodup hnd]
  have hw_eq : w = (List.finRange n).map (HardnessVsRandomnessNW.wordToFinVec n w) := by
    simpa [HardnessVsRandomnessNW.finVecToWord] using
      (HardnessVsRandomnessNW.finVecToWord_wordToFinVec hw).symm
  conv_rhs => rw [hw_eq]
  rw [List.filter_map, List.length_map]
  congr 1
  congr 1
  funext i
  cases h : HardnessVsRandomnessNW.wordToFinVec n w i <;> simp [h]

/-- Interpret a `t`-bit coin vector `ρ : Fin t → Bool` as a binary natural number `< 2 ^ t`. -/
def bitsVal : {t : Nat} → (Fin t → Bool) → Nat
  | 0, _ => 0
  | t + 1, ρ => (if ρ 0 then 1 else 0) + 2 * bitsVal (fun j : Fin t => ρ j.succ)

/-- Decode a natural number `u` into `Fin t → Bool` (LSB first). -/
def ofNatBits : (t : Nat) → Nat → (Fin t → Bool)
  | 0, _ => fun i => absurd i.isLt (Nat.not_lt_zero _)
  | t + 1, u => Fin.cons (decide (u % 2 = 1)) (ofNatBits t (u / 2))

/-- `bitsVal ρ < 2 ^ t` for every `ρ : Fin t → Bool`. -/
theorem bitsVal_lt : ∀ {t : Nat} (ρ : Fin t → Bool), bitsVal ρ < 2 ^ t
  | 0, _ => by simp [bitsVal]
  | t + 1, ρ => by
      have ih := bitsVal_lt (fun j : Fin t => ρ j.succ)
      have hb : (if ρ 0 then 1 else 0) ≤ 1 := by cases ρ 0 <;> simp
      rw [bitsVal, Nat.pow_succ, Nat.mul_two]
      omega

/-- `ofNatBits t (bitsVal ρ) = ρ`. -/
theorem ofNatBits_bitsVal : ∀ {t : Nat} (ρ : Fin t → Bool), ofNatBits t (bitsVal ρ) = ρ
  | 0, ρ => funext fun i => absurd i.isLt (Nat.not_lt_zero _)
  | t + 1, ρ => by
      have ih := ofNatBits_bitsVal (fun j : Fin t => ρ j.succ)
      have hmod : bitsVal ρ % 2 = if ρ 0 then 1 else 0 := by
        rw [bitsVal]
        cases ρ 0 <;> simp
      have hdiv : bitsVal ρ / 2 = bitsVal (fun j : Fin t => ρ j.succ) := by
        rw [bitsVal]
        cases ρ 0
        · simp
        · simp; omega
      funext i
      refine Fin.cases ?_ ?_ i
      · cases h0 : ρ 0 <;> simp [ofNatBits, hmod, h0]
      · intro j
        simp [ofNatBits, hdiv, ih]

/-- `bitsVal (ofNatBits t u) = u` whenever `u < 2 ^ t`. -/
theorem bitsVal_ofNatBits : ∀ {t u : Nat}, u < 2 ^ t → bitsVal (ofNatBits t u) = u
  | 0, u, hu => by simp at hu; simp [bitsVal, hu]
  | t + 1, u, hu => by
      have hu2 : u / 2 < 2 ^ t := by rw [Nat.pow_succ, Nat.mul_two] at hu; omega
      have ih := bitsVal_ofNatBits hu2
      have h0 : ofNatBits (t + 1) u 0 = decide (u % 2 = 1) := rfl
      have htail : (fun j : Fin t => ofNatBits (t + 1) u j.succ) = ofNatBits t (u / 2) := rfl
      rw [bitsVal, h0, htail, ih]
      have hmod : (if decide (u % 2 = 1) = true then 1 else 0) = u % 2 := by
        rcases Nat.mod_two_eq_zero_or_one u with h0' | h1'
        · simp [h0']
        · simp [h1']
      rw [hmod]
      omega

/-- Bijection `(Fin t → Bool) ≃ Fin (2 ^ t)` via `bitsVal` and `ofNatBits`. -/
def bitsEquiv (t : Nat) : (Fin t → Bool) ≃ Fin (2 ^ t) where
  toFun ρ := ⟨bitsVal ρ, bitsVal_lt ρ⟩
  invFun u := ofNatBits t u.val
  left_inv ρ := ofNatBits_bitsVal ρ
  right_inv u := Fin.ext (bitsVal_ofNatBits u.isLt)

/-- Conjunction of literals checking that coin bits `off .. off + t - 1` match `u` in binary. -/
def eqCodeRefsFrom (m off : Nat) : (t : Nat) → Nat → (off + t ≤ m) → List (WireRef m)
  | 0, _, _ => []
  | t + 1, u, h =>
      .input ⟨off, by omega⟩ (decide (u % 2 = 1)) ::
        eqCodeRefsFrom m (off + 1) t (u / 2) (by omega)

private theorem eqCodeRefsFrom_valid (m off : Nat) :
    ∀ (t u : Nat) (h : off + t ≤ m) (bound : Nat),
      (eqCodeRefsFrom m off t u h).all (WireRef.valid bound) = true
  | 0, _, _, _ => rfl
  | t + 1, u, h, bound => by
      simp [eqCodeRefsFrom, WireRef.valid, eqCodeRefsFrom_valid m (off + 1) t (u / 2) (by omega)]

private theorem eqCodeRefsFrom_eval {n t₀ : Nat} (x : Fin n → Bool) (prev : List Bool) :
    ∀ (t off u : Nat) (h : off + t ≤ n + t₀) (hoff : n ≤ off) (ρ : Fin t₀ → Bool),
      (eqCodeRefsFrom (n + t₀) off t u h).all (WireRef.eval (appendVec x ρ) prev) = true ↔
        ∀ j : Fin t, ρ ⟨off - n + j.val, by omega⟩ = decide ((u / 2 ^ j.val) % 2 = 1)
  | 0, _, _, _, _, _ => by simp [eqCodeRefsFrom]
  | t + 1, off, u, h, hoff, ρ => by
      simp only [eqCodeRefsFrom, List.all_cons, Bool.and_eq_true]
      have h0 : WireRef.eval (appendVec x ρ) prev
          (.input ⟨off, by omega⟩ (decide (u % 2 = 1))) = true ↔
          ρ ⟨off - n, by omega⟩ = decide (u % 2 = 1) := by
        have hnot : ¬ (off < n) := by omega
        simp only [WireRef.eval, appendVec, hnot, ↓reduceDIte]
        cases hρ : ρ ⟨off - n, by omega⟩ <;> cases hb : decide (u % 2 = 1) <;> simp
      have ih := eqCodeRefsFrom_eval x prev t (off + 1) (u / 2) (by omega) (by omega) ρ
      rw [h0, ih]
      constructor
      · rintro ⟨ha, hb⟩ j
        refine Fin.cases ?_ ?_ j
        · simpa using ha
        · intro k
          have hk := hb k
          have hdiv : u / 2 / 2 ^ k.val = u / 2 ^ (k.val + 1) := by
            rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ]
          have hfin : (⟨off - n + k.succ.val, by omega⟩ : Fin t₀) =
              ⟨off + 1 - n + k.val, by omega⟩ := Fin.ext (by simp; omega)
          rw [hfin, hk, hdiv]; rfl
      · intro hall
        refine ⟨by simpa using hall 0, fun k => ?_⟩
        have hk := hall k.succ
        have hdiv : u / 2 ^ k.succ.val = u / 2 / 2 ^ k.val := by
          simp only [Fin.val_succ, Nat.pow_succ, Nat.mul_comm (2 ^ k.val) 2,
            ← Nat.div_div_eq_div_mul]
        have hfin : (⟨off + 1 - n + k.val, by omega⟩ : Fin t₀) =
            ⟨off - n + k.succ.val, by omega⟩ := Fin.ext (by simp; omega)
        rw [hfin, hk, hdiv]

/-- Depth-2 `ProbAC0 n t` circuit sampling input coordinate `x[(bitsVal ρ) % n]`. -/
def coordSampler (n t : Nat) (hn : 1 ≤ n) : ProbAC0 n t :=
  let andGates := (List.finRange (2 ^ t)).map fun u : Fin (2 ^ t) =>
    AC0Gate.andGate (.input ⟨u.val % n, by have := Nat.mod_lt u.val hn; omega⟩ true ::
      eqCodeRefsFrom (n + t) n t u.val le_rfl)
  let topOr := AC0Gate.orGate ((List.finRange (2 ^ t)).map fun u : Fin (2 ^ t) =>
    WireRef.gate u.val true)
  ⟨andGates ++ [topOr], .gate (2 ^ t) true⟩

/-- `coordSampler n t hn` is well-formed. -/
theorem coordSampler_wellFormed (n t : Nat) (hn : 1 ≤ n) :
    (coordSampler n t hn).WellFormed := by
  unfold coordSampler
  dsimp only
  refine ⟨by simp [WireRef.valid], fun ⟨i, hi⟩ => ?_⟩
  simp only [List.length_append, List.length_map, List.length_finRange, List.length_singleton] at hi
  by_cases hlt : i < 2 ^ t
  · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_finRange]
    simp [AC0Gate.valid, WireRef.valid, eqCodeRefsFrom_valid]
  · have hieq : i = 2 ^ t := by omega
    subst hieq
    rw [List.getElem_append_right (by simp)]
    simp [AC0Gate.valid, WireRef.valid, List.all_map, Function.comp_def, List.mem_finRange]

/-- Gate count of `coordSampler n t hn` equals `2 ^ t + 1`. -/
theorem coordSampler_size (n t : Nat) (hn : 1 ≤ n) :
    (coordSampler n t hn).size = 2 ^ t + 1 := by
  simp [coordSampler, AC0Circ.size]

/-- Depth of `coordSampler n t hn` is at most `2`. -/
theorem coordSampler_depth_le (n t : Nat) (hn : 1 ≤ n) :
    (coordSampler n t hn).depth ≤ 2 := by
  let andGates : List (AC0Gate (n + t)) := (List.finRange (2 ^ t)).map fun u : Fin (2 ^ t) =>
    AC0Gate.andGate (.input ⟨u.val % n, by have := Nat.mod_lt u.val hn; omega⟩ true ::
      eqCodeRefsFrom (n + t) n t u.val le_rfl)
  let topOr : AC0Gate (n + t) := AC0Gate.orGate ((List.finRange (2 ^ t)).map fun u : Fin (2 ^ t) =>
    WireRef.gate u.val true)
  have hds_step : ∀ (gs : List (AC0Gate (n + t))) (prev : List Nat),
      (∀ x ∈ prev, x ≤ 1) → (∀ g ∈ gs, ∀ ds, g.depthOf ds ≤ 1) →
      ∀ x ∈ gateDepthsFrom gs prev, x ≤ 1 := by
    intro gs
    induction gs with
    | nil => intro prev hp _ x hx; exact hp x hx
    | cons g gs ih =>
        intro prev hp hgs x hx
        unfold gateDepthsFrom at hx
        rw [List.foldl_cons] at hx
        have hg1 : g.depthOf prev ≤ 1 := hgs g List.mem_cons_self prev
        have hnext : ∀ y ∈ prev ++ [g.depthOf prev], y ≤ 1 := by
          intro y hy
          rcases List.mem_append.mp hy with hyp | hys
          · exact hp y hyp
          · simp only [List.mem_singleton] at hys; rw [hys]; exact hg1
        exact ih (prev ++ [g.depthOf prev]) hnext
          (fun g' hg' ds => hgs g' (List.mem_cons_of_mem g hg') ds) x hx
  have h1 : ∀ x ∈ gateDepths andGates, x ≤ 1 := by
    unfold gateDepths
    apply hds_step andGates [] (fun _ h => absurd h List.not_mem_nil)
    intro g hg ds
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hg
    apply AC0Gate.depthOf_le_succ_of_forall
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr2
    · exact Nat.zero_le _
    · have hrec : ∀ (off t' u' : Nat) (h : off + t' ≤ n + t) (r' : WireRef (n + t)),
          r' ∈ eqCodeRefsFrom (n + t) off t' u' h → r'.depthOf ds = 0 := by
        intro off t'
        induction t' generalizing off with
        | zero => intro _ _ r' hr'; cases hr'
        | succ t' ih =>
            intro u' h r' hr'
            rcases List.mem_cons.mp hr' with rfl | hr''
            · rfl
            · exact ih (off + 1) (u' / 2) (by omega) r' hr''
      exact Nat.le_of_eq (hrec n t u.val le_rfl r hr2)
  unfold coordSampler AC0Circ.depth gateDepths
  dsimp only
  rw [gateDepthsFrom_append]
  have htop : topOr.depthOf (gateDepthsFrom andGates []) ≤ 2 := by
    apply AC0Gate.depthOf_le_succ_of_forall
    intro r hr
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hr
    simp only [WireRef.depthOf]
    by_cases hlt : u.val < (gateDepthsFrom andGates []).length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact h1 _ (List.getElem_mem hlt)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none]
      exact Nat.zero_le 1
  have hsingle : ∀ (g : AC0Gate (n + t)) (ds : List Nat),
      gateDepthsFrom [g] ds = ds ++ [g.depthOf ds] := fun _ _ => rfl
  rw [hsingle]
  apply foldl_max_le_of_forall (Nat.zero_le 2)
  intro x hx
  rcases List.mem_append.mp hx with hxa | hxt
  · exact le_trans (h1 x hxa) (Nat.le_succ 1)
  · simp only [List.mem_singleton] at hxt; rw [hxt]; exact htop

private theorem evalGates_getD_eq {n : Nat} (x : Fin n → Bool) (gs : List (AC0Gate n))
    (prev : List Bool) {i : Nat} (hi : i < gs.length) :
    (evalGates x gs prev).getD (prev.length + i) false =
      (gs[i]'hi).eval x (evalGates x (gs.take i) prev) := by
  have hsplit : gs = gs.take i ++ [gs[i]'hi] ++ gs.drop (i + 1) := by
    rw [← List.take_succ_eq_append_getElem hi, List.take_append_drop]
  conv_lhs => rw [hsplit, evalGates_append, evalGates_append]
  have hlen1 : (evalGates x (gs.take i) prev).length = prev.length + i := by
    rw [evalGates_length, List.length_take_of_le (Nat.le_of_lt hi)]
  have h1 : evalGates x [gs[i]'hi] (evalGates x (gs.take i) prev) =
      evalGates x (gs.take i) prev ++ [(gs[i]'hi).eval x (evalGates x (gs.take i) prev)] := rfl
  rw [h1, evalGates_getD_lt x _ _ (by simp [hlen1])]
  simp [List.getD_eq_getElem?_getD, hlen1]

/-- Exact evaluation of `coordSampler`: outputs `x[(bitsVal ρ) % n]`. -/
theorem coordSampler_eval (n t : Nat) (hn : 1 ≤ n) (x : Fin n → Bool) (ρ : Fin t → Bool) :
    (coordSampler n t hn).eval (appendVec x ρ) =
      x ⟨bitsVal ρ % n, Nat.mod_lt _ hn⟩ := by
  let andGates : List (AC0Gate (n + t)) := (List.finRange (2 ^ t)).map fun u : Fin (2 ^ t) =>
    AC0Gate.andGate (.input ⟨u.val % n, by have := Nat.mod_lt u.val hn; omega⟩ true ::
      eqCodeRefsFrom (n + t) n t u.val le_rfl)
  let topOr : AC0Gate (n + t) := AC0Gate.orGate ((List.finRange (2 ^ t)).map fun u : Fin (2 ^ t) =>
    WireRef.gate u.val true)
  have hlen : (evalGates (appendVec x ρ) andGates []).length = 2 ^ t := by
    rw [evalGates_length, List.length_nil, Nat.zero_add]
    simp [andGates]
  have heq_code : ∀ (u : Fin (2 ^ t)),
      (eqCodeRefsFrom (n + t) n t u.val le_rfl).all
        (WireRef.eval (appendVec x ρ) []) = true ↔ bitsVal ρ = u.val := by
    intro u
    rw [eqCodeRefsFrom_eval x [] t n u.val le_rfl le_rfl ρ]
    constructor
    · intro h
      have hρ : ρ = ofNatBits t u.val := by
        have hdec : ∀ (t' : Nat) (u' : Fin (2 ^ t')) (j' : Fin t'),
            decide ((u'.val / 2 ^ j'.val) % 2 = 1) = ofNatBits t' u'.val j' := by
          intro t'
          induction t' with
          | zero => intro _ j'; exact absurd j'.isLt (Nat.not_lt_zero _)
          | succ t' ih =>
              intro u' j'
              refine Fin.cases ?_ ?_ j'
              · simp [ofNatBits]
              · intro k
                have hu_lt : u'.val < 2 ^ t' + 2 ^ t' := by
                  simpa [Nat.pow_succ, Nat.mul_two] using u'.isLt
                have hu2 : u'.val / 2 < 2 ^ t' := by omega
                have ihk := ih ⟨u'.val / 2, hu2⟩ k
                have hdiv : u'.val / 2 ^ k.succ.val = u'.val / 2 / 2 ^ k.val := by
                  simp only [Fin.val_succ, Nat.pow_succ, Nat.mul_comm (2 ^ k.val) 2,
                    ← Nat.div_div_eq_div_mul]
                change decide ((u'.val / 2 ^ k.succ.val) % 2 = 1) = ofNatBits t' (u'.val / 2) k
                rw [hdiv]
                exact ihk
        funext j
        have hj := h j
        simp only [Nat.sub_self, Nat.zero_add] at hj
        rw [hj]
        exact hdec t u j
      rw [hρ]
      exact bitsVal_ofNatBits u.isLt
    · intro h j
      rw [← h]
      simp only [Nat.sub_self, Nat.zero_add]
      have hrec : ∀ {t' : Nat} (ρ' : Fin t' → Bool) (j' : Fin t'),
          ρ' j' = decide ((bitsVal ρ' / 2 ^ j'.val) % 2 = 1) := by
        intro t' ρ'
        induction t' with
        | zero => intro j'; exact absurd j'.isLt (Nat.not_lt_zero _)
        | succ t' ih =>
            intro j'
            refine Fin.cases ?_ ?_ j'
            · simp [bitsVal]
              cases ρ' 0 <;> simp
            · intro k
              have ihk := ih (fun i => ρ' i.succ) k
              have hdiv : bitsVal ρ' / 2 ^ k.succ.val =
                  bitsVal (fun i => ρ' i.succ) / 2 ^ k.val := by
                simp only [Fin.val_succ, Nat.pow_succ, Nat.mul_comm (2 ^ k.val) 2,
                  ← Nat.div_div_eq_div_mul]
                congr 1
                rw [bitsVal]
                cases ρ' 0
                · simp
                · simp; omega
              rw [hdiv]
              exact ihk
      exact hrec ρ j
  have hcode_zero : ∀ (u : Fin (2 ^ t)) (prev : List Bool),
      (eqCodeRefsFrom (n + t) n t u.val le_rfl).all (WireRef.eval (appendVec x ρ) prev) =
      (eqCodeRefsFrom (n + t) n t u.val le_rfl).all (WireRef.eval (appendVec x ρ) []) := by
    intro u prev
    have hrec : ∀ (off t' u' : Nat) (h : off + t' ≤ n + t),
        (eqCodeRefsFrom (n + t) off t' u' h).all (WireRef.eval (appendVec x ρ) prev) =
        (eqCodeRefsFrom (n + t) off t' u' h).all (WireRef.eval (appendVec x ρ) []) := by
      intro off t'
      induction t' generalizing off with
      | zero => intro _ _; rfl
      | succ t' ih =>
          intro u' h
          simp only [eqCodeRefsFrom, List.all_cons, WireRef.eval, ih (off + 1) (u' / 2) (by omega)]
    exact hrec n t u.val le_rfl
  unfold coordSampler AC0Circ.eval
  dsimp only
  change (WireRef.gate (2 ^ t) true).eval (appendVec x ρ)
    (evalGates (appendVec x ρ) (andGates ++ [topOr]) []) = _
  rw [evalGates_append]
  have h1 : ∀ (g : AC0Gate (n + t)) (acc : List Bool),
      evalGates (appendVec x ρ) [g] acc = acc ++ [g.eval (appendVec x ρ) acc] := fun _ _ => rfl
  rw [h1]
  simp only [WireRef.eval, ↓reduceIte, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (le_of_eq hlen), hlen, Nat.sub_self, List.getElem?_cons_zero,
    Option.getD_some, topOr, AC0Gate.eval, List.any_map, Function.comp_def]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨u, _, hu⟩
    have hu_lt : u.val < andGates.length := by simp [andGates]
    have hpref : (evalGates (appendVec x ρ) andGates []).getD u.val false =
        (andGates[u.val]'hu_lt).eval (appendVec x ρ) (evalGates (appendVec x ρ) (andGates.take u.val) []) := by
      simpa using evalGates_getD_eq (appendVec x ρ) andGates [] hu_lt
    have hgate_eq : (andGates[u.val]'hu_lt) =
        AC0Gate.andGate (.input ⟨u.val % n, by have := Nat.mod_lt u.val hn; omega⟩ true ::
          eqCodeRefsFrom (n + t) n t u.val le_rfl) := by
      simp [andGates]
    have hlt_all : u.val < (evalGates (appendVec x ρ) andGates []).length := by rw [hlen]; exact u.isLt
    have hu' : (evalGates (appendVec x ρ) andGates []).getD u.val false = true := by
      simpa [WireRef.eval, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hlt_all] using hu
    rw [hpref, hgate_eq] at hu'
    simp only [AC0Gate.eval, List.all_cons, Bool.and_eq_true, hcode_zero] at hu'
    have hbv : bitsVal ρ = u.val := (heq_code u).mp hu'.2
    have hxin : (appendVec x ρ) ⟨u.val % n, by have := Nat.mod_lt u.val hn; omega⟩ = true := by
      simpa [WireRef.eval] using hu'.1
    have hlt_n : u.val % n < n := Nat.mod_lt _ hn
    have hx_eq : (appendVec x ρ) ⟨u.val % n, by omega⟩ = x ⟨u.val % n, hlt_n⟩ :=
      appendVec_left x ρ ⟨u.val % n, hlt_n⟩
    rw [hx_eq] at hxin
    simpa [hbv] using hxin
  · intro hxtrue
    let u₀ : Fin (2 ^ t) := ⟨bitsVal ρ, bitsVal_lt ρ⟩
    refine ⟨u₀, List.mem_finRange u₀, ?_⟩
    have hu_lt : u₀.val < andGates.length := by simp [andGates, u₀, bitsVal_lt]
    have hpref : (evalGates (appendVec x ρ) andGates []).getD u₀.val false =
        (andGates[u₀.val]'hu_lt).eval (appendVec x ρ)
          (evalGates (appendVec x ρ) (andGates.take u₀.val) []) := by
      simpa using evalGates_getD_eq (appendVec x ρ) andGates [] hu_lt
    have hgate_eq : (andGates[u₀.val]'hu_lt) =
        AC0Gate.andGate (.input ⟨u₀.val % n, by have := Nat.mod_lt u₀.val hn; omega⟩ true ::
          eqCodeRefsFrom (n + t) n t u₀.val le_rfl) := by
      simp [andGates]
    have hlt_all : u₀.val < (evalGates (appendVec x ρ) andGates []).length := by
      rw [hlen]; exact u₀.isLt
    have hbv : bitsVal ρ = u₀.val := rfl
    have hc : (eqCodeRefsFrom (n + t) n t u₀.val le_rfl).all
        (WireRef.eval (appendVec x ρ) []) = true := (heq_code u₀).mpr hbv
    have hxin : WireRef.eval (appendVec x ρ)
        (evalGates (appendVec x ρ) (andGates.take u₀.val) [])
        (.input ⟨u₀.val % n, by have := Nat.mod_lt u₀.val hn; omega⟩ true) = true := by
      have hlt_n : u₀.val % n < n := Nat.mod_lt _ hn
      simp only [WireRef.eval, ↓reduceIte]
      rw [show (⟨u₀.val % n, by omega⟩ : Fin (n + t)) = ⟨(⟨u₀.val % n, hlt_n⟩ : Fin n).val, by omega⟩ from rfl,
        appendVec_left]
      exact hxtrue
    have hget_true : (evalGates (appendVec x ρ) andGates []).getD u₀.val false = true := by
      rw [hpref, hgate_eq]
      simp only [AC0Gate.eval, List.all_cons, Bool.and_eq_true, hcode_zero]
      exact ⟨hxin, hc⟩
    simpa [WireRef.eval, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_all] using hget_true

/-- Exact lower and upper `accProb` bounds for `coordSampler` against `wtVec x / n`. -/
theorem accProb_coordSampler_bounds (n t : Nat) (hn : 1 ≤ n) (x : Fin n → Bool) :
    ((wtVec x : ℚ) / (n : ℚ)) - (n : ℚ) / (2 ^ t : ℚ) ≤ accProb (coordSampler n t hn) x ∧
    accProb (coordSampler n t hn) x ≤ ((wtVec x : ℚ) / (n : ℚ)) + (n : ℚ) / (2 ^ t : ℚ) := by
  let q := 2 ^ t / n
  let rem := 2 ^ t % n
  have hdiv_eq : q * n + rem = 2 ^ t := by
    have := Nat.div_add_mod (2 ^ t) n
    rw [Nat.mul_comm] at this
    exact this
  have hrem_lt : rem < n := Nat.mod_lt _ hn
  let S_true := Finset.univ.filter (fun i : Fin n => x i = true)
  let U_true := Finset.univ.filter (fun u : Fin (2 ^ t) => x ⟨u.val % n, Nat.mod_lt _ hn⟩ = true)
  have hcard_eq : (Finset.univ.filter (fun ρ : Fin t → Bool =>
      (coordSampler n t hn).eval (appendVec x ρ) = true)).card = U_true.card := by
    refine Finset.card_bij (fun ρ _ => bitsEquiv t ρ) ?_ ?_ ?_
    · intro ρ hρ
      have hρ' := (Finset.mem_filter.mp hρ).2
      rw [coordSampler_eval] at hρ'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ'⟩
    · intro ρ₁ _ ρ₂ _ heq
      exact (bitsEquiv t).injective heq
    · intro u hu
      have hu' := (Finset.mem_filter.mp hu).2
      refine ⟨(bitsEquiv t).symm u, ?_, (bitsEquiv t).apply_symm_apply u⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [coordSampler_eval]
      have hbv : bitsVal ((bitsEquiv t).symm u) = u.val := by
        simpa [bitsEquiv] using bitsVal_ofNatBits u.isLt
      simpa [hbv] using hu'
  have hlow_card : q * S_true.card ≤ U_true.card := by
    rw [← Finset.card_fin q, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn
      (fun p => ⟨p.1.val * n + p.2.val, by
        calc p.1.val * n + p.2.val < p.1.val * n + n := Nat.add_lt_add_left p.2.isLt _
          _ = (p.1.val + 1) * n := (Nat.succ_mul p.1.val n).symm
          _ ≤ q * n := Nat.mul_le_mul_right n p.1.isLt
          _ ≤ 2 ^ t := by omega⟩) ?_ ?_
    · intro p hp
      obtain ⟨_, hp2⟩ := Finset.mem_coe.mp hp |> Finset.mem_product.mp
      have hxp := (Finset.mem_filter.mp hp2).2
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hmod : (p.1.val * n + p.2.val) % n = p.2.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
      simpa [Fin.ext_iff, hmod] using hxp
    · intro p₁ _ p₂ _ heq
      have hval : p₁.1.val * n + p₁.2.val = p₂.1.val * n + p₂.2.val := congrArg Fin.val heq
      have h1 : p₁.1.val = p₂.1.val := by
        have hd1 : (p₁.1.val * n + p₁.2.val) / n = p₁.1.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt p₁.2.isLt, Nat.add_zero]
        have hd2 : (p₂.1.val * n + p₂.2.val) / n = p₂.1.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt p₂.2.isLt, Nat.add_zero]
        rw [← hd1, ← hd2, hval]
      have h2 : p₁.2.val = p₂.2.val := by
        have hm1 : (p₁.1.val * n + p₁.2.val) % n = p₁.2.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p₁.2.isLt]
        have hm2 : (p₂.1.val * n + p₂.2.val) % n = p₂.2.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p₂.2.isLt]
        rw [← hm1, ← hm2, hval]
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hup_card : U_true.card ≤ (q + 1) * S_true.card := by
    rw [← Finset.card_fin (q + 1), ← Finset.card_product]
    refine Finset.card_le_card_of_injOn
      (fun u => (⟨u.val / n, (Nat.div_lt_iff_lt_mul hn).mpr (by
        have hu := u.isLt
        rw [Nat.succ_mul]; omega)⟩,
        ⟨u.val % n, Nat.mod_lt _ hn⟩)) ?_ ?_
    · intro u hu
      have hu' := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
      rw [Finset.mem_coe, Finset.mem_product]
      exact ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩⟩
    · intro u₁ _ u₂ _ heq
      obtain ⟨hdiv, hmod⟩ := Prod.ext_iff.mp heq
      have hdv : u₁.val / n = u₂.val / n := congrArg Fin.val hdiv
      have hmv : u₁.val % n = u₂.val % n := congrArg Fin.val hmod
      apply Fin.ext
      have e1 := Nat.div_add_mod u₁.val n
      have e2 := Nat.div_add_mod u₂.val n
      rw [← e1, ← e2, hdv, hmv]
  have hw_le : S_true.card ≤ n := by
    calc S_true.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := Finset.card_fin n
  have h2t_pos : (0 : ℚ) < (2 ^ t : ℚ) := by positivity
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
  have hq_div : (q : ℚ) * (n : ℚ) + (rem : ℚ) = (2 ^ t : ℚ) := by exact_mod_cast hdiv_eq
  have hrem_q : (rem : ℚ) < (n : ℚ) := by exact_mod_cast hrem_lt
  have hw_q : (wtVec x : ℚ) ≤ (n : ℚ) := by exact_mod_cast hw_le
  have hw_nn : (0 : ℚ) ≤ (wtVec x : ℚ) := Nat.cast_nonneg _
  have hlow_q : (q : ℚ) * (wtVec x : ℚ) ≤ (U_true.card : ℚ) := by
    exact_mod_cast hlow_card
  have hup_q : (U_true.card : ℚ) ≤ (q : ℚ) * (wtVec x : ℚ) + (wtVec x : ℚ) := by
    have : U_true.card ≤ q * S_true.card + S_true.card := by
      simpa [Nat.add_mul, Nat.one_mul] using hup_card
    exact_mod_cast this
  unfold accProb
  rw [hcard_eq]
  constructor
  · have hmul : ((wtVec x : ℚ) / (n : ℚ)) * (2 ^ t : ℚ) - (n : ℚ) ≤ (U_true.card : ℚ) := by
      have h1 : (q : ℚ) * (n : ℚ) = (2 ^ t : ℚ) - (rem : ℚ) := by linarith
      have h2 : ((wtVec x : ℚ) / (n : ℚ)) * (n : ℚ) = (wtVec x : ℚ) := by
        field_simp [hn_pos.ne']
      have h3 : (q : ℚ) * (wtVec x : ℚ) =
          ((2 ^ t : ℚ) - (rem : ℚ)) * ((wtVec x : ℚ) / (n : ℚ)) := by
        calc (q : ℚ) * (wtVec x : ℚ)
            = ((q : ℚ) * (n : ℚ)) * ((wtVec x : ℚ) / (n : ℚ)) := by
                field_simp [hn_pos.ne']
          _ = ((2 ^ t : ℚ) - (rem : ℚ)) * ((wtVec x : ℚ) / (n : ℚ)) := by rw [h1]
      have h4 : (rem : ℚ) * ((wtVec x : ℚ) / (n : ℚ)) ≤ (n : ℚ) := by
        have hfrac_le1 : (wtVec x : ℚ) / (n : ℚ) ≤ 1 := (div_le_one hn_pos).mpr hw_q
        have hrem_nn : (0 : ℚ) ≤ (rem : ℚ) := Nat.cast_nonneg _
        nlinarith
      linarith
    have hmul_div : (wtVec x : ℚ) / (n : ℚ) - (n : ℚ) / (2 ^ t : ℚ) =
        (((wtVec x : ℚ) / (n : ℚ)) * (2 ^ t : ℚ) - (n : ℚ)) / (2 ^ t : ℚ) := by
      field_simp [h2t_pos.ne']
    rw [hmul_div]
    exact div_le_div_of_nonneg_right hmul h2t_pos.le
  · have hmul : (U_true.card : ℚ) ≤ ((wtVec x : ℚ) / (n : ℚ)) * (2 ^ t : ℚ) + (n : ℚ) := by
      have h1 : (q : ℚ) * (n : ℚ) ≤ (2 ^ t : ℚ) := by
        have : (0 : ℚ) ≤ (rem : ℚ) := Nat.cast_nonneg _; linarith
      have h2 : (q : ℚ) * (wtVec x : ℚ) ≤ ((wtVec x : ℚ) / (n : ℚ)) * (2 ^ t : ℚ) := by
        have hfrac_nn : 0 ≤ (wtVec x : ℚ) / (n : ℚ) := by positivity
        calc (q : ℚ) * (wtVec x : ℚ)
            = ((q : ℚ) * (n : ℚ)) * ((wtVec x : ℚ) / (n : ℚ)) := by
                field_simp [hn_pos.ne']
          _ ≤ (2 ^ t : ℚ) * ((wtVec x : ℚ) / (n : ℚ)) :=
              mul_le_mul_of_nonneg_right h1 hfrac_nn
          _ = ((wtVec x : ℚ) / (n : ℚ)) * (2 ^ t : ℚ) := by ring
      linarith
    have hmul_div : (wtVec x : ℚ) / (n : ℚ) + (n : ℚ) / (2 ^ t : ℚ) =
        (((wtVec x : ℚ) / (n : ℚ)) * (2 ^ t : ℚ) + (n : ℚ)) / (2 ^ t : ℚ) := by
      field_simp [h2t_pos.ne']
    rw [hmul_div]
    exact div_le_div_of_nonneg_right hmul h2t_pos.le

/-- **Flagship Theorem 2 — Approximate Majority in `AC⁰` (`abo84_approx_majority_in_ac0`):**
For every constant promise gap `0 < γ` (`γ ≤ 1/2`), there exist an explicit constant `A ≥ 1` and
a deterministic family of well-formed `AC0Circ n` circuits of constant depth `≤ 7` and polynomial
size `≤ A · (n + 2)^5` that accepts every `n`-bit input (`n ≥ 1`) with `wt(x) ≥ (1/2 + γ) n` and
rejects every input with `wt(x) ≤ (1/2 - γ) n`. -/
theorem abo84_approx_majority_in_ac0 {γ : ℚ} (hγ0 : 0 < γ) (hγ1 : γ ≤ (1 : ℚ) / 2) :
    ∃ A : Nat, 1 ≤ A ∧
      ∀ (n : Nat), 1 ≤ n →
        ∃ C : AC0Circ n,
          C.WellFormed ∧ C.depth ≤ 7 ∧ C.size ≤ A * (n + 2) ^ 5 ∧
          (∀ x : Fin n → Bool, HasMajorFraction γ x → C.eval x = true) ∧
          (∀ x : Fin n → Bool, HasMinorFraction γ x → C.eval x = false) := by
  let K := ratFloor (2 / γ) + 1
  let k_sh := ratFloor (14 / γ) + 1
  let a_max := ratFloor (7 / (2 * (1 / 2) ^ k_sh)) + 2
  refine ⟨2048 * (a_max * k_sh * (2 * K + 1) + a_max + 2) + 1, by omega, fun n hn => ?_⟩
  let t := Nat.log2 (n * K) + 1
  have hK_pos : 1 ≤ K := by omega
  have hnK_pos : 1 ≤ n * K := Nat.mul_pos hn hK_pos
  have h2t_gt : n * K < 2 ^ t := Nat.lt_log2_self
  have h2t_le : 2 ^ t ≤ 2 * (n * K) := by
    have hlog := Nat.log2_self_le (n := n * K) (by omega)
    dsimp only [t]
    rw [Nat.pow_succ, Nat.mul_two]
    omega
  have hn_div_le : (n : ℚ) / (2 ^ t : ℚ) ≤ γ / 2 := by
    have h2t_pos : (0 : ℚ) < (2 ^ t : ℚ) := by positivity
    have hK_gt : 2 / γ < (K : ℚ) := by
      have := (ratFloor_spec (x := 2 / γ) (by positivity)).2
      dsimp only [K]; push_cast; linarith
    have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
    have h1 : (n : ℚ) * (2 / γ) < (2 ^ t : ℚ) := by
      have h2t_q : ((n * K : Nat) : ℚ) < (2 ^ t : ℚ) := by exact_mod_cast h2t_gt
      push_cast at h2t_q
      nlinarith
    rw [div_le_div_iff₀ h2t_pos (by norm_num)]
    have h2 : 2 * (n : ℚ) < γ * (2 ^ t : ℚ) := by
      have := mul_lt_mul_of_pos_left h1 hγ0
      have heq : γ * ((n : ℚ) * (2 / γ)) = 2 * (n : ℚ) := by
        field_simp [hγ0.ne']
      linarith
    linarith
  let S := coordSampler n t hn
  have hS_wf : S.WellFormed := coordSampler_wellFormed n t hn
  have herr_S : PromiseTwoSidedErr S (HasMajorFraction γ) (HasMinorFraction γ)
      ((1 : ℚ) / 2 - γ / 2) ((1 : ℚ) / 2 + γ / 2) := by
    intro x
    obtain ⟨hlow, hup⟩ := accProb_coordSampler_bounds n t hn x
    have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
    constructor
    · intro hmaj
      unfold HasMajorFraction at hmaj
      have hdiv : (1 : ℚ) / 2 + γ ≤ (wtVec x : ℚ) / (n : ℚ) :=
        (le_div_iff₀ hn_pos).mpr hmaj
      linarith
    · intro hmin
      unfold HasMinorFraction at hmin
      have hdiv : (wtVec x : ℚ) / (n : ℚ) ≤ (1 : ℚ) / 2 - γ :=
        (div_le_iff₀ hn_pos).mpr hmin
      linarith
  have hp0_nn : 0 ≤ (1 : ℚ) / 2 - γ / 2 := by linarith
  have hp1_le : (1 : ℚ) / 2 + γ / 2 ≤ 1 := by linarith
  have hgap : γ ≤ ((1 : ℚ) / 2 + γ / 2) - ((1 : ℚ) / 2 - γ / 2) := by linarith
  obtain ⟨hamp_wf, hamp_dep, hamp_sz, hamp_err⟩ :=
    abo84_const_gap_amplification hS_wf hp0_nn hp1_le hγ0 hgap herr_S (n + 1)
  have hdisj : ∀ x : Fin n → Bool, ¬ (HasMajorFraction γ x ∧ HasMinorFraction γ x) := by
    intro x ⟨hmaj, hmin⟩
    have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
    unfold HasMajorFraction at hmaj
    unfold HasMinorFraction at hmin
    nlinarith
  have hp0_lt : (1 : ℚ) / 2 ^ (n + 1) < (1 : ℚ) / 2 ^ n := two_pow_n1_lt_two_pow_n n
  have hp1_gt : 1 - (1 : ℚ) / 2 ^ n < 1 - (1 : ℚ) / 2 ^ (n + 1) := by linarith
  obtain ⟨ρ, hD_wf, hD_dep, hD_sz, hD_yes, hD_no⟩ :=
    abo84_derandomize_promise hamp_wf hdisj hp0_lt hp1_gt hamp_err
  refine ⟨_, hD_wf, ?_, ?_, hD_yes, hD_no⟩
  · rw [hD_dep]
    exact le_trans hamp_dep (Nat.add_le_add_right (coordSampler_depth_le n t hn) 5)
  · have hp1_ge_half : (1 : ℚ) / 2 ≤ (1 : ℚ) / 2 + γ / 2 := by linarith
    have ha_le : (if (1 : ℚ) / 2 ≤ ((1 : ℚ) / 2 + γ / 2) ^ k_sh then 2
        else ratFloor (7 / (2 * ((1 : ℚ) / 2 + γ / 2) ^ k_sh))) ≤ a_max := by
      dsimp only [a_max]
      split_ifs with hh
      · omega
      · have hpow_ge : ((1 : ℚ) / 2) ^ k_sh ≤ ((1 : ℚ) / 2 + γ / 2) ^ k_sh :=
          pow_le_pow_left₀ (by norm_num) hp1_ge_half k_sh
        have hdiv_le : 7 / (2 * ((1 : ℚ) / 2 + γ / 2) ^ k_sh) ≤
            7 / (2 * ((1 : ℚ) / 2) ^ k_sh) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        have hfl1 := (ratFloor_spec (x := 7 / (2 * ((1 : ℚ) / 2 + γ / 2) ^ k_sh)) (by positivity)).1
        have hfl2 := (ratFloor_spec (x := 7 / (2 * ((1 : ℚ) / 2) ^ k_sh)) (by positivity)).2
        have hq : ((ratFloor (7 / (2 * ((1 : ℚ) / 2 + γ / 2) ^ k_sh)) : Nat) : ℚ) <
            ((ratFloor (7 / (2 * ((1 : ℚ) / 2) ^ k_sh)) + 1 : Nat) : ℚ) := by
          push_cast; linarith
        have hnat : ratFloor (7 / (2 * ((1 : ℚ) / 2 + γ / 2) ^ k_sh)) <
            ratFloor (7 / (2 * ((1 : ℚ) / 2) ^ k_sh)) + 1 := by exact_mod_cast hq
        omega
    have hS_sz : S.size ≤ (2 * K + 1) * (n + 2) := by
      dsimp only [S]
      rw [coordSampler_size]
      nlinarith
    have h1_sz : (gapShiftToThreeQuarters γ ((1 : ℚ) / 2 + γ / 2) S).size ≤
        a_max * (k_sh * ((2 * K + 1) * (n + 2)) + 1) + 1 := by
      have hgs := (gapShiftToThreeQuarters_spec hS_wf hp0_nn hp1_le hγ0 hgap herr_S).2.2.1
      dsimp only at hgs
      rw [hgs]
      exact Nat.add_le_add_right
        (Nat.mul_le_mul ha_le (Nat.add_le_add_right (Nat.mul_le_mul_left _ hS_sz) 1)) 1
    rw [hD_sz]
    have hn2 : 1 ≤ n + 2 := by omega
    have hinner : a_max * (k_sh * ((2 * K + 1) * (n + 2)) + 1) + 2 ≤
        (a_max * k_sh * (2 * K + 1) + a_max + 2) * (n + 2) := by
      have heq : a_max * (k_sh * ((2 * K + 1) * (n + 2)) + 1) + 2 =
          (a_max * k_sh * (2 * K + 1)) * (n + 2) + a_max + 2 := by ring
      rw [heq]
      nlinarith
    calc (ampThreeQuarter (n + 1) (gapShiftToThreeQuarters γ ((1 : ℚ) / 2 + γ / 2) S)).size
        ≤ 2048 * (n + 1 + 1) ^ 4 *
            ((gapShiftToThreeQuarters γ ((1 : ℚ) / 2 + γ / 2) S).size + 1) := hamp_sz
      _ ≤ 2048 * (n + 2) ^ 4 *
            ((a_max * k_sh * (2 * K + 1) + a_max + 2) * (n + 2)) := by
          rw [show n + 1 + 1 = n + 2 by omega]
          exact Nat.mul_le_mul_left _ (le_trans (Nat.add_le_add_right h1_sz 1) hinner)
      _ = (2048 * (a_max * k_sh * (2 * K + 1) + a_max + 2)) * (n + 2) ^ 5 := by
          rw [Nat.pow_succ]; ring
      _ ≤ (2048 * (a_max * k_sh * (2 * K + 1) + a_max + 2) + 1) * (n + 2) ^ 5 :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)

end ApproxMajority

/-! ## Section 3: Polylogarithmic / `O(log n)` Thresholds in `AC⁰` (`abo84_polylog_threshold_in_ac0`) -/

section PolylogThreshold

/-- Exact `k`-threshold Boolean function on bitstrings: `true` iff `wtWord w ≥ k`. -/
def thresholdWord (k : Nat) (w : Word) : Bool :=
  decide (k ≤ wtWord w)

/-- Depth-2 `ProbAC0 n (n * t)` circuit outputting `⋁_{i < n} (x_i ∧ ρ_{i} = 0^t)`. -/
def threshSampler (n t : Nat) : ProbAC0 n (n * t) :=
  let andGates := (List.finRange n).map fun i : Fin n =>
    let coinZeros := (List.finRange t).map fun u : Fin t =>
      WireRef.input ⟨n + (i.val * t + u.val), by
        have hm : i.val * t + u.val < n * t := by
          calc i.val * t + u.val < i.val * t + t := Nat.add_lt_add_left u.isLt _
            _ = (i.val + 1) * t := (Nat.succ_mul i.val t).symm
            _ ≤ n * t := Nat.mul_le_mul_right t i.isLt
        omega⟩ false
    AC0Gate.andGate (.input ⟨i.val, by omega⟩ true :: coinZeros)
  let topOr := AC0Gate.orGate ((List.finRange n).map fun i : Fin n => WireRef.gate i.val true)
  ⟨andGates ++ [topOr], .gate n true⟩

/-- `threshSampler n t` is well-formed. -/
theorem threshSampler_wellFormed (n t : Nat) : (threshSampler n t).WellFormed := by
  unfold threshSampler
  dsimp only
  refine ⟨by simp [WireRef.valid], fun ⟨i, hi⟩ => ?_⟩
  simp only [List.length_append, List.length_map, List.length_finRange, List.length_singleton] at hi
  by_cases hlt : i < n
  · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_finRange]
    simp [AC0Gate.valid, WireRef.valid, List.all_map, Function.comp_def]
  · have hieq : i = n := by omega
    subst hieq
    rw [List.getElem_append_right (by simp)]
    simp [AC0Gate.valid, WireRef.valid, List.all_map, Function.comp_def, List.mem_finRange]

/-- Gate count of `threshSampler n t` equals `n + 1`. -/
theorem threshSampler_size (n t : Nat) : (threshSampler n t).size = n + 1 := by
  simp [threshSampler, AC0Circ.size]

/-- Depth of `threshSampler n t` is at most `2`. -/
theorem threshSampler_depth_le (n t : Nat) : (threshSampler n t).depth ≤ 2 := by
  let andGates : List (AC0Gate (n + n * t)) := (List.finRange n).map fun i : Fin n =>
    let coinZeros := (List.finRange t).map fun u : Fin t =>
      WireRef.input ⟨n + (i.val * t + u.val), by
        have hm : i.val * t + u.val < n * t := by
          calc i.val * t + u.val < i.val * t + t := Nat.add_lt_add_left u.isLt _
            _ = (i.val + 1) * t := (Nat.succ_mul i.val t).symm
            _ ≤ n * t := Nat.mul_le_mul_right t i.isLt
        omega⟩ false
    AC0Gate.andGate (.input ⟨i.val, by omega⟩ true :: coinZeros)
  let topOr : AC0Gate (n + n * t) :=
    AC0Gate.orGate ((List.finRange n).map fun i : Fin n => WireRef.gate i.val true)
  have hand_dep : ∀ g ∈ andGates, ∀ ds : List Nat, g.depthOf ds ≤ 1 := by
    intro g hg ds
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    apply AC0Gate.depthOf_le_succ_of_forall
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr2
    · exact Nat.zero_le _
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hr2
      exact Nat.zero_le _
  have hds_step : ∀ (gs : List (AC0Gate (n + n * t))) (prev : List Nat),
      (∀ x ∈ prev, x ≤ 1) → (∀ g ∈ gs, ∀ ds, g.depthOf ds ≤ 1) →
      ∀ x ∈ gateDepthsFrom gs prev, x ≤ 1 := by
    intro gs
    induction gs with
    | nil => intro prev hp _ x hx; exact hp x hx
    | cons g gs ih =>
        intro prev hp hgs x hx
        unfold gateDepthsFrom at hx
        rw [List.foldl_cons] at hx
        have hg1 : g.depthOf prev ≤ 1 := hgs g List.mem_cons_self prev
        have hnext : ∀ y ∈ prev ++ [g.depthOf prev], y ≤ 1 := by
          intro y hy
          rcases List.mem_append.mp hy with hyp | hys
          · exact hp y hyp
          · simp only [List.mem_singleton] at hys; rw [hys]; exact hg1
        exact ih (prev ++ [g.depthOf prev]) hnext
          (fun g' hg' ds => hgs g' (List.mem_cons_of_mem g hg') ds) x hx
  have h1 : ∀ x ∈ gateDepths andGates, x ≤ 1 :=
    hds_step andGates [] (fun _ h => absurd h List.not_mem_nil) hand_dep
  unfold threshSampler AC0Circ.depth gateDepths
  dsimp only
  rw [gateDepthsFrom_append]
  have htop : topOr.depthOf (gateDepthsFrom andGates []) ≤ 2 := by
    apply AC0Gate.depthOf_le_succ_of_forall
    intro r hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    simp only [WireRef.depthOf]
    by_cases hlt : i.val < (gateDepthsFrom andGates []).length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact h1 _ (List.getElem_mem hlt)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none]
      exact Nat.zero_le 1
  have hsingle : ∀ (g : AC0Gate (n + n * t)) (ds : List Nat),
      gateDepthsFrom [g] ds = ds ++ [g.depthOf ds] := fun _ _ => rfl
  rw [hsingle]
  apply foldl_max_le_of_forall (Nat.zero_le 2)
  intro x hx
  rcases List.mem_append.mp hx with hxa | hxt
  · exact le_trans (h1 x hxa) (Nat.le_succ 1)
  · simp only [List.mem_singleton] at hxt; rw [hxt]; exact htop

/-- Exact evaluation of `threshSampler n t`: accepts iff some `i` has `x i = true` and all coins
in block `i` are `false`. -/
theorem threshSampler_eval_iff (n t : Nat) (x : Fin n → Bool) (ρ : Fin (n * t) → Bool) :
    (threshSampler n t).eval (appendVec x ρ) = true ↔
      ∃ i : Fin n, x i = true ∧ ∀ u : Fin t, blockEquiv n t ρ i u = false := by
  let andGates : List (AC0Gate (n + n * t)) := (List.finRange n).map fun i : Fin n =>
    let coinZeros := (List.finRange t).map fun u : Fin t =>
      WireRef.input ⟨n + (i.val * t + u.val), by
        have hm : i.val * t + u.val < n * t := by
          calc i.val * t + u.val < i.val * t + t := Nat.add_lt_add_left u.isLt _
            _ = (i.val + 1) * t := (Nat.succ_mul i.val t).symm
            _ ≤ n * t := Nat.mul_le_mul_right t i.isLt
        omega⟩ false
    AC0Gate.andGate (.input ⟨i.val, by omega⟩ true :: coinZeros)
  have hlen : (evalGates (appendVec x ρ) andGates []).length = n := by
    rw [evalGates_length, List.length_nil, Nat.zero_add]; simp [andGates]
  have hgate_eval : ∀ (i : Fin n) (prev : List Bool),
      (AC0Gate.andGate (.input ⟨i.val, by omega⟩ true ::
        (List.finRange t).map fun u : Fin t =>
          WireRef.input ⟨n + (i.val * t + u.val), by
            have hm : i.val * t + u.val < n * t := by
              calc i.val * t + u.val < i.val * t + t := Nat.add_lt_add_left u.isLt _
                _ = (i.val + 1) * t := (Nat.succ_mul i.val t).symm
                _ ≤ n * t := Nat.mul_le_mul_right t i.isLt
            omega⟩ false)).eval (appendVec x ρ) prev = true ↔
      x i = true ∧ ∀ u : Fin t, blockEquiv n t ρ i u = false := by
    intro i prev
    simp only [AC0Gate.eval, List.all_cons, List.all_map, Bool.and_eq_true, List.all_eq_true,
      Function.comp_def, List.mem_finRange, true_implies]
    constructor
    · rintro ⟨hx, hu⟩
      refine ⟨by simpa [WireRef.eval, appendVec_left] using hx, fun u => ?_⟩
      have huu := hu u
      have hnot : ¬ (n + (i.val * t + u.val) < n) := by omega
      simp only [WireRef.eval, Bool.false_eq_true, ↓reduceIte, appendVec, hnot,
        Bool.not_eq_true'] at huu
      simpa [blockEquiv] using huu
    · rintro ⟨hx, hu⟩
      refine ⟨by simpa [WireRef.eval, appendVec_left] using hx, fun u => ?_⟩
      have huu := hu u
      have hnot : ¬ (n + (i.val * t + u.val) < n) := by omega
      simp only [WireRef.eval, Bool.false_eq_true, ↓reduceIte, appendVec, hnot,
        Bool.not_eq_true']
      simpa [blockEquiv] using huu
  unfold threshSampler AC0Circ.eval
  dsimp only
  let topOr : AC0Gate (n + n * t) :=
    AC0Gate.orGate ((List.finRange n).map fun i : Fin n => WireRef.gate i.val true)
  change (WireRef.gate n true).eval (appendVec x ρ)
    (evalGates (appendVec x ρ) (andGates ++ [topOr]) []) = true ↔ _
  rw [evalGates_append]
  have h1 : ∀ (g : AC0Gate (n + n * t)) (acc : List Bool),
      evalGates (appendVec x ρ) [g] acc = acc ++ [g.eval (appendVec x ρ) acc] := fun _ _ => rfl
  rw [h1]
  simp only [WireRef.eval, ↓reduceIte, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (le_of_eq hlen), hlen, Nat.sub_self, List.getElem?_cons_zero,
    Option.getD_some, topOr, AC0Gate.eval, List.any_map, Function.comp_def]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, _, hi⟩
    have hi_lt : i.val < andGates.length := by simp [andGates]
    have hpref := evalGates_getD_eq (appendVec x ρ) andGates [] hi_lt
    simp only [List.length_nil, Nat.zero_add] at hpref
    have hlt_all : i.val < (evalGates (appendVec x ρ) andGates []).length := by rw [hlen]; exact i.isLt
    have hi' : (evalGates (appendVec x ρ) andGates []).getD i.val false = true := by
      simpa [WireRef.eval, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_all] using hi
    rw [hpref] at hi'
    have hgate_eq : andGates[i.val]'hi_lt = AC0Gate.andGate (.input ⟨i.val, by omega⟩ true ::
        (List.finRange t).map fun u : Fin t =>
          WireRef.input ⟨n + (i.val * t + u.val), by
            have hm : i.val * t + u.val < n * t := by
              calc i.val * t + u.val < i.val * t + t := Nat.add_lt_add_left u.isLt _
                _ = (i.val + 1) * t := (Nat.succ_mul i.val t).symm
                _ ≤ n * t := Nat.mul_le_mul_right t i.isLt
            omega⟩ false) := by simp [andGates]
    rw [hgate_eq] at hi'
    exact ⟨i, (hgate_eval i _).mp hi'⟩
  · rintro ⟨i, hi_ev⟩
    refine ⟨i, List.mem_finRange i, ?_⟩
    have hi_lt : i.val < andGates.length := by simp [andGates]
    have hpref := evalGates_getD_eq (appendVec x ρ) andGates [] hi_lt
    simp only [List.length_nil, Nat.zero_add] at hpref
    have hlt_all : i.val < (evalGates (appendVec x ρ) andGates []).length := by rw [hlen]; exact i.isLt
    have hgate_eq : andGates[i.val]'hi_lt = AC0Gate.andGate (.input ⟨i.val, by omega⟩ true ::
        (List.finRange t).map fun u : Fin t =>
          WireRef.input ⟨n + (i.val * t + u.val), by
            have hm : i.val * t + u.val < n * t := by
              calc i.val * t + u.val < i.val * t + t := Nat.add_lt_add_left u.isLt _
                _ = (i.val + 1) * t := (Nat.succ_mul i.val t).symm
                _ ≤ n * t := Nat.mul_le_mul_right t i.isLt
            omega⟩ false) := by simp [andGates]
    have htrue : (evalGates (appendVec x ρ) andGates []).getD i.val false = true := by
      rw [hpref, hgate_eq]
      exact (hgate_eval i _).mpr hi_ev
    simpa [WireRef.eval, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_all] using htrue

private theorem card_filter_forall_fin_dep {α : Type} [Fintype α] [DecidableEq α] :
    ∀ (k : Nat) (P : Fin k → α → Bool),
      (Finset.univ.filter (fun b : Fin k → α => ∀ j : Fin k, P j (b j) = true)).card =
        ∏ j : Fin k, (Finset.univ.filter (fun a : α => P j a = true)).card
  | 0, _ => by
      simp
  | k + 1, P => by
      let S := Finset.univ.filter (fun a : α => P 0 a = true)
      let T := Finset.univ.filter (fun b : Fin k → α => ∀ j : Fin k, P j.succ (b j) = true)
      have hcard :
          (Finset.univ.filter (fun b : Fin (k + 1) → α => ∀ j : Fin (k + 1), P j (b j) = true)).card =
          (S ×ˢ T).card := by
        refine Finset.card_bij
          (fun b _ => (b 0, fun j : Fin k => b j.succ)) ?_ ?_ ?_
        · intro b hb
          have hb' := (Finset.mem_filter.mp hb).2
          rw [Finset.mem_product]
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb' 0⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => hb' j.succ⟩⟩
        · intro b₁ _ b₂ _ heq
          obtain ⟨h0, htail⟩ := Prod.ext_iff.mp heq
          funext j
          refine Fin.cases h0 ?_ j
          intro i
          exact congrFun htail i
        · intro p hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
          refine ⟨Fin.cons p.1 p.2, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun j => Fin.cases ?_ ?_ j⟩
            · exact (Finset.mem_filter.mp hp1).2
            · intro i; exact (Finset.mem_filter.mp hp2).2 i
          · ext <;> simp [Fin.cons]
      rw [hcard, Finset.card_product, card_filter_forall_fin_dep k (fun j => P j.succ),
        Fin.prod_univ_succ]

/-- Exact complement acceptance probability of `threshSampler n t`:
`accProb (threshSampler n t).negate x = (1 - 1 / 2 ^ t) ^ (wtVec x)`. -/
theorem accProb_threshSampler_negate (n t : Nat) (x : Fin n → Bool) :
    accProb (threshSampler n t).negate x = (1 - (1 : ℚ) / (2 ^ t : ℚ)) ^ wtVec x := by
  let P : Fin n → (Fin t → Bool) → Bool :=
    fun i σ => !(x i && decide (∀ u : Fin t, σ u = false))
  have hcard :
      (Finset.univ.filter (fun ρ : Fin (n * t) → Bool =>
        (threshSampler n t).negate.eval (appendVec x ρ) = true)).card =
      (Finset.univ.filter (fun b : Fin n → Fin t → Bool =>
        ∀ i : Fin n, P i (b i) = true)).card := by
    refine Finset.card_bij (fun ρ _ => blockEquiv n t ρ) ?_ ?_ ?_
    · intro ρ hρ
      have hρ' := (Finset.mem_filter.mp hρ).2
      simp only [AC0Circ.negate_eval, Bool.not_eq_true'] at hρ'
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i => ?_⟩
      dsimp only [P]
      by_contra hfalse
      have htrue : (x i && decide (∀ u : Fin t, blockEquiv n t ρ i u = false)) = true := by
        cases hv : (x i && decide (∀ u : Fin t, blockEquiv n t ρ i u = false)) <;> simp_all
      have hand := Bool.and_eq_true_iff.mp htrue
      have hres := (threshSampler_eval_iff n t x ρ).mpr ⟨i, hand.1, of_decide_eq_true hand.2⟩
      rw [hres] at hρ'
      cases hρ'
    · intro ρ₁ _ ρ₂ _ heq
      exact (blockEquiv n t).injective heq
    · intro b hb
      have hb' := (Finset.mem_filter.mp hb).2
      refine ⟨(blockEquiv n t).symm b, ?_, (blockEquiv n t).apply_symm_apply b⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [AC0Circ.negate_eval, Bool.not_eq_true']
      by_contra hnot
      have htrue : (threshSampler n t).eval (appendVec x ((blockEquiv n t).symm b)) = true := by
        cases hv : (threshSampler n t).eval (appendVec x ((blockEquiv n t).symm b)) <;> simp_all
      obtain ⟨i, hxi, hui⟩ := (threshSampler_eval_iff n t x ((blockEquiv n t).symm b)).mp htrue
      rw [(blockEquiv n t).apply_symm_apply b] at hui
      have hbi := hb' i
      simp only [P, hxi, Bool.true_and, decide_eq_true hui, Bool.not_true] at hbi
      cases hbi
  rw [accProb, hcard, card_filter_forall_fin_dep n P]
  have hterm : ∀ i : Fin n,
      ((Finset.univ.filter (fun σ : Fin t → Bool => P i σ = true)).card : ℚ) / (2 ^ t : ℚ) =
      if x i then (1 - (1 : ℚ) / (2 ^ t : ℚ)) else 1 := by
    intro i
    have h2t_pos : (0 : ℚ) < (2 ^ t : ℚ) := by positivity
    cases hxi : x i
    · have hall : Finset.univ.filter (fun σ : Fin t → Bool => P i σ = true) = Finset.univ := by
        ext σ; simp [P, hxi]
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      simp only [Nat.cast_pow, Nat.cast_ofNat, div_self h2t_pos.ne', Bool.false_eq_true, ↓reduceIte]
    · have hall : Finset.univ.filter (fun σ : Fin t → Bool => P i σ = true) =
          Finset.univ \ {fun _ : Fin t => false} := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_singleton, P, hxi, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not,
          not_forall]
        constructor
        · rintro ⟨u, hu⟩ heq
          subst heq
          exact hu rfl
        · intro hne
          by_contra hall0
          push Not at hall0
          exact hne (funext hall0)
      rw [hall, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, Finset.card_singleton]
      have h2t_ge1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      rw [Nat.cast_sub h2t_ge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      simp only [↓reduceIte]
      field_simp [h2t_pos.ne']
  have hprod : ((∏ i : Fin n, (Finset.univ.filter (fun σ : Fin t → Bool => P i σ = true)).card : Nat) : ℚ) /
      (2 ^ (n * t) : ℚ) =
      ∏ i : Fin n, (((Finset.univ.filter (fun σ : Fin t → Bool => P i σ = true)).card : ℚ) /
        (2 ^ t : ℚ)) := by
    have h2nt : (2 : ℚ) ^ (n * t) = ∏ _i : Fin n, (2 : ℚ) ^ t := by
      simp [Finset.prod_const, Fintype.card_fin, ← pow_mul, Nat.mul_comm]
    push_cast
    rw [h2nt, Finset.prod_div_distrib]
  rw [hprod]
  simp only [hterm]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rfl

/-- **Flagship Theorem 3 — `O(log n)` Thresholds in `AC⁰` (`abo84_polylog_threshold_in_ac0`):**
For every constant `c : Nat`, there exist explicit constants `A, E : Nat` (`1 ≤ A`) such that
for ALL `n, k : Nat` with `k ≤ c · log₂(n + 2)` (including any constant `k`), there exists a
deterministic well-formed `AC0Circ n` of depth `≤ 7` and size `≤ A · (n + 2)^E` computing
`thresholdWord k` (`wtWord w ≥ k`) on every `n`-bit word `w`. -/
theorem abo84_polylog_threshold_in_ac0 (c : Nat) :
    ∃ A E : Nat, 1 ≤ A ∧
      ∀ n k : Nat, k ≤ c * Nat.log2 (n + 2) →
        ∃ C : AC0Circ n,
          C.WellFormed ∧ C.depth ≤ 7 ∧ C.size ≤ A * (n + 2) ^ E ∧
          ∀ w ∈ ConstructiveKarpLipton.wordsOfLen n, evalWordCirc C w = thresholdWord k w := by
  refine ⟨2048 * (4 * 2 ^ 14 * (224 * c + 225) + 2) + 2, 112 * c + 12, by omega,
    fun n k hk => ?_⟩
  have hlog_le : Nat.log2 (n + 2) ≤ n + 2 :=
    le_trans (nat_le_two_pow _) (Nat.log2_self_le (by omega))
  have h2log : 2 ^ Nat.log2 (n + 2) ≤ n + 2 := Nat.log2_self_le (by omega)
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨constCirc 0 (decide (k = 0)), constCirc_wellFormed 0 _, by simp,
      by simp, fun w hw => ?_⟩
    have hw0 : w = [] := List.length_eq_zero_iff.mp ((ConstructiveKarpLipton.mem_wordsOfLen_iff 0 w).mp hw)
    subst hw0
    simp [evalWordCirc, thresholdWord, wtWord]
  · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨constCirc n true, constCirc_wellFormed n true, by simp,
        by simp, fun w _ => by simp [evalWordCirc, thresholdWord]⟩
    · by_cases hk1 : k = 1
      · subst hk1
        let C1 : AC0Circ n :=
          ⟨[.orGate ((List.finRange n).map fun i : Fin n => WireRef.input i true)], .gate 0 true⟩
        have hC1_wf : C1.WellFormed :=
          ⟨rfl, fun ⟨i, hi⟩ => by
            have : i = 0 := by simp [C1] at hi; omega
            subst this; simp [C1, AC0Gate.valid, WireRef.valid]⟩
        have hC1_dep : C1.depth ≤ 7 := by
          have h0 : C1.depth ≤ 1 := by
            unfold C1 AC0Circ.depth gateDepths gateDepthsFrom
            simp only [List.foldl_cons, List.foldl_nil, List.nil_append, Nat.zero_max]
            exact AC0Gate.depthOf_le_succ_of_forall [] _ 0 fun r hr => by
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; exact Nat.zero_le _
          omega
        have hC1_sz : C1.size ≤ (2048 * (4 * 2 ^ 14 * (224 * c + 225) + 2) + 2) *
            (n + 2) ^ (112 * c + 12) := by
          have hsz1 : C1.size = 1 := rfl
          have hpow1 : 1 ≤ (n + 2) ^ (112 * c + 12) := Nat.pow_pos (by omega)
          have hc1 : 1 ≤ 2048 * (4 * 2 ^ 14 * (224 * c + 225) + 2) + 2 := by omega
          rw [hsz1]
          exact le_trans (Nat.le_mul_of_pos_left 1 hc1) (Nat.mul_le_mul_left _ hpow1)
        refine ⟨C1, hC1_wf, hC1_dep, hC1_sz, fun w hw => ?_⟩
        have hlen := (ConstructiveKarpLipton.mem_wordsOfLen_iff n w).mp hw
        have hw_eq : wtVec (HardnessVsRandomnessNW.wordToFinVec n w) = wtWord w :=
          wtVec_wordToFinVec hlen
        have hev : C1.eval (HardnessVsRandomnessNW.wordToFinVec n w) = true ↔
            ∃ i : Fin n, HardnessVsRandomnessNW.wordToFinVec n w i = true := by
          simp [C1, AC0Circ.eval, evalGates, WireRef.eval, AC0Gate.eval, List.any_map,
            Function.comp_def]
        have hwt_pos : 1 ≤ wtVec (HardnessVsRandomnessNW.wordToFinVec n w) ↔
            ∃ i : Fin n, HardnessVsRandomnessNW.wordToFinVec n w i = true := by
          unfold wtVec
          rw [Nat.succ_le_iff, Finset.card_pos]
          simp [Finset.Nonempty]
        apply Bool.eq_iff_iff.mpr
        rw [evalWordCirc, hev, ← hwt_pos, hw_eq]
        simp [thresholdWord]
      · have hk2 : 2 ≤ k := by omega
        let t := Nat.log2 (2 * k) + 1
        let q := 2 ^ t
        have hq_gt : 2 * k < q := Nat.lt_log2_self
        have hq_le : q ≤ 4 * k := by
          have hlog := Nat.log2_self_le (n := 2 * k) (by omega)
          dsimp only [q, t]
          rw [Nat.pow_succ, Nat.mul_two]
          omega
        let S := (threshSampler n t).negate
        have hS_wf : S.WellFormed := (threshSampler n t).negate_wellFormed (threshSampler_wellFormed n t)
        let u₀ : ℚ := (1 - (1 : ℚ) / (q : ℚ)) ^ (k - 1)
        let u₁ : ℚ := (1 - (1 : ℚ) / (q : ℚ)) ^ k
        have hq_pos : (0 : ℚ) < (q : ℚ) := by positivity
        have h1q_nn : (0 : ℚ) ≤ 1 - (1 : ℚ) / (q : ℚ) := by
          have : (1 : ℚ) / (q : ℚ) ≤ 1 := by
            rw [div_le_one hq_pos]; exact_mod_cast (show 1 ≤ q by omega)
          linarith
        have h1q_le1 : 1 - (1 : ℚ) / (q : ℚ) ≤ 1 := by
          have : (0 : ℚ) ≤ (1 : ℚ) / (q : ℚ) := by positivity
          linarith
        have hu₁_nn : 0 ≤ u₁ := pow_nonneg h1q_nn k
        have hu₀_le1 : u₀ ≤ 1 := pow_le_one₀ h1q_nn h1q_le1
        have hhalf_u0 : (1 : ℚ) / 2 ≤ u₀ := by
          have hbern := bernoulli_sub_le (x := (1 : ℚ) / (q : ℚ)) (by positivity)
            (by rw [div_le_one hq_pos]; exact_mod_cast (show 1 ≤ q by omega)) (k - 1)
          have hkm : ((k - 1 : Nat) : ℚ) * ((1 : ℚ) / (q : ℚ)) ≤ (1 : ℚ) / 2 := by
            rw [mul_one_div, div_le_div_iff₀ hq_pos (by norm_num)]
            have h2k : (k - 1) * 2 ≤ 1 * q := by omega
            exact_mod_cast h2k
          linarith
        have hgap_q : (1 : ℚ) / ((2 * q : Nat) : ℚ) ≤ u₀ - u₁ := by
          have hk_eq : k = (k - 1) + 1 := by omega
          have hsub : u₀ - u₁ = u₀ * ((1 : ℚ) / (q : ℚ)) := by
            have hu1_eq : u₁ = u₀ * (1 - (1 : ℚ) / (q : ℚ)) := by
              dsimp only [u₀, u₁]
              conv_lhs => rw [hk_eq, pow_succ]
            rw [hu1_eq]
            ring
          rw [hsub]
          have hmul : (1 : ℚ) / 2 * ((1 : ℚ) / (q : ℚ)) ≤ u₀ * ((1 : ℚ) / (q : ℚ)) :=
            mul_le_mul_of_nonneg_right hhalf_u0 (by positivity)
          have heq : (1 : ℚ) / ((2 * q : Nat) : ℚ) = (1 : ℚ) / 2 * ((1 : ℚ) / (q : ℚ)) := by
            push_cast; ring
          linarith
        have herr_S : PromiseTwoSidedErr S (fun x => wtVec x < k) (fun x => k ≤ wtVec x) u₁ u₀ := by
          have hq_cast : (2 : ℚ) ^ t = (q : ℚ) := by simp [q]
          intro x
          dsimp only [S]
          rw [accProb_threshSampler_negate, hq_cast]
          constructor
          · intro hlt
            have hle : wtVec x ≤ k - 1 := by omega
            have heq : (k - 1) = wtVec x + ((k - 1) - wtVec x) := (Nat.add_sub_cancel' hle).symm
            dsimp only [u₀]
            rw [heq, pow_add]
            have hpow1 : (1 - (1 : ℚ) / (q : ℚ)) ^ ((k - 1) - wtVec x) ≤ 1 :=
              pow_le_one₀ h1q_nn h1q_le1
            have hpow_nn : 0 ≤ (1 - (1 : ℚ) / (q : ℚ)) ^ wtVec x := pow_nonneg h1q_nn _
            nlinarith
          · intro hge
            have heq : wtVec x = k + (wtVec x - k) := (Nat.add_sub_cancel' hge).symm
            dsimp only [u₁]
            rw [heq, pow_add]
            have hpow1 : (1 - (1 : ℚ) / (q : ℚ)) ^ (wtVec x - k) ≤ 1 :=
              pow_le_one₀ h1q_nn h1q_le1
            have hpow_nn : 0 ≤ (1 - (1 : ℚ) / (q : ℚ)) ^ k := pow_nonneg h1q_nn _
            nlinarith
        obtain ⟨r', C', hwf', hdep', hsz', herr'⟩ :=
          abo84_poly_gap_amplification (q := 2 * q) (by omega) hS_wf hu₁_nn hu₀_le1 hgap_q herr_S (n + 1)
        have hp0_lt : (1 : ℚ) / 2 ^ (n + 1) < (1 : ℚ) / 2 ^ n := two_pow_n1_lt_two_pow_n n
        have hp1_gt : 1 - (1 : ℚ) / 2 ^ n < 1 - (1 : ℚ) / 2 ^ (n + 1) := by linarith
        obtain ⟨ρ, hD_wf, hD_dep, hD_sz, hD_yes, hD_no⟩ :=
          abo84_derandomize_promise hwf' (fun x ⟨h1, h2⟩ => by omega) hp0_lt hp1_gt herr'
        refine ⟨(C'.fixCoins ρ).negate, (C'.fixCoins ρ).negate_wellFormed hD_wf, ?_, ?_, fun w hw => ?_⟩
        · rw [AC0Circ.negate_depth, hD_dep]
          exact le_trans hdep' (Nat.add_le_add_right
            (by simpa [S] using threshSampler_depth_le n t) 5)
        · have hq_log : q ≤ 4 * c * Nat.log2 (n + 2) := by
            calc q ≤ 4 * k := hq_le
              _ ≤ 4 * (c * Nat.log2 (n + 2)) := Nat.mul_le_mul_left 4 hk
              _ = 4 * c * Nat.log2 (n + 2) := by ring
          have h2q : 2 ^ (14 * (2 * q)) ≤ (n + 2) ^ (112 * c) := by
            have hle_exp : 14 * (2 * q) ≤ (112 * c) * Nat.log2 (n + 2) := by
              calc 14 * (2 * q) = 28 * q := by ring
                _ ≤ 28 * (4 * c * Nat.log2 (n + 2)) := Nat.mul_le_mul_left 28 hq_log
                _ = (112 * c) * Nat.log2 (n + 2) := by ring
            calc 2 ^ (14 * (2 * q)) ≤ 2 ^ ((112 * c) * Nat.log2 (n + 2)) :=
                  Nat.pow_le_pow_right (by norm_num) hle_exp
              _ = (2 ^ Nat.log2 (n + 2)) ^ (112 * c) := by
                  rw [Nat.mul_comm, pow_mul]
              _ ≤ (n + 2) ^ (112 * c) := Nat.pow_le_pow_left h2log _
          have hq_n2 : 14 * (2 * q) ≤ (112 * c + 1) * (n + 2) := by
            have hq2 : q ≤ 4 * c * (n + 2) :=
              le_trans hq_log (Nat.mul_le_mul_left _ hlog_le)
            nlinarith
          have hS_sz : S.size ≤ n + 2 := by
            dsimp only [S]
            rw [AC0Circ.negate_size, threshSampler_size]
            omega
          have hinner1 : 14 * (2 * q) * S.size + 1 ≤ (112 * c + 2) * (n + 2) ^ 2 := by
            have h1 : 14 * (2 * q) * S.size ≤ (112 * c + 1) * (n + 2) * (n + 2) :=
              Nat.mul_le_mul hq_n2 hS_sz
            have hpow2_ge1 : 1 ≤ (n + 2) ^ 2 := Nat.pow_pos (by omega)
            calc 14 * (2 * q) * S.size + 1
                ≤ (112 * c + 1) * (n + 2) * (n + 2) + 1 := Nat.add_le_add_right h1 1
              _ = (112 * c + 1) * (n + 2) ^ 2 + 1 := by ring
              _ ≤ (112 * c + 2) * (n + 2) ^ 2 := by nlinarith
          have hinner2 : 4 * 2 ^ (14 * (2 * q)) * (14 * (2 * q) * S.size + 1) + 2 ≤
              (4 * (112 * c + 2) + 2) * (n + 2) ^ (112 * c + 2) := by
            have hp : (n + 2) ^ (112 * c) * (n + 2) ^ 2 = (n + 2) ^ (112 * c + 2) := by
              rw [← Nat.pow_add]
            have h1 : 4 * 2 ^ (14 * (2 * q)) * (14 * (2 * q) * S.size + 1) ≤
                4 * (n + 2) ^ (112 * c) * ((112 * c + 2) * (n + 2) ^ 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 4 h2q) hinner1
            have hpow_ge1 : 1 ≤ (n + 2) ^ (112 * c + 2) := Nat.pow_pos (by omega)
            calc 4 * 2 ^ (14 * (2 * q)) * (14 * (2 * q) * S.size + 1) + 2
                ≤ 4 * (112 * c + 2) * ((n + 2) ^ (112 * c) * (n + 2) ^ 2) + 2 := by
                    nlinarith
              _ = 4 * (112 * c + 2) * (n + 2) ^ (112 * c + 2) + 2 := by rw [hp]
              _ ≤ (4 * (112 * c + 2) + 2) * (n + 2) ^ (112 * c + 2) := by nlinarith
          have hfin : (C'.fixCoins ρ).negate.size ≤
              (2048 * (4 * (112 * c + 2) + 2)) * (n + 2) ^ (112 * c + 6) := by
            rw [AC0Circ.negate_size, hD_sz]
            apply le_trans hsz'
            rw [show n + 1 + 1 = n + 2 by omega]
            have hp6 : (n + 2) ^ 4 * (n + 2) ^ (112 * c + 2) = (n + 2) ^ (112 * c + 6) := by
              rw [← Nat.pow_add]; congr 1; omega
            calc 2048 * (n + 2) ^ 4 * (4 * 2 ^ (14 * (2 * q)) * (14 * (2 * q) * S.size + 1) + 2)
                ≤ 2048 * (n + 2) ^ 4 * ((4 * (112 * c + 2) + 2) * (n + 2) ^ (112 * c + 2)) :=
                    Nat.mul_le_mul_left _ hinner2
              _ = (2048 * (4 * (112 * c + 2) + 2)) * (n + 2) ^ (112 * c + 6) := by
                    rw [← hp6]; ring
          have hc1 : 2048 * (4 * (112 * c + 2) + 2) ≤
              2048 * (4 * 2 ^ 14 * (224 * c + 225) + 2) + 2 := by
            have h1 : 112 * c + 2 ≤ 224 * c + 225 := by omega
            have h2 : 4 * (112 * c + 2) ≤ 4 * 2 ^ 14 * (224 * c + 225) := by
              calc 4 * (112 * c + 2) ≤ 4 * (224 * c + 225) := Nat.mul_le_mul_left 4 h1
                _ = (4 * 1) * (224 * c + 225) := by ring
                _ ≤ (4 * 2 ^ 14) * (224 * c + 225) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (by norm_num))
            omega
          have hp_le : (n + 2) ^ (112 * c + 6) ≤ (n + 2) ^ (112 * c + 12) := by
            apply Nat.pow_le_pow_right (by omega); omega
          exact le_trans hfin (Nat.mul_le_mul hc1 hp_le)
        · have hlen := (ConstructiveKarpLipton.mem_wordsOfLen_iff n w).mp hw
          have hwt := wtVec_wordToFinVec hlen
          unfold evalWordCirc thresholdWord
          rw [AC0Circ.negate_eval]
          by_cases hge : k ≤ wtWord w
          · have hge' : k ≤ wtVec (HardnessVsRandomnessNW.wordToFinVec n w) := hwt ▸ hge
            simp [hge, hD_no _ hge']
          · have hlt' : wtVec (HardnessVsRandomnessNW.wordToFinVec n w) < k := by omega
            simp [hge, hD_yes _ hlt']

end PolylogThreshold

/-! ## Section 4: Published `AC⁰` Compiler, `ApproxMaj` vs. `MAJ` Separation, & Concrete Witnesses -/

section SeparationAndWitnesses

/-- Compile a `WireRef n` into its wire index inside `compileABO84ToPublished n C`. -/
def compileABO84Ref (n : Nat) : WireRef n → Nat
  | .const false => 2 * n
  | .const true => 2 * n + 1
  | .input idx true => idx.val
  | .input idx false => n + idx.val
  | .gate idx true => 2 * n + 2 + 2 * idx
  | .gate idx false => 2 * n + 2 + 2 * idx + 1

/-- Header wires for `compileABO84ToPublished n C`: `n` inputs, `n` negated inputs, and `2` constants. -/
def compileABO84Header (n : Nat) : List AC0ParityLowerBound.AC0GateOp :=
  (List.range n).map AC0ParityLowerBound.AC0GateOp.input ++
  (List.range n).map (fun i => .neg i) ++
  [.const false, .const true]

/-- Body gate pairs (`pos`, `neg`) emitted for each `AC0Gate n` of `C`. -/
def compileABO84Body (n : Nat) (gs : List (AC0Gate n)) : List AC0ParityLowerBound.AC0GateOp :=
  (List.finRange gs.length).flatMap fun i : Fin gs.length =>
    let op := match gs[i.val] with
      | .andGate ins => AC0ParityLowerBound.AC0GateOp.andGate (ins.map (compileABO84Ref n))
      | .orGate ins => AC0ParityLowerBound.AC0GateOp.orGate (ins.map (compileABO84Ref n))
    [op, .neg (2 * n + 2 + 2 * i.val)]

/-- Compile any `AC0Circ n` into a `mod3`-free `AC0ParityLowerBound.AC0Circuit` preserving
well-formedness, depth, linear size `2 * n + 2 + 2 * C.size`, and exact evaluation. -/
def compileABO84ToPublished (n : Nat) (C : AC0Circ n) : AC0ParityLowerBound.AC0Circuit :=
  { varCount := n
    gates := compileABO84Header n ++ compileABO84Body n C.gates
    output := compileABO84Ref n C.output }

/-- Published `AC0GateOp` contains no `.mod3` gate. -/
def IsPurePublishedGate : AC0ParityLowerBound.AC0GateOp → Prop
  | .mod3 _ => False
  | _ => True

/-- Every gate in `compileABO84ToPublished n C` is `mod3`-free. -/
theorem compileABO84ToPublished_pure (n : Nat) (C : AC0Circ n) :
    ∀ g ∈ (compileABO84ToPublished n C).gates, IsPurePublishedGate g := by
  intro g hg
  unfold compileABO84ToPublished compileABO84Header compileABO84Body at hg
  rcases List.mem_append.mp hg with hh | hb
  · rcases List.mem_append.mp hh with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1a; trivial
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1b; trivial
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl <;> trivial
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · cases C.gates[i.val] <;> trivial
    · trivial

private theorem compileABO84Header_len (n : Nat) :
    (compileABO84Header n).length = 2 * n + 2 := by
  simp [compileABO84Header]; omega

private theorem compileABO84Body_len (n : Nat) (gs : List (AC0Gate n)) :
    (compileABO84Body n gs).length = 2 * gs.length := by
  unfold compileABO84Body
  have hlen : ∀ (l : List (Fin gs.length)),
      (l.flatMap fun i : Fin gs.length =>
        let op := match gs[i.val] with
          | .andGate ins => AC0ParityLowerBound.AC0GateOp.andGate (ins.map (compileABO84Ref n))
          | .orGate ins => AC0ParityLowerBound.AC0GateOp.orGate (ins.map (compileABO84Ref n))
        [op, .neg (2 * n + 2 + 2 * i.val)]).length = 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih => simp [List.flatMap_cons, ih]; omega
  rw [hlen, List.length_finRange]

private theorem compileABO84Ref_lt {n bound : Nat} {r : WireRef n} (hr : r.valid bound = true) :
    compileABO84Ref n r < 2 * n + 2 + 2 * bound := by
  cases r with
  | const b => cases b <;> simp [compileABO84Ref] <;> omega
  | input idx pos => cases pos <;> simp [compileABO84Ref] <;> omega
  | gate idx pos =>
      simp only [WireRef.valid, decide_eq_true_eq] at hr
      cases pos <;> simp [compileABO84Ref] <;> omega

/-- Prefix evaluation invariant for `compileABO84ToPublished`: evaluating on `finVecToWord x`
matches `evalGates x C.gates []` on every wire, preserving `WellFormed` and `depth`. -/
theorem compileABO84ToPublished_spec (n : Nat) {C : AC0Circ n} (hwf : C.WellFormed) :
    let P := compileABO84ToPublished n C
    P.WellFormed ∧ P.varCount = n ∧ P.gates.length = 2 * n + 2 + 2 * C.size ∧
    P.depth ≤ C.depth ∧
    ∀ x : Fin n → Bool, P.eval (HardnessVsRandomnessNW.finVecToWord x) = C.eval x := by
  intro P
  have hlen_tot : P.gates.length = 2 * n + 2 + 2 * C.gates.length := by
    simp [P, compileABO84ToPublished, compileABO84Header_len, compileABO84Body_len]
  let body := compileABO84Body n C.gates
  have hbody_get : ∀ (k : Nat) (hk : k < C.gates.length),
      body[2 * k]'(by rw [compileABO84Body_len]; omega) =
        (match C.gates[k]'hk with
         | .andGate ins => AC0ParityLowerBound.AC0GateOp.andGate (ins.map (compileABO84Ref n))
         | .orGate ins => AC0ParityLowerBound.AC0GateOp.orGate (ins.map (compileABO84Ref n))) ∧
      body[2 * k + 1]'(by rw [compileABO84Body_len]; omega) =
        .neg (2 * n + 2 + 2 * k) := by
    intro k hk
    have hflat_len : ∀ (l : List (Fin C.gates.length)),
        (l.flatMap fun i : Fin C.gates.length =>
          let op := match C.gates[i.val] with
            | .andGate ins => AC0ParityLowerBound.AC0GateOp.andGate (ins.map (compileABO84Ref n))
            | .orGate ins => AC0ParityLowerBound.AC0GateOp.orGate (ins.map (compileABO84Ref n))
          [op, .neg (2 * n + 2 + 2 * i.val)]).length = 2 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons _ _ ih => simp [List.flatMap_cons, ih]; omega
    have hflat : ∀ (l : List (Fin C.gates.length)) (idx : Nat) (hi : idx < l.length),
        let fm := l.flatMap fun i : Fin C.gates.length =>
          let op := match C.gates[i.val] with
            | .andGate ins => AC0ParityLowerBound.AC0GateOp.andGate (ins.map (compileABO84Ref n))
            | .orGate ins => AC0ParityLowerBound.AC0GateOp.orGate (ins.map (compileABO84Ref n))
          [op, .neg (2 * n + 2 + 2 * i.val)]
        fm[2 * idx]'(by rw [hflat_len l]; omega) =
          (match C.gates[(l[idx]'hi).val] with
           | .andGate ins => AC0ParityLowerBound.AC0GateOp.andGate (ins.map (compileABO84Ref n))
           | .orGate ins => AC0ParityLowerBound.AC0GateOp.orGate (ins.map (compileABO84Ref n))) ∧
        fm[2 * idx + 1]'(by rw [hflat_len l]; omega) = .neg (2 * n + 2 + 2 * (l[idx]'hi).val) := by
      intro l
      induction l with
      | nil => intro idx hi; exact absurd hi (Nat.not_lt_zero _)
      | cons a as ih =>
          intro idx hi
          cases idx with
          | zero => simp [List.flatMap_cons]
          | succ m =>
              have ihm := ih m (Nat.lt_of_succ_lt_succ hi)
              have h2e : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
              constructor
              · simp only [List.flatMap_cons, List.cons_append, List.nil_append,
                  List.getElem_cons_succ]
                simpa only [h2e, List.getElem_cons_succ] using ihm.1
              · simp only [List.flatMap_cons, List.cons_append, List.nil_append,
                  List.getElem_cons_succ]
                simpa only [h2e, List.getElem_cons_succ] using ihm.2
    have hfr := hflat (List.finRange C.gates.length) k (by simpa using hk)
    simpa [body, compileABO84Body] using hfr
  have hP_wf : P.WellFormed := by
    refine ⟨by rw [hlen_tot]; exact compileABO84Ref_lt hwf.1, fun i => ?_⟩
    rcases i with ⟨idx, hidx⟩
    have hidx' : idx < (compileABO84Header n ++ body).length := hidx
    change AC0ParityLowerBound.AC0GateOp.valid n idx
      (GetElem.getElem (compileABO84Header n ++ body) idx hidx') = true
    have hhdr := compileABO84Header_len n
    by_cases h1 : idx < 2 * n + 2
    · rw [List.getElem_append_left (by omega)]
      unfold compileABO84Header
      by_cases ha : idx < n
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_map, List.getElem_range]
        simp [AC0ParityLowerBound.AC0GateOp.valid, ha]
      · by_cases hb : idx < 2 * n
        · rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_range]
          simp [AC0ParityLowerBound.AC0GateOp.valid]
          omega
        · rw [List.getElem_append_right (by simp; omega)]
          have hsub0 : idx - (n + n) = 0 ∨ idx - (n + n) = 1 := by omega
          rcases hsub0 with h0 | h0 <;> simp [h0, AC0ParityLowerBound.AC0GateOp.valid]
    · rw [List.getElem_append_right (by omega)]
      have hge : 2 * n + 2 ≤ idx := by omega
      have hsub : idx - (2 * n + 2) < 2 * C.gates.length := by
        rw [hlen_tot] at hidx; omega
      let k := (idx - (2 * n + 2)) / 2
      have hk_lt : k < C.gates.length := by omega
      have hdiv_mod := Nat.div_add_mod (idx - (2 * n + 2)) 2
      rcases Nat.mod_two_eq_zero_or_one (idx - (2 * n + 2)) with hm0 | hm1
      · have heq : idx - (compileABO84Header n).length = 2 * k := by rw [hhdr]; dsimp only [k]; omega
        have hbg := (hbody_get k hk_lt).1
        have hev_idx : body[idx - (compileABO84Header n).length]'(by rw [hhdr, compileABO84Body_len]; omega) =
            body[2 * k]'(by rw [compileABO84Body_len]; omega) := by congr 1
        rw [hev_idx, hbg]
        have hk_valid := hwf.2 ⟨k, hk_lt⟩
        cases hg : C.gates[k]'hk_lt with
        | andGate ins =>
            rw [hg] at hk_valid
            simp only [AC0Gate.valid, List.all_eq_true] at hk_valid
            simp only [AC0ParityLowerBound.AC0GateOp.valid, List.all_eq_true, List.mem_map,
              decide_eq_true_eq]
            rintro _ ⟨r, hr, rfl⟩
            have hlt_r := compileABO84Ref_lt (hk_valid r hr)
            omega
        | orGate ins =>
            rw [hg] at hk_valid
            simp only [AC0Gate.valid, List.all_eq_true] at hk_valid
            simp only [AC0ParityLowerBound.AC0GateOp.valid, List.all_eq_true, List.mem_map,
              decide_eq_true_eq]
            rintro _ ⟨r, hr, rfl⟩
            have hlt_r := compileABO84Ref_lt (hk_valid r hr)
            omega
      · have heq : idx - (compileABO84Header n).length = 2 * k + 1 := by
          rw [hhdr]; dsimp only [k]; omega
        have hbg := (hbody_get k hk_lt).2
        have hev_idx : body[idx - (compileABO84Header n).length]'(by rw [hhdr, compileABO84Body_len]; omega) =
            body[2 * k + 1]'(by rw [compileABO84Body_len]; omega) := by congr 1
        rw [hev_idx, hbg]
        simp [AC0ParityLowerBound.AC0GateOp.valid]
        omega
  have hhdr_dep : AC0ParityLowerBound.ac0Depths (compileABO84Header n) =
      List.replicate (2 * n + 2) 0 := by
    have h1 : ∀ k : Nat, AC0ParityLowerBound.ac0Depths
        ((List.range k).map AC0ParityLowerBound.AC0GateOp.input) = List.replicate k 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
          unfold AC0ParityLowerBound.ac0Depths at ih ⊢
          rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, ih]
          simp only [List.foldl_cons, List.foldl_nil, AC0ParityLowerBound.ac0GateDepth,
            List.replicate_succ']
    have h2 : ∀ k : Nat, k ≤ n →
        ((List.range k).map (fun i => AC0ParityLowerBound.AC0GateOp.neg i)).foldl
          (fun acc g => acc ++ [AC0ParityLowerBound.ac0GateDepth acc g])
          (List.replicate n 0) = List.replicate (n + k) 0 := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
          intro hk
          rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
            ih (Nat.le_of_succ_le hk)]
          simp only [List.foldl_cons, List.foldl_nil, AC0ParityLowerBound.ac0GateDepth]
          have hk_lt : k < (List.replicate (n + k) 0).length := by simp; omega
          have hget : (List.replicate (n + k) 0).getD k 0 = 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, List.getElem_replicate,
              Option.getD_some]
          rw [hget, show n + (k + 1) = (n + k) + 1 by omega, List.replicate_succ']
    have h3 : AC0ParityLowerBound.ac0Depths
        ((List.range n).map AC0ParityLowerBound.AC0GateOp.input ++
          (List.range n).map (fun i => AC0ParityLowerBound.AC0GateOp.neg i)) =
        List.replicate (2 * n) 0 := by
      unfold AC0ParityLowerBound.ac0Depths
      rw [List.foldl_append]
      have h1n := h1 n
      unfold AC0ParityLowerBound.ac0Depths at h1n
      rw [h1n, h2 n le_rfl, Nat.two_mul]
    unfold compileABO84Header AC0ParityLowerBound.ac0Depths
    rw [List.foldl_append]
    unfold AC0ParityLowerBound.ac0Depths at h3
    rw [h3]
    simp only [List.foldl_cons, List.foldl_nil, AC0ParityLowerBound.ac0GateDepth,
      show 2 * n + 2 = (2 * n + 1) + 1 by omega, List.replicate_succ']
  have hhdr_eval : ∀ x : Fin n → Bool,
      let hv := AC0ParityLowerBound.ac0EvalGates (HardnessVsRandomnessNW.finVecToWord x)
        (compileABO84Header n) []
      hv.length = 2 * n + 2 ∧
      (∀ i : Fin n, OracleCircuit.lookup hv i.val = x i) ∧
      (∀ i : Fin n, OracleCircuit.lookup hv (n + i.val) = !(x i)) ∧
      OracleCircuit.lookup hv (2 * n) = false ∧
      OracleCircuit.lookup hv (2 * n + 1) = true := by
    intro x
    let w := HardnessVsRandomnessNW.finVecToWord x
    have h1 : ∀ k : Nat, AC0ParityLowerBound.ac0EvalGates w
        ((List.range k).map AC0ParityLowerBound.AC0GateOp.input) [] =
        (List.range k).map (OracleCircuit.lookup w) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
          unfold AC0ParityLowerBound.ac0EvalGates at ih ⊢
          rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, ih,
            List.map_append, List.map_singleton]
          rfl
    let init := (List.range n).map (OracleCircuit.lookup w)
    have hinit_len : init.length = n := by simp [init]
    have h2 : ∀ k : Nat, k ≤ n →
        ((List.range k).map (fun i => AC0ParityLowerBound.AC0GateOp.neg i)).foldl
          (fun acc g => acc ++ [g.eval w acc]) init =
        init ++ (List.range k).map (fun i => !(OracleCircuit.lookup w i)) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
          intro hk
          rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
            ih (Nat.le_of_succ_le hk)]
          simp only [List.foldl_cons, List.foldl_nil, AC0ParityLowerBound.AC0GateOp.eval,
            List.map_append, List.map_singleton, ← List.append_assoc]
          congr 2
          have hk_lt : k < init.length := by rw [hinit_len]; omega
          simp only [OracleCircuit.lookup, List.getElem?_append_left hk_lt,
            List.getElem?_eq_getElem hk_lt, Option.getD_some, init, List.getElem_map,
            List.getElem_range]
    have h12 : AC0ParityLowerBound.ac0EvalGates w
        ((List.range n).map AC0ParityLowerBound.AC0GateOp.input ++
          (List.range n).map (fun i => AC0ParityLowerBound.AC0GateOp.neg i)) [] =
        init ++ (List.range n).map (fun i => !(OracleCircuit.lookup w i)) := by
      unfold AC0ParityLowerBound.ac0EvalGates
      rw [List.foldl_append]
      have h1n := h1 n
      unfold AC0ParityLowerBound.ac0EvalGates at h1n
      rw [h1n]
      exact h2 n le_rfl
    have hfull : AC0ParityLowerBound.ac0EvalGates w (compileABO84Header n) [] =
        init ++ (List.range n).map (fun i => !(OracleCircuit.lookup w i)) ++ [false, true] := by
      unfold compileABO84Header AC0ParityLowerBound.ac0EvalGates
      rw [List.foldl_append]
      unfold AC0ParityLowerBound.ac0EvalGates at h12
      rw [h12]
      simp only [List.foldl_cons, List.foldl_nil, AC0ParityLowerBound.AC0GateOp.eval,
        List.append_assoc, List.cons_append, List.nil_append]
    rw [hfull]
    refine ⟨by simp [init]; omega, fun i => ?_, fun i => ?_, ?_, ?_⟩
    · have hi : i.val < init.length := by rw [hinit_len]; exact i.isLt
      have hi2 : i.val < (init ++ (List.range n).map (fun j => !(OracleCircuit.lookup w j))).length := by
        simp [init]; omega
      rw [OracleCircuit.lookup, List.getElem?_append_left hi2, List.getElem?_append_left hi,
        List.getElem?_eq_getElem hi]
      simp only [Option.getD_some, init, List.getElem_map, List.getElem_range]
      exact HardnessVsRandomnessNW.lookup_finVecToWord x i
    · have hlen1 : init.length = n := hinit_len
      have hi_neg : i.val < ((List.range n).map (fun j => !(OracleCircuit.lookup w j))).length := by
        simp
      have hi_all : n + i.val <
          (init ++ (List.range n).map (fun j => !(OracleCircuit.lookup w j))).length := by
        simp [init]
      rw [OracleCircuit.lookup, List.getElem?_append_left hi_all,
        List.getElem?_append_right (by omega : init.length ≤ n + i.val), hlen1,
        Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi_neg]
      simp only [Option.getD_some, List.getElem_map, List.getElem_range]
      dsimp only [w]
      rw [HardnessVsRandomnessNW.lookup_finVecToWord x i]
    · have hlen2 : (init ++ (List.range n).map (fun j => !(OracleCircuit.lookup w j))).length =
          2 * n := by simp [init]; omega
      rw [OracleCircuit.lookup, List.getElem?_append_right (Nat.le_of_eq hlen2), hlen2,
        Nat.sub_self]
      rfl
    · have hlen2 : (init ++ (List.range n).map (fun j => !(OracleCircuit.lookup w j))).length =
          2 * n := by simp [init]; omega
      rw [OracleCircuit.lookup, List.getElem?_append_right (by rw [hlen2]; omega), hlen2,
        show 2 * n + 1 - 2 * n = 1 by omega]
      rfl
  have hprefix_all : ∀ (x : Fin n → Bool) (k : Nat), k ≤ C.gates.length →
      let pref := compileABO84Header n ++ (compileABO84Body n C.gates).take (2 * k)
      let ds := AC0ParityLowerBound.ac0Depths pref
      let vs := AC0ParityLowerBound.ac0EvalGates (HardnessVsRandomnessNW.finVecToWord x) pref []
      let cDs := gateDepths (C.gates.take k)
      let cVs := evalGates x (C.gates.take k) []
      ds.length = 2 * n + 2 + 2 * k ∧
      vs.length = 2 * n + 2 + 2 * k ∧
      (∀ idx < 2 * n + 2, ds.getD idx 0 = 0 ∧
        OracleCircuit.lookup vs idx = OracleCircuit.lookup
          (AC0ParityLowerBound.ac0EvalGates (HardnessVsRandomnessNW.finVecToWord x)
            (compileABO84Header n) []) idx) ∧
      (∀ i < k, ds.getD (2 * n + 2 + 2 * i) 0 = cDs.getD i 0 ∧
        ds.getD (2 * n + 2 + 2 * i + 1) 0 = cDs.getD i 0 ∧
        OracleCircuit.lookup vs (2 * n + 2 + 2 * i) = cVs.getD i false ∧
        OracleCircuit.lookup vs (2 * n + 2 + 2 * i + 1) = !(cVs.getD i false)) := by
    intro x k
    induction k with
    | zero =>
        intro _
        simp only [Nat.mul_zero, List.take_zero, List.append_nil, Nat.add_zero]
        refine ⟨by rw [hhdr_dep, List.length_replicate], (hhdr_eval x).1, fun idx hidx => ?_,
          fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
        refine ⟨?_, trivial⟩
        rw [hhdr_dep, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simpa using hidx), List.getElem_replicate]
        rfl
    | succ k ih =>
        intro hk
        obtain ⟨ih_dlen, ih_vlen, ih_hdr, ih_body⟩ := ih (Nat.le_of_succ_le hk)
        have hk_lt : k < C.gates.length := hk
        have h2k_lt : 2 * k < (compileABO84Body n C.gates).length := by
          rw [compileABO84Body_len]; omega
        have h2k1_lt : 2 * k + 1 < (compileABO84Body n C.gates).length := by
          rw [compileABO84Body_len]; omega
        let op_k := match C.gates[k]'hk_lt with
          | .andGate ins => AC0ParityLowerBound.AC0GateOp.andGate (ins.map (compileABO84Ref n))
          | .orGate ins => AC0ParityLowerBound.AC0GateOp.orGate (ins.map (compileABO84Ref n))
        have htake_b : (compileABO84Body n C.gates).take (2 * (k + 1)) =
            (compileABO84Body n C.gates).take (2 * k) ++ [op_k, .neg (2 * n + 2 + 2 * k)] := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
            List.take_succ_eq_append_getElem h2k1_lt,
            List.take_succ_eq_append_getElem h2k_lt, List.append_assoc,
            (hbody_get k hk_lt).1, (hbody_get k hk_lt).2]
          rfl
        have htake_c : C.gates.take (k + 1) = C.gates.take k ++ [C.gates[k]'hk_lt] :=
          List.take_succ_eq_append_getElem hk_lt
        let pref := compileABO84Header n ++ (compileABO84Body n C.gates).take (2 * k)
        let ds := AC0ParityLowerBound.ac0Depths pref
        let vs := AC0ParityLowerBound.ac0EvalGates (HardnessVsRandomnessNW.finVecToWord x) pref []
        let cDs := gateDepths (C.gates.take k)
        let cVs := evalGates x (C.gates.take k) []
        have hpref_next : compileABO84Header n ++ (compileABO84Body n C.gates).take (2 * (k + 1)) =
            pref ++ [op_k, .neg (2 * n + 2 + 2 * k)] := by
          rw [htake_b, ← List.append_assoc]
        have hds_next : AC0ParityLowerBound.ac0Depths
            (compileABO84Header n ++ (compileABO84Body n C.gates).take (2 * (k + 1))) =
            ds ++ [AC0ParityLowerBound.ac0GateDepth ds op_k,
              AC0ParityLowerBound.ac0GateDepth
                (ds ++ [AC0ParityLowerBound.ac0GateDepth ds op_k])
                (.neg (2 * n + 2 + 2 * k))] := by
          rw [hpref_next]
          unfold AC0ParityLowerBound.ac0Depths
          rw [List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil, List.append_assoc, List.cons_append,
            List.nil_append, ds, AC0ParityLowerBound.ac0Depths]
        have hvs_next : AC0ParityLowerBound.ac0EvalGates
            (HardnessVsRandomnessNW.finVecToWord x)
            (compileABO84Header n ++ (compileABO84Body n C.gates).take (2 * (k + 1))) [] =
            vs ++ [op_k.eval (HardnessVsRandomnessNW.finVecToWord x) vs,
              (AC0ParityLowerBound.AC0GateOp.neg (2 * n + 2 + 2 * k)).eval
                (HardnessVsRandomnessNW.finVecToWord x)
                (vs ++ [op_k.eval (HardnessVsRandomnessNW.finVecToWord x) vs])] := by
          rw [hpref_next]
          unfold AC0ParityLowerBound.ac0EvalGates
          rw [List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil, List.append_assoc, List.cons_append,
            List.nil_append, vs, AC0ParityLowerBound.ac0EvalGates]
        have hcDs_next : gateDepths (C.gates.take (k + 1)) =
            cDs ++ [(C.gates[k]'hk_lt).depthOf cDs] := by
          rw [htake_c]
          unfold gateDepths
          rw [gateDepthsFrom_append]
          rfl
        have hcVs_next : evalGates x (C.gates.take (k + 1)) [] =
            cVs ++ [(C.gates[k]'hk_lt).eval x cVs] := by
          rw [htake_c, evalGates_append]
          rfl
        have hneg_dep : AC0ParityLowerBound.ac0GateDepth
            (ds ++ [AC0ParityLowerBound.ac0GateDepth ds op_k])
            (.neg (2 * n + 2 + 2 * k)) = AC0ParityLowerBound.ac0GateDepth ds op_k := by
          rw [AC0ParityLowerBound.ac0GateDepth, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (Nat.le_of_eq ih_dlen), ih_dlen, Nat.sub_self]
          rfl
        have hneg_val : (AC0ParityLowerBound.AC0GateOp.neg (2 * n + 2 + 2 * k)).eval
            (HardnessVsRandomnessNW.finVecToWord x)
            (vs ++ [op_k.eval (HardnessVsRandomnessNW.finVecToWord x) vs]) =
            !(op_k.eval (HardnessVsRandomnessNW.finVecToWord x) vs) := by
          rw [AC0ParityLowerBound.AC0GateOp.eval, OracleCircuit.lookup,
            List.getElem?_append_right (Nat.le_of_eq ih_vlen), ih_vlen, Nat.sub_self]
          rfl
        have href_agree : ∀ r : WireRef n, r.valid k = true →
            ds.getD (compileABO84Ref n r) 0 = r.depthOf cDs ∧
            OracleCircuit.lookup vs (compileABO84Ref n r) = r.eval x cVs := by
          intro r hr
          cases r with
          | const b =>
              cases b
              · have h0 := ih_hdr (2 * n) (by omega)
                dsimp only [compileABO84Ref, WireRef.depthOf, WireRef.eval]
                refine ⟨h0.1, ?_⟩
                rw [h0.2, (hhdr_eval x).2.2.2.1]
              · have h1 := ih_hdr (2 * n + 1) (by omega)
                dsimp only [compileABO84Ref, WireRef.depthOf, WireRef.eval]
                refine ⟨h1.1, ?_⟩
                rw [h1.2, (hhdr_eval x).2.2.2.2]
          | input idx pos =>
              cases pos
              · have hi := ih_hdr (n + idx.val) (by omega)
                dsimp only [compileABO84Ref, WireRef.depthOf, WireRef.eval]
                refine ⟨hi.1, ?_⟩
                rw [hi.2, (hhdr_eval x).2.2.1 idx]
                rfl
              · have hi := ih_hdr idx.val (by omega)
                dsimp only [compileABO84Ref, WireRef.depthOf, WireRef.eval]
                refine ⟨hi.1, ?_⟩
                rw [hi.2, (hhdr_eval x).2.1 idx]
                rfl
          | gate idx pos =>
              simp only [WireRef.valid, decide_eq_true_eq] at hr
              have hb := ih_body idx hr
              cases pos
              · dsimp only [compileABO84Ref, WireRef.depthOf, WireRef.eval]
                exact ⟨hb.2.1, hb.2.2.2⟩
              · dsimp only [compileABO84Ref, WireRef.depthOf, WireRef.eval]
                exact ⟨hb.1, hb.2.2.1⟩
        have hvalid_k : (C.gates[k]'hk_lt).valid k = true := hwf.2 ⟨k, hk_lt⟩
        have hstep_dep : AC0ParityLowerBound.ac0GateDepth ds op_k =
            (C.gates[k]'hk_lt).depthOf cDs := by
          have hfold : ∀ (ins : List (WireRef n)) (init : Nat),
              (∀ r ∈ ins, r.valid k = true) →
              (ins.map (compileABO84Ref n)).foldl (fun acc s => max acc (ds.getD s 0)) init =
                ins.foldl (fun acc r => max acc (r.depthOf cDs)) init := by
            intro ins
            induction ins with
            | nil => intro _ _; rfl
            | cons r rs ihs =>
                intro init hins
                simp only [List.map_cons, List.foldl_cons,
                  (href_agree r (hins r List.mem_cons_self)).1]
                exact ihs _ fun r' hr' => hins r' (List.mem_cons_of_mem r hr')
          cases hg : C.gates[k]'hk_lt with
          | andGate ins =>
              rw [hg] at hvalid_k
              simp only [AC0Gate.valid, List.all_eq_true] at hvalid_k
              dsimp only [op_k]
              rw [hg]
              dsimp only [AC0ParityLowerBound.ac0GateDepth, AC0Gate.depthOf]
              rw [hfold ins 0 hvalid_k]
          | orGate ins =>
              rw [hg] at hvalid_k
              simp only [AC0Gate.valid, List.all_eq_true] at hvalid_k
              dsimp only [op_k]
              rw [hg]
              dsimp only [AC0ParityLowerBound.ac0GateDepth, AC0Gate.depthOf]
              rw [hfold ins 0 hvalid_k]
        have hstep_val : op_k.eval (HardnessVsRandomnessNW.finVecToWord x) vs =
            (C.gates[k]'hk_lt).eval x cVs := by
          cases hg : C.gates[k]'hk_lt with
          | andGate ins =>
              rw [hg] at hvalid_k
              simp only [AC0Gate.valid, List.all_eq_true] at hvalid_k
              dsimp only [op_k]
              rw [hg]
              apply Bool.eq_iff_iff.mpr
              simp only [AC0ParityLowerBound.AC0GateOp.eval, AC0Gate.eval, List.all_map,
                Function.comp_def, List.all_eq_true]
              constructor
              · intro hall r hr
                rw [← (href_agree r (hvalid_k r hr)).2]
                exact hall r hr
              · intro hall r hr
                rw [(href_agree r (hvalid_k r hr)).2]
                exact hall r hr
          | orGate ins =>
              rw [hg] at hvalid_k
              simp only [AC0Gate.valid, List.all_eq_true] at hvalid_k
              dsimp only [op_k]
              rw [hg]
              apply Bool.eq_iff_iff.mpr
              simp only [AC0ParityLowerBound.AC0GateOp.eval, AC0Gate.eval, List.any_map,
                Function.comp_def, List.any_eq_true]
              constructor
              · rintro ⟨r, hr, hrv⟩
                exact ⟨r, hr, (href_agree r (hvalid_k r hr)).2 ▸ hrv⟩
              · rintro ⟨r, hr, hrv⟩
                exact ⟨r, hr, (href_agree r (hvalid_k r hr)).2.symm ▸ hrv⟩
        refine ⟨?_, ?_, fun idx hidx => ?_, fun i hi => ?_⟩
        · rw [hds_next, List.length_append, ih_dlen]; simp; omega
        · rw [hvs_next, List.length_append, ih_vlen]; simp; omega
        · rw [hds_next, hvs_next]
          have hd_lt : idx < ds.length := by rw [ih_dlen]; omega
          have hv_lt : idx < vs.length := by rw [ih_vlen]; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hd_lt,
            ← List.getD_eq_getElem?_getD,
            OracleCircuit.lookup, List.getElem?_append_left hv_lt,
            ← OracleCircuit.lookup]
          exact ih_hdr idx hidx
        · have hcDs_len : cDs.length = k := by
            unfold cDs gateDepths
            rw [gateDepthsFrom_length, List.length_nil, Nat.zero_add, List.length_take_of_le
              (Nat.le_of_succ_le hk)]
          have hcVs_len : cVs.length = k := by
            unfold cVs
            rw [evalGates_length, List.length_nil, Nat.zero_add, List.length_take_of_le
              (Nat.le_of_succ_le hk)]
          by_cases hik : i < k
          · have h2i_d : 2 * n + 2 + 2 * i < ds.length := by rw [ih_dlen]; omega
            have h2i1_d : 2 * n + 2 + 2 * i + 1 < ds.length := by rw [ih_dlen]; omega
            have h2i_v : 2 * n + 2 + 2 * i < vs.length := by rw [ih_vlen]; omega
            have h2i1_v : 2 * n + 2 + 2 * i + 1 < vs.length := by rw [ih_vlen]; omega
            have hi_cd : i < cDs.length := by rw [hcDs_len]; exact hik
            have hi_cv : i < cVs.length := by rw [hcVs_len]; exact hik
            rw [hds_next, hvs_next, hcDs_next, hcVs_next]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h2i_d,
              List.getElem?_append_left h2i1_d, List.getElem?_append_left hi_cd,
              OracleCircuit.lookup, List.getElem?_append_left h2i_v,
              List.getElem?_append_left h2i1_v, List.getElem?_append_left hi_cv]
            exact ih_body i hik
          · have hieq : i = k := by omega
            subst hieq
            rw [hds_next, hvs_next, hcDs_next, hcVs_next, hneg_dep, hneg_val, hstep_dep, hstep_val]
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq ih_dlen),
                ih_dlen, Nat.sub_self, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (Nat.le_of_eq hcDs_len), hcDs_len, Nat.sub_self]
              rfl
            · rw [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by rw [ih_dlen]; omega), ih_dlen,
                show 2 * n + 2 + 2 * i + 1 - (2 * n + 2 + 2 * i) = 1 by omega,
                List.getD_eq_getElem?_getD,
                List.getElem?_append_right (Nat.le_of_eq hcDs_len), hcDs_len, Nat.sub_self]
              rfl
            · rw [OracleCircuit.lookup, List.getElem?_append_right (Nat.le_of_eq ih_vlen),
                ih_vlen, Nat.sub_self, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (Nat.le_of_eq hcVs_len), hcVs_len, Nat.sub_self]
              rfl
            · rw [OracleCircuit.lookup,
                List.getElem?_append_right (by rw [ih_vlen]; omega), ih_vlen,
                show 2 * n + 2 + 2 * i + 1 - (2 * n + 2 + 2 * i) = 1 by omega,
                List.getD_eq_getElem?_getD,
                List.getElem?_append_right (Nat.le_of_eq hcVs_len), hcVs_len, Nat.sub_self]
              rfl
  refine ⟨hP_wf, rfl, hlen_tot, ?_, fun x => ?_⟩
  · have hx0 := hprefix_all (fun _ => false) C.gates.length le_rfl
    have hpref_full : compileABO84Header n ++
        (compileABO84Body n C.gates).take (2 * C.gates.length) = P.gates := by
      rw [← compileABO84Body_len n C.gates, List.take_length]; rfl
    rw [hpref_full] at hx0
    obtain ⟨hdlen, _, hdhdr, hdbody⟩ := hx0
    unfold AC0ParityLowerBound.AC0Circuit.depth
    apply foldl_max_le_of_forall (Nat.zero_le _)
    intro d hd
    let pDs := AC0ParityLowerBound.ac0Depths P.gates
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hd
    have hidx_len : idx < 2 * n + 2 + 2 * C.gates.length := by
      simpa [hdlen] using hidx
    have hget : pDs[idx]'hidx = pDs.getD idx 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
    change pDs[idx]'hidx ≤ C.depth
    rw [hget]
    by_cases h1 : idx < 2 * n + 2
    · rw [(hdhdr idx h1).1]; exact Nat.zero_le _
    · let i := (idx - (2 * n + 2)) / 2
      have hi_lt : i < C.gates.length := by dsimp only [i]; omega
      rcases Nat.mod_two_eq_zero_or_one (idx - (2 * n + 2)) with hm0 | hm1
      · have hieq : idx = 2 * n + 2 + 2 * i := by dsimp only [i]; omega
        rw [hieq, (hdbody i hi_lt).1, List.take_length]
        exact getD_le_foldl_max (gateDepths C.gates) i
      · have hieq : idx = 2 * n + 2 + 2 * i + 1 := by dsimp only [i]; omega
        rw [hieq, (hdbody i hi_lt).2.1, List.take_length]
        exact getD_le_foldl_max (gateDepths C.gates) i
  · have hpx := hprefix_all x C.gates.length le_rfl
    have hpref_full : compileABO84Header n ++
        (compileABO84Body n C.gates).take (2 * C.gates.length) = P.gates := by
      rw [← compileABO84Body_len n C.gates, List.take_length]; rfl
    rw [hpref_full, List.take_length] at hpx
    obtain ⟨_, _, hvhdr, hvbody⟩ := hpx
    unfold AC0ParityLowerBound.AC0Circuit.eval AC0Circ.eval
    change OracleCircuit.lookup
      (AC0ParityLowerBound.ac0EvalGates (HardnessVsRandomnessNW.finVecToWord x) P.gates [])
      (compileABO84Ref n C.output) = C.output.eval x (evalGates x C.gates [])
    cases hout : C.output with
    | const b =>
        cases b
        · rw [compileABO84Ref, (hvhdr (2 * n) (by omega)).2, (hhdr_eval x).2.2.2.1]; rfl
        · rw [compileABO84Ref, (hvhdr (2 * n + 1) (by omega)).2, (hhdr_eval x).2.2.2.2]; rfl
    | input idx pos =>
        cases pos
        · rw [compileABO84Ref, (hvhdr (n + idx.val) (by omega)).2, (hhdr_eval x).2.2.1 idx]; rfl
        · rw [compileABO84Ref, (hvhdr idx.val (by omega)).2, (hhdr_eval x).2.1 idx]; rfl
    | gate idx pos =>
        have hidx : idx < C.gates.length := by
          have hv := hwf.1; rw [hout] at hv; simpa [WireRef.valid] using hv
        have hb := hvbody idx hidx
        cases pos
        · rw [compileABO84Ref, hb.2.2.2]; rfl
        · rw [compileABO84Ref, hb.2.2.1]; rfl

/-- Any language in `InAC0` compiles into `ThresholdAndNaturalProofsFrontier.InAC0_3`
via `compileABO84ToPublished` (purely `AND`/`OR`/`NOT`, no `.mod3` gates). -/
theorem inAC0_to_InAC0_3 {L : Word → Bool} (hL : InAC0 L) :
    ThresholdAndNaturalProofsFrontier.InAC0_3 L := by
  obtain ⟨d, A, k, C, hwf, hdep, hsz, hev⟩ := hL
  refine ⟨d, 2 * A + 2, k + 1, fun n => compileABO84ToPublished n (C n), ?_, fun _ => rfl, ?_,
    ?_, fun n w hw => ?_⟩
  · intro n; exact (compileABO84ToPublished_spec n (hwf n)).1
  · intro n; exact le_trans (compileABO84ToPublished_spec n (hwf n)).2.2.2.1 (hdep n)
  · intro n
    rw [(compileABO84ToPublished_spec n (hwf n)).2.2.1]
    have hCsz := hsz n
    have hn2_ge1 : 1 ≤ n + 2 := by omega
    have hpow1 : (n + 2) ^ k ≤ (n + 2) ^ (k + 1) :=
      Nat.pow_le_pow_right hn2_ge1 (Nat.le_succ k)
    have hpow2 : n + 2 ≤ (n + 2) ^ (k + 1) := by
      conv_lhs => rw [← Nat.pow_one (n + 2)]
      exact Nat.pow_le_pow_right hn2_ge1 (by omega)
    calc 2 * n + 2 + 2 * (C n).size
        ≤ 2 * (n + 2) + 2 * (A * (n + 2) ^ k) := by omega
      _ ≤ 2 * (n + 2) ^ (k + 1) + 2 * A * (n + 2) ^ (k + 1) := by nlinarith
      _ = (2 * A + 2) * (n + 2) ^ (k + 1) := by ring
  · have hlen := (ConstructiveKarpLipton.mem_wordsOfLen_iff n w).mp hw
    have hw_eq : HardnessVsRandomnessNW.finVecToWord (HardnessVsRandomnessNW.wordToFinVec n w) =
        w := HardnessVsRandomnessNW.finVecToWord_wordToFinVec hlen
    have hspec := (compileABO84ToPublished_spec n (hwf n)).2.2.2.2
      (HardnessVsRandomnessNW.wordToFinVec n w)
    rw [hw_eq] at hspec
    exact hspec.trans (hev n w hw)

/-- Exact majority Boolean function on bitstrings: `true` iff strictly more than half of the bits
are `true` (`w.length + 1 ≤ 2 * wtWord w`). -/
def majWord (w : Word) : Bool :=
  decide (w.length + 1 ≤ 2 * wtWord w)

/-- Constant padding vector on `n + 1` wires containing `n + 1 - k` `true` bits followed by `k`
`false` bits, shifting majority threshold `n + 1` down to Hamming threshold `k`. -/
def thPadVec (n k : Nat) : Fin (n + 1) → Bool :=
  fun j => decide (j.val < n + 1 - k)

private theorem wtVec_le (n : Nat) (x : Fin n → Bool) : wtVec x ≤ n := by
  unfold wtVec
  exact le_trans (Finset.card_filter_le _ _) (by simp)

private theorem wtVec_thPadVec {n k : Nat} (hk : k ≤ n + 1) :
    wtVec (thPadVec n k) = n + 1 - k := by
  unfold wtVec thPadVec
  let S := Finset.univ.filter (fun j : Fin (n + 1) => decide (j.val < n + 1 - k) = true)
  have hcard : S.card = Fintype.card (Fin (n + 1 - k)) := by
    refine Finset.card_bij (fun j hj => ⟨j.val, by
      simpa using (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab
      exact Fin.ext (congrArg (@Fin.val (n + 1 - k)) hab)
    · intro u _
      refine ⟨⟨u.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [u.isLt]⟩, Fin.ext rfl⟩
  simpa [S] using hcard

private theorem wtVec_appendVec {n r : Nat} (x : Fin n → Bool) (ρ : Fin r → Bool) :
    wtVec (appendVec x ρ) = wtVec x + wtVec ρ := by
  unfold wtVec
  let S := Finset.univ.filter (fun k : Fin (n + r) => appendVec x ρ k = true)
  let S₁ := (Finset.univ.filter (fun i : Fin n => x i = true)).image (Fin.castAdd r)
  let S₂ := (Finset.univ.filter (fun j : Fin r => ρ j = true)).image (Fin.natAdd n)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hk1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hk2
    have hval := congrArg Fin.val (hi.trans hj.symm)
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  have hunion : S = S₁ ∪ S₂ := by
    ext k
    simp only [S, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · intro hk
      by_cases hkn : k.val < n
      · left
        refine ⟨⟨k.val, hkn⟩, ?_, Fin.ext rfl⟩
        simpa [appendVec, hkn] using hk
      · right
        refine ⟨⟨k.val - n, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
        simpa [appendVec, hkn] using hk
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · have hlt : (Fin.castAdd r i).val < n := by simp [Fin.val_castAdd, i.isLt]
        simpa [appendVec, hlt, Fin.val_castAdd] using hi
      · have hge : ¬ ((Fin.natAdd n j).val < n) := by simp [Fin.val_natAdd]
        simpa [appendVec, hge, Fin.val_natAdd] using hj
  have hc1 : S₁.card = (Finset.univ.filter (fun i : Fin n => x i = true)).card :=
    Finset.card_image_of_injective _ (Fin.castAdd_injective n r)
  have hc2 : S₂.card = (Finset.univ.filter (fun j : Fin r => ρ j = true)).card :=
    Finset.card_image_of_injective _ (Fin.natAdd_injective r n)
  rw [show Finset.univ.filter (fun k : Fin (n + r) => appendVec x ρ k = true) = S from rfl,
    hunion, Finset.card_union_of_disjoint hdisj, hc1, hc2]

private theorem parityWord_finVecToWord :
    ∀ {n : Nat} (x : Fin n → Bool),
      AC0ParityLowerBound.parityWord (HardnessVsRandomnessNW.finVecToWord x) =
        decide (wtVec x % 2 = 1)
  | 0, _ => rfl
  | n + 1, x => by
      let x0 := x 0
      let xt : Fin n → Bool := fun i => x i.succ
      have hword : HardnessVsRandomnessNW.finVecToWord x =
          x0 :: HardnessVsRandomnessNW.finVecToWord xt := by
        simp [HardnessVsRandomnessNW.finVecToWord, List.finRange_succ, x0, xt]
      have hwt : wtVec x = (if x0 then 1 else 0) + wtVec xt := by
        unfold wtVec
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
      rw [hword, AC0ParityLowerBound.parityWord_cons, parityWord_finVecToWord xt, hwt]
      cases x0
      · simp
      · simp only [↓reduceIte, Bool.true_xor]
        cases h : decide (wtVec xt % 2 = 1)
        · have h0 : wtVec xt % 2 = 0 := by have := of_decide_eq_false h; omega
          simp [show (1 + wtVec xt) % 2 = 1 by omega]
        · have h1 : wtVec xt % 2 = 1 := of_decide_eq_true h
          simp [show ¬ ((1 + wtVec xt) % 2 = 1) by omega]

/-- Construct an `n`-bit Hamming-weight threshold circuit (`[wt(x) ≥ k]`) from an exact
`(2 * n + 1)`-bit majority circuit `M` by fixing `n + 1` padding wires. -/
def thFromMaj (n k : Nat) (M : AC0Circ (2 * n + 1)) : AC0Circ n :=
  (M.mapInput (fun i : Fin (2 * n + 1) => ⟨i.val, by omega⟩)).fixCoins (thPadVec n k)

/-- `thFromMaj n k M` is well-formed whenever `M` is well-formed. -/
theorem thFromMaj_wellFormed {n k : Nat} {M : AC0Circ (2 * n + 1)} (hwf : M.WellFormed) :
    (thFromMaj n k M).WellFormed :=
  AC0Circ.fixCoins_wellFormed (AC0Circ.mapInput_wellFormed _ hwf) _

/-- `thFromMaj n k M` preserves `M.depth`. -/
theorem thFromMaj_depth (n k : Nat) (M : AC0Circ (2 * n + 1)) :
    (thFromMaj n k M).depth = M.depth := by
  simp [thFromMaj]

/-- `thFromMaj n k M` preserves `M.size`. -/
theorem thFromMaj_size (n k : Nat) (M : AC0Circ (2 * n + 1)) :
    (thFromMaj n k M).size = M.size := by
  simp [thFromMaj]

/-- Evaluating `thFromMaj n k M` on `x` equals `decide (k ≤ wtVec x)` whenever `k ≤ n + 1` and
`M` computes `majWord` on `2 * n + 1` bits. -/
theorem thFromMaj_eval {n k : Nat} (hk : k ≤ n + 1) {M : AC0Circ (2 * n + 1)}
    (hM : ∀ u : Fin (2 * n + 1) → Bool, M.eval u = majWord (HardnessVsRandomnessNW.finVecToWord u))
    (x : Fin n → Bool) : (thFromMaj n k M).eval x = decide (k ≤ wtVec x) := by
  unfold thFromMaj
  rw [AC0Circ.fixCoins_eval, AC0Circ.mapInput_eval, hM]
  unfold majWord
  rw [HardnessVsRandomnessNW.finVecToWord_length, ← wtVec_wordToFinVec
    (HardnessVsRandomnessNW.finVecToWord_length _),
    HardnessVsRandomnessNW.wordToFinVec_finVecToWord]
  have hwt_cast : wtVec (fun i : Fin (2 * n + 1) => appendVec x (thPadVec n k) ⟨i.val, by omega⟩) =
      wtVec (appendVec x (thPadVec n k)) := by
    unfold wtVec
    refine Finset.card_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro a _ b _ hab
      exact Fin.ext (congrArg (@Fin.val (n + (n + 1))) hab)
    · intro j hj
      exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩
  rw [hwt_cast, wtVec_appendVec, wtVec_thPadVec hk]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

/-- Constant-depth linear-size reduction of `n`-bit `PARITY` to `(2 * n + 1)`-bit `MAJ`:
`⋁_{k odd, k ≤ n} ([wt(x) ≥ k] ∧ ¬[wt(x) ≥ k + 1])`. -/
def parityViaMaj (n : Nat) (M : AC0Circ (2 * n + 1)) : AC0Circ n :=
  let oddKs := (List.range (n + 1)).filter (fun k => decide (k % 2 = 1))
  orMany (oddKs.map fun k => andPair (thFromMaj n k M) (thFromMaj n (k + 1) M).negate)

/-- `parityViaMaj n M` is well-formed whenever `M` is well-formed. -/
theorem parityViaMaj_wellFormed {n : Nat} {M : AC0Circ (2 * n + 1)} (hwf : M.WellFormed) :
    (parityViaMaj n M).WellFormed := by
  apply orMany_wellFormed
  intro C hC
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hC
  exact andPair_wellFormed (thFromMaj_wellFormed hwf)
    (AC0Circ.negate_wellFormed (thFromMaj_wellFormed hwf))

/-- `parityViaMaj n M` has depth at most `M.depth + 2`. -/
theorem parityViaMaj_depth_le (n : Nat) {M : AC0Circ (2 * n + 1)} (hwf : M.WellFormed) :
    (parityViaMaj n M).depth ≤ M.depth + 2 := by
  unfold parityViaMaj
  apply orMany_depth_le
  · intro C hC
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hC
    exact andPair_wellFormed (thFromMaj_wellFormed hwf)
      (AC0Circ.negate_wellFormed (thFromMaj_wellFormed hwf))
  · intro C hC
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hC
    apply andMany_depth_le
    · intro D hD
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl
      · exact thFromMaj_wellFormed hwf
      · exact AC0Circ.negate_wellFormed (thFromMaj_wellFormed hwf)
    · intro D hD
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl
      · rw [thFromMaj_depth]
      · rw [AC0Circ.negate_depth, thFromMaj_depth]

/-- `parityViaMaj n M` has size at most `(n + 1) * (2 * M.size + 1) + 1`. -/
theorem parityViaMaj_size_le (n : Nat) {M : AC0Circ (2 * n + 1)} (hwf : M.WellFormed) :
    (parityViaMaj n M).size ≤ (n + 1) * (2 * M.size + 1) + 1 := by
  unfold parityViaMaj
  rw [orMany_size]
  · refine Nat.add_le_add_right ?_ 1
    have hpair_sz : ∀ k : Nat,
        (andPair (thFromMaj n k M) (thFromMaj n (k + 1) M).negate).size = 2 * M.size + 1 := by
      intro k
      unfold andPair
      rw [andMany_size]
      · simp [thFromMaj_size, AC0Circ.negate_size]; ring
      · intro D hD
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
        rcases hD with rfl | rfl
        · exact thFromMaj_wellFormed hwf
        · exact AC0Circ.negate_wellFormed (thFromMaj_wellFormed hwf)
    have hsum : ∀ l : List Nat,
        ((l.map fun k => andPair (thFromMaj n k M) (thFromMaj n (k + 1) M).negate).map
          AC0Circ.size).sum = l.length * (2 * M.size + 1) := by
      intro l
      induction l with
      | nil => simp
      | cons k ks ih =>
          simp only [List.map_cons, List.sum_cons, hpair_sz k, ih, List.length_cons, Nat.succ_mul]
          omega
    rw [hsum]
    have hlen_le : ((List.range (n + 1)).filter (fun k => decide (k % 2 = 1))).length ≤ n + 1 :=
      le_trans (List.length_filter_le _ _) (by simp)
    exact Nat.mul_le_mul_right _ hlen_le
  · intro C hC
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hC
    exact andPair_wellFormed (thFromMaj_wellFormed hwf)
      (AC0Circ.negate_wellFormed (thFromMaj_wellFormed hwf))

/-- `parityViaMaj n M` computes `parityWord` on all `n`-bit inputs whenever `M` computes
`majWord` on all `(2 * n + 1)`-bit inputs. -/
theorem parityViaMaj_eval {n : Nat} {M : AC0Circ (2 * n + 1)} (hwf : M.WellFormed)
    (hM : ∀ u : Fin (2 * n + 1) → Bool, M.eval u = majWord (HardnessVsRandomnessNW.finVecToWord u))
    (x : Fin n → Bool) :
    (parityViaMaj n M).eval x = AC0ParityLowerBound.parityWord (HardnessVsRandomnessNW.finVecToWord x) := by
  unfold parityViaMaj
  rw [orMany_eval, parityWord_finVecToWord]
  · apply Bool.eq_iff_iff.mpr
    simp only [List.any_map, List.any_eq_true, Function.comp_def, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
    constructor
    · rintro ⟨k, ⟨hk_lt, hk_odd⟩, hev⟩
      rw [andPair_eval (thFromMaj_wellFormed hwf)
        (AC0Circ.negate_wellFormed (thFromMaj_wellFormed hwf)),
        AC0Circ.negate_eval, thFromMaj_eval (by omega) hM, thFromMaj_eval (by omega) hM] at hev
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not] at hev
      have hwt : wtVec x = k := by omega
      rw [hwt]; exact hk_odd
    · intro hodd
      have hwt_lt : wtVec x < n + 1 := by
        have := wtVec_le n x; omega
      refine ⟨wtVec x, ⟨hwt_lt, hodd⟩, ?_⟩
      rw [andPair_eval (thFromMaj_wellFormed hwf)
        (AC0Circ.negate_wellFormed (thFromMaj_wellFormed hwf)),
        AC0Circ.negate_eval, thFromMaj_eval (by omega) hM, thFromMaj_eval (by omega) hM]
      simp
  · intro C hC
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hC
    exact andPair_wellFormed (thFromMaj_wellFormed hwf)
      (AC0Circ.negate_wellFormed (thFromMaj_wellFormed hwf))

private theorem parity_not_from_odd_maj (d A k : Nat)
    (M : ∀ n : Nat, AC0Circ (2 * n + 1))
    (hwf : ∀ n, (M n).WellFormed)
    (hdep : ∀ n, (M n).depth ≤ d)
    (hsz : ∀ n, (M n).size ≤ A * (2 * n + 1 + 2) ^ k)
    (hcomp : ∀ n, ∀ u : Fin (2 * n + 1) → Bool,
      (M n).eval u = majWord (HardnessVsRandomnessNW.finVecToWord u)) : False := by
  have hparity_in_ac0 : InAC0 AC0ParityLowerBound.parityWord := by
    refine ⟨d + 2, 2 ^ (k + 1) * A + 2, k + 1, fun n => parityViaMaj n (M n), ?_, ?_, ?_, ?_⟩
    · intro n; exact parityViaMaj_wellFormed (hwf n)
    · intro n; exact le_trans (parityViaMaj_depth_le n (hwf n)) (Nat.add_le_add_right (hdep n) 2)
    · intro n
      have h1 := parityViaMaj_size_le n (hwf n)
      have h2n3 : 2 * n + 1 + 2 ≤ 2 * (n + 2) := by omega
      have hpow : (2 * n + 1 + 2) ^ k ≤ 2 ^ k * (n + 2) ^ k := by
        calc (2 * n + 1 + 2) ^ k ≤ (2 * (n + 2)) ^ k := Nat.pow_le_pow_left h2n3 k
          _ = 2 ^ k * (n + 2) ^ k := Nat.mul_pow 2 (n + 2) k
      have hMsz : (M n).size ≤ A * (2 ^ k * (n + 2) ^ k) :=
        le_trans (hsz n) (Nat.mul_le_mul_left A hpow)
      have hpow_ge1 : 1 ≤ (n + 2) ^ (k + 1) := Nat.pow_pos (by omega)
      have hpow_succ : (n + 1) * (n + 2) ^ k ≤ (n + 2) ^ (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm ((n + 2) ^ k) (n + 2)]
        exact Nat.mul_le_mul_right ((n + 2) ^ k) (by omega)
      have hn2_le : n + 2 ≤ (n + 2) ^ (k + 1) := by
        conv_lhs => rw [← Nat.pow_one (n + 2)]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      calc (parityViaMaj n (M n)).size
          ≤ (n + 1) * (2 * (M n).size + 1) + 1 := h1
        _ ≤ (n + 1) * (2 * (A * (2 ^ k * (n + 2) ^ k)) + 1) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hMsz) 1)) 1
        _ = (2 ^ (k + 1) * A) * ((n + 1) * (n + 2) ^ k) + (n + 1) + 1 := by
            rw [Nat.pow_succ]; ring
        _ ≤ (2 ^ (k + 1) * A) * (n + 2) ^ (k + 1) + (n + 2) + 1 :=
            Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ hpow_succ) (by omega)) 1
        _ ≤ (2 ^ (k + 1) * A + 2) * (n + 2) ^ (k + 1) := by
            nlinarith
    · intro n w hw
      have hlen := (ConstructiveKarpLipton.mem_wordsOfLen_iff n w).mp hw
      unfold evalWordCirc
      rw [parityViaMaj_eval (hwf n) (hcomp n)]
      rw [HardnessVsRandomnessNW.finVecToWord_wordToFinVec hlen]
  exact ThresholdAndNaturalProofsFrontier.parity_not_in_AC0_3 (inAC0_to_InAC0_3 hparity_in_ac0)

/-- **Unconditional `MAJ ∉ AC⁰` (`exact_maj_not_in_ac0`):**
Exact majority `majWord` cannot be computed by any constant-depth polynomial-size `AC0Circ`
family (since `PARITY` reduces to `MAJ` in `+2` depth and linear blowup). -/
theorem exact_maj_not_in_ac0 : ¬ InAC0 majWord := by
  rintro ⟨d, A, k, M, hwf, hdep, hsz, hev⟩
  refine parity_not_from_odd_maj d A k (fun n => M (2 * n + 1)) (fun n => hwf (2 * n + 1))
    (fun n => hdep (2 * n + 1)) (fun n => hsz (2 * n + 1)) (fun n u => ?_)
  have hu := hev (2 * n + 1) (HardnessVsRandomnessNW.finVecToWord u)
    ((ConstructiveKarpLipton.mem_wordsOfLen_iff _ _).mpr
      (HardnessVsRandomnessNW.finVecToWord_length u))
  simpa [evalWordCirc] using hu

/-- **`ApproxMaj` vs. Exact `MAJ` Separation (`abo84_approx_maj_vs_exact_maj_separation`):**
1. `(1/2 + 1/6, 1/2 - 1/6)`-Promise Approximate Majority is in deterministic depth-`≤ 7`, `O(n^5)`
   `AC⁰` (`abo84_approx_majority_in_ac0`).
2. Exact majority `majWord` is NOT in `AC⁰` (`exact_maj_not_in_ac0`).
3. Contrasted with `ThresholdAndNaturalProofsFrontier.parity_separates_TC0_from_AC0_3`, `PARITY` lies
   in depth-2 linear-size unit-weight `TC⁰ \ AC⁰[3]`. -/
theorem abo84_approx_maj_vs_exact_maj_separation :
    (∃ A : Nat, 1 ≤ A ∧
      ∀ (n : Nat), 1 ≤ n →
        ∃ C : AC0Circ n,
          C.WellFormed ∧ C.depth ≤ 7 ∧ C.size ≤ A * (n + 2) ^ 5 ∧
          (∀ x : Fin n → Bool, HasMajorFraction ((1 : ℚ) / 6) x → C.eval x = true) ∧
          (∀ x : Fin n → Bool, HasMinorFraction ((1 : ℚ) / 6) x → C.eval x = false)) ∧
    ¬ InAC0 majWord ∧
    (ThresholdAndNaturalProofsFrontier.InTC0 AC0ParityLowerBound.parityWord ∧
      ¬ ThresholdAndNaturalProofsFrontier.InAC0_3 AC0ParityLowerBound.parityWord) :=
  ⟨abo84_approx_majority_in_ac0 (by norm_num) (by norm_num), exact_maj_not_in_ac0,
   ⟨ThresholdAndNaturalProofsFrontier.parity_separates_TC0_from_AC0_3.1,
    ThresholdAndNaturalProofsFrontier.parity_separates_TC0_from_AC0_3.2.1⟩⟩

/-- **Exact Sharpness of Two-Sided Amplification (`abo84_inverse_n_additive_gap_around_half_impossible`):**
No constant-depth polynomial-size amplifier can amplify an arbitrary `1 / (4 * m)` additive gap
around `1/2` (even for depth-`≤ 2`, size-`≤ 16 * (m + 2)^4` samplers) to `(1/3, 2/3)` `TwoSidedErr`,
because sampling one coordinate of `majWord` on `2 * n + 1` bits yields a `1 / (4 * (2 * n + 1))`
gap around `1/2`, which would collapse exact `MAJ` into `AC⁰` and contradict `PARITY ∉ AC⁰`. -/
theorem abo84_inverse_n_additive_gap_around_half_impossible :
    ¬ ∃ (d A k : Nat),
      ∀ (m : Nat), 1 ≤ m → ∀ {r : Nat} (C : ProbAC0 m r) (L : (Fin m → Bool) → Bool),
        C.WellFormed → C.depth ≤ 2 → C.size ≤ 16 * (m + 2) ^ 4 →
        TwoSidedErr C L ((1 : ℚ) / 2 - (1 : ℚ) / (4 * m : ℚ))
          ((1 : ℚ) / 2 + (1 : ℚ) / (4 * m : ℚ)) →
        ∃ (r' : Nat) (C' : ProbAC0 m r'),
          C'.WellFormed ∧ C'.depth ≤ d ∧ C'.size ≤ A * (m + 2) ^ k ∧
          TwoSidedErr C' L ((1 : ℚ) / 3) ((2 : ℚ) / 3) := by
  rintro ⟨d, A, k, hamp⟩
  let K0 : Nat := 4 * 2 ^ 42
  have hM : ∀ n : Nat, ∃ M : AC0Circ (2 * n + 1),
      M.WellFormed ∧ M.depth ≤ d + 5 ∧
      M.size ≤ (2048 * (K0 * (42 * A + 1) + 2)) * (2 * n + 1 + 2) ^ (k + 4) ∧
      ∀ u : Fin (2 * n + 1) → Bool, M.eval u = majWord (HardnessVsRandomnessNW.finVecToWord u) := by
    intro n
    let m := 2 * n + 1
    have hm : 1 ≤ m := by omega
    let t := Nat.log2 (4 * m ^ 2) + 1
    have ht_gt : 4 * m ^ 2 < 2 ^ t := Nat.lt_log2_self
    have ht_le : 2 ^ t ≤ 2 * (4 * m ^ 2) := by
      have hlog := Nat.log2_self_le (n := 4 * m ^ 2) (by positivity)
      dsimp only [t]
      rw [Nat.pow_succ, Nat.mul_two]
      omega
    let S := coordSampler m t hm
    have hS_wf : S.WellFormed := coordSampler_wellFormed m t hm
    have hS_dep : S.depth ≤ 2 := coordSampler_depth_le m t hm
    have hS_sz : S.size ≤ 16 * (m + 2) ^ 4 := by
      dsimp only [S]
      rw [coordSampler_size]
      have hm2_ge : m ≤ m + 2 := by omega
      have hpow24 : (m + 2) ^ 2 ≤ (m + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      have hpow_ge1 : 1 ≤ (m + 2) ^ 4 := Nat.pow_pos (by omega)
      calc 2 ^ t + 1 ≤ 8 * m ^ 2 + 1 := by omega
        _ ≤ 8 * (m + 2) ^ 2 + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hm2_ge 2)) 1
        _ ≤ 8 * (m + 2) ^ 4 + (m + 2) ^ 4 := by nlinarith
        _ ≤ 16 * (m + 2) ^ 4 := by omega
    let L_m : (Fin m → Bool) → Bool := fun u => majWord (HardnessVsRandomnessNW.finVecToWord u)
    have herr_S : TwoSidedErr S L_m ((1 : ℚ) / 2 - (1 : ℚ) / (4 * m : ℚ))
        ((1 : ℚ) / 2 + (1 : ℚ) / (4 * m : ℚ)) := by
      intro u
      obtain ⟨hlow, hup⟩ := accProb_coordSampler_bounds m t hm u
      have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
      have h2t_pos : (0 : ℚ) < (2 ^ t : ℚ) := by positivity
      have hm_div : (m : ℚ) / (2 ^ t : ℚ) ≤ (1 : ℚ) / (4 * m : ℚ) := by
        have h4m2 : (4 * m ^ 2 : ℚ) < (2 ^ t : ℚ) := by exact_mod_cast ht_gt
        rw [div_le_div_iff₀ h2t_pos (by positivity)]
        nlinarith
      constructor
      · intro hu
        have hmaj : (n + 1) ≤ wtVec u := by
          unfold L_m majWord at hu
          rw [HardnessVsRandomnessNW.finVecToWord_length, ← wtVec_wordToFinVec
            (HardnessVsRandomnessNW.finVecToWord_length _),
            HardnessVsRandomnessNW.wordToFinVec_finVecToWord] at hu
          simp only [decide_eq_true_eq] at hu
          omega
        have hwt_div : (1 : ℚ) / 2 + (1 : ℚ) / (2 * m : ℚ) ≤ (wtVec u : ℚ) / (m : ℚ) := by
          rw [le_div_iff₀ hm_pos]
          have hq : ((n + 1 : Nat) : ℚ) ≤ (wtVec u : ℚ) := by exact_mod_cast hmaj
          have hm_eq : (m : ℚ) = 2 * (n : ℚ) + 1 := by dsimp only [m]; push_cast; ring
          field_simp [hm_pos.ne']
          push_cast at hq
          linarith
        have heq_q : (1 : ℚ) / (2 * m : ℚ) = 2 * ((1 : ℚ) / (4 * m : ℚ)) := by
          field_simp [hm_pos.ne']; ring
        linarith
      · intro hu
        have hmin : wtVec u ≤ n := by
          unfold L_m majWord at hu
          rw [HardnessVsRandomnessNW.finVecToWord_length, ← wtVec_wordToFinVec
            (HardnessVsRandomnessNW.finVecToWord_length _),
            HardnessVsRandomnessNW.wordToFinVec_finVecToWord] at hu
          simp only [decide_eq_false_iff_not] at hu
          omega
        have hwt_div : (wtVec u : ℚ) / (m : ℚ) ≤ (1 : ℚ) / 2 - (1 : ℚ) / (2 * m : ℚ) := by
          rw [div_le_iff₀ hm_pos]
          have hq : (wtVec u : ℚ) ≤ (n : ℚ) := by exact_mod_cast hmin
          have hm_eq : (m : ℚ) = 2 * (n : ℚ) + 1 := by dsimp only [m]; push_cast; ring
          field_simp [hm_pos.ne']
          linarith
        have heq_q : (1 : ℚ) / (2 * m : ℚ) = 2 * ((1 : ℚ) / (4 * m : ℚ)) := by
          field_simp [hm_pos.ne']; ring
        linarith
    obtain ⟨r', C', hC'_wf, hC'_dep, hC'_sz, hC'_err⟩ :=
      hamp m hm S L_m hS_wf hS_dep hS_sz herr_S
    obtain ⟨r'', C'', hwf'', hdep'', hsz'', herr''⟩ :=
      abo84_poly_gap_amplification (q := 3) (by omega) hC'_wf (by norm_num) (by norm_num)
        (by norm_num) hC'_err.toPromise (m + 1)
    have hdisj : ∀ u : Fin m → Bool, ¬ (L_m u = true ∧ L_m u = false) := fun u ⟨h1, h2⟩ => by
      rw [h1] at h2; cases h2
    have hp0_lt : (1 : ℚ) / 2 ^ (m + 1) < (1 : ℚ) / 2 ^ m := two_pow_n1_lt_two_pow_n m
    have hp1_gt : 1 - (1 : ℚ) / 2 ^ m < 1 - (1 : ℚ) / 2 ^ (m + 1) := by linarith
    obtain ⟨ρ, hD_wf, hD_dep, hD_sz, hD_yes, hD_no⟩ :=
      abo84_derandomize_promise hwf'' hdisj hp0_lt hp1_gt herr''
    refine ⟨_, hD_wf, ?_, ?_, fun u => ?_⟩
    · rw [hD_dep]; exact le_trans hdep'' (Nat.add_le_add_right hC'_dep 5)
    · have hpow_ge1 : 1 ≤ (m + 2) ^ k := Nat.pow_pos (by omega)
      have h42 : 14 * 3 * C'.size + 1 ≤ (42 * A + 1) * (m + 2) ^ k := by
        calc 14 * 3 * C'.size + 1 = 42 * C'.size + 1 := by ring
          _ ≤ 42 * (A * (m + 2) ^ k) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 42 hC'_sz) 1
          _ = (42 * A) * (m + 2) ^ k + 1 := by ring
          _ ≤ (42 * A) * (m + 2) ^ k + 1 * (m + 2) ^ k := Nat.add_le_add_left (by omega) _
          _ = (42 * A + 1) * (m + 2) ^ k := by ring
      have hinner : 4 * 2 ^ (14 * 3) * (14 * 3 * C'.size + 1) + 2 ≤
          (K0 * (42 * A + 1) + 2) * (m + 2) ^ k := by
        calc 4 * 2 ^ (14 * 3) * (14 * 3 * C'.size + 1) + 2
            = K0 * (14 * 3 * C'.size + 1) + 2 := rfl
          _ ≤ K0 * ((42 * A + 1) * (m + 2) ^ k) + 2 :=
              Nat.add_le_add_right (Nat.mul_le_mul_left K0 h42) 2
          _ = (K0 * (42 * A + 1)) * (m + 2) ^ k + 2 := by ring
          _ ≤ (K0 * (42 * A + 1)) * (m + 2) ^ k + 2 * (m + 2) ^ k :=
              Nat.add_le_add_left (Nat.mul_le_mul_left 2 hpow_ge1) _
          _ = (K0 * (42 * A + 1) + 2) * (m + 2) ^ k := by ring
      rw [hD_sz]
      calc C''.size
          ≤ 2048 * (m + 1 + 1) ^ 4 * (4 * 2 ^ (14 * 3) * (14 * 3 * C'.size + 1) + 2) := hsz''
        _ ≤ 2048 * (m + 2) ^ 4 * ((K0 * (42 * A + 1) + 2) * (m + 2) ^ k) := by
            rw [show m + 1 + 1 = m + 2 by omega]
            exact Nat.mul_le_mul_left _ hinner
        _ = (2048 * (K0 * (42 * A + 1) + 2)) * (m + 2) ^ (k + 4) := by
            rw [Nat.pow_add]; ring
    · change (C''.fixCoins ρ).eval u = L_m u
      cases hL : L_m u
      · exact hD_no u hL
      · exact hD_yes u hL
  choose M hM_wf hM_dep hM_sz hM_ev using hM
  exact parity_not_from_odd_maj (d + 5) (2048 * (K0 * (42 * A + 1) + 2)) (k + 4) M
    hM_wf hM_dep hM_sz hM_ev

/-- **Concrete `AND_4(OR_3)` Amplification Witness (`abo84_and4_or3_witness`):**
Applying one `OR_3` layer then one `AND_4` layer maps any `(≤ 1/4, ≥ 3/4)` circuit to exact rational
error bounds `(≤ 1874161 / 16777216, ≥ 15752961 / 16777216)` (`< 1/8` and `> 15/16`) in `+2` depth
and `12 * C.size + 5` gates. -/
theorem abo84_and4_or3_witness {n r : Nat} {C : ProbAC0 n r} (hwf : C.WellFormed)
    {Yes No : (Fin n → Bool) → Prop}
    (herr : PromiseTwoSidedErr C Yes No ((1 : ℚ) / 4) ((3 : ℚ) / 4)) :
    let C' := repAND 4 (repOR 3 C)
    C'.WellFormed ∧ C'.depth ≤ C.depth + 2 ∧ C'.size = 12 * C.size + 5 ∧
    PromiseTwoSidedErr C' Yes No (1874161 / 16777216) (15752961 / 16777216) ∧
    ((1874161 : ℚ) / 16777216 < (1 : ℚ) / 8 ∧ (15 : ℚ) / 16 < (15752961 : ℚ) / 16777216) := by
  obtain ⟨h1, h2, h3, h4⟩ := abo84_and4_or3_check hwf herr
  exact ⟨h1, h2, h3, h4, by norm_num, by norm_num⟩

/-- Explicit concrete depth-`2`, `6`-gate `(1/4, 3/4)`-Approximate Majority witness on `n = 8` inputs:
`OR` over `5` monotone `3`-AND clauses covering every weight-`≥ 6` vector while rejecting every
weight-`≤ 2` vector. -/
def approxMaj8Witness : AC0Circ 8 :=
  let g0 : AC0Gate 8 := .andGate [.input 0 true, .input 1 true, .input 2 true]
  let g1 : AC0Gate 8 := .andGate [.input 3 true, .input 4 true, .input 5 true]
  let g2 : AC0Gate 8 := .andGate [.input 0 true, .input 6 true, .input 7 true]
  let g3 : AC0Gate 8 := .andGate [.input 1 true, .input 6 true, .input 7 true]
  let g4 : AC0Gate 8 := .andGate [.input 2 true, .input 6 true, .input 7 true]
  let topOr : AC0Gate 8 :=
    .orGate [.gate 0 true, .gate 1 true, .gate 2 true, .gate 3 true, .gate 4 true]
  ⟨[g0, g1, g2, g3, g4, topOr], .gate 5 true⟩

private theorem wtVec_fin8 (x : Fin 8 → Bool) :
    wtVec x =
      (if x 0 then 1 else 0) + (if x 1 then 1 else 0) + (if x 2 then 1 else 0) +
      (if x 3 then 1 else 0) + (if x 4 then 1 else 0) + (if x 5 then 1 else 0) +
      (if x 6 then 1 else 0) + (if x 7 then 1 else 0) := by
  unfold wtVec
  rw [Finset.card_filter]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]
  simp only [add_zero, Fin.reduceSucc]
  omega

/-- Specification of `approxMaj8Witness`: well-formed, exact depth `2`, size `6`, accepts every
`x : Fin 8 → Bool` with `HasMajorFraction (1/4) x` (`wtVec x ≥ 6`), and rejects every `x` with
`HasMinorFraction (1/4) x` (`wtVec x ≤ 2`). -/
theorem approxMaj8Witness_spec :
    approxMaj8Witness.WellFormed ∧ approxMaj8Witness.depth = 2 ∧ approxMaj8Witness.size = 6 ∧
    (∀ x : Fin 8 → Bool, HasMajorFraction ((1 : ℚ) / 4) x → approxMaj8Witness.eval x = true) ∧
    (∀ x : Fin 8 → Bool, HasMinorFraction ((1 : ℚ) / 4) x → approxMaj8Witness.eval x = false) := by
  have hwf : approxMaj8Witness.WellFormed :=
    ⟨rfl, fun ⟨i, hi⟩ => match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
      | _ + 6, hi => by simp [approxMaj8Witness] at hi⟩
  have hdep : approxMaj8Witness.depth = 2 := rfl
  have hsz : approxMaj8Witness.size = 6 := rfl
  have hev : ∀ x : Fin 8 → Bool, approxMaj8Witness.eval x =
      ((x 0 && x 1 && x 2) || (x 3 && x 4 && x 5) ||
        (x 0 && x 6 && x 7) || (x 1 && x 6 && x 7) || (x 2 && x 6 && x 7)) := by
    intro x
    simp [approxMaj8Witness, AC0Circ.eval, evalGates, AC0Gate.eval, WireRef.eval, Bool.or_assoc,
      Bool.and_assoc]
  refine ⟨hwf, hdep, hsz, fun x hmaj => ?_, fun x hmin => ?_⟩
  · have hwt : 6 ≤ wtVec x := by
      unfold HasMajorFraction at hmaj
      norm_num at hmaj
      exact hmaj
    rw [wtVec_fin8] at hwt
    rw [hev]
    by_cases h0 : x 0 <;> by_cases h1 : x 1 <;> by_cases h2 : x 2 <;>
      by_cases h6 : x 6 <;> by_cases h7 : x 7 <;> simp [h0, h1, h2, h6, h7] at hwt ⊢ <;>
      by_cases h3 : x 3 <;> by_cases h4 : x 4 <;> by_cases h5 : x 5 <;>
      simp [h3, h4, h5] at hwt ⊢
  · have hwt : wtVec x ≤ 2 := by
      unfold HasMinorFraction at hmin
      norm_num at hmin
      exact hmin
    rw [wtVec_fin8] at hwt
    rw [hev]
    by_cases h0 : x 0 <;> by_cases h1 : x 1 <;> by_cases h2 : x 2 <;>
      by_cases h6 : x 6 <;> by_cases h7 : x 7 <;> simp [h0, h1, h2, h6, h7] at hwt ⊢ <;>
      by_cases h3 : x 3 <;> by_cases h4 : x 4 <;> by_cases h5 : x 5 <;>
      simp [h3, h4, h5] at hwt ⊢

/-- **Single-Layer `OR`/`AND` Impossibility for Two-Sided Error (`abo84_single_layer_or_and_impossibility`):**
A single `OR` repetition layer (`repOR k`, `k ≥ 1`) cannot decrease false-positive probability below
its base probability (`p₀ ≤ accProb (repOR k C) x`), and a single `AND` repetition layer (`repAND k`,
`k ≥ 1`) cannot raise true-positive probability above its base probability (`accProb (repAND k C) x ≤ p₁`).
Applied to a concrete `(1/4, 3/4)` base circuit `B : ProbAC0 1 2`, no single `repOR k` (`k ≥ 1`)
can reduce false-positive error below `1/4` (nor `< 1/3` for `k ≥ 2`, where `≥ 7/16`), and no
single `repAND k` (`k ≥ 1`) can raise acceptance above `3/4` (nor `> 2/3` for `k ≥ 2`, where `≤ 9/16`). -/
theorem abo84_single_layer_or_and_impossibility :
    (∀ {n r k : Nat} {C : ProbAC0 n r}, C.WellFormed → 1 ≤ k → ∀ (x : Fin n → Bool)
      (p₀ : ℚ), p₀ ≤ accProb C x → p₀ ≤ accProb (repOR k C) x) ∧
    (∀ {n r k : Nat} {C : ProbAC0 n r}, C.WellFormed → 1 ≤ k → ∀ (x : Fin n → Bool)
      (p₁ : ℚ), accProb C x ≤ p₁ → accProb (repAND k C) x ≤ p₁) ∧
    ∃ B : ProbAC0 1 2, B.WellFormed ∧
      accProb B (fun _ => false) = (1 : ℚ) / 4 ∧
      accProb B (fun _ => true) = (3 : ℚ) / 4 ∧
      (∀ k ≥ 1, (1 : ℚ) / 4 ≤ accProb (repOR k B) (fun _ => false)) ∧
      (∀ k ≥ 2, (1 : ℚ) / 3 < accProb (repOR k B) (fun _ => false)) ∧
      (∀ k ≥ 1, accProb (repAND k B) (fun _ => true) ≤ (3 : ℚ) / 4) ∧
      (∀ k ≥ 2, accProb (repAND k B) (fun _ => true) < (2 : ℚ) / 3) := by
  have hrepOR_ge : ∀ {n r k : Nat} {C : ProbAC0 n r} (hwf : C.WellFormed) (hk : 1 ≤ k)
      (x : Fin n → Bool) (p₀ : ℚ), p₀ ≤ accProb C x → p₀ ≤ accProb (repOR k C) x := by
    intro n r k C hwf hk x p₀ hp₀
    rw [accProb_repOR k hwf x]
    have hnn : 0 ≤ 1 - accProb C x := by linarith [accProb_le_one C x]
    have hle1 : 1 - accProb C x ≤ 1 := by linarith [accProb_nonneg C x]
    have hpow : (1 - accProb C x) ^ k ≤ 1 - accProb C x := by
      have heq : k = 1 + (k - 1) := by omega
      rw [heq, pow_add, pow_one]
      have h1 : (1 - accProb C x) ^ (k - 1) ≤ 1 := pow_le_one₀ hnn hle1
      nlinarith
    linarith
  have hrepAND_le : ∀ {n r k : Nat} {C : ProbAC0 n r} (hwf : C.WellFormed) (hk : 1 ≤ k)
      (x : Fin n → Bool) (p₁ : ℚ), accProb C x ≤ p₁ → accProb (repAND k C) x ≤ p₁ := by
    intro n r k C hwf hk x p₁ hp₁
    rw [accProb_repAND k hwf x]
    have hnn : 0 ≤ accProb C x := accProb_nonneg C x
    have hle1 : accProb C x ≤ 1 := accProb_le_one C x
    have hpow : (accProb C x) ^ k ≤ accProb C x := by
      have heq : k = 1 + (k - 1) := by omega
      rw [heq, pow_add, pow_one]
      have h1 : (accProb C x) ^ (k - 1) ≤ 1 := pow_le_one₀ hnn hle1
      nlinarith
    linarith
  refine ⟨hrepOR_ge, hrepAND_le, ?_⟩
  let B : ProbAC0 1 2 :=
    ⟨[.andGate [.input 0 true, .input 1 true],
      .andGate [.input 0 true, .input 2 true],
      .andGate [.input 0 false, .input 1 true, .input 2 true],
      .orGate [.gate 0 true, .gate 1 true, .gate 2 true]], .gate 3 true⟩
  have hB_wf : B.WellFormed :=
    ⟨rfl, fun ⟨i, hi⟩ => match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      | _ + 4, hi => by simp [B] at hi⟩
  have hB_f : accProb B (fun _ => false) = (1 : ℚ) / 4 := by
    have hev : ∀ ρ : Fin 2 → Bool, B.eval (appendVec (fun _ : Fin 1 => false) ρ) =
        (ρ 0 && ρ 1) := by
      intro ρ
      simp [B, AC0Circ.eval, evalGates, AC0Gate.eval, WireRef.eval, appendVec]
    unfold accProb
    have hfilt : (Finset.univ.filter (fun ρ : Fin 2 → Bool =>
        B.eval (appendVec (fun _ : Fin 1 => false) ρ) = true)).card = 1 := by
      have h1 : Finset.univ.filter (fun ρ : Fin 2 → Bool =>
          B.eval (appendVec (fun _ : Fin 1 => false) ρ) = true) = {fun _ => true} := by
        ext ρ
        rw [Finset.mem_filter, Finset.mem_singleton]
        simp only [hev, Bool.and_eq_true, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h0, h1⟩; funext j; fin_cases j <;> assumption
        · intro h; rw [h]; simp
      rw [h1, Finset.card_singleton]
    rw [hfilt]
    norm_num
  have hB_t : accProb B (fun _ => true) = (3 : ℚ) / 4 := by
    have hev : ∀ ρ : Fin 2 → Bool, B.eval (appendVec (fun _ : Fin 1 => true) ρ) =
        (ρ 0 || ρ 1) := by
      intro ρ
      simp [B, AC0Circ.eval, evalGates, AC0Gate.eval, WireRef.eval, appendVec]
    unfold accProb
    have hcomp : (Finset.univ.filter (fun ρ : Fin 2 → Bool =>
        B.eval (appendVec (fun _ : Fin 1 => true) ρ) = true)).card + 1 = 4 := by
      have hcompl := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 2 → Bool)))
        (p := fun ρ => B.eval (appendVec (fun _ : Fin 1 => true) ρ) = true)
      have hnot : (Finset.univ.filter (fun ρ : Fin 2 → Bool =>
          ¬ (B.eval (appendVec (fun _ : Fin 1 => true) ρ) = true))) = {fun _ => false} := by
        ext ρ
        rw [Finset.mem_filter, Finset.mem_singleton]
        simp only [hev, Bool.or_eq_true, not_or, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h0, h1⟩; funext j; fin_cases j <;> simp_all
        · intro h; rw [h]; simp
      rw [hnot, Finset.card_singleton, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin] at hcompl
      simpa using hcompl
    have hcard3 : (Finset.univ.filter (fun ρ : Fin 2 → Bool =>
        B.eval (appendVec (fun _ : Fin 1 => true) ρ) = true)).card = 3 := by omega
    rw [hcard3]
    norm_num
  refine ⟨B, hB_wf, hB_f, hB_t, fun k hk => hrepOR_ge hB_wf hk _ _ hB_f.ge,
    fun k hk => ?_, fun k hk => hrepAND_le hB_wf hk _ _ hB_t.le, fun k hk => ?_⟩
  · rw [accProb_repOR k hB_wf, hB_f]
    have h1 : (1 - (1 : ℚ) / 4) ^ k ≤ ((3 : ℚ) / 4) ^ 2 := by
      rw [show 1 - (1 : ℚ) / 4 = (3 : ℚ) / 4 by norm_num]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    linarith [show ((3 : ℚ) / 4) ^ 2 = 9 / 16 by norm_num]
  · rw [accProb_repAND k hB_wf, hB_t]
    have h1 : ((3 : ℚ) / 4) ^ k ≤ ((3 : ℚ) / 4) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    linarith [show ((3 : ℚ) / 4) ^ 2 = 9 / 16 by norm_num]

end SeparationAndWitnesses

end PNP.ABO84RandomizedAC0CollapseTheorem

