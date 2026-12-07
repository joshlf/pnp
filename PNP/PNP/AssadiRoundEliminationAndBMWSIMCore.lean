/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.MNSW98RoundEliminationCore
import PNP.GPWQueryToCommClassLiftingCore
import PNP.CommunicationComplexityClassesCore
import PNP.DobzinskiTaxationCommunicationEquivCore

/-!
# Assadi Round Elimination, Subadditive Interactive Barriers, & Braverman–Mao–Weinberg Simultaneous `XOS` Lower Bounds

This module formalizes multi-round and simultaneous communication lower bounds for combinatorial
auctions:

1. **Iterated `MNSW '98` Round Elimination (`iterated_mnsw_round_elimination`,
   `iterated_blockSelect_round_lb`):**
   - Defines the `r`-round recursive block-selection tower (`IterX`, `IterY`, `iterBlockFn`)
     alternating `MNSW98RoundEliminationCore.blockSelectA` and `blockSelectB`.
   - Applies `mnsw_round_elimination_alice_dist` and `mnsw_round_elimination_bob_dist` inductively
     across all `r` rounds to prove that eliminating `r` rounds of an exact `[b, b]_r` protocol
     leaves a `0`-round protocol with distributional error at most `r * √(b / k)`, forcing
     `k ≤ 4 * r ^ 2 * b` on any `0`-round balanced predicate (`xor`).
2. **Assadi (`EC '17` / `ACM TEAC '20`) Subadditive CA `Ω((1/r) m^{1/(2r+1)})` Lower Bound &
   `DNO` Witnesses:**
   - Defines subadditive valuations (`IsSubadditiveVal`), proves normalized submodular valuations
     are subadditive (`isSubadditive_of_submodular`), and proves Assadi's logarithmic round lower
     bound (`assadi_round_lb_for_const_approx`): beating `(1 / r) * m ^ (1 / (2 * r + 1))`
     within factor `C` forces `Real.log m ≤ (2 * r + 1) * Real.log (C * r)`, i.e.,
     `r = Ω(log m / log log m)` rounds for `O(1)`-approximation.
   - Provides kernel-checked `decide` witnesses (`assadi_vs_dno_witnesses_decide`) comparing
     Assadi's `Ω((1/r) m^{1/(2r+1)})` lower bound against Dobzinski–Nisan–Oren (`DNO '14`)
     `O(r m^{1/(r+1)})` across `m = 64`, `m = 1024`, and `m = 2 ^ 20`.
3. **Braverman–Mao–Weinberg (`SODA '18`) Simultaneous 2-Player `XOS` `3/4` vs. `BXOS` Lower Bound:**
   - Formalizes simultaneous 2-player communication protocols (`SimTwoPlayerProto`) and compiles
     them into `DetCommProtocol` of cost `≤ a + b` (`simTwoPlayerProto_to_detComm`).
   - Formalizes `BXOS` (`B`-bounded `XOS`) valuations (`IsBXOSVal`), proves the kernel-checked
     `3/4` exact gap witness (`bmw_three_quarters_witness_decide`), and proves the unconditional
     `3/4`-approximation `DISJ` simultaneous lower bound (`bmw_sim_xos_design_lb` and
     `bmw_sim_xos_walsh_lb`) for balanced `XOS` clause designs and the explicit Walsh–Hadamard
     family on `m = 2 ^ (t + 1)` items via `GPWQueryToCommClassLiftingCore.disj_bpp_lb`.

## References

- Sepehr Assadi (2017 / 2020), *Combinatorial Auctions Do Need Modest Interaction*, *EC 2017*,
  `doi:10.1145/3033274.3085121`; *ACM Trans. Econ. Comput.* 8(2):Article 11 (2020),
  `doi:10.1145/3381521`.
- Mark Braverman, Jieming Mao, and S. Matthew Weinberg (2018), *On Simultaneous Two-player
  Combinatorial Auctions*, *SODA 2018*, `doi:10.1137/1.9781611975031.146`.
- Peter Bro Miltersen, Noam Nisan, Shmuel Safra, and Avi Wigderson (1998), *On Data Structures
  and Asymmetric Communication Complexity*, *J. Comput. System Sci.* 57(1):37–49,
  `doi:10.1006/jcss.1998.1577`.
- Shahar Dobzinski, Noam Nisan, and Michael Schapira (2010), *Approximation Algorithms for
  Combinatorial Auctions with Complement-Free Bidders*, *Math. Oper. Res.* 35(3),
  `doi:10.1287/moor.1090.0436`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AssadiRoundEliminationAndBMWSIMCore

open scoped BigOperators
open PNP.MNSW98AsymmetricCommCore (Turn AsymDetProto)
open PNP.MNSW98RoundEliminationCore
  (IsDist unifDist prodDist pairDist distErr blockSelectA blockSelectB
    mnsw_round_elimination_alice_dist mnsw_round_elimination_bob_dist
    sqrt_mul_log_two_div_two_le)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost)
open PNP.CommunicationComplexityClassesCore (HasBPPCost countFin)
open PNP.GPWQueryToCommClassLiftingCore (disjFn disj_bpp_lb)
open PNP.DobzinskiTaxationCommunicationEquivCore
  (Valuation Alloc twoBidderAlloc socialWelfare pairProfile pairProfile_zero pairProfile_one
    IsXOSValuation sendBitsAlice sendBitsAlice_ccCost sendBitsAlice_eval
    sendBitsBob sendBitsBob_ccCost sendBitsBob_eval)

/-! ## Section 1: Iterated `MNSW '98` Round Elimination (`MNSW98` → `Assadi '17/'20`) -/

/-- Alice's domain at round `r` and starting turn `t` for the `k`-fold block-selection tower. -/
def IterX (X Y : Type) (k : Nat) : Nat → Turn → Type
  | 0, _ => X
  | r + 1, .alice => Fin k → IterX X Y k r .bob
  | r + 1, .bob => Fin k × IterX X Y k r .alice

/-- Bob's domain at round `r` and starting turn `t` for the `k`-fold block-selection tower. -/
def IterY (X Y : Type) (k : Nat) : Nat → Turn → Type
  | 0, _ => Y
  | r + 1, .alice => Fin k × IterY X Y k r .bob
  | r + 1, .bob => Fin k → IterY X Y k r .alice

-- Fintype instance for `IterX`.
noncomputable instance instFintypeIterX {X Y : Type} [Fintype X] [Fintype Y]
    (k : Nat) : ∀ (r : Nat) (t : Turn), Fintype (IterX X Y k r t)
  | 0, _ => inferInstanceAs (Fintype X)
  | r + 1, .alice =>
      @Pi.instFintype (Fin k) (fun _ => IterX X Y k r .bob)
        (instDecidableEqFin k) (Fin.fintype k) (fun _ => instFintypeIterX k r .bob)
  | r + 1, .bob =>
      @instFintypeProd (Fin k) (IterX X Y k r .alice) (Fin.fintype k)
        (instFintypeIterX k r .alice)

-- Fintype instance for `IterY`.
noncomputable instance instFintypeIterY {X Y : Type} [Fintype X] [Fintype Y]
    (k : Nat) : ∀ (r : Nat) (t : Turn), Fintype (IterY X Y k r t)
  | 0, _ => inferInstanceAs (Fintype Y)
  | r + 1, .alice =>
      @instFintypeProd (Fin k) (IterY X Y k r .bob) (Fin.fintype k)
        (instFintypeIterY k r .bob)
  | r + 1, .bob =>
      @Pi.instFintype (Fin k) (fun _ => IterY X Y k r .alice)
        (instDecidableEqFin k) (Fin.fintype k) (fun _ => instFintypeIterY k r .alice)

/-- Recursive `r`-round block-selection problem over `f : X → Y → α`. -/
def iterBlockFn {X Y α : Type} (f : X → Y → α) (k : Nat) :
    (r : Nat) → (t : Turn) → IterX X Y k r t → IterY X Y k r t → α
  | 0, _, x, y => f x y
  | r + 1, .alice, x, y => blockSelectA (iterBlockFn f k r .bob) k x y
  | r + 1, .bob, x, y => blockSelectB (iterBlockFn f k r .alice) k x y

/-- Induced product distribution on `IterX X Y k r t`. -/
noncomputable def iterDistX {X Y : Type} [Fintype X] [Fintype Y]
    (μX : X → ℝ) (k : Nat) : (r : Nat) → (t : Turn) → IterX X Y k r t → ℝ
  | 0, _, x => μX x
  | r + 1, .alice, x => prodDist (iterDistX μX k r .bob) k x
  | r + 1, .bob, x => pairDist (@unifDist (Fin k) _) (iterDistX μX k r .alice) x

/-- Induced product distribution on `IterY X Y k r t`. -/
noncomputable def iterDistY {X Y : Type} [Fintype X] [Fintype Y]
    (μY : Y → ℝ) (k : Nat) : (r : Nat) → (t : Turn) → IterY X Y k r t → ℝ
  | 0, _, y => μY y
  | r + 1, .alice, y => pairDist (@unifDist (Fin k) _) (iterDistY μY k r .bob) y
  | r + 1, .bob, y => prodDist (iterDistY μY k r .alice) k y

private theorem isDist_congr_fintype {α : Type} {F1 F2 : Fintype α} (p : α → ℝ)
    (h : @IsDist α F1 p) : @IsDist α F2 p := by
  rw [Subsingleton.elim F2 F1]
  exact h

private theorem isDist_iterDistX {X Y : Type} [Fintype X] [Fintype Y]
    {μX : X → ℝ} (hX : IsDist μX) {k : Nat} (hk : 0 < k) :
    ∀ (r : Nat) (t : Turn), IsDist (iterDistX (Y := Y) μX k r t)
  | 0, _ => hX
  | r + 1, .alice =>
      isDist_congr_fintype _
        (PNP.MNSW98RoundEliminationCore.isDist_prodDist
          (isDist_iterDistX (Y := Y) hX hk r .bob) k)
  | r + 1, .bob => by
      have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      exact isDist_congr_fintype _
        (PNP.MNSW98RoundEliminationCore.isDist_pairDist
          (PNP.MNSW98RoundEliminationCore.isDist_unifDist (α := Fin k))
          (isDist_iterDistX (Y := Y) hX hk r .alice))

private theorem isDist_iterDistY {X Y : Type} [Fintype X] [Fintype Y]
    {μY : Y → ℝ} (hY : IsDist μY) {k : Nat} (hk : 0 < k) :
    ∀ (r : Nat) (t : Turn), IsDist (iterDistY (X := X) μY k r t)
  | 0, _ => hY
  | r + 1, .alice => by
      have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      exact isDist_congr_fintype _
        (PNP.MNSW98RoundEliminationCore.isDist_pairDist
          (PNP.MNSW98RoundEliminationCore.isDist_unifDist (α := Fin k))
          (isDist_iterDistY (X := X) hY hk r .bob))
  | r + 1, .bob =>
      isDist_congr_fintype _
        (PNP.MNSW98RoundEliminationCore.isDist_prodDist
          (isDist_iterDistY (X := X) hY hk r .alice) k)

private theorem distErr_eq_of_fintype {X Y α : Type} {F1 F1' : Fintype X} {F2 F2' : Fintype Y}
    [DecidableEq α] {a b r : Nat} {t : Turn} (μX μX' : X → ℝ) (μY μY' : Y → ℝ)
    (P : AsymDetProto X Y α a b r t) (f f' : X → Y → α)
    (hX : μX = μX') (hY : μY = μY') (hf : f = f') :
    @distErr X Y α F1 F2 _ a b r t μX μY P f =
      @distErr X Y α F1' F2' _ a b r t μX' μY' P f' := by
  subst hX; subst hY; subst hf
  rw [Subsingleton.elim F1 F1', Subsingleton.elim F2 F2']

/-- **Iterated `MNSW '98` Round-Elimination Lemma (`iterated_mnsw_round_elimination`):**
Any `r`-round deterministic protocol `P : AsymDetProto _ _ α b b r t` with distributional error
`δ` against `iterBlockFn f k r t` under the induced product distribution yields a `0`-round
deterministic protocol `Q : AsymDetProto X Y α b b 0 (t.afterRounds r)` with distributional error
at most `δ + r * √(b / k)` on `μX × μY`. -/
theorem iterated_mnsw_round_elimination
    {X Y α : Type} [Fintype X] [Fintype Y] [DecidableEq α]
    {b k : Nat} (hk : 0 < k) {μX : X → ℝ} {μY : Y → ℝ}
    (hX : IsDist μX) (hY : IsDist μY) (f : X → Y → α) :
    ∀ (r : Nat) (t : Turn)
      (P : AsymDetProto (IterX X Y k r t) (IterY X Y k r t) α b b r t),
      ∃ Q : AsymDetProto X Y α b b 0 (t.afterRounds r),
        distErr μX μY Q f ≤
          distErr (iterDistX μX k r t) (iterDistY μY k r t) P (iterBlockFn f k r t) +
            (r : ℝ) * Real.sqrt ((b : ℝ) / (k : ℝ))
  | 0, t, P => by
      refine ⟨P, ?_⟩
      simp only [Nat.cast_zero, zero_mul, add_zero]
      exact (distErr_eq_of_fintype _ _ _ _ P _ _ rfl rfl rfl).symm.le
  | r + 1, .alice, P => by
      have hX' := isDist_iterDistX (Y := Y) hX hk r .bob
      have hY' := isDist_iterDistY (X := X) hY hk r .bob
      obtain ⟨Q1, hQ1⟩ := mnsw_round_elimination_alice_dist hk hX' hY' P (iterBlockFn f k r .bob)
      obtain ⟨Q0, hQ0⟩ := iterated_mnsw_round_elimination hk hX hY f r .bob Q1
      refine ⟨Q0, ?_⟩
      have hEq : distErr (prodDist (iterDistX (Y := Y) μX k r .bob) k)
          (pairDist (@unifDist (Fin k) _) (iterDistY (X := X) μY k r .bob)) P
          (blockSelectA (iterBlockFn f k r .bob) k) =
          distErr (iterDistX (Y := Y) μX k (r + 1) .alice)
            (iterDistY (X := X) μY k (r + 1) .alice) P
            (iterBlockFn f k (r + 1) .alice) :=
        distErr_eq_of_fintype _ _ _ _ P _ _ rfl rfl rfl
      rw [hEq] at hQ1
      have hstep := sqrt_mul_log_two_div_two_le b k
      have hcast : ((r + 1 : Nat) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
      dsimp only [Turn.afterRounds, Turn.other]
      rw [hcast]
      linarith
  | r + 1, .bob, P => by
      have hX' := isDist_iterDistX (Y := Y) hX hk r .alice
      have hY' := isDist_iterDistY (X := X) hY hk r .alice
      obtain ⟨Q1, hQ1⟩ := mnsw_round_elimination_bob_dist hk hX' hY' P (iterBlockFn f k r .alice)
      obtain ⟨Q0, hQ0⟩ := iterated_mnsw_round_elimination hk hX hY f r .alice Q1
      refine ⟨Q0, ?_⟩
      have hEq : distErr (pairDist (@unifDist (Fin k) _) (iterDistX (Y := Y) μX k r .alice))
          (prodDist (iterDistY (X := X) μY k r .alice) k) P
          (blockSelectB (iterBlockFn f k r .alice) k) =
          distErr (iterDistX (Y := Y) μX k (r + 1) .bob)
            (iterDistY (X := X) μY k (r + 1) .bob) P
            (iterBlockFn f k (r + 1) .bob) :=
        distErr_eq_of_fintype _ _ _ _ P _ _ rfl rfl rfl
      rw [hEq] at hQ1
      have hstep := sqrt_mul_log_two_div_two_le b k
      have hcast : ((r + 1 : Nat) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
      dsimp only [Turn.afterRounds, Turn.other]
      rw [hcast]
      linarith

private theorem zero_round_xor_distErr_ge_half {b : Nat} {t : Turn}
    (Q : AsymDetProto Bool Bool Bool b b 0 t) :
    (1 / 2 : ℝ) ≤ distErr (@unifDist Bool _) (@unifDist Bool _) Q xor := by
  dsimp only [distErr, unifDist]
  simp only [Fintype.card_bool, Nat.cast_ofNat]
  cases Q with
  | leafA fA =>
      cases h0 : fA false <;> cases h1 : fA true <;>
        simp [AsymDetProto.eval, Fintype.sum_bool, h0, h1, xor] <;> norm_num
  | leafB fB =>
      cases h0 : fB false <;> cases h1 : fB true <;>
        simp [AsymDetProto.eval, Fintype.sum_bool, h0, h1, xor] <;> norm_num

/-- **Unconditional `r`-Round Communication Lower Bound (`iterated_blockSelect_round_lb`):**
Any exact `r`-round `[b, b]_r` deterministic protocol computing the `r`-round `k`-fold block
selection of `xor` (`iterBlockFn xor k r t`) must satisfy `k ≤ 4 * r ^ 2 * b` (i.e., `b ≥ k / (4r²)`). -/
theorem iterated_blockSelect_round_lb {b k r : Nat} (hk : 0 < k) (t : Turn)
    (P : AsymDetProto (IterX Bool Bool k r t) (IterY Bool Bool k r t) Bool b b r t)
    (hComp : P.ComputesFn (iterBlockFn xor k r t)) :
    k ≤ 4 * r ^ 2 * b := by
  have hU : IsDist (@unifDist Bool _) :=
    PNP.MNSW98RoundEliminationCore.isDist_unifDist
  obtain ⟨Q, hQ⟩ := iterated_mnsw_round_elimination hk hU hU xor r t P
  have herr0 : distErr (iterDistX (@unifDist Bool _) k r t)
      (iterDistY (@unifDist Bool _) k r t) P (iterBlockFn xor k r t) = 0 :=
    PNP.MNSW98RoundEliminationCore.distErr_eq_zero_of_computesFn _ _ hComp
  rw [herr0, zero_add] at hQ
  have hhalf := zero_round_xor_distErr_ge_half Q
  have hle : (1 / 2 : ℝ) ≤ (r : ℝ) * Real.sqrt ((b : ℝ) / (k : ℝ)) := le_trans hhalf hQ
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hbnonneg : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hsq : (1 / 4 : ℝ) ≤ (r : ℝ) ^ 2 * ((b : ℝ) / (k : ℝ)) := by
    have hmul := mul_self_le_mul_self (by norm_num) hle
    have hsq_rt : Real.sqrt ((b : ℝ) / (k : ℝ)) * Real.sqrt ((b : ℝ) / (k : ℝ)) =
        (b : ℝ) / (k : ℝ) := Real.mul_self_sqrt (div_nonneg hbnonneg (le_of_lt hkpos))
    calc (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by norm_num
      _ ≤ ((r : ℝ) * Real.sqrt ((b : ℝ) / (k : ℝ))) *
          ((r : ℝ) * Real.sqrt ((b : ℝ) / (k : ℝ))) := hmul
      _ = (r : ℝ) ^ 2 * (Real.sqrt ((b : ℝ) / (k : ℝ)) * Real.sqrt ((b : ℝ) / (k : ℝ))) := by ring
      _ = (r : ℝ) ^ 2 * ((b : ℝ) / (k : ℝ)) := by rw [hsq_rt]
  have hclear : (k : ℝ) ≤ 4 * (r : ℝ) ^ 2 * (b : ℝ) := by
    have hmulk := mul_le_mul_of_nonneg_right hsq (le_of_lt hkpos)
    have hne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
    field_simp at hmulk
    linarith
  exact_mod_cast hclear

/-! ## Section 2: Assadi (`EC '17` / `ACM TEAC '20`) Subadditive CA & `DNO` Witnesses -/

/-- Subadditive (complement-free) valuation: `v (S ∪ T) ≤ v S + v T` for all bundles `S, T`. -/
def IsSubadditiveVal {m : Nat} (v : Finset (Fin m) → ℚ) : Prop :=
  ∀ S T : Finset (Fin m), v (S ∪ T) ≤ v S + v T

/-- Every normalized monotone submodular valuation is subadditive. -/
theorem isSubadditive_of_submodular {m : Nat} (v : Valuation m)
    (hUI : ∀ S T : Finset (Fin m), v.val (S ∪ T) + v.val (S ∩ T) ≤ v.val S + v.val T) :
    IsSubadditiveVal v.val := by
  intro S T
  have h1 := hUI S T
  have h2 : 0 ≤ v.val (S ∩ T) := v.nonneg (S ∩ T)
  linarith

/-- **Assadi (`EC '17` / `ACM TEAC '20`) Round-Complexity Lower Bound for `O(1)`-Approximation:**
If an `r`-round subadditive combinatorial auction protocol achieves approximation ratio `C ≥ 1`
beating Assadi's `Ω((1/r) m^{1/(2r+1)})` lower bound (`(1 / r) * m ^ (1 / (2 * r + 1)) ≤ C` for
`m ≥ 1`, `r ≥ 1`), then `Real.log m ≤ (2 * r + 1) * Real.log (C * r)`, forcing
`r = Ω(log m / log log m)` rounds for every constant `C`. -/
theorem assadi_round_lb_for_const_approx {m r : Nat} {C : ℝ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (_hC : 1 ≤ C)
    (hBeat : (1 / (r : ℝ)) * (m : ℝ) ^ (1 / (2 * (r : ℝ) + 1)) ≤ C) :
    Real.log (m : ℝ) ≤ (2 * (r : ℝ) + 1) * Real.log (C * (r : ℝ)) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have h2r1 : (0 : ℝ) < 2 * (r : ℝ) + 1 := by linarith
  have hpow : (m : ℝ) ^ (1 / (2 * (r : ℝ) + 1)) ≤ C * (r : ℝ) := by
    calc (m : ℝ) ^ (1 / (2 * (r : ℝ) + 1))
        = (1 / (r : ℝ)) * (m : ℝ) ^ (1 / (2 * (r : ℝ) + 1)) * (r : ℝ) := by
            have hne : (r : ℝ) ≠ 0 := ne_of_gt hrpos
            field_simp
      _ ≤ C * (r : ℝ) := mul_le_mul_of_nonneg_right hBeat (le_of_lt hrpos)
  have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (1 / (2 * (r : ℝ) + 1)) := Real.rpow_pos_of_pos hmpos _
  have hlog_le : Real.log ((m : ℝ) ^ (1 / (2 * (r : ℝ) + 1))) ≤ Real.log (C * (r : ℝ)) :=
    Real.log_le_log hpow_pos hpow
  rw [Real.log_rpow hmpos] at hlog_le
  have hmul := mul_le_mul_of_nonneg_left hlog_le (le_of_lt h2r1)
  have hne2 : 2 * (r : ℝ) + 1 ≠ 0 := ne_of_gt h2r1
  have hlhs : (2 * (r : ℝ) + 1) * (1 / (2 * (r : ℝ) + 1) * Real.log (m : ℝ)) = Real.log (m : ℝ) := by
    field_simp
  rwa [hlhs] at hmul

/-- Floor `k`-th root verification predicate `a ^ k ≤ m ∧ m < (a + 1) ^ k`. -/
def IsFloorRoot (k m a : Nat) : Prop :=
  a ^ k ≤ m ∧ m < (a + 1) ^ k

/-- Kernel-checked (`decide`) witnesses comparing Assadi's `(1 / r) * m^{1/(2r+1)}` lower bound
with Dobzinski–Nisan–Oren (`DNO '14`) `r * m^{1/(r+1)}` upper bound across `m = 64`, `m = 1024`,
and `m = 2 ^ 20` (`r = 1, 2`). -/
theorem assadi_vs_dno_witnesses_decide :
    -- `m = 64`: `r = 1` (`4 ≤ 8`), `r = 2` (`(1/2)*2 = 1 < 2*4 = 8`)
    (IsFloorRoot 3 64 4 ∧ IsFloorRoot 2 64 8 ∧ 4 ≤ 1 * 8) ∧
    (IsFloorRoot 5 64 2 ∧ IsFloorRoot 3 64 4 ∧ 2 < 2 * 2 * 4) ∧
    -- `m = 1024`: `r = 1` (`10 ≤ 32`), `r = 2` (`(1/2)*4 = 2 < 2*10 = 20`)
    (IsFloorRoot 3 1024 10 ∧ IsFloorRoot 2 1024 32 ∧ 10 ≤ 1 * 32) ∧
    (IsFloorRoot 5 1024 4 ∧ IsFloorRoot 3 1024 10 ∧ 4 < 2 * 2 * 10) ∧
    -- `m = 2 ^ 20`: `r = 1` (`101 ≤ 1024`), `r = 2` (`(1/2)*16 = 8 < 2*101 = 202`)
    (IsFloorRoot 3 (2 ^ 20) 101 ∧ IsFloorRoot 2 (2 ^ 20) 1024 ∧ 101 ≤ 1 * 1024) ∧
    (IsFloorRoot 5 (2 ^ 20) 16 ∧ IsFloorRoot 3 (2 ^ 20) 101 ∧ 16 < 2 * 2 * 101) := by
  dsimp only [IsFloorRoot]
  decide

/-! ## Section 3: Braverman–Mao–Weinberg (`SODA '18`) Simultaneous `XOS` `3/4` vs. `BXOS` LB -/

/-- Simultaneous two-player communication protocol: Alice sends `a` bits (`msgA`), Bob sends `b`
bits (`msgB`) non-adaptively to a referee (`ref`), with total communication `a + b`. -/
structure SimTwoPlayerProto (X Y Out : Type) (a b : Nat) where
  -- Alice's simultaneous `a`-bit message function.
  msgA : X → Fin (2 ^ a)
  -- Bob's simultaneous `b`-bit message function.
  msgB : Y → Fin (2 ^ b)
  -- Referee's output rule combining both simultaneous messages.
  ref : Fin (2 ^ a) → Fin (2 ^ b) → Out

/-- Evaluate a simultaneous two-player protocol on `(x, y)`. -/
def SimTwoPlayerProto.eval {X Y Out : Type} {a b : Nat}
    (S : SimTwoPlayerProto X Y Out a b) (x : X) (y : Y) : Out :=
  S.ref (S.msgA x) (S.msgB y)

/-- Compile any simultaneous `[a, b]` protocol `S` into a `DetCommProtocol` of cost `≤ a + b`. -/
def simTwoPlayerProto_to_detComm {X Y Out : Type} {a b : Nat}
    (S : SimTwoPlayerProto X Y Out a b) : DetCommProtocol X Y Out :=
  sendBitsAlice a (fun x => (S.msgA x).val) fun iA =>
    sendBitsBob b (fun y => (S.msgB y).val) fun iB =>
      if hA : iA < 2 ^ a then
        if hB : iB < 2 ^ b then .leaf (S.ref ⟨iA, hA⟩ ⟨iB, hB⟩)
        else .leaf (S.ref ⟨iA, hA⟩ ⟨0, Nat.pow_pos (by decide)⟩)
      else .leaf (S.ref ⟨0, Nat.pow_pos (by decide)⟩ ⟨0, Nat.pow_pos (by decide)⟩)

/-- Exact cost and evaluation equivalence of `simTwoPlayerProto_to_detComm`. -/
theorem simTwoPlayerProto_to_detComm_spec {X Y Out : Type} {a b : Nat}
    (S : SimTwoPlayerProto X Y Out a b) :
    (simTwoPlayerProto_to_detComm S).ccCost ≤ a + b ∧
    ∀ x y, (simTwoPlayerProto_to_detComm S).eval x y = S.eval x y := by
  refine ⟨?_, ?_⟩
  · refine sendBitsAlice_ccCost a b _ _ fun iA => ?_
    refine sendBitsBob_ccCost b 0 _ _ fun iB => ?_
    split_ifs <;> exact Nat.le_refl 0
  · intro x y
    dsimp only [simTwoPlayerProto_to_detComm, SimTwoPlayerProto.eval]
    rw [sendBitsAlice_eval, sendBitsBob_eval, Nat.mod_eq_of_lt (S.msgA x).isLt,
      Nat.mod_eq_of_lt (S.msgB y).isLt]
    simp only [(S.msgA x).isLt, (S.msgB y).isLt, ↓reduceDIte, DetCommProtocol.eval]

/-- `B`-bounded `XOS` (`BXOS`) valuation: every supporting additive clause has total weight
at most `B` (contrasting unbounded-clause `XOS` in `BMW '18`). -/
def IsBXOSVal {m : Nat} (v : Valuation m) (B : ℚ) (clauses : List (Fin m → ℚ)) : Prop :=
  IsXOSValuation v clauses ∧ ∀ w ∈ clauses, (∑ j : Fin m, w j) ≤ B

/-- Two-item `BMW '18` integer `XOS` valuation: item `pref` has weight `2`, and the pair `{0, 1}`
also has the uniform `(1, 1)` additive clause. -/
def bmwPairInt (pref : Fin 2) (S : Finset (Fin 2)) : Int :=
  max (if pref ∈ S then 2 else 0) (S.card : Int)

private def allSubsets2 : List (Finset (Fin 2)) :=
  [∅, {0}, {1}, {0, 1}]

/-- Kernel-checked (`decide`) witness of the `3/4` vs. `1` `XOS` simultaneous conflict gap:
- Distinct preferences `(prefA = 0, prefB = 1)` achieve welfare `4`;
- Colliding preferences `(prefA = 0, prefB = 0)` achieve maximum welfare `3` (`3 / 4` ratio). -/
theorem bmw_three_quarters_witness_decide :
    (bmwPairInt 0 {0} + bmwPairInt 1 {1} = 4) ∧
    (allSubsets2.all fun S =>
      decide (bmwPairInt 0 S + bmwPairInt 0 (Finset.univ \ S) ≤ 3)) = true := by
  decide

/-- Balanced `XOS` clause valuation on `2 * k` items induced by family `T : Fin N → Finset (Fin (2*k))`
and selector vector `x : Fin N → Bool` (additive baseline weight `1` per item plus clauses of weight
`2` on `T i` for `x i = true`). -/
def xosDesignVal {k N : Nat} (T : Fin N → Finset (Fin (2 * k)))
    (x : Fin N → Bool) (S : Finset (Fin (2 * k))) : ℚ :=
  max (S.card : ℚ)
    ((List.finRange N).foldr (fun i acc =>
      if x i then max (2 * ((S ∩ T i).card : ℚ)) acc else acc) 0)

/-- Package `xosDesignVal` as a normalized monotone `Valuation (2 * k)`. -/
def xosDesignValuation {k N : Nat} (T : Fin N → Finset (Fin (2 * k)))
    (x : Fin N → Bool) : Valuation (2 * k) where
  val := xosDesignVal T x
  norm_empty := by
    have hfold : ∀ L : List (Fin N),
        (L.foldr (fun i acc =>
          if x i then max (2 * (((∅ : Finset (Fin (2 * k))) ∩ T i).card : ℚ)) acc else acc) 0) = 0 := by
      intro L
      induction L with
      | nil => rfl
      | cons i rest ih =>
          dsimp only [List.foldr_cons]
          rw [ih]
          split_ifs <;> simp
    simp only [xosDesignVal, hfold, Finset.card_empty, Nat.cast_zero, max_self]
  mono {S₁ S₂} hsub := by
    refine max_le_max (by exact_mod_cast Finset.card_le_card hsub) ?_
    have hfold : ∀ L : List (Fin N),
        L.foldr (fun i acc => if x i then max (2 * ((S₁ ∩ T i).card : ℚ)) acc else acc) 0 ≤
        L.foldr (fun i acc => if x i then max (2 * ((S₂ ∩ T i).card : ℚ)) acc else acc) 0 := by
      intro L
      induction L with
      | nil => exact le_rfl
      | cons i rest ih =>
          dsimp only [List.foldr_cons]
          cases x i
          · exact ih
          · simp only [↓reduceIte]
            have hle : 2 * (S₁ ∩ T i).card ≤ 2 * (S₂ ∩ T i).card :=
              Nat.mul_le_mul_left 2 (Finset.card_le_card (Finset.inter_subset_inter hsub Finset.Subset.rfl))
            exact max_le_max (by exact_mod_cast hle) ih
    exact hfold (List.finRange N)

private theorem foldr_max_le_iff {k N : Nat} {T : Fin N → Finset (Fin (2 * k))}
    {x : Fin N → Bool} {S : Finset (Fin (2 * k))} {B : ℚ} (hB : 0 ≤ B) :
    ((List.finRange N).foldr (fun i acc =>
      if x i then max (2 * ((S ∩ T i).card : ℚ)) acc else acc) 0 ≤ B) ↔
    ∀ i : Fin N, x i = true → 2 * ((S ∩ T i).card : ℚ) ≤ B := by
  have hgen : ∀ (L : List (Fin N)),
      ((L.foldr (fun i acc =>
        if x i then max (2 * ((S ∩ T i).card : ℚ)) acc else acc) 0 ≤ B) ↔
      ∀ i ∈ L, x i = true → 2 * ((S ∩ T i).card : ℚ) ≤ B) := by
    intro L
    induction L with
    | nil => simp [hB]
    | cons j rest ih =>
        dsimp only [List.foldr_cons]
        cases hxj : x j
        · simp only [Bool.false_eq_true, ↓reduceIte, ih]
          constructor
          · intro h i hi hxi
            rcases List.mem_cons.mp hi with rfl | hir
            · rw [hxj] at hxi; cases hxi
            · exact h i hir hxi
          · intro h i hi hxi
            exact h i (List.mem_cons_of_mem j hi) hxi
        · simp only [↓reduceIte, max_le_iff, ih]
          constructor
          · rintro ⟨hj, hrest⟩ i hi hxi
            rcases List.mem_cons.mp hi with rfl | hir
            · exact hj
            · exact hrest i hir hxi
          · intro h
            exact ⟨h j List.mem_cons_self hxj,
              fun i hi hxi => h i (List.mem_cons_of_mem j hi) hxi⟩
  simpa [List.mem_finRange] using hgen (List.finRange N)

private theorem foldr_max_ge_of_mem {k N : Nat} {T : Fin N → Finset (Fin (2 * k))}
    {x : Fin N → Bool} {S : Finset (Fin (2 * k))} {i : Fin N} (hxi : x i = true) :
    2 * ((S ∩ T i).card : ℚ) ≤
      (List.finRange N).foldr (fun j acc =>
        if x j then max (2 * ((S ∩ T j).card : ℚ)) acc else acc) 0 := by
  have hgen : ∀ (L : List (Fin N)), i ∈ L →
      2 * ((S ∩ T i).card : ℚ) ≤
      L.foldr (fun j acc =>
        if x j then max (2 * ((S ∩ T j).card : ℚ)) acc else acc) 0 := by
    intro L hiL
    induction L with
    | nil => cases hiL
    | cons j rest ih =>
        dsimp only [List.foldr_cons]
        rcases List.mem_cons.mp hiL with rfl | hir
        · simp only [hxi, ↓reduceIte, le_max_left]
        · split_ifs
          · exact le_trans (ih hir) (le_max_right _ _)
          · exact ih hir
  exact hgen (List.finRange N) (List.mem_finRange i)

/-- **Balanced-Design `XOS` `3/4` vs. `1` Welfare Dichotomy (`xos_design_welfare_dichotomy`):**
For any family `T : Fin N → Finset (Fin (2 * k))` of `k`-subsets with pairwise overlap
`|(T i) ∩ (T j)| ≤ k / 2` for `i ≠ j`:
- If `disjFn N x y = false`, then `∃ a, socialWelfare (vA x, vB y) a = 4 * k`;
- If `disjFn N x y = true`, then EVERY allocation has `socialWelfare (vA x, vB y) a ≤ 3 * k`. -/
theorem xos_design_welfare_dichotomy {k N : Nat}
    (T : Fin N → Finset (Fin (2 * k)))
    (hCard : ∀ i : Fin N, (T i).card = k)
    (hOverlap : ∀ i j : Fin N, i ≠ j → (T i ∩ T j).card ≤ k / 2)
    (x y : Fin N → Bool) :
    (disjFn N x y = false →
      ∃ a : Alloc 2 (2 * k),
        socialWelfare (pairProfile (xosDesignValuation T x)
          (xosDesignValuation (fun j => (T j)ᶜ) y)) a = 4 * (k : ℚ)) ∧
    (disjFn N x y = true →
      ∀ a : Alloc 2 (2 * k),
        socialWelfare (pairProfile (xosDesignValuation T x)
          (xosDesignValuation (fun j => (T j)ᶜ) y)) a ≤ 3 * (k : ℚ)) := by
  refine ⟨?_, ?_⟩
  · intro hfalse
    have hex : ∃ i, x i = true ∧ y i = true := by
      by_contra hno
      push Not at hno
      have htrue : disjFn N x y = true := by
        simp only [disjFn, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
        intro i _
        by_cases hxi : x i = true
        · right; cases hyi : y i; rfl; exact absurd hyi (hno i hxi)
        · left; exact Bool.eq_false_iff.mpr hxi
      rw [htrue] at hfalse
      cases hfalse
    obtain ⟨i, hxi, hyi⟩ := hex
    refine ⟨twoBidderAlloc (T i), ?_⟩
    have hTi_c : ((T i)ᶜ).card = k := by
      rw [Finset.card_compl, Fintype.card_fin, hCard i]; omega
    have hA_ge : 2 * (k : ℚ) ≤ (xosDesignValuation T x).val (T i) := by
      dsimp only [xosDesignValuation, xosDesignVal]
      have h1 := foldr_max_ge_of_mem (T := T) (S := T i) hxi
      rw [Finset.inter_self, hCard i] at h1
      exact le_trans h1 (le_max_right _ _)
    have hA_le : (xosDesignValuation T x).val (T i) ≤ 2 * (k : ℚ) := by
      dsimp only [xosDesignValuation, xosDesignVal]
      refine max_le (by exact_mod_cast (show (T i).card ≤ 2 * k by rw [hCard i]; omega)) ?_
      rw [foldr_max_le_iff (by positivity)]
      intro j _
      have hle : (T i ∩ T j).card ≤ k := le_trans (Finset.card_le_card Finset.inter_subset_left)
        (le_of_eq (hCard i))
      exact_mod_cast Nat.mul_le_mul_left 2 hle
    have hB_ge : 2 * (k : ℚ) ≤
        (xosDesignValuation (fun j => (T j)ᶜ) y).val (T i)ᶜ := by
      dsimp only [xosDesignValuation, xosDesignVal]
      have h1 := foldr_max_ge_of_mem (T := fun j => (T j)ᶜ) (S := (T i)ᶜ) hyi
      rw [Finset.inter_self, hTi_c] at h1
      exact le_trans h1 (le_max_right _ _)
    have hB_le : (xosDesignValuation (fun j => (T j)ᶜ) y).val (T i)ᶜ ≤ 2 * (k : ℚ) := by
      dsimp only [xosDesignValuation, xosDesignVal]
      refine max_le (by exact_mod_cast (show (T i)ᶜ.card ≤ 2 * k by rw [hTi_c]; omega)) ?_
      rw [foldr_max_le_iff (by positivity)]
      intro j _
      have hTic : (T j)ᶜ.card = k := by
        rw [Finset.card_compl, Fintype.card_fin, hCard j]; omega
      have hle : ((T i)ᶜ ∩ (T j)ᶜ).card ≤ k :=
        le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_eq hTic)
      exact_mod_cast Nat.mul_le_mul_left 2 hle
    have hA : (xosDesignValuation T x).val (T i) = 2 * (k : ℚ) := le_antisymm hA_le hA_ge
    have hB : (xosDesignValuation (fun j => (T j)ᶜ) y).val (T i)ᶜ = 2 * (k : ℚ) :=
      le_antisymm hB_le hB_ge
    simp only [socialWelfare, Fin.sum_univ_two, pairProfile_zero, pairProfile_one,
      twoBidderAlloc, ↓reduceIte]
    change (xosDesignValuation T x).val (T i) +
      (xosDesignValuation (fun j => (T j)ᶜ) y).val (T i)ᶜ = 4 * (k : ℚ)
    rw [hA, hB]
    ring
  · intro htrue a
    have hdisj_xy : ∀ i, ¬ (x i = true ∧ y i = true) := by
      intro i ⟨hxi, hyi⟩
      have ha := List.all_eq_true.mp htrue i (List.mem_finRange i)
      simp [hxi, hyi] at ha
    have hdisjAB : Disjoint (a.bundle 0) (a.bundle 1) := a.disjoint (by decide)
    have hsum_card : (a.bundle 0).card + (a.bundle 1).card ≤ 2 * k := by
      rw [← Finset.card_union_of_disjoint hdisjAB]
      have hle := Finset.card_le_univ (a.bundle 0 ∪ a.bundle 1)
      simpa [Fintype.card_fin] using hle
    have hmax_le_2k : ∀ (vT : Fin N → Finset (Fin (2 * k))) (hv : ∀ i, (vT i).card = k)
        (z : Fin N → Bool) (S : Finset (Fin (2 * k))),
        (xosDesignValuation vT z).val S ≤ 2 * (k : ℚ) := by
      intro vT hv z S
      dsimp only [xosDesignValuation, xosDesignVal]
      refine max_le (by exact_mod_cast le_trans (Finset.card_le_univ S) (by simp)) ?_
      rw [foldr_max_le_iff (by positivity)]
      intro i _
      have hle : (S ∩ vT i).card ≤ k :=
        le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_eq (hv i))
      exact_mod_cast Nat.mul_le_mul_left 2 hle
    have hTc : ∀ i, ((T i)ᶜ).card = k := fun i => by
      rw [Finset.card_compl, Fintype.card_fin, hCard i]; omega
    simp only [socialWelfare, Fin.sum_univ_two, pairProfile_zero, pairProfile_one]
    change (xosDesignValuation T x).val (a.bundle 0) +
        (xosDesignValuation (fun j => (T j)ᶜ) y).val (a.bundle 1) ≤ 3 * (k : ℚ)
    dsimp only [xosDesignValuation, xosDesignVal]
    have hfold_ub : ∀ (L : List (Fin N)) (S : Finset (Fin (2 * k)))
        (U : Fin N → Finset (Fin (2 * k))) (z : Fin N → Bool) (B : ℚ), 0 ≤ B →
        (∀ i ∈ L, z i = true → 2 * ((S ∩ U i).card : ℚ) ≤ B) →
        L.foldr (fun i acc => if z i then max (2 * ((S ∩ U i).card : ℚ)) acc else acc) 0 ≤ B := by
      intro L S U z B hB hall
      induction L with
      | nil => exact hB
      | cons i rest ih =>
          dsimp only [List.foldr_cons]
          cases hzi : z i
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ih fun j hj hzj => hall j (List.mem_cons_of_mem i hj) hzj
          · simp only [↓reduceIte, max_le_iff]
            exact ⟨hall i List.mem_cons_self hzi,
              ih fun j hj hzj => hall j (List.mem_cons_of_mem i hj) hzj⟩
    have hfold_elim : ∀ (L : List (Fin N)) (S : Finset (Fin (2 * k)))
        (U : Fin N → Finset (Fin (2 * k))) (z : Fin N → Bool) (B : ℚ),
        (∀ i ∈ L, z i = true → 2 * ((S ∩ U i).card : ℚ) ≤ B) →
        0 ≤ B →
        L.foldr (fun i acc => if z i then max (2 * ((S ∩ U i).card : ℚ)) acc else acc) 0 ≤ B :=
      fun L S U z B hall hB => hfold_ub L S U z B hB hall
    have hcard_plus_clauseB : ∀ j : Fin N,
        ((a.bundle 0).card : ℚ) + 2 * (((a.bundle 1) ∩ (T j)ᶜ).card : ℚ) ≤ 3 * (k : ℚ) := by
      intro j
      have hdisj1 : Disjoint (a.bundle 0) (a.bundle 1 ∩ (T j)ᶜ) :=
        Finset.disjoint_of_subset_right Finset.inter_subset_left hdisjAB
      have hsum1 : (a.bundle 0).card + (a.bundle 1 ∩ (T j)ᶜ).card ≤ 2 * k := by
        rw [← Finset.card_union_of_disjoint hdisj1]
        simpa [Fintype.card_fin] using Finset.card_le_univ (a.bundle 0 ∪ (a.bundle 1 ∩ (T j)ᶜ))
      have hle_k : (a.bundle 1 ∩ (T j)ᶜ).card ≤ k :=
        le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_eq (hTc j))
      have hnat : (a.bundle 0).card + 2 * (a.bundle 1 ∩ (T j)ᶜ).card ≤ 3 * k := by omega
      exact_mod_cast hnat
    have hclauseA_plus_cardB : ∀ i : Fin N,
        2 * (((a.bundle 0) ∩ T i).card : ℚ) + ((a.bundle 1).card : ℚ) ≤ 3 * (k : ℚ) := by
      intro i
      have hdisj1 : Disjoint (a.bundle 0 ∩ T i) (a.bundle 1) :=
        Finset.disjoint_of_subset_left Finset.inter_subset_left hdisjAB
      have hsum1 : (a.bundle 0 ∩ T i).card + (a.bundle 1).card ≤ 2 * k := by
        rw [← Finset.card_union_of_disjoint hdisj1]
        simpa [Fintype.card_fin] using Finset.card_le_univ ((a.bundle 0 ∩ T i) ∪ a.bundle 1)
      have hle_k : (a.bundle 0 ∩ T i).card ≤ k :=
        le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_eq (hCard i))
      have hnat : 2 * (a.bundle 0 ∩ T i).card + (a.bundle 1).card ≤ 3 * k := by omega
      exact_mod_cast hnat
    have hclauses_both : ∀ i j : Fin N, x i = true → y j = true →
        2 * (((a.bundle 0) ∩ T i).card : ℚ) + 2 * (((a.bundle 1) ∩ (T j)ᶜ).card : ℚ) ≤ 3 * (k : ℚ) := by
      intro i j hxi hyj
      have hij : i ≠ j := by
        intro heq; subst heq; exact hdisj_xy i ⟨hxi, hyj⟩
      have hdisj1 : Disjoint (a.bundle 0 ∩ T i) (a.bundle 1 ∩ (T j)ᶜ) :=
        Finset.disjoint_of_subset_left Finset.inter_subset_left
          (Finset.disjoint_of_subset_right Finset.inter_subset_left hdisjAB)
      have hsub_union : (a.bundle 0 ∩ T i) ∪ (a.bundle 1 ∩ (T j)ᶜ) ⊆ T i ∪ (T j)ᶜ :=
        Finset.union_subset
          (Finset.inter_subset_right.trans Finset.subset_union_left)
          (Finset.inter_subset_right.trans Finset.subset_union_right)
      have hcard_u : (a.bundle 0 ∩ T i).card + (a.bundle 1 ∩ (T j)ᶜ).card ≤ (T i ∪ (T j)ᶜ).card := by
        rw [← Finset.card_union_of_disjoint hdisj1]
        exact Finset.card_le_card hsub_union
      have hsplit : (T i ∪ (T j)ᶜ).card + (T i ∩ (T j)ᶜ).card = (T i).card + ((T j)ᶜ).card :=
        Finset.card_union_add_card_inter (T i) (T j)ᶜ
      have hTi_split : (T i ∩ T j).card + (T i ∩ (T j)ᶜ).card = (T i).card := by
        have hdisj_t : Disjoint (T i ∩ T j) (T i ∩ (T j)ᶜ) := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          exact (Finset.mem_compl.mp (Finset.mem_inter.mp hu2).2) (Finset.mem_inter.mp hu1).2
        rw [← Finset.card_union_of_disjoint hdisj_t]
        congr 1
        ext u
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
        tauto
      have hov := hOverlap i j hij
      have hci := hCard i
      have hcj := hTc j
      have hnat : 2 * (a.bundle 0 ∩ T i).card + 2 * (a.bundle 1 ∩ (T j)ᶜ).card ≤ 3 * k := by omega
      exact_mod_cast hnat
    have hAB_card : ((a.bundle 0).card : ℚ) + ((a.bundle 1).card : ℚ) ≤ 3 * (k : ℚ) := by
      have hnat : (a.bundle 0).card + (a.bundle 1).card ≤ 3 * k := by omega
      exact_mod_cast hnat
    have hA_plus_Bfold : ((a.bundle 0).card : ℚ) +
        (List.finRange N).foldr (fun j acc =>
          if y j then max (2 * (((a.bundle 1) ∩ (T j)ᶜ).card : ℚ)) acc else acc) 0 ≤ 3 * (k : ℚ) := by
      have hle : (List.finRange N).foldr (fun j acc =>
          if y j then max (2 * (((a.bundle 1) ∩ (T j)ᶜ).card : ℚ)) acc else acc) 0 ≤
          3 * (k : ℚ) - ((a.bundle 0).card : ℚ) := by
        refine hfold_elim _ _ _ _ _ (fun j _ _ => ?_) ?_
        · linarith [hcard_plus_clauseB j]
        · have hle3 : ((a.bundle 0).card : ℚ) ≤ 3 * (k : ℚ) := by
            have hnat : (a.bundle 0).card ≤ 3 * k := by omega
            exact_mod_cast hnat
          linarith
      linarith
    have hA_plus_B : ((a.bundle 0).card : ℚ) +
        max ((a.bundle 1).card : ℚ) ((List.finRange N).foldr (fun j acc =>
          if y j then max (2 * (((a.bundle 1) ∩ (T j)ᶜ).card : ℚ)) acc else acc) 0) ≤ 3 * (k : ℚ) := by
      have h1 : max ((a.bundle 1).card : ℚ) ((List.finRange N).foldr (fun j acc =>
          if y j then max (2 * (((a.bundle 1) ∩ (T j)ᶜ).card : ℚ)) acc else acc) 0) ≤
          3 * (k : ℚ) - ((a.bundle 0).card : ℚ) := max_le (by linarith) (by linarith)
      linarith
    have hAfold_plus_B : (List.finRange N).foldr (fun i acc =>
          if x i then max (2 * (((a.bundle 0) ∩ T i).card : ℚ)) acc else acc) 0 +
        max ((a.bundle 1).card : ℚ) ((List.finRange N).foldr (fun j acc =>
          if y j then max (2 * (((a.bundle 1) ∩ (T j)ᶜ).card : ℚ)) acc else acc) 0) ≤ 3 * (k : ℚ) := by
      have hB_nonneg : 0 ≤ max ((a.bundle 1).card : ℚ) ((List.finRange N).foldr (fun j acc =>
          if y j then max (2 * (((a.bundle 1) ∩ (T j)ᶜ).card : ℚ)) acc else acc) 0) :=
        le_max_of_le_left (Nat.cast_nonneg _)
      have hB_le : max ((a.bundle 1).card : ℚ) ((List.finRange N).foldr (fun j acc =>
          if y j then max (2 * (((a.bundle 1) ∩ (T j)ᶜ).card : ℚ)) acc else acc) 0) ≤ 3 * (k : ℚ) :=
        le_trans (hmax_le_2k (fun j => (T j)ᶜ) hTc y (a.bundle 1)) (by
          have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k; linarith)
      have hle : (List.finRange N).foldr (fun i acc =>
          if x i then max (2 * (((a.bundle 0) ∩ T i).card : ℚ)) acc else acc) 0 ≤
          3 * (k : ℚ) - max ((a.bundle 1).card : ℚ) ((List.finRange N).foldr (fun j acc =>
            if y j then max (2 * (((a.bundle 1) ∩ (T j)ᶜ).card : ℚ)) acc else acc) 0) := by
        refine hfold_elim _ _ _ _ _ (fun i _ hxi => ?_) (by linarith)
        have hsub : max ((a.bundle 1).card : ℚ) ((List.finRange N).foldr (fun j acc =>
            if y j then max (2 * (((a.bundle 1) ∩ (T j)ᶜ).card : ℚ)) acc else acc) 0) ≤
            3 * (k : ℚ) - 2 * (((a.bundle 0) ∩ T i).card : ℚ) := by
          refine max_le (by linarith [hclauseA_plus_cardB i]) ?_
          refine hfold_elim _ _ _ _ _ (fun j _ hyj => ?_) ?_
          · linarith [hclauses_both i j hxi hyj]
          · have hle3 : 2 * (((a.bundle 0) ∩ T i).card : ℚ) ≤ 3 * (k : ℚ) := by
              have hnat : 2 * (a.bundle 0 ∩ T i).card ≤ 3 * k := by
                have hle_k : (a.bundle 0 ∩ T i).card ≤ k :=
                  le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_eq (hCard i))
                omega
              exact_mod_cast hnat
            linarith
        linarith
      linarith
    have hfin : max ((a.bundle 0).card : ℚ) ((List.finRange N).foldr (fun i acc =>
          if x i then max (2 * (((a.bundle 0) ∩ T i).card : ℚ)) acc else acc) 0) ≤
        3 * (k : ℚ) - max ((a.bundle 1).card : ℚ) ((List.finRange N).foldr (fun j acc =>
          if y j then max (2 * (((a.bundle 1) ∩ (T j)ᶜ).card : ℚ)) acc else acc) 0) :=
      max_le (by linarith) (by linarith)
    linarith

/-- **Braverman–Mao–Weinberg (`SODA '18`) Simultaneous `XOS` `3/4`-Approximation Lower Bound:**
For any family `T : Fin (192 * r - 1) → Finset (Fin (2 * k))` (`1 ≤ k`, `1 ≤ r`) of `k`-subsets with
pairwise intersection `≤ k / 2`, any simultaneous `[a, b]` protocol `S` distinguishing optimal
`XOS` welfare `4 * k` from `≤ 3 * k` (`3/4`-gap) satisfies `r ≤ 120 * (a + b) + 6`. -/
theorem bmw_sim_xos_design_lb {k r a b : Nat} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (T : Fin (192 * r - 1) → Finset (Fin (2 * k)))
    (hCard : ∀ i, (T i).card = k)
    (hOverlap : ∀ i j, i ≠ j → (T i ∩ T j).card ≤ k / 2)
    (S : SimTwoPlayerProto (Fin (192 * r - 1) → Bool) (Fin (192 * r - 1) → Bool) Bool a b)
    (hDec : ∀ x y,
      (S.eval x y = false ↔ ∃ alloc : Alloc 2 (2 * k),
        socialWelfare (pairProfile (xosDesignValuation T x)
          (xosDesignValuation (fun j => (T j)ᶜ) y)) alloc = 4 * (k : ℚ))) :
    r ≤ 120 * (a + b) + 6 := by
  have hPeq : S.eval = disjFn (192 * r - 1) := by
    funext x y
    have hd := xos_design_welfare_dichotomy T hCard hOverlap x y
    cases hxy : disjFn (192 * r - 1) x y
    · by_contra hne
      have hSt : S.eval x y = true := Bool.eq_true_of_not_eq_false hne
      obtain ⟨alloc, ha⟩ := hd.1 hxy
      have hSf := (hDec x y).mpr ⟨alloc, ha⟩
      rw [hSf] at hSt
      cases hSt
    · by_contra hne
      have hSf : S.eval x y = false := Bool.eq_false_iff.mpr hne
      obtain ⟨alloc, ha⟩ := (hDec x y).mp hSf
      have hle := hd.2 hxy alloc
      have hpos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
      linarith
  obtain ⟨hcost, heval⟩ := simTwoPlayerProto_to_detComm_spec S
  have hCC : HasCCCost (disjFn (192 * r - 1)) (a + b) := by
    refine ⟨simTwoPlayerProto_to_detComm S, hcost, fun x y => ?_⟩
    rw [heval, hPeq]
  have hBPP : HasBPPCost (disjFn (192 * r - 1)) (a + b) := by
    obtain ⟨π, hc, hcomp⟩ := hCC
    refine ⟨⟨1, by decide, fun _ => π, a + b, fun _ => hc⟩, le_rfl, fun x y => ?_⟩
    have h0 : countFin (fun _ : Fin 1 => π.eval x y != disjFn (192 * r - 1) x y) = 0 := by
      dsimp only [countFin]
      apply Finset.card_eq_zero.mpr
      ext z
      simp [hcomp x y]
    change 3 * countFin (fun _ : Fin 1 => π.eval x y != disjFn (192 * r - 1) x y) ≤ 1
    rw [h0]
    omega
  exact disj_bpp_lb hr hBPP

/-- Bitwise inner-product parity over the lowest `n` bits of `mask` and `idx`. -/
def walshParity : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | b + 1, mask, idx =>
      xor (walshParity b mask idx) (Nat.testBit mask b && Nat.testBit idx b)

private theorem walshParity_xor_single_bit_gen (b mask idx bit : Nat) :
    walshParity b mask (idx ^^^ 2 ^ bit) =
      if bit < b ∧ Nat.testBit mask bit then !walshParity b mask idx else walshParity b mask idx := by
  induction b with
  | zero => simp [walshParity]
  | succ b ih =>
      dsimp only [walshParity]
      have htest : Nat.testBit (idx ^^^ 2 ^ bit) b =
          if b = bit then !Nat.testBit idx b else Nat.testBit idx b := by
        rw [Nat.testBit_xor, Nat.testBit_two_pow]
        split_ifs with heq
        · subst heq; simp
        · simp [Ne.symm heq]
      rw [ih, htest]
      by_cases hbb : b = bit
      · subst hbb
        have hlt : ¬ b < b := Nat.lt_irrefl b
        simp only [hlt, false_and, ↓reduceIte, Nat.lt_succ_self, true_and]
        cases Nat.testBit mask b <;> cases Nat.testBit idx b <;> cases walshParity b mask idx <;> rfl
      · have hiff : (bit < b + 1) ↔ (bit < b) := by omega
        simp only [hiff, hbb, ↓reduceIte]
        by_cases hcond : bit < b ∧ Nat.testBit mask bit
        · simp only [hcond, ↓reduceIte]
          cases walshParity b mask idx <;> cases (Nat.testBit mask b && Nat.testBit idx b) <;> rfl
        · simp only [hcond, ↓reduceIte]

private theorem xor_two_pow_lt {n x bit : Nat} (hx : x < 2 ^ n) (hb : bit < n) :
    x ^^^ 2 ^ bit < 2 ^ n :=
  Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) hb)

private theorem exists_diff_bit {n a b : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hne : a ≠ b) :
    ∃ bit < n, Nat.testBit a bit ≠ Nat.testBit b bit := by
  by_contra hno
  push Not at hno
  apply hne
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · exact hno k hk
  · have h1 : Nat.testBit a k = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 : Nat.testBit b k = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h1, h2]

/-- Explicit Walsh–Hadamard `k`-subset family on `2 * k = 2 ^ (t + 1)` items indexed by
nonzero masks `1 ≤ i + 1 < 2 ^ (t + 1)`. -/
def walshSet (t : Nat) (i : Fin (2 ^ (t + 1) - 1)) : Finset (Fin (2 ^ (t + 1))) :=
  Finset.univ.filter fun j => walshParity (t + 1) (i.val + 1) j.val

private theorem walshSet_card_aux (t : Nat) (mask : Nat) (hm_pos : 1 ≤ mask)
    (hm_lt : mask < 2 ^ (t + 1)) :
    (Finset.univ.filter fun j : Fin (2 ^ (t + 1)) =>
      walshParity (t + 1) mask j.val = true).card = 2 ^ t := by
  have h0_lt : 0 < 2 ^ (t + 1) := Nat.pow_pos (by decide)
  obtain ⟨bit, hbit, htb⟩ := exists_diff_bit hm_lt h0_lt (by omega)
  have hmask_bit : Nat.testBit mask bit = true := by
    simp only [Nat.zero_testBit, ne_eq, Bool.not_eq_false] at htb
    exact htb
  let S := Finset.univ.filter fun j : Fin (2 ^ (t + 1)) => walshParity (t + 1) mask j.val = true
  let S' := Finset.univ.filter fun j : Fin (2 ^ (t + 1)) => walshParity (t + 1) mask j.val = false
  let φ : Fin (2 ^ (t + 1)) → Fin (2 ^ (t + 1)) :=
    fun j => ⟨j.val ^^^ 2 ^ bit, xor_two_pow_lt j.isLt hbit⟩
  have hφ_inv : ∀ j, φ (φ j) = j := fun j => by
    apply Fin.ext
    simp [φ, Nat.xor_assoc]
  have hφ_flip : ∀ j, walshParity (t + 1) mask (φ j).val = !walshParity (t + 1) mask j.val := by
    intro j
    dsimp only [φ]
    rw [walshParity_xor_single_bit_gen (t + 1) mask j.val bit]
    simp [hbit, hmask_bit]
  have hcard_eq : S.card = S'.card := by
    refine Finset.card_bij (fun j _ => φ j) ?_ ?_ ?_
    · intro j hj
      simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [hφ_flip j, hj]
      rfl
    · intro j₁ _ j₂ _ h
      have := congrArg φ h
      rwa [hφ_inv, hφ_inv] at this
    · intro j' hj'
      refine ⟨φ j', ?_, hφ_inv j'⟩
      simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
      rw [hφ_flip j', hj']
      rfl
  have hsum : S.card + S'.card = 2 ^ (t + 1) := by
    have hdisj : Disjoint S S' := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      rw [hj1] at hj2
      cases hj2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hu : S ∪ S' = Finset.univ := by
      ext j
      simp only [S, S', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases walshParity (t + 1) mask j.val <;> simp
    rw [hu, Finset.card_univ, Fintype.card_fin]
  have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
  have hsum2 : S.card + S'.card = 2 * 2 ^ t := hsum.trans hpow
  have h2S : 2 * S.card = 2 * 2 ^ t := by
    calc 2 * S.card = S.card + S'.card := by rw [hcard_eq, Nat.two_mul]
      _ = 2 * 2 ^ t := hsum2
  exact Nat.eq_of_mul_eq_mul_left (by decide) h2S

/-- Every `walshSet t i` has exact cardinality `2 ^ t`. -/
theorem walshSet_card (t : Nat) (i : Fin (2 ^ (t + 1) - 1)) :
    (walshSet t i).card = 2 ^ t := by
  have hm_lt : i.val + 1 < 2 ^ (t + 1) := by
    have hi := i.isLt
    have hpos : 1 ≤ 2 ^ (t + 1) := Nat.pow_pos (by decide)
    omega
  exact walshSet_card_aux t (i.val + 1) (by omega) hm_lt

/-- Distinct Walsh–Hadamard sets `walshSet t i` and `walshSet t j` (`i ≠ j`) intersect in at
most `2 ^ t / 2` items. -/
theorem walshSet_inter_le (t : Nat) (i j : Fin (2 ^ (t + 1) - 1)) (hij : i ≠ j) :
    (walshSet t i ∩ walshSet t j).card ≤ 2 ^ t / 2 := by
  cases t with
  | zero =>
      exfalso
      apply hij
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      omega
  | succ t' =>
      have hpos : 1 ≤ 2 ^ (t' + 1 + 1) := Nat.pow_pos (by decide)
      have hi_lt : i.val + 1 < 2 ^ (t' + 1 + 1) := by have := i.isLt; omega
      have hj_lt : j.val + 1 < 2 ^ (t' + 1 + 1) := by have := j.isLt; omega
      have hne : i.val + 1 ≠ j.val + 1 := fun h => hij (Fin.ext (by omega))
      obtain ⟨bit, hbit, htb⟩ := exists_diff_bit hi_lt hj_lt hne
      let flipBoth : ∀ (a b : Nat), 1 ≤ b → b < 2 ^ (t' + 1 + 1) →
          Nat.testBit a bit = true → Nat.testBit b bit = false →
          (Finset.univ.filter fun x : Fin (2 ^ (t' + 1 + 1)) =>
            walshParity (t' + 1 + 1) a x.val = true ∧
            walshParity (t' + 1 + 1) b x.val = true).card ≤ 2 ^ (t' + 1) / 2 := by
        intro a b hb_pos hb_lt ha_t hb_f
        let A := Finset.univ.filter fun x : Fin (2 ^ (t' + 1 + 1)) =>
          walshParity (t' + 1 + 1) a x.val = true ∧
          walshParity (t' + 1 + 1) b x.val = true
        let B := Finset.univ.filter fun x : Fin (2 ^ (t' + 1 + 1)) =>
          walshParity (t' + 1 + 1) a x.val = false ∧
          walshParity (t' + 1 + 1) b x.val = true
        let C := Finset.univ.filter fun x : Fin (2 ^ (t' + 1 + 1)) =>
          walshParity (t' + 1 + 1) b x.val = true
        let φ : Fin (2 ^ (t' + 1 + 1)) → Fin (2 ^ (t' + 1 + 1)) :=
          fun x => ⟨x.val ^^^ 2 ^ bit, xor_two_pow_lt x.isLt hbit⟩
        have hφ_inv : ∀ x, φ (φ x) = x := fun x => Fin.ext (by simp [φ, Nat.xor_assoc])
        have hφ_a : ∀ x, walshParity (t' + 1 + 1) a (φ x).val =
            !walshParity (t' + 1 + 1) a x.val := by
          intro x; dsimp only [φ]; rw [walshParity_xor_single_bit_gen]; simp [hbit, ha_t]
        have hφ_b : ∀ x, walshParity (t' + 1 + 1) b (φ x).val =
            walshParity (t' + 1 + 1) b x.val := by
          intro x; dsimp only [φ]; rw [walshParity_xor_single_bit_gen]; simp [hb_f]
        have hAB : A.card = B.card := by
          refine Finset.card_bij (fun x _ => φ x) ?_ ?_ ?_
          · intro x hx
            simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            rw [hφ_a, hφ_b, hx.1, hx.2]
            exact ⟨rfl, rfl⟩
          · intro x₁ _ x₂ _ h
            have := congrArg φ h
            rwa [hφ_inv, hφ_inv] at this
          · intro x' hx'
            refine ⟨φ x', ?_, hφ_inv x'⟩
            simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hx' ⊢
            rw [hφ_a, hφ_b, hx'.1, hx'.2]
            exact ⟨rfl, rfl⟩
        have hsum : A.card + B.card = C.card := by
          have hdisj : Disjoint A B := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
            rw [hx1.1] at hx2; cases hx2.1
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1
          ext x
          simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases walshParity (t' + 1 + 1) a x.val <;> simp
        have hC_eq : C.card = 2 ^ (t' + 1) := walshSet_card_aux (t' + 1) b hb_pos hb_lt
        have hA_eq : A.card * 2 = 2 ^ (t' + 1) := by
          calc A.card * 2 = A.card + B.card := by rw [hAB, Nat.mul_two]
            _ = C.card := hsum
            _ = 2 ^ (t' + 1) := hC_eq
        exact (Nat.le_div_iff_mul_le (by decide)).mpr hA_eq.le
      cases hbi : Nat.testBit (i.val + 1) bit <;> cases hbj : Nat.testBit (j.val + 1) bit
      · rw [hbi, hbj] at htb; exact absurd rfl htb
      · have hsub : walshSet (t' + 1) i ∩ walshSet (t' + 1) j =
            Finset.univ.filter fun x : Fin (2 ^ (t' + 1 + 1)) =>
              walshParity (t' + 1 + 1) (j.val + 1) x.val = true ∧
              walshParity (t' + 1 + 1) (i.val + 1) x.val = true := by
          ext x; simp [walshSet, Finset.mem_inter, and_comm]
        rw [hsub]
        exact flipBoth (j.val + 1) (i.val + 1) (by omega) hi_lt hbj hbi
      · have hsub : walshSet (t' + 1) i ∩ walshSet (t' + 1) j =
            Finset.univ.filter fun x : Fin (2 ^ (t' + 1 + 1)) =>
              walshParity (t' + 1 + 1) (i.val + 1) x.val = true ∧
              walshParity (t' + 1 + 1) (j.val + 1) x.val = true := by
          ext x; simp [walshSet, Finset.mem_inter]
        rw [hsub]
        exact flipBoth (i.val + 1) (j.val + 1) (by omega) hj_lt hbi hbj
      · rw [hbi, hbj] at htb; exact absurd rfl htb

/-- **Explicit Walsh–Hadamard Simultaneous `XOS` `3/4`-Approximation Lower Bound
(`bmw_sim_xos_walsh_lb`):**
Instantiates `bmw_sim_xos_design_lb` on the explicit Walsh–Hadamard family `walshSet t` over
`m = 2 ^ (t + 1) = 2 * 2 ^ t` items (`192 * r - 1 ≤ 2 ^ (t + 1) - 1`), proving unconditionally
that any simultaneous `[a, b]` protocol distinguishing `4 * 2^t` vs `≤ 3 * 2^t` satisfies
`r ≤ 120 * (a + b) + 6`. -/
theorem bmw_sim_xos_walsh_lb {t r a b : Nat} (hr : 1 ≤ r)
    (hEmb : 192 * r - 1 ≤ 2 ^ (t + 1) - 1)
    (T : Fin (192 * r - 1) → Finset (Fin (2 * 2 ^ t)))
    (hT : ∀ i : Fin (192 * r - 1),
      T i = (walshSet t ⟨i.val, lt_of_lt_of_le i.isLt hEmb⟩).map
        ⟨fun x => ⟨x.val, lt_of_lt_of_eq x.isLt (by rw [Nat.pow_succ, Nat.mul_comm])⟩,
          fun x y h => Fin.ext (Fin.mk.inj h)⟩)
    (S : SimTwoPlayerProto (Fin (192 * r - 1) → Bool) (Fin (192 * r - 1) → Bool) Bool a b)
    (hDec : ∀ x y,
      (S.eval x y = false ↔ ∃ alloc : Alloc 2 (2 * 2 ^ t),
        socialWelfare (pairProfile (xosDesignValuation T x)
          (xosDesignValuation (fun j => (T j)ᶜ) y)) alloc = 4 * ((2 ^ t : Nat) : ℚ))) :
    r ≤ 120 * (a + b) + 6 := by
  have hk : 1 ≤ 2 ^ t := Nat.pow_pos (by decide)
  have hCard : ∀ i, (T i).card = 2 ^ t := fun i => by
    rw [hT i, Finset.card_map]
    exact walshSet_card t _
  have hOverlap : ∀ i j, i ≠ j → (T i ∩ T j).card ≤ 2 ^ t / 2 := fun i j hij => by
    rw [hT i, hT j, ← Finset.map_inter, Finset.card_map]
    apply walshSet_inter_le t
    intro heq
    apply hij
    apply Fin.ext
    simpa using congrArg Fin.val heq
  exact bmw_sim_xos_design_lb hk hr T hCard hOverlap S hDec

end PNP.AssadiRoundEliminationAndBMWSIMCore