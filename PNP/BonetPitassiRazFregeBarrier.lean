/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache License 2.0 or MIT license as described in the file LICENSE.
-/

import PNP.BonetPitassiRazRepSqProof
import PNP.FregeTreeAndLogDepthEquiv
import PNP.BoundedDepthFregeAndInterpolation
import PNP.PudlakRealMonotoneCore
import PNP.EFTFNPCanonicalPair

/-!
# Bonet–Pitassi–Raz (2000) and Krajíček–Pudlák (1998) Diffie–Hellman Non-Interpolation Barrier

This module formalizes the number-theoretic cryptographic feasible-interpolation barrier of
**Bonet, Pitassi & Raz (2000, SICOMP / FOCS'97)** and **Krajíček & Pudlák (1998, JSL)** for
unrestricted DAG Frege, tree-like Frege, and logarithmic-depth `NC¹`-Frege:

1. **Diffie–Hellman Split Formula & Pure Frege Unsatisfiability (`Section 1`):**
   - Defines Alice's and Bob's repeated-squaring verification formulas `aliceDHForm` and `bobDHForm`
     over shared `(X, Y)` and disjoint private repeated-squaring transcripts `privA, privB`.
   - Proves polynomial-size unrestricted DAG Frege refutations (`frege_proves_dh_formula_unsat`)
     directly from `frege_proves_modPow_comm` (`(g^a)^b ≡ (g^b)^a (mod m)`).
   - Proves exact modular-arithmetic semantics (`aliceDHForm_bEval_iff`, `bobDHForm_bEval_iff`).
2. **`BForm` Tseitin Compilation, `dhSplitCNF`, and Exact Split Characterization (`Section 2`):**
   - Compiles `BForm` into `InterpCircuit` (`compileBForm`) and instantiates `dhSplitCNF` via
     `circuitPairToSplitCNF`.
   - **Theorem 1 (`dh_split_characterization`, `dh_split_unsat`):** Unconditionally characterizes
     both split halves of `dhSplitCNF` in terms of `g ^ a % m`, `g ^ b % m`, and `g ^ (a * b) % m`,
     and proves `(dhSplitCNF k m g idx).toCNF.Unsatisfiable`.
   - Proves polynomial-size refutations of `dhSplitCNF` in `DAGFrege`, `TreeFrege`, and
     `O(log n)`-depth `NC¹`-Frege (`frege_proves_dh_split_poly_size`,
     `treeFrege_proves_dh_split_poly_size`, `nc1_frege_proves_dh_split_poly_size`).
3. **Cryptographic Non-Interpolation Barrier & Feasible-Interpolation Horizon (`Section 3`):**
   - **Theorem 2 (`bonet_pitassi_raz_frege_non_interpolation_barrier`,
     `bonet_pitassi_raz_treeFrege_non_interpolation_barrier`,
     `bonet_pitassi_raz_nc1_frege_non_interpolation_barrier`):** Feasible interpolation for
     `DAGFrege`, `TreeFrege`, or `O(log n)`-depth `NC¹`-Frege yields `P/poly` circuits computing
     every bit of the Diffie–Hellman shared secret `(g ^ (a * b)) % m` from `(g^a % m, g^b % m)`.
   - **Theorem 3 (`feasible_interpolation_horizon_grand_synthesis`):** Synthesizes the positive
     feasible-interpolation regime (`dagResSystem`, Cutting Planes monotone real interpolation)
     against the cryptographic non-interpolation barriers at `NC¹`-Frege / `TreeFrege` / `DAGFrege`
     and Extended Frege (`EFTFNPCanonicalPair`).
-/

set_option maxHeartbeats 200000

namespace PNP.BonetPitassiRazFregeBarrier

open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth
open PNP.FiniteSearch
open PNP.BonetPitassiRazModExpCore
open PNP.BonetPitassiRazCRTModExp
open PNP.BonetPitassiRazModExpProof
open PNP.BonetPitassiRazNumberTheoryCRT
open PNP.BonetPitassiRazModExpCRT
open PNP.BonetPitassiRazSmallPrimes
open PNP.BonetPitassiRazCRTPow
open PNP.BonetPitassiRazCRTRecon
open PNP.BonetPitassiRazModExpLaws
open PNP.BonetPitassiRazModExpAdd
open PNP.BonetPitassiRazRepSqProof
open PNP.BoundedDepthFregeAndInterpolation
open PNP.PigeonholeTreeResolution (Lit Clause CNF)

/-! ## Section 1: Diffie–Hellman Split Formula, Frege Unsatisfiability & Arithmetic Semantics -/

/-- Number of private witness variables for Alice or Bob in the Diffie–Hellman split formula. -/
def dhPrivSize (k : Nat) : Nat := k + 8 * (k * k)

private def dhSlice (k : Nat) (priv : Fin (dhPrivSize k) → Nat) (off len : Nat)
    (h : off + len ≤ dhPrivSize k) : BVec (bprW k) :=
  padVarVec (bprW k) len (fun j => priv ⟨off + j.1, by omega⟩)

/-- Secret exponent vector `a` (or `b`) extracted from private variables. -/
def dhPrivExp (k : Nat) (priv : Fin (dhPrivSize k) → Nat) : BVec (bprW k) :=
  dhSlice k priv 0 k (by dsimp only [dhPrivSize]; omega)

/-- Intermediate repeated-squaring value vector `u_t` extracted from private variables (`u_0 = 1`). -/
def dhPrivU (k : Nat) (priv : Fin (dhPrivSize k) → Nat) (baseOff : Nat)
    (h : baseOff + k * k ≤ dhPrivSize k) (t : Nat) : BVec (bprW k) :=
  if t = 0 then oneVec (bprW k)
  else if ht : t - 1 < k then
    dhSlice k priv (baseOff + (t - 1) * k) k (by
      have hm := Nat.mul_le_mul_right k (by omega : t - 1 + 1 ≤ k)
      rw [Nat.add_mul, Nat.one_mul] at hm; omega)
  else zeroVec (bprW k)

/-- Intermediate repeated-squaring quotient vector `q_t` extracted from private variables. -/
def dhPrivQ (k : Nat) (priv : Fin (dhPrivSize k) → Nat) (baseOff : Nat)
    (h : baseOff + 3 * (k * k) ≤ dhPrivSize k) (t : Nat) : BVec (bprW k) :=
  if ht : t < k then
    dhSlice k priv (baseOff + t * (3 * k)) (3 * k) (by
      have hm := Nat.mul_le_mul_right (3 * k) (by omega : t + 1 ≤ k)
      have hk3 : k * (3 * k) = 3 * (k * k) := Nat.mul_left_comm k 3 k
      rw [Nat.add_mul, Nat.one_mul, hk3] at hm
      omega)
  else zeroVec (bprW k)

/-- Unified Alice (`isAlice = true`) / Bob (`isAlice = false`) Diffie–Hellman verification formula. -/
def dhPartyForm (k m g idx : Nat) (isAlice : Bool) (pubSelf pubOther : BVec (bprW k))
    (priv : Fin (dhPrivSize k) → Nat) : BForm :=
  let a := dhPrivExp k priv
  let u1 := dhPrivU k priv k (by dsimp only [dhPrivSize]; omega)
  let q1 := dhPrivQ k priv (k + k * k) (by dsimp only [dhPrivSize]; omega)
  let u2 := dhPrivU k priv (k + 4 * (k * k)) (by dsimp only [dhPrivSize]; omega)
  let q2 := dhPrivQ k priv (k + 5 * (k * k)) (by dsimp only [dhPrivSize]; omega)
  let bitF := if h : idx < k then u2 k ⟨idx, Nat.lt_of_lt_of_le h (k_le_bprW k)⟩ else .bot
  let outBit := if isAlice then bitF else .neg bitF
  (((((ltVec pubSelf (constVec (bprW k) m)).and (ltVec pubOther (constVec (bprW k) m))).and
    (repSqSteps k m (constVec (bprW k) g) a u1 q1 k)).and (vecEqForm pubSelf (u1 k))).and
    (repSqSteps k m pubOther a u2 q2 k)).and outBit

/-- Alice's side of the Diffie–Hellman split formula (`K_A[idx] = 1`). -/
def aliceDHForm (k m g idx : Nat) (X Y : BVec (bprW k))
    (privA : Fin (dhPrivSize k) → Nat) : BForm :=
  dhPartyForm k m g idx true X Y privA

/-- Bob's side of the Diffie–Hellman split formula (`K_B[idx] = 0`). -/
def bobDHForm (k m g idx : Nat) (X Y : BVec (bprW k))
    (privB : Fin (dhPrivSize k) → Nat) : BForm :=
  dhPartyForm k m g idx false Y X privB

private theorem maxSz_dhSlice {k : Nat} (priv : Fin (dhPrivSize k) → Nat) (off len : Nat)
    (h : off + len ≤ dhPrivSize k) : (dhSlice k priv off len h).maxSz 1 :=
  maxSz_padVarVec (bprW k) len _

private theorem maxSz_dhPrivExp {k : Nat} (priv : Fin (dhPrivSize k) → Nat) :
    (dhPrivExp k priv).maxSz 1 :=
  maxSz_dhSlice priv 0 k _

private theorem zeroAbove_dhPrivExp {k M : Nat} {Γ : BForm} (hΓ : Γ.bSize ≤ M)
    (priv : Fin (dhPrivSize k) → Nat) :
    ZeroAbove Γ (dhPrivExp k priv) k (ruleCost M) := by
  dsimp only [dhPrivExp, dhSlice]
  exact zeroAbove_padVarVec hΓ _

private theorem maxSz_dhPrivU {k : Nat} (priv : Fin (dhPrivSize k) → Nat) (baseOff : Nat)
    (h : baseOff + k * k ≤ dhPrivSize k) (t : Nat) : (dhPrivU k priv baseOff h t).maxSz 1 := by
  dsimp only [dhPrivU]
  split
  · exact maxSz_constVec (bprW k) 1
  · split
    · exact maxSz_dhSlice _ _ _ _
    · exact maxSz_zeroVec (bprW k)

private theorem maxSz_dhPrivQ {k : Nat} (priv : Fin (dhPrivSize k) → Nat) (baseOff : Nat)
    (h : baseOff + 3 * (k * k) ≤ dhPrivSize k) (t : Nat) : (dhPrivQ k priv baseOff h t).maxSz 1 := by
  dsimp only [dhPrivQ]
  split
  · exact maxSz_dhSlice _ _ _ _
  · exact maxSz_zeroVec (bprW k)

/-- Polynomial formula-size ceiling for `.and (aliceDHForm ...) (bobDHForm ...)`. -/
def dhFormulaSizeBound (k : Nat) : Nat :=
  16 * (k + 1) * (barSzN (bprW k) 4 1 + 1) + 64

/-- `dhFormulaSizeBound` satisfies `IsPolyBound`. -/
theorem isPolyBound_dhFormulaSizeBound : IsPolyBound dhFormulaSizeBound := by
  unfold dhFormulaSizeBound
  have hb4 := isPolyBound_barSzN isPolyBound_bprW (isPolyBound_const 1) 4
  exact isPolyBound_add (isPolyBound_mul (isPolyBound_mul (isPolyBound_const 16)
    (isPolyBound_add isPolyBound_id (isPolyBound_const 1))) (isPolyBound_add hb4 (isPolyBound_const 1)))
    (isPolyBound_const 64)

private theorem addSz_one_le_barSzN4 (W : Nat) : addSz W 1 ≤ barSzN W 4 1 := by
  have h1 : addSz W 1 ≤ barSzN W 1 1 :=
    Nat.le_trans (le_addSz W (addSz W 1)).1 (PNP.BonetPitassiRazCRTRecon.addSz2_le_barSz W 1)
  exact Nat.le_trans h1 (barSzN_le_add W 1 1 3)

private theorem ltVec_bSize_le_barSzN4 {W : Nat} {A B : BVec W} (hA : A.maxSz 1) (hB : B.maxSz 1) :
    (ltVec A B).bSize ≤ barSzN W 4 1 := by
  have hlt := bSize_ltVec_le hA hB
  have ha : W * (6 * 1 + 9) + 1 ≤ addSz W 1 := by
    unfold addSz
    have hm : W * 15 ≤ W * 16 := Nat.mul_le_mul_left W (by decide)
    have h16 : 16 * (1 + 2) = 48 := rfl
    have hp : 16 * (W + 2) * (1 + 2) = W * 48 + 96 := by
      rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul, h16]
    omega
  exact Nat.le_trans hlt (Nat.le_trans ha (addSz_one_le_barSzN4 W))

private theorem vecEqForm_bSize_le_barSzN4 {W : Nat} {A B : BVec W}
    (hA : A.maxSz 1) (hB : B.maxSz 1) : (vecEqForm A B).bSize ≤ barSzN W 4 1 :=
  Nat.le_trans (bSize_vecEqForm_le hA hB) (addSz_one_le_barSzN4 W)

/-- Exact formula-size bound on `dhPartyForm`. -/
theorem bSize_dhPartyForm_le {k m g idx : Nat} (isAlice : Bool) {pubSelf pubOther : BVec (bprW k)}
    (hSelf : pubSelf.maxSz 1) (hOther : pubOther.maxSz 1) (priv : Fin (dhPrivSize k) → Nat) :
    (dhPartyForm k m g idx isAlice pubSelf pubOther priv).bSize ≤
      6 * (k + 1) * (barSzN (bprW k) 4 1 + 1) + 20 := by
  dsimp only [dhPartyForm]
  have hu1_b : k + k * k ≤ dhPrivSize k := by dsimp only [dhPrivSize]; omega
  have hq1_b : k + k * k + 3 * (k * k) ≤ dhPrivSize k := by dsimp only [dhPrivSize]; omega
  have hu2_b : k + 4 * (k * k) + k * k ≤ dhPrivSize k := by dsimp only [dhPrivSize]; omega
  have hq2_b : k + 5 * (k * k) + 3 * (k * k) ≤ dhPrivSize k := by dsimp only [dhPrivSize]; omega
  have hlt1 := ltVec_bSize_le_barSzN4 hSelf (maxSz_constVec (bprW k) m)
  have hlt2 := ltVec_bSize_le_barSzN4 hOther (maxSz_constVec (bprW k) m)
  have hs1 := bSize_repSqSteps_le m (u := dhPrivU k priv k hu1_b) (q := dhPrivQ k priv (k + k * k) hq1_b)
    (maxSz_constVec (bprW k) g) (maxSz_dhPrivExp priv)
    (maxSz_dhPrivU priv k hu1_b) (maxSz_dhPrivQ priv (k + k * k) hq1_b) (Nat.le_refl 1) k
  have hveq := vecEqForm_bSize_le_barSzN4 hSelf (maxSz_dhPrivU priv k hu1_b k)
  have hs2 := bSize_repSqSteps_le m (u := dhPrivU k priv (k + 4 * (k * k)) hu2_b)
    (q := dhPrivQ k priv (k + 5 * (k * k)) hq2_b) hOther (maxSz_dhPrivExp priv)
    (maxSz_dhPrivU priv (k + 4 * (k * k)) hu2_b) (maxSz_dhPrivQ priv (k + 5 * (k * k)) hq2_b)
    (Nat.le_refl 1) k
  have hbit : (if h : idx < k then
      (dhPrivU k priv (k + 4 * (k * k)) hu2_b k) ⟨idx, Nat.lt_of_lt_of_le h (k_le_bprW k)⟩
    else BForm.bot).bSize ≤ 1 := by
    split
    · exact maxSz_dhPrivU priv (k + 4 * (k * k)) hu2_b k _
    · decide
  have hout : (if isAlice then
      (if h : idx < k then
        (dhPrivU k priv (k + 4 * (k * k)) hu2_b k) ⟨idx, Nat.lt_of_lt_of_le h (k_le_bprW k)⟩
      else BForm.bot)
    else BForm.neg (if h : idx < k then
        (dhPrivU k priv (k + 4 * (k * k)) hu2_b k) ⟨idx, Nat.lt_of_lt_of_le h (k_le_bprW k)⟩
      else BForm.bot)).bSize ≤ 2 := by
    cases isAlice
    · simp only [Bool.false_eq_true, ↓reduceIte]; change _ + 1 ≤ 2; omega
    · simp only [↓reduceIte]; omega
  have h1 : barSzN (bprW k) 4 1 ≤ (k + 1) * (barSzN (bprW k) 4 1 + 1) :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
  rw [Nat.mul_assoc 6]
  dsimp only [BForm.bSize]
  omega

/-- Polynomial proof-size bound for `frege_proves_dh_formula_unsat`. -/
def dhProofSizeBound (k : Nat) : Nat :=
  bprScale (bprW k) ^ 102 *
    repSqUnit k (dhFormulaSizeBound k)
      (bprScale (bprW k) ^ 1 * barStep (bprW k) (dhFormulaSizeBound k))

/-- `dhProofSizeBound` satisfies `IsPolyBound`. -/
theorem isPolyBound_dhProofSizeBound : IsPolyBound dhProofSizeBound := by
  unfold dhProofSizeBound
  have hS0 := isPolyBound_mul (isPolyBound_pow (isPolyBound_bprScale isPolyBound_bprW) 1)
    (isPolyBound_barStep isPolyBound_bprW isPolyBound_dhFormulaSizeBound)
  exact isPolyBound_mul (isPolyBound_pow (isPolyBound_bprScale isPolyBound_bprW) 102)
    (isPolyBound_repSqUnit isPolyBound_dhFormulaSizeBound hS0)

private theorem bSize_and_dhForms_le {k m g idx : Nat} {X Y : BVec (bprW k)}
    (hX : X.maxSz 1) (hY : Y.maxSz 1) (privA privB : Fin (dhPrivSize k) → Nat) :
    ((aliceDHForm k m g idx X Y privA).and (bobDHForm k m g idx X Y privB)).bSize ≤
      dhFormulaSizeBound k := by
  have hA := bSize_dhPartyForm_le (k := k) (m := m) (g := g) (idx := idx) true hX hY privA
  have hB := bSize_dhPartyForm_le (k := k) (m := m) (g := g) (idx := idx) false hY hX privB
  change (aliceDHForm k m g idx X Y privA).bSize +
      (bobDHForm k m g idx X Y privB).bSize + 1 ≤ dhFormulaSizeBound k
  dsimp only [aliceDHForm, bobDHForm, dhFormulaSizeBound]
  let B := (k + 1) * (barSzN (bprW k) 4 1 + 1)
  have h6 : 6 * (k + 1) * (barSzN (bprW k) 4 1 + 1) = 6 * B := Nat.mul_assoc 6 _ _
  have h16 : 16 * (k + 1) * (barSzN (bprW k) 4 1 + 1) = 16 * B := Nat.mul_assoc 16 _ _
  have hmul : 12 * B ≤ 16 * B := Nat.mul_le_mul_right B (by decide)
  rw [h6] at hA hB
  rw [h16]
  omega

private theorem and_bSize_le_left {P Q : BForm} {M : Nat} (h : (P.and Q).bSize ≤ M) :
    P.bSize ≤ M := by
  change P.bSize + Q.bSize + 1 ≤ M at h; omega

private theorem and_bSize_le_right {P Q : BForm} {M : Nat} (h : (P.and Q).bSize ≤ M) :
    Q.bSize ≤ M := by
  change P.bSize + Q.bSize + 1 ≤ M at h; omega

private theorem add_four_le_five {x y : Nat} (h : x ≤ y) : 4 * x + y ≤ 5 * y := by omega
private theorem sum_three_le {x : Nat} : x + x + x ≤ 5 * x := by omega
private theorem sum_four_le {x : Nat} : x + x + x + x ≤ 4 * x := by omega
private theorem sum_five_le {x : Nat} : x + x + x + x + x ≤ 5 * x := by omega

private theorem dh_proj_cost {g m p q s : Nat} (hg : g ≤ m) (hpq : p + q + 1 ≤ m) :
    s + 10 * g + 18 * p + 10 * q + 30 ≤ s + ruleCost m ∧
    s + 10 * g + 10 * p + 18 * q + 30 ≤ s + ruleCost m := by
  dsimp only [ruleCost]; constructor <;> omega

private theorem dh_init_cost {g a b m : Nat} (hg : g ≤ m) (ha : a + b + 1 ≤ m) :
    25 * g + 20 + 10 * g + 18 * a + 10 * b + 30 ≤ ruleCost m ∧
    25 * g + 20 + 10 * g + 10 * a + 18 * b + 30 ≤ ruleCost m := by
  dsimp only [ruleCost]; constructor <;> omega

private theorem dh_extract_conjuncts {Γ P₁ P₂ P₃ P₄ P₅ P₆ : BForm} {m s0 : Nat}
    (hΓ : Γ.bSize ≤ m)
    (hSZ : (((((P₁.and P₂).and P₃).and P₄).and P₅).and P₆).bSize ≤ m)
    (h : FDerives Γ (((((P₁.and P₂).and P₃).and P₄).and P₅).and P₆) (ruleCost m))
    (h5 : 5 * ruleCost m ≤ s0) :
    P₃.bSize ≤ m ∧ P₅.bSize ≤ m ∧
    FDerives Γ P₃ s0 ∧
    FDerives Γ P₄ (ruleCost m + ruleCost m + ruleCost m + ruleCost m) ∧
    FDerives Γ P₅ s0 ∧
    FDerives Γ P₆ (ruleCost m + ruleCost m) := by
  have h54321 := and_bSize_le_left hSZ
  have h5432 := and_bSize_le_left h54321
  have hP₅ := and_bSize_le_right h54321
  have h543 := and_bSize_le_left h5432
  have hP₃ := and_bSize_le_right h543
  have h54 := (fderives_andEL h).mono (dh_proj_cost hΓ hSZ).1
  have hP₆d := (fderives_andER h).mono (dh_proj_cost hΓ hSZ).2
  have h543_d := (fderives_andEL h54).mono (dh_proj_cost hΓ h54321).1
  have hP₅d := (fderives_andER h54).mono (dh_proj_cost hΓ h54321).2
  have h5432_d := (fderives_andEL h543_d).mono (dh_proj_cost hΓ h5432).1
  have hP₄d := (fderives_andER h543_d).mono (dh_proj_cost hΓ h5432).2
  have hP₃d := (fderives_andER h5432_d).mono (dh_proj_cost hΓ h543).2
  have h3le : ruleCost m + ruleCost m + ruleCost m ≤ s0 := Nat.le_trans sum_three_le h5
  have h5le : ruleCost m + ruleCost m + ruleCost m + ruleCost m + ruleCost m ≤ s0 :=
    Nat.le_trans sum_five_le h5
  exact ⟨hP₃, hP₅, hP₃d.mono h5le, hP₄d, hP₅d.mono h3le, hP₆d⟩

private theorem dh_scale_absorb2 {w a b d u : Nat}
    (ha : a ≤ bprScale w ^ d * u) (hb : b ≤ bprScale w ^ d * u) :
    a + b ≤ bprScale w ^ (d + 1) * u := by
  have hs : a + b ≤ 2 * (bprScale w ^ d * u) := by rw [Nat.two_mul]; exact Nat.add_le_add ha hb
  have h2 : 2 ≤ bprScale w :=
    Nat.le_trans (by rw [Nat.pow_one]; exact Nat.le_trans (by decide : 2 ≤ 16) (Nat.le_add_left 16 w))
      (bar_pow_le_bprScale (W := w) (a := 1) (by decide))
  calc a + b ≤ 2 * (bprScale w ^ d * u) := hs
    _ ≤ bprScale w * (bprScale w ^ d * u) := Nat.mul_le_mul_right _ h2
    _ = bprScale w ^ (d + 1) * u := by
        rw [← Nat.mul_assoc, Nat.mul_comm (bprScale w), ← Nat.pow_succ]

private theorem dh_le_repSqUnit_S0 (k m s0 : Nat) : s0 ≤ repSqUnit k m s0 := by
  unfold repSqUnit; dsimp only
  exact Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))

private theorem dh_contradict {Γ A B : BForm} {m w u : Nat}
    (hΓ : Γ.bSize ≤ m) (hm : 1 ≤ m) (_hA : A.bSize ≤ 1) (hB : B.bSize ≤ 1)
    (hrc_u : ruleCost m ≤ u)
    (hiff : FDerives Γ (A.iff B) (bprScale w ^ 99 * u))
    (hAt : FDerives Γ A (ruleCost m + ruleCost m))
    (hBf : FDerives Γ (.neg B) (ruleCost m + ruleCost m)) :
    FProves (.neg Γ) (bprScale w ^ 102 * u) := by
  have hKb := fderives_iff_mp hiff hAt
  have hbot_taut := fproves_of_small_taut 2 1
    (fun i => if i = 0 then B else .bot)
    (.imp (.var 0) (.imp (.neg (.var 0)) .bot)) (by decide) (by decide)
    (fun j _ => by split <;> [exact hB; exact Nat.le_refl 1])
    (varsLt_of_bool _ (by decide))
    (fun v => by simp only [BForm.bEval]; cases v 0 <;> rfl)
  have hbot := fderives_apply2 hbot_taut hKb hBf
  have hneg := fproves_mp (fproves_ax (.axNegI Γ)) hbot
  have hb100 : 100 ≤ bprScale w ^ 101 := by
    have h1 : 100 ≤ (w + 16) ^ 2 := Nat.le_trans (by decide : 100 ≤ 16 ^ 2)
      (Nat.pow_le_pow_left (Nat.le_add_left 16 w) 2)
    have h2 : (w + 16) ^ 2 ≤ bprScale w ^ 1 := by
      rw [Nat.pow_one]; exact bar_pow_le_bprScale (W := w) (a := 2) (by decide)
    exact Nat.le_trans (Nat.le_trans h1 h2) (bprScale_pow_le (by decide : 1 ≤ 101))
  refine hneg.mono (Nat.le_trans ?_ (dh_scale_absorb2
    (Nat.mul_le_mul_right u (bprScale_pow_le (by decide : 99 ≤ 101))) (Nat.le_refl _)))
  refine Nat.le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul hb100 hrc_u) (bprScale w ^ 99 * u))
  simp only [↓reduceIte, substBForm, FregeAxiom.formula, BForm.bSize, ruleCost]
  omega

/-- **Diffie–Hellman Propositional Formula Unsatisfiability in Pure DAG Frege:**
Given any `1 ≤ k`, `2 ≤ m ≤ 2^k`, `g < m`, `idx < k`, and size-`1` public key vectors `X, Y`,
pure DAG Frege proves `¬ (aliceDHForm k m g idx X Y privA ∧ bobDHForm k m g idx X Y privB)`
in polynomial size `dhProofSizeBound k` (choice-free `[propext, Quot.sound]`). -/
theorem frege_proves_dh_formula_unsat {k m g idx : Nat} {X Y : BVec (bprW k)}
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k) (hgm : g < m) (hidx : idx < k)
    (hX : X.maxSz 1) (hY : Y.maxSz 1) (privA privB : Fin (dhPrivSize k) → Nat) :
    FProves (.neg (.and (aliceDHForm k m g idx X Y privA) (bobDHForm k m g idx X Y privB)))
      (dhProofSizeBound k) := by
  let Γ := (aliceDHForm k m g idx X Y privA).and (bobDHForm k m g idx X Y privB)
  let M := dhFormulaSizeBound k
  let W := bprW k
  let S₀ := bprScale W ^ 1 * barStep W M
  let U := repSqUnit k M S₀
  have hΓ : Γ.bSize ≤ M := bSize_and_dhForms_le hX hY privA privB
  have hM : 1 ≤ M := by unfold M dhFormulaSizeBound; omega
  have hΓ_id := fderives_id Γ
  have hAsz : (aliceDHForm k m g idx X Y privA).bSize ≤ M := and_bSize_le_left hΓ
  have hBsz : (bobDHForm k m g idx X Y privB).bSize ≤ M := and_bSize_le_right hΓ
  have hA_d : FDerives Γ (aliceDHForm k m g idx X Y privA) (ruleCost M) :=
    (fderives_andEL hΓ_id).mono (dh_init_cost hΓ hΓ).1
  have hB_d : FDerives Γ (bobDHForm k m g idx X Y privB) (ruleCost M) :=
    (fderives_andER hΓ_id).mono (dh_init_cost hΓ hΓ).2
  have hrc_bar : ruleCost M ≤ barStep W M :=
    ruleCost_le_barStep (Nat.le_trans (le_barSz W M).1 (le_addSz W _).1)
  have hb5 : 5 ≤ bprScale W :=
    Nat.le_trans (by rw [Nat.pow_one]; exact Nat.le_trans (by decide : 5 ≤ 16) (Nat.le_add_left 16 W))
      (bar_pow_le_bprScale (W := W) (a := 1) (by decide))
  have h5_S0 : 5 * ruleCost M ≤ S₀ := by
    dsimp only [S₀]
    rw [Nat.pow_one]
    exact Nat.le_trans (Nat.mul_le_mul_left 5 hrc_bar) (Nat.mul_le_mul_right _ hb5)
  have hbar_S0 : 4 * ruleCost M + barStep W M ≤ S₀ := by
    dsimp only [S₀]
    rw [Nat.pow_one]
    exact Nat.le_trans (add_four_le_five hrc_bar) (Nat.mul_le_mul_right _ hb5)
  have hbar_S0' : ruleCost M + ruleCost M + ruleCost M + ruleCost M + barStep W M ≤ S₀ :=
    Nat.le_trans (Nat.add_le_add_right sum_four_le _) hbar_S0
  have hrc_S0 : ruleCost M ≤ S₀ :=
    Nat.le_trans (Nat.le_mul_of_pos_left (ruleCost M) (by decide : 0 < 5)) h5_S0
  unfold aliceDHForm dhPartyForm at hA_d hAsz
  unfold bobDHForm dhPartyForm at hB_d hBsz
  obtain ⟨hAsz1, hAsz2, hA1, hA_eqd, hA2, hA_bit⟩ :=
    dh_extract_conjuncts hΓ hAsz hA_d h5_S0
  obtain ⟨hBsz1, hBsz2, hB1, hB_eqd, hB2, hB_bit⟩ :=
    dh_extract_conjuncts hΓ hBsz hB_d h5_S0
  have hu1_b : k + k * k ≤ dhPrivSize k := by dsimp only [dhPrivSize]; omega
  have hq1_b : k + k * k + 3 * (k * k) ≤ dhPrivSize k := by dsimp only [dhPrivSize]; omega
  have hu2_b : k + 4 * (k * k) + k * k ≤ dhPrivSize k := by dsimp only [dhPrivSize]; omega
  have hq2_b : k + 5 * (k * k) + 3 * (k * k) ≤ dhPrivSize k := by dsimp only [dhPrivSize]; omega
  have hX_eq := fveceq_mono (fveceq_unpack_u hΓ (maxSz_mono hX hM)
    (maxSz_mono (maxSz_dhPrivU privA k hu1_b k) hM) (Nat.le_refl (barStep W M)) hA_eqd) hbar_S0'
  have hY_eq := fveceq_mono (fveceq_unpack_u hΓ (maxSz_mono hY hM)
    (maxSz_mono (maxSz_dhPrivU privB k hu1_b k) hM) (Nat.le_refl (barStep W M)) hB_eqd) hbar_S0'
  have hu0 : ∀ (u : Nat → BVec W) (h0 : u 0 = oneVec W), FVecEq Γ (u 0) (oneVec W) S₀ := by
    intro u h0
    rw [h0]
    exact fveceq_mono (fveceq_refl Γ (oneVec W) hΓ (maxSz_mono (maxSz_constVec W 1) hM)) hrc_S0
  have hcomm := frege_proves_modPow_comm (S₀ := S₀) hk hm2 hmk hgm hΓ
    (maxSz_mono hX hM) (maxSz_mono hY hM) (maxSz_mono (maxSz_dhPrivExp privA) hM)
    (maxSz_mono (maxSz_dhPrivExp privB) hM)
    (fun i => maxSz_mono (maxSz_dhPrivU privA k hu1_b i) hM)
    (fun i => maxSz_mono (maxSz_dhPrivQ privA (k + k * k) hq1_b i) hM)
    (fun i => maxSz_mono (maxSz_dhPrivU privB k hu1_b i) hM)
    (fun i => maxSz_mono (maxSz_dhPrivQ privB (k + k * k) hq1_b i) hM)
    (fun i => maxSz_mono (maxSz_dhPrivU privA (k + 4 * (k * k)) hu2_b i) hM)
    (fun i => maxSz_mono (maxSz_dhPrivQ privA (k + 5 * (k * k)) hq2_b i) hM)
    (fun i => maxSz_mono (maxSz_dhPrivU privB (k + 4 * (k * k)) hu2_b i) hM)
    (fun i => maxSz_mono (maxSz_dhPrivQ privB (k + 5 * (k * k)) hq2_b i) hM) hM
    (fun j hj => (zeroAbove_dhPrivExp hΓ privA j hj).mono hrc_S0)
    (fun j hj => (zeroAbove_dhPrivExp hΓ privB j hj).mono hrc_S0)
    hX_eq hY_eq
    (hu0 _ rfl) (hu0 _ rfl) (hu0 _ rfl) (hu0 _ rfl)
    hAsz1 hBsz1 hAsz2 hBsz2 hA1 hB1 hA2 hB2
  let jIdx : Fin W := ⟨idx, Nat.lt_of_lt_of_le hidx (k_le_bprW k)⟩
  simp only [hidx, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true] at hA_bit hB_bit
  exact dh_contradict hΓ hM
    (maxSz_dhPrivU privA (k + 4 * (k * k)) hu2_b k jIdx)
    (maxSz_dhPrivU privB (k + 4 * (k * k)) hu2_b k jIdx)
    (Nat.le_trans hrc_S0 (dh_le_repSqUnit_S0 k M S₀)) (hcomm jIdx) hA_bit hB_bit

/-- Interpret the first `n` Boolean components of `f` as a little-endian `Nat < 2 ^ n`. -/
def finNatVal : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, f =>
      finNatVal n (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩) +
        if f ⟨n, Nat.lt_succ_self n⟩ then 2 ^ n else 0

/-- `finNatVal n f < 2 ^ n`. -/
theorem finNatVal_lt : ∀ (n : Nat) (f : Fin n → Bool), finNatVal n f < 2 ^ n
  | 0, _ => by dsimp only [finNatVal]; decide
  | n + 1, f => by
      have ih := finNatVal_lt n (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩)
      dsimp only [finNatVal]
      rw [Nat.pow_succ, Nat.mul_two]
      cases f ⟨n, Nat.lt_succ_self n⟩ <;> simp <;> omega

/-- Bit `i` of `finNatVal n f` recovers `f ⟨i, _⟩` for `i < n` and `false` otherwise. -/
theorem testBit_finNatVal : ∀ (n : Nat) (f : Fin n → Bool) (i : Nat),
    (finNatVal n f).testBit i = if h : i < n then f ⟨i, h⟩ else false
  | 0, _, _ => by simp [finNatVal]
  | n + 1, f, i => by
      dsimp only [finNatVal]
      have ih := testBit_finNatVal n (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩) i
      have hlt := finNatVal_lt n (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩)
      by_cases hi : i < n
      · have hlt' : i < n + 1 := Nat.lt_succ_of_lt hi
        simp only [hlt', hi, ↓reduceDIte] at ih ⊢
        cases hb : f ⟨n, Nat.lt_succ_self n⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact ih
        · simp only [↓reduceIte]
          rw [Nat.add_comm, Nat.testBit_two_pow_add_gt hi]
          exact ih
      · by_cases heq : i = n
        · subst heq
          simp only [Nat.lt_succ_self i, ↓reduceDIte]
          have hdiv : finNatVal i (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩) / 2 ^ i = 0 :=
            Nat.div_eq_of_lt hlt
          cases hb : f ⟨i, Nat.lt_succ_self i⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
              Nat.testBit_eq_decide_div_mod_eq, hdiv]
            decide
          · simp only [↓reduceIte, Nat.testBit_eq_decide_div_mod_eq,
              Nat.add_div_right _ (Nat.pow_pos (by decide : 0 < 2)), hdiv, Nat.zero_add]
            decide
        · have hgt : n < i := by omega
          have hnot : ¬ (i < n + 1) := by omega
          simp only [hnot, hi, ↓reduceDIte] at ih ⊢
          have h1 : finNatVal n (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩) < 2 ^ i :=
            Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
          cases hb : f ⟨n, Nat.lt_succ_self n⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
              Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h1]
            decide
          · have h2 : finNatVal n (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩) + 2 ^ n < 2 ^ i := by
              have hp : 2 ^ (n + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hgt
              rw [Nat.pow_succ, Nat.mul_two] at hp; omega
            simp only [↓reduceIte, Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h2]
            decide

/-- Exact value of `padVarVec W len vars` under Boolean assignment `ρ`. -/
theorem val_padVarVec (W len : Nat) (hlen : len ≤ W) (vars : Fin len → Nat) (ρ : Nat → Bool) :
    (padVarVec W len vars).val ρ = finNatVal len (fun j => ρ (vars j)) := by
  have haux : ∀ (m : Nat) (hm : m ≤ len),
      bvecValAux ρ (padVarVec W len vars) m =
        finNatVal m (fun j => ρ (vars ⟨j.1, Nat.lt_of_lt_of_le j.isLt hm⟩)) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ r ih =>
        have hr : r < W := Nat.lt_of_lt_of_le hm hlen
        have hrl : r < len := hm
        dsimp only [bvecValAux, padVarVec, finNatVal]
        simp only [hr, hrl, ↓reduceDIte]
        rw [ih (Nat.le_of_lt hm)]
        dsimp only [BForm.bEval]
        rfl
  have hzero : ∀ (m : Nat) (hlm : len ≤ m) (hmW : m ≤ W),
      bvecValAux ρ (padVarVec W len vars) m = bvecValAux ρ (padVarVec W len vars) len := by
    intro m hlm hmW
    induction m with
    | zero =>
        have hlen0 : len = 0 := Nat.eq_zero_of_le_zero hlm
        subst hlen0; rfl
    | succ r ih =>
        by_cases hlt : len ≤ r
        · have hnot : ¬ (r < len) := by omega
          have hrW : r < W := Nat.lt_of_lt_of_le hmW (Nat.le_refl W)
          dsimp only [bvecValAux, padVarVec]
          simp only [hrW, hnot, ↓reduceDIte, BForm.bEval, Bool.false_eq_true, ↓reduceIte]
          rw [Nat.add_zero]
          exact ih hlt (Nat.le_of_lt hmW)
        · have heq : r + 1 = len := by omega
          subst heq; rfl
  dsimp only [BVec.val]
  rw [hzero W hlen (Nat.le_refl W), haux len (Nat.le_refl len)]

private theorem bprW_ge_witness (k : Nat) : 4 * k + 1 < bprW k := by
  unfold bprW bprKM bprKP bprKp bprB; omega

private theorem one_lt_two_pow_bprW (k : Nat) : 1 < 2 ^ bprW k :=
  Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
    (Nat.pow_le_pow_right (by decide) (by have := bprW_ge_witness k; omega))

private theorem bEval_vecEqForm_iff {W : Nat} (ρ : Nat → Bool) (A B : BVec W) :
    (vecEqForm A B).bEval ρ = true ↔ A.val ρ = B.val ρ := by
  rw [← bEval_eqVec_iff]
  dsimp only [vecEqForm, eqVec]
  rw [List.ofFn_eq_map]

private theorem mod_pow_split (a b m : Nat) (hm : 1 ≤ m) :
    ((a ^ b % m) * (a ^ b % m) * a) % m = a ^ (2 * b + 1) % m := by
  have hm0 : m ≠ 0 := by omega
  calc ((a ^ b % m) * (a ^ b % m) * a) % m
      = (((a ^ b % m) * (a ^ b % m) % m) * (a % m)) % m := by rw [Nat.mul_mod]
    _ = ((a ^ b * a ^ b % m) * (a % m)) % m := by rw [← Nat.mul_mod (a ^ b) (a ^ b) m]
    _ = (a ^ b * a ^ b * a) % m := by rw [← Nat.mul_mod]
    _ = a ^ (2 * b + 1) % m := by
        rw [Nat.pow_succ, Nat.two_mul, Nat.pow_add]

private theorem mod_pow_even (a b m : Nat) :
    ((a ^ b % m) * (a ^ b % m) * 1) % m = a ^ (2 * b) % m := by
  rw [Nat.mul_one, ← Nat.mul_mod, Nat.two_mul, Nat.pow_add]

private theorem val_repSqFactor {k : Nat} (ρ : Nat → Bool) (base e : BVec (bprW k))
    (t : Nat) (ht : t < k) :
    (repSqFactor k base e t).val ρ =
      if (e ⟨k - 1 - t, Nat.lt_of_lt_of_le (by omega) (k_le_bprW k)⟩).bEval ρ then
        base.val ρ
      else 1 % 2 ^ bprW k := by
  dsimp only [repSqFactor, oneVec]
  have hltW : k - 1 - t < bprW k := Nat.lt_of_lt_of_le (by omega) (k_le_bprW k)
  simp only [hltW, ↓reduceDIte]
  rw [val_iteVec, val_constVec]

private theorem div_pow_step (a k t : Nat) (ht : t < k) :
    a / 2 ^ (k - (t + 1)) =
      2 * (a / 2 ^ (k - t)) + if a.testBit (k - 1 - t) then 1 else 0 := by
  have h1 : k - t = (k - (t + 1)) + 1 := by omega
  rw [h1, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  have hmod := Nat.div_add_mod (a / 2 ^ (k - (t + 1))) 2
  have htb : a.testBit (k - 1 - t) = decide ((a / 2 ^ (k - (t + 1))) % 2 = 1) := by
    rw [show k - 1 - t = k - (t + 1) by omega, Nat.testBit_eq_decide_div_mod_eq]
  rw [htb]
  have hm2 : (a / 2 ^ (k - (t + 1))) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases hcase : decide ((a / 2 ^ (k - (t + 1))) % 2 = 1)
  · have h0 : (a / 2 ^ (k - (t + 1))) % 2 = 0 := by
      have : (a / 2 ^ (k - (t + 1))) % 2 ≠ 1 := by intro heq; simp [heq] at hcase
      omega
    rw [h0, Nat.add_zero] at hmod
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · have h1' : (a / 2 ^ (k - (t + 1))) % 2 = 1 := by simpa using hcase
    rw [h1'] at hmod
    simp only [↓reduceIte]
    omega

private theorem repSqSteps_bEval_true_inv {k m : Nat} (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k)
    (ρ : Nat → Bool) (base e : BVec (bprW k)) (u q : Nat → BVec (bprW k))
    (hbase : base.val ρ < m) (he : e.val ρ < 2 ^ k)
    (heBit : ∀ (j : Nat) (hj : j < k), (e ⟨j, Nat.lt_of_lt_of_le hj (k_le_bprW k)⟩).bEval ρ = (e.val ρ).testBit j)
    (hu0 : u 0 = oneVec (bprW k))
    (hq_lt : ∀ t < k, (q t).val ρ < 2 ^ (3 * k)) :
    ∀ {r : Nat}, r ≤ k →
      (repSqSteps k m base e u q r).bEval ρ = true →
      (u r).val ρ = (base.val ρ ^ (e.val ρ / 2 ^ (k - r))) % m ∧ (u r).val ρ < m := by
  intro r hrk hst
  induction r with
  | zero =>
      dsimp only [oneVec] at hu0
      rw [hu0, val_constVec]
      have hW : 1 < 2 ^ bprW k := one_lt_two_pow_bprW k
      rw [Nat.mod_eq_of_lt hW, Nat.sub_zero, Nat.div_eq_of_lt he, Nat.pow_zero, Nat.mod_eq_of_lt (by omega)]
      exact ⟨rfl, by omega⟩
  | succ t ih =>
      dsimp only [repSqSteps] at hst
      simp only [BForm.bEval, Bool.and_eq_true] at hst
      obtain ⟨ih_eq, ih_lt⟩ := ih (Nat.le_of_lt hrk) hst.1
      dsimp only [repSqStepForm] at hst
      simp only [BForm.bEval, Bool.and_eq_true] at hst
      obtain ⟨heq_f, hlt_m, hlt_q⟩ := hst.2
      rw [bEval_ltVec_iff, val_constVec] at hlt_m
      have hmW : m < 2 ^ bprW k := Nat.lt_of_le_of_lt hmk
        (Nat.pow_lt_pow_right (by decide) (by have := bprW_ge_witness k; omega))
      rw [Nat.mod_eq_of_lt hmW] at hlt_m
      rw [bEval_vecEqForm_iff, val_mulVecW, val_mulVecW, val_addVecW, val_mulVecW, val_constVec,
        Nat.mod_eq_of_lt hmW] at heq_f
      have hfac_lt : (repSqFactor k base e t).val ρ < m := by
        rw [val_repSqFactor ρ base e t hrk]
        split
        · exact hbase
        · rw [Nat.mod_eq_of_lt (one_lt_two_pow_bprW k)]; omega
      have hu2_lt : (u t).val ρ * (u t).val ρ < 2 ^ (2 * k) := by
        have h1 := Nat.lt_of_lt_of_le ih_lt hmk
        rw [Nat.two_mul, Nat.pow_add]
        exact Nat.mul_lt_mul'' h1 h1
      have hlhs_lt : (u t).val ρ * (u t).val ρ * (repSqFactor k base e t).val ρ < 2 ^ bprW k := by
        have h1 := Nat.lt_of_lt_of_le hfac_lt hmk
        have h3k : (u t).val ρ * (u t).val ρ * (repSqFactor k base e t).val ρ < 2 ^ (3 * k) := by
          rw [show 3 * k = 2 * k + k by omega, Nat.pow_add]
          exact Nat.mul_lt_mul'' hu2_lt h1
        exact Nat.lt_of_lt_of_le h3k (Nat.pow_le_pow_right (by decide) (by have := bprW_ge_witness k; omega))
      have hu2W : (u t).val ρ * (u t).val ρ < 2 ^ bprW k :=
        Nat.lt_of_lt_of_le hu2_lt (Nat.pow_le_pow_right (by decide) (by have := bprW_ge_witness k; omega))
      have hqm_lt : (q t).val ρ * m < 2 ^ (4 * k) := by
        have hm1 : m ≤ 2 ^ k := hmk
        rw [show 4 * k = 3 * k + k by omega, Nat.pow_add]
        exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (hq_lt t hrk) (by omega))
          (Nat.mul_le_mul_left _ hm1)
      have hqmW : (q t).val ρ * m < 2 ^ bprW k :=
        Nat.lt_of_lt_of_le hqm_lt (Nat.pow_le_pow_right (by decide) (by have := bprW_ge_witness k; omega))
      have hrhs_lt : (u (t + 1)).val ρ + (q t).val ρ * m < 2 ^ bprW k := by
        have hsum : (u (t + 1)).val ρ + (q t).val ρ * m < 2 ^ (4 * k + 1) := by
          have h1 : (u (t + 1)).val ρ < 2 ^ (4 * k) :=
            Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hlt_m hmk)
              (Nat.pow_le_pow_right (by decide) (by omega))
          rw [Nat.pow_succ, Nat.mul_two]; omega
        exact Nat.lt_of_lt_of_le hsum (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (bprW_ge_witness k)))
      rw [Nat.mod_eq_of_lt hu2W, Nat.mod_eq_of_lt hlhs_lt,
        Nat.mod_eq_of_lt hqmW, Nat.mod_eq_of_lt hrhs_lt] at heq_f
      have hmod := congrArg (· % m) heq_f
      have hrhs_mod : ((u (t + 1)).val ρ + (q t).val ρ * m) % m = (u (t + 1)).val ρ := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_m]
      rw [hrhs_mod] at hmod
      refine ⟨?_, hlt_m⟩
      rw [← hmod, ih_eq, val_repSqFactor ρ base e t hrk, heBit (k - 1 - t) (by omega),
        div_pow_step (e.val ρ) k t hrk, Nat.mod_eq_of_lt (one_lt_two_pow_bprW k)]
      cases (e.val ρ).testBit (k - 1 - t)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact mod_pow_even (base.val ρ) (e.val ρ / 2 ^ (k - t)) m
      · simp only [↓reduceIte]
        exact mod_pow_split (base.val ρ) (e.val ρ / 2 ^ (k - t)) m (by omega)

private noncomputable def dhWitnessFin {k : Nat} (m g otherVal a : Nat) (j : Fin (dhPrivSize k)) : Bool :=
  let v := j.1
  if v < k then a.testBit v
  else if v < k + k * k then
    let idx := v - k
    let t := idx / k + 1
    let b := idx % k
    ((g ^ (a / 2 ^ (k - t))) % m).testBit b
  else if v < k + 4 * (k * k) then
    let idx := v - (k + k * k)
    let t := idx / (3 * k)
    let b := idx % (3 * k)
    let u := (g ^ (a / 2 ^ (k - t))) % m
    let fac := if a.testBit (k - 1 - t) then g else 1
    ((u * u * fac) / m).testBit b
  else if v < k + 5 * (k * k) then
    let idx := v - (k + 4 * (k * k))
    let t := idx / k + 1
    let b := idx % k
    ((otherVal ^ (a / 2 ^ (k - t))) % m).testBit b
  else
    let idx := v - (k + 5 * (k * k))
    let t := idx / (3 * k)
    let b := idx % (3 * k)
    let u := (otherVal ^ (a / 2 ^ (k - t))) % m
    let fac := if a.testBit (k - 1 - t) then otherVal else 1
    ((u * u * fac) / m).testBit b

private theorem dhWitness_exp_val {k : Nat} (m g otherVal a : Nat) (ha : a < 2 ^ k)
    (priv : Fin (dhPrivSize k) → Nat) (ρ : Nat → Bool)
    (hρ : ∀ j : Fin (dhPrivSize k), ρ (priv j) = dhWitnessFin m g otherVal a j) :
    (dhPrivExp k priv).val ρ = a := by
  dsimp only [dhPrivExp, dhSlice]
  rw [val_padVarVec (bprW k) k (k_le_bprW k)]
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_finNatVal]
  by_cases hi : i < k
  · simp only [hi, ↓reduceDIte]
    have harg : ρ (priv ⟨0 + ↑(⟨i, hi⟩ : Fin k), by
        change 0 + i < dhPrivSize k; dsimp only [dhPrivSize]; omega⟩) =
        ρ (priv ⟨i, by dsimp only [dhPrivSize]; omega⟩) := by
      congr 2; apply Fin.ext; dsimp only; omega
    rw [harg, hρ ⟨i, by dsimp only [dhPrivSize]; omega⟩]
    dsimp only [dhWitnessFin]; simp only [hi, ↓reduceIte]
  · simp only [hi, ↓reduceDIte]
    exact (Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le ha
      (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private theorem dhWitness_u_val {k : Nat} (m g otherVal a : Nat) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k)
    (ha : a < 2 ^ k) (priv : Fin (dhPrivSize k) → Nat) (ρ : Nat → Bool)
    (hρ : ∀ j : Fin (dhPrivSize k), ρ (priv j) = dhWitnessFin m g otherVal a j)
    (off val : Nat) (hoff : (off = k ∧ val = g) ∨ (off = k + 4 * (k * k) ∧ val = otherVal))
    (hub : off + k * k ≤ dhPrivSize k) (t : Nat) (ht : t ≤ k) :
    (dhPrivU k priv off hub t).val ρ = (val ^ (a / 2 ^ (k - t))) % m := by
  cases t with
  | zero =>
      dsimp only [dhPrivU, oneVec]; simp only [↓reduceIte, val_constVec]
      rw [Nat.mod_eq_of_lt (one_lt_two_pow_bprW k), Nat.sub_zero, Nat.div_eq_of_lt ha, Nat.pow_zero,
        Nat.mod_eq_of_lt (by omega)]
  | succ t' =>
      dsimp only [dhPrivU]
      have hne : t' + 1 ≠ 0 := Nat.succ_ne_zero t'
      have hlt : t' + 1 - 1 < k := by omega
      simp only [hne, hlt, ↓reduceIte, ↓reduceDIte]
      dsimp only [dhSlice]; rw [val_padVarVec (bprW k) k (k_le_bprW k)]
      apply Nat.eq_of_testBit_eq; intro i; rw [testBit_finNatVal]
      by_cases hi : i < k
      · simp only [hi, ↓reduceDIte]
        have hmul_lt : t' * k + i < k * k := by
          have := Nat.mul_le_mul_right k (by omega : t' + 1 ≤ k)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        have hlt_priv : off + t' * k + i < dhPrivSize k := by omega
        have hlt_priv' : off + (t' + 1 - 1) * k + i < dhPrivSize k := by
          rw [show t' + 1 - 1 = t' by omega]; exact hlt_priv
        have harg : ρ (priv ⟨off + (t' + 1 - 1) * k + ↑(⟨i, hi⟩ : Fin k), hlt_priv'⟩) =
            ρ (priv ⟨off + t' * k + i, hlt_priv⟩) := by congr 2
        rw [harg, hρ ⟨off + t' * k + i, hlt_priv⟩]
        rcases hoff with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hp1 : k + t' * k + i < k + k * k := by omega
          have hp_sz : k + t' * k + i < dhPrivSize k := by dsimp only [dhPrivSize]; omega
          have hfin_eq : (⟨off + t' * k + i, hlt_priv⟩ : Fin (dhPrivSize k)) = ⟨k + t' * k + i, hp_sz⟩ :=
            Fin.ext (by dsimp only; rw [h1])
          have hn1 : ¬ (k + t' * k + i < k) := by omega
          have hfin : dhWitnessFin m g otherVal a ⟨off + t' * k + i, hlt_priv⟩ =
              (g ^ (a / 2 ^ (k - (t' + 1))) % m).testBit i := by
            rw [hfin_eq]; dsimp only [dhWitnessFin]; simp only [hn1, hp1, ↓reduceIte]
            rw [show k + t' * k + i - k = t' * k + i by omega, Nat.mul_comm t' k,
              Nat.mul_add_div (by omega : 0 < k), Nat.div_eq_of_lt hi, Nat.add_zero, Nat.mul_add_mod,
              Nat.mod_eq_of_lt hi]
          rw [hfin, h2]
        · have hp2 : k + 4 * (k * k) + t' * k + i < k + 5 * (k * k) := by omega
          have hp_sz : k + 4 * (k * k) + t' * k + i < dhPrivSize k := by dsimp only [dhPrivSize]; omega
          have hfin_eq : (⟨off + t' * k + i, hlt_priv⟩ : Fin (dhPrivSize k)) =
              ⟨k + 4 * (k * k) + t' * k + i, hp_sz⟩ := Fin.ext (by dsimp only; rw [h1])
          have hn1 : ¬ (k + 4 * (k * k) + t' * k + i < k) := by omega
          have hn2 : ¬ (k + 4 * (k * k) + t' * k + i < k + k * k) := by omega
          have hn3 : ¬ (k + 4 * (k * k) + t' * k + i < k + 4 * (k * k)) := by omega
          have hfin : dhWitnessFin m g otherVal a ⟨off + t' * k + i, hlt_priv⟩ =
              (otherVal ^ (a / 2 ^ (k - (t' + 1))) % m).testBit i := by
            rw [hfin_eq]; dsimp only [dhWitnessFin]; simp only [hn1, hn2, hn3, hp2, ↓reduceIte]
            rw [show k + 4 * (k * k) + t' * k + i - (k + 4 * (k * k)) = t' * k + i by omega,
              Nat.mul_comm t' k, Nat.mul_add_div (by omega : 0 < k), Nat.div_eq_of_lt hi, Nat.add_zero,
              Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
          rw [hfin, h2]
      · simp only [hi, ↓reduceDIte]
        exact (Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le
          (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hmk)
          (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private theorem dhWitness_q_val {k : Nat} (m g otherVal a : Nat) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k)
    (priv : Fin (dhPrivSize k) → Nat) (ρ : Nat → Bool)
    (hρ : ∀ j : Fin (dhPrivSize k), ρ (priv j) = dhWitnessFin m g otherVal a j)
    (off val : Nat) (hoff : (off = k + k * k ∧ val = g) ∨ (off = k + 5 * (k * k) ∧ val = otherVal))
    (hval : val < m) (hqb : off + 3 * (k * k) ≤ dhPrivSize k) (t : Nat) (ht : t < k) :
    (dhPrivQ k priv off hqb t).val ρ =
      (((val ^ (a / 2 ^ (k - t))) % m) * ((val ^ (a / 2 ^ (k - t))) % m) *
        (if a.testBit (k - 1 - t) then val else 1)) / m := by
  dsimp only [dhPrivQ]; simp only [ht, ↓reduceDIte]
  dsimp only [dhSlice]; rw [val_padVarVec (bprW k) (3 * k) (by unfold bprW bprKe; omega)]
  apply Nat.eq_of_testBit_eq; intro i; rw [testBit_finNatVal]
  have hq_lt : (((val ^ (a / 2 ^ (k - t))) % m) * ((val ^ (a / 2 ^ (k - t))) % m) *
      (if a.testBit (k - 1 - t) then val else 1)) / m < 2 ^ (3 * k) := by
    have hu : (val ^ (a / 2 ^ (k - t))) % m < m := Nat.mod_lt _ (by omega)
    have hfac : (if a.testBit (k - 1 - t) then val else 1) ≤ m := by split <;> omega
    have h1 : (val ^ (a / 2 ^ (k - t))) % m * ((val ^ (a / 2 ^ (k - t))) % m) < 2 ^ (2 * k) := by
      rw [Nat.two_mul, Nat.pow_add]; exact Nat.mul_lt_mul'' (Nat.lt_of_lt_of_le hu hmk) (Nat.lt_of_lt_of_le hu hmk)
    have hm3 : ((val ^ (a / 2 ^ (k - t))) % m) * ((val ^ (a / 2 ^ (k - t))) % m) *
        (if a.testBit (k - 1 - t) then val else 1) < m * (2 ^ (2 * k)) := by
      calc ((val ^ (a / 2 ^ (k - t))) % m) * ((val ^ (a / 2 ^ (k - t))) % m) *
            (if a.testBit (k - 1 - t) then val else 1)
          ≤ ((val ^ (a / 2 ^ (k - t))) % m) * ((val ^ (a / 2 ^ (k - t))) % m) * m := Nat.mul_le_mul_left _ hfac
        _ < 2 ^ (2 * k) * m := Nat.mul_lt_mul_of_pos_right h1 (by omega)
        _ = m * 2 ^ (2 * k) := Nat.mul_comm _ _
    exact Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hm3) (Nat.pow_le_pow_right (by decide) (by omega))
  by_cases hi : i < 3 * k
  · simp only [hi, ↓reduceDIte]
    have hm3k := Nat.mul_le_mul_right (3 * k) (by omega : t + 1 ≤ k)
    rw [Nat.add_mul, Nat.one_mul] at hm3k
    have hmul : k * (3 * k) = 3 * (k * k) := Nat.mul_left_comm k 3 k
    have hlt_priv : off + (t * (3 * k) + i) < dhPrivSize k := by dsimp only [dhPrivSize] at hqb ⊢; omega
    have hlt_priv' : off + t * (3 * k) + i < dhPrivSize k := by omega
    have harg : ρ (priv ⟨off + t * (3 * k) + ↑(⟨i, hi⟩ : Fin (3 * k)), hlt_priv'⟩) =
        ρ (priv ⟨off + (t * (3 * k) + i), hlt_priv⟩) := by congr 2; apply Fin.ext; dsimp only; omega
    rw [harg, hρ ⟨off + (t * (3 * k) + i), hlt_priv⟩]; dsimp only [dhWitnessFin]
    rcases hoff with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hn1 : ¬ (k + k * k + (t * (3 * k) + i) < k) := by omega
      have hn2 : ¬ (k + k * k + (t * (3 * k) + i) < k + k * k) := by omega
      have hp1 : k + k * k + (t * (3 * k) + i) < k + 4 * (k * k) := by omega
      simp only [hn1, hn2, hp1, ↓reduceIte]
      rw [show k + k * k + (t * (3 * k) + i) - (k + k * k) = t * (3 * k) + i by omega,
        Nat.mul_comm t (3 * k), Nat.mul_add_div (by omega : 0 < 3 * k),
        Nat.div_eq_of_lt hi, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    · have hn1 : ¬ (k + 5 * (k * k) + (t * (3 * k) + i) < k) := by omega
      have hn2 : ¬ (k + 5 * (k * k) + (t * (3 * k) + i) < k + k * k) := by omega
      have hn3 : ¬ (k + 5 * (k * k) + (t * (3 * k) + i) < k + 4 * (k * k)) := by omega
      have hn4 : ¬ (k + 5 * (k * k) + (t * (3 * k) + i) < k + 5 * (k * k)) := by omega
      simp only [hn1, hn2, hn3, hn4, ↓reduceIte]
      rw [show k + 5 * (k * k) + (t * (3 * k) + i) - (k + 5 * (k * k)) = t * (3 * k) + i by omega,
        Nat.mul_comm t (3 * k), Nat.mul_add_div (by omega : 0 < 3 * k),
        Nat.div_eq_of_lt hi, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  · simp only [hi, ↓reduceDIte]
    exact (Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hq_lt
      (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private theorem dhWitness_repSq_eval {k m : Nat} (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k)
    (ρ : Nat → Bool) (base e : BVec (bprW k)) (u q : Nat → BVec (bprW k))
    (hbase : base.val ρ < m) (_he : e.val ρ < 2 ^ k)
    (heBit : ∀ (j : Nat) (hj : j < k), (e ⟨j, Nat.lt_of_lt_of_le hj (k_le_bprW k)⟩).bEval ρ = (e.val ρ).testBit j)
    (hu_eq : ∀ t ≤ k, (u t).val ρ = (base.val ρ ^ (e.val ρ / 2 ^ (k - t))) % m)
    (hq_eq : ∀ t < k, (q t).val ρ =
      (((base.val ρ ^ (e.val ρ / 2 ^ (k - t))) % m) * ((base.val ρ ^ (e.val ρ / 2 ^ (k - t))) % m) *
        (if (e.val ρ).testBit (k - 1 - t) then base.val ρ else 1)) / m)
    (hq_lt : ∀ t < k, (q t).val ρ < 2 ^ (3 * k)) :
    ∀ {r : Nat}, r ≤ k → (repSqSteps k m base e u q r).bEval ρ = true := by
  intro r hrk
  induction r with
  | zero => rfl
  | succ t ih =>
      dsimp only [repSqSteps]
      simp only [BForm.bEval, Bool.and_eq_true]
      refine ⟨ih (Nat.le_of_lt hrk), ?_⟩
      dsimp only [repSqStepForm]
      simp only [BForm.bEval, Bool.and_eq_true]
      have hmW : m < 2 ^ bprW k := Nat.lt_of_le_of_lt hmk
        (Nat.pow_lt_pow_right (by decide) (by have := bprW_ge_witness k; omega))
      have h3kW : 2 ^ (3 * k) < 2 ^ bprW k :=
        Nat.pow_lt_pow_right (by decide) (by have := bprW_ge_witness k; omega)
      have hlt_u : (u (t + 1)).val ρ < m := by rw [hu_eq (t + 1) hrk]; exact Nat.mod_lt _ (by omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [bEval_vecEqForm_iff, val_mulVecW, val_mulVecW, val_addVecW, val_mulVecW, val_constVec,
          Nat.mod_eq_of_lt hmW, val_repSqFactor ρ base e t hrk, heBit (k - 1 - t) (by omega),
          hu_eq t (Nat.le_of_lt hrk), hu_eq (t + 1) hrk, hq_eq t hrk]
        have hu_t_lt : (base.val ρ ^ (e.val ρ / 2 ^ (k - t))) % m < 2 ^ k :=
          Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hmk
        have h1W : 1 < 2 ^ bprW k := one_lt_two_pow_bprW k
        rw [Nat.mod_eq_of_lt h1W]
        have hu2W : (base.val ρ ^ (e.val ρ / 2 ^ (k - t))) % m *
            ((base.val ρ ^ (e.val ρ / 2 ^ (k - t))) % m) < 2 ^ bprW k := by
          have h2k : (base.val ρ ^ (e.val ρ / 2 ^ (k - t))) % m *
              ((base.val ρ ^ (e.val ρ / 2 ^ (k - t))) % m) < 2 ^ (2 * k) := by
            rw [Nat.two_mul, Nat.pow_add]; exact Nat.mul_lt_mul'' hu_t_lt hu_t_lt
          exact Nat.lt_of_lt_of_le h2k (Nat.pow_le_pow_right (by decide) (by have := bprW_ge_witness k; omega))
        have hlhsW : (base.val ρ ^ (e.val ρ / 2 ^ (k - t))) % m *
            ((base.val ρ ^ (e.val ρ / 2 ^ (k - t))) % m) *
            (if (e.val ρ).testBit (k - 1 - t) then base.val ρ else 1) < 2 ^ bprW k := by
          have h3 : (base.val ρ ^ (e.val ρ / 2 ^ (k - t))) % m *
              ((base.val ρ ^ (e.val ρ / 2 ^ (k - t))) % m) *
              (if (e.val ρ).testBit (k - 1 - t) then base.val ρ else 1) < 2 ^ (3 * k) := by
            have hfac_lt' : (if (e.val ρ).testBit (k - 1 - t) then base.val ρ else 1) < 2 ^ k := by
              split
              · exact Nat.lt_of_lt_of_le hbase hmk
              · exact Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hk)
            rw [show 3 * k = 2 * k + k by omega, Nat.pow_add]
            have h2k : (base.val ρ ^ (e.val ρ / 2 ^ (k - t))) % m *
                ((base.val ρ ^ (e.val ρ / 2 ^ (k - t))) % m) < 2 ^ (2 * k) := by
              rw [Nat.two_mul, Nat.pow_add]; exact Nat.mul_lt_mul'' hu_t_lt hu_t_lt
            exact Nat.mul_lt_mul'' h2k hfac_lt'
          exact Nat.lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by decide) (by have := bprW_ge_witness k; omega))
        have hqm_lt' : (q t).val ρ * m < 2 ^ (4 * k) := by
          rw [show 4 * k = 3 * k + k by omega, Nat.pow_add]
          exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (hq_lt t hrk) (by omega))
            (Nat.mul_le_mul_left _ hmk)
        have hqmW : (q t).val ρ * m < 2 ^ bprW k :=
          Nat.lt_of_lt_of_le hqm_lt' (Nat.pow_le_pow_right (by decide) (by have := bprW_ge_witness k; omega))
        have hrhsW : (base.val ρ ^ (e.val ρ / 2 ^ (k - (t + 1)))) % m +
            ((base.val ρ ^ (e.val ρ / 2 ^ (k - t))) % m *
              ((base.val ρ ^ (e.val ρ / 2 ^ (k - t))) % m) *
              (if (e.val ρ).testBit (k - 1 - t) then base.val ρ else 1)) / m * m < 2 ^ bprW k := by
          have h1 : (base.val ρ ^ (e.val ρ / 2 ^ (k - (t + 1)))) % m < 2 ^ (4 * k) :=
            Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hmk)
              (Nat.pow_le_pow_right (by decide) (by omega))
          have hq_val := hq_eq t hrk
          rw [← hq_val]
          have hsum : (base.val ρ ^ (e.val ρ / 2 ^ (k - (t + 1)))) % m + (q t).val ρ * m <
              2 ^ (4 * k + 1) := by
            rw [Nat.pow_succ, Nat.mul_two]; omega
          exact Nat.lt_of_lt_of_le hsum (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (bprW_ge_witness k)))
        have hqmW' : ((base.val ρ ^ (e.val ρ / 2 ^ (k - t))) % m *
              ((base.val ρ ^ (e.val ρ / 2 ^ (k - t))) % m) *
              (if (e.val ρ).testBit (k - 1 - t) then base.val ρ else 1)) / m * m < 2 ^ bprW k := by
          rw [← hq_eq t hrk]; exact hqmW
        rw [Nat.mod_eq_of_lt hu2W, Nat.mod_eq_of_lt hlhsW,
          Nat.mod_eq_of_lt hqmW', Nat.mod_eq_of_lt hrhsW]
        have hdam := Nat.div_add_mod ((base.val ρ ^ (e.val ρ / 2 ^ (k - t))) % m *
          ((base.val ρ ^ (e.val ρ / 2 ^ (k - t))) % m) *
          (if (e.val ρ).testBit (k - 1 - t) then base.val ρ else 1)) m
        rw [Nat.mul_comm m _] at hdam
        have hstep_mod : ((base.val ρ ^ (e.val ρ / 2 ^ (k - t))) % m *
            ((base.val ρ ^ (e.val ρ / 2 ^ (k - t))) % m) *
            (if (e.val ρ).testBit (k - 1 - t) then base.val ρ else 1)) % m =
            (base.val ρ ^ (e.val ρ / 2 ^ (k - (t + 1)))) % m := by
          rw [div_pow_step (e.val ρ) k t hrk]
          cases (e.val ρ).testBit (k - 1 - t)
          · exact mod_pow_even (base.val ρ) (e.val ρ / 2 ^ (k - t)) m
          · exact mod_pow_split (base.val ρ) (e.val ρ / 2 ^ (k - t)) m (by omega)
        omega
      · rw [bEval_ltVec_iff, val_constVec, Nat.mod_eq_of_lt hmW]; exact hlt_u
      · rw [bEval_ltVec_iff, val_constVec, Nat.mod_eq_of_lt h3kW]; exact hq_lt t hrk

/-- **Exact Arithmetic Semantics of `dhPartyForm`:**
Under disjoint public (`pubSelf`, `pubOther`) and private (`priv`) variables over `X, Y < m`,
there exists a satisfying private Boolean assignment iff `∃ a < 2^k` with `pubSelf = g^a % m` and
bit `idx` of `pubOther^a % m` equal to `isAlice`. -/
theorem dhPartyForm_bEval_iff {k m g idx : Nat} (isAlice : Bool)
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k) (hgm : g < m) (hidx : idx < k)
    (pubSelf pubOther : BVec (bprW k)) (priv : Fin (dhPrivSize k) → Nat)
    (ρ₀ : Nat → Bool) (hpriv_inj : Function.Injective priv)
    (hself_indep : ∀ (ρ : Nat → Bool),
      (∀ n, (∀ p : Fin (dhPrivSize k), priv p ≠ n) → ρ n = ρ₀ n) →
      pubSelf.val ρ = pubSelf.val ρ₀ ∧ pubOther.val ρ = pubOther.val ρ₀) :
    (∃ ρPriv : Fin (dhPrivSize k) → Bool,
      (dhPartyForm k m g idx isAlice pubSelf pubOther priv).bEval
        (fun n => if h : ∃ p, priv p = n then ρPriv (Classical.choose h) else ρ₀ n) = true) ↔
    (pubSelf.val ρ₀ < m ∧ pubOther.val ρ₀ < m ∧
      ∃ a : Nat, a < 2 ^ k ∧ pubSelf.val ρ₀ = (g ^ a) % m ∧
        ((pubOther.val ρ₀ ^ a) % m).testBit idx = isAlice) := by
  let mkρ : (Fin (dhPrivSize k) → Bool) → Nat → Bool := fun ρPriv n =>
    if h : ∃ p, priv p = n then ρPriv (Classical.choose h) else ρ₀ n
  have hmk_pub : ∀ ρPriv, pubSelf.val (mkρ ρPriv) = pubSelf.val ρ₀ ∧
      pubOther.val (mkρ ρPriv) = pubOther.val ρ₀ := fun ρPriv =>
    hself_indep (mkρ ρPriv) (fun n hn => by
      dsimp only [mkρ]
      have hne : ¬ (∃ p, priv p = n) := fun ⟨p, hp⟩ => hn p hp
      simp only [hne, ↓reduceDIte])
  have hmk_priv : ∀ ρPriv (p : Fin (dhPrivSize k)), mkρ ρPriv (priv p) = ρPriv p := fun ρPriv p => by
    dsimp only [mkρ]
    have hex : ∃ p', priv p' = priv p := ⟨p, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact congrArg ρPriv (hpriv_inj (Classical.choose_spec hex))
  have hmW : m < 2 ^ bprW k := Nat.lt_of_le_of_lt hmk
    (Nat.pow_lt_pow_right (by decide) (by have := bprW_ge_witness k; omega))
  have hgW : g < 2 ^ bprW k := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hgm hmk)
    (Nat.pow_le_pow_right (by decide) (k_le_bprW k))
  have hpriv_q_lt : ∀ ρ baseOff h t,
      (dhPrivQ k priv baseOff h t).val ρ < 2 ^ (3 * k) := fun ρ baseOff h t => by
    dsimp only [dhPrivQ]
    split
    · dsimp only [dhSlice]
      rw [val_padVarVec (bprW k) (3 * k) (by unfold bprW bprKe; omega)]
      exact finNatVal_lt (3 * k) _
    · rw [val_zeroVec]; exact Nat.pow_pos (by decide)
  have hexp_lt : ∀ ρ, (dhPrivExp k priv).val ρ < 2 ^ k := fun ρ => by
    dsimp only [dhPrivExp, dhSlice]
    rw [val_padVarVec (bprW k) k (k_le_bprW k)]; exact finNatVal_lt k _
  have hexp_bit : ∀ ρ (j : Nat) (hj : j < k),
      ((dhPrivExp k priv) ⟨j, Nat.lt_of_lt_of_le hj (k_le_bprW k)⟩).bEval ρ =
        ((dhPrivExp k priv).val ρ).testBit j := fun ρ j hj => by
    dsimp only [dhPrivExp, dhSlice]
    rw [val_padVarVec (bprW k) k (k_le_bprW k), testBit_finNatVal]
    simp only [hj, ↓reduceDIte]
    dsimp only [padVarVec]
    simp only [hj, ↓reduceDIte]; rfl
  constructor
  · rintro ⟨ρPriv, hev⟩
    let ρ := mkρ ρPriv
    have hpub := hmk_pub ρPriv
    dsimp only [dhPartyForm] at hev
    simp only [BForm.bEval, Bool.and_eq_true] at hev
    obtain ⟨⟨⟨⟨⟨hs_m, ho_m⟩, hs1⟩, hveq⟩, hs2⟩, hbit⟩ := hev
    rw [bEval_ltVec_iff, val_constVec, Nat.mod_eq_of_lt hmW, hpub.1] at hs_m
    rw [bEval_ltVec_iff, val_constVec, Nat.mod_eq_of_lt hmW, hpub.2] at ho_m
    rw [bEval_vecEqForm_iff, hpub.1] at hveq
    have hinv1 := repSqSteps_bEval_true_inv hk hm2 hmk ρ (constVec (bprW k) g)
      (dhPrivExp k priv) (dhPrivU k priv k _) (dhPrivQ k priv (k + k * k) _)
      (by rw [val_constVec, Nat.mod_eq_of_lt hgW]; exact hgm) (hexp_lt ρ) (hexp_bit ρ)
      rfl (fun t _ => hpriv_q_lt ρ (k + k * k) _ t) (Nat.le_refl k) hs1
    have hinv2 := repSqSteps_bEval_true_inv hk hm2 hmk ρ pubOther
      (dhPrivExp k priv) (dhPrivU k priv (k + 4 * (k * k)) _) (dhPrivQ k priv (k + 5 * (k * k)) _)
      (by rw [hpub.2]; exact ho_m) (hexp_lt ρ) (hexp_bit ρ)
      rfl (fun t _ => hpriv_q_lt ρ (k + 5 * (k * k)) _ t) (Nat.le_refl k) hs2
    refine ⟨hs_m, ho_m, (dhPrivExp k priv).val ρ, hexp_lt ρ, ?_, ?_⟩
    · rw [hveq, hinv1.1, val_constVec, Nat.mod_eq_of_lt hgW, Nat.sub_self, Nat.pow_zero, Nat.div_one]
    · have hK_val := hinv2.1
      rw [hpub.2, Nat.sub_self, Nat.pow_zero, Nat.div_one] at hK_val
      have hu2_bit : (dhPrivU k priv (k + 4 * (k * k)) (by dsimp only [dhPrivSize]; omega) k
          ⟨idx, Nat.lt_of_lt_of_le hidx (k_le_bprW k)⟩).bEval ρ =
          ((pubOther.val ρ₀ ^ (dhPrivExp k priv).val ρ) % m).testBit idx := by
        rw [← hK_val]
        dsimp only [dhPrivU]
        have hkne : k ≠ 0 := by omega
        have hklt : k - 1 < k := by omega
        simp only [hkne, hklt, ↓reduceIte, ↓reduceDIte]
        dsimp only [dhSlice]
        rw [val_padVarVec (bprW k) k (k_le_bprW k), testBit_finNatVal]
        simp only [hidx, ↓reduceDIte]
        dsimp only [padVarVec]
        simp only [hidx, ↓reduceDIte]; rfl
      simp only [hidx, ↓reduceDIte] at hbit
      cases isAlice
      · simp only [Bool.false_eq_true, ↓reduceIte, BForm.bEval, Bool.not_eq_true'] at hbit
        rw [← hu2_bit]; exact hbit
      · simp only [↓reduceIte] at hbit
        rw [← hu2_bit, hbit]
  · rintro ⟨hs_m, ho_m, a, ha, hX_eq, hbit_eq⟩
    refine ⟨@dhWitnessFin k m g (pubOther.val ρ₀) a, ?_⟩
    let ρPriv := @dhWitnessFin k m g (pubOther.val ρ₀) a
    let ρ := mkρ ρPriv
    have hpub := hmk_pub ρPriv
    have hρp : ∀ j : Fin (dhPrivSize k), ρ (priv j) = ρPriv j := hmk_priv ρPriv
    have hexp_eq := dhWitness_exp_val m g (pubOther.val ρ₀) a ha priv ρ hρp
    have hu1_b : k + k * k ≤ dhPrivSize k := by dsimp only [dhPrivSize]; omega
    have hq1_b : k + k * k + 3 * (k * k) ≤ dhPrivSize k := by dsimp only [dhPrivSize]; omega
    have hu2_b : k + 4 * (k * k) + k * k ≤ dhPrivSize k := by dsimp only [dhPrivSize]; omega
    have hq2_b : k + 5 * (k * k) + 3 * (k * k) ≤ dhPrivSize k := by dsimp only [dhPrivSize]; omega
    have hu1_eq := dhWitness_u_val m g (pubOther.val ρ₀) a hm2 hmk ha priv ρ hρp
      k g (Or.inl ⟨rfl, rfl⟩) hu1_b
    have hu2_eq := dhWitness_u_val m g (pubOther.val ρ₀) a hm2 hmk ha priv ρ hρp
      (k + 4 * (k * k)) (pubOther.val ρ₀) (Or.inr ⟨rfl, rfl⟩) hu2_b
    have hq1_eq := dhWitness_q_val m g (pubOther.val ρ₀) a hm2 hmk priv ρ hρp
      (k + k * k) g (Or.inl ⟨rfl, rfl⟩) hgm hq1_b
    have hq2_eq := dhWitness_q_val m g (pubOther.val ρ₀) a hm2 hmk priv ρ hρp
      (k + 5 * (k * k)) (pubOther.val ρ₀) (Or.inr ⟨rfl, rfl⟩) ho_m hq2_b
    have hs1 := dhWitness_repSq_eval hk hm2 hmk ρ (constVec (bprW k) g)
      (dhPrivExp k priv) (dhPrivU k priv k hu1_b) (dhPrivQ k priv (k + k * k) hq1_b)
      (by rw [val_constVec, Nat.mod_eq_of_lt hgW]; exact hgm)
      (by rw [hexp_eq]; exact ha) (hexp_bit ρ)
      (fun t ht => by rw [val_constVec, Nat.mod_eq_of_lt hgW, hexp_eq]; exact hu1_eq t ht)
      (fun t ht => by rw [val_constVec, Nat.mod_eq_of_lt hgW, hexp_eq]; exact hq1_eq t ht)
      (fun t _ => hpriv_q_lt ρ (k + k * k) hq1_b t) (Nat.le_refl k)
    have hs2 := dhWitness_repSq_eval hk hm2 hmk ρ pubOther
      (dhPrivExp k priv) (dhPrivU k priv (k + 4 * (k * k)) hu2_b) (dhPrivQ k priv (k + 5 * (k * k)) hq2_b)
      (by rw [hpub.2]; exact ho_m) (by rw [hexp_eq]; exact ha) (hexp_bit ρ)
      (fun t ht => by rw [hpub.2, hexp_eq]; exact hu2_eq t ht)
      (fun t ht => by rw [hpub.2, hexp_eq]; exact hq2_eq t ht)
      (fun t _ => hpriv_q_lt ρ (k + 5 * (k * k)) hq2_b t) (Nat.le_refl k)
    dsimp only [dhPartyForm]
    simp only [BForm.bEval, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, hs1⟩, ?_⟩, hs2⟩, ?_⟩
    · rw [bEval_ltVec_iff, val_constVec, Nat.mod_eq_of_lt hmW, hpub.1]; exact hs_m
    · rw [bEval_ltVec_iff, val_constVec, Nat.mod_eq_of_lt hmW, hpub.2]; exact ho_m
    · rw [bEval_vecEqForm_iff, hpub.1, hu1_eq k (Nat.le_refl k), Nat.sub_self, Nat.pow_zero, Nat.div_one]
      exact hX_eq
    · have hu2_bit : (dhPrivU k priv (k + 4 * (k * k)) hu2_b k
          ⟨idx, Nat.lt_of_lt_of_le hidx (k_le_bprW k)⟩).bEval ρ = isAlice := by
        have hu2_val : (dhPrivU k priv (k + 4 * (k * k)) hu2_b k).val ρ =
            (pubOther.val ρ₀ ^ a) % m := by
          rw [hu2_eq k (Nat.le_refl k), Nat.sub_self, Nat.pow_zero, Nat.div_one]
        rw [← hbit_eq, ← hu2_val]
        dsimp only [dhPrivU]
        have hkne : k ≠ 0 := by omega
        have hklt : k - 1 < k := by omega
        simp only [hkne, hklt, ↓reduceIte, ↓reduceDIte]
        dsimp only [dhSlice]
        rw [val_padVarVec (bprW k) k (k_le_bprW k), testBit_finNatVal]
        simp only [hidx, ↓reduceDIte]
        dsimp only [padVarVec]
        simp only [hidx, ↓reduceDIte]; rfl
      simp only [hidx, ↓reduceDIte]
      cases isAlice
      · simp only [Bool.false_eq_true, ↓reduceIte, BForm.bEval]; rw [hu2_bit]; rfl
      · simp only [↓reduceIte]; rw [hu2_bit]

/-! ## Section 2: `BForm` Tseitin Compilation, `dhSplitCNF`, & `NC¹`/`Tree`/`DAG`-Frege Refutations -/

private def substVar (f : Nat → Nat) : BForm → BForm
  | .var j => .var (f j)
  | .bot => .bot
  | .top => .top
  | .neg φ => .neg (substVar f φ)
  | .and φ ψ => .and (substVar f φ) (substVar f ψ)
  | .or φ ψ => .or (substVar f φ) (substVar f ψ)
  | .imp φ ψ => .imp (substVar f φ) (substVar f ψ)

private def substVarVec {W : Nat} (f : Nat → Nat) (A : BVec W) : BVec W :=
  fun j => substVar f (A j)

private theorem substVar_bSize (f : Nat → Nat) : ∀ φ : BForm, (substVar f φ).bSize = φ.bSize
  | .var _ | .bot | .top => rfl
  | .neg φ => by dsimp only [substVar, BForm.bSize]; rw [substVar_bSize f φ]
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      dsimp only [substVar, BForm.bSize]
      rw [substVar_bSize f φ, substVar_bSize f ψ]

private theorem substVarVec_constVec (f : Nat → Nat) (W n : Nat) :
    substVarVec f (constVec W n) = constVec W n := by
  funext j; dsimp only [substVarVec, substVar, constVec]; split <;> rfl

private theorem substVarVec_zeroVec (f : Nat → Nat) (W : Nat) :
    substVarVec f (zeroVec W) = zeroVec W := rfl

private theorem substVarVec_oneVec (f : Nat → Nat) (W : Nat) :
    substVarVec f (oneVec W) = oneVec W :=
  substVarVec_constVec f W 1

private theorem substVarVec_padVarVec (f : Nat → Nat) (W len : Nat) (vars : Fin len → Nat) :
    substVarVec f (padVarVec W len vars) = padVarVec W len (fun j => f (vars j)) := by
  funext j; dsimp only [substVarVec, substVar, padVarVec]; split <;> rfl

private theorem substVar_iteForm (f : Nat → Nat) (c t e : BForm) :
    substVar f (iteForm c t e) = iteForm (substVar f c) (substVar f t) (substVar f e) := rfl

private theorem substVarVec_iteVec (f : Nat → Nat) {W : Nat} (c : BForm) (A B : BVec W) :
    substVarVec f (iteVec c A B) = iteVec (substVar f c) (substVarVec f A) (substVarVec f B) := rfl

private theorem substVar_xor3 (f : Nat → Nat) (a b c : BForm) :
    substVar f (xor3 a b c) = xor3 (substVar f a) (substVar f b) (substVar f c) := rfl

private theorem substVar_maj3 (f : Nat → Nat) (a b c : BForm) :
    substVar f (maj3 a b c) = maj3 (substVar f a) (substVar f b) (substVar f c) := rfl

private theorem substVar_conjList (f : Nat → Nat) :
    ∀ L : List BForm, substVar f (conjList L) = conjList (L.map (substVar f))
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => by
      dsimp only [conjList, List.map_cons, substVar]
      exact congrArg (BForm.and _) (substVar_conjList f _)

private theorem substVar_vecEqForm (f : Nat → Nat) {W : Nat} (A B : BVec W) :
    substVar f (vecEqForm A B) = vecEqForm (substVarVec f A) (substVarVec f B) := by
  dsimp only [vecEqForm]
  rw [substVar_conjList, List.map_ofFn]
  rfl

private theorem substVar_ltVecAux (f : Nat → Nat) {W : Nat} (A B : BVec W) :
    ∀ r : Nat, substVar f (ltVecAux A B r) = ltVecAux (substVarVec f A) (substVarVec f B) r
  | 0 => rfl
  | r + 1 => by
      dsimp only [ltVecAux]
      split
      · dsimp only [substVar, BForm.iff, substVarVec]
        rw [substVar_ltVecAux f A B r]
      · exact substVar_ltVecAux f A B r

private theorem substVar_ltVec (f : Nat → Nat) {W : Nat} (A B : BVec W) :
    substVar f (ltVec A B) = ltVec (substVarVec f A) (substVarVec f B) :=
  substVar_ltVecAux f A B W

private theorem substVar_carryBit (f : Nat → Nat) {W : Nat} (A B : BVec W) :
    ∀ j : Nat, substVar f (carryBit A B j) = carryBit (substVarVec f A) (substVarVec f B) j
  | 0 => rfl
  | j + 1 => by
      dsimp only [carryBit]
      split
      · dsimp only [substVar, substVarVec]
        rw [substVar_carryBit f A B j]
      · rfl

private theorem substVarVec_addVecW (f : Nat → Nat) {W : Nat} (A B : BVec W) :
    substVarVec f (addVecW A B) = addVecW (substVarVec f A) (substVarVec f B) := by
  funext j
  dsimp only [substVarVec, addVecW]
  rw [substVar_xor3, substVar_carryBit]

private theorem substVarVec_csa32W (f : Nat → Nat) {W : Nat} (A B C : BVec W) :
    (substVarVec f (csa32W A B C).1, substVarVec f (csa32W A B C).2) =
      csa32W (substVarVec f A) (substVarVec f B) (substVarVec f C) := by
  ext j <;> dsimp only [substVarVec, csa32W]
  · rfl
  · split <;> rfl

private theorem substVarVec_csa42W (f : Nat → Nat) {W : Nat} (A B C D : BVec W) :
    (substVarVec f (csa42W A B C D).1, substVarVec f (csa42W A B C D).2) =
      csa42W (substVarVec f A) (substVarVec f B) (substVarVec f C) (substVarVec f D) := by
  dsimp only [csa42W]
  have h1 := substVarVec_csa32W f A B C
  have h2 := substVarVec_csa32W f (csa32W A B C).1 (csa32W A B C).2 D
  rw [← h1]
  exact h2

private def mapCSATree {W : Nat} (f : Nat → Nat) : CSATree W → CSATree W
  | .leaf A => .leaf (substVarVec f A)
  | .node l r => .node (mapCSATree f l) (mapCSATree f r)

private theorem csaTree_map_pair {W : Nat} (f : Nat → Nat) :
    ∀ t : CSATree W,
      (mapCSATree f t).pair = (substVarVec f t.pair.1, substVarVec f t.pair.2)
  | .leaf A => by dsimp only [mapCSATree, CSATree.pair]; rw [substVarVec_zeroVec]
  | .node l r => by
      dsimp only [mapCSATree, CSATree.pair]
      rw [csaTree_map_pair f l, csaTree_map_pair f r]
      exact (substVarVec_csa42W f l.pair.1 l.pair.2 r.pair.1 r.pair.2).symm

private theorem pushCSATree_map {W : Nat} (f : Nat → Nat) :
    ∀ (t : CSATree W) (F : CSAForest W),
      pushCSATree (mapCSATree f t) (F.map (Option.map (mapCSATree f))) =
        (pushCSATree t F).map (Option.map (mapCSATree f))
  | _, [] => rfl
  | _, none :: _ => rfl
  | t, some u :: rest => by
      dsimp only [List.map_cons, Option.map_some, pushCSATree]
      exact congrArg (none :: ·) (pushCSATree_map f (.node t u) rest)

private theorem buildCSAForest_map {W : Nat} (f : Nat → Nat) :
    ∀ L : List (BVec W),
      buildCSAForest (L.map (substVarVec f)) =
        (buildCSAForest L).map (Option.map (mapCSATree f))
  | [] => rfl
  | A :: rest => by
      rw [List.map_cons]
      dsimp only [buildCSAForest]
      rw [buildCSAForest_map f rest]
      exact pushCSATree_map f (.leaf A) (buildCSAForest rest)

private theorem forestPair_map {W : Nat} (f : Nat → Nat) :
    ∀ F : CSAForest W,
      forestPair (F.map (Option.map (mapCSATree f))) =
        (substVarVec f (forestPair F).1, substVarVec f (forestPair F).2)
  | [] => by rw [List.map_nil]; dsimp only [forestPair]; rw [substVarVec_zeroVec]
  | none :: rest => forestPair_map f rest
  | some t :: rest => by
      rw [List.map_cons, Option.map_some]
      dsimp only [forestPair]
      rw [csaTree_map_pair f t, forestPair_map f rest]
      exact (substVarVec_csa42W f t.pair.1 t.pair.2 (forestPair rest).1 (forestPair rest).2).symm

private theorem substVarVec_sumVecsW (f : Nat → Nat) {W : Nat} (L : List (BVec W)) :
    substVarVec f (sumVecsW L) = sumVecsW (L.map (substVarVec f)) := by
  dsimp only [sumVecsW]
  rw [buildCSAForest_map, forestPair_map, substVarVec_addVecW]

private theorem substVarVec_mulVecW (f : Nat → Nat) {W : Nat} (A B : BVec W) :
    substVarVec f (mulVecW A B) = mulVecW (substVarVec f A) (substVarVec f B) := by
  dsimp only [mulVecW]
  rw [substVarVec_sumVecsW]
  congr 1
  dsimp only [mulRowsW]
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  funext i
  dsimp only [Function.comp_apply, substVarVec, mulRowW]
  split <;> rfl

private theorem substVar_repSqFactor (f : Nat → Nat) {k : Nat} (base e : BVec (bprW k))
    (t : Nat) :
    substVarVec f (repSqFactor k base e t) =
      repSqFactor k (substVarVec f base) (substVarVec f e) t := by
  dsimp only [repSqFactor]
  split
  · rw [substVarVec_iteVec, substVarVec_oneVec]; rfl
  · exact substVarVec_oneVec f _

private theorem substVar_repSqStepForm (f : Nat → Nat) {k m : Nat}
    (base e u_cur u_next q_t : BVec (bprW k)) (t : Nat) :
    substVar f (repSqStepForm k m base e u_cur u_next q_t t) =
      repSqStepForm k m (substVarVec f base) (substVarVec f e)
        (substVarVec f u_cur) (substVarVec f u_next) (substVarVec f q_t) t := by
  dsimp only [repSqStepForm, substVar, substBForm]
  rw [substVar_vecEqForm, substVarVec_mulVecW, substVarVec_mulVecW, substVar_repSqFactor,
    substVarVec_addVecW, substVarVec_mulVecW, substVarVec_constVec,
    substVar_ltVec, substVarVec_constVec, substVar_ltVec, substVarVec_constVec]

private theorem substVar_repSqSteps (f : Nat → Nat) {k m : Nat}
    (base e : BVec (bprW k)) (u q : Nat → BVec (bprW k)) :
    ∀ r : Nat,
      substVar f (repSqSteps k m base e u q r) =
        repSqSteps k m (substVarVec f base) (substVarVec f e)
          (fun t => substVarVec f (u t)) (fun t => substVarVec f (q t)) r
  | 0 => rfl
  | r + 1 => by
      dsimp only [repSqSteps, substVar, substBForm]
      rw [substVar_repSqSteps f base e u q r, substVar_repSqStepForm]

private theorem substVar_dhPrivU (f : Nat → Nat) {k : Nat} (priv : Fin (dhPrivSize k) → Nat)
    (baseOff : Nat) (h : baseOff + k * k ≤ dhPrivSize k) (t : Nat) :
    substVarVec f (dhPrivU k priv baseOff h t) = dhPrivU k (fun p => f (priv p)) baseOff h t := by
  dsimp only [dhPrivU]
  split
  · exact substVarVec_oneVec f _
  · split
    · dsimp only [dhSlice]; exact substVarVec_padVarVec f _ _ _
    · exact substVarVec_zeroVec f _

private theorem substVar_dhPrivQ (f : Nat → Nat) {k : Nat} (priv : Fin (dhPrivSize k) → Nat)
    (baseOff : Nat) (h : baseOff + 3 * (k * k) ≤ dhPrivSize k) (t : Nat) :
    substVarVec f (dhPrivQ k priv baseOff h t) = dhPrivQ k (fun p => f (priv p)) baseOff h t := by
  dsimp only [dhPrivQ]
  split
  · dsimp only [dhSlice]; exact substVarVec_padVarVec f _ _ _
  · exact substVarVec_zeroVec f _

private theorem substVar_dhPartyForm (f : Nat → Nat) {k m g idx : Nat} (isAlice : Bool)
    (pubSelf pubOther : BVec (bprW k)) (priv : Fin (dhPrivSize k) → Nat) :
    substVar f (dhPartyForm k m g idx isAlice pubSelf pubOther priv) =
      dhPartyForm k m g idx isAlice (substVarVec f pubSelf) (substVarVec f pubOther)
        (fun p => f (priv p)) := by
  dsimp only [dhPartyForm]
  have ha : substVarVec f (dhPrivExp k priv) = dhPrivExp k (fun p => f (priv p)) := by
    dsimp only [dhPrivExp, dhSlice]; exact substVarVec_padVarVec f _ _ _
  have hu1 : (fun t => substVarVec f (dhPrivU k priv k (by dsimp only [dhPrivSize]; omega) t)) =
      dhPrivU k (fun p => f (priv p)) k (by dsimp only [dhPrivSize]; omega) :=
    funext (substVar_dhPrivU f priv k _)
  have hq1 : (fun t => substVarVec f (dhPrivQ k priv (k + k * k) (by dsimp only [dhPrivSize]; omega) t)) =
      dhPrivQ k (fun p => f (priv p)) (k + k * k) (by dsimp only [dhPrivSize]; omega) :=
    funext (substVar_dhPrivQ f priv (k + k * k) _)
  have hu2 : (fun t => substVarVec f (dhPrivU k priv (k + 4 * (k * k)) (by dsimp only [dhPrivSize]; omega) t)) =
      dhPrivU k (fun p => f (priv p)) (k + 4 * (k * k)) (by dsimp only [dhPrivSize]; omega) :=
    funext (substVar_dhPrivU f priv (k + 4 * (k * k)) _)
  have hq2 : (fun t => substVarVec f (dhPrivQ k priv (k + 5 * (k * k)) (by dsimp only [dhPrivSize]; omega) t)) =
      dhPrivQ k (fun p => f (priv p)) (k + 5 * (k * k)) (by dsimp only [dhPrivSize]; omega) :=
    funext (substVar_dhPrivQ f priv (k + 5 * (k * k)) _)
  have hbit : substVar f (if h : idx < k then dhPrivU k priv (k + 4 * (k * k))
        (by dsimp only [dhPrivSize]; omega) k ⟨idx, Nat.lt_of_lt_of_le h (k_le_bprW k)⟩ else .bot) =
      if h : idx < k then dhPrivU k (fun p => f (priv p)) (k + 4 * (k * k))
        (by dsimp only [dhPrivSize]; omega) k ⟨idx, Nat.lt_of_lt_of_le h (k_le_bprW k)⟩ else .bot := by
    split
    · exact congrFun (substVar_dhPrivU f priv (k + 4 * (k * k)) _ k) _
    · rfl
  have hout : substVar f (if isAlice then
        (if h : idx < k then dhPrivU k priv (k + 4 * (k * k))
          (by dsimp only [dhPrivSize]; omega) k ⟨idx, Nat.lt_of_lt_of_le h (k_le_bprW k)⟩ else .bot)
      else .neg (if h : idx < k then dhPrivU k priv (k + 4 * (k * k))
        (by dsimp only [dhPrivSize]; omega) k ⟨idx, Nat.lt_of_lt_of_le h (k_le_bprW k)⟩ else .bot)) =
      if isAlice then
        (if h : idx < k then dhPrivU k (fun p => f (priv p)) (k + 4 * (k * k))
          (by dsimp only [dhPrivSize]; omega) k ⟨idx, Nat.lt_of_lt_of_le h (k_le_bprW k)⟩ else .bot)
      else .neg (if h : idx < k then dhPrivU k (fun p => f (priv p)) (k + 4 * (k * k))
        (by dsimp only [dhPrivSize]; omega) k ⟨idx, Nat.lt_of_lt_of_le h (k_le_bprW k)⟩ else .bot) := by
    cases isAlice
    · change BForm.neg (substVar f _) = _; rw [hbit]; rfl
    · exact hbit
  change (((((substVar f (ltVec pubSelf (constVec (bprW k) m))).and
      (substVar f (ltVec pubOther (constVec (bprW k) m)))).and
      (substVar f (repSqSteps k m (constVec (bprW k) g) (dhPrivExp k priv) _ _ k))).and
      (substVar f (vecEqForm pubSelf _))).and
      (substVar f (repSqSteps k m pubOther (dhPrivExp k priv) _ _ k))).and _ = _
  rw [substVar_ltVec, substVarVec_constVec, substVar_ltVec, substVarVec_constVec,
    substVar_repSqSteps, substVarVec_constVec, substVar_vecEqForm,
    substVar_repSqSteps, ha, hu1, hq1, hu2, hq2, hout]
  rw [congrFun hu1 k]

/-- Compile a propositional formula `BForm` incrementally onto an `InterpGate` list. -/
def compileBFormStep {n : Nat} (varsOk : Nat → Option (Fin n)) (gs : List (InterpGate n)) :
    BForm → List (InterpGate n) × InterpWire n
  | .var j =>
      match varsOk j with
      | some v => (gs, .lit v true)
      | none => (gs, .const false)
  | .bot => (gs, .const false)
  | .top => (gs, .const true)
  | .neg φ =>
      let (gs₁, w₁) := compileBFormStep varsOk gs φ
      (gs₁ ++ [.not w₁], .gate gs₁.length)
  | .and φ ψ =>
      let (gs₁, w₁) := compileBFormStep varsOk gs φ
      let (gs₂, w₂) := compileBFormStep varsOk gs₁ ψ
      (gs₂ ++ [.and w₁ w₂], .gate gs₂.length)
  | .or φ ψ =>
      let (gs₁, w₁) := compileBFormStep varsOk gs φ
      let (gs₂, w₂) := compileBFormStep varsOk gs₁ ψ
      (gs₂ ++ [.or w₁ w₂], .gate gs₂.length)
  | .imp φ ψ =>
      let (gs₁, w₁) := compileBFormStep varsOk gs φ
      let (gs₂, w₂) := compileBFormStep varsOk gs₁ ψ
      let gs₃ := gs₂ ++ [.not w₁]
      (gs₃ ++ [.or (.gate gs₂.length) w₂], .gate gs₃.length)

private theorem gates_snoc_valid {n : Nat} (gs gs' : List (InterpGate n)) (g : InterpGate n)
    (hgs' : gs' = gs ++ [g]) (hwf : ∀ i (hi : i < gs.length), gs[i].valid i = true)
    (hg : g.valid gs.length = true) : ∀ i (hi : i < gs'.length), gs'[i].valid i = true := by
  subst hgs'; intro i hi; rw [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < gs.length
  · rw [List.getElem_append_left hlt]; exact hwf i hlt
  · have heq : i = gs.length := by omega
    subst heq; rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]; exact hg

private theorem compileBFormStep_inv {n : Nat} (varsOk : Nat → Option (Fin n)) :
    ∀ (φ : BForm) (gs : List (InterpGate n)),
      (∀ i (hi : i < gs.length), gs[i].valid i = true) →
      let res := compileBFormStep varsOk gs φ
      (∃ tail : List (InterpGate n), res.1 = gs ++ tail ∧ tail.length ≤ 2 * φ.bSize) ∧
      (∀ i (hi : i < res.1.length), res.1[i].valid i = true) ∧
      res.2.valid res.1.length = true ∧
      ∀ a : Assignment n,
        res.2.eval a (evalInterpGates a res.1 []) =
          φ.bEval (fun j => match varsOk j with | some v => a v | none => false)
  | .var j, gs, hgs => by
      dsimp only [compileBFormStep, BForm.bEval]
      cases hok : varsOk j <;> dsimp only
      · refine ⟨⟨[], (List.append_nil gs).symm, by simp [BForm.bSize]⟩, hgs, rfl, fun _ => rfl⟩
      · refine ⟨⟨[], (List.append_nil gs).symm, by simp [BForm.bSize]⟩, hgs, rfl, ?_⟩
        intro a; simp [InterpWire.eval]
  | .bot, gs, hgs | .top, gs, hgs =>
      ⟨⟨[], (List.append_nil gs).symm, by simp [BForm.bSize]⟩, hgs, rfl, fun _ => rfl⟩
  | .neg φ, gs, hgs => by
      obtain ⟨⟨t₁, ht₁, hsz₁⟩, hwf₁, hw₁, hev₁⟩ := compileBFormStep_inv varsOk φ gs hgs
      let res₁ := compileBFormStep varsOk gs φ
      refine ⟨⟨t₁ ++ [.not res₁.2], by dsimp only [compileBFormStep]; rw [ht₁, List.append_assoc],
          by simp only [List.length_append, List.length_singleton, BForm.bSize]; omega⟩,
        gates_snoc_valid _ _ _ rfl hwf₁ hw₁,
        by dsimp only [compileBFormStep, InterpWire.valid]; rw [List.length_append, List.length_singleton]
           exact decide_eq_true (Nat.lt_succ_self _),
        fun a => by dsimp only [compileBFormStep, InterpWire.eval, BForm.bEval]
                    rw [evalInterpGates_snoc_getD a res₁.1 (.not res₁.2)]; dsimp only [InterpGate.eval]; rw [hev₁ a]⟩
  | .and φ ψ, gs, hgs => by
      obtain ⟨⟨t₁, ht₁, hsz₁⟩, hwf₁, hw₁, hev₁⟩ := compileBFormStep_inv varsOk φ gs hgs
      let gs₁ := (compileBFormStep varsOk gs φ).1; let w₁ := (compileBFormStep varsOk gs φ).2
      obtain ⟨⟨t₂, ht₂, hsz₂⟩, hwf₂, hw₂, hev₂⟩ := compileBFormStep_inv varsOk ψ gs₁ hwf₁
      let gs₂ := (compileBFormStep varsOk gs₁ ψ).1; let w₂ := (compileBFormStep varsOk gs₁ ψ).2
      have hw₁_2 : w₁.valid gs₂.length = true := InterpWire.valid_mono
        (by dsimp only [gs₂]; rw [ht₂, List.length_append]; exact Nat.le_add_right _ _) hw₁
      have h_app : (compileBFormStep varsOk (compileBFormStep varsOk gs φ).1 ψ).1 = gs ++ t₁ ++ t₂ := by
        change (compileBFormStep varsOk gs₁ ψ).1 = _; rw [ht₂]; dsimp only [gs₁]; exact congrArg (· ++ t₂) ht₁
      refine ⟨⟨t₁ ++ t₂ ++ [.and w₁ w₂], by
          dsimp only [compileBFormStep]; rw [h_app]; simp only [List.append_assoc]; rfl,
          by simp only [List.length_append, List.length_singleton, BForm.bSize]; omega⟩,
        gates_snoc_valid _ _ _ rfl hwf₂ (Bool.and_eq_true_iff.mpr ⟨hw₁_2, hw₂⟩),
        by dsimp only [compileBFormStep, InterpWire.valid]; rw [List.length_append, List.length_singleton]
           exact decide_eq_true (Nat.lt_succ_self _),
        fun a => by
          dsimp only [compileBFormStep, InterpWire.eval, BForm.bEval]
          rw [evalInterpGates_snoc_getD a gs₂ (.and w₁ w₂)]; dsimp only [InterpGate.eval]
          have hw1_eval := InterpWire.eval_append a gs₁ t₂ hw₁; rw [← ht₂] at hw1_eval; rw [hw1_eval, hev₁ a, hev₂ a]⟩
  | .or φ ψ, gs, hgs => by
      obtain ⟨⟨t₁, ht₁, hsz₁⟩, hwf₁, hw₁, hev₁⟩ := compileBFormStep_inv varsOk φ gs hgs
      let gs₁ := (compileBFormStep varsOk gs φ).1; let w₁ := (compileBFormStep varsOk gs φ).2
      obtain ⟨⟨t₂, ht₂, hsz₂⟩, hwf₂, hw₂, hev₂⟩ := compileBFormStep_inv varsOk ψ gs₁ hwf₁
      let gs₂ := (compileBFormStep varsOk gs₁ ψ).1; let w₂ := (compileBFormStep varsOk gs₁ ψ).2
      have hw₁_2 : w₁.valid gs₂.length = true := InterpWire.valid_mono
        (by dsimp only [gs₂]; rw [ht₂, List.length_append]; exact Nat.le_add_right _ _) hw₁
      have h_app : (compileBFormStep varsOk (compileBFormStep varsOk gs φ).1 ψ).1 = gs ++ t₁ ++ t₂ := by
        change (compileBFormStep varsOk gs₁ ψ).1 = _; rw [ht₂]; dsimp only [gs₁]; exact congrArg (· ++ t₂) ht₁
      refine ⟨⟨t₁ ++ t₂ ++ [.or w₁ w₂], by
          dsimp only [compileBFormStep]; rw [h_app]; simp only [List.append_assoc]; rfl,
          by simp only [List.length_append, List.length_singleton, BForm.bSize]; omega⟩,
        gates_snoc_valid _ _ _ rfl hwf₂ (Bool.and_eq_true_iff.mpr ⟨hw₁_2, hw₂⟩),
        by dsimp only [compileBFormStep, InterpWire.valid]; rw [List.length_append, List.length_singleton]
           exact decide_eq_true (Nat.lt_succ_self _),
        fun a => by
          dsimp only [compileBFormStep, InterpWire.eval, BForm.bEval]
          rw [evalInterpGates_snoc_getD a gs₂ (.or w₁ w₂)]; dsimp only [InterpGate.eval]
          have hw1_eval := InterpWire.eval_append a gs₁ t₂ hw₁; rw [← ht₂] at hw1_eval; rw [hw1_eval, hev₁ a, hev₂ a]⟩
  | .imp φ ψ, gs, hgs => by
      obtain ⟨⟨t₁, ht₁, hsz₁⟩, hwf₁, hw₁, hev₁⟩ := compileBFormStep_inv varsOk φ gs hgs
      let gs₁ := (compileBFormStep varsOk gs φ).1; let w₁ := (compileBFormStep varsOk gs φ).2
      obtain ⟨⟨t₂, ht₂, hsz₂⟩, hwf₂, hw₂, hev₂⟩ := compileBFormStep_inv varsOk ψ gs₁ hwf₁
      let gs₂ := (compileBFormStep varsOk gs₁ ψ).1; let w₂ := (compileBFormStep varsOk gs₁ ψ).2
      let gs₃ := gs₂ ++ [.not w₁]
      have hw₁_2 : w₁.valid gs₂.length = true := InterpWire.valid_mono
        (by dsimp only [gs₂]; rw [ht₂, List.length_append]; exact Nat.le_add_right _ _) hw₁
      have hw₂_3 : w₂.valid gs₃.length = true := InterpWire.valid_mono
        (by dsimp only [gs₃]; rw [List.length_append, List.length_singleton]; exact Nat.le_succ _) hw₂
      have h_app : (compileBFormStep varsOk (compileBFormStep varsOk gs φ).1 ψ).1 = gs ++ t₁ ++ t₂ := by
        change (compileBFormStep varsOk gs₁ ψ).1 = _; rw [ht₂]; dsimp only [gs₁]; exact congrArg (· ++ t₂) ht₁
      have hwf₃ := gates_snoc_valid gs₂ gs₃ (.not w₁) rfl hwf₂ hw₁_2
      have hor_wf : (InterpGate.or (.gate gs₂.length) w₂).valid gs₃.length = true :=
        Bool.and_eq_true_iff.mpr ⟨by dsimp only [InterpWire.valid, gs₃]; rw [List.length_append, List.length_singleton]
                                     exact decide_eq_true (Nat.lt_succ_self _), hw₂_3⟩
      refine ⟨⟨t₁ ++ t₂ ++ [.not w₁, .or (.gate gs₂.length) w₂], by
          dsimp only [compileBFormStep]; rw [List.append_assoc]
          conv_lhs => arg 1; rw [h_app]
          simp only [List.append_assoc]; rfl,
          by simp only [List.length_append, List.length_cons, List.length_nil, BForm.bSize]; omega⟩,
        gates_snoc_valid gs₃ (gs₃ ++ [.or (.gate gs₂.length) w₂])
          (.or (.gate gs₂.length) w₂) rfl hwf₃ hor_wf,
        by dsimp only [compileBFormStep, InterpWire.valid]; simp only [List.length_append, List.length_singleton]
           exact decide_eq_true (Nat.lt_succ_self _),
        fun a => by
          dsimp only [compileBFormStep, InterpWire.eval, BForm.bEval]
          change (evalInterpGates a (gs₃ ++ [.or (.gate gs₂.length) w₂]) []).getD gs₃.length false = _
          rw [evalInterpGates_snoc_getD a gs₃ (.or (.gate gs₂.length) w₂)]; dsimp only [InterpGate.eval]
          have hnot_eval : (InterpWire.gate gs₂.length).eval a (evalInterpGates a gs₃ []) =
              !(φ.bEval (fun j => match varsOk j with | some v => a v | none => false)) := by
            dsimp only [InterpWire.eval, gs₃]; rw [evalInterpGates_snoc_getD a gs₂ (.not w₁)]
            dsimp only [InterpGate.eval]; have hw1_eval := InterpWire.eval_append a gs₁ t₂ hw₁
            rw [← ht₂] at hw1_eval; rw [hw1_eval, hev₁ a]
          rw [hnot_eval, InterpWire.eval_append a gs₂ [.not w₁] hw₂, hev₂ a]⟩

/-- Compile a `BForm` into a well-formed `InterpCircuit` of size `≤ 2 * φ.bSize`. -/
def compileBForm {n : Nat} (varsOk : Nat → Option (Fin n)) (φ : BForm) : InterpCircuit n :=
  let res := compileBFormStep varsOk [] φ
  ⟨res.1, res.2⟩

/-- Well-formedness of `compileBForm`. -/
theorem compileBForm_wellFormed {n : Nat} (varsOk : Nat → Option (Fin n)) (φ : BForm) :
    (compileBForm varsOk φ).WellFormed := by
  have h := compileBFormStep_inv varsOk φ [] (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
  exact ⟨h.2.2.1, h.2.1⟩

/-- Linear gate-count bound `(compileBForm varsOk φ).size ≤ 2 * φ.bSize`. -/
theorem compileBForm_size_le {n : Nat} (varsOk : Nat → Option (Fin n)) (φ : BForm) :
    (compileBForm varsOk φ).size ≤ 2 * φ.bSize := by
  obtain ⟨⟨t, ht, hsz⟩, _⟩ :=
    compileBFormStep_inv varsOk φ [] (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
  dsimp only [compileBForm, InterpCircuit.size]
  rw [ht, List.nil_append]; exact hsz

/-- Exact semantic agreement between `compileBForm` and `BForm.bEval`. -/
theorem compileBForm_eval {n : Nat} (varsOk : Nat → Option (Fin n)) (φ : BForm)
    (a : Assignment n) :
    (compileBForm varsOk φ).eval a =
      φ.bEval (fun j => match varsOk j with | some v => a v | none => false) :=
  (compileBFormStep_inv varsOk φ [] (fun _ hi => False.elim (Nat.not_lt_zero _ hi))).2.2.2 a

private def dhVarMap (k j : Nat) : Option (Fin (dhPrivSize k + 2 * k)) :=
  if h : j < dhPrivSize k + 2 * k then some ⟨j, h⟩ else none

private def dhPrivRaw (k : Nat) (p : Fin (dhPrivSize k)) : Nat := p.1

private def dhPubXRaw (k : Nat) : BVec (bprW k) :=
  padVarVec (bprW k) k (fun j => dhPrivSize k + j.1)

private def dhPubYRaw (k : Nat) : BVec (bprW k) :=
  padVarVec (bprW k) k (fun j => dhPrivSize k + k + j.1)

private def dhAliceFormRaw (k m g idx : Nat) : BForm :=
  aliceDHForm k m g idx (dhPubXRaw k) (dhPubYRaw k) (dhPrivRaw k)

private def dhBobFormRaw (k m g idx : Nat) : BForm :=
  bobDHForm k m g idx (dhPubXRaw k) (dhPubYRaw k) (dhPrivRaw k)

/-- Verifier circuit for Alice's half of the Diffie–Hellman split formula. -/
def dhAliceCircuit (k m g idx : Nat) : InterpCircuit (dhPrivSize k + 2 * k) :=
  compileBForm (dhVarMap k) (dhAliceFormRaw k m g idx)

/-- Verifier circuit for Bob's half of the Diffie–Hellman split formula. -/
def dhBobCircuit (k m g idx : Nat) : InterpCircuit (dhPrivSize k + 2 * k) :=
  compileBForm (dhVarMap k) (dhBobFormRaw k m g idx)

/-- **Bonet–Pitassi–Raz Diffie–Hellman Split CNF `DH_{k, m, g, idx}`:**
Disjoint Tseitin split CNF over Alice's private repeated-squaring witness variables,
Bob's private repeated-squaring witness variables, and `2 * k` shared public-key bits `(X, Y)`. -/
def dhSplitCNF (k m g idx : Nat) :
    SplitCNF (dhPrivSize k + (dhAliceCircuit k m g idx).gates.length)
      (dhPrivSize k + (dhBobCircuit k m g idx).gates.length) (2 * k) :=
  circuitPairToSplitCNF (dhAliceCircuit k m g idx) (dhBobCircuit k m g idx)

/-- Little-endian `k`-bit unsigned value of `X` encoded in shared `z : Assignment (2 * k)`. -/
def dhPubXVal (k : Nat) (z : Assignment (2 * k)) : Nat :=
  finNatVal k (fun j => z ⟨j.1, by omega⟩)

/-- Little-endian `k`-bit unsigned value of `Y` encoded in shared `z : Assignment (2 * k)`. -/
def dhPubYVal (k : Nat) (z : Assignment (2 * k)) : Nat :=
  finNatVal k (fun j => z ⟨k + j.1, by omega⟩)

private def dhPubFallback (k : Nat) (z : Assignment (2 * k)) (n : Nat) : Bool :=
  if h : dhPrivSize k ≤ n ∧ n < dhPrivSize k + 2 * k then z ⟨n - dhPrivSize k, by omega⟩ else false

private theorem dhPubXRaw_val {k : Nat} (z : Assignment (2 * k)) :
    (dhPubXRaw k).val (dhPubFallback k z) = dhPubXVal k z := by
  dsimp only [dhPubXRaw, dhPubXVal]
  rw [val_padVarVec _ _ (k_le_bprW k)]
  congr 1; funext j; dsimp only [dhPubFallback]
  split
  · exact congrArg z (Fin.ext (by dsimp only; omega))
  · exfalso; omega

private theorem dhPubYRaw_val {k : Nat} (z : Assignment (2 * k)) :
    (dhPubYRaw k).val (dhPubFallback k z) = dhPubYVal k z := by
  dsimp only [dhPubYRaw, dhPubYVal]
  rw [val_padVarVec _ _ (k_le_bprW k)]
  congr 1; funext j; dsimp only [dhPubFallback]
  split
  · exact congrArg z (Fin.ext (by dsimp only; omega))
  · exfalso; omega

private theorem dhPub_indep {k : Nat} (z : Assignment (2 * k)) (ρ : Nat → Bool)
    (hρ : ∀ n, (∀ p : Fin (dhPrivSize k), dhPrivRaw k p ≠ n) → ρ n = dhPubFallback k z n) :
    (dhPubXRaw k).val ρ = (dhPubXRaw k).val (dhPubFallback k z) ∧
      (dhPubYRaw k).val ρ = (dhPubYRaw k).val (dhPubFallback k z) := by
  dsimp only [dhPubXRaw, dhPubYRaw]
  rw [val_padVarVec _ _ (k_le_bprW k), val_padVarVec _ _ (k_le_bprW k),
    val_padVarVec _ _ (k_le_bprW k), val_padVarVec _ _ (k_le_bprW k)]
  constructor <;> congr 1 <;> funext j <;> apply hρ <;> intro p hp <;>
    exact absurd hp (by dsimp only [dhPrivRaw]; omega)

private theorem dhCompile_eval_eq {k : Nat} (p₀ : Assignment (dhPrivSize k))
    (z : Assignment (2 * k)) (φ : BForm) :
    (compileBForm (dhVarMap k) φ).eval (concatAssign p₀ z) =
      φ.bEval (fun n => if h : ∃ p, dhPrivRaw k p = n then p₀ (Classical.choose h) else
        dhPubFallback k z n) := by
  rw [compileBForm_eval]
  congr 1; funext n
  dsimp only [dhVarMap]
  by_cases hlt : n < dhPrivSize k
  · have hlt2 : n < dhPrivSize k + 2 * k := by omega
    have hex : ∃ p, dhPrivRaw k p = n := ⟨⟨n, hlt⟩, rfl⟩
    simp only [hlt2, ↓reduceDIte, hex]
    rw [concatAssign_left p₀ z ⟨n, hlt2⟩ hlt]
    have hch : Classical.choose hex = ⟨n, hlt⟩ := Fin.ext (Classical.choose_spec hex)
    rw [hch]
  · have hnex : ¬ (∃ p, dhPrivRaw k p = n) := fun ⟨p, hp⟩ => hlt (hp ▸ p.isLt)
    simp only [hnex, ↓reduceDIte]
    by_cases hlt2 : n < dhPrivSize k + 2 * k
    · simp only [hlt2, ↓reduceDIte]
      rw [concatAssign_right p₀ z ⟨n, hlt2⟩ hlt]
      dsimp only [dhPubFallback]
      split
      · rfl
      · exfalso; omega
    · simp only [hlt2, ↓reduceDIte]
      dsimp only [dhPubFallback]
      split
      · exfalso; omega
      · rfl

private theorem dhAliceCircuit_eval_iff {k m g idx : Nat}
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k) (hgm : g < m) (hidx : idx < k)
    (z : Assignment (2 * k)) :
    (∃ x₀ : Assignment (dhPrivSize k), (dhAliceCircuit k m g idx).eval (concatAssign x₀ z) = true) ↔
    (dhPubXVal k z < m ∧ dhPubYVal k z < m ∧
      ∃ a : Nat, a < 2 ^ k ∧ dhPubXVal k z = (g ^ a) % m ∧
        ((dhPubYVal k z ^ a) % m).testBit idx = true) := by
  have hpriv_inj : Function.Injective (dhPrivRaw k) := fun p₁ p₂ h => Fin.ext h
  have hparty := dhPartyForm_bEval_iff true hk hm2 hmk hgm hidx
    (dhPubXRaw k) (dhPubYRaw k) (dhPrivRaw k) (dhPubFallback k z) hpriv_inj (dhPub_indep z)
  rw [dhPubXRaw_val, dhPubYRaw_val] at hparty
  rw [← hparty]
  constructor
  · rintro ⟨x₀, hx₀⟩
    refine ⟨x₀, ?_⟩
    dsimp only [dhAliceCircuit, dhAliceFormRaw, aliceDHForm] at hx₀
    rw [dhCompile_eval_eq] at hx₀
    exact hx₀
  · rintro ⟨x₀, hx₀⟩
    let x₁ : Assignment (dhPrivSize k) := x₀
    refine ⟨x₁, ?_⟩
    dsimp only [dhAliceCircuit, dhAliceFormRaw, aliceDHForm]
    rw [dhCompile_eval_eq]
    exact hx₀

private theorem dhBobCircuit_eval_iff {k m g idx : Nat}
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k) (hgm : g < m) (hidx : idx < k)
    (z : Assignment (2 * k)) :
    (∃ y₀ : Assignment (dhPrivSize k), (dhBobCircuit k m g idx).eval (concatAssign y₀ z) = true) ↔
    (dhPubYVal k z < m ∧ dhPubXVal k z < m ∧
      ∃ b : Nat, b < 2 ^ k ∧ dhPubYVal k z = (g ^ b) % m ∧
        ((dhPubXVal k z ^ b) % m).testBit idx = false) := by
  have hpriv_inj : Function.Injective (dhPrivRaw k) := fun p₁ p₂ h => Fin.ext h
  have hparty := dhPartyForm_bEval_iff false hk hm2 hmk hgm hidx
    (dhPubYRaw k) (dhPubXRaw k) (dhPrivRaw k) (dhPubFallback k z) hpriv_inj
    (fun ρ hρ => (dhPub_indep z ρ hρ).symm)
  rw [dhPubXRaw_val, dhPubYRaw_val] at hparty
  rw [← hparty]
  constructor
  · rintro ⟨y₀, hy₀⟩
    refine ⟨y₀, ?_⟩
    dsimp only [dhBobCircuit, dhBobFormRaw, bobDHForm] at hy₀
    rw [dhCompile_eval_eq] at hy₀
    exact hy₀
  · rintro ⟨y₀, hy₀⟩
    let y₁ : Assignment (dhPrivSize k) := y₀
    refine ⟨y₁, ?_⟩
    dsimp only [dhBobCircuit, dhBobFormRaw, bobDHForm]
    rw [dhCompile_eval_eq]
    exact hy₀

/-- **Theorem 1a (Exact Diffie–Hellman Characterization of `dhSplitCNF`):**
For every `1 ≤ k`, `2 ≤ m ≤ 2^k`, `g < m`, `idx < k`, and shared assignment `z : Assignment (2 * k)`:
1. `(dhSplitCNF k m g idx).evalA x z` is satisfiable iff `X, Y < m` and `∃ a < 2^k, X = g^a % m` with
   `testBit (Y^a % m) idx = true`;
2. `(dhSplitCNF k m g idx).evalB y z` is satisfiable iff `Y, X < m` and `∃ b < 2^k, Y = g^b % m` with
   `testBit (X^b % m) idx = false`. -/
theorem dh_split_characterization {k m g idx : Nat}
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k) (hgm : g < m) (hidx : idx < k)
    (z : Assignment (2 * k)) :
    ((∃ x, (dhSplitCNF k m g idx).evalA x z = true) ↔
      (dhPubXVal k z < m ∧ dhPubYVal k z < m ∧
        ∃ a : Nat, a < 2 ^ k ∧ dhPubXVal k z = (g ^ a) % m ∧
          ((dhPubYVal k z ^ a) % m).testBit idx = true)) ∧
    ((∃ y, (dhSplitCNF k m g idx).evalB y z = true) ↔
      (dhPubYVal k z < m ∧ dhPubXVal k z < m ∧
        ∃ b : Nat, b < 2 ^ k ∧ dhPubYVal k z = (g ^ b) % m ∧
          ((dhPubXVal k z ^ b) % m).testBit idx = false)) :=
  ⟨(circuitPairToSplitCNF_evalA_iff (dhAliceCircuit k m g idx) (dhBobCircuit k m g idx)
      (compileBForm_wellFormed (dhVarMap k) (dhAliceFormRaw k m g idx)) z).trans
      (dhAliceCircuit_eval_iff hk hm2 hmk hgm hidx z),
   (circuitPairToSplitCNF_evalB_iff (dhAliceCircuit k m g idx) (dhBobCircuit k m g idx)
      (compileBForm_wellFormed (dhVarMap k) (dhBobFormRaw k m g idx)) z).trans
      (dhBobCircuit_eval_iff hk hm2 hmk hgm hidx z)⟩

/-- **Theorem 1b (Unconditional Unsatisfiability of `dhSplitCNF`):**
For every `1 ≤ k`, `2 ≤ m ≤ 2^k`, `g < m`, `idx < k`, `(dhSplitCNF k m g idx).toCNF` is
unconditionally unsatisfiable. -/
theorem dh_split_unsat {k m g idx : Nat}
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k) (hgm : g < m) (hidx : idx < k) :
    (dhSplitCNF k m g idx).toCNF.Unsatisfiable := by
  refine circuitPairToSplitCNF_unsat (dhAliceCircuit k m g idx) (dhBobCircuit k m g idx)
    (compileBForm_wellFormed (dhVarMap k) (dhAliceFormRaw k m g idx))
    (compileBForm_wellFormed (dhVarMap k) (dhBobFormRaw k m g idx)) ?_
  intro x₀ y₀ z ⟨hx, hy⟩
  obtain ⟨_, _, a, _, hX, hbitA⟩ := (dhAliceCircuit_eval_iff hk hm2 hmk hgm hidx z).mp ⟨x₀, hx⟩
  obtain ⟨_, _, b, _, hY, hbitB⟩ := (dhBobCircuit_eval_iff hk hm2 hmk hgm hidx z).mp ⟨y₀, hy⟩
  have heq : (dhPubYVal k z ^ a) % m = (dhPubXVal k z ^ b) % m := by
    rw [hY, hX, ← Nat.pow_mod (g ^ b) a m, ← Nat.pow_mod (g ^ a) b m,
      ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm b a]
  rw [heq, hbitB] at hbitA
  cases hbitA

/-! ### Section 2B: Tseitin-to-Frege Reconstruction & Polynomial `DAGFrege` / `TreeFrege` / `NC¹`-Frege Refutations -/

private theorem bSize_litToBForm_le {n : Nat} (l : Lit n) : (litToBForm l).bSize ≤ 2 := by
  dsimp only [litToBForm]
  cases l.sign <;> simp only [Bool.false_eq_true, ↓reduceIte, BForm.bSize] <;> omega

private theorem bSize_balOr_nonempty_le : ∀ n : Nat, ∀ L : List BForm,
    L.length = n → L ≠ [] → (∀ φ ∈ L, φ.bSize ≤ 2) → (balOr L).bSize + 1 ≤ 3 * L.length := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro L hn hne hmem
      rcases L with _ | ⟨φ, _ | ⟨ψ, rest⟩⟩
      · exact False.elim (hne rfl)
      · have := hmem φ (List.mem_cons_self ..)
        simp only [balOr, List.length_singleton]; omega
      · let l := φ :: ψ :: rest
        have hlen : 2 ≤ l.length := by simp [l]
        have hln : l.length = n := hn
        have hdiv : 1 ≤ l.length / 2 := Nat.div_pos hlen (by decide)
        have hdiv_lt : l.length / 2 < l.length := Nat.div_lt_self (by omega) (by decide)
        have htake_len : (l.take (l.length / 2)).length = l.length / 2 := by
          rw [List.length_take]; exact Nat.min_eq_left (Nat.le_of_lt hdiv_lt)
        have hn1 : (l.take (l.length / 2)).length < n := by
          rw [htake_len, ← hln]; exact hdiv_lt
        have hn2 : (l.drop (l.length / 2)).length < n := by
          rw [List.length_drop, hln]; omega
        have hne1 : l.take (l.length / 2) ≠ [] := by
          intro he; have := congrArg List.length he
          rw [htake_len, List.length_nil] at this; omega
        have hne2 : l.drop (l.length / 2) ≠ [] := by
          intro he; have := congrArg List.length he
          rw [List.length_drop, List.length_nil] at this; omega
        have h1 := ih _ hn1 (l.take (l.length / 2)) rfl hne1
          (fun x hx => hmem x (List.mem_of_mem_take hx))
        have h2 := ih _ hn2 (l.drop (l.length / 2)) rfl hne2
          (fun x hx => hmem x (List.mem_of_mem_drop hx))
        rw [balOr.eq_def]
        dsimp only [BForm.bSize]
        have hsplit : (l.take (l.length / 2)).length + (l.drop (l.length / 2)).length = l.length := by
          rw [← List.length_append, List.take_append_drop]
        change (balOr (l.take (l.length / 2))).bSize + (balOr (l.drop (l.length / 2))).bSize + 2 ≤
          3 * l.length
        omega

private theorem bSize_clauseToBalBForm_le {n : Nat} (C : Clause n) (hC : C.length ≤ 3) :
    (clauseToBalBForm C).bSize ≤ 9 := by
  dsimp only [clauseToBalBForm]
  rcases hC_nil : C with _ | ⟨a, rest⟩
  · simp [balOr, BForm.bSize]
  · have hmem : ∀ φ ∈ (a :: rest).map litToBForm, φ.bSize ≤ 2 := fun φ hφ => by
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hφ
      exact bSize_litToBForm_le l
    have h1 := bSize_balOr_nonempty_le _ ((a :: rest).map litToBForm) rfl (by simp) hmem
    rw [List.length_map] at h1
    rw [hC_nil] at hC
    omega

private theorem termsToClauses_width_le_3 {n : Nat} (ts : List (TseitinTerm n)) (hts : ts.length ≤ 3) :
    ∀ C ∈ termsToClauses ts, C.length ≤ 3 := by
  dsimp only [termsToClauses]
  split
  · intro C hC; cases hC
  · intro C hC
    obtain rfl := List.mem_singleton.mp hC
    exact Nat.le_trans (List.length_filterMap_le _ _) hts

private theorem gateTseitinClauses_width_le_3 {m N : Nat}
    (wireTerm : InterpWire m → Bool → TseitinTerm N) (outVar : Fin N) (g : InterpGate m) :
    ∀ C ∈ gateTseitinClauses wireTerm outVar g, C.length ≤ 3 := by
  cases g with
  | not w =>
      dsimp only [gateTseitinClauses]; intro C hC
      rcases List.mem_append.mp hC with h | h <;> exact termsToClauses_width_le_3 _ (by simp) C h
  | and l r | or l r =>
      dsimp only [gateTseitinClauses]; intro C hC
      rcases List.mem_append.mp hC with h12 | h3
      · rcases List.mem_append.mp h12 with h | h <;> exact termsToClauses_width_le_3 _ (by simp) C h
      · exact termsToClauses_width_le_3 _ (by simp) C h3

private theorem tseitinGatesAux_width_le_3 {m N : Nat}
    (wireTerm : InterpWire m → Bool → TseitinTerm N) (outVar : Nat → Option (Fin N))
    (idx : Nat) (gs : List (InterpGate m)) :
    ∀ C ∈ tseitinGatesAux wireTerm outVar idx gs, C.length ≤ 3 := by
  induction gs generalizing idx with
  | nil => intro C hC; cases hC
  | cons g gs ih =>
      dsimp only [tseitinGatesAux]
      cases outVar idx with
      | none => intro C hC; cases hC
      | some v =>
          intro C hC
          rcases List.mem_append.mp hC with hg | hgs
          · exact gateTseitinClauses_width_le_3 wireTerm v g C hg
          · exact ih (idx + 1) C hgs

private theorem dhSplitCNF_width_le_3 (k m g idx : Nat) :
    ∀ C ∈ (dhSplitCNF k m g idx).toCNF, C.length ≤ 3 := by
  intro C hC
  dsimp only [dhSplitCNF, SplitCNF.toCNF, circuitPairToSplitCNF] at hC
  rcases List.mem_append.mp hC with hA | hB
  · rcases List.mem_append.mp hA with hg | ho
    · exact tseitinGatesAux_width_le_3 _ _ _ _ C hg
    · exact termsToClauses_width_le_3 _ (by simp) C ho
  · rcases List.mem_append.mp hB with hg | ho
    · exact tseitinGatesAux_width_le_3 _ _ _ _ C hg
    · exact termsToClauses_width_le_3 _ (by simp) C ho

private theorem balForest_leafSizeSum_le_bSize : ∀ F : BalForest,
    forestLeafSizeSum F ≤ (forestForm F).bSize
  | [] => by simp [forestLeafSizeSum, forestForm, BForm.bSize]
  | none :: rest => balForest_leafSizeSum_le_bSize rest
  | some t :: rest => by
      have ht : t.leafSizeSum ≤ t.toForm.bSize := by
        clear rest
        induction t with
        | leaf φ => simp [BalTree.leafSizeSum, BalTree.toForm]
        | node l r ihl ihr =>
            simp only [BalTree.leafSizeSum, BalTree.toForm, BForm.bSize]
            omega
      have hr := balForest_leafSizeSum_le_bSize rest
      simp only [forestLeafSizeSum, forestForm, BForm.bSize]
      omega

private theorem cnf_length_le_cnfToBalBForm_bSize {n : Nat} (cnf : CNF n) :
    cnf.length ≤ (cnfToBalBForm cnf).bSize := by
  dsimp only [cnfToBalBForm, balAnd]
  have h1 := balForest_leafSizeSum_le_bSize (balAndForest (cnf.map clauseToBalBForm))
  have hinj := (balAndForest_invariants (cnf.map clauseToBalBForm)).2.2.2.1
  have hL : (cnf.map clauseToBalBForm).length ≤
      ((cnf.map clauseToBalBForm).map BForm.bSize).sum := by
    clear h1 hinj
    induction (cnf.map clauseToBalBForm) with
    | nil => simp
    | cons φ rest ih =>
        have h1 : 1 ≤ φ.bSize := by cases φ <;> simp [BForm.bSize]
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
  rw [← hinj] at hL
  rw [List.length_map] at hL
  exact Nat.le_trans hL h1

private theorem bSize_cnfToBalBForm_le {n : Nat} (cnf : CNF n)
    (hW : ∀ C ∈ cnf, C.length ≤ 3) :
    (cnfToBalBForm cnf).bSize ≤ 18 * cnf.length + 1 := by
  dsimp only [cnfToBalBForm]
  have h1 := bSize_balAnd_le (cnf.map clauseToBalBForm)
  have hsum : ((cnf.map clauseToBalBForm).map BForm.bSize).sum ≤ 9 * cnf.length := by
    clear h1
    induction cnf with
    | nil => simp
    | cons C rest ih =>
        have hC := bSize_clauseToBalBForm_le C (hW C (List.mem_cons_self ..))
        have hrest := ih (fun D hD => hW D (List.mem_cons_of_mem C hD))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
  omega

private def cnfProjBound {n : Nat} (cnf : CNF n) : Nat :=
  (2 * (Nat.log2 cnf.length + 1) + 1) * (35 * (cnfToBalBForm cnf).bSize + 30)

private theorem fderives_cnf_clause {n : Nat} (cnf : CNF n) (C : Clause n) (hC : C ∈ cnf) :
    FDerives (cnfToBalBForm cnf) (clauseToBalBForm C) (cnfProjBound cnf) := by
  let L := cnf.map clauseToBalBForm
  let F := balAndForest L
  have ⟨hwr, htr, hbin, _, hmem⟩ := balAndForest_invariants L
  have hleaf : clauseToBalBForm C ∈ forestLeaves F :=
    (hmem (clauseToBalBForm C)).mpr (List.mem_map.mpr ⟨C, hC, rfl⟩)
  have hproj := fproves_of_tree (tfForestProj F (clauseToBalBForm C) hleaf)
  refine hproj.mono ?_
  have hsz := tfForestProj_size 0 F (clauseToBalBForm C) hwr hleaf
  have hlen : F.length ≤ Nat.log2 cnf.length + 1 := by
    have h1 := forestLength_le_log2 F htr
    have hLlen : L.length = cnf.length := List.length_map _
    rw [hbin, hLlen] at h1
    exact h1
  dsimp only [cnfProjBound, cnfToBalBForm, balAnd]
  rw [Nat.zero_add] at hsz
  exact Nat.le_trans hsz (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hlen) 1))

private def tseitinTermToBForm {N : Nat} : TseitinTerm N → BForm
  | .const false => .bot
  | .const true => .top
  | .lit l => litToBForm l

private theorem bSize_tseitinTermToBForm {N : Nat} (t : TseitinTerm N) :
    (tseitinTermToBForm t).bSize ≤ 2 := by
  rcases t with _ | l
  · cases ‹Bool› <;> simp [tseitinTermToBForm, BForm.bSize]
  · exact bSize_litToBForm_le l

private theorem fderives_termsToClauses1 {N M S_c : Nat} {Γ : BForm}
    (hΓ : Γ.bSize ≤ M) (hM : 2 ≤ M)
    (t₁ : TseitinTerm N)
    (hC : ∀ C ∈ termsToClauses [t₁], FDerives Γ (clauseToBalBForm C) S_c) :
    FDerives Γ (tseitinTermToBForm t₁) (S_c + ruleCost M) := by
  rcases t₁ with b | l
  · cases b
    · have h1 := hC [] (by simp [termsToClauses])
      dsimp only [tseitinTermToBForm]
      simp only [clauseToBalBForm, List.map_nil, balOr.eq_def] at h1
      exact h1.mono (Nat.le_add_right _ _)
    · have ht : FProves .top (10 ^ 10 * (M + 1)) :=
        fproves_of_small_taut 0 M (fun _ => .bot) .top (by decide) (by decide)
          (fun _ hj => False.elim (Nat.not_lt_zero _ hj)) (varsLt_of_bool _ (by decide)) (fun _ => rfl)
      exact (fderives_weaken Γ ht).mono (by dsimp only [tseitinTermToBForm, BForm.bSize, ruleCost]; omega)
  · have h1 := hC [l] (by simp [termsToClauses])
    dsimp only [tseitinTermToBForm]
    simp only [clauseToBalBForm, List.map_cons, List.map_nil, balOr.eq_def] at h1
    exact h1.mono (Nat.le_add_right _ _)

private theorem balOr_nil : balOr [] = .bot := by rw [balOr.eq_def]

private theorem balOr_one (x : BForm) : balOr [x] = x := by rw [balOr.eq_def]

private theorem balOr_two (x y : BForm) : balOr [x, y] = .or x y := by
  rw [balOr.eq_def]; simp only [List.length_cons, List.length_nil]
  change (balOr [x]).or (balOr [y]) = .or x y
  rw [balOr_one, balOr_one]

private theorem clauseToBalBForm_filter_sub_disj2 {N M : Nat}
    (hM : 2 ≤ M) (a b : TseitinTerm N)
    (ha : a ≠ .const true) (hb : b ≠ .const true) :
    let C := [a, b].filterMap (fun t => match t with | .const _ => none | .lit l => some l)
    FProves (.imp (clauseToBalBForm C) (.or (tseitinTermToBForm a) (tseitinTermToBForm b)))
      (10 ^ 10 * (M + 1)) := by
  rcases a with ba | la
  · cases ba
    · rcases b with bb | lb
      · cases bb
        · simp only [clauseToBalBForm, List.filterMap, List.map_nil, balOr_nil, tseitinTermToBForm]
          exact fproves_of_small_taut 0 M (fun _ => .bot)
            (.imp .bot (.or .bot .bot)) (by decide) (by decide)
            (fun _ hj => False.elim (Nat.not_lt_zero _ hj)) (varsLt_of_bool _ (by decide)) (fun _ => rfl)
        · exact False.elim (hb rfl)
      · simp only [clauseToBalBForm, List.filterMap, List.map_cons, List.map_nil, balOr_one, tseitinTermToBForm]
        let σ : Nat → BForm := fun _ => litToBForm lb
        exact fproves_of_small_taut 1 M σ (.imp (.var 0) (.or .bot (.var 0))) (by decide) (by decide)
          (fun _ _ => Nat.le_trans (bSize_litToBForm_le lb) hM)
          (varsLt_of_bool _ (by decide)) (fun v => by simp only [BForm.bEval]; cases v 0 <;> rfl)
    · exact False.elim (ha rfl)
  · rcases b with bb | lb
    · cases bb
      · simp only [clauseToBalBForm, List.filterMap, List.map_cons, List.map_nil, balOr_one, tseitinTermToBForm]
        let σ : Nat → BForm := fun _ => litToBForm la
        exact fproves_of_small_taut 1 M σ (.imp (.var 0) (.or (.var 0) .bot)) (by decide) (by decide)
          (fun _ _ => Nat.le_trans (bSize_litToBForm_le la) hM)
          (varsLt_of_bool _ (by decide)) (fun v => by simp only [BForm.bEval]; cases v 0 <;> rfl)
      · exact False.elim (hb rfl)
    · simp only [clauseToBalBForm, List.filterMap, List.map_cons, List.map_nil, balOr_two, tseitinTermToBForm]
      let σ : Nat → BForm := fun | 0 => litToBForm la | _ => litToBForm lb
      exact fproves_of_small_taut 2 M σ (.imp (.or (.var 0) (.var 1)) (.or (.var 0) (.var 1)))
        (by decide) (by decide)
        (fun j _ => by
          match j with
          | 0 => exact Nat.le_trans (bSize_litToBForm_le la) hM
          | _ + 1 => exact Nat.le_trans (bSize_litToBForm_le lb) hM)
        (varsLt_of_bool _ (by decide)) (fun v => by simp only [BForm.bEval]; cases v 0 <;> cases v 1 <;> rfl)

private theorem ruleCost_half_ge (M : Nat) : 40 * (M + 1) ≤ 10 ^ 10 * (M + 1) :=
  Nat.mul_le_mul_right _ (by decide)

private theorem fderives_termsToClauses2 {N M S_c : Nat} {Γ : BForm}
    (hΓ : Γ.bSize ≤ M) (hM : 2 ≤ M) (t₁ t₂ : TseitinTerm N)
    (hC : ∀ C ∈ termsToClauses [t₁, t₂], FDerives Γ (clauseToBalBForm C) S_c) :
    FDerives Γ (.or (tseitinTermToBForm t₁) (tseitinTermToBForm t₂)) (S_c + ruleCost M) := by
  have hbig := ruleCost_half_ge M
  have ht1 := bSize_tseitinTermToBForm t₁; have ht2 := bSize_tseitinTermToBForm t₂
  by_cases ha : t₁ = .const true
  · subst ha
    have ht : FProves (.or .top (tseitinTermToBForm t₂)) (10 ^ 10 * (M + 1)) :=
      fproves_of_small_taut 1 M (fun _ => tseitinTermToBForm t₂) (.or .top (.var 0))
        (by decide) (by decide) (fun _ _ => Nat.le_trans ht2 hM)
        (varsLt_of_bool _ (by decide)) (fun _ => by simp only [BForm.bEval, Bool.true_or])
    refine (fderives_weaken Γ ht).mono ?_
    dsimp only [BForm.bSize, ruleCost]; rw [Nat.mul_assoc 2 (10 ^ 10) (M + 1)]; omega
  · by_cases hb : t₂ = .const true
    · subst hb
      have ht : FProves (.or (tseitinTermToBForm t₁) .top) (10 ^ 10 * (M + 1)) :=
        fproves_of_small_taut 1 M (fun _ => tseitinTermToBForm t₁) (.or (.var 0) .top)
          (by decide) (by decide) (fun _ _ => Nat.le_trans ht1 hM)
          (varsLt_of_bool _ (by decide)) (fun v => by simp only [BForm.bEval]; cases v 0 <;> rfl)
      refine (fderives_weaken Γ ht).mono ?_
      dsimp only [BForm.bSize, ruleCost]; rw [Nat.mul_assoc 2 (10 ^ 10) (M + 1)]; omega
    · have hmem : [t₁, t₂].filterMap (fun t => match t with | .const _ => none | .lit l => some l) ∈
          termsToClauses [t₁, t₂] := by
        dsimp only [termsToClauses]
        split
        · rename_i hany; obtain ⟨t, ht_mem, ht_true⟩ := List.any_eq_true.mp hany
          rcases List.mem_cons.mp ht_mem with rfl | ht_mem2
          · rcases t with ⟨_ | _⟩ | _ <;> simp_all
          · obtain rfl := List.mem_singleton.mp ht_mem2; rcases t with ⟨_ | _⟩ | _ <;> simp_all
        · exact List.mem_singleton_self _
      have hc_sz : (clauseToBalBForm ([t₁, t₂].filterMap
          (fun t => match t with | .const _ => none | .lit l => some l))).bSize ≤ 9 :=
        bSize_clauseToBalBForm_le _ (Nat.le_trans (List.length_filterMap_le _ _) (by simp))
      refine (fderives_apply1 (clauseToBalBForm_filter_sub_disj2 hM t₁ t₂ ha hb) (hC _ hmem)).mono ?_
      dsimp only [BForm.bSize, ruleCost] at hc_sz ⊢; rw [Nat.mul_assoc 2 (10 ^ 10) (M + 1)]; omega

private theorem balOr_three (x y z : BForm) : balOr [x, y, z] = .or x (.or y z) := by
  rw [balOr.eq_def]; simp only [List.length_cons, List.length_nil]
  change (balOr [x]).or (balOr [y, z]) = .or x (.or y z); rw [balOr_one, balOr_two]

private theorem bSize_clauseToBalBForm_le2 {n : Nat} (C : Clause n) (hC : C.length ≤ 2) :
    (clauseToBalBForm C).bSize ≤ 5 := by
  rcases C with _ | ⟨x, _ | ⟨y, _ | _⟩⟩
  · simp [clauseToBalBForm, balOr, BForm.bSize]
  · simp only [clauseToBalBForm, List.map_cons, List.map_nil, balOr_one]
    exact Nat.le_trans (bSize_litToBForm_le x) (by omega)
  · simp only [clauseToBalBForm, List.map_cons, List.map_nil, balOr_two]
    have := bSize_litToBForm_le x; have := bSize_litToBForm_le y; dsimp only [BForm.bSize]; omega
  · simp only [List.length_cons] at hC; omega

private theorem fproves_clause_split3 {N M : Nat} (hM : 5 ≤ M)
    (a : Clause N) (ha : a.length ≤ 1) (b : Clause N) (hb : b.length ≤ 2) :
    FProves (.imp (clauseToBalBForm (a ++ b)) (.or (clauseToBalBForm a) (clauseToBalBForm b)))
      (10 ^ 10 * (M + 1)) := by
  have hb_sz : (clauseToBalBForm b).bSize ≤ 5 := bSize_clauseToBalBForm_le2 b hb
  rcases a with _ | ⟨x, _ | _⟩
  · simp only [List.nil_append, clauseToBalBForm, List.map_nil, balOr_nil]
    exact fproves_of_small_taut 1 M (fun _ => clauseToBalBForm b) (.imp (.var 0) (.or .bot (.var 0)))
      (by decide) (by decide) (fun _ _ => Nat.le_trans hb_sz hM)
      (varsLt_of_bool _ (by decide)) (fun v => by simp only [BForm.bEval]; cases v 0 <;> rfl)
  · rcases b with _ | ⟨y, _ | ⟨z, _ | _⟩⟩
    · simp only [List.append_nil, clauseToBalBForm, List.map_cons, List.map_nil, balOr_nil, balOr_one]
      exact fproves_of_small_taut 1 M (fun _ => litToBForm x) (.imp (.var 0) (.or (.var 0) .bot))
        (by decide) (by decide) (fun _ _ => Nat.le_trans (bSize_litToBForm_le x) (by omega))
        (varsLt_of_bool _ (by decide)) (fun v => by simp only [BForm.bEval]; cases v 0 <;> rfl)
    · simp only [List.singleton_append, clauseToBalBForm, List.map_cons, List.map_nil, balOr_one, balOr_two]
      let σ : Nat → BForm := fun | 0 => litToBForm x | _ => litToBForm y
      exact fproves_of_small_taut 2 M σ (.imp (.or (.var 0) (.var 1)) (.or (.var 0) (.var 1)))
        (by decide) (by decide)
        (fun j _ => by
          match j with
          | 0 => exact Nat.le_trans (bSize_litToBForm_le x) (by omega)
          | _ + 1 => exact Nat.le_trans (bSize_litToBForm_le y) (by omega))
        (varsLt_of_bool _ (by decide)) (fun v => by simp only [BForm.bEval]; cases v 0 <;> cases v 1 <;> rfl)
    · simp only [List.singleton_append, clauseToBalBForm, List.map_cons,
        List.map_nil, balOr_one, balOr_two, balOr_three]
      let σ : Nat → BForm := fun | 0 => litToBForm x | 1 => litToBForm y | _ => litToBForm z
      exact fproves_of_small_taut 3 M σ
        (.imp (.or (.var 0) (.or (.var 1) (.var 2))) (.or (.var 0) (.or (.var 1) (.var 2))))
        (by decide) (by decide)
        (fun j _ => by
          match j with
          | 0 => exact Nat.le_trans (bSize_litToBForm_le x) (by omega)
          | 1 => exact Nat.le_trans (bSize_litToBForm_le y) (by omega)
          | _ + 2 => exact Nat.le_trans (bSize_litToBForm_le z) (by omega))
        (varsLt_of_bool _ (by decide))
        (fun v => by simp only [BForm.bEval]; cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
    · simp only [List.length_cons] at hb; omega
  · simp only [List.length_cons] at ha; omega

private theorem fderives_termsToClauses3 {N M S_c : Nat} {Γ : BForm}
    (hΓ : Γ.bSize ≤ M) (hM : 5 ≤ M) (t₁ t₂ t₃ : TseitinTerm N)
    (hC : ∀ C ∈ termsToClauses [t₁, t₂, t₃], FDerives Γ (clauseToBalBForm C) S_c) :
    FDerives Γ (.or (tseitinTermToBForm t₁) (.or (tseitinTermToBForm t₂) (tseitinTermToBForm t₃)))
      (S_c + 4 * ruleCost M) := by
  let goal := BForm.or (tseitinTermToBForm t₁) (.or (tseitinTermToBForm t₂) (tseitinTermToBForm t₃))
  have ht1 := bSize_tseitinTermToBForm t₁; have ht2 := bSize_tseitinTermToBForm t₂
  have ht3 := bSize_tseitinTermToBForm t₃
  have hgoal_sz : goal.bSize ≤ 8 := by dsimp only [goal, BForm.bSize]; omega
  by_cases htrue : ([t₁, t₂, t₃].any fun x => match x with | .const true => true | _ => false) = true
  · have ht : FProves goal (10 ^ 10 * (M + 1)) := by
      have hor : t₁ = .const true ∨ t₂ = .const true ∨ t₃ = .const true := by
        obtain ⟨t, ht_mem, _⟩ := List.any_eq_true.mp htrue
        have hteq : t = .const true := by rcases t with ⟨_ | _⟩ | _ <;> simp_all
        subst hteq; simpa [eq_comm] using ht_mem
      have h2M : 2 ≤ M := by omega
      rcases hor with rfl | rfl | rfl <;>
        first
        | exact fproves_of_small_taut 2 M (fun | 0 => tseitinTermToBForm t₂ | _ => tseitinTermToBForm t₃)
            (.or .top (.or (.var 0) (.var 1))) (by decide) (by decide)
            (fun j _ => by cases j with | zero => exact Nat.le_trans ht2 h2M | succ _ => exact Nat.le_trans ht3 h2M)
            (varsLt_of_bool _ (by decide)) (fun _ => by simp only [BForm.bEval, Bool.true_or])
        | exact fproves_of_small_taut 2 M (fun | 0 => tseitinTermToBForm t₁ | _ => tseitinTermToBForm t₃)
            (.or (.var 0) (.or .top (.var 1))) (by decide) (by decide)
            (fun j _ => by cases j with | zero => exact Nat.le_trans ht1 h2M | succ _ => exact Nat.le_trans ht3 h2M)
            (varsLt_of_bool _ (by decide)) (fun _ => by simp only [BForm.bEval, Bool.true_or, Bool.or_true])
        | exact fproves_of_small_taut 2 M (fun | 0 => tseitinTermToBForm t₁ | _ => tseitinTermToBForm t₂)
            (.or (.var 0) (.or (.var 1) .top)) (by decide) (by decide)
            (fun j _ => by cases j with | zero => exact Nat.le_trans ht1 h2M | succ _ => exact Nat.le_trans ht2 h2M)
            (varsLt_of_bool _ (by decide)) (fun _ => by simp only [BForm.bEval, Bool.or_true])
    refine (fderives_weaken Γ ht).mono ?_
    dsimp only [goal, BForm.bSize, ruleCost] at hgoal_sz ⊢; rw [Nat.mul_assoc 2 (10 ^ 10) (M + 1)]; omega
  · have hne : ∀ t ∈ [t₁, t₂, t₃], t ≠ .const true := fun t ht heq => by
      subst heq; exact htrue (List.any_eq_true.mpr ⟨.const true, ht, rfl⟩)
    have ha := hne t₁ (by simp); have hb := hne t₂ (by simp); have hc := hne t₃ (by simp)
    let f : TseitinTerm N → Option (Lit N) := fun t => match t with | .const _ => none | .lit l => some l
    have hmem : [t₁, t₂, t₃].filterMap f ∈ termsToClauses [t₁, t₂, t₃] := by
      dsimp only [termsToClauses]; split <;> [contradiction; exact List.mem_singleton_self _]
    have hfilt : [t₁, t₂, t₃].filterMap f = [t₁].filterMap f ++ [t₂, t₃].filterMap f := by
      dsimp only [List.filterMap]; cases f t₁ <;> rfl
    have hsp := fproves_clause_split3 hM ([t₁].filterMap f)
      (Nat.le_trans (List.length_filterMap_le f [t₁]) (Nat.le_refl 1))
      ([t₂, t₃].filterMap f) (Nat.le_trans (List.length_filterMap_le f [t₂, t₃]) (Nat.le_refl 2))
    rw [← hfilt] at hsp
    have hc_sz : (clauseToBalBForm ([t₁, t₂, t₃].filterMap f)).bSize ≤ 9 :=
      bSize_clauseToBalBForm_le _ (Nat.le_trans (List.length_filterMap_le f [t₁, t₂, t₃]) (Nat.le_refl 3))
    have hc1_sz : (clauseToBalBForm ([t₁].filterMap f)).bSize ≤ 5 :=
      bSize_clauseToBalBForm_le2 _ (Nat.le_trans (List.length_filterMap_le f [t₁]) (Nat.le_succ 1))
    have hc23_sz : (clauseToBalBForm ([t₂, t₃].filterMap f)).bSize ≤ 5 :=
      bSize_clauseToBalBForm_le2 _ (Nat.le_trans (List.length_filterMap_le f [t₂, t₃]) (Nat.le_refl 2))
    have hstep1 : FDerives Γ (.or (clauseToBalBForm ([t₁].filterMap f))
        (clauseToBalBForm ([t₂, t₃].filterMap f))) (S_c + ruleCost M) := by
      refine (fderives_apply1 hsp (hC _ hmem)).mono ?_
      dsimp only [BForm.bSize, ruleCost] at hc_sz hc1_sz hc23_sz ⊢
      rw [Nat.mul_assoc 2 (10 ^ 10) (M + 1)]; omega
    have h1_iff : FDerives Γ ((clauseToBalBForm ([t₁].filterMap f)).iff (tseitinTermToBForm t₁)) (ruleCost M) := by
      rcases t₁ with ⟨_ | _⟩ | l₁
      · simp only [f, List.filterMap, clauseToBalBForm, List.map_nil, balOr_nil, tseitinTermToBForm]
        exact (fderives_iff_refl Γ .bot).mono (by dsimp only [BForm.bSize, ruleCost]; omega)
      · exact False.elim (ha rfl)
      · simp only [f, List.filterMap, clauseToBalBForm, List.map_cons, List.map_nil, balOr_one, tseitinTermToBForm]
        exact (fderives_iff_refl Γ (litToBForm l₁)).mono (by
          have := bSize_litToBForm_le l₁; dsimp only [BForm.bSize, ruleCost]; omega)
    have h23_der : FDerives Γ (.imp (clauseToBalBForm ([t₂, t₃].filterMap f))
        (.or (tseitinTermToBForm t₂) (tseitinTermToBForm t₃))) (ruleCost M) := by
      refine (fderives_weaken Γ (clauseToBalBForm_filter_sub_disj2 (M := M) (by omega) t₂ t₃ hb hc)).mono ?_
      dsimp only [f, BForm.bSize, ruleCost] at hc23_sz ⊢; rw [Nat.mul_assoc 2 (10 ^ 10) (M + 1)]; omega
    let σc : Nat → BForm := fun j =>
      if j = 0 then clauseToBalBForm ([t₁].filterMap f) else if j = 1 then tseitinTermToBForm t₁
      else if j = 2 then clauseToBalBForm ([t₂, t₃].filterMap f)
      else .or (tseitinTermToBForm t₂) (tseitinTermToBForm t₃)
    let Tc : BForm := .imp (.or (.var 0) (.var 2))
      (.imp (.iff (.var 0) (.var 1)) (.imp (.imp (.var 2) (.var 3)) (.or (.var 1) (.var 3))))
    have htc : FProves (.imp (.or (clauseToBalBForm ([t₁].filterMap f)) (clauseToBalBForm ([t₂, t₃].filterMap f)))
        (.imp ((clauseToBalBForm ([t₁].filterMap f)).iff (tseitinTermToBForm t₁))
          (.imp (.imp (clauseToBalBForm ([t₂, t₃].filterMap f))
            (.or (tseitinTermToBForm t₂) (tseitinTermToBForm t₃))) goal))) (10 ^ 10 * (M + 1)) :=
      fproves_of_small_taut 4 M σc Tc (by decide) (by decide)
        (fun j _ => by
          dsimp only [σc]; split
          · exact Nat.le_trans hc1_sz hM
          · split
            · omega
            · split
              · exact Nat.le_trans hc23_sz hM
              · dsimp only [BForm.bSize]; omega)
        (varsLt_of_bool Tc (by decide))
        (fun v => by
          simp only [Tc, BForm.iff, BForm.bEval]; cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl)
    refine (fderives_apply3 htc hstep1 h1_iff h23_der).mono ?_
    dsimp only [goal, BForm.iff, BForm.bSize, ruleCost] at hc1_sz hc23_sz hgoal_sz ⊢
    rw [Nat.mul_assoc 2 (10 ^ 10) (M + 1)]; omega

private def wireBFormA {nA nB nZ mA mB : Nat} (w : InterpWire (nA + nZ)) : BForm :=
  tseitinTermToBForm (wireToTermA (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) w false)

private def wireBFormB {nA nB nZ mA mB : Nat} (w : InterpWire (nB + nZ)) : BForm :=
  tseitinTermToBForm (wireToTermB (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) w false)

private theorem bSize_wireBFormA {nA nB nZ mA mB : Nat} (w : InterpWire (nA + nZ)) :
    (wireBFormA (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) w).bSize ≤ 2 :=
  bSize_tseitinTermToBForm _

private theorem bSize_wireBFormB {nA nB nZ mA mB : Nat} (w : InterpWire (nB + nZ)) :
    (wireBFormB (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) w).bSize ≤ 2 :=
  bSize_tseitinTermToBForm _

private theorem fproves_lit_neg_iff {n M : Nat} (hM : 2 ≤ M) (x : Fin n) (s : Bool) :
    FProves ((litToBForm ⟨x, !s⟩).iff (.neg (litToBForm ⟨x, s⟩))) (10 ^ 10 * (M + 1)) := by
  cases s
  · exact fproves_of_small_taut 1 M (fun _ => .var x.1)
      ((BForm.var 0).iff (.neg (.neg (.var 0)))) (by decide) (by decide)
      (fun _ _ => Nat.le_trans (by simp [BForm.bSize]) hM) (varsLt_of_bool _ (by decide))
      (fun v => by simp only [BForm.iff, BForm.bEval]; cases v 0 <;> rfl)
  · exact fproves_of_small_taut 1 M (fun _ => .var x.1)
      ((BForm.neg (.var 0)).iff (.neg (.var 0))) (by decide) (by decide)
      (fun _ _ => Nat.le_trans (by simp [BForm.bSize]) hM) (varsLt_of_bool _ (by decide))
      (fun v => by simp only [BForm.iff, BForm.bEval]; cases v 0 <;> rfl)

private theorem fproves_wireToTermA_neg {nA nB nZ mA mB M : Nat} (hM : 2 ≤ M)
    (w : InterpWire (nA + nZ)) (hw : w.valid mA = true) :
    FProves ((tseitinTermToBForm (wireToTermA (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) w true)).iff
      (.neg (wireBFormA (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) w)))
      (10 ^ 10 * (M + 1)) := by
  rcases w with ⟨_ | _⟩ | ⟨v, s⟩ | idx
  · exact fproves_of_small_taut 0 M (fun _ => .bot) (.iff .top (.neg .bot)) (by decide) (by decide)
      (fun _ hj => False.elim (Nat.not_lt_zero _ hj)) (varsLt_of_bool _ (by decide)) (fun _ => rfl)
  · exact fproves_of_small_taut 0 M (fun _ => .bot) (.iff .bot (.neg .top)) (by decide) (by decide)
      (fun _ hj => False.elim (Nat.not_lt_zero _ hj)) (varsLt_of_bool _ (by decide)) (fun _ => rfl)
  · dsimp only [wireBFormA, wireToTermA, tseitinTermToBForm]
    by_cases hv : v.val < nA <;> simp only [hv, ↓reduceDIte] <;> exact fproves_lit_neg_iff hM _ s
  · have hlt : idx < mA := of_decide_eq_true hw
    dsimp only [wireBFormA, wireToTermA, tseitinTermToBForm]
    simp only [hlt, ↓reduceDIte, Bool.not_true, Bool.not_false]
    exact fproves_lit_neg_iff hM _ true

private theorem fproves_wireToTermB_neg {nA nB nZ mA mB M : Nat} (hM : 2 ≤ M)
    (w : InterpWire (nB + nZ)) (hw : w.valid mB = true) :
    FProves ((tseitinTermToBForm (wireToTermB (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) w true)).iff
      (.neg (wireBFormB (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) w)))
      (10 ^ 10 * (M + 1)) := by
  rcases w with ⟨_ | _⟩ | ⟨v, s⟩ | idx
  · exact fproves_of_small_taut 0 M (fun _ => .bot) (.iff .top (.neg .bot)) (by decide) (by decide)
      (fun _ hj => False.elim (Nat.not_lt_zero _ hj)) (varsLt_of_bool _ (by decide)) (fun _ => rfl)
  · exact fproves_of_small_taut 0 M (fun _ => .bot) (.iff .bot (.neg .top)) (by decide) (by decide)
      (fun _ hj => False.elim (Nat.not_lt_zero _ hj)) (varsLt_of_bool _ (by decide)) (fun _ => rfl)
  · dsimp only [wireBFormB, wireToTermB, tseitinTermToBForm]
    by_cases hv : v.val < nB <;> simp only [hv, ↓reduceDIte] <;> exact fproves_lit_neg_iff hM _ s
  · have hlt : idx < mB := of_decide_eq_true hw
    dsimp only [wireBFormB, wireToTermB, tseitinTermToBForm]
    simp only [hlt, ↓reduceDIte, Bool.not_true, Bool.not_false]
    exact fproves_lit_neg_iff hM _ true

private def gateRHSBForm {m N : Nat} (wireTerm : InterpWire m → Bool → TseitinTerm N) :
    InterpGate m → BForm
  | .not w => .neg (tseitinTermToBForm (wireTerm w false))
  | .and l r => .and (tseitinTermToBForm (wireTerm l false)) (tseitinTermToBForm (wireTerm r false))
  | .or l r => .or (tseitinTermToBForm (wireTerm l false)) (tseitinTermToBForm (wireTerm r false))

private theorem fderives_weaken_iff_neg {m N cap M : Nat} {Γ : BForm}
    (hΓ : Γ.bSize ≤ M)
    (wireTerm : InterpWire m → Bool → TseitinTerm N)
    (hw_neg : ∀ w : InterpWire m, w.valid cap = true →
      FProves ((tseitinTermToBForm (wireTerm w true)).iff
        (.neg (tseitinTermToBForm (wireTerm w false)))) (10 ^ 10 * (M + 1)))
    (w : InterpWire m) (hw : w.valid cap = true) :
    FDerives Γ ((tseitinTermToBForm (wireTerm w true)).iff
      (.neg (tseitinTermToBForm (wireTerm w false)))) (ruleCost M) := by
  have h1 := bSize_tseitinTermToBForm (wireTerm w true)
  have h2 := bSize_tseitinTermToBForm (wireTerm w false)
  have hbig : 1000 * (M + 1) ≤ 10 ^ 10 * (M + 1) := Nat.mul_le_mul_right _ (by decide)
  refine (fderives_weaken Γ (hw_neg w hw)).mono ?_
  dsimp only [BForm.iff, BForm.bSize, ruleCost]
  rw [Nat.mul_assoc 2 (10 ^ 10) (M + 1)]
  omega

private theorem fderives_gateTseitinClauses {m N cap M S_c : Nat} {Γ : BForm}
    (hΓ : Γ.bSize ≤ M) (hM : 8 ≤ M)
    (wireTerm : InterpWire m → Bool → TseitinTerm N)
    (hw_neg : ∀ w : InterpWire m, w.valid cap = true →
      FProves ((tseitinTermToBForm (wireTerm w true)).iff
        (.neg (tseitinTermToBForm (wireTerm w false)))) (10 ^ 10 * (M + 1)))
    (outVar : Fin N) (g : InterpGate m) (hg : g.valid cap = true)
    (hC : ∀ C ∈ gateTseitinClauses wireTerm outVar g, FDerives Γ (clauseToBalBForm C) S_c) :
    FDerives Γ ((BForm.var outVar.1).iff (gateRHSBForm wireTerm g))
      (S_c + S_c + S_c + 16 * ruleCost M) := by
  let P : BForm := .var outVar.1
  have hPsz : P.bSize ≤ M := by dsimp only [P, BForm.bSize]; omega
  have hbig : 1000 * (M + 1) ≤ 10 ^ 10 * (M + 1) := Nat.mul_le_mul_right _ (by decide)
  cases g with
  | not w =>
      dsimp only [gateTseitinClauses] at hC
      let W := tseitinTermToBForm (wireTerm w false); let Wn := tseitinTermToBForm (wireTerm w true)
      have hWsz := bSize_tseitinTermToBForm (wireTerm w false)
      have hWnsz := bSize_tseitinTermToBForm (wireTerm w true)
      have h1 := fderives_termsToClauses2 hΓ (by omega) (.lit ⟨outVar, false⟩) (wireTerm w true)
        (fun C hc => hC C (List.mem_append.mpr (Or.inl hc)))
      have h2 := fderives_termsToClauses2 hΓ (by omega) (.lit ⟨outVar, true⟩) (wireTerm w false)
        (fun C hc => hC C (List.mem_append.mpr (Or.inr hc)))
      have hneg := fderives_weaken_iff_neg hΓ wireTerm hw_neg w hg
      let σ₁ : Nat → BForm := fun | 0 => P | 1 => W | _ => Wn
      let T₁ : BForm := .imp (.or (.neg (.var 0)) (.var 2))
        (.imp (.iff (.var 2) (.neg (.var 1))) (.or (.neg (.var 0)) (.neg (.var 1))))
      have ht₁ : FProves (.imp (.or (.neg P) Wn) (.imp (Wn.iff (.neg W)) (.or (.neg P) (.neg W))))
          (10 ^ 10 * (M + 1)) :=
        fproves_of_small_taut 3 M σ₁ T₁ (by decide) (by decide)
          (fun j _ => by
            dsimp only [σ₁]; match j with
            | 0 => exact hPsz | 1 => exact Nat.le_trans hWsz (by omega) | _ + 2 => exact Nat.le_trans hWnsz (by omega))
          (varsLt_of_bool T₁ (by decide))
          (fun v => by dsimp only [T₁, BForm.iff, BForm.bEval]; cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
      have h1' : FDerives Γ (.or (.neg P) (.neg W)) (S_c + 3 * ruleCost M) := by
        refine (fderives_apply2 ht₁ h1 hneg).mono ?_
        dsimp only [W, Wn, P, BForm.iff, BForm.bSize, tseitinTermToBForm, litToBForm, ruleCost] at hWsz hWnsz ⊢
        rw [Nat.mul_assoc 2 (10 ^ 10) (M + 1)]; omega
      let σ₂ : Nat → BForm := fun | 0 => P | _ => W
      let T₂ : BForm := .imp (.or (.neg (.var 0)) (.neg (.var 1)))
        (.imp (.or (.var 0) (.var 1)) ((BForm.var 0).iff (.neg (.var 1))))
      have ht₂ : FProves (.imp (.or (.neg P) (.neg W)) (.imp (.or P W) (P.iff (.neg W))))
          (10 ^ 10 * (M + 1)) :=
        fproves_of_small_taut 2 M σ₂ T₂ (by decide) (by decide)
          (fun j _ => by match j with | 0 => exact hPsz | _ + 1 => exact Nat.le_trans hWsz (by omega))
          (varsLt_of_bool T₂ (by decide))
          (fun v => by dsimp only [T₂, BForm.iff, BForm.bEval]; cases v 0 <;> cases v 1 <;> rfl)
      refine (fderives_apply2 ht₂ h1' h2).mono ?_
      dsimp only [gateRHSBForm, W, P, tseitinTermToBForm, litToBForm, BForm.iff, BForm.bSize, ruleCost] at hWsz ⊢
      rw [Nat.mul_assoc 2 (10 ^ 10) (M + 1)]; omega
  | and l r =>
      dsimp only [gateTseitinClauses] at hC; have hvw := Bool.and_eq_true_iff.mp hg
      let L := tseitinTermToBForm (wireTerm l false); let R := tseitinTermToBForm (wireTerm r false)
      let Ln := tseitinTermToBForm (wireTerm l true); let Rn := tseitinTermToBForm (wireTerm r true)
      have hLsz := bSize_tseitinTermToBForm (wireTerm l false); have hRsz := bSize_tseitinTermToBForm (wireTerm r false)
      have hLnsz := bSize_tseitinTermToBForm (wireTerm l true); have hRnsz := bSize_tseitinTermToBForm (wireTerm r true)
      have h1 := fderives_termsToClauses2 hΓ (by omega) (.lit ⟨outVar, false⟩) (wireTerm l false)
        (fun C hc => hC C (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hc)))))
      have h2 := fderives_termsToClauses2 hΓ (by omega) (.lit ⟨outVar, false⟩) (wireTerm r false)
        (fun C hc => hC C (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hc)))))
      have h3 := fderives_termsToClauses3 hΓ (by omega) (.lit ⟨outVar, true⟩) (wireTerm l true) (wireTerm r true)
        (fun C hc => hC C (List.mem_append.mpr (Or.inr hc)))
      have hnegL := fderives_weaken_iff_neg hΓ wireTerm hw_neg l hvw.1
      have hnegR := fderives_weaken_iff_neg hΓ wireTerm hw_neg r hvw.2
      have hP_ref : FDerives Γ (P.iff P) (ruleCost M) := (fderives_iff_refl Γ P).mono (by
        dsimp only [P, BForm.bSize, ruleCost]; rw [Nat.mul_assoc 2 (10 ^ 10) (M + 1)]; omega)
      have hdisj : FDerives Γ ((BForm.or P (.or Ln Rn)).iff (.or P (.or (.neg L) (.neg R)))) (5 * ruleCost M) := by
        have hor := fderives_cong_or hΓ (by omega) (by dsimp only [BForm.bSize]; omega)
          (by omega) (by dsimp only [BForm.bSize]; omega) hnegL hnegR
        exact (fderives_cong_or hΓ hPsz hPsz (by dsimp only [BForm.bSize]; omega)
          (by dsimp only [BForm.bSize]; omega) hP_ref hor).mono (by generalize ruleCost M = rc; omega)
      have h3' : FDerives Γ (.or P (.or (.neg L) (.neg R))) (S_c + 10 * ruleCost M) := by
        refine (fderives_iff_mp hdisj h3).mono ?_
        dsimp only [L, R, Ln, Rn, P, BForm.bSize, tseitinTermToBForm, litToBForm, ruleCost] at hLsz hRsz hLnsz hRnsz ⊢
        rw [Nat.mul_assoc 2 (10 ^ 10) (M + 1)]; omega
      let σ : Nat → BForm := fun | 0 => P | 1 => L | _ => R
      let T : BForm := .imp (.or (.neg (.var 0)) (.var 1)) (.imp (.or (.neg (.var 0)) (.var 2))
        (.imp (.or (.var 0) (.or (.neg (.var 1)) (.neg (.var 2)))) ((BForm.var 0).iff (.and (.var 1) (.var 2)))))
      have ht : FProves (.imp (.or (.neg P) L) (.imp (.or (.neg P) R)
          (.imp (.or P (.or (.neg L) (.neg R))) (P.iff (.and L R))))) (10 ^ 10 * (M + 1)) :=
        fproves_of_small_taut 3 M σ T (by decide) (by decide)
          (fun j _ => by
            dsimp only [σ]; match j with
            | 0 => exact hPsz
            | 1 => exact Nat.le_trans hLsz (by omega)
            | _ + 2 => exact Nat.le_trans hRsz (by omega))
          (varsLt_of_bool T (by decide))
          (fun v => by dsimp only [T, BForm.iff, BForm.bEval]; cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
      refine (fderives_apply3 ht h1 h2 h3').mono ?_
      dsimp only [gateRHSBForm, L, R, P, tseitinTermToBForm, litToBForm, BForm.iff, BForm.bSize, ruleCost]
        at hLsz hRsz ⊢
      rw [Nat.mul_assoc 2 (10 ^ 10) (M + 1)]; omega
  | or l r =>
      dsimp only [gateTseitinClauses] at hC; have hvw := Bool.and_eq_true_iff.mp hg
      let L := tseitinTermToBForm (wireTerm l false); let R := tseitinTermToBForm (wireTerm r false)
      let Ln := tseitinTermToBForm (wireTerm l true); let Rn := tseitinTermToBForm (wireTerm r true)
      have hLsz := bSize_tseitinTermToBForm (wireTerm l false); have hRsz := bSize_tseitinTermToBForm (wireTerm r false)
      have hLnsz := bSize_tseitinTermToBForm (wireTerm l true); have hRnsz := bSize_tseitinTermToBForm (wireTerm r true)
      have h1_raw := fderives_termsToClauses2 hΓ (by omega) (.lit ⟨outVar, true⟩) (wireTerm l true)
        (fun C hc => hC C (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hc)))))
      have h2_raw := fderives_termsToClauses2 hΓ (by omega) (.lit ⟨outVar, true⟩) (wireTerm r true)
        (fun C hc => hC C (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hc)))))
      have h3 := fderives_termsToClauses3 hΓ (by omega) (.lit ⟨outVar, false⟩) (wireTerm l false) (wireTerm r false)
        (fun C hc => hC C (List.mem_append.mpr (Or.inr hc)))
      have hnegL := fderives_weaken_iff_neg hΓ wireTerm hw_neg l hvw.1
      have hnegR := fderives_weaken_iff_neg hΓ wireTerm hw_neg r hvw.2
      have hP_ref : FDerives Γ (P.iff P) (ruleCost M) := (fderives_iff_refl Γ P).mono (by
        dsimp only [P, BForm.bSize, ruleCost]; rw [Nat.mul_assoc 2 (10 ^ 10) (M + 1)]; omega)
      have h1 : FDerives Γ (.or P (.neg L)) (S_c + 5 * ruleCost M) := by
        refine (fderives_iff_mp (fderives_cong_or hΓ hPsz hPsz (by omega)
          (by dsimp only [BForm.bSize]; omega) hP_ref hnegL) h1_raw).mono ?_
        dsimp only [L, Ln, P, BForm.bSize, tseitinTermToBForm, litToBForm, ruleCost] at hLsz hLnsz ⊢
        rw [Nat.mul_assoc 2 (10 ^ 10) (M + 1)]; omega
      have h2 : FDerives Γ (.or P (.neg R)) (S_c + 5 * ruleCost M) := by
        refine (fderives_iff_mp (fderives_cong_or hΓ hPsz hPsz (by omega)
          (by dsimp only [BForm.bSize]; omega) hP_ref hnegR) h2_raw).mono ?_
        dsimp only [R, Rn, P, BForm.bSize, tseitinTermToBForm, litToBForm, ruleCost] at hRsz hRnsz ⊢
        rw [Nat.mul_assoc 2 (10 ^ 10) (M + 1)]; omega
      let σ : Nat → BForm := fun | 0 => P | 1 => L | _ => R
      let T : BForm := .imp (.or (.var 0) (.neg (.var 1))) (.imp (.or (.var 0) (.neg (.var 2)))
        (.imp (.or (.neg (.var 0)) (.or (.var 1) (.var 2))) ((BForm.var 0).iff (.or (.var 1) (.var 2)))))
      have ht : FProves (.imp (.or P (.neg L)) (.imp (.or P (.neg R))
          (.imp (.or (.neg P) (.or L R)) (P.iff (.or L R))))) (10 ^ 10 * (M + 1)) :=
        fproves_of_small_taut 3 M σ T (by decide) (by decide)
          (fun j _ => by
            dsimp only [σ]; match j with
            | 0 => exact hPsz
            | 1 => exact Nat.le_trans hLsz (by omega)
            | _ + 2 => exact Nat.le_trans hRsz (by omega))
          (varsLt_of_bool T (by decide))
          (fun v => by dsimp only [T, BForm.iff, BForm.bEval]; cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
      refine (fderives_apply3 ht h1 h2 h3).mono ?_
      dsimp only [gateRHSBForm, L, R, P, tseitinTermToBForm, litToBForm, BForm.iff, BForm.bSize, ruleCost]
        at hLsz hRsz ⊢
      rw [Nat.mul_assoc 2 (10 ^ 10) (M + 1)]; omega

private theorem mem_tseitinGatesAux_of_lt {m N : Nat}
    (wireTerm : InterpWire m → Bool → TseitinTerm N)
    (outVar : Nat → Option (Fin N)) (gs : List (InterpGate m))
    (hout : ∀ idx, idx < gs.length → ∃ v, outVar idx = some v) :
    ∀ (start : Nat) (sub : List (InterpGate m)),
      (∀ i < sub.length, start + i < gs.length ∧ sub[i]? = gs[start + i]?) →
      ∀ (i : Nat) (hi : start + i < gs.length) (v : Fin N),
        i < sub.length →
        outVar (start + i) = some v →
        ∀ C ∈ gateTseitinClauses wireTerm v gs[start + i],
          C ∈ tseitinGatesAux wireTerm outVar start sub := by
  intro start sub hsub
  induction sub generalizing start with
  | nil => intro _ _ _ hi; cases hi
  | cons g rest ih =>
      intro i hi v hi_len hv C hC
      have h0 := hsub 0 (by simp)
      have hg_eq : g = gs[start] := by
        have h0' := h0.2
        simp only [Nat.add_zero, List.getElem?_cons_zero] at h0'
        rw [List.getElem?_eq_getElem (by omega : start < gs.length)] at h0'
        exact Option.some.inj h0'
      cases i with
      | zero =>
          dsimp only [tseitinGatesAux]
          simp only [Nat.add_zero] at hv hC
          rw [hv]; exact List.mem_append.mpr (Or.inl (by rw [hg_eq]; exact hC))
      | succ i' =>
          obtain ⟨v0, hv0⟩ := hout start h0.1
          dsimp only [tseitinGatesAux]
          rw [hv0]
          refine List.mem_append.mpr (Or.inr ?_)
          have hsub' : ∀ j < rest.length, (start + 1) + j < gs.length ∧ rest[j]? = gs[(start + 1) + j]? := by
            intro j hj
            have h := hsub (j + 1) (by simp only [List.length_cons]; omega)
            rw [show start + (j + 1) = (start + 1) + j by omega] at h
            exact h
          have hgs_eq : gs[(start + 1) + i'] = gs[start + (i' + 1)] := by
            have hopt : gs[(start + 1) + i']? = gs[start + (i' + 1)]? := by
              rw [show (start + 1) + i' = start + (i' + 1) by omega]
            rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi] at hopt
            exact Option.some.inj hopt
          have hC' : C ∈ gateTseitinClauses wireTerm v gs[(start + 1) + i'] := by
            rw [hgs_eq]; exact hC
          exact ih (start + 1) hsub' i' (by omega) v (by simp only [List.length_cons] at hi_len; omega)
            (by rw [show (start + 1) + i' = start + (i' + 1) by omega]; exact hv) C hC'

private theorem mem_tseitinGatesAux_zero {m N : Nat}
    (wireTerm : InterpWire m → Bool → TseitinTerm N)
    (outVar : Nat → Option (Fin N)) (gs : List (InterpGate m))
    (hout : ∀ idx, idx < gs.length → ∃ v, outVar idx = some v)
    (i : Nat) (hi : i < gs.length) (v : Fin N) (hv : outVar i = some v)
    {C : _} (hC : C ∈ gateTseitinClauses wireTerm v gs[i]) :
    C ∈ tseitinGatesAux wireTerm outVar 0 gs := by
  simpa only [Nat.zero_add] using mem_tseitinGatesAux_of_lt wireTerm outVar gs hout 0 gs
    (fun j hj => ⟨by simpa using hj, by simp⟩) i (by simpa using hi) v hi
    (by simpa using hv) C (by simpa only [Nat.zero_add] using hC)

private theorem compileBFormStep_prefix {n : Nat} (varsOk : Nat → Option (Fin n)) :
    ∀ (φ : BForm) (gs : List (InterpGate n)),
      ∃ tail, (compileBFormStep varsOk gs φ).1 = gs ++ tail
  | .var j, gs => by
      dsimp only [compileBFormStep]
      cases varsOk j <;> exact ⟨[], (List.append_nil gs).symm⟩
  | .bot, gs | .top, gs => ⟨[], (List.append_nil gs).symm⟩
  | .neg φ, gs => by
      obtain ⟨t, ht⟩ := compileBFormStep_prefix varsOk φ gs
      exact ⟨t ++ [InterpGate.not (compileBFormStep varsOk gs φ).2], by
        dsimp only [compileBFormStep]; rw [ht, List.append_assoc]⟩
  | .and φ ψ, gs => by
      let res₁ := compileBFormStep varsOk gs φ
      let res₂ := compileBFormStep varsOk res₁.1 ψ
      obtain ⟨t₁, ht₁⟩ := compileBFormStep_prefix varsOk φ gs
      obtain ⟨t₂, ht₂⟩ := compileBFormStep_prefix varsOk ψ res₁.1
      refine ⟨t₁ ++ t₂ ++ [InterpGate.and res₁.2 res₂.2], ?_⟩
      dsimp only [compileBFormStep]
      change res₂.1 ++ [InterpGate.and res₁.2 res₂.2] =
        gs ++ (t₁ ++ t₂ ++ [InterpGate.and res₁.2 res₂.2])
      have hpre : res₂.1 = gs ++ t₁ ++ t₂ := ht₂.trans (congrArg (· ++ t₂) ht₁)
      rw [hpre]; simp only [List.append_assoc]
  | .or φ ψ, gs => by
      let res₁ := compileBFormStep varsOk gs φ
      let res₂ := compileBFormStep varsOk res₁.1 ψ
      obtain ⟨t₁, ht₁⟩ := compileBFormStep_prefix varsOk φ gs
      obtain ⟨t₂, ht₂⟩ := compileBFormStep_prefix varsOk ψ res₁.1
      refine ⟨t₁ ++ t₂ ++ [InterpGate.or res₁.2 res₂.2], ?_⟩
      dsimp only [compileBFormStep]
      change res₂.1 ++ [InterpGate.or res₁.2 res₂.2] =
        gs ++ (t₁ ++ t₂ ++ [InterpGate.or res₁.2 res₂.2])
      have hpre : res₂.1 = gs ++ t₁ ++ t₂ := ht₂.trans (congrArg (· ++ t₂) ht₁)
      rw [hpre]; simp only [List.append_assoc]
  | .imp φ ψ, gs => by
      let res₁ := compileBFormStep varsOk gs φ
      let res₂ := compileBFormStep varsOk res₁.1 ψ
      obtain ⟨t₁, ht₁⟩ := compileBFormStep_prefix varsOk φ gs
      obtain ⟨t₂, ht₂⟩ := compileBFormStep_prefix varsOk ψ res₁.1
      refine ⟨t₁ ++ t₂ ++ [InterpGate.not res₁.2, InterpGate.or (.gate res₂.1.length) res₂.2], ?_⟩
      dsimp only [compileBFormStep]
      change (res₂.1 ++ [InterpGate.not res₁.2]) ++ [InterpGate.or (.gate res₂.1.length) res₂.2] =
        gs ++ (t₁ ++ t₂ ++ [InterpGate.not res₁.2, InterpGate.or (.gate res₂.1.length) res₂.2])
      have hpre : res₂.1 = gs ++ t₁ ++ t₂ := ht₂.trans (congrArg (· ++ t₂) ht₁)
      rw [List.append_assoc, hpre]; simp only [List.append_assoc, List.singleton_append]

private theorem fderives_gate_at {n N S_g : Nat} {Γ : BForm}
    (wireTerm : InterpWire n → Bool → TseitinTerm N) (C_gates : List (InterpGate n))
    (hgate_step : ∀ (idx : Nat) (hi : idx < C_gates.length),
      FDerives Γ ((tseitinTermToBForm (wireTerm (.gate idx) false)).iff
        (gateRHSBForm wireTerm C_gates[idx])) S_g)
    (gs_pre : List (InterpGate n)) (gt : InterpGate n) (tail : List (InterpGate n))
    (hCeq : C_gates = gs_pre ++ [gt] ++ tail) :
    FDerives Γ ((tseitinTermToBForm (wireTerm (.gate gs_pre.length) false)).iff
      (gateRHSBForm wireTerm gt)) S_g := by
  have hidx : gs_pre.length < C_gates.length := by
    rw [hCeq]; simp only [List.length_append, List.length_singleton]; omega
  have hget : C_gates[gs_pre.length] = gt := by
    have hopt : C_gates[gs_pre.length]? = some gt := by
      rw [hCeq, List.append_assoc, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.singleton_append, List.getElem?_cons_zero]
    rw [List.getElem?_eq_getElem hidx] at hopt
    exact Option.some.inj hopt
  have hg := hgate_step gs_pre.length hidx
  rwa [hget] at hg

private theorem fderives_compileBFormStep_bin {M S_g s₁ s₂ : Nat} {Γ : BForm}
    (hΓ : Γ.bSize ≤ M) (hM : 8 ≤ M) (isAnd : Bool)
    (gOut w₁ w₂ f₁ f₂ : BForm)
    (hgOut : gOut.bSize ≤ 2) (hw₁ : w₁.bSize ≤ 2) (hw₂ : w₂.bSize ≤ 2)
    (hf₁₂ : f₁.bSize + f₂.bSize + 1 ≤ M)
    (hg : FDerives Γ (gOut.iff (if isAnd then .and w₁ w₂ else .or w₁ w₂)) S_g)
    (ih₁ : FDerives Γ (w₁.iff f₁) s₁) (ih₂ : FDerives Γ (w₂.iff f₂) s₂) :
    FDerives Γ (gOut.iff (if isAnd then .and f₁ f₂ else .or f₁ f₂))
      (S_g + (s₁ + s₂ + ruleCost M) + ruleCost M) := by
  have hf₁ : f₁.bSize ≤ M := by omega
  have hf₂ : f₂.bSize ≤ M := by omega
  cases isAnd
  · simp only [Bool.false_eq_true, ↓reduceIte] at hg ⊢
    exact fderives_iff_trans hΓ (Nat.le_trans hgOut (by omega)) (by dsimp only [BForm.bSize]; omega)
      (by dsimp only [BForm.bSize]; omega) hg
      (fderives_cong_or hΓ (Nat.le_trans hw₁ (by omega)) hf₁ (Nat.le_trans hw₂ (by omega)) hf₂ ih₁ ih₂)
  · simp only [↓reduceIte] at hg ⊢
    exact fderives_iff_trans hΓ (Nat.le_trans hgOut (by omega)) (by dsimp only [BForm.bSize]; omega)
      (by dsimp only [BForm.bSize]; omega) hg
      (fderives_cong_and hΓ (Nat.le_trans hw₁ (by omega)) hf₁ (Nat.le_trans hw₂ (by omega)) hf₂ ih₁ ih₂)

private theorem step_bin_arith (a b S_g rc : Nat) :
    S_g + (8 * a * (S_g + rc) + 8 * b * (S_g + rc) + rc) + rc ≤ 8 * (a + b + 1) * (S_g + rc) := by
  rw [Nat.mul_add 8 (a + b) 1, Nat.mul_one, Nat.mul_add 8 a b,
    Nat.add_mul (8 * a + 8 * b) 8 (S_g + rc), Nat.add_mul (8 * a) (8 * b) (S_g + rc),
    Nat.mul_add 8 S_g rc]
  omega

private theorem fderives_compileBFormStep {n N M S_g bound : Nat} {Γ : BForm}
    (hΓ : Γ.bSize ≤ M) (hM : 8 ≤ M)
    (varsOk : Nat → Option (Fin n)) (varMap : Nat → Nat)
    (wireTerm : InterpWire n → Bool → TseitinTerm N)
    (hbot : wireTerm (.const false) false = .const false)
    (htop : wireTerm (.const true) false = .const true)
    (hvar_match : ∀ j v, varsOk j = some v →
      tseitinTermToBForm (wireTerm (.lit v true) false) = .var (varMap j))
    (hvar_lt : ∀ j, j < bound → ∃ v, varsOk j = some v)
    (C_gates : List (InterpGate n))
    (hgate_step : ∀ (idx : Nat) (hi : idx < C_gates.length),
      FDerives Γ ((tseitinTermToBForm (wireTerm (.gate idx) false)).iff
        (gateRHSBForm wireTerm C_gates[idx])) S_g) :
    ∀ (φ : BForm) (gs : List (InterpGate n)),
      varsLt bound φ →
      φ.bSize + 1 ≤ M →
      (∃ tail, C_gates = (compileBFormStep varsOk gs φ).1 ++ tail) →
      FDerives Γ ((tseitinTermToBForm (wireTerm (compileBFormStep varsOk gs φ).2 false)).iff
        (substVar varMap φ))
        (8 * φ.bSize * (S_g + ruleCost M))
  | .var j, _, hlt, _, _ => by
      obtain ⟨v, hv⟩ := hvar_lt j hlt
      dsimp only [compileBFormStep, substVar]; rw [hv, hvar_match j v hv]
      exact (fderives_iff_refl Γ (.var (varMap j))).mono (by dsimp only [BForm.bSize, ruleCost]; omega)
  | .bot, _, _, _, _ => by
      dsimp only [compileBFormStep, substVar]; rw [hbot]; dsimp only [tseitinTermToBForm]
      exact (fderives_iff_refl Γ .bot).mono (by dsimp only [BForm.bSize, ruleCost]; omega)
  | .top, _, _, _, _ => by
      dsimp only [compileBFormStep, substVar]; rw [htop]; dsimp only [tseitinTermToBForm]
      exact (fderives_iff_refl Γ .top).mono (by dsimp only [BForm.bSize, ruleCost]; omega)
  | .neg φ, gs, hlt, hsz, ⟨tail, hCeq⟩ => by
      dsimp only [BForm.bSize] at hsz; let res₁ := compileBFormStep varsOk gs φ
      have heq : C_gates = res₁.1 ++ [InterpGate.not res₁.2] ++ tail := by
        dsimp only [compileBFormStep] at hCeq; simpa [res₁, List.append_assoc] using hCeq
      have ih := fderives_compileBFormStep hΓ hM varsOk varMap wireTerm hbot htop hvar_match hvar_lt
        C_gates hgate_step φ gs hlt (by omega)
        ⟨[InterpGate.not res₁.2] ++ tail, by simpa [List.append_assoc] using heq⟩
      have hg := fderives_gate_at wireTerm C_gates hgate_step res₁.1 (.not res₁.2) tail heq
      dsimp only [gateRHSBForm] at hg
      have hcong := fderives_cong_neg hΓ (Nat.le_trans (bSize_tseitinTermToBForm _) (by omega))
        (by rw [substVar_bSize]; omega) ih
      have htrans := fderives_iff_trans hΓ (Nat.le_trans (bSize_tseitinTermToBForm _) (by omega))
        (by have := bSize_tseitinTermToBForm (wireTerm res₁.2 false); dsimp only [BForm.bSize]; omega)
        (by dsimp only [BForm.bSize]; rw [substVar_bSize]; omega) hg hcong
      dsimp only [compileBFormStep, substVar]; refine htrans.mono ?_
      change S_g + (8 * φ.bSize * (S_g + ruleCost M) + ruleCost M) + ruleCost M ≤
        8 * (φ.bSize + 1) * (S_g + ruleCost M)
      rw [Nat.mul_add 8 φ.bSize 1, Nat.mul_one, Nat.add_mul (8 * φ.bSize) 8, Nat.mul_add 8]; omega
  | .and φ ψ, gs, ⟨hlt1, hlt2⟩, hsz, ⟨tail, hCeq⟩ => by
      dsimp only [BForm.bSize] at hsz
      let res₁ := compileBFormStep varsOk gs φ; let res₂ := compileBFormStep varsOk res₁.1 ψ
      have heq : C_gates = res₂.1 ++ [InterpGate.and res₁.2 res₂.2] ++ tail := by
        dsimp only [compileBFormStep] at hCeq; simpa [res₁, res₂, List.append_assoc] using hCeq
      have ih₁ := fderives_compileBFormStep hΓ hM varsOk varMap wireTerm hbot htop hvar_match hvar_lt
        C_gates hgate_step φ gs hlt1 (by omega) (by
          obtain ⟨t2, ht2⟩ := compileBFormStep_prefix varsOk ψ res₁.1
          exact ⟨t2 ++ [.and res₁.2 res₂.2] ++ tail, by simpa [res₁, res₂, ht2, List.append_assoc] using heq⟩)
      have ih₂ := fderives_compileBFormStep hΓ hM varsOk varMap wireTerm hbot htop hvar_match hvar_lt
        C_gates hgate_step ψ res₁.1 hlt2 (by omega)
        ⟨[.and res₁.2 res₂.2] ++ tail, by simpa [List.append_assoc] using heq⟩
      have hg := fderives_gate_at wireTerm C_gates hgate_step res₂.1 (.and res₁.2 res₂.2) tail heq
      dsimp only [gateRHSBForm] at hg
      have hbin := fderives_compileBFormStep_bin hΓ hM true _ _ _ _ _ (bSize_tseitinTermToBForm _)
        (bSize_tseitinTermToBForm _) (bSize_tseitinTermToBForm _)
        (by rw [substVar_bSize, substVar_bSize]; omega) hg ih₁ ih₂
      dsimp only [compileBFormStep, substVar]
      exact hbin.mono (step_bin_arith φ.bSize ψ.bSize S_g (ruleCost M))
  | .or φ ψ, gs, ⟨hlt1, hlt2⟩, hsz, ⟨tail, hCeq⟩ => by
      dsimp only [BForm.bSize] at hsz
      let res₁ := compileBFormStep varsOk gs φ; let res₂ := compileBFormStep varsOk res₁.1 ψ
      have heq : C_gates = res₂.1 ++ [InterpGate.or res₁.2 res₂.2] ++ tail := by
        dsimp only [compileBFormStep] at hCeq; simpa [res₁, res₂, List.append_assoc] using hCeq
      have ih₁ := fderives_compileBFormStep hΓ hM varsOk varMap wireTerm hbot htop hvar_match hvar_lt
        C_gates hgate_step φ gs hlt1 (by omega) (by
          obtain ⟨t2, ht2⟩ := compileBFormStep_prefix varsOk ψ res₁.1
          exact ⟨t2 ++ [.or res₁.2 res₂.2] ++ tail, by simpa [res₁, res₂, ht2, List.append_assoc] using heq⟩)
      have ih₂ := fderives_compileBFormStep hΓ hM varsOk varMap wireTerm hbot htop hvar_match hvar_lt
        C_gates hgate_step ψ res₁.1 hlt2 (by omega)
        ⟨[.or res₁.2 res₂.2] ++ tail, by simpa [List.append_assoc] using heq⟩
      have hg := fderives_gate_at wireTerm C_gates hgate_step res₂.1 (.or res₁.2 res₂.2) tail heq
      dsimp only [gateRHSBForm] at hg
      have hbin := fderives_compileBFormStep_bin hΓ hM false _ _ _ _ _ (bSize_tseitinTermToBForm _)
        (bSize_tseitinTermToBForm _) (bSize_tseitinTermToBForm _)
        (by rw [substVar_bSize, substVar_bSize]; omega) hg ih₁ ih₂
      dsimp only [compileBFormStep, substVar]
      exact hbin.mono (step_bin_arith φ.bSize ψ.bSize S_g (ruleCost M))
  | .imp φ ψ, gs, ⟨hlt1, hlt2⟩, hsz, ⟨tail, hCeq⟩ => by
      dsimp only [BForm.bSize] at hsz
      let res₁ := compileBFormStep varsOk gs φ; let res₂ := compileBFormStep varsOk res₁.1 ψ
      let gs₃ := res₂.1 ++ [InterpGate.not res₁.2]
      have heq₁ : C_gates =
          res₂.1 ++ ([InterpGate.not res₁.2, InterpGate.or (.gate res₂.1.length) res₂.2] ++ tail) := by
        dsimp only [compileBFormStep] at hCeq; simpa [res₁, res₂, List.append_assoc] using hCeq
      have heq₁' : C_gates =
          res₂.1 ++ [InterpGate.not res₁.2] ++ ([InterpGate.or (.gate res₂.1.length) res₂.2] ++ tail) := by
        simpa [List.append_assoc] using heq₁
      have heq₂ : C_gates = gs₃ ++ [InterpGate.or (.gate res₂.1.length) res₂.2] ++ tail := by
        simpa [gs₃, List.append_assoc] using heq₁
      have ih₁ := fderives_compileBFormStep hΓ hM varsOk varMap wireTerm hbot htop hvar_match hvar_lt
        C_gates hgate_step φ gs hlt1 (by omega) (by
          obtain ⟨t2, ht2⟩ := compileBFormStep_prefix varsOk ψ res₁.1
          exact ⟨t2 ++ [.not res₁.2, .or (.gate res₂.1.length) res₂.2] ++ tail,
            by simpa [res₁, res₂, ht2, List.append_assoc] using heq₁⟩)
      have ih₂ := fderives_compileBFormStep hΓ hM varsOk varMap wireTerm hbot htop hvar_match hvar_lt
        C_gates hgate_step ψ res₁.1 hlt2 (by omega) ⟨_, heq₁⟩
      have hg₁ := fderives_gate_at wireTerm C_gates hgate_step res₂.1 (.not res₁.2) _ heq₁'
      have hg₂ := fderives_gate_at wireTerm C_gates hgate_step gs₃ (.or (.gate res₂.1.length) res₂.2) tail heq₂
      dsimp only [gateRHSBForm] at hg₁ hg₂
      have hφ_sb := substVar_bSize varMap φ; have hψ_sb := substVar_bSize varMap ψ
      have hneg_w1 := fderives_cong_neg hΓ (Nat.le_trans (bSize_tseitinTermToBForm _) (by omega)) (by omega) ih₁
      have h_g1 := fderives_iff_trans hΓ (Nat.le_trans (bSize_tseitinTermToBForm _) (by omega))
        (by have := bSize_tseitinTermToBForm (wireTerm res₁.2 false); dsimp only [BForm.bSize]; omega)
        (by dsimp only [BForm.bSize]; omega) hg₁ hneg_w1
      have h_or := fderives_compileBFormStep_bin hΓ hM false _ _ _ _ _ (bSize_tseitinTermToBForm _)
        (bSize_tseitinTermToBForm _) (bSize_tseitinTermToBForm _) (by dsimp only [BForm.bSize]; omega) hg₂ h_g1 ih₂
      simp only [Bool.false_eq_true, ↓reduceIte] at h_or
      let σ : Nat → BForm := fun j => if j = 0 then substVar varMap φ else substVar varMap ψ
      have himp_taut : FProves ((BForm.or (.neg (substVar varMap φ)) (substVar varMap ψ)).iff
            (.imp (substVar varMap φ) (substVar varMap ψ))) (10 ^ 10 * (M + 1)) :=
        fproves_of_small_taut 2 M σ
          ((BForm.or (.neg (.var 0)) (.var 1)).iff (.imp (.var 0) (.var 1))) (by decide) (by decide)
          (fun j _ => by dsimp only [σ]; split <;> omega) (varsLt_of_bool _ (by decide))
          (fun v => by simp only [BForm.iff, BForm.bEval]; cases v 0 <;> cases v 1 <;> rfl)
      have himp_der : FDerives Γ ((BForm.or (.neg (substVar varMap φ)) (substVar varMap ψ)).iff
            (.imp (substVar varMap φ) (substVar varMap ψ))) (ruleCost M) :=
        (fderives_weaken Γ himp_taut).mono
          (by dsimp only [BForm.iff, BForm.bSize, ruleCost]; rw [Nat.mul_assoc 2 (10 ^ 10) (M + 1)]; omega)
      have hfinal := fderives_iff_trans hΓ (Nat.le_trans (bSize_tseitinTermToBForm _) (by omega))
        (by dsimp only [BForm.bSize]; omega) (by dsimp only [BForm.bSize]; omega) h_or himp_der
      dsimp only [compileBFormStep, substVar]; refine hfinal.mono ?_
      change S_g + ((S_g + (8 * φ.bSize * (S_g + ruleCost M) + ruleCost M) + ruleCost M) +
          8 * ψ.bSize * (S_g + ruleCost M) + ruleCost M) + ruleCost M + ruleCost M + ruleCost M ≤
        8 * (φ.bSize + ψ.bSize + 1) * (S_g + ruleCost M)
      rw [Nat.mul_add 8 (φ.bSize + ψ.bSize) 1, Nat.mul_one, Nat.mul_add 8 φ.bSize ψ.bSize,
        Nat.add_mul (8 * φ.bSize + 8 * ψ.bSize) 8, Nat.add_mul (8 * φ.bSize) (8 * ψ.bSize), Nat.mul_add 8]; omega

private theorem varsLt_xor3 {m : Nat} {a b c : BForm} (ha : varsLt m a) (hb : varsLt m b)
    (hc : varsLt m c) : varsLt m (xor3 a b c) :=
  ⟨⟨⟨⟨ha, hb⟩, ⟨ha, hb⟩⟩, hc⟩, ⟨⟨⟨ha, hb⟩, ⟨ha, hb⟩⟩, hc⟩⟩

private theorem varsLt_maj3 {m : Nat} {a b c : BForm} (ha : varsLt m a) (hb : varsLt m b)
    (hc : varsLt m c) : varsLt m (maj3 a b c) :=
  ⟨⟨ha, hb⟩, ⟨hc, ⟨ha, hb⟩⟩⟩

private theorem varsLt_conjList {m : Nat} : ∀ L : List BForm, (∀ φ ∈ L, varsLt m φ) →
    varsLt m (conjList L)
  | [], _ => trivial
  | [φ], h => h φ (List.mem_cons_self ..)
  | φ :: ψ :: rest, h =>
      ⟨h φ (List.mem_cons_self ..),
       varsLt_conjList (ψ :: rest) (fun x hx => h x (List.mem_cons_of_mem φ hx))⟩

private theorem varsLt_constVec (m W n : Nat) : ∀ j, varsLt m (constVec W n j) := fun j => by
  dsimp only [constVec]; split <;> trivial

private theorem varsLt_padVarVec {m W len : Nat} (vars : Fin len → Nat)
    (h : ∀ i, vars i < m) : ∀ j, varsLt m (padVarVec W len vars j) := fun j => by
  dsimp only [padVarVec]; split
  · exact h _
  · trivial

private theorem varsLt_ltVecAux {m W : Nat} (A B : BVec W)
    (hA : ∀ j, varsLt m (A j)) (hB : ∀ j, varsLt m (B j)) :
    ∀ r, varsLt m (ltVecAux A B r)
  | 0 => trivial
  | r + 1 => by
      dsimp only [ltVecAux]; split
      · exact ⟨⟨hA _, hB _⟩, ⟨⟨⟨hA _, hB _⟩, ⟨hB _, hA _⟩⟩, varsLt_ltVecAux A B hA hB r⟩⟩
      · exact varsLt_ltVecAux A B hA hB r

private theorem varsLt_carryBit {m W : Nat} (A B : BVec W)
    (hA : ∀ j, varsLt m (A j)) (hB : ∀ j, varsLt m (B j)) :
    ∀ j, varsLt m (carryBit A B j)
  | 0 => trivial
  | j + 1 => by
      dsimp only [carryBit]
      split
      · exact ⟨⟨hA _, hB _⟩, ⟨⟨hA _, hB _⟩, varsLt_carryBit A B hA hB j⟩⟩
      · trivial

private theorem varsLt_addVecW {m W : Nat} {A B : BVec W}
    (hA : ∀ j, varsLt m (A j)) (hB : ∀ j, varsLt m (B j)) :
    ∀ j, varsLt m (addVecW A B j) := fun j =>
  varsLt_xor3 (hA j) (hB j) (varsLt_carryBit A B hA hB j.1)

private theorem varsLt_csa42W {m W : Nat} {A B C D : BVec W}
    (hA : ∀ j, varsLt m (A j)) (hB : ∀ j, varsLt m (B j))
    (hC : ∀ j, varsLt m (C j)) (hD : ∀ j, varsLt m (D j)) :
    (∀ j, varsLt m ((csa42W A B C D).1 j)) ∧ (∀ j, varsLt m ((csa42W A B C D).2 j)) := by
  have csa32 : ∀ {X Y Z : BVec W}, (∀ j, varsLt m (X j)) → (∀ j, varsLt m (Y j)) →
      (∀ j, varsLt m (Z j)) → (∀ j, varsLt m ((csa32W X Y Z).1 j)) ∧
      (∀ j, varsLt m ((csa32W X Y Z).2 j)) := fun hX hY hZ =>
    ⟨fun j => varsLt_xor3 (hX j) (hY j) (hZ j),
     fun j => by dsimp only [csa32W]; split <;> [exact trivial; exact varsLt_maj3 (hX _) (hY _) (hZ _)]⟩
  have h1 := csa32 hA hB hC
  exact csa32 h1.1 h1.2 hD

private theorem varsLt_mulVecW {m W : Nat} {A B : BVec W}
    (hA : ∀ j, varsLt m (A j)) (hB : ∀ j, varsLt m (B j)) :
    ∀ j, varsLt m (mulVecW A B j) := by
  have hpush : ∀ (t : CSATree W) (F : CSAForest W),
      ((∀ j, varsLt m (t.pair.1 j)) ∧ (∀ j, varsLt m (t.pair.2 j))) →
      (∀ u, some u ∈ F → (∀ j, varsLt m (u.pair.1 j)) ∧ (∀ j, varsLt m (u.pair.2 j))) →
      ∀ u, some u ∈ pushCSATree t F →
        (∀ j, varsLt m (u.pair.1 j)) ∧ (∀ j, varsLt m (u.pair.2 j)) := by
    intro t F ht hF; induction F generalizing t with
    | nil => intro u hu; injection (List.mem_singleton.mp hu) with heq; exact heq ▸ ht
    | cons x rest ih =>
        intro u hu
        cases x with
        | none =>
            dsimp only [pushCSATree] at hu
            rcases List.mem_cons.mp hu with h0 | hr
            · injection h0 with heq; exact heq ▸ ht
            · exact hF u (List.mem_cons_of_mem none hr)
        | some v =>
            dsimp only [pushCSATree] at hu
            rcases List.mem_cons.mp hu with h0 | hr
            · cases h0
            · have hv := hF v (List.mem_cons_self ..)
              exact ih (.node t v) (varsLt_csa42W ht.1 ht.2 hv.1 hv.2)
                (fun w hw => hF w (List.mem_cons_of_mem (some v) hw)) u hr
  have hbuild : ∀ L : List (BVec W), (∀ X ∈ L, ∀ j, varsLt m (X j)) →
      ∀ u, some u ∈ buildCSAForest L →
        (∀ j, varsLt m (u.pair.1 j)) ∧ (∀ j, varsLt m (u.pair.2 j)) := by
    intro L hL; induction L with
    | nil => intro u hu; cases hu
    | cons X rest ih =>
        exact hpush (.leaf X) (buildCSAForest rest) ⟨hL X (List.mem_cons_self ..), fun _ => trivial⟩
          (ih (fun Y hY => hL Y (List.mem_cons_of_mem X hY)))
  have hpair : ∀ F : CSAForest W,
      (∀ u, some u ∈ F → (∀ j, varsLt m (u.pair.1 j)) ∧ (∀ j, varsLt m (u.pair.2 j))) →
      (∀ j, varsLt m ((forestPair F).1 j)) ∧ (∀ j, varsLt m ((forestPair F).2 j)) := by
    intro F hF; induction F with
    | nil => exact ⟨fun _ => trivial, fun _ => trivial⟩
    | cons x rest ih =>
        cases x with
        | none => exact ih (fun u hu => hF u (List.mem_cons_of_mem none hu))
        | some t =>
            have ht := hF t (List.mem_cons_self ..)
            have hr := ih (fun u hu => hF u (List.mem_cons_of_mem (some t) hu))
            exact varsLt_csa42W ht.1 ht.2 hr.1 hr.2
  have hsum := hpair (buildCSAForest (mulRowsW A B)) (hbuild _ (fun X hX => by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hX; intro j; dsimp only [mulRowW]; split <;> [exact ⟨hA _, hB _⟩; trivial]))
  exact varsLt_addVecW hsum.1 hsum.2

private theorem varsLt_vecEqForm {m W : Nat} {A B : BVec W}
    (hA : ∀ j, varsLt m (A j)) (hB : ∀ j, varsLt m (B j)) :
    varsLt m (vecEqForm A B) :=
  varsLt_conjList _ (fun φ hφ => by
    obtain ⟨j, _, rfl⟩ := List.mem_ofFn.mp hφ
    exact ⟨⟨hA j, hB j⟩, ⟨hB j, hA j⟩⟩)

private theorem varsLt_dhPartyForm (k m g idx : Nat) (isAlice : Bool)
    (pubSelf pubOther : BVec (bprW k))
    (hSelf : ∀ j, varsLt (dhPrivSize k + 2 * k) (pubSelf j))
    (hOther : ∀ j, varsLt (dhPrivSize k + 2 * k) (pubOther j)) :
    varsLt (dhPrivSize k + 2 * k) (dhPartyForm k m g idx isAlice pubSelf pubOther (dhPrivRaw k)) := by
  have hpriv : ∀ (off len : Nat) (h : off + len ≤ dhPrivSize k) j,
      varsLt (dhPrivSize k + 2 * k) (dhSlice k (dhPrivRaw k) off len h j) := fun off len h =>
    varsLt_padVarVec _ (fun i => by dsimp only [dhPrivRaw]; omega)
  have hu : ∀ off h t j, varsLt (dhPrivSize k + 2 * k) (dhPrivU k (dhPrivRaw k) off h t j) := by
    intro off h t j; dsimp only [dhPrivU]; split
    · exact varsLt_constVec _ _ _ j
    · split
      · exact hpriv _ _ _ j
      · dsimp only [zeroVec]; trivial
  have hq : ∀ off h t j, varsLt (dhPrivSize k + 2 * k) (dhPrivQ k (dhPrivRaw k) off h t j) := by
    intro off h t j; dsimp only [dhPrivQ]; split
    · exact hpriv _ _ _ j
    · dsimp only [zeroVec]; trivial
  have hsteps : ∀ base e u q (hbase : ∀ j, varsLt (dhPrivSize k + 2 * k) (base j))
      (he : ∀ j, varsLt (dhPrivSize k + 2 * k) (e j))
      (hu' : ∀ t j, varsLt (dhPrivSize k + 2 * k) (u t j))
      (hq' : ∀ t j, varsLt (dhPrivSize k + 2 * k) (q t j)) r,
      varsLt (dhPrivSize k + 2 * k) (repSqSteps k m base e u q r) := by
    intro base e u q hbase he hu' hq' r
    induction r with
    | zero => trivial
    | succ r ih =>
        refine ⟨ih, ?_⟩
        dsimp only [repSqStepForm]
        have hfac : ∀ j, varsLt (dhPrivSize k + 2 * k) (repSqFactor k base e r j) := by
          intro j; dsimp only [repSqFactor]; split
          · dsimp only [iteVec, iteForm]; exact ⟨⟨he _, hbase _⟩, ⟨he _, varsLt_constVec _ _ _ _⟩⟩
          · exact varsLt_constVec _ _ _ j
        exact ⟨varsLt_vecEqForm (varsLt_mulVecW (varsLt_mulVecW (hu' r) (hu' r)) hfac)
            (varsLt_addVecW (hu' (r + 1)) (varsLt_mulVecW (hq' r) (varsLt_constVec _ _ _))),
          varsLt_ltVecAux _ _ (hu' (r + 1)) (varsLt_constVec _ _ _) _,
          varsLt_ltVecAux _ _ (hq' r) (varsLt_constVec _ _ _) _⟩
  dsimp only [dhPartyForm]
  have hu1_b : k + k * k ≤ dhPrivSize k := by dsimp only [dhPrivSize]; omega
  have hq1_b : k + k * k + 3 * (k * k) ≤ dhPrivSize k := by dsimp only [dhPrivSize]; omega
  have hu2_b : k + 4 * (k * k) + k * k ≤ dhPrivSize k := by dsimp only [dhPrivSize]; omega
  have hq2_b : k + 5 * (k * k) + 3 * (k * k) ≤ dhPrivSize k := by dsimp only [dhPrivSize]; omega
  have ha_b : 0 + k ≤ dhPrivSize k := by dsimp only [dhPrivSize]; omega
  have hbit : varsLt (dhPrivSize k + 2 * k) (if h : idx < k then
      dhPrivU k (dhPrivRaw k) (k + 4 * (k * k)) hu2_b k ⟨idx, Nat.lt_of_lt_of_le h (k_le_bprW k)⟩ else .bot) := by
    split <;> [exact hu _ hu2_b _ _; trivial]
  refine ⟨⟨⟨⟨⟨varsLt_ltVecAux _ _ hSelf (varsLt_constVec _ _ _) _,
      varsLt_ltVecAux _ _ hOther (varsLt_constVec _ _ _) _⟩,
      hsteps _ _ _ _ (varsLt_constVec _ _ _) (hpriv 0 k ha_b) (hu k hu1_b) (hq (k + k * k) hq1_b) k⟩,
      varsLt_vecEqForm hSelf (hu k hu1_b k)⟩,
      hsteps _ _ _ _ hOther (hpriv 0 k ha_b) (hu (k + 4 * (k * k)) hu2_b) (hq (k + 5 * (k * k)) hq2_b) k⟩, ?_⟩
  cases isAlice <;> exact hbit

private theorem termsToClauses_length_of_ne {N : Nat} (l : Lit N) (ts : List (TseitinTerm N))
    (hts : ∀ t ∈ ts, t ≠ .const true) :
    (termsToClauses (TseitinTerm.lit l :: ts)).length = 1 := by
  dsimp only [termsToClauses]
  split
  · rename_i hany
    obtain ⟨t, ht_mem, ht_val⟩ := List.any_eq_true.mp hany
    have hteq : t = .const true := by rcases t with ⟨_ | _⟩ | _ <;> simp_all
    subst hteq
    rcases List.mem_cons.mp ht_mem with h0 | hx'
    · cases h0
    · exact absurd rfl (hts (.const true) hx')
  · rfl

private theorem gateTseitinClauses_length_pos_A {nA nB nZ mA mB : Nat}
    (outVar : Fin ((nA + mA) + (nB + mB) + nZ)) (g : InterpGate (nA + nZ)) (hg : g.valid mA = true) :
    1 ≤ (gateTseitinClauses (wireToTermA (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB))
      outVar g).length := by
  let wt := wireToTermA (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB)
  change 1 ≤ (gateTseitinClauses wt outVar g).length
  have hne : ∀ (w : InterpWire (nA + nZ)), w.valid mA = true →
      wt w false ≠ .const true ∨ wt w true ≠ .const true := fun w hw => by
    rcases w with b | ⟨v, s⟩ | idx
    · cases b <;> [exact Or.inl (by dsimp only [wt, wireToTermA]; intro h; cases h);
                   exact Or.inr (by dsimp only [wt, wireToTermA]; intro h; cases h)]
    · refine Or.inl ?_; dsimp only [wt, wireToTermA]; by_cases h : v.val < nA <;> simp [h]
    · have hlt : idx < mA := of_decide_eq_true hw
      refine Or.inl ?_; dsimp only [wt, wireToTermA]; simp [hlt]
  have h2l : ∀ (l : Lit ((nA + mA) + (nB + mB) + nZ)) (t : TseitinTerm ((nA + mA) + (nB + mB) + nZ)),
      t ≠ .const true → (termsToClauses [TseitinTerm.lit l, t]).length = 1 := fun l t ht =>
    termsToClauses_length_of_ne l [t] (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact ht)
  have h3l : ∀ (l : Lit ((nA + mA) + (nB + mB) + nZ)) (t₁ t₂ : TseitinTerm ((nA + mA) + (nB + mB) + nZ)),
      t₁ ≠ .const true → t₂ ≠ .const true → (termsToClauses [TseitinTerm.lit l, t₁, t₂]).length = 1 :=
    fun l t₁ t₂ h1 h2 => termsToClauses_length_of_ne l [t₁, t₂] (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'; exact h1; obtain rfl := List.mem_singleton.mp hx'; exact h2)
  cases g with
  | not w =>
      dsimp only [gateTseitinClauses]; rw [List.length_append]
      rcases hne w hg with h | h
      · have := h2l ⟨outVar, true⟩ (wt w false) h; omega
      · have := h2l ⟨outVar, false⟩ (wt w true) h; omega
  | and l r =>
      dsimp only [gateTseitinClauses]; rw [List.length_append, List.length_append]
      have hvw := Bool.and_eq_true_iff.mp hg
      rcases hne l hvw.1 with hl | hl <;> rcases hne r hvw.2 with hr | hr
      · have := h2l ⟨outVar, false⟩ (wt l false) hl; omega
      · have := h2l ⟨outVar, false⟩ (wt l false) hl; omega
      · have := h2l ⟨outVar, false⟩ (wt r false) hr; omega
      · have := h3l ⟨outVar, true⟩ (wt l true) (wt r true) hl hr; omega
  | or l r =>
      dsimp only [gateTseitinClauses]; rw [List.length_append, List.length_append]
      have hvw := Bool.and_eq_true_iff.mp hg
      rcases hne l hvw.1 with hl | hl <;> rcases hne r hvw.2 with hr | hr
      · have := h3l ⟨outVar, false⟩ (wt l false) (wt r false) hl hr; omega
      · have := h2l ⟨outVar, true⟩ (wt r true) hr; omega
      · have := h2l ⟨outVar, true⟩ (wt l true) hl; omega
      · have := h2l ⟨outVar, true⟩ (wt l true) hl; omega

private theorem compileBFormStep_repSqSteps_gates {n : Nat} (varsOk : Nat → Option (Fin n))
    (k m : Nat) (base e : BVec (bprW k)) (u q : Nat → BVec (bprW k)) :
    ∀ (r : Nat) (gs : List (InterpGate n)),
      gs.length + r ≤ (compileBFormStep varsOk gs (repSqSteps k m base e u q r)).1.length
  | 0, gs => by dsimp only [repSqSteps, compileBFormStep]; omega
  | r + 1, gs => by
      dsimp only [repSqSteps, compileBFormStep]
      rw [List.length_append, List.length_singleton]
      have h1 := compileBFormStep_repSqSteps_gates varsOk k m base e u q r gs
      obtain ⟨t, ht⟩ := compileBFormStep_prefix varsOk (repSqStepForm k m base e (u r) (u (r + 1)) (q r) r)
        (compileBFormStep varsOk gs (repSqSteps k m base e u q r)).1
      rw [ht, List.length_append]
      omega

private theorem interpGate_valid_mono {n b₁ b₂ : Nat} (hle : b₁ ≤ b₂) :
    ∀ {g : InterpGate n}, g.valid b₁ = true → g.valid b₂ = true
  | .not _, h => InterpWire.valid_mono hle h
  | .and _ _, h | .or _ _, h => by
      obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨InterpWire.valid_mono hle hl, InterpWire.valid_mono hle hr⟩

private theorem compileBFormStep_and_mono {n : Nat} (varsOk : Nat → Option (Fin n))
    (gs : List (InterpGate n)) (φ₁ φ₂ : BForm) :
    (compileBFormStep varsOk gs φ₁).1.length ≤ (compileBFormStep varsOk gs (.and φ₁ φ₂)).1.length := by
  dsimp only [compileBFormStep]
  obtain ⟨t, ht⟩ := compileBFormStep_prefix varsOk φ₂ (compileBFormStep varsOk gs φ₁).1
  rw [List.length_append, ht, List.length_append]; omega

private theorem k_le_dhSplitCNF_length (k m g idx : Nat) :
    k ≤ (dhSplitCNF k m g idx).toCNF.length := by
  let C_A := dhAliceCircuit k m g idx
  have hwf := compileBForm_wellFormed (dhVarMap k) (dhAliceFormRaw k m g idx)
  have hgate_ge : k ≤ C_A.gates.length := by
    dsimp only [C_A, dhAliceCircuit, compileBForm, dhAliceFormRaw, aliceDHForm, dhPartyForm]
    simp only [↓reduceIte]
    let a := dhPrivExp k (dhPrivRaw k)
    let u1 := dhPrivU k (dhPrivRaw k) k (by dsimp only [dhPrivSize]; omega)
    let q1 := dhPrivQ k (dhPrivRaw k) (k + k * k) (by dsimp only [dhPrivSize]; omega)
    let φ0 := (ltVec (dhPubXRaw k) (constVec (bprW k) m)).and (ltVec (dhPubYRaw k) (constVec (bprW k) m))
    let r0 := compileBFormStep (dhVarMap k) [] φ0
    let s1 := repSqSteps k m (constVec (bprW k) g) a u1 q1 k
    have hstep : r0.1.length + k ≤ (compileBFormStep (dhVarMap k) r0.1 s1).1.length :=
      compileBFormStep_repSqSteps_gates (dhVarMap k) k m (constVec (bprW k) g) a u1 q1 k r0.1
    have h1 : (compileBFormStep (dhVarMap k) r0.1 s1).1.length ≤
        (compileBFormStep (dhVarMap k) [] (φ0.and s1)).1.length := by
      dsimp only [compileBFormStep, r0, s1]; rw [List.length_append]; exact Nat.le_add_right _ _
    exact Nat.le_trans (by omega : k ≤ (compileBFormStep (dhVarMap k) r0.1 s1).1.length)
      (Nat.le_trans h1 (Nat.le_trans (compileBFormStep_and_mono _ [] _ _)
        (Nat.le_trans (compileBFormStep_and_mono _ [] _ _) (compileBFormStep_and_mono _ [] _ _))))
  let mB := (dhBobCircuit k m g idx).gates.length
  let outA : Nat → Option (Fin ((dhPrivSize k + C_A.gates.length) + (dhPrivSize k + mB) + 2 * k)) := fun i =>
    if h : i < C_A.gates.length then
      some (splitVarX (dhPrivSize k + C_A.gates.length) (dhPrivSize k + mB) (2 * k) ⟨dhPrivSize k + i, by omega⟩)
    else none
  have haux_ge : ∀ (start : Nat) (sub : List (InterpGate (dhPrivSize k + 2 * k))),
      (∀ i < sub.length, start + i < C_A.gates.length ∧ sub[i]? = C_A.gates[start + i]?) →
      sub.length ≤ (tseitinGatesAux (wireToTermA (nA := dhPrivSize k) (nB := dhPrivSize k)
        (nZ := 2 * k) (mA := C_A.gates.length) (mB := mB)) outA start sub).length := by
    intro start sub hsub
    induction sub generalizing start with
    | nil => exact Nat.zero_le _
    | cons gt rest ih =>
        have h0 := hsub 0 (by simp)
        let outV := splitVarX (dhPrivSize k + C_A.gates.length) (dhPrivSize k + mB) (2 * k)
          ⟨dhPrivSize k + start, by omega⟩
        have hout_s : outA start = some outV := by dsimp only [outA, outV]; split <;> [rfl; omega]
        dsimp only [tseitinGatesAux]; rw [hout_s, List.length_append]
        have hgt_wf : gt.valid C_A.gates.length = true := by
          have hst : start < C_A.gates.length := by omega
          have h0' := h0.2; simp only [Nat.add_zero, List.getElem?_cons_zero] at h0'
          rw [List.getElem?_eq_getElem hst] at h0'; rw [Option.some.inj h0']
          exact interpGate_valid_mono (by omega) (hwf.2 start hst)
        have h1 := gateTseitinClauses_length_pos_A (nA := dhPrivSize k) (nB := dhPrivSize k) (nZ := 2 * k)
          (mA := C_A.gates.length) (mB := mB) outV gt hgt_wf
        have ih' := ih (start + 1) (fun j hj => by
          have := hsub (j + 1) (by simp only [List.length_cons]; omega)
          rw [show start + (j + 1) = (start + 1) + j by omega] at this; exact this)
        simp only [List.length_cons]; omega
  have hsub0 := haux_ge 0 C_A.gates (fun i hi => ⟨by omega, by simp⟩)
  change k ≤ (circuitPairToSplitCNF (dhAliceCircuit k m g idx) (dhBobCircuit k m g idx)).toCNF.length
  dsimp only [SplitCNF.toCNF, circuitPairToSplitCNF]; rw [List.length_append, List.length_append]
  exact Nat.le_trans hgate_ge (Nat.le_trans hsub0 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

private def dhSplitPubX (k mA mB : Nat) : BVec (bprW k) :=
  padVarVec (bprW k) k (fun j => (dhPrivSize k + mA) + (dhPrivSize k + mB) + j.1)

private def dhSplitPubY (k mA mB : Nat) : BVec (bprW k) :=
  padVarVec (bprW k) k (fun j => (dhPrivSize k + mA) + (dhPrivSize k + mB) + (k + j.1))

private def dhSplitPrivB (k mA : Nat) (p : Fin (dhPrivSize k)) : Nat := (dhPrivSize k + mA) + p.1

private def dhSplitMapA (k mA mB j : Nat) : Nat :=
  if j < dhPrivSize k then j else (dhPrivSize k + mA) + (dhPrivSize k + mB) + (j - dhPrivSize k)

private def dhSplitMapB (k mA mB j : Nat) : Nat :=
  if j < dhPrivSize k then (dhPrivSize k + mA) + j
  else (dhPrivSize k + mA) + (dhPrivSize k + mB) + (j - dhPrivSize k)

private theorem substVar_dhRaw_eq (k m g idx mA mB : Nat) :
    substVar (dhSplitMapA k mA mB) (dhAliceFormRaw k m g idx) =
      aliceDHForm k m g idx (dhSplitPubX k mA mB) (dhSplitPubY k mA mB) (dhPrivRaw k) ∧
    substVar (dhSplitMapB k mA mB) (dhBobFormRaw k m g idx) =
      bobDHForm k m g idx (dhSplitPubX k mA mB) (dhSplitPubY k mA mB) (dhSplitPrivB k mA) := by
  have hXY : ∀ (map : Nat → Nat),
      (∀ t, t < 2 * k → map (dhPrivSize k + t) = (dhPrivSize k + mA) + (dhPrivSize k + mB) + t) →
      substVarVec map (dhPubXRaw k) = dhSplitPubX k mA mB ∧
      substVarVec map (dhPubYRaw k) = dhSplitPubY k mA mB := fun map hmap => by
    constructor
    · dsimp only [dhPubXRaw, dhSplitPubX]; rw [substVarVec_padVarVec]
      congr 1; funext j; exact hmap j.1 (by have := j.isLt; omega)
    · dsimp only [dhPubYRaw, dhSplitPubY]; rw [substVarVec_padVarVec]
      congr 1; funext j; rw [Nat.add_assoc (dhPrivSize k) k j.1]
      exact hmap (k + j.1) (by have := j.isLt; omega)
  have hXY_A := hXY (dhSplitMapA k mA mB) (fun t _ => by
    dsimp only [dhSplitMapA]; simp only [show ¬(dhPrivSize k + t < dhPrivSize k) by omega, ↓reduceIte]
    exact congrArg ((dhPrivSize k + mA + (dhPrivSize k + mB)) + ·) (by omega))
  have hXY_B := hXY (dhSplitMapB k mA mB) (fun t _ => by
    dsimp only [dhSplitMapB]; simp only [show ¬(dhPrivSize k + t < dhPrivSize k) by omega, ↓reduceIte]
    exact congrArg ((dhPrivSize k + mA + (dhPrivSize k + mB)) + ·) (by omega))
  constructor
  · dsimp only [dhAliceFormRaw, aliceDHForm]
    rw [substVar_dhPartyForm, hXY_A.1, hXY_A.2]
    congr 1; funext p; dsimp only [dhSplitMapA, dhPrivRaw]; simp only [p.isLt, ↓reduceIte]
  · dsimp only [dhBobFormRaw, bobDHForm]
    rw [substVar_dhPartyForm, hXY_B.2, hXY_B.1]
    congr 1; funext p; dsimp only [dhSplitMapB, dhPrivRaw, dhSplitPrivB]; simp only [p.isLt, ↓reduceIte]

/-- Intermediate polynomial size ceiling used in the Tseitin-to-Frege split reconstruction. -/
def dhSplitM (k : Nat) : Nat := 220 * dhFormulaSizeBound k + 100

/-- Polynomial clause-projection bound for `dhSplitCNF k m g idx`. -/
def dhSplitProjBound (k : Nat) : Nat := 105 * (dhSplitM k + 1) ^ 2

/-- Explicit polynomial `DAGFregeProof` size bound for refuting `(dhSplitCNF k m g idx).toCNF`. -/
def dhFregeSplitBound (k : Nat) : Nat :=
  2 * (8 * dhSplitM k * (3 * dhSplitProjBound k + 17 * ruleCost (dhSplitM k)) +
    dhSplitProjBound k + 3 * ruleCost (dhSplitM k)) + dhProofSizeBound k + 100 * ruleCost (dhSplitM k)

/-- `dhFregeSplitBound` satisfies `IsPolyBound`. -/
theorem isPolyBound_dhFregeSplitBound : IsPolyBound dhFregeSplitBound := by
  have hm : IsPolyBound dhSplitM :=
    isPolyBound_add (isPolyBound_mul (isPolyBound_const 220) isPolyBound_dhFormulaSizeBound)
      (isPolyBound_const 100)
  have hp : IsPolyBound dhSplitProjBound :=
    isPolyBound_mul (isPolyBound_const 105) (isPolyBound_pow (isPolyBound_add hm (isPolyBound_const 1)) 2)
  have hrc : IsPolyBound (fun k => ruleCost (dhSplitM k)) := isPolyBound_ruleCost hm
  have hside := isPolyBound_add
    (isPolyBound_add (isPolyBound_mul (isPolyBound_mul (isPolyBound_const 8) hm)
      (isPolyBound_add (isPolyBound_mul (isPolyBound_const 3) hp) (isPolyBound_mul (isPolyBound_const 17) hrc))) hp)
    (isPolyBound_mul (isPolyBound_const 3) hrc)
  exact isPolyBound_add (isPolyBound_add (isPolyBound_mul (isPolyBound_const 2) hside) isPolyBound_dhProofSizeBound)
    (isPolyBound_mul (isPolyBound_const 100) hrc)

private theorem side_mono_arith (gSz wSz fSz M φSz S_g S_c rc : Nat)
    (hm1 : 8 * φSz * (S_g + rc) ≤ 8 * M * (3 * S_c + 17 * rc))
    (h40 : 40 * (gSz + wSz + fSz) + 80 ≤ rc) :
    8 * φSz * (S_g + rc) + (S_c + rc) + 40 * (gSz + wSz + fSz) + 80 ≤
      8 * M * (3 * S_c + 17 * rc) + S_c + 3 * rc := by
  omega

private theorem fderives_circuit_clauses_side {N M S_c : Nat} (cnf : CNF N)
    (hΓ : (cnfToBalBForm cnf).bSize ≤ M) (hM : 8 ≤ M) (hSc : cnfProjBound cnf ≤ S_c)
    {k : Nat} (varMap : Nat → Nat) (wireTerm : InterpWire (dhPrivSize k + 2 * k) → Bool → TseitinTerm N)
    (hbot : wireTerm (.const false) false = .const false)
    (htop : wireTerm (.const true) false = .const true)
    (hvar_match : ∀ j v, dhVarMap k j = some v →
      tseitinTermToBForm (wireTerm (.lit v true) false) = .var (varMap j))
    (φ_raw : BForm) (hφ_lt : varsLt (dhPrivSize k + 2 * k) φ_raw) (hφ_sz : φ_raw.bSize + 1 ≤ M)
    (hw_neg : ∀ w : InterpWire (dhPrivSize k + 2 * k),
      w.valid (compileBForm (dhVarMap k) φ_raw).gates.length = true →
      FProves ((tseitinTermToBForm (wireTerm w true)).iff
        (.neg (tseitinTermToBForm (wireTerm w false)))) (10 ^ 10 * (M + 1)))
    (hgate_mem : ∀ (idx : Nat) (hi : idx < (compileBForm (dhVarMap k) φ_raw).gates.length), ∃ outV : Fin N,
      wireTerm (.gate idx) false = .lit ⟨outV, true⟩ ∧
      ∀ cl ∈ gateTseitinClauses wireTerm outV (compileBForm (dhVarMap k) φ_raw).gates[idx], cl ∈ cnf)
    (hout_cl : ∀ cl ∈ termsToClauses [wireTerm (compileBForm (dhVarMap k) φ_raw).output false], cl ∈ cnf) :
    FDerives (cnfToBalBForm cnf) (substVar varMap φ_raw)
      (8 * M * (3 * S_c + 17 * ruleCost M) + S_c + 3 * ruleCost M) := by
  let Γ := cnfToBalBForm cnf
  let C := compileBForm (dhVarMap k) φ_raw
  let S_g := S_c + S_c + S_c + 16 * ruleCost M
  have hwf := compileBForm_wellFormed (dhVarMap k) φ_raw
  have hgate_step : ∀ (idx : Nat) (hi : idx < C.gates.length),
      FDerives Γ ((tseitinTermToBForm (wireTerm (.gate idx) false)).iff
        (gateRHSBForm wireTerm C.gates[idx])) S_g := fun idx hi => by
    obtain ⟨outV, hwire, hcl⟩ := hgate_mem idx hi
    rw [hwire]; dsimp only [tseitinTermToBForm, litToBForm]; simp only [↓reduceIte]
    exact fderives_gateTseitinClauses hΓ hM wireTerm hw_neg outV C.gates[idx]
      (interpGate_valid_mono (Nat.le_of_lt hi) (hwf.2 idx hi))
      (fun cl hclm => (fderives_cnf_clause cnf cl (hcl cl hclm)).mono hSc)
  have hcomp := fderives_compileBFormStep hΓ hM (dhVarMap k) varMap wireTerm hbot htop hvar_match
    (fun j hj => ⟨⟨j, hj⟩, by dsimp only [dhVarMap]; simp only [hj, ↓reduceDIte]⟩)
    C.gates hgate_step φ_raw [] hφ_lt hφ_sz ⟨[], by simp only [List.append_nil]; rfl⟩
  have hout := fderives_termsToClauses1 hΓ (by omega) (wireTerm C.output false)
    (fun cl hclm => (fderives_cnf_clause cnf cl (hout_cl cl hclm)).mono hSc)
  refine (fderives_iff_mp hcomp hout).mono ?_
  have hw_sz := bSize_tseitinTermToBForm (wireTerm C.output false)
  have hsb := substVar_bSize varMap φ_raw
  have hm1 : 8 * φ_raw.bSize * (S_g + ruleCost M) ≤ 8 * M * (3 * S_c + 17 * ruleCost M) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 8 (by omega)) (by dsimp only [S_g]; omega)
  have h40 : 40 * (Γ.bSize + (tseitinTermToBForm (wireTerm C.output false)).bSize +
      (substVar varMap φ_raw).bSize) + 80 ≤ ruleCost M := by
    have hΓ' : Γ.bSize ≤ M := hΓ
    dsimp only [ruleCost]; rw [Nat.mul_assoc 2 (10 ^ 10) (M + 1)]; omega
  exact side_mono_arith Γ.bSize (tseitinTermToBForm (wireTerm C.output false)).bSize
    (substVar varMap φ_raw).bSize M φ_raw.bSize S_g S_c (ruleCost M)
    hm1 h40

/-- **Unconditional Polynomial-Size DAG Frege Refutation of Diffie–Hellman Split CNF `dhSplitCNF`:**
For every `1 ≤ k`, `2 ≤ m ≤ 2 ^ k`, `g < m`, and `idx < k`, pure DAG Frege constructively
refutes `(dhSplitCNF k m g idx).toCNF` in polynomial size `≤ dhFregeSplitBound k`. -/
theorem frege_proves_dh_split_poly_size {k m g idx : Nat}
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k) (hgm : g < m) (hidx : idx < k) :
    FProves (.neg (cnfToBalBForm (dhSplitCNF k m g idx).toCNF)) (dhFregeSplitBound k) := by
  let C_A := dhAliceCircuit k m g idx; let C_B := dhBobCircuit k m g idx
  let mA := C_A.gates.length; let mB := C_B.gates.length
  let split := dhSplitCNF k m g idx; let cnf := split.toCNF; let Γ := cnfToBalBForm cnf
  let M := dhSplitM k; let S_c := dhSplitProjBound k
  have h6_16 : 6 * (k + 1) * (barSzN (bprW k) 4 1 + 1) ≤
      16 * (k + 1) * (barSzN (bprW k) 4 1 + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hAsz_raw : (dhAliceFormRaw k m g idx).bSize ≤ dhFormulaSizeBound k := by
    have h1 : (dhAliceFormRaw k m g idx).bSize ≤ 6 * (k + 1) * (barSzN (bprW k) 4 1 + 1) + 20 :=
      bSize_dhPartyForm_le true (maxSz_padVarVec (bprW k) k _) (maxSz_padVarVec (bprW k) k _) (dhPrivRaw k)
    dsimp only [dhFormulaSizeBound]; omega
  have hBsz_raw : (dhBobFormRaw k m g idx).bSize ≤ dhFormulaSizeBound k := by
    have h1 : (dhBobFormRaw k m g idx).bSize ≤ 6 * (k + 1) * (barSzN (bprW k) 4 1 + 1) + 20 :=
      bSize_dhPartyForm_le false (maxSz_padVarVec (bprW k) k _) (maxSz_padVarVec (bprW k) k _) (dhPrivRaw k)
    dsimp only [dhFormulaSizeBound]; omega
  have hmA : mA ≤ 2 * dhFormulaSizeBound k := Nat.le_trans (compileBForm_size_le _ _) (by omega)
  have hmB : mB ≤ 2 * dhFormulaSizeBound k := Nat.le_trans (compileBForm_size_le _ _) (by omega)
  have hcnf_len : cnf.length ≤ 12 * dhFormulaSizeBound k + 2 := by
    have hc : cnf.length ≤ 3 * mA + 3 * mB + 2 := circuitPairToSplitCNF_clauses_le C_A C_B
    omega
  have hΓ_sz : Γ.bSize ≤ M := by
    have h1 : Γ.bSize ≤ 18 * cnf.length + 1 := bSize_cnfToBalBForm_le cnf (dhSplitCNF_width_le_3 k m g idx)
    dsimp only [M, dhSplitM]; omega
  have hM : 8 ≤ M := by dsimp only [M, dhSplitM, dhFormulaSizeBound]; omega
  have hSc : cnfProjBound cnf ≤ S_c := by
    have hl : Nat.log2 cnf.length ≤ M := Nat.le_trans (Nat.log2_le_self _) (by dsimp only [M, dhSplitM]; omega)
    have hmul := Nat.mul_le_mul (by omega : 2 * (Nat.log2 cnf.length + 1) + 1 ≤ 3 * (M + 1))
      (by omega : 35 * Γ.bSize + 30 ≤ 35 * (M + 1))
    have h105 : 3 * (M + 1) * (35 * (M + 1)) = S_c := by
      dsimp only [S_c, dhSplitProjBound]
      rw [Nat.mul_assoc 3 (M + 1), Nat.mul_left_comm (M + 1) 35 (M + 1), ← Nat.pow_two, ← Nat.mul_assoc]
    exact Nat.le_trans hmul (Nat.le_of_eq h105)
  have hA_raw := fderives_circuit_clauses_side cnf hΓ_sz hM hSc (dhSplitMapA k mA mB)
    (wireToTermA (nA := dhPrivSize k) (nB := dhPrivSize k) (nZ := 2 * k) (mA := mA) (mB := mB)) rfl rfl
    (fun j v hv => by
      dsimp only [dhVarMap] at hv
      split at hv
      · injection hv with hveq; subst hveq
        dsimp only [wireToTermA, tseitinTermToBForm, litToBForm, dhSplitMapA]
        by_cases hlt : j < dhPrivSize k <;>
          simp only [hlt, ↓reduceDIte, ↓reduceIte, splitVarX, splitVarZ] <;> [rfl; exact congrArg BForm.var (by omega)]
      · cases hv)
    (dhAliceFormRaw k m g idx)
    (varsLt_dhPartyForm k m g idx true _ _
      (varsLt_padVarVec _ (fun _ => by omega)) (varsLt_padVarVec _ (fun _ => by omega)))
    (by dsimp only [M, dhSplitM]; omega)
    (fun w hw => fproves_wireToTermA_neg (by omega) w hw)
    (fun i hi => by
      have hiCA : i < C_A.gates.length := hi
      have hi' : i < mA := hi
      let outV := splitVarX (dhPrivSize k + mA) (dhPrivSize k + mB) (2 * k) ⟨dhPrivSize k + i, by omega⟩
      refine ⟨outV, by dsimp only [wireToTermA, outV]; simp only [hi', ↓reduceDIte, Bool.not_false], fun cl hcl => ?_⟩
      refine List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ?_)))
      exact mem_tseitinGatesAux_zero _ _ C_A.gates
        (fun idx' hidx =>
          have hmA_lt : idx' < mA := hidx
          ⟨splitVarX (dhPrivSize k + mA) (dhPrivSize k + mB) (2 * k) ⟨dhPrivSize k + idx', by omega⟩,
            by split; exact rfl; rename_i hnot; exact absurd hidx hnot⟩)
        i hiCA outV (by dsimp only [outV]; split; exact rfl; rename_i hnot; exact absurd hiCA hnot) hcl)
    (fun cl hcl => List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hcl))))
  have hB_raw := fderives_circuit_clauses_side cnf hΓ_sz hM hSc (dhSplitMapB k mA mB)
    (wireToTermB (nA := dhPrivSize k) (nB := dhPrivSize k) (nZ := 2 * k) (mA := mA) (mB := mB)) rfl rfl
    (fun j v hv => by
      dsimp only [dhVarMap] at hv
      split at hv
      · injection hv with hveq; subst hveq
        dsimp only [wireToTermB, tseitinTermToBForm, litToBForm, dhSplitMapB]
        by_cases hlt : j < dhPrivSize k <;>
          simp only [hlt, ↓reduceDIte, ↓reduceIte, splitVarY, splitVarZ] <;> [rfl; exact congrArg BForm.var (by omega)]
      · cases hv)
    (dhBobFormRaw k m g idx)
    (varsLt_dhPartyForm k m g idx false _ _
      (varsLt_padVarVec _ (fun _ => by omega)) (varsLt_padVarVec _ (fun _ => by omega)))
    (by dsimp only [M, dhSplitM]; omega)
    (fun w hw => fproves_wireToTermB_neg (by omega) w hw)
    (fun i hi => by
      have hiCB : i < C_B.gates.length := hi
      have hi' : i < mB := hi
      let outV := splitVarY (dhPrivSize k + mA) (dhPrivSize k + mB) (2 * k) ⟨dhPrivSize k + i, by omega⟩
      refine ⟨outV, by dsimp only [wireToTermB, outV]; simp only [hi', ↓reduceDIte, Bool.not_false], fun cl hcl => ?_⟩
      refine List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl ?_)))
      exact mem_tseitinGatesAux_zero _ _ C_B.gates
        (fun idx' hidx =>
          have hmB_lt : idx' < mB := hidx
          ⟨splitVarY (dhPrivSize k + mA) (dhPrivSize k + mB) (2 * k) ⟨dhPrivSize k + idx', by omega⟩,
            by split; exact rfl; rename_i hnot; exact absurd hidx hnot⟩)
        i hiCB outV (by dsimp only [outV]; split; exact rfl; rename_i hnot; exact absurd hiCB hnot) hcl)
    (fun cl hcl => List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hcl))))
  rw [(substVar_dhRaw_eq k m g idx mA mB).1] at hA_raw
  rw [(substVar_dhRaw_eq k m g idx mA mB).2] at hB_raw
  let A_f := aliceDHForm k m g idx (dhSplitPubX k mA mB) (dhSplitPubY k mA mB) (dhPrivRaw k)
  let B_f := bobDHForm k m g idx (dhSplitPubX k mA mB) (dhSplitPubY k mA mB) (dhSplitPrivB k mA)
  have hunsat : FProves (.neg (.and A_f B_f)) (dhProofSizeBound k) :=
    frege_proves_dh_formula_unsat hk hm2 hmk hgm hidx
      (maxSz_padVarVec (bprW k) k (fun j => (dhPrivSize k + mA) + (dhPrivSize k + mB) + j.1))
      (maxSz_padVarVec (bprW k) k (fun j => (dhPrivSize k + mA) + (dhPrivSize k + mB) + (k + j.1)))
      (dhPrivRaw k) (dhSplitPrivB k mA)
  have hunsat_d := fderives_weaken Γ hunsat
  have hAsz : A_f.bSize ≤ M := by
    have h1 : A_f.bSize ≤ 6 * (k + 1) * (barSzN (bprW k) 4 1 + 1) + 20 :=
      bSize_dhPartyForm_le true (maxSz_padVarVec (bprW k) k _) (maxSz_padVarVec (bprW k) k _) (dhPrivRaw k)
    dsimp only [M, dhSplitM, dhFormulaSizeBound]; omega
  have hBsz : B_f.bSize ≤ M := by
    have h1 : B_f.bSize ≤ 6 * (k + 1) * (barSzN (bprW k) 4 1 + 1) + 20 :=
      bSize_dhPartyForm_le false (maxSz_padVarVec (bprW k) k _) (maxSz_padVarVec (bprW k) k _) (dhSplitPrivB k mA)
    dsimp only [M, dhSplitM, dhFormulaSizeBound]; omega
  let σ : Nat → BForm := fun j => if j = 0 then A_f else B_f
  have ht_bot : FProves (.imp A_f (.imp B_f (.imp (.neg (.and A_f B_f)) .bot))) (10 ^ 10 * (M + 1)) :=
    fproves_of_small_taut 2 M σ (.imp (.var 0) (.imp (.var 1) (.imp (.neg (.and (.var 0) (.var 1))) .bot)))
      (by decide) (by decide) (fun j _ => by dsimp only [σ]; split <;> assumption)
      (varsLt_of_bool _ (by decide)) (fun v => by simp only [BForm.bEval]; cases v 0 <;> cases v 1 <;> rfl)
  have hneg := fproves_mp (fproves_ax (.axNegI Γ)) (fderives_apply3 ht_bot hA_raw hB_raw hunsat_d)
  refine hneg.mono ?_
  change _ ≤ 2 * (8 * M * (3 * S_c + 17 * ruleCost M) + S_c + 3 * ruleCost M) +
      dhProofSizeBound k + 100 * ruleCost M
  have hΓc : (cnfToBalBForm cnf).bSize ≤ M := hΓ_sz
  have hrc : 10 ^ 10 * (M + 1) + 200 * M + 200 ≤ 100 * ruleCost M := by
    dsimp only [ruleCost]; rw [Nat.mul_assoc 2 (10 ^ 10) (M + 1)]; omega
  dsimp only [BForm.bSize, FregeAxiom.formula]; omega

/-- Polynomial `TreeFregeProof` size bound for refuting `(dhSplitCNF k m g idx).toCNF`. -/
def dhTreeFregeSplitBound (k : Nat) : Nat := 3500 * (dhFregeSplitBound k + 1) ^ 3

/-- `dhTreeFregeSplitBound` satisfies `IsPolyBound`. -/
theorem isPolyBound_dhTreeFregeSplitBound : IsPolyBound dhTreeFregeSplitBound :=
  isPolyBound_mul (isPolyBound_const 3500)
    (isPolyBound_pow (isPolyBound_add isPolyBound_dhFregeSplitBound (isPolyBound_const 1)) 3)

/-- **Unconditional Polynomial-Size Tree-Like Frege Refutation of `dhSplitCNF`:**
Via Krajíček's `TreeFrege ≡_p DAGFrege` (`treeFrege_p_simulates_dagFrege`), tree-like Frege
refutes `(dhSplitCNF k m g idx).toCNF` in polynomial size `≤ dhTreeFregeSplitBound k`. -/
theorem treeFrege_proves_dh_split_poly_size {k m g idx : Nat}
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k) (hgm : g < m) (hidx : idx < k) :
    ∃ π : (treeFregeCNFSystem).Proof (dhSplitCNF k m g idx).toCNF,
      (treeFregeCNFSystem).size π ≤ dhTreeFregeSplitBound k := by
  obtain ⟨π, hπ⟩ := frege_proves_dh_split_poly_size hk hm2 hmk hgm hidx
  exact ⟨dagToTreeFrege π, Nat.le_trans (treeFrege_p_simulates_dagFrege π)
    (Nat.mul_le_mul_left 3500 (Nat.pow_le_pow_left (Nat.succ_le_succ hπ) 3))⟩

private theorem bpr_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · by_contra hgt
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : Nat.log2 b + 1 ≤ Nat.log2 a)
    have := (Nat.log2_lt (by omega : b ≠ 0)).mp (Nat.lt_succ_self _); have := Nat.log2_self_le ha; omega

private theorem bpr_log2_mul_le (a b : Nat) : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  by_cases h : a * b = 0
  · rw [h]; exact Nat.zero_le _
  · have ha : a ≠ 0 := fun h0 => h (by simp [h0]); have hb : b ≠ 0 := fun h0 => h (by simp [h0])
    by_contra hgt
    have hp1 := Nat.le_trans (Nat.pow_le_pow_right (by omega)
        (by omega : Nat.log2 a + Nat.log2 b + 2 ≤ Nat.log2 (a * b))) (Nat.log2_self_le h)
    have hmul := Nat.mul_lt_mul_of_lt_of_lt ((Nat.log2_lt ha).mp (Nat.lt_succ_self _))
      ((Nat.log2_lt hb).mp (Nat.lt_succ_self _))
    rw [← Nat.pow_add, show Nat.log2 a + 1 + (Nat.log2 b + 1) = Nat.log2 a + Nat.log2 b + 2 by omega] at hmul; omega

private theorem bpr_log2_pow_le (x : Nat) : ∀ k : Nat, Nat.log2 (x ^ k) ≤ k * (Nat.log2 x + 1)
  | 0 => by simp only [Nat.pow_zero, Nat.zero_mul]; decide
  | k + 1 => by
      rw [Nat.pow_succ', Nat.add_mul, Nat.one_mul]
      have := bpr_log2_mul_le x (x ^ k); have := bpr_log2_pow_le x k; omega

/-- **Unconditional Polynomial-Size `O(log n)`-Depth `NC¹`-Frege Refutation of `dhSplitCNF`:**
Via `logDepthFrege_p_simulates_frege`, there exist fixed uniform constants `C₁, C₂, C_sz, d_sz`
such that `(logDepthFregeCNFSystem C₁ C₂)` refutes `(dhSplitCNF k m g idx).toCNF` in polynomial
size `≤ C_sz * (k + 2) ^ d_sz` for all valid `(k, m, g, idx)`. -/
theorem nc1_frege_proves_dh_split_poly_size :
    ∃ C₁ C₂ C_sz d_sz : Nat, ∀ {k m g idx : Nat},
      1 ≤ k → 2 ≤ m → m ≤ 2 ^ k → g < m → idx < k →
      ∃ π : (logDepthFregeCNFSystem C₁ C₂).Proof (dhSplitCNF k m g idx).toCNF,
        (logDepthFregeCNFSystem C₁ C₂).size π ≤ C_sz * (k + 2) ^ d_sz := by
  obtain ⟨C_b, d_b, hpoly_b⟩ := isPolyBound_dhFregeSplitBound
  refine ⟨13 * d_b + 2, 13 * Nat.log2 (C_b + 1) + 13 * d_b + 205, 2 * 10 ^ 11 * (C_b + 1) ^ 10, 10 * d_b,
    fun {k m g idx} hk hm2 hmk hgm hidx => ?_⟩
  obtain ⟨π, hπ⟩ := frege_proves_dh_split_poly_size hk hm2 hmk hgm hidx
  obtain ⟨_, _, ⟨π₀, hπ₀_sz, hπ₀_d⟩, _⟩ := logDepthFrege_p_simulates_frege π
  let cnf := (dhSplitCNF k m g idx).toCNF
  have hπ_b : π.dagSize + 1 ≤ (C_b + 1) * (k + 2) ^ d_b := by
    have := Nat.le_trans hπ (hpoly_b k); have : 1 ≤ (k + 2) ^ d_b := Nat.pow_pos (Nat.succ_pos _)
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hsz_fin : π₀.dagSize ≤ 2 * 10 ^ 11 * (C_b + 1) ^ 10 * (k + 2) ^ (10 * d_b) := by
    have hp10 := Nat.pow_le_pow_left hπ_b 10; rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm d_b 10] at hp10
    have hmul := Nat.le_trans hπ₀_sz (Nat.mul_le_mul_left (2 * 10 ^ 11) hp10)
    rwa [← Nat.mul_assoc (2 * 10 ^ 11) ((C_b + 1) ^ 10) ((k + 2) ^ (10 * d_b))] at hmul
  have hφ_le : (BForm.neg (cnfToBalBForm cnf)).bSize ≤ π₀.dagSize := by
    have := Nat.pos_of_ne_zero (fun h => π₀.nonempty (List.eq_nil_of_length_eq_zero h))
    have h1 := π₀.line_bSize_le_dagSize (k := π₀.steps.length - 1) (by omega)
    rw [← List.getLast_eq_getElem π₀.nonempty, π₀.concl_eq] at h1; exact h1
  have hc_le : cnf.length ≤ π₀.dagSize := Nat.le_trans (cnf_length_le_cnfToBalBForm_bSize cnf)
    (Nat.le_trans (by dsimp only [BForm.bSize]; omega) hφ_le)
  have hlog_k := bpr_log2_mono (Nat.add_le_add_right (Nat.le_trans (k_le_dhSplitCNF_length k m g idx) hc_le) 2)
  have hdep_phi : (BForm.neg (cnfToBalBForm cnf)).bDepth ≤ 2 * Nat.log2 (π₀.dagSize + 2) + 6 := by
    have := bDepth_cnfToBalBForm_le cnf 3 (dhSplitCNF_width_le_3 k m g idx)
    have := bpr_log2_mono (by omega : cnf.length ≤ π₀.dagSize + 2)
    have : Nat.log2 3 = 1 := by decide
    dsimp only [BForm.bDepth]; omega
  have hlog_pi : Nat.log2 (π.dagSize + 1) ≤ d_b * Nat.log2 (π₀.dagSize + 2) + (Nat.log2 (C_b + 1) + d_b + 1) := by
    have := bpr_log2_mono hπ_b; have := bpr_log2_mul_le (C_b + 1) ((k + 2) ^ d_b)
    have h3 := bpr_log2_pow_le (k + 2) d_b; rw [Nat.mul_add, Nat.mul_one] at h3
    have := Nat.mul_le_mul_left d_b hlog_k; omega
  have h13 : 13 * Nat.log2 (π.dagSize + 1) ≤
      13 * (d_b * Nat.log2 (π₀.dagSize + 2)) + (13 * Nat.log2 (C_b + 1) + 13 * d_b + 13) := by
    have h1 := Nat.mul_le_mul_left 13 hlog_pi; rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at h1; exact h1
  have h2l : 2 * Nat.log2 (π₀.dagSize + 2) ≤ (13 * d_b + 2) * Nat.log2 (π₀.dagSize + 2) := by rw [Nat.add_mul]; omega
  have h13l : 13 * (d_b * Nat.log2 (π₀.dagSize + 2)) ≤ (13 * d_b + 2) * Nat.log2 (π₀.dagSize + 2) := by
    rw [Nat.add_mul, Nat.mul_assoc]; omega
  have hmax : max (BForm.neg (cnfToBalBForm cnf)).bDepth (13 * Nat.log2 (π.dagSize + 1) + 145) ≤
      (13 * d_b + 2) * Nat.log2 (π₀.dagSize + 2) + (13 * Nat.log2 (C_b + 1) + 13 * d_b + 165) :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  exact ⟨⟨π₀, Nat.le_trans hπ₀_d (Nat.le_trans (Nat.add_le_add_right hmax 40) (by omega))⟩, hsz_fin⟩

/-! ## Section 3: Diffie–Hellman Non-Interpolation Barrier & Feasible-Interpolation Horizon -/

/-- Shared public-key assignment `(X, Y)` over `2 * k` bits. -/
def dhPubAssign (k X Y : Nat) : Assignment (2 * k) :=
  fun v => if v.1 < k then X.testBit v.1 else Y.testBit (v.1 - k)

private theorem dhPubVal_dhPubAssign {k X Y : Nat} (isX : Bool) (hV : (if isX then X else Y) < 2 ^ k) :
    (if isX then dhPubXVal k (dhPubAssign k X Y) else dhPubYVal k (dhPubAssign k X Y)) =
      (if isX then X else Y) := by
  cases isX
  · dsimp only [dhPubYVal, dhPubAssign] at hV ⊢
    apply Nat.eq_of_testBit_eq; intro i; simp only [Bool.false_eq_true, ↓reduceIte]; rw [testBit_finNatVal]
    by_cases hi : i < k
    · simp only [hi, ↓reduceDIte, show ¬(k + i < k) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    · simp only [hi, ↓reduceDIte]
      exact (Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hV (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  · dsimp only [dhPubXVal, dhPubAssign] at hV ⊢
    apply Nat.eq_of_testBit_eq; intro i; simp only [↓reduceIte]; rw [testBit_finNatVal]
    by_cases hi : i < k
    · simp only [hi, ↓reduceDIte, ↓reduceIte]
    · simp only [hi, ↓reduceDIte]
      exact (Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hV (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- Predicate asserting that circuit `C : InterpCircuit (2 * k)` computes bit `idx` of the
Diffie–Hellman shared secret `g ^ (a * b) % m` from public keys `(g ^ a % m, g ^ b % m)`. -/
def ComputesDHBit (k m g idx : Nat) (C : InterpCircuit (2 * k)) : Prop :=
  C.WellFormed ∧ ∀ a b : Nat, a < 2 ^ k → b < 2 ^ k →
    C.eval (dhPubAssign k ((g ^ a) % m) ((g ^ b) % m)) = ((g ^ (a * b)) % m).testBit idx

/-- Polynomial-size Boolean circuit family (`P/poly`) computing every bit `idx < k` of the
Diffie–Hellman shared secret `g ^ (a * b) % m` from `(g ^ a % m, g ^ b % m)`. -/
def DiffieHellmanBitComputableInPPoly : Prop := ∃ C_sz d_sz : Nat, ∀ {k m g idx : Nat},
  1 ≤ k → 2 ≤ m → m ≤ 2 ^ k → g < m → idx < k →
  ∃ C : InterpCircuit (2 * k), ComputesDHBit k m g idx C ∧ C.size ≤ C_sz * (k + 2) ^ d_sz

/-- **Diffie–Hellman Bit Hardness Assumption:** No polynomial-size circuit family (`P/poly`)
computes every bit of `g ^ (a * b) % m` from `(g ^ a % m, g ^ b % m)`. -/
def DiffieHellmanBitHardness : Prop := ¬ DiffieHellmanBitComputableInPPoly

private def negateCircuitOutput {n : Nat} (I : InterpCircuit n) : InterpCircuit n :=
  ⟨I.gates ++ [.not I.output], .gate I.gates.length⟩

private theorem negateCircuitOutput_spec {n : Nat} (I : InterpCircuit n) (hWF : I.WellFormed) :
    (negateCircuitOutput I).WellFormed ∧ (negateCircuitOutput I).size = I.size + 1 ∧
    ∀ z : Assignment n, (negateCircuitOutput I).eval z = !(I.eval z) := by
  refine ⟨⟨by
      dsimp only [negateCircuitOutput, InterpWire.valid]
      rw [List.length_append, List.length_singleton]; exact decide_eq_true (Nat.lt_succ_self _),
    fun i hi => by
      dsimp only [negateCircuitOutput] at hi ⊢; simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < I.gates.length
      · rw [List.getElem_append_left hlt]; exact hWF.2 i hlt
      · have heq : i = I.gates.length := by omega
        subst heq
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]; exact hWF.1⟩,
    by dsimp only [negateCircuitOutput, InterpCircuit.size]; rw [List.length_append, List.length_singleton],
    fun z => by
      dsimp only [negateCircuitOutput, InterpCircuit.eval, InterpWire.eval]
      rw [evalInterpGates_snoc_getD z I.gates (.not I.output)]; rfl⟩

/-- Generic bridge: polynomial-size `S`-refutations of `dhSplitCNF` together with polynomial
feasible interpolation for `S` imply `DiffieHellmanBitComputableInPPoly`. -/
theorem dh_poly_refutation_and_interpolation_breaks_dh (S : CNFProofSystem) (C_r d_r : Nat)
    (hRef : ∀ {k m g idx : Nat}, 1 ≤ k → 2 ≤ m → m ≤ 2 ^ k → g < m → idx < k →
      ∃ π : S.Proof (dhSplitCNF k m g idx).toCNF, S.size π ≤ C_r * (k + 2) ^ d_r)
    (hInterp : AdmitsPolyFeasibleInterpolation S) : DiffieHellmanBitComputableInPPoly := by
  obtain ⟨c, d_i, hInt⟩ := hInterp
  refine ⟨c * (C_r + 1) ^ d_i + 1, d_r * d_i, fun {k m g idx} hk hm2 hmk hgm hidx => ?_⟩
  obtain ⟨π, hπ⟩ := hRef hk hm2 hmk hgm hidx
  obtain ⟨I, hWF, hIsz, hIA, hIB⟩ := hInt (dhSplitCNF k m g idx) π
  obtain ⟨hNWF, hNsz, hNeval⟩ := negateCircuitOutput_spec I hWF
  refine ⟨negateCircuitOutput I, ⟨hNWF, fun a b ha hb => ?_⟩, ?_⟩
  · let X := (g ^ a) % m; let Y := (g ^ b) % m
    have hX_lt := Nat.mod_lt (g ^ a) (by omega : 0 < m); have hY_lt := Nat.mod_lt (g ^ b) (by omega : 0 < m)
    let z := dhPubAssign k X Y
    have hzX : dhPubXVal k z = X := dhPubVal_dhPubAssign true (Nat.lt_of_lt_of_le hX_lt hmk)
    have hzY : dhPubYVal k z = Y := dhPubVal_dhPubAssign false (Nat.lt_of_lt_of_le hY_lt hmk)
    have hchar := dh_split_characterization hk hm2 hmk hgm hidx z
    have heqA : (dhPubYVal k z ^ a) % m = (g ^ (a * b)) % m := by
      rw [hzY, ← Nat.pow_mod, ← Nat.pow_mul, Nat.mul_comm b a]
    have heqB : (dhPubXVal k z ^ b) % m = (g ^ (a * b)) % m := by rw [hzX, ← Nat.pow_mod, ← Nat.pow_mul]
    rw [hNeval z]
    cases hbit : ((g ^ (a * b)) % m).testBit idx
    · rw [hIB z (hchar.2.mpr ⟨hzY ▸ hY_lt, hzX ▸ hX_lt, b, hb, hzY ▸ rfl, heqB.symm ▸ hbit⟩)]; rfl
    · rw [hIA z (hchar.1.mpr ⟨hzX ▸ hX_lt, hzY ▸ hY_lt, a, ha, hzX ▸ rfl, heqA.symm ▸ hbit⟩)]; rfl
  · have hs1 : S.size π + 1 ≤ (C_r + 1) * (k + 2) ^ d_r := by
      have hp : 1 ≤ (k + 2) ^ d_r := Nat.pow_pos (Nat.succ_pos _); rw [Nat.add_mul, Nat.one_mul]; omega
    have hpow := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hs1 d_i)
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc] at hpow
    have hk_pow : 1 ≤ (k + 2) ^ (d_r * d_i) := Nat.pow_pos (Nat.succ_pos _)
    have hsum : c * (C_r + 1) ^ d_i * (k + 2) ^ (d_r * d_i) + 1 ≤
        (c * (C_r + 1) ^ d_i + 1) * (k + 2) ^ (d_r * d_i) := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.le_trans (Nat.le_trans (by omega : (negateCircuitOutput I).size ≤ I.size + 1)
      (Nat.succ_le_succ (Nat.le_trans hIsz hpow))) hsum

/-- **Theorem 2a (Bonet–Pitassi–Raz 2000 — Unrestricted DAG Frege Barrier):**
If unrestricted DAG Frege admits polynomial feasible interpolation, then every bit of the
Diffie–Hellman shared secret is computable in `P/poly`. Equivalently, under
`DiffieHellmanBitHardness`, `dagFregeCNFSystem` does not admit polynomial feasible interpolation. -/
theorem bonet_pitassi_raz_frege_non_interpolation_barrier :
    (AdmitsPolyFeasibleInterpolation dagFregeCNFSystem → DiffieHellmanBitComputableInPPoly) ∧
    (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation dagFregeCNFSystem) := by
  obtain ⟨C_r, d_r, hpoly⟩ := isPolyBound_dhFregeSplitBound
  have h1 : AdmitsPolyFeasibleInterpolation dagFregeCNFSystem → DiffieHellmanBitComputableInPPoly := fun hInt =>
    dh_poly_refutation_and_interpolation_breaks_dh dagFregeCNFSystem C_r d_r (fun hk hm2 hmk hgm hidx =>
      let ⟨π, hπ⟩ := frege_proves_dh_split_poly_size hk hm2 hmk hgm hidx; ⟨π, Nat.le_trans hπ (hpoly _)⟩) hInt
  exact ⟨h1, fun hHard hInt => hHard (h1 hInt)⟩

/-- **Theorem 2b (Bonet–Pitassi–Raz 2000 — Tree-Like Frege Barrier):**
If tree-like Frege admits polynomial feasible interpolation, then every bit of the
Diffie–Hellman shared secret is computable in `P/poly`. -/
theorem bonet_pitassi_raz_treeFrege_non_interpolation_barrier :
    (AdmitsPolyFeasibleInterpolation treeFregeCNFSystem → DiffieHellmanBitComputableInPPoly) ∧
    (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation treeFregeCNFSystem) := by
  obtain ⟨C_r, d_r, hpoly⟩ := isPolyBound_dhTreeFregeSplitBound
  have h1 : AdmitsPolyFeasibleInterpolation treeFregeCNFSystem → DiffieHellmanBitComputableInPPoly := fun hInt =>
    dh_poly_refutation_and_interpolation_breaks_dh treeFregeCNFSystem C_r d_r (fun hk hm2 hmk hgm hidx =>
      let ⟨π, hπ⟩ := treeFrege_proves_dh_split_poly_size hk hm2 hmk hgm hidx; ⟨π, Nat.le_trans hπ (hpoly _)⟩) hInt
  exact ⟨h1, fun hHard hInt => hHard (h1 hInt)⟩

/-- **Theorem 2c (Bonet–Pitassi–Raz 2000 — `O(log n)`-Depth `NC¹`-Frege Barrier):**
There exist fixed constants `C₁, C₂` such that `(logDepthFregeCNFSystem C₁ C₂)` refutes
`dhSplitCNF` in polynomial size, and therefore feasible interpolation for `O(log n)`-depth
`NC¹`-Frege breaks Diffie–Hellman bit security in `P/poly`. -/
theorem bonet_pitassi_raz_nc1_frege_non_interpolation_barrier :
    ∃ C₁ C₂ C_sz d_sz : Nat,
      (∀ {k m g idx : Nat}, 1 ≤ k → 2 ≤ m → m ≤ 2 ^ k → g < m → idx < k →
        ∃ π : (logDepthFregeCNFSystem C₁ C₂).Proof (dhSplitCNF k m g idx).toCNF,
          (logDepthFregeCNFSystem C₁ C₂).size π ≤ C_sz * (k + 2) ^ d_sz) ∧
      (AdmitsPolyFeasibleInterpolation (logDepthFregeCNFSystem C₁ C₂) → DiffieHellmanBitComputableInPPoly) ∧
      (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation (logDepthFregeCNFSystem C₁ C₂)) := by
  obtain ⟨C₁, C₂, C_sz, d_sz, href⟩ := nc1_frege_proves_dh_split_poly_size
  have h1 := fun hInt => dh_poly_refutation_and_interpolation_breaks_dh
    (logDepthFregeCNFSystem C₁ C₂) C_sz d_sz (fun hk hm2 hmk hgm hidx => href hk hm2 hmk hgm hidx) hInt
  exact ⟨C₁, C₂, C_sz, d_sz, href, h1, fun hHard hInt => hHard (h1 hInt)⟩

/-- **Theorem 3 (Feasible-Interpolation Horizon Grand Synthesis):**
Unifies the positive feasible-interpolation regime against the cryptographic non-interpolation
barriers across proof complexity:
1. **Positive Boolean Feasible Interpolation (`DAGRes`):** `dagRes_admits_feasible_interpolation`;
2. **Positive Monotone Real Feasible Interpolation (`Cutting Planes`):**
   `cp_extracts_monotone_real_interpolant`;
3. **Unconditional Diffie–Hellman Split Characterization, Unsatisfiability, and Polynomial-Size
   Refutations** in `DAGFrege`, `TreeFrege`, and `O(log n)`-depth `NC¹`-Frege;
4. **Bonet–Pitassi–Raz (`2000`) / Krajíček–Pudlák (`1998`) Barrier:** `DiffieHellmanBitHardness`
   rules out polynomial feasible interpolation for `NC¹`-Frege, `TreeFrege`, and `DAGFrege`;
5. **Extended Frege / TFNP Canonical Pair Barrier:** `wrp_ef_tfnp_concrete_canon_pair_theorem`. -/
theorem feasible_interpolation_horizon_grand_synthesis :
    AdmitsFeasibleInterpolation dagResSystem 3 1 ∧
    (∀ {nA nB nZ : Nat} (S : SplitCNF nA nB nZ), S.zPosOnlyInA → ∀ π : CPProof S.toCNF,
      let I := PudlakRealMonotoneCore.extractCPRealInterpolant S π
      I.WellFormed ∧ I.size ≤ max 1 (PudlakRealMonotoneCore.maxZLiterals S.clausesA) * π.size + 1 ∧
      PudlakRealMonotoneCore.SeparatesMRC I
        (fun z => ∃ x : Assignment nA, S.evalA x z = true)
        (fun z => ∃ y : Assignment nB, S.evalB y z = true)) ∧
    (∀ {k m g idx : Nat}, 1 ≤ k → 2 ≤ m → m ≤ 2 ^ k → g < m → idx < k →
      (dhSplitCNF k m g idx).toCNF.Unsatisfiable ∧
      FProves (.neg (cnfToBalBForm (dhSplitCNF k m g idx).toCNF)) (dhFregeSplitBound k) ∧
      (∃ π : (treeFregeCNFSystem).Proof (dhSplitCNF k m g idx).toCNF,
        (treeFregeCNFSystem).size π ≤ dhTreeFregeSplitBound k)) ∧
    (∃ C₁ C₂ : Nat,
      (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation (logDepthFregeCNFSystem C₁ C₂)) ∧
      (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation treeFregeCNFSystem) ∧
      (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation dagFregeCNFSystem)) ∧
    (Nonempty (PNP.ExtendedFregeTFNPWitnessing.IsCanonicalPairForEFTFNP
        PNP.ExtendedFregeTFNPWitnessing.wrpCircuitTFNP
        (PNP.EFTFNPCanonicalPair.concreteEFTFNPCanonPair PNP.ExtendedFregeTFNPWitnessing.wrpCircuitTFNP)) ∧
      (AdmitsPolyFeasibleInterpolation
        (PNP.ExtendedFregeTFNPWitnessing.efTFNPSystem PNP.ExtendedFregeTFNPWitnessing.wrpCircuitTFNP) ↔
        PNP.ExtendedFregeTFNPWitnessing.PolySeparableDisjointPair
          (PNP.EFTFNPCanonicalPair.concreteEFTFNPCanonPair PNP.ExtendedFregeTFNPWitnessing.wrpCircuitTFNP))) := by
  obtain ⟨C₁, C₂, _, _, _, _, hnc1_hard⟩ := bonet_pitassi_raz_nc1_frege_non_interpolation_barrier
  have hcanon := PNP.EFTFNPCanonicalPair.wrp_ef_tfnp_concrete_canon_pair_theorem
  exact ⟨dagRes_admits_feasible_interpolation, fun S hpos π =>
      PudlakRealMonotoneCore.cp_extracts_monotone_real_interpolant S hpos π,
    fun hk hm2 hmk hgm hidx => ⟨dh_split_unsat hk hm2 hmk hgm hidx,
      frege_proves_dh_split_poly_size hk hm2 hmk hgm hidx, treeFrege_proves_dh_split_poly_size hk hm2 hmk hgm hidx⟩,
    ⟨C₁, C₂, hnc1_hard, bonet_pitassi_raz_treeFrege_non_interpolation_barrier.2,
      bonet_pitassi_raz_frege_non_interpolation_barrier.2⟩, ⟨hcanon.1, hcanon.2.1⟩⟩

end PNP.BonetPitassiRazFregeBarrier