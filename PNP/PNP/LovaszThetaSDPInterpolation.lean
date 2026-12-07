/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DashLSPlusSDPInterpolation

/-!
# Dash (2002 / 2005) `LS`/`LS₊` Monotone LP/SDP Interpolation & Lovász `ϑ` Separation

This module establishes the monotone LP/SDP feasible interpolation and Lovász `ϑ` separation
horizon for unrestricted low-round Lovász–Schrijver (`LS`) and semidefinite `LS₊` refutations:

1. **Constructive Rational Monotone LP & SDP Circuits:**
   - Defines `MonotoneLPCircuit nZ` (linear feasibility over auxiliary rational variables with
     non-negative input coefficients) and `MonotoneSDPCircuit nZ` (symmetric positive
     semidefinite matrix feasibility via `IsRatSOSPSD` with linear constraints and non-negative
     input coefficients), proving exact monotonicity (`MonotoneLPCircuit.monotone`,
     `MonotoneSDPCircuit.monotone`).

2. **Dash's Product-Matrix Gluing (`LS` and `LS₊`):**
   - Defines `(X, Z)`-block moment protection `SplitAZProtected S W z`, proves that every
     `x ∈ Sat(A(·, z))` induces a valid PSD witness `prodMomentMat_splitAZProtected`, and
     constructs the glued `(1 + nA + nB + nZ)` moment matrix `gluedMat W y` via a pullback
     factorization `quadForm_pullback_eq` giving `gluedMat_psd` in one line.
   - Proves `ls_product_matrix_gluing` (`SplitAZProtected S W z` + `S.evalB y z = true` under
     `SplitCNF.zNegOnlyInB S` ⇒ `LSPolytope 1 (cnfToPolySystem S.toCNF)`) and
     `lsPlus_product_matrix_gluing` (with `IsRatSOSPSD W` ⇒ `LSPlusMatPolytope 1`).

3. **Unrestricted `0`- and `1`-Round `LS`/`LS₊` Monotone LP/SDP Feasible Interpolation:**
   - Proves polytope soundness for dynamic linear `LSProof` (`lsProof_sound_lsPolytope`) and
     linear `LSDAGProof` (`lsDAGProof_sound_lsPolytope`) against `LSPolytope r`.
   - Extracts polynomial-size `MonotoneLPCircuit` interpolants for unrestricted `0`- and
     `1`-round `LS` proofs (`ls_round0_to_mlp_interpolant`, `ls_round1_to_mlp_interpolant`,
     `lsDAG_round1_to_mlp_interpolant`) and polynomial-size `MonotoneSDPCircuit` interpolants
     for unrestricted `1`-round `LS₊` proofs (`lsPlus_round1_to_msdp_interpolant`,
     `lsPlusDAG_round1_to_msdp_interpolant`).

4. **Explicit `O(n²)` Lovász `ϑ` `MonotoneSDPCircuit` & `MonotoneRealCircuit` Barrier:**
   - Constructs `lovaszThetaMSDP n k : MonotoneSDPCircuit (n * n)` of size `≤ 3n² + 4n + 4`,
     proves exact separation of `k`-cliques from `(k - 1)`-colorings
     (`lovaszThetaMSDP_separates_clique_coloring`), and pairs it with Pudlák's `2^{Ω(n^{1/8})}`
     `MonotoneRealCircuit` lower bound (`lsPlus_msdp_vs_monotone_real_separation`).

## Verified Literature Venues

- **László Lovász & Alexander Schrijver (1991):** *Cones of matrices and set-functions and 0-1
  optimization*, *SIAM Journal on Optimization* 1(2):166–190, 1991.
- **Pavel Pudlák (1999):** *On the complexity of the propositional calculus*, in *Sets and Proofs*
  (London Mathematical Society Lecture Note Series 258), Cambridge University Press, 1999,
  pp. 197–218.
- **Sanjeeb Dash (2002 / 2005):** *An exponential lower bound on the length of some classes of
  branch-and-cut proofs*, *IPCO 2002* / *Mathematics of Operations Research* 30(3):678–700, 2005,
  `doi:10.1287/moor.1050.0151`.
- **Sanjeeb Dash (2010):** *Exponential lower bounds for cutting-plane proofs on restricted
  branching rules*, *Operations Research Letters* 38(2):109–114, 2010.
-/

namespace PNP.LovaszThetaSDPInterpolation

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.MonotoneKWAndRazborovBarrier
open PNP.PudlakRealMonotoneCore
open PNP.MonotoneUnsatCertificateCore
open PNP.PudlakCuttingPlanesLowerBound
open PNP.CuttingPlanesRealInterpolationCore
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons)
open PNP.SheraliAdamsCore (LSProof LSStep LSLine lsRun lsStepsValid lsRun_length
  MLPoly Monomial clauseAxDeg litPoly_eval clausePoly_eval_eq)
open PNP.ChvatalGomoryRankCore (PolySystem InUnitCube FracSol IntSol cpHoldsQ cpLhsQ
  cnfToPolySystem assignToRat assignToRat_inUnitCube)
open PNP.SumOfSquaresCoreAndDuality
open PNP.LSAndLSPlusDAGProofCore
open PNP.LovaszSchrijverPSDCore
open PNP.LSPlusProtectionAndPHPLowerBound
open PNP.CliqueCardinalityLSPlusSeparation
open PNP.LSPlusSemidefiniteCore
open PNP.PudlakDashLSFeasibleInterpolation
open PNP.DashLSPlusSDPInterpolation
open PNP.SoSAndSheraliAdamsAtlas (qmlPoly_equiv_of_forall_eval)

section LovaszThetaSDP

/-! ## Local Rational Sum Utilities -/

private theorem qSum_nil_s {α : Type} (f : α → ℚ) : qSum [] f = 0 := rfl
private theorem qSum_cons_s {α : Type} (x : α) (xs : List α) (f : α → ℚ) :
    qSum (x :: xs) f = f x + qSum xs f := rfl
private theorem qSum_congr_s {α : Type} {xs : List α} {f g : α → ℚ}
    (h : ∀ x ∈ xs, f x = g x) : qSum xs f = qSum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [qSum_cons_s, qSum_cons_s, h x List.mem_cons_self,
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
private theorem qSum_add_s {α : Type} (xs : List α) (f g : α → ℚ) :
    qSum xs (fun x => f x + g x) = qSum xs f + qSum xs g := by
  induction xs with
  | nil => simp [qSum_nil_s]
  | cons x xs ih => simp only [qSum_cons_s, ih]; ring
private theorem qSum_mul_left_s {α : Type} (c : ℚ) (xs : List α) (f : α → ℚ) :
    qSum xs (fun x => c * f x) = c * qSum xs f := by
  induction xs with
  | nil => simp [qSum_nil_s]
  | cons x xs ih => simp only [qSum_cons_s, ih]; ring
private theorem qSum_zero_s {α : Type} {xs : List α} {f : α → ℚ}
    (h : ∀ x ∈ xs, f x = 0) : qSum xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [qSum_cons_s, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),
        add_zero]
private theorem qSum_le_s {α : Type} {xs : List α} {f g : α → ℚ}
    (h : ∀ x ∈ xs, f x ≤ g x) : qSum xs f ≤ qSum xs g := by
  induction xs with
  | nil => exact le_refl 0
  | cons x xs ih =>
      rw [qSum_cons_s, qSum_cons_s]
      exact add_le_add (h x List.mem_cons_self)
        (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))
private theorem qSum_nonneg_s {α : Type} {xs : List α} {f : α → ℚ}
    (hf : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ qSum xs f := by
  induction xs with
  | nil => exact le_refl 0
  | cons x xs ih =>
      rw [qSum_cons_s]
      exact add_nonneg (hf x List.mem_cons_self)
        (ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)))
private theorem qSum_swap_s {α β : Type} (xs : List α) (ys : List β) (f : α → β → ℚ) :
    qSum xs (fun x => qSum ys (fun y => f x y)) =
      qSum ys (fun y => qSum xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [qSum_zero_s]
  | cons x xs ih => simp only [qSum_cons_s, ih, qSum_add_s]
private theorem qSum_ite_eq_nodup_s {α : Type} [DecidableEq α] (target : α) (val : ℚ) :
    ∀ {xs : List α}, xs.Nodup → target ∈ xs →
      qSum xs (fun x => if x = target then val else 0) = val
  | [], _, h => absurd h List.not_mem_nil
  | x :: xs, hnd, hmem => by
      obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
      rw [qSum_cons_s]
      rcases List.mem_cons.mp hmem with hxt | hmem'
      · subst hxt
        have hz : qSum xs (fun y => if y = target then val else 0) = 0 :=
          qSum_zero_s fun y hy => by
            have hne : y ≠ target := fun h => hx (h ▸ hy)
            simp [hne]
        simp [hz]
      · have hne : x ≠ target := fun h => hx (h ▸ hmem')
        simp [hne, qSum_ite_eq_nodup_s target val hnd' hmem']
private theorem qSum_ite_mul_finRange_s {n : Nat} (i : Fin n) (c : ℚ) (f : Fin n → ℚ) :
    qSum (List.finRange n) (fun p => (if p = i then c else 0) * f p) = c * f i := by
  have h : qSum (List.finRange n) (fun p => (if p = i then c else 0) * f p) =
      qSum (List.finRange n) (fun p => if p = i then c * f i else 0) :=
    qSum_congr_s fun p _ => by by_cases hp : p = i <;> simp [hp]
  rw [h, qSum_ite_eq_nodup_s i _ (List.nodup_finRange n) (List.mem_finRange i)]
private theorem qSum_eq_saRatSum {α : Type} (xs : List α) (f : α → ℚ) :
    qSum xs f = SheraliAdamsCore.ratSum xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [qSum_cons_s, SheraliAdamsCore.ratSum, ih]
private theorem qSum_eq_cgRatSum {α : Type} (xs : List α) (f : α → ℚ) :
    qSum xs f = ChvatalGomoryRankCore.ratSum xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [ChvatalGomoryRankCore.ratSum] at ih ⊢
      rw [qSum_cons_s, List.foldr_cons, ih]
private theorem qSum_finRange_succ_s {m : Nat} (f : Fin (m + 1) → ℚ) :
    qSum (List.finRange (m + 1)) f = f 0 + qSum (List.finRange m) (fun i => f i.succ) := by
  rw [List.finRange_succ, qSum_cons_s]
  congr 1
  generalize List.finRange m = xs
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [List.map_cons, qSum_cons_s, ih]
private theorem qSum_finRange_const_s (m : Nat) (c : ℚ) :
    qSum (List.finRange m) (fun _ => c) = (m : ℚ) * c := by
  induction m with
  | zero => simp [qSum_nil_s]
  | succ m ih =>
      rw [qSum_finRange_succ_s, ih]
      push_cast; ring
private theorem qSum_finRange_eq_sum_s {m : Nat} (f : Fin m → ℚ) :
    qSum (List.finRange m) f = ∑ i : Fin m, f i := by
  induction m with
  | zero => simp [qSum_nil_s]
  | succ m ih =>
      rw [qSum_finRange_succ_s, Fin.sum_univ_succ, ih]
private theorem qSum_finRange_add_s {m k : Nat} (f : Fin (m + k) → ℚ) :
    qSum (List.finRange (m + k)) f =
      qSum (List.finRange m) (fun i => f ⟨i.val, by omega⟩) +
      qSum (List.finRange k) (fun j => f ⟨m + j.val, by omega⟩) := by
  rw [qSum_finRange_eq_sum_s, qSum_finRange_eq_sum_s, qSum_finRange_eq_sum_s, Fin.sum_univ_add]
  rfl
private theorem boolToRat_mono_s {b₁ b₂ : Bool} (h : b₁ = true → b₂ = true) :
    boolToRat b₁ ≤ boolToRat b₂ := by
  cases b₁ with
  | false => cases b₂ <;> norm_num [boolToRat]
  | true => rw [h rfl]
private theorem boolToRat_eq_assignToRat {n : Nat} (a : Assignment n) (i : Fin n) :
    boolToRat (a i) = assignToRat a i := rfl

/-! ## Section 1: Constructive Rational Monotone LP and SDP Circuits -/

/-- A single linear inequality `rhs ≤ ∑ wCoeff_i w_i + ∑ zCoeff_k z_k` with monotone (`≥ 0`)
input coefficients `zCoeff_k`. -/
structure MonotoneLPConstraint (numVars nZ : Nat) where
  -- Coefficients on auxiliary rational variables `w : Fin numVars → ℚ`.
  wCoeff : Fin numVars → ℚ
  -- Non-negative coefficients on Boolean inputs `z : Assignment nZ`.
  zCoeff : Fin nZ → ℚ
  -- Monotonicity certificate `0 ≤ zCoeff k` for every input coordinate `k`.
  zCoeff_nonneg : ∀ k : Fin nZ, 0 ≤ zCoeff k
  -- Right-hand-side lower bound `rhs`.
  rhs : ℚ

/-- Satisfaction of a `MonotoneLPConstraint` by `(w, z)`. -/
def MonotoneLPConstraint.Holds {numVars nZ : Nat} (c : MonotoneLPConstraint numVars nZ)
    (w : Fin numVars → ℚ) (z : Assignment nZ) : Prop :=
  c.rhs ≤
    qSum (List.finRange numVars) (fun i => c.wCoeff i * w i) +
    qSum (List.finRange nZ) (fun k => c.zCoeff k * boolToRat (z k))

/-- Constructive rational monotone linear-programming feasibility circuit on `nZ` Boolean inputs. -/
structure MonotoneLPCircuit (nZ : Nat) where
  -- Number of auxiliary rational variables.
  numVars : Nat
  -- Finite list of monotone linear constraints.
  constraints : List (MonotoneLPConstraint numVars nZ)

/-- Structural size `numVars + constraints.length` of a `MonotoneLPCircuit`. -/
def MonotoneLPCircuit.size {nZ : Nat} (C : MonotoneLPCircuit nZ) : Nat :=
  C.numVars + C.constraints.length

/-- Acceptance predicate of `MonotoneLPCircuit`: existence of a rational feasible witness `w`. -/
def MonotoneLPCircuit.Accepts {nZ : Nat} (C : MonotoneLPCircuit nZ) (z : Assignment nZ) : Prop :=
  ∃ w : Fin C.numVars → ℚ, ∀ c ∈ C.constraints, c.Holds w z

/-- Monotonicity of `MonotoneLPCircuit`: raising Boolean inputs preserves LP feasibility. -/
theorem MonotoneLPCircuit.monotone {nZ : Nat} (C : MonotoneLPCircuit nZ)
    {z₁ z₂ : Assignment nZ} (hle : ∀ k : Fin nZ, z₁ k = true → z₂ k = true)
    (hacc : C.Accepts z₁) : C.Accepts z₂ := by
  obtain ⟨w, hw⟩ := hacc
  refine ⟨w, fun c hc => ?_⟩
  have h1 := hw c hc
  dsimp only [MonotoneLPConstraint.Holds] at h1 ⊢
  have hmono : qSum (List.finRange nZ) (fun k => c.zCoeff k * boolToRat (z₁ k)) ≤
      qSum (List.finRange nZ) (fun k => c.zCoeff k * boolToRat (z₂ k)) :=
    qSum_le_s fun k _ => mul_le_mul_of_nonneg_left (boolToRat_mono_s (hle k)) (c.zCoeff_nonneg k)
  linarith

/-- Separation of positive set `P` from negative set `Q` by a `MonotoneLPCircuit`. -/
def SeparatesMLP {nZ : Nat} (C : MonotoneLPCircuit nZ)
    (P Q : Assignment nZ → Prop) : Prop :=
  (∀ z, P z → C.Accepts z) ∧ (∀ z, Q z → ¬ C.Accepts z)

/-- A single linear matrix inequality `rhs ≤ ∑_{a, b} mCoeff a b * M a b + ∑_k zCoeff k * z_k`
with monotone (`≥ 0`) input coefficients `zCoeff k`. -/
structure MonotoneSDPConstraint (matDim nZ : Nat) where
  -- Coefficients on entries of the symmetric PSD matrix `M : Fin matDim → Fin matDim → ℚ`.
  mCoeff : Fin matDim → Fin matDim → ℚ
  -- Non-negative coefficients on Boolean inputs `z : Assignment nZ`.
  zCoeff : Fin nZ → ℚ
  -- Monotonicity certificate `0 ≤ zCoeff k`.
  zCoeff_nonneg : ∀ k : Fin nZ, 0 ≤ zCoeff k
  -- Right-hand-side lower bound `rhs`.
  rhs : ℚ

/-- Satisfaction of a `MonotoneSDPConstraint` by matrix `M` and Boolean input `z`. -/
def MonotoneSDPConstraint.Holds {matDim nZ : Nat} (c : MonotoneSDPConstraint matDim nZ)
    (M : Fin matDim → Fin matDim → ℚ) (z : Assignment nZ) : Prop :=
  c.rhs ≤
    qSum (List.finRange matDim) (fun a =>
      qSum (List.finRange matDim) (fun b => c.mCoeff a b * M a b)) +
    qSum (List.finRange nZ) (fun k => c.zCoeff k * boolToRat (z k))

/-- Constructive rational monotone semidefinite-programming feasibility circuit on `nZ` inputs. -/
structure MonotoneSDPCircuit (nZ : Nat) where
  -- Matrix dimension `matDim` of the symmetric PSD witness `M`.
  matDim : Nat
  -- Finite list of monotone linear matrix constraints.
  constraints : List (MonotoneSDPConstraint matDim nZ)

/-- Structural size `matDim * matDim + constraints.length` of a `MonotoneSDPCircuit`. -/
def MonotoneSDPCircuit.size {nZ : Nat} (C : MonotoneSDPCircuit nZ) : Nat :=
  C.matDim * C.matDim + C.constraints.length

/-- Acceptance predicate of `MonotoneSDPCircuit`: existence of a symmetric `IsRatSOSPSD` matrix
satisfying every linear constraint. -/
def MonotoneSDPCircuit.Accepts {nZ : Nat} (C : MonotoneSDPCircuit nZ) (z : Assignment nZ) : Prop :=
  ∃ M : Fin C.matDim → Fin C.matDim → ℚ,
    (∀ a b : Fin C.matDim, M a b = M b a) ∧
    IsRatSOSPSD M ∧
    ∀ c ∈ C.constraints, c.Holds M z

/-- Monotonicity of `MonotoneSDPCircuit`: raising Boolean inputs preserves SDP feasibility. -/
theorem MonotoneSDPCircuit.monotone {nZ : Nat} (C : MonotoneSDPCircuit nZ)
    {z₁ z₂ : Assignment nZ} (hle : ∀ k : Fin nZ, z₁ k = true → z₂ k = true)
    (hacc : C.Accepts z₁) : C.Accepts z₂ := by
  obtain ⟨M, hsym, hpsd, hM⟩ := hacc
  refine ⟨M, hsym, hpsd, fun c hc => ?_⟩
  have h1 := hM c hc
  dsimp only [MonotoneSDPConstraint.Holds] at h1 ⊢
  have hmono : qSum (List.finRange nZ) (fun k => c.zCoeff k * boolToRat (z₁ k)) ≤
      qSum (List.finRange nZ) (fun k => c.zCoeff k * boolToRat (z₂ k)) :=
    qSum_le_s fun k _ => mul_le_mul_of_nonneg_left (boolToRat_mono_s (hle k)) (c.zCoeff_nonneg k)
  linarith

/-- Separation of positive set `P` from negative set `Q` by a `MonotoneSDPCircuit`. -/
def SeparatesMSDP {nZ : Nat} (C : MonotoneSDPCircuit nZ)
    (P Q : Assignment nZ → Prop) : Prop :=
  (∀ z, P z → C.Accepts z) ∧ (∀ z, Q z → ¬ C.Accepts z)

private def sdpConstraintToLP {m nZ : Nat} (c : MonotoneSDPConstraint m nZ) :
    MonotoneLPConstraint (m * m) nZ where
  wCoeff := fun idx =>
    if hm : 0 < m then
      c.mCoeff ⟨idx.val / m, Nat.div_lt_of_lt_mul idx.isLt⟩
        ⟨idx.val % m, Nat.mod_lt idx.val hm⟩
    else 0
  zCoeff := c.zCoeff
  zCoeff_nonneg := c.zCoeff_nonneg
  rhs := c.rhs

private theorem qSum_finRange_mul_s {m k : Nat} (f : Fin (m * k) → ℚ) :
    qSum (List.finRange (m * k)) f =
      qSum (List.finRange m) (fun a =>
        qSum (List.finRange k) (fun b =>
          f ⟨a.val * k + b.val, by
            have h1 : a.val * k + b.val < (a.val + 1) * k := by
              rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left b.isLt _
            exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right k a.isLt)⟩)) := by
  induction m with
  | zero =>
      have h0 : 0 * k = 0 := Nat.zero_mul k
      rw [qSum_finRange_eq_sum_s]
      exact Finset.sum_eq_zero fun i _ => Fin.elim0 (h0 ▸ i)
  | succ m ih =>
      have hmul : (m + 1) * k = k + m * k := by ring
      let g : Fin (k + m * k) → ℚ := fun i => f (finCongr hmul.symm i)
      have heq : qSum (List.finRange ((m + 1) * k)) f = qSum (List.finRange (k + m * k)) g := by
        rw [qSum_finRange_eq_sum_s, qSum_finRange_eq_sum_s]
        refine Finset.sum_equiv (finCongr hmul) (fun _ => by simp) fun i _ => ?_
        dsimp only [g]; congr 1
      rw [heq, qSum_finRange_add_s, qSum_finRange_succ_s]
      congr 1
      · refine qSum_congr_s fun b _ => ?_; dsimp only [g]; congr 1; apply Fin.ext; simp
      · have ih' := ih (fun i => g ⟨k + i.val, by omega⟩)
        rw [ih']
        refine qSum_congr_s fun a _ => qSum_congr_s fun b _ => ?_
        dsimp only [g]; congr 1; apply Fin.ext; simp; ring

private theorem sdpConstraintToLP_holds_iff {m nZ : Nat} (c : MonotoneSDPConstraint m nZ)
    (M : Fin m → Fin m → ℚ) (z : Assignment nZ) :
    (sdpConstraintToLP c).Holds
        (fun idx => if hm : 0 < m then
          M ⟨idx.val / m, Nat.div_lt_of_lt_mul idx.isLt⟩
            ⟨idx.val % m, Nat.mod_lt idx.val hm⟩ else 0) z ↔
      c.Holds M z := by
  dsimp only [MonotoneLPConstraint.Holds, MonotoneSDPConstraint.Holds, sdpConstraintToLP]
  have hsum : qSum (List.finRange (m * m)) (fun idx =>
      (if hm : 0 < m then
        c.mCoeff ⟨idx.val / m, Nat.div_lt_of_lt_mul idx.isLt⟩
          ⟨idx.val % m, Nat.mod_lt idx.val hm⟩ else 0) *
      (if hm : 0 < m then
        M ⟨idx.val / m, Nat.div_lt_of_lt_mul idx.isLt⟩
          ⟨idx.val % m, Nat.mod_lt idx.val hm⟩ else 0)) =
      qSum (List.finRange m) (fun a => qSum (List.finRange m) (fun b => c.mCoeff a b * M a b)) := by
    rw [qSum_finRange_mul_s]
    refine qSum_congr_s fun a _ => qSum_congr_s fun b _ => ?_
    have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) a.isLt
    simp only [hm, ↓reduceDIte]
    have hlt : a.val * m + b.val < m * m := by
      have h1 : a.val * m + b.val < (a.val + 1) * m := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left b.isLt _
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right m a.isLt)
    have hdiv : (a.val * m + b.val) / m = a.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
    have hmod : (a.val * m + b.val) % m = b.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
    have ha : (⟨(a.val * m + b.val) / m, Nat.div_lt_of_lt_mul hlt⟩ : Fin m) = a := Fin.ext hdiv
    have hb : (⟨(a.val * m + b.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = b := Fin.ext hmod
    rw [ha, hb]
  rw [hsum]

/-! ## Section 2: Dash's Product-Matrix Gluing (`LS` and `LS₊`) -/

/-- Inject an `(X, Z)` index `i : Fin (nA + nZ)` into the full `nA + nB + nZ` variable space. -/
def azToFull {nA nB nZ : Nat} (i : Fin (nA + nZ)) : Fin (nA + nB + nZ) :=
  if h : i.val < nA then ⟨i.val, by omega⟩
  else ⟨nA + nB + (i.val - nA), by omega⟩

/-- Embed an `X`-index `i : Fin nA` into `Fin (nA + nZ)`. -/
def azVarX {nA nZ : Nat} (i : Fin nA) : Fin (nA + nZ) := ⟨i.val, by omega⟩

/-- Embed a `Z`-index `k : Fin nZ` into `Fin (nA + nZ)`. -/
def azVarZ {nA nZ : Nat} (k : Fin nZ) : Fin (nA + nZ) := ⟨nA + k.val, by omega⟩

/-- Project a clause `c` on `nA + nB + nZ` to its `(X, Z)`-block `CPLineq (nA + nZ)`. -/
def aClauseCPLineq (nA nB nZ : Nat) (c : Clause (nA + nB + nZ)) : CPLineq (nA + nZ) where
  coeffs := fun i => (clauseToCPLineq c).coeffs (azToFull (nA := nA) (nB := nB) (nZ := nZ) i)
  rhs := (clauseToCPLineq c).rhs

/-- Rational polytope `aPolySystem S` of the `A`-clauses projected to `Fin (nA + nZ)`. -/
def aPolySystem {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) : PolySystem (nA + nZ) :=
  S.clausesA.map (aClauseCPLineq nA nB nZ)

private theorem aClause_coeff_y_zero {nA nB nZ : Nat} (c : Clause (nA + nB + nZ))
    (hc : isAClause nA nB nZ c = true) (j : Fin nB) :
    (clauseToCPLineq c).coeffs (splitVarY nA nB nZ j) = 0 := by
  dsimp only [clauseToCPLineq]
  induction c with
  | nil => rfl
  | cons l ls ih =>
      rw [intSum_cons]
      simp only [isAClause, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hc
      have hne : l.var ≠ splitVarY nA nB nZ j := fun h => by
        have h1 : isVarY nA nB nZ l.var = false := hc.1
        have h2 : isVarY nA nB nZ (splitVarY nA nB nZ j) = true := by
          dsimp only [isVarY, splitVarY]
          have hlo : nA ≤ nA + j.val := Nat.le_add_right _ _
          have hhi : nA + j.val < nA + nB := by have := j.isLt; omega
          simp [hlo, hhi]
        rw [h, h2] at h1; cases h1
      have hbeq : (l.var == splitVarY nA nB nZ j) = false := beq_false_of_ne hne
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact ih hc.2

private theorem bClause_coeff_x_zero {nA nB nZ : Nat} (c : Clause (nA + nB + nZ))
    (hc : isBClause nA nB nZ c = true) (i : Fin nA) :
    (clauseToCPLineq c).coeffs (splitVarX nA nB nZ i) = 0 := by
  dsimp only [clauseToCPLineq]
  induction c with
  | nil => rfl
  | cons l ls ih =>
      rw [intSum_cons]
      simp only [isBClause, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hc
      have hne : l.var ≠ splitVarX nA nB nZ i := fun h => by
        have h1 : isVarX nA nB nZ l.var = false := hc.1
        have h2 : isVarX nA nB nZ (splitVarX nA nB nZ i) = true := by
          dsimp only [isVarX, splitVarX]; simp [i.isLt]
        rw [h, h2] at h1; cases h1
      have hbeq : (l.var == splitVarX nA nB nZ i) = false := beq_false_of_ne hne
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact ih hc.2

private theorem bClause_coeff_z_nonpos {nA nB nZ : Nat} (c : Clause (nA + nB + nZ))
    (hneg : ∀ l ∈ c, isVarZ nA nB nZ l.var = true → l.sign = false) (k : Fin nZ) :
    (clauseToCPLineq c).coeffs (splitVarZ nA nB nZ k) ≤ 0 := by
  dsimp only [clauseToCPLineq]
  induction c with
  | nil => exact le_refl 0
  | cons l ls ih =>
      rw [intSum_cons]
      have htail : intSum ls (fun l =>
          if l.var == splitVarZ nA nB nZ k then if l.sign then 1 else -1 else 0) ≤ 0 :=
        ih (fun l' hl' => hneg l' (List.mem_cons_of_mem _ hl'))
      by_cases heq : l.var = splitVarZ nA nB nZ k
      · have hz : isVarZ nA nB nZ l.var = true := by
          rw [heq]; dsimp only [isVarZ, splitVarZ]; simp
        have hsign : l.sign = false := hneg l List.mem_cons_self hz
        simp only [heq, beq_self_eq_true, ↓reduceIte, hsign, Bool.false_eq_true]
        omega
      · have hbeq : (l.var == splitVarZ nA nB nZ k) = false := beq_false_of_ne heq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact htail

private theorem cpLhsQ_aClause_eq {nA nB nZ : Nat} (c : Clause (nA + nB + nZ))
    (hc : isAClause nA nB nZ c = true) (p : Fin (nA + nB + nZ) → ℚ) :
    cpLhsQ (clauseToCPLineq c) p =
      cpLhsQ (aClauseCPLineq nA nB nZ c) (fun i => p (azToFull i)) := by
  dsimp only [cpLhsQ, aClauseCPLineq]
  rw [← qSum_eq_cgRatSum, ← qSum_eq_cgRatSum]
  rw [qSum_finRange_add_s, qSum_finRange_add_s, qSum_finRange_add_s]
  have hy0 : qSum (List.finRange nB) (fun j =>
      ((clauseToCPLineq c).coeffs ⟨nA + j.val, by omega⟩ : ℚ) * p ⟨nA + j.val, by omega⟩) = 0 :=
    qSum_zero_s fun j _ => by
      have h0 := aClause_coeff_y_zero c hc j
      dsimp only [splitVarY] at h0; simp [h0]
  rw [hy0, add_zero]
  congr 1
  · refine qSum_congr_s fun i _ => ?_
    have hlt : i.val < nA := i.isLt
    simp only [azToFull, hlt, ↓reduceDIte]
  · refine qSum_congr_s fun k _ => ?_
    have hge : ¬ (nA + k.val < nA) := by omega
    simp only [azToFull, hge, ↓reduceDIte]
    have hsub : nA + k.val - nA = k.val := by omega
    simp only [hsub]

private theorem cpHoldsQ_aClause_iff {nA nB nZ : Nat} (c : Clause (nA + nB + nZ))
    (hc : isAClause nA nB nZ c = true) (p : Fin (nA + nB + nZ) → ℚ) :
    cpHoldsQ (clauseToCPLineq c) p ↔
      cpHoldsQ (aClauseCPLineq nA nB nZ c) (fun i => p (azToFull i)) := by
  dsimp only [cpHoldsQ]
  rw [cpLhsQ_aClause_eq c hc p]
  rfl

private theorem cpHoldsQ_of_clause_eval {n : Nat} (c : Clause n) (a : Assignment n)
    (h : c.eval a = true) : cpHoldsQ (clauseToCPLineq c) (assignToRat a) := by
  have hax : clauseAxDeg c ≤ 1 := by dsimp only [clauseAxDeg]; split_ifs <;> omega
  rw [← evalPointQ_cpLineqToQMLPoly_nonneg_iff,
    ← evalPointQ_eq_of_equiv _ (ofClause_equiv_cpLineqToQMLPoly c),
    evalPointQ_assignToRat a (le_trans (qmlSemDeg_le_maxDeg _)
      (le_trans (QMLPoly.maxDeg_ofClause_le c) hax))]
  rw [QMLPoly.ofClause, QMLPoly.evalQ_ofMLPoly]
  exact_mod_cast (SheraliAdamsCore.clausePoly_eval_nonneg c a h)

private theorem cpHoldsQ_bClause_of_le_z {nA nB nZ : Nat} {S : SplitCNF nA nB nZ}
    (hnegB : SplitCNF.zNegOnlyInB S) {y : Assignment nB} {z : Assignment nZ}
    (hy : S.evalB y z = true) {p : Fin (nA + nB + nZ) → ℚ}
    (hpY : ∀ j : Fin nB, p (splitVarY nA nB nZ j) = boolToRat (y j))
    (hpZ : ∀ k : Fin nZ, p (splitVarZ nA nB nZ k) ≤ boolToRat (z k))
    {c : Clause (nA + nB + nZ)} (hcB : c ∈ S.clausesB) :
    cpHoldsQ (clauseToCPLineq c) p := by
  let a0 : Assignment (nA + nB + nZ) := splitAssign (fun _ => false) y z
  have hce : c.eval a0 = true := by
    dsimp only [SplitCNF.evalB] at hy; exact List.all_eq_true.mp hy c hcB
  have hbase := cpHoldsQ_of_clause_eval c a0 hce
  dsimp only [cpHoldsQ, cpLhsQ] at hbase ⊢
  rw [← qSum_eq_cgRatSum] at hbase ⊢
  have hle : qSum (List.finRange (nA + nB + nZ)) (fun v =>
        ((clauseToCPLineq c).coeffs v : ℚ) * assignToRat a0 v) ≤
      qSum (List.finRange (nA + nB + nZ)) (fun v =>
        ((clauseToCPLineq c).coeffs v : ℚ) * p v) := by
    refine qSum_le_s fun v _ => ?_
    by_cases h1 : v.val < nA
    · let i : Fin nA := ⟨v.val, h1⟩
      have hv : v = splitVarX nA nB nZ i := Fin.ext rfl
      rw [hv, bClause_coeff_x_zero c (S.onlyYZ c hcB) i]
      simp
    · by_cases h2 : v.val < nA + nB
      · let j : Fin nB := ⟨v.val - nA, by omega⟩
        have hv : v = splitVarY nA nB nZ j := Fin.ext (by dsimp only [splitVarY, j]; omega)
        rw [hv, hpY j]
        have ha : assignToRat a0 (splitVarY nA nB nZ j) = boolToRat (y j) := by
          rw [← boolToRat_eq_assignToRat]
          dsimp only [a0, splitAssign, splitVarY]
          have hna : ¬ (nA + j.val < nA) := by omega
          have hnb : nA + j.val < nA + nB := by omega
          simp only [hna, ↓reduceDIte, hnb]
          have hsub : nA + j.val - nA = j.val := by omega
          simp only [hsub]
        rw [ha]
      · let k : Fin nZ := ⟨v.val - (nA + nB), by omega⟩
        have hv : v = splitVarZ nA nB nZ k := Fin.ext (by dsimp only [splitVarZ, k]; omega)
        rw [hv]
        have ha : assignToRat a0 (splitVarZ nA nB nZ k) = boolToRat (z k) := by
          rw [← boolToRat_eq_assignToRat]
          dsimp only [a0, splitAssign, splitVarZ]
          have hna : ¬ (nA + nB + k.val < nA) := by omega
          have hnb : ¬ (nA + nB + k.val < nA + nB) := by omega
          simp only [hna, ↓reduceDIte, hnb]
          have hsub : nA + nB + k.val - (nA + nB) = k.val := by omega
          simp only [hsub]
        rw [ha]
        have hcoeff_le : ((clauseToCPLineq c).coeffs (splitVarZ nA nB nZ k) : ℚ) ≤ 0 := by
          exact_mod_cast bClause_coeff_z_nonpos c (hnegB c hcB) k
        exact mul_le_mul_of_nonpos_left (hpZ k) hcoeff_le
  exact le_trans hbase hle

/-- `(X, Z)`-block moment-matrix protection for `S.clausesA` coupled monotonically to `z`:
`W` protects its `(X, Z)` diagonal `w` in `aPolySystem S` and satisfies `W_{0, z_k} ≤ z_k`. -/
def SplitAZProtected {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (W : Fin (nA + nZ + 1) → Fin (nA + nZ + 1) → ℚ) (z : Assignment nZ) : Prop :=
  LSProtected (FracSol (aPolySystem S)) W (fun i => W 0 i.succ) ∧
  ∀ k : Fin nZ, W 0 (azVarZ k).succ ≤ boolToRat (z k)

/-- Every `(x, z)` satisfying `S.evalA x z = true` yields an `IsRatSOSPSD` moment matrix
`prodMomentMat` satisfying `SplitAZProtected S W z`. -/
theorem prodMomentMat_splitAZProtected {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    {x : Assignment nA} {z : Assignment nZ} (hx : S.evalA x z = true) :
    let u : Fin (nA + nZ) → ℚ := fun i =>
      if h : i.val < nA then boolToRat (x ⟨i.val, h⟩)
      else boolToRat (z ⟨i.val - nA, by omega⟩)
    SplitAZProtected S (prodMomentMat u) z ∧ IsRatSOSPSD (prodMomentMat u) := by
  intro u
  have hu01 : ∀ i : Fin (nA + nZ), u i = 0 ∨ u i = 1 := fun i => by
    dsimp only [u]
    split_ifs with h
    · cases x ⟨i.val, h⟩ <;> simp [boolToRat]
    · cases z ⟨i.val - nA, by omega⟩ <;> simp [boolToRat]
  have hcube : InUnitCube u := fun i => by
    rcases hu01 i with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  have hfrac : FracSol (aPolySystem S) u := by
    refine ⟨hcube, fun l hl => ?_⟩
    obtain ⟨c, hcA, rfl⟩ := List.mem_map.mp hl
    let a0 : Assignment (nA + nB + nZ) := splitAssign x (fun _ => false) z
    have hce : c.eval a0 = true := by
      dsimp only [SplitCNF.evalA] at hx; exact List.all_eq_true.mp hx c hcA
    have hholds := cpHoldsQ_of_clause_eval c a0 hce
    have heq : (fun i : Fin (nA + nZ) => assignToRat a0 (azToFull (nB := nB) i)) = u := by
      funext i
      rw [← boolToRat_eq_assignToRat]
      dsimp only [a0, azToFull, splitAssign, u]
      by_cases h : i.val < nA
      · simp only [h, ↓reduceDIte]
      · have h1 : ¬ (nA + nB + (i.val - nA) < nA) := by omega
        have h2 : ¬ (nA + nB + (i.val - nA) < nA + nB) := by omega
        simp only [h, ↓reduceDIte, h1, h2]
        have hsub : nA + nB + (i.val - nA) - (nA + nB) = i.val - nA := by omega
        simp only [hsub]
    rw [← heq]
    exact (cpHoldsQ_aClause_iff c (S.onlyXZ c hcA) (assignToRat a0)).mp hholds
  have hprot : LSProtected (FracSol (aPolySystem S)) (prodMomentMat u) u := by
    refine ⟨prodMomentMat_symm u, rfl, fun i => ⟨rfl, rfl, by simp [prodMomentMat]⟩, ?_, ?_, ?_⟩
    · refine ⟨zero_le_one, fun i => by simpa [prodMomentMat] using hcube i, fun _ => ?_⟩
      have hid : (fun i : Fin (nA + nZ) => prodMomentMat u i.succ 0 / prodMomentMat u 0 0) = u :=
        funext fun i => by simp [prodMomentMat]
      rwa [hid]
    · intro j
      refine ⟨(hcube j).1, fun i => ?_, fun hjpos => ?_⟩
      · dsimp only [prodMomentMat]; simp only [Fin.cases_zero, Fin.cases_succ]
        by_cases hij : i = j
        · subst hij; simp [hcube i]
        · simp only [hij, ↓reduceIte]
          exact ⟨mul_nonneg (hcube i).1 (hcube j).1, mul_le_of_le_one_left (hcube j).1 (hcube i).2⟩
      · rcases hu01 j with hj0 | hj1
        · dsimp only [prodMomentMat] at hjpos
          simp only [Fin.cases_zero, Fin.cases_succ, hj0] at hjpos
          exact False.elim (lt_irrefl 0 hjpos)
        · have hid : (fun i : Fin (nA + nZ) =>
              prodMomentMat u i.succ j.succ / prodMomentMat u 0 j.succ) = u := by
            funext i; dsimp only [prodMomentMat]; simp only [Fin.cases_zero, Fin.cases_succ]
            by_cases hij : i = j <;> simp [hij, hj1]
          rwa [hid]
    · intro j
      have h1j : 0 ≤ 1 - prodMomentMat u 0 j.succ := sub_nonneg.mpr (hcube j).2
      refine ⟨h1j, fun i => ?_, fun hjpos => ?_⟩
      · dsimp only [prodMomentMat]; simp only [Fin.cases_zero, Fin.cases_succ]
        by_cases hij : i = j
        · subst hij; simp [sub_nonneg.mpr (hcube i).2]
        · simp only [hij, ↓reduceIte]
          have hfac : u i - u i * u j = u i * (1 - u j) := by ring
          rw [hfac]
          exact ⟨mul_nonneg (hcube i).1 (sub_nonneg.mpr (hcube j).2),
            mul_le_of_le_one_left (sub_nonneg.mpr (hcube j).2) (hcube i).2⟩
      · rcases hu01 j with hj0 | hj1
        · have hid : (fun i : Fin (nA + nZ) =>
              (prodMomentMat u i.succ 0 - prodMomentMat u i.succ j.succ) /
                (1 - prodMomentMat u 0 j.succ)) = u := by
            funext i; dsimp only [prodMomentMat]; simp only [Fin.cases_zero, Fin.cases_succ]
            by_cases hij : i = j <;> simp [hij, hj0]
          rwa [hid]
        · dsimp only [prodMomentMat] at hjpos
          simp only [Fin.cases_zero, Fin.cases_succ, hj1, sub_self] at hjpos
          exact False.elim (lt_irrefl 0 hjpos)
  refine ⟨⟨?_, fun k => ?_⟩, prodMomentMat_psd hcube⟩
  · have hdiag : (fun i : Fin (nA + nZ) => prodMomentMat u 0 i.succ) = u := funext fun _ => rfl
    rwa [hdiag]
  · dsimp only [prodMomentMat, azVarZ, u]
    simp only [Fin.cases_zero, Fin.cases_succ]
    have hge : ¬ (nA + k.val < nA) := by omega
    simp only [hge, ↓reduceDIte]
    have hsub : nA + k.val - nA = k.val := by omega
    simp only [hsub]; exact le_refl _

/-- Pullback row factor mapping full `(1, X, Y, Z)` coordinates into `(1, X, Z)` with scalar
weight `boolToRat (y j)` on every `Y`-coordinate `y_j`. -/
def gluedRowFactor {nA nB nZ : Nat} (y : Assignment nB) :
    Fin (nA + nB + nZ + 1) → Fin (nA + nZ + 1) × ℚ :=
  Fin.cases (0, 1) (fun v =>
    if h1 : v.val < nA then (Fin.succ ⟨v.val, by omega⟩, 1)
    else if h2 : v.val < nA + nB then (0, boolToRat (y ⟨v.val - nA, by omega⟩))
    else (Fin.succ ⟨nA + (v.val - (nA + nB)), by omega⟩, 1))

/-- Glued `(1 + nA + nB + nZ)` moment matrix `gluedMat W y = T(y)ᵀ W T(y)`. -/
def gluedMat {nA nB nZ : Nat} (W : Fin (nA + nZ + 1) → Fin (nA + nZ + 1) → ℚ)
    (y : Assignment nB) (a b : Fin (nA + nB + nZ + 1)) : ℚ :=
  (gluedRowFactor y a).2 * (gluedRowFactor y b).2 *
    W (gluedRowFactor y a).1 (gluedRowFactor y b).1

/-- Glued point `gluedPoint W y` (the first row of `gluedMat W y`). -/
def gluedPoint {nA nB nZ : Nat} (W : Fin (nA + nZ + 1) → Fin (nA + nZ + 1) → ℚ)
    (y : Assignment nB) (v : Fin (nA + nB + nZ)) : ℚ :=
  gluedMat W y 0 v.succ

/-- Universal congruence identity `vᵀ (Tᵀ W T) v = (T v)ᵀ W (T v)` for any pullback map `rf`. -/
theorem quadForm_pullback_eq {m₁ m₂ : Nat} (W : Fin m₂ → Fin m₂ → ℚ)
    (rf : Fin m₁ → Fin m₂ × ℚ) (v : Fin m₁ → ℚ) :
    quadForm (fun a b => (rf a).2 * (rf b).2 * W (rf a).1 (rf b).1) v =
      quadForm W (fun p => qSum (List.finRange m₁)
        (fun a => if (rf a).1 = p then (rf a).2 * v a else 0)) := by
  dsimp only [quadForm, bilinForm]
  rw [← qSum_eq_saRatSum, ← qSum_eq_saRatSum]
  have h1 : qSum (List.finRange m₁) (fun a => v a *
        SheraliAdamsCore.ratSum (List.finRange m₁)
          (fun b => (rf a).2 * (rf b).2 * W (rf a).1 (rf b).1 * v b)) =
      qSum (List.finRange m₁) (fun a => qSum (List.finRange m₁) (fun b =>
        ((rf a).2 * v a) * (((rf b).2 * v b) * W (rf a).1 (rf b).1))) := by
    refine qSum_congr_s fun a _ => ?_
    rw [← qSum_eq_saRatSum, ← qSum_mul_left_s]
    exact qSum_congr_s fun b _ => by ring
  have h2 : qSum (List.finRange m₂) (fun p =>
        (qSum (List.finRange m₁) (fun a => if (rf a).1 = p then (rf a).2 * v a else 0)) *
        SheraliAdamsCore.ratSum (List.finRange m₂) (fun q => W p q *
          qSum (List.finRange m₁) (fun b => if (rf b).1 = q then (rf b).2 * v b else 0))) =
      qSum (List.finRange m₁) (fun a => qSum (List.finRange m₁) (fun b =>
        qSum (List.finRange m₂) (fun p => qSum (List.finRange m₂) (fun q =>
          (if (rf a).1 = p then (rf a).2 * v a else 0) *
          ((if (rf b).1 = q then (rf b).2 * v b else 0) * W p q))))) := by
    have hstep1 : qSum (List.finRange m₂) (fun p =>
          (qSum (List.finRange m₁) (fun a => if (rf a).1 = p then (rf a).2 * v a else 0)) *
          SheraliAdamsCore.ratSum (List.finRange m₂) (fun q => W p q *
            qSum (List.finRange m₁) (fun b => if (rf b).1 = q then (rf b).2 * v b else 0))) =
        qSum (List.finRange m₂) (fun p => qSum (List.finRange m₁) (fun a =>
          qSum (List.finRange m₂) (fun q => qSum (List.finRange m₁) (fun b =>
            (if (rf a).1 = p then (rf a).2 * v a else 0) *
            ((if (rf b).1 = q then (rf b).2 * v b else 0) * W p q))))) := by
      refine qSum_congr_s fun p _ => ?_
      rw [← qSum_eq_saRatSum]
      have hmul : ∀ c : ℚ, qSum (List.finRange m₁)
            (fun a => if (rf a).1 = p then (rf a).2 * v a else 0) * c =
          qSum (List.finRange m₁) (fun a =>
            (if (rf a).1 = p then (rf a).2 * v a else 0) * c) := fun c => by
        rw [mul_comm, ← qSum_mul_left_s]; exact qSum_congr_s fun a _ => mul_comm _ _
      rw [hmul]
      refine qSum_congr_s fun a _ => ?_
      rw [← qSum_mul_left_s]
      refine qSum_congr_s fun q _ => ?_
      rw [← qSum_mul_left_s, ← qSum_mul_left_s]
      exact qSum_congr_s fun b _ => by ring
    rw [hstep1, qSum_swap_s]
    refine qSum_congr_s fun a _ => ?_
    have hmid : qSum (List.finRange m₂) (fun p => qSum (List.finRange m₂) (fun q =>
          qSum (List.finRange m₁) (fun b =>
            (if (rf a).1 = p then (rf a).2 * v a else 0) *
            ((if (rf b).1 = q then (rf b).2 * v b else 0) * W p q)))) =
        qSum (List.finRange m₂) (fun p => qSum (List.finRange m₁) (fun b =>
          qSum (List.finRange m₂) (fun q =>
            (if (rf a).1 = p then (rf a).2 * v a else 0) *
            ((if (rf b).1 = q then (rf b).2 * v b else 0) * W p q)))) :=
      qSum_congr_s fun p _ => qSum_swap_s _ _ _
    rw [hmid, qSum_swap_s]
  rw [h1, h2]
  refine qSum_congr_s fun a _ => qSum_congr_s fun b _ => ?_
  have hp : qSum (List.finRange m₂) (fun p => qSum (List.finRange m₂) (fun q =>
      (if (rf a).1 = p then (rf a).2 * v a else 0) *
      ((if (rf b).1 = q then (rf b).2 * v b else 0) * W p q))) =
      qSum (List.finRange m₂) (fun p =>
        if p = (rf a).1 then
          qSum (List.finRange m₂) (fun q =>
            if q = (rf b).1 then ((rf a).2 * v a) * (((rf b).2 * v b) * W (rf a).1 (rf b).1)
            else 0)
        else 0) := by
    refine qSum_congr_s fun p _ => ?_
    by_cases hpa : p = (rf a).1
    · subst hpa; simp only [↓reduceIte]
      refine qSum_congr_s fun q _ => ?_
      by_cases hqb : q = (rf b).1
      · subst hqb; simp
      · have hne : (rf b).1 ≠ q := fun h => hqb h.symm
        simp [hqb, hne]
    · have hne : (rf a).1 ≠ p := fun h => hpa h.symm
      simp only [hpa, hne, ↓reduceIte, zero_mul]
      exact qSum_zero_s fun _ _ => rfl
  rw [hp, qSum_ite_eq_nodup_s (rf a).1 _ (List.nodup_finRange _) (List.mem_finRange _),
    qSum_ite_eq_nodup_s (rf b).1 _ (List.nodup_finRange _) (List.mem_finRange _)]

/-- Symmetry of `gluedMat W y` from symmetry of `W`. -/
theorem gluedMat_symm {nA nB nZ : Nat} {W : Fin (nA + nZ + 1) → Fin (nA + nZ + 1) → ℚ}
    (hsym : ∀ p q, W p q = W q p) (y : Assignment nB) :
    ∀ a b, gluedMat W y a b = gluedMat W y b a := fun a b => by
  dsimp only [gluedMat]; rw [hsym]; ring

/-- Positive semidefiniteness of `gluedMat W y` from `IsRatSOSPSD W` in one line. -/
theorem gluedMat_psd {nA nB nZ : Nat} {W : Fin (nA + nZ + 1) → Fin (nA + nZ + 1) → ℚ}
    (hpsd : IsRatSOSPSD W) (y : Assignment nB) :
    IsRatSOSPSD (gluedMat W y) := fun v => by
  have heq : gluedMat W y = fun a b => (gluedRowFactor y a).2 * (gluedRowFactor y b).2 *
      W (gluedRowFactor y a).1 (gluedRowFactor y b).1 := rfl
  rw [heq, quadForm_pullback_eq]
  exact hpsd _

private theorem gluedRowFactor_azToFull {nA nB nZ : Nat} (y : Assignment nB)
    (i : Fin (nA + nZ)) :
    gluedRowFactor (nA := nA) (nB := nB) (nZ := nZ) y (azToFull i).succ = (i.succ, 1) := by
  dsimp only [gluedRowFactor, azToFull]
  simp only [Fin.cases_succ]
  by_cases h : i.val < nA
  · simp only [h, ↓reduceDIte]
  · have h1 : ¬ (nA + nB + (i.val - nA) < nA) := by omega
    have h2 : ¬ (nA + nB + (i.val - nA) < nA + nB) := by omega
    simp only [h, ↓reduceDIte, h1, h2]
    congr 1; apply Fin.ext; dsimp only [Fin.succ]; omega

private theorem gluedRowFactor_splitVarY {nA nB nZ : Nat} (y : Assignment nB) (j : Fin nB) :
    gluedRowFactor (nA := nA) (nB := nB) (nZ := nZ) y (splitVarY nA nB nZ j).succ =
      (0, boolToRat (y j)) := by
  dsimp only [gluedRowFactor, splitVarY]
  simp only [Fin.cases_succ]
  have h1 : ¬ (nA + j.val < nA) := by omega
  have h2 : nA + j.val < nA + nB := by omega
  simp only [h1, ↓reduceDIte, h2]
  have hsub : nA + j.val - nA = j.val := by omega
  simp only [hsub]

private theorem gluedRowFactor_splitVarZ {nA nB nZ : Nat} (y : Assignment nB) (k : Fin nZ) :
    gluedRowFactor (nA := nA) (nB := nB) (nZ := nZ) y (splitVarZ nA nB nZ k).succ =
      ((azVarZ k).succ, 1) := by
  have h : splitVarZ nA nB nZ k = azToFull (nA := nA) (nB := nB) (nZ := nZ) (azVarZ k) := by
    apply Fin.ext; dsimp only [splitVarZ, azToFull, azVarZ]
    have hge : ¬ (nA + k.val < nA) := by omega
    simp only [hge, ↓reduceDIte]; omega
  rw [h, gluedRowFactor_azToFull]

private theorem inConePoly_glued_of_az {nA nB nZ : Nat} {S : SplitCNF nA nB nZ}
    (hnegB : SplitCNF.zNegOnlyInB S) {y : Assignment nB} {z : Assignment nZ}
    (hy : S.evalB y z = true) {c₀ : ℚ} {cAZ : Fin (nA + nZ) → ℚ}
    (hcAZ : InConePoly (FracSol (aPolySystem S)) c₀ cAZ)
    (hcZ : ∀ k : Fin nZ, z k = false → cAZ (azVarZ k) = 0)
    (cFull : Fin (nA + nB + nZ) → ℚ)
    (hFullAZ : ∀ i : Fin (nA + nZ), cFull (azToFull i) = cAZ i)
    (hFullY : ∀ j : Fin nB, cFull (splitVarY nA nB nZ j) = c₀ * boolToRat (y j)) :
    InConePoly (FracSol (cnfToPolySystem S.toCNF)) c₀ cFull := by
  refine ⟨hcAZ.1, fun v => ?_, fun hc0pos => ?_⟩
  · by_cases h1 : v.val < nA
    · have hv : v = azToFull (nB := nB) ⟨v.val, by omega⟩ := by
        apply Fin.ext; dsimp only [azToFull]; simp [h1]
      rw [hv, hFullAZ]; exact hcAZ.2.1 _
    · by_cases h2 : v.val < nA + nB
      · let j : Fin nB := ⟨v.val - nA, by omega⟩
        have hv : v = splitVarY nA nB nZ j := Fin.ext (by dsimp only [splitVarY, j]; omega)
        rw [hv, hFullY j]
        cases y j <;> simp [boolToRat, hcAZ.1]
      · let k : Fin nZ := ⟨v.val - (nA + nB), by omega⟩
        have hv : v = azToFull (nB := nB) (azVarZ k) := by
          apply Fin.ext; dsimp only [azToFull, azVarZ]
          have hge : ¬ (nA + k.val < nA) := by omega
          simp only [hge, ↓reduceDIte]; dsimp only [k]; omega
        rw [hv, hFullAZ]; exact hcAZ.2.1 _
  · have hAfrac := hcAZ.2.2 hc0pos
    have hcube : InUnitCube (fun v => cFull v / c₀) := fun v => by
      have hv := (by
        by_cases h1 : v.val < nA
        · have heq : v = azToFull (nB := nB) ⟨v.val, by omega⟩ := by
            apply Fin.ext; dsimp only [azToFull]; simp [h1]
          rw [heq, hFullAZ]; exact hcAZ.2.1 _
        · by_cases h2 : v.val < nA + nB
          · let j : Fin nB := ⟨v.val - nA, by omega⟩
            have heq : v = splitVarY nA nB nZ j := Fin.ext (by dsimp only [splitVarY, j]; omega)
            rw [heq, hFullY j]
            cases y j <;> simp [boolToRat, hcAZ.1]
          · let k : Fin nZ := ⟨v.val - (nA + nB), by omega⟩
            have heq : v = azToFull (nB := nB) (azVarZ k) := by
              apply Fin.ext; dsimp only [azToFull, azVarZ]
              have hge : ¬ (nA + k.val < nA) := by omega
              simp only [hge, ↓reduceDIte]; dsimp only [k]; omega
            rw [heq, hFullAZ]; exact hcAZ.2.1 _ : 0 ≤ cFull v ∧ cFull v ≤ c₀)
      exact ⟨div_nonneg hv.1 (le_of_lt hc0pos), (div_le_one hc0pos).mpr hv.2⟩
    refine ⟨hcube, fun l hl => ?_⟩
    obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hl
    rw [SplitCNF.toCNF, List.mem_append] at hc_mem
    rcases hc_mem with hcA | hcB
    · rw [cpHoldsQ_aClause_iff c (S.onlyXZ c hcA)]
      have heq : (fun i : Fin (nA + nZ) => cFull (azToFull (nB := nB) i) / c₀) =
          (fun i : Fin (nA + nZ) => cAZ i / c₀) := funext fun i => by rw [hFullAZ i]
      rw [heq]
      exact hAfrac.2 (aClauseCPLineq nA nB nZ c) (List.mem_map.mpr ⟨c, hcA, rfl⟩)
    · refine cpHoldsQ_bClause_of_le_z hnegB hy (fun j => ?_) (fun k => ?_) hcB
      · rw [hFullY j, mul_div_cancel_left₀ _ (ne_of_gt hc0pos)]
      · have hv : splitVarZ nA nB nZ k = azToFull (nB := nB) (azVarZ k) := by
          apply Fin.ext; dsimp only [splitVarZ, azToFull, azVarZ]
          have hge : ¬ (nA + k.val < nA) := by omega
          simp only [hge, ↓reduceDIte]; omega
        rw [hv, hFullAZ]
        cases hzk : z k with
        | true =>
            simp only [boolToRat, ↓reduceIte]
            exact (div_le_one hc0pos).mpr (hcAZ.2.1 (azVarZ k)).2
        | false =>
            simp only [boolToRat, Bool.false_eq_true, ↓reduceIte]
            rw [hcZ k hzk, zero_div]

/-- **Dash's Linear `LS` Product-Matrix Gluing Theorem (`ls_product_matrix_gluing`):**
Under `SplitCNF.zNegOnlyInB S`, any `(X, Z)`-protected matrix `W` coupled monotonically to `z`
glues with any `y ∈ Sat(B(·, z))` into an `LSProtected` witness in
`LSPolytope 1 (cnfToPolySystem S.toCNF)`. -/
theorem ls_product_matrix_gluing {nA nB nZ : Nat} {S : SplitCNF nA nB nZ}
    (hnegB : SplitCNF.zNegOnlyInB S) {W : Fin (nA + nZ + 1) → Fin (nA + nZ + 1) → ℚ}
    {z : Assignment nZ} (hW : SplitAZProtected S W z) {y : Assignment nB}
    (hy : S.evalB y z = true) :
    LSProtected (FracSol (cnfToPolySystem S.toCNF)) (gluedMat W y) (gluedPoint W y) ∧
    LSPolytope 1 (cnfToPolySystem S.toCNF) (gluedPoint W y) := by
  obtain ⟨hP, hZle⟩ := hW
  have hZ0 : ∀ k : Fin nZ, z k = false → W 0 (azVarZ k).succ = 0 := fun k hzk => by
    have hle := hZle k
    rw [hzk] at hle; simp only [boolToRat, Bool.false_eq_true, ↓reduceIte] at hle
    have hge := (hP.col_pos (azVarZ k)).1
    linarith
  have hZcol0 : ∀ (k : Fin nZ) (p : Fin (nA + nZ)), z k = false →
      W (azVarZ k).succ p.succ = 0 := fun k p hzk => by
    have hsym := hP.symm (azVarZ k).succ p.succ
    have hbd := (hP.col_pos (azVarZ k)).2.1 p
    rw [hZ0 k hzk] at hbd
    rw [hsym]; linarith
  have hcol0_glued : InConePoly (FracSol (cnfToPolySystem S.toCNF))
      (gluedMat W y 0 0) (fun v => gluedMat W y v.succ 0) := by
    have hc0 : gluedMat W y 0 0 = W 0 0 := by simp [gluedMat, gluedRowFactor]
    rw [hc0]
    refine inConePoly_glued_of_az hnegB hy hP.col_zero
      (fun k hzk => by rw [(hP.diag_eq _).2.1, hZ0 k hzk]) _ (fun i => ?_) (fun j => ?_)
    · dsimp only [gluedMat]; rw [gluedRowFactor_azToFull]; simp [gluedRowFactor]
    · dsimp only [gluedMat]; rw [gluedRowFactor_splitVarY]
      simp [gluedRowFactor, hP.norm_zero, mul_comm]
  have hLS : LSProtected (FracSol (cnfToPolySystem S.toCNF)) (gluedMat W y) (gluedPoint W y) := by
    refine ⟨gluedMat_symm hP.symm y, by simp [gluedMat, gluedRowFactor, hP.norm_zero],
      fun v => ?_, hcol0_glued, fun u => ?_, fun u => ?_⟩
    · refine ⟨rfl, gluedMat_symm hP.symm y v.succ 0, ?_⟩
      dsimp only [gluedPoint, gluedMat]
      by_cases h1 : v.val < nA
      · have hv : v = azToFull (nB := nB) ⟨v.val, by omega⟩ := by
          apply Fin.ext; dsimp only [azToFull]; simp [h1]
        rw [hv, gluedRowFactor_azToFull]
        simp only [gluedRowFactor, Fin.cases_zero, one_mul]
        exact (hP.diag_eq _).2.2.trans (hP.diag_eq _).1.symm
      · by_cases h2 : v.val < nA + nB
        · let j : Fin nB := ⟨v.val - nA, by omega⟩
          have hv : v = splitVarY nA nB nZ j := Fin.ext (by dsimp only [splitVarY, j]; omega)
          rw [hv, gluedRowFactor_splitVarY]
          simp only [gluedRowFactor, Fin.cases_zero, hP.norm_zero]
          cases y j <;> norm_num [boolToRat]
        · let k : Fin nZ := ⟨v.val - (nA + nB), by omega⟩
          have hv : v = splitVarZ nA nB nZ k := Fin.ext (by dsimp only [splitVarZ, k]; omega)
          rw [hv, gluedRowFactor_splitVarZ]
          simp only [gluedRowFactor, Fin.cases_zero, one_mul]
          exact (hP.diag_eq _).2.2.trans (hP.diag_eq _).1.symm
    · by_cases h1 : u.val < nA
      · let p : Fin (nA + nZ) := ⟨u.val, by omega⟩
        have hu : u = azToFull (nB := nB) p := by apply Fin.ext; dsimp only [azToFull, p]; simp [h1]
        rw [hu]
        have hc0 : gluedMat W y 0 (azToFull (nB := nB) p).succ = W 0 p.succ := by
          dsimp only [gluedMat]; rw [gluedRowFactor_azToFull]; simp [gluedRowFactor]
        rw [hc0]
        refine inConePoly_glued_of_az hnegB hy (hP.col_pos p) (fun k hzk => hZcol0 k p hzk) _
          (fun i => ?_) (fun j => ?_)
        · dsimp only [gluedMat]; rw [gluedRowFactor_azToFull, gluedRowFactor_azToFull]; simp
        · dsimp only [gluedMat]; rw [gluedRowFactor_splitVarY, gluedRowFactor_azToFull]
          simp [mul_comm]
      · by_cases h2 : u.val < nA + nB
        · let j₀ : Fin nB := ⟨u.val - nA, by omega⟩
          have hu : u = splitVarY nA nB nZ j₀ := Fin.ext (by dsimp only [splitVarY, j₀]; omega)
          rw [hu]
          cases hyj : y j₀ with
          | false =>
              have h0 : gluedMat W y 0 (splitVarY nA nB nZ j₀).succ = 0 := by
                dsimp only [gluedMat]; rw [gluedRowFactor_splitVarY]; simp [hyj, boolToRat]
              have hcol : ∀ v : Fin (nA + nB + nZ),
                  gluedMat W y v.succ (splitVarY nA nB nZ j₀).succ = 0 := fun v => by
                dsimp only [gluedMat]; rw [gluedRowFactor_splitVarY]; simp [hyj, boolToRat]
              rw [h0]
              refine ⟨le_refl 0, fun v => by dsimp only; rw [hcol v]; exact ⟨le_refl 0, le_refl 0⟩,
                fun hlt => False.elim (lt_irrefl 0 hlt)⟩
          | true =>
              have h0 : gluedMat W y 0 (splitVarY nA nB nZ j₀).succ = gluedMat W y 0 0 := by
                dsimp only [gluedMat]; rw [gluedRowFactor_splitVarY]; simp [gluedRowFactor, hyj, boolToRat]
              have hcol : (fun v : Fin (nA + nB + nZ) =>
                  gluedMat W y v.succ (splitVarY nA nB nZ j₀).succ) =
                  (fun v : Fin (nA + nB + nZ) => gluedMat W y v.succ 0) := funext fun v => by
                dsimp only [gluedMat]; rw [gluedRowFactor_splitVarY]; simp [gluedRowFactor, hyj, boolToRat]
              rw [h0, hcol]; exact hcol0_glued
        · let k₀ : Fin nZ := ⟨u.val - (nA + nB), by omega⟩
          let p : Fin (nA + nZ) := azVarZ k₀
          have hu : u = azToFull (nB := nB) p := by
            apply Fin.ext; dsimp only [azToFull, p, azVarZ]
            have hge : ¬ (nA + k₀.val < nA) := by omega
            simp only [hge, ↓reduceDIte]; dsimp only [k₀]; omega
          rw [hu]
          have hc0 : gluedMat W y 0 (azToFull (nB := nB) p).succ = W 0 p.succ := by
            dsimp only [gluedMat]; rw [gluedRowFactor_azToFull]; simp [gluedRowFactor]
          rw [hc0]
          refine inConePoly_glued_of_az hnegB hy (hP.col_pos p) (fun k hzk => hZcol0 k p hzk) _
            (fun i => ?_) (fun j => ?_)
          · dsimp only [gluedMat]; rw [gluedRowFactor_azToFull, gluedRowFactor_azToFull]; simp
          · dsimp only [gluedMat]; rw [gluedRowFactor_splitVarY, gluedRowFactor_azToFull]
            simp [mul_comm]
    · by_cases h1 : u.val < nA
      · let p : Fin (nA + nZ) := ⟨u.val, by omega⟩
        have hu : u = azToFull (nB := nB) p := by apply Fin.ext; dsimp only [azToFull, p]; simp [h1]
        rw [hu]
        have hc0 : 1 - gluedMat W y 0 (azToFull (nB := nB) p).succ = 1 - W 0 p.succ := by
          dsimp only [gluedMat]; rw [gluedRowFactor_azToFull]; simp [gluedRowFactor]
        rw [hc0]
        refine inConePoly_glued_of_az hnegB hy (hP.col_neg p)
          (fun k hzk => by rw [(hP.diag_eq _).2.1, hZ0 k hzk, hZcol0 k p hzk, sub_self]) _
          (fun i => ?_) (fun j => ?_)
        · dsimp only [gluedMat]; rw [gluedRowFactor_azToFull, gluedRowFactor_azToFull]
          simp [gluedRowFactor]
        · dsimp only [gluedMat]; rw [gluedRowFactor_splitVarY, gluedRowFactor_azToFull]
          simp [gluedRowFactor, hP.norm_zero]; ring
      · by_cases h2 : u.val < nA + nB
        · let j₀ : Fin nB := ⟨u.val - nA, by omega⟩
          have hu : u = splitVarY nA nB nZ j₀ := Fin.ext (by dsimp only [splitVarY, j₀]; omega)
          rw [hu]
          cases hyj : y j₀ with
          | true =>
              have h0 : 1 - gluedMat W y 0 (splitVarY nA nB nZ j₀).succ = 0 := by
                dsimp only [gluedMat]; rw [gluedRowFactor_splitVarY]
                simp [gluedRowFactor, hP.norm_zero, hyj, boolToRat]
              have hcol : ∀ v : Fin (nA + nB + nZ), gluedMat W y v.succ 0 -
                  gluedMat W y v.succ (splitVarY nA nB nZ j₀).succ = 0 := fun v => by
                dsimp only [gluedMat]; rw [gluedRowFactor_splitVarY]
                simp [gluedRowFactor, hyj, boolToRat]
              rw [h0]
              refine ⟨le_refl 0, fun v => by dsimp only; rw [hcol v]; exact ⟨le_refl 0, le_refl 0⟩,
                fun hlt => False.elim (lt_irrefl 0 hlt)⟩
          | false =>
              have h0 : 1 - gluedMat W y 0 (splitVarY nA nB nZ j₀).succ = gluedMat W y 0 0 := by
                dsimp only [gluedMat]; rw [gluedRowFactor_splitVarY]
                simp [gluedRowFactor, hP.norm_zero, hyj, boolToRat]
              have hcol : (fun v : Fin (nA + nB + nZ) => gluedMat W y v.succ 0 -
                  gluedMat W y v.succ (splitVarY nA nB nZ j₀).succ) =
                  (fun v : Fin (nA + nB + nZ) => gluedMat W y v.succ 0) := funext fun v => by
                dsimp only [gluedMat]; rw [gluedRowFactor_splitVarY]
                simp [gluedRowFactor, hyj, boolToRat]
              rw [h0, hcol]; exact hcol0_glued
        · let k₀ : Fin nZ := ⟨u.val - (nA + nB), by omega⟩
          let p : Fin (nA + nZ) := azVarZ k₀
          have hu : u = azToFull (nB := nB) p := by
            apply Fin.ext; dsimp only [azToFull, p, azVarZ]
            have hge : ¬ (nA + k₀.val < nA) := by omega
            simp only [hge, ↓reduceDIte]; dsimp only [k₀]; omega
          rw [hu]
          have hc0 : 1 - gluedMat W y 0 (azToFull (nB := nB) p).succ = 1 - W 0 p.succ := by
            dsimp only [gluedMat]; rw [gluedRowFactor_azToFull]; simp [gluedRowFactor]
          rw [hc0]
          refine inConePoly_glued_of_az hnegB hy (hP.col_neg p)
            (fun k hzk => by rw [(hP.diag_eq _).2.1, hZ0 k hzk, hZcol0 k p hzk, sub_self]) _
            (fun i => ?_) (fun j => ?_)
          · dsimp only [gluedMat]; rw [gluedRowFactor_azToFull, gluedRowFactor_azToFull]
            simp [gluedRowFactor]
          · dsimp only [gluedMat]; rw [gluedRowFactor_splitVarY, gluedRowFactor_azToFull]
            simp [gluedRowFactor, hP.norm_zero]; ring
  exact ⟨hLS, ⟨gluedMat W y, hLS⟩⟩

/-- **Dash's Semidefinite `LS₊` Product-Matrix Gluing Theorem (`lsPlus_product_matrix_gluing`):**
Adding `IsRatSOSPSD W` elevates `gluedMat W y` to a full `PSDProtectionWitness` in
`LSPlusMatPolytope 1 (cnfToPolySystem S.toCNF)`. -/
theorem lsPlus_product_matrix_gluing {nA nB nZ : Nat} {S : SplitCNF nA nB nZ}
    (hnegB : SplitCNF.zNegOnlyInB S) {W : Fin (nA + nZ + 1) → Fin (nA + nZ + 1) → ℚ}
    {z : Assignment nZ} (hW : SplitAZProtected S W z) (hpsd : IsRatSOSPSD W)
    {y : Assignment nB} (hy : S.evalB y z = true) :
    PSDProtectionWitness (FracSol (cnfToPolySystem S.toCNF)) (gluedMat W y) (gluedPoint W y) ∧
    LSPlusMatPolytope 1 (cnfToPolySystem S.toCNF) (gluedPoint W y) := by
  have hLS := (ls_product_matrix_gluing hnegB hW hy).1
  have hWpsd : PSDProtectionWitness (FracSol (cnfToPolySystem S.toCNF))
      (gluedMat W y) (gluedPoint W y) := ⟨hLS, gluedMat_psd hpsd y⟩
  exact ⟨hWpsd, ⟨gluedMat W y, hWpsd⟩⟩

/-! ## Section 3: Polytope Soundness and Round-`0`/`1` Monotone LP/SDP Interpolation -/

private def lsStepToLSPS {n : Nat} : LSStep n → LSPSStep n
  | .axiomClause c => .axiomPoly (cpLineqToQMLPoly (clauseToCPLineq c))
  | .axiomLit l => .axiomLit l
  | .axiomOne => .axiomOne
  | .add i j => .add i j
  | .scale k i => .scale (k : ℚ) i
  | .liftLit l i => .liftLit l i
  | .projectLinear i => .projectLinear i

private theorem qmlSemDeg_ofMLPoly_le_s {n : Nat} (p : MLPoly n) :
    qmlSemDeg (QMLPoly.ofMLPoly p) ≤ p.semDeg := by
  rw [qmlSemDeg_le_iff]
  intro m hm
  rw [QMLPoly.coeff_ofMLPoly] at hm
  have hp : p.coeff m ≠ 0 := fun h => hm (by simp [h])
  exact (MLPoly.semDeg_le_iff p p.semDeg).mp (Nat.le_refl _) m hp

private theorem lsStepToLSPS_sim {n : Nat} {cnf : CNF n} (ss : List (LSStep n)) :
    ∀ (prev : List (LSLine n)) (prev' : List (LSPlusLine n)),
      prev.length = prev'.length →
      (∀ i < prev.length,
        (prev'.getD i (.zero n)).poly.Equiv (QMLPoly.ofMLPoly (prev.getD i (LSLine.zero n)).poly) ∧
        (prev'.getD i (.zero n)).degBound = (prev.getD i (LSLine.zero n)).degBound ∧
        (prev'.getD i (.zero n)).round = (prev.getD i (LSLine.zero n)).round) →
      lsStepsValid cnf prev ss = true →
      lspsStepsValid (polySystemToQMLAxioms (cnfToPolySystem cnf)) prev' (ss.map lsStepToLSPS) = true ∧
      ∀ i < (lsRun prev ss).length,
        ((lspsRun prev' (ss.map lsStepToLSPS)).getD i (.zero n)).poly.Equiv
          (QMLPoly.ofMLPoly ((lsRun prev ss).getD i (LSLine.zero n)).poly) ∧
        ((lspsRun prev' (ss.map lsStepToLSPS)).getD i (.zero n)).degBound =
          ((lsRun prev ss).getD i (LSLine.zero n)).degBound ∧
        ((lspsRun prev' (ss.map lsStepToLSPS)).getD i (.zero n)).round =
          ((lsRun prev ss).getD i (LSLine.zero n)).round := by
  induction ss with
  | nil => intro prev prev' _ hprev _; exact ⟨rfl, hprev⟩
  | cons s ss ih =>
      intro prev prev' hlen hprev hval
      simp only [lsStepsValid, Bool.and_eq_true] at hval
      simp only [List.map_cons, lspsStepsValid, Bool.and_eq_true, lspsRun, lsRun]
      have hstep_v : (lsStepToLSPS s).toLSPlusStep.isValid
          (polySystemToQMLAxioms (cnfToPolySystem cnf)) prev' = true := by
        have hsv := hval.1
        cases s with
        | axiomClause c =>
            have hc : c ∈ cnf := of_decide_eq_true hsv
            simp only [lsStepToLSPS, LSPSStep.toLSPlusStep, LSPlusStep.isValid, Bool.and_eq_true,
              decide_eq_true_eq]
            refine ⟨List.mem_map.mpr ⟨clauseToCPLineq c, List.mem_map.mpr ⟨c, hc, rfl⟩, rfl⟩,
              cpLineqToQMLPoly_maxDeg_le _⟩
        | axiomLit _ => rfl
        | axiomOne => rfl
        | add i j =>
            simp only [LSStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            simp only [lsStepToLSPS, LSPSStep.toLSPlusStep, LSPlusStep.isValid, Bool.and_eq_true,
              decide_eq_true_eq, ← hlen]
            exact hsv
        | scale k i =>
            have hi : i < prev.length := of_decide_eq_true hsv
            simp only [lsStepToLSPS, LSPSStep.toLSPlusStep, LSPlusStep.isValid, Bool.and_eq_true,
              decide_eq_true_eq, ← hlen]
            exact ⟨hi, Nat.cast_nonneg k⟩
        | liftLit l i =>
            simp only [LSStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            simp only [lsStepToLSPS, LSPSStep.toLSPlusStep, LSPlusStep.isValid, Bool.and_eq_true,
              decide_eq_true_eq, ← hlen]
            exact ⟨hsv.1, (hprev i hsv.1).2.1 ▸ hsv.2⟩
        | projectLinear i =>
            simp only [LSStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            simp only [lsStepToLSPS, LSPSStep.toLSPlusStep, LSPlusStep.isValid, Bool.and_eq_true,
              decide_eq_true_eq, ← hlen]
            refine ⟨hsv.1, ?_⟩
            rw [qmlSemDeg_eq_of_equiv (hprev i hsv.1).1]
            exact le_trans (qmlSemDeg_ofMLPoly_le_s _) hsv.2
      have hline : ((lsStepToLSPS s).toLSPlusStep.evalLine prev').poly.Equiv
            (QMLPoly.ofMLPoly (s.evalLine prev).poly) ∧
          ((lsStepToLSPS s).toLSPlusStep.evalLine prev').degBound = (s.evalLine prev).degBound ∧
          ((lsStepToLSPS s).toLSPlusStep.evalLine prev').round = (s.evalLine prev).round := by
        have hsv := hval.1
        cases s with
        | axiomClause c =>
            exact ⟨(ofClause_equiv_cpLineqToQMLPoly c).symm, rfl, rfl⟩
        | axiomLit l => exact ⟨QMLPoly.Equiv.refl _, rfl, rfl⟩
        | axiomOne => exact ⟨QMLPoly.Equiv.refl _, rfl, rfl⟩
        | add i j =>
            simp only [LSStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            have hi := hprev i hsv.1; have hj := hprev j hsv.2
            refine ⟨?_, ?_, ?_⟩
            · dsimp only [lsStepToLSPS, LSPSStep.toLSPlusStep, LSPlusStep.evalLine, LSStep.evalLine]
              exact (QMLPoly.compress_equiv _).trans
                ((QMLPoly.equiv_add hi.1 hj.1).trans
                  ((QMLPoly.ofMLPoly_add_equiv _ _).symm.trans
                    (QMLPoly.ofMLPoly_equiv_of_equiv (MLPoly.compress_equiv _).symm)))
            · dsimp only [lsStepToLSPS, LSPSStep.toLSPlusStep, LSPlusStep.evalLine, LSStep.evalLine]
              rw [hi.2.1, hj.2.1]
            · dsimp only [lsStepToLSPS, LSPSStep.toLSPlusStep, LSPlusStep.evalLine, LSStep.evalLine]
              rw [hi.2.2, hj.2.2]
        | scale k i =>
            have hlt : i < prev.length := of_decide_eq_true hsv
            have hi := hprev i hlt
            refine ⟨?_, ?_, ?_⟩
            · dsimp only [lsStepToLSPS, LSPSStep.toLSPlusStep, LSPlusStep.evalLine, LSStep.evalLine]
              refine (QMLPoly.compress_equiv _).trans
                ((QMLPoly.equiv_scale (k : ℚ) hi.1).trans ?_)
              refine qmlPoly_equiv_of_forall_eval fun a => ?_
              rw [QMLPoly.evalQ_scale, QMLPoly.evalQ_ofMLPoly, QMLPoly.evalQ_ofMLPoly,
                MLPoly.eval_eq_of_equiv (MLPoly.compress_equiv _), MLPoly.eval_scale]
              push_cast; rfl
            · dsimp only [lsStepToLSPS, LSPSStep.toLSPlusStep, LSPlusStep.evalLine, LSStep.evalLine]
              exact hi.2.1
            · dsimp only [lsStepToLSPS, LSPSStep.toLSPlusStep, LSPlusStep.evalLine, LSStep.evalLine]
              exact hi.2.2
        | liftLit l i =>
            simp only [LSStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            have hi := hprev i hsv.1
            refine ⟨?_, rfl, ?_⟩
            · dsimp only [lsStepToLSPS, LSPSStep.toLSPlusStep, LSPlusStep.evalLine, LSStep.evalLine]
              refine (QMLPoly.compress_equiv _).trans
                ((QMLPoly.equiv_mul (QMLPoly.Equiv.refl _) hi.1).trans ?_)
              refine qmlPoly_equiv_of_forall_eval fun a => ?_
              rw [QMLPoly.evalQ_mul, QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, QMLPoly.evalQ_ofMLPoly,
                QMLPoly.evalQ_ofMLPoly, MLPoly.eval_eq_of_equiv (MLPoly.compress_equiv _),
                MLPoly.eval_mul]
              push_cast; rfl
            · dsimp only [lsStepToLSPS, LSPSStep.toLSPlusStep, LSPlusStep.evalLine, LSStep.evalLine]
              rw [hi.2.2]
        | projectLinear i =>
            simp only [LSStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            have hi := hprev i hsv.1
            refine ⟨?_, rfl, ?_⟩
            · dsimp only [lsStepToLSPS, LSPSStep.toLSPlusStep, LSPlusStep.evalLine, LSStep.evalLine]
              exact (QMLPoly.compress_equiv _).trans
                (hi.1.trans (QMLPoly.ofMLPoly_equiv_of_equiv (MLPoly.compress_equiv _).symm))
            · dsimp only [lsStepToLSPS, LSPSStep.toLSPlusStep, LSPlusStep.evalLine, LSStep.evalLine]
              exact hi.2.2
      have hrec := ih (prev ++ [s.evalLine prev])
        (prev' ++ [(lsStepToLSPS s).toLSPlusStep.evalLine prev'])
        (by simp [hlen]) (fun i hi => ?_) hval.2
      · exact ⟨⟨hstep_v, hrec.1⟩, hrec.2⟩
      · rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < prev.length
        · have hlt' : i < prev'.length := hlen ▸ hlt
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
            List.getElem?_append_left hlt']
          exact hprev i hlt
        · have heq : i = prev.length := by omega
          subst heq
          have hp1 : (prev' ++ [(lsStepToLSPS s).toLSPlusStep.evalLine prev']).getD prev.length
              (.zero n) = (lsStepToLSPS s).toLSPlusStep.evalLine prev' := by
            rw [hlen]; simp only [List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
          have hp2 : (prev ++ [s.evalLine prev]).getD prev.length (LSLine.zero n) =
              s.evalLine prev := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [hp1, hp2]; exact hline

private theorem evalPointQ_zero_s {n : Nat} (y : Fin n → ℚ) :
    evalPointQ y (QMLPoly.zero n) = 0 := by
  dsimp only [evalPointQ]
  rw [QMLPoly.coeff_zero, ← qSum_eq_saRatSum, qSum_zero_s (fun _ _ => by simp), add_zero]

private theorem evalPointQ_one_s {n : Nat} (y : Fin n → ℚ) :
    evalPointQ y (QMLPoly.one n) = 1 := by
  dsimp only [evalPointQ]
  have h1 : (QMLPoly.one n).coeff (Monomial.one n) = 1 := by simp
  have hv : ∀ i : Fin n, (QMLPoly.one n).coeff (Monomial.var i) = 0 := fun i => by
    have hne : Monomial.one n ≠ Monomial.var i := fun h => by
      have hv := congrArg Monomial.vars h; simp [Monomial.var, Monomial.one] at hv
    unfold QMLPoly.one QMLPoly.coeff
    rw [← qSum_eq_saRatSum, qSum_cons_s, qSum_nil_s, add_zero]
    simp [hne]
  rw [h1, ← qSum_eq_saRatSum, qSum_zero_s (fun i _ => by rw [hv i, zero_mul]), add_zero]

/-- **Soundness of Dynamic Linear `LSProof` Against `LSPolytope r` (`lsProof_sound_lsPolytope`):**
any surviving point `y ∈ LSPolytope r (cnfToPolySystem cnf)` forces `¬ π.rounds ≤ r`. -/
theorem lsProof_sound_lsPolytope {n r : Nat} {cnf : CNF n} (π : LSProof cnf)
    {y : Fin n → ℚ} (hy : LSPolytope r (cnfToPolySystem cnf) y) : ¬ π.rounds ≤ r := by
  intro hr
  have hsim := lsStepToLSPS_sim π.steps [] [] rfl
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) π.valid
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlen : (lsRun [] π.steps).length = π.steps.length := by
    rw [lsRun_length, List.length_nil, Nat.zero_add]
  have hlt : π.steps.length - 1 < (lsRun [] π.steps).length := by omega
  have hlast := hsim.2 (π.steps.length - 1) hlt
  have href := (MLPoly.equivBool_eq_true_iff _ _).mp π.last_refutes
  have hconst_eq : ((lspsRun [] (π.steps.map lsStepToLSPS)).getD (π.steps.length - 1) (.zero n)).poly.Equiv
      (QMLPoly.const n (-(π.denom : ℚ))) := by
    refine hlast.1.trans ((QMLPoly.ofMLPoly_equiv_of_equiv href).trans ?_)
    refine qmlPoly_equiv_of_forall_eval fun a => ?_
    rw [QMLPoly.evalQ_ofMLPoly, QMLPoly.evalQ_const, MLPoly.eval_const]
    push_cast; rfl
  have hsem0 : qmlSemDeg ((lspsRun [] (π.steps.map lsStepToLSPS)).getD
      (π.steps.length - 1) (.zero n)).poly ≤ 1 := by
    rw [qmlSemDeg_eq_of_equiv hconst_eq]
    rw [qmlSemDeg_le_iff]; intro m hm
    rw [QMLPoly.coeff_const] at hm
    by_cases h1 : m = Monomial.one n
    · subst h1; simp [Monomial.one, Monomial.deg]
    · simp [h1] at hm
  let psSteps : List (LSPSStep n) :=
    π.steps.map lsStepToLSPS ++ [.projectLinear (π.steps.length - 1)]
  have hpsRun_len : ∀ (prev : List (LSPlusLine n)) (ss : List (LSPSStep n)),
      (lspsRun prev ss).length = prev.length + ss.length := by
    intro prev ss
    induction ss generalizing prev with
    | nil => simp [lspsRun]
    | cons s ss ih => simp [lspsRun, ih]; omega
  have hpsValid_append : ∀ (ax : List (QMLPoly n)) (prev : List (LSPlusLine n))
      (ss : List (LSPSStep n)) (s : LSPSStep n),
      lspsStepsValid ax prev (ss ++ [s]) =
        (lspsStepsValid ax prev ss && s.toLSPlusStep.isValid ax (lspsRun prev ss)) := by
    intro ax prev ss s
    induction ss generalizing prev with
    | nil => simp [lspsStepsValid, lspsRun]
    | cons t ts ih => simp [lspsStepsValid, lspsRun, ih, Bool.and_assoc]
  have hpsRun_snoc : ∀ (prev : List (LSPlusLine n)) (ss : List (LSPSStep n)) (s : LSPSStep n),
      (lspsRun prev (ss ++ [s])).getD (prev.length + ss.length) (.zero n) =
        s.toLSPlusStep.evalLine (lspsRun prev ss) := by
    intro prev ss s
    induction ss generalizing prev with
    | nil =>
        simp only [List.nil_append, lspsRun, List.length_nil, Nat.add_zero,
          List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    | cons t ts ih =>
        have h := ih (prev ++ [t.toLSPlusStep.evalLine prev])
        simpa [lspsRun, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  have hD : LSPSRoundDeriv (cnfToPolySystem cnf) r (QMLPoly.const n (-(π.denom : ℚ))) := {
    steps := psSteps
    valid := by
      dsimp only [psSteps]
      rw [hpsValid_append, hsim.1, Bool.true_and]
      simp only [LSPSStep.toLSPlusStep, LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
        hpsRun_len, List.length_nil, Nat.zero_add, List.length_map]
      exact ⟨by omega, hsem0⟩
    nonempty := by simp [psSteps]
    last_linear := by
      dsimp only [psSteps]
      have hidx : (π.steps.map lsStepToLSPS ++ [LSPSStep.projectLinear (π.steps.length - 1)]).length - 1 =
          ([] : List (LSPlusLine n)).length + (π.steps.map lsStepToLSPS).length := by simp
      rw [hidx, hpsRun_snoc]
      simp [LSPSStep.toLSPlusStep, LSPlusStep.evalLine]
    last_round_le := by
      dsimp only [psSteps]
      have hidx : (π.steps.map lsStepToLSPS ++ [LSPSStep.projectLinear (π.steps.length - 1)]).length - 1 =
          ([] : List (LSPlusLine n)).length + (π.steps.map lsStepToLSPS).length := by simp
      rw [hidx, hpsRun_snoc]
      dsimp only [LSPSStep.toLSPlusStep, LSPlusStep.evalLine]
      rw [hlast.2.2]
      exact hr
    derives_target := by
      dsimp only [psSteps]
      have hidx : (π.steps.map lsStepToLSPS ++ [LSPSStep.projectLinear (π.steps.length - 1)]).length - 1 =
          ([] : List (LSPlusLine n)).length + (π.steps.map lsStepToLSPS).length := by simp
      rw [hidx, hpsRun_snoc]
      dsimp only [LSPSStep.toLSPlusStep, LSPlusStep.evalLine]
      exact (QMLPoly.compress_equiv _).trans hconst_eq
  }
  have hnn := lspsDeriv_sound_lsPolytope hD y hy
  have hconst_eval : evalPointQ y (QMLPoly.const n (-(π.denom : ℚ))) = -(π.denom : ℚ) := by
    have heq : (QMLPoly.const n (-(π.denom : ℚ))).Equiv ((QMLPoly.one n).scale (-(π.denom : ℚ))) :=
      qmlPoly_equiv_of_forall_eval fun a => by simp
    rw [evalPointQ_eq_of_equiv y heq, evalPointQ_scale, evalPointQ_one_s, mul_one]
  rw [hconst_eval] at hnn
  have hdp : (0 : ℚ) < (π.denom : ℚ) := Nat.cast_pos.mpr π.denom_pos
  linarith

private theorem qmlSemDeg_qlineq_le_one {n : Nat} (l : QLineq n) :
    qmlSemDeg l.toQMLPoly ≤ 1 :=
  le_trans (qmlSemDeg_le_maxDeg _) (QLineq.toQMLPoly_maxDeg_le l)

private theorem evalPointQ_inConePoly_s {n : Nat} {K : (Fin n → ℚ) → Prop}
    {c₀ : ℚ} {c : Fin n → ℚ} (hcone : InConePoly K c₀ c)
    {p : QMLPoly n} (hK : ∀ z, K z → 0 ≤ evalPointQ z p) :
    0 ≤ c₀ * p.coeff (Monomial.one n) +
      SheraliAdamsCore.ratSum (List.finRange n) (fun i => c i * p.coeff (Monomial.var i)) := by
  rcases lt_or_eq_of_le hcone.1 with hcpos | hc0
  · have hz := hK (fun i => c i / c₀) (hcone.2.2 hcpos)
    dsimp only [evalPointQ] at hz
    have hmul : 0 ≤ c₀ * (p.coeff (Monomial.one n) +
        SheraliAdamsCore.ratSum (List.finRange n) (fun i => p.coeff (Monomial.var i) * (c i / c₀))) :=
      mul_nonneg (le_of_lt hcpos) hz
    have heq : c₀ * (p.coeff (Monomial.one n) +
        SheraliAdamsCore.ratSum (List.finRange n) (fun i => p.coeff (Monomial.var i) * (c i / c₀))) =
        c₀ * p.coeff (Monomial.one n) +
        SheraliAdamsCore.ratSum (List.finRange n) (fun i => c i * p.coeff (Monomial.var i)) := by
      rw [mul_add]
      congr 1
      rw [← qSum_eq_saRatSum, ← qSum_eq_saRatSum, ← qSum_mul_left_s]
      refine qSum_congr_s fun i _ => ?_
      have hne : c₀ ≠ 0 := ne_of_gt hcpos
      field_simp [hne]
    linarith
  · have hcz : ∀ i : Fin n, c i = 0 := fun i => by
      have hi := hcone.2.1 i; rw [← hc0] at hi; linarith
    rw [← hc0, zero_mul, zero_add, ← qSum_eq_saRatSum]
    rw [qSum_zero_s fun i _ => by rw [hcz i, zero_mul]]

private theorem maxTermRound_le_s {α : Type} {n : Nat} (getIdx : α → Nat) (off : Nat)
    (prev : List (LSPlusDAGLine n)) :
    ∀ (xs : List α), ∀ t ∈ xs, (prev.getD (getIdx t) (.zero n)).round + off ≤
      maxTermRound getIdx off prev xs
  | [], _, h => absurd h List.not_mem_nil
  | x :: xs, t, h => by
      dsimp only [maxTermRound]
      rcases List.mem_cons.mp h with rfl | ht
      · exact le_max_left _ _
      · exact le_trans (maxTermRound_le_s getIdx off prev xs t ht) (le_max_right _ _)

private theorem evalPointQ_linTerms_eq {n : Nat} (prev : List (QLineq n)) (lin : List (ℚ × Nat))
    (y : Fin n → ℚ) :
    evalPointQ y (linTermsPoly prev lin) =
      qSum lin (fun t => t.1 * evalPointQ y (prev.getD t.2 (.zero n)).toQMLPoly) := by
  induction lin with
  | nil => simp [linTermsPoly, evalPointQ_zero_s, qSum_nil_s]
  | cons t ts ih =>
      simp only [linTermsPoly, List.foldr_cons, evalPointQ_add, evalPointQ_scale, qSum_cons_s]
      rw [← ih]; rfl

private theorem evalMomentQ_linTerms_eq {n : Nat} (Y : Fin (n + 1) → Fin (n + 1) → ℚ)
    (prev : List (QLineq n)) (lin : List (ℚ × Nat)) :
    evalMomentQ Y (linTermsPoly prev lin) =
      qSum lin (fun t => t.1 * evalMomentQ Y (prev.getD t.2 (.zero n)).toQMLPoly) := by
  induction lin with
  | nil =>
      have hz : evalMomentQ Y (QMLPoly.zero n) = 0 := by
        dsimp only [evalMomentQ]
        rw [QMLPoly.coeff_zero, zero_mul, ← qSum_eq_saRatSum, ← qSum_eq_saRatSum,
          qSum_zero_s (fun _ _ => by simp), qSum_zero_s (fun _ _ => by simp)]; ring
      simp [linTermsPoly, hz, qSum_nil_s]
  | cons t ts ih =>
      simp only [linTermsPoly, List.foldr_cons, evalMomentQ_add, evalMomentQ_scale, qSum_cons_s]
      rw [← ih]; rfl

private theorem evalMomentQ_liftTerms_eq {n : Nat} (Y : Fin (n + 1) → Fin (n + 1) → ℚ)
    (prev : List (QLineq n)) (sign : Bool) (terms : List (ℚ × Fin n × Nat)) :
    evalMomentQ Y (liftTermsPoly prev sign terms) =
      qSum terms (fun t => t.1 * evalMomentQ Y
        ((QMLPoly.ofLit ⟨t.2.1, sign⟩).mul (prev.getD t.2.2 (.zero n)).toQMLPoly)) := by
  induction terms with
  | nil =>
      have hz : evalMomentQ Y (QMLPoly.zero n) = 0 := by
        dsimp only [evalMomentQ]
        rw [QMLPoly.coeff_zero, zero_mul, ← qSum_eq_saRatSum, ← qSum_eq_saRatSum,
          qSum_zero_s (fun _ _ => by simp), qSum_zero_s (fun _ _ => by simp)]; ring
      simp [liftTermsPoly, hz, qSum_nil_s]
  | cons t ts ih =>
      simp only [liftTermsPoly, List.foldr_cons, evalMomentQ_add, evalMomentQ_scale, qSum_cons_s]
      rw [← ih]; rfl

private theorem lsDAGSteps_sound_lsPolytope {n : Nat} (cnf : CNF n) :
    ∀ (r : Nat) (steps : List (LSPlusDAGStep n)),
      lsPlusDAGStepsValid cnf [] steps = true →
      steps.all LSPlusDAGStep.isLinearLS = true →
      ∀ (i : Nat), i < (lsPlusDAGRun [] steps).length →
        ((lsPlusDAGRun [] steps).getD i (.zero n)).round ≤ r →
        ∀ y : Fin n → ℚ, LSPolytope r (cnfToPolySystem cnf) y →
          0 ≤ evalPointQ y ((lsPlusDAGRun [] steps).getD i (.zero n)).ineq.toQMLPoly := by
  intro r
  induction r with
  | zero =>
      intro steps hval hlin i hi hr y hy
      have hinv : ∀ (ss : List (LSPlusDAGStep n)) (prev : List (LSPlusDAGLine n)),
          lsPlusDAGStepsValid cnf prev ss = true →
          ss.all LSPlusDAGStep.isLinearLS = true →
          (∀ j < prev.length, (prev.getD j (.zero n)).round ≤ 0 →
            0 ≤ evalPointQ y (prev.getD j (.zero n)).ineq.toQMLPoly) →
          ∀ j < (lsPlusDAGRun prev ss).length,
            ((lsPlusDAGRun prev ss).getD j (.zero n)).round ≤ 0 →
            0 ≤ evalPointQ y ((lsPlusDAGRun prev ss).getD j (.zero n)).ineq.toQMLPoly := by
        intro ss
        induction ss with
        | nil => intro prev _ _ hp j hj hjr; exact hp j hj hjr
        | cons s rest ihr =>
            intro prev hv hl hp j hj hjr
            simp only [lsPlusDAGStepsValid, List.all_cons, Bool.and_eq_true] at hv hl
            refine ihr (prev ++ [s.evalLine prev]) hv.2 hl.2 (fun k hk hkr => ?_) j hj hjr
            rw [List.length_append, List.length_singleton] at hk
            by_cases hlt : k < prev.length
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] at hkr ⊢
              exact hp k hlt hkr
            · have heq : k = prev.length := by omega
              subst heq
              have hget : (prev ++ [s.evalLine prev]).getD prev.length (.zero n) =
                  s.evalLine prev := by
                simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                  Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
              rw [hget] at hkr ⊢
              cases s with
              | axiomClause c =>
                  have hc : c ∈ cnf := of_decide_eq_true hv.1
                  dsimp only [LSPlusDAGStep.evalLine]
                  rw [evalPointQ_eq_of_equiv y (QLineq.ofClause_toQMLPoly_equiv c),
                    evalPointQ_eq_of_equiv y (ofClause_equiv_cpLineqToQMLPoly c),
                    evalPointQ_cpLineqToQMLPoly_nonneg_iff]
                  exact hy.2 (clauseToCPLineq c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
              | axiomNonneg v =>
                  dsimp only [LSPlusDAGStep.evalLine]
                  have heqv : (QLineq.varNonneg v).toQMLPoly.Equiv (QMLPoly.ofLit ⟨v, true⟩) :=
                    qmlPoly_equiv_of_forall_eval fun a => by
                      rw [QLineq.toQMLPoly_evalQ, QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval]
                      dsimp only [QLineq.evalBool, QLineq.varNonneg, Lit.eval]
                      have hc : qSum (List.finRange n)
                          (fun w => if a w = true then if w = v then (1 : ℚ) else 0 else 0) =
                          qSum (List.finRange n)
                            (fun w => if w = v then if a v = true then (1 : ℚ) else 0 else 0) :=
                        qSum_congr_s fun w _ => by
                          by_cases hw : w = v
                          · subst hw; simp
                          · simp [hw]
                      rw [hc, qSum_ite_eq_nodup_s v _ (List.nodup_finRange n) (List.mem_finRange v)]
                      by_cases hav : a v = true <;> simp [hav]
                  rw [evalPointQ_eq_of_equiv y heqv]
                  exact evalPointQ_ofLit_nonneg hy.1 ⟨v, true⟩
              | axiomUpper v =>
                  dsimp only [LSPlusDAGStep.evalLine]
                  have heqv : (QLineq.varUpper v).toQMLPoly.Equiv (QMLPoly.ofLit ⟨v, false⟩) :=
                    qmlPoly_equiv_of_forall_eval fun a => by
                      rw [QLineq.toQMLPoly_evalQ, QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval]
                      dsimp only [QLineq.evalBool, QLineq.varUpper, Lit.eval]
                      have hc : qSum (List.finRange n)
                          (fun w => if a w = true then if w = v then (-1 : ℚ) else 0 else 0) =
                          qSum (List.finRange n)
                            (fun w => if w = v then if a v = true then (-1 : ℚ) else 0 else 0) :=
                        qSum_congr_s fun w _ => by
                          by_cases hw : w = v
                          · subst hw; simp
                          · simp [hw]
                      rw [hc, qSum_ite_eq_nodup_s v _ (List.nodup_finRange n) (List.mem_finRange v)]
                      by_cases hav : a v = true <;> simp [hav]
                  rw [evalPointQ_eq_of_equiv y heqv]
                  exact evalPointQ_ofLit_nonneg hy.1 ⟨v, false⟩
              | axiomOne =>
                  dsimp only [LSPlusDAGStep.evalLine]
                  have heqv : (QLineq.one n).toQMLPoly.Equiv (QMLPoly.one n) :=
                    qmlPoly_equiv_of_forall_eval fun a => by
                      rw [QLineq.toQMLPoly_evalQ, QMLPoly.evalQ_one]
                      dsimp only [QLineq.evalBool, QLineq.one]
                      rw [qSum_zero_s fun _ _ => by simp]; norm_num
                  rw [evalPointQ_eq_of_equiv y heqv, evalPointQ_one_s]; exact zero_le_one
              | combine lin lp ln sq target =>
                  have hsq_nil : sq = [] := List.isEmpty_iff.mp hl.1
                  subst hsq_nil
                  have hlp_nil : lp = [] := by
                    cases lp with
                    | nil => rfl
                    | cons t ts =>
                        dsimp only [LSPlusDAGStep.evalLine] at hkr
                        have h1 := maxTermRound_le_s (fun x => x.2.2) 1 prev (t :: ts) t
                          List.mem_cons_self
                        omega
                  have hln_nil : ln = [] := by
                    cases ln with
                    | nil => rfl
                    | cons t ts =>
                        dsimp only [LSPlusDAGStep.evalLine] at hkr
                        have h1 := maxTermRound_le_s (fun x => x.2.2) 1 prev (t :: ts) t
                          List.mem_cons_self
                        omega
                  subst hlp_nil; subst hln_nil
                  have hsv := hv.1
                  simp only [LSPlusDAGStep.isValid, Bool.and_eq_true, List.all_eq_true,
                    decide_eq_true_eq, QMLPoly.equivBool_eq_true_iff] at hsv
                  dsimp only [LSPlusDAGStep.evalLine] at hkr ⊢
                  rw [← evalPointQ_eq_of_equiv y hsv.2]
                  dsimp only [LSPlusDAGStep.combinePoly]
                  rw [evalPointQ_add, evalPointQ_add, evalPointQ_add, evalPointQ_linTerms_eq]
                  simp only [liftTermsPoly, sqTermsPoly, List.foldr_nil, evalPointQ_zero_s, add_zero]
                  refine qSum_nonneg_s fun t ht => ?_
                  have htv := hsv.1.1.1.1 t ht
                  have hget : (prev.map LSPlusDAGLine.ineq).getD t.2 (.zero n) =
                      (prev.getD t.2 (.zero n)).ineq := by
                    have hlt2 : t.2 < prev.length := htv.2
                    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                      List.getElem?_eq_getElem hlt2, Option.map_some, Option.getD_some]
                  rw [hget]
                  have htr : (prev.getD t.2 (.zero n)).round ≤ 0 := by
                    have h1 := maxTermRound_le_s Prod.snd 0 prev lin t ht
                    omega
                  exact mul_nonneg htv.1 (hp t.2 htv.2 htr)
      exact hinv steps [] hval hlin (fun _ h => False.elim (Nat.not_lt_zero _ h)) i hi hr
  | succ r' ih =>
      intro steps hval hlin i hi hr y hy
      obtain ⟨Y, hY⟩ := hy
      have hinv : ∀ (ss : List (LSPlusDAGStep n)) (pref : List (LSPlusDAGStep n)),
          lsPlusDAGStepsValid cnf [] (pref ++ ss) = true →
          (pref ++ ss).all LSPlusDAGStep.isLinearLS = true →
          (∀ j < (lsPlusDAGRun [] pref).length,
            ((lsPlusDAGRun [] pref).getD j (.zero n)).round ≤ r' + 1 →
            0 ≤ evalPointQ y ((lsPlusDAGRun [] pref).getD j (.zero n)).ineq.toQMLPoly) →
          ∀ j < (lsPlusDAGRun [] (pref ++ ss)).length,
            ((lsPlusDAGRun [] (pref ++ ss)).getD j (.zero n)).round ≤ r' + 1 →
            0 ≤ evalPointQ y ((lsPlusDAGRun [] (pref ++ ss)).getD j (.zero n)).ineq.toQMLPoly := by
        intro ss
        induction ss with
        | nil => intro pref _ _ hp j hj hjr; simpa using hp j (by simpa using hj) (by simpa using hjr)
        | cons s rest ihr =>
            intro pref hv hl hp j hj hjr
            have hassoc : pref ++ (s :: rest) = (pref ++ [s]) ++ rest := by simp [List.append_assoc]
            rw [hassoc] at hv hl hj hjr ⊢
            refine ihr (pref ++ [s]) hv hl (fun k hk hkr => ?_) j hj hjr
            have hrun_split : lsPlusDAGRun [] (pref ++ [s]) =
                lsPlusDAGRun [] pref ++ [s.evalLine (lsPlusDAGRun [] pref)] := by
              rw [lsPlusDAGRun_append]; rfl
            rw [hrun_split, List.length_append, List.length_singleton] at hk
            by_cases hlt : k < (lsPlusDAGRun [] pref).length
            · rw [hrun_split] at hkr ⊢
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] at hkr ⊢
              exact hp k hlt hkr
            · have heq : k = (lsPlusDAGRun [] pref).length := by omega
              subst heq
              rw [hrun_split] at hkr ⊢
              have hget : (lsPlusDAGRun [] pref ++ [s.evalLine (lsPlusDAGRun [] pref)]).getD
                  (lsPlusDAGRun [] pref).length (.zero n) = s.evalLine (lsPlusDAGRun [] pref) := by
                simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                  Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
              rw [hget] at hkr ⊢
              have hv_pref_s : lsPlusDAGStepsValid cnf [] (pref ++ [s]) = true := by
                rw [lsPlusDAGStepsValid_append] at hv; exact (Bool.and_eq_true _ _).mp hv |>.1
              have hv_pref : lsPlusDAGStepsValid cnf [] pref = true := by
                rw [lsPlusDAGStepsValid_append] at hv_pref_s
                exact (Bool.and_eq_true _ _).mp hv_pref_s |>.1
              have hv_s : s.isValid cnf (lsPlusDAGRun [] pref) = true := by
                rw [lsPlusDAGStepsValid_append] at hv_pref_s
                have h2 := (Bool.and_eq_true _ _).mp hv_pref_s |>.2
                simp only [lsPlusDAGStepsValid, Bool.and_true] at h2; exact h2
              have hl_pref_s : (pref ++ [s]).all LSPlusDAGStep.isLinearLS = true := by
                rw [List.all_append] at hl; exact (Bool.and_eq_true _ _).mp hl |>.1
              have hl_pref : pref.all LSPlusDAGStep.isLinearLS = true := by
                rw [List.all_append] at hl_pref_s; exact (Bool.and_eq_true _ _).mp hl_pref_s |>.1
              have hl_s : s.isLinearLS = true := by
                rw [List.all_append] at hl_pref_s
                have h2 := (Bool.and_eq_true _ _).mp hl_pref_s |>.2
                simp at h2; exact h2
              have hy0 : FracSol (cnfToPolySystem cnf) y :=
                lsPolytope_mono_le (Nat.zero_le (r' + 1)) (cnfToPolySystem cnf) y ⟨Y, hY⟩
              cases s with
              | axiomClause c =>
                  have hc : c ∈ cnf := of_decide_eq_true hv_s
                  dsimp only [LSPlusDAGStep.evalLine]
                  rw [evalPointQ_eq_of_equiv y (QLineq.ofClause_toQMLPoly_equiv c),
                    evalPointQ_eq_of_equiv y (ofClause_equiv_cpLineqToQMLPoly c),
                    evalPointQ_cpLineqToQMLPoly_nonneg_iff]
                  exact hy0.2 (clauseToCPLineq c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
              | axiomNonneg v =>
                  dsimp only [LSPlusDAGStep.evalLine]
                  have heqv : (QLineq.varNonneg v).toQMLPoly.Equiv (QMLPoly.ofLit ⟨v, true⟩) :=
                    qmlPoly_equiv_of_forall_eval fun a => by
                      rw [QLineq.toQMLPoly_evalQ, QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval]
                      dsimp only [QLineq.evalBool, QLineq.varNonneg, Lit.eval]
                      have hc : qSum (List.finRange n)
                          (fun w => if a w = true then if w = v then (1 : ℚ) else 0 else 0) =
                          qSum (List.finRange n)
                            (fun w => if w = v then if a v = true then (1 : ℚ) else 0 else 0) :=
                        qSum_congr_s fun w _ => by
                          by_cases hw : w = v
                          · subst hw; simp
                          · simp [hw]
                      rw [hc, qSum_ite_eq_nodup_s v _ (List.nodup_finRange n) (List.mem_finRange v)]
                      by_cases hav : a v = true <;> simp [hav]
                  rw [evalPointQ_eq_of_equiv y heqv]
                  exact evalPointQ_ofLit_nonneg hy0.1 ⟨v, true⟩
              | axiomUpper v =>
                  dsimp only [LSPlusDAGStep.evalLine]
                  have heqv : (QLineq.varUpper v).toQMLPoly.Equiv (QMLPoly.ofLit ⟨v, false⟩) :=
                    qmlPoly_equiv_of_forall_eval fun a => by
                      rw [QLineq.toQMLPoly_evalQ, QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval]
                      dsimp only [QLineq.evalBool, QLineq.varUpper, Lit.eval]
                      have hc : qSum (List.finRange n)
                          (fun w => if a w = true then if w = v then (-1 : ℚ) else 0 else 0) =
                          qSum (List.finRange n)
                            (fun w => if w = v then if a v = true then (-1 : ℚ) else 0 else 0) :=
                        qSum_congr_s fun w _ => by
                          by_cases hw : w = v
                          · subst hw; simp
                          · simp [hw]
                      rw [hc, qSum_ite_eq_nodup_s v _ (List.nodup_finRange n) (List.mem_finRange v)]
                      by_cases hav : a v = true <;> simp [hav]
                  rw [evalPointQ_eq_of_equiv y heqv]
                  exact evalPointQ_ofLit_nonneg hy0.1 ⟨v, false⟩
              | axiomOne =>
                  dsimp only [LSPlusDAGStep.evalLine]
                  have heqv : (QLineq.one n).toQMLPoly.Equiv (QMLPoly.one n) :=
                    qmlPoly_equiv_of_forall_eval fun a => by
                      rw [QLineq.toQMLPoly_evalQ, QMLPoly.evalQ_one]
                      dsimp only [QLineq.evalBool, QLineq.one]
                      rw [qSum_zero_s fun _ _ => by simp]; norm_num
                  rw [evalPointQ_eq_of_equiv y heqv, evalPointQ_one_s]; exact zero_le_one
              | combine lin lp ln sq target =>
                  have hsq_nil : sq = [] := List.isEmpty_iff.mp hl_s
                  subst hsq_nil
                  simp only [LSPlusDAGStep.isValid, Bool.and_eq_true, List.all_eq_true,
                    decide_eq_true_eq, QMLPoly.equivBool_eq_true_iff] at hv_s
                  dsimp only [LSPlusDAGStep.evalLine] at hkr ⊢
                  rw [← evalMomentQ_of_semDeg_le_one hY.norm_zero (fun v => (hY.diag_eq v).1)
                    (qmlSemDeg_qlineq_le_one target)]
                  rw [← evalMomentQ_eq_of_equiv Y hv_s.2]
                  dsimp only [LSPlusDAGStep.combinePoly]
                  rw [evalMomentQ_add, evalMomentQ_add, evalMomentQ_add,
                    evalMomentQ_linTerms_eq, evalMomentQ_liftTerms_eq, evalMomentQ_liftTerms_eq]
                  have hsq0 : evalMomentQ Y (sqTermsPoly ([] : List (ℚ × AffineForm n))) = 0 := by
                    dsimp only [sqTermsPoly, List.foldr_nil, evalMomentQ]
                    rw [QMLPoly.coeff_zero, zero_mul, ← qSum_eq_saRatSum, ← qSum_eq_saRatSum,
                      qSum_zero_s (fun _ _ => by simp), qSum_zero_s (fun _ _ => by simp)]; ring
                  rw [hsq0, add_zero]
                  refine add_nonneg (add_nonneg ?_ ?_) ?_
                  · refine qSum_nonneg_s fun t ht => ?_
                    have htv := hv_s.1.1.1.1 t ht
                    have hget : ((lsPlusDAGRun [] pref).map LSPlusDAGLine.ineq).getD t.2 (.zero n) =
                        ((lsPlusDAGRun [] pref).getD t.2 (.zero n)).ineq := by
                      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                        List.getElem?_eq_getElem htv.2, Option.map_some, Option.getD_some]
                    rw [hget, evalMomentQ_of_semDeg_le_one hY.norm_zero
                      (fun v => (hY.diag_eq v).1) (qmlSemDeg_qlineq_le_one _)]
                    have htr : ((lsPlusDAGRun [] pref).getD t.2 (.zero n)).round ≤ r' + 1 := by
                      have h1 := maxTermRound_le_s Prod.snd 0 (lsPlusDAGRun [] pref) lin t ht
                      omega
                    exact mul_nonneg htv.1 (hp t.2 htv.2 htr)
                  · refine qSum_nonneg_s fun t ht => ?_
                    have htv := hv_s.1.1.1.2 t ht
                    have hget : ((lsPlusDAGRun [] pref).map LSPlusDAGLine.ineq).getD t.2.2 (.zero n) =
                        ((lsPlusDAGRun [] pref).getD t.2.2 (.zero n)).ineq := by
                      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                        List.getElem?_eq_getElem htv.2, Option.map_some, Option.getD_some]
                    rw [hget, evalMomentQ_liftLit_of_semDeg_le_one hY.symm hY.norm_zero hY.diag_eq
                      ⟨t.2.1, true⟩ (qmlSemDeg_qlineq_le_one _)]
                    simp only [↓reduceIte]
                    have htr : ((lsPlusDAGRun [] pref).getD t.2.2 (.zero n)).round ≤ r' := by
                      have h1 := maxTermRound_le_s (fun x => x.2.2) 1 (lsPlusDAGRun [] pref) lp t ht
                      omega
                    refine mul_nonneg htv.1 (evalPointQ_inConePoly_s (hY.col_pos t.2.1) ?_)
                    intro z' hz'
                    exact ih pref hv_pref hl_pref t.2.2 htv.2 htr z' hz'
                  · refine qSum_nonneg_s fun t ht => ?_
                    have htv := hv_s.1.1.2 t ht
                    have hget : ((lsPlusDAGRun [] pref).map LSPlusDAGLine.ineq).getD t.2.2 (.zero n) =
                        ((lsPlusDAGRun [] pref).getD t.2.2 (.zero n)).ineq := by
                      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                        List.getElem?_eq_getElem htv.2, Option.map_some, Option.getD_some]
                    rw [hget, evalMomentQ_liftLit_of_semDeg_le_one hY.symm hY.norm_zero hY.diag_eq
                      ⟨t.2.1, false⟩ (qmlSemDeg_qlineq_le_one _)]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    have htr : ((lsPlusDAGRun [] pref).getD t.2.2 (.zero n)).round ≤ r' := by
                      have h1 := maxTermRound_le_s (fun x => x.2.2) 1 (lsPlusDAGRun [] pref) ln t ht
                      omega
                    refine mul_nonneg htv.1 (evalPointQ_inConePoly_s (hY.col_neg t.2.1) ?_)
                    intro z' hz'
                    exact ih pref hv_pref hl_pref t.2.2 htv.2 htr z' hz'
      exact hinv steps [] hval hlin (fun _ h => False.elim (Nat.not_lt_zero _ h)) i hi hr

/-- **Soundness of Linear `LSDAGProof` Against `LSPolytope r` (`lsDAGProof_sound_lsPolytope`):**
any surviving point `y ∈ LSPolytope r (cnfToPolySystem cnf)` forces `¬ π.rounds ≤ r`. -/
theorem lsDAGProof_sound_lsPolytope {n r : Nat} {cnf : CNF n} (π : LSDAGProof cnf)
    {y : Fin n → ℚ} (hy : LSPolytope r (cnfToPolySystem cnf) y) : ¬ π.rounds ≤ r := by
  intro hr
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlen : (lsPlusDAGRun [] π.steps).length = π.steps.length := by
    rw [lsPlusDAGRun_length, List.length_nil, Nat.zero_add]
  have hlt : π.steps.length - 1 < (lsPlusDAGRun [] π.steps).length := by omega
  have hnn := lsDAGSteps_sound_lsPolytope cnf r π.steps π.valid π.linear_only
    (π.steps.length - 1) hlt hr y hy
  let lastLine := (lsPlusDAGRun [] π.steps).getD (π.steps.length - 1) (.zero n)
  have hcon := π.last_contra
  simp only [QLineq.isContradiction, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hcon
  have heqv : lastLine.ineq.toQMLPoly.Equiv (QMLPoly.const n (-lastLine.ineq.rhs)) := by
    refine qmlPoly_equiv_of_forall_eval fun a => ?_
    rw [QLineq.toQMLPoly_evalQ, QMLPoly.evalQ_const]
    dsimp only [QLineq.evalBool]
    rw [qSum_zero_s fun v _ => by
      have hv : lastLine.ineq.coeffs v = 0 := hcon.1 v (List.mem_finRange v)
      cases a v <;> simp [hv], zero_sub]
  have hconst_eval : evalPointQ y (QMLPoly.const n (-lastLine.ineq.rhs)) = -lastLine.ineq.rhs := by
    have heq : (QMLPoly.const n (-lastLine.ineq.rhs)).Equiv
        ((QMLPoly.one n).scale (-lastLine.ineq.rhs)) :=
      qmlPoly_equiv_of_forall_eval fun a => by simp
    rw [evalPointQ_eq_of_equiv y heq, evalPointQ_scale, evalPointQ_one_s, mul_one]
  change 0 ≤ evalPointQ y lastLine.ineq.toQMLPoly at hnn
  rw [evalPointQ_eq_of_equiv y heqv, hconst_eval] at hnn
  linarith [hcon.2]

private def mkSDPConstraint {m nZ : Nat} (mCoeff : Fin m → Fin m → ℚ) (rhs : ℚ) :
    MonotoneSDPConstraint m nZ :=
  ⟨mCoeff, fun _ => 0, fun _ => le_refl 0, rhs⟩

private theorem mkSDPConstraint_holds_iff {m nZ : Nat} (mCoeff : Fin m → Fin m → ℚ) (rhs : ℚ)
    (M : Fin m → Fin m → ℚ) (z : Assignment nZ) :
    (mkSDPConstraint (nZ := nZ) mCoeff rhs).Holds M z ↔
      rhs ≤ qSum (List.finRange m) (fun a => qSum (List.finRange m) (fun b => mCoeff a b * M a b)) := by
  dsimp only [MonotoneSDPConstraint.Holds, mkSDPConstraint]
  have hz : qSum (List.finRange nZ) (fun k => (0 : ℚ) * boolToRat (z k)) = 0 :=
    qSum_zero_s fun _ _ => zero_mul _
  rw [hz, add_zero]

private def entrySDP {m nZ : Nat} (a b : Fin m) (s rhs : ℚ) : MonotoneSDPConstraint m nZ :=
  mkSDPConstraint (fun p q => if p = a ∧ q = b then s else 0) rhs

private theorem entrySDP_holds_iff {m nZ : Nat} (a b : Fin m) (s rhs : ℚ)
    (M : Fin m → Fin m → ℚ) (z : Assignment nZ) :
    (entrySDP a b s rhs).Holds M z ↔ rhs ≤ s * M a b := by
  dsimp only [entrySDP]
  rw [mkSDPConstraint_holds_iff]
  have h1 : qSum (List.finRange m) (fun p => qSum (List.finRange m)
      (fun q => (if p = a ∧ q = b then s else 0) * M p q)) = s * M a b := by
    have heq : qSum (List.finRange m) (fun p => qSum (List.finRange m)
        (fun q => (if p = a ∧ q = b then s else 0) * M p q)) =
        qSum (List.finRange m) (fun p => if p = a then
          qSum (List.finRange m) (fun q => if q = b then s * M a b else 0) else 0) := by
      refine qSum_congr_s fun p _ => ?_
      by_cases hp : p = a
      · subst hp; simp only [↓reduceIte]
        refine qSum_congr_s fun q _ => ?_
        by_cases hq : q = b <;> simp [hq]
      · simp only [hp, false_and, ↓reduceIte, zero_mul]
        exact qSum_zero_s fun _ _ => rfl
    rw [heq, qSum_ite_eq_nodup_s a _ (List.nodup_finRange _) (List.mem_finRange _),
      qSum_ite_eq_nodup_s b _ (List.nodup_finRange _) (List.mem_finRange _)]
  rw [h1]

private def diffEntrySDP {m nZ : Nat} (a₁ b₁ a₂ b₂ : Fin m) (rhs : ℚ) :
    MonotoneSDPConstraint m nZ :=
  mkSDPConstraint
    (fun p q => (if p = a₁ ∧ q = b₁ then (1 : ℚ) else 0) +
      (if p = a₂ ∧ q = b₂ then (-1 : ℚ) else 0)) rhs

private theorem diffEntrySDP_holds_iff {m nZ : Nat} (a₁ b₁ a₂ b₂ : Fin m) (rhs : ℚ)
    (M : Fin m → Fin m → ℚ) (z : Assignment nZ) :
    (diffEntrySDP a₁ b₁ a₂ b₂ rhs).Holds M z ↔ rhs ≤ M a₁ b₁ - M a₂ b₂ := by
  dsimp only [diffEntrySDP]
  rw [mkSDPConstraint_holds_iff]
  have hsplit : qSum (List.finRange m) (fun p => qSum (List.finRange m) (fun q =>
      ((if p = a₁ ∧ q = b₁ then (1 : ℚ) else 0) +
        (if p = a₂ ∧ q = b₂ then (-1 : ℚ) else 0)) * M p q)) =
      qSum (List.finRange m) (fun p => qSum (List.finRange m) (fun q =>
        (if p = a₁ ∧ q = b₁ then (1 : ℚ) else 0) * M p q)) +
      qSum (List.finRange m) (fun p => qSum (List.finRange m) (fun q =>
        (if p = a₂ ∧ q = b₂ then (-1 : ℚ) else 0) * M p q)) := by
    rw [← qSum_add_s]; refine qSum_congr_s fun p _ => ?_
    rw [← qSum_add_s]; exact qSum_congr_s fun q _ => by ring
  rw [hsplit]
  have he1 : qSum (List.finRange m) (fun p => qSum (List.finRange m) (fun q =>
      (if p = a₁ ∧ q = b₁ then (1 : ℚ) else 0) * M p q)) = 1 * M a₁ b₁ := by
    have h := (entrySDP_holds_iff (nZ := nZ) a₁ b₁ 1 0 M z)
    dsimp only [MonotoneSDPConstraint.Holds, entrySDP, mkSDPConstraint] at h
    have h1 : qSum (List.finRange m) (fun p => qSum (List.finRange m) (fun q =>
        (if p = a₁ ∧ q = b₁ then (1 : ℚ) else 0) * M p q)) =
        qSum (List.finRange m) (fun p => if p = a₁ then
          qSum (List.finRange m) (fun q => if q = b₁ then (1 : ℚ) * M a₁ b₁ else 0) else 0) := by
      refine qSum_congr_s fun p _ => ?_
      by_cases hp : p = a₁
      · subst hp; simp only [↓reduceIte]
        exact qSum_congr_s fun q _ => by by_cases hq : q = b₁ <;> simp [hq]
      · simp only [hp, false_and, ↓reduceIte, zero_mul]; exact qSum_zero_s fun _ _ => rfl
    rw [h1, qSum_ite_eq_nodup_s a₁ _ (List.nodup_finRange _) (List.mem_finRange _),
      qSum_ite_eq_nodup_s b₁ _ (List.nodup_finRange _) (List.mem_finRange _)]
  have he2 : qSum (List.finRange m) (fun p => qSum (List.finRange m) (fun q =>
      (if p = a₂ ∧ q = b₂ then (-1 : ℚ) else 0) * M p q)) = (-1) * M a₂ b₂ := by
    have h1 : qSum (List.finRange m) (fun p => qSum (List.finRange m) (fun q =>
        (if p = a₂ ∧ q = b₂ then (-1 : ℚ) else 0) * M p q)) =
        qSum (List.finRange m) (fun p => if p = a₂ then
          qSum (List.finRange m) (fun q => if q = b₂ then (-1 : ℚ) * M a₂ b₂ else 0) else 0) := by
      refine qSum_congr_s fun p _ => ?_
      by_cases hp : p = a₂
      · subst hp; simp only [↓reduceIte]
        exact qSum_congr_s fun q _ => by by_cases hq : q = b₂ <;> simp [hq]
      · simp only [hp, false_and, ↓reduceIte, zero_mul]; exact qSum_zero_s fun _ _ => rfl
    rw [h1, qSum_ite_eq_nodup_s a₂ _ (List.nodup_finRange _) (List.mem_finRange _),
      qSum_ite_eq_nodup_s b₂ _ (List.nodup_finRange _) (List.mem_finRange _)]
  rw [he1, he2]; ring_nf

private def colConeConstraints {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (c₀Coeff : Fin (nA + nZ + 1) → Fin (nA + nZ + 1) → ℚ) (c₀Const : ℚ)
    (cCoeff : Fin (nA + nZ) → Fin (nA + nZ + 1) → Fin (nA + nZ + 1) → ℚ) :
    List (MonotoneSDPConstraint (nA + nZ + 1) nZ) :=
  [mkSDPConstraint c₀Coeff (-c₀Const)] ++
  (List.finRange (nA + nZ)).map (fun i => mkSDPConstraint (cCoeff i) 0) ++
  (List.finRange (nA + nZ)).map (fun i =>
    mkSDPConstraint (fun a b => c₀Coeff a b - cCoeff i a b) (-c₀Const)) ++
  S.clausesA.map (fun cl =>
    let l := aClauseCPLineq nA nB nZ cl
    mkSDPConstraint
      (fun a b =>
        qSum (List.finRange (nA + nZ)) (fun i => (l.coeffs i : ℚ) * cCoeff i a b) -
        (l.rhs : ℚ) * c₀Coeff a b)
      ((l.rhs : ℚ) * c₀Const))

private theorem colConeConstraints_holds_iff {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (W : Fin (nA + nZ + 1) → Fin (nA + nZ + 1) → ℚ) (z : Assignment nZ)
    (c₀Coeff : Fin (nA + nZ + 1) → Fin (nA + nZ + 1) → ℚ) (c₀Const : ℚ)
    (cCoeff : Fin (nA + nZ) → Fin (nA + nZ + 1) → Fin (nA + nZ + 1) → ℚ) :
    let c₀ := c₀Const + qSum (List.finRange (nA + nZ + 1)) (fun a =>
      qSum (List.finRange (nA + nZ + 1)) (fun b => c₀Coeff a b * W a b))
    let c : Fin (nA + nZ) → ℚ := fun i => qSum (List.finRange (nA + nZ + 1)) (fun a =>
      qSum (List.finRange (nA + nZ + 1)) (fun b => cCoeff i a b * W a b))
    (∀ con ∈ colConeConstraints S c₀Coeff c₀Const cCoeff, con.Holds W z) ↔
      InConePoly (FracSol (aPolySystem S)) c₀ c := by
  intro c₀ c
  have hlin_comb : ∀ (l : CPLineq (nA + nZ)),
      qSum (List.finRange (nA + nZ + 1)) (fun a => qSum (List.finRange (nA + nZ + 1)) (fun b =>
        (qSum (List.finRange (nA + nZ)) (fun i => (l.coeffs i : ℚ) * cCoeff i a b) -
          (l.rhs : ℚ) * c₀Coeff a b) * W a b)) - (l.rhs : ℚ) * c₀Const =
      qSum (List.finRange (nA + nZ)) (fun i => (l.coeffs i : ℚ) * c i) - (l.rhs : ℚ) * c₀ := by
    intro l
    have hsplit : qSum (List.finRange (nA + nZ + 1)) (fun a => qSum (List.finRange (nA + nZ + 1))
        (fun b => (qSum (List.finRange (nA + nZ)) (fun i => (l.coeffs i : ℚ) * cCoeff i a b) -
          (l.rhs : ℚ) * c₀Coeff a b) * W a b)) =
        qSum (List.finRange (nA + nZ + 1)) (fun a => qSum (List.finRange (nA + nZ + 1)) (fun b =>
          qSum (List.finRange (nA + nZ)) (fun i => ((l.coeffs i : ℚ) * cCoeff i a b) * W a b))) -
        (l.rhs : ℚ) * qSum (List.finRange (nA + nZ + 1)) (fun a =>
          qSum (List.finRange (nA + nZ + 1)) (fun b => c₀Coeff a b * W a b)) := by
      have h1 : ∀ a b, (qSum (List.finRange (nA + nZ)) (fun i => (l.coeffs i : ℚ) * cCoeff i a b) -
            (l.rhs : ℚ) * c₀Coeff a b) * W a b =
          qSum (List.finRange (nA + nZ)) (fun i => ((l.coeffs i : ℚ) * cCoeff i a b) * W a b) +
            (-((l.rhs : ℚ) * (c₀Coeff a b * W a b))) := fun a b => by
        rw [sub_mul]
        have hm : qSum (List.finRange (nA + nZ)) (fun i => (l.coeffs i : ℚ) * cCoeff i a b) * W a b =
            qSum (List.finRange (nA + nZ)) (fun i => ((l.coeffs i : ℚ) * cCoeff i a b) * W a b) := by
          rw [mul_comm, ← qSum_mul_left_s]; exact qSum_congr_s fun i _ => mul_comm _ _
        rw [hm]; ring
      rw [qSum_congr_s fun a _ => qSum_congr_s fun b _ => h1 a b]
      have h2 := qSum_add_s (List.finRange (nA + nZ + 1))
        (fun a => qSum (List.finRange (nA + nZ + 1)) (fun b =>
          qSum (List.finRange (nA + nZ)) (fun i => ((l.coeffs i : ℚ) * cCoeff i a b) * W a b)))
        (fun a => qSum (List.finRange (nA + nZ + 1)) (fun b => -((l.rhs : ℚ) * (c₀Coeff a b * W a b))))
      have h3 : qSum (List.finRange (nA + nZ + 1)) (fun a => qSum (List.finRange (nA + nZ + 1))
          (fun b => qSum (List.finRange (nA + nZ)) (fun i => ((l.coeffs i : ℚ) * cCoeff i a b) * W a b) +
            (-((l.rhs : ℚ) * (c₀Coeff a b * W a b))))) =
          qSum (List.finRange (nA + nZ + 1)) (fun a => qSum (List.finRange (nA + nZ + 1)) (fun b =>
            qSum (List.finRange (nA + nZ)) (fun i => ((l.coeffs i : ℚ) * cCoeff i a b) * W a b))) +
          qSum (List.finRange (nA + nZ + 1)) (fun a => qSum (List.finRange (nA + nZ + 1)) (fun b =>
            -((l.rhs : ℚ) * (c₀Coeff a b * W a b)))) := by
        rw [← h2]; exact qSum_congr_s fun a _ => qSum_add_s _ _ _
      rw [h3]
      have h4 : qSum (List.finRange (nA + nZ + 1)) (fun a => qSum (List.finRange (nA + nZ + 1))
          (fun b => -((l.rhs : ℚ) * (c₀Coeff a b * W a b)))) =
          -(l.rhs : ℚ) * qSum (List.finRange (nA + nZ + 1)) (fun a =>
            qSum (List.finRange (nA + nZ + 1)) (fun b => c₀Coeff a b * W a b)) := by
        rw [← qSum_mul_left_s]
        refine qSum_congr_s fun a _ => ?_
        rw [← qSum_mul_left_s]
        exact qSum_congr_s fun b _ => by ring
      rw [h4]; ring
    have hsw : qSum (List.finRange (nA + nZ + 1)) (fun a => qSum (List.finRange (nA + nZ + 1))
        (fun b => qSum (List.finRange (nA + nZ)) (fun i => ((l.coeffs i : ℚ) * cCoeff i a b) * W a b))) =
        qSum (List.finRange (nA + nZ)) (fun i => (l.coeffs i : ℚ) * c i) := by
      have s1 : qSum (List.finRange (nA + nZ + 1)) (fun a => qSum (List.finRange (nA + nZ + 1))
          (fun b => qSum (List.finRange (nA + nZ)) (fun i => ((l.coeffs i : ℚ) * cCoeff i a b) * W a b))) =
          qSum (List.finRange (nA + nZ + 1)) (fun a => qSum (List.finRange (nA + nZ)) (fun i =>
            qSum (List.finRange (nA + nZ + 1)) (fun b => ((l.coeffs i : ℚ) * cCoeff i a b) * W a b))) :=
        qSum_congr_s fun a _ => qSum_swap_s _ _ _
      rw [s1, qSum_swap_s]
      refine qSum_congr_s fun i _ => ?_
      dsimp only [c]; rw [← qSum_mul_left_s]
      refine qSum_congr_s fun a _ => ?_
      rw [← qSum_mul_left_s]
      exact qSum_congr_s fun b _ => by ring
    rw [hsplit, hsw]; dsimp only [c₀]; ring
  have hdiff : ∀ i : Fin (nA + nZ),
      qSum (List.finRange (nA + nZ + 1)) (fun a => qSum (List.finRange (nA + nZ + 1))
        (fun b => (c₀Coeff a b - cCoeff i a b) * W a b)) = (c₀ - c₀Const) - c i := fun i => by
    have h1 : ∀ a b, (c₀Coeff a b - cCoeff i a b) * W a b =
        c₀Coeff a b * W a b + (-(cCoeff i a b * W a b)) := fun _ _ => by ring
    rw [qSum_congr_s fun a _ => qSum_congr_s fun b _ => h1 a b]
    have h2 : qSum (List.finRange (nA + nZ + 1)) (fun a => qSum (List.finRange (nA + nZ + 1))
        (fun b => c₀Coeff a b * W a b + (-(cCoeff i a b * W a b)))) =
        qSum (List.finRange (nA + nZ + 1)) (fun a => qSum (List.finRange (nA + nZ + 1))
          (fun b => c₀Coeff a b * W a b)) +
        qSum (List.finRange (nA + nZ + 1)) (fun a => qSum (List.finRange (nA + nZ + 1))
          (fun b => -(cCoeff i a b * W a b))) := by
      rw [← qSum_add_s]; exact qSum_congr_s fun a _ => qSum_add_s _ _ _
    rw [h2]
    have h3 : qSum (List.finRange (nA + nZ + 1)) (fun a => qSum (List.finRange (nA + nZ + 1))
        (fun b => -(cCoeff i a b * W a b))) = -c i := by
      have hneg := qSum_mul_left_s (-1 : ℚ) (List.finRange (nA + nZ + 1)) (fun a =>
        qSum (List.finRange (nA + nZ + 1)) (fun b => cCoeff i a b * W a b))
      have hneg2 : qSum (List.finRange (nA + nZ + 1)) (fun a => (-1 : ℚ) *
          qSum (List.finRange (nA + nZ + 1)) (fun b => cCoeff i a b * W a b)) =
          qSum (List.finRange (nA + nZ + 1)) (fun a => qSum (List.finRange (nA + nZ + 1))
            (fun b => -(cCoeff i a b * W a b))) :=
        qSum_congr_s fun a _ => by
          rw [← qSum_mul_left_s]; exact qSum_congr_s fun b _ => by ring
      dsimp only [c]; linarith
    rw [h3]; dsimp only [c₀]; ring
  constructor
  · intro hall
    have h0 : 0 ≤ c₀ := by
      have hm := (mkSDPConstraint_holds_iff _ _ W z).mp
        (hall (mkSDPConstraint c₀Coeff (-c₀Const)) (by simp [colConeConstraints]))
      dsimp only [c₀]; linarith
    have hbox : ∀ i : Fin (nA + nZ), 0 ≤ c i ∧ c i ≤ c₀ := fun i => by
      have hlo := (mkSDPConstraint_holds_iff _ _ W z).mp
        (hall (mkSDPConstraint (cCoeff i) 0) (by simp [colConeConstraints]))
      have hhi := (mkSDPConstraint_holds_iff _ _ W z).mp
        (hall (mkSDPConstraint (fun a b => c₀Coeff a b - cCoeff i a b) (-c₀Const))
          (by simp [colConeConstraints]))
      rw [hdiff i] at hhi
      exact ⟨hlo, by linarith⟩
    refine ⟨h0, hbox, fun hcpos => ⟨fun i =>
      ⟨div_nonneg (hbox i).1 (le_of_lt hcpos), (div_le_one hcpos).mpr (hbox i).2⟩, fun l hl => ?_⟩⟩
    obtain ⟨cl, hclA, rfl⟩ := List.mem_map.mp hl
    let l := aClauseCPLineq nA nB nZ cl
    have hcl := (mkSDPConstraint_holds_iff _ _ W z).mp
      (hall (mkSDPConstraint (fun a b =>
          qSum (List.finRange (nA + nZ)) (fun i => (l.coeffs i : ℚ) * cCoeff i a b) -
          (l.rhs : ℚ) * c₀Coeff a b) ((l.rhs : ℚ) * c₀Const))
        (by simp only [colConeConstraints, List.mem_append, List.mem_map]; right; exact ⟨cl, hclA, rfl⟩))
    have hcomb := hlin_comb l
    have hge : (l.rhs : ℚ) * c₀ ≤ qSum (List.finRange (nA + nZ)) (fun i => (l.coeffs i : ℚ) * c i) := by
      linarith
    dsimp only [cpHoldsQ, cpLhsQ]
    rw [← qSum_eq_cgRatSum]
    have hmul : qSum (List.finRange (nA + nZ)) (fun i => (l.coeffs i : ℚ) * (c i / c₀)) =
        (1 / c₀) * qSum (List.finRange (nA + nZ)) (fun i => (l.coeffs i : ℚ) * c i) := by
      rw [← qSum_mul_left_s]
      exact qSum_congr_s fun i _ => by ring
    rw [hmul]
    have hinv_pos : 0 < 1 / c₀ := div_pos zero_lt_one hcpos
    have := mul_le_mul_of_nonneg_left hge (le_of_lt hinv_pos)
    have hne : c₀ ≠ 0 := ne_of_gt hcpos
    have hsimp : 1 / c₀ * ((l.rhs : ℚ) * c₀) = (l.rhs : ℚ) := by field_simp [hne]
    linarith
  · intro hcone con hmem
    simp only [colConeConstraints, List.mem_append, List.mem_singleton, List.mem_map] at hmem
    rcases hmem with (((rfl | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨cl, hclA, rfl⟩)
    · rw [mkSDPConstraint_holds_iff]
      have := hcone.1; dsimp only [c₀] at this; linarith
    · rw [mkSDPConstraint_holds_iff]
      exact (hcone.2.1 i).1
    · rw [mkSDPConstraint_holds_iff, hdiff i]
      have := (hcone.2.1 i).2; linarith
    · rw [mkSDPConstraint_holds_iff]
      have hcomb := hlin_comb (aClauseCPLineq nA nB nZ cl)
      rcases lt_or_eq_of_le hcone.1 with hcpos | hc0
      · have hfr := (hcone.2.2 hcpos).2 (aClauseCPLineq nA nB nZ cl)
          (List.mem_map.mpr ⟨cl, hclA, rfl⟩)
        dsimp only [cpHoldsQ, cpLhsQ] at hfr
        rw [← qSum_eq_cgRatSum] at hfr
        have hmul := mul_le_mul_of_nonneg_left hfr (le_of_lt hcpos)
        have heq : c₀ * qSum (List.finRange (nA + nZ))
            (fun i => ((aClauseCPLineq nA nB nZ cl).coeffs i : ℚ) * (c i / c₀)) =
            qSum (List.finRange (nA + nZ))
              (fun i => ((aClauseCPLineq nA nB nZ cl).coeffs i : ℚ) * c i) := by
          rw [← qSum_mul_left_s]
          refine qSum_congr_s fun i _ => ?_
          have hne : c₀ ≠ 0 := ne_of_gt hcpos; field_simp [hne]
        linarith
      · have hcz : ∀ i, c i = 0 := fun i => by
          have := hcone.2.1 i; rw [← hc0] at this; linarith
        have hsum0 : qSum (List.finRange (nA + nZ))
            (fun i => ((aClauseCPLineq nA nB nZ cl).coeffs i : ℚ) * c i) = 0 :=
          qSum_zero_s fun i _ => by rw [hcz i, mul_zero]
        rw [hsum0, ← hc0, mul_zero] at hcomb
        linarith

/-- Full list of linear monotone matrix constraints encoding `SplitAZProtected S W z`. -/
def splitAZSDPConstraints {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) :
    List (MonotoneSDPConstraint (nA + nZ + 1) nZ) :=
  -- Symmetry `W a b = W b a`
  ((List.finRange (nA + nZ + 1)).flatMap fun a =>
    (List.finRange (nA + nZ + 1)).map fun b => diffEntrySDP a b b a 0) ++
  -- Normalization `W 0 0 = 1`
  [entrySDP 0 0 1 1, entrySDP 0 0 (-1) (-1)] ++
  -- Diagonal `W 0 i.succ = W i.succ i.succ`
  (List.finRange (nA + nZ)).flatMap (fun i =>
    [diffEntrySDP 0 i.succ i.succ i.succ 0, diffEntrySDP i.succ i.succ 0 i.succ 0]) ++
  -- Column `0` cone membership
  colConeConstraints S
    (fun a b => if a = 0 ∧ b = 0 then 1 else 0) 0
    (fun i a b => if a = i.succ ∧ b = 0 then 1 else 0) ++
  -- Columns `j` (`col_pos j`) cone membership
  ((List.finRange (nA + nZ)).flatMap fun j =>
    colConeConstraints S
      (fun a b => if a = 0 ∧ b = j.succ then 1 else 0) 0
      (fun i a b => if a = i.succ ∧ b = j.succ then 1 else 0)) ++
  -- Complement columns `col_neg j` cone membership
  ((List.finRange (nA + nZ)).flatMap fun j =>
    colConeConstraints S
      (fun a b => if a = 0 ∧ b = j.succ then -1 else 0) 1
      (fun i a b => (if a = i.succ ∧ b = 0 then 1 else 0) +
        (if a = i.succ ∧ b = j.succ then -1 else 0))) ++
  -- Monotone `z`-input coupling: `0 ≤ -W 0 (azVarZ k).succ + 1 * z_k`
  (List.finRange nZ).map (fun k =>
    ⟨fun a b => if a = 0 ∧ b = (azVarZ k).succ then -1 else 0,
     fun k' => if k' = k then 1 else 0,
     fun k' => by split_ifs <;> norm_num,
     0⟩)

private theorem qSum_single_entry_s {m : Nat} (M : Fin m → Fin m → ℚ) (a₀ b₀ : Fin m) (s : ℚ) :
    qSum (List.finRange m) (fun a => qSum (List.finRange m)
      (fun b => (if a = a₀ ∧ b = b₀ then s else 0) * M a b)) = s * M a₀ b₀ := by
  have h1 : qSum (List.finRange m) (fun a => qSum (List.finRange m)
      (fun b => (if a = a₀ ∧ b = b₀ then s else 0) * M a b)) =
      qSum (List.finRange m) (fun a => if a = a₀ then
        qSum (List.finRange m) (fun b => if b = b₀ then s * M a₀ b₀ else 0) else 0) := by
    refine qSum_congr_s fun a _ => ?_
    by_cases ha : a = a₀
    · subst ha; simp only [↓reduceIte]
      exact qSum_congr_s fun b _ => by by_cases hb : b = b₀ <;> simp [hb]
    · simp only [ha, false_and, ↓reduceIte, zero_mul]; exact qSum_zero_s fun _ _ => rfl
  rw [h1, qSum_ite_eq_nodup_s a₀ _ (List.nodup_finRange _) (List.mem_finRange _),
    qSum_ite_eq_nodup_s b₀ _ (List.nodup_finRange _) (List.mem_finRange _)]

private theorem splitAZSDPConstraints_holds_iff {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (W : Fin (nA + nZ + 1) → Fin (nA + nZ + 1) → ℚ) (z : Assignment nZ) :
    (∀ con ∈ splitAZSDPConstraints S, con.Holds W z) ↔ SplitAZProtected S W z := by
  have hcol0 := colConeConstraints_holds_iff S W z
    (fun a b => if a = 0 ∧ b = 0 then 1 else 0) 0
    (fun i a b => if a = i.succ ∧ b = 0 then 1 else 0)
  dsimp only at hcol0
  have hcol0_eq : InConePoly (FracSol (aPolySystem S))
      (0 + qSum (List.finRange (nA + nZ + 1)) (fun a => qSum (List.finRange (nA + nZ + 1))
        (fun b => (if a = 0 ∧ b = 0 then (1 : ℚ) else 0) * W a b)))
      (fun i => qSum (List.finRange (nA + nZ + 1)) (fun a => qSum (List.finRange (nA + nZ + 1))
        (fun b => (if a = i.succ ∧ b = 0 then (1 : ℚ) else 0) * W a b))) =
      InConePoly (FracSol (aPolySystem S)) (W 0 0) (fun i => W i.succ 0) := by
    simp only [qSum_single_entry_s, zero_add, one_mul]
  rw [hcol0_eq] at hcol0
  have hcolp : ∀ j : Fin (nA + nZ),
      (∀ con ∈ colConeConstraints S
          (fun a b => if a = 0 ∧ b = j.succ then 1 else 0) 0
          (fun i a b => if a = i.succ ∧ b = j.succ then 1 else 0), con.Holds W z) ↔
        InConePoly (FracSol (aPolySystem S)) (W 0 j.succ) (fun i => W i.succ j.succ) := fun j => by
    have h := colConeConstraints_holds_iff S W z
      (fun a b => if a = 0 ∧ b = j.succ then 1 else 0) 0
      (fun i a b => if a = i.succ ∧ b = j.succ then 1 else 0)
    simpa only [qSum_single_entry_s, zero_add, one_mul] using h
  have hcoln : ∀ j : Fin (nA + nZ),
      (∀ con ∈ colConeConstraints S
          (fun a b => if a = 0 ∧ b = j.succ then -1 else 0) 1
          (fun i a b => (if a = i.succ ∧ b = 0 then 1 else 0) +
            (if a = i.succ ∧ b = j.succ then -1 else 0)), con.Holds W z) ↔
        InConePoly (FracSol (aPolySystem S)) (1 - W 0 j.succ)
          (fun i => W i.succ 0 - W i.succ j.succ) := fun j => by
    have h := colConeConstraints_holds_iff S W z
      (fun a b => if a = 0 ∧ b = j.succ then -1 else 0) 1
      (fun i a b => (if a = i.succ ∧ b = 0 then 1 else 0) +
        (if a = i.succ ∧ b = j.succ then -1 else 0))
    have hc0 : 1 + qSum (List.finRange (nA + nZ + 1)) (fun a => qSum (List.finRange (nA + nZ + 1))
        (fun b => (if a = 0 ∧ b = j.succ then (-1 : ℚ) else 0) * W a b)) = 1 - W 0 j.succ := by
      rw [qSum_single_entry_s]; ring
    have hc1 : (fun i : Fin (nA + nZ) => qSum (List.finRange (nA + nZ + 1)) (fun a =>
        qSum (List.finRange (nA + nZ + 1)) (fun b =>
          ((if a = i.succ ∧ b = 0 then (1 : ℚ) else 0) +
            (if a = i.succ ∧ b = j.succ then (-1 : ℚ) else 0)) * W a b))) =
        (fun i => W i.succ 0 - W i.succ j.succ) := by
      funext i
      have hsp : qSum (List.finRange (nA + nZ + 1)) (fun a => qSum (List.finRange (nA + nZ + 1))
          (fun b => ((if a = i.succ ∧ b = 0 then (1 : ℚ) else 0) +
            (if a = i.succ ∧ b = j.succ then (-1 : ℚ) else 0)) * W a b)) =
          qSum (List.finRange (nA + nZ + 1)) (fun a => qSum (List.finRange (nA + nZ + 1))
            (fun b => (if a = i.succ ∧ b = 0 then (1 : ℚ) else 0) * W a b)) +
          qSum (List.finRange (nA + nZ + 1)) (fun a => qSum (List.finRange (nA + nZ + 1))
            (fun b => (if a = i.succ ∧ b = j.succ then (-1 : ℚ) else 0) * W a b)) := by
        rw [← qSum_add_s]; refine qSum_congr_s fun a _ => ?_
        rw [← qSum_add_s]; exact qSum_congr_s fun b _ => by ring
      rw [hsp, qSum_single_entry_s, qSum_single_entry_s]; ring
    rw [hc0, hc1] at h; exact h
  have hz_coup : ∀ k : Fin nZ,
      (MonotoneSDPConstraint.mk (fun a b => if a = 0 ∧ b = (azVarZ k).succ then -1 else 0)
        (fun k' => if k' = k then 1 else 0) (fun k' => by split_ifs <;> norm_num) 0).Holds W z ↔
        W 0 (azVarZ k).succ ≤ boolToRat (z k) := fun k => by
    dsimp only [MonotoneSDPConstraint.Holds]
    rw [qSum_single_entry_s]
    have hzk : qSum (List.finRange nZ) (fun k' => (if k' = k then (1 : ℚ) else 0) * boolToRat (z k')) =
        boolToRat (z k) := by
      have hc : qSum (List.finRange nZ) (fun k' => (if k' = k then (1 : ℚ) else 0) * boolToRat (z k')) =
          qSum (List.finRange nZ) (fun k' => if k' = k then boolToRat (z k) else 0) :=
        qSum_congr_s fun k' _ => by by_cases h : k' = k <;> simp [h]
      rw [hc, qSum_ite_eq_nodup_s k _ (List.nodup_finRange _) (List.mem_finRange _)]
    rw [hzk]; constructor <;> intro h <;> linarith
  constructor
  · intro hall
    have hsym : ∀ a b, W a b = W b a := fun a b => by
      have h1 := (diffEntrySDP_holds_iff a b b a 0 W z).mp
        (hall _ (by simp only [splitAZSDPConstraints, List.mem_append, List.mem_flatMap,
          List.mem_map, List.mem_finRange, true_and]; left; left; left; left; left; left
                    exact ⟨a, b, rfl⟩))
      have h2 := (diffEntrySDP_holds_iff b a a b 0 W z).mp
        (hall _ (by simp only [splitAZSDPConstraints, List.mem_append, List.mem_flatMap,
          List.mem_map, List.mem_finRange, true_and]; left; left; left; left; left; left
                    exact ⟨b, a, rfl⟩))
      linarith
    have h00 : W 0 0 = 1 := by
      have h1 := (entrySDP_holds_iff (nZ := nZ) 0 0 1 1 W z).mp
        (hall _ (by simp [splitAZSDPConstraints]))
      have h2 := (entrySDP_holds_iff (nZ := nZ) 0 0 (-1) (-1) W z).mp
        (hall _ (by simp [splitAZSDPConstraints]))
      linarith
    have hdiag : ∀ i : Fin (nA + nZ), W 0 i.succ = W 0 i.succ ∧ W i.succ 0 = W 0 i.succ ∧
        W i.succ i.succ = W 0 i.succ := fun i => by
      have h1 := (diffEntrySDP_holds_iff (nZ := nZ) 0 i.succ i.succ i.succ 0 W z).mp
        (hall _ (by simp only [splitAZSDPConstraints, List.mem_append, List.mem_flatMap,
          List.mem_finRange, true_and, List.mem_cons]; left; left; left; left; right
                    exact ⟨i, Or.inl rfl⟩))
      have h2 := (diffEntrySDP_holds_iff (nZ := nZ) i.succ i.succ 0 i.succ 0 W z).mp
        (hall _ (by simp only [splitAZSDPConstraints, List.mem_append, List.mem_flatMap,
          List.mem_finRange, true_and, List.mem_cons]; left; left; left; left; right
                    exact ⟨i, Or.inr (Or.inl rfl)⟩))
      exact ⟨rfl, hsym i.succ 0, by linarith⟩
    refine ⟨⟨hsym, h00, hdiag, ?_, fun j => ?_, fun j => ?_⟩, fun k => ?_⟩
    · exact hcol0.mp fun con hcon => hall con (by simp [splitAZSDPConstraints, hcon])
    · exact (hcolp j).mp fun con hcon => hall con (by
        simp only [splitAZSDPConstraints, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
        left; left; right; exact ⟨j, hcon⟩)
    · exact (hcoln j).mp fun con hcon => hall con (by
        simp only [splitAZSDPConstraints, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
        left; right; exact ⟨j, hcon⟩)
    · exact (hz_coup k).mp (hall _ (by
        simp only [splitAZSDPConstraints, List.mem_append, List.mem_map, List.mem_finRange, true_and]
        right; exact ⟨k, rfl⟩))
  · rintro ⟨hP, hZle⟩ con hmem
    simp only [splitAZSDPConstraints, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false, List.mem_finRange, true_and] at hmem
    rcases hmem with ((((((⟨a, b, rfl⟩ | (rfl | rfl)) | ⟨i, (rfl | rfl)⟩) | h0) |
      ⟨j, hp⟩) | ⟨j, hn⟩) | ⟨k, rfl⟩)
    · rw [diffEntrySDP_holds_iff, hP.symm a b]; linarith
    · rw [entrySDP_holds_iff, hP.norm_zero]; norm_num
    · rw [entrySDP_holds_iff, hP.norm_zero]; norm_num
    · rw [diffEntrySDP_holds_iff, (hP.diag_eq i).2.2]; linarith
    · rw [diffEntrySDP_holds_iff, (hP.diag_eq i).2.2]; linarith
    · exact hcol0.mpr hP.col_zero con h0
    · exact (hcolp j).mpr (hP.col_pos j) con hp
    · exact (hcoln j).mpr (hP.col_neg j) con hn
    · exact (hz_coup k).mpr (hZle k)

/-- Explicit polynomial-size `MonotoneLPCircuit` extracted for `0`-round `LS` refutations. -/
def extractRound0MLP {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) : MonotoneLPCircuit nZ where
  numVars := nA + nZ
  constraints :=
    (List.finRange (nA + nZ)).map (fun i =>
      ⟨fun p => if p = i then 1 else 0, fun _ => 0, fun _ => le_refl 0, 0⟩) ++
    (List.finRange (nA + nZ)).map (fun i =>
      ⟨fun p => if p = i then -1 else 0, fun _ => 0, fun _ => le_refl 0, -1⟩) ++
    S.clausesA.map (fun cl =>
      let l := aClauseCPLineq nA nB nZ cl
      ⟨fun p => (l.coeffs p : ℚ), fun _ => 0, fun _ => le_refl 0, (l.rhs : ℚ)⟩) ++
    (List.finRange nZ).map (fun k =>
      ⟨fun p => if p = azVarZ k then -1 else 0,
       fun k' => if k' = k then 1 else 0,
       fun k' => by split_ifs <;> norm_num, 0⟩)

/-- **Round-`0` Linear `LS` → Linear-Size `MonotoneLPCircuit` Interpolant
(`ls_round0_to_mlp_interpolant`):**
Under `SplitCNF.zNegOnlyInB S`, any `0`-round `LSProof` or `LSDAGProof` refuting `S.toCNF`
yields a `MonotoneLPCircuit nZ` of size `3 * (nA + nZ) + S.clausesA.length + nZ` separating
`Sat(A)` from `Sat(B)`. -/
theorem ls_round0_to_mlp_interpolant {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (hnegB : SplitCNF.zNegOnlyInB S)
    (h0 : (∃ π : LSProof S.toCNF, π.rounds = 0) ∨ (∃ π : LSDAGProof S.toCNF, π.rounds = 0)) :
    let C := extractRound0MLP S
    C.size = 3 * (nA + nZ) + S.clausesA.length + nZ ∧
    SeparatesMLP C
      (fun z => ∃ x : Assignment nA, S.evalA x z = true)
      (fun z => ∃ y : Assignment nB, S.evalB y z = true) := by
  dsimp only
  refine ⟨?_, fun z ⟨x, hx⟩ => ?_, fun z ⟨y, hy⟩ hacc => ?_⟩
  · simp [extractRound0MLP, MonotoneLPCircuit.size]; omega
  · let u : Fin (nA + nZ) → ℚ := fun i =>
      if h : i.val < nA then boolToRat (x ⟨i.val, h⟩) else boolToRat (z ⟨i.val - nA, by omega⟩)
    have hprot := (prodMomentMat_splitAZProtected S hx).1
    have hfr0 : FracSol (aPolySystem S) u := by
      have h0 := hprot.1.col_zero
      have h1 := h0.2.2 (by rw [hprot.1.norm_zero]; exact zero_lt_one)
      have heq : (fun i : Fin (nA + nZ) => prodMomentMat u i.succ 0 / prodMomentMat u 0 0) = u :=
        funext fun i => by simp [prodMomentMat]
      rwa [heq] at h1
    dsimp only [MonotoneLPCircuit.Accepts, extractRound0MLP]
    refine ⟨u, fun con hmem => ?_⟩
    simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hmem
    have hz0 : qSum (List.finRange nZ) (fun k => (0 : ℚ) * boolToRat (z k)) = 0 :=
      qSum_zero_s fun _ _ => zero_mul _
    rcases hmem with (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨cl, hclA, rfl⟩) | ⟨k, rfl⟩)
    · dsimp only [MonotoneLPConstraint.Holds]
      rw [hz0, add_zero, qSum_ite_mul_finRange_s, one_mul]
      exact (hfr0.1 i).1
    · dsimp only [MonotoneLPConstraint.Holds]
      rw [hz0, add_zero, qSum_ite_mul_finRange_s]
      linarith [(hfr0.1 i).2]
    · dsimp only [MonotoneLPConstraint.Holds]
      rw [hz0, add_zero]
      have hcl := hfr0.2 (aClauseCPLineq nA nB nZ cl) (List.mem_map.mpr ⟨cl, hclA, rfl⟩)
      dsimp only [cpHoldsQ, cpLhsQ] at hcl
      rwa [← qSum_eq_cgRatSum] at hcl
    · dsimp only [MonotoneLPConstraint.Holds]
      rw [qSum_ite_mul_finRange_s, qSum_ite_mul_finRange_s]
      dsimp only [u, azVarZ]
      have hge : ¬ (nA + k.val < nA) := by omega
      simp only [hge, ↓reduceDIte]
      have hsub : nA + k.val - nA = k.val := by omega
      simp only [hsub]; linarith
  · dsimp only [MonotoneLPCircuit.Accepts, extractRound0MLP] at hacc
    obtain ⟨w, hw⟩ := hacc
    have hz0 : qSum (List.finRange nZ) (fun k => (0 : ℚ) * boolToRat (z k)) = 0 :=
      qSum_zero_s fun _ _ => zero_mul _
    have hcube : InUnitCube w := fun i => by
      have hlo := hw ⟨fun p => if p = i then 1 else 0, fun _ => 0, fun _ => le_refl 0, 0⟩
        (by simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
            left; left; left; exact ⟨i, rfl⟩)
      have hhi := hw ⟨fun p => if p = i then -1 else 0, fun _ => 0, fun _ => le_refl 0, -1⟩
        (by simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
            left; left; right; exact ⟨i, rfl⟩)
      dsimp only [MonotoneLPConstraint.Holds] at hlo hhi
      rw [hz0, add_zero, qSum_ite_mul_finRange_s] at hlo hhi
      exact ⟨by linarith, by linarith⟩
    have hA : FracSol (aPolySystem S) w := by
      refine ⟨hcube, fun l hl => ?_⟩
      obtain ⟨cl, hclA, rfl⟩ := List.mem_map.mp hl
      have hcl := hw ⟨fun p => ((aClauseCPLineq nA nB nZ cl).coeffs p : ℚ),
          fun _ => 0, fun _ => le_refl 0, ((aClauseCPLineq nA nB nZ cl).rhs : ℚ)⟩
        (by simp only [List.mem_append, List.mem_map]
            left; right; exact ⟨cl, hclA, rfl⟩)
      dsimp only [MonotoneLPConstraint.Holds] at hcl
      rw [hz0, add_zero] at hcl
      dsimp only [cpHoldsQ, cpLhsQ]; rwa [← qSum_eq_cgRatSum]
    have hZle : ∀ k : Fin nZ, w (azVarZ k) ≤ boolToRat (z k) := fun k => by
      have hk := hw ⟨fun p => if p = azVarZ k then -1 else 0,
          fun k' => if k' = k then 1 else 0, fun k' => by split_ifs <;> norm_num, 0⟩
        (by simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
            right; exact ⟨k, rfl⟩)
      dsimp only [MonotoneLPConstraint.Holds] at hk
      rw [qSum_ite_mul_finRange_s, qSum_ite_mul_finRange_s] at hk
      linarith
    let pFull : Fin (nA + nB + nZ) → ℚ := fun v =>
      if h1 : v.val < nA then w ⟨v.val, by omega⟩
      else if h2 : v.val < nA + nB then boolToRat (y ⟨v.val - nA, by omega⟩)
      else w ⟨nA + (v.val - (nA + nB)), by have := v.isLt; omega⟩
    have hpFull : LSPolytope 0 (cnfToPolySystem S.toCNF) pFull := by
      refine ⟨fun v => ?_, fun l hl => ?_⟩
      · dsimp only [pFull]
        split_ifs with h1 h2
        · exact hcube _
        · cases y ⟨v.val - nA, by omega⟩ <;> simp [boolToRat]
        · exact hcube _
      · obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hl
        rw [SplitCNF.toCNF, List.mem_append] at hcl
        rcases hcl with hcA | hcB
        · rw [cpHoldsQ_aClause_iff cl (S.onlyXZ cl hcA)]
          have heq : (fun i : Fin (nA + nZ) => pFull (azToFull (nB := nB) i)) = w := by
            funext i; dsimp only [pFull, azToFull]
            by_cases h1 : i.val < nA
            · simp only [h1, ↓reduceDIte]
            · have ha : ¬ (nA + nB + (i.val - nA) < nA) := by omega
              have hb : ¬ (nA + nB + (i.val - nA) < nA + nB) := by omega
              simp only [h1, ↓reduceDIte, ha, hb]
              congr 1; apply Fin.ext; dsimp only; omega
          rw [heq]
          exact hA.2 (aClauseCPLineq nA nB nZ cl) (List.mem_map.mpr ⟨cl, hcA, rfl⟩)
        · refine cpHoldsQ_bClause_of_le_z hnegB hy (fun j => ?_) (fun k => ?_) hcB
          · dsimp only [pFull, splitVarY]
            have ha : ¬ (nA + j.val < nA) := by omega
            have hb : nA + j.val < nA + nB := by omega
            simp only [ha, ↓reduceDIte, hb]
            have hsub : nA + j.val - nA = j.val := by omega
            simp only [hsub]
          · dsimp only [pFull, splitVarZ]
            have ha : ¬ (nA + nB + k.val < nA) := by omega
            have hb : ¬ (nA + nB + k.val < nA + nB) := by omega
            simp only [ha, ↓reduceDIte, hb]
            have hsub : (⟨nA + (nA + nB + k.val - (nA + nB)), by omega⟩ : Fin (nA + nZ)) = azVarZ k :=
              Fin.ext (by dsimp only [azVarZ]; omega)
            rw [hsub]; exact hZle k
    rcases h0 with ⟨π, hr0⟩ | ⟨π, hr0⟩
    · exact lsProof_sound_lsPolytope π hpFull (le_of_eq hr0)
    · exact lsDAGProof_sound_lsPolytope π hpFull (le_of_eq hr0)

/-- Explicit polynomial-size `MonotoneLPCircuit` extracted for unrestricted `1`-round `LS`. -/
def extractRound1MLP {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) : MonotoneLPCircuit nZ where
  numVars := (nA + nZ + 1) * (nA + nZ + 1)
  constraints := (splitAZSDPConstraints S).map sdpConstraintToLP

/-- Explicit polynomial-size `MonotoneSDPCircuit` extracted for unrestricted `1`-round `LS₊`. -/
def extractRound1MSDP {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) : MonotoneSDPCircuit nZ where
  matDim := nA + nZ + 1
  constraints := splitAZSDPConstraints S

private theorem splitAZSDPConstraints_length {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) :
    (splitAZSDPConstraints S).length =
      (nA + nZ + 1) * (nA + nZ + 1) + 2 + 2 * (nA + nZ) +
      (2 * (nA + nZ) + 1) * (1 + 2 * (nA + nZ) + S.clausesA.length) + nZ := by
  have hcol : ∀ c₀Coeff c₀Const cCoeff,
      (colConeConstraints S c₀Coeff c₀Const cCoeff).length =
        1 + 2 * (nA + nZ) + S.clausesA.length := fun _ _ _ => by
    simp [colConeConstraints]; omega
  have hflat : ∀ {α β : Type} (xs : List α) (f : α → List β) (k : Nat),
      (∀ x ∈ xs, (f x).length = k) → (xs.flatMap f).length = xs.length * k := by
    intro α β xs f k hk
    induction xs with
    | nil => simp
    | cons x xs ih =>
        rw [List.flatMap_cons, List.length_append, hk x List.mem_cons_self,
          ih (fun y hy => hk y (List.mem_cons_of_mem _ hy)), List.length_cons]
        ring
  dsimp only [splitAZSDPConstraints]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_finRange, hcol]
  rw [hflat (List.finRange (nA + nZ + 1)) _ (nA + nZ + 1) (fun _ _ => by simp),
    hflat (List.finRange (nA + nZ)) _ 2 (fun _ _ => by simp),
    hflat (List.finRange (nA + nZ)) _ (1 + 2 * (nA + nZ) + S.clausesA.length)
      (fun _ _ => hcol _ _ _),
    hflat (List.finRange (nA + nZ)) _ (1 + 2 * (nA + nZ) + S.clausesA.length)
      (fun _ _ => hcol _ _ _)]
  simp only [List.length_finRange]
  ring

private theorem extractRound1MLP_accepts_iff {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (z : Assignment nZ) :
    (extractRound1MLP S).Accepts z ↔
      ∃ W : Fin (nA + nZ + 1) → Fin (nA + nZ + 1) → ℚ, SplitAZProtected S W z := by
  let m := nA + nZ + 1
  have hm : 0 < m := Nat.succ_pos _
  constructor
  · rintro ⟨w, hw⟩
    let W : Fin m → Fin m → ℚ := fun a b =>
      w ⟨a.val * m + b.val, by
        have h1 : a.val * m + b.val < (a.val + 1) * m := by
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left b.isLt _
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right m a.isLt)⟩
    refine ⟨W, (splitAZSDPConstraints_holds_iff S W z).mp fun con hcon => ?_⟩
    have hlp := hw (sdpConstraintToLP con) (List.mem_map.mpr ⟨con, hcon, rfl⟩)
    rw [← sdpConstraintToLP_holds_iff con W z]
    have heqw : (fun idx : Fin (m * m) => if h : 0 < m then
        W ⟨idx.val / m, Nat.div_lt_of_lt_mul idx.isLt⟩
          ⟨idx.val % m, Nat.mod_lt idx.val h⟩ else 0) = w := by
      funext idx; simp only [hm, ↓reduceDIte, W]
      congr 1; apply Fin.ext; dsimp only
      rw [Nat.mul_comm, Nat.div_add_mod]
    rwa [heqw]
  · rintro ⟨W, hW⟩
    refine ⟨fun idx => if h : 0 < m then
        W ⟨idx.val / m, Nat.div_lt_of_lt_mul idx.isLt⟩
          ⟨idx.val % m, Nat.mod_lt idx.val h⟩ else 0, fun con' hmem => ?_⟩
    obtain ⟨con, hcon, rfl⟩ := List.mem_map.mp hmem
    exact (sdpConstraintToLP_holds_iff con W z).mpr
      ((splitAZSDPConstraints_holds_iff S W z).mpr hW con hcon)

private theorem extractRound1MSDP_accepts_iff {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (z : Assignment nZ) :
    (extractRound1MSDP S).Accepts z ↔
      ∃ W : Fin (nA + nZ + 1) → Fin (nA + nZ + 1) → ℚ,
        SplitAZProtected S W z ∧ IsRatSOSPSD W := by
  constructor
  · rintro ⟨W, _, hpsd, hW⟩
    exact ⟨W, (splitAZSDPConstraints_holds_iff S W z).mp hW, hpsd⟩
  · rintro ⟨W, hW, hpsd⟩
    exact ⟨W, hW.1.symm, hpsd, (splitAZSDPConstraints_holds_iff S W z).mpr hW⟩

/-- **Dash (2002 / 2005 *MOR*) Unrestricted `1`-Round `LSProof` → Polynomial `MonotoneLPCircuit`
Interpolant (`ls_round1_to_mlp_interpolant`).** -/
theorem ls_round1_to_mlp_interpolant {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (hnegB : SplitCNF.zNegOnlyInB S) (π : LSProof S.toCNF) (hr : π.rounds ≤ 1) :
    let C := extractRound1MLP S
    C.size = 2 * (nA + nZ + 1) * (nA + nZ + 1) + 2 + 2 * (nA + nZ) +
      (2 * (nA + nZ) + 1) * (1 + 2 * (nA + nZ) + S.clausesA.length) + nZ ∧
    SeparatesMLP C
      (fun z => ∃ x : Assignment nA, S.evalA x z = true)
      (fun z => ∃ y : Assignment nB, S.evalB y z = true) := by
  refine ⟨by simp only [extractRound1MLP, MonotoneLPCircuit.size, List.length_map,
    splitAZSDPConstraints_length]; ring, fun z ⟨x, hx⟩ => ?_, fun z ⟨y, hy⟩ hacc => ?_⟩
  · exact (extractRound1MLP_accepts_iff S z).mpr ⟨_, (prodMomentMat_splitAZProtected S hx).1⟩
  · obtain ⟨W, hW⟩ := (extractRound1MLP_accepts_iff S z).mp hacc
    exact lsProof_sound_lsPolytope π (ls_product_matrix_gluing hnegB hW hy).2 hr

/-- **Dash (2002 / 2005 *MOR*) Unrestricted `1`-Round `LSDAGProof` → Polynomial `MonotoneLPCircuit`
Interpolant (`lsDAG_round1_to_mlp_interpolant`).** -/
theorem lsDAG_round1_to_mlp_interpolant {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (hnegB : SplitCNF.zNegOnlyInB S) (π : LSDAGProof S.toCNF) (hr : π.rounds ≤ 1) :
    let C := extractRound1MLP S
    C.size = 2 * (nA + nZ + 1) * (nA + nZ + 1) + 2 + 2 * (nA + nZ) +
      (2 * (nA + nZ) + 1) * (1 + 2 * (nA + nZ) + S.clausesA.length) + nZ ∧
    SeparatesMLP C
      (fun z => ∃ x : Assignment nA, S.evalA x z = true)
      (fun z => ∃ y : Assignment nB, S.evalB y z = true) := by
  refine ⟨by simp only [extractRound1MLP, MonotoneLPCircuit.size, List.length_map,
    splitAZSDPConstraints_length]; ring, fun z ⟨x, hx⟩ => ?_, fun z ⟨y, hy⟩ hacc => ?_⟩
  · exact (extractRound1MLP_accepts_iff S z).mpr ⟨_, (prodMomentMat_splitAZProtected S hx).1⟩
  · obtain ⟨W, hW⟩ := (extractRound1MLP_accepts_iff S z).mp hacc
    exact lsDAGProof_sound_lsPolytope π (ls_product_matrix_gluing hnegB hW hy).2 hr

/-- **Dash (2002 / 2005 *MOR*) Unrestricted `1`-Round `LSPlusCNFProof` → Polynomial
`MonotoneSDPCircuit` Interpolant (`lsPlus_round1_to_msdp_interpolant`).** -/
theorem lsPlus_round1_to_msdp_interpolant {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (hnegB : SplitCNF.zNegOnlyInB S) (π : LSPlusCNFProof S.toCNF) (hr : π.rounds ≤ 1) :
    let C := extractRound1MSDP S
    C.size = 2 * (nA + nZ + 1) * (nA + nZ + 1) + 2 + 2 * (nA + nZ) +
      (2 * (nA + nZ) + 1) * (1 + 2 * (nA + nZ) + S.clausesA.length) + nZ ∧
    SeparatesMSDP C
      (fun z => ∃ x : Assignment nA, S.evalA x z = true)
      (fun z => ∃ y : Assignment nB, S.evalB y z = true) := by
  refine ⟨by simp only [extractRound1MSDP, MonotoneSDPCircuit.size,
    splitAZSDPConstraints_length]; ring, fun z ⟨x, hx⟩ => ?_, fun z ⟨y, hy⟩ hacc => ?_⟩
  · exact (extractRound1MSDP_accepts_iff S z).mpr ⟨_, prodMomentMat_splitAZProtected S hx⟩
  · obtain ⟨W, hW, hpsd⟩ := (extractRound1MSDP_accepts_iff S z).mp hacc
    exact lsPlusCNFProof_sound_lsPlusMatPolytope π
      (lsPlus_product_matrix_gluing hnegB hW hpsd hy).2 hr

/-- **Dash (2002 / 2005 *MOR*) Unrestricted `1`-Round `LSPlusDAGProof` → Polynomial
`MonotoneSDPCircuit` Interpolant (`lsPlusDAG_round1_to_msdp_interpolant`).** -/
theorem lsPlusDAG_round1_to_msdp_interpolant {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (hnegB : SplitCNF.zNegOnlyInB S) (π : LSPlusDAGProof S.toCNF) (hr : π.rounds ≤ 1) :
    let C := extractRound1MSDP S
    C.size = 2 * (nA + nZ + 1) * (nA + nZ + 1) + 2 + 2 * (nA + nZ) +
      (2 * (nA + nZ) + 1) * (1 + 2 * (nA + nZ) + S.clausesA.length) + nZ ∧
    SeparatesMSDP C
      (fun z => ∃ x : Assignment nA, S.evalA x z = true)
      (fun z => ∃ y : Assignment nB, S.evalB y z = true) :=
  lsPlus_round1_to_msdp_interpolant S hnegB (lsPlusDAG_to_lsPlusCNF π)
    (le_trans (lsPlusDAG_to_lsPlusCNF_bounds π).2 hr)

/-! ## Section 4: Explicit `O(n²)` Lovász `ϑ` `MonotoneSDPCircuit` & Barrier Separation -/

/-- Explicit `O(n²)` Lovász `ϑ` monotone SDP circuit `lovaszThetaMSDP n k` on edge variables
`Fin (n * n)`: checks existence of an `(n + 1) × (n + 1)` symmetric PSD matrix `M` with
`M 0 0 = 1`, `M 0 u.succ = M u.succ u.succ`, `0 ≤ M u.succ v.succ`,
`M u.succ v.succ ≤ z_{u, v}` for `u ≠ v`, and trace `∑_u M u.succ u.succ ≥ k`. -/
def lovaszThetaMSDP (n k : Nat) : MonotoneSDPCircuit (n * n) where
  matDim := n + 1
  constraints :=
    [entrySDP 0 0 1 1, entrySDP 0 0 (-1) (-1)] ++
    (List.finRange n).flatMap (fun u =>
      [diffEntrySDP 0 u.succ u.succ u.succ 0, diffEntrySDP u.succ u.succ 0 u.succ 0]) ++
    ((List.finRange n).flatMap fun u =>
      (List.finRange n).map fun v => entrySDP u.succ v.succ 1 0) ++
    ((List.finRange n).flatMap fun u =>
      (List.finRange n).map fun v =>
        if u = v then mkSDPConstraint (fun _ _ => 0) 0
        else ⟨fun a b => if a = u.succ ∧ b = v.succ then -1 else 0,
              fun e => if e = edgeVar n u v then 1 else 0,
              fun e => by split_ifs <;> norm_num, 0⟩) ++
    [mkSDPConstraint (fun a b => if a = b ∧ a ≠ 0 then 1 else 0) (k : ℚ)]

/-- Explicit quadratic size bound `(lovaszThetaMSDP n k).size ≤ 3n² + 4n + 4`. -/
theorem lovaszThetaMSDP_size_le (n k : Nat) :
    (lovaszThetaMSDP n k).size ≤ 3 * n * n + 4 * n + 4 := by
  have hflat : ∀ {α β : Type} (xs : List α) (f : α → List β) (c : Nat),
      (∀ x ∈ xs, (f x).length = c) → (xs.flatMap f).length = xs.length * c := by
    intro α β xs f c hc
    induction xs with
    | nil => simp
    | cons x xs ih =>
        rw [List.flatMap_cons, List.length_append, hc x List.mem_cons_self,
          ih (fun y hy => hc y (List.mem_cons_of_mem _ hy)), List.length_cons]
        ring
  dsimp only [lovaszThetaMSDP, MonotoneSDPCircuit.size]
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [hflat (List.finRange n) _ 2 (fun _ _ => by simp),
    hflat (List.finRange n) _ n (fun _ _ => by simp),
    hflat (List.finRange n) _ n (fun _ _ => by simp)]
  simp only [List.length_finRange]
  have h : (n + 1) * (n + 1) + (2 + n * 2 + n * n + n * n + 1) = 3 * n * n + 4 * n + 4 := by ring
  omega

/-- **Lovász `ϑ` Monotone SDP Separation on `Clique–Coloring`
(`lovaszThetaMSDP_separates_clique_coloring`):**
For every `1 ≤ k`, `lovaszThetaMSDP n k` accepts every `k`-clique graph and rejects every
`(k - 1)`-colorable graph via the exact PSD test vectors `v_c = (-1, 1_{col⁻¹(c)})`. -/
theorem lovaszThetaMSDP_separates_clique_coloring {n k : Nat} (hk : 1 ≤ k) :
    SeparatesMSDP (lovaszThetaMSDP n k)
      (fun z => ∃ S : Finset (Fin n), S.card = k ∧ z = cliqueAssign S)
      (fun z => ∃ col : Fin n → Fin (k - 1), z = coloringAssign col) := by
  have htrace : ∀ (M : Fin (n + 1) → Fin (n + 1) → ℚ),
      qSum (List.finRange (n + 1)) (fun a => qSum (List.finRange (n + 1))
        (fun b => (if a = b ∧ a ≠ 0 then (1 : ℚ) else 0) * M a b)) =
      qSum (List.finRange n) (fun u => M u.succ u.succ) := fun M => by
    rw [qSum_finRange_succ_s]
    have h0 : qSum (List.finRange (n + 1)) (fun b =>
        (if (0 : Fin (n + 1)) = b ∧ (0 : Fin (n + 1)) ≠ 0 then (1 : ℚ) else 0) * M 0 b) = 0 :=
      qSum_zero_s fun _ _ => by simp
    rw [h0, zero_add]
    refine qSum_congr_s fun u _ => ?_
    have h1 : qSum (List.finRange (n + 1)) (fun b =>
        (if u.succ = b ∧ u.succ ≠ 0 then (1 : ℚ) else 0) * M u.succ b) =
        qSum (List.finRange (n + 1)) (fun b => if b = u.succ then M u.succ u.succ else 0) :=
      qSum_congr_s fun b _ => by
        by_cases hb : b = u.succ
        · subst hb; simp [Fin.succ_ne_zero]
        · have hne : u.succ ≠ b := fun h => hb h.symm
          simp [hb, hne]
    rw [h1, qSum_ite_eq_nodup_s u.succ _ (List.nodup_finRange _) (List.mem_finRange _)]
  refine ⟨fun z ⟨S, hcard, hz⟩ => ?_, fun z ⟨col, hz⟩ hacc => ?_⟩
  · subst hz
    let x : Fin n → ℚ := fun u => if u ∈ S then 1 else 0
    have hcube : InUnitCube x := fun u => by dsimp only [x]; split_ifs <;> norm_num
    dsimp only [MonotoneSDPCircuit.Accepts, lovaszThetaMSDP]
    refine ⟨prodMomentMat x, prodMomentMat_symm x, prodMomentMat_psd hcube, fun con hmem => ?_⟩
    simp only [List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false, List.mem_finRange, true_and] at hmem
    rcases hmem with ((((rfl | rfl) | ⟨u, (rfl | rfl)⟩) | ⟨u, v, rfl⟩) | ⟨u, v, rfl⟩) | rfl
    · rw [entrySDP_holds_iff]; simp [prodMomentMat]
    · rw [entrySDP_holds_iff]; simp [prodMomentMat]
    · rw [diffEntrySDP_holds_iff]; simp [prodMomentMat]
    · rw [diffEntrySDP_holds_iff]; simp [prodMomentMat]
    · rw [entrySDP_holds_iff]
      dsimp only [prodMomentMat]; simp only [Fin.cases_succ]
      by_cases huv : u = v
      · subst huv; simp [(hcube u).1]
      · simp only [huv, ↓reduceIte, one_mul]; exact mul_nonneg (hcube u).1 (hcube v).1
    · by_cases huv : u = v
      · simp only [huv, ↓reduceIte]
        rw [mkSDPConstraint_holds_iff]
        rw [qSum_zero_s (fun _ _ => qSum_zero_s (fun _ _ => zero_mul _))]
      · simp only [huv, ↓reduceIte, MonotoneSDPConstraint.Holds]
        rw [qSum_single_entry_s, qSum_ite_mul_finRange_s, one_mul]
        dsimp only [prodMomentMat]; simp only [Fin.cases_succ, huv, ↓reduceIte]
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · have hce : cliqueAssign S (edgeVar n u v) = true :=
            (cliqueAssign_edgeVar S u v).mpr ⟨hu, hv, huv⟩
          simp [x, hu, hv, hce, boolToRat]
        · simp [x, hu, hv]; cases cliqueAssign S (edgeVar n u v) <;> norm_num [boolToRat]
        · simp [x, hu, hv]; cases cliqueAssign S (edgeVar n u v) <;> norm_num [boolToRat]
        · simp [x, hu, hv]; cases cliqueAssign S (edgeVar n u v) <;> norm_num [boolToRat]
    · rw [mkSDPConstraint_holds_iff, htrace]
      have hdiag : qSum (List.finRange n) (fun u => prodMomentMat x u.succ u.succ) = (S.card : ℚ) := by
        rw [qSum_finRange_eq_sum_s]
        have heq : (∑ u : Fin n, prodMomentMat x u.succ u.succ) =
            ∑ u : Fin n, if u ∈ S then (1 : ℚ) else 0 :=
          Finset.sum_congr rfl fun u _ => by simp [prodMomentMat, x]
        rw [heq, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hdiag, hcard]
  · subst hz
    dsimp only [MonotoneSDPCircuit.Accepts, lovaszThetaMSDP] at hacc
    obtain ⟨M, hsym, hpsd, hM⟩ := hacc
    have h00 : M 0 0 = 1 := by
      have h1 := (entrySDP_holds_iff (nZ := n * n) 0 0 1 1 M _).mp (hM _ (by simp))
      have h2 := (entrySDP_holds_iff (nZ := n * n) 0 0 (-1) (-1) M _).mp (hM _ (by simp))
      linarith
    have hdiag : ∀ u : Fin n, M 0 u.succ = M u.succ u.succ := fun u => by
      have h1 := (diffEntrySDP_holds_iff (nZ := n * n) 0 u.succ u.succ u.succ 0 M _).mp
        (hM _ (by simp only [List.mem_append, List.mem_flatMap, List.mem_cons,
          List.mem_finRange, true_and]; left; left; left; right; exact ⟨u, Or.inl rfl⟩))
      have h2 := (diffEntrySDP_holds_iff (nZ := n * n) u.succ u.succ 0 u.succ 0 M _).mp
        (hM _ (by simp only [List.mem_append, List.mem_flatMap, List.mem_cons,
          List.mem_finRange, true_and]; left; left; left; right; exact ⟨u, Or.inr (Or.inl rfl)⟩))
      linarith
    have hnn_uv : ∀ u v : Fin n, 0 ≤ M u.succ v.succ := fun u v => by
      have h := (entrySDP_holds_iff (nZ := n * n) u.succ v.succ 1 0 M _).mp
        (hM _ (by simp only [List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_finRange, true_and]; left; left; right; exact ⟨u, v, rfl⟩))
      linarith
    have hsame_zero : ∀ u v : Fin n, u ≠ v → col u = col v → M u.succ v.succ = 0 := by
      intro u v huv hcol
      have hcon := hM (if u = v then mkSDPConstraint (fun _ _ => 0) 0
          else ⟨fun a b => if a = u.succ ∧ b = v.succ then -1 else 0,
                fun e => if e = edgeVar n u v then 1 else 0,
                fun e => by split_ifs <;> norm_num, 0⟩)
        (by simp only [List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_finRange, true_and]; left; right; exact ⟨u, v, rfl⟩)
      simp only [huv, ↓reduceIte, MonotoneSDPConstraint.Holds] at hcon
      rw [qSum_single_entry_s, qSum_ite_mul_finRange_s, one_mul] at hcon
      have hfalse : coloringAssign col (edgeVar n u v) = false := by
        cases h : coloringAssign col (edgeVar n u v) with
        | false => rfl
        | true => exact False.elim (((coloringAssign_edgeVar col u v).mp h) hcol)
      rw [hfalse] at hcon
      simp only [boolToRat, Bool.false_eq_true, ↓reduceIte] at hcon
      have hge := hnn_uv u v
      linarith
    have hcolor_le : ∀ c : Fin (k - 1),
        qSum (List.finRange n) (fun u => if col u = c then M u.succ u.succ else 0) ≤ 1 := by
      intro c
      let w : Fin n → ℚ := fun u => if col u = c then 1 else 0
      let vc : Fin (n + 1) → ℚ := Fin.cases (-1) w
      have hq := hpsd vc
      dsimp only [quadForm, bilinForm] at hq
      rw [← qSum_eq_saRatSum, qSum_finRange_succ_s] at hq
      have hrow0 : vc 0 * SheraliAdamsCore.ratSum (List.finRange (n + 1)) (fun j => M 0 j * vc j) =
          1 - qSum (List.finRange n) (fun u => if col u = c then M u.succ u.succ else 0) := by
        rw [← qSum_eq_saRatSum, qSum_finRange_succ_s]
        dsimp only [vc]; simp only [Fin.cases_zero, Fin.cases_succ, h00]
        have hs : qSum (List.finRange n) (fun j => M 0 j.succ * w j) =
            qSum (List.finRange n) (fun u => if col u = c then M u.succ u.succ else 0) :=
          qSum_congr_s fun u _ => by dsimp only [w]; rw [hdiag u]; split_ifs <;> ring
        rw [hs]; ring
      have hrows : qSum (List.finRange n) (fun i => vc i.succ *
            SheraliAdamsCore.ratSum (List.finRange (n + 1)) (fun j => M i.succ j * vc j)) = 0 := by
        refine qSum_zero_s fun u _ => ?_
        dsimp only [vc]; simp only [Fin.cases_succ]
        by_cases hcu : col u = c
        · have hwu : w u = 1 := by simp [w, hcu]
          rw [hwu, one_mul, ← qSum_eq_saRatSum, qSum_finRange_succ_s]
          simp only [Fin.cases_zero, Fin.cases_succ]
          have hcol_u : qSum (List.finRange n) (fun v => M u.succ v.succ * w v) = M u.succ u.succ := by
            have hc : qSum (List.finRange n) (fun v => M u.succ v.succ * w v) =
                qSum (List.finRange n) (fun v => if v = u then M u.succ u.succ else 0) := by
              refine qSum_congr_s fun v _ => ?_
              by_cases hvu : v = u
              · subst hvu; simp [w, hcu]
              · simp only [hvu, ↓reduceIte]
                by_cases hcv : col v = c
                · have hne : u ≠ v := fun h => hvu h.symm
                  rw [hsame_zero u v hne (hcu.trans hcv.symm), zero_mul]
                · simp [w, hcv]
            rw [hc, qSum_ite_eq_nodup_s u _ (List.nodup_finRange _) (List.mem_finRange _)]
          rw [hcol_u, hsym u.succ 0, hdiag u]; ring
        · have hwu : w u = 0 := by simp [w, hcu]
          rw [hwu, zero_mul]
      rw [hrow0, hrows, add_zero] at hq
      linarith
    have hsum_le : qSum (List.finRange n) (fun u => M u.succ u.succ) ≤ ((k - 1 : Nat) : ℚ) := by
      have hpart : qSum (List.finRange n) (fun u => M u.succ u.succ) =
          qSum (List.finRange (k - 1)) (fun c =>
            qSum (List.finRange n) (fun u => if col u = c then M u.succ u.succ else 0)) := by
        rw [qSum_swap_s]
        refine qSum_congr_s fun u _ => ?_
        have h1 : qSum (List.finRange (k - 1)) (fun c => if col u = c then M u.succ u.succ else 0) =
            qSum (List.finRange (k - 1)) (fun c => if c = col u then M u.succ u.succ else 0) :=
          qSum_congr_s fun c _ => by simp only [eq_comm]
        rw [h1, qSum_ite_eq_nodup_s (col u) _ (List.nodup_finRange _) (List.mem_finRange _)]
      rw [hpart]
      have hle := qSum_le_s (xs := List.finRange (k - 1)) (fun c _ => hcolor_le c)
      rw [qSum_finRange_const_s, mul_one] at hle
      exact hle
    have htrace_ge := (mkSDPConstraint_holds_iff _ _ M _).mp
      (hM (mkSDPConstraint (fun a b => if a = b ∧ a ≠ 0 then 1 else 0) (k : ℚ))
        (by simp))
    rw [htrace] at htrace_ge
    have hk_cast : ((k - 1 : Nat) : ℚ) + 1 = (k : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel hk
    linarith

/-- **Semidefinite Interpolation Horizon Separation (`lsPlus_msdp_vs_monotone_real_separation`):**
On `Clique–Coloring` (`k = t² + 1`, `2 ≤ t`, `2048 t⁸ ≤ n`), the constructive `MonotoneSDPCircuit`
`lovaszThetaMSDP n (t² + 1)` separates `(t² + 1)`-cliques from `t²`-colorings in explicit
quadratic size `≤ 3n² + 4n + 4`, whereas every `MonotoneRealCircuit` separating them requires
exponential size `≥ 2^t`. -/
theorem lsPlus_msdp_vs_monotone_real_separation {t n : Nat}
    (ht : 2 ≤ t) (hn : 2048 * t ^ 8 ≤ n) :
    (lovaszThetaMSDP n (t ^ 2 + 1)).size ≤ 3 * n * n + 4 * n + 4 ∧
    SeparatesMSDP (lovaszThetaMSDP n (t ^ 2 + 1))
      (fun z => ∃ S : Finset (Fin n), S.card = t ^ 2 + 1 ∧ z = cliqueAssign S)
      (fun z => ∃ col : Fin n → Fin (t ^ 2), z = coloringAssign col) ∧
    ∀ C : MonotoneRealCircuit (n * n),
      SeparatesMRCCliqueColoring n (t ^ 2 + 1) C → 2 ^ t ≤ C.size := by
  refine ⟨lovaszThetaMSDP_size_le n (t ^ 2 + 1), ?_, fun C hsep => ?_⟩
  · exact lovaszThetaMSDP_separates_clique_coloring (n := n) (k := t ^ 2 + 1) (by omega)
  · exact monotone_real_circuit_clique_coloring_exp_lb ht hn
      (strictlySeparatesMRCCliqueColoring_of_separates hsep)

end LovaszThetaSDP

end PNP.LovaszThetaSDPInterpolation
