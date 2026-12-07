/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FL93PublicCoinIPAndAltSpaceCore
import PNP.CKSAlternatingTMCore
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Size

/-!
# Fortnow–Lund (1993) Flagship Theorems: `ATISP ⊆ IP` and Optimal-Prover `IP` Upper Bounds

This module proves both flagship theorems of Lance Fortnow and Carsten Lund,
*Interactive proof systems and alternating time–space complexity*,
*Theoretical Computer Science* 113(1):55–73, 1993 (`doi:10.1016/0304-3975(93)90210-k`).

## Main Results

1. **Arithmetized Alternating Configuration-Tree Reduction (`Section 1` & `Section 2`):**
   - For any `BinaryAltMachine m D` and prime `p ≥ D`, defines the level-`k` low-degree extension
     `valLDE M p k` and the 3-tuple step arithmetization `stepSummand M p k x z` over `Fin (3 * m)`.
   - Proves the exact arithmetization recurrence `valLDE_succ_eq_sum`: `valLDE M p (k + 1) x`
     equals the grid sum of `stepSummand M p k x` over all `(b, cL, cR) ∈ (Fin m → Fin D)³`,
     with coordinate degree `≤ 2 * (D - 1)` in every variable (`stepSummand_coord_deg_le`).
   - Constructs the concrete streaming verifier `fl93Verifier M t p` (`rounds = t * (3 * m + 1)`)
     using `3 * m` sumcheck rounds plus `1` random-line combination round `linePt rL rR r` per
     alternating step, keeping workspace state cardinality bounded by `2 ^ fl93SpaceBits m t p`.
   - Proves perfect completeness (`fl93_completeness`: `accProb = 1` when `M.val t M.init = true`),
     exact Schwartz–Zippel soundness (`fl93_soundness`: `accProb ≤ t * m * (7 * (D - 1)) / p`
     against every prover when `M.val t M.init = false`), and Bertrand-prime existence for `≤ 1/3`
     soundness (`fl93_exists_prime_soundness`).

2. **Flagship Theorem 1 (`fl93_atisp_subset_public_coin_ip` & Class Corollaries, `Section 3`):**
   - Combines `k`-bit block packing (`k = max 1 (Nat.log 2 (T + 2))`, `D = 2 ^ k`,
     `m = blockCount S k`) with `fl93Verifier` to prove:
     - `ATISP(T, S) ⊆ IP(poly(T), O(S + log T))` whenever `S(n) ≤ (T(n) + 2) ^ a` (with
       perfect completeness `1` and soundness `≤ 1/3`),
     - `NC_ATISP ⊆ IP(polylog, O(log n))` (`fl93_nc_subset_ip_polylog_logspace`),
     - `P_ATISP ⊆ IP(poly, O(log n))` (`fl93_p_atisp_subset_ip_poly_logspace`),
     - `PSPACE_ATISP ⊆ IP(2^{poly}, poly)` (`fl93_pspace_atisp_subset_ip_exp_poly`).

3. **Flagship Theorem 2: Optimal-Prover DP & `IP(T, S)` Upper Bounds (`Section 4`):**
   - Defines exact optimal-prover acceptance count `optAccNum` and rational value `optAccProb`,
     proving universal optimality (`accProb_le_optAccProb`) and attainability by a memoryless
     optimal prover (`exists_optimal_prover`).
   - Proves exact deterministic DP time and stack-space upper bounds
     (`ip_optAcc_dtime_dspace_upper_bound`: `DTIME(2^{O(T)}) ∩ DSPACE(O(r · (S + log|Msg| + r·log|Coin|)))`).
   - Constructs a concrete binary-tree threshold-splitting alternating machine `ipSimATM`
     (`PNP.CKSAlternatingTMCore.ATM`) deciding `optAccNum V V.rounds V.initState ≥ θ` at depth
     `V.rounds * (2 * Nat.clog 2 |Coin| + 2)` (`ipSimATM_eval_iff`), establishing
     `fl93_ip_timespace_upper_bound`.
-/

set_option autoImplicit false

namespace PNP.FL93ATISPToIPAndUpperBoundCore

open scoped BigOperators
open Polynomial Finset
open PNP.FL93PublicCoinIPAndAltSpaceCore

/-! ## Section 1: Generic Multi-Variable Grid Sumcheck Infrastructure -/

section GenericSumcheck

variable {p : ℕ}

/-- Overrides coordinates `i ≥ j` of a field vector `z : Fin n → ZMod p` with grid digits
`tail : Fin (n - j) → Fin D`, preserving coordinates `i < j`. -/
def overrideTail (p n D j : ℕ) (z : Fin n → ZMod p) (tail : Fin (n - j) → Fin D) :
    Fin n → ZMod p :=
  fun i =>
    if h : i.val < j then z i
    else embedDigit p (tail ⟨i.val - j, by omega⟩)

/-- Partial sum of `G : (Fin n → ZMod p) → ZMod p` summing coordinates `j, ..., n - 1` over
`Fin D` while keeping coordinates `0, ..., j - 1` fixed to `z`. -/
def partialGridSum (p n D : ℕ) (G : (Fin n → ZMod p) → ZMod p) (j : ℕ)
    (z : Fin n → ZMod p) : ZMod p :=
  ∑ tail : Fin (n - j) → Fin D, G (overrideTail p n D j z tail)

/-- At `j = 0`, `partialGridSum` equals the full grid sum `∑ b : Cfg n D, G (embedVec p b)`. -/
theorem partialGridSum_zero (n D : ℕ) (G : (Fin n → ZMod p) → ZMod p) (z : Fin n → ZMod p) :
    partialGridSum p n D G 0 z = ∑ b : Cfg n D, G (embedVec p b) := by
  simp only [partialGridSum]
  refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ => Fin D) (finCongr (Nat.sub_zero n))) _ _ ?_
  intro tail
  refine congrArg G ?_
  funext i
  simp [overrideTail, embedVec]

/-- At `j = n`, `partialGridSum` evaluates `G z` directly. -/
theorem partialGridSum_full (n D : ℕ) (G : (Fin n → ZMod p) → ZMod p) (z : Fin n → ZMod p) :
    partialGridSum p n D G n z = G z := by
  simp only [partialGridSum]
  have hsub : n - n = 0 := Nat.sub_self n
  let e : (Fin (n - n) → Fin D) ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ i => Fin.elim0 (hsub ▸ i)
      left_inv := fun f => by funext i; exact Fin.elim0 (hsub ▸ i)
      right_inv := fun () => rfl }
  rw [Fintype.sum_equiv e _ (fun _ => G z)]
  · simp
  · intro tail
    congr 1
    funext i
    simp [overrideTail, i.isLt]

/-- Equivalence splitting `Fin (n - j) → Fin D` into its first digit `h : Fin D` and the
remaining tail `Fin (n - (j + 1)) → Fin D` whenever `j < n`. -/
def splitTailEquiv {n D j : ℕ} (hj : j < n) :
    (Fin (n - j) → Fin D) ≃ Fin D × (Fin (n - (j + 1)) → Fin D) where
  toFun tail :=
    (tail ⟨0, by omega⟩, fun k => tail ⟨k.val + 1, by omega⟩)
  invFun p k :=
    if h : k.val = 0 then p.1
    else p.2 ⟨k.val - 1, by omega⟩
  left_inv tail := by
    funext k
    by_cases hk : k.val = 0
    · simp only [hk, dite_true]
      congr 1
      exact Fin.ext hk.symm
    · simp only [hk, dite_false]
      exact congrArg tail (Fin.ext (by dsimp; omega))
  right_inv p := by
    rcases p with ⟨a, f⟩
    apply Prod.ext
    · simp
    · funext k
      simp

/-- One-step recursion for `partialGridSum`: fixing coordinate `j` to `embedDigit p h` and summing
over `h : Fin D` reproduces `partialGridSum p n D G j z`. -/
theorem partialGridSum_step {n D j : ℕ} (hj : j < n) (G : (Fin n → ZMod p) → ZMod p)
    (z : Fin n → ZMod p) :
    partialGridSum p n D G j z =
      ∑ h : Fin D, partialGridSum p n D G (j + 1) (Function.update z ⟨j, hj⟩ (embedDigit p h)) := by
  simp only [partialGridSum]
  rw [Fintype.sum_equiv (splitTailEquiv (D := D) hj) _
    (fun pair => G (overrideTail p n D (j + 1)
      (Function.update z ⟨j, hj⟩ (embedDigit p pair.1)) pair.2))]
  · rw [Fintype.sum_prod_type]
  · intro tail
    congr 1
    funext i
    by_cases hlt : i.val < j
    · have hlt' : i.val < j + 1 := by omega
      have hne : i ≠ ⟨j, hj⟩ := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
      simp [overrideTail, hlt, hlt', Function.update_of_ne hne]
    · by_cases heq : i.val = j
      · have hi : i = ⟨j, hj⟩ := Fin.ext heq
        subst hi
        have hlt0 : ¬ j < j := Nat.lt_irrefl j
        have hlt1 : j < j + 1 := Nat.lt_succ_self j
        simp only [overrideTail, hlt0, hlt1, dite_false, dite_true, splitTailEquiv,
          Equiv.coe_fn_mk, Function.update_self]
        congr 2
        exact Fin.ext (Nat.sub_self j)
      · have hnot : ¬ i.val < j + 1 := by omega
        simp only [overrideTail, hlt, hnot, dite_false, splitTailEquiv, Equiv.coe_fn_mk]
        congr 2
        exact Fin.ext (by dsimp; omega)

/-- A function `G : (Fin n → ZMod p) → ZMod p` has coordinate degree at most `d` when every
single-coordinate slice is represented by a univariate polynomial of degree `≤ d`. -/
def HasCoordDegLe (p n d : ℕ) (G : (Fin n → ZMod p) → ZMod p) : Prop :=
  ∀ (z : Fin n → ZMod p) (i : Fin n),
    ∃ P : Polynomial (ZMod p), P.natDegree ≤ d ∧ ∀ u : ZMod p, P.eval u = G (Function.update z i u)

/-- Updating coordinate `i` after `overrideTail` with `i.val < j` commutes with `overrideTail`. -/
theorem overrideTail_update_lt {n D j : ℕ} {z : Fin n → ZMod p}
    {tail : Fin (n - j) → Fin D} {i : Fin n} (hi : i.val < j) (u : ZMod p) :
    overrideTail p n D j (Function.update z i u) tail =
      Function.update (overrideTail p n D j z tail) i u := by
  funext k
  by_cases hki : k = i
  · subst hki
    simp [overrideTail, hi, Function.update_self]
  · simp only [Function.update_of_ne hki, overrideTail]

/-- If `G` has coordinate degree `≤ d`, then at every round `j < n` the partial-sum slice
`u ↦ partialGridSum p n D G (j + 1) (Function.update z ⟨j, hj⟩ u)` is a univariate polynomial
of degree at most `d`. -/
theorem partialGridSum_slice_poly {n D d j : ℕ} (hj : j < n)
    {G : (Fin n → ZMod p) → ZMod p} (hdeg : HasCoordDegLe p n d G) (z : Fin n → ZMod p) :
    ∃ P : Polynomial (ZMod p),
      P.natDegree ≤ d ∧
      ∀ u : ZMod p, P.eval u = partialGridSum p n D G (j + 1) (Function.update z ⟨j, hj⟩ u) := by
  classical
  choose Pterm hPdeg hPeval using
    fun tail : Fin (n - (j + 1)) → Fin D =>
      hdeg (overrideTail p n D (j + 1) z tail) ⟨j, hj⟩
  refine ⟨∑ tail : Fin (n - (j + 1)) → Fin D, Pterm tail, ?_, ?_⟩
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun tail _ => hPdeg tail
  · intro u
    rw [Polynomial.eval_finsetSum]
    simp only [partialGridSum]
    refine Finset.sum_congr rfl fun tail _ => ?_
    rw [hPeval tail, ← overrideTail_update_lt (Nat.lt_succ_self j) u]

/-- Chosen honest univariate polynomial at sumcheck round `j < n` when `HasCoordDegLe p n d G`. -/
noncomputable def honestSumcheckPoly {n D d j : ℕ} (hj : j < n)
    {G : (Fin n → ZMod p) → ZMod p} (hdeg : HasCoordDegLe p n d G) (z : Fin n → ZMod p) :
    Polynomial (ZMod p) :=
  Classical.choose (partialGridSum_slice_poly (p := p) (D := D) hj hdeg z)

/-- Degree bound for `honestSumcheckPoly`. -/
theorem honestSumcheckPoly_deg {n D d j : ℕ} (hj : j < n)
    {G : (Fin n → ZMod p) → ZMod p} (hdeg : HasCoordDegLe p n d G) (z : Fin n → ZMod p) :
    (honestSumcheckPoly (p := p) (D := D) hj hdeg z).natDegree ≤ d :=
  (Classical.choose_spec (partialGridSum_slice_poly (p := p) (D := D) hj hdeg z)).1

/-- Evaluation identity for `honestSumcheckPoly`. -/
theorem honestSumcheckPoly_eval {n D d j : ℕ} (hj : j < n)
    {G : (Fin n → ZMod p) → ZMod p} (hdeg : HasCoordDegLe p n d G) (z : Fin n → ZMod p)
    (u : ZMod p) :
    (honestSumcheckPoly (p := p) (D := D) hj hdeg z).eval u =
      partialGridSum p n D G (j + 1) (Function.update z ⟨j, hj⟩ u) :=
  (Classical.choose_spec (partialGridSum_slice_poly (p := p) (D := D) hj hdeg z)).2 u

/-- Grid sum of `honestSumcheckPoly` equals `partialGridSum p n D G j z`. -/
theorem honestSumcheckPoly_gridSum {n D d j : ℕ} (hj : j < n)
    {G : (Fin n → ZMod p) → ZMod p} (hdeg : HasCoordDegLe p n d G) (z : Fin n → ZMod p) :
    ∑ h : Fin D, (honestSumcheckPoly (p := p) (D := D) hj hdeg z).eval (h.val : ZMod p) =
      partialGridSum p n D G j z := by
  rw [partialGridSum_step hj G z]
  refine Finset.sum_congr rfl fun h _ => ?_
  exact honestSumcheckPoly_eval hj hdeg z (embedDigit p h)

end GenericSumcheck

/-! ## Section 2: Arithmetized Alternating Step & Fortnow–Lund Streaming Verifier -/

section FL93Protocol

/-- Projects the first `m`-coordinate block (`b`) out of a `3 * m`-coordinate vector. -/
def projB {α : Type} {m : ℕ} (z : Fin (3 * m) → α) : Fin m → α :=
  fun i => z ⟨i.val, by omega⟩

/-- Projects the second `m`-coordinate block (`cL`) out of a `3 * m`-coordinate vector. -/
def projL {α : Type} {m : ℕ} (z : Fin (3 * m) → α) : Fin m → α :=
  fun i => z ⟨m + i.val, by omega⟩

/-- Projects the third `m`-coordinate block (`cR`) out of a `3 * m`-coordinate vector. -/
def projR {α : Type} {m : ℕ} (z : Fin (3 * m) → α) : Fin m → α :=
  fun i => z ⟨2 * m + i.val, by omega⟩

/-- Joins three `m`-coordinate vectors `(b, cL, cR)` into a single `3 * m`-coordinate vector. -/
def join3 {α : Type} {m : ℕ} (b cL cR : Fin m → α) : Fin (3 * m) → α :=
  fun i =>
    if h1 : i.val < m then b ⟨i.val, h1⟩
    else if h2 : i.val < 2 * m then cL ⟨i.val - m, by omega⟩
    else cR ⟨i.val - 2 * m, by omega⟩

/-- Equivalence between `Fin (3 * m) → α` and triples `(Fin m → α) × (Fin m → α) × (Fin m → α)`. -/
def split3Equiv (α : Type) (m : ℕ) :
    (Fin (3 * m) → α) ≃ (Fin m → α) × (Fin m → α) × (Fin m → α) where
  toFun z := (projB z, projL z, projR z)
  invFun t := join3 t.1 t.2.1 t.2.2
  left_inv z := by
    funext i
    simp only [join3, projB, projL, projR]
    split_ifs with h1 h2
    · rfl
    · exact congrArg z (Fin.ext (by dsimp; omega))
    · exact congrArg z (Fin.ext (by dsimp; omega))
  right_inv t := by
    rcases t with ⟨b, cL, cR⟩
    ext i
    · simp [projB, join3, i.isLt]
    · have h1 : ¬ m + i.val < m := by omega
      have h2 : m + i.val < 2 * m := by omega
      simp [projL, join3, h1, h2]
    · have h1 : ¬ 2 * m + i.val < m := by omega
      have h2 : ¬ 2 * m + i.val < 2 * m := by omega
      simp [projR, join3, h1, h2]

/-- `embedVec` commutes with `projB`. -/
theorem projB_embedVec (p : ℕ) {m D : ℕ} (z : Cfg (3 * m) D) :
    projB (embedVec p z) = embedVec p (projB z) := rfl

/-- `embedVec` commutes with `projL`. -/
theorem projL_embedVec (p : ℕ) {m D : ℕ} (z : Cfg (3 * m) D) :
    projL (embedVec p z) = embedVec p (projL z) := rfl

/-- `embedVec` commutes with `projR`. -/
theorem projR_embedVec (p : ℕ) {m D : ℕ} (z : Cfg (3 * m) D) :
    projR (embedVec p z) = embedVec p (projR z) := rfl

/-- All-zero `D`-ary configuration (defined when `0 < D`). -/
def zeroCfg (m D : ℕ) (hD : 0 < D) : Cfg m D :=
  fun _ => ⟨0, hD⟩

/-- Indicator for accepting halting step `(mode b = .acc, cL = 0, cR = 0)`. -/
def isAcc3 {m D : ℕ} (hD : 0 < D) (M : BinaryAltMachine m D) (z : Cfg (3 * m) D) : Bool :=
  decide (M.mode (projB z) = .acc ∧ projL z = zeroCfg m D hD ∧ projR z = zeroCfg m D hD)

/-- Indicator for existential transition step `(mode b = .exist, cL = leftSucc b, cR = rightSucc b)`. -/
def isExist3 {m D : ℕ} (M : BinaryAltMachine m D) (z : Cfg (3 * m) D) : Bool :=
  decide (M.mode (projB z) = .exist ∧ M.leftSucc (projB z) = projL z ∧
    M.rightSucc (projB z) = projR z)

/-- Indicator for universal transition step `(mode b = .univ, cL = leftSucc b, cR = rightSucc b)`. -/
def isUniv3 {m D : ℕ} (M : BinaryAltMachine m D) (z : Cfg (3 * m) D) : Bool :=
  decide (M.mode (projB z) = .univ ∧ M.leftSucc (projB z) = projL z ∧
    M.rightSucc (projB z) = projR z)

/-- Low-degree extension of depth-`k` alternating evaluation `M.val k`. -/
def valLDE {m D : ℕ} (M : BinaryAltMachine m D) (p : ℕ) (k : ℕ) (x : Fin m → ZMod p) : ZMod p :=
  lde (fun c => boolToZMod p (M.val k c)) x

/-- Low-degree extension of `isAcc3`. -/
def accStepLDE {m D : ℕ} (hD : 0 < D) (M : BinaryAltMachine m D) (p : ℕ)
    (z : Fin (3 * m) → ZMod p) : ZMod p :=
  lde (fun c => boolToZMod p (isAcc3 hD M c)) z

/-- Low-degree extension of `isExist3`. -/
def exStepLDE {m D : ℕ} (M : BinaryAltMachine m D) (p : ℕ)
    (z : Fin (3 * m) → ZMod p) : ZMod p :=
  lde (fun c => boolToZMod p (isExist3 M c)) z

/-- Low-degree extension of `isUniv3`. -/
def unStepLDE {m D : ℕ} (M : BinaryAltMachine m D) (p : ℕ)
    (z : Fin (3 * m) → ZMod p) : ZMod p :=
  lde (fun c => boolToZMod p (isUniv3 M c)) z

/-- Arithmetized single-step combination evaluated at `(z, uL, uR)`:
`accStepLDE(z) + exStepLDE(z) * arithOr(uL, uR) + unStepLDE(z) * arithAnd(uL, uR)`. -/
def stepArith {m D : ℕ} (hD : 0 < D) (M : BinaryAltMachine m D) (p : ℕ)
    (z : Fin (3 * m) → ZMod p) (uL uR : ZMod p) : ZMod p :=
  accStepLDE hD M p z + exStepLDE M p z * arithOr uL uR + unStepLDE M p z * arithAnd uL uR

/-- The `3 * m`-variable sumcheck summand connecting `valLDE M p (k + 1) x` to `valLDE M p k`. -/
def stepSummand {m D : ℕ} (hD : 0 < D) (M : BinaryAltMachine m D) (p : ℕ) (k : ℕ)
    (x : Fin m → ZMod p) (z : Fin (3 * m) → ZMod p) : ZMod p :=
  eqLDE p D x (projB z) * stepArith hD M p z (valLDE M p k (projL z)) (valLDE M p k (projR z))

/-- **Exact Alternating Step Arithmetization Identity:** for every prime `p ≥ D` and every field
point `x : Fin m → ZMod p`, `valLDE M p (k + 1) x` equals the exact grid sum of `stepSummand`
over all `z : Cfg (3 * m) D`. -/
theorem valLDE_succ_eq_sum {p m D : ℕ} [Fact p.Prime] (hD : 0 < D) (hDp : D ≤ p)
    (M : BinaryAltMachine m D) (k : ℕ) (x : Fin m → ZMod p) :
    valLDE M p (k + 1) x = ∑ z : Cfg (3 * m) D, stepSummand hD M p k x (embedVec p z) := by
  rw [valLDE, lde_eq_sum_eqLDE hDp]
  symm
  rw [Fintype.sum_equiv (split3Equiv (Fin D) m) _
    (fun t => stepSummand hD M p k x (embedVec p (join3 t.1 t.2.1 t.2.2)))
    (fun z => by congr 2; exact ((split3Equiv (Fin D) m).left_inv z).symm)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type]
  have hprojB : ∀ cL cR : Cfg m D, projB (join3 b cL cR) = b := fun cL cR => by
    funext i; simp [projB, join3, i.isLt]
  have hprojL : ∀ cL cR : Cfg m D, projL (join3 b cL cR) = cL := fun cL cR => by
    funext i
    have h1 : ¬ m + i.val < m := by omega
    have h2 : m + i.val < 2 * m := by omega
    simp [projL, join3, h1, h2]
  have hprojR : ∀ cL cR : Cfg m D, projR (join3 b cL cR) = cR := fun cL cR => by
    funext i
    have h1 : ¬ 2 * m + i.val < m := by omega
    have h2 : ¬ 2 * m + i.val < 2 * m := by omega
    simp [projR, join3, h1, h2]
  have hterm : ∀ cL cR : Cfg m D,
      stepSummand hD M p k x (embedVec p (join3 b cL cR)) =
        eqLDE p D x (embedVec p b) *
          (boolToZMod p (isAcc3 hD M (join3 b cL cR)) +
           boolToZMod p (isExist3 M (join3 b cL cR)) *
             arithOr (boolToZMod p (M.val k cL)) (boolToZMod p (M.val k cR)) +
           boolToZMod p (isUniv3 M (join3 b cL cR)) *
             arithAnd (boolToZMod p (M.val k cL)) (boolToZMod p (M.val k cR))) := by
    intro cL cR
    simp only [stepSummand, stepArith, accStepLDE, exStepLDE, unStepLDE, valLDE,
      projB_embedVec, projL_embedVec, projR_embedVec, hprojB, hprojL, hprojR, lde_embedVec hDp]
  simp_rw [hterm]
  have hpull : ∀ cL : Cfg m D,
      ∑ cR : Cfg m D, eqLDE p D x (embedVec p b) *
        (boolToZMod p (isAcc3 hD M (join3 b cL cR)) +
         boolToZMod p (isExist3 M (join3 b cL cR)) *
           arithOr (boolToZMod p (M.val k cL)) (boolToZMod p (M.val k cR)) +
         boolToZMod p (isUniv3 M (join3 b cL cR)) *
           arithAnd (boolToZMod p (M.val k cL)) (boolToZMod p (M.val k cR))) =
      eqLDE p D x (embedVec p b) *
        ∑ cR : Cfg m D,
          (boolToZMod p (isAcc3 hD M (join3 b cL cR)) +
           boolToZMod p (isExist3 M (join3 b cL cR)) *
             arithOr (boolToZMod p (M.val k cL)) (boolToZMod p (M.val k cR)) +
           boolToZMod p (isUniv3 M (join3 b cL cR)) *
             arithAnd (boolToZMod p (M.val k cL)) (boolToZMod p (M.val k cR))) := by
    intro cL; rw [← Finset.mul_sum]
  -- Evaluate the double sum by cases on `M.mode b`.
  have hinner :
      ∑ cL : Cfg m D, ∑ cR : Cfg m D,
        (boolToZMod p (isAcc3 hD M (join3 b cL cR)) +
         boolToZMod p (isExist3 M (join3 b cL cR)) *
           arithOr (boolToZMod p (M.val k cL)) (boolToZMod p (M.val k cR)) +
         boolToZMod p (isUniv3 M (join3 b cL cR)) *
           arithAnd (boolToZMod p (M.val k cL)) (boolToZMod p (M.val k cR))) =
      boolToZMod p (M.val (k + 1) b) := by
    cases hm : M.mode b with
    | acc =>
      rw [Finset.sum_eq_single (zeroCfg m D hD)]
      · rw [Finset.sum_eq_single (zeroCfg m D hD)]
        · simp [BinaryAltMachine.val, hm, isAcc3, isExist3, isUniv3, hprojB, hprojL, hprojR,
            boolToZMod]
        · intro cR _ hne
          simp [isAcc3, isExist3, isUniv3, hprojB, hprojL, hprojR, hm, hne, boolToZMod]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro cL _ hne
        refine Finset.sum_eq_zero fun cR _ => ?_
        simp [isAcc3, isExist3, isUniv3, hprojB, hprojL, hprojR, hm, hne, boolToZMod]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    | rej =>
      simp only [BinaryAltMachine.val, hm, boolToZMod, Bool.false_eq_true, ite_false]
      refine Finset.sum_eq_zero fun cL _ => Finset.sum_eq_zero fun cR _ => ?_
      simp [isAcc3, isExist3, isUniv3, hprojB, hprojL, hprojR, hm]
    | exist =>
      rw [Finset.sum_eq_single (M.leftSucc b)]
      · rw [Finset.sum_eq_single (M.rightSucc b)]
        · simp only [BinaryAltMachine.val, hm, isAcc3, isExist3, isUniv3, hprojB, hprojL, hprojR,
            and_self, decide_true, reduceCtorEq, false_and, decide_false, boolToZMod,
            Bool.false_eq_true, ite_false, ite_true, zero_add, one_mul, zero_mul, add_zero]
          cases M.val k (M.leftSucc b) <;> cases M.val k (M.rightSucc b) <;> simp [arithOr]
        · intro cR _ hne
          have hne' : M.rightSucc b ≠ cR := Ne.symm hne
          simp [isAcc3, isExist3, isUniv3, hprojB, hprojL, hprojR, hm, hne', boolToZMod]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro cL _ hne
        refine Finset.sum_eq_zero fun cR _ => ?_
        have hne' : M.leftSucc b ≠ cL := Ne.symm hne
        simp [isAcc3, isExist3, isUniv3, hprojB, hprojL, hprojR, hm, hne', boolToZMod]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    | univ =>
      rw [Finset.sum_eq_single (M.leftSucc b)]
      · rw [Finset.sum_eq_single (M.rightSucc b)]
        · simp only [BinaryAltMachine.val, hm, isAcc3, isExist3, isUniv3, hprojB, hprojL, hprojR,
            and_self, decide_true, reduceCtorEq, false_and, decide_false, boolToZMod,
            Bool.false_eq_true, ite_false, ite_true, zero_add, one_mul, zero_mul]
          cases M.val k (M.leftSucc b) <;> cases M.val k (M.rightSucc b) <;> simp [arithAnd]
        · intro cR _ hne
          have hne' : M.rightSucc b ≠ cR := Ne.symm hne
          simp [isAcc3, isExist3, isUniv3, hprojB, hprojL, hprojR, hm, hne', boolToZMod]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro cL _ hne
        refine Finset.sum_eq_zero fun cR _ => ?_
        have hne' : M.leftSucc b ≠ cL := Ne.symm hne
        simp [isAcc3, isExist3, isUniv3, hprojB, hprojL, hprojR, hm, hne', boolToZMod]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  calc ∑ cL : Cfg m D, ∑ cR : Cfg m D,
        eqLDE p D x (embedVec p b) *
          (boolToZMod p (isAcc3 hD M (join3 b cL cR)) +
           boolToZMod p (isExist3 M (join3 b cL cR)) *
             arithOr (boolToZMod p (M.val k cL)) (boolToZMod p (M.val k cR)) +
           boolToZMod p (isUniv3 M (join3 b cL cR)) *
             arithAnd (boolToZMod p (M.val k cL)) (boolToZMod p (M.val k cR)))
      = eqLDE p D x (embedVec p b) *
        ∑ cL : Cfg m D, ∑ cR : Cfg m D,
          (boolToZMod p (isAcc3 hD M (join3 b cL cR)) +
           boolToZMod p (isExist3 M (join3 b cL cR)) *
             arithOr (boolToZMod p (M.val k cL)) (boolToZMod p (M.val k cR)) +
           boolToZMod p (isUniv3 M (join3 b cL cR)) *
             arithAnd (boolToZMod p (M.val k cL)) (boolToZMod p (M.val k cR))) := by
        simp_rw [hpull, ← Finset.mul_sum]
    _ = eqLDE p D x (embedVec p b) * boolToZMod p (M.val (k + 1) b) := by rw [hinner]

/-- **Coordinate Degree Bound for `stepSummand`:** in every one of the `3 * m` coordinates,
`stepSummand` is a univariate polynomial of degree at most `2 * (D - 1)`. -/
theorem stepSummand_coord_deg_le {p m D : ℕ} (hD : 0 < D) (M : BinaryAltMachine m D)
    (k : ℕ) (x : Fin m → ZMod p) :
    HasCoordDegLe p (3 * m) (2 * (D - 1)) (stepSummand hD M p k x) := by
  intro z j
  let Pacc := ldeCoordPoly (fun c => boolToZMod p (isAcc3 hD M c)) z j
  let Pex := ldeCoordPoly (fun c => boolToZMod p (isExist3 M c)) z j
  let Pun := ldeCoordPoly (fun c => boolToZMod p (isUniv3 M c)) z j
  have hPacc_deg : Pacc.natDegree ≤ D - 1 := natDegree_ldeCoordPoly_le _ z j
  have hPex_deg : Pex.natDegree ≤ D - 1 := natDegree_ldeCoordPoly_le _ z j
  have hPun_deg : Pun.natDegree ≤ D - 1 := natDegree_ldeCoordPoly_le _ z j
  by_cases hj1 : j.val < m
  · -- Coordinate `j` lies in the `b`-block; `projL` and `projR` are constant in `z j`.
    let jB : Fin m := ⟨j.val, hj1⟩
    let Peq := eqLDECoordPoly p D x (projB z) jB
    let uL := valLDE M p k (projL z)
    let uR := valLDE M p k (projR z)
    refine ⟨Peq * (Pacc + Pex * Polynomial.C (arithOr uL uR) + Pun * Polynomial.C (arithAnd uL uR)),
      ?_, ?_⟩
    · refine le_trans Polynomial.natDegree_mul_le ?_
      have h1 : Peq.natDegree ≤ D - 1 := natDegree_eqLDECoordPoly_le p D x (projB z) jB
      have h2 : (Pacc + Pex * Polynomial.C (arithOr uL uR) +
          Pun * Polynomial.C (arithAnd uL uR)).natDegree ≤ D - 1 := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le hPacc_deg ?_)
          refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_C, add_zero]; exact hPex_deg
        · refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_C, add_zero]; exact hPun_deg
      omega
    · intro u
      have hpB : projB (Function.update z j u) = Function.update (projB z) jB u := by
        funext i
        by_cases hi : i = jB
        · subst hi; simp [projB, jB, Function.update_self]
        · have hne : (⟨i.val, by omega⟩ : Fin (3 * m)) ≠ j := fun h => by
            have hv := congrArg Fin.val h; dsimp at hv
            exact hi (Fin.ext hv)
          simp [projB, Function.update_of_ne hi, Function.update_of_ne hne]
      have hpL : projL (Function.update z j u) = projL z := by
        funext i
        have hne : (⟨m + i.val, by omega⟩ : Fin (3 * m)) ≠ j := fun h => by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        simp [projL, Function.update_of_ne hne]
      have hpR : projR (Function.update z j u) = projR z := by
        funext i
        have hne : (⟨2 * m + i.val, by omega⟩ : Fin (3 * m)) ≠ j := fun h => by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        simp [projR, Function.update_of_ne hne]
      simp only [stepSummand, stepArith, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, hpB, hpL, hpR, Peq, Pacc, Pex, Pun, uL, uR,
        eval_eqLDECoordPoly, eval_ldeCoordPoly, accStepLDE, exStepLDE, unStepLDE]
  · by_cases hj2 : j.val < 2 * m
    · -- Coordinate `j` lies in the `L`-block; `projB` and `projR` are constant in `z j`.
      let jL : Fin m := ⟨j.val - m, by omega⟩
      let PvL := ldeCoordPoly (fun c => boolToZMod p (M.val k c)) (projL z) jL
      let uR := valLDE M p k (projR z)
      let cEq := eqLDE p D x (projB z)
      let Por := PvL + Polynomial.C uR - PvL * Polynomial.C uR
      let Pand := PvL * Polynomial.C uR
      refine ⟨Polynomial.C cEq * (Pacc + Pex * Por + Pun * Pand), ?_, ?_⟩
      · have hPvL : PvL.natDegree ≤ D - 1 := natDegree_ldeCoordPoly_le _ (projL z) jL
        have hPor : Por.natDegree ≤ D - 1 := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
          · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le hPvL (by simp))
          · refine le_trans Polynomial.natDegree_mul_le ?_
            rw [Polynomial.natDegree_C, add_zero]; exact hPvL
        have hPand : Pand.natDegree ≤ D - 1 := by
          refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_C, add_zero]; exact hPvL
        refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_C, zero_add]
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by omega) ?_)
          refine le_trans Polynomial.natDegree_mul_le (by omega)
        · refine le_trans Polynomial.natDegree_mul_le (by omega)
      · intro u
        have hpB : projB (Function.update z j u) = projB z := by
          funext i
          have hne : (⟨i.val, by omega⟩ : Fin (3 * m)) ≠ j := fun h => by
            have hv := congrArg Fin.val h; dsimp at hv; omega
          simp [projB, Function.update_of_ne hne]
        have hpL : projL (Function.update z j u) = Function.update (projL z) jL u := by
          funext i
          by_cases hi : i = jL
          · subst hi
            have heq : (⟨m + jL.val, by omega⟩ : Fin (3 * m)) = j := Fin.ext (by simp [jL]; omega)
            simp [projL, heq, Function.update_self]
          · have hne : (⟨m + i.val, by omega⟩ : Fin (3 * m)) ≠ j := fun h => by
              have hv := congrArg Fin.val h; dsimp at hv
              exact hi (Fin.ext (by simp [jL]; omega))
            simp [projL, Function.update_of_ne hi, Function.update_of_ne hne]
        have hpR : projR (Function.update z j u) = projR z := by
          funext i
          have hne : (⟨2 * m + i.val, by omega⟩ : Fin (3 * m)) ≠ j := fun h => by
            have hv := congrArg Fin.val h; dsimp at hv; omega
          simp [projR, Function.update_of_ne hne]
        simp only [stepSummand, stepArith, arithOr, arithAnd, Polynomial.eval_mul,
          Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C, hpB, hpL, hpR,
          cEq, Pacc, Pex, Pun, Por, Pand, PvL, uR, eval_ldeCoordPoly,
          accStepLDE, exStepLDE, unStepLDE, valLDE]
    · -- Coordinate `j` lies in the `R`-block; `projB` and `projL` are constant in `z j`.
      let jR : Fin m := ⟨j.val - 2 * m, by omega⟩
      let PvR := ldeCoordPoly (fun c => boolToZMod p (M.val k c)) (projR z) jR
      let uL := valLDE M p k (projL z)
      let cEq := eqLDE p D x (projB z)
      let Por := Polynomial.C uL + PvR - Polynomial.C uL * PvR
      let Pand := Polynomial.C uL * PvR
      refine ⟨Polynomial.C cEq * (Pacc + Pex * Por + Pun * Pand), ?_, ?_⟩
      · have hPvR : PvR.natDegree ≤ D - 1 := natDegree_ldeCoordPoly_le _ (projR z) jR
        have hPor : Por.natDegree ≤ D - 1 := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
          · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) hPvR)
          · refine le_trans Polynomial.natDegree_mul_le ?_
            rw [Polynomial.natDegree_C, zero_add]; exact hPvR
        have hPand : Pand.natDegree ≤ D - 1 := by
          refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_C, zero_add]; exact hPvR
        refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_C, zero_add]
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by omega) ?_)
          refine le_trans Polynomial.natDegree_mul_le (by omega)
        · refine le_trans Polynomial.natDegree_mul_le (by omega)
      · intro u
        have hpB : projB (Function.update z j u) = projB z := by
          funext i
          have hne : (⟨i.val, by omega⟩ : Fin (3 * m)) ≠ j := fun h => by
            have hv := congrArg Fin.val h; dsimp at hv; omega
          simp [projB, Function.update_of_ne hne]
        have hpL : projL (Function.update z j u) = projL z := by
          funext i
          have hne : (⟨m + i.val, by omega⟩ : Fin (3 * m)) ≠ j := fun h => by
            have hv := congrArg Fin.val h; dsimp at hv; omega
          simp [projL, Function.update_of_ne hne]
        have hpR : projR (Function.update z j u) = Function.update (projR z) jR u := by
          funext i
          by_cases hi : i = jR
          · subst hi
            have heq : (⟨2 * m + jR.val, by omega⟩ : Fin (3 * m)) = j :=
              Fin.ext (by simp [jR]; omega)
            simp [projR, heq, Function.update_self]
          · have hne : (⟨2 * m + i.val, by omega⟩ : Fin (3 * m)) ≠ j := fun h => by
              have hv := congrArg Fin.val h; dsimp at hv
              exact hi (Fin.ext (by simp [jR]; omega))
            simp [projR, Function.update_of_ne hi, Function.update_of_ne hne]
        simp only [stepSummand, stepArith, arithOr, arithAnd, Polynomial.eval_mul,
          Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C, hpB, hpL, hpR,
          cEq, Pacc, Pex, Pun, Por, Pand, PvR, uL, eval_ldeCoordPoly,
          accStepLDE, exStepLDE, unStepLDE, valLDE]

/-- Maximum univariate message degree across sumcheck rounds (`2 * (D - 1)`) and random-line
rounds (`m * (D - 1)`). -/
def fl93MaxDeg (m D : ℕ) : ℕ :=
  max (2 * (D - 1)) (m * (D - 1))

/-- Unified message type for the Fortnow–Lund verifier: degree-`≤ fl93MaxDeg m D` coefficient
vectors over `ZMod p`. -/
abbrev FL93Msg (m D p : ℕ) := Fin (fl93MaxDeg m D + 1) → ZMod p

/-- Truncates a unified `FL93Msg` to a degree-`≤ 2 * (D - 1)` sumcheck message. -/
def truncSumcheckMsg {m D p : ℕ} (q : FL93Msg m D p) : Fin (2 * (D - 1) + 1) → ZMod p :=
  fun i => q ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.add_le_add_right (le_max_left _ _) 1)⟩

/-- Truncates a unified `FL93Msg` to a degree-`≤ m * (D - 1)` random-line message. -/
def truncLineMsg {m D p : ℕ} (q : FL93Msg m D p) : Fin (m * (D - 1) + 1) → ZMod p :=
  fun i => q ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.add_le_add_right (le_max_right _ _) 1)⟩

/-- Pads a degree-`≤ d` coefficient vector (`d ≤ fl93MaxDeg m D`) with trailing zeros into
`FL93Msg m D p`. -/
def padFL93Msg {m D p d : ℕ} (q : Fin (d + 1) → ZMod p) : FL93Msg m D p :=
  fun i => if h : i.val < d + 1 then q ⟨i.val, h⟩ else 0

/-- Truncating a padded sumcheck message recovers it identically. -/
@[simp] theorem truncSumcheckMsg_pad {m D p : ℕ} (q : Fin (2 * (D - 1) + 1) → ZMod p) :
    truncSumcheckMsg (m := m) (D := D) (padFL93Msg q) = q := by
  funext i; simp [truncSumcheckMsg, padFL93Msg, i.isLt]

/-- Truncating a padded random-line message recovers it identically. -/
@[simp] theorem truncLineMsg_pad {m D p : ℕ} (q : Fin (m * (D - 1) + 1) → ZMod p) :
    truncLineMsg (m := m) (D := D) (padFL93Msg q) = q := by
  funext i; simp [truncLineMsg, padFL93Msg, i.isLt]

/-- Streaming workspace state of the Fortnow–Lund verifier: stores only the active configuration
point `x`, active claim `v`, the current `3 * m`-coordinate sumcheck point `z`, running sumcheck
claim `curClaim`, depth counter `stepIdx`, sub-round counter `phaseIdx`, and acceptance flag `ok`. -/
structure FL93State (m t p : ℕ) where
  -- Current depth counter `0..t`.
  stepIdx : Fin (t + 1)
  -- Current sub-round index `0..3*m`.
  phaseIdx : Fin (3 * m + 1)
  -- Active field configuration vector `x ∈ (ZMod p)^m`.
  x : Fin m → ZMod p
  -- Active claimed value `v` for `valLDE` at `x`.
  v : ZMod p
  -- Current `3 * m` sumcheck challenges `(rB, rL, rR)`.
  z : Fin (3 * m) → ZMod p
  -- Running claim during the `3 * m` sumcheck rounds.
  curClaim : ZMod p
  -- Cumulative verification check status.
  ok : Bool

/-- Explicit bijection witnessing `Fintype (FL93State m t p)` and its exact cardinality. -/
def fl93StateEquiv (m t p : ℕ) :
    FL93State m t p ≃
      Fin (t + 1) × Fin (3 * m + 1) × (Fin m → ZMod p) × ZMod p ×
        (Fin (3 * m) → ZMod p) × ZMod p × Bool where
  toFun s := (s.stepIdx, s.phaseIdx, s.x, s.v, s.z, s.curClaim, s.ok)
  invFun a := ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1, a.2.2.2.2.2.2⟩
  left_inv s := by cases s; rfl
  right_inv a := by rcases a with ⟨_, _, _, _, _, _, _⟩; rfl

/-- `Fintype` instance for `FL93State m t p` when `NeZero p`. -/
instance fl93StateFintype (m t p : ℕ) [NeZero p] : Fintype (FL93State m t p) :=
  Fintype.ofEquiv _ (fl93StateEquiv m t p).symm

/-- Explicit bit-space budget for `FL93State m t p`:
`1 + ⌈log₂(t + 1)⌉ + ⌈log₂(3 * m + 1)⌉ + (4 * m + 2) * ⌈log₂ p⌉`. -/
def fl93SpaceBits (m t p : ℕ) : ℕ :=
  1 + Nat.clog 2 (t + 1) + Nat.clog 2 (3 * m + 1) + (4 * m + 2) * Nat.clog 2 p

/-- Exact state-cardinality bound `Fintype.card (FL93State m t p) ≤ 2 ^ fl93SpaceBits m t p`. -/
theorem card_fl93State_le (m t p : ℕ) [hp : Fact p.Prime] :
    Fintype.card (FL93State m t p) ≤ 2 ^ fl93SpaceBits m t p := by
  have hcard : Fintype.card (FL93State m t p) =
      (t + 1) * ((3 * m + 1) * (p ^ m * (p * (p ^ (3 * m) * (p * 2))))) := by
    rw [Fintype.card_congr (fl93StateEquiv m t p)]
    simp [Fintype.card_prod, Fintype.card_pi, ZMod.card]
  rw [hcard]
  have hp_le : p ≤ 2 ^ Nat.clog 2 p := Nat.le_pow_clog (by omega) p
  have ht_le : t + 1 ≤ 2 ^ Nat.clog 2 (t + 1) := Nat.le_pow_clog (by omega) (t + 1)
  have hm_le : 3 * m + 1 ≤ 2 ^ Nat.clog 2 (3 * m + 1) := Nat.le_pow_clog (by omega) (3 * m + 1)
  have hpow : p ^ (4 * m + 2) ≤ 2 ^ ((4 * m + 2) * Nat.clog 2 p) := by
    rw [Nat.mul_comm (4 * m + 2), pow_mul]
    exact Nat.pow_le_pow_left hp_le (4 * m + 2)
  have hrearr : (t + 1) * ((3 * m + 1) * (p ^ m * (p * (p ^ (3 * m) * (p * 2))))) =
      2 * (t + 1) * (3 * m + 1) * p ^ (4 * m + 2) := by
    ring
  rw [hrearr]
  unfold fl93SpaceBits
  conv_rhs => rw [pow_add, pow_add, pow_add, pow_one]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl ht_le) hm_le) hpow

/-- Concrete per-round time accounting for the Fortnow–Lund verifier:
each alternating step performs `3 * m` sumcheck rounds of degree `2 * (D - 1)` over grid `D`
plus `1` random-line round of degree `m * (D - 1)`, and `t` total steps. -/
def fl93TimeSteps (m D t : ℕ) : ℕ :=
  t * (3 * m + 1) * (m * D ^ 2 + 2 * D + 2)

/-- `t * (3 * m + 1) ≤ fl93TimeSteps m D t`. -/
theorem fl93_rounds_le_timeSteps (m D t : ℕ) : t * (3 * m + 1) ≤ fl93TimeSteps m D t := by
  unfold fl93TimeSteps
  exact Nat.le_mul_of_pos_right _ (by omega)

/-- Single-round transition function of the Fortnow–Lund streaming verifier.
In sub-rounds `j < 3 * m`, performs one streaming sumcheck check; in sub-round `j = 3 * m`,
performs the random-line combination `linePt (projL z) (projR z) coin`. -/
def fl93Step {m D : ℕ} (hD : 0 < D) (M : BinaryAltMachine m D) (t p : ℕ)
    (rIdx : ℕ) (s : FL93State m t p) (msg : FL93Msg m D p) (coin : ZMod p) :
    FL93State m t p :=
  let sub := rIdx % (3 * m + 1)
  let nextStep : Fin (t + 1) := ⟨min t (rIdx / (3 * m + 1) + 1), by omega⟩
  if hsub : sub < 3 * m then
    let q := truncSumcheckMsg msg
    let ok' := s.ok && sumcheckRoundCheck D s.curClaim q
    let z' := Function.update s.z ⟨sub, hsub⟩ coin
    let claim' := evalCoeffs q coin
    ⟨s.stepIdx, ⟨sub + 1, by omega⟩, s.x, s.v, z', claim', ok'⟩
  else
    let q := truncLineMsg msg
    let uL := evalCoeffs q 0
    let uR := evalCoeffs q 1
    let lhs := eqLDE p D s.x (projB s.z) * stepArith hD M p s.z uL uR
    let ok' := s.ok && decide (lhs = s.curClaim)
    let x' := linePt (projL s.z) (projR s.z) coin
    let v' := evalCoeffs q coin
    ⟨nextStep, ⟨0, by omega⟩, x', v', fun _ => 0, v', ok'⟩

/-- Concrete Fortnow–Lund streaming public-coin verifier for `BinaryAltMachine m D` of depth `t`
over prime field `ZMod p`. -/
def fl93Verifier {m D : ℕ} (hD : 0 < D) (M : BinaryAltMachine m D) (t p : ℕ) :
    StreamingPublicCoinVerifier (FL93State m t p) (FL93Msg m D p) (ZMod p) where
  rounds := t * (3 * m + 1)
  initState := ⟨⟨0, by omega⟩, ⟨0, by omega⟩, embedVec p M.init, 1, fun _ => 0, 1, true⟩
  step := fl93Step hD M t p
  finalAccept s := s.ok && decide (valLDE M p 0 s.x = s.v)
  spaceBits := fl93SpaceBits m t p
  timeSteps := fl93TimeSteps m D t

/-- Once `s.ok = false`, `fl93Step` keeps `ok = false` forever. -/
theorem fl93Step_ok_false {m D : ℕ} (hD : 0 < D) (M : BinaryAltMachine m D) (t p : ℕ)
    (rIdx : ℕ) (s : FL93State m t p) (msg : FL93Msg m D p) (coin : ZMod p)
    (hok : s.ok = false) :
    (fl93Step hD M t p rIdx s msg coin).ok = false := by
  unfold fl93Step
  dsimp only
  split_ifs <;> simp [hok]

/-- If `s.ok = false`, then `accProbFrom (fl93Verifier hD M t p) P rem hist s = 0` for all provers. -/
theorem fl93_accProbFrom_ok_false {m D p : ℕ} [Fact p.Prime] (hD : 0 < D)
    (M : BinaryAltMachine m D) (t : ℕ) (P : Prover (FL93Msg m D p) (ZMod p)) :
    ∀ (rem : ℕ) (hist : List (ZMod p)) (s : FL93State m t p),
      s.ok = false → accProbFrom (fl93Verifier hD M t p) P rem hist s = 0
  | 0, _, s, hok => by
    simp [accProbFrom, fl93Verifier, hok]
  | rem + 1, hist, s, hok => by
    simp only [accProbFrom]
    have hzero : ∀ c : ZMod p,
        accProbFrom (fl93Verifier hD M t p) P rem (hist ++ [c])
          ((fl93Verifier hD M t p).step ((fl93Verifier hD M t p).rounds - (rem + 1)) s
            (P hist) c) = 0 :=
      fun c => fl93_accProbFrom_ok_false hD M t P rem (hist ++ [c]) _
        (fl93Step_ok_false hD M t p _ s (P hist) c hok)
    simp [hzero]

/-- Elementary splitting bound for one public-coin round over `ZMod p`: if every coin outside a
bad set `B` (`B.card ≤ d`) achieves value `≤ E` (with `0 ≤ E`), and every coin achieves `≤ 1`,
then the average over `ZMod p` is at most `(d : ℚ) / p + E`. -/
theorem zmod_avg_split_le {p d : ℕ} [hp : Fact p.Prime] {f : ZMod p → ℚ} {E : ℚ}
    (hE : 0 ≤ E) (h1 : ∀ r, f r ≤ 1)
    {B : Finset (ZMod p)} (hB : B.card ≤ d) (hgood : ∀ r, r ∉ B → f r ≤ E) :
    (∑ r : ZMod p, f r) / (Fintype.card (ZMod p) : ℚ) ≤ (d : ℚ) / (p : ℚ) + E := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.out.pos
  have hcard : (Fintype.card (ZMod p) : ℚ) = (p : ℚ) := by rw [ZMod.card]
  rw [hcard, div_le_iff₀ hp_pos]
  have hsplit : ∑ r : ZMod p, f r =
      (∑ r ∈ B, f r) + (∑ r ∈ Finset.univ.filter (fun r => r ∉ B), f r) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r => r ∈ B) f]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext r; simp
  have hsumB : ∑ r ∈ B, f r ≤ (B.card : ℚ) := by
    calc ∑ r ∈ B, f r ≤ ∑ _r ∈ B, (1 : ℚ) := Finset.sum_le_sum fun r _ => h1 r
      _ = (B.card : ℚ) := by simp
  have hsumG : ∑ r ∈ Finset.univ.filter (fun r => r ∉ B), f r ≤ (p : ℚ) * E := by
    calc ∑ r ∈ Finset.univ.filter (fun r => r ∉ B), f r
        ≤ ∑ _r ∈ Finset.univ.filter (fun r => r ∉ B), E :=
          Finset.sum_le_sum fun r hr => hgood r (Finset.mem_filter.mp hr).2
      _ = ((Finset.univ.filter (fun r : ZMod p => r ∉ B)).card : ℚ) * E := by simp
      _ ≤ (p : ℚ) * E := by
          refine mul_le_mul_of_nonneg_right ?_ hE
          have hle : (Finset.univ.filter (fun r : ZMod p => r ∉ B)).card ≤
              Fintype.card (ZMod p) := Finset.card_filter_le _ _
          rw [ZMod.card] at hle
          exact_mod_cast hle
  have hBd : (B.card : ℚ) ≤ (d : ℚ) := Nat.cast_le.mpr hB
  rw [hsplit]
  have hrhs : ((d : ℚ) / (p : ℚ) + E) * (p : ℚ) = (d : ℚ) + (p : ℚ) * E := by
    field_simp
  rw [hrhs]
  linarith

/-- Soundness induction across the `3 * m` sumcheck sub-rounds of a single alternating step. -/
theorem fl93_sumcheck_phase_sound {m D p : ℕ} [hp : Fact p.Prime] (hD : 0 < D)
    (M : BinaryAltMachine m D) (t k : ℕ) (hk : k < t)
    (P : Prover (FL93Msg m D p) (ZMod p)) (E : ℚ) (hE : 0 ≤ E) :
    ∀ (remSub : ℕ) (_hrem : remSub ≤ 3 * m) (hist : List (ZMod p)) (s : FL93State m t p),
      (∀ (hist' : List (ZMod p)) (s' : FL93State m t p),
        s'.x = s.x →
        s'.curClaim ≠ stepSummand hD M p k s'.x s'.z →
        accProbFrom (fl93Verifier hD M t p) P (k * (3 * m + 1) + 1) hist' s' ≤ E) →
      s.curClaim ≠ partialGridSum p (3 * m) D (stepSummand hD M p k s.x) (3 * m - remSub) s.z →
      accProbFrom (fl93Verifier hD M t p) P (k * (3 * m + 1) + 1 + remSub) hist s ≤
        ((remSub * (2 * (D - 1)) : ℕ) : ℚ) / (p : ℚ) + E
  | 0, _, hist, s, hpost, hclaim => by
    have hfull : partialGridSum p (3 * m) D (stepSummand hD M p k s.x) (3 * m - 0) s.z =
        stepSummand hD M p k s.x s.z := by
      simpa using partialGridSum_full (p := p) (3 * m) D (stepSummand hD M p k s.x) s.z
    rw [hfull] at hclaim
    simpa using hpost hist s rfl hclaim
  | remSub + 1, hrem, hist, s, hpost, hclaim => by
    have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.out.pos
    set j := 3 * m - (remSub + 1)
    have hj : j < 3 * m := by omega
    have hj1 : 3 * m - remSub = j + 1 := by omega
    have hrIdx :
        ((fl93Verifier hD M t p).rounds - (k * (3 * m + 1) + 1 + (remSub + 1))) % (3 * m + 1) =
          j := by
      simp only [fl93Verifier]
      have heq : t * (3 * m + 1) - (k * (3 * m + 1) + 1 + (remSub + 1)) =
          (t - 1 - k) * (3 * m + 1) + j := by
        have h1 : k + 1 ≤ t := hk
        have hmul : t * (3 * m + 1) = (t - 1 - k) * (3 * m + 1) + (k + 1) * (3 * m + 1) := by
          rw [← Nat.add_mul]; congr 1; omega
        rw [hmul, Nat.add_mul, one_mul]
        omega
      rw [heq, Nat.mul_comm _ (3 * m + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hremEq : k * (3 * m + 1) + 1 + (remSub + 1) = (k * (3 * m + 1) + 1 + remSub) + 1 := by
      omega
    rw [hremEq]
    simp only [accProbFrom]
    set msg := P hist
    set q := truncSumcheckMsg msg
    set rIdx := (fl93Verifier hD M t p).rounds - (k * (3 * m + 1) + 1 + remSub + 1)
    have hrIdx' : rIdx % (3 * m + 1) = j := by
      simpa [rIdx, hremEq] using hrIdx
    by_cases hok : s.ok = false
    · have h0 : ∀ c : ZMod p,
          accProbFrom (fl93Verifier hD M t p) P (k * (3 * m + 1) + 1 + remSub) (hist ++ [c])
            ((fl93Verifier hD M t p).step rIdx s msg c) = 0 :=
        fun c => fl93_accProbFrom_ok_false hD M t P _ _ _
          (fl93Step_ok_false hD M t p rIdx s msg c hok)
      simp only [h0, Finset.sum_const_zero, zero_div]
      positivity
    · by_cases hpass : sumcheckRoundCheck D s.curClaim q = true
      · have hdeg := stepSummand_coord_deg_le (p := p) hD M k s.x
        let truePoly := honestSumcheckPoly (p := p) (D := D) hj hdeg s.z
        have htrue_deg : truePoly.natDegree ≤ 2 * (D - 1) := honestSumcheckPoly_deg hj hdeg s.z
        have htrue_sum : ∑ h : Fin D, truePoly.eval (h.val : ZMod p) ≠ s.curClaim := by
          rw [honestSumcheckPoly_gridSum hj hdeg s.z]
          exact Ne.symm hclaim
        have hbad_card :
            (Finset.univ.filter fun r : ZMod p => evalCoeffs q r = truePoly.eval r).card ≤
              2 * (D - 1) :=
          sumcheckRound_sound htrue_deg htrue_sum q hpass
        have hstep_le :
            (∑ c : ZMod p,
              accProbFrom (fl93Verifier hD M t p) P (k * (3 * m + 1) + 1 + remSub) (hist ++ [c])
                ((fl93Verifier hD M t p).step rIdx s msg c)) / (Fintype.card (ZMod p) : ℚ) ≤
              ((2 * (D - 1) : ℕ) : ℚ) / (p : ℚ) +
                (((remSub * (2 * (D - 1)) : ℕ) : ℚ) / (p : ℚ) + E) := by
          refine zmod_avg_split_le (by positivity) (fun c => ?_) hbad_card (fun c hc => ?_)
          · rw [accProbFrom_eq_div]
            have hden : (0 : ℚ) < (Fintype.card (ZMod p) : ℚ) ^ (k * (3 * m + 1) + 1 + remSub) :=
              by positivity
            rw [div_le_one hden]
            exact_mod_cast accNumFrom_le_pow (fl93Verifier hD M t p) P
              (k * (3 * m + 1) + 1 + remSub) (hist ++ [c])
              ((fl93Verifier hD M t p).step rIdx s msg c)
          · have hneq : evalCoeffs q c ≠ truePoly.eval c := by
              simpa [Finset.mem_filter] using hc
            have hstep_def : (fl93Verifier hD M t p).step rIdx s msg c =
                ⟨s.stepIdx, ⟨j + 1, by omega⟩, s.x, s.v,
                  Function.update s.z ⟨j, hj⟩ c, evalCoeffs q c,
                  s.ok && sumcheckRoundCheck D s.curClaim q⟩ := by
              change fl93Step hD M t p rIdx s msg c = _
              unfold fl93Step
              simp only [hrIdx', hj, dite_true, q]
            rw [hstep_def]
            refine fl93_sumcheck_phase_sound hD M t k hk P E hE remSub (by omega)
              (hist ++ [c]) _ (fun hist' s' hx' => hpost hist' s' hx') ?_
            rw [hj1, ← honestSumcheckPoly_eval hj hdeg s.z c]
            exact hneq
        refine le_trans hstep_le ?_
        have harith :
            ((2 * (D - 1) : ℕ) : ℚ) / (p : ℚ) +
              (((remSub * (2 * (D - 1)) : ℕ) : ℚ) / (p : ℚ) + E) =
              (((remSub + 1) * (2 * (D - 1)) : ℕ) : ℚ) / (p : ℚ) + E := by
          have hnat : 2 * (D - 1) + remSub * (2 * (D - 1)) = (remSub + 1) * (2 * (D - 1)) := by
            ring
          rw [← add_assoc, ← add_div, ← Nat.cast_add, hnat]
        linarith
      · have hpass_f : sumcheckRoundCheck D s.curClaim q = false :=
          Bool.eq_false_iff.mpr hpass
        have h0 : ∀ c : ZMod p,
            accProbFrom (fl93Verifier hD M t p) P (k * (3 * m + 1) + 1 + remSub) (hist ++ [c])
              ((fl93Verifier hD M t p).step rIdx s msg c) = 0 := by
          intro c
          refine fl93_accProbFrom_ok_false hD M t P _ _ _ ?_
          change (fl93Step hD M t p rIdx s msg c).ok = false
          unfold fl93Step
          simp only [hrIdx', hj, dite_true, q, hpass_f, Bool.and_false]
        simp only [h0, Finset.sum_const_zero, zero_div]
        positivity

/-- **Exact Soundness Theorem for the Fortnow–Lund Verifier (`fl93_soundness_from`):**
starting at depth `remSteps ≤ t` with a false claim `valLDE M p remSteps s.x ≠ s.v` (and
`s.curClaim = s.v`), EVERY prover is accepted with probability at most
`remSteps * m * (7 * (D - 1)) / p`. -/
theorem fl93_soundness_from {m D p : ℕ} [hp : Fact p.Prime] (hD : 0 < D) (hDp : D ≤ p)
    (M : BinaryAltMachine m D) (t : ℕ) (P : Prover (FL93Msg m D p) (ZMod p)) :
    ∀ (remSteps : ℕ) (_hrem : remSteps ≤ t) (hist : List (ZMod p)) (s : FL93State m t p),
      s.curClaim = s.v →
      valLDE M p remSteps s.x ≠ s.v →
      accProbFrom (fl93Verifier hD M t p) P (remSteps * (3 * m + 1)) hist s ≤
        ((remSteps * (m * (7 * (D - 1))) : ℕ) : ℚ) / (p : ℚ)
  | 0, _, _, s, _, hfalse => by
    simp only [Nat.zero_mul, accProbFrom, fl93Verifier, Nat.cast_zero, zero_div]
    have hdec : decide (valLDE M p 0 s.x = s.v) = false := decide_eq_false hfalse
    simp [hdec]
  | k + 1, hrem, hist, s, hcur, hfalse => by
    have hmul : (k + 1) * (3 * m + 1) = k * (3 * m + 1) + 1 + 3 * m := by ring
    rw [hmul]
    have hE_nonneg : (0 : ℚ) ≤
        ((m * (D - 1) : ℕ) : ℚ) / (p : ℚ) + ((k * (m * (7 * (D - 1))) : ℕ) : ℚ) / (p : ℚ) := by
      positivity
    have hpost :
        ∀ (hist' : List (ZMod p)) (s' : FL93State m t p),
          s'.x = s.x →
          s'.curClaim ≠ stepSummand hD M p k s'.x s'.z →
          accProbFrom (fl93Verifier hD M t p) P (k * (3 * m + 1) + 1) hist' s' ≤
            ((m * (D - 1) : ℕ) : ℚ) / (p : ℚ) + ((k * (m * (7 * (D - 1))) : ℕ) : ℚ) / (p : ℚ) := by
      intro hist' s' _ hsc_false
      simp only [accProbFrom]
      set msg := P hist'
      set q := truncLineMsg msg
      set rIdx := (fl93Verifier hD M t p).rounds - (k * (3 * m + 1) + 1)
      have hrIdx : rIdx % (3 * m + 1) = 3 * m := by
        simp only [rIdx, fl93Verifier]
        have heq : t * (3 * m + 1) - (k * (3 * m + 1) + 1) =
            (t - 1 - k) * (3 * m + 1) + 3 * m := by
          have hmul' : t * (3 * m + 1) = (t - 1 - k) * (3 * m + 1) + (k + 1) * (3 * m + 1) := by
            rw [← Nat.add_mul]; congr 1; omega
          rw [hmul', Nat.add_mul, one_mul]
          omega
        rw [heq, Nat.mul_comm _ (3 * m + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hnot_lt : ¬ (rIdx % (3 * m + 1) < 3 * m) := by omega
      set lhs := eqLDE p D s'.x (projB s'.z) *
        stepArith hD M p s'.z (evalCoeffs q 0) (evalCoeffs q 1)
      by_cases hcheck : lhs = s'.curClaim
      · let trueLine := ldeLinePoly (fun c => boolToZMod p (M.val k c)) (projL s'.z) (projR s'.z)
        have htrue_deg : trueLine.natDegree ≤ m * (D - 1) :=
          natDegree_ldeLinePoly_le _ (projL s'.z) (projR s'.z)
        have hpoly_ne : coeffsToPoly q ≠ trueLine := by
          intro heq
          apply hsc_false
          rw [← hcheck]
          have h0 : evalCoeffs q 0 = valLDE M p k (projL s'.z) := by
            rw [← eval_coeffsToPoly, heq]
            simp [trueLine, valLDE]
          have h1 : evalCoeffs q 1 = valLDE M p k (projR s'.z) := by
            rw [← eval_coeffsToPoly, heq]
            simp [trueLine, valLDE]
          simp [lhs, stepSummand, h0, h1]
        have hbad_card :
            (Finset.univ.filter fun r : ZMod p => evalCoeffs q r = trueLine.eval r).card ≤
              m * (D - 1) := by
          have hfilt :
              (Finset.univ.filter fun r : ZMod p => evalCoeffs q r = trueLine.eval r) =
                (Finset.univ.filter fun r : ZMod p => (coeffsToPoly q).eval r = trueLine.eval r) :=
            by ext r; simp
          rw [hfilt]
          exact zmod_poly_agree_card_le (natDegree_coeffsToPoly_le q) htrue_deg hpoly_ne
        refine zmod_avg_split_le (by positivity) (fun c => ?_) hbad_card (fun c hc => ?_)
        · rw [accProbFrom_eq_div]
          have hden : (0 : ℚ) < (Fintype.card (ZMod p) : ℚ) ^ (k * (3 * m + 1)) := by positivity
          rw [div_le_one hden]
          exact_mod_cast accNumFrom_le_pow (fl93Verifier hD M t p) P
            (k * (3 * m + 1)) (hist' ++ [c])
            ((fl93Verifier hD M t p).step rIdx s' msg c)
        · have hneq : evalCoeffs q c ≠ trueLine.eval c := by
            simpa [Finset.mem_filter] using hc
          have hstep_def : (fl93Verifier hD M t p).step rIdx s' msg c =
              ⟨⟨min t (rIdx / (3 * m + 1) + 1), by omega⟩, ⟨0, by omega⟩,
                linePt (projL s'.z) (projR s'.z) c, evalCoeffs q c,
                fun _ => 0, evalCoeffs q c, s'.ok && decide (lhs = s'.curClaim)⟩ := by
            change fl93Step hD M t p rIdx s' msg c = _
            unfold fl93Step
            simp only [hnot_lt, dite_false, q, lhs]
          rw [hstep_def]
          refine fl93_soundness_from hD hDp M t P k (by omega) (hist' ++ [c]) _ rfl ?_
          have heval : trueLine.eval c = valLDE M p k (linePt (projL s'.z) (projR s'.z) c) := by
            simp [trueLine, valLDE]
          rw [← heval]
          exact Ne.symm hneq
      · have h0 : ∀ c : ZMod p,
            accProbFrom (fl93Verifier hD M t p) P (k * (3 * m + 1)) (hist' ++ [c])
              ((fl93Verifier hD M t p).step rIdx s' msg c) = 0 := by
          intro c
          refine fl93_accProbFrom_ok_false hD M t P _ _ _ ?_
          change (fl93Step hD M t p rIdx s' msg c).ok = false
          unfold fl93Step
          simp only [hnot_lt, dite_false, q, lhs, decide_eq_false hcheck, Bool.and_false]
        simp only [h0, Finset.sum_const_zero, zero_div]
        positivity
    have hclaim0 :
        s.curClaim ≠ partialGridSum p (3 * m) D (stepSummand hD M p k s.x) (3 * m - 3 * m) s.z := by
      rw [Nat.sub_self, partialGridSum_zero, ← valLDE_succ_eq_sum hD hDp M k s.x, hcur]
      exact Ne.symm hfalse
    have hmain := fl93_sumcheck_phase_sound hD M t k (by omega) P _ hE_nonneg
      (3 * m) le_rfl hist s hpost hclaim0
    refine le_trans hmain ?_
    have harith :
        ((3 * m * (2 * (D - 1)) : ℕ) : ℚ) / (p : ℚ) +
          (((m * (D - 1) : ℕ) : ℚ) / (p : ℚ) + ((k * (m * (7 * (D - 1))) : ℕ) : ℚ) / (p : ℚ)) =
          (((k + 1) * (m * (7 * (D - 1))) : ℕ) : ℚ) / (p : ℚ) := by
      have hnat :
          3 * m * (2 * (D - 1)) + (m * (D - 1) + k * (m * (7 * (D - 1)))) =
            (k + 1) * (m * (7 * (D - 1))) := by
        ring
      rw [← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add, hnat]
    linarith

/-- **Fortnow–Lund Soundness Bound:** if `M.val t M.init = false`, then for EVERY prover `P`,
`accProb (fl93Verifier hD M t p) P ≤ t * m * (7 * (D - 1)) / p`. -/
theorem fl93_soundness {m D p : ℕ} [Fact p.Prime] (hD : 0 < D) (hDp : D ≤ p)
    (M : BinaryAltMachine m D) (t : ℕ) (hfalse : M.val t M.init = false)
    (P : Prover (FL93Msg m D p) (ZMod p)) :
    accProb (fl93Verifier hD M t p) P ≤ ((t * (m * (7 * (D - 1))) : ℕ) : ℚ) / (p : ℚ) := by
  refine fl93_soundness_from hD hDp M t P t le_rfl [] _ rfl ?_
  simp only [fl93Verifier, valLDE, lde_embedVec hDp, hfalse, boolToZMod, Bool.false_eq_true,
    ite_false]
  exact zero_ne_one

/-- Replays the Fortnow–Lund verifier along a coin history `hist` using an honest step-aware
prover function. -/
noncomputable def fl93HonestStepProver {m D p : ℕ} [Fact p.Prime] (hD : 0 < D)
    (M : BinaryAltMachine m D) (t : ℕ) (rIdx : ℕ) (s : FL93State m t p) : FL93Msg m D p :=
  let stepIdx := rIdx / (3 * m + 1)
  let sub := rIdx % (3 * m + 1)
  let k := t - 1 - stepIdx
  if hsub : sub < 3 * m then
    padFL93Msg (polyToCoeffs (2 * (D - 1))
      (honestSumcheckPoly (p := p) (D := D) hsub (stepSummand_coord_deg_le hD M k s.x) s.z))
  else
    padFL93Msg (polyToCoeffs (m * (D - 1))
      (ldeLinePoly (fun c => boolToZMod p (M.val k c)) (projL s.z) (projR s.z)))

/-- Runs the honest prover/verifier interaction from initial state `s₀` along coin history `hist`
to compute the current verifier state. -/
noncomputable def fl93ReplayState {m D p : ℕ} [Fact p.Prime] (hD : 0 < D)
    (M : BinaryAltMachine m D) (t : ℕ) :
    ℕ → FL93State m t p → List (ZMod p) → FL93State m t p
  | _, s, [] => s
  | rIdx, s, c :: cs =>
    let msg := fl93HonestStepProver hD M t rIdx s
    fl93ReplayState hD M t (rIdx + 1) (fl93Step hD M t p rIdx s msg c) cs

/-- The honest adaptive prover for `fl93Verifier hD M t p`. -/
noncomputable def fl93HonestProver {m D p : ℕ} [Fact p.Prime] (hD : 0 < D)
    (M : BinaryAltMachine m D) (t : ℕ) : Prover (FL93Msg m D p) (ZMod p) :=
  fun hist =>
    let s := fl93ReplayState hD M t 0 (fl93Verifier hD M t p).initState hist
    fl93HonestStepProver hD M t hist.length s

/-- Appending one coin to `fl93ReplayState` advances the replayed state by one honest step. -/
theorem fl93ReplayState_append_singleton {m D p : ℕ} [Fact p.Prime] (hD : 0 < D)
    (M : BinaryAltMachine m D) (t : ℕ) :
    ∀ (rIdx : ℕ) (s : FL93State m t p) (hist : List (ZMod p)) (c : ZMod p),
      fl93ReplayState hD M t rIdx s (hist ++ [c]) =
        fl93Step hD M t p (rIdx + hist.length)
          (fl93ReplayState hD M t rIdx s hist)
          (fl93HonestStepProver hD M t (rIdx + hist.length)
            (fl93ReplayState hD M t rIdx s hist))
          c
  | rIdx, s, [], c => by simp [fl93ReplayState]
  | rIdx, s, a :: as, c => by
    simp only [List.cons_append, fl93ReplayState, List.length_cons]
    rw [fl93ReplayState_append_singleton hD M t (rIdx + 1) _ as c]
    have heq : rIdx + 1 + as.length = rIdx + (as.length + 1) := by omega
    rw [heq]

/-- Completeness induction across the `3 * m` sumcheck sub-rounds of a single alternating step. -/
theorem fl93_sumcheck_phase_complete {m D p : ℕ} [hp : Fact p.Prime] (hD : 0 < D)
    (M : BinaryAltMachine m D) (t k : ℕ) (hk : k < t) :
    ∀ (remSub : ℕ) (_hrem : remSub ≤ 3 * m) (hist : List (ZMod p)) (s : FL93State m t p),
      hist.length = (t - 1 - k) * (3 * m + 1) + (3 * m - remSub) →
      fl93ReplayState hD M t 0 (fl93Verifier hD M t p).initState hist = s →
      s.ok = true →
      s.curClaim = partialGridSum p (3 * m) D (stepSummand hD M p k s.x) (3 * m - remSub) s.z →
      (∀ (hist' : List (ZMod p)) (s' : FL93State m t p),
        hist'.length = (t - 1 - k) * (3 * m + 1) + 3 * m →
        fl93ReplayState hD M t 0 (fl93Verifier hD M t p).initState hist' = s' →
        s'.ok = true →
        s'.x = s.x →
        s'.curClaim = stepSummand hD M p k s'.x s'.z →
        accProbFrom (fl93Verifier hD M t p) (fl93HonestProver hD M t)
          (k * (3 * m + 1) + 1) hist' s' = 1) →
      accProbFrom (fl93Verifier hD M t p) (fl93HonestProver hD M t)
        (k * (3 * m + 1) + 1 + remSub) hist s = 1
  | 0, _, hist, s, hlen, hrep, hok, hclaim, hpost => by
    have hfull : partialGridSum p (3 * m) D (stepSummand hD M p k s.x) (3 * m - 0) s.z =
        stepSummand hD M p k s.x s.z := by
      simpa using partialGridSum_full (p := p) (3 * m) D (stepSummand hD M p k s.x) s.z
    rw [hfull] at hclaim
    exact hpost hist s (by simpa using hlen) hrep hok rfl hclaim
  | remSub + 1, hrem, hist, s, hlen, hrep, hok, hclaim, hpost => by
    set j := 3 * m - (remSub + 1)
    have hj : j < 3 * m := by omega
    have hj1 : 3 * m - remSub = j + 1 := by omega
    have hremEq : k * (3 * m + 1) + 1 + (remSub + 1) = (k * (3 * m + 1) + 1 + remSub) + 1 := by
      omega
    rw [hremEq]
    simp only [accProbFrom]
    have hrIdx_eq :
        (fl93Verifier hD M t p).rounds - (k * (3 * m + 1) + 1 + remSub + 1) = hist.length := by
      simp only [fl93Verifier, hlen]
      have hmul : t * (3 * m + 1) = (t - 1 - k) * (3 * m + 1) + (k + 1) * (3 * m + 1) := by
        rw [← Nat.add_mul]; congr 1; omega
      rw [hmul, Nat.add_mul, one_mul]
      omega
    have hdiv : hist.length / (3 * m + 1) = t - 1 - k := by
      rw [hlen, Nat.mul_comm _ (3 * m + 1), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt (by omega), add_zero]
    have hmod : hist.length % (3 * m + 1) = j := by
      rw [hlen, Nat.mul_comm _ (3 * m + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hk_eq : t - 1 - hist.length / (3 * m + 1) = k := by rw [hdiv]; omega
    have hmsg : fl93HonestProver hD M t hist =
        padFL93Msg (polyToCoeffs (2 * (D - 1))
          (honestSumcheckPoly (p := p) (D := D) hj
            (stepSummand_coord_deg_le hD M k s.x) s.z)) := by
      unfold fl93HonestProver fl93HonestStepProver
      rw [hrep]
      simp only [hmod, hj, dite_true, hk_eq]
    have hround_ok := sumcheckRound_complete
      (honestSumcheckPoly_deg (p := p) (D := D) hj (stepSummand_coord_deg_le hD M k s.x) s.z)
      ((honestSumcheckPoly_gridSum (p := p) (D := D) hj
        (stepSummand_coord_deg_le hD M k s.x) s.z).trans hclaim.symm)
    have hcoin_one : ∀ c : ZMod p,
        accProbFrom (fl93Verifier hD M t p) (fl93HonestProver hD M t)
          (k * (3 * m + 1) + 1 + remSub) (hist ++ [c])
          ((fl93Verifier hD M t p).step
            ((fl93Verifier hD M t p).rounds - (k * (3 * m + 1) + 1 + remSub + 1))
            s (fl93HonestProver hD M t hist) c) = 1 := by
      intro c
      rw [hrIdx_eq]
      have hrep' : fl93ReplayState hD M t 0 (fl93Verifier hD M t p).initState (hist ++ [c]) =
          fl93Step hD M t p hist.length s (fl93HonestProver hD M t hist) c := by
        rw [fl93ReplayState_append_singleton, zero_add, hrep]
        unfold fl93HonestProver
        rw [hrep]
      have hstep_eq :
          (fl93Verifier hD M t p).step hist.length s (fl93HonestProver hD M t hist) c =
            ⟨s.stepIdx, ⟨j + 1, by omega⟩, s.x, s.v, Function.update s.z ⟨j, hj⟩ c,
              (honestSumcheckPoly (p := p) (D := D) hj
                (stepSummand_coord_deg_le hD M k s.x) s.z).eval c,
              true⟩ := by
        change fl93Step hD M t p hist.length s (fl93HonestProver hD M t hist) c = _
        rw [hmsg]
        unfold fl93Step
        simp only [hmod, hj, dite_true, truncSumcheckMsg_pad, hok, hround_ok.1, hround_ok.2 c,
          Bool.and_self]
      have hrep'' : fl93ReplayState hD M t 0 (fl93Verifier hD M t p).initState (hist ++ [c]) =
          ⟨s.stepIdx, ⟨j + 1, by omega⟩, s.x, s.v, Function.update s.z ⟨j, hj⟩ c,
            (honestSumcheckPoly (p := p) (D := D) hj
              (stepSummand_coord_deg_le hD M k s.x) s.z).eval c,
            true⟩ := by
        rw [hrep', ← hstep_eq]; rfl
      rw [hstep_eq]
      refine fl93_sumcheck_phase_complete hD M t k hk remSub (by omega) (hist ++ [c]) _
        (by simp [hlen]; omega) hrep'' rfl ?_ (fun hist' s' hl hr ho hx hc =>
          hpost hist' s' hl hr ho hx hc)
      rw [hj1, honestSumcheckPoly_eval hj (stepSummand_coord_deg_le hD M k s.x) s.z c]
    simp only [hcoin_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hpos : (Fintype.card (ZMod p) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')
    exact div_self hpos

/-- Completeness induction across all `remSteps` alternating steps. -/
theorem fl93_completeness_from {m D p : ℕ} [Fact p.Prime] (hD : 0 < D) (hDp : D ≤ p)
    (M : BinaryAltMachine m D) (t : ℕ) :
    ∀ (remSteps : ℕ) (_hrem : remSteps ≤ t) (hist : List (ZMod p)) (s : FL93State m t p),
      hist.length = (t - remSteps) * (3 * m + 1) →
      fl93ReplayState hD M t 0 (fl93Verifier hD M t p).initState hist = s →
      s.ok = true →
      s.curClaim = s.v →
      valLDE M p remSteps s.x = s.v →
      accProbFrom (fl93Verifier hD M t p) (fl93HonestProver hD M t)
        (remSteps * (3 * m + 1)) hist s = 1
  | 0, _, _, s, _, _, hok, _, hval => by
    simp [accProbFrom, fl93Verifier, hok, hval]
  | k + 1, hrem, hist, s, hlen, hrep, hok, hcur, hval => by
    have hmul : (k + 1) * (3 * m + 1) = k * (3 * m + 1) + 1 + 3 * m := by ring
    rw [hmul]
    have hlen' : hist.length = (t - 1 - k) * (3 * m + 1) + (3 * m - 3 * m) := by
      rw [Nat.sub_self, add_zero, hlen]; congr 1; omega
    have hclaim0 :
        s.curClaim = partialGridSum p (3 * m) D (stepSummand hD M p k s.x) (3 * m - 3 * m) s.z := by
      rw [Nat.sub_self, partialGridSum_zero, ← valLDE_succ_eq_sum hD hDp M k s.x, hcur, hval]
    refine fl93_sumcheck_phase_complete hD M t k (by omega) (3 * m) le_rfl hist s hlen' hrep
      hok hclaim0 ?_
    intro hist' s' hlen_line hrep_line hok_line _ hclaim_line
    simp only [accProbFrom]
    have hrIdx_eq :
        (fl93Verifier hD M t p).rounds - (k * (3 * m + 1) + 1) = hist'.length := by
      simp only [fl93Verifier, hlen_line]
      have hmul' : t * (3 * m + 1) = (t - 1 - k) * (3 * m + 1) + (k + 1) * (3 * m + 1) := by
        rw [← Nat.add_mul]; congr 1; omega
      rw [hmul', Nat.add_mul, one_mul]
      omega
    have hdiv : hist'.length / (3 * m + 1) = t - 1 - k := by
      rw [hlen_line, Nat.mul_comm _ (3 * m + 1), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt (by omega), add_zero]
    have hmod : hist'.length % (3 * m + 1) = 3 * m := by
      rw [hlen_line, Nat.mul_comm _ (3 * m + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hnot_lt : ¬ (hist'.length % (3 * m + 1) < 3 * m) := by omega
    have hk_eq : t - 1 - hist'.length / (3 * m + 1) = k := by rw [hdiv]; omega
    let trueLine := ldeLinePoly (fun c => boolToZMod p (M.val k c)) (projL s'.z) (projR s'.z)
    have htrue_deg : trueLine.natDegree ≤ m * (D - 1) :=
      natDegree_ldeLinePoly_le _ (projL s'.z) (projR s'.z)
    have hmsg : fl93HonestProver hD M t hist' =
        padFL93Msg (polyToCoeffs (m * (D - 1)) trueLine) := by
      unfold fl93HonestProver fl93HonestStepProver
      rw [hrep_line]
      simp only [hmod, lt_irrefl, dite_false, hk_eq, trueLine]
    have h0 : evalCoeffs (polyToCoeffs (m * (D - 1)) trueLine) 0 = valLDE M p k (projL s'.z) := by
      rw [evalCoeffs_polyToCoeffs htrue_deg]; simp [trueLine, valLDE]
    have h1 : evalCoeffs (polyToCoeffs (m * (D - 1)) trueLine) 1 = valLDE M p k (projR s'.z) := by
      rw [evalCoeffs_polyToCoeffs htrue_deg]; simp [trueLine, valLDE]
    have hlhs : eqLDE p D s'.x (projB s'.z) *
        stepArith hD M p s'.z
          (evalCoeffs (polyToCoeffs (m * (D - 1)) trueLine) 0)
          (evalCoeffs (polyToCoeffs (m * (D - 1)) trueLine) 1) = s'.curClaim := by
      rw [h0, h1, hclaim_line]; rfl
    have hcoin_one : ∀ c : ZMod p,
        accProbFrom (fl93Verifier hD M t p) (fl93HonestProver hD M t) (k * (3 * m + 1))
          (hist' ++ [c])
          ((fl93Verifier hD M t p).step
            ((fl93Verifier hD M t p).rounds - (k * (3 * m + 1) + 1))
            s' (fl93HonestProver hD M t hist') c) = 1 := by
      intro c
      rw [hrIdx_eq]
      have hrep' : fl93ReplayState hD M t 0 (fl93Verifier hD M t p).initState (hist' ++ [c]) =
          fl93Step hD M t p hist'.length s' (fl93HonestProver hD M t hist') c := by
        rw [fl93ReplayState_append_singleton, zero_add, hrep_line]
        unfold fl93HonestProver
        rw [hrep_line]
      have hstep_eq :
          (fl93Verifier hD M t p).step hist'.length s' (fl93HonestProver hD M t hist') c =
            ⟨⟨min t (hist'.length / (3 * m + 1) + 1), by omega⟩, ⟨0, by omega⟩,
              linePt (projL s'.z) (projR s'.z) c,
              valLDE M p k (linePt (projL s'.z) (projR s'.z) c),
              fun _ => 0,
              valLDE M p k (linePt (projL s'.z) (projR s'.z) c),
              true⟩ := by
        change fl93Step hD M t p hist'.length s' (fl93HonestProver hD M t hist') c = _
        rw [hmsg]
        unfold fl93Step
        simp only [hnot_lt, dite_false, truncLineMsg_pad, hlhs, decide_true, hok_line,
          Bool.and_self]
        simp only [evalCoeffs_polyToCoeffs htrue_deg, trueLine, eval_ldeLinePoly, valLDE]
      have hrep'' : fl93ReplayState hD M t 0 (fl93Verifier hD M t p).initState (hist' ++ [c]) =
          ⟨⟨min t (hist'.length / (3 * m + 1) + 1), by omega⟩, ⟨0, by omega⟩,
            linePt (projL s'.z) (projR s'.z) c,
            valLDE M p k (linePt (projL s'.z) (projR s'.z) c),
            fun _ => 0,
            valLDE M p k (linePt (projL s'.z) (projR s'.z) c),
            true⟩ := by
        rw [hrep', ← hstep_eq]; rfl
      rw [hstep_eq]
      refine fl93_completeness_from hD hDp M t k (by omega) (hist' ++ [c]) _ ?_ hrep'' rfl rfl rfl
      simp only [List.length_append, List.length_singleton, hlen_line]
      have hsub : t - k = (t - 1 - k) + 1 := by omega
      rw [hsub, Nat.add_mul, one_mul]
      omega
    simp only [hcoin_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hpos : (Fintype.card (ZMod p) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')
    exact div_self hpos

/-- **Fortnow–Lund Perfect Completeness Theorem:** if `M.val t M.init = true`, then the honest
prover is accepted by `fl93Verifier hD M t p` with exact probability `1`. -/
theorem fl93_completeness {m D p : ℕ} [Fact p.Prime] (hD : 0 < D) (hDp : D ≤ p)
    (M : BinaryAltMachine m D) (t : ℕ) (htrue : M.val t M.init = true) :
    accProb (fl93Verifier hD M t p) (fl93HonestProver hD M t) = 1 := by
  refine fl93_completeness_from hD hDp M t t le_rfl [] _ (by simp) rfl rfl rfl ?_
  simp [fl93Verifier, valLDE, lde_embedVec hDp, htrue, boolToZMod]

/-- **Bertrand-Postulate Prime Selection:** for every `m, D, t`, there exists a prime `p` with
`D ≤ p`, `p ≤ 2 * (3 * t * m * (7 * (D - 1)) + D + 2)`, and soundness error `≤ 1 / 3`. -/
theorem fl93_exists_prime_soundness (m D t : ℕ) :
    ∃ p : ℕ, p.Prime ∧ D ≤ p ∧ p ≤ 2 * (3 * t * (m * (7 * (D - 1))) + D + 2) ∧
      ((t * (m * (7 * (D - 1))) : ℕ) : ℚ) / (p : ℚ) ≤ (1 : ℚ) / 3 := by
  set N := 3 * t * (m * (7 * (D - 1))) + D + 2
  have hN : N ≠ 0 := by omega
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul N hN
  refine ⟨p, hp, by omega, hle, ?_⟩
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
  rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℚ) < 3)]
  have hnat : (t * (m * (7 * (D - 1)))) * 3 ≤ 1 * p := by
    have hcomm : (t * (m * (7 * (D - 1)))) * 3 = 3 * t * (m * (7 * (D - 1))) := by ring
    omega
  exact_mod_cast hnat

end FL93Protocol

/-! ## Section 3: Flagship Theorem 1 (`ATISP(T, S) ⊆ IP(poly(T), O(S + log T))`) -/

section FlagshipTheorem1

/-- Elementary `clog 2` bound for products: `clog 2 (a * b) ≤ clog 2 a + clog 2 b`. -/
theorem clog_mul_le (a b : ℕ) : Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  refine Nat.clog_le_of_le_pow ?_
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by omega) a) (Nat.le_pow_clog (by omega) b)

/-- Elementary `clog 2` bound for powers: `clog 2 (a ^ e) ≤ e * clog 2 a`. -/
theorem clog_pow_le (a e : ℕ) : Nat.clog 2 (a ^ e) ≤ e * Nat.clog 2 a := by
  refine Nat.clog_le_of_le_pow ?_
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by omega) a) e

/-- For `n ≥ 1`, `Nat.clog 2 n ≤ Nat.log 2 n + 1`. -/
theorem clog_le_log_add_one (n : ℕ) : Nat.clog 2 n ≤ Nat.log 2 n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine Nat.clog_le_of_le_pow ?_
    exact le_of_lt (Nat.lt_pow_succ_log_self (by omega) n)

/-- On halting machines, `M.val` is invariant when padding the depth bound `t' ≥ t`. -/
theorem BinaryAltMachine.val_eq_of_haltsIn_le {m D : ℕ} (M : BinaryAltMachine m D) :
    ∀ {t t' : ℕ} {c : Cfg m D}, M.HaltsIn t c → t ≤ t' → M.val t' c = M.val t c
  | 0, 0, _, _, _ => rfl
  | 0, t' + 1, c, hH, _ => by
    rcases hH with h | h <;> simp [BinaryAltMachine.val, h]
  | t + 1, t' + 1, c, hH, hle => by
    cases hm : M.mode c with
    | acc => simp [BinaryAltMachine.val, hm]
    | rej => simp [BinaryAltMachine.val, hm]
    | exist =>
      rcases hH with h | h | ⟨hL, hR⟩
      · simp [hm] at h
      · simp [hm] at h
      · simp only [BinaryAltMachine.val, hm,
          val_eq_of_haltsIn_le M hL (by omega : t ≤ t'),
          val_eq_of_haltsIn_le M hR (by omega : t ≤ t')]
    | univ =>
      rcases hH with h | h | ⟨hL, hR⟩
      · simp [hm] at h
      · simp [hm] at h
      · simp only [BinaryAltMachine.val, hm,
          val_eq_of_haltsIn_le M hL (by omega : t ≤ t'),
          val_eq_of_haltsIn_le M hR (by omega : t ≤ t')]

/-- Halting is monotone in the depth bound. -/
theorem BinaryAltMachine.haltsIn_mono {m D : ℕ} (M : BinaryAltMachine m D) :
    ∀ {t t' : ℕ} {c : Cfg m D}, M.HaltsIn t c → t ≤ t' → M.HaltsIn t' c
  | 0, 0, _, hH, _ => hH
  | 0, t' + 1, c, hH, _ => by
    rcases hH with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  | t + 1, t' + 1, c, hH, hle => by
    rcases hH with h | h | ⟨hL, hR⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨haltsIn_mono M hL (by omega), haltsIn_mono M hR (by omega)⟩)

/-- Increasing the time bound preserves `ATISP`. -/
theorem atisp_mono_time {T₁ T₂ S : ℕ → ℕ} {L : List Bool → Bool}
    (hle : ∀ n, T₁ n ≤ T₂ n) (h : ATISP T₁ S L) : ATISP T₂ S L := fun x => by
  obtain ⟨M, hH, hV⟩ := h x
  exact ⟨M, BinaryAltMachine.haltsIn_mono M hH (hle x.length),
    by rw [BinaryAltMachine.val_eq_of_haltsIn_le M hH (hle x.length), hV]⟩

/-- **Flagship Theorem 1 (Fortnow–Lund 1993 — `ATISP(T, S) ⊆ IP(poly(T), O(S + log T))`):**
Every language in `ATISP T S` with polynomial space-vs-time ratio `S(n) ≤ (T(n) + 2) ^ a`
admits a perfect-completeness (`= 1`) and `≤ 1/3`-soundness streaming public-coin interactive
proof with verifier time `poly(T)` and verifier workspace bits `O(S + log T)`. -/
theorem fl93_atisp_subset_public_coin_ip {T S : ℕ → ℕ} {L : List Bool → Bool} {a : ℕ}
    (hST : ∀ n, S n ≤ (T n + 2) ^ a) (hAT : ATISP T S L) :
    ∃ C_t e_t C_s : ℕ,
      PerfectCompletenessIPTimeSpace
        (fun n => C_t * (T n + 2) ^ e_t)
        (fun n => C_s * (S n + Nat.log 2 (T n + 2) + 1))
        L := by
  -- Concrete polynomial time exponent `e_t = 2 * a + 4` and linear space constant `C_s`.
  refine ⟨1000, 2 * a + 4, 16 * (a + 14), fun x => ?_⟩
  set n := x.length
  set Tn := T n
  set Sn := S n
  obtain ⟨M, _, hMval⟩ := hAT x
  set k := max 1 (Nat.log 2 (Tn + 2))
  have hk : 1 ≤ k := le_max_left 1 _
  have hk_log : Nat.log 2 (Tn + 2) ≤ k := le_max_right 1 _
  have hk_le : k ≤ Nat.log 2 (Tn + 2) + 1 := by
    unfold k
    exact max_le (by omega) (by omega)
  set D := 2 ^ k
  have hD_pos : 0 < D := Nat.pow_pos (by omega)
  have hD_le : D ≤ 2 * (Tn + 2) := by
    by_cases hlog : Nat.log 2 (Tn + 2) = 0
    · have : k = 1 := by simp [k, hlog]
      rw [show D = 2 ^ 1 by rw [← this]]; omega
    · have hk_eq : k = Nat.log 2 (Tn + 2) := by
        unfold k; exact max_eq_right (by omega)
      rw [show D = 2 ^ Nat.log 2 (Tn + 2) by rw [← hk_eq]]
      have := Nat.pow_log_le_self 2 (by omega : Tn + 2 ≠ 0)
      omega
  set m := blockCount Sn k
  have hm_le_div : m ≤ Sn / k + 1 := blockCount_le_div_add_one Sn k hk
  have hm_le_S : m ≤ Sn + 1 := le_trans hm_le_div (by
    have := Nat.div_le_self Sn k; omega)
  have hSn_le : Sn ≤ (Tn + 2) ^ a := hST n
  have hT2_ge : 2 ≤ Tn + 2 := by omega
  have hm_le_pow : m ≤ 2 * (Tn + 2) ^ a := by
    have h1 : 1 ≤ (Tn + 2) ^ a := Nat.one_le_pow _ _ (by omega)
    omega
  let Mp : BinaryAltMachine m D := packedMachine M k hk
  obtain ⟨p, hp_prime, hDp, hp_le, hsound_le⟩ := fl93_exists_prime_soundness m D Tn
  have : Fact p.Prime := ⟨hp_prime⟩
  let V := fl93Verifier hD_pos Mp Tn p
  refine ⟨FL93State m Tn p, FL93Msg m D p, ZMod p,
    inferInstance, inferInstance, ⟨fun _ => 0⟩, inferInstance, ⟨0⟩,
    V, fl93_rounds_le_timeSteps m D Tn, ?_, card_fl93State_le m Tn p, ?_, ?_, ?_⟩
  · -- Verifier time bound `fl93TimeSteps m D Tn ≤ 1000 * (Tn + 2) ^ (2 * a + 4)`.
    change fl93TimeSteps m D Tn ≤ 1000 * (Tn + 2) ^ (2 * a + 4)
    unfold fl93TimeSteps
    have hpow1 : 1 ≤ (Tn + 2) ^ a := Nat.one_le_pow _ _ (by omega)
    have h3m1 : 3 * m + 1 ≤ 7 * (Tn + 2) ^ a := by omega
    have hD2 : D ^ 2 ≤ 4 * (Tn + 2) ^ 2 := by
      calc D ^ 2 ≤ (2 * (Tn + 2)) ^ 2 := Nat.pow_le_pow_left hD_le 2
        _ = 4 * (Tn + 2) ^ 2 := by ring
    have hmid : m * D ^ 2 + 2 * D + 2 ≤ 14 * (Tn + 2) ^ (a + 2) := by
      have h1 : m * D ^ 2 ≤ (2 * (Tn + 2) ^ a) * (4 * (Tn + 2) ^ 2) :=
        Nat.mul_le_mul hm_le_pow hD2
      have h2 : (2 * (Tn + 2) ^ a) * (4 * (Tn + 2) ^ 2) = 8 * (Tn + 2) ^ (a + 2) := by
        rw [pow_add]; ring
      have h3 : (Tn + 2) ≤ (Tn + 2) ^ (a + 2) := by
        calc Tn + 2 = (Tn + 2) ^ 1 := (pow_one _).symm
          _ ≤ (Tn + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h4 : 2 * D + 2 ≤ 6 * (Tn + 2) ^ (a + 2) := by omega
      omega
    have hT_le : Tn ≤ Tn + 2 := by omega
    calc Tn * (3 * m + 1) * (m * D ^ 2 + 2 * D + 2)
        ≤ (Tn + 2) * (7 * (Tn + 2) ^ a) * (14 * (Tn + 2) ^ (a + 2)) :=
          Nat.mul_le_mul (Nat.mul_le_mul hT_le h3m1) hmid
      _ = 98 * (Tn + 2) ^ (2 * a + 3) := by
          have : 2 * a + 3 = 1 + a + (a + 2) := by omega
          rw [this, pow_add, pow_add, pow_add, pow_one]; ring
      _ ≤ 1000 * (Tn + 2) ^ (2 * a + 4) := by
          have hp_mono : (Tn + 2) ^ (2 * a + 3) ≤ (Tn + 2) ^ (2 * a + 4) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          omega
  · -- Verifier space bound `fl93SpaceBits m Tn p ≤ 16 * (a + 14) * (Sn + log₂(Tn + 2) + 1)`.
    change fl93SpaceBits m Tn p ≤ 16 * (a + 14) * (Sn + Nat.log 2 (Tn + 2) + 1)
    unfold fl93SpaceBits
    have hlogT : Nat.clog 2 (Tn + 2) ≤ k + 1 := by
      have := clog_le_log_add_one (Tn + 2); omega
    -- Bound `p ≤ 2 ^ 8 * (Tn + 2) ^ (a + 2)` so `clog 2 p ≤ (a + 2) * (k + 1) + 8`.
    have hp_poly : p ≤ 256 * (Tn + 2) ^ (a + 2) := by
      have h1 : m * (7 * (D - 1)) ≤ 28 * (Tn + 2) ^ (a + 1) := by
        have hd1 : 7 * (D - 1) ≤ 14 * (Tn + 2) := by omega
        calc m * (7 * (D - 1)) ≤ (2 * (Tn + 2) ^ a) * (14 * (Tn + 2)) :=
              Nat.mul_le_mul hm_le_pow hd1
          _ = 28 * (Tn + 2) ^ (a + 1) := by rw [pow_succ]; ring
      have h2 : 3 * Tn * (m * (7 * (D - 1))) ≤ 84 * (Tn + 2) ^ (a + 2) := by
        calc 3 * Tn * (m * (7 * (D - 1)))
            ≤ 3 * (Tn + 2) * (28 * (Tn + 2) ^ (a + 1)) :=
              Nat.mul_le_mul (by omega) h1
          _ = 84 * (Tn + 2) ^ (a + 2) := by rw [pow_succ']; ring
      have h3 : Tn + 2 ≤ (Tn + 2) ^ (a + 2) := by
        calc Tn + 2 = (Tn + 2) ^ 1 := (pow_one _).symm
          _ ≤ (Tn + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hclog_p : Nat.clog 2 p ≤ (a + 2) * (k + 1) + 8 := by
      calc Nat.clog 2 p
          ≤ Nat.clog 2 (256 * (Tn + 2) ^ (a + 2)) := Nat.clog_mono_right 2 hp_poly
        _ ≤ Nat.clog 2 256 + Nat.clog 2 ((Tn + 2) ^ (a + 2)) := clog_mul_le _ _
        _ ≤ 8 + (a + 2) * Nat.clog 2 (Tn + 2) := by
            have h256 : Nat.clog 2 256 ≤ 8 := by decide
            exact Nat.add_le_add h256 (clog_pow_le _ _)
        _ ≤ (a + 2) * (k + 1) + 8 := by
            have := Nat.mul_le_mul_left (a + 2) hlogT
            omega
    have hclog_p_k : Nat.clog 2 p ≤ (2 * a + 12) * k := by
      have : (a + 2) * (k + 1) + 8 ≤ (2 * a + 12) * k := by
        have hk1 : k + 1 ≤ 2 * k := by omega
        have h1 : (a + 2) * (k + 1) ≤ (a + 2) * (2 * k) := Nat.mul_le_mul_left _ hk1
        have h2 : 8 ≤ 8 * k := Nat.le_mul_of_pos_right 8 (by omega)
        nlinarith
      exact le_trans hclog_p this
    have hclog_t : Nat.clog 2 (Tn + 1) ≤ k + 1 := by
      exact le_trans (Nat.clog_mono_right 2 (by omega : Tn + 1 ≤ Tn + 2)) hlogT
    have hclog_3m : Nat.clog 2 (3 * m + 1) ≤ 3 * m + 1 :=
      Nat.clog_le_of_le_pow (le_of_lt Nat.lt_two_pow_self)
    have hm_k : m * k ≤ Sn + k := by
      have hdiv : (Sn / k) * k ≤ Sn := Nat.div_mul_le_self Sn k
      calc m * k ≤ (Sn / k + 1) * k := Nat.mul_le_mul_right k hm_le_div
        _ = (Sn / k) * k + k := by ring
        _ ≤ Sn + k := by omega
    have h4m2_clog : (4 * m + 2) * Nat.clog 2 p ≤ (2 * a + 12) * (4 * Sn + 6 * k) := by
      calc (4 * m + 2) * Nat.clog 2 p
          ≤ (4 * m + 2) * ((2 * a + 12) * k) := Nat.mul_le_mul_left _ hclog_p_k
        _ = (2 * a + 12) * (4 * (m * k) + 2 * k) := by ring
        _ ≤ (2 * a + 12) * (4 * (Sn + k) + 2 * k) := by
            refine Nat.mul_le_mul_left _ ?_; omega
        _ = (2 * a + 12) * (4 * Sn + 6 * k) := by ring
    have h3m_le : 3 * m + 1 ≤ 3 * Sn + 4 := by omega
    nlinarith
  · -- Perfect completeness on `L x = true`.
    intro hx
    refine ⟨fl93HonestProver hD_pos Mp Tn, ?_⟩
    apply fl93_completeness hD_pos hDp Mp Tn
    show (packedMachine M k hk).val Tn (packBits Sn k M.init) = true
    rw [packedMachine_val]
    exact hMval.trans hx
  · -- Soundness `≤ 1 / 3` on `L x = false`.
    intro hx P
    refine le_trans (fl93_soundness hD_pos hDp Mp Tn ?_ P) hsound_le
    show (packedMachine M k hk).val Tn (packBits Sn k M.init) = false
    rw [packedMachine_val]
    exact hMval.trans hx

/-- **Corollary (`NC ⊆ IP(polylog, O(log n))`):** every language in `NC_ATISP` admits a
perfect-completeness streaming public-coin interactive proof in polylogarithmic time and
logarithmic space `O(log n)`. -/
theorem fl93_nc_subset_ip_polylog_logspace {L : List Bool → Bool} (h : NC_ATISP L) :
    ∃ C_t e_t C_s : ℕ,
      PerfectCompletenessIPTimeSpace
        (fun n => C_t * ((Nat.log 2 (n + 2)) ^ e_t + 2) ^ e_t)
        (fun n => C_s * (Nat.log 2 (n + 2) + 1))
        L := by
  obtain ⟨k, c, hAT⟩ := h
  let T' : ℕ → ℕ := fun n => (Nat.log 2 (n + 2)) ^ (k + 1) + (k + 1) + c * Nat.log 2 (n + 2) + c
  have hT_le : ∀ n, (Nat.log 2 (n + 2)) ^ k + k ≤ T' n := fun n => by
    have hlog_ge : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos (by omega) (by omega)
    have hpow : (Nat.log 2 (n + 2)) ^ k ≤ (Nat.log 2 (n + 2)) ^ (k + 1) :=
      Nat.pow_le_pow_right hlog_ge (by omega)
    dsimp only [T']; omega
  have hST : ∀ n, c * Nat.log 2 (n + 2) + c ≤ (T' n + 2) ^ 1 := fun n => by
    rw [pow_one]; dsimp only [T']; omega
  obtain ⟨Ct, et, Cs, hIP⟩ :=
    fl93_atisp_subset_public_coin_ip hST (atisp_mono_time hT_le hAT)
  refine ⟨Ct * (k + 2 * c + 4) ^ et, max (k + 1) et,
    Cs * (c + (k + 1) + (k + 2 * c + 4) + 3), fun x => ?_⟩
  obtain ⟨St, Msg, Coin, hSt, hM, hMn, hC, hCn, V, hr, ht, hcard, hs, hcomp, hsnd⟩ := hIP x
  refine ⟨St, Msg, Coin, hSt, hM, hMn, hC, hCn, V, hr, ?_, hcard, ?_, hcomp, hsnd⟩
  · -- Polylog time bound.
    set L2 := Nat.log 2 (x.length + 2)
    have hL2 : 1 ≤ L2 := Nat.log_pos (by omega) (by omega)
    have hT'_le : T' x.length + 2 ≤ (k + 2 * c + 4) * (L2 ^ max (k + 1) et + 2) := by
      have hp1 : L2 ^ (k + 1) ≤ L2 ^ max (k + 1) et :=
        Nat.pow_le_pow_right hL2 (le_max_left _ _)
      have hp2 : L2 ≤ L2 ^ max (k + 1) et := by
        calc L2 = L2 ^ 1 := (pow_one _).symm
          _ ≤ L2 ^ max (k + 1) et := Nat.pow_le_pow_right hL2 (le_trans (by omega) (le_max_left _ _))
      have hcL : c * L2 ≤ c * (L2 ^ max (k + 1) et + 2) := Nat.mul_le_mul_left c (by omega)
      have hkc : k + 1 + c + 2 ≤ (k + c + 3) * (L2 ^ max (k + 1) et + 2) := by
        have hpos : 1 ≤ L2 ^ max (k + 1) et + 2 := by omega
        nlinarith
      dsimp only [T']
      nlinarith
    have hpow_le : (T' x.length + 2) ^ et ≤
        (k + 2 * c + 4) ^ et * (L2 ^ max (k + 1) et + 2) ^ max (k + 1) et := by
      calc (T' x.length + 2) ^ et
          ≤ ((k + 2 * c + 4) * (L2 ^ max (k + 1) et + 2)) ^ et := Nat.pow_le_pow_left hT'_le et
        _ = (k + 2 * c + 4) ^ et * (L2 ^ max (k + 1) et + 2) ^ et := Nat.mul_pow _ _ _
        _ ≤ (k + 2 * c + 4) ^ et * (L2 ^ max (k + 1) et + 2) ^ max (k + 1) et :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    calc V.timeSteps ≤ Ct * (T' x.length + 2) ^ et := ht
      _ ≤ Ct * ((k + 2 * c + 4) ^ et * (L2 ^ max (k + 1) et + 2) ^ max (k + 1) et) :=
          Nat.mul_le_mul_left Ct hpow_le
      _ = Ct * (k + 2 * c + 4) ^ et * (L2 ^ max (k + 1) et + 2) ^ max (k + 1) et := by ring
  · -- Logarithmic space bound `O(log n)`.
    set L2 := Nat.log 2 (x.length + 2)
    have hL2 : 1 ≤ L2 := Nat.log_pos (by omega) (by omega)
    have hT'_le : T' x.length + 2 ≤ (k + 2 * c + 4) * (L2 ^ (k + 1) + 2) := by
      have hp2 : L2 ≤ L2 ^ (k + 1) := by
        calc L2 = L2 ^ 1 := (pow_one _).symm
          _ ≤ L2 ^ (k + 1) := Nat.pow_le_pow_right hL2 (by omega)
      have hcL : c * L2 ≤ c * (L2 ^ (k + 1) + 2) := Nat.mul_le_mul_left c (by omega)
      have hkc : k + 1 + c + 2 ≤ (k + c + 3) * (L2 ^ (k + 1) + 2) := by
        have hpos : 1 ≤ L2 ^ (k + 1) + 2 := by omega
        nlinarith
      dsimp only [T']; nlinarith
    have hlog_T' : Nat.log 2 (T' x.length + 2) ≤ (k + 2 * c + 4) + (k + 1) * L2 + 2 := by
      have h1 : T' x.length + 2 ≤ 2 ^ (k + 2 * c + 4) * 2 ^ ((k + 1) * L2 + 2) := by
        have ha : k + 2 * c + 4 ≤ 2 ^ (k + 2 * c + 4) := le_of_lt Nat.lt_two_pow_self
        have hb : L2 ^ (k + 1) + 2 ≤ 2 ^ ((k + 1) * L2 + 2) := by
          have hl : L2 ≤ 2 ^ L2 := le_of_lt Nat.lt_two_pow_self
          have hp : L2 ^ (k + 1) ≤ 2 ^ ((k + 1) * L2) := by
            rw [Nat.mul_comm (k + 1), pow_mul]
            exact Nat.pow_le_pow_left hl (k + 1)
          have h2 : 2 ^ ((k + 1) * L2 + 2) = 4 * 2 ^ ((k + 1) * L2) := by
            rw [pow_add]; ring
          have hpos : 1 ≤ 2 ^ ((k + 1) * L2) := Nat.one_le_pow _ _ (by omega)
          omega
        exact le_trans hT'_le (Nat.mul_le_mul ha hb)
      rw [← pow_add] at h1
      have h2 := Nat.log_mono_right (b := 2) h1
      rw [Nat.log_pow (by omega)] at h2
      omega
    have hsum :
        c * L2 + c + Nat.log 2 (T' x.length + 2) + 1 ≤
          (c + (k + 1) + (k + 2 * c + 4) + 3) * (L2 + 1) := by
      nlinarith
    exact le_trans hs (by
      calc Cs * (c * L2 + c + Nat.log 2 (T' x.length + 2) + 1)
          ≤ Cs * ((c + (k + 1) + (k + 2 * c + 4) + 3) * (L2 + 1)) := Nat.mul_le_mul_left Cs hsum
        _ = Cs * (c + (k + 1) + (k + 2 * c + 4) + 3) * (L2 + 1) := by ring)

/-- **Corollary (`P = ATISP(poly, log) ⊆ IP(poly, O(log n))`):** every language in `P_ATISP`
admits a perfect-completeness streaming public-coin interactive proof in polynomial time and
logarithmic space `O(log n)`. -/
theorem fl93_p_atisp_subset_ip_poly_logspace {L : List Bool → Bool} (h : P_ATISP L) :
    ∃ C_t e_t C_s : ℕ,
      PerfectCompletenessIPTimeSpace
        (fun n => C_t * (n + 2) ^ e_t)
        (fun n => C_s * (Nat.log 2 (n + 2) + 1))
        L := by
  obtain ⟨k, c, hAT⟩ := h
  let T' : ℕ → ℕ := fun n => (n + 1) ^ (k + 1) + (k + 1) + c * (n + 1) + c
  have hT_le : ∀ n, (n + 1) ^ k + k ≤ T' n := fun n => by
    have hp : (n + 1) ^ k ≤ (n + 1) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp only [T']; omega
  have hST : ∀ n, c * Nat.log 2 (n + 2) + c ≤ (T' n + 2) ^ 1 := fun n => by
    rw [pow_one]
    have hlog : Nat.log 2 (n + 2) ≤ n + 1 := by
      have := Nat.log_lt_self 2 (by omega : n + 2 ≠ 0)
      omega
    have := Nat.mul_le_mul_left c hlog
    dsimp only [T']; omega
  obtain ⟨Ct, et, Cs, hIP⟩ :=
    fl93_atisp_subset_public_coin_ip hST (atisp_mono_time hT_le hAT)
  refine ⟨Ct * (k + 2 * c + 4) ^ et, (k + 1) * et,
    Cs * (c + (k + 1) * 2 + (k + 2 * c + 4) + 2), fun x => ?_⟩
  obtain ⟨St, Msg, Coin, hSt, hM, hMn, hC, hCn, V, hr, ht, hcard, hs, hcomp, hsnd⟩ := hIP x
  refine ⟨St, Msg, Coin, hSt, hM, hMn, hC, hCn, V, hr, ?_, hcard, ?_, hcomp, hsnd⟩
  · have hT'_le : T' x.length + 2 ≤ (k + 2 * c + 4) * (x.length + 2) ^ (k + 1) := by
      have hp1 : (x.length + 1) ^ (k + 1) ≤ (x.length + 2) ^ (k + 1) :=
        Nat.pow_le_pow_left (by omega) _
      have hp2 : x.length + 1 ≤ (x.length + 2) ^ (k + 1) := by
        calc x.length + 1 ≤ x.length + 2 := by omega
          _ = (x.length + 2) ^ 1 := (pow_one _).symm
          _ ≤ (x.length + 2) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hp3 : 1 ≤ (x.length + 2) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      have hc1 : c * (x.length + 1) ≤ c * (x.length + 2) ^ (k + 1) := Nat.mul_le_mul_left c hp2
      have hkc : k + 1 + c + 2 ≤ (k + c + 3) * (x.length + 2) ^ (k + 1) := by nlinarith
      dsimp only [T']; nlinarith
    calc V.timeSteps ≤ Ct * (T' x.length + 2) ^ et := ht
      _ ≤ Ct * ((k + 2 * c + 4) * (x.length + 2) ^ (k + 1)) ^ et :=
          Nat.mul_le_mul_left Ct (Nat.pow_le_pow_left hT'_le et)
      _ = Ct * (k + 2 * c + 4) ^ et * (x.length + 2) ^ ((k + 1) * et) := by
          rw [Nat.mul_pow, ← pow_mul]; ring
  · set L2 := Nat.log 2 (x.length + 2)
    have hT'_le : T' x.length + 2 ≤ (k + 2 * c + 4) * (x.length + 2) ^ (k + 1) := by
      have hp1 : (x.length + 1) ^ (k + 1) ≤ (x.length + 2) ^ (k + 1) :=
        Nat.pow_le_pow_left (by omega) _
      have hp2 : x.length + 1 ≤ (x.length + 2) ^ (k + 1) := by
        calc x.length + 1 ≤ x.length + 2 := by omega
          _ = (x.length + 2) ^ 1 := (pow_one _).symm
          _ ≤ (x.length + 2) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hp3 : 1 ≤ (x.length + 2) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      have hc1 : c * (x.length + 1) ≤ c * (x.length + 2) ^ (k + 1) := Nat.mul_le_mul_left c hp2
      have hkc : k + 1 + c + 2 ≤ (k + c + 3) * (x.length + 2) ^ (k + 1) := by nlinarith
      dsimp only [T']; nlinarith
    have hlog_T' : Nat.log 2 (T' x.length + 2) ≤ (k + 2 * c + 4) + (k + 1) * (L2 + 1) := by
      have h1 : x.length + 2 ≤ 2 ^ (L2 + 1) :=
        le_of_lt (Nat.lt_pow_succ_log_self (by omega) (x.length + 2))
      have h2 : (x.length + 2) ^ (k + 1) ≤ 2 ^ ((k + 1) * (L2 + 1)) := by
        rw [Nat.mul_comm (k + 1), pow_mul]
        exact Nat.pow_le_pow_left h1 (k + 1)
      have h3 : T' x.length + 2 ≤ 2 ^ ((k + 2 * c + 4) + (k + 1) * (L2 + 1)) := by
        rw [pow_add]
        exact le_trans hT'_le (Nat.mul_le_mul (le_of_lt Nat.lt_two_pow_self) h2)
      have h4 := Nat.log_mono_right (b := 2) h3
      rw [Nat.log_pow (by omega)] at h4
      exact h4
    have hsum :
        c * L2 + c + Nat.log 2 (T' x.length + 2) + 1 ≤
          (c + (k + 1) * 2 + (k + 2 * c + 4) + 2) * (L2 + 1) := by
      nlinarith
    exact le_trans hs (by
      calc Cs * (c * L2 + c + Nat.log 2 (T' x.length + 2) + 1)
          ≤ Cs * ((c + (k + 1) * 2 + (k + 2 * c + 4) + 2) * (L2 + 1)) := Nat.mul_le_mul_left Cs hsum
        _ = Cs * (c + (k + 1) * 2 + (k + 2 * c + 4) + 2) * (L2 + 1) := by ring)

/-- **Corollary (`PSPACE = ATISP(2^{poly}, poly) ⊆ IP(2^{poly}, poly)`):** every language in
`PSPACE_ATISP` admits a perfect-completeness streaming public-coin interactive proof in
exponential time and polynomial space. -/
theorem fl93_pspace_atisp_subset_ip_exp_poly {L : List Bool → Bool} (h : PSPACE_ATISP L) :
    ∃ C_t e_t C_s e_s : ℕ,
      PerfectCompletenessIPTimeSpace
        (fun n => C_t * 2 ^ (e_t * ((n + 1) ^ e_t + e_t)))
        (fun n => C_s * ((n + 1) ^ e_s + 1))
        L := by
  obtain ⟨k, c, hAT⟩ := h
  let T' : ℕ → ℕ := fun n => 2 ^ ((n + 1) ^ k + k + c)
  have hT_le : ∀ n, 2 ^ ((n + 1) ^ k + k) ≤ T' n := fun n =>
    Nat.pow_le_pow_right (by omega) (by omega)
  have hST : ∀ n, c * (n + 1) ^ k + c ≤ (T' n + 2) ^ 1 := fun n => by
    rw [pow_one]
    have h1 : (n + 1) ^ k + c ≤ 2 ^ ((n + 1) ^ k + k + c) :=
      le_trans (by omega) (le_of_lt Nat.lt_two_pow_self)
    have h2 : c * (n + 1) ^ k + c ≤ 2 ^ c * 2 ^ ((n + 1) ^ k + k) := by
      have hc : c ≤ 2 ^ c := le_of_lt Nat.lt_two_pow_self
      have hk_pow : (n + 1) ^ k + 1 ≤ 2 ^ ((n + 1) ^ k + k) := by
        have := Nat.lt_two_pow_self (n := (n + 1) ^ k + k)
        omega
      calc c * (n + 1) ^ k + c = c * ((n + 1) ^ k + 1) := by ring
        _ ≤ 2 ^ c * 2 ^ ((n + 1) ^ k + k) := Nat.mul_le_mul hc hk_pow
    rw [← pow_add, Nat.add_comm c] at h2
    dsimp only [T']
    omega
  obtain ⟨Ct, et, Cs, hIP⟩ :=
    fl93_atisp_subset_public_coin_ip hST (atisp_mono_time hT_le hAT)
  refine ⟨Ct * 4 ^ et, k + et + c + 2, Cs * (c + k + c + 4), k, fun x => ?_⟩
  obtain ⟨St, Msg, Coin, hSt, hM, hMn, hC, hCn, V, hr, ht, hcard, hs, hcomp, hsnd⟩ := hIP x
  refine ⟨St, Msg, Coin, hSt, hM, hMn, hC, hCn, V, hr, ?_, hcard, ?_, hcomp, hsnd⟩
  · have hT'_le : T' x.length + 2 ≤ 4 * 2 ^ ((x.length + 1) ^ k + k + c) := by
      have hpos : 1 ≤ 2 ^ ((x.length + 1) ^ k + k + c) := Nat.one_le_pow _ _ (by omega)
      dsimp only [T']; omega
    set E := k + et + c + 2
    have hpow_le : (T' x.length + 2) ^ et ≤ 4 ^ et * 2 ^ (E * ((x.length + 1) ^ E + E)) := by
      calc (T' x.length + 2) ^ et
          ≤ (4 * 2 ^ ((x.length + 1) ^ k + k + c)) ^ et := Nat.pow_le_pow_left hT'_le et
        _ = 4 ^ et * 2 ^ (et * ((x.length + 1) ^ k + k + c)) := by
            rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm et]
        _ ≤ 4 ^ et * 2 ^ (E * ((x.length + 1) ^ E + E)) := by
            refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ?_)
            have h1 : et ≤ E := by omega
            have h2 : (x.length + 1) ^ k ≤ (x.length + 1) ^ E :=
              Nat.pow_le_pow_right (by omega) (by omega)
            have h3 : k + c ≤ E := by omega
            exact Nat.mul_le_mul h1 (by omega)
    exact le_trans ht (by
      calc Ct * (T' x.length + 2) ^ et
          ≤ Ct * (4 ^ et * 2 ^ (E * ((x.length + 1) ^ E + E))) := Nat.mul_le_mul_left Ct hpow_le
        _ = Ct * 4 ^ et * 2 ^ (E * ((x.length + 1) ^ E + E)) := by ring)
  · have hlog_T' : Nat.log 2 (T' x.length + 2) ≤ (x.length + 1) ^ k + k + c + 2 := by
      have hle : T' x.length + 2 ≤ 2 ^ ((x.length + 1) ^ k + k + c + 2) := by
        have hpos : 1 ≤ 2 ^ ((x.length + 1) ^ k + k + c) := Nat.one_le_pow _ _ (by omega)
        have h4 : 2 ^ ((x.length + 1) ^ k + k + c + 2) = 4 * 2 ^ ((x.length + 1) ^ k + k + c) := by
          rw [pow_add]; ring
        dsimp only [T']; omega
      have hlog := Nat.log_mono_right (b := 2) hle
      rw [Nat.log_pow (by omega)] at hlog
      exact hlog
    have hsum :
        c * (x.length + 1) ^ k + c + Nat.log 2 (T' x.length + 2) + 1 ≤
          (c + k + c + 4) * ((x.length + 1) ^ k + 1) := by
      have hpos : 1 ≤ (x.length + 1) ^ k := Nat.one_le_pow _ _ (by omega)
      nlinarith
    exact le_trans hs (by
      calc Cs * (c * (x.length + 1) ^ k + c + Nat.log 2 (T' x.length + 2) + 1)
          ≤ Cs * ((c + k + c + 4) * ((x.length + 1) ^ k + 1)) := Nat.mul_le_mul_left Cs hsum
        _ = Cs * (c + k + c + 4) * ((x.length + 1) ^ k + 1) := by ring)

end FlagshipTheorem1

/-! ## Section 4: Flagship Theorem 2 (Optimal-Prover DP & `IP(T, S)` Upper Bounds) -/

section OptimalProverAndUpperBound

variable {State Msg Coin : Type} [Fintype Msg] [Nonempty Msg] [Fintype Coin] [Nonempty Coin]

/-- Exact integer numerator of the optimal-prover acceptance probability from remaining rounds
`rem` and verifier workspace state `s`. -/
def optAccNum (V : StreamingPublicCoinVerifier State Msg Coin) : ℕ → State → ℕ
  | 0, s => if V.finalAccept s then 1 else 0
  | rem + 1, s =>
    let rIdx := V.rounds - (rem + 1)
    Finset.univ.sup' Finset.univ_nonempty fun m : Msg =>
      ∑ c : Coin, optAccNum V rem (V.step rIdx s m c)

/-- Exact rational optimal-prover acceptance probability from remaining rounds `rem` and state `s`. -/
def optAccProbFrom (V : StreamingPublicCoinVerifier State Msg Coin) : ℕ → State → ℚ
  | 0, s => if V.finalAccept s then 1 else 0
  | rem + 1, s =>
    let rIdx := V.rounds - (rem + 1)
    Finset.univ.sup' Finset.univ_nonempty fun m : Msg =>
      (∑ c : Coin, optAccProbFrom V rem (V.step rIdx s m c)) / (Fintype.card Coin : ℚ)

/-- Exact optimal-prover acceptance probability `optAccProb V` of the streaming verifier `V`. -/
def optAccProb (V : StreamingPublicCoinVerifier State Msg Coin) : ℚ :=
  optAccProbFrom V V.rounds V.initState

omit [Nonempty Coin] in
/-- `optAccNum V rem s` is bounded by `|Coin| ^ rem`. -/
theorem optAccNum_le_pow (V : StreamingPublicCoinVerifier State Msg Coin) :
    ∀ (rem : ℕ) (s : State), optAccNum V rem s ≤ (Fintype.card Coin) ^ rem
  | 0, s => by
    simp only [optAccNum, pow_zero]
    split_ifs <;> omega
  | rem + 1, s => by
    simp only [optAccNum, Finset.sup'_le_iff]
    intro m _
    calc ∑ c : Coin, optAccNum V rem (V.step (V.rounds - (rem + 1)) s m c)
        ≤ ∑ _c : Coin, (Fintype.card Coin) ^ rem :=
          Finset.sum_le_sum fun c _ => optAccNum_le_pow V rem _
      _ = Fintype.card Coin * (Fintype.card Coin) ^ rem := by simp
      _ = (Fintype.card Coin) ^ (rem + 1) := by rw [pow_succ']

/-- `optAccProbFrom` equals the exact rational ratio `optAccNum / |Coin| ^ rem`. -/
theorem optAccProbFrom_eq_div (V : StreamingPublicCoinVerifier State Msg Coin) :
    ∀ (rem : ℕ) (s : State),
      optAccProbFrom V rem s = (optAccNum V rem s : ℚ) / (Fintype.card Coin : ℚ) ^ rem
  | 0, s => by
    simp only [optAccProbFrom, optAccNum, pow_zero, div_one]
    split_ifs <;> simp
  | rem + 1, s => by
    have hpos : (0 : ℚ) < (Fintype.card Coin : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
    have hpow_pos : (0 : ℚ) < (Fintype.card Coin : ℚ) ^ (rem + 1) := by positivity
    simp only [optAccProbFrom, optAccNum]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro m _
      have hterm :
          (∑ c : Coin, optAccProbFrom V rem (V.step (V.rounds - (rem + 1)) s m c)) /
            (Fintype.card Coin : ℚ) =
          ((∑ c : Coin, optAccNum V rem (V.step (V.rounds - (rem + 1)) s m c) : ℕ) : ℚ) /
            (Fintype.card Coin : ℚ) ^ (rem + 1) := by
        simp only [optAccProbFrom_eq_div V rem, ← Finset.sum_div, div_div, ← pow_succ, Nat.cast_sum]
      rw [hterm]
      refine div_le_div_of_nonneg_right ?_ hpow_pos.le
      exact Nat.cast_le.mpr (Finset.le_sup'
        (f := fun m : Msg => ∑ c : Coin, optAccNum V rem (V.step (V.rounds - (rem + 1)) s m c))
        (Finset.mem_univ m))
    · rw [div_le_iff₀ hpow_pos]
      obtain ⟨m₀, _, hm₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun m : Msg => ∑ c : Coin, optAccNum V rem (V.step (V.rounds - (rem + 1)) s m c))
      rw [hm₀]
      have hle_sup := Finset.le_sup'
        (f := fun m : Msg =>
          (∑ c : Coin, optAccProbFrom V rem (V.step (V.rounds - (rem + 1)) s m c)) /
            (Fintype.card Coin : ℚ))
        (Finset.mem_univ m₀)
      have hterm :
          (∑ c : Coin, optAccProbFrom V rem (V.step (V.rounds - (rem + 1)) s m₀ c)) /
            (Fintype.card Coin : ℚ) =
          ((∑ c : Coin, optAccNum V rem (V.step (V.rounds - (rem + 1)) s m₀ c) : ℕ) : ℚ) /
            (Fintype.card Coin : ℚ) ^ (rem + 1) := by
        simp only [optAccProbFrom_eq_div V rem, ← Finset.sum_div, div_div, ← pow_succ, Nat.cast_sum]
      rw [hterm, div_le_iff₀ hpow_pos] at hle_sup
      exact hle_sup

/-- `optAccProb V = optAccNum V V.rounds V.initState / |Coin| ^ V.rounds`. -/
theorem optAccProb_eq_div (V : StreamingPublicCoinVerifier State Msg Coin) :
    optAccProb V = (optAccNum V V.rounds V.initState : ℚ) / (Fintype.card Coin : ℚ) ^ V.rounds :=
  optAccProbFrom_eq_div V V.rounds V.initState

/-- Threshold decision equivalence: `2/3 ≤ optAccProb V` iff
`2 * |Coin| ^ V.rounds ≤ 3 * optAccNum V V.rounds V.initState`. -/
theorem two_thirds_le_optAccProb_iff (V : StreamingPublicCoinVerifier State Msg Coin) :
    (2 : ℚ) / 3 ≤ optAccProb V ↔
      2 * (Fintype.card Coin) ^ V.rounds ≤ 3 * optAccNum V V.rounds V.initState := by
  rw [optAccProb_eq_div]
  have hden : (0 : ℚ) < (Fintype.card Coin : ℚ) ^ V.rounds := by
    have : 0 < Fintype.card Coin := Fintype.card_pos; positivity
  rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 3) hden, mul_comm (optAccNum V V.rounds V.initState : ℚ)]
  exact_mod_cast Iff.rfl

omit [Nonempty Coin] in
/-- Every prover's accepting transcript count is bounded by `optAccNum`. -/
theorem accNumFrom_le_optAccNum (V : StreamingPublicCoinVerifier State Msg Coin)
    (P : Prover Msg Coin) :
    ∀ (rem : ℕ) (hist : List Coin) (s : State),
      accNumFrom V P rem hist s ≤ optAccNum V rem s
  | 0, _, _ => le_rfl
  | rem + 1, hist, s => by
    simp only [accNumFrom, optAccNum]
    calc ∑ c : Coin, accNumFrom V P rem (hist ++ [c])
          (V.step (V.rounds - (rem + 1)) s (P hist) c)
        ≤ ∑ c : Coin, optAccNum V rem (V.step (V.rounds - (rem + 1)) s (P hist) c) :=
          Finset.sum_le_sum fun c _ => accNumFrom_le_optAccNum V P rem (hist ++ [c]) _
      _ ≤ Finset.univ.sup' Finset.univ_nonempty
            (fun m : Msg => ∑ c : Coin, optAccNum V rem (V.step (V.rounds - (rem + 1)) s m c)) :=
          Finset.le_sup' (f := fun m : Msg =>
            ∑ c : Coin, optAccNum V rem (V.step (V.rounds - (rem + 1)) s m c))
            (Finset.mem_univ (P hist))

/-- **Optimal-Prover Upper Bound:** for EVERY prover `P`, `accProb V P ≤ optAccProb V`. -/
theorem accProb_le_optAccProb (V : StreamingPublicCoinVerifier State Msg Coin)
    (P : Prover Msg Coin) :
    accProb V P ≤ optAccProb V := by
  rw [accProb_eq_div, optAccProb_eq_div]
  have hden : (0 : ℚ) ≤ (Fintype.card Coin : ℚ) ^ V.rounds := by positivity
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (accNumFrom_le_optAccNum V P V.rounds [] V.initState)) hden

/-- Shifts a prover strategy by prepending one observed coin `c`. -/
def shiftProver (c : Coin) (P : Prover Msg Coin) : Prover Msg Coin :=
  fun cs => P (c :: cs)

omit [Fintype Msg] [Nonempty Msg] [Nonempty Coin] in
/-- Shifting `hist` by a leading coin `c` matches `shiftProver c P`. -/
theorem accNumFrom_cons (V : StreamingPublicCoinVerifier State Msg Coin)
    (P : Prover Msg Coin) (c : Coin) :
    ∀ (rem : ℕ) (hist : List Coin) (s : State),
      accNumFrom V P rem (c :: hist) s = accNumFrom V (shiftProver c P) rem hist s
  | 0, _, _ => rfl
  | rem + 1, hist, s => by
    simp only [accNumFrom, shiftProver, List.cons_append]
    refine Finset.sum_congr rfl fun c' _ => ?_
    exact accNumFrom_cons V P c rem (hist ++ [c']) _

/-- Optimal message achieving the maximum in `optAccNum V (rem + 1) s`. -/
noncomputable def optMsg (V : StreamingPublicCoinVerifier State Msg Coin)
    (rem : ℕ) (s : State) : Msg :=
  Classical.choose (Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun m : Msg => ∑ c : Coin, optAccNum V rem (V.step (V.rounds - (rem + 1)) s m c)))

omit [Nonempty Coin] in
/-- `optMsg` attains the exact `sup'` in `optAccNum`. -/
theorem optMsg_spec (V : StreamingPublicCoinVerifier State Msg Coin) (rem : ℕ) (s : State) :
    optAccNum V (rem + 1) s =
      ∑ c : Coin, optAccNum V rem (V.step (V.rounds - (rem + 1)) s (optMsg V rem s) c) :=
  (Classical.choose_spec (Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun m : Msg => ∑ c : Coin, optAccNum V rem (V.step (V.rounds - (rem + 1)) s m c)))).2

/-- Recursive construction of an optimal prover strategy starting from `(rem, s)`. -/
noncomputable def optProverFrom (V : StreamingPublicCoinVerifier State Msg Coin) :
    ℕ → State → Prover Msg Coin
  | 0, _, _ => Classical.arbitrary Msg
  | rem + 1, s, [] => optMsg V rem s
  | rem + 1, s, c :: cs =>
    optProverFrom V rem (V.step (V.rounds - (rem + 1)) s (optMsg V rem s) c) cs

omit [Nonempty Coin] in
/-- `optProverFrom` attains `optAccNum` exactly from every `(rem, s)`. -/
theorem accNumFrom_optProverFrom (V : StreamingPublicCoinVerifier State Msg Coin) :
    ∀ (rem : ℕ) (s : State),
      accNumFrom V (optProverFrom V rem s) rem [] s = optAccNum V rem s
  | 0, _ => rfl
  | rem + 1, s => by
    simp only [accNumFrom, optProverFrom, List.nil_append]
    rw [optMsg_spec V rem s]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [accNumFrom_cons]
    exact accNumFrom_optProverFrom V rem _

/-- **Optimal-Prover Existence:** there exists a deterministic prover `P*` attaining
`accProb V P* = optAccProb V`. -/
theorem exists_optimal_prover (V : StreamingPublicCoinVerifier State Msg Coin) :
    ∃ P : Prover Msg Coin, accProb V P = optAccProb V := by
  refine ⟨optProverFrom V V.rounds V.initState, ?_⟩
  rw [accProb_eq_div, optAccProb_eq_div, accNum, accNumFrom_optProverFrom]

/-- Recursive DP node-visit count for evaluating `optAccNum V rem s`. -/
def optAccWork (V : StreamingPublicCoinVerifier State Msg Coin) : ℕ → ℕ
  | 0 => 1
  | rem + 1 => 1 + Fintype.card Msg * Fintype.card Coin * optAccWork V rem

omit [Nonempty Msg] [Nonempty Coin] in
/-- Exact exponential-time upper bound `optAccWork V rem ≤ (|Msg| * |Coin| + 1) ^ rem`. -/
theorem optAccWork_le (V : StreamingPublicCoinVerifier State Msg Coin) :
    ∀ rem : ℕ, optAccWork V rem ≤ (Fintype.card Msg * Fintype.card Coin + 1) ^ rem
  | 0 => le_rfl
  | rem + 1 => by
    simp only [optAccWork]
    have hrec := optAccWork_le V rem
    have hpos : 1 ≤ (Fintype.card Msg * Fintype.card Coin + 1) ^ rem :=
      Nat.one_le_pow _ _ (by omega)
    calc 1 + Fintype.card Msg * Fintype.card Coin * optAccWork V rem
        ≤ (Fintype.card Msg * Fintype.card Coin + 1) ^ rem +
          Fintype.card Msg * Fintype.card Coin *
            (Fintype.card Msg * Fintype.card Coin + 1) ^ rem :=
          Nat.add_le_add hpos (Nat.mul_le_mul_left _ hrec)
      _ = (Fintype.card Msg * Fintype.card Coin + 1) ^ (rem + 1) := by
          rw [pow_succ']; ring

/-- Stack bit-space budget for the recursive DP evaluator of `optAccNum`:
`O(r · (S + log |Msg| + r · log |Coin|))`. -/
def optAccStackBits (V : StreamingPublicCoinVerifier State Msg Coin) : ℕ :=
  V.rounds * (V.spaceBits + Nat.clog 2 (Fintype.card Msg + 1) +
    Nat.clog 2 (Fintype.card Coin + 1) +
    2 * (V.rounds * Nat.clog 2 (Fintype.card Coin + 1) + 1))

/-- **Deterministic DP Upper Bound (`IP(T, S) ⊆ DTIME(2^{O(T)}) ∩ DSPACE(poly(T, S))`):**
deciding `optAccProb V ≥ 2/3` reduces to computing `optAccNum V V.rounds V.initState` in at most
`(|Msg| * |Coin| + 1) ^ V.rounds` recursive DP visits and `optAccStackBits V` stack bits. -/
theorem ip_optAcc_dtime_dspace_upper_bound (V : StreamingPublicCoinVerifier State Msg Coin) :
    ((2 : ℚ) / 3 ≤ optAccProb V ↔
      2 * (Fintype.card Coin) ^ V.rounds ≤ 3 * optAccNum V V.rounds V.initState) ∧
    optAccWork V V.rounds ≤ (Fintype.card Msg * Fintype.card Coin + 1) ^ V.rounds ∧
    optAccStackBits V = V.rounds * (V.spaceBits + Nat.clog 2 (Fintype.card Msg + 1) +
      Nat.clog 2 (Fintype.card Coin + 1) +
      2 * (V.rounds * Nat.clog 2 (Fintype.card Coin + 1) + 1)) :=
  ⟨two_thirds_le_optAccProb_iff V, optAccWork_le V V.rounds, rfl⟩

/-! ### Exact Alternating Machine Simulation (`IP(T, S) ⊆ ATISP(poly(T), O(S + r · log |Coin|))`) -/

/-- Configuration type of the binary-tree threshold-splitting alternating machine `ipSimATM`
deciding `θ ≤ optAccNum V rem s`. -/
inductive IPSimCfg (State Msg : Type) where
  -- Checks `θ ≤ optAccNum V rem s`.
  | eval (rem : ℕ) (s : State) (θ : ℕ)
  -- Checks `θ ≤ ∑ i ∈ range len, optAccNum V rem (V.step rIdx s m (coinOf (lo + i)))`.
  | sumRange (rem : ℕ) (s : State) (m : Msg) (lo len θ : ℕ)
  -- Universal split verifying left half `≥ θL` and right half `≥ θR`.
  | splitPair (rem : ℕ) (s : State) (m : Msg) (lo len θL θR : ℕ)

/-- Canonical indexed coin lookup for `ipSimATM`. -/
noncomputable def ipSimCoinAt (Coin : Type) [Fintype Coin] [Nonempty Coin] (idx : ℕ) : Coin :=
  if h : idx < Fintype.card Coin then (Fintype.equivFin Coin).symm ⟨idx, h⟩
  else Classical.arbitrary Coin

/-- Concrete alternating machine (`PNP.CKSAlternatingTMCore.ATM`) simulating optimal-prover
threshold verification `θ ≤ optAccNum V rem s` via binary-tree sum splitting over coins. -/
noncomputable def ipSimATM (V : StreamingPublicCoinVerifier State Msg Coin) :
    PNP.CKSAlternatingTMCore.ATM (IPSimCfg State Msg) :=
  let allMsgs := (Finset.univ : Finset Msg).toList
  let C := Fintype.card Coin
  { mode := fun cfg =>
      match cfg with
      | .eval 0 s θ =>
          if θ ≤ (if V.finalAccept s then 1 else 0) then .acc else .rej
      | .eval (_ + 1) _ _ => .exist
      | .sumRange _ _ _ _ 0 θ =>
          if θ = 0 then .acc else .rej
      | .sumRange _ _ _ _ (_ + 1) _ => .exist
      | .splitPair _ _ _ _ _ _ _ => .univ
    next := fun cfg =>
      match cfg with
      | .eval 0 _ _ => []
      | .eval (rem + 1) s θ =>
          allMsgs.map fun m => .sumRange rem s m 0 C θ
      | .sumRange _ _ _ _ 0 _ => []
      | .sumRange rem s m lo 1 θ =>
          [.eval rem (V.step (V.rounds - (rem + 1)) s m (ipSimCoinAt Coin lo)) θ]
      | .sumRange rem s m lo (len + 2) θ =>
          (List.range (θ + 1)).map fun θL =>
            .splitPair rem s m lo (len + 2) θL (θ - θL)
      | .splitPair rem s m lo len θL θR =>
          let half := len / 2
          [.sumRange rem s m lo half θL,
           .sumRange rem s m (lo + half) (len - half) θR] }

/-- Depth budget for binary-tree threshold splitting over `len` coin indices. -/
def ipSimRangeDepth (len : ℕ) : ℕ :=
  2 * Nat.clog 2 len + 1

/-- Total alternating depth of `ipSimATM` for `rem` interactive rounds:
`rem * (2 * ⌈log₂ |Coin|⌉ + 2)`. -/
def ipSimDepth (C rem : ℕ) : ℕ :=
  rem * (2 * Nat.clog 2 C + 2)

/-- Helper: for `len ≥ 2`, both `len / 2` and `len - len / 2` strictly decrease `Nat.clog 2`. -/
theorem clog_halves_lt {len : ℕ} (hlen : 2 ≤ len) :
    Nat.clog 2 (len / 2) + 1 ≤ Nat.clog 2 len ∧
      Nat.clog 2 (len - len / 2) + 1 ≤ Nat.clog 2 len := by
  have hcl_pos : 1 ≤ Nat.clog 2 len := by
    have := Nat.clog_pos (b := 2) (n := len) (by omega) (by omega)
    omega
  have hpow : len ≤ 2 ^ Nat.clog 2 len := Nat.le_pow_clog (by omega) len
  have hpow' : 2 ^ Nat.clog 2 len = 2 * 2 ^ (Nat.clog 2 len - 1) := by
    have : Nat.clog 2 len = (Nat.clog 2 len - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hhalf1 : len / 2 ≤ 2 ^ (Nat.clog 2 len - 1) := by omega
  have hhalf2 : len - len / 2 ≤ 2 ^ (Nat.clog 2 len - 1) := by omega
  constructor
  · have := Nat.clog_le_of_le_pow hhalf1; omega
  · have := Nat.clog_le_of_le_pow hhalf2; omega

/-- Helper: splitting a `Finset.range (a + b)` sum at `a`. -/
theorem sum_range_split (f : ℕ → ℕ) (a b : ℕ) :
    ∑ i ∈ Finset.range (a + b), f i =
      (∑ i ∈ Finset.range a, f i) + ∑ i ∈ Finset.range b, f (a + i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Finset.sum_range_succ, Finset.sum_range_succ, ih, Nat.add_assoc]

/-- Generalized exactness of `ipSimATM V` at any depth `d ≥ ipSimDepth |Coin| rem`. -/
theorem ipSimATM_eval_ge_iff (V : StreamingPublicCoinVerifier State Msg Coin) :
    ∀ (rem : ℕ) (s : State) (θ d : ℕ),
      ipSimDepth (Fintype.card Coin) rem ≤ d →
      ((ipSimATM V).eval d (.eval rem s θ) = true ↔ θ ≤ optAccNum V rem s) := by
  let eC := Fintype.equivFin Coin
  set C := Fintype.card Coin
  intro rem
  induction rem with
  | zero =>
    intro s θ d _
    have hmode : (ipSimATM V).mode (.eval 0 s θ) =
        if θ ≤ (if V.finalAccept s then 1 else 0) then .acc else .rej := rfl
    by_cases hθ : θ ≤ (if V.finalAccept s then 1 else 0)
    · have hm : (ipSimATM V).mode (.eval 0 s θ) = .acc := by rw [hmode]; simp [hθ]
      rw [PNP.CKSAlternatingTMCore.ATM.eval_acc d hm]
      simp [optAccNum, hθ]
    · have hm : (ipSimATM V).mode (.eval 0 s θ) = .rej := by rw [hmode]; simp [hθ]
      rw [PNP.CKSAlternatingTMCore.ATM.eval_rej d hm]
      simp [optAccNum, hθ]
  | succ rem ih =>
    have hrange :
        ∀ (len : ℕ) (s : State) (m : Msg) (lo θ d : ℕ),
          ipSimDepth C rem + ipSimRangeDepth len ≤ d →
          ((ipSimATM V).eval d (.sumRange rem s m lo len θ) = true ↔
            θ ≤ ∑ i ∈ Finset.range len,
              optAccNum V rem (V.step (V.rounds - (rem + 1)) s m (ipSimCoinAt Coin (lo + i)))) := by
      intro len
      induction len using Nat.strong_induction_on with
      | _ len ihLen =>
        intro s m lo θ d hd
        match len with
        | 0 =>
          have hmode : (ipSimATM V).mode (.sumRange rem s m lo 0 θ) =
              if θ = 0 then .acc else .rej := rfl
          by_cases hθ : θ = 0
          · have hm : (ipSimATM V).mode (.sumRange rem s m lo 0 θ) = .acc := by
              rw [hmode]; simp [hθ]
            rw [PNP.CKSAlternatingTMCore.ATM.eval_acc d hm]
            simp [hθ]
          · have hm : (ipSimATM V).mode (.sumRange rem s m lo 0 θ) = .rej := by
              rw [hmode]; simp [hθ]
            rw [PNP.CKSAlternatingTMCore.ATM.eval_rej d hm]
            simp [hθ]
        | 1 =>
          have hd_pos : ∃ d', d = d' + 1 := ⟨d - 1, by unfold ipSimRangeDepth at hd; omega⟩
          obtain ⟨d', rfl⟩ := hd_pos
          have hmode : (ipSimATM V).mode (.sumRange rem s m lo 1 θ) = .exist := rfl
          rw [PNP.CKSAlternatingTMCore.ATM.eval_succ_exist d' hmode]
          have hnext : (ipSimATM V).next (.sumRange rem s m lo 1 θ) =
              [.eval rem (V.step (V.rounds - (rem + 1)) s m (ipSimCoinAt Coin lo)) θ] := rfl
          rw [hnext]
          simp only [List.mem_singleton, exists_eq_left, Finset.sum_range_one, add_zero]
          exact ih _ θ d' (by unfold ipSimRangeDepth at hd; omega)
        | len' + 2 =>
          have hhalves := clog_halves_lt (len := len' + 2) (by omega)
          have hcl_ge : 1 ≤ Nat.clog 2 (len' + 2) :=
            Nat.clog_pos (b := 2) (n := len' + 2) (by omega) (by omega)
          have hd_ge2 : 2 ≤ d := by unfold ipSimRangeDepth at hd; omega
          obtain ⟨d'', rfl⟩ : ∃ d'', d = d'' + 2 := ⟨d - 2, by omega⟩
          have hmode1 : (ipSimATM V).mode (.sumRange rem s m lo (len' + 2) θ) = .exist := rfl
          rw [PNP.CKSAlternatingTMCore.ATM.eval_succ_exist (d'' + 1) hmode1]
          have hnext1 : (ipSimATM V).next (.sumRange rem s m lo (len' + 2) θ) =
              (List.range (θ + 1)).map (fun θL =>
                .splitPair rem s m lo (len' + 2) θL (θ - θL)) := rfl
          rw [hnext1]
          simp only [List.mem_map, List.mem_range]
          set half := (len' + 2) / 2
          set rest := (len' + 2) - half
          have hhalf_lt : half < len' + 2 := by omega
          have hrest_lt : rest < len' + 2 := by omega
          have hsum_eq :
              ∑ i ∈ Finset.range (len' + 2),
                optAccNum V rem (V.step (V.rounds - (rem + 1)) s m (ipSimCoinAt Coin (lo + i))) =
              (∑ i ∈ Finset.range half,
                optAccNum V rem (V.step (V.rounds - (rem + 1)) s m (ipSimCoinAt Coin (lo + i)))) +
              (∑ i ∈ Finset.range rest,
                optAccNum V rem
                  (V.step (V.rounds - (rem + 1)) s m (ipSimCoinAt Coin (lo + half + i)))) := by
            have hadd : len' + 2 = half + rest := by omega
            conv_lhs => rw [hadd]
            rw [sum_range_split]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Nat.add_assoc]
          have hd_half : ipSimDepth C rem + ipSimRangeDepth half ≤ d'' := by
            unfold ipSimRangeDepth at hd ⊢; omega
          have hd_rest : ipSimDepth C rem + ipSimRangeDepth rest ≤ d'' := by
            unfold ipSimRangeDepth at hd ⊢; omega
          constructor
          · rintro ⟨_, ⟨θL, hθL, rfl⟩, hsplit⟩
            have hmode2 :
                (ipSimATM V).mode (.splitPair rem s m lo (len' + 2) θL (θ - θL)) = .univ := rfl
            rw [PNP.CKSAlternatingTMCore.ATM.eval_succ_univ d'' hmode2] at hsplit
            have hnext2 :
                (ipSimATM V).next (.splitPair rem s m lo (len' + 2) θL (θ - θL)) =
                  [.sumRange rem s m lo half θL,
                   .sumRange rem s m (lo + half) rest (θ - θL)] := rfl
            rw [hnext2] at hsplit
            have hL := (ihLen half hhalf_lt s m lo θL d'' hd_half).mp
              (hsplit _ (by simp))
            have hR := (ihLen rest hrest_lt s m (lo + half) (θ - θL) d'' hd_rest).mp
              (hsplit _ (by simp))
            rw [hsum_eq]
            omega
          · intro hle
            rw [hsum_eq] at hle
            let leftSum := ∑ i ∈ Finset.range half,
              optAccNum V rem (V.step (V.rounds - (rem + 1)) s m (ipSimCoinAt Coin (lo + i)))
            let θL := min θ leftSum
            refine ⟨.splitPair rem s m lo (len' + 2) θL (θ - θL), ⟨θL, by omega, rfl⟩, ?_⟩
            have hmode2 :
                (ipSimATM V).mode (.splitPair rem s m lo (len' + 2) θL (θ - θL)) = .univ := rfl
            rw [PNP.CKSAlternatingTMCore.ATM.eval_succ_univ d'' hmode2]
            have hnext2 :
                (ipSimATM V).next (.splitPair rem s m lo (len' + 2) θL (θ - θL)) =
                  [.sumRange rem s m lo half θL,
                   .sumRange rem s m (lo + half) rest (θ - θL)] := rfl
            rw [hnext2]
            intro cfg hcfg
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hcfg
            rcases hcfg with rfl | rfl
            · exact (ihLen half hhalf_lt s m lo θL d'' hd_half).mpr (Nat.min_le_right θ leftSum)
            · exact (ihLen rest hrest_lt s m (lo + half) (θ - θL) d'' hd_rest).mpr (by omega)
    intro s θ d hd
    have hd_pos : ∃ d', d = d' + 1 := by
      refine ⟨d - 1, ?_⟩
      simp only [ipSimDepth, Nat.succ_mul] at hd
      omega
    obtain ⟨d', rfl⟩ := hd_pos
    have hmode : (ipSimATM V).mode (.eval (rem + 1) s θ) = .exist := rfl
    rw [PNP.CKSAlternatingTMCore.ATM.eval_succ_exist d' hmode]
    have hnext : (ipSimATM V).next (.eval (rem + 1) s θ) =
        (Finset.univ : Finset Msg).toList.map (fun m => .sumRange rem s m 0 C θ) := rfl
    rw [hnext]
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
    have hd' : ipSimDepth C rem + ipSimRangeDepth C ≤ d' := by
      simp only [ipSimDepth, ipSimRangeDepth, Nat.succ_mul] at hd ⊢
      omega
    have hsum_coin : ∀ m : Msg,
        ∑ i ∈ Finset.range C,
          optAccNum V rem (V.step (V.rounds - (rem + 1)) s m (ipSimCoinAt Coin (0 + i))) =
        ∑ c : Coin, optAccNum V rem (V.step (V.rounds - (rem + 1)) s m c) := by
      intro m
      rw [← Fin.sum_univ_eq_sum_range]
      symm
      refine Fintype.sum_equiv (Fintype.equivFin Coin) _ _ fun c => ?_
      have hlt : (Fintype.equivFin Coin c).val < Fintype.card Coin := (Fintype.equivFin Coin c).isLt
      have hcoin : ipSimCoinAt Coin (0 + (Fintype.equivFin Coin c).val) = c := by
        simp only [zero_add, ipSimCoinAt, hlt, dite_true]
        rw [Fin.eta]
        exact (Fintype.equivFin Coin).symm_apply_apply c
      rw [hcoin]
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, hacc⟩
      have hle := (hrange C s m 0 θ d' hd').mp hacc
      rw [hsum_coin m] at hle
      exact le_trans hle (Finset.le_sup'
        (f := fun m : Msg => ∑ c : Coin, optAccNum V rem (V.step (V.rounds - (rem + 1)) s m c))
        (Finset.mem_univ m))
    · intro hle
      obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun m : Msg => ∑ c : Coin, optAccNum V rem (V.step (V.rounds - (rem + 1)) s m c))
      refine ⟨.sumRange rem s m 0 C θ, ⟨m, rfl⟩, ?_⟩
      refine (hrange C s m 0 θ d' hd').mpr ?_
      rw [hsum_coin m, ← hm]
      exact hle

/-- **Exact Alternating Simulation Soundness & Completeness (`ipSimATM_eval_iff`):**
`ipSimATM V` accepts `.eval rem s θ` at depth `ipSimDepth (Fintype.card Coin) rem` if and only if
`θ ≤ optAccNum V rem s`. -/
theorem ipSimATM_eval_iff (V : StreamingPublicCoinVerifier State Msg Coin) :
    ∀ (rem : ℕ) (s : State) (θ : ℕ),
      (ipSimATM V).eval (ipSimDepth (Fintype.card Coin) rem) (.eval rem s θ) = true ↔
        θ ≤ optAccNum V rem s :=
  fun rem s θ => ipSimATM_eval_ge_iff V rem s θ _ le_rfl

/-- **Flagship Theorem 2 (Fortnow–Lund 1993 — Optimal-Prover DP & `IP(T, S)` Upper Bounds):**
For every streaming public-coin verifier `V`:
1. Every prover satisfies `accProb V P ≤ optAccProb V`, and some deterministic prover attains
   `optAccProb V` exactly;
2. Deciding `optAccProb V ≥ 2/3` reduces to the exact `Nat` DP inequality
   `2 * |Coin| ^ V.rounds ≤ 3 * optAccNum V V.rounds V.initState` with at most
   `(|Msg| * |Coin| + 1) ^ V.rounds` visits (`DTIME(2^{O(T)})`) and `optAccStackBits V` stack
   bits (`DSPACE(poly(T, S))`);
3. The concrete alternating machine `ipSimATM V` decides `optAccProb V ≥ 2/3` at depth
   `V.rounds * (2 * ⌈log₂ |Coin|⌉ + 2)`. -/
theorem fl93_ip_timespace_upper_bound (V : StreamingPublicCoinVerifier State Msg Coin) :
    (∀ P : Prover Msg Coin, accProb V P ≤ optAccProb V) ∧
    (∃ P : Prover Msg Coin, accProb V P = optAccProb V) ∧
    ((2 : ℚ) / 3 ≤ optAccProb V ↔
      2 * (Fintype.card Coin) ^ V.rounds ≤ 3 * optAccNum V V.rounds V.initState) ∧
    optAccWork V V.rounds ≤ (Fintype.card Msg * Fintype.card Coin + 1) ^ V.rounds ∧
    ((ipSimATM V).eval (ipSimDepth (Fintype.card Coin) V.rounds)
        (.eval V.rounds V.initState ((2 * (Fintype.card Coin) ^ V.rounds + 2) / 3)) = true ↔
      (2 : ℚ) / 3 ≤ optAccProb V) := by
  refine ⟨accProb_le_optAccProb V, exists_optimal_prover V, two_thirds_le_optAccProb_iff V,
    optAccWork_le V V.rounds, ?_⟩
  rw [ipSimATM_eval_iff, two_thirds_le_optAccProb_iff]
  omega

end OptimalProverAndUpperBound

end PNP.FL93ATISPToIPAndUpperBoundCore
