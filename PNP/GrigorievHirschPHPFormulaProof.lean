/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AlgebraicEquationalFregeCore
import PNP.RazborovPCPHPLowerBound

/-!
# Extension-Free Polynomial-Size `AlgFrege` Refutations of `PHP_n` Over Characteristic-Zero Fields

This module formalizes the Grigoriev–Hirsch (*Theoretical Computer Science* 303(1):83–102, 2003)
polynomial-size extension-free algebraic formula proof of the Pigeonhole Principle `phpCNF n` over
every characteristic-zero field `[Field F] [CharZero F]`, and combines it with Razborov's `2 ^ n`
monomial-size Polynomial Calculus lower bound (`PNP.RazborovPCPHPLowerBound`) to establish strict
exponential dominance `PC_F ⊊_p AlgFrege_F`.

## Main Results

1. **Extension-Free Prefix-Unique Indicators (`prefNot`, `yAlg`):**
   - For each pigeon `i < n + 1` and hole `j < n`, defines the depth-`3`, `O(n)`-size algebraic
     formula `y_{i, j} := x_{i, j} · ∏_{k < j} (1 - x_{i, k})` directly inside `AlgFormula F`
     without introducing extension variables.
   - Derives `y_{i, j}^2 = y_{i, j}`, pairwise hole exclusion `y_{i₁, j} · y_{i₂, j} = 0` for
     `i₁ ≠ i₂`, idempotency `Y_j^2 = Y_j` of hole sums `Y_j := ∑_i y_{i, j}`, and telescoping
     pigeon totality `∑_{j < n} y_{i, j} = 1`, yielding `∑_{j < n} Y_j = n + 1`.
2. **Polynomial-Size Cardinality Annihilator & `CharZero` Contradiction:**
   - By induction on `k ≤ n`, derives `∏_{s=0}^k (∑_{j < k} Y_j - s) = 0` from `Y_j^2 = Y_j`
     via idempotent case splitting `(1 - Y_k) + Y_k = 1`, culminating in `(n + 1)! · 1 = 0` and
     `grigoriev_hirsch_php_poly_algFrege` (`π.size ≤ C * (n + 2) ^ K`).
3. **Strict Characteristic-Zero Separation (`pc_strictly_p_dominated_by_algFrege_charZero`):**
   - Compiles `AlgebraicProofCore.PCProof` lines into `PolynomialCalculusPHP.PCProof` preserving
     monomial count (`algCorePC_to_phpPC_monomial`), establishing `PC_F ⊊_p AlgFrege_F` for both
     `PNP.AlgebraicProofCore.pcCNFSystem F` and `PNP.PolynomialCalculusPHP.pcCNFSystem F` over
     every `[Field F] [CharZero F]`.

## References and Attribution

Our algebraic equational framework builds on `PNP.AlgebraicEquationalFregeDefs` and
`PNP.AlgebraicEquationalFregeCore`, and pairs with the arbitrary-field monomial Polynomial Calculus
lower bound in `PNP.RazborovPCPHPLowerBound` (alongside external Lean 4 algebraic proof-complexity
priors in `cslib-community/cslib-frontier` and `open-goat/pequalnp-proofs`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.GrigorievHirschPHPFormulaProof

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.BussFregePHP (PSimulates cnfSize cnfSize_phpCNF_le)
open PNP.AlgebraicEquationalFrege
open PNP.AlgebraicProofSimulations (mvToSparsePoly evalHom_mvToSparsePoly evalHom_clauseToCircuit_mv)

/-! ## Section 1: Algebraic List Combinators and Ring Identity Helpers -/

private theorem n2_pow {n a b : Nat} (h : a ≤ b) : (n + 2) ^ a ≤ (n + 2) ^ b :=
  Nat.pow_le_pow_right (by omega) h

private theorem n2_1pow (n k : Nat) : 1 ≤ (n + 2) ^ k := Nat.one_le_pow k _ (by omega)

private theorem n2_2pow (n k : Nat) : 2 ^ k ≤ (n + 2) ^ k := Nat.pow_le_pow_left (by omega) k

private theorem n2_self_sq (n : Nat) : n + 2 ≤ (n + 2) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _

private theorem nat_5n4_le_6sq (n : Nat) : (n + 1) * (5 * n + 4) + 1 ≤ 6 * (n + 2) ^ 2 := by
  have := Nat.mul_le_mul (by omega : n + 1 ≤ n + 2) (by omega : 5 * n + 4 ≤ 5 * (n + 2))
  have : (n + 2) * (5 * (n + 2)) = 5 * (n + 2) ^ 2 := by ring
  have := n2_1pow n 2; omega

private theorem nat_n5n4_le_6sq (n : Nat) : n * (5 * n + 4) + 1 ≤ 6 * (n + 2) ^ 2 :=
  le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1) (nat_5n4_le_6sq n)

private def _root_.PNP.AlgebraicEquationalFrege.AFRes.cast {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgFormula R n)} {b₀ : AlgFregeBuilder R axioms}
    {f₁ f₂ g₁ g₂ : AlgFormula R n} {B : Nat} (r : AFRes b₀ f₁ g₁ B)
    (hf : f₁ = f₂) (hg : g₁ = g₂) : AFRes b₀ f₂ g₂ B :=
  ⟨r.b, r.idx, r.pref, r.size_le, hf ▸ hg ▸ r.hasEq⟩

private def afFinishProof {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    {B : Nat} (r : AFRes (AlgFregeBuilder.empty R axioms) (.const 1) (.const 0) B) :
    { π : AlgFregeProof R axioms // π.size ≤ B + 20 } :=
  let rRefl := afRefl r.b (.const 0)
  let rFin := afTrans rRefl.b (r.hasEq.mono rRefl.pref) rRefl.hasEq
  have hlast : rFin.idx = rFin.b.lines.length - 1 := by
    dsimp only [rFin, afTrans, afPushLine]
    simp [List.length_append]
  let π := rFin.toProof hlast
  ⟨π, by
    dsimp only [π, AlgFregeProof.size]
    have h0 : (AlgFregeBuilder.empty R axioms).size = 0 := by
      simp [AlgFregeBuilder.size, AlgFregeBuilder.empty]
    have hc0 : (AlgFormula.const (0 : R) : AlgFormula R n).size = 1 := rfl
    have hc1 : (AlgFormula.const (1 : R) : AlgFormula R n).size = 1 := rfl
    have h1 := r.size_le
    have h2 := rRefl.size_le
    have h3 := rFin.size_le
    change rFin.b.size + 1 ≤ B + 20
    omega⟩

private def afMulSwapMid {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (a c d e : AlgFormula R n) :
    AFRes b ((a.mul c).mul (d.mul e)) ((a.mul d).mul (c.mul e))
      (40 * (a.size + c.size + d.size + e.size) + 200) :=
  ((((afMulAssoc b a c (d.mul e)).thenTransP fun b1 _ =>
    afCongrMulP (afRefl b1 a) (fun b2 _ => afMulComm b2 c (d.mul e))).thenTransP fun b1 _ =>
    afCongrMulP (afRefl b1 a) (fun b2 _ => afMulAssoc b2 d e c)).thenTransP fun b1 _ =>
    afCongrMulP (afRefl b1 a) (fun b2 _ =>
      afCongrMulP (afRefl b2 d) (fun b3 _ => afMulComm b3 e c))).thenTransP
    (fun b1 _ => afSymmM (afMulAssoc b1 a d (c.mul e))) |>.weaken (by simp only [AlgFormula.size]; omega)

private def afAddSwapMid {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (a c d e : AlgFormula R n) :
    AFRes b ((a.add c).add (d.add e)) ((a.add d).add (c.add e))
      (40 * (a.size + c.size + d.size + e.size) + 200) :=
  ((((afAddAssoc b a c (d.add e)).thenTransP fun b1 _ =>
    afCongrAddP (afRefl b1 a) (fun b2 _ => afAddComm b2 c (d.add e))).thenTransP fun b1 _ =>
    afCongrAddP (afRefl b1 a) (fun b2 _ => afAddAssoc b2 d e c)).thenTransP fun b1 _ =>
    afCongrAddP (afRefl b1 a) (fun b2 _ =>
      afCongrAddP (afRefl b2 d) (fun b3 _ => afAddComm b3 e c))).thenTransP
    (fun b1 _ => afSymmM (afAddAssoc b1 a d (c.add e))) |>.weaken (by simp only [AlgFormula.size]; omega)

private def afSqAddExpand {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (a s : AlgFormula R n) :
    AFRes b ((a.add s).mul (a.add s))
      (((a.mul a).add (s.mul s)).add ((a.mul s).add (a.mul s)))
      (600 * (a.size + s.size) + 2400) :=
  (((((((((afLeftDistrib b (a.add s) a s).thenTransP fun b1 _ =>
    afCongrAddP (afRightDistrib b1 a s a) (fun b2 _ => afRightDistrib b2 a s s)).thenTransP fun b1 _ =>
    afAddSwapMid b1 (a.mul a) (s.mul a) (a.mul s) (s.mul s)).thenTransP fun b1 _ =>
    afCongrAddP (afRefl b1 ((a.mul a).add (a.mul s)))
      (fun b2 _ => afCongrAddP (afMulComm b2 s a) (fun b3 _ => afRefl b3 (s.mul s)))).thenTransP fun b1 _ =>
    afAddSwapMid b1 (a.mul a) (a.mul s) (a.mul s) (s.mul s)).thenTransP fun b1 _ =>
    afAddAssoc b1 (a.mul a) (a.mul s) ((a.mul s).add (s.mul s))).thenTransP fun b1 _ =>
    afCongrAddP (afRefl b1 (a.mul a))
      (fun b2 _ => afSymmM (afAddAssoc b2 (a.mul s) (a.mul s) (s.mul s)))).thenTransP fun b1 _ =>
    afCongrAddP (afRefl b1 (a.mul a))
      (fun b2 _ => afAddComm b2 ((a.mul s).add (a.mul s)) (s.mul s))).thenTransP fun b1 _ =>
    afSymmM (afAddAssoc b1 (a.mul a) (s.mul s) ((a.mul s).add (a.mul s)))).weaken (by
    simp only [AlgFormula.size]; omega)

private def afAddSelfZero {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {i : Nat} {f : AlgFormula R n} (hf : b.HasEq i f (.const 0)) :
    AFRes b (f.add f) (.const 0) (10 * f.size + 40) :=
  let r1 := afCongrAdd b hf hf
  let r2 := (r1.thenTransP fun b1 _ => afConstAdd b1 (0 : R) (0 : R)).cast rfl (by simp)
  r2.weaken (by
    have h0 : ((AlgFormula.const (0 : R) : AlgFormula R n).add (.const 0)).size = 3 := rfl
    have hc : (AlgFormula.const ((0 : R) + 0) : AlgFormula R n).size = 1 := rfl
    have hc0 : (AlgFormula.const (0 : R) : AlgFormula R n).size = 1 := rfl
    simp only [AlgFormula.size] at *; omega)

private def afSumListZeroIdx {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) : ∀ (fs : List (AlgFormula R n)),
      (∀ p (hp : p < fs.length), Σ' i, b.HasEq i (fs[p]'hp) (.const 0)) →
      AFRes b (AlgFormula.sumList R fs) (.const 0)
        (5 * ((fs.map AlgFormula.size).sum + 2) * (fs.length + 2) + 10)
  | [], _ => (afRefl b (.const 0)).weaken (by simp [AlgFormula.size])
  | f :: rest, hz =>
      let h_f := hz 0 (by simp)
      let r1 := afSumListZeroIdx b rest (fun p hp => hz (p + 1) (by simp; exact hp))
      let r2 := afIdealAdd r1.b (h_f.2.mono r1.pref) r1.hasEq
      { b := r2.b, idx := r2.idx, pref := r1.pref.trans r2.pref,
        size_le := by
          have s1 := r1.size_le
          have s2 := r2.size_le
          have hs : (AlgFormula.sumList R rest).size =
              (rest.map AlgFormula.size).sum + rest.length + 1 :=
            AlgFormula.size_sumList rest
          have hf : 1 ≤ f.size := AlgFormula.size_pos f
          have hl : rest.length ≤ f.size * rest.length := by
            simpa using Nat.mul_le_mul_right rest.length hf
          have hlen_sum : rest.length ≤ (rest.map AlgFormula.size).sum := by
            clear * -
            induction rest with
            | nil => simp
            | cons x xs ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; have := x.one_le_size; omega
          have hexp :
              5 * (f.size + (rest.map AlgFormula.size).sum + 2) * (rest.length + 1 + 2) =
              5 * ((rest.map AlgFormula.size).sum + 2) * (rest.length + 2) +
                5 * ((rest.map AlgFormula.size).sum + 2) + 5 * (f.size * rest.length) + 15 * f.size := by
            simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
          simp only [List.map_cons, List.sum_cons, List.length_cons, List.getElem_cons_zero] at s1 s2 ⊢
          omega
        hasEq := r2.hasEq }

private def afSumListAppend {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) : ∀ (xs ys : List (AlgFormula R n)),
      AFRes b ((AlgFormula.sumList R xs).add (AlgFormula.sumList R ys))
        (AlgFormula.sumList R (xs ++ ys))
        (40 * (xs.length + 1) *
          ((xs.map AlgFormula.size).sum + (ys.map AlgFormula.size).sum + xs.length + ys.length + 3) + 20)
  | [], ys => (afZeroAdd b (AlgFormula.sumList R ys)).weaken (by
      have hs := AlgFormula.size_sumList ys
      simp only [List.nil_append, List.map_nil, List.sum_nil, List.length_nil]; omega)
  | x :: xs, ys =>
      let r1 := afAddAssoc b x (AlgFormula.sumList R xs) (AlgFormula.sumList R ys)
      let r2 := r1.thenTransP fun b1 _ =>
        afCongrAddP (afRefl b1 x) (fun b2 _ => afSumListAppend b2 xs ys)
      r2.weaken (by
        have hs1 := AlgFormula.size_sumList xs
        have hs2 := AlgFormula.size_sumList ys
        have hs12 := AlgFormula.size_sumList (xs ++ ys)
        have hx1 : 1 ≤ x.size := x.one_le_size
        have hsum_le : (xs.map AlgFormula.size).sum + (ys.map AlgFormula.size).sum ≥ xs.length + ys.length := by
          clear * -
          have aux : ∀ l : List (AlgFormula R n), l.length ≤ (l.map AlgFormula.size).sum := by
            intro l; induction l with | nil => simp | cons a as ih =>
              simp only [List.length_cons, List.map_cons, List.sum_cons]; have := a.one_le_size; omega
          have := aux xs; have := aux ys; omega
        have hex :
            40 * (xs.length + 1 + 1) *
              (x.size + (xs.map AlgFormula.size).sum + (ys.map AlgFormula.size).sum +
                (xs.length + 1) + ys.length + 3) =
            40 * (xs.length + 1) *
              ((xs.map AlgFormula.size).sum + (ys.map AlgFormula.size).sum + xs.length + ys.length + 3) +
              40 * ((xs.map AlgFormula.size).sum + (ys.map AlgFormula.size).sum + xs.length + ys.length + 3) +
              40 * (xs.length + 2) * (x.size + 1) := by ring
        simp only [List.length_cons, List.map_cons, List.sum_cons,
          AlgFormula.size, List.length_append, List.map_append, List.sum_append] at *
        rw [hex]
        have h40s : (xs.map AlgFormula.size).sum + (ys.map AlgFormula.size).sum +
            xs.length + ys.length + 3 ≤
            40 * ((xs.map AlgFormula.size).sum + (ys.map AlgFormula.size).sum +
              xs.length + ys.length + 3) := by omega
        have h40x : 80 * (x.size + 1) ≤ 40 * (xs.length + 2) * (x.size + 1) := by
          have : 80 ≤ 40 * (xs.length + 2) := by omega
          exact Nat.mul_le_mul_right (x.size + 1) this
        omega)

private def afProdListAppend {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) : ∀ (xs ys : List (AlgFormula R n)),
      AFRes b ((AlgFormula.prodList R xs).mul (AlgFormula.prodList R ys))
        (AlgFormula.prodList R (xs ++ ys))
        (40 * (xs.length + 1) *
          ((xs.map AlgFormula.size).sum + (ys.map AlgFormula.size).sum + xs.length + ys.length + 3) + 20)
  | [], ys => (afOneMul b (AlgFormula.prodList R ys)).weaken (by
      have hs := AlgFormula.size_prodList ys
      simp only [List.nil_append, List.map_nil, List.sum_nil, List.length_nil]; omega)
  | x :: xs, ys =>
      let r1 := afMulAssoc b x (AlgFormula.prodList R xs) (AlgFormula.prodList R ys)
      let r2 := r1.thenTransP fun b1 _ =>
        afCongrMulP (afRefl b1 x) (fun b2 _ => afProdListAppend b2 xs ys)
      r2.weaken (by
        have hs1 := AlgFormula.size_prodList xs
        have hs2 := AlgFormula.size_prodList ys
        have hs12 := AlgFormula.size_prodList (xs ++ ys)
        have hx1 : 1 ≤ x.size := x.one_le_size
        have hex :
            40 * (xs.length + 1 + 1) *
              (x.size + (xs.map AlgFormula.size).sum + (ys.map AlgFormula.size).sum +
                (xs.length + 1) + ys.length + 3) =
            40 * (xs.length + 1) *
              ((xs.map AlgFormula.size).sum + (ys.map AlgFormula.size).sum + xs.length + ys.length + 3) +
              40 * ((xs.map AlgFormula.size).sum + (ys.map AlgFormula.size).sum + xs.length + ys.length + 3) +
              40 * (xs.length + 2) * (x.size + 1) := by ring
        simp only [List.length_cons, List.map_cons, List.sum_cons,
          AlgFormula.size, List.length_append, List.map_append, List.sum_append] at *
        rw [hex]
        have h40x : 80 * (x.size + 1) ≤ 40 * (xs.length + 2) * (x.size + 1) := by
          have : 80 ≤ 40 * (xs.length + 2) := by omega
          exact Nat.mul_le_mul_right (x.size + 1) this
        omega)

private theorem sum_map_sumList_le {R : Type} [Zero R] {n : Nat}
    (xss : List (List (AlgFormula R n))) :
    ((xss.map (AlgFormula.sumList R)).map AlgFormula.size).sum ≤
      (xss.flatten.map AlgFormula.size).sum + xss.flatten.length + xss.length := by
  induction xss with
  | nil => simp
  | cons xs xss ih =>
      have hs := AlgFormula.size_sumList xs
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append, List.sum_append,
        List.length_append, List.length_cons] at *
      omega

private theorem flatten_bound_step (Wt dx s_xs s_xssf s_xs_f s_map s_add len_xs app_term : Nat)
    (hWt_def : 2 ≤ Wt) (hdx_def : 1 ≤ dx)
    (hx_dx : len_xs + 1 ≤ dx)
    (h_s_xs : s_xs ≤ dx) (h_s_xssf : s_xssf ≤ Wt) (h_s_map : s_map ≤ 2 * Wt) (h_s_xs_f : s_xs_f ≤ dx + Wt)
    (h_s_add : s_add = s_xs + s_map + 1) (h_app_le : app_term ≤ Wt + dx) :
    2 * s_xs + 1 + 100 * Wt ^ 3 + s_xs + s_map + s_xs + s_xssf + 3 +
        (40 * (len_xs + 1) * app_term + 20) + s_add + s_xs_f + 1 ≤
      100 * (Wt + dx) ^ 3 := by
  have h40 := Nat.mul_le_mul (Nat.mul_le_mul_left 40 hx_dx) h_app_le
  have ha : dx * Wt ≤ Wt ^ 2 * dx := by
    rw [sq, Nat.mul_comm dx Wt]; exact Nat.mul_le_mul_right dx (Nat.le_mul_of_pos_left Wt (by omega))
  have hb : dx * dx ≤ Wt * dx ^ 2 := by
    rw [sq]; simpa [one_mul] using Nat.mul_le_mul_right (dx * dx) (by omega : 1 ≤ Wt)
  have hc : Wt ≤ Wt ^ 2 * dx := by
    rw [sq, Nat.mul_assoc]; exact Nat.le_mul_of_pos_right Wt (Nat.mul_pos (by omega) (by omega))
  have hd : dx ≤ dx ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) dx
  have he : 1 ≤ Wt ^ 2 * dx := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have h1 : 100 * (Wt + dx) ^ 3 = 100 * Wt ^ 3 + 300 * (Wt ^ 2 * dx) + 300 * (Wt * dx ^ 2) + 100 * dx ^ 3 := by ring
  have h2 : 40 * dx * (Wt + dx) = 40 * (dx * Wt) + 40 * (dx * dx) := by ring
  omega

private def afSumListFlatten_cons {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (xs : List (AlgFormula R n)) (xss : List (List (AlgFormula R n)))
    (hIH : ∀ b1 : AlgFregeBuilder R axioms,
      AFRes b1 (AlgFormula.sumList R (xss.map (AlgFormula.sumList R))) (AlgFormula.sumList R xss.flatten)
        (100 * ((xss.flatten.map AlgFormula.size).sum + xss.flatten.length + xss.length + 2) ^ 3)) :
    AFRes b (AlgFormula.sumList R ((xs :: xss).map (AlgFormula.sumList R)))
      (AlgFormula.sumList R (xs :: xss).flatten)
      (100 * (((xs :: xss).flatten.map AlgFormula.size).sum +
        (xs :: xss).flatten.length + (xs :: xss).length + 2) ^ 3) :=
  let r1 := afCongrAddP (afRefl b (AlgFormula.sumList R xs)) (fun b1 _ => hIH b1)
  let r2 := r1.thenTransP fun b1 _ => afSumListAppend b1 xs xss.flatten
  r2.weaken (by
    have hsx := AlgFormula.size_sumList xs
    have hsf := AlgFormula.size_sumList xss.flatten
    have hsx_f := AlgFormula.size_sumList (xs ++ xss.flatten)
    have hsm := AlgFormula.size_sumList (xss.map (AlgFormula.sumList R))
    have hsum_m := sum_map_sumList_le xss
    have hlen_m : (xss.map (AlgFormula.sumList R)).length = xss.length := List.length_map _
    let Wt := (xss.flatten.map AlgFormula.size).sum + xss.flatten.length + xss.length + 2
    let dx := (xs.map AlgFormula.size).sum + xs.length + 1
    have hWh_eq : ((xs ++ xss.flatten).map AlgFormula.size).sum + (xs ++ xss.flatten).length +
        (xss.length + 1) + 2 = Wt + dx := by
      dsimp only [Wt, dx]
      simp only [List.map_append, List.sum_append, List.length_append]; omega
    have hbd := flatten_bound_step Wt dx
      (AlgFormula.sumList R xs).size (AlgFormula.sumList R xss.flatten).size
      (AlgFormula.sumList R (xs ++ xss.flatten)).size
      (AlgFormula.sumList R (xss.map (AlgFormula.sumList R))).size
      ((AlgFormula.sumList R xs).add (AlgFormula.sumList R (xss.map (AlgFormula.sumList R)))).size
      xs.length
      ((xs.map AlgFormula.size).sum + (xss.flatten.map AlgFormula.size).sum +
        xs.length + xss.flatten.length + 3)
      (by dsimp only [Wt]; omega) (by dsimp only [dx]; omega)
      (by dsimp only [dx]; omega) (by dsimp only [dx]; omega)
      (by dsimp only [Wt]; omega)
      (by dsimp only [Wt]; omega)
      (by dsimp only [Wt, dx]; simp only [List.map_append, List.sum_append, List.length_append] at hsx_f; omega)
      (by simp [AlgFormula.size])
      (by dsimp only [Wt, dx]; omega)
    simp only [List.flatten_cons, List.map_cons, List.length_cons]
    rw [hWh_eq]
    dsimp only [Wt] at hbd
    exact le_trans (le_of_eq (by ring)) (le_trans hbd (le_of_eq (by ring))))

private def afSumListFlatten {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) : ∀ (xss : List (List (AlgFormula R n))),
      AFRes b (AlgFormula.sumList R (xss.map (AlgFormula.sumList R)))
        (AlgFormula.sumList R xss.flatten)
        (100 * ((xss.flatten.map AlgFormula.size).sum + xss.flatten.length + xss.length + 2) ^ 3)
  | [] => (afRefl b (.const 0)).weaken (by simp [AlgFormula.size])
  | xs :: xss => afSumListFlatten_cons b xs xss (fun b1 => afSumListFlatten b1 xss)

private def afSumListConstOne {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) : ∀ (k : Nat),
      AFRes b (AlgFormula.sumList R (List.replicate k (.const 1))) (.const (k : R))
        (40 * (k + 1) ^ 2)
  | 0 => ((afRefl b (.const 0)).cast rfl (by simp)).weaken (by simp [AlgFormula.size])
  | k + 1 =>
      let r1 := afCongrAddP (afRefl b (.const 1)) (fun b1 _ => afSumListConstOne b1 k)
      let r2 := r1.thenTransP fun b1 _ => afConstAdd b1 (1 : R) (k : R)
      have heq : (1 : R) + (k : R) = ((k + 1 : Nat) : R) := by rw [Nat.cast_add, Nat.cast_one, add_comm]
      (r2.cast (by simp [List.replicate_succ, AlgFormula.sumList]) (by rw [heq])).weaken (by
        have hs := AlgFormula.size_sumList (List.replicate k (AlgFormula.const (1 : R) : AlgFormula R n))
        have hlen : (List.replicate k (AlgFormula.const (1 : R) : AlgFormula R n)).length = k :=
          List.length_replicate
        have hsum : ((List.replicate k (AlgFormula.const (1 : R) : AlgFormula R n)).map
            AlgFormula.size).sum = k := by simp [AlgFormula.size]
        have hc1 : (AlgFormula.const (1 : R) : AlgFormula R n).size = 1 := rfl
        have hc_add : ((AlgFormula.const (1 : R) : AlgFormula R n).add (.const (k : R))).size = 3 := rfl
        have hc_k : (AlgFormula.const (k : R) : AlgFormula R n).size = 1 := rfl
        have hc_k1 : (AlgFormula.const ((k + 1 : Nat) : R) : AlgFormula R n).size = 1 := rfl
        have hex : 40 * (k + 1 + 1) ^ 2 = 40 * (k + 1) ^ 2 + 80 * k + 120 := by ring
        simp only [AlgFormula.size] at *
        rw [hex]; omega)

private def afEvalConstProd {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (cs : List R) :
    AFRes b (AlgFormula.prodList R (cs.map AlgFormula.const)) (.const cs.prod)
      (20 * (cs.length + 1) ^ 2) :=
  match cs with
  | [] => (afRefl b (.const 1)).weaken (by simp [AlgFormula.size])
  | c :: cs' =>
      let r1 := afCongrMulP (afRefl b (.const c)) (fun b1 _ => afEvalConstProd b1 cs')
      let r2 := r1.thenTransP fun b1 _ => afConstMul b1 c cs'.prod
      r2.weaken (by
        have hs := AlgFormula.size_prodList (cs'.map (AlgFormula.const : R → AlgFormula R n))
        have hlen : (cs'.map (AlgFormula.const : R → AlgFormula R n)).length = cs'.length := List.length_map _
        have hsum : ((cs'.map (AlgFormula.const : R → AlgFormula R n)).map AlgFormula.size).sum =
            cs'.length := by
          clear * -
          induction cs' with | nil => simp | cons _ _ ih => simp [AlgFormula.size] at ih ⊢; omega
        have hc : (AlgFormula.const c : AlgFormula R n).size = 1 := rfl
        have hcp : (AlgFormula.const cs'.prod : AlgFormula R n).size = 1 := rfl
        have hcp' : (AlgFormula.const (c * cs'.prod) : AlgFormula R n).size = 1 := rfl
        have hex : 20 * (cs'.length + 1 + 1) ^ 2 = 20 * (cs'.length + 1) ^ 2 + 40 * cs'.length + 60 := by ring
        simp only [List.map_cons, List.prod_cons, AlgFormula.size, List.length_cons] at *
        rw [hex]; omega)
termination_by cs.length

private theorem list_map_size_sum_le {R : Type} {n : Nat}
    (xs : List (AlgFormula R n)) (B : Nat) (hB : ∀ x ∈ xs, x.size ≤ B) :
    (xs.map AlgFormula.size).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := hB x List.mem_cons_self
      have ih' := ih (fun z hz => hB z (List.mem_cons_of_mem x hz))
      calc ((x :: xs).map AlgFormula.size).sum
          = x.size + (xs.map AlgFormula.size).sum := rfl
        _ ≤ B + xs.length * B := Nat.add_le_add hx ih'
        _ = (x :: xs).length * B := by rw [List.length_cons]; ring

/-! ## Section 2: Prefix-Unique Hole Indicators `y_{i, j}` and Pigeonhole Formula Proofs -/

/-- Variable formula `x_{i, j}` in `AlgFormula F ((n + 1) * n)` for pigeon `i` and hole `j`. -/
def xAlg (F : Type) [Zero F] [One F] (n : Nat) (i : Fin (n + 1)) (j : Fin n) :
    AlgFormula F ((n + 1) * n) :=
  .var (phpVar n i j)

/-- List of negated totality factors `(1 - x_{i, j})` matching `phpTotalityClause n i`. -/
def oneSubList (F : Type) [Zero F] [One F] (n : Nat) (i : Fin (n + 1)) :
    List (AlgFormula F ((n + 1) * n)) :=
  (List.finRange n).map fun j => (xAlg F n i j).oneSub

/-- Prefix conjunction `∏_{m < k} (1 - x_{i, m})` as an extension-free `AlgFormula`. -/
def prefNot (F : Type) [Zero F] [One F] (n : Nat) (i : Fin (n + 1)) (k : Nat) :
    AlgFormula F ((n + 1) * n) :=
  AlgFormula.prodList F ((oneSubList F n i).take k)

/-- Extension-free disjointified pigeon-hole indicator
`y_{i, j} := x_{i, j} · ∏_{m < j} (1 - x_{i, m})`. -/
def yAlg (F : Type) [Zero F] [One F] (n : Nat) (i : Fin (n + 1)) (j : Fin n) :
    AlgFormula F ((n + 1) * n) :=
  (xAlg F n i j).mul (prefNot F n i j.val)

/-- Hole occupancy sum `Y_j := ∑_{i < n + 1} y_{i, j}`. -/
def holeSum (F : Type) [Zero F] [One F] (n : Nat) (j : Fin n) :
    AlgFormula F ((n + 1) * n) :=
  AlgFormula.sumList F ((List.finRange (n + 1)).map fun i => yAlg F n i j)

/-- Prefix sum of hole occupancies `S_k := ∑_{j < k} Y_j`. -/
def prefHoleSum (F : Type) [Zero F] [One F] (n : Nat) (k : Nat) :
    AlgFormula F ((n + 1) * n) :=
  AlgFormula.sumList F (((List.finRange n).take k).map (holeSum F n))

/-- Falling-factorial polynomial `∏_{s = 0}^k (S - s)` in `AlgFormula F`. -/
def fallingProd (F : Type) [CommRing F] {N : Nat} (S : AlgFormula F N) (k : Nat) :
    AlgFormula F N :=
  AlgFormula.prodList F ((List.range (k + 1)).map fun s : Nat => S.sub (.const (s : F)))

private theorem clauseToAlgFormula_phpTotality (F : Type) [One F] [Zero F]
    (n : Nat) (i : Fin (n + 1)) :
    clauseToAlgFormula F (phpTotalityClause n i) = prefNot F n i n := by
  dsimp only [prefNot, oneSubList, phpTotalityClause, clauseToAlgFormula, xAlg]
  rw [List.map_map]
  have htake : ((List.finRange n).map fun j => (AlgFormula.var (phpVar n i j) :
      AlgFormula F ((n + 1) * n)).oneSub).take n =
      (List.finRange n).map fun j => (AlgFormula.var (phpVar n i j) :
        AlgFormula F ((n + 1) * n)).oneSub :=
    List.take_of_length_le (by rw [List.length_map, List.length_finRange])
  rw [htake]
  rfl

private theorem prefNot_size_le (F : Type) [Zero F] [One F] (n : Nat) (i : Fin (n + 1)) (k : Nat) :
    (prefNot F n i k).size ≤ 5 * n + 1 := by
  dsimp only [prefNot]
  rw [AlgFormula.size_prodList]
  have hlen : (oneSubList F n i).length = n := by
    dsimp only [oneSubList]; rw [List.length_map, List.length_finRange]
  have hsum := list_map_size_sum_le ((oneSubList F n i).take k) 4 fun _ hf => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hf); rfl
  rw [List.length_take, hlen] at *
  omega

private theorem yAlg_size_le (F : Type) [Zero F] [One F] (n : Nat) (i : Fin (n + 1)) (j : Fin n) :
    (yAlg F n i j).size ≤ 5 * n + 3 := by
  have hp := prefNot_size_le F n i j.val
  dsimp only [yAlg, AlgFormula.size, xAlg]
  omega

private theorem holeSum_size_le (F : Type) [Zero F] [One F] (n : Nat) (j : Fin n) :
    (holeSum F n j).size ≤ 7 * (n + 1) ^ 2 := by
  dsimp only [holeSum]
  rw [AlgFormula.size_sumList, List.length_map, List.length_finRange]
  have hmap := list_map_size_sum_le ((List.finRange (n + 1)).map fun i => yAlg F n i j) (5 * n + 3)
    fun _ hf => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf; exact yAlg_size_le F n i j
  rw [List.length_map, List.length_finRange] at hmap
  have : 7 * (n + 1) ^ 2 = 7 * n ^ 2 + 14 * n + 7 := by ring
  have : (n + 1) * (5 * n + 3) = 5 * n ^ 2 + 8 * n + 3 := by ring
  omega

private theorem prefHoleSum_size_le (F : Type) [Zero F] [One F] (n k : Nat) :
    (prefHoleSum F n k).size ≤ 8 * (n + 2) ^ 3 := by
  dsimp only [prefHoleSum]
  rw [AlgFormula.size_sumList, List.length_map, List.length_take, List.length_finRange]
  have h1 := list_map_size_sum_le (((List.finRange n).take k).map (holeSum F n)) (7 * (n + 1) ^ 2)
    fun _ hf => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf; exact holeSum_size_le F n j
  rw [List.length_map, List.length_take, List.length_finRange] at h1
  have hmul := Nat.mul_le_mul (le_trans (Nat.min_le_right k n) (by omega : n ≤ n + 2))
    (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left (by omega : n + 1 ≤ n + 2) 2))
  have : (n + 2) * (7 * (n + 2) ^ 2) = 7 * (n + 2) ^ 3 := by ring
  have := Nat.le_self_pow (by decide : 3 ≠ 0) (n + 2)
  omega

private def afAxiomMem {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (b : AlgFregeBuilder R (cnfToAlgAxioms R cnf)) {c : Clause n} (hc : c ∈ cnf) :
    AFRes b (clauseToAlgFormula R c) (.const 0) (5 * c.length + 10) :=
  let rec findIdx : ∀ (l : CNF n), c ∈ l → Σ' (idx : Nat) (h : idx < l.length), l[idx]'h = c
    | [], h => nomatch h
    | a :: as, h =>
        if ha : a = c then ⟨0, by simp, ha⟩
        else
          have hmem : c ∈ as := (List.mem_cons.mp h).resolve_left (Ne.symm ha)
          let r := findIdx as hmem
          ⟨r.1 + 1, by simp; exact r.2.1, r.2.2⟩
  let ⟨idx, hidx, heq⟩ := findIdx cnf hc
  let ax := cnfToAlgAxioms R cnf
  have hlen_ax : idx < ax.length := by simp [ax, cnfToAlgAxioms, hidx]
  have hax_eq : ax[idx]'hlen_ax = clauseToAlgFormula R c := by
    simp [ax, cnfToAlgAxioms, heq]
  have hax_sz : (ax[idx]'hlen_ax).size = (clauseToAlgFormula R c).size :=
    congrArg AlgFormula.size hax_eq
  ((afAxiom b idx hlen_ax).cast hax_eq rfl).weaken (by
    have hcl := clauseToAlgFormula_size_le R c
    have hc0 : (AlgFormula.const (0 : R) : AlgFormula R n).size = 1 := rfl
    dsimp only [ax] at hax_sz
    rw [hax_sz]; omega)

private theorem idemPrefNot_h40_le {n lenTk sumTk : Nat}
    (hlen : lenTk ≤ n) (htake_sum : sumTk ≤ 5 * n) :
    40 * (lenTk + 1) * (sumTk + 4 + lenTk + 1 + 3) ≤ 240 * (n + 2) ^ 2 := by
  have := n2_self_sq n
  have : 6 * (n + 2) ^ 2 = 6 * n ^ 2 + 24 * n + 24 := by ring
  have := Nat.mul_le_mul (by omega : lenTk + 1 ≤ n + 1) (by omega : sumTk + 4 + lenTk + 1 + 3 ≤ 6 * n + 8)
  have : (n + 1) * (6 * n + 8) = 6 * n ^ 2 + 14 * n + 8 := by ring
  have := Nat.mul_le_mul_left 40 (by omega : (lenTk + 1) * (sumTk + 4 + lenTk + 1 + 3) ≤ 6 * (n + 2) ^ 2)
  have : 40 * (lenTk + 1) * (sumTk + 4 + lenTk + 1 + 3) = 40 * ((lenTk + 1) * (sumTk + 4 + lenTk + 1 + 3)) := by ring
  omega

private def afIdemPrefNot_step (F : Type) [Field F] {n : Nat}
    (b : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n))) (i : Fin (n + 1))
    (k : Nat) (hk : k < n)
    (r_prev : AFRes b ((prefNot F n i k).mul (prefNot F n i k)) (prefNot F n i k)
      (5000 * (k + 1) * (n + 2) ^ 2)) :
    AFRes b ((prefNot F n i (k + 1)).mul (prefNot F n i (k + 1))) (prefNot F n i (k + 1))
      (5000 * (k + 1 + 1) * (n + 2) ^ 2) :=
  let xk := xAlg F n i ⟨k, hk⟩
  let tk := (oneSubList F n i).take k
  have htake : (oneSubList F n i).take (k + 1) = tk ++ [xk.oneSub] := by
    dsimp only [tk, oneSubList]
    rw [List.take_succ_eq_append_getElem (by rw [List.length_map, List.length_finRange]; exact hk)]
    simp [xk]
  let P_k := prefNot F n i k
  let P_k1 := prefNot F n i (k + 1)
  have hp := prefNot_size_le F n i k
  have hp1 := prefNot_size_le F n i (k + 1)
  have hxk1 : xk.oneSub.size = 4 := rfl
  have hsq : 5 * n + 1 ≤ 5 * (n + 2) ^ 2 := by have := n2_1pow n 2; have := n2_self_sq n; omega
  let r1 := r_prev.chain fun b1 _ _ hPk =>
    (afBool b1 (phpVar n i ⟨k, hk⟩)).chain fun b2 p2 _ hxx =>
      (afIdemOneSub b2 hxx).chain fun b3 p3 _ h1s => afIdemMulPair b3 (hPk.mono (p2.trans p3)) h1s
  let r_eq : ∀ b0 : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n)),
      AFRes b0 P_k1 (P_k.mul xk.oneSub) (400 * (n + 2) ^ 2) := fun b0 =>
    let rb := (afSymmM (afProdListAppend b0 tk [xk.oneSub])).thenTransP fun b1 _ =>
      afCongrMulP (afRefl b1 P_k) (fun b2 _ => afMulOne b2 xk.oneSub)
    (rb.cast (by dsimp only [P_k1, prefNot]; rw [htake]) rfl).weaken (by
      have hlen : tk.length ≤ n := by
        rw [List.length_take]; exact le_trans (Nat.min_le_right _ _) (by simp [oneSubList])
      have htake_sum : (tk.map AlgFormula.size).sum ≤ 5 * n := by
        have h := hp; dsimp only [prefNot] at h; rw [AlgFormula.size_prodList] at h; exact by
          change (tk.map AlgFormula.size).sum + tk.length + 1 ≤ 5 * n + 1 at h; omega
      have h40 := idemPrefNot_h40_le hlen htake_sum
      have hxk_s : xk.size = 1 := rfl
      have hm1 : (AlgFormula.prodList F [xk.oneSub]).size = 6 := rfl
      have hprod_app : (AlgFormula.prodList F (tk ++ [xk.oneSub])).size ≤ 5 * n + 1 := by
        rw [← htake]; exact hp1
      have h12 := n2_1pow n 2
      have hpk' : (AlgFormula.prodList F tk).size ≤ 5 * n + 1 := hp
      have h4_1 : (1 : Nat) + (1 + 1) + 1 = 4 := rfl
      dsimp only [P_k] at *
      simp only [List.length_singleton, List.map_singleton, List.sum_singleton, hxk1, hxk_s, hm1,
        AlgFormula.size, h4_1] at *; omega)
  let r2 := r1.chain fun b1 _ _ hidem =>
    ((r_eq b1).chain fun b2 _ _ hE => afCongrMul b2 hE hE).thenTransP fun b2 hp2 =>
      (afUseEq b2 (hidem.mono hp2)).thenTransP fun b2 _ => afSymmM (r_eq b2)
  r2.weaken (by
    have h4sq := n2_2pow n 2
    have hex : 5000 * (k + 1 + 1) * (n + 2) ^ 2 =
        5000 * (k + 1) * (n + 2) ^ 2 + 5000 * (n + 2) ^ 2 := by ring
    dsimp only [P_k, P_k1] at *; simp only [AlgFormula.size] at *; omega)

private def afIdemPrefNot (F : Type) [Field F] {n : Nat}
    (b : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n))) (i : Fin (n + 1)) :
    ∀ (k : Nat), k ≤ n →
      AFRes b ((prefNot F n i k).mul (prefNot F n i k)) (prefNot F n i k)
        (5000 * (k + 1) * (n + 2) ^ 2)
  | 0, _ => (afMulOne b (.const 1)).weaken (by
      have h1 : 1 ≤ (n + 2) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      simp [prefNot, AlgFormula.prodList, AlgFormula.size]; omega)
  | k + 1, hk =>
      afIdemPrefNot_step F b i k hk (afIdemPrefNot F b i k (by omega))

private def afIdemY (F : Type) [Field F] {n : Nat}
    (b : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n))) (i : Fin (n + 1)) (j : Fin n) :
    AFRes b ((yAlg F n i j).mul (yAlg F n i j)) (yAlg F n i j) (6000 * (n + 2) ^ 3) :=
  let r1 := afIdemPrefNot F b i j.val (Nat.le_of_lt j.isLt)
  let r2 := r1.chain fun b1 _ _ hP =>
    (afBool b1 (phpVar n i j)).chain fun b2 p2 _ hX =>
      afIdemMulPair b2 hX (hP.mono p2)
  r2.weaken (by
    have hp := prefNot_size_le F n i j.val
    have hxn : (xAlg F n i j).size = 1 := rfl
    have hmul := Nat.mul_le_mul_right ((n + 2) ^ 2) (Nat.mul_le_mul_left 5000 (by omega : j.val + 1 ≤ n + 2))
    have : 5000 * (n + 2) * (n + 2) ^ 2 = 5000 * (n + 2) ^ 3 := by ring
    have hsq : (n + 2) ^ 2 ≤ (n + 2) ^ 3 := n2_pow (by decide)
    have h1 := n2_1pow n 3
    have hn3 : n + 2 ≤ (n + 2) ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) _
    simp only [yAlg, AlgFormula.size] at *
    omega)

private def afXXZeroOfLt (F : Type) [Field F] {n : Nat}
    (b : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n)))
    {i₁ i₂ : Fin (n + 1)} (hlt : i₁.val < i₂.val) (j : Fin n) :
    AFRes b ((xAlg F n i₁ j).mul (xAlg F n i₂ j)) (.const 0) 100 :=
  let x1 := xAlg F n i₁ j
  let x2 := xAlg F n i₂ j
  have hcl : clauseToAlgFormula F (phpInjectivityClause n i₁ i₂ j) = x1.mul (x2.mul (.const 1)) := rfl
  let r_eq := afCongrMulP (afRefl b x1) (fun b1 _ => afSymmM (afMulOne b1 x2))
  (r_eq.thenTransP fun b1 _ =>
    (afAxiomMem b1 (phpInjectivityClause_mem_phpCNF hlt j)).cast hcl rfl).weaken (by
    have hx1 : x1.size = 1 := rfl
    have hx2 : x2.size = 1 := rfl
    simp only [AlgFormula.size, phpInjectivityClause, List.length_cons, List.length_nil] at *; omega)

private def afYDisjoint (F : Type) [Field F] {n : Nat}
    (b : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n)))
    {i₁ i₂ : Fin (n + 1)} (hne : i₁ ≠ i₂) (j : Fin n) :
    AFRes b ((yAlg F n i₁ j).mul (yAlg F n i₂ j)) (.const 0) (600 * (n + 2)) :=
  let x1 := xAlg F n i₁ j
  let x2 := xAlg F n i₂ j
  let P1 := prefNot F n i₁ j.val
  let P2 := prefNot F n i₂ j.val
  let r_xx : AFRes b (x1.mul x2) (.const 0) 120 :=
    if hlt : i₁.val < i₂.val then (afXXZeroOfLt F b hlt j).weaken (by omega)
    else if hgt : i₂.val < i₁.val then
      ((afMulComm b x1 x2).thenTransP fun b1 _ => afXXZeroOfLt F b1 hgt j).weaken (by
        have hx1 : x1.size = 1 := rfl
        have hx2 : x2.size = 1 := rfl
        simp only [AlgFormula.size] at *; omega)
    else absurd (Fin.ext (by omega)) hne
  let r_fin := r_xx.chain fun b1 _ _ hxx =>
    (afMulSwapMid b1 x1 P1 x2 P2).thenTransP fun b2 hp2 =>
      afIdealMulRight b2 (hxx.mono hp2) (P1.mul P2)
  r_fin.weaken (by
    have hp1 := prefNot_size_le F n i₁ j.val
    have hp2 := prefNot_size_le F n i₂ j.val
    have hx1 : x1.size = 1 := rfl
    have hx2 : x2.size = 1 := rfl
    dsimp only [yAlg, P1, P2] at *; simp only [AlgFormula.size] at *; omega)

private theorem idem_orthog_mul_bound (len_as sum_as sz_a sum_m sz_S : Nat) :
    (20 * (sum_as + (len_as + 1) * (sz_a + 1) + 2) * (len_as + 2) + 320 * sz_a + 1080) +
      (5 * (sum_m + 2) * (len_as + 2) + 10) + (sz_a + sz_S + 1) + 1 + 1 ≤
      20 * (sum_as + (len_as + 1) * (sz_a + 1) + 2) * (len_as + 2) + 320 * sz_a + 1080 +
        (5 * (sum_m + 2) * (len_as + 2) + 10) + sz_S + sz_a + 10 := by
  omega

private theorem idem_orthog_lin_aux {as_len S sz_a : Nat}
    (hS1 : 1 ≤ S) (haS : sz_a ≤ S) (h1a : 1 ≤ (as_len + 1) ^ 2) :
    981 * sz_a + 3900 ≤ 1100 * (as_len + 1) ^ 2 * (S + 2) + 539 * (as_len + 1) * (S + 2) + 400 * (S + 2) := by
  have h1 := Nat.mul_le_mul_left 981 (by omega : sz_a + 2 ≤ S + 2)
  have h2 := Nat.mul_le_mul_right (S + 2) (Nat.mul_le_mul_left 539 (by omega : 1 ≤ as_len + 1))
  have h3 := Nat.mul_le_mul_left 42 (Nat.le_mul_of_pos_left (S + 2) h1a)
  have h4 := Nat.mul_le_mul_left 1058 (Nat.mul_le_mul h1a (by omega : 3 ≤ S + 2))
  have : 1100 * (as_len + 1) ^ 2 * (S + 2) =
      42 * ((as_len + 1) ^ 2 * (S + 2)) + 1058 * ((as_len + 1) ^ 2 * (S + 2)) := by ring
  have : 539 * 1 * (S + 2) = 539 * (S + 2) := by ring
  have : 539 * (as_len + 1) * (S + 2) = (539 * (as_len + 1)) * (S + 2) := rfl
  have : 981 * (S + 2) = 539 * (S + 2) + 42 * (S + 2) + 400 * (S + 2) := by ring
  omega

private theorem idem_orthog_step_bound (as_len S sz_a sz_S sum_as sum_m : Nat)
    (ha1 : 1 ≤ sz_a) (haS : sz_a ≤ S) (has_sum : sum_as ≤ as_len * S)
    (hSs : sz_S ≤ as_len * (S + 1) + 1) (hm_sum : sum_m ≤ as_len * (2 * S + 1)) :
    400 * (as_len + 1) ^ 3 * (S + 2) +
      ((20 * (sum_as + (as_len + 1) * (sz_a + 1) + 2) * (as_len + 2) + 320 * sz_a + 1080 +
        (5 * (sum_m + 2) * (as_len + 2) + 10) + sz_S + sz_a + 10) +
      (660 * (sz_S + sz_a) + 2800)) ≤
      400 * (as_len + 1 + 1) ^ 3 * (S + 2) := by
  have hS1 : 1 ≤ S := le_trans ha1 haS
  have h1a : 1 ≤ (as_len + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have ha2 : as_len + 2 ≤ 2 * (as_len + 1) := by omega
  have h_m1 : sum_as + (as_len + 1) * (sz_a + 1) + 2 ≤ 2 * (as_len + 1) * (S + 2) := by
    have : (as_len + 1) * (S + 2) = as_len * S + 2 * as_len + S + 2 := by ring
    have : (as_len + 1) * (S + 2) = as_len * (S + 1) + as_len + S + 2 := by ring
    have := Nat.mul_le_mul_left (as_len + 1) (by omega : sz_a + 1 ≤ S + 2)
    have : 2 * (as_len + 1) * (S + 2) = (as_len + 1) * (S + 2) + (as_len + 1) * (S + 2) := by ring
    omega
  have h_m2 : sum_m + 2 ≤ 2 * (as_len + 1) * (S + 2) := by
    have : 2 * (as_len + 1) * (S + 2) = as_len * (2 * S + 1) + 3 * as_len + 2 * S + 4 := by ring
    omega
  have h_quad : 20 * (sum_as + (as_len + 1) * (sz_a + 1) + 2) * (as_len + 2) +
      5 * (sum_m + 2) * (as_len + 2) ≤ 100 * (as_len + 1) ^ 2 * (S + 2) := by
    have ht1 := Nat.mul_le_mul (Nat.mul_le_mul_left 20 h_m1) ha2
    have ht2 := Nat.mul_le_mul (Nat.mul_le_mul_left 5 h_m2) ha2
    have : 20 * (2 * (as_len + 1) * (S + 2)) * (2 * (as_len + 1)) +
        5 * (2 * (as_len + 1) * (S + 2)) * (2 * (as_len + 1)) = 100 * (as_len + 1) ^ 2 * (S + 2) := by ring
    omega
  have h_szS : 661 * sz_S ≤ 661 * (as_len + 1) * (S + 2) := by
    have : (as_len + 1) * (S + 2) = as_len * (S + 1) + as_len + S + 2 := by ring
    have := Nat.mul_le_mul_left 661 (by omega : sz_S ≤ (as_len + 1) * (S + 2))
    rwa [Nat.mul_assoc]
  have h_lin := idem_orthog_lin_aux hS1 haS h1a
  calc _ = 400 * (as_len + 1) ^ 3 * (S + 2) +
        ((20 * (sum_as + (as_len + 1) * (sz_a + 1) + 2) * (as_len + 2) +
          5 * (sum_m + 2) * (as_len + 2)) + 661 * sz_S + (981 * sz_a + 3900)) := by ring
    _ ≤ 400 * (as_len + 1) ^ 3 * (S + 2) + (100 * (as_len + 1) ^ 2 * (S + 2) +
          661 * (as_len + 1) * (S + 2) +
          (1100 * (as_len + 1) ^ 2 * (S + 2) + 539 * (as_len + 1) * (S + 2) + 400 * (S + 2))) :=
        Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add h_quad h_szS) h_lin) _
    _ = 400 * (as_len + 1 + 1) ^ 3 * (S + 2) := by ring

private def afIdemOrthogCombine {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b1 : AlgFregeBuilder R axioms) (a S_as : AlgFormula R n)
    {ia is iz : Nat}
    (ha : b1.HasEq ia (a.mul a) a)
    (hSas : b1.HasEq is (S_as.mul S_as) S_as)
    (haS0 : b1.HasEq iz (a.mul S_as) (.const 0)) :
    AFRes b1 ((a.add S_as).mul (a.add S_as)) (a.add S_as) (660 * (S_as.size + a.size) + 2800) :=
  let r_body := (afSqAddExpand b1 a S_as).thenTransP fun b2 hp2 =>
    let r_inner := (afCongrAddP (afUseEq b2 (ha.mono hp2))
      (fun b3 hp3 => afUseEq b3 (hSas.mono (hp2.trans hp3)))).weaken (by
      have := a.one_le_size
      have := S_as.one_le_size
      simp only [AlgFormula.size]; omega : _ ≤ 10 * a.size + 10 * S_as.size + 50)
    (afCongrAddP r_inner
      (fun b3 hp3 => afAddSelfZero b3 (haS0.mono (hp2.trans hp3)))).weaken (by
      simp only [AlgFormula.size]; omega : _ ≤ 25 * a.size + 25 * S_as.size + 120)
  (r_body.thenTransP fun b2 _ => afAddZero b2 (a.add S_as)).weaken (by
    simp only [AlgFormula.size]; omega)

private def afIdemOrthogSumListStep {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (S : Nat) (a : AlgFormula R n) (as : List (AlgFormula R n))
    (hSa : a.size ≤ S) (hSas : ∀ y ∈ as, y.size ≤ S)
    (ha_id : Σ' i, b.HasEq i (a.mul a) a)
    (hDis0 : ∀ q (hq : q < as.length), Σ' i, b.HasEq i (a.mul (as[q]'hq)) (.const 0))
    (r_rec : AFRes b ((AlgFormula.sumList R as).mul (AlgFormula.sumList R as))
      (AlgFormula.sumList R as) (400 * (as.length + 1) ^ 3 * (S + 2))) :
    AFRes b ((AlgFormula.sumList R (a :: as)).mul (AlgFormula.sumList R (a :: as)))
      (AlgFormula.sumList R (a :: as)) (400 * (as.length + 1 + 1) ^ 3 * (S + 2)) :=
  let S_as := AlgFormula.sumList R as
  let r_fin := r_rec.chain fun b1 p1 _ hS1 =>
    let rm := afMulSumListLeft b1 a as
    let r_mul_raw := rm.thenTransP fun b2 hp2 =>
      afSumListZeroIdx b2 (as.map (a.mul ·)) fun q hq =>
        let hq' : q < as.length := by simpa using hq
        let pq := hDis0 q hq'
        ⟨pq.1, by simp only [List.getElem_map]; exact pq.2.mono (p1.trans hp2)⟩
    let r_mul : AFRes b1 (a.mul S_as) (.const 0)
        (20 * ((as.map AlgFormula.size).sum + (as.length + 1) * (a.size + 1) + 2) * (as.length + 2) +
          320 * a.size + 1080 +
          (5 * (((as.map (a.mul ·)).map AlgFormula.size).sum + 2) * (as.length + 2) + 10) +
          S_as.size + a.size + 10) :=
      r_mul_raw.weaken (by
        have hlen_m : (as.map (a.mul ·)).length = as.length := List.length_map _
        have hc0 : (AlgFormula.const (0 : R) : AlgFormula R n).size = 1 := rfl
        have hmul_sz : (a.mul S_as).size = a.size + S_as.size + 1 := rfl
        rw [hlen_m, hmul_sz, hc0]
        exact idem_orthog_mul_bound as.length (as.map AlgFormula.size).sum a.size
          ((as.map (a.mul ·)).map AlgFormula.size).sum S_as.size)
    r_mul.chain fun b2 p2 _ haS0 =>
      afIdemOrthogCombine b2 a S_as
        (ha_id.2.mono (p1.trans p2)) (hS1.mono p2) haS0
  r_fin.weaken (by
    have has_sum : (as.map AlgFormula.size).sum ≤ as.length * S :=
      list_map_size_sum_le as S hSas
    have hSs : S_as.size ≤ as.length * (S + 1) + 1 := by
      rw [AlgFormula.size_sumList]
      have : as.length * (S + 1) = as.length * S + as.length := by ring
      omega
    have hm_sum : ((as.map (a.mul ·)).map AlgFormula.size).sum ≤ as.length * (2 * S + 1) := by
      have h1 := list_map_size_sum_le (as.map (a.mul ·)) (2 * S + 1) fun z hz => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        have := hSas y hy
        simp only [AlgFormula.size]; omega
      simpa [List.length_map] using h1
    exact idem_orthog_step_bound as.length S a.size S_as.size
      (as.map AlgFormula.size).sum ((as.map (a.mul ·)).map AlgFormula.size).sum
      a.one_le_size hSa has_sum hSs hm_sum)

private def afIdemOrthogSumList {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (S : Nat) :
    ∀ (ys : List (AlgFormula R n)),
      (∀ y ∈ ys, y.size ≤ S) →
      (∀ p (hp : p < ys.length), Σ' i, b.HasEq i ((ys[p]'hp).mul (ys[p]'hp)) (ys[p]'hp)) →
      (∀ p q (hp : p < ys.length) (hq : q < ys.length), p < q →
        Σ' i, b.HasEq i ((ys[p]'hp).mul (ys[q]'hq)) (.const 0)) →
      AFRes b ((AlgFormula.sumList R ys).mul (AlgFormula.sumList R ys)) (AlgFormula.sumList R ys)
        (400 * (ys.length + 1) ^ 3 * (S + 2))
  | [], _, _, _ =>
      ((afConstMul b (0 : R) (0 : R)).cast (by simp [AlgFormula.sumList])
        (by simp [AlgFormula.sumList])).weaken (by
      simp only [List.length_nil, AlgFormula.size] at *
      omega)
  | a :: as, hS, hId, hDis =>
      let ha_id0 := hId 0 (by simp)
      let ha_id : Σ' i, b.HasEq i (a.mul a) a :=
        ⟨ha_id0.1, by simpa only [List.getElem_cons_zero] using ha_id0.2⟩
      let r_rec := afIdemOrthogSumList b S as
        (fun y hy => hS y (List.mem_cons_of_mem a hy))
        (fun p hp => hId (p + 1) (by simp; exact hp))
        (fun p q hp hq hpq => hDis (p + 1) (q + 1) (by simp; exact hp) (by simp; exact hq) (by omega))
      afIdemOrthogSumListStep b S a as (hS a List.mem_cons_self)
        (fun y hy => hS y (List.mem_cons_of_mem a hy)) ha_id
        (fun q hq =>
          let pq := hDis 0 (q + 1) (by simp) (by simp; exact hq) (Nat.succ_pos q)
          ⟨pq.1, by simpa only [List.getElem_cons_zero, List.getElem_cons_succ] using pq.2⟩)
        r_rec

private structure YIdemState (F : Type) [Field F] (n : Nat)
    (b0 : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n))) (k : Nat) where
  b : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n))
  pref : b0.IsPrefix b
  size_le : b.size ≤ b0.size + 6000 * k * (n + 2) ^ 3
  hidem : ∀ (i : Fin (n + 1)) (j : Fin n), i.val * n + j.val < k →
    Σ' p, b.HasEq p ((yAlg F n i j).mul (yAlg F n i j)) (yAlg F n i j)

private def afBuildAllYIdem (F : Type) [Field F] {n : Nat}
    (b0 : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n))) :
    ∀ k : Nat, YIdemState F n b0 k
  | 0 => ⟨b0, AlgFregeBuilder.IsPrefix.refl b0, by simp, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1 =>
      let prev := afBuildAllYIdem F b0 k
      if hk : k < (n + 1) * n then
        let hn0 : 0 < n := Nat.pos_of_ne_zero fun h => by subst h; simp at hk
        let i0 : Fin (n + 1) := ⟨k / n, Nat.div_lt_of_lt_mul (Nat.mul_comm (n + 1) n ▸ hk)⟩
        let j0 : Fin n := ⟨k % n, Nat.mod_lt _ hn0⟩
        let r := afIdemY F prev.b i0 j0
        { b := r.b, pref := prev.pref.trans r.pref,
          size_le := by
            have h1 := prev.size_le
            have h2 := r.size_le
            have : 6000 * (k + 1) * (n + 2) ^ 3 = 6000 * k * (n + 2) ^ 3 + 6000 * (n + 2) ^ 3 := by ring
            omega,
          hidem := fun i j hij =>
            if hlt : i.val * n + j.val < k then
              let p := prev.hidem i j hlt
              ⟨p.1, p.2.mono r.pref⟩
            else by
              have heq : i.val * n + j.val = k := by omega
              have hdiv : k / n = i.val := by
                rw [← heq, Nat.mul_comm i.val n, Nat.mul_add_div hn0, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
              have hmod : k % n = j.val := by
                rw [← heq, Nat.mul_comm i.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
              have hi_eq : i = i0 := Fin.ext hdiv.symm
              have hj_eq : j = j0 := Fin.ext hmod.symm
              subst hi_eq; subst hj_eq
              exact ⟨r.idx, r.hasEq⟩ }
      else
        { b := prev.b, pref := prev.pref,
          size_le := le_trans prev.size_le (Nat.add_le_add_left
            (Nat.mul_le_mul_right ((n + 2) ^ 3) (Nat.mul_le_mul_left 6000 (Nat.le_succ k))) _),
          hidem := fun i j hij =>
            if hlt : i.val * n + j.val < k then prev.hidem i j hlt
            else by
              exfalso
              have := Nat.mul_le_mul_right n (Nat.lt_succ_iff.mp i.isLt)
              have : (n + 1) * n = n * n + n := by ring
              omega }

private theorem step_size_acc (s0 s1 s2 prevB stepB nextB : Nat)
    (h1 : s1 ≤ s0 + prevB) (h2 : s2 ≤ s1 + stepB) (h3 : prevB + stepB = nextB) :
    s2 ≤ s0 + nextB := by
  omega

private structure AllYDisjointState (F : Type) [Field F] {n : Nat}
    (b0 : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n))) (j : Fin n) (i₁ : Fin (n + 1)) (k : Nat) where
  b : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n))
  pref : b0.IsPrefix b
  size_le : b.size ≤ b0.size + 600 * k * (n + 2)
  hdis : ∀ i₂ : Fin (n + 1), i₂.val < k → i₁ ≠ i₂ →
    Σ' p, b.HasEq p ((yAlg F n i₁ j).mul (yAlg F n i₂ j)) (.const 0)

private def afAllYDisjointStep (F : Type) [Field F] {n : Nat}
    (b0 : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n))) (j : Fin n) (i₁ : Fin (n + 1)) :
    ∀ k : Nat, k ≤ n + 1 → AllYDisjointState F b0 j i₁ k
  | 0, _ => ⟨b0, AlgFregeBuilder.IsPrefix.refl b0, by simp, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, hk =>
      let prev := afAllYDisjointStep F b0 j i₁ k (by omega)
      let i2 : Fin (n + 1) := ⟨k, hk⟩
      if hne : i₁ ≠ i2 then
        let r := afYDisjoint F prev.b hne j
        ⟨r.b, prev.pref.trans r.pref,
          step_size_acc b0.size prev.b.size r.b.size _ _ _ prev.size_le r.size_le (by ring),
          fun (i₂ : Fin (n + 1)) hi₂ hnei =>
            if hlt : i₂.val < k then let p := prev.hdis i₂ hlt hnei; ⟨p.1, p.2.mono r.pref⟩
            else by
              have heq : i₂ = i2 := Fin.ext (by
                dsimp only [i2]
                omega)
              subst heq
              exact ⟨r.idx, r.hasEq⟩⟩
      else
        ⟨prev.b, prev.pref,
          le_trans prev.size_le (Nat.add_le_add_left (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left _ (Nat.le_succ k))) _),
          fun (i₂ : Fin (n + 1)) hi₂ hnei =>
            if hlt : i₂.val < k then prev.hdis i₂ hlt hnei
            else by exfalso; exact hne (fun heq => hnei (heq.trans (Fin.ext (by simp only [i2]; omega))))⟩

private structure HoleYDisjointState (F : Type) [Field F] {n : Nat}
    (b0 : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n))) (j : Fin n) (k : Nat) where
  b : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n))
  pref : b0.IsPrefix b
  size_le : b.size ≤ b0.size + 600 * k * (n + 1) * (n + 2)
  hdis : ∀ i₁ i₂ : Fin (n + 1), i₁.val < k → i₁ ≠ i₂ →
    Σ' p, b.HasEq p ((yAlg F n i₁ j).mul (yAlg F n i₂ j)) (.const 0)

private def afHoleYDisjoint (F : Type) [Field F] {n : Nat}
    (b0 : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n))) (j : Fin n) :
    ∀ k : Nat, k ≤ n + 1 → HoleYDisjointState F b0 j k
  | 0, _ => ⟨b0, AlgFregeBuilder.IsPrefix.refl b0, by simp, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, hk =>
      let prev := afHoleYDisjoint F b0 j k (by omega)
      let i1 : Fin (n + 1) := ⟨k, hk⟩
      let st := afAllYDisjointStep F prev.b j i1 (n + 1) (le_refl _)
      ⟨st.b, prev.pref.trans st.pref,
        step_size_acc b0.size prev.b.size st.b.size (600 * k * (n + 1) * (n + 2))
          (600 * (n + 1) * (n + 2)) (600 * (k + 1) * (n + 1) * (n + 2))
          prev.size_le st.size_le (by ring),
        fun i₁ i₂ hi₁ hne =>
          if hlt : i₁.val < k then
            let p := prev.hdis i₁ i₂ hlt hne
            ⟨p.1, p.2.mono st.pref⟩
          else by
            have heq : i₁ = i1 := Fin.ext (by dsimp only [i1]; omega)
            subst heq; exact st.hdis i₂ i₂.isLt hne⟩

private structure AllHoleYDisjointState (F : Type) [Field F] {n : Nat}
    (b0 : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n))) (k : Nat) where
  b : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n))
  pref : b0.IsPrefix b
  size_le : b.size ≤ b0.size + 600 * k * (n + 1) ^ 2 * (n + 2)
  hdis : ∀ i₁ i₂ : Fin (n + 1), ∀ j : Fin n, j.val < k → i₁ ≠ i₂ →
    Σ' p, b.HasEq p ((yAlg F n i₁ j).mul (yAlg F n i₂ j)) (.const 0)

private def afAllHoleYDisjoint (F : Type) [Field F] {n : Nat}
    (b0 : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n))) :
    ∀ k : Nat, k ≤ n → AllHoleYDisjointState F b0 k
  | 0, _ => ⟨b0, AlgFregeBuilder.IsPrefix.refl b0, by simp, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, hk =>
      let prev := afAllHoleYDisjoint F b0 k (by omega)
      let j0 : Fin n := ⟨k, hk⟩
      let st := afHoleYDisjoint F prev.b j0 (n + 1) (le_refl _)
      ⟨st.b, prev.pref.trans st.pref,
        step_size_acc b0.size prev.b.size st.b.size (600 * k * (n + 1) ^ 2 * (n + 2))
          (600 * (n + 1) * (n + 1) * (n + 2)) (600 * (k + 1) * (n + 1) ^ 2 * (n + 2))
          prev.size_le st.size_le (by ring),
        fun i₁ i₂ j hj hne =>
          if hlt : j.val < k then
            let p := prev.hdis i₁ i₂ j hlt hne
            ⟨p.1, p.2.mono st.pref⟩
          else by
            have heq : j = j0 := Fin.ext (by dsimp only [j0]; omega)
            subst heq; exact st.hdis i₁ i₂ i₁.isLt hne⟩

private structure AllHoleIdemState (F : Type) [Field F] (n : Nat)
    (b0 : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n))) (k : Nat) where
  b : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n))
  pref : b0.IsPrefix b
  size_le : b.size ≤ b0.size + 4000 * (k + 1) * (n + 2) ^ 4
  hhole : ∀ j : Fin n, j.val < k → Σ' idx, b.HasEq idx ((holeSum F n j).mul (holeSum F n j)) (holeSum F n j)

private def afBuildAllHoleIdem (F : Type) [Field F] {n : Nat}
    (b0 : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n)))
    (hy : ∀ i : Fin (n + 1), ∀ j : Fin n, Σ' idx, b0.HasEq idx ((yAlg F n i j).mul (yAlg F n i j)) (yAlg F n i j))
    (hdis : ∀ i₁ i₂ : Fin (n + 1), ∀ j : Fin n, i₁ ≠ i₂ →
      Σ' idx, b0.HasEq idx ((yAlg F n i₁ j).mul (yAlg F n i₂ j)) (.const 0)) :
    ∀ k : Nat, k ≤ n → AllHoleIdemState F n b0 k
  | 0, _ => ⟨b0, AlgFregeBuilder.IsPrefix.refl b0, by simp, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, hk =>
      let prev := afBuildAllHoleIdem F b0 hy hdis k (by omega)
      let j0 : Fin n := ⟨k, hk⟩
      let ys := (List.finRange (n + 1)).map fun i => yAlg F n i j0
      let r := afIdemOrthogSumList prev.b (5 * n + 3) ys
        (fun _ hy_mem => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy_mem
          exact yAlg_size_le F n i j0)
        (fun p hp => by
          let ip : Fin (n + 1) := ⟨p, by simpa [ys] using hp⟩
          let pq := hy ip j0
          exact ⟨pq.1, by simpa [ys, ip] using pq.2.mono prev.pref⟩)
        (fun p q hp hq hpq => by
          let ip : Fin (n + 1) := ⟨p, by simpa [ys] using hp⟩
          let iq : Fin (n + 1) := ⟨q, by simpa [ys] using hq⟩
          let pq := hdis ip iq j0 (fun h => by have := congrArg Fin.val h; dsimp [ip, iq] at this; omega)
          exact ⟨pq.1, by simpa [ys, ip, iq] using pq.2.mono prev.pref⟩)
      { b := r.b, pref := prev.pref.trans r.pref,
        size_le := by
          have hbd : 400 * (ys.length + 1) ^ 3 * (5 * n + 3 + 2) ≤ 4000 * (n + 2) ^ 4 := by
            have hlen : ys.length = n + 1 := by simp [ys]
            have h5 : 5 * n + 5 ≤ 5 * (n + 2) := by omega
            have := Nat.mul_le_mul_left (400 * (n + 2) ^ 3) h5
            have : 400 * (n + 2) ^ 3 * (5 * (n + 2)) = 2000 * (n + 2) ^ 4 := by ring
            have : 400 * (ys.length + 1) ^ 3 * (5 * n + 3 + 2) = 400 * (n + 2) ^ 3 * (5 * n + 5) := by rw [hlen]
            omega
          have h2' := Nat.le_trans r.size_le (Nat.add_le_add_left hbd _)
          have hex : 4000 * (k + 1) * (n + 2) ^ 4 + 4000 * (n + 2) ^ 4 =
              4000 * (k + 1 + 1) * (n + 2) ^ 4 := by ring
          exact step_size_acc b0.size prev.b.size r.b.size _ _ _ prev.size_le h2' hex,
        hhole := fun j hj =>
          if hlt : j.val < k then
            let p := prev.hhole j hlt
            ⟨p.1, p.2.mono r.pref⟩
          else by
            have heq : j = j0 := Fin.ext (by dsimp only [j0]; omega)
            subst heq; exact ⟨r.idx, r.hasEq⟩ }

/-! ## Section 3: Pigeon Totality Sum `∑_j y_{i, j} = 1` and Double Sum `∑_j Y_j = n + 1` -/

private def afUnitComplementMul {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (x P : AlgFormula R n) :
    AFRes b ((x.mul P).add (x.oneSub.mul P)) P (150 * (x.size + P.size) + 500) :=
  ((afSymmM (afRightDistrib b x x.oneSub P)).thenTransP fun b1 _ =>
    let r_one : AFRes b1 (x.add x.oneSub) (.const 1) (40 * x.size + 150) :=
      (((((afSymmM (afAddAssoc b1 x (.const 1) x.neg)).thenTransP fun b2 _ =>
        afCongrAddP (afAddComm b2 x (.const 1)) (fun b3 _ => afRefl b3 x.neg)).thenTransP fun b2 _ =>
        afAddAssoc b2 (.const 1) x x.neg).thenTransP fun b2 _ =>
        afCongrAddP (afRefl b2 (.const 1)) (fun b3 _ => afAddNeg b3 x)).thenTransP fun b2 _ =>
        afAddZero b2 (.const 1)).weaken (by
        have hc1 : (AlgFormula.const (1 : R) : AlgFormula R n).size = 1 := rfl
        have hc0 : (AlgFormula.const (0 : R) : AlgFormula R n).size = 1 := rfl
        simp only [AlgFormula.oneSub, AlgFormula.size]; omega)
    afCongrMulP r_one (fun b2 _ => afRefl b2 P)).thenTransP (fun b1 _ => afOneMul b1 P) |>.weaken (by
    have hc1 : (AlgFormula.const (1 : R) : AlgFormula R n).size = 1 := rfl
    simp only [AlgFormula.oneSub, AlgFormula.size]; omega)

private theorem pigeon_prod_step_bound (n len_ok sum_ok sz_Pk sz_Pk1 : Nat)
    (hlen : len_ok ≤ n) (hsum : sum_ok ≤ 4 * n) (hp : sz_Pk ≤ 5 * n + 1) (hp1 : sz_Pk1 ≤ 5 * n + 1) :
    (40 * (len_ok + 1) * (sum_ok + 4 + len_ok + 1 + 3) + 20 + sz_Pk1 + (sz_Pk + 5 + 1) + 1) +
      (2 * sz_Pk + 1 + (12 * 4 + 16) + sz_Pk + 5 + sz_Pk + 4 + 3) +
      sz_Pk1 + (sz_Pk + 4 + 1) + 1 + (6 * (sz_Pk + 4) + 10) + sz_Pk1 + (4 + sz_Pk + 1) + 1 ≤
      250 * (n + 2) ^ 2 := by
  have h1 : sum_ok + 4 + len_ok + 1 + 3 ≤ 5 * (n + 2) := by omega
  have h40 : 40 * (len_ok + 1) * (sum_ok + 4 + len_ok + 1 + 3) ≤ 200 * (n + 2) ^ 2 := by
    calc _ ≤ 40 * (n + 1) * (5 * (n + 2)) := Nat.mul_le_mul (Nat.mul_le_mul_left 40 (by omega)) h1
      _ ≤ 40 * (n + 2) * (5 * (n + 2)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 40 (by omega))
      _ = 200 * (n + 2) ^ 2 := by ring
  have h12 : 1 ≤ (n + 2) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have h2_sq : 2 * (n + 2) ≤ (n + 2) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have h50 : 80 * n + 160 ≤ 40 * (n + 2) ^ 2 := by
    have : 40 * (2 * (n + 2)) ≤ 40 * (n + 2) ^ 2 := Nat.mul_le_mul_left 40 h2_sq
    omega
  omega

private theorem yAlg_take_size_bd (F : Type) [Field F] (n : Nat) (i : Fin (n + 1)) (k : Nat) :
    (((List.finRange n).map (yAlg F n i)).take k).length ≤ n ∧
    ((((List.finRange n).map (yAlg F n i)).take k).map AlgFormula.size).sum ≤ n * (5 * n + 3) ∧
    (AlgFormula.sumList F (((List.finRange n).map (yAlg F n i)).take k)).size ≤ n * (5 * n + 4) + 1 := by
  have hlen : (((List.finRange n).map (yAlg F n i)).take k).length ≤ n := by
    rw [List.length_take]; exact le_trans (Nat.min_le_right _ _) (by simp)
  have hsum : ((((List.finRange n).map (yAlg F n i)).take k).map AlgFormula.size).sum ≤ n * (5 * n + 3) :=
    le_trans (list_map_size_sum_le _ (5 * n + 3) fun _ hy => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hy); exact yAlg_size_le F n i j)
      (Nat.mul_le_mul_right _ hlen)
  have hsz : (AlgFormula.sumList F (((List.finRange n).map (yAlg F n i)).take k)).size ≤ n * (5 * n + 4) + 1 := by
    rw [AlgFormula.size_sumList]
    have : n * (5 * n + 3) + n = n * (5 * n + 4) := by ring
    omega
  exact ⟨hlen, hsum, hsz⟩

private theorem n2_3sq_4_le_cube {n : Nat} (hn : 1 ≤ n) :
    1 ≤ (n + 2) ^ 3 ∧ 8 ≤ (n + 2) ^ 3 ∧ (n + 2) ^ 2 ≤ (n + 2) ^ 3 ∧
    3 * (n + 2) ^ 2 ≤ (n + 2) ^ 3 ∧ 4 * (n + 2) ≤ (n + 2) ^ 3 ∧ 8 * (n + 2) ≤ 2 * (n + 2) ^ 3 := by
  have h3 := Nat.mul_le_mul_right ((n + 2) ^ 2) (by omega : 3 ≤ n + 2)
  have h4 := Nat.mul_le_mul_right (n + 2) (n2_2pow n 2)
  have : (n + 2) * (n + 2) ^ 2 = (n + 2) ^ 3 := by ring
  have : (n + 2) ^ 2 * (n + 2) = (n + 2) ^ 3 := by ring
  exact ⟨n2_1pow n 3, n2_2pow n 3, n2_pow (by decide), by omega, by omega, by omega⟩

private theorem pigeonPrefixTelStep_h40 {n lenYk sumYk ykSz : Nat}
    (hylen : lenYk ≤ n) (hysum : sumYk ≤ n * (5 * n + 3)) (hyk : ykSz ≤ 5 * n + 3) :
    40 * (lenYk + 1) * (sumYk + ykSz + lenYk + 1 + 3) ≤ 240 * (n + 2) ^ 3 := by
  have h1 : sumYk + ykSz + lenYk + 1 + 3 ≤ 6 * (n + 2) ^ 2 := by
    have he1 : 6 * (n + 2) ^ 2 = 6 * n ^ 2 + 24 * n + 24 := by ring
    have he2 : n * (5 * n + 3) = 5 * n ^ 2 + 3 * n := by ring
    omega
  calc _ ≤ 40 * (n + 1) * (6 * (n + 2) ^ 2) := Nat.mul_le_mul (Nat.mul_le_mul_left 40 (by omega)) h1
    _ ≤ 40 * (n + 2) * (6 * (n + 2) ^ 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 40 (by omega))
    _ = 240 * (n + 2) ^ 3 := by ring

private def afPigeonPrefixTelStep (F : Type) [Field F] {n : Nat}
    (b : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n))) (i : Fin (n + 1))
    (k : Nat) (hk : k + 1 ≤ n) :
    AFRes b
      ((AlgFormula.sumList F (((List.finRange n).take (k + 1)).map (yAlg F n i))).add (prefNot F n i (k + 1)))
      ((AlgFormula.sumList F (((List.finRange n).take k).map (yAlg F n i))).add (prefNot F n i k))
      (1100 * (n + 2) ^ 3) :=
  let yList := (List.finRange n).map (yAlg F n i)
  let ykL := yList.take k
  let tk := (oneSubList F n i).take k
  let yk := yAlg F n i ⟨k, hk⟩
  let Pk := prefNot F n i k
  let Pk1 := prefNot F n i (k + 1)
  let xk := xAlg F n i ⟨k, hk⟩
  have htake_y : yList.take (k + 1) = ykL ++ [yk] := by
    dsimp only [ykL, yList]
    rw [List.take_succ_eq_append_getElem (by rw [List.length_map, List.length_finRange]; exact hk)]
    simp [yk]
  have htake_o : (oneSubList F n i).take (k + 1) = tk ++ [xk.oneSub] := by
    dsimp only [tk, oneSubList]
    rw [List.take_succ_eq_append_getElem (by rw [List.length_map, List.length_finRange]; exact hk)]
    simp [xk]
  let ⟨hylen, hysum, hsum_bd⟩ := yAlg_take_size_bd F n i k
  have hsum_bd1 : (AlgFormula.sumList F (yList.take (k + 1))).size ≤ n * (5 * n + 4) + 1 :=
    (yAlg_take_size_bd F n i (k + 1)).2.2
  have hyk : yk.size ≤ 5 * n + 3 := yAlg_size_le F n i ⟨k, hk⟩
  have hp : Pk.size ≤ 5 * n + 1 := prefNot_size_le F n i k
  have hp1 : Pk1.size ≤ 5 * n + 1 := prefNot_size_le F n i (k + 1)
  let ⟨h13, h8, h23, h3sq, h4n, h8n⟩ := n2_3sq_4_le_cube (by omega : 1 ≤ n)
  have hSk_cube := le_trans hsum_bd (le_trans (nat_n5n4_le_6sq n) (Nat.mul_le_mul_left 6 h23))
  have hSk1_cube := le_trans hsum_bd1 (le_trans (nat_n5n4_le_6sq n) (Nat.mul_le_mul_left 6 h23))
  have hyk_cube : yk.size ≤ 2 * (n + 2) ^ 3 := by omega
  have hpk_cube : Pk.size ≤ 2 * (n + 2) ^ 3 := by omega
  let r_sum : AFRes b (AlgFormula.sumList F (yList.take (k + 1)))
      ((AlgFormula.sumList F ykL).add yk) (400 * (n + 2) ^ 3) :=
    let r_b := (afSymmM (afSumListAppend b ykL [yk])).thenTransP fun b1 _ =>
      afCongrAddP (afRefl b1 (AlgFormula.sumList F ykL)) (fun b2 _ => afAddZero b2 yk)
    (r_b.cast (by rw [htake_y]) rfl).weaken (by
      have h40 := pigeonPrefixTelStep_h40 hylen hysum hyk
      have hyk_sum_sz : (AlgFormula.sumList F [yk]).size = yk.size + 2 := by
        simp [AlgFormula.sumList, AlgFormula.size]
      have hc0 : (AlgFormula.const (0 : F) : AlgFormula F ((n + 1) * n)).size = 1 := rfl
      have hrb := r_b.size_le
      have h_app : (AlgFormula.sumList F (ykL ++ [yk])).size = (AlgFormula.sumList F (yList.take (k + 1))).size :=
        congrArg (fun l => (AlgFormula.sumList F l).size) htake_y.symm
      dsimp only [ykL, yList] at *
      simp only [List.length_singleton, List.map_singleton, List.sum_singleton, AlgFormula.size, hc0,
        hyk_sum_sz] at h40 hrb h_app ⊢
      omega)
  let r_prod : ∀ b0 : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n)),
      AFRes b0 Pk1 (xk.oneSub.mul Pk) (250 * (n + 2) ^ 2) := fun b0 =>
    let rc := ((afSymmM (afProdListAppend b0 tk [xk.oneSub])).thenTransP fun b2 _ =>
      afCongrMulP (afRefl b2 Pk) (fun b3 _ => afMulOne b3 xk.oneSub)).thenTransP fun b2 _ =>
      afMulComm b2 Pk xk.oneSub
    (rc.cast (by dsimp only [Pk1, prefNot]; rw [htake_o]) rfl).weaken (by
      have htake_len : tk.length ≤ n := by
        rw [List.length_take]; exact le_trans (Nat.min_le_right _ _) (by simp [oneSubList])
      have htake_sum : (tk.map AlgFormula.size).sum ≤ 4 * n := by
        have h1 := list_map_size_sum_le tk 4 fun _ hf => by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hf); rfl
        have := Nat.mul_le_mul_right 4 htake_len; omega
      have hprod_sz : (AlgFormula.prodList F (tk ++ [xk.oneSub])).size ≤ 5 * n + 1 := by rw [← htake_o]; exact hp1
      have hbd := pigeon_prod_step_bound n tk.length (tk.map AlgFormula.size).sum Pk.size
        (AlgFormula.prodList F (tk ++ [xk.oneSub])).size htake_len htake_sum hp hprod_sz
      have hxk_sz : xk.size = 1 := rfl
      have hprod_x : (AlgFormula.prodList F [xk.oneSub]).size = 6 := by
        change (xk.oneSub.mul (.const 1)).size = 6; simp [AlgFormula.oneSub, AlgFormula.size, hxk_sz]
      have hmul_sz : ∀ u v : AlgFormula F ((n + 1) * n), (u.mul v).size = u.size + v.size + 1 := fun _ _ => rfl
      have hpk_eq : (AlgFormula.prodList F tk).size = Pk.size := rfl
      have hxk1 : xk.oneSub.size = 4 := rfl
      have hc1 : (AlgFormula.const (1 : F) : AlgFormula F ((n + 1) * n)).size = 1 := rfl
      simp only [List.length_singleton, List.map_singleton, List.sum_singleton, hmul_sz,
        hpk_eq, hxk1, hc1, hprod_x] at hbd ⊢
      omega)
  let r_step1 := afCongrAddP r_sum fun b1 _ => r_prod b1
  let r_step3 := (r_step1.thenTransP fun b1 _ =>
    afAddAssoc b1 (AlgFormula.sumList F ykL) yk (xk.oneSub.mul Pk)).thenTransP fun b1 _ =>
    afCongrAddP (afRefl b1 (AlgFormula.sumList F ykL)) (fun b2 _ => afUnitComplementMul b2 xk Pk)
  (r_step3.cast (by simp only [ykL, yList, List.map_take, Pk1])
    (by simp only [ykL, yList, List.map_take, Pk])).weaken (by
    have := r_step3.size_le
    have hj_cube : (AlgFormula.sumList F
        (List.take (k + 1) (List.map (yAlg F n i) (List.finRange n)))).size ≤
        6 * (n + 2) ^ 3 := hSk1_cube
    have hxk_sz : xk.size = 1 := rfl
    have hxk1 : xk.oneSub.size = 4 := rfl
    dsimp only [ykL, yList] at *
    simp only [AlgFormula.size] at *
    omega)

private def afPigeonPrefixTel (F : Type) [Field F] {n : Nat}
    (b : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n))) (i : Fin (n + 1)) :
    ∀ (k : Nat), k ≤ n →
      AFRes b
        ((AlgFormula.sumList F (((List.finRange n).take k).map (yAlg F n i))).add (prefNot F n i k))
        (.const 1) (1200 * (k + 1) * (n + 2) ^ 3)
  | 0, _ => (afZeroAdd b (.const 1)).weaken (by
      have := n2_1pow n 3; simp [prefNot, AlgFormula.size]; omega)
  | k + 1, hk =>
      let r_fin := (afPigeonPrefixTelStep F b i k hk).thenTransP fun b1 _ => afPigeonPrefixTel F b1 i k (by omega)
      r_fin.weaken (by
        obtain ⟨h13, h8, h23, h3sq, h4n, _⟩ := n2_3sq_4_le_cube (by omega : 1 ≤ n)
        have hsum_bd1 : (AlgFormula.sumList F (((List.finRange n).take (k + 1)).map (yAlg F n i))).size ≤
            n * (5 * n + 4) + 1 := by
          rw [List.map_take]; exact (yAlg_take_size_bd F n i (k + 1)).2.2
        have hp1 := prefNot_size_le F n i (k + 1)
        have hsq := le_trans (nat_n5n4_le_6sq n) (Nat.mul_le_mul_left 6 h23)
        have hc1 : (AlgFormula.const (1 : F) : AlgFormula F ((n + 1) * n)).size = 1 := rfl
        have : 1200 * (k + 1 + 1) * (n + 2) ^ 3 = 1200 * (k + 1) * (n + 2) ^ 3 + 1200 * (n + 2) ^ 3 := by ring
        have hrfin := r_fin.size_le
        dsimp only [AlgFormula.size] at hrfin ⊢; omega)

private theorem pigeonRowSumOne_bounds {n siSz : Nat} (hS : siSz ≤ n * (5 * n + 4) + 1) :
    1200 * (n + 1) * (n + 2) ^ 3 ≤ 1200 * (n + 2) ^ 4 ∧
    1 ≤ (n + 2) ^ 4 ∧ siSz ≤ 6 * (n + 2) ^ 4 ∧ 5 * n + 1 ≤ 5 * (n + 2) ^ 4 := by
  have h14 := n2_1pow n 4
  have h24 := n2_pow (n := n) (by decide : 2 ≤ 4)
  have hsq : 1200 * (n + 1) * (n + 2) ^ 3 ≤ 1200 * (n + 2) ^ 4 := by
    have := Nat.mul_le_mul_right ((n + 2) ^ 3) (Nat.mul_le_mul_left 1200 (by omega : n + 1 ≤ n + 2))
    have : 1200 * (n + 2) * (n + 2) ^ 3 = 1200 * (n + 2) ^ 4 := by ring
    omega
  have h12 := nat_n5n4_le_6sq n
  have hn4 : n + 2 ≤ (n + 2) ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) (n + 2)
  exact ⟨hsq, h14, le_trans hS (le_trans h12 (Nat.mul_le_mul_left 6 h24)), by omega⟩

private def afPigeonRowSumOne (F : Type) [Field F] {n : Nat}
    (b : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n))) (i : Fin (n + 1)) :
    AFRes b (AlgFormula.sumList F ((List.finRange n).map (yAlg F n i))) (.const 1)
      (1500 * (n + 2) ^ 4) :=
  let r_tel := afPigeonPrefixTel F b i n (le_refl n)
  have hcl : clauseToAlgFormula F (phpTotalityClause n i) = prefNot F n i n :=
    clauseToAlgFormula_phpTotality F n i
  let S_i := AlgFormula.sumList F ((List.finRange n).map (yAlg F n i))
  have htake : ((List.finRange n).take n).map (yAlg F n i) = (List.finRange n).map (yAlg F n i) := by
    rw [List.take_of_length_le (by simp)]
  let r_fin := r_tel.chain fun b1 _ _ htel =>
    let r1 := afSymmM (afAddZero b1 S_i)
    let r2 := r1.thenTransP fun b2 _ =>
      afCongrAddP (afRefl b2 S_i)
        (fun b3 _ => afSymmM ((afAxiomMem b3 (phpTotalityClause_mem_phpCNF n i)).cast hcl rfl))
    r2.thenTransP fun b2 hp2 => by
      have htel' := htel.mono hp2
      rw [htake] at htel'
      exact afUseEq b2 htel'
  r_fin.weaken (by
    have hp := prefNot_size_le F n i n
    have hS : S_i.size ≤ n * (5 * n + 4) + 1 := by
      have h := (yAlg_take_size_bd F n i n).2.2
      rwa [← List.map_take, htake] at h
    have hcl_len : (phpTotalityClause n i).length = n := by
      dsimp only [phpTotalityClause]; rw [List.length_map, List.length_finRange]
    have hc0 : (AlgFormula.const (0 : F) : AlgFormula F ((n + 1) * n)).size = 1 := rfl
    have hc1 : (AlgFormula.const (1 : F) : AlgFormula F ((n + 1) * n)).size = 1 := rfl
    have hsz := r_fin.size_le
    simp only [AlgFormula.size, hcl_len, hc0, hc1] at hsz ⊢
    obtain ⟨hsq, h14, hS4, h5n4⟩ := pigeonRowSumOne_bounds hS
    omega)

private theorem list_flatten_map_eq {α β : Type} (l : List α) (g : α → List β) :
    (l.map g).flatten = l.flatMap g := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih]

private theorem flatMap_swap_perm {α β γ : Type} (f : α → β → γ) :
    ∀ (xs : List α) (ys : List β),
      (xs.flatMap fun a => ys.map (f a)).Perm (ys.flatMap fun b => xs.map (fun a => f a b))
  | [], ys => by
      simp only [List.flatMap_nil]
      induction ys with
      | nil => exact List.Perm.nil
      | cons b bs ih => simp [ih]
  | x :: xs, ys => by
      simp only [List.flatMap_cons]
      have ih := flatMap_swap_perm f xs ys
      refine List.Perm.trans (List.Perm.append_left _ ih) ?_
      clear ih
      induction ys with
      | nil => simp
      | cons b bs ihb =>
          simp only [List.map_cons, List.flatMap_cons, List.cons_append] at ihb ⊢
          refine List.Perm.cons (f x b) ?_
          have hrot : List.Perm
              (bs.map (f x) ++ (xs.map (fun a => f a b) ++ bs.flatMap fun b' => xs.map (fun a => f a b')))
              (xs.map (fun a => f a b) ++ (bs.map (f x) ++ bs.flatMap fun b' => xs.map (fun a => f a b'))) := by
            rw [← List.append_assoc, ← List.append_assoc]
            exact List.Perm.append_right (bs.flatMap fun b' => xs.map (fun a => f a b'))
              (@List.perm_append_comm _ (bs.map (f x)) (xs.map (fun a => f a b)))
          exact List.Perm.trans hrot (List.Perm.append_left (xs.map (fun a => f a b)) ihb)

private structure RowSumState (F : Type) [Field F] {n : Nat}
    (b0 : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n))) (k : Nat) where
  b : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n))
  pref : b0.IsPrefix b
  size_le : b.size ≤ b0.size + 1500 * k * (n + 2) ^ 4
  hrow : ∀ i : Fin (n + 1), i.val < k →
    Σ' p, b.HasEq p (AlgFormula.sumList F ((List.finRange n).map (yAlg F n i))) (.const 1)

private def afBuildAllRowSums (F : Type) [Field F] {n : Nat}
    (b : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n))) :
    ∀ k : Nat, k ≤ n + 1 → RowSumState F b k
  | 0, _ => ⟨b, AlgFregeBuilder.IsPrefix.refl b, by simp, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, hk =>
      let prev := afBuildAllRowSums F b k (by omega)
      let i0 : Fin (n + 1) := ⟨k, hk⟩
      let r := afPigeonRowSumOne F prev.b i0
      ⟨r.b, prev.pref.trans r.pref,
        step_size_acc b.size prev.b.size r.b.size _ _ _ prev.size_le r.size_le (by ring),
        fun i hi =>
          if hlt : i.val < k then let p := prev.hrow i hlt; ⟨p.1, p.2.mono r.pref⟩
          else by have heq : i = i0 := Fin.ext (by dsimp only [i0]; omega); subst heq; exact ⟨r.idx, r.hasEq⟩⟩

private theorem list_map_size_le_pair_sum {R : Type} {n : Nat} {α : Type}
    (f g : α → AlgFormula R n) : ∀ xs : List α,
    ((xs.map f).map AlgFormula.size).sum ≤ (xs.map fun x => (f x).size + (g x).size + 1).sum ∧
    ((xs.map g).map AlgFormula.size).sum ≤ (xs.map fun x => (f x).size + (g x).size + 1).sum ∧
    xs.length ≤ (xs.map fun x => (f x).size + (g x).size + 1).sum
  | [] => by simp
  | x :: xs => by
      obtain ⟨h1, h2, h3⟩ := list_map_size_le_pair_sum f g xs
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

private def afSumListCongrMap {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    {α : Type} (b : AlgFregeBuilder R axioms) (f g : α → AlgFormula R n) :
    ∀ (xs : List α), (∀ a ∈ xs, Σ' i, b.HasEq i (f a) (g a)) →
      AFRes b (AlgFormula.sumList R (xs.map f)) (AlgFormula.sumList R (xs.map g))
        (8 * ((xs.map fun a => (f a).size + (g a).size + 1).sum + 2) * (xs.length + 2) + 10)
  | [], _ => (afRefl b (.const 0)).weaken (by simp [AlgFormula.size])
  | a :: xs, ha =>
      let h1 := ha a List.mem_cons_self
      let r_tl := afSumListCongrMap b f g xs (fun x hx => ha x (List.mem_cons_of_mem a hx))
      let r2 := afCongrAdd r_tl.b (h1.2.mono r_tl.pref) r_tl.hasEq
      { b := r2.b, idx := r2.idx, pref := r_tl.pref.trans r2.pref,
        hasEq := r2.hasEq,
        size_le := by
          let S := (xs.map fun x => (f x).size + (g x).size + 1).sum
          have hs1 := r_tl.size_le
          have hs2 := r2.size_le
          have hszf := AlgFormula.size_sumList (xs.map f)
          have hszg := AlgFormula.size_sumList (xs.map g)
          rw [List.length_map] at hszf hszg
          obtain ⟨hsf, hsg, hlen_sum⟩ := list_map_size_le_pair_sum f g xs
          simp only [List.map_cons, List.sum_cons, List.length_cons, AlgFormula.sumList, AlgFormula.size] at *
          have hxp : 8 * ((f a).size + (g a).size + 1 + S + 2) * (xs.length + 1 + 2) =
              8 * (S + 2) * (xs.length + 2) + 8 * ((f a).size + (g a).size + 1) * (xs.length + 2) +
              8 * ((f a).size + (g a).size + 1 + S + 2) := by ring
          have hlin : (f a).size + (g a).size + 1 ≤ ((f a).size + (g a).size + 1) * (xs.length + 2) :=
            Nat.le_mul_of_pos_right _ (by omega)
          dsimp only [S] at hxp
          rw [hxp]
          omega }

private theorem totalHoleSumEq_pair_sum_le (F : Type) [Zero F] [One F] (n : Nat) :
    ((List.finRange (n + 1)).map fun i =>
      (AlgFormula.sumList F ((List.finRange n).map (yAlg F n i))).size +
        (AlgFormula.const (1 : F) : AlgFormula F ((n + 1) * n)).size + 1).sum ≤
      (n + 1) * (n * (5 * n + 4) + 3) := by
  have hstep : ∀ is : List (Fin (n + 1)),
      (is.map fun i => (AlgFormula.sumList F ((List.finRange n).map (yAlg F n i))).size +
        (AlgFormula.const (1 : F) : AlgFormula F ((n + 1) * n)).size + 1).sum ≤
        is.length * (n * (5 * n + 4) + 3) := by
    intro is
    induction is with
    | nil => simp
    | cons i is ih =>
        have ha := list_map_size_sum_le ((List.finRange n).map (yAlg F n i)) (5 * n + 3) fun _ hy => by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy; exact yAlg_size_le F n i j
        rw [List.length_map, List.length_finRange] at ha
        have hsz := AlgFormula.size_sumList ((List.finRange n).map (yAlg F n i))
        rw [List.length_map, List.length_finRange] at hsz
        have : n * (5 * n + 4) = n * (5 * n + 3) + n := by ring
        have hc1 : (AlgFormula.const (1 : F) : AlgFormula F ((n + 1) * n)).size = 1 := rfl
        have : n * (5 * n + 4) + 3 + is.length * (n * (5 * n + 4) + 3) =
            (is.length + 1) * (n * (5 * n + 4) + 3) := by ring
        simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  simpa [List.length_finRange] using hstep (List.finRange (n + 1))

private theorem totalHoleSumEq_rsum1_bounds {n pSum sumF sumG : Nat}
    (hpSum : pSum ≤ (n + 1) * (n * (5 * n + 4) + 3))
    (hsumF : sumF ≤ (n + 1) * (n * (5 * n + 4) + 3)) (hsumG : sumG = n + 1) :
    sumF ≤ 5 * (n + 2) ^ 4 ∧ sumG ≤ (n + 2) ^ 4 ∧ n + 1 ≤ (n + 2) ^ 4 ∧
    8 * (pSum + 2) * (n + 1 + 2) ≤ 96 * (n + 2) ^ 4 ∧
    40 * (n + 1 + 1) ^ 2 = 40 * (n + 2) ^ 2 ∧ (n + 2) ^ 2 ≤ (n + 2) ^ 4 ∧ 1 ≤ (n + 2) ^ 4 := by
  have h54 : n * (5 * n + 4) + 3 ≤ 5 * (n + 2) ^ 2 := by
    have : 5 * (n + 2) ^ 2 = 5 * n ^ 2 + 20 * n + 20 := by ring
    have : n * (5 * n + 4) + 3 = 5 * n ^ 2 + 4 * n + 3 := by ring
    omega
  have mk3 : ∀ s, s ≤ (n + 1) * (n * (5 * n + 4) + 3) → s ≤ 5 * (n + 2) ^ 3 := fun s hs => by
    have := le_trans hs (Nat.mul_le_mul (by omega : n + 1 ≤ n + 2) h54)
    have : (n + 2) * (5 * (n + 2) ^ 2) = 5 * (n + 2) ^ 3 := by ring
    omega
  have hp2 := mk3 pSum hpSum
  have hf2 := mk3 sumF hsumF
  have h23 := n2_2pow n 3
  have h34 := n2_pow (n := n) (by decide : 3 ≤ 4)
  have h14 := n2_1pow n 4
  have hn4 := Nat.le_self_pow (by decide : 4 ≠ 0) (n + 2)
  have h8 : 8 * (pSum + 2) * (n + 1 + 2) ≤ 96 * (n + 2) ^ 4 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 8 (by omega : pSum + 2 ≤ 6 * (n + 2) ^ 3))
      (by omega : n + 1 + 2 ≤ 2 * (n + 2))
    have : 8 * (6 * (n + 2) ^ 3) * (2 * (n + 2)) = 96 * (n + 2) ^ 4 := by ring
    omega
  exact ⟨le_trans hf2 (Nat.mul_le_mul_left 5 h34), by omega, by omega, h8,
    by ring, n2_pow (by decide), h14⟩

private theorem totalHoleSumEq_flat_sums (F : Type) [Zero F] [One F] (n : Nat)
    (rows cols : List (List (AlgFormula F ((n + 1) * n))))
    (hrows : rows = (List.finRange (n + 1)).map fun i => (List.finRange n).map (yAlg F n i))
    (hcols : cols = (List.finRange n).map fun j => (List.finRange (n + 1)).map fun i => yAlg F n i j)
    (hperm : rows.flatten.Perm cols.flatten) :
    cols.length = n ∧ rows.length = n + 1 ∧
    cols.flatten.length = n * (n + 1) ∧ rows.flatten.length = (n + 1) * n ∧
    (cols.flatten.map AlgFormula.size).sum ≤ n * (n + 1) * (5 * n + 3) ∧
    (rows.flatten.map AlgFormula.size).sum ≤ n * (n + 1) * (5 * n + 3) := by
  have hcols_len : cols.length = n := by rw [hcols]; simp
  have hrows_len : rows.length = n + 1 := by rw [hrows]; simp
  have hcf_len : cols.flatten.length = n * (n + 1) := by
    rw [hcols, list_flatten_map_eq]
    have hfm : ∀ l : List (Fin n),
        (l.flatMap fun j => (List.finRange (n + 1)).map (fun i => yAlg F n i j)).length =
          l.length * (n + 1) := by
      intro l
      induction l with
      | nil => simp
      | cons j js ih =>
          rw [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange, ih,
            List.length_cons, Nat.succ_mul, Nat.add_comm]
    rw [hfm (List.finRange n), List.length_finRange]
  have hrf_len : rows.flatten.length = (n + 1) * n := by
    rw [hperm.length_eq, hcf_len, Nat.mul_comm]
  have hcf_sum : (cols.flatten.map AlgFormula.size).sum ≤ n * (n + 1) * (5 * n + 3) := by
    have hmem : ∀ f ∈ cols.flatten, f.size ≤ 5 * n + 3 := by
      intro f hf; rw [hcols] at hf
      obtain ⟨l, hl, hfl⟩ := List.mem_flatten.mp hf
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hfl
      exact yAlg_size_le F n i j
    have h1 := list_map_size_sum_le cols.flatten (5 * n + 3) hmem
    rwa [hcf_len] at h1
  have hrf_sum : (rows.flatten.map AlgFormula.size).sum ≤ n * (n + 1) * (5 * n + 3) := by
    rw [(hperm.map AlgFormula.size).sum_eq]; exact hcf_sum
  exact ⟨hcols_len, hrows_len, hcf_len, hrf_len, hcf_sum, hrf_sum⟩

private theorem totalHoleSumEq_size_bound {n bSz stB s1B finB cSum cLen cfSum cfLen rSum rLen rfSum rfLen
    cmlSz rmlSz cflSz rflSz : Nat}
    (hs_rows : stB ≤ bSz + 1500 * (n + 1) * (n + 2) ^ 4)
    (hs_sum1 : s1B ≤ stB + 200 * (n + 2) ^ 4)
    (hcLen : cLen = n) (hrLen : rLen = n + 1)
    (hcfLen : cfLen = n * (n + 1)) (hrfLen : rfLen = (n + 1) * n)
    (hcfSum : cfSum ≤ n * (n + 1) * (5 * n + 3)) (hrfSum : rfSum ≤ n * (n + 1) * (5 * n + 3))
    (hs_col : cmlSz = cSum + cLen + 1) (hs_row : rmlSz = rSum + rLen + 1)
    (hs_cf : cflSz = cfSum + cfLen + 1) (hs_rf : rflSz = rfSum + rfLen + 1)
    (hm_c : cSum ≤ cfSum + cfLen + cLen) (hm_r : rSum ≤ rfSum + rfLen + rLen)
    (hs4 : finB ≤ s1B + (100 * (cfSum + cfLen + cLen + 2) ^ 3 +
      ((60 * (rfSum + rfLen + 2) * (rfLen + 2) * (rfLen + 2) + 10) + cflSz + rflSz + 1) +
      cmlSz + rflSz + 1 + (100 * (rfSum + rfLen + rLen + 2) ^ 3 + rflSz + rmlSz + 1) +
      cmlSz + rmlSz + 1 + 0 + cmlSz + 1 + 1)) :
    finB ≤ bSz + 500000 * (n + 2) ^ 9 := by
  have hnn1 : n * (n + 1) ≤ (n + 2) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hsum_le : n * (n + 1) * (5 * n + 3) ≤ 5 * (n + 2) ^ 3 := by
    have := Nat.mul_le_mul hnn1 (by omega : 5 * n + 3 ≤ 5 * (n + 2))
    have : (n + 2) ^ 2 * (5 * (n + 2)) = 5 * (n + 2) ^ 3 := by ring
    omega
  have : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
  have : n * (n + 1) = n ^ 2 + n := by ring
  have : (n + 1) * n = n ^ 2 + n := by ring
  have h23 : 2 * (n + 2) ^ 2 ≤ (n + 2) ^ 3 := by
    have := Nat.mul_le_mul_right ((n + 2) ^ 2) (by omega : 2 ≤ n + 2)
    have : (n + 2) * (n + 2) ^ 2 = (n + 2) ^ 3 := by ring
    omega
  have h39 := n2_pow (n := n) (by decide : 3 ≤ 9)
  have h09 := n2_1pow n 9
  have hcube : ∀ x, x ≤ 6 * (n + 2) ^ 3 → 100 * x ^ 3 ≤ 21600 * (n + 2) ^ 9 := fun x hx => by
    have := Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left hx 3)
    have : 100 * (6 * (n + 2) ^ 3) ^ 3 = 21600 * (n + 2) ^ 9 := by ring
    omega
  have hcC := hcube (cfSum + cfLen + cLen + 2) (by simp only [hcfLen, hcLen] at hm_c hcfSum ⊢; omega)
  have hcR := hcube (rfSum + rfLen + rLen + 2) (by simp only [hrfLen, hrLen] at hm_r hrfSum ⊢; omega)
  have hperm : 60 * (rfSum + rfLen + 2) * (rfLen + 2) * (rfLen + 2) + 10 ≤ 400000 * (n + 2) ^ 9 := by
    have hsum3 : rfSum + rfLen + 2 ≤ 6 * (n + 2) ^ 3 := by simp only [hrfLen] at hrfSum ⊢; omega
    have hl2 : rfLen + 2 ≤ (n + 2) ^ 2 := by rw [hrfLen]; omega
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 60 hsum3) hl2) hl2
    have : 60 * (6 * (n + 2) ^ 3) * (n + 2) ^ 2 * (n + 2) ^ 2 = 360 * (n + 2) ^ 7 := by ring
    have := Nat.mul_le_mul_left 400000 (n2_pow (n := n) (by decide : 7 ≤ 9)); have := n2_1pow n 7; omega
  have h1500 : 1500 * (n + 1) * (n + 2) ^ 4 ≤ 1500 * (n + 2) ^ 9 := by
    have := Nat.mul_le_mul_right ((n + 2) ^ 4) (Nat.mul_le_mul_left 1500 (by omega : n + 1 ≤ n + 2))
    have : 1500 * (n + 2) * (n + 2) ^ 4 = 1500 * (n + 2) ^ 5 := by ring
    have := Nat.mul_le_mul_left 1500 (n2_pow (n := n) (by decide : 5 ≤ 9)); omega
  have h200 := Nat.mul_le_mul_left 200 (n2_pow (n := n) (by decide : 4 ≤ 9))
  have hcml : cmlSz ≤ 10 * (n + 2) ^ 9 := le_trans (by have := n2_self_sq n; simp only [hcLen, hcfLen] at *; omega)
    (Nat.mul_le_mul_left 10 h39)
  have hrml : rmlSz ≤ 10 * (n + 2) ^ 9 := le_trans (by have := n2_self_sq n; simp only [hrLen, hrfLen] at *; omega)
    (Nat.mul_le_mul_left 10 h39)
  have hcfl : cflSz ≤ 6 * (n + 2) ^ 9 := le_trans (by simp only [hcfLen] at hs_cf; omega)
    (Nat.mul_le_mul_left 6 h39)
  have hrfl : rflSz ≤ 6 * (n + 2) ^ 9 := le_trans (by simp only [hrfLen] at hs_rf; omega)
    (Nat.mul_le_mul_left 6 h39)
  omega

private noncomputable def afTotalHoleSumEq (F : Type) [Field F] {n : Nat}
    (b : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n))) :
    AFRes b (prefHoleSum F n n) (.const ((n + 1 : Nat) : F)) (500000 * (n + 2) ^ 9) :=
  let rows : List (List (AlgFormula F ((n + 1) * n))) :=
    (List.finRange (n + 1)).map fun i => (List.finRange n).map (yAlg F n i)
  let cols : List (List (AlgFormula F ((n + 1) * n))) :=
    (List.finRange n).map fun j => (List.finRange (n + 1)).map fun i => yAlg F n i j
  let stRows := afBuildAllRowSums F b (n + 1) (le_refl _)
  let fRow : Fin (n + 1) → AlgFormula F ((n + 1) * n) :=
    fun i => AlgFormula.sumList F ((List.finRange n).map (yAlg F n i))
  let gOne : Fin (n + 1) → AlgFormula F ((n + 1) * n) := fun _ => .const 1
  have hfst_rows : (List.finRange (n + 1)).map fRow = rows.map (AlgFormula.sumList F) := by
    dsimp only [rows, fRow]; rw [List.map_map]; rfl
  have hsnd_rep : (List.finRange (n + 1)).map gOne = List.replicate (n + 1) (.const 1) := by
    dsimp only [gOne]; simp [List.map_const', List.length_finRange]
  have hperm_flat : rows.flatten.Perm cols.flatten := by
    simp only [rows, cols, list_flatten_map_eq]
    exact flatMap_swap_perm (yAlg F n) (List.finRange (n + 1)) (List.finRange n)
  have hcol_eq : AlgFormula.sumList F (cols.map (AlgFormula.sumList F)) = prefHoleSum F n n := by
    dsimp only [cols, prefHoleSum, holeSum]
    rw [List.take_of_length_le (by simp), List.map_map]; rfl
  let r1 := afSumListCongrMap stRows.b fRow gOne (List.finRange (n + 1)) fun i _ => stRows.hrow i i.isLt
  let r_sum1 : AFRes stRows.b (AlgFormula.sumList F (rows.map (AlgFormula.sumList F)))
      (.const ((n + 1 : Nat) : F)) (200 * (n + 2) ^ 4) :=
    let rf := r1.thenTransP fun b1 _ => (afSumListConstOne b1 (n + 1)).cast (by rw [← hsnd_rep]) rfl
    (rf.cast (congrArg (AlgFormula.sumList F) hfst_rows) rfl).weaken (by
      have hs1 := rf.size_le
      have hpsum : (((List.finRange (n + 1)).map fRow).map AlgFormula.size).sum ≤
          (n + 1) * (n * (5 * n + 4) + 3) :=
        le_trans (list_map_size_le_pair_sum fRow gOne (List.finRange (n + 1))).1 (totalHoleSumEq_pair_sum_le F n)
      have hreps : (((List.finRange (n + 1)).map gOne).map AlgFormula.size).sum = n + 1 := by
        rw [hsnd_rep]; simp [AlgFormula.size]
      have hc : (AlgFormula.const ((n + 1 : Nat) : F) : AlgFormula F ((n + 1) * n)).size = 1 := rfl
      have hs_f := AlgFormula.size_sumList ((List.finRange (n + 1)).map fRow)
      rw [List.length_map, List.length_finRange] at hs_f
      have hfinlen : (List.finRange (n + 1)).length = n + 1 := List.length_finRange
      dsimp only [AlgFormula.size] at hs1 ⊢
      obtain ⟨hF4, hG4, hn4, h8b, h40b, h24, h14⟩ :=
        totalHoleSumEq_rsum1_bounds (totalHoleSumEq_pair_sum_le F n) hpsum hreps
      have h8b' : 8 * (((List.finRange (n + 1)).map fun a => (fRow a).size + (gOne a).size + 1).sum + 2) *
          ((List.finRange (n + 1)).length + 2) ≤ 96 * (n + 2) ^ 4 := by
        dsimp only [fRow, gOne]; rw [hfinlen]; exact h8b
      omega)
  let r_chain := afSumListFlatten r_sum1.b cols
  let r_perm := r_chain.thenTransP fun b1 _ => afSymmM (afSumListPerm b1 hperm_flat)
  let r_flat := r_perm.thenTransP fun b1 _ => afSymmM (afSumListFlatten b1 rows)
  let r_fin := r_flat.thenTransP fun b1 hp1 => afUseEq b1 (r_sum1.hasEq.mono hp1)
  { b := r_fin.b, idx := r_fin.idx,
    pref := stRows.pref.trans (r_sum1.pref.trans r_fin.pref),
    hasEq := (r_fin.cast hcol_eq rfl).hasEq,
    size_le := by
      obtain ⟨hcols_len, hrows_len, hcf_len, hrf_len, hcf_sum, hrf_sum⟩ :=
        totalHoleSumEq_flat_sums F n rows cols rfl rfl hperm_flat
      have hs4 := r_fin.size_le
      dsimp only [AlgFormula.size] at hs4
      have hs_col := AlgFormula.size_sumList (cols.map (AlgFormula.sumList F))
      have hs_row := AlgFormula.size_sumList (rows.map (AlgFormula.sumList F))
      rw [List.length_map] at hs_col hs_row
      exact totalHoleSumEq_size_bound stRows.size_le r_sum1.size_le
        hcols_len hrows_len hcf_len hrf_len hcf_sum hrf_sum hs_col hs_row
        (AlgFormula.size_sumList cols.flatten) (AlgFormula.size_sumList rows.flatten)
        (sum_map_sumList_le cols) (sum_map_sumList_le rows) hs4 }

/-! ## Section 4: Falling-Factorial Annihilator `∏_{s ≤ k} (S_k - s) = 0` and Poly-Size `PHP_n` Refutation -/

private theorem fallingProd_size_le {F : Type} [CommRing F] {N : Nat}
    (S : AlgFormula F N) (m : Nat) :
    (fallingProd F S m).size ≤ (m + 1) * (S.size + 5) := by
  dsimp only [fallingProd]
  rw [AlgFormula.size_prodList, List.length_map, List.length_range]
  have h1 := list_map_size_sum_le ((List.range (m + 1)).map fun s : Nat => S.sub (.const (s : F)))
    (S.size + 3) fun f hf => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hf
      have hc : (AlgFormula.const (s : F) : AlgFormula F N).size = 1 := rfl
      simp only [AlgFormula.sub, AlgFormula.size]; omega
  rw [List.length_map, List.length_range] at h1
  have hmul : (m + 1) * (S.size + 3) + (m + 1) + 1 ≤ (m + 1) * (S.size + 5) := by
    have : (m + 1) * (S.size + 5) = (m + 1) * (S.size + 3) + 2 * (m + 1) := by ring
    omega
  omega

private def shiftedFallingProd (F : Type) [CommRing F] {N : Nat}
    (S Y : AlgFormula F N) (m : Nat) : AlgFormula F N :=
  AlgFormula.prodList F ((List.range (m + 1)).map fun s : Nat => (S.add Y).sub (.const ((s + 1 : Nat) : F)))

private theorem shiftedFallingProd_size_le {F : Type} [CommRing F] {N : Nat}
    (S Y : AlgFormula F N) (m : Nat) :
    (shiftedFallingProd F S Y m).size ≤ (m + 1) * (S.size + Y.size + 6) := by
  dsimp only [shiftedFallingProd]
  rw [AlgFormula.size_prodList, List.length_map, List.length_range]
  have h1 := list_map_size_sum_le
    ((List.range (m + 1)).map fun s : Nat => (S.add Y).sub (.const ((s + 1 : Nat) : F)))
    (S.size + Y.size + 4) fun f hf => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hf
      have hc : (AlgFormula.const ((s + 1 : Nat) : F) : AlgFormula F N).size = 1 := rfl
      simp only [AlgFormula.sub, AlgFormula.size]; omega
  rw [List.length_map, List.length_range] at h1
  have hmul : (m + 1) * (S.size + Y.size + 4) + (m + 1) + 1 ≤
      (m + 1) * (S.size + Y.size + 6) := by
    have : (m + 1) * (S.size + Y.size + 6) =
        (m + 1) * (S.size + Y.size + 4) + 2 * (m + 1) := by ring
    omega
  omega

private theorem mul_pow3_add_le (n a c : Nat) (hc : c ≤ 32) :
    (n + 2) * (a * (n + 2) ^ 3 + c) ≤ (a + 4) * (n + 2) ^ 4 := by
  have h8 := n2_2pow n 3
  calc (n + 2) * (a * (n + 2) ^ 3 + c)
      ≤ (n + 2) * (a * (n + 2) ^ 3 + 4 * (n + 2) ^ 3) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left (by omega) _)
    _ = (a + 4) * (n + 2) ^ 4 := by ring

private theorem fallingProd_size_le_pow4 {F : Type} [CommRing F] {N : Nat}
    {S : AlgFormula F N} {k n a : Nat} (hk : k + 1 ≤ n + 2) (hS : S.size ≤ a * (n + 2) ^ 3) :
    (fallingProd F S k).size ≤ (a + 4) * (n + 2) ^ 4 := by
  have h1 : (k + 1) * (S.size + 5) ≤ (n + 2) * (a * (n + 2) ^ 3 + 5) :=
    Nat.mul_le_mul hk (Nat.add_le_add_right hS 5)
  exact le_trans (fallingProd_size_le S k) (le_trans h1 (mul_pow3_add_le n a 5 (by decide)))

private theorem shiftedFallingProd_size_le_pow4 {F : Type} [CommRing F] {N : Nat}
    {S Y : AlgFormula F N} {k n : Nat} (hk : k + 1 ≤ n + 2)
    (hSY : S.size + Y.size ≤ 16 * (n + 2) ^ 3) :
    (shiftedFallingProd F S Y k).size ≤ 20 * (n + 2) ^ 4 := by
  have h1 : (k + 1) * (S.size + Y.size + 6) ≤ (n + 2) * (16 * (n + 2) ^ 3 + 6) :=
    Nat.mul_le_mul hk (Nat.add_le_add_right hSY 6)
  exact le_trans (shiftedFallingProd_size_le S Y k) (le_trans h1 (mul_pow3_add_le n 16 6 (by decide)))

private theorem fallingProd_succ_left_eq {F : Type} [CommRing F] {N : Nat}
    (S Y : AlgFormula F N) (m : Nat) :
    fallingProd F (S.add Y) (m + 1) =
      ((S.add Y).sub (.const ((0 : Nat) : F))).mul (shiftedFallingProd F S Y m) := by
  dsimp only [fallingProd, shiftedFallingProd]
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

private theorem fallingProdSuccRight_bounds {m tSz xsSum pxsSz pxs1Sz : Nat}
    (hT1 : 1 ≤ tSz) (hxs : xsSum ≤ (m + 1) * (tSz + 3))
    (hPxs : pxsSz ≤ (m + 1) * (tSz + 5)) (hpl : pxs1Sz ≤ (m + 2) * (tSz + 5)) :
    let V := (m + 2) ^ 2 * (tSz + 6)
    40 * (m + 1 + 1) * (xsSum + (tSz + 3) + (m + 1) + 1 + 3) ≤ 80 * V ∧
    pxsSz ≤ V ∧ pxs1Sz ≤ V ∧ tSz + 6 ≤ V ∧ 28 ≤ V ∧
    1 ≤ V ∧ 80 * V = 80 * (m + 2) ^ 2 * (tSz + 6) ∧
    80 * (m + 2) ^ 2 * (tSz + 6) + 40 * V = 120 * (m + 2) ^ 2 * (tSz + 6) := by
  intro V
  have : xsSum + (tSz + 3) + (m + 1) + 1 + 3 ≤ 2 * (m + 2) * (tSz + 6) := by
    have : (m + 1) * (tSz + 3) + (tSz + 3) + (m + 1) + 4 = (m + 2) * (tSz + 4) + 3 := by ring
    have := Nat.mul_le_mul_left (m + 2) (by omega : 2 ≤ tSz + 6)
    have : (m + 2) * (tSz + 4) + (m + 2) * 2 = (m + 2) * (tSz + 6) := by ring
    have : 2 * (m + 2) * (tSz + 6) = (m + 2) * (tSz + 6) + (m + 2) * (tSz + 6) := by ring
    omega
  have h40 : 40 * (m + 1 + 1) * (xsSum + (tSz + 3) + (m + 1) + 1 + 3) ≤ 80 * V := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 40 (by omega : m + 1 + 1 ≤ m + 2)) this
    have : 40 * (m + 2) * (2 * (m + 2) * (tSz + 6)) = 80 * V := by ring
    omega
  have h_m := n2_self_sq m
  exact ⟨h40, le_trans hPxs (Nat.mul_le_mul (le_trans (by omega) h_m) (by omega : tSz + 5 ≤ tSz + 6)),
    le_trans hpl (Nat.mul_le_mul h_m (by omega : tSz + 5 ≤ tSz + 6)), Nat.le_mul_of_pos_left _ (by omega),
    Nat.mul_le_mul (n2_2pow m 2) (by omega : 7 ≤ tSz + 6), Nat.mul_pos (n2_1pow m 2) (by omega),
    by ring, by ring⟩

private def afFallingProdSuccRight {F : Type} [CommRing F] {N : Nat} {axioms : List (AlgFormula F N)}
    (b : AlgFregeBuilder F axioms) (T : AlgFormula F N) (m : Nat) :
    AFRes b (fallingProd F T (m + 1)) ((fallingProd F T m).mul (T.sub (.const ((m + 1 : Nat) : F))))
      (120 * (m + 2) ^ 2 * (T.size + 6)) :=
  let fm1 := T.sub (.const ((m + 1 : Nat) : F))
  let xs := (List.range (m + 1)).map fun s : Nat => T.sub (.const (s : F))
  let ra := afSymmM (afProdListAppend b xs [fm1])
  let rb := ra.thenTransP fun b1 _ =>
    afCongrMulP (afRefl b1 (AlgFormula.prodList F xs)) (fun b2 _ => afMulOne b2 fm1)
  have hlist : (List.range (m + 2)).map (fun s : Nat => T.sub (.const (s : F))) = xs ++ [fm1] := by
    rw [List.range_succ, List.map_append]; rfl
  (rb.cast (by dsimp only [fallingProd]; rw [hlist]) rfl).weaken (by
    have hxs_len : xs.length = m + 1 := by simp [xs]
    have hxs_sum : (xs.map AlgFormula.size).sum ≤ (m + 1) * (T.size + 3) := by
      have h1 := list_map_size_sum_le xs (T.size + 3) fun _ hf => by
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hf
        have hc : (AlgFormula.const (s : F) : AlgFormula F N).size = 1 := rfl
        simp only [AlgFormula.sub, AlgFormula.size]; omega
      rwa [hxs_len] at h1
    have hfm1 : fm1.size = T.size + 3 := by
      have hc : (AlgFormula.const ((m + 1 : Nat) : F) : AlgFormula F N).size = 1 := rfl
      simp [fm1, AlgFormula.sub, AlgFormula.size, hc]
    have hPxs : (AlgFormula.prodList F xs).size ≤ (m + 1) * (T.size + 5) := fallingProd_size_le T m
    have hc1 : (AlgFormula.const (1 : F) : AlgFormula F N).size = 1 := rfl
    have hPxs1 : (AlgFormula.prodList F [fm1]).size = T.size + 5 := by simp [AlgFormula.size_prodList, hfm1]
    have hpl : (AlgFormula.prodList F (xs ++ [fm1])).size ≤ (m + 2) * (T.size + 5) := by
      rw [← hlist]; exact fallingProd_size_le T (m + 1)
    have hra := ra.size_le
    have hrb := rb.size_le
    simp only [List.length_singleton, List.map_singleton, List.sum_singleton,
      hPxs1, AlgFormula.size, hxs_len, hfm1, hc1] at hra hrb ⊢
    obtain ⟨h40, hpxs_v, hpxs1_v, ht_v, h28, h1v, h80v, h120v⟩ :=
      fallingProdSuccRight_bounds T.one_le_size hxs_sum hPxs hpl
    have hT1 := T.one_le_size; omega)

private theorem fallingProdCongr_comb_bounds {m t1 t2 f1Sz f2Sz : Nat}
    (hf1 : f1Sz ≤ (m + 1) * (t1 + 5)) (hf2 : f2Sz ≤ (m + 1) * (t2 + 5)) :
    f1Sz ≤ (m + 2) * (t1 + t2 + 6) ∧
    f2Sz ≤ (m + 2) * (t1 + t2 + 6) ∧
    t1 + t2 + 6 ≤ (m + 2) * (t1 + t2 + 6) :=
  ⟨le_trans hf1 (Nat.mul_le_mul (by omega : m + 1 ≤ m + 2) (by omega : t1 + 5 ≤ t1 + t2 + 6)),
   le_trans hf2 (Nat.mul_le_mul (by omega : m + 1 ≤ m + 2) (by omega : t2 + 5 ≤ t1 + t2 + 6)),
   Nat.le_mul_of_pos_left _ (by omega)⟩

private theorem fallingProdCongr_step_bounds {m t1 t2 f1Sz f2Sz f1'Sz f2'Sz : Nat}
    (h1 : 1 ≤ t1) (h2 : 1 ≤ t2) (hf1 : f1Sz ≤ (m + 1) * (t1 + 5)) (hf2 : f2Sz ≤ (m + 1) * (t2 + 5))
    (hf1' : f1'Sz ≤ (m + 2) * (t1 + 5)) (hf2' : f2'Sz ≤ (m + 2) * (t2 + 5)) :
    let W := t1 + t2 + 6
    8 ≤ W ∧
    120 * (m + 2) ^ 2 * (t1 + 6) ≤ 120 * (m + 2) ^ 2 * W ∧
    120 * (m + 2) ^ 2 * (t2 + 6) ≤ 120 * (m + 2) ^ 2 * W ∧
    f1Sz ≤ (m + 2) * W ∧ f2Sz ≤ (m + 2) * W ∧
    f1'Sz ≤ (m + 2) * W ∧ f2'Sz ≤ (m + 2) * W ∧
    W ≤ (m + 2) * W ∧
    (m + 2) * W ≤ (m + 2) ^ 2 * W ∧
    120 * ((m + 2) ^ 2 * W) = 120 * (m + 2) ^ 2 * W ∧
    1200 * ((m + 2) ^ 2 * W) = 1200 * (m + 2) ^ 2 * W ∧
    1200 * ((m + 2) * W) = 1200 * (m + 2) * W ∧
    12 * ((m + 2) * W) = 12 * (m + 2) * W ∧
    400 * (m + 1 + 2) ^ 3 * W =
      400 * (m + 2) ^ 3 * W + 1200 * (m + 2) ^ 2 * W + 1200 * (m + 2) * W + 400 * W := by
  intro W
  have hm3 : 1 ≤ (m + 2) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have h_m : m + 2 ≤ (m + 2) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
  refine ⟨by omega,
    Nat.mul_le_mul_left _ (by omega : t1 + 6 ≤ W),
    Nat.mul_le_mul_left _ (by omega : t2 + 6 ≤ W),
    le_trans hf1 (Nat.mul_le_mul (by omega : m + 1 ≤ m + 2) (by omega : t1 + 5 ≤ W)),
    le_trans hf2 (Nat.mul_le_mul (by omega : m + 1 ≤ m + 2) (by omega : t2 + 5 ≤ W)),
    le_trans hf1' (Nat.mul_le_mul (by omega : m + 2 ≤ m + 2) (by omega : t1 + 5 ≤ W)),
    le_trans hf2' (Nat.mul_le_mul (by omega : m + 2 ≤ m + 2) (by omega : t2 + 5 ≤ W)),
    Nat.le_mul_of_pos_left _ (by omega),
    Nat.mul_le_mul_right W h_m, by ring, by ring, by ring, by ring, by ring⟩

private def afFallingProdCongr_step {F : Type} [CommRing F] {N : Nat} {axioms : List (AlgFormula F N)}
    (b : AlgFregeBuilder F axioms) {i0 : Nat} {T₁ T₂ : AlgFormula F N}
    (hT : b.HasEq i0 T₁ T₂) (m : Nat)
    (hIH : ∀ b1 : AlgFregeBuilder F axioms, b.IsPrefix b1 → b1.HasEq i0 T₁ T₂ →
      AFRes b1 (fallingProd F T₁ m) (fallingProd F T₂ m) (400 * (m + 2) ^ 3 * (T₁.size + T₂.size + 6))) :
    AFRes b (fallingProd F T₁ (m + 1)) (fallingProd F T₂ (m + 1))
      (400 * (m + 1 + 2) ^ 3 * (T₁.size + T₂.size + 6)) :=
  let r_eq2 := (afFallingProdSuccRight b T₁ m).thenTransP fun b1 hp1 =>
    let r_ih := hIH b1 hp1 (hT.mono hp1)
    let r_fac := afCongrAddP (afUseEq r_ih.b (hT.mono (hp1.trans r_ih.pref)))
      (fun b2 _ => afRefl b2 (.neg (.const ((m + 1 : Nat) : F))))
    let r_both := afCongrMul r_fac.b (r_ih.hasEq.mono r_fac.pref) r_fac.hasEq
    let r_comb : AFRes b1 ((fallingProd F T₁ m).mul (T₁.sub (.const ((m + 1 : Nat) : F))))
        ((fallingProd F T₂ m).mul (T₂.sub (.const ((m + 1 : Nat) : F))))
        (400 * (m + 2) ^ 3 * (T₁.size + T₂.size + 6) +
          12 * (m + 2) * (T₁.size + T₂.size + 6) + 50) :=
      { b := r_both.b, idx := r_both.idx,
        pref := r_ih.pref.trans (r_fac.pref.trans r_both.pref),
        hasEq := r_both.hasEq,
        size_le := by
          have h1 := r_ih.size_le
          have h2 := r_fac.size_le
          have h3 := r_both.size_le
          have hc : ((AlgFormula.const ((m + 1 : Nat) : F) : AlgFormula F N).neg).size = 2 := rfl
          simp only [AlgFormula.sub, AlgFormula.size] at h1 h2 h3
          obtain ⟨hf1, hf2, hW⟩ := fallingProdCongr_comb_bounds
            (fallingProd_size_le T₁ m) (fallingProd_size_le T₂ m)
          have : 12 * ((m + 2) * (T₁.size + T₂.size + 6)) = 12 * (m + 2) * (T₁.size + T₂.size + 6) := by ring
          omega }
    r_comb.thenTransP fun b2 _ => afSymmM (afFallingProdSuccRight b2 T₂ m)
  r_eq2.weaken (by
    obtain ⟨hW, h120a, h120b, hf1, hf2, hf1', hf2', hmw, hm2, h120c, h1200c, h1200m, h12m, hcu⟩ :=
      fallingProdCongr_step_bounds T₁.one_le_size T₂.one_le_size
        (fallingProd_size_le T₁ m) (fallingProd_size_le T₂ m)
        (fallingProd_size_le T₁ (m + 1)) (fallingProd_size_le T₂ (m + 1))
    have hc : (AlgFormula.const ((m + 1 : Nat) : F) : AlgFormula F N).size = 1 := rfl
    have h1 := T₁.one_le_size
    have h2 := T₂.one_le_size
    have hW_eq : T₁.size + T₂.size + 6 = 1 * (T₁.size + T₂.size + 6) := by ring
    have hr := r_eq2.size_le
    simp only [AlgFormula.sub, AlgFormula.size] at hr ⊢; omega)

private def afFallingProdCongr {F : Type} [CommRing F] {N : Nat} {axioms : List (AlgFormula F N)}
    (b : AlgFregeBuilder F axioms) {i0 : Nat} {T₁ T₂ : AlgFormula F N}
    (hT : b.HasEq i0 T₁ T₂) : ∀ m : Nat,
      AFRes b (fallingProd F T₁ m) (fallingProd F T₂ m)
        (400 * (m + 2) ^ 3 * (T₁.size + T₂.size + 6))
  | 0 =>
      let r1 := afCongrMulP
        (afCongrAddP (afUseEq b hT) (fun b1 _ => afRefl b1 (.neg (.const ((0 : Nat) : F)))))
        (fun b1 _ => afRefl b1 (.const 1))
      (r1.cast (by simp [fallingProd, AlgFormula.sub, AlgFormula.prodList])
        (by simp [fallingProd, AlgFormula.sub, AlgFormula.prodList])).weaken (by
        have hsz := r1.size_le
        simp only [AlgFormula.sub, AlgFormula.size] at hsz ⊢
        have h8 : 400 * (0 + 2) ^ 3 * (T₁.size + T₂.size + 6) =
            3200 * T₁.size + 3200 * T₂.size + 19200 := by ring
        omega)
  | m + 1 =>
      afFallingProdCongr_step b hT m (fun b1 _ hT1 => afFallingProdCongr b1 hT1 m)

private def afOneSubMulShift {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {i0 : Nat} {K S Y : AlgFormula R n}
    (hKY : b.HasEq i0 (K.mul Y) (.const 0)) (s : R) :
    AFRes b (K.mul ((S.add Y).sub (.const s))) (K.mul (S.sub (.const s)))
      (60 * (K.size + S.size + Y.size) + 400) :=
  let c := (AlgFormula.const s : AlgFormula R n).neg
  let r1 := afCongrMulP (afRefl b K) (fun b1 _ =>
    (afAddAssoc b1 S Y c).thenTransP fun b2 _ =>
      afCongrAddP (afRefl b2 S) (fun b3 _ => afAddComm b3 Y c))
  let r2 := r1.thenTransP fun b1 _ =>
    afCongrMulP (afRefl b1 K) (fun b2 _ => afSymmM (afAddAssoc b2 S c Y))
  let r3 := r2.thenTransP fun b1 _ => afLeftDistrib b1 K (S.add c) Y
  let r4 := r3.thenTransP fun b1 hp1 =>
    afCongrAddP (afRefl b1 (K.mul (S.add c)))
      (fun b2 hp2 => afUseEq b2 (hKY.mono (hp1.trans hp2)))
  let r5 := r4.thenTransP fun b1 _ => afAddZero b1 (K.mul (S.add c))
  r5.weaken (by
    have hc : c.size = 2 := rfl
    simp only [AlgFormula.sub, AlgFormula.size] at *; omega)

private def afIdemMulAddShift {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {i0 : Nat} {Y : AlgFormula R n}
    (hY : b.HasEq i0 (Y.mul Y) Y) (S : AlgFormula R n) (s : Nat) :
    AFRes b (Y.mul ((S.add Y).sub (.const ((s + 1 : Nat) : R)))) (Y.mul (S.sub (.const (s : R))))
      (150 * (Y.size + S.size) + 1200) :=
  let cs1 : AlgFormula R n := (AlgFormula.const ((s + 1 : Nat) : R)).neg
  let cs : AlgFormula R n := (AlgFormula.const (s : R)).neg
  let r1 := afCongrMulP (afRefl b Y) (fun b1 _ => afAddAssoc b1 S Y cs1)
  let r2 := r1.thenTransP fun b1 _ => afLeftDistrib b1 Y S (Y.add cs1)
  let r3 := r2.thenTransP fun b1 hp1 =>
    afCongrAddP (afRefl b1 (Y.mul S)) (fun b2 hp2 =>
      let ra := afLeftDistrib b2 Y Y cs1
      let rb := ra.thenTransP fun b3 hp3 =>
        afCongrAddP (afUseEq b3 (hY.mono (hp1.trans (hp2.trans hp3))))
          (fun b4 _ => afRefl b4 (Y.mul cs1))
      let rc := rb.thenTransP fun b3 _ =>
        afCongrAddP (afSymmM (afMulOne b3 Y)) (fun b4 _ => afRefl b4 (Y.mul cs1))
      let rd := rc.thenTransP fun b3 _ => afSymmM (afLeftDistrib b3 Y (.const 1) cs1)
      let re := rd.thenTransP fun b3 _ =>
        afCongrMulP (afRefl b3 Y) (fun b4 _ =>
          let rx := afCongrAddP (afRefl b4 (.const 1)) (fun b5 _ => afConstNeg b5 ((s + 1 : Nat) : R))
          let ry := rx.thenTransP fun b5 _ => afConstAdd b5 (1 : R) (-((s + 1 : Nat) : R))
          have hcalc : (1 : R) + -((s + 1 : Nat) : R) = -((s : Nat) : R) := by
            rw [Nat.cast_add, Nat.cast_one]; ring
          (ry.cast rfl (by rw [hcalc])).thenTransP fun b5 _ => afSymmM (afConstNeg b5 (s : R)))
      re)
  let r4 := r3.thenTransP fun b1 _ => afSymmM (afLeftDistrib b1 Y S cs)
  r4.weaken (by
    have h1 : cs1.size = 2 := by dsimp only [cs1]; rfl
    have h2 : cs.size = 2 := by dsimp only [cs]; rfl
    simp only [AlgFormula.sub, AlgFormula.size] at *; omega)

private theorem fallingEq_step_bounds {m a b p1 p2 p1' p2' W kSz sSz ySz : Nat}
    (hW_eq : W = kSz + sSz + ySz + 10)
    (hW : 12 ≤ W) (ha : a ≤ W) (hb : b ≤ W)
    (hp1 : p1 ≤ (m + 1) * W) (hp2 : p2 ≤ (m + 1) * W)
    (hp1' : p1' ≤ (m + 2) * W) (hp2' : p2' ≤ (m + 2) * W) :
    12 ≤ W ∧ 120 * (m + 2) ^ 2 * a ≤ 120 * (m + 2) ^ 2 * W ∧
    120 * (m + 2) ^ 2 * b ≤ 120 * (m + 2) ^ 2 * W ∧
    p1 ≤ (m + 1) * W ∧ p2 ≤ (m + 1) * W ∧ p1' ≤ (m + 2) * W ∧ p2' ≤ (m + 2) * W ∧
    (m + 2) * W = (m + 1) * W + W ∧ W ≤ (m + 1) * W ∧
    (m + 1) * W ≤ (m + 1) ^ 2 * W ∧ 1 ≤ (m + 1) ^ 2 * W ∧
    2 * (120 * (m + 2) ^ 2 * W) = 240 * (m + 2) ^ 2 * W ∧
    5 * (240 * (m + 1) ^ 2 * W) = 1200 * (m + 1) ^ 2 * W ∧
    480 * ((m + 1) * W) = 480 * (m + 1) * W ∧ 1200 * ((m + 1) * W) = 1200 * (m + 1) * W ∧
    240 * (m + 2) ^ 2 * W = 240 * (m + 1) ^ 2 * W + 480 * (m + 1) * W + 240 * W ∧
    400 * (m + 1 + 1) ^ 3 * W =
      400 * (m + 1) ^ 3 * W + 1200 * (m + 1) ^ 2 * W + 1200 * (m + 1) * W + 400 * W ∧
    400 * W = 400 * kSz + 400 * sSz + 400 * ySz + 4000 ∧
    240 * W = 240 * kSz + 240 * sSz + 240 * ySz + 2400 :=
  ⟨hW, Nat.mul_le_mul_left _ ha, Nat.mul_le_mul_left _ hb, hp1, hp2, hp1', hp2',
   by ring, Nat.le_mul_of_pos_left _ (by omega),
   Nat.mul_le_mul_right W (Nat.le_self_pow (by decide : 2 ≠ 0) (m + 1)),
   Nat.mul_pos (Nat.one_le_pow 2 _ (by omega)) (by omega),
   by ring, by ring, by ring, by ring, by ring, by ring, by subst hW_eq; ring, by subst hW_eq; ring⟩

private def afOneSubFallingEq_step (F : Type) [CommRing F] {N : Nat} {axioms : List (AlgFormula F N)}
    (b : AlgFregeBuilder F axioms) {iK iY : Nat} {K S Y : AlgFormula F N}
    (hK : b.HasEq iK (K.mul K) K) (hKY : b.HasEq iY (K.mul Y) (.const 0)) (m : Nat)
    (hIH : ∀ b1 : AlgFregeBuilder F axioms, b.IsPrefix b1 → b1.HasEq iK (K.mul K) K →
      b1.HasEq iY (K.mul Y) (.const 0) →
      AFRes b1 (K.mul (fallingProd F (S.add Y) m)) (K.mul (fallingProd F S m))
        (400 * (m + 1) ^ 3 * (K.size + S.size + Y.size + 10))) :
    AFRes b (K.mul (fallingProd F (S.add Y) (m + 1))) (K.mul (fallingProd F S (m + 1)))
      (400 * (m + 1 + 1) ^ 3 * (K.size + S.size + Y.size + 10)) :=
  let P1 := fallingProd F (S.add Y) m
  let P2 := fallingProd F S m
  let f1 := (S.add Y).sub (.const ((m + 1 : Nat) : F))
  let f2 := S.sub (.const ((m + 1 : Nat) : F))
  let r_sr1 := afCongrMulP (afRefl b K) (fun b1 _ => afFallingProdSuccRight b1 (S.add Y) m)
  let r_hom1 := r_sr1.thenTransP fun b1 hp1 => afIdemMulHom b1 (hK.mono hp1) P1 f1
  let r_rec := r_hom1.thenTransP fun b1 hp1 =>
    afCongrMulP (hIH b1 hp1 (hK.mono hp1) (hKY.mono hp1))
      (fun b2 hp2 => afOneSubMulShift b2 (hKY.mono (hp1.trans hp2)) ((m + 1 : Nat) : F))
  let r_hom2 := r_rec.thenTransP fun b1 hp1 => afSymmM (afIdemMulHom b1 (hK.mono hp1) P2 f2)
  let r_sr2 := r_hom2.thenTransP fun b1 _ =>
    afCongrMulP (afRefl b1 K) (fun b2 _ => afSymmM (afFallingProdSuccRight b2 S m))
  r_sr2.weaken (by
    have hp1 := fallingProd_size_le (S.add Y) m
    have hp1' := fallingProd_size_le (S.add Y) (m + 1)
    have hadd_sz : (S.add Y).size = S.size + Y.size + 1 := rfl
    rw [hadd_sz] at hp1 hp1'
    have hK1 := K.one_le_size
    have hS1 := S.one_le_size
    have hY1 := Y.one_le_size
    obtain ⟨hW, hsr1, hsr2, hp1w, hp2w, hp1'w, hp2'w, hm_w, hwm,
        hmsq, h1mw, h240a, h5_240, h480a, h1200a, h240, hcube, h400W, h240W⟩ :=
      fallingEq_step_bounds (W := K.size + S.size + Y.size + 10)
        (a := S.size + Y.size + 1 + 6) (b := S.size + 6)
        (kSz := K.size) (sSz := S.size) (ySz := Y.size) rfl
        (by omega) (by omega) (by omega)
        (le_trans hp1 (Nat.mul_le_mul_left _ (by omega)))
        (le_trans (fallingProd_size_le S m) (Nat.mul_le_mul_left _ (by omega)))
        (le_trans hp1' (Nat.mul_le_mul_left _ (by omega)))
        (le_trans (fallingProd_size_le S (m + 1)) (Nat.mul_le_mul_left _ (by omega)))
    have hc : (AlgFormula.const ((m + 1 : Nat) : F) : AlgFormula F N).size = 1 := rfl
    have hf1 : f1.size = S.size + Y.size + 4 := by simp [f1, AlgFormula.sub, AlgFormula.size, hc]
    have hf2 : f2.size = S.size + 3 := by simp [f2, AlgFormula.sub, AlgFormula.size, hc]
    have hsz := r_sr2.size_le
    dsimp only [P1, P2] at hsz hp1w hp2w ⊢
    simp only [AlgFormula.size] at hsz ⊢
    omega)

private def afOneSubFallingEq (F : Type) [CommRing F] {N : Nat} {axioms : List (AlgFormula F N)}
    (b : AlgFregeBuilder F axioms) {iK iY : Nat} {K S Y : AlgFormula F N}
    (hK : b.HasEq iK (K.mul K) K) (hKY : b.HasEq iY (K.mul Y) (.const 0)) : ∀ m : Nat,
      AFRes b (K.mul (fallingProd F (S.add Y) m)) (K.mul (fallingProd F S m))
        (400 * (m + 1) ^ 3 * (K.size + S.size + Y.size + 10))
  | 0 =>
      let r1 := afSymmM (afMulAssoc b K ((S.add Y).sub (.const ((0 : Nat) : F))) (.const 1))
      let r2 := r1.thenTransP fun b1 hp1 =>
        afCongrMulP (afOneSubMulShift b1 (hKY.mono hp1) ((0 : Nat) : F)) (fun b2 _ => afRefl b2 (.const 1))
      let r3 := r2.thenTransP fun b1 _ => afMulAssoc b1 K (S.sub (.const ((0 : Nat) : F))) (.const 1)
      (r3.cast (by simp [fallingProd, AlgFormula.prodList])
        (by simp [fallingProd, AlgFormula.prodList])).weaken (by
        have hK1 : 1 ≤ K.size := K.one_le_size
        have hS1 : 1 ≤ S.size := S.one_le_size
        have hY1 : 1 ≤ Y.size := Y.one_le_size
        have hc0 : ((AlgFormula.const ((0 : Nat) : F) : AlgFormula F N)).size = 1 := rfl
        have hc1 : (AlgFormula.const (1 : F) : AlgFormula F N).size = 1 := rfl
        simp only [AlgFormula.sub, AlgFormula.size] at *; omega)
  | m + 1 =>
      afOneSubFallingEq_step F b hK hKY m fun b1 hp1 hK1 hKY1 =>
        afOneSubFallingEq F b1 hK1 hKY1 m

private theorem shiftedFallingSuccLeft_bounds {m sSz ySz xsSum p1Sz p1'Sz : Nat}
    (hS1 : 1 ≤ sSz) (hY1 : 1 ≤ ySz) (hxs : xsSum ≤ (m + 1) * (sSz + ySz + 4))
    (hP1 : p1Sz ≤ (m + 1) * (sSz + ySz + 6)) (hP1' : p1'Sz ≤ (m + 1 + 1) * (sSz + ySz + 6)) :
    let W := (m + 2) ^ 2 * (sSz + ySz + 7)
    24 ≤ W ∧ 40 * (m + 1 + 1) * (xsSum + (sSz + ySz + 4) + (m + 1) + 1 + 3) ≤ 40 * W ∧
    p1Sz ≤ W ∧ p1'Sz ≤ W ∧ sSz + ySz + 4 ≤ W := by
  intro W
  have hW24 : 24 ≤ W := le_trans (by decide : 24 ≤ 4 * 6) (Nat.mul_le_mul (n2_2pow m 2) (by omega))
  have hm2 := n2_self_sq m
  have : (m + 1) * (sSz + ySz + 4) + (sSz + ySz + 4) + (m + 1) + 1 + 3 =
      (m + 2) * (sSz + ySz + 5) + 3 := by ring
  have := Nat.mul_le_mul_left (m + 2) (by omega : 3 ≤ 2 * (m + 2))
  have : (m + 2) * ((m + 2) * (sSz + ySz + 5) + 2 * (m + 2)) = W := by dsimp [W]; ring
  have : (m + 2) * (2 * (m + 2)) = 2 * (m + 2) ^ 2 := by ring
  have := Nat.mul_le_mul_left (m + 2)
    (by omega : xsSum + (sSz + ySz + 4) + (m + 1) + 1 + 3 ≤ (m + 2) * (sSz + ySz + 5) + 2 * (m + 2))
  have := Nat.mul_le_mul_left 40 this
  have : 40 * (m + 1 + 1) * (xsSum + (sSz + ySz + 4) + (m + 1) + 1 + 3) =
      40 * ((m + 2) * (xsSum + (sSz + ySz + 4) + (m + 1) + 1 + 3)) := by ring
  exact ⟨hW24, by omega,
    le_trans hP1 (Nat.mul_le_mul (by omega) (by omega)),
    le_trans hP1' (Nat.mul_le_mul (by omega) (by omega)),
    le_trans (by omega : sSz + ySz + 4 ≤ 1 * (sSz + ySz + 7)) (Nat.mul_le_mul (n2_1pow m 2) (by omega))⟩

private def afShiftedFallingSuccLeft {F : Type} [CommRing F] {N : Nat} {axioms : List (AlgFormula F N)}
    (b1 : AlgFregeBuilder F axioms) (S Y : AlgFormula F N) (m : Nat) :
    AFRes b1 (shiftedFallingProd F S Y (m + 1))
      ((shiftedFallingProd F S Y m).mul ((S.add Y).sub (.const ((m + 2 : Nat) : F))))
      (120 * (m + 2) ^ 2 * (S.size + Y.size + 7)) :=
  let f1 := (S.add Y).sub (.const ((m + 2 : Nat) : F))
  let xs := (List.range (m + 1)).map fun s : Nat => (S.add Y).sub (.const ((s + 1 : Nat) : F))
  let ra := afSymmM (afProdListAppend b1 xs [f1])
  have hlist : (List.range (m + 2)).map (fun s : Nat => (S.add Y).sub (.const ((s + 1 : Nat) : F))) =
      xs ++ [f1] := by rw [List.range_succ, List.map_append]; rfl
  have hxs_len : xs.length = m + 1 := by simp [xs]
  have hf1 : f1.size = S.size + Y.size + 4 := by
    have hc : (AlgFormula.const ((m + 2 : Nat) : F) : AlgFormula F N).size = 1 := rfl
    simp [f1, AlgFormula.sub, AlgFormula.size, hc]
  have hxs_sum : (xs.map AlgFormula.size).sum ≤ (m + 1) * (S.size + Y.size + 4) := by
    have h1 := list_map_size_sum_le xs (S.size + Y.size + 4) fun _ hf => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hf
      have hc : (AlgFormula.const ((s + 1 : Nat) : F) : AlgFormula F N).size = 1 := rfl
      simp only [AlgFormula.sub, AlgFormula.size]; omega
    rwa [hxs_len] at h1
  have hP1' : (AlgFormula.prodList F (xs ++ [f1])).size ≤ (m + 1 + 1) * (S.size + Y.size + 6) := by
    rw [← show shiftedFallingProd F S Y (m + 1) = AlgFormula.prodList F (xs ++ [f1]) by
      dsimp [shiftedFallingProd]; rw [hlist]]
    exact shiftedFallingProd_size_le S Y (m + 1)
  let ⟨hW24, h40, hP1_w, hP1'_w, hf1_w⟩ := shiftedFallingSuccLeft_bounds S.one_le_size Y.one_le_size
    hxs_sum (shiftedFallingProd_size_le S Y m) hP1'
  let W' := (m + 2) ^ 2 * (S.size + Y.size + 7)
  have hPxs1 : (AlgFormula.prodList F [f1]).size = f1.size + 2 := by simp [AlgFormula.size_prodList]
  let ra' : AFRes b1 (AlgFormula.prodList F (xs ++ [f1]))
      ((AlgFormula.prodList F xs).mul (AlgFormula.prodList F [f1])) (45 * W') :=
    ra.weaken (by
      have := ra.size_le
      have hPxs : (AlgFormula.prodList F xs).size = (shiftedFallingProd F S Y m).size := rfl
      dsimp only [W']
      simp only [AlgFormula.size, hPxs1, hxs_len, List.length_singleton, List.map_singleton,
        List.sum_singleton, hf1] at this ⊢
      omega)
  let rb := ra'.thenTransP fun b2 _ =>
    afCongrMulP (afRefl b2 (AlgFormula.prodList F xs)) (fun b3 _ => afMulOne b3 f1)
  (rb.cast (by dsimp only [shiftedFallingProd]; rw [hlist]) rfl).weaken (by
    have := rb.size_le
    have hPxs : (AlgFormula.prodList F xs).size = (shiftedFallingProd F S Y m).size := rfl
    dsimp only [W']
    simp only [AlgFormula.size, hPxs1, hf1] at this ⊢
    rw [Nat.mul_assoc]; change _ ≤ 120 * ((m + 2) ^ 2 * (S.size + Y.size + 7)); omega)

private def afShiftedFallingEq_step {F : Type} [CommRing F] {N : Nat} {axioms : List (AlgFormula F N)}
    (b : AlgFregeBuilder F axioms) {iY : Nat} {S Y : AlgFormula F N}
    (hY : b.HasEq iY (Y.mul Y) Y) (m : Nat)
    (hIH : ∀ b1 : AlgFregeBuilder F axioms, b.IsPrefix b1 → b1.HasEq iY (Y.mul Y) Y →
      AFRes b1 (Y.mul (shiftedFallingProd F S Y m)) (Y.mul (fallingProd F S m))
        (400 * (m + 1) ^ 3 * (S.size + Y.size + 10))) :
    AFRes b (Y.mul (shiftedFallingProd F S Y (m + 1))) (Y.mul (fallingProd F S (m + 1)))
      (400 * (m + 1 + 1) ^ 3 * (S.size + Y.size + 10)) :=
  let P1 := shiftedFallingProd F S Y m
  let P2 := fallingProd F S m
  let f1 := (S.add Y).sub (.const ((m + 2 : Nat) : F))
  let f2 := S.sub (.const ((m + 1 : Nat) : F))
  let r_sr1 := afCongrMulP (afRefl b Y) (fun b1 _ => afShiftedFallingSuccLeft b1 S Y m)
  let r_hom1 := r_sr1.thenTransP fun b1 hp1 => afIdemMulHom b1 (hY.mono hp1) P1 f1
  let r_rec := r_hom1.thenTransP fun b1 hp1 =>
    afCongrMulP (hIH b1 hp1 (hY.mono hp1))
      (fun b2 hp2 => afIdemMulAddShift b2 (hY.mono (hp1.trans hp2)) S (m + 1))
  let r_hom2 := r_rec.thenTransP fun b1 hp1 => afSymmM (afIdemMulHom b1 (hY.mono hp1) P2 f2)
  let r_sr2 := r_hom2.thenTransP fun b1 _ =>
    afCongrMulP (afRefl b1 Y) (fun b2 _ => afSymmM (afFallingProdSuccRight b2 S m))
  r_sr2.weaken (by
    have hS1 := S.one_le_size
    have hY1 := Y.one_le_size
    obtain ⟨hW, hsr1, hsr2, hp1w, hp2w, hp1'w, hp2'w, hm_w, hwm,
        hmsq, h1mw, h240a, h5_240, h480a, h1200a, h240, hcube, h400W, h240W⟩ :=
      fallingEq_step_bounds (W := S.size + Y.size + 10)
        (a := S.size + Y.size + 7) (b := S.size + 6)
        (kSz := 0) (sSz := S.size) (ySz := Y.size) (by omega)
        (by omega) (by omega) (by omega)
        (le_trans (shiftedFallingProd_size_le S Y m) (Nat.mul_le_mul_left _ (by omega)))
        (le_trans (fallingProd_size_le S m) (Nat.mul_le_mul_left _ (by omega)))
        (le_trans (shiftedFallingProd_size_le S Y (m + 1)) (Nat.mul_le_mul_left _ (by omega)))
        (le_trans (fallingProd_size_le S (m + 1)) (Nat.mul_le_mul_left _ (by omega)))
    have hf1 : f1.size = S.size + Y.size + 4 := by
      have hc : (AlgFormula.const ((m + 2 : Nat) : F) : AlgFormula F N).size = 1 := rfl
      simp [f1, AlgFormula.sub, AlgFormula.size, hc]
    have hf2 : f2.size = S.size + 3 := by
      have hc : (AlgFormula.const ((m + 1 : Nat) : F) : AlgFormula F N).size = 1 := rfl
      simp [f2, AlgFormula.sub, AlgFormula.size, hc]
    have hsz := r_sr2.size_le
    dsimp only [P1, P2] at hsz hp1w hp2w ⊢; simp only [AlgFormula.size] at hsz ⊢; omega)

private def afShiftedFallingEq (F : Type) [CommRing F] {N : Nat} {axioms : List (AlgFormula F N)}
    (b : AlgFregeBuilder F axioms) {iY : Nat} {S Y : AlgFormula F N}
    (hY : b.HasEq iY (Y.mul Y) Y) : ∀ m : Nat,
      AFRes b (Y.mul (shiftedFallingProd F S Y m)) (Y.mul (fallingProd F S m))
        (400 * (m + 1) ^ 3 * (S.size + Y.size + 10))
  | 0 =>
      let r1 := afSymmM (afMulAssoc b Y ((S.add Y).sub (.const ((1 : Nat) : F))) (.const 1))
      let r2 := r1.thenTransP fun b1 hp1 =>
        afCongrMulP (afIdemMulAddShift b1 (hY.mono hp1) S 0) (fun b2 _ => afRefl b2 (.const 1))
      let r3 := r2.thenTransP fun b1 _ => afMulAssoc b1 Y (S.sub (.const ((0 : Nat) : F))) (.const 1)
      (r3.cast (by simp [shiftedFallingProd, AlgFormula.prodList])
        (by simp [fallingProd, AlgFormula.prodList])).weaken (by
        have hS1 : 1 ≤ S.size := S.one_le_size
        have hY1 : 1 ≤ Y.size := Y.one_le_size
        have hc0 : (AlgFormula.const ((0 : Nat) : F) : AlgFormula F N).size = 1 := rfl
        have hc1 : (AlgFormula.const ((1 : Nat) : F) : AlgFormula F N).size = 1 := rfl
        have hc1' : (AlgFormula.const (1 : F) : AlgFormula F N).size = 1 := rfl
        simp only [AlgFormula.sub, AlgFormula.size] at *; omega)
  | m + 1 =>
      afShiftedFallingEq_step b hY m (fun b1 _ hY1 => afShiftedFallingEq F b1 hY1 m)

private theorem n2_pow6_7 (n : Nat) : 2 * (n + 2) ^ 6 ≤ (n + 2) ^ 7 := by
  have := Nat.mul_le_mul_right ((n + 2) ^ 6) (by omega : 2 ≤ n + 2)
  have : (n + 2) * (n + 2) ^ 6 = (n + 2) ^ 7 := by ring
  omega

private theorem fallingProdZeroBr1_ky_bounds {n ySz : Nat} (hY2 : ySz ≤ 7 * (n + 2) ^ 2) :
    2000 * ySz ≤ 14000 * (n + 2) ^ 2 ∧ 32000 * (n + 2) ^ 2 ≤ 1000 * (n + 2) ^ 7 ∧
    (n + 2) ^ 2 ≤ (n + 2) ^ 7 ∧ 1 ≤ (n + 2) ^ 7 := by
  have h32 : 32 * (n + 2) ^ 2 ≤ (n + 2) ^ 7 := by
    have := Nat.mul_le_mul_right ((n + 2) ^ 2) (n2_2pow n 5)
    have : (n + 2) ^ 5 * (n + 2) ^ 2 = (n + 2) ^ 7 := by ring
    omega
  have := Nat.mul_le_mul_left 2000 hY2
  have := Nat.mul_le_mul_left 1000 h32
  exact ⟨by omega, by omega, n2_pow (by decide), n2_1pow n 7⟩

private theorem fallingProdZeroBr1_fin_bounds {n k ySz y1Sz sSz sySz pkSz psySz pksSz : Nat}
    (hk1 : k ≤ n) (hk2 : k + 2 ≤ n + 2) (hS3 : sSz ≤ 8 * (n + 2) ^ 3)
    (hY3 : ySz ≤ 7 * (n + 2) ^ 3) (hSY3 : sySz ≤ 16 * (n + 2) ^ 3) (hY1s : y1Sz ≤ 7 * (n + 2) ^ 2 + 3)
    (hPk : pkSz ≤ 20 * (n + 2) ^ 4) (hPSY : psySz ≤ 20 * (n + 2) ^ 4) (hPkS : pksSz ≤ 12 * (n + 2) ^ 4) :
    400 * (k + 1) ^ 3 * (y1Sz + sSz + ySz + 10) ≤ 6000 * (n + 2) ^ 7 ∧
    120 * (k + 2) ^ 2 * (sySz + 6) ≤ 1000 * (n + 2) ^ 7 ∧ 1 ≤ (n + 2) ^ 7 ∧
    ySz ≤ 7 * (n + 2) ^ 7 ∧ y1Sz ≤ 7 * (n + 2) ^ 7 + 3 ∧ sSz ≤ 8 * (n + 2) ^ 7 ∧
    sySz ≤ 16 * (n + 2) ^ 7 ∧ pkSz ≤ 20 * (n + 2) ^ 7 ∧ psySz ≤ 20 * (n + 2) ^ 7 ∧
    pksSz ≤ 12 * (n + 2) ^ 7 := by
  have h27 : (n + 2) ^ 2 ≤ (n + 2) ^ 7 := n2_pow (by decide)
  have h37 : (n + 2) ^ 3 ≤ (n + 2) ^ 7 := n2_pow (by decide)
  have h47 : (n + 2) ^ 4 ≤ (n + 2) ^ 7 := n2_pow (by decide)
  have h23 : (n + 2) ^ 2 ≤ (n + 2) ^ 3 := n2_pow (by decide)
  have h8 := n2_2pow n 3
  have h67 := n2_pow6_7 n
  have hmul1 : 400 * (k + 1) ^ 3 * (y1Sz + sSz + ySz + 10) ≤ 6000 * (n + 2) ^ 7 := by
    have := Nat.mul_le_mul_left 7 h23
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 400 (Nat.pow_le_pow_left (by omega : k + 1 ≤ n + 2) 3))
      (by omega : y1Sz + sSz + ySz + 10 ≤ 30 * (n + 2) ^ 3)
    have : 400 * (n + 2) ^ 3 * (30 * (n + 2) ^ 3) = 6000 * (2 * (n + 2) ^ 6) := by ring
    omega
  have hmul3 : 120 * (k + 2) ^ 2 * (sySz + 6) ≤ 1000 * (n + 2) ^ 7 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 120 (Nat.pow_le_pow_left hk2 2))
      (by omega : sySz + 6 ≤ 20 * (n + 2) ^ 3)
    have := Nat.mul_le_mul_right ((n + 2) ^ 5) (Nat.mul_le_mul_left 1000 (n2_2pow n 2))
    have : 120 * (n + 2) ^ 2 * (20 * (n + 2) ^ 3) = 2400 * (n + 2) ^ 5 := by ring
    have : 1000 * (n + 2) ^ 2 * (n + 2) ^ 5 = 1000 * (n + 2) ^ 7 := by ring
    have : 2400 * (n + 2) ^ 5 ≤ 4000 * (n + 2) ^ 5 := Nat.mul_le_mul_right _ (by decide)
    omega
  exact ⟨hmul1, hmul3, n2_1pow n 7, le_trans hY3 (Nat.mul_le_mul_left 7 h37),
    le_trans hY1s (Nat.add_le_add_right (Nat.mul_le_mul_left 7 h27) 3),
    le_trans hS3 (Nat.mul_le_mul_left 8 h37), le_trans hSY3 (Nat.mul_le_mul_left 16 h37),
    le_trans hPk (Nat.mul_le_mul_left 20 h47), le_trans hPSY (Nat.mul_le_mul_left 20 h47),
    le_trans hPkS (Nat.mul_le_mul_left 12 h47)⟩

private def afFallingProdZeroBr1 (F : Type) [Field F] {N : Nat} {axioms : List (AlgFormula F N)}
    (b : AlgFregeBuilder F axioms) (S Y : AlgFormula F N) (k n : Nat)
    (hk1 : k ≤ n) (hk2 : k + 2 ≤ n + 2)
    (hY2 : Y.size ≤ 7 * (n + 2) ^ 2) (hS3 : S.size ≤ 8 * (n + 2) ^ 3)
    (hY3 : Y.size ≤ 7 * (n + 2) ^ 3) (hSY3 : (S.add Y).size ≤ 16 * (n + 2) ^ 3)
    {iOne iYY iIH : Nat}
    (hOne : b.HasEq iOne (Y.oneSub.mul Y.oneSub) Y.oneSub)
    (hYY : b.HasEq iYY (Y.mul Y) Y) (hIH : b.HasEq iIH (fallingProd F S k) (.const 0)) :
    AFRes b (Y.oneSub.mul (fallingProd F (S.add Y) (k + 1))) (.const 0) (20000 * (n + 2) ^ 7) :=
  let r_ky : AFRes b (Y.oneSub.mul Y) (.const 0) (1000 * (n + 2) ^ 7) :=
    ((afMulComm b Y.oneSub Y).thenTransP fun b3 hp3 => afIdemMulOneSub b3 (hYY.mono hp3)).weaken (by
      obtain ⟨h2000, h32000, h27, h07⟩ := fallingProdZeroBr1_ky_bounds hY2
      have hY1s : Y.oneSub.size ≤ 7 * (n + 2) ^ 2 + 3 := by rw [AlgFormula.size_oneSub]; omega
      have hc0 : (AlgFormula.const (0 : F) : AlgFormula F N).size = 1 := rfl
      have h12 := n2_1pow n 2
      dsimp only [AlgFormula.size] at *; omega)
  let r_fin1 := ((r_ky.chain fun b3 p3 _ hKY => afOneSubFallingEq F b3 (hOne.mono p3) hKY k).thenTransP
    fun b3 hp3 => afIdealMul b3 Y.oneSub (hIH.mono hp3)).chain fun b3 _ _ hZ =>
    ((afCongrMulP (afRefl b3 Y.oneSub) (fun b4 _ => afFallingProdSuccRight b4 (S.add Y) k)).thenTransP
      fun b4 hp4 => (afSymmM (afMulAssoc b4 Y.oneSub (fallingProd F (S.add Y) k)
        ((S.add Y).sub (.const ((k + 1 : Nat) : F))))).thenTransP fun b5 hp5 =>
        afIdealMulRight b5 (hZ.mono (hp4.trans hp5)) ((S.add Y).sub (.const ((k + 1 : Nat) : F))))
  r_fin1.weaken (by
    have hY1s : Y.oneSub.size ≤ 7 * (n + 2) ^ 2 + 3 := by rw [AlgFormula.size_oneSub]; omega
    obtain ⟨h_mul1_7, h_mul3_7, h07, hY_7, hY1_7, hS_7, hSY_7, hPk_7, hPSY_7, hPkS_7⟩ :=
      fallingProdZeroBr1_fin_bounds hk1 hk2 hS3 hY3 hSY3 hY1s
        (fallingProd_size_le_pow4 (F := F) (S := S.add Y) (k := k) (n := n) (a := 16) (by omega) hSY3)
        (fallingProd_size_le_pow4 (F := F) (S := S.add Y) (k := k + 1) (n := n) (a := 16) hk2 hSY3)
        (fallingProd_size_le_pow4 (F := F) (S := S) (k := k) (n := n) (a := 8) (by omega) hS3)
    have h1_onesub : Y.oneSub.size = 1 + (Y.size + 1) + 1 := rfl
    have hSY_sz_eq : (S.add Y).size = S.size + Y.size + 1 := rfl
    have h_sy_sub : ((S.add Y).sub (.const ((k + 1 : Nat) : F))).size = (S.add Y).size + 3 := by
      simp [AlgFormula.sub, AlgFormula.size]
    dsimp only [AlgFormula.size, AlgFormula.sub]
    rw [← h1_onesub, ← hSY_sz_eq]; rw [hSY_sz_eq] at h_sy_sub; omega)

private theorem fallingProdZeroBr2_bounds {n k ySz sSz psySz shSz pksSz : Nat}
    (hk1 : k ≤ n) (hS3 : sSz ≤ 8 * (n + 2) ^ 3) (hY3 : ySz ≤ 7 * (n + 2) ^ 3)
    (hPSY : psySz ≤ 20 * (n + 2) ^ 4) (hSh : shSz ≤ 20 * (n + 2) ^ 4) (hPkS : pksSz ≤ 12 * (n + 2) ^ 4) :
    400 * (k + 1) ^ 3 * (sSz + ySz + 10) ≤ 4000 * (n + 2) ^ 7 ∧
    1 ≤ (n + 2) ^ 7 ∧ ySz ≤ 7 * (n + 2) ^ 7 ∧ sSz ≤ 8 * (n + 2) ^ 7 ∧
    shSz ≤ 20 * (n + 2) ^ 7 ∧ psySz ≤ 20 * (n + 2) ^ 7 ∧ pksSz ≤ 12 * (n + 2) ^ 7 := by
  have h07 := n2_1pow n 7
  have h37 := n2_pow (n := n) (by decide : 3 ≤ 7)
  have h47 := n2_pow (n := n) (by decide : 4 ≤ 7)
  have h2_3 := n2_2pow n 3
  have h67 := n2_pow6_7 n
  have hmul2 : 400 * (k + 1) ^ 3 * (sSz + ySz + 10) ≤ 4000 * (n + 2) ^ 7 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 400 (Nat.pow_le_pow_left (by omega : k + 1 ≤ n + 2) 3))
      (by omega : sSz + ySz + 10 ≤ 20 * (n + 2) ^ 3)
    have : 400 * (n + 2) ^ 3 * (20 * (n + 2) ^ 3) = 4000 * (2 * (n + 2) ^ 6) := by ring
    omega
  exact ⟨hmul2, h07, le_trans hY3 (Nat.mul_le_mul_left 7 h37), le_trans hS3 (Nat.mul_le_mul_left 8 h37),
    le_trans hSh (Nat.mul_le_mul_left 20 h47), le_trans hPSY (Nat.mul_le_mul_left 20 h47),
    le_trans hPkS (Nat.mul_le_mul_left 12 h47)⟩

private def afFallingProdZeroBr2 (F : Type) [Field F] {N : Nat} {axioms : List (AlgFormula F N)}
    (b : AlgFregeBuilder F axioms) (S Y : AlgFormula F N) (k n : Nat)
    (hk1 : k ≤ n) (hk2 : k + 2 ≤ n + 2)
    (hS3 : S.size ≤ 8 * (n + 2) ^ 3) (hY3 : Y.size ≤ 7 * (n + 2) ^ 3)
    (hSY3 : (S.add Y).size ≤ 16 * (n + 2) ^ 3) {iYY iIH : Nat}
    (hYY : b.HasEq iYY (Y.mul Y) Y) (hIH : b.HasEq iIH (fallingProd F S k) (.const 0)) :
    AFRes b (Y.mul (fallingProd F (S.add Y) (k + 1))) (.const 0) (20000 * (n + 2) ^ 7) :=
  let r_fin2_box : AFRes b (Y.mul (fallingProd F (S.add Y) (k + 1))) (.const 0) _ :=
    ((afShiftedFallingEq F b hYY k).thenTransP fun b3 hp3 => afIdealMul b3 Y (hIH.mono hp3)).chain
      fun b3 _ _ hZ2 =>
        let A0 := (S.add Y).sub (.const ((0 : Nat) : F))
        let B0 := shiftedFallingProd F S Y k
        let r_sw := ((afSymmM (afMulAssoc b3 Y A0 B0)).thenTransP fun b4 _ =>
          afCongrMulP (afMulComm b4 Y A0) (fun b5 _ => afRefl b5 B0)).thenTransP fun b4 _ =>
          afMulAssoc b4 A0 Y B0
        (r_sw.thenTransP fun b4 hp4 =>
          (afCongrMulP (afRefl b4 A0) (fun b5 hp5 => afUseEq b5 (hZ2.mono (hp4.trans hp5)))).thenTransP
            fun b5 _ => afMulZero b5 A0).cast
          (congrArg (AlgFormula.mul Y) (fallingProd_succ_left_eq S Y k).symm) rfl
  r_fin2_box.weaken (by
    have hSh := shiftedFallingProd_size_le_pow4 (F := F) (S := S) (Y := Y) (k := k) (n := n)
      (by omega) (by have : (S.add Y).size = S.size + Y.size + 1 := rfl; omega)
    obtain ⟨hmul2_7, h07, hY_7, hS_7, hSh_7, hPSY_7, hPkS_7⟩ :=
      fallingProdZeroBr2_bounds hk1 hS3 hY3
        (fallingProd_size_le_pow4 (F := F) (S := S.add Y) (k := k + 1) (n := n) (a := 16) hk2 hSY3)
        hSh (fallingProd_size_le_pow4 (F := F) (S := S) (k := k) (n := n) (a := 8) (by omega) hS3)
    have hc0 : (AlgFormula.const ((0 : Nat) : F) : AlgFormula F N).size = 1 := rfl
    have hsy_eq : (S.add Y).size = S.size + Y.size + 1 := rfl
    dsimp only [AlgFormula.size, AlgFormula.sub] at *; omega)

private theorem fallingProdZeroTail_p0_bounds {n ySz psySz : Nat}
    (hY : ySz ≤ 7 * (n + 2) ^ 2) (hPSY : psySz ≤ 20 * (n + 2) ^ 4) :
    ySz ≤ 7 * (n + 2) ^ 5 ∧ psySz ≤ 20 * (n + 2) ^ 5 ∧ 1 ≤ (n + 2) ^ 5 :=
  ⟨le_trans hY (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by omega) (by decide))),
   le_trans hPSY (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_right (by omega) (by decide))),
   Nat.one_le_pow 5 _ (by omega)⟩

private theorem fallingProdZeroTail_fin_bounds {n k s'Sz sySz ps'Sz psySz : Nat}
    (hk3 : k + 3 ≤ 2 * (n + 2)) (hs'3 : s'Sz ≤ 8 * (n + 2) ^ 3) (hsy3 : sySz ≤ 16 * (n + 2) ^ 3)
    (hps' : ps'Sz ≤ 12 * (n + 2) ^ 4) (hpsy : psySz ≤ 20 * (n + 2) ^ 4) :
    400 * (k + 1 + 2) ^ 3 * (s'Sz + sySz + 6) ≤ 50000 * (n + 2) ^ 7 ∧
    2000 * (n + 2) ^ 5 ≤ 2000 * (n + 2) ^ 7 ∧ 1000 * (n + 2) ^ 4 ≤ 1000 * (n + 2) ^ 7 ∧
    ps'Sz ≤ 12 * (n + 2) ^ 7 ∧ psySz ≤ 20 * (n + 2) ^ 7 ∧ 1 ≤ (n + 2) ^ 7 := by
  have h47 := n2_pow (n := n) (by decide : 4 ≤ 7)
  have h57 := n2_pow (n := n) (by decide : 5 ≤ 7)
  have h8 := n2_2pow n 3
  have h67 := n2_pow6_7 n
  have h07 := n2_1pow n 7
  have hmul4 : 400 * (k + 1 + 2) ^ 3 * (s'Sz + sySz + 6) ≤ 50000 * (n + 2) ^ 7 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 400 (Nat.pow_le_pow_left (by omega : k + 1 + 2 ≤ 2 * (n + 2)) 3))
      (by omega : s'Sz + sySz + 6 ≤ 30 * (n + 2) ^ 3)
    rw [show (2 * (n + 2)) ^ 3 = 8 * (n + 2) ^ 3 by ring] at this
    have : 400 * (8 * (n + 2) ^ 3) * (30 * (n + 2) ^ 3) = 48000 * (2 * (n + 2) ^ 6) := by ring
    omega
  exact ⟨hmul4, Nat.mul_le_mul_left _ h57, Nat.mul_le_mul_left _ h47,
    le_trans hps' (Nat.mul_le_mul_left _ h47), le_trans hpsy (Nat.mul_le_mul_left _ h47), h07⟩

private def afFallingProdZeroTail (F : Type) [Field F] {N : Nat} {axioms : List (AlgFormula F N)}
    (b : AlgFregeBuilder F axioms) (S S' Y : AlgFormula F N) (k n : Nat)
    (hk2 : k + 2 ≤ n + 2) (hk3 : k + 3 ≤ 2 * (n + 2))
    (hY2 : Y.size ≤ 7 * (n + 2) ^ 2) (hS'3 : S'.size ≤ 8 * (n + 2) ^ 3)
    (hSY3 : (S.add Y).size ≤ 16 * (n + 2) ^ 3) {iBr1 iBr2 : Nat}
    (hBr1 : b.HasEq iBr1 (Y.oneSub.mul (fallingProd F (S.add Y) (k + 1))) (.const 0))
    (hBr2 : b.HasEq iBr2 (Y.mul (fallingProd F (S.add Y) (k + 1))) (.const 0))
    (r_sum_eq : ∀ b1 : AlgFregeBuilder F axioms, AFRes b1 S' (S.add Y) (1000 * (n + 2) ^ 4)) :
    AFRes b (fallingProd F S' (k + 1)) (.const 0) (70000 * (n + 2) ^ 7) :=
  let r_add0 := ((afCongrAdd b hBr1 hBr2).thenTransP fun b3 _ => afConstAdd b3 (0 : F) (0 : F)).cast rfl (by simp)
  let r_p0 : AFRes b (fallingProd F (S.add Y) (k + 1)) (.const 0) (2000 * (n + 2) ^ 5) :=
    let r_stepA := r_add0.chain fun b3 _ _ hAdd0 =>
      let r_oneSum := ((afAddAssoc b3 (.const 1) Y.neg Y).thenTransP fun b4 _ =>
        afCongrAddP (afRefl b4 (.const 1)) (fun b5 _ => (afAddComm b5 Y.neg Y).thenTransP fun b6 _ =>
          afAddNeg b6 Y)).thenTransP fun b4 _ => afAddZero b4 (.const 1)
      r_oneSum.chain fun b4 p4 _ hC1 =>
        let r_l := ((afSymmM (afRightDistrib b4 Y.oneSub Y (fallingProd F (S.add Y) (k + 1)))).thenTransP
          fun b5 hp5 => afCongrMulP (afUseEq b5 (hC1.mono hp5))
            (fun b6 _ => afRefl b6 (fallingProd F (S.add Y) (k + 1)))).thenTransP
          fun b5 _ => afOneMul b5 (fallingProd F (S.add Y) (k + 1))
        (afSymmM r_l).thenTransP fun b5 hp5 => afUseEq b5 (hAdd0.mono (p4.trans hp5))
    r_stepA.weaken (by
      obtain ⟨hY5, hPSY5, h15⟩ := fallingProdZeroTail_p0_bounds hY2 (fallingProd_size_le_pow4 hk2 hSY3)
      have hsz := r_stepA.size_le
      have hc1 : (AlgFormula.const (1 : F) : AlgFormula F N).size = 1 := rfl
      dsimp only [AlgFormula.size, AlgFormula.oneSub] at hsz ⊢; omega)
  let r_final := r_p0.chain fun b5 _ _ hPSY0 =>
    (r_sum_eq b5).chain fun b6 p6 _ hSum =>
      (afFallingProdCongr b6 hSum (k + 1)).thenTransP fun b7 hp7 => afUseEq b7 (hPSY0.mono (p6.trans hp7))
  r_final.weaken (by
    obtain ⟨hmul4, h2000_5, h1000_4, hP_S'_7, hP_SY_7, h07⟩ :=
      fallingProdZeroTail_fin_bounds hk3 hS'3 hSY3
        (fallingProd_size_le_pow4 hk2 hS'3) (fallingProd_size_le_pow4 hk2 hSY3)
    have hSY_sz_eq : (S.add Y).size = S.size + Y.size + 1 := rfl
    rw [hSY_sz_eq] at hmul4; dsimp only [AlgFormula.size] at *; omega)

private def afFallingProdZeroCombine {F : Type} [Field F] {N : Nat} {axioms : List (AlgFormula F N)}
    {b1 : AlgFregeBuilder F axioms} {S S' Y : AlgFormula F N} {k n : Nat}
    (r_one : AFRes b1 (Y.oneSub.mul Y.oneSub) Y.oneSub (2000 * (n + 2) ^ 7))
    (r_br1 : AFRes r_one.b (Y.oneSub.mul (fallingProd F (S.add Y) (k + 1))) (.const 0)
      (20000 * (n + 2) ^ 7))
    (r_br2 : AFRes r_br1.b (Y.mul (fallingProd F (S.add Y) (k + 1))) (.const 0)
      (20000 * (n + 2) ^ 7))
    (r_tail : AFRes r_br2.b (fallingProd F S' (k + 1)) (.const 0) (70000 * (n + 2) ^ 7)) :
    AFRes b1 (fallingProd F S' (k + 1)) (.const 0) (150000 * (n + 2) ^ 7) where
  b := r_tail.b
  idx := r_tail.idx
  pref := r_one.pref.trans (r_br1.pref.trans (r_br2.pref.trans r_tail.pref))
  hasEq := r_tail.hasEq
  size_le := by
    have h1 := r_one.size_le
    have h2 := r_br1.size_le
    have h3 := r_br2.size_le
    have h4 := r_tail.size_le
    have hsum := Nat.mul_le_mul_right ((n + 2) ^ 7) (by decide : 2000 + 20000 + 20000 + 70000 ≤ 150000)
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at hsum
    omega

private noncomputable def afFallingProdZeroStep (F : Type) [Field F] {n : Nat}
    {b0 : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n))}
    {S S' Y : AlgFormula F ((n + 1) * n)} {k : Nat}
    (hk1 : k ≤ n) (hk2 : k + 2 ≤ n + 2) (hk3 : k + 3 ≤ 2 * (n + 2))
    (hY_bd : Y.size ≤ 7 * (n + 2) ^ 2)
    (hS_3 : S.size ≤ 8 * (n + 2) ^ 3)
    (hS'_3 : S'.size ≤ 8 * (n + 2) ^ 3)
    (hY_3 : Y.size ≤ 7 * (n + 2) ^ 3)
    (hSY_bd : (S.add Y).size ≤ 16 * (n + 2) ^ 3)
    (h4200 : 4200 * Y.size + 8200 ≤ 2000 * (n + 2) ^ 7)
    (hYY_fn : ∀ b1 : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n)),
      b0.IsPrefix b1 → Σ' idx, b1.HasEq idx (Y.mul Y) Y)
    (r_ih : AFRes b0 (fallingProd F S k) (.const 0) (150000 * (k + 1) * (n + 2) ^ 7))
    (r_sum_eq : ∀ b1 : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n)),
      AFRes b1 S' (S.add Y) (1000 * (n + 2) ^ 4)) :
    AFRes b0 (fallingProd F S' (k + 1)) (.const 0)
      (150000 * (k + 1 + 1) * (n + 2) ^ 7) :=
  let res := r_ih.chain fun b1 p1 _ hIH =>
    let hYY := (hYY_fn b1 p1).2
    let r_one : AFRes b1 (Y.oneSub.mul Y.oneSub) Y.oneSub (2000 * (n + 2) ^ 7) :=
      (afIdemOneSub b1 hYY).weaken h4200
    let r_br1 := afFallingProdZeroBr1 F r_one.b S Y k n hk1 hk2 hY_bd hS_3 hY_3 hSY_bd
      r_one.hasEq (hYY.mono r_one.pref) (hIH.mono r_one.pref)
    let r_br2 := afFallingProdZeroBr2 F r_br1.b S Y k n hk1 hk2 hS_3 hY_3 hSY_bd
      (hYY.mono (r_one.pref.trans r_br1.pref)) (hIH.mono (r_one.pref.trans r_br1.pref))
    let r_tail := afFallingProdZeroTail F r_br2.b S S' Y k n hk2 hk3 hY_bd hS'_3 hSY_bd
      (r_br1.hasEq.mono r_br2.pref) r_br2.hasEq r_sum_eq
    afFallingProdZeroCombine r_one r_br1 r_br2 r_tail
  res.weaken (by
    have hex : 150000 * (k + 1 + 1) * (n + 2) ^ 7 =
        150000 * (k + 1) * (n + 2) ^ 7 + 150000 * (n + 2) ^ 7 := by ring
    have hsz := res.size_le
    omega)

private theorem prefHoleSumSucc_h40 {n lenK sumK szY : Nat}
    (hY : szY ≤ 7 * (n + 1) ^ 2) (hlen : lenK ≤ n) (hsum : sumK ≤ 8 * (n + 2) ^ 3) :
    40 * (lenK + 1) * (sumK + szY + lenK + 1 + 3) ≤ 640 * (n + 2) ^ 4 ∧
    szY ≤ 7 * (n + 2) ^ 4 := by
  have h2_3 := n2_2pow n 3
  have hY2 := le_trans hY (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left (by omega : n + 1 ≤ n + 2) 2))
  have h23 : (n + 2) ^ 2 ≤ (n + 2) ^ 3 := n2_pow (by decide)
  have hY3 := le_trans hY2 (Nat.mul_le_mul_left 7 h23)
  have h4n : 4 * (n + 2) ≤ (n + 2) ^ 3 := by
    have := Nat.mul_le_mul_right (n + 2) (n2_2pow n 2)
    have : (n + 2) ^ 2 * (n + 2) = (n + 2) ^ 3 := by ring
    omega
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 40 (by omega : lenK + 1 ≤ n + 2))
    (by omega : sumK + szY + lenK + 1 + 3 ≤ 16 * (n + 2) ^ 3)
  have : 40 * (n + 2) * (16 * (n + 2) ^ 3) = 640 * (n + 2) ^ 4 := by ring
  have h34 : (n + 2) ^ 3 ≤ (n + 2) ^ 4 := n2_pow (by decide)
  exact ⟨by omega, le_trans hY3 (Nat.mul_le_mul_left 7 h34)⟩

private def afPrefHoleSumSucc (F : Type) [Field F] {n : Nat}
    (b1 : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n))) (k : Nat) (hk : k < n) :
    AFRes b1 (prefHoleSum F n (k + 1)) ((prefHoleSum F n k).add (holeSum F n ⟨k, hk⟩))
      (1000 * (n + 2) ^ 4) :=
  let S := prefHoleSum F n k
  let S' := prefHoleSum F n (k + 1)
  let jk : Fin n := ⟨k, hk⟩
  let Y := holeSum F n jk
  let hs := ((List.finRange n).take k).map (holeSum F n)
  have htake : (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [jk] := by
    rw [List.take_succ_eq_append_getElem (by rw [List.length_finRange]; exact hk)]; simp [jk]
  let rb := afSymmM ((afCongrAddP (afRefl b1 S) (fun b2 _ => afSymmM (afAddZero b2 Y))).thenTransP
    fun b2 _ => afSumListAppend b2 hs [Y])
  (rb.cast (by dsimp only [S', S, prefHoleSum, hs]; rw [htake, List.map_append]; rfl) rfl).weaken (by
    have hlen : hs.length ≤ n := by
      rw [List.length_map, List.length_take, List.length_finRange]; exact Nat.min_le_right k n
    have hsum_bd : (hs.map AlgFormula.size).sum ≤ 8 * (n + 2) ^ 3 := by
      have h := prefHoleSum_size_le F n k; dsimp only [prefHoleSum] at h; rw [AlgFormula.size_sumList] at h; exact by
        change (hs.map AlgFormula.size).sum + hs.length + 1 ≤ 8 * (n + 2) ^ 3 at h; omega
    have h_sum_app : (AlgFormula.sumList F (hs ++ [Y])).size ≤ 8 * (n + 2) ^ 3 := by
      rw [show hs ++ [Y] = (((List.finRange n).take k) ++ [jk]).map (holeSum F n) by simp [hs, Y], ← htake]
      exact prefHoleSum_size_le F n (k + 1)
    have ⟨h40, hY4⟩ := prefHoleSumSucc_h40 (holeSum_size_le F n jk) hlen hsum_bd
    have h34 := n2_pow (n := n) (by decide : 3 ≤ 4)
    have h14 := n2_1pow n 4
    have hS4 : S.size ≤ 8 * (n + 2) ^ 4 := le_trans (prefHoleSum_size_le F n k) (Nat.mul_le_mul_left 8 h34)
    have hS'4 : (AlgFormula.sumList F (hs ++ [Y])).size ≤ 8 * (n + 2) ^ 4 :=
      le_trans h_sum_app (Nat.mul_le_mul_left 8 h34)
    have hrb := rb.size_le
    have hc0 : (AlgFormula.const (0 : F) : AlgFormula F ((n + 1) * n)).size = 1 := rfl
    have hyc_sum : (AlgFormula.sumList F [Y]).size = Y.size + 2 := by simp [AlgFormula.sumList, AlgFormula.size]
    have : 1000 * (n + 2) ^ 4 = 640 * (n + 2) ^ 4 + 360 * (n + 2) ^ 4 := by ring
    simp only [List.map_singleton, List.sum_singleton, List.length_singleton, hyc_sum, hc0, AlgFormula.size] at *
    dsimp only [Y] at *; omega)

private theorem fallingProdZero_h4200 {n ySz : Nat} (hY : ySz ≤ 7 * (n + 2) ^ 2) :
    4200 * ySz + 8200 ≤ 2000 * (n + 2) ^ 7 := by
  have := Nat.mul_le_mul_right ((n + 2) ^ 2) (n2_2pow n 5)
  have : (n + 2) ^ 5 * (n + 2) ^ 2 = (n + 2) ^ 7 := by ring
  have := Nat.mul_le_mul_left 4200 hY
  have : 29400 * (n + 2) ^ 2 ≤ 32000 * (n + 2) ^ 2 := Nat.mul_le_mul_right _ (by decide)
  have : 32000 * (n + 2) ^ 2 = 1000 * (32 * (n + 2) ^ 2) := by ring
  have : 1000 * (32 * (n + 2) ^ 2) ≤ 1000 * (n + 2) ^ 7 := Nat.mul_le_mul_left 1000 (by omega)
  have := n2_2pow n 7; omega

private noncomputable def afFallingProdZero (F : Type) [Field F] {n : Nat}
    (b0 : AlgFregeBuilder F (cnfToAlgAxioms F (phpCNF n)))
    (hHole : ∀ j : Fin n, Σ' idx, b0.HasEq idx ((holeSum F n j).mul (holeSum F n j)) (holeSum F n j)) :
    ∀ k : Nat, k ≤ n →
      AFRes b0 (fallingProd F (prefHoleSum F n k) k) (.const 0)
        (150000 * (k + 1) * (n + 2) ^ 7)
  | 0, _ =>
      let S0 := prefHoleSum F n 0
      have hS0 : S0 = .const 0 := by simp [S0, prefHoleSum, AlgFormula.sumList]
      have hsub0 : S0.sub (.const ((0 : Nat) : F)) =
          (AlgFormula.const (0 : F)).add (AlgFormula.const (0 : F)).neg := by
        simp [S0, hS0, AlgFormula.sub]
      let r0' := (afCongrAddP (afRefl b0 (.const (0 : F)))
        (fun b1 _ => afConstNeg b1 (0 : F))).thenTransP fun b1 _ =>
          afConstAdd b1 (0 : F) (-(0 : F))
      let r0 : AFRes b0 (S0.sub (.const ((0 : Nat) : F))) (.const 0) 40 :=
        (r0'.cast hsub0.symm (by simp)).weaken (by dsimp only [AlgFormula.size]; decide)
      let fs := (List.range 1).map fun s : Nat => S0.sub (.const (s : F))
      have hfs0 : fs[0]'(by simp [fs]) = S0.sub (.const ((0 : Nat) : F)) := by simp [fs]
      let r1 := r0.chain fun b1 _ _ h =>
        afProdListZeroOfMem b1 fs 0 (by simp [fs]) (hfs0 ▸ h)
      r1.weaken (by
        have hsum : (fs.map AlgFormula.size).sum = 4 := by simp [fs, S0, hS0, AlgFormula.sub, AlgFormula.size]
        have hlen : fs.length = 1 := by simp [fs]
        rw [hsum, hlen]; exact le_trans (by decide : _ ≤ 150000 * (0 + 1) * 1)
          (Nat.mul_le_mul_left _ (n2_1pow n 7)))
  | k + 1, hk =>
      let r_ih := afFallingProdZero F b0 hHole k (by omega)
      let S := prefHoleSum F n k
      let S' := prefHoleSum F n (k + 1)
      let jk : Fin n := ⟨k, hk⟩
      let Y := holeSum F n jk
      have hY_bd : Y.size ≤ 7 * (n + 2) ^ 2 :=
        le_trans (holeSum_size_le F n jk) (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left (by omega) 2))
      have hY_3 : Y.size ≤ 7 * (n + 2) ^ 3 :=
        le_trans hY_bd (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by omega) (by decide)))
      have hS_3 : S.size ≤ 8 * (n + 2) ^ 3 := prefHoleSum_size_le F n k
      have hS'_3 : S'.size ≤ 8 * (n + 2) ^ 3 := prefHoleSum_size_le F n (k + 1)
      have hSY_bd : (S.add Y).size ≤ 16 * (n + 2) ^ 3 := by
        have : (S.add Y).size = S.size + Y.size + 1 := rfl
        have h13 : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow 3 _ (by omega)
        omega
      afFallingProdZeroStep F (by omega) (by omega) (by omega) hY_bd hS_3 hS'_3 hY_3
        hSY_bd (fallingProdZero_h4200 hY_bd) (fun _ p1 => ⟨(hHole jk).1, (hHole jk).2.mono p1⟩)
        r_ih (fun b1 => afPrefHoleSumSucc F b1 k hk)

private theorem evalFallingConst_step_bounds {m fpSz fp1Sz : Nat}
    (hfp : fpSz ≤ (m + 1) * (1 + 5)) (hfp1 : fp1Sz ≤ (m + 2) * (1 + 5)) :
    fpSz ≤ 6 * (m + 2) ^ 2 ∧ fp1Sz ≤ 6 * (m + 2) ^ 2 ∧ 1 ≤ (m + 2) ^ 2 ∧
    1000 * (m + 1 + 2) ^ 3 =
      1000 * (m + 2) ^ 3 + 3000 * (m + 2) ^ 2 + 3000 * (m + 2) + 1000 := by
  have hm2 := n2_self_sq m
  have : (m + 2) ^ 2 * 6 = 6 * (m + 2) ^ 2 := by ring
  have := Nat.mul_le_mul_right 6 (by omega : m + 1 ≤ m + 2)
  have := Nat.mul_le_mul_right 6 hm2
  exact ⟨by omega, by omega, n2_1pow m 2, by ring⟩

private def afEvalFallingConst (F : Type) [Field F] {N : Nat} {axioms : List (AlgFormula F N)}
    (b : AlgFregeBuilder F axioms) (v : F) : ∀ m : Nat,
      AFRes b (fallingProd F (.const v) m)
        (.const ((List.range (m + 1)).map (fun s : Nat => v - (s : F)) |>.prod))
        (1000 * (m + 2) ^ 3)
  | 0 =>
      let r1 := afCongrAddP (afRefl b (.const v)) (fun b1 _ => afConstNeg b1 ((0 : Nat) : F))
      let r2 := r1.thenTransP fun b1 _ => afConstAdd b1 v (-((0 : Nat) : F))
      let r3 := (afCongrMulP r2 (fun b1 _ => afRefl b1 (.const 1))).thenTransP fun b1 _ =>
        afMulOne b1 (.const (v + -((0 : Nat) : F)))
      (r3.cast (by simp [fallingProd, AlgFormula.prodList, AlgFormula.sub])
        (by simp [sub_eq_add_neg])).weaken (by simp [AlgFormula.size])
  | m + 1 =>
      let r_ih := (afFallingProdSuccRight b (.const v) m).thenTransP fun b1 _ =>
        afCongrMulP (afEvalFallingConst F b1 v m) fun b2 _ =>
          (afCongrAddP (afRefl b2 (.const v)) (fun b3 _ => afConstNeg b3 ((m + 1 : Nat) : F))).thenTransP
            fun b3 _ => afConstAdd b3 v (-((m + 1 : Nat) : F))
      let r_fin := r_ih.thenTransP fun b1 _ =>
        afConstMul b1 ((List.range (m + 1)).map (fun s : Nat => v - (s : F)) |>.prod) (v + -((m + 1 : Nat) : F))
      (r_fin.cast rfl (by
        rw [@List.range_succ (m + 1), List.map_append, List.prod_append, List.map_singleton,
          List.prod_singleton, sub_eq_add_neg])).weaken (by
        have hcs : ∀ c : F, (AlgFormula.const c : AlgFormula F N).size = 1 := fun _ => rfl
        have hs := fallingProd_size_le (.const v : AlgFormula F N) (m + 1)
        have hs0 := fallingProd_size_le (.const v : AlgFormula F N) m
        simp only [AlgFormula.size, AlgFormula.sub, hcs] at hs hs0
        obtain ⟨hfp_le, hfp1_le, h1m, hex⟩ := evalFallingConst_step_bounds hs0 hs
        have hsz := r_fin.size_le
        simp only [AlgFormula.size, AlgFormula.sub, hcs] at hsz ⊢; omega)

private theorem php_fallingConst_ne_zero (F : Type) [Field F] [CharZero F] (n : Nat) :
    ((List.range (n + 1)).map fun s : Nat => ((n + 1 : Nat) : F) - (s : F)).prod ≠ 0 := by
  have hprod_nz : ∀ (ls : List F), (∀ x ∈ ls, x ≠ 0) → ls.prod ≠ 0 := by
    intro ls hls
    induction ls with
    | nil => simp
    | cons a as ih =>
        rw [List.prod_cons]
        exact mul_ne_zero (hls a List.mem_cons_self)
          (ih fun y hy => hls y (List.mem_cons_of_mem a hy))
  apply hprod_nz
  intro x hx
  obtain ⟨s, hs, hfx⟩ := List.mem_map.mp hx
  have hs_lt : s < n + 1 := List.mem_range.mp hs
  rw [← hfx]
  intro h0
  have heqN : n + 1 = s := Nat.cast_injective (sub_eq_zero.mp h0)
  omega

private theorem grigoriev_hirsch_php_bounds {n phsB fpB fcB : Nat}
    (hphs : phsB ≤ 8 * (n + 2) ^ 3) (hfp : fpB ≤ (n + 1) * (phsB + 5)) (hfc : fcB ≤ (n + 1) * (1 + 5)) :
    400 * (n + 2) ^ 3 * (phsB + 1 + 6) ≤ 6000 * (n + 2) ^ 9 ∧ 1000 * (n + 2) ^ 3 ≤ 1000 * (n + 2) ^ 9 ∧
    fpB ≤ 15 * (n + 2) ^ 9 ∧ fcB ≤ 6 * (n + 2) ^ 9 ∧ 1 ≤ (n + 2) ^ 9 := by
  have h03 := n2_1pow n 3
  have h09 := n2_1pow n 9
  have hS_con : 400 * (n + 2) ^ 3 * (phsB + 1 + 6) ≤ 6000 * (n + 2) ^ 9 := by
    have h1 := Nat.mul_le_mul_left (400 * (n + 2) ^ 3) (by omega : phsB + 1 + 6 ≤ 15 * (n + 2) ^ 3)
    have h2 : 400 * (n + 2) ^ 3 * (15 * (n + 2) ^ 3) = 6000 * (n + 2) ^ 6 := by ring
    rw [h2] at h1; exact le_trans h1 (Nat.mul_le_mul_left 6000 (n2_pow (by decide : 6 ≤ 9)))
  have hS_prod : fpB ≤ 15 * (n + 2) ^ 9 := by
    have h1 := le_trans hfp (Nat.mul_le_mul (by omega : n + 1 ≤ n + 2) (by omega : phsB + 5 ≤ 15 * (n + 2) ^ 3))
    have h2 : (n + 2) * (15 * (n + 2) ^ 3) = 15 * (n + 2) ^ 4 := by ring
    rw [h2] at h1; exact le_trans h1 (Nat.mul_le_mul_left 15 (n2_pow (by decide : 4 ≤ 9)))
  have hS_cprod : fcB ≤ 6 * (n + 2) ^ 9 := by
    have h1 := le_trans hfc (Nat.mul_le_mul_right 6 (le_trans (by omega : n + 1 ≤ n + 2) (n2_self_sq n)))
    have h2 : (n + 2) ^ 2 * 6 = 6 * (n + 2) ^ 2 := by ring
    rw [h2] at h1; exact le_trans h1 (Nat.mul_le_mul_left 6 (n2_pow (by decide : 2 ≤ 9)))
  exact ⟨hS_con, Nat.mul_le_mul_left _ (n2_pow (by decide)), hS_prod, hS_cprod, h09⟩

private theorem grigoriev_hirsch_php_outer_bounds (n : Nat) :
    6000 * ((n + 1) * n) * (n + 2) ^ 3 ≤ 6000 * (n + 2) ^ 9 ∧
    600 * n * (n + 1) ^ 2 * (n + 2) ≤ 600 * (n + 2) ^ 9 ∧
    4000 * (n + 1) * (n + 2) ^ 4 ≤ 4000 * (n + 2) ^ 9 ∧
    150000 * (n + 1) * (n + 2) ^ 7 ≤ 150000 * (n + 2) ^ 9 := by
  have hmul : (n + 1) * n ≤ (n + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have h121 : n * (n + 1) ^ 2 * (n + 2) ≤ (n + 2) ^ 4 := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul (by omega : n ≤ n + 2)
      (Nat.pow_le_pow_left (by omega : n + 1 ≤ n + 2) 2)) (le_refl (n + 2))
    have : (n + 2) * (n + 2) ^ 2 * (n + 2) = (n + 2) ^ 4 := by ring
    omega
  have hY : (n + 1) * n * (n + 2) ^ 3 ≤ (n + 2) ^ 9 :=
    le_trans (Nat.mul_le_mul_right ((n + 2) ^ 3) hmul)
      (le_trans (le_of_eq (by ring)) (n2_pow (by decide : 5 ≤ 9)))
  have hD : n * (n + 1) ^ 2 * (n + 2) ≤ (n + 2) ^ 9 := le_trans h121 (n2_pow (by decide : 4 ≤ 9))
  have hH : (n + 1) * (n + 2) ^ 4 ≤ (n + 2) ^ 9 :=
    le_trans (Nat.mul_le_mul_right ((n + 2) ^ 4) (by omega : n + 1 ≤ n + 2))
      (le_trans (le_of_eq (by ring)) (n2_pow (by decide : 5 ≤ 9)))
  have hF : (n + 1) * (n + 2) ^ 7 ≤ (n + 2) ^ 9 :=
    le_trans (Nat.mul_le_mul_right ((n + 2) ^ 7) (by omega : n + 1 ≤ n + 2))
      (le_trans (le_of_eq (by ring)) (n2_pow (by decide : 8 ≤ 9)))
  exact ⟨by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 6000 hY,
    by have h600 := Nat.mul_le_mul_left 600 hD; rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h600; exact h600,
    by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4000 hH,
    by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 150000 hF⟩

/-- **Main Polynomial-Size `AlgFrege` Refutation of `PHP_n` Over `[CharZero F]`:**
For every field `F` of characteristic zero, `phpCNF n` admits an extension-free algebraic Frege
proof of formula size `≤ C * (n + 2) ^ K`. -/
theorem grigoriev_hirsch_php_poly_algFrege (F : Type) [Field F] [CharZero F] :
    ∃ C K : Nat, ∀ n : Nat,
      ∃ π : AlgFregeProof F (cnfToAlgAxioms F (phpCNF n)), π.size ≤ C * (n + 2) ^ K := by
  refine ⟨1000000, 9, fun n => ?_⟩
  let b0 := AlgFregeBuilder.empty F (cnfToAlgAxioms F (phpCNF n))
  let stY := afBuildAllYIdem F b0 ((n + 1) * n)
  let stDis := afAllHoleYDisjoint F stY.b n (le_refl n)
  let stHole := afBuildAllHoleIdem F stDis.b
    (fun i j => let p := stY.hidem i j (phpVar n i j).isLt; ⟨p.1, p.2.mono stDis.pref⟩)
    (fun i₁ i₂ j hne => let p := stDis.hdis i₁ i₂ j j.isLt hne; ⟨p.1, p.2⟩) n (le_refl n)
  let r_fall := afFallingProdZero F stHole.b (fun j => stHole.hhole j j.isLt) n (le_refl n)
  let r_sum : AFRes stHole.b (.const 1) (.const 0) (670000 * (n + 2) ^ 9) :=
    (r_fall.chain fun b1 _ _ hFall =>
      (afTotalHoleSumEq F b1).chain fun b2 p_eq _ hSum =>
        let r_con := afFallingProdCongr b2 hSum n
        let r_eval := r_con.thenTransP fun b3 _ => afEvalFallingConst F b3 ((n + 1 : Nat) : F) n
        let r_p0 := (afSymmM r_eval).thenTransP fun b3 hp3 =>
          afUseEq b3 (hFall.mono (p_eq.trans hp3))
        let c : F := ((List.range (n + 1)).map fun s : Nat => ((n + 1 : Nat) : F) - (s : F)).prod
        have hc_ne : c ≠ 0 := php_fallingConst_ne_zero F n
        let r_inv := r_p0.chain fun b3 _ _ hc0 => afIdealMul b3 (.const c⁻¹) hc0
        let r_mul := r_inv.chain fun b3 _ _ hInv =>
          (afSymmM (afConstMul b3 c⁻¹ c)).thenTransP fun b4 hp4 => afUseEq b4 (hInv.mono hp4)
        (r_mul.cast (by rw [inv_mul_cancel₀ hc_ne]) rfl).weaken (by
          have hS2 := fallingProd_size_le (.const ((n + 1 : Nat) : F) : AlgFormula F ((n + 1) * n)) n
          simp only [AlgFormula.size] at hS2 ⊢
          obtain ⟨hCon_b, hC3_b, hFp_b, hFc_b, h09⟩ := grigoriev_hirsch_php_bounds (prefHoleSum_size_le F n n)
            (fallingProd_size_le (prefHoleSum F n n) n) hS2
          omega : _ ≤ 20000 * (n + 2) ^ 9)).weaken (by
      have hF_b := (grigoriev_hirsch_php_outer_bounds n).2.2.2
      omega)
  let r_bd : AFRes b0 (.const 1) (.const 0) (990000 * (n + 2) ^ 9) :=
    { b := r_sum.b, idx := r_sum.idx,
      pref := stY.pref.trans (stDis.pref.trans (stHole.pref.trans r_sum.pref)), hasEq := r_sum.hasEq,
      size_le := by
        have hY := stY.size_le
        have hb0 : b0.size = 0 := by simp [b0, AlgFregeBuilder.size, AlgFregeBuilder.empty]
        have hD := stDis.size_le
        have hH := stHole.size_le
        have hS := r_sum.size_le
        obtain ⟨hY_b, hD_b, hH_b, hF_b⟩ := grigoriev_hirsch_php_outer_bounds n
        omega }
  let fin := afFinishProof r_bd
  refine ⟨fin.1, le_trans fin.2 ?_⟩
  have h19 : 1 ≤ (n + 2) ^ 9 := Nat.one_le_pow 9 _ (by omega)
  omega

/-! ## Section 5: Strict Characteristic-Zero Dominance `PC_F ⊊_p AlgFrege_F` -/

section
open PNP.PolynomialCalculusPHP (PCLine PCRule PCValid sparsePolyToMvPoly toMvPoly_boolAxiomCircuit pcValid_append)
open PNP.AlgebraicProofCore (PCStep pcLines pcLinesAux polySize pcEvalStep)
open PNP.IdealProofSystem (AlgCircuit cnfToPolySystem SparsePoly)

private noncomputable def algCorePC_to_phpPC_go {R : Type} [CommRing R] {n : Nat} (cnf : CNF n)
    (axiomsCore : List (MvPolynomial (Fin n) R)) (axiomsPhp : List (AlgCircuit R n))
    (hax_eq : ∀ j (h1 : j < axiomsCore.length) (h2 : j < axiomsPhp.length),
      axiomsCore[j]'h1 = (axiomsPhp[j]'h2).toMvPoly)
    (hc_len : axiomsCore.length = cnf.length) (hp_len : axiomsPhp.length = cnf.length) :
    ∀ (steps : List (PCStep R n)) (prevAlg : List (MvPolynomial (Fin n) R))
      (prevLines : List (PCLine R n)),
      (hlen : prevLines.length = prevAlg.length + 1) → PCValid axiomsPhp [] prevLines →
      sparsePolyToMvPoly (prevLines[0]'(hlen ▸ Nat.zero_lt_succ prevAlg.length)).poly = 0 →
      (∀ k (hk : k < prevAlg.length),
        sparsePolyToMvPoly (prevLines[k + 1]'(hlen ▸ Nat.succ_lt_succ hk)).poly = prevAlg[k]'hk) →
      { lines : List (PCLine R n) // PCValid axiomsPhp [] lines ∧
        (lines.map fun l => (sparsePolyToMvPoly l.poly).support.card).sum =
          ((pcLinesAux axiomsCore prevAlg steps).map polySize).sum ∧
        (lines.length ≥ 1) ∧
        (∀ hne : lines ≠ [],
          (pcLinesAux axiomsCore prevAlg steps).getLast? =
            some (sparsePolyToMvPoly (lines.getLast hne).poly) ∨ (prevAlg = [] ∧ steps = [])) }
  | [], prevAlg, prevLines, hlen, hval, hz, hspec =>
      ⟨prevLines, hval, by
        clear * - hlen hz hspec
        have h0 : (sparsePolyToMvPoly
            (prevLines[0]'(hlen ▸ Nat.zero_lt_succ prevAlg.length)).poly).support.card = 0 := by rw [hz]; simp
        cases prevLines with
        | nil => simp at hlen
        | cons l0 rest =>
            have hr : rest.length = prevAlg.length := by simp at hlen; omega
            have heq : (rest.map fun l => (sparsePolyToMvPoly l.poly).support.card) = prevAlg.map polySize := by
              refine List.ext_getElem (by simp [hr]) fun k _ h2 => ?_
              have hk : k < prevAlg.length := by simpa using h2
              have hget := hspec k hk
              simp only [List.getElem_cons_succ] at hget
              simp [hget, polySize]
            simp only [List.map_cons, List.sum_cons, show (sparsePolyToMvPoly l0.poly).support.card = 0 from h0,
              zero_add, pcLinesAux]
            rw [heq],
        by omega, fun hne => by
        cases hpa : prevAlg with
        | nil => right; exact ⟨rfl, rfl⟩
        | cons a as =>
            left
            have hk : prevAlg.length - 1 < prevAlg.length :=
              Nat.sub_lt (List.length_pos_iff_ne_nil.mpr (by simp [hpa])) one_pos
            have hlast1' : prevLines.getLast hne = prevLines[prevAlg.length - 1 + 1]'(by omega) := by
              rw [List.getLast_eq_getElem]
              congr 1
              omega
            have hlast2 : (a :: as).getLast (List.cons_ne_nil a as) = prevAlg[prevAlg.length - 1]'hk := by
              simp only [← hpa, List.getLast_eq_getElem]
            rw [hlast1', hspec (prevAlg.length - 1) hk, ← hlast2, pcLinesAux,
              List.getLast?_eq_some_getLast (List.cons_ne_nil a as)]⟩
  | s :: ss, prevAlg, prevLines, hlen, hval, hz, hspec =>
      let p := pcEvalStep axiomsCore prevAlg s
      let sp := mvToSparsePoly p
      have hsp : sparsePolyToMvPoly sp = p := by
        dsimp only [sparsePolyToMvPoly]
        simpa using evalHom_mvToSparsePoly MvPolynomial.C MvPolynomial.X p
      let mapIdx (k : Nat) : Nat := if k < prevAlg.length then k + 1 else 0
      have hmap_val : ∀ k, ∃ h : mapIdx k < prevLines.length,
          sparsePolyToMvPoly (prevLines[mapIdx k]'h).poly = prevAlg.getD k 0 := by
        intro k
        by_cases hk : k < prevAlg.length
        · refine ⟨by dsimp [mapIdx]; simp [hk]; omega, ?_⟩
          simp only [mapIdx, hk, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hk, Option.getD_some]
          exact hspec k hk
        · refine ⟨by dsimp [mapIdx]; simp [hk]; omega, ?_⟩
          simp only [mapIdx, hk, ↓reduceIte, hz]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk)]
          rfl
      let rulePhp : PCRule R n := match s with
        | .axiomStep j => if j < cnf.length then .axiomStep j else .zeroStep
        | .boolStep i => .boolStep i
        | .lincomb a idx₁ b idx₂ => .linCombStep a b (mapIdx idx₁) (mapIdx idx₂)
        | .mulVar idx v => .mulVarStep v (mapIdx idx)
      let linePhp : PCLine R n := { rule := rulePhp, poly := sp }
      have hline_val : linePhp.Valid axiomsPhp (prevLines.map PCLine.poly) := by
        dsimp only [linePhp, rulePhp, PCLine.Valid]
        cases s with
        | axiomStep j =>
            dsimp only
            split_ifs with hj
            · refine ⟨by omega, ?_⟩
              rw [hsp]
              dsimp only [p, pcEvalStep]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
              exact hax_eq j (by omega) (by omega)
            · rw [hsp]
              dsimp only [p, pcEvalStep]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
              rfl
        | boolStep i =>
            dsimp only
            rw [hsp, toMvPoly_boolAxiomCircuit]
            rfl
        | lincomb a idx₁ b idx₂ =>
            obtain ⟨h1, hm1⟩ := hmap_val idx₁
            obtain ⟨h2, hm2⟩ := hmap_val idx₂
            refine ⟨by simp; exact h1, by simp; exact h2, ?_⟩
            rw [hsp]
            simp only [List.getElem_map, hm1, hm2]
            dsimp only [p, pcEvalStep]
            simp only [Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq]
        | mulVar idx v =>
            obtain ⟨h1, hm1⟩ := hmap_val idx
            refine ⟨by simp; exact h1, ?_⟩
            rw [hsp]
            dsimp only [p, pcEvalStep]
            simp only [List.getElem_map, hm1]
      have hval_next : PCValid axiomsPhp [] (prevLines ++ [linePhp]) := by
        refine pcValid_append axiomsPhp [] prevLines [linePhp] hval ?_
        simpa using ⟨hline_val, trivial⟩
      let rec1 := algCorePC_to_phpPC_go cnf axiomsCore axiomsPhp hax_eq hc_len hp_len
        ss (prevAlg ++ [p]) (prevLines ++ [linePhp]) (by simp [hlen]) hval_next
        (by simpa [List.getElem_append_left (by omega : 0 < prevLines.length)] using hz)
        (fun k hk => by
          simp only [List.length_append, List.length_singleton] at hk
          by_cases hkp : k < prevAlg.length
          · simpa [List.getElem_append_left (by omega : k + 1 < prevLines.length),
              List.getElem_append_left hkp] using hspec k hkp
          · have hkeq : k = prevAlg.length := by omega
            subst hkeq; have hleft : prevLines.length = prevAlg.length + 1 := hlen; simp [linePhp, hsp, hleft])
      ⟨rec1.1, rec1.2.1, rec1.2.2.1, rec1.2.2.2.1, fun hne => by
        rcases rec1.2.2.2.2 hne with h | ⟨h0, _⟩
        · exact Or.inl h
        · simp at h0⟩

/-- **Monomial-Count Preserving Bridge `AlgebraicProofCore.PCProof → PolynomialCalculusPHP.PCProof`:**
Compiles any `mvPolynomial`-based `AlgebraicProofCore.PCProof` into a `PolynomialCalculusPHP.PCProof`
over `cnfToPolySystem R cnf` with `.monomialCount ≤ π.size`. -/
theorem algCorePC_to_phpPC_monomial {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (π : PNP.AlgebraicProofCore.PCProof R (cnf.map (PNP.AlgebraicProofCore.clausePoly R))) :
    ∃ π' : PNP.PolynomialCalculusPHP.PCProof R (PNP.IdealProofSystem.cnfToPolySystem R cnf),
      π'.monomialCount ≤ π.size := by
  let axiomsCore := cnf.map (PNP.AlgebraicProofCore.clausePoly R)
  let axiomsPhp := cnfToPolySystem R cnf
  let zeroLine : PCLine R n := { rule := .zeroStep, poly := [] }
  have hz0 : sparsePolyToMvPoly zeroLine.poly = 0 := by
    simp [zeroLine, sparsePolyToMvPoly, SparsePoly.evalHom]
  have hax_eq : ∀ j (h1 : j < axiomsCore.length) (h2 : j < axiomsPhp.length),
      axiomsCore[j]'h1 = (axiomsPhp[j]'h2).toMvPoly := by
    intro j h1 h2
    have hc : j < cnf.length := by simpa [axiomsCore] using h1
    simp only [axiomsCore, axiomsPhp, cnfToPolySystem, List.getElem_map, AlgCircuit.toMvPoly]
    exact (evalHom_clauseToCircuit_mv (R := R) cnf[j]).symm
  let res := algCorePC_to_phpPC_go cnf axiomsCore axiomsPhp hax_eq
    (by simp [axiomsCore]) (by simp [axiomsPhp, cnfToPolySystem])
    π.steps [] [zeroLine] rfl ⟨hz0, trivial⟩ hz0 (fun _ h => absurd h (Nat.not_lt_zero _))
  have hlast_one := π.last_one
  have hne : res.1 ≠ [] := fun h => by have := res.2.2.2.1; rw [h, List.length_nil] at this; omega
  refine ⟨⟨res.1, res.2.1, hne, ?_⟩, ?_⟩
  · rcases res.2.2.2.2 hne with h | ⟨_, hs0⟩
    · dsimp only [pcLines] at hlast_one
      exact Option.some.inj (hlast_one.symm.trans h).symm
    · rw [hs0] at hlast_one
      dsimp only [pcLines, pcLinesAux] at hlast_one
      simp at hlast_one
  · dsimp only [PNP.PolynomialCalculusPHP.PCProof.monomialCount, PNP.AlgebraicProofCore.PCProof.size]
    change (res.1.map fun l => (sparsePolyToMvPoly l.poly).support.card).sum ≤
      ((pcLines axiomsCore π.steps).map polySize).sum + 1
    rw [res.2.2.1]
    exact Nat.le_add_right _ 1

end

private theorem exp_dominates_mul_pow (A E : Nat) : ∃ n : Nat, A * (n + 2) ^ E < 2 ^ n := by
  let x := A + 2 * (E + 2) * E + 4
  let n := (E + 2) * x
  refine ⟨n, ?_⟩
  have hlt2 : ∀ k, k < 2 ^ k := fun k => Nat.lt_pow_self (by decide : 1 < 2)
  have hAx : A < 2 ^ x := lt_trans (by dsimp only [x]; omega) (hlt2 x)
  have hpow1 : (2 * (E + 2)) ^ E ≤ 2 ^ x :=
    le_trans (Nat.pow_le_pow_left (le_of_lt (hlt2 _)) E)
      (by rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) (by dsimp only [x]; omega))
  have hpow2 : x ^ E ≤ 2 ^ (E * x) := by
    rw [Nat.mul_comm, Nat.pow_mul]; exact Nat.pow_le_pow_left (le_of_lt (hlt2 x)) E
  have hn2 : n + 2 ≤ 2 * (E + 2) * x := by
    have h1 : 2 ≤ n := Nat.le_trans (by decide : 2 ≤ 2 * 1) (Nat.mul_le_mul (by omega) (by dsimp only [x]; omega))
    have : n + n = 2 * (E + 2) * x := by dsimp only [n]; ring
    omega
  have hmul : (n + 2) ^ E ≤ 2 ^ x * 2 ^ (E * x) :=
    le_trans (Nat.pow_le_pow_left hn2 E) (by rw [Nat.mul_pow]; exact Nat.mul_le_mul hpow1 hpow2)
  calc A * (n + 2) ^ E < 2 ^ x * (n + 2) ^ E := Nat.mul_lt_mul_of_pos_right hAx (Nat.one_le_pow E _ (by omega))
    _ ≤ 2 ^ x * (2 ^ x * 2 ^ (E * x)) := Nat.mul_le_mul_left _ hmul
    _ = 2 ^ n := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; dsimp only [n]; ring

private theorem not_pSimulates_algFrege_via_php {F : Type} [Field F] [CharZero F]
    {S : CNFProofSystem} (hS : ∀ n : Nat, ∀ π : S.Proof (phpCNF n), 2 ^ n ≤ S.size π) :
    ¬ PSimulates S (algFregeCNFSystem F) := by
  rintro ⟨c, k, hsim⟩
  obtain ⟨C, K, hpoly⟩ := grigoriev_hirsch_php_poly_algFrege F
  obtain ⟨n, hn⟩ := exp_dominates_mul_pow (c * (C + 6) ^ k) ((K + 3) * k)
  obtain ⟨πAF, hπAF⟩ := hpoly n
  obtain ⟨πS, hπS⟩ := hsim (π := πAF)
  have h1 : 1 ≤ n + 2 := by omega
  have hAF_bd := le_trans hπAF (Nat.mul_le_mul_left C (Nat.pow_le_pow_right h1 (by omega : K ≤ K + 3)))
  have hcnf_bd := le_trans (cnfSize_phpCNF_le n)
    (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right h1 (by omega : 3 ≤ K + 3)))
  have hvar_bd : (n + 1) * n + 2 ≤ 2 * (n + 2) ^ (K + 3) := by
    have hmul : (n + 1) * n ≤ (n + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : 2 ≤ (n + 2) ^ 2 := le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) 2)
    have := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right h1 (by omega : 2 ≤ K + 3))
    omega
  have hZ : (algFregeCNFSystem F).size πAF + cnfSize (phpCNF n) + (n + 1) * n + 2 ≤ (C + 6) * (n + 2) ^ (K + 3) := by
    have : C * (n + 2) ^ (K + 3) + 4 * (n + 2) ^ (K + 3) + 2 * (n + 2) ^ (K + 3) =
        (C + 6) * (n + 2) ^ (K + 3) := by ring
    change πAF.size + cnfSize (phpCNF n) + (n + 1) * n + 2 ≤ _
    omega
  have hub : S.size πS ≤ c * (C + 6) ^ k * (n + 2) ^ ((K + 3) * k) := by
    have := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hZ k)
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc] at this
    exact le_trans hπS this
  have := hS n πS
  omega

/-- **Unconditional Strict Characteristic-Zero Dominance (`PC_F ⊊_p AlgFrege_F`):**
Over every `[Field F] [CharZero F]`, extension-free algebraic formula proofs `AlgFrege_F`
polynomially simulate `PC_F` (in both `PolynomialCalculusPHP` and `AlgebraicProofCore`
representations), whereas `PC_F` requires `2 ^ n` monomials on `phpCNF n` and therefore cannot
polynomially simulate `AlgFrege_F`. -/
theorem pc_strictly_p_dominated_by_algFrege_charZero (F : Type) [Field F] [CharZero F] :
    (PSimulates (algFregeCNFSystem F) (PNP.PolynomialCalculusPHP.pcCNFSystem F) ∧
      ¬ PSimulates (PNP.PolynomialCalculusPHP.pcCNFSystem F) (algFregeCNFSystem F)) ∧
    (PSimulates (algFregeCNFSystem F) (PNP.AlgebraicProofCore.pcCNFSystem F) ∧
      ¬ PSimulates (PNP.AlgebraicProofCore.pcCNFSystem F) (algFregeCNFSystem F)) := by
  have hsim := pc_p_simulates_in_algFrege F
  refine ⟨⟨hsim.2, not_pSimulates_algFrege_via_php fun n π => ?_⟩,
    ⟨hsim.1, not_pSimulates_algFrege_via_php fun n π => ?_⟩⟩
  · exact le_trans (PNP.RazborovPCPHPLowerBound.pc_php_exponential_monomial_size_lower_bound F n π)
      π.monomialCount_le_size
  · obtain ⟨π', hπ'⟩ := algCorePC_to_phpPC_monomial π
    exact le_trans (PNP.RazborovPCPHPLowerBound.pc_php_exponential_monomial_size_lower_bound F n π') hπ'

end PNP.GrigorievHirschPHPFormulaProof
