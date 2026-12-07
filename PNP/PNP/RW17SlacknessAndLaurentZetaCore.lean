/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ODonnellSoSBitComplexity
import PNP.BinaryRatPolyWordCore
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Raghavendra-Weitz (`ICALP '17`) Interior-Slackness Bit Complexity & Laurent (`2003`) Zeta-Mobius PSD Core

This module formalizes two foundational structural theorems in Sum-of-Squares (`SoS`) and
semidefinite lift-and-project hierarchies:

1. **Raghavendra-Weitz (`ICALP '17`, `arXiv:1702.05139`) Interior-Slackness Bit-Complexity
   Converse Bridging `PNP.ODonnellSoSBitComplexity`:**
   - Pinpoints the boundary degeneracy of O'Donnell's system (`odonnell_boundary_pinch`): at
     `odonnellPoint n`, every equality in `odonnellEqs n` vanishes and `odonnellBallIneq n > 1/2`,
     while `odonnellTargetIneq n` evaluates to `-1 / 2^(2^n)` (doubly-exponentially small margin).
   - Proves the sharp converse (`rw17_perturbed_odonnell_deg2_poly_bits`,
     `rw17_vs_odonnell_bit_complexity_sharpness`): introducing any strict interior slack
     `delta = 1 / 2^(2 * k)` (`-x_n - delta >= 0`) on the exact same equality system
     `odonnellEqs n` collapses the degree-`2` `SoS` certificate from `>= 2^(n - 1) / 2` binary bits
     to `<= 2 * k + 24` bits under `BinaryRatPolyWordCore` (independent of `n`).
   - Proves strict interior PSD matrix quantization (`rw17_strict_psd_perturbation_stability`,
     `rw17_dyadic_quantize_preserves_psd_and_poly_bits`): any `eta`-strictly-positive-definite
     symmetric rational Gram matrix `G` with entries in `[-B, B]` rounds entrywise to dyadic
     rationals of precision `2^s >= 4 * m / eta` while preserving `eta / 2`-strict PSD-ness and
     achieving polynomial binary bit-length `O(m^2 * (log B + log(m / eta)))`.

2. **Monique Laurent (*Math. Oper. Res.* 2003, `doi:10.1287/moor.28.3.470.16391`) Exact Boolean
   Lattice Zeta/Mobius Rank-1 PSD Diagonalization & `Lasserre_1` vs. `SA_1` Strict Separation:**
   - Defines the exact Zeta (`boolZeta`) and Mobius (`boolMobius`) matrices on the Boolean lattice
     `Finset (Fin n)` and proves exact two-sided inversion (`boolZeta_mul_boolMobius`,
     `boolMobius_mul_boolZeta`).
   - Proves Laurent's moment-matrix congruence (`laurent_moment_matrix_congruence`):
     `M_n(y) = Z * diag(M * y) * Z^T`, yielding the exact equivalence
     (`laurent_full_moment_psd_iff_nonneg_weights`) between PSD-ness of `M_n(y)` and nonnegativity
     of all Mobius-inverted atomic weights `w(T)` (rank-1 PSD decomposition).
   - Proves the strict separation `Lasserre_1 < SA_1` on the clique polytope `K_4`
     (`laurent_k4_lasserre1_le_one`, `laurent_k4_sa1_witness_four_thirds`): every `Lasserre_1`
     moment vector satisfies `sum_i y_i <= 1`, whereas the explicit `SA_1` point `y_i = 1/3`,
     `y_{ij} = 0` satisfies every level-1 Sherali-Adams constraint yet achieves `sum_i y_i = 4/3`
     and fails `M_1(y) >= 0` with exact witness `v^T M_1(y) v = -1/3 < 0`, accompanied by concrete
     `decide`-verified checks (`witness_laurent_k4_sa1_vs_lasserre1_and_mobius`).

## References

- Prasad Raghavendra and Benjamin Weitz (2017), *On the Bit Complexity of Sum-of-Squares Proofs*,
  *ICALP 2017*, `arXiv:1702.05139`.
- Monique Laurent (2003), *A Comparison of the Sherali-Adams, Lovasz-Schrijver, and Lasserre
  Relaxations for 0-1 Programming*, *Math. Oper. Res.* 28(3):470-496
  (`doi:10.1287/moor.28.3.470.16391`).
- Ryan O'Donnell (2017), *SOS Is Not Obviously Automatizable, Even Approximately*, *ITCS 2017*.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RW17SlacknessAndLaurentZetaCore

open PNP.ODonnellSoSBitComplexity
open PNP.BinaryRatPolyWordCore
open PNP.HeytingRefutationLattice (pairWord_length)

/-! ## Section 1: O'Donnell Boundary Pinch vs. RW17 Strict Interior Slackness -/

/-- **O'Donnell Boundary Pinch (`odonnell_boundary_pinch`):** at the unique root `odonnellPoint n`
of `odonnellEqs n`, every equality vanishes, `odonnellBallIneq n` lies strictly inside `(1/2, 1]`,
and `odonnellTargetIneq n` has only the doubly-exponentially small violation `-1 / 2^(2^n)`. -/
theorem odonnell_boundary_pinch (n : Nat) :
    (forall g, g ∈ odonnellEqs n -> MvPolynomial.eval (odonnellPoint n) g = 0) /\
    (1 / 2 < MvPolynomial.eval (odonnellPoint n) (odonnellBallIneq n) /\
      MvPolynomial.eval (odonnellPoint n) (odonnellBallIneq n) <= 1) /\
    MvPolynomial.eval (odonnellPoint n) (odonnellTargetIneq n) =
      -(1 / ((2 ^ (2 ^ n) : Nat) : Rat)) := by
  refine And.intro (odonnellPoint_eqs_zero n) (And.intro (odonnellPoint_ball_bounds n) ?_)
  simp [odonnellTargetIneq, odonnellPoint, odonnellVal]

/-- Target inequality with strict interior slack `delta`: `-x_n - delta >= 0`. -/
noncomputable def odonnellSlackedTarget (n : Nat) (delta : Rat) :
    MvPolynomial (Fin (n + 1)) Rat :=
  odonnellTargetIneq n - MvPolynomial.C delta

/-- Putinar / Schmudgen Sum-of-Squares refutation for O'Donnell's system with interior slack
`delta` on the target inequality `-x_n - delta >= 0`. -/
structure PerturbedOdonnellSoSRefutation (n : Nat) (delta : Rat) where
  -- Certified constant (`certConst < 0` refutes feasibility).
  certConst : Rat
  -- Free sum-of-squares multiplier polynomials.
  sqFree : List (MvPolynomial (Fin (n + 1)) Rat)
  -- Sum-of-squares multipliers on `odonnellSlackedTarget n delta`.
  sqTarget : List (MvPolynomial (Fin (n + 1)) Rat)
  -- Sum-of-squares multipliers on `odonnellBallIneq n`.
  sqBall : List (MvPolynomial (Fin (n + 1)) Rat)
  -- Sum-of-squares multipliers on the product of slacked target and ball.
  sqBoth : List (MvPolynomial (Fin (n + 1)) Rat)
  -- Ideal multipliers paired with `odonnellEqs n`.
  eqMults : List (MvPolynomial (Fin (n + 1)) Rat)
  -- Exact arity match with `odonnellEqs n`.
  eqLen : eqMults.length = (odonnellEqs n).length
  -- Algebraic Positivstellensatz identity over `MvPolynomial (Fin (n + 1)) Rat`.
  identity :
    MvPolynomial.C certConst =
      sumSq sqFree +
      sumSq sqTarget * odonnellSlackedTarget n delta +
      sumSq sqBall * odonnellBallIneq n +
      sumSq sqBoth * odonnellSlackedTarget n delta * odonnellBallIneq n +
      idealDot eqMults (odonnellEqs n)

/-- Maximum total degree across all summands of a `PerturbedOdonnellSoSRefutation`. -/
noncomputable def PerturbedOdonnellSoSRefutation.degree {n : Nat} {delta : Rat}
    (P : PerturbedOdonnellSoSRefutation n delta) : Nat :=
  max (listMaxNat (P.sqFree.map (fun s => (s ^ 2).totalDegree)))
    (max (listMaxNat (P.sqTarget.map (fun s => (s ^ 2 * odonnellSlackedTarget n delta).totalDegree)))
      (max (listMaxNat (P.sqBall.map (fun s => (s ^ 2 * odonnellBallIneq n).totalDegree)))
        (max (listMaxNat
            (P.sqBoth.map (fun s =>
              (s ^ 2 * odonnellSlackedTarget n delta * odonnellBallIneq n).totalDegree)))
          (listMaxNat
            (List.zipWith (fun m g => (m * g).totalDegree) P.eqMults (odonnellEqs n))))))

/-- Helper: `sumSq` evaluates to a nonnegative rational at every point. -/
private theorem eval_sumSq_nn {n : Nat} (ps : List (MvPolynomial (Fin (n + 1)) Rat))
    (x : Fin (n + 1) -> Rat) : 0 <= MvPolynomial.eval x (sumSq ps) := by
  induction ps with
  | nil => simp [sumSq]
  | cons p ps ih =>
      simp only [sumSq, List.map_cons, List.sum_cons, map_add, map_pow] at ih ⊢
      exact add_nonneg (sq_nonneg _) ih

/-- Helper: `idealDot` vanishes at any common root of `gs`. -/
private theorem eval_idealDot_zero {n : Nat} :
    forall (ms gs : List (MvPolynomial (Fin (n + 1)) Rat)) (x : Fin (n + 1) -> Rat),
      (forall g, g ∈ gs -> MvPolynomial.eval x g = 0) ->
      MvPolynomial.eval x (idealDot ms gs) = 0
  | [], _, _, _ => by change MvPolynomial.eval _ 0 = 0; exact map_zero _
  | _ :: _, [], _, _ => by change MvPolynomial.eval _ 0 = 0; exact map_zero _
  | m :: ms, g :: gs, x, hg => by
      simp only [idealDot, map_add, map_mul]
      have hg0 : MvPolynomial.eval x g = 0 := hg g (List.mem_cons_self ..)
      have hgs := eval_idealDot_zero ms gs x (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg'))
      rw [hg0, hgs]
      ring

/-- Soundness of `PerturbedOdonnellSoSRefutation` whenever `certConst < 0`. -/
theorem PerturbedOdonnellSoSRefutation.sound {n : Nat} {delta : Rat}
    (P : PerturbedOdonnellSoSRefutation n delta) (hneg : P.certConst < 0)
    (x : Fin (n + 1) -> Rat)
    (heqs : forall g, g ∈ odonnellEqs n -> MvPolynomial.eval x g = 0)
    (htgt : 0 <= MvPolynomial.eval x (odonnellSlackedTarget n delta))
    (hball : 0 <= MvPolynomial.eval x (odonnellBallIneq n)) :
    False := by
  have hid := congrArg (MvPolynomial.eval x) P.identity
  simp only [MvPolynomial.eval_C, map_add, map_mul] at hid
  have h0 := eval_sumSq_nn P.sqFree x
  have h1 := mul_nonneg (eval_sumSq_nn P.sqTarget x) htgt
  have h2 := mul_nonneg (eval_sumSq_nn P.sqBall x) hball
  have h3 := mul_nonneg (mul_nonneg (eval_sumSq_nn P.sqBoth x) htgt) hball
  have h4 := eval_idealDot_zero P.eqMults (odonnellEqs n) x heqs
  linarith

/-- Helper: `idealDot` against a list where only the unique index `j0` has nonzero multiplier `c`. -/
private theorem idealDot_indicator_finRange {n : Nat} (j0 : Fin n)
    (c : MvPolynomial (Fin (n + 1)) Rat) (f : Fin n -> MvPolynomial (Fin (n + 1)) Rat) :
    forall (xs : List (Fin n)), xs.Nodup -> j0 ∈ xs ->
      idealDot (xs.map (fun j => if j = j0 then c else 0)) (xs.map f) = c * f j0 := by
  intro xs
  induction xs with
  | nil => intro _ hmem; cases hmem
  | cons a rest ih =>
      intro hnd hmem
      obtain ⟨hanin, hrest_nd⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, idealDot]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · simp only [↓reduceIte]
        have hrest0 : idealDot (rest.map (fun j => if j = j0 then c else 0)) (rest.map f) = 0 := by
          clear ih hrest_nd hnd hmem
          induction rest with
          | nil => rfl
          | cons b bs ihb =>
              have hba : b ≠ j0 := fun h => hanin (h ▸ List.mem_cons_self ..)
              have hnin_bs : j0 ∉ bs := fun h => hanin (List.mem_cons_of_mem _ h)
              simp only [List.map_cons, idealDot, hba, ↓reduceIte, zero_mul, zero_add]
              exact ihb hnin_bs
        rw [hrest0, add_zero]
      · have hne : a ≠ j0 := fun h => hanin (h ▸ hrest)
        simp only [hne, ↓reduceIte, zero_mul, zero_add]
        exact ih hrest_nd hrest

/-- Helper: bit-length upper bound for `encodeRatB ((2 ^ k : Nat) : Rat)`. -/
private theorem encodeRatB_two_pow_length_le (k : Nat) :
    (encodeRatB ((2 ^ k : Nat) : Rat)).length <= 2 * k + 18 := by
  unfold encodeRatB
  rw [pairWord_length]
  have hnum_eq : (((2 ^ k : Nat) : Rat)).num = ((2 ^ k : Nat) : Int) := by
    norm_cast
  have hden_eq : (((2 ^ k : Nat) : Rat)).den = 1 := by
    norm_cast
  rw [hnum_eq, hden_eq]
  have h1 := encodeIntB_length_le_log2 ((2 ^ k : Nat) : Int)
  have h2 := encodeNatB_length_le_log2 1
  have hlog : Nat.log2 (((2 ^ k : Nat) : Int).natAbs) = k := by
    rw [Int.natAbs_natCast]
    exact Nat.log2_two_pow
  rw [hlog] at h1
  have hlog1 : Nat.log2 1 = 0 := by decide
  rw [hlog1] at h2
  omega

/-- **RW17 Interior-Slackness Polynomial Bit-Complexity Converse
(`rw17_perturbed_odonnell_deg2_poly_bits`):**
For every `n >= 1` and every dyadic interior slack `delta = 1 / 2^(2 * k)`, O'Donnell's exact
equality system `odonnellEqs n` with slacked target `-x_n - delta >= 0` admits an explicit
degree-`<= 2` `PerturbedOdonnellSoSRefutation` (`certConst = -1`) together with a canonical
`BinaryRatTerm n` encoding `enc` of `P.sqTarget ++ P.sqBoth` whose total binary bit-length is at
most `2 * k + 20` (linear in `k`, completely independent of `n`). -/
theorem rw17_perturbed_odonnell_deg2_poly_bits {n : Nat} (hn : 1 <= n) (k : Nat) :
    let delta : Rat := 1 / ((2 ^ (2 * k) : Nat) : Rat)
    Exists (fun P : PerturbedOdonnellSoSRefutation n delta =>
      P.certConst = -1 /\
      P.degree <= 2 /\
      Exists (fun enc : List (List (BinaryRatTerm n)) =>
        enc.map decodeBinaryRatTerms = P.sqTarget ++ P.sqBoth /\
        binaryPolyListBitLen enc <= 2 * k + 20)) := by
  intro delta
  let c : Rat := ((2 ^ k : Nat) : Rat)
  let c2 : Rat := ((2 ^ (2 * k) : Nat) : Rat)
  have hc_sq : c ^ 2 = c2 := by
    dsimp only [c, c2]
    have hnat : ((2 : Nat) ^ k) ^ 2 = 2 ^ (2 * k) := by
      rw [← Nat.pow_mul, Nat.mul_comm]
    exact_mod_cast hnat
  have hc2_pos : (0 : Rat) < c2 := by
    dsimp only [c2]
    exact_mod_cast Nat.pow_pos (show 0 < 2 by decide) (n := 2 * k)
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  let eqMults : List (MvPolynomial (Fin (n + 1)) Rat) :=
    0 :: (List.finRange n).map (fun j => if j = lastIdx then MvPolynomial.C c2 else 0)
  let xPrev : MvPolynomial (Fin (n + 1)) Rat := MvPolynomial.X ⟨n - 1, by omega⟩
  let xLast : MvPolynomial (Fin (n + 1)) Rat := MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩
  have hstep_eq : odonnellEqStep n lastIdx = xLast - xPrev ^ 2 := by
    unfold odonnellEqStep
    dsimp only [lastIdx, xLast, xPrev]
    have hidx : (⟨n - 1 + 1, Nat.succ_lt_succ (show n - 1 < n by omega)⟩ : Fin (n + 1)) =
        ⟨n, Nat.lt_succ_self n⟩ := by
      ext; simp; omega
    rw [hidx]
  have hideal : idealDot eqMults (odonnellEqs n) = MvPolynomial.C c2 * (xLast - xPrev ^ 2) := by
    unfold odonnellEqs
    dsimp only [eqMults]
    simp only [idealDot, zero_mul, zero_add]
    rw [idealDot_indicator_finRange lastIdx (MvPolynomial.C c2) (odonnellEqStep n)
      (List.finRange n) (List.nodup_finRange n) (List.mem_finRange lastIdx), hstep_eq]
  have hid :
      MvPolynomial.C (-1 : Rat) =
        sumSq [MvPolynomial.C c * xPrev] +
        sumSq [MvPolynomial.C c] * odonnellSlackedTarget n delta +
        sumSq [] * odonnellBallIneq n +
        sumSq [] * odonnellSlackedTarget n delta * odonnellBallIneq n +
        idealDot eqMults (odonnellEqs n) := by
    rw [hideal]
    simp only [sumSq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_mul]
    unfold odonnellSlackedTarget odonnellTargetIneq
    change MvPolynomial.C (-1 : Rat) =
      (MvPolynomial.C c * xPrev) ^ 2 + (MvPolynomial.C c) ^ 2 * (-xLast - MvPolynomial.C delta) +
        MvPolynomial.C c2 * (xLast - xPrev ^ 2)
    have hcsq_poly : (MvPolynomial.C c : MvPolynomial (Fin (n + 1)) Rat) ^ 2 = MvPolynomial.C c2 := by
      rw [← map_pow, hc_sq]
    have hc2_delta : c2 * delta = 1 := by
      dsimp only [delta, c2]
      field_simp [hc2_pos.ne']
    have hmul_poly :
        (MvPolynomial.C c2 : MvPolynomial (Fin (n + 1)) Rat) * MvPolynomial.C delta =
          MvPolynomial.C 1 := by
      rw [← map_mul, hc2_delta]
    calc
      MvPolynomial.C (-1 : Rat)
          = -MvPolynomial.C (1 : Rat) := by rw [← map_neg]
      _ = -(MvPolynomial.C c2 * MvPolynomial.C delta) := by rw [hmul_poly]
      _ = (MvPolynomial.C c) ^ 2 * xPrev ^ 2 +
            (MvPolynomial.C c) ^ 2 * (-xLast - MvPolynomial.C delta) +
            MvPolynomial.C c2 * (xLast - xPrev ^ 2) := by
          rw [hcsq_poly]
          ring
      _ = (MvPolynomial.C c * xPrev) ^ 2 +
            (MvPolynomial.C c) ^ 2 * (-xLast - MvPolynomial.C delta) +
            MvPolynomial.C c2 * (xLast - xPrev ^ 2) := by
          rw [mul_pow]
  let P : PerturbedOdonnellSoSRefutation n delta :=
    { certConst := -1
      sqFree := [MvPolynomial.C c * xPrev]
      sqTarget := [MvPolynomial.C c]
      sqBall := []
      sqBoth := []
      eqMults := eqMults
      eqLen := by simp [eqMults, odonnellEqs]
      identity := hid }
  have hdeg : P.degree <= 2 := by
    unfold PerturbedOdonnellSoSRefutation.degree
    refine max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_)))
    · simp only [P, listMaxNat, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
      refine max_le ?_ (Nat.zero_le 2)
      rw [mul_pow, ← map_pow]
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow]
    · simp only [P, listMaxNat, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
      refine max_le ?_ (Nat.zero_le 2)
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      have h1 : ((MvPolynomial.C c : MvPolynomial (Fin (n + 1)) Rat) ^ 2).totalDegree = 0 := by
        rw [← map_pow, MvPolynomial.totalDegree_C]
      have h2 : (odonnellSlackedTarget n delta).totalDegree <= 2 := by
        unfold odonnellSlackedTarget
        refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
        · exact odonnellTargetIneq_totalDegree_le_two n
        · rw [MvPolynomial.totalDegree_C]; omega
      omega
    · simp [P, listMaxNat]
    · simp [P, listMaxNat]
    · rw [listMaxNat_le_iff]
      intro d hd
      have hzip : forall {alpha beta gamma : Type} (f : alpha -> beta -> gamma)
          (xs : List alpha) (ys : List beta) (z : gamma),
          z ∈ List.zipWith f xs ys ->
            Exists (fun x => x ∈ xs /\ Exists (fun y => y ∈ ys /\ f x y = z)) := by
        intro alpha beta gamma f xs
        induction xs with
        | nil => intro ys z hz; cases ys <;> simp at hz
        | cons x xs ih =>
            intro ys z hz
            cases ys with
            | nil => simp at hz
            | cons y ys =>
                simp only [List.zipWith_cons_cons, List.mem_cons] at hz
                rcases hz with rfl | hz'
                · exact ⟨x, List.mem_cons_self .., y, List.mem_cons_self .., rfl⟩
                · obtain ⟨x', hx', y', hy', rfl⟩ := ih ys z hz'
                  exact ⟨x', List.mem_cons_of_mem _ hx', y', List.mem_cons_of_mem _ hy', rfl⟩
      obtain ⟨m, hm, g, hg, rfl⟩ := hzip (fun m g => (m * g).totalDegree) eqMults (odonnellEqs n) d hd
      have hm_deg : m.totalDegree = 0 := by
        dsimp only [eqMults] at hm
        rw [List.mem_cons] at hm
        rcases hm with rfl | hm'
        · exact MvPolynomial.totalDegree_zero
        · rw [List.mem_map] at hm'
          obtain ⟨j, _, rfl⟩ := hm'
          split_ifs
          · exact MvPolynomial.totalDegree_C _
          · exact MvPolynomial.totalDegree_zero
      have hg_deg : g.totalDegree <= 2 := by
        simp only [odonnellEqs, List.mem_cons, List.mem_map, List.mem_finRange] at hg
        rcases hg with rfl | ⟨j, _, rfl⟩
        · exact odonnellEq0_totalDegree_le_two n
        · exact odonnellEqStep_totalDegree_le_two n j
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      omega
  let term0 : BinaryRatTerm n :=
    { monom := 0
      ratW := encodeRatB c
      canon := isCanonRatB_encodeRatB c }
  let enc : List (List (BinaryRatTerm n)) := [[term0]]
  have henc_dec : enc.map decodeBinaryRatTerms = P.sqTarget ++ P.sqBoth := by
    simp only [enc, P, List.append_nil, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    unfold decodeBinaryRatTerms
    simp only [term0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      decodeRatB_encodeRatB]
    exact congrFun MvPolynomial.monomial_zero' c
  have henc_len : binaryPolyListBitLen enc <= 2 * k + 20 := by
    unfold binaryPolyListBitLen binaryRatTermsBitLen
    simp only [enc, term0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hlen := encodeRatB_two_pow_length_le k
    dsimp only [c]
    omega
  exact ⟨P, rfl, hdeg, enc, henc_dec, henc_len⟩

/-- **RW17 vs. O'Donnell Sharp Bit-Complexity Separation (`rw17_vs_odonnell_bit_complexity_sharpness`):**
On O'Donnell's exact equality system `odonnellEqs n` (`n >= 1`):
1. At boundary slack `delta = 0`, an exact degree-`2` `RealSoSRefutation` exists, yet every
   canonical `BinaryRatTerm` encoding of `P.sqTarget ++ P.sqBoth` requires `>= 2^(n - 1)` bits
   (specifically `2^(n - 1) <= 2 * binaryPolyListBitLen enc + 1`).
2. Under any strict interior slack `delta = 1 / 2^(2 * k)`, an exact degree-`2`
   `PerturbedOdonnellSoSRefutation` exists with binary bit-length `<= 2 * k + 20`, completely
   independent of `n`. -/
theorem rw17_vs_odonnell_bit_complexity_sharpness {n : Nat} (hn : 1 <= n) (k : Nat) :
    (Exists (fun P : RealSoSRefutation n => P.certConst = -1 /\ P.degree <= 2) /\
      (forall (P : RealSoSRefutation n) (enc : List (List (BinaryRatTerm n))),
        P.certConst <= -(1 / 2 : Rat) ->
        enc.map decodeBinaryRatTerms = P.sqTarget ++ P.sqBoth ->
        2 ^ (n - 1) <= 2 * binaryPolyListBitLen enc + 1)) /\
    (let delta : Rat := 1 / ((2 ^ (2 * k) : Nat) : Rat)
     Exists (fun P : PerturbedOdonnellSoSRefutation n delta =>
      P.certConst = -1 /\
      P.degree <= 2 /\
      Exists (fun enc : List (List (BinaryRatTerm n)) =>
        enc.map decodeBinaryRatTerms = P.sqTarget ++ P.sqBoth /\
        binaryPolyListBitLen enc <= 2 * k + 20))) := by
  refine And.intro (And.intro ?_ ?_) (rw17_perturbed_odonnell_deg2_poly_bits hn k)
  · obtain ⟨P, hcert, hdeg, _, _⟩ := odonnell_has_deg2_sos_proof n
    exact ⟨P, hcert, hdeg⟩
  · intro P enc hcert henc
    exact odonnell_sos_exponential_bit_complexity hn P (ε := 1 / 2) (by norm_num)
      (by linarith) enc henc

/-! ## Section 2: RW17 Strict Interior PSD Matrix Quantization to Polynomial Bit-Length -/

/-- A rational `m x m` matrix represented as `Fin m -> Fin m -> Rat`. -/
abbrev QMat (m : Nat) := Fin m -> Fin m -> Rat

/-- Quadratic form `v^T G v = sum_{i,j} v i * G i j * v j` over `Rat`. -/
def qQuadForm {m : Nat} (G : QMat m) (v : Fin m -> Rat) : Rat :=
  Finset.univ.sum (fun i => Finset.univ.sum (fun j => v i * G i j * v j))

/-- Squared Euclidean norm `||v||_2^2 = sum_i (v i)^2` over `Rat`. -/
def qVecNormSq {m : Nat} (v : Fin m -> Rat) : Rat :=
  Finset.univ.sum (fun i => (v i) ^ 2)

/-- Strict interior positive definiteness: `G` is symmetric, `0 < eta`, and
`eta * ||v||_2^2 <= v^T G v` for all `v : Fin m -> Rat`. -/
def IsStrictInteriorPSD {m : Nat} (G : QMat m) (eta : Rat) : Prop :=
  (forall i j, G i j = G j i) /\
  0 < eta /\
  (forall v : Fin m -> Rat, eta * qVecNormSq v <= qQuadForm G v)

/-- Entrywise perturbation bound between two symmetric rational matrices. -/
def QEntryPerturbBound {m : Nat} (G G' : QMat m) (eps : Rat) : Prop :=
  (forall i j, G' i j = G' j i) /\
  (forall i j, |G' i j - G i j| <= eps)

/-- Rational Cauchy-Schwarz for `L1` vs `L2`: `(sum_i |v i|)^2 <= m * sum_i (v i)^2`. -/
theorem rat_l1_sq_le_card_mul_l2_sq {m : Nat} (v : Fin m -> Rat) :
    (Finset.univ.sum (fun i => |v i|)) ^ 2 <= (m : Rat) * qVecNormSq v := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin m)))
    (f := fun _ => (1 : Rat)) (g := fun i => |v i|)
  have h1 : Finset.univ.sum (fun i : Fin m => (1 : Rat) * |v i|) =
      Finset.univ.sum (fun i => |v i|) := by
    refine Finset.sum_congr rfl (fun i _ => one_mul _)
  have h2 : Finset.univ.sum (fun _ : Fin m => (1 : Rat) ^ 2) = (m : Rat) := by
    simp
  have h3 : Finset.univ.sum (fun i : Fin m => |v i| ^ 2) = qVecNormSq v := by
    unfold qVecNormSq
    refine Finset.sum_congr rfl (fun i _ => sq_abs _)
  rw [h1, h2, h3] at hcs
  exact hcs

/-- **RW17 Strict Interior PSD Perturbation Stability (`rw17_strict_psd_perturbation_stability`):**
if `G` is `eta`-strictly interior PSD (`0 < m`) and `G'` is symmetric with entrywise error
`|G' i j - G i j| <= eta / (2 * m)`, then `G'` remains `(eta / 2)`-strictly interior PSD. -/
theorem rw17_strict_psd_perturbation_stability {m : Nat} (hm : 0 < m) {G G' : QMat m} {eta : Rat}
    (hG : IsStrictInteriorPSD G eta)
    (hpert : QEntryPerturbBound G G' (eta / (2 * (m : Rat)))) :
    IsStrictInteriorPSD G' (eta / 2) := by
  rcases hG with ⟨_, heta_pos, hG_quad⟩
  rcases hpert with ⟨hG'_symm, hG'_err⟩
  refine ⟨hG'_symm, by linarith, fun v => ?_⟩
  have hm_pos : (0 : Rat) < (m : Rat) := Nat.cast_pos.mpr hm
  have hdiff_abs : |qQuadForm G' v - qQuadForm G v| <= (eta / 2) * qVecNormSq v := by
    have hrew : qQuadForm G' v - qQuadForm G v =
        Finset.univ.sum (fun i => Finset.univ.sum (fun j => v i * (G' i j - G i j) * v j)) := by
      unfold qQuadForm
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hrew]
    have htri : |Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
        v i * (G' i j - G i j) * v j))| <=
        Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
          |v i| * (eta / (2 * (m : Rat))) * |v j|)) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun i _ => ?_))
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun j _ => ?_))
      rw [abs_mul, abs_mul]
      have h1 : |v i| * |G' i j - G i j| <= |v i| * (eta / (2 * (m : Rat))) :=
        mul_le_mul_of_nonneg_left (hG'_err i j) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have hfactor : Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
          |v i| * (eta / (2 * (m : Rat))) * |v j|)) =
        (eta / (2 * (m : Rat))) * (Finset.univ.sum (fun i => |v i|)) ^ 2 := by
      have hinner : forall i : Fin m,
          Finset.univ.sum (fun j => |v i| * (eta / (2 * (m : Rat))) * |v j|) =
            |v i| * ((eta / (2 * (m : Rat))) * Finset.univ.sum (fun j => |v j|)) := by
        intro i
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [Finset.sum_congr rfl (fun i _ => hinner i), ← Finset.sum_mul]
      ring
    have hcs := rat_l1_sq_le_card_mul_l2_sq v
    have heps_nn : 0 <= eta / (2 * (m : Rat)) := by positivity
    have hbound : (eta / (2 * (m : Rat))) * (Finset.univ.sum (fun i => |v i|)) ^ 2 <=
        (eta / 2) * qVecNormSq v := by
      calc
        (eta / (2 * (m : Rat))) * (Finset.univ.sum (fun i => |v i|)) ^ 2
            <= (eta / (2 * (m : Rat))) * ((m : Rat) * qVecNormSq v) :=
              mul_le_mul_of_nonneg_left hcs heps_nn
        _ = (eta / 2) * qVecNormSq v := by
              field_simp [hm_pos.ne']
    exact le_trans htri (by rw [hfactor]; exact hbound)
  have hge := (abs_le.mp hdiff_abs).1
  linarith [hG_quad v]

/-- Dyadic rounding of a rational `q` to the grid `Z / 2^s`: `floor(2^s * q) / 2^s`. -/
def dyadicFloor (s : Nat) (q : Rat) : Rat :=
  ((Int.floor (((2 ^ s : Nat) : Rat) * q) : Int) : Rat) / ((2 ^ s : Nat) : Rat)

/-- Entrywise dyadic quantization of a matrix `G : QMat m` at precision `2^s`. -/
def dyadicQuantizeMat {m : Nat} (s : Nat) (G : QMat m) : QMat m :=
  fun i j => dyadicFloor s (G i j)

/-- Exact rounding error bound `|dyadicFloor s q - q| <= 1 / 2^s`. -/
theorem abs_dyadicFloor_sub_le (s : Nat) (q : Rat) :
    |dyadicFloor s q - q| <= 1 / ((2 ^ s : Nat) : Rat) := by
  unfold dyadicFloor
  have hpow : (0 : Rat) < ((2 ^ s : Nat) : Rat) := by
    exact_mod_cast Nat.pow_pos (show 0 < 2 by decide) (n := s)
  have hfl_le : ((Int.floor (((2 ^ s : Nat) : Rat) * q) : Int) : Rat) <=
      ((2 ^ s : Nat) : Rat) * q := Int.floor_le _
  have hlt_fl : ((2 ^ s : Nat) : Rat) * q <
      ((Int.floor (((2 ^ s : Nat) : Rat) * q) : Int) : Rat) + 1 := Int.lt_floor_add_one _
  have hrew : ((Int.floor (((2 ^ s : Nat) : Rat) * q) : Int) : Rat) / ((2 ^ s : Nat) : Rat) - q =
      (((Int.floor (((2 ^ s : Nat) : Rat) * q) : Int) : Rat) - ((2 ^ s : Nat) : Rat) * q) /
        ((2 ^ s : Nat) : Rat) := by
    field_simp [hpow.ne']
  rw [hrew, abs_div, abs_of_pos hpow]
  refine (div_le_div_iff_of_pos_right hpow).mpr ?_
  rw [abs_le]
  constructor <;> linarith

/-- Canonical binary encoding of a dyadic matrix entry `dyadicFloor s q` via `mkRatNatDen`. -/
def dyadicEntryWord (s : Nat) (q : Rat) : List Bool :=
  mkRatNatDen (Int.floor (((2 ^ s : Nat) : Rat) * q)) (2 ^ s)

/-- **RW17 Strict Interior PSD Dyadic Quantization & Bit-Length Bound
(`rw17_dyadic_quantize_preserves_psd_and_poly_bits`):**
for any `eta`-strictly-interior PSD matrix `G : QMat m` (`0 < m`) with entry bound
`|G i j| <= (B : Rat)` and precision `s` satisfying `2 * (m : Rat) <= eta * (2 ^ s : Rat)`,
the quantized matrix `G' = dyadicQuantizeMat s G` is `(eta / 2)`-strictly-interior PSD, each entry
word `dyadicEntryWord s (G i j)` is canonical and decodes to `G' i j`, and its binary bit-length is
bounded by `2 * Nat.log2 (B * 2 ^ s + 1) + s + 15` (polynomial in `log B` and `s = O(log(m/eta))`). -/
theorem rw17_dyadic_quantize_preserves_psd_and_poly_bits {m : Nat} (hm : 0 < m)
    {G : QMat m} {eta : Rat} (hG : IsStrictInteriorPSD G eta)
    (B s : Nat) (hB : forall i j, |G i j| <= (B : Rat))
    (hs : 2 * (m : Rat) <= eta * ((2 ^ s : Nat) : Rat)) :
    IsStrictInteriorPSD (dyadicQuantizeMat s G) (eta / 2) /\
    (forall i j,
      isCanonRatB (dyadicEntryWord s (G i j)) = true /\
      decodeRatB (dyadicEntryWord s (G i j)) = dyadicQuantizeMat s G i j /\
      (dyadicEntryWord s (G i j)).length <= 2 * Nat.log2 (B * 2 ^ s + 1) + s + 15) := by
  have hm_pos : (0 : Rat) < (m : Rat) := Nat.cast_pos.mpr hm
  have h2m_pos : (0 : Rat) < 2 * (m : Rat) := by linarith
  have hpow_nat : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have hpow_pos : (0 : Rat) < ((2 ^ s : Nat) : Rat) := Nat.cast_pos.mpr hpow_nat
  have hinv_le : 1 / ((2 ^ s : Nat) : Rat) <= eta / (2 * (m : Rat)) := by
    rw [div_le_div_iff₀ hpow_pos h2m_pos]
    linarith
  have hpert : QEntryPerturbBound G (dyadicQuantizeMat s G) (eta / (2 * (m : Rat))) := by
    constructor
    · intro i j
      unfold dyadicQuantizeMat
      rw [hG.1 i j]
    · intro i j
      exact le_trans (abs_dyadicFloor_sub_le s (G i j)) hinv_le
  refine ⟨rw17_strict_psd_perturbation_stability hm hG hpert, fun i j => ?_⟩
  refine ⟨isCanonRatB_mkRatNatDen _ hpow_nat, ?_, ?_⟩
  · unfold dyadicEntryWord dyadicQuantizeMat dyadicFloor
    exact decodeRatB_mkRatNatDen _ (2 ^ s)
  · unfold dyadicEntryWord mkRatNatDen
    rw [pairWord_length]
    let z : Int := Int.floor (((2 ^ s : Nat) : Rat) * G i j)
    have hlen1 := encodeIntB_length_le_log2 z
    have hlen2 := encodeNatB_length_le_log2 (2 ^ s)
    have hlog2 : Nat.log2 (2 ^ s) = s := Nat.log2_two_pow
    rw [hlog2] at hlen2
    have hnatAbs_le : z.natAbs <= B * 2 ^ s + 1 := by
      have hprod_abs : |((2 ^ s : Nat) : Rat) * G i j| <= ((B * 2 ^ s : Nat) : Rat) := by
        rw [abs_mul, abs_of_pos hpow_pos, Nat.cast_mul]
        have := mul_le_mul_of_nonneg_left (hB i j) hpow_pos.le
        linarith
      have hfl_le : (z : Rat) <= ((B * 2 ^ s + 1 : Nat) : Rat) := by
        have h1 : (z : Rat) <= ((2 ^ s : Nat) : Rat) * G i j := Int.floor_le _
        have h2 := (abs_le.mp hprod_abs).2
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      have hfl_ge : -(((B * 2 ^ s + 1 : Nat) : Rat)) <= (z : Rat) := by
        have h1 : ((2 ^ s : Nat) : Rat) * G i j < (z : Rat) + 1 := Int.lt_floor_add_one _
        have h2 := (abs_le.mp hprod_abs).1
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      have hle_int : z <= ((B * 2 ^ s + 1 : Nat) : Int) := by
        have : (z : Rat) <= ((((B * 2 ^ s + 1 : Nat) : Int)) : Rat) := by simpa using hfl_le
        exact Int.cast_le.mp this
      have hge_int : -(((B * 2 ^ s + 1 : Nat) : Int)) <= z := by
        have : (((-((B * 2 ^ s + 1 : Nat) : Int)) : Int) : Rat) <= (z : Rat) := by simpa using hfl_ge
        exact Int.cast_le.mp this
      omega
    have hlog_mono : Nat.log2 z.natAbs <= Nat.log2 (B * 2 ^ s + 1) := by
      by_cases hz0 : z.natAbs = 0
      · simp [hz0]
      · by_contra hgt
        have hsucc : Nat.log2 (B * 2 ^ s + 1) + 1 <= Nat.log2 z.natAbs := by omega
        have h1 : 2 ^ (Nat.log2 (B * 2 ^ s + 1) + 1) <= 2 ^ Nat.log2 z.natAbs :=
          Nat.pow_le_pow_right (by decide) hsucc
        have h2 : 2 ^ Nat.log2 z.natAbs <= z.natAbs := Nat.log2_self_le hz0
        have h3 : B * 2 ^ s + 1 < 2 ^ (Nat.log2 (B * 2 ^ s + 1) + 1) :=
          (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
        omega
    dsimp only [z] at hlen1 hlog_mono
    omega

/-! ## Section 3: Monique Laurent (`2003`) Boolean-Lattice Zeta/Mobius Rank-1 PSD Diagonalization -/

/-- Boolean-lattice Zeta matrix `Z(I, J) = 1` if `I <= J`, else `0`. -/
def boolZeta {n : Nat} (I J : Finset (Fin n)) : Rat :=
  if I <= J then 1 else 0

/-- Boolean-lattice Mobius matrix `M(I, J) = (-1)^(|J \ I|)` if `I <= J`, else `0`. -/
def boolMobius {n : Nat} (I J : Finset (Fin n)) : Rat :=
  if I <= J then (-1 : Rat) ^ (J \ I).card else 0

/-- Helper: alternating sum `sum_{T subseteq D} (-1)^|T| = if D = empty then 1 else 0`. -/
private theorem alt_sum_powerset {n : Nat} (D : Finset (Fin n)) :
    D.powerset.sum (fun T => (-1 : Rat) ^ T.card) = if D = ∅ then 1 else 0 := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hne : insert a s ≠ ∅ := Finset.insert_ne_empty a s
      simp only [hne, ↓reduceIte]
      have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro T hT1 hT2
        rw [Finset.mem_powerset] at hT1
        rw [Finset.mem_image] at hT2
        obtain ⟨U, _, rfl⟩ := hT2
        exact ha (hT1 (Finset.mem_insert_self a U))
      rw [Finset.powerset_insert, Finset.sum_union hdisj]
      have himg : (s.powerset.image (insert a)).sum (fun T => (-1 : Rat) ^ T.card) =
          -s.powerset.sum (fun T => (-1 : Rat) ^ T.card) := by
        rw [Finset.sum_image (fun U hU V hV hEq => by
          have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
          have haV : a ∉ V := fun h => ha (Finset.mem_powerset.mp hV h)
          have := congrArg (fun X => X.erase a) hEq
          simpa [Finset.erase_insert haU, Finset.erase_insert haV] using this)]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun U hU => ?_)
        have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
        rw [Finset.card_insert_of_notMem haU, pow_succ]
        ring
      rw [himg]
      ring

/-- **Exact Boolean-Lattice Zeta-Mobius Right Inversion (`boolZeta_mul_boolMobius`):**
`(Z * M)_{I, J} = sum_K Z(I, K) * M(K, J) = delta_{I, J}`. -/
theorem boolZeta_mul_boolMobius {n : Nat} (I J : Finset (Fin n)) :
    Finset.univ.sum (fun K : Finset (Fin n) => boolZeta I K * boolMobius K J) =
      if I = J then 1 else 0 := by
  by_cases hsub : I <= J
  · have hbij :
        Finset.univ.sum (fun K : Finset (Fin n) => boolZeta I K * boolMobius K J) =
        (J \ I).powerset.sum (fun T => (-1 : Rat) ^ T.card) := by
      have hfilt :
          Finset.univ.sum (fun K : Finset (Fin n) => boolZeta I K * boolMobius K J) =
          (Finset.univ.filter (fun K => I <= K /\ K <= J)).sum
            (fun K => (-1 : Rat) ^ (J \ K).card) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun K _ => ?_)
        unfold boolZeta boolMobius
        split_ifs <;> simp_all
      rw [hfilt]
      refine Finset.sum_bij (fun K _ => J \ K) ?_ ?_ ?_ ?_
      · intro K hK
        rw [Finset.mem_filter] at hK
        rw [Finset.mem_powerset]
        intro x hx
        rw [Finset.mem_sdiff] at hx ⊢
        exact ⟨hx.1, fun hxI => hx.2 (hK.2.1 hxI)⟩
      · intro K1 hK1 K2 hK2 hEq
        rw [Finset.mem_filter] at hK1 hK2
        ext x
        constructor
        · intro hx1
          have hxJ : x ∈ J := hK1.2.2 hx1
          by_contra hx2
          have hmem : x ∈ J \ K2 := Finset.mem_sdiff.mpr ⟨hxJ, hx2⟩
          rw [← hEq] at hmem
          exact (Finset.mem_sdiff.mp hmem).2 hx1
        · intro hx2
          have hxJ : x ∈ J := hK2.2.2 hx2
          by_contra hx1
          have hmem : x ∈ J \ K1 := Finset.mem_sdiff.mpr ⟨hxJ, hx1⟩
          rw [hEq] at hmem
          exact (Finset.mem_sdiff.mp hmem).2 hx2
      · intro T hT
        rw [Finset.mem_powerset] at hT
        refine ⟨J \ T, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, Finset.sdiff_subset⟩
          intro x hxI
          exact Finset.mem_sdiff.mpr ⟨hsub hxI, fun hxT => (Finset.mem_sdiff.mp (hT hxT)).2 hxI⟩
        · ext x
          simp only [Finset.mem_sdiff]
          constructor
          · intro hx
            by_contra hxT
            exact hx.2 ⟨hx.1, hxT⟩
          · intro hxT
            exact ⟨(Finset.mem_sdiff.mp (hT hxT)).1, fun h => h.2 hxT⟩
      · intro _ _; rfl
    rw [hbij, alt_sum_powerset]
    by_cases hIJ : I = J
    · subst hIJ; simp
    · have hne : J \ I ≠ ∅ := by
        intro hemp
        exact hIJ (le_antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hemp))
      simp [hIJ, hne]
  · have hne : I ≠ J := fun h => hsub (h ▸ le_rfl)
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero (fun K _ => ?_)
    unfold boolZeta boolMobius
    by_cases h1 : I <= K
    · by_cases h2 : K <= J
      · exact absurd (le_trans h1 h2) hsub
      · simp [h1, h2]
    · simp [h1]

/-- **Exact Boolean-Lattice Mobius-Zeta Left Inversion (`boolMobius_mul_boolZeta`):**
`(M * Z)_{I, J} = sum_K M(I, K) * Z(K, J) = delta_{I, J}`. -/
theorem boolMobius_mul_boolZeta {n : Nat} (I J : Finset (Fin n)) :
    Finset.univ.sum (fun K : Finset (Fin n) => boolMobius I K * boolZeta K J) =
      if I = J then 1 else 0 := by
  by_cases hsub : I <= J
  · have hbij :
        Finset.univ.sum (fun K : Finset (Fin n) => boolMobius I K * boolZeta K J) =
        (J \ I).powerset.sum (fun T => (-1 : Rat) ^ T.card) := by
      have hfilt :
          Finset.univ.sum (fun K : Finset (Fin n) => boolMobius I K * boolZeta K J) =
          (Finset.univ.filter (fun K => I <= K /\ K <= J)).sum
            (fun K => (-1 : Rat) ^ (K \ I).card) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun K _ => ?_)
        unfold boolZeta boolMobius
        split_ifs <;> simp_all
      rw [hfilt]
      refine Finset.sum_bij (fun K _ => K \ I) ?_ ?_ ?_ ?_
      · intro K hK
        rw [Finset.mem_filter] at hK
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff hK.2.2 le_rfl
      · intro K1 hK1 K2 hK2 hEq
        rw [Finset.mem_filter] at hK1 hK2
        ext x
        by_cases hxI : x ∈ I
        · exact ⟨fun _ => hK2.2.1 hxI, fun _ => hK1.2.1 hxI⟩
        · constructor
          · intro hx1
            have hmem : x ∈ K1 \ I := Finset.mem_sdiff.mpr ⟨hx1, hxI⟩
            rw [hEq] at hmem
            exact (Finset.mem_sdiff.mp hmem).1
          · intro hx2
            have hmem : x ∈ K2 \ I := Finset.mem_sdiff.mpr ⟨hx2, hxI⟩
            rw [← hEq] at hmem
            exact (Finset.mem_sdiff.mp hmem).1
      · intro T hT
        rw [Finset.mem_powerset] at hT
        refine ⟨I ∪ T, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, Finset.subset_union_left,
            Finset.union_subset hsub (le_trans hT Finset.sdiff_subset)⟩
        · ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · intro h; rcases h.1 with hxI | hxT
            · exact absurd hxI h.2
            · exact hxT
          · intro hxT
            exact ⟨Or.inr hxT, (Finset.mem_sdiff.mp (hT hxT)).2⟩
      · intro _ _; rfl
    rw [hbij, alt_sum_powerset]
    by_cases hIJ : I = J
    · subst hIJ; simp
    · have hne : J \ I ≠ ∅ := by
        intro hemp
        exact hIJ (le_antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hemp))
      simp [hIJ, hne]
  · have hne : I ≠ J := fun h => hsub (h ▸ le_rfl)
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero (fun K _ => ?_)
    unfold boolZeta boolMobius
    by_cases h1 : I <= K
    · by_cases h2 : K <= J
      · exact absurd (le_trans h1 h2) hsub
      · simp [h1, h2]
    · simp [h1]

/-- Full `2^n x 2^n` Lasserre moment matrix `M_n(y)_{I, J} = y (I union J)`. -/
def fullMomentMat {n : Nat} (y : Finset (Fin n) -> Rat) (I J : Finset (Fin n)) : Rat :=
  y (I ∪ J)

/-- Mobius-inverted atomic weight `w(T) = (M * y)_T = sum_S M(T, S) * y(S)` on `Finset (Fin n)`. -/
def mobiusWeight {n : Nat} (y : Finset (Fin n) -> Rat) (T : Finset (Fin n)) : Rat :=
  Finset.univ.sum (fun S : Finset (Fin n) => boolMobius T S * y S)

/-- **Laurent (`2003`) Exact Moment-Matrix Zeta-Mobius Congruence (`laurent_moment_matrix_congruence`):**
for every moment vector `y : Finset (Fin n) -> Rat` and every `I, J <= Fin n`,
`M_n(y)_{I, J} = (Z * diag(M * y) * Z^T)_{I, J} = sum_T Z(I, T) * w(T) * Z(J, T)`. -/
theorem laurent_moment_matrix_congruence {n : Nat} (y : Finset (Fin n) -> Rat)
    (I J : Finset (Fin n)) :
    fullMomentMat y I J =
      Finset.univ.sum (fun T : Finset (Fin n) =>
        boolZeta I T * mobiusWeight y T * boolZeta J T) := by
  have hprod : forall T : Finset (Fin n),
      boolZeta I T * mobiusWeight y T * boolZeta J T =
        boolZeta (I ∪ J) T * mobiusWeight y T := by
    intro T
    unfold boolZeta
    by_cases hIJ : I ∪ J <= T
    · have hI : I <= T := le_trans Finset.subset_union_left hIJ
      have hJ : J <= T := le_trans Finset.subset_union_right hIJ
      simp [hIJ, hI, hJ]
    · have hnot : Not (I <= T /\ J <= T) := fun ⟨hI, hJ⟩ =>
        hIJ (Finset.union_subset hI hJ)
      by_cases hI : I <= T
      · have hJ : Not (J <= T) := fun hJ => hnot ⟨hI, hJ⟩
        simp [hIJ, hI, hJ]
      · simp [hIJ, hI]
  rw [Finset.sum_congr rfl (fun T _ => hprod T)]
  unfold mobiusWeight
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : forall S : Finset (Fin n),
      Finset.univ.sum (fun T : Finset (Fin n) => boolZeta (I ∪ J) T * (boolMobius T S * y S)) =
        if I ∪ J = S then y S else 0 := by
    intro S
    have hpull : Finset.univ.sum (fun T => boolZeta (I ∪ J) T * (boolMobius T S * y S)) =
        (Finset.univ.sum (fun T => boolZeta (I ∪ J) T * boolMobius T S)) * y S := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun T _ => by ring)
    rw [hpull, boolZeta_mul_boolMobius]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun S _ => hinner S)]
  simp [fullMomentMat]

/-- **Laurent (`2003`) Rank-1 PSD Equivalence (`laurent_full_moment_psd_iff_nonneg_weights`):**
the full `2^n x 2^n` Lasserre moment matrix `M_n(y)` is positive semidefinite over `Rat` if and
only if every Mobius-inverted atomic weight `mobiusWeight y T` is nonnegative (yielding the exact
rank-1 PSD decomposition `M_n(y) = sum_T w(T) * (Z_{*, T})(Z_{*, T})^T`). -/
theorem laurent_full_moment_psd_iff_nonneg_weights {n : Nat} (y : Finset (Fin n) -> Rat) :
    (forall v : Finset (Fin n) -> Rat,
      0 <= Finset.univ.sum (fun I => Finset.univ.sum (fun J =>
        v I * fullMomentMat y I J * v J))) <->
    (forall T : Finset (Fin n), 0 <= mobiusWeight y T) := by
  have hquad_diag : forall v : Finset (Fin n) -> Rat,
      Finset.univ.sum (fun I => Finset.univ.sum (fun J => v I * fullMomentMat y I J * v J)) =
      Finset.univ.sum (fun T =>
        mobiusWeight y T * (Finset.univ.sum (fun I => v I * boolZeta I T)) ^ 2) := by
    intro v
    have hstep1 :
        Finset.univ.sum (fun I => Finset.univ.sum (fun J => v I * fullMomentMat y I J * v J)) =
        Finset.univ.sum (fun I => Finset.univ.sum (fun J => Finset.univ.sum (fun T =>
          mobiusWeight y T * (v I * boolZeta I T) * (v J * boolZeta J T)))) := by
      refine Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl (fun J _ => ?_))
      rw [laurent_moment_matrix_congruence y I J, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun T _ => by ring)
    rw [hstep1]
    trans Finset.univ.sum (fun T => Finset.univ.sum (fun I => Finset.univ.sum (fun J =>
        mobiusWeight y T * (v I * boolZeta I T) * (v J * boolZeta J T))))
    · trans Finset.univ.sum (fun I => Finset.univ.sum (fun T => Finset.univ.sum (fun J =>
          mobiusWeight y T * (v I * boolZeta I T) * (v J * boolZeta J T))))
      · refine Finset.sum_congr rfl (fun I _ => Finset.sum_comm)
      · exact Finset.sum_comm
    · refine Finset.sum_congr rfl (fun T _ => ?_)
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun I _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun J _ => by ring)
  constructor
  · intro hpsd T
    let v : Finset (Fin n) -> Rat := fun I => boolMobius T I
    have hnn := hpsd v
    rw [hquad_diag v] at hnn
    have hdelta : forall S : Finset (Fin n),
        Finset.univ.sum (fun I => v I * boolZeta I S) = if T = S then 1 else 0 := fun S =>
      boolMobius_mul_boolZeta T S
    have hcollapse :
        Finset.univ.sum (fun S => mobiusWeight y S * (Finset.univ.sum (fun I => v I * boolZeta I S)) ^ 2) =
        mobiusWeight y T := by
      have hterm : forall S : Finset (Fin n),
          mobiusWeight y S * (Finset.univ.sum (fun I => v I * boolZeta I S)) ^ 2 =
            if T = S then mobiusWeight y S else 0 := by
        intro S
        rw [hdelta S]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl (fun S _ => hterm S)]
      simp
    linarith
  · intro hw v
    rw [hquad_diag v]
    exact Finset.sum_nonneg (fun T _ => mul_nonneg (hw T) (sq_nonneg _))

/-! ## Section 4: Strict Separation `Lasserre_1 < SA_1` on `K_4` & Executable `decide` Witnesses -/

/-- Degree-2 moment vector on `4` Boolean variables (`K_4` clique/independent-set polytope). -/
structure K4Moment where
  -- Constant moment `y_empty`.
  y0 : Rat
  -- Degree-1 moments `y_i` (`i : Fin 4`).
  y1 : Fin 4 -> Rat
  -- Degree-2 moments `y_{ij}` (`i, j : Fin 4`).
  y2 : Fin 4 -> Fin 4 -> Rat
  -- Symmetry `y_{ij} = y_{ji}`.
  symm : forall i j, y2 i j = y2 j i
  -- Boolean idempotence `y_{ii} = y_i`.
  idem : forall i, y2 i i = y1 i

/-- Exact level-1 Sherali-Adams (`SA_1`) feasibility predicate on the `K_4` clique polytope
`{x in [0,1]^4 | x_i + x_j <= 1 for all i != j}`: normalization `y0 = 1`, all quadratic box
products nonnegative, and every edge constraint `1 - x_i - x_j` lifted by `x_k` and `1 - x_k`
nonnegative. -/
def IsSA1FeasibleK4 (y : K4Moment) : Prop :=
  y.y0 = 1 /\
  (forall i j : Fin 4,
    0 <= y.y2 i j /\
    0 <= y.y1 i - y.y2 i j /\
    0 <= y.y0 - y.y1 i - y.y1 j + y.y2 i j) /\
  (forall i j k : Fin 4, i ≠ j ->
    0 <= y.y1 k - y.y2 i k - y.y2 j k /\
    0 <= y.y0 - y.y1 i - y.y1 j - y.y1 k + y.y2 i k + y.y2 j k)

/-- `5 x 5` level-1 Lasserre moment matrix `M_1(y)` on `Fin 5` (`0` = constant, `1..4` = `x_0..x_3`). -/
def lasserre1MatK4 (y : K4Moment) : QMat 5 :=
  fun a b =>
    match ha : a.val, hb : b.val with
    | 0, 0 => y.y0
    | 0, j + 1 => y.y1 ⟨j, by have := b.isLt; omega⟩
    | i + 1, 0 => y.y1 ⟨i, by have := a.isLt; omega⟩
    | i + 1, j + 1 => y.y2 ⟨i, by have := a.isLt; omega⟩ ⟨j, by have := b.isLt; omega⟩

/-- Level-1 Lasserre (`Lasserre_1`) feasibility on `K_4`: `SA_1`-feasible and `M_1(y)` is PSD. -/
def IsLasserre1FeasibleK4 (y : K4Moment) : Prop :=
  IsSA1FeasibleK4 y /\ (forall v : Fin 5 -> Rat, 0 <= qQuadForm (lasserre1MatK4 y) v)

/-- **Laurent (`2003`) `Lasserre_1` Exact Clique Tightness on `K_4` (`laurent_k4_lasserre1_le_one`):**
every `Lasserre_1`-feasible moment vector `y` on `K_4` satisfies `y_0 + y_1 + y_2 + y_3 <= 1`
(capturing the exact integer independent-set optimum `alpha(K_4) = 1` in round `1`). -/
theorem laurent_k4_lasserre1_le_one {y : K4Moment} (hL : IsLasserre1FeasibleK4 y) :
    Finset.univ.sum y.y1 <= 1 := by
  rcases hL with ⟨⟨hy0, hbox, hedge⟩, hpsd⟩
  have hoff_zero : forall i j : Fin 4, i ≠ j -> y.y2 i j = 0 := by
    intro i j hij
    have hge := (hbox i j).1
    have hle := (hedge i j i hij).1
    rw [y.idem i, y.symm j i] at hle
    linarith
  let v : Fin 5 -> Rat := fun a => if a.val = 0 then 1 else -1
  have hq := hpsd v
  have hexpand : qQuadForm (lasserre1MatK4 y) v = 1 - Finset.univ.sum y.y1 := by
    unfold qQuadForm lasserre1MatK4
    simp only [Fin.sum_univ_five, Fin.sum_univ_four, v, Fin.val_zero, Fin.val_one, Fin.val_two,
      ↓reduceIte]
    have h01 : y.y2 0 1 = 0 := hoff_zero 0 1 (by decide)
    have h02 : y.y2 0 2 = 0 := hoff_zero 0 2 (by decide)
    have h03 : y.y2 0 3 = 0 := hoff_zero 0 3 (by decide)
    have h10 : y.y2 1 0 = 0 := hoff_zero 1 0 (by decide)
    have h12 : y.y2 1 2 = 0 := hoff_zero 1 2 (by decide)
    have h13 : y.y2 1 3 = 0 := hoff_zero 1 3 (by decide)
    have h20 : y.y2 2 0 = 0 := hoff_zero 2 0 (by decide)
    have h21 : y.y2 2 1 = 0 := hoff_zero 2 1 (by decide)
    have h23 : y.y2 2 3 = 0 := hoff_zero 2 3 (by decide)
    have h30 : y.y2 3 0 = 0 := hoff_zero 3 0 (by decide)
    have h31 : y.y2 3 1 = 0 := hoff_zero 3 1 (by decide)
    have h32 : y.y2 3 2 = 0 := hoff_zero 3 2 (by decide)
    have hi0 := y.idem 0
    have hi1 := y.idem 1
    have hi2 := y.idem 2
    have hi3 := y.idem 3
    change
      1 * y.y0 * 1 + 1 * y.y1 0 * (-1) + 1 * y.y1 1 * (-1) + 1 * y.y1 2 * (-1) + 1 * y.y1 3 * (-1) +
      ((-1) * y.y1 0 * 1 + (-1) * y.y2 0 0 * (-1) + (-1) * y.y2 0 1 * (-1) + (-1) * y.y2 0 2 * (-1) +
        (-1) * y.y2 0 3 * (-1)) +
      ((-1) * y.y1 1 * 1 + (-1) * y.y2 1 0 * (-1) + (-1) * y.y2 1 1 * (-1) + (-1) * y.y2 1 2 * (-1) +
        (-1) * y.y2 1 3 * (-1)) +
      ((-1) * y.y1 2 * 1 + (-1) * y.y2 2 0 * (-1) + (-1) * y.y2 2 1 * (-1) + (-1) * y.y2 2 2 * (-1) +
        (-1) * y.y2 2 3 * (-1)) +
      ((-1) * y.y1 3 * 1 + (-1) * y.y2 3 0 * (-1) + (-1) * y.y2 3 1 * (-1) + (-1) * y.y2 3 2 * (-1) +
        (-1) * y.y2 3 3 * (-1)) =
      1 - (y.y1 0 + y.y1 1 + y.y1 2 + y.y1 3)
    rw [hy0, hi0, hi1, hi2, hi3, h01, h02, h03, h10, h12, h13, h20, h21, h23, h30, h31, h32]
    ring
  linarith

/-- Explicit `SA_1` fractional witness on `K_4`: `y_empty = 1`, `y_i = 1/3`, `y_{ij} = 0` (`i != j`). -/
def k4SA1Witness : K4Moment where
  y0 := 1
  y1 := fun _ => 1 / 3
  y2 := fun i j => if i = j then 1 / 3 else 0
  symm := fun i j => by
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := fun e => h e.symm
      simp [h, h']
  idem := fun i => by simp

/-- Negative-eigenvalue test vector `v = (1, -1, -1, -1, -1)` separating `k4SA1Witness` from
`Lasserre_1`. -/
def k4LasserreTestVec : Fin 5 -> Rat :=
  fun a => if a.val = 0 then 1 else -1

/-- **Strict Separation `Lasserre_1 < SA_1` on `K_4` (`laurent_k4_sa1_witness_four_thirds`):**
`k4SA1Witness` satisfies every `SA_1` constraint on `K_4`, attains `sum_i y_i = 4 / 3 > 1`, and
violates `Lasserre_1` PSD-ness with explicit quadratic-form witness
`v^T M_1(k4SA1Witness) v = -1 / 3 < 0`. -/
theorem laurent_k4_sa1_witness_four_thirds :
    IsSA1FeasibleK4 k4SA1Witness /\
    Finset.univ.sum k4SA1Witness.y1 = 4 / 3 /\
    qQuadForm (lasserre1MatK4 k4SA1Witness) k4LasserreTestVec = -(1 / 3 : Rat) /\
    Not (IsLasserre1FeasibleK4 k4SA1Witness) := by
  have hsa : IsSA1FeasibleK4 k4SA1Witness := by
    refine ⟨rfl, fun i j => ?_, fun i j k hij => ?_⟩
    · dsimp only [k4SA1Witness]
      split_ifs <;> norm_num
    · dsimp only [k4SA1Witness]
      by_cases hik : i = k
      · subst hik
        have hjk : j ≠ i := fun h => hij h.symm
        simp [hjk]
        norm_num
      · by_cases hjk : j = k
        · subst hjk
          simp [hik]
          norm_num
        · simp [hik, hjk]
          norm_num
  have hsum : Finset.univ.sum k4SA1Witness.y1 = 4 / 3 := by
    simp [k4SA1Witness, Fin.sum_univ_four]
    norm_num
  have hneg : qQuadForm (lasserre1MatK4 k4SA1Witness) k4LasserreTestVec = -(1 / 3 : Rat) := by
    unfold qQuadForm lasserre1MatK4 k4SA1Witness k4LasserreTestVec
    simp only [Fin.sum_univ_five]
    norm_num
  have hnotL : Not (IsLasserre1FeasibleK4 k4SA1Witness) := by
    intro hL
    have hle := laurent_k4_lasserre1_le_one hL
    linarith
  exact ⟨hsa, hsum, hneg, hnotL⟩

/-- Scaled (`* 3`) integer matrix `3 * M_1(k4SA1Witness)` on `Fin 5` for executable `decide`
verification of the `K_4` `Lasserre_1` vs. `SA_1` separation. -/
def k4LasserreMat3Int (a b : Fin 5) : Int :=
  match a.val, b.val with
  | 0, 0 => 3
  | 0, _ + 1 => 1
  | _ + 1, 0 => 1
  | i + 1, j + 1 => if i = j then 1 else 0

/-- Integer Boolean-lattice Zeta matrix on bitmasks `Fin (2^n)` for executable `decide` checks. -/
def boolZetaMaskInt (I J : Nat) : Int :=
  if (I &&& J) = I then 1 else 0

/-- Popcount of a `2`-bit mask `0..3` for executable `decide` Mobius checks on `n = 2`. -/
def popcount2 (m : Nat) : Nat :=
  (m % 2) + ((m / 2) % 2)

/-- Integer Boolean-lattice Mobius matrix on `2`-bit masks `Fin 4`. -/
def boolMobiusMask2Int (I J : Nat) : Int :=
  if (I &&& J) = I then (if popcount2 (J - I) % 2 = 0 then 1 else -1) else 0

/-- Executable `decide`-verified concrete witness checking:
1. All `K_4` `SA_1` edge-lift constraints hold on the cleared-denominator (`* 3`) point
   `y0 = 3, y_i = 1, y_{ij} = delta_{ij}`;
2. The `5 x 5` moment quadratic form evaluates at `v = (1, -1, -1, -1, -1)` to `-1 < 0`
   (i.e. `v^T M_1(k4SA1Witness) v = -1 / 3 < 0`), ruling out `Lasserre_1`;
3. Exact Boolean-lattice Zeta-Mobius inversion `(Z * M)_{I, J} = delta_{I, J}` for all `16` pairs
   of subsets `I, J` of `{0, 1}`. -/
theorem witness_laurent_k4_sa1_vs_lasserre1_and_mobius :
    (forall i j k : Fin 4, i ≠ j ->
      let y1 : Fin 4 -> Int := fun _ => 1
      let y2 : Fin 4 -> Fin 4 -> Int := fun a b => if a = b then 1 else 0
      0 <= y1 k - y2 i k - y2 j k /\
      0 <= 3 - y1 i - y1 j - y1 k + y2 i k + y2 j k) /\
    (let v : Fin 5 -> Int := fun a => if a.val = 0 then 1 else -1
     Finset.univ.sum (fun a : Fin 5 => Finset.univ.sum (fun b : Fin 5 =>
       v a * k4LasserreMat3Int a b * v b)) = -1) /\
    (forall I J : Fin 4,
      Finset.univ.sum (fun K : Fin 4 =>
        boolZetaMaskInt I.val K.val * boolMobiusMask2Int K.val J.val) =
        if I = J then 1 else 0) := by
  decide

end PNP.RW17SlacknessAndLaurentZetaCore
