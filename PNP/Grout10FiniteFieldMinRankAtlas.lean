/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DingK06FiniteFieldRankCore
import PNP.Grout10CongruenceAndReducedCore
import PNP.Grout10ExplicitAndPolarityCore
import PNP.Grout10AbsolutePointsTheorem

/-!
# Concrete Witnesses, `g_3(F_q)` Separation, and Complete Atlas (Grout 2010)

Pure Core Lean 4 formalization of the concrete finite-field witnesses (Section 1 full house,
Theorem 2.2, Corollaries 3.14-3.16), the `PG(2, q)` nonlooped-clique and complete multipartite
separation theorems (Theorems 4.13-4.16, Corollary 4.14), and the unified `Grout10Atlas` for
Jason Grout, *"The minimum rank problem over finite fields"* (*Electronic Journal of Linear
Algebra*, Vol. 20, pp. 691-716, Nov 2010, `doi:10.13001/1081-3810.1402`).

## Main Components

1. **Concrete Finite-Field Witnesses (`Section 1`, Section 1, Theorem 2.2, Corollaries 3.14-3.16):**
   - `fullHouseGraph` (`(P_3 union 2K_1)^c`): `fullHouse_minRank_ge_three_gf2` (via the nonvanishing
     `3 x 3` minor over `F_2` across all `32` diagonals), `fullHouse_minRank_le_three_gf2`,
     `fullHouse_minRank_le_two_of_exists_sum_ne_zero`, and `fullHouse_minRank_le_two_of_card_ge_three`.
   - `fig21AGraph`, `fig21BGraph`, and `theorem2_2_gf2` (`G_2(F_2)` blowup characterization).
   - `f2r3Mat`, `f2r3Graph`, and `corollary3_14_f2r3` (`7`v: `4` looped, `3` nonlooped, entry-for-entry
     verified against Figure 3.1(a) / p. 706).
   - `f3r3Graph` and `corollary3_15_f3r3` (`13`v: `9` looped, `4` nonlooped).
   - `f2r4AGraph`, `f2r4BGraph`, `f2r4A_not_iso_f2r4B`, and `corollary3_16_f2r4` (`15`v: `8/7` vs
     `0/15`, non-isomorphic).
2. **`g_3(F_q)` Nonlooped Clique and Complete Multipartite Separation (`Section 2`,
   Theorems 4.13-4.16, Corollary 4.14):**
   - `theorem4_13_g3_nonlooped_clique` (via `HasDim (perpSubspace K B (span{u, v})) 1` vs `2`) and
     `corollary4_14_g3_nonlooped_neighbors` (`q` nonlooped and `q^2 - q` looped neighbors).
   - `completeMultipartite`, `theorem4_15_multipartite_upper`, repaired
     `theorem4_16_repaired_blowup_I2` (explicit `K_1`-free guard and `I_1 -> I_2` fix),
     `theorem4_16_multipartite_iff`, and negative control `theorem4_16_needs_part_size_lower_bound`
     (`K_4` over `F_2`).
3. **Unified Atlas (`Section 3`):**
   - `Grout10Atlas` bundling all main theorems across the four Grout (2010) modules, canonical
     `grout10Atlas` instance, and computable sanity checks.
-/

set_option autoImplicit false

namespace PNP.Grout10

open PNP.DingK06
open PNP.Hughes06

/-! ## Section 1: Concrete Finite-Field Witnesses (Full House, Theorem 2.2, Corollaries 3.14-3.16) -/

/-- Any invertible `k x k` matrix has full column rank `matRank K A = k`. -/
theorem matRank_eq_of_isInvertible {F : Type} (K : FieldOps F) {k : Nat}
    {A : Mat F k k} (hinv : IsInvertible K A) : matRank K A = k := by
  let (Exists.intro Ainv (And.intro _ hAinvA)) := hinv
  have hle : matRank K A <= k := matRank_le_cols K A
  have hli_sub : forall (Js : List (Fin k)), Js.Nodup -> LinIndep K (Js.map (colVec A)) := by
    intro Js
    induction Js with
    | nil => intro _; exact LinIndep.nil
    | cons j js ih =>
        intro hnd; rw [List.nodup_cons] at hnd
        rw [List.map_cons]
        refine LinIndep.cons _ _ ?_ (ih hnd.2)
        intro hin
        let (Exists.intro c hc) := inSpan_exists_coeffs K _ _ hin
        have hcol : colVec A j = fun r => sumFin K (js.map (colVec A)).length
            (fun t => K.mul (c t) ((js.map (colVec A)).get t r)) := funext hc
        have hmul_lhs : matVecMul K Ainv (colVec A j) j = K.one := by
          have h1 : matVecMul K Ainv (colVec A j) j = matMul K Ainv A j j := rfl
          rw [h1, hAinvA]; dsimp only [matId]; simp only [ite_true]
        have hmul_rhs : matVecMul K Ainv (colVec A j) j = K.zero := by
          rw [hcol]
          dsimp only [matVecMul]
          have hsw : sumFin K k (fun r => K.mul (Ainv j r)
              (sumFin K (js.map (colVec A)).length (fun t => K.mul (c t) ((js.map (colVec A)).get t r)))) =
              sumFin K (js.map (colVec A)).length (fun t =>
                K.mul (c t) (matVecMul K Ainv ((js.map (colVec A)).get t) j)) := by
            have ha : forall r : Fin k,
                K.mul (Ainv j r) (sumFin K (js.map (colVec A)).length
                  (fun t => K.mul (c t) ((js.map (colVec A)).get t r))) =
                sumFin K (js.map (colVec A)).length
                  (fun t => K.mul (c t) (K.mul (Ainv j r) ((js.map (colVec A)).get t r))) := by
              intro r
              rw [sumFin_mul_left]
              apply sumFin_congr K; intro t
              rw [<- K.mul_assoc (Ainv j r) (c t), K.mul_comm (Ainv j r) (c t), K.mul_assoc]
            rw [sumFin_congr K ha, sumFin_swap]
            apply sumFin_congr K; intro t
            dsimp only [matVecMul]; rw [sumFin_mul_left]
          rw [hsw]
          apply sumFin_eq_zero K; intro t
          have hget : (js.map (colVec A)).get t =
              colVec A (js.get (Fin.mk t.val (by simpa using t.isLt))) := by
            simp only [List.get_eq_getElem, List.getElem_map]
          rw [hget]
          have h1 : matVecMul K Ainv (colVec A (js.get (Fin.mk t.val (by simpa using t.isLt)))) j =
              matMul K Ainv A j (js.get (Fin.mk t.val (by simpa using t.isLt))) := rfl
          rw [h1, hAinvA]; dsimp only [matId]
          have hne : Ne j (js.get (Fin.mk t.val (by simpa using t.isLt))) :=
            fun heq => hnd.1 (by rw [heq]; exact List.get_mem js _)
          simp only [hne, ite_false, K.mul_zero]
        rw [hmul_rhs] at hmul_lhs
        exact K.zero_ne_one hmul_lhs
  have hge := linIndep_cols_length_le_matRank K A (List.finRange k)
    (hli_sub (List.finRange k) (List.nodup_finRange k))
  rw [List.length_finRange] at hge
  omega

/-- Figure 1.1: The 5-vertex full house graph `(P_3 union 2K_1)^c`, with vertices `0..4`
representing `1..5` (all pairs adjacent except `{0, 3}` and `{0, 4}`). -/
def fullHouseGraph : FinGraph 5 where
  adj u v :=
    if u = v then false
    else !((u.val = 0 && (v.val = 3 || v.val = 4)) || (v.val = 0 && (u.val = 3 || u.val = 4)))
  symm u v := by decide +revert
  loopless u := by decide +revert

/-- Section 1 (p. 693): Over `F_2`, every matrix representing `fullHouseGraph` has rank at least 3,
certified by the invertible `3 x 3` submatrix `A[{0, 1, 4}, {0, 2, 3}]` across all diagonal choices. -/
theorem fullHouse_minRank_ge_three_gf2 :
    Not (MinRankLe gf2.toFieldOps fullHouseGraph 2) := by
  intro (Exists.intro M (And.intro hrk hrep))
  let rm : Fin 3 -> Fin 5 := fun i =>
    match i.val with
    | 0 => Fin.mk 0 (by omega)
    | 1 => Fin.mk 1 (by omega)
    | _ => Fin.mk 4 (by omega)
  let cm : Fin 3 -> Fin 5 := fun j =>
    match j.val with
    | 0 => Fin.mk 0 (by omega)
    | 1 => Fin.mk 2 (by omega)
    | _ => Fin.mk 3 (by omega)
  let S : Mat (Fin 2) 3 3 := submatrix M rm cm
  have hentry_one : forall i j : Fin 5, fullHouseGraph.adj i j = true -> M i j = 1 := by
    intro i j hadj
    have hne : Ne i j := fun heq => by rw [heq, fullHouseGraph.loopless] at hadj; cases hadj
    have hnz : Ne (M i j) (0 : Fin 2) := (represents_adj_true_iff hrep hne).mpr hadj
    cases hv : (M i j).val with
    | zero => exact False.elim (hnz (Fin.ext hv))
    | succ k =>
        cases k with
        | zero => exact Fin.ext hv
        | succ _ => have := (M i j).isLt; omega
  have hentry_zero : forall i j : Fin 5, Ne i j -> fullHouseGraph.adj i j = false -> M i j = 0 :=
    fun i j hne hadj => (hrep.2 i j hne).mpr hadj
  let S_of (d : Fin 2) : Mat (Fin 2) 3 3 := fun i j =>
    match i.val, j.val with
    | 0, 0 => d
    | 0, 1 => 1
    | 0, 2 => 0
    | 1, 0 => 1
    | 1, 1 => 1
    | 1, 2 => 1
    | 2, 0 => 0
    | 2, 1 => 1
    | _, _ => 1
  have hS_eq : S = S_of (M (Fin.mk 0 (by omega)) (Fin.mk 0 (by omega))) := by
    funext i j
    cases i with
    | mk iv hiv =>
      cases j with
      | mk jv hjv =>
        cases iv with
        | zero =>
          cases jv with
          | zero => rfl
          | succ j1 =>
            cases j1 with
            | zero => exact hentry_one (Fin.mk 0 (by omega)) (Fin.mk 2 (by omega)) rfl
            | succ j2 =>
              cases j2 with
              | zero =>
                exact hentry_zero (Fin.mk 0 (by omega)) (Fin.mk 3 (by omega))
                  (fun h => by have hv := congrArg (fun x : Fin 5 => x.val) h; dsimp only at hv; omega) rfl
              | succ _ => omega
        | succ i1 =>
          cases i1 with
          | zero =>
            cases jv with
            | zero => exact hentry_one (Fin.mk 1 (by omega)) (Fin.mk 0 (by omega)) rfl
            | succ j1 =>
              cases j1 with
              | zero => exact hentry_one (Fin.mk 1 (by omega)) (Fin.mk 2 (by omega)) rfl
              | succ j2 =>
                cases j2 with
                | zero => exact hentry_one (Fin.mk 1 (by omega)) (Fin.mk 3 (by omega)) rfl
                | succ _ => omega
          | succ i2 =>
            cases i2 with
            | zero =>
              cases jv with
              | zero =>
                exact hentry_zero (Fin.mk 4 (by omega)) (Fin.mk 0 (by omega))
                  (fun h => by have hv := congrArg (fun x : Fin 5 => x.val) h; dsimp only at hv; omega) rfl
              | succ j1 =>
                cases j1 with
                | zero => exact hentry_one (Fin.mk 4 (by omega)) (Fin.mk 2 (by omega)) rfl
                | succ j2 =>
                  cases j2 with
                  | zero => exact hentry_one (Fin.mk 4 (by omega)) (Fin.mk 3 (by omega)) rfl
                  | succ _ => omega
            | succ _ => omega
  have hdet_nz : Ne (matDet gf2.toFieldOps S) gf2.zero := by
    rw [hS_eq]
    have hd_cases : M (Fin.mk 0 (by omega)) (Fin.mk 0 (by omega)) = 0 \/
        M (Fin.mk 0 (by omega)) (Fin.mk 0 (by omega)) = 1 := by
      cases hv : (M (Fin.mk 0 (by omega)) (Fin.mk 0 (by omega))).val with
      | zero => exact Or.inl (Fin.ext hv)
      | succ k =>
          cases k with
          | zero => exact Or.inr (Fin.ext hv)
          | succ _ => have := (M (Fin.mk 0 (by omega)) (Fin.mk 0 (by omega))).isLt; omega
    rcases hd_cases with h0 | h1
    . rw [h0]; decide
    . rw [h1]; decide
  have hSinv : IsInvertible gf2.toFieldOps S :=
    (isInvertible_iff_matDet_ne_zero gf2.toFieldOps S).mpr hdet_nz
  have hSrank : matRank gf2.toFieldOps (submatrix M rm cm) = 3 :=
    matRank_eq_of_isInvertible gf2.toFieldOps hSinv
  have hle := matRank_submatrix_le gf2.toFieldOps M rm cm
  omega

/-- Section 1 (p. 693): Over `F_2`, `fullHouseGraph` has minimum rank at most 3 (witnessed by
`U^t I_3 U`, matching the all-ones diagonal matrix on p. 693). -/
theorem fullHouse_minRank_le_three_gf2 :
    MinRankLe gf2.toFieldOps fullHouseGraph 3 := by
  let U : Mat (Fin 2) 3 5 := fun i j =>
    match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 0 | 0, _ => 0
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 1 | 1, _ => 1
    | _, 0 => 0 | _, 1 => 1 | _, 2 => 1 | _, 3 => 0 | _, _ => 0
  let M : Mat (Fin 2) 5 5 :=
    matMul gf2.toFieldOps (matTranspose U) (matMul gf2.toFieldOps (matId gf2.toFieldOps 3) U)
  refine Exists.intro M (And.intro
    (Nat.le_trans (matRank_congr_le gf2.toFieldOps _ U) (matRank_le_cols gf2.toFieldOps _))
    (And.intro (isSymmetric_congr gf2.toFieldOps (isSymmetric_id gf2.toFieldOps 3) U) ?_))
  intro u v huv
  revert u v huv
  decide

/-- Section 1 (p. 693): Over any field `K` containing nonzero `a, b` with `a + b /= 0`,
`fullHouseGraph` has minimum rank at most 2 (via Grout's explicit `5 x 5` rank-2 witness
`U^t diag(a, b) U`). -/
theorem fullHouse_minRank_le_two_of_exists_sum_ne_zero {F : Type} (K : FieldOps F)
    {a b : F} (ha : Ne a K.zero) (hb : Ne b K.zero) (hab : Ne (K.add a b) K.zero) :
    MinRankLe K fullHouseGraph 2 := by
  let U : Mat F 2 5 := fun i j =>
    if i.val = 0 then (if j.val < 3 then K.one else K.zero)
    else (if j.val = 0 then K.zero else K.one)
  let D : Mat F 2 2 := matDiag K (fun i => if i.val = 0 then a else b)
  let M : Mat F 5 5 := matMul K (matTranspose U) (matMul K D U)
  refine Exists.intro M (And.intro
    (Nat.le_trans (matRank_congr_le K D U) (matRank_le_cols K D))
    (And.intro (isSymmetric_congr K (isSymmetric_diag K _) U) ?_))
  have hM_eval : forall u v : Fin 5,
      M u v = K.add (K.mul (U (Fin.mk 0 (by omega)) u) (K.mul a (U (Fin.mk 0 (by omega)) v)))
        (K.mul (U (Fin.mk 1 (by omega)) u) (K.mul b (U (Fin.mk 1 (by omega)) v))) := by
    intro u v
    dsimp only [M, matMul, matTranspose, D, matDiag]
    rw [sumFin_succ K 1, sumFin_succ K 0, sumFin_zero, K.add_zero]
    rw [sumFin_succ K 1, sumFin_succ K 0, sumFin_zero, K.add_zero]
    rw [sumFin_succ K 1, sumFin_succ K 0, sumFin_zero, K.add_zero]
    have hne01 : Ne (Fin.mk 0 (by omega) : Fin 2) (Fin.mk 0 (by omega)).succ := fun h => by
      have hv := congrArg Fin.val h; dsimp only [Fin.succ] at hv; omega
    have hne10 : Ne (Fin.mk 0 (by omega)).succ (Fin.mk 0 (by omega) : Fin 2) := Ne.symm hne01
    have h10 : Ne ((Fin.mk 0 (by omega) : Fin 1).succ.val) 0 := by dsimp only [Fin.succ]; omega
    simp only [ite_true, hne01, hne10, h10, ite_false, K.zero_mul, K.add_zero, K.zero_add]
    rfl
  have hU0_t : forall j : Fin 5, j.val < 3 -> U (Fin.mk 0 (by omega)) j = K.one := by
    intro j hj; dsimp only [U]; simp only [hj, ite_true]
  have hU0_f : forall j : Fin 5, Not (j.val < 3) -> U (Fin.mk 0 (by omega)) j = K.zero := by
    intro j hj; dsimp only [U]; simp only [hj, ite_true, ite_false]
  have hU1_0 : forall j : Fin 5, j.val = 0 -> U (Fin.mk 1 (by omega)) j = K.zero := by
    intro j hj; dsimp only [U]
    have h1 : Ne (1 : Nat) 0 := by omega
    simp only [h1, hj, ite_false, ite_true]
  have hU1_nz : forall j : Fin 5, Ne j.val 0 -> U (Fin.mk 1 (by omega)) j = K.one := by
    intro j hj; dsimp only [U]
    have h1 : Ne (1 : Nat) 0 := by omega
    simp only [h1, hj, ite_false]
  have hadj_iff : forall u v : Fin 5, Ne u v ->
      (fullHouseGraph.adj u v = false <->
        (u.val = 0 /\ 3 <= v.val) \/ (v.val = 0 /\ 3 <= u.val)) := by
    intro u v huv; revert u v huv; decide
  have hnz_iff : forall (x : F) (u v : Fin 5), Ne x K.zero -> Ne u v ->
      Not ((u.val = 0 /\ 3 <= v.val) \/ (v.val = 0 /\ 3 <= u.val)) ->
      (x = K.zero <-> fullHouseGraph.adj u v = false) := by
    intro x u v hx huv hnot
    rw [hadj_iff u v huv]
    exact Iff.intro (fun hz => False.elim (hx hz)) (fun h => False.elim (hnot h))
  intro u v huv
  rw [hM_eval u v]
  by_cases hu0 : u.val = 0
  . rw [hU0_t u (by omega), hU1_0 u hu0, K.zero_mul, K.add_zero, K.one_mul]
    by_cases hv3 : v.val < 3
    . rw [hU0_t v hv3, K.mul_one]
      exact hnz_iff a u v ha huv (by omega)
    . rw [hU0_f v hv3, K.mul_zero, hadj_iff u v huv]
      exact Iff.intro (fun _ => Or.inl (And.intro hu0 (by omega))) (fun _ => rfl)
  . by_cases hv0 : v.val = 0
    . rw [hU0_t v (by omega), hU1_0 v hv0, K.mul_zero, K.mul_zero, K.add_zero, K.mul_one]
      by_cases hu3 : u.val < 3
      . rw [hU0_t u hu3, K.one_mul]
        exact hnz_iff a u v ha huv (by omega)
      . rw [hU0_f u hu3, K.zero_mul, hadj_iff u v huv]
        exact Iff.intro (fun _ => Or.inr (And.intro hv0 (by omega))) (fun _ => rfl)
    . rw [hU1_nz u hu0, hU1_nz v hv0, K.mul_one, K.one_mul]
      by_cases hu3 : u.val < 3
      . by_cases hv3 : v.val < 3
        . rw [hU0_t u hu3, hU0_t v hv3, K.mul_one, K.one_mul]
          exact hnz_iff (K.add a b) u v hab huv (by omega)
        . rw [hU0_f v hv3, K.mul_zero, K.mul_zero, K.zero_add]
          exact hnz_iff b u v hb huv (by omega)
      . rw [hU0_f u hu3, K.zero_mul, K.zero_add]
        exact hnz_iff b u v hb huv (by omega)

/-- Section 1 (p. 693): Over every finite field `F_q` of order `q >= 3` (even or odd
characteristic), `fullHouseGraph` has minimum rank at most 2. -/
theorem fullHouse_minRank_le_two_of_card_ge_three {F : Type} (K : FinField F)
    (hq3 : 3 <= K.elems.length) : MinRankLe K.toFieldOps fullHouseGraph 2 := by
  letI := K.decEq
  have hex : exists x : F, Ne x K.zero /\ Ne x K.one := by
    by_cases h : exists x : F, Ne x K.zero /\ Ne x K.one
    . exact h
    . exfalso
      have hsub : forall x : F, Membership.mem K.elems x ->
          Membership.mem ([K.zero, K.one] : List F) x := by
        intro x _
        by_cases h0 : x = K.zero
        . rw [h0]; exact List.mem_cons_self
        . by_cases h1 : x = K.one
          . rw [h1]; exact List.mem_cons_of_mem _ List.mem_cons_self
          . exact False.elim (h (Exists.intro x (And.intro h0 h1)))
      have hle := length_le_of_nodup_subset K.elems_nodup hsub
      dsimp only [List.length_cons, List.length_nil] at hle
      omega
  let (Exists.intro x (And.intro hx0 hx1)) := hex
  have hnegx : Ne (K.neg x) K.zero := by
    intro hz
    have h1 := congrArg K.neg hz
    rw [K.neg_neg, K.neg_zero] at h1
    exact hx0 h1
  have hsum : Ne (K.add K.one (K.neg x)) K.zero := by
    intro hz
    exact hx1 ((K.sub_eq_zero_iff K.one x).mp hz).symm
  exact fullHouse_minRank_le_two_of_exists_sum_ne_zero K.toFieldOps (Ne.symm K.zero_ne_one) hnegx hsum

/-- Projective representative matrix `U = [(1, 0), (0, 1), (1, 1)]` for `PG(1, 2)` (Observation 2.5). -/
def fig21ProjMat : Mat (Fin 2) 2 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1 | 0, 1 => 0 | 0, _ => 1
  | _, 0 => 0 | _, 1 => 1 | _, _ => 1

/-- `fig21ProjMat` satisfies `IsProjRepMat gf2`. -/
theorem fig21ProjMat_isProjRepMat : IsProjRepMat gf2 fig21ProjMat := by
  have hgf2_c : forall c : Fin 2, Ne c gf2.zero -> c = gf2.one := by
    intro c hc
    cases hv : c.val with
    | zero => exact False.elim (hc (Fin.ext hv))
    | succ k =>
        cases k with
        | zero => exact Fin.ext hv
        | succ _ => have := c.isLt; omega
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro j hz
    cases j with
    | mk jv hjv =>
      cases jv with
      | zero => have h := congrFun hz (Fin.mk 0 (by omega)); exact gf2.zero_ne_one h.symm
      | succ j1 =>
        cases j1 with
        | zero => have h := congrFun hz (Fin.mk 1 (by omega)); exact gf2.zero_ne_one h.symm
        | succ j2 =>
          cases j2 with
          | zero => have h := congrFun hz (Fin.mk 0 (by omega)); exact gf2.zero_ne_one h.symm
          | succ _ => omega
  . intro i j (And.intro _ (And.intro _ (Exists.intro c (And.intro hc hce))))
    have hc1 := hgf2_c c hc
    rw [hc1] at hce
    have heq : colVec fig21ProjMat i = colVec fig21ProjMat j := by
      rw [hce]; funext r; dsimp only [vecScale]; exact gf2.one_mul _
    have h0 : fig21ProjMat 0 i = fig21ProjMat 0 j := congrFun heq 0
    have h1 : fig21ProjMat 1 i = fig21ProjMat 1 j := congrFun heq 1
    have hinj : forall a b : Fin 3,
        fig21ProjMat 0 a = fig21ProjMat 0 b ->
        fig21ProjMat 1 a = fig21ProjMat 1 b ->
        a = b := by decide
    exact hinj i j h0 h1
  . intro v hv
    let v0 := v (Fin.mk 0 (by omega))
    let v1 := v (Fin.mk 1 (by omega))
    have hv_eq : forall j : Fin 3,
        v0 = fig21ProjMat (Fin.mk 0 (by omega)) j ->
        v1 = fig21ProjMat (Fin.mk 1 (by omega)) j ->
        ProjEquiv gf2.toFieldOps v (colVec fig21ProjMat j) := by
      intro j h0 h1
      have hvec : v = colVec fig21ProjMat j := by
        funext r
        cases r with
        | mk rv hrv =>
          cases rv with
          | zero => exact h0
          | succ r1 =>
            cases r1 with
            | zero => exact h1
            | succ _ => omega
      rw [hvec]
      exact projEquiv_refl gf2.toFieldOps (by rw [<- hvec]; exact hv)
    have hlookup : forall a b : Fin 2, Not (a = 0 /\ b = 0) ->
        exists j : Fin 3,
          a = fig21ProjMat (Fin.mk 0 (by omega)) j /\
          b = fig21ProjMat (Fin.mk 1 (by omega)) j := by decide
    have hnz : Not (v0 = 0 /\ v1 = 0) := by
      intro (And.intro h0 h1)
      apply hv; funext r
      cases r with
      | mk rv hrv =>
        cases rv with
        | zero => exact h0
        | succ r1 =>
          cases r1 with
          | zero => exact h1
          | succ _ => omega
    let (Exists.intro j (And.intro h0 h1)) := hlookup v0 v1 hnz
    exact Exists.intro j (hv_eq j h0 h1)

/-- Figure 2.1(a): 4-vertex looped graph for `I_2` over `F_2` (`2` looped + `1` nonlooped + `K_1`). -/
def fig21AGraph : LoopedGraph 4 :=
  LoopedGraph.union
    (matToLoopedGraph gf2.toFieldOps
      (matMul gf2.toFieldOps (matTranspose fig21ProjMat)
        (matMul gf2.toFieldOps (matId gf2.toFieldOps 2) fig21ProjMat))
      (isSymmetric_congr gf2.toFieldOps (isSymmetric_id gf2.toFieldOps 2) fig21ProjMat))
    LoopedGraph.k1

/-- Figure 2.1(b): 4-vertex looped graph for `H` over `F_2` (nonlooped `K_3` union `K_1`). -/
def fig21BGraph : LoopedGraph 4 :=
  LoopedGraph.union
    (matToLoopedGraph gf2.toFieldOps
      (matMul gf2.toFieldOps (matTranspose fig21ProjMat)
        (matMul gf2.toFieldOps (blockH gf2.toFieldOps) fig21ProjMat))
      (isSymmetric_congr gf2.toFieldOps (isSymmetric_blockH gf2.toFieldOps) fig21ProjMat))
    LoopedGraph.k1

/-- Theorem 2.2 (Grout 2010): A simple graph `G` satisfies `mr(F_2, G) <= 2` iff `G` is a blowup
of `fig21AGraph` or `fig21BGraph`, which are non-isomorphic (`2` vs `0` looped vertices). -/
theorem theorem2_2_gf2 :
    (fig21AGraph.loopedCount = 2 /\ fig21AGraph.nonloopedCount = 2) /\
    (fig21BGraph.loopedCount = 0 /\ fig21BGraph.nonloopedCount = 4) /\
    Not (Nonempty (LoopedGraphIso fig21AGraph fig21BGraph)) /\
    (forall {n : Nat} (G : FinGraph n),
      MinRankLe gf2.toFieldOps G 2 <-> IsBlowup G fig21AGraph \/ IsBlowup G fig21BGraph) := by
  have hA : fig21AGraph.loopedCount = 2 /\ fig21AGraph.nonloopedCount = 2 := by decide
  have hB : fig21BGraph.loopedCount = 0 /\ fig21BGraph.nonloopedCount = 4 := by decide
  have hni : Not (Nonempty (LoopedGraphIso fig21AGraph fig21BGraph)) := by
    intro (Nonempty.intro e)
    have hl := loopedGraphIso_loopedCount e
    omega
  refine And.intro hA (And.intro hB (And.intro hni ?_))
  intro n G
  have h313 := (theorem3_13_summary gf2 G).2.2.1 (rfl : IsCharTwo gf2.toFieldOps) 1
  have hH1 : blockHMat gf2.toFieldOps 1 = blockH gf2.toFieldOps := by
    funext i j; revert i j; decide
  let (Nonempty.intro eA) := projRepMat_change_iso gf2 (canonicalProjMat_isProjRepMat gf2 2)
    fig21ProjMat_isProjRepMat (isSymmetric_id gf2.toFieldOps 2)
  let (Nonempty.intro eB0) := projRepMat_change_iso gf2 (canonicalProjMat_isProjRepMat gf2 2)
    fig21ProjMat_isProjRepMat (isSymmetric_blockH gf2.toFieldOps)
  have hisoB : Nonempty (LoopedGraphIso
      (reducedGraph gf2 (blockHMat gf2.toFieldOps 1) (isSymmetric_blockHMat gf2.toFieldOps 1))
      (matToLoopedGraph gf2.toFieldOps
        (matMul gf2.toFieldOps (matTranspose fig21ProjMat)
          (matMul gf2.toFieldOps (blockH gf2.toFieldOps) fig21ProjMat))
        (isSymmetric_congr gf2.toFieldOps (isSymmetric_blockH gf2.toFieldOps) fig21ProjMat))) := by
    dsimp only [reducedGraph]
    simpa only [hH1] using Nonempty.intro eB0
  let (Nonempty.intro eB) := hisoB
  rw [h313]
  constructor
  . intro hor
    rcases hor with h1 | h2
    . exact Or.inl (isBlowup_iso_right (loopedGraphIsoUnionK1 eA) h1)
    . exact Or.inr (isBlowup_iso_right (loopedGraphIsoUnionK1 eB) h2)
  . intro hor
    rcases hor with h1 | h2
    . exact Or.inl (isBlowup_iso_right (loopedGraphIsoSymm (loopedGraphIsoUnionK1 eA)) h1)
    . exact Or.inr (isBlowup_iso_right (loopedGraphIsoSymm (loopedGraphIsoUnionK1 eB)) h2)

/-- Explicit `3 x 7` projective representative matrix `U` for `F2R3` from Corollary 3.14 (p. 706). -/
def f2r3Mat : Mat (Fin 2) 3 7 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 0 | 0, 3 => 1 | 0, 4 => 0 | 0, 5 => 1 | 0, _ => 1
  | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => 1 | 1, 5 => 1 | 1, _ => 0
  | _, 0 => 1 | _, 1 => 1 | _, 2 => 1 | _, 3 => 1 | _, 4 => 0 | _, 5 => 0 | _, _ => 0

/-- `f2r3Mat` satisfies `IsProjRepMat gf2`. -/
theorem f2r3Mat_isProjRepMat : IsProjRepMat gf2 f2r3Mat := by
  have hgf2_c : forall c : Fin 2, Ne c gf2.zero -> c = gf2.one := by
    intro c hc
    cases hv : c.val with
    | zero => exact False.elim (hc (Fin.ext hv))
    | succ k =>
        cases k with
        | zero => exact Fin.ext hv
        | succ _ => have := c.isLt; omega
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro j hz
    have h0 : f2r3Mat 0 j = 0 := congrFun hz 0
    have h1 : f2r3Mat 1 j = 0 := congrFun hz 1
    have h2 : f2r3Mat 2 j = 0 := congrFun hz 2
    have hnz : forall a : Fin 7,
        Not (f2r3Mat 0 a = 0 /\ f2r3Mat 1 a = 0 /\ f2r3Mat 2 a = 0) := by decide
    exact hnz j (And.intro h0 (And.intro h1 h2))
  . intro i j (And.intro _ (And.intro _ (Exists.intro c (And.intro hc hce))))
    have hc1 := hgf2_c c hc
    rw [hc1] at hce
    have heq : colVec f2r3Mat i = colVec f2r3Mat j := by
      rw [hce]; funext r; dsimp only [vecScale]; exact gf2.one_mul _
    have h0 : f2r3Mat 0 i = f2r3Mat 0 j := congrFun heq 0
    have h1 : f2r3Mat 1 i = f2r3Mat 1 j := congrFun heq 1
    have h2 : f2r3Mat 2 i = f2r3Mat 2 j := congrFun heq 2
    have hinj : forall a b : Fin 7,
        f2r3Mat 0 a = f2r3Mat 0 b ->
        f2r3Mat 1 a = f2r3Mat 1 b ->
        f2r3Mat 2 a = f2r3Mat 2 b ->
        a = b := by decide
    exact hinj i j h0 h1 h2
  . intro v hv
    let v0 := v (Fin.mk 0 (by omega))
    let v1 := v (Fin.mk 1 (by omega))
    let v2 := v (Fin.mk 2 (by omega))
    have hmatch : forall j : Fin 7,
        v0 = f2r3Mat (Fin.mk 0 (by omega)) j ->
        v1 = f2r3Mat (Fin.mk 1 (by omega)) j ->
        v2 = f2r3Mat (Fin.mk 2 (by omega)) j ->
        ProjEquiv gf2.toFieldOps v (colVec f2r3Mat j) := by
      intro j h0 h1 h2
      have hvec : v = colVec f2r3Mat j := by
        funext r
        cases r with
        | mk rv hrv =>
          cases rv with
          | zero => exact h0
          | succ r1 =>
            cases r1 with
            | zero => exact h1
            | succ r2 =>
              cases r2 with
              | zero => exact h2
              | succ _ => omega
      rw [hvec]; exact projEquiv_refl gf2.toFieldOps (by rw [<- hvec]; exact hv)
    have hlookup : forall a b c : Fin 2,
        Not (a = 0 /\ b = 0 /\ c = 0) ->
        exists j : Fin 7,
          a = f2r3Mat (Fin.mk 0 (by omega)) j /\
          b = f2r3Mat (Fin.mk 1 (by omega)) j /\
          c = f2r3Mat (Fin.mk 2 (by omega)) j := by decide
    have hnz : Not (v0 = 0 /\ v1 = 0 /\ v2 = 0) := by
      intro (And.intro h0 (And.intro h1 h2))
      apply hv; funext r
      cases r with
      | mk rv hrv =>
        cases rv with
        | zero => exact h0
        | succ r1 =>
          cases r1 with
          | zero => exact h1
          | succ r2 =>
            cases r2 with
            | zero => exact h2
            | succ _ => omega
    let (Exists.intro j (And.intro h0 (And.intro h1 h2))) := hlookup v0 v1 v2 hnz
    exact Exists.intro j (hmatch j h0 h1 h2)

/-- Explicit `7 x 7` product matrix `U^t I_3 U` for `F2R3` from Corollary 3.14 (p. 706). -/
def f2r3ProdMat : Mat (Fin 2) 7 7 :=
  matMul gf2.toFieldOps (matTranspose f2r3Mat)
    (matMul gf2.toFieldOps (matId gf2.toFieldOps 3) f2r3Mat)

/-- The `7`-vertex looped graph `F2R3` from Figure 3.1(a) and Corollary 3.14. -/
def f2r3Graph : LoopedGraph 7 :=
  matToLoopedGraph gf2.toFieldOps f2r3ProdMat
    (isSymmetric_congr gf2.toFieldOps (isSymmetric_id gf2.toFieldOps 3) f2r3Mat)

/-- Entry-for-entry verification of `f2r3ProdMat` against the printed `7 x 7` matrix on p. 706. -/
theorem f2r3ProdMat_eq_printed :
    forall i j : Fin 7, f2r3ProdMat i j =
      match i.val, j.val with
      | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 1 | 0, 4 => 0 | 0, 5 => 0 | 0, _ => 0
      | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 0 | 1, 4 => 0 | 1, 5 => 1 | 1, _ => 1
      | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 0 | 2, 4 => 1 | 2, 5 => 1 | 2, _ => 0
      | 3, 0 => 1 | 3, 1 => 0 | 3, 2 => 0 | 3, 3 => 1 | 3, 4 => 1 | 3, 5 => 0 | 3, _ => 1
      | 4, 0 => 0 | 4, 1 => 0 | 4, 2 => 1 | 4, 3 => 1 | 4, 4 => 1 | 4, 5 => 1 | 4, _ => 0
      | 5, 0 => 0 | 5, 1 => 1 | 5, 2 => 1 | 5, 3 => 0 | 5, 4 => 1 | 5, 5 => 0 | 5, _ => 1
      | _, 0 => 0 | _, 1 => 1 | _, 2 => 0 | _, 3 => 1 | _, 4 => 0 | _, 5 => 1 | _, _ => 1 := by
  decide

/-- Corollary 3.14 (Grout 2010): `F2R3` has `7` vertices (`4` looped, `3` nonlooped), and a simple
graph `G` satisfies `mr(F_2, G) <= 3` iff `G` is a blowup of `F2R3 union K_1`. -/
theorem corollary3_14_f2r3 :
    (f2r3Graph.loopedCount = 4 /\ f2r3Graph.nonloopedCount = 3) /\
    (forall {n : Nat} (G : FinGraph n),
      MinRankLe gf2.toFieldOps G 3 <-> IsBlowup G (LoopedGraph.union f2r3Graph LoopedGraph.k1)) := by
  have hcnt : f2r3Graph.loopedCount = 4 /\ f2r3Graph.nonloopedCount = 3 := by decide
  refine And.intro hcnt ?_
  intro n G
  have h313 := (theorem3_13_summary gf2 G).2.1 3 rfl
  let (Nonempty.intro e) := projRepMat_change_iso gf2 (canonicalProjMat_isProjRepMat gf2 3)
    f2r3Mat_isProjRepMat (isSymmetric_id gf2.toFieldOps 3)
  rw [h313]
  exact Iff.intro
    (fun hb => isBlowup_iso_right (loopedGraphIsoUnionK1 e) hb)
    (fun hb => isBlowup_iso_right (loopedGraphIsoSymm (loopedGraphIsoUnionK1 e)) hb)

/-- The canonical `13`-vertex looped graph `F3R3` for `g_3(F_3)` (Figure 3.1(b), Corollary 3.15). -/
def f3r3Graph : LoopedGraph (projReps gf3 3).length :=
  reducedGraph gf3 (matId gf3.toFieldOps 3) (isSymmetric_id gf3.toFieldOps 3)

/-- Corollary 3.15 (Grout 2010): `F3R3` has `13` vertices (`9` looped, `4` nonlooped), and a
simple graph `G` satisfies `mr(F_3, G) <= 3` iff `G` is a blowup of `F3R3 union K_1`. -/
theorem corollary3_15_f3r3 :
    ((projReps gf3 3).length = 13 /\ f3r3Graph.loopedCount = 9 /\ f3r3Graph.nonloopedCount = 4) /\
    (forall {n : Nat} (G : FinGraph n),
      MinRankLe gf3.toFieldOps G 3 <-> IsBlowup G (LoopedGraph.union f3r3Graph LoopedGraph.k1)) := by
  have hvc := g3_vertex_counts gf3 (matId gf3.toFieldOps 3)
    (isSymmetric_id gf3.toFieldOps 3) (isInvertible_id gf3.toFieldOps 3)
  have hq3 : gf3.elems.length = 3 := rfl
  refine And.intro (And.intro ?_ (And.intro ?_ ?_)) ?_
  . rw [hvc.1, hq3]
  . exact hvc.2.2.trans (by rw [hq3])
  . exact hvc.2.1.trans (by rw [hq3])
  . intro n G
    exact (theorem3_13_summary gf3 G).2.1 3 rfl

/-- The canonical `15`-vertex pseudo-polarity graph `F2R4A` (`I_4` over `F_2`, Figure 3.2(a)). -/
def f2r4AGraph : LoopedGraph (projReps gf2 4).length :=
  reducedGraph gf2 (matId gf2.toFieldOps 4) (isSymmetric_id gf2.toFieldOps 4)

/-- The canonical `15`-vertex null-polarity graph `F2R4B` (`diag(H, H)` over `F_2`, Figure 3.2(b)). -/
def f2r4BGraph : LoopedGraph (projReps gf2 4).length :=
  reducedGraph gf2 (blockHMat gf2.toFieldOps 2) (isSymmetric_blockHMat gf2.toFieldOps 2)

/-- `F2R4A` (`8` looped) and `F2R4B` (`0` looped) are non-isomorphic. -/
theorem f2r4A_not_iso_f2r4B : Not (Nonempty (LoopedGraphIso f2r4AGraph f2r4BGraph)) := by
  intro (Nonempty.intro e)
  have h47 := (theorem4_7_vertex_count gf2 (by omega : 1 <= 4)).2
  have h410 := theorem4_10_char2_nonlooped_count gf2 (rfl : IsCharTwo gf2.toFieldOps)
  have hq2 : gf2.elems.length = 2 := rfl
  have hv15 : (projReps gf2 4).length = 15 := by rw [h47, hq2]
  have hAnl : f2r4AGraph.nonloopedCount = 7 := (h410.1 4 (by omega)).2.trans (by rw [hq2])
  have hAsum := f2r4AGraph.loopedCount_add_nonloopedCount
  have hBl : f2r4BGraph.loopedCount = 0 := (h410.2 2 (by omega)).2
  have hl := loopedGraphIso_loopedCount e
  omega

/-- Corollary 3.16 (Grout 2010): `F2R4A` (`15`v: `8` looped, `7` nonlooped) and `F2R4B` (`15`v:
`0` looped, `15` nonlooped) are non-isomorphic, and `mr(F_2, G) <= 4` iff `G` is a blowup of
`F2R4A union K_1` or `F2R4B union K_1`. -/
theorem corollary3_16_f2r4 :
    ((projReps gf2 4).length = 15 /\
      f2r4AGraph.loopedCount = 8 /\ f2r4AGraph.nonloopedCount = 7 /\
      f2r4BGraph.loopedCount = 0 /\ f2r4BGraph.nonloopedCount = 15 /\
      Not (Nonempty (LoopedGraphIso f2r4AGraph f2r4BGraph))) /\
    (forall {n : Nat} (G : FinGraph n),
      MinRankLe gf2.toFieldOps G 4 <->
        IsBlowup G (LoopedGraph.union f2r4AGraph LoopedGraph.k1) \/
        IsBlowup G (LoopedGraph.union f2r4BGraph LoopedGraph.k1)) := by
  have h47 := (theorem4_7_vertex_count gf2 (by omega : 1 <= 4)).2
  have h410 := theorem4_10_char2_nonlooped_count gf2 (rfl : IsCharTwo gf2.toFieldOps)
  have hq2 : gf2.elems.length = 2 := rfl
  have hv15 : (projReps gf2 4).length = 15 := by rw [h47, hq2]
  have hAnl : f2r4AGraph.nonloopedCount = 7 := (h410.1 4 (by omega)).2.trans (by rw [hq2])
  have hAsum := f2r4AGraph.loopedCount_add_nonloopedCount
  have hAl : f2r4AGraph.loopedCount = 8 := by omega
  have hBl : f2r4BGraph.loopedCount = 0 := (h410.2 2 (by omega)).2
  have hBnl : f2r4BGraph.nonloopedCount = 15 := (h410.2 2 (by omega)).1.trans hv15
  refine And.intro
    (And.intro hv15 (And.intro hAl (And.intro hAnl (And.intro hBl (And.intro hBnl f2r4A_not_iso_f2r4B))))) ?_
  intro n G
  exact (theorem3_13_summary gf2 G).2.2.1 (rfl : IsCharTwo gf2.toFieldOps) 2

/-! ## Section 2: `g_3(F_q)` Nonlooped Clique and Complete Multipartite Separation (Thm 4.13-4.16) -/

/-- Theorem 4.13 (Grout 2010): For any finite field `F_q` and any invertible symmetric `3 x 3`
matrix `B`, the nonlooped vertices of `reducedGraph K B` form a clique. -/
theorem theorem4_13_g3_nonlooped_clique {F : Type} (K : FinField F)
    (B : Mat F 3 3) (hsym : IsSymmetric B) (hinv : IsInvertible K.toFieldOps B)
    {u v : Fin (projReps K 3).length} (hne : Ne u v)
    (hu : (reducedGraph K B hsym).hasLoop u = false)
    (hv : (reducedGraph K B hsym).hasLoop v = false) :
    (reducedGraph K B hsym).adj u v = true := by
  cases hadj : (reducedGraph K B hsym).adj u v with
  | true => rfl
  | false =>
      exfalso
      let xu := (projReps K 3).get u
      let xv := (projReps K 3).get v
      have hxu_nz : Ne xu (vecZero K.toFieldOps 3) := projReps_ne_zero K (List.get_mem _ u)
      have hxv_nz : Ne xv (vecZero K.toFieldOps 3) := projReps_ne_zero K (List.get_mem _ v)
      have hquu : quadForm K.toFieldOps B xu xu = K.zero :=
        ((theorem4_6_complement_polarity_graph K (by omega) B hsym).2.2 u).mp hu
      have hqvv : quadForm K.toFieldOps B xv xv = K.zero :=
        ((theorem4_6_complement_polarity_graph K (by omega) B hsym).2.2 v).mp hv
      have hquv : quadForm K.toFieldOps B xu xv = K.zero := by
        have hobs := (observation4_8_edge_equiv K (by omega) B hsym u v).1
        by_cases hq : quadForm K.toFieldOps B xu xv = K.zero
        . exact hq
        . have ht := hobs.mpr hq
          rw [hadj] at ht; cases ht
      have hqvu : quadForm K.toFieldOps B xv xu = K.zero := by
        rw [quadForm_symm K.toFieldOps hsym]; exact hquv
      have hli : LinIndep K.toFieldOps [xu, xv] := by
        refine LinIndep.cons xu [xv] ?_ (LinIndep.cons xv [] ?_ LinIndep.nil)
        . intro hin
          let (Exists.intro c hc) := inSpan_exists_coeffs K.toFieldOps [xv] xu hin
          let a := c (Fin.mk 0 (Nat.succ_pos 0))
          have hxu_eq : xu = vecScale K.toFieldOps a xv := by
            funext i
            have hi := hc i
            dsimp only [List.length_cons, List.length_nil] at hi
            rw [sumFin_succ K.toFieldOps 0, sumFin_zero, K.add_zero] at hi
            exact hi
          have ha_nz : Ne a K.zero := by
            intro ha0
            apply hxu_nz; rw [hxu_eq, ha0]
            funext i; dsimp only [vecScale, vecZero]; exact K.zero_mul _
          have hpe : ProjEquiv K.toFieldOps xu xv :=
            And.intro hxu_nz (And.intro hxv_nz (Exists.intro a (And.intro ha_nz hxu_eq)))
          have heq_vec := projReps_projEquiv_eq K (List.get_mem _ u) (List.get_mem _ v) hpe
          exact hne (nodup_get_inj (projReps_nodup K 3) heq_vec)
        . intro hin
          let (Exists.intro _ hc) := inSpan_exists_coeffs K.toFieldOps [] xv hin
          exact hxv_nz (funext (fun i => hc i))
      let W := spanSubspace K.toFieldOps [xu, xv]
      have hWdim : HasDim K.toFieldOps W 2 :=
        Exists.intro [xu, xv] (And.intro rfl (And.intro hli (fun _ => Iff.rfl)))
      have hPdim : HasDim K.toFieldOps (perpSubspace K.toFieldOps B W) 1 :=
        perpSubspace_hasDim K.toFieldOps hinv hWdim
      have hW_sub_P : forall w, W.mem w -> (perpSubspace K.toFieldOps B W).mem w := by
        intro w hw
        refine inSpan_subspace_mem K.toFieldOps (perpSubspace K.toFieldOps B W) ?_ hw
        intro y hy x hx
        let hsub : LinSubspace K.toFieldOps 3 := {
          mem := fun z => quadForm K.toFieldOps B z y = K.zero
          zero_mem := quadForm_zero_left K.toFieldOps B y
          add_mem := fun z1 z2 h1 h2 => by rw [quadForm_add_left, h1, h2, K.zero_add]
          scale_mem := fun c z hz => by rw [quadForm_scale_left, hz, K.mul_zero]
        }
        refine inSpan_subspace_mem K.toFieldOps hsub ?_ hx
        intro z hz
        dsimp only [hsub]
        rcases List.mem_cons.mp hy with hy1 | hy' <;> rcases List.mem_cons.mp hz with hz1 | hz'
        . rw [hy1, hz1]; exact hquu
        . rw [hy1, List.mem_singleton.mp hz']; exact hqvu
        . rw [List.mem_singleton.mp hy', hz1]; exact hquv
        . rw [List.mem_singleton.mp hy', List.mem_singleton.mp hz']; exact hqvv
      have hle := hasDim_mono K.toFieldOps hW_sub_P hWdim hPdim
      omega

/-- Corollary 4.14 (Grout 2010): In any graph `G` of `g_3(F_q)`, every nonlooped vertex `v` is
adjacent to exactly `q` nonlooped vertices and `q^2 - q` looped vertices. -/
theorem corollary4_14_g3_nonlooped_neighbors {F : Type} (K : FinField F)
    (B : Mat F 3 3) (hsym : IsSymmetric B) (hinv : IsInvertible K.toFieldOps B)
    (v : Fin (projReps K 3).length) (hv : (reducedGraph K B hsym).hasLoop v = false) :
    let G := reducedGraph K B hsym
    let q := K.elems.length
    ((List.finRange (projReps K 3).length).filter (fun u => G.adj v u && !(G.hasLoop u))).length = q /\
    ((List.finRange (projReps K 3).length).filter (fun u => G.adj v u && G.hasLoop u)).length =
      q ^ 2 - q := by
  intro G q
  have hvc := g3_vertex_counts K B hsym hinv
  have hdeg := (corollary4_9_regular_degree K (by omega : 1 <= 3) B hsym hinv v).1
  have hnl_eq : ((List.finRange (projReps K 3).length).filter (fun u => G.adj v u && !(G.hasLoop u))) =
      ((List.finRange (projReps K 3).length).filter (fun u => !(G.hasLoop u))).filter
        (fun u => !(decide (u = v))) := by
    rw [List.filter_filter]
    apply List.filter_congr; intro u _
    by_cases huv : u = v
    . subst huv
      have hvv : G.adj u u = false := hv
      rw [hvv, decide_eq_true rfl]; rfl
    . rw [decide_eq_false huv]
      cases hu : G.hasLoop u with
      | true => simp only [Bool.not_true, Bool.and_false]
      | false =>
          have hadj := theorem4_13_g3_nonlooped_clique K B hsym hinv (Ne.symm huv) hv hu
          rw [hadj]; rfl
  have hnl_len : ((List.finRange (projReps K 3).length).filter (fun u => G.adj v u && !(G.hasLoop u))).length = q := by
    rw [hnl_eq]
    let NL := (List.finRange (projReps K 3).length).filter (fun u => !(G.hasLoop u))
    have hpart : (NL.filter (fun u => decide (u = v))).length +
        (NL.filter (fun u => !(decide (u = v)))).length = NL.length := by
      have haux : forall L : List (Fin (projReps K 3).length),
          (L.filter (fun u => decide (u = v))).length +
          (L.filter (fun u => !(decide (u = v)))).length = L.length := by
        intro L; induction L with
        | nil => rfl
        | cons x xs ih =>
            dsimp only [List.filter]
            cases decide (x = v) <;> simp only [Bool.not_false, Bool.not_true, List.length_cons] <;> omega
      exact haux NL
    have hv_cnt : (NL.filter (fun u => decide (u = v))).length = 1 := by
      refine list_length_eq_of_bij (NL.filter (fun u => decide (u = v))) [v]
        (nodup_filter _ (nodup_filter _ (List.nodup_finRange _))) (nodup_singleton v)
        (fun _ => v) (fun x => x) (fun _ _ => List.mem_cons_self) ?_ ?_
        (fun _ h => (List.mem_singleton.mp h).symm)
      . intro b hb
        rw [List.mem_singleton.mp hb]
        exact List.mem_filter.mpr (And.intro
          (List.mem_filter.mpr (And.intro (List.mem_finRange v) (by rw [hv]; rfl)))
          (decide_eq_true rfl))
      . intro a ha
        exact (of_decide_eq_true (List.mem_filter.mp ha).2).symm
    have hNL_len : NL.length = q + 1 := hvc.2.1
    change (NL.filter (fun u => !(decide (u = v)))).length = q
    omega
  refine And.intro hnl_len ?_
  have hsplit_deg :
      ((List.finRange (projReps K 3).length).filter (fun u => G.adj v u && G.hasLoop u)).length +
      ((List.finRange (projReps K 3).length).filter (fun u => G.adj v u && !(G.hasLoop u))).length =
      G.deg v := by
    dsimp only [LoopedGraph.deg]
    have haux : forall L : List (Fin (projReps K 3).length),
        (L.filter (fun u => G.adj v u && G.hasLoop u)).length +
        (L.filter (fun u => G.adj v u && !(G.hasLoop u))).length =
        (L.filter (fun u => G.adj v u)).length := by
      intro L; induction L with
      | nil => rfl
      | cons x xs ih =>
          dsimp only [List.filter]
          cases G.adj v x <;> cases G.hasLoop x <;>
            simp only [Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true,
              List.length_cons] <;> omega
    exact haux _
  have hdeg' : G.deg v = q ^ 2 := hdeg
  omega

/-- Total number of vertices `s_0 + ... + s_{n - 1}` of the complete multipartite graph
`K_{s_0, ..., s_{n - 1}}`. -/
def sumPartSizes : (n : Nat) -> (Fin n -> Nat) -> Nat
  | 0, _ => 0
  | n + 1, s => s (Fin.mk 0 (Nat.succ_pos n)) + sumPartSizes n (fun i => s i.succ)

/-- Part index `partOf n s v : Fin n` of vertex `v` in `K_{s_0, ..., s_{n - 1}}`. -/
def partOf : (n : Nat) -> (s : Fin n -> Nat) -> Fin (sumPartSizes n s) -> Fin n
  | 0, _, v => Fin.elim0 v
  | n + 1, s, v =>
      if hv : v.val < s (Fin.mk 0 (Nat.succ_pos n)) then
        Fin.mk 0 (Nat.succ_pos n)
      else
        (partOf n (fun i => s i.succ)
          (Fin.mk (v.val - s (Fin.mk 0 (Nat.succ_pos n))) (by
            have := v.isLt; dsimp only [sumPartSizes] at this; omega))).succ

/-- Exact fiber size: part `i` of `completeMultipartite n s` contains exactly `s i` vertices. -/
theorem partOf_fiber_length :
    forall (n : Nat) (s : Fin n -> Nat) (i : Fin n),
      ((List.finRange (sumPartSizes n s)).filter (fun v => decide (partOf n s v = i))).length = s i
  | 0, _, i => Fin.elim0 i
  | n + 1, s, i => by
      let s0 := s (Fin.mk 0 (Nat.succ_pos n))
      let s' : Fin n -> Nat := fun j => s j.succ
      let m := sumPartSizes n s'
      cases i with
      | mk iv hiv =>
        cases iv with
        | zero =>
            by_cases hs0 : s0 = 0
            . have hempty : (List.finRange (sumPartSizes (n + 1) s)).filter
                  (fun v => decide (partOf (n + 1) s v = Fin.mk 0 hiv)) = [] := by
                cases hf : (List.finRange (sumPartSizes (n + 1) s)).filter
                    (fun v => decide (partOf (n + 1) s v = Fin.mk 0 hiv)) with
                | nil => rfl
                | cons v _ =>
                    exfalso
                    have hmem : Membership.mem ((List.finRange (sumPartSizes (n + 1) s)).filter
                        (fun v => decide (partOf (n + 1) s v = Fin.mk 0 hiv))) v := by
                      rw [hf]; exact List.mem_cons_self
                    have hp : partOf (n + 1) s v = Fin.mk 0 hiv :=
                      of_decide_eq_true (List.mem_filter.mp hmem).2
                    have hnot : Not (v.val < s (Fin.mk 0 (Nat.succ_pos n))) := by
                      change Not (v.val < s0); omega
                    dsimp only [partOf] at hp
                    simp only [hnot, dite_false] at hp
                    have hval := congrArg (fun x : Fin (n + 1) => x.val) hp
                    dsimp only [Fin.succ] at hval; omega
              rw [hempty, List.length_nil]
              exact hs0.symm
            . have hs0_pos : 0 < s0 := by omega
              have hbij : ((List.finRange (sumPartSizes (n + 1) s)).filter
                  (fun v => decide (partOf (n + 1) s v = Fin.mk 0 hiv))).length =
                  (List.finRange s0).length := by
                refine list_length_eq_of_bij _ (List.finRange s0)
                  (nodup_filter _ (List.nodup_finRange _)) (List.nodup_finRange s0)
                  (fun v => if hv : v.val < s0 then Fin.mk v.val hv else Fin.mk 0 hs0_pos)
                  (fun j => Fin.mk j.val (by
                    have hj : j.val < s0 := j.isLt
                    change j.val < s0 + m; omega))
                  ?_ ?_ ?_ ?_
                . intro v _; exact List.mem_finRange _
                . intro j _
                  apply List.mem_filter.mpr
                  refine And.intro (List.mem_finRange _) (decide_eq_true ?_)
                  dsimp only [partOf]
                  have hj : j.val < s (Fin.mk 0 (Nat.succ_pos n)) := j.isLt
                  simp only [hj, dite_true]
                . intro v hv
                  have hp : partOf (n + 1) s v = Fin.mk 0 hiv :=
                    of_decide_eq_true (List.mem_filter.mp hv).2
                  have hvlt : v.val < s0 := by
                    by_cases hlt : v.val < s0
                    . exact hlt
                    . exfalso
                      dsimp only [partOf] at hp
                      simp only [show Not (v.val < s (Fin.mk 0 (Nat.succ_pos n))) from hlt, dite_false] at hp
                      have hval := congrArg (fun x : Fin (n + 1) => x.val) hp
                      dsimp only [Fin.succ] at hval; omega
                  simp only [hvlt, dite_true]
                . intro j _
                  have hj : j.val < s0 := j.isLt
                  simp only [hj, dite_true]
              rw [List.length_finRange] at hbij
              exact hbij
        | succ jv =>
            let j : Fin n := Fin.mk jv (Nat.lt_of_succ_lt_succ hiv)
            let Ftail := (List.finRange m).filter (fun w => decide (partOf n s' w = j))
            have hjsucc : j.succ = Fin.mk (jv + 1) hiv := rfl
            by_cases hm : m = 0
            . have hempty1 : (List.finRange (sumPartSizes (n + 1) s)).filter
                  (fun v => decide (partOf (n + 1) s v = Fin.mk (jv + 1) hiv)) = [] := by
                cases hf : (List.finRange (sumPartSizes (n + 1) s)).filter
                    (fun v => decide (partOf (n + 1) s v = Fin.mk (jv + 1) hiv)) with
                | nil => rfl
                | cons v _ =>
                    exfalso
                    have hmem : Membership.mem ((List.finRange (sumPartSizes (n + 1) s)).filter
                        (fun v => decide (partOf (n + 1) s v = Fin.mk (jv + 1) hiv))) v := by
                      rw [hf]; exact List.mem_cons_self
                    have hp : partOf (n + 1) s v = Fin.mk (jv + 1) hiv :=
                      of_decide_eq_true (List.mem_filter.mp hmem).2
                    have hvlt : v.val < s (Fin.mk 0 (Nat.succ_pos n)) := by
                      have hv := v.isLt; change v.val < s0 + m at hv; change v.val < s0; omega
                    dsimp only [partOf] at hp
                    simp only [hvlt, dite_true] at hp
                    have hval := congrArg (fun x : Fin (n + 1) => x.val) hp
                    dsimp only at hval; omega
              have htail0 : Ftail.length = 0 := by
                have hfl : Ftail.length <= m := by
                  have h := List.length_filter_le (fun w => decide (partOf n s' w = j)) (List.finRange m)
                  rw [List.length_finRange] at h; exact h
                omega
              have hih := partOf_fiber_length n s' j
              change Ftail.length = s (Fin.mk (jv + 1) hiv) at hih
              rw [hempty1, List.length_nil, <- htail0, hih]
            . have hm_pos : 0 < m := by omega
              have hbij : ((List.finRange (sumPartSizes (n + 1) s)).filter
                  (fun v => decide (partOf (n + 1) s v = Fin.mk (jv + 1) hiv))).length = Ftail.length := by
                refine list_length_eq_of_bij _ Ftail
                  (nodup_filter _ (List.nodup_finRange _))
                  (nodup_filter _ (List.nodup_finRange m))
                  (fun v => if hv : s0 <= v.val then
                    Fin.mk (v.val - s0) (by have hvl := v.isLt; change v.val < s0 + m at hvl; omega)
                  else Fin.mk 0 hm_pos)
                  (fun w => Fin.mk (s0 + w.val) (by
                    have hwl : w.val < m := w.isLt; change s0 + w.val < s0 + m; omega))
                  ?_ ?_ ?_ ?_
                . intro v hv
                  have hp : partOf (n + 1) s v = Fin.mk (jv + 1) hiv :=
                    of_decide_eq_true (List.mem_filter.mp hv).2
                  have hge : s0 <= v.val := by
                    by_cases hlt : v.val < s0
                    . exfalso
                      dsimp only [partOf] at hp
                      simp only [show v.val < s (Fin.mk 0 (Nat.succ_pos n)) from hlt, dite_true] at hp
                      have hval := congrArg (fun x : Fin (n + 1) => x.val) hp
                      dsimp only at hval; omega
                    . omega
                  have hnot : Not (v.val < s (Fin.mk 0 (Nat.succ_pos n))) := by omega
                  dsimp only [partOf] at hp; simp only [hnot, dite_false] at hp
                  have hpt : partOf n s' (Fin.mk (v.val - s0)
                      (by have hvl := v.isLt; change v.val < s0 + m at hvl; omega)) = j :=
                    Fin.ext (by
                      have hval : (partOf n s' (Fin.mk (v.val - s0)
                          (by have hvl := v.isLt; change v.val < s0 + m at hvl; omega))).val + 1 =
                          jv + 1 := congrArg (fun x : Fin (n + 1) => x.val) hp
                      change (partOf n s' (Fin.mk (v.val - s0) _)).val = jv
                      omega)
                  simp only [hge, dite_true]
                  exact List.mem_filter.mpr (And.intro (List.mem_finRange _) (decide_eq_true hpt))
                . intro w hw
                  have hpw : partOf n s' w = j := of_decide_eq_true (List.mem_filter.mp hw).2
                  apply List.mem_filter.mpr
                  refine And.intro (List.mem_finRange _) (decide_eq_true ?_)
                  dsimp only [partOf]
                  have hnot : Not (s0 + w.val < s (Fin.mk 0 (Nat.succ_pos n))) := by omega
                  simp only [hnot, dite_false]
                  have hw' : (Fin.mk (s0 + w.val - s0) (by have := w.isLt; omega) : Fin m) = w :=
                    Fin.ext (by dsimp only; omega)
                  rw [hw', hpw, hjsucc]
                . intro v hv
                  have hp : partOf (n + 1) s v = Fin.mk (jv + 1) hiv :=
                    of_decide_eq_true (List.mem_filter.mp hv).2
                  have hge : s0 <= v.val := by
                    by_cases hlt : v.val < s0
                    . exfalso
                      dsimp only [partOf] at hp
                      simp only [show v.val < s (Fin.mk 0 (Nat.succ_pos n)) from hlt, dite_true] at hp
                      have hval := congrArg (fun x : Fin (n + 1) => x.val) hp
                      dsimp only at hval; omega
                    . omega
                  simp only [hge, dite_true]
                  exact Fin.ext (by dsimp only; omega)
                . intro w _
                  have hge : s0 <= s0 + w.val := by omega
                  simp only [hge, dite_true]
                  exact Fin.ext (by dsimp only; omega)
              rw [hbij]
              exact partOf_fiber_length n s' j

/-- Definition 1.2: Simple complete multipartite graph `K_{s_0, ..., s_{n - 1}}`, where two
vertices are adjacent iff they belong to distinct independent parts. -/
def completeMultipartite (n : Nat) (s : Fin n -> Nat) : FinGraph (sumPartSizes n s) where
  adj u v := decide (Ne (partOf n s u) (partOf n s v))
  symm u v := by
    by_cases h : partOf n s u = partOf n s v
    . have h1 : Not (Ne (partOf n s u) (partOf n s v)) := fun hc => hc h
      have h2 : Not (Ne (partOf n s v) (partOf n s u)) := fun hc => hc h.symm
      rw [decide_eq_false h1, decide_eq_false h2]
    . have h' : Ne (partOf n s v) (partOf n s u) := Ne.symm h
      rw [decide_eq_true h, decide_eq_true h']
  loopless u := by
    have hn : Not (Ne (partOf n s u) (partOf n s u)) := fun h => h rfl
    exact decide_eq_false hn

/-- Theorem 4.15 (Grout 2010): For any finite field `F_q` and any complete multipartite graph
`G = K_{s_0, ..., s_{n - 1}}`, if `n <= q + 1` (equivalently `q >= n - 1` for `n >= 1`), then
`mr(F_q, G) <= 3`. -/
theorem theorem4_15_multipartite_upper {F : Type} (K : FinField F)
    (n : Nat) (s : Fin n -> Nat) (hq : n <= K.elems.length + 1) :
    MinRankLe K.toFieldOps (completeMultipartite n s) 3 := by
  let G3 := reducedGraph K (matId K.toFieldOps 3) (isSymmetric_id K.toFieldOps 3)
  have hvc := g3_vertex_counts K (matId K.toFieldOps 3)
    (isSymmetric_id K.toFieldOps 3) (isInvertible_id K.toFieldOps 3)
  let NL := (List.finRange (projReps K 3).length).filter (fun w => !(G3.hasLoop w))
  have hNL_len : NL.length = K.elems.length + 1 := hvc.2.1
  have hNL_nd : NL.Nodup := nodup_filter _ (List.nodup_finRange _)
  rw [(theorem3_13_summary K (completeMultipartite n s)).2.1 3 rfl]
  let f : Fin (sumPartSizes n s) -> Fin ((projReps K 3).length + 1) := fun u =>
    let w := NL.get (Fin.mk (partOf n s u).val (by have := (partOf n s u).isLt; omega))
    Fin.mk w.val (Nat.lt_succ_of_lt w.isLt)
  refine Exists.intro f (fun u v _ => ?_)
  let iu : Fin NL.length := Fin.mk (partOf n s u).val (by have := (partOf n s u).isLt; omega)
  let iv : Fin NL.length := Fin.mk (partOf n s v).val (by have := (partOf n s v).isLt; omega)
  let wu : Fin (projReps K 3).length := NL.get iu
  let wv : Fin (projReps K 3).length := NL.get iv
  have hwu_lt : wu.val < (projReps K 3).length := wu.isLt
  have hwv_lt : wv.val < (projReps K 3).length := wv.isLt
  have hwu_nl : G3.hasLoop wu = false := by
    have hm := (List.mem_filter.mp (List.get_mem NL iu)).2
    cases hl : G3.hasLoop wu with
    | false => rfl
    | true => rw [hl] at hm; cases hm
  have hwv_nl : G3.hasLoop wv = false := by
    have hm := (List.mem_filter.mp (List.get_mem NL iv)).2
    cases hl : G3.hasLoop wv with
    | false => rfl
    | true => rw [hl] at hm; cases hm
  change decide (Ne (partOf n s u) (partOf n s v)) =
    (LoopedGraph.union G3 LoopedGraph.k1).adj
      (Fin.mk wu.val (Nat.lt_succ_of_lt wu.isLt))
      (Fin.mk wv.val (Nat.lt_succ_of_lt wv.isLt))
  dsimp only [LoopedGraph.union]
  simp only [hwu_lt, hwv_lt, dite_true, Fin.eta]
  by_cases hp : partOf n s u = partOf n s v
  . have hnot : Not (Ne (partOf n s u) (partOf n s v)) := fun hc => hc hp
    rw [decide_eq_false hnot]
    have hieq : iu = iv := Fin.ext (congrArg (fun x : Fin n => x.val) hp)
    have hweq : wu = wv := congrArg (fun idx => NL.get idx) hieq
    rw [<- hweq]
    exact hwu_nl.symm
  . rw [decide_eq_true hp]
    have hwne : Ne wu wv := fun heq =>
      hp (Fin.ext (congrArg (fun x : Fin NL.length => x.val) (nodup_get_inj hNL_nd heq)))
    exact (theorem4_13_g3_nonlooped_clique K (matId K.toFieldOps 3)
      (isSymmetric_id K.toFieldOps 3) (isInvertible_id K.toFieldOps 3)
      hwne hwu_nl hwv_nl).symm

/-- Repaired WLOG reduction for Theorem 4.16: under `2 <= n`, `s_i > (n - 1)^2`, `q < n - 1`, and
`mr(F_q, K_{s_0, ..., s_{n - 1}}) <= 3`, any blowup of `g_3(F_q) union K_1` avoids `K_1` entirely
(no vertex is isolated) and yields a blowup map landing strictly inside the nonlooped subgraph
`I_2` of `g_3(F_q)` (correcting the p. 711 `I_1 -> I_2` typographical error). -/
theorem theorem4_16_repaired_blowup_I2 {F : Type} (K : FinField F)
    {n : Nat} (hn : 2 <= n) (s : Fin n -> Nat)
    (hs : forall i : Fin n, (n - 1) ^ 2 < s i)
    (hq : K.elems.length < n - 1)
    (hmr : MinRankLe K.toFieldOps (completeMultipartite n s) 3) :
    let G3 := reducedGraph K (matId K.toFieldOps 3) (isSymmetric_id K.toFieldOps 3)
    exists g' : Fin (sumPartSizes n s) -> Fin (projReps K 3).length,
      (forall u, G3.hasLoop (g' u) = false) /\
      (forall u v, Ne u v -> (completeMultipartite n s).adj u v = G3.adj (g' u) (g' v)) := by
  intro G3
  have hvc := g3_vertex_counts K (matId K.toFieldOps 3)
    (isSymmetric_id K.toFieldOps 3) (isInvertible_id K.toFieldOps 3)
  let (Exists.intro f hf) := ((theorem3_13_summary K (completeMultipartite n s)).2.1 3 rfl).mp hmr
  have hex_in_part : forall i : Fin n, exists u : Fin (sumPartSizes n s), partOf n s u = i := by
    intro i
    have hlen := partOf_fiber_length n s i
    have hsi : 0 < s i := by have := hs i; omega
    cases hfilt : (List.finRange (sumPartSizes n s)).filter (fun v => decide (partOf n s v = i)) with
    | nil => rw [hfilt] at hlen; dsimp only [List.length_nil] at hlen; omega
    | cons u _ =>
        have hmem : Membership.mem
            ((List.finRange (sumPartSizes n s)).filter (fun v => decide (partOf n s v = i))) u := by
          rw [hfilt]; exact List.mem_cons_self
        exact Exists.intro u (of_decide_eq_true (List.mem_filter.mp hmem).2)
  have hf_lt : forall u : Fin (sumPartSizes n s), (f u).val < (projReps K 3).length := by
    intro u
    let iu := partOf n s u
    let j : Fin n := if iu.val = 0 then Fin.mk 1 (by omega) else Fin.mk 0 (by omega)
    have hij : Ne iu j := by
      dsimp only [j]
      by_cases h0 : iu.val = 0
      . simp only [h0, ite_true]; intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
      . simp only [h0, ite_false]; intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    let (Exists.intro v hv) := hex_in_part j
    have huv : Ne u v := fun h => hij (by rw [<- hv, <- h])
    have hadj : (completeMultipartite n s).adj u v = true := by
      dsimp only [completeMultipartite]; rw [hv]; exact decide_eq_true hij
    have hfu := hf u v huv
    rw [hadj] at hfu
    dsimp only [LoopedGraph.union, LoopedGraph.k1] at hfu
    by_cases hlt : (f u).val < (projReps K 3).length
    . exact hlt
    . exfalso
      by_cases hfv : (f v).val < (projReps K 3).length <;>
        simp only [hlt, hfv, dite_true, dite_false] at hfu <;> cases hfu
  let g : Fin (sumPartSizes n s) -> Fin (projReps K 3).length :=
    fun u => Fin.mk (f u).val (hf_lt u)
  have hg : forall u v, Ne u v -> (completeMultipartite n s).adj u v = G3.adj (g u) (g v) := by
    intro u v huv
    have h1 := hf u v huv
    dsimp only [LoopedGraph.union] at h1
    simp only [hf_lt u, hf_lt v, dite_true] at h1
    exact h1
  have hsq_lt : K.elems.length ^ 2 < (n - 1) ^ 2 := by
    rw [Nat.pow_two, Nat.pow_two]
    exact Nat.mul_lt_mul_of_lt_of_lt hq hq
  have hex_nl : forall i : Fin n,
      exists u : Fin (sumPartSizes n s), partOf n s u = i /\ G3.hasLoop (g u) = false := by
    intro i
    by_cases h : exists u : Fin (sumPartSizes n s), partOf n s u = i /\ G3.hasLoop (g u) = false
    . exact h
    . exfalso
      have hall_loop : forall u : Fin (sumPartSizes n s), partOf n s u = i -> G3.hasLoop (g u) = true := by
        intro u hu
        cases hl : G3.hasLoop (g u) with
        | true => rfl
        | false => exact False.elim (h (Exists.intro u (And.intro hu hl)))
      let Hi := (List.finRange (sumPartSizes n s)).filter (fun u => decide (partOf n s u = i))
      let I1 := (List.finRange (projReps K 3).length).filter (fun w => G3.hasLoop w)
      have hnd_map : (Hi.map g).Nodup := by
        have haux : forall L : List (Fin (sumPartSizes n s)), L.Nodup ->
            (forall u, Membership.mem L u -> partOf n s u = i) -> (L.map g).Nodup := by
          intro L
          induction L with
          | nil => intro _ _; exact List.nodup_nil
          | cons x xs ih =>
              intro hnd hp
              rw [List.nodup_cons] at hnd
              rw [List.map_cons, List.nodup_cons]
              refine And.intro ?_ (ih hnd.2 (fun u hu => hp u (List.mem_cons_of_mem _ hu)))
              intro hm
              let (Exists.intro y (And.intro hy hgy)) := List.mem_map.mp hm
              have hne : Ne y x := fun heq => hnd.1 (by rw [<- heq]; exact hy)
              have hadj := hg y x hne
              have hpy : partOf n s y = i := hp y (List.mem_cons_of_mem _ hy)
              have hpx : partOf n s x = i := hp x List.mem_cons_self
              have hfalse : (completeMultipartite n s).adj y x = false := by
                dsimp only [completeMultipartite]
                have hn : Not (Ne (partOf n s y) (partOf n s x)) := fun hc => hc (hpy.trans hpx.symm)
                exact decide_eq_false hn
              rw [hfalse, hgy] at hadj
              have htrue : G3.adj (g x) (g x) = true := hall_loop x hpx
              rw [htrue] at hadj; cases hadj
        exact haux Hi (nodup_filter _ (List.nodup_finRange _))
          (fun u hu => of_decide_eq_true (List.mem_filter.mp hu).2)
      have hsub : forall w, Membership.mem (Hi.map g) w -> Membership.mem I1 w := by
        intro w hw
        let (Exists.intro u (And.intro hu hgu)) := List.mem_map.mp hw
        subst hgu
        exact List.mem_filter.mpr (And.intro (List.mem_finRange _)
          (hall_loop u (of_decide_eq_true (List.mem_filter.mp hu).2)))
      have hle := length_le_of_nodup_subset hnd_map hsub
      rw [List.length_map] at hle
      have hHi_len : Hi.length = s i := partOf_fiber_length n s i
      have hI1_len : I1.length = K.elems.length ^ 2 := hvc.2.2
      have hsi := hs i
      omega
  let rep : Fin n -> Fin (sumPartSizes n s) := fun i => Classical.choose (hex_nl i)
  have hrep_part : forall i, partOf n s (rep i) = i := fun i => (Classical.choose_spec (hex_nl i)).1
  have hrep_nl : forall i, G3.hasLoop (g (rep i)) = false := fun i => (Classical.choose_spec (hex_nl i)).2
  refine Exists.intro (fun u => g (rep (partOf n s u))) (And.intro (fun u => hrep_nl _) ?_)
  intro u v _
  by_cases hp : partOf n s u = partOf n s v
  . dsimp only [completeMultipartite]
    have hn : Not (Ne (partOf n s u) (partOf n s v)) := fun hc => hc hp
    rw [decide_eq_false hn, hp]
    exact (hrep_nl (partOf n s v)).symm
  . dsimp only [completeMultipartite]
    rw [decide_eq_true hp]
    have hrne : Ne (rep (partOf n s u)) (rep (partOf n s v)) := fun heq =>
      hp (by rw [<- hrep_part (partOf n s u), <- hrep_part (partOf n s v), heq])
    have hadj := hg (rep (partOf n s u)) (rep (partOf n s v)) hrne
    dsimp only [completeMultipartite] at hadj
    rw [hrep_part, hrep_part, decide_eq_true hp] at hadj
    exact hadj

/-- Theorem 4.16 (Grout 2010, repaired proof): For every `n >= 1` and complete multipartite graph
`G_n = K_{s_0, ..., s_{n - 1}}` with `s_i > (n - 1)^2` for all `i`,
`mr(F_q, G_n) <= 3` iff `q >= n - 1`. -/
theorem theorem4_16_multipartite_iff {F : Type} (K : FinField F)
    {n : Nat} (hn : 1 <= n) (s : Fin n -> Nat)
    (hs : forall i : Fin n, (n - 1) ^ 2 < s i) :
    MinRankLe K.toFieldOps (completeMultipartite n s) 3 <-> n - 1 <= K.elems.length := by
  constructor
  . intro hmr
    by_cases hq : n - 1 <= K.elems.length
    . exact hq
    . exfalso
      have hq_lt : K.elems.length < n - 1 := by omega
      have hq2 := finField_card_ge_two K
      have hn2 : 2 <= n := by omega
      let G3 := reducedGraph K (matId K.toFieldOps 3) (isSymmetric_id K.toFieldOps 3)
      have hvc := g3_vertex_counts K (matId K.toFieldOps 3)
        (isSymmetric_id K.toFieldOps 3) (isInvertible_id K.toFieldOps 3)
      let (Exists.intro g' (And.intro hg'_nl hg'_adj)) :=
        theorem4_16_repaired_blowup_I2 K hn2 s hs hq_lt hmr
      have hex_in_part : forall i : Fin n, exists u : Fin (sumPartSizes n s), partOf n s u = i := by
        intro i
        have hlen := partOf_fiber_length n s i
        have hsi : 0 < s i := by have := hs i; omega
        cases hfilt : (List.finRange (sumPartSizes n s)).filter (fun v => decide (partOf n s v = i)) with
        | nil => rw [hfilt] at hlen; dsimp only [List.length_nil] at hlen; omega
        | cons u _ =>
            have hmem : Membership.mem
                ((List.finRange (sumPartSizes n s)).filter (fun v => decide (partOf n s v = i))) u := by
              rw [hfilt]; exact List.mem_cons_self
            exact Exists.intro u (of_decide_eq_true (List.mem_filter.mp hmem).2)
      let pick : Fin n -> Fin (projReps K 3).length :=
        fun i => g' (Classical.choose (hex_in_part i))
      have hpick_inj : forall i j : Fin n, pick i = pick j -> i = j := by
        intro i j heq
        by_cases hij : i = j
        . exact hij
        . exfalso
          let ui := Classical.choose (hex_in_part i)
          let uj := Classical.choose (hex_in_part j)
          have hui : partOf n s ui = i := Classical.choose_spec (hex_in_part i)
          have huj : partOf n s uj = j := Classical.choose_spec (hex_in_part j)
          have hne : Ne ui uj := fun h => hij (by rw [<- hui, <- huj, h])
          have hadj := hg'_adj ui uj hne
          dsimp only [completeMultipartite] at hadj
          rw [hui, huj, decide_eq_true hij] at hadj
          change g' ui = g' uj at heq
          rw [heq] at hadj
          have hnl : G3.adj (g' uj) (g' uj) = false := hg'_nl uj
          rw [hnl] at hadj; cases hadj
      let I2 := (List.finRange (projReps K 3).length).filter (fun w => !(G3.hasLoop w))
      have hnd := nodup_map_of_inj hpick_inj (List.nodup_finRange n)
      have hsub : forall w, Membership.mem ((List.finRange n).map pick) w -> Membership.mem I2 w := by
        intro w hw
        let (Exists.intro i (And.intro _ hi)) := List.mem_map.mp hw
        subst hi
        exact List.mem_filter.mpr (And.intro (List.mem_finRange _) (by rw [hg'_nl]; rfl))
      have hle := length_le_of_nodup_subset hnd hsub
      rw [List.length_map, List.length_finRange] at hle
      have hI2_len : I2.length = K.elems.length + 1 := hvc.2.1
      omega
  . intro hq
    exact theorem4_15_multipartite_upper K n s (by omega)

/-- Negative control for Theorem 4.16: the part-size lower bound `s_i > (n - 1)^2` is strictly
necessary. For `n = 4` and `s_i = 1`, `K_4 = completeMultipartite 4 (fun _ => 1)` satisfies
`mr(F_2, K_4) <= 1 <= 3` (via the all-ones rank-1 matrix `J_4`) even though `q = 2 < 4 - 1 = 3`. -/
theorem theorem4_16_needs_part_size_lower_bound :
    MinRankLe gf2.toFieldOps (completeMultipartite 4 (fun _ => 1)) 3 /\
    gf2.elems.length < 4 - 1 := by
  refine And.intro ?_ (by decide)
  let U : Mat (Fin 2) 1 (sumPartSizes 4 (fun _ => 1)) := fun _ _ => 1
  let M : Mat (Fin 2) (sumPartSizes 4 (fun _ => 1)) (sumPartSizes 4 (fun _ => 1)) :=
    matMul gf2.toFieldOps (matTranspose U) (matMul gf2.toFieldOps (matId gf2.toFieldOps 1) U)
  refine Exists.intro M (And.intro ?_
    (And.intro (isSymmetric_congr gf2.toFieldOps (isSymmetric_id gf2.toFieldOps 1) U) ?_))
  . exact Nat.le_trans (Nat.le_trans (matRank_congr_le gf2.toFieldOps _ U)
      (matRank_le_cols gf2.toFieldOps _)) (by omega)
  . intro u v huv
    revert u v huv
    decide

/-! ## Section 3: Unified Grout (2010) Finite-Field Minimum Rank Atlas -/

/-- Complete machine-checked atlas of Jason Grout (2010), *"The minimum rank problem over finite
fields"* (Sections 1-4, Theorems 2.2, 2.11, 3.13, 4.6, 4.7, 4.10, 4.11, 4.13, 4.15, 4.16,
Corollaries 2.4, 3.14-3.16, 4.9, 4.12, 4.14, Observation 4.8, and negative controls). -/
structure Grout10Atlas where
  sym_factor : forall {F : Type} (K : FieldOps F) {n : Nat} (A : Mat F n n),
    IsSymmetric A ->
    exists (B : Mat F (matRank K A) (matRank K A)) (U : Mat F (matRank K A) n),
      IsSymmetric B /\ IsInvertible K B /\ A = matMul K (matTranspose U) (matMul K B U)
  rank_le_iff : forall {F : Type} (K : FieldOps F) {n : Nat} (A : Mat F n n),
    IsSymmetric A -> forall k : Nat,
      matRank K A <= k <->
        exists (B : Mat F k k) (U : Mat F k n),
          IsSymmetric B /\ IsInvertible K B /\ A = matMul K (matTranspose U) (matMul K B U)
  fullHouse_sep :
    Not (MinRankLe gf2.toFieldOps fullHouseGraph 2) /\
    MinRankLe gf2.toFieldOps fullHouseGraph 3 /\
    (forall {F : Type} (K : FinField F), 3 <= K.elems.length -> MinRankLe K.toFieldOps fullHouseGraph 2)
  gf2_rank2 : forall {n : Nat} (G : FinGraph n),
    MinRankLe gf2.toFieldOps G 2 <-> IsBlowup G fig21AGraph \/ IsBlowup G fig21BGraph
  minRankLe_blowup : forall {F : Type} (K : FinField F) {n : Nat} (G : FinGraph n) (k : Nat),
    MinRankLe K.toFieldOps G k <->
      exists (B : Mat F k k) (hsym : IsSymmetric B),
        IsInvertible K.toFieldOps B /\
        IsBlowup G (LoopedGraph.union (reducedGraph K B hsym) LoopedGraph.k1)
  zeroDiag_fails_gf3 :
    exists (B C : Mat (Fin 3) 2 2),
      IsSymmetric B /\ (forall i : Fin 2, B i i = gf3.zero) /\ IsInvertible gf3.toFieldOps C /\
      Ne (matMul gf3.toFieldOps (matTranspose C) (matMul gf3.toFieldOps B C)
        (Fin.mk 0 (by omega)) (Fin.mk 0 (by omega))) gf3.zero
  main_classification : forall {F : Type} (K : FinField F) {n : Nat} (G : FinGraph n),
    (MinRankLe K.toFieldOps G 0 <->
      IsBlowup G (LoopedGraph.union (reducedGraph K (matId K.toFieldOps 0) (isSymmetric_id K.toFieldOps 0))
        LoopedGraph.k1)) /\
    (forall (k : Nat), k % 2 = 1 ->
      (MinRankLe K.toFieldOps G k <->
        IsBlowup G (LoopedGraph.union (reducedGraph K (matId K.toFieldOps k) (isSymmetric_id K.toFieldOps k))
          LoopedGraph.k1))) /\
    (IsCharTwo K.toFieldOps -> forall (m : Nat),
      (MinRankLe K.toFieldOps G (2 * m) <->
        IsBlowup G (LoopedGraph.union (reducedGraph K (matId K.toFieldOps (2 * m))
          (isSymmetric_id K.toFieldOps (2 * m))) LoopedGraph.k1) \/
        IsBlowup G (LoopedGraph.union (reducedGraph K (blockHMat K.toFieldOps m)
          (isSymmetric_blockHMat K.toFieldOps m)) LoopedGraph.k1))) /\
    (IsCharOdd K.toFieldOps -> forall (nu : F), Not (IsSquare K.toFieldOps nu) -> forall (m : Nat),
      (MinRankLe K.toFieldOps G (2 * m) <->
        IsBlowup G (LoopedGraph.union (reducedGraph K (matId K.toFieldOps (2 * m))
          (isSymmetric_id K.toFieldOps (2 * m))) LoopedGraph.k1) \/
        IsBlowup G (LoopedGraph.union (reducedGraph K (diagLast K.toFieldOps (2 * m) nu)
          (isSymmetric_diagLast K.toFieldOps (2 * m) nu)) LoopedGraph.k1)))
  cor3_14 : (f2r3Graph.loopedCount = 4 /\ f2r3Graph.nonloopedCount = 3) /\
    (forall {n : Nat} (G : FinGraph n),
      MinRankLe gf2.toFieldOps G 3 <-> IsBlowup G (LoopedGraph.union f2r3Graph LoopedGraph.k1))
  cor3_15 : ((projReps gf3 3).length = 13 /\ f3r3Graph.loopedCount = 9 /\ f3r3Graph.nonloopedCount = 4) /\
    (forall {n : Nat} (G : FinGraph n),
      MinRankLe gf3.toFieldOps G 3 <-> IsBlowup G (LoopedGraph.union f3r3Graph LoopedGraph.k1))
  cor3_16 : ((projReps gf2 4).length = 15 /\
      f2r4AGraph.loopedCount = 8 /\ f2r4AGraph.nonloopedCount = 7 /\
      f2r4BGraph.loopedCount = 0 /\ f2r4BGraph.nonloopedCount = 15 /\
      Not (Nonempty (LoopedGraphIso f2r4AGraph f2r4BGraph))) /\
    (forall {n : Nat} (G : FinGraph n),
      MinRankLe gf2.toFieldOps G 4 <->
        IsBlowup G (LoopedGraph.union f2r4AGraph LoopedGraph.k1) \/
        IsBlowup G (LoopedGraph.union f2r4BGraph LoopedGraph.k1))
  polarity_compl : forall {F : Type} (K : FinField F) {k : Nat}, 1 <= k ->
    forall (B : Mat F k k) (hsym : IsSymmetric B),
    reducedGraph K B hsym = (polarityGraph K B hsym).compl
  vertex_count : forall {F : Type} (K : FinField F) {k : Nat}, 1 <= k ->
    (projReps K k).length = (K.elems.length ^ k - 1) / (K.elems.length - 1)
  regular_degree : forall {F : Type} (K : FinField F) {k : Nat}, 1 <= k ->
    forall (B : Mat F k k) (hsym : IsSymmetric B), IsInvertible K.toFieldOps B ->
    forall v : Fin (projReps K k).length, (reducedGraph K B hsym).deg v = K.elems.length ^ (k - 1)
  char2_abs_count : forall {F : Type} (K : FinField F), IsCharTwo K.toFieldOps ->
    (forall k : Nat, 1 <= k ->
      (reducedGraph K (matId K.toFieldOps k) (isSymmetric_id K.toFieldOps k)).nonloopedCount =
        (K.elems.length ^ (k - 1) - 1) / (K.elems.length - 1)) /\
    (forall m : Nat, 1 <= m ->
      (reducedGraph K (blockHMat K.toFieldOps m) (isSymmetric_blockHMat K.toFieldOps m)).nonloopedCount =
        (projReps K (2 * m)).length)
  odd_nonlooped_count : forall {F : Type} (K : FinField F), IsCharOdd K.toFieldOps ->
    forall {nu : F}, Not (IsSquare K.toFieldOps nu) ->
    let q := K.elems.length
    (forall m : Nat, 1 <= m ->
      let gId := reducedGraph K (matId K.toFieldOps (2 * m)) (isSymmetric_id K.toFieldOps (2 * m))
      let gNu := reducedGraph K (diagLast K.toFieldOps (2 * m) nu) (isSymmetric_diagLast K.toFieldOps (2 * m) nu)
      (gId.nonloopedCount = ((q ^ m - 1) * (q ^ (m - 1) + 1)) / (q - 1) /\
       gNu.nonloopedCount = ((q ^ m + 1) * (q ^ (m - 1) - 1)) / (q - 1)) \/
      (gId.nonloopedCount = ((q ^ m + 1) * (q ^ (m - 1) - 1)) / (q - 1) /\
       gNu.nonloopedCount = ((q ^ m - 1) * (q ^ (m - 1) + 1)) / (q - 1))) /\
    (forall m : Nat,
      (reducedGraph K (matId K.toFieldOps (2 * m + 1)) (isSymmetric_id K.toFieldOps (2 * m + 1))).nonloopedCount =
        (q ^ (2 * m) - 1) / (q - 1))
  g3_clique : forall {F : Type} (K : FinField F) (B : Mat F 3 3) (hsym : IsSymmetric B),
    IsInvertible K.toFieldOps B ->
    forall {u v : Fin (projReps K 3).length}, Ne u v ->
      (reducedGraph K B hsym).hasLoop u = false ->
      (reducedGraph K B hsym).hasLoop v = false ->
      (reducedGraph K B hsym).adj u v = true
  g3_neighbors : forall {F : Type} (K : FinField F) (B : Mat F 3 3) (hsym : IsSymmetric B),
    IsInvertible K.toFieldOps B ->
    forall v : Fin (projReps K 3).length, (reducedGraph K B hsym).hasLoop v = false ->
      let G := reducedGraph K B hsym
      let q := K.elems.length
      ((List.finRange (projReps K 3).length).filter (fun u => G.adj v u && !(G.hasLoop u))).length = q /\
      ((List.finRange (projReps K 3).length).filter (fun u => G.adj v u && G.hasLoop u)).length = q ^ 2 - q
  multipartite_upper : forall {F : Type} (K : FinField F) (n : Nat) (s : Fin n -> Nat),
    n <= K.elems.length + 1 -> MinRankLe K.toFieldOps (completeMultipartite n s) 3
  multipartite_iff : forall {F : Type} (K : FinField F) {n : Nat}, 1 <= n ->
    forall s : Fin n -> Nat, (forall i : Fin n, (n - 1) ^ 2 < s i) ->
      (MinRankLe K.toFieldOps (completeMultipartite n s) 3 <-> n - 1 <= K.elems.length)
  multipartite_lb_needed :
    MinRankLe gf2.toFieldOps (completeMultipartite 4 (fun _ => 1)) 3 /\ gf2.elems.length < 4 - 1

/-- Canonical proved instance of `Grout10Atlas`. -/
theorem grout10Atlas : Grout10Atlas where
  sym_factor := by
    intro F K n A hsym
    let (Exists.intro rm (Exists.intro U (And.intro _ (And.intro hBsym (And.intro hBinv hEq))))) :=
      lemma2_3_sym_factor K A hsym
    exact Exists.intro (submatrix A rm rm) (Exists.intro U (And.intro hBsym (And.intro hBinv hEq)))
  rank_le_iff := by intro F K n A hsym k; exact corollary2_4_rank_le_iff K A hsym k
  fullHouse_sep :=
    And.intro fullHouse_minRank_ge_three_gf2
      (And.intro fullHouse_minRank_le_three_gf2 (fun K hq => fullHouse_minRank_le_two_of_card_ge_three K hq))
  gf2_rank2 := by intro n G; exact theorem2_2_gf2.2.2.2 G
  minRankLe_blowup := by intro F K n G k; exact theorem2_11_minRankLe_iff K G k
  zeroDiag_fails_gf3 := by
    let (And.intro hsym (And.intro hdiag (And.intro (Exists.intro C (And.intro hC hEq)) hnz))) :=
      lemma3_5_fails_gf3
    refine Exists.intro (blockH gf3.toFieldOps) (Exists.intro C
      (And.intro hsym (And.intro hdiag (And.intro hC ?_))))
    rw [<- hEq]; exact hnz
  main_classification := by intro F K n G; exact theorem3_13_summary K G
  cor3_14 := corollary3_14_f2r3
  cor3_15 := corollary3_15_f3r3
  cor3_16 := corollary3_16_f2r4
  polarity_compl := by intro F K k hk B hsym; exact (theorem4_6_complement_polarity_graph K hk B hsym).1
  vertex_count := by intro F K k hk; exact (theorem4_7_vertex_count K hk).2
  regular_degree := by intro F K k hk B hsym hinv v; exact (corollary4_9_regular_degree K hk B hsym hinv v).1
  char2_abs_count := by
    intro F K h2
    exact And.intro (fun k hk => ((theorem4_10_char2_nonlooped_count K h2).1 k hk).2)
      (fun m hm => ((theorem4_10_char2_nonlooped_count K h2).2 m hm).1)
  odd_nonlooped_count := by intro F K hodd nu hnu; exact corollary4_12_odd_nonlooped_count K hodd hnu
  g3_clique := by intro F K B hsym hinv u v hne hu hv; exact theorem4_13_g3_nonlooped_clique K B hsym hinv hne hu hv
  g3_neighbors := by intro F K B hsym hinv v hv; exact corollary4_14_g3_nonlooped_neighbors K B hsym hinv v hv
  multipartite_upper := by intro F K n s hq; exact theorem4_15_multipartite_upper K n s hq
  multipartite_iff := by intro F K n hn s hs; exact theorem4_16_multipartite_iff K hn s hs
  multipartite_lb_needed := theorem4_16_needs_part_size_lower_bound

/-- Computable sanity check verifying `fullHouseGraph`, `fig21AGraph`, `fig21BGraph`, `f2r3Graph`,
and `GF4` order directly by kernel reduction. -/
theorem grout10_computable_sanity :
    fullHouseGraph.adj (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega)) = true /\
    fullHouseGraph.adj (Fin.mk 0 (by omega)) (Fin.mk 3 (by omega)) = false /\
    fig21AGraph.loopedCount = 2 /\
    fig21BGraph.loopedCount = 0 /\
    f2r3Graph.loopedCount = 4 /\
    f2r3Graph.nonloopedCount = 3 /\
    GF4.elems.length = 4 := by
  decide

end PNP.Grout10
