/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DingK06MinimalRankBoundsTheorem

/-!
# Ding & Kotlov (2006) Minimal Rank over Finite Fields -- Master Atlas

Pure Core Lean 4 atlas (`0` external libraries) unifying all results of Guoli Ding and Andrei
Kotlov, *"On minimal rank over finite fields"* (*Electronic Journal of Linear Algebra*, Vol. 15,
pp. 210-214, July 2006, `doi:10.13001/1081-3810.1231`), anchored on `PNP.DingK06FiniteFieldRankCore`
and `PNP.DingK06MinimalRankBoundsTheorem`:

1. **Concrete Finite-Field Witnesses (`Section 1`):**
   - Verified arithmetic, characteristic, `EntryBound`, `DuplicationClosed` (`(*)`), and
     `HereditaryClass` properties of `gf2` (`GF(2)`), `gf3` (`GF(3)`), and `GF4` (`GF(4)`), plus
     explicit specializations of `thm2_5_finite_field`, `thm3_1_finite_field`, and
     `thm3_2_finite_field`.
2. **Graph Rank & Criticality Witnesses (`Section 2`):**
   - Exact minimal-rank and `k`-criticality witnesses for `K_2` (`k = 0`), `P_3` and `K_2 \cup K_2`
     (`k = 1`, with `K_2 \cup K_2` saturating `Theorem 3.1`'s `n <= 4` bound), and `P_4` (`k = 2`),
     proved over arbitrary `FieldOps F` as well as `gf2`, `gf3`, and `GF4`.
3. **Boundary Guards, Falsifications, & Field Separations (`Section 3`):**
   - Zero-diagonal clique-twin failure vs. nonzero-diagonal extension (`matCliqueZeroDiag`,
     `clique_twin_dup_fails_of_diag_zero`, `clique_twin_dup_represents`) and `Remark 4.1`
     characteristic divisibility over `GF(2)`, `GF(4)`, and `GF(3)`.
   - Division-free `(ddagger)` boundary instantiations (`thm3_2_dagger_bound` at `t = 1, 2`),
     mixed `c = 1` `{0},{1}` control (`P_3` at `k = 1`), non-`(*)` counterexample family
     `K_a \cup \overline{K_{N-a}}` (`1 <= a <= N`), and `GF(2)` vs. `GF(q)` separations.
4. **Unified Synthesis (`Section 4`):**
   - `DingK06PaperBundle` and `dingK06_master_atlas` bundling all Section 1-4 theorems, witnesses,
     and boundary controls.
-/

set_option autoImplicit false

namespace PNP.DingK06

open PNP.Hughes06

/-! ## Section 1: Concrete Finite-Field Witnesses (`GF(2)`, `GF(3)`, `GF(4)`) -/

private theorem fixedField_entryBound_of_finField {F : Type} (K : FinField F) (k : Nat) :
    EntryBound K.elems.length (fixedFieldClass K.toFieldOps k) :=
  fun _ _ (Exists.intro M0 (Exists.intro _ (And.intro _ he))) => by
    rw [he]; exact distinctEntries_length_le_finField K M0

private theorem fixedField_rankBound_of_finField {F : Type} (K : FinField F) (k : Nat) :
    forall n e, fixedFieldClass K.toFieldOps k n e -> matRank e.inst e.M <= k :=
  fun _ _ (Exists.intro _ (Exists.intro _ (And.intro hrk he))) => by rw [he]; exact hrk

/-- Witness properties of `gf2` (`GF(2)`): order `2`, characteristic `2`, multiplicative identity,
and `EntryBound 2` / `DuplicationClosed` / `HereditaryClass` for `fixedFieldClass gf2.toFieldOps k`. -/
theorem gf2_witness_props (k : Nat) :
    gf2.elems.length = 2 /\ Ne gf2.zero gf2.one /\
    natCastField gf2.toFieldOps 2 = gf2.zero /\
    gf2.add gf2.one gf2.one = gf2.zero /\ gf2.mul gf2.one gf2.one = gf2.one /\
    EntryBound 2 (fixedFieldClass gf2.toFieldOps k) /\
    DuplicationClosed (fixedFieldClass gf2.toFieldOps k) /\
    HereditaryClass (fixedFieldClass gf2.toFieldOps k) := by
  refine And.intro (by decide) (And.intro gf2.zero_ne_one (And.intro (by decide)
    (And.intro (by decide) (And.intro (by decide)
      (And.intro ?_ (And.intro (fixedFieldClass_duplicationClosed gf2.toFieldOps k)
        (fixedFieldClass_hereditary gf2.toFieldOps k)))))))
  simpa [show gf2.elems.length = 2 from by decide] using fixedField_entryBound_of_finField gf2 k

/-- Witness properties of `gf3` (`GF(3)`): order `3`, characteristic `3` (`natCastField 2 != 0`),
self-inverse element `2`, and `EntryBound 3` / `DuplicationClosed` / `HereditaryClass`. -/
theorem gf3_witness_props (k : Nat) :
    gf3.elems.length = 3 /\ Ne gf3.zero gf3.one /\
    natCastField gf3.toFieldOps 3 = gf3.zero /\
    Ne (natCastField gf3.toFieldOps 2) gf3.zero /\
    gf3.mul (Fin.mk 2 (by decide)) (Fin.mk 2 (by decide)) = gf3.one /\
    EntryBound 3 (fixedFieldClass gf3.toFieldOps k) /\
    DuplicationClosed (fixedFieldClass gf3.toFieldOps k) /\
    HereditaryClass (fixedFieldClass gf3.toFieldOps k) := by
  refine And.intro (by decide) (And.intro gf3.zero_ne_one (And.intro (by decide)
    (And.intro (by decide) (And.intro (by decide)
      (And.intro ?_ (And.intro (fixedFieldClass_duplicationClosed gf3.toFieldOps k)
        (fixedFieldClass_hereditary gf3.toFieldOps k)))))))
  simpa [show gf3.elems.length = 3 from by decide] using fixedField_entryBound_of_finField gf3 k

/-- Witness properties of `GF4` (`GF(4) = F_2[x] / (x^2 + x + 1)`): order `4`, characteristic `2`,
irreducible polynomial arithmetic on `x = 2` and `x + 1 = 3`, and class closures. -/
theorem gf4_witness_props (k : Nat) :
    GF4.elems.length = 4 /\ Ne GF4.zero GF4.one /\
    natCastField GF4.toFieldOps 2 = GF4.zero /\
    GF4.add (Fin.mk 2 (by decide)) (Fin.mk 3 (by decide)) = GF4.one /\
    GF4.mul (Fin.mk 2 (by decide)) (Fin.mk 2 (by decide)) = Fin.mk 3 (by decide) /\
    GF4.mul (Fin.mk 2 (by decide)) (Fin.mk 3 (by decide)) = GF4.one /\
    EntryBound 4 (fixedFieldClass GF4.toFieldOps k) /\
    DuplicationClosed (fixedFieldClass GF4.toFieldOps k) /\
    HereditaryClass (fixedFieldClass GF4.toFieldOps k) := by
  refine And.intro (by decide) (And.intro GF4.zero_ne_one (And.intro (by decide)
    (And.intro (by decide) (And.intro (by decide) (And.intro (by decide)
      (And.intro ?_ (And.intro (fixedFieldClass_duplicationClosed GF4.toFieldOps k)
        (fixedFieldClass_hereditary GF4.toFieldOps k))))))))
  simpa [show GF4.elems.length = 4 from by decide] using fixedField_entryBound_of_finField GF4 k

/-- Specializations of `Theorem 2.5`, `Theorem 3.1`, and `Theorem 3.2` to `gf2`, `gf3`, and `GF4`. -/
theorem dingK06_finite_field_specializations (k : Nat) :
    ((exists N : Nat, forall (n : Nat) (G : FinGraph n),
        InGraphClass (fixedFieldClass gf2.toFieldOps k) G <->
          forall (m : Nat) (H : FinGraph m),
            IsKCritical (fixedFieldClass gf2.toFieldOps k) H -> m <= N -> Not (HasInducedSubgraph G H)) /\
      (forall {n : Nat} {G : FinGraph n}, IsKCritical (fixedFieldClass gf2.toFieldOps k) G ->
        4 * n <= (2 ^ k + 2) ^ 2 /\ n <= 6 * 2 ^ k)) /\
    ((exists N : Nat, forall (n : Nat) (G : FinGraph n),
        InGraphClass (fixedFieldClass gf3.toFieldOps k) G <->
          forall (m : Nat) (H : FinGraph m),
            IsKCritical (fixedFieldClass gf3.toFieldOps k) H -> m <= N -> Not (HasInducedSubgraph G H)) /\
      (forall {n : Nat} {G : FinGraph n}, IsKCritical (fixedFieldClass gf3.toFieldOps k) G ->
        4 * n <= (3 ^ k + 2) ^ 2 /\ n <= 6 * (2 ^ k + 2 ^ (2 * k)))) /\
    ((exists N : Nat, forall (n : Nat) (G : FinGraph n),
        InGraphClass (fixedFieldClass GF4.toFieldOps k) G <->
          forall (m : Nat) (H : FinGraph m),
            IsKCritical (fixedFieldClass GF4.toFieldOps k) H -> m <= N -> Not (HasInducedSubgraph G H)) /\
      (forall {n : Nat} {G : FinGraph n}, IsKCritical (fixedFieldClass GF4.toFieldOps k) G ->
        4 * n <= (4 ^ k + 2) ^ 2 /\ n <= 6 * (2 ^ k + 3 ^ (2 * k)))) := by
  refine And.intro (And.intro (thm2_5_finite_field gf2 k) (fun h => ?_))
    (And.intro (And.intro (thm2_5_finite_field gf3 k) (fun h => ?_))
      (And.intro (thm2_5_finite_field GF4 k) (fun h => ?_)))
  . have h1 := thm3_1_finite_field gf2 k h
    have h2 := (thm3_2_finite_field gf2 k h).2 (by decide)
    rw [show gf2.elems.length = 2 from by decide] at h1
    exact And.intro h1 h2
  . have h1 := thm3_1_finite_field gf3 k h
    have h2 := (thm3_2_finite_field gf3 k h).1
    rw [show gf3.elems.length = 3 from by decide] at h1 h2
    exact And.intro h1 (by simpa using h2)
  . have h1 := thm3_1_finite_field GF4 k h
    have h2 := (thm3_2_finite_field GF4 k h).1
    rw [show GF4.elems.length = 4 from by decide] at h1 h2
    exact And.intro h1 (by simpa using h2)


/-! ## Section 2: Graph Minimal-Rank and `k`-Criticality Witnesses -/

/-- Complete graph `K_3` on 3 vertices. -/
def graphK3 : FinGraph 3 where
  adj i j := decide (Ne i j)
  symm i j := by
    by_cases hij : i = j
    . subst hij; simp
    . have hji : Ne j i := Ne.symm hij
      simp [hij, hji]
  loopless i := by simp

/-- Path graph `P_4` on 4 vertices (`0 - 1 - 2 - 3`). -/
def graphP4 : FinGraph 4 where
  adj i j := decide ((i.val = 0 /\ j.val = 1) \/ (i.val = 1 /\ j.val = 0) \/
    (i.val = 1 /\ j.val = 2) \/ (i.val = 2 /\ j.val = 1) \/
    (i.val = 2 /\ j.val = 3) \/ (i.val = 3 /\ j.val = 2))
  symm := by decide
  loopless := by decide

/-- Symmetric all-zeros `n x n` matrix over `(F, K)`. -/
def matZero {F : Type} (K : FieldOps F) (n : Nat) : Mat F n n :=
  fun _ _ => K.zero

/-- Symmetric all-ones `n x n` matrix over `(F, K)`. -/
def matAllOne {F : Type} (K : FieldOps F) (n : Nat) : Mat F n n :=
  fun _ _ => K.one

/-- `matZero K n` is symmetric and has `matRank <= 0`. -/
theorem matZero_spec {F : Type} (K : FieldOps F) (n : Nat) :
    IsSymmetric (matZero K n) /\ matRank K (matZero K n) <= 0 := by
  refine And.intro (fun _ _ => rfl) ?_
  have hspan : forall j : Fin n, InSpan K [] (colVec (matZero K n) j) := fun j => by
    have hz : colVec (matZero K n) j = vecZero K n := rfl
    rw [hz]; exact InSpan.nil
  exact matRank_le_spanning_length K (matZero K n) [] hspan

/-- `matAllOne K n` is symmetric and has `matRank <= 1`. -/
theorem matAllOne_spec {F : Type} (K : FieldOps F) (n : Nat) :
    IsSymmetric (matAllOne K n) /\ matRank K (matAllOne K n) <= 1 := by
  refine And.intro (fun _ _ => rfl) ?_
  cases n with
  | zero =>
      have hspan : forall j : Fin 0, InSpan K [] (colVec (matAllOne K 0) j) := fun j => Fin.elim0 j
      exact Nat.le_trans (matRank_le_spanning_length K (matAllOne K 0) [] hspan) (Nat.le_succ 0)
  | succ m =>
      let c0 := colVec (matAllOne K (m + 1)) (Fin.mk 0 (Nat.succ_pos m))
      have hspan : forall j : Fin (m + 1), InSpan K [c0] (colVec (matAllOne K (m + 1)) j) := fun j => by
        have hcol : colVec (matAllOne K (m + 1)) j = c0 := rfl
        rw [hcol]; exact inSpan_of_mem K List.mem_cons_self
      simpa using matRank_le_spanning_length K (matAllOne K (m + 1)) [c0] hspan

/-- Symmetric rank-`<= 2` matrix representing `graphP3` over any field `(F, K)`. -/
def matP3Rep {F : Type} (K : FieldOps F) : Mat F 3 3 :=
  fun i j => if (i.val + j.val) % 2 == 1 then K.one else K.zero

/-- `matP3Rep K` represents `graphP3` with `matRank <= 2` over any field `(F, K)`. -/
theorem matP3Rep_spec {F : Type} (K : FieldOps F) :
    Represents K (matP3Rep K) graphP3 /\ matRank K (matP3Rep K) <= 2 := by
  have hsym : IsSymmetric (matP3Rep K) := fun i j => by
    dsimp only [matP3Rep]; rw [Nat.add_comm]
  have hrep : Represents K (matP3Rep K) graphP3 := by
    refine And.intro hsym (fun i j hij => ?_)
    cases i with | mk iv hi => cases j with | mk jv hj =>
    dsimp only [matP3Rep, graphP3]
    match iv, jv with
    | 0, 0 | 1, 1 | 2, 2 => exact False.elim (hij rfl)
    | 0, 1 | 1, 0 | 1, 2 | 2, 1 => simp [K.zero_ne_one.symm]
    | 0, 2 | 2, 0 => simp
    | _ + 3, _ | _, _ + 3 => omega
  have hspan : forall j : Fin 3,
      InSpan K [colVec (matP3Rep K) 0, colVec (matP3Rep K) 1] (colVec (matP3Rep K) j) := fun j => by
    cases j with | mk jv hj =>
    match jv with
    | 0 => exact inSpan_of_mem K List.mem_cons_self
    | 1 => exact inSpan_of_mem K (List.mem_cons_of_mem _ List.mem_cons_self)
    | 2 =>
        have hc2 : colVec (matP3Rep K) (Fin.mk 2 hj) = colVec (matP3Rep K) 0 := funext fun i => by
          cases i with | mk iv hi => match iv with | 0 | 1 | 2 => simp [colVec, matP3Rep] | _ + 3 => omega
        rw [hc2]; exact inSpan_of_mem K List.mem_cons_self
    | _ + 3 => omega
  have hrk : matRank K (matP3Rep K) <= 2 := by
    simpa using matRank_le_spanning_length K (matP3Rep K)
      [colVec (matP3Rep K) 0, colVec (matP3Rep K) 1] hspan
  exact And.intro hrep hrk

/-- Symmetric block-diagonal rank-`<= 2` matrix representing `graphK2DisjK2` over any field `(F, K)`. -/
def matK2DisjK2Rep {F : Type} (K : FieldOps F) : Mat F 4 4 :=
  fun i j => if (i.val < 2 && j.val < 2) || (2 <= i.val && 2 <= j.val) then K.one else K.zero

/-- `matK2DisjK2Rep K` represents `graphK2DisjK2` with `matRank <= 2` over any field `(F, K)`. -/
theorem matK2DisjK2Rep_spec {F : Type} (K : FieldOps F) :
    Represents K (matK2DisjK2Rep K) graphK2DisjK2 /\ matRank K (matK2DisjK2Rep K) <= 2 := by
  have hsym : IsSymmetric (matK2DisjK2Rep K) := fun i j => by
    dsimp only [matK2DisjK2Rep]
    rw [Bool.and_comm (decide (i.val < 2)), Bool.and_comm (decide (2 <= i.val))]
  have hrep : Represents K (matK2DisjK2Rep K) graphK2DisjK2 := by
    refine And.intro hsym (fun i j hij => ?_)
    cases i with | mk iv hi => cases j with | mk jv hj =>
    dsimp only [matK2DisjK2Rep, graphK2DisjK2]
    match iv, jv with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact False.elim (hij rfl)
    | 0, 1 | 1, 0 | 2, 3 | 3, 2 => simp [K.zero_ne_one.symm]
    | 0, 2 | 0, 3 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 3, 0 | 3, 1 => simp
    | _ + 4, _ | _, _ + 4 => omega
  have hspan : forall j : Fin 4,
      InSpan K [colVec (matK2DisjK2Rep K) 0, colVec (matK2DisjK2Rep K) 2]
        (colVec (matK2DisjK2Rep K) j) := fun j => by
    cases j with | mk jv hj =>
    match jv with
    | 0 => exact inSpan_of_mem K List.mem_cons_self
    | 1 =>
        have hc : colVec (matK2DisjK2Rep K) (Fin.mk 1 hj) = colVec (matK2DisjK2Rep K) 0 := funext fun i => by
          cases i with | mk iv hi => match iv with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega
        rw [hc]; exact inSpan_of_mem K List.mem_cons_self
    | 2 => exact inSpan_of_mem K (List.mem_cons_of_mem _ List.mem_cons_self)
    | 3 =>
        have hc : colVec (matK2DisjK2Rep K) (Fin.mk 3 hj) = colVec (matK2DisjK2Rep K) 2 := funext fun i => by
          cases i with | mk iv hi => match iv with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega
        rw [hc]; exact inSpan_of_mem K (List.mem_cons_of_mem _ List.mem_cons_self)
    | _ + 4 => omega
  have hrk : matRank K (matK2DisjK2Rep K) <= 2 := by
    simpa using matRank_le_spanning_length K (matK2DisjK2Rep K)
      [colVec (matK2DisjK2Rep K) 0, colVec (matK2DisjK2Rep K) 2] hspan
  exact And.intro hrep hrk

/-- Symmetric rank-`<= 3` matrix representing `graphP4` over any field `(F, K)`. -/
def matP4Rep {F : Type} (K : FieldOps F) : Mat F 4 4 :=
  fun i j =>
    if (i.val <= 1 && j.val <= 1) || (i.val == 1 && j.val == 2) || (i.val == 2 && j.val == 1) ||
       (i.val == 2 && j.val == 3) || (i.val == 3 && j.val == 2) then K.one else K.zero

private theorem inSpan_nil_zero {F : Type} (K : FieldOps F) {m : Nat} {v : Fin m -> F}
    (h : InSpan K [] v) : v = vecZero K m := by
  cases h; rfl

/-- `graphP4` cannot be represented with rank `<= 2` over any field `(F, K)`. -/
theorem not_minRankLe_two_graphP4 {F : Type} (K : FieldOps F) :
    Not (MinRankLe K graphP4 2) := by
  intro (Exists.intro M (And.intro hrk hrep))
  have h10 : Ne (M 1 0) K.zero := (represents_adj_true_iff hrep (by decide)).mpr (by decide)
  have h21 : Ne (M 2 1) K.zero := (represents_adj_true_iff hrep (by decide)).mpr (by decide)
  have h32 : Ne (M 3 2) K.zero := (represents_adj_true_iff hrep (by decide)).mpr (by decide)
  have h20 : M 2 0 = K.zero := (hrep.2 2 0 (by decide)).mpr (by decide)
  have h30 : M 3 0 = K.zero := (hrep.2 3 0 (by decide)).mpr (by decide)
  have h31 : M 3 1 = K.zero := (hrep.2 3 1 (by decide)).mpr (by decide)
  have hli0 : LinIndep K [colVec M 0] := LinIndep.cons _ [] (fun hsp =>
    h10 (congrFun (inSpan_nil_zero K hsp) 1)) LinIndep.nil
  have hli10 : LinIndep K [colVec M 1, colVec M 0] := by
    refine LinIndep.cons _ _ (fun hsp => ?_) hli0
    let (Exists.intro a (Exists.intro r (And.intro hr heq))) := (inSpan_cons_iff K _ _ _).mp hsp
    cases hr
    have h2 := congrFun heq 2
    dsimp only [vecAdd, vecScale, vecZero, colVec] at h2
    rw [h20, K.mul_zero, K.zero_add] at h2
    exact h21 h2
  have hli210 : LinIndep K [colVec M 2, colVec M 1, colVec M 0] := by
    refine LinIndep.cons _ _ (fun hsp => ?_) hli10
    let (Exists.intro a (Exists.intro r (And.intro hr heq))) := (inSpan_cons_iff K _ _ _).mp hsp
    let (Exists.intro b (Exists.intro r' (And.intro hr' heq'))) := (inSpan_cons_iff K _ _ _).mp hr
    cases hr'
    have h3 := congrFun heq 3
    have h3' := congrFun heq' 3
    dsimp only [vecAdd, vecScale, vecZero, colVec] at h3 h3'
    rw [h30, K.mul_zero, K.zero_add] at h3'
    rw [h3', h31, K.mul_zero, K.add_zero] at h3
    exact h32 h3
  have hle3 : 3 <= matRank K M := by
    simpa using linIndep_cols_length_le_matRank K M [2, 1, 0] (by simpa using hli210)
  omega

/-- `matP4Rep K` represents `graphP4` with `matRank <= 3`, so `graphP4` has exact minimal rank `3`
over every field `(F, K)`. -/
theorem matP4Rep_spec {F : Type} (K : FieldOps F) :
    Represents K (matP4Rep K) graphP4 /\ matRank K (matP4Rep K) <= 3 := by
  have hsym : IsSymmetric (matP4Rep K) := fun i j => by
    cases i with | mk iv hi => cases j with | mk jv hj =>
    dsimp only [matP4Rep]
    match iv, jv with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3
    | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 0, 3 | 3, 0
    | 1, 2 | 2, 1 | 1, 3 | 3, 1 | 2, 3 | 3, 2 => rfl
    | _ + 4, _ | _, _ + 4 => omega
  have hrep : Represents K (matP4Rep K) graphP4 := by
    refine And.intro hsym (fun i j hij => ?_)
    cases i with | mk iv hi => cases j with | mk jv hj =>
    dsimp only [matP4Rep, graphP4]
    match iv, jv with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact False.elim (hij rfl)
    | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 => simp [K.zero_ne_one.symm]
    | 0, 2 | 2, 0 | 0, 3 | 3, 0 | 1, 3 | 3, 1 => simp
    | _ + 4, _ | _, _ + 4 => omega
  have hc1 : colVec (matP4Rep K) 1 = vecAdd K (colVec (matP4Rep K) 0) (colVec (matP4Rep K) 3) := by
    funext i
    cases i with | mk iv hi =>
    dsimp only [colVec, vecAdd, matP4Rep]
    match iv with
    | 0 => exact (K.add_zero K.one).symm
    | 1 => exact (K.add_zero K.one).symm
    | 2 => exact (K.zero_add K.one).symm
    | 3 => exact (K.add_zero K.zero).symm
    | _ + 4 => omega
  have hspan : forall j : Fin 4,
      InSpan K [colVec (matP4Rep K) 0, colVec (matP4Rep K) 2, colVec (matP4Rep K) 3]
        (colVec (matP4Rep K) j) := fun j => by
    cases j with | mk jv hj =>
    match jv with
    | 0 => exact inSpan_of_mem K List.mem_cons_self
    | 1 =>
        change InSpan K _ (colVec (matP4Rep K) 1)
        rw [hc1]
        exact inSpan_add K (inSpan_of_mem K List.mem_cons_self)
          (inSpan_of_mem K (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    | 2 => exact inSpan_of_mem K (List.mem_cons_of_mem _ List.mem_cons_self)
    | 3 => exact inSpan_of_mem K (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    | _ + 4 => omega
  have hrk : matRank K (matP4Rep K) <= 3 := by
    simpa using matRank_le_spanning_length K (matP4Rep K)
      [colVec (matP4Rep K) 0, colVec (matP4Rep K) 2, colVec (matP4Rep K) 3] hspan
  exact And.intro hrep hrk

private def finGraphIsoId {n : Nat} (G : FinGraph n) : FinGraphIso G G where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_adj _ _ := rfl

private theorem inGraphClass_of_rep {F : Type} (K : FieldOps F) (k : Nat) {n : Nat}
    (G : FinGraph n) (M : Mat F n n) (hrep : Represents K M G) (hrk : matRank K M <= k) :
    InGraphClass (fixedFieldClass K k) G :=
  (inGraphClass_fixedField_iff K k G).mpr
    (Exists.intro G (And.intro (Nonempty.intro (finGraphIsoId G)) (Exists.intro M (And.intro hrk hrep))))

private theorem finGraph_le_one_in_fixedField {F : Type} (K : FieldOps F) (k : Nat)
    {m : Nat} (hm : m <= 1) (H : FinGraph m) : InGraphClass (fixedFieldClass K k) H := by
  have hrep : Represents K (matZero K m) H := by
    refine And.intro (fun _ _ => rfl) (fun i j hij => False.elim (hij (Fin.ext (by omega))))
  exact inGraphClass_of_rep K k H (matZero K m) hrep (Nat.le_trans (matZero_spec K m).2 (Nat.zero_le k))

private theorem finGraph_two_in_fixedField_one {F : Type} (K : FieldOps F) {k : Nat} (hk : 1 <= k)
    (H : FinGraph 2) : InGraphClass (fixedFieldClass K k) H := by
  cases hadj : H.adj 0 1 with
  | true =>
      have hrep : Represents K (matAllOne K 2) H := by
        refine And.intro (fun _ _ => rfl) (fun i j hij => ?_)
        cases i with | mk iv hi => cases j with | mk jv hj =>
        dsimp only [matAllOne]
        match iv, jv with
        | 0, 0 | 1, 1 => exact False.elim (hij rfl)
        | 0, 1 => simp [K.zero_ne_one.symm, hadj]
        | 1, 0 => simp [K.zero_ne_one.symm, H.symm, hadj]
        | _ + 2, _ | _, _ + 2 => omega
      exact inGraphClass_of_rep K k H (matAllOne K 2) hrep (Nat.le_trans (matAllOne_spec K 2).2 hk)
  | false =>
      have hrep : Represents K (matZero K 2) H := by
        refine And.intro (fun _ _ => rfl) (fun i j hij => ?_)
        cases i with | mk iv hi => cases j with | mk jv hj =>
        dsimp only [matZero]
        match iv, jv with
        | 0, 0 | 1, 1 => exact False.elim (hij rfl)
        | 0, 1 => simp [hadj]
        | 1, 0 => simp [H.symm, hadj]
        | _ + 2, _ | _, _ + 2 => omega
      exact inGraphClass_of_rep K k H (matZero K 2) hrep (Nat.le_trans (matZero_spec K 2).2 (Nat.zero_le k))

private theorem finGraph_three_of_nonadj {F : Type} (K : FieldOps F) (H : FinGraph 3)
    (a b c : Fin 3) (hab : Ne a b) (hac : Ne a c) (hbc : Ne b c) (hnadj : H.adj a b = false) :
    InGraphClass (fixedFieldClass K 2) H := by
  have hc : forall x y : Fin 3, Ne x y -> Ne x c -> Ne y c -> H.adj x y = false := fun x y hxy hx hy => by
    have hxc : Ne x.val c.val := fun e => hx (Fin.ext e)
    have hyc : Ne y.val c.val := fun e => hy (Fin.ext e)
    have hab_v : Ne a.val b.val := fun e => hab (Fin.ext e)
    have hac_v : Ne a.val c.val := fun e => hac (Fin.ext e)
    have hbc_v : Ne b.val c.val := fun e => hbc (Fin.ext e)
    have h1 : x = a \/ x = b := by
      by_cases hxa : x.val = a.val
      . exact Or.inl (Fin.ext hxa)
      . exact Or.inr (Fin.ext (by
          have : x.val < 3 := x.isLt; have : a.val < 3 := a.isLt
          have : b.val < 3 := b.isLt; have : c.val < 3 := c.isLt
          omega))
    have h2 : y = a \/ y = b := by
      by_cases hya : y.val = a.val
      . exact Or.inl (Fin.ext hya)
      . exact Or.inr (Fin.ext (by
          have : y.val < 3 := y.isLt; have : a.val < 3 := a.isLt
          have : b.val < 3 := b.isLt; have : c.val < 3 := c.isLt
          omega))
    cases h1 with
    | inl hxa => cases h2 with
      | inl hya => exact False.elim (hxy (hxa.trans hya.symm))
      | inr hyb => subst hxa; subst hyb; exact hnadj
    | inr hxb => cases h2 with
      | inl hya => subst hxb; subst hya; rw [H.symm]; exact hnadj
      | inr hyb => exact False.elim (hxy (hxb.trans hyb.symm))
  let M : Mat F 3 3 := fun i j =>
    if i != j && (i == c || j == c) && H.adj i j then K.one else K.zero
  have hsym : IsSymmetric M := fun i j => by
    dsimp only [M]
    have h1 : (i != j) = (j != i) := by
      by_cases hij : i = j
      . subst hij; simp
      . simp [bne_iff_ne.mpr hij, bne_iff_ne.mpr (Ne.symm hij)]
    rw [h1, Bool.or_comm (i == c), H.symm]
  have hrep : Represents K M H := by
    refine And.intro hsym (fun i j hij => ?_)
    dsimp only [M]
    by_cases hic : i = c \/ j = c
    . have hic_b : (i == c || j == c) = true := by
        cases hic with
        | inl h => subst h; simp
        | inr h => subst h; simp
      cases hadj : H.adj i j
      . simp [bne_iff_ne.mpr hij, hic_b]
      . simp [bne_iff_ne.mpr hij, hic_b, K.zero_ne_one.symm]
    . have hi_ne : Ne i c := fun h => hic (Or.inl h)
      have hj_ne : Ne j c := fun h => hic (Or.inr h)
      have hic_b : (i == c || j == c) = false := Bool.or_eq_false_iff.mpr
        (And.intro (beq_false_of_ne hi_ne) (beq_false_of_ne hj_ne))
      simp [hic_b, hc i j hij hi_ne hj_ne]
  let ec : Fin 3 -> F := fun i => if i == c then K.one else K.zero
  have hspan : forall j : Fin 3, InSpan K [ec, colVec M c] (colVec M j) := fun j => by
    by_cases hjc : j = c
    . rw [hjc]; exact inSpan_of_mem K (List.mem_cons_of_mem _ List.mem_cons_self)
    . cases hadj : H.adj c j with
      | true =>
          have hcol : colVec M j = ec := funext fun i => by
            by_cases hic : i = c
            . dsimp only [colVec, M, ec]
              rw [hic]
              have hc_ne : c != j := bne_iff_ne.mpr (Ne.symm hjc)
              simp [hc_ne, hadj]
            . dsimp only [colVec, M, ec]
              simp [hic, hjc]
          rw [hcol]; exact inSpan_of_mem K List.mem_cons_self
      | false =>
          have hcol : colVec M j = vecZero K 3 := funext fun i => by
            by_cases hic : i = c
            . dsimp only [colVec, M, vecZero]
              rw [hic, hadj]
              simp
            . dsimp only [colVec, M, vecZero]
              simp [hic, hjc]
          rw [hcol]; exact inSpan_zero K _
  exact inGraphClass_of_rep K 2 H M hrep (by simpa using matRank_le_spanning_length K M [ec, colVec M c] hspan)

private theorem finGraph_three_in_fixedField_two {F : Type} (K : FieldOps F) (H : FinGraph 3) :
    InGraphClass (fixedFieldClass K 2) H := by
  cases h01 : H.adj 0 1
  . exact finGraph_three_of_nonadj K H 0 1 2 (by decide) (by decide) (by decide) h01
  . cases h02 : H.adj 0 2
    . exact finGraph_three_of_nonadj K H 0 2 1 (by decide) (by decide) (by decide) h02
    . cases h12 : H.adj 1 2
      . exact finGraph_three_of_nonadj K H 1 2 0 (by decide) (by decide) (by decide) h12
      . have hrep : Represents K (matAllOne K 3) H := by
          refine And.intro (fun _ _ => rfl) (fun i j hij => ?_)
          cases i with | mk iv hi => cases j with | mk jv hj =>
          have h10 : H.adj 1 0 = true := by rw [H.symm]; exact h01
          have h20 : H.adj 2 0 = true := by rw [H.symm]; exact h02
          have h21 : H.adj 2 1 = true := by rw [H.symm]; exact h12
          dsimp only [matAllOne]
          match iv, jv with
          | 0, 0 | 1, 1 | 2, 2 => exact False.elim (hij rfl)
          | 0, 1 => simp [K.zero_ne_one.symm]; exact h01
          | 0, 2 => simp [K.zero_ne_one.symm]; exact h02
          | 1, 2 => simp [K.zero_ne_one.symm]; exact h12
          | 1, 0 => simp [K.zero_ne_one.symm]; exact h10
          | 2, 0 => simp [K.zero_ne_one.symm]; exact h20
          | 2, 1 => simp [K.zero_ne_one.symm]; exact h21
          | _ + 3, _ | _, _ + 3 => omega
        exact inGraphClass_of_rep K 2 H (matAllOne K 3) hrep (Nat.le_trans (matAllOne_spec K 3).2 (by omega))

/-- `graphK2` is `0`-critical for `fixedFieldClass K 0` over every field `(F, K)`,
saturating `thm3_1_k_eq_0`'s `n <= 2` order bound. -/
theorem isKCritical_graphK2_zero {F : Type} (K : FieldOps F) :
    IsKCritical (fixedFieldClass K 0) graphK2 := by
  refine And.intro (fun hmem => ?_) (fun m H hsub => ?_)
  . let (Exists.intro H (And.intro (Nonempty.intro iso) (Exists.intro M (And.intro hrk hrep)))) :=
      (inGraphClass_fixedField_iff K 0 graphK2).mp hmem
    have h01 : Ne (iso.toFun 0) (iso.toFun 1) := fun h => by
      have h' := congrArg iso.invFun h; rw [iso.left_inv, iso.left_inv] at h'; cases h'
    have hadj : H.adj (iso.toFun 0) (iso.toFun 1) = true := by rw [iso.map_adj]; decide
    have hnz : Ne (M (iso.toFun 0) (iso.toFun 1)) K.zero := (represents_adj_true_iff hrep h01).mpr hadj
    have hli : LinIndep K [colVec M (iso.toFun 1)] := LinIndep.cons _ [] (fun hsp =>
      hnz (congrFun (inSpan_nil_zero K hsp) (iso.toFun 0))) LinIndep.nil
    have hle := linIndep_cols_length_le_matRank K M [iso.toFun 1] (by simpa using hli)
    simp only [List.length_singleton] at hle; omega
  . have hm : m <= 1 := by have := hsub.1; omega
    exact finGraph_le_one_in_fixedField K 0 hm H

/-- `graphP3` has exact minimal rank `2` and is `1`-critical for `fixedFieldClass K 1` over every
field `(F, K)`. -/
theorem isKCritical_graphP3_one {F : Type} (K : FieldOps F) :
    Not (MinRankLe K graphP3 1) /\ MinRankLe K graphP3 2 /\
    IsKCritical (fixedFieldClass K 1) graphP3 := by
  have hm := matP3Rep_spec K
  refine And.intro (not_minRankLe_one_graphP3 K)
    (And.intro (Exists.intro (matP3Rep K) (And.intro hm.2 hm.1)) ?_)
  refine And.intro (not_inGraphClass_graphP3_of_rank_le_1
      (fun _ _ (Exists.intro _ (Exists.intro _ (And.intro hrk he))) => by rw [he]; exact hrk))
    (fun m H hsub => ?_)
  have hm3 : m < 3 := hsub.1
  match m with
  | 0 | 1 => exact finGraph_le_one_in_fixedField K 1 (by omega) H
  | 2 => exact finGraph_two_in_fixedField_one K (Nat.le_refl 1) H
  | _ + 3 => omega

/-- `graphK2DisjK2` has exact minimal rank `2` and is `1`-critical for `fixedFieldClass K 1` over
every field `(F, K)`, witnessing tightness of `thm3_1_k_eq_1_c_ge_2` (`n = 4 <= 4`). -/
theorem isKCritical_graphK2DisjK2_one {F : Type} (K : FieldOps F) :
    Not (MinRankLe K graphK2DisjK2 1) /\ MinRankLe K graphK2DisjK2 2 /\
    IsKCritical (fixedFieldClass K 1) graphK2DisjK2 := by
  have hm := matK2DisjK2Rep_spec K
  refine And.intro (not_minRankLe_one_graphK2DisjK2 K)
    (And.intro (Exists.intro (matK2DisjK2Rep K) (And.intro hm.2 hm.1)) ?_)
  refine And.intro (not_inGraphClass_graphK2DisjK2_of_rank_le_1
      (fun _ _ (Exists.intro _ (Exists.intro _ (And.intro hrk he))) => by rw [he]; exact hrk))
    (fun m H hsub => ?_)
  have hm4 : m < 4 := hsub.1
  match m with
  | 0 | 1 => exact finGraph_le_one_in_fixedField K 1 (by omega) H
  | 2 => exact finGraph_two_in_fixedField_one K (Nat.le_refl 1) H
  | 3 =>
      let (Exists.intro f (And.intro hinj hmap)) := hsub.2
      have hdeg1 : forall u v w : Fin 3, Ne u v -> Ne u w -> H.adj u v = true -> H.adj u w = true -> v = w := by
        intro u v w huv huw huv_adj huw_adj
        exact Classical.byContradiction fun hvw => by
          have hfuv : Ne (f u) (f v) := fun h => huv (hinj _ _ h)
          have hfuw : Ne (f u) (f w) := fun h => huw (hinj _ _ h)
          have hfvw : Ne (f v) (f w) := fun h => hvw (hinj _ _ h)
          rw [hmap u v] at huv_adj; rw [hmap u w] at huw_adj
          cases ha : f u with | mk av _ => cases hb : f v with | mk bv _ => cases hc : f w with | mk cv _ =>
          have hab_ne : Ne av bv := fun h => hfuv (Fin.ext (by rw [ha, hb]; exact h))
          have hac_ne : Ne av cv := fun h => hfuw (Fin.ext (by rw [ha, hc]; exact h))
          have hbc_ne : Ne bv cv := fun h => hfvw (Fin.ext (by rw [hb, hc]; exact h))
          rw [ha, hb] at huv_adj; rw [ha, hc] at huw_adj
          dsimp only [graphK2DisjK2] at huv_adj huw_adj
          match av, bv, cv with
          | 0, 1, 1 | 1, 0, 0 | 2, 3, 3 | 3, 2, 2 => exact hbc_ne rfl
          | 0, 0, _ | 1, 1, _ | 2, 2, _ | 3, 3, _ => exact hab_ne rfl
          | 0, _, 0 | 1, _, 1 | 2, _, 2 | 3, _, 3 => exact hac_ne rfl
          | 0, 1, 2 | 0, 1, 3 | 1, 0, 2 | 1, 0, 3 | 2, 3, 0 | 2, 3, 1 | 3, 2, 0 | 3, 2, 1 => simp at huw_adj
          | 0, 2, _ | 0, 3, _ | 1, 2, _ | 1, 3, _ | 2, 0, _ | 2, 1, _ | 3, 0, _ | 3, 1, _ => simp at huv_adj
          | _ + 4, _, _ | _, _ + 4, _ | _, _, _ + 4 => omega
      let hasEdge : Fin 3 -> Bool := fun i => (List.finRange 3).any (fun j => H.adj i j)
      let M : Mat F 3 3 := fun i j => if hasEdge i && hasEdge j then K.one else K.zero
      have hsym : IsSymmetric M := fun i j => by dsimp only [M]; rw [Bool.and_comm]
      have hrep : Represents K M H := by
        refine And.intro hsym (fun i j hij => ?_)
        dsimp only [M]
        cases hadj : H.adj i j
        . by_cases hi : hasEdge i = true
          . let (Exists.intro u (And.intro _ hiu)) := List.any_eq_true.mp hi
            have hiu_ne : Ne i u := fun h => by subst h; rw [H.loopless] at hiu; cases hiu
            by_cases hj : hasEdge j = true
            . let (Exists.intro w (And.intro _ hjw)) := List.any_eq_true.mp hj
              have hjw_ne : Ne j w := fun h => by subst h; rw [H.loopless] at hjw; cases hjw
              have hju_ne : Ne j u := fun h => by subst h; rw [hiu] at hadj; cases hadj
              have hiw_ne : Ne i w := fun h => by subst h; rw [H.symm] at hjw; rw [hjw] at hadj; cases hadj
              have huw : u = w := Fin.ext (by
                have h1 : Ne u.val i.val := fun e => hiu_ne (Fin.ext e.symm)
                have h2 : Ne u.val j.val := fun e => hju_ne (Fin.ext e.symm)
                have h3 : Ne w.val i.val := fun e => hiw_ne (Fin.ext e.symm)
                have h4 : Ne w.val j.val := fun e => hjw_ne (Fin.ext e.symm)
                have hij_v : Ne i.val j.val := fun e => hij (Fin.ext e)
                omega)
              subst huw
              have hij_eq := hdeg1 u i j (Ne.symm hiu_ne) (Ne.symm hjw_ne)
                (by rw [H.symm]; exact hiu) (by rw [H.symm]; exact hjw)
              exact False.elim (hij hij_eq)
            . simp [hi, hj]
          . simp [hi]
        . have hi : hasEdge i = true := List.any_eq_true.mpr (Exists.intro j (And.intro (List.mem_finRange j) hadj))
          have hj : hasEdge j = true := List.any_eq_true.mpr
            (Exists.intro i (And.intro (List.mem_finRange i) (by rw [H.symm]; exact hadj)))
          simp [hi, hj, K.zero_ne_one.symm]
      let baseCol : Fin 3 -> F := fun i => if hasEdge i then K.one else K.zero
      have hspan : forall j : Fin 3, InSpan K [baseCol] (colVec M j) := fun j => by
        cases hj : hasEdge j
        . have hcol : colVec M j = vecZero K 3 := funext fun i => by simp [colVec, M, hj, vecZero]
          rw [hcol]; exact inSpan_zero K _
        . have hcol : colVec M j = baseCol := funext fun i => by simp [colVec, M, hj, baseCol]
          rw [hcol]; exact inSpan_of_mem K List.mem_cons_self
      exact inGraphClass_of_rep K 1 H M hrep (by simpa using matRank_le_spanning_length K M [baseCol] hspan)
  | _ + 4 => omega

/-- `graphP4` has exact minimal rank `3` and is `2`-critical for `fixedFieldClass K 2` over every
field `(F, K)`. -/
theorem isKCritical_graphP4_two {F : Type} (K : FieldOps F) :
    Not (MinRankLe K graphP4 2) /\ MinRankLe K graphP4 3 /\
    IsKCritical (fixedFieldClass K 2) graphP4 := by
  have hm := matP4Rep_spec K
  refine And.intro (not_minRankLe_two_graphP4 K)
    (And.intro (Exists.intro (matP4Rep K) (And.intro hm.2 hm.1)) ?_)
  refine And.intro (fun hmem => ?_) (fun m H hsub => ?_)
  . let (Exists.intro _ (And.intro (Nonempty.intro iso) (Exists.intro M (And.intro hrk hrep)))) :=
      (inGraphClass_fixedField_iff K 2 graphP4).mp hmem
    have hrepP4 : Represents K (submatrix M iso.toFun iso.toFun) graphP4 := by
      refine And.intro (fun i j => hrep.1 (iso.toFun i) (iso.toFun j)) (fun i j hij => ?_)
      have hne : Ne (iso.toFun i) (iso.toFun j) := fun heq => hij (by
        have h := congrArg iso.invFun heq; rw [iso.left_inv, iso.left_inv] at h; exact h)
      dsimp only [submatrix]
      rw [hrep.2 (iso.toFun i) (iso.toFun j) hne, iso.map_adj]
    have hrkP4 : matRank K (submatrix M iso.toFun iso.toFun) <= 2 :=
      Nat.le_trans (matRank_submatrix_le K M iso.toFun iso.toFun) hrk
    exact not_minRankLe_two_graphP4 K (Exists.intro _ (And.intro hrkP4 hrepP4))
  . have hm4 : m < 4 := hsub.1
    match m with
    | 0 | 1 => exact finGraph_le_one_in_fixedField K 2 (by omega) H
    | 2 => exact finGraph_two_in_fixedField_one K (by omega) H
    | 3 => exact finGraph_three_in_fixedField_two K H
    | _ + 4 => omega

/-! ## Section 3: Boundary Guards, Falsification Controls, and Field Separations -/

/-- `2 x 2` zero-diagonal matrix over `GF(2)` representing `graphK2`. -/
def matK2ZeroDiag : Mat (Fin 2) 2 2 :=
  matCliqueZeroDiag gf2.toFieldOps gf2.one 2

/-- `2 x 2` all-ones matrix over `GF(2)` representing `graphK2` with nonzero diagonal. -/
def matK2OneDiag : Mat (Fin 2) 2 2 :=
  matAllOne gf2.toFieldOps 2

/-- **`[DingK06-P2-1]` Zero-Diagonal Clique-Twin Guard & Characteristic Control:**
1. Over `GF(2)`, `matK2ZeroDiag` represents `graphK2` with rank `2`, and duplicating row `0`
   places `0` at `(0, 2)` (`clique_twin_dup_fails_of_diag_zero`), failing to represent `graphK3`.
2. In contrast, `matK2OneDiag` has nonzero diagonal `1 != 0`, so `clique_twin_dup_represents`
   extends it to a rank-`1` representation of `graphK3`.
3. `matCliqueZeroDiag` on `K_3` separates characteristic `2` (`gf2`, `GF4`: row `0` lies in the
   span of rows `1, 2` and `matRank = 2`) from characteristic `3` (`gf3`: row `0` lies outside the
   span of rows `1, 2` and `matRank = 3`, while `r = 3` yields span membership). -/
theorem dingK06_p2_1_zero_diag_guard :
    (Represents gf2.toFieldOps matK2ZeroDiag graphK2 /\
      matRank gf2.toFieldOps matK2ZeroDiag = 2 /\
      (dupRowCol matK2ZeroDiag 0) (finSuccAbove (Fin.mk 2 (by omega)) 0) (Fin.mk 2 (by omega)) = gf2.zero /\
      Not (Represents gf2.toFieldOps (dupRowCol matK2ZeroDiag 0) graphK3)) /\
    (Represents gf2.toFieldOps matK2OneDiag graphK2 /\
      matRank gf2.toFieldOps matK2OneDiag = 1 /\
      RepresentsIso gf2.toFieldOps (dupRowCol matK2OneDiag 0) graphK3 /\
      matRank gf2.toFieldOps (dupRowCol matK2OneDiag 0) <= 1) /\
    (InSpan gf2.toFieldOps
        ((List.finRange 2).map (fun j : Fin 2 => rowVec (matCliqueZeroDiag gf2.toFieldOps gf2.one 3) j.succ))
        (rowVec (matCliqueZeroDiag gf2.toFieldOps gf2.one 3) 0) /\
      InSpan GF4.toFieldOps
        ((List.finRange 2).map (fun j : Fin 2 => rowVec (matCliqueZeroDiag GF4.toFieldOps GF4.one 3) j.succ))
        (rowVec (matCliqueZeroDiag GF4.toFieldOps GF4.one 3) 0) /\
      Not (InSpan gf3.toFieldOps
        ((List.finRange 2).map (fun j : Fin 2 => rowVec (matCliqueZeroDiag gf3.toFieldOps gf3.one 3) j.succ))
        (rowVec (matCliqueZeroDiag gf3.toFieldOps gf3.one 3) 0)) /\
      InSpan gf3.toFieldOps
        ((List.finRange 3).map (fun j : Fin 3 => rowVec (matCliqueZeroDiag gf3.toFieldOps gf3.one 4) j.succ))
        (rowVec (matCliqueZeroDiag gf3.toFieldOps gf3.one 4) 0)) := by
  have hsym0 : IsSymmetric matK2ZeroDiag := fun i j => by
    dsimp only [matK2ZeroDiag, matCliqueZeroDiag]
    by_cases hij : i = j
    . subst hij; rfl
    . have hji : Ne j i := Ne.symm hij
      simp [hij, hji]
  have hrep0 : Represents gf2.toFieldOps matK2ZeroDiag graphK2 := by
    refine And.intro hsym0 (fun i j hij => ?_)
    dsimp only [matK2ZeroDiag, matCliqueZeroDiag, graphK2]
    simp [hij, gf2.zero_ne_one.symm]
  have hrk0 : matRank gf2.toFieldOps matK2ZeroDiag = 2 := by
    have hle : matRank gf2.toFieldOps matK2ZeroDiag <= 2 := by
      have hsp : forall j : Fin 2,
          InSpan gf2.toFieldOps [colVec matK2ZeroDiag 0, colVec matK2ZeroDiag 1]
            (colVec matK2ZeroDiag j) := fun j => by
        cases j with | mk jv hj =>
        match jv with
        | 0 => exact inSpan_of_mem gf2.toFieldOps List.mem_cons_self
        | 1 => exact inSpan_of_mem gf2.toFieldOps (List.mem_cons_of_mem _ List.mem_cons_self)
        | _ + 2 => omega
      simpa using matRank_le_spanning_length gf2.toFieldOps matK2ZeroDiag
        [colVec matK2ZeroDiag 0, colVec matK2ZeroDiag 1] hsp
    have hli0 : LinIndep gf2.toFieldOps [colVec matK2ZeroDiag 0] :=
      LinIndep.cons _ [] (fun hsp => by
        have h1 := congrFun (inSpan_nil_zero gf2.toFieldOps hsp) 1
        have hval : colVec matK2ZeroDiag 0 1 = gf2.one := rfl
        rw [hval] at h1; exact gf2.zero_ne_one.symm h1) LinIndep.nil
    have hli10 : LinIndep gf2.toFieldOps [colVec matK2ZeroDiag 1, colVec matK2ZeroDiag 0] := by
      refine LinIndep.cons _ _ (fun hsp => ?_) hli0
      let (Exists.intro a (Exists.intro r (And.intro hr heq))) := (inSpan_cons_iff gf2.toFieldOps _ _ _).mp hsp
      cases hr
      have h0 := congrFun heq 0
      dsimp only [vecAdd, vecScale, vecZero, colVec] at h0
      have hz0 : matK2ZeroDiag 0 0 = gf2.zero := rfl
      have ho0 : matK2ZeroDiag 0 1 = gf2.one := rfl
      rw [hz0, ho0, gf2.mul_zero, gf2.zero_add] at h0
      exact gf2.zero_ne_one.symm h0
    have hge : 2 <= matRank gf2.toFieldOps matK2ZeroDiag := by
      simpa using linIndep_cols_length_le_matRank gf2.toFieldOps matK2ZeroDiag [1, 0] (by simpa using hli10)
    omega
  have hfail_entry :
      (dupRowCol matK2ZeroDiag 0) (finSuccAbove (Fin.mk 2 (by omega)) 0) (Fin.mk 2 (by omega)) = gf2.zero :=
    clique_twin_dup_fails_of_diag_zero gf2.toFieldOps (0 : Fin 2) rfl
      (dupRowCol_symm matK2ZeroDiag 0 hsym0) (dupRowCol_row_eq matK2ZeroDiag 0)
      (dupRowCol_submatrix matK2ZeroDiag 0)
  have hnot_k3 : Not (Represents gf2.toFieldOps (dupRowCol matK2ZeroDiag 0) graphK3) := by
    intro hrep_k3
    have hf0 := (hrep_k3.2 (finSuccAbove (Fin.mk 2 (by omega)) 0) (Fin.mk 2 (by omega))
        (finSuccAbove_ne (Fin.mk 2 (by omega)) 0)).mp hfail_entry
    have heq0 : finSuccAbove (Fin.mk 2 (by omega)) (0 : Fin 2) = 0 := rfl
    rw [heq0] at hf0
    have ht0 : graphK3.adj 0 (Fin.mk 2 (by omega)) = true := by decide
    rw [ht0] at hf0; cases hf0
  have hrep1 : Represents gf2.toFieldOps matK2OneDiag graphK2 := by
    refine And.intro (fun _ _ => rfl) (fun i j hij => ?_)
    dsimp only [matK2OneDiag, matAllOne, graphK2]
    exact Iff.intro (fun h => False.elim (gf2.zero_ne_one.symm h))
      (fun hf => False.elim (hij (Fin.ext (by
        have hne : decide (Ne i j) = false := hf
        have := of_decide_eq_false hne
        exact False.elim (this hij)))))
  have hrk1 : matRank gf2.toFieldOps matK2OneDiag = 1 := by
    have hle : matRank gf2.toFieldOps matK2OneDiag <= 1 := (matAllOne_spec gf2.toFieldOps 2).2
    have hli : LinIndep gf2.toFieldOps [colVec matK2OneDiag 0] :=
      LinIndep.cons _ [] (fun hsp => by
        have h0 := congrFun (inSpan_nil_zero gf2.toFieldOps hsp) 0
        have ho : colVec matK2OneDiag 0 0 = gf2.one := rfl
        rw [ho] at h0; exact gf2.zero_ne_one.symm h0) LinIndep.nil
    have hge : 1 <= matRank gf2.toFieldOps matK2OneDiag := by
      simpa using linIndep_cols_length_le_matRank gf2.toFieldOps matK2OneDiag [0] (by simpa using hli)
    exact Nat.le_antisymm hle hge
  let isoK3 : FinGraphIso (delVertex graphK3 (Fin.mk 2 (by omega))) graphK2 :=
    { toFun := fun i => Fin.mk i.val i.isLt
      invFun := fun i => Fin.mk i.val i.isLt
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_adj := fun i j => by
        cases i with | mk iv _ => cases j with | mk jv _ =>
        match iv, jv with
        | 0, 0 | 1, 1 | 0, 1 | 1, 0 => rfl
        | _ + 2, _ | _, _ + 2 => omega }
  have htwK3 : IsTrueTwin graphK3 (finSuccAbove (Fin.mk 2 (by omega)) (0 : Fin 2)) (Fin.mk 2 (by omega)) := by
    refine And.intro (by decide) (fun w hw0 hw2 => ?_)
    cases w with | mk wv _ =>
    match wv with
    | 0 => exact False.elim (hw0 rfl)
    | 1 => rfl
    | 2 => exact False.elim (hw2 rfl)
    | _ + 3 => omega
  have hiso_k3 : RepresentsIso gf2.toFieldOps (dupRowCol matK2OneDiag 0) graphK3 :=
    clique_twin_dup_represents gf2.toFieldOps (Fin.mk 2 (by omega)) 0 htwK3 isoK3 hrep1
      (dupRowCol_symm matK2OneDiag 0 (fun _ _ => rfl)) (dupRowCol_row_eq matK2OneDiag 0)
      (dupRowCol_submatrix matK2OneDiag 0) gf2.zero_ne_one.symm
  have hrk_dup1 : matRank gf2.toFieldOps (dupRowCol matK2OneDiag 0) <= 1 :=
    Nat.le_trans (dupRowCol_matRank_le gf2.toFieldOps matK2OneDiag 0)
      (matAllOne_spec gf2.toFieldOps 2).2
  have hc2_gf2 := (remark4_1_clique_c2_char gf2.toFieldOps gf2.one gf2.zero_ne_one.symm 2 (by omega)).mpr
    (by decide)
  have hc2_gf4 := (remark4_1_clique_c2_char GF4.toFieldOps GF4.one GF4.zero_ne_one.symm 2 (by omega)).mpr
    (by decide)
  have hc2_gf3 : Not (InSpan gf3.toFieldOps
      ((List.finRange 2).map (fun j : Fin 2 => rowVec (matCliqueZeroDiag gf3.toFieldOps gf3.one 3) j.succ))
      (rowVec (matCliqueZeroDiag gf3.toFieldOps gf3.one 3) 0)) := by
    intro hsp
    have hz := (remark4_1_clique_c2_char gf3.toFieldOps gf3.one gf3.zero_ne_one.symm 2 (by omega)).mp hsp
    have hnz : Ne (natCastField gf3.toFieldOps 2) gf3.zero := by decide
    exact hnz hz
  have hc3_gf3 := (remark4_1_clique_c2_char gf3.toFieldOps gf3.one gf3.zero_ne_one.symm 3 (by omega)).mpr
    (by decide)
  exact And.intro (And.intro hrep0 (And.intro hrk0 (And.intro hfail_entry hnot_k3)))
    (And.intro (And.intro hrep1 (And.intro hrk1 (And.intro hiso_k3 hrk_dup1)))
      (And.intro hc2_gf2 (And.intro hc2_gf4 (And.intro hc2_gf3 hc3_gf3))))

/-- **`[DingK06-P2-2]` Division-Free `(ddagger)` Boundary Instantiations:**
1. Exact twin-class maxima `maxTwinClassSize graphK2 = 2`, `maxTwinClassSize graphP3 = 2`,
   `maxTwinClassSize graphK2DisjK2 = 2`, and the twin-free boundary `maxTwinClassSize graphP4 = 1`
   (where `t - 1 = 0` would trigger `0 / 0` under naive integer/rational division).
2. Direct multiplicative `thm3_2_dagger_bound` instantiations on `graphP3`, `graphK2DisjK2`, and
   `graphP4` over `gf2`, `gf3`, and `GF4`, plus concrete `remark4_1_tight_f_bound` tightening. -/
theorem dingK06_p2_2_dagger_no_division :
    (maxTwinClassSize graphK2 = 2 /\ maxTwinClassSize graphP3 = 2 /\
      maxTwinClassSize graphK2DisjK2 = 2 /\ maxTwinClassSize graphP4 = 1) /\
    ((maxTwinClassSize graphP4 <= 2 /\ 4 <= 2 * 2 ^ 2 + 1) /\
      (maxTwinClassSize graphK2DisjK2 <= 2 /\ 4 <= 2 * 2 ^ 1 + 1)) /\
    (forall (F : Type) (K : FinField F),
      ((maxTwinClassSize graphP3 <= 2 /\ 3 <= 2 * K.elems.length ^ 1 + 1) \/
        (3 <= maxTwinClassSize graphP3 /\ exists r : Nat, r <= 1 /\
          3 <= ((K.elems.length - 1) ^ r + r + 1) *
            (K.elems.length ^ (1 - r) * ((K.elems.length - 1) ^ r + 1) + 1))) /\
      ((maxTwinClassSize graphP4 <= 2 /\ 4 <= 2 * K.elems.length ^ 2 + 1) \/
        (3 <= maxTwinClassSize graphP4 /\ exists r : Nat, r <= 2 /\
          4 <= ((K.elems.length - 1) ^ r + r + 1) *
            (K.elems.length ^ (2 - r) * ((K.elems.length - 1) ^ r + 1) + 1)))) /\
    (forall t dR n : Nat, t <= 2 -> dR <= 2 ^ (3 - 1) * ((2 - 1) ^ 1 + 1) -> n <= (dR + 1) * t ->
      n <= 3 * (2 ^ (3 - 1) * ((2 - 1) ^ 1 + 1) + 1)) := by
  have hmt : maxTwinClassSize graphK2 = 2 /\ maxTwinClassSize graphP3 = 2 /\
      maxTwinClassSize graphK2DisjK2 = 2 /\ maxTwinClassSize graphP4 = 1 := by decide
  refine And.intro hmt (And.intro (And.intro (And.intro (by omega) (by decide))
    (And.intro (by omega) (by decide))) (And.intro (fun F K => ?_) (fun t dR n ht hdR hn => ?_)))
  . have h2q : 2 <= K.elems.length := by
      letI := K.decEq
      have hnd : ([K.zero, K.one] : List F).Nodup := by simp [List.nodup_cons, K.zero_ne_one]
      simpa using length_le_of_nodup_subset hnd (fun x _ => K.mem_elems x)
    have hP3 := thm3_2_dagger_bound h2q (fixedField_entryBound_of_finField K 1)
      (fixedField_rankBound_of_finField K 1) (fixedFieldClass_duplicationClosed K.toFieldOps 1)
      (isKCritical_graphP3_one K.toFieldOps).2.2
    have hP4 := thm3_2_dagger_bound h2q (fixedField_entryBound_of_finField K 2)
      (fixedField_rankBound_of_finField K 2) (fixedFieldClass_duplicationClosed K.toFieldOps 2)
      (isKCritical_graphP4_two K.toFieldOps).2.2
    exact And.intro hP3 hP4
  . exact remark4_1_tight_f_bound 2 3 1 t dR n (fun r _ => r + 1) (by omega) hdR hn

/-- Mixed `1`-entry matrix class over `GF(2)`: contains all symmetric constant-entry `0`-matrices
and `1`-matrices, satisfying `EntryBound 1`, `matRank <= 1`, and `DuplicationClosed`, while
violating the non-mixed guard `[DingK06-P2-3]`. -/
def mixedOneEntryClass : MatClass :=
  fun n e => exists x : Fin 2,
    e = FieldMatrix.mk (Fin 2) gf2.toFieldOps (fun _ _ : Fin n => x) (fun _ _ => rfl)

/-- **`[DingK06-P2-3]` Mixed `c = 1` `{0},{1}` Control (`graphP3` Witness):**
1. `mixedOneEntryClass` satisfies `EntryBound 1`, `matRank <= 1`, and `DuplicationClosed` (`(*)`).
2. Because it mixes `{0}`-matrices (`graphK2Bar`) and `{1}`-matrices (`graphK2`), `graphP3` is
   `1`-critical of order `3` (`4 * 3 = 12 > 9 = (1^1 + 2)^2`), witnessing why `thm3_1_c_eq_1_nonmix`
   and `thm3_1_order_bound` require the non-mixed guard at `c = 1`.
3. Restoring the non-mixed guard forces `n <= 2` (`4 * n <= 9`). -/
theorem dingK06_p2_3_mixed_c1_p3_control :
    EntryBound 1 mixedOneEntryClass /\
    (forall n e, mixedOneEntryClass n e -> matRank e.inst e.M <= 1) /\
    DuplicationClosed mixedOneEntryClass /\
    (InGraphClass mixedOneEntryClass graphK2 /\ InGraphClass mixedOneEntryClass graphK2Bar) /\
    IsKCritical mixedOneEntryClass graphP3 /\
    (1 ^ 1 + 2) ^ 2 < 4 * 3 /\
    (forall (Mk : MatClass), EntryBound 1 Mk -> DuplicationClosed Mk ->
      Not (InGraphClass Mk graphK2 /\ InGraphClass Mk graphK2Bar) ->
      forall {n : Nat} {G : FinGraph n}, IsKCritical Mk G -> n <= 2 /\ 4 * n <= (1 ^ 1 + 2) ^ 2) := by
  have heb : EntryBound 1 mixedOneEntryClass := fun n e (Exists.intro x he) => by
    subst he
    letI := gf2.toFieldOps.decEq
    have hsub : forall y : Fin 2,
        Membership.mem (distinctEntries gf2.toFieldOps (fun _ _ : Fin n => x)) y ->
        Membership.mem ([x] : List (Fin 2)) y := fun y hy => by
      dsimp only [distinctEntries] at hy
      rw [mem_dedupList] at hy
      dsimp only [allEntries] at hy
      let (Exists.intro i (And.intro _ hi)) := List.mem_flatMap.mp hy
      let (Exists.intro j (And.intro _ hj)) := List.mem_map.mp hi
      rw [<- hj]; exact List.mem_singleton.mpr rfl
    have hle := length_le_of_nodup_subset (nodup_distinctEntries gf2.toFieldOps (fun _ _ : Fin n => x)) hsub
    simpa using hle
  have hrk : forall n e, mixedOneEntryClass n e -> matRank e.inst e.M <= 1 :=
    fun n e (Exists.intro x he) => by
      subst he
      cases n with
      | zero =>
          have hsp : forall j : Fin 0, InSpan gf2.toFieldOps [] (colVec (fun _ _ : Fin 0 => x) j) :=
            fun j => Fin.elim0 j
          exact Nat.le_trans (matRank_le_spanning_length gf2.toFieldOps _ [] hsp) (Nat.le_succ 0)
      | succ m =>
          let c0 := colVec (fun _ _ : Fin (m + 1) => x) (Fin.mk 0 (Nat.succ_pos m))
          have hsp : forall j : Fin (m + 1),
              InSpan gf2.toFieldOps [c0] (colVec (fun _ _ : Fin (m + 1) => x) j) := fun j => by
            have hc : colVec (fun _ _ : Fin (m + 1) => x) j = c0 := rfl
            rw [hc]; exact inSpan_of_mem gf2.toFieldOps List.mem_cons_self
          simpa using matRank_le_spanning_length gf2.toFieldOps _ [c0] hsp
  have hdup : DuplicationClosed mixedOneEntryClass := fun {n} e k (Exists.intro x he) => by
    subst he
    refine Exists.intro (Fin.mk n (Nat.lt_succ_self n))
      (Exists.intro (dupRowCol (fun _ _ : Fin n => x) k)
        (Exists.intro (dupRowCol_symm _ k (fun _ _ => rfl))
          (And.intro (dupRowCol_row_eq _ k) (And.intro (dupRowCol_submatrix _ k)
            (Exists.intro x rfl)))))
  have hrep_k2 : InGraphClass mixedOneEntryClass graphK2 := by
    refine Exists.intro (FieldMatrix.mk (Fin 2) gf2.toFieldOps (fun _ _ : Fin 2 => gf2.one) (fun _ _ => rfl))
      (And.intro (Exists.intro gf2.one rfl) (Exists.intro graphK2 (And.intro (Nonempty.intro (finGraphIsoId graphK2))
        (And.intro (fun _ _ => rfl) (fun i j hij => Iff.intro
          (fun h => False.elim (gf2.zero_ne_one.symm h))
          (fun hf => by
            have hne : decide (Ne i j) = false := hf
            exact False.elim (of_decide_eq_false hne hij)))))))
  have hrep_k2bar : InGraphClass mixedOneEntryClass graphK2Bar := by
    refine Exists.intro (FieldMatrix.mk (Fin 2) gf2.toFieldOps (fun _ _ : Fin 2 => gf2.zero) (fun _ _ => rfl))
      (And.intro (Exists.intro gf2.zero rfl) (Exists.intro graphK2Bar
        (And.intro (Nonempty.intro (finGraphIsoId graphK2Bar))
          (And.intro (fun _ _ => rfl) (fun _ _ _ => Iff.intro (fun _ => rfl) (fun _ => rfl))))))
  have hcrit_p3 : IsKCritical mixedOneEntryClass graphP3 := by
    refine And.intro (not_inGraphClass_graphP3_of_rank_le_1 hrk) (fun m H hsub => ?_)
    have hm3 : m < 3 := hsub.1
    match m with
    | 0 | 1 =>
        refine Exists.intro (FieldMatrix.mk (Fin 2) gf2.toFieldOps (fun _ _ => gf2.zero) (fun _ _ => rfl))
          (And.intro (Exists.intro gf2.zero rfl) (Exists.intro H (And.intro (Nonempty.intro (finGraphIsoId H))
            (And.intro (fun _ _ => rfl) (fun i j hij => False.elim (hij (Fin.ext (by omega))))))))
    | 2 =>
        cases hadj : H.adj 0 1 with
        | true =>
            refine Exists.intro (FieldMatrix.mk (Fin 2) gf2.toFieldOps (fun _ _ : Fin 2 => gf2.one) (fun _ _ => rfl))
              (And.intro (Exists.intro gf2.one rfl) (Exists.intro H (And.intro (Nonempty.intro (finGraphIsoId H))
                (And.intro (fun _ _ => rfl) (fun i j hij => ?_)))))
            cases i with | mk iv _ => cases j with | mk jv _ =>
            match iv, jv with
            | 0, 0 | 1, 1 => exact False.elim (hij rfl)
            | 0, 1 => simp [gf2.zero_ne_one.symm, hadj]
            | 1, 0 => simp [gf2.zero_ne_one.symm, H.symm, hadj]
            | _ + 2, _ | _, _ + 2 => omega
        | false =>
            refine Exists.intro (FieldMatrix.mk (Fin 2) gf2.toFieldOps (fun _ _ : Fin 2 => gf2.zero) (fun _ _ => rfl))
              (And.intro (Exists.intro gf2.zero rfl) (Exists.intro H (And.intro (Nonempty.intro (finGraphIsoId H))
                (And.intro (fun _ _ => rfl) (fun i j hij => ?_)))))
            cases i with | mk iv _ => cases j with | mk jv _ =>
            match iv, jv with
            | 0, 0 | 1, 1 => exact False.elim (hij rfl)
            | 0, 1 => simp [hadj]
            | 1, 0 => simp [H.symm, hadj]
            | _ + 2, _ | _, _ + 2 => omega
    | _ + 3 => omega
  refine And.intro heb (And.intro hrk (And.intro hdup (And.intro (And.intro hrep_k2 hrep_k2bar)
    (And.intro hcrit_p3 (And.intro (by decide) (fun Mk hc1 hdupm hnm {n} {G} hcrit => ?_))))))
  have hn2 := thm3_1_c_eq_1_nonmix hc1 hdupm hnm hcrit
  exact And.intro hn2 (by omega)

/-- Bounded-size symmetric `0`-`1` matrices over `GF(2)` of rank `<= 1` and dimension `< N`
(Ding & Kotlov 2006, Section 3 non-`(*)` counterexample). -/
def boundedSize01Class (N : Nat) : MatClass :=
  fun n e => n < N /\ exists M0 : Mat (Fin 2) n n, exists hsym : IsSymmetric M0,
    matRank gf2.toFieldOps M0 <= 1 /\ e = FieldMatrix.mk (Fin 2) gf2.toFieldOps M0 hsym

/-- Disjoint union `K_a \cup \overline{K_b}` on `a + b` vertices. -/
def cliquePlusIndepGraph (a b : Nat) : FinGraph (a + b) where
  adj i j := decide (Ne i j /\ i.val < a /\ j.val < a)
  symm i j := by
    by_cases hij : i = j
    . subst hij; simp
    . simp [hij, Ne.symm hij, Bool.and_comm]
  loopless i := by simp

private def nonIsoVertexCount {n : Nat} (G : FinGraph n) : Nat :=
  ((List.finRange n).filter (fun i => (List.finRange n).any (fun j => G.adj i j))).length

private theorem nonIsoVertexCount_iso_het {n1 n2 : Nat} {G1 : FinGraph n1} {G2 : FinGraph n2}
    (toF : Fin n1 -> Fin n2) (invF : Fin n2 -> Fin n1)
    (hl : forall x, invF (toF x) = x) (hr : forall y, toF (invF y) = y)
    (hadj : forall x y, G1.adj x y = G2.adj (toF x) (toF y)) :
    nonIsoVertexCount G1 = nonIsoVertexCount G2 := by
  let p1 : Fin n1 -> Bool := fun i => (List.finRange n1).any (fun j => G1.adj i j)
  let p2 : Fin n2 -> Bool := fun i => (List.finRange n2).any (fun j => G2.adj i j)
  let L1 := (List.finRange n1).filter p1
  let L2 := (List.finRange n2).filter p2
  have hp : forall i : Fin n1, p1 i = p2 (toF i) := fun i => by
    cases hb : p1 i
    . cases hb2 : p2 (toF i)
      . rfl
      . let (Exists.intro y (And.intro _ hy)) := List.any_eq_true.mp hb2
        have h1 : G1.adj i (invF y) = true := by
          rw [hadj, hr]; exact hy
        have ht : p1 i = true := List.any_eq_true.mpr (Exists.intro (invF y) (And.intro (List.mem_finRange _) h1))
        rw [ht] at hb; cases hb
    . let (Exists.intro x (And.intro _ hx)) := List.any_eq_true.mp hb
      have h2 : G2.adj (toF i) (toF x) = true := by
        rw [<- hadj]; exact hx
      exact (List.any_eq_true.mpr (Exists.intro (toF x) (And.intro (List.mem_finRange _) h2))).symm
  have h12 : L1.length <= L2.length := by
    have hnd : (L1.map toF).Nodup := nodup_map_of_inj (fun x y h => by
      have h' := congrArg invF h; rwa [hl, hl] at h')
      (nodup_filter p1 (List.nodup_finRange n1))
    have hsub : forall z, Membership.mem (L1.map toF) z -> Membership.mem L2 z := fun z hz => by
      let (Exists.intro i (And.intro hi hiz)) := List.mem_map.mp hz
      subst hiz
      exact List.mem_filter.mpr (And.intro (List.mem_finRange _) (by rw [<- hp i]; exact (List.mem_filter.mp hi).2))
    simpa [List.length_map] using length_le_of_nodup_subset hnd hsub
  have h21 : L2.length <= L1.length := by
    have hnd : (L2.map invF).Nodup := nodup_map_of_inj (fun x y h => by
      have h' := congrArg toF h; rwa [hr, hr] at h')
      (nodup_filter p2 (List.nodup_finRange n2))
    have hsub : forall z, Membership.mem (L2.map invF) z -> Membership.mem L1 z := fun z hz => by
      let (Exists.intro w (And.intro hw hwz)) := List.mem_map.mp hz
      subst hwz
      have hpw : p1 (invF w) = p2 w := by have := hp (invF w); rwa [hr] at this
      exact List.mem_filter.mpr (And.intro (List.mem_finRange _) (by rw [hpw]; exact (List.mem_filter.mp hw).2))
    simpa [List.length_map] using length_le_of_nodup_subset hnd hsub
  exact Nat.le_antisymm h12 h21

private theorem nonIsoVertexCount_cliquePlusIndep_one {b : Nat} :
    nonIsoVertexCount (cliquePlusIndepGraph 1 b) = 0 := by
  dsimp only [nonIsoVertexCount]
  have hnil : (List.finRange (1 + b)).filter
      (fun i => (List.finRange (1 + b)).any (fun j => (cliquePlusIndepGraph 1 b).adj i j)) = [] := by
    refine List.filter_eq_nil_iff.mpr (fun x _ hb => ?_)
    let (Exists.intro y (And.intro _ hy)) := List.any_eq_true.mp hb
    dsimp only [cliquePlusIndepGraph] at hy
    have hpr : Ne x y /\ x.val < 1 /\ y.val < 1 := of_decide_eq_true hy
    have hxv : x.val < 1 := hpr.2.1
    have hyv : y.val < 1 := hpr.2.2
    exact hpr.1 (Fin.ext (by omega))
  rw [hnil]; rfl

private theorem nonIsoVertexCount_cliquePlusIndep_ge2 {a b : Nat} (ha : 2 <= a) :
    nonIsoVertexCount (cliquePlusIndepGraph a b) = a := by
  have hp : forall i : Fin (a + b),
      (List.finRange (a + b)).any (fun j => (cliquePlusIndepGraph a b).adj i j) = decide (i.val < a) := fun i => by
    by_cases hia : i.val < a
    . have hj : exists j : Fin (a + b), Ne i j /\ i.val < a /\ j.val < a := by
        by_cases hi0 : i.val = 0
        . exact Exists.intro (Fin.mk 1 (by omega))
            (And.intro (fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega)
              (And.intro hia (by dsimp only; omega)))
        . exact Exists.intro (Fin.mk 0 (by omega))
            (And.intro (fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega)
              (And.intro hia (by dsimp only; omega)))
      let (Exists.intro j hj_spec) := hj
      have hadj : (cliquePlusIndepGraph a b).adj i j = true := decide_eq_true hj_spec
      rw [List.any_eq_true.mpr (Exists.intro j (And.intro (List.mem_finRange j) hadj)), decide_eq_true hia]
    . cases hb : (List.finRange (a + b)).any (fun j => (cliquePlusIndepGraph a b).adj i j)
      . rw [decide_eq_false hia]
      . let (Exists.intro j (And.intro _ hj)) := List.any_eq_true.mp hb
        exact False.elim (hia (of_decide_eq_true hj).2.1)
  have hfilt : (List.finRange (a + b)).filter
      (fun i => (List.finRange (a + b)).any (fun j => (cliquePlusIndepGraph a b).adj i j)) =
      (List.finRange (a + b)).filter (fun i => decide (i.val < a)) := by
    congr 1; funext i; exact hp i
  dsimp only [nonIsoVertexCount]; rw [hfilt]
  let L := (List.finRange (a + b)).filter (fun i => decide (i.val < a))
  let R := (List.finRange a).map (fun x : Fin a => (Fin.mk x.val (by omega) : Fin (a + b)))
  have hL_nd : L.Nodup := nodup_filter _ (List.nodup_finRange _)
  have hR_nd : R.Nodup :=
    nodup_map_of_inj (f := fun x : Fin a => (Fin.mk x.val (by omega) : Fin (a + b)))
      (fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (a + b) -> Nat) h)) (List.nodup_finRange a)
  have hLR : forall z, Membership.mem L z -> Membership.mem R z := fun z hz => by
    have hzlt : z.val < a := of_decide_eq_true (List.mem_filter.mp hz).2
    exact List.mem_map.mpr (Exists.intro (Fin.mk z.val hzlt) (And.intro (List.mem_finRange _) rfl))
  have hRL : forall z, Membership.mem R z -> Membership.mem L z := fun z hz => by
    let (Exists.intro x (And.intro _ hxz)) := List.mem_map.mp hz
    subst hxz
    exact List.mem_filter.mpr (And.intro (List.mem_finRange _) (decide_eq_true x.isLt))
  have h1 : L.length <= R.length := length_le_of_nodup_subset hL_nd hLR
  have h2 : R.length <= L.length := length_le_of_nodup_subset hR_nd hRL
  have hRlen : R.length = a := by simp [R, List.length_map, List.length_finRange]
  exact Nat.le_antisymm (Nat.le_trans h1 (Nat.le_of_eq hRlen)) (Nat.le_trans (Nat.le_of_eq hRlen.symm) h2)


/-- **Section 3 Non-`(*)` Counterexample (`K_a \cup \overline{K_{N-a}}`):**
For every `N >= 2`, `boundedSize01Class N` has `EntryBound 2` and `matRank <= 1` yet fails
`DuplicationClosed` (`(*)`). Consequently all `N` graphs `K_a \cup \overline{K_{N-a}}` (`1 <= a <= N`)
are `1`-critical of order `N` and pairwise non-isomorphic, exceeding `Theorem 3.1`'s `n <= 4` bound
(witnessed at `N = 10`). -/
theorem dingK06_non_star_counterexample :
    (forall N : Nat, EntryBound 2 (boundedSize01Class N) /\
      (forall n e, boundedSize01Class N n e -> matRank e.inst e.M <= 1)) /\
    (forall N : Nat, 2 <= N -> Not (DuplicationClosed (boundedSize01Class N))) /\
    (forall N : Nat, 1 <= N -> forall a : Nat, a <= N ->
      IsKCritical (boundedSize01Class N) (cliquePlusIndepGraph a (N - a))) /\
    (forall N a b : Nat, 1 <= a -> a < b -> b <= N ->
      Not (Nonempty (FinGraphIso (cliquePlusIndepGraph a (N - a)) (cliquePlusIndepGraph b (N - b))))) /\
    (4 < 10 /\ IsKCritical (boundedSize01Class 10) (cliquePlusIndepGraph 5 5)) := by
  have heb_rk : forall N : Nat, EntryBound 2 (boundedSize01Class N) /\
      (forall n e, boundedSize01Class N n e -> matRank e.inst e.M <= 1) := fun N => by
    refine And.intro (fun n e (And.intro _ (Exists.intro M0 (Exists.intro _ (And.intro _ he)))) => ?_)
      (fun n e (And.intro _ (Exists.intro M0 (Exists.intro _ (And.intro hrk he)))) => ?_)
    . rw [he]; exact Nat.le_trans (distinctEntries_length_le_finField gf2 M0) (by decide)
    . rw [he]; exact hrk
  have hnot_dup : forall N : Nat, 2 <= N -> Not (DuplicationClosed (boundedSize01Class N)) := by
    intro N hN hdup
    cases N with
    | zero => omega
    | succ N' =>
        cases N' with
        | zero => omega
        | succ m =>
            have h0_mem : boundedSize01Class (m + 2) (m + 1)
                (FieldMatrix.mk (Fin 2) gf2.toFieldOps (matZero gf2.toFieldOps (m + 1)) (fun _ _ => rfl)) :=
              And.intro (Nat.lt_succ_self (m + 1)) (Exists.intro (matZero gf2.toFieldOps (m + 1))
                (Exists.intro (fun _ _ => rfl)
                  (And.intro (Nat.le_trans (matZero_spec gf2.toFieldOps (m + 1)).2 (by omega)) rfl)))
            let e0 := FieldMatrix.mk (Fin 2) gf2.toFieldOps (matZero gf2.toFieldOps (m + 1)) (fun _ _ => rfl)
            let (Exists.intro _ (Exists.intro _ (Exists.intro _ (And.intro _ (And.intro _ hmk'))))) :=
              hdup e0 (Fin.mk 0 (Nat.succ_pos m)) h0_mem
            exact Nat.lt_irrefl (m + 2) hmk'.1
  have hcrit : forall N : Nat, 1 <= N -> forall a : Nat, a <= N ->
      IsKCritical (boundedSize01Class N) (cliquePlusIndepGraph a (N - a)) := by
    intro N hN a ha
    refine And.intro (fun hmem => ?_) (fun m H hsub => ?_)
    . let (Exists.intro e (And.intro he _)) := hmem
      have hlt : a + (N - a) < N := he.1
      omega
    . have hmN : m < N := by have := hsub.1; omega
      let (Exists.intro f (And.intro hinj hmap)) := hsub.2
      let M : Mat (Fin 2) m m := fun i j => if (f i).val < a && (f j).val < a then gf2.one else gf2.zero
      have hsym : IsSymmetric M := fun i j => by dsimp only [M]; rw [Bool.and_comm]
      have hrep : Represents gf2.toFieldOps M H := by
        refine And.intro hsym (fun i j hij => ?_)
        dsimp only [M]
        have hfij : Ne (f i) (f j) := fun h => hij (hinj _ _ h)
        have hadj_eq : H.adj i j = decide (Ne (f i) (f j) /\ (f i).val < a /\ (f j).val < a) := hmap i j
        by_cases hfa : (f i).val < a <;> by_cases hfb : (f j).val < a
        . have ht : H.adj i j = true := hadj_eq.trans (decide_eq_true (And.intro hfij (And.intro hfa hfb)))
          simp [hfa, hfb, ht, gf2.zero_ne_one.symm]
        . have hf : H.adj i j = false := hadj_eq.trans (decide_eq_false (fun h => hfb h.2.2))
          simp [hfa, hfb, hf]
        . have hf : H.adj i j = false := hadj_eq.trans (decide_eq_false (fun h => hfa h.2.1))
          simp [hfa, hfb, hf]
        . have hf : H.adj i j = false := hadj_eq.trans (decide_eq_false (fun h => hfa h.2.1))
          simp [hfa, hfb, hf]
      let baseCol : Fin m -> Fin 2 := fun i => if (f i).val < a then gf2.one else gf2.zero
      have hspan : forall j : Fin m, InSpan gf2.toFieldOps [baseCol] (colVec M j) := fun j => by
        by_cases hfj : (f j).val < a
        . have hcol : colVec M j = baseCol := funext fun i => by simp [colVec, M, baseCol, hfj]
          rw [hcol]; exact inSpan_of_mem gf2.toFieldOps List.mem_cons_self
        . have hcol : colVec M j = vecZero gf2.toFieldOps m := funext fun i => by
            simp [colVec, M, hfj, vecZero]
          rw [hcol]; exact inSpan_zero gf2.toFieldOps _
      have hrk1 : matRank gf2.toFieldOps M <= 1 := by
        simpa using matRank_le_spanning_length gf2.toFieldOps M [baseCol] hspan
      exact Exists.intro (FieldMatrix.mk (Fin 2) gf2.toFieldOps M hsym)
        (And.intro (And.intro hmN (Exists.intro M (Exists.intro hsym (And.intro hrk1 rfl))))
          (Exists.intro H (And.intro (Nonempty.intro (finGraphIsoId H)) hrep)))
  have hnoniso : forall N a b : Nat, 1 <= a -> a < b -> b <= N ->
      Not (Nonempty (FinGraphIso (cliquePlusIndepGraph a (N - a)) (cliquePlusIndepGraph b (N - b)))) := by
    intro N a b ha hab hb (Nonempty.intro iso)
    have hcnt := nonIsoVertexCount_iso_het iso.toFun iso.invFun iso.left_inv iso.right_inv
      (fun u v => (iso.map_adj u v).symm)
    have hb2 : 2 <= b := by omega
    have hcnt_r : nonIsoVertexCount (cliquePlusIndepGraph b (N - b)) = b :=
      nonIsoVertexCount_cliquePlusIndep_ge2 hb2
    have hcnt_l : nonIsoVertexCount (cliquePlusIndepGraph a (N - a)) =
        if a = 1 then 0 else a := by
      by_cases ha1 : a = 1
      . subst ha1; simp [nonIsoVertexCount_cliquePlusIndep_one]
      . have ha2 : 2 <= a := by omega
        simp [ha1, nonIsoVertexCount_cliquePlusIndep_ge2 ha2]
    rw [hcnt_l, hcnt_r] at hcnt
    by_cases ha1 : a = 1 <;> simp [ha1] at hcnt <;> omega
  exact And.intro heb_rk (And.intro hnot_dup (And.intro hcrit (And.intro hnoniso
    (And.intro (by omega) (hcrit 10 (by omega) 5 (by omega))))))

/-- **`GF(2)` vs. General `GF(q)` Separations:**
1. Over `GF(2)`, `Theorem 3.2`'s `6 * 2 ^ k` strictly improves on `Theorem 3.1`'s `(2 ^ k + 2) ^ 2 / 4`
   for all `k >= 5` (concrete witness at `k = 5`: `4 * 192 = 768 < 1156 = 34 ^ 2`).
2. For `k >= 1` and `q >= 3`, `Theorem 3.2`'s `GF(2)` bound `6 * 2 ^ k` is strictly smaller than the
   general `GF(q)` bound `6 * (q - 1) ^ (2 * k)` (instantiated at `gf3` and `GF4`).
3. On the zero-diagonal `K_3` matrix `matCliqueZeroDiag`, `matRank = 2` over `gf2` while
   `matRank = 3` over `gf3`. -/
theorem dingK06_gf2_vs_fq_separations :
    (forall k : Nat, 5 <= k -> 4 * (6 * 2 ^ k) < (2 ^ k + 2) ^ 2) /\
    (4 * (6 * 2 ^ 5) < (2 ^ 5 + 2) ^ 2) /\
    (forall q k : Nat, 3 <= q -> 1 <= k -> 6 * 2 ^ k < 6 * (q - 1) ^ (2 * k)) /\
    (forall k : Nat, 1 <= k ->
      6 * 2 ^ k < 6 * (gf3.elems.length - 1) ^ (2 * k) /\
      6 * 2 ^ k < 6 * (GF4.elems.length - 1) ^ (2 * k)) /\
    (matRank gf2.toFieldOps (matCliqueZeroDiag gf2.toFieldOps gf2.one 3) = 2 /\
      matRank gf3.toFieldOps (matCliqueZeroDiag gf3.toFieldOps gf3.one 3) = 3) := by
  have hq_sep : forall q k : Nat, 3 <= q -> 1 <= k -> 6 * 2 ^ k < 6 * (q - 1) ^ (2 * k) := by
    intro q k hq hk
    have h4 : 4 <= (q - 1) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega : 2 <= q - 1) (by omega : 2 <= q - 1)
    have hlt4 : 2 ^ k < 4 ^ k := by
      have hmul : 2 ^ k * 1 < 2 ^ k * 2 ^ k := by
        have h1 : 1 < 2 ^ k := Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hk)
        have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
        exact Nat.mul_lt_mul_of_pos_left h1 hpos
      have h4eq : 4 ^ k = 2 ^ k * 2 ^ k := by
        rw [show (4 : Nat) = 2 * 2 from rfl, Nat.mul_pow]
      omega
    have hle4 : 4 ^ k <= (q - 1) ^ (2 * k) := by
      rw [Nat.pow_mul]; exact Nat.pow_le_pow_left h4 k
    omega
  let M2 := matCliqueZeroDiag gf2.toFieldOps gf2.one 3
  have hc0_2 : colVec M2 0 = vecAdd gf2.toFieldOps (colVec M2 1) (colVec M2 2) := by
    dsimp only [M2]
    funext i
    revert i
    decide
  have hrk2_le : matRank gf2.toFieldOps M2 <= 2 := by
    have hsp : forall j : Fin 3, InSpan gf2.toFieldOps [colVec M2 1, colVec M2 2] (colVec M2 j) := fun j => by
      cases j with | mk jv hj =>
      match jv with
      | 0 =>
          have hj0 : (Fin.mk 0 hj : Fin 3) = 0 := rfl
          rw [hj0, hc0_2]
          exact inSpan_add gf2.toFieldOps (inSpan_of_mem gf2.toFieldOps List.mem_cons_self)
            (inSpan_of_mem gf2.toFieldOps (List.mem_cons_of_mem _ List.mem_cons_self))
      | 1 => exact inSpan_of_mem gf2.toFieldOps List.mem_cons_self
      | 2 => exact inSpan_of_mem gf2.toFieldOps (List.mem_cons_of_mem _ List.mem_cons_self)
      | _ + 3 => omega
    simpa using matRank_le_spanning_length gf2.toFieldOps M2 [colVec M2 1, colVec M2 2] hsp
  have hli2_1 : LinIndep gf2.toFieldOps [colVec M2 1] := LinIndep.cons _ [] (fun hsp => by
    have h0 := congrFun (inSpan_nil_zero gf2.toFieldOps hsp) 0
    have ho : colVec M2 1 0 = gf2.one := rfl
    rw [ho] at h0; exact gf2.zero_ne_one.symm h0) LinIndep.nil
  have hli2_21 : LinIndep gf2.toFieldOps [colVec M2 2, colVec M2 1] := by
    refine LinIndep.cons _ _ (fun hsp => ?_) hli2_1
    let (Exists.intro a (Exists.intro r (And.intro hr heq))) := (inSpan_cons_iff gf2.toFieldOps _ _ _).mp hsp
    cases hr
    have h1 := congrFun heq 1
    dsimp only [vecAdd, vecScale, vecZero, colVec] at h1
    have hz1 : M2 1 1 = gf2.zero := rfl
    have ho1 : M2 1 2 = gf2.one := rfl
    rw [hz1, ho1, gf2.mul_zero, gf2.zero_add] at h1
    exact gf2.zero_ne_one.symm h1
  have hrk2_ge : 2 <= matRank gf2.toFieldOps M2 := by
    simpa using linIndep_cols_length_le_matRank gf2.toFieldOps M2 [2, 1] (by simpa using hli2_21)
  let M3 := matCliqueZeroDiag gf3.toFieldOps gf3.one 3
  have hrk3_le : matRank gf3.toFieldOps M3 <= 3 := by
    have hsp : forall j : Fin 3,
        InSpan gf3.toFieldOps [colVec M3 0, colVec M3 1, colVec M3 2] (colVec M3 j) := fun j => by
      cases j with | mk jv hj =>
      match jv with
      | 0 => exact inSpan_of_mem gf3.toFieldOps List.mem_cons_self
      | 1 => exact inSpan_of_mem gf3.toFieldOps (List.mem_cons_of_mem _ List.mem_cons_self)
      | 2 => exact inSpan_of_mem gf3.toFieldOps (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      | _ + 3 => omega
    simpa using matRank_le_spanning_length gf3.toFieldOps M3 [colVec M3 0, colVec M3 1, colVec M3 2] hsp
  have hli3_2 : LinIndep gf3.toFieldOps [colVec M3 2] := LinIndep.cons _ [] (fun hsp => by
    have h0 := congrFun (inSpan_nil_zero gf3.toFieldOps hsp) 0
    have ho : colVec M3 2 0 = gf3.one := rfl
    rw [ho] at h0; exact gf3.zero_ne_one.symm h0) LinIndep.nil
  have hli3_12 : LinIndep gf3.toFieldOps [colVec M3 1, colVec M3 2] := by
    refine LinIndep.cons _ _ (fun hsp => ?_) hli3_2
    let (Exists.intro a (Exists.intro r (And.intro hr heq))) := (inSpan_cons_iff gf3.toFieldOps _ _ _).mp hsp
    cases hr
    have h2 := congrFun heq 2
    have h1 := congrFun heq 1
    dsimp only [vecAdd, vecScale, vecZero, colVec] at h1 h2
    have hz2 : M3 2 2 = gf3.zero := rfl
    have ho1 : M3 2 1 = gf3.one := rfl
    have hz1 : M3 1 1 = gf3.zero := rfl
    have ho2 : M3 1 2 = gf3.one := rfl
    rw [hz2, ho1, gf3.mul_zero, gf3.zero_add] at h2
    exact gf3.zero_ne_one.symm h2
  have hli3_012 : LinIndep gf3.toFieldOps [colVec M3 0, colVec M3 1, colVec M3 2] := by
    refine LinIndep.cons _ _ (fun hsp => ?_) hli3_12
    have hsym3 : forall i j : Fin 3, M3 i j = M3 j i := fun i j => by
      dsimp only [M3, matCliqueZeroDiag]; by_cases hij : i = j
      . subst hij; rfl
      . simp [hij, Ne.symm hij]
    have hrow_eq : (List.finRange 2).map (fun j : Fin 2 => rowVec M3 j.succ) = [colVec M3 1, colVec M3 2] := by
      have h1 : rowVec M3 1 = colVec M3 1 := funext fun i => hsym3 1 i
      have h2 : rowVec M3 2 = colVec M3 2 := funext fun i => hsym3 2 i
      simp [List.finRange, h1, h2]
    have hrow0 : rowVec M3 0 = colVec M3 0 := funext fun i => hsym3 0 i
    rw [<- hrow_eq, <- hrow0] at hsp
    have hz := (remark4_1_clique_c2_char gf3.toFieldOps gf3.one gf3.zero_ne_one.symm 2 (by omega)).mp hsp
    have hnz : Ne (natCastField gf3.toFieldOps 2) gf3.zero := by decide
    exact hnz hz
  have hrk3_ge : 3 <= matRank gf3.toFieldOps M3 := by
    simpa using linIndep_cols_length_le_matRank gf3.toFieldOps M3 [0, 1, 2] (by simpa using hli3_012)
  refine And.intro (fun _ hk => remark4_1_fq_growth_separation hk)
    (And.intro (by decide) (And.intro hq_sep (And.intro (fun k hk => ?_)
      (And.intro (Nat.le_antisymm hrk2_le hrk2_ge) (Nat.le_antisymm hrk3_le hrk3_ge)))))
  rw [show gf3.elems.length = 3 from by decide, show GF4.elems.length = 4 from by decide]
  exact And.intro (hq_sep 3 k (by omega) hk) (hq_sep 4 k (by omega) hk)


/-! ## Section 4: Unified Paper Bundle (`DingK06PaperBundle`) and Master Atlas -/

/-- Unified `0`-external-library formalization bundle for Ding & Kotlov (2006), *"On minimal rank
over finite fields"* (*ELA* 15:210-214), covering Sections 1-4, finite-field specializations
(`GF(2)`, `GF(3)`, `GF(4)`), concrete minimal-rank/criticality witnesses, and `[DingK06-P2-1..3]`
controls. -/
structure DingK06PaperBundle : Prop where
  sec1_fields_and_rank :
    (gf2.elems.length = 2 /\ gf3.elems.length = 3 /\ GF4.elems.length = 4) /\
    (forall {F : Type} (K : FieldOps F) {m : Nat} (L B : List (Fin m -> F)),
      LinIndep K L -> (forall v, Membership.mem L v -> InSpan K B v) -> L.length <= B.length) /\
    (forall {F : Type} (K : FieldOps F) {m n : Nat} (M : Mat F m n),
      (colBasis K M).Nodup /\ LinIndep K ((colBasis K M).map (colVec M)) /\
      forall j : Fin n, InSpan K ((colBasis K M).map (colVec M)) (colVec M j)) /\
    (forall {F : Type} (K : FieldOps F) {m n m' n' : Nat} (M : Mat F m n)
        (rm : Fin m' -> Fin m) (cm : Fin n' -> Fin n),
      matRank K (submatrix M rm cm) <= matRank K M)
  sec2_obs2_1_and_sprawling :
    (forall {F : Type} (K : FieldOps F) {n r : Nat} (M : Mat F n n),
      matRank K M <= r -> forall rowIdxs : List (Fin n),
        (rowIdxs.map (rowVec M)).Nodup -> rowIdxs.length <= (distinctEntries K M).length ^ r) /\
    (forall {c k : Nat} {Mk : MatClass}, EntryBound c Mk ->
      (forall n e, Mk n e -> matRank e.inst e.M <= k) ->
      (forall {n : Nat} {G : FinGraph n}, InGraphClass Mk G -> IsSprawling (c ^ k) G) /\
      (forall {n : Nat} {G : FinGraph n}, IsKCritical Mk G -> IsSprawling (2 * c ^ k + 1) G))
  sec2_wqo_and_thm2_5 :
    (forall (m : Nat) (seq : Nat -> Sigma (fun n : Nat => FinGraph n)),
      (forall t : Nat, IsSprawling m (seq t).2) ->
      exists sub : Nat -> Nat, (forall i j : Nat, i < j -> sub i < sub j) /\
        forall i j : Nat, i <= j -> HasInducedSubgraph (seq (sub j)).2 (seq (sub i)).2) /\
    (forall {c k : Nat} {Mk : MatClass}, EntryBound c Mk ->
      (forall n e, Mk n e -> matRank e.inst e.M <= k) ->
      exists N : Nat, forall (n : Nat) (G : FinGraph n), IsKCritical Mk G -> n <= N) /\
    (forall {c k : Nat} {Mk : MatClass}, HereditaryClass Mk -> EntryBound c Mk ->
      (forall n e, Mk n e -> matRank e.inst e.M <= k) ->
      exists N : Nat, forall (n : Nat) (G : FinGraph n),
        InGraphClass Mk G <-> forall (m : Nat) (H : FinGraph m),
          IsKCritical Mk H -> m <= N -> Not (HasInducedSubgraph G H)) /\
    (forall {F : Type} (K : FinField F) (k : Nat),
      exists N : Nat, forall (n : Nat) (G : FinGraph n),
        InGraphClass (fixedFieldClass K.toFieldOps k) G <->
          forall (m : Nat) (H : FinGraph m),
            IsKCritical (fixedFieldClass K.toFieldOps k) H -> m <= N -> Not (HasInducedSubgraph G H))
  sec3_twins_and_dagger :
    (forall {n : Nat} (G : FinGraph n) (u v w : Fin n),
      IsTwin G u u /\ (IsTwin G u v -> IsTwin G v u) /\ (IsTwin G u v -> IsTwin G v w -> IsTwin G u w)) /\
    (forall {n : Nat} (G : FinGraph (n + 1)), Not (HasTriplet G) ->
      exists v : Fin (n + 1), Not (HasTriplet (delVertex G v))) /\
    (forall {F : Type} (K : FieldOps F) (k : Nat), DuplicationClosed (fixedFieldClass K k)) /\
    (forall {Mk : MatClass}, DuplicationClosed Mk ->
      forall {n : Nat} {G : FinGraph (n + 1)}, IsKCritical Mk G -> forall (v : Fin (n + 1))
        {e : FieldMatrix n} (_ : Mk n e) {H : FinGraph n} (iso : FinGraphIso (delVertex G v) H)
        (_ : Represents e.inst e.M H) (u : Fin n), IsTwin G (finSuccAbove v u) v ->
        (G.adj (finSuccAbove v u) v = true -> e.M (iso.toFun u) (iso.toFun u) = e.inst.zero) /\
        (G.adj (finSuccAbove v u) v = false -> Ne (e.M (iso.toFun u) (iso.toFun u)) e.inst.zero))
  sec3_thm3_1 :
    (forall {c k : Nat} {Mk : MatClass}, EntryBound c Mk ->
      (forall n e, Mk n e -> matRank e.inst e.M <= k) -> DuplicationClosed Mk ->
      (c = 1 -> 1 <= k -> Not (InGraphClass Mk graphK2 /\ InGraphClass Mk graphK2Bar)) ->
      forall {n : Nat} {G : FinGraph n}, IsKCritical Mk G -> 4 * n <= (c ^ k + 2) ^ 2) /\
    (forall {c : Nat} {Mk : MatClass}, EntryBound c Mk ->
      (forall n e, Mk n e -> matRank e.inst e.M <= 1) -> DuplicationClosed Mk ->
      (c = 1 -> Not (InGraphClass Mk graphK2 /\ InGraphClass Mk graphK2Bar)) ->
      forall {n : Nat} {G : FinGraph n}, IsKCritical Mk G -> n <= 4) /\
    (forall {F : Type} (K : FinField F) (k : Nat) {n : Nat} {G : FinGraph n},
      IsKCritical (fixedFieldClass K.toFieldOps k) G -> 4 * n <= (K.elems.length ^ k + 2) ^ 2)
  sec3_thm3_2_and_cor :
    (forall {c k : Nat}, 2 <= c -> forall {Mk : MatClass}, EntryBound c Mk ->
      (forall n e, Mk n e -> matRank e.inst e.M <= k) -> DuplicationClosed Mk ->
      forall {n : Nat} {G : FinGraph n}, IsKCritical Mk G ->
        (maxTwinClassSize G <= 2 /\ n <= 2 * c ^ k + 1) \/
        (3 <= maxTwinClassSize G /\ exists r : Nat, r <= k /\
          n <= ((c - 1) ^ r + r + 1) * (c ^ (k - r) * ((c - 1) ^ r + 1) + 1))) /\
    (forall {c k : Nat}, 2 <= c -> forall {Mk : MatClass}, EntryBound c Mk ->
      (forall n e, Mk n e -> matRank e.inst e.M <= k) -> DuplicationClosed Mk ->
      forall {n : Nat} {G : FinGraph n}, IsKCritical Mk G ->
        n <= 6 * (2 ^ k + (c - 1) ^ (2 * k)) /\ (c = 2 -> n <= 6 * 2 ^ k)) /\
    (forall {F : Type} (K : FinField F) (k : Nat) {n : Nat} {G : FinGraph n},
      IsKCritical (fixedFieldClass K.toFieldOps k) G ->
      n <= 6 * (2 ^ k + (K.elems.length - 1) ^ (2 * k)) /\ (K.elems.length = 2 -> n <= 6 * 2 ^ k)) /\
    (forall {c : Nat}, 2 <= c -> forall {Mk : MatClass}, EntryBound c Mk ->
      (forall n e, Mk n e -> matRank e.inst e.M <= 2) -> DuplicationClosed Mk ->
      forall {n : Nat} {G : FinGraph n}, IsKCritical Mk G ->
        4 * n <= (c ^ 2 + 2) ^ 2 /\ n <= 6 * (4 + (c - 1) ^ 4) /\ (c = 2 -> n <= 9))
  sec4_remark4_1 :
    (forall {k : Nat} {Mk : MatClass}, DuplicationClosed Mk ->
      (forall n e, Mk n e -> matRank e.inst e.M <= k) ->
      forall {n' : Nat} {G : FinGraph (n' + 1)}, IsKCritical Mk G -> forall (v : Fin (n' + 1))
        {e : FieldMatrix n'} (_ : Mk n' e) {H : FinGraph n'} (iso : FinGraphIso (delVertex G v) H)
        (_ : Represents e.inst e.M H) (S : List (Fin n')), S.Nodup ->
        (forall s, Membership.mem S s ->
          IsTwin G (finSuccAbove v (iso.invFun s)) v /\ G.adj (finSuccAbove v (iso.invFun s)) v = false) ->
        S.length <= k) /\
    (forall {F : Type} (K : FieldOps F) (a : F), Ne a K.zero -> forall (r : Nat), 1 <= r ->
      (InSpan K ((List.finRange r).map (fun j : Fin r => rowVec (matCliqueZeroDiag K a (r + 1)) j.succ))
        (rowVec (matCliqueZeroDiag K a (r + 1)) 0) <-> natCastField K r = K.zero)) /\
    (forall (c k r t dR n : Nat) (f : Nat -> Nat -> Nat),
      t <= f r c + 1 -> dR <= c ^ (k - r) * ((c - 1) ^ r + 1) -> n <= (dR + 1) * t ->
      n <= (f r c + 1) * (c ^ (k - r) * ((c - 1) ^ r + 1) + 1)) /\
    (forall {k : Nat}, 5 <= k -> 4 * (6 * 2 ^ k) < (2 ^ k + 2) ^ 2)
  witnesses_and_controls :
    (forall k : Nat,
      (gf2.elems.length = 2 /\ gf3.elems.length = 3 /\ GF4.elems.length = 4) /\
      (forall {F : Type} (K : FieldOps F),
        IsKCritical (fixedFieldClass K 0) graphK2 /\
        (Not (MinRankLe K graphP3 1) /\ MinRankLe K graphP3 2 /\
          IsKCritical (fixedFieldClass K 1) graphP3) /\
        (Not (MinRankLe K graphK2DisjK2 1) /\ MinRankLe K graphK2DisjK2 2 /\
          IsKCritical (fixedFieldClass K 1) graphK2DisjK2) /\
        (Not (MinRankLe K graphP4 2) /\ MinRankLe K graphP4 3 /\
          IsKCritical (fixedFieldClass K 2) graphP4)) /\
      (EntryBound 2 (fixedFieldClass gf2.toFieldOps k) /\
        EntryBound 3 (fixedFieldClass gf3.toFieldOps k) /\
        EntryBound 4 (fixedFieldClass GF4.toFieldOps k))) /\
    (Not (Represents gf2.toFieldOps (dupRowCol matK2ZeroDiag 0) graphK3) /\
      RepresentsIso gf2.toFieldOps (dupRowCol matK2OneDiag 0) graphK3 /\
      maxTwinClassSize graphP4 = 1 /\
      IsKCritical mixedOneEntryClass graphP3 /\
      Not (DuplicationClosed (boundedSize01Class 10)) /\
      IsKCritical (boundedSize01Class 10) (cliquePlusIndepGraph 5 5) /\
      matRank gf2.toFieldOps (matCliqueZeroDiag gf2.toFieldOps gf2.one 3) = 2 /\
      matRank gf3.toFieldOps (matCliqueZeroDiag gf3.toFieldOps gf3.one 3) = 3)

/-- Constructive proof inhabiting `DingK06PaperBundle`. -/
theorem dingK06_paper_bundle : DingK06PaperBundle where
  sec1_fields_and_rank :=
    And.intro (And.intro (by decide) (And.intro (by decide) (by decide)))
      (And.intro (fun {_} K {_} L B hli hsp => steinitz_le K L B hli hsp)
        (And.intro (fun {_} K {_ _} M => colBasis_spec K M)
          (fun {_} K {_ _ _ _} M rm cm => matRank_submatrix_le K M rm cm)))
  sec2_obs2_1_and_sprawling :=
    And.intro (fun {_} K {_ _} M hrk rowIdxs hnd => obs2_1_distinct_rows_le K M hrk rowIdxs hnd)
      (fun {_ _ _} hc hrk => And.intro (fun {_ _} hG => cor2_2_gk_sprawling hc hrk hG)
        (fun {_ _} hcrit => cor2_2_k_critical_sprawling hc hrk hcrit))
  sec2_wqo_and_thm2_5 :=
    And.intro (fun m seq hsp => lem2_3_sprawling_ascending m seq hsp)
      (And.intro (fun {_ _ _} hc hrk => cor2_4_k_critical_order_bounded hc hrk)
        (And.intro (fun {_ _ _} hher hc hrk => thm2_5_forbidden_subgraphs hher hc hrk)
          (fun {_} K k => thm2_5_finite_field K k)))
  sec3_twins_and_dagger :=
    And.intro (fun {_} G u v w => And.intro (isTwin_refl G u)
        (And.intro (fun h => isTwin_symm G h) (fun h1 h2 => isTwin_trans G h1 h2)))
      (And.intro (fun {_} G hno => exists_delVertex_no_triplet G hno)
        (And.intro (fun {_} K k => fixedFieldClass_duplicationClosed K k)
          (fun {_} hdup {_} {_} hcrit v {_} he {_} iso hrep u htw =>
            dagger_of_kCritical hdup hcrit v he iso hrep u htw)))
  sec3_thm3_1 :=
    And.intro (fun {_ _ _} hc hrk hdup hnm {_ _} hcrit => thm3_1_order_bound hc hrk hdup hnm hcrit)
      (And.intro (fun {_ _} hc hrk hdup hnm {_ _} hcrit => cor_k_eq_1_order_bound hc hrk hdup hnm hcrit)
        (fun {_} K k {_ _} hcrit => thm3_1_finite_field K k hcrit))
  sec3_thm3_2_and_cor :=
    And.intro (fun {_ _} hc2 {_} hc hrk hdup {_ _} hcrit => thm3_2_dagger_bound hc2 hc hrk hdup hcrit)
      (And.intro (fun {_ _} hc2 {_} hc hrk hdup {_ _} hcrit =>
          And.intro (thm3_2_explicit_bound hc2 hc hrk hdup hcrit)
            ((thm3_2_sharp_bound hc2 hc hrk hdup hcrit).1))
        (And.intro (fun {_} K k {_ _} hcrit => thm3_2_finite_field K k hcrit)
          (fun {_} hc2 {_} hc hrk hdup {_ _} hcrit => cor_k_eq_2_order_bound hc2 hc hrk hdup hcrit)))
  sec4_remark4_1 :=
    And.intro (fun {_ _} hdup hrk {_ _} hcrit v {_} he {_} iso hrep S hnd hS =>
        (remark4_1_indep_twin_bound hdup hrk hcrit v he iso hrep S hnd hS).1)
      (And.intro (fun {_} K a ha r hr => remark4_1_clique_c2_char K a ha r hr)
        (And.intro remark4_1_tight_f_bound (fun {_} hk => remark4_1_fq_growth_separation hk)))
  witnesses_and_controls :=
    And.intro (fun k =>
      And.intro (And.intro (by decide) (And.intro (by decide) (by decide)))
        (And.intro (fun {_} K =>
          And.intro (isKCritical_graphK2_zero K)
            (And.intro (isKCritical_graphP3_one K)
              (And.intro (isKCritical_graphK2DisjK2_one K) (isKCritical_graphP4_two K))))
          (And.intro (gf2_witness_props k).2.2.2.2.2.1
            (And.intro (gf3_witness_props k).2.2.2.2.2.1 (gf4_witness_props k).2.2.2.2.2.2.1))))
      (And.intro dingK06_p2_1_zero_diag_guard.1.2.2.2
        (And.intro dingK06_p2_1_zero_diag_guard.2.1.2.2.1
          (And.intro dingK06_p2_2_dagger_no_division.1.2.2.2
            (And.intro dingK06_p2_3_mixed_c1_p3_control.2.2.2.2.1
              (And.intro (dingK06_non_star_counterexample.2.1 10 (by omega))
                (And.intro dingK06_non_star_counterexample.2.2.2.2.2
                  dingK06_gf2_vs_fq_separations.2.2.2.2))))))

/-- **Master Atlas (`dingK06_master_atlas`):**
Top-level synthesis theorem unifying all Section 1-4 results of Ding & Kotlov (2006), concrete
finite-field and graph witnesses, and `[DingK06-P2-1..3]` / non-`(*)` controls. -/
theorem dingK06_master_atlas : DingK06PaperBundle :=
  dingK06_paper_bundle

end PNP.DingK06
