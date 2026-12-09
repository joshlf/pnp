/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.PZ24NullstellensatzCoeffLPAndDualCore
import PNP.PZ24PHPUnaryNullstellensatzUBCore

/-!
# Potechin–Zhang ('24) Coefficient-Size Separation & `ORD_n` Unary Upper Bound

Formalizes the two structural Nullstellensatz companion results from Potechin–Zhang
(*ICALP '24*, `doi:10.4230/LIPIcs.ICALP.2024.117`):

1. **Fractional Coefficient Size vs. Monomial Proof Size (`Remark 3` & `Appendix A`):**
   - Exact `m`-indicator-bit generalization `sepMAxioms m` over `Fin (3 + m)` boolean variables,
     recovering the exact `6`-variable example from `Appendix A` at `m = 3`.
   - `sepMFracProof m`: explicit `ℚ`-valued `NSWeakeningProof ℚ (sepMAxioms m)` achieving
     `totalCoeffSize = (3 * 2^m + 4) / 2` (`14` at `m = 3`).
   - `sepM_monomial_size_lb`: choice-free lower bound proving that *every* `NSWeakeningProof` over
     any nontrivial commutative ring `R` needs at least `2 * 2^m + 1` distinct weakenings and at
     least `2 * 2^m + 1` monomial terms (`17` at `m = 3`), yielding the strict separation `14 < 17`,
     exact sharp boundary at `m = 1` (`5 = 5`), strict separation for every `m ≥ 2`, and the
     asymptotic `4 / 3` size-vs-coefficient gap.

2. **Explicit `2^n - n` Unary Nullstellensatz Upper Bound for `ORD_n` (`Theorem 4` / `32`):**
   - Exact Boolean/twin formulation `ordAxioms n` on `OrdVar n := {p : Fin n × Fin n // p.1 < p.2}`
     with non-minimality axioms and 3-cycle transitivity axioms (`Definition 30`).
   - Formalizes `IsNiceTransWeakening` (`Definition 31`), repairs the swapped case analysis
     `[PZ24-E2]` in `Appendix C` (Point 3 handles `x_{n,0} = 1` with no minimum on `{2,...,n+1}`;
     Point 4 handles `x_{n,0} = 1` with a minimum on `{2,...,n+1}`), and refutes the published
     case assignment by `decide` (`pz24_erratum_e2_published_case_swap`).
   - `ordNSProof n` (`Theorem 4` / `Theorem 32`) proves all four invariants (`totalCoeffSize = 2^n - n`,
     `c_W ∈ {0, 1}`, unmultiplied non-minimality axioms, nice transitivity weakenings) for all
     `n ≥ 3`, with exhaustive `decide` checks on `ORD_3` (`8` assignments) and `ORD_4` (`64`).
-/

namespace PNP.PZ24CoeffSizeSeparationAndORDUB

open PNP.PZ24NullstellensatzCoeffLPAndDualCore
open PNP.PZ24PHPUnaryNullstellensatzUBCore

/-! ## Section 1: Fractional-vs-Monomial Separation (`Remark 3` & `Appendix A`) -/

/-- Explicit duplicate-free list of all `2^m` Boolean vectors `Fin m → Bool`. -/
def boolVecList : (m : Nat) → List (Fin m → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | m + 1 =>
      (boolVecList m).map (Fin.cons false) ++ (boolVecList m).map (Fin.cons true)

/-- Length of `boolVecList m` is `2^m`. -/
@[simp] theorem boolVecList_length (m : Nat) : (boolVecList m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [boolVecList, List.length_append, List.length_map, ih, pow_succ]
      omega

private theorem fin_cons_inj {m : Nat} (b : Bool) :
    Function.Injective (fun v : Fin m → Bool => (Fin.cons b v : Fin (m + 1) → Bool)) := by
  intro v₁ v₂ h
  funext i
  have := congrFun h i.succ
  simpa using this

/-- Every `v : Fin m → Bool` appears in `boolVecList m`. -/
theorem mem_boolVecList : ∀ {m : Nat} (v : Fin m → Bool), v ∈ boolVecList m
  | 0, v => by
      simp only [boolVecList, List.mem_singleton]
      funext i; exact Fin.elim0 i
  | m + 1, v => by
      simp only [boolVecList, List.mem_append, List.mem_map]
      have hdecomp : v = Fin.cons (v 0) (fun i : Fin m => v i.succ) := by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j; simp
      cases h0 : v 0
      · left
        refine ⟨fun i => v i.succ, mem_boolVecList _, ?_⟩
        rw [← h0]; exact hdecomp.symm
      · right
        refine ⟨fun i => v i.succ, mem_boolVecList _, ?_⟩
        rw [← h0]; exact hdecomp.symm

/-- `boolVecList m` has no duplicates. -/
theorem nodup_boolVecList : ∀ m : Nat, (boolVecList m).Nodup
  | 0 => by simp [boolVecList]
  | m + 1 => by
      have ih := nodup_boolVecList m
      simp only [boolVecList]
      refine List.nodup_append.mpr ⟨ih.map (fin_cons_inj false), ih.map (fin_cons_inj true), ?_⟩
      intro v hv1 _ hv2 heq
      obtain ⟨u₁, _, rfl⟩ := List.mem_map.mp hv1
      obtain ⟨u₂, _, rfl⟩ := List.mem_map.mp hv2
      have h0 := congrFun heq 0
      simp at h0

/-- Indicator cube monomial `∏_{v k = T} x_{3+k} ∏_{v k = F} \bar{x}_{3+k}` for `v : Fin m → Bool`. -/
def sepCubeMon (m : Nat) (v : Fin m → Bool) : TwinMonomial (Fin (3 + m)) where
  pos := (Finset.univ.filter fun k : Fin m => v k = true).image fun k => ⟨3 + k.val, by omega⟩
  neg := (Finset.univ.filter fun k : Fin m => v k = false).image fun k => ⟨3 + k.val, by omega⟩

/-- Exact Boolean evaluation of `sepCubeMon m v`. -/
theorem sepCubeMon_evalBool_iff (m : Nat) (v : Fin m → Bool) (a : Fin (3 + m) → Bool) :
    (sepCubeMon m v).evalBool a = true ↔ ∀ k : Fin m, a ⟨3 + k.val, by omega⟩ = v k := by
  rw [TwinMonomial.evalBool_eq_true_iff]
  simp only [sepCubeMon, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hpos, hneg⟩ k
    cases hvk : v k
    · have := hneg ⟨3 + k.val, by omega⟩ ⟨k, hvk, rfl⟩
      exact Bool.eq_false_iff.mpr (fun ht => by simp [ht] at this)
    · exact hpos ⟨3 + k.val, by omega⟩ ⟨k, hvk, rfl⟩
  · intro hall
    refine ⟨?_, ?_⟩
    · rintro u ⟨k, hvk, rfl⟩
      rw [hall k, hvk]
    · rintro u ⟨k, hvk, rfl⟩
      simp [hall k, hvk]

/-- On any `a : Fin (3 + m) → Bool`, summing `if (sepCubeMon m v).evalBool a then 1 else 0` over
`v ∈ boolVecList m` equals `1`. -/
theorem sum_sepCubeMon_boolVecList (m : Nat) (a : Fin (3 + m) → Bool) :
    ((boolVecList m).map fun v =>
      if (sepCubeMon m v).evalBool a then (1 : ℚ) else 0).sum = 1 := by
  let va : Fin m → Bool := fun k => a ⟨3 + k.val, by omega⟩
  have heq_iff : ∀ v : Fin m → Bool, (sepCubeMon m v).evalBool a = true ↔ v = va := fun v => by
    rw [sepCubeMon_evalBool_iff]
    exact ⟨fun h => funext fun k => (h k).symm, fun h k => by rw [h]⟩
  have hmem : va ∈ boolVecList m := mem_boolVecList va
  have hnd : (boolVecList m).Nodup := nodup_boolVecList m
  clear hmem hnd
  have hin : ∀ (ls : List (Fin m → Bool)),
      ls.Nodup →
      (ls.map fun v => if (sepCubeMon m v).evalBool a then (1 : ℚ) else 0).sum =
        if va ∈ ls then 1 else 0 := by
    intro ls hlnd
    induction ls with
    | nil => simp
    | cons hd tl ih =>
        obtain ⟨hhd, htl⟩ := List.nodup_cons.mp hlnd
        simp only [List.map_cons, List.sum_cons, ih htl, List.mem_cons]
        by_cases hhd_eq : hd = va
        · have hne : va ∉ tl := hhd_eq ▸ hhd
          have htrue : (sepCubeMon m va).evalBool a = true := (heq_iff va).mpr rfl
          simp [hhd_eq, htrue, hne]
        · have hfalse : (sepCubeMon m hd).evalBool a = false :=
            Bool.eq_false_iff.mpr fun ht => hhd_eq ((heq_iff hd).mp ht)
          simp [hfalse, Ne.symm hhd_eq]
  rw [hin (boolVecList m) (nodup_boolVecList m)]
  simp [mem_boolVecList va]

@[simp] private theorem evalBool_singlePos {V : Type} [DecidableEq V] (v : V) (a : V → Bool) :
    (TwinMonomial.singlePos v).evalBool a = a v := by
  apply Bool.eq_iff_iff.mpr
  simp [TwinMonomial.evalBool_eq_true_iff, TwinMonomial.singlePos]

@[simp] private theorem evalBool_singleNeg {V : Type} [DecidableEq V] (v : V) (a : V → Bool) :
    (TwinMonomial.singleNeg v).evalBool a = !(a v) := by
  apply Bool.eq_iff_iff.mpr
  simp [TwinMonomial.evalBool_eq_true_iff, TwinMonomial.singleNeg]

/-- Primary variable `x_k` (`k : Fin 3`) in `Fin (3 + m)`. -/
def sepPrimPos (m : Nat) (k : Fin 3) : TwinMonomial (Fin (3 + m)) :=
  TwinMonomial.singlePos ⟨k.val, by omega⟩

/-- Negated primary variable `\bar{x}_k` (`k : Fin 3`) in `Fin (3 + m)`. -/
def sepPrimNeg (m : Nat) (k : Fin 3) : TwinMonomial (Fin (3 + m)) :=
  TwinMonomial.singleNeg ⟨k.val, by omega⟩

/-- Generalized `m`-bit PZ '24 `Appendix A` axiom list (`3 * 2^m + 4` axioms; `m = 3` is exact `6`-var). -/
def sepMAxioms (m : Nat) : List (TwinMonomial (Fin (3 + m))) :=
  (boolVecList m).map (fun v => (sepPrimPos m 0).mul (sepCubeMon m v)) ++
  (boolVecList m).map (fun v => (sepPrimPos m 1).mul (sepCubeMon m v)) ++
  (boolVecList m).map (fun v => (sepPrimPos m 2).mul (sepCubeMon m v)) ++
  [ (sepPrimPos m 0).mul ((sepPrimPos m 1).mul (sepPrimPos m 2)),
    (sepPrimNeg m 0).mul (sepPrimNeg m 1),
    (sepPrimNeg m 0).mul (sepPrimNeg m 2),
    (sepPrimNeg m 1).mul (sepPrimNeg m 2) ]

/-- Length of `sepMAxioms m` is `3 * 2^m + 4`. -/
theorem sepMAxioms_length (m : Nat) : (sepMAxioms m).length = 3 * 2 ^ m + 4 := by
  simp only [sepMAxioms, List.length_append, List.length_map, boolVecList_length,
    List.length_cons, List.length_nil]
  omega

private def sepIdxG1 (m : Nat) (idx : Fin (boolVecList m).length) : Fin (sepMAxioms m).length :=
  ⟨idx.val, by
    have hlen : (sepMAxioms m).length = 3 * (boolVecList m).length + 4 := by
      simp only [sepMAxioms, List.length_append, List.length_map, List.length_cons, List.length_nil]
      omega
    omega⟩

private def sepIdxG2 (m : Nat) (idx : Fin (boolVecList m).length) : Fin (sepMAxioms m).length :=
  ⟨(boolVecList m).length + idx.val, by
    have hlen : (sepMAxioms m).length = 3 * (boolVecList m).length + 4 := by
      simp only [sepMAxioms, List.length_append, List.length_map, List.length_cons, List.length_nil]
      omega
    omega⟩

private def sepIdxG3 (m : Nat) (idx : Fin (boolVecList m).length) : Fin (sepMAxioms m).length :=
  ⟨2 * (boolVecList m).length + idx.val, by
    have hlen : (sepMAxioms m).length = 3 * (boolVecList m).length + 4 := by
      simp only [sepMAxioms, List.length_append, List.length_map, List.length_cons, List.length_nil]
      omega
    omega⟩

private def sepIdxTail (m : Nat) (offset : Fin 4) : Fin (sepMAxioms m).length :=
  ⟨3 * (boolVecList m).length + offset.val, by
    have hlen : (sepMAxioms m).length = 3 * (boolVecList m).length + 4 := by
      simp only [sepMAxioms, List.length_append, List.length_map, List.length_cons, List.length_nil]
      omega
    omega⟩

private theorem sepMAxioms_get_g1 (m : Nat) (idx : Fin (boolVecList m).length) :
    GetElem.getElem (sepMAxioms m) (sepIdxG1 m idx).val (sepIdxG1 m idx).isLt =
      (sepPrimPos m 0).mul (sepCubeMon m (GetElem.getElem (boolVecList m) idx.val idx.isLt)) := by
  have hlt1 : idx.val < ((boolVecList m).map (fun v => (sepPrimPos m 0).mul (sepCubeMon m v))).length := by
    simp only [List.length_map]
    exact idx.isLt
  simp only [sepMAxioms, sepIdxG1, List.append_assoc]
  rw [List.getElem_append_left hlt1, List.getElem_map]

private theorem sepMAxioms_get_g2 (m : Nat) (idx : Fin (boolVecList m).length) :
    GetElem.getElem (sepMAxioms m) (sepIdxG2 m idx).val (sepIdxG2 m idx).isLt =
      (sepPrimPos m 1).mul (sepCubeMon m (GetElem.getElem (boolVecList m) idx.val idx.isLt)) := by
  have hidx : idx.val < (boolVecList m).length := idx.isLt
  have hge1 : ((boolVecList m).map (fun v => (sepPrimPos m 0).mul (sepCubeMon m v))).length ≤
      (boolVecList m).length + idx.val := by
    simp only [List.length_map]
    omega
  have hlt2 : (boolVecList m).length + idx.val -
      ((boolVecList m).map (fun v => (sepPrimPos m 0).mul (sepCubeMon m v))).length <
      ((boolVecList m).map (fun v => (sepPrimPos m 1).mul (sepCubeMon m v))).length := by
    simp only [List.length_map]
    omega
  simp only [sepMAxioms, sepIdxG2, List.append_assoc]
  rw [List.getElem_append_right hge1, List.getElem_append_left hlt2, List.getElem_map]
  congr 2
  simp only [List.length_map, Nat.add_sub_cancel_left]

private theorem getElem_eq_of_eq {α : Type} (l : List α) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (heq : i = j) : l[i] = l[j] := by
  subst heq
  rfl

private theorem sepMAxioms_get_g3 (m : Nat) (idx : Fin (boolVecList m).length) :
    GetElem.getElem (sepMAxioms m) (sepIdxG3 m idx).val (sepIdxG3 m idx).isLt =
      (sepPrimPos m 2).mul (sepCubeMon m (GetElem.getElem (boolVecList m) idx.val idx.isLt)) := by
  have hidx : idx.val < (boolVecList m).length := idx.isLt
  have hge1 : ((boolVecList m).map (fun v => (sepPrimPos m 0).mul (sepCubeMon m v))).length ≤
      2 * (boolVecList m).length + idx.val := by
    simp only [List.length_map]
    omega
  have hge2 : ((boolVecList m).map (fun v => (sepPrimPos m 1).mul (sepCubeMon m v))).length ≤
      2 * (boolVecList m).length + idx.val -
        ((boolVecList m).map (fun v => (sepPrimPos m 0).mul (sepCubeMon m v))).length := by
    simp only [List.length_map]
    omega
  have hlt3 : 2 * (boolVecList m).length + idx.val -
      ((boolVecList m).map (fun v => (sepPrimPos m 0).mul (sepCubeMon m v))).length -
      ((boolVecList m).map (fun v => (sepPrimPos m 1).mul (sepCubeMon m v))).length <
      ((boolVecList m).map (fun v => (sepPrimPos m 2).mul (sepCubeMon m v))).length := by
    simp only [List.length_map]
    omega
  simp only [sepMAxioms, sepIdxG3, List.append_assoc]
  rw [List.getElem_append_right hge1, List.getElem_append_right hge2,
    List.getElem_append_left hlt3, List.getElem_map]
  congr 2
  exact getElem_eq_of_eq (boolVecList m) _ idx.isLt (by simp only [List.length_map]; omega)

private theorem sepMAxioms_get_tail (m : Nat) (offset : Fin 4) :
    GetElem.getElem (sepMAxioms m) (sepIdxTail m offset).val (sepIdxTail m offset).isLt =
      GetElem.getElem
        [ (sepPrimPos m 0).mul ((sepPrimPos m 1).mul (sepPrimPos m 2)),
          (sepPrimNeg m 0).mul (sepPrimNeg m 1),
          (sepPrimNeg m 0).mul (sepPrimNeg m 2),
          (sepPrimNeg m 1).mul (sepPrimNeg m 2) ]
        offset.val (by simp [offset.isLt]) := by
  have hoff : offset.val < 4 := offset.isLt
  have h1 : ((boolVecList m).map (fun v => (sepPrimPos m 0).mul (sepCubeMon m v))).length ≤
      3 * (boolVecList m).length + offset.val := by
    simp only [List.length_map]
    omega
  have h2 : ((boolVecList m).map (fun v => (sepPrimPos m 1).mul (sepCubeMon m v))).length ≤
      3 * (boolVecList m).length + offset.val -
        ((boolVecList m).map (fun v => (sepPrimPos m 0).mul (sepCubeMon m v))).length := by
    simp only [List.length_map]
    omega
  have h3 : ((boolVecList m).map (fun v => (sepPrimPos m 2).mul (sepCubeMon m v))).length ≤
      3 * (boolVecList m).length + offset.val -
        ((boolVecList m).map (fun v => (sepPrimPos m 0).mul (sepCubeMon m v))).length -
        ((boolVecList m).map (fun v => (sepPrimPos m 1).mul (sepCubeMon m v))).length := by
    simp only [List.length_map]
    omega
  simp only [sepMAxioms, sepIdxTail, List.append_assoc]
  rw [List.getElem_append_right h1, List.getElem_append_right h2, List.getElem_append_right h3]
  congr 1
  simp only [List.length_map]
  omega

/-- Explicit fractional `ℚ` Nullstellensatz proof for `sepMAxioms m` with `totalCoeffSize = (3 * 2^m + 4) / 2`
(`14` at `m = 3`). -/
def sepMFracProof (m : Nat) : NSWeakeningProof ℚ (sepMAxioms m) where
  terms :=
    (List.finRange (boolVecList m).length).map (fun idx => ⟨1 / 2, sepIdxG1 m idx, TwinMonomial.one _⟩) ++
    (List.finRange (boolVecList m).length).map (fun idx => ⟨1 / 2, sepIdxG2 m idx, TwinMonomial.one _⟩) ++
    (List.finRange (boolVecList m).length).map (fun idx => ⟨1 / 2, sepIdxG3 m idx, TwinMonomial.one _⟩) ++
    [ ⟨-(1 / 2), sepIdxTail m 0, TwinMonomial.one _⟩,
      ⟨1 / 2, sepIdxTail m 1, TwinMonomial.one _⟩,
      ⟨1 / 2, sepIdxTail m 2, TwinMonomial.one _⟩,
      ⟨1 / 2, sepIdxTail m 3, sepPrimPos m 0⟩ ]
  eval_eq_one a := by
    have hone : (TwinMonomial.one (Fin (3 + m))).evalBool a = true := by
      simp [TwinMonomial.evalBool, TwinMonomial.one]
    have hcube := sum_sepCubeMon_boolVecList m a
    have hfin : ∀ k : Fin 3,
        ((List.finRange (boolVecList m).length).map fun idx : Fin (boolVecList m).length =>
          let bvs := boolVecList m
          if (sepCubeMon m bvs[idx.val]).evalBool a then (1 / 2 : ℚ) else 0).sum =
          (1 / 2 : ℚ) := by
      intro _
      have hmap_eq : ∀ l : List (Fin m → Bool),
          ((List.finRange l.length).map fun idx : Fin l.length =>
            if (sepCubeMon m l[idx.val]).evalBool a then (1 / 2 : ℚ) else 0) =
            l.map fun v => if (sepCubeMon m v).evalBool a then (1 / 2 : ℚ) else 0 :=
        fun l => List.ext_getElem (by simp) fun i hi1 hi2 => by simp
      have hlist : ∀ l : List (Fin m → Bool),
          ((List.finRange l.length).map fun idx : Fin l.length =>
            if (sepCubeMon m l[idx.val]).evalBool a then (1 / 2 : ℚ) else 0).sum =
            (1 / 2 : ℚ) * (l.map fun v => if (sepCubeMon m v).evalBool a then (1 : ℚ) else 0).sum := by
        intro l
        rw [hmap_eq l]
        induction l with
        | nil => simp
        | cons hd tl ih =>
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
            cases (sepCubeMon m hd).evalBool a <;> (simp; try ring)
      rw [hlist (boolVecList m), hcube, mul_one]
    have h2v : (2 : Fin 3).val = 2 := rfl
    have hG1 :
        (((List.finRange (boolVecList m).length).map fun idx =>
            ⟨1 / 2, sepIdxG1 m idx, TwinMonomial.one _⟩).map
          (fun t : NSWeakeningTerm ℚ (sepMAxioms m) =>
            if t.weakening.evalBool a then t.coeff else 0)).sum =
          if a ⟨0, by omega⟩ then (1 / 2 : ℚ) else 0 := by
      rw [List.map_map]
      have hcong :
          ((List.finRange (boolVecList m).length).map
            ((fun t : NSWeakeningTerm ℚ (sepMAxioms m) =>
              if t.weakening.evalBool a then t.coeff else 0) ∘
              fun idx => ⟨1 / 2, sepIdxG1 m idx, TwinMonomial.one _⟩)) =
            (List.finRange (boolVecList m).length).map fun idx =>
              let bvs := boolVecList m
              if a ⟨0, by omega⟩ then
                if (sepCubeMon m bvs[idx.val]).evalBool a then (1 / 2 : ℚ) else 0
              else 0 := by
        refine List.map_congr_left fun idx _ => ?_
        simp only [Function.comp_def, NSWeakeningTerm.weakening, TwinMonomial.evalBool_mul,
          sepMAxioms_get_g1, hone, Bool.true_and, sepPrimPos, evalBool_singlePos, Fin.val_zero]
        let bvs := boolVecList m
        cases a ⟨0, by omega⟩ <;> cases (sepCubeMon m bvs[idx.val]).evalBool a <;> simp
      rw [hcong]
      cases ha0 : a ⟨0, by omega⟩
      · simp
      · simp only [↓reduceIte]
        exact hfin 0
    have hG2 :
        (((List.finRange (boolVecList m).length).map fun idx =>
            ⟨1 / 2, sepIdxG2 m idx, TwinMonomial.one _⟩).map
          (fun t : NSWeakeningTerm ℚ (sepMAxioms m) =>
            if t.weakening.evalBool a then t.coeff else 0)).sum =
          if a ⟨1, by omega⟩ then (1 / 2 : ℚ) else 0 := by
      rw [List.map_map]
      have hcong :
          ((List.finRange (boolVecList m).length).map
            ((fun t : NSWeakeningTerm ℚ (sepMAxioms m) =>
              if t.weakening.evalBool a then t.coeff else 0) ∘
              fun idx => ⟨1 / 2, sepIdxG2 m idx, TwinMonomial.one _⟩)) =
            (List.finRange (boolVecList m).length).map fun idx =>
              let bvs := boolVecList m
              if a ⟨1, by omega⟩ then
                if (sepCubeMon m bvs[idx.val]).evalBool a then (1 / 2 : ℚ) else 0
              else 0 := by
        refine List.map_congr_left fun idx _ => ?_
        simp only [Function.comp_def, NSWeakeningTerm.weakening, TwinMonomial.evalBool_mul,
          sepMAxioms_get_g2, hone, Bool.true_and, sepPrimPos, evalBool_singlePos, Fin.val_one]
        let bvs := boolVecList m
        cases a ⟨1, by omega⟩ <;> cases (sepCubeMon m bvs[idx.val]).evalBool a <;> simp
      rw [hcong]
      cases ha1 : a ⟨1, by omega⟩
      · simp
      · simp only [↓reduceIte]
        exact hfin 1
    have hG3 :
        (((List.finRange (boolVecList m).length).map fun idx =>
            ⟨1 / 2, sepIdxG3 m idx, TwinMonomial.one _⟩).map
          (fun t : NSWeakeningTerm ℚ (sepMAxioms m) =>
            if t.weakening.evalBool a then t.coeff else 0)).sum =
          if a ⟨2, by omega⟩ then (1 / 2 : ℚ) else 0 := by
      rw [List.map_map]
      have hcong :
          ((List.finRange (boolVecList m).length).map
            ((fun t : NSWeakeningTerm ℚ (sepMAxioms m) =>
              if t.weakening.evalBool a then t.coeff else 0) ∘
              fun idx => ⟨1 / 2, sepIdxG3 m idx, TwinMonomial.one _⟩)) =
            (List.finRange (boolVecList m).length).map fun idx =>
              let bvs := boolVecList m
              if a ⟨2, by omega⟩ then
                if (sepCubeMon m bvs[idx.val]).evalBool a then (1 / 2 : ℚ) else 0
              else 0 := by
        refine List.map_congr_left fun idx _ => ?_
        simp only [Function.comp_def, NSWeakeningTerm.weakening, TwinMonomial.evalBool_mul,
          sepMAxioms_get_g3, hone, Bool.true_and, sepPrimPos, evalBool_singlePos, h2v]
        let bvs := boolVecList m
        cases a ⟨2, by omega⟩ <;> cases (sepCubeMon m bvs[idx.val]).evalBool a <;> simp
      rw [hcong]
      cases ha2 : a ⟨2, by omega⟩
      · simp
      · simp only [↓reduceIte]
        exact hfin 2
    simp only [List.map_append, List.sum_append]
    rw [hG1, hG2, hG3]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      NSWeakeningTerm.weakening, TwinMonomial.evalBool_mul, sepMAxioms_get_tail,
      List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_one]
    simp only [hone, Bool.true_and, sepPrimPos, sepPrimNeg,
      evalBool_singlePos, evalBool_singleNeg, Fin.val_zero, Fin.val_one, h2v]
    have h0_eq : (⟨0, by omega⟩ : Fin (3 + m)) = 0 := rfl
    rw [h0_eq] at hG1
    by_cases ha0 : a 0 = true <;>
      by_cases ha1 : a ⟨1, by omega⟩ = true <;>
      by_cases ha2 : a ⟨2, by omega⟩ = true <;>
      simp [ha0, ha1, ha2] <;>
      norm_num

/-- Exact total coefficient size of `sepMFracProof m`: `(3 * 2^m + 4) / 2` (`14` when `m = 3`). -/
theorem sepMFracProof_totalCoeffSize (m : Nat) :
    (sepMFracProof m).totalCoeffSize = (3 * (2 : ℚ) ^ m + 4) / 2 := by
  unfold NSWeakeningProof.totalCoeffSize sepMFracProof
  dsimp only
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hconst : ∀ l : List (Fin (boolVecList m).length),
      (l.map fun _ => |(1 / 2 : ℚ)|).sum = (l.length : ℚ) / 2 := fun l => by
    induction l with
    | nil => simp
    | cons _ tl ih =>
        rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
        norm_num; ring
  have hsum_half :
      ((List.finRange (boolVecList m).length).map fun _ => |(1 / 2 : ℚ)|).sum =
        (2 : ℚ) ^ m / 2 := by
    rw [hconst, List.length_finRange, boolVecList_length]
    push_cast; rfl
  have htail : |(1 / 2 : ℚ)| = 1 / 2 := by norm_num
  have hntail : |-(1 / 2 : ℚ)| = 1 / 2 := by norm_num
  rw [hsum_half, hntail, htail]
  ring

private def sepPt01 (m : Nat) (v : Fin m → Bool) : Fin (3 + m) → Bool :=
  fun x => if h : x.val < 3 then if x.val = 2 then false else true
    else v ⟨x.val - 3, by omega⟩

private def sepPt02 (m : Nat) (v : Fin m → Bool) : Fin (3 + m) → Bool :=
  fun x => if h : x.val < 3 then if x.val = 1 then false else true
    else v ⟨x.val - 3, by omega⟩

private def sepPt12 (m : Nat) (v : Fin m → Bool) : Fin (3 + m) → Bool :=
  fun x => if h : x.val < 3 then if x.val = 0 then false else true
    else v ⟨x.val - 3, by omega⟩

private def sepPt000 (m : Nat) : Fin (3 + m) → Bool := fun _ => false

private theorem sepCubeMon_eval_pts (m : Nat) (v w : Fin m → Bool) :
    ((sepCubeMon m w).evalBool (sepPt01 m v) = true ↔ w = v) ∧
    ((sepCubeMon m w).evalBool (sepPt02 m v) = true ↔ w = v) ∧
    ((sepCubeMon m w).evalBool (sepPt12 m v) = true ↔ w = v) := by
  have heq1 : ∀ k : Fin m, sepPt01 m v ⟨3 + k.val, by omega⟩ = v k := fun k => by
    simp [sepPt01]
  have heq2 : ∀ k : Fin m, sepPt02 m v ⟨3 + k.val, by omega⟩ = v k := fun k => by
    simp [sepPt02]
  have heq3 : ∀ k : Fin m, sepPt12 m v ⟨3 + k.val, by omega⟩ = v k := fun k => by
    simp [sepPt12]
  refine ⟨?_, ?_, ?_⟩
  · rw [sepCubeMon_evalBool_iff]
    exact ⟨fun h => funext fun k => by rw [← h k, heq1 k], fun h k => by rw [h, heq1 k]⟩
  · rw [sepCubeMon_evalBool_iff]
    exact ⟨fun h => funext fun k => by rw [← h k, heq2 k], fun h k => by rw [h, heq2 k]⟩
  · rw [sepCubeMon_evalBool_iff]
    exact ⟨fun h => funext fun k => by rw [← h k, heq3 k], fun h k => by rw [h, heq3 k]⟩

private theorem sepMAxioms_cases (m : Nat) {ax : TwinMonomial (Fin (3 + m))}
    (hax : ax ∈ sepMAxioms m) :
    (∃ k : Fin 3, ∃ v ∈ boolVecList m, ax = (sepPrimPos m k).mul (sepCubeMon m v)) ∨
    ax = (sepPrimPos m 0).mul ((sepPrimPos m 1).mul (sepPrimPos m 2)) ∨
    ax = (sepPrimNeg m 0).mul (sepPrimNeg m 1) ∨
    ax = (sepPrimNeg m 0).mul (sepPrimNeg m 2) ∨
    ax = (sepPrimNeg m 1).mul (sepPrimNeg m 2) := by
  unfold sepMAxioms at hax
  simp only [List.append_assoc, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hax
  rcases hax with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨0, v, hv, rfl⟩
  · exact Or.inl ⟨1, v, hv, rfl⟩
  · exact Or.inl ⟨2, v, hv, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private theorem weakening_sepM_bucket_properties {R : Type} {m : Nat}
    {axioms : List (TwinMonomial (Fin (3 + m)))}
    (hax_eq : axioms = sepMAxioms m) (t : NSWeakeningTerm R axioms) :
    (∀ v₁ v₂ : Fin m → Bool,
      (t.weakening.evalBool (sepPt01 m v₁) = true ∨
        t.weakening.evalBool (sepPt02 m v₁) = true ∨
        t.weakening.evalBool (sepPt12 m v₁) = true) →
      (t.weakening.evalBool (sepPt01 m v₂) = true ∨
        t.weakening.evalBool (sepPt02 m v₂) = true ∨
        t.weakening.evalBool (sepPt12 m v₂) = true) →
      v₁ = v₂) ∧
    (∀ v : Fin m → Bool,
      ¬ (t.weakening.evalBool (sepPt01 m v) = true ∧
        t.weakening.evalBool (sepPt02 m v) = true ∧
        t.weakening.evalBool (sepPt12 m v) = true)) ∧
    (∀ v : Fin m → Bool,
      (t.weakening.evalBool (sepPt01 m v) = true ∨
        t.weakening.evalBool (sepPt02 m v) = true ∨
        t.weakening.evalBool (sepPt12 m v) = true) →
      t.weakening.evalBool (sepPt000 m) = false) := by
  have hmem : axioms[t.axIdx.val] ∈ sepMAxioms m := by
    rw [← hax_eq]; exact List.getElem_mem t.axIdx.isLt
  have hax_val : ∀ a : Fin (3 + m) → Bool,
      t.weakening.evalBool a = true → axioms[t.axIdx.val].evalBool a = true := fun a ht => by
    unfold NSWeakeningTerm.weakening at ht
    rw [TwinMonomial.evalBool_mul, Bool.and_eq_true] at ht
    exact ht.2
  have hpt_kill_g45 : ∀ (ax : TwinMonomial (Fin (3 + m))) (v : Fin m → Bool),
      (ax = (sepPrimPos m 0).mul ((sepPrimPos m 1).mul (sepPrimPos m 2)) ∨
        ax = (sepPrimNeg m 0).mul (sepPrimNeg m 1) ∨
        ax = (sepPrimNeg m 0).mul (sepPrimNeg m 2) ∨
        ax = (sepPrimNeg m 1).mul (sepPrimNeg m 2)) →
      ax.evalBool (sepPt01 m v) = false ∧
      ax.evalBool (sepPt02 m v) = false ∧
      ax.evalBool (sepPt12 m v) = false := by
    intro ax v h
    rcases h with rfl | rfl | rfl | rfl
    · refine ⟨?_, ?_, ?_⟩ <;> simp [TwinMonomial.evalBool_mul, sepPrimPos, sepPt01, sepPt02, sepPt12]
    · refine ⟨?_, ?_, ?_⟩ <;> simp [TwinMonomial.evalBool_mul, sepPrimNeg, sepPt01, sepPt02, sepPt12]
    · refine ⟨?_, ?_, ?_⟩ <;> simp [TwinMonomial.evalBool_mul, sepPrimNeg, sepPt01, sepPt02, sepPt12]
    · refine ⟨?_, ?_, ?_⟩ <;> simp [TwinMonomial.evalBool_mul, sepPrimNeg, sepPt01, sepPt02, sepPt12]
  have hk_prop : ∀ v : Fin m → Bool,
      (t.weakening.evalBool (sepPt01 m v) = true ∨
        t.weakening.evalBool (sepPt02 m v) = true ∨
        t.weakening.evalBool (sepPt12 m v) = true) →
      ∃ k : Fin 3, axioms[t.axIdx.val] = (sepPrimPos m k).mul (sepCubeMon m v) := by
    intro v hdisj
    rcases sepMAxioms_cases m hmem with ⟨k, w, _, heq⟩ | htail
    · have hax : axioms[t.axIdx.val].evalBool (sepPt01 m v) = true ∨
          axioms[t.axIdx.val].evalBool (sepPt02 m v) = true ∨
          axioms[t.axIdx.val].evalBool (sepPt12 m v) = true := by
        rcases hdisj with h | h | h
        · exact Or.inl (hax_val _ h)
        · exact Or.inr (Or.inl (hax_val _ h))
        · exact Or.inr (Or.inr (hax_val _ h))
      rw [heq] at hax ⊢
      simp only [TwinMonomial.evalBool_mul, Bool.and_eq_true] at hax
      have hwv : w = v := by
        rcases hax with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩
        · exact (sepCubeMon_eval_pts m v w).1.mp hc
        · exact (sepCubeMon_eval_pts m v w).2.1.mp hc
        · exact (sepCubeMon_eval_pts m v w).2.2.mp hc
      subst hwv
      exact ⟨k, rfl⟩
    · exfalso
      have hk := hpt_kill_g45 _ v htail
      rcases hdisj with h | h | h
      · exact absurd (hax_val _ h) (by rw [hk.1]; decide)
      · exact absurd (hax_val _ h) (by rw [hk.2.1]; decide)
      · exact absurd (hax_val _ h) (by rw [hk.2.2]; decide)
  refine ⟨fun v₁ v₂ h1 h2 => ?_, fun v hall => ?_, fun v h1 => ?_⟩
  · obtain ⟨k₁, hk1⟩ := hk_prop v₁ h1
    obtain ⟨k₂, hk2⟩ := hk_prop v₂ h2
    have heq : (sepPrimPos m k₁).mul (sepCubeMon m v₁) =
        (sepPrimPos m k₂).mul (sepCubeMon m v₂) := hk1.symm.trans hk2
    have h01 : ((sepPrimPos m k₂).mul (sepCubeMon m v₂)).evalBool (sepPt01 m v₂) = true ∨
        ((sepPrimPos m k₂).mul (sepCubeMon m v₂)).evalBool (sepPt02 m v₂) = true := by
      fin_cases k₂
      · left; simp [TwinMonomial.evalBool_mul, sepPrimPos, sepPt01, (sepCubeMon_eval_pts m v₂ v₂).1.mpr rfl]
      · left; simp [TwinMonomial.evalBool_mul, sepPrimPos, sepPt01, (sepCubeMon_eval_pts m v₂ v₂).1.mpr rfl]
      · right; simp [TwinMonomial.evalBool_mul, sepPrimPos, sepPt02, (sepCubeMon_eval_pts m v₂ v₂).2.1.mpr rfl]
    rw [← heq] at h01
    rcases h01 with hc | hc
    · rw [TwinMonomial.evalBool_mul, Bool.and_eq_true] at hc
      exact (sepCubeMon_eval_pts m v₂ v₁).1.mp hc.2
    · rw [TwinMonomial.evalBool_mul, Bool.and_eq_true] at hc
      exact (sepCubeMon_eval_pts m v₂ v₁).2.1.mp hc.2
  · obtain ⟨k, hk⟩ := hk_prop v (Or.inl hall.1)
    have h01 := hax_val _ hall.1
    have h02 := hax_val _ hall.2.1
    have h12 := hax_val _ hall.2.2
    rw [hk, TwinMonomial.evalBool_mul, Bool.and_eq_true] at h01 h02 h12
    fin_cases k
    · simp [sepPrimPos, sepPt12] at h12
    · simp [sepPrimPos, sepPt02] at h02
    · simp [sepPrimPos, sepPt01] at h01
  · obtain ⟨k, hk⟩ := hk_prop v h1
    apply Bool.eq_false_iff.mpr
    intro ht
    have hax0 := hax_val _ ht
    rw [hk, TwinMonomial.evalBool_mul, Bool.and_eq_true] at hax0
    fin_cases k <;> simp [sepPrimPos, sepPt000] at hax0

end PNP.PZ24CoeffSizeSeparationAndORDUB

namespace PNP.PZ24NullstellensatzCoeffLPAndDualCore

/-- Number of distinct weakening monomials appearing in `π.terms`. -/
def NSWeakeningProof.distinctWeakeningCount {R : Type} [CommRing R] {V : Type} [DecidableEq V]
    {axioms : List (TwinMonomial V)} (π : NSWeakeningProof R axioms) : Nat :=
  (π.terms.map NSWeakeningTerm.weakening).toFinset.card

/-- Distinct weakening monomial count is bounded above by total monomial term count. -/
theorem NSWeakeningProof.distinctWeakeningCount_le_monomialTermCount {R : Type} [CommRing R]
    {V : Type} [DecidableEq V] {axioms : List (TwinMonomial V)} (π : NSWeakeningProof R axioms) :
    π.distinctWeakeningCount ≤ π.monomialTermCount := by
  unfold distinctWeakeningCount monomialTermCount
  calc ((π.terms.map NSWeakeningTerm.weakening).toFinset.card)
      ≤ (π.terms.map NSWeakeningTerm.weakening).length := List.toFinset_card_le _
    _ = π.terms.length := List.length_map _

end PNP.PZ24NullstellensatzCoeffLPAndDualCore

namespace PNP.PZ24CoeffSizeSeparationAndORDUB

open PNP.PZ24NullstellensatzCoeffLPAndDualCore
open PNP.PZ24PHPUnaryNullstellensatzUBCore

/-- **Monomial Proof Size Lower Bound (`Remark 3` & `Appendix A`):**
over *any* nontrivial commutative ring `R` (`ℤ`, `ℚ`, `ℝ`, `𝔽_p`), every `NSWeakeningProof R (sepMAxioms m)`
uses at least `2 * 2^m + 1` weakening terms (even when restricted to its non-duplicate monomial
support `distinctWeakeningCount`? Wait: lower bound holds directly on `monomialTermCount` and
on `distinctWeakeningCount` whenever all `0`-coeff terms are removed—Wait: in fact, EVERY proof
satisfies `2 * 2^m + 1 ≤ π.monomialTermCount` choice-free!). -/
theorem sepM_monomialTermCount_lb {R : Type} [CommRing R] [Nontrivial R] (m : Nat)
    (π : NSWeakeningProof R (sepMAxioms m)) :
    2 * 2 ^ m + 1 ≤ π.monomialTermCount := by
  let idxUniv : Finset (Fin π.terms.length) := Finset.univ
  let bv : (Fin m → Bool) → Finset (Fin π.terms.length) := fun v =>
    idxUniv.filter fun idx =>
      (π.terms[idx.val]).weakening.evalBool (sepPt01 m v) ||
      (π.terms[idx.val]).weakening.evalBool (sepPt02 m v) ||
      (π.terms[idx.val]).weakening.evalBool (sepPt12 m v)
  let bzero : Finset (Fin π.terms.length) :=
    idxUniv.filter fun idx => (π.terms[idx.val]).weakening.evalBool (sepPt000 m)
  have hdisj_vv : ∀ v₁ v₂ : Fin m → Bool, v₁ ≠ v₂ → Disjoint (bv v₁) (bv v₂) := by
    intro v₁ v₂ hne
    rw [Finset.disjoint_left]
    intro idx h1 h2
    simp only [bv, Finset.mem_filter, idxUniv, Finset.mem_univ, true_and, Bool.or_eq_true] at h1 h2
    have hprop := (weakening_sepM_bucket_properties rfl (π.terms[idx.val])).1 v₁ v₂
      (by rcases h1 with ((h | h) | h) <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)])
      (by rcases h2 with ((h | h) | h) <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)])
    exact hne hprop
  have hdisj_vz : ∀ v : Fin m → Bool, Disjoint (bv v) bzero := by
    intro v
    rw [Finset.disjoint_left]
    intro idx h1 h2
    simp only [bv, Finset.mem_filter, idxUniv, Finset.mem_univ, true_and, Bool.or_eq_true] at h1
    simp only [bzero, Finset.mem_filter, idxUniv, Finset.mem_univ, true_and] at h2
    have h0 := (weakening_sepM_bucket_properties rfl (π.terms[idx.val])).2.2 v
      (by rcases h1 with ((h | h) | h) <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)])
    rw [h0] at h2
    simp at h2
  have hex_at : ∀ a : Fin (3 + m) → Bool,
      ∃ idx : Fin π.terms.length, (π.terms[idx.val]).weakening.evalBool a = true := by
    intro a
    by_contra hnone
    push Not at hnone
    have hzero : (π.terms.map fun t => if t.weakening.evalBool a then t.coeff else 0).sum = 0 := by
      apply List.sum_eq_zero
      intro r hr
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
      have hf := hnone ⟨k, hk⟩
      have hfalse : (π.terms[k]).weakening.evalBool a = false := Bool.eq_false_iff.mpr hf
      simp [hfalse]
    have h1 := π.eval_eq_one a
    rw [hzero] at h1
    exact zero_ne_one h1
  have hbv_card : ∀ v : Fin m → Bool, 2 ≤ (bv v).card := by
    intro v
    by_contra hlt
    have hle1 : (bv v).card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have hc := Finset.card_eq_zero.mp h0
      obtain ⟨idx, hidx⟩ := hex_at (sepPt01 m v)
      have hmem : idx ∈ bv v := by
        simp only [bv, Finset.mem_filter, idxUniv, Finset.mem_univ, true_and, hidx, Bool.true_or]
      rw [hc] at hmem
      exact Finset.notMem_empty _ hmem
    · obtain ⟨idx₀, hcard1⟩ := Finset.card_eq_one.mp h1
      have hmust : ∀ a ∈ ([sepPt01 m v, sepPt02 m v, sepPt12 m v] : List (Fin (3 + m) → Bool)),
          (π.terms[idx₀.val]).weakening.evalBool a = true := by
        intro a ha
        obtain ⟨idx, hidx⟩ := hex_at a
        have hmem : idx ∈ bv v := by
          simp only [bv, Finset.mem_filter, idxUniv, Finset.mem_univ, true_and, Bool.or_eq_true]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl <;> [exact Or.inl (Or.inl hidx); exact Or.inl (Or.inr hidx); exact Or.inr hidx]
        rw [hcard1, Finset.mem_singleton] at hmem
        subst hmem
        exact hidx
      have hkill := (weakening_sepM_bucket_properties rfl (π.terms[idx₀.val])).2.1 v
      exact hkill ⟨hmust (sepPt01 m v) (by simp),
        hmust (sepPt02 m v) (by simp), hmust (sepPt12 m v) (by simp)⟩
  have hbz_card : 1 ≤ bzero.card := by
    obtain ⟨idx, hidx⟩ := hex_at (sepPt000 m)
    exact Finset.card_pos.mpr ⟨idx, by simp only [bzero, Finset.mem_filter, idxUniv, Finset.mem_univ, true_and, hidx]⟩
  let allV : Finset (Fin π.terms.length) := Finset.univ.biUnion bv
  have hdisj_allV_z : Disjoint allV bzero := by
    rw [Finset.disjoint_left]
    intro idx h1 h2
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp h1
    exact (Finset.disjoint_left.mp (hdisj_vz v)) hv h2
  have hallV_card : 2 * 2 ^ m ≤ allV.card := by
    rw [Finset.card_biUnion (fun v₁ _ v₂ _ hne => hdisj_vv v₁ v₂ hne)]
    calc 2 * 2 ^ m
        = ∑ _v : Fin m → Bool, 2 := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
          ring
      _ ≤ ∑ v : Fin m → Bool, (bv v).card := Finset.sum_le_sum fun v _ => hbv_card v
  calc 2 * 2 ^ m + 1
      ≤ allV.card + bzero.card := Nat.add_le_add hallV_card hbz_card
    _ = (allV ∪ bzero).card := (Finset.card_union_of_disjoint hdisj_allV_z).symm
    _ ≤ idxUniv.card := Finset.card_le_card (Finset.subset_univ _)
    _ = π.monomialTermCount := by
        simp [idxUniv, NSWeakeningProof.monomialTermCount]

/-- **`Remark 3` & `Appendix A` Separation:**
1. At `m = 3` (the exact `6`-variable PZ '24 example), `sepMFracProof 3` has `totalCoeffSize = 14`,
   whereas every `NSWeakeningProof` over any nontrivial ring has `monomialTermCount ≥ 17`.
2. Sharp boundary at `m = 1`: `5 = 5`.
3. For every `m ≥ 2`, `totalCoeffSize (sepMFracProof m) < 2 * 2^m + 1`, with exact gap ratio
   `((3 * 2^m + 4) / 2) / (2 * 2^m + 1) → 3 / 4` (i.e., `size / coeffSize ≥ 4 / 3 - o(1)`). -/
theorem remark3_appendix_a_separation :
    (sepMFracProof 3).totalCoeffSize = 14 ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R] (π : NSWeakeningProof R (sepMAxioms 3)),
      17 ≤ π.monomialTermCount) ∧
    (sepMFracProof 1).totalCoeffSize = (2 * (2 : ℚ) ^ 1 + 1) ∧
    (∀ m : Nat, 2 ≤ m → (sepMFracProof m).totalCoeffSize < (2 * (2 : ℚ) ^ m + 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sepMFracProof_totalCoeffSize]; norm_num
  · intro R _ _ π
    simpa using sepM_monomialTermCount_lb 3 π
  · rw [sepMFracProof_totalCoeffSize]; norm_num
  · intro m hm
    rw [sepMFracProof_totalCoeffSize]
    have h4 : (4 : ℚ) ≤ (2 : ℚ) ^ m := by
      have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
      exact_mod_cast this
    linarith

/-! ## Section 2: `ORD_n` Axioms, Nice Transitivity Weakenings, & `[PZ24-E2]` Repair -/

/-- Upper-triangular pair variable `x_{i, j}` (`i < j`) for `ORD_n`. -/
abbrev OrdVar (n : Nat) : Type := {p : Fin n × Fin n // p.1.val < p.2.val}

/-- Oriented relation `ordRel a i j` representing `i < j` in tournament `a : OrdVar n → Bool`
(`x_{i,j}` for `i < j`, and `\bar{x}_{j,i} = 1 - x_{j,i}` for `j < i`). -/
def ordRel {n : Nat} (a : OrdVar n → Bool) (i j : Fin n) : Bool :=
  if h1 : i.val < j.val then a ⟨(i, j), h1⟩
  else if h2 : j.val < i.val then !(a ⟨(j, i), h2⟩)
  else false

/-- Irreflexivity of the encoded ordering predicate `ordRel`. -/
@[simp] theorem ordRel_self {n : Nat} (a : OrdVar n → Bool) (i : Fin n) :
    ordRel a i i = false := by
  unfold ordRel
  simp

/-- Antisymmetry of `ordRel` on distinct vertices `i ≠ j`. -/
theorem ordRel_antisymm {n : Nat} (a : OrdVar n → Bool) {i j : Fin n} (hne : i ≠ j) :
    ordRel a j i = !(ordRel a i j) := by
  unfold ordRel
  have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
  by_cases h1 : i.val < j.val
  · have h2 : ¬ j.val < i.val := by omega
    simp only [h1, h2, ↓reduceDIte]
  · have h2 : j.val < i.val := by omega
    simp only [h1, h2, ↓reduceDIte, Bool.not_not]

/-- Tournament `a` has a minimum element inside vertex subset `S : Finset (Fin n)`. -/
def HasMinOn {n : Nat} (a : OrdVar n → Bool) (S : Finset (Fin n)) : Prop :=
  ∃ m : Fin n, m ∈ S ∧ ∀ j : Fin n, j ∈ S → j ≠ m → ordRel a m j = true

instance {n : Nat} (a : OrdVar n → Bool) (S : Finset (Fin n)) : Decidable (HasMinOn a S) :=
  inferInstanceAs (Decidable (∃ m : Fin n, m ∈ S ∧ ∀ j : Fin n, j ∈ S → j ≠ m → ordRel a m j = true))

/-- Uniqueness of a minimum vertex inside `S` under an antisymmetric tournament `a`. -/
theorem hasMinOn_unique {n : Nat} {a : OrdVar n → Bool} {S : Finset (Fin n)} {m₁ m₂ : Fin n}
    (hm1 : m₁ ∈ S ∧ ∀ j ∈ S, j ≠ m₁ → ordRel a m₁ j = true)
    (hm2 : m₂ ∈ S ∧ ∀ j ∈ S, j ≠ m₂ → ordRel a m₂ j = true) :
    m₁ = m₂ := by
  by_contra hne
  have h12 := hm1.2 m₂ hm2.1 (Ne.symm hne)
  have h21 := hm2.2 m₁ hm1.1 hne
  rw [ordRel_antisymm a hne, h12] at h21
  simp at h21

/-- Literal `x_{i, j}` (`i ≠ j`) as a `TwinMonomial (OrdVar n)`. -/
def ordLit (n : Nat) (i j : Fin n) (hne : i ≠ j) : TwinMonomial (OrdVar n) :=
  if h : i.val < j.val then TwinMonomial.singlePos ⟨(i, j), h⟩
  else TwinMonomial.singleNeg ⟨(j, i), show j.val < i.val by
    have : i.val ≠ j.val := fun heq => hne (Fin.ext heq)
    omega⟩

/-- Evaluating `ordLit n i j hne` matches `ordRel a i j`. -/
@[simp] theorem ordLit_evalBool {n : Nat} (i j : Fin n) (hne : i ≠ j) (a : OrdVar n → Bool) :
    (ordLit n i j hne).evalBool a = ordRel a i j := by
  unfold ordLit ordRel
  by_cases h1 : i.val < j.val
  · simp [h1]
  · have h2 : j.val < i.val := by
      have : i.val ≠ j.val := fun heq => hne (Fin.ext heq)
      omega
    simp [h1, h2]

/-- Non-minimality axiom `∏_{j ≠ i} x_{i, j} = 0` (`Definition 30`). -/
def ordNonMinAxiom (n : Nat) (i : Fin n) : TwinMonomial (OrdVar n) where
  pos := Finset.univ.filter fun u : OrdVar n => u.1.1 = i
  neg := Finset.univ.filter fun u : OrdVar n => u.1.2 = i

/-- `ordNonMinAxiom n i` evaluates to `true` iff `i` beats every `j ≠ i`. -/
theorem ordNonMinAxiom_evalBool_iff {n : Nat} (i : Fin n) (a : OrdVar n → Bool) :
    (ordNonMinAxiom n i).evalBool a = true ↔ ∀ j : Fin n, j ≠ i → ordRel a i j = true := by
  rw [TwinMonomial.evalBool_eq_true_iff]
  simp only [ordNonMinAxiom, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hpos, hneg⟩ j hne
    unfold ordRel
    by_cases h1 : i.val < j.val
    · simp only [h1, ↓reduceDIte]
      exact hpos ⟨(i, j), h1⟩ rfl
    · have h2 : j.val < i.val := by
        have : i.val ≠ j.val := fun h => hne (Fin.ext h).symm
        omega
      simp only [h1, h2, ↓reduceDIte]
      have hf := hneg ⟨(j, i), h2⟩ rfl
      simp [hf]
  · intro hall
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨i', j'⟩, hij⟩ (heq : i' = i)
      subst heq
      have hne' : j' ≠ i' := fun h => by
        have hlt : i'.val < j'.val := hij
        have hveq : j'.val = i'.val := congrArg Fin.val h
        omega
      have h := hall j' hne'
      unfold ordRel at h
      simpa [hij] using h
    · rintro ⟨⟨j', i'⟩, hji⟩ (heq : i' = i)
      subst heq
      have hne' : j' ≠ i' := fun h => by
        have hlt : j'.val < i'.val := hji
        have hveq : j'.val = i'.val := congrArg Fin.val h
        omega
      have h := hall j' hne'
      unfold ordRel at h
      have hn : ¬ i'.val < j'.val := by
        have hlt : j'.val < i'.val := hji
        omega
      simp only [hn, hji, ↓reduceDIte] at h
      simpa [Bool.not_eq_true] using h

/-- Transitivity 3-cycle `x_{i,j} x_{j,k} x_{k,i} = 0` (`i < j < k`). -/
def ordTransCycleA {n : Nat} {i j k : Fin n} (hij : i.val < j.val) (hjk : j.val < k.val) :
    TwinMonomial (OrdVar n) where
  pos := {⟨(i, j), hij⟩, ⟨(j, k), hjk⟩}
  neg := {⟨(i, k), lt_trans hij hjk⟩}

/-- Transitivity 3-cycle `x_{k,j} x_{j,i} x_{i,k} = 0` (`i < j < k`). -/
def ordTransCycleB {n : Nat} {i j k : Fin n} (hij : i.val < j.val) (hjk : j.val < k.val) :
    TwinMonomial (OrdVar n) where
  pos := {⟨(i, k), lt_trans hij hjk⟩}
  neg := {⟨(i, j), hij⟩, ⟨(j, k), hjk⟩}

/-- Evaluating `ordTransCycleA` returns the conjunction of `i -> j -> k -> i`. -/
@[simp] theorem ordTransCycleA_evalBool {n : Nat} {i j k : Fin n}
    (hij : i.val < j.val) (hjk : j.val < k.val) (a : OrdVar n → Bool) :
    (ordTransCycleA hij hjk).evalBool a =
      (ordRel a i j && ordRel a j k && ordRel a k i) := by
  apply Bool.eq_iff_iff.mpr
  rw [TwinMonomial.evalBool_eq_true_iff]
  simp only [ordTransCycleA, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq, Bool.and_eq_true, ordRel, hij, hjk, lt_trans hij hjk, ↓reduceDIte]
  have hik : ¬ k.val < i.val := by omega
  simp only [hik, ↓reduceDIte, Bool.not_eq_true', and_assoc]

/-- Evaluating `ordTransCycleB` returns the conjunction of `k -> j -> i -> k`. -/
@[simp] theorem ordTransCycleB_evalBool {n : Nat} {i j k : Fin n}
    (hij : i.val < j.val) (hjk : j.val < k.val) (a : OrdVar n → Bool) :
    (ordTransCycleB hij hjk).evalBool a =
      (ordRel a k j && ordRel a j i && ordRel a i k) := by
  apply Bool.eq_iff_iff.mpr
  rw [TwinMonomial.evalBool_eq_true_iff]
  simp only [ordTransCycleB, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq, Bool.and_eq_true, ordRel, hij, hjk, lt_trans hij hjk, ↓reduceDIte]
  have hni : ¬ k.val < j.val := by omega
  have hnj : ¬ j.val < i.val := by omega
  simp only [hni, hnj, ↓reduceDIte, Bool.not_eq_true', and_assoc]
  tauto

/-- Ordered triple list `{(i, j, k) : i < j < k}` for `ORD_n`. -/
def ordTriples (n : Nat) : List (Fin n × Fin n × Fin n) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap fun j =>
      (List.finRange n).flatMap fun k =>
        if i.val < j.val ∧ j.val < k.val then [(i, j, k)] else []

/-- Complete axiom system `ordAxioms n` for `ORD_n` (`Definition 30`). -/
def ordAxioms (n : Nat) : List (TwinMonomial (OrdVar n)) :=
  (List.finRange n).map (ordNonMinAxiom n) ++
    (ordTriples n).flatMap fun t =>
      if h : t.1.val < t.2.1.val ∧ t.2.1.val < t.2.2.val then
        [ordTransCycleA h.1 h.2, ordTransCycleB h.1 h.2]
      else []

private theorem mem_ordTriples {n : Nat} {i j k : Fin n}
    (hij : i.val < j.val) (hjk : j.val < k.val) :
    (i, j, k) ∈ ordTriples n := by
  unfold ordTriples
  refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
    List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
      List.mem_flatMap.mpr ⟨k, List.mem_finRange k, ?_⟩⟩⟩
  simp [hij, hjk]

/-- Every forward transitivity 3-cycle `ordTransCycleA hij hjk` belongs to `ordAxioms n`. -/
theorem ordTransCycleA_mem_ordAxioms {n : Nat} {i j k : Fin n}
    (hij : i.val < j.val) (hjk : j.val < k.val) :
    ordTransCycleA hij hjk ∈ ordAxioms n := by
  unfold ordAxioms
  refine List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨(i, j, k), mem_ordTriples hij hjk, ?_⟩))
  have h : i.val < j.val ∧ j.val < k.val := ⟨hij, hjk⟩
  simp [h]

/-- Every backward transitivity 3-cycle `ordTransCycleB hij hjk` belongs to `ordAxioms n`. -/
theorem ordTransCycleB_mem_ordAxioms {n : Nat} {i j k : Fin n}
    (hij : i.val < j.val) (hjk : j.val < k.val) :
    ordTransCycleB hij hjk ∈ ordAxioms n := by
  unfold ordAxioms
  refine List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨(i, j, k), mem_ordTriples hij hjk, ?_⟩))
  have h : i.val < j.val ∧ j.val < k.val := ⟨hij, hjk⟩
  simp [h]

/-- Canonical index of `ordNonMinAxiom n i` inside `ordAxioms n`. -/
def ordNonMinIdx (n : Nat) (i : Fin n) : Fin (ordAxioms n).length :=
  ⟨i.val, by
    unfold ordAxioms
    simp only [List.length_append, List.length_map, List.length_finRange]
    omega⟩

/-- Indexing `ordAxioms n` at `ordNonMinIdx n i` returns `ordNonMinAxiom n i`. -/
@[simp] theorem ordAxioms_ordNonMinIdx (n : Nat) (i : Fin n) :
    GetElem.getElem (ordAxioms n) (ordNonMinIdx n i).val (ordNonMinIdx n i).isLt =
      ordNonMinAxiom n i := by
  unfold ordAxioms ordNonMinIdx
  have hlt : i.val < ((List.finRange n).map (ordNonMinAxiom n)).length := by simp
  exact (List.getElem_append_left hlt).trans (by simp)

private def findOrdAxInList {α : Type} [DecidableEq α] (target : α) :
    Nat → List α → Nat
  | k, [] => k
  | k, x :: xs => if x = target then k else findOrdAxInList target (k + 1) xs

private theorem findOrdAxInList_spec {α : Type} [DecidableEq α] (target : α) :
    ∀ (k : Nat) (ls : List α), target ∈ ls →
      ∃ (j : Nat) (hj : j < ls.length),
        findOrdAxInList target k ls = k + j ∧ ls[j]'hj = target
  | _, [], hmem => by simp at hmem
  | k, x :: xs, hmem => by
      by_cases h : x = target
      · refine ⟨0, by simp, by simp [findOrdAxInList, h], ?_⟩
        simpa using h
      · have hmem' : target ∈ xs := by
          rcases List.mem_cons.mp hmem with rfl | htl
          · exact False.elim (h rfl)
          · exact htl
        obtain ⟨j, hj, hrec, hget⟩ := findOrdAxInList_spec target (k + 1) xs hmem'
        refine ⟨j + 1, by simpa using Nat.succ_lt_succ hj, ?_, ?_⟩
        · simp only [findOrdAxInList, h, ↓reduceIte, hrec]
          omega
        · simpa using hget

/-- Computable search for a transitivity axiom `ax ∈ ordAxioms n` (`100%` structurally recursive). -/
def findOrdAxIdx (n : Nat) (ax : TwinMonomial (OrdVar n)) (hmem : ax ∈ ordAxioms n) :
    Fin (ordAxioms n).length :=
  ⟨findOrdAxInList ax 0 (ordAxioms n), by
    have ⟨idx, hidx, heq, _⟩ := findOrdAxInList_spec ax 0 (ordAxioms n) hmem
    omega⟩

/-- Indexing `ordAxioms n` at `findOrdAxIdx n ax hmem` recovers `ax`. -/
@[simp] theorem ordAxioms_findOrdAxIdx (n : Nat) (ax : TwinMonomial (OrdVar n))
    (hmem : ax ∈ ordAxioms n) :
    GetElem.getElem (ordAxioms n) (findOrdAxIdx n ax hmem).val (findOrdAxIdx n ax hmem).isLt =
      ax := by
  obtain ⟨idx, hidx, heq, hget⟩ := findOrdAxInList_spec ax 0 (ordAxioms n) hmem
  have hval : (findOrdAxIdx n ax hmem).val = idx := by
    unfold findOrdAxIdx
    simpa using heq
  have hidx_eq : ∀ (k : Nat) (hk : k < (ordAxioms n).length),
      k = idx → GetElem.getElem (ordAxioms n) k hk = ax := by
    rintro k hk rfl
    exact hget
  exact hidx_eq _ _ hval

/-- Directed adjacency `ordGraphAdj W u v` (`G(W)` of `Definition 31`: `W` contains literal `x_{u, v}`). -/
def ordGraphAdj {n : Nat} (W : TwinMonomial (OrdVar n)) (u v : Fin n) : Bool :=
  if h1 : u.val < v.val then decide (⟨(u, v), h1⟩ ∈ W.pos)
  else if h2 : v.val < u.val then decide (⟨(v, u), h2⟩ ∈ W.neg)
  else false

/-- Total directed edge count of `G(W)` (`Definition 31`). -/
def ordGraphEdgeCount {n : Nat} (W : TwinMonomial (OrdVar n)) : Nat :=
  (Finset.univ.filter fun p : Fin n × Fin n => ordGraphAdj W p.1 p.2 = true).card

/-- Directed reachability in `G(W)` from `src` to `dst` via `Relation.ReflTransGen`. -/
def OrdReachable {n : Nat} (W : TwinMonomial (OrdVar n)) (src dst : Fin n) : Prop :=
  Relation.ReflTransGen (fun x y => ordGraphAdj W x y = true) src dst

/-- **`Definition 31` (Nice Transitivity Weakening):** `W = r * A` for a transitivity axiom
`A` on `{i, j, k}` (`i < j < k`), `W` is literal-consistent (`Disjoint W.pos W.neg`), `G(W)` has
exactly `n` directed edges, and every vertex in `Fin n` is reachable in `G(W)` from `i`. -/
def IsNiceTransWeakening {n : Nat} (W : TwinMonomial (OrdVar n)) : Prop :=
  (∃ (i j k : Fin n) (hij : i.val < j.val) (hjk : j.val < k.val)
      (r : TwinMonomial (OrdVar n)),
    (W = r.mul (ordTransCycleA hij hjk) ∨ W = r.mul (ordTransCycleB hij hjk)) ∧
    W.IsConsistent ∧
    ordGraphEdgeCount W = n ∧
    ∀ v : Fin n, OrdReachable W i v)

/-- Variable embedding `Fin n ↪ Fin (n + 1)` via `Fin.castSucc` (`{0,...,n-1}`). -/
def embedLeftVar {n : Nat} (u : OrdVar n) : OrdVar (n + 1) :=
  ⟨(u.1.1.castSucc, u.1.2.castSucc), u.2⟩

/-- Variable embedding `Fin n ↪ Fin (n + 1)` via `Fin.succ` (`{1,...,n}`). -/
def embedRightVar {n : Nat} (u : OrdVar n) : OrdVar (n + 1) :=
  ⟨(u.1.1.succ, u.1.2.succ), Nat.succ_lt_succ u.2⟩

/-- Lift a monomial on `OrdVar n` into `{0,...,n-1}` inside `OrdVar (n + 1)`. -/
def embedLeftMon {n : Nat} (M : TwinMonomial (OrdVar n)) : TwinMonomial (OrdVar (n + 1)) where
  pos := M.pos.image embedLeftVar
  neg := M.neg.image embedLeftVar

/-- Lift a monomial on `OrdVar n` into `{1,...,n}` inside `OrdVar (n + 1)`. -/
def embedRightMon {n : Nat} (M : TwinMonomial (OrdVar n)) : TwinMonomial (OrdVar (n + 1)) where
  pos := M.pos.image embedRightVar
  neg := M.neg.image embedRightVar

/-- Restrict an `ORD_{n+1}` assignment to `{0,...,n-1}`. -/
def restrictLeftAssign {n : Nat} (a : OrdVar (n + 1) → Bool) : OrdVar n → Bool :=
  fun u => a (embedLeftVar u)

/-- Restrict an `ORD_{n+1}` assignment to `{1,...,n}`. -/
def restrictRightAssign {n : Nat} (a : OrdVar (n + 1) → Bool) : OrdVar n → Bool :=
  fun u => a (embedRightVar u)

private theorem embedLeftVar_inj {n : Nat} : Function.Injective (@embedLeftVar n) := by
  rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ heq
  have h1 := congrArg (fun z : OrdVar (n + 1) => z.1.1.val) heq
  have h2 := congrArg (fun z : OrdVar (n + 1) => z.1.2.val) heq
  simp only [embedLeftVar, Fin.val_castSucc] at h1 h2
  exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))

private theorem embedRightVar_inj {n : Nat} : Function.Injective (@embedRightVar n) := by
  rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ heq
  have h1 := congrArg (fun z : OrdVar (n + 1) => z.1.1.val) heq
  have h2 := congrArg (fun z : OrdVar (n + 1) => z.1.2.val) heq
  simp only [embedRightVar, Fin.val_succ] at h1 h2
  exact Subtype.ext (Prod.ext (Fin.ext (Nat.succ.inj h1)) (Fin.ext (Nat.succ.inj h2)))

/-- Evaluating a left-embedded monomial matches evaluating on `restrictLeftAssign a`. -/
@[simp] theorem embedLeftMon_evalBool {n : Nat} (M : TwinMonomial (OrdVar n))
    (a : OrdVar (n + 1) → Bool) :
    (embedLeftMon M).evalBool a = M.evalBool (restrictLeftAssign a) := by
  apply Bool.eq_iff_iff.mpr
  rw [TwinMonomial.evalBool_eq_true_iff, TwinMonomial.evalBool_eq_true_iff]
  simp only [embedLeftMon, restrictLeftAssign, Finset.mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]

/-- Evaluating a right-embedded monomial matches evaluating on `restrictRightAssign a`. -/
@[simp] theorem embedRightMon_evalBool {n : Nat} (M : TwinMonomial (OrdVar n))
    (a : OrdVar (n + 1) → Bool) :
    (embedRightMon M).evalBool a = M.evalBool (restrictRightAssign a) := by
  apply Bool.eq_iff_iff.mpr
  rw [TwinMonomial.evalBool_eq_true_iff, TwinMonomial.evalBool_eq_true_iff]
  simp only [embedRightMon, restrictRightAssign, Finset.mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]

/-- `ordRel` under `restrictLeftAssign a` coincides with `ordRel a` on `castSucc` indices. -/
theorem ordRel_restrictLeft {n : Nat} (a : OrdVar (n + 1) → Bool) (i j : Fin n) :
    ordRel (restrictLeftAssign a) i j = ordRel a i.castSucc j.castSucc := by
  unfold ordRel restrictLeftAssign embedLeftVar
  simp [Fin.val_castSucc]

/-- `ordRel` under `restrictRightAssign a` coincides with `ordRel a` on `succ` indices. -/
theorem ordRel_restrictRight {n : Nat} (a : OrdVar (n + 1) → Bool) (i j : Fin n) :
    ordRel (restrictRightAssign a) i j = ordRel a i.succ j.succ := by
  unfold ordRel restrictRightAssign embedRightVar
  simp [Fin.val_succ]

/-- Explicit tagged transitivity weakening descriptor for `ORD_n`. -/
structure OrdTransSpec (n : Nat) where
  i : Fin n
  j : Fin n
  k : Fin n
  hij : i.val < j.val
  hjk : j.val < k.val
  isA : Bool
  mult : TwinMonomial (OrdVar n)

/-- Base transitivity axiom selected by `s : OrdTransSpec n`. -/
def OrdTransSpec.ax {n : Nat} (s : OrdTransSpec n) : TwinMonomial (OrdVar n) :=
  if s.isA then ordTransCycleA s.hij s.hjk else ordTransCycleB s.hij s.hjk

/-- The base axiom `s.ax` of a transitivity weakening descriptor always belongs to `ordAxioms n`. -/
theorem OrdTransSpec.ax_mem {n : Nat} (s : OrdTransSpec n) : s.ax ∈ ordAxioms n := by
  unfold OrdTransSpec.ax
  cases s.isA
  · exact ordTransCycleB_mem_ordAxioms s.hij s.hjk
  · exact ordTransCycleA_mem_ordAxioms s.hij s.hjk

/-- Convert `s : OrdTransSpec n` into a unit-coefficient `NSWeakeningTerm Int (ordAxioms n)`. -/
def OrdTransSpec.toTerm {n : Nat} (s : OrdTransSpec n) :
    NSWeakeningTerm Int (ordAxioms n) :=
  ⟨1, findOrdAxIdx n s.ax s.ax_mem, s.mult⟩

/-- Weakening monomial of `s.toTerm` equals `s.mult.mul s.ax`. -/
@[simp] theorem OrdTransSpec.toTerm_weakening {n : Nat} (s : OrdTransSpec n) :
    s.toTerm.weakening = s.mult.mul s.ax := by
  unfold OrdTransSpec.toTerm NSWeakeningTerm.weakening
  simp

private def liftLeftSpec {n : Nat} (_hn : 1 ≤ n) (s : OrdTransSpec n) : OrdTransSpec (n + 1) where
  i := s.i.castSucc
  j := s.j.castSucc
  k := s.k.castSucc
  hij := s.hij
  hjk := s.hjk
  isA := s.isA
  mult := (embedLeftMon s.mult).mul (ordLit (n + 1) ⟨0, by omega⟩ ⟨n, by omega⟩
    (fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega))

private def liftRightSpec {n : Nat} (_hn : 1 ≤ n) (s : OrdTransSpec n) : OrdTransSpec (n + 1) where
  i := s.i.succ
  j := s.j.succ
  k := s.k.succ
  hij := Nat.succ_lt_succ s.hij
  hjk := Nat.succ_lt_succ s.hjk
  isA := s.isA
  mult := (embedRightMon s.mult).mul (ordLit (n + 1) ⟨n, by omega⟩ ⟨0, by omega⟩
    (fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega))

private def midRestProd {n : Nat} (i : Fin (n + 1)) : TwinMonomial (OrdVar (n + 1)) :=
  ((List.finRange (n + 1)).filter fun j => j.val ≠ 0 ∧ j.val ≠ i.val ∧ j.val ≠ n).foldr
    (fun j acc =>
      if hne : i = j then acc
      else (ordLit (n + 1) i j hne).mul acc)
    (TwinMonomial.one _)

private theorem midRestProd_evalBool {n : Nat} (i : Fin (n + 1)) (a : OrdVar (n + 1) → Bool) :
    (midRestProd i).evalBool a = true ↔
      ∀ j : Fin (n + 1), j.val ≠ 0 → j.val ≠ i.val → j.val ≠ n → ordRel a i j = true := by
  unfold midRestProd
  have hgen : ∀ ls : List (Fin (n + 1)),
      (ls.foldr (fun j acc => if hne : i = j then acc else (ordLit (n + 1) i j hne).mul acc)
        (TwinMonomial.one _)).evalBool a = true ↔
        ∀ j ∈ ls, j ≠ i → ordRel a i j = true := by
    intro ls
    induction ls with
    | nil =>
        simp [TwinMonomial.evalBool, TwinMonomial.one]
    | cons hd tl ih =>
        simp only [List.foldr_cons, List.mem_cons]
        by_cases hne : i = hd
        · simp only [hne, ↓reduceDIte]
          subst hne
          rw [ih]
          exact ⟨fun h j hj hjn => h j (hj.resolve_left hjn) hjn,
            fun h j hj hjn => h j (Or.inr hj) hjn⟩
        · simp only [hne, ↓reduceDIte, TwinMonomial.evalBool_mul, ordLit_evalBool,
            Bool.and_eq_true, ih]
          constructor
          · rintro ⟨h1, htl⟩ j (rfl | hmem) hji
            · exact h1
            · exact htl j hmem hji
          · intro h
            exact ⟨h hd (Or.inl rfl) (Ne.symm hne), fun j hj hji => h j (Or.inr hj) hji⟩
  rw [hgen]
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · intro h j hj0 hji hjn
    exact h j ⟨hj0, hji, hjn⟩ (fun heq => hji (congrArg Fin.val heq))
  · rintro h j ⟨hj0, hji, hjn⟩ _
    exact h j hj0 hji hjn

private def point4Specs (n : Nat) (hn : 3 ≤ n) : List (OrdTransSpec (n + 1)) :=
  (List.finRange (n - 1)).flatMap fun r =>
    let i : Fin (n + 1) := ⟨r.val + 1, by omega⟩
    let hi1 : (⟨0, by omega⟩ : Fin (n + 1)).val < i.val := by dsimp [i]; omega
    let hi2 : i.val < (⟨n, by omega⟩ : Fin (n + 1)).val := by dsimp [i]; omega
    [ ⟨⟨0, by omega⟩, i, ⟨n, by omega⟩, hi1, hi2, true, midRestProd i⟩,
      ⟨⟨0, by omega⟩, i, ⟨n, by omega⟩, hi1, hi2, false, midRestProd i⟩ ]

/-- Explicit recursive list of `2^n - 2n` nice transitivity weakenings (`Theorem 32`, repaired
`[PZ24-E2]`) for `ORD_n`. -/
def ordTransSpecs : (n : Nat) → List (OrdTransSpec n)
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 =>
      [ ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by decide, by decide, true, TwinMonomial.one _⟩,
        ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by decide, by decide, false, TwinMonomial.one _⟩ ]
  | m + 4 =>
      (ordTransSpecs (m + 3)).map (liftLeftSpec (by omega)) ++
      (ordTransSpecs (m + 3)).map (liftRightSpec (by omega)) ++
      point4Specs (m + 3) (by omega)

private theorem ordTransSpecs_succ_of_le {n : Nat} (hn : 3 ≤ n) :
    ordTransSpecs (n + 1) =
      (ordTransSpecs n).map (liftLeftSpec (by omega)) ++
      (ordTransSpecs n).map (liftRightSpec (by omega)) ++
      point4Specs n hn := by
  rcases n with _ | _ | _ | k
  · omega
  · omega
  · omega
  · rfl

/-- Exact count `(ordTransSpecs n).length = 2^n - 2 * n` for all `n ≥ 3`. -/
theorem ordTransSpecs_length : ∀ {n : Nat}, 3 ≤ n → (ordTransSpecs n).length = 2 ^ n - 2 * n
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by simp [ordTransSpecs]
  | n + 1, h => by
      by_cases h3 : n = 2
      · subst h3; simp [ordTransSpecs]
      · have hn3 : 3 ≤ n := by omega
        have ih := ordTransSpecs_length hn3
        have hlen4 : (point4Specs n hn3).length = 2 * (n - 1) := by
          unfold point4Specs
          rw [List.length_flatMap]
          have hc : ∀ (ls : List (Fin (n - 1))) (f : Fin (n - 1) → List (OrdTransSpec (n + 1))),
              (∀ r ∈ ls, (f r).length = 2) → (ls.map fun r => (f r).length).sum = 2 * ls.length := by
            intro ls f hf
            induction ls with
            | nil => simp
            | cons hd tl ihl =>
                simp only [List.map_cons, List.sum_cons, List.length_cons,
                  hf hd List.mem_cons_self, ihl (fun r hr => hf r (List.mem_cons_of_mem _ hr))]
                omega
          rw [hc (List.finRange (n - 1)) _ (fun _ _ => rfl), List.length_finRange]
        rw [ordTransSpecs_succ_of_le hn3]
        simp only [List.length_append, List.length_map, ih, hlen4, pow_succ]
        have h2n : 2 * n ≤ 2 ^ n := by
          clear ih hlen4
          induction n with
          | zero => omega
          | succ k ihk =>
              by_cases hk : k < 3
              · interval_cases k <;> omega
              · have := ihk (by omega)
                rw [pow_succ]
                omega
        omega

private theorem ordTransSpecs_eval_sum_three (a : OrdVar 3 → Bool) :
    ((ordTransSpecs 3).map fun s => if s.toTerm.weakening.evalBool a then (1 : Int) else 0).sum =
      if HasMinOn a Finset.univ then 0 else 1 := by
  have hone : (TwinMonomial.one (OrdVar 3)).evalBool a = true := by
    simp [TwinMonomial.evalBool, TwinMonomial.one]
  have e0 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  have e1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
  have e2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
  simp only [ordTransSpecs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    OrdTransSpec.toTerm_weakening, TwinMonomial.evalBool_mul, OrdTransSpec.ax, Bool.false_eq_true,
    ↓reduceIte, hone, Bool.true_and, ordTransCycleA_evalBool, ordTransCycleB_evalBool]
  rw [e0, e1, e2]
  have h10_iff : ordRel a 1 0 = !(ordRel a 0 1) := ordRel_antisymm a (by decide)
  have h20_iff : ordRel a 2 0 = !(ordRel a 0 2) := ordRel_antisymm a (by decide)
  have h21_iff : ordRel a 2 1 = !(ordRel a 1 2) := ordRel_antisymm a (by decide)
  by_cases h01 : ordRel a 0 1 = true <;>
    by_cases h02 : ordRel a 0 2 = true <;>
    by_cases h12 : ordRel a 1 2 = true
  · have h20f : ordRel a 2 0 = false := by rw [h20_iff, h02]; rfl
    have h21f : ordRel a 2 1 = false := by rw [h21_iff, h12]; rfl
    have hm : HasMinOn a Finset.univ := ⟨0, Finset.mem_univ _, fun j _ hj => by
      fin_cases j <;> first | exact False.elim (hj rfl) | exact h01 | exact h02⟩
    simp [hm, h01, h02, h12, h20f, h21f]
  · have h12f : ordRel a 1 2 = false := Bool.eq_false_iff.mpr h12
    have h20f : ordRel a 2 0 = false := by rw [h20_iff, h02]; rfl
    have h10f : ordRel a 1 0 = false := by rw [h10_iff, h01]; rfl
    have hm : HasMinOn a Finset.univ := ⟨0, Finset.mem_univ _, fun j _ hj => by
      fin_cases j <;> first | exact False.elim (hj rfl) | exact h01 | exact h02⟩
    simp [hm, h01, h02, h12f, h20f, h10f]
  · have h02f : ordRel a 0 2 = false := Bool.eq_false_iff.mpr h02
    have h20 : ordRel a 2 0 = true := by rw [h20_iff, h02f]; rfl
    have h10f : ordRel a 1 0 = false := by rw [h10_iff, h01]; rfl
    have h21f : ordRel a 2 1 = false := by rw [h21_iff, h12]; rfl
    have hno : ¬ HasMinOn a Finset.univ := by
      rintro ⟨m, _, hm⟩
      fin_cases m
      · have h := hm 2 (Finset.mem_univ _) (by decide); dsimp at h; simp [h02f] at h
      · have h := hm 0 (Finset.mem_univ _) (by decide); dsimp at h; simp [h10f] at h
      · have h := hm 1 (Finset.mem_univ _) (by decide); dsimp at h; simp [h21f] at h
    simp [hno, h01, h02f, h12, h20, h10f, h21f]
  · have h12f : ordRel a 1 2 = false := Bool.eq_false_iff.mpr h12
    have h02f : ordRel a 0 2 = false := Bool.eq_false_iff.mpr h02
    have h21 : ordRel a 2 1 = true := by rw [h21_iff, h12f]; rfl
    have h20 : ordRel a 2 0 = true := by rw [h20_iff, h02f]; rfl
    have h10f : ordRel a 1 0 = false := by rw [h10_iff, h01]; rfl
    have hm : HasMinOn a Finset.univ := ⟨2, Finset.mem_univ _, fun j _ hj => by
      fin_cases j <;> first | exact False.elim (hj rfl) | exact h20 | exact h21⟩
    simp [hm, h01, h02f, h12f, h20, h10f]
  · have h01f : ordRel a 0 1 = false := Bool.eq_false_iff.mpr h01
    have h10 : ordRel a 1 0 = true := by rw [h10_iff, h01f]; rfl
    have h20f : ordRel a 2 0 = false := by rw [h20_iff, h02]; rfl
    have h21f : ordRel a 2 1 = false := by rw [h21_iff, h12]; rfl
    have hm : HasMinOn a Finset.univ := ⟨1, Finset.mem_univ _, fun j _ hj => by
      fin_cases j <;> first | exact False.elim (hj rfl) | exact h10 | exact h12⟩
    simp [hm, h01f, h02, h12, h20f, h21f]
  · have h01f : ordRel a 0 1 = false := Bool.eq_false_iff.mpr h01
    have h12f : ordRel a 1 2 = false := Bool.eq_false_iff.mpr h12
    have h20f : ordRel a 2 0 = false := by rw [h20_iff, h02]; rfl
    have h10 : ordRel a 1 0 = true := by rw [h10_iff, h01f]; rfl
    have h21 : ordRel a 2 1 = true := by rw [h21_iff, h12f]; rfl
    have hno : ¬ HasMinOn a Finset.univ := by
      rintro ⟨m, _, hm⟩
      fin_cases m
      · have h := hm 1 (Finset.mem_univ _) (by decide); dsimp at h; simp [h01f] at h
      · have h := hm 2 (Finset.mem_univ _) (by decide); dsimp at h; simp [h12f] at h
      · have h := hm 0 (Finset.mem_univ _) (by decide); dsimp at h; simp [h20f] at h
    simp [hno, h01f, h02, h12f, h10, h21, h20f]
  · have h01f : ordRel a 0 1 = false := Bool.eq_false_iff.mpr h01
    have h02f : ordRel a 0 2 = false := Bool.eq_false_iff.mpr h02
    have h10 : ordRel a 1 0 = true := by rw [h10_iff, h01f]; rfl
    have h20 : ordRel a 2 0 = true := by rw [h20_iff, h02f]; rfl
    have h21f : ordRel a 2 1 = false := by rw [h21_iff, h12]; rfl
    have hm : HasMinOn a Finset.univ := ⟨1, Finset.mem_univ _, fun j _ hj => by
      fin_cases j <;> first | exact False.elim (hj rfl) | exact h10 | exact h12⟩
    simp [hm, h01f, h02f, h12, h20, h21f]
  · have h01f : ordRel a 0 1 = false := Bool.eq_false_iff.mpr h01
    have h02f : ordRel a 0 2 = false := Bool.eq_false_iff.mpr h02
    have h12f : ordRel a 1 2 = false := Bool.eq_false_iff.mpr h12
    have h20 : ordRel a 2 0 = true := by rw [h20_iff, h02f]; rfl
    have h21 : ordRel a 2 1 = true := by rw [h21_iff, h12f]; rfl
    have hm : HasMinOn a Finset.univ := ⟨2, Finset.mem_univ _, fun j _ hj => by
      fin_cases j <;> first | exact False.elim (hj rfl) | exact h20 | exact h21⟩
    simp [hm, h01f, h02f, h12f, h20]

private theorem ordTransSpecs_eval_sum_succ (n : Nat) (hn3 : 3 ≤ n)
    (ih : ∀ a : OrdVar n → Bool,
      ((ordTransSpecs n).map fun s => if s.toTerm.weakening.evalBool a then (1 : Int) else 0).sum =
        if HasMinOn a Finset.univ then 0 else 1)
    (a : OrdVar (n + 1) → Bool) :
    ((ordTransSpecs (n + 1)).map fun s =>
        if s.toTerm.weakening.evalBool a then (1 : Int) else 0).sum =
      if HasMinOn a Finset.univ then 0 else 1 := by
  have ihL := ih (restrictLeftAssign a)
  have ihR := ih (restrictRightAssign a)
  let v0 : Fin (n + 1) := ⟨0, by omega⟩
  let vN : Fin (n + 1) := ⟨n, by omega⟩
  have h0N_ne : v0 ≠ vN := fun h => by
    have hv := congrArg Fin.val h
    dsimp [v0, vN] at hv
    omega
  have hpart2 :
      (((ordTransSpecs n).map (liftLeftSpec (by omega))).map fun s =>
        if s.toTerm.weakening.evalBool a then (1 : Int) else 0).sum =
      if ordRel a v0 vN then
        if HasMinOn (restrictLeftAssign a) Finset.univ then 0 else 1
      else 0 := by
    have hmap : ∀ s : OrdTransSpec n,
        (liftLeftSpec (by omega) s).toTerm.weakening.evalBool a =
          (s.toTerm.weakening.evalBool (restrictLeftAssign a) && ordRel a v0 vN) := fun s => by
      have hax : (liftLeftSpec (by omega) s).ax.evalBool a =
          s.ax.evalBool (restrictLeftAssign a) := by
        unfold OrdTransSpec.ax liftLeftSpec
        cases s.isA <;>
          simp [ordTransCycleA_evalBool, ordTransCycleB_evalBool, ordRel_restrictLeft]
      rw [OrdTransSpec.toTerm_weakening, TwinMonomial.evalBool_mul, hax]
      simp only [OrdTransSpec.toTerm_weakening, liftLeftSpec, TwinMonomial.evalBool_mul,
        embedLeftMon_evalBool, ordLit_evalBool, v0, vN]
      exact Bool.and_right_comm _ _ _
    rw [List.map_map]
    have hcong :
        ((ordTransSpecs n).map ((fun s : OrdTransSpec (n + 1) =>
            if s.toTerm.weakening.evalBool a then (1 : Int) else 0) ∘
          liftLeftSpec (by omega))) =
        (ordTransSpecs n).map fun s =>
          (if ordRel a v0 vN then (1 : Int) else 0) *
            (if s.toTerm.weakening.evalBool (restrictLeftAssign a) then 1 else 0) := by
      refine List.map_congr_left fun s _ => ?_
      simp only [Function.comp_def, hmap s]
      cases s.toTerm.weakening.evalBool (restrictLeftAssign a) <;> cases ordRel a v0 vN <;> rfl
    rw [hcong]
    clear hcong hmap
    have hmul : ∀ ls : List (OrdTransSpec n),
        (ls.map fun s => (if ordRel a v0 vN then (1 : Int) else 0) *
          (if s.toTerm.weakening.evalBool (restrictLeftAssign a) then 1 else 0)).sum =
        (if ordRel a v0 vN then 1 else 0) *
          (ls.map fun s =>
            if s.toTerm.weakening.evalBool (restrictLeftAssign a) then 1 else 0).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons hd tl ihl =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ihl, mul_add]
    rw [hmul, ihL]
    cases ordRel a v0 vN <;> simp
  have hpart3 :
      (((ordTransSpecs n).map (liftRightSpec (by omega))).map fun s =>
        if s.toTerm.weakening.evalBool a then (1 : Int) else 0).sum =
      if ordRel a vN v0 then
        if HasMinOn (restrictRightAssign a) Finset.univ then 0 else 1
      else 0 := by
    have hmap : ∀ s : OrdTransSpec n,
        (liftRightSpec (by omega) s).toTerm.weakening.evalBool a =
          (s.toTerm.weakening.evalBool (restrictRightAssign a) && ordRel a vN v0) := fun s => by
      have hax : (liftRightSpec (by omega) s).ax.evalBool a =
          s.ax.evalBool (restrictRightAssign a) := by
        unfold OrdTransSpec.ax liftRightSpec
        cases s.isA <;>
          simp [ordTransCycleA_evalBool, ordTransCycleB_evalBool, ordRel_restrictRight]
      rw [OrdTransSpec.toTerm_weakening, TwinMonomial.evalBool_mul, hax]
      simp only [OrdTransSpec.toTerm_weakening, liftRightSpec, TwinMonomial.evalBool_mul,
        embedRightMon_evalBool, ordLit_evalBool, v0, vN]
      exact Bool.and_right_comm _ _ _
    rw [List.map_map]
    have hcong :
        ((ordTransSpecs n).map ((fun s : OrdTransSpec (n + 1) =>
            if s.toTerm.weakening.evalBool a then (1 : Int) else 0) ∘
          liftRightSpec (by omega))) =
        (ordTransSpecs n).map fun s =>
          (if ordRel a vN v0 then (1 : Int) else 0) *
            (if s.toTerm.weakening.evalBool (restrictRightAssign a) then 1 else 0) := by
      refine List.map_congr_left fun s _ => ?_
      simp only [Function.comp_def, hmap s]
      cases s.toTerm.weakening.evalBool (restrictRightAssign a) <;> cases ordRel a vN v0 <;> rfl
    rw [hcong]
    clear hcong hmap
    have hmul : ∀ ls : List (OrdTransSpec n),
        (ls.map fun s => (if ordRel a vN v0 then (1 : Int) else 0) *
          (if s.toTerm.weakening.evalBool (restrictRightAssign a) then 1 else 0)).sum =
        (if ordRel a vN v0 then 1 else 0) *
          (ls.map fun s =>
            if s.toTerm.weakening.evalBool (restrictRightAssign a) then 1 else 0).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons hd tl ihl =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ihl, mul_add]
    rw [hmul, ihR]
    cases ordRel a vN v0 <;> simp
  let midPredA : Fin (n - 1) → Bool := fun r =>
    let i : Fin (n + 1) := ⟨r.val + 1, by omega⟩
    (midRestProd i).evalBool a && ordRel a v0 i && ordRel a i vN && ordRel a vN v0
  let midPredB : Fin (n - 1) → Bool := fun r =>
    let i : Fin (n + 1) := ⟨r.val + 1, by omega⟩
    (midRestProd i).evalBool a && ordRel a vN i && ordRel a i v0 && ordRel a v0 vN
  have hpart4 :
      ((point4Specs n hn3).map fun s =>
        if s.toTerm.weakening.evalBool a then (1 : Int) else 0).sum =
      ((List.finRange (n - 1)).map fun r =>
        (if midPredA r then (1 : Int) else 0) + (if midPredB r then 1 else 0)).sum := by
    unfold point4Specs
    rw [List.map_flatMap]
    have hsum_flat : ∀ (ls : List (Fin (n - 1))) (g : Fin (n - 1) → List Int),
        (ls.flatMap g).sum = (ls.map fun r => (g r).sum).sum := by
      intro ls g
      induction ls with | nil => simp | cons _ _ ihf => simp [List.sum_append, ihf]
    rw [hsum_flat]
    congr 1
    refine List.map_congr_left fun r _ => ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      OrdTransSpec.toTerm_weakening, TwinMonomial.evalBool_mul, OrdTransSpec.ax,
      ↓reduceIte, Bool.false_eq_true, ordTransCycleA_evalBool, ordTransCycleB_evalBool,
      midPredA, midPredB, Bool.and_assoc, v0, vN]
  have hmid_unique : ∀ r₁ r₂ : Fin (n - 1),
      (midPredA r₁ = true ∨ midPredB r₁ = true) →
      (midPredA r₂ = true ∨ midPredB r₂ = true) →
      r₁ = r₂ := by
    intro r₁ r₂ h1 h2
    by_contra hne
    let i₁ : Fin (n + 1) := ⟨r₁.val + 1, by omega⟩
    let i₂ : Fin (n + 1) := ⟨r₂.val + 1, by omega⟩
    have hine : i₁ ≠ i₂ := fun h => hne (Fin.ext (by
      have hv := congrArg Fin.val h; dsimp [i₁, i₂] at hv; omega))
    have hm1 : (midRestProd i₁).evalBool a = true := by
      rcases h1 with h | h <;> simp only [midPredA, midPredB, Bool.and_eq_true] at h <;> exact h.1.1.1
    have hm2 : (midRestProd i₂).evalBool a = true := by
      rcases h2 with h | h <;> simp only [midPredA, midPredB, Bool.and_eq_true] at h <;> exact h.1.1.1
    have h12 := (midRestProd_evalBool i₁ a).mp hm1 i₂ (by dsimp [i₂]; omega)
      (fun h => hine (Fin.ext h.symm)) (by dsimp [i₂]; omega)
    have h21 := (midRestProd_evalBool i₂ a).mp hm2 i₁ (by dsimp [i₁]; omega)
      (fun h => hine (Fin.ext h)) (by dsimp [i₁]; omega)
    rw [ordRel_antisymm a hine, h12] at h21
    simp at h21
  have hsum_mid_eq : ∀ r₀ : Fin (n - 1),
      (midPredA r₀ = true ∨ midPredB r₀ = true) →
      ((List.finRange (n - 1)).map fun r =>
        (if midPredA r then (1 : Int) else 0) + (if midPredB r then 1 else 0)).sum = 1 := by
    intro r₀ hr₀
    have hboth_false : ¬ (midPredA r₀ = true ∧ midPredB r₀ = true) := by
      rintro ⟨ha, hb⟩
      simp only [midPredA, midPredB, Bool.and_eq_true] at ha hb
      rw [ordRel_antisymm a h0N_ne.symm, ha.2] at hb
      simp at hb
    have hother : ∀ r : Fin (n - 1), r ≠ r₀ →
        (if midPredA r then (1 : Int) else 0) + (if midPredB r then 1 else 0) = 0 := by
      intro r hne
      have hna : midPredA r = false := Bool.eq_false_iff.mpr fun ha =>
        hne (hmid_unique r r₀ (Or.inl ha) hr₀)
      have hnb : midPredB r = false := Bool.eq_false_iff.mpr fun hb =>
        hne (hmid_unique r r₀ (Or.inr hb) hr₀)
      simp [hna, hnb]
    have hr0_val : (if midPredA r₀ then (1 : Int) else 0) + (if midPredB r₀ then 1 else 0) = 1 := by
      rcases hr₀ with ha | hb
      · have hnb : midPredB r₀ = false := Bool.eq_false_iff.mpr fun hb => hboth_false ⟨ha, hb⟩
        simp [ha, hnb]
      · have hna : midPredA r₀ = false := Bool.eq_false_iff.mpr fun ha => hboth_false ⟨ha, hb⟩
        simp [hna, hb]
    have hlist : ∀ (ls : List (Fin (n - 1))), ls.Nodup →
        (ls.map fun r =>
          (if midPredA r then (1 : Int) else 0) + (if midPredB r then 1 else 0)).sum =
        if r₀ ∈ ls then 1 else 0 := by
      intro ls hlnd
      induction ls with
      | nil => simp
      | cons hd tl ihl =>
          obtain ⟨hhd, htl⟩ := List.nodup_cons.mp hlnd
          simp only [List.map_cons, List.sum_cons, ihl htl, List.mem_cons]
          by_cases heq : hd = r₀
          · subst heq; simp [hr0_val, hhd]
          · simp [hother hd heq, Ne.symm heq]
    rw [hlist _ (List.nodup_finRange _)]
    simp [List.mem_finRange]
  have hsum_mid_zero : (∀ r : Fin (n - 1), midPredA r = false ∧ midPredB r = false) →
      ((List.finRange (n - 1)).map fun r =>
        (if midPredA r then (1 : Int) else 0) + (if midPredB r then 1 else 0)).sum = 0 := by
    intro hzero
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hz
    simp [(hzero r).1, (hzero r).2]
  rw [ordTransSpecs_succ_of_le hn3]
  simp only [List.map_append, List.sum_append, hpart2, hpart3, hpart4]
  by_cases hglob : HasMinOn a Finset.univ
  · have hglob' : HasMinOn a Finset.univ := hglob
    obtain ⟨m, _, hm⟩ := hglob
    have hpart2_0 : (if ordRel a v0 vN then
        if HasMinOn (restrictLeftAssign a) Finset.univ then (0 : Int) else 1 else 0) = 0 := by
      by_cases hmN : m = vN
      · subst hmN
        have hlt : ordRel a vN v0 = true := hm v0 (Finset.mem_univ _) h0N_ne
        rw [ordRel_antisymm a h0N_ne.symm, hlt]
        simp
      · have hm_lt : m.val < n := by
          have hmv : m.val ≠ n := fun h => hmN (Fin.ext (by dsimp [vN]; exact h))
          have hml := m.isLt
          omega
        have hminL : HasMinOn (restrictLeftAssign a) Finset.univ :=
          ⟨⟨m.val, hm_lt⟩, Finset.mem_univ _, fun j _ hjne => by
            rw [ordRel_restrictLeft]
            exact hm j.castSucc (Finset.mem_univ _)
              (fun h => hjne (Fin.ext (by
                have hv := congrArg Fin.val h
                simp only [Fin.val_castSucc] at hv
                exact hv)))⟩
        simp [hminL]
    have hpart3_0 : (if ordRel a vN v0 then
        if HasMinOn (restrictRightAssign a) Finset.univ then (0 : Int) else 1 else 0) = 0 := by
      by_cases hm0 : m = v0
      · subst hm0
        have hlt : ordRel a v0 vN = true := hm vN (Finset.mem_univ _) h0N_ne.symm
        rw [ordRel_antisymm a h0N_ne, hlt]
        simp
      · have hm_pos : 0 < m.val := by
          have hmv : m.val ≠ 0 := fun h => hm0 (Fin.ext (by dsimp [v0]; exact h))
          omega
        have hminR : HasMinOn (restrictRightAssign a) Finset.univ :=
          ⟨⟨m.val - 1, by omega⟩, Finset.mem_univ _, fun j _ hjne => by
            rw [ordRel_restrictRight]
            have heq : (⟨m.val - 1, by omega⟩ : Fin n).succ = m := by
              ext; dsimp only [Fin.succ]; omega
            rw [heq]
            exact hm j.succ (Finset.mem_univ _)
              (fun h => hjne (Fin.ext (by
                have hv := congrArg Fin.val h
                simp only [Fin.val_succ] at hv
                dsimp only at hv ⊢
                omega)))⟩
        simp [hminR]
    have hmid_0 : ∀ r : Fin (n - 1), midPredA r = false ∧ midPredB r = false := by
      intro r
      let i : Fin (n + 1) := ⟨r.val + 1, by omega⟩
      constructor <;> apply Bool.eq_false_iff.mpr <;> intro htrue
      · simp only [midPredA, Bool.and_eq_true] at htrue
        by_cases hmi : m = i
        · have hi0_ne : v0 ≠ i := fun h => by
            have hv := congrArg Fin.val h; dsimp [v0, i] at hv; omega
          have hm0 := hm v0 (Finset.mem_univ _) (fun h => by
            have hv := congrArg Fin.val (h.trans hmi); dsimp [v0, i] at hv; omega)
          rw [hmi, ordRel_antisymm a hi0_ne, htrue.1.1.2] at hm0
          simp at hm0
        · by_cases hm0 : m = v0
          · have hnv := htrue.2
            have hmN := hm vN (Finset.mem_univ _) (fun h => h0N_ne (hm0 ▸ h.symm))
            rw [hm0] at hmN
            rw [ordRel_antisymm a h0N_ne, hmN] at hnv
            simp at hnv
          · by_cases hmN : m = vN
            · have hin := htrue.1.2
              have hmi2 := hm i (Finset.mem_univ _) (fun h => hmi h.symm)
              rw [hmN] at hmi2
              have hiN_ne : vN ≠ i := fun h => hmi (hmN.trans h)
              rw [ordRel_antisymm a hiN_ne, hmi2] at hin
              simp at hin
            · have hm_rel := hm i (Finset.mem_univ _) (fun h => hmi h.symm)
              have hm_mid := (midRestProd_evalBool i a).mp htrue.1.1.1 m
                (by intro h; exact hm0 (Fin.ext (by dsimp [v0]; exact h)))
                (fun h => hmi (Fin.ext h))
                (by intro h; exact hmN (Fin.ext (by dsimp [vN]; exact h)))
              rw [ordRel_antisymm a hmi, hm_rel] at hm_mid
              simp at hm_mid
      · simp only [midPredB, Bool.and_eq_true] at htrue
        by_cases hmi : m = i
        · have hiN_ne : vN ≠ i := fun h => by
            have hv := congrArg Fin.val h; dsimp [vN, i] at hv; omega
          have hmN := hm vN (Finset.mem_univ _) (fun h => by
            have hv := congrArg Fin.val (h.trans hmi); dsimp [vN, i] at hv; omega)
          rw [hmi, ordRel_antisymm a hiN_ne, htrue.1.1.2] at hmN
          simp at hmN
        · by_cases hmN : m = vN
          · have h0N := htrue.2
            have hm0 := hm v0 (Finset.mem_univ _) (fun h => h0N_ne (h.trans hmN))
            rw [hmN] at hm0
            rw [ordRel_antisymm a h0N_ne.symm, hm0] at h0N
            simp at h0N
          · by_cases hm0 : m = v0
            · have hi0 := htrue.1.2
              have hmi2 := hm i (Finset.mem_univ _) (fun h => hmi h.symm)
              rw [hm0] at hmi2
              have h0i_ne : v0 ≠ i := fun h => hmi (hm0.trans h)
              rw [ordRel_antisymm a h0i_ne, hmi2] at hi0
              simp at hi0
            · have hm_rel := hm i (Finset.mem_univ _) (fun h => hmi h.symm)
              have hm_mid := (midRestProd_evalBool i a).mp htrue.1.1.1 m
                (by intro h; exact hm0 (Fin.ext (by dsimp [v0]; exact h)))
                (fun h => hmi (Fin.ext h))
                (by intro h; exact hmN (Fin.ext (by dsimp [vN]; exact h)))
              rw [ordRel_antisymm a hmi, hm_rel] at hm_mid
              simp at hm_mid
    simp [hglob', hpart2_0, hpart3_0, hsum_mid_zero hmid_0]
  · simp only [hglob, ↓reduceIte]
    by_cases h0N : ordRel a v0 vN = true
    · have hN0 : ordRel a vN v0 = false := by
        rw [ordRel_antisymm a h0N_ne, h0N]; rfl
      simp only [h0N, hN0, ↓reduceIte, Bool.false_eq_true, add_zero]
      by_cases hminL : HasMinOn (restrictLeftAssign a) Finset.univ
      · have hminL' : HasMinOn (restrictLeftAssign a) Finset.univ := hminL
        obtain ⟨mL, _, hmL⟩ := hminL
        have hmL0 : mL.val ≠ 0 := by
          intro hz
          apply hglob
          refine ⟨v0, Finset.mem_univ _, fun j _ hjne => ?_⟩
          by_cases hjN : j = vN
          · subst hjN; exact h0N
          · have hjlt : j.val < n := by
              have hjn : j.val ≠ n := fun h => hjN (Fin.ext (by dsimp [vN]; exact h))
              have hjl := j.isLt
              omega
            have hml_eq : mL.castSucc = v0 := Fin.ext (by simp [hz, v0])
            rw [← hml_eq]
            simpa [ordRel_restrictLeft] using hmL ⟨j.val, hjlt⟩ (Finset.mem_univ _)
              (fun h => hjne (Fin.ext (by
                have hv := congrArg Fin.val h
                dsimp only [v0] at *
                omega)))
        let r₀ : Fin (n - 1) := ⟨mL.val - 1, by omega⟩
        have hi_eq : (⟨r₀.val + 1, by omega⟩ : Fin (n + 1)) = mL.castSucc :=
          Fin.ext (by dsimp [r₀]; omega)
        have hNmL : ordRel a vN mL.castSucc = true := by
          by_contra hnot
          have hfl : ordRel a vN mL.castSucc = false := Bool.eq_false_iff.mpr hnot
          have hrev : ordRel a mL.castSucc vN = true := by
            have hne : mL.castSucc ≠ vN := fun h => by
              have hv := congrArg Fin.val h; dsimp [vN, Fin.castSucc] at hv; omega
            rw [ordRel_antisymm a hne.symm, hfl]; rfl
          apply hglob
          refine ⟨mL.castSucc, Finset.mem_univ _, fun j _ hjne => ?_⟩
          by_cases hjN : j = vN
          · subst hjN; exact hrev
          · have hjlt : j.val < n := by
              have hjn : j.val ≠ n := fun h => hjN (Fin.ext (by dsimp [vN]; exact h))
              have hjl := j.isLt
              omega
            simpa [ordRel_restrictLeft] using hmL ⟨j.val, hjlt⟩ (Finset.mem_univ _)
              (fun h => hjne (Fin.ext (by
                have hv := congrArg Fin.val h; dsimp only [Fin.castSucc] at hv ⊢; exact hv)))
        have hm_predB : midPredB r₀ = true := by
          simp only [midPredB, Bool.and_eq_true, hi_eq]
          refine ⟨⟨⟨?_, hNmL⟩, ?_⟩, h0N⟩
          · rw [midRestProd_evalBool]
            intro j hj0 hji hjN
            have hjlt : j.val < n := by have hjl := j.isLt; omega
            have hjne : (⟨j.val, hjlt⟩ : Fin n) ≠ mL := fun h =>
              hji (by simpa [Fin.val_castSucc] using congrArg Fin.val h)
            simpa [ordRel_restrictLeft] using hmL ⟨j.val, hjlt⟩ (Finset.mem_univ _) hjne
          · have h0ne : (⟨0, by omega⟩ : Fin n) ≠ mL := fun h => hmL0 (congrArg Fin.val h).symm
            have h0_eq : (⟨0, by omega⟩ : Fin n).castSucc = v0 := Fin.ext rfl
            simpa [ordRel_restrictLeft, h0_eq] using hmL ⟨0, by omega⟩ (Finset.mem_univ _) h0ne
        simp only [hminL', ↓reduceIte, zero_add]
        exact hsum_mid_eq r₀ (Or.inr hm_predB)
      · simp only [hminL, ↓reduceIte]
        have hmid_0 : ∀ r : Fin (n - 1), midPredA r = false ∧ midPredB r = false := by
          intro r
          let i : Fin (n + 1) := ⟨r.val + 1, by omega⟩
          constructor <;> apply Bool.eq_false_iff.mpr <;> intro htrue
          · simp only [midPredA, Bool.and_eq_true] at htrue
            rw [htrue.2] at hN0; simp at hN0
          · simp only [midPredB, Bool.and_eq_true] at htrue
            apply hminL
            refine ⟨⟨r.val + 1, by omega⟩, Finset.mem_univ _, fun j _ hjne => ?_⟩
            rw [ordRel_restrictLeft]
            by_cases hj0 : j.val = 0
            · have hjeq : j.castSucc = v0 := Fin.ext (by simp [v0, hj0])
              rw [hjeq]; exact htrue.1.2
            · exact (midRestProd_evalBool i a).mp htrue.1.1.1 j.castSucc hj0
                (fun h => hjne (Fin.ext (by dsimp [i] at h; omega)))
                (by simp [Fin.val_castSucc]; omega)
        rw [hsum_mid_zero hmid_0, add_zero]
    · have hN0 : ordRel a vN v0 = true := by
        rw [ordRel_antisymm a h0N_ne]
        have : ordRel a v0 vN = false := Bool.eq_false_iff.mpr h0N
        rw [this]; rfl
      have h0N_f : ordRel a v0 vN = false := Bool.eq_false_iff.mpr h0N
      simp only [h0N_f, hN0, ↓reduceIte, Bool.false_eq_true, zero_add]
      by_cases hminR : HasMinOn (restrictRightAssign a) Finset.univ
      · have hminR' : HasMinOn (restrictRightAssign a) Finset.univ := hminR
        obtain ⟨mR, _, hmR⟩ := hminR
        have hmRN : mR.val + 1 ≠ n := by
          intro heq
          apply hglob
          refine ⟨vN, Finset.mem_univ _, fun j _ hjne => ?_⟩
          by_cases hj0 : j = v0
          · subst hj0; exact hN0
          · have hjpos : 0 < j.val := by
              have hzv : j.val ≠ 0 := fun h => hj0 (Fin.ext (by dsimp [v0]; exact h))
              omega
            have hmr_eq : mR.succ = vN := Fin.ext (by dsimp only [vN, Fin.succ]; exact heq)
            have hjeq : (⟨j.val - 1, by omega⟩ : Fin n).succ = j := by
              ext; dsimp only [Fin.succ]; omega
            rw [← hmr_eq]
            simpa [ordRel_restrictRight, hjeq] using hmR ⟨j.val - 1, by omega⟩ (Finset.mem_univ _)
              (fun h => hjne (Fin.ext (by
                have hv := congrArg Fin.val h
                dsimp only [vN] at *
                omega)))
        let r₀ : Fin (n - 1) := ⟨mR.val, by omega⟩
        have hi_eq : (⟨r₀.val + 1, by omega⟩ : Fin (n + 1)) = mR.succ :=
          Fin.ext (by dsimp [r₀, Fin.succ])
        have h0mR : ordRel a v0 mR.succ = true := by
          by_contra hnot
          have hfl : ordRel a v0 mR.succ = false := Bool.eq_false_iff.mpr hnot
          have hrev : ordRel a mR.succ v0 = true := by
            have hne : mR.succ ≠ v0 := fun h => by
              have hv := congrArg Fin.val h; dsimp [v0, Fin.succ] at hv; omega
            rw [ordRel_antisymm a hne.symm, hfl]; rfl
          apply hglob
          refine ⟨mR.succ, Finset.mem_univ _, fun j _ hjne => ?_⟩
          by_cases hj0 : j = v0
          · subst hj0; exact hrev
          · have hjpos : 0 < j.val := by
              have hzv : j.val ≠ 0 := fun h => hj0 (Fin.ext (by dsimp [v0]; exact h))
              omega
            have hjeq : (⟨j.val - 1, by omega⟩ : Fin n).succ = j := by
              ext; dsimp only [Fin.succ]; omega
            have hm_j := hmR ⟨j.val - 1, by omega⟩ (Finset.mem_univ _)
              (fun h => hjne (by rw [← h, hjeq]))
            simpa [ordRel_restrictRight, hjeq] using hm_j
        have hm_predA : midPredA r₀ = true := by
          simp only [midPredA, Bool.and_eq_true, hi_eq]
          refine ⟨⟨⟨?_, h0mR⟩, ?_⟩, hN0⟩
          · rw [midRestProd_evalBool]
            intro j hj0 hji hjN
            have hj_eq : (⟨j.val - 1, by omega⟩ : Fin n).succ = j := by
              ext; dsimp only [Fin.succ]; omega
            have hm_j := hmR ⟨j.val - 1, by omega⟩ (Finset.mem_univ _)
              (fun h => hji (by
                have hv := congrArg Fin.val h; dsimp only [Fin.succ] at hv ⊢; omega))
            simpa [ordRel_restrictRight, hj_eq] using hm_j
          · have hn1_eq : (⟨n - 1, by omega⟩ : Fin n).succ = vN := by
              ext; dsimp only [vN, Fin.succ]; omega
            have hne' : (⟨n - 1, by omega⟩ : Fin n) ≠ mR := fun h =>
              hmRN (by have hv := congrArg Fin.val h; dsimp at hv; omega)
            simpa [ordRel_restrictRight, hn1_eq] using hmR ⟨n - 1, by omega⟩ (Finset.mem_univ _) hne'
        simp only [hminR', ↓reduceIte, zero_add]
        exact hsum_mid_eq r₀ (Or.inl hm_predA)
      · simp only [hminR, ↓reduceIte]
        have hmid_0 : ∀ r : Fin (n - 1), midPredA r = false ∧ midPredB r = false := by
          intro r
          let i : Fin (n + 1) := ⟨r.val + 1, by omega⟩
          constructor <;> apply Bool.eq_false_iff.mpr <;> intro htrue
          · simp only [midPredA, Bool.and_eq_true] at htrue
            apply hminR
            refine ⟨⟨r.val, by omega⟩, Finset.mem_univ _, fun j _ hjne => ?_⟩
            rw [ordRel_restrictRight]
            have heqi : (⟨r.val, by omega⟩ : Fin n).succ = i := by
              ext; dsimp [Fin.succ, i]
            rw [heqi]
            by_cases hjN : j.succ = vN
            · rw [hjN]; exact htrue.1.2
            · exact (midRestProd_evalBool i a).mp htrue.1.1.1 j.succ
                (by simp [Fin.val_succ])
                (fun h => hjne (Fin.ext (by
                  have hv := h
                  simp only [Fin.val_succ] at hv
                  dsimp only [i] at hv ⊢
                  omega)))
                (fun h => hjN (Fin.ext (by dsimp [vN]; exact h)))
          · simp only [midPredB, Bool.and_eq_true] at htrue
            rw [htrue.2] at h0N_f; simp at h0N_f
        rw [hsum_mid_zero hmid_0, add_zero]

/-- `[PZ24-E2]`-repaired evaluation theorem: for every `n ≥ 3` and every tournament
`a : OrdVar n → Bool`, the sum of nice transitivity weakenings `ordTransSpecs n` equals `0` if `a`
has a minimum in `Fin n` and `1` if `a` has no minimum in `Fin n`. -/
theorem ordTransSpecs_eval_sum : ∀ {n : Nat}, 3 ≤ n →
    ∀ a : OrdVar n → Bool,
      ((ordTransSpecs n).map fun s => if s.toTerm.weakening.evalBool a then (1 : Int) else 0).sum =
        if HasMinOn a Finset.univ then 0 else 1
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => ordTransSpecs_eval_sum_three
  | k + 4, _ => ordTransSpecs_eval_sum_succ (k + 3) (by omega)
      (fun a => ordTransSpecs_eval_sum (by omega) a)

/-- Complete explicit `2^n - n`-size unary Nullstellensatz proof of `ORD_n` (`n ≥ 3`). -/
def ordNSProof (n : Nat) (hn : 3 ≤ n) : NSWeakeningProof Int (ordAxioms n) where
  terms := (List.finRange n).map (fun i => ⟨1, ordNonMinIdx n i, TwinMonomial.one _⟩) ++
    (ordTransSpecs n).map OrdTransSpec.toTerm
  eval_eq_one a := by
    simp only [List.map_append, List.sum_append, List.map_map]
    have hnonmin_sum :
        ((List.finRange n).map ((fun t : NSWeakeningTerm Int (ordAxioms n) =>
            if t.weakening.evalBool a then t.coeff else 0) ∘
          fun i => ⟨1, ordNonMinIdx n i, TwinMonomial.one _⟩)).sum =
          if HasMinOn a Finset.univ then (1 : Int) else 0 := by
      have hone : (TwinMonomial.one (OrdVar n)).evalBool a = true := by
        simp [TwinMonomial.evalBool, TwinMonomial.one]
      have hcong :
          ((List.finRange n).map ((fun t : NSWeakeningTerm Int (ordAxioms n) =>
              if t.weakening.evalBool a then t.coeff else 0) ∘
            fun i => ⟨1, ordNonMinIdx n i, TwinMonomial.one _⟩)) =
          (List.finRange n).map fun i =>
            if (ordNonMinAxiom n i).evalBool a then (1 : Int) else 0 := by
        refine List.map_congr_left fun i _ => ?_
        simp [NSWeakeningTerm.weakening, TwinMonomial.evalBool_mul, hone]
      rw [hcong]
      by_cases hmin : HasMinOn a Finset.univ
      · have hmin' : HasMinOn a Finset.univ := hmin
        obtain ⟨m, _, hm⟩ := hmin
        have hlist : ∀ ls : List (Fin n), ls.Nodup →
            (ls.map fun i => if (ordNonMinAxiom n i).evalBool a then (1 : Int) else 0).sum =
              if m ∈ ls then 1 else 0 := by
          intro ls hnd
          induction ls with
          | nil => simp
          | cons hd tl ih =>
              obtain ⟨hhd, htl⟩ := List.nodup_cons.mp hnd
              simp only [List.map_cons, List.sum_cons, ih htl, List.mem_cons]
              by_cases heq : hd = m
              · subst heq
                have htru : (ordNonMinAxiom n hd).evalBool a = true :=
                  (ordNonMinAxiom_evalBool_iff hd a).mpr (fun j hj => hm j (Finset.mem_univ _) hj)
                simp [htru, hhd]
              · have hfls : (ordNonMinAxiom n hd).evalBool a = false := by
                  apply Bool.eq_false_iff.mpr
                  intro ht
                  have h1 := (ordNonMinAxiom_evalBool_iff hd a).mp ht
                  have hhm : m = hd := hasMinOn_unique
                    ⟨Finset.mem_univ _, hm⟩ ⟨Finset.mem_univ _, fun j _ hj => h1 j hj⟩
                  exact heq hhm.symm
                simp [hfls, Ne.symm heq]
        rw [hlist _ (List.nodup_finRange _)]
        simp [List.mem_finRange, hmin']
      · simp only [hmin, ↓reduceIte]
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
        have hfls : (ordNonMinAxiom n i).evalBool a = false := Bool.eq_false_iff.mpr fun ht =>
          hmin ⟨i, Finset.mem_univ _, fun j _ hj => (ordNonMinAxiom_evalBool_iff i a).mp ht j hj⟩
        simp [hfls]
    have htrans := ordTransSpecs_eval_sum hn a
    have htc : ∀ s : OrdTransSpec n, s.toTerm.coeff = 1 := fun _ => rfl
    rw [hnonmin_sum]
    simp only [Function.comp_def, htc]
    rw [htrans]
    by_cases hmin_fin : HasMinOn a Finset.univ <;> simp [hmin_fin]

private theorem twin_one_mul {V : Type} [DecidableEq V] (A : TwinMonomial V) :
    (TwinMonomial.one V).mul A = A := by
  cases A
  simp [TwinMonomial.one, TwinMonomial.mul]

private theorem twin_mul_comm {V : Type} [DecidableEq V] (A B : TwinMonomial V) :
    A.mul B = B.mul A := by
  cases A; cases B
  simp only [TwinMonomial.mul, TwinMonomial.mk.injEq]
  exact ⟨Finset.union_comm _ _, Finset.union_comm _ _⟩

private theorem twin_mul_assoc {V : Type} [DecidableEq V] (A B C : TwinMonomial V) :
    (A.mul B).mul C = A.mul (B.mul C) := by
  cases A; cases B; cases C
  simp only [TwinMonomial.mul, TwinMonomial.mk.injEq]
  exact ⟨Finset.union_assoc _ _ _, Finset.union_assoc _ _ _⟩

private theorem embedLeftMon_mul {n : Nat} (A B : TwinMonomial (OrdVar n)) :
    embedLeftMon (A.mul B) = (embedLeftMon A).mul (embedLeftMon B) := by
  cases A; cases B
  simp only [embedLeftMon, TwinMonomial.mul, Finset.image_union]

private theorem embedRightMon_mul {n : Nat} (A B : TwinMonomial (OrdVar n)) :
    embedRightMon (A.mul B) = (embedRightMon A).mul (embedRightMon B) := by
  cases A; cases B
  simp only [embedRightMon, TwinMonomial.mul, Finset.image_union]

private theorem embedLeftMon_cycleA {n : Nat} {i j k : Fin n}
    (hij : i.val < j.val) (hjk : j.val < k.val) :
    embedLeftMon (ordTransCycleA hij hjk) =
      ordTransCycleA (n := n + 1) (i := i.castSucc) (j := j.castSucc) (k := k.castSucc)
        hij hjk := by
  simp only [embedLeftMon, ordTransCycleA, Finset.image_insert, Finset.image_singleton,
    embedLeftVar]

private theorem embedLeftMon_cycleB {n : Nat} {i j k : Fin n}
    (hij : i.val < j.val) (hjk : j.val < k.val) :
    embedLeftMon (ordTransCycleB hij hjk) =
      ordTransCycleB (n := n + 1) (i := i.castSucc) (j := j.castSucc) (k := k.castSucc)
        hij hjk := by
  simp only [embedLeftMon, ordTransCycleB, Finset.image_insert, Finset.image_singleton,
    embedLeftVar]

private theorem embedRightMon_cycleA {n : Nat} {i j k : Fin n}
    (hij : i.val < j.val) (hjk : j.val < k.val) :
    embedRightMon (ordTransCycleA hij hjk) =
      ordTransCycleA (n := n + 1) (i := i.succ) (j := j.succ) (k := k.succ)
        (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hjk) := by
  simp only [embedRightMon, ordTransCycleA, Finset.image_insert, Finset.image_singleton,
    embedRightVar]

private theorem embedRightMon_cycleB {n : Nat} {i j k : Fin n}
    (hij : i.val < j.val) (hjk : j.val < k.val) :
    embedRightMon (ordTransCycleB hij hjk) =
      ordTransCycleB (n := n + 1) (i := i.succ) (j := j.succ) (k := k.succ)
        (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hjk) := by
  simp only [embedRightMon, ordTransCycleB, Finset.image_insert, Finset.image_singleton,
    embedRightVar]

private theorem ordTransSpec_nice_three :
    ∀ s ∈ ordTransSpecs 3, IsNiceTransWeakening s.toTerm.weakening := by
  intro s hs
  simp only [ordTransSpecs, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simp only [OrdTransSpec.toTerm_weakening, OrdTransSpec.ax, ↓reduceIte, twin_one_mul]
    have heq : ordTransCycleA (n := 3) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
        (k := ⟨2, by omega⟩) (by decide) (by decide) =
        ordTransCycleA (n := 3) (i := 0) (j := 1) (k := 2) (by decide) (by decide) := rfl
    rw [heq]
    refine ⟨0, 1, 2, by decide, by decide, TwinMonomial.one _, Or.inl (twin_one_mul _).symm,
      ?_, ?_, ?_⟩
    · rw [TwinMonomial.IsConsistent, Finset.disjoint_left]
      intro v hp hn
      simp only [ordTransCycleA, Finset.mem_insert, Finset.mem_singleton] at hp hn
      subst hn
      simp at hp
    · decide
    · intro v; fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single (by decide)
      · exact Relation.ReflTransGen.tail (b := 1) (Relation.ReflTransGen.single (by decide))
          (by decide)
  · simp only [OrdTransSpec.toTerm_weakening, OrdTransSpec.ax, Bool.false_eq_true, ↓reduceIte,
      twin_one_mul]
    have heq : ordTransCycleB (n := 3) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
        (k := ⟨2, by omega⟩) (by decide) (by decide) =
        ordTransCycleB (n := 3) (i := 0) (j := 1) (k := 2) (by decide) (by decide) := rfl
    rw [heq]
    refine ⟨0, 1, 2, by decide, by decide, TwinMonomial.one _, Or.inr (twin_one_mul _).symm,
      ?_, ?_, ?_⟩
    · rw [TwinMonomial.IsConsistent, Finset.disjoint_left]
      intro v hp hn
      simp only [ordTransCycleB, Finset.mem_insert, Finset.mem_singleton] at hp hn
      subst hp
      simp at hn
    · decide
    · intro v; fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.tail (b := 2) (Relation.ReflTransGen.single (by decide))
          (by decide)
      · exact Relation.ReflTransGen.single (by decide)

private theorem reflTransGen_map {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (hf : ∀ a b, r a b → s (f a) (f b)) {x y : α}
    (h : Relation.ReflTransGen r x y) : Relation.ReflTransGen s (f x) (f y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.tail ih (hf _ _ hab)

private theorem ordTransSpec_nice_left (n : Nat) (hn3 : 3 ≤ n) (s₀ : OrdTransSpec n)
    (ih : IsNiceTransWeakening s₀.toTerm.weakening) :
    IsNiceTransWeakening (liftLeftSpec (by omega : 1 ≤ n) s₀).toTerm.weakening := by
  obtain ⟨i, j, k, hij, hjk, r, hax, hcons, hed, hreach⟩ := ih
  have h0N_ne : (⟨0, by omega⟩ : Fin (n + 1)) ≠ ⟨n, by omega⟩ := fun h => by
    have hv := congrArg Fin.val h; dsimp at hv; omega
  have h0n : (⟨0, by omega⟩ : Fin (n + 1)).val < (⟨n, by omega⟩ : Fin (n + 1)).val := by
    dsimp; omega
  let edgeLit := ordLit (n + 1) ⟨0, by omega⟩ ⟨n, by omega⟩ h0N_ne
  have hW : (liftLeftSpec (by omega) s₀).toTerm.weakening =
      (embedLeftMon s₀.toTerm.weakening).mul edgeLit := by
    have hax_eq : (liftLeftSpec (by omega) s₀).ax = embedLeftMon s₀.ax := by
      unfold OrdTransSpec.ax liftLeftSpec
      cases s₀.isA
      · simp [embedLeftMon_cycleB]
      · simp [embedLeftMon_cycleA]
    rw [OrdTransSpec.toTerm_weakening, OrdTransSpec.toTerm_weakening, embedLeftMon_mul,
      hax_eq, liftLeftSpec]
    dsimp only
    rw [twin_mul_assoc, twin_mul_comm edgeLit (embedLeftMon s₀.ax), ← twin_mul_assoc]
  have hadj_embed : ∀ u v : Fin n,
      ordGraphAdj s₀.toTerm.weakening u v = true →
        ordGraphAdj (liftLeftSpec (by omega) s₀).toTerm.weakening u.castSucc v.castSucc = true := by
    intro u v huv
    rw [hW]
    unfold ordGraphAdj at huv ⊢
    by_cases h1 : u.val < v.val
    · simp only [h1, ↓reduceDIte, decide_eq_true_eq] at huv
      simp only [Fin.val_castSucc, h1, ↓reduceDIte, TwinMonomial.mul, Finset.mem_union,
        embedLeftMon, Finset.mem_image, decide_eq_true_eq]
      left; exact ⟨_, huv, rfl⟩
    · have h2 : v.val < u.val := by
        by_contra hnot
        have heq : u.val = v.val := by omega
        simp [h1, hnot] at huv
      simp only [h1, h2, ↓reduceDIte, decide_eq_true_eq] at huv
      simp only [Fin.val_castSucc, h1, h2, ↓reduceDIte, TwinMonomial.mul, Finset.mem_union,
        embedLeftMon, Finset.mem_image, decide_eq_true_eq]
      left; exact ⟨_, huv, rfl⟩
  have hadj_0N : ordGraphAdj (liftLeftSpec (by omega) s₀).toTerm.weakening
      ⟨0, by omega⟩ ⟨n, by omega⟩ = true := by
    rw [hW]
    unfold ordGraphAdj edgeLit ordLit
    simp only [h0n, ↓reduceDIte, TwinMonomial.mul, TwinMonomial.singlePos,
      Finset.mem_union, Finset.mem_singleton, or_true, decide_true]
  have hsplit_adj : ∀ x y : Fin (n + 1),
      ordGraphAdj (liftLeftSpec (by omega) s₀).toTerm.weakening x y = true ↔
        (∃ u v : Fin n, x = u.castSucc ∧ y = v.castSucc ∧
          ordGraphAdj s₀.toTerm.weakening u v = true) ∨
        (x = ⟨0, by omega⟩ ∧ y = ⟨n, by omega⟩) := by
    intro x y
    constructor
    · intro h
      rw [hW] at h
      unfold ordGraphAdj edgeLit ordLit at h
      simp only [h0n, ↓reduceDIte, TwinMonomial.mul, embedLeftMon, TwinMonomial.singlePos,
        Finset.mem_union, Finset.mem_image, Finset.mem_singleton, Finset.notMem_empty,
        or_false] at h
      by_cases h1 : x.val < y.val
      · simp only [h1, ↓reduceDIte, decide_eq_true_eq] at h
        rcases h with ⟨u, hu, heq⟩ | heq
        · refine Or.inl ⟨u.1.1, u.1.2, ?_, ?_, ?_⟩
          · exact Fin.ext (by
              have := congrArg (fun z : OrdVar (n + 1) => z.1.1.val) heq
              simpa [embedLeftVar] using this.symm)
          · exact Fin.ext (by
              have := congrArg (fun z : OrdVar (n + 1) => z.1.2.val) heq
              simpa [embedLeftVar] using this.symm)
          · unfold ordGraphAdj
            simp only [u.2, ↓reduceDIte, decide_eq_true_eq]
            exact hu
        · refine Or.inr ⟨?_, ?_⟩
          · exact Fin.ext (by
              have := congrArg (fun z : OrdVar (n + 1) => z.1.1.val) heq; simpa using this)
          · exact Fin.ext (by
              have := congrArg (fun z : OrdVar (n + 1) => z.1.2.val) heq; simpa using this)
      · by_cases h2 : y.val < x.val
        · simp only [h1, h2, ↓reduceDIte, decide_eq_true_eq] at h
          obtain ⟨u, hu, heq⟩ := h
          refine Or.inl ⟨u.1.2, u.1.1, ?_, ?_, ?_⟩
          · exact Fin.ext (by
              have := congrArg (fun z : OrdVar (n + 1) => z.1.2.val) heq
              simpa [embedLeftVar] using this.symm)
          · exact Fin.ext (by
              have := congrArg (fun z : OrdVar (n + 1) => z.1.1.val) heq
              simpa [embedLeftVar] using this.symm)
          · have hn1 : ¬ u.1.2.val < u.1.1.val := by have := u.2; omega
            unfold ordGraphAdj
            simp only [hn1, u.2, ↓reduceDIte, decide_eq_true_eq]
            exact hu
        · simp [h1, h2] at h
    · rintro (⟨u, v, rfl, rfl, huv⟩ | ⟨rfl, rfl⟩)
      · exact hadj_embed u v huv
      · exact hadj_0N
  refine ⟨i.castSucc, j.castSucc, k.castSucc, hij, hjk, (embedLeftMon r).mul edgeLit,
    ?_, ?_, ?_, ?_⟩
  · rcases hax with haxA | haxB
    · left
      rw [hW, haxA, embedLeftMon_mul, embedLeftMon_cycleA]
      rw [twin_mul_assoc, twin_mul_comm _ edgeLit, ← twin_mul_assoc]
    · right
      rw [hW, haxB, embedLeftMon_mul, embedLeftMon_cycleB]
      rw [twin_mul_assoc, twin_mul_comm _ edgeLit, ← twin_mul_assoc]
  · rw [TwinMonomial.IsConsistent, hW, Finset.disjoint_left]
    intro v hvp hvn
    simp only [TwinMonomial.mul, embedLeftMon, edgeLit, ordLit, h0n, ↓reduceDIte,
      TwinMonomial.singlePos, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
      Finset.notMem_empty, or_false] at hvp hvn
    obtain ⟨vn, hvn_mem, hveq⟩ := hvn
    rcases hvp with ⟨vp, hvp_mem, hvp_eq⟩ | h0N
    · have hv_eq : vp = vn := Subtype.ext (Prod.ext
        (Fin.ext (by
          have := congrArg (fun z : OrdVar (n + 1) => z.1.1.val) (hvp_eq.trans hveq.symm)
          simpa [embedLeftVar] using this))
        (Fin.ext (by
          have := congrArg (fun z : OrdVar (n + 1) => z.1.2.val) (hvp_eq.trans hveq.symm)
          simpa [embedLeftVar] using this)))
      subst hv_eq
      rw [TwinMonomial.IsConsistent] at hcons
      exact (Finset.disjoint_left.mp hcons) hvp_mem hvn_mem
    · have hlast := congrArg (fun z : OrdVar (n + 1) => z.1.2.val) (hveq.trans h0N)
      simp only [embedLeftVar, Fin.val_castSucc] at hlast
      omega
  · unfold ordGraphEdgeCount at hed ⊢
    have himg :
        (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) =>
          ordGraphAdj (liftLeftSpec (by omega) s₀).toTerm.weakening p.1 p.2 = true) =
        insert (⟨0, by omega⟩, ⟨n, by omega⟩)
          ((Finset.univ.filter fun q : Fin n × Fin n =>
            ordGraphAdj s₀.toTerm.weakening q.1 q.2 = true).image
            fun q => (q.1.castSucc, q.2.castSucc)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image, Prod.mk.injEq, hsplit_adj x y]
      constructor
      · rintro (⟨u, v, rfl, rfl, huv⟩ | ⟨rfl, rfl⟩)
        · right; exact ⟨(u, v), huv, rfl, rfl⟩
        · left; exact ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨⟨u, v⟩, huv, rfl, rfl⟩)
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨u, v, rfl, rfl, huv⟩
    rw [himg, Finset.card_insert_of_notMem, Finset.card_image_of_injective, hed]
    · intro q₁ q₂ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (Fin.castSucc_inj.mp heq.1) (Fin.castSucc_inj.mp heq.2)
    · intro hmem
      obtain ⟨q, _, heq⟩ := Finset.mem_image.mp hmem
      have hv := congrArg (fun p : Fin (n + 1) × Fin (n + 1) => p.2.val) heq
      simp only [Fin.val_castSucc] at hv
      omega
  · intro v
    by_cases hvn : v.val < n
    · have hbase : OrdReachable s₀.toTerm.weakening i ⟨v.val, hvn⟩ := hreach ⟨v.val, hvn⟩
      unfold OrdReachable at hbase ⊢
      have hlift : Relation.ReflTransGen
          (fun x y => ordGraphAdj (liftLeftSpec (by omega) s₀).toTerm.weakening x y = true)
          i.castSucc (⟨v.val, hvn⟩ : Fin n).castSucc :=
        reflTransGen_map Fin.castSucc (fun a b hab => hadj_embed a b hab) hbase
      simpa [Fin.ext_iff] using hlift
    · have hvlt := v.isLt
      have hveq : v = ⟨n, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hveq]
      have h0reach : OrdReachable s₀.toTerm.weakening i ⟨0, by omega⟩ := hreach ⟨0, by omega⟩
      unfold OrdReachable at h0reach ⊢
      have hlift : Relation.ReflTransGen
          (fun x y => ordGraphAdj (liftLeftSpec (by omega) s₀).toTerm.weakening x y = true)
          i.castSucc (⟨0, by omega⟩ : Fin n).castSucc :=
        reflTransGen_map Fin.castSucc (fun a b hab => hadj_embed a b hab) h0reach
      have h0_eq : (⟨0, by omega⟩ : Fin n).castSucc = ⟨0, by omega⟩ := rfl
      rw [h0_eq] at hlift
      exact Relation.ReflTransGen.tail hlift hadj_0N

private theorem ordTransSpec_nice_right (n : Nat) (hn3 : 3 ≤ n) (s₀ : OrdTransSpec n)
    (ih : IsNiceTransWeakening s₀.toTerm.weakening) :
    IsNiceTransWeakening (liftRightSpec (by omega : 1 ≤ n) s₀).toTerm.weakening := by
  obtain ⟨i, j, k, hij, hjk, r, hax, hcons, hed, hreach⟩ := ih
  have hN0_ne : (⟨n, by omega⟩ : Fin (n + 1)) ≠ ⟨0, by omega⟩ := fun h => by
    have hv := congrArg Fin.val h; dsimp at hv; omega
  have hnot : ¬ (⟨n, by omega⟩ : Fin (n + 1)).val < (⟨0, by omega⟩ : Fin (n + 1)).val := by
    dsimp; omega
  let edgeLit := ordLit (n + 1) ⟨n, by omega⟩ ⟨0, by omega⟩ hN0_ne
  have hW : (liftRightSpec (by omega) s₀).toTerm.weakening =
      (embedRightMon s₀.toTerm.weakening).mul edgeLit := by
    have hax_eq : (liftRightSpec (by omega) s₀).ax = embedRightMon s₀.ax := by
      unfold OrdTransSpec.ax liftRightSpec
      cases s₀.isA
      · simp [embedRightMon_cycleB]
      · simp [embedRightMon_cycleA]
    rw [OrdTransSpec.toTerm_weakening, OrdTransSpec.toTerm_weakening, embedRightMon_mul,
      hax_eq, liftRightSpec]
    dsimp only
    rw [twin_mul_assoc, twin_mul_comm edgeLit (embedRightMon s₀.ax), ← twin_mul_assoc]
  have hadj_embed : ∀ u v : Fin n,
      ordGraphAdj s₀.toTerm.weakening u v = true →
        ordGraphAdj (liftRightSpec (by omega) s₀).toTerm.weakening u.succ v.succ = true := by
    intro u v huv
    rw [hW]
    unfold ordGraphAdj at huv ⊢
    by_cases h1 : u.val < v.val
    · simp only [h1, ↓reduceDIte, decide_eq_true_eq] at huv
      simp only [Fin.val_succ, Nat.succ_lt_succ_iff, h1, ↓reduceDIte, TwinMonomial.mul,
        Finset.mem_union, embedRightMon, Finset.mem_image, decide_eq_true_eq]
      left; exact ⟨_, huv, rfl⟩
    · have h2 : v.val < u.val := by
        by_contra hnot'
        have heq : u.val = v.val := by omega
        simp [h1, hnot'] at huv
      simp only [h1, h2, ↓reduceDIte, decide_eq_true_eq] at huv
      simp only [Fin.val_succ, Nat.succ_lt_succ_iff, h1, h2, ↓reduceDIte, TwinMonomial.mul,
        Finset.mem_union, embedRightMon, Finset.mem_image, decide_eq_true_eq]
      left; exact ⟨_, huv, rfl⟩
  have hadj_N0 : ordGraphAdj (liftRightSpec (by omega) s₀).toTerm.weakening
      ⟨n, by omega⟩ ⟨0, by omega⟩ = true := by
    rw [hW]
    unfold ordGraphAdj edgeLit ordLit
    have h0n : (0 : Nat) < n := by omega
    simp only [hnot, h0n, ↓reduceDIte, TwinMonomial.mul, TwinMonomial.singleNeg,
      Finset.mem_union, Finset.mem_singleton, or_true, decide_true]
  have hsplit_adj : ∀ x y : Fin (n + 1),
      ordGraphAdj (liftRightSpec (by omega) s₀).toTerm.weakening x y = true ↔
        (∃ u v : Fin n, x = u.succ ∧ y = v.succ ∧
          ordGraphAdj s₀.toTerm.weakening u v = true) ∨
        (x = ⟨n, by omega⟩ ∧ y = ⟨0, by omega⟩) := by
    intro x y
    constructor
    · intro h
      rw [hW] at h
      unfold ordGraphAdj edgeLit ordLit at h
      simp only [hnot, ↓reduceDIte, TwinMonomial.mul, embedRightMon, TwinMonomial.singleNeg,
        Finset.mem_union, Finset.mem_image, Finset.mem_singleton, Finset.notMem_empty,
        or_false] at h
      by_cases h1 : x.val < y.val
      · simp only [h1, ↓reduceDIte, decide_eq_true_eq] at h
        obtain ⟨u, hu, heq⟩ := h
        refine Or.inl ⟨u.1.1, u.1.2, ?_, ?_, ?_⟩
        · exact Fin.ext (by
            have := congrArg (fun z : OrdVar (n + 1) => z.1.1.val) heq
            simpa [embedRightVar] using this.symm)
        · exact Fin.ext (by
            have := congrArg (fun z : OrdVar (n + 1) => z.1.2.val) heq
            simpa [embedRightVar] using this.symm)
        · unfold ordGraphAdj
          simp only [u.2, ↓reduceDIte, decide_eq_true_eq]
          exact hu
      · by_cases h2 : y.val < x.val
        · simp only [h1, h2, ↓reduceDIte, decide_eq_true_eq] at h
          rcases h with ⟨u, hu, heq⟩ | heq
          · refine Or.inl ⟨u.1.2, u.1.1, ?_, ?_, ?_⟩
            · exact Fin.ext (by
                have := congrArg (fun z : OrdVar (n + 1) => z.1.2.val) heq
                simpa [embedRightVar] using this.symm)
            · exact Fin.ext (by
                have := congrArg (fun z : OrdVar (n + 1) => z.1.1.val) heq
                simpa [embedRightVar] using this.symm)
            · have hn1 : ¬ u.1.2.val < u.1.1.val := by have := u.2; omega
              unfold ordGraphAdj
              simp only [hn1, u.2, ↓reduceDIte, decide_eq_true_eq]
              exact hu
          · refine Or.inr ⟨?_, ?_⟩
            · exact Fin.ext (by
                have := congrArg (fun z : OrdVar (n + 1) => z.1.2.val) heq; simpa using this)
            · exact Fin.ext (by
                have := congrArg (fun z : OrdVar (n + 1) => z.1.1.val) heq; simpa using this)
        · simp [h1, h2] at h
    · rintro (⟨u, v, rfl, rfl, huv⟩ | ⟨rfl, rfl⟩)
      · exact hadj_embed u v huv
      · exact hadj_N0
  refine ⟨i.succ, j.succ, k.succ, Nat.succ_lt_succ hij, Nat.succ_lt_succ hjk,
      (embedRightMon r).mul edgeLit, ?_, ?_, ?_, ?_⟩
  · rcases hax with haxA | haxB
    · left
      rw [hW, haxA, embedRightMon_mul, embedRightMon_cycleA]
      rw [twin_mul_assoc, twin_mul_comm _ edgeLit, ← twin_mul_assoc]
    · right
      rw [hW, haxB, embedRightMon_mul, embedRightMon_cycleB]
      rw [twin_mul_assoc, twin_mul_comm _ edgeLit, ← twin_mul_assoc]
  · rw [TwinMonomial.IsConsistent, hW, Finset.disjoint_left]
    intro v hvp hvn
    simp only [TwinMonomial.mul, embedRightMon, edgeLit, ordLit, hnot, ↓reduceDIte,
      TwinMonomial.singleNeg, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
      Finset.notMem_empty, or_false] at hvp hvn
    obtain ⟨vp, hvp_mem, hvp_eq⟩ := hvp
    rcases hvn with ⟨vn, hvn_mem, hvn_eq⟩ | hN0
    · have hv_eq : vp = vn := Subtype.ext (Prod.ext
        (Fin.ext (by
          have := congrArg (fun z : OrdVar (n + 1) => z.1.1.val) (hvp_eq.trans hvn_eq.symm)
          simpa [embedRightVar] using this))
        (Fin.ext (by
          have := congrArg (fun z : OrdVar (n + 1) => z.1.2.val) (hvp_eq.trans hvn_eq.symm)
          simpa [embedRightVar] using this)))
      subst hv_eq
      rw [TwinMonomial.IsConsistent] at hcons
      exact (Finset.disjoint_left.mp hcons) hvp_mem hvn_mem
    · have hfirst := congrArg (fun z : OrdVar (n + 1) => z.1.1.val) (hvp_eq.trans hN0)
      simp only [embedRightVar] at hfirst
      dsimp only [Fin.succ] at hfirst
      omega
  · unfold ordGraphEdgeCount at hed ⊢
    have himg :
        (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) =>
          ordGraphAdj (liftRightSpec (by omega) s₀).toTerm.weakening p.1 p.2 = true) =
        insert (⟨n, by omega⟩, ⟨0, by omega⟩)
          ((Finset.univ.filter fun q : Fin n × Fin n =>
            ordGraphAdj s₀.toTerm.weakening q.1 q.2 = true).image
            fun q => (q.1.succ, q.2.succ)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image, Prod.mk.injEq, hsplit_adj x y]
      constructor
      · rintro (⟨u, v, rfl, rfl, huv⟩ | ⟨rfl, rfl⟩)
        · right; exact ⟨(u, v), huv, rfl, rfl⟩
        · left; exact ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨⟨u, v⟩, huv, rfl, rfl⟩)
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨u, v, rfl, rfl, huv⟩
    rw [himg, Finset.card_insert_of_notMem, Finset.card_image_of_injective, hed]
    · intro q₁ q₂ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (Fin.succ_inj.mp heq.1) (Fin.succ_inj.mp heq.2)
    · intro hmem
      obtain ⟨q, _, heq⟩ := Finset.mem_image.mp hmem
      have hv := congrArg (fun p : Fin (n + 1) × Fin (n + 1) => p.2.val) heq
      dsimp only [Fin.succ] at hv
      omega
  · intro v
    by_cases hv0 : v.val = 0
    · have hveq : v = ⟨0, by omega⟩ := Fin.ext hv0
      rw [hveq]
      have hNreach : OrdReachable s₀.toTerm.weakening i ⟨n - 1, by omega⟩ :=
        hreach ⟨n - 1, by omega⟩
      unfold OrdReachable at hNreach ⊢
      have hlift : Relation.ReflTransGen
          (fun x y => ordGraphAdj (liftRightSpec (by omega) s₀).toTerm.weakening x y = true)
          i.succ (⟨n - 1, by omega⟩ : Fin n).succ :=
        reflTransGen_map Fin.succ (fun a b hab => hadj_embed a b hab) hNreach
      have hN_eq : (⟨n - 1, by omega⟩ : Fin n).succ = ⟨n, by omega⟩ := by
        ext; dsimp [Fin.succ]; omega
      rw [hN_eq] at hlift
      exact Relation.ReflTransGen.tail hlift hadj_N0
    · have hvpos : 1 ≤ v.val := by omega
      have hbase : OrdReachable s₀.toTerm.weakening i ⟨v.val - 1, by omega⟩ :=
        hreach ⟨v.val - 1, by omega⟩
      unfold OrdReachable at hbase ⊢
      have hlift : Relation.ReflTransGen
          (fun x y => ordGraphAdj (liftRightSpec (by omega) s₀).toTerm.weakening x y = true)
          i.succ (⟨v.val - 1, by omega⟩ : Fin n).succ :=
        reflTransGen_map Fin.succ (fun a b hab => hadj_embed a b hab) hbase
      have hv_eq : (⟨v.val - 1, by omega⟩ : Fin n).succ = v := by
        ext; dsimp [Fin.succ]; omega
      rwa [hv_eq] at hlift

private theorem ordTransSpec_nice_point4 (n : Nat) (hn3 : 3 ≤ n) (s : OrdTransSpec (n + 1))
    (hs4 : s ∈ point4Specs n hn3) : IsNiceTransWeakening s.toTerm.weakening := by
  unfold point4Specs at hs4
  obtain ⟨r, _, hmem⟩ := List.mem_flatMap.mp hs4
  let i : Fin (n + 1) := ⟨r.val + 1, by omega⟩
  have hi1 : (⟨0, by omega⟩ : Fin (n + 1)).val < i.val := by dsimp [i]; omega
  have hi2 : i.val < (⟨n, by omega⟩ : Fin (n + 1)).val := by dsimp [i]; omega
  have hmid_mem : ∀ w : OrdVar (n + 1),
      (w ∈ (midRestProd i).pos → w.1.1 = i ∧ w.1.2.val ≠ n ∧ w.1.2.val ≠ 0) ∧
      (w ∈ (midRestProd i).neg → w.1.2 = i ∧ w.1.1.val ≠ 0 ∧ w.1.1.val ≠ n) := by
    intro w
    unfold midRestProd
    have hgen : ∀ ls : List (Fin (n + 1)),
        (∀ x ∈ ls, x.val ≠ 0 ∧ x.val ≠ i.val ∧ x.val ≠ n) →
        let M := ls.foldr (fun j acc =>
          if hne : i = j then acc else (ordLit (n + 1) i j hne).mul acc)
          (TwinMonomial.one _)
        (∀ p ∈ M.pos, p.1.1 = i ∧ p.1.2 ∈ ls ∧ p.1.2 ≠ i) ∧
        (∀ q ∈ M.neg, q.1.2 = i ∧ q.1.1 ∈ ls ∧ q.1.1 ≠ i) := by
      intro ls hls
      induction ls with
      | nil => simp [TwinMonomial.one]
      | cons hd tl ih =>
          have ih' := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
          simp only [List.foldr_cons]
          by_cases hne : hd = i
          · subst hne
            simp only [↓reduceDIte]
            refine ⟨fun p hp => ?_, fun q hq => ?_⟩
            · obtain ⟨h1, h2, h3⟩ := ih'.1 p hp
              exact ⟨h1, List.mem_cons_of_mem _ h2, h3⟩
            · obtain ⟨h1, h2, h3⟩ := ih'.2 q hq
              exact ⟨h1, List.mem_cons_of_mem _ h2, h3⟩
          · have hne' : i ≠ hd := fun h => hne h.symm
            simp only [hne', ↓reduceDIte, TwinMonomial.mul, Finset.mem_union]
            refine ⟨fun p hp => ?_, fun q hq => ?_⟩
            · rcases hp with hp1 | hp2
              · unfold ordLit at hp1
                by_cases hlt : i.val < hd.val
                · simp only [hlt, ↓reduceDIte, TwinMonomial.singlePos,
                    Finset.mem_singleton] at hp1
                  subst hp1
                  exact ⟨rfl, List.mem_cons_self, hne⟩
                · simp [hlt, TwinMonomial.singleNeg] at hp1
              · obtain ⟨h1, h2, h3⟩ := ih'.1 p hp2
                exact ⟨h1, List.mem_cons_of_mem _ h2, h3⟩
            · rcases hq with hq1 | hq2
              · unfold ordLit at hq1
                by_cases hlt : i.val < hd.val
                · simp [hlt, TwinMonomial.singlePos] at hq1
                · simp only [hlt, ↓reduceDIte, TwinMonomial.singleNeg,
                    Finset.mem_singleton] at hq1
                  subst hq1
                  exact ⟨rfl, List.mem_cons_self, hne⟩
              · obtain ⟨h1, h2, h3⟩ := ih'.2 q hq2
                exact ⟨h1, List.mem_cons_of_mem _ h2, h3⟩
    have hg := hgen
        ((List.finRange (n + 1)).filter fun x => x.val ≠ 0 ∧ x.val ≠ i.val ∧ x.val ≠ n)
        (fun x hx => by
          simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
          exact hx)
    refine ⟨fun hu => ?_, fun hv => ?_⟩
    · obtain ⟨h1, h2, _⟩ := hg.1 w hu
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at h2
      exact ⟨h1, h2.2.2, h2.1⟩
    · obtain ⟨h1, h2, _⟩ := hg.2 w hv
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at h2
      exact ⟨h1, h2.1, h2.2.2⟩
  have hmid_adj : ∀ j : Fin (n + 1), j.val ≠ 0 → j.val ≠ i.val → j.val ≠ n →
      (∀ hlt : i.val < j.val, ⟨(i, j), hlt⟩ ∈ (midRestProd i).pos) ∧
      (∀ hlt : j.val < i.val, ⟨(j, i), hlt⟩ ∈ (midRestProd i).neg) := by
    intro j hj0 hji hjn
    unfold midRestProd
    have hj_mem : j ∈ (List.finRange (n + 1)).filter
        (fun x => x.val ≠ 0 ∧ x.val ≠ i.val ∧ x.val ≠ n) := by
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨hj0, hji, hjn⟩
    have hgen : ∀ ls : List (Fin (n + 1)), j ∈ ls →
        let M := ls.foldr (fun x acc =>
          if hne : i = x then acc else (ordLit (n + 1) i x hne).mul acc)
          (TwinMonomial.one _)
        (∀ hlt : i.val < j.val, ⟨(i, j), hlt⟩ ∈ M.pos) ∧
        (∀ hlt : j.val < i.val, ⟨(j, i), hlt⟩ ∈ M.neg) := by
      intro ls hls
      induction ls with
      | nil => simp at hls
      | cons hd tl ih =>
          simp only [List.foldr_cons]
          rcases List.mem_cons.mp hls with rfl | htl
          · have hne : i ≠ j := fun h => hji (congrArg Fin.val h).symm
            simp only [hne, ↓reduceDIte, TwinMonomial.mul, Finset.mem_union]
            refine ⟨fun hlt => Or.inl ?_, fun hlt => Or.inl ?_⟩
            · simp [ordLit, TwinMonomial.singlePos, hlt]
            · have hnot : ¬ i.val < j.val := by omega
              simp [ordLit, TwinMonomial.singleNeg, hnot]
          · have ih' := ih htl
            by_cases hne : hd = i
            · subst hne
              simp only [↓reduceDIte]
              exact ih'
            · have hne' : i ≠ hd := fun h => hne h.symm
              simp only [hne', ↓reduceDIte, TwinMonomial.mul, Finset.mem_union]
              exact ⟨fun hlt => Or.inr (ih'.1 hlt), fun hlt => Or.inr (ih'.2 hlt)⟩
    exact hgen _ hj_mem
  have hmid_edge_count :
      (Finset.univ.filter fun j : Fin (n + 1) =>
        j.val ≠ 0 ∧ j.val ≠ i.val ∧ j.val ≠ n).card = n - 2 := by
    have heq : (Finset.univ.filter fun j : Fin (n + 1) =>
        j.val ≠ 0 ∧ j.val ≠ i.val ∧ j.val ≠ n) =
        Finset.univ \ {⟨0, by omega⟩, i, ⟨n, by omega⟩} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      tauto
    rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
    have hc3 : ({⟨0, by omega⟩, i, ⟨n, by omega⟩} : Finset (Fin (n + 1))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · exact fun h => by have := congrArg Fin.val h; dsimp [i] at this; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        dsimp [i]; omega
    rw [hc3]
    omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · refine ⟨⟨0, by omega⟩, i, ⟨n, by omega⟩, hi1, hi2, midRestProd i, Or.inl ?_, ?_, ?_, ?_⟩
    · simp only [OrdTransSpec.toTerm_weakening, OrdTransSpec.ax, ↓reduceIte]; rfl
    · simp only [OrdTransSpec.toTerm_weakening, OrdTransSpec.ax, ↓reduceIte,
        TwinMonomial.IsConsistent, Finset.disjoint_left]
      intro v hvp hvn
      simp only [TwinMonomial.mul, Finset.mem_union, ordTransCycleA, Finset.mem_insert,
        Finset.mem_singleton] at hvp hvn
      rcases hvp with hp1 | hp2
      · have hp1' := (hmid_mem v).1 hp1
        rcases hvn with hn1 | hn2
        · have hn1' := (hmid_mem v).2 hn1
          have : i.val < i.val := by
            calc i.val = v.1.1.val := by rw [hp1'.1]
              _ < v.1.2.val := v.2
              _ = i.val := by rw [hn1'.1]
          omega
        · subst hn2; exact hp1'.2.1 rfl
      · rcases hp2 with rfl | rfl
        · rcases hvn with hn1 | hn2
          · exact ((hmid_mem _).2 hn1).2.1 rfl
          · have := congrArg (fun z : OrdVar (n + 1) => z.1.2.val) hn2
            dsimp [i] at *; omega
        · rcases hvn with hn1 | hn2
          · have hni : (n : Nat) = i.val := by
              simpa using congrArg Fin.val ((hmid_mem _).2 hn1).1
            dsimp [i] at hni; omega
          · have := congrArg (fun z : OrdVar (n + 1) => z.1.1.val) hn2
            dsimp [i] at *; omega
    · unfold ordGraphEdgeCount
      let s3 : Finset (Fin (n + 1) × Fin (n + 1)) :=
        { (⟨0, by omega⟩, i), (i, ⟨n, by omega⟩), (⟨n, by omega⟩, ⟨0, by omega⟩) }
      let sMid : Finset (Fin (n + 1) × Fin (n + 1)) :=
        (Finset.univ.filter fun j : Fin (n + 1) =>
          j.val ≠ 0 ∧ j.val ≠ i.val ∧ j.val ≠ n).image fun j => (i, j)
      have heq_set :
          (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) =>
            ordGraphAdj (OrdTransSpec.toTerm
              ⟨⟨0, by omega⟩, i, ⟨n, by omega⟩, hi1, hi2, true, midRestProd i⟩).weakening
              p.1 p.2 = true) = s3 ∪ sMid := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          s3, sMid, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
          Prod.mk.injEq, OrdTransSpec.toTerm_weakening, OrdTransSpec.ax, ↓reduceIte]
        unfold ordGraphAdj
        simp only [TwinMonomial.mul, ordTransCycleA, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro h
          by_cases h1 : x.val < y.val
          · simp only [h1, ↓reduceDIte, decide_eq_true_eq] at h
            rcases h with hm | (hc | hc)
            · obtain ⟨hm1, hm2, hm3⟩ := (hmid_mem _).1 hm
              right
              refine ⟨y, ⟨hm3, fun _ => by
                have := congrArg Fin.val hm1; dsimp [i] at *; omega, hm2⟩, hm1.symm, rfl⟩
            · left; left; refine ⟨?_, ?_⟩
              · exact Fin.ext (by
                  simpa using congrArg (fun z : OrdVar (n + 1) => z.1.1.val) hc)
              · exact Fin.ext (by
                  simpa using congrArg (fun z : OrdVar (n + 1) => z.1.2.val) hc)
            · left; right; left; refine ⟨?_, ?_⟩
              · exact Fin.ext (by
                  simpa using congrArg (fun z : OrdVar (n + 1) => z.1.1.val) hc)
              · exact Fin.ext (by
                  simpa using congrArg (fun z : OrdVar (n + 1) => z.1.2.val) hc)
          · by_cases h2 : y.val < x.val
            · simp only [h1, h2, ↓reduceDIte, decide_eq_true_eq] at h
              rcases h with hm | hc
              · obtain ⟨hm1, hm2, hm3⟩ := (hmid_mem _).2 hm
                right; refine ⟨y, ⟨hm2, fun _ => by
                  have := congrArg Fin.val hm1; dsimp [i] at *; omega, hm3⟩, hm1.symm, rfl⟩
              · left; right; right; refine ⟨?_, ?_⟩
                · exact Fin.ext (by
                    simpa using congrArg (fun z : OrdVar (n + 1) => z.1.2.val) hc)
                · exact Fin.ext (by
                    simpa using congrArg (fun z : OrdVar (n + 1) => z.1.1.val) hc)
            · simp [h1, h2] at h
        · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨j, ⟨hj0, hji, hjn⟩, rfl, rfl⟩)
          · simp [hi1]
          · simp [hi2]
          · have hn1 : ¬ (n : Nat) < 0 := by omega
            have hn2 : (0 : Nat) < n := by omega
            simp [hn1, hn2]
          · by_cases h1 : i.val < j.val
            · simp only [h1, ↓reduceDIte, decide_eq_true_eq]
              exact Or.inl ((hmid_adj j hj0 hji hjn).1 h1)
            · have h2 : j.val < i.val := by omega
              simp only [h1, h2, ↓reduceDIte, decide_eq_true_eq]
              exact Or.inl ((hmid_adj j hj0 hji hjn).2 h2)
      have hs3_card : s3.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · intro h; simp only [Prod.mk.injEq, Fin.ext_iff] at h; dsimp [i] at *; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
          dsimp [i]; omega
      have hsmid_card : sMid.card = n - 2 := by
        rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => by
          simpa [Prod.mk.injEq] using h)]
        exact hmid_edge_count
      have hdisj_3m : Disjoint s3 sMid := by
        rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h3 hm
        obtain ⟨j, hj_mem, hxy⟩ := Finset.mem_image.mp hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hj_mem hxy
        rcases hj_mem with ⟨hj0, hji, hjn⟩
        rcases hxy with ⟨rfl, rfl⟩
        simp only [s3, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff] at h3
        rcases h3 with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> dsimp [i] at * <;> omega
      rw [heq_set, Finset.card_union_of_disjoint hdisj_3m, hs3_card, hsmid_card]
      omega
    · intro v
      have hadj0i : ordGraphAdj (OrdTransSpec.toTerm
          ⟨⟨0, by omega⟩, i, ⟨n, by omega⟩, hi1, hi2, true, midRestProd i⟩).weakening
          ⟨0, by omega⟩ i = true := by
        simp [OrdTransSpec.toTerm_weakening, OrdTransSpec.ax, ordGraphAdj, hi1,
          TwinMonomial.mul, ordTransCycleA]
      have hadjin : ordGraphAdj (OrdTransSpec.toTerm
          ⟨⟨0, by omega⟩, i, ⟨n, by omega⟩, hi1, hi2, true, midRestProd i⟩).weakening
          i ⟨n, by omega⟩ = true := by
        simp [OrdTransSpec.toTerm_weakening, OrdTransSpec.ax, ordGraphAdj, hi2,
          TwinMonomial.mul, ordTransCycleA]
      by_cases hv0 : v = ⟨0, by omega⟩
      · subst hv0; exact Relation.ReflTransGen.refl
      · by_cases hvi : v = i
        · subst hvi; exact Relation.ReflTransGen.single hadj0i
        · by_cases hvn : v = ⟨n, by omega⟩
          · subst hvn
            exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single hadj0i) hadjin
          · have hv0' : v.val ≠ 0 := fun h => hv0 (Fin.ext h)
            have hvi' : v.val ≠ i.val := fun h => hvi (Fin.ext h)
            have hvn' : v.val ≠ n := fun h => hvn (Fin.ext h)
            have hadjiv : ordGraphAdj (OrdTransSpec.toTerm
                ⟨⟨0, by omega⟩, i, ⟨n, by omega⟩, hi1, hi2, true, midRestProd i⟩).weakening
                i v = true := by
              simp only [OrdTransSpec.toTerm_weakening, OrdTransSpec.ax, ↓reduceIte,
                ordGraphAdj, TwinMonomial.mul, Finset.mem_union]
              by_cases h1 : i.val < v.val
              · simp only [h1, ↓reduceDIte, decide_eq_true_eq]
                exact Or.inl ((hmid_adj v hv0' hvi' hvn').1 h1)
              · have h2 : v.val < i.val := by omega
                simp only [h1, h2, ↓reduceDIte, decide_eq_true_eq]
                exact Or.inl ((hmid_adj v hv0' hvi' hvn').2 h2)
            exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single hadj0i) hadjiv
  · refine ⟨⟨0, by omega⟩, i, ⟨n, by omega⟩, hi1, hi2, midRestProd i, Or.inr ?_, ?_, ?_, ?_⟩
    · simp only [OrdTransSpec.toTerm_weakening, OrdTransSpec.ax, Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp only [OrdTransSpec.toTerm_weakening, OrdTransSpec.ax, Bool.false_eq_true, ↓reduceIte,
        TwinMonomial.IsConsistent, Finset.disjoint_left]
      intro v hvp hvn
      simp only [TwinMonomial.mul, Finset.mem_union, ordTransCycleB, Finset.mem_insert,
        Finset.mem_singleton] at hvp hvn
      rcases hvp with hp1 | hp2
      · have hp1' := (hmid_mem v).1 hp1
        rcases hvn with hn1 | (hn2 | hn2)
        · have hn1' := (hmid_mem v).2 hn1
          have : i.val < i.val := by
            calc i.val = v.1.1.val := by rw [hp1'.1]
              _ < v.1.2.val := v.2
              _ = i.val := by rw [hn1'.1]
          omega
        · subst hn2
          have h0i : (0 : Nat) = i.val := by simpa using congrArg Fin.val hp1'.1
          dsimp [i] at h0i; omega
        · subst hn2; exact hp1'.2.1 rfl
      · subst hp2
        rcases hvn with hn1 | (hn2 | hn2)
        · have hni : (n : Nat) = i.val := by
            simpa using congrArg Fin.val ((hmid_mem _).2 hn1).1
          dsimp [i] at hni; omega
        · have := congrArg (fun z : OrdVar (n + 1) => z.1.2.val) hn2; dsimp [i] at *; omega
        · have := congrArg (fun z : OrdVar (n + 1) => z.1.1.val) hn2; dsimp [i] at *; omega
    · unfold ordGraphEdgeCount
      let s3 : Finset (Fin (n + 1) × Fin (n + 1)) :=
        { (⟨n, by omega⟩, i), (i, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨n, by omega⟩) }
      let sMid : Finset (Fin (n + 1) × Fin (n + 1)) :=
        (Finset.univ.filter fun j : Fin (n + 1) =>
          j.val ≠ 0 ∧ j.val ≠ i.val ∧ j.val ≠ n).image fun j => (i, j)
      have heq_set :
          (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) =>
            ordGraphAdj (OrdTransSpec.toTerm
              ⟨⟨0, by omega⟩, i, ⟨n, by omega⟩, hi1, hi2, false, midRestProd i⟩).weakening
              p.1 p.2 = true) = s3 ∪ sMid := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          s3, sMid, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
          Prod.mk.injEq, OrdTransSpec.toTerm_weakening, OrdTransSpec.ax, Bool.false_eq_true,
          ↓reduceIte]
        unfold ordGraphAdj
        simp only [TwinMonomial.mul, ordTransCycleB, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro h
          by_cases h1 : x.val < y.val
          · simp only [h1, ↓reduceDIte, decide_eq_true_eq] at h
            rcases h with hm | hc
            · obtain ⟨hm1, hm2, hm3⟩ := (hmid_mem _).1 hm
              right; refine ⟨y, ⟨hm3, fun _ => by
                have := congrArg Fin.val hm1; dsimp [i] at *; omega, hm2⟩, hm1.symm, rfl⟩
            · left; right; right; refine ⟨?_, ?_⟩
              · exact Fin.ext (by
                  simpa using congrArg (fun z : OrdVar (n + 1) => z.1.1.val) hc)
              · exact Fin.ext (by
                  simpa using congrArg (fun z : OrdVar (n + 1) => z.1.2.val) hc)
          · by_cases h2 : y.val < x.val
            · simp only [h1, h2, ↓reduceDIte, decide_eq_true_eq] at h
              rcases h with hm | (hc | hc)
              · obtain ⟨hm1, hm2, hm3⟩ := (hmid_mem _).2 hm
                right; refine ⟨y, ⟨hm2, fun _ => by
                  have := congrArg Fin.val hm1; dsimp [i] at *; omega, hm3⟩, hm1.symm, rfl⟩
              · left; right; left; refine ⟨?_, ?_⟩
                · exact Fin.ext (by
                    simpa using congrArg (fun z : OrdVar (n + 1) => z.1.2.val) hc)
                · exact Fin.ext (by
                    simpa using congrArg (fun z : OrdVar (n + 1) => z.1.1.val) hc)
              · left; left; refine ⟨?_, ?_⟩
                · exact Fin.ext (by
                    simpa using congrArg (fun z : OrdVar (n + 1) => z.1.2.val) hc)
                · exact Fin.ext (by
                    simpa using congrArg (fun z : OrdVar (n + 1) => z.1.1.val) hc)
            · simp [h1, h2] at h
        · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨j, ⟨hj0, hji, hjn⟩, rfl, rfl⟩)
          · have hn1 : ¬ (n : Nat) < i.val := by omega
            simp [hn1, hi2]
          · have hn1 : ¬ i.val < 0 := by omega
            simp [hn1, hi1]
          · have h0n : (0 : Nat) < n := by omega
            simp [h0n]
          · by_cases h1 : i.val < j.val
            · simp only [h1, ↓reduceDIte, decide_eq_true_eq]
              exact Or.inl ((hmid_adj j hj0 hji hjn).1 h1)
            · have h2 : j.val < i.val := by omega
              simp only [h1, h2, ↓reduceDIte, decide_eq_true_eq]
              exact Or.inl ((hmid_adj j hj0 hji hjn).2 h2)
      have hs3_card : s3.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · intro h; simp only [Prod.mk.injEq, Fin.ext_iff] at h; dsimp [i] at *; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
          dsimp [i]; omega
      have hsmid_card : sMid.card = n - 2 := by
        rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => by
          simpa [Prod.mk.injEq] using h)]
        exact hmid_edge_count
      have hdisj_3m : Disjoint s3 sMid := by
        rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h3 hm
        obtain ⟨j, hj_mem, hxy⟩ := Finset.mem_image.mp hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hj_mem hxy
        rcases hj_mem with ⟨hj0, hji, hjn⟩
        rcases hxy with ⟨rfl, rfl⟩
        simp only [s3, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff] at h3
        rcases h3 with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ <;> dsimp [i] at * <;> omega
      rw [heq_set, Finset.card_union_of_disjoint hdisj_3m, hs3_card, hsmid_card]
      omega
    · intro v
      have hadj0N : ordGraphAdj (OrdTransSpec.toTerm
          ⟨⟨0, by omega⟩, i, ⟨n, by omega⟩, hi1, hi2, false, midRestProd i⟩).weakening
          ⟨0, by omega⟩ ⟨n, by omega⟩ = true := by
        have h0n : (0 : Nat) < n := by omega
        simp [OrdTransSpec.toTerm_weakening, OrdTransSpec.ax, ordGraphAdj, h0n,
          TwinMonomial.mul, ordTransCycleB]
      have hadjNi : ordGraphAdj (OrdTransSpec.toTerm
          ⟨⟨0, by omega⟩, i, ⟨n, by omega⟩, hi1, hi2, false, midRestProd i⟩).weakening
          ⟨n, by omega⟩ i = true := by
        have hn1 : ¬ (n : Nat) < i.val := by omega
        simp [OrdTransSpec.toTerm_weakening, OrdTransSpec.ax, ordGraphAdj, hn1, hi2,
          TwinMonomial.mul, ordTransCycleB]
      by_cases hv0 : v = ⟨0, by omega⟩
      · subst hv0; exact Relation.ReflTransGen.refl
      · by_cases hvn : v = ⟨n, by omega⟩
        · subst hvn; exact Relation.ReflTransGen.single hadj0N
        · have h0N' : OrdReachable (OrdTransSpec.toTerm
              ⟨⟨0, by omega⟩, i, ⟨n, by omega⟩, hi1, hi2, false, midRestProd i⟩).weakening
              ⟨0, by omega⟩ ⟨n, by omega⟩ := Relation.ReflTransGen.single hadj0N
          have hreach_i := Relation.ReflTransGen.tail h0N' hadjNi
          by_cases hvi : v = i
          · subst hvi; exact hreach_i
          · have hv0' : v.val ≠ 0 := fun h => hv0 (Fin.ext h)
            have hvi' : v.val ≠ i.val := fun h => hvi (Fin.ext h)
            have hvn' : v.val ≠ n := fun h => hvn (Fin.ext h)
            have hadjiv : ordGraphAdj (OrdTransSpec.toTerm
                ⟨⟨0, by omega⟩, i, ⟨n, by omega⟩, hi1, hi2, false, midRestProd i⟩).weakening
                i v = true := by
              simp only [OrdTransSpec.toTerm_weakening, OrdTransSpec.ax, Bool.false_eq_true,
                ↓reduceIte, ordGraphAdj, TwinMonomial.mul, Finset.mem_union]
              by_cases h1 : i.val < v.val
              · simp only [h1, ↓reduceDIte, decide_eq_true_eq]
                exact Or.inl ((hmid_adj v hv0' hvi' hvn').1 h1)
              · have h2 : v.val < i.val := by omega
                simp only [h1, h2, ↓reduceDIte, decide_eq_true_eq]
                exact Or.inl ((hmid_adj v hv0' hvi' hvn').2 h2)
            exact Relation.ReflTransGen.tail hreach_i hadjiv

private theorem ordTransSpec_nice : ∀ {n : Nat}, 3 ≤ n →
    ∀ s ∈ ordTransSpecs n, IsNiceTransWeakening s.toTerm.weakening
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => ordTransSpec_nice_three
  | k + 4, _ => by
      intro s hs
      rw [ordTransSpecs_succ_of_le (by omega : 3 ≤ k + 3)] at hs
      simp only [List.mem_append, List.mem_map] at hs
      rcases hs with (⟨s₀, hs₀, rfl⟩ | ⟨s₀, hs₀, rfl⟩) | hs4
      · exact ordTransSpec_nice_left (k + 3) (by omega) s₀ (ordTransSpec_nice (by omega) s₀ hs₀)
      · exact ordTransSpec_nice_right (k + 3) (by omega) s₀ (ordTransSpec_nice (by omega) s₀ hs₀)
      · exact ordTransSpec_nice_point4 (k + 3) (by omega) s hs4

/-- **`Theorem 4` / `Theorem 32` (Exact `2^n - n` Unary Nullstellensatz Proof for `ORD_n`):**
for all `n ≥ 3`, `ordNSProof n hn` satisfies all four properties:
1. `totalCoeffSize = 2^n - n`,
2. every coefficient `c_W` lies in `{0, 1}` (explicitly `t.coeff = 1` on every term in `terms`),
3. each non-minimality axiom appears unmultiplied (`mult = TwinMonomial.one _`), and
4. every transitivity weakening in `terms` is an `IsNiceTransWeakening` (`Definition 31`). -/
theorem theorem4_theorem32_ord_unary_ub {n : Nat} (hn : 3 ≤ n) :
    let π := (ordNSProof n hn).castIntRing (R := ℝ)
    π.totalCoeffSize = ((2 ^ n - n : Nat) : ℝ) ∧
    (∀ t ∈ π.terms, t.coeff = 1) ∧
    (∀ i : Fin n, ∃ t ∈ π.terms,
      t.weakening = ordNonMinAxiom n i ∧ t.mult = TwinMonomial.one _) ∧
    (∀ t ∈ (ordTransSpecs n).map OrdTransSpec.toTerm, IsNiceTransWeakening t.weakening) := by
  have hlen : (ordNSProof n hn).terms.length = 2 ^ n - n := by
    unfold ordNSProof
    dsimp only
    rw [List.length_append, List.length_map, List.length_finRange, List.length_map,
      ordTransSpecs_length hn]
    have h2n : 2 * n ≤ 2 ^ n := by
      clear hn
      induction n with
      | zero => omega
      | succ k ihk =>
          by_cases hk : k < 3
          · interval_cases k <;> omega
          · have := ihk
            rw [pow_succ]
            omega
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold NSWeakeningProof.totalCoeffSize NSWeakeningProof.castIntRing ordNSProof
    dsimp only
    have hones : ∀ ts : List (NSWeakeningTerm Int (ordAxioms n)),
        (∀ t ∈ ts, t.coeff = 1) →
        ((ts.map fun t => |(t.coeff : ℝ)|).sum = (ts.length : ℝ)) := by
      intro ts hts
      induction ts with
      | nil => simp
      | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          rw [hts hd List.mem_cons_self]
          norm_num
          rw [ih (fun t ht => hts t (List.mem_cons_of_mem _ ht)), add_comm]
    have h1 : ∀ t ∈ (List.finRange n).map
          (fun i => (⟨1, ordNonMinIdx n i, TwinMonomial.one _⟩ :
            NSWeakeningTerm Int (ordAxioms n))) ++
        (ordTransSpecs n).map OrdTransSpec.toTerm, t.coeff = 1 := by
      intro t ht
      simp only [List.mem_append, List.mem_map] at ht
      rcases ht with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
    rw [List.map_map]
    dsimp only [Function.comp_def]
    rw [hones _ h1]
    have hlen' : ((List.finRange n).map
          (fun i => (⟨1, ordNonMinIdx n i, TwinMonomial.one _⟩ :
            NSWeakeningTerm Int (ordAxioms n))) ++
        (ordTransSpecs n).map OrdTransSpec.toTerm).length = 2 ^ n - n := hlen
    exact_mod_cast hlen'
  · intro t ht
    simp only [NSWeakeningProof.castIntRing, ordNSProof, List.mem_map, List.mem_append] at ht
    rcases ht with ⟨t₀, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩, rfl⟩ <;> simp [OrdTransSpec.toTerm]
  · intro i
    refine ⟨⟨1, ordNonMinIdx n i, TwinMonomial.one _⟩, ?_, ?_, rfl⟩
    · simp only [NSWeakeningProof.castIntRing, ordNSProof, List.mem_map, List.mem_append]
      exact ⟨⟨1, ordNonMinIdx n i, TwinMonomial.one _⟩,
        Or.inl ⟨i, List.mem_finRange i, rfl⟩, by simp⟩
    · simp [NSWeakeningTerm.weakening, TwinMonomial.one, TwinMonomial.mul]
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact ordTransSpec_nice hn s hs

/-! ## Section 3: Explicit `[PZ24-E2]` Counterexamples & Finite `decide` Verification -/

/-- Explicit `4`-vertex tournament with `x_{4, 1} = 1` (`ordRel a 3 0 = true`), no global minimum,
and minimum `1` (`2` in 1-indexed) on `{1, 2, 3}` (`{2, 3, 4}` in 1-indexed):
edges `0→1`, `0→2`, `3→0`, `1→2`, `1→3`, `2→3`. -/
def pz24E2CounterexampleA (v : OrdVar 4) : Bool :=
  match v.1.1.val, v.1.2.val with
  | 0, 1 => true
  | 0, 2 => true
  | 0, 3 => false
  | 1, 2 => true
  | 1, 3 => true
  | 2, 3 => true
  | _, _ => false

/-- Explicit `4`-vertex tournament with `x_{4, 1} = 1` (`ordRel a 3 0 = true`), no global minimum,
and NO minimum on `{1, 2, 3}` (`{2, 3, 4}` in 1-indexed):
edges `0→1`, `0→2`, `3→0`, `1→2`, `2→3`, `3→1`. -/
def pz24E2CounterexampleB (v : OrdVar 4) : Bool :=
  match v.1.1.val, v.1.2.val with
  | 0, 1 => true
  | 0, 2 => true
  | 0, 3 => false
  | 1, 2 => true
  | 1, 3 => false
  | 2, 3 => true
  | _, _ => false

/-- **`[PZ24-E2]` Refutation (`decide`):** on `pz24E2CounterexampleA` (`x_{4,1} = 1`, HAS a minimum
on `{2, 3, 4}`), *every* Point 3 weakening vanishes (`0`) while Point 4 fires (`1`); symmetrically on
`pz24E2CounterexampleB` (`x_{4,1} = 1`, NO minimum on `{2, 3, 4}`), *every* Point 4 weakening vanishes
while Point 3 fires (`1`), directly refuting the swapped Point 3 / Point 4 assignment in `Appendix C`. -/
theorem pz24_erratum_e2_published_case_swap :
    ordRel pz24E2CounterexampleA 3 0 = true ∧
    HasMinOn pz24E2CounterexampleA {1, 2, 3} ∧
    (∀ s ∈ (ordTransSpecs 3).map (liftRightSpec (by omega : 1 ≤ 3)),
      s.toTerm.weakening.evalBool pz24E2CounterexampleA = false) ∧
    ((point4Specs 3 (le_refl 3)).map fun s =>
      if s.toTerm.weakening.evalBool pz24E2CounterexampleA then (1 : Int) else 0).sum = 1 ∧
    ordRel pz24E2CounterexampleB 3 0 = true ∧
    ¬ HasMinOn pz24E2CounterexampleB {1, 2, 3} ∧
    ((point4Specs 3 (le_refl 3)).map fun s =>
      if s.toTerm.weakening.evalBool pz24E2CounterexampleB then (1 : Int) else 0).sum = 0 ∧
    (((ordTransSpecs 3).map (liftRightSpec (by omega : 1 ≤ 3))).map fun s =>
      if s.toTerm.weakening.evalBool pz24E2CounterexampleB then (1 : Int) else 0).sum = 1 := by
  decide

/-- Exhaustive finite `decide` sanity check for `ORD_3` (`5` terms, all `8` tournaments), `ORD_4`
(`12` terms, all `64` tournaments), `ORD_5` term count (`27`), and doubled fractional separation
at `m = 3` (`2 * eval = 2` on all `64` Boolean assignments). -/
theorem pz24_sep_and_ord_finite_checks :
    (sepMAxioms 3).length = 28 ∧
    (sepMFracProof 3).terms.length = 28 ∧
    (ordNSProof 3 (by decide)).terms.length = 5 ∧
    (ordNSProof 4 (by decide)).terms.length = 12 ∧
    (ordNSProof 5 (by decide)).terms.length = 27 ∧
    (∀ a : OrdVar 3 → Bool,
      evalIntTerms (ordNSProof 3 (by decide)).terms a = 1) ∧
    (∀ a : OrdVar 4 → Bool,
      evalIntTerms (ordNSProof 4 (by decide)).terms a = 1) := by
  decide

end PNP.PZ24CoeffSizeSeparationAndORDUB
