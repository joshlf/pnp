/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebraicProofCore
import PNP.AlgebraicProofSimulations

/-!
# Buss–Pitassi (1998): `PC` vs. Static `NS` Bounds on Chain Induction (`chainInd`)

This module formalizes the `n`-step chain induction contradiction `chainIndCNF n` over `n + 1`
Boolean variables `x_0, …, x_n` and proves both algebraic upper bounds of Buss and Pitassi (*On
Resolution Proofs of Traces of Bounded Arithmetic*, JCSS 1998):

1. **Dynamic Polynomial Calculus (`PC_F` and `PCR_F`):** Sequential forward propagation refutes
   `chainIndCNF n` in degree `≤ 2` and linear monomial size `≤ 10 * n + 5` (in `PC_F`) and
   `≤ 21 * n + 10` (in `PCR_F`) over every commutative ring `R` (hence every field `F`).
2. **Static Nullstellensatz (`AlgNS_F`):** Recursive midpoint bisection constructs explicit
   Nullstellensatz cofactors certifying `1 ∈ ideal` in total degree `≤ Nat.clog 2 n + 2` (and
   explicit quadratic monomial size `≤ 4 * n ^ 2 + 7`, in fact polynomial in `n`) over every
   commutative ring `R`.

Combined with the matching `Ω(log n)` Nullstellensatz degree lower bound proved in
`PNP.NullstellensatzInductionDegreeLB`, this yields a tight `Θ(log n)` vs. `O(1)` (`≤ 2`)
static-vs-dynamic degree separation on `chainIndCNF`.
-/

namespace PNP.NullstellensatzInductionBoundsCore

open PNP.PigeonholeTreeResolution
open PNP.FiniteSearch
open PNP.BussFregePHP
open PNP.DAGResolutionWidthSize
open PNP.AlgebraicProofCore

/-! ## Section 1: Chain Induction Contradiction (`chainIndCNF`) and Polynomial Axioms -/

/-- Source unit clause asserting `x_0 = true` (`1 - X 0 = 0`). -/
def chainIndSourceClause (n : Nat) : Clause (n + 1) :=
  [⟨⟨0, Nat.zero_lt_succ n⟩, true⟩]

/-- Induction step clause asserting `x_i → x_{i + 1}`, i.e. `¬x_i ∨ x_{i + 1}`
(`X i * (1 - X (i + 1)) = 0`). -/
def chainIndStepClause (n i : Nat) (hi : i < n) : Clause (n + 1) :=
  [⟨⟨i, Nat.lt_trans hi (Nat.lt_succ_self n)⟩, false⟩, ⟨⟨i + 1, Nat.succ_lt_succ hi⟩, true⟩]

/-- Sink unit clause asserting `¬x_n` (`X n = 0`). -/
def chainIndSinkClause (n : Nat) : Clause (n + 1) :=
  [⟨⟨n, Nat.lt_succ_self n⟩, false⟩]

/-- The `n`-step chain induction CNF contradiction over `n + 1` variables:
`[x_0, ¬x_0 ∨ x_1, …, ¬x_{n-1} ∨ x_n, ¬x_n]`. -/
def chainIndCNF (n : Nat) : CNF (n + 1) :=
  chainIndSourceClause n ::
    ((List.finRange n).map (fun i => chainIndStepClause n i.val i.isLt) ++ [chainIndSinkClause n])

/-- Exact clause count `(chainIndCNF n).length = n + 2`. -/
theorem chainIndCNF_length (n : Nat) : (chainIndCNF n).length = n + 2 := by
  simp [chainIndCNF]

/-- Every clause of `chainIndCNF n` has width at most `2`. -/
theorem chainIndCNF_width_le_2 (n : Nat) : cnfWidth (chainIndCNF n) ≤ 2 := by
  refine cnfWidth_le_of_all (w := 2) fun c hc => ?_
  dsimp only [chainIndCNF] at hc
  rcases List.mem_cons.mp hc with rfl | htail
  · simp [clauseWidth, dedupLits, memBool, chainIndSourceClause]
  · rcases List.mem_append.mp htail with hmid | hsink
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmid
      simp [clauseWidth, dedupLits, memBool, chainIndStepClause]
    · obtain rfl := List.mem_singleton.mp hsink
      simp [clauseWidth, dedupLits, memBool, chainIndSinkClause]

/-- Explicit linear bound `cnfSize (chainIndCNF n) = 3 * n + 4`. -/
theorem cnfSize_chainIndCNF_eq (n : Nat) : cnfSize (chainIndCNF n) = 3 * n + 4 := by
  have hmid :
      cnfSize ((List.finRange n).map (fun i => chainIndStepClause n i.val i.isLt)) = 3 * n := by
    suffices h : ∀ (l : List (Fin n)),
        cnfSize (l.map (fun i => chainIndStepClause n i.val i.isLt)) = 3 * l.length by
      simpa [List.length_finRange] using h (List.finRange n)
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.map_cons, cnfSize, List.length_cons]
        rw [ih]
        dsimp only [chainIndStepClause]
        simp [List.length_cons, List.length_nil]
        omega
  have hApp : ∀ {m : Nat} (A B : CNF m), cnfSize (A ++ B) = cnfSize A + cnfSize B := by
    intro m A B
    induction A with
    | nil => simp [cnfSize]
    | cons a as ih => simp [cnfSize, ih, Nat.add_assoc]
  have hsrc : (chainIndSourceClause n).length + 1 = 2 := by
    simp [chainIndSourceClause]
  have hsink : cnfSize [chainIndSinkClause n] = 2 := by
    simp [cnfSize, chainIndSinkClause]
  rw [chainIndCNF, cnfSize, hApp, hmid, hsrc, hsink]
  omega

/-- Soundness/unsatisfiability: `chainIndCNF n` is unsatisfiable for every `n`. -/
theorem chainIndCNF_unsat (n : Nat) : CNF.Unsatisfiable (chainIndCNF n) := by
  intro a
  cases hev : (chainIndCNF n).eval a with
  | false => rfl
  | true =>
      exfalso
      have hClause : ∀ c ∈ chainIndCNF n, c.eval a = true := by
        intro c hc
        exact (CNF.eval_eq_true_iff _ _).mp hev c hc
      have hsrc : a ⟨0, Nat.zero_lt_succ n⟩ = true := by
        have hmem : chainIndSourceClause n ∈ chainIndCNF n := List.mem_cons_self
        have h0 := (Clause.eval_eq_true_iff _ _).mp (hClause _ hmem)
        rcases h0 with ⟨lt, hlt, hlit⟩
        obtain rfl := List.mem_singleton.mp hlt
        simpa [Lit.eval] using hlit
      have hprop : ∀ k (hk : k ≤ n), a ⟨k, Nat.lt_succ_of_le hk⟩ = true := by
        intro k hk
        induction k with
        | zero => exact hsrc
        | succ m ih =>
            have hm_lt : m < n := hk
            have hmem : chainIndStepClause n m hm_lt ∈ chainIndCNF n := by
              refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
              exact List.mem_map.mpr ⟨⟨m, hm_lt⟩, List.mem_finRange _, rfl⟩
            have hc := (Clause.eval_eq_true_iff _ _).mp (hClause _ hmem)
            rcases hc with ⟨lt, hlt, hlit⟩
            dsimp only [chainIndStepClause] at hlt
            rcases List.mem_cons.mp hlt with rfl | hlt'
            · have hm := ih (Nat.le_of_lt hm_lt)
              dsimp only [Lit.eval] at hlit
              rw [hm] at hlit
              cases hlit
            · obtain rfl := List.mem_singleton.mp hlt'
              exact of_decide_eq_true (by simpa [Lit.eval] using hlit)
      have hn : a ⟨n, Nat.lt_succ_self n⟩ = true := hprop n (Nat.le_refl n)
      have hsink_mem : chainIndSinkClause n ∈ chainIndCNF n :=
        List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      have hc := (Clause.eval_eq_true_iff _ _).mp (hClause _ hsink_mem)
      rcases hc with ⟨lt, hlt, hlit⟩
      obtain rfl := List.mem_singleton.mp hlt
      dsimp only [Lit.eval] at hlit
      rw [hn] at hlit
      cases hlit

/-- Source polynomial `1 - X 0` over ring `R`. -/
noncomputable def chainIndSourcePoly (R : Type) [CommRing R] (n : Nat) :
    MvPolynomial (Fin (n + 1)) R :=
  1 - MvPolynomial.X ⟨0, Nat.zero_lt_succ n⟩

/-- Induction step polynomial `X i * (1 - X (i + 1))` over ring `R`. -/
noncomputable def chainIndStepPoly (R : Type) [CommRing R] (n i : Nat) (hi : i < n) :
    MvPolynomial (Fin (n + 1)) R :=
  MvPolynomial.X ⟨i, Nat.lt_trans hi (Nat.lt_succ_self n)⟩ *
    (1 - MvPolynomial.X ⟨i + 1, Nat.succ_lt_succ hi⟩)

/-- Sink polynomial `X n` over ring `R`. -/
noncomputable def chainIndSinkPoly (R : Type) [CommRing R] (n : Nat) :
    MvPolynomial (Fin (n + 1)) R :=
  MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩

/-- `clausePoly R (chainIndSourceClause n) = 1 - X 0`. -/
theorem clausePoly_chainIndSource (R : Type) [CommRing R] (n : Nat) :
    clausePoly R (chainIndSourceClause n) = chainIndSourcePoly R n := by
  simp [clausePoly, litPoly, chainIndSourceClause, chainIndSourcePoly]

/-- `clausePoly R (chainIndStepClause n i hi) = X i * (1 - X (i + 1))`. -/
theorem clausePoly_chainIndStep (R : Type) [CommRing R] (n i : Nat) (hi : i < n) :
    clausePoly R (chainIndStepClause n i hi) = chainIndStepPoly R n i hi := by
  simp [clausePoly, litPoly, chainIndStepClause, chainIndStepPoly]

/-- `clausePoly R (chainIndSinkClause n) = X n`. -/
theorem clausePoly_chainIndSink (R : Type) [CommRing R] (n : Nat) :
    clausePoly R (chainIndSinkClause n) = chainIndSinkPoly R n := by
  simp [clausePoly, litPoly, chainIndSinkClause, chainIndSinkPoly]

/-- Exact lookup of axiom index `0` in `(chainIndCNF n).map (clausePoly R)`. -/
theorem chainInd_axiom_zero (R : Type) [CommRing R] (n : Nat) :
    ((chainIndCNF n).map (clausePoly R)).getD 0 0 = chainIndSourcePoly R n := by
  simp [chainIndCNF, clausePoly_chainIndSource]

/-- Exact lookup of axiom index `i + 1` in `(chainIndCNF n).map (clausePoly R)`. -/
theorem chainInd_axiom_step (R : Type) [CommRing R] (n i : Nat) (hi : i < n) :
    ((chainIndCNF n).map (clausePoly R)).getD (i + 1) 0 = chainIndStepPoly R n i hi := by
  dsimp only [chainIndCNF]
  rw [List.map_cons, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.map_append,
    List.map_map, List.getElem?_append_left (by simp [hi]), List.getElem?_map,
    List.getElem?_eq_getElem (by simp [hi])]
  simp [clausePoly_chainIndStep]

/-- Exact lookup of axiom index `n + 1` in `(chainIndCNF n).map (clausePoly R)`. -/
theorem chainInd_axiom_sink (R : Type) [CommRing R] (n : Nat) :
    ((chainIndCNF n).map (clausePoly R)).getD (n + 1) 0 = chainIndSinkPoly R n := by
  dsimp only [chainIndCNF]
  rw [List.map_cons, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.map_append,
    List.map_map, List.getElem?_append_right (by simp), List.length_map, List.length_finRange,
    Nat.sub_self]
  simp [clausePoly_chainIndSink]

/-! ## Section 2: General `polyDeg` and `polySize` Helper Lemmas -/

private theorem polyDeg_add_le' {R : Type} [CommRing R] {m : Nat}
    (p q : MvPolynomial (Fin m) R) :
    polyDeg (p + q) ≤ max (polyDeg p) (polyDeg q) :=
  MvPolynomial.totalDegree_add p q

private theorem mv_support_neg {R : Type} [CommRing R] {m : Nat}
    (p : MvPolynomial (Fin m) R) : (-p).support = p.support := by
  ext μ
  have hcn : (-p).coeff μ = -p.coeff μ := map_neg (MvPolynomial.lcoeff R μ) p
  rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, hcn, neg_ne_zero]

private theorem polyDeg_neg_eq {R : Type} [CommRing R] {m : Nat}
    (p : MvPolynomial (Fin m) R) :
    polyDeg (-p) = polyDeg p := by
  dsimp only [polyDeg, MvPolynomial.totalDegree]
  rw [mv_support_neg]

private theorem polyDeg_sub_le' {R : Type} [CommRing R] {m : Nat}
    (p q : MvPolynomial (Fin m) R) :
    polyDeg (p - q) ≤ max (polyDeg p) (polyDeg q) := by
  rw [sub_eq_add_neg]
  exact le_trans (polyDeg_add_le' p (-q)) (by rw [polyDeg_neg_eq])

private theorem polyDeg_mul_le' {R : Type} [CommRing R] {m : Nat}
    (p q : MvPolynomial (Fin m) R) :
    polyDeg (p * q) ≤ polyDeg p + polyDeg q :=
  MvPolynomial.totalDegree_mul p q

private theorem polyDeg_one_sub_X_le {R : Type} [CommRing R] {m : Nat} (v : Fin m) :
    polyDeg (1 - MvPolynomial.X v : MvPolynomial (Fin m) R) ≤ 1 := by
  refine le_trans (polyDeg_sub_le' 1 (MvPolynomial.X v)) (max_le ?_ (polyDeg_X_le v))
  simp [polyDeg]

private theorem polySize_add_le' {R : Type} [CommRing R] {m : Nat}
    (p q : MvPolynomial (Fin m) R) :
    polySize (p + q) ≤ polySize p + polySize q := by
  dsimp only [polySize]
  exact le_trans (Finset.card_le_card MvPolynomial.support_add) (Finset.card_union_le _ _)

private theorem polySize_neg_eq {R : Type} [CommRing R] {m : Nat}
    (p : MvPolynomial (Fin m) R) :
    polySize (-p) = polySize p := by
  dsimp only [polySize]
  rw [mv_support_neg]

private theorem polySize_sub_le' {R : Type} [CommRing R] {m : Nat}
    (p q : MvPolynomial (Fin m) R) :
    polySize (p - q) ≤ polySize p + polySize q := by
  rw [sub_eq_add_neg]
  exact le_trans (polySize_add_le' p (-q)) (by rw [polySize_neg_eq])

private theorem polySize_smul_le' {R : Type} [CommRing R] {m : Nat}
    (c : R) (p : MvPolynomial (Fin m) R) :
    polySize (c • p) ≤ polySize p :=
  Finset.card_le_card MvPolynomial.support_smul

private theorem polySize_one_le {R : Type} [CommRing R] {m : Nat} :
    polySize (1 : MvPolynomial (Fin m) R) ≤ 1 := by
  dsimp only [polySize]
  have hsub : (1 : MvPolynomial (Fin m) R).support ⊆ {0} := by
    intro μ hμ
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hμ
    exact Finset.mem_singleton.mpr (by
      by_contra hne
      simp [Ne.symm hne] at hμ)
  exact le_trans (Finset.card_le_card hsub) (by simp)

private theorem polySize_X_le {R : Type} [CommRing R] {m : Nat} (v : Fin m) :
    polySize (MvPolynomial.X v : MvPolynomial (Fin m) R) ≤ 1 := by
  dsimp only [polySize, MvPolynomial.X]
  exact le_trans (Finset.card_le_card MvPolynomial.support_monomial_subset) (by simp)

private theorem polySize_X_mul_le {R : Type} [CommRing R] {m : Nat}
    (v : Fin m) (p : MvPolynomial (Fin m) R) :
    polySize (MvPolynomial.X v * p) ≤ polySize p := by
  have hsub : (MvPolynomial.X v * p : MvPolynomial (Fin m) R).support ⊆
      p.support.image (fun μ => Finsupp.single v 1 + μ) := by
    intro τ hτ
    have hmul := MvPolynomial.support_mul (MvPolynomial.X v : MvPolynomial (Fin m) R) p hτ
    rcases Finset.mem_add.mp hmul with ⟨a, ha, b, hb, hab⟩
    have ha' : a = Finsupp.single v 1 :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha)
    subst ha'
    exact Finset.mem_image.mpr ⟨b, hb, hab⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

private theorem polySize_one_sub_X_mul_le {R : Type} [CommRing R] {m : Nat}
    (v : Fin m) (p : MvPolynomial (Fin m) R) :
    polySize ((1 - MvPolynomial.X v) * p) ≤ 2 * polySize p := by
  rw [sub_mul, one_mul]
  have h := polySize_sub_le' p (MvPolynomial.X v * p)
  have hx := polySize_X_mul_le v p
  omega

private theorem polySize_one_sub_X_le {R : Type} [CommRing R] {m : Nat} (v : Fin m) :
    polySize (1 - MvPolynomial.X v : MvPolynomial (Fin m) R) ≤ 2 := by
  have h := polySize_one_sub_X_mul_le v (1 : MvPolynomial (Fin m) R)
  rw [mul_one] at h
  exact le_trans h (by have ho := polySize_one_le (R := R) (m := m); omega)

/-! ## Section 3: `PC_F` and `PCR_F` Degree-`≤ 2` Linear-Size Refutations of `chainIndCNF` -/

private theorem pcLinesAux_append {R : Type} [CommRing R] {m : Nat}
    (axioms acc : List (MvPolynomial (Fin m) R)) (s₁ s₂ : List (PCStep R m)) :
    pcLinesAux axioms acc (s₁ ++ s₂) = pcLinesAux axioms (pcLinesAux axioms acc s₁) s₂ := by
  induction s₁ generalizing acc with
  | nil => rfl
  | cons s ss ih => exact ih _

private theorem pcLinesAux_exists_tail {R : Type} [CommRing R] {m : Nat}
    (axioms acc : List (MvPolynomial (Fin m) R)) (steps : List (PCStep R m)) :
    ∃ tail : List (MvPolynomial (Fin m) R),
      pcLinesAux axioms acc steps = acc ++ tail ∧ tail.length = steps.length := by
  induction steps generalizing acc with
  | nil => exact ⟨[], by simp [pcLinesAux]⟩
  | cons s ss ih =>
      obtain ⟨t, ht, hlen⟩ := ih (acc ++ [pcEvalStep axioms acc s])
      refine ⟨pcEvalStep axioms acc s :: t, ?_, by simp [hlen]⟩
      rw [pcLinesAux, ht, List.append_assoc, List.singleton_append]

private theorem list_getD_append_left {α : Type} (d : α) {xs ys : List α} {i : Nat}
    (hi : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem list_getD_append_eq {α : Type} (d : α) (xs ys : List α) :
    (xs ++ ys).getD xs.length d = ys.getD 0 d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]

/-- Four-step `PC` block deriving `1 - X (k + 1)` from `1 - X k` at `curIdx` and
axiom `k + 1` (`X k * (1 - X (k + 1))`), maintaining degree `≤ 2`. -/
def chainIndPCStepBlock (R : Type) [CommRing R] (n k curIdx : Nat) (hk : k < n) :
    List (PCStep R (n + 1)) :=
  [ .mulVar curIdx ⟨k + 1, Nat.succ_lt_succ hk⟩,
    .lincomb 1 curIdx (-1) (curIdx + 1),
    .axiomStep (k + 1),
    .lincomb 1 (curIdx + 2) 1 (curIdx + 3) ]

/-- Recursive chain of `PC` step blocks for `k = 0, …, m - 1` (`m ≤ n`), accumulating steps from
`curIdx`. -/
def chainIndPCLoop (R : Type) [CommRing R] (n m curIdx : Nat) (hm : m ≤ n) :
    List (PCStep R (n + 1)) :=
  match m with
  | 0 => []
  | k + 1 =>
      chainIndPCLoop R n k curIdx (Nat.le_of_lt hm) ++
        chainIndPCStepBlock R n k (curIdx + 4 * k) hm

private theorem chainIndPCStepBlock_spec (R : Type) [CommRing R] (n k : Nat) (hk : k < n)
    (acc : List (MvPolynomial (Fin (n + 1)) R)) (hnonempty : 0 < acc.length)
    (hlast : acc.getD (acc.length - 1) 0 =
      1 - MvPolynomial.X ⟨k, Nat.lt_trans hk (Nat.lt_succ_self n)⟩)
    (hdeg : ∀ p ∈ acc, polyDeg p ≤ 2)
    (hsum : (acc.map polySize).sum ≤ 10 * k + 2) :
    let axioms := (chainIndCNF n).map (clausePoly R)
    let acc' := pcLinesAux axioms acc (chainIndPCStepBlock R n k (acc.length - 1) hk)
    acc'.length = acc.length + 4 ∧
      acc'.getD (acc'.length - 1) 0 = 1 - MvPolynomial.X ⟨k + 1, Nat.succ_lt_succ hk⟩ ∧
      (∀ p ∈ acc', polyDeg p ≤ 2) ∧
      (acc'.map polySize).sum ≤ 10 * (k + 1) + 2 := by
  intro axioms acc'
  set idx := acc.length - 1
  have hidx_lt : idx < acc.length := Nat.sub_lt hnonempty Nat.one_pos
  let xk : MvPolynomial (Fin (n + 1)) R :=
    MvPolynomial.X ⟨k, Nat.lt_trans hk (Nat.lt_succ_self n)⟩
  let xk1 : MvPolynomial (Fin (n + 1)) R :=
    MvPolynomial.X ⟨k + 1, Nat.succ_lt_succ hk⟩
  let p1 : MvPolynomial (Fin (n + 1)) R := xk1 * (1 - xk)
  let p2 : MvPolynomial (Fin (n + 1)) R := (1 - xk) - p1
  let p3 : MvPolynomial (Fin (n + 1)) R := xk * (1 - xk1)
  let p4 : MvPolynomial (Fin (n + 1)) R := 1 - xk1
  have hp1_eval : pcEvalStep axioms acc (.mulVar idx ⟨k + 1, Nat.succ_lt_succ hk⟩) = p1 := by
    simp only [pcEvalStep, idx, hlast, p1, xk, xk1]
  let acc1 := acc ++ [p1]
  have hacc1_idx : acc1.getD idx 0 = 1 - xk := by
    rw [list_getD_append_left 0 hidx_lt]; simpa [idx] using hlast
  have hacc1_idx1 : acc1.getD (idx + 1) 0 = p1 := by
    have hl : idx + 1 = acc.length := by omega
    rw [hl, list_getD_append_eq]; rfl
  have hp2_eval : pcEvalStep axioms acc1 (.lincomb 1 idx (-1) (idx + 1)) = p2 := by
    simp only [pcEvalStep, hacc1_idx, hacc1_idx1, one_smul, neg_smul, p2, sub_eq_add_neg]
  let acc2 := acc1 ++ [p2]
  have hacc2_len : acc2.length = idx + 3 := by simp [acc2, acc1]; omega
  have hp3_eval : pcEvalStep axioms acc2 (.axiomStep (k + 1)) = p3 := by
    simp only [pcEvalStep, axioms]
    exact chainInd_axiom_step R n k hk
  let acc3 := acc2 ++ [p3]
  have hacc3_idx2 : acc3.getD (idx + 2) 0 = p2 := by
    have h1 : idx + 2 < acc2.length := by omega
    rw [list_getD_append_left 0 h1]
    have h2 : idx + 2 = acc1.length := by simp [acc1]; omega
    rw [h2, list_getD_append_eq]; rfl
  have hacc3_idx3 : acc3.getD (idx + 3) 0 = p3 := by
    have h3 : idx + 3 = acc2.length := by omega
    rw [h3, list_getD_append_eq]; rfl
  have hp4_eval : pcEvalStep axioms acc3 (.lincomb 1 (idx + 2) 1 (idx + 3)) = p4 := by
    simp only [pcEvalStep, hacc3_idx2, hacc3_idx3, one_smul, p2, p1, p3, p4]
    ring
  have hacc'_eq : acc' = acc ++ [p1, p2, p3, p4] := by
    dsimp only [acc', chainIndPCStepBlock, pcLinesAux]
    rw [hp1_eval]
    change pcLinesAux axioms acc1 [.lincomb 1 idx (-1) (idx + 1), .axiomStep (k + 1),
      .lincomb 1 (idx + 2) 1 (idx + 3)] = _
    rw [pcLinesAux, hp2_eval]
    change pcLinesAux axioms acc2 [.axiomStep (k + 1), .lincomb 1 (idx + 2) 1 (idx + 3)] = _
    rw [pcLinesAux, hp3_eval]
    change pcLinesAux axioms acc3 [.lincomb 1 (idx + 2) 1 (idx + 3)] = _
    rw [pcLinesAux, hp4_eval, pcLinesAux]
    simp [acc3, acc2, acc1]
  have hp1_deg : polyDeg p1 ≤ 2 := by
    refine le_trans (polyDeg_mul_le' _ _) ?_
    exact Nat.add_le_add (polyDeg_X_le _) (polyDeg_one_sub_X_le _)
  have hp2_deg : polyDeg p2 ≤ 2 :=
    le_trans (polyDeg_sub_le' _ _) (max_le (le_trans (polyDeg_one_sub_X_le _) (by decide)) hp1_deg)
  have hp3_deg : polyDeg p3 ≤ 2 := by
    refine le_trans (polyDeg_mul_le' _ _) ?_
    exact Nat.add_le_add (polyDeg_X_le _) (polyDeg_one_sub_X_le _)
  have hp4_deg : polyDeg p4 ≤ 2 := le_trans (polyDeg_one_sub_X_le _) (by decide)
  have hp1_sz : polySize p1 ≤ 2 :=
    le_trans (polySize_X_mul_le _ _) (polySize_one_sub_X_le _)
  have hp2_sz : polySize p2 ≤ 4 := by
    refine le_trans (polySize_sub_le' _ _) ?_
    exact Nat.add_le_add (polySize_one_sub_X_le _) hp1_sz
  have hp3_sz : polySize p3 ≤ 2 :=
    le_trans (polySize_X_mul_le _ _) (polySize_one_sub_X_le _)
  have hp4_sz : polySize p4 ≤ 2 := polySize_one_sub_X_le _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hacc'_eq, List.length_append]; rfl
  · rw [hacc'_eq]
    rw [show acc ++ [p1, p2, p3, p4] = (acc ++ [p1, p2, p3]) ++ [p4] by simp,
      show ((acc ++ [p1, p2, p3]) ++ [p4]).length - 1 = (acc ++ [p1, p2, p3]).length by simp,
      list_getD_append_eq]
    rfl
  · intro p hp
    rw [hacc'_eq, List.mem_append] at hp
    rcases hp with h | h
    · exact hdeg p h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> assumption
  · rw [hacc'_eq, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

private theorem chainIndPCLoop_spec (R : Type) [CommRing R] (n m : Nat) (hm : m ≤ n) :
    let axioms := (chainIndCNF n).map (clausePoly R)
    let acc := pcLinesAux axioms [chainIndSourcePoly R n] (chainIndPCLoop R n m 0 hm)
    acc.length = 4 * m + 1 ∧
      acc.getD (acc.length - 1) 0 =
        1 - MvPolynomial.X ⟨m, Nat.lt_succ_of_le hm⟩ ∧
      (∀ p ∈ acc, polyDeg p ≤ 2) ∧
      (acc.map polySize).sum ≤ 10 * m + 2 := by
  induction m with
  | zero =>
      intro axioms acc
      have hacc : acc = [chainIndSourcePoly R n] := by
        dsimp only [acc, chainIndPCLoop, pcLinesAux]
      rw [hacc]
      refine ⟨rfl, rfl, fun p hp => ?_, ?_⟩
      · obtain rfl := List.mem_singleton.mp hp
        exact le_trans (polyDeg_one_sub_X_le _) (by decide)
      · simp only [List.map_singleton, List.sum_singleton]
        exact polySize_one_sub_X_le _
  | succ k ih =>
      intro axioms acc
      have hk : k < n := hm
      obtain ⟨hlen, hlast, hdeg, hsum⟩ := ih (Nat.le_of_lt hm)
      set acc₀ := pcLinesAux axioms [chainIndSourcePoly R n] (chainIndPCLoop R n k 0 (Nat.le_of_lt hm))
      have hacc_eq : acc =
          pcLinesAux axioms acc₀ (chainIndPCStepBlock R n k (acc₀.length - 1) hk) := by
        dsimp only [acc, chainIndPCLoop]
        rw [pcLinesAux_append]
        have hidx : 0 + 4 * k = acc₀.length - 1 := by rw [hlen]; omega
        rw [hidx]
      have hne : 0 < acc₀.length := by rw [hlen]; omega
      obtain ⟨h1, h2, h3, h4⟩ := chainIndPCStepBlock_spec R n k hk acc₀ hne hlast hdeg hsum
      rw [hacc_eq]
      exact ⟨by rw [h1, hlen]; omega, h2, h3, h4⟩

/-- Concrete `PC_R` refutation of `chainIndCNF n` of degree `≤ 2` and linear monomial size
`≤ 10 * n + 5` over any commutative ring `R`. -/
noncomputable def chainIndPCProof (R : Type) [CommRing R] (n : Nat) :
    PCProof R ((chainIndCNF n).map (clausePoly R)) where
  steps :=
    .axiomStep 0 ::
      (chainIndPCLoop R n n 0 (Nat.le_refl n) ++
        [.axiomStep (n + 1), .lincomb 1 (4 * n) 1 (4 * n + 1)])
  last_one := by
    let axioms := (chainIndCNF n).map (clausePoly R)
    obtain ⟨hlen, hlast, _, _⟩ := chainIndPCLoop_spec R n n (Nat.le_refl n)
    set acc₀ := pcLinesAux axioms [chainIndSourcePoly R n] (chainIndPCLoop R n n 0 (Nat.le_refl n))
    have hidx : 4 * n = acc₀.length - 1 := by omega
    have hax : axioms.getD (n + 1) 0 = MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩ :=
      chainInd_axiom_sink R n
    have hax_eval : pcEvalStep axioms acc₀ (.axiomStep (n + 1)) =
        MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩ := by
      simp only [pcEvalStep, hax]
    set acc₁ := acc₀ ++ [MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩]
    have hget0 : acc₁.getD (4 * n) 0 = 1 - MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩ := by
      rw [hidx, list_getD_append_left 0 (by omega)]; exact hlast
    have hget1 : acc₁.getD (4 * n + 1) 0 = MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩ := by
      rw [show 4 * n + 1 = acc₀.length by omega, list_getD_append_eq]; rfl
    have hfin_eval : pcEvalStep axioms acc₁ (.lincomb 1 (4 * n) 1 (4 * n + 1)) =
        (1 : MvPolynomial (Fin (n + 1)) R) := by
      simp only [pcEvalStep, hget0, hget1, one_smul]
      ring
    change (pcLinesAux axioms [] (.axiomStep 0 ::
      (chainIndPCLoop R n n 0 (Nat.le_refl n) ++
        [.axiomStep (n + 1), .lincomb 1 (4 * n) 1 (4 * n + 1)]))).getLast? = some 1
    have hstep0 : pcEvalStep axioms [] (.axiomStep 0) = chainIndSourcePoly R n := by
      simp only [pcEvalStep, axioms]; exact chainInd_axiom_zero R n
    have hpre : pcLinesAux axioms [chainIndSourcePoly R n] (chainIndPCLoop R n n 0 (Nat.le_refl n)) =
        acc₀ := rfl
    rw [pcLinesAux, hstep0, List.nil_append]
    rw [pcLinesAux_append, hpre, pcLinesAux, hax_eval]
    change (pcLinesAux axioms acc₁ [.lincomb 1 (4 * n) 1 (4 * n + 1)]).getLast? = some 1
    rw [pcLinesAux, hfin_eval, pcLinesAux]
    simp [acc₁]

/-- **Buss–Pitassi (1998): Constant-Degree (`≤ 2`), Linear-Size `PC_F` Refutation of `chainIndCNF`:**
Over every commutative ring `R` (in particular every field `F`), `chainIndCNF n` admits a `PC`
refutation of degree at most `2` and monomial size at most `10 * n + 5`. -/
theorem chainInd_pc_deg2_linear_size (R : Type) [CommRing R] (n : Nat) :
    ∃ π : PCProof R ((chainIndCNF n).map (clausePoly R)),
      π.deg ≤ 2 ∧ π.size ≤ 10 * n + 5 := by
  let π := chainIndPCProof R n
  let axioms := (chainIndCNF n).map (clausePoly R)
  obtain ⟨hlen, hlast, hdeg, hsum⟩ := chainIndPCLoop_spec R n n (Nat.le_refl n)
  set acc₀ := pcLinesAux axioms [chainIndSourcePoly R n] (chainIndPCLoop R n n 0 (Nat.le_refl n))
  have hstep0 : pcEvalStep axioms [] (.axiomStep 0) = chainIndSourcePoly R n := by
    simp only [pcEvalStep, axioms]; exact chainInd_axiom_zero R n
  have hpre : pcLinesAux axioms [chainIndSourcePoly R n] (chainIndPCLoop R n n 0 (Nat.le_refl n)) =
      acc₀ := rfl
  have hidx : 4 * n = acc₀.length - 1 := by omega
  have hax : axioms.getD (n + 1) 0 = MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩ :=
    chainInd_axiom_sink R n
  have hax_eval : pcEvalStep axioms acc₀ (.axiomStep (n + 1)) =
      MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩ := by simp only [pcEvalStep, hax]
  set acc₁ := acc₀ ++ [MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩]
  have hget0 : acc₁.getD (4 * n) 0 = 1 - MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩ := by
    rw [hidx, list_getD_append_left 0 (by omega)]; exact hlast
  have hget1 : acc₁.getD (4 * n + 1) 0 = MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩ := by
    rw [show 4 * n + 1 = acc₀.length by omega, list_getD_append_eq]; rfl
  have hfin_eval : pcEvalStep axioms acc₁ (.lincomb 1 (4 * n) 1 (4 * n + 1)) =
      (1 : MvPolynomial (Fin (n + 1)) R) := by
    simp only [pcEvalStep, hget0, hget1, one_smul]; ring
  have hlines : pcLines axioms π.steps =
      acc₀ ++ [MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩, 1] := by
    dsimp only [pcLines, π, chainIndPCProof]
    rw [pcLinesAux, hstep0, List.nil_append, pcLinesAux_append, hpre, pcLinesAux, hax_eval]
    change pcLinesAux axioms acc₁ [.lincomb 1 (4 * n) 1 (4 * n + 1)] = _
    rw [pcLinesAux, hfin_eval, pcLinesAux]
    simp [acc₁]
  refine ⟨π, ?_, ?_⟩
  · dsimp only [PCProof.deg]
    rw [hlines]
    suffices hfold : ∀ (ls : List (MvPolynomial (Fin (n + 1)) R)) (init : Nat),
        init ≤ 2 → (∀ p ∈ ls, polyDeg p ≤ 2) → (ls.map polyDeg).foldl max init ≤ 2 by
      refine hfold _ 0 (Nat.zero_le 2) fun p hp => ?_
      rcases List.mem_append.mp hp with h | h
      · exact hdeg p h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact le_trans (polyDeg_X_le _) (by decide)
        · simp [polyDeg]
    intro ls
    induction ls with
    | nil => intro init hi _; exact hi
    | cons x xs ih =>
        intro init hi hxs
        exact ih (max init (polyDeg x)) (max_le hi (hxs x List.mem_cons_self))
          fun y hy => hxs y (List.mem_cons_of_mem _ hy)
  · dsimp only [PCProof.size]
    rw [hlines, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hx := polySize_X_le (R := R) ⟨n, Nat.lt_succ_self n⟩
    have h1 := polySize_one_le (R := R) (m := n + 1)
    omega

/-- `pcrClausePoly R (chainIndSourceClause n) = X (pcrVar 0 false)`. -/
theorem pcrClausePoly_chainIndSource (R : Type) [CommRing R] (n : Nat) :
    pcrClausePoly R (chainIndSourceClause n) =
      MvPolynomial.X (pcrVar ⟨0, Nat.zero_lt_succ n⟩ false) := by
  simp [pcrClausePoly, chainIndSourceClause]

/-- `pcrClausePoly R (chainIndStepClause n i hi) = X (pcrVar i true) * X (pcrVar (i + 1) false)`. -/
theorem pcrClausePoly_chainIndStep (R : Type) [CommRing R] (n i : Nat) (hi : i < n) :
    pcrClausePoly R (chainIndStepClause n i hi) =
      MvPolynomial.X (pcrVar ⟨i, Nat.lt_trans hi (Nat.lt_succ_self n)⟩ true) *
        MvPolynomial.X (pcrVar ⟨i + 1, Nat.succ_lt_succ hi⟩ false) := by
  simp [pcrClausePoly, chainIndStepClause]

/-- `pcrClausePoly R (chainIndSinkClause n) = X (pcrVar n true)`. -/
theorem pcrClausePoly_chainIndSink (R : Type) [CommRing R] (n : Nat) :
    pcrClausePoly R (chainIndSinkClause n) =
      MvPolynomial.X (pcrVar ⟨n, Nat.lt_succ_self n⟩ true) := by
  simp [pcrClausePoly, chainIndSinkClause]

private theorem chainInd_pcrAxiom_zero (R : Type) [CommRing R] (n : Nat) :
    (pcrAxioms R (chainIndCNF n)).getD 0 0 =
      MvPolynomial.X (pcrVar ⟨0, Nat.zero_lt_succ n⟩ false) := by
  simp [pcrAxioms, chainIndCNF, pcrClausePoly_chainIndSource]

private theorem chainInd_pcrAxiom_step (R : Type) [CommRing R] (n i : Nat) (hi : i < n) :
    (pcrAxioms R (chainIndCNF n)).getD (i + 1) 0 =
      MvPolynomial.X (pcrVar ⟨i, Nat.lt_trans hi (Nat.lt_succ_self n)⟩ true) *
        MvPolynomial.X (pcrVar ⟨i + 1, Nat.succ_lt_succ hi⟩ false) := by
  dsimp only [pcrAxioms, chainIndCNF]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega), List.map_cons,
    List.getElem?_cons_succ, List.map_append, List.map_map,
    List.getElem?_append_left (by simp [hi]), List.getElem?_map,
    List.getElem?_eq_getElem (by simp [hi])]
  simp [pcrClausePoly_chainIndStep]

private theorem chainInd_pcrAxiom_sink (R : Type) [CommRing R] (n : Nat) :
    (pcrAxioms R (chainIndCNF n)).getD (n + 1) 0 =
      MvPolynomial.X (pcrVar ⟨n, Nat.lt_succ_self n⟩ true) := by
  dsimp only [pcrAxioms, chainIndCNF]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp), List.map_cons,
    List.getElem?_cons_succ, List.map_append, List.map_map,
    List.getElem?_append_right (by simp), List.length_map, List.length_finRange, Nat.sub_self]
  simp [pcrClausePoly_chainIndSink]

private theorem chainInd_pcrAxiom_twin (R : Type) [CommRing R] (n : Nat) (v : Fin (n + 1)) :
    (pcrAxioms R (chainIndCNF n)).getD (n + 2 + v.val) 0 = twinBoolAx R v := by
  dsimp only [pcrAxioms]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [List.length_map, chainIndCNF_length]; omega),
    List.length_map, chainIndCNF_length, Nat.add_sub_cancel_left, List.getElem?_map,
    List.getElem?_eq_getElem (by simp only [List.length_finRange]; omega), List.getElem_finRange]
  rfl

/-- Six-step `PCR` block propagating `x̄_k` (`X (pcrVar k false)`) at `curIdx` to `x̄_{k + 1}` in
degree `≤ 2`. -/
def chainIndPCRStepBlock (R : Type) [CommRing R] (n k curIdx : Nat) (hk : k < n) :
    List (PCStep R (2 * (n + 1))) :=
  let vk1 : Fin (n + 1) := ⟨k + 1, Nat.succ_lt_succ hk⟩
  [ .axiomStep (n + 2 + k),
    .mulVar (curIdx + 1) (pcrVar vk1 false),
    .mulVar curIdx (pcrVar vk1 false),
    .lincomb 1 (curIdx + 2) (-1) (curIdx + 3),
    .axiomStep (k + 1),
    .lincomb (-1) (curIdx + 4) 1 (curIdx + 5) ]

/-- Recursive chain of `PCR` step blocks for `k = 0, …, m - 1` (`m ≤ n`). -/
def chainIndPCRLoop (R : Type) [CommRing R] (n m curIdx : Nat) (hm : m ≤ n) :
    List (PCStep R (2 * (n + 1))) :=
  match m with
  | 0 => []
  | k + 1 =>
      chainIndPCRLoop R n k curIdx (Nat.le_of_lt hm) ++
        chainIndPCRStepBlock R n k (curIdx + 6 * k) hm

private theorem chainIndPCRStepBlock_spec (R : Type) [CommRing R] (n k : Nat) (hk : k < n)
    (acc : List (MvPolynomial (Fin (2 * (n + 1))) R)) (hnonempty : 0 < acc.length)
    (hlast : acc.getD (acc.length - 1) 0 =
      MvPolynomial.X (pcrVar ⟨k, Nat.lt_trans hk (Nat.lt_succ_self n)⟩ false))
    (hdeg : ∀ p ∈ acc, polyDeg p ≤ 2)
    (hsum : (acc.map polySize).sum ≤ 11 * k + 1) :
    let axioms := pcrAxioms R (chainIndCNF n)
    let acc' := pcLinesAux axioms acc (chainIndPCRStepBlock R n k (acc.length - 1) hk)
    acc'.length = acc.length + 6 ∧
      acc'.getD (acc'.length - 1) 0 =
        MvPolynomial.X (pcrVar ⟨k + 1, Nat.succ_lt_succ hk⟩ false) ∧
      (∀ p ∈ acc', polyDeg p ≤ 2) ∧
      (acc'.map polySize).sum ≤ 11 * (k + 1) + 1 := by
  intro axioms acc'
  set idx := acc.length - 1
  have hidx_lt : idx < acc.length := Nat.sub_lt hnonempty Nat.one_pos
  let vk : Fin (n + 1) := ⟨k, Nat.lt_trans hk (Nat.lt_succ_self n)⟩
  let vk1 : Fin (n + 1) := ⟨k + 1, Nat.succ_lt_succ hk⟩
  let xkT : MvPolynomial (Fin (2 * (n + 1))) R := MvPolynomial.X (pcrVar vk true)
  let xkF : MvPolynomial (Fin (2 * (n + 1))) R := MvPolynomial.X (pcrVar vk false)
  let xk1F : MvPolynomial (Fin (2 * (n + 1))) R := MvPolynomial.X (pcrVar vk1 false)
  let p1 : MvPolynomial (Fin (2 * (n + 1))) R := xkT + xkF - 1
  let p2 : MvPolynomial (Fin (2 * (n + 1))) R := xk1F * p1
  let p3 : MvPolynomial (Fin (2 * (n + 1))) R := xk1F * xkF
  let p4 : MvPolynomial (Fin (2 * (n + 1))) R := p2 - p3
  let p5 : MvPolynomial (Fin (2 * (n + 1))) R := xkT * xk1F
  let p6 : MvPolynomial (Fin (2 * (n + 1))) R := xk1F
  have hp1_eval : pcEvalStep axioms acc (.axiomStep (n + 2 + k)) = p1 := by
    simp only [pcEvalStep, axioms]
    exact chainInd_pcrAxiom_twin R n vk
  let acc1 := acc ++ [p1]
  have hacc1_idx1 : acc1.getD (idx + 1) 0 = p1 := by
    have hl : idx + 1 = acc.length := by omega
    rw [hl, list_getD_append_eq]; rfl
  have hp2_eval : pcEvalStep axioms acc1 (.mulVar (idx + 1) (pcrVar vk1 false)) = p2 := by
    simp only [pcEvalStep, hacc1_idx1, p2, xk1F]
  let acc2 := acc1 ++ [p2]
  have hp3_eval : pcEvalStep axioms acc2 (.mulVar idx (pcrVar vk1 false)) = p3 := by
    have hlt2 : idx < acc1.length := by simp [acc1]; omega
    simp only [pcEvalStep]
    dsimp only [acc2]
    rw [list_getD_append_left 0 hlt2]
    dsimp only [acc1]
    rw [list_getD_append_left 0 hidx_lt]
    simpa [idx, p3, xk1F, xkF, vk] using congrArg (MvPolynomial.X (pcrVar vk1 false) * ·) hlast
  let acc3 := acc2 ++ [p3]
  have hp4_eval : pcEvalStep axioms acc3 (.lincomb 1 (idx + 2) (-1) (idx + 3)) = p4 := by
    have hidx2 : acc3.getD (idx + 2) 0 = p2 := by
      have hlt : idx + 2 < acc2.length := by simp [acc2, acc1]; omega
      rw [list_getD_append_left 0 hlt]
      have hl : idx + 2 = acc1.length := by simp [acc1]; omega
      rw [hl, list_getD_append_eq]; rfl
    have hidx3 : acc3.getD (idx + 3) 0 = p3 := by
      have hl : idx + 3 = acc2.length := by simp [acc2, acc1]; omega
      rw [hl, list_getD_append_eq]; rfl
    simp only [pcEvalStep, hidx2, hidx3, one_smul, neg_smul, p4, sub_eq_add_neg]
  let acc4 := acc3 ++ [p4]
  have hp5_eval : pcEvalStep axioms acc4 (.axiomStep (k + 1)) = p5 := by
    simp only [pcEvalStep, axioms]
    exact chainInd_pcrAxiom_step R n k hk
  let acc5 := acc4 ++ [p5]
  have hp6_eval : pcEvalStep axioms acc5 (.lincomb (-1) (idx + 4) 1 (idx + 5)) = p6 := by
    have hidx4 : acc5.getD (idx + 4) 0 = p4 := by
      have hlt : idx + 4 < acc4.length := by simp [acc4, acc3, acc2, acc1]; omega
      rw [list_getD_append_left 0 hlt]
      have hl : idx + 4 = acc3.length := by simp [acc3, acc2, acc1]; omega
      rw [hl, list_getD_append_eq]; rfl
    have hidx5 : acc5.getD (idx + 5) 0 = p5 := by
      have hl : idx + 5 = acc4.length := by simp [acc4, acc3, acc2, acc1]; omega
      rw [hl, list_getD_append_eq]; rfl
    simp only [pcEvalStep, hidx4, hidx5, one_smul, neg_smul, p4, p2, p1, p3, p5, p6]
    ring
  have hacc'_eq : acc' = acc ++ [p1, p2, p3, p4, p5, p6] := by
    dsimp only [acc', chainIndPCRStepBlock, vk, vk1, pcLinesAux]
    rw [hp1_eval]
    change pcLinesAux axioms acc1 [_, _, _, _, _] = _
    rw [pcLinesAux, hp2_eval]
    change pcLinesAux axioms acc2 [_, _, _, _] = _
    rw [pcLinesAux, hp3_eval]
    change pcLinesAux axioms acc3 [_, _, _] = _
    rw [pcLinesAux, hp4_eval]
    change pcLinesAux axioms acc4 [_, _] = _
    rw [pcLinesAux, hp5_eval]
    change pcLinesAux axioms acc5 [_] = _
    rw [pcLinesAux, hp6_eval, pcLinesAux]
    simp [acc5, acc4, acc3, acc2, acc1]
  have hp1_deg : polyDeg p1 ≤ 2 := by
    refine le_trans (polyDeg_sub_le' _ 1) (max_le ?_ (by simp [polyDeg]))
    exact le_trans (polyDeg_add_le' _ _)
      (max_le (le_trans (polyDeg_X_le _) (by decide)) (le_trans (polyDeg_X_le _) (by decide)))
  have hp2_deg : polyDeg p2 ≤ 2 := by
    refine le_trans (polyDeg_mul_le' _ _) ?_
    have h1 : polyDeg p1 ≤ 1 := by
      refine le_trans (polyDeg_sub_le' _ 1) (max_le ?_ (by simp [polyDeg]))
      exact le_trans (polyDeg_add_le' _ _) (max_le (polyDeg_X_le _) (polyDeg_X_le _))
    exact Nat.add_le_add (polyDeg_X_le _) h1
  have hp3_deg : polyDeg p3 ≤ 2 :=
    le_trans (polyDeg_mul_le' _ _) (Nat.add_le_add (polyDeg_X_le _) (polyDeg_X_le _))
  have hp4_deg : polyDeg p4 ≤ 2 := le_trans (polyDeg_sub_le' _ _) (max_le hp2_deg hp3_deg)
  have hp5_deg : polyDeg p5 ≤ 2 :=
    le_trans (polyDeg_mul_le' _ _) (Nat.add_le_add (polyDeg_X_le _) (polyDeg_X_le _))
  have hp6_deg : polyDeg p6 ≤ 2 := le_trans (polyDeg_X_le _) (by decide)
  have hp1_sz : polySize p1 ≤ 3 := by
    refine le_trans (polySize_sub_le' _ 1) ?_
    exact Nat.add_le_add (le_trans (polySize_add_le' _ _)
      (Nat.add_le_add (polySize_X_le _) (polySize_X_le _))) polySize_one_le
  have hp2_sz : polySize p2 ≤ 3 := le_trans (polySize_X_mul_le _ _) hp1_sz
  have hp3_sz : polySize p3 ≤ 1 := le_trans (polySize_X_mul_le _ _) (polySize_X_le _)
  have hp4_sz : polySize p4 ≤ 2 := by
    have hp4_eq : p4 = xk1F * xkT - xk1F := by dsimp only [p4, p2, p1, p3]; ring
    rw [hp4_eq]
    exact le_trans (polySize_sub_le' _ _)
      (Nat.add_le_add (le_trans (polySize_X_mul_le _ _) (polySize_X_le _)) (polySize_X_le _))
  have hp5_sz : polySize p5 ≤ 1 := le_trans (polySize_X_mul_le _ _) (polySize_X_le _)
  have hp6_sz : polySize p6 ≤ 1 := polySize_X_le _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hacc'_eq, List.length_append]; rfl
  · rw [hacc'_eq]
    rw [show acc ++ [p1, p2, p3, p4, p5, p6] = (acc ++ [p1, p2, p3, p4, p5]) ++ [p6] by simp,
      show ((acc ++ [p1, p2, p3, p4, p5]) ++ [p6]).length - 1 =
        (acc ++ [p1, p2, p3, p4, p5]).length by simp, list_getD_append_eq]
    rfl
  · intro p hp
    rw [hacc'_eq, List.mem_append] at hp
    rcases hp with h | h
    · exact hdeg p h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [hacc'_eq, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

private theorem chainIndPCRLoop_spec (R : Type) [CommRing R] (n m : Nat) (hm : m ≤ n) :
    let axioms := pcrAxioms R (chainIndCNF n)
    let x0F : MvPolynomial (Fin (2 * (n + 1))) R :=
      MvPolynomial.X (pcrVar ⟨0, Nat.zero_lt_succ n⟩ false)
    let acc := pcLinesAux axioms [x0F] (chainIndPCRLoop R n m 0 hm)
    acc.length = 6 * m + 1 ∧
      acc.getD (acc.length - 1) 0 =
        MvPolynomial.X (pcrVar ⟨m, Nat.lt_succ_of_le hm⟩ false) ∧
      (∀ p ∈ acc, polyDeg p ≤ 2) ∧
      (acc.map polySize).sum ≤ 11 * m + 1 := by
  induction m with
  | zero =>
      intro axioms x0F acc
      have hacc : acc = [x0F] := by
        dsimp only [acc, chainIndPCRLoop, pcLinesAux]
      rw [hacc]
      refine ⟨rfl, rfl, fun p hp => ?_, ?_⟩
      · obtain rfl := List.mem_singleton.mp hp
        exact le_trans (polyDeg_X_le _) (by decide)
      · simp only [List.map_singleton, List.sum_singleton]
        exact polySize_X_le _
  | succ k ih =>
      intro axioms x0F acc
      have hk : k < n := hm
      obtain ⟨hlen, hlast, hdeg, hsum⟩ := ih (Nat.le_of_lt hm)
      set acc₀ := pcLinesAux axioms [x0F] (chainIndPCRLoop R n k 0 (Nat.le_of_lt hm))
      have hacc_eq : acc =
          pcLinesAux axioms acc₀ (chainIndPCRStepBlock R n k (acc₀.length - 1) hk) := by
        dsimp only [acc, chainIndPCRLoop]
        rw [pcLinesAux_append]
        have hidx : 0 + 6 * k = acc₀.length - 1 := by rw [hlen]; omega
        rw [hidx]
      have hne : 0 < acc₀.length := by rw [hlen]; omega
      obtain ⟨h1, h2, h3, h4⟩ := chainIndPCRStepBlock_spec R n k hk acc₀ hne hlast hdeg hsum
      rw [hacc_eq]
      exact ⟨by rw [h1, hlen]; omega, h2, h3, h4⟩

/-- Concrete `PCR_R` refutation of `chainIndCNF n` of degree `≤ 2` and linear monomial size
`≤ 11 * n + 9` over any commutative ring `R`. -/
noncomputable def chainIndPCRProof (R : Type) [CommRing R] (n : Nat) :
    PCRProof R (chainIndCNF n) where
  steps :=
    .axiomStep 0 ::
      (chainIndPCRLoop R n n 0 (Nat.le_refl n) ++
        [ .axiomStep (n + 1),
          .axiomStep (2 * n + 2),
          .lincomb 1 (6 * n) 1 (6 * n + 1),
          .lincomb 1 (6 * n + 3) (-1) (6 * n + 2) ])
  last_one := by
    let axioms := pcrAxioms R (chainIndCNF n)
    obtain ⟨hlen, hlast, _, _⟩ := chainIndPCRLoop_spec R n n (Nat.le_refl n)
    set acc₀ := pcLinesAux axioms [MvPolynomial.X (pcrVar ⟨0, Nat.zero_lt_succ n⟩ false)]
      (chainIndPCRLoop R n n 0 (Nat.le_refl n))
    have hidx : 6 * n = acc₀.length - 1 := by omega
    let vn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    have hstep0 : pcEvalStep axioms [] (.axiomStep 0) = MvPolynomial.X (pcrVar ⟨0, Nat.zero_lt_succ n⟩ false) := by
      simp only [pcEvalStep, axioms]; exact chainInd_pcrAxiom_zero R n
    have hpre : pcLinesAux axioms [MvPolynomial.X (pcrVar ⟨0, Nat.zero_lt_succ n⟩ false)]
        (chainIndPCRLoop R n n 0 (Nat.le_refl n)) = acc₀ := rfl
    have hax1 : pcEvalStep axioms acc₀ (.axiomStep (n + 1)) = MvPolynomial.X (pcrVar vn true) := by
      simp only [pcEvalStep, axioms]; exact chainInd_pcrAxiom_sink R n
    set acc₁ := acc₀ ++ [MvPolynomial.X (pcrVar vn true)]
    have hax2 : pcEvalStep axioms acc₁ (.axiomStep (2 * n + 2)) = twinBoolAx R vn := by
      simp only [pcEvalStep, axioms]
      rw [show 2 * n + 2 = n + 2 + vn.val by simp [vn]; omega]
      exact chainInd_pcrAxiom_twin R n vn
    set acc₂ := acc₁ ++ [twinBoolAx R vn]
    have hget0 : acc₂.getD (6 * n) 0 = MvPolynomial.X (pcrVar vn false) := by
      have hlt : 6 * n < acc₀.length := by omega
      rw [list_getD_append_left 0 (by simp [acc₁]; omega), list_getD_append_left 0 hlt, hidx]
      exact hlast
    have hget1 : acc₂.getD (6 * n + 1) 0 = MvPolynomial.X (pcrVar vn true) := by
      have hlt : 6 * n + 1 < acc₁.length := by simp [acc₁]; omega
      rw [list_getD_append_left 0 hlt, show 6 * n + 1 = acc₀.length by omega, list_getD_append_eq]
      rfl
    have heval3 : pcEvalStep axioms acc₂ (.lincomb 1 (6 * n) 1 (6 * n + 1)) =
        MvPolynomial.X (pcrVar vn false) + MvPolynomial.X (pcrVar vn true) := by
      simp only [pcEvalStep, hget0, hget1, one_smul]
    set acc₃ := acc₂ ++ [MvPolynomial.X (pcrVar vn false) + MvPolynomial.X (pcrVar vn true)]
    have hget2 : acc₃.getD (6 * n + 2) 0 = twinBoolAx R vn := by
      have hlt : 6 * n + 2 < acc₂.length := by simp [acc₂, acc₁]; omega
      rw [list_getD_append_left 0 hlt, show 6 * n + 2 = acc₁.length by simp [acc₁]; omega,
        list_getD_append_eq]
      rfl
    have hget3 : acc₃.getD (6 * n + 3) 0 =
        MvPolynomial.X (pcrVar vn false) + MvPolynomial.X (pcrVar vn true) := by
      rw [show 6 * n + 3 = acc₂.length by simp [acc₂, acc₁]; omega, list_getD_append_eq]
      rfl
    have heval4 : pcEvalStep axioms acc₃ (.lincomb 1 (6 * n + 3) (-1) (6 * n + 2)) =
        (1 : MvPolynomial (Fin (2 * (n + 1))) R) := by
      simp only [pcEvalStep, hget3, hget2, one_smul, neg_smul, twinBoolAx]
      ring
    change (pcLinesAux axioms [] (.axiomStep 0 ::
      (chainIndPCRLoop R n n 0 (Nat.le_refl n) ++
        [ .axiomStep (n + 1), .axiomStep (2 * n + 2),
          .lincomb 1 (6 * n) 1 (6 * n + 1),
          .lincomb 1 (6 * n + 3) (-1) (6 * n + 2) ]))).getLast? = some 1
    rw [pcLinesAux, hstep0, List.nil_append]
    rw [pcLinesAux_append, hpre, pcLinesAux, hax1]
    change (pcLinesAux axioms acc₁
      [ .axiomStep (2 * n + 2),
        .lincomb 1 (6 * n) 1 (6 * n + 1),
        .lincomb 1 (6 * n + 3) (-1) (6 * n + 2) ]).getLast? = some 1
    rw [pcLinesAux, hax2]
    change (pcLinesAux axioms acc₂
      [ .lincomb 1 (6 * n) 1 (6 * n + 1),
        .lincomb 1 (6 * n + 3) (-1) (6 * n + 2) ]).getLast? = some 1
    rw [pcLinesAux, heval3]
    change (pcLinesAux axioms acc₃ [ .lincomb 1 (6 * n + 3) (-1) (6 * n + 2) ]).getLast? = some 1
    rw [pcLinesAux, heval4, pcLinesAux]
    simp [acc₃, acc₂, acc₁]

/-- **Buss–Pitassi (1998): Constant-Degree (`≤ 2`), Linear-Size `PCR_F` Refutation of
`chainIndCNF`:** Over every commutative ring `R` (in particular every field `F`), `chainIndCNF n`
admits a `PCR` refutation of degree at most `2` and monomial size at most `11 * n + 9`. -/
theorem chainInd_pcr_deg2_linear_size (R : Type) [CommRing R] (n : Nat) :
    ∃ π : PCRProof R (chainIndCNF n),
      π.deg ≤ 2 ∧ π.size ≤ 11 * n + 9 := by
  let π := chainIndPCRProof R n
  let axioms := pcrAxioms R (chainIndCNF n)
  let vn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  obtain ⟨hlen, hlast, hdeg, hsum⟩ := chainIndPCRLoop_spec R n n (Nat.le_refl n)
  set acc₀ := pcLinesAux axioms [MvPolynomial.X (pcrVar ⟨0, Nat.zero_lt_succ n⟩ false)]
    (chainIndPCRLoop R n n 0 (Nat.le_refl n))
  have hstep0 : pcEvalStep axioms [] (.axiomStep 0) =
      MvPolynomial.X (pcrVar ⟨0, Nat.zero_lt_succ n⟩ false) := by
    simp only [pcEvalStep, axioms]; exact chainInd_pcrAxiom_zero R n
  have hpre : pcLinesAux axioms [MvPolynomial.X (pcrVar ⟨0, Nat.zero_lt_succ n⟩ false)]
      (chainIndPCRLoop R n n 0 (Nat.le_refl n)) = acc₀ := rfl
  have hidx : 6 * n = acc₀.length - 1 := by omega
  have hax1 : pcEvalStep axioms acc₀ (.axiomStep (n + 1)) = MvPolynomial.X (pcrVar vn true) := by
    simp only [pcEvalStep, axioms]; exact chainInd_pcrAxiom_sink R n
  set acc₁ := acc₀ ++ [MvPolynomial.X (pcrVar vn true)]
  have hax2 : pcEvalStep axioms acc₁ (.axiomStep (2 * n + 2)) = twinBoolAx R vn := by
    simp only [pcEvalStep, axioms]
    rw [show 2 * n + 2 = n + 2 + vn.val by simp [vn]; omega]
    exact chainInd_pcrAxiom_twin R n vn
  set acc₂ := acc₁ ++ [twinBoolAx R vn]
  have hget0 : acc₂.getD (6 * n) 0 = MvPolynomial.X (pcrVar vn false) := by
    have hlt : 6 * n < acc₀.length := by omega
    rw [list_getD_append_left 0 (by simp [acc₁]; omega), list_getD_append_left 0 hlt, hidx]
    exact hlast
  have hget1 : acc₂.getD (6 * n + 1) 0 = MvPolynomial.X (pcrVar vn true) := by
    have hlt : 6 * n + 1 < acc₁.length := by simp [acc₁]; omega
    rw [list_getD_append_left 0 hlt, show 6 * n + 1 = acc₀.length by omega, list_getD_append_eq]
    rfl
  have heval3 : pcEvalStep axioms acc₂ (.lincomb 1 (6 * n) 1 (6 * n + 1)) =
      MvPolynomial.X (pcrVar vn false) + MvPolynomial.X (pcrVar vn true) := by
    simp only [pcEvalStep, hget0, hget1, one_smul]
  set acc₃ := acc₂ ++ [MvPolynomial.X (pcrVar vn false) + MvPolynomial.X (pcrVar vn true)]
  have hget2 : acc₃.getD (6 * n + 2) 0 = twinBoolAx R vn := by
    have hlt : 6 * n + 2 < acc₂.length := by simp [acc₂, acc₁]; omega
    rw [list_getD_append_left 0 hlt, show 6 * n + 2 = acc₁.length by simp [acc₁]; omega,
      list_getD_append_eq]
    rfl
  have hget3 : acc₃.getD (6 * n + 3) 0 =
      MvPolynomial.X (pcrVar vn false) + MvPolynomial.X (pcrVar vn true) := by
    rw [show 6 * n + 3 = acc₂.length by simp [acc₂, acc₁]; omega, list_getD_append_eq]
    rfl
  have heval4 : pcEvalStep axioms acc₃ (.lincomb 1 (6 * n + 3) (-1) (6 * n + 2)) =
      (1 : MvPolynomial (Fin (2 * (n + 1))) R) := by
    simp only [pcEvalStep, hget3, hget2, one_smul, neg_smul, twinBoolAx]
    ring
  have hlines : pcLines axioms π.steps =
      acc₀ ++ [ MvPolynomial.X (pcrVar vn true), twinBoolAx R vn,
        MvPolynomial.X (pcrVar vn false) + MvPolynomial.X (pcrVar vn true), 1 ] := by
    dsimp only [pcLines, π, chainIndPCRProof]
    rw [pcLinesAux, hstep0, List.nil_append, pcLinesAux_append, hpre, pcLinesAux, hax1]
    change pcLinesAux axioms acc₁
      [ .axiomStep (2 * n + 2),
        .lincomb 1 (6 * n) 1 (6 * n + 1),
        .lincomb 1 (6 * n + 3) (-1) (6 * n + 2) ] = _
    rw [pcLinesAux, hax2]
    change pcLinesAux axioms acc₂
      [ .lincomb 1 (6 * n) 1 (6 * n + 1),
        .lincomb 1 (6 * n + 3) (-1) (6 * n + 2) ] = _
    rw [pcLinesAux, heval3]
    change pcLinesAux axioms acc₃ [ .lincomb 1 (6 * n + 3) (-1) (6 * n + 2) ] = _
    rw [pcLinesAux, heval4, pcLinesAux]
    simp [acc₃, acc₂, acc₁]
  have htw_deg : polyDeg (twinBoolAx R vn) ≤ 2 := by
    refine le_trans (polyDeg_sub_le' _ 1) (max_le ?_ (by simp [polyDeg]))
    exact le_trans (polyDeg_add_le' _ _)
      (max_le (le_trans (polyDeg_X_le _) (by decide)) (le_trans (polyDeg_X_le _) (by decide)))
  have htw_sz : polySize (twinBoolAx R vn) ≤ 3 := by
    refine le_trans (polySize_sub_le' _ 1) ?_
    exact Nat.add_le_add (le_trans (polySize_add_le' _ _)
      (Nat.add_le_add (polySize_X_le _) (polySize_X_le _))) polySize_one_le
  have hsum_deg :
      polyDeg (MvPolynomial.X (R := R) (pcrVar vn false) +
        MvPolynomial.X (R := R) (pcrVar vn true)) ≤ 2 :=
    le_trans (polyDeg_add_le' _ _)
      (max_le (le_trans (polyDeg_X_le _) (by decide)) (le_trans (polyDeg_X_le _) (by decide)))
  have hsum_sz :
      polySize (MvPolynomial.X (R := R) (pcrVar vn false) +
        MvPolynomial.X (R := R) (pcrVar vn true)) ≤ 2 :=
    le_trans (polySize_add_le' _ _) (Nat.add_le_add (polySize_X_le _) (polySize_X_le _))
  refine ⟨π, ?_, ?_⟩
  · dsimp only [PCProof.deg]
    rw [hlines]
    suffices hfold : ∀ (ls : List (MvPolynomial (Fin (2 * (n + 1))) R)) (init : Nat),
        init ≤ 2 → (∀ p ∈ ls, polyDeg p ≤ 2) → (ls.map polyDeg).foldl max init ≤ 2 by
      refine hfold _ 0 (Nat.zero_le 2) fun p hp => ?_
      rcases List.mem_append.mp hp with h | h
      · exact hdeg p h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl
        · exact le_trans (polyDeg_X_le _) (by decide)
        · exact htw_deg
        · exact hsum_deg
        · simp [polyDeg]
    intro ls
    induction ls with
    | nil => intro init hi _; exact hi
    | cons x xs ih =>
        intro init hi hxs
        exact ih (max init (polyDeg x)) (max_le hi (hxs x List.mem_cons_self))
          fun y hy => hxs y (List.mem_cons_of_mem _ hy)
  · dsimp only [PCProof.size]
    rw [hlines, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hx := polySize_X_le (R := R) (pcrVar vn true)
    have h1 := polySize_one_le (R := R) (m := 2 * (n + 1))
    omega

/-! ## Section 4: Static `AlgNS_F` Logarithmic-Degree Divide-and-Conquer Upper Bound -/

/-- Recursive midpoint bisection producing Nullstellensatz cofactors over `Fin n` for the
telescoping induction steps `X i * (1 - X (i + 1))` realizing `X a * (1 - X (a + len))`. -/
noncomputable def chainIndBisect (R : Type) [CommRing R] (n a len : Nat) :
    Fin n → MvPolynomial (Fin (n + 1)) R :=
  if h2 : 2 ≤ len then
    let lenL := len / 2
    let lenR := len - len / 2
    let cL := chainIndBisect R n a lenL
    let cR := chainIndBisect R n (a + lenL) lenR
    fun i =>
      if i.val < a + lenL then
        if hbd : a + len ≤ n then
          (1 - MvPolynomial.X ⟨a + len, Nat.lt_succ_of_le hbd⟩) * cL i
        else 0
      else
        if ha : a ≤ n then
          MvPolynomial.X ⟨a, Nat.lt_succ_of_le ha⟩ * cR i
        else 0
  else if len = 1 then
    fun i => if i.val = a then 1 else 0
  else
    fun _ => 0
termination_by len
decreasing_by
  · exact Nat.div_lt_self (by omega) (by decide)
  · omega

private theorem nat_clog_two_split {len : Nat} (h2 : 2 ≤ len) :
    Nat.clog 2 (len / 2) + 1 ≤ Nat.clog 2 len ∧
      Nat.clog 2 (len - len / 2) + 1 = Nat.clog 2 len := by
  have h1 : 1 < len := by omega
  have hrec := Nat.clog_of_one_lt (by decide : 1 < 2) h1
  rw [show (len + 2 - 1) / 2 = (len + 1) / 2 by omega] at hrec
  have hsub : len - len / 2 = (len + 1) / 2 := by omega
  rw [hsub, hrec]
  refine ⟨Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1, rfl⟩

private theorem chainIndBisect_spec (R : Type) [CommRing R] (n a len : Nat)
    (h1 : 1 ≤ len) (hb : a + len ≤ n) :
    let c := chainIndBisect R n a len
    (∀ i : Fin n, i.val < a ∨ a + len ≤ i.val → c i = 0) ∧
    (∑ i : Fin n, c i * chainIndStepPoly R n i.val i.isLt) =
      MvPolynomial.X ⟨a, Nat.lt_succ_of_le (by omega)⟩ *
        (1 - MvPolynomial.X ⟨a + len, Nat.lt_succ_of_le hb⟩) ∧
    (∀ i : Fin n, polyDeg (c i) ≤ Nat.clog 2 len) ∧
    (∀ i : Fin n, polySize (c i) ≤ 2 ^ Nat.clog 2 len) := by
  induction len using Nat.strong_induction_on generalizing a with
  | h len ih =>
      intro c
      by_cases h2 : 2 ≤ len
      · set lenL := len / 2
        set lenR := len - len / 2
        have h1L : 1 ≤ lenL := by omega
        have h1R : 1 ≤ lenR := by omega
        have hltL : lenL < len := Nat.div_lt_self (by omega) (by decide)
        have hltR : lenR < len := by omega
        have hbL : a + lenL ≤ n := by omega
        have hbR : a + lenL + lenR ≤ n := by rw [show a + lenL + lenR = a + len by omega]; exact hb
        obtain ⟨hzL, hsumL, hdegL, hszL⟩ := ih lenL hltL a h1L hbL
        obtain ⟨hzR, hsumR, hdegR, hszR⟩ := ih lenR hltR (a + lenL) h1R hbR
        set cL := chainIndBisect R n a lenL
        set cR := chainIndBisect R n (a + lenL) lenR
        have hc_eq : ∀ i : Fin n, c i =
            if i.val < a + lenL then
              (1 - MvPolynomial.X ⟨a + len, Nat.lt_succ_of_le hb⟩) * cL i
            else
              MvPolynomial.X ⟨a, Nat.lt_succ_of_le (by omega)⟩ * cR i := by
          intro i
          dsimp only [c]
          rw [chainIndBisect]
          simp only [h2, ↓reduceDIte, hb, show a ≤ n by omega, lenL, lenR, cL, cR]
        have hcomb : ∀ i : Fin n, c i =
            (1 - MvPolynomial.X ⟨a + len, Nat.lt_succ_of_le hb⟩) * cL i +
              MvPolynomial.X ⟨a, Nat.lt_succ_of_le (by omega)⟩ * cR i := by
          intro i
          rw [hc_eq i]
          by_cases hlt : i.val < a + lenL
          · simp only [hlt, ↓reduceIte, hzR i (Or.inl hlt), mul_zero, add_zero]
          · simp only [hlt, ↓reduceIte, hzL i (Or.inr (Nat.le_of_not_lt hlt)), mul_zero, zero_add]
        obtain ⟨hclL, hclR⟩ := nat_clog_two_split h2
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i hi
          rw [hc_eq i]
          rcases hi with hlt | hge
          · have hltm : i.val < a + lenL := by omega
            simp only [hltm, ↓reduceIte, hzL i (Or.inl hlt), mul_zero]
          · have hgem : ¬ i.val < a + lenL := by omega
            simp only [hgem, ↓reduceIte, hzR i (Or.inr (by omega)), mul_zero]
        · let xa : Fin (n + 1) := ⟨a, Nat.lt_succ_of_le (by omega)⟩
          let xm : Fin (n + 1) := ⟨a + lenL, Nat.lt_succ_of_le hbL⟩
          let xb : Fin (n + 1) := ⟨a + len, Nat.lt_succ_of_le hb⟩
          have hsumL' : (∑ i : Fin n, cL i * chainIndStepPoly R n i.val i.isLt) =
              MvPolynomial.X xa * (1 - MvPolynomial.X xm) := hsumL
          have hsumR' : (∑ i : Fin n, cR i * chainIndStepPoly R n i.val i.isLt) =
              MvPolynomial.X xm * (1 - MvPolynomial.X xb) := by
            simpa [xm, xb, show (⟨a + lenL + lenR, Nat.lt_succ_of_le hbR⟩ : Fin (n + 1)) = xb from
              Fin.ext (by dsimp only [xb]; omega)] using hsumR
          calc
            ∑ i : Fin n, c i * chainIndStepPoly R n i.val i.isLt
              = ∑ i : Fin n,
                  ((1 - MvPolynomial.X xb) * (cL i * chainIndStepPoly R n i.val i.isLt) +
                    MvPolynomial.X xa * (cR i * chainIndStepPoly R n i.val i.isLt)) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [hcomb i]
                  have hxb : (⟨a + len, Nat.lt_succ_of_le hb⟩ : Fin (n + 1)) = xb := rfl
                  have hxa : (⟨a, Nat.lt_succ_of_le (by omega)⟩ : Fin (n + 1)) = xa := rfl
                  ring
            _ = (1 - MvPolynomial.X xb) *
                    (∑ i : Fin n, cL i * chainIndStepPoly R n i.val i.isLt) +
                  MvPolynomial.X xa *
                    (∑ i : Fin n, cR i * chainIndStepPoly R n i.val i.isLt) := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ = (1 - MvPolynomial.X xb) * (MvPolynomial.X xa * (1 - MvPolynomial.X xm)) +
                  MvPolynomial.X xa * (MvPolynomial.X xm * (1 - MvPolynomial.X xb)) := by
                  rw [hsumL', hsumR']
            _ = MvPolynomial.X xa * (1 - MvPolynomial.X xb) := by ring
        · intro i
          rw [hc_eq i]
          split_ifs with hlt
          · refine le_trans (polyDeg_mul_le' _ _) ?_
            have hdL : polyDeg (cL i) ≤ Nat.clog 2 lenL := hdegL i
            dsimp only [lenL] at hdL
            exact le_trans (Nat.add_le_add (polyDeg_one_sub_X_le
              (⟨a + len, Nat.lt_succ_of_le hb⟩ : Fin (n + 1))) hdL) (by omega)
          · refine le_trans (polyDeg_mul_le' _ _) ?_
            have hdR : polyDeg (cR i) ≤ Nat.clog 2 lenR := hdegR i
            dsimp only [lenR] at hdR
            exact le_trans (Nat.add_le_add (polyDeg_X_le
              (⟨a, Nat.lt_succ_of_le (by omega)⟩ : Fin (n + 1))) hdR) (by omega)
        · intro i
          rw [hc_eq i]
          split_ifs with hlt
          · have hsL : polySize (cL i) ≤ 2 ^ Nat.clog 2 lenL := hszL i
            dsimp only [lenL] at hsL
            have hmul := le_trans (polySize_one_sub_X_mul_le
              (⟨a + len, Nat.lt_succ_of_le hb⟩ : Fin (n + 1)) (cL i))
              (Nat.mul_le_mul_left 2 hsL)
            have hpow : 2 * 2 ^ Nat.clog 2 (len / 2) ≤ 2 ^ Nat.clog 2 len := by
              rw [← Nat.pow_succ']
              exact Nat.pow_le_pow_right (by decide) hclL
            exact le_trans hmul hpow
          · have hsR : polySize (cR i) ≤ 2 ^ Nat.clog 2 lenR := hszR i
            dsimp only [lenR] at hsR
            have hmul := le_trans (polySize_X_mul_le
              (⟨a, Nat.lt_succ_of_le (by omega)⟩ : Fin (n + 1)) (cR i)) hsR
            have hpow : 2 ^ Nat.clog 2 (len - len / 2) ≤ 2 ^ Nat.clog 2 len :=
              Nat.pow_le_pow_right (by decide) (by omega)
            exact le_trans hmul hpow
      · have hlen1 : len = 1 := by omega
        subst hlen1
        have hc_eq : ∀ i : Fin n, c i = if i.val = a then 1 else 0 := by
          intro i
          dsimp only [c]
          rw [chainIndBisect]
          simp
        have ha_lt : a < n := by omega
        let ia : Fin n := ⟨a, ha_lt⟩
        have hclog : Nat.clog 2 1 = 0 := by decide
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i hi
          rw [hc_eq i]
          have hne : i.val ≠ a := by omega
          simp [hne]
        · rw [Finset.sum_eq_single ia]
          · rw [hc_eq ia]
            simp [ia, chainIndStepPoly]
          · intro i _ hne
            rw [hc_eq i]
            have hne' : i.val ≠ a := fun h => hne (Fin.ext h)
            simp [hne']
          · intro hnot; exact absurd (Finset.mem_univ ia) hnot
        · intro i
          rw [hc_eq i, hclog]
          split_ifs <;> simp [polyDeg]
        · intro i
          rw [hc_eq i, hclog, Nat.pow_zero]
          split_ifs
          · exact polySize_one_le
          · simp [polySize]

private theorem two_pow_clog_two_le {n : Nat} (hn : 1 ≤ n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  by_cases h1 : n = 1
  · subst h1; decide
  · have hgt : 1 < n := by omega
    have hclog_pos : 0 < Nat.clog 2 n := by
      rw [Nat.clog_of_one_lt (by decide : 1 < 2) hgt]
      omega
    have hlt := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hgt
    rw [Nat.pred_eq_sub_one] at hlt
    rw [show 2 ^ Nat.clog 2 n = 2 ^ (Nat.clog 2 n - 1 + 1) by congr 1; omega, Nat.pow_succ']
    omega

private theorem algNSRefutation_deg_le_of_bool_zero {R : Type} [CommRing R] {m D : Nat}
    {axioms : List (MvPolynomial (Fin m) R)} (π : AlgNSRefutation R axioms)
    (hbool : ∀ i, π.boolPolys i = 0)
    (hax : ∀ j : Fin axioms.length,
      polyDeg (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) + polyDeg axioms[j.val] ≤ D) :
    π.deg ≤ D := by
  dsimp only [AlgNSRefutation.deg]
  refine max_le (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun i _ => ?_)
  · split_ifs
    · exact Nat.zero_le _
    · exact hax j
  · simp only [hbool i, ↓reduceIte]
    exact Nat.zero_le _

private noncomputable def chainIndAlgNSRefutationZero (R : Type) [CommRing R] :
    AlgNSRefutation R ((chainIndCNF 0).map (clausePoly R)) where
  axPolys := [1, 1]
  axLen := by simp [chainIndCNF]
  boolPolys := fun _ => 0
  sum_eq_one := by
    let axioms := (chainIndCNF 0).map (clausePoly R)
    let ones : List (MvPolynomial (Fin 1) R) := [1, 1]
    have hlen : axioms.length = 2 := by
      dsimp only [axioms]; rw [List.length_map, chainIndCNF_length]
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    change (∑ j : Fin axioms.length, ones[j.val] * axioms[j.val]) = 1
    let e := finCongr hlen
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_two]
    have he0 : (e.symm 0).val = 0 := rfl
    have he1 : (e.symm 1).val = 1 := rfl
    have h0 : axioms[0]'(by rw [hlen]; omega) = chainIndSourcePoly R 0 := by
      simp [axioms, chainIndCNF, clausePoly_chainIndSource]
    have h1 : axioms[1]'(by rw [hlen]; omega) = chainIndSinkPoly R 0 := by
      simp [axioms, chainIndCNF, clausePoly_chainIndSink]
    simp only [ones, he0, he1, List.getElem_cons_zero, List.getElem_cons_succ, h0, h1,
      chainIndSourcePoly, chainIndSinkPoly]
    ring

private theorem list_cons_append_singleton_at {α : Type} (x y : α) (xs : List α)
    {k : Nat} (hk : k = xs.length + 1) :
    let zs := x :: (xs ++ [y])
    zs[k]'(by simp [zs, hk]) = y := by
  subst hk; simp

private noncomputable def chainIndAlgNSRefutationPos (R : Type) [CommRing R]
    (n : Nat) (h1 : 1 ≤ n) :
    AlgNSRefutation R ((chainIndCNF n).map (clausePoly R)) :=
  let c := chainIndBisect R n 0 n
  let xn : MvPolynomial (Fin (n + 1)) R := MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩
  let axP : List (MvPolynomial (Fin (n + 1)) R) :=
    (1 - xn) :: ((List.finRange n).map c ++ [1])
  { axPolys := axP
    axLen := by simp [axP, chainIndCNF]
    boolPolys := fun _ => 0
    sum_eq_one := by
      obtain ⟨_, hsum, _, _⟩ := chainIndBisect_spec R n 0 n h1 (by omega)
      have hbool : (∑ i : Fin (n + 1), (0 : MvPolynomial (Fin (n + 1)) R) *
          (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 0 := by simp
      rw [hbool, add_zero]
      let axioms := (chainIndCNF n).map (clausePoly R)
      have hlen_ax : axioms.length = n + 2 := by
        dsimp only [axioms]; rw [List.length_map, chainIndCNF_length]
      have heq_sum : (∑ j : Fin axioms.length,
          (axP[j.val]'(by have := j.isLt; simp [axP, axioms, chainIndCNF] at *; omega)) *
            axioms[j.val]) =
          ∑ j : Fin (n + 2),
            (axP[j.val]'(by have := j.isLt; simp [axP]; omega)) * axioms.getD j.val 0 := by
        let e := finCongr hlen_ax
        rw [← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hej : (e.symm j).val = j.val := rfl
        have hget : axioms[(e.symm j).val] = axioms.getD j.val 0 := by
          simp only [List.getD_eq_getElem?_getD, hej,
            List.getElem?_eq_getElem (by rw [hlen_ax]; exact j.isLt), Option.getD_some]
        have haxp : axP[(e.symm j).val]'(by
              have := (e.symm j).isLt; simp [axP, axioms, chainIndCNF] at *; omega) =
            axP[j.val]'(by have := j.isLt; simp [axP]; omega) := by
          congr 1
        rw [haxp, hget]
      rw [heq_sum, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have h0_c : axP[0]'(by simp [axP]) = 1 - xn := rfl
      have h0_a : axioms.getD 0 0 = chainIndSourcePoly R n := chainInd_axiom_zero R n
      have hlast_c : axP[n + 1]'(by simp [axP]) = 1 :=
        list_cons_append_singleton_at (1 - xn) 1 _ (by rw [List.length_map, List.length_finRange])
      have hlast_a : axioms.getD (n + 1) 0 = chainIndSinkPoly R n := chainInd_axiom_sink R n
      have hmid : (∑ i : Fin n,
          (axP[i.val + 1]'(by simp [axP])) * axioms.getD (i.val + 1) 0) =
          ∑ i : Fin n, c i * chainIndStepPoly R n i.val i.isLt := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hci : axP[i.val + 1]'(by simp [axP]) = c i := by
          have hlen_m : i.val < ((List.finRange n).map c).length := by
            rw [List.length_map, List.length_finRange]; exact i.isLt
          dsimp only [axP]
          rw [List.getElem_cons_succ, List.getElem_append_left hlen_m,
            List.getElem_map, List.getElem_finRange]
          exact congrArg c (Fin.ext rfl)
        rw [hci, chainInd_axiom_step R n i.val i.isLt]
      have hxb : (⟨0 + n, Nat.lt_succ_of_le (by omega)⟩ : Fin (n + 1)) =
          ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (Nat.zero_add n)
      simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
      rw [h0_c, h0_a, hlast_c, hlast_a, hmid, hsum, hxb]
      dsimp only [chainIndSourcePoly, chainIndSinkPoly, xn]
      ring }

/-- Concrete static Nullstellensatz (`AlgNS_R`) refutation of `chainIndCNF n` of logarithmic
degree `≤ Nat.clog 2 n + 2` and quadratic monomial size `≤ 4 * n ^ 2 + 7` over any commutative
ring `R`. -/
noncomputable def chainIndAlgNSRefutation (R : Type) [CommRing R] (n : Nat) :
    AlgNSRefutation R ((chainIndCNF n).map (clausePoly R)) :=
  if hn : n = 0 then
    hn ▸ chainIndAlgNSRefutationZero R
  else
    chainIndAlgNSRefutationPos R n (Nat.pos_of_ne_zero hn)

/-- **Buss–Pitassi (1998): Static `AlgNS_F` Logarithmic-Degree Upper Bound (`chainIndCNF`):**
Over every commutative ring `R` (hence every field `F`), `chainIndCNF n` admits an `AlgNS`
refutation of total degree at most `Nat.clog 2 n + 2` and explicit monomial size at most
`4 * n ^ 2 + 7` (polynomial, hence quasi-polynomial). -/
theorem buss_pitassi_chainInd_ns_log_degree_ub (R : Type) [CommRing R] (n : Nat) :
    ∃ π : AlgNSRefutation R ((chainIndCNF n).map (clausePoly R)),
      π.deg ≤ Nat.clog 2 n + 2 ∧ π.size ≤ 4 * n ^ 2 + 7 := by
  by_cases hn : n = 0
  · subst hn
    let π := chainIndAlgNSRefutationZero R
    let axioms := (chainIndCNF 0).map (clausePoly R)
    let ones : List (MvPolynomial (Fin 1) R) := [1, 1]
    have hlen : axioms.length = 2 := by
      dsimp only [axioms]; rw [List.length_map, chainIndCNF_length]
    have h0 : axioms[0]'(by omega) = chainIndSourcePoly R 0 := by
      simp [axioms, chainIndCNF, clausePoly_chainIndSource]
    have h1 : axioms[1]'(by omega) = chainIndSinkPoly R 0 := by
      simp [axioms, chainIndCNF, clausePoly_chainIndSink]
    refine ⟨π, ?_, ?_⟩
    · refine algNSRefutation_deg_le_of_bool_zero π (fun _ => rfl) fun j => ?_
      have hj : j.val < 2 := by simpa [axioms, chainIndCNF] using j.isLt
      have heq_a : axioms[j.val] = axioms.getD j.val 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
        rfl
      have hax : polyDeg axioms[j.val] ≤ 2 := by
        rcases Nat.eq_zero_or_pos j.val with hj0 | hjp
        · rw [heq_a, hj0, chainInd_axiom_zero]
          exact le_trans (polyDeg_one_sub_X_le _) (by decide)
        · have hj1 : j.val = 1 := by omega
          rw [heq_a, hj1, chainInd_axiom_sink]
          exact le_trans (polyDeg_X_le _) (by decide)
      have hco : polyDeg (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) = 0 := by
        have hp1 : π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt) = 1 := by
          dsimp only [π, chainIndAlgNSRefutationZero]
          rcases Nat.eq_zero_or_pos j.val with hj0 | hjp
          · simp [hj0]
          · have hj1 : j.val = 1 := by omega
            simp [hj1]
        rw [hp1]
        simp [polyDeg]
      dsimp only [axioms] at hax
      omega
    · have hps0 : polySize (0 : MvPolynomial (Fin 1) R) = 0 := by simp [polySize]
      dsimp only [AlgNSRefutation.size]
      have hbool : (∑ i : Fin 1, polySize (π.boolPolys i) * 2) = 0 := by
        have hbz : ∀ i : Fin 1, π.boolPolys i = 0 := fun _ => rfl
        simp [hbz, hps0]
      rw [hbool, add_zero]
      let e := finCongr hlen
      rw [← Equiv.sum_comp e.symm, Fin.sum_univ_two]
      have hs0 := polySize_one_sub_X_le (R := R) (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1)
      have hs1 := polySize_X_le (R := R) (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1)
      have ho := polySize_one_le (R := R) (m := 1)
      have ht0 : polySize (π.axPolys[(e.symm 0).val]'(by rw [π.axLen]; exact (e.symm 0).isLt)) *
          polySize axioms[(e.symm 0).val] ≤ 2 := by
        have hp : π.axPolys[(e.symm 0).val]'(by rw [π.axLen]; exact (e.symm 0).isLt) = 1 := rfl
        have ha : axioms[(e.symm 0).val] =
            1 - MvPolynomial.X (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1) := by
          simpa [e, finCongr, chainIndSourcePoly] using h0
        rw [hp, ha]
        exact le_trans (Nat.mul_le_mul ho hs0) (by decide)
      have ht1 : polySize (π.axPolys[(e.symm 1).val]'(by rw [π.axLen]; exact (e.symm 1).isLt)) *
          polySize axioms[(e.symm 1).val] ≤ 1 := by
        have hp : π.axPolys[(e.symm 1).val]'(by rw [π.axLen]; exact (e.symm 1).isLt) = 1 := rfl
        have ha : axioms[(e.symm 1).val] =
            MvPolynomial.X (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1) := by
          simpa [e, finCongr, chainIndSinkPoly] using h1
        rw [hp, ha]
        exact le_trans (Nat.mul_le_mul ho hs1) (by decide)
      have hterm0 : (e.symm 0).val = 0 := rfl
      have hterm1 : (e.symm 1).val = 1 := rfl
      dsimp only [axioms] at ht0 ht1 ⊢
      omega
  · have h1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    obtain ⟨_, _, hdeg_c, hsz_c⟩ := chainIndBisect_spec R n 0 n h1 (by omega)
    have hpow_bd := two_pow_clog_two_le h1
    let π := chainIndAlgNSRefutationPos R n h1
    let c := chainIndBisect R n 0 n
    let xn : MvPolynomial (Fin (n + 1)) R := MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩
    let axP : List (MvPolynomial (Fin (n + 1)) R) :=
      (1 - xn) :: ((List.finRange n).map c ++ [1])
    let axioms := (chainIndCNF n).map (clausePoly R)
    have hlen : axioms.length = n + 2 := by
      dsimp only [axioms]; rw [List.length_map, chainIndCNF_length]
    refine ⟨π, ?_, ?_⟩
    · refine algNSRefutation_deg_le_of_bool_zero π (fun _ => rfl) fun j => ?_
      have hj : j.val < n + 2 := by rw [← hlen]; exact j.isLt
      have heq_a : axioms[j.val] = axioms.getD j.val 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
      have hax_eq : π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt) =
          axP[j.val]'(by simp [axP]; omega) := rfl
      rw [hax_eq]
      rcases Nat.eq_zero_or_pos j.val with hj0 | hjp
      · have hc0 : polyDeg (axP[j.val]'(by simp [axP]; omega)) ≤ 1 := by
          simp only [hj0, axP, List.getElem_cons_zero]
          exact polyDeg_one_sub_X_le _
        have ha0 : polyDeg axioms[j.val] ≤ 1 := by
          rw [heq_a, hj0, chainInd_axiom_zero]
          exact polyDeg_one_sub_X_le _
        dsimp only [axioms] at ha0
        omega
      · by_cases hjn : j.val = n + 1
        · have hcn : polyDeg (axP[j.val]'(by simp [axP]; omega)) = 0 := by
            have hc1 : axP[j.val]'(by simp [axP]; omega) = 1 :=
              list_cons_append_singleton_at (1 - xn) 1 _
                (by
                  have hlen_m : ((List.finRange n).map c).length = n := by
                    rw [List.length_map, List.length_finRange]
                  omega)
            rw [hc1]
            simp [polyDeg]
          have han : polyDeg axioms[j.val] ≤ 1 := by
            rw [heq_a, hjn, chainInd_axiom_sink]
            exact polyDeg_X_le _
          dsimp only [axioms] at han
          omega
        · set idx := j.val - 1
          have hidx_lt : idx < n := by omega
          have hjs : j.val = idx + 1 := by omega
          have hci : polyDeg (axP[j.val]'(by simp [axP]; omega)) ≤ Nat.clog 2 n := by
            have hlen_m : idx < ((List.finRange n).map c).length := by
              rw [List.length_map, List.length_finRange]; exact hidx_lt
            have hce : axP[j.val]'(by simp [axP]; omega) = c ⟨idx, hidx_lt⟩ := by
              simp only [hjs, axP, List.getElem_cons_succ]
              rw [List.getElem_append_left hlen_m, List.getElem_map, List.getElem_finRange]
              exact congrArg c (Fin.ext rfl)
            rw [hce]
            exact hdeg_c ⟨idx, hidx_lt⟩
          have hai : polyDeg axioms[j.val] ≤ 2 := by
            rw [heq_a, hjs, chainInd_axiom_step R n idx hidx_lt]
            exact le_trans (polyDeg_mul_le' _ _)
              (Nat.add_le_add (polyDeg_X_le _) (polyDeg_one_sub_X_le _))
          dsimp only [axioms] at hai
          omega
    · have hps0 : polySize (0 : MvPolynomial (Fin (n + 1)) R) = 0 := by simp [polySize]
      dsimp only [AlgNSRefutation.size]
      have hbool : (∑ i : Fin (n + 1), polySize (π.boolPolys i) * 2) = 0 := by
        have hbz : ∀ i : Fin (n + 1), π.boolPolys i = 0 := fun _ => rfl
        simp [hbz, hps0]
      rw [hbool, add_zero]
      have hterm : ∀ j : Fin axioms.length,
          polySize (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * polySize axioms[j.val] ≤
            if j.val = 0 then 4 else if j.val = n + 1 then 1 else 4 * n := fun j => by
        have hj : j.val < n + 2 := by rw [← hlen]; exact j.isLt
        have heq_a : axioms[j.val] = axioms.getD j.val 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
        have hax_eq : π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt) =
            axP[j.val]'(by simp [axP]; omega) := rfl
        rw [hax_eq]
        rcases Nat.eq_zero_or_pos j.val with hj0 | hjp
        · rw [ite_eq_left_iff.mpr fun h => absurd hj0 h]
          have hc : axP[j.val]'(by simp [axP]; omega) = 1 - xn := by
            simp [hj0, axP]
          have ha : axioms[j.val] = chainIndSourcePoly R n := by
            rw [heq_a, hj0, chainInd_axiom_zero]
          dsimp only [axioms] at ha
          rw [hc, ha]
          exact Nat.mul_le_mul (polySize_one_sub_X_le _) (polySize_one_sub_X_le _)
        · have hjne : j.val ≠ 0 := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hjne)]
          by_cases hjn : j.val = n + 1
          · rw [ite_eq_left_iff.mpr fun h => absurd hjn h]
            have hc : axP[j.val]'(by simp [axP]; omega) = 1 :=
              list_cons_append_singleton_at (1 - xn) 1 _
                (by
                  have hlen_m : ((List.finRange n).map c).length = n := by
                    rw [List.length_map, List.length_finRange]
                  omega)
            have ha : axioms[j.val] = chainIndSinkPoly R n := by
              rw [heq_a, hjn, chainInd_axiom_sink]
            dsimp only [axioms] at ha
            rw [hc, ha]
            exact Nat.mul_le_mul polySize_one_le (polySize_X_le _)
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hjn)]
            set idx := j.val - 1
            have hidx_lt : idx < n := by omega
            have hjs : j.val = idx + 1 := by omega
            have hc : axP[j.val]'(by simp [axP]; omega) = c ⟨idx, hidx_lt⟩ := by
              have hlen_m : idx < ((List.finRange n).map c).length := by
                rw [List.length_map, List.length_finRange]; exact hidx_lt
              simp only [hjs, axP, List.getElem_cons_succ]
              rw [List.getElem_append_left hlen_m, List.getElem_map, List.getElem_finRange]
              exact congrArg c (Fin.ext rfl)
            have ha : axioms[j.val] = chainIndStepPoly R n idx hidx_lt := by
              rw [heq_a, hjs, chainInd_axiom_step R n idx hidx_lt]
            dsimp only [axioms] at ha
            rw [hc, ha]
            have hsz1 : polySize (c ⟨idx, hidx_lt⟩) ≤ 2 * n := le_trans (hsz_c ⟨idx, hidx_lt⟩) hpow_bd
            have hsz2 : polySize (chainIndStepPoly R n idx hidx_lt) ≤ 2 :=
              le_trans (polySize_X_mul_le _ _) (polySize_one_sub_X_le _)
            exact le_trans (Nat.mul_le_mul hsz1 hsz2) (by omega)
      have hsum_le : (∑ j : Fin axioms.length,
          polySize (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * polySize axioms[j.val]) ≤
          ∑ j : Fin axioms.length,
            (if j.val = 0 then 4 else if j.val = n + 1 then 1 else 4 * n) :=
        Finset.sum_le_sum fun j _ => hterm j
      let e := finCongr hlen
      have hsplit : (∑ j : Fin axioms.length,
          (if j.val = 0 then 4 else if j.val = n + 1 then 1 else 4 * n)) =
          4 + (n * (4 * n) + 1) := by
        rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        have h0' : (e.symm 0).val = 0 := rfl
        have hl' : (e.symm (Fin.last n).succ).val = n + 1 := rfl
        have hm' : ∀ i : Fin n, (e.symm i.castSucc.succ).val = i.val + 1 := fun _ => rfl
        simp only [h0', hl', hm', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          show ¬(n + 1 = 0) by omega, Nat.add_right_cancel_iff]
        have hmid : (∑ i : Fin n, (if i.val = n then 1 else 4 * n)) = n * (4 * n) := by
          have hall : ∀ i : Fin n, (if i.val = n then 1 else 4 * n) = 4 * n := fun i =>
            ite_eq_right_iff.mpr fun h => absurd h (by omega)
          simp only [hall, Finset.sum_const, Finset.card_fin, smul_eq_mul]
        rw [hmid]
      have hmul_sq : n * (4 * n) = 4 * n ^ 2 := by rw [Nat.pow_two]; ring
      rw [hmul_sq] at hsplit
      dsimp only [axioms] at hsum_le hsplit
      omega

end PNP.NullstellensatzInductionBoundsCore
