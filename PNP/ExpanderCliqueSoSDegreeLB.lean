/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RelativizedCliqueCore
import PNP.ExpanderSoSLowerBounds

/-!
# Expander-Encoded `k`-Clique `SoS` Domain-Degree Lower Bound (`Theorem 3.9`)

This module formalizes Section 3.2 of Lauria and Nordström (*CCC* 2015,
`https://doi.org/10.4230/LIPIcs.CCC.2015.448`; ECCC `TR15-053`,
`https://eccc.weizmann.ac.il/report/2015/053/`), encoding unsatisfiable `8`-`XOR` boundary-expander
linear systems `f2LinearSystemCNF (explicitExpanderMat (12080 * k)) b` into `k`-partite clique
instances `expanderPartiteGraph k b` (`2 ≤ k`) and proving an unconditional linear `Ω(k)`
domain-degree lower bound for `SoSProof`:

1. **Deterministic Expander `F₂` Unsatisfiability (`exists_unsat_f2_rhs`) & Block Encoding:**
   - Proves by finite cardinality (`2^n < 2^(2n)`) that every `(2n) × n` `𝔽₂` matrix admits an
     unsatisfiable right-hand side `b`.
   - Partitions the `24160 * k` rows of `explicitExpanderMat (12080 * k)` into `k` contiguous blocks
     (`varsOfBlock k i` of size `≤ 193280`) and defines binary assignment coding (`boolVecEncode`,
     `boolVecDecode`, `assignCodeInd`).

2. **`8`-`XOR` `k`-Partite Graph `expanderPartiteGraph k b` (`Definition 3.7`, `2 ≤ k`):**
   - Places `expBlockSize := 2 ^ 193280` vertices per block (all variable assignments in
     `varsOfBlock k i` plus padding), with cross-block adjacency checking agreement on shared
     variables and satisfaction of every row whose support falls inside `varsOfBlock k i ∪ varsOfBlock k i'`.
   - Proves `expanderPartiteGraph_no_clique` for all `2 ≤ k` whenever `M · x ≠ b`.

3. **Block-to-Expander `SoS` Translation (`Lemma 3.8`) & `Theorem 3.9`:**
   - Filters monomials to block-one-hot supports (`blockPolyFilter`), proving exact evaluation
     equivalence and degree control `≤ 193280 * domainDeg`.
   - Translates `(3.3a)` block sums, same-block exclusions, squares, and cross-block non-edge axioms
     via generalized `(3.10)` for width-`≤ 8` violated parity clauses into a valid
     `SoSProof (f2LinearSystemCNF (explicitExpanderMat (12080 * k)) b)` of degree
     `≤ 193280 * π'.domainDeg` (`expanderBlock_sos_to_f2_sos`).
   - Combines `explicitExpander_sos_degree_lb`, `clique_sos_to_block_sos` (`Prop 3.4`), and
     `cliqueCNF_dagRes_refutation` (`Prop 3.2`) to prove `k / 40000 ≤ sosProofDomainDeg` and
     `1 ≤ sosProofDomainDeg` vs. `DAGRes` refutations of width `≤ k + 1` and size `O(k N)^k`
     (`expanderClique_sos_domainDeg_lb`, `expanderClique_unsat_and_dagRes_ub`).
-/

namespace PNP.ExpanderCliqueSoSDegreeLB

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2Dot f2MatVec)
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.SheraliAdamsCore
open PNP.SumOfSquaresCoreAndDuality
open PNP.AtseriasHakoniemiSizeDegree
open PNP.ABSRWGenerator
open PNP.ExpanderSoSLowerBounds
open PNP.RelativizedCliqueCore

/-! ## Section 1: Expander Parameters, Unsatisfiable `b`, & Row-Block Encoding -/

/-- Base `𝔽₂` expander dimension `n₀ = 12080` per clique slot (`20` expansion factor above `604`). -/
def expN₀ : Nat := 12080

/-- Base number of expander rows `2 * expN₀ = 24160` per clique slot. -/
def expM₀ : Nat := 24160

/-- Maximum number of `𝔽₂` variables occurring in any single block (`8 * 24160 = 193280`). -/
def expVarBound : Nat := 193280

/-- Number of vertex slots per block (`2 ^ 193280`), accommodating all assignments on `varsOfBlock`. -/
@[irreducible] def expBlockSize : Nat := 2 ^ expVarBound

/-- Exact closed form `expBlockSize = 2 ^ 193280`. -/
theorem expBlockSize_eq : expBlockSize = 2 ^ expVarBound := by
  unfold expBlockSize; rfl

/-- Every block contains at least `1` vertex slot (`1 ≤ expBlockSize`). -/
theorem one_le_expBlockSize : 1 ≤ expBlockSize := by
  rw [expBlockSize_eq]
  exact Nat.one_le_pow _ _ (by omega)

/-- Every `(2n) × n` `𝔽₂` matrix (`1 ≤ n`) admits an unsatisfiable target `b : Fin (2n) → Bool`. -/
theorem exists_unsat_f2_rhs (n : Nat) (hn : 1 ≤ n) (M : F2Matrix (2 * n) n) :
    ∃ b : Fin (2 * n) → Bool, ∀ x : Fin n → Bool, f2MatVec M x ≠ b := by
  classical
  by_contra hall
  push Not at hall
  let inv : (Fin (2 * n) → Bool) → (Fin n → Bool) := fun b => Classical.choose (hall b)
  have hinj : Function.Injective inv := by
    intro b₁ b₂ heq
    have h1 := Classical.choose_spec (hall b₁)
    have h2 := Classical.choose_spec (hall b₂)
    change f2MatVec M (inv b₁) = b₁ at h1
    change f2MatVec M (inv b₂) = b₂ at h2
    rw [← h1, ← h2, heq]
  have hcard := Fintype.card_le_of_injective inv hinj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  have hlt : 2 ^ n < 2 ^ (2 * n) := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

/-- Variable membership boolean test on a list of indices. -/
private def elemBool {n : Nat} (w : Fin n) (xs : List (Fin n)) : Bool :=
  decide (w ∈ xs)

private theorem elemBool_eq_true_iff {n : Nat} {w : Fin n} {xs : List (Fin n)} :
    elemBool w xs = true ↔ w ∈ xs := by
  rw [elemBool, decide_eq_true_eq]

/-- Duplicate-free list of variable indices preserving elements. -/
def dedupVars {n : Nat} : List (Fin n) → List (Fin n)
  | [] => []
  | v :: vs => if elemBool v vs then dedupVars vs else v :: dedupVars vs

/-- Membership in `dedupVars xs` matches membership in `xs`. -/
theorem mem_dedupVars_iff {n : Nat} {xs : List (Fin n)} {v : Fin n} :
    v ∈ dedupVars xs ↔ v ∈ xs := by
  induction xs with
  | nil => simp [dedupVars]
  | cons x rest ih =>
      dsimp only [dedupVars]
      by_cases hx : elemBool x rest = true
      · have hxm : x ∈ rest := elemBool_eq_true_iff.mp hx
        simp only [hx, ↓reduceIte, ih, List.mem_cons]
        exact ⟨fun h => Or.inr h, fun h => h.elim (fun he => he ▸ hxm) id⟩
      · have hxf : elemBool x rest = false := Bool.eq_false_iff.mpr hx
        simp only [hxf, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

/-- `dedupVars xs` is duplicate-free. -/
theorem nodup_dedupVars {n : Nat} (xs : List (Fin n)) : (dedupVars xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
      dsimp only [dedupVars]
      by_cases hx : elemBool x rest = true
      · simp [hx, ih]
      · have hxf : elemBool x rest = false := Bool.eq_false_iff.mpr hx
        simp only [hxf, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
        refine ⟨fun h => ?_, ih⟩
        have ht := elemBool_eq_true_iff.mpr (mem_dedupVars_iff.mp h)
        rw [ht] at hxf
        cases hxf

/-- Length of `dedupVars xs` is at most `xs.length`. -/
theorem dedupVars_length_le {n : Nat} (xs : List (Fin n)) : (dedupVars xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [dedupVars]
  | cons x rest ih =>
      dsimp only [dedupVars]
      split_ifs <;> simp <;> omega

/-- Contiguous slice of `24160` rows of `explicitExpanderMat (12080 * k)` assigned to block `i`. -/
@[irreducible] def rowsOfBlock (k : Nat) (i : Fin k) : List (Fin (2 * (expN₀ * k))) :=
  (List.finRange expM₀).map fun j =>
    ⟨expM₀ * i.val + j.val, by
      have hi : i.val + 1 ≤ k := i.isLt
      have hj : j.val < expM₀ := j.isLt
      have hmul : expM₀ * (i.val + 1) ≤ expM₀ * k := Nat.mul_le_mul_left expM₀ hi
      have hdm : 2 * (expN₀ * k) = expM₀ * k := by dsimp only [expN₀, expM₀]; ring
      rw [hdm]
      calc expM₀ * i.val + j.val < expM₀ * i.val + expM₀ := Nat.add_lt_add_left hj _
        _ = expM₀ * (i.val + 1) := by ring
        _ ≤ expM₀ * k := hmul⟩

private theorem rowsOfBlock_eq (k : Nat) (i : Fin k) :
    rowsOfBlock k i = (List.finRange expM₀).map fun j =>
      ⟨expM₀ * i.val + j.val, by
        have hi : i.val + 1 ≤ k := i.isLt
        have hj : j.val < expM₀ := j.isLt
        have hmul : expM₀ * (i.val + 1) ≤ expM₀ * k := Nat.mul_le_mul_left expM₀ hi
        have hdm : 2 * (expN₀ * k) = expM₀ * k := by dsimp only [expN₀, expM₀]; ring
        rw [hdm]
        calc expM₀ * i.val + j.val < expM₀ * i.val + expM₀ := Nat.add_lt_add_left hj _
          _ = expM₀ * (i.val + 1) := by ring
          _ ≤ expM₀ * k := hmul⟩ := by
  unfold rowsOfBlock; rfl

/-- Every row `r` of `explicitExpanderMat (12080 * k)` falls into `rowsOfBlock k i` for some `i`. -/
theorem rowsOfBlock_covers (k : Nat) (r : Fin (2 * (expN₀ * k))) :
    ∃ i : Fin k, r ∈ rowsOfBlock k i := by
  have hM : 0 < expM₀ := by decide
  have hdm : 2 * (expN₀ * k) = expM₀ * k := by dsimp only [expN₀, expM₀]; ring
  let i : Fin k := ⟨r.val / expM₀, (Nat.div_lt_iff_lt_mul hM).mpr
    (Nat.lt_of_lt_of_eq r.isLt (by rw [hdm, Nat.mul_comm]))⟩
  let j : Fin expM₀ := ⟨r.val % expM₀, Nat.mod_lt _ hM⟩
  refine ⟨i, ?_⟩
  rw [rowsOfBlock_eq]
  exact List.mem_map.mpr ⟨j, List.mem_finRange j, Fin.ext (Nat.div_add_mod r.val expM₀)⟩

/-- Variable support of all rows belonging to block `i` of `explicitExpanderMat (12080 * k)`. -/
@[irreducible] def varsOfBlock (k : Nat) (i : Fin k) : List (Fin (expN₀ * k)) :=
  dedupVars ((rowsOfBlock k i).flatMap (rowSupport (explicitExpanderMat (expN₀ * k))))

private theorem varsOfBlock_eq (k : Nat) (i : Fin k) :
    varsOfBlock k i =
      dedupVars ((rowsOfBlock k i).flatMap (rowSupport (explicitExpanderMat (expN₀ * k)))) := by
  unfold varsOfBlock; rfl

/-- `varsOfBlock k i` is duplicate-free. -/
theorem nodup_varsOfBlock (k : Nat) (i : Fin k) : (varsOfBlock k i).Nodup := by
  rw [varsOfBlock_eq]
  exact nodup_dedupVars _

/-- Every variable appearing in any row of `rowsOfBlock k i` belongs to `varsOfBlock k i`. -/
theorem mem_varsOfBlock_of_row {k : Nat} {i : Fin k} {r : Fin (2 * (expN₀ * k))}
    (hr : r ∈ rowsOfBlock k i) {w : Fin (expN₀ * k)}
    (hw : w ∈ rowSupport (explicitExpanderMat (expN₀ * k)) r) :
    w ∈ varsOfBlock k i := by
  rw [varsOfBlock_eq, mem_dedupVars_iff, List.mem_flatMap]
  exact ⟨r, hr, hw⟩

/-- Each block mentions at most `expVarBound = 193280` variables (`1 ≤ k`). -/
theorem varsOfBlock_length_le {k : Nat} (hk : 1 ≤ k) (i : Fin k) :
    (varsOfBlock k i).length ≤ expVarBound := by
  have hn8 : 8 ≤ expN₀ * k := by
    have : expN₀ * 1 ≤ expN₀ * k := Nat.mul_le_mul_left expN₀ hk
    dsimp only [expN₀] at this ⊢; omega
  have hwt := explicitExpanderMat_rowWeight_le_8 (expN₀ * k) hn8
  have hflat : ∀ (rs : List (Fin (2 * (expN₀ * k)))),
      (rs.flatMap (rowSupport (explicitExpanderMat (expN₀ * k)))).length ≤ rs.length * 8 := by
    intro rs
    induction rs with
    | nil => simp
    | cons r rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have h1 := hwt r
        omega
  have hrlen : (rowsOfBlock k i).length = expM₀ := by
    rw [rowsOfBlock_eq]
    simp
  have h1 : (varsOfBlock k i).length ≤
      ((rowsOfBlock k i).flatMap (rowSupport (explicitExpanderMat (expN₀ * k)))).length := by
    rw [varsOfBlock_eq]
    exact dedupVars_length_le _
  have h2 := hflat (rowsOfBlock k i)
  rw [hrlen] at h2
  have hbound : expM₀ * 8 = expVarBound := by decide
  omega

/-- Encode an assignment `a` on variable list `vs` as a binary natural number `< 2 ^ vs.length`. -/
def boolVecEncode {n : Nat} (a : Assignment n) : List (Fin n) → Nat
  | [] => 0
  | v :: vs => (if a v then 1 else 0) + 2 * boolVecEncode a vs

/-- `boolVecEncode a vs` is strictly less than `2 ^ vs.length`. -/
theorem boolVecEncode_lt {n : Nat} (a : Assignment n) (vs : List (Fin n)) :
    boolVecEncode a vs < 2 ^ vs.length := by
  induction vs with
  | nil => simp [boolVecEncode]
  | cons v rest ih =>
      simp only [boolVecEncode, List.length_cons, Nat.pow_succ']
      cases a v <;> simp <;> omega

/-- Decode a binary natural number `code` onto variable list `vs` (defaulting to `false` off `vs`). -/
def boolVecDecode {n : Nat} (code : Nat) : List (Fin n) → Assignment n
  | [] => fun _ => false
  | v :: vs => fun w => if w = v then code % 2 == 1 else boolVecDecode (code / 2) vs w

/-- On duplicate-free `vs`, `boolVecDecode (boolVecEncode a vs) vs` recovers `a` on every `w ∈ vs`. -/
theorem boolVecDecode_encode {n : Nat} (a : Assignment n) {vs : List (Fin n)} (hnd : vs.Nodup)
    {w : Fin n} (hw : w ∈ vs) :
    boolVecDecode (boolVecEncode a vs) vs w = a w := by
  induction vs with
  | nil => cases hw
  | cons v rest ih =>
      obtain ⟨hvn, hrnd⟩ := List.nodup_cons.mp hnd
      dsimp only [boolVecEncode, boolVecDecode]
      by_cases hwv : w = v
      · subst hwv
        simp only [↓reduceIte]
        cases a w <;> simp
      · simp only [hwv, ↓reduceIte]
        have hwr : w ∈ rest := (List.mem_cons.mp hw).resolve_left hwv
        have hdiv : ((if a v = true then 1 else 0) + 2 * boolVecEncode a rest) / 2 =
            boolVecEncode a rest := by
          cases a v
          · simp
          · simp; omega
        rw [hdiv]
        exact ih hrnd hwr

/-- Multilinear indicator polynomial on `{0, 1}^n` evaluating to `1` iff the binary code of `a`
on `vs` equals `code`. -/
def assignCodeInd {n : Nat} : Nat → List (Fin n) → QMLPoly n
  | code, [] => if code = 0 then QMLPoly.one n else QMLPoly.zero n
  | code, v :: vs =>
      (if code % 2 == 1 then QMLPoly.var v else (QMLPoly.one n).sub (QMLPoly.var v)).mul
        (assignCodeInd (code / 2) vs)

private theorem qmlPoly_evalQ_var_local {n : Nat} (v : Fin n) (a : Assignment n) :
    (QMLPoly.var v).evalQ a = if a v then 1 else 0 := by
  simp [QMLPoly.var, QMLPoly.evalQ, ratSum_cons, ratSum_nil, monoEvalQ, Monomial.eval, Monomial.var]

/-- `assignCodeInd code vs` evaluates to `1` on `a` iff `code = boolVecEncode a vs`, and `0` otherwise. -/
theorem assignCodeInd_evalQ {n : Nat} (code : Nat) (vs : List (Fin n)) (a : Assignment n) :
    (assignCodeInd code vs).evalQ a = if code = boolVecEncode a vs then 1 else 0 := by
  induction vs generalizing code with
  | nil =>
      dsimp only [assignCodeInd, boolVecEncode]
      by_cases hc : code = 0 <;> simp [hc, QMLPoly.evalQ_one, QMLPoly.evalQ_zero]
  | cons v rest ih =>
      dsimp only [assignCodeInd, boolVecEncode]
      rw [QMLPoly.evalQ_mul, ih (code / 2)]
      have hlit : (if code % 2 == 1 then QMLPoly.var v
          else (QMLPoly.one n).sub (QMLPoly.var v)).evalQ a =
          if code % 2 = (if a v then 1 else 0) then 1 else 0 := by
        by_cases hmod : code % 2 = 1
        · have hm2 : (code % 2 == 1) = true := beq_iff_eq.mpr hmod
          rw [hm2]
          simp only [↓reduceIte, qmlPoly_evalQ_var_local]
          cases a v <;> simp [hmod]
        · have hmod0 : code % 2 = 0 := by omega
          have hm2 : (code % 2 == 1) = false := beq_false_of_ne hmod
          rw [hm2]
          simp only [Bool.false_eq_true, ↓reduceIte, QMLPoly.sub, QMLPoly.neg, QMLPoly.evalQ_add,
            QMLPoly.evalQ_scale, QMLPoly.evalQ_one, qmlPoly_evalQ_var_local]
          cases a v <;> simp [hmod0]
      rw [hlit]
      have hdm : 2 * (code / 2) + code % 2 = code := Nat.div_add_mod code 2
      have hmod2 : code % 2 < 2 := Nat.mod_lt code (by omega)
      have hiff : code = (if a v then 1 else 0) + 2 * boolVecEncode a rest ↔
          code % 2 = (if a v then 1 else 0) ∧ code / 2 = boolVecEncode a rest := by
        cases a v
        · simp; constructor <;> intro h <;> omega
        · simp; constructor <;> intro h <;> omega
      by_cases hmod : code % 2 = (if a v then 1 else 0) <;>
        by_cases hdiv : code / 2 = boolVecEncode a rest
      · have heq : code = (if a v then 1 else 0) + 2 * boolVecEncode a rest :=
          hiff.mpr ⟨hmod, hdiv⟩
        simp only [hmod, ↓reduceIte, hdiv, mul_one]
        simp only [heq, ↓reduceIte]
      · have hne : code ≠ (if a v then 1 else 0) + 2 * boolVecEncode a rest :=
          fun h => hdiv (hiff.mp h).2
        simp only [hmod, ↓reduceIte, hdiv, mul_zero]
        simp only [hne, ↓reduceIte]
      · have hne : code ≠ (if a v then 1 else 0) + 2 * boolVecEncode a rest :=
          fun h => hmod (hiff.mp h).1
        simp only [hmod, ↓reduceIte, hdiv, zero_mul]
        simp only [hne, ↓reduceIte]
      · have hne : code ≠ (if a v then 1 else 0) + 2 * boolVecEncode a rest :=
          fun h => hmod (hiff.mp h).1
        simp only [hmod, ↓reduceIte, hdiv, zero_mul]
        simp only [hne, ↓reduceIte]

private theorem qmlPoly_maxDeg_zero {n : Nat} : (QMLPoly.zero n).maxDeg = 0 := rfl

private theorem maxDeg_var_le_one_local {n : Nat} (v : Fin n) : (QMLPoly.var v).maxDeg ≤ 1 := by
  rw [QMLPoly.maxDeg_le_iff]
  intro mc hmc _
  simp only [QMLPoly.var, List.mem_singleton] at hmc
  subst hmc
  simp [Monomial.deg, Monomial.var]

/-- Syntactic degree of `assignCodeInd code vs` is at most `vs.length`. -/
theorem assignCodeInd_maxDeg_le {n : Nat} (code : Nat) (vs : List (Fin n)) :
    (assignCodeInd code vs).maxDeg ≤ vs.length := by
  induction vs generalizing code with
  | nil =>
      dsimp only [assignCodeInd]
      split_ifs <;> simp [QMLPoly.maxDeg_one, qmlPoly_maxDeg_zero]
  | cons v rest ih =>
      dsimp only [assignCodeInd]
      refine Nat.le_trans (QMLPoly.maxDeg_mul_le _ _) ?_
      have h1 : (if code % 2 == 1 then QMLPoly.var v
          else (QMLPoly.one n).sub (QMLPoly.var v)).maxDeg ≤ 1 := by
        split_ifs
        · exact maxDeg_var_le_one_local v
        · refine Nat.le_trans (QMLPoly.maxDeg_add_le _ _) (Nat.max_le.mpr ⟨by simp, ?_⟩)
          exact Nat.le_trans (QMLPoly.maxDeg_scale_le _ _) (maxDeg_var_le_one_local v)
      have h2 := ih (code / 2)
      simp only [List.length_cons]
      omega

/-- Multilinear indicator polynomial forcing every `w ∈ vs` to match `a w`. -/
def assignListInd {n : Nat} (a : Assignment n) : List (Fin n) → QMLPoly n
  | [] => QMLPoly.one n
  | v :: vs =>
      (if a v then QMLPoly.var v else (QMLPoly.one n).sub (QMLPoly.var v)).mul
        (assignListInd a vs)

/-- `assignListInd a vs` evaluates to `1` on `z` iff `∀ w ∈ vs, z w = a w`, and `0` otherwise. -/
theorem assignListInd_evalQ {n : Nat} (a : Assignment n) (vs : List (Fin n)) (z : Assignment n) :
    (assignListInd a vs).evalQ z = if ∀ w ∈ vs, z w = a w then 1 else 0 := by
  induction vs with
  | nil => simp [assignListInd, QMLPoly.evalQ_one]
  | cons v rest ih =>
      dsimp only [assignListInd]
      rw [QMLPoly.evalQ_mul, ih]
      have hv : (if a v then QMLPoly.var v else (QMLPoly.one n).sub (QMLPoly.var v)).evalQ z =
          if z v = a v then 1 else 0 := by
        cases ha : a v <;> cases hz : z v
        · simp [hz, QMLPoly.sub, QMLPoly.neg, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
            QMLPoly.evalQ_one, qmlPoly_evalQ_var_local]
        · simp [hz, QMLPoly.sub, QMLPoly.neg, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
            QMLPoly.evalQ_one, qmlPoly_evalQ_var_local]
        · simp [hz, qmlPoly_evalQ_var_local]
        · simp [hz, qmlPoly_evalQ_var_local]
      rw [hv]
      by_cases hzv : z v = a v <;> simp [hzv]

/-- Syntactic degree of `assignListInd a vs` is at most `vs.length`. -/
theorem assignListInd_maxDeg_le {n : Nat} (a : Assignment n) (vs : List (Fin n)) :
    (assignListInd a vs).maxDeg ≤ vs.length := by
  induction vs with
  | nil => simp [assignListInd, QMLPoly.maxDeg_one]
  | cons v rest ih =>
      dsimp only [assignListInd]
      refine Nat.le_trans (QMLPoly.maxDeg_mul_le _ _) ?_
      have h1 : (if a v then QMLPoly.var v else (QMLPoly.one n).sub (QMLPoly.var v)).maxDeg ≤ 1 := by
        split_ifs
        · exact maxDeg_var_le_one_local v
        · refine Nat.le_trans (QMLPoly.maxDeg_add_le _ _) (Nat.max_le.mpr ⟨by simp, ?_⟩)
          exact Nat.le_trans (QMLPoly.maxDeg_scale_le _ _) (maxDeg_var_le_one_local v)
      simp only [List.length_cons]
      omega

/-! ## Section 2: `expanderPartiteGraph k b` (`Definition 3.7`, `2 ≤ k`) & Unsatisfiability -/

/-- Recover block index `i ∈ Fin k` of a vertex `u : Fin (k * expBlockSize)`. -/
def vBlock (k : Nat) (u : Fin (k * expBlockSize)) : Fin k :=
  ⟨u.val / expBlockSize, (Nat.div_lt_iff_lt_mul one_le_expBlockSize).mpr u.isLt⟩

/-- Recover local vertex code `< expBlockSize` of `u : Fin (k * expBlockSize)`. -/
def vCode (k : Nat) (u : Fin (k * expBlockSize)) : Nat :=
  u.val % expBlockSize

/-- Build vertex in block `i` with local code `code < expBlockSize`. -/
def mkExpVertex {k : Nat} (i : Fin k) (code : Nat) (hc : code < expBlockSize) :
    Fin (k * expBlockSize) :=
  ⟨i.val * expBlockSize + code, by
    have hi : i.val + 1 ≤ k := i.isLt
    have hmul : (i.val + 1) * expBlockSize ≤ k * expBlockSize := Nat.mul_le_mul_right _ hi
    have hlt : i.val * expBlockSize + code < i.val * expBlockSize + expBlockSize :=
      Nat.add_lt_add_left hc _
    have hadd : i.val * expBlockSize + expBlockSize = (i.val + 1) * expBlockSize := by ring
    exact Nat.lt_of_lt_of_le (hadd ▸ hlt) hmul⟩

/-- `vBlock` recovers `i` on `mkExpVertex i code hc`. -/
@[simp] theorem vBlock_mkExpVertex {k : Nat} (i : Fin k) (code : Nat) (hc : code < expBlockSize) :
    vBlock k (mkExpVertex i code hc) = i := by
  ext
  dsimp only [vBlock, mkExpVertex]
  rw [Nat.mul_comm i.val expBlockSize, Nat.mul_add_div one_le_expBlockSize,
    Nat.div_eq_of_lt hc, Nat.add_zero]

/-- `vCode` recovers `code` on `mkExpVertex i code hc`. -/
@[simp] theorem vCode_mkExpVertex {k : Nat} (i : Fin k) (code : Nat) (hc : code < expBlockSize) :
    vCode k (mkExpVertex i code hc) = code := by
  dsimp only [vCode, mkExpVertex]
  rw [Nat.mul_comm i.val expBlockSize, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

/-- `u ≠ v` in the same block implies distinct local codes `vCode k u ≠ vCode k v`. -/
theorem vCode_ne_of_same_block {k : Nat} {u v : Fin (k * expBlockSize)}
    (hne : u ≠ v) (hblk : vBlock k u = vBlock k v) : vCode k u ≠ vCode k v := by
  intro heq
  apply hne
  ext
  have h1 := Nat.div_add_mod u.val expBlockSize
  have h2 := Nat.div_add_mod v.val expBlockSize
  have hdiv : u.val / expBlockSize = v.val / expBlockSize := congrArg Fin.val hblk
  change vCode k u = vCode k v at heq
  dsimp only [vCode] at heq
  rw [← h1, ← h2, hdiv, heq]

/-- Local assignment decoded from non-padding vertex `u` on `varsOfBlock k (vBlock k u)`. -/
def vertexAssign (k : Nat) (u : Fin (k * expBlockSize)) : Assignment (expN₀ * k) :=
  boolVecDecode (vCode k u) (varsOfBlock k (vBlock k u))

/-- A vertex `u` is non-padding iff `vCode k u < 2 ^ (varsOfBlock k (vBlock k u)).length`. -/
def isValidExpV (k : Nat) (u : Fin (k * expBlockSize)) : Bool :=
  decide (vCode k u < 2 ^ (varsOfBlock k (vBlock k u)).length)

/-- Shared-variable consistency between two vertices `u, v`. -/
def expVertsAgree (k : Nat) (u v : Fin (k * expBlockSize)) : Bool :=
  (varsOfBlock k (vBlock k u)).all fun w =>
    !elemBool w (varsOfBlock k (vBlock k v)) ||
      (vertexAssign k u w == vertexAssign k v w)

/-- Combined assignment on `varsOfBlock k (vBlock k u) ∪ varsOfBlock k (vBlock k v)`. -/
def expCombineAssign (k : Nat) (u v : Fin (k * expBlockSize)) : Assignment (expN₀ * k) :=
  fun w =>
    if elemBool w (varsOfBlock k (vBlock k u)) then vertexAssign k u w else vertexAssign k v w

/-- `expVertsAgree` is symmetric in `u` and `v`. -/
theorem expVertsAgree_symm (k : Nat) (u v : Fin (k * expBlockSize)) :
    expVertsAgree k u v = expVertsAgree k v u := by
  have hiff : ∀ a b : Fin (k * expBlockSize),
      expVertsAgree k a b = true ↔
        ∀ w ∈ varsOfBlock k (vBlock k a), w ∈ varsOfBlock k (vBlock k b) →
          vertexAssign k a w = vertexAssign k b w := by
    intro a b
    simp only [expVertsAgree, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq]
    constructor
    · intro h w hwa hwb
      rcases h w hwa with hnot | heq
      · have ht := elemBool_eq_true_iff.mpr hwb
        rw [ht] at hnot; cases hnot
      · exact heq
    · intro h w hwa
      by_cases hwb : w ∈ varsOfBlock k (vBlock k b)
      · exact Or.inr (h w hwa hwb)
      · exact Or.inl (Bool.eq_false_iff.mpr (fun hm => hwb (elemBool_eq_true_iff.mp hm)))
  by_cases huv : expVertsAgree k u v = true
  · have hvu : expVertsAgree k v u = true :=
      (hiff v u).mpr fun w hwv hwu => ((hiff u v).mp huv w hwu hwv).symm
    rw [huv, hvu]
  · have hvf : expVertsAgree k u v = false := Bool.eq_false_iff.mpr huv
    have hvuf : expVertsAgree k v u = false := by
      apply Bool.eq_false_iff.mpr
      intro hvu
      exact huv ((hiff u v).mpr fun w hwu hwv => ((hiff v u).mp hvu w hwv hwu).symm)
    rw [hvf, hvuf]

/-- When `expVertsAgree k u v = true`, `expCombineAssign k u v = expCombineAssign k v u`
everywhere on shared variables, and agrees with `vertexAssign k v` on `varsOfBlock k (vBlock k v)`. -/
theorem expCombineAssign_symm_on {k : Nat} {u v : Fin (k * expBlockSize)}
    (hag : expVertsAgree k u v = true) {w : Fin (expN₀ * k)}
    (hw : w ∈ varsOfBlock k (vBlock k u) ∨ w ∈ varsOfBlock k (vBlock k v)) :
    expCombineAssign k u v w = expCombineAssign k v u w := by
  dsimp only [expCombineAssign]
  by_cases hwu : w ∈ varsOfBlock k (vBlock k u) <;> by_cases hwv : w ∈ varsOfBlock k (vBlock k v)
  · have heu := elemBool_eq_true_iff.mpr hwu
    have hev := elemBool_eq_true_iff.mpr hwv
    simp only [heu, hev, ↓reduceIte]
    simp only [expVertsAgree, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq] at hag
    rcases hag w hwu with hnot | heq
    · rw [hev] at hnot; cases hnot
    · exact heq
  · have heu := elemBool_eq_true_iff.mpr hwu
    have hevf : elemBool w (varsOfBlock k (vBlock k v)) = false :=
      Bool.eq_false_iff.mpr (fun hm => hwv (elemBool_eq_true_iff.mp hm))
    simp [heu, hevf]
  · have heuf : elemBool w (varsOfBlock k (vBlock k u)) = false :=
      Bool.eq_false_iff.mpr (fun hm => hwu (elemBool_eq_true_iff.mp hm))
    have hev := elemBool_eq_true_iff.mpr hwv
    simp [heuf, hev]
  · exact False.elim (hw.elim hwu hwv)

/-- Row-satisfaction predicate for `(u, v)` against all expander rows supported inside
`varsOfBlock k (vBlock k u) ∪ varsOfBlock k (vBlock k v)`. -/
def expPairRowsOk (k : Nat) (b : Fin (2 * (expN₀ * k)) → Bool)
    (u v : Fin (k * expBlockSize)) : Bool :=
  (List.finRange (2 * (expN₀ * k))).all fun r =>
    let S := rowSupport (explicitExpanderMat (expN₀ * k)) r
    if S.all (fun w => elemBool w (varsOfBlock k (vBlock k u)) ||
        elemBool w (varsOfBlock k (vBlock k v))) then
      xorList (expCombineAssign k u v) S == b r
    else true

private theorem expPairRowsOk_eq_true_iff (k : Nat) (b : Fin (2 * (expN₀ * k)) → Bool)
    (u v : Fin (k * expBlockSize)) :
    expPairRowsOk k b u v = true ↔
      ∀ r : Fin (2 * (expN₀ * k)),
        (∀ w ∈ rowSupport (explicitExpanderMat (expN₀ * k)) r,
          w ∈ varsOfBlock k (vBlock k u) ∨ w ∈ varsOfBlock k (vBlock k v)) →
        xorList (expCombineAssign k u v) (rowSupport (explicitExpanderMat (expN₀ * k)) r) = b r := by
  unfold expPairRowsOk
  rw [List.all_eq_true]
  constructor
  · intro h r hsupp
    have hr := h r (List.mem_finRange r)
    have hall : (rowSupport (explicitExpanderMat (expN₀ * k)) r).all
        (fun w => elemBool w (varsOfBlock k (vBlock k u)) ||
          elemBool w (varsOfBlock k (vBlock k v))) = true := by
      rw [List.all_eq_true]
      intro w hw
      rw [Bool.or_eq_true, elemBool_eq_true_iff, elemBool_eq_true_iff]
      exact hsupp w hw
    dsimp only at hr
    rw [hall] at hr
    simp only [↓reduceIte, beq_iff_eq] at hr
    exact hr
  · intro h r _
    dsimp only
    by_cases hall : (rowSupport (explicitExpanderMat (expN₀ * k)) r).all
        (fun w => elemBool w (varsOfBlock k (vBlock k u)) ||
          elemBool w (varsOfBlock k (vBlock k v))) = true
    · rw [hall]
      simp only [↓reduceIte, beq_iff_eq]
      apply h r
      intro w hw
      have hsw := List.all_eq_true.mp hall w hw
      simpa only [Bool.or_eq_true, elemBool_eq_true_iff] using hsw
    · have hsf : (rowSupport (explicitExpanderMat (expN₀ * k)) r).all
          (fun w => elemBool w (varsOfBlock k (vBlock k u)) ||
            elemBool w (varsOfBlock k (vBlock k v))) = false := Bool.eq_false_iff.mpr hall
      rw [hsf]
      rfl

private theorem xorList_congr_on {n : Nat} {f g : Fin n → Bool} {P : Fin n → Prop}
    (heq : ∀ w, P w → f w = g w) (xs : List (Fin n)) (hxs : ∀ w ∈ xs, P w) :
    xorList f xs = xorList g xs := by
  induction xs with
  | nil => rfl
  | cons w rest ih =>
      dsimp only [xorList]
      rw [heq w (hxs w List.mem_cons_self), ih (fun z hz => hxs z (List.mem_cons_of_mem _ hz))]

private theorem expPairRowsOk_symm (k : Nat) (b : Fin (2 * (expN₀ * k)) → Bool)
    (u v : Fin (k * expBlockSize)) (hag : expVertsAgree k u v = true) :
    expPairRowsOk k b u v = expPairRowsOk k b v u := by
  have hiff : expPairRowsOk k b u v = true ↔ expPairRowsOk k b v u = true := by
    rw [expPairRowsOk_eq_true_iff, expPairRowsOk_eq_true_iff]
    constructor
    · intro h r hr
      have hr' : ∀ w ∈ rowSupport (explicitExpanderMat (expN₀ * k)) r,
          w ∈ varsOfBlock k (vBlock k u) ∨ w ∈ varsOfBlock k (vBlock k v) :=
        fun w hw => (hr w hw).symm
      rw [← xorList_congr_on (fun _ hw => expCombineAssign_symm_on hag hw) _ hr']
      exact h r hr'
    · intro h r hr
      rw [xorList_congr_on (fun _ hw => expCombineAssign_symm_on hag hw) _ hr]
      exact h r (fun w hw => (hr w hw).symm)
  by_cases h1 : expPairRowsOk k b u v = true
  · have h2 : expPairRowsOk k b v u = true := hiff.mp h1
    rw [h1, h2]
  · have h1f : expPairRowsOk k b u v = false := Bool.eq_false_iff.mpr h1
    have h2f : expPairRowsOk k b v u = false :=
      Bool.eq_false_iff.mpr (fun h2 => h1 (hiff.mpr h2))
    rw [h1f, h2f]

private theorem expanderPartiteGraph_adj_symm (k : Nat) (b : Fin (2 * (expN₀ * k)) → Bool)
    (u v : Fin (k * expBlockSize)) :
    ((vBlock k u != vBlock k v) && isValidExpV k u && isValidExpV k v &&
      expVertsAgree k u v && expPairRowsOk k b u v) =
    ((vBlock k v != vBlock k u) && isValidExpV k v && isValidExpV k u &&
      expVertsAgree k v u && expPairRowsOk k b v u) := by
  by_cases hblk : vBlock k u = vBlock k v
  · have h1 : (vBlock k u != vBlock k v) = false := by simp [hblk]
    have h2 : (vBlock k v != vBlock k u) = false := by simp [hblk]
    simp only [h1, h2, Bool.false_and]
  · have hb1 : (vBlock k u != vBlock k v) = true := bne_iff_ne.mpr hblk
    have hb2 : (vBlock k v != vBlock k u) = true := bne_iff_ne.mpr (Ne.symm hblk)
    simp only [hb1, hb2, Bool.true_and]
    by_cases hu : isValidExpV k u = true
    · by_cases hv : isValidExpV k v = true
      · simp only [hu, hv, Bool.true_and]
        by_cases hag : expVertsAgree k u v = true
        · have hag' : expVertsAgree k v u = true := by rw [expVertsAgree_symm]; exact hag
          simp only [hag, hag', Bool.true_and]
          exact expPairRowsOk_symm k b u v hag
        · have hagf : expVertsAgree k u v = false := Bool.eq_false_iff.mpr hag
          have hagf' : expVertsAgree k v u = false := by rw [expVertsAgree_symm]; exact hagf
          simp only [hagf, hagf', Bool.false_and]
      · have hvf : isValidExpV k v = false := Bool.eq_false_iff.mpr hv
        simp only [hvf, Bool.and_false, Bool.false_and]
    · have huf : isValidExpV k u = false := Bool.eq_false_iff.mpr hu
      simp only [huf, Bool.and_false, Bool.false_and]

/-- **Expander-Encoded `k`-Partite Graph `G_φ^k` (`Definition 3.7`, `2 ≤ k`):**
every vertex lies in `Fin k × Fin expBlockSize`; two vertices in distinct blocks are adjacent iff
both are non-padding (`isValidExpV`), agree on shared block variables (`expVertsAgree`), and
satisfy every `8`-`XOR` row whose support lies inside `varsOfBlock i ∪ varsOfBlock i'`. -/
def expanderPartiteGraph (k : Nat) (b : Fin (2 * (expN₀ * k)) → Bool) : PartiteGraph k where
  numV := k * expBlockSize
  blockOf := vBlock k
  adj u v :=
    (vBlock k u != vBlock k v) &&
    isValidExpV k u &&
    isValidExpV k v &&
    expVertsAgree k u v &&
    expPairRowsOk k b u v
  symm u v := expanderPartiteGraph_adj_symm k b u v
  loopless u := by simp only [bne_self_eq_false, Bool.false_and]
  indep_block u v h := by simp only [h, bne_self_eq_false, Bool.false_and]

private theorem xorList_rowSupport_local {m n : Nat} (M : F2Matrix m n) (i : Fin m)
    (a : Assignment n) : xorList a (rowSupport M i) = f2Dot (M i) a := by
  dsimp only [rowSupport, f2Dot]
  have hgo : ∀ (l : List (Fin n)) (init : Bool),
      xor init (xorList a (l.filter (fun j => M i j))) =
        l.foldl (fun acc j => xor acc (M i j && a j)) init := by
    intro l
    induction l with
    | nil => intro init; simp [xorList]
    | cons j js ih =>
        intro init
        rw [List.filter_cons, List.foldl_cons]
        cases hM : M i j with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.xor_false]
            exact ih init
        | true =>
            simp only [↓reduceIte, xorList, Bool.true_and]
            rw [← ih (xor init (a j))]
            cases init <;> cases a j <;> cases xorList a (js.filter (fun j => M i j)) <;> rfl
  simpa only [Bool.false_xor] using hgo (List.finRange n) false

/-- **Unsatisfiability Theorem for `G_φ^k` (`2 ≤ k`, `[TR15-E1]`):**
whenever `2 ≤ k` and `b` is outside the column space of `explicitExpanderMat (12080 * k)`,
`expanderPartiteGraph k b` contains no `k`-clique. -/
theorem expanderPartiteGraph_no_clique {k : Nat} (hk : 2 ≤ k)
    {b : Fin (2 * (expN₀ * k)) → Bool}
    (hunsat : ∀ x : Fin (expN₀ * k) → Bool, f2MatVec (explicitExpanderMat (expN₀ * k)) x ≠ b) :
    ¬HasClique (expanderPartiteGraph k b).toCliqueGraph k := by
  classical
  rintro ⟨f, hf⟩
  let G := expanderPartiteGraph k b
  have hinj : Function.Injective (fun i : Fin k => vBlock k (f i)) := by
    intro i j hij
    by_contra hne
    have hadj := hf i j hne
    have hfalse := G.indep_block (f i) (f j) hij
    rw [hadj] at hfalse
    cases hfalse
  have hsurj : ∀ blk : Fin k, ∃ i : Fin k, vBlock k (f i) = blk := by
    have himg : (Finset.univ.image (fun i : Fin k => vBlock k (f i))) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, Fintype.card_fin]
    intro blk
    have hmem : blk ∈ Finset.univ.image (fun i : Fin k => vBlock k (f i)) := by
      rw [himg]; exact Finset.mem_univ blk
    exact Finset.mem_image.mp hmem |>.imp fun i hi => hi.2
  let x : Fin (expN₀ * k) → Bool := fun w =>
    match (List.finRange k).find? (fun i => elemBool w (varsOfBlock k (vBlock k (f i)))) with
    | some i => vertexAssign k (f i) w
    | none => false
  have hx_agree : ∀ (i : Fin k) (w : Fin (expN₀ * k)),
      w ∈ varsOfBlock k (vBlock k (f i)) → x w = vertexAssign k (f i) w := by
    intro i w hwi
    dsimp only [x]
    have hex : ∃ i₀ ∈ List.finRange k, elemBool w (varsOfBlock k (vBlock k (f i₀))) = true :=
      ⟨i, List.mem_finRange i, elemBool_eq_true_iff.mpr hwi⟩
    have hfind_some : ∀ {α : Type} (p : α → Bool) (xs : List α) {a : α},
        xs.find? p = some a → p a = true := by
      intro α p xs a h
      induction xs with
      | nil => simp at h
      | cons y ys ih =>
          rw [List.find?_cons] at h
          cases hp : p y
          · simp [hp] at h; exact ih h
          · simp [hp] at h; subst h; exact hp
    cases hfind : (List.finRange k).find? (fun t => elemBool w (varsOfBlock k (vBlock k (f t)))) with
    | none =>
        obtain ⟨i₀, hi0, ht⟩ := hex
        have hnone := List.find?_eq_none.mp hfind i₀ hi0
        exact absurd ht hnone
    | some i' =>
        have hwi' : w ∈ varsOfBlock k (vBlock k (f i')) :=
          elemBool_eq_true_iff.mp
            (hfind_some (fun t => elemBool w (varsOfBlock k (vBlock k (f t)))) (List.finRange k)
              hfind)
        by_cases hii' : i' = i
        · subst hii'; rfl
        · have hadj := hf i' i hii'
          dsimp only [G, expanderPartiteGraph] at hadj
          simp only [Bool.and_eq_true] at hadj
          have hag := hadj.1.2
          simp only [expVertsAgree, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
            beq_iff_eq] at hag
          rcases hag w hwi' with hnot | heq
          · have ht := elemBool_eq_true_iff.mpr hwi
            rw [ht] at hnot
            cases hnot
          · exact heq
  have hmat : f2MatVec (explicitExpanderMat (expN₀ * k)) x = b := by
    funext r
    dsimp only [f2MatVec]
    rw [← xorList_rowSupport_local (explicitExpanderMat (expN₀ * k)) r x]
    obtain ⟨blk, hblk⟩ := rowsOfBlock_covers k r
    obtain ⟨i₀, hi0⟩ := hsurj blk
    let j0_raw : Fin k := ⟨if i₀.val = 0 then 1 else 0, by split_ifs <;> omega⟩
    have hij : i₀ ≠ j0_raw := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only [j0_raw] at hv
      split_ifs at hv with h0 <;> omega
    have hadj := hf i₀ j0_raw hij
    dsimp only [G, expanderPartiteGraph] at hadj
    simp only [Bool.and_eq_true] at hadj
    have hrows := (expPairRowsOk_eq_true_iff k b (f i₀) (f j0_raw)).mp hadj.2
    have hsupp : ∀ w ∈ rowSupport (explicitExpanderMat (expN₀ * k)) r,
        w ∈ varsOfBlock k (vBlock k (f i₀)) ∨ w ∈ varsOfBlock k (vBlock k (f j0_raw)) := by
      intro w hw
      left
      rw [hi0]
      exact mem_varsOfBlock_of_row hblk hw
    have hr_ok := hrows r hsupp
    have hxor_eq : ∀ xs : List (Fin (expN₀ * k)),
        (∀ w ∈ xs, w ∈ varsOfBlock k (vBlock k (f i₀))) →
        xorList x xs = xorList (expCombineAssign k (f i₀) (f j0_raw)) xs := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons w rest ih =>
          dsimp only [xorList]
          have hw := hxs w List.mem_cons_self
          have he := elemBool_eq_true_iff.mpr hw
          rw [hx_agree i₀ w hw]
          dsimp only [expCombineAssign]
          simp only [he, ↓reduceIte]
          rw [ih (fun z hz => hxs z (List.mem_cons_of_mem _ hz))]
    rw [hxor_eq _ (fun w hw => hi0 ▸ mem_varsOfBlock_of_row hblk hw)]
    exact hr_ok
  exact hunsat x hmat

/-! ## Section 3: Generalized `(3.10)` & Block-to-Expander `SoS` Translation (`Lemma 3.8`) -/

/-- Check whether every variable in monomial `m` belongs to a distinct `vBlock k` block. -/
def isBlockOneHotMono {k : Nat} (m : Monomial (k * expBlockSize)) : Bool :=
  (m.vars.map (vBlock k)).Nodup

/-- Filter a `BlockSoSProof` polynomial to keep only monomials with pairwise distinct blocks. -/
def blockPolyFilter {k : Nat} (p : QMLPoly (k * expBlockSize)) : QMLPoly (k * expBlockSize) :=
  ⟨p.terms.filter (fun mc => isBlockOneHotMono mc.1)⟩

/-- On any kept monomial `m`, `m.deg = monoDomainDeg (blockDom (expanderPartiteGraph k b)) m`. -/
private theorem nodup_map_vBlock_length_le {k : Nat} (b : Fin (2 * (expN₀ * k)) → Bool)
    (m : Monomial (k * expBlockSize)) (hm : isBlockOneHotMono m = true) :
    m.deg ≤ monoDomainDeg (blockDom (expanderPartiteGraph k b)) m := by
  have hnd : (m.vars.map (vBlock k)).Nodup := by
    simpa [isBlockOneHotMono] using hm
  have hcard : (m.vars.map (vBlock k)).toFinset.card = m.vars.length := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  have hset : (m.vars.map (vBlock k)).toFinset =
      monoDomainSet (blockDom (expanderPartiteGraph k b)) m := by
    ext j
    rw [List.mem_toFinset, List.mem_map,
      @mem_monoDomainSet_iff (expanderPartiteGraph k b).numV k
        (blockDom (expanderPartiteGraph k b)) m j]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, hj⟩
      simp only [blockDom, expanderPartiteGraph, Option.some.injEq] at hj
      exact ⟨v, hv, hj⟩
  unfold monoDomainDeg
  rw [← hset, hcard]
  rfl

/-- `(blockPolyFilter p).maxDeg ≤ polyDomainDeg (blockDom (expanderPartiteGraph k b)) p`. -/
theorem blockPolyFilter_maxDeg_le {k : Nat} (b : Fin (2 * (expN₀ * k)) → Bool)
    (p : QMLPoly (k * expBlockSize)) :
    (blockPolyFilter p).maxDeg ≤ polyDomainDeg (blockDom (expanderPartiteGraph k b)) p := by
  rw [QMLPoly.maxDeg_le_iff]
  intro mc hmc hnz
  dsimp only [blockPolyFilter] at hmc
  rw [List.mem_filter] at hmc
  exact Nat.le_trans (nodup_map_vBlock_length_le b mc.1 hmc.2)
    (monoDomainDeg_le_polyDomainDeg_of_mem _ hmc.1 hnz)

/-- Vertex indicator substitution `δ_u` mapping each `u : Fin (k * expBlockSize)` to
`assignCodeInd (vCode k u) (varsOfBlock k (vBlock k u))` when valid, or `0` on padding. -/
def expVertexInd (k : Nat) (u : Fin (k * expBlockSize)) : QMLPoly (expN₀ * k) :=
  let i := vBlock k u
  if isValidExpV k u then assignCodeInd (vCode k u) (varsOfBlock k i) else QMLPoly.zero (expN₀ * k)

/-- Every `expVertexInd k u` evaluates to `0` or `1` on `{0, 1}^n`. -/
theorem expVertexInd_bool (k : Nat) (u : Fin (k * expBlockSize)) (z : Assignment (expN₀ * k)) :
    (expVertexInd k u).evalQ z = 0 ∨ (expVertexInd k u).evalQ z = 1 := by
  dsimp only [expVertexInd]
  split_ifs
  · rw [assignCodeInd_evalQ]
    split_ifs <;> simp
  · simp [QMLPoly.evalQ_zero]

/-- Syntactic degree of `expVertexInd k u` is at most `expVarBound = 193280` (`1 ≤ k`). -/
theorem expVertexInd_maxDeg_le {k : Nat} (hk : 1 ≤ k) (u : Fin (k * expBlockSize)) :
    (expVertexInd k u).maxDeg ≤ expVarBound := by
  dsimp only [expVertexInd]
  split_ifs
  · exact Nat.le_trans (assignCodeInd_maxDeg_le _ _) (varsOfBlock_length_le hk _)
  · simp [qmlPoly_maxDeg_zero]

/-- Degree bound for `substMono (expVertexInd k) m`: `≤ expVarBound * m.deg`. -/
private theorem substMono_exp_maxDeg_le {k : Nat} (hk : 1 ≤ k)
    (m : Monomial (k * expBlockSize)) :
    (substMono (expVertexInd k) m).maxDeg ≤ expVarBound * m.deg := by
  unfold substMono Monomial.deg
  induction m.vars with
  | nil => simp [QMLPoly.maxDeg_one]
  | cons v rest ih =>
      simp only [List.foldr_cons, List.length_cons, Nat.mul_succ]
      refine Nat.le_trans (QMLPoly.maxDeg_mul_le _ _) ?_
      have hv := expVertexInd_maxDeg_le hk v
      omega

/-- Syntactic degree of `substPoly (expVertexInd k) p` is at most `expVarBound * p.maxDeg`. -/
theorem substPoly_exp_maxDeg_le {k : Nat} (hk : 1 ≤ k) (p : QMLPoly (k * expBlockSize)) :
    (substPoly (expVertexInd k) p).maxDeg ≤ expVarBound * p.maxDeg := by
  unfold substPoly
  have h1 : ∀ (ts : List (Monomial (k * expBlockSize) × ℚ)),
      (∀ mc ∈ ts, mc.2 ≠ 0 → mc.1.deg ≤ p.maxDeg) →
      (ts.foldr (fun mc acc => ((substMono (expVertexInd k) mc.1).scale mc.2).add acc)
        (QMLPoly.zero (expN₀ * k))).maxDeg ≤ expVarBound * p.maxDeg := by
    intro ts hts
    induction ts with
    | nil => simp [qmlPoly_maxDeg_zero]
    | cons mc rest ih =>
        simp only [List.foldr_cons]
        refine Nat.le_trans (QMLPoly.maxDeg_add_le _ _) (Nat.max_le.mpr ⟨?_, ?_⟩)
        · by_cases hcz : mc.2 = 0
          · have hsc : (substMono (expVertexInd k) mc.1).scale mc.2 = QMLPoly.zero (expN₀ * k) := by
              unfold QMLPoly.scale QMLPoly.zero; simp [hcz]
            rw [hsc, qmlPoly_maxDeg_zero]
            exact Nat.zero_le _
          · refine Nat.le_trans (QMLPoly.maxDeg_scale_le _ _) ?_
            have h2 := substMono_exp_maxDeg_le hk mc.1
            have h3 := hts mc List.mem_cons_self hcz
            exact Nat.le_trans h2 (Nat.mul_le_mul_left _ h3)
        · exact ih fun x hx hnz => hts x (List.mem_cons_of_mem _ hx) hnz
  exact h1 p.terms fun mc hmc hnz => (QMLPoly.maxDeg_le_iff p p.maxDeg).mp (Nat.le_refl _) mc hmc hnz

/-- Combined `blockPolyFilter` + `substPoly (expVertexInd k)` syntactic degree bound:
`(substPoly (expVertexInd k) (blockPolyFilter p)).maxDeg ≤ expVarBound * polyDomainDeg blockDom p`. -/
theorem substPoly_blockFilter_maxDeg_le {k : Nat} (hk : 1 ≤ k)
    (b : Fin (2 * (expN₀ * k)) → Bool) (p : QMLPoly (k * expBlockSize)) :
    (substPoly (expVertexInd k) (blockPolyFilter p)).maxDeg ≤
      expVarBound * polyDomainDeg (blockDom (expanderPartiteGraph k b)) p :=
  Nat.le_trans (substPoly_exp_maxDeg_le hk (blockPolyFilter p))
    (Nat.mul_le_mul_left _ (blockPolyFilter_maxDeg_le b p))

private theorem exists_same_block_pair_of_not_nodup_map {α β : Type}
    (f : α → β) {xs : List α} (hnd : xs.Nodup) (hnot : ¬ (xs.map f).Nodup) :
    ∃ u ∈ xs, ∃ v ∈ xs, u ≠ v ∧ f u = f v := by
  induction xs with
  | nil => exact False.elim (hnot List.nodup_nil)
  | cons x rest ih =>
      obtain ⟨hx, hrest⟩ := List.nodup_cons.mp hnd
      by_cases hsub : (rest.map f).Nodup
      · rw [List.map_cons, List.nodup_cons] at hnot
        have hfx : f x ∈ rest.map f := by tauto
        obtain ⟨v, hv, hfv⟩ := List.mem_map.mp hfx
        exact ⟨x, List.mem_cons_self, v, List.mem_cons_of_mem _ hv,
          fun h => hx (h ▸ hv), hfv.symm⟩
      · obtain ⟨u, hu, v, hv, hne, heq⟩ := ih hrest hsub
        exact ⟨u, List.mem_cons_of_mem _ hu, v, List.mem_cons_of_mem _ hv, hne, heq⟩

private theorem list_prod_eq_zero_of_mem_zero {xs : List ℚ} (hz : (0 : ℚ) ∈ xs) :
    xs.prod = 0 := by
  induction xs with
  | nil => cases hz
  | cons x rest ih =>
      rw [List.prod_cons]
      rcases List.mem_cons.mp hz with rfl | hr
      · exact zero_mul _
      · rw [ih hr, mul_zero]

/-- Monomials mentioning two distinct vertices of the same block evaluate to `0` under `expVertexInd`. -/
theorem substMono_not_blockOneHot_evalQ {k : Nat} (m : Monomial (k * expBlockSize))
    (hnot : isBlockOneHotMono m = false) (z : Assignment (expN₀ * k)) :
    (substMono (expVertexInd k) m).evalQ z = 0 := by
  have hnd : ¬ (m.vars.map (vBlock k)).Nodup := by
    intro h
    have ht : isBlockOneHotMono m = true := by simp [isBlockOneHotMono, h]
    rw [ht] at hnot; cases hnot
  obtain ⟨u, hu, v, hv, huv, hblk⟩ :=
    exists_same_block_pair_of_not_nodup_map (vBlock k) (nodup_of_isMonoSorted m.sorted) hnd
  rw [substMono_evalQ]
  by_cases hzu : (expVertexInd k u).evalQ z = 0
  · exact list_prod_eq_zero_of_mem_zero (List.mem_map.mpr ⟨u, hu, hzu⟩)
  · by_cases hzv : (expVertexInd k v).evalQ z = 0
    · exact list_prod_eq_zero_of_mem_zero (List.mem_map.mpr ⟨v, hv, hzv⟩)
    · exfalso
      have h1u : (expVertexInd k u).evalQ z = 1 :=
        (expVertexInd_bool k u z).resolve_left hzu
      have h1v : (expVertexInd k v).evalQ z = 1 :=
        (expVertexInd_bool k v z).resolve_left hzv
      dsimp only [expVertexInd] at h1u h1v
      split_ifs at h1u with hvu
      · split_ifs at h1v with hvv
        · rw [assignCodeInd_evalQ] at h1u h1v
          split_ifs at h1u with hcu
          · split_ifs at h1v with hcv
            · apply vCode_ne_of_same_block huv hblk
              rw [hcu, hcv, hblk]
            · norm_num at h1v
          · norm_num at h1u
        · simp [QMLPoly.evalQ_zero] at h1v
      · simp [QMLPoly.evalQ_zero] at h1u

/-- Filtering to block-one-hot monomials preserves `substPoly (expVertexInd k)` evaluation everywhere. -/
theorem substPoly_blockFilter_evalQ {k : Nat} (p : QMLPoly (k * expBlockSize))
    (z : Assignment (expN₀ * k)) :
    (substPoly (expVertexInd k) (blockPolyFilter p)).evalQ z =
      (substPoly (expVertexInd k) p).evalQ z := by
  unfold substPoly blockPolyFilter
  suffices h : ∀ ts : List (Monomial (k * expBlockSize) × ℚ),
      ((ts.filter (fun mc => isBlockOneHotMono mc.1)).foldr
        (fun mc acc => ((substMono (expVertexInd k) mc.1).scale mc.2).add acc)
        (QMLPoly.zero (expN₀ * k))).evalQ z =
      (ts.foldr (fun mc acc => ((substMono (expVertexInd k) mc.1).scale mc.2).add acc)
        (QMLPoly.zero (expN₀ * k))).evalQ z from h p.terms
  intro ts
  induction ts with
  | nil => rfl
  | cons mc rest ih =>
      rw [List.filter_cons]
      by_cases hb : isBlockOneHotMono mc.1 = true
      · simp only [hb, ↓reduceIte, List.foldr_cons, QMLPoly.evalQ_add, ih]
      · have hbf : isBlockOneHotMono mc.1 = false := Bool.eq_false_iff.mpr hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.foldr_cons, QMLPoly.evalQ_add,
          QMLPoly.evalQ_scale, substMono_not_blockOneHot_evalQ mc.1 hbf z, mul_zero, zero_add]
        exact ih

private theorem list_map_sum_zero {α : Type} (xs : List α) (f : α → ℚ)
    (hall : ∀ y ∈ xs, f y = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      rw [List.map_cons, List.sum_cons, hall y List.mem_cons_self, zero_add]
      exact ih fun z hz => hall z (List.mem_cons_of_mem _ hz)

private theorem list_sum_unique_indicator {α : Type} {xs : List α} (hnd : xs.Nodup)
    (f : α → ℚ) {u₀ : α} (hu : u₀ ∈ xs) (hf1 : f u₀ = 1)
    (hf0 : ∀ v ∈ xs, v ≠ u₀ → f v = 0) :
    (xs.map f).sum = 1 := by
  induction xs with
  | nil => cases hu
  | cons x rest ih =>
      obtain ⟨hx, hr⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, List.sum_cons]
      by_cases hxu : x = u₀
      · subst hxu
        have hz : (rest.map f).sum = 0 :=
          list_map_sum_zero rest f fun y hy =>
            hf0 y (List.mem_cons_of_mem _ hy) (fun h => hx (h ▸ hy))
        rw [hf1, hz, add_zero]
      · have hu_rest : u₀ ∈ rest := (List.mem_cons.mp hu).resolve_left (Ne.symm hxu)
        have hfx : f x = 0 := hf0 x List.mem_cons_self hxu
        rw [hfx, zero_add]
        exact ih hr hu_rest (fun v hv hne => hf0 v (List.mem_cons_of_mem _ hv) hne)

private theorem substPoly_var_evalQ_local {n₁ n₂ : Nat} (σ : Fin n₁ → QMLPoly n₂)
    (v : Fin n₁) (a : Assignment n₂) :
    (substPoly σ (QMLPoly.var v)).evalQ a = (σ v).evalQ a := by
  simp [substPoly_evalQ, QMLPoly.var, ratSum_cons, ratSum_nil, substMono, Monomial.var]

private theorem substPoly_one_evalQ_local {n₁ n₂ : Nat} (σ : Fin n₁ → QMLPoly n₂)
    (a : Assignment n₂) : (substPoly σ (QMLPoly.one n₁)).evalQ a = 1 := by
  have h : QMLPoly.one n₁ = QMLPoly.const n₁ 1 := by
    unfold QMLPoly.one QMLPoly.const; simp
  rw [h, substPoly_const_evalQ]

/-- Each block-sum constraint `(3.3a)` evaluates to `0` everywhere under `expVertexInd`. -/
theorem substPoly_blockEqPoly_evalQ {k : Nat} (hk : 1 ≤ k)
    (b : Fin (2 * (expN₀ * k)) → Bool) (i : Fin k) (z : Assignment (expN₀ * k)) :
    (substPoly (expVertexInd k) (blockEqPoly (expanderPartiteGraph k b) i)).evalQ z = 0 := by
  let xs : List (Fin (k * expBlockSize)) :=
    (List.finRange (k * expBlockSize)).filter (fun v => vBlock k v == i)
  have hfold : ∀ ts : List (Fin (k * expBlockSize)),
      (substPoly (expVertexInd k) (ts.foldr (fun v acc => (QMLPoly.var v).add acc)
        (QMLPoly.const (k * expBlockSize) (-1)))).evalQ z =
      (ts.map (fun v => (expVertexInd k v).evalQ z)).sum - 1 := by
    intro ts
    induction ts with
    | nil =>
        rw [List.foldr_nil, substPoly_const_evalQ]
        simp
    | cons v rest ih =>
        rw [List.foldr_cons, substPoly_add_evalQ, ih, List.map_cons, List.sum_cons,
          substPoly_var_evalQ_local]
        ring
  change (substPoly (expVertexInd k) (xs.foldr (fun v acc => (QMLPoly.var v).add acc)
    (QMLPoly.const (k * expBlockSize) (-1)))).evalQ z = 0
  rw [hfold xs]
  have hlt_len : boolVecEncode z (varsOfBlock k i) < 2 ^ (varsOfBlock k i).length :=
    boolVecEncode_lt z (varsOfBlock k i)
  have hpow_le : 2 ^ (varsOfBlock k i).length ≤ expBlockSize := by
    rw [expBlockSize_eq]
    exact Nat.pow_le_pow_right (by omega) (varsOfBlock_length_le hk i)
  have hc_lt : boolVecEncode z (varsOfBlock k i) < expBlockSize :=
    Nat.lt_of_lt_of_le hlt_len hpow_le
  let u₀ : Fin (k * expBlockSize) :=
    mkExpVertex i (boolVecEncode z (varsOfBlock k i)) hc_lt
  have hnd : xs.Nodup := (List.nodup_finRange (k * expBlockSize)).filter _
  have hu₀_mem : u₀ ∈ xs := by
    dsimp only [xs]
    rw [List.mem_filter]
    refine ⟨List.mem_finRange u₀, ?_⟩
    dsimp only [u₀]
    rw [vBlock_mkExpVertex, beq_self_eq_true]
  have his_valid : isValidExpV k u₀ = true := by
    unfold isValidExpV
    have hvb : vBlock k u₀ = i := vBlock_mkExpVertex i _ hc_lt
    have hvc : vCode k u₀ = boolVecEncode z (varsOfBlock k i) := vCode_mkExpVertex i _ hc_lt
    rw [hvb, hvc]
    exact decide_eq_true hlt_len
  have hf1 : (expVertexInd k u₀).evalQ z = 1 := by
    unfold expVertexInd
    rw [his_valid]
    simp only [↓reduceIte]
    have hvb : vBlock k u₀ = i := vBlock_mkExpVertex i _ hc_lt
    have hvc : vCode k u₀ = boolVecEncode z (varsOfBlock k i) := vCode_mkExpVertex i _ hc_lt
    rw [hvb, hvc, assignCodeInd_evalQ]
    simp only [↓reduceIte]
  have hf0 : ∀ v ∈ xs, v ≠ u₀ → (expVertexInd k v).evalQ z = 0 := by
    intro v hv hne
    dsimp only [xs] at hv
    rw [List.mem_filter] at hv
    have hbv : vBlock k v = i := beq_iff_eq.mp hv.2
    have hbu : vBlock k u₀ = i := vBlock_mkExpVertex i _ hc_lt
    have hcne : vCode k v ≠ vCode k u₀ := vCode_ne_of_same_block hne (hbv.trans hbu.symm)
    have hvc0 : vCode k u₀ = boolVecEncode z (varsOfBlock k i) := vCode_mkExpVertex i _ hc_lt
    rw [hvc0] at hcne
    dsimp only [expVertexInd]
    split_ifs
    · rw [assignCodeInd_evalQ]
      have hne' : vCode k v ≠ boolVecEncode z (varsOfBlock k (vBlock k v)) := by
        rw [hbv]; exact hcne
      simp [hne']
    · exact QMLPoly.evalQ_zero z
  rw [list_sum_unique_indicator hnd (fun v => (expVertexInd k v).evalQ z) hu₀_mem hf1 hf0]
  ring

/-- Same-block distinct vertex indicators multiply to `0` everywhere. -/
theorem expVertexInd_sameBlock_mul_zero {k : Nat} {u v : Fin (k * expBlockSize)}
    (hne : u ≠ v) (hblk : vBlock k u = vBlock k v) (z : Assignment (expN₀ * k)) :
    (expVertexInd k u).evalQ z * (expVertexInd k v).evalQ z = 0 := by
  by_cases hzu : (expVertexInd k u).evalQ z = 0
  · rw [hzu, zero_mul]
  · by_cases hzv : (expVertexInd k v).evalQ z = 0
    · rw [hzv, mul_zero]
    · exfalso
      have h1u : (expVertexInd k u).evalQ z = 1 := (expVertexInd_bool k u z).resolve_left hzu
      have h1v : (expVertexInd k v).evalQ z = 1 := (expVertexInd_bool k v z).resolve_left hzv
      dsimp only [expVertexInd] at h1u h1v
      split_ifs at h1u
      · split_ifs at h1v
        · rw [assignCodeInd_evalQ] at h1u h1v
          split_ifs at h1u with hcu
          · split_ifs at h1v with hcv
            · apply vCode_ne_of_same_block hne hblk
              rw [hcu, hcv, hblk]
            · norm_num at h1v
          · norm_num at h1u
        · simp [QMLPoly.evalQ_zero] at h1v
      · simp [QMLPoly.evalQ_zero] at h1u

private theorem parityClausesAux_exists_falsified {n : Nat} (vs : List (Fin n)) (target : Bool)
    (a : Assignment n) (hne : xorList a vs ≠ target) :
    ∃ C ∈ parityClausesAux vs target, C.eval a = false := by
  induction vs generalizing target with
  | nil =>
      dsimp only [xorList] at hne
      cases target
      · exact False.elim (hne rfl)
      · exact ⟨[], by simp [parityClausesAux], rfl⟩
  | cons v rest ih =>
      dsimp only [xorList] at hne
      by_cases hav : a v = true
      · have hne' : xorList a rest ≠ !target := by
          rw [hav, Bool.true_xor] at hne
          intro heq
          rw [heq] at hne
          cases target <;> exact hne rfl
        obtain ⟨C, hCm, hCe⟩ := ih (!target) hne'
        refine ⟨⟨v, false⟩ :: C, ?_, ?_⟩
        · dsimp only [parityClausesAux]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨C, hCm, rfl⟩)
        · change (Lit.eval ⟨v, false⟩ a || C.eval a) = false
          rw [Lit.eval, hav, hCe]; rfl
      · have havf : a v = false := Bool.eq_false_iff.mpr hav
        have hne' : xorList a rest ≠ target := by
          rw [havf, Bool.false_xor] at hne; exact hne
        obtain ⟨C, hCm, hCe⟩ := ih target hne'
        refine ⟨⟨v, true⟩ :: C, ?_, ?_⟩
        · dsimp only [parityClausesAux]
          exact List.mem_append_right _ (List.mem_map.mpr ⟨C, hCm, rfl⟩)
        · change (Lit.eval ⟨v, true⟩ a || C.eval a) = false
          rw [Lit.eval, havf, hCe]; rfl

private theorem parityClausesAux_vars_subset_local {n : Nat} (vs : List (Fin n)) (target : Bool)
    {C : Clause n} (hC : C ∈ parityClausesAux vs target) : ∀ l ∈ C, l.var ∈ vs := by
  induction vs generalizing target C with
  | nil =>
      cases target <;> simp only [parityClausesAux] at hC
      · cases hC
      · rcases List.mem_singleton.mp hC with rfl; intro _ h; cases h
  | cons v rest ih =>
      simp only [parityClausesAux, List.mem_append, List.mem_map] at hC
      rcases hC with ⟨C', hCm, rfl⟩ | ⟨C', hCm, rfl⟩ <;>
      · intro l hl
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih _ hCm l hl')

private theorem clause_eval_false_of_agree {n : Nat} {C : Clause n} {S : List (Fin n)}
    (hsub : ∀ l ∈ C, l.var ∈ S) {a z : Assignment n} (hag : ∀ w ∈ S, z w = a w)
    (hf : C.eval a = false) : C.eval z = false := by
  rw [Bool.eq_false_iff]
  intro ht
  rw [Clause.eval, List.any_eq_true] at ht
  obtain ⟨l, hl, hle⟩ := ht
  have hl_eq : l.eval a = true := by
    dsimp only [Lit.eval] at hle ⊢
    rw [← hag l.var (hsub l hl)]
    exact hle
  have hct : C.eval a = true := List.any_eq_true.mpr ⟨l, hl, hl_eq⟩
  rw [hct] at hf; cases hf

private theorem qmlPoly_ofClause_evalQ_neg_one_of_false {n : Nat} {C : Clause n} {z : Assignment n}
    (hf : C.eval z = false) : (QMLPoly.ofClause C).evalQ z = -1 := by
  unfold QMLPoly.ofClause clausePoly
  rw [QMLPoly.evalQ_ofMLPoly, MLPoly.eval_eq_of_equiv (MLPoly.compress_equiv _)]
  rw [MLPoly.eval_add, MLPoly.eval_const]
  have hsum : ∀ (ls : Clause n), ls.eval z = false →
      (ls.foldr (fun l acc => (litPoly l).add acc) (MLPoly.zero n)).eval z = 0 := by
    intro ls hls
    induction ls with
    | nil => simp [MLPoly.eval_zero]
    | cons l rest ih =>
        change (Lit.eval l z || Clause.eval rest z) = false at hls
        have hfalse : Lit.eval l z = false ∧ Clause.eval rest z = false :=
          Bool.or_eq_false_iff.mp hls
        rw [List.foldr_cons, MLPoly.eval_add, litPoly_eval, hfalse.1, ih hfalse.2]
        rfl
  rw [hsum C hf]
  norm_num

private theorem expVertexInd_implies_vertexAssign {k : Nat} {u : Fin (k * expBlockSize)}
    {z : Assignment (expN₀ * k)} (h1 : (expVertexInd k u).evalQ z = 1)
    {w : Fin (expN₀ * k)} (hw : w ∈ varsOfBlock k (vBlock k u)) :
    z w = vertexAssign k u w := by
  dsimp only [expVertexInd] at h1
  split_ifs at h1
  · rw [assignCodeInd_evalQ] at h1
    split_ifs at h1 with hc
    · dsimp only [vertexAssign]
      rw [hc, boolVecDecode_encode z (nodup_varsOfBlock k (vBlock k u)) hw]
    · norm_num at h1
  · simp [QMLPoly.evalQ_zero] at h1

private theorem qmlPoly_ofClause_two_neg_evalQ {n₁ n₂ : Nat} (u v : Fin n₁)
    (σ : Fin n₁ → QMLPoly n₂) {a : Assignment n₂}
    (hbu : (σ u).evalQ a = 0 ∨ (σ u).evalQ a = 1)
    (hbv : (σ v).evalQ a = 0 ∨ (σ v).evalQ a = 1) :
    (substPoly σ (QMLPoly.ofClause [⟨u, false⟩, ⟨v, false⟩])).evalQ a =
      1 - (σ u).evalQ a - (σ v).evalQ a := by
  have heq : (QMLPoly.ofClause [⟨u, false⟩, ⟨v, false⟩]).Equiv
      ((QMLPoly.one n₁).sub ((QMLPoly.var u).add (QMLPoly.var v))) := by
    apply qmlPoly_equiv_of_evalQ_eq
    intro b
    unfold QMLPoly.ofClause clausePoly
    rw [QMLPoly.evalQ_ofMLPoly, MLPoly.eval_eq_of_equiv (MLPoly.compress_equiv _)]
    simp only [List.foldr_cons, List.foldr_nil, MLPoly.eval_add, MLPoly.eval_zero, MLPoly.eval_const,
      litPoly_eval, Lit.eval, QMLPoly.sub, QMLPoly.neg, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
      QMLPoly.evalQ_one, qmlPoly_evalQ_var_local]
    by_cases hu : b u = true <;> by_cases hv : b v = true <;> simp [hu, hv]
  rw [substPoly_evalQ_of_equiv σ heq a, QMLPoly.sub, QMLPoly.neg, substPoly_add_evalQ,
    substPoly_scale_evalQ, substPoly_add_evalQ, substPoly_one_evalQ_local,
    substPoly_var_evalQ_local, substPoly_var_evalQ_local]
  rcases hbu with hu | hu <;> rcases hbv with hv | hv <;> simp [hu, hv]

private theorem qmlPoly_maxDeg_sub_le_local {n : Nat} (p q : QMLPoly n) :
    (p.sub q).maxDeg ≤ max p.maxDeg q.maxDeg := by
  unfold QMLPoly.sub QMLPoly.neg
  refine Nat.le_trans (QMLPoly.maxDeg_add_le p _) ?_
  exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
    Nat.le_trans (QMLPoly.maxDeg_scale_le _ q) (Nat.le_max_right _ _)⟩

private theorem filter_split_length_eq {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      rw [List.filter_cons, List.filter_cons]
      cases p x <;> simp <;> omega

private theorem substPoly_zero_evalQ {n₁ n₂ : Nat} (σ : Fin n₁ → QMLPoly n₂)
    (a : Assignment n₂) : (substPoly σ (QMLPoly.zero n₁)).evalQ a = 0 := by
  simp [substPoly, QMLPoly.zero, QMLPoly.evalQ]

private theorem sosCombPoly_append_evalQ {n : Nat}
    (s₁ s₂ : List (SoSSquareTerm n)) (a₁ a₂ : List (SoSAxiomTerm n)) (z : Assignment n) :
    (sosCombPoly (s₁ ++ s₂) (a₁ ++ a₂)).evalQ z =
      (sosCombPoly s₁ a₁).evalQ z + (sosCombPoly s₂ a₂).evalQ z := by
  have hsq : ∀ l₁ l₂ : List (SoSSquareTerm n),
      ((l₁ ++ l₂).foldr (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc)
        (QMLPoly.zero n)).evalQ z =
      (l₁.foldr (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc) (QMLPoly.zero n)).evalQ z +
        (l₂.foldr (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc)
          (QMLPoly.zero n)).evalQ z := by
    intro l₁ l₂
    induction l₁ with
    | nil => simp
    | cons t rest ih =>
        simp only [List.cons_append, List.foldr_cons, QMLPoly.evalQ_add, ih]
        ring
  have hax : ∀ l₁ l₂ : List (SoSAxiomTerm n),
      ((l₁ ++ l₂).foldr
        (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
        (QMLPoly.zero n)).evalQ z =
      (l₁.foldr
        (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
        (QMLPoly.zero n)).evalQ z +
        (l₂.foldr
          (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
          (QMLPoly.zero n)).evalQ z := by
    intro l₁ l₂
    induction l₁ with
    | nil => simp
    | cons t rest ih =>
        simp only [List.cons_append, List.foldr_cons, QMLPoly.evalQ_add, ih]
        ring
  unfold sosCombPoly
  rw [QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add, hsq, hax]
  ring

/-- **Generalized `(3.10)` Parity-Clause Decomposition (`[TR15-E4]`):**
any cross-block non-edge axiom `t : SoSAxiomTerm (k * expBlockSize)` (`vBlock k u ≠ vBlock k v`
and `adj u v = false`) translates under `expVertexInd` into explicit `SoS` squares and at most one
width-`≤ 8` parity axiom term of `f2LinearSystemCNF (explicitExpanderMat (12080 * k)) b`, with every
resulting term's degree bounded by `2 * r.maxDeg + 2 * expVarBound` (`≤ expVarBound * π'.domainDeg`). -/
theorem expPair_nonEdge_decomp {k : Nat} (hk : 1 ≤ k) (b : Fin (2 * (expN₀ * k)) → Bool)
    (t : SoSAxiomTerm (k * expBlockSize)) (u v : Fin (k * expBlockSize))
    (hcl : t.clause = [⟨u, false⟩, ⟨v, false⟩])
    (hblk_ne : vBlock k u ≠ vBlock k v)
    (hnon : (expanderPartiteGraph k b).adj u v = false) :
    let r := substPoly (expVertexInd k) (blockPolyFilter t.mult)
    ∃ (sqs : List (SoSSquareTerm (expN₀ * k))) (axs : List (SoSAxiomTerm (expN₀ * k))),
      (∀ s ∈ sqs, 2 * s.poly.maxDeg ≤ 2 * r.maxDeg + 2 * expVarBound) ∧
      (∀ a ∈ axs, a.clause ∈ f2LinearSystemCNF (explicitExpanderMat (expN₀ * k)) b ∧
        2 * a.mult.maxDeg + clauseAxDeg a.clause ≤ 2 * r.maxDeg + 17) ∧
      ∀ z : Assignment (expN₀ * k),
        (substPoly (expVertexInd k) (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale
          t.coeff)).evalQ z = (sosCombPoly sqs axs).evalQ z := by
  let r := substPoly (expVertexInd k) (blockPolyFilter t.mult)
  have hsub_u_deg : ∀ f : QMLPoly (expN₀ * k), f.maxDeg ≤ expVarBound →
      (r.mul (f.sub (expVertexInd k u))).maxDeg ≤ r.maxDeg + expVarBound := fun f hf =>
    Nat.le_trans (QMLPoly.maxDeg_mul_le _ _) (Nat.add_le_add_left
      (Nat.le_trans (qmlPoly_maxDeg_sub_le_local f (expVertexInd k u))
        (Nat.max_le.mpr ⟨hf, expVertexInd_maxDeg_le hk u⟩)) _)
  have hsub_v_deg : ∀ f : QMLPoly (expN₀ * k), f.maxDeg ≤ expVarBound →
      (r.mul (f.sub (expVertexInd k v))).maxDeg ≤ r.maxDeg + expVarBound := fun f hf =>
    Nat.le_trans (QMLPoly.maxDeg_mul_le _ _) (Nat.add_le_add_left
      (Nat.le_trans (qmlPoly_maxDeg_sub_le_local f (expVertexInd k v))
        (Nat.max_le.mpr ⟨hf, expVertexInd_maxDeg_le hk v⟩)) _)
  have hlhs_eval : ∀ z : Assignment (expN₀ * k),
      (substPoly (expVertexInd k) (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale
        t.coeff)).evalQ z =
      t.coeff * (r.evalQ z * r.evalQ z) *
        (1 - (expVertexInd k u).evalQ z - (expVertexInd k v).evalQ z) := by
    intro z
    rw [substPoly_scale_evalQ, substPoly_mul_evalQ _ _ _ z (fun w => expVertexInd_bool k w z),
      substPoly_mul_evalQ _ _ _ z (fun w => expVertexInd_bool k w z),
      ← substPoly_blockFilter_evalQ t.mult z, hcl,
      qmlPoly_ofClause_two_neg_evalQ u v (expVertexInd k)
        (expVertexInd_bool k u z) (expVertexInd_bool k v z)]
    ring
  by_cases hvu : isValidExpV k u = false
  · have hδu : ∀ z, (expVertexInd k u).evalQ z = 0 := fun z => by
      simp [expVertexInd, hvu, QMLPoly.evalQ_zero]
    let q := r.mul ((QMLPoly.one (expN₀ * k)).sub (expVertexInd k v))
    refine ⟨[⟨t.coeff, t.coeff_nonneg, q⟩], [], ?_, (fun _ h => nomatch h), fun z => ?_⟩
    · intro s hs
      rcases List.mem_singleton.mp hs with rfl
      have hq : q.maxDeg ≤ r.maxDeg + expVarBound := by
        refine Nat.le_trans (QMLPoly.maxDeg_mul_le _ _) (Nat.add_le_add_left ?_ _)
        exact Nat.le_trans (qmlPoly_maxDeg_sub_le_local _ _)
          (Nat.max_le.mpr ⟨by simp, expVertexInd_maxDeg_le hk v⟩)
      dsimp only [r] at hq
      dsimp only; omega
    · rw [hlhs_eval z, hδu z]
      simp only [sosCombPoly, List.foldr_cons, List.foldr_nil, QMLPoly.evalQ_zero, add_zero,
        QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul, q, QMLPoly.sub,
        QMLPoly.neg, QMLPoly.evalQ_one]
      rcases expVertexInd_bool k v z with hv0 | hv1
      · simp [hv0]
      · simp [hv1]
  · have hvut : isValidExpV k u = true := Bool.eq_true_of_not_eq_false hvu
    by_cases hvv : isValidExpV k v = false
    · have hδv : ∀ z, (expVertexInd k v).evalQ z = 0 := fun z => by
        simp [expVertexInd, hvv, QMLPoly.evalQ_zero]
      let q := r.mul ((QMLPoly.one (expN₀ * k)).sub (expVertexInd k u))
      refine ⟨[⟨t.coeff, t.coeff_nonneg, q⟩], [], ?_, (fun _ h => nomatch h), fun z => ?_⟩
      · intro s hs
        rcases List.mem_singleton.mp hs with rfl
        have hq : q.maxDeg ≤ r.maxDeg + expVarBound := by
          refine Nat.le_trans (QMLPoly.maxDeg_mul_le _ _) (Nat.add_le_add_left ?_ _)
          exact Nat.le_trans (qmlPoly_maxDeg_sub_le_local _ _)
            (Nat.max_le.mpr ⟨by simp, expVertexInd_maxDeg_le hk u⟩)
        dsimp only [r] at hq
        dsimp only; omega
      · rw [hlhs_eval z, hδv z]
        simp only [sosCombPoly, List.foldr_cons, List.foldr_nil, QMLPoly.evalQ_zero, add_zero,
          QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul, q, QMLPoly.sub,
          QMLPoly.neg, QMLPoly.evalQ_one]
        rcases expVertexInd_bool k u z with hu0 | hu1
        · simp [hu0]
        · simp [hu1]
    · have hvvt : isValidExpV k v = true := Bool.eq_true_of_not_eq_false hvv
      by_cases hag : expVertsAgree k u v = false
      · have hnot_ag : ¬ ∀ w ∈ varsOfBlock k (vBlock k u),
            w ∈ varsOfBlock k (vBlock k v) → vertexAssign k u w = vertexAssign k v w := by
          intro hall
          have htrue : expVertsAgree k u v = true := by
            simp only [expVertsAgree, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
              beq_iff_eq]
            intro w hw
            by_cases hwv : w ∈ varsOfBlock k (vBlock k v)
            · exact Or.inr (hall w hw hwv)
            · exact Or.inl (Bool.eq_false_iff.mpr (fun hm => hwv (elemBool_eq_true_iff.mp hm)))
          rw [htrue] at hag; cases hag
        push Not at hnot_ag
        obtain ⟨w, hwu, hwv, hne_w⟩ := hnot_ag
        let f_u : QMLPoly (expN₀ * k) :=
          if vertexAssign k u w then QMLPoly.var w else (QMLPoly.one (expN₀ * k)).sub (QMLPoly.var w)
        let f_v : QMLPoly (expN₀ * k) :=
          if vertexAssign k v w then QMLPoly.var w else (QMLPoly.one (expN₀ * k)).sub (QMLPoly.var w)
        have hfu_deg : f_u.maxDeg ≤ expVarBound := by
          have h1 : f_u.maxDeg ≤ 1 := by
            dsimp only [f_u]
            split_ifs
            · exact maxDeg_var_le_one_local w
            · refine Nat.le_trans (qmlPoly_maxDeg_sub_le_local _ _) (Nat.max_le.mpr ⟨by simp,
                maxDeg_var_le_one_local w⟩)
          have hbound : 1 ≤ expVarBound := by decide
          omega
        have hfv_deg : f_v.maxDeg ≤ expVarBound := by
          have h1 : f_v.maxDeg ≤ 1 := by
            dsimp only [f_v]
            split_ifs
            · exact maxDeg_var_le_one_local w
            · refine Nat.le_trans (qmlPoly_maxDeg_sub_le_local _ _) (Nat.max_le.mpr ⟨by simp,
                maxDeg_var_le_one_local w⟩)
          have hbound : 1 ≤ expVarBound := by decide
          omega
        let qu := r.mul (f_u.sub (expVertexInd k u))
        let qv := r.mul (f_v.sub (expVertexInd k v))
        refine ⟨[⟨t.coeff, t.coeff_nonneg, qu⟩, ⟨t.coeff, t.coeff_nonneg, qv⟩], [],
          ?_, (fun _ h => nomatch h), fun z => ?_⟩
        · intro s hs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl
          · have h1 : qu.maxDeg ≤ r.maxDeg + expVarBound := hsub_u_deg f_u hfu_deg
            dsimp only [r] at h1
            dsimp only; omega
          · have h1 : qv.maxDeg ≤ r.maxDeg + expVarBound := hsub_v_deg f_v hfv_deg
            dsimp only [r] at h1
            dsimp only; omega
        · have hfu_eval : f_u.evalQ z = if z w = vertexAssign k u w then 1 else 0 := by
            dsimp only [f_u]
            cases huw : vertexAssign k u w <;> cases hzw : z w <;>
              simp [hzw, QMLPoly.sub, QMLPoly.neg, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
                QMLPoly.evalQ_one, qmlPoly_evalQ_var_local]
          have hfv_eval : f_v.evalQ z = if z w = vertexAssign k v w then 1 else 0 := by
            dsimp only [f_v]
            cases hvw : vertexAssign k v w <;> cases hzw : z w <;>
              simp [hzw, QMLPoly.sub, QMLPoly.neg, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
                QMLPoly.evalQ_one, qmlPoly_evalQ_var_local]
          have hsum_f : f_u.evalQ z + f_v.evalQ z = 1 := by
            rw [hfu_eval, hfv_eval]
            cases huw : vertexAssign k u w <;> cases hvw : vertexAssign k v w
            · exact False.elim (hne_w (huw.trans hvw.symm))
            · cases z w <;> simp
            · cases z w <;> simp
            · exact False.elim (hne_w (huw.trans hvw.symm))
          rw [hlhs_eval z]
          simp only [sosCombPoly, List.foldr_cons, List.foldr_nil, QMLPoly.evalQ_zero, add_zero,
            QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul, qu, qv, QMLPoly.sub,
            QMLPoly.neg]
          rcases expVertexInd_bool k u z with hu0 | hu1 <;>
            rcases expVertexInd_bool k v z with hv0 | hv1
          · simp only [hu0, hv0]
            rcases (by rw [hfu_eval]; split_ifs <;> simp :
                f_u.evalQ z = 0 ∨ f_u.evalQ z = 1) with hfu0 | hfu1 <;>
              have hfv_val : f_v.evalQ z = 1 - f_u.evalQ z := by linarith
            · simp [hfu0, hfv_val]
            · simp [hfu1, hfv_val]
          · have hzv : z w = vertexAssign k v w := expVertexInd_implies_vertexAssign hv1 hwv
            have hfv1 : f_v.evalQ z = 1 := by rw [hfv_eval]; simp [hzv]
            have hfu0 : f_u.evalQ z = 0 := by linarith
            simp [hu0, hv1, hfu0, hfv1]
          · have hzu : z w = vertexAssign k u w := expVertexInd_implies_vertexAssign hu1 hwu
            have hfu1 : f_u.evalQ z = 1 := by rw [hfu_eval]; simp [hzu]
            have hfv0 : f_v.evalQ z = 0 := by linarith
            simp [hu1, hv0, hfu1, hfv0]
          · exfalso
            have hzu : z w = vertexAssign k u w := expVertexInd_implies_vertexAssign hu1 hwu
            have hzv : z w = vertexAssign k v w := expVertexInd_implies_vertexAssign hv1 hwv
            exact hne_w (hzu.symm.trans hzv)
      · have hagt : expVertsAgree k u v = true := Bool.eq_true_of_not_eq_false hag
        have hrowsf : expPairRowsOk k b u v = false := by
          by_contra hnt
          have hrt : expPairRowsOk k b u v = true := Bool.eq_true_of_not_eq_false hnt
          have hadj : (expanderPartiteGraph k b).adj u v = true := by
            dsimp only [expanderPartiteGraph]
            simp [bne_iff_ne.mpr hblk_ne, hvut, hvvt, hagt, hrt]
          rw [hadj] at hnon; cases hnon
        have hnot_rows : ¬ ∀ r0 : Fin (2 * (expN₀ * k)),
            (∀ w ∈ rowSupport (explicitExpanderMat (expN₀ * k)) r0,
              w ∈ varsOfBlock k (vBlock k u) ∨ w ∈ varsOfBlock k (vBlock k v)) →
              xorList (expCombineAssign k u v) (rowSupport (explicitExpanderMat (expN₀ * k)) r0) =
                b r0 := by
          intro hall
          have hrt : expPairRowsOk k b u v = true := (expPairRowsOk_eq_true_iff k b u v).mpr hall
          rw [hrt] at hrowsf; cases hrowsf
        push Not at hnot_rows
        obtain ⟨row, hsupp, hxor_ne⟩ := hnot_rows
        let S := rowSupport (explicitExpanderMat (expN₀ * k)) row
        obtain ⟨C, hCm, hCe⟩ := parityClausesAux_exists_falsified S (b row)
          (expCombineAssign k u v) hxor_ne
        let S_u := S.filter (fun w => elemBool w (varsOfBlock k (vBlock k u)))
        let S_v := S.filter (fun w => !elemBool w (varsOfBlock k (vBlock k u)))
        let f_u := assignListInd (vertexAssign k u) S_u
        let f_v := assignListInd (vertexAssign k v) S_v
        have hwt : S.length ≤ 8 := explicitExpanderMat_rowWeight_le_8 (expN₀ * k)
          (by dsimp only [expN₀]; omega) row
        have hsplit : S_u.length + S_v.length = S.length :=
          filter_split_length_eq (fun w => elemBool w (varsOfBlock k (vBlock k u))) S
        have h8_bound : 8 ≤ expVarBound := by decide
        have hfu_deg : f_u.maxDeg ≤ expVarBound :=
          Nat.le_trans (assignListInd_maxDeg_le _ _) (by omega)
        have hfv_deg : f_v.maxDeg ≤ expVarBound :=
          Nat.le_trans (assignListInd_maxDeg_le _ _) (by omega)
        let q1 := r.mul (((QMLPoly.one (expN₀ * k)).sub f_u).sub f_v)
        let q2 := r.mul (f_u.sub (expVertexInd k u))
        let q3 := r.mul (f_v.sub (expVertexInd k v))
        let rf := r.mul (f_u.mul f_v)
        refine ⟨[⟨t.coeff, t.coeff_nonneg, q1⟩, ⟨t.coeff, t.coeff_nonneg, q2⟩,
            ⟨t.coeff, t.coeff_nonneg, q3⟩],
          [⟨2 * t.coeff, mul_nonneg (by norm_num) t.coeff_nonneg, rf, C⟩], ?_, ?_, fun z => ?_⟩
        · intro s hs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl
          · have h1 : (((QMLPoly.one (expN₀ * k)).sub f_u).sub f_v).maxDeg ≤ expVarBound := by
              refine Nat.le_trans (qmlPoly_maxDeg_sub_le_local _ _) (Nat.max_le.mpr ⟨?_, hfv_deg⟩)
              exact Nat.le_trans (qmlPoly_maxDeg_sub_le_local _ _) (Nat.max_le.mpr ⟨by simp, hfu_deg⟩)
            have h2 : q1.maxDeg ≤ r.maxDeg + expVarBound :=
              Nat.le_trans (QMLPoly.maxDeg_mul_le r _) (Nat.add_le_add_left h1 _)
            dsimp only [r] at h2
            dsimp only; omega
          · have h2 : q2.maxDeg ≤ r.maxDeg + expVarBound := hsub_u_deg f_u hfu_deg
            dsimp only [r] at h2
            dsimp only; omega
          · have h2 : q3.maxDeg ≤ r.maxDeg + expVarBound := hsub_v_deg f_v hfv_deg
            dsimp only [r] at h2
            dsimp only; omega
        · intro a ha
          rcases List.mem_singleton.mp ha with rfl
          refine ⟨List.mem_flatMap.mpr ⟨row, List.mem_finRange row, hCm⟩, ?_⟩
          have hrf : rf.maxDeg ≤ r.maxDeg + 8 := by
            refine Nat.le_trans (QMLPoly.maxDeg_mul_le _ _) (Nat.add_le_add_left ?_ _)
            refine Nat.le_trans (QMLPoly.maxDeg_mul_le _ _) ?_
            have d1 : f_u.maxDeg ≤ S_u.length := assignListInd_maxDeg_le _ _
            have d2 : f_v.maxDeg ≤ S_v.length := assignListInd_maxDeg_le _ _
            omega
          dsimp only [r] at hrf
          have haxd : clauseAxDeg C ≤ 1 := by
            dsimp only [clauseAxDeg]
            split_ifs <;> omega
          dsimp only; omega
        · rw [hlhs_eval z]
          have hδu_impl : (expVertexInd k u).evalQ z = 1 →
              ∀ w ∈ S_u, z w = vertexAssign k u w := fun h1 w hw => by
            have hwu : w ∈ varsOfBlock k (vBlock k u) :=
              elemBool_eq_true_iff.mp (List.mem_filter.mp hw).2
            exact expVertexInd_implies_vertexAssign h1 hwu
          have hδv_impl : (expVertexInd k v).evalQ z = 1 →
              ∀ w ∈ S_v, z w = vertexAssign k v w := fun h1 w hw => by
            have hf := List.mem_filter.mp hw
            have hnu : w ∉ varsOfBlock k (vBlock k u) := fun hm => by
              have hb : elemBool w (varsOfBlock k (vBlock k u)) = true := elemBool_eq_true_iff.mpr hm
              have hnotb := hf.2
              rw [hb] at hnotb; cases hnotb
            have hwv : w ∈ varsOfBlock k (vBlock k v) := (hsupp w hf.1).resolve_left hnu
            exact expVertexInd_implies_vertexAssign h1 hwv
          have hboth_impl : (∀ w ∈ S_u, z w = vertexAssign k u w) →
              (∀ w ∈ S_v, z w = vertexAssign k v w) →
              (QMLPoly.ofClause C).evalQ z = -1 := fun hzu hzv => by
            apply qmlPoly_ofClause_evalQ_neg_one_of_false
            refine clause_eval_false_of_agree (parityClausesAux_vars_subset_local S (b row) hCm)
              (fun w hw => ?_) hCe
            dsimp only [expCombineAssign]
            by_cases hbu : elemBool w (varsOfBlock k (vBlock k u)) = true
            · simp only [hbu, ↓reduceIte]
              exact hzu w (List.mem_filter.mpr ⟨hw, hbu⟩)
            · have hbf : elemBool w (varsOfBlock k (vBlock k u)) = false := Bool.eq_false_iff.mpr hbu
              simp only [hbf, Bool.false_eq_true, ↓reduceIte]
              exact hzv w (List.mem_filter.mpr ⟨hw, by simp [hbf]⟩)
          have hfu_bool : f_u.evalQ z = 0 ∨ f_u.evalQ z = 1 := by
            dsimp only [f_u]; rw [assignListInd_evalQ]; split_ifs <;> simp
          have hfv_bool : f_v.evalQ z = 0 ∨ f_v.evalQ z = 1 := by
            dsimp only [f_v]; rw [assignListInd_evalQ]; split_ifs <;> simp
          have hδu_impl' : (expVertexInd k u).evalQ z = 1 → f_u.evalQ z = 1 := by
            intro h1
            dsimp only [f_u]; rw [assignListInd_evalQ]
            split_ifs with h
            · rfl
            · exact False.elim (h (hδu_impl h1))
          have hδv_impl' : (expVertexInd k v).evalQ z = 1 → f_v.evalQ z = 1 := by
            intro h1
            dsimp only [f_v]; rw [assignListInd_evalQ]
            split_ifs with h
            · rfl
            · exact False.elim (h (hδv_impl h1))
          have hboth_impl' : f_u.evalQ z = 1 → f_v.evalQ z = 1 →
              (QMLPoly.ofClause C).evalQ z = -1 := by
            intro hfu1 hfv1
            apply hboth_impl
            · dsimp only [f_u] at hfu1; rw [assignListInd_evalQ] at hfu1
              split_ifs at hfu1 with h
              · exact h
              · norm_num at hfu1
            · dsimp only [f_v] at hfv1; rw [assignListInd_evalQ] at hfv1
              split_ifs at hfv1 with h
              · exact h
              · norm_num at hfv1
          simp only [sosCombPoly, List.foldr_cons, List.foldr_nil, QMLPoly.evalQ_zero, add_zero,
            QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul, q1, q2, q3, rf,
            QMLPoly.sub, QMLPoly.neg, QMLPoly.evalQ_one]
          rcases expVertexInd_bool k u z with hu0 | hu1 <;>
            rcases expVertexInd_bool k v z with hv0 | hv1 <;>
            rcases hfu_bool with hfu0 | hfu1 <;>
            rcases hfv_bool with hfv0 | hfv1
          · simp [hu0, hv0, hfu0, hfv0]
          · simp [hu0, hv0, hfu0, hfv1]
          · simp [hu0, hv0, hfu1, hfv0]
          · simp [hu0, hv0, hfu1, hfv1, hboth_impl' hfu1 hfv1]; ring
          · exact False.elim (by have := hδv_impl' hv1; linarith)
          · simp [hu0, hv1, hfu0, hfv1]
          · exact False.elim (by have := hδv_impl' hv1; linarith)
          · simp [hu0, hv1, hfu1, hfv1, hboth_impl' hfu1 hfv1]; ring
          · exact False.elim (by have := hδu_impl' hu1; linarith)
          · exact False.elim (by have := hδu_impl' hu1; linarith)
          · simp [hu1, hv0, hfu1, hfv0]
          · simp [hu1, hv0, hfu1, hfv1, hboth_impl' hfu1 hfv1]; ring
          · exact False.elim (by have := hδu_impl' hu1; linarith)
          · exact False.elim (by have := hδu_impl' hu1; linarith)
          · exact False.elim (by have := hδv_impl' hv1; linarith)
          · simp [hu1, hv1, hfu1, hfv1, hboth_impl' hfu1 hfv1]; ring

/-! ## Section 4: `Lemma 3.8`, `Theorem 3.9`, & `k`-Clique `DAGRes` Separation -/

private theorem block_axTerm_clause_spec {k : Nat} (G : PartiteGraph k)
    (π' : BlockSoSProof G) {t : SoSAxiomTerm G.numV} (ht : t ∈ π'.axTerms) :
    ∃ u v : Fin G.numV, t.clause = [⟨u, false⟩, ⟨v, false⟩] ∧ G.blockOf u ≠ G.blockOf v ∧
      G.adj u v = false := by
  have hval := List.all_eq_true.mp π'.ax_valid t ht
  cases hc : t.clause with
  | nil => simp [hc] at hval
  | cons l1 ls1 =>
      cases ls1 with
      | nil => simp [hc] at hval
      | cons l2 ls2 =>
          cases ls2 with
          | cons _ _ => simp [hc] at hval
          | nil =>
              rcases l1 with ⟨u, s1⟩; rcases l2 with ⟨v, s2⟩
              cases s1 <;> cases s2 <;> simp [hc] at hval
              exact ⟨u, v, rfl, hval.1, hval.2⟩

private theorem expAxTerms_decomp_list {k : Nat} (hk : 1 ≤ k) (b : Fin (2 * (expN₀ * k)) → Bool)
    (axTs : List (SoSAxiomTerm (k * expBlockSize)))
    (hvalid : ∀ t ∈ axTs, ∃ u v, t.clause = [⟨u, false⟩, ⟨v, false⟩] ∧
      vBlock k u ≠ vBlock k v ∧ (expanderPartiteGraph k b).adj u v = false)
    (D : Nat) (hdeg : ∀ t ∈ axTs,
      2 * polyDomainDeg (blockDom (expanderPartiteGraph k b)) t.mult + 2 ≤ D) :
    ∃ (sqs : List (SoSSquareTerm (expN₀ * k))) (axs : List (SoSAxiomTerm (expN₀ * k))),
      (∀ s ∈ sqs, 2 * s.poly.maxDeg ≤ expVarBound * D) ∧
      (∀ a ∈ axs, a.clause ∈ f2LinearSystemCNF (explicitExpanderMat (expN₀ * k)) b ∧
        2 * a.mult.maxDeg + clauseAxDeg a.clause ≤ expVarBound * D) ∧
      ∀ z : Assignment (expN₀ * k),
        (substPoly (expVertexInd k)
          (axTs.foldr (fun t acc =>
            (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
            (QMLPoly.zero (k * expBlockSize)))).evalQ z =
        (sosCombPoly sqs axs).evalQ z := by
  induction axTs with
  | nil =>
      refine ⟨[], [], (fun _ h => nomatch h), (fun _ h => nomatch h), fun z => ?_⟩
      simp [substPoly_zero_evalQ, sosCombPoly]
  | cons t rest ih =>
      obtain ⟨u, v, hcl, hblk_ne, hnon⟩ := hvalid t List.mem_cons_self
      obtain ⟨sqs1, axs1, hsq1, hax1, hev1⟩ :=
        expPair_nonEdge_decomp hk b t u v hcl hblk_ne hnon
      obtain ⟨sqs2, axs2, hsq2, hax2, hev2⟩ :=
        ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx))
          (fun x hx => hdeg x (List.mem_cons_of_mem _ hx))
      have ht_deg := hdeg t List.mem_cons_self
      have hr_deg : (substPoly (expVertexInd k) (blockPolyFilter t.mult)).maxDeg ≤
          expVarBound * polyDomainDeg (blockDom (expanderPartiteGraph k b)) t.mult :=
        substPoly_blockFilter_maxDeg_le hk b t.mult
      refine ⟨sqs1 ++ sqs2, axs1 ++ axs2, ?_, ?_, fun z => ?_⟩
      · intro s hs
        rcases List.mem_append.mp hs with hs1 | hs2
        · have h1 := hsq1 s hs1
          have hmul : 2 * (expVarBound * polyDomainDeg (blockDom (expanderPartiteGraph k b)) t.mult) +
              2 * expVarBound =
              expVarBound * (2 * polyDomainDeg (blockDom (expanderPartiteGraph k b)) t.mult + 2) := by
            ring
          have hle := Nat.mul_le_mul_left expVarBound ht_deg
          omega
        · exact hsq2 s hs2
      · intro a ha
        rcases List.mem_append.mp ha with ha1 | ha2
        · obtain ⟨hcnf, hda⟩ := hax1 a ha1
          refine ⟨hcnf, ?_⟩
          have h2d : 2 ≤ D := by omega
          have h17 : 17 ≤ 2 * expVarBound := by decide
          have hmul : expVarBound * (D - 2) + 2 * expVarBound = expVarBound * D := by
            have hle : 2 ≤ D := h2d
            calc expVarBound * (D - 2) + 2 * expVarBound
                = expVarBound * (D - 2 + 2) := by ring
              _ = expVarBound * D := by rw [Nat.sub_add_cancel hle]
          have hle : 2 * polyDomainDeg (blockDom (expanderPartiteGraph k b)) t.mult ≤ D - 2 := by
            omega
          have hle2 : 2 * (substPoly (expVertexInd k) (blockPolyFilter t.mult)).maxDeg ≤
              expVarBound * (D - 2) := by
            calc 2 * (substPoly (expVertexInd k) (blockPolyFilter t.mult)).maxDeg
                ≤ 2 * (expVarBound * polyDomainDeg (blockDom (expanderPartiteGraph k b)) t.mult) :=
                  by omega
              _ = expVarBound * (2 * polyDomainDeg (blockDom (expanderPartiteGraph k b)) t.mult) :=
                  by ring
              _ ≤ expVarBound * (D - 2) := Nat.mul_le_mul_left expVarBound hle
          omega
        · exact hax2 a ha2
      · simp only [List.foldr_cons]
        rw [substPoly_add_evalQ _ _ _ z, hev1 z, hev2 z, sosCombPoly_append_evalQ]

private theorem blockCombPoly_subst_evalQ {k n₂ : Nat} (G : PartiteGraph k)
    (σ : Fin G.numV → QMLPoly n₂) (eqB : List (Fin k × QMLPoly G.numV))
    (eqS : List (Fin G.numV × Fin G.numV × QMLPoly G.numV))
    (sqT : List (SoSSquareTerm G.numV)) (axT : List (SoSAxiomTerm G.numV))
    (a : Assignment n₂) :
    (substPoly σ (blockCombPoly G eqB eqS sqT axT)).evalQ a =
      (substPoly σ (eqB.foldr (fun ig acc => (ig.2.mul (blockEqPoly G ig.1)).add acc)
        (QMLPoly.zero G.numV))).evalQ a +
      ((substPoly σ (eqS.foldr (fun uvg acc => (uvg.2.2.mul ((QMLPoly.var uvg.1).mul
        (QMLPoly.var uvg.2.1))).add acc) (QMLPoly.zero G.numV))).evalQ a +
      ((substPoly σ (sqT.foldr (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc)
        (QMLPoly.zero G.numV))).evalQ a +
      (substPoly σ (axT.foldr (fun t acc =>
        (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
        (QMLPoly.zero G.numV))).evalQ a)) := by
  unfold blockCombPoly sosCombPoly
  rw [substPoly_add_evalQ, substPoly_add_evalQ, substPoly_add_evalQ]

/-- **Block-to-Expander `SoS` Translation (`Lemma 3.8`):**
every `BlockSoSProof (expanderPartiteGraph k b)` (`1 ≤ k`) translates to a static `SoSProof` of
`f2LinearSystemCNF (explicitExpanderMat (12080 * k)) b` of degree at most `193280 * π'.domainDeg`. -/
theorem expanderBlock_sos_to_f2_sos {k : Nat} (hk : 1 ≤ k) (b : Fin (2 * (expN₀ * k)) → Bool)
    (π' : BlockSoSProof (expanderPartiteGraph k b)) :
    ∃ π : SoSProof (f2LinearSystemCNF (explicitExpanderMat (expN₀ * k)) b),
      π.degree ≤ expVarBound * π'.domainDeg := by
  let G := expanderPartiteGraph k b
  let σ : Fin G.numV → QMLPoly (expN₀ * k) := expVertexInd k
  obtain ⟨hEqD, hSameD, hSqD, hAxD⟩ := (π'.domainDeg_le_iff π'.domainDeg).mp (Nat.le_refl _)
  have hax_val : ∀ t ∈ π'.axTerms, ∃ u v, t.clause = [⟨u, false⟩, ⟨v, false⟩] ∧
      vBlock k u ≠ vBlock k v ∧ G.adj u v = false := fun t ht =>
    block_axTerm_clause_spec G π' ht
  obtain ⟨sqs_ax, axs_all, hsq_ax_d, hax_all_d, hax_ev⟩ :=
    expAxTerms_decomp_list hk b π'.axTerms hax_val π'.domainDeg hAxD
  let mapSq : SoSSquareTerm G.numV → SoSSquareTerm (expN₀ * k) := fun t =>
    ⟨t.coeff, t.coeff_nonneg, substPoly (expVertexInd k) (blockPolyFilter t.poly)⟩
  let sqs_sq : List (SoSSquareTerm (expN₀ * k)) := π'.sqTerms.map mapSq
  let sqs_all := sqs_sq ++ sqs_ax
  have hsq_sq_d : ∀ s ∈ sqs_sq, 2 * s.poly.maxDeg ≤ expVarBound * π'.domainDeg := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
    have hd : (substPoly (expVertexInd k) (blockPolyFilter t.poly)).maxDeg ≤
        expVarBound * polyDomainDeg (blockDom G) t.poly :=
      substPoly_blockFilter_maxDeg_le hk b t.poly
    have ht_d := hSqD t ht
    calc 2 * (substPoly (expVertexInd k) (blockPolyFilter t.poly)).maxDeg
        ≤ 2 * (expVarBound * polyDomainDeg (blockDom G) t.poly) := by omega
      _ = expVarBound * (2 * polyDomainDeg (blockDom G) t.poly) := by ring
      _ ≤ expVarBound * π'.domainDeg := Nat.mul_le_mul_left expVarBound ht_d
  have hsq_all_d : ∀ s ∈ sqs_all, 2 * s.poly.maxDeg ≤ expVarBound * π'.domainDeg := by
    intro s hs
    rcases List.mem_append.mp hs with hs1 | hs2
    · exact hsq_sq_d s hs1
    · exact hsq_ax_d s hs2
  have hσ_bool : ∀ (w : Fin G.numV) z, (σ w).evalQ z = 0 ∨ (σ w).evalQ z = 1 :=
    fun w z => expVertexInd_bool k w z
  have hbeq : ∀ (i : Fin k) z, (substPoly σ (blockEqPoly G i)).evalQ z = 0 :=
    fun i z => substPoly_blockEqPoly_evalQ hk b i z
  have hsmul : ∀ (u v : Fin G.numV) z, u ≠ v → G.blockOf u = G.blockOf v →
      (σ u).evalQ z * (σ v).evalQ z = 0 :=
    fun u v z hne hblk => expVertexInd_sameBlock_mul_zero hne hblk z
  have hfilt_ev : ∀ (q : QMLPoly G.numV) z,
      (substPoly (expVertexInd k) (blockPolyFilter q)).evalQ z = (substPoly σ q).evalQ z :=
    fun q z => substPoly_blockFilter_evalQ q z
  have hax_ev_G : ∀ z : Assignment (expN₀ * k),
      (substPoly σ (π'.axTerms.foldr
        (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
        (QMLPoly.zero G.numV))).evalQ z = (sosCombPoly sqs_ax axs_all).evalQ z :=
    fun z => hax_ev z
  have heq_zero : ∀ z : Assignment (expN₀ * k),
      (substPoly σ (π'.eqBlockTerms.foldr
        (fun ig acc => (ig.2.mul (blockEqPoly G ig.1)).add acc)
        (QMLPoly.zero G.numV))).evalQ z = 0 := by
    intro z
    induction π'.eqBlockTerms with
    | nil => exact substPoly_zero_evalQ σ z
    | cons ig rest ih =>
        simp only [List.foldr_cons]
        rw [substPoly_add_evalQ σ _ _ z,
          substPoly_mul_evalQ σ _ _ z (fun w => hσ_bool w z),
          hbeq ig.1 z, mul_zero, zero_add, ih]
  have hsame_zero : ∀ z : Assignment (expN₀ * k),
      (substPoly σ (π'.eqSameBlockTerms.foldr
        (fun uvg acc => (uvg.2.2.mul ((QMLPoly.var uvg.1).mul (QMLPoly.var uvg.2.1))).add acc)
        (QMLPoly.zero G.numV))).evalQ z = 0 := by
    intro z
    have hgo : ∀ (ts : List (Fin G.numV × Fin G.numV × QMLPoly G.numV)),
        (∀ t ∈ ts, t.1 ≠ t.2.1 ∧ G.blockOf t.1 = G.blockOf t.2.1) →
        (substPoly σ (ts.foldr
          (fun uvg acc => (uvg.2.2.mul ((QMLPoly.var uvg.1).mul (QMLPoly.var uvg.2.1))).add acc)
          (QMLPoly.zero G.numV))).evalQ z = 0 := by
      intro ts hts
      induction ts with
      | nil => exact substPoly_zero_evalQ σ z
      | cons t rest ih =>
          simp only [List.foldr_cons]
          obtain ⟨hne, hblk⟩ := hts t List.mem_cons_self
          rw [substPoly_add_evalQ σ _ _ z,
            substPoly_mul_evalQ σ _ _ z (fun w => hσ_bool w z),
            substPoly_mul_evalQ σ _ _ z (fun w => hσ_bool w z)]
          have hvu : (substPoly σ (QMLPoly.var t.1)).evalQ z = (σ t.1).evalQ z := by
            simp [substPoly_evalQ, QMLPoly.var, ratSum_cons, ratSum_nil, substMono, Monomial.var]
          have hvv : (substPoly σ (QMLPoly.var t.2.1)).evalQ z = (σ t.2.1).evalQ z := by
            simp [substPoly_evalQ, QMLPoly.var, ratSum_cons, ratSum_nil, substMono, Monomial.var]
          rw [hvu, hvv, hsmul t.1 t.2.1 z hne hblk, mul_zero, zero_add]
          exact ih fun x hx => hts x (List.mem_cons_of_mem _ hx)
    exact hgo π'.eqSameBlockTerms fun t ht =>
      of_decide_eq_true (List.all_eq_true.mp π'.same_valid t ht)
  have hsq_list_ev : ∀ z : Assignment (expN₀ * k),
      (sosCombPoly sqs_sq []).evalQ z =
      (substPoly σ (π'.sqTerms.foldr
        (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc)
        (QMLPoly.zero G.numV))).evalQ z := by
    intro z
    have hgo : ∀ ts : List (SoSSquareTerm G.numV),
        (sosCombPoly (ts.map mapSq) []).evalQ z =
        (substPoly σ (ts.foldr
          (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc)
          (QMLPoly.zero G.numV))).evalQ z := by
      intro ts
      induction ts with
      | nil =>
          simp only [List.map_nil, List.foldr_nil, sosCombPoly, QMLPoly.evalQ_zero,
            QMLPoly.evalQ_add, add_zero, substPoly_zero_evalQ]
      | cons t rest ih =>
          simp only [List.map_cons, List.foldr_cons]
          have hhead_lhs : (sosCombPoly [mapSq t] []).evalQ z =
              t.coeff * ((substPoly σ t.poly).evalQ z * (substPoly σ t.poly).evalQ z) := by
            simp only [mapSq, sosCombPoly, List.foldr_cons, List.foldr_nil, QMLPoly.evalQ_zero,
              add_zero, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul]
            rw [hfilt_ev t.poly z]
          have hstep_lhs : (sosCombPoly (mapSq t :: rest.map mapSq) []).evalQ z =
              (sosCombPoly [mapSq t] []).evalQ z + (sosCombPoly (rest.map mapSq) []).evalQ z := by
            simpa using sosCombPoly_append_evalQ [mapSq t] (rest.map mapSq) [] [] z
          rw [hstep_lhs, hhead_lhs, ih, substPoly_add_evalQ σ _ _ z,
            substPoly_scale_evalQ, substPoly_mul_evalQ σ _ _ z (fun w => hσ_bool w z)]
    exact hgo π'.sqTerms
  have hclauses : axs_all.all (fun t => decide (t.clause ∈
      f2LinearSystemCNF (explicitExpanderMat (expN₀ * k)) b)) = true := by
    rw [List.all_eq_true]
    intro a ha
    exact decide_eq_true (hax_all_d a ha).1
  have href : (sosCombPoly sqs_all axs_all).equivBool (QMLPoly.const (expN₀ * k) (-1)) = true := by
    rw [QMLPoly.equivBool_eq_true_iff]
    apply qmlPoly_equiv_of_evalQ_eq
    intro z
    rw [QMLPoly.evalQ_const]
    have hblock_ref : (blockCombPoly G π'.eqBlockTerms π'.eqSameBlockTerms π'.sqTerms
        π'.axTerms).Equiv (QMLPoly.const G.numV (-1)) :=
      (QMLPoly.equivBool_eq_true_iff _ _).mp π'.refutes
    have hsubst_ref : (substPoly σ (blockCombPoly G π'.eqBlockTerms
        π'.eqSameBlockTerms π'.sqTerms π'.axTerms)).evalQ z = -1 := by
      rw [substPoly_evalQ_of_equiv σ hblock_ref z, substPoly_const_evalQ]
    have hcomb_eq : (sosCombPoly sqs_all axs_all).evalQ z =
        (sosCombPoly sqs_sq []).evalQ z + (sosCombPoly sqs_ax axs_all).evalQ z := by
      simpa only [sqs_all, List.nil_append] using
        sosCombPoly_append_evalQ sqs_sq sqs_ax [] axs_all z
    rw [hcomb_eq, hsq_list_ev z, ← hax_ev_G z]
    have hsplit_block := blockCombPoly_subst_evalQ G σ π'.eqBlockTerms π'.eqSameBlockTerms
      π'.sqTerms π'.axTerms z
    rw [heq_zero z, hsame_zero z, zero_add, zero_add] at hsplit_block
    rw [← hsplit_block, hsubst_ref]
  refine ⟨⟨sqs_all, axs_all, hclauses, href⟩, ?_⟩
  rw [SoSProof.degree, sosCombDegree_le_iff]
  exact ⟨hsq_all_d, fun a ha => (hax_all_d a ha).2⟩

/-- Every `BlockSoSProof (expanderPartiteGraph k b)` (`2 ≤ k`) satisfies
`20 * k - 18 < 193280 * π'.domainDeg`. -/
theorem expanderPartite_block_sos_degree_lb {k : Nat} (hk : 2 ≤ k)
    (b : Fin (2 * (expN₀ * k)) → Bool) (π' : BlockSoSProof (expanderPartiteGraph k b)) :
    20 * k - 18 < expVarBound * π'.domainDeg := by
  obtain ⟨π, hdeg⟩ := expanderBlock_sos_to_f2_sos (by omega) b π'
  have hlb := explicitExpander_sos_degree_lb (expN₀ * k) (by dsimp only [expN₀]; omega) b π
  have hn_big : ¬ expN₀ * k < 12080 := by dsimp only [expN₀]; omega
  rcases hlb with hlt | hsmall
  · have hdiv : (expN₀ * k) / 604 = 20 * k := by
      have hm : expN₀ * k = 604 * (20 * k) := by dsimp only [expN₀]; ring
      rw [hm, Nat.mul_div_right _ (by omega)]
    rw [hdiv] at hlt
    exact Nat.lt_of_lt_of_le hlt hdeg
  · exact False.elim (hn_big hsmall)

/-- **Unconditional Linear `SoS` Domain-Degree Lower Bound for `k`-Clique (`Theorem 3.9`):**
for every `2 ≤ k` and every `b : Fin (24160 * k) → Bool` outside the column space of
`explicitExpanderMat (12080 * k)`, `cliqueCNF k (expanderPartiteGraph k b).toCliqueGraph` is
unsatisfiable and every `SoSProof` `π` satisfies:
`k / 40000 ≤ sosProofDomainDeg (cliqueDom k _) π ∧ 1 ≤ sosProofDomainDeg (cliqueDom k _) π`
(in fact `20 * k - 18 < 193280 * (sosProofDomainDeg (cliqueDom k _) π + 1)`). -/
theorem expanderClique_sos_domainDeg_lb {k : Nat} (hk : 2 ≤ k)
    (b : Fin (2 * (expN₀ * k)) → Bool)
    (hunsat : ∀ x : Fin (expN₀ * k) → Bool, f2MatVec (explicitExpanderMat (expN₀ * k)) x ≠ b) :
    (cliqueCNF k (expanderPartiteGraph k b).toCliqueGraph).Unsatisfiable ∧
    ∀ π : SoSProof (cliqueCNF k (expanderPartiteGraph k b).toCliqueGraph),
      k / 40000 ≤ sosProofDomainDeg (cliqueDom k (k * expBlockSize)) π ∧
      1 ≤ sosProofDomainDeg (cliqueDom k (k * expBlockSize)) π ∧
      20 * k - 18 < expVarBound * (sosProofDomainDeg (cliqueDom k (k * expBlockSize)) π + 1) := by
  refine ⟨cliqueCNF_unsat_of_not_hasClique k _ (expanderPartiteGraph_no_clique hk hunsat), fun π => ?_⟩
  let d := sosProofDomainDeg (cliqueDom k (k * expBlockSize)) π
  have hd1 : 1 ≤ d := one_le_sosProofDomainDeg (cliqueDom k (k * expBlockSize))
    (cliqueCNF_clauses_nonempty k (expanderPartiteGraph k b).toCliqueGraph)
    (fun _ _ l _ => ⟨cliqueVarBlock l.var, rfl⟩) π
  obtain ⟨π', hπ'⟩ := clique_sos_to_block_sos (expanderPartiteGraph k b) π
  have hlb := expanderPartite_block_sos_degree_lb hk b π'
  have hbound : 20 * k - 18 < expVarBound * (d + 1) :=
    Nat.lt_of_lt_of_le hlb (Nat.mul_le_mul_left expVarBound hπ')
  have hdiv : k / 40000 ≤ d := by
    by_cases hk_small : k < 80000
    · have hk0 : k / 40000 ≤ 1 := by omega
      omega
    · by_contra hlt
      have hd_le : d + 1 ≤ k / 40000 := by omega
      have hmul1 : expVarBound * (d + 1) ≤ expVarBound * (k / 40000) :=
        Nat.mul_le_mul_left expVarBound hd_le
      have hmul2 : 40000 * (expVarBound * (d + 1)) ≤ expVarBound * k := by
        calc 40000 * (expVarBound * (d + 1))
            ≤ 40000 * (expVarBound * (k / 40000)) := Nat.mul_le_mul_left 40000 hmul1
          _ = expVarBound * (k / 40000 * 40000) := by ring
          _ ≤ expVarBound * k := Nat.mul_le_mul_left expVarBound (Nat.div_mul_le_self k 40000)
      have hlt4 : 40000 * (20 * k - 18) < 40000 * (expVarBound * (d + 1)) := by omega
      have hfinal : 40000 * (20 * k - 18) < expVarBound * k := Nat.lt_of_lt_of_le hlt4 hmul2
      dsimp only [expVarBound] at hfinal
      omega
  exact ⟨hdiv, hd1, hbound⟩

/-- Simultaneous `DAGRes` upper bound on the same `k`-clique expander instance (`2 ≤ k`):
`cliqueCNF k (expanderPartiteGraph k b).toCliqueGraph` has a `DAGResProof` of width at most
`k + 1` and size at most `(16 * k * (k * expBlockSize)) ^ k + 3`. -/
theorem expanderClique_unsat_and_dagRes_ub {k : Nat} (hk : 2 ≤ k)
    (b : Fin (2 * (expN₀ * k)) → Bool)
    (hunsat : ∀ x : Fin (expN₀ * k) → Bool, f2MatVec (explicitExpanderMat (expN₀ * k)) x ≠ b) :
    ∃ π : DAGResProof (cliqueCNF k (expanderPartiteGraph k b).toCliqueGraph),
      π.width ≤ k + 1 ∧ π.size ≤ (16 * k * (k * expBlockSize)) ^ k + 3 := by
  obtain ⟨π, hw, hs⟩ := cliqueCNF_dagRes_refutation hk (expanderPartiteGraph k b).toCliqueGraph
    (expanderPartiteGraph_no_clique hk hunsat)
  have hm : max (expanderPartiteGraph k b).toCliqueGraph.numV 1 = k * expBlockSize :=
    Nat.max_eq_left (Nat.mul_pos (by omega) one_le_expBlockSize)
  rw [hm] at hs
  exact ⟨π, hw, hs⟩

end PNP.ExpanderCliqueSoSDegreeLB

