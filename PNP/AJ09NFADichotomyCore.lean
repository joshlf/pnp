/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AJ09AutomataPolyBridgeCore
import PNP.AJ09HadamardNC2AndSearchCore
import PNP.AJ09MonomialIdealCore
import PNP.Nisan91ExpDetPermLowerBoundTheorem

/-!
# NFA Quotienting vs. Intersection Dichotomy for Noncommutative ABPs (AJ09 Section 5)

This module formalizes Theorems 16, 17, and 19 of V. Arvind and Pushkar S. Joglekar,
*Arithmetic Circuit Size, Identity Testing, and Finite Automata* (*FCT* 2009 / *ECCC* `TR09-026`,
2009):

1. **Permanent as an `O(n²)` Formula Modulo an `O(n)`-State NFA (`Theorem 16`):**
   - Constructs `permColRepeatNFA n` over `Fin n × Fin 3` (`3 * n ≤ 3 * n^3 + 1` states), which
     nondeterministically guesses a column `c : Fin n` visited at least twice (`permColRepeatNFA_accepts_iff`).
   - Proves `polyModNFA (permColRepeatNFA n) (permRowProdFormula F n).evalFormal = ncPerm F n`
     over every commutative ring `F` (`thm16_perm_eq_formula_mod_nfa`).
2. **NFA Path-Counting ABP Bridge:**
   - Constructs both `nfaCountHomogABP` (`HomogNCABP R n d s`) and `nfaCountABP` (`NCABP R n d`)
     for any `s`-state NFA `N : RS59NFA (Fin s) (Fin n)`, proving that their formal coefficients
     equal `nfaAcceptCount N w` (`ncCoeff_nfaCountHomogABP`, `ncCoeff_nfaCountABP`).
3. **Exponential `Perm_n` Lower Bound for NFA Intersection Over `ℚ` (`Theorem 17`):**
   - Proves via `ncabpHadamard P (nfaCountABP ℚ N n)` that any `NCABP ℚ (n * n) n` satisfying
     `ncPerm ℚ n = polyDivNFA N P.evalPoly` forces `2^n ≤ P.totalSize * s` (and
     `n.choose k ≤ P.width k * s` at every layer `k ≤ n`, `thm17_perm_nfa_div_abp_lb`), plus a
     `ZMod 2` path-doubling negative control (`thm17_zmod2_cancellation_counterexample`).
4. **Polynomial-Time and `NC²` PIT for `P (div N)` Over `ℚ` (`Theorem 19`):**
   - Reduces `polyDivNFA N P.evalFormal = 0` over `ℚ` to
     `(homogABPHadamard P (nfaCountHomogABP ℚ N d)).evalFormal = 0`, yielding deterministic
     poly-time PIT (`thm19_nfa_div_zero_test_iff`, `thm19_nfa_div_zero_test_opCount_le`) and
     `NC²` Boolean circuit PIT (`thm19_nfa_div_zero_test_nc2_iff`,
     `thm19_nfa_div_zero_test_nc2_depth_le`, `thm19_nfa_div_zero_test_nc2_size_le`), plus the
     `ZMod 2` `a_m = 2 ≡ 0 (mod 2)` negative control (`thm19_zmod2_negative_control`).
-/

set_option autoImplicit false

namespace PNP.AJ09NFADichotomyCore

open scoped BigOperators
open Matrix
open PNP.RS59FiniteAutomataCore
open PNP.Nisan91NonCommABPCore
open PNP.NonCommutativeFormulaAndABP
open PNP.HWYNCStructureAndTensorDecompCore
open PNP.RazShpilkaDeterministicNCPIT
open PNP.Nisan91ExactRankCharCore
open PNP.Nisan91ExpDetPermLowerBoundTheorem
open PNP.BCP83ParallelMatrixPowerNC2Core
open PNP.AJ09AutomataPolyBridgeCore
open PNP.AJ09HadamardNC2AndSearchCore
open PNP.AJ09MonomialIdealCore

/-! ## Section 1: `Perm_n = Formula (mod NFA)` (`Theorem 16`) -/

/-- Extract the column index `c : Fin n` from matrix variable `v : Fin (n * n)`. -/
def vCol (n : Nat) (v : Fin (n * n)) : Fin n :=
  if h : n = 0 then (Fin.cast (by simp [h]) v).elim0
  else ⟨v.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩

/-- `vCol n (matVarIdx n r c) = c`. -/
theorem vCol_matVarIdx {n : Nat} (r c : Fin n) :
    vCol n (matVarIdx n r c) = c := by
  have hn : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)
  simp only [vCol, hn, ↓reduceDIte]
  ext
  simp [matVarIdx, Nat.mod_eq_of_lt c.isLt]

/-- Deterministic bounded counter update in `Fin 3` (`0 → 1 → 2 → 2` on matching column hits). -/
def nextRepeatCnt (cnt : Fin 3) (hit : Bool) : Fin 3 :=
  if hit then
    if cnt.val = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
  else cnt

/-- Counter characterization for `nextRepeatCnt`: `2 ≤ cnt' + k ↔ 2 ≤ cnt + hit + k`. -/
theorem two_le_nextRepeatCnt_add (cnt : Fin 3) (hit : Bool) (k : Nat) :
    2 ≤ (nextRepeatCnt cnt hit).val + k ↔ 2 ≤ cnt.val + (if hit then 1 else 0) + k := by
  rcases cnt with ⟨c, hc⟩
  cases hit
  · simp [nextRepeatCnt]
  · interval_cases c <;> (simp [nextRepeatCnt]; try omega)

/-- Nondeterministic finite automaton with `3 * n` (`≤ 3 * n^3 + 1`) states accepting all words
over `{x_{r,c}}` in which some column `c : Fin n` appears at least twice. -/
def permColRepeatNFA (n : Nat) : RS59NFA (Fin n × Fin 3) (Fin (n * n)) where
  start p := decide (p.2.val = 0)
  step p v q := decide (p.1 = q.1) && decide (q.2 = nextRepeatCnt p.2 (decide (vCol n v = p.1)))
  accept p := decide (p.2.val = 2)

/-- State-count bound `3 * n ≤ 3 * n^3 + 1` for `permColRepeatNFA n`. -/
theorem permColRepeatNFA_card_states (n : Nat) :
    Fintype.card (Fin n × Fin 3) = 3 * n ∧ Fintype.card (Fin n × Fin 3) ≤ 3 * n ^ 3 + 1 := by
  have hc : Fintype.card (Fin n × Fin 3) = 3 * n := by
    simp [Fintype.card_prod, Nat.mul_comm]
  refine ⟨hc, ?_⟩
  rw [hc]
  cases n with
  | zero => simp
  | succ m =>
      have h1 : m + 1 ≤ (m + 1) ^ 3 := by
        calc
          m + 1 ≤ (m + 1) * ((m + 1) * (m + 1)) :=
            Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m))
          _ = (m + 1) ^ 3 := by ring
      omega

-- Reachability in `permColRepeatNFA n` preserves the guessed column `p.1`.
private theorem permColRepeatNFA_reaches_fst {n : Nat} {c c' : Fin n} {cnt cnt' : Fin 3}
    {w : List (Fin (n * n))}
    (hreach : (permColRepeatNFA n).reaches (c, cnt) w (c', cnt')) : c = c' := by
  induction w generalizing c cnt with
  | nil =>
      simp only [RS59NFA.reaches_nil, Prod.mk.injEq] at hreach
      exact hreach.1
  | cons v vs ih =>
      rcases hreach with ⟨⟨cm, cntm⟩, hstep, hrest⟩
      simp only [permColRepeatNFA, Bool.and_eq_true, decide_eq_true_eq] at hstep
      exact hstep.1.trans (ih hrest)

-- Exact characterization of reachability from `(c, cnt)` to an accepting state `(c, 2)`.
private theorem permColRepeatNFA_reaches_accept_iff {n : Nat} (c : Fin n) (cnt : Fin 3)
    (w : List (Fin (n * n))) :
    (∃ cnt' : Fin 3, (permColRepeatNFA n).reaches (c, cnt) w (c, cnt') ∧ cnt'.val = 2) ↔
      2 ≤ cnt.val + w.countP (fun v => decide (vCol n v = c)) := by
  induction w generalizing cnt with
  | nil =>
      constructor
      · rintro ⟨cnt', hreach, h2⟩
        simp only [RS59NFA.reaches_nil, Prod.mk.injEq] at hreach
        rw [← hreach.2] at h2
        simp [h2]
      · intro hge
        have hlt : cnt.val < 3 := cnt.isLt
        have h2 : cnt.val = 2 := by
          simp only [List.countP_nil, Nat.add_zero] at hge
          omega
        exact ⟨cnt, rfl, h2⟩
  | cons v vs ih =>
      rw [List.countP_cons]
      constructor
      · rintro ⟨cnt', ⟨⟨cm, cntm⟩, hstep, hrest⟩, h2⟩
        simp only [permColRepeatNFA, Bool.and_eq_true, decide_eq_true_eq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        have hih := (ih (nextRepeatCnt cnt (decide (vCol n v = c)))).mp ⟨cnt', hrest, h2⟩
        rw [two_le_nextRepeatCnt_add] at hih
        omega
      · intro hge
        let cntm := nextRepeatCnt cnt (decide (vCol n v = c))
        have hge' : 2 ≤ cntm.val + vs.countP (fun v => decide (vCol n v = c)) := by
          dsimp only [cntm]
          rw [two_le_nextRepeatCnt_add]
          omega
        rcases (ih cntm).mpr hge' with ⟨cnt', hrest, h2⟩
        refine ⟨cnt', ⟨⟨c, cntm⟩, ?_, hrest⟩, h2⟩
        simp [permColRepeatNFA, cntm]

/-- **`permColRepeatNFA` Correctness (`permColRepeatNFA_accepts_iff`):**
`permColRepeatNFA n` accepts a word `w` iff some column `c : Fin n` occurs at least twice in `w`. -/
theorem permColRepeatNFA_accepts_iff {n : Nat} (w : List (Fin (n * n))) :
    (permColRepeatNFA n).accepts w ↔
      ∃ c : Fin n, 2 ≤ w.countP (fun v => decide (vCol n v = c)) := by
  constructor
  · rintro ⟨⟨c, cnt₀⟩, ⟨c', cnt₁⟩, hst, hreach, hacc⟩
    have hc : c = c' := permColRepeatNFA_reaches_fst hreach
    subst hc
    simp only [permColRepeatNFA, decide_eq_true_eq] at hst hacc
    have hge := (permColRepeatNFA_reaches_accept_iff c cnt₀ w).mp ⟨cnt₁, hreach, hacc⟩
    rw [hst, Nat.zero_add] at hge
    exact ⟨c, hge⟩
  · rintro ⟨c, hge⟩
    have hge0 :
        2 ≤ (⟨0, by decide⟩ : Fin 3).val + w.countP (fun v => decide (vCol n v = c)) := by
      simpa using hge
    rcases (permColRepeatNFA_reaches_accept_iff c ⟨0, by decide⟩ w).mpr hge0 with
      ⟨cnt₁, hreach, h2⟩
    exact ⟨(c, ⟨0, by decide⟩), (c, cnt₁), by simp [permColRepeatNFA], hreach,
      by simp [permColRepeatNFA, h2]⟩

-- Auxiliary expansion of a row product along an arbitrary list of row indices `l : List (Fin n)`.
private theorem rowListProd_evalFormal {F : Type*} [CommRing F] {n : Nat} (l : List (Fin n)) :
    (l.map fun r : Fin n => ∑ c : Fin n, ncVar F (matVarIdx n r c)).prod =
      ∑ g : Fin l.length → Fin n,
        ncMonomial (List.ofFn fun i : Fin l.length => matVarIdx n (l[i.val]'i.isLt) (g i))
          (1 : F) := by
  induction l with
  | nil =>
      simp only [List.map_nil, List.prod_nil, List.length_nil]
      symm
      rw [Finset.sum_eq_single (fun i : Fin 0 => i.elim0)]
      · simp only [List.ofFn_zero]
        rw [ncMonomial]
        exact MonoidAlgebra.one_def.symm
      · intro g _ hne
        exfalso
        exact hne (funext fun i => i.elim0)
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
  | cons r rs ih =>
      rw [List.map_cons, List.prod_cons, ih, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have hterm : ∀ (c : Fin n) (g : Fin rs.length → Fin n),
          ncVar F (matVarIdx n r c) *
              ncMonomial (List.ofFn fun i : Fin rs.length =>
                matVarIdx n (rs[i.val]'i.isLt) (g i)) (1 : F) =
            ncMonomial (List.ofFn fun i : Fin (rs.length + 1) =>
              matVarIdx n ((r :: rs)[i.val]'i.isLt) ((Fin.cons c g : Fin (rs.length + 1) → Fin n) i)) (1 : F) := by
        intro c g
        have hmul :
            ncVar F (matVarIdx n r c) *
                ncMonomial (List.ofFn fun i : Fin rs.length =>
                  matVarIdx n (rs[i.val]'i.isLt) (g i)) (1 : F) =
              ncMonomial (matVarIdx n r c :: List.ofFn fun i : Fin rs.length =>
                matVarIdx n (rs[i.val]'i.isLt) (g i)) (1 : F) := by
          simp only [ncVar, ncMonomial, MonoidAlgebra.single_mul_single, one_mul]
          congr 1
        rw [hmul]
        congr 1
        rw [List.ofFn_succ]
        simp
      simp_rw [hterm]
      rw [← Fintype.sum_prod_type']
      symm
      refine Finset.sum_bij (fun (g : Fin (r :: rs).length → Fin n) _ =>
          (g ⟨0, Nat.zero_lt_succ _⟩, fun i : Fin rs.length => g i.succ))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro g₁ _ g₂ _ hEq
        have h0 : g₁ ⟨0, Nat.zero_lt_succ _⟩ = g₂ ⟨0, Nat.zero_lt_succ _⟩ :=
          (Prod.ext_iff.mp hEq).1
        have htail : (fun i : Fin rs.length => g₁ i.succ) = fun i => g₂ i.succ :=
          (Prod.ext_iff.mp hEq).2
        funext i
        refine Fin.cases h0 (fun j => congrFun htail j) i
      · rintro ⟨c, g⟩ _
        refine ⟨Fin.cons c g, Finset.mem_univ _, ?_⟩
        ext <;> simp
      · intro g _
        congr 1
        congr 1
        funext i
        refine Fin.cases rfl (fun j => rfl) i

-- Helper: `evalFormal` of `listSum` / `listProd` in `NonCommutativeFormulaAndABP`.
private theorem evalFormal_listSum' {F : Type*} [CommRing F] {n : Nat}
    (xs : List (NonCommutativeFormulaAndABP.NCFormula F n)) :
    (NonCommutativeFormulaAndABP.NCFormula.listSum xs).evalFormal =
      (xs.map NonCommutativeFormulaAndABP.NCFormula.evalFormal).sum := by
  induction xs with
  | nil =>
      simp [NonCommutativeFormulaAndABP.NCFormula.listSum,
        NonCommutativeFormulaAndABP.NCFormula.evalFormal, ncC_eq_single, MonoidAlgebra.single_zero]
  | cons x xs ih =>
      cases xs with
      | nil => simp [NonCommutativeFormulaAndABP.NCFormula.listSum]
      | cons y ys =>
          simp only [NonCommutativeFormulaAndABP.NCFormula.listSum,
            NonCommutativeFormulaAndABP.NCFormula.evalFormal, List.map_cons, List.sum_cons] at ih ⊢
          rw [ih]

private theorem evalFormal_listProd' {F : Type*} [CommRing F] {n : Nat}
    (xs : List (NonCommutativeFormulaAndABP.NCFormula F n)) :
    (NonCommutativeFormulaAndABP.NCFormula.listProd xs).evalFormal =
      (xs.map NonCommutativeFormulaAndABP.NCFormula.evalFormal).prod := by
  induction xs with
  | nil =>
      simp only [NonCommutativeFormulaAndABP.NCFormula.listProd,
        NonCommutativeFormulaAndABP.NCFormula.evalFormal, List.map_nil, List.prod_nil,
        ncC_eq_single]
      exact MonoidAlgebra.one_def.symm
  | cons x xs ih =>
      cases xs with
      | nil => simp [NonCommutativeFormulaAndABP.NCFormula.listProd]
      | cons y ys =>
          simp only [NonCommutativeFormulaAndABP.NCFormula.listProd,
            NonCommutativeFormulaAndABP.NCFormula.evalFormal, List.map_cons, List.prod_cons] at ih ⊢
          rw [ih]

/-- Exact monomial expansion of `permRowProdFormula F n`: the sum of all `n^n` row-choice
monomials with coefficient `1`. -/
theorem permRowProdFormula_evalFormal_eq_sum_fn (F : Type*) [CommRing F] (n : Nat) :
    ((permRowProdFormula F n).evalFormal : Nisan91NonCommABPCore.NCPoly F (n * n)) =
      ∑ f : Fin n → Fin n, ncMonomial (List.ofFn fun r : Fin n => matVarIdx n r (f r)) (1 : F) := by
  have hprod :
      ((permRowProdFormula F n).evalFormal : Nisan91NonCommABPCore.NCPoly F (n * n)) =
        ((List.finRange n).map fun r : Fin n => ∑ c : Fin n, ncVar F (matVarIdx n r c)).prod := by
    dsimp only [permRowProdFormula]
    rw [evalFormal_listProd', List.map_map]
    congr 1
    refine List.map_congr_left fun r _ => ?_
    simp only [Function.comp_def]
    rw [evalFormal_listSum', List.map_map, ← Fin.sum_univ_def]
    rfl
  rw [hprod, rowListProd_evalFormal (List.finRange n)]
  refine Finset.sum_bij (fun g _ => fun r : Fin n => g ⟨r.val, by simp [List.length_finRange]⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro g₁ _ g₂ _ hEq
    funext i
    exact congrFun hEq ⟨i.val, by simpa [List.length_finRange] using i.isLt⟩
  · intro f _
    exact ⟨fun i => f ⟨i.val, by simpa [List.length_finRange] using i.isLt⟩,
      Finset.mem_univ _, by ext r; rfl⟩
  · intro g _
    congr 1
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp [List.getElem_finRange]

-- Column extraction recovers `f` from `List.ofFn (fun r => matVarIdx n r (f r))`.
private theorem rowChoiceWord_injective {n : Nat} :
    Function.Injective (fun f : Fin n → Fin n =>
      List.ofFn fun r : Fin n => matVarIdx n r (f r)) := by
  intro f₁ f₂ hEq
  funext r
  have hget := congrArg (·[r.val]?) hEq
  rw [List.getElem?_eq_getElem (by simp : r.val < (List.ofFn (fun r => matVarIdx n r (f₁ r))).length),
    List.getElem?_eq_getElem (by simp : r.val < (List.ofFn (fun r => matVarIdx n r (f₂ r))).length)] at hget
  simp only [List.getElem_ofFn, Fin.eta] at hget
  have hval := congrArg (vCol n) (Option.some.inj hget)
  simpa [vCol_matVarIdx] using hval

-- `permColRepeatNFA n` accepts `w_f` iff `f` is not injective.
private theorem permColRepeatNFA_accepts_rowChoice_iff {n : Nat} (f : Fin n → Fin n) :
    (permColRepeatNFA n).accepts (List.ofFn fun r : Fin n => matVarIdx n r (f r)) ↔
      ¬ Function.Injective f := by
  classical
  rw [permColRepeatNFA_accepts_iff]
  have hcnt : ∀ c : Fin n,
      (List.ofFn fun r : Fin n => matVarIdx n r (f r)).countP (fun v => decide (vCol n v = c)) =
        (Finset.univ.filter fun r : Fin n => f r = c).card := by
    intro c
    rw [List.countP_eq_length_filter]
    have hofFn :
        ((List.ofFn fun r : Fin n => matVarIdx n r (f r)).filter
          (fun v => decide (vCol n v = c))).length =
          ((List.finRange n).filter (fun r : Fin n => decide (f r = c))).length := by
      rw [List.ofFn_eq_map, List.filter_map, List.length_map]
      congr 1
      refine List.filter_congr fun r _ => ?_
      simp [vCol_matVarIdx]
    rw [hofFn]
    have hnd : ((List.finRange n).filter (fun r : Fin n => decide (f r = c))).Nodup :=
      (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext r
    simp
  simp_rw [hcnt]
  constructor
  · rintro ⟨c, hge⟩ hinj
    have hle : (Finset.univ.filter fun r : Fin n => f r = c).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro r₁ hr₁ r₂ hr₂
      exact hinj ((Finset.mem_filter.mp hr₁).2.trans (Finset.mem_filter.mp hr₂).2.symm)
    omega
  · intro hninj
    have hex : ∃ r₁ r₂ : Fin n, r₁ ≠ r₂ ∧ f r₁ = f r₂ := by
      by_contra hno
      apply hninj
      intro r₁ r₂ hEq
      by_contra hne
      exact hno ⟨r₁, r₂, hne, hEq⟩
    rcases hex with ⟨r₁, r₂, hne, hEq⟩
    refine ⟨f r₁, ?_⟩
    have hsub : ({r₁, r₂} : Finset (Fin n)) ⊆ Finset.univ.filter (fun r : Fin n => f r = f r₁) := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · simp
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm⟩
    calc
      2 = ({r₁, r₂} : Finset (Fin n)).card := (Finset.card_pair hne).symm
      _ ≤ (Finset.univ.filter fun r : Fin n => f r = f r₁).card := Finset.card_le_card hsub

-- Helper: `ncCoeff` of a finite sum in `NCPoly`.
private theorem ncCoeff_finset_sum {F : Type*} [Semiring F] {n : Nat} {ι : Type*}
    (s : Finset ι) (g : ι → Nisan91NonCommABPCore.NCPoly F n) (w : List (Fin n)) :
    ncCoeff w (∑ i ∈ s, g i) = ∑ i ∈ s, ncCoeff w (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ncCoeff_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, ncCoeff_add, ih, Finset.sum_insert ha]

/-- **Theorem 16 (`thm16_perm_eq_formula_mod_nfa`):**
Over every commutative ring `F`, quotienting the `O(n²)` row-product formula
`permRowProdFormula F n` modulo the `3n`-state (`O(n³)`) NFA `permColRepeatNFA n` yields the
noncommutative permanent `ncPerm F n`. -/
theorem thm16_perm_eq_formula_mod_nfa (F : Type*) [CommRing F] (n : Nat) :
    polyModNFA (permColRepeatNFA n)
        ((permRowProdFormula F n).evalFormal : Nisan91NonCommABPCore.NCPoly F (n * n)) =
      ncPerm F n := by
  apply ncCoeff_ext
  intro w
  rw [ncCoeff_polyModNFA, permRowProdFormula_evalFormal_eq_sum_fn, ncCoeff_finset_sum]
  by_cases hw : ∃ f : Fin n → Fin n, List.ofFn (fun r : Fin n => matVarIdx n r (f r)) = w
  · rcases hw with ⟨f, rfl⟩
    have hsum1 :
        (∑ g : Fin n → Fin n,
          ncCoeff (List.ofFn fun r : Fin n => matVarIdx n r (f r))
            (ncMonomial (List.ofFn fun r : Fin n => matVarIdx n r (g r)) (1 : F))) = 1 := by
      rw [Finset.sum_eq_single f]
      · simp [ncCoeff_ncMonomial]
      · intro g _ hne
        rw [ncCoeff_ncMonomial]
        split_ifs with hEq
        · exact absurd (rowChoiceWord_injective hEq) hne
        · rfl
      · intro hnot
        exact absurd (Finset.mem_univ f) hnot
    rw [hsum1]
    by_cases hinj : Function.Injective f
    · have hnot_acc :
          ¬ (permColRepeatNFA n).accepts (List.ofFn fun r : Fin n => matVarIdx n r (f r)) := by
        rw [permColRepeatNFA_accepts_rowChoice_iff]
        exact not_not.mpr hinj
      simp only [hnot_acc, not_false_eq_true, ↓reduceIte]
      let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
      have hσ : List.ofFn (permWord n σ) = List.ofFn (fun r : Fin n => matVarIdx n r (f r)) := by
        congr 1
      rw [← hσ, ← ncWeightPerm_one F n, ncCoeff_ncWeightPerm_permWord]
      simp [invWeight]
    · have hacc :
          (permColRepeatNFA n).accepts (List.ofFn fun r : Fin n => matVarIdx n r (f r)) :=
        (permColRepeatNFA_accepts_rowChoice_iff f).mpr hinj
      simp only [hacc, not_true_eq_false, ite_false]
      symm
      rw [← ncWeightPerm_one F n]
      apply ncCoeff_ncWeightPerm_eq_zero
      intro σ hEq
      have hfn : (σ : Fin n → Fin n) = f := rowChoiceWord_injective hEq
      apply hinj
      rw [← hfn]
      exact σ.injective
  · have hsum0 :
        (∑ g : Fin n → Fin n,
          ncCoeff w (ncMonomial (List.ofFn fun r : Fin n => matVarIdx n r (g r)) (1 : F))) = 0 := by
      apply Finset.sum_eq_zero
      intro g _
      rw [ncCoeff_ncMonomial]
      split_ifs with hEq
      · exact absurd ⟨g, hEq⟩ hw
      · rfl
    rw [hsum0]
    split_ifs
    · symm
      rw [← ncWeightPerm_one F n]
      apply ncCoeff_ncWeightPerm_eq_zero
      intro σ hEq
      exact hw ⟨σ, hEq⟩
    · symm
      rw [← ncWeightPerm_one F n]
      apply ncCoeff_ncWeightPerm_eq_zero
      intro σ hEq
      exact hw ⟨σ, hEq⟩

/-! ## Section 2: NFA Path-Counting ABP Bridge -/

/-- Exact number of NFA paths in `N` from state `q` to `q'` along word `w`. -/
def nfaReachCount {s n : Nat} (N : RS59NFA (Fin s) (Fin n)) :
    Fin s → List (Fin n) → Fin s → Nat
  | q, [], q' => if q = q' then 1 else 0
  | q, a :: ws, q' =>
      ∑ q₁ : Fin s, (if N.step q a q₁ = true then 1 else 0) * nfaReachCount N q₁ ws q'

/-- Total number of accepting runs of NFA `N` on word `w`. -/
def nfaAcceptCount {s n : Nat} (N : RS59NFA (Fin s) (Fin n)) (w : List (Fin n)) : Nat :=
  ∑ q₀ : Fin s, ∑ q₁ : Fin s,
    (if N.start q₀ = true then 1 else 0) * nfaReachCount N q₀ w q₁ *
      (if N.accept q₁ = true then 1 else 0)

/-- `0 < nfaReachCount N q w q'` iff `N.reaches q w q'`. -/
theorem nfaReachCount_pos_iff {s n : Nat} (N : RS59NFA (Fin s) (Fin n))
    (q : Fin s) (w : List (Fin n)) (q' : Fin s) :
    0 < nfaReachCount N q w q' ↔ N.reaches q w q' := by
  induction w generalizing q with
  | nil =>
      simp only [nfaReachCount, RS59NFA.reaches_nil]
      split_ifs with hq <;> simp [hq]
  | cons a ws ih =>
      simp only [nfaReachCount, RS59NFA.reaches_cons]
      let f : Fin s → Nat := fun q₁ =>
        (if N.step q a q₁ = true then 1 else 0) * nfaReachCount N q₁ ws q'
      change 0 < ∑ q₁ : Fin s, f q₁ ↔ ∃ q₁, N.step q a q₁ = true ∧ N.reaches q₁ ws q'
      constructor
      · intro hpos
        by_contra hno
        have h0 : ∑ q₁ : Fin s, f q₁ = 0 := by
          apply Finset.sum_eq_zero
          intro q₁ _
          by_cases hs : N.step q a q₁ = true
          · have hnr : ¬ 0 < nfaReachCount N q₁ ws q' := fun h =>
              hno ⟨q₁, hs, (ih q₁).mp h⟩
            have hz : nfaReachCount N q₁ ws q' = 0 := Nat.eq_zero_of_not_pos hnr
            simp [f, hs, hz]
          · simp [f, hs]
        omega
      · rintro ⟨q₁, hs, hr⟩
        have hterm : 0 < f q₁ := by
          simp only [f, hs, ite_true, one_mul]
          exact (ih q₁).mpr hr
        exact Nat.lt_of_lt_of_le hterm
          (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q₁))

/-- `0 < nfaAcceptCount N w` iff `N.accepts w`. -/
theorem nfaAcceptCount_pos_iff {s n : Nat} (N : RS59NFA (Fin s) (Fin n)) (w : List (Fin n)) :
    0 < nfaAcceptCount N w ↔ N.accepts w := by
  simp only [RS59NFA.accepts, ← nfaReachCount_pos_iff]
  let g : Fin s → Fin s → Nat := fun q₀ q₁ =>
    (if N.start q₀ = true then 1 else 0) * nfaReachCount N q₀ w q₁ *
      (if N.accept q₁ = true then 1 else 0)
  change 0 < ∑ q₀ : Fin s, ∑ q₁ : Fin s, g q₀ q₁ ↔
    ∃ q₀ q₁, N.start q₀ = true ∧ 0 < nfaReachCount N q₀ w q₁ ∧ N.accept q₁ = true
  constructor
  · intro hpos
    by_contra hno
    have h0 : ∑ q₀ : Fin s, ∑ q₁ : Fin s, g q₀ q₁ = 0 := by
      apply Finset.sum_eq_zero
      intro q₀ _
      apply Finset.sum_eq_zero
      intro q₁ _
      by_cases hs : N.start q₀ = true
      · by_cases ha : N.accept q₁ = true
        · have hnr : ¬ 0 < nfaReachCount N q₀ w q₁ := fun h => hno ⟨q₀, q₁, hs, h, ha⟩
          have hz : nfaReachCount N q₀ w q₁ = 0 := Nat.eq_zero_of_not_pos hnr
          simp [g, hs, ha, hz]
        · simp [g, ha]
      · simp [g, hs]
    omega
  · rintro ⟨q₀, q₁, hs, hr, ha⟩
    have hterm : 0 < g q₀ q₁ := by
      simp only [g, hs, ha, ite_true, one_mul, mul_one]
      exact hr
    have h1 : g q₀ q₁ ≤ ∑ x : Fin s, g q₀ x :=
      Finset.single_le_sum (f := g q₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q₁)
    have h2 : (∑ x : Fin s, g q₀ x) ≤ ∑ y : Fin s, ∑ x : Fin s, g y x :=
      Finset.single_le_sum (f := fun y => ∑ x : Fin s, g y x)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ q₀)
    omega

/-- Path counts multiply cleanly over concatenation `u ++ v`. -/
theorem nfaReachCount_append {s n : Nat} (N : RS59NFA (Fin s) (Fin n))
    (q : Fin s) (u v : List (Fin n)) (q' : Fin s) :
    nfaReachCount N q (u ++ v) q' =
      ∑ qm : Fin s, nfaReachCount N q u qm * nfaReachCount N qm v q' := by
  induction u generalizing q with
  | nil =>
      simp only [List.nil_append, nfaReachCount]
      symm
      rw [Finset.sum_eq_single q]
      · simp
      · intro qm _ hne
        simp [Ne.symm hne]
      · intro hnot
        exact absurd (Finset.mem_univ q) hnot
  | cons a us ih =>
      rw [List.cons_append, nfaReachCount]
      simp_rw [ih, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun qm _ => ?_
      rw [← Finset.sum_mul]
      rfl

-- Helper: right-multiplying by a scalar polynomial scales every word coefficient.
private theorem ncCoeff_mul_ncConst {F : Type*} [Semiring F] {n : Nat}
    (f : Nisan91NonCommABPCore.NCPoly F n) (c : F) (w : List (Fin n)) :
    ncCoeff w (f * ncConst c) = ncCoeff w f * c := by
  rw [ncCoeff_mul, Finset.sum_eq_single ⟨w.length, Nat.lt_succ_self w.length⟩]
  · simp [ncCoeff_ncConst]
  · intro k _ hne
    have hdrop : w.drop k.val ≠ [] := by
      intro hnil
      have hl := congrArg List.length hnil
      simp only [List.length_drop, List.length_nil] at hl
      have hk := Nat.lt_succ_iff.mp k.isLt
      have hk_ne : k.val ≠ w.length := fun h => hne (Fin.ext h)
      omega
    simp [ncCoeff_ncConst, hdrop]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-- Homogeneous path-counting ABP of depth `d` and width `s` over `R` for NFA `N`. -/
def nfaCountHomogABP (R : Type*) [Zero R] [One R] {s n : Nat}
    (N : RS59NFA (Fin s) (Fin n)) (d : Nat) : HomogNCABP R n d s where
  startVec q := if N.start q = true then 1 else 0
  layerWeight _ i q q' := if N.step q i q' = true then 1 else 0
  acceptVec q := if N.accept q = true then 1 else 0

-- State-vector coefficient lemma for `nfaCountHomogABP`.
private theorem coeff_stateFormal_nfaCountHomogABP {R : Type*} [CommRing R] {s n : Nat}
    (N : RS59NFA (Fin s) (Fin n)) (d t : Nat) (ht : t ≤ d) (q : Fin s) (w : NCMonomial n) :
    ((nfaCountHomogABP R N d).stateFormal t ht q).coeff w =
      if w.length = t then
        ∑ q₀ : Fin s, (if N.start q₀ = true then (1 : R) else 0) *
          (nfaReachCount N q₀ w.toList q : R)
      else 0 := by
  induction t generalizing q w with
  | zero =>
      simp only [HomogNCABP.stateFormal, nfaCountHomogABP, ncC_eq_single, MonoidAlgebra.coeff_single]
      by_cases hw : w = 1
      · subst hw
        simp only [FreeMonoid.length_one, ite_true, FreeMonoid.toList_one, nfaReachCount]
        symm
        rw [Finset.sum_eq_single q]
        · simp
        · intro q₀ _ hne
          simp [hne]
        · intro hnot
          exact absurd (Finset.mem_univ q) hnot
      · have hlen : w.length ≠ 0 := by
          intro h0
          apply hw
          rw [← FreeMonoid.ofList_toList w]
          have hnil : w.toList = [] := List.eq_nil_of_length_eq_zero h0
          rw [hnil]
          rfl
        simp [Ne.symm hw, hlen]
  | succ t ih =>
      by_cases hlen : w.length = t + 1
      · have hne : w.toList ≠ [] := by
          intro hnil
          have : w.length = 0 := by simpa [FreeMonoid.length] using congrArg List.length hnil
          omega
        let uList := w.toList.dropLast
        let i := w.toList.getLast hne
        let w' : NCMonomial n := FreeMonoid.ofList uList
        have hw_decomp : w = w' * FreeMonoid.of i := by
          have hlist : (w' * FreeMonoid.of i).toList = w.toList := by
            change uList ++ [i] = w.toList
            exact List.dropLast_append_getLast hne
          exact (congrArg FreeMonoid.ofList hlist).symm
        have hw'_len : w'.length = t := by
          change uList.length = t
          have hl : w.toList.length = t + 1 := hlen
          simp only [uList, List.length_dropLast, hl, Nat.add_sub_cancel]
        rw [hw_decomp, HomogNCABP.coeff_stateFormal_mul_of _ t ht w' i q]
        simp only [HomogNCABP.stepRow]
        have hih : ∀ u : Fin s,
            ((nfaCountHomogABP R N d).stateFormal t (Nat.le_of_succ_le ht) u).coeff w' =
              ∑ q₀ : Fin s, (if N.start q₀ = true then (1 : R) else 0) *
                (nfaReachCount N q₀ w'.toList u : R) := by
          intro u
          rw [ih (Nat.le_of_succ_le ht) u w']
          simp [hw'_len]
        simp_rw [hih]
        dsimp only [w']
        simp only [FreeMonoid.toList_ofList]
        simp only [nfaCountHomogABP]
        have hto : w.toList = uList ++ [i] := (List.dropLast_append_getLast hne).symm
        rw [← hw_decomp]
        simp only [hlen, ↓reduceIte]
        rw [hto]
        simp_rw [nfaReachCount_append]
        have hstep1 : ∀ qm : Fin s, (nfaReachCount N qm [i] q : R) =
            if N.step qm i q = true then (1 : R) else 0 := by
          intro qm
          simp only [nfaReachCount]
          rw [Finset.sum_eq_single q]
          · by_cases hs : N.step qm i q = true <;> simp [hs]
          · intro x _ hne'
            simp [hne']
          · intro hnot
            exact absurd (Finset.mem_univ q) hnot
        simp_rw [Nat.cast_sum, Nat.cast_mul, hstep1, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      · rw [HomogNCABP.coeff_stateFormal_eq_zero_of_length_ne _ (t + 1) ht q w hlen]
        simp [hlen]

/-- **Path-Counting `HomogNCABP` Correctness (`ncCoeff_nfaCountHomogABP`):**
Over every commutative ring `R`, the `(w)` coefficient of `nfaCountHomogABP R N d` equals
`(nfaAcceptCount N w : R)` when `w.length = d` and `0` otherwise. -/
theorem ncCoeff_nfaCountHomogABP {R : Type*} [CommRing R] {s n : Nat}
    (N : RS59NFA (Fin s) (Fin n)) (d : Nat) (w : List (Fin n)) :
    ncCoeff w (nfaCountHomogABP R N d).evalFormal =
      if w.length = d then (nfaAcceptCount N w : R) else 0 := by
  change (HomogNCABP.evalFormal (nfaCountHomogABP R N d)).coeff (FreeMonoid.ofList w) = _
  rw [HomogNCABP.evalFormal]
  simp_rw [NonCommutativeFormulaAndABP.coeff_finset_sum]
  have hmul : ∀ q : Fin s,
      ((nfaCountHomogABP R N d).stateFormal d le_rfl q *
          ncC ((nfaCountHomogABP R N d).acceptVec q)).coeff (FreeMonoid.ofList w) =
        ((nfaCountHomogABP R N d).stateFormal d le_rfl q).coeff (FreeMonoid.ofList w) *
          (nfaCountHomogABP R N d).acceptVec q := by
    intro q
    exact ncCoeff_mul_ncConst ((nfaCountHomogABP R N d).stateFormal d le_rfl q)
      ((nfaCountHomogABP R N d).acceptVec q) w
  simp_rw [hmul, coeff_stateFormal_nfaCountHomogABP N d d le_rfl _ (FreeMonoid.ofList w)]
  change
    (∑ q : Fin s,
      (if w.length = d then
        ∑ q₀ : Fin s, (if N.start q₀ = true then (1 : R) else 0) * (nfaReachCount N q₀ w q : R)
      else 0) * (if N.accept q = true then (1 : R) else 0)) =
      if w.length = d then (nfaAcceptCount N w : R) else 0
  split_ifs with hlen
  · rw [nfaAcceptCount]
    simp_rw [Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₀ _ => Finset.sum_congr rfl fun q₁ _ => by
      split_ifs <;> simp
  · simp

/-- Transition matrix of NFA `N` on input letter `i`. -/
def nfaStepMat (R : Type*) [Zero R] [One R] {s n : Nat}
    (N : RS59NFA (Fin s) (Fin n)) (i : Fin n) : Matrix (Fin s) (Fin s) R :=
  Matrix.of fun q q' => if N.step q i q' = true then 1 else 0

/-- Layered `NCABP` of depth `d` and uniform width `s` counting accepting runs of NFA `N`. -/
def nfaCountABP (R : Type*) [Semiring R] {s n : Nat}
    (N : RS59NFA (Fin s) (Fin n)) (d : Nat) : NCABP R n d where
  width _ := s
  init q := if N.start q = true then 1 else 0
  final q := if N.accept q = true then 1 else 0
  edge _ _ i := nfaStepMat R N i

/-- Total size of `nfaCountABP R N d` is `(d + 1) * s`. -/
theorem nfaCountABP_totalSize {R : Type*} [Semiring R] {s n : Nat}
    (N : RS59NFA (Fin s) (Fin n)) (d : Nat) :
    (nfaCountABP R N d).totalSize = (d + 1) * s := by
  simp [NCABP.totalSize, nfaCountABP]

-- Prefix matrix product of `nfaCountABP` equals the path-count matrix.
private theorem evalPrefix_nfaCountABP_mat {R : Type*} [Semiring R] {s n d : Nat}
    (N : RS59NFA (Fin s) (Fin n)) (k : Nat) (hk : k ≤ d) (w : Fin k → Fin n) :
    (nfaCountABP R N d).evalPrefix k hk w =
      Matrix.of fun q₀ q₁ => (nfaReachCount N q₀ (List.ofFn w) q₁ : R) := by
  induction k with
  | zero =>
      change (1 : Matrix (Fin s) (Fin s) R) = _
      ext q₀ q₁
      simp [List.ofFn_zero, nfaReachCount, Matrix.one_apply]
  | succ k ih =>
      rw [NCABP.evalPrefix]
      have hmul :
          (nfaCountABP R N d).evalPrefix k (Nat.le_of_succ_le hk) (fun j => w j.castSucc) *
              (nfaCountABP R N d).edge k hk (w ⟨k, Nat.lt_succ_self k⟩) =
            (Matrix.of fun q₀ q₁ => (nfaReachCount N q₀ (List.ofFn fun j => w j.castSucc) q₁ : R)) *
              nfaStepMat R N (w ⟨k, Nat.lt_succ_self k⟩) :=
        congrArg₂ (· * ·) (ih (Nat.le_of_succ_le hk) (fun j => w j.castSucc)) rfl
      have hgoal :
          (Matrix.of fun q₀ q₁ => (nfaReachCount N q₀ (List.ofFn fun j => w j.castSucc) q₁ : R)) *
              nfaStepMat R N (w ⟨k, Nat.lt_succ_self k⟩) =
            Matrix.of fun q₀ q₁ => (nfaReachCount N q₀ (List.ofFn w) q₁ : R) := by
        ext q₀ q₁
        rw [Matrix.mul_apply, Matrix.of_apply, List.ofFn_succ', List.concat_eq_append]
        simp_rw [nfaReachCount_append, nfaStepMat, Matrix.of_apply, Nat.cast_sum, Nat.cast_mul]
        refine Finset.sum_congr rfl fun qm _ => ?_
        congr 1
        simp only [nfaReachCount]
        have hlast : (Fin.last k : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := rfl
        rw [hlast, Finset.sum_eq_single q₁]
        · by_cases hs : N.step qm (w ⟨k, Nat.lt_succ_self k⟩) q₁ = true
          · simp [hs]
          · simp [hs]
        · intro x _ hne
          simp [hne]
        · intro hnot
          exact absurd (Finset.mem_univ q₁) hnot
      exact hmul.trans hgoal

/-- Word coefficient computed by `nfaCountABP R N d` on `w : Fin d → Fin n` equals
`(nfaAcceptCount N (List.ofFn w) : R)`. -/
theorem evalWordCoeff_nfaCountABP {R : Type*} [Semiring R] {s n d : Nat}
    (N : RS59NFA (Fin s) (Fin n)) (w : Fin d → Fin n) :
    (nfaCountABP R N d).evalWordCoeff w = (nfaAcceptCount N (List.ofFn w) : R) := by
  have h1 : (nfaCountABP R N d).evalWordCoeff w =
      (fun q₀ : Fin s => if N.start q₀ = true then (1 : R) else 0) ⬝ᵥ
        (Matrix.of fun q₀ q₁ => (nfaReachCount N q₀ (List.ofFn w) q₁ : R)).mulVec
          (fun q₁ : Fin s => if N.accept q₁ = true then (1 : R) else 0) := by
    rw [NCABP.evalWordCoeff, evalPrefix_nfaCountABP_mat]
    rfl
  rw [h1]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  simp_rw [nfaAcceptCount, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_congr rfl fun q₀ _ => Finset.sum_congr rfl fun q₁ _ => ?_
  split_ifs <;> simp

/-- Exact polynomial coefficient of `nfaCountABP R N d`. -/
theorem ncCoeff_nfaCountABP {R : Type*} [Semiring R] {s n d : Nat}
    (N : RS59NFA (Fin s) (Fin n)) (w : List (Fin n)) :
    ncCoeff w (nfaCountABP R N d).evalPoly =
      if w.length = d then (nfaAcceptCount N w : R) else 0 := by
  rw [NCABP.evalPoly, ncCoeff_finset_sum]
  by_cases hlen : w.length = d
  · subst hlen
    let fw : Fin w.length → Fin n := fun i => w[i.val]'i.isLt
    have hof : List.ofFn fw = w := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp [fw]
    rw [Finset.sum_eq_single fw]
    · simp [ncCoeff_ncMonomial, hof, evalWordCoeff_nfaCountABP]
    · intro u _ hne
      rw [ncCoeff_ncMonomial]
      split_ifs with hEq
      · exfalso
        apply hne
        funext i
        have hg := congrArg (·[i.val]?) (hEq.trans hof.symm)
        rw [List.getElem?_eq_getElem (by simp : i.val < (List.ofFn u).length),
          List.getElem?_eq_getElem (by simp : i.val < (List.ofFn fw).length)] at hg
        simpa [List.getElem_ofFn, Fin.eta] using Option.some.inj hg
      · rfl
    · intro hnot
      exact absurd (Finset.mem_univ fw) hnot
  · simp only [hlen, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro u _
    rw [ncCoeff_ncMonomial]
    split_ifs with hEq
    · exfalso
      apply hlen
      rw [← hEq, List.length_ofFn]
    · rfl

/-! ## Section 3: Exponential `Perm_n` Lower Bound for `P (div N)` Over `ℚ` (`Theorem 17`) -/

/-- **Theorem 17 (`thm17_perm_nfa_div_abp_lb`):**
Over `ℚ`, if a layered `NCABP ℚ (n * n) n` `P` satisfies `ncPerm ℚ n = polyDivNFA N P.evalPoly`
for an `s`-state NFA `N`, then taking Hadamard product with `nfaCountABP ℚ N n` shows
`n.choose k ≤ P.width ⟨k, _⟩ * s` at every layer `k ≤ n`, hence `2^n ≤ P.totalSize * s` (and
`2^n ≤ (n + 1) * P.totalSize * s`). -/
theorem thm17_perm_nfa_div_abp_lb {n s : Nat}
    (N : RS59NFA (Fin s) (Fin (n * n))) (P : NCABP ℚ (n * n) n)
    (hdiv : ncPerm ℚ n = polyDivNFA N P.evalPoly) :
    (∀ k : Nat, (hk : k ≤ n) → n.choose k ≤ P.width ⟨k, Nat.lt_succ_of_le hk⟩ * s) ∧
      2 ^ n ≤ P.totalSize * s ∧
      2 ^ n ≤ (n + 1) * P.totalSize * s := by
  let C := nfaCountABP ℚ N n
  let H := ncabpHadamard P C
  have hlayer : ∀ (k : Nat) (hk : k ≤ n),
      n.choose k ≤ P.width ⟨k, Nat.lt_succ_of_le hk⟩ * s := by
    intro k hk
    let M : Matrix (SubsetCard n k) (SubsetCard n k) ℚ :=
      (nisanMat H.evalPoly n k).submatrix (subsetRowWord hk) (subsetColWord hk)
    let diag : SubsetCard n k → ℚ := fun S =>
      (nfaAcceptCount N
        (List.ofFn (subsetRowWord hk S) ++ List.ofFn (subsetColWord hk S)) : ℚ)
    have hdiag_pos : ∀ S : SubsetCard n k, 0 < diag S := by
      intro S
      let w := List.ofFn (subsetRowWord hk S) ++ List.ofFn (subsetColWord hk S)
      have h1 : (nisanMat (ncPerm ℚ n) n k).submatrix (subsetRowWord hk) (subsetColWord hk) S S =
          (1 : ℚ) := by
        rw [nisanMat_ncPerm_submatrix_eq_one ℚ hk]
        simp
      change ncCoeff w (ncPerm ℚ n) = 1 at h1
      rw [hdiv, ncCoeff_polyDivNFA] at h1
      have hacc : N.accepts w := by
        by_contra hnot
        simp [hnot] at h1
      have hnat : 0 < nfaAcceptCount N w := (nfaAcceptCount_pos_iff N w).mpr hacc
      exact Nat.cast_pos.mpr hnat
    have hM_diag : M = Matrix.diagonal diag := by
      ext S T
      let w := List.ofFn (subsetRowWord hk S) ++ List.ofFn (subsetColWord hk T)
      have hw_len : w.length = n := by
        simp only [w, List.length_append, List.length_ofFn]
        omega
      change ncCoeff w H.evalPoly = Matrix.diagonal diag S T
      rw [evalPoly_ncabpHadamard, ncCoeff_ncHadamard]
      change ncCoeff w P.evalPoly * ncCoeff w C.evalPoly = _
      rw [ncCoeff_nfaCountABP N w]
      simp only [hw_len, ↓reduceIte]
      have hperm_entry : ncCoeff w (ncPerm ℚ n) = if S = T then (1 : ℚ) else 0 := by
        have h1 : (nisanMat (ncPerm ℚ n) n k).submatrix (subsetRowWord hk) (subsetColWord hk) S T =
            (1 : Matrix (SubsetCard n k) (SubsetCard n k) ℚ) S T := by
          rw [nisanMat_ncPerm_submatrix_eq_one ℚ hk]
        simpa [nisanMat, Matrix.one_apply, w] using h1
      rw [hdiv, ncCoeff_polyDivNFA] at hperm_entry
      by_cases hST : S = T
      · subst hST
        simp only [ite_true, Matrix.diagonal_apply_eq] at hperm_entry ⊢
        have hacc : N.accepts w := by
          by_contra hnot
          simp [hnot] at hperm_entry
        simp only [hacc, ite_true] at hperm_entry
        rw [hperm_entry, one_mul]
      · simp only [hST, ite_false, Matrix.diagonal_apply_ne _ hST] at hperm_entry ⊢
        by_cases hacc : N.accepts w
        · simp only [hacc, ite_true] at hperm_entry
          rw [hperm_entry, zero_mul]
        · have hzero : nfaAcceptCount N w = 0 := by
            by_contra hnz
            exact hacc ((nfaAcceptCount_pos_iff N w).mp (Nat.pos_of_ne_zero hnz))
          rw [hzero, Nat.cast_zero, mul_zero]
    let Minv : Matrix (SubsetCard n k) (SubsetCard n k) ℚ :=
      Matrix.diagonal fun S => (diag S)⁻¹
    have hinv : M * Minv = 1 := by
      rw [hM_diag, Matrix.diagonal_mul_diagonal]
      ext S T
      by_cases hST : S = T
      · subst hST
        have hne : diag S ≠ 0 := ne_of_gt (hdiag_pos S)
        simp [hne]
      · simp [hST]
    have hrank_card : n.choose k ≤ (nisanMat H.evalPoly n k).rank := by
      calc
        n.choose k = Fintype.card (SubsetCard n k) := (card_subsetCard n k).symm
        _ = (1 : Matrix (SubsetCard n k) (SubsetCard n k) ℚ).rank := by
            rw [Matrix.rank_one]
        _ = (M * Minv).rank := by rw [hinv]
        _ ≤ M.rank := Matrix.rank_mul_le_left M Minv
        _ ≤ (nisanMat H.evalPoly n k).rank := Matrix.rank_submatrix_le _ _ _
    have hwidth : (nisanMat H.evalPoly n k).rank ≤ P.width ⟨k, Nat.lt_succ_of_le hk⟩ * s := by
      have hle := rank_nisanMat_ncabpHadamard_le P C k hk
      simpa [H, C, nfaCountABP] using hle
    exact le_trans hrank_card hwidth
  have hsum : 2 ^ n ≤ P.totalSize * s := by
    calc
      2 ^ n = ∑ k ∈ Finset.range (n + 1), n.choose k := (Nat.sum_range_choose n).symm
      _ = ∑ k : Fin (n + 1), n.choose k.val := Fin.sum_univ_eq_sum_range (fun k => n.choose k) (n + 1) |>.symm
      _ ≤ ∑ k : Fin (n + 1), P.width k * s := by
          refine Finset.sum_le_sum fun k _ => hlayer k.val (Nat.le_of_lt_succ k.isLt)
      _ = (∑ k : Fin (n + 1), P.width k) * s := (Finset.sum_mul Finset.univ P.width s).symm
      _ = P.totalSize * s := rfl
  have hmul : P.totalSize * s ≤ (n + 1) * P.totalSize * s := by
    rw [Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  exact ⟨hlayer, hsum, le_trans hsum hmul⟩

/-- **Theorem 17 Characteristic-`2` Negative Control (`thm17_zmod2_cancellation_counterexample`):**
Over `ZMod 2`, a `2`-state NFA with two accepting paths on every word makes `nfaCountABP (ZMod 2) N d`
vanish identically, breaking the path-counting Hadamard step. -/
theorem thm17_zmod2_cancellation_counterexample (n d : Nat) :
    let N : RS59NFA (Fin 2) (Fin n) :=
      { start := fun _ => true
        step := fun q _ q' => decide (q = q')
        accept := fun _ => true }
    (nfaCountABP (ZMod 2) N d).evalPoly = 0 := by
  dsimp only
  let N : RS59NFA (Fin 2) (Fin n) :=
    { start := fun _ => true
      step := fun q _ q' => decide (q = q')
      accept := fun _ => true }
  apply ncCoeff_ext
  intro w
  rw [ncCoeff_nfaCountABP, ncCoeff_zero]
  split_ifs with hlen
  · have hreach : ∀ (q₀ q₁ : Fin 2) (u : List (Fin n)),
        nfaReachCount N q₀ u q₁ = if q₀ = q₁ then 1 else 0 := by
      intro q₀ q₁ u
      induction u generalizing q₀ with
      | nil => simp [nfaReachCount]
      | cons a us ih =>
          simp only [nfaReachCount]
          rw [Finset.sum_eq_single q₀]
          · simp [N, ih]
          · intro qm _ hne
            simp [N, Ne.symm hne]
          · intro hnot
            exact absurd (Finset.mem_univ q₀) hnot
    have hcnt : nfaAcceptCount N w = 2 := by
      simp [nfaAcceptCount, N, hreach]
    rw [hcnt]
    decide
  · rfl

/-! ## Section 4: Poly-Time and `NC²` PIT for `P (div N)` Over `ℚ` (`Theorem 19`) -/

/-- Hadamard product of `P : HomogNCABP ℚ n d W` with `nfaCountHomogABP ℚ N d`. -/
def nfaDivHadamardABP {s n d W : Nat}
    (N : RS59NFA (Fin s) (Fin n)) (P : HomogNCABP ℚ n d W) : HomogNCABP ℚ n d (W * s) :=
  homogABPHadamard P (nfaCountHomogABP ℚ N d)

/-- Over `ℚ`, `(nfaDivHadamardABP N P).evalFormal = 0` iff `polyDivNFA N P.evalFormal = 0`. -/
theorem evalFormal_nfaDivHadamardABP_eq_zero_iff {s n d W : Nat}
    (N : RS59NFA (Fin s) (Fin n)) (P : HomogNCABP ℚ n d W) :
    (nfaDivHadamardABP N P).evalFormal = 0 ↔ polyDivNFA N P.evalFormal = 0 := by
  have hev : (nfaDivHadamardABP N P).evalFormal =
      ncHadamard P.evalFormal (nfaCountHomogABP ℚ N d).evalFormal := by
    simpa [nfaDivHadamardABP] using evalFormal_homogABPHadamard P (nfaCountHomogABP ℚ N d)
  constructor
  · intro hzero
    apply ncCoeff_ext
    intro w
    rw [ncCoeff_polyDivNFA, ncCoeff_zero]
    split_ifs with hacc
    · by_cases hlen : w.length = d
      · have h0 := congrArg (ncCoeff w) hzero
        rw [hev, ncCoeff_ncHadamard, ncCoeff_nfaCountHomogABP] at h0
        simp only [hlen, ↓reduceIte, ncCoeff_zero] at h0
        have hpos : (nfaAcceptCount N w : ℚ) ≠ 0 :=
          ne_of_gt (Nat.cast_pos.mpr ((nfaAcceptCount_pos_iff N w).mpr hacc))
        exact (mul_eq_zero.mp h0).resolve_right hpos
      · exact HomogNCABP.coeff_evalFormal_eq_zero_of_length_ne P (FreeMonoid.ofList w) hlen
    · rfl
  · intro hzero
    apply ncCoeff_ext
    intro w
    rw [hev, ncCoeff_ncHadamard, ncCoeff_nfaCountHomogABP, ncCoeff_zero]
    split_ifs with hlen
    · by_cases hacc : N.accepts w
      · have h0 := congrArg (ncCoeff w) hzero
        rw [ncCoeff_polyDivNFA] at h0
        simp only [hacc, ↓reduceIte, ncCoeff_zero] at h0
        rw [h0, zero_mul]
      · have hc0 : nfaAcceptCount N w = 0 := by
          by_contra hnz
          exact hacc ((nfaAcceptCount_pos_iff N w).mp (Nat.pos_of_ne_zero hnz))
        rw [hc0, Nat.cast_zero, mul_zero]
    · rw [mul_zero]

/-- Deterministic polynomial-time zero test for `polyDivNFA N P.evalFormal = 0` over `ℚ`. -/
def nfaDivZeroTest {s n d W : Nat}
    (N : RS59NFA (Fin s) (Fin n)) (P : HomogNCABP ℚ n d W) : Bool :=
  razShpilkaZeroTest (nfaDivHadamardABP N P)

/-- **Theorem 19(1) (`thm19_nfa_div_zero_test_iff`):**
Over `ℚ`, `nfaDivZeroTest N P = true ↔ polyDivNFA N P.evalFormal = 0`. -/
theorem thm19_nfa_div_zero_test_iff {s n d W : Nat}
    (N : RS59NFA (Fin s) (Fin n)) (P : HomogNCABP ℚ n d W) :
    nfaDivZeroTest N P = true ↔ polyDivNFA N P.evalFormal = 0 := by
  rw [nfaDivZeroTest, raz_shpilka_ncabp_zero_iff]
  exact evalFormal_nfaDivHadamardABP_eq_zero_iff N P

/-- Operation-counted wrapper for `nfaDivZeroTest`. -/
noncomputable def nfaDivZeroTestCounted {s n d W : Nat}
    (N : RS59NFA (Fin s) (Fin n)) (P : HomogNCABP ℚ n d W) : OpCounted Bool :=
  razShpilkaZeroTestCounted (nfaDivHadamardABP N P)

/-- **Theorem 19(1) Op-Count Bound (`thm19_nfa_div_zero_test_opCount_le`):**
`nfaDivZeroTestCounted N P` runs in `≤ 6 * d * n * (W * s)^3 + 2 * (W * s)^2 + W * s + 1`
field operations over `ℚ`. -/
theorem thm19_nfa_div_zero_test_opCount_le {s n d W : Nat}
    (N : RS59NFA (Fin s) (Fin n)) (P : HomogNCABP ℚ n d W) :
    (nfaDivZeroTestCounted N P).ops ≤
      6 * d * n * (W * s) ^ 3 + 2 * (W * s) ^ 2 + W * s + 1 :=
  raz_shpilka_opCount_bound (nfaDivHadamardABP N P)

/-- `NC²` Boolean circuit deciding `polyDivNFA N P.evalFormal = 0` over `ℚ`. -/
def nfaDivZeroTestNC2Circ {s n d W : Nat}
    (N : RS59NFA (Fin s) (Fin n)) (P : HomogNCABP ℚ n d W) :=
  abpRatZeroTestNC2Circ (nfaDivHadamardABP N P)

/-- Encoded Boolean circuit input for `nfaDivZeroTestNC2Circ N P`. -/
def nfaDivZeroTestNC2Input {s n d W : Nat}
    (N : RS59NFA (Fin s) (Fin n)) (P : HomogNCABP ℚ n d W) :=
  abpIntZeroTestInput (abpRatClearDenom (nfaDivHadamardABP N P))

/-- **Theorem 19(2) (`thm19_nfa_div_zero_test_nc2_iff`):**
Over `ℚ`, the Boolean circuit `nfaDivZeroTestNC2Circ N P` decides `polyDivNFA N P.evalFormal = 0`. -/
theorem thm19_nfa_div_zero_test_nc2_iff {s n d W : Nat}
    (N : RS59NFA (Fin s) (Fin n)) (P : HomogNCABP ℚ n d W) :
    BoolCirc.eval (nfaDivZeroTestNC2Circ N P) (nfaDivZeroTestNC2Input N P) 0 = true ↔
      polyDivNFA N P.evalFormal = 0 := by
  rw [nfaDivZeroTestNC2Circ, nfaDivZeroTestNC2Input, thm8_abpRatZeroTestNC2Circ_sound]
  rw [decide_eq_true_iff]
  exact evalFormal_nfaDivHadamardABP_eq_zero_iff N P

/-- **Theorem 19(2) Depth Bound (`thm19_nfa_div_zero_test_nc2_depth_le`):**
`nfaDivZeroTestNC2Circ N P` has `O(log² (W * s · d))` depth (`NC²`). -/
theorem thm19_nfa_div_zero_test_nc2_depth_le {s n d W : Nat}
    (N : RS59NFA (Fin s) (Fin n)) (P : HomogNCABP ℚ n d W) :
    have params := abpIntNC2Params (abpRatClearDenom (nfaDivHadamardABP N P))
    have M := 2 * max 1 (W * s * (W * s))
    BoolCirc.depth (nfaDivZeroTestNC2Circ N P) ≤
      params.1 * (12 * Nat.clog 2 M + 18 * params.2 + 13) + (2 * params.2 + 3) :=
  thm8_abpIntZeroTestNC2Circ_depth_le (abpRatClearDenom (nfaDivHadamardABP N P))

/-- **Theorem 19(2) Size Bound (`thm19_nfa_div_zero_test_nc2_size_le`):**
`nfaDivZeroTestNC2Circ N P` has polynomial Boolean circuit size in `2^params.1`, `2^params.2`, and `W * s`. -/
theorem thm19_nfa_div_zero_test_nc2_size_le {s n d W : Nat}
    (N : RS59NFA (Fin s) (Fin n)) (P : HomogNCABP ℚ n d W) :
    have params := abpIntNC2Params (abpRatClearDenom (nfaDivHadamardABP N P))
    have M := 2 * max 1 (W * s * (W * s))
    BoolCirc.size (nfaDivZeroTestNC2Circ N P) ≤
      2 ^ params.1 * (M ^ 2 * ((172 * M + 55) * (2 ^ params.2) ^ 2)) + 9 * 2 ^ params.2 :=
  thm8_abpIntZeroTestNC2Circ_size_le (abpRatClearDenom (nfaDivHadamardABP N P))

/-- **Theorem 19 Characteristic-`2` `a_m = 2` Negative Control (`thm19_zmod2_negative_control`):**
Over `ZMod 2`, a nonzero polynomial `P` (`= x₀`) intersected with a `2`-state NFA having
`a_m = 2` accepting paths on `[x₀]` gives `(homogABPHadamard P (nfaCountHomogABP (ZMod 2) N 1)).evalFormal = 0`
even though `polyDivNFA N P.evalFormal ≠ 0`. -/
theorem thm19_zmod2_negative_control :
    let P : HomogNCABP (ZMod 2) 1 1 1 :=
      { startVec := fun _ => 1
        layerWeight := fun _ _ _ _ => 1
        acceptVec := fun _ => 1 }
    let N : RS59NFA (Fin 2) (Fin 1) :=
      { start := fun _ => true
        step := fun q _ q' => decide (q = q')
        accept := fun _ => true }
    polyDivNFA N P.evalFormal ≠ 0 ∧
      (homogABPHadamard P (nfaCountHomogABP (ZMod 2) N 1)).evalFormal = 0 := by
  dsimp only
  let P : HomogNCABP (ZMod 2) 1 1 1 :=
    { startVec := fun _ => 1
      layerWeight := fun _ _ _ _ => 1
      acceptVec := fun _ => 1 }
  let N : RS59NFA (Fin 2) (Fin 1) :=
    { start := fun _ => true
      step := fun q _ q' => decide (q = q')
      accept := fun _ => true }
  have hP0 : ncCoeff [⟨0, by decide⟩] P.evalFormal = 1 := by
    change (P.evalFormal).coeff (FreeMonoid.of ⟨0, by decide⟩) = 1
    rw [HomogNCABP.evalFormal, Finset.sum_eq_single (⟨0, by decide⟩ : Fin 1)]
    · have hst0 :
          ((P.stateFormal 1 le_rfl ⟨0, by decide⟩ * ncConst (P.acceptVec ⟨0, by decide⟩))).coeff
              (FreeMonoid.of ⟨0, by decide⟩) =
            (P.stateFormal 1 le_rfl ⟨0, by decide⟩).coeff (FreeMonoid.of ⟨0, by decide⟩) *
              P.acceptVec ⟨0, by decide⟩ :=
        ncCoeff_mul_ncConst (P.stateFormal 1 le_rfl ⟨0, by decide⟩) (P.acceptVec ⟨0, by decide⟩)
          [⟨0, by decide⟩]
      change ((P.stateFormal 1 le_rfl ⟨0, by decide⟩ * ncConst (P.acceptVec ⟨0, by decide⟩))).coeff
          (FreeMonoid.of ⟨0, by decide⟩) = 1
      rw [hst0]
      have hst := HomogNCABP.coeff_stateFormal_mul_of P 0 Nat.zero_lt_one (1 : NCMonomial 1)
        ⟨0, by decide⟩ ⟨0, by decide⟩
      simp only [one_mul, HomogNCABP.stepRow, HomogNCABP.stateFormal, P, ncC_eq_single,
        MonoidAlgebra.coeff_single, Finset.sum_const, Finset.card_fin,
        mul_one] at hst ⊢
      simpa using hst
    · intro v _ hne; exact absurd (Fin.eq_zero v) hne
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  constructor
  · intro h0
    have hacc : N.accepts [⟨0, by decide⟩] :=
      ⟨⟨0, by decide⟩, ⟨0, by decide⟩, rfl, ⟨⟨0, by decide⟩, rfl, rfl⟩, rfl⟩
    have hc := congrArg (ncCoeff [⟨0, by decide⟩]) h0
    rw [ncCoeff_polyDivNFA, ncCoeff_zero] at hc
    split_ifs at hc with hna
    · rw [hP0] at hc
      exact absurd hc (by decide)
    · exact hna hacc
  · apply ncCoeff_ext
    intro w
    rw [evalFormal_homogABPHadamard, ncCoeff_ncHadamard, ncCoeff_nfaCountHomogABP, ncCoeff_zero]
    split_ifs with hlen
    · have hreach : ∀ (q₀ q₁ : Fin 2) (u : List (Fin 1)),
          nfaReachCount N q₀ u q₁ = if q₀ = q₁ then 1 else 0 := by
        intro q₀ q₁ u
        induction u generalizing q₀ with
        | nil => simp [nfaReachCount]
        | cons a us ih =>
            simp only [nfaReachCount]
            rw [Finset.sum_eq_single q₀]
            · simp [N, ih]
            · intro qm _ hne
              simp [N, Ne.symm hne]
            · intro hnot
              exact absurd (Finset.mem_univ q₀) hnot
      have hcnt : nfaAcceptCount N w = 2 := by
        simp [nfaAcceptCount, N, hreach]
      rw [hcnt]
      have h2 : ((2 : Nat) : ZMod 2) = 0 := by decide
      rw [h2, mul_zero]
    · rw [mul_zero]

end PNP.AJ09NFADichotomyCore
