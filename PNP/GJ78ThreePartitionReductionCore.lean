/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GJ78NumberProblemAndPseudoPolyCore
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Garey–Johnson (1978) `3-SAT → 3DM → N3DM → 3-PARTITION` Strong `NP`-Completeness Core

This module constructs and verifies the complete polynomial-value reduction chain proving
that **`3-PARTITION`** is strongly `NP`-complete (M. R. Garey & D. S. Johnson,
*J. ACM* **25**(3):499–508, 1978, `doi:10.1145/322077.322090`):

1. **Concrete Combinatorial Formulations:**
   - `Formula3SAT` / `Satisfiable3SAT` (`3-SAT`),
   - `ThreeDMInst` / `ThreeDMYes` (`3DM`: 3-Dimensional Matching),
   - `N3DMInst` / `N3DMYes` (`N3DM`: Numerical 3-Dimensional Matching),
   - `ThreePartInst` / `ThreePartWellFormed` / `ThreePartYes` (`3-PARTITION`, with exact
     quarter-to-half bounds `B < 4 * a ∧ 2 * a < B` forcing every `B`-sum bin to contain
     **exactly 3** items, proved in `threePart_subset_card_eq_three`).
2. **Stage 1 (`3-SAT ≤_p 3DM`, `reduce3SATTo3DM_iff`):**
   Garey–Johnson's variable-ring + clause-tip + garbage-collector gadget with `2 * n * k`
   elements per coordinate and `O(n² · k²)` triples.
3. **Stage 2 (`3DM ≤_p N3DM`, `reduce3DMToN3DM_iff`):**
   Carry-free 4-digit base-`R` packing (`R = 2 * T + 2 * m + 16`) with a 3-cycle toggle
   per `3DM` triple (`3 * T` triples, `maxVal < R⁴ = O(T⁴)` strictly polynomial).
4. **Stage 3 (`N3DM ≤_p 3-PARTITION`, `reduceN3DMTo3Part_iff`):**
   Three-tier shifted weights `{11·S + x, 12·S + y, 17·S + z}` with target `B = 40·S + T`
   (`S = 4·M`), guaranteeing `B/4 < a_i < B/2`, unique tier decomposition `{11, 12, 17}`,
   and linear magnitude blowup `maxVal ≤ 161 · (maxVal_in + 1)`.
5. **Combined Polynomial-Value Reduction (`gj78_3sat_to_3partition_poly_val`):**
   Every `3-CNF` formula `φ` satisfies `Satisfiable3SAT φ ↔ ThreePartYes (reduce3SATTo3Part φ)`,
   with `ThreePartWellFormed` and strictly polynomial `maxVal` in both `φ.size` and the
   output instance length.
-/

namespace PNP.GJ78StrongNP

/-! ## Section 1: Concrete `3-SAT`, `3DM`, `N3DM`, and `3-PARTITION` Formulations -/

/-- A propositional literal over `n` variables (`var : Fin n`, polarity `pos : Bool`). -/
structure Lit3 (n : Nat) where
  -- Variable index in `Fin n`.
  var : Fin n
  -- `true` for positive literal `x_i`, `false` for negated literal `¬x_i`.
  pos : Bool
  deriving DecidableEq, Repr

/-- A 3-literal disjunctive clause over `n` variables. -/
structure Clause3 (n : Nat) where
  -- First literal of the clause.
  l1 : Lit3 n
  -- Second literal of the clause.
  l2 : Lit3 n
  -- Third literal of the clause.
  l3 : Lit3 n
  deriving DecidableEq, Repr

/-- A `3-CNF` formula with `numVars` variables and a list of 3-literal clauses. -/
structure Formula3SAT where
  -- Number of Boolean variables.
  numVars : Nat
  -- List of 3-clauses over `Fin numVars`.
  clauses : List (Clause3 numVars)
  deriving DecidableEq, Repr

/-- Syntactic size measure of a `3-SAT` formula (`numVars + clauses.length + 1`). -/
def Formula3SAT.size (φ : Formula3SAT) : Nat :=
  φ.numVars + φ.clauses.length + 1

/-- Evaluate a literal `l` under assignment `a : Fin n → Bool`. -/
def evalLit3 {n : Nat} (a : Fin n → Bool) (l : Lit3 n) : Bool :=
  if l.pos then a l.var else !(a l.var)

/-- `evalLit3 a l = true` iff `a l.var = l.pos`. -/
theorem evalLit3_eq_true_iff {n : Nat} (a : Fin n → Bool) (l : Lit3 n) :
    evalLit3 a l = true ↔ a l.var = l.pos := by
  cases hpos : l.pos <;> simp [evalLit3, hpos]

/-- Evaluate a 3-clause under assignment `a`. -/
def evalClause3 {n : Nat} (a : Fin n → Bool) (c : Clause3 n) : Bool :=
  evalLit3 a c.l1 || evalLit3 a c.l2 || evalLit3 a c.l3

/-- `evalClause3 a c = true` iff at least one of its three literals evaluates to `true`. -/
theorem evalClause3_eq_true_iff {n : Nat} (a : Fin n → Bool) (c : Clause3 n) :
    evalClause3 a c = true ↔
      evalLit3 a c.l1 = true ∨ evalLit3 a c.l2 = true ∨ evalLit3 a c.l3 = true := by
  simp [evalClause3, Bool.or_eq_true, or_assoc]

/-- Satisfiability of a `3-CNF` formula `φ`. -/
def Satisfiable3SAT (φ : Formula3SAT) : Prop :=
  ∃ a : Fin φ.numVars → Bool, ∀ c ∈ φ.clauses, evalClause3 a c = true

/-- `NumberProblem` packaging for `3-SAT` (`maxVal = 1`, pure non-number problem). -/
def threeSATProblem : NumberProblem Formula3SAT where
  Yes := Satisfiable3SAT
  bitLen := Formula3SAT.size
  maxVal _ := 1

/-- Concrete instance of `3DM` (3-Dimensional Matching): three `m`-element sets
`W = X = Y = Fin m` and an explicit list of allowed triples `M ⊆ W × X × Y`. -/
structure ThreeDMInst where
  -- Common cardinality `m = |W| = |X| = |Y|`.
  m : Nat
  -- List of permitted triples `(w, x, y)`.
  triples : List (Fin m × Fin m × Fin m)
  deriving DecidableEq

/-- `3DM` decision predicate: there exist bijections `f, g : Fin m → Fin m` such that
`(w, f w, g w) ∈ inst.triples` for every `w : Fin m`. -/
def ThreeDMYes (inst : ThreeDMInst) : Prop :=
  ∃ f g : Fin inst.m → Fin inst.m,
    Function.Bijective f ∧ Function.Bijective g ∧
    ∀ w : Fin inst.m, (w, f w, g w) ∈ inst.triples

/-- Equivalence between `ThreeDMYes` and the `Finset` formulation of `m` disjoint triples. -/
theorem threeDMYes_iff_finset (inst : ThreeDMInst) :
    ThreeDMYes inst ↔
      ∃ M : Finset (Fin inst.m × Fin inst.m × Fin inst.m),
        M.card = inst.m ∧
        (∀ t ∈ M, t ∈ inst.triples) ∧
        (∀ t₁ ∈ M, ∀ t₂ ∈ M, t₁.1 = t₂.1 → t₁ = t₂) ∧
        (∀ t₁ ∈ M, ∀ t₂ ∈ M, t₁.2.1 = t₂.2.1 → t₁ = t₂) ∧
        (∀ t₁ ∈ M, ∀ t₂ ∈ M, t₁.2.2 = t₂.2.2 → t₁ = t₂) := by
  constructor
  · rintro ⟨f, g, hf, hg, hmem⟩
    let emb : Fin inst.m ↪ Fin inst.m × Fin inst.m × Fin inst.m :=
      ⟨fun w => (w, f w, g w), fun w₁ w₂ h => by injection h⟩
    refine ⟨Finset.univ.map emb, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Finset.card_map]
    · intro t ht
      rcases Finset.mem_map.mp ht with ⟨w, _, rfl⟩
      exact hmem w
    · intro t₁ ht₁ t₂ ht₂ h
      rcases Finset.mem_map.mp ht₁ with ⟨w₁, _, rfl⟩
      rcases Finset.mem_map.mp ht₂ with ⟨w₂, _, rfl⟩
      have hw : w₁ = w₂ := h
      subst hw; rfl
    · intro t₁ ht₁ t₂ ht₂ h
      rcases Finset.mem_map.mp ht₁ with ⟨w₁, _, rfl⟩
      rcases Finset.mem_map.mp ht₂ with ⟨w₂, _, rfl⟩
      have hw : w₁ = w₂ := hf.1 h
      subst hw; rfl
    · intro t₁ ht₁ t₂ ht₂ h
      rcases Finset.mem_map.mp ht₁ with ⟨w₁, _, rfl⟩
      rcases Finset.mem_map.mp ht₂ with ⟨w₂, _, rfl⟩
      have hw : w₁ = w₂ := hg.1 h
      subst hw; rfl
  · rintro ⟨M, hcard, hmem, h1, h2, h3⟩
    have himg : M.image Prod.fst = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_image_of_injOn (fun a ha b hb h => h1 a ha b hb h), hcard, Finset.card_fin]
    have hex : ∀ w : Fin inst.m, ∃ t ∈ M, t.1 = w := by
      intro w
      have hw : w ∈ M.image Prod.fst := himg.symm ▸ Finset.mem_univ w
      exact Finset.mem_image.mp hw
    choose tFn htM ht1 using hex
    refine ⟨fun w => (tFn w).2.1, fun w => (tFn w).2.2, ?_, ?_, ?_⟩
    · refine (Finite.injective_iff_bijective).mp fun w₁ w₂ h => ?_
      have heq : tFn w₁ = tFn w₂ := h2 _ (htM w₁) _ (htM w₂) h
      rw [← ht1 w₁, ← ht1 w₂, heq]
    · refine (Finite.injective_iff_bijective).mp fun w₁ w₂ h => ?_
      have heq : tFn w₁ = tFn w₂ := h3 _ (htM w₁) _ (htM w₂) h
      rw [← ht1 w₁, ← ht1 w₂, heq]
    · intro w
      have heq : (w, (tFn w).2.1, (tFn w).2.2) = tFn w := by
        rcases h : tFn w with ⟨a, b, c⟩
        have ha : a = w := by simpa [h] using ht1 w
        subst ha; rfl
      rw [heq]
      exact hmem _ (htM w)

/-- `NumberProblem` packaging for `3DM`. -/
def threeDMProblem : NumberProblem ThreeDMInst where
  Yes := ThreeDMYes
  bitLen inst := inst.m + inst.triples.length + 1
  maxVal _ := 1

/-- Concrete instance of `N3DM` (Numerical 3-Dimensional Matching): three lists
`xs, ys, zs` of length `m` and a target integer `target`. -/
structure N3DMInst where
  -- Number of triples `m`.
  m : Nat
  -- First coordinate weights.
  xs : List Nat
  -- Second coordinate weights.
  ys : List Nat
  -- Third coordinate weights.
  zs : List Nat
  -- Common triple sum target.
  target : Nat
  -- Length proof for `xs`.
  hxs : xs.length = m
  -- Length proof for `ys`.
  hys : ys.length = m
  -- Length proof for `zs`.
  hzs : zs.length = m
  deriving DecidableEq

/-- `N3DM` decision predicate: bijections `f, g : Fin m → Fin m` pairing each `xs[i]` with
`ys[f i]` and `zs[g i]` to sum to `target`. -/
def N3DMYes (inst : N3DMInst) : Prop :=
  ∃ f g : Fin inst.m → Fin inst.m,
    Function.Bijective f ∧ Function.Bijective g ∧
    ∀ i : Fin inst.m,
      inst.xs[i.1]'(inst.hxs.symm ▸ i.2) +
      inst.ys[(f i).1]'(inst.hys.symm ▸ (f i).2) +
      inst.zs[(g i).1]'(inst.hzs.symm ▸ (g i).2) = inst.target

/-- `NumberProblem` packaging for `N3DM`. -/
def n3dmProblem : NumberProblem N3DMInst where
  Yes := N3DMYes
  bitLen inst := 3 * inst.m + 1
  maxVal inst := max inst.target (max (listMax inst.xs) (max (listMax inst.ys) (listMax inst.zs)))

/-- Express `l.sum` as `∑ i : Fin l.length, l[i.1]`. -/
theorem list_sum_eq_fin_sum (l : List Nat) :
    l.sum = ∑ i : Fin l.length, l[i.1] := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.sum_cons, ih, List.length_cons, Fin.sum_univ_succ]
      rfl

/-- Every YES-instance of `N3DM` has total weight sum `xs.sum + ys.sum + zs.sum = m * target`. -/
theorem n3dmYes_sum_eq {inst : N3DMInst} (h : N3DMYes inst) :
    inst.xs.sum + inst.ys.sum + inst.zs.sum = inst.m * inst.target := by
  rcases h with ⟨f, g, hf, hg, hsum⟩
  have hxs : inst.xs.sum = ∑ i : Fin inst.m, inst.xs[i.1]'(inst.hxs.symm ▸ i.2) := by
    rw [list_sum_eq_fin_sum inst.xs]
    refine Finset.sum_equiv (finCongr inst.hxs) (by simp) fun i _ => rfl
  have hys : inst.ys.sum = ∑ i : Fin inst.m, inst.ys[(f i).1]'(inst.hys.symm ▸ (f i).2) := by
    have h1 : inst.ys.sum = ∑ j : Fin inst.m, inst.ys[j.1]'(inst.hys.symm ▸ j.2) := by
      rw [list_sum_eq_fin_sum inst.ys]
      refine Finset.sum_equiv (finCongr inst.hys) (by simp) fun i _ => rfl
    rw [h1]
    exact (Equiv.sum_comp (Equiv.ofBijective f hf)
      (fun j : Fin inst.m => inst.ys[j.1]'(inst.hys.symm ▸ j.2))).symm
  have hzs : inst.zs.sum = ∑ i : Fin inst.m, inst.zs[(g i).1]'(inst.hzs.symm ▸ (g i).2) := by
    have h1 : inst.zs.sum = ∑ k : Fin inst.m, inst.zs[k.1]'(inst.hzs.symm ▸ k.2) := by
      rw [list_sum_eq_fin_sum inst.zs]
      refine Finset.sum_equiv (finCongr inst.hzs) (by simp) fun i _ => rfl
    rw [h1]
    exact (Equiv.sum_comp (Equiv.ofBijective g hg)
      (fun k : Fin inst.m => inst.zs[k.1]'(inst.hzs.symm ▸ k.2))).symm
  rw [hxs, hys, hzs, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [hsum, Finset.sum_const, Finset.card_fin, smul_eq_mul]

/-- Concrete instance of `3-PARTITION`: `m` bins, `3 * m` item weights, and target `B`. -/
structure ThreePartInst where
  -- Number of triples (bins) `m`.
  m : Nat
  -- List of `3 * m` item weights.
  weights : List Nat
  -- Target sum `B` per triple.
  B : Nat
  -- Length proof `weights.length = 3 * m`.
  hlen : weights.length = 3 * m
  deriving DecidableEq, Repr

/-- Garey–Johnson well-formedness for `3-PARTITION`:
every weight satisfies `B / 4 < a < B / 2` (`B < 4 * a ∧ 2 * a < B`) and `weights.sum = m * B`. -/
def ThreePartWellFormed (inst : ThreePartInst) : Prop :=
  (∀ a ∈ inst.weights, inst.B < 4 * a ∧ 2 * a < inst.B) ∧
  inst.weights.sum = inst.m * inst.B

/-- `3-PARTITION` decision predicate: there is a bin assignment `assign : Fin (3 * m) → Fin m`
such that every bin `b : Fin m` sums to `B`. -/
def ThreePartYes (inst : ThreePartInst) : Prop :=
  ∃ assign : Fin (3 * inst.m) → Fin inst.m,
    ∀ b : Fin inst.m,
      ∑ i ∈ Finset.univ.filter (fun i : Fin (3 * inst.m) => assign i = b),
        inst.weights[i.1]'(inst.hlen.symm ▸ i.2) = inst.B

/-- `NumberProblem` packaging for `3-PARTITION`. -/
def threePartProblem : NumberProblem ThreePartInst where
  Yes := ThreePartYes
  bitLen inst := 3 * inst.m + 1
  maxVal inst := max inst.B (listMax inst.weights)

/-- **Exact Cardinality-3 Forcing Lemma (`threePart_subset_card_eq_three`):**
Whenever `0 < B` and every item satisfies `B < 4 * a ∧ 2 * a < B` (`B/4 < a < B/2`), ANY
subset `S` whose weights sum to `B` MUST have cardinality **exactly 3**! -/
theorem threePart_subset_card_eq_three {inst : ThreePartInst}
    (hBpos : 0 < inst.B)
    (hbounds : ∀ a ∈ inst.weights, inst.B < 4 * a ∧ 2 * a < inst.B)
    (S : Finset (Fin (3 * inst.m)))
    (hsum : ∑ i ∈ S, inst.weights[i.1]'(inst.hlen.symm ▸ i.2) = inst.B) :
    S.card = 3 := by
  have h2 : ∀ i ∈ S, 2 * inst.weights[i.1]'(inst.hlen.symm ▸ i.2) < inst.B := fun i _ =>
    (hbounds _ (List.getElem_mem _)).2
  have h4 : ∀ i ∈ S, inst.B < 4 * inst.weights[i.1]'(inst.hlen.symm ▸ i.2) := fun i _ =>
    (hbounds _ (List.getElem_mem _)).1
  by_cases hne : S.Nonempty
  · have hlt2 : ∑ i ∈ S, 2 * inst.weights[i.1]'(inst.hlen.symm ▸ i.2) < ∑ _i ∈ S, inst.B :=
      Finset.sum_lt_sum_of_nonempty hne h2
    rw [← Finset.mul_sum, hsum, Finset.sum_const, smul_eq_mul] at hlt2
    have hgt4 : ∑ _i ∈ S, inst.B < ∑ i ∈ S, 4 * inst.weights[i.1]'(inst.hlen.symm ▸ i.2) :=
      Finset.sum_lt_sum_of_nonempty hne h4
    rw [← Finset.mul_sum, hsum, Finset.sum_const, smul_eq_mul] at hgt4
    have hc_gt2 : 2 < S.card := by nlinarith
    have hc_lt4 : S.card < 4 := by nlinarith
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp at hsum
    omega

/-- Canonical `m = 2` well-formed NO-instance of `3-PARTITION`: `[4, 4, 4, 6, 6, 6]` with `B = 15`. -/
def canonicalNoThreePart : ThreePartInst where
  m := 2
  weights := [4, 4, 4, 6, 6, 6]
  B := 15
  hlen := rfl

/-- `canonicalNoThreePart` is well-formed (`15/4 < a_i < 15/2` and sum = `30 = 2 * 15`). -/
theorem canonicalNoThreePart_wellFormed : ThreePartWellFormed canonicalNoThreePart := by
  refine ⟨fun a ha => ?_, rfl⟩
  simp only [canonicalNoThreePart, List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- `canonicalNoThreePart` is a **NO**-instance of `3-PARTITION` (parity obstruction:
every weight is even, so no subset can sum to the odd target `15`). -/
theorem canonicalNoThreePart_not_yes : ¬ ThreePartYes canonicalNoThreePart := by
  rintro ⟨assign, hbin⟩
  have h0 := hbin ⟨0, by decide⟩
  have heven : ∀ i : Fin (3 * canonicalNoThreePart.m),
      2 ∣ canonicalNoThreePart.weights[i.1]'(canonicalNoThreePart.hlen.symm ▸ i.2) := by
    intro i
    fin_cases i <;> decide
  have hdvd : 2 ∣ ∑ i ∈ Finset.univ.filter
      (fun i : Fin (3 * canonicalNoThreePart.m) => assign i = ⟨0, by decide⟩),
      canonicalNoThreePart.weights[i.1]'(canonicalNoThreePart.hlen.symm ▸ i.2) :=
    Finset.dvd_sum fun i _ => heven i
  rw [h0] at hdvd
  norm_num [canonicalNoThreePart] at hdvd

/-! ## Section 2: Stage 1 — `3-SAT ≤_p 3DM` (Variable-Ring + Clause-Tip + Garbage Gadget) -/

/-- Ring vertex index `a[i, j]` / `b[i, j]` in `Fin (2 * n * k)` (range `0 .. n * k - 1`). -/
def sat3dmRingIdx (n k : Nat) (i : Fin n) (j : Fin k) : Fin (2 * n * k) :=
  ⟨i.1 * k + j.1, by
    have h1 : i.1 * k + j.1 < (i.1 + 1) * k := by
      rw [Nat.add_one_mul]; exact Nat.add_lt_add_left j.2 _
    have h2 : (i.1 + 1) * k ≤ n * k := Nat.mul_le_mul_right k i.2
    have h3 : 2 * n * k = n * k + n * k := by ring
    omega⟩

/-- Clause vertex index `s[j]` in `Fin (2 * n * k)` (range `n * k .. n * k + k - 1`). -/
def sat3dmClauseIdx (n k : Nat) (hn : 1 ≤ n) (j : Fin k) : Fin (2 * n * k) :=
  ⟨n * k + j.1, by
    have hnk : k ≤ n * k := Nat.le_mul_of_pos_left k hn
    have h3 : 2 * n * k = n * k + n * k := by ring
    omega⟩

/-- Garbage vertex index `g[r]` in `Fin (2 * n * k)` (range `n * k + k .. 2 * n * k - 1`). -/
def sat3dmGarbIdx (n k : Nat) (hn : 1 ≤ n) (r : Fin ((n - 1) * k)) : Fin (2 * n * k) :=
  ⟨n * k + k + r.1, by
    have h1 : (n - 1) * k + k = n * k := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hn]
    have h3 : 2 * n * k = n * k + n * k := by ring
    omega⟩

/-- Tip vertex index in `Y = Fin (2 * n * k)`: `b = true` is the positive-literal tip `u[i, j]`,
`b = false` is the negated-literal tip `u'[i, j]`. -/
def sat3dmTipIdx (n k : Nat) (i : Fin n) (j : Fin k) (b : Bool) : Fin (2 * n * k) :=
  ⟨2 * (i.1 * k + j.1) + (if b then 0 else 1), by
    have h1 : i.1 * k + j.1 < n * k := by
      have ha : i.1 * k + j.1 < (i.1 + 1) * k := by
        rw [Nat.add_one_mul]; exact Nat.add_lt_add_left j.2 _
      exact Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_right k i.2)
    have h3 : 2 * n * k = 2 * (n * k) := by ring
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith⟩

/-- Cyclic successor `(j + 1) % k` on `Fin k`. -/
def finNextMod {k : Nat} (j : Fin k) : Fin k :=
  ⟨(j.1 + 1) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.2)⟩

/-- `finNextMod` is injective on `Fin k`. -/
theorem finNextMod_injective (k : Nat) : Function.Injective (finNextMod (k := k)) := by
  intro j₁ j₂ h
  have hval : (j₁.1 + 1) % k = (j₂.1 + 1) % k := congrArg Fin.val h
  apply Fin.ext
  by_cases h1 : j₁.1 + 1 < k <;> by_cases h2 : j₂.1 + 1 < k
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
  · have heq2 : j₂.1 + 1 = k := by omega
    rw [Nat.mod_eq_of_lt h1, heq2, Nat.mod_self] at hval; omega
  · have heq1 : j₁.1 + 1 = k := by omega
    rw [heq1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hval; omega
  · omega

/-- Injectivity of `sat3dmRingIdx`. -/
theorem sat3dmRingIdx_inj {n k : Nat} {i₁ i₂ : Fin n} {j₁ j₂ : Fin k}
    (h : sat3dmRingIdx n k i₁ j₁ = sat3dmRingIdx n k i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hv : i₁.1 * k + j₁.1 = i₂.1 * k + j₂.1 := congrArg Fin.val h
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) j₁.2
  have hi : i₁.1 = i₂.1 := by
    have hdiv := congrArg (· / k) hv
    rw [Nat.mul_comm i₁.1 k, Nat.mul_comm i₂.1 k,
      Nat.mul_add_div hk, Nat.mul_add_div hk, Nat.div_eq_of_lt j₁.2,
      Nat.div_eq_of_lt j₂.2] at hdiv
    omega
  exact ⟨Fin.ext hi, Fin.ext (by rw [hi] at hv; omega)⟩

/-- Injectivity of `sat3dmClauseIdx`. -/
theorem sat3dmClauseIdx_inj {n k : Nat} {hn : 1 ≤ n} {j₁ j₂ : Fin k}
    (h : sat3dmClauseIdx n k hn j₁ = sat3dmClauseIdx n k hn j₂) : j₁ = j₂ := by
  have hv : n * k + j₁.1 = n * k + j₂.1 := congrArg Fin.val h
  exact Fin.ext (by omega)

/-- Injectivity of `sat3dmGarbIdx`. -/
theorem sat3dmGarbIdx_inj {n k : Nat} {hn : 1 ≤ n} {r₁ r₂ : Fin ((n - 1) * k)}
    (h : sat3dmGarbIdx n k hn r₁ = sat3dmGarbIdx n k hn r₂) : r₁ = r₂ := by
  have hv : n * k + k + r₁.1 = n * k + k + r₂.1 := congrArg Fin.val h
  exact Fin.ext (by omega)

/-- Injectivity of `sat3dmTipIdx`. -/
theorem sat3dmTipIdx_inj {n k : Nat} {i₁ i₂ : Fin n} {j₁ j₂ : Fin k} {b₁ b₂ : Bool}
    (h : sat3dmTipIdx n k i₁ j₁ b₁ = sat3dmTipIdx n k i₂ j₂ b₂) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ b₁ = b₂ := by
  have hv : 2 * (i₁.1 * k + j₁.1) + (if b₁ then 0 else 1) =
      2 * (i₂.1 * k + j₂.1) + (if b₂ then 0 else 1) := congrArg Fin.val h
  have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp at hv ⊢ <;> omega
  subst hb
  have hij : i₁.1 * k + j₁.1 = i₂.1 * k + j₂.1 := by cases b₁ <;> simp at hv <;> omega
  have hr := sat3dmRingIdx_inj (Fin.ext hij : sat3dmRingIdx n k i₁ j₁ = sat3dmRingIdx n k i₂ j₂)
  exact ⟨hr.1, hr.2, rfl⟩

/-- Disjointness of `sat3dmRingIdx` and `sat3dmClauseIdx`. -/
theorem sat3dmRingIdx_ne_clauseIdx {n k : Nat} {hn : 1 ≤ n}
    (i : Fin n) (j₁ j₂ : Fin k) :
    sat3dmRingIdx n k i j₁ ≠ sat3dmClauseIdx n k hn j₂ := by
  intro h
  have hv : i.1 * k + j₁.1 = n * k + j₂.1 := congrArg Fin.val h
  have h1 : i.1 * k + j₁.1 < n * k := by
    have ha : i.1 * k + j₁.1 < (i.1 + 1) * k := by
      rw [Nat.add_one_mul]; exact Nat.add_lt_add_left j₁.2 _
    exact Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_right k i.2)
  omega

/-- Disjointness of `sat3dmRingIdx` and `sat3dmGarbIdx`. -/
theorem sat3dmRingIdx_ne_garbIdx {n k : Nat} {hn : 1 ≤ n}
    (i : Fin n) (j : Fin k) (r : Fin ((n - 1) * k)) :
    sat3dmRingIdx n k i j ≠ sat3dmGarbIdx n k hn r := by
  intro h
  have hv : i.1 * k + j.1 = n * k + k + r.1 := congrArg Fin.val h
  have h1 : i.1 * k + j.1 < n * k := by
    have ha : i.1 * k + j.1 < (i.1 + 1) * k := by
      rw [Nat.add_one_mul]; exact Nat.add_lt_add_left j.2 _
    exact Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_right k i.2)
  omega

/-- Disjointness of `sat3dmClauseIdx` and `sat3dmGarbIdx`. -/
theorem sat3dmClauseIdx_ne_garbIdx {n k : Nat} {hn : 1 ≤ n}
    (j : Fin k) (r : Fin ((n - 1) * k)) :
    sat3dmClauseIdx n k hn j ≠ sat3dmGarbIdx n k hn r := by
  intro h
  have hv : n * k + j.1 = n * k + k + r.1 := congrArg Fin.val h
  omega

/-- Explicit list of `3DM` triples constructed for a non-empty `3-SAT` formula `φ`. -/
def build3DMTriples (φ : Formula3SAT) (hn : 1 ≤ φ.numVars) :
    List (Fin (2 * φ.numVars * φ.clauses.length) ×
          Fin (2 * φ.numVars * φ.clauses.length) ×
          Fin (2 * φ.numVars * φ.clauses.length)) :=
  let n := φ.numVars
  let k := φ.clauses.length
  let ringTriples :=
    (List.finRange n).flatMap fun i =>
      (List.finRange k).flatMap fun j =>
        [ (sat3dmRingIdx n k i j, sat3dmRingIdx n k i j, sat3dmTipIdx n k i j false),
          (sat3dmRingIdx n k i j, sat3dmRingIdx n k i (finNextMod j), sat3dmTipIdx n k i j true) ]
  let clauseTriples :=
    (List.finRange k).flatMap fun j =>
      let c := φ.clauses[j.1]
      [ (sat3dmClauseIdx n k hn j, sat3dmClauseIdx n k hn j, sat3dmTipIdx n k c.l1.var j c.l1.pos),
        (sat3dmClauseIdx n k hn j, sat3dmClauseIdx n k hn j, sat3dmTipIdx n k c.l2.var j c.l2.pos),
        (sat3dmClauseIdx n k hn j, sat3dmClauseIdx n k hn j, sat3dmTipIdx n k c.l3.var j c.l3.pos) ]
  let garbTriples :=
    (List.finRange ((n - 1) * k)).flatMap fun r =>
      (List.finRange (2 * n * k)).map fun y =>
        (sat3dmGarbIdx n k hn r, sat3dmGarbIdx n k hn r, y)
  ringTriples ++ clauseTriples ++ garbTriples

/-- Exact membership characterization of `build3DMTriples φ hn`. -/
theorem mem_build3DMTriples_iff (φ : Formula3SAT) (hn : 1 ≤ φ.numVars)
    (w x y : Fin (2 * φ.numVars * φ.clauses.length)) :
    (w, x, y) ∈ build3DMTriples φ hn ↔
      (∃ (i : Fin φ.numVars) (j : Fin φ.clauses.length),
        w = sat3dmRingIdx φ.numVars φ.clauses.length i j ∧
        ((x = sat3dmRingIdx φ.numVars φ.clauses.length i j ∧
          y = sat3dmTipIdx φ.numVars φ.clauses.length i j false) ∨
         (x = sat3dmRingIdx φ.numVars φ.clauses.length i (finNextMod j) ∧
          y = sat3dmTipIdx φ.numVars φ.clauses.length i j true))) ∨
      (∃ j : Fin φ.clauses.length,
        w = sat3dmClauseIdx φ.numVars φ.clauses.length hn j ∧
        x = sat3dmClauseIdx φ.numVars φ.clauses.length hn j ∧
        (y = sat3dmTipIdx φ.numVars φ.clauses.length (φ.clauses[j.1]).l1.var j
               (φ.clauses[j.1]).l1.pos ∨
         y = sat3dmTipIdx φ.numVars φ.clauses.length (φ.clauses[j.1]).l2.var j
               (φ.clauses[j.1]).l2.pos ∨
         y = sat3dmTipIdx φ.numVars φ.clauses.length (φ.clauses[j.1]).l3.var j
               (φ.clauses[j.1]).l3.pos)) ∨
      (∃ r : Fin ((φ.numVars - 1) * φ.clauses.length),
        w = sat3dmGarbIdx φ.numVars φ.clauses.length hn r ∧
        x = sat3dmGarbIdx φ.numVars φ.clauses.length hn r) := by
  simp only [build3DMTriples, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ((⟨i, j, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ |
      ⟨j, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩) | ⟨r, y', rfl, rfl, rfl⟩)
    · exact Or.inl ⟨i, j, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨i, j, rfl, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr (Or.inl ⟨j, rfl, rfl, Or.inl rfl⟩)
    · exact Or.inr (Or.inl ⟨j, rfl, rfl, Or.inr (Or.inl rfl)⟩)
    · exact Or.inr (Or.inl ⟨j, rfl, rfl, Or.inr (Or.inr rfl)⟩)
    · exact Or.inr (Or.inr ⟨r, rfl, rfl⟩)
  · rintro (⟨i, j, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨j, rfl, rfl, rfl | rfl | rfl⟩ | ⟨r, rfl, rfl⟩)
    · exact Or.inl (Or.inl ⟨i, j, Or.inl ⟨rfl, rfl, rfl⟩⟩)
    · exact Or.inl (Or.inl ⟨i, j, Or.inr ⟨rfl, rfl, rfl⟩⟩)
    · exact Or.inl (Or.inr ⟨j, Or.inl ⟨rfl, rfl, rfl⟩⟩)
    · exact Or.inl (Or.inr ⟨j, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩)
    · exact Or.inl (Or.inr ⟨j, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩)
    · exact Or.inr ⟨r, y, rfl, rfl, rfl⟩

/-- Sum of a constant mapped over a list equals `l.length * c`. -/
theorem list_sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

/-- Exact length formula for `build3DMTriples φ hn`. -/
theorem build3DMTriples_length (φ : Formula3SAT) (hn : 1 ≤ φ.numVars) :
    (build3DMTriples φ hn).length =
      2 * φ.numVars * φ.clauses.length + 3 * φ.clauses.length +
      ((φ.numVars - 1) * φ.clauses.length) * (2 * φ.numVars * φ.clauses.length) := by
  simp only [build3DMTriples, List.length_append, List.length_flatMap, List.length_map,
    List.length_cons, List.length_nil, list_sum_map_const, List.length_finRange]
  ring

/-- **Reduction 1 (`reduce3SATTo3DM`):** Polynomial-time reduction from `3-SAT` to `3DM`. -/
def reduce3SATTo3DM (φ : Formula3SAT) : ThreeDMInst :=
  match φ.clauses with
  | [] => ⟨1, [(0, 0, 0)]⟩
  | c :: _ =>
      have hn : 1 ≤ φ.numVars := Nat.lt_of_le_of_lt (Nat.zero_le _) c.l1.var.2
      ⟨2 * φ.numVars * φ.clauses.length, build3DMTriples φ hn⟩

/-- **Exact Correctness of Stage 1 (`reduce3SATTo3DM_iff`):**
For every `3-CNF` formula `φ`, `Satisfiable3SAT φ ↔ ThreeDMYes (reduce3SATTo3DM φ)`. -/
theorem reduce3SATTo3DM_iff (φ : Formula3SAT) :
    Satisfiable3SAT φ ↔ ThreeDMYes (reduce3SATTo3DM φ) := by
  cases hcl : φ.clauses with
  | nil =>
      have hinst : reduce3SATTo3DM φ = ⟨1, [(0, 0, 0)]⟩ := by simp [reduce3SATTo3DM, hcl]
      rw [hinst]
      simp only [Satisfiable3SAT, hcl, ThreeDMYes]
      constructor
      · intro _
        refine ⟨id, id, Function.bijective_id, Function.bijective_id, fun w => ?_⟩
        fin_cases w; simp
      · intro _
        exact ⟨fun _ => true, fun c hc => by cases hc⟩
  | cons c₀ cs =>
      have hn : 1 ≤ φ.numVars := Nat.lt_of_le_of_lt (Nat.zero_le _) c₀.l1.var.2
      have hk : 1 ≤ φ.clauses.length := by rw [hcl]; simp
      have hinst : reduce3SATTo3DM φ =
          ⟨2 * φ.numVars * φ.clauses.length, build3DMTriples φ hn⟩ := by
        simp [reduce3SATTo3DM, hcl]
      rw [hinst]
      set n := φ.numVars
      set k := φ.clauses.length
      constructor
      · -- Forward: satisfying assignment `a` yields a valid `3DM` matching `(f, g)`.
        rintro ⟨a, ha⟩
        let chosenLit (j : Fin k) : Lit3 n :=
          let c := φ.clauses[j.1]
          if evalLit3 a c.l1 then c.l1 else if evalLit3 a c.l2 then c.l2 else c.l3
        have hChosenSat : ∀ j : Fin k, evalLit3 a (chosenLit j) = true := by
          intro j
          have hcj : evalClause3 a φ.clauses[j.1] = true := ha _ (List.getElem_mem _)
          rw [evalClause3_eq_true_iff] at hcj
          dsimp only [chosenLit]
          split_ifs with h1 h2
          · exact h1
          · exact h2
          · rcases hcj with h1' | h2' | h3'
            · exact absurd h1' h1
            · exact absurd h2' h2
            · exact h3'
        have hChosenMem : ∀ j : Fin k,
            chosenLit j = (φ.clauses[j.1]).l1 ∨
            chosenLit j = (φ.clauses[j.1]).l2 ∨
            chosenLit j = (φ.clauses[j.1]).l3 := by
          intro j; dsimp only [chosenLit]; split_ifs <;> simp
        -- Partition `Y = Fin (2 * n * k)` into `UsedRing`, `UsedClause`, and `Rem`.
        let ringTip (p : Fin n × Fin k) : Fin (2 * n * k) :=
          sat3dmTipIdx n k p.1 p.2 !(a p.1)
        let clauseTip (j : Fin k) : Fin (2 * n * k) :=
          sat3dmTipIdx n k (chosenLit j).var j (chosenLit j).pos
        let UsedRing : Finset (Fin (2 * n * k)) := Finset.univ.image ringTip
        let UsedClause : Finset (Fin (2 * n * k)) := Finset.univ.image clauseTip
        let Rem : Finset (Fin (2 * n * k)) := Finset.univ \ (UsedRing ∪ UsedClause)
        have hRingInj : Function.Injective ringTip := by
          intro p₁ p₂ h
          have ⟨hi, hj, _⟩ := sat3dmTipIdx_inj h
          exact Prod.ext hi hj
        have hClauseInj : Function.Injective clauseTip := by
          intro j₁ j₂ h
          exact (sat3dmTipIdx_inj h).2.1
        have hDisj : Disjoint UsedRing UsedClause := by
          rw [Finset.disjoint_left]
          intro y hyR hyC
          rcases Finset.mem_image.mp hyR with ⟨⟨i, j₁⟩, _, rfl⟩
          rcases Finset.mem_image.mp hyC with ⟨j₂, _, hEq⟩
          dsimp only [ringTip, clauseTip] at hEq
          have ⟨hi, _, hb⟩ := sat3dmTipIdx_inj hEq
          have hsat := (evalLit3_eq_true_iff a (chosenLit j₂)).mp (hChosenSat j₂)
          have hai : a i = !(a i) := by
            calc a i = a (chosenLit j₂).var := congrArg a hi.symm
              _ = (chosenLit j₂).pos := hsat
              _ = !(a i) := hb
          cases h : a i <;> simp [h] at hai
        have hCardRing : UsedRing.card = n * k := by
          rw [Finset.card_image_of_injective _ hRingInj, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fin]
        have hCardClause : UsedClause.card = k := by
          rw [Finset.card_image_of_injective _ hClauseInj, Finset.card_univ, Fintype.card_fin]
        have h2nk : 2 * n * k = n * k + k + (n - 1) * k := by
          have h1 : (n - 1) * k + k = n * k := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel hn]
          have h2 : 2 * n * k = n * k + n * k := by ring
          omega
        have hCardRem : Rem.card = (n - 1) * k := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
            Finset.card_union_of_disjoint hDisj, hCardRing, hCardClause]
          omega
        let garbEquiv : Fin ((n - 1) * k) ≃ { y : Fin (2 * n * k) // y ∈ Rem } :=
          (finCongr hCardRem.symm).trans Rem.equivFin.symm
        -- Define `f, g : Fin (2 * n * k) → Fin (2 * n * k)` piecewise by index range.
        have hkpos : 0 < k := hk
        let f : Fin (2 * n * k) → Fin (2 * n * k) := fun w =>
          if h1 : w.1 < n * k then
            let i : Fin n := ⟨w.1 / k, Nat.div_lt_of_lt_mul (Nat.mul_comm k n ▸ h1)⟩
            let j : Fin k := ⟨w.1 % k, Nat.mod_lt _ hkpos⟩
            if a i then sat3dmRingIdx n k i j else sat3dmRingIdx n k i (finNextMod j)
          else if h2 : w.1 < n * k + k then
            sat3dmClauseIdx n k hn ⟨w.1 - n * k, by omega⟩
          else
            sat3dmGarbIdx n k hn ⟨w.1 - (n * k + k), by omega⟩
        let g : Fin (2 * n * k) → Fin (2 * n * k) := fun w =>
          if h1 : w.1 < n * k then
            let i : Fin n := ⟨w.1 / k, Nat.div_lt_of_lt_mul (Nat.mul_comm k n ▸ h1)⟩
            let j : Fin k := ⟨w.1 % k, Nat.mod_lt _ hkpos⟩
            sat3dmTipIdx n k i j !(a i)
          else if h2 : w.1 < n * k + k then
            clauseTip ⟨w.1 - n * k, by omega⟩
          else
            (garbEquiv ⟨w.1 - (n * k + k), by omega⟩).1
        have hwRing : ∀ (w : Fin (2 * n * k)) (h1 : w.1 < n * k),
            w = sat3dmRingIdx n k ⟨w.1 / k, Nat.div_lt_of_lt_mul (Nat.mul_comm k n ▸ h1)⟩
              ⟨w.1 % k, Nat.mod_lt _ hkpos⟩ := by
          intro w h1
          apply Fin.ext
          simp only [sat3dmRingIdx]
          have := Nat.div_add_mod w.1 k
          rw [Nat.mul_comm] at this
          omega
        have hf_inj : Function.Injective f := by
          intro w₁ w₂ hEq
          by_cases h1a : w₁.1 < n * k <;> by_cases h1b : w₂.1 < n * k
          · simp only [f, h1a, h1b, ↓reduceDIte] at hEq
            split_ifs at hEq with ha1 ha2 ha3
            · have ⟨hi, hj⟩ := sat3dmRingIdx_inj hEq
              rw [hwRing w₁ h1a, hwRing w₂ h1b, hi, hj]
            · have ⟨hi, _⟩ := sat3dmRingIdx_inj hEq
              have : a ⟨w₁.1 / k, _⟩ = a ⟨w₂.1 / k, _⟩ := congrArg a hi
              exact absurd (this ▸ ha1) ha2
            · have ⟨hi, _⟩ := sat3dmRingIdx_inj hEq
              have : a ⟨w₁.1 / k, _⟩ = a ⟨w₂.1 / k, _⟩ := congrArg a hi
              exact absurd (this.symm ▸ ha3) ha1
            · have ⟨hi, hj⟩ := sat3dmRingIdx_inj hEq
              have hj' := finNextMod_injective k hj
              rw [hwRing w₁ h1a, hwRing w₂ h1b, hi, hj']
          · simp only [f, h1a, h1b, ↓reduceDIte] at hEq
            split_ifs at hEq
            all_goals
              first
              | exact absurd hEq (sat3dmRingIdx_ne_clauseIdx _ _ _)
              | exact absurd hEq (sat3dmRingIdx_ne_garbIdx _ _ _)
          · simp only [f, h1a, h1b, ↓reduceDIte] at hEq
            split_ifs at hEq
            all_goals
              first
              | exact absurd hEq.symm (sat3dmRingIdx_ne_clauseIdx _ _ _)
              | exact absurd hEq.symm (sat3dmRingIdx_ne_garbIdx _ _ _)
          · by_cases h2a : w₁.1 < n * k + k <;> by_cases h2b : w₂.1 < n * k + k
            · simp only [f, h1a, h1b, h2a, h2b, ↓reduceDIte] at hEq
              have hj := sat3dmClauseIdx_inj hEq
              have hv : w₁.1 - n * k = w₂.1 - n * k := congrArg Fin.val hj
              exact Fin.ext (by omega)
            · simp only [f, h1a, h1b, h2a, h2b, ↓reduceDIte] at hEq
              exact absurd hEq (sat3dmClauseIdx_ne_garbIdx _ _)
            · simp only [f, h1a, h1b, h2a, h2b, ↓reduceDIte] at hEq
              exact absurd hEq.symm (sat3dmClauseIdx_ne_garbIdx _ _)
            · simp only [f, h1a, h1b, h2a, h2b, ↓reduceDIte] at hEq
              have hr := sat3dmGarbIdx_inj hEq
              have hv : w₁.1 - (n * k + k) = w₂.1 - (n * k + k) := congrArg Fin.val hr
              exact Fin.ext (by omega)
        have hg_inj : Function.Injective g := by
          intro w₁ w₂ hEq
          by_cases h1a : w₁.1 < n * k <;> by_cases h1b : w₂.1 < n * k
          · simp only [g, h1a, h1b, ↓reduceDIte] at hEq
            have ⟨hi, hj, _⟩ := sat3dmTipIdx_inj hEq
            rw [hwRing w₁ h1a, hwRing w₂ h1b, hi, hj]
          · by_cases h2b : w₂.1 < n * k + k
            · exfalso
              simp only [g, h1a, h1b, h2b, ↓reduceDIte] at hEq
              have hR : sat3dmTipIdx n k ⟨w₁.1 / k, Nat.div_lt_of_lt_mul (Nat.mul_comm k n ▸ h1a)⟩
                  ⟨w₁.1 % k, Nat.mod_lt _ hkpos⟩ (!(a ⟨w₁.1 / k, _⟩)) ∈ UsedRing :=
                Finset.mem_image.mpr ⟨(⟨w₁.1 / k, _⟩, ⟨w₁.1 % k, _⟩), Finset.mem_univ _, rfl⟩
              have hC : clauseTip ⟨w₂.1 - n * k, by omega⟩ ∈ UsedClause :=
                Finset.mem_image.mpr ⟨⟨w₂.1 - n * k, by omega⟩, Finset.mem_univ _, rfl⟩
              rw [← hEq] at hC
              exact Finset.disjoint_left.mp hDisj hR hC
            · exfalso
              simp only [g, h1a, h1b, h2b, ↓reduceDIte] at hEq
              have hRem := (garbEquiv ⟨w₂.1 - (n * k + k), by omega⟩).2
              rw [← hEq] at hRem
              have hR : sat3dmTipIdx n k ⟨w₁.1 / k, Nat.div_lt_of_lt_mul (Nat.mul_comm k n ▸ h1a)⟩
                  ⟨w₁.1 % k, Nat.mod_lt _ hkpos⟩ (!(a ⟨w₁.1 / k, _⟩)) ∈ UsedRing ∪ UsedClause :=
                Finset.mem_union_left _ (Finset.mem_image.mpr
                  ⟨(⟨w₁.1 / k, _⟩, ⟨w₁.1 % k, _⟩), Finset.mem_univ _, rfl⟩)
              exact (Finset.mem_sdiff.mp hRem).2 hR
          · by_cases h2a : w₁.1 < n * k + k
            · exfalso
              simp only [g, h1a, h1b, h2a, ↓reduceDIte] at hEq
              have hR : sat3dmTipIdx n k ⟨w₂.1 / k, Nat.div_lt_of_lt_mul (Nat.mul_comm k n ▸ h1b)⟩
                  ⟨w₂.1 % k, Nat.mod_lt _ hkpos⟩ (!(a ⟨w₂.1 / k, _⟩)) ∈ UsedRing :=
                Finset.mem_image.mpr ⟨(⟨w₂.1 / k, _⟩, ⟨w₂.1 % k, _⟩), Finset.mem_univ _, rfl⟩
              have hC : clauseTip ⟨w₁.1 - n * k, by omega⟩ ∈ UsedClause :=
                Finset.mem_image.mpr ⟨⟨w₁.1 - n * k, by omega⟩, Finset.mem_univ _, rfl⟩
              rw [hEq] at hC
              exact Finset.disjoint_left.mp hDisj hR hC
            · exfalso
              simp only [g, h1a, h1b, h2a, ↓reduceDIte] at hEq
              have hRem := (garbEquiv ⟨w₁.1 - (n * k + k), by omega⟩).2
              rw [hEq] at hRem
              have hR : sat3dmTipIdx n k ⟨w₂.1 / k, Nat.div_lt_of_lt_mul (Nat.mul_comm k n ▸ h1b)⟩
                  ⟨w₂.1 % k, Nat.mod_lt _ hkpos⟩ (!(a ⟨w₂.1 / k, _⟩)) ∈ UsedRing ∪ UsedClause :=
                Finset.mem_union_left _ (Finset.mem_image.mpr
                  ⟨(⟨w₂.1 / k, _⟩, ⟨w₂.1 % k, _⟩), Finset.mem_univ _, rfl⟩)
              exact (Finset.mem_sdiff.mp hRem).2 hR
          · by_cases h2a : w₁.1 < n * k + k <;> by_cases h2b : w₂.1 < n * k + k
            · simp only [g, h1a, h1b, h2a, h2b, ↓reduceDIte] at hEq
              have hj := hClauseInj hEq
              have hv : w₁.1 - n * k = w₂.1 - n * k := congrArg Fin.val hj
              exact Fin.ext (by omega)
            · exfalso
              simp only [g, h1a, h1b, h2a, h2b, ↓reduceDIte] at hEq
              have hRem := (garbEquiv ⟨w₂.1 - (n * k + k), by omega⟩).2
              rw [← hEq] at hRem
              have hC : clauseTip ⟨w₁.1 - n * k, by omega⟩ ∈ UsedRing ∪ UsedClause :=
                Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨⟨w₁.1 - n * k, by omega⟩, Finset.mem_univ _, rfl⟩)
              exact (Finset.mem_sdiff.mp hRem).2 hC
            · exfalso
              simp only [g, h1a, h1b, h2a, h2b, ↓reduceDIte] at hEq
              have hRem := (garbEquiv ⟨w₁.1 - (n * k + k), by omega⟩).2
              rw [hEq] at hRem
              have hC : clauseTip ⟨w₂.1 - n * k, by omega⟩ ∈ UsedRing ∪ UsedClause :=
                Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨⟨w₂.1 - n * k, by omega⟩, Finset.mem_univ _, rfl⟩)
              exact (Finset.mem_sdiff.mp hRem).2 hC
            · simp only [g, h1a, h1b, h2a, h2b, ↓reduceDIte] at hEq
              have hsub : garbEquiv ⟨w₁.1 - (n * k + k), by omega⟩ =
                  garbEquiv ⟨w₂.1 - (n * k + k), by omega⟩ := Subtype.ext hEq
              have hr := garbEquiv.injective hsub
              have hv : w₁.1 - (n * k + k) = w₂.1 - (n * k + k) := congrArg Fin.val hr
              exact Fin.ext (by omega)
        refine ⟨f, g, Finite.injective_iff_bijective.mp hf_inj,
          Finite.injective_iff_bijective.mp hg_inj, fun w => ?_⟩
        rw [mem_build3DMTriples_iff]
        by_cases h1 : w.1 < n * k
        · left
          let i : Fin n := ⟨w.1 / k, Nat.div_lt_of_lt_mul (Nat.mul_comm k n ▸ h1)⟩
          let j : Fin k := ⟨w.1 % k, Nat.mod_lt _ hkpos⟩
          refine ⟨i, j, hwRing w h1, ?_⟩
          have hfEq : f w = if a i then sat3dmRingIdx n k i j else sat3dmRingIdx n k i (finNextMod j) := by
            simp only [f, h1, ↓reduceDIte]; rfl
          have hgEq : g w = sat3dmTipIdx n k i j (!(a i)) := by
            simp only [g, h1, ↓reduceDIte]; rfl
          rw [hfEq, hgEq]
          cases hai : a i with
          | false => exact Or.inr ⟨rfl, rfl⟩
          | true => exact Or.inl ⟨rfl, rfl⟩
        · by_cases h2 : w.1 < n * k + k
          · right; left
            let j : Fin k := ⟨w.1 - n * k, by omega⟩
            have hwEq : w = sat3dmClauseIdx n k hn j :=
              Fin.ext (by dsimp only [sat3dmClauseIdx, j]; omega)
            have hfEq : f w = sat3dmClauseIdx n k hn j := by
              simp only [f, h1, h2, ↓reduceDIte]; rfl
            have hgEq : g w = clauseTip j := by
              simp only [g, h1, h2, ↓reduceDIte]; rfl
            refine ⟨j, hwEq, hfEq, ?_⟩
            rw [hgEq]
            dsimp only [clauseTip]
            rcases hChosenMem j with hL | hL | hL
            · exact Or.inl (by rw [hL])
            · exact Or.inr (Or.inl (by rw [hL]))
            · exact Or.inr (Or.inr (by rw [hL]))
          · right; right
            have hwlt : w.1 < 2 * n * k := w.2
            let r : Fin ((n - 1) * k) := ⟨w.1 - (n * k + k), by omega⟩
            have hwEq : w = sat3dmGarbIdx n k hn r := by
              apply Fin.ext
              dsimp only [sat3dmGarbIdx, r]
              omega
            have hfEq : f w = sat3dmGarbIdx n k hn r := by
              simp only [f, h1, h2, ↓reduceDIte]; rfl
            exact ⟨r, hwEq, hfEq⟩
      · -- Backward: any `3DM` matching `(f, g)` forces ring consistency and satisfies `φ`.
        rintro ⟨f, g, hf, hg, hmem⟩
        have hRingChoice : ∀ (i : Fin n) (j : Fin k),
            (f (sat3dmRingIdx n k i j) = sat3dmRingIdx n k i j ∧
             g (sat3dmRingIdx n k i j) = sat3dmTipIdx n k i j false) ∨
            (f (sat3dmRingIdx n k i j) = sat3dmRingIdx n k i (finNextMod j) ∧
             g (sat3dmRingIdx n k i j) = sat3dmTipIdx n k i j true) := by
          intro i j
          have hm := (mem_build3DMTriples_iff φ hn _ _ _).mp (hmem (sat3dmRingIdx n k i j))
          rcases hm with ⟨i', j', hEq, hbr⟩ | ⟨j', hEq, _, _⟩ | ⟨r', hEq, _⟩
          · have ⟨hi, hj⟩ := sat3dmRingIdx_inj hEq
            subst hi; subst hj; exact hbr
          · exact absurd hEq (sat3dmRingIdx_ne_clauseIdx _ _ _)
          · exact absurd hEq (sat3dmRingIdx_ne_garbIdx _ _ _)
        -- Ring propagation: picking False at `(i, j)` forces picking False at `(i, (j+1)%k)`.
        have hFalseStep : ∀ (i : Fin n) (j : Fin k),
            g (sat3dmRingIdx n k i j) = sat3dmTipIdx n k i j true →
            g (sat3dmRingIdx n k i (finNextMod j)) = sat3dmTipIdx n k i (finNextMod j) true := by
          intro i j hF
          by_cases hk1 : k = 1
          · have heq : finNextMod j = j := Fin.ext (by omega)
            rw [heq]; exact hF
          · have hne : finNextMod j ≠ j := by
              intro h
              have hv : (j.1 + 1) % k = j.1 := congrArg Fin.val h
              by_cases hlt : j.1 + 1 < k
              · rw [Nat.mod_eq_of_lt hlt] at hv; omega
              · have : j.1 + 1 = k := by omega
                rw [this, Nat.mod_self] at hv; omega
            have hfF : f (sat3dmRingIdx n k i j) = sat3dmRingIdx n k i (finNextMod j) := by
              rcases hRingChoice i j with ⟨_, hT⟩ | ⟨hfF, _⟩
              · exfalso
                have := (sat3dmTipIdx_inj (hT.symm.trans hF)).2.2
                cases this
              · exact hfF
            rcases hRingChoice i (finNextMod j) with ⟨hfT, _⟩ | ⟨_, hgF⟩
            · exfalso
              have hEqRing : sat3dmRingIdx n k i (finNextMod j) = sat3dmRingIdx n k i j :=
                hf.1 (hfT.trans hfF.symm)
              exact hne (sat3dmRingIdx_inj hEqRing).2
            · exact hgF
        have hFalseAll : ∀ (i : Fin n) (j : Fin k),
            g (sat3dmRingIdx n k i j) = sat3dmTipIdx n k i j true →
            ∀ j' : Fin k, g (sat3dmRingIdx n k i j') = sat3dmTipIdx n k i j' true := by
          intro i j hF j'
          have hiter : ∀ t : Nat,
              g (sat3dmRingIdx n k i ⟨(j.1 + t) % k, Nat.mod_lt _ hk⟩) =
              sat3dmTipIdx n k i ⟨(j.1 + t) % k, Nat.mod_lt _ hk⟩ true := by
            intro t
            induction t with
            | zero =>
                have : (⟨(j.1 + 0) % k, Nat.mod_lt _ hk⟩ : Fin k) = j :=
                  Fin.ext (by simp [Nat.mod_eq_of_lt j.2])
                rw [this]; exact hF
            | succ t ih =>
                have hstep := hFalseStep i ⟨(j.1 + t) % k, Nat.mod_lt _ hk⟩ ih
                have hmod : finNextMod ⟨(j.1 + t) % k, Nat.mod_lt _ hk⟩ =
                    ⟨(j.1 + (t + 1)) % k, Nat.mod_lt _ hk⟩ := by
                  apply Fin.ext
                  simp only [finNextMod, ← Nat.add_assoc]
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                rwa [hmod] at hstep
          have hreach := hiter (k + j'.1 - j.1)
          have hmodEq : (j.1 + (k + j'.1 - j.1)) % k = j'.1 := by
            have : j.1 + (k + j'.1 - j.1) = k + j'.1 := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt j'.2]
          have hfin : (⟨(j.1 + (k + j'.1 - j.1)) % k, Nat.mod_lt _ hk⟩ : Fin k) = j' :=
            Fin.ext hmodEq
          rwa [hfin] at hreach
        -- Define assignment `a i := decide (g (ring i 0) = tip i 0 false)`.
        let j0 : Fin k := ⟨0, hk⟩
        let a : Fin n → Bool := fun i =>
          decide (g (sat3dmRingIdx n k i j0) = sat3dmTipIdx n k i j0 false)
        have hAssignRing : ∀ (i : Fin n) (j : Fin k),
            g (sat3dmRingIdx n k i j) = sat3dmTipIdx n k i j !(a i) := by
          intro i j
          by_cases hT0 : g (sat3dmRingIdx n k i j0) = sat3dmTipIdx n k i j0 false
          · have hai : a i = true := by simp [a, hT0]
            rw [hai]
            rcases hRingChoice i j with ⟨_, hTj⟩ | ⟨_, hFj⟩
            · exact hTj
            · exfalso
              have hF0 := hFalseAll i j hFj j0
              have := (sat3dmTipIdx_inj (hT0.symm.trans hF0)).2.2
              cases this
          · have hai : a i = false := by simp [a, hT0]
            rw [hai]
            have hF0 : g (sat3dmRingIdx n k i j0) = sat3dmTipIdx n k i j0 true := by
              rcases hRingChoice i j0 with ⟨_, hT⟩ | ⟨_, hF⟩
              · exact absurd hT hT0
              · exact hF
            exact hFalseAll i j0 hF0 j
        refine ⟨a, fun c hc => ?_⟩
        rcases List.getElem_of_mem hc with ⟨jIdx, hjLt, rfl⟩
        let j : Fin k := ⟨jIdx, hjLt⟩
        have hm := (mem_build3DMTriples_iff φ hn _ _ _).mp (hmem (sat3dmClauseIdx n k hn j))
        rcases hm with ⟨i', j', hEq, _⟩ | ⟨j', hEq, _, hLit⟩ | ⟨r', hEq, _⟩
        · exact absurd hEq.symm (sat3dmRingIdx_ne_clauseIdx _ _ _)
        · have hjEq : j = j' := sat3dmClauseIdx_inj hEq
          subst hjEq
          have hSatOfTip : ∀ l : Lit3 n,
              g (sat3dmClauseIdx n k hn j) = sat3dmTipIdx n k l.var j l.pos →
              evalLit3 a l = true := by
            intro l hgl
            rw [evalLit3_eq_true_iff]
            have hne : g (sat3dmClauseIdx n k hn j) ≠ g (sat3dmRingIdx n k l.var j) := by
              intro hEqG
              exact sat3dmRingIdx_ne_clauseIdx l.var j j (hg.1 hEqG).symm
            rw [hgl, hAssignRing l.var j] at hne
            cases hp : l.pos <;> cases haV : a l.var <;> simp_all
          rw [evalClause3_eq_true_iff]
          rcases hLit with h1 | h2 | h3
          · exact Or.inl (hSatOfTip _ h1)
          · exact Or.inr (Or.inl (hSatOfTip _ h2))
          · exact Or.inr (Or.inr (hSatOfTip _ h3))
        · exact absurd hEq (sat3dmClauseIdx_ne_garbIdx _ _)

/-- Polynomial size bound for Stage 1 (`reduce3SATTo3DM`). -/
theorem reduce3SATTo3DM_size_le (φ : Formula3SAT) :
    (reduce3SATTo3DM φ).m ≤ 2 * φ.size ^ 2 ∧
    (reduce3SATTo3DM φ).triples.length ≤ 8 * φ.size ^ 4 := by
  cases hcl : φ.clauses with
  | nil =>
      have hinst : reduce3SATTo3DM φ = ⟨1, [(0, 0, 0)]⟩ := by simp [reduce3SATTo3DM, hcl]
      rw [hinst]
      have hs : 1 ≤ φ.size := by simp [Formula3SAT.size]
      have h2 : 1 ≤ φ.size ^ 2 := Nat.one_le_pow 2 _ hs
      have h4 : 1 ≤ φ.size ^ 4 := Nat.one_le_pow 4 _ hs
      simp only [List.length_cons, List.length_nil]
      omega
  | cons c₀ cs =>
      have hn : 1 ≤ φ.numVars := Nat.lt_of_le_of_lt (Nat.zero_le _) c₀.l1.var.2
      have hinst : reduce3SATTo3DM φ =
          ⟨2 * φ.numVars * φ.clauses.length, build3DMTriples φ hn⟩ := by
        simp [reduce3SATTo3DM, hcl]
      rw [hinst, build3DMTriples_length]
      have hnS : φ.numVars ≤ φ.size := by simp [Formula3SAT.size]; omega
      have hkS : φ.clauses.length ≤ φ.size := by simp [Formula3SAT.size]; omega
      have h1S : 1 ≤ φ.size := by simp [Formula3SAT.size]
      have hnk : φ.numVars * φ.clauses.length ≤ φ.size ^ 2 := by
        have := Nat.mul_le_mul hnS hkS; simpa [sq] using this
      have hsub : (φ.numVars - 1) * φ.clauses.length ≤ φ.size ^ 2 :=
        Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hnk
      have hprod : ((φ.numVars - 1) * φ.clauses.length) * (2 * φ.numVars * φ.clauses.length) ≤
          2 * φ.size ^ 4 := by
        have h1 := Nat.mul_le_mul hsub (Nat.mul_le_mul_left 2 hnk)
        calc ((φ.numVars - 1) * φ.clauses.length) * (2 * φ.numVars * φ.clauses.length)
            = ((φ.numVars - 1) * φ.clauses.length) * (2 * (φ.numVars * φ.clauses.length)) := by ring
          _ ≤ φ.size ^ 2 * (2 * φ.size ^ 2) := h1
          _ = 2 * φ.size ^ 4 := by ring
      have hsq4 : φ.size ^ 2 ≤ φ.size ^ 4 := Nat.pow_le_pow_right h1S (by omega)
      have hk4 : φ.clauses.length ≤ φ.size ^ 4 :=
        Nat.le_trans hkS (Nat.le_trans (by nlinarith) hsq4)
      refine ⟨by nlinarith, by nlinarith⟩

/-! ## Section 3: Stage 2 — `3DM ≤_p N3DM` (Carry-Free Base-`R` 4-Digit Packing) -/

/-- Pack four base-`R` digits `(d0, d1, d2, d3)` into a single natural number
`d0 + R * (d1 + R * (d2 + R * d3))`. -/
def pack4 (R d0 d1 d2 d3 : Nat) : Nat :=
  d0 + R * (d1 + R * (d2 + R * d3))

/-- Uniqueness of quotient and remainder in `a + R * q = b + R * q'`. -/
theorem mul_add_eq_iff {R a b q q' : Nat} (ha : a < R) (hb : b < R) :
    a + R * q = b + R * q' ↔ a = b ∧ q = q' := by
  constructor
  · intro h
    have hR : 0 < R := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
    have hmod := congrArg (· % R) h
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
    have hdiv := congrArg (· / R) h
    rw [Nat.add_mul_div_left _ _ hR, Nat.add_mul_div_left _ _ hR,
      Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb] at hdiv
    exact ⟨hmod, by omega⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- **Exact Carry-Free 4-Digit Sum Characterization (`pack4_add3_eq_iff`):**
When each digit sum `a_i + b_i + c_i < R` and target digit `D_i < R`, adding three packed
numbers equals `pack4 R D0 D1 D2 D3` iff every digit position sums to `D_i`! -/
theorem pack4_add3_eq_iff {R a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 D0 D1 D2 D3 : Nat}
    (h0 : a0 + b0 + c0 < R) (h1 : a1 + b1 + c1 < R)
    (h2 : a2 + b2 + c2 < R) (_h3 : a3 + b3 + c3 < R)
    (hD0 : D0 < R) (hD1 : D1 < R) (hD2 : D2 < R) (_hD3 : D3 < R) :
    pack4 R a0 a1 a2 a3 + pack4 R b0 b1 b2 b3 + pack4 R c0 c1 c2 c3 =
      pack4 R D0 D1 D2 D3 ↔
      a0 + b0 + c0 = D0 ∧ a1 + b1 + c1 = D1 ∧ a2 + b2 + c2 = D2 ∧ a3 + b3 + c3 = D3 := by
  have hsum : pack4 R a0 a1 a2 a3 + pack4 R b0 b1 b2 b3 + pack4 R c0 c1 c2 c3 =
      pack4 R (a0 + b0 + c0) (a1 + b1 + c1) (a2 + b2 + c2) (a3 + b3 + c3) := by
    simp only [pack4]; ring
  rw [hsum]
  unfold pack4
  rw [mul_add_eq_iff h0 hD0, mul_add_eq_iff h1 hD1, mul_add_eq_iff h2 hD2]

/-- Upper bound: if all four digits are `< R`, then `pack4 R d0 d1 d2 d3 < R ^ 4`. -/
theorem pack4_lt_pow4 {R d0 d1 d2 d3 : Nat}
    (h0 : d0 < R) (h1 : d1 < R) (h2 : d2 < R) (h3 : d3 < R) :
    pack4 R d0 d1 d2 d3 < R ^ 4 := by
  unfold pack4
  have hp1 : d2 + R * d3 < R ^ 2 := by nlinarith
  have hp2 : d1 + R * (d2 + R * d3) < R ^ 3 := by nlinarith
  nlinarith

/-- Check whether every element of `Fin inst.m` appears in all three coordinates of `inst.triples`. -/
def threeDMCovered (inst : ThreeDMInst) : Bool :=
  decide (∀ a : Fin inst.m,
    (∃ t : Fin inst.triples.length, (inst.triples[t.1]).1 = a) ∧
    (∃ t : Fin inst.triples.length, (inst.triples[t.1]).2.1 = a) ∧
    (∃ t : Fin inst.triples.length, (inst.triples[t.1]).2.2 = a))

/-- If `inst` is a YES-instance of `3DM`, then `threeDMCovered inst = true`. -/
theorem threeDMCovered_of_yes {inst : ThreeDMInst} (h : ThreeDMYes inst) :
    threeDMCovered inst = true := by
  rcases h with ⟨f, g, hf, hg, hmem⟩
  simp only [threeDMCovered, decide_eq_true_eq]
  intro a
  refine ⟨?_, ?_, ?_⟩
  · rcases List.getElem_of_mem (hmem a) with ⟨idx, hlt, heq⟩
    exact ⟨⟨idx, hlt⟩, congrArg Prod.fst heq⟩
  · rcases hf.2 a with ⟨w, rfl⟩
    rcases List.getElem_of_mem (hmem w) with ⟨idx, hlt, heq⟩
    exact ⟨⟨idx, hlt⟩, congrArg (fun p => p.2.1) heq⟩
  · rcases hg.2 a with ⟨w, rfl⟩
    rcases List.getElem_of_mem (hmem w) with ⟨idx, hlt, heq⟩
    exact ⟨⟨idx, hlt⟩, congrArg (fun p => p.2.2) heq⟩

/-- Indicator of whether index `t : Fin T` is the **first** occurrence of `proj t`. -/
def isFirstOcc {T m : Nat} (proj : Fin T → Fin m) (t : Fin T) : Bool :=
  decide (∀ t' : Fin T, t'.1 < t.1 → proj t' ≠ proj t)

/-- If `proj : Fin T → Fin m` is surjective, every `a : Fin m` has a **unique** index
`t : Fin T` with `proj t = a ∧ isFirstOcc proj t = true`. -/
theorem existsUnique_isFirstOcc {T m : Nat} (proj : Fin T → Fin m)
    (hsurj : ∀ a : Fin m, ∃ t : Fin T, proj t = a) (a : Fin m) :
    ∃! t : Fin T, proj t = a ∧ isFirstOcc proj t = true := by
  have hex : ∃ n : Nat, ∃ h : n < T, proj ⟨n, h⟩ = a := by
    rcases hsurj a with ⟨t, ht⟩
    exact ⟨t.1, t.2, ht⟩
  classical
  let n₀ := Nat.find hex
  rcases Nat.find_spec hex with ⟨hn₀, hproj⟩
  refine ⟨⟨n₀, hn₀⟩, ⟨hproj, ?_⟩, ?_⟩
  · simp only [isFirstOcc, decide_eq_true_eq]
    intro t' hlt heq
    have : ∃ h : t'.1 < T, proj ⟨t'.1, h⟩ = a := ⟨t'.2, heq.trans hproj⟩
    exact Nat.find_min hex hlt this
  · rintro t ⟨ht, hfirst⟩
    simp only [isFirstOcc, decide_eq_true_eq] at hfirst
    apply Fin.ext
    have hle : n₀ ≤ t.1 := Nat.find_min' hex ⟨t.2, ht⟩
    by_contra hne
    have hlt : n₀ < t.1 := by
      change t.1 ≠ n₀ at hne
      omega
    exact hfirst ⟨n₀, hn₀⟩ hlt (hproj.trans ht.symm)

/-- Fixed `m = 1` NO-instance of `N3DM` (`1 + 1 + 1 = 3 ≠ 4`). -/
def canonicalNoN3DM : N3DMInst where
  m := 1
  xs := [1]
  ys := [1]
  zs := [1]
  target := 4
  hxs := rfl
  hys := rfl
  hzs := rfl

/-- `canonicalNoN3DM` is a NO-instance of `N3DM`. -/
theorem canonicalNoN3DM_not_yes : ¬ N3DMYes canonicalNoN3DM := by
  rintro ⟨f, g, _, _, hsum⟩
  have h0 := hsum ⟨0, by decide⟩
  have hx1 : canonicalNoN3DM.xs[0]'(by decide) = 1 := rfl
  have hy1 : canonicalNoN3DM.ys[(f ⟨0, by decide⟩).1]'(by
      rw [canonicalNoN3DM.hys]; exact (f ⟨0, by decide⟩).2) = 1 := by
    have hmem := List.getElem_mem (l := canonicalNoN3DM.ys) (n := (f ⟨0, by decide⟩).1)
      (by rw [canonicalNoN3DM.hys]; exact (f ⟨0, by decide⟩).2)
    simp only [canonicalNoN3DM, List.mem_singleton] at hmem
    exact hmem
  have hz1 : canonicalNoN3DM.zs[(g ⟨0, by decide⟩).1]'(by
      rw [canonicalNoN3DM.hzs]; exact (g ⟨0, by decide⟩).2) = 1 := by
    have hmem := List.getElem_mem (l := canonicalNoN3DM.zs) (n := (g ⟨0, by decide⟩).1)
      (by rw [canonicalNoN3DM.hzs]; exact (g ⟨0, by decide⟩).2)
    simp only [canonicalNoN3DM, List.mem_singleton] at hmem
    exact hmem
  rw [hx1, hy1, hz1] at h0
  norm_num [canonicalNoN3DM] at h0

/-- Radix used for the base-`R` 4-digit `3DM → N3DM` packing. -/
def n3dmRadix (m T : Nat) : Nat :=
  2 * T + 2 * m + 16

/-- Coordinate projection of triple `t` in `3DM` for slot `j : Fin 3`. -/
def threeDMCoord (inst : ThreeDMInst) (j : Fin 3) (t : Fin inst.triples.length) : Fin inst.m :=
  match j.1 with
  | 0 => (inst.triples[t.1]).1
  | 1 => (inst.triples[t.1]).2.1
  | _ => (inst.triples[t.1]).2.2

/-- Encode `(j : Fin 3, t : Fin T)` into `Fin (3 * T)` as `j.1 * T + t.1`. -/
def slotTripleIdx (T : Nat) (j : Fin 3) (t : Fin T) : Fin (3 * T) :=
  ⟨j.1 * T + t.1, by
    have : j.1 ≤ 2 := by omega
    have : j.1 * T ≤ 2 * T := Nat.mul_le_mul_right T this
    omega⟩

/-- Decode `idx : Fin (3 * T)` back into `(j : Fin 3, t : Fin T)` when `0 < T`. -/
def splitSlotTriple {T : Nat} (hT : 0 < T) (idx : Fin (3 * T)) : Fin 3 × Fin T :=
  (⟨idx.1 / T, Nat.div_lt_of_lt_mul (by have := idx.2; linarith)⟩,
   ⟨idx.1 % T, Nat.mod_lt _ hT⟩)

/-- `slotTripleIdx` is a right inverse of `splitSlotTriple`. -/
theorem slotTripleIdx_split {T : Nat} (hT : 0 < T) (idx : Fin (3 * T)) :
    slotTripleIdx T (splitSlotTriple hT idx).1 (splitSlotTriple hT idx).2 = idx := by
  apply Fin.ext
  simp only [slotTripleIdx, splitSlotTriple]
  have := Nat.div_add_mod idx.1 T
  rw [Nat.mul_comm] at this
  omega

/-- `splitSlotTriple` is a left inverse of `slotTripleIdx`. -/
theorem split_slotTripleIdx {T : Nat} (hT : 0 < T) (j : Fin 3) (t : Fin T) :
    splitSlotTriple hT (slotTripleIdx T j t) = (j, t) := by
  apply Prod.ext <;> apply Fin.ext
  · simp only [splitSlotTriple, slotTripleIdx]
    rw [Nat.mul_comm j.1 T, Nat.mul_add_div hT, Nat.div_eq_of_lt t.2]; omega
  · simp only [splitSlotTriple, slotTripleIdx]
    rw [Nat.mul_comm j.1 T, Nat.mul_add_mod, Nat.mod_eq_of_lt t.2]

/-- `U`-coordinate value for `(j : Fin 3, t : Fin T)` in the `3DM → N3DM` reduction. -/
def n3dmUVal (inst : ThreeDMInst) (j : Fin 3) (t : Fin inst.triples.length) : Nat :=
  let R := n3dmRadix inst.m inst.triples.length
  let c := (threeDMCoord inst j t).1
  let isF := isFirstOcc (threeDMCoord inst j) t
  match j.1 with
  | 0 => pack4 R 1 0 c (if isF then 2 else 1)
  | 1 => pack4 R 2 0 c (if isF then 2 else 1)
  | _ => pack4 R 3 0 c (if isF then 2 else 4)

/-- `V`-coordinate value for `(j : Fin 3, t : Fin T)` in the `3DM → N3DM` reduction. -/
def n3dmVVal (inst : ThreeDMInst) (j : Fin 3) (t : Fin inst.triples.length) : Nat :=
  let R := n3dmRadix inst.m inst.triples.length
  let c := (threeDMCoord inst j t).1
  match j.1 with
  | 0 => pack4 R 3 t.1 (inst.m - 1 - c) 2
  | 1 => pack4 R 2 t.1 (inst.m - 1 - c) 1
  | _ => pack4 R 1 t.1 (inst.m - 1 - c) 0

/-- `Z`-coordinate value for `(j : Fin 3, t : Fin T)` in the `3DM → N3DM` reduction. -/
def n3dmZVal (inst : ThreeDMInst) (j : Fin 3) (t : Fin inst.triples.length) : Nat :=
  let R := n3dmRadix inst.m inst.triples.length
  pack4 R 1 (inst.triples.length - 1 - t.1) 0 j.1

/-- Target sum for the `3DM → N3DM` reduction. -/
def n3dmTarget (inst : ThreeDMInst) : Nat :=
  let R := n3dmRadix inst.m inst.triples.length
  pack4 R 5 (inst.triples.length - 1) (inst.m - 1) 4

/-- **Exact Triple-Sum Decoding Lemma (`n3dm_sum_eq_target_iff`):**
A triple `(u(j_u, t_u), v(j_v, t_v), z(j_z, t_z))` sums to `n3dmTarget inst` iff:
1. `j_u = j_v` (matching coordinate type `W`/`X`/`Y`),
2. `t_z = t_v` (same `3DM` triple index),
3. `threeDMCoord inst j_v t_u = threeDMCoord inst j_v t_v` (same element of `Fin m`), and
4. `j_z` is either `j_v` (when `t_u` is REAL, `isFirstOcc = true`) or `(j_v + 1) % 3`
   (when `t_u` is DUMMY, `isFirstOcc = false`)! -/
theorem n3dm_sum_eq_target_iff (inst : ThreeDMInst) (hm : 0 < inst.m)
    (hT : 0 < inst.triples.length)
    (ju jv jz : Fin 3) (tu tv tz : Fin inst.triples.length) :
    n3dmUVal inst ju tu + n3dmVVal inst jv tv + n3dmZVal inst jz tz = n3dmTarget inst ↔
      ju = jv ∧
      tz = tv ∧
      threeDMCoord inst jv tu = threeDMCoord inst jv tv ∧
      ((isFirstOcc (threeDMCoord inst jv) tu = true ∧ jz = jv) ∨
       (isFirstOcc (threeDMCoord inst jv) tu = false ∧ jz = finNextMod jv)) := by
  set R := n3dmRadix inst.m inst.triples.length
  have hRdef : R = 2 * inst.triples.length + 2 * inst.m + 16 := rfl
  have hcu : (threeDMCoord inst ju tu).1 < inst.m := (threeDMCoord inst ju tu).2
  have hcv : (threeDMCoord inst jv tv).1 < inst.m := (threeDMCoord inst jv tv).2
  have htu : tu.1 < inst.triples.length := tu.2
  have htv : tv.1 < inst.triples.length := tv.2
  have htz : tz.1 < inst.triples.length := tz.2
  fin_cases ju <;> fin_cases jv <;> fin_cases jz <;>
    simp only [n3dmUVal, n3dmVVal, n3dmZVal, n3dmTarget, finNextMod]
  all_goals
    cases hF : isFirstOcc (threeDMCoord inst _) tu
    all_goals
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
      rw [pack4_add3_eq_iff
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)]
      constructor
      · rintro ⟨hd0, hd1, hd2, hd3⟩
        first
        | omega
        | refine ⟨by trivial, Fin.ext (by omega), Fin.ext (by omega), ?_⟩
          first
          | exact Or.inl ⟨by trivial, by trivial⟩
          | exact Or.inr ⟨by trivial, by trivial⟩
      · rintro ⟨hju, htzEq, hcEq, ⟨hFt, hjz⟩ | ⟨hFf, hjz⟩⟩
        all_goals
          first
          | exact absurd (congrArg Fin.val hju) (by decide)
          | exact absurd (congrArg Fin.val hjz) (by decide)
          | exact False.elim hFt
          | exact False.elim hFf
          | (have h1 : tz.1 = tv.1 := congrArg Fin.val htzEq
             have h2 : (threeDMCoord inst _ tu).1 = (threeDMCoord inst _ tv).1 :=
               congrArg Fin.val hcEq
             refine ⟨by omega, by omega, by omega, by omega⟩)

/-- **Reduction 2 (`reduce3DMToN3DM`):** Polynomial-value reduction from `3DM` to `N3DM`. -/
def reduce3DMToN3DM (inst : ThreeDMInst) : N3DMInst :=
  if hm : inst.m = 0 then
    ⟨0, [], [], [], 0, rfl, rfl, rfl⟩
  else if hcov : threeDMCovered inst = true then
    if hT : 0 < inst.triples.length then
      let N := 3 * inst.triples.length
      let xs := (List.finRange N).map fun idx =>
        let p := splitSlotTriple hT idx; n3dmUVal inst p.1 p.2
      let ys := (List.finRange N).map fun idx =>
        let p := splitSlotTriple hT idx; n3dmVVal inst p.1 p.2
      let zs := (List.finRange N).map fun idx =>
        let p := splitSlotTriple hT idx; n3dmZVal inst p.1 p.2
      ⟨N, xs, ys, zs, n3dmTarget inst,
        by simp [xs], by simp [ys], by simp [zs]⟩
    else
      canonicalNoN3DM
  else
    canonicalNoN3DM

/-- **Exact Correctness of Stage 2 (`reduce3DMToN3DM_iff`):**
For every `3DM` instance `inst`, `ThreeDMYes inst ↔ N3DMYes (reduce3DMToN3DM inst)`. -/
theorem reduce3DMToN3DM_iff (inst : ThreeDMInst) :
    ThreeDMYes inst ↔ N3DMYes (reduce3DMToN3DM inst) := by
  by_cases hm : inst.m = 0
  · simp only [reduce3DMToN3DM, hm, ↓reduceDIte]
    constructor
    · intro _
      refine ⟨id, id, Function.bijective_id, Function.bijective_id, fun i => Fin.elim0 i⟩
    · intro _
      refine ⟨id, id, Function.bijective_id, Function.bijective_id, fun w => ?_⟩
      exact absurd w.2 (by omega)
  · by_cases hcov : threeDMCovered inst = true
    · have hmPos : 0 < inst.m := Nat.pos_of_ne_zero hm
      have hcovP := (decide_eq_true_eq).mp hcov
      have hT : 0 < inst.triples.length := by
        rcases (hcovP ⟨0, hmPos⟩).1 with ⟨t, _⟩
        exact Nat.lt_of_le_of_lt (Nat.zero_le _) t.2
      have hsurj : ∀ j : Fin 3, ∀ a : Fin inst.m,
          ∃ t : Fin inst.triples.length, threeDMCoord inst j t = a := by
        intro j a
        fin_cases j
        · exact (hcovP a).1
        · exact (hcovP a).2.1
        · exact (hcovP a).2.2
      simp only [reduce3DMToN3DM, hm, hcov, hT, ↓reduceDIte]
      set T := inst.triples.length
      -- Indexing simplification lemmas for the three generated lists.
      have hgetU : ∀ idx : Fin (3 * T),
          ((List.finRange (3 * T)).map fun k =>
            let p := splitSlotTriple hT k; n3dmUVal inst p.1 p.2)[idx.1]'(by simp) =
            n3dmUVal inst (splitSlotTriple hT idx).1 (splitSlotTriple hT idx).2 := by
        intro idx; simp
      have hgetV : ∀ idx : Fin (3 * T),
          ((List.finRange (3 * T)).map fun k =>
            let p := splitSlotTriple hT k; n3dmVVal inst p.1 p.2)[idx.1]'(by simp) =
            n3dmVVal inst (splitSlotTriple hT idx).1 (splitSlotTriple hT idx).2 := by
        intro idx; simp
      have hgetZ : ∀ idx : Fin (3 * T),
          ((List.finRange (3 * T)).map fun k =>
            let p := splitSlotTriple hT k; n3dmZVal inst p.1 p.2)[idx.1]'(by simp) =
            n3dmZVal inst (splitSlotTriple hT idx).1 (splitSlotTriple hT idx).2 := by
        intro idx; simp
      constructor
      · -- Forward: `3DM` matching `(f, g)` yields a valid `N3DM` matching.
        rintro ⟨f, g, hf, hg, hmem⟩
        -- Choose one triple index `sel w : Fin T` for each `w : Fin m`.
        have hselEx : ∀ w : Fin inst.m, ∃ t : Fin T, inst.triples[t.1] = (w, f w, g w) := by
          intro w
          rcases List.getElem_of_mem (hmem w) with ⟨idx, hlt, heq⟩
          exact ⟨⟨idx, hlt⟩, heq⟩
        choose sel hsel using hselEx
        have hselInj : Function.Injective sel := by
          intro w₁ w₂ h
          have h1 := hsel w₁; rw [h] at h1
          have h2 := h1.symm.trans (hsel w₂)
          exact congrArg Prod.fst h2
        let selSet : Finset (Fin T) := Finset.univ.image sel
        -- For each `j : Fin 3`, `selSet` hits every `a : Fin m` uniquely via `threeDMCoord inst j`.
        have hSelUnique : ∀ (j : Fin 3) (a : Fin inst.m),
            ∃! t : Fin T, t ∈ selSet ∧ threeDMCoord inst j t = a := by
          intro j a
          fin_cases j
          · refine ⟨sel a, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩, ?_⟩
            · simp [threeDMCoord, hsel a]
            · rintro t ⟨ht, hct⟩
              rcases Finset.mem_image.mp ht with ⟨w, _, rfl⟩
              have hw : w = a := by simpa [threeDMCoord, hsel w] using hct
              subst hw; rfl
          · rcases hf.2 a with ⟨w, rfl⟩
            refine ⟨sel w, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩, ?_⟩
            · simp [threeDMCoord, hsel w]
            · rintro t ⟨ht, hct⟩
              rcases Finset.mem_image.mp ht with ⟨w', _, rfl⟩
              have hw : w' = w := hf.1 (by simpa [threeDMCoord, hsel w'] using hct)
              subst hw; rfl
          · rcases hg.2 a with ⟨w, rfl⟩
            refine ⟨sel w, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩, ?_⟩
            · simp [threeDMCoord, hsel w]
            · rintro t ⟨ht, hct⟩
              rcases Finset.mem_image.mp ht with ⟨w', _, rfl⟩
              have hw : w' = w := hg.1 (by simpa [threeDMCoord, hsel w'] using hct)
              subst hw; rfl
        -- For each `j : Fin 3`, construct a permutation `π j : Equiv.Perm (Fin T)` such that
        -- `threeDMCoord inst j (π j t) = threeDMCoord inst j t` AND
        -- `isFirstOcc (threeDMCoord inst j) t = true ↔ π j t ∈ selSet`!
        have hPermEx : ∀ j : Fin 3, ∃ π : Equiv.Perm (Fin T),
            ∀ t : Fin T,
              threeDMCoord inst j (π t) = threeDMCoord inst j t ∧
              (isFirstOcc (threeDMCoord inst j) t = true ↔ π t ∈ selSet) := by
          intro j
          classical
          -- For each fiber `a : Fin m`, swap the unique `isFirstOcc` element with the unique
          -- `selSet` element!
          have hFirstEx : ∀ a : Fin inst.m,
              ∃ t : Fin T, threeDMCoord inst j t = a ∧ isFirstOcc (threeDMCoord inst j) t = true :=
            fun a => (existsUnique_isFirstOcc (threeDMCoord inst j) (hsurj j) a).exists
          choose firstOf hFirstCoord hFirstFlag using hFirstEx
          choose selOf hSelMem hSelCoord using fun a => (hSelUnique j a).exists
          -- Define the fiber-wise involution swapping `firstOf a ↔ selOf a` inside each fiber `a`.
          let swapFn : Fin T → Fin T := fun t =>
            let a := threeDMCoord inst j t
            if t = firstOf a then selOf a
            else if t = selOf a then firstOf a
            else t
          have hSwapCoord : ∀ t : Fin T,
              threeDMCoord inst j (swapFn t) = threeDMCoord inst j t := by
            intro t
            dsimp only [swapFn]
            split_ifs
            · exact hSelCoord _
            · exact hFirstCoord _
            · rfl
          have hSwapInv : Function.Involutive swapFn := by
            intro t
            have hswDef : ∀ x, swapFn x =
                if x = firstOf (threeDMCoord inst j x) then selOf (threeDMCoord inst j x)
                else if x = selOf (threeDMCoord inst j x) then firstOf (threeDMCoord inst j x)
                else x := fun _ => rfl
            by_cases h1 : t = firstOf (threeDMCoord inst j t)
            · have hsw1 : swapFn t = selOf (threeDMCoord inst j t) := by
                rw [hswDef, ite_eq_left_iff]; intro hn; exact absurd h1 hn
              rw [hsw1, hswDef, hSelCoord]
              split_ifs with hEq hSelf
              · rw [hEq, ← h1]
              · exact h1.symm
              · exact absurd rfl hSelf
            · by_cases h2 : t = selOf (threeDMCoord inst j t)
              · have hsw1 : swapFn t = firstOf (threeDMCoord inst j t) := by
                  rw [hswDef, ite_eq_right_iff.mpr (fun h => absurd h h1),
                    ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
                rw [hsw1, hswDef, hFirstCoord, ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
                exact h2.symm
              · have hsw1 : swapFn t = t := by
                  rw [hswDef, ite_eq_right_iff.mpr (fun h => absurd h h1),
                    ite_eq_right_iff.mpr (fun h => absurd h h2)]
                rw [hsw1, hsw1]
          refine ⟨hSwapInv.toPerm, fun t => ⟨hSwapCoord t, ?_⟩⟩
          set a := threeDMCoord inst j t
          have hFirstUniq : ∀ t' : Fin T,
              threeDMCoord inst j t' = a → isFirstOcc (threeDMCoord inst j) t' = true →
              t' = firstOf a := by
            intro t' hc' hf'
            exact (existsUnique_isFirstOcc (threeDMCoord inst j) (hsurj j) a).unique
              ⟨hc', hf'⟩ ⟨hFirstCoord a, hFirstFlag a⟩
          have hSelUniq : ∀ t' : Fin T,
              t' ∈ selSet → threeDMCoord inst j t' = a → t' = selOf a := by
            intro t' hs' hc'
            exact (hSelUnique j a).unique ⟨hs', hc'⟩ ⟨hSelMem a, hSelCoord a⟩
          change isFirstOcc (threeDMCoord inst j) t = true ↔ swapFn t ∈ selSet
          constructor
          · intro hf'
            have htf : t = firstOf (threeDMCoord inst j t) := hFirstUniq t rfl hf'
            have hsw : swapFn t = selOf a := by
              change (if t = firstOf (threeDMCoord inst j t) then selOf (threeDMCoord inst j t)
                else if t = selOf (threeDMCoord inst j t) then firstOf (threeDMCoord inst j t)
                else t) = selOf a
              rw [ite_eq_left_iff.mpr (fun hn => absurd htf hn)]
            rw [hsw]; exact hSelMem a
          · intro hsm
            by_cases htf : t = firstOf a
            · rw [htf]; exact hFirstFlag a
            · exfalso
              have hsw_eq : swapFn t = selOf a := hSelUniq (swapFn t) hsm (hSwapCoord t)
              have hsw_inv := hSwapInv t
              rw [hsw_eq] at hsw_inv
              have hsel_sw : swapFn (selOf a) = firstOf a := by
                dsimp only [swapFn]
                rw [hSelCoord a]
                split_ifs with hfs hSelf
                · exact hfs
                · rfl
                · exact absurd rfl hSelf
              rw [hsel_sw] at hsw_inv
              exact htf hsw_inv.symm
        choose π hπCoord hπFlag using hPermEx
        -- Build bijections `pV, pZ : Fin (3 * T) → Fin (3 * T)` from `u = (j, t)`.
        let pV : Fin (3 * T) → Fin (3 * T) := fun idx =>
          let p := splitSlotTriple hT idx
          slotTripleIdx T p.1 (π p.1 p.2)
        let pZ : Fin (3 * T) → Fin (3 * T) := fun idx =>
          let p := splitSlotTriple hT idx
          let jZ := if isFirstOcc (threeDMCoord inst p.1) p.2 then p.1 else finNextMod p.1
          slotTripleIdx T jZ (π p.1 p.2)
        have hpV_inj : Function.Injective pV := by
          intro i₁ i₂ h
          dsimp only [pV] at h
          have hsp := congrArg (splitSlotTriple hT) h
          simp only [split_slotTripleIdx] at hsp
          have ⟨hj, ht⟩ := Prod.mk.inj hsp
          have hpair : splitSlotTriple hT i₁ = splitSlotTriple hT i₂ := by
            rcases h1 : splitSlotTriple hT i₁ with ⟨j₁, t₁⟩
            rcases h2 : splitSlotTriple hT i₂ with ⟨j₂, t₂⟩
            rw [h1, h2] at hj ht
            subst hj
            exact Prod.ext rfl ((π j₁).injective ht)
          rw [← slotTripleIdx_split hT i₁, ← slotTripleIdx_split hT i₂, hpair]
        have hpZ_inj : Function.Injective pZ := by
          intro i₁ i₂ h
          have hsp := congrArg (splitSlotTriple hT) h
          simp only [pZ, split_slotTripleIdx] at hsp
          have hjZ : (if isFirstOcc (threeDMCoord inst (splitSlotTriple hT i₁).1)
                (splitSlotTriple hT i₁).2 then (splitSlotTriple hT i₁).1
              else finNextMod (splitSlotTriple hT i₁).1) =
            (if isFirstOcc (threeDMCoord inst (splitSlotTriple hT i₂).1)
                (splitSlotTriple hT i₂).2 then (splitSlotTriple hT i₂).1
              else finNextMod (splitSlotTriple hT i₂).1) := congrArg Prod.fst hsp
          have htEq : π (splitSlotTriple hT i₁).1 (splitSlotTriple hT i₁).2 =
              π (splitSlotTriple hT i₂).1 (splitSlotTriple hT i₂).2 := congrArg Prod.snd hsp
          have hFlagEq : isFirstOcc (threeDMCoord inst (splitSlotTriple hT i₁).1)
                (splitSlotTriple hT i₁).2 =
              isFirstOcc (threeDMCoord inst (splitSlotTriple hT i₂).1)
                (splitSlotTriple hT i₂).2 := by
            apply Bool.eq_iff_iff.mpr
            rw [hπFlag, hπFlag, htEq]
          rw [hFlagEq] at hjZ
          have hj : (splitSlotTriple hT i₁).1 = (splitSlotTriple hT i₂).1 := by
            split_ifs at hjZ
            · exact hjZ
            · exact finNextMod_injective 3 hjZ
          have hpair : splitSlotTriple hT i₁ = splitSlotTriple hT i₂ := by
            rcases h1 : splitSlotTriple hT i₁ with ⟨j₁, t₁⟩
            rcases h2 : splitSlotTriple hT i₂ with ⟨j₂, t₂⟩
            rw [h1, h2] at hj htEq
            subst hj
            exact Prod.ext rfl ((π j₁).injective htEq)
          rw [← slotTripleIdx_split hT i₁, ← slotTripleIdx_split hT i₂, hpair]
        refine ⟨pV, pZ, Finite.injective_iff_bijective.mp hpV_inj,
          Finite.injective_iff_bijective.mp hpZ_inj, fun idx => ?_⟩
        rw [hgetU, hgetV, hgetZ]
        simp only [pV, pZ, split_slotTripleIdx]
        rw [n3dm_sum_eq_target_iff inst hmPos hT]
        refine ⟨rfl, rfl, (hπCoord _ _).symm, ?_⟩
        cases hF : isFirstOcc (threeDMCoord inst (splitSlotTriple hT idx).1)
            (splitSlotTriple hT idx).2
        · exact Or.inr ⟨rfl, by simp⟩
        · exact Or.inl ⟨rfl, by simp⟩
      · -- Backward: `N3DM` matching `(pV, pZ)` extracts a valid `3DM` matching.
        rintro ⟨pV, pZ, hpV, hpZ, hsum⟩
        let eV : Equiv.Perm (Fin (3 * T)) := Equiv.ofBijective pV hpV
        let uOfV : Fin (3 * T) → Fin (3 * T) := eV.symm
        let zOfV : Fin (3 * T) → Fin (3 * T) := fun v => pZ (eV.symm v)
        have hzOfV_inj : Function.Injective zOfV := hpZ.1.comp eV.symm.injective
        have huOfV_inj : Function.Injective uOfV := eV.symm.injective
        have hvSpec : ∀ (j : Fin 3) (t : Fin T),
            let u := splitSlotTriple hT (uOfV (slotTripleIdx T j t))
            let z := splitSlotTriple hT (zOfV (slotTripleIdx T j t))
            u.1 = j ∧ z.2 = t ∧
            threeDMCoord inst j u.2 = threeDMCoord inst j t ∧
            ((isFirstOcc (threeDMCoord inst j) u.2 = true ∧ z.1 = j) ∨
             (isFirstOcc (threeDMCoord inst j) u.2 = false ∧ z.1 = finNextMod j)) := by
          intro j t
          have h := hsum (uOfV (slotTripleIdx T j t))
          rw [hgetU, hgetV, hgetZ] at h
          have hpv : pV (uOfV (slotTripleIdx T j t)) = slotTripleIdx T j t :=
            eV.apply_symm_apply _
          rw [hpv, split_slotTripleIdx] at h
          exact (n3dm_sum_eq_target_iff inst hmPos hT _ _ _ _ _ _).mp h
        -- 3-cycle consistency: for every triple `t`, all three slots `(0, t), (1, t), (2, t)`
        -- are simultaneously REAL or simultaneously DUMMY!
        have hCycle : ∀ t : Fin T,
            (isFirstOcc (threeDMCoord inst 0)
                (splitSlotTriple hT (uOfV (slotTripleIdx T 0 t))).2 = true) →
            (isFirstOcc (threeDMCoord inst 1)
                (splitSlotTriple hT (uOfV (slotTripleIdx T 1 t))).2 = true ∧
             isFirstOcc (threeDMCoord inst 2)
                (splitSlotTriple hT (uOfV (slotTripleIdx T 2 t))).2 = true) := by
          intro t h0Real
          have hs0 := hvSpec 0 t
          have hs1 := hvSpec 1 t
          have hs2 := hvSpec 2 t
          have hz0 : splitSlotTriple hT (zOfV (slotTripleIdx T 0 t)) = (0, t) := by
            rcases hs0.2.2.2 with ⟨_, hz⟩ | ⟨hF, _⟩
            · exact Prod.ext hz hs0.2.1
            · rw [h0Real] at hF; cases hF
          have h2Real : isFirstOcc (threeDMCoord inst 2)
              (splitSlotTriple hT (uOfV (slotTripleIdx T 2 t))).2 = true := by
            rcases hs2.2.2.2 with ⟨hR, _⟩ | ⟨_, hz2⟩
            · exact hR
            · exfalso
              have hEqZ : zOfV (slotTripleIdx T 2 t) = zOfV (slotTripleIdx T 0 t) := by
                rw [← slotTripleIdx_split hT (zOfV (slotTripleIdx T 2 t)),
                  ← slotTripleIdx_split hT (zOfV (slotTripleIdx T 0 t)), hz0]
                have hz2' : splitSlotTriple hT (zOfV (slotTripleIdx T 2 t)) = (0, t) :=
                  Prod.ext (by simpa [finNextMod] using hz2) hs2.2.1
                rw [hz2']
              have hEqIdx := hzOfV_inj hEqZ
              have hsp := congrArg (fun x => (splitSlotTriple hT x).1) hEqIdx
              simp only [split_slotTripleIdx] at hsp
              cases hsp
          have hz2 : splitSlotTriple hT (zOfV (slotTripleIdx T 2 t)) = (2, t) := by
            rcases hs2.2.2.2 with ⟨_, hz⟩ | ⟨hF, _⟩
            · exact Prod.ext hz hs2.2.1
            · rw [h2Real] at hF; cases hF
          have h1Real : isFirstOcc (threeDMCoord inst 1)
              (splitSlotTriple hT (uOfV (slotTripleIdx T 1 t))).2 = true := by
            rcases hs1.2.2.2 with ⟨hR, _⟩ | ⟨_, hz1⟩
            · exact hR
            · exfalso
              have hEqZ : zOfV (slotTripleIdx T 1 t) = zOfV (slotTripleIdx T 2 t) := by
                rw [← slotTripleIdx_split hT (zOfV (slotTripleIdx T 1 t)),
                  ← slotTripleIdx_split hT (zOfV (slotTripleIdx T 2 t)), hz2]
                have hz1' : splitSlotTriple hT (zOfV (slotTripleIdx T 1 t)) = (2, t) :=
                  Prod.ext (by simpa [finNextMod] using hz1) hs1.2.1
                rw [hz1']
              have hEqIdx := hzOfV_inj hEqZ
              have hsp := congrArg (fun x => (splitSlotTriple hT x).1) hEqIdx
              simp only [split_slotTripleIdx] at hsp
              cases hsp
          exact ⟨h1Real, h2Real⟩
        -- For every `w : Fin m`, find the unique `tW w` with `w`-coord `w` and `isFirstOcc = true`,
        -- and trace `pV (slotTripleIdx T 0 (tW w))` to get the selected triple `selT w : Fin T`!
        have hFirstWEx : ∀ w : Fin inst.m,
            ∃ t : Fin T, threeDMCoord inst 0 t = w ∧ isFirstOcc (threeDMCoord inst 0) t = true :=
          fun w => (existsUnique_isFirstOcc (threeDMCoord inst 0) (hsurj 0) w).exists
        choose firstW hFirstWCoord hFirstWFlag using hFirstWEx
        let selT : Fin inst.m → Fin T := fun w =>
          (splitSlotTriple hT (pV (slotTripleIdx T 0 (firstW w)))).2
        have hSelV : ∀ w : Fin inst.m,
            pV (slotTripleIdx T 0 (firstW w)) = slotTripleIdx T 0 (selT w) := by
          intro w
          let v := pV (slotTripleIdx T 0 (firstW w))
          let pv := splitSlotTriple hT v
          have huv : uOfV (slotTripleIdx T pv.1 pv.2) = slotTripleIdx T 0 (firstW w) := by
            rw [slotTripleIdx_split]
            exact eV.symm_apply_apply _
          have hsp := hvSpec pv.1 pv.2
          rw [huv, split_slotTripleIdx] at hsp
          have hpv1 : pv.1 = 0 := hsp.1.symm
          change v = slotTripleIdx T 0 pv.2
          rw [← slotTripleIdx_split hT v]
          exact congrArg (fun j => slotTripleIdx T j pv.2) hpv1
        have hSelW : ∀ w : Fin inst.m, (inst.triples[(selT w).1]).1 = w := by
          intro w
          have hsp := hvSpec 0 (selT w)
          have huv : uOfV (slotTripleIdx T 0 (selT w)) = slotTripleIdx T 0 (firstW w) := by
            rw [← hSelV w]; exact eV.symm_apply_apply _
          rw [huv, split_slotTripleIdx] at hsp
          have hc : threeDMCoord inst 0 (selT w) = w := hsp.2.2.1.symm.trans (hFirstWCoord w)
          exact hc
        have hSelReal0 : ∀ w : Fin inst.m,
            isFirstOcc (threeDMCoord inst 0)
              (splitSlotTriple hT (uOfV (slotTripleIdx T 0 (selT w)))).2 = true := by
          intro w
          have huv : uOfV (slotTripleIdx T 0 (selT w)) = slotTripleIdx T 0 (firstW w) := by
            rw [← hSelV w]; exact eV.symm_apply_apply _
          rw [huv, split_slotTripleIdx]
          exact hFirstWFlag w
        let f : Fin inst.m → Fin inst.m := fun w => (inst.triples[(selT w).1]).2.1
        let g : Fin inst.m → Fin inst.m := fun w => (inst.triples[(selT w).1]).2.2
        have hf_inj : Function.Injective f := by
          intro w₁ w₂ hEq
          have hR1 := (hCycle (selT w₁) (hSelReal0 w₁)).1
          have hR2 := (hCycle (selT w₂) (hSelReal0 w₂)).1
          have hs1 := hvSpec 1 (selT w₁)
          have hs2 := hvSpec 1 (selT w₂)
          let u₁ := splitSlotTriple hT (uOfV (slotTripleIdx T 1 (selT w₁)))
          let u₂ := splitSlotTriple hT (uOfV (slotTripleIdx T 1 (selT w₂)))
          have hc1 : threeDMCoord inst 1 u₁.2 = f w₁ := hs1.2.2.1
          have hc2 : threeDMCoord inst 1 u₂.2 = f w₁ := hs2.2.2.1.trans hEq.symm
          have hu2Eq : u₁.2 = u₂.2 :=
            (existsUnique_isFirstOcc (threeDMCoord inst 1) (hsurj 1) (f w₁)).unique
              ⟨hc1, hR1⟩ ⟨hc2, hR2⟩
          have huPair : u₁ = u₂ := Prod.ext (hs1.1.trans hs2.1.symm) hu2Eq
          have hUeq : uOfV (slotTripleIdx T 1 (selT w₁)) = uOfV (slotTripleIdx T 1 (selT w₂)) := by
            rw [← slotTripleIdx_split hT (uOfV (slotTripleIdx T 1 (selT w₁))),
              ← slotTripleIdx_split hT (uOfV (slotTripleIdx T 1 (selT w₂)))]
            exact congrArg (fun p => slotTripleIdx T p.1 p.2) huPair
          have hIdxEq := huOfV_inj hUeq
          have hselEq : selT w₁ = selT w₂ := by
            have := congrArg (fun x => (splitSlotTriple hT x).2) hIdxEq
            simpa [split_slotTripleIdx] using this
          have hw1 := hSelW w₁
          have hw2 := hSelW w₂
          have htrEq : (inst.triples[(selT w₁).1]).1 = (inst.triples[(selT w₂).1]).1 :=
            congrArg (fun t : Fin T => (inst.triples[t.1]).1) hselEq
          exact hw1.symm.trans (htrEq.trans hw2)
        have hg_inj : Function.Injective g := by
          intro w₁ w₂ hEq
          have hR1 := (hCycle (selT w₁) (hSelReal0 w₁)).2
          have hR2 := (hCycle (selT w₂) (hSelReal0 w₂)).2
          have hs1 := hvSpec 2 (selT w₁)
          have hs2 := hvSpec 2 (selT w₂)
          let u₁ := splitSlotTriple hT (uOfV (slotTripleIdx T 2 (selT w₁)))
          let u₂ := splitSlotTriple hT (uOfV (slotTripleIdx T 2 (selT w₂)))
          have hc1 : threeDMCoord inst 2 u₁.2 = g w₁ := hs1.2.2.1
          have hc2 : threeDMCoord inst 2 u₂.2 = g w₁ := hs2.2.2.1.trans hEq.symm
          have hu2Eq : u₁.2 = u₂.2 :=
            (existsUnique_isFirstOcc (threeDMCoord inst 2) (hsurj 2) (g w₁)).unique
              ⟨hc1, hR1⟩ ⟨hc2, hR2⟩
          have huPair : u₁ = u₂ := Prod.ext (hs1.1.trans hs2.1.symm) hu2Eq
          have hUeq : uOfV (slotTripleIdx T 2 (selT w₁)) = uOfV (slotTripleIdx T 2 (selT w₂)) := by
            rw [← slotTripleIdx_split hT (uOfV (slotTripleIdx T 2 (selT w₁))),
              ← slotTripleIdx_split hT (uOfV (slotTripleIdx T 2 (selT w₂)))]
            exact congrArg (fun p => slotTripleIdx T p.1 p.2) huPair
          have hIdxEq := huOfV_inj hUeq
          have hselEq : selT w₁ = selT w₂ := by
            have := congrArg (fun x => (splitSlotTriple hT x).2) hIdxEq
            simpa [split_slotTripleIdx] using this
          have hw1 := hSelW w₁
          have hw2 := hSelW w₂
          have htrEq : (inst.triples[(selT w₁).1]).1 = (inst.triples[(selT w₂).1]).1 :=
            congrArg (fun t : Fin T => (inst.triples[t.1]).1) hselEq
          exact hw1.symm.trans (htrEq.trans hw2)
        refine ⟨f, g, Finite.injective_iff_bijective.mp hf_inj,
          Finite.injective_iff_bijective.mp hg_inj, fun w => ?_⟩
        have htr : (w, f w, g w) = inst.triples[(selT w).1] := by
          have hw := hSelW w
          dsimp only [f, g]
          rcases h : inst.triples[(selT w).1] with ⟨a, b, c⟩
          rw [h] at hw
          subst hw; rfl
        rw [htr]
        exact List.getElem_mem _
    · simp only [reduce3DMToN3DM, hm, hcov, ↓reduceDIte]
      constructor
      · intro hYes
        exact absurd (threeDMCovered_of_yes hYes) hcov
      · intro hNo
        exact absurd hNo canonicalNoN3DM_not_yes

/-- Polynomial size and **polynomial numerical magnitude (`maxVal = O(T⁴)`)** bounds for
Stage 2 (`reduce3DMToN3DM`). -/
theorem reduce3DMToN3DM_bounds (inst : ThreeDMInst) :
    (reduce3DMToN3DM inst).m ≤ 3 * inst.triples.length + 1 ∧
    n3dmProblem.maxVal (reduce3DMToN3DM inst) ≤
      (2 * inst.triples.length + 2 * inst.m + 16) ^ 4 := by
  have hlistMax_le : ∀ {α : Type} (l : List α) (f : α → Nat) (B : Nat),
      (∀ x ∈ l, f x ≤ B) → listMax (l.map f) ≤ B := by
    intro α l f B hf
    induction l with
    | nil => simp [listMax]
    | cons x xs ih =>
        simp only [List.map_cons, listMax]
        exact max_le (hf x (List.mem_cons_self ..))
          (ih fun y hy => hf y (List.mem_cons_of_mem _ hy))
  by_cases hm : inst.m = 0
  · simp only [reduce3DMToN3DM, hm, ↓reduceDIte, n3dmProblem, listMax, max_self]
    exact ⟨by omega, Nat.zero_le _⟩
  · by_cases hcov : threeDMCovered inst = true
    · by_cases hT : 0 < inst.triples.length
      · simp only [reduce3DMToN3DM, hm, hcov, hT, ↓reduceDIte, n3dmProblem]
        set R := n3dmRadix inst.m inst.triples.length
        have hR : R = 2 * inst.triples.length + 2 * inst.m + 16 := rfl
        refine ⟨by omega, ?_⟩
        have hTgt : n3dmTarget inst ≤ R ^ 4 := Nat.le_of_lt
          (pack4_lt_pow4 (by omega) (by omega) (by omega) (by omega))
        have hUle : ∀ j t, n3dmUVal inst j t ≤ R ^ 4 := by
          intro j t
          have hc := (threeDMCoord inst j t).2
          fin_cases j <;> simp only [n3dmUVal]
          all_goals
            split_ifs <;> exact Nat.le_of_lt
              (pack4_lt_pow4 (by omega) (by omega) (by omega) (by omega))
        have hVle : ∀ j t, n3dmVVal inst j t ≤ R ^ 4 := by
          intro j t
          fin_cases j <;> simp only [n3dmVVal] <;>
            exact Nat.le_of_lt (pack4_lt_pow4 (by omega) (by omega) (by omega) (by omega))
        have hZle : ∀ j t, n3dmZVal inst j t ≤ R ^ 4 := by
          intro j t
          exact Nat.le_of_lt (pack4_lt_pow4 (by omega) (by omega) (by omega) (by omega))
        refine max_le hTgt (max_le ?_ (max_le ?_ ?_))
        · exact hlistMax_le _ _ _ fun x _ => hUle _ _
        · exact hlistMax_le _ _ _ fun x _ => hVle _ _
        · exact hlistMax_le _ _ _ fun x _ => hZle _ _
      · have hEq : reduce3DMToN3DM inst = canonicalNoN3DM := by
          simp [reduce3DMToN3DM, hm, hcov, hT]
        rw [hEq]
        have h4 : 4 ≤ (2 * inst.triples.length + 2 * inst.m + 16) ^ 4 := by
          have h16 : 16 ≤ 2 * inst.triples.length + 2 * inst.m + 16 := by omega
          calc 4 ≤ 16 ^ 4 := by decide
            _ ≤ (2 * inst.triples.length + 2 * inst.m + 16) ^ 4 := Nat.pow_le_pow_left h16 4
        simp only [canonicalNoN3DM, n3dmProblem, listMax]
        exact ⟨by omega, by omega⟩
    · have hEq : reduce3DMToN3DM inst = canonicalNoN3DM := by
        simp [reduce3DMToN3DM, hm, hcov]
      rw [hEq]
      have h4 : 4 ≤ (2 * inst.triples.length + 2 * inst.m + 16) ^ 4 := by
        have h16 : 16 ≤ 2 * inst.triples.length + 2 * inst.m + 16 := by omega
        calc 4 ≤ 16 ^ 4 := by decide
          _ ≤ (2 * inst.triples.length + 2 * inst.m + 16) ^ 4 := Nat.pow_le_pow_left h16 4
      simp only [canonicalNoN3DM, n3dmProblem, listMax]
      exact ⟨by omega, by omega⟩

/-! ## Section 4: Stage 3 — `N3DM ≤_p 3-PARTITION` (3-Tier `{11, 12, 17}` Shifted Weights) -/

/-- Scale parameter `M = maxVal(inst) + 1` for the `N3DM → 3-PARTITION` 3-tier shift. -/
def threePartShiftM (inst : N3DMInst) : Nat :=
  n3dmProblem.maxVal inst + 1

/-- Tier unit `S = 4 * M` separating the 3 tiers from the original `N3DM` remainders. -/
def threePartShiftS (inst : N3DMInst) : Nat :=
  4 * threePartShiftM inst

/-- Uniqueness of tier decomposition `{11, 12, 17}` summing to `40`. -/
theorem tier_sum_40_unique {a b c : Nat}
    (ha : a = 11 ∨ a = 12 ∨ a = 17)
    (hb : b = 11 ∨ b = 12 ∨ b = 17)
    (hc : c = 11 ∨ c = 12 ∨ c = 17)
    (hsum : a + b + c = 40) :
    (a = 11 ∨ b = 11 ∨ c = 11) ∧
    (a = 12 ∨ b = 12 ∨ c = 12) ∧
    (a = 17 ∨ b = 17 ∨ c = 17) := by
  rcases ha with rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    omega

/-- **Reduction 3 (`reduceN3DMTo3Part`):** Garey–Johnson 3-tier shifted-weight reduction
from `N3DM` to `3-PARTITION` with `B/4 < a_i < B/2` and linear magnitude blowup. -/
def reduceN3DMTo3Part (inst : N3DMInst) : ThreePartInst :=
  if hm : inst.m = 0 then
    ⟨0, [], 1, rfl⟩
  else if hsum : inst.xs.sum + inst.ys.sum + inst.zs.sum = inst.m * inst.target then
    let S := threePartShiftS inst
    let ws :=
      inst.xs.map (fun x => 11 * S + x) ++
      inst.ys.map (fun y => 12 * S + y) ++
      inst.zs.map (fun z => 17 * S + z)
    ⟨inst.m, ws, 40 * S + inst.target, by
      simp only [ws, List.length_append, List.length_map, inst.hxs, inst.hys, inst.hzs]; ring⟩
  else
    canonicalNoThreePart

/-- Every output of `reduceN3DMTo3Part` is a **well-formed** `3-PARTITION` instance
(`B/4 < a_i < B/2` and `weights.sum = m * B`). -/
theorem reduceN3DMTo3Part_wellFormed (inst : N3DMInst) :
    ThreePartWellFormed (reduceN3DMTo3Part inst) := by
  by_cases hm : inst.m = 0
  · simp [reduceN3DMTo3Part, hm, ThreePartWellFormed]
  · by_cases hsum : inst.xs.sum + inst.ys.sum + inst.zs.sum = inst.m * inst.target
    · simp only [reduceN3DMTo3Part, hm, hsum, ↓reduceDIte, ThreePartWellFormed]
      set M := threePartShiftM inst
      set S := threePartShiftS inst
      have hS : S = 4 * M := rfl
      have hTlt : inst.target < M := by
        simp only [M, threePartShiftM, n3dmProblem]; omega
      have hXlt : ∀ x ∈ inst.xs, x < M := fun x hx => by
        have := le_listMax hx
        simp only [M, threePartShiftM, n3dmProblem]; omega
      have hYlt : ∀ y ∈ inst.ys, y < M := fun y hy => by
        have := le_listMax hy
        simp only [M, threePartShiftM, n3dmProblem]; omega
      have hZlt : ∀ z ∈ inst.zs, z < M := fun z hz => by
        have := le_listMax hz
        simp only [M, threePartShiftM, n3dmProblem]; omega
      constructor
      · intro a ha
        simp only [List.mem_append, List.mem_map] at ha
        rcases ha with (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨z, hz, rfl⟩
        · have := hXlt x hx; omega
        · have := hYlt y hy; omega
        · have := hZlt z hz; omega
      · have hmapSum : ∀ (l : List Nat) (c : Nat),
            (l.map (fun x => c + x)).sum = l.length * c + l.sum := by
          intro l c
          induction l with
          | nil => simp
          | cons a as ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
        simp only [List.sum_append, hmapSum, inst.hxs, inst.hys, inst.hzs]
        have : inst.m * (11 * S) + inst.xs.sum + (inst.m * (12 * S) + inst.ys.sum) +
            (inst.m * (17 * S) + inst.zs.sum) =
            inst.m * (40 * S) + (inst.xs.sum + inst.ys.sum + inst.zs.sum) := by ring
        rw [this, hsum]
        ring
    · simp only [reduceN3DMTo3Part, hm, hsum, ↓reduceDIte]
      exact canonicalNoThreePart_wellFormed

/-- **Exact Correctness of Stage 3 (`reduceN3DMTo3Part_iff`):**
For every `N3DM` instance `inst`, `N3DMYes inst ↔ ThreePartYes (reduceN3DMTo3Part inst)`. -/
theorem reduceN3DMTo3Part_iff (inst : N3DMInst) :
    N3DMYes inst ↔ ThreePartYes (reduceN3DMTo3Part inst) := by
  by_cases hm : inst.m = 0
  · simp only [reduceN3DMTo3Part, hm, ↓reduceDIte]
    constructor
    · intro _
      refine ⟨fun i => Fin.elim0 (by simpa [hm] using i), fun b => Fin.elim0 b⟩
    · intro _
      refine ⟨id, id, Function.bijective_id, Function.bijective_id, fun i => ?_⟩
      exact absurd i.2 (by omega)
  · by_cases hsum : inst.xs.sum + inst.ys.sum + inst.zs.sum = inst.m * inst.target
    · have hwf := reduceN3DMTo3Part_wellFormed inst
      simp only [reduceN3DMTo3Part, hm, hsum, ↓reduceDIte] at hwf ⊢
      set m := inst.m
      set M := threePartShiftM inst
      set S := threePartShiftS inst
      have hS : S = 4 * M := rfl
      have hTlt : inst.target < M := by simp only [M, threePartShiftM, n3dmProblem]; omega
      have hXlt : ∀ i : Fin m, inst.xs[i.1]'(inst.hxs.symm ▸ i.2) < M := fun i => by
        have := le_listMax (List.getElem_mem (l := inst.xs) (n := i.1) (inst.hxs.symm ▸ i.2))
        simp only [M, threePartShiftM, n3dmProblem]; omega
      have hYlt : ∀ i : Fin m, inst.ys[i.1]'(inst.hys.symm ▸ i.2) < M := fun i => by
        have := le_listMax (List.getElem_mem (l := inst.ys) (n := i.1) (inst.hys.symm ▸ i.2))
        simp only [M, threePartShiftM, n3dmProblem]; omega
      have hZlt : ∀ i : Fin m, inst.zs[i.1]'(inst.hzs.symm ▸ i.2) < M := fun i => by
        have := le_listMax (List.getElem_mem (l := inst.zs) (n := i.1) (inst.hzs.symm ▸ i.2))
        simp only [M, threePartShiftM, n3dmProblem]; omega
      let ws :=
        inst.xs.map (fun x => 11 * S + x) ++
        inst.ys.map (fun y => 12 * S + y) ++
        inst.zs.map (fun z => 17 * S + z)
      have hwsLen : ws.length = 3 * m := by
        simp only [ws, List.length_append, List.length_map, inst.hxs, inst.hys, inst.hzs]; ring
      let idxX (i : Fin m) : Fin (3 * m) := ⟨i.1, by omega⟩
      let idxY (i : Fin m) : Fin (3 * m) := ⟨m + i.1, by omega⟩
      let idxZ (i : Fin m) : Fin (3 * m) := ⟨2 * m + i.1, by omega⟩
      have hgetX : ∀ i : Fin m, ws[(idxX i).1]'(hwsLen.symm ▸ (idxX i).2) =
          11 * S + inst.xs[i.1]'(inst.hxs.symm ▸ i.2) := by
        intro i
        have hl1 : i.1 < (inst.xs.map (fun x => 11 * S + x) ++
            inst.ys.map (fun y => 12 * S + y)).length := by
          simp only [List.length_append, List.length_map, inst.hxs, inst.hys]; omega
        have hl2 : i.1 < (inst.xs.map (fun x => 11 * S + x)).length := by
          simp only [List.length_map, inst.hxs]; exact i.2
        simp only [ws, idxX]
        rw [List.getElem_append_left hl1, List.getElem_append_left hl2, List.getElem_map]
      have hgetY : ∀ i : Fin m, ws[(idxY i).1]'(hwsLen.symm ▸ (idxY i).2) =
          12 * S + inst.ys[i.1]'(inst.hys.symm ▸ i.2) := by
        intro i
        have hl1 : m + i.1 < (inst.xs.map (fun x => 11 * S + x) ++
            inst.ys.map (fun y => 12 * S + y)).length := by
          simp only [List.length_append, List.length_map, inst.hxs, inst.hys]; omega
        have hl2 : (inst.xs.map (fun x => 11 * S + x)).length ≤ m + i.1 := by
          simp only [List.length_map, inst.hxs]; omega
        simp only [ws, idxY]
        rw [List.getElem_append_left hl1, List.getElem_append_right hl2]
        have hsub : m + i.1 - (inst.xs.map (fun x => 11 * S + x)).length = i.1 := by
          simp only [List.length_map, inst.hxs]; omega
        simp only [hsub, List.getElem_map]
      have hgetZ : ∀ i : Fin m, ws[(idxZ i).1]'(hwsLen.symm ▸ (idxZ i).2) =
          17 * S + inst.zs[i.1]'(inst.hzs.symm ▸ i.2) := by
        intro i
        have hl1 : (inst.xs.map (fun x => 11 * S + x) ++
            inst.ys.map (fun y => 12 * S + y)).length ≤ 2 * m + i.1 := by
          simp only [List.length_append, List.length_map, inst.hxs, inst.hys]; omega
        simp only [ws, idxZ]
        rw [List.getElem_append_right hl1]
        have hsub : 2 * m + i.1 - (inst.xs.map (fun x => 11 * S + x) ++
            inst.ys.map (fun y => 12 * S + y)).length = i.1 := by
          simp only [List.length_append, List.length_map, inst.hxs, inst.hys]; omega
        simp only [hsub, List.getElem_map]
      constructor
      · -- Forward: `N3DM` bijections `(f, g)` yield a 3-partition bin assignment.
        rintro ⟨f, g, hf, hg, htri⟩
        let ef := Equiv.ofBijective f hf
        let eg := Equiv.ofBijective g hg
        let assign : Fin (3 * m) → Fin m := fun idx =>
          if h1 : idx.1 < m then ⟨idx.1, h1⟩
          else if h2 : idx.1 < 2 * m then ef.symm ⟨idx.1 - m, by omega⟩
          else eg.symm ⟨idx.1 - 2 * m, by omega⟩
        refine ⟨assign, fun b => ?_⟩
        have hbinSet : Finset.univ.filter (fun idx : Fin (3 * m) => assign idx = b) =
            {idxX b, idxY (f b), idxZ (g b)} := by
          ext idx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro hEq
            by_cases h1 : idx.1 < m
            · simp only [assign, h1, ↓reduceDIte] at hEq
              left
              exact Fin.ext (by have := congrArg Fin.val hEq; simpa [idxX] using this)
            · by_cases h2 : idx.1 < 2 * m
              · simp only [assign, h1, h2, ↓reduceDIte] at hEq
                right; left
                have hfb : (⟨idx.1 - m, by omega⟩ : Fin m) = f b := by
                  have := congrArg ef hEq
                  simpa [ef] using this
                have hfbv : idx.1 - m = (f b).1 := congrArg Fin.val hfb
                exact Fin.ext (by change idx.1 = m + (f b).1; omega)
              · simp only [assign, h1, h2, ↓reduceDIte] at hEq
                right; right
                have hgb : (⟨idx.1 - 2 * m, by omega⟩ : Fin m) = g b := by
                  have := congrArg eg hEq
                  simpa [eg] using this
                have hgbv : idx.1 - 2 * m = (g b).1 := congrArg Fin.val hgb
                exact Fin.ext (by change idx.1 = 2 * m + (g b).1; omega)
          · rintro (rfl | rfl | rfl)
            · simp [assign, idxX]
            · have h1 : ¬ (m + (f b).1 < m) := by omega
              have h2 : m + (f b).1 < 2 * m := by omega
              simp only [assign, idxY, h1, h2, ↓reduceDIte]
              have : (⟨m + (f b).1 - m, by omega⟩ : Fin m) = ef b := Fin.ext (by simp [ef])
              rw [this, ef.symm_apply_apply]
            · have h1 : ¬ (2 * m + (g b).1 < m) := by omega
              have h2 : ¬ (2 * m + (g b).1 < 2 * m) := by omega
              simp only [assign, idxZ, h1, h2, ↓reduceDIte]
              have : (⟨2 * m + (g b).1 - 2 * m, by omega⟩ : Fin m) = eg b :=
                Fin.ext (by simp [eg])
              rw [this, eg.symm_apply_apply]
        have hneXY : idxX b ≠ idxY (f b) := fun h => by
          have := congrArg Fin.val h; simp [idxX, idxY] at this; omega
        have hneXZ : idxX b ≠ idxZ (g b) := fun h => by
          have := congrArg Fin.val h; simp [idxX, idxZ] at this; omega
        have hneYZ : idxY (f b) ≠ idxZ (g b) := fun h => by
          have := congrArg Fin.val h; simp [idxY, idxZ] at this; omega
        rw [hbinSet, Finset.sum_insert (by simp [hneXY, hneXZ]),
          Finset.sum_insert (by simp [hneYZ]), Finset.sum_singleton]
        change ws[(idxX b).1]'(hwsLen.symm ▸ (idxX b).2) +
            (ws[(idxY (f b)).1]'(hwsLen.symm ▸ (idxY (f b)).2) +
             ws[(idxZ (g b)).1]'(hwsLen.symm ▸ (idxZ (g b)).2)) = 40 * S + inst.target
        rw [hgetX, hgetY, hgetZ]
        have hb := htri b
        omega
      · -- Backward: any 3-partition bin assignment forces exact 3-element bins `{X, Y, Z}`.
        rintro ⟨assign, hbin⟩
        -- Helper: quotient and remainder of `ws[i]` mod `S`.
        have hwsDecomp : ∀ i : Fin (3 * m),
            (∃ h : i.1 < m, ws[i.1]'(hwsLen.symm ▸ i.2) / S = 11 ∧
              ws[i.1]'(hwsLen.symm ▸ i.2) % S = inst.xs[i.1]'(inst.hxs.symm ▸ h) ∧
              ws[i.1]'(hwsLen.symm ▸ i.2) % S < M) ∨
            (∃ h : m ≤ i.1 ∧ i.1 < 2 * m, ws[i.1]'(hwsLen.symm ▸ i.2) / S = 12 ∧
              ws[i.1]'(hwsLen.symm ▸ i.2) % S =
                inst.ys[i.1 - m]'(inst.hys.symm ▸ (by omega : i.1 - m < m)) ∧
              ws[i.1]'(hwsLen.symm ▸ i.2) % S < M) ∨
            (∃ h : 2 * m ≤ i.1, ws[i.1]'(hwsLen.symm ▸ i.2) / S = 17 ∧
              ws[i.1]'(hwsLen.symm ▸ i.2) % S =
                inst.zs[i.1 - 2 * m]'(inst.hzs.symm ▸ (by omega : i.1 - 2 * m < m)) ∧
              ws[i.1]'(hwsLen.symm ▸ i.2) % S < M) := by
          intro i
          have hSpos : 0 < S := by have : 0 < M := Nat.succ_pos _; omega
          by_cases h1 : i.1 < m
          · left
            have hEq : ws[i.1]'(hwsLen.symm ▸ i.2) =
                11 * S + inst.xs[i.1]'(inst.hxs.symm ▸ h1) := hgetX ⟨i.1, h1⟩
            have hlt : inst.xs[i.1]'(inst.hxs.symm ▸ h1) < M := hXlt ⟨i.1, h1⟩
            refine ⟨h1, ?_, ?_, ?_⟩
            · rw [hEq, Nat.mul_comm 11 S, Nat.mul_add_div hSpos, Nat.div_eq_of_lt (by omega)]
            · rw [hEq, Nat.mul_comm 11 S, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            · rw [hEq, Nat.mul_comm 11 S, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; exact hlt
          · by_cases h2 : i.1 < 2 * m
            · right; left
              have hEq : ws[i.1]'(hwsLen.symm ▸ i.2) =
                  12 * S + inst.ys[i.1 - m]'(inst.hys.symm ▸ (by omega : i.1 - m < m)) := by
                have := hgetY ⟨i.1 - m, by omega⟩
                have hidx : (idxY ⟨i.1 - m, by omega⟩).1 = i.1 := by simp [idxY]; omega
                simpa [hidx] using this
              have hlt : inst.ys[i.1 - m]'(inst.hys.symm ▸ (by omega : i.1 - m < m)) < M :=
                hYlt ⟨i.1 - m, by omega⟩
              refine ⟨⟨by omega, h2⟩, ?_, ?_, ?_⟩
              · rw [hEq, Nat.mul_comm 12 S, Nat.mul_add_div hSpos, Nat.div_eq_of_lt (by omega)]
              · rw [hEq, Nat.mul_comm 12 S, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              · rw [hEq, Nat.mul_comm 12 S, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; exact hlt
            · right; right
              have hEq : ws[i.1]'(hwsLen.symm ▸ i.2) =
                  17 * S + inst.zs[i.1 - 2 * m]'(inst.hzs.symm ▸ (by omega : i.1 - 2 * m < m)) := by
                have := hgetZ ⟨i.1 - 2 * m, by omega⟩
                have hidx : (idxZ ⟨i.1 - 2 * m, by omega⟩).1 = i.1 := by simp [idxZ]; omega
                simpa [hidx] using this
              have hlt : inst.zs[i.1 - 2 * m]'(inst.hzs.symm ▸ (by omega : i.1 - 2 * m < m)) < M :=
                hZlt ⟨i.1 - 2 * m, by omega⟩
              refine ⟨by omega, ?_, ?_, ?_⟩
              · rw [hEq, Nat.mul_comm 17 S, Nat.mul_add_div hSpos, Nat.div_eq_of_lt (by omega)]
              · rw [hEq, Nat.mul_comm 17 S, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              · rw [hEq, Nat.mul_comm 17 S, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; exact hlt
        -- Every bin `b : Fin m` has card 3 and contains exactly one `X`, one `Y`, one `Z`
        -- whose remainders sum to `inst.target`!
        have hBinTriple : ∀ b : Fin m,
            ∃ (ix iy iz : Fin m),
              assign (idxX ix) = b ∧ assign (idxY iy) = b ∧ assign (idxZ iz) = b ∧
              inst.xs[ix.1]'(inst.hxs.symm ▸ ix.2) +
              inst.ys[iy.1]'(inst.hys.symm ▸ iy.2) +
              inst.zs[iz.1]'(inst.hzs.symm ▸ iz.2) = inst.target := by
          intro b
          let Sb := Finset.univ.filter (fun i : Fin (3 * m) => assign i = b)
          have hSbSum : ∑ i ∈ Sb, ws[i.1]'(hwsLen.symm ▸ i.2) = 40 * S + inst.target := hbin b
          have hBpos : 0 < 40 * S + inst.target := by
            have : 0 < M := Nat.succ_pos _; omega
          have hCard3 : Sb.card = 3 :=
            threePart_subset_card_eq_three
              (inst := ⟨m, ws, 40 * S + inst.target, hwsLen⟩)
              hBpos hwf.1 Sb hSbSum
          rcases Finset.card_eq_three.mp hCard3 with ⟨i1, i2, i3, h12, h13, h23, hSbEq⟩
          have h1mem : assign i1 = b := by
            have hm : i1 ∈ Sb := by rw [hSbEq]; simp
            exact (Finset.mem_filter.mp hm).2
          have h2mem : assign i2 = b := by
            have hm : i2 ∈ Sb := by rw [hSbEq]; simp
            exact (Finset.mem_filter.mp hm).2
          have h3mem : assign i3 = b := by
            have hm : i3 ∈ Sb := by rw [hSbEq]; simp
            exact (Finset.mem_filter.mp hm).2
          rw [hSbEq, Finset.sum_insert (by simp [h12, h13]),
            Finset.sum_insert (by simp [h23]), Finset.sum_singleton] at hSbSum
          let q1 := ws[i1.1]'(hwsLen.symm ▸ i1.2) / S
          let r1 := ws[i1.1]'(hwsLen.symm ▸ i1.2) % S
          let q2 := ws[i2.1]'(hwsLen.symm ▸ i2.2) / S
          let r2 := ws[i2.1]'(hwsLen.symm ▸ i2.2) % S
          let q3 := ws[i3.1]'(hwsLen.symm ▸ i3.2) / S
          let r3 := ws[i3.1]'(hwsLen.symm ▸ i3.2) % S
          have hqSet : ∀ i : Fin (3 * m),
              (ws[i.1]'(hwsLen.symm ▸ i.2) / S = 11 ∨
               ws[i.1]'(hwsLen.symm ▸ i.2) / S = 12 ∨
               ws[i.1]'(hwsLen.symm ▸ i.2) / S = 17) ∧
              ws[i.1]'(hwsLen.symm ▸ i.2) % S < M := by
            intro i
            rcases hwsDecomp i with ⟨_, hq, _, hr⟩ | ⟨_, hq, _, hr⟩ | ⟨_, hq, _, hr⟩
            · exact ⟨Or.inl hq, hr⟩
            · exact ⟨Or.inr (Or.inl hq), hr⟩
            · exact ⟨Or.inr (Or.inr hq), hr⟩
          have hdm1 : ws[i1.1]'(hwsLen.symm ▸ i1.2) = r1 + S * q1 := by
            have := Nat.div_add_mod (ws[i1.1]'(hwsLen.symm ▸ i1.2)) S
            dsimp only [q1, r1]; omega
          have hdm2 : ws[i2.1]'(hwsLen.symm ▸ i2.2) = r2 + S * q2 := by
            have := Nat.div_add_mod (ws[i2.1]'(hwsLen.symm ▸ i2.2)) S
            dsimp only [q2, r2]; omega
          have hdm3 : ws[i3.1]'(hwsLen.symm ▸ i3.2) = r3 + S * q3 := by
            have := Nat.div_add_mod (ws[i3.1]'(hwsLen.symm ▸ i3.2)) S
            dsimp only [q3, r3]; omega
          have hCombined : (r1 + r2 + r3) + S * (q1 + q2 + q3) = inst.target + S * 40 := by
            have : r1 + S * q1 + (r2 + S * q2 + (r3 + S * q3)) =
                (r1 + r2 + r3) + S * (q1 + q2 + q3) := by ring
            omega
          have hrLt : r1 + r2 + r3 < S := by
            have h1 := (hqSet i1).2; have h2 := (hqSet i2).2; have h3 := (hqSet i3).2
            omega
          have hqr := (mul_add_eq_iff hrLt (by omega : inst.target < S)).mp hCombined
          have hTiers := tier_sum_40_unique (hqSet i1).1 (hqSet i2).1 (hqSet i3).1 hqr.2
          -- Helper to extract the `X`/`Y`/`Z` index from whichever of `i1, i2, i3` has quotient 11/12/17.
          have hGetXOf11 : ∀ i : Fin (3 * m),
              ws[i.1]'(hwsLen.symm ▸ i.2) / S = 11 →
              ∃ ix : Fin m, i = idxX ix ∧ ws[i.1]'(hwsLen.symm ▸ i.2) % S =
                inst.xs[ix.1]'(inst.hxs.symm ▸ ix.2) := by
            intro i hq
            rcases hwsDecomp i with ⟨h1, _, hr, _⟩ | ⟨_, hq', _, _⟩ | ⟨_, hq', _, _⟩
            · exact ⟨⟨i.1, h1⟩, Fin.ext rfl, hr⟩
            · omega
            · omega
          have hGetYOf12 : ∀ i : Fin (3 * m),
              ws[i.1]'(hwsLen.symm ▸ i.2) / S = 12 →
              ∃ iy : Fin m, i = idxY iy ∧ ws[i.1]'(hwsLen.symm ▸ i.2) % S =
                inst.ys[iy.1]'(inst.hys.symm ▸ iy.2) := by
            intro i hq
            rcases hwsDecomp i with ⟨_, hq', _, _⟩ | ⟨⟨h1, h2⟩, _, hr, _⟩ | ⟨_, hq', _, _⟩
            · omega
            · exact ⟨⟨i.1 - m, by omega⟩, Fin.ext (by simp [idxY]; omega), hr⟩
            · omega
          have hGetZOf17 : ∀ i : Fin (3 * m),
              ws[i.1]'(hwsLen.symm ▸ i.2) / S = 17 →
              ∃ iz : Fin m, i = idxZ iz ∧ ws[i.1]'(hwsLen.symm ▸ i.2) % S =
                inst.zs[iz.1]'(inst.hzs.symm ▸ iz.2) := by
            intro i hq
            rcases hwsDecomp i with ⟨_, hq', _, _⟩ | ⟨_, hq', _, _⟩ | ⟨h1, _, hr, _⟩
            · omega
            · omega
            · exact ⟨⟨i.1 - 2 * m, by omega⟩, Fin.ext (by simp [idxZ]; omega), hr⟩
          -- All 6 permutations of `(11, 12, 17)` across `(i1, i2, i3)` close uniformly.
          rcases hTiers with ⟨h11, h12, h17⟩
          rcases h11 with h1_11 | h2_11 | h3_11 <;>
            rcases h12 with h1_12 | h2_12 | h3_12 <;>
            rcases h17 with h1_17 | h2_17 | h3_17
          all_goals
            first
            | omega
            | (rcases hGetXOf11 _ (by assumption) with ⟨ix, hix, hrx⟩
               rcases hGetYOf12 _ (by assumption) with ⟨iy, hiy, hry⟩
               rcases hGetZOf17 _ (by assumption) with ⟨iz, hiz, hrz⟩
               refine ⟨ix, iy, iz, by rwa [← hix], by rwa [← hiy], by rwa [← hiz], ?_⟩
               change inst.xs[ix.1]'(inst.hxs.symm ▸ ix.2) + inst.ys[iy.1]'(inst.hys.symm ▸ iy.2) +
                 inst.zs[iz.1]'(inst.hzs.symm ▸ iz.2) = inst.target
               omega)
        choose xBin yBin zBin hxB hyB hzB hSumB using hBinTriple
        -- `xBin`, `yBin`, `zBin` are surjective (hence bijective) on `Fin m`!
        have hxInj : Function.Injective xBin := fun b₁ b₂ h => by
          rw [← hxB b₁, ← hxB b₂, h]
        have hyInj : Function.Injective yBin := fun b₁ b₂ h => by
          rw [← hyB b₁, ← hyB b₂, h]
        have hzInj : Function.Injective zBin := fun b₁ b₂ h => by
          rw [← hzB b₁, ← hzB b₂, h]
        let ex := Equiv.ofBijective xBin (Finite.injective_iff_bijective.mp hxInj)
        let ey := Equiv.ofBijective yBin (Finite.injective_iff_bijective.mp hyInj)
        let ez := Equiv.ofBijective zBin (Finite.injective_iff_bijective.mp hzInj)
        refine ⟨fun i => ey (ex.symm i), fun i => ez (ex.symm i),
          ey.bijective.comp ex.symm.bijective, ez.bijective.comp ex.symm.bijective, fun i => ?_⟩
        have h := hSumB (ex.symm i)
        have hxi : xBin (ex.symm i) = i := ex.apply_symm_apply i
        simpa [ey, ez, hxi] using h
    · simp only [reduceN3DMTo3Part, hm, hsum, ↓reduceDIte]
      constructor
      · intro hYes
        exact absurd (n3dmYes_sum_eq hYes) hsum
      · intro hNo
        exact absurd hNo canonicalNoThreePart_not_yes

/-- Size and **linear numerical magnitude (`maxVal ≤ 161 * (maxVal_in + 1)`)** bounds for
Stage 3 (`reduceN3DMTo3Part`). -/
theorem reduceN3DMTo3Part_bounds (inst : N3DMInst) :
    (reduceN3DMTo3Part inst).m ≤ inst.m + 2 ∧
    threePartProblem.maxVal (reduceN3DMTo3Part inst) ≤
      161 * (n3dmProblem.maxVal inst + 1) := by
  have hlistMax_le : ∀ (l : List Nat) (f : Nat → Nat) (B : Nat),
      (∀ x ∈ l, f x ≤ B) → listMax (l.map f) ≤ B := by
    intro l f B hf
    induction l with
    | nil => simp [listMax]
    | cons x xs ih =>
        simp only [List.map_cons, listMax]
        exact max_le (hf x (List.mem_cons_self ..))
          (ih fun y hy => hf y (List.mem_cons_of_mem _ hy))
  have hlistMax_append : ∀ l₁ l₂ : List Nat,
      listMax (l₁ ++ l₂) = max (listMax l₁) (listMax l₂) := by
    intro l₁ l₂
    induction l₁ with
    | nil => simp [listMax]
    | cons a as ih => simp [listMax, ih, max_assoc]
  by_cases hm : inst.m = 0
  · simp only [reduceN3DMTo3Part, hm, ↓reduceDIte, threePartProblem, listMax]
    exact ⟨by omega, by simp; omega⟩
  · by_cases hsum : inst.xs.sum + inst.ys.sum + inst.zs.sum = inst.m * inst.target
    · simp only [reduceN3DMTo3Part, hm, hsum, ↓reduceDIte, threePartProblem]
      set M := threePartShiftM inst
      set S := threePartShiftS inst
      have hM : M = n3dmProblem.maxVal inst + 1 := rfl
      have hS : S = 4 * M := rfl
      refine ⟨by omega, max_le ?_ ?_⟩
      · have hT : inst.target ≤ n3dmProblem.maxVal inst := by
          simp only [n3dmProblem]; exact Nat.le_max_left _ _
        omega
      · rw [hlistMax_append, hlistMax_append]
        refine max_le (max_le ?_ ?_) ?_
        · exact hlistMax_le _ _ _ fun x hx => by
            have := le_listMax hx
            have hxM : x ≤ n3dmProblem.maxVal inst := by
              simp only [n3dmProblem]; omega
            omega
        · exact hlistMax_le _ _ _ fun y hy => by
            have := le_listMax hy
            have hyM : y ≤ n3dmProblem.maxVal inst := by
              simp only [n3dmProblem]; omega
            omega
        · exact hlistMax_le _ _ _ fun z hz => by
            have := le_listMax hz
            have hzM : z ≤ n3dmProblem.maxVal inst := by
              simp only [n3dmProblem]; omega
            omega
    · simp only [reduceN3DMTo3Part, hm, hsum, ↓reduceDIte, canonicalNoThreePart,
        threePartProblem, listMax]
      refine ⟨by omega, ?_⟩
      simp; omega

/-! ## Section 5: End-to-End `3-SAT → 3-PARTITION` Polynomial-Value Reduction -/

/-- Composed reduction `3-SAT → N3DM`. -/
def reduce3SATToN3DM (φ : Formula3SAT) : N3DMInst :=
  reduce3DMToN3DM (reduce3SATTo3DM φ)

/-- Composed reduction `3-SAT → 3-PARTITION`. -/
def reduce3SATTo3Part (φ : Formula3SAT) : ThreePartInst :=
  reduceN3DMTo3Part (reduce3SATToN3DM φ)

/-- **Garey–Johnson Strong `NP`-Completeness Reduction (`gj78_3sat_to_3partition_poly_val`):**
For every `3-CNF` formula `φ`:
1. `Satisfiable3SAT φ ↔ ThreePartYes (reduce3SATTo3Part φ)` (exact equivalence),
2. `ThreePartWellFormed (reduce3SATTo3Part φ)` (`B/4 < a_i < B/2` and `∑ a_i = m · B`),
3. `threePartProblem.bitLen (reduce3SATTo3Part φ) ≤ 72 * φ.size ^ 4 + 10` (polynomial size),
4. `threePartProblem.maxVal (reduce3SATTo3Part φ) ≤ 161 * (36 * φ.size ^ 4) ^ 4 + 161`
   (strictly **polynomial numerical magnitude** `O(φ.size ^ 16)`!). -/
theorem gj78_3sat_to_3partition_poly_val (φ : Formula3SAT) :
    (Satisfiable3SAT φ ↔ ThreePartYes (reduce3SATTo3Part φ)) ∧
    ThreePartWellFormed (reduce3SATTo3Part φ) ∧
    threePartProblem.bitLen (reduce3SATTo3Part φ) ≤ 72 * φ.size ^ 4 + 10 ∧
    threePartProblem.maxVal (reduce3SATTo3Part φ) ≤ 161 * (36 * φ.size ^ 4) ^ 4 + 161 := by
  have h1 := reduce3SATTo3DM_iff φ
  have h2 := reduce3DMToN3DM_iff (reduce3SATTo3DM φ)
  have h3 := reduceN3DMTo3Part_iff (reduce3SATToN3DM φ)
  have hwf := reduceN3DMTo3Part_wellFormed (reduce3SATToN3DM φ)
  have hb1 := reduce3SATTo3DM_size_le φ
  have hb2 := reduce3DMToN3DM_bounds (reduce3SATTo3DM φ)
  have hb3 := reduceN3DMTo3Part_bounds (reduce3SATToN3DM φ)
  have hs1 : 1 ≤ φ.size := by simp [Formula3SAT.size]
  have hsq4 : φ.size ^ 2 ≤ φ.size ^ 4 := Nat.pow_le_pow_right hs1 (by omega)
  have h1_4 : 1 ≤ φ.size ^ 4 := Nat.one_le_pow 4 _ hs1
  refine ⟨h1.trans (h2.trans h3), hwf, ?_, ?_⟩
  · simp only [threePartProblem, reduce3SATTo3Part]
    have hm1 := hb1.2
    have hm2 := hb2.1
    have hm3 := hb3.1
    change 3 * (reduceN3DMTo3Part (reduce3SATToN3DM φ)).m + 1 ≤ 72 * φ.size ^ 4 + 10
    dsimp only [reduce3SATToN3DM] at hm3 ⊢
    omega
  · have hrad : 2 * (reduce3SATTo3DM φ).triples.length + 2 * (reduce3SATTo3DM φ).m + 16 ≤
        36 * φ.size ^ 4 := by
      omega
    have hpow : (2 * (reduce3SATTo3DM φ).triples.length + 2 * (reduce3SATTo3DM φ).m + 16) ^ 4 ≤
        (36 * φ.size ^ 4) ^ 4 := Nat.pow_le_pow_left hrad 4
    have hmaxN : n3dmProblem.maxVal (reduce3SATToN3DM φ) ≤ (36 * φ.size ^ 4) ^ 4 :=
      Nat.le_trans hb2.2 hpow
    calc threePartProblem.maxVal (reduce3SATTo3Part φ)
        ≤ 161 * (n3dmProblem.maxVal (reduce3SATToN3DM φ) + 1) := hb3.2
      _ ≤ 161 * ((36 * φ.size ^ 4) ^ 4 + 1) := Nat.mul_le_mul_left 161 (Nat.add_le_add_right hmaxN 1)
      _ = 161 * (36 * φ.size ^ 4) ^ 4 + 161 := by ring

/-- Polynomial-magnitude bound of `reduce3SATTo3Part φ` expressed directly in terms of its
own output bit-length `threePartProblem.bitLen (reduce3SATTo3Part φ)`:
for every `3-SAT` formula `φ`, `maxVal ≤ (161 * 20⁴) * (bitLen + 1)⁴` (`O(L⁴)`). -/
theorem reduce3SATTo3Part_maxVal_le_poly_outBitLen (φ : Formula3SAT) :
    threePartProblem.maxVal (reduce3SATTo3Part φ) ≤
      (⟨161 * 20 ^ 4, 4⟩ : Poly).eval (threePartProblem.bitLen (reduce3SATTo3Part φ)) := by
  set d := reduce3SATTo3DM φ
  set n3 := reduce3DMToN3DM d
  set tp := reduceN3DMTo3Part n3
  have hb3 := reduceN3DMTo3Part_bounds n3
  have hMaxN3 : n3dmProblem.maxVal n3 ≤ (20 * (n3.m + 1)) ^ 4 := by
    by_cases hm0 : d.m = 0
    · have hn3Eq : n3 = ⟨0, [], [], [], 0, rfl, rfl, rfl⟩ := by simp [n3, reduce3DMToN3DM, hm0]
      rw [hn3Eq]
      exact Nat.zero_le _
    · by_cases hcov : threeDMCovered d = true
      · by_cases hT : 0 < d.triples.length
        · have hcovP := (decide_eq_true_eq).mp hcov
          have hmLeT : d.m ≤ d.triples.length := by
            let f : Fin d.m → Fin d.triples.length := fun a => Classical.choose (hcovP a).1
            have hfinj : Function.Injective f := fun a₁ a₂ h => by
              have h1 : (d.triples[(f a₁).1]).1 = a₁ := Classical.choose_spec (hcovP a₁).1
              have h2 : (d.triples[(f a₂).1]).1 = a₂ := Classical.choose_spec (hcovP a₂).1
              have htr : (d.triples[(f a₁).1]).1 = (d.triples[(f a₂).1]).1 :=
                congrArg (fun t : Fin d.triples.length => (d.triples[t.1]).1) h
              exact h1.symm.trans (htr.trans h2)
            simpa using Fintype.card_le_of_injective f hfinj
          have hn3m : n3.m = 3 * d.triples.length := by
            simp [n3, reduce3DMToN3DM, hm0, hcov, hT]
          have hrad : 2 * d.triples.length + 2 * d.m + 16 ≤ 20 * (n3.m + 1) := by omega
          exact Nat.le_trans (reduce3DMToN3DM_bounds d).2 (Nat.pow_le_pow_left hrad 4)
        · have hn3Eq : n3 = canonicalNoN3DM := by simp [n3, reduce3DMToN3DM, hm0, hcov, hT]
          rw [hn3Eq]; decide
      · have hn3Eq : n3 = canonicalNoN3DM := by simp [n3, reduce3DMToN3DM, hm0, hcov]
        rw [hn3Eq]; decide
  by_cases hm0 : n3.m = 0
  · have htpEq : tp = ⟨0, [], 1, rfl⟩ := by simp [tp, reduceN3DMTo3Part, hm0]
    change threePartProblem.maxVal tp ≤ (⟨161 * 20 ^ 4, 4⟩ : Poly).eval (threePartProblem.bitLen tp)
    rw [htpEq]; decide
  · by_cases hsum : n3.xs.sum + n3.ys.sum + n3.zs.sum = n3.m * n3.target
    · have htpm : tp.m = n3.m := by simp [tp, reduceN3DMTo3Part, hm0, hsum]
      have hbl : n3.m + 1 ≤ threePartProblem.bitLen tp + 1 := by
        simp only [threePartProblem, htpm]; omega
      have hstrict : n3.m + 2 ≤ threePartProblem.bitLen tp + 1 := by
        simp only [threePartProblem, htpm]; omega
      have hpow_lt : (n3.m + 1) ^ 4 + 1 ≤ (threePartProblem.bitLen tp + 1) ^ 4 := by
        have hlt1 : (n3.m + 1) ^ 4 < (n3.m + 2) ^ 4 :=
          Nat.pow_lt_pow_left (by omega) (by omega)
        have hle2 : (n3.m + 2) ^ 4 ≤ (threePartProblem.bitLen tp + 1) ^ 4 :=
          Nat.pow_le_pow_left hstrict 4
        omega
      have h3 : n3dmProblem.maxVal n3 + 1 ≤
          20 ^ 4 * (threePartProblem.bitLen tp + 1) ^ 4 := by
        have h20 : 1 ≤ 20 ^ 4 := by decide
        have hmul : (20 * (n3.m + 1)) ^ 4 + 1 ≤ 20 ^ 4 * (threePartProblem.bitLen tp + 1) ^ 4 := by
          rw [Nat.mul_pow]
          nlinarith
        omega
      calc threePartProblem.maxVal tp
          ≤ 161 * (n3dmProblem.maxVal n3 + 1) := hb3.2
        _ ≤ 161 * (20 ^ 4 * (threePartProblem.bitLen tp + 1) ^ 4) := Nat.mul_le_mul_left 161 h3
        _ = (⟨161 * 20 ^ 4, 4⟩ : Poly).eval (threePartProblem.bitLen tp) := by
            simp only [Poly.eval]; ring
    · have htpEq : tp = canonicalNoThreePart := by simp [tp, reduceN3DMTo3Part, hm0, hsum]
      change threePartProblem.maxVal tp ≤ (⟨161 * 20 ^ 4, 4⟩ : Poly).eval (threePartProblem.bitLen tp)
      rw [htpEq]; decide

end PNP.GJ78StrongNP
