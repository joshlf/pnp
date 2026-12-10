/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GIP21ExpanderXORAndColoringCore
import PNP.QueryTFNPProofComplexityResBridge

/-!
# GIP '21 Pseudodeterministic Tree-Resolution & Random Tree-Resolution (`psTreeRes`)

This module formalizes Section 5.2 of Shafi Goldwasser, Russell Impagliazzo, Toniann Pitassi, and
Rahul Santhanam (*"On the Pseudo-Deterministic Query Complexity of NP Search Problems"*, *CCC
2021*, LIPIcs Vol. 200, Art. 36, pp. 36:1–36:22, `https://doi.org/10.4230/LIPIcs.CCC.2021.36`),
incorporating the verified repairs `[GIP21-E5]` and `[GIP21-E6]`:

1. **Decision-Tree Leaf Equivalence & `psTreeRes` (`Theorem 19(4)`, `Definition 20`):**
   - Decision-tree leaf count `dtLeaves`, path-deduplicating pruning `dtPrune`, leaf-preserving
     `TreeResProof ↔ QueryDT` equivalence (`treeRes_leaves_iff_queryDT`), and `PsTreeResProof`.
2. **5-Way Majority Amplification & `a ⊕ b` Twin-XOR Lifting (`[GIP21-E5]`):**
   - Kernel-checked 3-way failure vs. 5-way success witness (`gip21_e5_majority_witness`:
     `7/27 > 1/4` vs. `17/81 < 1/4`) and 5-way majority decision-tree combiner `psTreeRes_amp5`
     (`dtLeaves ≤ s ^ 5`, error `≤ 17 / 81`).
   - Replaces the broken `g(a, b) = a ∨ b` gadget with `g(a, b) = a ⊕ b`
     (`twinLiftMatrix M : F2Matrix (6 * n) (2 * n)`), mapping every twin restriction
     `ρ : Fin n → Fin 4` to the shifted expander system `M · y = b ⊕ M · c` while bounding path
     survival by `(3/4)^w` (`card_twin_survives_le_threshold`, doubleton `2/4 < 9/16`).
3. **`Random TreeRes` & Theorem 22 Separation (`Definition 21`, `[GIP21-E6]`):**
   - `RandomTreeResAtom`, `RandomTreeResRefutation`, `t = 5` block-boost MGF Chernoff subsampling
     (`exists_block_boost_tuples`, `(3/4)^5 = 243/1024 < 1/4`, `q = 8000 * n`), `blockBoostDPLL`,
     and **`theorem22_random_vs_psTreeRes_separation`** (`O(n)` vs. `2^{Ω(√n)}`).

## References

- Shafi Goldwasser, Russell Impagliazzo, Toniann Pitassi, and Rahul Santhanam (2021), *On the
  Pseudo-Deterministic Query Complexity of NP Search Problems*, *36th Computational Complexity
  Conference (CCC 2021)*, LIPIcs Vol. 200, Art. 36, pp. 36:1–36:22,
  `https://doi.org/10.4230/LIPIcs.CCC.2021.36`.
-/

set_option autoImplicit false

namespace PNP.GIP21PseudodetTreeResCore

open scoped BigOperators Classical
open Finset

open PNP.FiniteSearch (Assignment)
open PNP.QueryTFNP (QueryDT)
open PNP.DeterministicQueryLiftingCore (dtDepth)
open PNP.RandomizedQueryAndCommCore (FinDist RandDT)
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2Dot f2MatVec)
open PNP.DAGResolutionWidthSize (cnfWidth xorList parityClausesAux parityClausesAux_eval)
open PNP.AC02FregeWRPBarrier (rowSupport f2LinearSystemCNF f2LinearSystemCNF_eval_iff
  f2LinearSystemCNF_width_le)
open PNP.ABSRWGenerator (HasBoundedRowWeight IsBoundaryExpander rowSupport_nodup
  mem_rowSupport_iff)
open PNP.PigeonholeTreeResolution (Lit Clause CNF PartialAssign emptyAssign assignSet
  assignSet_self assignSet_ne TreeResTree TreeResProof DPLLTree DPLLRefutation
  treeResToDPLL_leaves_le dpllToTreeRes_leaves_le)
open PNP.QueryTFNPBridge (queryDTToDPLL queryDTToDPLL_valid)
open PNP.GIP21PseudodetSearchAndFind1Core
open PNP.GIP21ExpanderXORAndColoringCore

/-! ## Section 1: `psTreeRes`, `Random TreeRes`, and Theorem 22 (`[GIP21-E5..E6]`) -/

section PsTreeResAndRandomTreeRes

/-- Kernel-checked `[GIP21-E5]` majority-amplification witness: 3-way majority fails (`7/27 > 1/4`)
while 5-way majority succeeds (`17/81 < 1/4`). -/
theorem gip21_e5_majority_witness : 4 * 7 > 27 ∧ 4 * 17 < 81 := by decide

/-- Kernel-checked `[GIP21-E6]` `t = 5` block-boost witnesses: `(3/4)^5 = 243/1024 < 1/4` and
the MGF Chernoff ratio at `u = 16/15` satisfies `(5201/5120)^4 * (15/16) < 999/1000`. -/
theorem gip21_e6_block_boost_witness :
    4 * 3 ^ 5 < 4 ^ 5 ∧ 5201 ^ 4 * 15 * 1000 < 5120 ^ 4 * 16 * 999 := by decide

/-- Helper: `4 * (999 / 1000 : ℝ) ^ 2000 < 1` via `Real.add_one_le_exp`. -/
private theorem four_mul_999_1000_pow_2000_lt_one :
    (4 : ℝ) * (999 / 1000 : ℝ) ^ 2000 < 1 := by
  have h1 : (999 / 1000 : ℝ) ≤ Real.exp (-1 / 1000) := by
    have := Real.add_one_le_exp (-1 / 1000 : ℝ)
    linarith
  have hpow : (999 / 1000 : ℝ) ^ 2000 ≤ Real.exp (-2) := by
    calc (999 / 1000 : ℝ) ^ 2000
        ≤ (Real.exp (-1 / 1000)) ^ 2000 := pow_le_pow_left₀ (by norm_num) h1 2000
      _ = Real.exp (2000 * (-1 / 1000)) := by rw [← Real.exp_nat_mul]; norm_num
      _ = Real.exp (-2) := by norm_num
  have h4 : (4 : ℝ) < Real.exp 2 := by
    have hhalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      have := Real.add_one_le_exp (1 / 2 : ℝ)
      linarith
    have hpow4 : (3 / 2 : ℝ) ^ 4 ≤ Real.exp 2 := by
      calc (3 / 2 : ℝ) ^ 4 ≤ (Real.exp (1 / 2)) ^ 4 := pow_le_pow_left₀ (by norm_num) hhalf 4
        _ = Real.exp (4 * (1 / 2)) := by rw [← Real.exp_nat_mul]; norm_num
        _ = Real.exp 2 := by norm_num
    have h81 : (4 : ℝ) < (3 / 2 : ℝ) ^ 4 := by norm_num
    exact lt_of_lt_of_le h81 hpow4
  calc (4 : ℝ) * (999 / 1000 : ℝ) ^ 2000
      ≤ 4 * Real.exp (-2) := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ < Real.exp 2 * Real.exp (-2) := mul_lt_mul_of_pos_right h4 (Real.exp_pos _)
    _ = 1 := by rw [← Real.exp_add]; simp

/-- Number of leaves of a Boolean decision tree `QueryDT (Fin n) Bool Out`. -/
def dtLeaves {n : Nat} {Out : Type} : QueryDT (Fin n) Bool Out → Nat
  | .leaf _ => 1
  | .branch _ k => dtLeaves (k false) + dtLeaves (k true)

/-- Every `QueryDT` has at least `1` leaf. -/
theorem one_le_dtLeaves {n : Nat} {Out : Type} (t : QueryDT (Fin n) Bool Out) :
    1 ≤ dtLeaves t := by
  induction t with
  | leaf _ => exact Nat.le_refl 1
  | branch _ k ih => dsimp only [dtLeaves]; have := ih false; omega

/-- Leaf count of `dtBind t₁ k` is bounded by `dtLeaves t₁ * L₂` whenever every continuation `k o`
has at most `L₂` leaves. -/
theorem dtBind_leaves_le {n : Nat} {Out₁ Out₂ : Type}
    (t₁ : QueryDT (Fin n) Bool Out₁) (k : Out₁ → QueryDT (Fin n) Bool Out₂) {L₂ : Nat}
    (hk : ∀ o, dtLeaves (k o) ≤ L₂) :
    dtLeaves (dtBind t₁ k) ≤ dtLeaves t₁ * L₂ := by
  induction t₁ with
  | leaf o => simpa [dtBind, dtLeaves] using hk o
  | branch v c ih =>
      dsimp only [dtBind, dtLeaves]
      have h0 := ih false
      have h1 := ih true
      rw [Nat.add_mul]
      omega

/-- Exact node-count / leaf-count identity for `TreeResTree`: `t.size = 2 * t.leaves - 1`, hence
`t.leaves ≤ t.size ≤ 2 * t.leaves`. -/
theorem treeResTree_size_le_two_mul_leaves {n : Nat} (t : TreeResTree n) :
    t.leaves ≤ t.size ∧ t.size ≤ 2 * t.leaves := by
  have hexact : t.size + 1 = 2 * t.leaves := by
    induction t with
    | leaf _ => rfl
    | resolve _ _ l r ihL ihR =>
        simp only [TreeResTree.leaves, TreeResTree.size]
        omega
  have hl := t.one_le_leaves
  omega

/-- Path-deduplicating pruning of a `QueryDT` under partial assignment `ρ`: eliminates repeated
queries to variables already fixed along the current root-to-leaf path. -/
def dtPrune {n : Nat} {Out : Type} (ρ : PartialAssign n) :
    QueryDT (Fin n) Bool Out → QueryDT (Fin n) Bool Out
  | .leaf o => .leaf o
  | .branch v k =>
      match ρ v with
      | some b => dtPrune ρ (k b)
      | none => .branch v fun b => dtPrune (assignSet ρ v b) (k b)

/-- Predicate stating that no variable is queried twice along any root-to-leaf path of `t`,
and no variable already fixed in `ρ` is queried in `t`. -/
def dtNoRepeat {n : Nat} {Out : Type} (ρ : PartialAssign n) :
    QueryDT (Fin n) Bool Out → Prop
  | .leaf _ => True
  | .branch v k => ρ v = none ∧ ∀ b, dtNoRepeat (assignSet ρ v b) (k b)

/-- `dtPrune ρ t` satisfies `dtNoRepeat ρ`. -/
theorem dtPrune_noRepeat {n : Nat} {Out : Type} (ρ : PartialAssign n)
    (t : QueryDT (Fin n) Bool Out) : dtNoRepeat ρ (dtPrune ρ t) := by
  induction t generalizing ρ with
  | leaf _ => trivial
  | branch v k ih =>
      simp only [dtPrune]
      cases hrv : ρ v with
      | some b => exact ih b ρ
      | none => exact ⟨hrv, fun b => ih b (assignSet ρ v b)⟩

/-- `dtPrune` never increases leaf count. -/
theorem dtPrune_leaves_le {n : Nat} {Out : Type} (ρ : PartialAssign n)
    (t : QueryDT (Fin n) Bool Out) : dtLeaves (dtPrune ρ t) ≤ dtLeaves t := by
  induction t generalizing ρ with
  | leaf _ => exact Nat.le_refl 1
  | branch v k ih =>
      simp only [dtPrune, dtLeaves]
      cases hrv : ρ v with
      | some b =>
          dsimp only
          cases b
          · exact (ih false ρ).trans (Nat.le_add_right _ _)
          · exact (ih true ρ).trans (Nat.le_add_left _ _)
      | none =>
          dsimp only [dtLeaves]
          have h0 := ih false (assignSet ρ v false)
          have h1 := ih true (assignSet ρ v true)
          omega

/-- `dtPrune` preserves evaluation on every assignment `x` consistent with `ρ`. -/
theorem dtPrune_eval {n : Nat} {Out : Type} (ρ : PartialAssign n)
    (t : QueryDT (Fin n) Bool Out) (x : Assignment n)
    (hagree : ∀ v b, ρ v = some b → x v = b) :
    (dtPrune ρ t).eval x = t.eval x := by
  induction t generalizing ρ with
  | leaf _ => rfl
  | branch v k ih =>
      simp only [dtPrune, QueryDT.eval]
      cases hrv : ρ v with
      | some b =>
          dsimp only
          rw [hagree v b hrv]
          exact ih b ρ hagree
      | none =>
          dsimp only [QueryDT.eval]
          refine ih (x v) (assignSet ρ v (x v)) fun u b hu => ?_
          by_cases huv : u = v
          · subst huv
            rw [assignSet_self] at hu
            exact Option.some.inj hu
          · rw [assignSet_ne ρ huv] at hu
            exact hagree u b hu

/-- `dtPrune` never increases query cost `dtCost` on any assignment `x` consistent with `ρ`. -/
theorem dtPrune_cost_le {n : Nat} {Out : Type} (ρ : PartialAssign n)
    (t : QueryDT (Fin n) Bool Out) (x : Assignment n)
    (hagree : ∀ v b, ρ v = some b → x v = b) :
    dtCost (dtPrune ρ t) x ≤ dtCost t x := by
  induction t generalizing ρ with
  | leaf _ => exact Nat.le_refl 0
  | branch v k ih =>
      simp only [dtPrune, dtCost]
      cases hrv : ρ v with
      | some b =>
          dsimp only
          rw [hagree v b hrv]
          have := ih b ρ hagree; omega
      | none =>
          dsimp only [dtCost]
          have h1 := ih (x v) (assignSet ρ v (x v)) fun u b hu => by
            by_cases huv : u = v
            · subst huv; rw [assignSet_self] at hu; exact Option.some.inj hu
            · rw [assignSet_ne ρ huv] at hu; exact hagree u b hu
          omega

/-- A `dtNoRepeat` tree never queries any variable fixed in `ρ`, and has `dtCost t x = (dtQueries t x).card`,
hence `dtCost t x ≤ n` when `ρ = emptyAssign n`. -/
theorem dtNoRepeat_cost_eq_queries_card {n : Nat} {Out : Type} (ρ : PartialAssign n)
    (t : QueryDT (Fin n) Bool Out) (hnr : dtNoRepeat ρ t) (x : Assignment n) :
    dtCost t x = (dtQueries t x).card ∧ ∀ v ∈ dtQueries t x, ρ v = none := by
  induction t generalizing ρ with
  | leaf _ => simp [dtCost, dtQueries]
  | branch v k ih =>
      obtain ⟨hrv, hsub⟩ := hnr
      obtain ⟨hcost, hnone⟩ := ih (x v) (assignSet ρ v (x v)) (hsub (x v))
      have hv_nin : v ∉ dtQueries (k (x v)) x := by
        intro hv
        have := hnone v hv
        rw [assignSet_self] at this
        cases this
      refine ⟨?_, ?_⟩
      · dsimp only [dtCost, dtQueries]
        rw [Finset.card_insert_of_notMem hv_nin, hcost]
        omega
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hrv
        · have huv : u ≠ v := fun h => hv_nin (h ▸ hu')
          have := hnone u hu'
          rwa [assignSet_ne ρ huv] at this

/-- Every pruned tree `dtPrune (emptyAssign n) t` makes at most `n` queries on every input `x`. -/
theorem dtPrune_empty_cost_le_n {n : Nat} {Out : Type} (t : QueryDT (Fin n) Bool Out)
    (x : Assignment n) : dtCost (dtPrune (emptyAssign n) t) x ≤ n := by
  have h1 := (dtNoRepeat_cost_eq_queries_card (emptyAssign n) _
    (dtPrune_noRepeat (emptyAssign n) t) x).1
  rw [h1]
  exact (Finset.card_le_univ _).trans (by simp)

/-- Compile a `DPLLTree n` into a `QueryDT (Fin n) Bool (Fin cnf.length)` returning the index
of each falsified clause in `cnf` (preserving exact leaf count). -/
def dpllToQueryDT {n : Nat} (cnf : CNF n) (hne : 0 < cnf.length) :
    DPLLTree n → QueryDT (Fin n) Bool (Fin cnf.length)
  | .falsified c =>
      let idx := cnf.findIdx fun c' => decide (c' = c)
      if h : idx < cnf.length then .leaf ⟨idx, h⟩ else .leaf ⟨0, hne⟩
  | .branch v l r =>
      .branch v fun b => if b then dpllToQueryDT cnf hne r else dpllToQueryDT cnf hne l

/-- `dpllToQueryDT` preserves exact leaf count. -/
theorem dpllToQueryDT_leaves {n : Nat} (cnf : CNF n) (hne : 0 < cnf.length) (d : DPLLTree n) :
    dtLeaves (dpllToQueryDT cnf hne d) = d.leaves := by
  induction d with
  | falsified c => dsimp only [dpllToQueryDT, DPLLTree.leaves]; split_ifs <;> rfl
  | branch v l r ihL ihR =>
      simp only [dpllToQueryDT, dtLeaves, Bool.false_eq_true, ↓reduceIte, DPLLTree.leaves, ihL, ihR]

/-- Soundness of `dpllToQueryDT`: if `d` is valid for `cnf` under `ρ`, then on every extension `x`
of `ρ`, `(dpllToQueryDT cnf hne d).eval x` is an index of a clause in `cnf` falsified by `x`. -/
theorem dpllToQueryDT_correct {n : Nat} (cnf : CNF n) (hne : 0 < cnf.length)
    (d : DPLLTree n) (ρ : PartialAssign n) (hv : d.isValid cnf ρ = true)
    (x : Assignment n) (hagree : ∀ v b, ρ v = some b → x v = b) :
    cnf[((dpllToQueryDT cnf hne d).eval x).val].eval x = false := by
  induction d generalizing ρ with
  | falsified c =>
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨hmem, hfals⟩ := hv
      have hidx : cnf.findIdx (fun c' => decide (c' = c)) < cnf.length :=
        List.findIdx_lt_length_of_exists ⟨c, hmem, decide_eq_true rfl⟩
      have hget : cnf[cnf.findIdx (fun c' => decide (c' = c))] = c :=
        of_decide_eq_true (List.findIdx_getElem (w := hidx))
      dsimp only [dpllToQueryDT]
      simp only [hidx, ↓reduceDIte, QueryDT.eval, hget]
      cases hc : c.eval x with
      | false => rfl
      | true =>
          obtain ⟨l, hl, hlt⟩ := (Clause.eval_eq_true_iff c x).mp hc
          have hρl := (PNP.PigeonholeTreeResolution.Clause.falsifiedBy_iff ρ c).mp hfals l hl
          have hxv := hagree l.var (!l.sign) hρl
          dsimp only [Lit.eval] at hlt
          rw [hxv] at hlt
          cases l.sign <;> simp at hlt
  | branch v l r ihL ihR =>
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨hrv, hvl⟩, hvr⟩ := hv
      dsimp only [dpllToQueryDT, QueryDT.eval]
      by_cases hxv : x v = true
      · simp only [hxv, ↓reduceIte]
        refine ihR (assignSet ρ v true) hvr fun u b hu => ?_
        by_cases huv : u = v
        · subst huv; rw [assignSet_self] at hu; rw [hxv, Option.some.inj hu]
        · rw [assignSet_ne ρ huv] at hu; exact hagree u b hu
      · have hxf : x v = false := Bool.eq_false_iff.mpr hxv
        simp only [hxf, Bool.false_eq_true, ↓reduceIte]
        refine ihL (assignSet ρ v false) hvl fun u b hu => ?_
        by_cases huv : u = v
        · subst huv; rw [assignSet_self] at hu; rw [hxf, Option.some.inj hu]
        · rw [assignSet_ne ρ huv] at hu; exact hagree u b hu

/-- **GIP '21 Theorem 19(4) (Leaf-Preserving `TreeRes` ↔ `CNF` Search Decision Tree Equivalence):**
For any unsatisfiable CNF `cnf` (`0 < cnf.length`), `cnf` admits a `TreeResProof cnf` with at most
`s` leaves if and only if `cnfSearchRel cnf hunsat` is solved by a deterministic `QueryDT` with at
most `s` leaves. -/
theorem treeRes_leaves_iff_queryDT {n s : Nat} (cnf : CNF n) (hunsat : cnf.Unsatisfiable) :
    (∃ p : TreeResProof cnf, p.tree.leaves ≤ s) ↔
    (∃ t : QueryDT (Fin n) Bool (Fin cnf.length),
      dtLeaves t ≤ s ∧ ∀ x : Assignment n, cnf[(t.eval x).val].eval x = false) := by
  have hne : 0 < cnf.length := by
    cases h : cnf with
    | nil =>
        have hf := hunsat (fun _ => false)
        rw [h] at hf; simp [CNF.eval] at hf
    | cons _ _ => simp
  constructor
  · rintro ⟨p, hp⟩
    let d := p.toDPLL
    refine ⟨dpllToQueryDT cnf hne d.tree, ?_, ?_⟩
    · rw [dpllToQueryDT_leaves]
      exact (treeResToDPLL_leaves_le p.tree (emptyAssign n)).trans hp
    · intro x
      exact dpllToQueryDT_correct cnf hne d.tree (emptyAssign n) d.valid x fun _ _ h => by cases h
  · rintro ⟨t, ht_leaves, hsol⟩
    have hq_leaves : ∀ (ρ : PartialAssign n) (u : QueryDT (Fin n) Bool (Fin cnf.length)),
        (queryDTToDPLL cnf u ρ).leaves ≤ dtLeaves u := by
      intro ρ u
      induction u generalizing ρ with
      | leaf _ => exact Nat.le_refl 1
      | branch v k ih =>
          dsimp only [queryDTToDPLL, dtLeaves]
          cases ρ v with
          | some b =>
              cases b
              · exact (ih false ρ).trans (Nat.le_add_right _ _)
              · exact (ih true ρ).trans (Nat.le_add_left _ _)
          | none =>
              dsimp only [DPLLTree.leaves]
              have h0 := ih false (assignSet ρ v false)
              have h1 := ih true (assignSet ρ v true)
              omega
    let dref : DPLLRefutation cnf :=
      ⟨queryDTToDPLL cnf t (emptyAssign n),
        queryDTToDPLL_valid cnf t (emptyAssign n) fun f _ => hsol f⟩
    refine ⟨dref.toTreeRes, ?_⟩
    exact (dpllToTreeRes_leaves_le _ _).trans ((hq_leaves _ t).trans ht_leaves)

/-- **Pseudodeterministic Tree-Resolution Refutation (GIP '21 Definition 20):**
a randomized decision tree `T` for `cnfSearchRel cnf hunsat` (error `≤ 1 / 3` against a valid
canonical falsified-clause solver `canon`) in which every tree in the support of `T` has leaf count
at most `s` (equivalently `TreeRes` size `≤ 2 * s`). -/
structure PsTreeResProof {n : Nat} (cnf : CNF n) (hunsat : cnf.Unsatisfiable) (s : Nat) where
  canon : Assignment n → Fin cnf.length
  canon_valid : ∀ x : Assignment n, cnf[(canon x).val].eval x = false
  dist : RandDT n (Fin cnf.length)
  leaves_le : ∀ e ∈ dist.entries, dtLeaves e.2 ≤ s
  err_le : ∀ x : Assignment n, dist.fnErrProb canon x ≤ 1 / 3

/-- 5-way majority combiner on arbitrary decidable output type `Out`: returns any element appearing
at least 3 times among `(y0, y1, y2, y3, y4)`, or `y0` otherwise. -/
def maj5 {Out : Type} [DecidableEq Out] (y0 y1 y2 y3 y4 : Out) : Out :=
  let ys := [y0, y1, y2, y3, y4]
  if 3 ≤ ys.count y0 then y0
  else if 3 ≤ ys.count y1 then y1
  else if 3 ≤ ys.count y2 then y2
  else y0

/-- If at least 3 of `(y0, y1, y2, y3, y4)` equal `c`, then `maj5 y0 y1 y2 y3 y4 = c`. -/
theorem maj5_eq_of_three {Out : Type} [DecidableEq Out] {y0 y1 y2 y3 y4 c : Out}
    (h : 3 ≤ ([y0, y1, y2, y3, y4].count c)) : maj5 y0 y1 y2 y3 y4 = c := by
  dsimp only [maj5]
  have huniq : ∀ z : Out, 3 ≤ ([y0, y1, y2, y3, y4].count z) → z = c := by
    intro z hz
    by_contra hne
    have hsum : [y0, y1, y2, y3, y4].count z + [y0, y1, y2, y3, y4].count c ≤ 5 := by
      have hgen : ∀ L : List Out, L.count z + L.count c ≤ L.length := by
        intro L
        induction L with
        | nil => simp
        | cons a rest ih =>
            simp only [List.count_cons, List.length_cons]
            by_cases h1 : a = z
            · subst h1
              have h2 : (a == c) = false := beq_eq_false_iff_ne.mpr hne
              simp [h2]; omega
            · have h1b : (a == z) = false := beq_eq_false_iff_ne.mpr h1
              by_cases h2 : a = c
              · subst h2; simp [h1b]; omega
              · have h2b : (a == c) = false := beq_eq_false_iff_ne.mpr h2
                simp [h1b, h2b]; omega
      exact hgen [y0, y1, y2, y3, y4]
    omega
  split_ifs with h0 h1 h2
  · exact huniq y0 h0
  · exact huniq y1 h1
  · exact huniq y2 h2
  · exfalso
    have hn0 : y0 ≠ c := fun he => h0 (he ▸ h)
    have hn1 : y1 ≠ c := fun he => h1 (he ▸ h)
    have hn2 : y2 ≠ c := fun he => h2 (he ▸ h)
    have hn3 : (y3 == c) = false ∨ (y3 == c) = true := by cases (y3 == c) <;> simp
    have hn4 : (y4 == c) = false ∨ (y4 == c) = true := by cases (y4 == c) <;> simp
    rcases hn3 with h3 | h3 <;> rcases hn4 with h4 | h4 <;>
      simp only [List.count_cons, List.count_nil, beq_eq_false_iff_ne.mpr hn0,
        beq_eq_false_iff_ne.mpr hn1, beq_eq_false_iff_ne.mpr hn2, h3, h4,
        Bool.false_eq_true, ↓reduceIte] at h <;> omega

/-- 5-fold sequential majority tree combining five decision trees `t0, t1, t2, t3, t4`. -/
def maj5Tree {n : Nat} {Out : Type} [DecidableEq Out]
    (t0 t1 t2 t3 t4 : QueryDT (Fin n) Bool Out) : QueryDT (Fin n) Bool Out :=
  dtBind t0 fun y0 =>
    dtBind t1 fun y1 =>
      dtBind t2 fun y2 =>
        dtBind t3 fun y3 =>
          dtBind t4 fun y4 => .leaf (maj5 y0 y1 y2 y3 y4)

/-- Evaluation of `maj5Tree` is `maj5` of the five tree evaluations. -/
theorem maj5Tree_eval {n : Nat} {Out : Type} [DecidableEq Out]
    (t0 t1 t2 t3 t4 : QueryDT (Fin n) Bool Out) (x : Assignment n) :
    (maj5Tree t0 t1 t2 t3 t4).eval x =
      maj5 (t0.eval x) (t1.eval x) (t2.eval x) (t3.eval x) (t4.eval x) := by
  simp [maj5Tree, dtBind_eval, QueryDT.eval]

/-- Leaf count of `maj5Tree` is at most `s ^ 5` when each component tree has at most `s` leaves. -/
theorem maj5Tree_leaves_le {n s : Nat} {Out : Type} [DecidableEq Out]
    {t0 t1 t2 t3 t4 : QueryDT (Fin n) Bool Out}
    (h0 : dtLeaves t0 ≤ s) (h1 : dtLeaves t1 ≤ s) (h2 : dtLeaves t2 ≤ s)
    (h3 : dtLeaves t3 ≤ s) (h4 : dtLeaves t4 ≤ s) :
    dtLeaves (maj5Tree t0 t1 t2 t3 t4) ≤ s ^ 5 := by
  have hs4 : ∀ y0 y1 y2 y3, dtLeaves (dtBind t4 fun y4 => .leaf (maj5 y0 y1 y2 y3 y4)) ≤ s := by
    intro y0 y1 y2 y3
    exact (dtBind_leaves_le t4 (fun y4 => .leaf (maj5 y0 y1 y2 y3 y4)) (L₂ := 1)
      fun _ => Nat.le_refl 1).trans (by simpa using h4)
  have hs3 : ∀ y0 y1 y2,
      dtLeaves (dtBind t3 fun y3 => dtBind t4 fun y4 => .leaf (maj5 y0 y1 y2 y3 y4)) ≤ s ^ 2 := by
    intro y0 y1 y2
    exact (dtBind_leaves_le t3 (fun y3 => dtBind t4 fun y4 => .leaf (maj5 y0 y1 y2 y3 y4))
      (L₂ := s) (hs4 y0 y1 y2)).trans ((Nat.mul_le_mul_right s h3).trans (by rw [sq]))
  have hs2 : ∀ y0 y1,
      dtLeaves (dtBind t2 fun y2 => dtBind t3 fun y3 =>
        dtBind t4 fun y4 => .leaf (maj5 y0 y1 y2 y3 y4)) ≤ s ^ 3 := by
    intro y0 y1
    exact (dtBind_leaves_le t2
      (fun y2 => dtBind t3 fun y3 => dtBind t4 fun y4 => .leaf (maj5 y0 y1 y2 y3 y4))
      (L₂ := s ^ 2) (hs3 y0 y1)).trans
      ((Nat.mul_le_mul_right (s ^ 2) h2).trans (by ring_nf; exact le_rfl))
  have hs1 : ∀ y0,
      dtLeaves (dtBind t1 fun y1 => dtBind t2 fun y2 => dtBind t3 fun y3 =>
        dtBind t4 fun y4 => .leaf (maj5 y0 y1 y2 y3 y4)) ≤ s ^ 4 := by
    intro y0
    exact (dtBind_leaves_le t1
      (fun y1 => dtBind t2 fun y2 => dtBind t3 fun y3 =>
        dtBind t4 fun y4 => .leaf (maj5 y0 y1 y2 y3 y4))
      (L₂ := s ^ 3) (hs2 y0)).trans
      ((Nat.mul_le_mul_right (s ^ 3) h1).trans (by ring_nf; exact le_rfl))
  exact (dtBind_leaves_le t0
    (fun y0 => dtBind t1 fun y1 => dtBind t2 fun y2 => dtBind t3 fun y3 =>
      dtBind t4 fun y4 => .leaf (maj5 y0 y1 y2 y3 y4))
    (L₂ := s ^ 4) hs1).trans
    ((Nat.mul_le_mul_right (s ^ 4) h0).trans (by ring_nf; exact le_rfl))

/-- Helper: sum over `List.flatMap` on `ℝ` lists. -/
private theorem list_sum_flatMap {α : Type} (L : List α) (f : α → List ℝ) :
    (L.flatMap f).sum = (L.map fun a => (f a).sum).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Product distribution of two `FinDist`s (independent sampling). -/
def finDistProd {α β : Type} (D₁ : FinDist α) (D₂ : FinDist β) : FinDist (α × β) where
  entries := D₁.entries.flatMap fun e₁ => D₂.entries.map fun e₂ => (e₁.1 * e₂.1, (e₁.2, e₂.2))
  nonneg := by
    intro e he
    rcases List.mem_flatMap.mp he with ⟨e₁, he₁, hmem⟩
    rcases List.mem_map.mp hmem with ⟨e₂, he₂, rfl⟩
    exact mul_nonneg (D₁.nonneg e₁ he₁) (D₂.nonneg e₂ he₂)
  sum_one := by
    rw [List.map_flatMap, list_sum_flatMap]
    have hinner : ∀ e₁ ∈ D₁.entries,
        ((D₂.entries.map fun e₂ => (e₁.1 * e₂.1, (e₁.2, e₂.2))).map Prod.fst).sum = e₁.1 := by
      intro e₁ _
      rw [List.map_map]; dsimp only [Function.comp_def]
      have hL : ∀ L : List (ℝ × β), (L.map fun e₂ => e₁.1 * e₂.1).sum = e₁.1 * (L.map Prod.fst).sum := by
        intro L; induction L with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      rw [hL, D₂.sum_one, mul_one]
    have hsum : (D₁.entries.map fun e₁ =>
        ((D₂.entries.map fun e₂ => (e₁.1 * e₂.1, (e₁.2, e₂.2))).map Prod.fst).sum).sum =
        (D₁.entries.map Prod.fst).sum := by
      congr 1; exact List.map_congr_left hinner
    rw [hsum, D₁.sum_one]

/-- Iterated expectation (Fubini identity) for `finDistProd`. -/
theorem finDistProd_expect {α β : Type} (D₁ : FinDist α) (D₂ : FinDist β) (f : α × β → ℝ) :
    (finDistProd D₁ D₂).expect f = D₁.expect fun a => D₂.expect fun b => f (a, b) := by
  dsimp only [FinDist.expect, finDistProd]
  rw [List.map_flatMap, list_sum_flatMap]
  congr 1
  refine List.map_congr_left fun e₁ _ => ?_
  rw [List.map_map]; dsimp only [Function.comp_def]
  have hL : ∀ L : List (ℝ × β),
      (L.map fun e₂ => e₁.1 * e₂.1 * f (e₁.2, e₂.2)).sum =
        e₁.1 * (L.map fun e₂ => e₂.1 * f (e₁.2, e₂.2)).sum := by
    intro L; induction L with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  exact hL D₂.entries

/-- Linear additivity of `FinDist.expect`. -/
theorem finDist_expect_add {α : Type} (D : FinDist α) (f g : α → ℝ) :
    D.expect (fun a => f a + g a) = D.expect f + D.expect g := by
  dsimp only [FinDist.expect]
  have hL : ∀ L : List (ℝ × α),
      (L.map fun e => e.1 * (f e.2 + g e.2)).sum =
        (L.map fun e => e.1 * f e.2).sum + (L.map fun e => e.1 * g e.2).sum := by
    intro L; induction L with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  exact hL D.entries

/-- Expectation of a constant function equals that constant. -/
theorem finDist_expect_const {α : Type} (D : FinDist α) (c : ℝ) :
    D.expect (fun _ => c) = c := by
  dsimp only [FinDist.expect]
  have hL : ∀ L : List (ℝ × α), (L.map fun e => e.1 * c).sum = (L.map Prod.fst).sum * c := by
    intro L; induction L with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hL, D.sum_one, one_mul]

/-- Expectation of a finite sum equals the finite sum of expectations. -/
theorem finDist_expect_finset_sum {α ι : Type} (D : FinDist α) (s : Finset ι) (f : ι → α → ℝ) :
    D.expect (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, D.expect (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using finDist_expect_const D 0
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [finDist_expect_add, ih]

/-- Nonnegativity of `FinDist.expect` on nonnegative functions. -/
theorem finDist_expect_nonneg {α : Type} (D : FinDist α) (f : α → ℝ)
    (hf : ∀ e ∈ D.entries, 0 ≤ f e.2) : 0 ≤ D.expect f := by
  have h := FinDist.expect_le_expect D (f := fun _ => (0 : ℝ)) (g := f) hf
  rwa [finDist_expect_const] at h

/-- Fubini swap of two finite-distribution expectations. -/
theorem finDist_expect_swap {α β : Type} (D₁ : FinDist α) (D₂ : FinDist β) (g : α → β → ℝ) :
    D₁.expect (fun a => D₂.expect fun b => g a b) =
      D₂.expect (fun b => D₁.expect fun a => g a b) := by
  dsimp only [FinDist.expect]
  have hsw : ∀ (L1 : List (ℝ × α)) (L2 : List (ℝ × β)),
      (L1.map fun e1 => e1.1 * (L2.map fun e2 => e2.1 * g e1.2 e2.2).sum).sum =
        (L2.map fun e2 => e2.1 * (L1.map fun e1 => e1.1 * g e1.2 e2.2).sum).sum := by
    intro L1
    induction L1 with
    | nil =>
        intro L2; simp only [List.map_nil, List.sum_nil, mul_zero]
        induction L2 with
        | nil => simp
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons, add_zero, ← ih]
    | cons e1 rest1 ih =>
        intro L2; simp only [List.map_cons, List.sum_cons, ih]; clear ih
        induction L2 with
        | nil => simp
        | cons e2 rest2 ih2 => simp only [List.map_cons, List.sum_cons] at ih2 ⊢; linarith
  exact hsw D₁.entries D₂.entries

/-- **5-Way Majority Amplification for `PsTreeResProof` (`[GIP21-E5]`):**
Amplifying a `1/3`-error `PsTreeResProof cnf hunsat s` by 5 independent trials reduces the
pseudodeterministic error to at most `17 / 81 < 1 / 4` while bounding every tree's leaf count
by `s ^ 5`. -/
theorem psTreeRes_amp5 {n s : Nat} {cnf : CNF n} {hunsat : cnf.Unsatisfiable}
    (P : PsTreeResProof cnf hunsat s) :
    ∃ D5 : RandDT n (Fin cnf.length),
      (∀ e ∈ D5.entries, dtLeaves e.2 ≤ s ^ 5) ∧
      (∀ x : Assignment n, D5.fnErrProb P.canon x ≤ 17 / 81) := by
  let D2 := finDistProd P.dist P.dist
  let D3 := finDistProd P.dist D2
  let D4 := finDistProd P.dist D3
  let D5p := finDistProd P.dist D4
  let D5 : RandDT n (Fin cnf.length) :=
    D5p.map fun ⟨t0, t1, t2, t3, t4⟩ => maj5Tree t0 t1 t2 t3 t4
  refine ⟨D5, ?_, ?_⟩
  · intro e he
    dsimp only [D5, FinDist.map] at he
    rcases List.mem_map.mp he with ⟨e', he', rfl⟩
    dsimp only [D5p, D4, D3, D2, finDistProd] at he'
    rcases List.mem_flatMap.mp he' with ⟨e0, he0, h1⟩
    rcases List.mem_map.mp h1 with ⟨e14, h14, rfl⟩
    rcases List.mem_flatMap.mp h14 with ⟨e1, he1, h2⟩
    rcases List.mem_map.mp h2 with ⟨e24, h24, rfl⟩
    rcases List.mem_flatMap.mp h24 with ⟨e2, he2, h3⟩
    rcases List.mem_map.mp h3 with ⟨e34, h34, rfl⟩
    rcases List.mem_flatMap.mp h34 with ⟨e3, he3, h4⟩
    rcases List.mem_map.mp h4 with ⟨e4, he4, rfl⟩
    exact maj5Tree_leaves_le (P.leaves_le e0 he0) (P.leaves_le e1 he1) (P.leaves_le e2 he2)
      (P.leaves_le e3 he3) (P.leaves_le e4 he4)
  · intro x
    let p : ℝ := P.dist.fnErrProb P.canon x
    let r : QueryDT (Fin n) Bool (Fin cnf.length) → ℝ :=
      fun t => if t.eval x = P.canon x then 0 else 1
    let q : QueryDT (Fin n) Bool (Fin cnf.length) → ℝ :=
      fun t => if t.eval x = P.canon x then 1 else 0
    have hr_exp : P.dist.expect r = p := by
      dsimp only [p, RandDT.fnErrProb, r]
      congr 1; funext t; congr 1
    have hq_exp : P.dist.expect q = 1 - p := by
      have hadd : P.dist.expect (fun t => q t + r t) = 1 := by
        have h1 : (fun t => q t + r t) = fun _ => (1 : ℝ) := by
          funext t; dsimp only [q, r]; split_ifs <;> norm_num
        rw [h1, finDist_expect_const]
      rw [finDist_expect_add, hr_exp] at hadd
      linarith
    have hp_nn : 0 ≤ p := by
      rw [← hr_exp]
      exact finDist_expect_nonneg P.dist r fun e _ => by dsimp only [r]; split_ifs <;> norm_num
    have hp_le : p ≤ 1 / 3 := P.err_le x
    -- Upper bound indicator of `maj5Tree ≠ canon x` by exact sum of 16 failure patterns (`≥ 3` errs).
    let failPat : QueryDT (Fin n) Bool (Fin cnf.length) ×
        (QueryDT (Fin n) Bool (Fin cnf.length) ×
        (QueryDT (Fin n) Bool (Fin cnf.length) ×
        (QueryDT (Fin n) Bool (Fin cnf.length) ×
        QueryDT (Fin n) Bool (Fin cnf.length)))) → ℝ := fun ⟨t0, t1, t2, t3, t4⟩ =>
      -- All 10 patterns of 3 failures + 5 patterns of 4 failures + 1 pattern of 5 failures.
      r t0 * r t1 * r t2 * q t3 * q t4 + r t0 * r t1 * q t2 * r t3 * q t4 +
      r t0 * r t1 * q t2 * q t3 * r t4 + r t0 * q t1 * r t2 * r t3 * q t4 +
      r t0 * q t1 * r t2 * q t3 * r t4 + r t0 * q t1 * q t2 * r t3 * r t4 +
      q t0 * r t1 * r t2 * r t3 * q t4 + q t0 * r t1 * r t2 * q t3 * r t4 +
      q t0 * r t1 * q t2 * r t3 * r t4 + q t0 * q t1 * r t2 * r t3 * r t4 +
      r t0 * r t1 * r t2 * r t3 * q t4 + r t0 * r t1 * r t2 * q t3 * r t4 +
      r t0 * r t1 * q t2 * r t3 * r t4 + r t0 * q t1 * r t2 * r t3 * r t4 +
      q t0 * r t1 * r t2 * r t3 * r t4 + r t0 * r t1 * r t2 * r t3 * r t4
    have hpt : ∀ e ∈ D5p.entries,
        (if (maj5Tree e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2).eval x = P.canon x
          then (0 : ℝ) else 1) ≤ failPat e.2 := by
      rintro ⟨_, t0, t1, t2, t3, t4⟩ _
      rw [maj5Tree_eval]
      dsimp only [failPat, r, q]
      by_cases h0 : t0.eval x = P.canon x <;>
        by_cases h1 : t1.eval x = P.canon x <;>
        by_cases h2 : t2.eval x = P.canon x <;>
        by_cases h3 : t3.eval x = P.canon x <;>
        by_cases h4 : t4.eval x = P.canon x <;>
        simp only [h0, h1, h2, h3, h4, ↓reduceIte]
      all_goals
        first
        | (split_ifs <;> norm_num; done)
        | (rw [maj5_eq_of_three (c := P.canon x)]
           · simp
           · simp only [List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte]
             try split_ifs
             all_goals omega)
    have hprod5 : ∀ (f0 f1 f2 f3 f4 : QueryDT (Fin n) Bool (Fin cnf.length) → ℝ),
        D5p.expect (fun ⟨t0, t1, t2, t3, t4⟩ => f0 t0 * f1 t1 * f2 t2 * f3 t3 * f4 t4) =
          P.dist.expect f0 * P.dist.expect f1 * P.dist.expect f2 *
            P.dist.expect f3 * P.dist.expect f4 := by
      intro f0 f1 f2 f3 f4
      dsimp only [D5p, D4, D3, D2]
      rw [finDistProd_expect]
      simp_rw [finDistProd_expect]
      have hfactor : ∀ (c : ℝ) (g : QueryDT (Fin n) Bool (Fin cnf.length) → ℝ),
          P.dist.expect (fun t => c * g t) = c * P.dist.expect g := fun c g =>
        FinDist.expect_const_mul P.dist c g
      have hmul_r : ∀ (c : ℝ) (g : QueryDT (Fin n) Bool (Fin cnf.length) → ℝ),
          P.dist.expect (fun t => g t * c) = P.dist.expect g * c := by
        intro c g
        have : (fun t => g t * c) = fun t => c * g t := funext fun t => mul_comm _ _
        rw [this, FinDist.expect_const_mul, mul_comm]
      simp_rw [hfactor]; simp_rw [hmul_r]
      simp_rw [hfactor]; simp_rw [hmul_r]
      simp_rw [hfactor]; simp_rw [hmul_r]
      simp_rw [hfactor]; simp_rw [hmul_r]
    have hexp_fail : D5p.expect failPat = 10 * p ^ 3 * (1 - p) ^ 2 + 5 * p ^ 4 * (1 - p) + p ^ 5 := by
      dsimp only [failPat]
      repeat rw [finDist_expect_add]
      repeat rw [hprod5]
      rw [hr_exp, hq_exp]
      ring
    have hD5_le : D5.fnErrProb P.canon x ≤ 10 * p ^ 3 * (1 - p) ^ 2 + 5 * p ^ 4 * (1 - p) + p ^ 5 := by
      dsimp only [RandDT.fnErrProb, D5]
      rw [FinDist.expect_map, ← hexp_fail]
      refine FinDist.expect_le_expect D5p (g := failPat) fun e he => ?_
      have := hpt e he
      convert this using 2
    have hpoly : (17 / 81 : ℝ) - (10 * p ^ 3 * (1 - p) ^ 2 + 5 * p ^ 4 * (1 - p) + p ^ 5) =
        (1 / 3 - p) * (17 / 27 + 17 / 9 * p + p ^ 2 * (17 / 3 - 13 * p + 6 * p ^ 2)) := by ring
    have hnonneg : 0 ≤ (1 / 3 - p) * (17 / 27 + 17 / 9 * p + p ^ 2 * (17 / 3 - 13 * p + 6 * p ^ 2)) := by
      refine mul_nonneg (by linarith) ?_
      have hinner : 0 ≤ 17 / 3 - 13 * p + 6 * p ^ 2 := by nlinarith
      nlinarith [sq_nonneg p]
    linarith

/-- **`a ⊕ b` Twin-Variable Lifted Matrix (`[GIP21-E5]`):**
Given `M : F2Matrix m n`, lifts each variable `v : Fin n` to twin pair `(2 * v, 2 * v + 1)`
in `Fin (2 * n)` via `g(a, b) = a ⊕ b`: `twinLiftMatrix M i j = M i (j / 2)`. -/
def twinLiftMatrix {m n : Nat} (M : F2Matrix m n) : F2Matrix m (2 * n) :=
  fun i j => M i ⟨j.val / 2, by omega⟩

/-- Twin-XOR projection `Assignment (2 * n) → Assignment n` sending `z` to `v ↦ z (2v) ⊕ z (2v+1)`. -/
def twinXor {n : Nat} (z : Assignment (2 * n)) : Assignment n :=
  fun v => xor (z ⟨2 * v.val, by omega⟩) (z ⟨2 * v.val + 1, by omega⟩)

/-- Helper: `f2Dot` of `twinLiftMatrix M i` on `z` equals `f2Dot (M i) (twinXor z)`. -/
theorem f2Dot_twinLiftMatrix {m n : Nat} (M : F2Matrix m n) (i : Fin m) (z : Assignment (2 * n)) :
    f2Dot (twinLiftMatrix M i) z = f2Dot (M i) (twinXor z) := by
  dsimp only [f2Dot]
  have hgen : ∀ (k : Nat) (hk : k ≤ n) (init : Bool),
      ((List.finRange (2 * k)).foldl
        (fun acc j => xor acc (twinLiftMatrix M i ⟨j.val, by omega⟩ && z ⟨j.val, by omega⟩))
        init) =
      ((List.finRange k).foldl
        (fun acc v => xor acc (M i ⟨v.val, by omega⟩ && twinXor z ⟨v.val, by omega⟩))
        init) := by
    intro k
    induction k with
    | zero => intro _ init; rfl
    | succ k ih =>
        intro hk init
        have hfr1 : List.finRange (k + 1) =
            (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
          rw [List.finRange_succ_last]
        have hfr2 : List.finRange (2 * (k + 1)) =
            ((List.finRange (2 * k)).map (fun j => (⟨j.val, by omega⟩ : Fin (2 * (k + 1))))) ++
            [⟨2 * k, by omega⟩, ⟨2 * k + 1, by omega⟩] := by
          apply List.ext_getElem
          · simp; omega
          · intro idx h1 h2
            have h1' : idx < 2 * (k + 1) := by simpa using h1
            simp only [List.getElem_finRange, List.getElem_append, List.length_map,
              List.length_finRange]
            split_ifs with hlt
            · simp
            · have hcase : idx - 2 * k = 0 ∨ idx - 2 * k = 1 := by omega
              rcases hcase with hc | hc <;> simp [hc, Fin.ext_iff] <;> omega
        rw [hfr1, hfr2, List.foldl_append, List.foldl_append, List.foldl_map, List.foldl_map]
        have heq := ih (by omega) init
        have hcast : ∀ y : Fin k, (Fin.castSucc y).val = y.val := fun _ => rfl
        simp only [hcast]
        rw [heq]
        simp only [List.foldl_cons, List.foldl_nil, twinLiftMatrix, Fin.val_last]
        have hd0 : (2 * k) / 2 = k := by omega
        have hd1 : (2 * k + 1) / 2 = k := by omega
        simp only [hd0, hd1]
        have htx : twinXor z ⟨k, by omega⟩ = xor (z ⟨2 * k, by omega⟩) (z ⟨2 * k + 1, by omega⟩) :=
          rfl
        rw [htx]
        cases M i ⟨k, by omega⟩ <;>
          cases z ⟨2 * k, by omega⟩ <;>
          cases z ⟨2 * k + 1, by omega⟩ <;>
          cases ((List.finRange k).foldl
            (fun acc v => xor acc (M i ⟨v.val, by omega⟩ && twinXor z ⟨v.val, by omega⟩))
            init) <;> rfl
  exact hgen n le_rfl false

/-- If `M` has row weight `≤ W`, then `twinLiftMatrix M` has row weight `≤ 2 * W`. -/
theorem twinLiftMatrix_rowWeight {m n W : Nat} {M : F2Matrix m n} (hwt : HasBoundedRowWeight M W) :
    HasBoundedRowWeight (twinLiftMatrix M) (2 * W) := by
  intro i
  rw [← List.toFinset_card_of_nodup (rowSupport_nodup _ i)]
  let S : Finset (Fin n) := (rowSupport M i).toFinset
  have hsub : (rowSupport (twinLiftMatrix M) i).toFinset ⊆
      (S ×ˢ (Finset.univ : Finset (Fin 2))).image
        (fun p => (⟨2 * p.1.val + p.2.val, by omega⟩ : Fin (2 * n))) := by
    intro j hj
    have hM : twinLiftMatrix M i j = true :=
      (mem_rowSupport_iff _ i j).mp (List.mem_toFinset.mp hj)
    refine Finset.mem_image.mpr ⟨(⟨j.val / 2, by omega⟩, ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩),
      Finset.mem_product.mpr ⟨List.mem_toFinset.mpr ((mem_rowSupport_iff M i _).mpr hM),
        Finset.mem_univ _⟩, Fin.ext (by dsimp; omega)⟩
  have hScard : S.card ≤ W := (List.toFinset_card_le _).trans (hwt i)
  calc (rowSupport (twinLiftMatrix M) i).toFinset.card
      ≤ ((S ×ˢ (Finset.univ : Finset (Fin 2))).image
          (fun p => (⟨2 * p.1.val + p.2.val, by omega⟩ : Fin (2 * n)))).card :=
        Finset.card_le_card hsub
    _ ≤ (S ×ˢ (Finset.univ : Finset (Fin 2))).card := Finset.card_image_le
    _ = S.card * 2 := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ ≤ 2 * W := by omega

/-- Linearity of `f2Dot` in the assignment argument: `f2Dot row (y ⊕ c) = f2Dot row y ⊕ f2Dot row c`. -/
theorem f2Dot_xor {n : Nat} (row : Fin n → Bool) (y c : Assignment n) :
    f2Dot row (fun v => xor (y v) (c v)) = xor (f2Dot row y) (f2Dot row c) := by
  dsimp only [f2Dot]
  have hgen : ∀ (L : List (Fin n)) (a₁ a₂ : Bool),
      L.foldl (fun acc v => xor acc (row v && xor (y v) (c v))) (xor a₁ a₂) =
        xor (L.foldl (fun acc v => xor acc (row v && y v)) a₁)
            (L.foldl (fun acc v => xor acc (row v && c v)) a₂) := by
    intro L
    induction L with
    | nil => intro _ _; rfl
    | cons v vs ih =>
        intro a₁ a₂
        simp only [List.foldl_cons]
        have hstep : xor (xor a₁ a₂) (row v && xor (y v) (c v)) =
            xor (xor a₁ (row v && y v)) (xor a₂ (row v && c v)) := by
          cases a₁ <;> cases a₂ <;> cases row v <;> cases y v <;> cases c v <;> rfl
        rw [hstep, ih]
  exact hgen (List.finRange n) false false

/-- Twin restriction `ρ : Fin n → Fin 4` (`0=(*,0), 1=(*,1), 2=(0,*), 3=(1,*)`) fixing one variable
in each twin pair `(2v, 2v+1)` and leaving the other free (`none`). -/
def twinRestrVal {n : Nat} (ρ : Fin n → Fin 4) (j : Fin (2 * n)) : Option Bool :=
  let r := ρ ⟨j.val / 2, by omega⟩
  if j.val % 2 = 0 then
    match r.val with
    | 2 => some false
    | 3 => some true
    | _ => none
  else
    match r.val with
    | 0 => some false
    | 1 => some true
    | _ => none

/-- Embedding `Assignment n → Assignment (2 * n)` under twin restriction `ρ : Fin n → Fin 4`. -/
def embedTwin {n : Nat} (ρ : Fin n → Fin 4) (y : Assignment n) : Assignment (2 * n) :=
  fun j =>
    match twinRestrVal ρ j with
    | some b => b
    | none => y ⟨j.val / 2, by omega⟩

/-- Constant parity shift `shiftBit ρ : Assignment n` induced by `ρ` (`true` iff `ρ v ∈ {1, 3}`). -/
def shiftBit {n : Nat} (ρ : Fin n → Fin 4) : Assignment n :=
  fun v => decide ((ρ v).val = 1 ∨ (ρ v).val = 3)

/-- Under `embedTwin ρ y`, the twin-XOR projection is literally `y ⊕ shiftBit ρ` (`[GIP21-E5]`). -/
theorem twinXor_embedTwin {n : Nat} (ρ : Fin n → Fin 4) (y : Assignment n) :
    twinXor (embedTwin ρ y) = fun v => xor (y v) (shiftBit ρ v) := by
  funext v
  dsimp only [twinXor, embedTwin, twinRestrVal, shiftBit]
  have h0d : (2 * v.val) / 2 = v.val := by omega
  have h1d : (2 * v.val + 1) / 2 = v.val := by omega
  have h0m : (2 * v.val) % 2 = 0 := by omega
  have h1m : (2 * v.val + 1) % 2 = 1 := by omega
  simp only [h0d, h1d, h0m, h1m, ↓reduceIte, Nat.one_ne_zero]
  rcases ρ v with ⟨_ | _ | _ | _ | n4, hlt4⟩
  · cases y v <;> rfl
  · cases y v <;> rfl
  · cases y v <;> rfl
  · cases y v <;> rfl
  · omega

/-- Restrict a `QueryDT (Fin (2 * n)) Bool Out` under twin restriction `ρ : Fin n → Fin 4`,
returning a `QueryDT (Fin n) Bool Out`. -/
def restrictTwinDT {n : Nat} {Out : Type} (ρ : Fin n → Fin 4) :
    QueryDT (Fin (2 * n)) Bool Out → QueryDT (Fin n) Bool Out
  | .leaf o => .leaf o
  | .branch j k =>
      match twinRestrVal ρ j with
      | some b => restrictTwinDT ρ (k b)
      | none => .branch ⟨j.val / 2, by omega⟩ fun bv => restrictTwinDT ρ (k bv)

/-- Evaluation of `restrictTwinDT ρ t` on `y` equals `t.eval (embedTwin ρ y)`. -/
theorem restrictTwinDT_eval {n : Nat} {Out : Type} (ρ : Fin n → Fin 4)
    (t : QueryDT (Fin (2 * n)) Bool Out) (y : Assignment n) :
    (restrictTwinDT ρ t).eval y = t.eval (embedTwin ρ y) := by
  induction t with
  | leaf _ => rfl
  | branch j k ih =>
      simp only [restrictTwinDT, QueryDT.eval, embedTwin]
      cases hrv : twinRestrVal ρ j with
      | some b => dsimp only; exact ih b
      | none => dsimp only [QueryDT.eval]; exact ih (y ⟨j.val / 2, by omega⟩)

/-- Root-to-leaf path list of a `QueryDT`: each entry is the list of `(var, val)` queries made
along that path (with total length `= dtLeaves t`). -/
def dtPaths {n : Nat} {Out : Type} :
    QueryDT (Fin n) Bool Out → List (List (Fin n × Bool))
  | .leaf _ => [[]]
  | .branch v k =>
      (dtPaths (k false)).map (fun p => (v, false) :: p) ++
      (dtPaths (k true)).map (fun p => (v, true) :: p)

/-- The number of paths in `dtPaths t` equals `dtLeaves t`. -/
theorem dtPaths_length {n : Nat} {Out : Type} (t : QueryDT (Fin n) Bool Out) :
    (dtPaths t).length = dtLeaves t := by
  induction t with
  | leaf _ => rfl
  | branch _ k ih =>
      simp only [dtPaths, dtLeaves, List.length_append, List.length_map, ih]

/-- Every path in `dtPaths t` of a `dtNoRepeat ρ` tree has `Nodup` variable coordinates disjoint
from `ρ`. -/
theorem dtPaths_nodup {n : Nat} {Out : Type} (ρ : PartialAssign n)
    (t : QueryDT (Fin n) Bool Out) (hnr : dtNoRepeat ρ t) :
    ∀ p ∈ dtPaths t, (p.map Prod.fst).Nodup ∧ ∀ q ∈ p, ρ q.1 = none := by
  induction t generalizing ρ with
  | leaf _ =>
      intro p hp
      rcases List.mem_singleton.mp hp with rfl
      exact ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | branch v k ih =>
      obtain ⟨hrv, hsub⟩ := hnr
      intro p hp
      simp only [dtPaths, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨p', hp', rfl⟩ | ⟨p', hp', rfl⟩
      · obtain ⟨hnd, hnone⟩ := ih false (assignSet ρ v false) (hsub false) p' hp'
        have hv_nin : v ∉ p'.map Prod.fst := by
          intro hm
          rcases List.mem_map.mp hm with ⟨q, hqp, rfl⟩
          have := hnone q hqp
          rw [assignSet_self] at this; cases this
        refine ⟨List.nodup_cons.mpr ⟨hv_nin, hnd⟩, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hqp
        · exact hrv
        · have huv : q.1 ≠ v := fun h => hv_nin (List.mem_map.mpr ⟨q, hqp, h⟩)
          have := hnone q hqp; rwa [assignSet_ne ρ huv] at this
      · obtain ⟨hnd, hnone⟩ := ih true (assignSet ρ v true) (hsub true) p' hp'
        have hv_nin : v ∉ p'.map Prod.fst := by
          intro hm
          rcases List.mem_map.mp hm with ⟨q, hqp, rfl⟩
          have := hnone q hqp
          rw [assignSet_self] at this; cases this
        refine ⟨List.nodup_cons.mpr ⟨hv_nin, hnd⟩, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hqp
        · exact hrv
        · have huv : q.1 ≠ v := fun h => hv_nin (List.mem_map.mpr ⟨q, hqp, h⟩)
          have := hnone q hqp; rwa [assignSet_ne ρ huv] at this

/-- Predicate: path `p` survives twin restriction `ρ` (no query `(j, val) ∈ p` is contradicted
by `twinRestrVal ρ j`). -/
def pathSurvivesTwin {n : Nat} (ρ : Fin n → Fin 4) (p : List (Fin (2 * n) × Bool)) : Prop :=
  ∀ q ∈ p, ∀ b, twinRestrVal ρ q.1 = some b → q.2 = b

/-- If `w ≤ dtDepth (restrictTwinDT ρ t)`, then there exists a path `p ∈ dtPaths t` of length `≥ w`
that survives `ρ`. -/
theorem exists_surviving_path_of_depth_ge {n : Nat} {Out : Type} (ρ : Fin n → Fin 4)
    (t : QueryDT (Fin (2 * n)) Bool Out) (w : Nat) (hw : w ≤ dtDepth (restrictTwinDT ρ t)) :
    ∃ p ∈ dtPaths t, w ≤ p.length ∧ pathSurvivesTwin ρ p := by
  induction t generalizing w with
  | leaf _ =>
      dsimp only [restrictTwinDT, dtDepth] at hw
      have hw0 : w = 0 := Nat.le_zero.mp hw
      subst hw0
      exact ⟨[], List.mem_singleton_self _, le_rfl, fun _ h => nomatch h⟩
  | branch j k ih =>
      simp only [restrictTwinDT] at hw
      cases hrv : twinRestrVal ρ j with
      | some b =>
          rw [hrv] at hw
          dsimp only at hw
          obtain ⟨p, hp, hlen, hsurv⟩ := ih b w hw
          refine ⟨(j, b) :: p, ?_, by simp; omega, ?_⟩
          · dsimp only [dtPaths]
            cases b
            · exact List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
            · exact List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
          · intro q hq b' hb'
            rcases List.mem_cons.mp hq with rfl | hqp
            · rw [hrv] at hb'; exact Option.some.inj hb'
            · exact hsurv q hqp b' hb'
      | none =>
          rw [hrv] at hw
          dsimp only [dtDepth] at hw
          have hmax : w - 1 ≤ max (dtDepth (restrictTwinDT ρ (k false)))
              (dtDepth (restrictTwinDT ρ (k true))) := by omega
          rcases le_max_iff.mp hmax with hL | hR
          · obtain ⟨p, hp, hlen, hsurv⟩ := ih false (w - 1) hL
            refine ⟨(j, false) :: p, List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩),
              by simp; omega, fun q hq b' hb' => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hqp
            · rw [hrv] at hb'; cases hb'
            · exact hsurv q hqp b' hb'
          · obtain ⟨p, hp, hlen, hsurv⟩ := ih true (w - 1) hR
            refine ⟨(j, true) :: p, List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩),
              by simp; omega, fun q hq b' hb' => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hqp
            · rw [hrv] at hb'; cases hb'
            · exact hsurv q hqp b' hb'

/-- **Exact Pure-`ℕ` Twin-Restriction Survival Count (`[GIP21-E5]`):**
For any path `p` over `Fin (2 * n)` with distinct variable coordinates (`(p.map Prod.fst).Nodup`),
the number of twin restrictions `ρ : Fin n → Fin 4` under which `p` survives satisfies
`#{ρ | pathSurvivesTwin ρ p} * 4 ^ p.length ≤ 4 ^ n * 3 ^ p.length`
(singleton factor `3/4`, doubleton factor `2/4 = 1/2 < 9/16 = (3/4)^2`). -/
theorem card_twin_survives_le {n : Nat} (p : List (Fin (2 * n) × Bool))
    (hnd : (p.map Prod.fst).Nodup) :
    (Finset.univ.filter fun ρ : Fin n → Fin 4 => pathSurvivesTwin ρ p).card * 4 ^ p.length ≤
      4 ^ n * 3 ^ p.length := by
  classical
  let twinOk (v : Fin n) (r : Fin 4) : Prop :=
    ∀ q ∈ p, q.1.val / 2 = v.val →
      (q.1.val % 2 = 0 → (r.val = 2 → q.2 = false) ∧ (r.val = 3 → q.2 = true)) ∧
      (q.1.val % 2 = 1 → (r.val = 0 → q.2 = false) ∧ (r.val = 1 → q.2 = true))
  let goodR (v : Fin n) : Finset (Fin 4) := Finset.univ.filter fun r : Fin 4 => twinOk v r
  let kv (v : Fin n) : Nat := (p.filter fun q => decide (q.1.val / 2 = v.val)).length
  have hiff : ∀ ρ : Fin n → Fin 4, pathSurvivesTwin ρ p ↔ ∀ v : Fin n, ρ v ∈ goodR v := by
    intro ρ
    constructor
    · intro h v
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hqp hdv => ?_⟩
      have hq := h q hqp
      dsimp only [twinRestrVal] at hq
      have hfin : (⟨q.1.val / 2, by omega⟩ : Fin n) = v := Fin.ext hdv
      rw [hfin] at hq
      constructor
      · intro hm0
        simp only [hm0, ↓reduceIte] at hq
        exact ⟨fun h2 => by rw [h2] at hq; exact hq false rfl,
               fun h3 => by rw [h3] at hq; exact hq true rfl⟩
      · intro hm1
        have hne0 : q.1.val % 2 ≠ 0 := by omega
        simp only [hne0, ↓reduceIte] at hq
        exact ⟨fun h0 => by rw [h0] at hq; exact hq false rfl,
               fun h1 => by rw [h1] at hq; exact hq true rfl⟩
    · intro h q hqp b hb
      let v : Fin n := ⟨q.1.val / 2, by omega⟩
      have hv := (Finset.mem_filter.mp (h v)).2 q hqp rfl
      dsimp only [twinRestrVal] at hb
      have hfin_eq : ρ ⟨q.1.val / 2, by omega⟩ = ρ v := rfl
      rw [hfin_eq] at hb
      by_cases hm0 : q.1.val % 2 = 0
      · simp only [hm0, ↓reduceIte] at hb
        have hpair := hv.1 hm0
        rcases hrv : ρ v with ⟨_ | _ | _ | _ | n4, hlt4⟩
        · rw [hrv] at hb; cases hb
        · rw [hrv] at hb; cases hb
        · rw [hrv] at hb; cases hb; exact hpair.1 (by simp [hrv])
        · rw [hrv] at hb; cases hb; exact hpair.2 (by simp [hrv])
        · omega
      · simp only [hm0, ↓reduceIte] at hb
        have hpair := hv.2 (by omega)
        rcases hrv : ρ v with ⟨_ | _ | _ | _ | n4, hlt4⟩
        · rw [hrv] at hb; cases hb; exact hpair.1 (by simp [hrv])
        · rw [hrv] at hb; cases hb; exact hpair.2 (by simp [hrv])
        · rw [hrv] at hb; cases hb
        · rw [hrv] at hb; cases hb
        · omega
  -- Exact cardinality of surviving restrictions is `∏ v : Fin n, (goodR v).card`.
  have hcard_prod : (Finset.univ.filter fun ρ : Fin n → Fin 4 => pathSurvivesTwin ρ p).card =
      ∏ v : Fin n, (goodR v).card := by
    have hbij : (Finset.univ.filter fun ρ : Fin n → Fin 4 => pathSurvivesTwin ρ p).card =
        Fintype.card (∀ v : Fin n, goodR v) := by
      refine Finset.card_bij
        (fun ρ hρ v => ⟨ρ v, (hiff ρ).mp (Finset.mem_filter.mp hρ).2 v⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => funext fun v => congrArg Subtype.val (congrFun h v))
        (fun τ _ => ⟨fun v => (τ v).val,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff _).mpr fun v => (τ v).property⟩,
          funext fun v => Subtype.ext rfl⟩)
    rw [hbij, Fintype.card_pi]
    exact Finset.prod_congr rfl fun v _ => Fintype.card_coe (goodR v)
  -- Sum of `kv v` across `v : Fin n` equals `p.length`.
  have hsum_kv : ∑ v : Fin n, kv v = p.length := by
    have hgen : ∀ L : List (Fin (2 * n) × Bool),
        (∑ v : Fin n, (L.filter fun q => decide (q.1.val / 2 = v.val)).length) = L.length := by
      intro L
      induction L with
      | nil => simp
      | cons q rest ih =>
          simp only [List.filter_cons, List.length_cons]
          have hsplit : ∀ v : Fin n,
              ((if decide (q.1.val / 2 = v.val) = true then
                q :: rest.filter fun x => decide (x.1.val / 2 = v.val)
              else rest.filter fun x => decide (x.1.val / 2 = v.val)).length) =
              (if v = ⟨q.1.val / 2, by omega⟩ then 1 else 0) +
                (rest.filter fun x => decide (x.1.val / 2 = v.val)).length := by
            intro v
            by_cases hveq : v = ⟨q.1.val / 2, by omega⟩
            · subst hveq; simp; omega
            · have hne : q.1.val / 2 ≠ v.val := fun h => hveq (Fin.ext h.symm)
              simp [hveq, hne]
          simp_rw [hsplit]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ih]
          simp only [Finset.mem_univ, ↓reduceIte]
          omega
    exact hgen p
  -- Per-coordinate inequality: `(goodR v).card * 4 ^ (kv v) ≤ 4 * 3 ^ (kv v)`.
  have hcoord : ∀ v : Fin n, (goodR v).card * 4 ^ kv v ≤ 4 * 3 ^ kv v := by
    intro v
    -- At most one `(2v, _)` and at most one `(2v+1, _)` appear in `p` by `hnd`.
    let j0 : Fin (2 * n) := ⟨2 * v.val, by omega⟩
    let j1 : Fin (2 * n) := ⟨2 * v.val + 1, by omega⟩
    have hnd_f : ((p.filter fun q => decide (q.1.val / 2 = v.val)).map Prod.fst).Nodup :=
      hnd.sublist (List.filter_sublist.map Prod.fst)
    let fs := ((p.filter fun q => decide (q.1.val / 2 = v.val)).map Prod.fst).toFinset
    have hsub_fs : fs ⊆ {j0, j1} := by
      intro j hj
      rcases List.mem_map.mp (List.mem_toFinset.mp hj) with ⟨q, hqf, rfl⟩
      have hdv : q.1.val / 2 = v.val := of_decide_eq_true (List.mem_filter.mp hqf).2
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, j0, j1]; omega
    have hkv_eq : kv v = fs.card := by
      dsimp only [kv, fs]; rw [List.toFinset_card_of_nodup hnd_f, List.length_map]
    have hkv_le : kv v ≤ 2 := by
      rw [hkv_eq]; exact (Finset.card_le_card hsub_fs).trans Finset.card_le_two
    have hmem_of_kv1 : 1 ≤ kv v → ∃ q ∈ p, q.1 = j0 ∨ q.1 = j1 := by
      intro h1
      have hne : (p.filter fun q => decide (q.1.val / 2 = v.val)) ≠ [] := by
        intro hnil; dsimp only [kv] at h1; rw [hnil] at h1; simp at h1
      obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hne
      have hdv : q.1.val / 2 = v.val := of_decide_eq_true (List.mem_filter.mp hq).2
      refine ⟨q, (List.mem_filter.mp hq).1, ?_⟩
      by_cases hm : q.1.val % 2 = 0
      · left; exact Fin.ext (by dsimp [j0]; omega)
      · right; exact Fin.ext (by dsimp [j1]; omega)
    have hmem_of_kv2 : kv v = 2 → (∃ b0, (j0, b0) ∈ p) ∧ (∃ b1, (j1, b1) ∈ p) := by
      intro h2
      have hcard_fs : fs.card = 2 := hkv_eq.symm.trans h2
      have hpair_card : ({j0, j1} : Finset (Fin (2 * n))).card = 2 :=
        Finset.card_pair (by simp [Fin.ext_iff, j0, j1])
      have heq_fs : fs = {j0, j1} := Finset.eq_of_subset_of_card_le hsub_fs (by omega)
      have hj0_mem : j0 ∈ fs := by rw [heq_fs]; simp
      have hj1_mem : j1 ∈ fs := by rw [heq_fs]; simp
      rcases List.mem_map.mp (List.mem_toFinset.mp hj0_mem) with ⟨q0, hq0, heq0⟩
      rcases List.mem_map.mp (List.mem_toFinset.mp hj1_mem) with ⟨q1, hq1, heq1⟩
      exact ⟨⟨q0.2, by rw [← heq0]; exact (List.mem_filter.mp hq0).1⟩,
             ⟨q1.2, by rw [← heq1]; exact (List.mem_filter.mp hq1).1⟩⟩
    have hcase : kv v = 0 ∨ kv v = 1 ∨ kv v = 2 := by omega
    rcases hcase with hk0 | hk1 | hk2
    · rw [hk0]; simp only [pow_zero, mul_one]
      exact (Finset.card_le_univ _).trans (by simp)
    · rw [hk1]; simp only [pow_one]
      obtain ⟨q, hqp, hq0 | hq1⟩ := hmem_of_kv1 (by omega)
      · -- At least one `r ∈ {2, 3}` is forbidden by `(j0, q.2)`.
        let badR : Fin 4 := if q.2 then 2 else 3
        have hnot : badR ∉ goodR v := by
          intro hm
          have hok := (Finset.mem_filter.mp hm).2 q hqp (by rw [hq0]; dsimp [j0]; omega)
          have hm0 : q.1.val % 2 = 0 := by rw [hq0]; dsimp [j0]; omega
          have hpair := hok.1 hm0
          cases hqb : q.2
          · simp only [badR, hqb, Bool.false_eq_true, ↓reduceIte] at hpair
            have := hpair.2 (by decide)
            cases this
          · simp only [badR, hqb, ↓reduceIte] at hpair
            have := hpair.1 (by decide)
            cases this
        have hsub : goodR v ⊆ Finset.univ.erase badR :=
          fun r hr => Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hr), Finset.mem_univ r⟩
        have hcard : (goodR v).card ≤ 3 :=
          (Finset.card_le_card hsub).trans (by simp)
        omega
      · let badR : Fin 4 := if q.2 then 0 else 1
        have hnot : badR ∉ goodR v := by
          intro hm
          have hok := (Finset.mem_filter.mp hm).2 q hqp (by rw [hq1]; dsimp [j1]; omega)
          have hm1 : q.1.val % 2 = 1 := by rw [hq1]; dsimp [j1]; omega
          have hpair := hok.2 hm1
          cases hqb : q.2
          · simp only [badR, hqb, Bool.false_eq_true, ↓reduceIte] at hpair
            have := hpair.2 (by decide)
            cases this
          · simp only [badR, hqb, ↓reduceIte] at hpair
            have := hpair.1 (by decide)
            cases this
        have hsub : goodR v ⊆ Finset.univ.erase badR :=
          fun r hr => Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hr), Finset.mem_univ r⟩
        have hcard : (goodR v).card ≤ 3 :=
          (Finset.card_le_card hsub).trans (by simp)
        omega
    · rw [hk2]
      obtain ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩⟩ := hmem_of_kv2 hk2
      let bad0 : Fin 4 := if b0 then 2 else 3
      let bad1 : Fin 4 := if b1 then 0 else 1
      have hne_b : bad0 ≠ bad1 := by cases b0 <;> cases b1 <;> decide
      have hnot0 : bad0 ∉ goodR v := by
        intro hm
        have hok := (Finset.mem_filter.mp hm).2 (j0, b0) hb0 (by dsimp [j0]; omega)
        have hpair := hok.1 (by dsimp [j0]; omega)
        cases b0 <;> simp [bad0] at hpair
      have hnot1 : bad1 ∉ goodR v := by
        intro hm
        have hok := (Finset.mem_filter.mp hm).2 (j1, b1) hb1 (by dsimp [j1]; omega)
        have hpair := hok.2 (by dsimp [j1]; omega)
        cases b1 <;> simp [bad1] at hpair
      have hsub : goodR v ⊆ (Finset.univ.erase bad0).erase bad1 :=
        fun r hr => Finset.mem_erase.mpr ⟨fun h => hnot1 (h ▸ hr),
          Finset.mem_erase.mpr ⟨fun h => hnot0 (h ▸ hr), Finset.mem_univ r⟩⟩
      have hcard : (goodR v).card ≤ 2 := by
        refine (Finset.card_le_card hsub).trans ?_
        have hm1 : bad1 ∈ (Finset.univ : Finset (Fin 4)).erase bad0 :=
          Finset.mem_erase.mpr ⟨hne_b.symm, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem hm1, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
      omega
  rw [hcard_prod, ← hsum_kv, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  calc ∏ v : Fin n, (goodR v).card * 4 ^ kv v
      ≤ ∏ v : Fin n, 4 * 3 ^ kv v := Finset.prod_le_prod fun v _ => hcoord v
    _ = (∏ _v : Fin n, 4) * ∏ v : Fin n, 3 ^ kv v := Finset.prod_mul_distrib
    _ = 4 ^ n * 3 ^ (∑ v : Fin n, kv v) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]

/-- Pure-`ℕ` survival count at threshold `w ≤ p.length`:
`#{ρ | pathSurvivesTwin ρ p} * 4 ^ w ≤ 4 ^ n * 3 ^ w`. -/
theorem card_twin_survives_le_threshold {n w : Nat} (p : List (Fin (2 * n) × Bool))
    (hnd : (p.map Prod.fst).Nodup) (hw : w ≤ p.length) :
    (Finset.univ.filter fun ρ : Fin n → Fin 4 => pathSurvivesTwin ρ p).card * 4 ^ w ≤
      4 ^ n * 3 ^ w := by
  have h1 := card_twin_survives_le p hnd
  have hpow : 3 ^ p.length * 4 ^ w ≤ 3 ^ w * 4 ^ p.length := by
    have hdiff : p.length = w + (p.length - w) := by omega
    rw [hdiff, Nat.pow_add, Nat.pow_add]
    have h34 : 3 ^ (p.length - w) ≤ 4 ^ (p.length - w) := Nat.pow_le_pow_left (by decide) _
    calc 3 ^ w * 3 ^ (p.length - w) * 4 ^ w
        = (3 ^ w * 4 ^ w) * 3 ^ (p.length - w) := by ring
      _ ≤ (3 ^ w * 4 ^ w) * 4 ^ (p.length - w) := Nat.mul_le_mul_left _ h34
      _ = 3 ^ w * (4 ^ w * 4 ^ (p.length - w)) := by ring
  have hmul : 4 ^ p.length *
      ((Finset.univ.filter fun ρ : Fin n → Fin 4 => pathSurvivesTwin ρ p).card * 4 ^ w) ≤
      4 ^ p.length * (4 ^ n * 3 ^ w) := by
    calc 4 ^ p.length *
          ((Finset.univ.filter fun ρ : Fin n → Fin 4 => pathSurvivesTwin ρ p).card * 4 ^ w)
        = ((Finset.univ.filter fun ρ : Fin n → Fin 4 => pathSurvivesTwin ρ p).card *
            4 ^ p.length) * 4 ^ w := by ring
      _ ≤ (4 ^ n * 3 ^ p.length) * 4 ^ w := Nat.mul_le_mul_right _ h1
      _ = 4 ^ n * (3 ^ p.length * 4 ^ w) := by ring
      _ ≤ 4 ^ n * (3 ^ w * 4 ^ p.length) := Nat.mul_le_mul_left _ hpow
      _ = 4 ^ p.length * (4 ^ n * 3 ^ w) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide : 0 < 4))

/-- **Random Tree-Resolution Atom (`Definition 21`):** a weighted pair `(E_i, w_i)` where `E_i` is
an auxiliary CNF and `w_i` is a `TreeResProof (F ++ E_i)`. -/
structure RandomTreeResAtom {N : Nat} (F : CNF N) where
  weight : ℝ
  weight_nonneg : 0 ≤ weight
  extra : CNF N
  proof : TreeResProof (F ++ extra)

/-- Literal size of a CNF formula (sum of clause lengths plus clause count). -/
def cnfLitSize {N : Nat} (cnf : CNF N) : Nat :=
  (cnf.map List.length).sum + cnf.length

/-- **Random Tree-Resolution Refutation (GIP '21 Definition 21):**
a probability distribution over pairs `(E_i, w_i)` refuting `F ++ E_i` in Tree-Resolution such
that every assignment `α ∈ {0, 1}^N` satisfies `E_i` with probability at least `3 / 4`. -/
structure RandomTreeResRefutation {N : Nat} (F : CNF N) where
  atoms : List (RandomTreeResAtom F)
  sum_one : (atoms.map RandomTreeResAtom.weight).sum = 1
  cover : ∀ α : Assignment N,
    (3 / 4 : ℝ) ≤ (atoms.map fun a => a.weight * if a.extra.eval α then 1 else 0).sum

/-- Total size `∑_i (|w_i| + size(E_i))` of a `RandomTreeResRefutation`. -/
def RandomTreeResRefutation.totalSize {N : Nat} {F : CNF N}
    (R : RandomTreeResRefutation F) : Nat :=
  (R.atoms.map fun a => a.proof.tree.size + cnfLitSize a.extra).sum

/-- Recursive CNF encoding `¬ ok(x)` over a finite variable list `V`: emits the forbidding clause
of length `V.length` for every assignment to `V` on which `ok` evaluates to `true`. -/
def blockBoostCNFAux {N : Nat} (ok : Assignment N → Bool) :
    List (Fin N) → Assignment N → Clause N → CNF N
  | [], a, acc => if ok a then [acc] else []
  | v :: vs, a, acc =>
      blockBoostCNFAux ok vs (Function.update a v false) (⟨v, true⟩ :: acc) ++
      blockBoostCNFAux ok vs (Function.update a v true) (⟨v, false⟩ :: acc)

/-- Every clause in `blockBoostCNFAux ok V a acc` has length `acc.length + V.length`, and there
are at most `2 ^ V.length` clauses. -/
theorem blockBoostCNFAux_size {N : Nat} (ok : Assignment N → Bool) :
    ∀ (V : List (Fin N)) (a : Assignment N) (acc : Clause N),
      (blockBoostCNFAux ok V a acc).length ≤ 2 ^ V.length ∧
      ∀ c ∈ blockBoostCNFAux ok V a acc, c.length = acc.length + V.length
  | [], a, acc => by
      dsimp only [blockBoostCNFAux]
      split_ifs
      · simp
      · simp
  | v :: vs, a, acc => by
      have ih0 := blockBoostCNFAux_size ok vs (Function.update a v false) (⟨v, true⟩ :: acc)
      have ih1 := blockBoostCNFAux_size ok vs (Function.update a v true) (⟨v, false⟩ :: acc)
      dsimp only [blockBoostCNFAux]
      constructor
      · rw [List.length_append, List.length_cons, Nat.pow_succ]
        omega
      · intro c hc
        rcases List.mem_append.mp hc with h0 | h1
        · have := ih0.2 c h0; simp only [List.length_cons] at this ⊢; omega
        · have := ih1.2 c h1; simp only [List.length_cons] at this ⊢; omega

/-- Helper: if `c` contains a literal `l` with `l.eval x = true`, then `c.eval x = true`. -/
private theorem blockBoostCNFAux_eval_true_of_acc {N : Nat} (ok : Assignment N → Bool) :
    ∀ (V : List (Fin N)) (a : Assignment N) (acc : Clause N) (x : Assignment N),
      acc.eval x = true → (blockBoostCNFAux ok V a acc).eval x = true
  | [], a, acc, x, hacc => by
      dsimp only [blockBoostCNFAux]
      split_ifs <;> simp [CNF.eval, hacc]
  | v :: vs, a, acc, x, hacc => by
      dsimp only [blockBoostCNFAux]
      rw [CNF.eval, List.all_append, Bool.and_eq_true]
      exact ⟨blockBoostCNFAux_eval_true_of_acc ok vs _ (⟨v, true⟩ :: acc) x (by simp [hacc]),
             blockBoostCNFAux_eval_true_of_acc ok vs _ (⟨v, false⟩ :: acc) x (by simp [hacc])⟩

/-- Clean semantic characterization of `blockBoostCNFAux` when `ok` depends only on a fixed set `S`:
if `a` agrees with `x` on `S \ V`, `acc.eval x = false`, and `V.Nodup`, then
`(blockBoostCNFAux ok V a acc).eval x = !(ok x)`. -/
theorem blockBoostCNFAux_eval_eq {N : Nat} (ok : Assignment N → Bool) (S : Finset (Fin N))
    (hok : ∀ x y : Assignment N, (∀ u ∈ S, x u = y u) → ok x = ok y) :
    ∀ (V : List (Fin N)) (a : Assignment N) (acc : Clause N) (x : Assignment N),
      V.Nodup → acc.eval x = false → (∀ u ∈ S, u ∉ V → a u = x u) →
      (blockBoostCNFAux ok V a acc).eval x = !(ok x)
  | [], a, acc, x, _, hacc, hagree => by
      have heq : ok a = ok x := hok a x fun u hu => hagree u hu (by simp)
      dsimp only [blockBoostCNFAux]
      rw [heq]
      cases ok x <;> simp [CNF.eval, hacc]
  | v :: vs, a, acc, x, hnd, hacc, hagree => by
      obtain ⟨hv_nin, hvs_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [blockBoostCNFAux]
      rw [CNF.eval, List.all_append]
      change ((blockBoostCNFAux ok vs (Function.update a v false) (⟨v, true⟩ :: acc)).eval x &&
          (blockBoostCNFAux ok vs (Function.update a v true) (⟨v, false⟩ :: acc)).eval x) = !(ok x)
      cases hxv : x v with
      | false =>
          have hright : (blockBoostCNFAux ok vs (Function.update a v true)
              (⟨v, false⟩ :: acc)).eval x = true :=
            blockBoostCNFAux_eval_true_of_acc ok vs _ _ x (by simp [Lit.eval, hxv])
          rw [hright, Bool.and_true]
          refine blockBoostCNFAux_eval_eq ok S hok vs (Function.update a v false) (⟨v, true⟩ :: acc)
            x hvs_nd (by simp [Lit.eval, hxv, hacc]) fun u huS huvs => ?_
          by_cases huv : u = v
          · subst huv; simp [hxv]
          · rw [Function.update_of_ne huv]
            exact hagree u huS fun hm => by
              rcases List.mem_cons.mp hm with rfl | h2
              · exact huv rfl
              · exact huvs h2
      | true =>
          have hleft : (blockBoostCNFAux ok vs (Function.update a v false)
              (⟨v, true⟩ :: acc)).eval x = true :=
            blockBoostCNFAux_eval_true_of_acc ok vs _ _ x (by simp [Lit.eval, hxv])
          rw [hleft, Bool.true_and]
          refine blockBoostCNFAux_eval_eq ok S hok vs (Function.update a v true) (⟨v, false⟩ :: acc)
            x hvs_nd (by simp [Lit.eval, hxv, hacc]) fun u huS huvs => ?_
          by_cases huv : u = v
          · subst huv; simp [hxv]
          · rw [Function.update_of_ne huv]
            exact hagree u huS fun hm => by
              rcases List.mem_cons.mp hm with rfl | h2
              · exact huv rfl
              · exact huvs h2

/-- Complete DPLL refutation tree for `F ++ blockBoostCNFAux ok V a acc` over variable list `V`. -/
def blockBoostDPLL {N : Nat} (ok : Assignment N → Bool) (findF : Assignment N → Clause N) :
    List (Fin N) → Assignment N → Clause N → DPLLTree N
  | [], a, acc => if ok a then .falsified acc else .falsified (findF a)
  | v :: vs, a, acc =>
      .branch v
        (blockBoostDPLL ok findF vs (Function.update a v false) (⟨v, true⟩ :: acc))
        (blockBoostDPLL ok findF vs (Function.update a v true) (⟨v, false⟩ :: acc))

/-- Exact leaf count `2 ^ V.length` for `blockBoostDPLL`. -/
theorem blockBoostDPLL_leaves {N : Nat} (ok : Assignment N → Bool) (findF : Assignment N → Clause N) :
    ∀ (V : List (Fin N)) (a : Assignment N) (acc : Clause N),
      (blockBoostDPLL ok findF V a acc).leaves = 2 ^ V.length
  | [], a, acc => by dsimp only [blockBoostDPLL]; split_ifs <;> rfl
  | v :: vs, a, acc => by
      dsimp only [blockBoostDPLL, DPLLTree.leaves]
      rw [blockBoostDPLL_leaves ok findF vs, blockBoostDPLL_leaves ok findF vs,
        List.length_cons, Nat.pow_succ]
      omega

/-- Strong validity invariant for `blockBoostDPLL` carrying `∀ u b, ρ u = some b → a u = b`. -/
theorem blockBoostDPLL_valid_of_agree {N : Nat} (F E : CNF N) (ok : Assignment N → Bool)
    (findF : Assignment N → Clause N) (S : Finset (Fin N)) :
    ∀ (V : List (Fin N)) (ρ : PartialAssign N) (a : Assignment N) (acc : Clause N),
      V.Nodup →
      (∀ u ∈ V, ρ u = none) →
      (∀ u b, ρ u = some b → a u = b) →
      (∀ u ∈ S, (∃ b, ρ u = some b) ∨ u ∈ V) →
      PNP.PigeonholeTreeResolution.Clause.falsifiedBy ρ acc = true →
      (∀ c ∈ blockBoostCNFAux ok V a acc, c ∈ E) →
      (∀ (ρ' : PartialAssign N) (a' : Assignment N),
        (∀ u ∈ S, ρ' u = some (a' u)) →
        ok a' = false →
        findF a' ∈ F ∧ PNP.PigeonholeTreeResolution.Clause.falsifiedBy ρ' (findF a') = true) →
      (blockBoostDPLL ok findF V a acc).isValid (F ++ E) ρ = true
  | [], ρ, a, acc, _, _, hagree, hcovS, hacc, hsubE, hfind => by
      dsimp only [blockBoostDPLL]
      cases hok : ok a with
      | true =>
          simp only [↓reduceIte, DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨List.mem_append_right F (hsubE acc (by simp [blockBoostCNFAux, hok])), hacc⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, DPLLTree.isValid, Bool.and_eq_true,
            decide_eq_true_eq]
          have hρS : ∀ u ∈ S, ρ u = some (a u) := by
            intro u hu
            rcases hcovS u hu with ⟨b, hb⟩ | hm
            · rw [hb, hagree u b hb]
            · cases hm
          have hf := hfind ρ a hρS hok
          exact ⟨List.mem_append_left E hf.1, hf.2⟩
  | v :: vs, ρ, a, acc, hnd, hnone, hagree, hcovS, hacc, hsubE, hfind => by
      obtain ⟨hv_nin, hvs_nd⟩ := List.nodup_cons.mp hnd
      have hρv : ρ v = none := hnone v List.mem_cons_self
      dsimp only [blockBoostDPLL, DPLLTree.isValid]
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none]
      have hstep : ∀ (bv : Bool),
          (blockBoostDPLL ok findF vs (Function.update a v bv) (⟨v, !bv⟩ :: acc)).isValid
            (F ++ E) (assignSet ρ v bv) = true := by
        intro bv
        refine blockBoostDPLL_valid_of_agree F E ok findF S vs (assignSet ρ v bv)
          (Function.update a v bv) (⟨v, !bv⟩ :: acc) hvs_nd ?_ ?_ ?_ ?_ ?_ hfind
        · intro u hu
          have huv : u ≠ v := fun h => hv_nin (h ▸ hu)
          rw [assignSet_ne ρ huv]
          exact hnone u (List.mem_cons_of_mem v hu)
        · intro u b hu
          by_cases huv : u = v
          · subst huv
            rw [assignSet_self] at hu
            simp [(Option.some.inj hu).symm]
          · rw [assignSet_ne ρ huv] at hu
            rw [Function.update_of_ne huv]
            exact hagree u b hu
        · intro u hu
          by_cases huv : u = v
          · subst huv; left; exact ⟨bv, assignSet_self ρ u bv⟩
          · rcases hcovS u hu with ⟨b, hb⟩ | hm
            · left; exact ⟨b, by rw [assignSet_ne ρ huv]; exact hb⟩
            · rcases List.mem_cons.mp hm with rfl | h2
              · exact absurd rfl huv
              · right; exact h2
        · rw [PNP.PigeonholeTreeResolution.Clause.falsifiedBy_iff]
          intro l hl
          rcases List.mem_cons.mp hl with rfl | hl'
          · simp only [Bool.not_not, assignSet_self]
          · have hρl := (PNP.PigeonholeTreeResolution.Clause.falsifiedBy_iff ρ acc).mp hacc l hl'
            have hlv : l.var ≠ v := fun h => by rw [h, hρv] at hρl; cases hρl
            rw [assignSet_ne ρ hlv]
            exact hρl
        · intro c hc
          refine hsubE c ?_
          dsimp only [blockBoostCNFAux]
          cases bv
          · exact List.mem_append_left _ hc
          · exact List.mem_append_right _ hc
      exact ⟨⟨hρv, hstep false⟩, hstep true⟩

/-- Every literal occurring in any clause of `parityClausesAux vs target` has its variable in `vs`. -/
private theorem parityClausesAux_lit_var_mem {N : Nat} :
    ∀ (vs : List (Fin N)) (target : Bool) (c : Clause N),
      c ∈ parityClausesAux vs target → ∀ l ∈ c, l.var ∈ vs
  | [], target, c, hc => by
      dsimp only [parityClausesAux] at hc
      split_ifs at hc
      · rcases List.mem_singleton.mp hc with rfl
        intro _ h; cases h
      · cases hc
  | v :: vs, target, c, hc => by
      dsimp only [parityClausesAux] at hc
      rcases List.mem_append.mp hc with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨c', hc', rfl⟩
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem v (parityClausesAux_lit_var_mem vs (!target) c' hc' l hl')
      · rcases List.mem_map.mp h2 with ⟨c', hc', rfl⟩
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem v (parityClausesAux_lit_var_mem vs target c' hc' l hl')

/-- **Existence of `q = 8000 * n` 5-Tuples Covering Every `α ∈ {0, 1}^{2n}` with Density `≥ 3/4`
(`[GIP21-E6]`):**
If every `α : Assignment (2 * n)` falsifies strictly more than `m / 4` rows of `M_2 · α = b`
(`m ≥ 1`), then there exist `8000 * n` 5-tuples `σ_r : Fin 5 → Fin m` such that EVERY `α`
falsifies at least one row in strictly more than `6000 * n = (3/4) * (8000 * n)` of the tuples. -/
theorem exists_block_boost_tuples {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (M₂ : F2Matrix m (2 * n)) (b : Fin m → Bool)
    (hfrac : ∀ α : Assignment (2 * n), m < 4 * falsifiedRowsCount M₂ b α) :
    ∃ σs : Fin (8000 * n) → (Fin 5 → Fin m),
      ∀ α : Assignment (2 * n),
        6000 * n < (Finset.univ.filter fun r : Fin (8000 * n) =>
          ∃ a : Fin 5, f2Dot (M₂ (σs r a)) α ≠ b (σs r a)).card := by
  classical
  let q := 8000 * n
  let mq := 2000 * n
  have hq_eq : q = 4 * mq := by dsimp only [q, mq]; omega
  let T5 := Fin 5 → Fin m
  have hT5_card : Fintype.card T5 = m ^ 5 := by
    dsimp only [T5]; rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm5_pos : (0 : ℝ) < (m : ℝ) ^ 5 := pow_pos hm_pos 5
  let u : ℝ := 16 / 15
  have hu_pos : (0 : ℝ) < u := by norm_num [u]
  have hu_ge1 : (1 : ℝ) ≤ u := by norm_num [u]
  -- For a fixed `α`, bound the number of `q`-tuples where `≥ mq` entries fail to falsify any row.
  let sat5 (α : Assignment (2 * n)) (σ : T5) : Prop :=
    ∀ a : Fin 5, f2Dot (M₂ (σ a)) α = b (σ a)
  have hbad_alpha : ∀ α : Assignment (2 * n),
      ((Finset.univ.filter fun σs : Fin q → T5 =>
        mq ≤ (Finset.univ.filter fun r : Fin q => sat5 α (σs r)).card).card : ℝ) ≤
        ((999 / 1000 : ℝ) ^ mq) * ((m : ℝ) ^ 5) ^ q := by
    intro α
    let goodRows : Finset (Fin m) := Finset.univ.filter fun i : Fin m => f2Dot (M₂ i) α = b i
    have hgood_lt : 4 * goodRows.card < 3 * m := by
      have hdisj : Disjoint goodRows (Finset.univ.filter fun i : Fin m => f2Dot (M₂ i) α ≠ b i) := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h2 h1
      have hunion : goodRows ∪ (Finset.univ.filter fun i : Fin m => f2Dot (M₂ i) α ≠ b i) =
          Finset.univ := by
        ext i; simp only [goodRows, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; exact em _
      have hadd := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at hadd
      have hgt := hfrac α; dsimp only [falsifiedRowsCount] at hgt; omega
    have hsat5_card : (Finset.univ.filter fun σ : T5 => sat5 α σ).card = goodRows.card ^ 5 := by
      have hbij : (Finset.univ.filter fun σ : T5 => sat5 α σ).card = Fintype.card (Fin 5 → goodRows) := by
        refine Finset.card_bij
          (fun σ hσ a => ⟨σ a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2 a⟩⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => funext fun a => congrArg Subtype.val (congrFun h a))
          (fun τ _ => ⟨fun a => (τ a).val,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => (Finset.mem_filter.mp (τ a).property).2⟩,
            funext fun a => Subtype.ext rfl⟩)
      rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    have hsingle : (∑ σ : T5, if sat5 α σ then u else 1) ≤ (5201 / 5120 : ℝ) * (m : ℝ) ^ 5 := by
      have hsplit : (∑ σ : T5, if sat5 α σ then u else 1) =
          (m : ℝ) ^ 5 + (u - 1) * ((Finset.univ.filter fun σ : T5 => sat5 α σ).card : ℝ) := by
        have hrew : ∀ σ : T5, (if sat5 α σ then u else (1 : ℝ)) =
            1 + if sat5 α σ then u - 1 else 0 := by
          intro σ; split_ifs <;> ring
        simp_rw [hrew]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hT5_card,
          ← Finset.sum_filter, Finset.sum_const]
        simp only [nsmul_eq_mul, mul_one]
        push_cast; ring
      rw [hsplit, hsat5_card]
      have hfrac5 : ((goodRows.card : ℝ) ^ 5) ≤ (243 / 1024 : ℝ) * (m : ℝ) ^ 5 := by
        have hg : (goodRows.card : ℝ) ≤ (3 / 4 : ℝ) * (m : ℝ) := by
          have : (4 : ℝ) * (goodRows.card : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast le_of_lt hgood_lt
          linarith
        calc (goodRows.card : ℝ) ^ 5 ≤ ((3 / 4 : ℝ) * (m : ℝ)) ^ 5 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hg 5
          _ = (243 / 1024 : ℝ) * (m : ℝ) ^ 5 := by ring
      have hu1 : (u - 1 : ℝ) = 1 / 15 := by norm_num [u]
      push_cast
      nlinarith
    -- MGF Markov inequality over `Fin q → T5`.
    have hmarkov : u ^ mq * ((Finset.univ.filter fun σs : Fin q → T5 =>
        mq ≤ (Finset.univ.filter fun r : Fin q => sat5 α (σs r)).card).card : ℝ) ≤
        ∑ σs : Fin q → T5, ∏ r : Fin q, if sat5 α (σs r) then u else 1 := by
      calc u ^ mq * ((Finset.univ.filter fun σs : Fin q → T5 =>
              mq ≤ (Finset.univ.filter fun r : Fin q => sat5 α (σs r)).card).card : ℝ)
          = ∑ _σs ∈ Finset.univ.filter (fun σs : Fin q → T5 =>
              mq ≤ (Finset.univ.filter fun r : Fin q => sat5 α (σs r)).card), u ^ mq := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ σs ∈ Finset.univ.filter (fun σs : Fin q → T5 =>
              mq ≤ (Finset.univ.filter fun r : Fin q => sat5 α (σs r)).card),
              ∏ r : Fin q, if sat5 α (σs r) then u else 1 := by
            refine Finset.sum_le_sum fun σs hσs => ?_
            have hge := (Finset.mem_filter.mp hσs).2
            rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
            exact pow_le_pow_right₀ hu_ge1 hge
        _ ≤ ∑ σs : Fin q → T5, ∏ r : Fin q, if sat5 α (σs r) then u else 1 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ =>
              Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith
    have hprod_sum : (∑ σs : Fin q → T5, ∏ r : Fin q, if sat5 α (σs r) then u else 1) =
        (∑ σ : T5, if sat5 α σ then u else 1) ^ q := by
      rw [← Fintype.prod_sum (fun (_ : Fin q) (σ : T5) => if sat5 α σ then u else 1),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hratio : ((5201 / 5120 : ℝ) ^ 4) / u ≤ 999 / 1000 := by
      have hw := gip21_e6_block_boost_witness.2
      have hcast : (5201 : ℝ) ^ 4 * 15 * 1000 < (5120 : ℝ) ^ 4 * 16 * 999 := by exact_mod_cast hw
      dsimp only [u]
      rw [div_pow, div_div_div_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hbound : u ^ mq * ((Finset.univ.filter fun σs : Fin q → T5 =>
        mq ≤ (Finset.univ.filter fun r : Fin q => sat5 α (σs r)).card).card : ℝ) ≤
        u ^ mq * (((999 / 1000 : ℝ) ^ mq) * ((m : ℝ) ^ 5) ^ q) := by
      calc u ^ mq * _
          ≤ (∑ σ : T5, if sat5 α σ then u else 1) ^ q := by rw [← hprod_sum]; exact hmarkov
        _ ≤ ((5201 / 5120 : ℝ) * (m : ℝ) ^ 5) ^ q :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith) hsingle q
        _ = ((5201 / 5120 : ℝ) ^ 4) ^ mq * ((m : ℝ) ^ 5) ^ q := by
            rw [mul_pow, hq_eq, pow_mul]
        _ = u ^ mq * ((((5201 / 5120 : ℝ) ^ 4) / u) ^ mq * ((m : ℝ) ^ 5) ^ q) := by
            rw [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ (ne_of_gt hu_pos)]
        _ ≤ u ^ mq * (((999 / 1000 : ℝ) ^ mq) * ((m : ℝ) ^ 5) ^ q) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) hratio mq) (by positivity)) (by positivity)
    exact le_of_mul_le_mul_left hbound (pow_pos hu_pos mq)
  -- Union bound over all `2 ^ (2 * n) = 4 ^ n` assignments `α : Assignment (2 * n)`.
  let badAll : Finset (Fin q → T5) :=
    Finset.univ.filter fun σs =>
      ∃ α : Assignment (2 * n), mq ≤ (Finset.univ.filter fun r : Fin q => sat5 α (σs r)).card
  have hcover : badAll ⊆ Finset.univ.biUnion fun α : Assignment (2 * n) =>
      Finset.univ.filter fun σs : Fin q → T5 =>
        mq ≤ (Finset.univ.filter fun r : Fin q => sat5 α (σs r)).card := by
    intro σs hσs
    obtain ⟨α, hα⟩ := (Finset.mem_filter.mp hσs).2
    exact Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩⟩
  have hbad_lt : (badAll.card : ℝ) < ((m : ℝ) ^ 5) ^ q := by
    have hcardA : Fintype.card (Assignment (2 * n)) = 4 ^ n := by
      dsimp only [Assignment]
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.pow_mul]
    have hpow_lt : ((4 : ℝ) * (999 / 1000 : ℝ) ^ 2000) ^ n < 1 := by
      calc ((4 : ℝ) * (999 / 1000 : ℝ) ^ 2000) ^ n
          < 1 ^ n := pow_lt_pow_left₀ four_mul_999_1000_pow_2000_lt_one (by positivity) (by omega)
        _ = 1 := one_pow n
    calc (badAll.card : ℝ)
        ≤ ∑ α : Assignment (2 * n), ((Finset.univ.filter fun σs : Fin q → T5 =>
            mq ≤ (Finset.univ.filter fun r : Fin q => sat5 α (σs r)).card).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      _ ≤ ∑ _α : Assignment (2 * n), ((999 / 1000 : ℝ) ^ mq) * ((m : ℝ) ^ 5) ^ q :=
          Finset.sum_le_sum fun α _ => hbad_alpha α
      _ = (4 : ℝ) ^ n * ((999 / 1000 : ℝ) ^ mq) * ((m : ℝ) ^ 5) ^ q := by
          rw [Finset.sum_const, Finset.card_univ, hcardA, nsmul_eq_mul]; push_cast; ring
      _ = ((4 : ℝ) * (999 / 1000 : ℝ) ^ 2000) ^ n * ((m : ℝ) ^ 5) ^ q := by
          have h4pow : ((4 : ℝ) * (999 / 1000 : ℝ) ^ 2000) ^ n =
              (4 : ℝ) ^ n * ((999 / 1000 : ℝ) ^ mq) := by
            dsimp only [mq]; rw [mul_pow, ← pow_mul]
          rw [h4pow]
      _ < 1 * ((m : ℝ) ^ 5) ^ q := mul_lt_mul_of_pos_right hpow_lt (pow_pos hm5_pos q)
      _ = ((m : ℝ) ^ 5) ^ q := one_mul _
  have hbad_nat : badAll.card < (Finset.univ : Finset (Fin q → T5)).card := by
    rw [Finset.card_univ, Fintype.card_fun, hT5_card, Fintype.card_fin]
    exact_mod_cast hbad_lt
  have hne : (Finset.univ \ badAll).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    omega
  obtain ⟨σs, hσs⟩ := hne
  refine ⟨σs, fun α => ?_⟩
  have hlt_mq : (Finset.univ.filter fun r : Fin q => sat5 α (σs r)).card < mq := by
    by_contra hge
    have hmem : σs ∈ badAll := Finset.mem_filter.mpr ⟨Finset.mem_univ _, α, Nat.le_of_not_lt hge⟩
    exact (Finset.mem_sdiff.mp hσs).2 hmem
  have hdisj : Disjoint (Finset.univ.filter fun r : Fin q => sat5 α (σs r))
      (Finset.univ.filter fun r : Fin q => ∃ a : Fin 5, f2Dot (M₂ (σs r a)) α ≠ b (σs r a)) := by
    rw [Finset.disjoint_filter]
    rintro r _ h1 ⟨a, ha⟩
    exact ha (h1 a)
  have hunion : (Finset.univ.filter fun r : Fin q => sat5 α (σs r)) ∪
      (Finset.univ.filter fun r : Fin q => ∃ a : Fin 5, f2Dot (M₂ (σs r a)) α ≠ b (σs r a)) =
      Finset.univ := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, sat5]
    by_cases h : ∀ a : Fin 5, f2Dot (M₂ (σs r a)) α = b (σs r a)
    · exact Or.inl h
    · push Not at h; exact Or.inr h
  have hadd := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at hadd
  dsimp only [q, mq] at hadd hlt_mq
  omega

/-- **GIP '21 Theorem 22 (Exponential Separation Between `Random TreeRes` and `psTreeRes`,
`[GIP21-E5..E6]`):**
For every `n ≥ 1725000` (setting `D_Z := (n / 23000) / 3 - 2` and `w := Nat.sqrt ((D_Z - 12) / 9)`),
there exists an unsatisfiable `24`-CNF formula `F_n` over `2 * n` variables (the `a ⊕ b` twin-lifted
`(k = 12, Δ = 72)`-biregular boundary-expander `𝔽₂`-linear system `f2LinearSystemCNF M₂ b`) such that:
1. **`F_n` has width `≤ 24` and is unsatisfiable.**
2. **Linear-Size `Random TreeRes` Upper Bound (`[GIP21-E6]`):** `F_n` admits a
   `RandomTreeResRefutation F_n` of total size `≤ (123 * 2 ^ 120 * 8000) * n = O(n)`.
3. **Exponential `psTreeRes` Lower Bound (`[GIP21-E5]`):** Every `PsTreeResProof F_n hunsat s`
   satisfies `4 ^ w ≤ 102 * n * s ^ 5 * 3 ^ w`, i.e., `s = 2 ^ Ω(√n)`. -/
theorem theorem22_random_vs_psTreeRes_separation {n : Nat} (hn : 1725000 ≤ n) :
    let D_Z := (n / 23000) / 3 - 2
    let w := Nat.sqrt ((D_Z - 12) / 9)
    ∃ (F : CNF (2 * n)) (hunsat : F.Unsatisfiable),
      cnfWidth F ≤ 24 ∧
      (∃ R : RandomTreeResRefutation F, R.totalSize ≤ 984000 * 2 ^ 120 * n) ∧
      (∀ s : Nat, Nonempty (PsTreeResProof F hunsat s) →
        4 ^ w ≤ 102 * n * s ^ 5 * 3 ^ w) := by
  classical
  intro D_Z w
  obtain ⟨M, b, hwt, _, _, hb2, hfrac, hunsatM⟩ := exists_gip21_expander_xor (n := n) (by omega)
  let M₂ : F2Matrix (6 * n) (2 * n) := twinLiftMatrix M
  let F : CNF (2 * n) := f2LinearSystemCNF M₂ b
  have hwt₂ : HasBoundedRowWeight M₂ 24 := twinLiftMatrix_rowWeight hwt
  have hunsatF : F.Unsatisfiable := by
    intro z
    cases hev : F.eval z with
    | false => rfl
    | true =>
        have hmv := (f2LinearSystemCNF_eval_iff M₂ b z).mp hev
        exfalso
        apply hunsatM (twinXor z)
        funext i
        have hi := congrFun hmv i
        dsimp only [f2MatVec] at hi ⊢
        rwa [f2Dot_twinLiftMatrix M i z] at hi
  have hwidthF : cnfWidth F ≤ 24 :=
    f2LinearSystemCNF_width_le M₂ b 24 hwt₂
  refine ⟨F, hunsatF, hwidthF, ?_, ?_⟩
  · -- Part 1: Linear-size `RandomTreeResRefutation F` via `t = 5` block-boost + `8000 * n` tuples.
    have hfrac₂ : ∀ α : Assignment (2 * n), 6 * n < 4 * falsifiedRowsCount M₂ b α := by
      intro α
      have heq : falsifiedRowsCount M₂ b α = falsifiedRowsCount M b (twinXor α) := by
        dsimp only [falsifiedRowsCount]
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [f2Dot_twinLiftMatrix M i α]
      rw [heq]; have := hfrac (twinXor α); omega
    obtain ⟨σs, hσs_cov⟩ := exists_block_boost_tuples (m := 6 * n) (n := n) (by omega) (by omega)
      M₂ b hfrac₂
    -- For each `r : Fin (8000 * n)`, build `(E_r, w_r)` over the `≤ 120` variables of `σs r`.
    let q := 8000 * n
    have hq_pos : (0 : ℝ) < (q : ℝ) := by dsimp only [q]; positivity
    let mkAtom : Fin q → RandomTreeResAtom F := fun r =>
      let S : Finset (Fin (2 * n)) :=
        Finset.univ.biUnion fun a : Fin 5 => (rowSupport M₂ (σs r a)).toFinset
      let V : List (Fin (2 * n)) := S.toList
      let ok : Assignment (2 * n) → Bool := fun α =>
        decide (∀ a : Fin 5, f2Dot (M₂ (σs r a)) α = b (σs r a))
      let E : CNF (2 * n) := blockBoostCNFAux ok V (fun _ => false) []
      let findF : Assignment (2 * n) → Clause (2 * n) := fun α =>
        if h : ∃ c ∈ F, c.eval α = false ∧ ∀ l ∈ c, l.var ∈ S then Classical.choose h else []
      have hV_nd : V.Nodup := Finset.nodup_toList S
      have hfind_spec : ∀ (ρ' : PartialAssign (2 * n)) (a' : Assignment (2 * n)),
          (∀ u ∈ S, ρ' u = some (a' u)) → ok a' = false →
          findF a' ∈ F ∧ PNP.PigeonholeTreeResolution.Clause.falsifiedBy ρ' (findF a') = true := by
        intro ρ' a' hρ' hok_f
        have hnotall : ¬ ∀ a : Fin 5, f2Dot (M₂ (σs r a)) a' = b (σs r a) := by
          dsimp only [ok] at hok_f; exact of_decide_eq_false hok_f
        push Not at hnotall
        obtain ⟨a0, ha0⟩ := hnotall
        have hpe : (parityClausesAux (rowSupport M₂ (σs r a0)) (b (σs r a0))).eval a' = false := by
          rw [parityClausesAux_eval, xorList_rowSupport_eq_f2Dot]
          exact beq_eq_false_iff_ne.mpr ha0
        have hex_c : ∃ c ∈ parityClausesAux (rowSupport M₂ (σs r a0)) (b (σs r a0)),
            c.eval a' = false := by
          by_contra hall
          push Not at hall
          have ht : (parityClausesAux (rowSupport M₂ (σs r a0)) (b (σs r a0))).eval a' = true := by
            rw [CNF.eval_eq_true_iff]
            intro c hc
            cases hce : c.eval a' with
            | true => rfl
            | false => exact absurd hce (hall c hc)
          rw [ht] at hpe; cases hpe
        obtain ⟨c, hc_mem, hc_f⟩ := hex_c
        have hcF : c ∈ F := List.mem_flatMap.mpr ⟨σs r a0, List.mem_finRange _, hc_mem⟩
        have hcS : ∀ l ∈ c, l.var ∈ S := fun l hl =>
          Finset.mem_biUnion.mpr ⟨a0, Finset.mem_univ a0,
            List.mem_toFinset.mpr (parityClausesAux_lit_var_mem _ _ c hc_mem l hl)⟩
        have hex : ∃ c ∈ F, c.eval a' = false ∧ ∀ l ∈ c, l.var ∈ S := ⟨c, hcF, hc_f, hcS⟩
        dsimp only [findF]
        simp only [hex, ↓reduceDIte]
        obtain ⟨h1, h2, h3⟩ := Classical.choose_spec hex
        refine ⟨h1, (PNP.PigeonholeTreeResolution.Clause.falsifiedBy_iff ρ' _).mpr fun l hl => ?_⟩
        rw [hρ' l.var (h3 l hl)]
        have hl_f : l.eval a' = false := by
          cases hle : l.eval a' with
          | false => rfl
          | true =>
              have := (PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff _ a').mpr ⟨l, hl, hle⟩
              rw [this] at h2; cases h2
        dsimp only [Lit.eval] at hl_f
        cases ha_v : a' l.var <;> cases hs_v : l.sign <;> simp_all
      let dtree := blockBoostDPLL ok findF V (fun _ => false) []
      have hdvalid : dtree.isValid (F ++ E) (emptyAssign (2 * n)) = true :=
        blockBoostDPLL_valid_of_agree F E ok findF S V (emptyAssign (2 * n)) (fun _ => false) []
          hV_nd (fun _ _ => rfl) (fun _ _ h => by cases h)
          (fun u hu => Or.inr (Finset.mem_toList.mpr hu)) rfl (fun _ h => h) hfind_spec
      { weight := 1 / (q : ℝ)
        weight_nonneg := div_nonneg zero_le_one (le_of_lt hq_pos)
        extra := E
        proof := (⟨dtree, hdvalid⟩ : DPLLRefutation (F ++ E)).toTreeRes }
    have hV_le_120 : ∀ r : Fin q,
        (Finset.univ.biUnion fun a : Fin 5 => (rowSupport M₂ (σs r a)).toFinset).card ≤ 120 := by
      intro r
      calc (Finset.univ.biUnion fun a : Fin 5 => (rowSupport M₂ (σs r a)).toFinset).card
          ≤ ∑ a : Fin 5, (rowSupport M₂ (σs r a)).toFinset.card := Finset.card_biUnion_le
        _ ≤ ∑ _a : Fin 5, 24 := Finset.sum_le_sum fun a _ =>
            (List.toFinset_card_le _).trans (hwt₂ _)
        _ = 120 := by simp
    have hatom_eval : ∀ (r : Fin q) (α : Assignment (2 * n)),
        (mkAtom r).extra.eval α =
          decide (∃ a : Fin 5, f2Dot (M₂ (σs r a)) α ≠ b (σs r a)) := by
      intro r α
      let S : Finset (Fin (2 * n)) :=
        Finset.univ.biUnion fun a : Fin 5 => (rowSupport M₂ (σs r a)).toFinset
      let ok : Assignment (2 * n) → Bool := fun x =>
        decide (∀ a : Fin 5, f2Dot (M₂ (σs r a)) x = b (σs r a))
      have hok_dep : ∀ x y : Assignment (2 * n), (∀ u ∈ S, x u = y u) → ok x = ok y := by
        intro x y hxy
        dsimp only [ok]
        refine decide_eq_decide.mpr (forall_congr' fun a => ?_)
        have hdot : f2Dot (M₂ (σs r a)) x = f2Dot (M₂ (σs r a)) y := by
          rw [← xorList_rowSupport_eq_f2Dot, ← xorList_rowSupport_eq_f2Dot]
          have hxl : ∀ L : List (Fin (2 * n)), (∀ u ∈ L, x u = y u) → xorList x L = xorList y L := by
            intro L; induction L with
            | nil => intro _; rfl
            | cons v vs ih =>
                intro hL; dsimp only [xorList]
                rw [hL v List.mem_cons_self, ih fun u hu => hL u (List.mem_cons_of_mem v hu)]
          exact hxl _ fun u hu => hxy u (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a,
            List.mem_toFinset.mpr hu⟩)
        rw [hdot]
      have hev := blockBoostCNFAux_eval_eq ok S hok_dep S.toList (fun _ => false) [] α
        (Finset.nodup_toList S) rfl (fun u hu hnot => absurd (Finset.mem_toList.mpr hu) hnot)
      change (blockBoostCNFAux ok S.toList (fun _ => false) []).eval α = _
      rw [hev]
      dsimp only [ok]
      by_cases h : ∀ a : Fin 5, f2Dot (M₂ (σs r a)) α = b (σs r a)
      · simp [h]
      · have hex : ∃ a : Fin 5, f2Dot (M₂ (σs r a)) α ≠ b (σs r a) := by
          push Not at h; exact h
        rw [decide_eq_false h, decide_eq_true hex]; rfl
    have hatom_size : ∀ r : Fin q,
        (mkAtom r).proof.tree.size + cnfLitSize (mkAtom r).extra ≤ 123 * 2 ^ 120 := by
      intro r
      let S : Finset (Fin (2 * n)) :=
        Finset.univ.biUnion fun a : Fin 5 => (rowSupport M₂ (σs r a)).toFinset
      have hS120 : S.toList.length ≤ 120 := by rw [Finset.length_toList]; exact hV_le_120 r
      have hpow120 : 2 ^ S.toList.length ≤ 2 ^ 120 := Nat.pow_le_pow_right (by decide) hS120
      have htree_le : (mkAtom r).proof.tree.size ≤ 2 * 2 ^ 120 := by
        let dtr := blockBoostDPLL
          (fun α => decide (∀ a : Fin 5, f2Dot (M₂ (σs r a)) α = b (σs r a)))
          (fun α => if h : ∃ c ∈ F, c.eval α = false ∧ ∀ l ∈ c, l.var ∈ S then Classical.choose h else [])
          S.toList (fun _ => false) []
        have h1 := (treeResTree_size_le_two_mul_leaves (mkAtom r).proof.tree).2
        have h2 : (mkAtom r).proof.tree.leaves ≤ dtr.leaves :=
          dpllToTreeRes_leaves_le dtr (emptyAssign (2 * n))
        have h3 : dtr.leaves = 2 ^ S.toList.length := blockBoostDPLL_leaves _ _ S.toList _ []
        omega
      have hextra_le : cnfLitSize (mkAtom r).extra ≤ 121 * 2 ^ 120 := by
        obtain ⟨hlen, hclen⟩ := blockBoostCNFAux_size
          (fun α => decide (∀ a : Fin 5, f2Dot (M₂ (σs r a)) α = b (σs r a)))
          S.toList (fun _ => false) []
        have hsum_le : ((mkAtom r).extra.map List.length).sum ≤
            (mkAtom r).extra.length * S.toList.length := by
          have hgen : ∀ L : CNF (2 * n), (∀ c ∈ L, c.length = S.toList.length) →
              (L.map List.length).sum = L.length * S.toList.length := by
            intro L; induction L with
            | nil => intro _; simp
            | cons c cs ih =>
                intro hc
                simp only [List.map_cons, List.sum_cons, List.length_cons,
                  hc c List.mem_cons_self, ih fun c' h' => hc c' (List.mem_cons_of_mem c h'),
                  Nat.add_one_mul]
                omega
          exact le_of_eq (hgen _ fun c hc => by simpa using hclen c hc)
        dsimp only [cnfLitSize]
        have hmul_le : (mkAtom r).extra.length * S.toList.length ≤ 2 ^ 120 * 120 :=
          Nat.mul_le_mul (hlen.trans hpow120) hS120
        have hlen120 : (mkAtom r).extra.length ≤ 2 ^ 120 := hlen.trans hpow120
        omega
      omega
    let R : RandomTreeResRefutation F :=
      { atoms := (List.finRange q).map mkAtom
        sum_one := by
          rw [List.map_map]; dsimp only [Function.comp_def, mkAtom]
          have hconst : ∀ L : List (Fin q), (L.map fun _ => (1 / (q : ℝ))).sum = (L.length : ℝ) * (1 / (q : ℝ)) := by
            intro L; induction L with
            | nil => simp
            | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons,
                Nat.cast_add, Nat.cast_one, ih]; ring
          rw [hconst, List.length_finRange]; field_simp [ne_of_gt hq_pos]
        cover := by
          intro α
          rw [List.map_map]; dsimp only [Function.comp_def]
          have hsum_eq : ((List.finRange q).map fun r =>
              (mkAtom r).weight * if (mkAtom r).extra.eval α = true then (1 : ℝ) else 0).sum =
              (1 / (q : ℝ)) * ((Finset.univ.filter fun r : Fin q =>
                ∃ a : Fin 5, f2Dot (M₂ (σs r a)) α ≠ b (σs r a)).card : ℝ) := by
            have h1 : ∀ r : Fin q,
                ((mkAtom r).weight * if (mkAtom r).extra.eval α = true then (1 : ℝ) else 0) =
                  (1 / (q : ℝ)) * if (∃ a : Fin 5, f2Dot (M₂ (σs r a)) α ≠ b (σs r a)) then 1 else 0 := by
              intro r
              rw [hatom_eval r α]
              dsimp only [mkAtom]
              simp only [decide_eq_true_eq]
            have hmap : ((List.finRange q).map fun r =>
                (mkAtom r).weight * if (mkAtom r).extra.eval α = true then (1 : ℝ) else 0).sum =
                ∑ r : Fin q,
                  (1 / (q : ℝ)) * if (∃ a : Fin 5, f2Dot (M₂ (σs r a)) α ≠ b (σs r a)) then 1 else 0 := by
              have hlist_sum : ∀ f : Fin q → ℝ, ((List.finRange q).map f).sum = ∑ r : Fin q, f r := by
                intro f
                rw [← Fin.sum_univ_def]
              rw [← hlist_sum]
              congr 1; exact List.map_congr_left fun r _ => h1 r
            rw [hmap, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hsum_eq, one_div_mul_eq_div, le_div_iff₀ hq_pos]
          have hgt := hσs_cov α
          have hcast : (6000 * (n : ℝ)) ≤
              ((Finset.univ.filter fun r : Fin q =>
                ∃ a : Fin 5, f2Dot (M₂ (σs r a)) α ≠ b (σs r a)).card : ℝ) := by
            exact_mod_cast le_of_lt hgt
          dsimp only [q]
          push_cast; linarith }
    refine ⟨R, ?_⟩
    dsimp only [RandomTreeResRefutation.totalSize, R]
    rw [List.map_map]; dsimp only [Function.comp_def]
    have hsum_le : ∀ L : List (Fin q),
        (L.map fun r => (mkAtom r).proof.tree.size + cnfLitSize (mkAtom r).extra).sum ≤
          L.length * (123 * 2 ^ 120) := by
      intro L
      induction L with
      | nil => simp
      | cons r rs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]
          have := hatom_size r
          omega
    have h := hsum_le (List.finRange q)
    rw [List.length_finRange] at h
    dsimp only [q] at h
    calc _ ≤ 8000 * n * (123 * 2 ^ 120) := h
      _ = 984000 * 2 ^ 120 * n := by ring
  · -- Part 2: Exponential `psTreeRes` lower bound (`4 ^ w ≤ 102 * n * s ^ 5 * 3 ^ w`).
    intro s ⟨P⟩
    by_contra hlt
    have hstrict : 102 * n * s ^ 5 * 3 ^ w < 4 ^ w := Nat.lt_of_not_le hlt
    -- Step 2a: 5-way majority amplification (`err ≤ 17/81 < 1/4`, `dtLeaves ≤ s^5`).
    obtain ⟨D5, hD5_leaves, hD5_err⟩ := psTreeRes_amp5 P
    -- Step 2b: Apply `exists_subfamily_51n` to `2 * n`-bit exact function relation for `P.canon`.
    let canonRel : PromiseSearchRel (2 * n) (Fin F.length) :=
      PromiseSearchRel.ofTotal (fun z c => c = P.canon z) (fun z => ⟨P.canon z, rfl⟩)
    let D5d := D5.depth
    have hD5_rel : ∀ z : Assignment (2 * n), canonRel.Dom z → D5.relErrProb canonRel.Rel z ≤ 1 / 4 := by
      intro z _
      have heq : D5.relErrProb canonRel.Rel z = D5.fnErrProb P.canon z := rfl
      rw [heq]
      exact (hD5_err z).trans (by norm_num)
    -- Subsample `51 * (2 * n) = 102 * n` trees from `D5` preserving `dtLeaves ≤ s ^ 5`!
    -- Apply `exists_subfamily_51n` on `D5` after mapping leaves bound via `D5`'s support.
    -- Wait: `exists_subfamily_51n` guarantees `dtDepth ≤ d`, not `dtLeaves ≤ s^5` directly!
    -- So we run the exact same 15-line averaging/Chernoff over `D5.entries` directly?
    -- EVEN SIMPLER: tag each tree `t` with its support index in `Fin D5.entries.length` — wait:
    -- `exists_subfamily_51n` returns `Fsub : Fin (51 * (2*n)) → QueryDT ...` whose trees are drawn
    -- from `D5.entries`! Let's instead prove directly that `exists_subfamily_51n_support` picks from
    -- `D5.entries`, OR run `exists_subfamily_51n` on the constant-depth index relation!
    -- YES!! Apply `exists_subfamily_51n` to `idxRel` returning `e : Fin D5.entries.length` with
    -- `D5.entries[e].2.eval z = P.canon z` and depth `0`!!
    let kE := D5.entries.length
    have hkE_pos : 0 < kE := by
      cases hL : D5.entries with
      | nil => have h1 := D5.sum_one; rw [hL] at h1; simp at h1
      | cons _ _ => simp [kE, hL]
    let idxRel : PromiseSearchRel (2 * n) (Fin kE) :=
      { Dom := fun _ => True
        Rel := fun z idx => (D5.entries[idx.val]'(idx.isLt)).2.eval z = P.canon z
        total := by
          intro z _
          by_contra hall
          push Not at hall
          have herr1 : D5.fnErrProb P.canon z = 1 := by
            calc D5.fnErrProb P.canon z
                = (D5.entries.map Prod.fst).sum := by
                  dsimp only [RandDT.fnErrProb, FinDist.expect]
                  congr 1
                  apply List.map_congr_left
                  intro e he
                  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he
                  have hne := hall ⟨idx, hidx⟩
                  simp [hne]
              _ = 1 := D5.sum_one
          have := hD5_err z; linarith }
    let Didx : RandDT (2 * n) (Fin kE) :=
      { entries := (List.finRange kE).map fun idx => ((D5.entries[idx.val]'(idx.isLt)).1, .leaf idx)
        nonneg := by
          intro e he
          rcases List.mem_map.mp he with ⟨idx, _, rfl⟩
          exact D5.nonneg _ (List.getElem_mem idx.isLt)
        sum_one := by
          rw [List.map_map]; dsimp only [Function.comp_def]
          have hmap : ((List.finRange kE).map fun idx => (D5.entries[idx.val]'(idx.isLt)).1) =
              D5.entries.map Prod.fst := by
            apply List.ext_getElem
            · simp [kE]
            · intro i h1 h2; simp
          rw [hmap, D5.sum_one] }
    have hDidx_depth : Didx.depth ≤ 0 := by
      refine RandDT.depth_le_of_all Didx 0 fun e he => ?_
      rcases List.mem_map.mp he with ⟨_, _, rfl⟩; simp [dtDepth]
    have hDidx_err : ∀ z : Assignment (2 * n), idxRel.Dom z → Didx.relErrProb idxRel.Rel z ≤ 1 / 4 := by
      intro z _
      have heq : Didx.relErrProb idxRel.Rel z = D5.fnErrProb P.canon z := by
        dsimp only [RandDT.relErrProb, RandDT.fnErrProb, FinDist.expect, Didx, idxRel]
        rw [List.map_map]; dsimp only [Function.comp_def, QueryDT.eval]
        congr 1
        apply List.ext_getElem
        · simp [kE]
        · intro i h1 h2; simp
      rw [heq]; exact (hD5_err z).trans (by norm_num)
    obtain ⟨Fidx, hFidx_d, hFidx_good⟩ := exists_subfamily_51n (n := 2 * n) (by omega)
      idxRel Didx hDidx_depth hDidx_err
    let pickIdx : Fin (51 * (2 * n)) → Fin kE := fun u => (Fidx u).eval (fun _ => false)
    have hFidx_const : ∀ u z, (Fidx u).eval z = pickIdx u := by
      intro u z
      have hd0 : dtDepth (Fidx u) = 0 := Nat.le_zero.mp (hFidx_d u)
      cases hFu : Fidx u with
      | leaf idx => simp [pickIdx, hFu, QueryDT.eval]
      | branch _ _ => rw [hFu] at hd0; simp [dtDepth] at hd0
    -- Pruned family of `102 * n` trees, each with `dtNoRepeat` and `dtLeaves ≤ s ^ 5`.
    let trees : Fin (102 * n) → QueryDT (Fin (2 * n)) Bool (Fin F.length) := fun u =>
      dtPrune (emptyAssign (2 * n))
        (D5.entries[(pickIdx ⟨u.val, by omega⟩).val]'((pickIdx ⟨u.val, by omega⟩).isLt)).2
    have htrees_nr : ∀ u, dtNoRepeat (emptyAssign (2 * n)) (trees u) :=
      fun u => dtPrune_noRepeat _ _
    have htrees_leaves : ∀ u, dtLeaves (trees u) ≤ s ^ 5 := fun u =>
      (dtPrune_leaves_le _ _).trans (hD5_leaves _ (List.getElem_mem _))
    have htrees_eval : ∀ u z, (trees u).eval z =
        (D5.entries[(pickIdx ⟨u.val, by omega⟩).val]'((pickIdx ⟨u.val, by omega⟩).isLt)).2.eval z :=
      fun u z => dtPrune_eval (emptyAssign (2 * n)) _ z fun _ _ h => by cases h
    -- Step 2c: Union bound over all wide paths across all `102 * n` trees -> exists good `ρ`.
    let badR : Finset (Fin n → Fin 4) :=
      Finset.univ.filter fun ρ => ∃ u : Fin (102 * n), w ≤ dtDepth (restrictTwinDT ρ (trees u))
    have hbadR_mul : badR.card * 4 ^ w ≤ (102 * n * s ^ 5) * (4 ^ n * 3 ^ w) := by
      let badU (u : Fin (102 * n)) : Finset (Fin n → Fin 4) :=
        Finset.univ.filter fun ρ => w ≤ dtDepth (restrictTwinDT ρ (trees u))
      have hcov1 : badR ⊆ Finset.univ.biUnion badU := by
        intro ρ hρ
        obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hρ).2
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
      have hbadU_le : ∀ u : Fin (102 * n), (badU u).card * 4 ^ w ≤ s ^ 5 * (4 ^ n * 3 ^ w) := by
        intro u
        let wideP : Finset (List (Fin (2 * n) × Bool)) :=
          (dtPaths (trees u)).toFinset.filter fun p => w ≤ p.length
        have hcovP : badU u ⊆ wideP.biUnion fun p =>
            Finset.univ.filter fun ρ : Fin n → Fin 4 => pathSurvivesTwin ρ p := by
          intro ρ hρ
          have hw := (Finset.mem_filter.mp hρ).2
          obtain ⟨p, hp, hlen, hsurv⟩ := exists_surviving_path_of_depth_ge ρ (trees u) w hw
          exact Finset.mem_biUnion.mpr ⟨p,
            Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp, hlen⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsurv⟩⟩
        have hwide_card : wideP.card ≤ s ^ 5 := by
          refine (Finset.card_filter_le _ _).trans ?_
          exact (List.toFinset_card_le _).trans (by rw [dtPaths_length]; exact htrees_leaves u)
        calc (badU u).card * 4 ^ w
            ≤ (∑ p ∈ wideP, (Finset.univ.filter fun ρ : Fin n → Fin 4 =>
                pathSurvivesTwin ρ p).card) * 4 ^ w :=
              Nat.mul_le_mul_right _ ((Finset.card_le_card hcovP).trans Finset.card_biUnion_le)
          _ = ∑ p ∈ wideP, (Finset.univ.filter fun ρ : Fin n → Fin 4 =>
                pathSurvivesTwin ρ p).card * 4 ^ w := Finset.sum_mul _ _ _
          _ ≤ ∑ _p ∈ wideP, (4 ^ n * 3 ^ w) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hmem := List.mem_toFinset.mp (Finset.mem_filter.mp hp).1
              have hlen := (Finset.mem_filter.mp hp).2
              exact card_twin_survives_le_threshold p
                (dtPaths_nodup _ _ (htrees_nr u) p hmem).1 hlen
          _ = wideP.card * (4 ^ n * 3 ^ w) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ s ^ 5 * (4 ^ n * 3 ^ w) := Nat.mul_le_mul_right _ hwide_card
      calc badR.card * 4 ^ w
          ≤ (∑ u : Fin (102 * n), (badU u).card) * 4 ^ w :=
            Nat.mul_le_mul_right _ ((Finset.card_le_card hcov1).trans Finset.card_biUnion_le)
        _ = ∑ u : Fin (102 * n), (badU u).card * 4 ^ w := Finset.sum_mul _ _ _
        _ ≤ ∑ _u : Fin (102 * n), s ^ 5 * (4 ^ n * 3 ^ w) := Finset.sum_le_sum fun u _ => hbadU_le u
        _ = (102 * n * s ^ 5) * (4 ^ n * 3 ^ w) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    have hbadR_lt : badR.card < 4 ^ n := by
      have h1 : badR.card * 4 ^ w < 4 ^ n * 4 ^ w := by
        calc badR.card * 4 ^ w ≤ (102 * n * s ^ 5) * (4 ^ n * 3 ^ w) := hbadR_mul
          _ = 4 ^ n * (102 * n * s ^ 5 * 3 ^ w) := by ring
          _ < 4 ^ n * 4 ^ w := Nat.mul_lt_mul_of_pos_left hstrict (Nat.pow_pos (by decide))
      exact Nat.lt_of_mul_lt_mul_right h1
    have hneR : (Finset.univ \ badR).Nonempty := by
      refine Finset.card_pos.mp ?_
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]
      omega
    obtain ⟨ρ, hρ⟩ := hneR
    have hρ_depth : ∀ u : Fin (102 * n), dtDepth (restrictTwinDT ρ (trees u)) ≤ w := by
      intro u
      by_contra hgt
      have hmem : ρ ∈ badR := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, by omega⟩
      exact (Finset.mem_sdiff.mp hρ).2 hmem
    -- Step 2d: Map clause index `Fin F.length` to row index `Fin (6 * n)` and invoke Theorem 7!
    let b' : Fin (6 * n) → Bool := fun i => xor (b i) (f2Dot (M i) (shiftBit ρ))
    have hunsat' : ∀ y : Assignment n, f2MatVec M y ≠ b' := by
      intro y heq
      apply hunsatM (fun v => xor (y v) (shiftBit ρ v))
      funext i
      dsimp only [f2MatVec]
      rw [f2Dot_xor]
      have hi := congrFun heq i
      dsimp only [f2MatVec, b'] at hi
      rw [hi]
      cases b i <;> cases f2Dot (M i) (shiftBit ρ) <;> rfl
    let rowOfClause : Fin F.length → Fin (6 * n) := fun ci =>
      let c := F[ci.val]'ci.isLt
      have hex : ∃ i : Fin (6 * n), c ∈ parityClausesAux (rowSupport M₂ i) (b i) := by
        have hmem : c ∈ F := List.getElem_mem ci.isLt
        rcases List.mem_flatMap.mp hmem with ⟨i, _, hi⟩
        exact ⟨i, hi⟩
      Classical.choose hex
    have hrow_fals : ∀ (ci : Fin F.length) (y : Assignment n),
        F[ci.val].eval (embedTwin ρ y) = false →
        f2Dot (M (rowOfClause ci)) y ≠ b' (rowOfClause ci) := by
      intro ci y hf
      let i := rowOfClause ci
      have hc_mem : F[ci.val] ∈ parityClausesAux (rowSupport M₂ i) (b i) :=
        Classical.choose_spec (by
          rcases List.mem_flatMap.mp (List.getElem_mem ci.isLt) with ⟨j, _, hj⟩; exact ⟨j, hj⟩)
      have hpe : (parityClausesAux (rowSupport M₂ i) (b i)).eval (embedTwin ρ y) = false := by
        cases h : (parityClausesAux (rowSupport M₂ i) (b i)).eval (embedTwin ρ y) with
        | false => rfl
        | true =>
            have ht := (CNF.eval_eq_true_iff _ _).mp h _ hc_mem
            rw [ht] at hf; cases hf
      rw [parityClausesAux_eval, xorList_rowSupport_eq_f2Dot] at hpe
      have hne2 : f2Dot (M₂ i) (embedTwin ρ y) ≠ b i := beq_eq_false_iff_ne.mp hpe
      dsimp only [M₂] at hne2
      rw [f2Dot_twinLiftMatrix, twinXor_embedTwin, f2Dot_xor] at hne2
      intro heq
      apply hne2
      dsimp only [b'] at heq
      rw [heq]
      cases b i <;> cases f2Dot (M i) (shiftBit ρ) <;> rfl
    -- Build uniform `1/3`-error pseudodeterministic decision tree of depth `≤ w` for `M y = b'`.
    let qU := 102 * n
    have hqU_pos : (0 : ℝ) < (qU : ℝ) := by dsimp only [qU]; positivity
    let fCanon : Assignment n → Fin (6 * n) := fun y => rowOfClause (P.canon (embedTwin ρ y))
    let TU : RandDT n (Fin (6 * n)) :=
      { entries := (List.finRange qU).map fun u =>
          (1 / (qU : ℝ), dtBind (restrictTwinDT ρ (trees u)) fun ci => .leaf (rowOfClause ci))
        nonneg := by
          intro e he; rcases List.mem_map.mp he with ⟨_, _, rfl⟩
          exact div_nonneg zero_le_one (le_of_lt hqU_pos)
        sum_one := by
          rw [List.map_map]; dsimp only [Function.comp_def]
          have hconst : ∀ L : List (Fin qU), (L.map fun _ => (1 / (qU : ℝ))).sum =
              (L.length : ℝ) * (1 / (qU : ℝ)) := by
            intro L; induction L with
            | nil => simp
            | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons,
                Nat.cast_add, Nat.cast_one, ih]; ring
          rw [hconst, List.length_finRange]; field_simp [ne_of_gt hqU_pos] }
    have hTU_depth : TU.depth ≤ w := by
      refine RandDT.depth_le_of_all TU w fun e he => ?_
      rcases List.mem_map.mp he with ⟨u, _, rfl⟩
      exact (dtBind_depth_le (restrictTwinDT ρ (trees u)) (fun ci => .leaf (rowOfClause ci))
        (d₂ := 0) (fun _ => Nat.le_refl 0)).trans (by have := hρ_depth u; omega)
    have hTU_err : ∀ y : Assignment n, (xorSearchRel M b' hunsat').Dom y →
        TU.fnErrProb fCanon y ≤ 1 / 3 := by
      intro y _
      obtain ⟨G, hGcard, hGrel⟩ := hFidx_good (embedTwin ρ y) trivial
      have hbad_le : (Finset.univ.filter fun u : Fin qU =>
          rowOfClause ((trees u).eval (embedTwin ρ y)) ≠ fCanon y).card < 34 * n := by
        let G' : Finset (Fin qU) := G.image fun v => ⟨v.val, by omega⟩
        have hG'_card : G'.card = G.card :=
          Finset.card_image_of_injective _ fun _ _ h => Fin.ext (Fin.mk.inj h)
        have hdisj : Disjoint G' (Finset.univ.filter fun u : Fin qU =>
            rowOfClause ((trees u).eval (embedTwin ρ y)) ≠ fCanon y) := by
          rw [Finset.disjoint_left]
          intro u huG huB
          rcases Finset.mem_image.mp huG with ⟨v, hvG, rfl⟩
          have hne := (Finset.mem_filter.mp huB).2
          apply hne
          dsimp only [fCanon]
          congr 1
          rw [htrees_eval]
          have hrel := hGrel v hvG
          dsimp only [idxRel] at hrel
          rw [hFidx_const v (embedTwin ρ y)] at hrel
          exact hrel
        have hle := Finset.card_le_univ (G' ∪ Finset.univ.filter fun u : Fin qU =>
            rowOfClause ((trees u).eval (embedTwin ρ y)) ≠ fCanon y)
        rw [Finset.card_union_of_disjoint hdisj, hG'_card, Fintype.card_fin] at hle
        have hqU_eq : qU = 102 * n := rfl
        omega
      have hsum_eq : TU.fnErrProb fCanon y =
          (1 / (qU : ℝ)) * ((Finset.univ.filter fun u : Fin qU =>
            rowOfClause ((trees u).eval (embedTwin ρ y)) ≠ fCanon y).card : ℝ) := by
        dsimp only [RandDT.fnErrProb, FinDist.expect, TU]
        rw [List.map_map]; dsimp only [Function.comp_def]
        have hlist : ∀ f : Fin qU → ℝ, ((List.finRange qU).map f).sum = ∑ u : Fin qU, f u :=
          fun f => (Fin.sum_univ_def f).symm
        rw [hlist]
        have hrew : ∀ u : Fin qU,
            ((1 / (qU : ℝ)) * if (dtBind (restrictTwinDT ρ (trees u))
                (fun ci => .leaf (rowOfClause ci))).eval y = fCanon y then (0 : ℝ) else 1) =
            (1 / (qU : ℝ)) * if rowOfClause ((trees u).eval (embedTwin ρ y)) ≠ fCanon y then 1 else 0 := by
          intro u
          rw [dtBind_eval, restrictTwinDT_eval]; dsimp only [QueryDT.eval]
          by_cases h : rowOfClause ((trees u).eval (embedTwin ρ y)) = fCanon y <;> simp [h]
        rw [Finset.sum_congr rfl fun u _ => by convert hrew u,
          ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const]
        simp only [nsmul_eq_mul, mul_one]
      rw [hsum_eq, one_div_mul_eq_div, div_le_div_iff₀ hqU_pos (by norm_num : (0 : ℝ) < 3)]
      have hcast : ((Finset.univ.filter fun u : Fin qU =>
          rowOfClause ((trees u).eval (embedTwin ρ y)) ≠ fCanon y).card : ℝ) ≤ 34 * (n : ℝ) := by
        exact_mod_cast le_of_lt hbad_le
      dsimp only [qU]; push_cast; linarith
    have hps_M : HasPseudodetSearchDT (xorSearchRel M b' hunsat') (1 / 3) w :=
      ⟨fCanon, fun y _ => hrow_fals _ y (P.canon_valid (embedTwin ρ y)), TU, hTU_depth, hTU_err⟩
    have hK2 : 2 ≤ (n / 23000) / 3 := by omega
    have h3K : 3 * ((n / 23000) / 3) ≤ n / 23000 := Nat.mul_div_le _ 3
    have h2W : 2 * 12 < (n / 23000) / 3 := by omega
    have hlb := (theorem7_expander_xor_lb M b' hunsat' hb2 hwt hK2 h3K h2W).2.1 w hps_M
    have hw_sq : w ^ 2 ≤ (D_Z - 12) / 9 := by
      dsimp only [w]; rw [sq]; exact Nat.sqrt_le _
    have h9w : 9 * w ^ 2 ≤ D_Z - 12 :=
      (Nat.mul_le_mul_left 9 hw_sq).trans (Nat.mul_div_le (D_Z - 12) 9)
    change D_Z - 12 < 9 * w ^ 2 at hlb
    omega

end PsTreeResAndRandomTreeRes

end PNP.GIP21PseudodetTreeResCore
