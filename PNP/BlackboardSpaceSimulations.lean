/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BlackboardProofSpaceCore

/-!
# Space-Preserving Blackboard Simulations & Worst-Case Linear Upper Bounds

This module proves space-preserving simulations between propositional blackboard proof systems and
unconditional worst-case linear upper bounds over `n`-variable unsatisfiable CNFs:

1. **Cutting Planes Simulates Blackboard Resolution Preserving Space (ABRW02):**
   - `cp_simulates_res_preserving_space`: every `ResSpaceProof cnf` compiles (choice-free) into a
     `CPSpaceProof cnf` with `cpLineSpace π' ≤ resClauseSpace π + 3`.
   - Under add-only `Inference` steps followed by separate `Erasure`, `3` auxiliary registers are
     exact when combining two temporary lines while keeping all live clauses untouched.

2. **`PCR` Simulates Blackboard Resolution Preserving Space (ABRW02, FLNRT15):**
   - `pcr_simulates_res_preserving_space`: every `ResSpaceProof cnf` compiles over any field
     `[Field F]` into a `PCRSpaceProof F cnf` with `pcrMonomialSpace π' ≤ resClauseSpace π + 6`
     (and `pcrTermSpace π' ≤ resClauseSpace π + 6`).
   - Duplicate literals inside axiom clauses are normalized via `x_u^2 - x_u = 0` (`boolStep`) and
     complementarity resolution simulates `Res.resolve` via `x_v + x̄_v - 1 = 0` (`twinStep`).

3. **Worst-Case Linear Clause Space & Monomial Space Upper Bounds (ET01, ABRW02, FLNRT15):**
   - `res_worst_case_linear_clause_space`: every unsatisfiable `cnf : CNF n` admits a choice-free
     `ResSpaceProof cnf` with `resClauseSpace π ≤ n + 2`.
   - `pcr_worst_case_linear_monomial_space`: over every field `[Field F]`, every unsatisfiable
     `cnf : CNF n` admits a `PCRSpaceProof F cnf` with `pcrMonomialSpace π ≤ n + 8` and
     `pcrTermSpace π ≤ n + 8`.

## Prior-Art Attribution

Propositional Resolution clause space (`ClauseSpace`, `TotalSpace`, and binary-tree linear upper
bounds) were formalized in the external `cslib-frontier` repository
(`CslibFrontier/Logics/Propositional/Resolution/{Space,SpaceWidth,TreeLikeSpace}.lean`). Our
developments target `PNP`'s `CPSpaceProof`, `ResSpaceProof`, and arbitrary-field `PCRSpaceProof F`
blackboard systems and are disjoint in scope.

## References

- Michael Alekhnovich, Eli Ben-Sasson, Alexander A. Razborov, and Avi Wigderson (2002),
  *Space complexity in propositional calculus*, SIAM J. Comput. 31(4), 1184–1207.
- Yuval Filmus, Massimo Lauria, Jakob Nordström, Noga Ron-Zewi, and Neil Thapen (2015),
  *Space complexity in polynomial calculus*, SIAM J. Comput. 44(4), 1119–1153.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace PNP.BlackboardSpaceSimulations

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const
  intSum_comm)
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.DAGResolutionWidthSize
open PNP.IdealProofSystem
open PNP.PolynomialCalculusPHP
open PNP.BlackboardProofSpaceCore

private theorem bb_mem_le_foldl_max {α : Type*} (f : α → Nat) {xs : List α} {x : α}
    (hx : x ∈ xs) (init : Nat) :
    f x ≤ xs.foldl (fun m x => max m (f x)) init := by
  have hinit : ∀ (ys : List α) (a : Nat), a ≤ ys.foldl (fun m y => max m (f y)) a := by
    intro ys
    induction ys with
    | nil => intro a; exact le_refl a
    | cons y ys ihy => intro a; exact le_trans (le_max_left a (f y)) (ihy (max a (f y)))
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_trans (le_max_right init (f x)) (hinit ys (max init (f x)))
      · exact ih hmem (max init (f y))

private theorem bb_getD_append_self {α : Type*} (xs : List α) (x : α) (extra : List α) (d : α) :
    ((xs ++ [x]) ++ extra).getD xs.length d = x := by
  simp only [List.getD_eq_getElem?_getD, List.append_assoc, List.singleton_append,
    List.getElem?_append_right (Nat.le_refl xs.length), Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

private theorem bb_getD_append_left {α : Type*} (xs ys : List α) {i : Nat} (hi : i < xs.length) (d : α) :
    (xs ++ ys).getD i d = xs.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem bb_getD_eq_getElem {α : Type*} (xs : List α) {i : Nat} (hi : i < xs.length) (d : α) :
    xs.getD i d = xs[i]'hi := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem bb_map_range_snoc_getD {α : Type*} (base extra : List α) (x d : α)
    (idx : Nat) (hidx : idx = base.length + extra.length) :
    ((List.range base.length ++ [idx]).map
      fun i => ((base ++ extra) ++ [x]).getD i d) = base ++ [x] := by
  let f : Nat → α := fun i => ((base ++ extra) ++ [x]).getD i d
  let g : List α := (List.range base.length).map f
  change (List.range base.length ++ [idx]).map f = base ++ [x]
  rw [List.map_append, List.map_cons, List.map_nil]
  change g ++ [f idx] = base ++ [x]
  congr 1
  · apply List.ext_getElem
    · simp [g]
    · intro k h1 h2
      have hk : k < base.length := by simpa [g] using h1
      have hk1 : k < (base ++ extra).length := by simp; omega
      have hge1 : g[k]'h1 = f k := by
        dsimp only [g]
        rw [List.getElem_map, List.getElem_range]
      rw [hge1]
      dsimp only [f]
      rw [bb_getD_append_left (base ++ extra) [x] hk1 d,
        bb_getD_append_left base extra hk d, bb_getD_eq_getElem base hk d]
  · congr 1
    dsimp only [f]
    rw [hidx, ← List.length_append (as := base) (bs := extra)]
    simpa only [List.append_nil] using bb_getD_append_self (base ++ extra) x [] d

private theorem intSum_perm {α : Type} {xs ys : List α} {f : α → Int} (hp : xs.Perm ys) :
    intSum xs f = intSum ys f := by
  induction hp with
  | nil => rfl
  | cons x _ ih => rw [intSum_cons, intSum_cons, ih]
  | swap x y l => rw [intSum_cons, intSum_cons, intSum_cons, intSum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-! ## Section 1: Cutting Planes Space-Preserving Simulation of Resolution (ABRW02) -/

/-- Exact `clauseToCPLineq` equality when two clauses are permutations of one another. -/
theorem clauseToCPLineq_eq_of_perm {n : Nat} {c₁ c₂ : Clause n} (hp : c₁.Perm c₂) :
    clauseToCPLineq c₁ = clauseToCPLineq c₂ := by
  dsimp only [clauseToCPLineq]
  congr 1
  · funext v
    exact intSum_perm hp
  · exact congrArg (1 - ·) (intSum_perm hp)

/-- Distinct `CPLineq` count of canonicalized `Clause n`s is at most `cfgResClauseSpace`. -/
theorem distinctCount_clauseToCPLineq_dedup_le {n : Nat} (cfg : List (Clause n)) :
    distinctCount (cfg.map fun c => clauseToCPLineq (dedupLits c)) ≤ cfgResClauseSpace cfg := by
  dsimp only [cfgResClauseSpace]
  induction cfg with
  | nil => simp [distinctCount, dedupLits]
  | cons c cs ih =>
      simp only [List.map_cons, List.toFinset_cons]
      by_cases hmem : clauseSet c ∈ (cs.map clauseSet).toFinset
      · rw [Finset.insert_eq_of_mem hmem]
        rw [List.mem_toFinset, List.mem_map] at hmem
        obtain ⟨c', hc', hsetEq⟩ := hmem
        have hperm : (dedupLits c).Perm (dedupLits c') := by
          rw [List.perm_iff_count]
          intro l
          have hnodup1 : (dedupLits c).Nodup := nodup_dedupLits c
          have hnodup2 : (dedupLits c').Nodup := nodup_dedupLits c'
          have hm1 : l ∈ dedupLits c ↔ l ∈ dedupLits c' := by
            rw [mem_dedupLits, mem_dedupLits]
            have := Finset.ext_iff.mp hsetEq l
            simpa [clauseSet] using this.symm
          by_cases h1 : l ∈ dedupLits c
          · rw [List.nodup_iff_count_eq_one.mp hnodup1 l h1,
              List.nodup_iff_count_eq_one.mp hnodup2 l (hm1.mp h1)]
          · rw [List.count_eq_zero.mpr h1, List.count_eq_zero.mpr (mt hm1.mpr h1)]
        have hcEq : clauseToCPLineq (dedupLits c) = clauseToCPLineq (dedupLits c') :=
          clauseToCPLineq_eq_of_perm hperm
        have hmemCP : clauseToCPLineq (dedupLits c) ∈
            (cs.map fun d => clauseToCPLineq (dedupLits d)) := by
          rw [hcEq, List.mem_map]
          exact ⟨c', hc', rfl⟩
        have hle : distinctCount (clauseToCPLineq (dedupLits c) ::
            cs.map fun d => clauseToCPLineq (dedupLits d)) ≤
            distinctCount (cs.map fun d => clauseToCPLineq (dedupLits d)) := by
          apply distinctCount_le_of_subset
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hmemCP
          · exact hy'
        exact le_trans hle ih
      · rw [Finset.card_insert_of_notMem hmem]
        have hstep : distinctCount (clauseToCPLineq (dedupLits c) ::
            cs.map fun d => clauseToCPLineq (dedupLits d)) ≤
            distinctCount (cs.map fun d => clauseToCPLineq (dedupLits d)) + 1 := by
          dsimp only [distinctCount, dedupLits]
          split_ifs <;> simp
        exact le_trans hstep (Nat.add_le_add_right ih 1)

/-- Single-literal non-negativity step `lit(lt) ≥ 0` via `.axiomNonneg` or `.axiomUpper`. -/
def cpLitStep {n : Nat} (lt : Lit n) : CPSpaceStep n :=
  if lt.sign then .axiomNonneg lt.var else .axiomUpper lt.var

/-- Exact `CPLineq` produced by `cpLitStep lt`. -/
def cpLitIneq {n : Nat} (lt : Lit n) : CPLineq n :=
  ⟨fun w => if w == lt.var then (if lt.sign then 1 else -1) else 0, if lt.sign then 0 else -1⟩

/-- `cpLitStep lt` appends `[cpLitIneq lt]` to `cfg` and is always valid. -/
theorem cpLitStep_spec {n : Nat} (cnf : CNF n) (cfg : List (CPLineq n)) (lt : Lit n) :
    (cpLitStep lt).isValid cnf cfg = true ∧ (cpLitStep lt).next cfg = cfg ++ [cpLitIneq lt] := by
  cases hsgn : lt.sign
  · simp only [cpLitStep, hsgn, Bool.false_eq_true, ↓reduceIte, CPSpaceStep.isValid,
      CPSpaceStep.next, cpLitIneq, and_self]
  · simp only [cpLitStep, hsgn, ↓reduceIte, CPSpaceStep.isValid,
      CPSpaceStep.next, cpLitIneq, and_self]

/-- `clauseToCPLineq (l :: ls)` equals `CPLineq.add (clauseToCPLineq ls) (cpLitIneq l)`. -/
theorem clauseToCPLineq_cons {n : Nat} (l : Lit n) (ls : Clause n) :
    clauseToCPLineq (l :: ls) = (clauseToCPLineq ls).add (cpLitIneq l) := by
  dsimp only [clauseToCPLineq, CPLineq.add, cpLitIneq]
  congr 1
  · funext v
    rw [intSum_cons]
    by_cases hv : v = l.var
    · subst hv; simp only [beq_self_eq_true, ↓reduceIte]; cases l.sign <;> omega
    · have hb1 : (v == l.var) = false := beq_false_of_ne hv
      have hb2 : (l.var == v) = false := beq_false_of_ne (Ne.symm hv)
      simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte]; omega
  · rw [intSum_cons]
    cases l.sign <;> (simp; try omega)

/-- Dividing a positive `d`-multiple of a clause inequality (`1 - d * negCount`) recovers
`clauseToCPLineq c`. -/
theorem cpDiv_scaled_clause {n : Nat} (c : Clause n) {d : Nat} (hd : 0 < d) :
    CPLineq.div d
      ⟨fun v => (d : Int) * (clauseToCPLineq c).coeffs v,
        1 - (d : Int) * intSum c (fun l => if l.sign then 0 else 1)⟩ =
      clauseToCPLineq c := by
  dsimp only [CPLineq.div, clauseToCPLineq]
  have hdNz : (d : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hd)
  congr 1
  · funext v
    exact Int.mul_ediv_cancel_left _ hdNz
  · exact ceilDiv_one_sub_mul hd _

private theorem distinctCount_append_singleton_le {α : Type} [DecidableEq α]
    (xs : List α) (a : α) :
    distinctCount (xs ++ [a]) ≤ distinctCount xs + 1 := by
  dsimp only [distinctCount]
  have hsub : ∀ x ∈ dedupLits (xs ++ [a]), x ∈ a :: dedupLits xs := by
    intro x hx
    rw [mem_dedupLits, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx1 | rfl
    · exact List.mem_cons_of_mem a (mem_dedupLits.mpr hx1)
    · exact List.mem_cons_self
  exact le_trans (nodup_length_le_of_subset _ _ (nodup_dedupLits _) hsub) (by simp)

/-- Fold a list of single literals into slot `base.length` of `base ++ [acc]`, keeping `base` intact
and bounding peak line space by `distinctCount base + 3`. -/
def cpFoldLiterals {n : Nat} (cnf : CNF n) (base : List (CPLineq n))
    (extras : List (Lit n)) (acc : CPLineq n) :
    { steps : List (CPSpaceStep n) //
      cpSpaceValid cnf (base ++ [acc]) steps = true ∧
      cpSpaceRun (base ++ [acc]) steps =
        base ++ [extras.foldl (fun cur l => cur.add (cpLitIneq l)) acc] ∧
      cpTraceLineSpace (base ++ [acc]) steps ≤ distinctCount base + 3 } := by
  induction extras generalizing acc with
  | nil =>
      refine ⟨[], rfl, rfl, ?_⟩
      apply cpTraceLineSpace_le
      intro m hm
      simp only [cpSpaceTrace, List.mem_singleton] at hm
      subst hm
      exact le_trans (distinctCount_append_singleton_le base acc) (by omega)
  | cons l ls ih =>
      let s1 := cpLitStep l
      have hs1 := cpLitStep_spec cnf (base ++ [acc]) l
      let cfg1 := base ++ [acc, cpLitIneq l]
      have hcfg1 : s1.next (base ++ [acc]) = cfg1 := by
        rw [hs1.2]; simp [cfg1, List.append_assoc]
      let acc' := acc.add (cpLitIneq l)
      let s2 : CPSpaceStep n := .add base.length (base.length + 1)
      have hs2 : s2.isValid cnf cfg1 = true := by
        simp only [s2, CPSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq, cfg1,
          List.length_append, List.length_cons, List.length_nil]
        omega
      let cfg2 := cfg1 ++ [acc']
      have hcfg2 : s2.next cfg1 = cfg2 := by
        dsimp only [s2, CPSpaceStep.next]
        have hget1 : cfg1.getD base.length (.zero n) = acc := by
          simp [cfg1, List.getD_eq_getElem?_getD]
        have hget2 : cfg1.getD (base.length + 1) (.zero n) = cpLitIneq l := by
          simp [cfg1, List.getD_eq_getElem?_getD]
        rw [hget1, hget2]
      let keep : List Nat := List.range base.length ++ [base.length + 2]
      let s3 : CPSpaceStep n := .erase keep
      have hkeepNodup : keep.Nodup := by
        rw [List.nodup_append]
        refine ⟨List.nodup_range, List.nodup_singleton _, fun x hx y hy heq => ?_⟩
        simp only [List.mem_singleton] at hy
        rw [List.mem_range] at hx
        omega
      have hkeepLt : ∀ i ∈ keep, i < cfg2.length := by
        intro i hi
        simp only [cfg2, cfg1, List.length_append, List.length_cons, List.length_nil]
        rcases List.mem_append.mp hi with h1 | h2
        · have := List.mem_range.mp h1; omega
        · simp only [List.mem_singleton] at h2; omega
      have hs3 : s3.isValid cnf cfg2 = true := by
        simp only [s3, CPSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true]
        exact ⟨hkeepNodup, hkeepLt⟩
      have hcfg3 : s3.next cfg2 = base ++ [acc'] := by
        dsimp only [s3, CPSpaceStep.next, keep]
        have := bb_map_range_snoc_getD base [acc, cpLitIneq l] acc' (.zero n) (base.length + 2)
          (by simp)
        simpa [cfg2, cfg1, List.append_assoc] using this
      let tail := ih acc'
      refine ⟨[s1, s2, s3] ++ tail.1, ?_, ?_, ?_⟩
      · rw [cpSpaceValid_append, Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · dsimp only [cpSpaceValid]
          rw [hs1.1, hcfg1, hs2, hcfg2, hs3]
          rfl
        · simp only [cpSpaceRun, hcfg1, hcfg2, hcfg3]
          exact tail.2.1
      · simp only [cpSpaceRun_append, cpSpaceRun, hcfg1, hcfg2, hcfg3]
        exact tail.2.2.1
      · apply cpTraceLineSpace_append_le
        · apply cpTraceLineSpace_le
          intro m hm
          have h1 := distinctCount_append_singleton_le base acc
          have h2 := distinctCount_append_singleton_le (base ++ [acc]) (cpLitIneq l)
          have h3 := distinctCount_append_singleton_le ((base ++ [acc]) ++ [cpLitIneq l]) acc'
          have h4 := distinctCount_append_singleton_le base acc'
          have hcfg1' : cfg1 = (base ++ [acc]) ++ [cpLitIneq l] := by
            simp [cfg1, List.append_assoc]
          have hcfg2' : cfg2 = ((base ++ [acc]) ++ [cpLitIneq l]) ++ [acc'] := by
            simp [cfg2, cfg1, List.append_assoc]
          dsimp only [cpSpaceTrace] at hm
          rw [hcfg1, hcfg2, hcfg3] at hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · omega
          · rw [hcfg1']; omega
          · rw [hcfg2']; omega
          · omega
        · simp only [cpSpaceRun, hcfg1, hcfg2, hcfg3]
          exact tail.2.2.2

/-- Divide slot `base.length` of `base ++ [acc]` by `d > 0` and erase the pre-division copy,
keeping `base` intact and line space at most `distinctCount base + 3`. -/
def cpDivAndKeep {n : Nat} (cnf : CNF n) (base : List (CPLineq n))
    (acc target : CPLineq n) (d : Nat) (hd : 0 < d)
    (hdiv : ∀ v ∈ List.finRange n, acc.coeffs v % (d : Int) = 0)
    (htarg : acc.div d = target) :
    { steps : List (CPSpaceStep n) //
      cpSpaceValid cnf (base ++ [acc]) steps = true ∧
      cpSpaceRun (base ++ [acc]) steps = base ++ [target] ∧
      cpTraceLineSpace (base ++ [acc]) steps ≤ distinctCount base + 3 } := by
  let cfg := base ++ [acc]
  let s1 : CPSpaceStep n := .div d base.length
  have hs1 : s1.isValid cnf cfg = true := by
    simp only [s1, CPSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      beq_iff_eq, cfg, List.length_append, List.length_singleton]
    refine ⟨⟨by omega, hd⟩, fun v hv => ?_⟩
    have hget : cfg.getD base.length (.zero n) = acc := by simp [cfg, List.getD_eq_getElem?_getD]
    rw [hget]
    exact hdiv v hv
  let cfg1 := cfg ++ [target]
  have hcfg1 : s1.next (base ++ [acc]) = cfg1 := by
    dsimp only [s1, CPSpaceStep.next, cfg1, cfg]
    have hget : (base ++ [acc]).getD base.length (.zero n) = acc := by
      simp [List.getD_eq_getElem?_getD]
    rw [hget, htarg]
  let keep := List.range base.length ++ [base.length + 1]
  let s2 : CPSpaceStep n := .erase keep
  have hs2 : s2.isValid cnf cfg1 = true := by
    simp only [s2, CPSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨List.nodup_range, List.nodup_singleton _, fun x hx y hy heq => ?_⟩
      simp only [List.mem_singleton] at hy; rw [List.mem_range] at hx; omega
    · intro i hi
      simp only [cfg1, cfg, List.length_append, List.length_singleton]
      rcases List.mem_append.mp hi with h1 | h2
      · have := List.mem_range.mp h1; omega
      · simp only [List.mem_singleton] at h2; omega
  have hcfg2 : s2.next cfg1 = base ++ [target] := by
    dsimp only [s2, CPSpaceStep.next, keep]
    have := bb_map_range_snoc_getD base [acc] target (.zero n) (base.length + 1) (by simp)
    simpa [cfg1, cfg, List.append_assoc] using this
  refine ⟨[s1, s2], ?_, ?_, ?_⟩
  · dsimp only [cpSpaceValid]
    rw [hs1, hcfg1, hs2]
    rfl
  · dsimp only [cpSpaceRun]
    rw [hcfg1, hcfg2]
  · apply cpTraceLineSpace_le
    intro m hm
    have h1 := distinctCount_append_singleton_le base acc
    have h2 := distinctCount_append_singleton_le (base ++ [acc]) target
    have h3 := distinctCount_append_singleton_le base target
    dsimp only [cpSpaceTrace] at hm
    rw [hcfg1, hcfg2] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · omega
    · exact le_trans h2 (by omega)
    · omega

private theorem foldl_cpLitIneq_add_eq {n : Nat} (xs baseL : Clause n) :
    xs.foldl (fun cur l => cur.add (cpLitIneq l)) (clauseToCPLineq baseL) =
      clauseToCPLineq (xs.reverse ++ baseL) := by
  induction xs generalizing baseL with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.cons_append,
        List.nil_append]
      rw [← clauseToCPLineq_cons x baseL]
      exact ih (x :: baseL)

private def litMissingCopies {n : Nat} (d : Nat) (L u : Clause n) : List (Lit n) :=
  u.flatMap fun lt => List.replicate (d - L.count lt) lt

private theorem litMissingCopies_count {n : Nat} (d : Nat) (L c : Clause n) (lt : Lit n) :
    (litMissingCopies d L c).count lt = (d - L.count lt) * c.count lt := by
  induction c with
  | nil => simp [litMissingCopies]
  | cons x xs ih =>
      dsimp only [litMissingCopies] at ih ⊢
      rw [List.flatMap_cons, List.count_append, ih]
      by_cases h : lt = x
      · subst h
        simp [List.count_replicate, List.count_cons]
        ring
      · have hne : x ≠ lt := Ne.symm h
        simp [List.count_replicate, List.count_cons, beq_false_of_ne h, beq_false_of_ne hne]

private theorem litMissingCopies_perm_scaled {n : Nat} (d : Nat) (c L : Clause n)
    (hc : c.Nodup) (hsub : ∀ lt ∈ L, lt ∈ c) (hcnt : ∀ lt ∈ c, L.count lt ≤ d) :
    ((litMissingCopies d L c).reverse ++ L).Perm ((List.replicate d ()).flatMap fun _ => c) := by
  rw [List.perm_iff_count]
  intro lt
  rw [List.count_append, List.count_reverse]
  have hrep : ((List.replicate d ()).flatMap fun _ => c).count lt = d * c.count lt := by
    clear hsub hcnt hc L
    induction d with
    | zero => simp
    | succ d ih =>
        rw [List.replicate_succ, List.flatMap_cons, List.count_append, ih, Nat.succ_mul]
        omega
  rw [hrep, litMissingCopies_count d L c lt]
  by_cases hmem : lt ∈ c
  · rw [List.nodup_iff_count_eq_one.mp hc lt hmem]
    have hle := hcnt lt hmem
    omega
  · have hnotL : lt ∉ L := fun h => hmem (hsub lt h)
    rw [List.count_eq_zero.mpr hmem, List.count_eq_zero.mpr hnotL]
    simp

private theorem clauseToCPLineq_rep {n : Nat} (d : Nat) (c : Clause n) :
    clauseToCPLineq ((List.replicate d ()).flatMap fun _ => c) =
      ⟨fun v => (d : Int) * (clauseToCPLineq c).coeffs v,
        1 - (d : Int) * intSum c (fun l => if l.sign then 0 else 1)⟩ := by
  induction d with
  | zero =>
      simp only [List.replicate_zero, List.flatMap_nil, clauseToCPLineq, Nat.cast_zero, zero_mul,
        sub_zero]
      have hz : (fun v : Fin n => intSum [] (fun l : Lit n => if (l.var == v) = true then
          if l.sign = true then (1 : Int) else -1 else 0)) = fun _ => 0 := funext fun _ => intSum_nil _
      rw [hz, intSum_nil]
      rfl
  | succ d ih =>
      simp only [List.replicate_succ, List.flatMap_cons]
      have hadd : ∀ a b : Clause n,
          clauseToCPLineq (a ++ b) =
            ⟨fun v => (clauseToCPLineq a).coeffs v + (clauseToCPLineq b).coeffs v,
              (clauseToCPLineq a).rhs + (clauseToCPLineq b).rhs - 1⟩ := by
        intro a b
        dsimp only [clauseToCPLineq]
        congr 1
        · funext v; rw [intSum_append]
        · rw [intSum_append]; omega
      rw [hadd, ih]
      dsimp only [clauseToCPLineq]
      congr 1
      · funext v; push_cast; ring
      · push_cast; ring

/-- Normalize a clause inequality `clauseToCPLineq L` (`L ⊆ c`) into `clauseToCPLineq c` (`c` nodup)
on slot `base.length`, keeping `base` intact and peak line space `≤ distinctCount base + 3`. -/
def cpNormalizeFromList {n : Nat} (cnf : CNF n) (base : List (CPLineq n))
    (L c : Clause n) (hc : c.Nodup) (hsub : ∀ lt ∈ L, lt ∈ c) :
    { steps : List (CPSpaceStep n) //
      cpSpaceValid cnf (base ++ [clauseToCPLineq L]) steps = true ∧
      cpSpaceRun (base ++ [clauseToCPLineq L]) steps = base ++ [clauseToCPLineq c] ∧
      cpTraceLineSpace (base ++ [clauseToCPLineq L]) steps ≤ distinctCount base + 3 } := by
  let d := L.length + 1
  have hd : 0 < d := Nat.succ_pos L.length
  let extras := litMissingCopies d L c
  have hcnt : ∀ lt ∈ c, L.count lt ≤ d := fun lt _ => Nat.le_trans List.count_le_length (Nat.le_succ _)
  let sFold := cpFoldLiterals cnf base extras (clauseToCPLineq L)
  let acc' := extras.foldl (fun cur l => cur.add (cpLitIneq l)) (clauseToCPLineq L)
  have hfoldEq : acc' = clauseToCPLineq (extras.reverse ++ L) := foldl_cpLitIneq_add_eq extras L
  have hperm := litMissingCopies_perm_scaled d c L hc hsub hcnt
  have hScaled : clauseToCPLineq (extras.reverse ++ L) =
      ⟨fun v => (d : Int) * (clauseToCPLineq c).coeffs v,
        1 - (d : Int) * intSum c (fun l => if l.sign then 0 else 1)⟩ :=
    (clauseToCPLineq_eq_of_perm hperm).trans (clauseToCPLineq_rep d c)
  have hacc' : acc' = ⟨fun v => (d : Int) * (clauseToCPLineq c).coeffs v,
      1 - (d : Int) * intSum c (fun l => if l.sign then 0 else 1)⟩ := hfoldEq.trans hScaled
  have hdiv : ∀ v ∈ List.finRange n, acc'.coeffs v % (d : Int) = 0 := fun v _ => by
    rw [hacc']; exact Int.mul_emod_right _ _
  have htarg : acc'.div d = clauseToCPLineq c := by
    rw [hacc']; exact cpDiv_scaled_clause c hd
  let sDiv := cpDivAndKeep cnf base acc' (clauseToCPLineq c) d hd hdiv htarg
  refine ⟨sFold.1 ++ sDiv.1, ?_, ?_, ?_⟩
  · rw [cpSpaceValid_append, Bool.and_eq_true]
    exact ⟨sFold.2.1, by rw [sFold.2.2.1]; exact sDiv.2.1⟩
  · rw [cpSpaceRun_append, sFold.2.2.1]; exact sDiv.2.2.1
  · exact cpTraceLineSpace_append_le _ sFold.1 sDiv.1 sFold.2.2.2
      (by rw [sFold.2.2.1]; exact sDiv.2.2.2)

private theorem cpResolvePair_eq {n : Nat} {v : Fin n} {cL cR : Clause n}
    (hvL : ⟨v, true⟩ ∈ cL) (hvR : ⟨v, false⟩ ∈ cR)
    (_hndL : cL.Nodup) (_hndR : cR.Nodup) :
    (clauseToCPLineq cL).add (clauseToCPLineq cR) =
      clauseToCPLineq (cL.erase ⟨v, true⟩ ++ cR.erase ⟨v, false⟩) := by
  have hpL : cL.Perm (⟨v, true⟩ :: cL.erase ⟨v, true⟩) :=
    List.perm_cons_erase hvL
  have hpR : cR.Perm (⟨v, false⟩ :: cR.erase ⟨v, false⟩) :=
    List.perm_cons_erase hvR
  rw [clauseToCPLineq_eq_of_perm hpL, clauseToCPLineq_eq_of_perm hpR]
  dsimp only [clauseToCPLineq, CPLineq.add]
  congr 1
  · funext w
    rw [intSum_cons, intSum_cons, intSum_append]
    by_cases hw : v = w
    · subst hw; simp [beq_self_eq_true]; omega
    · have hbf : (v == w) = false := beq_false_of_ne hw
      simp [hbf]
  · rw [intSum_cons, intSum_cons, intSum_append]
    simp; omega

private structure CPResSimOut (n : Nat) (cnf : CNF n) (resCfg : List (Clause n))
    (ss : List (ResSpaceStep n)) where
  steps : List (CPSpaceStep n)
  valid : cpSpaceValid cnf (resCfg.map fun c => clauseToCPLineq (dedupLits c)) steps = true
  runEq : cpSpaceRun (resCfg.map fun c => clauseToCPLineq (dedupLits c)) steps =
    (resSpaceRun resCfg ss).map fun c => clauseToCPLineq (dedupLits c)
  spaceLe : cpTraceLineSpace (resCfg.map fun c => clauseToCPLineq (dedupLits c)) steps ≤
    resTraceClauseSpace resCfg ss + 3

private def cpSimulateResAux {n : Nat} (cnf : CNF n) :
    ∀ (resCfg : List (Clause n)) (ss : List (ResSpaceStep n)),
      resSpaceValid cnf resCfg ss = true →
      CPResSimOut n cnf resCfg ss
  | resCfg, [], _ =>
      { steps := []
        valid := rfl
        runEq := rfl
        spaceLe := by
          apply cpTraceLineSpace_le
          intro m hm
          simp only [cpSpaceTrace, List.mem_singleton] at hm
          subst hm
          dsimp only [resTraceClauseSpace]
          exact le_trans (distinctCount_clauseToCPLineq_dedup_le resCfg)
            (le_trans (bb_mem_le_foldl_max cfgResClauseSpace
              (xs := resSpaceTrace resCfg []) List.mem_cons_self 0) (by omega)) }
  | resCfg, s :: ss, hval =>
      let hparts := Bool.and_eq_true _ _ |>.mp hval
      let hs := hparts.1
      let hrest := hparts.2
      let base := resCfg.map fun c => clauseToCPLineq (dedupLits c)
      match hstep : s with
      | .axiomClause c => by
          let tail := cpSimulateResAux cnf (ResSpaceStep.next resCfg (.axiomClause c)) ss
            (by simpa [hstep] using hrest)
          let sAx : CPSpaceStep n := .axiomClause c
          let hsub : ∀ lt ∈ c, lt ∈ dedupLits c := fun lt hlt => mem_dedupLits.mpr hlt
          let norm := cpNormalizeFromList cnf base c (dedupLits c) (nodup_dedupLits c) hsub
          let midSteps := sAx :: norm.1
          have hsAx : sAx.isValid cnf base = true := by
            simpa [sAx, hstep, CPSpaceStep.isValid, ResSpaceStep.isValid] using hs
          have hmidVal : cpSpaceValid cnf base midSteps = true := by
            simp only [midSteps, cpSpaceValid, Bool.and_eq_true]
            exact ⟨hsAx, norm.2.1⟩
          have hmidRun : cpSpaceRun base midSteps = base ++ [clauseToCPLineq (dedupLits c)] := by
            simp only [midSteps, cpSpaceRun, CPSpaceStep.next]
            exact norm.2.2.1
          have hnextBase : base ++ [clauseToCPLineq (dedupLits c)] =
              (ResSpaceStep.next resCfg (.axiomClause c)).map
                (fun d => clauseToCPLineq (dedupLits d)) := by
            simp [base, ResSpaceStep.next]
          have hmidSpace : cpTraceLineSpace base midSteps ≤ cfgResClauseSpace resCfg + 3 := by
            apply cpTraceLineSpace_le
            intro m hm
            simp only [midSteps, cpSpaceTrace, CPSpaceStep.next] at hm
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact le_trans (distinctCount_clauseToCPLineq_dedup_le resCfg) (by omega)
            · have hle := le_trans (bb_mem_le_foldl_max distinctCount hm' 0) norm.2.2.2
              exact le_trans hle (Nat.add_le_add_right (distinctCount_clauseToCPLineq_dedup_le resCfg) 3)
          exact
            { steps := midSteps ++ tail.steps
              valid := by
                rw [cpSpaceValid_append, Bool.and_eq_true]
                exact ⟨hmidVal, by rw [hmidRun, hnextBase]; exact tail.valid⟩
              runEq := by
                rw [cpSpaceRun_append, hmidRun, hnextBase]
                exact tail.runEq
              spaceLe := by
                apply cpTraceLineSpace_append_le
                · exact le_trans hmidSpace
                    (Nat.add_le_add_right (bb_mem_le_foldl_max cfgResClauseSpace
                      (xs := resSpaceTrace resCfg (.axiomClause c :: ss)) List.mem_cons_self 0) 3)
                · rw [hmidRun, hnextBase]
                  exact le_trans tail.spaceLe (by
                    apply Nat.add_le_add_right
                    apply resTraceClauseSpace_le
                    intro m hm
                    exact bb_mem_le_foldl_max cfgResClauseSpace
                      (xs := resSpaceTrace resCfg (.axiomClause c :: ss))
                      (List.mem_cons_of_mem _ hm) 0) }
      | .weaken idx c => by
          let tail := cpSimulateResAux cnf (ResSpaceStep.next resCfg (.weaken idx c)) ss
            (by simpa [hstep] using hrest)
          let hs' : (ResSpaceStep.weaken idx c).isValid cnf resCfg = true := hstep ▸ hs
          have hidxOpt : ∃ hidx : idx < resCfg.length,
              (resCfg[idx]'hidx).all (fun lt => decide (lt ∈ c)) = true := by
            dsimp only [ResSpaceStep.isValid] at hs'
            cases hq : resCfg[idx]? with
            | none => rw [hq] at hs'; cases hs'
            | some c₀ =>
                rw [hq] at hs'
                have hlt : idx < resCfg.length := by
                  by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hq; cases hq
                have hc₀ : resCfg[idx]'hlt = c₀ :=
                  Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hq)
                exact ⟨hlt, hc₀.symm ▸ hs'⟩
          have hidx := hidxOpt.1
          let c₀ := dedupLits (resCfg[idx]'hidx)
          let sCopy : CPSpaceStep n := .scale 1 idx
          have hsCopy : sCopy.isValid cnf base = true := by
            simp only [sCopy, CPSpaceStep.isValid, decide_eq_true_eq, base, List.length_map]
            exact hidx
          have hcopyEq : sCopy.next base = base ++ [clauseToCPLineq c₀] := by
            dsimp only [sCopy, CPSpaceStep.next]
            have hget : base.getD idx (.zero n) = clauseToCPLineq c₀ := by
              simp [base, c₀, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem hidx]
            rw [hget]
            rcases clauseToCPLineq c₀ with ⟨cs, r⟩
            simp [CPLineq.scale]
          have hsub : ∀ lt ∈ c₀, lt ∈ dedupLits c := fun lt hlt => by
            rw [mem_dedupLits]
            exact of_decide_eq_true (List.all_eq_true.mp hidxOpt.2 lt (mem_dedupLits.mp hlt))
          let norm := cpNormalizeFromList cnf base c₀ (dedupLits c) (nodup_dedupLits c) hsub
          let midSteps := sCopy :: norm.1
          have hmidVal : cpSpaceValid cnf base midSteps = true := by
            simp only [midSteps, cpSpaceValid, Bool.and_eq_true, hsCopy, hcopyEq, norm.2.1, and_self]
          have hmidRun : cpSpaceRun base midSteps = base ++ [clauseToCPLineq (dedupLits c)] := by
            simp only [midSteps, cpSpaceRun, hcopyEq]; exact norm.2.2.1
          have hnextBase : base ++ [clauseToCPLineq (dedupLits c)] =
              (ResSpaceStep.next resCfg (.weaken idx c)).map
                (fun d => clauseToCPLineq (dedupLits d)) := by
            simp [base, ResSpaceStep.next]
          have hmidSpace : cpTraceLineSpace base midSteps ≤ cfgResClauseSpace resCfg + 3 := by
            apply cpTraceLineSpace_le
            intro m hm
            simp only [midSteps, cpSpaceTrace, hcopyEq] at hm
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact le_trans (distinctCount_clauseToCPLineq_dedup_le resCfg) (by omega)
            · exact le_trans (le_trans (bb_mem_le_foldl_max distinctCount hm' 0) norm.2.2.2)
                (Nat.add_le_add_right (distinctCount_clauseToCPLineq_dedup_le resCfg) 3)
          exact
            { steps := midSteps ++ tail.steps
              valid := by
                rw [cpSpaceValid_append, Bool.and_eq_true]
                exact ⟨hmidVal, by rw [hmidRun, hnextBase]; exact tail.valid⟩
              runEq := by
                rw [cpSpaceRun_append, hmidRun, hnextBase]
                exact tail.runEq
              spaceLe := by
                apply cpTraceLineSpace_append_le
                · exact le_trans hmidSpace
                    (Nat.add_le_add_right (bb_mem_le_foldl_max cfgResClauseSpace
                      (xs := resSpaceTrace resCfg (.weaken idx c :: ss)) List.mem_cons_self 0) 3)
                · rw [hmidRun, hnextBase]
                  exact le_trans tail.spaceLe (by
                    apply Nat.add_le_add_right
                    apply resTraceClauseSpace_le
                    intro m hm
                    exact bb_mem_le_foldl_max cfgResClauseSpace
                      (xs := resSpaceTrace resCfg (.weaken idx c :: ss))
                      (List.mem_cons_of_mem _ hm) 0) }
      | .resolve v iL iR c => by
          let tail := cpSimulateResAux cnf (ResSpaceStep.next resCfg (.resolve v iL iR c)) ss
            (by simpa [hstep] using hrest)
          let hs' : (ResSpaceStep.resolve v iL iR c).isValid cnf resCfg = true := hstep ▸ hs
          have hOpt : ∃ (hiL : iL < resCfg.length) (hiR : iR < resCfg.length),
              (decide (⟨v, true⟩ ∈ resCfg[iL]'hiL) && decide (⟨v, false⟩ ∈ resCfg[iR]'hiR) &&
              (resCfg[iL]'hiL).all (fun lt => decide (lt = ⟨v, true⟩) || decide (lt ∈ c)) &&
              (resCfg[iR]'hiR).all (fun lt => decide (lt = ⟨v, false⟩) || decide (lt ∈ c))) = true := by
            dsimp only [ResSpaceStep.isValid] at hs'
            cases hL : resCfg[iL]? with
            | none => rw [hL] at hs'; cases hs'
            | some cL =>
                cases hR : resCfg[iR]? with
                | none => rw [hL, hR] at hs'; cases hs'
                | some cR =>
                    rw [hL, hR] at hs'
                    have hiL : iL < resCfg.length := by
                      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hL; cases hL
                    have hiR : iR < resCfg.length := by
                      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hR; cases hR
                    have hcL : resCfg[iL]'hiL = cL :=
                      Option.some.inj ((List.getElem?_eq_getElem hiL).symm.trans hL)
                    have hcR : resCfg[iR]'hiR = cR :=
                      Option.some.inj ((List.getElem?_eq_getElem hiR).symm.trans hR)
                    exact ⟨hiL, hiR, hcL.symm ▸ hcR.symm ▸ hs'⟩
          have hiL := hOpt.1
          have hiR := hOpt.2.1
          have hcond := hOpt.2.2
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hcond
          let cL := dedupLits (resCfg[iL]'hiL)
          let cR := dedupLits (resCfg[iR]'hiR)
          have hvL : ⟨v, true⟩ ∈ cL := mem_dedupLits.mpr hcond.1.1.1
          have hvR : ⟨v, false⟩ ∈ cR := mem_dedupLits.mpr hcond.1.1.2
          let sAdd : CPSpaceStep n := .add iL iR
          have hsAdd : sAdd.isValid cnf base = true := by
            simp only [sAdd, CPSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq, base,
              List.length_map]
            exact ⟨hiL, hiR⟩
          let merged := cL.erase ⟨v, true⟩ ++ cR.erase ⟨v, false⟩
          have haddEq : sAdd.next base = base ++ [clauseToCPLineq merged] := by
            dsimp only [sAdd, CPSpaceStep.next]
            have hgetL : base.getD iL (.zero n) = clauseToCPLineq cL := by
              simp [base, cL, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem hiL]
            have hgetR : base.getD iR (.zero n) = clauseToCPLineq cR := by
              simp [base, cR, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem hiR]
            rw [hgetL, hgetR, cpResolvePair_eq hvL hvR (nodup_dedupLits _) (nodup_dedupLits _)]
          have hsub : ∀ lt ∈ merged, lt ∈ dedupLits c := by
            intro lt hlt
            rw [mem_dedupLits]
            rcases List.mem_append.mp hlt with hLmem | hRmem
            · have hne : lt ≠ ⟨v, true⟩ := fun heq => by
                subst heq
                exact (List.Nodup.not_mem_erase (nodup_dedupLits _)) hLmem
              have hmemL : lt ∈ resCfg[iL]'hiL := mem_dedupLits.mp (List.mem_of_mem_erase hLmem)
              rcases hcond.1.2 lt hmemL with hbad | hok
              · exact False.elim (hne hbad)
              · exact hok
            · have hne : lt ≠ ⟨v, false⟩ := fun heq => by
                subst heq
                exact (List.Nodup.not_mem_erase (nodup_dedupLits _)) hRmem
              have hmemR : lt ∈ resCfg[iR]'hiR := mem_dedupLits.mp (List.mem_of_mem_erase hRmem)
              rcases hcond.2 lt hmemR with hbad | hok
              · exact False.elim (hne hbad)
              · exact hok
          let norm := cpNormalizeFromList cnf base merged (dedupLits c) (nodup_dedupLits c) hsub
          let midSteps := sAdd :: norm.1
          have hmidVal : cpSpaceValid cnf base midSteps = true := by
            simp only [midSteps, cpSpaceValid, Bool.and_eq_true, hsAdd, haddEq, norm.2.1, and_self]
          have hmidRun : cpSpaceRun base midSteps = base ++ [clauseToCPLineq (dedupLits c)] := by
            simp only [midSteps, cpSpaceRun, haddEq]; exact norm.2.2.1
          have hnextBase : base ++ [clauseToCPLineq (dedupLits c)] =
              (ResSpaceStep.next resCfg (.resolve v iL iR c)).map
                (fun d => clauseToCPLineq (dedupLits d)) := by
            simp [base, ResSpaceStep.next]
          have hmidSpace : cpTraceLineSpace base midSteps ≤ cfgResClauseSpace resCfg + 3 := by
            apply cpTraceLineSpace_le
            intro m hm
            simp only [midSteps, cpSpaceTrace, haddEq] at hm
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact le_trans (distinctCount_clauseToCPLineq_dedup_le resCfg) (by omega)
            · exact le_trans (le_trans (bb_mem_le_foldl_max distinctCount hm' 0) norm.2.2.2)
                (Nat.add_le_add_right (distinctCount_clauseToCPLineq_dedup_le resCfg) 3)
          exact
            { steps := midSteps ++ tail.steps
              valid := by
                rw [cpSpaceValid_append, Bool.and_eq_true]
                exact ⟨hmidVal, by rw [hmidRun, hnextBase]; exact tail.valid⟩
              runEq := by
                rw [cpSpaceRun_append, hmidRun, hnextBase]
                exact tail.runEq
              spaceLe := by
                apply cpTraceLineSpace_append_le
                · exact le_trans hmidSpace
                    (Nat.add_le_add_right (bb_mem_le_foldl_max cfgResClauseSpace
                      (xs := resSpaceTrace resCfg (.resolve v iL iR c :: ss))
                      List.mem_cons_self 0) 3)
                · rw [hmidRun, hnextBase]
                  exact le_trans tail.spaceLe (by
                    apply Nat.add_le_add_right
                    apply resTraceClauseSpace_le
                    intro m hm
                    exact bb_mem_le_foldl_max cfgResClauseSpace
                      (xs := resSpaceTrace resCfg (.resolve v iL iR c :: ss))
                      (List.mem_cons_of_mem _ hm) 0) }
      | .erase keep => by
          let tail := cpSimulateResAux cnf (ResSpaceStep.next resCfg (.erase keep)) ss
            (by simpa [hstep] using hrest)
          let hs' : (ResSpaceStep.erase keep).isValid cnf resCfg = true := hstep ▸ hs
          let sEr : CPSpaceStep n := .erase keep
          have hsEr : sEr.isValid cnf base = true := by
            simpa [sEr, CPSpaceStep.isValid, ResSpaceStep.isValid, base, List.length_map] using hs'
          have hnextBase : sEr.next base =
              (ResSpaceStep.next resCfg (.erase keep)).map
                (fun d => clauseToCPLineq (dedupLits d)) := by
            dsimp only [sEr, CPSpaceStep.next, ResSpaceStep.next, base]
            rw [List.map_map]
            apply List.map_congr_left
            intro i hi
            simp only [Function.comp_def]
            have hiLt : i < resCfg.length := by
              simp only [ResSpaceStep.isValid, Bool.and_eq_true, List.all_eq_true,
                decide_eq_true_eq] at hs'
              exact hs'.2 i hi
            simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hiLt]
          exact
            { steps := sEr :: tail.steps
              valid := by
                dsimp only [cpSpaceValid]
                rw [hsEr, hnextBase]
                exact Bool.and_eq_true _ _ |>.mpr ⟨rfl, tail.valid⟩
              runEq := by
                dsimp only [cpSpaceRun, resSpaceRun]
                rw [hnextBase]
                exact tail.runEq
              spaceLe := by
                apply cpTraceLineSpace_le
                intro m hm
                dsimp only [cpSpaceTrace] at hm
                rw [hnextBase] at hm
                rcases List.mem_cons.mp hm with rfl | hm'
                · exact le_trans (distinctCount_clauseToCPLineq_dedup_le resCfg)
                    (le_trans (bb_mem_le_foldl_max cfgResClauseSpace
                      (xs := resSpaceTrace resCfg (.erase keep :: ss)) List.mem_cons_self 0)
                      (Nat.le_add_right _ 3))
                · have hle := le_trans (bb_mem_le_foldl_max distinctCount hm' 0) tail.spaceLe
                  refine le_trans hle (Nat.add_le_add_right ?_ 3)
                  apply resTraceClauseSpace_le
                  intro x hx
                  exact bb_mem_le_foldl_max cfgResClauseSpace
                    (xs := resSpaceTrace resCfg (.erase keep :: ss))
                    (List.mem_cons_of_mem _ hx) 0 }

/-- Space-preserving simulation of Blackboard Resolution by Cutting Planes (ABRW02, choice-free):
every `ResSpaceProof cnf` compiles into a `CPSpaceProof cnf` with
`cpLineSpace π' ≤ resClauseSpace π + 3`. -/
def cp_simulates_res_preserving_space {n : Nat} {cnf : CNF n} (π : ResSpaceProof cnf) :
    { π' : CPSpaceProof cnf // cpLineSpace π' ≤ resClauseSpace π + 3 } :=
  let sim := cpSimulateResAux cnf [] π.steps π.valid
  have hcontra : ∃ l ∈ cpSpaceRun [] sim.steps, l.isContradiction = true := by
    have hrun := sim.runEq
    change cpSpaceRun [] sim.steps = (resSpaceRun [] π.steps).map _ at hrun
    rw [hrun]
    refine ⟨clauseToCPLineq [], List.mem_map.mpr ⟨[], π.derives_nil, rfl⟩, ?_⟩
    simp [CPLineq.isContradiction, clauseToCPLineq]
  ⟨{ steps := sim.steps, valid := sim.valid, derives_contra := hcontra }, sim.spaceLe⟩

/-! ## Section 2: `PCR` Space-Preserving Simulation of Resolution (ABRW02, FLNRT15) -/

private theorem support_const_card_le_one {F : Type} [CommRing F] {m : Nat} (a : F) :
    (MvPolynomial.C a : MvPolynomial (Fin m) F).support.card ≤ 1 := by
  classical
  rw [MvPolynomial.C_apply]
  exact le_trans (Finset.card_le_card MvPolynomial.support_monomial_subset) (by simp)

private theorem support_X_mul_card_le {F : Type} [CommRing F] {m : Nat}
    (v : Fin m) (q : MvPolynomial (Fin m) F) :
    (MvPolynomial.X v * q).support.card ≤ q.support.card := by
  classical
  have hsum : MvPolynomial.X v * q =
      ∑ e ∈ q.support, MvPolynomial.monomial (e + Finsupp.single v 1) (q.coeff e) := by
    conv_lhs => rw [MvPolynomial.as_sum q]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← pow_one (MvPolynomial.X v : MvPolynomial (Fin m) F), MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, add_comm]
  have hsub : (MvPolynomial.X v * q).support ⊆ q.support.image (fun e => e + Finsupp.single v 1) := by
    intro e he
    rw [hsum] at he
    have := MvPolynomial.support_sum he
    rw [Finset.mem_biUnion] at this
    obtain ⟨e₀, he₀, heMem⟩ := this
    have heEq : e = e₀ + Finsupp.single v 1 := Finset.mem_singleton.mp
      (MvPolynomial.support_monomial_subset heMem)
    exact Finset.mem_image.mpr ⟨e₀, he₀, heEq.symm⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

private theorem support_twinLin_card_le {F : Type} [CommRing F] {n : Nat} (v : Fin n) :
    ((MvPolynomial.X ⟨v.val, by have := v.isLt; omega⟩ : MvPolynomial (Fin (2 * n)) F) +
      (MvPolynomial.X ⟨n + v.val, by have := v.isLt; omega⟩ : MvPolynomial (Fin (2 * n)) F) -
      (1 : MvPolynomial (Fin (2 * n)) F)).support.card ≤ 3 := by
  classical
  let p₁ : MvPolynomial (Fin (2 * n)) F := MvPolynomial.X ⟨v.val, by have := v.isLt; omega⟩
  let p₂ : MvPolynomial (Fin (2 * n)) F := MvPolynomial.X ⟨n + v.val, by have := v.isLt; omega⟩
  have h1 : p₁.support.card ≤ 1 := by
    rw [← pow_one p₁, show p₁ = MvPolynomial.X ⟨v.val, by have := v.isLt; omega⟩ from rfl,
      MvPolynomial.X_pow_eq_monomial]
    exact le_trans (Finset.card_le_card MvPolynomial.support_monomial_subset) (by simp)
  have h2 : p₂.support.card ≤ 1 := by
    rw [← pow_one p₂, show p₂ = MvPolynomial.X ⟨n + v.val, by have := v.isLt; omega⟩ from rfl,
      MvPolynomial.X_pow_eq_monomial]
    exact le_trans (Finset.card_le_card MvPolynomial.support_monomial_subset) (by simp)
  have h3 : (-1 : MvPolynomial (Fin (2 * n)) F).support.card ≤ 1 := by
    have hcm := support_const_card_le_one (m := 2 * n) (-1 : F)
    simpa only [map_neg, map_one] using hcm
  rw [sub_eq_add_neg]
  calc
    (p₁ + p₂ + (-1)).support.card ≤
        (p₁ + p₂).support.card + (-1 : MvPolynomial (Fin (2 * n)) F).support.card :=
      le_trans (Finset.card_le_card MvPolynomial.support_add) (Finset.card_union_le _ _)
    _ ≤ (p₁.support.card + p₂.support.card) + 1 :=
      Nat.add_le_add (le_trans (Finset.card_le_card MvPolynomial.support_add)
        (Finset.card_union_le _ _)) h3
    _ ≤ 3 := by omega

private theorem support_bool_card_le {F : Type} [CommRing F] {m : Nat} (v : Fin m) :
    (MvPolynomial.X v ^ 2 - (MvPolynomial.X v : MvPolynomial (Fin m) F)).support.card ≤ 2 := by
  classical
  have h1 : (MvPolynomial.X v ^ 2 : MvPolynomial (Fin m) F).support.card ≤ 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
    exact le_trans (Finset.card_le_card MvPolynomial.support_monomial_subset) (by simp)
  have h2 : (-(MvPolynomial.X v : MvPolynomial (Fin m) F)).support.card ≤ 1 := by
    have hneg : -(MvPolynomial.X v : MvPolynomial (Fin m) F) =
        MvPolynomial.X v * MvPolynomial.C (-1 : F) := by simp
    rw [hneg]
    exact le_trans (support_X_mul_card_le v _) (support_const_card_le_one _)
  rw [sub_eq_add_neg]
  exact le_trans (le_trans (Finset.card_le_card MvPolynomial.support_add)
    (Finset.card_union_le _ _)) (by omega)

private theorem pcr_prod_card_le_one {F : Type} [CommRing F] {m : Nat} (vs : List (Fin m))
    (c : F) :
    (MvPolynomial.C c * (vs.map MvPolynomial.X).prod).support.card ≤ 1 := by
  classical
  induction vs with
  | nil =>
      simp only [List.map_nil, List.prod_nil, mul_one]
      exact support_const_card_le_one (m := m) c
  | cons u us ih =>
      simp only [List.map_cons, List.prod_cons]
      have heq : MvPolynomial.C c * (MvPolynomial.X u * (us.map MvPolynomial.X).prod) =
          MvPolynomial.X u * (MvPolynomial.C c * (us.map MvPolynomial.X).prod) := by ring
      rw [heq]
      exact le_trans (support_X_mul_card_le u _) ih

private theorem card_pcrPolyMonomials_pcrClausePoly_le_one {F : Type} [CommRing F] {n : Nat}
    (c : Clause n) :
    (pcrPolyMonomials (pcrClausePoly F c)).card ≤ 1 :=
  card_pcrPolyMonomials_le_length (pcrClausePoly F c)

private theorem cfgPCRMonomialSpace_append_singleton_le {F : Type} [CommRing F] {m : Nat}
    (cfg : List (SparsePoly F m)) (p : SparsePoly F m) {k : Nat}
    (hk : (pcrPolyMonomials p).card ≤ k) :
    cfgPCRMonomialSpace (cfg ++ [p]) ≤ cfgPCRMonomialSpace cfg + k := by
  simp only [cfgPCRMonomialSpace, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, add_zero]
  exact Nat.add_le_add_left hk _

private theorem cfgPCRMonomialSpace_pcrClauseMap_le {F : Type} [CommRing F] {n : Nat}
    (cfg : List (Clause n)) :
    cfgPCRMonomialSpace (cfg.map fun c => pcrClausePoly F (dedupLits c)) ≤ cfg.length := by
  dsimp only [cfgPCRMonomialSpace]
  induction cfg with
  | nil => simp
  | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := card_pcrPolyMonomials_pcrClausePoly_le_one (F := F) (dedupLits c)
      omega

private theorem nodup_range_snoc (a b : Nat) (h : a ≤ b) :
    (List.range a ++ [b]).Nodup := by
  rw [List.nodup_append]
  refine ⟨List.nodup_range, List.nodup_singleton _, fun x hx y hy heq => ?_⟩
  simp only [List.mem_singleton] at hy
  rw [List.mem_range] at hx
  omega

private noncomputable def pcrSpaceMulVarLoop {F : Type} [CommRing F] {n : Nat} (cnf : CNF n)
    (base : List (SparsePoly F (2 * n))) (vars : List (Fin (2 * n)))
    (seedPoly : MvPolynomial (Fin (2 * n)) F) {M : Nat}
    (hseedCard : ∀ vs : List (Fin (2 * n)), ((vs.map MvPolynomial.X).prod * seedPoly).support.card ≤ M) :
    { steps : List (PCRSpaceStep F n) //
      pcrSpaceValid cnf (base ++ [mvPolyToSparsePoly seedPoly]) steps ∧
      pcrSpaceRun (base ++ [mvPolyToSparsePoly seedPoly]) steps =
        base ++ [mvPolyToSparsePoly ((vars.map MvPolynomial.X).prod * seedPoly)] ∧
      pcrTraceMonomialSpace (base ++ [mvPolyToSparsePoly seedPoly]) steps ≤
        cfgPCRMonomialSpace base + 2 * M } := by
  induction vars generalizing seedPoly with
  | nil =>
      refine ⟨[], trivial, ?_, ?_⟩
      · simp [pcrSpaceRun]
      · apply pcrTraceMonomialSpace_le
        intro m hm
        simp only [pcrSpaceTrace, List.mem_singleton] at hm
        subst hm
        have hle : (pcrPolyMonomials (mvPolyToSparsePoly seedPoly)).card ≤ M := by
          have := hseedCard []
          simp only [List.map_nil, List.prod_nil, one_mul] at this
          simpa [pcrPolyMonomials, sparsePolyToMvPoly_mvPolyToSparsePoly] using this
        exact le_trans (cfgPCRMonomialSpace_append_singleton_le base _ hle) (by omega)
  | cons u us ih =>
      let acc := mvPolyToSparsePoly seedPoly
      let nextP := mvPolyToSparsePoly (MvPolynomial.X u * seedPoly)
      let s1 : PCRSpaceStep F n := .mulVarStep u base.length nextP
      have hs1 : s1.Valid cnf (base ++ [acc]) := by
        refine ⟨by simp, ?_⟩
        rw [← bbGetD_eq_getElem (base ++ [acc]) (by simp) [], bbGetD_append_self base acc [] []]
        simp [s1, nextP, acc, sparsePolyToMvPoly_mvPolyToSparsePoly]
      let cfg1 := base ++ [acc, nextP]
      have hcfg1 : s1.next (base ++ [mvPolyToSparsePoly seedPoly]) = cfg1 := by
        simp [s1, PCRSpaceStep.next, cfg1, acc, List.append_assoc]
      let keep := List.range base.length ++ [base.length + 1]
      let s2 : PCRSpaceStep F n := .erase keep
      have hkeepLt : ∀ i ∈ keep, i < cfg1.length := by
        intro i hi
        simp only [cfg1, List.length_append, List.length_cons, List.length_nil]
        rcases List.mem_append.mp hi with h1 | h2
        · have := List.mem_range.mp h1; omega
        · simp only [List.mem_singleton] at h2; omega
      have hs2 : s2.Valid cnf cfg1 := ⟨nodup_range_snoc base.length (base.length + 1) (by omega), hkeepLt⟩
      have hcfg2 : s2.next cfg1 = base ++ [nextP] := by
        dsimp only [s2, PCRSpaceStep.next, keep]
        have := bb_map_range_snoc_getD base [acc] nextP [] (base.length + 1) rfl
        simpa [cfg1, List.append_assoc] using this
      have hnextCard : ∀ vs : List (Fin (2 * n)),
          ((vs.map MvPolynomial.X).prod * (MvPolynomial.X u * seedPoly)).support.card ≤ M := by
        intro vs
        have heq : (vs.map MvPolynomial.X).prod * (MvPolynomial.X u * seedPoly) =
            ((u :: vs).map MvPolynomial.X).prod * seedPoly := by
          simp only [List.map_cons, List.prod_cons]
          ring
        rw [heq]
        exact hseedCard (u :: vs)
      let tail := ih (MvPolynomial.X u * seedPoly) hnextCard
      refine ⟨[s1, s2] ++ tail.1, ?_, ?_, ?_⟩
      · rw [pcrSpaceValid_append]
        refine ⟨⟨hs1, by rw [hcfg1]; exact hs2, trivial⟩, ?_⟩
        dsimp only [pcrSpaceRun]
        rw [hcfg1, hcfg2]
        exact tail.2.1
      · rw [pcrSpaceRun_append]
        dsimp only [pcrSpaceRun]
        rw [hcfg1, hcfg2]
        have htr := tail.2.2.1
        change pcrSpaceRun (base ++ [nextP]) tail.1 = _ at htr
        rw [htr]
        have hmul : (us.map MvPolynomial.X).prod * (MvPolynomial.X u * seedPoly) =
            ((u :: us).map MvPolynomial.X).prod * seedPoly := by
          simp only [List.map_cons, List.prod_cons]; ring
        rw [hmul]
      · apply pcrTraceMonomialSpace_append_le
        · apply pcrTraceMonomialSpace_le
          intro m hm
          have ha : (pcrPolyMonomials acc).card ≤ M := by
            have := hseedCard []
            simp only [List.map_nil, List.prod_nil, one_mul] at this
            simpa [pcrPolyMonomials, acc, sparsePolyToMvPoly_mvPolyToSparsePoly] using this
          have hn : (pcrPolyMonomials nextP).card ≤ M := by
            have := hseedCard [u]
            simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
            simpa [pcrPolyMonomials, nextP, sparsePolyToMvPoly_mvPolyToSparsePoly] using this
          have h1 := cfgPCRMonomialSpace_append_singleton_le base acc ha
          have h2 := cfgPCRMonomialSpace_append_singleton_le (base ++ [acc]) nextP hn
          have h3 := cfgPCRMonomialSpace_append_singleton_le base nextP hn
          have hcfg1' : cfg1 = (base ++ [acc]) ++ [nextP] := by simp [cfg1, List.append_assoc]
          dsimp only [pcrSpaceTrace] at hm
          rw [hcfg1, hcfg2] at hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl
          · exact le_trans h1 (by omega)
          · rw [hcfg1']; omega
          · omega
        · dsimp only [pcrSpaceRun]
          rw [hcfg1, hcfg2]
          exact tail.2.2.2

private noncomputable def pcrReduceDupList {F : Type} [CommRing F] {n : Nat} (cnf : CNF n)
    (base : List (SparsePoly F (2 * n))) :
    ∀ (dups cDedup : Clause n),
      cDedup.Nodup →
      (∀ lt ∈ dups, lt ∈ cDedup) →
      { steps : List (PCRSpaceStep F n) //
        pcrSpaceValid cnf (base ++ [pcrClausePoly F (cDedup ++ dups)]) steps ∧
        pcrSpaceRun (base ++ [pcrClausePoly F (cDedup ++ dups)]) steps =
          base ++ [pcrClausePoly F cDedup] ∧
        pcrTraceMonomialSpace (base ++ [pcrClausePoly F (cDedup ++ dups)]) steps ≤
          cfgPCRMonomialSpace base + 6 }
  | [], cDedup, _, _ =>
      ⟨[], trivial, by simp [pcrSpaceRun], by
        apply pcrTraceMonomialSpace_le
        intro m hm
        simp only [pcrSpaceTrace, List.mem_singleton] at hm
        subst hm
        exact le_trans (cfgPCRMonomialSpace_append_singleton_le base _
          (card_pcrPolyMonomials_pcrClausePoly_le_one _)) (by omega)⟩
  | d :: ds, cDedup, hcNd, hsub => by
      have hdMem : d ∈ cDedup := hsub d List.mem_cons_self
      let restC := cDedup.erase d ++ ds
      have hperm : (cDedup ++ (d :: ds)).Perm (d :: d :: restC) := by
        have hp1 : cDedup.Perm (d :: cDedup.erase d) := List.perm_cons_erase hdMem
        exact (hp1.append_right (d :: ds)).trans
          (by
            dsimp only [restC]
            exact List.Perm.cons d (List.perm_middle (a := d) (l₁ := cDedup.erase d) (l₂ := ds)))
      let u := pcrTwinLitVar d
      let Q : MvPolynomial (Fin (2 * n)) F :=
        (restC.map (fun l => MvPolynomial.X (pcrTwinLitVar l))).prod
      have hcurEq : sparsePolyToMvPoly (pcrClausePoly F (cDedup ++ (d :: ds))) =
          MvPolynomial.X u ^ 2 * Q := by
        rw [sparsePolyToMvPoly_pcrClausePoly]
        have hmp := (hperm.map (fun l =>
          (MvPolynomial.X (pcrTwinLitVar l) : MvPolynomial (Fin (2 * n)) F))).prod_eq
        rw [hmp]
        simp only [List.map_cons, List.prod_cons, u, Q]
        ring
      let boolBase : MvPolynomial (Fin (2 * n)) F := MvPolynomial.X u ^ 2 - MvPolynomial.X u
      have hboolBound : ∀ vs : List (Fin (2 * n)),
          ((vs.map MvPolynomial.X).prod * boolBase).support.card ≤ 2 := by
        intro vs
        induction vs with
        | nil => rw [List.map_nil, List.prod_nil, one_mul]; exact support_bool_card_le u
        | cons w ws ihw =>
            simp only [List.map_cons, List.prod_cons, mul_assoc]
            exact le_trans (support_X_mul_card_le w _) ihw
      let sBool : PCRSpaceStep F n := .boolStep u (mvPolyToSparsePoly boolBase)
      have hsBool : sBool.Valid cnf (base ++ [pcrClausePoly F (cDedup ++ (d :: ds))]) := by
        dsimp only [sBool, PCRSpaceStep.Valid]
        rw [sparsePolyToMvPoly_mvPolyToSparsePoly]
      let cfg1 := base ++ [pcrClausePoly F (cDedup ++ (d :: ds))]
      let mulOut := pcrSpaceMulVarLoop cnf cfg1 (restC.map pcrTwinLitVar) boolBase hboolBound
      let boolQ := mvPolyToSparsePoly ((restC.map pcrTwinLitVar |>.map MvPolynomial.X).prod * boolBase)
      have hboolQEq : sparsePolyToMvPoly boolQ = (MvPolynomial.X u ^ 2 - MvPolynomial.X u) * Q := by
        dsimp only [boolQ, Q, boolBase]
        rw [sparsePolyToMvPoly_mvPolyToSparsePoly]
        simp only [List.map_map, Function.comp_def]
        exact mul_comm _ _
      let nextPoly := pcrClausePoly F (cDedup ++ ds)
      have hnextEq : sparsePolyToMvPoly nextPoly = MvPolynomial.X u * Q := by
        rw [sparsePolyToMvPoly_pcrClausePoly]
        have hp2 : (cDedup ++ ds).Perm (d :: restC) := by
          have hp1 : cDedup.Perm (d :: cDedup.erase d) := List.perm_cons_erase hdMem
          exact hp1.append_right ds
        rw [(hp2.map (fun l => MvPolynomial.X (pcrTwinLitVar l))).prod_eq]
        simp [u, Q]
      let cfg2 := cfg1 ++ [boolQ]
      let sComb : PCRSpaceStep F n := .linCombStep 1 (-1) base.length (base.length + 1) nextPoly
      have hsComb : sComb.Valid cnf cfg2 := by
        refine ⟨by simp [cfg2, cfg1], by simp [cfg2, cfg1], ?_⟩
        have hg1 : sparsePolyToMvPoly (cfg2[base.length]'(by simp [cfg2, cfg1])) =
            MvPolynomial.X u ^ 2 * Q := by
          rw [← bbGetD_eq_getElem cfg2 (by simp [cfg2, cfg1]) [],
            bbGetD_append_left cfg1 [boolQ] (by simp [cfg1]) [],
            bbGetD_append_self base _ [] []]
          exact hcurEq
        have hg2 : sparsePolyToMvPoly (cfg2[base.length + 1]'(by simp [cfg2, cfg1])) =
            (MvPolynomial.X u ^ 2 - MvPolynomial.X u) * Q := by
          rw [← bbGetD_eq_getElem cfg2 (by simp [cfg2, cfg1]) [],
            show base.length + 1 = cfg1.length by simp [cfg1],
            bbGetD_append_self cfg1 boolQ [] []]
          exact hboolQEq
        simp only [sComb, hg1, hg2, hnextEq, map_one, map_neg, one_mul, neg_mul]
        ring
      let cfg3 := cfg2 ++ [nextPoly]
      let keep := List.range base.length ++ [base.length + 2]
      let sEr : PCRSpaceStep F n := .erase keep
      have hkeepLt : ∀ i ∈ keep, i < cfg3.length := by
        intro i hi
        simp only [cfg3, cfg2, cfg1, List.length_append, List.length_cons, List.length_nil]
        rcases List.mem_append.mp hi with h1 | h2
        · have := List.mem_range.mp h1; omega
        · simp only [List.mem_singleton] at h2; omega
      have hsEr : sEr.Valid cnf cfg3 := ⟨nodup_range_snoc base.length (base.length + 2) (by omega), hkeepLt⟩
      have hcfg3Run : sEr.next cfg3 = base ++ [nextPoly] := by
        dsimp only [sEr, PCRSpaceStep.next, keep]
        have := bb_map_range_snoc_getD base [pcrClausePoly F (cDedup ++ (d :: ds)), boolQ]
          nextPoly [] (base.length + 2) (by simp)
        simpa [cfg3, cfg2, cfg1, List.append_assoc] using this
      let tail := pcrReduceDupList cnf base ds cDedup hcNd
        (fun lt hlt => hsub lt (List.mem_cons_of_mem d hlt))
      let midSteps := [sBool] ++ mulOut.1 ++ [sComb, sEr]
      have hboolNext : sBool.next cfg1 = cfg1 ++ [mvPolyToSparsePoly boolBase] := rfl
      have hmulRun' : pcrSpaceRun (cfg1 ++ [mvPolyToSparsePoly boolBase]) mulOut.1 = cfg2 := by
        dsimp only [cfg2, boolQ]
        simpa [List.map_map] using mulOut.2.2.1
      have hmidValid : pcrSpaceValid cnf cfg1 midSteps := by
        rw [show midSteps = [sBool] ++ (mulOut.1 ++ [sComb, sEr]) by simp [midSteps, List.append_assoc]]
        rw [pcrSpaceValid_append]
        refine ⟨⟨hsBool, trivial⟩, ?_⟩
        simp only [pcrSpaceRun, hboolNext]
        rw [pcrSpaceValid_append]
        refine ⟨mulOut.2.1, ?_⟩
        rw [hmulRun']
        exact ⟨hsComb, hsEr, trivial⟩
      have hmidRun : pcrSpaceRun cfg1 midSteps = base ++ [nextPoly] := by
        rw [show midSteps = ([sBool] ++ mulOut.1) ++ [sComb, sEr] by simp [midSteps, List.append_assoc]]
        rw [pcrSpaceRun_append, pcrSpaceRun_append]
        simp only [pcrSpaceRun, hboolNext, hmulRun']
        exact hcfg3Run
      have hcfg1Mon : cfgPCRMonomialSpace cfg1 ≤ cfgPCRMonomialSpace base + 1 :=
        cfgPCRMonomialSpace_append_singleton_le base _ (card_pcrPolyMonomials_pcrClausePoly_le_one _)
      have hmidSpace : pcrTraceMonomialSpace cfg1 midSteps ≤ cfgPCRMonomialSpace base + 6 := by
        rw [show midSteps = [sBool] ++ (mulOut.1 ++ [sComb, sEr]) by simp [midSteps, List.append_assoc]]
        apply pcrTraceMonomialSpace_append_le
        · apply pcrTraceMonomialSpace_le
          intro m hm
          simp only [pcrSpaceTrace, hboolNext, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl
          · exact le_trans hcfg1Mon (by omega)
          · have hbc : (pcrPolyMonomials (mvPolyToSparsePoly boolBase)).card ≤ 2 := by
              rw [pcrPolyMonomials, sparsePolyToMvPoly_mvPolyToSparsePoly]
              exact support_bool_card_le u
            have hb1 := cfgPCRMonomialSpace_append_singleton_le cfg1 (mvPolyToSparsePoly boolBase) hbc
            exact le_trans hb1 (by omega)
        · simp only [pcrSpaceRun, hboolNext]
          apply pcrTraceMonomialSpace_append_le
          · exact le_trans mulOut.2.2.2 (by omega)
          · rw [hmulRun']
            apply pcrTraceMonomialSpace_le
            intro m hm
            have hbq : (pcrPolyMonomials boolQ).card ≤ 2 := by
              dsimp only [pcrPolyMonomials, boolQ]
              rw [sparsePolyToMvPoly_mvPolyToSparsePoly]
              exact hboolBound (restC.map pcrTwinLitVar)
            have hn : (pcrPolyMonomials nextPoly).card ≤ 1 :=
              card_pcrPolyMonomials_pcrClausePoly_le_one _
            have hb2 := cfgPCRMonomialSpace_append_singleton_le cfg1 boolQ hbq
            have hb3 := cfgPCRMonomialSpace_append_singleton_le cfg2 nextPoly hn
            have hb4 := cfgPCRMonomialSpace_append_singleton_le base nextPoly hn
            dsimp only [pcrSpaceTrace] at hm
            change m ∈ cfg2 :: sComb.next cfg2 :: [sEr.next (sComb.next cfg2)] at hm
            have hc2 : sComb.next cfg2 = cfg3 := rfl
            rw [hc2, hcfg3Run] at hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl
            · exact le_trans hb2 (by omega)
            · have hcfg2 : cfgPCRMonomialSpace cfg2 ≤ cfgPCRMonomialSpace base + 3 :=
                le_trans hb2 (by omega)
              exact le_trans hb3 (by omega)
            · exact le_trans hb4 (by omega)
      exact ⟨midSteps ++ tail.1,
        (pcrSpaceValid_append cnf cfg1 midSteps tail.1).mpr ⟨hmidValid, by rw [hmidRun]; exact tail.2.1⟩,
        by rw [pcrSpaceRun_append, hmidRun]; exact tail.2.2.1,
        pcrTraceMonomialSpace_append_le cfg1 midSteps tail.1 hmidSpace
          (by rw [hmidRun]; exact tail.2.2.2)⟩

private def listDupExtras {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if memBool x xs = true then x :: listDupExtras xs else listDupExtras xs

private theorem perm_dedupLits_append_dups {α : Type} [DecidableEq α] (c : List α) :
    c.Perm (dedupLits c ++ listDupExtras c) := by
  induction c with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [dedupLits, listDupExtras]
      split_ifs with h
      · exact (List.Perm.cons x ih).trans List.perm_middle.symm
      · exact List.Perm.cons x ih

private theorem mem_listDupExtras_dedupLits {α : Type} [DecidableEq α] {x : α} (c : List α) :
    x ∈ listDupExtras c → x ∈ dedupLits c := by
  induction c with
  | nil => simp [listDupExtras]
  | cons a xs ih =>
      dsimp only [listDupExtras, dedupLits]
      split_ifs with h
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hrest
        · have : x ∈ xs := by
            dsimp only [memBool] at h
            simpa [List.any_eq_true] using h
          exact mem_dedupLits.mpr this
        · exact ih hrest
      · intro hx
        exact List.mem_cons_of_mem a (ih hx)

private noncomputable def pcrSimAxiomClause {F : Type} [CommRing F] {n : Nat} (cnf : CNF n)
    (base : List (SparsePoly F (2 * n))) (c : Clause n) (hc : c ∈ cnf) :
    { steps : List (PCRSpaceStep F n) //
      pcrSpaceValid cnf base steps ∧
      pcrSpaceRun base steps = base ++ [pcrClausePoly F (dedupLits c)] ∧
      pcrTraceMonomialSpace base steps ≤ cfgPCRMonomialSpace base + 6 } :=
  let dups := listDupExtras c
  let cDedup := dedupLits c
  have hperm := perm_dedupLits_append_dups c
  let p0 := pcrClausePoly F (cDedup ++ dups)
  let sAx : PCRSpaceStep F n := .axiomClause c p0
  have hsAx : sAx.Valid cnf base := by
    refine ⟨hc, ?_⟩
    rw [sparsePolyToMvPoly_pcrClausePoly, sparsePolyToMvPoly_pcrClausePoly]
    exact (hperm.map (fun l => MvPolynomial.X (pcrTwinLitVar l))).prod_eq.symm
  let red := pcrReduceDupList cnf base dups cDedup (nodup_dedupLits c)
    (fun lt hlt => mem_listDupExtras_dedupLits c hlt)
  ⟨sAx :: red.1,
    ⟨hsAx, red.2.1⟩,
    red.2.2.1,
    by
      apply pcrTraceMonomialSpace_le
      intro m hm
      simp only [pcrSpaceTrace, PCRSpaceStep.next] at hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · omega
      · exact le_trans (bb_mem_le_foldl_max cfgPCRMonomialSpace hm' 0) red.2.2.2⟩

private noncomputable def pcrMulClauseList {F : Type} [CommRing F] {n : Nat} (cnf : CNF n)
    (base : List (SparsePoly F (2 * n))) :
    ∀ (extras cur : Clause n),
      { steps : List (PCRSpaceStep F n) //
        pcrSpaceValid cnf (base ++ [pcrClausePoly F cur]) steps ∧
        pcrSpaceRun (base ++ [pcrClausePoly F cur]) steps =
          base ++ [pcrClausePoly F (extras.reverse ++ cur)] ∧
        pcrTraceMonomialSpace (base ++ [pcrClausePoly F cur]) steps ≤
          cfgPCRMonomialSpace base + 2 }
  | [], cur =>
      ⟨[], trivial, by simp [pcrSpaceRun], by
        apply pcrTraceMonomialSpace_le
        intro m hm
        simp only [pcrSpaceTrace, List.mem_singleton] at hm
        subst hm
        exact le_trans (cfgPCRMonomialSpace_append_singleton_le base _
          (card_pcrPolyMonomials_pcrClausePoly_le_one _)) (by omega)⟩
  | l :: ls, cur => by
      let u := pcrTwinLitVar l
      let pCur := pcrClausePoly F cur
      let pNext := pcrClausePoly F (l :: cur)
      let s1 : PCRSpaceStep F n := .mulVarStep u base.length pNext
      have hs1 : s1.Valid cnf (base ++ [pCur]) := by
        refine ⟨by simp, ?_⟩
        rw [← bbGetD_eq_getElem (base ++ [pCur]) (by simp) [], bbGetD_append_self base pCur [] []]
        simp [s1, pNext, pCur, u, sparsePolyToMvPoly_pcrClausePoly]
      let cfg1 := base ++ [pCur, pNext]
      have hcfg1 : s1.next (base ++ [pcrClausePoly F cur]) = cfg1 := by
        simp [s1, PCRSpaceStep.next, cfg1, pCur, List.append_assoc]
      let keep := List.range base.length ++ [base.length + 1]
      let s2 : PCRSpaceStep F n := .erase keep
      have hkeepLt : ∀ i ∈ keep, i < cfg1.length := by
        intro i hi
        simp only [cfg1, List.length_append, List.length_cons, List.length_nil]
        rcases List.mem_append.mp hi with h1 | h2
        · have := List.mem_range.mp h1; omega
        · simp only [List.mem_singleton] at h2; omega
      have hs2 : s2.Valid cnf cfg1 := ⟨nodup_range_snoc base.length (base.length + 1) (by omega), hkeepLt⟩
      have hcfg2 : s2.next cfg1 = base ++ [pNext] := by
        dsimp only [s2, PCRSpaceStep.next, keep]
        have := bb_map_range_snoc_getD base [pCur] pNext [] (base.length + 1) rfl
        simpa [cfg1, List.append_assoc] using this
      let tail := pcrMulClauseList cnf base ls (l :: cur)
      refine ⟨[s1, s2] ++ tail.1, ?_, ?_, ?_⟩
      · rw [pcrSpaceValid_append]
        refine ⟨⟨hs1, by rw [hcfg1]; exact hs2, trivial⟩, ?_⟩
        dsimp only [pcrSpaceRun]
        rw [hcfg1, hcfg2]
        exact tail.2.1
      · rw [pcrSpaceRun_append]
        dsimp only [pcrSpaceRun]
        rw [hcfg1, hcfg2]
        have htr := tail.2.2.1
        change pcrSpaceRun (base ++ [pNext]) tail.1 = _ at htr
        rw [htr]
        simp [List.reverse_cons, List.append_assoc]
      · apply pcrTraceMonomialSpace_append_le
        · apply pcrTraceMonomialSpace_le
          intro m hm
          have h1 := cfgPCRMonomialSpace_append_singleton_le base pCur
            (card_pcrPolyMonomials_pcrClausePoly_le_one _)
          have h2 := cfgPCRMonomialSpace_append_singleton_le (base ++ [pCur]) pNext
            (card_pcrPolyMonomials_pcrClausePoly_le_one _)
          have h3 := cfgPCRMonomialSpace_append_singleton_le base pNext
            (card_pcrPolyMonomials_pcrClausePoly_le_one _)
          have hcfg1' : cfg1 = (base ++ [pCur]) ++ [pNext] := by simp [cfg1, List.append_assoc]
          dsimp only [pcrSpaceTrace] at hm
          rw [hcfg1, hcfg2] at hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl
          · exact le_trans h1 (by omega)
          · rw [hcfg1']; omega
          · omega
        · dsimp only [pcrSpaceRun]
          rw [hcfg1, hcfg2]
          exact tail.2.2.2

private noncomputable def pcrPermRewrite {F : Type} [CommRing F] {n : Nat} (cnf : CNF n)
    (base : List (SparsePoly F (2 * n))) (c₁ c₂ : Clause n) (hp : c₁.Perm c₂) :
    { steps : List (PCRSpaceStep F n) //
      pcrSpaceValid cnf (base ++ [pcrClausePoly F c₁]) steps ∧
      pcrSpaceRun (base ++ [pcrClausePoly F c₁]) steps = base ++ [pcrClausePoly F c₂] ∧
      pcrTraceMonomialSpace (base ++ [pcrClausePoly F c₁]) steps ≤ cfgPCRMonomialSpace base + 2 } := by
  let cfg := base ++ [pcrClausePoly F c₁]
  let p2 := pcrClausePoly F c₂
  let s1 : PCRSpaceStep F n := .linCombStep 1 0 base.length base.length p2
  have hs1 : s1.Valid cnf cfg := by
    refine ⟨by simp [cfg], by simp [cfg], ?_⟩
    rw [← bbGetD_eq_getElem cfg (by simp [cfg]) [], bbGetD_append_self base _ [] []]
    simp only [s1, p2, map_one, map_zero, one_mul, zero_mul, add_zero,
      sparsePolyToMvPoly_pcrClausePoly]
    exact (hp.map (fun l => MvPolynomial.X (pcrTwinLitVar l))).prod_eq.symm
  let cfg1 := cfg ++ [p2]
  have hcfg1 : s1.next cfg = cfg1 := rfl
  let keep := List.range base.length ++ [base.length + 1]
  let s2 : PCRSpaceStep F n := .erase keep
  have hkeepLt : ∀ i ∈ keep, i < cfg1.length := by
    intro i hi
    simp only [cfg1, cfg, List.length_append, List.length_singleton]
    rcases List.mem_append.mp hi with h1 | h2
    · have := List.mem_range.mp h1; omega
    · simp only [List.mem_singleton] at h2; omega
  have hs2 : s2.Valid cnf cfg1 := ⟨nodup_range_snoc base.length (base.length + 1) (by omega), hkeepLt⟩
  have hcfg2 : s2.next cfg1 = base ++ [p2] := by
    dsimp only [s2, PCRSpaceStep.next, keep]
    have := bb_map_range_snoc_getD base [pcrClausePoly F c₁] p2 [] (base.length + 1) rfl
    simpa [cfg1, cfg, List.append_assoc] using this
  refine ⟨[s1, s2], ⟨hs1, by rw [hcfg1]; exact hs2, trivial⟩, ?_, ?_⟩
  · dsimp only [pcrSpaceRun]; rw [hcfg1, hcfg2]
  · apply pcrTraceMonomialSpace_le
    intro m hm
    have h1 := cfgPCRMonomialSpace_append_singleton_le base (pcrClausePoly F c₁)
      (card_pcrPolyMonomials_pcrClausePoly_le_one _)
    have h2 := cfgPCRMonomialSpace_append_singleton_le cfg p2
      (card_pcrPolyMonomials_pcrClausePoly_le_one _)
    have h3 := cfgPCRMonomialSpace_append_singleton_le base p2
      (card_pcrPolyMonomials_pcrClausePoly_le_one _)
    dsimp only [pcrSpaceTrace] at hm
    rw [hcfg1, hcfg2] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact le_trans h1 (by omega)
    · have hcfg : cfgPCRMonomialSpace cfg ≤ cfgPCRMonomialSpace base + 1 := h1
      exact le_trans h2 (by omega)
    · exact le_trans h3 (by omega)

private theorem perm_filter_append_sub {α : Type} [DecidableEq α] (c₀ c : List α)
    (hc₀ : c₀.Nodup) (hc : c.Nodup) (hsub : ∀ x ∈ c₀, x ∈ c) :
    ((c.filter fun x => !memBool x c₀).reverse ++ c₀).Perm c := by
  rw [List.perm_iff_count]
  intro x
  have hnodupF : ((c.filter fun y => !memBool y c₀).reverse ++ c₀).Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_reverse.mpr (hc.filter _), hc₀, fun a ha b hb heq => ?_⟩
    · subst heq
      rw [List.mem_reverse, List.mem_filter] at ha
      have htr : memBool a c₀ = true := by
        dsimp only [memBool]; exact List.any_eq_true.mpr ⟨a, hb, decide_eq_true rfl⟩
      have hfl : memBool a c₀ = false := by
        cases hbb : memBool a c₀
        · rfl
        · exfalso; have := ha.2; rw [hbb] at this; cases this
      exact Bool.false_ne_true (hfl.symm.trans htr)
  by_cases hmem : x ∈ c
  · rw [List.nodup_iff_count_eq_one.mp hc x hmem]
    have hxIn : x ∈ (c.filter fun y => !memBool y c₀).reverse ++ c₀ := by
      by_cases hc0 : x ∈ c₀
      · exact List.mem_append_right _ hc0
      · refine List.mem_append_left _ (List.mem_reverse.mpr (List.mem_filter.mpr ⟨hmem, ?_⟩))
        have hf : memBool x c₀ = false := by
          cases hb : memBool x c₀ with
          | false => rfl
          | true =>
              exfalso; apply hc0
              dsimp only [memBool] at hb
              obtain ⟨y, hy, hyEq⟩ := List.any_eq_true.mp hb
              exact (of_decide_eq_true hyEq) ▸ hy
        simp [hf]
    exact List.nodup_iff_count_eq_one.mp hnodupF x hxIn
  · have hxOut : x ∉ (c.filter fun y => !memBool y c₀).reverse ++ c₀ := by
      intro hin
      rcases List.mem_append.mp hin with h1 | h2
      · rw [List.mem_reverse, List.mem_filter] at h1
        exact hmem h1.1
      · exact hmem (hsub x h2)
    rw [List.count_eq_zero.mpr hmem, List.count_eq_zero.mpr hxOut]

private noncomputable def pcrSimWeaken {F : Type} [CommRing F] {n : Nat} (cnf : CNF n)
    (base : List (SparsePoly F (2 * n))) (slot : Nat) (c₀ c : Clause n)
    (hslot : slot < base.length)
    (hslotEq : base[slot]'hslot = pcrClausePoly F c₀)
    (hc₀Nd : c₀.Nodup) (hcNd : c.Nodup) (hsub : ∀ lt ∈ c₀, lt ∈ c) :
    { steps : List (PCRSpaceStep F n) //
      pcrSpaceValid cnf base steps ∧
      pcrSpaceRun base steps = base ++ [pcrClausePoly F c] ∧
      pcrTraceMonomialSpace base steps ≤ cfgPCRMonomialSpace base + 3 } := by
  let missing := c.filter (fun lt => !memBool lt c₀)
  let sCopy : PCRSpaceStep F n := .linCombStep 1 0 slot slot (pcrClausePoly F c₀)
  have hsCopy : sCopy.Valid cnf base := by
    refine ⟨hslot, hslot, ?_⟩
    rw [hslotEq]
    simp [map_one, map_zero]
  have hcopyNext : sCopy.next base = base ++ [pcrClausePoly F c₀] := rfl
  let mulOut := pcrMulClauseList cnf base missing c₀
  let permOut := pcrPermRewrite cnf base (missing.reverse ++ c₀) c
    (perm_filter_append_sub c₀ c hc₀Nd hcNd hsub)
  refine ⟨[sCopy] ++ mulOut.1 ++ permOut.1, ?_, ?_, ?_⟩
  · rw [pcrSpaceValid_append, pcrSpaceValid_append]
    refine ⟨⟨⟨hsCopy, trivial⟩, ?_⟩, ?_⟩
    · simp only [pcrSpaceRun, hcopyNext]; exact mulOut.2.1
    · simp only [pcrSpaceRun_append, pcrSpaceRun, hcopyNext, mulOut.2.2.1]; exact permOut.2.1
  · simp only [pcrSpaceRun_append, pcrSpaceRun, hcopyNext, mulOut.2.2.1, permOut.2.2.1]
  · apply pcrTraceMonomialSpace_append_le
    · apply pcrTraceMonomialSpace_append_le
      · apply pcrTraceMonomialSpace_le
        intro m hm
        simp only [pcrSpaceTrace, hcopyNext, List.mem_cons, List.not_mem_nil, or_false] at hm
        have h1 := cfgPCRMonomialSpace_append_singleton_le base (pcrClausePoly F c₀)
          (card_pcrPolyMonomials_pcrClausePoly_le_one _)
        rcases hm with rfl | rfl
        · omega
        · omega
      · simp only [pcrSpaceRun, hcopyNext]
        exact le_trans mulOut.2.2.2 (by omega)
    · simp only [pcrSpaceRun_append, pcrSpaceRun, hcopyNext, mulOut.2.2.1]
      exact le_trans permOut.2.2.2 (by omega)

private theorem pcr_prod_split_erase {F : Type} [CommRing F] {n : Nat}
    {c : Clause n} {lt : Lit n} (_hc : c.Nodup) (hl : lt ∈ c) :
    ((c.map fun u => (MvPolynomial.X (pcrTwinLitVar u) : MvPolynomial (Fin (2 * n)) F)).prod) =
      MvPolynomial.X (pcrTwinLitVar lt) *
      (((c.erase lt).map fun u => (MvPolynomial.X (pcrTwinLitVar u) : MvPolynomial (Fin (2 * n)) F)).prod) := by
  have hperm : c.Perm (lt :: c.erase lt) := List.perm_cons_erase hl
  rw [(hperm.map (fun u => (MvPolynomial.X (pcrTwinLitVar u) : MvPolynomial (Fin (2 * n)) F))).prod_eq]
  simp

private noncomputable def pcrSimResolve {F : Type} [CommRing F] {n : Nat} (cnf : CNF n)
    (base : List (SparsePoly F (2 * n))) (v : Fin n) (iL iR : Nat) (cL cR c : Clause n)
    (hiL : iL < base.length) (hiR : iR < base.length)
    (hEqL : base[iL]'hiL = pcrClausePoly F cL)
    (hEqR : base[iR]'hiR = pcrClausePoly F cR)
    (_hcLNd : cL.Nodup) (_hcRNd : cR.Nodup) (hcNd : c.Nodup)
    (hvL : ⟨v, true⟩ ∈ cL) (hvR : ⟨v, false⟩ ∈ cR)
    (hsubL : ∀ lt ∈ cL.erase ⟨v, true⟩, lt ∈ c)
    (hsubR : ∀ lt ∈ cR.erase ⟨v, false⟩, lt ∈ c) :
    { steps : List (PCRSpaceStep F n) //
      pcrSpaceValid cnf base steps ∧
      pcrSpaceRun base steps = base ++ [pcrClausePoly F c] ∧
      pcrTraceMonomialSpace base steps ≤ cfgPCRMonomialSpace base + 6 } := by
  let vPos : Fin (2 * n) := ⟨v.val, by have := v.isLt; omega⟩
  let vNeg : Fin (2 * n) := ⟨n + v.val, by have := v.isLt; omega⟩
  let L' := cL.erase ⟨v, true⟩
  let R' := cR.erase ⟨v, false⟩
  let M : MvPolynomial (Fin (2 * n)) F :=
    ((L' ++ R').map fun u => MvPolynomial.X (pcrTwinLitVar u)).prod
  let twinB : MvPolynomial (Fin (2 * n)) F :=
    MvPolynomial.X vPos + MvPolynomial.X vNeg - 1
  have htwinBound : ∀ vs : List (Fin (2 * n)),
      ((vs.map MvPolynomial.X).prod * twinB).support.card ≤ 3 := by
    intro vs
    induction vs with
    | nil => rw [List.map_nil, List.prod_nil, one_mul]; exact support_twinLin_card_le v
    | cons w ws ihw =>
        simp only [List.map_cons, List.prod_cons, mul_assoc]
        exact le_trans (support_X_mul_card_le w _) ihw
  let sTwin : PCRSpaceStep F n := .twinStep v (mvPolyToSparsePoly twinB)
  have hsTwin : sTwin.Valid cnf base := by
    simp [sTwin, PCRSpaceStep.Valid, twinB, vPos, vNeg, sparsePolyToMvPoly_mvPolyToSparsePoly]
  let mulTwin := pcrSpaceMulVarLoop cnf base ((L' ++ R').map pcrTwinLitVar) twinB htwinBound
  let S1 := mvPolyToSparsePoly (((L' ++ R').map pcrTwinLitVar |>.map MvPolynomial.X).prod * twinB)
  have hS1Eq : sparsePolyToMvPoly S1 = twinB * M := by
    dsimp only [S1, M]
    rw [sparsePolyToMvPoly_mvPolyToSparsePoly]
    simp only [List.map_map, Function.comp_def]
    exact mul_comm _ _
  have hS1Card : (pcrPolyMonomials S1).card ≤ 3 := by
    dsimp only [pcrPolyMonomials, S1]
    rw [sparsePolyToMvPoly_mvPolyToSparsePoly]
    exact htwinBound ((L' ++ R').map pcrTwinLitVar)
  let base1 := base ++ [S1]
  have hiL1 : iL < base1.length := by simp [base1]; omega
  have hiL1Eq : base1[iL]'hiL1 = pcrClausePoly F cL := by
    rw [← bbGetD_eq_getElem base1 hiL1 [], bbGetD_append_left base [S1] hiL [],
      bbGetD_eq_getElem base hiL []]
    exact hEqL
  let sCopyL : PCRSpaceStep F n := .linCombStep 1 0 iL iL (pcrClausePoly F cL)
  have hsCopyL : sCopyL.Valid cnf base1 := by
    refine ⟨hiL1, hiL1, ?_⟩
    rw [hiL1Eq]; simp [map_one, map_zero]
  let mulR := pcrMulClauseList cnf base1 R' cL
  let S2 := pcrClausePoly F (R'.reverse ++ cL)
  have hS2Eq : sparsePolyToMvPoly S2 = MvPolynomial.X vNeg * M := by
    rw [sparsePolyToMvPoly_pcrClausePoly]
    have hperm : (R'.reverse ++ cL).Perm (⟨v, true⟩ :: (L' ++ R')) := by
      have hp1 : cL.Perm (⟨v, true⟩ :: L') := List.perm_cons_erase hvL
      exact (hp1.append_left R'.reverse).trans
        (List.perm_middle.trans (List.Perm.cons _
          (List.perm_append_comm.trans (List.Perm.append_left L' (@List.reverse_perm _ R')))))
    rw [(hperm.map fun u => (MvPolynomial.X (pcrTwinLitVar u) : MvPolynomial (Fin (2 * n)) F)).prod_eq]
    simp [M, pcrTwinLitVar, vNeg]
  let base12 := base1 ++ [S2]
  let P_xv_sub_1 : MvPolynomial (Fin (2 * n)) F := (MvPolynomial.X vPos - 1) * M
  have hP_card : P_xv_sub_1.support.card ≤ 2 := by
    have heq : P_xv_sub_1 = (((L' ++ R').map pcrTwinLitVar).map MvPolynomial.X).prod *
        (MvPolynomial.X vPos - 1) := by
      dsimp only [P_xv_sub_1, M]
      simp only [List.map_map, Function.comp_def]
      exact mul_comm _ _
    rw [heq]
    induction ((L' ++ R').map pcrTwinLitVar) with
    | nil =>
        simp only [List.map_nil, List.prod_nil, one_mul]
        rw [sub_eq_add_neg]
        have h1 : (MvPolynomial.X vPos : MvPolynomial (Fin (2 * n)) F).support.card ≤ 1 := by
          rw [← pow_one (MvPolynomial.X vPos : MvPolynomial (Fin (2 * n)) F),
            MvPolynomial.X_pow_eq_monomial]
          exact le_trans (Finset.card_le_card MvPolynomial.support_monomial_subset) (by simp)
        have h2 : (-1 : MvPolynomial (Fin (2 * n)) F).support.card ≤ 1 := by
          have hcm := support_const_card_le_one (m := 2 * n) (-1 : F)
          simpa only [map_neg, map_one] using hcm
        exact le_trans (le_trans (Finset.card_le_card MvPolynomial.support_add)
          (Finset.card_union_le _ _)) (by omega)
    | cons w ws ihw =>
        simp only [List.map_cons, List.prod_cons, mul_assoc]
        exact le_trans (support_X_mul_card_le w _) ihw
  let S_mid := mvPolyToSparsePoly P_xv_sub_1
  let sDiff1 : PCRSpaceStep F n := .linCombStep 1 (-1) base.length (base.length + 1) S_mid
  have hsDiff1 : sDiff1.Valid cnf base12 := by
    refine ⟨by simp [base12, base1], by simp [base12, base1], ?_⟩
    have hg1 : sparsePolyToMvPoly (base12[base.length]'(by simp [base12, base1])) = twinB * M := by
      rw [← bbGetD_eq_getElem base12 (by simp [base12, base1]) [],
        bbGetD_append_left base1 [S2] (by simp [base1]) [], bbGetD_append_self base S1 [] []]
      exact hS1Eq
    have hg2 : sparsePolyToMvPoly (base12[base.length + 1]'(by simp [base12, base1])) =
        MvPolynomial.X vNeg * M := by
      rw [← bbGetD_eq_getElem base12 (by simp [base12, base1]) [],
        show base.length + 1 = base1.length by simp [base1], bbGetD_append_self base1 S2 [] []]
      exact hS2Eq
    simp only [sDiff1, S_mid, sparsePolyToMvPoly_mvPolyToSparsePoly, hg1, hg2,
      map_one, map_neg, one_mul, neg_mul, P_xv_sub_1, twinB]
    ring
  let keepMid := List.range base.length ++ [base.length + 2]
  let sErMid : PCRSpaceStep F n := .erase keepMid
  have hkeepMidLt : ∀ i ∈ keepMid, i < (base12 ++ [S_mid]).length := by
    intro i hi
    simp only [base12, base1, List.length_append, List.length_cons, List.length_nil]
    rcases List.mem_append.mp hi with h1 | h2
    · have := List.mem_range.mp h1; omega
    · simp only [List.mem_singleton] at h2; omega
  have hsErMid : sErMid.Valid cnf (base12 ++ [S_mid]) :=
    ⟨nodup_range_snoc base.length (base.length + 2) (by omega), hkeepMidLt⟩
  have hErMidRun : sErMid.next (base12 ++ [S_mid]) = base ++ [S_mid] := by
    dsimp only [sErMid, PCRSpaceStep.next, keepMid]
    have := bb_map_range_snoc_getD base [S1, S2] S_mid [] (base.length + 2) (by simp)
    simpa [base12, base1, List.append_assoc] using this
  let base2 := base ++ [S_mid]
  have hiR2 : iR < base2.length := by simp [base2]; omega
  have hiR2Eq : base2[iR]'hiR2 = pcrClausePoly F cR := by
    rw [← bbGetD_eq_getElem base2 hiR2 [], bbGetD_append_left base [S_mid] hiR [],
      bbGetD_eq_getElem base hiR []]
    exact hEqR
  let sCopyR : PCRSpaceStep F n := .linCombStep 1 0 iR iR (pcrClausePoly F cR)
  have hsCopyR : sCopyR.Valid cnf base2 := by
    refine ⟨hiR2, hiR2, ?_⟩
    rw [hiR2Eq]; simp [map_one, map_zero]
  let mulL := pcrMulClauseList cnf base2 L' cR
  let S3 := pcrClausePoly F (L'.reverse ++ cR)
  have hS3Eq : sparsePolyToMvPoly S3 = MvPolynomial.X vPos * M := by
    rw [sparsePolyToMvPoly_pcrClausePoly]
    have hperm : (L'.reverse ++ cR).Perm (⟨v, false⟩ :: (L' ++ R')) := by
      have hp1 : cR.Perm (⟨v, false⟩ :: R') := List.perm_cons_erase hvR
      exact (hp1.append_left L'.reverse).trans
        (List.perm_middle.trans (List.Perm.cons _
          (List.Perm.append_right R' (@List.reverse_perm _ L'))))
    rw [(hperm.map fun u => (MvPolynomial.X (pcrTwinLitVar u) : MvPolynomial (Fin (2 * n)) F)).prod_eq]
    simp [M, pcrTwinLitVar, vPos]
  let base23 := base2 ++ [S3]
  let M_poly := pcrClausePoly F (L' ++ R')
  let sDiff2 : PCRSpaceStep F n := .linCombStep 1 (-1) (base.length + 1) base.length M_poly
  have hsDiff2 : sDiff2.Valid cnf base23 := by
    refine ⟨by simp [base23, base2], by simp [base23, base2], ?_⟩
    have hg3 : sparsePolyToMvPoly (base23[base.length + 1]'(by simp [base23, base2])) =
        MvPolynomial.X vPos * M := by
      rw [← bbGetD_eq_getElem base23 (by simp [base23, base2]) [],
        show base.length + 1 = base2.length by simp [base2], bbGetD_append_self base2 S3 [] []]
      exact hS3Eq
    have hgM : sparsePolyToMvPoly (base23[base.length]'(by simp [base23, base2])) = P_xv_sub_1 := by
      rw [← bbGetD_eq_getElem base23 (by simp [base23, base2]) [],
        bbGetD_append_left base2 [S3] (by simp [base2]) [], bbGetD_append_self base S_mid [] []]
      simp [S_mid, sparsePolyToMvPoly_mvPolyToSparsePoly]
    simp only [sDiff2, M_poly, sparsePolyToMvPoly_pcrClausePoly, hg3, hgM, map_one, map_neg,
      one_mul, neg_mul, P_xv_sub_1, M]
    ring
  let keepFin := List.range base.length ++ [base.length + 2]
  let sErFin : PCRSpaceStep F n := .erase keepFin
  have hkeepFinLt : ∀ i ∈ keepFin, i < (base23 ++ [M_poly]).length := by
    intro i hi
    simp only [base23, base2, List.length_append, List.length_cons, List.length_nil]
    rcases List.mem_append.mp hi with h1 | h2
    · have := List.mem_range.mp h1; omega
    · simp only [List.mem_singleton] at h2; omega
  have hsErFin : sErFin.Valid cnf (base23 ++ [M_poly]) :=
    ⟨nodup_range_snoc base.length (base.length + 2) (by omega), hkeepFinLt⟩
  have hErFinRun : sErFin.next (base23 ++ [M_poly]) = base ++ [M_poly] := by
    dsimp only [sErFin, PCRSpaceStep.next, keepFin]
    have := bb_map_range_snoc_getD base [S_mid, S3] M_poly [] (base.length + 2) (by simp)
    simpa [base23, base2, List.append_assoc] using this
  let merged := dedupLits (L' ++ R')
  let redOut := pcrReduceDupList cnf base (listDupExtras (L' ++ R')) merged (nodup_dedupLits _)
    (fun lt hlt => mem_listDupExtras_dedupLits (L' ++ R') hlt)
  let stepNorm := pcrPermRewrite cnf base (L' ++ R') (merged ++ listDupExtras (L' ++ R'))
    (perm_dedupLits_append_dups (L' ++ R'))
  let baseMerged := base ++ [pcrClausePoly F merged]
  let stepWeak := pcrSimWeaken cnf baseMerged base.length merged c (by simp [baseMerged])
    (by
      rw [← bbGetD_eq_getElem baseMerged (by simp [baseMerged]) [],
        bbGetD_append_self base _ [] []])
    (nodup_dedupLits _) hcNd (fun lt hlt => by
      rw [mem_dedupLits] at hlt
      rcases List.mem_append.mp hlt with hL | hR
      · exact hsubL lt hL
      · exact hsubR lt hR)
  let keepWeak := List.range base.length ++ [base.length + 1]
  let sErWeak : PCRSpaceStep F n := .erase keepWeak
  have hkeepWeakLt : ∀ i ∈ keepWeak, i < (baseMerged ++ [pcrClausePoly F c]).length := by
    intro i hi
    simp only [baseMerged, List.length_append, List.length_cons, List.length_nil]
    rcases List.mem_append.mp hi with h1 | h2
    · have := List.mem_range.mp h1; omega
    · simp only [List.mem_singleton] at h2; omega
  have hsErWeak : sErWeak.Valid cnf (baseMerged ++ [pcrClausePoly F c]) :=
    ⟨nodup_range_snoc base.length (base.length + 1) (by omega), hkeepWeakLt⟩
  have hErWeakRun : sErWeak.next (baseMerged ++ [pcrClausePoly F c]) = base ++ [pcrClausePoly F c] := by
    dsimp only [sErWeak, PCRSpaceStep.next, keepWeak]
    have := bb_map_range_snoc_getD base [pcrClausePoly F merged] (pcrClausePoly F c) []
      (base.length + 1) (by simp)
    simpa [baseMerged, List.append_assoc] using this
  -- Phase 1: `[sTwin] ++ mulTwin.1` derives `base ++ [S1]`
  let ph1 := [sTwin] ++ mulTwin.1
  have hTwinNext : sTwin.next base = base ++ [mvPolyToSparsePoly twinB] := rfl
  have hph1Val : pcrSpaceValid cnf base ph1 := by
    rw [show ph1 = [sTwin] ++ mulTwin.1 from rfl, pcrSpaceValid_append]
    exact ⟨⟨hsTwin, trivial⟩, by simp only [pcrSpaceRun, hTwinNext]; exact mulTwin.2.1⟩
  have hph1Run : pcrSpaceRun base ph1 = base1 := by
    rw [show ph1 = [sTwin] ++ mulTwin.1 from rfl, pcrSpaceRun_append]
    simp only [pcrSpaceRun, hTwinNext]
    simpa [base1, S1] using mulTwin.2.2.1
  have hph1Space : pcrTraceMonomialSpace base ph1 ≤ cfgPCRMonomialSpace base + 6 := by
    rw [show ph1 = [sTwin] ++ mulTwin.1 from rfl]
    apply pcrTraceMonomialSpace_append_le
    · apply pcrTraceMonomialSpace_le
      intro m hm
      simp only [pcrSpaceTrace, hTwinNext, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · omega
      · have hbc : (pcrPolyMonomials (mvPolyToSparsePoly twinB)).card ≤ 3 := by
          dsimp only [pcrPolyMonomials]
          rw [sparsePolyToMvPoly_mvPolyToSparsePoly]
          have h0 := htwinBound []
          simp only [List.map_nil, List.prod_nil, one_mul] at h0
          exact h0
        exact le_trans (cfgPCRMonomialSpace_append_singleton_le base _ hbc) (by omega)
    · simp only [pcrSpaceRun, hTwinNext]
      exact mulTwin.2.2.2
  -- Phase 2: `[sCopyL] ++ mulR.1 ++ [sDiff1, sErMid]` transforms `base1` into `base2 = base ++ [S_mid]`
  let ph2 := ([sCopyL] ++ mulR.1) ++ [sDiff1, sErMid]
  have hCopyLNext : sCopyL.next base1 = base1 ++ [pcrClausePoly F cL] := rfl
  have hmulRRun : pcrSpaceRun (base1 ++ [pcrClausePoly F cL]) mulR.1 = base12 := by
    simpa [base12, S2] using mulR.2.2.1
  have hph2Val : pcrSpaceValid cnf base1 ph2 := by
    rw [show ph2 = [sCopyL] ++ (mulR.1 ++ [sDiff1, sErMid]) by simp [ph2, List.append_assoc]]
    rw [pcrSpaceValid_append]
    refine ⟨⟨hsCopyL, trivial⟩, ?_⟩
    simp only [pcrSpaceRun, hCopyLNext]
    rw [pcrSpaceValid_append]
    refine ⟨mulR.2.1, ?_⟩
    rw [hmulRRun]
    exact ⟨hsDiff1, hsErMid, trivial⟩
  have hph2Run : pcrSpaceRun base1 ph2 = base2 := by
    dsimp only [ph2]
    rw [pcrSpaceRun_append, pcrSpaceRun_append]
    simp only [pcrSpaceRun, hCopyLNext, hmulRRun]
    exact hErMidRun
  have hbase1Mon : cfgPCRMonomialSpace base1 ≤ cfgPCRMonomialSpace base + 3 :=
    cfgPCRMonomialSpace_append_singleton_le base S1 hS1Card
  have hS2Card : (pcrPolyMonomials S2).card ≤ 1 := card_pcrPolyMonomials_pcrClausePoly_le_one _
  have hSmidCard : (pcrPolyMonomials S_mid).card ≤ 2 := by
    dsimp only [pcrPolyMonomials, S_mid]
    rw [sparsePolyToMvPoly_mvPolyToSparsePoly]
    exact hP_card
  have hph2Space : pcrTraceMonomialSpace base1 ph2 ≤ cfgPCRMonomialSpace base + 6 := by
    rw [show ph2 = [sCopyL] ++ (mulR.1 ++ [sDiff1, sErMid]) by simp [ph2, List.append_assoc]]
    apply pcrTraceMonomialSpace_append_le
    · apply pcrTraceMonomialSpace_le
      intro m hm
      simp only [pcrSpaceTrace, hCopyLNext, List.mem_cons, List.not_mem_nil, or_false] at hm
      have hb1c := cfgPCRMonomialSpace_append_singleton_le base1 (pcrClausePoly F cL)
        (card_pcrPolyMonomials_pcrClausePoly_le_one _)
      rcases hm with rfl | rfl
      · exact le_trans hbase1Mon (by omega)
      · exact le_trans hb1c (by omega)
    · simp only [pcrSpaceRun, hCopyLNext]
      apply pcrTraceMonomialSpace_append_le
      · exact le_trans mulR.2.2.2 (by omega)
      · rw [hmulRRun]
        apply pcrTraceMonomialSpace_le
        intro m hm
        have hb12 := cfgPCRMonomialSpace_append_singleton_le base1 S2 hS2Card
        have hbMid := cfgPCRMonomialSpace_append_singleton_le base12 S_mid hSmidCard
        have hb2 := cfgPCRMonomialSpace_append_singleton_le base S_mid hSmidCard
        dsimp only [pcrSpaceTrace] at hm
        change m ∈ base12 :: sDiff1.next base12 :: [sErMid.next (sDiff1.next base12)] at hm
        have hd1 : sDiff1.next base12 = base12 ++ [S_mid] := rfl
        rw [hd1, hErMidRun] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact le_trans hb12 (by omega)
        · have hbase12 : cfgPCRMonomialSpace base12 ≤ cfgPCRMonomialSpace base + 4 :=
            le_trans hb12 (by omega)
          exact le_trans hbMid (by omega)
        · exact le_trans hb2 (by omega)
  -- Phase 3: `[sCopyR] ++ mulL.1 ++ [sDiff2, sErFin]` transforms `base2` into `base ++ [M_poly]`
  let ph3 := ([sCopyR] ++ mulL.1) ++ [sDiff2, sErFin]
  have hCopyRNext : sCopyR.next base2 = base2 ++ [pcrClausePoly F cR] := rfl
  have hmulLRun : pcrSpaceRun (base2 ++ [pcrClausePoly F cR]) mulL.1 = base23 := by
    simpa [base23, S3] using mulL.2.2.1
  have hph3Val : pcrSpaceValid cnf base2 ph3 := by
    rw [show ph3 = [sCopyR] ++ (mulL.1 ++ [sDiff2, sErFin]) by simp [ph3, List.append_assoc]]
    rw [pcrSpaceValid_append]
    refine ⟨⟨hsCopyR, trivial⟩, ?_⟩
    simp only [pcrSpaceRun, hCopyRNext]
    rw [pcrSpaceValid_append]
    refine ⟨mulL.2.1, ?_⟩
    rw [hmulLRun]
    exact ⟨hsDiff2, hsErFin, trivial⟩
  have hph3Run : pcrSpaceRun base2 ph3 = base ++ [M_poly] := by
    dsimp only [ph3]
    rw [pcrSpaceRun_append, pcrSpaceRun_append]
    simp only [pcrSpaceRun, hCopyRNext, hmulLRun]
    exact hErFinRun
  have hbase2Mon : cfgPCRMonomialSpace base2 ≤ cfgPCRMonomialSpace base + 2 :=
    cfgPCRMonomialSpace_append_singleton_le base S_mid hSmidCard
  have hS3Card : (pcrPolyMonomials S3).card ≤ 1 := card_pcrPolyMonomials_pcrClausePoly_le_one _
  have hMCard : (pcrPolyMonomials M_poly).card ≤ 1 := card_pcrPolyMonomials_pcrClausePoly_le_one _
  have hph3Space : pcrTraceMonomialSpace base2 ph3 ≤ cfgPCRMonomialSpace base + 6 := by
    rw [show ph3 = [sCopyR] ++ (mulL.1 ++ [sDiff2, sErFin]) by simp [ph3, List.append_assoc]]
    apply pcrTraceMonomialSpace_append_le
    · apply pcrTraceMonomialSpace_le
      intro m hm
      simp only [pcrSpaceTrace, hCopyRNext, List.mem_cons, List.not_mem_nil, or_false] at hm
      have hb2c := cfgPCRMonomialSpace_append_singleton_le base2 (pcrClausePoly F cR)
        (card_pcrPolyMonomials_pcrClausePoly_le_one _)
      rcases hm with rfl | rfl
      · exact le_trans hbase2Mon (by omega)
      · exact le_trans hb2c (by omega)
    · simp only [pcrSpaceRun, hCopyRNext]
      apply pcrTraceMonomialSpace_append_le
      · exact le_trans mulL.2.2.2 (by omega)
      · rw [hmulLRun]
        apply pcrTraceMonomialSpace_le
        intro m hm
        have hb23 := cfgPCRMonomialSpace_append_singleton_le base2 S3 hS3Card
        have hbFin := cfgPCRMonomialSpace_append_singleton_le base23 M_poly hMCard
        have hbOut := cfgPCRMonomialSpace_append_singleton_le base M_poly hMCard
        dsimp only [pcrSpaceTrace] at hm
        change m ∈ base23 :: sDiff2.next base23 :: [sErFin.next (sDiff2.next base23)] at hm
        have hd2 : sDiff2.next base23 = base23 ++ [M_poly] := rfl
        rw [hd2, hErFinRun] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact le_trans hb23 (by omega)
        · have hbase23 : cfgPCRMonomialSpace base23 ≤ cfgPCRMonomialSpace base + 3 :=
            le_trans hb23 (by omega)
          exact le_trans hbFin (by omega)
        · exact le_trans hbOut (by omega)
  -- Phase 4: `stepNorm.1 ++ redOut.1 ++ stepWeak.1 ++ [sErWeak]` converts `M_poly` -> `pcrClausePoly F c`
  let ph4 := stepNorm.1 ++ (redOut.1 ++ (stepWeak.1 ++ [sErWeak]))
  have hbaseMergedMon : cfgPCRMonomialSpace baseMerged ≤ cfgPCRMonomialSpace base + 1 :=
    cfgPCRMonomialSpace_append_singleton_le base _ (card_pcrPolyMonomials_pcrClausePoly_le_one _)
  have hph4Val : pcrSpaceValid cnf (base ++ [M_poly]) ph4 := by
    rw [pcrSpaceValid_append]
    refine ⟨stepNorm.2.1, ?_⟩
    rw [stepNorm.2.2.1, pcrSpaceValid_append]
    refine ⟨redOut.2.1, ?_⟩
    rw [redOut.2.2.1]
    change pcrSpaceValid cnf baseMerged (stepWeak.1 ++ [sErWeak])
    rw [pcrSpaceValid_append]
    refine ⟨stepWeak.2.1, ?_⟩
    rw [stepWeak.2.2.1]
    exact ⟨hsErWeak, trivial⟩
  have hph4Run : pcrSpaceRun (base ++ [M_poly]) ph4 = base ++ [pcrClausePoly F c] := by
    dsimp only [ph4]
    rw [pcrSpaceRun_append, stepNorm.2.2.1, pcrSpaceRun_append, redOut.2.2.1]
    change pcrSpaceRun baseMerged (stepWeak.1 ++ [sErWeak]) = _
    rw [pcrSpaceRun_append, stepWeak.2.2.1]
    exact hErWeakRun
  have hph4Space : pcrTraceMonomialSpace (base ++ [M_poly]) ph4 ≤ cfgPCRMonomialSpace base + 6 := by
    dsimp only [ph4]
    apply pcrTraceMonomialSpace_append_le
    · exact le_trans stepNorm.2.2.2 (by omega)
    · rw [stepNorm.2.2.1]
      apply pcrTraceMonomialSpace_append_le
      · exact le_trans redOut.2.2.2 (by omega)
      · rw [redOut.2.2.1]
        change pcrTraceMonomialSpace baseMerged (stepWeak.1 ++ [sErWeak]) ≤ _
        apply pcrTraceMonomialSpace_append_le
        · exact le_trans stepWeak.2.2.2 (by omega)
        · rw [stepWeak.2.2.1]
          apply pcrTraceMonomialSpace_le
          intro m hm
          simp only [pcrSpaceTrace, hErWeakRun, List.mem_cons, List.not_mem_nil, or_false] at hm
          have hc1 := cfgPCRMonomialSpace_append_singleton_le baseMerged (pcrClausePoly F c)
            (card_pcrPolyMonomials_pcrClausePoly_le_one _)
          have hc2 := cfgPCRMonomialSpace_append_singleton_le base (pcrClausePoly F c)
            (card_pcrPolyMonomials_pcrClausePoly_le_one _)
          rcases hm with rfl | rfl
          · omega
          · omega
  refine ⟨((ph1 ++ ph2) ++ ph3) ++ ph4, ?_, ?_, ?_⟩
  · rw [pcrSpaceValid_append cnf base ((ph1 ++ ph2) ++ ph3) ph4,
      pcrSpaceValid_append cnf base (ph1 ++ ph2) ph3,
      pcrSpaceValid_append cnf base ph1 ph2]
    refine ⟨⟨⟨hph1Val, by rw [hph1Run]; exact hph2Val⟩, ?_⟩, ?_⟩
    · rw [pcrSpaceRun_append base ph1 ph2, hph1Run, hph2Run]; exact hph3Val
    · rw [pcrSpaceRun_append base (ph1 ++ ph2) ph3,
        pcrSpaceRun_append base ph1 ph2, hph1Run, hph2Run, hph3Run]
      exact hph4Val
  · rw [pcrSpaceRun_append base ((ph1 ++ ph2) ++ ph3) ph4,
      pcrSpaceRun_append base (ph1 ++ ph2) ph3,
      pcrSpaceRun_append base ph1 ph2,
      hph1Run, hph2Run, hph3Run, hph4Run]
  · apply pcrTraceMonomialSpace_append_le
    · apply pcrTraceMonomialSpace_append_le
      · exact pcrTraceMonomialSpace_append_le _ ph1 ph2 hph1Space (by rw [hph1Run]; exact hph2Space)
      · rw [pcrSpaceRun_append base ph1 ph2, hph1Run, hph2Run]; exact hph3Space
    · rw [pcrSpaceRun_append base (ph1 ++ ph2) ph3,
        pcrSpaceRun_append base ph1 ph2, hph1Run, hph2Run, hph3Run]
      exact hph4Space


private theorem pcr_cfg_length_le_resClauseSpace {n : Nat} {resCfg dedupCfg : List (Clause n)}
    (hnd : (dedupCfg.map clauseSet).Nodup)
    (hsub : ∀ c ∈ dedupCfg, ∃ d ∈ resCfg, clauseSet d = clauseSet c) :
    dedupCfg.length ≤ cfgResClauseSpace resCfg := by
  dsimp only [cfgResClauseSpace]
  calc
    dedupCfg.length = (dedupCfg.map clauseSet).length := (List.length_map _).symm
    _ = (dedupCfg.map clauseSet).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (resCfg.map clauseSet).toFinset.card := by
        apply Finset.card_le_card
        intro s hs
        rw [List.mem_toFinset, List.mem_map] at hs ⊢
        obtain ⟨c, hc, rfl⟩ := hs
        obtain ⟨d, hd, hEq⟩ := hsub c hc
        exact ⟨d, hd, hEq⟩

private structure PCRDedupInv {n : Nat} (resCfg dedupCfg : List (Clause n)) : Prop where
  nodupSet : (dedupCfg.map clauseSet).Nodup
  allNodup : ∀ c ∈ dedupCfg, c.Nodup
  subRes : ∀ c ∈ dedupCfg, ∃ d ∈ resCfg, clauseSet d = clauseSet c
  coverRes : ∀ d ∈ resCfg, ∃ k : Nat, ∃ hk : k < dedupCfg.length,
    clauseSet (dedupCfg[k]'hk) = clauseSet d

private theorem pcrDedupInv_append_fresh {n : Nat} {resCfg dedupCfg : List (Clause n)}
    (hinv : PCRDedupInv resCfg dedupCfg) (c₀ cNew : Clause n)
    (hcNewNd : cNew.Nodup) (hcNewEq : clauseSet cNew = clauseSet c₀)
    (hfresh : ∀ c ∈ dedupCfg, clauseSet c ≠ clauseSet cNew) :
    PCRDedupInv (resCfg ++ [c₀]) (dedupCfg ++ [cNew]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
    refine ⟨hinv.nodupSet, List.nodup_singleton _, fun x hx y hy heq => ?_⟩
    simp only [List.mem_singleton] at hy
    rw [List.mem_map] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    exact hfresh c hc (heq.trans hy)
  · intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact hinv.allNodup c h1
    · simp only [List.mem_singleton] at h2; subst h2; exact hcNewNd
  · intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · obtain ⟨d, hd, hEq⟩ := hinv.subRes c h1
      exact ⟨d, List.mem_append_left _ hd, hEq⟩
    · simp only [List.mem_singleton] at h2; subst h2
      exact ⟨c₀, List.mem_append_right _ List.mem_cons_self, hcNewEq.symm⟩
  · intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · obtain ⟨k, hk, hEq⟩ := hinv.coverRes d h1
      refine ⟨k, by simp; omega, ?_⟩
      rw [← bbGetD_eq_getElem (dedupCfg ++ [cNew]) (by simp; omega) [],
        bbGetD_append_left dedupCfg [cNew] hk [], bbGetD_eq_getElem dedupCfg hk []]
      exact hEq
    · simp only [List.mem_singleton] at h2; subst h2
      refine ⟨dedupCfg.length, by simp, ?_⟩
      rw [← bbGetD_eq_getElem (dedupCfg ++ [cNew]) (by simp) [],
        bbGetD_append_self dedupCfg cNew [] []]
      exact hcNewEq

private theorem pcrDedupInv_append_existing {n : Nat} {resCfg dedupCfg : List (Clause n)}
    (hinv : PCRDedupInv resCfg dedupCfg) (c₀ : Clause n)
    (hkEx : ∃ k : Nat, ∃ hk : k < dedupCfg.length, clauseSet (dedupCfg[k]'hk) = clauseSet c₀) :
    PCRDedupInv (resCfg ++ [c₀]) dedupCfg := by
  refine ⟨hinv.nodupSet, hinv.allNodup, ?_, ?_⟩
  · intro c hc
    obtain ⟨d, hd, hEq⟩ := hinv.subRes c hc
    exact ⟨d, List.mem_append_left _ hd, hEq⟩
  · intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · exact hinv.coverRes d h1
    · simp only [List.mem_singleton] at h2; subst h2; exact hkEx

private structure PCRResSimOut (F : Type) [CommRing F] {n : Nat} (cnf : CNF n)
    (resCfg dedupCfg : List (Clause n)) (ss : List (ResSpaceStep n)) where
  steps : List (PCRSpaceStep F n)
  valid : pcrSpaceValid cnf (dedupCfg.map fun c => pcrClausePoly F c) steps
  finDedup : List (Clause n)
  finInv : PCRDedupInv (resSpaceRun resCfg ss) finDedup
  runEq : pcrSpaceRun (dedupCfg.map fun c => pcrClausePoly F c) steps =
    finDedup.map fun c => pcrClausePoly F c
  spaceLe : pcrTraceMonomialSpace (dedupCfg.map fun c => pcrClausePoly F c) steps ≤
    resTraceClauseSpace resCfg ss + 6

private theorem clauseSet_dedupLits {n : Nat} (c : Clause n) :
    clauseSet (dedupLits c) = clauseSet c := by
  ext lt
  simp only [clauseSet, List.mem_toFinset, mem_dedupLits]

private theorem cfgPCRMonomialSpace_map_pcrClausePoly_le {F : Type} [CommRing F] {n : Nat}
    (xs : List (Clause n)) :
    cfgPCRMonomialSpace (xs.map fun d => pcrClausePoly F d) ≤ xs.length := by
  dsimp only [cfgPCRMonomialSpace]
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := card_pcrPolyMonomials_pcrClausePoly_le_one (F := F) x
      omega

private noncomputable def pcrSimAddNewClause {F : Type} [CommRing F] {n : Nat} (cnf : CNF n)
    (resCfg dedupCfg : List (Clause n)) (hinv : PCRDedupInv resCfg dedupCfg)
    (cNew : Clause n) (hcNewNd : cNew.Nodup)
    (cOrig : Clause n) (hcEq : clauseSet cNew = clauseSet cOrig)
    (makeSteps : (∀ (k : Nat) (hk : k < dedupCfg.length), clauseSet (dedupCfg[k]'hk) ≠ clauseSet cNew) →
      { steps : List (PCRSpaceStep F n) //
        pcrSpaceValid cnf (dedupCfg.map fun d => pcrClausePoly F d) steps ∧
        pcrSpaceRun (dedupCfg.map fun d => pcrClausePoly F d) steps =
          (dedupCfg.map fun d => pcrClausePoly F d) ++ [pcrClausePoly F cNew] ∧
        pcrTraceMonomialSpace (dedupCfg.map fun d => pcrClausePoly F d) steps ≤
          cfgPCRMonomialSpace (dedupCfg.map fun d => pcrClausePoly F d) + 6 }) :
    { dedupNext : List (Clause n) × List (PCRSpaceStep F n) //
      PCRDedupInv (resCfg ++ [cOrig]) dedupNext.1 ∧
      pcrSpaceValid cnf (dedupCfg.map fun d => pcrClausePoly F d) dedupNext.2 ∧
      pcrSpaceRun (dedupCfg.map fun d => pcrClausePoly F d) dedupNext.2 =
        dedupNext.1.map (fun d => pcrClausePoly F d) ∧
      pcrTraceMonomialSpace (dedupCfg.map fun d => pcrClausePoly F d) dedupNext.2 ≤
        cfgResClauseSpace resCfg + 6 } := by
  let pcrBase := dedupCfg.map fun d => pcrClausePoly F d
  have hbaseMon : cfgPCRMonomialSpace pcrBase ≤ cfgResClauseSpace resCfg :=
    le_trans (cfgPCRMonomialSpace_map_pcrClausePoly_le dedupCfg)
      (pcr_cfg_length_le_resClauseSpace hinv.nodupSet hinv.subRes)
  by_cases hex : ∃ k : Nat, ∃ hk : k < dedupCfg.length, clauseSet (dedupCfg[k]'hk) = clauseSet cNew
  · refine ⟨(dedupCfg, []), pcrDedupInv_append_existing hinv cOrig ?_, trivial, rfl, ?_⟩
    · obtain ⟨k, hk, hEq⟩ := hex
      exact ⟨k, hk, hEq.trans hcEq⟩
    · apply pcrTraceMonomialSpace_le
      intro m hm
      simp only [pcrSpaceTrace, List.mem_singleton] at hm
      subst hm
      exact le_trans hbaseMon (by omega)
  · have hfresh : ∀ c ∈ dedupCfg, clauseSet c ≠ clauseSet cNew := by
      intro c hc hEq
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      exact hex ⟨k, hk, hEq⟩
    let mk := makeSteps (fun k hk => hfresh _ (List.getElem_mem hk))
    refine ⟨(dedupCfg ++ [cNew], mk.1),
      pcrDedupInv_append_fresh hinv cOrig cNew hcNewNd hcEq hfresh,
      mk.2.1, ?_, le_trans mk.2.2.2 (Nat.add_le_add_right hbaseMon 6)⟩
    rw [mk.2.2.1, List.map_append, List.map_cons, List.map_nil]

private noncomputable def pcrSimulateResAux {F : Type} [CommRing F] {n : Nat} (cnf : CNF n) :
    ∀ (resCfg dedupCfg : List (Clause n)) (ss : List (ResSpaceStep n)),
      PCRDedupInv resCfg dedupCfg →
      resSpaceValid cnf resCfg ss = true →
      PCRResSimOut F cnf resCfg dedupCfg ss
  | resCfg, dedupCfg, [], hinv, _ =>
      { steps := []
        valid := trivial
        finDedup := dedupCfg
        finInv := hinv
        runEq := rfl
        spaceLe := by
          apply pcrTraceMonomialSpace_le
          intro m hm
          simp only [pcrSpaceTrace, List.mem_singleton] at hm
          subst hm
          have h2 := le_trans (cfgPCRMonomialSpace_map_pcrClausePoly_le (F := F) dedupCfg)
            (pcr_cfg_length_le_resClauseSpace hinv.nodupSet hinv.subRes)
          have h3 := bb_mem_le_foldl_max cfgResClauseSpace (xs := resSpaceTrace resCfg [])
            (x := resCfg) List.mem_cons_self 0
          dsimp only [resTraceClauseSpace]
          omega }
  | resCfg, dedupCfg, s :: ss, hinv, hval =>
      let hparts := Bool.and_eq_true _ _ |>.mp hval
      let hs := hparts.1
      let hrest := hparts.2
      let pcrBase := dedupCfg.map fun d => pcrClausePoly F d
      match hstep : s with
      | .axiomClause c => by
          let hs' : (ResSpaceStep.axiomClause c).isValid cnf resCfg = true := hstep ▸ hs
          have hcMem : c ∈ cnf := of_decide_eq_true hs'
          let step := pcrSimAddNewClause (F := F) cnf resCfg dedupCfg hinv (dedupLits c)
            (nodup_dedupLits c) c (clauseSet_dedupLits c)
            (fun _ => pcrSimAxiomClause (F := F) cnf pcrBase c hcMem)
          let tail := pcrSimulateResAux (F := F) cnf (ResSpaceStep.next resCfg (.axiomClause c))
            step.1.1 ss step.2.1 (by simpa [hstep] using hrest)
          exact
            { steps := step.1.2 ++ tail.steps
              valid :=
                (pcrSpaceValid_append cnf pcrBase step.1.2 tail.steps).mpr
                  ⟨step.2.2.1, by rw [step.2.2.2.1]; exact tail.valid⟩
              finDedup := tail.finDedup
              finInv := tail.finInv
              runEq := by
                rw [pcrSpaceRun_append, step.2.2.2.1]
                exact tail.runEq
              spaceLe := by
                apply pcrTraceMonomialSpace_append_le
                · exact le_trans step.2.2.2.2
                    (Nat.add_le_add_right (bb_mem_le_foldl_max cfgResClauseSpace
                      (xs := resSpaceTrace resCfg (.axiomClause c :: ss))
                      List.mem_cons_self 0) 6)
                · rw [step.2.2.2.1]
                  exact le_trans tail.spaceLe (by
                    apply Nat.add_le_add_right
                    apply resTraceClauseSpace_le
                    intro m hm
                    exact bb_mem_le_foldl_max cfgResClauseSpace
                      (xs := resSpaceTrace resCfg (.axiomClause c :: ss))
                      (List.mem_cons_of_mem _ hm) 0) }
      | .weaken idx c => by
          let hs' : (ResSpaceStep.weaken idx c).isValid cnf resCfg = true := hstep ▸ hs
          have hidxOpt : ∃ hidx : idx < resCfg.length,
              (resCfg[idx]'hidx).all (fun lt => decide (lt ∈ c)) = true := by
            dsimp only [ResSpaceStep.isValid] at hs'
            cases hq : resCfg[idx]? with
            | none => rw [hq] at hs'; cases hs'
            | some c₀ =>
                rw [hq] at hs'
                have hlt : idx < resCfg.length := by
                  by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hq; cases hq
                have hc₀ : resCfg[idx]'hlt = c₀ :=
                  Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hq)
                exact ⟨hlt, hc₀.symm ▸ hs'⟩
          let slot := hinv.coverRes (resCfg[idx]'hidxOpt.1) (List.getElem_mem hidxOpt.1)
          let kIdx := slot.choose
          have hkSpec : ∃ hk : kIdx < dedupCfg.length,
              clauseSet (dedupCfg[kIdx]'hk) = clauseSet (resCfg[idx]'hidxOpt.1) :=
            slot.choose_spec
          have hkLt : kIdx < pcrBase.length := by simp [pcrBase, hkSpec.1]
          have hkEq : pcrBase[kIdx]'hkLt = pcrClausePoly F (dedupCfg[kIdx]'hkSpec.1) := by
            simp [pcrBase]
          have hsub : ∀ lt ∈ dedupCfg[kIdx]'hkSpec.1, lt ∈ dedupLits c := by
            intro lt hlt
            rw [mem_dedupLits]
            have hmSet : lt ∈ clauseSet (resCfg[idx]'hidxOpt.1) := by
              rw [← hkSpec.2]; exact List.mem_toFinset.mpr hlt
            exact of_decide_eq_true (List.all_eq_true.mp hidxOpt.2 lt (List.mem_toFinset.mp hmSet))
          let step := pcrSimAddNewClause (F := F) cnf resCfg dedupCfg hinv (dedupLits c)
            (nodup_dedupLits c) c (clauseSet_dedupLits c)
            (fun _ =>
              let wk := pcrSimWeaken (F := F) cnf pcrBase kIdx (dedupCfg[kIdx]'hkSpec.1)
                (dedupLits c) hkLt hkEq (hinv.allNodup _ (List.getElem_mem hkSpec.1))
                (nodup_dedupLits c) hsub
              ⟨wk.1, wk.2.1, wk.2.2.1, le_trans wk.2.2.2 (by dsimp only [pcrBase]; omega)⟩)
          let tail := pcrSimulateResAux (F := F) cnf (ResSpaceStep.next resCfg (.weaken idx c))
            step.1.1 ss step.2.1 (by simpa [hstep] using hrest)
          exact
            { steps := step.1.2 ++ tail.steps
              valid :=
                (pcrSpaceValid_append cnf pcrBase step.1.2 tail.steps).mpr
                  ⟨step.2.2.1, by rw [step.2.2.2.1]; exact tail.valid⟩
              finDedup := tail.finDedup
              finInv := tail.finInv
              runEq := by
                rw [pcrSpaceRun_append, step.2.2.2.1]
                exact tail.runEq
              spaceLe := by
                apply pcrTraceMonomialSpace_append_le
                · exact le_trans step.2.2.2.2
                    (Nat.add_le_add_right (bb_mem_le_foldl_max cfgResClauseSpace
                      (xs := resSpaceTrace resCfg (.weaken idx c :: ss))
                      List.mem_cons_self 0) 6)
                · rw [step.2.2.2.1]
                  exact le_trans tail.spaceLe (by
                    apply Nat.add_le_add_right
                    apply resTraceClauseSpace_le
                    intro m hm
                    exact bb_mem_le_foldl_max cfgResClauseSpace
                      (xs := resSpaceTrace resCfg (.weaken idx c :: ss))
                      (List.mem_cons_of_mem _ hm) 0) }
      | .resolve v iL iR c => by
          let hs' : (ResSpaceStep.resolve v iL iR c).isValid cnf resCfg = true := hstep ▸ hs
          have hOpt : ∃ (hiL : iL < resCfg.length) (hiR : iR < resCfg.length),
              (decide (⟨v, true⟩ ∈ resCfg[iL]'hiL) && decide (⟨v, false⟩ ∈ resCfg[iR]'hiR) &&
              (resCfg[iL]'hiL).all (fun lt => decide (lt = ⟨v, true⟩) || decide (lt ∈ c)) &&
              (resCfg[iR]'hiR).all (fun lt => decide (lt = ⟨v, false⟩) || decide (lt ∈ c))) = true := by
            dsimp only [ResSpaceStep.isValid] at hs'
            cases hL : resCfg[iL]? with
            | none => rw [hL] at hs'; cases hs'
            | some cL =>
                cases hR : resCfg[iR]? with
                | none => rw [hL, hR] at hs'; cases hs'
                | some cR =>
                    rw [hL, hR] at hs'
                    have hiL : iL < resCfg.length := by
                      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hL; cases hL
                    have hiR : iR < resCfg.length := by
                      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hR; cases hR
                    have hcL : resCfg[iL]'hiL = cL :=
                      Option.some.inj ((List.getElem?_eq_getElem hiL).symm.trans hL)
                    have hcR : resCfg[iR]'hiR = cR :=
                      Option.some.inj ((List.getElem?_eq_getElem hiR).symm.trans hR)
                    exact ⟨hiL, hiR, hcL.symm ▸ hcR.symm ▸ hs'⟩
          have hcond := hOpt.2.2
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hcond
          let slotL := hinv.coverRes (resCfg[iL]'hOpt.1) (List.getElem_mem hOpt.1)
          let kL := slotL.choose
          have hkLSpec : ∃ hk : kL < dedupCfg.length,
              clauseSet (dedupCfg[kL]'hk) = clauseSet (resCfg[iL]'hOpt.1) := slotL.choose_spec
          let slotR := hinv.coverRes (resCfg[iR]'hOpt.2.1) (List.getElem_mem hOpt.2.1)
          let kR := slotR.choose
          have hkRSpec : ∃ hk : kR < dedupCfg.length,
              clauseSet (dedupCfg[kR]'hk) = clauseSet (resCfg[iR]'hOpt.2.1) := slotR.choose_spec
          let dL := dedupCfg[kL]'hkLSpec.1
          let dR := dedupCfg[kR]'hkRSpec.1
          have hkLLt : kL < pcrBase.length := by simp [pcrBase, hkLSpec.1]
          have hkRLt : kR < pcrBase.length := by simp [pcrBase, hkRSpec.1]
          have hkLEq : pcrBase[kL]'hkLLt = pcrClausePoly F dL := by simp [pcrBase, dL]
          have hkREq : pcrBase[kR]'hkRLt = pcrClausePoly F dR := by simp [pcrBase, dR]
          have hvL : ⟨v, true⟩ ∈ dL := by
            have := Finset.ext_iff.mp hkLSpec.2 ⟨v, true⟩
            exact List.mem_toFinset.mp (this.mpr (List.mem_toFinset.mpr hcond.1.1.1))
          have hvR : ⟨v, false⟩ ∈ dR := by
            have := Finset.ext_iff.mp hkRSpec.2 ⟨v, false⟩
            exact List.mem_toFinset.mp (this.mpr (List.mem_toFinset.mpr hcond.1.1.2))
          have hsubL : ∀ lt ∈ dL.erase ⟨v, true⟩, lt ∈ dedupLits c := fun lt hlt => by
            rw [mem_dedupLits]
            have hne : lt ≠ ⟨v, true⟩ := fun heq => by
              subst heq
              exact (List.Nodup.not_mem_erase (hinv.allNodup _ (List.getElem_mem hkLSpec.1))) hlt
            have hmemL : lt ∈ resCfg[iL]'hOpt.1 := by
              have h1 := Finset.ext_iff.mp hkLSpec.2 lt
              exact List.mem_toFinset.mp (h1.mp (List.mem_toFinset.mpr (List.mem_of_mem_erase hlt)))
            exact (hcond.1.2 lt hmemL).elim (fun hbad => False.elim (hne hbad)) id
          have hsubR : ∀ lt ∈ dR.erase ⟨v, false⟩, lt ∈ dedupLits c := fun lt hlt => by
            rw [mem_dedupLits]
            have hne : lt ≠ ⟨v, false⟩ := fun heq => by
              subst heq
              exact (List.Nodup.not_mem_erase (hinv.allNodup _ (List.getElem_mem hkRSpec.1))) hlt
            have hmemR : lt ∈ resCfg[iR]'hOpt.2.1 := by
              have h1 := Finset.ext_iff.mp hkRSpec.2 lt
              exact List.mem_toFinset.mp (h1.mp (List.mem_toFinset.mpr (List.mem_of_mem_erase hlt)))
            exact (hcond.2 lt hmemR).elim (fun hbad => False.elim (hne hbad)) id
          let step := pcrSimAddNewClause (F := F) cnf resCfg dedupCfg hinv (dedupLits c)
            (nodup_dedupLits c) c (clauseSet_dedupLits c)
            (fun _ => pcrSimResolve (F := F) cnf pcrBase v kL kR dL dR (dedupLits c) hkLLt hkRLt
              hkLEq hkREq (hinv.allNodup _ (List.getElem_mem hkLSpec.1))
              (hinv.allNodup _ (List.getElem_mem hkRSpec.1)) (nodup_dedupLits c)
              hvL hvR hsubL hsubR)
          let tail := pcrSimulateResAux (F := F) cnf (ResSpaceStep.next resCfg (.resolve v iL iR c))
            step.1.1 ss step.2.1 (by simpa [hstep] using hrest)
          exact
            { steps := step.1.2 ++ tail.steps
              valid :=
                (pcrSpaceValid_append cnf pcrBase step.1.2 tail.steps).mpr
                  ⟨step.2.2.1, by rw [step.2.2.2.1]; exact tail.valid⟩
              finDedup := tail.finDedup
              finInv := tail.finInv
              runEq := by
                rw [pcrSpaceRun_append, step.2.2.2.1]
                exact tail.runEq
              spaceLe := by
                apply pcrTraceMonomialSpace_append_le
                · exact le_trans step.2.2.2.2
                    (Nat.add_le_add_right (bb_mem_le_foldl_max cfgResClauseSpace
                      (xs := resSpaceTrace resCfg (.resolve v iL iR c :: ss))
                      List.mem_cons_self 0) 6)
                · rw [step.2.2.2.1]
                  exact le_trans tail.spaceLe (by
                    apply Nat.add_le_add_right
                    apply resTraceClauseSpace_le
                    intro m hm
                    exact bb_mem_le_foldl_max cfgResClauseSpace
                      (xs := resSpaceTrace resCfg (.resolve v iL iR c :: ss))
                      (List.mem_cons_of_mem _ hm) 0) }
      | .erase keep => by
          let resNext := ResSpaceStep.next resCfg (.erase keep)
          let keepDedup : List Nat := (List.range dedupCfg.length).filter
            (fun k => resNext.any (fun d => decide (clauseSet d = clauseSet (dedupCfg.getD k []))))
          let dedupNext := keepDedup.map (fun k => dedupCfg.getD k [])
          have hkeepNd : keepDedup.Nodup := (List.nodup_range).filter _
          have hkeepLt : ∀ k ∈ keepDedup, k < pcrBase.length := fun k hk => by
            have := List.mem_range.mp (List.mem_filter.mp hk).1
            simpa [pcrBase] using this
          let sEr : PCRSpaceStep F n := .erase keepDedup
          have hsEr : sEr.Valid cnf pcrBase := ⟨hkeepNd, hkeepLt⟩
          have hErRun : sEr.next pcrBase = dedupNext.map (fun c => pcrClausePoly F c) := by
            dsimp only [sEr, PCRSpaceStep.next, dedupNext, pcrBase]
            rw [List.map_map]
            apply List.map_congr_left
            intro k hk
            simp only [Function.comp_def]
            have hkD : k < dedupCfg.length := List.mem_range.mp (List.mem_filter.mp hk).1
            rw [bbGetD_eq_getElem (dedupCfg.map fun d => pcrClausePoly F d) (by simp [hkD]) [],
              List.getElem_map, bbGetD_eq_getElem dedupCfg hkD []]
          have hinvNext : PCRDedupInv resNext dedupNext := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [List.nodup_iff_getElem?_ne_getElem?]
              intro a b hab hbLt hEq
              rw [List.length_map, List.length_map] at hbLt
              have haLt : a < keepDedup.length := Nat.lt_trans hab hbLt
              simp only [dedupNext, List.getElem?_map, List.getElem?_eq_getElem haLt,
                List.getElem?_eq_getElem hbLt, Option.map_some, Option.some.injEq] at hEq
              have haR : keepDedup[a]'haLt < dedupCfg.length :=
                List.mem_range.mp (List.mem_filter.mp (List.getElem_mem haLt)).1
              have hbR : keepDedup[b]'hbLt < dedupCfg.length :=
                List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hbLt)).1
              rw [bbGetD_eq_getElem dedupCfg haR [], bbGetD_eq_getElem dedupCfg hbR []] at hEq
              have hfin : (⟨keepDedup[a]'haLt, by simp [haR]⟩ : Fin (dedupCfg.map clauseSet).length) =
                  ⟨keepDedup[b]'hbLt, by simp [hbR]⟩ :=
                (List.nodup_iff_injective_getElem.mp hinv.nodupSet) (by simp [hEq])
              have hkVal : keepDedup[a]'haLt = keepDedup[b]'hbLt := congrArg Fin.val hfin
              have habFin : (⟨a, haLt⟩ : Fin keepDedup.length) = ⟨b, hbLt⟩ :=
                (List.nodup_iff_injective_getElem.mp hkeepNd) hkVal
              exact Nat.ne_of_lt hab (congrArg Fin.val habFin)
            · intro c hc
              obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
              have hkD : k < dedupCfg.length := List.mem_range.mp (List.mem_filter.mp hk).1
              rw [bbGetD_eq_getElem dedupCfg hkD []]
              exact hinv.allNodup _ (List.getElem_mem hkD)
            · intro c hc
              obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
              obtain ⟨d, hd, hdeq⟩ := List.any_eq_true.mp (List.mem_filter.mp hk).2
              exact ⟨d, hd, of_decide_eq_true hdeq⟩
            · intro d hd
              have hs' : (ResSpaceStep.erase keep).isValid cnf resCfg = true := hstep ▸ hs
              have hdRes : d ∈ resCfg := by
                simp only [ResSpaceStep.isValid, Bool.and_eq_true, List.all_eq_true,
                  decide_eq_true_eq] at hs'
                exact mem_map_getD_of_lt hs'.2 hd
              obtain ⟨k, hkD, hkEq⟩ := hinv.coverRes d hdRes
              have hkFilt : k ∈ keepDedup := List.mem_filter.mpr
                ⟨List.mem_range.mpr hkD, List.any_eq_true.mpr ⟨d, hd, decide_eq_true (by
                  rw [bbGetD_eq_getElem dedupCfg hkD []]; exact hkEq.symm)⟩⟩
              obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hkFilt
              refine ⟨j, by simp [dedupNext, hj], ?_⟩
              simp only [dedupNext, List.getElem_map, hjEq, bbGetD_eq_getElem dedupCfg hkD []]
              exact hkEq
          let tail := pcrSimulateResAux (F := F) cnf resNext dedupNext ss hinvNext
            (by simpa [hstep] using hrest)
          exact
            { steps := sEr :: tail.steps
              valid := ⟨hsEr, by rw [hErRun]; exact tail.valid⟩
              finDedup := tail.finDedup
              finInv := tail.finInv
              runEq := by
                dsimp only [pcrSpaceRun, resSpaceRun]
                rw [hErRun]
                exact tail.runEq
              spaceLe := by
                apply pcrTraceMonomialSpace_le
                intro m hm
                dsimp only [pcrSpaceTrace] at hm
                rw [hErRun] at hm
                rcases List.mem_cons.mp hm with hmEq | hm'
                · rw [hmEq]
                  have h2 := le_trans (cfgPCRMonomialSpace_map_pcrClausePoly_le (F := F) dedupCfg)
                    (pcr_cfg_length_le_resClauseSpace hinv.nodupSet hinv.subRes)
                  have h3 := bb_mem_le_foldl_max cfgResClauseSpace
                    (xs := resSpaceTrace resCfg (.erase keep :: ss)) List.mem_cons_self 0
                  dsimp only [resTraceClauseSpace]
                  omega
                · have hle := le_trans (bb_mem_le_foldl_max cfgPCRMonomialSpace hm' 0) tail.spaceLe
                  refine le_trans hle (Nat.add_le_add_right ?_ 6)
                  apply resTraceClauseSpace_le
                  intro x hx
                  exact bb_mem_le_foldl_max cfgResClauseSpace
                    (xs := resSpaceTrace resCfg (.erase keep :: ss))
                    (List.mem_cons_of_mem _ hx) 0 }

/-- **Space-Preserving Simulation of Resolution by `PCR_F` (ABRW02, FLNRT15):**
For every field `F`, every blackboard Resolution refutation `π : ResSpaceProof cnf` compiles
into a `PCRSpaceProof F cnf` satisfying `pcrMonomialSpace π' ≤ resClauseSpace π + 6`
(and hence `pcrTermSpace π' ≤ resClauseSpace π + 6`). -/
noncomputable def pcr_simulates_res_preserving_space (F : Type) [Field F] {n : Nat} {cnf : CNF n}
    (π : ResSpaceProof cnf) :
    { π' : PCRSpaceProof F cnf //
      pcrMonomialSpace π' ≤ resClauseSpace π + 6 ∧
      pcrTermSpace π' ≤ resClauseSpace π + 6 } := by
  let hInit : PCRDedupInv ([] : List (Clause n)) ([] : List (Clause n)) :=
    { nodupSet := List.nodup_nil
      allNodup := fun _ h => False.elim (List.not_mem_nil h)
      subRes := fun _ h => False.elim (List.not_mem_nil h)
      coverRes := fun _ h => False.elim (List.not_mem_nil h) }
  let sim := pcrSimulateResAux (F := F) cnf [] [] π.steps hInit π.valid
  have h1 : sparsePolyToMvPoly (pcrClausePoly F ([] : Clause n)) = (1 : MvPolynomial (Fin (2 * n)) F) := by
    simp [sparsePolyToMvPoly_pcrClausePoly]
  have hder : ∃ p ∈ pcrSpaceRun [] sim.steps, sparsePolyToMvPoly p = 1 := by
    have hrun := sim.runEq
    change pcrSpaceRun [] sim.steps = _ at hrun
    rw [hrun]
    obtain ⟨k, hk, hkEq⟩ := sim.finInv.coverRes [] π.derives_nil
    have hkEmpty : sim.finDedup[k]'hk = [] := by
      have h0 : clauseSet (sim.finDedup[k]'hk) = (∅ : Finset (Lit n)) := hkEq
      by_contra hne
      rcases List.exists_mem_of_ne_nil _ hne with ⟨lt, hlt⟩
      have := Finset.ext_iff.mp h0 lt
      simp [clauseSet, hlt] at this
    refine ⟨pcrClausePoly F ([] : Clause n), List.mem_map.mpr ⟨sim.finDedup[k]'hk, List.getElem_mem hk, by
      rw [hkEmpty]⟩, h1⟩
  let out : PCRSpaceProof F cnf :=
    { steps := sim.steps, valid := sim.valid, derives_one := hder }
  refine ⟨out, sim.spaceLe, le_trans (pcrTermSpace_le_pcrMonomialSpace out) sim.spaceLe⟩

/-! ## Section 3: Worst-Case Linear Clause Space & `PCR` Monomial Space (ABRW02, FLNRT15) -/

private def findFalsifiedClause {n : Nat} (cnf : CNF n) (a : Assignment n) : Option (Clause n) :=
  cnf.find? (fun c => !c.eval a)

private theorem findFalsifiedClause_some {n : Nat} {cnf : CNF n} (hunsat : cnf.Unsatisfiable)
    (a : Assignment n) :
    ∃ c : Clause n, findFalsifiedClause cnf a = some c ∧ c ∈ cnf ∧ c.eval a = false := by
  have hev : cnf.eval a = false := hunsat a
  cases h : findFalsifiedClause cnf a with
  | some c =>
      refine ⟨c, rfl, List.mem_of_find?_eq_some h, ?_⟩
      have hb := List.find?_some h
      simp only [Bool.not_eq_true'] at hb
      exact hb
  | none =>
      exfalso
      have htrue : cnf.eval a = true := by
        rw [CNF.eval_eq_true_iff]
        intro c hc
        have hnot := List.find?_eq_none.mp h c hc
        simp only [Bool.not_eq_true'] at hnot
        cases hc_ev : c.eval a with
        | true => rfl
        | false => rw [hc_ev] at hnot; exact False.elim (hnot rfl)
      rw [htrue] at hev
      cases hev

private def PrefixFalsified (n k : Nat) (ρ : Assignment n) (c : Clause n) : Prop :=
  ∀ lt ∈ c, lt.var.val < k ∧ lt.sign = !(ρ lt.var)

private theorem prefixFalsified_of_lt_eq {n k : Nat} (ρ₁ ρ₂ : Assignment n)
    (hagree : ∀ v : Fin n, v.val < k → ρ₁ v = ρ₂ v) {c : Clause n}
    (h : PrefixFalsified n k ρ₁ c) : PrefixFalsified n k ρ₂ c := fun lt hlt => by
  obtain ⟨hv, hs⟩ := h lt hlt
  exact ⟨hv, by rw [← hagree lt.var hv]; exact hs⟩

private theorem prefixFalsified_drop_var {n k : Nat} {ρ : Assignment n} {c : Clause n}
    (_hk : k < n) (v : Fin n) (hv : v.val = k) (h : PrefixFalsified n (k + 1) ρ c)
    (hnoPos : ⟨v, true⟩ ∉ c) (hnoNeg : ⟨v, false⟩ ∉ c) :
    PrefixFalsified n k ρ c := by
  intro lt hlt
  obtain ⟨hltK, hltS⟩ := h lt hlt
  have hne : lt.var ≠ v := by
    intro heq
    have hltEq : lt = ⟨v, lt.sign⟩ := by rcases lt with ⟨vr, sg⟩; subst heq; rfl
    rw [hltEq] at hlt
    cases hs : lt.sign with
    | false => exact hnoNeg (hs ▸ hlt)
    | true => exact hnoPos (hs ▸ hlt)
  have hvne : lt.var.val ≠ k := fun hval => hne (Fin.ext (hval.trans hv.symm))
  exact ⟨by omega, hltS⟩

private structure ResBacktrackOut (n k : Nat) (cnf : CNF n) (base : List (Clause n))
    (ρ : Assignment n) where
  steps : List (ResSpaceStep n)
  resClause : Clause n
  valid : resSpaceValid cnf base steps = true
  runEq : resSpaceRun base steps = base ++ [resClause]
  falsified : PrefixFalsified n k ρ resClause
  spaceLe : Nat → Prop -- stored explicitly in subtype below

private def resBTBase {n : Nat} (cnf : CNF n) (hunsat : cnf.Unsatisfiable)
    (m k : Nat) (hkn : n ≤ k) (base : List (Clause n)) (ρ : Assignment n) :
    { p : List (ResSpaceStep n) × Clause n //
      resSpaceValid cnf base p.1 = true ∧
      resSpaceRun base p.1 = base ++ [p.2] ∧
      PrefixFalsified n k ρ p.2 ∧
      resTraceClauseSpace base p.1 ≤ base.length + m + 2 } := by
  match hf : findFalsifiedClause cnf ρ with
  | none =>
      exfalso
      obtain ⟨c, hcEq, _⟩ := findFalsifiedClause_some hunsat ρ
      rw [hf] at hcEq; cases hcEq
  | some c =>
      have hcSpec : c ∈ cnf ∧ c.eval ρ = false := by
        obtain ⟨c', hcEq, hcMem, hcEv⟩ := findFalsifiedClause_some hunsat ρ
        rw [hf] at hcEq
        injection hcEq with hcc
        subst hcc
        exact ⟨hcMem, hcEv⟩
      let sAx : ResSpaceStep n := .axiomClause c
      have hfal : PrefixFalsified n k ρ c := by
        intro lt hlt
        refine ⟨by have := lt.var.isLt; omega, ?_⟩
        have hcF := hcSpec.2
        by_cases hltEv : lt.eval ρ = true
        · have hct : c.eval ρ = true := (Clause.eval_eq_true_iff c ρ).mpr ⟨lt, hlt, hltEv⟩
          rw [hct] at hcF; cases hcF
        · dsimp only [Lit.eval] at hltEv
          cases hs : lt.sign <;> cases ha : ρ lt.var <;> simp_all
      refine ⟨([sAx], c), ?_, rfl, hfal, ?_⟩
      · dsimp only [resSpaceValid, sAx, ResSpaceStep.isValid]
        rw [decide_eq_true hcSpec.1]
        rfl
      · apply resTraceClauseSpace_le
        intro mCfg hm
        simp only [resSpaceTrace, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hmEq | hmEq
        · rw [hmEq]; exact le_trans (cfgResClauseSpace_le_length base) (by omega)
        · rw [hmEq]; exact le_trans (cfgResClauseSpace_le_length (sAx.next base))
            (by dsimp only [sAx, ResSpaceStep.next]; simp; omega)

private def resBTCombine {n : Nat} (cnf : CNF n)
    (k m : Nat) (hk : k < n) (base : List (Clause n)) (ρ : Assignment n)
    (stepsL stepsR : List (ResSpaceStep n)) (cT cF : Clause n)
    (hLval : resSpaceValid cnf base stepsL = true)
    (hLrun : resSpaceRun base stepsL = base ++ [cT])
    (hLfal : PrefixFalsified n (k + 1) (fun w => if w == ⟨k, hk⟩ then true else ρ w) cT)
    (hLsp : resTraceClauseSpace base stepsL ≤ base.length + m + 2)
    (hRval : resSpaceValid cnf (base ++ [cT]) stepsR = true)
    (hRrun : resSpaceRun (base ++ [cT]) stepsR = (base ++ [cT]) ++ [cF])
    (hRfal : PrefixFalsified n (k + 1) (fun w => if w == ⟨k, hk⟩ then false else ρ w) cF)
    (hRsp : resTraceClauseSpace (base ++ [cT]) stepsR ≤ (base ++ [cT]).length + m + 2)
    (hneg : ⟨⟨k, hk⟩, false⟩ ∈ cT) :
    { p : List (ResSpaceStep n) × Clause n //
      resSpaceValid cnf base p.1 = true ∧
      resSpaceRun base p.1 = base ++ [p.2] ∧
      PrefixFalsified n k ρ p.2 ∧
      resTraceClauseSpace base p.1 ≤ base.length + (m + 1) + 2 } := by
  let v : Fin n := ⟨k, hk⟩
  let ρT : Assignment n := fun w => if w == v then true else ρ w
  let ρF : Assignment n := fun w => if w == v then false else ρ w
  let base1 := base ++ [cT]
  let cfg2 := base1 ++ [cF]
  have hF_noNeg : ⟨v, false⟩ ∉ cF := by
    intro hmem
    have hs := (hRfal ⟨v, false⟩ hmem).2
    simp [ρF, v] at hs
  if hpos : ⟨v, true⟩ ∈ cF then
    let cRes := cF.filter (· != ⟨v, true⟩) ++ cT.filter (· != ⟨v, false⟩)
    let sRes : ResSpaceStep n := .resolve v (base.length + 1) base.length cRes
    have hsRes : sRes.isValid cnf cfg2 = true := by
      dsimp only [sRes, ResSpaceStep.isValid]
      have hgetL : cfg2[base.length + 1]? = some cF := by
        rw [List.getElem?_eq_getElem (by simp [cfg2, base1])]
        simp [cfg2, base1]
      have hgetR : cfg2[base.length]? = some cT := by
        rw [List.getElem?_eq_getElem (by simp [cfg2, base1])]
        simp [cfg2, base1]
      rw [hgetL, hgetR]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
      refine ⟨⟨⟨hpos, hneg⟩, ?_⟩, ?_⟩
      · intro lt hlt
        by_cases heq : lt = ⟨v, true⟩
        · exact Or.inl heq
        · refine Or.inr (List.mem_append_left _ (List.mem_filter.mpr ⟨hlt, ?_⟩))
          simp [heq]
      · intro lt hlt
        by_cases heq : lt = ⟨v, false⟩
        · exact Or.inl heq
        · refine Or.inr (List.mem_append_right _ (List.mem_filter.mpr ⟨hlt, ?_⟩))
          simp [heq]
    let cfg3 := cfg2 ++ [cRes]
    let keep := List.range base.length ++ [base.length + 2]
    let sEr : ResSpaceStep n := .erase keep
    have hkeepLt : ∀ i ∈ keep, i < cfg3.length := by
      intro i hi
      simp only [cfg3, cfg2, base1, List.length_append, List.length_cons, List.length_nil]
      rcases List.mem_append.mp hi with h1 | h2
      · have := List.mem_range.mp h1; omega
      · simp only [List.mem_singleton] at h2; omega
    have hsEr : sEr.isValid cnf cfg3 = true := by
      simp only [sEr, ResSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      exact ⟨nodup_range_snoc base.length (base.length + 2) (by omega), hkeepLt⟩
    have hErRun : sEr.next cfg3 = base ++ [cRes] := by
      dsimp only [sEr, ResSpaceStep.next, keep]
      have := bb_map_range_snoc_getD base [cT, cF] cRes [] (base.length + 2) (by simp)
      simpa [cfg3, cfg2, base1, List.append_assoc] using this
    have hResFal : PrefixFalsified n k ρ cRes := by
      intro lt hlt
      rcases List.mem_append.mp hlt with hF | hT
      · obtain ⟨hltF, hne⟩ := List.mem_filter.mp hF
        have hne' : lt ≠ ⟨v, true⟩ := by simpa using hne
        have hfalF := hRfal lt hltF
        have hvarNe : lt.var ≠ v := by
          intro heq
          have hvS : lt.sign = !(ρF v) := heq ▸ hfalF.2
          have hρF : ρF v = false := by simp [ρF]
          rw [hρF] at hvS
          simp only [Bool.not_false] at hvS
          apply hne'
          rcases lt with ⟨vr, sg⟩; subst heq; subst hvS; rfl
        have hvalNe : lt.var.val ≠ k := fun h => hvarNe (Fin.ext h)
        have hagree : ρF lt.var = ρ lt.var := by
          have hbe : (lt.var == v) = false := beq_false_of_ne hvarNe
          dsimp only [ρF]
          rw [hbe]
          rfl
        exact ⟨by have := hfalF.1; omega, by rw [← hagree]; exact hfalF.2⟩
      · obtain ⟨hltT, hne⟩ := List.mem_filter.mp hT
        have hne' : lt ≠ ⟨v, false⟩ := by simpa using hne
        have hfalT := hLfal lt hltT
        have hvarNe : lt.var ≠ v := by
          intro heq
          have hvS : lt.sign = !(ρT v) := heq ▸ hfalT.2
          have hρT : ρT v = true := by simp [ρT]
          rw [hρT] at hvS
          simp only [Bool.not_true] at hvS
          apply hne'
          rcases lt with ⟨vr, sg⟩; subst heq; subst hvS; rfl
        have hvalNe : lt.var.val ≠ k := fun h => hvarNe (Fin.ext h)
        have hagree : ρT lt.var = ρ lt.var := by
          have hbe : (lt.var == v) = false := beq_false_of_ne hvarNe
          dsimp only [ρT]
          rw [hbe]
          rfl
        exact ⟨by have := hfalT.1; omega, by rw [← hagree]; exact hfalT.2⟩
    refine ⟨((stepsL ++ stepsR) ++ [sRes, sEr], cRes), ?_, ?_, hResFal, ?_⟩
    · rw [resSpaceValid_append, resSpaceValid_append, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨hLval, by rw [hLrun]; exact hRval⟩, ?_⟩
      rw [resSpaceRun_append, hLrun, hRrun]
      change (sRes.isValid cnf cfg2 && (sEr.isValid cnf cfg3 && true)) = true
      simp [hsRes, hsEr]
    · rw [resSpaceRun_append, resSpaceRun_append, hLrun, hRrun]
      dsimp only [resSpaceRun, ResSpaceStep.next] at hErRun ⊢
      exact hErRun
    · apply resTraceClauseSpace_append_le
      · apply resTraceClauseSpace_append_le
        · exact le_trans hLsp (by omega)
        · rw [hLrun]
          have hbase1Len : base1.length = base.length + 1 := by simp [base1]
          exact le_trans hRsp (by dsimp only [base1] at hbase1Len ⊢; omega)
      · rw [resSpaceRun_append, hLrun, hRrun]
        apply resTraceClauseSpace_le
        intro x hx
        have hc2 := cfgResClauseSpace_le_length cfg2
        have hc3 := cfgResClauseSpace_le_length cfg3
        have hcR := cfgResClauseSpace_le_length (base ++ [cRes])
        simp only [resSpaceTrace, List.mem_cons, List.not_mem_nil, or_false] at hx
        have hs1n : sRes.next cfg2 = cfg3 := rfl
        rw [hs1n, hErRun] at hx
        rcases hx with hxEq | hxEq | hxEq
        · rw [hxEq]
          have hc2' : cfgResClauseSpace (base ++ [cT] ++ [cF]) ≤ base.length + 2 := by
            have hq := cfgResClauseSpace_le_length (base ++ [cT] ++ [cF])
            simp only [List.length_append, List.length_singleton] at hq
            exact hq
          omega
        · rw [hxEq]
          have hc3' : cfgResClauseSpace cfg3 ≤ base.length + 3 := by
            have := hc3; simp only [cfg3, cfg2, base1, List.length_append, List.length_singleton] at this; exact this
          omega
        · rw [hxEq]
          have hcR' : cfgResClauseSpace (base ++ [cRes]) ≤ base.length + 1 := by
            have := hcR; simp only [List.length_append, List.length_singleton] at this; exact this
          omega
  else
    let keep := List.range base.length ++ [base.length + 1]
    let sEr : ResSpaceStep n := .erase keep
    have hkeepLt : ∀ i ∈ keep, i < cfg2.length := by
      intro i hi
      simp only [cfg2, base1, List.length_append, List.length_cons, List.length_nil]
      rcases List.mem_append.mp hi with h1 | h2
      · have := List.mem_range.mp h1; omega
      · simp only [List.mem_singleton] at h2; omega
    have hsEr : sEr.isValid cnf cfg2 = true := by
      simp only [sEr, ResSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      exact ⟨nodup_range_snoc base.length (base.length + 1) (by omega), hkeepLt⟩
    have hErRun : sEr.next cfg2 = base ++ [cF] := by
      dsimp only [sEr, ResSpaceStep.next, keep]
      have := bb_map_range_snoc_getD base [cT] cF [] (base.length + 1) (by simp)
      simpa [cfg2, base1, List.append_assoc] using this
    have hcFFal : PrefixFalsified n k ρ cF :=
      prefixFalsified_of_lt_eq ρF ρ (fun w hw => by
        have hne : w ≠ v := fun heq => by subst heq; dsimp [v] at hw; omega
        have hbe : (w == v) = false := beq_false_of_ne hne
        dsimp only [ρF]
        rw [hbe]
        rfl)
        (prefixFalsified_drop_var hk v rfl hRfal hpos hF_noNeg)
    refine ⟨((stepsL ++ stepsR) ++ [sEr], cF), ?_, ?_, hcFFal, ?_⟩
    · rw [resSpaceValid_append, resSpaceValid_append, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨hLval, by rw [hLrun]; exact hRval⟩, ?_⟩
      rw [resSpaceRun_append, hLrun, hRrun]
      dsimp only [resSpaceValid]
      rw [hsEr]
      rfl
    · rw [resSpaceRun_append, resSpaceRun_append, hLrun, hRrun]
      dsimp only [resSpaceRun]
      exact hErRun
    · apply resTraceClauseSpace_append_le
      · apply resTraceClauseSpace_append_le
        · exact le_trans hLsp (by omega)
        · rw [hLrun]
          have hbase1Len : base1.length = base.length + 1 := by simp [base1]
          exact le_trans hRsp (by dsimp only [base1] at hbase1Len ⊢; omega)
      · rw [resSpaceRun_append, hLrun, hRrun]
        apply resTraceClauseSpace_le
        intro x hx
        have hc2 := cfgResClauseSpace_le_length cfg2
        have hcF := cfgResClauseSpace_le_length (base ++ [cF])
        simp only [resSpaceTrace, List.mem_cons, List.not_mem_nil, or_false] at hx
        rw [hErRun] at hx
        rcases hx with hxEq | hxEq
        · rw [hxEq]
          have hc2' : cfgResClauseSpace (base ++ [cT] ++ [cF]) ≤ base.length + 2 := by
            have hq := cfgResClauseSpace_le_length (base ++ [cT] ++ [cF])
            simp only [List.length_append, List.length_singleton] at hq
            exact hq
          omega
        · rw [hxEq]
          have hcF' : cfgResClauseSpace (base ++ [cF]) ≤ base.length + 1 := by
            have := hcF; simp only [List.length_append, List.length_singleton] at this; exact this
          omega

private def resBacktrackAux {n : Nat} (cnf : CNF n) (hunsat : cnf.Unsatisfiable) :
    ∀ (m k : Nat), k + m = n → ∀ (base : List (Clause n)) (ρ : Assignment n),
      { p : List (ResSpaceStep n) × Clause n //
        resSpaceValid cnf base p.1 = true ∧
        resSpaceRun base p.1 = base ++ [p.2] ∧
        PrefixFalsified n k ρ p.2 ∧
        resTraceClauseSpace base p.1 ≤ base.length + m + 2 }
  | 0, k, hkm, base, ρ => resBTBase cnf hunsat 0 k (by omega) base ρ
  | m + 1, k, hkm, base, ρ =>
      let v : Fin n := ⟨k, by omega⟩
      let ρT : Assignment n := fun w => if w == v then true else ρ w
      let ρF : Assignment n := fun w => if w == v then false else ρ w
      let left := resBacktrackAux cnf hunsat m (k + 1) (by omega) base ρT
      let cT := left.1.2
      if hneg : ⟨v, false⟩ ∈ cT then
        let right := resBacktrackAux cnf hunsat m (k + 1) (by omega) (base ++ [cT]) ρF
        resBTCombine cnf k m (by omega) base ρ left.1.1 right.1.1 cT right.1.2
          left.2.1 left.2.2.1 left.2.2.2.1 left.2.2.2.2
          right.2.1 right.2.2.1 right.2.2.2.1 right.2.2.2.2 hneg
      else
        have hT_noPos : ⟨v, true⟩ ∉ cT := fun hmem => by
          have hs := (left.2.2.2.1 ⟨v, true⟩ hmem).2
          simp [ρT] at hs
        have hcTFal : PrefixFalsified n k ρ cT :=
          prefixFalsified_of_lt_eq ρT ρ (fun w hw => by
            have hne : w ≠ v := fun heq => by subst heq; dsimp [v] at hw; omega
            have hbe : (w == v) = false := beq_false_of_ne hne
            dsimp only [ρT]
            rw [hbe]
            rfl)
            (prefixFalsified_drop_var (by omega) v rfl left.2.2.2.1 hT_noPos hneg)
        ⟨left.1, left.2.1, left.2.2.1, hcTFal, le_trans left.2.2.2.2 (by omega)⟩

/-- **Worst-Case Linear Clause Space Upper Bound for Blackboard Resolution (choice-free):**
Every unsatisfiable `cnf : CNF n` admits a `ResSpaceProof cnf` with clause space
`resClauseSpace π ≤ n + 2`. -/
def res_worst_case_linear_clause_space {n : Nat} {cnf : CNF n}
    (hunsat : cnf.Unsatisfiable) :
    { π : ResSpaceProof cnf // resClauseSpace π ≤ n + 2 } :=
  let bt := resBacktrackAux cnf hunsat n 0 (Nat.zero_add n) [] (fun _ => false)
  have hnil : bt.1.2 = [] := by
    by_contra hne
    rcases List.exists_mem_of_ne_nil _ hne with ⟨lt, hlt⟩
    exact Nat.not_lt_zero _ (bt.2.2.2.1 lt hlt).1
  have hder : [] ∈ resSpaceRun [] bt.1.1 := by
    rw [bt.2.2.1, hnil]
    simp
  ⟨{ steps := bt.1.1, valid := bt.2.1, derives_nil := hder }, by
    dsimp only [resClauseSpace]
    simpa only [List.length_nil, Nat.zero_add] using bt.2.2.2.2⟩

/-- **Worst-Case Linear Monomial Space Upper Bound for `PCR_F` (ABRW02, FLNRT15):**
Over every field `[Field F]`, every unsatisfiable `cnf : CNF n` admits a `PCRSpaceProof F cnf`
with `pcrMonomialSpace π ≤ n + 8` (and `pcrTermSpace π ≤ n + 8`). -/
noncomputable def pcr_worst_case_linear_monomial_space (F : Type) [Field F]
    {n : Nat} {cnf : CNF n} (hunsat : cnf.Unsatisfiable) :
    { π : PCRSpaceProof F cnf // pcrMonomialSpace π ≤ n + 8 ∧ pcrTermSpace π ≤ n + 8 } :=
  let r := res_worst_case_linear_clause_space hunsat
  let p := pcr_simulates_res_preserving_space F r.1
  ⟨p.1,
    le_trans p.2.1 (Nat.add_le_add_right r.2 6),
    le_trans p.2.2 (Nat.add_le_add_right r.2 6)⟩

end PNP.BlackboardSpaceSimulations

