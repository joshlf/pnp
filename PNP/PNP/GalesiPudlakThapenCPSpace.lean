/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BlackboardProofSpaceCore
import PNP.PudlakCuttingPlanesLowerBound
import PNP.MonotoneKWAndRazborovBarrier

/-!
# Galesi–Pudlák–Thapen Cutting Planes Constant Space & Length–Space Tradeoffs

This module formalizes the Cutting Planes space complexity theorems of Galesi, Pudlák, and Thapen
(*CCC 2015* / *Theory of Computing* 13(19):1–27, 2017):

1. **Universal Constant `≤ 5` Line-Space Completeness (`cp_constant_five_line_space_completeness`,
   GPT15/17 Theorem 5 — 100% choice-free `[propext, Quot.sound]`):**
   Every unsatisfiable CNF formula `cnf : CNF n` admits a constructive `CPSpaceProof cnf`
   blackboard refutation of line space `cpLineSpace π ≤ 5`. The proof sweeps `a = 0, ..., 2^n - 1`
   maintaining a single prefix inequality `T_a : ∑_{i < n} 2^i x_i ≥ a` using the exponentially
   weighted literal-extraction trick (Claim 1), variable-deletion inequalities `L_a^k` (Claim 3),
   and binary-increment reconstruction `T_{a+1}` (Claim 2).

2. **Simultaneous Polynomial Length, `O(log n)` Line Space & Small Coefficients for `PHP_n`
   (`cp_php_poly_length_log_space`):**
   Every pigeonhole formula `phpCNF n` admits a constructive `CPSpaceProof` of step count
   `≤ 12 * (n + 1) ^ 3 + 20`, line space `≤ 4 ≤ Nat.log 2 (n + 1) + 4`, and trace coefficient
   magnitudes bounded by `n + 1`.

3. **Unconditional Exponential Length Blowup at Constant Line Space
   (`cp_const_space_requires_exp_length_on_pudlak`):**
   Combining `cp_constant_five_line_space_completeness`, `cpSpace_to_cpProof`, and Pudlák's
   monotone real-circuit interpolation lower bound (`cutting_planes_clique_coloring_exp_lower_bound`),
   `cliqueColoringSplitCNF n (t^2 + 1)` admits a `CPSpaceProof` of line space `≤ 5`, yet every
   refutation (including the constant-space one) requires `2 ^ Ω(n^(1/8))` steps.

## Prior-Art Attribution

Propositional Resolution space and width-space theorems were formalized in `cslib-frontier`
(`CslibFrontier/Logics/Propositional/Resolution/{Space,SpaceWidth,TreeLikeSpace}.lean`). Our
developments formalize Cutting Planes inequality line space and length–space tradeoffs in
`PNP.BlackboardProofSpaceCore` and are disjoint in scope.

## References

- Nicola Galesi, Pavel Pudlák, and Neil Thapen (2017), *The space complexity of cutting planes
  refutations*, Theory of Computing 13(19), 1–27 (preliminary version in *CCC 2015*).
- Pavel Pudlák (1997), *Lower bounds for resolution and cutting plane proofs and monotone
  computations*, J. Symbolic Logic 62(3), 981–998.
- William Cook, Collette R. Coullard, and György Turán (1987), *On the complexity of cutting-plane
  proofs*, Discrete Applied Mathematics 18(1), 25–38.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace PNP.GalesiPudlakThapenCPSpace

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_mul_left)
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.PudlakCuttingPlanesLowerBound
open PNP.MonotoneKWAndRazborovBarrier
open PNP.BlackboardProofSpaceCore

/-! ## Section 1: Choice-Free List, Arithmetic & Blackboard Combinators (`≤ 5` Lines) -/

private theorem cf_getD_append_self {α : Type*} (xs : List α) (x : α) (extra : List α) (d : α) :
    ((xs ++ [x]) ++ extra).getD xs.length d = x := by
  simp only [List.getD_eq_getElem?_getD, List.append_assoc, List.singleton_append,
    List.getElem?_append_right (Nat.le_refl xs.length), Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

private theorem cf_getD_append_left {α : Type*} (xs ys : List α) {i : Nat}
    (hi : i < xs.length) (d : α) :
    (xs ++ ys).getD i d = xs.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem cf_getD_eq_getElem {α : Type*} (xs : List α) {i : Nat}
    (hi : i < xs.length) (d : α) :
    xs.getD i d = xs[i]'hi := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem cf_fin_beq_true {n : Nat} {a b : Fin n} (h : a = b) : (a == b) = true := by
  subst h
  exact decide_eq_true rfl

private theorem cf_fin_beq_false {n : Nat} {a b : Fin n} (h : a ≠ b) : (a == b) = false :=
  decide_eq_false h

private theorem cf_natCast_ne_zero {d : Nat} (hd : 0 < d) : (d : Int) ≠ 0 :=
  fun h => Nat.ne_of_gt hd (Int.ofNat.inj h)

private theorem cf_nodup_range : ∀ k : Nat, (List.range k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
      rw [List.range_succ, List.nodup_append]
      exact ⟨cf_nodup_range k, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
        fun a ha b hb _ => by
          rw [List.mem_singleton] at hb
          rw [List.mem_range] at ha
          omega⟩

private theorem cf_nodup_range_snoc (k i : Nat) (hik : k ≤ i) :
    (List.range k ++ [i]).Nodup := by
  rw [List.nodup_append]
  exact ⟨cf_nodup_range k, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
    fun x hx y hy _ => by
      rw [List.mem_singleton] at hy
      rw [List.mem_range] at hx
      omega⟩

private theorem cf_nodup_range_two (k i j : Nat) (hki : k ≤ i) (hij : i < j) :
    (List.range k ++ [i, j]).Nodup := by
  rw [List.nodup_append]
  have h2 : ([i, j] : List Nat).Nodup :=
    List.nodup_cons.mpr ⟨fun h => by simp only [List.mem_singleton] at h; omega,
      List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
  refine ⟨cf_nodup_range k, h2, fun x hx y hy _ => ?_⟩
  rw [List.mem_range] at hx
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl <;> omega

private theorem cf_mem_split {α : Type*} {x : α} :
    ∀ {ys : List α}, x ∈ ys → ∃ ys₁ ys₂, ys = ys₁ ++ x :: ys₂
  | [], h => by cases h
  | y :: ys, h => by
      rcases List.mem_cons.mp h with rfl | hrest
      · exact ⟨[], ys, rfl⟩
      · obtain ⟨ys₁, ys₂, hEq⟩ := cf_mem_split hrest
        exact ⟨y :: ys₁, ys₂, congrArg (y :: ·) hEq⟩

private theorem cf_nodup_len_le_of_subset {α : Type} {xs ys : List α}
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hxNot, hndXs⟩
      obtain ⟨ys₁, ys₂, rfl⟩ := cf_mem_split (hsub x List.mem_cons_self)
      have hsub' : ∀ z ∈ xs, z ∈ ys₁ ++ ys₂ := by
        intro z hz
        have hne : z ≠ x := fun heq => hxNot (heq ▸ hz)
        have hmem := hsub z (List.mem_cons_of_mem x hz)
        rcases List.mem_append.mp hmem with h1 | h2
        · exact List.mem_append_left _ h1
        · rcases List.mem_cons.mp h2 with heq | h2'
          · exact False.elim (hne heq)
          · exact List.mem_append_right _ h2'
      have hle := ih hndXs hsub'
      simp only [List.length_cons, List.length_append] at hle ⊢
      omega

private theorem cf_mem_dedup {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    x ∈ PNP.DAGResolutionWidthSize.dedupLits xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [PNP.DAGResolutionWidthSize.dedupLits]
  | cons y ys ih =>
      dsimp only [PNP.DAGResolutionWidthSize.dedupLits]
      by_cases hm : PNP.DAGResolutionWidthSize.memBool y ys = true
      · simp only [hm, ↓reduceIte]
        have hy : y ∈ ys := by
          dsimp only [PNP.DAGResolutionWidthSize.memBool] at hm
          rcases List.any_eq_true.mp hm with ⟨z, hz, hzq⟩
          rw [decide_eq_true_eq] at hzq
          exact hzq ▸ hz
        rw [ih, List.mem_cons]
        exact ⟨fun h => Or.inr h, fun h => h.elim (fun hEq => hEq ▸ hy) id⟩
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

private theorem cf_nodup_dedup {α : Type} [DecidableEq α] (xs : List α) :
    (PNP.DAGResolutionWidthSize.dedupLits xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons y ys ih =>
      dsimp only [PNP.DAGResolutionWidthSize.dedupLits]
      by_cases hm : PNP.DAGResolutionWidthSize.memBool y ys = true
      · simp only [hm, ↓reduceIte]; exact ih
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
        refine ⟨fun hy => ?_, ih⟩
        rw [cf_mem_dedup] at hy
        dsimp only [PNP.DAGResolutionWidthSize.memBool] at hm
        exact hm (List.any_eq_true.mpr ⟨y, hy, decide_eq_true rfl⟩)

private theorem cf_distinctCount_append_le {n : Nat} (xs : List (CPLineq n)) (a : CPLineq n) :
    distinctCount (xs ++ [a]) ≤ distinctCount xs + 1 := by
  dsimp only [distinctCount]
  have hsub : ∀ x ∈ PNP.DAGResolutionWidthSize.dedupLits (xs ++ [a]),
      x ∈ a :: PNP.DAGResolutionWidthSize.dedupLits xs := by
    intro x hx
    rw [cf_mem_dedup, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx1 | rfl
    · exact List.mem_cons_of_mem a (cf_mem_dedup.mpr hx1)
    · exact List.mem_cons_self
  exact cf_nodup_len_le_of_subset (cf_nodup_dedup _) hsub

private theorem cf_map_range_snoc_getD {α : Type*} (base extra : List α) (x d : α)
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
    · simp only [g, List.length_map, List.length_range]
    · intro k h1 h2
      have hk : k < base.length := h2
      have hk1 : k < (base ++ extra).length := by
        rw [List.length_append]
        exact Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)
      have hge1 : g[k]'h1 = f k := by
        dsimp only [g]
        rw [List.getElem_map, List.getElem_range]
      rw [hge1]
      dsimp only [f]
      rw [cf_getD_append_left (base ++ extra) [x] hk1 d,
        cf_getD_append_left base extra hk d, cf_getD_eq_getElem base hk d]
  · congr 1
    dsimp only [f]
    rw [hidx, ← List.length_append (as := base) (bs := extra)]
    simpa only [List.append_nil] using cf_getD_append_self (base ++ extra) x [] d

private theorem cf_map_range_two_acc_getD {α : Type*} (base : List α) (x y z d : α) :
    ((List.range base.length ++ [base.length, base.length + 2]).map
      fun i => ((base ++ [x, y]) ++ [z]).getD i d) = base ++ [x, z] := by
  let big := (base ++ [x, y]) ++ [z]
  let f : Nat → α := fun i => big.getD i d
  let g : List α := (List.range base.length).map f
  change (List.range base.length ++ [base.length, base.length + 2]).map f = base ++ [x, z]
  rw [List.map_append, List.map_cons, List.map_cons, List.map_nil]
  change g ++ [f base.length, f (base.length + 2)] = base ++ [x, z]
  congr 1
  · apply List.ext_getElem
    · simp only [g, List.length_map, List.length_range]
    · intro k h1 h2
      have hk : k < base.length := h2
      have hge1 : g[k]'h1 = f k := by
        dsimp only [g]
        rw [List.getElem_map, List.getElem_range]
      rw [hge1]
      dsimp only [f, big]
      have hk1 : k < (base ++ [x, y]).length := by
        rw [List.length_append]; omega
      rw [cf_getD_append_left (base ++ [x, y]) [z] hk1 d,
        cf_getD_append_left base [x, y] hk d, cf_getD_eq_getElem base hk d]
  · congr 1
    · dsimp only [f, big]
      have hlen1 : base.length < (base ++ [x, y]).length := by
        rw [List.length_append, List.length_cons, List.length_cons, List.length_nil]
        omega
      rw [cf_getD_append_left (base ++ [x, y]) [z] hlen1 d]
      have hself := cf_getD_append_self base x [y] d
      rw [List.append_assoc, List.singleton_append] at hself
      exact hself
    · congr 1
      dsimp only [f, big]
      have hlen : (base ++ [x, y]).length = base.length + 2 := by
        rw [List.length_append, List.length_cons, List.length_cons, List.length_nil]
      rw [← hlen]
      have h := cf_getD_append_self (base ++ [x, y]) z [] d
      rw [List.append_nil] at h
      exact h

private theorem cf_ceilDiv_pos_one {b : Int} {d : Nat} (hd : 0 < d) (hb1 : 1 ≤ b) (hbd : b ≤ d) :
    ceilDiv b d = 1 := by
  dsimp only [ceilDiv]
  have hd0 : (0 : Int) < (d : Int) := Int.ofNat_lt.mpr hd
  have hdnz : (d : Int) ≠ 0 := cf_natCast_ne_zero hd
  have hdiv := Int.mul_ediv_add_emod (-b) (d : Int)
  have hmod0 : 0 ≤ (-b) % (d : Int) := Int.emod_nonneg _ hdnz
  have hmod_lt : (-b) % (d : Int) < (d : Int) := Int.emod_lt_of_pos _ hd0
  set q := (-b) / (d : Int)
  have hqLe : q ≤ -1 := by
    if hq : q ≤ -1 then exact hq
    else
      have hq0 : 0 ≤ q := by omega
      have hmul : 0 ≤ (d : Int) * q := Int.mul_nonneg (Int.le_of_lt hd0) hq0
      omega
  have hqGe : -1 ≤ q := by
    if hq : -1 ≤ q then exact hq
    else
      have hq2 : q ≤ -2 := by omega
      have hmul : (d : Int) * q ≤ (d : Int) * (-2) :=
        Int.mul_le_mul_of_nonneg_left hq2 (Int.le_of_lt hd0)
      omega
  omega

private theorem cf_ceilDiv_neg_one_of_range {d k : Nat} (hd : 0 < d) (hk : k < d) :
    ceilDiv (-(d : Int) - (k : Int)) d = -1 := by
  dsimp only [ceilDiv]
  have hd0 : (0 : Int) < (d : Int) := Int.ofNat_lt.mpr hd
  have hdnz : (d : Int) ≠ 0 := cf_natCast_ne_zero hd
  have hdiv := Int.mul_ediv_add_emod (d + k : Int) (d : Int)
  have hmod0 : 0 ≤ (d + k : Int) % (d : Int) := Int.emod_nonneg _ hdnz
  have hmod_lt : (d + k : Int) % (d : Int) < (d : Int) := Int.emod_lt_of_pos _ hd0
  have hneg : -(-(d : Int) - (k : Int)) = (d + k : Int) := by omega
  rw [hneg]
  set q := (d + k : Int) / (d : Int)
  have hqGe : 1 ≤ q := by
    if hq : 1 ≤ q then exact hq
    else
      have hq0 : q ≤ 0 := by omega
      have hmul : (d : Int) * q ≤ (d : Int) * 0 :=
        Int.mul_le_mul_of_nonneg_left hq0 (Int.le_of_lt hd0)
      omega
  have hqLe : q ≤ 1 := by
    if hq : q ≤ 1 then exact hq
    else
      have hq2 : 2 ≤ q := by omega
      have hmul : (d : Int) * 2 ≤ (d : Int) * q :=
        Int.mul_le_mul_of_nonneg_left hq2 (Int.le_of_lt hd0)
      omega
  omega

private theorem cf_intSum_finRange_succ :
    ∀ (n : Nat) (f : Fin (n + 1) → Int),
      intSum (List.finRange (n + 1)) f =
        intSum (List.finRange n) (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩
  | 0, f => by
      have h0 : List.finRange 1 = [⟨0, Nat.zero_lt_one⟩] := rfl
      rw [h0, List.finRange_zero, intSum_cons, intSum_nil, intSum_nil]
      omega
  | n + 1, f => by
      conv_lhs => rw [List.finRange_succ, intSum_cons, intSum_map]
      have ih1 := cf_intSum_finRange_succ n (fun i => f i.succ)
      conv_rhs => rw [List.finRange_succ, intSum_cons, intSum_map]
      have hcongr : intSum (List.finRange n) (fun i => f i.castSucc.succ) =
          intSum (List.finRange n) (fun i => f i.succ.castSucc) :=
        intSum_congr fun _ _ => rfl
      rw [ih1, ← hcongr]
      have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).succ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ :=
        rfl
      have hzero : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
      rw [hlast, hzero]
      omega

/-- Single-literal `CPLineq` inequality: `x_v ≥ 0` if `lt.sign`, or `1 - x_v ≥ 0` if `!lt.sign`. -/
def cpLitIneq {n : Nat} (lt : Lit n) : CPLineq n :=
  ⟨fun w => if w == lt.var then (if lt.sign then 1 else -1) else 0, if lt.sign then 0 else -1⟩

/-- Blackboard step emitting `cpLitIneq lt`. -/
def cpLitStep {n : Nat} (lt : Lit n) : CPSpaceStep n :=
  if lt.sign then .axiomNonneg lt.var else .axiomUpper lt.var

/-- `cpLitStep lt` is always valid and appends `[cpLitIneq lt]`. -/
theorem cpLitStep_spec {n : Nat} (cnf : CNF n) (cfg : List (CPLineq n)) (lt : Lit n) :
    (cpLitStep lt).isValid cnf cfg = true ∧ (cpLitStep lt).next cfg = cfg ++ [cpLitIneq lt] := by
  cases hsgn : lt.sign
  · simp only [cpLitStep, hsgn, Bool.false_eq_true, ↓reduceIte, CPSpaceStep.isValid,
      CPSpaceStep.next, cpLitIneq, and_self]
  · simp only [cpLitStep, hsgn, ↓reduceIte, CPSpaceStep.isValid,
      CPSpaceStep.next, cpLitIneq, and_self]

/-- Add `k * cpLitIneq lt` (`k : Nat`) into `acc` at slot `base.length` of `base ++ [acc]`,
keeping `base` intact with peak line space `≤ distinctCount base + 3` (100% choice-free). -/
def cpAddTermKeep {n : Nat} (cnf : CNF n) (base : List (CPLineq n))
    (acc : CPLineq n) (k : Nat) (lt : Lit n) :
    { steps : List (CPSpaceStep n) //
      cpSpaceValid cnf (base ++ [acc]) steps = true ∧
      cpSpaceRun (base ++ [acc]) steps = base ++ [acc.add ((cpLitIneq lt).scale k)] ∧
      cpTraceLineSpace (base ++ [acc]) steps ≤ distinctCount base + 3 } := by
  cases k with
  | zero =>
      have hzero : acc.add ((cpLitIneq lt).scale 0) = acc := by
        dsimp only [CPLineq.add, CPLineq.scale]
        congr 1
        · funext w; simp
        · simp
      refine ⟨[], rfl, ?_, ?_⟩
      · rw [hzero]; rfl
      · apply cpTraceLineSpace_le
        intro m hm
        simp only [cpSpaceTrace, List.mem_singleton] at hm
        subst hm
        exact le_trans (cf_distinctCount_append_le base acc) (by omega)
  | succ k' =>
      let k := k' + 1
      let ltIneq := cpLitIneq lt
      let kLit := ltIneq.scale k
      let acc' := acc.add kLit
      let s1 := cpLitStep lt
      have hs1 := cpLitStep_spec cnf (base ++ [acc]) lt
      let cfg1 := (base ++ [acc]) ++ [ltIneq]
      have hcfg1 : s1.next (base ++ [acc]) = cfg1 := hs1.2
      let s2 : CPSpaceStep n := .scale k (base.length + 1)
      have hs2 : s2.isValid cnf cfg1 = true := by
        simp only [s2, CPSpaceStep.isValid, decide_eq_true_eq, cfg1,
          List.length_append, List.length_singleton]
        omega
      let cfg2 := cfg1 ++ [kLit]
      have hcfg2 : s2.next cfg1 = cfg2 := by
        dsimp only [s2, CPSpaceStep.next, cfg2, cfg1, kLit]
        have hlen : (base ++ [acc]).length = base.length + 1 := by simp
        rw [← hlen]
        have hget : ((base ++ [acc]) ++ [ltIneq]).getD (base ++ [acc]).length (.zero n) = ltIneq := by
          simpa only [List.append_nil] using cf_getD_append_self (base ++ [acc]) ltIneq [] (.zero n)
        rw [hget]
      let keep1 := List.range base.length ++ [base.length, base.length + 2]
      let s3 : CPSpaceStep n := .erase keep1
      have hkeep1Lt : ∀ i ∈ keep1, i < cfg2.length := by
        intro i hi
        simp only [cfg2, cfg1, List.length_append, List.length_singleton]
        rcases List.mem_append.mp hi with h1 | h2
        · rw [List.mem_range] at h1; omega
        · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl <;> omega
      have hs3 : s3.isValid cnf cfg2 = true := by
        simp only [s3, CPSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        exact ⟨cf_nodup_range_two base.length base.length (base.length + 2) (le_refl _) (by omega),
          hkeep1Lt⟩
      let cfg3 := (base ++ [acc]) ++ [kLit]
      have hcfg3 : s3.next cfg2 = cfg3 := by
        dsimp only [s3, CPSpaceStep.next, keep1, cfg3, cfg2, cfg1]
        simpa only [List.append_assoc, List.singleton_append] using
          cf_map_range_two_acc_getD base acc ltIneq kLit (.zero n)
      let s4 : CPSpaceStep n := .add base.length (base.length + 1)
      have hs4 : s4.isValid cnf cfg3 = true := by
        dsimp only [s4, CPSpaceStep.isValid, cfg3]
        rw [List.length_append, List.length_singleton, List.length_append, List.length_singleton]
        exact Bool.and_eq_true _ _ |>.mpr
          ⟨decide_eq_true (Nat.lt_succ_of_lt (Nat.lt_succ_self _)),
            decide_eq_true (Nat.lt_succ_self _)⟩
      let cfg4 := cfg3 ++ [acc']
      have hcfg4 : s4.next cfg3 = cfg4 := by
        dsimp only [s4, CPSpaceStep.next, cfg4, cfg3, acc']
        have hg1 : ((base ++ [acc]) ++ [kLit]).getD base.length (.zero n) = acc := by
          simpa only [List.append_assoc, List.singleton_append] using
            cf_getD_append_self base acc [kLit] (.zero n)
        have hg2 : ((base ++ [acc]) ++ [kLit]).getD (base.length + 1) (.zero n) = kLit := by
          have hlen : (base ++ [acc]).length = base.length + 1 := by simp
          rw [← hlen]
          simpa only [List.append_nil] using
            cf_getD_append_self (base ++ [acc]) kLit [] (.zero n)
        rw [hg1, hg2]
      let keep2 := List.range base.length ++ [base.length + 2]
      let s5 : CPSpaceStep n := .erase keep2
      have hkeep2Lt : ∀ i ∈ keep2, i < cfg4.length := by
        intro i hi
        simp only [cfg4, cfg3, List.length_append, List.length_singleton]
        rcases List.mem_append.mp hi with h1 | h2
        · rw [List.mem_range] at h1; omega
        · simp only [List.mem_singleton] at h2; omega
      have hs5 : s5.isValid cnf cfg4 = true := by
        simp only [s5, CPSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        exact ⟨cf_nodup_range_snoc base.length (base.length + 2) (by omega), hkeep2Lt⟩
      have hcfg5 : s5.next cfg4 = base ++ [acc'] := by
        dsimp only [s5, CPSpaceStep.next, keep2, cfg4, cfg3]
        have := cf_map_range_snoc_getD base [acc, kLit] acc' (.zero n) (base.length + 2) (by simp)
        simpa only [List.append_assoc, List.singleton_append] using this
      refine ⟨[s1, s2, s3, s4, s5], ?_, ?_, ?_⟩
      · dsimp only [cpSpaceValid]
        rw [hs1.1, hcfg1, hs2, hcfg2, hs3, hcfg3, hs4, hcfg4, hs5]
        rfl
      · dsimp only [cpSpaceRun]
        rw [hcfg1, hcfg2, hcfg3, hcfg4, hcfg5]
      · apply cpTraceLineSpace_le
        intro m hm
        have h1 := cf_distinctCount_append_le base acc
        have h2 := cf_distinctCount_append_le (base ++ [acc]) ltIneq
        have h3 := cf_distinctCount_append_le cfg1 kLit
        have h4 := cf_distinctCount_append_le (base ++ [acc]) kLit
        have h5 := cf_distinctCount_append_le cfg3 acc'
        have h6 := cf_distinctCount_append_le base acc'
        dsimp only [cpSpaceTrace] at hm
        rw [hcfg1, hcfg2, hcfg3, hcfg4, hcfg5] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
        · omega
        · exact le_trans h2 (by omega)
        · exact le_trans h3 (by change distinctCount cfg1 ≤ _ at h2; omega)
        · exact le_trans h4 (by omega)
        · exact le_trans h5 (by change distinctCount cfg3 ≤ _ at h4; omega)
        · omega

/-- Fold a list of `(k, lt)` weighted literals into slot `base.length` of `base ++ [acc]`,
keeping `base` intact and peak line space `≤ distinctCount base + 3` (100% choice-free). -/
def cpFoldWeightedLits {n : Nat} (cnf : CNF n) (base : List (CPLineq n)) :
    (terms : List (Nat × Lit n)) → (acc : CPLineq n) →
      { steps : List (CPSpaceStep n) //
        cpSpaceValid cnf (base ++ [acc]) steps = true ∧
        cpSpaceRun (base ++ [acc]) steps =
          base ++ [terms.foldl (fun cur p => cur.add ((cpLitIneq p.2).scale p.1)) acc] ∧
        cpTraceLineSpace (base ++ [acc]) steps ≤ distinctCount base + 3 }
  | [], acc =>
      ⟨[], rfl, rfl, by
        apply cpTraceLineSpace_le
        intro m hm
        simp only [cpSpaceTrace, List.mem_singleton] at hm
        subst hm
        exact le_trans (cf_distinctCount_append_le base acc) (by omega)⟩
  | (k, lt) :: ts, acc =>
      let head := cpAddTermKeep cnf base acc k lt
      let acc1 := acc.add ((cpLitIneq lt).scale k)
      let tail := cpFoldWeightedLits cnf base ts acc1
      ⟨head.1 ++ tail.1,
        by
          rw [cpSpaceValid_append, Bool.and_eq_true]
          exact ⟨head.2.1, by rw [head.2.2.1]; exact tail.2.1⟩,
        by
          rw [cpSpaceRun_append, head.2.2.1]
          exact tail.2.2.1,
        cpTraceLineSpace_append_le _ head.1 tail.1 head.2.2.2
          (by rw [head.2.2.1]; exact tail.2.2.2)⟩

/-- Divide slot `base.length` of `base ++ [acc]` by `d > 0` and erase the un-divided copy,
keeping `base` intact with peak line space `≤ distinctCount base + 2` (100% choice-free). -/
def cpDivKeep {n : Nat} (cnf : CNF n) (base : List (CPLineq n))
    (acc target : CPLineq n) (d : Nat) (hd : 0 < d)
    (hdiv : ∀ v ∈ List.finRange n, acc.coeffs v % (d : Int) = 0)
    (htarg : acc.div d = target) :
    { steps : List (CPSpaceStep n) //
      cpSpaceValid cnf (base ++ [acc]) steps = true ∧
      cpSpaceRun (base ++ [acc]) steps = base ++ [target] ∧
      cpTraceLineSpace (base ++ [acc]) steps ≤ distinctCount base + 2 } := by
  let cfg := base ++ [acc]
  let s1 : CPSpaceStep n := .div d base.length
  have hs1 : s1.isValid cnf cfg = true := by
    simp only [s1, CPSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      beq_iff_eq, cfg, List.length_append, List.length_singleton]
    refine ⟨⟨by omega, hd⟩, fun v hv => ?_⟩
    have hget : (base ++ [acc]).getD base.length (.zero n) = acc := by
      simpa only [List.append_nil] using cf_getD_append_self base acc [] (.zero n)
    rw [hget]
    exact hdiv v hv
  let cfg1 := cfg ++ [target]
  have hcfg1 : s1.next cfg = cfg1 := by
    dsimp only [s1, CPSpaceStep.next, cfg1, cfg]
    have hget : (base ++ [acc]).getD base.length (.zero n) = acc := by
      simpa only [List.append_nil] using cf_getD_append_self base acc [] (.zero n)
    rw [hget, htarg]
  let keep := List.range base.length ++ [base.length + 1]
  let s2 : CPSpaceStep n := .erase keep
  have hs2 : s2.isValid cnf cfg1 = true := by
    simp only [s2, CPSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨cf_nodup_range_snoc base.length (base.length + 1) (by omega), fun i hi => ?_⟩
    simp only [cfg1, cfg, List.length_append, List.length_singleton]
    rcases List.mem_append.mp hi with h1 | h2
    · rw [List.mem_range] at h1; omega
    · simp only [List.mem_singleton] at h2; omega
  have hcfg2 : s2.next cfg1 = base ++ [target] := by
    dsimp only [s2, CPSpaceStep.next, keep]
    have := cf_map_range_snoc_getD base [acc] target (.zero n) (base.length + 1) (by simp)
    simpa only [cfg1, cfg, List.append_assoc] using this
  refine ⟨[s1, s2], ?_, ?_, ?_⟩
  · dsimp only [cpSpaceValid]
    rw [hs1, hcfg1, hs2]
    rfl
  · dsimp only [cpSpaceRun]
    rw [hcfg1, hcfg2]
  · apply cpTraceLineSpace_le
    intro m hm
    have h1 := cf_distinctCount_append_le base acc
    have h1' : distinctCount cfg ≤ distinctCount base + 1 := h1
    have h2 := cf_distinctCount_append_le cfg target
    have h3 := cf_distinctCount_append_le base target
    dsimp only [cpSpaceTrace] at hm
    rw [hcfg1, hcfg2] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · omega
    · exact le_trans h2 (by omega)
    · omega

/-- Scale slot `base.length` of `base ++ [acc]` by `k : Nat` and erase the old copy,
keeping `base` intact with peak line space `≤ distinctCount base + 2` (100% choice-free). -/
def cpScaleKeep {n : Nat} (cnf : CNF n) (base : List (CPLineq n))
    (acc : CPLineq n) (k : Nat) :
    { steps : List (CPSpaceStep n) //
      cpSpaceValid cnf (base ++ [acc]) steps = true ∧
      cpSpaceRun (base ++ [acc]) steps = base ++ [acc.scale k] ∧
      cpTraceLineSpace (base ++ [acc]) steps ≤ distinctCount base + 2 } := by
  let cfg := base ++ [acc]
  let target := acc.scale k
  let s1 : CPSpaceStep n := .scale k base.length
  have hs1 : s1.isValid cnf cfg = true := by
    simp only [s1, CPSpaceStep.isValid, decide_eq_true_eq, cfg,
      List.length_append, List.length_singleton]
    omega
  let cfg1 := cfg ++ [target]
  have hcfg1 : s1.next cfg = cfg1 := by
    dsimp only [s1, CPSpaceStep.next, cfg1, cfg, target]
    have hget : (base ++ [acc]).getD base.length (.zero n) = acc := by
      simpa only [List.append_nil] using cf_getD_append_self base acc [] (.zero n)
    rw [hget]
  let keep := List.range base.length ++ [base.length + 1]
  let s2 : CPSpaceStep n := .erase keep
  have hs2 : s2.isValid cnf cfg1 = true := by
    simp only [s2, CPSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨cf_nodup_range_snoc base.length (base.length + 1) (by omega), fun i hi => ?_⟩
    simp only [cfg1, cfg, List.length_append, List.length_singleton]
    rcases List.mem_append.mp hi with h1 | h2
    · rw [List.mem_range] at h1; omega
    · simp only [List.mem_singleton] at h2; omega
  have hcfg2 : s2.next cfg1 = base ++ [target] := by
    dsimp only [s2, CPSpaceStep.next, keep]
    have := cf_map_range_snoc_getD base [acc] target (.zero n) (base.length + 1) (by simp)
    simpa only [cfg1, cfg, List.append_assoc] using this
  refine ⟨[s1, s2], ?_, ?_, ?_⟩
  · dsimp only [cpSpaceValid]; rw [hs1, hcfg1, hs2]; rfl
  · dsimp only [cpSpaceRun]; rw [hcfg1, hcfg2]
  · apply cpTraceLineSpace_le
    intro m hm
    have h1 := cf_distinctCount_append_le base acc
    have h1' : distinctCount cfg ≤ distinctCount base + 1 := h1
    have h2 := cf_distinctCount_append_le cfg target
    have h3 := cf_distinctCount_append_le base target
    dsimp only [cpSpaceTrace] at hm
    rw [hcfg1, hcfg2] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · omega
    · exact le_trans h2 (by omega)
    · omega

/-- Add `base[slot]` (`slot < base.length`) into slot `base.length` of `base ++ [acc]`,
keeping `base` intact with peak line space `≤ distinctCount base + 2` (100% choice-free). -/
def cpAddSlotInto {n : Nat} (cnf : CNF n) (base : List (CPLineq n))
    (slot : Nat) (hslot : slot < base.length) (acc : CPLineq n) :
    { steps : List (CPSpaceStep n) //
      cpSpaceValid cnf (base ++ [acc]) steps = true ∧
      cpSpaceRun (base ++ [acc]) steps = base ++ [acc.add (base[slot]'hslot)] ∧
      cpTraceLineSpace (base ++ [acc]) steps ≤ distinctCount base + 2 } := by
  let cfg := base ++ [acc]
  let prem := base[slot]'hslot
  let target := acc.add prem
  let s1 : CPSpaceStep n := .add base.length slot
  have hs1 : s1.isValid cnf cfg = true := by
    dsimp only [s1, CPSpaceStep.isValid, cfg]
    rw [List.length_append, List.length_singleton]
    exact Bool.and_eq_true _ _ |>.mpr
      ⟨decide_eq_true (Nat.lt_succ_self _),
        decide_eq_true (Nat.lt_trans hslot (Nat.lt_succ_self _))⟩
  let cfg1 := cfg ++ [target]
  have hcfg1 : s1.next cfg = cfg1 := by
    dsimp only [s1, CPSpaceStep.next, cfg1, cfg, target, prem]
    have hg1 : (base ++ [acc]).getD base.length (.zero n) = acc := by
      simpa only [List.append_nil] using cf_getD_append_self base acc [] (.zero n)
    have hg2 : (base ++ [acc]).getD slot (.zero n) = base[slot]'hslot := by
      rw [cf_getD_append_left base [acc] hslot (.zero n), cf_getD_eq_getElem base hslot (.zero n)]
    rw [hg1, hg2]
  let keep := List.range base.length ++ [base.length + 1]
  let s2 : CPSpaceStep n := .erase keep
  have hs2 : s2.isValid cnf cfg1 = true := by
    simp only [s2, CPSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨cf_nodup_range_snoc base.length (base.length + 1) (by omega), fun i hi => ?_⟩
    simp only [cfg1, cfg, List.length_append, List.length_singleton]
    rcases List.mem_append.mp hi with h1 | h2
    · rw [List.mem_range] at h1; omega
    · simp only [List.mem_singleton] at h2; omega
  have hcfg2 : s2.next cfg1 = base ++ [target] := by
    dsimp only [s2, CPSpaceStep.next, keep]
    have := cf_map_range_snoc_getD base [acc] target (.zero n) (base.length + 1) (by simp)
    simpa only [cfg1, cfg, List.append_assoc] using this
  refine ⟨[s1, s2], ?_, ?_, ?_⟩
  · dsimp only [cpSpaceValid]; rw [hs1, hcfg1, hs2]; rfl
  · dsimp only [cpSpaceRun]; rw [hcfg1, hcfg2]
  · apply cpTraceLineSpace_le
    intro m hm
    have h1 := cf_distinctCount_append_le base acc
    have h1' : distinctCount cfg ≤ distinctCount base + 1 := h1
    have h2 := cf_distinctCount_append_le cfg target
    have h3 := cf_distinctCount_append_le base target
    dsimp only [cpSpaceTrace] at hm
    rw [hcfg1, hcfg2] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · omega
    · exact le_trans h2 (by omega)
    · omega

/-- Copy `base[slot]` (`slot < base.length`) to `base.length` via `.scale 1 slot`, preserving
`distinctCount base` (zero extra distinct lines, 100% choice-free). -/
def cpCopySlot {n : Nat} (cnf : CNF n) (base : List (CPLineq n))
    (slot : Nat) (hslot : slot < base.length) :
    { steps : List (CPSpaceStep n) //
      cpSpaceValid cnf base steps = true ∧
      cpSpaceRun base steps = base ++ [base[slot]'hslot] ∧
      cpTraceLineSpace base steps ≤ distinctCount base } := by
  let x := base[slot]'hslot
  have hx1 : x.scale 1 = x := by
    dsimp only [CPLineq.scale]
    congr 1
    · funext w; exact Int.one_mul _
    · exact Int.one_mul _
  let s1 : CPSpaceStep n := .scale 1 slot
  have hs1 : s1.isValid cnf base = true := by
    simp only [s1, CPSpaceStep.isValid, decide_eq_true_eq]
    exact hslot
  have hrun : s1.next base = base ++ [x] := by
    dsimp only [s1, CPSpaceStep.next, x]
    rw [cf_getD_eq_getElem base hslot (.zero n), hx1]
  refine ⟨[s1], ?_, ?_, ?_⟩
  · dsimp only [cpSpaceValid]; rw [hs1]; rfl
  · dsimp only [cpSpaceRun]; exact hrun
  · apply cpTraceLineSpace_le
    intro m hm
    dsimp only [cpSpaceTrace] at hm
    rw [hrun] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact le_refl _
    · dsimp only [distinctCount]
      apply cf_nodup_len_le_of_subset (cf_nodup_dedup _)
      intro z hz
      rw [cf_mem_dedup, List.mem_append, List.mem_singleton] at hz
      rw [cf_mem_dedup]
      rcases hz with h1 | rfl
      · exact h1
      · exact List.getElem_mem hslot

/-- Add slot `2` into slot `1` of `[a, b, c]` and drop slot `2`, leaving `[a, b.add c]`
with peak line space `≤ 4` (100% choice-free). -/
def cpCombineSlots12 {n : Nat} (cnf : CNF n) (a b c : CPLineq n) :
    { steps : List (CPSpaceStep n) //
      cpSpaceValid cnf [a, b, c] steps = true ∧
      cpSpaceRun [a, b, c] steps = [a, b.add c] ∧
      cpTraceLineSpace [a, b, c] steps ≤ 4 } := by
  let cfg := [a, b, c]
  let target := b.add c
  let s1 : CPSpaceStep n := .add 1 2
  have hs1 : s1.isValid cnf cfg = true := by rfl
  have hcfg1 : s1.next cfg = [a, b, c, target] := by rfl
  let s2 : CPSpaceStep n := .erase [0, 3]
  have hs2 : s2.isValid cnf [a, b, c, target] = true := by rfl
  have hcfg2 : s2.next [a, b, c, target] = [a, target] := by rfl
  refine ⟨[s1, s2], ?_, ?_, ?_⟩
  · dsimp only [cpSpaceValid]; rw [hs1, hcfg1, hs2]; rfl
  · dsimp only [cpSpaceRun]; rw [hcfg1, hcfg2]
  · apply cpTraceLineSpace_le_of_length
    intro m hm
    dsimp only [cpSpaceTrace] at hm
    rw [hcfg1, hcfg2] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> simp

/-! ## Section 2: GPT15/17 Constant `≤ 5` Line-Space Completeness (Choice-Free) -/

private theorem fin_intSum_ite_eq {n : Nat} (v : Fin n) (f : Fin n → Int) :
    intSum (List.finRange n) (fun i => if (i == v) = true then f i else 0) = f v := by
  have hsplit : ∀ (xs : List (Fin n)), v ∈ xs → xs.Nodup →
      ∃ l₁ l₂, xs = l₁ ++ v :: l₂ ∧ (∀ u ∈ l₁, u ≠ v) ∧ (∀ u ∈ l₂, u ≠ v) := by
    intro xs hvx hxs
    induction xs with
    | nil => cases hvx
    | cons x xs ih =>
        rcases List.nodup_cons.mp hxs with ⟨hxNot, hndXs⟩
        rcases List.mem_cons.mp hvx with rfl | hrest
        · exact ⟨[], xs, rfl, fun _ h => False.elim (List.not_mem_nil h),
            fun u hu heq => hxNot (heq ▸ hu)⟩
        · obtain ⟨l₁, l₂, hEq, hl₁, hl₂⟩ := ih hrest hndXs
          refine ⟨x :: l₁, l₂, congrArg (x :: ·) hEq, fun u hu heq => ?_, hl₂⟩
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hxNot (heq ▸ hrest)
          · exact hl₁ u hu' heq
  obtain ⟨l₁, l₂, hEq, hl₁, hl₂⟩ := hsplit (List.finRange n) (List.mem_finRange v) (List.nodup_finRange n)
  have hzeroList : ∀ (ls : List (Fin n)), (∀ u ∈ ls, u ≠ v) →
      intSum ls (fun i => if (i == v) = true then f i else 0) = 0 := by
    intro ls
    induction ls with
    | nil => intro _; exact intSum_nil _
    | cons x xs ih =>
        intro hne
        rw [intSum_cons, cf_fin_beq_false (hne x List.mem_cons_self)]
        simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add]
        exact ih (fun u hu => hne u (List.mem_cons_of_mem x hu))
  rw [hEq, intSum_append, intSum_cons, hzeroList l₁ hl₁, hzeroList l₂ hl₂,
    cf_fin_beq_true rfl]
  simp only [↓reduceIte, Int.zero_add, Int.add_zero]

private theorem nat_eq_sum_testBit_pow2 (n a : Nat) (ha : a < 2 ^ n) :
    (a : Int) = intSum (List.finRange n)
      (fun i => if Nat.testBit a i.val then (2 ^ i.val : Int) else 0) := by
  induction n generalizing a with
  | zero =>
      simp only [Nat.pow_zero] at ha
      have ha0 : a = 0 := by omega
      subst ha0
      simp [List.finRange_zero, intSum_nil]
  | succ n ih =>
      have hpowPos : 0 < 2 ^ n := Nat.pow_pos (by omega)
      have hmulHa : a < 2 ^ n * 2 := by rw [← Nat.pow_succ]; exact ha
      have hdiv : a / 2 ^ n < 2 := (Nat.div_lt_iff_lt_mul hpowPos).mpr (by omega)
      have hmod : a % 2 ^ n < 2 ^ n := Nat.mod_lt a hpowPos
      have ihM := ih (a % 2 ^ n) hmod
      have hsumSplit := cf_intSum_finRange_succ n
        (fun i => if Nat.testBit a i.val then (2 ^ i.val : Int) else 0)
      have hcongr : intSum (List.finRange n)
          (fun i => if Nat.testBit a i.val then (2 ^ i.val : Int) else 0) =
          intSum (List.finRange n)
          (fun i => if Nat.testBit (a % 2 ^ n) i.val then (2 ^ i.val : Int) else 0) := by
        apply intSum_congr
        intro i _
        rw [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]
      have htop : Nat.testBit a n = decide (a / 2 ^ n = 1) := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        match hq : a / 2 ^ n with
        | 0 => simp
        | 1 => simp
        | k + 2 => exfalso; omega
      have hdivmod : (a : Int) = ((a / 2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) +
          ((a % 2 ^ n : Nat) : Int) := by
        exact_mod_cast (by rw [Nat.mul_comm]; exact (Nat.div_add_mod a (2 ^ n)).symm)
      rw [hsumSplit]
      change (a : Int) = intSum (List.finRange n)
          (fun i => if Nat.testBit a i.val then (2 ^ i.val : Int) else 0) +
        (if Nat.testBit a n then (2 ^ n : Int) else 0)
      rw [hcongr, ← ihM, htop]
      match hq : a / 2 ^ n with
      | 0 =>
          simp only [hq, Nat.cast_zero, Int.zero_mul, Int.zero_add, decide_false,
            Bool.false_eq_true, ↓reduceIte, Int.add_zero] at hdivmod ⊢
          exact hdivmod
      | 1 =>
          simp only [hq, Nat.cast_one, Int.one_mul, decide_true, ↓reduceIte] at hdivmod ⊢
          have hp : ((2 ^ n : Nat) : Int) = (2 ^ n : Int) := by push_cast; rfl
          rw [hp] at hdivmod
          omega
      | k + 2 => exfalso; omega

private theorem sum_pow2_lt (n : Nat) :
    intSum (List.finRange n) (fun i => (2 ^ i.val : Int)) = (2 ^ n : Int) - 1 := by
  induction n with
  | zero => simp [List.finRange_zero, intSum_nil]
  | succ n ih =>
      rw [cf_intSum_finRange_succ]
      change intSum (List.finRange n) (fun i => (2 ^ i.val : Int)) + (2 ^ n : Int) =
        (2 ^ (n + 1) : Int) - 1
      rw [ih, pow_succ']
      omega

private theorem foldl_cpAddTerm_spec {n : Nat} (ts : List (Nat × Lit n)) (acc : CPLineq n) :
    ts.foldl (fun cur p => cur.add ((cpLitIneq p.2).scale p.1)) acc =
      ⟨fun v => acc.coeffs v +
        intSum ts (fun p => if p.2.var == v then
          (p.1 : Int) * (if p.2.sign then 1 else -1) else 0),
       acc.rhs - intSum ts (fun p => if p.2.sign then 0 else (p.1 : Int))⟩ := by
  induction ts generalizing acc with
  | nil =>
      simp only [List.foldl_nil, intSum_nil, Int.add_zero, Int.sub_zero]
  | cons p ts ih =>
      rw [List.foldl_cons, ih]
      dsimp only [CPLineq.add, CPLineq.scale, cpLitIneq]
      congr 1
      · funext v
        rw [intSum_cons]
        if h : v = p.2.var then
          have h1 : (v == p.2.var) = true := cf_fin_beq_true h
          have h2 : (p.2.var == v) = true := cf_fin_beq_true h.symm
          simp only [h1, h2, ↓reduceIte]
          cases p.2.sign <;>
            simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_one, Int.mul_neg] <;>
            omega
        else
          have h1 : (v == p.2.var) = false := cf_fin_beq_false h
          have h2 : (p.2.var == v) = false := cf_fin_beq_false (Ne.symm h)
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
          omega
      · rw [intSum_cons]
        cases p.2.sign <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;>
          omega

private theorem falsified_clause_exists {n : Nat} {cnf : CNF n} (hunsat : cnf.Unsatisfiable)
    (ρ : Assignment n) :
    ∃ c ∈ cnf, ∀ lt ∈ c, lt = ⟨lt.var, !(ρ lt.var)⟩ := by
  have hev : cnf.eval ρ = false := hunsat ρ
  cases hf : cnf.find? (fun c => !c.eval ρ) with
  | some c =>
      have hcMem : c ∈ cnf := List.mem_of_find?_eq_some hf
      have hcFal : c.eval ρ = false := by
        have hb := List.find?_some hf
        simp only [Bool.not_eq_true'] at hb
        exact hb
      refine ⟨c, hcMem, fun lt hlt => ?_⟩
      cases hltEv : lt.eval ρ
      · dsimp only [Lit.eval] at hltEv
        rcases lt with ⟨vr, sg⟩
        cases hs : sg <;> cases ha : ρ vr <;> simp only [hs, ha] at hltEv
        · cases hltEv
        · rfl
        · rfl
        · cases hltEv
      · have hct : c.eval ρ = true := (Clause.eval_eq_true_iff c ρ).mpr ⟨lt, hlt, hltEv⟩
        rw [hct] at hcFal; cases hcFal
  | none =>
      exfalso
      have htrue : cnf.eval ρ = true := by
        rw [CNF.eval_eq_true_iff]
        intro c hc
        have hn := List.find?_eq_none.mp hf c hc
        simp only [Bool.not_eq_true'] at hn
        cases hce : c.eval ρ with
        | true => rfl
        | false => rw [hce] at hn; exact False.elim (hn rfl)
      rw [htrue] at hev; cases hev

private theorem clause_falsified_coeff_eq {n : Nat} (c : Clause n) (ρ : Assignment n)
    (hfal : ∀ lt ∈ c, lt = ⟨lt.var, !(ρ lt.var)⟩) (v : Fin n) :
    intSum c (fun lt => if lt.var == v then (if lt.sign then 1 else -1) else 0) =
      (c.count ⟨v, !(ρ v)⟩ : Int) * (if ρ v then -1 else 1) := by
  induction c with
  | nil =>
      rw [intSum_nil, List.count_nil, Int.natCast_zero, Int.zero_mul]
  | cons x xs ih =>
      have hxEq : x = ⟨x.var, !(ρ x.var)⟩ := hfal x List.mem_cons_self
      rw [intSum_cons, ih (fun lt h => hfal lt (List.mem_cons_of_mem x h)), List.count_cons]
      if hv : x.var = v then
        have hlit : x = ⟨v, !(ρ v)⟩ := by rw [hxEq, hv]
        rw [hlit, cf_fin_beq_true rfl]
        have hbeqSelf : (⟨v, !(ρ v)⟩ == (⟨v, !(ρ v)⟩ : Lit n)) = true := decide_eq_true rfl
        rw [hbeqSelf]
        simp only [↓reduceIte]
        cases hr : ρ v <;>
          simp only [hr, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            Int.natCast_add, Int.natCast_one] <;>
          omega
      else
        have hne : x ≠ ⟨v, !(ρ v)⟩ := fun heq => hv (congrArg Lit.var heq)
        have hbf : (x.var == v) = false := cf_fin_beq_false hv
        have hlitNe : (x == ⟨v, !(ρ v)⟩) = false := decide_eq_false hne
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, hlitNe, Nat.add_zero, Int.zero_add]

private theorem clause_falsified_negCount_eq {n : Nat} (c : Clause n) (ρ : Assignment n)
    (hfal : ∀ lt ∈ c, lt = ⟨lt.var, !(ρ lt.var)⟩) :
    intSum c (fun lt => if lt.sign then 0 else 1) =
      intSum (List.finRange n) (fun i => (c.count ⟨i, !(ρ i)⟩ : Int) * (if ρ i then 1 else 0)) := by
  induction c with
  | nil =>
      rw [intSum_nil]
      induction (List.finRange n) with
      | nil => exact (intSum_nil _).symm
      | cons i is ih =>
          rw [intSum_cons, List.count_nil]
          simp only [Nat.cast_zero, Int.zero_mul, Int.zero_add]
          exact ih
  | cons x xs ih =>
      have hxEq : x = ⟨x.var, !(ρ x.var)⟩ := hfal x List.mem_cons_self
      rw [intSum_cons, ih (fun lt h => hfal lt (List.mem_cons_of_mem x h))]
      have hcongr : intSum (List.finRange n)
          (fun i => ((x :: xs).count ⟨i, !(ρ i)⟩ : Int) * (if ρ i then 1 else 0)) =
          intSum (List.finRange n)
            (fun i => (xs.count ⟨i, !(ρ i)⟩ : Int) * (if ρ i then 1 else 0) +
              (if i == x.var then (if x.sign then 0 else 1) else 0)) := by
        apply intSum_congr
        intro i _
        rw [List.count_cons]
        if hi : i = x.var then
          have heq : (i == x.var) = true := cf_fin_beq_true hi
          have hlit : x = ⟨i, !(ρ i)⟩ := by rw [hxEq, hi]
          rw [heq, hlit]
          have hbeqSelf : (⟨i, !(ρ i)⟩ == (⟨i, !(ρ i)⟩ : Lit n)) = true := decide_eq_true rfl
          rw [hbeqSelf]
          simp only [↓reduceIte]
          cases hr : ρ i <;>
            simp only [hr, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
              Int.natCast_add, Int.natCast_one] <;>
            omega
        else
          have hne : x ≠ ⟨i, !(ρ i)⟩ := fun heq => hi (congrArg Lit.var heq).symm
          have hbf : (i == x.var) = false := cf_fin_beq_false hi
          have hlitNe : (x == ⟨i, !(ρ i)⟩) = false := decide_eq_false hne
          simp only [hbf, hlitNe, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Int.add_zero]
      rw [hcongr, intSum_add, fin_intSum_ite_eq x.var (fun _ => if x.sign then 0 else 1)]
      omega

/-- Prefix-refutation inequality `T_a : ∑_{i < n} 2^i x_i ≥ a`. -/
def cpPrefixIneq (n a : Nat) : CPLineq n :=
  ⟨fun i => (2 ^ i.val : Int), (a : Int)⟩

/-- Full falsified-clause inequality `I_a : ∑_{i ∈ O(a)} (1 - x_i) + ∑_{i ∈ Z(a)} x_i ≥ 1`. -/
def cpAssignIneq (n a : Nat) : CPLineq n :=
  ⟨fun i => if Nat.testBit a i.val then -1 else 1,
   1 - intSum (List.finRange n) (fun i => if Nat.testBit a i.val then 1 else 0)⟩

/-- Zero-variable disjunction `M_a : ∑_{i ∈ Z(a)} x_i ≥ 1`. -/
def cpZerosIneq (n a : Nat) : CPLineq n :=
  ⟨fun i => if Nat.testBit a i.val then 0 else 1, 1⟩

/-- GPT15 Claim 3 inequality `L_a^k : x_k + ∑_{i > k, i ∈ Z(a)} x_i ≥ 1` (`k ∈ O(a)`). -/
def cpLkIneq (n a k : Nat) : CPLineq n :=
  ⟨fun i => if i.val = k ∨ (k < i.val ∧ !Nat.testBit a i.val) then 1 else 0, 1⟩

private def cpDeriveInitialT0 {n : Nat} (cnf : CNF n) (hn : 0 < n) :
    { steps : List (CPSpaceStep n) //
      cpSpaceValid cnf [] steps = true ∧
      cpSpaceRun [] steps = [cpPrefixIneq n 0] ∧
      cpTraceLineSpace [] steps ≤ 3 } := by
  let v0 : Fin n := ⟨0, hn⟩
  let e0 : CPLineq n := ⟨fun w => if w == v0 then 1 else 0, 0⟩
  let z0 : CPLineq n := .zero n
  have hz0 : e0.scale 0 = z0 := by
    dsimp only [CPLineq.scale, z0, CPLineq.zero]
    congr 1; funext w
    exact Int.zero_mul _
  let s1 : CPSpaceStep n := .axiomNonneg v0
  let s2 : CPSpaceStep n := .scale 0 0
  let s3 : CPSpaceStep n := .erase [1]
  have hs1v : s1.isValid cnf [] = true := rfl
  have hs1n : s1.next [] = [e0] := rfl
  have hs2v : s2.isValid cnf [e0] = true := rfl
  have hs2n : s2.next [e0] = [e0, z0] := by
    dsimp only [s2, CPSpaceStep.next]
    rw [cf_getD_eq_getElem [e0] Nat.zero_lt_one (.zero n)]
    change [e0] ++ [e0.scale 0] = [e0, z0]
    rw [hz0]
    rfl
  have hs3v : s3.isValid cnf [e0, z0] = true := rfl
  have hs3n : s3.next [e0, z0] = [z0] := rfl
  have hp123Val : cpSpaceValid cnf [] [s1, s2, s3] = true := by
    dsimp only [cpSpaceValid]
    rw [hs1v, hs1n, hs2v, hs2n, hs3v]
    rfl
  have hp123Run : cpSpaceRun [] [s1, s2, s3] = [z0] := by
    dsimp only [cpSpaceRun]
    rw [hs1n, hs2n, hs3n]
  have hp123Sp : cpTraceLineSpace [] [s1, s2, s3] ≤ 3 := by
    apply cpTraceLineSpace_le_of_length
    intro m hm
    dsimp only [cpSpaceTrace] at hm
    rw [hs1n, hs2n, hs3n] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;>
      (simp only [List.length_cons, List.length_nil]; decide)
  let terms : List (Nat × Lit n) := (List.finRange n).map fun i => (2 ^ i.val, ⟨i, true⟩)
  let fold := cpFoldWeightedLits cnf [] terms z0
  have hfoldEq : terms.foldl (fun cur p => cur.add ((cpLitIneq p.2).scale p.1)) z0 =
      cpPrefixIneq n 0 := by
    rw [foldl_cpAddTerm_spec]
    dsimp only [cpPrefixIneq, z0, CPLineq.zero]
    congr 1
    · funext w
      rw [intSum_map]
      have hcongr : intSum (List.finRange n)
          (fun i => if (⟨i, true⟩ : Lit n).var == w then
            ((2 ^ i.val : Nat) : Int) * (if (⟨i, true⟩ : Lit n).sign then 1 else -1) else 0) =
          intSum (List.finRange n) (fun i => if i == w then (2 ^ i.val : Int) else 0) := by
        apply intSum_congr
        intro i _
        simp only [↓reduceIte, Int.mul_one, Int.natCast_pow, Nat.cast_ofNat]
      rw [hcongr, fin_intSum_ite_eq w (fun i => (2 ^ i.val : Int))]
      omega
    · have hz : intSum terms (fun p => if p.2.sign then 0 else (p.1 : Int)) = 0 := by
        rw [intSum_map]
        induction (List.finRange n) with
        | nil => exact intSum_nil _
        | cons i is ih => rw [intSum_cons]; exact (Int.zero_add _).trans ih
      rw [hz]; rfl
  refine ⟨[s1, s2, s3] ++ fold.1, ?_, ?_, ?_⟩
  · rw [cpSpaceValid_append, Bool.and_eq_true]
    exact ⟨hp123Val, by rw [hp123Run]; change cpSpaceValid cnf ([] ++ [z0]) fold.1 = true; exact fold.2.1⟩
  · rw [cpSpaceRun_append, hp123Run]
    change cpSpaceRun ([] ++ [z0]) fold.1 = [cpPrefixIneq n 0]
    rw [fold.2.2.1, hfoldEq]
    rfl
  · refine cpTraceLineSpace_append_le _ [s1, s2, s3] fold.1 hp123Sp ?_
    rw [hp123Run]
    change cpTraceLineSpace ([] ++ [z0]) fold.1 ≤ 3
    have hle := fold.2.2.2
    exact Nat.le_trans hle (Nat.le_of_eq (by
      have h0 : distinctCount ([] : List (CPLineq n)) = 0 := rfl
      rw [h0, Nat.zero_add]))

private def cpDeriveAssignFromT {n : Nat} (cnf : CNF n) (hunsat : cnf.Unsatisfiable)
    (a : Nat) :
    { steps : List (CPSpaceStep n) //
      cpSpaceValid cnf [cpPrefixIneq n a] steps = true ∧
      cpSpaceRun [cpPrefixIneq n a] steps = [cpPrefixIneq n a, cpAssignIneq n a] ∧
      cpTraceLineSpace [cpPrefixIneq n a] steps ≤ 4 } := by
  let ρ : Assignment n := fun v => Nat.testBit a v.val
  match hf : cnf.find? (fun c => !c.eval ρ) with
  | none =>
      exfalso
      obtain ⟨c, hcMem, hcFal⟩ := falsified_clause_exists hunsat ρ
      have hn := List.find?_eq_none.mp hf c hcMem
      simp only [Bool.not_eq_true'] at hn
      have hcEv : c.eval ρ = false := by
        cases hce : c.eval ρ with
        | false => rfl
        | true =>
            obtain ⟨lt, hlt, hltEv⟩ := (Clause.eval_eq_true_iff c ρ).mp hce
            have heq := hcFal lt hlt
            rw [heq] at hltEv
            dsimp only [Lit.eval] at hltEv
            cases hr : ρ lt.var <;> simp [hr] at hltEv
      exact absurd (hcEv ▸ rfl) hn
  | some c =>
      have hcMem : c ∈ cnf := List.mem_of_find?_eq_some hf
      have hcFal : ∀ lt ∈ c, lt = ⟨lt.var, !(ρ lt.var)⟩ := by
        have hb := List.find?_some hf
        simp only [Bool.not_eq_true'] at hb
        intro lt hlt
        if hltEv : lt.eval ρ = true then
          have hct := (Clause.eval_eq_true_iff c ρ).mpr ⟨lt, hlt, hltEv⟩
          rw [hct] at hb; cases hb
        else
          dsimp only [Lit.eval] at hltEv
          rcases lt with ⟨vr, sg⟩
          cases hs : sg <;> cases ha : ρ vr <;> simp only [hs, ha] at hltEv
          · cases (hltEv rfl)
          · rfl
          · rfl
          · cases (hltEv rfl)
      let base := [cpPrefixIneq n a]
      let sAx : CPSpaceStep n := .axiomClause c
      have hsAx : sAx.isValid cnf base = true := decide_eq_true hcMem
      have hrunAx : sAx.next base = base ++ [clauseToCPLineq c] := rfl
      let d := c.length + 1
      have hd : 0 < d := Nat.succ_pos c.length
      let terms : List (Nat × Lit n) :=
        (List.finRange n).map fun i => (d - c.count ⟨i, !(ρ i)⟩, ⟨i, !(ρ i)⟩)
      let fold := cpFoldWeightedLits cnf base terms (clauseToCPLineq c)
      let acc := terms.foldl (fun cur p => cur.add ((cpLitIneq p.2).scale p.1)) (clauseToCPLineq c)
      have hcntLe : ∀ i : Fin n, c.count ⟨i, !(ρ i)⟩ ≤ d := fun i =>
        Nat.le_trans List.count_le_length (Nat.le_succ _)
      have haccEq : acc =
          ⟨fun v => (d : Int) * (if ρ v then -1 else 1),
           1 - (d : Int) * intSum (List.finRange n) (fun i => if ρ i then 1 else 0)⟩ := by
        dsimp only [acc]
        rw [foldl_cpAddTerm_spec]
        dsimp only [clauseToCPLineq]
        congr 1
        · funext v
          rw [clause_falsified_coeff_eq c ρ hcFal v, intSum_map]
          have hcongr : intSum (List.finRange n)
              (fun i => if (⟨i, !(ρ i)⟩ : Lit n).var == v then
                ((d - c.count ⟨i, !(ρ i)⟩ : Nat) : Int) *
                  (if (⟨i, !(ρ i)⟩ : Lit n).sign then 1 else -1) else 0) =
              intSum (List.finRange n)
                (fun i => if i == v then ((d - c.count ⟨i, !(ρ i)⟩ : Nat) : Int) *
                  (if ρ i then -1 else 1) else 0) := by
            apply intSum_congr
            intro i _
            cases hr : ρ i <;> simp only [hr, Bool.not_true, Bool.not_false, Bool.false_eq_true,
              ↓reduceIte, Int.mul_one, Int.mul_neg, Int.mul_zero]
          rw [hcongr, fin_intSum_ite_eq v]
          have hvle := hcntLe v
          rw [Int.ofNat_sub hvle]
          cases hr : ρ v <;>
            simp only [hr, Bool.false_eq_true, ↓reduceIte, Int.mul_one, Int.mul_neg] <;>
            omega
        · rw [clause_falsified_negCount_eq c ρ hcFal, intSum_map]
          have hcongr : intSum (List.finRange n)
              (fun i => if (⟨i, !(ρ i)⟩ : Lit n).sign then 0 else
                ((d - c.count ⟨i, !(ρ i)⟩ : Nat) : Int)) =
              intSum (List.finRange n)
                (fun i => ((d - c.count ⟨i, !(ρ i)⟩ : Nat) : Int) * (if ρ i then 1 else 0)) := by
            apply intSum_congr
            intro i _
            cases hr : ρ i <;> simp only [hr, Bool.not_true, Bool.not_false, Bool.false_eq_true,
              ↓reduceIte, Int.mul_one, Int.mul_zero]
          rw [hcongr]
          have hcomb : intSum (List.finRange n)
              (fun i => (c.count ⟨i, !(ρ i)⟩ : Int) * (if ρ i then 1 else 0)) +
              intSum (List.finRange n)
                (fun i => ((d - c.count ⟨i, !(ρ i)⟩ : Nat) : Int) * (if ρ i then 1 else 0)) =
              (d : Int) * intSum (List.finRange n) (fun i => if ρ i then 1 else 0) := by
            rw [← intSum_add]
            have hleft : intSum (List.finRange n)
                (fun i => (c.count ⟨i, !(ρ i)⟩ : Int) * (if ρ i then 1 else 0) +
                  ((d - c.count ⟨i, !(ρ i)⟩ : Nat) : Int) * (if ρ i then 1 else 0)) =
                intSum (List.finRange n)
                  (fun i => (d : Int) * (if ρ i then 1 else 0)) := by
              apply intSum_congr
              intro i _
              have hle := hcntLe i
              rw [Int.ofNat_sub hle]
              cases hr : ρ i <;>
                simp only [hr, Bool.false_eq_true, ↓reduceIte, Int.mul_one, Int.mul_zero] <;>
                omega
            rw [hleft, intSum_mul_left]
          omega
      have hdiv : ∀ v ∈ List.finRange n, acc.coeffs v % (d : Int) = 0 := fun v _ => by
        rw [haccEq]
        dsimp only
        rw [Int.mul_comm, Int.mul_emod_left]
      have htarg : acc.div d = cpAssignIneq n a := by
        rw [haccEq]
        dsimp only [CPLineq.div, cpAssignIneq, ρ]
        have hdNz : (d : Int) ≠ 0 := cf_natCast_ne_zero hd
        congr 1
        · funext v; exact Int.mul_ediv_cancel_left _ hdNz
        · exact ceilDiv_one_sub_mul hd _
      let dv := cpDivKeep cnf base acc (cpAssignIneq n a) d hd hdiv htarg
      have hbaseDist : distinctCount base ≤ 1 := distinctCount_le_length base
      refine ⟨[sAx] ++ (fold.1 ++ dv.1), ?_, ?_, ?_⟩
      · rw [cpSpaceValid_append, Bool.and_eq_true]
        refine ⟨by dsimp only [cpSpaceValid]; rw [hsAx]; rfl, ?_⟩
        change cpSpaceValid cnf (sAx.next base) (fold.1 ++ dv.1) = true
        rw [hrunAx, cpSpaceValid_append, Bool.and_eq_true]
        exact ⟨fold.2.1, by rw [fold.2.2.1]; exact dv.2.1⟩
      · rw [cpSpaceRun_append, cpSpaceRun_append]
        change cpSpaceRun (cpSpaceRun (sAx.next base) fold.1) dv.1 = base ++ [cpAssignIneq n a]
        rw [hrunAx, fold.2.2.1, dv.2.2.1]
      · refine cpTraceLineSpace_append_le _ [sAx] (fold.1 ++ dv.1) ?_ ?_
        · apply cpTraceLineSpace_le_of_length
          intro m hm
          dsimp only [cpSpaceTrace] at hm
          rw [hrunAx] at hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl
          · exact Nat.le_trans (Nat.le_refl 1) (Nat.le_add_right 1 3)
          · exact Nat.le_trans (Nat.le_refl 2) (Nat.le_add_right 2 2)
        · change cpTraceLineSpace (sAx.next base) (fold.1 ++ dv.1) ≤ 4
          rw [hrunAx]
          exact cpTraceLineSpace_append_le _ fold.1 dv.1
            (Nat.le_trans fold.2.2.2 (Nat.add_le_add_right hbaseDist 3))
            (by
              rw [fold.2.2.1]
              exact Nat.le_trans dv.2.2.2
                (Nat.le_trans (Nat.add_le_add_right hbaseDist 2) (Nat.le_succ 3)))

private def cpClaim1Zeros {n : Nat} (cnf : CNF n) (_hn : 0 < n) (a : Nat) (ha : a < 2 ^ n) :
    { steps : List (CPSpaceStep n) //
      cpSpaceValid cnf [cpPrefixIneq n a, cpAssignIneq n a] steps = true ∧
      cpSpaceRun [cpPrefixIneq n a, cpAssignIneq n a] steps =
        [cpPrefixIneq n a, cpZerosIneq n a] ∧
      cpTraceLineSpace [cpPrefixIneq n a, cpAssignIneq n a] steps ≤ 4 } := by
  let base := [cpPrefixIneq n a]
  have hbaseDist : distinctCount base ≤ 1 := distinctCount_le_length base
  let terms1 : List (Nat × Lit n) :=
    (List.finRange n).map fun i => (2 ^ i.val - 1, ⟨i, !(Nat.testBit a i.val)⟩)
  let ph1 := cpFoldWeightedLits cnf base terms1 (cpAssignIneq n a)
  let acc1 := terms1.foldl (fun cur p => cur.add ((cpLitIneq p.2).scale p.1)) (cpAssignIneq n a)
  have hacc1 : acc1 =
      ⟨fun i => if Nat.testBit a i.val then -(2 ^ i.val : Int) else (2 ^ i.val : Int),
       1 - (a : Int)⟩ := by
    dsimp only [acc1]
    rw [foldl_cpAddTerm_spec]
    dsimp only [cpAssignIneq]
    congr 1
    · funext w
      rw [intSum_map]
      have hcongr : intSum (List.finRange n)
          (fun i => if (⟨i, !(Nat.testBit a i.val)⟩ : Lit n).var == w then
            ((2 ^ i.val - 1 : Nat) : Int) *
              (if (⟨i, !(Nat.testBit a i.val)⟩ : Lit n).sign then 1 else -1) else 0) =
          intSum (List.finRange n)
            (fun i => if i == w then
              ((2 ^ i.val - 1 : Nat) : Int) * (if Nat.testBit a i.val then -1 else 1) else 0) := by
        apply intSum_congr
        intro i _
        cases hbt : Nat.testBit a i.val <;>
          simp only [hbt, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      rw [hcongr, fin_intSum_ite_eq w]
      have hpow : 1 ≤ 2 ^ w.val := Nat.one_le_pow w.val 2 (by omega)
      rw [Int.ofNat_sub hpow, Int.natCast_pow, Nat.cast_ofNat, Int.natCast_one]
      cases hbt : Nat.testBit a w.val <;>
        simp only [hbt, Bool.false_eq_true, ↓reduceIte, Int.mul_one, Int.mul_neg] <;>
        omega
    · rw [intSum_map]
      have hcongr : intSum (List.finRange n)
          (fun i => if (⟨i, !(Nat.testBit a i.val)⟩ : Lit n).sign then 0 else
            ((2 ^ i.val - 1 : Nat) : Int)) =
          intSum (List.finRange n)
            (fun i => if Nat.testBit a i.val then ((2 ^ i.val - 1 : Nat) : Int) else 0) := by
        apply intSum_congr
        intro i _
        cases hbt : Nat.testBit a i.val <;>
          simp only [hbt, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      rw [hcongr]
      have hsum : intSum (List.finRange n) (fun i => if Nat.testBit a i.val then (1 : Int) else 0) +
          intSum (List.finRange n)
            (fun i => if Nat.testBit a i.val then ((2 ^ i.val - 1 : Nat) : Int) else 0) =
          (a : Int) := by
        rw [← intSum_add]
        have h1 : intSum (List.finRange n)
            (fun i => (if Nat.testBit a i.val then (1 : Int) else 0) +
              (if Nat.testBit a i.val then ((2 ^ i.val - 1 : Nat) : Int) else 0)) =
            intSum (List.finRange n)
              (fun i => if Nat.testBit a i.val then (2 ^ i.val : Int) else 0) := by
          apply intSum_congr
          intro i _
          have hpow : 1 ≤ 2 ^ i.val := Nat.one_le_pow i.val 2 (by omega)
          rw [Int.ofNat_sub hpow, Int.natCast_pow, Nat.cast_ofNat, Int.natCast_one]
          cases hbt : Nat.testBit a i.val <;>
            simp only [hbt, Bool.false_eq_true, ↓reduceIte] <;>
            omega
        rw [h1, ← nat_eq_sum_testBit_pow2 n a ha]
      omega
  let ph2 := cpAddSlotInto cnf base 0 Nat.zero_lt_one acc1
  let acc2 := acc1.add (cpPrefixIneq n a)
  have hacc2 : acc2 =
      ⟨fun i => if Nat.testBit a i.val then 0 else (2 : Int) * (2 ^ i.val : Int), 1⟩ := by
    dsimp only [acc2]
    rw [hacc1]
    dsimp only [CPLineq.add, cpPrefixIneq]
    congr 1
    · funext i
      cases hbt : Nat.testBit a i.val <;>
        simp only [hbt, Bool.false_eq_true, ↓reduceIte] <;>
        omega
    · omega
  let acc3 : CPLineq n := ⟨fun i => if Nat.testBit a i.val then 0 else (2 ^ i.val : Int), 1⟩
  have hdiv2 : ∀ v ∈ List.finRange n, acc2.coeffs v % (2 : Int) = 0 := fun v _ => by
    rw [hacc2]
    dsimp only
    cases hbt : Nat.testBit a v.val <;> simp only [hbt, Bool.false_eq_true, ↓reduceIte]
    · exact Int.mul_emod_right _ _
    · rfl
  have htarg3 : acc2.div 2 = acc3 := by
    rw [hacc2]
    dsimp only [CPLineq.div, acc3]
    congr 1
    funext v
    cases hbt : Nat.testBit a v.val <;> simp only [hbt, Bool.false_eq_true, ↓reduceIte]
    · exact Int.mul_ediv_cancel_left _ (by decide)
    · rfl
  let ph3 := cpDivKeep cnf base acc2 acc3 2 (by decide) hdiv2 htarg3
  let terms4 : List (Nat × Lit n) := (List.finRange n).map fun i =>
    (if Nat.testBit a i.val then 0 else 2 ^ n - 2 ^ i.val, ⟨i, true⟩)
  let ph4 := cpFoldWeightedLits cnf base terms4 acc3
  let acc4 := terms4.foldl (fun cur p => cur.add ((cpLitIneq p.2).scale p.1)) acc3
  have hacc4 : acc4 =
      ⟨fun i => if Nat.testBit a i.val then 0 else (2 ^ n : Int), 1⟩ := by
    dsimp only [acc4]
    rw [foldl_cpAddTerm_spec]
    dsimp only [acc3]
    congr 1
    · funext w
      rw [intSum_map]
      have hcongr : intSum (List.finRange n)
          (fun i => if (⟨i, true⟩ : Lit n).var == w then
            ((if Nat.testBit a i.val then 0 else 2 ^ n - 2 ^ i.val : Nat) : Int) *
              (if (⟨i, true⟩ : Lit n).sign then 1 else -1) else 0) =
          intSum (List.finRange n)
            (fun i => if i == w then
              (if Nat.testBit a i.val then 0 else ((2 ^ n - 2 ^ i.val : Nat) : Int)) else 0) := by
        apply intSum_congr
        intro i _
        cases hbt : Nat.testBit a i.val <;>
          simp only [hbt, Bool.false_eq_true, ↓reduceIte, Int.natCast_zero, Int.zero_mul, Int.mul_one]
      rw [hcongr, fin_intSum_ite_eq w]
      have hpow : 2 ^ w.val ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt w.isLt)
      rw [Int.ofNat_sub hpow, Int.natCast_pow, Int.natCast_pow, Nat.cast_ofNat]
      cases hbt : Nat.testBit a w.val <;>
        simp only [hbt, Bool.false_eq_true, ↓reduceIte] <;>
        omega
    · have hz : intSum terms4 (fun p => if p.2.sign then 0 else (p.1 : Int)) = 0 := by
        rw [intSum_map]
        induction (List.finRange n) with
        | nil => exact intSum_nil _
        | cons i is ih => rw [intSum_cons]; exact (Int.zero_add _).trans ih
      rw [hz]; rfl
  have hpowPos : 0 < 2 ^ n := Nat.pow_pos (by decide)
  have hdivPow : ∀ v ∈ List.finRange n, acc4.coeffs v % (2 ^ n : Int) = 0 := fun v _ => by
    rw [hacc4]
    dsimp only
    cases hbt : Nat.testBit a v.val <;> simp only [hbt, Bool.false_eq_true, ↓reduceIte]
    · exact Int.emod_self
    · exact Int.zero_emod _
  have htargFin : acc4.div (2 ^ n) = cpZerosIneq n a := by
    rw [hacc4]
    dsimp only [CPLineq.div, cpZerosIneq]
    have hnz : (2 ^ n : Int) ≠ 0 := cf_natCast_ne_zero hpowPos
    congr 1
    · funext v
      cases hbt : Nat.testBit a v.val <;> simp only [hbt, Bool.false_eq_true, ↓reduceIte]
      · exact Int.ediv_self hnz
      · exact Int.zero_ediv _
    · exact cf_ceilDiv_pos_one hpowPos (Int.le_refl 1) (Int.ofNat_le.mpr hpowPos)
  let ph5 := cpDivKeep cnf base acc4 (cpZerosIneq n a) (2 ^ n) hpowPos hdivPow htargFin
  have hbase0 : base[0]'Nat.zero_lt_one = cpPrefixIneq n a := rfl
  refine ⟨ph1.1 ++ (ph2.1 ++ (ph3.1 ++ (ph4.1 ++ ph5.1))), ?_, ?_, ?_⟩
  · change cpSpaceValid cnf (base ++ [cpAssignIneq n a]) _ = true
    rw [cpSpaceValid_append, Bool.and_eq_true]
    refine ⟨ph1.2.1, ?_⟩
    rw [ph1.2.2.1, cpSpaceValid_append, Bool.and_eq_true]
    refine ⟨ph2.2.1, ?_⟩
    rw [ph2.2.2.1, hbase0, cpSpaceValid_append, Bool.and_eq_true]
    refine ⟨ph3.2.1, ?_⟩
    rw [ph3.2.2.1, cpSpaceValid_append, Bool.and_eq_true]
    exact ⟨ph4.2.1, by rw [ph4.2.2.1]; exact ph5.2.1⟩
  · change cpSpaceRun (base ++ [cpAssignIneq n a]) _ = base ++ [cpZerosIneq n a]
    rw [cpSpaceRun_append, ph1.2.2.1, cpSpaceRun_append, ph2.2.2.1, hbase0,
      cpSpaceRun_append, ph3.2.2.1, cpSpaceRun_append, ph4.2.2.1, ph5.2.2.1]
  · change cpTraceLineSpace (base ++ [cpAssignIneq n a]) _ ≤ 4
    refine cpTraceLineSpace_append_le _ ph1.1 _
      (Nat.le_trans ph1.2.2.2 (Nat.add_le_add_right hbaseDist 3)) ?_
    rw [ph1.2.2.1]
    refine cpTraceLineSpace_append_le _ ph2.1 _
      (Nat.le_trans ph2.2.2.2 (Nat.le_trans (Nat.add_le_add_right hbaseDist 2) (Nat.le_succ 3))) ?_
    rw [ph2.2.2.1, hbase0]
    refine cpTraceLineSpace_append_le _ ph3.1 _
      (Nat.le_trans ph3.2.2.2 (Nat.le_trans (Nat.add_le_add_right hbaseDist 2) (Nat.le_succ 3))) ?_
    rw [ph3.2.2.1]
    refine cpTraceLineSpace_append_le _ ph4.1 ph5.1
      (Nat.le_trans ph4.2.2.2 (Nat.add_le_add_right hbaseDist 3)) ?_
    rw [ph4.2.2.1]
    exact Nat.le_trans ph5.2.2.2
      (Nat.le_trans (Nat.add_le_add_right hbaseDist 2) (Nat.le_succ 3))

private theorem cpLk_rhs_bounds (n a k : Nat) (ha : a < 2 ^ n) (hk : k < n)
    (hbit : Nat.testBit a k = true) :
    let subSum := intSum (List.finRange n)
      (fun i => if i.val = k ∨ (k < i.val ∧ !Nat.testBit a i.val) then 0 else (2 ^ i.val : Int))
    1 ≤ (a : Int) - subSum ∧ (a : Int) - subSum ≤ (2 ^ k : Int) := by
  intro subSum
  have haSum := nat_eq_sum_testBit_pow2 n a ha
  have hdiff : (a : Int) - subSum =
      intSum (List.finRange n)
        (fun i =>
          (if Nat.testBit a i.val then (2 ^ i.val : Int) else 0) -
          (if i.val = k ∨ (k < i.val ∧ !Nat.testBit a i.val) then 0 else (2 ^ i.val : Int))) := by
    rw [haSum, intSum_sub]
  rw [hdiff]
  have hsimpl : intSum (List.finRange n)
      (fun i =>
        (if Nat.testBit a i.val then (2 ^ i.val : Int) else 0) -
        (if i.val = k ∨ (k < i.val ∧ !Nat.testBit a i.val) then 0 else (2 ^ i.val : Int))) =
      (2 ^ k : Int) - intSum (List.finRange n)
        (fun i => if i.val < k ∧ !Nat.testBit a i.val then (2 ^ i.val : Int) else 0) := by
    have hsplit : intSum (List.finRange n)
        (fun i =>
          (if Nat.testBit a i.val then (2 ^ i.val : Int) else 0) -
          (if i.val = k ∨ (k < i.val ∧ !Nat.testBit a i.val) then 0 else (2 ^ i.val : Int))) =
        intSum (List.finRange n)
          (fun i => (if i == ⟨k, hk⟩ then (2 ^ i.val : Int) else 0) -
            (if i.val < k ∧ !Nat.testBit a i.val then (2 ^ i.val : Int) else 0)) := by
      apply intSum_congr
      intro i _
      if hlt : i.val < k then
        have hne : i ≠ ⟨k, hk⟩ := fun heq => by
          have : i.val = k := congrArg Fin.val heq
          omega
        have hbf : (i == ⟨k, hk⟩) = false := cf_fin_beq_false hne
        have hnor : ¬(i.val = k ∨ (k < i.val ∧ !Nat.testBit a i.val)) := by omega
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, hnor, hlt, true_and]
        cases hbt : Nat.testBit a i.val <;>
          (simp only [hbt, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
           first | done | exact Int.sub_self _)
      else
        if heq : i.val = k then
          have hieq : i = ⟨k, hk⟩ := Fin.ext heq
          subst hieq
          simp only [Fin.val_mk, cf_fin_beq_true rfl, ↓reduceIte, hbit, true_or, Nat.lt_irrefl,
            false_and, Int.sub_zero]
        else
          have hgt : k < i.val := by omega
          have hne : i ≠ ⟨k, hk⟩ := fun heq' => heq (congrArg Fin.val heq')
          have hbf : (i == ⟨k, hk⟩) = false := cf_fin_beq_false hne
          have hnl : ¬(i.val < k ∧ !Nat.testBit a i.val) := by omega
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, hnl, heq, false_or, hgt, true_and]
          cases hbt : Nat.testBit a i.val <;>
            (simp only [hbt, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
             first | done | exact Int.sub_self _)
    rw [hsplit, intSum_sub, fin_intSum_ite_eq ⟨k, hk⟩ (fun i => (2 ^ i.val : Int))]
  rw [hsimpl]
  have hnonneg : 0 ≤ intSum (List.finRange n)
      (fun i => if i.val < k ∧ !Nat.testBit a i.val then (2 ^ i.val : Int) else 0) := by
    induction (List.finRange n) with
    | nil => rw [intSum_nil]
    | cons i is ih =>
        rw [intSum_cons]
        if hc : i.val < k ∧ !Nat.testBit a i.val then
          simp only [hc, ↓reduceIte]
          have hp : (0 : Int) ≤ (2 ^ i.val : Int) := Int.natCast_nonneg (2 ^ i.val)
          exact Int.add_nonneg hp ih
        else
          simp only [hc, ↓reduceIte, Int.zero_add]
          exact ih
  have hleAll : intSum (List.finRange n)
      (fun i => if i.val < k ∧ !Nat.testBit a i.val then (2 ^ i.val : Int) else 0) ≤
      (2 ^ k : Int) - 1 := by
    have hltK : intSum (List.finRange n)
        (fun i => if i.val < k ∧ !Nat.testBit a i.val then (2 ^ i.val : Int) else 0) ≤
        intSum (List.finRange n) (fun i => if i.val < k then (2 ^ i.val : Int) else 0) := by
      induction (List.finRange n) with
      | nil => rw [intSum_nil, intSum_nil]
      | cons i is ih =>
          rw [intSum_cons, intSum_cons]
          if hik : i.val < k then
            cases hbt : Nat.testBit a i.val
            · simp only [hik, hbt, Bool.not_false, and_self, ↓reduceIte]
              exact Int.add_le_add_left ih _
            · have : (0 : Int) ≤ (2 ^ i.val : Int) := Int.natCast_nonneg (2 ^ i.val)
              simp only [hik, hbt, Bool.not_true, and_false, ↓reduceIte]
              omega
          else
            simp only [hik, false_and, ↓reduceIte, Int.zero_add]
            exact ih
    have hsumK : intSum (List.finRange n) (fun i => if i.val < k then (2 ^ i.val : Int) else 0) =
        intSum (List.finRange k) (fun i => (2 ^ i.val : Int)) := by
      clear hltK hnonneg hsimpl hdiff haSum
      have hkLe : k ≤ n := Nat.le_of_lt hk
      have hgeneral : ∀ m : Nat, m ≤ n →
          intSum (List.finRange n) (fun i => if i.val < m then (2 ^ i.val : Int) else 0) =
          intSum (List.finRange m) (fun i => (2 ^ i.val : Int)) := by
        intro m
        induction m with
        | zero =>
            intro _
            rw [List.finRange_zero, intSum_nil]
            induction (List.finRange n) with
            | nil => exact intSum_nil _
            | cons i is ih =>
                rw [intSum_cons]
                have hnz : ¬(i.val < 0) := Nat.not_lt_zero _
                simp only [hnz, ↓reduceIte, Int.zero_add]
                exact ih
        | succ m ihm =>
            intro hm1
            have hmLt : m < n := hm1
            have hsplit := cf_intSum_finRange_succ m (fun i => (2 ^ i.val : Int))
            have hcongr : intSum (List.finRange n)
                (fun i => if i.val < m + 1 then (2 ^ i.val : Int) else 0) =
                intSum (List.finRange n)
                  (fun i => (if i.val < m then (2 ^ i.val : Int) else 0) +
                    (if i == ⟨m, hmLt⟩ then (2 ^ i.val : Int) else 0)) := by
              apply intSum_congr
              intro i _
              if him : i.val < m then
                have hne : i ≠ ⟨m, hmLt⟩ := fun h => by
                  have hv : i.val = m := congrArg Fin.val h
                  omega
                have him1 : i.val < m + 1 := by omega
                simp only [him, him1, ↓reduceIte, cf_fin_beq_false hne, Bool.false_eq_true, Int.add_zero]
              else
                if heq : i.val = m then
                  have hieq : i = ⟨m, hmLt⟩ := Fin.ext heq
                  subst hieq
                  simp only [Fin.val_mk, Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self,
                    cf_fin_beq_true rfl, Int.zero_add]
                else
                  have h1 : ¬(i.val < m + 1) := by omega
                  have hne : i ≠ ⟨m, hmLt⟩ := fun h => heq (congrArg Fin.val h)
                  simp only [him, h1, ↓reduceIte, cf_fin_beq_false hne, Bool.false_eq_true, Int.add_zero]
            rw [hsplit, hcongr, intSum_add, ihm (Nat.le_of_lt hmLt),
              fin_intSum_ite_eq ⟨m, hmLt⟩ (fun i => (2 ^ i.val : Int))]
            rfl
      exact hgeneral k hkLe
    rw [hsumK, sum_pow2_lt k] at hltK
    exact hltK
  have hlo : 1 ≤ (2 ^ k : Int) - intSum (List.finRange n)
      (fun i => if i.val < k ∧ !Nat.testBit a i.val then (2 ^ i.val : Int) else 0) := by
    omega
  exact ⟨hlo, Int.sub_le_self _ hnonneg⟩

private def cpDeriveScaledLk {n : Nat} (cnf : CNF n) (_hn : 0 < n) (a : Nat) (ha : a < 2 ^ n)
    (k : Fin n) (hbit : Nat.testBit a k.val = true) (acc : CPLineq n) :
    { steps : List (CPSpaceStep n) //
      cpSpaceValid cnf [cpPrefixIneq n a, acc] steps = true ∧
      cpSpaceRun [cpPrefixIneq n a, acc] steps =
        [cpPrefixIneq n a, acc, (cpLkIneq n a k.val).scale (2 ^ k.val)] ∧
      cpTraceLineSpace [cpPrefixIneq n a, acc] steps ≤ 5 } := by
  let base := [cpPrefixIneq n a, acc]
  have hbaseDist : distinctCount base ≤ 2 := distinctCount_le_length base
  let cpT := cpCopySlot cnf base 0 (Nat.zero_lt_succ 1)
  let terms : List (Nat × Lit n) := (List.finRange n).map fun i =>
    if i.val = k.val ∨ (k.val < i.val ∧ !Nat.testBit a i.val)
    then (2 ^ n - 2 ^ i.val, ⟨i, true⟩)
    else (2 ^ i.val, ⟨i, false⟩)
  let fold := cpFoldWeightedLits cnf base terms (cpPrefixIneq n a)
  let mid := terms.foldl (fun cur p => cur.add ((cpLitIneq p.2).scale p.1)) (cpPrefixIneq n a)
  have hmidEq : mid =
      ⟨fun v => if v.val = k.val ∨ (k.val < v.val ∧ !Nat.testBit a v.val)
        then (2 ^ n : Int) else 0,
       (a : Int) - intSum (List.finRange n)
         (fun i => if i.val = k.val ∨ (k.val < i.val ∧ !Nat.testBit a i.val)
           then 0 else (2 ^ i.val : Int))⟩ := by
    dsimp only [mid]
    rw [foldl_cpAddTerm_spec]
    dsimp only [cpPrefixIneq]
    congr 1
    · funext w
      rw [intSum_map]
      have hcongr : intSum (List.finRange n)
          (fun i =>
            let p : Nat × Lit n := if i.val = k.val ∨ (k.val < i.val ∧ !Nat.testBit a i.val)
              then (2 ^ n - 2 ^ i.val, ⟨i, true⟩)
              else (2 ^ i.val, ⟨i, false⟩)
            if p.2.var == w then (p.1 : Int) * (if p.2.sign then 1 else -1) else 0) =
          intSum (List.finRange n)
            (fun i => if i == w then
              (if i.val = k.val ∨ (k.val < i.val ∧ !Nat.testBit a i.val)
               then ((2 ^ n - 2 ^ i.val : Nat) : Int)
               else -(2 ^ i.val : Int)) else 0) := by
        apply intSum_congr
        intro i _
        if hcond : i.val = k.val ∨ (k.val < i.val ∧ !Nat.testBit a i.val) then
          simp only [hcond, ↓reduceIte]
          if hw : i = w then
            subst hw; simp only [cf_fin_beq_true rfl, ↓reduceIte, Int.mul_one]
          else
            simp only [cf_fin_beq_false hw, Bool.false_eq_true, ↓reduceIte]
        else
          simp only [hcond, ↓reduceIte]
          if hw : i = w then
            subst hw
            simp only [cf_fin_beq_true rfl, ↓reduceIte, Bool.false_eq_true, Int.mul_neg,
              Int.mul_one, Int.natCast_pow, Nat.cast_ofNat]
          else
            simp only [cf_fin_beq_false hw, Bool.false_eq_true, ↓reduceIte]
      rw [hcongr, fin_intSum_ite_eq w]
      if hcond : w.val = k.val ∨ (k.val < w.val ∧ !Nat.testBit a w.val) then
        have hpow : 2 ^ w.val ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt w.isLt)
        simp only [hcond, ↓reduceIte, Int.ofNat_sub hpow, Int.natCast_pow, Nat.cast_ofNat]
        omega
      else
        simp only [hcond, ↓reduceIte]
        omega
    · rw [intSum_map]
      have hcongr : intSum (List.finRange n)
          (fun i =>
            let p : Nat × Lit n := if i.val = k.val ∨ (k.val < i.val ∧ !Nat.testBit a i.val)
              then (2 ^ n - 2 ^ i.val, ⟨i, true⟩)
              else (2 ^ i.val, ⟨i, false⟩)
            if p.2.sign then 0 else (p.1 : Int)) =
          intSum (List.finRange n)
            (fun i => if i.val = k.val ∨ (k.val < i.val ∧ !Nat.testBit a i.val)
              then 0 else (2 ^ i.val : Int)) := by
        apply intSum_congr
        intro i _
        if hcond : i.val = k.val ∨ (k.val < i.val ∧ !Nat.testBit a i.val) then
          simp only [hcond, ↓reduceIte]
        else
          simp only [hcond, ↓reduceIte, Bool.false_eq_true, Int.natCast_pow, Nat.cast_ofNat]
      rw [hcongr]
  have hpowPos : 0 < 2 ^ n := Nat.pow_pos (by decide)
  have hdiv : ∀ v ∈ List.finRange n, mid.coeffs v % (2 ^ n : Int) = 0 := fun v _ => by
    rw [hmidEq]
    dsimp only
    if hc : v.val = k.val ∨ (k.val < v.val ∧ !Nat.testBit a v.val) then
      simp only [hc, ↓reduceIte]; exact Int.emod_self
    else
      simp only [hc, ↓reduceIte]; exact Int.zero_emod _
  have htarg : mid.div (2 ^ n) = cpLkIneq n a k.val := by
    rw [hmidEq]
    dsimp only [CPLineq.div, cpLkIneq]
    have hnz : (2 ^ n : Int) ≠ 0 := cf_natCast_ne_zero hpowPos
    congr 1
    · funext v
      if hc : v.val = k.val ∨ (k.val < v.val ∧ !Nat.testBit a v.val) then
        simp only [hc, ↓reduceIte]; exact Int.ediv_self hnz
      else
        simp only [hc, ↓reduceIte]; exact Int.zero_ediv _
    · obtain ⟨hrLo, hrHi⟩ := cpLk_rhs_bounds n a k.val ha k.isLt hbit
      have hkLe : 2 ^ k.val ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt k.isLt)
      exact cf_ceilDiv_pos_one hpowPos hrLo (Int.le_trans hrHi (Int.ofNat_le.mpr hkLe))
  let dv := cpDivKeep cnf base mid (cpLkIneq n a k.val) (2 ^ n) hpowPos hdiv htarg
  let sc := cpScaleKeep cnf base (cpLkIneq n a k.val) (2 ^ k.val)
  have hbase0 : base[0]'(Nat.zero_lt_succ 1) = cpPrefixIneq n a := rfl
  refine ⟨cpT.1 ++ (fold.1 ++ (dv.1 ++ sc.1)), ?_, ?_, ?_⟩
  · rw [cpSpaceValid_append, Bool.and_eq_true]
    refine ⟨cpT.2.1, ?_⟩
    rw [cpT.2.2.1, hbase0, cpSpaceValid_append, Bool.and_eq_true]
    refine ⟨fold.2.1, ?_⟩
    rw [fold.2.2.1, cpSpaceValid_append, Bool.and_eq_true]
    exact ⟨dv.2.1, by rw [dv.2.2.1]; exact sc.2.1⟩
  · rw [cpSpaceRun_append, cpT.2.2.1, hbase0, cpSpaceRun_append, fold.2.2.1,
      cpSpaceRun_append, dv.2.2.1, sc.2.2.1]
    rfl
  · refine cpTraceLineSpace_append_le _ cpT.1 _
      (Nat.le_trans cpT.2.2.2 (Nat.le_trans hbaseDist (Nat.le_add_right 2 3))) ?_
    rw [cpT.2.2.1, hbase0]
    refine cpTraceLineSpace_append_le _ fold.1 _
      (Nat.le_trans fold.2.2.2 (Nat.add_le_add_right hbaseDist 3)) ?_
    rw [fold.2.2.1]
    refine cpTraceLineSpace_append_le _ dv.1 sc.1
      (Nat.le_trans dv.2.2.2 (Nat.le_trans (Nat.add_le_add_right hbaseDist 2) (Nat.le_succ 4))) ?_
    rw [dv.2.2.1]
    exact Nat.le_trans sc.2.2.2 (Nat.le_trans (Nat.add_le_add_right hbaseDist 2) (Nat.le_succ 4))

private def cpAccumulateLkLoop {n : Nat} (cnf : CNF n) (hn : 0 < n) (a : Nat) (ha : a < 2 ^ n) :
    (todo : List (Fin n)) → (acc : CPLineq n) →
      { steps : List (CPSpaceStep n) //
        cpSpaceValid cnf [cpPrefixIneq n a, acc] steps = true ∧
        cpSpaceRun [cpPrefixIneq n a, acc] steps =
          [cpPrefixIneq n a,
            todo.foldl (fun cur k =>
              if Nat.testBit a k.val then cur.add ((cpLkIneq n a k.val).scale (2 ^ k.val)) else cur)
              acc] ∧
        cpTraceLineSpace [cpPrefixIneq n a, acc] steps ≤ 5 }
  | [], acc =>
      ⟨[], rfl, rfl, by
        apply cpTraceLineSpace_le_of_length
        intro m hm
        simp only [cpSpaceTrace, List.mem_singleton] at hm
        subst hm; simp⟩
  | k :: ks, acc =>
      if hbit : Nat.testBit a k.val = true then
        let lk := cpDeriveScaledLk cnf hn a ha k hbit acc
        let scaled := (cpLkIneq n a k.val).scale (2 ^ k.val)
        let comb := cpCombineSlots12 cnf (cpPrefixIneq n a) acc scaled
        let acc1 := acc.add scaled
        let tail := cpAccumulateLkLoop cnf hn a ha ks acc1
        ⟨lk.1 ++ (comb.1 ++ tail.1),
          by
            rw [cpSpaceValid_append, Bool.and_eq_true]
            refine ⟨lk.2.1, ?_⟩
            rw [lk.2.2.1, cpSpaceValid_append, Bool.and_eq_true]
            exact ⟨comb.2.1, by rw [comb.2.2.1]; exact tail.2.1⟩,
          by
            rw [cpSpaceRun_append, lk.2.2.1, cpSpaceRun_append, comb.2.2.1, tail.2.2.1]
            simp only [List.foldl_cons, hbit, ↓reduceIte, acc1, scaled],
          cpTraceLineSpace_append_le _ lk.1 (comb.1 ++ tail.1) lk.2.2.2 (by
            rw [lk.2.2.1]
            exact cpTraceLineSpace_append_le _ comb.1 tail.1 (Nat.le_trans comb.2.2.2 (by decide))
              (by rw [comb.2.2.1]; exact tail.2.2.2))⟩
      else
        let tail := cpAccumulateLkLoop cnf hn a ha ks acc
        ⟨tail.1, tail.2.1, by
          rw [tail.2.2.1]
          simp only [List.foldl_cons, hbit, Bool.false_eq_true, ↓reduceIte], tail.2.2.2⟩

private theorem foldl_lk_spec {n : Nat} (a : Nat) (todo : List (Fin n)) (acc : CPLineq n) :
    todo.foldl (fun cur k =>
      if Nat.testBit a k.val then cur.add ((cpLkIneq n a k.val).scale (2 ^ k.val)) else cur) acc =
      ⟨fun v => acc.coeffs v +
        intSum todo (fun k =>
          if Nat.testBit a k.val ∧ (v.val = k.val ∨ (k.val < v.val ∧ !Nat.testBit a v.val))
          then (2 ^ k.val : Int) else 0),
       acc.rhs + intSum todo (fun k => if Nat.testBit a k.val then (2 ^ k.val : Int) else 0)⟩ := by
  induction todo generalizing acc with
  | nil =>
      simp only [List.foldl_nil, intSum_nil, Int.add_zero]
  | cons k ks ih =>
      rw [List.foldl_cons]
      if hbit : Nat.testBit a k.val = true then
        simp only [hbit, ↓reduceIte]
        rw [ih]
        dsimp only [CPLineq.add, CPLineq.scale, cpLkIneq]
        congr 1
        · funext v
          rw [intSum_cons]
          if hc : v.val = k.val ∨ (k.val < v.val ∧ !Nat.testBit a v.val) then
            simp only [hbit, hc, and_self, ↓reduceIte, Int.mul_one, Int.natCast_pow, Nat.cast_ofNat]
            omega
          else
            simp only [hbit, hc, and_false, ↓reduceIte, Int.mul_zero, Int.add_zero]
            omega
        · rw [intSum_cons]
          simp only [hbit, ↓reduceIte, Int.mul_one, Int.natCast_pow, Nat.cast_ofNat]
          omega
      else
        have hbf : Nat.testBit a k.val = false := Bool.eq_false_iff.mpr hbit
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        congr 1
        · funext v
          rw [intSum_cons]
          simp only [hbf, Bool.false_eq_true, false_and, ↓reduceIte, Int.zero_add]
        · rw [intSum_cons]
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.zero_add]

private theorem sum_ones_before_le_pow2 (a : Nat) :
    ∀ k : Nat, intSum (List.finRange k) (fun i => if Nat.testBit a i.val then (2 ^ i.val : Int) else 0) ≤
      (2 ^ k : Int) - 1
  | 0 => by simp only [List.finRange_zero, intSum_nil]; decide
  | k + 1 => by
      have hsum := cf_intSum_finRange_succ k
        (fun i => if Nat.testBit a i.val then (2 ^ i.val : Int) else 0)
      have ih := sum_ones_before_le_pow2 a k
      rw [hsum]
      change intSum (List.finRange k) (fun i => if Nat.testBit a i.val then (2 ^ i.val : Int) else 0) +
          (if Nat.testBit a k then (2 ^ k : Int) else 0) ≤ (2 ^ (k + 1) : Int) - 1
      rw [Int.pow_succ']
      cases hbt : Nat.testBit a k
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]
        have hp : (0 : Int) ≤ (2 ^ k : Int) := Int.natCast_nonneg (2 ^ k)
        omega
      · simp only [↓reduceIte]; omega

private theorem finRange_sum_ones_lt {n : Nat} (a : Nat) (v : Fin n) :
    intSum (List.finRange n)
      (fun k => if Nat.testBit a k.val ∧ k.val < v.val then (2 ^ k.val : Int) else 0) ≤
      (2 ^ v.val : Int) - 1 := by
  have hgen : ∀ m : Nat, m ≤ n →
      intSum (List.finRange n) (fun k => if Nat.testBit a k.val ∧ k.val < m then (2 ^ k.val : Int) else 0) =
      intSum (List.finRange m) (fun k => if Nat.testBit a k.val then (2 ^ k.val : Int) else 0) := by
    intro m
    induction m with
    | zero =>
        intro _
        rw [List.finRange_zero, intSum_nil]
        induction (List.finRange n) with
        | nil => exact intSum_nil _
        | cons k ks ih =>
            rw [intSum_cons]
            have h0 : (if Nat.testBit a k.val ∧ k.val < 0 then (2 ^ k.val : Int) else 0) = 0 :=
              ite_eq_right_iff.mpr (fun h => False.elim (Nat.not_lt_zero _ h.2))
            rw [h0, Int.zero_add]
            exact ih
    | succ m ihm =>
        intro hm1
        have hmLt : m < n := hm1
        have hsumSplit := cf_intSum_finRange_succ m
          (fun k => if Nat.testBit a k.val then (2 ^ k.val : Int) else 0)
        have hcongr : intSum (List.finRange n)
            (fun k => if Nat.testBit a k.val ∧ k.val < m + 1 then (2 ^ k.val : Int) else 0) =
            intSum (List.finRange n)
              (fun k => (if Nat.testBit a k.val ∧ k.val < m then (2 ^ k.val : Int) else 0) +
                (if k == ⟨m, hmLt⟩ then (if Nat.testBit a k.val then (2 ^ k.val : Int) else 0) else 0)) := by
          apply intSum_congr
          intro k _
          if hkm : k.val < m then
            have hne : k ≠ ⟨m, hmLt⟩ := fun h => by
              have : k.val = m := congrArg Fin.val h
              omega
            have hkm1 : k.val < m + 1 := by omega
            simp only [hkm, hkm1, and_true, cf_fin_beq_false hne, Bool.false_eq_true, ↓reduceIte,
              Int.add_zero]
          else
            if heq : k.val = m then
              have hkeq : k = ⟨m, hmLt⟩ := Fin.ext heq
              subst hkeq
              simp only [Fin.val_mk, Nat.lt_irrefl, and_false, ↓reduceIte, Nat.lt_succ_self,
                and_true, cf_fin_beq_true rfl, Int.zero_add]
            else
              have h1 : ¬(k.val < m + 1) := by omega
              have hne : k ≠ ⟨m, hmLt⟩ := fun h => heq (congrArg Fin.val h)
              simp only [hkm, h1, and_false, ↓reduceIte, cf_fin_beq_false hne, Bool.false_eq_true,
                Int.add_zero]
        rw [hsumSplit, hcongr, intSum_add, ihm (Nat.le_of_lt hmLt),
          fin_intSum_ite_eq ⟨m, hmLt⟩ (fun k => if Nat.testBit a k.val then (2 ^ k.val : Int) else 0)]
        rfl
  rw [hgen v.val (Nat.le_of_lt v.isLt)]
  exact sum_ones_before_le_pow2 a v.val

private def cpStepTaToTaSucc {n : Nat} (cnf : CNF n) (hn : 0 < n) (a : Nat) (ha : a < 2 ^ n) :
    { steps : List (CPSpaceStep n) //
      cpSpaceValid cnf [cpPrefixIneq n a, cpZerosIneq n a] steps = true ∧
      cpSpaceRun [cpPrefixIneq n a, cpZerosIneq n a] steps = [cpPrefixIneq n (a + 1)] ∧
      cpTraceLineSpace [cpPrefixIneq n a, cpZerosIneq n a] steps ≤ 5 } := by
  let loop := cpAccumulateLkLoop cnf hn a ha (List.finRange n) (cpZerosIneq n a)
  let acc1 := (List.finRange n).foldl (fun cur k =>
    if Nat.testBit a k.val then cur.add ((cpLkIneq n a k.val).scale (2 ^ k.val)) else cur)
    (cpZerosIneq n a)
  have hacc1 : acc1 =
      ⟨fun v => (cpZerosIneq n a).coeffs v +
        intSum (List.finRange n) (fun k =>
          if Nat.testBit a k.val ∧ (v.val = k.val ∨ (k.val < v.val ∧ !Nat.testBit a v.val))
          then (2 ^ k.val : Int) else 0),
       (a + 1 : Int)⟩ := by
    dsimp only [acc1]
    rw [foldl_lk_spec]
    dsimp only [cpZerosIneq]
    congr 1
    rw [← nat_eq_sum_testBit_pow2 n a ha]
    omega
  have hcoeffLe : ∀ v : Fin n, acc1.coeffs v ≤ (2 ^ v.val : Int) := by
    intro v
    rw [hacc1]
    dsimp only [cpZerosIneq]
    if hv : Nat.testBit a v.val = true then
      have hcongr : intSum (List.finRange n)
          (fun k => if Nat.testBit a k.val ∧ (v.val = k.val ∨ (k.val < v.val ∧ !Nat.testBit a v.val))
            then (2 ^ k.val : Int) else 0) =
          intSum (List.finRange n) (fun k => if k == v then (2 ^ k.val : Int) else 0) := by
        apply intSum_congr
        intro k _
        simp only [hv, Bool.not_true, and_false, or_false]
        if heq : k = v then
          subst heq
          simp only [cf_fin_beq_true rfl, ↓reduceIte, hv, Nat.lt_irrefl, false_and, or_false,
            and_self]
        else
          have hne : v.val ≠ k.val := fun h => heq (Fin.ext h.symm)
          simp only [cf_fin_beq_false heq, Bool.false_eq_true, ↓reduceIte, hne, hv,
            Bool.not_true, false_and, or_false, and_false]
      rw [hcongr]
      simp only [hv, ↓reduceIte, Int.zero_add]
      rw [fin_intSum_ite_eq v (fun k => (2 ^ k.val : Int))]
    else
      have hbf : Nat.testBit a v.val = false := Bool.eq_false_iff.mpr hv
      have hcongr : intSum (List.finRange n)
          (fun k => if Nat.testBit a k.val ∧ (v.val = k.val ∨ (k.val < v.val ∧ !Nat.testBit a v.val))
            then (2 ^ k.val : Int) else 0) =
          intSum (List.finRange n)
            (fun k => if Nat.testBit a k.val ∧ k.val < v.val then (2 ^ k.val : Int) else 0) := by
        apply intSum_congr
        intro k _
        if hk1 : Nat.testBit a k.val = true then
          have hne : v.val ≠ k.val := fun h => by
            have : k.val = v.val := h.symm
            rw [this, hbf] at hk1; cases hk1
          simp only [hk1, hbf, hne, Bool.not_false, and_true, false_or, true_and]
        else
          simp only [hk1, Bool.false_eq_true, false_and]
      rw [hcongr]
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hbound := finRange_sum_ones_lt a v
      omega
  let base := [cpPrefixIneq n a]
  have hbaseDist : distinctCount base ≤ 1 := distinctCount_le_length base
  let padTerms : List (Nat × Lit n) :=
    (List.finRange n).map fun i => (Int.toNat ((2 ^ i.val : Int) - acc1.coeffs i), ⟨i, true⟩)
  let pad := cpFoldWeightedLits cnf base padTerms acc1
  have hpadEq : padTerms.foldl (fun cur p => cur.add ((cpLitIneq p.2).scale p.1)) acc1 =
      cpPrefixIneq n (a + 1) := by
    rw [foldl_cpAddTerm_spec]
    dsimp only [cpPrefixIneq]
    congr 1
    · funext w
      rw [intSum_map]
      have hcongr : intSum (List.finRange n)
          (fun i => if (⟨i, true⟩ : Lit n).var == w then
            ((Int.toNat ((2 ^ i.val : Int) - acc1.coeffs i) : Nat) : Int) *
              (if (⟨i, true⟩ : Lit n).sign then 1 else -1) else 0) =
          intSum (List.finRange n)
            (fun i => if i == w then (Int.toNat ((2 ^ i.val : Int) - acc1.coeffs i) : Int) else 0) := by
        apply intSum_congr
        intro i _
        simp only [↓reduceIte, Int.mul_one]
      rw [hcongr, fin_intSum_ite_eq w]
      have hle := hcoeffLe w
      have hto : (Int.toNat ((2 ^ w.val : Int) - acc1.coeffs w) : Int) =
          (2 ^ w.val : Int) - acc1.coeffs w := Int.toNat_of_nonneg (by omega)
      rw [hto]
      omega
    · have hz : intSum padTerms (fun p => if p.2.sign then 0 else (p.1 : Int)) = 0 := by
        rw [intSum_map]
        induction (List.finRange n) with
        | nil => exact intSum_nil _
        | cons i is ih => rw [intSum_cons]; exact (Int.zero_add _).trans ih
      rw [hz, hacc1]
      dsimp only
      omega
  let sDrop : CPSpaceStep n := .erase [1]
  have hsDrop : sDrop.isValid cnf (base ++ [cpPrefixIneq n (a + 1)]) = true := by rfl
  have hrunDrop : sDrop.next (base ++ [cpPrefixIneq n (a + 1)]) = [cpPrefixIneq n (a + 1)] := rfl
  refine ⟨loop.1 ++ (pad.1 ++ [sDrop]), ?_, ?_, ?_⟩
  · rw [cpSpaceValid_append, Bool.and_eq_true]
    refine ⟨loop.2.1, ?_⟩
    rw [loop.2.2.1]
    change cpSpaceValid cnf (base ++ [acc1]) (pad.1 ++ [sDrop]) = true
    rw [cpSpaceValid_append, Bool.and_eq_true]
    refine ⟨pad.2.1, ?_⟩
    rw [pad.2.2.1, hpadEq]
    dsimp only [cpSpaceValid]
    rw [hsDrop]
    rfl
  · rw [cpSpaceRun_append, loop.2.2.1]
    change cpSpaceRun (base ++ [acc1]) (pad.1 ++ [sDrop]) = [cpPrefixIneq n (a + 1)]
    rw [cpSpaceRun_append, pad.2.2.1, hpadEq]
    exact hrunDrop
  · refine cpTraceLineSpace_append_le _ loop.1 (pad.1 ++ [sDrop]) loop.2.2.2 ?_
    rw [loop.2.2.1]
    change cpTraceLineSpace (base ++ [acc1]) (pad.1 ++ [sDrop]) ≤ 5
    refine cpTraceLineSpace_append_le _ pad.1 [sDrop]
      (Nat.le_trans pad.2.2.2 (Nat.le_trans (Nat.add_le_add_right hbaseDist 3) (Nat.le_succ 4))) ?_
    rw [pad.2.2.1, hpadEq]
    apply cpTraceLineSpace_le_of_length
    intro m hm
    dsimp only [cpSpaceTrace] at hm
    rw [hrunDrop] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact Nat.le_trans (Nat.le_refl 2) (Nat.le_add_right 2 3)
    · exact Nat.le_trans (Nat.le_refl 1) (Nat.le_add_right 1 4)

private theorem testBit_two_pow_sub_one {n i : Nat} (hi : i < n) :
    Nat.testBit (2 ^ n - 1) i = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      have hdiv : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by
        have hp : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
        rw [Nat.pow_succ]
        omega
      have hodd : (2 ^ (n + 1) - 1) % 2 = 1 := by
        have hp : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
        rw [Nat.pow_succ]
        omega
      cases i with
      | zero =>
          simp [Nat.testBit_zero, hodd]
      | succ i' =>
          rw [Nat.testBit_succ, hdiv]
          exact ih (by omega)

private def cpSweepPrefixAux {n : Nat} (cnf : CNF n) (hunsat : cnf.Unsatisfiable) (hn : 0 < n) :
    ∀ (rem a : Nat), a + rem + 1 = 2 ^ n →
      { steps : List (CPSpaceStep n) //
        cpSpaceValid cnf [cpPrefixIneq n a] steps = true ∧
        (∃ l ∈ cpSpaceRun [cpPrefixIneq n a] steps, l.isContradiction = true) ∧
        cpTraceLineSpace [cpPrefixIneq n a] steps ≤ 5 }
  | 0, a, hsum =>
      have haEq : a = 2 ^ n - 1 := by omega
      let phI := cpDeriveAssignFromT cnf hunsat a
      let phZ := cpClaim1Zeros cnf hn a (by omega)
      let contra : CPLineq n := cpZerosIneq n a
      have hcontra : contra.isContradiction = true := by
        simp only [contra, cpZerosIneq, CPLineq.isContradiction, Bool.and_eq_true,
          List.all_eq_true, beq_iff_eq, decide_eq_true_eq]
        refine ⟨fun v _ => ?_, by omega⟩
        rw [haEq, testBit_two_pow_sub_one v.isLt]
        rfl
      ⟨phI.1 ++ phZ.1,
        by
          rw [cpSpaceValid_append, Bool.and_eq_true]
          exact ⟨phI.2.1, by rw [phI.2.2.1]; exact phZ.2.1⟩,
        ⟨contra, by rw [cpSpaceRun_append, phI.2.2.1, phZ.2.2.1]; simp [contra], hcontra⟩,
        cpTraceLineSpace_append_le _ phI.1 phZ.1 (le_trans phI.2.2.2 (by omega))
          (by rw [phI.2.2.1]; exact le_trans phZ.2.2.2 (by omega))⟩
  | rem + 1, a, hsum =>
      have ha : a < 2 ^ n := by omega
      let phI := cpDeriveAssignFromT cnf hunsat a
      let phZ := cpClaim1Zeros cnf hn a ha
      let phStep := cpStepTaToTaSucc cnf hn a ha
      let tail := cpSweepPrefixAux cnf hunsat hn rem (a + 1) (by omega)
      ⟨phI.1 ++ (phZ.1 ++ (phStep.1 ++ tail.1)),
        by
          rw [cpSpaceValid_append, Bool.and_eq_true]
          refine ⟨phI.2.1, ?_⟩
          rw [phI.2.2.1, cpSpaceValid_append, Bool.and_eq_true]
          refine ⟨phZ.2.1, ?_⟩
          rw [phZ.2.2.1, cpSpaceValid_append, Bool.and_eq_true]
          exact ⟨phStep.2.1, by rw [phStep.2.2.1]; exact tail.2.1⟩,
        by
          rw [cpSpaceRun_append, phI.2.2.1, cpSpaceRun_append, phZ.2.2.1,
            cpSpaceRun_append, phStep.2.2.1]
          exact tail.2.2.1,
        cpTraceLineSpace_append_le _ phI.1 _ (le_trans phI.2.2.2 (by omega)) (by
          rw [phI.2.2.1]
          refine cpTraceLineSpace_append_le _ phZ.1 _ (le_trans phZ.2.2.2 (by omega)) ?_
          rw [phZ.2.2.1]
          exact cpTraceLineSpace_append_le _ phStep.1 tail.1 phStep.2.2.2
            (by rw [phStep.2.2.1]; exact tail.2.2.2))⟩

private def cpZeroDimCase (cnf : CNF 0) (hunsat : cnf.Unsatisfiable) :
    { π : CPSpaceProof cnf // cpLineSpace π ≤ 5 } :=
  let ρ : Assignment 0 := fun v => False.elim (Nat.not_lt_zero _ v.isLt)
  match hf : cnf.find? (fun c => !c.eval ρ) with
  | none =>
      False.elim (by
        obtain ⟨c, hcMem, _⟩ := falsified_clause_exists hunsat ρ
        have hn := List.find?_eq_none.mp hf c hcMem
        have hfalse : c.eval ρ = false := by
          cases c with
          | nil => rfl
          | cons lt _ => exact False.elim (Nat.not_lt_zero _ lt.var.isLt)
        rw [hfalse] at hn
        exact absurd rfl hn)
  | some c =>
      have hcMem : c ∈ cnf := List.mem_of_find?_eq_some hf
      have hcNil : c = [] := by
        cases c with
        | nil => rfl
        | cons lt _ => exact False.elim (Nat.not_lt_zero _ lt.var.isLt)
      let sAx : CPSpaceStep 0 := .axiomClause []
      have hsAx : sAx.isValid cnf [] = true := decide_eq_true (hcNil ▸ hcMem)
      let proof : CPSpaceProof cnf :=
        { steps := [sAx]
          valid := by dsimp only [cpSpaceValid]; rw [hsAx]; rfl
          derives_contra := ⟨clauseToCPLineq [],
            by dsimp only [cpSpaceRun, sAx, CPSpaceStep.next]; exact List.mem_cons_self,
            by
              dsimp only [CPLineq.isContradiction, clauseToCPLineq]
              change ((List.finRange 0).all (fun _ => (0 : Int) == 0)) && decide ((1 : Int) > 0) = true
              rw [List.finRange_zero]
              rfl⟩ }
      ⟨proof, by
        change cpTraceLineSpace [] [sAx] ≤ 5
        apply cpTraceLineSpace_le_of_length
        intro m hm
        dsimp only [cpSpaceTrace, sAx, CPSpaceStep.next] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> decide⟩

/-- **Universal Constant `≤ 5` Line-Space Completeness for Cutting Planes (GPT15/17 Theorem 5,
100% choice-free `[propext, Quot.sound]`):**
Every unsatisfiable CNF formula `cnf : CNF n` admits a constructive `CPSpaceProof cnf`
blackboard refutation of line space `cpLineSpace π ≤ 5`. -/
def cp_constant_five_line_space_completeness :
    ∀ {n : Nat} {cnf : CNF n}, cnf.Unsatisfiable →
      { π : CPSpaceProof cnf // cpLineSpace π ≤ 5 }
  | 0, cnf, hunsat => cpZeroDimCase cnf hunsat
  | m + 1, cnf, hunsat =>
      let n := m + 1
      have hnPos : 0 < n := Nat.succ_pos m
      have hpowPos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
      let init := cpDeriveInitialT0 cnf hnPos
      let sweep := cpSweepPrefixAux cnf hunsat hnPos (2 ^ n - 1) 0
        (by rw [Nat.zero_add]; exact Nat.sub_add_cancel hpowPos)
      let proof : CPSpaceProof cnf :=
        { steps := init.1 ++ sweep.1
          valid := by
            rw [cpSpaceValid_append, Bool.and_eq_true]
            exact ⟨init.2.1, by rw [init.2.2.1]; exact sweep.2.1⟩
          derives_contra := by
            rw [cpSpaceRun_append, init.2.2.1]
            exact sweep.2.2.1 }
      ⟨proof, by
        dsimp only [cpLineSpace]
        exact cpTraceLineSpace_append_le [] init.1 sweep.1 (le_trans init.2.2.2 (by omega))
          (by rw [init.2.2.1]; exact sweep.2.2.2)⟩

/-! ## Section 3: Polynomial Length, `O(log n)` Line Space & Small Coefficients for `PHP_n` -/

/-- Maximum absolute integer coefficient across all variables of a `CPLineq n`. -/
def cpMaxCoeff {n : Nat} (l : CPLineq n) : Nat :=
  (List.finRange n).foldl (fun m v => max m (Int.natAbs (l.coeffs v))) 0

/-- Maximum absolute integer coefficient across an entire `cpSpaceTrace`. -/
def cpTraceMaxCoeff {n : Nat} (cfg : List (CPLineq n)) (steps : List (CPSpaceStep n)) : Nat :=
  (cpSpaceTrace cfg steps).foldl
    (fun m c => max m (c.foldl (fun mc l => max mc (cpMaxCoeff l)) 0)) 0

private theorem cpMaxCoeff_le {n : Nat} (l : CPLineq n) (B : Nat)
    (h : ∀ v : Fin n, Int.natAbs (l.coeffs v) ≤ B) :
    cpMaxCoeff l ≤ B := by
  dsimp only [cpMaxCoeff]
  have haux : ∀ (xs : List (Fin n)) (init : Nat),
      init ≤ B → (∀ v ∈ xs, Int.natAbs (l.coeffs v) ≤ B) →
      xs.foldl (fun m v => max m (Int.natAbs (l.coeffs v))) init ≤ B := by
    intro xs
    induction xs with
    | nil => intro init hinit _; exact hinit
    | cons x xs ih =>
        intro init hinit hall
        exact ih (max init (Int.natAbs (l.coeffs x)))
          (max_le hinit (hall x List.mem_cons_self))
          (fun v hv => hall v (List.mem_cons_of_mem x hv))
  exact haux (List.finRange n) 0 (Nat.zero_le B) (fun v _ => h v)

private theorem cpCfgMaxCoeff_le {n : Nat} (cfg : List (CPLineq n)) (B : Nat)
    (h : ∀ l ∈ cfg, cpMaxCoeff l ≤ B) :
    cfg.foldl (fun mc l => max mc (cpMaxCoeff l)) 0 ≤ B := by
  have haux : ∀ (xs : List (CPLineq n)) (init : Nat),
      init ≤ B → (∀ l ∈ xs, cpMaxCoeff l ≤ B) →
      xs.foldl (fun mc l => max mc (cpMaxCoeff l)) init ≤ B := by
    intro xs
    induction xs with
    | nil => intro init hinit _; exact hinit
    | cons x xs ih =>
        intro init hinit hall
        exact ih (max init (cpMaxCoeff x))
          (max_le hinit (hall x List.mem_cons_self))
          (fun l hl => hall l (List.mem_cons_of_mem x hl))
  exact haux cfg 0 (Nat.zero_le B) h

private theorem cpTraceMaxCoeff_le {n : Nat} (cfg : List (CPLineq n))
    (steps : List (CPSpaceStep n)) (B : Nat)
    (h : ∀ m ∈ cpSpaceTrace cfg steps, ∀ l ∈ m, cpMaxCoeff l ≤ B) :
    cpTraceMaxCoeff cfg steps ≤ B := by
  dsimp only [cpTraceMaxCoeff]
  have haux : ∀ (xs : List (List (CPLineq n))) (init : Nat),
      init ≤ B → (∀ m ∈ xs, ∀ l ∈ m, cpMaxCoeff l ≤ B) →
      xs.foldl (fun acc m => max acc (m.foldl (fun mc l => max mc (cpMaxCoeff l)) 0)) init ≤ B := by
    intro xs
    induction xs with
    | nil => intro init hinit _; exact hinit
    | cons x xs ih =>
        intro init hinit hall
        exact ih (max init (x.foldl (fun mc l => max mc (cpMaxCoeff l)) 0))
          (max_le hinit (cpCfgMaxCoeff_le x B (hall x List.mem_cons_self)))
          (fun m hm => hall m (List.mem_cons_of_mem x hm))
  exact haux (cpSpaceTrace cfg steps) 0 (Nat.zero_le B) h

private theorem cpTraceMaxCoeff_append_le {n : Nat} (cfg : List (CPLineq n))
    (s₁ s₂ : List (CPSpaceStep n)) {B : Nat}
    (h1 : cpTraceMaxCoeff cfg s₁ ≤ B)
    (h2 : cpTraceMaxCoeff (cpSpaceRun cfg s₁) s₂ ≤ B) :
    cpTraceMaxCoeff cfg (s₁ ++ s₂) ≤ B := by
  have hmem : ∀ (xs : List (List (CPLineq n))) {m : List (CPLineq n)}, m ∈ xs →
      ∀ init : Nat, m.foldl (fun mc l => max mc (cpMaxCoeff l)) 0 ≤
        xs.foldl (fun acc c => max acc (c.foldl (fun mc l => max mc (cpMaxCoeff l)) 0)) init := by
    intro xs
    induction xs with
    | nil => intro _ hm; cases hm
    | cons x xs ih =>
        intro m hm init
        have hinit : ∀ (ys : List (List (CPLineq n))) (a : Nat),
            a ≤ ys.foldl (fun acc c => max acc (c.foldl (fun mc l => max mc (cpMaxCoeff l)) 0)) a := by
          intro ys
          induction ys with
          | nil => intro a; exact le_refl a
          | cons y ys ihy =>
              intro a
              exact le_trans (le_max_left _ _) (ihy _)
        rcases List.mem_cons.mp hm with rfl | hrest
        · exact le_trans (le_max_right _ _) (hinit xs _)
        · exact ih hrest _
  have hall : ∀ m ∈ cpSpaceTrace cfg (s₁ ++ s₂), ∀ l ∈ m, cpMaxCoeff l ≤ B := by
    intro m hm l hl
    have hc : m.foldl (fun mc x => max mc (cpMaxCoeff x)) 0 ≤ B := by
      rcases mem_cpSpaceTrace_append cfg s₁ s₂ hm with hL | hR
      · exact le_trans (hmem (cpSpaceTrace cfg s₁) hL 0) h1
      · exact le_trans (hmem (cpSpaceTrace (cpSpaceRun cfg s₁) s₂) hR 0) h2
    have hmemC : ∀ (ys : List (CPLineq n)) {x : CPLineq n}, x ∈ ys → ∀ init : Nat,
        cpMaxCoeff x ≤ ys.foldl (fun mc z => max mc (cpMaxCoeff z)) init := by
      intro ys
      induction ys with
      | nil => intro _ hx; cases hx
      | cons y ys ih =>
          intro x hx init
          have hinitC : ∀ (zs : List (CPLineq n)) (a : Nat),
              a ≤ zs.foldl (fun mc z => max mc (cpMaxCoeff z)) a := by
            intro zs
            induction zs with
            | nil => intro a; exact le_refl a
            | cons z zs ihz => intro a; exact le_trans (le_max_left _ _) (ihz _)
          rcases List.mem_cons.mp hx with rfl | hrest
          · exact le_trans (le_max_right _ _) (hinitC ys _)
          · exact ih hrest _
    exact le_trans (hmemC m hl 0) hc
  exact cpTraceMaxCoeff_le cfg (s₁ ++ s₂) B hall

private def cpScaleKeepBounded {n B : Nat} (cnf : CNF n) (base : List (CPLineq n))
    (acc : CPLineq n) (k : Nat) (hbLen : base.length ≤ 1)
    (hb : ∀ l ∈ base, cpMaxCoeff l ≤ B) (hacc : cpMaxCoeff acc ≤ B)
    (hsc : cpMaxCoeff (acc.scale k) ≤ B) :
    { steps : List (CPSpaceStep n) //
      cpSpaceValid cnf (base ++ [acc]) steps = true ∧
      cpSpaceRun (base ++ [acc]) steps = base ++ [acc.scale k] ∧
      cpTraceLineSpace (base ++ [acc]) steps ≤ 3 ∧
      steps.length ≤ 2 ∧
      cpTraceMaxCoeff (base ++ [acc]) steps ≤ B } := by
  let cfg := base ++ [acc]
  let target := acc.scale k
  let s1 : CPSpaceStep n := .scale k base.length
  have hs1 : s1.isValid cnf cfg = true := by
    simp only [s1, CPSpaceStep.isValid, decide_eq_true_eq, cfg,
      List.length_append, List.length_singleton]
    omega
  let cfg1 := cfg ++ [target]
  have hcfg1 : s1.next cfg = cfg1 := by
    dsimp only [s1, CPSpaceStep.next, cfg1, cfg, target]
    have hget : (base ++ [acc]).getD base.length (.zero n) = acc := by
      simpa only [List.append_nil] using cf_getD_append_self base acc [] (.zero n)
    rw [hget]
  let keep := List.range base.length ++ [base.length + 1]
  let s2 : CPSpaceStep n := .erase keep
  have hs2 : s2.isValid cnf cfg1 = true := by
    simp only [s2, CPSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨cf_nodup_range_snoc base.length (base.length + 1) (by omega), fun i hi => ?_⟩
    simp only [cfg1, cfg, List.length_append, List.length_singleton]
    rcases List.mem_append.mp hi with h1 | h2
    · rw [List.mem_range] at h1; omega
    · simp only [List.mem_singleton] at h2; omega
  have hcfg2 : s2.next cfg1 = base ++ [target] := by
    dsimp only [s2, CPSpaceStep.next, keep]
    have := cf_map_range_snoc_getD base [acc] target (.zero n) (base.length + 1) (by simp)
    simpa only [cfg1, cfg, List.append_assoc] using this
  refine ⟨[s1, s2], ?_, ?_, ?_, by simp, ?_⟩
  · dsimp only [cpSpaceValid]; rw [hs1, hcfg1, hs2]; rfl
  · dsimp only [cpSpaceRun]; rw [hcfg1, hcfg2]
  · apply cpTraceLineSpace_le_of_length
    intro m hm
    dsimp only [cpSpaceTrace] at hm
    rw [hcfg1, hcfg2] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;>
      simp only [cfg1, cfg, List.length_append, List.length_singleton] <;> omega
  · apply cpTraceMaxCoeff_le
    intro m hm l hl
    dsimp only [cpSpaceTrace] at hm
    rw [hcfg1, hcfg2] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · rcases List.mem_append.mp hl with h1 | h2
      · exact hb l h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hacc
    · rcases List.mem_append.mp hl with h1 | h2
      · rcases List.mem_append.mp h1 with h11 | h12
        · exact hb l h11
        · simp only [List.mem_singleton] at h12; subst h12; exact hacc
      · simp only [List.mem_singleton] at h2; subst h2; exact hsc
    · rcases List.mem_append.mp hl with h1 | h2
      · exact hb l h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hsc

private def cpDivKeepBounded {n B : Nat} (cnf : CNF n) (base : List (CPLineq n))
    (acc target : CPLineq n) (d : Nat) (hd : 0 < d)
    (hdiv : ∀ v ∈ List.finRange n, acc.coeffs v % (d : Int) = 0)
    (htarg : acc.div d = target) (hbLen : base.length ≤ 1)
    (hb : ∀ l ∈ base, cpMaxCoeff l ≤ B) (hacc : cpMaxCoeff acc ≤ B)
    (htg : cpMaxCoeff target ≤ B) :
    { steps : List (CPSpaceStep n) //
      cpSpaceValid cnf (base ++ [acc]) steps = true ∧
      cpSpaceRun (base ++ [acc]) steps = base ++ [target] ∧
      cpTraceLineSpace (base ++ [acc]) steps ≤ 3 ∧
      steps.length ≤ 2 ∧
      cpTraceMaxCoeff (base ++ [acc]) steps ≤ B } := by
  let cfg := base ++ [acc]
  let s1 : CPSpaceStep n := .div d base.length
  have hs1 : s1.isValid cnf cfg = true := by
    simp only [s1, CPSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      beq_iff_eq, cfg, List.length_append, List.length_singleton]
    refine ⟨⟨by omega, hd⟩, fun v hv => ?_⟩
    have hget : (base ++ [acc]).getD base.length (.zero n) = acc := by
      simpa only [List.append_nil] using cf_getD_append_self base acc [] (.zero n)
    rw [hget]
    exact hdiv v hv
  let cfg1 := cfg ++ [target]
  have hcfg1 : s1.next cfg = cfg1 := by
    dsimp only [s1, CPSpaceStep.next, cfg1, cfg]
    have hget : (base ++ [acc]).getD base.length (.zero n) = acc := by
      simpa only [List.append_nil] using cf_getD_append_self base acc [] (.zero n)
    rw [hget, htarg]
  let keep := List.range base.length ++ [base.length + 1]
  let s2 : CPSpaceStep n := .erase keep
  have hs2 : s2.isValid cnf cfg1 = true := by
    simp only [s2, CPSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨cf_nodup_range_snoc base.length (base.length + 1) (by omega), fun i hi => ?_⟩
    simp only [cfg1, cfg, List.length_append, List.length_singleton]
    rcases List.mem_append.mp hi with h1 | h2
    · rw [List.mem_range] at h1; omega
    · simp only [List.mem_singleton] at h2; omega
  have hcfg2 : s2.next cfg1 = base ++ [target] := by
    dsimp only [s2, CPSpaceStep.next, keep]
    have := cf_map_range_snoc_getD base [acc] target (.zero n) (base.length + 1) (by simp)
    simpa only [cfg1, cfg, List.append_assoc] using this
  refine ⟨[s1, s2], ?_, ?_, ?_, by simp, ?_⟩
  · dsimp only [cpSpaceValid]; rw [hs1, hcfg1, hs2]; rfl
  · dsimp only [cpSpaceRun]; rw [hcfg1, hcfg2]
  · apply cpTraceLineSpace_le_of_length
    intro m hm
    dsimp only [cpSpaceTrace] at hm
    rw [hcfg1, hcfg2] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;>
      simp only [cfg1, cfg, List.length_append, List.length_singleton] <;> omega
  · apply cpTraceMaxCoeff_le
    intro m hm l hl
    dsimp only [cpSpaceTrace] at hm
    rw [hcfg1, hcfg2] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · rcases List.mem_append.mp hl with h1 | h2
      · exact hb l h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hacc
    · rcases List.mem_append.mp hl with h1 | h2
      · rcases List.mem_append.mp h1 with h11 | h12
        · exact hb l h11
        · simp only [List.mem_singleton] at h12; subst h12; exact hacc
      · simp only [List.mem_singleton] at h2; subst h2; exact htg
    · rcases List.mem_append.mp hl with h1 | h2
      · exact hb l h1
      · simp only [List.mem_singleton] at h2; subst h2; exact htg

private def cpAddGeneratedInto {n B : Nat} (cnf : CNF n) (base : List (CPLineq n))
    (acc prem : CPLineq n) (sPrem : CPSpaceStep n)
    (hsPrem : sPrem.isValid cnf (base ++ [acc]) = true ∧
      sPrem.next (base ++ [acc]) = (base ++ [acc]) ++ [prem])
    (hbLen : base.length ≤ 1)
    (hba : ∀ l ∈ base ++ [acc], cpMaxCoeff l ≤ B)
    (hprem : cpMaxCoeff prem ≤ B)
    (hsum : cpMaxCoeff (acc.add prem) ≤ B) :
    { steps : List (CPSpaceStep n) //
      cpSpaceValid cnf (base ++ [acc]) steps = true ∧
      cpSpaceRun (base ++ [acc]) steps = base ++ [acc.add prem] ∧
      cpTraceLineSpace (base ++ [acc]) steps ≤ 4 ∧
      steps.length = 3 ∧
      cpTraceMaxCoeff (base ++ [acc]) steps ≤ B } := by
  let cfg := base ++ [acc]
  let cfg1 := cfg ++ [prem]
  let sum := acc.add prem
  let sAdd : CPSpaceStep n := .add base.length (base.length + 1)
  have hsAdd : sAdd.isValid cnf cfg1 = true := by
    simp only [sAdd, CPSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq, cfg1, cfg,
      List.length_append, List.length_singleton]
    omega
  let cfg2 := cfg1 ++ [sum]
  have hcfg2 : sAdd.next cfg1 = cfg2 := by
    dsimp only [sAdd, CPSpaceStep.next, cfg2, cfg1, cfg, sum]
    have hg1 : ((base ++ [acc]) ++ [prem]).getD base.length (.zero n) = acc := by
      simpa only [List.append_assoc, List.singleton_append] using
        cf_getD_append_self base acc [prem] (.zero n)
    have hg2 : ((base ++ [acc]) ++ [prem]).getD (base.length + 1) (.zero n) = prem := by
      have hlen : (base ++ [acc]).length = base.length + 1 := by simp
      rw [← hlen]
      simpa only [List.append_nil] using cf_getD_append_self (base ++ [acc]) prem [] (.zero n)
    rw [hg1, hg2]
  let keep := List.range base.length ++ [base.length + 2]
  let sEr : CPSpaceStep n := .erase keep
  have hsEr : sEr.isValid cnf cfg2 = true := by
    simp only [sEr, CPSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨cf_nodup_range_snoc base.length (base.length + 2) (by omega), fun i hi => ?_⟩
    simp only [cfg2, cfg1, cfg, List.length_append, List.length_singleton]
    rcases List.mem_append.mp hi with h1 | h2
    · rw [List.mem_range] at h1; omega
    · simp only [List.mem_singleton] at h2; omega
  have hcfg3 : sEr.next cfg2 = base ++ [sum] := by
    dsimp only [sEr, CPSpaceStep.next, keep, cfg2, cfg1, cfg]
    have := cf_map_range_snoc_getD base [acc, prem] sum (.zero n) (base.length + 2) (by simp)
    simpa only [List.append_assoc, List.singleton_append] using this
  refine ⟨[sPrem, sAdd, sEr], ?_, ?_, ?_, rfl, ?_⟩
  · dsimp only [cpSpaceValid]
    rw [hsPrem.1, hsPrem.2, hsAdd, hcfg2, hsEr]
    rfl
  · dsimp only [cpSpaceRun]
    rw [hsPrem.2, hcfg2, hcfg3]
  · apply cpTraceLineSpace_le_of_length
    intro m hm
    dsimp only [cpSpaceTrace] at hm
    rw [hsPrem.2, hcfg2, hcfg3] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · simp only [cfg, List.length_append, List.length_singleton]; omega
    · simp only [cfg1, cfg, List.length_append, List.length_singleton]; omega
    · simp only [cfg2, cfg1, cfg, List.length_append, List.length_singleton]; omega
    · simp only [List.length_append, List.length_singleton]; omega
  · apply cpTraceMaxCoeff_le
    intro m hm l hl
    dsimp only [cpSpaceTrace] at hm
    rw [hsPrem.2, hcfg2, hcfg3] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact hba l hl
    · rcases List.mem_append.mp hl with h1 | h2
      · exact hba l h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hprem
    · rcases List.mem_append.mp hl with h1 | h2
      · rcases List.mem_append.mp h1 with h11 | h12
        · exact hba l h11
        · simp only [List.mem_singleton] at h12; subst h12; exact hprem
      · simp only [List.mem_singleton] at h2; subst h2; exact hsum
    · rcases List.mem_append.mp hl with h1 | h2
      · exact hba l (List.mem_append_left _ h1)
      · simp only [List.mem_singleton] at h2; subst h2; exact hsum

private def phpPrefixHoleIneq (n m : Nat) : CPLineq ((n + 1) * n) :=
  ⟨fun v => if (decodePhpVar n v).2.val < m then -1 else 0, -(m : Int)⟩

private def phpHoleAtMostIneq (n r : Nat) (j : Fin n) : CPLineq ((n + 1) * n) :=
  ⟨fun v => if (decodePhpVar n v).2 = j ∧ (decodePhpVar n v).1.val ≤ r then -1 else 0, -1⟩

private def phpRemPigeonIneq (n r : Nat) : CPLineq ((n + 1) * n) :=
  ⟨fun v => if r ≤ (decodePhpVar n v).1.val then -1 else 0, -(n : Int) + (r : Int)⟩

private theorem decodePhpVar_phpVar (n : Nat) (i : Fin (n + 1)) (j : Fin n) :
    decodePhpVar n (phpVar n i j) = (i, j) := by
  revert i j
  cases n with
  | zero => intro _ j; exact False.elim (Nat.not_lt_zero _ j.isLt)
  | succ m =>
      intro i j
      have hjLt : j.val < m + 1 := j.isLt
      have hval : (phpVar (m + 1) i j).val = i.val * (m + 1) + j.val := rfl
      ext
      · change (phpVar (m + 1) i j).val / (m + 1) = i.val
        rw [hval, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos m),
          Nat.div_eq_of_lt hjLt, Nat.zero_add]
      · change (phpVar (m + 1) i j).val % (m + 1) = j.val
        rw [hval, Nat.mul_comm i.val (m + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hjLt]

private theorem phpVar_eq_iff (n : Nat) (v : Fin ((n + 1) * n)) (i : Fin (n + 1)) (j : Fin n) :
    v = phpVar n i j ↔ (decodePhpVar n v).1 = i ∧ (decodePhpVar n v).2 = j := by
  constructor
  · intro hv; subst hv; rw [decodePhpVar_phpVar]; exact ⟨rfl, rfl⟩
  · intro ⟨h1, h2⟩; rw [← phpVar_decodePhpVar n v, h1, h2]

private theorem phpVar_inj (n : Nat) {i₁ i₂ : Fin (n + 1)} {j₁ j₂ : Fin n}
    (h : phpVar n i₁ j₁ = phpVar n i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hdec := congrArg (decodePhpVar n) h
  rw [decodePhpVar_phpVar, decodePhpVar_phpVar] at hdec
  exact Prod.mk.inj hdec

private theorem clauseToCPLineq_phpInjectivity (n : Nat) {i₁ i₂ : Fin (n + 1)}
    (hne : i₁ ≠ i₂) (j : Fin n) :
    clauseToCPLineq (phpInjectivityClause n i₁ i₂ j) =
      ⟨fun v => if (v == phpVar n i₁ j) || (v == phpVar n i₂ j) then -1 else 0, -1⟩ := by
  have hvNe : phpVar n i₁ j ≠ phpVar n i₂ j := fun heq => hne (phpVar_inj n heq).1
  dsimp only [clauseToCPLineq, phpInjectivityClause]
  congr 1
  · funext v
    rw [intSum_cons, intSum_cons, intSum_nil]
    by_cases h1 : v = phpVar n i₁ j
    · subst h1
      have h2 : (phpVar n i₁ j == phpVar n i₂ j) = false := beq_false_of_ne hvNe
      have h2' : (phpVar n i₂ j == phpVar n i₁ j) = false := beq_false_of_ne (Ne.symm hvNe)
      simp [beq_self_eq_true, h2, h2']
    · by_cases h2 : v = phpVar n i₂ j
      · subst h2
        have h1' : (phpVar n i₁ j == phpVar n i₂ j) = false := beq_false_of_ne hvNe
        have h1'' : (phpVar n i₂ j == phpVar n i₁ j) = false := beq_false_of_ne (Ne.symm hvNe)
        simp [beq_self_eq_true, h1', h1'']
      · have hb1 : (phpVar n i₁ j == v) = false := beq_false_of_ne (Ne.symm h1)
        have hb2 : (phpVar n i₂ j == v) = false := beq_false_of_ne (Ne.symm h2)
        have hb1' : (v == phpVar n i₁ j) = false := beq_false_of_ne h1
        have hb2' : (v == phpVar n i₂ j) = false := beq_false_of_ne h2
        simp [hb1, hb2, hb1', hb2']

private theorem clauseToCPLineq_phpTotality (n : Nat) (i : Fin (n + 1)) :
    clauseToCPLineq (phpTotalityClause n i) =
      ⟨fun v => if (decodePhpVar n v).1 = i then 1 else 0, 1⟩ := by
  dsimp only [clauseToCPLineq, phpTotalityClause]
  congr 1
  · funext v
    rw [intSum_map]
    have hcongr : intSum (List.finRange n)
        (fun j => if (⟨phpVar n i j, true⟩ : Lit ((n + 1) * n)).var == v then
          (if (⟨phpVar n i j, true⟩ : Lit ((n + 1) * n)).sign then 1 else -1) else 0) =
        intSum (List.finRange n)
          (fun j => if j == (decodePhpVar n v).2 then
            (if (decodePhpVar n v).1 = i then (1 : Int) else 0) else 0) := by
      apply intSum_congr
      intro j _
      by_cases hi : (decodePhpVar n v).1 = i
      · by_cases hj : j = (decodePhpVar n v).2
        · have hv : phpVar n i j = v := (phpVar_eq_iff n v i j).mpr ⟨hi, hj.symm⟩ |>.symm
          have hbj : (j == (decodePhpVar n v).2) = true := beq_iff_eq.mpr hj
          have hbv : (phpVar n i j == v) = true := beq_iff_eq.mpr hv
          simp [hi, hbj, hbv]
        · have hne : phpVar n i j ≠ v := fun heq => hj ((phpVar_eq_iff n v i j).mp heq.symm).2.symm
          simp [hi, beq_false_of_ne hj, beq_false_of_ne hne]
      · have hne : phpVar n i j ≠ v := fun heq => hi ((phpVar_eq_iff n v i j).mp heq.symm).1
        simp [hi, beq_false_of_ne hne]
    rw [hcongr, fin_intSum_ite_eq (decodePhpVar n v).2
      (fun _ => if (decodePhpVar n v).1 = i then (1 : Int) else 0)]
  · have hz : intSum ((List.finRange n).map fun j => (⟨phpVar n i j, true⟩ : Lit ((n + 1) * n)))
        (fun lt => if lt.sign then 0 else 1) = 0 := by
      rw [intSum_map]
      induction (List.finRange n) with
      | nil => exact intSum_nil _
      | cons j js ih => rw [intSum_cons]; exact (Int.zero_add _).trans ih
    rw [hz]; rfl

private def phpHoleInjAcc (n r k : Nat) (j : Fin n) : CPLineq ((n + 1) * n) :=
  ⟨fun v =>
    (if (decodePhpVar n v).2 = j ∧ (decodePhpVar n v).1.val ≤ r
     then -((r + 1 : Nat) : Int) else 0) +
    (if (decodePhpVar n v).2 = j ∧ (decodePhpVar n v).1.val < k then -1 else 0) +
    (if (decodePhpVar n v).2 = j ∧ (decodePhpVar n v).1.val = r + 1 then -(k : Int) else 0),
   -((r + 1 : Nat) : Int) - (k : Int)⟩

private def phpHoleAddInjStep (n r : Nat) (hr : r < n) (j : Fin n)
    (base : List (CPLineq ((n + 1) * n))) (hbLen : base.length ≤ 1)
    (hbCoeff : ∀ l ∈ base, cpMaxCoeff l ≤ n + 1)
    (k : Nat) (hk : k + 1 ≤ r + 1) :
    { step : List (CPSpaceStep ((n + 1) * n)) //
      cpSpaceValid (phpCNF n) (base ++ [phpHoleInjAcc n r k j]) step = true ∧
      cpSpaceRun (base ++ [phpHoleInjAcc n r k j]) step = base ++ [phpHoleInjAcc n r (k + 1) j] ∧
      cpTraceLineSpace (base ++ [phpHoleInjAcc n r k j]) step ≤ 4 ∧
      step.length ≤ 3 ∧
      cpTraceMaxCoeff (base ++ [phpHoleInjAcc n r k j]) step ≤ n + 1 } := by
  have hkr : k < r + 1 := hk
  let i₁ : Fin (n + 1) := ⟨k, by omega⟩
  let i₂ : Fin (n + 1) := ⟨r + 1, by omega⟩
  have hlt : i₁.val < i₂.val := hkr
  have hne : i₁ ≠ i₂ := fun heq => Nat.ne_of_lt hlt (congrArg Fin.val heq)
  let cInj := phpInjectivityClause n i₁ i₂ j
  have hcMem : cInj ∈ phpCNF n := phpInjectivityClause_mem_phpCNF hlt j
  let prem := clauseToCPLineq cInj
  let accPrev := phpHoleInjAcc n r k j
  let accNext := phpHoleInjAcc n r (k + 1) j
  have hpremEq : prem =
      ⟨fun v => if (v == phpVar n i₁ j) || (v == phpVar n i₂ j) then -1 else 0, -1⟩ :=
    clauseToCPLineq_phpInjectivity n hne j
  have hsumEq : accPrev.add prem = accNext := by
    rw [hpremEq]
    dsimp only [CPLineq.add, accPrev, accNext, phpHoleInjAcc]
    congr 1
    · funext v
      by_cases hv1 : v = phpVar n i₁ j
      · have hdec1 := (phpVar_eq_iff n v i₁ j).mp hv1
        have hv1Eq : (decodePhpVar n v).1.val = k := congrArg Fin.val hdec1.1
        have hbv1 : (v == phpVar n i₁ j) = true := beq_iff_eq.mpr hv1
        simp [hbv1, hdec1.2, hv1Eq, hkr, Nat.le_of_lt hkr]
        omega
      · by_cases hv2 : v = phpVar n i₂ j
        · have hdec2 := (phpVar_eq_iff n v i₂ j).mp hv2
          have hv2Eq : (decodePhpVar n v).1.val = r + 1 := congrArg Fin.val hdec2.1
          have hbv2 : (v == phpVar n i₂ j) = true := beq_iff_eq.mpr hv2
          simp [hbv2, hdec2.2, hv2Eq]
          omega
        · have hb1 : (v == phpVar n i₁ j) = false := beq_false_of_ne hv1
          have hb2 : (v == phpVar n i₂ j) = false := beq_false_of_ne hv2
          have hne1 : ¬((decodePhpVar n v).2 = j ∧ (decodePhpVar n v).1.val = k) := by
            intro ⟨h2, h1⟩
            exact hv1 ((phpVar_eq_iff n v i₁ j).mpr ⟨Fin.ext h1, h2⟩)
          have hne2 : ¬((decodePhpVar n v).2 = j ∧ (decodePhpVar n v).1.val = r + 1) := by
            intro ⟨h2, h1⟩
            exact hv2 ((phpVar_eq_iff n v i₂ j).mpr ⟨Fin.ext h1, h2⟩)
          simp only [hb1, hb2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
          by_cases hj : (decodePhpVar n v).2 = j
          · have hvNek : (decodePhpVar n v).1.val ≠ k := fun h => hne1 ⟨hj, h⟩
            have hvNer : (decodePhpVar n v).1.val ≠ r + 1 := fun h => hne2 ⟨hj, h⟩
            by_cases hlt1 : (decodePhpVar n v).1.val < k
            · have hlt2 : (decodePhpVar n v).1.val < k + 1 := by omega
              simp [hj, hlt1, hlt2, hvNer]
            · have hlt2 : ¬((decodePhpVar n v).1.val < k + 1) := by omega
              simp [hj, hlt1, hlt2, hvNer]
          · simp [hj]
    · push_cast; omega
  have hmcPrev : cpMaxCoeff accPrev ≤ n + 1 := by
    apply cpMaxCoeff_le
    intro v
    dsimp only [accPrev, phpHoleInjAcc]
    by_cases hjv : (decodePhpVar n v).2 = j
    · by_cases hle : (decodePhpVar n v).1.val ≤ r
      · have hneq : ¬((decodePhpVar n v).1.val = r + 1) := by omega
        simp only [hjv, hle, hneq, and_self, and_false, ↓reduceIte, Int.add_zero, true_and]
        split_ifs <;> omega
      · have hlt' : ¬((decodePhpVar n v).1.val < k) := by omega
        simp only [hjv, hle, hlt', and_false, ↓reduceIte, Int.zero_add, true_and]
        split_ifs <;> omega
    · simp [hjv]
  have hmcPrem : cpMaxCoeff prem ≤ n + 1 := by
    apply cpMaxCoeff_le
    intro v
    rw [hpremEq]
    dsimp only
    split_ifs <;> omega
  have hmcNext : cpMaxCoeff (accPrev.add prem) ≤ n + 1 := by
    rw [hsumEq]
    apply cpMaxCoeff_le
    intro v
    dsimp only [accNext, phpHoleInjAcc]
    by_cases hjv : (decodePhpVar n v).2 = j
    · by_cases hle : (decodePhpVar n v).1.val ≤ r
      · have hneq : ¬((decodePhpVar n v).1.val = r + 1) := by omega
        simp only [hjv, hle, hneq, and_self, and_false, ↓reduceIte, Int.add_zero, true_and]
        split_ifs <;> omega
      · have hlt' : ¬((decodePhpVar n v).1.val < k + 1) := by omega
        simp only [hjv, hle, hlt', and_false, ↓reduceIte, Int.zero_add, true_and]
        split_ifs <;> omega
    · simp [hjv]
  have hba : ∀ l ∈ base ++ [accPrev], cpMaxCoeff l ≤ n + 1 := by
    intro l hl
    rcases List.mem_append.mp hl with h1 | h2
    · exact hbCoeff l h1
    · simp only [List.mem_singleton] at h2; subst h2; exact hmcPrev
  let step := cpAddGeneratedInto (phpCNF n) base accPrev prem (.axiomClause cInj)
    ⟨decide_eq_true hcMem, rfl⟩ hbLen hba hmcPrem hmcNext
  refine ⟨step.1, step.2.1, ?_, step.2.2.2.1, Nat.le_of_eq step.2.2.2.2.1, step.2.2.2.2.2⟩
  rw [step.2.2.1, hsumEq]

private def phpHoleAddInjChain (n r : Nat) (hr : r < n) (j : Fin n)
    (base : List (CPLineq ((n + 1) * n))) (hbLen : base.length ≤ 1)
    (hbCoeff : ∀ l ∈ base, cpMaxCoeff l ≤ n + 1) :
    ∀ (k : Nat), k ≤ r + 1 →
      { steps : List (CPSpaceStep ((n + 1) * n)) //
        cpSpaceValid (phpCNF n) (base ++ [(phpHoleAtMostIneq n r j).scale (r + 1)]) steps = true ∧
        cpSpaceRun (base ++ [(phpHoleAtMostIneq n r j).scale (r + 1)]) steps =
          base ++ [phpHoleInjAcc n r k j] ∧
        cpTraceLineSpace (base ++ [(phpHoleAtMostIneq n r j).scale (r + 1)]) steps ≤ 4 ∧
        steps.length ≤ 3 * k ∧
        cpTraceMaxCoeff (base ++ [(phpHoleAtMostIneq n r j).scale (r + 1)]) steps ≤ n + 1 }
  | 0, _ => by
      have hEq : (phpHoleAtMostIneq n r j).scale (r + 1) = phpHoleInjAcc n r 0 j := by
        dsimp only [CPLineq.scale, phpHoleAtMostIneq, phpHoleInjAcc]
        congr 1
        · funext v
          by_cases hcond : (decodePhpVar n v).2 = j ∧ (decodePhpVar n v).1.val ≤ r
          · have hneq : ¬((decodePhpVar n v).2 = j ∧ (decodePhpVar n v).1.val = r + 1) := by omega
            simp [hcond, hneq]
          · simp [hcond]
        · simp
      have hmc : cpMaxCoeff ((phpHoleAtMostIneq n r j).scale (r + 1)) ≤ n + 1 := by
        apply cpMaxCoeff_le
        intro v
        dsimp only [CPLineq.scale, phpHoleAtMostIneq]
        split_ifs <;> (simp; try omega)
      refine ⟨[], rfl, ?_, ?_, Nat.le_refl _, ?_⟩
      · rw [hEq]; rfl
      · apply cpTraceLineSpace_le_of_length
        intro m hm
        simp only [cpSpaceTrace, List.mem_singleton] at hm
        subst hm; simp only [List.length_append, List.length_singleton]; omega
      · apply cpTraceMaxCoeff_le
        intro m hm l hl
        simp only [cpSpaceTrace, List.mem_singleton] at hm
        subst hm
        rcases List.mem_append.mp hl with h1 | h2
        · exact hbCoeff l h1
        · simp only [List.mem_singleton] at h2; subst h2; exact hmc
  | k + 1, hk => by
      have hkLe : k ≤ r + 1 := by omega
      let prev := phpHoleAddInjChain n r hr j base hbLen hbCoeff k hkLe
      let step := phpHoleAddInjStep n r hr j base hbLen hbCoeff k hk
      refine ⟨prev.1 ++ step.1, ?_, ?_, ?_, ?_, ?_⟩
      · rw [cpSpaceValid_append, Bool.and_eq_true]
        exact ⟨prev.2.1, by rw [prev.2.2.1]; exact step.2.1⟩
      · rw [cpSpaceRun_append, prev.2.2.1, step.2.2.1]
      · refine cpTraceLineSpace_append_le _ prev.1 step.1 prev.2.2.2.1 ?_
        rw [prev.2.2.1]; exact step.2.2.2.1
      · simp only [List.length_append]
        have := prev.2.2.2.2.1
        have := step.2.2.2.2.1
        omega
      · refine cpTraceMaxCoeff_append_le _ prev.1 step.1 prev.2.2.2.2.2 ?_
        rw [prev.2.2.1]; exact step.2.2.2.2.2
termination_by k _ => k
decreasing_by exact Nat.lt_succ_self k

private def phpHoleAtMostStep (n : Nat) (j : Fin n) (base : List (CPLineq ((n + 1) * n)))
    (hbLen : base.length ≤ 1) (hbCoeff : ∀ l ∈ base, cpMaxCoeff l ≤ n + 1)
    (r : Nat) (hrLt : r < n) :
    { steps : List (CPSpaceStep ((n + 1) * n)) //
      cpSpaceValid (phpCNF n) (base ++ [phpHoleAtMostIneq n r j]) steps = true ∧
      cpSpaceRun (base ++ [phpHoleAtMostIneq n r j]) steps = base ++ [phpHoleAtMostIneq n (r + 1) j] ∧
      cpTraceLineSpace (base ++ [phpHoleAtMostIneq n r j]) steps ≤ 4 ∧
      steps.length ≤ 6 * (r + 1) + 10 ∧
      cpTraceMaxCoeff (base ++ [phpHoleAtMostIneq n r j]) steps ≤ n + 1 } := by
  have hmcR : cpMaxCoeff (phpHoleAtMostIneq n r j) ≤ n + 1 := by
    apply cpMaxCoeff_le; intro v; dsimp only [phpHoleAtMostIneq]; split_ifs <;> (simp; try omega)
  have hmcSc : cpMaxCoeff ((phpHoleAtMostIneq n r j).scale (r + 1)) ≤ n + 1 := by
    apply cpMaxCoeff_le; intro v; dsimp only [CPLineq.scale, phpHoleAtMostIneq]
    split_ifs <;> (simp; try omega)
  let sc := cpScaleKeepBounded (phpCNF n) base (phpHoleAtMostIneq n r j) (r + 1)
    hbLen hbCoeff hmcR hmcSc
  let inj := phpHoleAddInjChain n r hrLt j base hbLen hbCoeff (r + 1) (le_refl _)
  let midAcc := phpHoleInjAcc n r (r + 1) j
  let vLast : Fin ((n + 1) * n) := phpVar n ⟨r + 1, by omega⟩ j
  let premLast : CPLineq ((n + 1) * n) := ⟨fun w => if w == vLast then -1 else 0, -1⟩
  let accFinal : CPLineq ((n + 1) * n) :=
    ⟨fun v => if (decodePhpVar n v).2 = j ∧ (decodePhpVar n v).1.val ≤ r + 1
      then -((r + 2 : Nat) : Int) else 0,
     -((r + 1 : Nat) : Int) - ((r + 2 : Nat) : Int)⟩
  have haddLast : midAcc.add premLast = accFinal := by
    dsimp only [CPLineq.add, midAcc, phpHoleInjAcc, premLast, accFinal]
    congr 1
    · funext v
      by_cases hv : v = vLast
      · have hdec := (phpVar_eq_iff n v ⟨r + 1, by omega⟩ j).mp hv
        have h1 : (decodePhpVar n v).1.val = r + 1 := congrArg Fin.val hdec.1
        have hbv : (v == vLast) = true := beq_iff_eq.mpr hv
        simp [hbv, hdec.2, h1]
        omega
      · have hb : (v == vLast) = false := beq_false_of_ne hv
        have hneq : ¬((decodePhpVar n v).2 = j ∧ (decodePhpVar n v).1.val = r + 1) := by
          intro ⟨h2, h1⟩
          exact hv ((phpVar_eq_iff n v ⟨r + 1, by omega⟩ j).mpr ⟨Fin.ext h1, h2⟩)
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
        by_cases hjv : (decodePhpVar n v).2 = j
        · have hvNer : (decodePhpVar n v).1.val ≠ r + 1 := fun h => hneq ⟨hjv, h⟩
          by_cases hle : (decodePhpVar n v).1.val ≤ r
          · have hle1 : (decodePhpVar n v).1.val ≤ r + 1 := by omega
            have hlt1 : (decodePhpVar n v).1.val < r + 1 := by omega
            simp [hjv, hle, hvNer, hlt1, hle1]
            omega
          · have hgt : ¬((decodePhpVar n v).1.val ≤ r + 1) := by omega
            have hlt1 : ¬((decodePhpVar n v).1.val < r + 1) := by omega
            simp [hjv, hle, hvNer, hlt1, hgt]
        · simp [hjv]
  have hmcMid : cpMaxCoeff midAcc ≤ n + 1 := by
    apply cpMaxCoeff_le; intro v; dsimp only [midAcc, phpHoleInjAcc]
    by_cases hjv : (decodePhpVar n v).2 = j
    · by_cases hle : (decodePhpVar n v).1.val ≤ r
      · have hneq : ¬((decodePhpVar n v).1.val = r + 1) := by omega
        have hlt1 : (decodePhpVar n v).1.val < r + 1 := by omega
        simp only [hjv, hle, hlt1, hneq, and_self, and_false, ↓reduceIte, Int.add_zero, true_and]
        omega
      · have hlt1 : ¬((decodePhpVar n v).1.val < r + 1) := by omega
        simp only [hjv, hle, hlt1, and_false, ↓reduceIte, Int.zero_add, true_and]
        split_ifs <;> omega
    · simp [hjv]
  have hmcPremL : cpMaxCoeff premLast ≤ n + 1 := by
    apply cpMaxCoeff_le; intro v; dsimp only [premLast]; split_ifs <;> (simp; try omega)
  have hmcFin : cpMaxCoeff accFinal ≤ n + 1 := by
    apply cpMaxCoeff_le; intro v; dsimp only [accFinal]; split_ifs <;> (simp; try omega)
  have hmcFin' : cpMaxCoeff (midAcc.add premLast) ≤ n + 1 := by rw [haddLast]; exact hmcFin
  have hbaMid : ∀ l ∈ base ++ [midAcc], cpMaxCoeff l ≤ n + 1 := by
    intro l hl
    rcases List.mem_append.mp hl with h1 | h2
    · exact hbCoeff l h1
    · simp only [List.mem_singleton] at h2; subst h2; exact hmcMid
  let addLast := cpAddGeneratedInto (phpCNF n) base midAcc premLast (.axiomUpper vLast)
    ⟨rfl, rfl⟩ hbLen hbaMid hmcPremL hmcFin'
  have hdiv : ∀ v ∈ List.finRange ((n + 1) * n), accFinal.coeffs v % ((r + 2 : Nat) : Int) = 0 := by
    intro v _
    dsimp only [accFinal]
    split_ifs
    · exact Int.emod_eq_zero_of_dvd (Int.dvd_neg.mpr (Int.dvd_refl _))
    · simp
  have htarg : accFinal.div (r + 2) = phpHoleAtMostIneq n (r + 1) j := by
    dsimp only [CPLineq.div, accFinal, phpHoleAtMostIneq]
    have hnz : ((r + 2 : Nat) : Int) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
    congr 1
    · funext v
      split_ifs
      · rw [Int.neg_ediv_of_dvd (Int.dvd_refl _), Int.ediv_self hnz]
      · simp
    · have hrhs : -((r + 1 : Nat) : Int) - ((r + 2 : Nat) : Int) =
          -((r + 2 : Nat) : Int) - ((r + 1 : Nat) : Int) := by omega
      rw [hrhs]
      exact cf_ceilDiv_neg_one_of_range (by omega) (Nat.lt_succ_self (r + 1))
  have hmcRes : cpMaxCoeff (phpHoleAtMostIneq n (r + 1) j) ≤ n + 1 := by
    apply cpMaxCoeff_le; intro v; dsimp only [phpHoleAtMostIneq]; split_ifs <;> (simp; try omega)
  let dv := cpDivKeepBounded (phpCNF n) base accFinal (phpHoleAtMostIneq n (r + 1) j) (r + 2)
    (by omega) hdiv htarg hbLen hbCoeff hmcFin hmcRes
  refine ⟨sc.1 ++ (inj.1 ++ (addLast.1 ++ dv.1)), ?_, ?_, ?_, ?_, ?_⟩
  · rw [cpSpaceValid_append, Bool.and_eq_true]
    refine ⟨sc.2.1, ?_⟩
    rw [sc.2.2.1, cpSpaceValid_append, Bool.and_eq_true]
    refine ⟨inj.2.1, ?_⟩
    rw [inj.2.2.1, cpSpaceValid_append, Bool.and_eq_true]
    exact ⟨addLast.2.1, by rw [addLast.2.2.1, haddLast]; exact dv.2.1⟩
  · rw [cpSpaceRun_append, sc.2.2.1, cpSpaceRun_append, inj.2.2.1,
      cpSpaceRun_append, addLast.2.2.1, haddLast, dv.2.2.1]
  · refine cpTraceLineSpace_append_le _ sc.1 _ (le_trans sc.2.2.2.1 (by decide : 3 ≤ 4)) ?_
    rw [sc.2.2.1]
    refine cpTraceLineSpace_append_le _ inj.1 _ inj.2.2.2.1 ?_
    rw [inj.2.2.1]
    refine cpTraceLineSpace_append_le _ addLast.1 dv.1 addLast.2.2.2.1 ?_
    rw [addLast.2.2.1, haddLast]
    exact le_trans dv.2.2.2.1 (by decide : 3 ≤ 4)
  · simp only [List.length_append]
    have h2 := sc.2.2.2.2.1
    have h3 := inj.2.2.2.2.1
    have h4 := addLast.2.2.2.2.1
    have h5 := dv.2.2.2.2.1
    omega
  · refine cpTraceMaxCoeff_append_le _ sc.1 _ sc.2.2.2.2.2 ?_
    rw [sc.2.2.1]
    refine cpTraceMaxCoeff_append_le _ inj.1 _ inj.2.2.2.2.2 ?_
    rw [inj.2.2.1]
    refine cpTraceMaxCoeff_append_le _ addLast.1 dv.1 addLast.2.2.2.2.2 ?_
    rw [addLast.2.2.1, haddLast]
    exact dv.2.2.2.2.2

private def phpHoleAtMostAux (n : Nat) (j : Fin n) (base : List (CPLineq ((n + 1) * n)))
    (hbLen : base.length ≤ 1) (hbCoeff : ∀ l ∈ base, cpMaxCoeff l ≤ n + 1) :
    ∀ (r : Nat), r ≤ n →
      { steps : List (CPSpaceStep ((n + 1) * n)) //
        cpSpaceValid (phpCNF n) base steps = true ∧
        cpSpaceRun base steps = base ++ [phpHoleAtMostIneq n r j] ∧
        cpTraceLineSpace base steps ≤ 4 ∧
        steps.length ≤ 3 * (r + 1) ^ 2 + 10 * (r + 1) ∧
        cpTraceMaxCoeff base steps ≤ n + 1 }
  | 0, _ => by
      let v0 : Fin ((n + 1) * n) := phpVar n ⟨0, Nat.succ_pos n⟩ j
      let s0 : CPSpaceStep ((n + 1) * n) := .axiomUpper v0
      have hEq : (⟨fun w => if w == v0 then -1 else 0, -1⟩ : CPLineq ((n + 1) * n)) =
          phpHoleAtMostIneq n 0 j := by
        dsimp only [phpHoleAtMostIneq]
        congr 1
        funext w
        by_cases hw : w = v0
        · have hdec := (phpVar_eq_iff n w ⟨0, Nat.succ_pos n⟩ j).mp hw
          have h1 : (decodePhpVar n w).1.val = 0 := congrArg Fin.val hdec.1
          have hbw : (w == v0) = true := beq_iff_eq.mpr hw
          simp [hbw, hdec.2, h1]
        · have hne : ¬((decodePhpVar n w).2 = j ∧ (decodePhpVar n w).1.val ≤ 0) := by
            intro ⟨h2, h1⟩
            exact hw ((phpVar_eq_iff n w ⟨0, Nat.succ_pos n⟩ j).mpr ⟨Fin.ext (Nat.le_zero.mp h1), h2⟩)
          have hbw : (w == v0) = false := beq_false_of_ne hw
          have hite : (if (decodePhpVar n w).2 = j ∧ (decodePhpVar n w).1.val ≤ 0
              then (-1 : Int) else 0) = 0 := ite_eq_right_iff.mpr (fun h => False.elim (hne h))
          simp only [hbw, Bool.false_eq_true, ↓reduceIte, hite]
      have hs0n : s0.next base = base ++ [phpHoleAtMostIneq n 0 j] := by
        dsimp only [s0, CPSpaceStep.next]
        rw [hEq]
      refine ⟨[s0], by dsimp only [cpSpaceValid, s0, CPSpaceStep.isValid]; rfl, ?_, ?_, ?_, ?_⟩
      · dsimp only [cpSpaceRun]; exact hs0n
      · apply cpTraceLineSpace_le_of_length
        intro m hm
        dsimp only [cpSpaceTrace] at hm
        rw [hs0n] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · omega
        · simp only [List.length_append, List.length_singleton]; omega
      · simp
      · apply cpTraceMaxCoeff_le
        intro m hm l hl
        dsimp only [cpSpaceTrace] at hm
        rw [hs0n] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        have hmc0 : cpMaxCoeff (phpHoleAtMostIneq n 0 j) ≤ n + 1 := by
          apply cpMaxCoeff_le; intro v; dsimp only [phpHoleAtMostIneq]; split_ifs <;> (simp; try omega)
        rcases hm with rfl | rfl
        · exact hbCoeff l hl
        · rcases List.mem_append.mp hl with h1 | h2
          · exact hbCoeff l h1
          · simp only [List.mem_singleton] at h2; subst h2; exact hmc0
  | r + 1, hr => by
      have hrLt : r < n := hr
      let prev := phpHoleAtMostAux n j base hbLen hbCoeff r (Nat.le_of_lt hrLt)
      let step := phpHoleAtMostStep n j base hbLen hbCoeff r hrLt
      refine ⟨prev.1 ++ step.1, ?_, ?_, ?_, ?_, ?_⟩
      · rw [cpSpaceValid_append, Bool.and_eq_true]
        exact ⟨prev.2.1, by rw [prev.2.2.1]; exact step.2.1⟩
      · rw [cpSpaceRun_append, prev.2.2.1, step.2.2.1]
      · refine cpTraceLineSpace_append_le _ prev.1 step.1 prev.2.2.2.1 ?_
        rw [prev.2.2.1]; exact step.2.2.2.1
      · simp only [List.length_append]
        have h1 := prev.2.2.2.2.1
        have h2 := step.2.2.2.2.1
        have hsq : 3 * (r + 1 + 1) ^ 2 = 3 * (r + 1) ^ 2 + 6 * (r + 1) + 3 := by ring
        omega
      · refine cpTraceMaxCoeff_append_le _ prev.1 step.1 prev.2.2.2.2.2 ?_
        rw [prev.2.2.1]; exact step.2.2.2.2.2
termination_by r _ => r
decreasing_by exact Nat.lt_succ_self r

private def phpHoleSweepAux (n : Nat) (hn : 0 < n) :
    ∀ (m : Nat), m ≤ n →
      { steps : List (CPSpaceStep ((n + 1) * n)) //
        cpSpaceValid (phpCNF n) [phpPrefixHoleIneq n 0] steps = true ∧
        cpSpaceRun [phpPrefixHoleIneq n 0] steps = [phpPrefixHoleIneq n m] ∧
        cpTraceLineSpace [phpPrefixHoleIneq n 0] steps ≤ 4 ∧
        steps.length ≤ m * (3 * (n + 1) ^ 2 + 10 * (n + 1) + 2) ∧
        cpTraceMaxCoeff [phpPrefixHoleIneq n 0] steps ≤ n + 1 }
  | 0, _ => by
      have hmc : cpMaxCoeff (phpPrefixHoleIneq n 0) ≤ n + 1 := by
        apply cpMaxCoeff_le; intro v; dsimp only [phpPrefixHoleIneq]; simp
      refine ⟨[], rfl, rfl, ?_, Nat.zero_le _, ?_⟩
      · apply cpTraceLineSpace_le_of_length
        intro c hc
        simp only [cpSpaceTrace, List.mem_singleton] at hc
        subst hc; simp
      · apply cpTraceMaxCoeff_le
        intro c hc l hl
        simp only [cpSpaceTrace, List.mem_singleton] at hc
        subst hc
        simp only [List.mem_singleton] at hl; subst hl; exact hmc
  | m + 1, hm => by
      have hmLt : m < n := hm
      let prev := phpHoleSweepAux n hn m (Nat.le_of_lt hmLt)
      let base := [phpPrefixHoleIneq n m]
      have hmcBase : ∀ l ∈ base, cpMaxCoeff l ≤ n + 1 := by
        intro l hl
        simp only [base, List.mem_singleton] at hl; subst hl
        apply cpMaxCoeff_le; intro v; dsimp only [phpPrefixHoleIneq]; split_ifs <;> (simp; try omega)
      let j : Fin n := ⟨m, hmLt⟩
      let hole := phpHoleAtMostAux n j base (by simp [base]) hmcBase n (le_refl n)
      let cfg := base ++ [phpHoleAtMostIneq n n j]
      let target := phpPrefixHoleIneq n (m + 1)
      have hsumEq : (phpPrefixHoleIneq n m).add (phpHoleAtMostIneq n n j) = target := by
        dsimp only [CPLineq.add, phpPrefixHoleIneq, phpHoleAtMostIneq, target]
        congr 1
        · funext v
          have h1 : (decodePhpVar n v).1.val ≤ n := Nat.le_of_lt_succ (decodePhpVar n v).1.isLt
          by_cases hlt : (decodePhpVar n v).2.val < m
          · have hlt1 : (decodePhpVar n v).2.val < m + 1 := by omega
            have hne : (decodePhpVar n v).2 ≠ j := fun h => by
              have : (decodePhpVar n v).2.val = m := congrArg Fin.val h; omega
            simp [hlt, hlt1, hne]
          · by_cases heq : (decodePhpVar n v).2 = j
            · have hval : (decodePhpVar n v).2.val = m := congrArg Fin.val heq
              have hjVal : j.val = m := rfl
              have hlt1 : (decodePhpVar n v).2.val < m + 1 := by omega
              simp [hlt, heq, hval, hjVal, h1, hlt1]
            · have hne : (decodePhpVar n v).2.val ≠ m := fun h => heq (Fin.ext h)
              have hlt1 : ¬((decodePhpVar n v).2.val < m + 1) := by omega
              simp [hlt, heq, hlt1]
        · push_cast; omega
      let sAdd : CPSpaceStep ((n + 1) * n) := .add 0 1
      have hsAdd : sAdd.isValid (phpCNF n) cfg = true := rfl
      have hrunAdd : sAdd.next cfg = cfg ++ [target] := by
        dsimp only [sAdd, CPSpaceStep.next, cfg]
        rw [← hsumEq]; rfl
      let sEr : CPSpaceStep ((n + 1) * n) := .erase [2]
      have hsEr : sEr.isValid (phpCNF n) (cfg ++ [target]) = true := rfl
      have hrunEr : sEr.next (cfg ++ [target]) = [target] := rfl
      have hcombVal : cpSpaceValid (phpCNF n) cfg [sAdd, sEr] = true := by
        dsimp only [cpSpaceValid]; rw [hsAdd, hrunAdd, hsEr]; rfl
      have hcombRun : cpSpaceRun cfg [sAdd, sEr] = [target] := by
        dsimp only [cpSpaceRun]; rw [hrunAdd, hrunEr]
      have hcombSp : cpTraceLineSpace cfg [sAdd, sEr] ≤ 4 := by
        apply cpTraceLineSpace_le_of_length
        intro c hc
        dsimp only [cpSpaceTrace] at hc
        rw [hrunAdd, hrunEr] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> simp [cfg, base]
      have hmcH : cpMaxCoeff (phpHoleAtMostIneq n n j) ≤ n + 1 := by
        apply cpMaxCoeff_le; intro v; dsimp only [phpHoleAtMostIneq]; split_ifs <;> (simp; try omega)
      have hmcT : cpMaxCoeff target ≤ n + 1 := by
        apply cpMaxCoeff_le; intro v; dsimp only [target, phpPrefixHoleIneq]; split_ifs <;> (simp; try omega)
      have hcombMc : cpTraceMaxCoeff cfg [sAdd, sEr] ≤ n + 1 := by
        apply cpTraceMaxCoeff_le
        intro c hc l hl
        dsimp only [cpSpaceTrace] at hc
        rw [hrunAdd, hrunEr] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · rcases List.mem_append.mp hl with h1 | h2
          · exact hmcBase l h1
          · simp only [List.mem_singleton] at h2; subst h2; exact hmcH
        · rcases List.mem_append.mp hl with h1 | h2
          · rcases List.mem_append.mp h1 with h11 | h12
            · exact hmcBase l h11
            · simp only [List.mem_singleton] at h12; subst h12; exact hmcH
          · simp only [List.mem_singleton] at h2; subst h2; exact hmcT
        · simp only [List.mem_singleton] at hl; subst hl; exact hmcT
      refine ⟨prev.1 ++ (hole.1 ++ [sAdd, sEr]), ?_, ?_, ?_, ?_, ?_⟩
      · rw [cpSpaceValid_append, Bool.and_eq_true]
        refine ⟨prev.2.1, ?_⟩
        rw [prev.2.2.1, cpSpaceValid_append, Bool.and_eq_true]
        exact ⟨hole.2.1, by rw [hole.2.2.1]; exact hcombVal⟩
      · rw [cpSpaceRun_append, prev.2.2.1, cpSpaceRun_append, hole.2.2.1]
        exact hcombRun
      · refine cpTraceLineSpace_append_le _ prev.1 _ prev.2.2.2.1 ?_
        rw [prev.2.2.1]
        refine cpTraceLineSpace_append_le _ hole.1 [sAdd, sEr] hole.2.2.2.1 ?_
        rw [hole.2.2.1]; exact hcombSp
      · simp only [List.length_append, List.length_cons, List.length_nil]
        have h1 := prev.2.2.2.2.1
        have h2 := hole.2.2.2.2.1
        rw [Nat.add_mul m 1 _, Nat.one_mul]
        omega
      · refine cpTraceMaxCoeff_append_le _ prev.1 _ prev.2.2.2.2.2 ?_
        rw [prev.2.2.1]
        refine cpTraceMaxCoeff_append_le _ hole.1 [sAdd, sEr] hole.2.2.2.2.2 ?_
        rw [hole.2.2.1]; exact hcombMc

private def phpPigeonSweepAux (n : Nat) :
    ∀ (r : Nat), r ≤ n + 1 →
      { steps : List (CPSpaceStep ((n + 1) * n)) //
        cpSpaceValid (phpCNF n) [phpRemPigeonIneq n 0] steps = true ∧
        cpSpaceRun [phpRemPigeonIneq n 0] steps = [phpRemPigeonIneq n r] ∧
        cpTraceLineSpace [phpRemPigeonIneq n 0] steps ≤ 4 ∧
        steps.length ≤ 3 * r ∧
        cpTraceMaxCoeff [phpRemPigeonIneq n 0] steps ≤ n + 1 }
  | 0, _ => by
      have hmc : cpMaxCoeff (phpRemPigeonIneq n 0) ≤ n + 1 := by
        apply cpMaxCoeff_le; intro v; dsimp only [phpRemPigeonIneq]; split_ifs <;> (simp; try omega)
      refine ⟨[], rfl, rfl, ?_, Nat.zero_le _, ?_⟩
      · apply cpTraceLineSpace_le_of_length
        intro c hc
        simp only [cpSpaceTrace, List.mem_singleton] at hc
        subst hc; simp
      · apply cpTraceMaxCoeff_le
        intro c hc l hl
        simp only [cpSpaceTrace, List.mem_singleton] at hc
        subst hc; simp only [List.mem_singleton] at hl; subst hl; exact hmc
  | r + 1, hr => by
      have hrLt : r < n + 1 := hr
      let prev := phpPigeonSweepAux n r (Nat.le_of_lt hrLt)
      let i : Fin (n + 1) := ⟨r, hrLt⟩
      let cTot := phpTotalityClause n i
      have hcMem : cTot ∈ phpCNF n := phpTotalityClause_mem_phpCNF n i
      let prem := clauseToCPLineq cTot
      have hpremEq : prem = ⟨fun v => if (decodePhpVar n v).1 = i then 1 else 0, 1⟩ :=
        clauseToCPLineq_phpTotality n i
      have hsumEq : (phpRemPigeonIneq n r).add prem = phpRemPigeonIneq n (r + 1) := by
        rw [hpremEq]
        dsimp only [CPLineq.add, phpRemPigeonIneq]
        congr 1
        · funext v
          by_cases heq : (decodePhpVar n v).1 = i
          · have h1 : (decodePhpVar n v).1.val = r := congrArg Fin.val heq
            have hiVal : i.val = r := rfl
            have hgt : ¬(r + 1 ≤ r) := by omega
            simp only [heq, hiVal, h1, le_refl, ↓reduceIte, hgt]
            omega
          · have hne : (decodePhpVar n v).1.val ≠ r := fun h => heq (Fin.ext h)
            by_cases hle : r ≤ (decodePhpVar n v).1.val
            · have hle1 : r + 1 ≤ (decodePhpVar n v).1.val := by omega
              simp [heq, hle, hle1]
            · have hle1 : ¬(r + 1 ≤ (decodePhpVar n v).1.val) := by omega
              simp [heq, hle, hle1]
        · push_cast; omega
      have hmcR : ∀ l ∈ ([] : List (CPLineq ((n + 1) * n))) ++ [phpRemPigeonIneq n r],
          cpMaxCoeff l ≤ n + 1 := by
        intro l hl
        simp only [List.nil_append, List.mem_singleton] at hl; subst hl
        apply cpMaxCoeff_le; intro v; dsimp only [phpRemPigeonIneq]; split_ifs <;> (simp; try omega)
      have hmcPrem : cpMaxCoeff prem ≤ n + 1 := by
        rw [hpremEq]; apply cpMaxCoeff_le; intro v; dsimp only; split_ifs <;> (simp; try omega)
      have hmcNext : cpMaxCoeff ((phpRemPigeonIneq n r).add prem) ≤ n + 1 := by
        rw [hsumEq]; apply cpMaxCoeff_le; intro v; dsimp only [phpRemPigeonIneq]; split_ifs <;> (simp; try omega)
      let step := cpAddGeneratedInto (phpCNF n) [] (phpRemPigeonIneq n r) prem (.axiomClause cTot)
        ⟨decide_eq_true hcMem, rfl⟩ (by simp) hmcR hmcPrem hmcNext
      have hstepVal : cpSpaceValid (phpCNF n) [phpRemPigeonIneq n r] step.1 = true := step.2.1
      have hstepRun : cpSpaceRun [phpRemPigeonIneq n r] step.1 =
          [(phpRemPigeonIneq n r).add prem] := step.2.2.1
      have hstepSp : cpTraceLineSpace [phpRemPigeonIneq n r] step.1 ≤ 4 := step.2.2.2.1
      have hstepMc : cpTraceMaxCoeff [phpRemPigeonIneq n r] step.1 ≤ n + 1 := step.2.2.2.2.2
      refine ⟨prev.1 ++ step.1, ?_, ?_, ?_, ?_, ?_⟩
      · rw [cpSpaceValid_append, Bool.and_eq_true]
        exact ⟨prev.2.1, by rw [prev.2.2.1]; exact hstepVal⟩
      · rw [cpSpaceRun_append, prev.2.2.1, hstepRun, hsumEq]
      · refine cpTraceLineSpace_append_le _ prev.1 step.1 prev.2.2.2.1 ?_
        rw [prev.2.2.1]; exact hstepSp
      · simp only [List.length_append]
        have := prev.2.2.2.2.1
        have := step.2.2.2.2.1
        omega
      · refine cpTraceMaxCoeff_append_le _ prev.1 step.1 prev.2.2.2.2.2 ?_
        rw [prev.2.2.1]; exact hstepMc

/-- **Simultaneous Polynomial Length, `O(log n)` Line Space & Small Coefficients for `PHP_n`
(GPT15 / CCT87):**
Every pigeonhole formula `phpCNF n` admits a constructive `CPSpaceProof (phpCNF n)` refutation
with simultaneously:
- polynomial length `π.steps.length ≤ 12 * (n + 1) ^ 3 + 20`,
- `O(log n)` (`≤ Nat.log 2 (n + 1) + 4`) line space (`cpLineSpace π ≤ 4`),
- linear coefficients `cpTraceMaxCoeff [] π.steps ≤ n + 1`, and
- compiled `CPProof` DAG size `≤ 12 * (n + 1) ^ 3 + 21`. -/
def cp_php_poly_length_log_space (n : Nat) :
    { π : CPSpaceProof (phpCNF n) //
      π.steps.length ≤ 12 * (n + 1) ^ 3 + 20 ∧
      cpLineSpace π ≤ Nat.log 2 (n + 1) + 4 ∧
      cpLineSpace π ≤ 4 ∧
      cpTraceMaxCoeff [] π.steps ≤ n + 1 } := by
  cases n with
  | zero =>
      let c0 := phpTotalityClause 0 ⟨0, Nat.zero_lt_one⟩
      have hc0Nil : c0 = [] := rfl
      have hc0Mem : ([] : Clause 0) ∈ phpCNF 0 := hc0Nil ▸ phpTotalityClause_mem_phpCNF 0 ⟨0, Nat.zero_lt_one⟩
      let sAx : CPSpaceStep ((0 + 1) * 0) := .axiomClause []
      have hsAx : sAx.isValid (phpCNF 0) [] = true := decide_eq_true hc0Mem
      let proof : CPSpaceProof (phpCNF 0) :=
        { steps := [sAx]
          valid := by dsimp only [cpSpaceValid]; rw [hsAx]; rfl
          derives_contra := ⟨clauseToCPLineq [], by simp [cpSpaceRun, sAx, CPSpaceStep.next], by
            simp [CPLineq.isContradiction, clauseToCPLineq]⟩ }
      have hsp0 : cpLineSpace proof ≤ 4 := by
        dsimp only [cpLineSpace, proof]
        apply cpTraceLineSpace_le_of_length
        intro m hm
        change m ∈ cpSpaceTrace [] [sAx] at hm
        have hsn : sAx.next [] = [clauseToCPLineq []] := rfl
        dsimp only [cpSpaceTrace] at hm
        rw [hsn] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> simp
      refine ⟨proof, by dsimp only [proof]; simp, Nat.le_trans hsp0 (Nat.le_add_left 4 _), hsp0, ?_⟩
      · apply cpTraceMaxCoeff_le
        intro m hm l hl
        change m ∈ cpSpaceTrace [] [sAx] at hm
        have hsn : sAx.next [] = [clauseToCPLineq []] := rfl
        dsimp only [cpSpaceTrace] at hm
        rw [hsn] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · cases hl
        · simp only [List.mem_singleton] at hl; subst hl
          apply cpMaxCoeff_le; intro v; exact False.elim (Nat.not_lt_zero _ v.isLt)
  | succ m =>
      let n := m + 1
      have hnPos : 0 < n := Nat.succ_pos m
      have hvPos : 0 < (n + 1) * n := Nat.mul_pos (Nat.succ_pos n) hnPos
      let v0 : Fin ((n + 1) * n) := ⟨0, hvPos⟩
      let e0 : CPLineq ((n + 1) * n) := ⟨fun w => if w == v0 then 1 else 0, 0⟩
      let z0 : CPLineq ((n + 1) * n) := phpPrefixHoleIneq n 0
      have hz0Eq : e0.scale 0 = z0 := by
        dsimp only [CPLineq.scale, z0, phpPrefixHoleIneq]
        congr 1; funext w; simp
      let s1 : CPSpaceStep ((n + 1) * n) := .axiomNonneg v0
      let s2 : CPSpaceStep ((n + 1) * n) := .scale 0 0
      let s3 : CPSpaceStep ((n + 1) * n) := .erase [1]
      have hs1v : s1.isValid (phpCNF n) [] = true := rfl
      have hs1n : s1.next [] = [e0] := rfl
      have hs2v : s2.isValid (phpCNF n) [e0] = true := rfl
      have hs2n : s2.next [e0] = [e0, z0] := by
        dsimp only [s2, CPSpaceStep.next]
        rw [cf_getD_eq_getElem [e0] Nat.zero_lt_one (.zero _)]
        change [e0, e0.scale 0] = [e0, z0]
        rw [hz0Eq]
      have hs3v : s3.isValid (phpCNF n) [e0, z0] = true := rfl
      have hs3n : s3.next [e0, z0] = [z0] := rfl
      have hinitVal : cpSpaceValid (phpCNF n) [] [s1, s2, s3] = true := by
        dsimp only [cpSpaceValid]; rw [hs1v, hs1n, hs2v, hs2n, hs3v]; rfl
      have hinitRun : cpSpaceRun [] [s1, s2, s3] = [z0] := by
        dsimp only [cpSpaceRun]; rw [hs1n, hs2n, hs3n]
      have hinitSp : cpTraceLineSpace [] [s1, s2, s3] ≤ 4 := by
        apply cpTraceLineSpace_le_of_length
        intro c hc
        dsimp only [cpSpaceTrace] at hc
        rw [hs1n, hs2n, hs3n] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl <;> simp
      have hinitMc : cpTraceMaxCoeff [] [s1, s2, s3] ≤ n + 1 := by
        apply cpTraceMaxCoeff_le
        intro c hc l hl
        dsimp only [cpSpaceTrace] at hc
        rw [hs1n, hs2n, hs3n] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        have hme : cpMaxCoeff e0 ≤ n + 1 := by
          apply cpMaxCoeff_le; intro v; dsimp only [e0]; split_ifs <;> (simp; try omega)
        have hmz : cpMaxCoeff z0 ≤ n + 1 := by
          apply cpMaxCoeff_le; intro v; dsimp only [z0, phpPrefixHoleIneq]; simp
        rcases hc with rfl | rfl | rfl | rfl
        · cases hl
        · simp only [List.mem_singleton] at hl; subst hl; exact hme
        · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> assumption
        · simp only [List.mem_singleton] at hl; subst hl; exact hmz
      let holes := phpHoleSweepAux n hnPos n (le_refl n)
      have hbridge : phpPrefixHoleIneq n n = phpRemPigeonIneq n 0 := by
        dsimp only [phpPrefixHoleIneq, phpRemPigeonIneq]
        congr 1
        funext v
        have h1 : (decodePhpVar n v).2.val < n := (decodePhpVar n v).2.isLt
        have h2 : 0 ≤ (decodePhpVar n v).1.val := Nat.zero_le _
        simp [h1, h2]
      let pigs := phpPigeonSweepAux n (n + 1) (le_refl (n + 1))
      let contra := phpRemPigeonIneq n (n + 1)
      have hcontra : contra.isContradiction = true := by
        simp only [contra, phpRemPigeonIneq, CPLineq.isContradiction, Bool.and_eq_true,
          List.all_eq_true, beq_iff_eq, decide_eq_true_eq]
        refine ⟨fun v _ => ?_, by omega⟩
        have hlt : ¬(n + 1 ≤ (decodePhpVar n v).1.val) :=
          Nat.not_le_of_lt (decodePhpVar n v).1.isLt
        simp [hlt]
      let allSteps := [s1, s2, s3] ++ (holes.1 ++ pigs.1)
      let proof : CPSpaceProof (phpCNF n) :=
        { steps := allSteps
          valid := by
            dsimp only [allSteps]
            rw [cpSpaceValid_append, Bool.and_eq_true]
            refine ⟨hinitVal, ?_⟩
            rw [hinitRun, cpSpaceValid_append, Bool.and_eq_true]
            exact ⟨holes.2.1, by rw [holes.2.2.1, hbridge]; exact pigs.2.1⟩
          derives_contra := ⟨contra, by
            dsimp only [allSteps]
            rw [cpSpaceRun_append, hinitRun, cpSpaceRun_append, holes.2.2.1, hbridge, pigs.2.2.1]
            simp [contra], hcontra⟩ }
      have hsp4 : cpLineSpace proof ≤ 4 := by
        dsimp only [cpLineSpace, proof, allSteps]
        refine cpTraceLineSpace_append_le _ [s1, s2, s3] _ hinitSp ?_
        rw [hinitRun]
        refine cpTraceLineSpace_append_le _ holes.1 pigs.1 holes.2.2.2.1 ?_
        rw [holes.2.2.1, hbridge]
        exact pigs.2.2.2.1
      have hlen : proof.steps.length ≤ 12 * (n + 1) ^ 3 + 20 := by
        dsimp only [proof, allSteps]
        simp only [List.length_append, List.length_cons, List.length_nil]
        have h1 := holes.2.2.2.2.1
        have h2 := pigs.2.2.2.2.1
        have hcub : holes.1.length + 3 * (n + 1) + 3 ≤ 12 * (n + 1) ^ 3 + 20 := by
          have h13 : (n + 1) ^ 3 = (n + 1) * (n + 1) ^ 2 := by ring
          have hnGe : 1 ≤ n := hnPos
          nlinarith
        omega
      have hmc : cpTraceMaxCoeff [] proof.steps ≤ n + 1 := by
        dsimp only [proof, allSteps]
        refine cpTraceMaxCoeff_append_le _ [s1, s2, s3] _ hinitMc ?_
        rw [hinitRun]
        refine cpTraceMaxCoeff_append_le _ holes.1 pigs.1 holes.2.2.2.2.2 ?_
        rw [holes.2.2.1, hbridge]
        exact pigs.2.2.2.2.2
      exact ⟨proof, hlen, le_trans hsp4 (by omega), hsp4, hmc⟩

/-! ## Section 4: Unconditional Exponential Length Blowup at Constant Space (GPT15 + Pudlák) -/

/-- **Constant `≤ 5` Line-Space Cutting Planes Refutation of `Clique–Coloring`:**
For every `n : Nat` and `k ≥ 1`, `cliqueColoringSplitCNF n k` admits a constructive `CPSpaceProof`
refutation with line space `≤ 5` via `cp_constant_five_line_space_completeness`. -/
def cp_const_space_refutes_clique_coloring {n k : Nat} (hk : 1 ≤ k) :
    { π : CPSpaceProof (cliqueColoringSplitCNF n k).toCNF // cpLineSpace π ≤ 5 } :=
  cp_constant_five_line_space_completeness (cliqueColoringSplitCNF_unsat hk)

/-- **Every Blackboard Cutting Planes Refutation of `Clique–Coloring` Requires Exponential Steps:**
By `cpSpace_to_cpProof` (`size ≤ steps.length + 1`) and `cutting_planes_clique_coloring_exp_lower_bound`,
for all `t ≥ 2` and `n ≥ 2048 * t ^ 8`, every `π : CPSpaceProof (cliqueColoringSplitCNF n (t^2 + 1)).toCNF`
must take at least `2 ^ t - 2` steps (`2 ^ t ≤ π.steps.length + 2`). -/
theorem cp_pudlak_exp_length_lb {t n : Nat} (ht : 2 ≤ t) (hn : 2048 * t ^ 8 ≤ n)
    (π : CPSpaceProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF) :
    2 ^ t ≤ π.steps.length + 2 ∧ 2 ^ t - 2 ≤ π.steps.length := by
  have hdag := cpSpace_to_cpProof_size_le π
  have hlb := cutting_planes_clique_coloring_exp_lower_bound ht hn (cpSpace_to_cpProof π)
  omega

/-- **Exponential Length–Space Tradeoff for Constant-Space `CP`
(`cp_const_space_requires_exp_length_on_pudlak`):**
1. For every `t ≥ 2` and `n ≥ 2048 * t ^ 8`, `cliqueColoringSplitCNF n (t ^ 2 + 1)` admits an
   explicit `CPSpaceProof` refutation of constant line space `cpLineSpace π ≤ 5` (choice-free),
   YET every `CPSpaceProof` refutation (including `π`) requires `2 ^ t ≤ π'.steps.length + 2`
   steps!
2. Moreover, for every degree `d` and constant `A`, for all sufficiently large `n`, there exists
   `k ≤ n` such that every `CPSpaceProof` of `cliqueColoringSplitCNF n k` has
   `A * n ^ d ≤ π.steps.length`. -/
theorem cp_const_space_requires_exp_length_on_pudlak :
    (∀ (t n : Nat), 2 ≤ t → 2048 * t ^ 8 ≤ n →
      ∃ π : CPSpaceProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        cpLineSpace π ≤ 5 ∧
        2 ^ t ≤ π.steps.length + 2 ∧
        (∀ π' : CPSpaceProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
          2 ^ t - 2 ≤ π'.steps.length)) ∧
    (∀ A d : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∃ k : Nat, k ≤ n ∧
        ∀ π : CPSpaceProof (cliqueColoringSplitCNF n k).toCNF,
          A * n ^ d ≤ π.steps.length) := by
  refine ⟨?_, ?_⟩
  · intro t n ht hn
    have hk : 1 ≤ t ^ 2 + 1 := Nat.le_add_left 1 (t ^ 2)
    let cw := cp_const_space_refutes_clique_coloring (n := n) (k := t ^ 2 + 1) hk
    refine ⟨cw.1, cw.2, (cp_pudlak_exp_length_lb ht hn cw.1).1, ?_⟩
    intro π'
    exact (cp_pudlak_exp_length_lb ht hn π').2
  · intro A d
    obtain ⟨N, hN⟩ := cutting_planes_clique_coloring_superpoly_lower_bound A d
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨k, hkn, hbound⟩ := hN n hn
    refine ⟨k, hkn, fun π => ?_⟩
    have hlt := hbound (cpSpace_to_cpProof π)
    have hdag := cpSpace_to_cpProof_size_le π
    omega

end PNP.GalesiPudlakThapenCPSpace
