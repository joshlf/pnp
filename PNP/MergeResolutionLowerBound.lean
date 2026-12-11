/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MergeResolutionCore
import PNP.MergeResolutionDAG
import PNP.MergeResolutionPrune

/-!
# Quadratic Separation Between Merge Resolution (`RMA`) and General Resolution (`Section 5`)

This module formalizes the `O(n log n)` vs `Omega(n^2 log n)` lower bound and structural
consequences of Vinyals, Li, Fleming, Kolokolova, and Ganesh (*SAT 2023*,
`https://doi.org/10.4230/LIPIcs.SAT.2023.27`; preprint `arXiv:2304.09422v1`,
`https://doi.org/10.48550/arXiv.2304.09422`), incorporating all audited repairs `[VLFK23-E3..E5]`:

1. **Unified `ChainCNF` & `FormulaF` (`[VLFK23-E4]`):**
   `ChainCNF k m n hasTail` covers both `FormulaF l m n` (`hasTail = false`) and random-restriction
   images where `J_l != *` leaves a trailing unit clause `¬z_{mk}` (`hasTail = true`), backed by
   an explicit witness on `FormulaF 4 2 3` under `(∗, true, false, false)`.
2. **`Lemma 5.2` (`O(l * (m + n))` `DAGRes` Upper Bound):**
   Constructive `DAGResProof (FormulaF l m n)` of size `≤ 4 * l * n + 6 * m * l + 2`.
3. **`[VLFK23-E3]` Threshold Repair (`l = 60 * ceilLog2 n`) & Pure-`Nat` `Lemma 5.5`:**
   Constructive counterexample proving `L <= n^3 = 2^(l/16) > (4/3)^(l/8)` fails for all `b >= 1`
   at `l = 48 * b`, paired with an exact `0`-Mathlib `4^l` finite-counting proof of `Lemma 5.5`
   at `l = 60 * ceilLog2 n`.
4. **Syntactic Restriction `s(·)`, `NoWReuse` (`Lemmas 5.3–5.6`), `psi_i` Decomposition, &
   `Theorem 5.1` (`[VLFK23-E5]`):**
   Complete proof of the `Omega(n^2 log n)` lower bound for both `RMARefutation` and
   `ExactGeneralRMADAG` (resolving all index typos and exact `(n - 2)(l - mu)/2` bounds), plus
   `Corollary 5.11` (weakening speedup) and `Corollary 5.12` (non-closure under restrictions).
-/

set_option autoImplicit false

namespace PNP.MergeResolutionLowerBound

open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP (PSimulates cnfSize cnfSize_le)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem dagResSystem)
open PNP.CDCLAssertingLearningCore
open PNP.CDCLRestartsEquivDAGRes
open PNP.MergeResolutionCore
open PNP.MergeResolutionDAG
open PNP.MergeResolutionPrune

/-! ## Section 1: Unified `ChainCNF`, `FormulaF`, & `[VLFK23-E4]` -/

/-- Number of `X` variables in `ChainCNF k m n hasTail`: `m * k` when `hasTail = true`,
else `m * k - 1`. -/
def xVarCount (k m : Nat) (hasTail : Bool) : Nat :=
  if hasTail then m * k else m * k - 1

/-- Total number of variables in `ChainCNF k m n hasTail`. -/
def chainNumVars (k m n : Nat) (hasTail : Bool) : Nat :=
  xVarCount k m hasTail + k * n

/-- Index of the `i`-th `X` variable (`i < xVarCount k m hasTail`). -/
def xVarIdx {k m n : Nat} {hasTail : Bool} (i : Nat) (hi : i < xVarCount k m hasTail) :
    Fin (chainNumVars k m n hasTail) :=
  ⟨i, Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩

/-- Index of `W`-block variable `w_{j, q}` (`j : Fin k`, `q : Fin n`). -/
def wVarIdx {k m n : Nat} {hasTail : Bool} (j : Fin k) (q : Fin n) :
    Fin (chainNumVars k m n hasTail) :=
  ⟨xVarCount k m hasTail + j.1 * n + q.1, by
    have h1 : j.1 * n + q.1 < k * n := by
      have hjn : j.1 * n + n ≤ k * n := by
        have := Nat.mul_le_mul_right n j.2
        rwa [Nat.succ_mul] at this
      omega
    unfold chainNumVars; omega⟩

/-- Predicate identifying `W` variables (indices `≥ xVarCount k m hasTail`). -/
def isWVar {k m n : Nat} {hasTail : Bool} (v : Fin (chainNumVars k m n hasTail)) : Bool :=
  decide (xVarCount k m hasTail ≤ v.1)

/-- Which `W`-block `j < k` a variable `v` belongs to, if `isWVar v`. -/
def wBlockOf? (k m n : Nat) (hasTail : Bool) (hn : 0 < n)
    (v : Fin (chainNumVars k m n hasTail)) : Option (Fin k) :=
  if h : xVarCount k m hasTail ≤ v.1 then
    let off := v.1 - xVarCount k m hasTail
    have hoff : off < k * n := by have := v.2; unfold chainNumVars at this; omega
    some ⟨off / n, (Nat.div_lt_iff_lt_mul hn).mpr hoff⟩
  else none

/-- Every `wVarIdx j q` belongs to block `j` (`hn : 0 < n`). -/
theorem wBlockOf_wVarIdx {k m n : Nat} {hasTail : Bool} (hn : 0 < n) (j : Fin k) (q : Fin n) :
    wBlockOf? k m n hasTail hn (wVarIdx j q) = some j := by
  unfold wBlockOf? wVarIdx
  have hge : xVarCount k m hasTail ≤ xVarCount k m hasTail + j.1 * n + q.1 := by omega
  simp only [hge, ↓reduceDIte, Option.some.injEq, Fin.ext_iff]
  change (xVarCount k m hasTail + j.1 * n + q.1 - xVarCount k m hasTail) / n = j.1
  rw [show xVarCount k m hasTail + j.1 * n + q.1 - xVarCount k m hasTail = j.1 * n + q.1 by omega,
    Nat.add_comm (j.1 * n) q.1, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt q.2]
  omega

/-- Every `xVarIdx i hi` has `wBlockOf? = none`. -/
theorem wBlockOf_xVarIdx {k m n : Nat} {hasTail : Bool} (hn : 0 < n) (i : Nat)
    (hi : i < xVarCount k m hasTail) :
    wBlockOf? k m n hasTail hn (xVarIdx i hi) = none := by
  unfold wBlockOf? xVarIdx
  simp only [Nat.not_le_of_lt hi, ↓reduceDIte]

/-- Equality clause `B_{j, q, b}` enforcing `w_{j, q} = w_{j, q + 1}` (`q + 1 < n`). -/
def wEqClause {k m n : Nat} {hasTail : Bool} (j : Fin k) (q : Nat) (hq : q + 1 < n)
    (b : Bool) : Clause (chainNumVars k m n hasTail) :=
  [⟨wVarIdx j ⟨q, by omega⟩, b⟩, ⟨wVarIdx j ⟨q + 1, hq⟩, !b⟩]

/-- All `W`-equality clauses `B_{j, q, b}` (`j < k`, `q < n - 1`, `b ∈ {true, false}`). -/
def chainWClauses (k m n : Nat) (hasTail : Bool) : CNF (chainNumVars k m n hasTail) :=
  (List.finRange k).flatMap fun j =>
    (List.finRange (n - 1)).flatMap fun q =>
      [wEqClause j q.1 (Nat.add_lt_of_lt_sub q.2) true,
        wEqClause j q.1 (Nat.add_lt_of_lt_sub q.2) false]

/-- Guard literals `(w_{î, 0}^(!b) ∨ w_{î, n - 1}^(!b))` for `(w_{î,0} = w_{î,n-1}) → ·`. -/
def aGuardLits {k m n : Nat} {hasTail : Bool} (hn : 0 < n) (j : Fin k) (b : Bool) :
    Clause (chainNumVars k m n hasTail) :=
  [⟨wVarIdx j ⟨0, hn⟩, !b⟩, ⟨wVarIdx j ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, !b⟩]

/-- `X`-implication literals for step `i : Fin (m * k)`: `¬x_{i-1}` (when `i > 0`) and `+x_i`
(when `i < xVarCount k m hasTail`). -/
def aXStepLits (k m n : Nat) (hasTail : Bool) (i : Fin (m * k)) :
    Clause (chainNumVars k m n hasTail) :=
  let prevL := if hp : 0 < i.1 then
    [⟨xVarIdx (i.1 - 1) (by
      have hi := i.2; unfold xVarCount; cases hasTail <;> simp <;> omega), false⟩]
    else []
  let nextL := if hn : i.1 < xVarCount k m hasTail then [⟨xVarIdx i.1 hn, true⟩] else []
  prevL ++ nextL

/-- Clause `A_{i, b}` (`i : Fin (m * k)`, `b : Bool`) encoding
`(w_{i % k, 0} = w_{i % k, n - 1}) → (x_{i - 1} → x_i)`. -/
def xChainClause {k m n : Nat} {hasTail : Bool} (hk : 0 < k) (hn : 0 < n)
    (i : Fin (m * k)) (b : Bool) : Clause (chainNumVars k m n hasTail) :=
  aGuardLits hn ⟨i.1 % k, Nat.mod_lt _ hk⟩ b ++ aXStepLits k m n hasTail i

/-- Optional unit clause `[¬x_{m * k - 1}]` present whenever `hasTail = true` (`[VLFK23-E4]`). -/
def xTailClauses (k m n : Nat) (hk : 0 < k) (hm : 0 < m) (hasTail : Bool) :
    CNF (chainNumVars k m n hasTail) :=
  if h : hasTail then
    [[⟨xVarIdx (m * k - 1) (by
      have hmk : 0 < m * k := Nat.mul_pos hm hk
      unfold xVarCount; simp [h]; omega), false⟩]]
  else []

/-- All `X`-clauses of `ChainCNF k m n hasTail`. -/
def chainXClauses (k m n : Nat) (hk : 0 < k) (hm : 0 < m) (hn : 0 < n) (hasTail : Bool) :
    CNF (chainNumVars k m n hasTail) :=
  (List.finRange (m * k)).flatMap (fun i =>
    [xChainClause hk hn i true, xChainClause hk hn i false]) ++
  xTailClauses k m n hk hm hasTail

/-- Unified chain CNF covering both `FormulaF l m n` (`hasTail = false`) and restriction images
when `J_l ≠ *` (`hasTail = true`, adding `¬z_{mk}` `[VLFK23-E4]`). -/
def ChainCNF (k m n : Nat) (hk : 0 < k) (hm : 0 < m) (hn : 0 < n) (hasTail : Bool) :
    CNF (chainNumVars k m n hasTail) :=
  chainWClauses k m n hasTail ++ chainXClauses k m n hk hm hn hasTail

/-- Standard VLFK '23 separating formula family `F_{l, m, n}` (`hasTail = false`). -/
abbrev FormulaF (l m n : Nat) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) :
    CNF (chainNumVars l m n false) :=
  ChainCNF l m n hl hm hn false

/-- Exact clause count of `ChainCNF k m n hasTail`:
`2 * k * (n - 1) + 2 * m * k + (if hasTail then 1 else 0)`. -/
theorem chainCNF_length (k m n : Nat) (hk : 0 < k) (hm : 0 < m) (hn : 0 < n) (hasTail : Bool) :
    (ChainCNF k m n hk hm hn hasTail).length =
      2 * k * (n - 1) + 2 * m * k + if hasTail then 1 else 0 := by
  unfold ChainCNF chainWClauses chainXClauses xTailClauses
  simp only [List.length_append]
  have hflat : ∀ {N : Nat} (M : Nat) (xs : List (Fin N))
      (f : Fin N → List (Clause (chainNumVars k m n hasTail))),
      (∀ x, (f x).length = M) → (xs.flatMap f).length = xs.length * M := by
    intro N M xs f hf
    induction xs with
    | nil => simp
    | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, hf x, ih,
          Nat.succ_mul]
        omega
  have hw : ((List.finRange k).flatMap fun j =>
      (List.finRange (n - 1)).flatMap fun q =>
        [@wEqClause k m n hasTail j q.1 (Nat.add_lt_of_lt_sub q.2) true,
          @wEqClause k m n hasTail j q.1 (Nat.add_lt_of_lt_sub q.2) false]).length =
      2 * k * (n - 1) := by
    rw [hflat (2 * (n - 1)) (List.finRange k) _ (fun j => by
      rw [hflat 2 (List.finRange (n - 1)) _ (fun _ => rfl), List.length_finRange, Nat.mul_comm])]
    rw [List.length_finRange, Nat.mul_left_comm k 2 (n - 1), Nat.mul_assoc 2 k (n - 1)]
  have hx : ((List.finRange (m * k)).flatMap fun i =>
      [@xChainClause k m n hasTail hk hn i true,
        @xChainClause k m n hasTail hk hn i false]).length = 2 * m * k := by
    rw [hflat 2 (List.finRange (m * k)) _ (fun _ => rfl), List.length_finRange,
      Nat.mul_comm (m * k) 2, Nat.mul_assoc]
  rw [hw, hx]
  cases hasTail with
  | false => simp
  | true => simp; omega

/-- All `W`-clauses of `ChainCNF` are satisfied by the all-`false` assignment. -/
theorem chainWClauses_satisfiable (k m n : Nat) (hasTail : Bool) :
    CNF.eval (chainWClauses k m n hasTail) (fun _ => false) = true := by
  rw [CNF.eval_eq_true_iff]
  intro c hc
  unfold chainWClauses at hc
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain ⟨j, _, q, _, hceq⟩ := hc
  rw [Clause.eval_eq_true_iff]
  rcases hceq with rfl | rfl
  · exact ⟨⟨wVarIdx j ⟨q.1 + 1, by omega⟩, false⟩,
      List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  · exact ⟨⟨wVarIdx j ⟨q.1, by omega⟩, false⟩, List.mem_cons_self, rfl⟩

private theorem wVarIdx_inj {k m n : Nat} {hasTail : Bool} {j₁ j₂ : Fin k} {q₁ q₂ : Fin n}
    (h : @wVarIdx k m n hasTail j₁ q₁ = wVarIdx j₂ q₂) : j₁ = j₂ ∧ q₁ = q₂ := by
  have hv := congrArg Fin.val h
  dsimp only [wVarIdx] at hv
  have hmod : j₁.1 * n + q₁.1 = j₂.1 * n + q₂.1 := by omega
  have h1 := congrArg (· / n) hmod
  have h2 := congrArg (· % n) hmod
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) q₁.2
  rw [Nat.add_comm (j₁.1 * n) q₁.1, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt q₁.2,
    Nat.add_comm (j₂.1 * n) q₂.1, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt q₂.2,
    Nat.zero_add, Nat.zero_add] at h1
  rw [Nat.add_comm (j₁.1 * n) q₁.1, Nat.add_comm (j₂.1 * n) q₂.1,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q₁.2,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q₂.2] at h2
  exact ⟨Fin.ext h1, Fin.ext h2⟩

private theorem xVarIdx_ne_wVarIdx {k m n : Nat} {hasTail : Bool} {i : Nat}
    (hi : i < xVarCount k m hasTail) (j : Fin k) (q : Fin n) :
    @xVarIdx k m n hasTail i hi ≠ wVarIdx j q := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [xVarIdx, wVarIdx] at hv
  omega

/-- Every clause in `ChainCNF k m n hasTail` (`2 ≤ n`) is non-tautological. -/
theorem chainCNF_isNonTaut {k m n : Nat} (hk : 0 < k) (hm : 0 < m) (hn : 2 ≤ n)
    (hasTail : Bool) : ∀ c ∈ ChainCNF k m n hk hm (by omega) hasTail, IsNonTaut c := by
  intro c hc ⟨l, hl1, hl2⟩
  unfold ChainCNF at hc
  rcases List.mem_append.mp hc with hw | hx
  · unfold chainWClauses at hw
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hw
    obtain ⟨j, _, q, _, rfl | rfl⟩ := hw <;>
    · simp only [wEqClause, List.mem_cons, List.not_mem_nil, or_false] at hl1 hl2
      rcases hl1 with rfl | rfl <;> rcases hl2 with h2 | h2
      · cases h2
      · have hqv := congrArg Fin.val (wVarIdx_inj (congrArg Lit.var h2)).2; simp at hqv
      · have hqv := congrArg Fin.val (wVarIdx_inj (congrArg Lit.var h2)).2; simp at hqv
      · cases h2
  · unfold chainXClauses at hx
    rcases List.mem_append.mp hx with hxi | hxt
    · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hxi
      obtain ⟨i, _, rfl | rfl⟩ := hxi <;>
      · simp only [xChainClause, List.mem_append] at hl1 hl2
        rcases hl1 with h1 | h1 <;> rcases hl2 with h2 | h2
        · simp only [aGuardLits, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> cases congrArg Lit.sign h2
        · simp only [aGuardLits, List.mem_cons, List.not_mem_nil, or_false] at h1
          simp only [aXStepLits, List.mem_append] at h2
          rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;>
            (split_ifs at h2 with hcond <;> simp only [List.mem_singleton, List.not_mem_nil] at h2) <;>
            (have hi := i.2; have hvar := congrArg Fin.val (congrArg Lit.var h2)
             cases hasTail <;>
               simp only [litNeg, xVarIdx, wVarIdx, xVarCount, Bool.false_eq_true, ↓reduceIte] at hvar hcond <;>
               omega)
        · simp only [aGuardLits, List.mem_cons, List.not_mem_nil, or_false] at h2
          simp only [aXStepLits, List.mem_append] at h1
          rcases h2 with h2 | h2 <;> rcases h1 with h1 | h1 <;>
            (split_ifs at h1 with hcond <;> simp only [List.mem_singleton, List.not_mem_nil] at h1) <;>
            (rw [h1] at h2; have hi := i.2; have hvar := congrArg Fin.val (congrArg Lit.var h2)
             cases hasTail <;>
               simp only [litNeg, xVarIdx, wVarIdx, xVarCount, Bool.false_eq_true, ↓reduceIte] at hvar hcond <;>
               omega)
        · simp only [aXStepLits, List.mem_append] at h1 h2
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · by_cases h0 : 0 < i.1
            · simp only [h0, ↓reduceDIte, List.mem_singleton] at h1 h2
              rw [h1] at h2; cases h2
            · simp only [h0, ↓reduceDIte, List.not_mem_nil] at h1
          · split_ifs at h1 <;> split_ifs at h2 <;>
              simp only [List.mem_singleton, List.not_mem_nil] at h1 h2;
              (rw [h1] at h2; have hv := congrArg Fin.val (congrArg Lit.var h2)
               dsimp only [litNeg, xVarIdx] at hv; omega)
          · split_ifs at h1 <;> split_ifs at h2 <;>
              simp only [List.mem_singleton, List.not_mem_nil] at h1 h2;
              (rw [h1] at h2; have hv := congrArg Fin.val (congrArg Lit.var h2)
               dsimp only [litNeg, xVarIdx] at hv; omega)
          · by_cases hnx : i.1 < xVarCount k m hasTail
            · simp only [hnx, ↓reduceDIte, List.mem_singleton] at h1 h2
              rw [h1] at h2; cases h2
            · simp only [hnx, ↓reduceDIte, List.not_mem_nil] at h1
    · unfold xTailClauses at hxt
      split_ifs at hxt with ht
      · simp only [List.mem_singleton] at hxt; subst hxt
        simp only [List.mem_singleton] at hl1 hl2; subst hl1; cases hl2
      · cases hxt

/-- Every clause in `chainWClauses k m n hasTail` is supported exclusively on `W` variables. -/
theorem chainWClauses_all_wVars {k m n : Nat} {hasTail : Bool} :
    ∀ c ∈ chainWClauses k m n hasTail, ∀ l ∈ c, isWVar l.var = true := by
  intro c hc l hl
  unfold chainWClauses at hc
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain ⟨j, _, q, _, rfl | rfl⟩ := hc <;>
  · simp only [wEqClause, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> exact decide_eq_true (by dsimp only [wVarIdx]; omega)

/-- Explicit `[VLFK23-E4]` witness on `F_{4, 2, 3}` under `J = [none, some true, some false, some false]`:
`ChainCNF 1 2 3 true` retains `2` `X`-variables plus unit clause `[¬z_1]` and remains unsatisfiable. -/
theorem chainTail_f423_witness :
    let F := FormulaF 4 2 3 (by decide) (by decide) (by decide)
    let C := ChainCNF 1 2 3 (by decide) (by decide) (by decide) true
    F.length = 32 ∧ C.length = 9 ∧
    xVarCount 1 2 false = 1 ∧ xVarCount 1 2 true = 2 ∧
    [⟨xVarIdx (k := 1) (m := 2) (n := 3) (hasTail := true) 1 (by decide), false⟩] ∈ C ∧
    CNF.Unsatisfiable C := by
  intro F C
  refine ⟨by decide, by decide, rfl, rfl, by decide, fun a => ?_⟩
  have hfin : ∀ b0 b1 b2 b3 b4 : Bool,
      CNF.eval C (fun v => match v.1 with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4) =
        false := by decide
  have heq : a = (fun v : Fin (chainNumVars 1 2 3 true) =>
      match v.1 with
      | 0 => a ⟨0, by decide⟩
      | 1 => a ⟨1, by decide⟩
      | 2 => a ⟨2, by decide⟩
      | 3 => a ⟨3, by decide⟩
      | _ => a ⟨4, by decide⟩) := by
    funext ⟨v, hv⟩
    have h5 : chainNumVars 1 2 3 true = 5 := rfl
    rw [h5] at hv
    rcases v with _ | _ | _ | _ | _ | _ <;> [rfl; rfl; rfl; rfl; rfl; (exfalso; omega)]
  conv_lhs => rw [heq]
  exact hfin (a ⟨0, by decide⟩) (a ⟨1, by decide⟩) (a ⟨2, by decide⟩) (a ⟨3, by decide⟩)
    (a ⟨4, by decide⟩)

/-! ## Section 2: `Lemma 5.2` — `O(l * (m + n))` `DAGRes` Upper Bound -/

private structure ChainDAGBuild {V : Nat} (cnf : CNF V) where
  steps : List (DAGResStep V)
  clauses : List (Clause V)
  len_eq : clauses.length = steps.length
  clauses_eq : clauses = steps.map DAGResStep.clause
  valid : dagStepsValid cnf [] steps = true

private def ChainExt {V : Nat} {cnf : CNF V} (b b' : ChainDAGBuild cnf) : Prop :=
  b.steps.length ≤ b'.steps.length ∧ ∀ i < b.steps.length, b'.clauses[i]? = b.clauses[i]?

private theorem chainExt_refl {V : Nat} {cnf : CNF V} (b : ChainDAGBuild cnf) : ChainExt b b :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

private theorem chainExt_trans {V : Nat} {cnf : CNF V} {b₁ b₂ b₃ : ChainDAGBuild cnf}
    (h12 : ChainExt b₁ b₂) (h23 : ChainExt b₂ b₃) : ChainExt b₁ b₃ :=
  ⟨Nat.le_trans h12.1 h23.1, fun i hi => by
    rw [h23.2 i (Nat.lt_of_lt_of_le hi h12.1), h12.2 i hi]⟩

private theorem dagStepsValid_app {V : Nat} {cnf : CNF V} {s₁ s₂ : List (DAGResStep V)} :
    ∀ {prev : List (Clause V)},
      dagStepsValid cnf prev (s₁ ++ s₂) =
        (dagStepsValid cnf prev s₁ && dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂) := by
  induction s₁ with
  | nil => intro prev; simp [dagStepsValid]
  | cons s ss ih =>
      intro prev; simp only [List.cons_append, dagStepsValid, List.map_cons, ih, Bool.and_assoc,
        List.append_assoc, List.nil_append]

private def chainPush {V : Nat} {cnf : CNF V} (b : ChainDAGBuild cnf) (s : DAGResStep V)
    (hs : s.isValid cnf b.clauses = true) : ChainDAGBuild cnf where
  steps := b.steps ++ [s]
  clauses := b.clauses ++ [s.clause]
  len_eq := by simp [b.len_eq]
  clauses_eq := by simp [b.clauses_eq]
  valid := by
    rw [dagStepsValid_app, b.valid, Bool.true_and, List.nil_append, ← b.clauses_eq]
    simp [dagStepsValid, hs]

private theorem chainPush_ext {V : Nat} {cnf : CNF V} (b : ChainDAGBuild cnf) (s : DAGResStep V)
    (hs : s.isValid cnf b.clauses = true) : ChainExt b (chainPush b s hs) :=
  ⟨by simp [chainPush], fun _ hi => List.getElem?_append_left (by rw [b.len_eq]; exact hi)⟩

private theorem chainPush_get {V : Nat} {cnf : CNF V} (b : ChainDAGBuild cnf) (s : DAGResStep V)
    (hs : s.isValid cnf b.clauses = true) :
    (chainPush b s hs).clauses[b.steps.length]? = some s.clause := by
  dsimp only [chainPush]
  rw [List.getElem?_append_right (by rw [b.len_eq])]
  simp [b.len_eq]

private theorem dagResolve_isValid {V : Nat} {cnf : CNF V} {cls : List (Clause V)}
    {iL iR : Nat} {cL cR c : Clause V} {v : Fin V}
    (hL : cls[iL]? = some cL) (hR : cls[iR]? = some cR) (hr : IsExactResolve cL cR v c) :
    (DAGResStep.resolve v iL iR c).isValid cnf cls = true := by
  dsimp only [DAGResStep.isValid]; rw [hL, hR]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨hr.1, hr.2.1⟩, fun lt h => ?_⟩, fun lt h => ?_⟩
  · exact (em (lt = ⟨v, true⟩)).imp id (fun he => (hr.2.2 lt).mpr (Or.inl ⟨h, he⟩))
  · exact (em (lt = ⟨v, false⟩)).imp id (fun he => (hr.2.2 lt).mpr (Or.inr ⟨h, he⟩))

private theorem exactResolve_pair_order {V : Nat} {a b c : Fin V} {sa sb sc : Bool}
    (hab : a ≠ b) (hbc : b ≠ c) (_hac : a ≠ c) :
    IsExactResolveEither [⟨a, sa⟩, ⟨b, sb⟩] [⟨b, !sb⟩, ⟨c, sc⟩] b [⟨a, sa⟩, ⟨c, sc⟩] := by
  cases sb with
  | true =>
      refine Or.inl ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self, fun l => ?_⟩
      simp only [Bool.not_true, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inl ⟨Or.inl rfl, fun h => hab (congrArg Lit.var h)⟩
        · exact Or.inr ⟨Or.inr rfl, fun h => hbc (congrArg Lit.var h).symm⟩
      · rintro (⟨rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩)
        · exact Or.inl rfl
        · exact absurd rfl hne
        · exact absurd rfl hne
        · exact Or.inr rfl
  | false =>
      refine Or.inr ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, fun l => ?_⟩
      simp only [Bool.not_false, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inr ⟨Or.inl rfl, fun h => hab (congrArg Lit.var h)⟩
        · exact Or.inl ⟨Or.inr rfl, fun h => hbc (congrArg Lit.var h).symm⟩
      · rintro (⟨rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩)
        · exact absurd rfl hne
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact absurd rfl hne

private theorem deriveWBlockChain {k m n : Nat} {hasTail : Bool} (hk : 0 < k) (hm : 0 < m)
    (hn : 2 ≤ n) (j : Fin k) (b0 : Bool) :
    ∀ (t : Nat) (ht : t + 1 < n) (b : ChainDAGBuild (ChainCNF k m n hk hm (by omega) hasTail)),
      ∃ b' : ChainDAGBuild (ChainCNF k m n hk hm (by omega) hasTail),
        ChainExt b b' ∧ b'.steps.length ≤ b.steps.length + 2 * (t + 1) ∧
        ∃ idx : Nat, idx < b'.steps.length ∧
          b'.clauses[idx]? = some [⟨wVarIdx j ⟨0, by omega⟩, b0⟩, ⟨wVarIdx j ⟨t + 1, ht⟩, !b0⟩]
  | 0, ht, b => by
      let ax : Clause (chainNumVars k m n hasTail) := wEqClause j 0 ht b0
      have hax : ax ∈ ChainCNF k m n hk hm (by omega) hasTail := by
        refine List.mem_append_left _ ?_
        unfold chainWClauses
        refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_flatMap.mpr
          ⟨⟨0, by omega⟩, List.mem_finRange _, by cases b0 <;> simp [ax]⟩⟩
      let b1 := chainPush b (.axiomClause ax) (decide_eq_true hax)
      exact ⟨b1, chainPush_ext b _ _, by simp [b1, chainPush], b.steps.length,
        by simp [b1, chainPush],
        by cases b0 <;> exact chainPush_get b (.axiomClause ax) (decide_eq_true hax)⟩
  | t + 1, ht, b => by
      obtain ⟨b1, hex1, hlen1, i1, hi1, hc1⟩ := deriveWBlockChain hk hm hn j b0 t (by omega) b
      let ax : Clause (chainNumVars k m n hasTail) := wEqClause j (t + 1) ht b0
      have hax : ax ∈ ChainCNF k m n hk hm (by omega) hasTail := by
        refine List.mem_append_left _ ?_
        unfold chainWClauses
        refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_flatMap.mpr
          ⟨⟨t + 1, by omega⟩, List.mem_finRange _, by cases b0 <;> simp [ax]⟩⟩
      let b2 := chainPush b1 (.axiomClause ax) (decide_eq_true hax)
      have hc1' : b2.clauses[i1]? =
          some [⟨wVarIdx j ⟨0, by omega⟩, b0⟩, ⟨wVarIdx j ⟨t + 1, Nat.lt_of_succ_lt ht⟩, !b0⟩] := by
        dsimp only [b2]; rw [(chainPush_ext b1 (.axiomClause ax) (decide_eq_true hax)).2 i1 hi1]; exact hc1
      have hc2' : b2.clauses[b1.steps.length]? = some ax :=
        chainPush_get b1 (.axiomClause ax) (decide_eq_true hax)
      let resC : Clause (chainNumVars k m n hasTail) :=
        [⟨wVarIdx j ⟨0, by omega⟩, b0⟩, ⟨wVarIdx j ⟨t + 2, ht⟩, !b0⟩]
      let piv : Fin (chainNumVars k m n hasTail) := wVarIdx j ⟨t + 1, Nat.lt_of_succ_lt ht⟩
      have hne01 : wVarIdx (k := k) (m := m) (n := n) (hasTail := hasTail) j ⟨0, by omega⟩ ≠ piv :=
        fun h => by
          have hv := congrArg Fin.val (wVarIdx_inj h).2; dsimp only [piv] at hv; omega
      have hne12 : piv ≠ wVarIdx (k := k) (m := m) (n := n) (hasTail := hasTail) j ⟨t + 2, ht⟩ :=
        fun h => by
          have hv := congrArg Fin.val (wVarIdx_inj h).2; dsimp only [piv] at hv; omega
      have hne02 : wVarIdx (k := k) (m := m) (n := n) (hasTail := hasTail) j ⟨0, by omega⟩ ≠
          wVarIdx j ⟨t + 2, ht⟩ :=
        fun h => by have hv := congrArg Fin.val (wVarIdx_inj h).2; dsimp only at hv; omega
      have hres := exactResolve_pair_order (sa := b0) (sb := !b0) (sc := !b0) hne01 hne12 hne02
      have hres' : IsExactResolveEither
          [⟨wVarIdx j ⟨0, by omega⟩, b0⟩, ⟨piv, !b0⟩]
          ax piv resC := by
        cases b0 <;> simpa only [Bool.not_not, Bool.not_false, Bool.not_true,
          ax, wEqClause, resC, piv] using hres
      have hstep : ∃ st : DAGResStep (chainNumVars k m n hasTail),
          st.isValid (ChainCNF k m n hk hm (by omega) hasTail) b2.clauses = true ∧
          st.clause = resC :=
        hres'.elim
          (fun hL => ⟨_, dagResolve_isValid hc1' hc2' hL, rfl⟩)
          (fun hR => ⟨_, dagResolve_isValid hc2' hc1' hR, rfl⟩)
      obtain ⟨st, hstv, hstc⟩ := hstep
      let b3 := chainPush b2 st hstv
      have hc3 : b3.clauses[b2.steps.length]? = some resC := by
        rw [← hstc]; exact chainPush_get b2 st hstv
      exact ⟨b3, chainExt_trans hex1 (chainExt_trans (chainPush_ext b1 _ _) (chainPush_ext b2 _ _)),
        by simp [b3, b2, chainPush]; omega, b2.steps.length, by simp [b3, chainPush], hc3⟩

private theorem buildAllWBlocks {k m n : Nat} {hasTail : Bool} (hk : 0 < k) (hm : 0 < m)
    (hn : 2 ≤ n) :
    ∀ (t : Nat), t ≤ k → ∀ (b : ChainDAGBuild (ChainCNF k m n hk hm (by omega) hasTail)),
      ∃ b' : ChainDAGBuild (ChainCNF k m n hk hm (by omega) hasTail),
        ChainExt b b' ∧ b'.steps.length ≤ b.steps.length + 4 * t * n ∧
        ∀ j : Fin k, j.1 < t →
          (∃ idxP < b'.steps.length, b'.clauses[idxP]? =
            some [⟨wVarIdx j ⟨0, by omega⟩, true⟩, ⟨wVarIdx j ⟨n - 1, by omega⟩, false⟩]) ∧
          (∃ idxN < b'.steps.length, b'.clauses[idxN]? =
            some [⟨wVarIdx j ⟨0, by omega⟩, false⟩, ⟨wVarIdx j ⟨n - 1, by omega⟩, true⟩])
  | 0, _, b => ⟨b, chainExt_refl b, by simp, fun _ h => by cases h⟩
  | t + 1, ht, b => by
      obtain ⟨b1, ex1, hl1, ih⟩ := buildAllWBlocks hk hm hn t (by omega) b
      let j₀ : Fin k := ⟨t, ht⟩
      obtain ⟨b2, ex2, hl2, iP, hiP, hcP⟩ :=
        deriveWBlockChain hk hm hn j₀ true (n - 2) (by omega) b1
      obtain ⟨b3, ex3, hl3, iN, hiN, hcN⟩ :=
        deriveWBlockChain hk hm hn j₀ false (n - 2) (by omega) b2
      have hcP_s : b2.clauses[iP]? =
          some [⟨wVarIdx j₀ ⟨0, by omega⟩, true⟩, ⟨wVarIdx j₀ ⟨n - 1, by omega⟩, false⟩] := by
        simpa [show n - 2 + 1 = n - 1 by omega] using hcP
      have hcN_s : b3.clauses[iN]? =
          some [⟨wVarIdx j₀ ⟨0, by omega⟩, false⟩, ⟨wVarIdx j₀ ⟨n - 1, by omega⟩, true⟩] := by
        simpa [show n - 2 + 1 = n - 1 by omega] using hcN
      refine ⟨b3, chainExt_trans ex1 (chainExt_trans ex2 ex3), ?_, fun j hj => ?_⟩
      · have hmul : 4 * (t + 1) * n = 4 * t * n + 4 * n := by
          calc 4 * (t + 1) * n = (4 * t + 4) * n := by rw [Nat.mul_add, Nat.mul_one]
          _ = 4 * t * n + 4 * n := Nat.add_mul (4 * t) 4 n
        omega
      · by_cases hjt : j.1 = t
        · have hj0 : j = j₀ := Fin.ext hjt
          rw [hj0]
          exact ⟨⟨iP, Nat.lt_of_lt_of_le hiP ex3.1, by rw [ex3.2 iP hiP]; exact hcP_s⟩,
            ⟨iN, hiN, hcN_s⟩⟩
        · obtain ⟨⟨iP', hiP', hcP'⟩, ⟨iN', hiN', hcN'⟩⟩ := ih j (by omega)
          have ex23 := chainExt_trans ex2 ex3
          exact ⟨⟨iP', Nat.lt_of_lt_of_le hiP' ex23.1, by rw [ex23.2 iP' hiP']; exact hcP'⟩,
            ⟨iN', Nat.lt_of_lt_of_le hiN' ex23.1, by rw [ex23.2 iN' hiN']; exact hcN'⟩⟩

private theorem resolveXStepElimW {k m n : Nat} {hasTail : Bool} (hk : 0 < k) (hm : 0 < m)
    (hn : 2 ≤ n) (i : Fin (m * k))
    (b : ChainDAGBuild (ChainCNF k m n hk hm (by omega) hasTail))
    (hW : let j : Fin k := ⟨i.1 % k, Nat.mod_lt _ hk⟩
      (∃ idxP < b.steps.length, b.clauses[idxP]? =
        some [⟨wVarIdx j ⟨0, by omega⟩, true⟩, ⟨wVarIdx j ⟨n - 1, by omega⟩, false⟩]) ∧
      (∃ idxN < b.steps.length, b.clauses[idxN]? =
        some [⟨wVarIdx j ⟨0, by omega⟩, false⟩, ⟨wVarIdx j ⟨n - 1, by omega⟩, true⟩])) :
    ∃ b' : ChainDAGBuild (ChainCNF k m n hk hm (by omega) hasTail),
      ChainExt b b' ∧ b'.steps.length ≤ b.steps.length + 5 ∧
      ∃ idx < b'.steps.length, b'.clauses[idx]? = some (aXStepLits k m n hasTail i) := by
  let j : Fin k := ⟨i.1 % k, Nat.mod_lt _ hk⟩
  let w0 : Fin (chainNumVars k m n hasTail) := wVarIdx j ⟨0, by omega⟩
  let wn : Fin (chainNumVars k m n hasTail) := wVarIdx j ⟨n - 1, by omega⟩
  have h0n : w0 ≠ wn := fun h => by have := congrArg Fin.val (wVarIdx_inj h).2; simp at this; omega
  have haxT : xChainClause hk (by omega : 0 < n) i true ∈
      ChainCNF k m n hk hm (by omega) hasTail := by
    refine List.mem_append_right _ (List.mem_append_left _ ?_)
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_cons_self⟩
  have haxF : xChainClause hk (by omega : 0 < n) i false ∈
      ChainCNF k m n hk hm (by omega) hasTail := by
    refine List.mem_append_right _ (List.mem_append_left _ ?_)
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_cons_of_mem _ List.mem_cons_self⟩
  let X := aXStepLits k m n hasTail i
  have hX_not_w : ∀ {q : Fin n} {sg : Bool}, ⟨wVarIdx j q, sg⟩ ∉ X := by
    intro q sg hmX
    simp only [X, aXStepLits, List.mem_append] at hmX
    rcases hmX with h1 | h1 <;>
    · split_ifs at h1 <;> simp at h1
      exact xVarIdx_ne_wVarIdx _ _ _ h1.1.symm
  obtain ⟨⟨iP, hiP, hcP⟩, ⟨iN, hiN, hcN⟩⟩ := hW
  let b1 := chainPush b (.axiomClause (xChainClause hk (by omega) i true)) (decide_eq_true haxT)
  have hb1_ax : b1.clauses[b.steps.length]? = some (xChainClause hk (by omega) i true) :=
    chainPush_get b _ _
  have hb1_N : b1.clauses[iN]? = some [⟨w0, false⟩, ⟨wn, true⟩] := by
    dsimp only [b1]
    rw [(chainPush_ext b (.axiomClause (xChainClause hk (by omega) i true))
      (decide_eq_true haxT)).2 iN hiN]
    exact hcN
  let cMid1 : Clause (chainNumVars k m n hasTail) := [⟨w0, false⟩] ++ X
  have hr1 : IsExactResolve [⟨w0, false⟩, ⟨wn, true⟩] (xChainClause hk (by omega) i true) wn
      cMid1 := by
    refine ⟨List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), fun l => ?_⟩
    simp only [xChainClause, aGuardLits, Bool.not_true, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, cMid1]
    constructor
    · rintro (rfl | hlX)
      · exact Or.inl ⟨Or.inl rfl, fun h => h0n (congrArg Lit.var h)⟩
      · exact Or.inr ⟨Or.inr hlX, fun h => hX_not_w (h ▸ hlX)⟩
    · rintro (⟨rfl | rfl, hne⟩ | ⟨(rfl | rfl) | hlX, hne⟩)
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact Or.inr hlX
  let st1 : DAGResStep (chainNumVars k m n hasTail) := .resolve wn iN b.steps.length cMid1
  have hv1 : st1.isValid (ChainCNF k m n hk hm (by omega) hasTail) b1.clauses = true :=
    dagResolve_isValid hb1_N hb1_ax hr1
  let b2 := chainPush b1 st1 hv1
  have hb2_c1 : b2.clauses[b1.steps.length]? = some cMid1 := chainPush_get b1 _ _
  let b3 := chainPush b2 (.axiomClause (xChainClause hk (by omega) i false)) (decide_eq_true haxF)
  have hb3_ax : b3.clauses[b2.steps.length]? = some (xChainClause hk (by omega) i false) :=
    chainPush_get b2 _ _
  have hb3_P : b3.clauses[iP]? = some [⟨w0, true⟩, ⟨wn, false⟩] := by
    have ex : ChainExt b b3 :=
      chainExt_trans
        (chainPush_ext b (.axiomClause (xChainClause hk (by omega) i true))
          (decide_eq_true haxT))
        (chainExt_trans (chainPush_ext b1 st1 hv1)
          (chainPush_ext b2 (.axiomClause (xChainClause hk (by omega) i false))
            (decide_eq_true haxF)))
    dsimp only [b3, b2, b1] at ex ⊢
    rw [ex.2 iP hiP]; exact hcP
  let cMid2 : Clause (chainNumVars k m n hasTail) := [⟨w0, true⟩] ++ X
  have hr2 : IsExactResolve (xChainClause hk (by omega) i false) [⟨w0, true⟩, ⟨wn, false⟩] wn
      cMid2 := by
    refine ⟨List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self),
      List.mem_cons_of_mem _ List.mem_cons_self, fun l => ?_⟩
    simp only [xChainClause, aGuardLits, Bool.not_false, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, cMid2]
    constructor
    · rintro (rfl | hlX)
      · exact Or.inr ⟨Or.inl rfl, fun h => h0n (congrArg Lit.var h)⟩
      · exact Or.inl ⟨Or.inr hlX, fun h => hX_not_w (h ▸ hlX)⟩
    · rintro (⟨(rfl | rfl) | hlX, hne⟩ | ⟨rfl | rfl, hne⟩)
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact Or.inr hlX
      · exact Or.inl rfl
      · exact absurd rfl hne
  let st2 : DAGResStep (chainNumVars k m n hasTail) := .resolve wn b2.steps.length iP cMid2
  have hv2 : st2.isValid (ChainCNF k m n hk hm (by omega) hasTail) b3.clauses = true :=
    dagResolve_isValid hb3_ax hb3_P hr2
  let b4 := chainPush b3 st2 hv2
  have hb4_c2 : b4.clauses[b3.steps.length]? = some cMid2 := chainPush_get b3 _ _
  have hb4_c1 : b4.clauses[b1.steps.length]? = some cMid1 := by
    have ex : ChainExt b2 b4 :=
      chainExt_trans
        (chainPush_ext b2 (.axiomClause (xChainClause hk (by omega) i false))
          (decide_eq_true haxF))
        (chainPush_ext b3 st2 hv2)
    dsimp only [b4, b3] at ex ⊢
    rw [ex.2 b1.steps.length (by simp [b2, chainPush])]; exact hb2_c1
  have hr3 : IsExactResolve cMid2 cMid1 w0 X := by
    refine ⟨List.mem_cons_self, List.mem_cons_self, fun l => ?_⟩
    simp only [cMid2, cMid1, List.mem_append, List.mem_singleton]
    constructor
    · intro h; exact Or.inl ⟨Or.inr h, fun he => hX_not_w (he ▸ h)⟩
    · rintro (⟨rfl | hlX, hne⟩ | ⟨rfl | hlX, hne⟩)
      · exact absurd rfl hne
      · exact hlX
      · exact absurd rfl hne
      · exact hlX
  let st3 : DAGResStep (chainNumVars k m n hasTail) :=
    .resolve w0 b3.steps.length b1.steps.length X
  have hv3 : st3.isValid (ChainCNF k m n hk hm (by omega) hasTail) b4.clauses = true :=
    dagResolve_isValid hb4_c2 hb4_c1 hr3
  let b5 := chainPush b4 st3 hv3
  have hb5_X : b5.clauses[b4.steps.length]? = some X := chainPush_get b4 _ _
  have exAll : ChainExt b b5 :=
    chainExt_trans
      (chainPush_ext b (.axiomClause (xChainClause hk (by omega) i true))
        (decide_eq_true haxT))
      (chainExt_trans (chainPush_ext b1 st1 hv1)
        (chainExt_trans
          (chainPush_ext b2 (.axiomClause (xChainClause hk (by omega) i false))
            (decide_eq_true haxF))
          (chainExt_trans (chainPush_ext b3 st2 hv2) (chainPush_ext b4 st3 hv3))))
  exact ⟨b5, exAll, by simp [b5, b4, b3, b2, b1, chainPush],
    b4.steps.length, by simp [b5, chainPush], hb5_X⟩

private theorem resolveXChainPrefix {k m n : Nat} {hasTail : Bool} (hk : 0 < k) (hm : 0 < m)
    (hn : 2 ≤ n) (b0 : ChainDAGBuild (ChainCNF k m n hk hm (by omega) hasTail))
    (hW : ∀ j : Fin k,
      (∃ idxP < b0.steps.length, b0.clauses[idxP]? =
        some [⟨wVarIdx j ⟨0, by omega⟩, true⟩, ⟨wVarIdx j ⟨n - 1, by omega⟩, false⟩]) ∧
      (∃ idxN < b0.steps.length, b0.clauses[idxN]? =
        some [⟨wVarIdx j ⟨0, by omega⟩, false⟩, ⟨wVarIdx j ⟨n - 1, by omega⟩, true⟩])) :
    ∀ (r : Nat), r < m * k → ∀ (b : ChainDAGBuild (ChainCNF k m n hk hm (by omega) hasTail)),
      ChainExt b0 b →
      ∃ b' : ChainDAGBuild (ChainCNF k m n hk hm (by omega) hasTail),
        ChainExt b b' ∧ b'.steps.length ≤ b.steps.length + 6 * (r + 1) ∧
        ∃ idx < b'.steps.length,
          b'.clauses[idx]? = some (if hn' : r < xVarCount k m hasTail then [⟨xVarIdx r hn', true⟩] else [])
  | 0, hr, b, ex => by
      let i0 : Fin (m * k) := ⟨0, hr⟩
      have hW0 := hW ⟨0 % k, Nat.mod_lt _ hk⟩
      have hW0' :
          (∃ idxP < b.steps.length, b.clauses[idxP]? =
            some [⟨wVarIdx ⟨0 % k, Nat.mod_lt _ hk⟩ ⟨0, by omega⟩, true⟩,
                  ⟨wVarIdx ⟨0 % k, Nat.mod_lt _ hk⟩ ⟨n - 1, by omega⟩, false⟩]) ∧
          (∃ idxN < b.steps.length, b.clauses[idxN]? =
            some [⟨wVarIdx ⟨0 % k, Nat.mod_lt _ hk⟩ ⟨0, by omega⟩, false⟩,
                  ⟨wVarIdx ⟨0 % k, Nat.mod_lt _ hk⟩ ⟨n - 1, by omega⟩, true⟩]) :=
        ⟨⟨hW0.1.choose, Nat.lt_of_lt_of_le hW0.1.choose_spec.1 ex.1,
            by rw [ex.2 _ hW0.1.choose_spec.1]; exact hW0.1.choose_spec.2⟩,
          ⟨hW0.2.choose, Nat.lt_of_lt_of_le hW0.2.choose_spec.1 ex.1,
            by rw [ex.2 _ hW0.2.choose_spec.1]; exact hW0.2.choose_spec.2⟩⟩
      obtain ⟨b1, ex1, hl1, idx, hi, hc⟩ := resolveXStepElimW hk hm hn i0 b hW0'
      refine ⟨b1, ex1, by omega, idx, hi, ?_⟩
      simpa [aXStepLits, i0] using hc
  | r + 1, hr, b, ex => by
      obtain ⟨b1, ex1, hl1, i1, hi1, hc1⟩ := resolveXChainPrefix hk hm hn b0 hW r (by omega) b ex
      let ir : Fin (m * k) := ⟨r + 1, hr⟩
      have ex01 := chainExt_trans ex ex1
      have hWj := hW ⟨(r + 1) % k, Nat.mod_lt _ hk⟩
      have hWj' :
          (∃ idxP < b1.steps.length, b1.clauses[idxP]? =
            some [⟨wVarIdx ⟨(r + 1) % k, Nat.mod_lt _ hk⟩ ⟨0, by omega⟩, true⟩,
                  ⟨wVarIdx ⟨(r + 1) % k, Nat.mod_lt _ hk⟩ ⟨n - 1, by omega⟩, false⟩]) ∧
          (∃ idxN < b1.steps.length, b1.clauses[idxN]? =
            some [⟨wVarIdx ⟨(r + 1) % k, Nat.mod_lt _ hk⟩ ⟨0, by omega⟩, false⟩,
                  ⟨wVarIdx ⟨(r + 1) % k, Nat.mod_lt _ hk⟩ ⟨n - 1, by omega⟩, true⟩]) :=
        ⟨⟨hWj.1.choose, Nat.lt_of_lt_of_le hWj.1.choose_spec.1 ex01.1,
            by rw [ex01.2 _ hWj.1.choose_spec.1]; exact hWj.1.choose_spec.2⟩,
          ⟨hWj.2.choose, Nat.lt_of_lt_of_le hWj.2.choose_spec.1 ex01.1,
            by rw [ex01.2 _ hWj.2.choose_spec.1]; exact hWj.2.choose_spec.2⟩⟩
      obtain ⟨b2, ex2, hl2, i2, hi2, hc2⟩ := resolveXStepElimW hk hm hn ir b1 hWj'
      have hrx : r < xVarCount k m hasTail := by unfold xVarCount; cases hasTail <;> simp <;> omega
      have hc1' : b2.clauses[i1]? = some [⟨xVarIdx r hrx, true⟩] := by
        rw [ex2.2 i1 hi1]; simpa [hrx] using hc1
      have hc2' : b2.clauses[i2]? = some (aXStepLits k m n hasTail ir) := hc2
      have haX : aXStepLits k m n hasTail ir =
          [⟨xVarIdx r hrx, false⟩] ++
            (if hn' : r + 1 < xVarCount k m hasTail then [⟨xVarIdx (r + 1) hn', true⟩] else []) := by
        simp [aXStepLits, ir]
      let target : Clause (chainNumVars k m n hasTail) :=
        if hn' : r + 1 < xVarCount k m hasTail then [⟨xVarIdx (r + 1) hn', true⟩] else []
      have hres : IsExactResolve [⟨xVarIdx r hrx, true⟩] (aXStepLits k m n hasTail ir)
          (xVarIdx r hrx) target := by
        rw [haX]
        refine ⟨List.mem_singleton.mpr rfl, List.mem_cons_self, fun l => ?_⟩
        dsimp only [target]
        split_ifs with hn'
        · simp only [List.mem_append, List.mem_singleton]
          constructor
          · rintro rfl
            exact Or.inr ⟨Or.inr rfl, fun he => by
              have := congrArg Fin.val (congrArg Lit.var he); dsimp [xVarIdx] at this; omega⟩
          · rintro (⟨rfl, hne⟩ | ⟨rfl | hl, hne⟩)
            · exact absurd rfl hne
            · exact absurd rfl hne
            · exact hl
        · simp only [List.append_nil, List.mem_singleton, List.not_mem_nil, false_iff]
          rintro (⟨rfl, hne⟩ | ⟨rfl, hne⟩) <;> exact absurd rfl hne
      let st : DAGResStep (chainNumVars k m n hasTail) :=
        .resolve (xVarIdx r hrx) i1 i2 target
      have hst : st.isValid (ChainCNF k m n hk hm (by omega) hasTail) b2.clauses = true :=
        dagResolve_isValid hc1' hc2' hres
      let b3 := chainPush b2 st hst
      exact ⟨b3, chainExt_trans ex1 (chainExt_trans ex2 (chainPush_ext b2 _ _)),
        by simp [b3, chainPush]; omega, b2.steps.length, by simp [b3, chainPush], chainPush_get b2 _ _⟩

private theorem finishChainProof {k m n : Nat} (hk : 0 < k) (hm : 0 < m) (hn : 2 ≤ n) :
    ∀ (hasTail : Bool)
      (bX : ChainDAGBuild (ChainCNF k m n hk hm (by omega) hasTail))
      (idx : Nat), idx < bX.steps.length →
      bX.clauses[idx]? =
        some (if hn' : m * k - 1 < xVarCount k m hasTail then [⟨xVarIdx (m * k - 1) hn', true⟩] else []) →
      ∃ π : DAGResProof (ChainCNF k m n hk hm (by omega) hasTail),
        π.steps.length ≤ bX.steps.length + 2
  | false, bX, idx, _, hcX => by
      have hxnil : ¬ (m * k - 1 < xVarCount k m false) := by unfold xVarCount; simp
      have hcX_nil : bX.clauses[idx]? = some [] := by simpa [hxnil] using hcX
      let st : DAGResStep (chainNumVars k m n false) := .weaken idx []
      have hv : st.isValid (ChainCNF k m n hk hm (by omega) false) bX.clauses = true := by
        dsimp only [st, DAGResStep.isValid]; rw [hcX_nil]; rfl
      let bFin := chainPush bX st hv
      have hne : bFin.steps ≠ [] := fun h => by
        have := congrArg List.length h; simp [bFin, chainPush] at this
      have hlast : (bFin.steps.getLast hne).clause = [] := by
        rw [List.getLast_eq_getElem]
        have h1 : bFin.clauses[bX.steps.length]? = some [] := chainPush_get bX st hv
        have h2 : bFin.steps.length - 1 = bX.steps.length := by simp [bFin, chainPush]
        have hidx_c : bFin.steps.length - 1 < bFin.clauses.length := by
          rw [bFin.len_eq]; exact Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos
        rw [← h2, List.getElem?_eq_getElem hidx_c] at h1
        have heq1 := Option.some.inj h1
        have heq2 : bFin.clauses[bFin.steps.length - 1] =
            (bFin.steps[bFin.steps.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)).clause := by
          simp only [bFin.clauses_eq, List.getElem_map]
        rw [← heq2, heq1]
      exact ⟨⟨bFin.steps, bFin.valid, hne, hlast⟩, by simp [bFin, chainPush]⟩
  | true, bX, idx, hiX, hcX => by
      have hxt : m * k - 1 < xVarCount k m true := by unfold xVarCount; simp; omega
      have hcX_u : bX.clauses[idx]? = some [⟨xVarIdx (m * k - 1) hxt, true⟩] := by
        simpa [hxt] using hcX
      let uNeg : Clause (chainNumVars k m n true) := [⟨xVarIdx (m * k - 1) hxt, false⟩]
      have huNeg : uNeg ∈ ChainCNF k m n hk hm (by omega) true := by
        refine List.mem_append_right _ (List.mem_append_right _ ?_)
        unfold xTailClauses; simp; exact rfl
      let b1 := chainPush bX (.axiomClause uNeg) (decide_eq_true huNeg)
      have hb1_L : b1.clauses[idx]? = some [⟨xVarIdx (m * k - 1) hxt, true⟩] := by
        dsimp only [b1]
        rw [(chainPush_ext bX (.axiomClause uNeg) (decide_eq_true huNeg)).2 idx hiX]; exact hcX_u
      have hb1_R : b1.clauses[bX.steps.length]? = some uNeg := chainPush_get bX _ _
      have hres : IsExactResolve [⟨xVarIdx (m * k - 1) hxt, true⟩] uNeg
          (xVarIdx (m * k - 1) hxt) [] := by
        refine ⟨List.mem_singleton.mpr rfl, List.mem_singleton.mpr rfl, fun l => ?_⟩
        simp only [uNeg, List.mem_singleton, List.not_mem_nil, false_iff]
        rintro (⟨rfl, hne⟩ | ⟨rfl, hne⟩) <;> exact absurd rfl hne
      let st : DAGResStep (chainNumVars k m n true) :=
        .resolve (xVarIdx (m * k - 1) hxt) idx bX.steps.length []
      have hv : st.isValid (ChainCNF k m n hk hm (by omega) true) b1.clauses = true :=
        dagResolve_isValid hb1_L hb1_R hres
      let bFin := chainPush b1 st hv
      have hne : bFin.steps ≠ [] := fun h => by
        have := congrArg List.length h; simp [bFin, b1, chainPush] at this
      have hlast : (bFin.steps.getLast hne).clause = [] := by
        rw [List.getLast_eq_getElem]
        have h1 : bFin.clauses[b1.steps.length]? = some [] := chainPush_get b1 st hv
        have h2 : bFin.steps.length - 1 = b1.steps.length := by simp [bFin, chainPush]
        have hidx_c : bFin.steps.length - 1 < bFin.clauses.length := by
          rw [bFin.len_eq]; exact Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos
        rw [← h2, List.getElem?_eq_getElem hidx_c] at h1
        have heq1 := Option.some.inj h1
        have heq2 : bFin.clauses[bFin.steps.length - 1] =
            (bFin.steps[bFin.steps.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)).clause := by
          simp only [bFin.clauses_eq, List.getElem_map]
        rw [← heq2, heq1]
      exact ⟨⟨bFin.steps, bFin.valid, hne, hlast⟩, by simp [bFin, b1, chainPush]⟩

/-- **`Lemma 5.2` (`DAGRes` Upper Bound):**
Both `FormulaF l m n` (`hasTail = false`) and `ChainCNF l m n true` admit a `DAGResProof`
of length at most `4 * l * n + 6 * m * l + 2` (`O(l * (m + n))`, hence `O(n log n)` for
`l = 60 * ceilLog2 n, m = n`). -/
theorem lemma_5_2_chain_dagRes_upper_bound {k m n : Nat} (hk : 0 < k) (hm : 0 < m) (hn : 2 ≤ n)
    (hasTail : Bool) :
    ∃ π : DAGResProof (ChainCNF k m n hk hm (by omega) hasTail),
      π.size ≤ 4 * k * n + 6 * m * k + 2 := by
  let b0 : ChainDAGBuild (ChainCNF k m n hk hm (by omega) hasTail) :=
    ⟨[], [], rfl, rfl, rfl⟩
  obtain ⟨bW, _, hlW, hW⟩ := buildAllWBlocks (k := k) (m := m) (n := n) (hasTail := hasTail) hk hm hn
    k (Nat.le_refl k) b0
  have hmk : 0 < m * k := Nat.mul_pos hm hk
  obtain ⟨bX, _, hlX, idx, hiX, hcX⟩ := resolveXChainPrefix hk hm hn bW
    (fun j => hW j j.2) (m * k - 1) (by omega) bW (chainExt_refl bW)
  obtain ⟨π, hπ⟩ := finishChainProof hk hm hn hasTail bX idx hiX hcX
  refine ⟨π, ?_⟩
  dsimp only [DAGResProof.size]
  have h0 : b0.steps.length = 0 := rfl
  have h1 : m * k - 1 + 1 = m * k := by omega
  have h2 : 6 * (m * k - 1 + 1) = 6 * m * k := by rw [h1, ← Nat.mul_assoc]
  rw [h0, Nat.zero_add] at hlW
  rw [h2] at hlX
  omega

/-- **`Lemma 5.2` for `FormulaF`:** `FormulaF l m n` admits a `DAGResProof` of length
`≤ 4 * l * n + 6 * m * l + 2`. -/
theorem lemma_5_2_dagRes_upper_bound {l m n : Nat} (hl : 0 < l) (hm : 0 < m) (hn : 2 ≤ n) :
    ∃ π : DAGResProof (FormulaF l m n hl hm (by omega)),
      π.size ≤ 4 * l * n + 6 * m * l + 2 :=
  lemma_5_2_chain_dagRes_upper_bound hl hm hn false

/-! ## Section 3: `[VLFK23-E3]` Threshold Repair & Pure-`Nat` `Lemma 5.5` -/

/-- Exact binary ceiling logarithm (`ceilLog2Exact n = ⌈log_2 n⌉`). -/
def ceilLog2Exact : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => ceilLog2Exact ((n + 3) / 2) + 1
termination_by n => n

/-- `n ≤ 2 ^ ceilLog2Exact n` for all `n : Nat`. -/
theorem le_pow_ceilLog2Exact : ∀ n : Nat, n ≤ 2 ^ ceilLog2Exact n
  | 0 => by simp [ceilLog2Exact]
  | 1 => by simp [ceilLog2Exact]
  | n + 2 => by
      have ih := le_pow_ceilLog2Exact ((n + 3) / 2)
      rw [ceilLog2Exact, Nat.pow_succ]
      omega

/-- `1 ≤ ceilLog2Exact n` whenever `2 ≤ n`. -/
theorem one_le_ceilLog2Exact {n : Nat} (hn : 2 ≤ n) : 1 ≤ ceilLog2Exact n := by
  rcases n with _ | _ | _ <;> [omega; omega; simp [ceilLog2Exact]]

/-- **`[VLFK23-E3]` Published Threshold Failure Witness (`arXiv:2304.09422v1` Proof of `Thm 5.1`):**
At `l = 48 * b` and `n = 2 ^ b` (`b ≥ 1`), the published claim `n^3 = 2^(l/16) = o((4/3)^(l/8))`
fails for EVERY `b ≥ 1`, since `2^(l/16) = 8^b > (4/3)^(6b) = (4/3)^(l/8)`. -/
theorem vlfk23_e3_published_48_threshold_failure {b : Nat} (hb : 1 ≤ b) :
    let l := 48 * b
    let n := 2 ^ b
    n ^ 3 = 2 ^ (l / 16) ∧ (n ^ 3) * 3 ^ (l / 8) > 4 ^ (l / 8) := by
  intro l n
  have hl16 : l / 16 = 3 * b := by dsimp [l]; omega
  have hl8 : l / 8 = 6 * b := by dsimp [l]; omega
  refine ⟨?_, ?_⟩
  · rw [hl16]; dsimp [n]; rw [← Nat.pow_mul, Nat.mul_comm b 3]
  · rw [hl8]
    have hn3 : n ^ 3 = 8 ^ b := by
      dsimp [n]; rw [← Nat.pow_mul, Nat.mul_comm b 3, Nat.pow_mul]
    have hmul : 8 ^ b * 3 ^ (6 * b) = 5832 ^ b := by
      have h3 : 3 ^ (6 * b) = 729 ^ b := by rw [Nat.pow_mul]
      rw [h3, ← Nat.mul_pow]
    have h4 : 4 ^ (6 * b) = 4096 ^ b := by rw [Nat.pow_mul]
    rw [hn3, hmul, h4]
    exact Nat.pow_lt_pow_left (by decide : 4096 < 5832) (by omega)

/-- Finite choice vector of length `k` over `Fin 4` (`0, 1 ↦ *`, `2 ↦ false`, `3 ↦ true`). -/
inductive ChoiceVec : Nat → Type where
  | nil : ChoiceVec 0
  | cons {k : Nat} : Fin 4 → ChoiceVec k → ChoiceVec (k + 1)
  deriving DecidableEq, Repr

/-- Number of `*` (`0` or `1`) entries in `v : ChoiceVec k`. -/
def ChoiceVec.starCount : {k : Nat} → ChoiceVec k → Nat
  | 0, .nil => 0
  | _ + 1, .cons c rest => (if c.1 < 2 then 1 else 0) + rest.starCount

/-- Lookup coordinate `j : Fin k` in `v : ChoiceVec k`. -/
def ChoiceVec.get : {k : Nat} → ChoiceVec k → Fin k → Fin 4
  | _ + 1, .cons c _, ⟨0, _⟩ => c
  | _ + 1, .cons _ rest, ⟨j + 1, hj⟩ => rest.get ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- Total `Nat` weight sum over all `4^k` elements of `ChoiceVec k`. -/
def ChoiceVec.sumWeight : (k : Nat) → (ChoiceVec k → Nat) → Nat
  | 0, w => w .nil
  | k + 1, w =>
      ChoiceVec.sumWeight k (fun r => w (.cons 0 r)) +
      ChoiceVec.sumWeight k (fun r => w (.cons 1 r)) +
      ChoiceVec.sumWeight k (fun r => w (.cons 2 r)) +
      ChoiceVec.sumWeight k (fun r => w (.cons 3 r))

/-- Count of `ChoiceVec k` elements satisfying Boolean predicate `p`. -/
def ChoiceVec.count (k : Nat) (p : ChoiceVec k → Bool) : Nat :=
  ChoiceVec.sumWeight k (fun v => if p v then 1 else 0)

/-- Moment weight assigning `1` to `*` (`0, 1`) and `3` to `{0, 1}` (`2, 3`). -/
def ChoiceVec.momentWeight : {k : Nat} → ChoiceVec k → Nat
  | 0, _ => 1
  | _ + 1, .cons c r => (if c.1 < 2 then 1 else 3) * r.momentWeight

private theorem sumWeight_mono :
    ∀ {k : Nat} {f g : ChoiceVec k → Nat},
      (∀ v, f v ≤ g v) → ChoiceVec.sumWeight k f ≤ ChoiceVec.sumWeight k g
  | 0, _, _, h => h .nil
  | k + 1, _, _, h => by
      simp only [ChoiceVec.sumWeight]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (sumWeight_mono fun r => h (.cons 0 r))
        (sumWeight_mono fun r => h (.cons 1 r)))
        (sumWeight_mono fun r => h (.cons 2 r)))
        (sumWeight_mono fun r => h (.cons 3 r))

private theorem sumWeight_add :
    ∀ {k : Nat} (f g : ChoiceVec k → Nat),
      ChoiceVec.sumWeight k (fun v => f v + g v) =
        ChoiceVec.sumWeight k f + ChoiceVec.sumWeight k g
  | 0, _, _ => rfl
  | k + 1, f, g => by
      simp only [ChoiceVec.sumWeight]
      rw [sumWeight_add (k := k) (fun r => f (.cons 0 r)) (fun r => g (.cons 0 r)),
        sumWeight_add (k := k) (fun r => f (.cons 1 r)) (fun r => g (.cons 1 r)),
        sumWeight_add (k := k) (fun r => f (.cons 2 r)) (fun r => g (.cons 2 r)),
        sumWeight_add (k := k) (fun r => f (.cons 3 r)) (fun r => g (.cons 3 r))]
      omega

private theorem sumWeight_scale :
    ∀ {k : Nat} (c : Nat) (f : ChoiceVec k → Nat),
      ChoiceVec.sumWeight k (fun v => c * f v) = c * ChoiceVec.sumWeight k f
  | 0, _, _ => rfl
  | k + 1, c, f => by
      simp only [ChoiceVec.sumWeight]
      rw [sumWeight_scale (k := k) c (fun r => f (.cons 0 r)),
        sumWeight_scale (k := k) c (fun r => f (.cons 1 r)),
        sumWeight_scale (k := k) c (fun r => f (.cons 2 r)),
        sumWeight_scale (k := k) c (fun r => f (.cons 3 r)),
        Nat.mul_add, Nat.mul_add, Nat.mul_add]

/-- Total count of `ChoiceVec k` is `4 ^ k`. -/
theorem choiceVec_count_all (k : Nat) : ChoiceVec.count k (fun _ => true) = 4 ^ k := by
  unfold ChoiceVec.count
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [ChoiceVec.sumWeight, ↓reduceIte] at ih ⊢
      rw [ih, Nat.pow_succ]; omega

/-- If `ChoiceVec.count k p < 4 ^ k`, then there constructively exists `v` with `p v = false`. -/
theorem choiceVec_exists_false : ∀ (k : Nat) (p : ChoiceVec k → Bool),
    ChoiceVec.count k p < 4 ^ k → ∃ v : ChoiceVec k, p v = false
  | 0, p, h => by
      cases hp : p .nil
      · exact ⟨.nil, hp⟩
      · simp [ChoiceVec.count, ChoiceVec.sumWeight, hp] at h
  | k + 1, p, h => by
      dsimp only [ChoiceVec.count, ChoiceVec.sumWeight] at h
      rw [Nat.pow_succ] at h
      by_cases h0 : ChoiceVec.count k (fun r => p (.cons 0 r)) < 4 ^ k
      · obtain ⟨r, hr⟩ := choiceVec_exists_false k _ h0; exact ⟨.cons 0 r, hr⟩
      · by_cases h1 : ChoiceVec.count k (fun r => p (.cons 1 r)) < 4 ^ k
        · obtain ⟨r, hr⟩ := choiceVec_exists_false k _ h1; exact ⟨.cons 1 r, hr⟩
        · by_cases h2 : ChoiceVec.count k (fun r => p (.cons 2 r)) < 4 ^ k
          · obtain ⟨r, hr⟩ := choiceVec_exists_false k _ h2; exact ⟨.cons 2 r, hr⟩
          · by_cases h3 : ChoiceVec.count k (fun r => p (.cons 3 r)) < 4 ^ k
            · obtain ⟨r, hr⟩ := choiceVec_exists_false k _ h3; exact ⟨.cons 3 r, hr⟩
            · exfalso; dsimp only [ChoiceVec.count] at h0 h1 h2 h3; omega

/-- Exact algebraic sum `sumWeight k momentWeight = 8 ^ k`. -/
theorem choiceVec_sum_momentWeight (k : Nat) :
    ChoiceVec.sumWeight k ChoiceVec.momentWeight = 8 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h0_fn : (fun r : ChoiceVec k => ChoiceVec.momentWeight (.cons 0 r)) =
          ChoiceVec.momentWeight := by funext r; exact Nat.one_mul _
      have h1_fn : (fun r : ChoiceVec k => ChoiceVec.momentWeight (.cons 1 r)) =
          ChoiceVec.momentWeight := by funext r; exact Nat.one_mul _
      have h2_fn : (fun r : ChoiceVec k => ChoiceVec.momentWeight (.cons 2 r)) =
          (fun r : ChoiceVec k => 3 * ChoiceVec.momentWeight r) := by funext r; rfl
      have h3_fn : (fun r : ChoiceVec k => ChoiceVec.momentWeight (.cons 3 r)) =
          (fun r : ChoiceVec k => 3 * ChoiceVec.momentWeight r) := by funext r; rfl
      dsimp only [ChoiceVec.sumWeight]
      rw [h0_fn, h1_fn, h2_fn, h3_fn, sumWeight_scale, ih, Nat.pow_succ]; omega

private theorem starCount_le : ∀ {k : Nat} (v : ChoiceVec k), v.starCount ≤ k
  | 0, .nil => Nat.le_refl 0
  | k + 1, .cons c r => by
      have := starCount_le r
      simp only [ChoiceVec.starCount]; split_ifs <;> omega

private theorem momentWeight_eq_pow :
    ∀ {k : Nat} (v : ChoiceVec k), v.momentWeight = 3 ^ (k - v.starCount)
  | 0, .nil => rfl
  | k + 1, .cons c r => by
      have ih := momentWeight_eq_pow r
      have hle := starCount_le r
      simp only [ChoiceVec.momentWeight, ChoiceVec.starCount]
      split_ifs with hc
      · rw [Nat.one_mul, ih, show k + 1 - (1 + r.starCount) = k - r.starCount by omega]
      · rw [ih, show k + 1 - (0 + r.starCount) = (k - r.starCount) + 1 by omega, Nat.pow_succ']

/-- Bad star-count upper bound: for `l = 60 * b`, `1000 * count (starCount < 15 * b) ≤ 4 ^ (60 * b)`. -/
theorem badStars_count_bound {b : Nat} (hb : 1 ≤ b) :
    1000 * ChoiceVec.count (60 * b) (fun v => decide (v.starCount < 15 * b)) ≤ 4 ^ (60 * b) := by
  have h1 : ChoiceVec.count (60 * b) (fun v => decide (v.starCount < 15 * b)) * 3 ^ (45 * b) ≤
      8 ^ (60 * b) := by
    rw [← choiceVec_sum_momentWeight (60 * b)]
    unfold ChoiceVec.count
    rw [Nat.mul_comm _ (3 ^ (45 * b)), ← sumWeight_scale (3 ^ (45 * b))]
    refine sumWeight_mono fun v => ?_
    rw [Nat.mul_comm]
    split_ifs with hs
    · have hst := of_decide_eq_true hs
      rw [Nat.one_mul, momentWeight_eq_pow v]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    · simp
  have h8 : 8 ^ (60 * b) = 2 ^ (60 * b) * 4 ^ (60 * b) := by
    rw [← Nat.mul_pow]
  have h16 : 2 ^ (60 * b) = 16 ^ (15 * b) := by
    rw [show 60 * b = 4 * (15 * b) by omega, Nat.pow_mul]
  have h27 : 3 ^ (45 * b) = 27 ^ (15 * b) := by
    rw [show 45 * b = 3 * (15 * b) by omega, Nat.pow_mul]
  have hpow : 1000 * 16 ^ (15 * b) ≤ 27 ^ (15 * b) := by
    have hstep : (16 ^ 15) ^ b * 1000 ^ b ≤ (27 ^ 15) ^ b := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by decide : 16 ^ 15 * 1000 ≤ 27 ^ 15) b
    have h1000 : 1000 ≤ 1000 ^ b := Nat.le_self_pow (by omega) 1000
    have ha : (16 ^ 15) ^ b = 16 ^ (15 * b) := by rw [← Nat.pow_mul, Nat.mul_comm 15 b]
    have hb2 : (27 ^ 15) ^ b = 27 ^ (15 * b) := by rw [← Nat.pow_mul, Nat.mul_comm 15 b]
    rw [ha, hb2] at hstep
    have h' := Nat.mul_le_mul_right (16 ^ (15 * b)) h1000
    rw [Nat.mul_comm (1000 ^ b)] at h'
    exact Nat.le_trans h' hstep
  have hcomb : 1000 * ChoiceVec.count (60 * b) (fun v => decide (v.starCount < 15 * b)) *
      27 ^ (15 * b) ≤ 27 ^ (15 * b) * 4 ^ (60 * b) := by
    calc 1000 * ChoiceVec.count (60 * b) _ * 27 ^ (15 * b)
        = 1000 * (ChoiceVec.count (60 * b) _ * 3 ^ (45 * b)) := by rw [h27, Nat.mul_assoc]
    _ ≤ 1000 * 8 ^ (60 * b) := Nat.mul_le_mul_left 1000 h1
    _ = 1000 * 16 ^ (15 * b) * 4 ^ (60 * b) := by rw [h8, h16, Nat.mul_assoc]
    _ ≤ 27 ^ (15 * b) * 4 ^ (60 * b) := Nat.mul_le_mul_right _ hpow
  rw [Nat.mul_comm (27 ^ (15 * b))] at hcomb
  exact Nat.le_of_mul_le_mul_right hcomb (Nat.pow_pos (by omega))

/-- Check whether `v : ChoiceVec k` avoids every killer value `(j, sign) ∈ wits`
(i.e. `v.get j ≠ if sign then 3 else 2`). -/
def avoidsAllWits {k : Nat} (v : ChoiceVec k) (wits : List (Fin k × Bool)) : Bool :=
  wits.all (fun p => decide (v.get p.1 ≠ if p.2 then 3 else 2))

private def dropHeadWits {k : Nat} (wits : List (Fin (k + 1) × Bool)) : List (Fin k × Bool) :=
  wits.filterMap fun p => match p.1 with
    | ⟨0, _⟩ => none
    | ⟨j + 1, hj⟩ => some (⟨j, Nat.lt_of_succ_lt_succ hj⟩, p.2)

private theorem dropHeadWits_nodup {k : Nat} {wits : List (Fin (k + 1) × Bool)}
    (hnd : (wits.map Prod.fst).Nodup) : ((dropHeadWits wits).map Prod.fst).Nodup := by
  induction wits with
  | nil => simp [dropHeadWits]
  | cons p ps ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      rcases p with ⟨⟨j, hj⟩, s⟩
      cases j with
      | zero => exact ih hnd.2
      | succ j' =>
          simp only [dropHeadWits, List.filterMap_cons, List.map_cons, List.nodup_cons,
            List.mem_map] at ih ⊢
          refine ⟨fun ⟨q, hqm, hqe⟩ => ?_, ih hnd.2⟩
          simp only [List.mem_filterMap] at hqm
          obtain ⟨⟨⟨rj, hrj⟩, rs⟩, hrm, hre⟩ := hqm
          cases rj with
          | zero => cases hre
          | succ rj' =>
              simp only [Option.some.injEq] at hre
              have hv_val : rj' = j' := by
                have h1 := congrArg Fin.val hqe
                have h2 := congrArg Fin.val (congrArg Prod.fst hre)
                dsimp only at h1 h2; omega
              exact hnd.1 ⟨(⟨rj' + 1, hrj⟩, rs), hrm, Fin.ext (by dsimp only; omega)⟩

private theorem dropHeadWits_spec {k : Nat} (c : Fin 4) (r : ChoiceVec k) :
    ∀ wits : List (Fin (k + 1) × Bool),
      ((wits.map Prod.fst).Nodup) →
      avoidsAllWits (.cons c r) wits =
        ((match wits.find? (fun p => decide (p.1.1 = 0)) with
          | none => true
          | some p => decide (c ≠ if p.2 then 3 else 2)) &&
          avoidsAllWits r (dropHeadWits wits)) := by
  intro wits hnd
  induction wits with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      have ih' := ih hnd.2
      rcases p with ⟨⟨j, hj⟩, s⟩
      dsimp only [avoidsAllWits, dropHeadWits]
      rw [List.all_cons, List.find?_cons]
      cases j with
      | zero =>
          simp only [ChoiceVec.get]
          have hno0 : ps.find? (fun q => decide (q.1.1 = 0)) = none := by
            cases hf : ps.find? (fun q => decide (q.1.1 = 0)) with
            | none => rfl
            | some q =>
                exfalso
                have hqm := List.mem_of_find?_eq_some hf
                have hq0 := of_decide_eq_true
                  (List.find?_some (p := fun r : Fin (k + 1) × Bool => decide (r.1.1 = 0)) hf)
                exact hnd.1 ⟨q, hqm, Fin.ext hq0⟩
          have : avoidsAllWits (ChoiceVec.cons c r) ps = avoidsAllWits r (dropHeadWits ps) := by
            rw [ih', hno0]; simp
          dsimp only [avoidsAllWits] at this
          rw [this]; rfl
      | succ j' =>
          have hfind : ((⟨j' + 1, hj⟩, s) :: ps).find?
              (fun q : Fin (k + 1) × Bool => decide (q.1.1 = 0)) =
              ps.find? (fun q => decide (q.1.1 = 0)) := by
            rw [List.find?_cons]
            rw [show decide ((⟨j' + 1, hj⟩ : Fin (k + 1)).1 = 0) = false from
              decide_eq_false (Nat.succ_ne_zero j')]
          have hdrop : dropHeadWits ((⟨j' + 1, hj⟩, s) :: ps) =
              (⟨j', Nat.lt_of_succ_lt_succ hj⟩, s) :: dropHeadWits ps := by
            simp [dropHeadWits]
          have ih_rw : avoidsAllWits (ChoiceVec.cons c r) ps =
              ((match ps.find? (fun q => decide (q.1.1 = 0)) with
                | none => true
                | some p => decide (c ≠ if p.2 then 3 else 2)) &&
                (dropHeadWits ps).all fun p => decide (r.get p.1 ≠ if p.2 then 3 else 2)) :=
            ih'
          change (decide (r.get ⟨j', Nat.lt_of_succ_lt_succ hj⟩ ≠ if s then 3 else 2) &&
              avoidsAllWits (ChoiceVec.cons c r) ps) =
            ((match ((⟨j' + 1, hj⟩, s) :: ps).find? (fun p => decide (p.1.1 = 0)) with
              | none => true
              | some p => decide (c ≠ if p.2 then 3 else 2)) &&
              (dropHeadWits ((⟨j' + 1, hj⟩, s) :: ps)).all
                fun p => decide (r.get p.1 ≠ if p.2 then 3 else 2))
          rw [hfind, hdrop, List.all_cons, ih_rw, Bool.and_left_comm]

private theorem dropHeadWits_len_none {k : Nat} :
    ∀ {wits : List (Fin (k + 1) × Bool)},
      wits.find? (fun p => decide (p.1.1 = 0)) = none →
      (dropHeadWits wits).length = wits.length
  | [], _ => rfl
  | ⟨⟨0, _⟩, _⟩ :: _, hf => by simp at hf
  | ⟨⟨n + 1, isLt⟩, s⟩ :: ps, hf => by
      rw [List.find?_cons, show decide ((⟨n + 1, isLt⟩ : Fin (k + 1)).1 = 0) = false from
        decide_eq_false (Nat.succ_ne_zero n)] at hf
      dsimp only at hf
      have ih := dropHeadWits_len_none hf
      dsimp only [dropHeadWits] at ih ⊢
      rw [List.filterMap_cons, List.length_cons, List.length_cons, ih]

private theorem dropHeadWits_len_some {k : Nat} :
    ∀ {wits : List (Fin (k + 1) × Bool)} {p : Fin (k + 1) × Bool},
      (wits.map Prod.fst).Nodup →
      wits.find? (fun q => decide (q.1.1 = 0)) = some p →
      (dropHeadWits wits).length + 1 = wits.length
  | [], _, _, hf => by simp at hf
  | ⟨⟨0, hj⟩, s⟩ :: ps, p, hnd, _ => by
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      have hno0 : ps.find? (fun q => decide (q.1.1 = 0)) = none := by
        cases hf2 : ps.find? (fun q => decide (q.1.1 = 0)) with
        | none => rfl
        | some q =>
            exfalso
            have hq0 := of_decide_eq_true
              (List.find?_some (p := fun r : Fin (k + 1) × Bool => decide (r.1.1 = 0)) hf2)
            exact hnd.1 ⟨q, List.mem_of_find?_eq_some hf2, Fin.ext hq0⟩
      dsimp only [dropHeadWits]
      rw [List.filterMap_cons, List.length_cons]
      exact congrArg (· + 1) (dropHeadWits_len_none hno0)
  | ⟨⟨j + 1, hj⟩, s⟩ :: ps, p, hnd, hf => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      rw [List.find?_cons, show decide ((⟨j + 1, hj⟩ : Fin (k + 1)).1 = 0) = false from
        decide_eq_false (Nat.succ_ne_zero j)] at hf
      dsimp only at hf
      have ih := dropHeadWits_len_some hnd.2 hf
      dsimp only [dropHeadWits] at ih ⊢
      rw [List.filterMap_cons, List.length_cons, List.length_cons]; omega

private theorem sumWeight_zero (m : Nat) : ChoiceVec.sumWeight m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [ChoiceVec.sumWeight, ih]

/-- Exact finite count of `v : ChoiceVec k` avoiding all killer witnesses `wits`:
`3 ^ wits.length * 4 ^ (k - wits.length)`. -/
theorem count_avoidsAllWits :
    ∀ (k : Nat) (wits : List (Fin k × Bool)),
      (wits.map Prod.fst).Nodup →
      ChoiceVec.count k (fun v => avoidsAllWits v wits) =
        3 ^ wits.length * 4 ^ (k - wits.length)
  | 0, wits, hnd => by
      have hnil : wits = [] := by
        cases wits with
        | nil => rfl
        | cons p _ => exact Fin.elim0 p.1
      subst hnil; rfl
  | k + 1, wits, hnd => by
      have hnd' := dropHeadWits_nodup hnd
      have hle_k : (dropHeadWits wits).length ≤ k := by
        have h1 := nodup_length_le_of_subset ((dropHeadWits wits).map Prod.fst) (List.finRange k)
          hnd' (fun v _ => List.mem_finRange v)
        rwa [List.length_map, List.length_finRange] at h1
      have ih := count_avoidsAllWits k (dropHeadWits wits) hnd'
      have hsplit : ∀ c : Fin 4, ChoiceVec.count k (fun r => avoidsAllWits (.cons c r) wits) =
          (match wits.find? (fun p => decide (p.1.1 = 0)) with
           | none => 3 ^ (dropHeadWits wits).length * 4 ^ (k - (dropHeadWits wits).length)
           | some p => if c ≠ (if p.2 then 3 else 2) then
               3 ^ (dropHeadWits wits).length * 4 ^ (k - (dropHeadWits wits).length) else 0) := by
        intro c
        have hd := funext fun r => dropHeadWits_spec c r wits hnd
        rw [hd]
        cases hf : wits.find? (fun p => decide (p.1.1 = 0)) with
        | none => simpa using ih
        | some p =>
            by_cases hc : c ≠ (if p.2 then 3 else 2)
            · simp [hc, ih]
            · simp [hc, ChoiceVec.count, sumWeight_zero k]
      dsimp only [ChoiceVec.count, ChoiceVec.sumWeight]
      change ChoiceVec.count k (fun r => avoidsAllWits (.cons 0 r) wits) +
        ChoiceVec.count k (fun r => avoidsAllWits (.cons 1 r) wits) +
        ChoiceVec.count k (fun r => avoidsAllWits (.cons 2 r) wits) +
        ChoiceVec.count k (fun r => avoidsAllWits (.cons 3 r) wits) = _
      rw [hsplit 0, hsplit 1, hsplit 2, hsplit 3]
      cases hf : wits.find? (fun p => decide (p.1.1 = 0)) with
      | none =>
          dsimp only
          have hlen := dropHeadWits_len_none hf
          rw [hlen] at hle_k ⊢
          rw [show k + 1 - wits.length = (k - wits.length) + 1 by omega, Nat.pow_succ',
            Nat.mul_left_comm]
          let X := 3 ^ wits.length * 4 ^ (k - wits.length)
          change X + X + X + X = 4 * X; omega
      | some p =>
          have hlen := dropHeadWits_len_some hnd hf
          have hite : ∀ {P : Prop} [Decidable P] (v : Nat), P → (if P then v else 0) = v :=
            fun v hp => by simp [hp]
          have hiten : ∀ {P : Prop} [Decidable P] (v : Nat), ¬ P → (if P then v else 0) = 0 :=
            fun v hnp => by simp [hnp]
          cases hb : p.2
          · simp only [hb, Bool.false_eq_true, ↓reduceIte]
            rw [hite _ (by decide : (0 : Fin 4) ≠ 2), hite _ (by decide : (1 : Fin 4) ≠ 2),
              hiten _ (by decide : ¬ ((2 : Fin 4) ≠ 2)), hite _ (by decide : (3 : Fin 4) ≠ 2)]
            rw [← hlen, show k + 1 - ((dropHeadWits wits).length + 1) =
              k - (dropHeadWits wits).length by omega, Nat.pow_succ', Nat.mul_assoc 3]
            omega
          · simp only [hb, ↓reduceIte]
            rw [hite _ (by decide : (0 : Fin 4) ≠ 3), hite _ (by decide : (1 : Fin 4) ≠ 3),
              hite _ (by decide : (2 : Fin 4) ≠ 3), hiten _ (by decide : ¬ ((3 : Fin 4) ≠ 3))]
            rw [← hlen, show k + 1 - ((dropHeadWits wits).length + 1) =
              k - (dropHeadWits wits).length by omega, Nat.pow_succ', Nat.mul_assoc 3]
            omega

private theorem count_any_le {k : Nat} {α : Type} (xs : List α) (f : α → ChoiceVec k → Bool) :
    ChoiceVec.count k (fun v => xs.any (fun x => f x v)) ≤
      (xs.map (fun x => ChoiceVec.count k (f x))).sum := by
  induction xs with
  | nil =>
      simp only [List.any_nil, List.map_nil, List.sum_nil]
      exact Nat.le_of_eq (sumWeight_zero k)
  | cons x xs ih =>
      simp only [List.any_cons, List.map_cons, List.sum_cons]
      have hor : ChoiceVec.count k (fun v => f x v || xs.any (fun y => f y v)) ≤
          ChoiceVec.count k (f x) + ChoiceVec.count k (fun v => xs.any (fun y => f y v)) := by
        unfold ChoiceVec.count
        rw [← sumWeight_add]
        refine sumWeight_mono fun v => ?_
        by_cases h1 : f x v = true <;> by_cases h2 : xs.any (fun y => f y v) = true <;>
          simp [h1, h2]
      exact Nat.le_trans hor (Nat.add_le_add_left ih _)

/-- Pure-`Nat` arithmetic union bound for `Lemma 5.5` at threshold `l = 60 * b`:
whenever `L ≤ 8 ^ b` and `count_bad1` satisfies `1000 * count_bad1 ≤ 4 ^ (60 * b)`, for any
`L` sets of witnesses of size `≥ 60 * b / 8 + 1`, total bad count is strictly `< 4 ^ (60 * b)`. -/
theorem lemma_5_5_pure_nat_counting_core {b : Nat} (hb : 1 ≤ b)
    (witnessLists : List (List (Fin (60 * b) × Bool)))
    (hL : witnessLists.length ≤ 8 ^ b)
    (hwit : ∀ w ∈ witnessLists,
      (w.map Prod.fst).Nodup ∧ 60 * b / 8 + 1 ≤ w.length) :
    ∃ v : ChoiceVec (60 * b),
      15 * b ≤ v.starCount ∧ ∀ w ∈ witnessLists, avoidsAllWits v w = false := by
  let l := 60 * b
  let badPred (v : ChoiceVec l) : Bool :=
    decide (v.starCount < 15 * b) || witnessLists.any (fun w => avoidsAllWits v w)
  suffices hlt : ChoiceVec.count l badPred < 4 ^ l by
    obtain ⟨v, hv⟩ := choiceVec_exists_false l badPred hlt
    simp only [badPred, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt,
      List.any_eq_false] at hv
    exact ⟨v, hv.1, fun w hw => Bool.eq_false_iff.mpr fun ht => absurd ht (hv.2 w hw)⟩
  have hsplit : ChoiceVec.count l badPred ≤
      ChoiceVec.count l (fun v => decide (v.starCount < 15 * b)) +
      (witnessLists.map (fun w => ChoiceVec.count l (fun v => avoidsAllWits v w))).sum := by
    have h1 : ChoiceVec.count l badPred ≤
        ChoiceVec.count l (fun v => decide (v.starCount < 15 * b)) +
        ChoiceVec.count l (fun v => witnessLists.any (fun w => avoidsAllWits v w)) := by
      unfold ChoiceVec.count
      rw [← sumWeight_add]
      refine sumWeight_mono fun v => ?_
      dsimp only [badPred]
      by_cases h1 : decide (v.starCount < 15 * b) = true <;>
        by_cases h2 : witnessLists.any (fun w => avoidsAllWits v w) = true <;>
        simp [h1, h2]
    exact Nat.le_trans h1 (Nat.add_le_add_left (count_any_le witnessLists _) _)
  have hb1 := badStars_count_bound hb
  let c1 := ChoiceVec.count l (fun v => decide (v.starCount < 15 * b))
  let t2 := 60 * b / 8 + 1
  have h2t2 : 15 * b ≤ 2 * t2 := by dsimp only [t2]; omega
  have heach : ∀ w ∈ witnessLists,
      ChoiceVec.count l (fun v => avoidsAllWits v w) ≤ 3 ^ t2 * 4 ^ (l - t2) := by
    intro w hw
    obtain ⟨hnd, hlen⟩ := hwit w hw
    rw [count_avoidsAllWits l w hnd]
    have hwle : w.length ≤ l := by
      have h1 := nodup_length_le_of_subset (w.map Prod.fst) (List.finRange l) hnd
        (fun x _ => List.mem_finRange x)
      rwa [List.length_map, List.length_finRange] at h1
    have hpow : 3 ^ w.length * 4 ^ (l - w.length) ≤ 3 ^ t2 * 4 ^ (l - t2) := by
      have h4split : 4 ^ (l - t2) = 4 ^ (w.length - t2) * 4 ^ (l - w.length) := by
        rw [← Nat.pow_add, show (w.length - t2) + (l - w.length) = l - t2 by omega]
      have h3split : 3 ^ w.length = 3 ^ t2 * 3 ^ (w.length - t2) := by
        rw [← Nat.pow_add, show t2 + (w.length - t2) = w.length by omega]
      rw [h3split, h4split]
      have h34 : 3 ^ (w.length - t2) ≤ 4 ^ (w.length - t2) := Nat.pow_le_pow_left (by omega) _
      calc 3 ^ t2 * 3 ^ (w.length - t2) * 4 ^ (l - w.length)
          ≤ 3 ^ t2 * 4 ^ (w.length - t2) * 4 ^ (l - w.length) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h34)
      _ = 3 ^ t2 * (4 ^ (w.length - t2) * 4 ^ (l - w.length)) := by rw [Nat.mul_assoc]
    exact hpow
  have hsum_le : (witnessLists.map (fun w => ChoiceVec.count l (fun v => avoidsAllWits v w))).sum ≤
      8 ^ b * (3 ^ t2 * 4 ^ (l - t2)) := by
    have hsuf : ∀ xs : List (List (Fin (60 * b) × Bool)),
        (∀ w ∈ xs, ChoiceVec.count l (fun v => avoidsAllWits v w) ≤ 3 ^ t2 * 4 ^ (l - t2)) →
        (xs.map (fun w => ChoiceVec.count l (fun v => avoidsAllWits v w))).sum ≤
          xs.length * (3 ^ t2 * 4 ^ (l - t2)) := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons w ws ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          rw [Nat.add_comm (ws.length * (3 ^ t2 * 4 ^ (l - t2)))]
          exact Nat.add_le_add (hxs w List.mem_cons_self)
            (ih fun w' hw' => hxs w' (List.mem_cons_of_mem _ hw'))
    exact Nat.le_trans (hsuf witnessLists heach) (Nat.mul_le_mul_right _ hL)
  let c2 := (witnessLists.map (fun w => ChoiceVec.count l (fun v => avoidsAllWits v w))).sum
  have hc2_sq : 10 * c2 ^ 2 ≤ 9 * (4 ^ l) ^ 2 := by
    have ht2_le_l : t2 ≤ l := by dsimp only [t2, l]; omega
    have hmul_c2 : c2 ^ 2 ≤ (8 ^ b * (3 ^ t2 * 4 ^ (l - t2))) ^ 2 := Nat.pow_le_pow_left hsum_le 2
    have hmain : 10 * (8 ^ b * (3 ^ t2 * 4 ^ (l - t2))) ^ 2 ≤ 9 * (4 ^ l) ^ 2 := by
      have h4l : 4 ^ l = 4 ^ t2 * 4 ^ (l - t2) := by
        rw [← Nat.pow_add, show t2 + (l - t2) = l by omega]
      rw [h4l, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]
      have hfactor : 10 * ((8 ^ b) ^ 2 * ((3 ^ t2) ^ 2 * (4 ^ (l - t2)) ^ 2)) =
          10 * ((8 ^ b) ^ 2 * (3 ^ t2) ^ 2) * (4 ^ (l - t2)) ^ 2 := by
        simp only [Nat.mul_assoc]
      have hright : 9 * ((4 ^ t2) ^ 2 * (4 ^ (l - t2)) ^ 2) =
          9 * (4 ^ t2) ^ 2 * (4 ^ (l - t2)) ^ 2 := by rw [Nat.mul_assoc]
      rw [hfactor, hright]
      refine Nat.mul_le_mul_right _ ?_
      have h2t2_eq3 : (3 ^ t2) ^ 2 = 3 ^ (2 * t2) := by rw [← Nat.pow_mul, Nat.mul_comm t2 2]
      have h2t2_eq4 : (4 ^ t2) ^ 2 = 4 ^ (2 * t2) := by rw [← Nat.pow_mul, Nat.mul_comm t2 2]
      have h8sq : (8 ^ b) ^ 2 = 4 ^ (3 * b) := by
        rw [← Nat.pow_mul, show 8 = 2 ^ 3 from rfl, ← Nat.pow_mul, show 4 = 2 ^ 2 from rfl,
          ← Nat.pow_mul]; congr 1; omega
      rw [h2t2_eq3, h2t2_eq4, h8sq]
      have hexp34 : 3 ^ (2 * t2) * 4 ^ (15 * b) ≤ 3 ^ (15 * b) * 4 ^ (2 * t2) := by
        have hs3 : 3 ^ (2 * t2) = 3 ^ (15 * b) * 3 ^ (2 * t2 - 15 * b) := by
          rw [← Nat.pow_add, show 15 * b + (2 * t2 - 15 * b) = 2 * t2 by omega]
        have hs4 : 4 ^ (2 * t2) = 4 ^ (15 * b) * 4 ^ (2 * t2 - 15 * b) := by
          rw [← Nat.pow_add, show 15 * b + (2 * t2 - 15 * b) = 2 * t2 by omega]
        rw [hs3, hs4]
        have h34' : 3 ^ (2 * t2 - 15 * b) ≤ 4 ^ (2 * t2 - 15 * b) := Nat.pow_le_pow_left (by omega) _
        calc 3 ^ (15 * b) * 3 ^ (2 * t2 - 15 * b) * 4 ^ (15 * b)
            ≤ 3 ^ (15 * b) * 4 ^ (2 * t2 - 15 * b) * 4 ^ (15 * b) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h34')
        _ = 3 ^ (15 * b) * (4 ^ (15 * b) * 4 ^ (2 * t2 - 15 * b)) := by
            rw [Nat.mul_assoc, Nat.mul_comm (4 ^ (2 * t2 - 15 * b)), ← Nat.mul_assoc]
      have hbase : 10 * 3 ^ (15 * b) ≤ 9 * 4 ^ (12 * b) := by
        have h910 : ∀ t : Nat, 1 ≤ t → 9 ^ t * 10 ≤ 9 * 10 ^ t := by
          intro t ht
          induction t with
          | zero => omega
          | succ t' ih =>
              cases t' with
              | zero => decide
              | succ t'' =>
                  have ih' := ih (by omega)
                  calc 9 ^ (t'' + 2) * 10 = 9 * (9 ^ (t'' + 1) * 10) := by
                        rw [Nat.pow_succ', Nat.mul_assoc]
                  _ ≤ 9 * (9 * 10 ^ (t'' + 1)) := Nat.mul_le_mul_left 9 ih'
                  _ ≤ 10 * (9 * 10 ^ (t'' + 1)) := Nat.mul_le_mul_right _ (by omega)
                  _ = 9 * 10 ^ (t'' + 2) := by
                        rw [show 10 ^ (t'' + 2) = 10 * 10 ^ (t'' + 1) from Nat.pow_succ',
                          Nat.mul_left_comm 10 9]
        have hstep : (3 ^ 15) ^ b * 10 ^ b ≤ (4 ^ 12) ^ b * 9 ^ b := by
          rw [← Nat.mul_pow, ← Nat.mul_pow]
          exact Nat.pow_le_pow_left (by decide : 3 ^ 15 * 10 ≤ 4 ^ 12 * 9) b
        have hpow3 : (3 ^ 15) ^ b = 3 ^ (15 * b) := by rw [← Nat.pow_mul, Nat.mul_comm 15 b]
        have hpow4 : (4 ^ 12) ^ b = 4 ^ (12 * b) := by rw [← Nat.pow_mul, Nat.mul_comm 12 b]
        rw [hpow3, hpow4] at hstep
        have hfull : (10 * 3 ^ (15 * b)) * 10 ^ b ≤ (9 * 4 ^ (12 * b)) * 10 ^ b := by
          calc (10 * 3 ^ (15 * b)) * 10 ^ b
              = (3 ^ (15 * b) * 10 ^ b) * 10 := by
                  simp only [Nat.mul_comm, Nat.mul_left_comm]
          _ ≤ (4 ^ (12 * b) * 9 ^ b) * 10 := Nat.mul_le_mul_right 10 hstep
          _ = 4 ^ (12 * b) * (9 ^ b * 10) := Nat.mul_assoc _ _ _
          _ ≤ 4 ^ (12 * b) * (9 * 10 ^ b) := Nat.mul_le_mul_left _ (h910 b hb)
          _ = (9 * 4 ^ (12 * b)) * 10 ^ b := by
                  rw [Nat.mul_left_comm (4 ^ (12 * b)) 9, ← Nat.mul_assoc]
        exact Nat.le_of_mul_le_mul_right hfull (Nat.pow_pos (by omega))
      have h15_split : 4 ^ (15 * b) = 4 ^ (3 * b) * 4 ^ (12 * b) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hfinal : 10 * (4 ^ (3 * b) * 3 ^ (2 * t2)) * 4 ^ (15 * b) ≤
          (9 * 4 ^ (2 * t2)) * 4 ^ (15 * b) := by
        calc 10 * (4 ^ (3 * b) * 3 ^ (2 * t2)) * 4 ^ (15 * b)
            = 4 ^ (3 * b) * (10 * (3 ^ (2 * t2) * 4 ^ (15 * b))) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm]
        _ ≤ 4 ^ (3 * b) * (10 * (3 ^ (15 * b) * 4 ^ (2 * t2))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hexp34)
        _ = 4 ^ (3 * b) * ((10 * 3 ^ (15 * b)) * 4 ^ (2 * t2)) := by
              rw [Nat.mul_assoc 10]
        _ ≤ 4 ^ (3 * b) * ((9 * 4 ^ (12 * b)) * 4 ^ (2 * t2)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hbase)
        _ = (9 * 4 ^ (2 * t2)) * 4 ^ (15 * b) := by
              rw [h15_split]
              simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      exact Nat.le_of_mul_le_mul_right hfinal (Nat.pow_pos (by omega))
    exact Nat.le_trans (Nat.mul_le_mul_left 10 hmul_c2) hmain
  have hc2_lt : 1000 * c2 < 999 * 4 ^ l := by
    have hsq : (1000 * c2) ^ 2 < (999 * 4 ^ l) ^ 2 := by
      have h1 : (1000 * c2) ^ 2 = 100000 * (10 * c2 ^ 2) := by
        rw [Nat.mul_pow, show 1000 ^ 2 = 100000 * 10 from rfl, Nat.mul_assoc]
      have h2 : 100000 * (9 * (4 ^ l) ^ 2) = 900000 * (4 ^ l) ^ 2 := by
        rw [← Nat.mul_assoc]
      have h3 : (999 * 4 ^ l) ^ 2 = 998001 * (4 ^ l) ^ 2 := by rw [Nat.mul_pow]
      have h4pos : 0 < (4 ^ l) ^ 2 := Nat.pow_pos (Nat.pow_pos (by omega))
      calc (1000 * c2) ^ 2 = 100000 * (10 * c2 ^ 2) := h1
      _ ≤ 100000 * (9 * (4 ^ l) ^ 2) := Nat.mul_le_mul_left _ hc2_sq
      _ = 900000 * (4 ^ l) ^ 2 := h2
      _ < 998001 * (4 ^ l) ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) h4pos
      _ = (999 * 4 ^ l) ^ 2 := h3.symm
    by_contra hge
    have hle : 999 * 4 ^ l ≤ 1000 * c2 := Nat.not_lt.mp hge
    have hsq_le : (999 * 4 ^ l) ^ 2 ≤ (1000 * c2) ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  have hc1 : 1000 * c1 ≤ 4 ^ l := hb1
  have hcomb : 1000 * (c1 + c2) < 1000 * 4 ^ l := by
    rw [Nat.mul_add]; omega
  have hsum : c1 + c2 < 4 ^ l := Nat.lt_of_mul_lt_mul_left hcomb
  exact Nat.lt_of_le_of_lt hsplit hsum

/-! ## Section 4: `W`-Only Structure (`Lemma 5.3`) & Restriction on `FormulaF` -/

private theorem dedupLits_of_nodup {α : Type} [DecidableEq α] :
    ∀ {xs : List α}, xs.Nodup → dedupLits xs = xs
  | [], _ => rfl
  | x :: xs, hnd => by
      rw [List.nodup_cons] at hnd
      have hmb : memBool x xs = false :=
        Bool.eq_false_iff.mpr fun hm => hnd.1 ((dagMemBool_eq_true x xs).mp hm)
      dsimp only [dedupLits]
      rw [hmb]; simp only [Bool.false_eq_true, ↓reduceIte, dedupLits_of_nodup hnd.2]

private theorem clauseRestrictBool_eq_some_of_map {n n' : Nat}
    {ρ : Fin n → Sum (Fin n') Bool} {c : Clause n} {c' : Clause n'}
    (hnd : c'.Nodup) (hnt : IsNonTaut c')
    (hmap : ((c.map (substLit ρ)).any (fun r => decide (r = .inr true))) = false)
    (hlits : ((c.map (substLit ρ)).filterMap (Sum.elim some (fun _ => none))) = c') :
    clauseRestrictBool ρ c = some c' := by
  have hc_fm : ∀ (f : Sum (Lit n') Bool → Option (Lit n')),
      (∀ r, f r = Sum.elim some (fun _ => none) r) →
      dedupLits ((c.map (substLit ρ)).filterMap f) = c' := fun f hf => by
    have hfeq : f = Sum.elim some (fun _ => none) := funext hf
    rw [hfeq, hlits, dedupLits_of_nodup hnd]
  unfold clauseRestrictBool; dsimp only
  split_ifs with hif hntb
  · exfalso
    obtain ⟨r, hr, hrt⟩ := List.any_eq_true.mp hif
    have hrf := List.any_eq_false.mp hmap r hr
    cases r with
    | inl _ => cases hrt
    | inr b => cases b <;> simp at hrt hrf
  · congr 1; apply hc_fm; intro r; cases r <;> rfl
  · exfalso; apply hntb
    rw [hc_fm _ (fun r => by cases r <;> rfl)]
    exact isNonTautBool_iff.mpr hnt

/-- Clause supported on two distinct variables within a single `W`-block `j` with opposite
signs (`+w_{j, q₁} ∨ ¬w_{j, q₂}`). -/
def SameBlockOpp {k m n : Nat} (hasTail : Bool)
    (c : Clause (chainNumVars k m n hasTail)) : Prop :=
  ∃ j : Fin k, ∃ q₁ q₂ : Fin n, q₁ ≠ q₂ ∧
    ∀ lt : Lit (chainNumVars k m n hasTail),
      lt ∈ c ↔ (lt = ⟨wVarIdx j q₁, true⟩ ∨ lt = ⟨wVarIdx j q₂, false⟩)

/-- Any `SameBlockOpp` clause satisfies `IsOnePosOneNeg`. -/
theorem SameBlockOpp.to_isOnePosOneNeg {k m n : Nat} {hasTail : Bool}
    {c : Clause (chainNumVars k m n hasTail)} (h : SameBlockOpp hasTail c) :
    IsOnePosOneNeg c := by
  obtain ⟨j, q₁, q₂, hne, hiff⟩ := h
  refine ⟨wVarIdx j q₁, wVarIdx j q₂, fun heq => hne (wVarIdx_inj heq).2, hiff⟩

private theorem wEqClause_sameBlockOpp {k m n : Nat} {hasTail : Bool}
    (j : Fin k) (q : Nat) (hq : q + 1 < n) (b : Bool) :
    SameBlockOpp hasTail (@wEqClause k m n hasTail j q hq b) := by
  cases b with
  | false =>
      refine ⟨j, ⟨q + 1, hq⟩, ⟨q, by omega⟩, fun h => by
        have := congrArg Fin.val h; dsimp at this; omega, fun lt => ?_⟩
      simp only [wEqClause, List.mem_cons, List.not_mem_nil, or_false]; tauto
  | true =>
      refine ⟨j, ⟨q, by omega⟩, ⟨q + 1, hq⟩, fun h => by
        have := congrArg Fin.val h; dsimp at this; omega, fun lt => ?_⟩
      simp only [wEqClause, List.mem_cons, List.not_mem_nil, or_false]; tauto

private theorem exactResolve_sameBlockOpp {k m n : Nat} {hasTail : Bool}
    {c₁ c₂ c : Clause (chainNumVars k m n hasTail)} {v : Fin (chainNumVars k m n hasTail)}
    (h1 : SameBlockOpp hasTail c₁) (h2 : SameBlockOpp hasTail c₂)
    (hres : IsExactResolve c₁ c₂ v c) (hnt : IsNonTaut c) :
    SameBlockOpp hasTail c := by
  obtain ⟨j₁, p₁, q₁, _, hiff1⟩ := h1
  obtain ⟨j₂, p₂, q₂, _, hiff2⟩ := h2
  have hp1_eq : wVarIdx j₁ p₁ = v := by
    rcases (hiff1 ⟨v, true⟩).mp hres.1 with h | h
    · exact (congrArg Lit.var h).symm
    · cases congrArg Lit.sign h
  have hq2_eq : wVarIdx j₂ q₂ = v := by
    rcases (hiff2 ⟨v, false⟩).mp hres.2.1 with h | h
    · cases congrArg Lit.sign h
    · exact (congrArg Lit.var h).symm
  have hj_eq : j₁ = j₂ := (wVarIdx_inj (hp1_eq.trans hq2_eq.symm)).1
  subst hj_eq
  have hp2_in : ⟨wVarIdx j₁ p₂, true⟩ ∈ c := by
    refine (hres.2.2 _).mpr (Or.inr ⟨(hiff2 _).mpr (Or.inl rfl), fun h => by cases h⟩)
  have hq1_in : ⟨wVarIdx j₁ q₁, false⟩ ∈ c := by
    refine (hres.2.2 _).mpr (Or.inl ⟨(hiff1 _).mpr (Or.inr rfl), fun h => by cases h⟩)
  have hne_pq : p₂ ≠ q₁ := fun heq => hnt ⟨⟨wVarIdx j₁ p₂, true⟩, hp2_in, by rw [heq]; exact hq1_in⟩
  refine ⟨j₁, p₂, q₁, hne_pq, fun lt => ⟨fun hlt => ?_, fun h => ?_⟩⟩
  · rcases (hres.2.2 lt).mp hlt with ⟨hl1, hne1⟩ | ⟨hl2, hne2⟩
    · rcases (hiff1 lt).mp hl1 with heq | heq
      · exact absurd (heq.trans (by rw [hp1_eq])) hne1
      · exact Or.inr heq
    · rcases (hiff2 lt).mp hl2 with heq | heq
      · exact Or.inl heq
      · exact absurd (heq.trans (by rw [hq2_eq])) hne2
  · rcases h with rfl | rfl <;> first | exact hp2_in | exact hq1_in

private theorem xChainClause_has_xVar {k m n : Nat} (hk : 0 < k) (hm : 0 < m) (hn : 0 < n)
    (hasTail : Bool) (hk2 : 2 ≤ m * k ∨ hasTail = true) (i : Fin (m * k)) (b : Bool) :
    isWClauseBool (isWVar (k := k) (m := m) (n := n) (hasTail := hasTail))
      (xChainClause hk hn i b) = false := by
  have hx_nonempty : ∃ lt ∈ aXStepLits k m n hasTail i, isWVar lt.var = false := by
    by_cases h0 : 0 < i.1
    · have hi_b : i.1 - 1 < xVarCount k m hasTail := by
        have hi := i.2; unfold xVarCount; cases hasTail <;> simp <;> omega
      refine ⟨⟨xVarIdx (i.1 - 1) hi_b, false⟩, List.mem_append_left _ ?_, ?_⟩
      · simp only [h0, ↓reduceDIte, List.mem_singleton]
      · dsimp [isWVar, xVarIdx]; exact decide_eq_false (by omega)
    · have hi0 : i.1 = 0 := by omega
      have hlt_x : 0 < xVarCount k m hasTail := by
        unfold xVarCount; rcases hk2 with h2 | ht
        · cases hasTail <;> simp <;> omega
        · rw [ht]; simp only [↓reduceIte]; exact Nat.mul_pos hm hk
      refine ⟨⟨xVarIdx i.1 (by omega), true⟩, List.mem_append_right _ ?_, ?_⟩
      · simp only [hi0, hlt_x, ↓reduceDIte, List.mem_singleton]
      · dsimp [isWVar, xVarIdx]; exact decide_eq_false (by omega)
  obtain ⟨lt, hlt_m, hlt_f⟩ := hx_nonempty
  unfold isWClauseBool
  exact Bool.eq_false_iff.mpr fun hall => by
    have hlt := (List.all_eq_true.mp hall) lt (List.mem_append_right _ hlt_m)
    rw [hlt_f] at hlt; cases hlt

/-- Any `W`-only axiom in `ChainCNF k m n hasTail` (when `2 ≤ m * k ∨ hasTail = true`) lies
in `chainWClauses` and satisfies `SameBlockOpp` (hence `IsOnePosOneNeg`). -/
theorem chainCNF_wAxiom_sameBlockOpp {k m n : Nat} (hk : 0 < k) (hm : 0 < m) (hn : 0 < n)
    (hasTail : Bool) (hk2 : 2 ≤ m * k ∨ hasTail = true) {c : Clause (chainNumVars k m n hasTail)}
    (hc : c ∈ ChainCNF k m n hk hm hn hasTail) (hw : isWClauseBool isWVar c = true) :
    SameBlockOpp hasTail c := by
  rcases List.mem_append.mp hc with hW | hX
  · unfold chainWClauses at hW
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hW
    obtain ⟨j, _, q, _, rfl | rfl⟩ := hW <;> exact wEqClause_sameBlockOpp j q.1 _ _
  · unfold chainXClauses at hX
    rcases List.mem_append.mp hX with hXi | hXt
    · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hXi
      obtain ⟨i, _, rfl | rfl⟩ := hXi
      · have hf := xChainClause_has_xVar hk hm hn hasTail hk2 i true; rw [hf] at hw; cases hw
      · have hf := xChainClause_has_xVar hk hm hn hasTail hk2 i false; rw [hf] at hw; cases hw
    · unfold xTailClauses at hXt
      split_ifs at hXt with ht
      · simp only [List.mem_singleton] at hXt; subst hXt
        have hcl_f : isWClauseBool (isWVar (k := k) (m := m) (n := n) (hasTail := hasTail))
            [⟨xVarIdx (m * k - 1) (by
              have hmk : 0 < m * k := Nat.mul_pos hm hk
              unfold xVarCount; rw [ht]; simp only [↓reduceIte]; omega), false⟩] = false := by
          simp only [isWClauseBool, List.all_cons, List.all_nil, Bool.and_true, isWVar, xVarIdx]
          exact decide_eq_false (by
            have hmk : 0 < m * k := Nat.mul_pos hm hk
            unfold xVarCount; rw [ht]; simp only [↓reduceIte]; omega)
        rw [hcl_f] at hw; cases hw
      · cases hXt

/-- **`[VLFK23, Lemma 5.3]` for `ChainCNF`:** Every `W`-only node satisfies `SameBlockOpp`, and no
`W`-only derived node is reused (`exactDAGOutdegree ≤ 1`). -/
theorem lemma_5_3_chainCNF_wOnly {k m n : Nat} (hk : 0 < k) (hm : 0 < m) (hn : 0 < n)
    (hasTail : Bool) (hk2 : 2 ≤ m * k ∨ hasTail = true)
    (π : ExactGeneralRMADAG (ChainCNF k m n hk hm hn hasTail)) :
    (∀ j, (hj : j < π.nodes.length) → exactNodeDependsX isWVar π.nodes j = false →
      SameBlockOpp hasTail (π.nodes[j]'hj).clause) ∧
    (∀ j, (hj : j < π.nodes.length) → exactNodeDependsX isWVar π.nodes j = false →
      (∃ iL iR v c, π.nodes[j] = .resolveNode iL iR v c) →
      exactDAGOutdegree π.nodes j ≤ 1) := by
  have hw_ax : ∀ j, (hj : j < π.nodes.length) → ∀ c, π.nodes[j]? = some (.axiomNode c) →
      isWClauseBool isWVar c = true → IsOnePosOneNeg c := fun j hj c hq hw =>
    let hs := π.valid j hj
    have heq : π.nodes[j]'hj = .axiomNode c :=
      Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hq])
    (chainCNF_wAxiom_sameBlockOpp hk hm hn hasTail hk2 (by rw [heq] at hs; exact hs.1) hw).to_isOnePosOneNeg
  have hsb : ∀ j, (hj : j < π.nodes.length) → exactNodeDependsX isWVar π.nodes j = false →
      SameBlockOpp hasTail (π.nodes[j]'hj).clause := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
        intro hj hnw
        have hs := π.valid j hj
        cases hnd : π.nodes[j] with
        | axiomNode c =>
            have hj_q : π.nodes[j]? = some (.axiomNode c) := by
              rw [List.getElem?_eq_getElem hj, hnd]
            rw [exactNodeDependsX_axiom isWVar π.nodes hj_q] at hnw
            have hwc : isWClauseBool isWVar c = true := by
              cases hb : isWClauseBool isWVar c <;> simp_all
            rw [hnd] at hs
            exact chainCNF_wAxiom_sameBlockOpp hk hm hn hasTail hk2 hs.1 hwc
        | resolveNode iL iR v c =>
            have hj_q : π.nodes[j]? = some (.resolveNode iL iR v c) := by
              rw [List.getElem?_eq_getElem hj, hnd]
            rw [hnd] at hs
            obtain ⟨hiL, hiR, nL, nR, hnL, hnR, hres, hnt⟩ := hs
            rw [exactNodeDependsX_resolve isWVar π.nodes hj_q hiL hiR, Bool.or_eq_false_iff] at hnw
            have hiLj : iL < π.nodes.length := Nat.lt_trans hiL hj
            have hiRj : iR < π.nodes.length := Nat.lt_trans hiR hj
            have hnL_e : π.nodes[iL]'hiLj = nL :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem hiLj, hnL])
            have hnR_e : π.nodes[iR]'hiRj = nR :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem hiRj, hnR])
            have h1 := hnL_e ▸ ih iL hiL hiLj hnw.1
            have h2 := hnR_e ▸ ih iR hiR hiRj hnw.2
            exact exactResolve_sameBlockOpp h1 h2 hres hnt
  exact ⟨hsb, lemma_5_3_wOnly_outdegree_le_one π isWVar hw_ax⟩

/-- List representation of `ChoiceVec l` (`0, 1 ↦ *`, `2 ↦ false`, `3 ↦ true`). -/
def ChoiceVec.toList : {l : Nat} → ChoiceVec l → List (Fin 4)
  | 0, .nil => []
  | _ + 1, .cons c r => c :: r.toList

private theorem choiceVec_toList_length : ∀ {l : Nat} (v : ChoiceVec l), v.toList.length = l
  | 0, .nil => rfl
  | _ + 1, .cons _ r => congrArg (· + 1) (choiceVec_toList_length r)

private theorem choiceVec_toList_get : ∀ {l : Nat} (v : ChoiceVec l) (j : Fin l),
    v.toList[j.1]'((choiceVec_toList_length v).symm ▸ j.2) = v.get j
  | _ + 1, .cons _ _, ⟨0, _⟩ => rfl
  | _ + 1, .cons _ r, ⟨j + 1, hj⟩ => choiceVec_toList_get r ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- Number of `*` (`< 2`) entries in the first `j` coordinates of `v : ChoiceVec l`. -/
def starPrefix {l : Nat} (v : ChoiceVec l) (j : Nat) : Nat :=
  ((v.toList.take j).filter (fun c => decide (c.1 < 2))).length

private theorem starPrefix_full : ∀ {l : Nat} (v : ChoiceVec l), starPrefix v l = v.starCount
  | 0, .nil => rfl
  | _ + 1, .cons c r => by
      have ih := starPrefix_full r
      have htl : (ChoiceVec.cons c r).toList = c :: r.toList := rfl
      have hsc : (ChoiceVec.cons c r).starCount =
          (if c.1 < 2 then 1 else 0) + r.starCount := rfl
      unfold starPrefix; rw [htl, hsc, List.take_succ_cons, List.filter_cons]
      by_cases hc : c.1 < 2 <;> simp [hc, starPrefix] at ih ⊢ <;> omega

private theorem starPrefix_succ {l : Nat} (v : ChoiceVec l) {j : Nat} (hj : j < l) :
    starPrefix v (j + 1) = starPrefix v j + if (v.get ⟨j, hj⟩).1 < 2 then 1 else 0 := by
  have hj_len : j < v.toList.length := (choiceVec_toList_length v).symm ▸ hj
  have hget : v.toList[j]'hj_len = v.get ⟨j, hj⟩ := choiceVec_toList_get v ⟨j, hj⟩
  unfold starPrefix
  rw [List.take_add_one, List.getElem?_eq_getElem hj_len, Option.toList_some, List.filter_append,
    List.length_append, List.filter_singleton, hget]
  by_cases hc : (v.get ⟨j, hj⟩).1 < 2 <;> simp [hc]

private theorem starPrefix_mono {l : Nat} (v : ChoiceVec l) {j₁ j₂ : Nat} (hle : j₁ ≤ j₂) :
    starPrefix v j₁ ≤ starPrefix v j₂ := by
  induction j₂ with
  | zero => rw [show j₁ = 0 by omega]
  | succ j₂ ih =>
      by_cases hlt : j₁ ≤ j₂
      · refine Nat.le_trans (ih hlt) ?_
        by_cases hj : j₂ < l
        · rw [starPrefix_succ v hj]; exact Nat.le_add_right _ _
        · unfold starPrefix
          rw [List.take_of_length_le (by rw [choiceVec_toList_length]; omega),
            List.take_of_length_le (by rw [choiceVec_toList_length]; omega)]
      · rw [show j₁ = j₂ + 1 by omega]

private theorem starPrefix_le_starCount {l : Nat} (v : ChoiceVec l) (j : Nat) :
    starPrefix v j ≤ v.starCount := by
  rw [← starPrefix_full v]
  by_cases hj : j ≤ l
  · exact starPrefix_mono v hj
  · have htkj : v.toList.take j = v.toList :=
      List.take_of_length_le (by rw [choiceVec_toList_length]; omega)
    have htkl : v.toList.take l = v.toList :=
      List.take_of_length_le (by rw [choiceVec_toList_length])
    have heq : starPrefix v j = starPrefix v l := by
      unfold starPrefix; rw [htkj, htkl]
    omega

private theorem starPrefix_lt_of_star {l : Nat} (v : ChoiceVec l) {j : Nat} (hj : j < l)
    (hs : (v.get ⟨j, hj⟩).1 < 2) : starPrefix v j < v.starCount := by
  have hs1 : starPrefix v (j + 1) = starPrefix v j + 1 := by
    rw [starPrefix_succ v hj]; simp [hs]
  have hle := starPrefix_le_starCount v (j + 1)
  omega

private theorem starPrefix_inj_on_stars {l : Nat} (v : ChoiceVec l) {j₁ j₂ : Nat}
    (hj₁ : j₁ < l) (hj₂ : j₂ < l) (hs₁ : (v.get ⟨j₁, hj₁⟩).1 < 2)
    (hs₂ : (v.get ⟨j₂, hj₂⟩).1 < 2) (heq : starPrefix v j₁ = starPrefix v j₂) : j₁ = j₂ := by
  by_cases hlt1 : j₁ < j₂
  · have h1 := starPrefix_succ v hj₁; simp only [hs₁, ↓reduceIte] at h1
    have hm := starPrefix_mono v (show j₁ + 1 ≤ j₂ by omega); omega
  · by_cases hlt2 : j₂ < j₁
    · have h2 := starPrefix_succ v hj₂; simp only [hs₂, ↓reduceIte] at h2
      have hm := starPrefix_mono v (show j₂ + 1 ≤ j₁ by omega); omega
    · omega

/-- Number of surviving `*`-steps strictly before step `i` (`i ∈ [0, m * l]`). -/
def stepCnt {l : Nat} (v : ChoiceVec l) (i : Nat) : Nat :=
  (i / l) * v.starCount + starPrefix v (i % l)

private theorem stepCnt_succ {l : Nat} (v : ChoiceVec l) (hl : 0 < l) (i : Nat) :
    stepCnt v (i + 1) = stepCnt v i + if (v.get ⟨i % l, Nat.mod_lt i hl⟩).1 < 2 then 1 else 0 := by
  unfold stepCnt
  have hmod : i % l < l := Nat.mod_lt i hl
  by_cases hwrap : i % l + 1 < l
  · have hdm := Nat.div_add_mod i l
    have heq : i + 1 = (i % l + 1) + (i / l) * l := by rw [Nat.mul_comm _ l]; omega
    have hdiv : (i + 1) / l = i / l := by
      rw [heq, Nat.add_mul_div_right _ _ hl, Nat.div_eq_of_lt hwrap]; omega
    have hrm : (i + 1) % l = i % l + 1 := by
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hwrap]
    rw [hdiv, hrm, starPrefix_succ v hmod]; omega
  · have hm_eq : i % l + 1 = l := by omega
    have hdm := Nat.div_add_mod i l
    have heq : i + 1 = (i / l + 1) * l := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ l]; omega
    have hdiv : (i + 1) / l = i / l + 1 := by rw [heq, Nat.mul_div_left _ hl]
    have hrm : (i + 1) % l = 0 := by rw [heq, Nat.mul_mod_left]
    rw [hdiv, hrm, show starPrefix v 0 = 0 from rfl, Nat.add_mul, Nat.one_mul]
    have hfl : starPrefix v l = v.starCount := starPrefix_full v
    have hm1 := starPrefix_succ v hmod
    rw [hm_eq, hfl] at hm1
    omega

private theorem stepCnt_mono {l : Nat} (v : ChoiceVec l) (hl : 0 < l) {i₁ i₂ : Nat}
    (hle : i₁ ≤ i₂) : stepCnt v i₁ ≤ stepCnt v i₂ := by
  induction i₂ with
  | zero => rw [show i₁ = 0 by omega]
  | succ i₂ ih =>
      by_cases hlt : i₁ ≤ i₂
      · exact Nat.le_trans (ih hlt) (by rw [stepCnt_succ v hl]; exact Nat.le_add_right _ _)
      · rw [show i₁ = i₂ + 1 by omega]

private theorem stepCnt_mul {l : Nat} (v : ChoiceVec l) (hl : 0 < l) (m : Nat) :
    stepCnt v (m * l) = m * v.starCount := by
  unfold stepCnt
  rw [Nat.mul_div_left _ hl, Nat.mul_mod_left]; rfl

/-- Tail-clause flag induced by `v : ChoiceVec l` (`true` iff coordinate `l - 1` is non-`*`). -/
def choiceHasTail {l : Nat} (v : ChoiceVec l) (hl : 0 < l) : Bool :=
  !decide ((v.get ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩).1 < 2)

private theorem choiceRho_xBound {l m : Nat} (v : ChoiceVec l) (hl : 0 < l) (hm : 0 < m)
    {r : Nat} (hr : r < m * l - 1) (hpos : 0 < stepCnt v (r + 1)) :
    stepCnt v (r + 1) - 1 < xVarCount v.starCount m (choiceHasTail v hl) := by
  have hle_last : stepCnt v (r + 1) ≤ stepCnt v (m * l - 1) :=
    stepCnt_mono v hl (by omega)
  have hml_pos : 0 < m * l := Nat.mul_pos hm hl
  have hstep_end := stepCnt_succ v hl (m * l - 1)
  rw [show m * l - 1 + 1 = m * l by omega, stepCnt_mul v hl m] at hstep_end
  have hmod_end : (m * l - 1) % l = l - 1 := by
    have h1 : (m - 1 + 1) * l = m * l := by rw [show m - 1 + 1 = m by omega]
    rw [Nat.add_mul, Nat.one_mul] at h1
    have heq : m * l - 1 = (l - 1) + (m - 1) * l := by omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.sub_lt hl Nat.one_pos)]
  unfold choiceHasTail xVarCount
  by_cases hst : (v.get ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩).1 < 2
  · have hget_eq : v.get ⟨(m * l - 1) % l, Nat.mod_lt _ hl⟩ =
        v.get ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩ := by simp [hmod_end]
    rw [hget_eq] at hstep_end
    simp only [hst, ↓reduceIte] at hstep_end
    simp [hst]; omega
  · simp [hst]; omega

/-- Syntactic restriction `ρ_v` on `FormulaF l m n` induced by `v : ChoiceVec l`, compiling into
`ChainCNF v.starCount m n (choiceHasTail v hl)`. -/
def choiceRho {l : Nat} (m n : Nat) (v : ChoiceVec l) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) :
    Fin (chainNumVars l m n false) →
      Sum (Fin (chainNumVars v.starCount m n (choiceHasTail v hl))) Bool := fun u =>
  if hu : u.1 < xVarCount l m false then
    let c := stepCnt v (u.1 + 1)
    if hc0 : c = 0 then .inr true
    else .inl (xVarIdx (c - 1) (choiceRho_xBound v hl hm (by
      simpa [xVarCount] using hu) (Nat.pos_of_ne_zero hc0)))
  else
    let off := u.1 - xVarCount l m false
    let j := off / n
    let q := off % n
    have hj : j < l := by
      have := u.2; unfold chainNumVars at this; exact (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
    let c := v.get ⟨j, hj⟩
    if hcs : c.1 < 2 then
      .inl (wVarIdx ⟨starPrefix v j, starPrefix_lt_of_star v hj hcs⟩ ⟨q, Nat.mod_lt _ hn⟩)
    else
      .inr (decide (c.1 = 3))

private theorem choiceRho_xVarIdx {l : Nat} (m n : Nat) (v : ChoiceVec l) (hl : 0 < l)
    (hm : 0 < m) (hn : 0 < n) {r : Nat} (hr : r < xVarCount l m false) :
    choiceRho m n v hl hm hn (xVarIdx r hr) =
      if hc0 : stepCnt v (r + 1) = 0 then .inr true
      else .inl (xVarIdx (stepCnt v (r + 1) - 1) (choiceRho_xBound v hl hm (by
        simpa [xVarCount] using hr) (Nat.pos_of_ne_zero hc0))) := by
  unfold choiceRho xVarIdx
  simp only [hr, ↓reduceDIte]

private theorem choiceRho_wVarIdx {l : Nat} (m n : Nat) (v : ChoiceVec l) (hl : 0 < l)
    (hm : 0 < m) (hn : 0 < n) (j : Fin l) (q : Fin n) :
    choiceRho m n v hl hm hn (wVarIdx j q) =
      if hcs : (v.get j).1 < 2 then
        .inl (wVarIdx ⟨starPrefix v j.1, starPrefix_lt_of_star v j.2 hcs⟩ q)
      else
        .inr (decide ((v.get j).1 = 3)) := by
  unfold choiceRho wVarIdx
  have hge : ¬ (xVarCount l m false + j.1 * n + q.1 < xVarCount l m false) := by omega
  simp only [hge, ↓reduceDIte]
  have hoff : xVarCount l m false + j.1 * n + q.1 - xVarCount l m false = j.1 * n + q.1 := by omega
  have hdiv : (j.1 * n + q.1) / n = j.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt q.2, Nat.zero_add]
  have hmod : (j.1 * n + q.1) % n = q.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.2]
  simp only [hoff, hdiv, hmod]

private theorem choiceRho_wVarIdx_inj {l : Nat} (m n : Nat) (v : ChoiceVec l) (hl : 0 < l)
    (hm : 0 < m) (hn : 0 < n) (j : Fin l) (hcs : (v.get j).1 < 2) (q : Fin n)
    {u : Fin (chainNumVars l m n false)} :
    choiceRho m n v hl hm hn u =
      .inl (wVarIdx ⟨starPrefix v j.1, starPrefix_lt_of_star v j.2 hcs⟩ q) → u = wVarIdx j q := by
  intro heq
  by_cases hu : u.1 < xVarCount l m false
  · unfold choiceRho at heq
    simp only [hu, ↓reduceDIte] at heq
    by_cases hc0 : stepCnt v (u.1 + 1) = 0
    · simp only [hc0, ↓reduceDIte] at heq; cases heq
    · simp only [hc0, ↓reduceDIte] at heq
      have hlt := xVarIdx_ne_wVarIdx (hasTail := choiceHasTail v hl) _ _ _ (Sum.inl.inj heq)
      cases hlt
  · have hdiv_lt : (u.1 - xVarCount l m false) / n < l := by
      have := u.2; unfold chainNumVars at this; exact (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
    have hdec : u = wVarIdx ⟨(u.1 - xVarCount l m false) / n, hdiv_lt⟩
        ⟨(u.1 - xVarCount l m false) % n, Nat.mod_lt _ hn⟩ := by
      apply Fin.ext; dsimp [wVarIdx]
      have hdm := Nat.div_add_mod (u.1 - xVarCount l m false) n
      rw [Nat.mul_comm n _] at hdm; omega
    rw [hdec, choiceRho_wVarIdx] at heq
    by_cases hcu : (v.get ⟨(u.1 - xVarCount l m false) / n, hdiv_lt⟩).1 < 2
    · simp only [hcu, ↓reduceDIte] at heq
      have hinj := wVarIdx_inj (Sum.inl.inj heq)
      have hj_eq : (⟨(u.1 - xVarCount l m false) / n, hdiv_lt⟩ : Fin l) = j :=
        Fin.ext (starPrefix_inj_on_stars v hdiv_lt j.2 hcu hcs (congrArg Fin.val hinj.1))
      rw [hdec, hj_eq, hinj.2]
    · simp only [hcu, ↓reduceDIte] at heq; cases heq

private theorem nodup_two {α : Type} {a b : α} (hab : a ≠ b) : [a, b].Nodup := by
  simp [List.nodup_cons, hab]

private theorem nodup_three {α : Type} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    [a, b, c].Nodup := by
  simp [List.nodup_cons, hab, hac, hbc]

private theorem nodup_four {α : Type} {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : [a, b, c, d].Nodup := by
  simp [List.nodup_cons, hab, hac, had, hbc, hbd, hcd]

private theorem xChainClause_nodup {k m n : Nat} (hk : 0 < k) (hm : 0 < m) (hn : 2 ≤ n)
    (hasTail : Bool) (hk2 : 2 ≤ m * k ∨ hasTail = true) (i : Fin (m * k)) (b : Bool) :
    (xChainClause (k := k) (m := m) (n := n) (hasTail := hasTail) hk (by omega) i b).Nodup := by
  let g1 : Lit (chainNumVars k m n hasTail) :=
    ⟨wVarIdx ⟨i.1 % k, Nat.mod_lt _ hk⟩ ⟨0, by omega⟩, !b⟩
  let g2 : Lit (chainNumVars k m n hasTail) :=
    ⟨wVarIdx ⟨i.1 % k, Nat.mod_lt _ hk⟩ ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩, !b⟩
  have hg12 : g1 ≠ g2 := fun h => by
    have hv := congrArg Fin.val (wVarIdx_inj (congrArg Lit.var h)).2; dsimp [g1, g2] at hv; omega
  have hw_x : ∀ {r : Nat} (hr : r < xVarCount k m hasTail) (sg : Bool),
      let xl : Lit _ := ⟨xVarIdx r hr, sg⟩; xl ≠ g1 ∧ xl ≠ g2 := fun hr sg =>
    ⟨fun h => xVarIdx_ne_wVarIdx hr _ _ (congrArg Lit.var h),
     fun h => xVarIdx_ne_wVarIdx hr _ _ (congrArg Lit.var h)⟩
  unfold xChainClause aGuardLits aXStepLits
  by_cases h0 : 0 < i.1 <;> by_cases hx : i.1 < xVarCount k m hasTail
  · have hx1_b : i.1 - 1 < xVarCount k m hasTail := by
      have := i.2; unfold xVarCount; cases hasTail <;> simp <;> omega
    have hx1 := hw_x hx1_b false
    have hx2 := hw_x hx true
    simp only [h0, hx, ↓reduceDIte, List.cons_append, List.nil_append]
    exact nodup_four hg12 hx1.1.symm hx2.1.symm hx1.2.symm hx2.2.symm
      (fun h => by cases congrArg Lit.sign h)
  · have hx1_b : i.1 - 1 < xVarCount k m hasTail := by
      have := i.2; unfold xVarCount; cases hasTail <;> simp <;> omega
    have hx1 := hw_x hx1_b false
    simp only [h0, hx, ↓reduceDIte, List.append_nil, List.cons_append, List.nil_append]
    exact nodup_three hg12 hx1.1.symm hx1.2.symm
  · have hx2 := hw_x hx true
    simp only [h0, hx, ↓reduceDIte, List.nil_append, List.cons_append]
    exact nodup_three hg12 hx2.1.symm hx2.2.symm
  · exfalso
    unfold xVarCount at hx
    rcases hk2 with h2 | ht <;> cases hasTail <;> (simp_all; try omega)

private theorem choiceRho_xChain_star_map {l m n : Nat} (v : ChoiceVec l) (hl : 0 < l)
    (hm : 0 < m) (hn : 2 ≤ n) (hk2 : 2 ≤ v.starCount) (i : Fin (m * l)) (b : Bool)
    (hjg : (v.get ⟨i.1 % l, Nat.mod_lt i.1 hl⟩).1 < 2) :
    let i' : Fin (m * v.starCount) := ⟨stepCnt v i.1, by
      have := stepCnt_mono v hl (Nat.succ_le_of_lt i.2)
      rw [stepCnt_succ v hl] at this
      simp only [hjg, ↓reduceIte] at this
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans this (by rw [stepCnt_mul v hl m]))⟩
    clauseRestrictBool (choiceRho m n v hl hm (by omega)) (xChainClause hl (by omega) i b) =
      some (xChainClause (k := v.starCount) (m := m) (n := n)
        (hasTail := choiceHasTail v hl) (by omega) (by omega) i' b) := by
  intro i'
  let ρ := choiceRho m n v hl hm (by omega)
  let hasT := choiceHasTail v hl
  let c' := xChainClause (k := v.starCount) (m := m) (n := n) (hasTail := hasT)
    (by omega) (by omega) i' b
  have hk_pos : 0 < v.starCount := by omega
  have hml_pos : 0 < m * l := Nat.mul_pos hm hl
  have hjg_lt : i.1 % l < l := Nat.mod_lt i.1 hl
  have hmod_eq : i'.1 % v.starCount = starPrefix v (i.1 % l) := by
    dsimp [i', stepCnt]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (starPrefix_lt_of_star v hjg_lt hjg)]
  have hstep1 : stepCnt v (i.1 + 1) = i'.1 + 1 := by
    dsimp [i']; rw [stepCnt_succ v hl]; simp only [hjg, ↓reduceIte]
  have hx_eq : ∀ {r : Nat} (hr : r < xVarCount v.starCount m hasT),
      (⟨i'.1 % v.starCount, Nat.mod_lt _ hk_pos⟩ : Fin v.starCount) =
        ⟨starPrefix v (i.1 % l), starPrefix_lt_of_star v hjg_lt hjg⟩ :=
    fun _ => Fin.ext hmod_eq
  have hprev :
      (let ps := if hp : 0 < i.1 then
          [⟨xVarIdx (i.1 - 1) (by have := i.2; unfold xVarCount; simp; omega), false⟩] else [];
        let ev := ps.map (substLit ρ);
        (ev.any (fun r => decide (r = .inr true))) = false ∧
        (ev.filterMap (Sum.elim some (fun _ => none))) =
          if hp' : 0 < i'.1 then
            [⟨xVarIdx (i'.1 - 1) (by
              have hi2 := i'.2; unfold xVarCount
              cases choiceHasTail v hl <;> simp <;> omega), false⟩]
          else []) := by
    by_cases h0 : 0 < i'.1
    · have hi0 : 0 < i.1 := by
        by_contra hnz; have he0 : i.1 = 0 := by omega
        have hsz : i'.1 = 0 := by dsimp [i', stepCnt]; rw [he0]; simp [starPrefix]
        omega
      have hcnt1 : stepCnt v (i.1 - 1 + 1) = i'.1 := by rw [show i.1 - 1 + 1 = i.1 by omega]
      simp only [hi0, h0, ↓reduceDIte, List.map_cons, List.map_nil, substLit, ρ, choiceRho_xVarIdx,
        hcnt1, Nat.ne_of_gt h0, List.any_cons, List.any_nil, Bool.or_false,
        List.filterMap_cons, List.filterMap_nil, Sum.elim_inl]
      exact ⟨by simp, trivial⟩
    · have hi'0 : i'.1 = 0 := by omega
      simp only [h0, ↓reduceDIte]
      by_cases hi0 : 0 < i.1
      · have hcnt1 : stepCnt v (i.1 - 1 + 1) = 0 := by
          rw [show i.1 - 1 + 1 = i.1 by omega]; exact hi'0
        simp [hi0, ρ, substLit, choiceRho_xVarIdx, hcnt1]
      · simp [hi0]
  have hnext :
      (let ns := if hn_i : i.1 < xVarCount l m false then
          [⟨xVarIdx i.1 hn_i, true⟩] else [];
        let ev := ns.map (substLit ρ);
        (ev.any (fun r => decide (r = .inr true))) = false ∧
        (ev.filterMap (Sum.elim some (fun _ => none))) =
          if hx' : i'.1 < xVarCount v.starCount m hasT then [⟨xVarIdx i'.1 hx', true⟩] else []) := by
    by_cases hx' : i'.1 < xVarCount v.starCount m hasT
    · have hxi : i.1 < xVarCount l m false := by
        unfold xVarCount; simp only [Bool.false_eq_true, ↓reduceIte]
        by_contra hge
        have hie : i.1 = m * l - 1 := by omega
        have h1 : (m - 1 + 1) * l = m * l := by rw [show m - 1 + 1 = m by omega]
        rw [Nat.add_mul, Nat.one_mul] at h1
        have hmod_end : (m * l - 1) % l = l - 1 := by
          rw [show m * l - 1 = (l - 1) + (m - 1) * l by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (Nat.sub_lt hl Nat.one_pos)]
        have hjgl : (v.get ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩).1 < 2 := by
          have := hjg; simp only [hie, hmod_end] at this; exact this
        have hht_f : hasT = false := by simp [hasT, choiceHasTail, hjgl]
        have hsc := stepCnt_succ v hl (m * l - 1)
        rw [show m * l - 1 + 1 = m * l by omega, stepCnt_mul v hl m] at hsc
        have hget_l : (v.get ⟨(m * l - 1) % l, Nat.mod_lt _ hl⟩).1 < 2 := by simpa [hmod_end] using hjgl
        simp only [hget_l, ↓reduceIte] at hsc
        rw [← hie] at hsc
        have hie' : i'.1 = m * v.starCount - 1 := by dsimp [i']; omega
        rw [hht_f] at hx'; unfold xVarCount at hx'; simp at hx'; omega
      simp only [hxi, hx', ↓reduceDIte, List.map_cons, List.map_nil, substLit, ρ, choiceRho_xVarIdx,
        hstep1, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, List.any_cons,
        List.any_nil, Bool.or_false, List.filterMap_cons, List.filterMap_nil, Sum.elim_inl]
      refine ⟨rfl, ?_⟩
      simp [xVarIdx]
    · have hxi : ¬ (i.1 < xVarCount l m false) := by
        intro hlt
        unfold xVarCount at hlt; simp only [Bool.false_eq_true, ↓reduceIte] at hlt
        have hle1 : stepCnt v (i.1 + 1) ≤ stepCnt v (m * l - 1) := stepCnt_mono v hl (by omega)
        have hsc := stepCnt_succ v hl (m * l - 1)
        rw [show m * l - 1 + 1 = m * l by omega, stepCnt_mul v hl m] at hsc
        have h1 : (m - 1 + 1) * l = m * l := by rw [show m - 1 + 1 = m by omega]
        rw [Nat.add_mul, Nat.one_mul] at h1
        have hmod_end : (m * l - 1) % l = l - 1 := by
          rw [show m * l - 1 = (l - 1) + (m - 1) * l by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (Nat.sub_lt hl Nat.one_pos)]
        unfold xVarCount at hx'
        cases hht : hasT with
        | true =>
            simp only [hht, ↓reduceIte] at hx'
            have : i'.1 + 1 ≤ m * v.starCount := by rw [← hstep1]; exact Nat.le_trans hle1 (by omega)
            omega
        | false =>
            have hjgl : (v.get ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩).1 < 2 := by
              by_contra hns; have : hasT = true := by simp [hasT, choiceHasTail, hns]
              rw [this] at hht; cases hht
            have hget_l : (v.get ⟨(m * l - 1) % l, Nat.mod_lt _ hl⟩).1 < 2 := by simpa [hmod_end] using hjgl
            simp only [hget_l, ↓reduceIte] at hsc
            simp only [hht, Bool.false_eq_true, ↓reduceIte] at hx'
            have : i'.1 + 1 ≤ m * v.starCount - 1 := by rw [← hstep1]; exact Nat.le_trans hle1 (by omega)
            omega
      simp only [hxi, hx', ↓reduceDIte, List.map_nil, List.any_nil, List.filterMap_nil, and_self]
  refine clauseRestrictBool_eq_some_of_map (xChainClause_nodup (by omega) hm hn hasT (Or.inl (by
    calc 2 ≤ v.starCount := hk2
    _ = 1 * v.starCount := (Nat.one_mul _).symm
    _ ≤ m * v.starCount := Nat.mul_le_mul_right _ hm)) i' b)
    (chainCNF_isNonTaut (by omega) hm hn hasT _ (List.mem_append_right _ (List.mem_append_left _ (by
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨i', List.mem_finRange i', by cases b <;> [exact Or.inr rfl; exact Or.inl rfl]⟩)))) ?_ ?_
  · unfold xChainClause aXStepLits
    rw [List.map_append, List.any_append, Bool.or_eq_false_iff, List.map_append, List.any_append,
      Bool.or_eq_false_iff]
    have hgd : ((aGuardLits (by omega) ⟨i.1 % l, Nat.mod_lt _ hl⟩ b).map (substLit ρ)).any
        (fun r => decide (r = .inr true)) = false := by
      simp [aGuardLits, substLit, ρ, choiceRho_wVarIdx, hjg]
    exact ⟨hgd, hprev.1, hnext.1⟩
  · unfold xChainClause aXStepLits
    rw [List.map_append, List.filterMap_append, List.map_append, List.filterMap_append]
    have hj_eq : (⟨starPrefix v (i.1 % l), starPrefix_lt_of_star v hjg_lt hjg⟩ : Fin v.starCount) =
        ⟨i'.1 % v.starCount, Nat.mod_lt _ hk_pos⟩ := Fin.ext hmod_eq.symm
    have hgd : (List.map (substLit ρ) (aGuardLits (by omega) ⟨i.1 % l, Nat.mod_lt _ hl⟩ b)).filterMap
        (Sum.elim some (fun _ => none)) =
        aGuardLits (by omega) ⟨i'.1 % v.starCount, Nat.mod_lt _ hk_pos⟩ b := by
      simp only [aGuardLits, List.map_cons, List.map_nil, substLit, ρ, choiceRho_wVarIdx, hjg,
        ↓reduceDIte, List.filterMap_cons, List.filterMap_nil, Sum.elim_inl, hj_eq]
    have hpv := hprev.2
    have hnx := hnext.2
    rw [hgd, hpv, hnx]

private theorem choiceRho_axiom_spec {l m n : Nat} (v : ChoiceVec l) (hl : 0 < l) (hm : 0 < m)
    (hn : 2 ≤ n) (hk2 : 2 ≤ v.starCount) {c : Clause (chainNumVars l m n false)}
    (hc : c ∈ FormulaF l m n hl hm (by omega))
    {c' : Clause (chainNumVars v.starCount m n (choiceHasTail v hl))}
    (hc' : clauseRestrictBool (choiceRho m n v hl hm (by omega)) c = some c') :
    c' ∈ ChainCNF v.starCount m n (by omega) hm (by omega) (choiceHasTail v hl) ∧
    (isWClauseBool isWVar c = false → isWClauseBool isWVar c' = false) := by
  let ρ := choiceRho m n v hl hm (by omega)
  let hasT := choiceHasTail v hl
  have hl2 : 2 ≤ l := by
    rw [← starPrefix_full v] at hk2
    unfold starPrefix at hk2
    have hfl := List.length_filter_le (fun c : Fin 4 => decide (c.1 < 2)) (v.toList.take l)
    have htk := List.length_take_le l v.toList
    omega
  rcases List.mem_append.mp hc with hW | hX
  · refine ⟨?_, fun hnw => absurd (chainWClauses_all_wVars c hW) fun h => by
      have : isWClauseBool isWVar c = true := List.all_eq_true.mpr h
      rw [this] at hnw; cases hnw⟩
    unfold chainWClauses at hW
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hW
    obtain ⟨jw, _, q, _, hcb⟩ := hW
    have hw_ok : ∀ b : Bool, clauseRestrictBool ρ (wEqClause jw q.1 (Nat.add_lt_of_lt_sub q.2) b) =
        some c' → c' ∈ chainWClauses v.starCount m n hasT := fun b hcb_eq => by
      have hq1 : q.1 + 1 < n := Nat.add_lt_of_lt_sub q.2
      by_cases hjw : (v.get jw).1 < 2
      · let jw' : Fin v.starCount := ⟨starPrefix v jw.1, starPrefix_lt_of_star v jw.2 hjw⟩
        have hweq : clauseRestrictBool ρ (wEqClause jw q.1 hq1 b) =
            some (@wEqClause v.starCount m n hasT jw' q.1 hq1 b) := by
          refine clauseRestrictBool_eq_some_of_map ?_ ?_ ?_ ?_
          · unfold wEqClause
            exact nodup_two fun h => by
              have hv := congrArg Fin.val (wVarIdx_inj (congrArg Lit.var h)).2
              dsimp at hv; omega
          · intro ⟨lt, hl1, hl2⟩
            simp only [wEqClause, List.mem_cons, List.not_mem_nil, or_false] at hl1 hl2
            rcases hl1 with rfl | rfl <;> rcases hl2 with h2 | h2
            · cases b <;> cases h2
            · have hv := congrArg Fin.val (wVarIdx_inj (congrArg Lit.var h2)).2
              dsimp at hv; omega
            · have hv := congrArg Fin.val (wVarIdx_inj (congrArg Lit.var h2)).2
              dsimp at hv; omega
            · cases b <;> cases h2
          · simp [wEqClause, substLit, ρ, choiceRho_wVarIdx, hjw]
          · simp [wEqClause, substLit, ρ, choiceRho_wVarIdx, hjw, jw']
        rw [hweq] at hcb_eq; cases hcb_eq
        unfold chainWClauses
        simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨jw', List.mem_finRange jw', q, List.mem_finRange q,
          by cases b <;> [exact Or.inr rfl; exact Or.inl rfl]⟩
      · have hnone : clauseRestrictBool ρ (wEqClause jw q.1 hq1 b) = none := by
          rw [clauseRestrict_none_iff]; left
          by_cases h3 : (v.get jw).1 = 3
          · cases b
            · exact ⟨⟨wVarIdx jw ⟨q.1 + 1, hq1⟩, true⟩,
                List.mem_cons_of_mem _ List.mem_cons_self,
                by simp [substLit, ρ, choiceRho_wVarIdx, h3]⟩
            · exact ⟨⟨wVarIdx jw ⟨q.1, by omega⟩, true⟩, List.mem_cons_self,
                by simp [substLit, ρ, choiceRho_wVarIdx, h3]⟩
          · cases b
            · exact ⟨⟨wVarIdx jw ⟨q.1, by omega⟩, false⟩, List.mem_cons_self,
                by simp [substLit, ρ, choiceRho_wVarIdx, hjw, h3]⟩
            · exact ⟨⟨wVarIdx jw ⟨q.1 + 1, hq1⟩, false⟩,
                List.mem_cons_of_mem _ List.mem_cons_self,
                by simp [substLit, ρ, choiceRho_wVarIdx, hjw, h3]⟩
        rw [hnone] at hcb_eq; cases hcb_eq
    rcases hcb with rfl | rfl
    · exact List.mem_append_left _ (hw_ok true hc')
    · exact List.mem_append_left _ (hw_ok false hc')
  · unfold chainXClauses xTailClauses at hX
    simp only [Bool.false_eq_true, ↓reduceDIte, List.append_nil, List.mem_flatMap,
      List.mem_cons, List.not_mem_nil, or_false] at hX
    obtain ⟨i, _, hcb⟩ := hX
    let jg : Fin l := ⟨i.1 % l, Nat.mod_lt i.1 hl⟩
    have hx_ok : ∀ b : Bool,
        clauseRestrictBool ρ (xChainClause (k := l) (m := m) (n := n) (hasTail := false) hl (by omega) i b) =
          some c' →
        c' ∈ chainXClauses v.starCount m n (by omega) hm (by omega) hasT ∧
        (isWClauseBool isWVar
          (xChainClause (k := l) (m := m) (n := n) (hasTail := false) hl (by omega) i b) = false →
          isWClauseBool isWVar c' = false) := fun b hcb_eq => by
      by_cases hjg : (v.get jg).1 < 2
      · rw [choiceRho_xChain_star_map v hl hm hn hk2 i b hjg] at hcb_eq
        cases hcb_eq
        refine ⟨List.mem_append_left _ ?_, fun _ => ?_⟩
        · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨⟨stepCnt v i.1, _⟩, List.mem_finRange _,
            by cases b <;> [exact Or.inr rfl; exact Or.inl rfl]⟩
        · exact xChainClause_has_xVar (by omega) hm (by omega) hasT (Or.inl (by
            calc 2 ≤ v.starCount := hk2
            _ = 1 * v.starCount := (Nat.one_mul _).symm
            _ ≤ m * v.starCount := Nat.mul_le_mul_right _ hm)) _ _
      · by_cases hsat_b : !b = decide ((v.get jg).1 = 3)
        · have hdg : decide ((v.get jg).1 = 3) = !b := by
            cases b <;> cases h3 : decide ((v.get jg).1 = 3) <;> simp_all
          have hnone : clauseRestrictBool ρ (xChainClause hl (by omega) i b) = none := by
            rw [clauseRestrict_none_iff]; left
            exact ⟨⟨wVarIdx jg ⟨0, by omega⟩, !b⟩, List.mem_append_left _ List.mem_cons_self, by
              dsimp only [substLit, ρ]; rw [choiceRho_wVarIdx]; simp only [hjg, ↓reduceDIte, hdg]
              cases b <;> rfl⟩
          rw [hnone] at hcb_eq; cases hcb_eq
        · by_cases hi_last : i.1 < m * l - 1
          · have hsame : stepCnt v (i.1 + 1) = stepCnt v i.1 := by
              rw [stepCnt_succ v hl]; dsimp only [jg] at hjg
              simp only [hjg, ↓reduceIte, Nat.add_zero]
            have hnone : clauseRestrictBool ρ (xChainClause hl (by omega) i b) = none := by
              rw [clauseRestrict_none_iff]
              by_cases h0 : stepCnt v i.1 = 0
              · left
                refine ⟨⟨xVarIdx i.1 (by unfold xVarCount; simp; exact hi_last), true⟩,
                  List.mem_append_right _ (List.mem_append_right _ (by
                    simp [xVarCount, hi_last])), ?_⟩
                simp [substLit, ρ, choiceRho_xVarIdx, hsame, h0]
              · have hi_pos : 0 < i.1 := by
                  by_contra hnz; have he0 : i.1 = 0 := by omega
                  have hz : stepCnt v 0 = 0 := by simp [stepCnt, starPrefix]
                  rw [he0] at h0; exact h0 hz
                have hscp : 0 < stepCnt v i.1 := Nat.pos_of_ne_zero h0
                have h1_b : i.1 - 1 < xVarCount l m false := by unfold xVarCount; simp; omega
                have h2_b : i.1 < xVarCount l m false := by unfold xVarCount; simp; exact hi_last
                have hlt1 : (⟨xVarIdx (i.1 - 1) h1_b, false⟩ : Lit (chainNumVars l m n false)) ∈
                    xChainClause (k := l) (m := m) (n := n) (hasTail := false) hl (by omega) i b := by
                  unfold xChainClause aXStepLits
                  exact List.mem_append_right _ (List.mem_append_left _ (by simp [hi_pos]))
                have hlt2 : (⟨xVarIdx i.1 h2_b, true⟩ : Lit (chainNumVars l m n false)) ∈
                    xChainClause (k := l) (m := m) (n := n) (hasTail := false) hl (by omega) i b := by
                  unfold xChainClause aXStepLits
                  exact List.mem_append_right _ (List.mem_append_right _ (by simp [h2_b]))
                have hbnd : stepCnt v (i.1 - 1 + 1) - 1 < xVarCount v.starCount m hasT :=
                  choiceRho_xBound v hl hm (by omega)
                    (by rw [show i.1 - 1 + 1 = i.1 by omega]; exact hscp)
                have hci : i.1 - 1 + 1 = i.1 := by omega
                refine Or.inr ⟨_, hlt2, _, hlt1, ⟨xVarIdx (stepCnt v i.1 - 1) (by
                    rwa [hci] at hbnd), true⟩, ?_, ?_⟩
                · dsimp only [substLit, ρ]; rw [choiceRho_xVarIdx]
                  simp only [hsame, h0, ↓reduceDIte]
                · dsimp only [substLit, ρ]; rw [choiceRho_xVarIdx]
                  simp only [hci, h0, ↓reduceDIte]; rfl
            rw [hnone] at hcb_eq; cases hcb_eq
          · have hieq : i.1 = m * l - 1 := by omega
            have h1 : (m - 1 + 1) * l = m * l := by rw [show m - 1 + 1 = m by omega]
            rw [Nat.add_mul, Nat.one_mul] at h1
            have hmod_end : (m * l - 1) % l = l - 1 := by
              rw [show m * l - 1 = (l - 1) + (m - 1) * l by omega, Nat.add_mul_mod_self_right,
                Nat.mod_eq_of_lt (Nat.sub_lt hl Nat.one_pos)]
            have hht_t : hasT = true := by
              have hjgl : ¬ ((v.get ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩).1 < 2) := by
                simpa [jg, hieq, hmod_end] using hjg
              simp [hasT, choiceHasTail, hjgl]
            have hi_pos : 0 < i.1 := by
              have : 2 ≤ m * l := Nat.le_trans hl2 (Nat.le_mul_of_pos_left l hm); omega
            have hpos_mk : 0 < m * v.starCount := Nat.mul_pos hm (by omega)
            have hsc_full : stepCnt v i.1 = m * v.starCount := by
              have hs := stepCnt_succ v hl i.1
              rw [show i.1 + 1 = m * l by omega, stepCnt_mul v hl m] at hs
              dsimp only [jg] at hjg
              simp only [hjg, ↓reduceIte, Nat.add_zero] at hs
              exact hs.symm
            have hxb : m * v.starCount - 1 < xVarCount v.starCount m hasT := by
              unfold xVarCount; rw [hht_t]; simp; omega
            let tailLit : Lit (chainNumVars v.starCount m n hasT) :=
              ⟨xVarIdx (m * v.starCount - 1) hxb, false⟩
            have hxb_in : i.1 - 1 < xVarCount l m false := by unfold xVarCount; simp; omega
            have hi_nx : ¬ (i.1 < xVarCount l m false) := by unfold xVarCount; simp; omega
            have hxcl_eq : xChainClause (k := l) (m := m) (n := n) (hasTail := false) hl (by omega) i b =
                aGuardLits (by omega) jg b ++ [⟨xVarIdx (i.1 - 1) hxb_in, false⟩] := by
              unfold xChainClause aXStepLits
              simp only [hi_pos, hi_nx, ↓reduceDIte, List.append_nil]
              rfl
            have hsub_g : ∀ q0 : Fin n,
                substLit ρ ⟨wVarIdx jg q0, !b⟩ = .inr false := fun q0 => by
              dsimp only [substLit, ρ]; rw [choiceRho_wVarIdx]; simp only [hjg, ↓reduceDIte]
              cases b <;> cases hb3 : decide ((v.get jg).1 = 3) <;> simp_all
            have hsub_x : substLit ρ ⟨xVarIdx (i.1 - 1) hxb_in, false⟩ = .inl tailLit := by
              dsimp only [substLit, ρ]; rw [choiceRho_xVarIdx]
              have hc_m : stepCnt v (i.1 - 1 + 1) = m * v.starCount := by
                rw [show i.1 - 1 + 1 = i.1 by omega, hsc_full]
              simp only [hc_m, Nat.ne_of_gt hpos_mk, ↓reduceDIte]
              rfl
            have hc_tail : clauseRestrictBool ρ
                (xChainClause (k := l) (m := m) (n := n) (hasTail := false) hl (by omega) i b) =
                some [tailLit] := by
              rw [hxcl_eq]
              refine clauseRestrictBool_eq_some_of_map (List.nodup_singleton tailLit)
                (fun ⟨l1, h1, h2⟩ => by
                  simp only [List.mem_singleton] at h1 h2; subst h1
                  cases congrArg Lit.sign h2) ?_ ?_
              · unfold aGuardLits
                simp [hsub_g ⟨0, by omega⟩, hsub_g ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩,
                  hsub_x]
              · unfold aGuardLits
                simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
                  hsub_g ⟨0, by omega⟩, hsub_g ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩,
                  hsub_x, List.filterMap_cons, List.filterMap_nil]
                rfl
            rw [hc_tail] at hcb_eq; cases hcb_eq
            refine ⟨List.mem_append_right _ ?_, fun _ => ?_⟩
            · unfold xTailClauses; simp [hht_t]; rfl
            · simp only [isWClauseBool, List.all_cons, List.all_nil, Bool.and_true,
                tailLit, isWVar, xVarIdx]
              exact decide_eq_false (by
                unfold xVarCount; dsimp only [hasT] at hht_t; rw [hht_t]; simp; omega)
    rcases hcb with rfl | rfl
    · have := hx_ok true hc'; exact ⟨List.mem_append_right _ this.1, this.2⟩
    · have := hx_ok false hc'; exact ⟨List.mem_append_right _ this.1, this.2⟩

/-- `choiceRho v` satisfies `SubstWPres` from `FormulaF l m n` into
`ChainCNF v.starCount m n (choiceHasTail v hl)` whenever `2 ≤ v.starCount` and `2 ≤ n`. -/
theorem choiceRho_substWPres {l m n : Nat} (v : ChoiceVec l) (hl : 0 < l) (hm : 0 < m) (hn : 2 ≤ n)
    (hk2 : 2 ≤ v.starCount) (π : ExactGeneralRMADAG (FormulaF l m n hl hm (by omega))) :
    SubstWPres (ChainCNF v.starCount m n (by omega) hm (by omega) (choiceHasTail v hl))
      π.nodes (choiceRho m n v hl hm (by omega)) isWVar isWVar := by
  let ρ := choiceRho m n v hl hm (by omega)
  have hl2 : 2 ≤ l := by
    rw [← starPrefix_full v] at hk2
    unfold starPrefix at hk2
    have hfl := List.length_filter_le (fun c : Fin 4 => decide (c.1 < 2)) (v.toList.take l)
    have htk := List.length_take_le l v.toList
    omega
  have hw_block_op : ∀ j, (hj : j < π.nodes.length) → exactNodeDependsX isWVar π.nodes j = false →
      SameBlockOpp false (π.nodes[j]'hj).clause :=
    (lemma_5_3_chainCNF_wOnly hl hm (by omega) false (Or.inl (by
      calc 2 ≤ l := hl2
      _ = 1 * l := (Nat.one_mul l).symm
      _ ≤ m * l := Nat.mul_le_mul_right l hm)) π).1
  refine ⟨?_, ?_, ?_⟩
  · intro j hj hdx c' hc'
    obtain ⟨jw, q₁, q₂, _, hiff⟩ := hw_block_op j hj hdx
    have hjw_star : (v.get jw).1 < 2 := by
      by_contra hns
      have hbad : clauseRestrictBool ρ (π.nodes[j]'hj).clause = none := by
        rw [clauseRestrict_none_iff]; left
        by_cases h3 : (v.get jw).1 = 3
        · exact ⟨⟨wVarIdx jw q₁, true⟩, (hiff _).mpr (Or.inl rfl),
            by simp [ρ, substLit, choiceRho_wVarIdx, h3]⟩
        · exact ⟨⟨wVarIdx jw q₂, false⟩, (hiff _).mpr (Or.inr rfl),
            by simp [ρ, substLit, choiceRho_wVarIdx, hns, h3]⟩
      rw [hbad] at hc'; cases hc'
    refine ⟨?_, ?_⟩
    · unfold isWClauseBool; rw [List.all_eq_true]; intro lt' hlt'
      obtain ⟨lt, hlt, hsl⟩ := (mem_clauseRestrict_iff hc' lt').mp hlt'
      rcases (hiff lt).mp hlt with rfl | rfl <;>
      · dsimp only [substLit, ρ] at hsl
        rw [choiceRho_wVarIdx] at hsl
        simp only [hjw_star, ↓reduceDIte] at hsl
        cases hsl; dsimp [isWVar, wVarIdx]; exact decide_eq_true (by omega)
    · intro lt hlt
      let jw' : Fin v.starCount := ⟨starPrefix v jw.1, starPrefix_lt_of_star v jw.2 hjw_star⟩
      have hw_lit : ∀ (q : Fin n) (sg : Bool),
          ⟨wVarIdx jw q, sg⟩ ∈ (π.nodes[j]'hj).clause →
          ∃ v' : Fin (chainNumVars v.starCount m n (choiceHasTail v hl)),
            ρ (wVarIdx jw q) = .inl v' ∧ isWVar v' = true ∧
            (∀ u, ρ u = .inl v' → u = wVarIdx jw q) ∧
            ⟨v', sg⟩ ∈ c' := by
        intro q sg hmem
        have hq_map : ρ (wVarIdx jw q) =
            .inl (wVarIdx (k := v.starCount) (m := m) (n := n) (hasTail := choiceHasTail v hl) jw' q) := by
          dsimp only [ρ]; rw [choiceRho_wVarIdx]; simp only [hjw_star, ↓reduceDIte]; rfl
        have hw_var : isWVar (k := v.starCount) (m := m) (n := n) (hasTail := choiceHasTail v hl)
            (wVarIdx jw' q) = true := by
          dsimp [isWVar, wVarIdx]; exact decide_eq_true (by omega)
        exact ⟨wVarIdx jw' q, hq_map, hw_var,
          fun u hu => choiceRho_wVarIdx_inj m n v hl hm (by omega) jw hjw_star q hu,
          (mem_clauseRestrict_iff hc' _).mpr ⟨_, hmem, by
            dsimp only [ρ] at hq_map; dsimp only [substLit]; rw [hq_map]⟩⟩
      rcases (hiff lt).mp hlt with rfl | rfl
      · exact hw_lit q₁ true hlt
      · exact hw_lit q₂ false hlt
  · intro j hj c hq hnw c' hc'
    have hvalid := π.valid j hj
    have heq : π.nodes[j]'hj = .axiomNode c :=
      Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hq])
    rw [heq] at hvalid
    exact (choiceRho_axiom_spec v hl hm hn hk2 hvalid.1 hc').2 hnw
  · intro j hj c hq c' hc'
    have hvalid := π.valid j hj
    have heq : π.nodes[j]'hj = .axiomNode c :=
      Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hq])
    rw [heq] at hvalid
    exact (choiceRho_axiom_spec v hl hm hn hk2 hvalid.1 hc').1

private theorem list_filterMap_length_le {α β : Type} (f : α → Option β) :
    ∀ xs : List α, (xs.filterMap f).length ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
      have ih := list_filterMap_length_le f xs
      dsimp only [List.filterMap_cons]
      cases f x <;> simp <;> omega

/-- List of distinct `W`-block indices `j : Fin k` mentioned in clause `c`. -/
def wBlocksOfClause (k m n : Nat) (hasTail : Bool) (hn : 0 < n)
    (c : Clause (chainNumVars k m n hasTail)) : List (Fin k) :=
  (List.finRange k).filter (fun j =>
    c.any (fun lt => decide (wBlockOf? k m n hasTail hn lt.var = some j)))

/-- Number of distinct `W`-blocks mentioned in `c` (`µ(c)` in `[VLFK23]`). -/
def wBlockCount (k m n : Nat) (hasTail : Bool) (hn : 0 < n)
    (c : Clause (chainNumVars k m n hasTail)) : Nat :=
  (wBlocksOfClause k m n hasTail hn c).length

private theorem mem_wBlocksOfClause_iff {k m n : Nat} {hasTail : Bool} (hn : 0 < n)
    {c : Clause (chainNumVars k m n hasTail)} {j : Fin k} :
    j ∈ wBlocksOfClause k m n hasTail hn c ↔
      ∃ lt ∈ c, wBlockOf? k m n hasTail hn lt.var = some j := by
  unfold wBlocksOfClause
  simp only [List.mem_filter, List.mem_finRange, true_and, List.any_eq_true, decide_eq_true_eq]

private theorem wBlocksOfClause_nodup (k m n : Nat) (hasTail : Bool) (hn : 0 < n)
    (c : Clause (chainNumVars k m n hasTail)) :
    (wBlocksOfClause k m n hasTail hn c).Nodup :=
  List.Nodup.filter _ (List.nodup_finRange k)

private theorem wBlockOf_eq_some_iff {k m n : Nat} {hasTail : Bool} (hn : 0 < n)
    {v : Fin (chainNumVars k m n hasTail)} {j : Fin k} :
    wBlockOf? k m n hasTail hn v = some j ↔
      ∃ q : Fin n, v = wVarIdx j q := by
  constructor
  · intro h
    unfold wBlockOf? at h
    by_cases hge : xVarCount k m hasTail ≤ v.1
    · simp only [hge, ↓reduceDIte, Option.some.injEq, Fin.ext_iff] at h
      have hoff : v.1 - xVarCount k m hasTail < k * n := by
        have := v.2; unfold chainNumVars at this; omega
      let q : Fin n := ⟨(v.1 - xVarCount k m hasTail) % n, Nat.mod_lt _ hn⟩
      refine ⟨q, Fin.ext ?_⟩
      dsimp only [wVarIdx, q]
      have hdm := Nat.div_add_mod (v.1 - xVarCount k m hasTail) n
      rw [h, Nat.mul_comm n j.1] at hdm
      omega
    · simp only [hge, ↓reduceDIte] at h; cases h
  · rintro ⟨q, rfl⟩
    exact wBlockOf_wVarIdx hn j q

/-- `choiceRho v` never increases `wBlockCount` on surviving clauses. -/
theorem wBlockCount_choiceRho_le {l m n : Nat} (v : ChoiceVec l) (hl : 0 < l) (hm : 0 < m)
    (hn : 0 < n) {c : Clause (chainNumVars l m n false)}
    {c' : Clause (chainNumVars v.starCount m n (choiceHasTail v hl))}
    (hc' : clauseRestrictBool (choiceRho m n v hl hm hn) c = some c') :
    wBlockCount v.starCount m n (choiceHasTail v hl) hn c' ≤ wBlockCount l m n false hn c := by
  let kept : List (Fin v.starCount) :=
    (wBlocksOfClause l m n false hn c).filterMap fun j =>
      if h : (v.get j).1 < 2 then some ⟨starPrefix v j.1, starPrefix_lt_of_star v j.2 h⟩ else none
  have hsub : ∀ j' ∈ wBlocksOfClause v.starCount m n (choiceHasTail v hl) hn c', j' ∈ kept := by
    intro j' hj'
    obtain ⟨lt', hlt', hwb'⟩ := (mem_wBlocksOfClause_iff hn).mp hj'
    obtain ⟨lt, hlt, hsl⟩ := (mem_clauseRestrict_iff hc' lt').mp hlt'
    obtain ⟨q', hlt'_eq⟩ := (wBlockOf_eq_some_iff hn).mp hwb'
    have hge : ¬ lt.var.1 < xVarCount l m false := by
      intro hlt_x
      have hsub_x : choiceRho m n v hl hm hn lt.var =
          choiceRho m n v hl hm hn (xVarIdx lt.var.1 hlt_x) := rfl
      cases hcr : choiceRho m n v hl hm hn (xVarIdx lt.var.1 hlt_x) with
      | inr b =>
          dsimp only [substLit] at hsl
          rw [hsub_x, hcr] at hsl; cases hsl
      | inl vx =>
          dsimp only [substLit] at hsl
          rw [hsub_x, hcr] at hsl
          have hlv := congrArg Lit.var (Sum.inl.inj hsl)
          rw [hlt'_eq] at hlv
          rw [choiceRho_xVarIdx] at hcr
          by_cases hc0 : stepCnt v (lt.var.1 + 1) = 0
          · simp only [hc0, ↓reduceDIte] at hcr; cases hcr
          · simp only [hc0, ↓reduceDIte] at hcr; cases hcr
            exact xVarIdx_ne_wVarIdx (hasTail := choiceHasTail v hl)
              (choiceRho_xBound v hl hm (by simpa [xVarCount] using hlt_x) (Nat.pos_of_ne_zero hc0))
              _ _ hlv
    have hj_lt : (lt.var.1 - xVarCount l m false) / n < l := by
      have := lt.var.2; unfold chainNumVars at this; exact (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
    let j : Fin l := ⟨(lt.var.1 - xVarCount l m false) / n, hj_lt⟩
    let q : Fin n := ⟨(lt.var.1 - xVarCount l m false) % n, Nat.mod_lt _ hn⟩
    have hlt_eq : lt.var = wVarIdx j q := by
      apply Fin.ext; dsimp [wVarIdx, j, q]
      have hdm := Nat.div_add_mod (lt.var.1 - xVarCount l m false) n
      rw [Nat.mul_comm n _] at hdm; omega
    have hj_mem : j ∈ wBlocksOfClause l m n false hn c :=
      (mem_wBlocksOfClause_iff hn).mpr ⟨lt, hlt, by rw [hlt_eq, wBlockOf_wVarIdx]⟩
    dsimp only [substLit] at hsl
    rw [hlt_eq, choiceRho_wVarIdx] at hsl
    by_cases hcs : (v.get j).1 < 2
    · simp only [hcs, ↓reduceDIte] at hsl
      have hv_eq := congrArg Lit.var (Sum.inl.inj hsl)
      rw [hlt'_eq] at hv_eq
      have hj'_eq : j' = ⟨starPrefix v j.1, starPrefix_lt_of_star v j.2 hcs⟩ :=
        (wVarIdx_inj hv_eq).1.symm
      rw [hj'_eq]
      exact List.mem_filterMap.mpr ⟨j, hj_mem, by simp [hcs]⟩
    · simp only [hcs, ↓reduceDIte] at hsl; cases hsl
  exact Nat.le_trans
    (nodup_length_le_of_subset _ kept (wBlocksOfClause_nodup _ _ _ _ _ c') hsub)
    (list_filterMap_length_le _ _)

/-- Killer witness list `(j, lt.sign)` extracted from the distinct `W`-blocks appearing in `c`. -/
def clauseWBlockWits (l m n : Nat) (hn : 0 < n)
    (c : Clause (chainNumVars l m n false)) : List (Fin l × Bool) :=
  (wBlocksOfClause l m n false hn c).filterMap fun j =>
    (c.find? (fun lt => decide (wBlockOf? l m n false hn lt.var = some j))).map
      fun lt => (j, lt.sign)

private theorem clauseWBlockWits_spec (l m n : Nat) (hn : 0 < n)
    (c : Clause (chainNumVars l m n false)) :
    ((clauseWBlockWits l m n hn c).map Prod.fst).Nodup ∧
    (clauseWBlockWits l m n hn c).length = wBlockCount l m n false hn c ∧
    ∀ p ∈ clauseWBlockWits l m n hn c,
      ∃ lt ∈ c, wBlockOf? l m n false hn lt.var = some p.1 ∧ lt.sign = p.2 := by
  have hmap_sub : ∀ (js : List (Fin l)),
      js.Nodup →
      (∀ j ∈ js, ∃ lt ∈ c, wBlockOf? l m n false hn lt.var = some j) →
      let out := js.filterMap fun j =>
        (c.find? (fun lt => decide (wBlockOf? l m n false hn lt.var = some j))).map
          fun lt => (j, lt.sign)
      out.map Prod.fst = js ∧
      ∀ p ∈ out, ∃ lt ∈ c, wBlockOf? l m n false hn lt.var = some p.1 ∧ lt.sign = p.2 := by
    intro js hnd hmem
    induction js with
    | nil => exact ⟨rfl, fun _ h => by cases h⟩
    | cons j js ih =>
        rw [List.nodup_cons] at hnd
        obtain ⟨ih1, ih2⟩ := ih hnd.2 (fun j' hj' => hmem j' (List.mem_cons_of_mem _ hj'))
        obtain ⟨lt0, hlt0_m, hlt0_b⟩ := hmem j List.mem_cons_self
        have hfind : ∃ lt, c.find? (fun lt => decide (wBlockOf? l m n false hn lt.var = some j)) =
            some lt := by
          cases hf : c.find? (fun lt => decide (wBlockOf? l m n false hn lt.var = some j)) with
          | some lt => exact ⟨lt, rfl⟩
          | none =>
              exfalso
              have := List.find?_eq_none.mp hf lt0 hlt0_m
              simp [hlt0_b] at this
        obtain ⟨lt, hlt_f⟩ := hfind
        have hlt_m : lt ∈ c := List.mem_of_find?_eq_some hlt_f
        have hlt_b : wBlockOf? l m n false hn lt.var = some j :=
          of_decide_eq_true (List.find?_some (p := fun lt : Lit (chainNumVars l m n false) =>
            decide (wBlockOf? l m n false hn lt.var = some j)) hlt_f)
        simp only [List.filterMap_cons, hlt_f, Option.map_some, List.map_cons, ih1,
          List.mem_cons]
        refine ⟨trivial, fun p hp => ?_⟩
        rcases hp with rfl | hp
        · exact ⟨lt, hlt_m, hlt_b, rfl⟩
        · exact ih2 p hp
  obtain ⟨hm, hmem⟩ := hmap_sub (wBlocksOfClause l m n false hn c)
    (wBlocksOfClause_nodup l m n false hn c) (fun j hj => (mem_wBlocksOfClause_iff hn).mp hj)
  refine ⟨?_, ?_, hmem⟩
  · dsimp only [clauseWBlockWits]; rw [hm]; exact wBlocksOfClause_nodup l m n false hn c
  · have hlen := congrArg List.length hm
    rw [List.length_map] at hlen
    exact hlen

private theorem choiceRho_kills_of_witness_hit {l m n : Nat} (v : ChoiceVec l) (hl : 0 < l)
    (hm : 0 < m) (hn : 0 < n) {c : Clause (chainNumVars l m n false)}
    (hfail : avoidsAllWits v (clauseWBlockWits l m n hn c) = false) :
    clauseRestrictBool (choiceRho m n v hl hm hn) c = none := by
  unfold avoidsAllWits at hfail
  rw [List.all_eq_false] at hfail
  obtain ⟨p, hp_mem, hp_eq⟩ := hfail
  simp only [Bool.not_eq_true, decide_eq_false_iff_not, ne_eq, not_not] at hp_eq
  obtain ⟨lt, hlt_c, hlt_wb, hlt_sg⟩ := (clauseWBlockWits_spec l m n hn c).2.2 p hp_mem
  obtain ⟨q, hvar⟩ := (wBlockOf_eq_some_iff hn).mp hlt_wb
  have hsub : substLit (choiceRho m n v hl hm hn) lt = .inr true := by
    dsimp only [substLit]
    rw [hvar, choiceRho_wVarIdx]
    have hns : ¬ (v.get p.1).1 < 2 := by rw [hp_eq]; cases p.2 <;> decide
    simp only [hns, ↓reduceDIte]
    rw [hp_eq, hlt_sg]
    cases p.2 <;> rfl
  exact clauseRestrict_none_iff.mpr (Or.inl ⟨lt, hlt_c, hsub⟩)

/-- **`[VLFK23, Lemma 5.5]` on `FormulaF (60 * b) m n`:**
For any `ExactGeneralRMADAG` `π` of `FormulaF (60 * b) m n` with `π.nodes.length ≤ 8 ^ b` (`b ≥ 1`),
there constructively exists `v : ChoiceVec (60 * b)` with `15 * b ≤ v.starCount` such that every
surviving clause under `choiceRho m n v` has `wBlockCount ≤ 60 * b / 8`. -/
theorem lemma_5_5_formulaF_restriction {b m n : Nat} (hb : 1 ≤ b) (hm : 0 < m) (hn : 2 ≤ n)
    (π : ExactGeneralRMADAG (FormulaF (60 * b) m n (by omega) hm (by omega)))
    (hπ : π.nodes.length ≤ 8 ^ b) :
    ∃ v : ChoiceVec (60 * b),
      15 * b ≤ v.starCount ∧
      ∀ j, (hj : j < π.nodes.length) →
        ∀ c', clauseRestrictBool (choiceRho m n v (by omega) hm (by omega))
            (π.nodes[j]'hj).clause = some c' →
          wBlockCount v.starCount m n (choiceHasTail v (by omega)) (by omega) c' ≤ 60 * b / 8 := by
  let hn_pos : 0 < n := by omega
  let wideNodes := π.nodes.filter fun nd =>
    decide (60 * b / 8 + 1 ≤ wBlockCount (60 * b) m n false hn_pos nd.clause)
  let witsList := wideNodes.map fun nd => clauseWBlockWits (60 * b) m n hn_pos nd.clause
  have hlen : witsList.length ≤ 8 ^ b := by
    dsimp only [witsList, wideNodes]
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) hπ
  have hwit : ∀ w ∈ witsList, (w.map Prod.fst).Nodup ∧ 60 * b / 8 + 1 ≤ w.length := by
    intro w hw
    obtain ⟨nd, hnd_m, rfl⟩ := List.mem_map.mp hw
    have hnd_f := of_decide_eq_true (List.mem_filter.mp hnd_m).2
    have hsp := clauseWBlockWits_spec (60 * b) m n hn_pos nd.clause
    exact ⟨hsp.1, hsp.2.1 ▸ hnd_f⟩
  obtain ⟨v, hstar, hkill⟩ := lemma_5_5_pure_nat_counting_core hb witsList hlen hwit
  refine ⟨v, hstar, fun j hj c' hc' => ?_⟩
  by_cases hwide : 60 * b / 8 + 1 ≤ wBlockCount (60 * b) m n false hn_pos (π.nodes[j]'hj).clause
  · exfalso
    have hnd_m : π.nodes[j]'hj ∈ wideNodes :=
      List.mem_filter.mpr ⟨List.getElem_mem hj, decide_eq_true hwide⟩
    have hw_m : clauseWBlockWits (60 * b) m n hn_pos (π.nodes[j]'hj).clause ∈ witsList :=
      List.mem_map.mpr ⟨_, hnd_m, rfl⟩
    have hnone := choiceRho_kills_of_witness_hit v (by omega) hm hn_pos (hkill _ hw_m)
    rw [hnone] at hc'; cases hc'
  · have hle := wBlockCount_choiceRho_le v (by omega) hm hn_pos hc'
    omega

/-! ## Section 5: Interval Decomposition (`Lemmas 5.4, 5.7–5.10`) & Unconditional Bounds -/

private theorem xVarIdx_inj {k m n : Nat} {hasTail : Bool} {i₁ i₂ : Nat}
    {h₁ : i₁ < xVarCount k m hasTail} {h₂ : i₂ < xVarCount k m hasTail}
    (heq : @xVarIdx k m n hasTail i₁ h₁ = xVarIdx i₂ h₂) : i₁ = i₂ :=
  congrArg Fin.val heq

private theorem no_neg_x_before_missing {k n : Nat} (hk : 2 ≤ k) (hn : 2 ≤ n)
    {nodes : List (ExactDAGNode (chainNumVars k 1 n false))}
    (hv : exactDAGNodesValid (ChainCNF k 1 n (by omega) Nat.one_pos (by omega) false) nodes)
    (r : Nat) (hr_lt : r + 1 < k) (target : Nat)
    (hmiss : ∀ a c, ExactDAGAncestor nodes a target → nodes[a]? = some (.axiomNode c) →
      c ≠ xChainClause (by omega) (by omega) ⟨r + 1, by omega⟩ true ∧
      c ≠ xChainClause (by omega) (by omega) ⟨r + 1, by omega⟩ false) :
    let hrx : r < xVarCount k 1 false := by unfold xVarCount; simp; omega
    let xNeg : Lit (chainNumVars k 1 n false) := ⟨xVarIdx r hrx, false⟩
    (∀ u, (hu : u < nodes.length) → ExactDAGAncestor nodes u target →
      xNeg ∉ (nodes[u]'hu).clause) ∧
    (∀ a u b, ExactDAGAncestor nodes a u → ExactDAGAncestor nodes u target →
      nodes[a]? = some (.axiomNode (xChainClause (by omega) (by omega) ⟨r, by omega⟩ b)) →
      ∀ hu : u < nodes.length, ⟨xVarIdx r hrx, true⟩ ∈ (nodes[u]'hu).clause) := by
  intro hrx xNeg
  have hnot_neg_ax : ∀ {c : Clause (chainNumVars k 1 n false)},
      c ∈ ChainCNF k 1 n (by omega) Nat.one_pos (by omega) false →
      c ≠ xChainClause (by omega) (by omega) ⟨r + 1, by omega⟩ true →
      c ≠ xChainClause (by omega) (by omega) ⟨r + 1, by omega⟩ false →
      xNeg ∉ c := by
    intro c hc hnt hnf hmem
    unfold ChainCNF at hc
    rcases List.mem_append.mp hc with hW | hX
    · have hwc := chainWClauses_all_wVars c hW xNeg hmem
      dsimp only [xNeg, isWVar, xVarIdx] at hwc
      have : xVarCount k 1 false ≤ r := of_decide_eq_true hwc
      omega
    · unfold chainXClauses xTailClauses at hX
      simp only [Bool.false_eq_true, ↓reduceDIte, List.append_nil, List.mem_flatMap,
        List.mem_cons, List.not_mem_nil, or_false] at hX
      obtain ⟨i, _, rfl | rfl⟩ := hX <;>
      · simp only [xChainClause, aGuardLits, aXStepLits, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hmem
        rcases hmem with (h | h) | (h | h)
        · exact absurd (congrArg Lit.var h) (xVarIdx_ne_wVarIdx hrx _ _)
        · exact absurd (congrArg Lit.var h) (xVarIdx_ne_wVarIdx hrx _ _)
        · split_ifs at h with hp
          · simp only [List.mem_singleton] at h
            have heq : i.1 - 1 = r := by
              have hv := congrArg Fin.val (congrArg Lit.var h).symm
              simpa [xNeg, xVarIdx] using hv
            have hi_eq : i = ⟨r + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hi_eq] at hnt hnf
            first | exact hnt rfl | exact hnf rfl
          · cases h
        · split_ifs at h with hnx
          · simp only [List.mem_singleton] at h
            cases congrArg Lit.sign h
          · cases h
  have hno_neg : ∀ u, (hu : u < nodes.length) → ExactDAGAncestor nodes u target →
      xNeg ∉ (nodes[u]'hu).clause := by
    intro u
    induction u using Nat.strong_induction_on with
    | h u ih =>
        intro hu ha
        have hs := hv u hu
        cases hnd : nodes[u] with
        | axiomNode c =>
            rw [hnd] at hs
            have hm := hmiss u c ha (by rw [List.getElem?_eq_getElem hu, hnd])
            exact hnot_neg_ax hs.1 hm.1 hm.2
        | resolveNode iL iR piv cl =>
            have hq : nodes[u]? = some (.resolveNode iL iR piv cl) := by
              rw [List.getElem?_eq_getElem hu, hnd]
            rw [hnd] at hs
            obtain ⟨hiL, hiR, nL, nR, hnL, hnR, hres, _⟩ := hs
            have hiLn := Nat.lt_trans hiL hu
            have hiRn := Nat.lt_trans hiR hu
            have hnL_e : nodes[iL]'hiLn = nL :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem hiLn, hnL])
            have hnR_e : nodes[iR]'hiRn = nR :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem hiRn, hnR])
            have h1 := hnL_e ▸ ih iL hiL hiLn (exactDAGAncestor_trans (.stepL hu hq (.refl iL hiLn)) ha)
            have h2 := hnR_e ▸ ih iR hiR hiRn (exactDAGAncestor_trans (.stepR hu hq (.refl iR hiRn)) ha)
            intro hx
            rcases (hres.2.2 xNeg).mp hx with ⟨hm, _⟩ | ⟨hm, _⟩
            · exact h1 hm
            · exact h2 hm
  have hpos : ∀ a u b, ExactDAGAncestor nodes a u → ExactDAGAncestor nodes u target →
      nodes[a]? = some (.axiomNode (xChainClause (by omega) (by omega) ⟨r, by omega⟩ b)) →
      ∀ hu : u < nodes.length, ⟨xVarIdx r hrx, true⟩ ∈ (nodes[u]'hu).clause := by
    intro a u b hau
    induction hau with
    | refl _ =>
        intro _ hax hu
        simp only [List.getElem?_eq_getElem hu, Option.some.injEq] at hax
        have hcl := congrArg ExactDAGNode.clause hax
        rw [hcl]
        unfold xChainClause aXStepLits
        exact List.mem_append_right _ (List.mem_append_right _ (by simp [hrx]))
    | @stepL iL iR u' piv cl hu' hnd hauL ih =>
        intro hat hax _
        have hs := hv u' hu'
        have hu_e : nodes[u']'hu' = .resolveNode iL iR piv cl :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hu', hnd])
        rw [hu_e] at hs
        obtain ⟨hiL, hiR, nL, nR, hnL, hnR, hres, _⟩ := hs
        have hiLn : iL < nodes.length := Nat.lt_trans hiL hu'
        have hiRn : iR < nodes.length := Nat.lt_trans hiR hu'
        have hnL_e : nodes[iL]'hiLn = nL :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hiLn, hnL])
        have hnR_e : nodes[iR]'hiRn = nR :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hiRn, hnR])
        have hposL : ⟨xVarIdx r hrx, true⟩ ∈ nL.clause :=
          hnL_e ▸ ih (exactDAGAncestor_trans (.stepL hu' hnd (.refl iL hiLn)) hat) hax hiLn
        have hneg_R : xNeg ∉ nR.clause :=
          hnR_e ▸ hno_neg iR hiRn (exactDAGAncestor_trans (.stepR hu' hnd (.refl iR hiRn)) hat)
        dsimp only [xNeg] at hneg_R
        have hpiv_ne : piv ≠ xVarIdx r hrx := fun hpiv => by
          have h2 := hres.2.1; rw [hpiv] at h2; exact hneg_R h2
        have hmem : ⟨xVarIdx r hrx, true⟩ ∈ cl :=
          (hres.2.2 _).mpr (Or.inl ⟨hposL, fun h => hpiv_ne (congrArg Lit.var h).symm⟩)
        rwa [hu_e]
    | @stepR iL iR u' piv cl hu' hnd hauR ih =>
        intro hat hax _
        have hs := hv u' hu'
        have hu_e : nodes[u']'hu' = .resolveNode iL iR piv cl :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hu', hnd])
        rw [hu_e] at hs
        obtain ⟨hiL, hiR, nL, nR, hnL, hnR, hres, _⟩ := hs
        have hiLn : iL < nodes.length := Nat.lt_trans hiL hu'
        have hiRn : iR < nodes.length := Nat.lt_trans hiR hu'
        have hnL_e : nodes[iL]'hiLn = nL :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hiLn, hnL])
        have hnR_e : nodes[iR]'hiRn = nR :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hiRn, hnR])
        have hposR : ⟨xVarIdx r hrx, true⟩ ∈ nR.clause :=
          hnR_e ▸ ih (exactDAGAncestor_trans (.stepR hu' hnd (.refl iR hiRn)) hat) hax hiRn
        have hneg_R : xNeg ∉ nR.clause :=
          hnR_e ▸ hno_neg iR hiRn (exactDAGAncestor_trans (.stepR hu' hnd (.refl iR hiRn)) hat)
        dsimp only [xNeg] at hneg_R
        have hpiv_ne : piv ≠ xVarIdx r hrx := fun hpiv => by
          have h2 := hres.2.1; rw [hpiv] at h2; exact hneg_R h2
        have hmem : ⟨xVarIdx r hrx, true⟩ ∈ cl :=
          (hres.2.2 _).mpr (Or.inr ⟨hposR, fun h => hpiv_ne (congrArg Lit.var h).symm⟩)
        rwa [hu_e]
  exact ⟨fun u hu ha => hno_neg u hu ha, fun a u b hau hat hax hu => hpos a u b hau hat hax hu⟩

private theorem no_pos_x_after_missing {k n : Nat} (hk : 2 ≤ k) (hn : 2 ≤ n)
    {nodes : List (ExactDAGNode (chainNumVars k 1 n false))}
    (hv : exactDAGNodesValid (ChainCNF k 1 n (by omega) Nat.one_pos (by omega) false) nodes)
    (r : Nat) (hr_lt : r + 1 < k) (target : Nat)
    (hmiss : ∀ a c, ExactDAGAncestor nodes a target → nodes[a]? = some (.axiomNode c) →
      c ≠ xChainClause (by omega) (by omega) ⟨r, by omega⟩ true ∧
      c ≠ xChainClause (by omega) (by omega) ⟨r, by omega⟩ false) :
    let hrx : r < xVarCount k 1 false := by unfold xVarCount; simp; omega
    let xPos : Lit (chainNumVars k 1 n false) := ⟨xVarIdx r hrx, true⟩
    (∀ u, (hu : u < nodes.length) → ExactDAGAncestor nodes u target →
      xPos ∉ (nodes[u]'hu).clause) ∧
    (∀ a u b, ExactDAGAncestor nodes a u → ExactDAGAncestor nodes u target →
      nodes[a]? = some (.axiomNode (xChainClause (by omega) (by omega) ⟨r + 1, by omega⟩ b)) →
      ∀ hu : u < nodes.length, ⟨xVarIdx r hrx, false⟩ ∈ (nodes[u]'hu).clause) := by
  intro hrx xPos
  have hnot_pos_ax : ∀ {c : Clause (chainNumVars k 1 n false)},
      c ∈ ChainCNF k 1 n (by omega) Nat.one_pos (by omega) false →
      c ≠ xChainClause (by omega) (by omega) ⟨r, by omega⟩ true →
      c ≠ xChainClause (by omega) (by omega) ⟨r, by omega⟩ false →
      xPos ∉ c := by
    intro c hc hnt hnf hmem
    unfold ChainCNF at hc
    rcases List.mem_append.mp hc with hW | hX
    · have hwc := chainWClauses_all_wVars c hW xPos hmem
      dsimp only [xPos, isWVar, xVarIdx] at hwc
      have : xVarCount k 1 false ≤ r := of_decide_eq_true hwc
      omega
    · unfold chainXClauses xTailClauses at hX
      simp only [Bool.false_eq_true, ↓reduceDIte, List.append_nil, List.mem_flatMap,
        List.mem_cons, List.not_mem_nil, or_false] at hX
      obtain ⟨i, _, rfl | rfl⟩ := hX <;>
      · simp only [xChainClause, aGuardLits, aXStepLits, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hmem
        rcases hmem with (h | h) | (h | h)
        · exact absurd (congrArg Lit.var h) (xVarIdx_ne_wVarIdx hrx _ _)
        · exact absurd (congrArg Lit.var h) (xVarIdx_ne_wVarIdx hrx _ _)
        · split_ifs at h with hp
          · simp only [List.mem_singleton] at h
            cases congrArg Lit.sign h
          · cases h
        · split_ifs at h with hnx
          · simp only [List.mem_singleton] at h
            have heq : i.1 = r := by
              have hv := congrArg Fin.val (congrArg Lit.var h).symm
              simpa [xPos, xVarIdx] using hv
            have hi_eq : i = ⟨r, by omega⟩ := Fin.ext heq
            rw [hi_eq] at hnt hnf
            first | exact hnt rfl | exact hnf rfl
          · cases h
  have hno_pos : ∀ u, (hu : u < nodes.length) → ExactDAGAncestor nodes u target →
      xPos ∉ (nodes[u]'hu).clause := by
    intro u
    induction u using Nat.strong_induction_on with
    | h u ih =>
        intro hu ha
        have hs := hv u hu
        cases hnd : nodes[u] with
        | axiomNode c =>
            rw [hnd] at hs
            have hm := hmiss u c ha (by rw [List.getElem?_eq_getElem hu, hnd])
            exact hnot_pos_ax hs.1 hm.1 hm.2
        | resolveNode iL iR piv cl =>
            have hq : nodes[u]? = some (.resolveNode iL iR piv cl) := by
              rw [List.getElem?_eq_getElem hu, hnd]
            rw [hnd] at hs
            obtain ⟨hiL, hiR, nL, nR, hnL, hnR, hres, _⟩ := hs
            have hiLn := Nat.lt_trans hiL hu
            have hiRn := Nat.lt_trans hiR hu
            have hnL_e : nodes[iL]'hiLn = nL :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem hiLn, hnL])
            have hnR_e : nodes[iR]'hiRn = nR :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem hiRn, hnR])
            have h1 := hnL_e ▸ ih iL hiL hiLn (exactDAGAncestor_trans (.stepL hu hq (.refl iL hiLn)) ha)
            have h2 := hnR_e ▸ ih iR hiR hiRn (exactDAGAncestor_trans (.stepR hu hq (.refl iR hiRn)) ha)
            intro hx
            rcases (hres.2.2 xPos).mp hx with ⟨hm, _⟩ | ⟨hm, _⟩
            · exact h1 hm
            · exact h2 hm
  have hneg : ∀ a u b, ExactDAGAncestor nodes a u → ExactDAGAncestor nodes u target →
      nodes[a]? = some (.axiomNode (xChainClause (by omega) (by omega) ⟨r + 1, by omega⟩ b)) →
      ∀ hu : u < nodes.length, ⟨xVarIdx r hrx, false⟩ ∈ (nodes[u]'hu).clause := by
    intro a u b hau
    induction hau with
    | refl _ =>
        intro _ hax hu
        simp only [List.getElem?_eq_getElem hu, Option.some.injEq] at hax
        have hcl := congrArg ExactDAGNode.clause hax
        rw [hcl]
        unfold xChainClause aXStepLits
        refine List.mem_append_right _ (List.mem_append_left _ ?_)
        have h1pos : 0 < r + 1 := Nat.succ_pos r
        simp only [h1pos, ↓reduceDIte, List.mem_singleton]
        rfl
    | @stepL iL iR u' piv cl hu' hnd hauL ih =>
        intro hat hax _
        have hs := hv u' hu'
        have hu_e : nodes[u']'hu' = .resolveNode iL iR piv cl :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hu', hnd])
        rw [hu_e] at hs
        obtain ⟨hiL, hiR, nL, nR, hnL, hnR, hres, _⟩ := hs
        have hiLn : iL < nodes.length := Nat.lt_trans hiL hu'
        have hiRn : iR < nodes.length := Nat.lt_trans hiR hu'
        have hnL_e : nodes[iL]'hiLn = nL :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hiLn, hnL])
        have hnR_e : nodes[iR]'hiRn = nR :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hiRn, hnR])
        have hnegL : ⟨xVarIdx r hrx, false⟩ ∈ nL.clause :=
          hnL_e ▸ ih (exactDAGAncestor_trans (.stepL hu' hnd (.refl iL hiLn)) hat) hax hiLn
        have hpos_L : xPos ∉ nL.clause :=
          hnL_e ▸ hno_pos iL hiLn (exactDAGAncestor_trans (.stepL hu' hnd (.refl iL hiLn)) hat)
        dsimp only [xPos] at hpos_L
        have hpiv_ne : piv ≠ xVarIdx r hrx := fun hpiv => by
          have h1 := hres.1; rw [hpiv] at h1; exact hpos_L h1
        have hmem : ⟨xVarIdx r hrx, false⟩ ∈ cl :=
          (hres.2.2 _).mpr (Or.inl ⟨hnegL, fun h => hpiv_ne (congrArg Lit.var h).symm⟩)
        rwa [hu_e]
    | @stepR iL iR u' piv cl hu' hnd hauR ih =>
        intro hat hax _
        have hs := hv u' hu'
        have hu_e : nodes[u']'hu' = .resolveNode iL iR piv cl :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hu', hnd])
        rw [hu_e] at hs
        obtain ⟨hiL, hiR, nL, nR, hnL, hnR, hres, _⟩ := hs
        have hiLn : iL < nodes.length := Nat.lt_trans hiL hu'
        have hiRn : iR < nodes.length := Nat.lt_trans hiR hu'
        have hnL_e : nodes[iL]'hiLn = nL :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hiLn, hnL])
        have hnR_e : nodes[iR]'hiRn = nR :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hiRn, hnR])
        have hnegR : ⟨xVarIdx r hrx, false⟩ ∈ nR.clause :=
          hnR_e ▸ ih (exactDAGAncestor_trans (.stepR hu' hnd (.refl iR hiRn)) hat) hax hiRn
        have hpos_L : xPos ∉ nL.clause :=
          hnL_e ▸ hno_pos iL hiLn (exactDAGAncestor_trans (.stepL hu' hnd (.refl iL hiLn)) hat)
        dsimp only [xPos] at hpos_L
        have hpiv_ne : piv ≠ xVarIdx r hrx := fun hpiv => by
          have h1 := hres.1; rw [hpiv] at h1; exact hpos_L h1
        have hmem : ⟨xVarIdx r hrx, false⟩ ∈ cl :=
          (hres.2.2 _).mpr (Or.inr ⟨hnegR, fun h => hpiv_ne (congrArg Lit.var h).symm⟩)
        rwa [hu_e]
  exact ⟨fun u hu ha => hno_pos u hu ha, fun a u b hau hat hax hu => hneg a u b hau hat hax hu⟩

/-- **`[VLFK23, Lemma 5.4]` on `ChainCNF k 1 n false`:**
Every resolution derivation of a `W`-supported clause that depends on an `X`-axiom uses at least
one `A_{j, b}` axiom ancestor for every `j : Fin k`. -/
theorem lemma_5_4_uses_all_A {k n : Nat} (hk : 2 ≤ k) (hn : 2 ≤ n)
    {nodes : List (ExactDAGNode (chainNumVars k 1 n false))}
    (hv : exactDAGNodesValid (ChainCNF k 1 n (by omega) Nat.one_pos (by omega) false) nodes)
    (hne : nodes ≠ [])
    (hW : isWClauseBool isWVar (nodes.getLast hne).clause = true)
    (hdepX : exactNodeDependsX isWVar nodes (nodes.length - 1) = true) :
    ∀ j : Fin k, ∃ a b, ExactDAGAncestor nodes a (nodes.length - 1) ∧
      nodes[a]? = some (.axiomNode (xChainClause (by omega) (by omega) ⟨j.1, by
        have := j.2; omega⟩ b)) := by
  have hlen_pos : 0 < nodes.length := List.length_pos_of_ne_nil hne
  have hlast_lt : nodes.length - 1 < nodes.length := Nat.sub_lt hlen_pos Nat.one_pos
  have hlast_eq : nodes.getLast hne = nodes[nodes.length - 1]'hlast_lt := List.getLast_eq_getElem hne
  rw [hlast_eq] at hW
  let usesA : Nat → Prop := fun r =>
    ∃ (a : Nat) (b : Bool) (hr : r < k), ExactDAGAncestor nodes a (nodes.length - 1) ∧
      nodes[a]? = some (.axiomNode (xChainClause (by omega) (by omega) ⟨r, by omega⟩ b))
  have h_adj_fwd : ∀ r, r + 1 < k → usesA r → usesA (r + 1) := by
    intro r hr ⟨a, b, _, ha_anc, hax⟩
    by_contra hno
    have hmiss : ∀ a' c, ExactDAGAncestor nodes a' (nodes.length - 1) →
        nodes[a']? = some (.axiomNode c) →
        c ≠ xChainClause (by omega) (by omega) ⟨r + 1, by omega⟩ true ∧
        c ≠ xChainClause (by omega) (by omega) ⟨r + 1, by omega⟩ false := fun a' c ha' hc =>
      ⟨fun heq => hno ⟨a', true, hr, ha', heq ▸ hc⟩,
       fun heq => hno ⟨a', false, hr, ha', heq ▸ hc⟩⟩
    have hspec := (no_neg_x_before_missing hk hn hv r hr (nodes.length - 1) hmiss).2
      a (nodes.length - 1) b ha_anc (.refl _ hlast_lt) hax hlast_lt
    have hwl := (List.all_eq_true.mp hW) _ hspec
    dsimp [isWVar, xVarIdx] at hwl
    have hlt_x : xVarCount k 1 false ≤ r := of_decide_eq_true hwl
    unfold xVarCount at hlt_x; simp at hlt_x; omega
  have h_adj_bwd : ∀ r, r + 1 < k → usesA (r + 1) → usesA r := by
    intro r hr ⟨a, b, _, ha_anc, hax⟩
    by_contra hno
    have hmiss : ∀ a' c, ExactDAGAncestor nodes a' (nodes.length - 1) →
        nodes[a']? = some (.axiomNode c) →
        c ≠ xChainClause (by omega) (by omega) ⟨r, by omega⟩ true ∧
        c ≠ xChainClause (by omega) (by omega) ⟨r, by omega⟩ false := fun a' c ha' hc =>
      ⟨fun heq => hno ⟨a', true, by omega, ha', heq ▸ hc⟩,
       fun heq => hno ⟨a', false, by omega, ha', heq ▸ hc⟩⟩
    have hspec := (no_pos_x_after_missing hk hn hv r hr (nodes.length - 1) hmiss).2
      a (nodes.length - 1) b ha_anc (.refl _ hlast_lt) hax hlast_lt
    have hwl := (List.all_eq_true.mp hW) _ hspec
    dsimp [isWVar, xVarIdx] at hwl
    have hlt_x : xVarCount k 1 false ≤ r := of_decide_eq_true hwl
    unfold xVarCount at hlt_x; simp at hlt_x; omega
  have hstep_fwd : ∀ d r, r + d < k → usesA r → usesA (r + d) := by
    intro d
    induction d with
    | zero => intro r _ h; simpa using h
    | succ d ih =>
        intro r hlt h
        rw [show r + (d + 1) = (r + d) + 1 by omega]
        exact h_adj_fwd (r + d) (by omega) (ih r (by omega) h)
  have hstep_bwd : ∀ d r, d ≤ r → r < k → usesA r → usesA (r - d) := by
    intro d
    induction d with
    | zero => intro r _ _ h; simpa using h
    | succ d ih =>
        intro r hd hr h
        have h1 := ih r (by omega) hr h
        have heq : r - d = (r - (d + 1)) + 1 := by omega
        rw [heq] at h1
        exact h_adj_bwd (r - (d + 1)) (by omega) h1
  obtain ⟨a0, c0, ha0_anc, ha0_ax, hnw0⟩ :=
    (exactNodeDependsX_iff_ancestor isWVar hv (nodes.length - 1) hlast_lt).mp hdepX
  have ha0_le := (exactDAGAncestor_le (fun m hm => by
    have hs := hv m hm
    cases hnd : nodes[m] with
    | axiomNode _ => trivial
    | resolveNode _ _ _ _ => rw [hnd] at hs; exact ⟨hs.1, hs.2.1⟩) ha0_anc).1
  have ha0_lt : a0 < nodes.length := Nat.lt_of_le_of_lt ha0_le hlast_lt
  have ha0_v := hv a0 ha0_lt
  have ha0_e : nodes[a0]'ha0_lt = .axiomNode c0 :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem ha0_lt, ha0_ax])
  rw [ha0_e] at ha0_v
  have hc0_x : c0 ∈ chainXClauses k 1 n (by omega) Nat.one_pos (by omega) false := by
    unfold ChainCNF at ha0_v
    rcases List.mem_append.mp ha0_v.1 with hW0 | hX0
    · exfalso
      have hall := List.all_eq_true.mpr (chainWClauses_all_wVars c0 hW0)
      change isWClauseBool isWVar c0 = true at hall
      rw [hall] at hnw0; cases hnw0
    · exact hX0
  unfold chainXClauses xTailClauses at hc0_x
  simp only [Bool.false_eq_true, ↓reduceDIte, List.append_nil, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false] at hc0_x
  obtain ⟨i0, _, hc0_eq⟩ := hc0_x
  have huses_i0 : usesA i0.1 := by
    have hi0k : i0.1 < k := by have := i0.2; omega
    have hi0_fin : (⟨i0.1, by omega⟩ : Fin (1 * k)) = i0 := Fin.ext rfl
    rcases hc0_eq with rfl | rfl
    · exact ⟨a0, true, hi0k, ha0_anc, by simpa [hi0_fin] using ha0_ax⟩
    · exact ⟨a0, false, hi0k, ha0_anc, by simpa [hi0_fin] using ha0_ax⟩
  intro j
  have huj : usesA j.1 := by
    by_cases hle : i0.1 ≤ j.1
    · have h1 := hstep_fwd (j.1 - i0.1) i0.1 (by omega) huses_i0
      rwa [show i0.1 + (j.1 - i0.1) = j.1 by omega] at h1
    · have h1 := hstep_bwd (i0.1 - j.1) i0.1 (by omega) (by have := i0.2; omega) huses_i0
      rwa [show i0.1 - (i0.1 - j.1) = j.1 by omega] at h1
  obtain ⟨a, b, _, ha, hax⟩ := huj
  exact ⟨a, b, ha, hax⟩


end PNP.MergeResolutionLowerBound
