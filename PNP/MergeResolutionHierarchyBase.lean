/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MergeResolutionCore
import PNP.MergeResolutionDAG
import PNP.MergeResolutionPrune
import PNP.MergeResolutionLowerBound
import PNP.MergeResolutionSeparation
import PNP.MergeResolutionConsequences

/-!
# Generalized Extended-Chain Lower-Bound Engine for Merge Resolution (`Section 6`)

This module provides the shared parameterized `Ω(n^2 log n)` lower-bound engine for the
`Section 6` separating formula variations `F^(1)`, `F^(2)`, and `F^(3)` of Vinyals, Li,
Fleming, Kolokolova, and Ganesh (*SAT 2023*, `https://doi.org/10.4230/LIPIcs.SAT.2023.27`;
preprint `arXiv:2304.09422v1`, `https://doi.org/10.48550/arXiv.2304.09422`):

1. **`ExtSpec` & `ExtChainCNF`:** Uniform representation of `ChainCNF` augmented per block `j < k`
   with `extra` auxiliary `W`-variables and block-local redundant `W`-clauses over indices
   `< extraMinQ` that satisfy dual constant satisfiability and sign-adjusted opposite literals.
2. **`compileBlocksNoW` & Prune Preservation:** Compiles any `InputStructRefutation` whose pure
   `W`-axiom blocks cannot produce novel admissible lemmas into an `ExactGeneralRMADAG` with no
   reused `W`-only derived nodes (`NoWReuse`), preserved under `exactDAGPruneToAncestors`.
3. **Generalized `Lemmas 5.5–5.10` (`theorem_6_ext_lower_bound`):** Combines pure-`Nat`
   `ChoiceVec` restriction (`lemma_5_5_pure_nat_counting_core`), `SubstWPres`-verified pruning
   (`lemma_5_6_pruneWOnly`), interval partitioning (`inPartExt`, `partRunExt`), and block-vertex
   counting on `q ∈ [extraMinQ, n - 2]` to yield `15 * m * (n - 1 - extraMinQ) * ceilLog2 n ≤ 16 * R`.
-/

set_option autoImplicit false

namespace PNP.MergeResolutionHierarchyBase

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
open PNP.MergeResolutionLowerBound
open PNP.MergeResolutionSeparation
open PNP.MergeResolutionConsequences

/-! ## Section 1: `ExtSpec`, Variable Layout, & `ExtChainCNF` -/

/-- Decidable check that a symbolic block clause `(Sum (Fin q) (Fin e) × Bool)` contains no
complementary literal pair. -/
def isNonTautSpec {q e : Nat} (c : List (Sum (Fin q) (Fin e) × Bool)) : Bool :=
  !c.any (fun p => c.any (fun r => decide (r.1 = p.1 && r.2 = !p.2)))

/-- Parameterized specification of extra per-block `W`-clauses for `Section 6` separating formulas. -/
structure ExtSpec (extra extraMinQ : Nat) where
  clauses : List (List (Sum (Fin extraMinQ) (Fin extra) × Bool))
  nonempty : clauses.all (fun c => !c.isEmpty) = true
  nonTaut : clauses.all isNonTautSpec = true
  clausesNodup : clauses.all (fun c => (c.map Prod.fst).Nodup) = true
  trueAssign : Fin extra → Bool
  falseAssign : Fin extra → Bool
  extraDistinct : (List.finRange extra).all (fun e => trueAssign e != falseAssign e) = true
  trueSat : clauses.all (fun c => c.any (fun p =>
    match p.1 with
    | .inl _ => p.2 == true
    | .inr e => p.2 == trueAssign e)) = true
  falseSat : clauses.all (fun c => c.any (fun p =>
    match p.1 with
    | .inl _ => p.2 == false
    | .inr e => p.2 == falseAssign e)) = true
  adjFlip : Fin extra → Bool
  adjPosNeg : clauses.all (fun c =>
    c.any (fun p =>
      (match p.1 with | .inl _ => p.2 | .inr e => if adjFlip e then !p.2 else p.2) == true) &&
    c.any (fun p =>
      (match p.1 with | .inl _ => p.2 | .inr e => if adjFlip e then !p.2 else p.2) == false)) = true

/-- Total variables in `ExtChainCNF`: `xVarCount k m hasTail + k * (n + extra)`. -/
def extNumVars (k m n : Nat) (hasTail : Bool) (extra : Nat) : Nat :=
  xVarCount k m hasTail + k * (n + extra)

/-- Index of the `i`-th `X`-variable in `Fin (extNumVars k m n hasTail extra)`. -/
def xVarExtIdx {k m n : Nat} {hasTail : Bool} {extra : Nat} (i : Nat)
    (hi : i < xVarCount k m hasTail) : Fin (extNumVars k m n hasTail extra) :=
  ⟨i, Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩

/-- Index of `w_{j, q}` in `Fin (extNumVars k m n hasTail extra)`. -/
def wVarExtIdx {k m n : Nat} {hasTail : Bool} {extra : Nat} (j : Fin k) (q : Fin n) :
    Fin (extNumVars k m n hasTail extra) :=
  ⟨xVarCount k m hasTail + j.1 * (n + extra) + q.1, by
    have hjn : j.1 * (n + extra) + (n + extra) ≤ k * (n + extra) := by
      have := Nat.mul_le_mul_right (n + extra) j.2
      rwa [Nat.succ_mul] at this
    unfold extNumVars; omega⟩

/-- Index of extra block variable `e : Fin extra` in block `j : Fin k`. -/
def extraVarExtIdx {k m n : Nat} {hasTail : Bool} {extra : Nat} (j : Fin k) (e : Fin extra) :
    Fin (extNumVars k m n hasTail extra) :=
  ⟨xVarCount k m hasTail + j.1 * (n + extra) + n + e.1, by
    have hjn : j.1 * (n + extra) + (n + extra) ≤ k * (n + extra) := by
      have := Nat.mul_le_mul_right (n + extra) j.2
      rwa [Nat.succ_mul] at this
    unfold extNumVars; omega⟩

/-- Predicate identifying extended `W`-variables (both `w_{j, q}` and per-block `extra` vars). -/
def isWExtVar {k m n : Nat} {hasTail : Bool} {extra : Nat}
    (v : Fin (extNumVars k m n hasTail extra)) : Bool :=
  decide (xVarCount k m hasTail ≤ v.1)

/-- Block `j < k` to which `v` belongs when `isWExtVar v = true`. -/
def wBlockExtOf? (k m n : Nat) (hasTail : Bool) (extra : Nat) (hn : 0 < n)
    (v : Fin (extNumVars k m n hasTail extra)) : Option (Fin k) :=
  if _h : xVarCount k m hasTail ≤ v.1 then
    let off := v.1 - xVarCount k m hasTail
    have hoff : off < k * (n + extra) := by
      have := v.2; unfold extNumVars at this; omega
    some ⟨off / (n + extra), (Nat.div_lt_iff_lt_mul (by omega : 0 < n + extra)).mpr hoff⟩
  else none

/-- Every `wVarExtIdx j q` belongs to block `j`. -/
theorem wBlockExtOf_wVar {k m n extra : Nat} {hasTail : Bool} (hn : 0 < n)
    (j : Fin k) (q : Fin n) :
    wBlockExtOf? k m n hasTail extra hn (wVarExtIdx j q) = some j := by
  unfold wBlockExtOf? wVarExtIdx
  have hge : xVarCount k m hasTail ≤ xVarCount k m hasTail + j.1 * (n + extra) + q.1 := by omega
  simp only [hge, ↓reduceDIte, Option.some.injEq, Fin.ext_iff]
  change (xVarCount k m hasTail + j.1 * (n + extra) + q.1 - xVarCount k m hasTail) /
    (n + extra) = j.1
  have h1 : xVarCount k m hasTail + j.1 * (n + extra) + q.1 - xVarCount k m hasTail =
      q.1 + j.1 * (n + extra) := by omega
  rw [h1, Nat.add_mul_div_right _ _ (by omega : 0 < n + extra),
    Nat.div_eq_of_lt (by omega : q.1 < n + extra), Nat.zero_add]

/-- Every `extraVarExtIdx j e` belongs to block `j`. -/
theorem wBlockExtOf_extraVar {k m n extra : Nat} {hasTail : Bool} (hn : 0 < n)
    (j : Fin k) (e : Fin extra) :
    wBlockExtOf? k m n hasTail extra hn (extraVarExtIdx j e) = some j := by
  unfold wBlockExtOf? extraVarExtIdx
  have hge : xVarCount k m hasTail ≤
      xVarCount k m hasTail + j.1 * (n + extra) + n + e.1 := by omega
  simp only [hge, ↓reduceDIte, Option.some.injEq, Fin.ext_iff]
  change (xVarCount k m hasTail + j.1 * (n + extra) + n + e.1 - xVarCount k m hasTail) /
    (n + extra) = j.1
  have h1 : xVarCount k m hasTail + j.1 * (n + extra) + n + e.1 - xVarCount k m hasTail =
      (n + e.1) + j.1 * (n + extra) := by omega
  rw [h1, Nat.add_mul_div_right _ _ (by omega : 0 < n + extra),
    Nat.div_eq_of_lt (by omega : n + e.1 < n + extra), Nat.zero_add]

/-- Every `xVarExtIdx` has `wBlockExtOf? = none`. -/
theorem wBlockExtOf_xVar {k m n extra : Nat} {hasTail : Bool} (hn : 0 < n)
    (i : Nat) (hi : i < xVarCount k m hasTail) :
    wBlockExtOf? k m n hasTail extra hn (xVarExtIdx i hi) = none := by
  unfold wBlockExtOf? xVarExtIdx
  simp only [Nat.not_le_of_lt hi, ↓reduceDIte]

private theorem wVarExtIdx_inj {k m n extra : Nat} {hasTail : Bool}
    {j₁ j₂ : Fin k} {q₁ q₂ : Fin n}
    (h : @wVarExtIdx k m n hasTail extra j₁ q₁ = wVarExtIdx j₂ q₂) : j₁ = j₂ ∧ q₁ = q₂ := by
  have hv := congrArg Fin.val h
  dsimp only [wVarExtIdx] at hv
  have hmod : j₁.1 * (n + extra) + q₁.1 = j₂.1 * (n + extra) + q₂.1 := by omega
  have hpos : 0 < n + extra := by omega
  have h1 := congrArg (· / (n + extra)) hmod
  have h2 := congrArg (· % (n + extra)) hmod
  rw [Nat.add_comm (j₁.1 * _) q₁.1, Nat.add_mul_div_right _ _ hpos,
    Nat.div_eq_of_lt (by omega), Nat.add_comm (j₂.1 * _) q₂.1,
    Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega),
    Nat.zero_add, Nat.zero_add] at h1
  rw [Nat.add_comm (j₁.1 * _) q₁.1, Nat.add_comm (j₂.1 * _) q₂.1,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at h2
  exact ⟨Fin.ext h1, Fin.ext h2⟩

private theorem extraVarExtIdx_inj {k m n extra : Nat} {hasTail : Bool}
    {j₁ j₂ : Fin k} {e₁ e₂ : Fin extra}
    (h : @extraVarExtIdx k m n hasTail extra j₁ e₁ = extraVarExtIdx j₂ e₂) :
    j₁ = j₂ ∧ e₁ = e₂ := by
  have hv := congrArg Fin.val h
  dsimp only [extraVarExtIdx] at hv
  have hmod : j₁.1 * (n + extra) + (n + e₁.1) = j₂.1 * (n + extra) + (n + e₂.1) := by omega
  have hpos : 0 < n + extra := by omega
  have h1 := congrArg (· / (n + extra)) hmod
  have h2 := congrArg (· % (n + extra)) hmod
  rw [Nat.add_comm (j₁.1 * _) _, Nat.add_mul_div_right _ _ hpos,
    Nat.div_eq_of_lt (by omega), Nat.add_comm (j₂.1 * _) _,
    Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega),
    Nat.zero_add, Nat.zero_add] at h1
  rw [Nat.add_comm (j₁.1 * _) _, Nat.add_comm (j₂.1 * _) _,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at h2
  exact ⟨Fin.ext h1, Fin.ext (by omega)⟩

private theorem wVarExtIdx_ne_extraVarExtIdx {k m n extra : Nat} {hasTail : Bool}
    (j₁ j₂ : Fin k) (q : Fin n) (e : Fin extra) :
    @wVarExtIdx k m n hasTail extra j₁ q ≠ extraVarExtIdx j₂ e := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [wVarExtIdx, extraVarExtIdx] at hv
  have hmod : j₁.1 * (n + extra) + q.1 = j₂.1 * (n + extra) + (n + e.1) := by omega
  have hpos : 0 < n + extra := by omega
  have h2 := congrArg (· % (n + extra)) hmod
  rw [Nat.add_comm (j₁.1 * _) _, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
    Nat.add_comm (j₂.1 * _) _, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at h2
  omega

private theorem xVarExtIdx_ne_wVar {k m n extra : Nat} {hasTail : Bool} {i : Nat}
    (hi : i < xVarCount k m hasTail) (j : Fin k) (q : Fin n) :
    @xVarExtIdx k m n hasTail extra i hi ≠ wVarExtIdx j q := by
  intro h; have hv := congrArg Fin.val h; dsimp only [xVarExtIdx, wVarExtIdx] at hv; omega

private theorem xVarExtIdx_ne_extraVar {k m n extra : Nat} {hasTail : Bool} {i : Nat}
    (hi : i < xVarCount k m hasTail) (j : Fin k) (e : Fin extra) :
    @xVarExtIdx k m n hasTail extra i hi ≠ extraVarExtIdx j e := by
  intro h; have hv := congrArg Fin.val h; dsimp only [xVarExtIdx, extraVarExtIdx] at hv; omega

/-- Equality clause `B_{j, q, b}` in `ExtChainCNF`. -/
def wEqClauseExt {k m n extra : Nat} {hasTail : Bool} (j : Fin k) (q : Nat)
    (hq : q + 1 < n) (b : Bool) : Clause (extNumVars k m n hasTail extra) :=
  [⟨wVarExtIdx j ⟨q, by omega⟩, b⟩, ⟨wVarExtIdx j ⟨q + 1, hq⟩, !b⟩]

/-- All `W`-equality clauses `B_{j, q, b}` in `ExtChainCNF`. -/
def chainWClausesExt (k m n : Nat) (hasTail : Bool) (extra : Nat) :
    CNF (extNumVars k m n hasTail extra) :=
  (List.finRange k).flatMap fun j =>
    (List.finRange (n - 1)).flatMap fun q =>
      [wEqClauseExt j q.1 (Nat.add_lt_of_lt_sub q.2) true,
        wEqClauseExt j q.1 (Nat.add_lt_of_lt_sub q.2) false]

/-- Guard literals `(w_{j, 0}^(!b) ∨ w_{j, n - 1}^(!b))` in `ExtChainCNF`. -/
def aGuardLitsExt {k m n extra : Nat} {hasTail : Bool} (hn : 0 < n) (j : Fin k) (b : Bool) :
    Clause (extNumVars k m n hasTail extra) :=
  [⟨wVarExtIdx j ⟨0, hn⟩, !b⟩, ⟨wVarExtIdx j ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, !b⟩]

/-- `X`-implication literals for step `i : Fin (m * k)` in `ExtChainCNF`. -/
def aXStepLitsExt (k m n : Nat) (hasTail : Bool) (extra : Nat) (i : Fin (m * k)) :
    Clause (extNumVars k m n hasTail extra) :=
  let prevL := if hp : 0 < i.1 then
    [⟨xVarExtIdx (i.1 - 1) (by
      have hi := i.2; unfold xVarCount; cases hasTail <;> simp <;> omega), false⟩]
    else []
  let nextL := if hn : i.1 < xVarCount k m hasTail then [⟨xVarExtIdx i.1 hn, true⟩] else []
  prevL ++ nextL

/-- Clause `A_{i, b}` in `ExtChainCNF`. -/
def xChainClauseExt {k m n extra : Nat} {hasTail : Bool} (hk : 0 < k) (hn : 0 < n)
    (i : Fin (m * k)) (b : Bool) : Clause (extNumVars k m n hasTail extra) :=
  aGuardLitsExt hn ⟨i.1 % k, Nat.mod_lt _ hk⟩ b ++ aXStepLitsExt k m n hasTail extra i

/-- Optional trailing unit clause `[¬x_{mk-1}]` when `hasTail = true`. -/
def xTailClausesExt (k m n : Nat) (hk : 0 < k) (hm : 0 < m) (hasTail : Bool) (extra : Nat) :
    CNF (extNumVars k m n hasTail extra) :=
  if h : hasTail then
    [[⟨xVarExtIdx (m * k - 1) (by
      have hmk : 0 < m * k := Nat.mul_pos hm hk
      unfold xVarCount; simp [h]; omega), false⟩]]
  else []

/-- All `X`-clauses of `ExtChainCNF`. -/
def chainXClausesExt (k m n : Nat) (hk : 0 < k) (hm : 0 < m) (hn : 0 < n)
    (hasTail : Bool) (extra : Nat) : CNF (extNumVars k m n hasTail extra) :=
  (List.finRange (m * k)).flatMap (fun i =>
    [xChainClauseExt hk hn i true, xChainClauseExt hk hn i false]) ++
  xTailClausesExt k m n hk hm hasTail extra

/-- Instantiate one symbolic literal of `ExtSpec` at block `j : Fin k`. -/
def instExtLit {k m n extra extraMinQ : Nat} {hasTail : Bool} (hnq : extraMinQ ≤ n)
    (j : Fin k) (p : Sum (Fin extraMinQ) (Fin extra) × Bool) :
    Lit (extNumVars k m n hasTail extra) :=
  match p.1 with
  | .inl q => ⟨wVarExtIdx j ⟨q.1, Nat.lt_of_lt_of_le q.2 hnq⟩, p.2⟩
  | .inr e => ⟨extraVarExtIdx j e, p.2⟩

/-- Extra `W`-clauses for block `j : Fin k` instantiated from `spec : ExtSpec`. -/
def extraBlockClauses {extra extraMinQ : Nat} (spec : ExtSpec extra extraMinQ)
    (k m n : Nat) (hasTail : Bool) (hnq : extraMinQ ≤ n) (j : Fin k) :
    CNF (extNumVars k m n hasTail extra) :=
  spec.clauses.map (List.map (instExtLit hnq j))

/-- All extra `W`-clauses across all blocks `j < k`. -/
def allExtraWClauses {extra extraMinQ : Nat} (spec : ExtSpec extra extraMinQ)
    (k m n : Nat) (hasTail : Bool) (hnq : extraMinQ ≤ n) :
    CNF (extNumVars k m n hasTail extra) :=
  (List.finRange k).flatMap (extraBlockClauses spec k m n hasTail hnq)

/-- Extended chain CNF `ExtChainCNF spec k m n hasTail`: `chainWClausesExt` + `allExtraWClauses` +
`chainXClausesExt`. -/
def ExtChainCNF {extra extraMinQ : Nat} (spec : ExtSpec extra extraMinQ)
    (k m n : Nat) (hk : 0 < k) (hm : 0 < m) (hn : 0 < n) (hnq : extraMinQ ≤ n)
    (hasTail : Bool) : CNF (extNumVars k m n hasTail extra) :=
  chainWClausesExt k m n hasTail extra ++
    allExtraWClauses spec k m n hasTail hnq ++
    chainXClausesExt k m n hk hm hn hasTail extra

private theorem instExtLit_var_inj {k m n extra extraMinQ : Nat} {hasTail : Bool}
    (hnq : extraMinQ ≤ n) (j : Fin k)
    {a b : Sum (Fin extraMinQ) (Fin extra)}
    (h : (instExtLit (k := k) (m := m) (n := n) (hasTail := hasTail) hnq j (a, true)).var =
         (instExtLit (k := k) (m := m) (n := n) (hasTail := hasTail) hnq j (b, true)).var) :
    a = b := by
  cases a with
  | inl qa =>
      cases b with
      | inl qb =>
          dsimp [instExtLit] at h
          have hv : qa.1 = qb.1 := @congrArg (Fin n) Nat _ _ Fin.val (wVarExtIdx_inj h).2
          exact congrArg Sum.inl (Fin.ext hv)
      | inr eb => exact absurd h (wVarExtIdx_ne_extraVarExtIdx j j _ eb)
  | inr ea =>
      cases b with
      | inl qb => exact absurd h.symm (wVarExtIdx_ne_extraVarExtIdx j j _ ea)
      | inr eb =>
          dsimp [instExtLit] at h
          exact congrArg Sum.inr (extraVarExtIdx_inj h).2

/-- Exact clause count of `ExtChainCNF`: `2 * k * (n - 1) + k * spec.clauses.length + 2 * m * k + tail`. -/
theorem extChainCNF_length {extra extraMinQ : Nat} (spec : ExtSpec extra extraMinQ)
    (k m n : Nat) (hk : 0 < k) (hm : 0 < m) (hn : 0 < n) (hnq : extraMinQ ≤ n)
    (hasTail : Bool) :
    (ExtChainCNF spec k m n hk hm hn hnq hasTail).length =
      2 * k * (n - 1) + k * spec.clauses.length + 2 * m * k + if hasTail then 1 else 0 := by
  unfold ExtChainCNF chainWClausesExt allExtraWClauses extraBlockClauses
    chainXClausesExt xTailClausesExt
  simp only [List.length_append]
  have hflat : ∀ {N : Nat} (M : Nat) (xs : List (Fin N)) {α : Type}
      (f : Fin N → List α), (∀ x, (f x).length = M) → (xs.flatMap f).length = xs.length * M := by
    intro N M xs α f hf
    induction xs with
    | nil => simp
    | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, hf x, ih,
          Nat.succ_mul]
        omega
  have hw := hflat (2 * (n - 1)) (List.finRange k) (fun j =>
    (List.finRange (n - 1)).flatMap fun q =>
      [@wEqClauseExt k m n extra hasTail j q.1 (Nat.add_lt_of_lt_sub q.2) true,
        @wEqClauseExt k m n extra hasTail j q.1 (Nat.add_lt_of_lt_sub q.2) false]) (fun j => by
    rw [hflat 2 (List.finRange (n - 1)) _ (fun _ => rfl), List.length_finRange, Nat.mul_comm])
  rw [List.length_finRange] at hw
  have hw2 : k * (2 * (n - 1)) = 2 * k * (n - 1) := by
    rw [Nat.mul_left_comm, Nat.mul_assoc]
  rw [hw2] at hw
  have he := hflat spec.clauses.length (List.finRange k)
    (fun j => spec.clauses.map (List.map (instExtLit (k := k) (m := m) (n := n)
      (hasTail := hasTail) hnq j)))
    (fun _ => List.length_map _)
  rw [List.length_finRange] at he
  have hx := hflat 2 (List.finRange (m * k))
    (fun i => [@xChainClauseExt k m n extra hasTail hk hn i true,
      @xChainClauseExt k m n extra hasTail hk hn i false]) (fun _ => rfl)
  rw [List.length_finRange] at hx
  have hx2 : (m * k) * 2 = 2 * m * k := by rw [Nat.mul_comm, ← Nat.mul_assoc]
  rw [hx2] at hx
  rw [hw, he, hx]
  cases hasTail with
  | false => simp
  | true => simp; omega

/-- Every clause in `ExtChainCNF spec` (with `2 ≤ n` and `extraMinQ ≤ n`) is `IsNonTaut`. -/
theorem extChainCNF_isNonTaut {extra extraMinQ : Nat} (spec : ExtSpec extra extraMinQ)
    (k m n : Nat) (hk : 0 < k) (hm : 0 < m) (hn : 2 ≤ n) (hnq : extraMinQ ≤ n)
    (hasTail : Bool) {c : Clause (extNumVars k m n hasTail extra)}
    (hc : c ∈ ExtChainCNF spec k m n hk hm (by omega) hnq hasTail) : IsNonTaut c := by
  unfold ExtChainCNF at hc
  rcases List.mem_append.mp hc with hWE | hX
  · rcases List.mem_append.mp hWE with hW | hE
    · unfold chainWClausesExt at hW
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
        List.not_mem_nil, or_false] at hW
      obtain ⟨j, q, rfl | rfl⟩ := hW <;>
      · intro ⟨lt, h1, h2⟩
        simp only [wEqClauseExt, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
        · cases congrArg Lit.sign h2
        · have hv := (wVarExtIdx_inj (congrArg Lit.var h2)).2
          have hqv := congrArg Fin.val hv; dsimp at hqv; omega
        · have hv := (wVarExtIdx_inj (congrArg Lit.var h2)).2
          have hqv := congrArg Fin.val hv; dsimp at hqv; omega
        · cases congrArg Lit.sign h2
    · unfold allExtraWClauses extraBlockClauses at hE
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hE
      obtain ⟨j, c0, hc0_m, rfl⟩ := hE
      have hnt0 := List.all_eq_true.mp spec.nonTaut c0 hc0_m
      unfold isNonTautSpec at hnt0
      rw [Bool.not_eq_true', List.any_eq_false] at hnt0
      intro ⟨lt, h1, h2⟩
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h1
      obtain ⟨r, hr, hre⟩ := List.mem_map.mp h2
      rcases p with ⟨p1, p2⟩
      rcases r with ⟨r1, r2⟩
      have heq_pr : instExtLit (k := k) (m := m) (n := n) (hasTail := hasTail) hnq j (r1, r2) =
          litNeg (instExtLit (k := k) (m := m) (n := n) (hasTail := hasTail) hnq j (p1, p2)) :=
        hre.trans (congrArg litNeg hpe.symm)
      have hvar_eq : (instExtLit (k := k) (m := m) (n := n) (hasTail := hasTail)
          hnq j (r1, true)).var =
          (instExtLit (k := k) (m := m) (n := n) (hasTail := hasTail) hnq j (p1, true)).var := by
        have hv := congrArg Lit.var heq_pr
        cases r1 <;> cases p1 <;> exact hv
      have h1eq := instExtLit_var_inj hnq j hvar_eq
      have hsg : r2 = !p2 := by
        have hs := congrArg Lit.sign heq_pr
        cases r1 <;> cases p1 <;> exact hs
      have hfalse' := List.any_eq_false.mp (Bool.eq_false_iff.mpr (hnt0 (p1, p2) hp)) (r1, r2) hr
      subst h1eq hsg
      simp at hfalse'
  · have hxNonTaut : ∀ (i : Fin (m * k)) (b : Bool),
        IsNonTaut (@xChainClauseExt k m n extra hasTail hk (by omega) i b) := by
      intro i b ⟨lt, h1, h2⟩
      have hpart : ∀ lt0 ∈ @xChainClauseExt k m n extra hasTail hk (by omega) i b,
          (lt0 = ⟨wVarExtIdx ⟨i.1 % k, Nat.mod_lt _ hk⟩ ⟨0, by omega⟩, !b⟩ ∨
           lt0 = ⟨wVarExtIdx ⟨i.1 % k, Nat.mod_lt _ hk⟩ ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩, !b⟩) ∨
          (lt0.var.1 < xVarCount k m hasTail ∧
            ((0 < i.1 ∧ lt0.var.1 = i.1 - 1 ∧ lt0.sign = false) ∨
             (lt0.var.1 = i.1 ∧ lt0.sign = true))) := by
        intro lt0 hm
        simp only [xChainClauseExt, aGuardLitsExt, aXStepLitsExt, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with (rfl | rfl) | (hL | hR)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · by_cases hp : 0 < i.1
          · simp only [hp, ↓reduceDIte, List.mem_singleton] at hL; rw [hL]
            refine Or.inr ⟨?_, Or.inl ⟨hp, rfl, rfl⟩⟩
            dsimp [xVarExtIdx]; have hi := i.2; unfold xVarCount; cases hasTail <;> simp <;> omega
          · simp only [hp, ↓reduceDIte, List.not_mem_nil] at hL
        · by_cases hn0 : i.1 < xVarCount k m hasTail
          · simp only [hn0, ↓reduceDIte, List.mem_singleton] at hR; rw [hR]
            exact Or.inr ⟨by dsimp [xVarExtIdx]; exact hn0, Or.inr ⟨rfl, rfl⟩⟩
          · simp only [hn0, ↓reduceDIte, List.not_mem_nil] at hR
      rcases hpart lt h1 with (h1e | h1e) | ⟨hx1, hor1⟩ <;>
        rcases hpart (litNeg lt) h2 with (h2e | h2e) | ⟨hx2, hor2⟩
      · have hs := congrArg Lit.sign h2e; dsimp only [litNeg] at hs
        rw [h1e] at hs; cases hb : b <;> rw [hb] at hs <;> cases hs
      · have hv : (wVarExtIdx (k := k) (m := m) (n := n) (hasTail := hasTail) (extra := extra)
            ⟨i.1 % k, Nat.mod_lt _ hk⟩ ⟨0, by omega⟩).1 =
            (wVarExtIdx (k := k) (m := m) (n := n) (hasTail := hasTail) (extra := extra)
            ⟨i.1 % k, Nat.mod_lt _ hk⟩ ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩).1 := by
          simpa [h1e, litNeg] using congrArg (fun x : Lit _ => x.var.1) h2e
        dsimp [wVarExtIdx] at hv; omega
      · have hge : xVarCount k m hasTail ≤ (litNeg lt).var.1 := by
          dsimp [litNeg]; rw [h1e]; dsimp [wVarExtIdx]; omega
        omega
      · have hv : (wVarExtIdx (k := k) (m := m) (n := n) (hasTail := hasTail) (extra := extra)
            ⟨i.1 % k, Nat.mod_lt _ hk⟩ ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩).1 =
            (wVarExtIdx (k := k) (m := m) (n := n) (hasTail := hasTail) (extra := extra)
            ⟨i.1 % k, Nat.mod_lt _ hk⟩ ⟨0, by omega⟩).1 := by
          simpa [h1e, litNeg] using congrArg (fun x : Lit _ => x.var.1) h2e
        dsimp [wVarExtIdx] at hv; omega
      · have hs := congrArg Lit.sign h2e; dsimp only [litNeg] at hs
        rw [h1e] at hs; cases hb : b <;> rw [hb] at hs <;> cases hs
      · have hge : xVarCount k m hasTail ≤ (litNeg lt).var.1 := by
          dsimp [litNeg]; rw [h1e]; dsimp [wVarExtIdx]; omega
        omega
      · have hge : xVarCount k m hasTail ≤ (litNeg lt).var.1 := by
          rw [h2e]; dsimp [wVarExtIdx]; omega
        change xVarCount k m hasTail ≤ lt.var.1 at hge; omega
      · have hge : xVarCount k m hasTail ≤ (litNeg lt).var.1 := by
          rw [h2e]; dsimp [wVarExtIdx]; omega
        change xVarCount k m hasTail ≤ lt.var.1 at hge; omega
      · rcases hor1 with ⟨hp1, hv1, hs1⟩ | ⟨hv1, hs1⟩ <;>
          rcases hor2 with ⟨hp2, hv2, hs2⟩ | ⟨hv2, hs2⟩
        · have hns : (litNeg lt).sign = !lt.sign := rfl
          rw [hs1, hs2] at hns; cases hns
        · have hv : (litNeg lt).var.1 = lt.var.1 := rfl
          omega
        · have hv : (litNeg lt).var.1 = lt.var.1 := rfl
          omega
        · have hns : (litNeg lt).sign = !lt.sign := rfl
          rw [hs1, hs2] at hns; cases hns
    unfold chainXClausesExt xTailClausesExt at hX
    rcases List.mem_append.mp hX with hXi | hXt
    · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
        List.not_mem_nil, or_false] at hXi
      obtain ⟨i, rfl | rfl⟩ := hXi
      · exact hxNonTaut i true
      · exact hxNonTaut i false
    · split_ifs at hXt with ht
      · rw [List.mem_singleton] at hXt; subst hXt
        intro ⟨lt, h1, h2⟩
        rw [List.mem_singleton] at h1 h2; subst h1; cases congrArg Lit.sign h2
      · cases hXt

/-- Constant block assignment `b : Bool` for block `j : Fin k` using `spec.trueAssign` or
`spec.falseAssign`. -/
def blockConstVal {extra extraMinQ : Nat} (spec : ExtSpec extra extraMinQ) (n k m : Nat)
    (hasTail : Bool) (b : Fin k → Bool) :
    Fin (extNumVars k m n hasTail extra) → Bool := fun v =>
  if _hv : xVarCount k m hasTail ≤ v.1 then
    let off := v.1 - xVarCount k m hasTail
    let j := off / (n + extra)
    let r := off % (n + extra)
    let bj := if hj : j < k then b ⟨j, hj⟩ else false
    if r < n then bj
    else
      let e := r - n
      if he : e < extra then
        if bj then spec.trueAssign ⟨e, he⟩ else spec.falseAssign ⟨e, he⟩
      else false
  else false

private theorem blockConstVal_wVar {extra extraMinQ : Nat} (spec : ExtSpec extra extraMinQ)
    {k m n : Nat} {hasTail : Bool} (b : Fin k → Bool) (j : Fin k) (q : Fin n) :
    blockConstVal spec n k m hasTail b (wVarExtIdx j q) = b j := by
  unfold blockConstVal wVarExtIdx
  have hge : xVarCount k m hasTail ≤ xVarCount k m hasTail + j.1 * (n + extra) + q.1 := by omega
  have hoff : xVarCount k m hasTail + j.1 * (n + extra) + q.1 - xVarCount k m hasTail =
      q.1 + j.1 * (n + extra) := by omega
  have hpos : 0 < n + extra := by omega
  have hdiv : (q.1 + j.1 * (n + extra)) / (n + extra) = j.1 := by
    rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hmod : (q.1 + j.1 * (n + extra)) % (n + extra) = q.1 := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  simp only [hge, ↓reduceDIte, hoff, hdiv, hmod, j.2, q.2, ↓reduceIte]

private theorem blockConstVal_extraVar {extra extraMinQ : Nat} (spec : ExtSpec extra extraMinQ)
    {k m n : Nat} {hasTail : Bool} (b : Fin k → Bool) (j : Fin k) (e : Fin extra) :
    blockConstVal spec n k m hasTail b (extraVarExtIdx j e) =
      if b j then spec.trueAssign e else spec.falseAssign e := by
  unfold blockConstVal extraVarExtIdx
  have hge : xVarCount k m hasTail ≤
      xVarCount k m hasTail + j.1 * (n + extra) + n + e.1 := by omega
  have hoff : xVarCount k m hasTail + j.1 * (n + extra) + n + e.1 - xVarCount k m hasTail =
      (n + e.1) + j.1 * (n + extra) := by omega
  have hpos : 0 < n + extra := by omega
  have hdiv : ((n + e.1) + j.1 * (n + extra)) / (n + extra) = j.1 := by
    rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hmod : ((n + e.1) + j.1 * (n + extra)) % (n + extra) = n + e.1 := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hnle : ¬ n + e.1 < n := by omega
  simp only [hge, ↓reduceDIte, hoff, hdiv, hmod, j.2, hnle, ↓reduceIte,
    show n + e.1 - n = e.1 by omega, e.2]

private theorem xChainClauseExt_has_xVar {k m n extra : Nat} (hk : 0 < k) (hm : 0 < m) (hn : 0 < n)
    (hasTail : Bool) (hk2 : 2 ≤ m * k ∨ hasTail = true) (i : Fin (m * k)) (b : Bool) :
    isWClauseBool (isWExtVar (k := k) (m := m) (n := n) (hasTail := hasTail) (extra := extra))
      (xChainClauseExt hk hn i b) = false := by
  have hx_nonempty : ∃ lt ∈ aXStepLitsExt k m n hasTail extra i, isWExtVar lt.var = false := by
    by_cases h0 : 0 < i.1
    · have hi_b : i.1 - 1 < xVarCount k m hasTail := by
        have hi := i.2; unfold xVarCount; cases hasTail <;> simp <;> omega
      refine ⟨⟨xVarExtIdx (i.1 - 1) hi_b, false⟩, List.mem_append_left _ ?_, ?_⟩
      · simp only [h0, ↓reduceDIte, List.mem_singleton]
      · dsimp [isWExtVar, xVarExtIdx]; exact decide_eq_false (by omega)
    · have hi0 : i.1 = 0 := by omega
      have hlt_x : 0 < xVarCount k m hasTail := by
        unfold xVarCount; rcases hk2 with h2 | ht
        · cases hasTail <;> simp <;> omega
        · rw [ht]; simp only [↓reduceIte]; exact Nat.mul_pos hm hk
      refine ⟨⟨xVarExtIdx i.1 (by omega), true⟩, List.mem_append_right _ ?_, ?_⟩
      · simp only [hi0, hlt_x, ↓reduceDIte, List.mem_singleton]
      · dsimp [isWExtVar, xVarExtIdx]; exact decide_eq_false (by omega)
  obtain ⟨lt, hlt_m, hlt_f⟩ := hx_nonempty
  unfold isWClauseBool
  exact Bool.eq_false_iff.mpr fun hall => by
    have hlt := (List.all_eq_true.mp hall) lt (List.mem_append_right _ hlt_m)
    rw [hlt_f] at hlt; cases hlt

/-- Every `W`-only axiom of `ExtChainCNF` lies in a single block `j` and is satisfied by
`blockConstVal spec n b` for every `b : Fin k → Bool`. -/
theorem extChainCNF_wAxiom_singleBlock_sat {extra extraMinQ : Nat} (spec : ExtSpec extra extraMinQ)
    {k m n : Nat} (hk : 0 < k) (hm : 0 < m) (hn : 0 < n) (hnq : extraMinQ ≤ n)
    (hasTail : Bool) (hk2 : 2 ≤ m * k ∨ hasTail = true)
    {c : Clause (extNumVars k m n hasTail extra)}
    (hc : c ∈ ExtChainCNF spec k m n hk hm hn hnq hasTail) (hw : isWClauseBool isWExtVar c = true) :
    (∃ j : Fin k, ∀ lt ∈ c, wBlockExtOf? k m n hasTail extra hn lt.var = some j) ∧
    (∀ b : Fin k → Bool, Clause.eval c (blockConstVal spec n k m hasTail b) = true) := by
  unfold ExtChainCNF at hc
  rcases List.mem_append.mp hc with hWE | hX
  · rcases List.mem_append.mp hWE with hW | hE
    · unfold chainWClausesExt at hW
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
        List.not_mem_nil, or_false] at hW
      obtain ⟨j, q, rfl | rfl⟩ := hW
      · refine ⟨⟨j, fun lt hlt => ?_⟩, fun b => ?_⟩
        · simp only [wEqClauseExt, List.mem_cons, List.not_mem_nil, or_false] at hlt
          rcases hlt with rfl | rfl <;> exact wBlockExtOf_wVar hn j _
        · rw [Clause.eval_eq_true_iff]
          cases hbj : b j
          · refine ⟨⟨wVarExtIdx j ⟨q.1 + 1, _⟩, false⟩,
              List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
            dsimp [Lit.eval]; rw [blockConstVal_wVar, hbj]; rfl
          · refine ⟨⟨wVarExtIdx j ⟨q.1, _⟩, true⟩, List.mem_cons_self, ?_⟩
            dsimp [Lit.eval]; rw [blockConstVal_wVar, hbj]; rfl
      · refine ⟨⟨j, fun lt hlt => ?_⟩, fun b => ?_⟩
        · simp only [wEqClauseExt, List.mem_cons, List.not_mem_nil, or_false] at hlt
          rcases hlt with rfl | rfl <;> exact wBlockExtOf_wVar hn j _
        · rw [Clause.eval_eq_true_iff]
          cases hbj : b j
          · refine ⟨⟨wVarExtIdx j ⟨q.1, _⟩, false⟩, List.mem_cons_self, ?_⟩
            dsimp [Lit.eval]; rw [blockConstVal_wVar, hbj]; rfl
          · refine ⟨⟨wVarExtIdx j ⟨q.1 + 1, _⟩, true⟩,
              List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
            dsimp [Lit.eval]; rw [blockConstVal_wVar, hbj]; rfl
    · unfold allExtraWClauses extraBlockClauses at hE
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hE
      obtain ⟨j, c0, hc0_m, rfl⟩ := hE
      refine ⟨⟨j, fun lt hlt => ?_⟩, fun b => ?_⟩
      · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hlt
        rcases p with ⟨p1, p2⟩
        cases p1 with
        | inl q => exact wBlockExtOf_wVar hn j _
        | inr e => exact wBlockExtOf_extraVar hn j e
      · rw [Clause.eval_eq_true_iff]
        cases hbj : b j
        · have hfs := List.all_eq_true.mp spec.falseSat c0 hc0_m
          rw [List.any_eq_true] at hfs
          obtain ⟨p, hp_m, hp_s⟩ := hfs
          refine ⟨instExtLit hnq j p, List.mem_map.mpr ⟨p, hp_m, rfl⟩, ?_⟩
          cases hp1 : p.1 with
          | inl q =>
              simp only [hp1, beq_iff_eq] at hp_s
              dsimp [Lit.eval, instExtLit]; rw [hp1, blockConstVal_wVar, hbj, hp_s]; rfl
          | inr e =>
              simp only [hp1, beq_iff_eq] at hp_s
              dsimp [Lit.eval, instExtLit]; rw [hp1, blockConstVal_extraVar, hbj]; simp [hp_s]
        · have hts := List.all_eq_true.mp spec.trueSat c0 hc0_m
          rw [List.any_eq_true] at hts
          obtain ⟨p, hp_m, hp_s⟩ := hts
          refine ⟨instExtLit hnq j p, List.mem_map.mpr ⟨p, hp_m, rfl⟩, ?_⟩
          cases hp1 : p.1 with
          | inl q =>
              simp only [hp1, beq_iff_eq] at hp_s
              dsimp [Lit.eval, instExtLit]; rw [hp1, blockConstVal_wVar, hbj, hp_s]; rfl
          | inr e =>
              simp only [hp1, beq_iff_eq] at hp_s
              dsimp [Lit.eval, instExtLit]; rw [hp1, blockConstVal_extraVar, hbj]; simp [hp_s]
  · exfalso
    unfold chainXClausesExt xTailClausesExt at hX
    rcases List.mem_append.mp hX with hXi | hXt
    · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
        List.not_mem_nil, or_false] at hXi
      obtain ⟨i, rfl | rfl⟩ := hXi
      · have hf := xChainClauseExt_has_xVar (extra := extra) hk hm hn hasTail hk2 i true
        rw [hf] at hw; cases hw
      · have hf := xChainClauseExt_has_xVar (extra := extra) hk hm hn hasTail hk2 i false
        rw [hf] at hw; cases hw
    · split_ifs at hXt with ht
      · rw [List.mem_singleton] at hXt; subst hXt
        have hxb : m * k - 1 < xVarCount k m hasTail := by
          have := Nat.mul_pos hm hk; unfold xVarCount; rw [ht]; simp only [↓reduceIte]; omega
        have hcl_f : isWClauseBool (isWExtVar (k := k) (m := m) (n := n)
            (hasTail := hasTail) (extra := extra)) [⟨xVarExtIdx (m * k - 1) hxb, false⟩] =
            false := by
          simp only [isWClauseBool, List.all_cons, List.all_nil, Bool.and_true,
            isWExtVar, xVarExtIdx]
          exact decide_eq_false (by omega)
        rw [hcl_f] at hw; cases hw
      · cases hXt

private theorem hb_exactResolve_eval {N : Nat} {c₁ c₂ c : Clause N} {v : Fin N}
    (hres : IsExactResolve c₁ c₂ v c) (a : Fin N → Bool)
    (h1 : Clause.eval c₁ a = true) (h2 : Clause.eval c₂ a = true) :
    Clause.eval c a = true := by
  rw [Clause.eval_eq_true_iff] at h1 h2 ⊢
  cases hva : a v with
  | true =>
      obtain ⟨lt, hlt, hlt_t⟩ := h2
      have hne : lt ≠ ⟨v, false⟩ := fun heq => by
        rw [heq] at hlt_t; simp [Lit.eval, hva] at hlt_t
      exact ⟨lt, (hres.2.2 lt).mpr (Or.inr ⟨hlt, hne⟩), hlt_t⟩
  | false =>
      obtain ⟨lt, hlt, hlt_t⟩ := h1
      have hne : lt ≠ ⟨v, true⟩ := fun heq => by
        rw [heq] at hlt_t; simp [Lit.eval, hva] at hlt_t
      exact ⟨lt, (hres.2.2 lt).mpr (Or.inl ⟨hlt, hne⟩), hlt_t⟩

/-- Every valid `ExactGeneralRMADAG` of `ExtChainCNF` (`2 ≤ m * k ∨ hasTail = true`) has
`exactNodeDependsX isWExtVar nodes (nodes.length - 1) = true`. -/
theorem extChainCNF_last_depX {extra extraMinQ : Nat} (spec : ExtSpec extra extraMinQ)
    {k m n : Nat} (hk : 0 < k) (hm : 0 < m) (hn : 0 < n) (hnq : extraMinQ ≤ n)
    (hasTail : Bool) (hk2 : 2 ≤ m * k ∨ hasTail = true)
    {nodes : List (ExactDAGNode (extNumVars k m n hasTail extra))}
    (hv : exactDAGNodesValid (ExtChainCNF spec k m n hk hm hn hnq hasTail) nodes)
    (hne : nodes ≠ []) (hlast : (nodes.getLast hne).clause = []) :
    exactNodeDependsX isWExtVar nodes (nodes.length - 1) = true := by
  let a0 := blockConstVal spec n k m hasTail (fun _ => false)
  have heval : ∀ j, (hj : j < nodes.length) → exactNodeDependsX isWExtVar nodes j = false →
      Clause.eval (nodes[j]'hj).clause a0 = true := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
        intro hj hdx
        have hs := hv j hj
        cases hnd : nodes[j]'hj with
        | axiomNode c =>
            have hq : nodes[j]? = some (.axiomNode c) := by
              rw [List.getElem?_eq_getElem hj, hnd]
            rw [exactNodeDependsX_axiom isWExtVar nodes hq, Bool.not_eq_false'] at hdx
            rw [hnd] at hs
            exact (extChainCNF_wAxiom_singleBlock_sat spec hk hm hn hnq hasTail hk2
              hs.1 hdx).2 (fun _ => false)
        | resolveNode iL iR pv cl =>
            have hq : nodes[j]? = some (.resolveNode iL iR pv cl) := by
              rw [List.getElem?_eq_getElem hj, hnd]
            rw [hnd] at hs
            obtain ⟨hL, hR, nL, nR, hnL, hnR, hres, _⟩ := hs
            rw [exactNodeDependsX_resolve isWExtVar nodes hq hL hR, Bool.or_eq_false_iff] at hdx
            have hiL : iL < nodes.length := Nat.lt_trans hL hj
            have hiR : iR < nodes.length := Nat.lt_trans hR hj
            have hnL_e : nodes[iL]'hiL = nL :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem hiL, hnL])
            have hnR_e : nodes[iR]'hiR = nR :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem hiR, hnR])
            have h1 := hnL_e ▸ ih iL hL hiL hdx.1
            have h2 := hnR_e ▸ ih iR hR hiR hdx.2
            exact hb_exactResolve_eval hres a0 h1 h2
  by_contra hno
  have hpos : 0 < nodes.length := List.length_pos_of_ne_nil hne
  have hl_lt : nodes.length - 1 < nodes.length := Nat.sub_lt hpos Nat.one_pos
  have hf := heval (nodes.length - 1) hl_lt (Bool.eq_false_iff.mpr hno)
  have hnil : (nodes[nodes.length - 1]'hl_lt).clause = [] := by
    simpa [List.getLast_eq_getElem] using hlast
  rw [hnil] at hf; cases hf

/-! ## Section 2: `compileBlocksNoW` & `NoWReuse` Prune Preservation -/

private theorem hb_exactDAGNodesValid_push_axiom {n : Nat} {cnf : CNF n}
    {nodes : List (ExactDAGNode n)} (hv : exactDAGNodesValid cnf nodes)
    {c : Clause n} (hc : c ∈ cnf) (hnt : IsNonTaut c) :
    exactDAGNodesValid cnf (nodes ++ [.axiomNode c]) := by
  let ns := nodes ++ [.axiomNode c]
  intro j hj
  rw [List.length_append, List.length_singleton] at hj
  by_cases hjlt : j < nodes.length
  · have hj_ns : j < ns.length := by
      dsimp only [ns]; rw [List.length_append, List.length_singleton]; exact hj
    rw [List.getElem_append_left hjlt]
    have hs := hv j hjlt
    cases hnd : nodes[j]'hjlt with
    | axiomNode c0 => rw [hnd] at hs; exact hs
    | resolveNode iL iR v0 c0 =>
        rw [hnd] at hs
        obtain ⟨hL, hR, nL, nR, hnL, hnR, hres, hnt0⟩ := hs
        refine ⟨hL, hR, nL, nR, ?_, ?_, hres, hnt0⟩
        · rw [List.getElem?_append_left (Nat.lt_trans hL hjlt)]; exact hnL
        · rw [List.getElem?_append_left (Nat.lt_trans hR hjlt)]; exact hnR
  · have hj_eq : j = nodes.length := by omega
    subst hj_eq
    have hj_ns : nodes.length < ns.length := by
      dsimp only [ns]; rw [List.length_append, List.length_singleton]; exact hj
    have hget : ns[nodes.length]'hj_ns = .axiomNode c := by
      dsimp only [ns]; rw [List.getElem_append_right (Nat.le_refl _)]; simp
    rw [hget]
    exact ⟨hc, hnt⟩

private theorem hb_exactDAGNodesValid_push_resolve {n : Nat} {cnf : CNF n}
    {nodes : List (ExactDAGNode n)} (hv : exactDAGNodesValid cnf nodes)
    {iL iR : Nat} (hL : iL < nodes.length) (hR : iR < nodes.length)
    {nL nR : ExactDAGNode n} (hnL : nodes[iL]? = some nL) (hnR : nodes[iR]? = some nR)
    {v : Fin n} {c : Clause n} (hres : IsExactResolve nL.clause nR.clause v c)
    (hnt : IsNonTaut c) :
    exactDAGNodesValid cnf (nodes ++ [.resolveNode iL iR v c]) := by
  let ns := nodes ++ [.resolveNode iL iR v c]
  intro j hj
  rw [List.length_append, List.length_singleton] at hj
  by_cases hjlt : j < nodes.length
  · have hj_ns : j < ns.length := by
      dsimp only [ns]; rw [List.length_append, List.length_singleton]; exact hj
    rw [List.getElem_append_left hjlt]
    have hs := hv j hjlt
    cases hnd : nodes[j]'hjlt with
    | axiomNode c0 => rw [hnd] at hs; exact hs
    | resolveNode aL aR v0 c0 =>
        rw [hnd] at hs
        obtain ⟨haL, haR, pL, pR, hpL, hpR, hres0, hnt0⟩ := hs
        refine ⟨haL, haR, pL, pR, ?_, ?_, hres0, hnt0⟩
        · rw [List.getElem?_append_left (Nat.lt_trans haL hjlt)]; exact hpL
        · rw [List.getElem?_append_left (Nat.lt_trans haR hjlt)]; exact hpR
  · have hj_eq : j = nodes.length := by omega
    subst hj_eq
    have hj_ns : nodes.length < ns.length := by
      dsimp only [ns]; rw [List.length_append, List.length_singleton]; exact hj
    have hget : ns[nodes.length]'hj_ns = .resolveNode iL iR v c := by
      dsimp only [ns]; rw [List.getElem_append_right (Nat.le_refl _)]; simp
    rw [hget]
    refine ⟨hL, hR, nL, nR, ?_, ?_, hres, hnt⟩
    · rw [List.getElem?_append_left hL]; exact hnL
    · rw [List.getElem?_append_left hR]; exact hnR

private structure CompileNoWBuild {n : Nat} (cnf : CNF n) (isW : Fin n → Bool) where
  nodes : List (ExactDAGNode n)
  valid : exactDAGNodesValid cnf nodes
  dbMap : List (Clause n × Nat)
  dbOk : ∀ c idx, (c, idx) ∈ dbMap →
    ∃ nd, idx < nodes.length ∧ nodes[idx]? = some nd ∧ nd.clause = c ∧
      (exactNodeDependsX isW nodes idx = true ∨ ∃ c0, nd = .axiomNode c0) ∧
      ((∃ iL iR v cl, nd = .resolveNode iL iR v cl) →
        ∃ m ndm, ExactDAGAncestor nodes m idx ∧ nodes[m]? = some ndm ∧
          exactNodeIsMerge nodes ndm)
  noWReused : ∀ i, (hi : i < nodes.length) →
    exactNodeDependsX isW nodes i = false →
    (∃ iL iR v cl, nodes[i] = .resolveNode iL iR v cl) →
    exactDAGOutdegree nodes i ≤ 1
  reusedOk : ∀ i, (hi : i < nodes.length) →
    (∃ iL iR v cl, nodes[i] = .resolveNode iL iR v cl) →
    2 ≤ exactDAGOutdegree nodes i →
    ∃ m ndm, ExactDAGAncestor nodes m i ∧ nodes[m]? = some ndm ∧ exactNodeIsMerge nodes ndm

private noncomputable def compileInitNoW {n : Nat} (cnf : CNF n) (isW : Fin n → Bool) :
    ∀ pref : CNF n, (∀ c ∈ pref, c ∈ cnf ∧ IsNonTaut c) →
      { p : CompileNoWBuild cnf isW //
        p.nodes.countP exactDAGNodeIsResolve = 0 ∧
        ∀ c ∈ pref, ∃ idx, (c, idx) ∈ p.dbMap }
  | [], _ => ⟨{
      nodes := []
      valid := fun _ hj => by cases hj
      dbMap := []
      dbOk := fun _ _ h => by cases h
      noWReused := fun _ hi => by cases hi
      reusedOk := fun _ hi => by cases hi }, rfl, fun _ h => by cases h⟩
  | c :: cs, hsub => by
      obtain ⟨b0, hcnt0, hcov0⟩ := compileInitNoW cnf isW cs
        (fun d hd => hsub d (List.mem_cons_of_mem _ hd))
      have hc_spec := hsub c List.mem_cons_self
      let nodes1 := b0.nodes ++ [.axiomNode c]
      let newIdx := b0.nodes.length
      have hex1 : ExactDAGExt b0.nodes nodes1 := exactDAGExt_push b0.nodes (.axiomNode c)
      have valid1 : exactDAGNodesValid cnf nodes1 :=
        hb_exactDAGNodesValid_push_axiom b0.valid hc_spec.1 hc_spec.2
      let dbMap1 := (c, newIdx) :: b0.dbMap
      have dbOk1 : ∀ c' idx', (c', idx') ∈ dbMap1 →
          ∃ nd, idx' < nodes1.length ∧ nodes1[idx']? = some nd ∧ nd.clause = c' ∧
            (exactNodeDependsX isW nodes1 idx' = true ∨ ∃ c0, nd = .axiomNode c0) ∧
            ((∃ iL iR v cl, nd = .resolveNode iL iR v cl) →
              ∃ m ndm, ExactDAGAncestor nodes1 m idx' ∧ nodes1[m]? = some ndm ∧
                exactNodeIsMerge nodes1 ndm) := by
        intro c' idx' hm
        rcases List.mem_cons.mp hm with heq | hm0
        · cases heq
          have hq : nodes1[newIdx]? = some (.axiomNode c) := by
            dsimp only [nodes1, newIdx]
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
          exact ⟨.axiomNode c, by dsimp [nodes1, newIdx]; simp, hq, rfl,
            Or.inr ⟨c, rfl⟩, fun ⟨_, _, _, _, h⟩ => by cases h⟩
        · obtain ⟨nd, hlt, hget, hcl, hdx, hmg⟩ := b0.dbOk c' idx' hm0
          refine ⟨nd, Nat.lt_of_lt_of_le hlt hex1.1, by rw [hex1.2 idx' hlt]; exact hget,
            hcl, ?_, fun hrs => ?_⟩
          · rcases hdx with hdt | hax
            · exact Or.inl (by
                dsimp [nodes1]; rw [exactNodeDependsX_push isW _ _ hlt, hdt])
            · exact Or.inr hax
          · obtain ⟨m, ndm, ha, hgm, hmgm⟩ := hmg hrs
            have hm_lt : m < b0.nodes.length := by
              by_contra hge
              rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hgm; cases hgm
            exact ⟨m, ndm, exactDAGAncestor_of_ext hex1 ha,
              by rw [hex1.2 m hm_lt]; exact hgm, exactNodeIsMerge_of_ext hex1 hmgm⟩
      have noW1 : ∀ i, (hi : i < nodes1.length) →
          exactNodeDependsX isW nodes1 i = false →
          (∃ iL iR v cl, nodes1[i] = .resolveNode iL iR v cl) →
          exactDAGOutdegree nodes1 i ≤ 1 := by
        intro i hi hdx hrs
        by_cases hlt : i < b0.nodes.length
        · have heq : nodes1[i] = b0.nodes[i] := List.getElem_append_left hlt
          rw [heq] at hrs
          dsimp only [nodes1] at hdx ⊢
          rw [exactNodeDependsX_push isW _ _ hlt] at hdx
          rw [exactDAGOutdegree_push_axiom]
          exact b0.noWReused i hlt hdx hrs
        · have hi_eq : i = b0.nodes.length := by
            simp only [nodes1, List.length_append, List.length_singleton] at hi; omega
          subst hi_eq
          have heq : nodes1[b0.nodes.length] = .axiomNode c := by simp [nodes1]
          rw [heq] at hrs
          obtain ⟨_, _, _, _, h⟩ := hrs; cases h
      have reusedOk1 : ∀ i, (hi : i < nodes1.length) →
          (∃ iL iR v cl, nodes1[i] = .resolveNode iL iR v cl) →
          2 ≤ exactDAGOutdegree nodes1 i →
          ∃ m ndm, ExactDAGAncestor nodes1 m i ∧ nodes1[m]? = some ndm ∧
            exactNodeIsMerge nodes1 ndm := by
        intro i hi hrs hout
        by_cases hlt : i < b0.nodes.length
        · have heq : nodes1[i] = b0.nodes[i] := List.getElem_append_left hlt
          rw [heq] at hrs
          rw [exactDAGOutdegree_push_axiom] at hout
          obtain ⟨m, ndm, ha, hgm, hmgm⟩ := b0.reusedOk i hlt hrs hout
          have hm_lt : m < b0.nodes.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hgm; cases hgm
          exact ⟨m, ndm, exactDAGAncestor_of_ext hex1 ha,
            by rw [hex1.2 m hm_lt]; exact hgm, exactNodeIsMerge_of_ext hex1 hmgm⟩
        · have hi_eq : i = b0.nodes.length := by
            simp only [nodes1, List.length_append, List.length_singleton] at hi; omega
          subst hi_eq
          have heq : nodes1[b0.nodes.length] = .axiomNode c := by simp [nodes1]
          rw [heq] at hrs
          obtain ⟨_, _, _, _, h⟩ := hrs; cases h
      have hcnt1 : nodes1.countP exactDAGNodeIsResolve = 0 := by
        rw [List.countP_append, List.countP_singleton, hcnt0]; rfl
      refine ⟨⟨nodes1, valid1, dbMap1, dbOk1, noW1, reusedOk1⟩, hcnt1, fun c' hc' => ?_⟩
      rcases List.mem_cons.mp hc' with rfl | hcs
      · exact ⟨newIdx, List.mem_cons_self⟩
      · obtain ⟨idx, hidx⟩ := hcov0 c' hcs
        exact ⟨idx, List.mem_cons_of_mem _ hidx⟩

private def lookupNoWIdx {n : Nat} :
    ∀ (dbMap : List (Clause n × Nat)) {db : List (Clause n)},
      (∀ c ∈ db, ∃ idx, (c, idx) ∈ dbMap) →
      ∀ (c : Clause n), c ∈ db → { idx : Nat // (c, idx) ∈ dbMap }
  | [], _, hcov, c, hc => absurd (hcov c hc) (by simp)
  | (c', idx') :: rest, db, hcov, c, hc =>
      if h : c' = c then ⟨idx', by rw [h]; exact List.mem_cons_self⟩
      else
        let sub := lookupNoWIdx rest (db := db.filter (fun x => decide (x ≠ c')))
          (fun x hx => by
            simp only [List.mem_filter, decide_eq_true_eq] at hx
            obtain ⟨idx, hmem⟩ := hcov x hx.1
            rcases List.mem_cons.mp hmem with heq | hr
            · exact absurd (congrArg Prod.fst heq) hx.2
            · exact ⟨idx, hr⟩)
          c (List.mem_filter.mpr ⟨hc, decide_eq_true (fun heq => h heq.symm)⟩)
        ⟨sub.1, List.mem_cons_of_mem _ sub.2⟩

private theorem getLast?_map_getD_cons_now {n : Nat} (s a : InputStep n) (as : List (InputStep n))
    (c0 c1 : Clause n) :
    ((s :: a :: as).getLast?.map InputStep.conclusion).getD c0 =
      ((a :: as).getLast?.map InputStep.conclusion).getD c1 := by
  rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil a as)]; rfl

private noncomputable def compileStepsNoW {n : Nat} (cnf : CNF n) (isW : Fin n → Bool)
    (db : List (Clause n)) :
    ∀ (cur : Clause n) (ss : List (InputStep n)) (b : CompileNoWBuild cnf isW),
      (∀ c ∈ db, ∃ idx, (c, idx) ∈ b.dbMap) →
      inputStepsValid db cur ss →
      ∀ (curIdx : Nat) (hcurLt : curIdx < b.nodes.length),
      b.nodes[curIdx].clause = cur →
      (curIdx ∈ b.dbMap.map Prod.snd ∨ exactDAGOutdegree b.nodes curIdx = 0) →
      PSigma fun b' : CompileNoWBuild cnf isW =>
        PSigma fun finIdx : Nat =>
          ExactDAGExt b.nodes b'.nodes ∧
          b'.nodes.countP exactDAGNodeIsResolve ≤ b.nodes.countP exactDAGNodeIsResolve + ss.length ∧
          finIdx < b'.nodes.length ∧
          b'.nodes[finIdx]?.map ExactDAGNode.clause =
            some ((ss.getLast?.map InputStep.conclusion).getD cur) ∧
          ExactDAGAncestor b'.nodes curIdx finIdx ∧
          b'.dbMap = b.dbMap ∧
          (inputStepsHasMerge cur ss →
            ∃ m ndm, ExactDAGAncestor b'.nodes m finIdx ∧ b'.nodes[m]? = some ndm ∧
              exactNodeIsMerge b'.nodes ndm) ∧
          (finIdx ∈ b'.dbMap.map Prod.snd ∨ exactDAGOutdegree b'.nodes finIdx = 0) ∧
          (exactNodeDependsX isW b'.nodes finIdx = false →
            exactNodeDependsX isW b.nodes curIdx = false ∧
            ∀ s ∈ ss, ∃ sideIdx, (s.side, sideIdx) ∈ b.dbMap ∧
              exactNodeDependsX isW b.nodes sideIdx = false ∧
              ∃ c0, b.nodes[sideIdx]? = some (.axiomNode c0)) :=
  fun cur ss => by
    induction ss generalizing cur with
    | nil =>
        intro b _ _ curIdx hcurLt hcl htip
        refine ⟨b, curIdx, exactDAGExt_refl _, by simp, hcurLt,
          by rw [List.getElem?_eq_getElem hcurLt]; simp [hcl],
          .refl curIdx hcurLt, rfl, fun hm => absurd hm (by simp [inputStepsHasMerge]),
          htip, fun hnw => ⟨hnw, fun _ hs => by cases hs⟩⟩
    | cons s ss' ih =>
        intro b hcov hv curIdx hcurLt hcl htip
        obtain ⟨hs_db, _, hexact, hnt_concl, hv'⟩ := hv
        let sideIdxSub := lookupNoWIdx b.dbMap hcov s.side hs_db
        let sideIdx := sideIdxSub.1
        have hside_mem := sideIdxSub.2
        have hside_spec := b.dbOk s.side sideIdx hside_mem
        classical
        let nd : ExactDAGNode n :=
          if IsExactResolve cur s.side s.pivot s.conclusion then
            .resolveNode curIdx sideIdx s.pivot s.conclusion
          else
            .resolveNode sideIdx curIdx s.pivot s.conclusion
        let b1_nodes := b.nodes ++ [nd]
        let newIdx := b.nodes.length
        have hside_lt : sideIdx < b.nodes.length := hside_spec.choose_spec.1
        have hside_get : b.nodes[sideIdx]? = some hside_spec.choose := hside_spec.choose_spec.2.1
        have hside_cl : hside_spec.choose.clause = s.side := hside_spec.choose_spec.2.2.1
        have hcur_get : b.nodes[curIdx]? = some (b.nodes[curIdx]) := List.getElem?_eq_getElem hcurLt
        have hex1 : ExactDAGExt b.nodes b1_nodes := exactDAGExt_push b.nodes nd
        have hv1 : exactDAGNodesValid cnf b1_nodes := by
          dsimp only [b1_nodes, nd]
          split_ifs with hL
          · refine hb_exactDAGNodesValid_push_resolve b.valid hcurLt hside_lt hcur_get hside_get
              (by rw [hcl, hside_cl]; exact hL) hnt_concl
          · have hR : IsExactResolve s.side cur s.pivot s.conclusion :=
              hexact.elim (fun h => absurd h hL) id
            refine hb_exactDAGNodesValid_push_resolve b.valid hside_lt hcurLt hside_get hcur_get
              (by rw [hside_cl, hcl]; exact hR) hnt_concl
        have hdbOk1 : ∀ c' idx', (c', idx') ∈ b.dbMap →
            ∃ nd', idx' < b1_nodes.length ∧ b1_nodes[idx']? = some nd' ∧ nd'.clause = c' ∧
              (exactNodeDependsX isW b1_nodes idx' = true ∨ ∃ c0, nd' = .axiomNode c0) ∧
              ((∃ iL iR v cl, nd' = .resolveNode iL iR v cl) →
                ∃ m ndm, ExactDAGAncestor b1_nodes m idx' ∧ b1_nodes[m]? = some ndm ∧
                  exactNodeIsMerge b1_nodes ndm) := by
          intro c' idx' hm
          obtain ⟨nd', hlt, hget, hcl', hdx', hmg⟩ := b.dbOk c' idx' hm
          refine ⟨nd', Nat.lt_of_lt_of_le hlt hex1.1, by rw [hex1.2 idx' hlt]; exact hget,
            hcl', ?_, fun hrs => ?_⟩
          · rcases hdx' with hdt | hax
            · exact Or.inl (by
                dsimp [b1_nodes]; rw [exactNodeDependsX_push isW _ _ hlt, hdt])
            · exact Or.inr hax
          · obtain ⟨m, ndm, ha, hgm, hmgm⟩ := hmg hrs
            have hm_lt : m < b.nodes.length := by
              by_contra hge
              rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hgm; cases hgm
            exact ⟨m, ndm, exactDAGAncestor_of_ext hex1 ha,
              by rw [hex1.2 m hm_lt]; exact hgm, exactNodeIsMerge_of_ext hex1 hmgm⟩
        have hnoW1 : ∀ i, (hi : i < b1_nodes.length) →
            exactNodeDependsX isW b1_nodes i = false →
            (∃ iL iR v cl, b1_nodes[i] = .resolveNode iL iR v cl) →
            exactDAGOutdegree b1_nodes i ≤ 1 := by
          intro i hi hdx hrs
          have hlen_b1 : b1_nodes.length = b.nodes.length + 1 := by simp [b1_nodes]
          by_cases hlt : i < b.nodes.length
          · have hnd_eq : b1_nodes[i] = b.nodes[i] := List.getElem_append_left hlt
            rw [hnd_eq] at hrs
            dsimp only [b1_nodes] at hdx
            rw [exactNodeDependsX_push isW _ _ hlt] at hdx
            have hadd : exactDAGOutdegree b1_nodes i = exactDAGOutdegree b.nodes i +
                (if decide (i = curIdx) || decide (i = sideIdx) then 1 else 0) := by
              dsimp only [b1_nodes, nd]
              by_cases hL : IsExactResolve cur s.side s.pivot s.conclusion
              · simp only [hL, ↓reduceIte, exactDAGOutdegree_push_resolve, eq_comm (a := i)]
              · simp only [hL, ↓reduceIte, exactDAGOutdegree_push_resolve, Bool.or_comm,
                  eq_comm (a := i)]
            have hne_side : i ≠ sideIdx := by
              intro heq
              rcases hside_spec.choose_spec.2.2.2.1 with hdt | ⟨c0, hax⟩
              · rw [heq, hdt] at hdx; cases hdx
              · have hget_side : b.nodes[sideIdx]'hside_lt = hside_spec.choose :=
                  Option.some.inj ((List.getElem?_eq_getElem hside_lt).symm.trans hside_get)
                have heq_node : b.nodes[i]'hlt = b.nodes[sideIdx]'hside_lt := by
                  simp [heq]
                obtain ⟨_, _, _, _, h⟩ := hrs
                rw [heq_node, hget_side, hax] at h; cases h
            have hnot_db : ¬ (i ∈ b.dbMap.map Prod.snd) := by
              intro him_db
              obtain ⟨⟨c', idx'⟩, hm_db, heq_i⟩ := List.mem_map.mp him_db
              dsimp only at heq_i
              obtain ⟨nd', _, hget', _, hdx', _⟩ := b.dbOk c' i (heq_i ▸ hm_db)
              rcases hdx' with hdt | ⟨c0, hax⟩
              · rw [hdt] at hdx; cases hdx
              · rw [List.getElem?_eq_getElem hlt] at hget'; cases hget'
                obtain ⟨_, _, _, _, h⟩ := hrs; rw [hax] at h; cases h
            rw [hadd]
            by_cases hic : i = curIdx
            · subst hic
              rcases htip with hmem | hz
              · exact absurd hmem hnot_db
              · simp [hz, hne_side]
            · have hz_add : (if decide (i = curIdx) || decide (i = sideIdx) then 1 else 0) = 0 := by
                simp [hic, hne_side]
              rw [hz_add, Nat.add_zero]
              exact b.noWReused i hlt hdx hrs
          · have hi_eq : i = b.nodes.length := by omega
            subst hi_eq
            dsimp only [b1_nodes, nd]
            by_cases hL : IsExactResolve cur s.side s.pivot s.conclusion
            · simp only [hL, ↓reduceIte, exactDAGOutdegree_push_resolve,
                exactDAGOutdegree_zero_of_ge b.valid (Nat.le_refl _),
                Nat.ne_of_lt hcurLt, Nat.ne_of_lt hside_lt, decide_false, Bool.or_self,
                Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.zero_le]
            · simp only [hL, ↓reduceIte, exactDAGOutdegree_push_resolve,
                exactDAGOutdegree_zero_of_ge b.valid (Nat.le_refl _),
                Nat.ne_of_lt hcurLt, Nat.ne_of_lt hside_lt, decide_false, Bool.or_self,
                Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.zero_le]
        have hreused1 : ∀ i, (hi : i < b1_nodes.length) →
            (∃ iL iR v cl, b1_nodes[i] = .resolveNode iL iR v cl) →
            2 ≤ exactDAGOutdegree b1_nodes i →
            ∃ m ndm, ExactDAGAncestor b1_nodes m i ∧ b1_nodes[m]? = some ndm ∧
              exactNodeIsMerge b1_nodes ndm := by
          intro i hi hrs hout
          have hlen_b1 : b1_nodes.length = b.nodes.length + 1 := by simp [b1_nodes]
          by_cases hlt : i < b.nodes.length
          · have hnd_eq : b1_nodes[i] = b.nodes[i] := List.getElem_append_left hlt
            rw [hnd_eq] at hrs
            have hadd : exactDAGOutdegree b1_nodes i = exactDAGOutdegree b.nodes i +
                (if decide (i = curIdx) || decide (i = sideIdx) then 1 else 0) := by
              dsimp only [b1_nodes, nd]
              by_cases hL : IsExactResolve cur s.side s.pivot s.conclusion
              · simp only [hL, ↓reduceIte, exactDAGOutdegree_push_resolve, eq_comm (a := i)]
              · simp only [hL, ↓reduceIte, exactDAGOutdegree_push_resolve, Bool.or_comm,
                  eq_comm (a := i)]
            by_cases hout2 : 2 ≤ exactDAGOutdegree b.nodes i
            · obtain ⟨m, ndm, ha, hgm, hmgm⟩ := b.reusedOk i hlt hrs hout2
              have hm_lt : m < b.nodes.length := by
                by_contra hge
                rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hgm; cases hgm
              exact ⟨m, ndm, exactDAGAncestor_of_ext hex1 ha,
                by rw [hex1.2 m hm_lt]; exact hgm, exactNodeIsMerge_of_ext hex1 hmgm⟩
            · have hin : (if decide (i = curIdx) || decide (i = sideIdx) then 1 else 0) = 1 := by
                by_contra hne
                have hz : (if decide (i = curIdx) || decide (i = sideIdx) then 1 else 0) = 0 := by
                  split_ifs at * <;> omega
                omega
              have hor : i = curIdx ∨ i = sideIdx := by
                by_cases h : (decide (i = curIdx) || decide (i = sideIdx)) = true
                · simpa [Bool.or_eq_true, decide_eq_true_eq] using h
                · simp only [h] at hin; cases hin
              have him_db : i ∈ b.dbMap.map Prod.snd := by
                rcases hor with rfl | rfl
                · rcases htip with hmem | hz
                  · exact hmem
                  · exfalso; omega
                · exact List.mem_map.mpr ⟨(s.side, sideIdx), hside_mem, rfl⟩
              obtain ⟨⟨c', idx'⟩, hm_db, heq_i⟩ := List.mem_map.mp him_db
              dsimp only at heq_i
              obtain ⟨nd', _, hget_nd, _, _, hmg_nd⟩ := b.dbOk c' i (heq_i ▸ hm_db)
              rw [List.getElem?_eq_getElem hlt] at hget_nd; cases hget_nd
              obtain ⟨m, ndm, ha, hgm, hmgm⟩ := hmg_nd hrs
              have hm_lt : m < b.nodes.length := by
                by_contra hge
                rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hgm; cases hgm
              exact ⟨m, ndm, exactDAGAncestor_of_ext hex1 ha,
                by rw [hex1.2 m hm_lt]; exact hgm, exactNodeIsMerge_of_ext hex1 hmgm⟩
          · have hi_eq : i = b.nodes.length := by omega
            subst hi_eq
            have hz : exactDAGOutdegree b1_nodes b.nodes.length = 0 := by
              dsimp only [b1_nodes, nd]
              by_cases hL : IsExactResolve cur s.side s.pivot s.conclusion
              · simp only [hL, ↓reduceIte, exactDAGOutdegree_push_resolve,
                  exactDAGOutdegree_zero_of_ge b.valid (Nat.le_refl _),
                  Nat.ne_of_lt hcurLt, Nat.ne_of_lt hside_lt, decide_false, Bool.or_self,
                  Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              · simp only [hL, ↓reduceIte, exactDAGOutdegree_push_resolve,
                  exactDAGOutdegree_zero_of_ge b.valid (Nat.le_refl _),
                  Nat.ne_of_lt hcurLt, Nat.ne_of_lt hside_lt, decide_false, Bool.or_self,
                  Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            omega
        let b1 : CompileNoWBuild cnf isW :=
          ⟨b1_nodes, hv1, b.dbMap, hdbOk1, hnoW1, hreused1⟩
        have hnew_lt : newIdx < b1.nodes.length := by dsimp [b1, b1_nodes, newIdx]; simp
        have hnew_cl : b1.nodes[newIdx].clause = s.conclusion := by
          dsimp only [b1, b1_nodes, newIdx]
          rw [List.getElem_append_right (Nat.le_refl _)]
          simp [nd]; split_ifs <;> rfl
        have hz_new : exactDAGOutdegree b1.nodes newIdx = 0 := by
          dsimp only [b1, b1_nodes, newIdx, nd]
          by_cases hL : IsExactResolve cur s.side s.pivot s.conclusion
          · simp only [hL, ↓reduceIte, exactDAGOutdegree_push_resolve,
              exactDAGOutdegree_zero_of_ge b.valid (Nat.le_refl _),
              Nat.ne_of_lt hcurLt, Nat.ne_of_lt hside_lt, decide_false, Bool.or_self,
              Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          · simp only [hL, ↓reduceIte, exactDAGOutdegree_push_resolve,
              exactDAGOutdegree_zero_of_ge b.valid (Nat.le_refl _),
              Nat.ne_of_lt hcurLt, Nat.ne_of_lt hside_lt, decide_false, Bool.or_self,
              Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hcnt_b1 : b1.nodes.countP exactDAGNodeIsResolve =
            b.nodes.countP exactDAGNodeIsResolve + 1 := by
          dsimp only [b1, b1_nodes, nd]
          rw [List.countP_append, List.countP_singleton]
          by_cases hL : IsExactResolve cur s.side s.pivot s.conclusion <;>
            simp [hL, exactDAGNodeIsResolve]
        have hnew_q : b1.nodes[newIdx]? = some nd := by
          dsimp only [b1, b1_nodes, newIdx]
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        have hanc_cur_new : ExactDAGAncestor b1.nodes curIdx newIdx := by
          by_cases hL : IsExactResolve cur s.side s.pivot s.conclusion
          · have hqL : b1.nodes[newIdx]? =
                some (.resolveNode curIdx sideIdx s.pivot s.conclusion) := by
              rw [hnew_q]; dsimp only [nd]; simp only [hL, ↓reduceIte]
            exact .stepL hnew_lt hqL (.refl curIdx (Nat.lt_of_lt_of_le hcurLt hex1.1))
          · have hqR : b1.nodes[newIdx]? =
                some (.resolveNode sideIdx curIdx s.pivot s.conclusion) := by
              rw [hnew_q]; dsimp only [nd]; simp only [hL, ↓reduceIte]
            exact .stepR hnew_lt hqR (.refl curIdx (Nat.lt_of_lt_of_le hcurLt hex1.1))
        have hnew_merge_here : IsMergePremises cur s.side s.pivot →
            exactNodeIsMerge b1.nodes nd := fun hmg => by
          dsimp only [nd, exactNodeIsMerge]
          split_ifs with hL
          · refine ⟨b.nodes[curIdx], hside_spec.choose, ?_, ?_, ?_⟩
            · rw [List.getElem?_append_left hcurLt]; exact hcur_get
            · rw [List.getElem?_append_left hside_lt]; exact hside_get
            · rw [hcl, hside_cl]; exact hmg
          · refine ⟨hside_spec.choose, b.nodes[curIdx], ?_, ?_, ?_⟩
            · rw [List.getElem?_append_left hside_lt]; exact hside_get
            · rw [List.getElem?_append_left hcurLt]; exact hcur_get
            · rw [hside_cl, hcl]; exact isMergePremises_symm hmg
        have hdx_new : exactNodeDependsX isW b1.nodes newIdx =
            (exactNodeDependsX isW b.nodes curIdx || exactNodeDependsX isW b.nodes sideIdx) := by
          by_cases hL : IsExactResolve cur s.side s.pivot s.conclusion
          · have hqL : b1_nodes[newIdx]? =
                some (.resolveNode curIdx sideIdx s.pivot s.conclusion) := by
              have h1 : b1.nodes[newIdx]? = some nd := hnew_q
              rw [h1]; dsimp only [nd]; simp only [hL, ↓reduceIte]
            dsimp only [b1]
            rw [exactNodeDependsX_resolve isW _ hqL hcurLt hside_lt,
              exactNodeDependsX_push isW _ _ hcurLt, exactNodeDependsX_push isW _ _ hside_lt]
          · have hqR : b1_nodes[newIdx]? =
                some (.resolveNode sideIdx curIdx s.pivot s.conclusion) := by
              have h1 : b1.nodes[newIdx]? = some nd := hnew_q
              rw [h1]; dsimp only [nd]; simp only [hL, ↓reduceIte]
            dsimp only [b1]
            rw [exactNodeDependsX_resolve isW _ hqR hside_lt hcurLt,
              exactNodeDependsX_push isW _ _ hcurLt, exactNodeDependsX_push isW _ _ hside_lt,
              Bool.or_comm]
        obtain ⟨b', finIdx, hex1', hcnt_le, hfinLt, hfinCl, hanc_new_fin, hdb_eq,
          hmg_tail, hfin_tip, hnw_tail⟩ :=
          ih s.conclusion b1 (fun c hc => hcov c hc) hv' newIdx hnew_lt hnew_cl (Or.inr hz_new)
        have hex_all := exactDAGExt_trans hex1 hex1'
        refine ⟨b', finIdx, hex_all, by rw [List.length_cons]; omega, hfinLt, ?_,
          exactDAGAncestor_trans (exactDAGAncestor_of_ext hex1' hanc_cur_new) hanc_new_fin,
          hdb_eq, ?_, hfin_tip, fun hnw_fin => ?_⟩
        · cases ss' with
          | nil => simpa using hfinCl
          | cons s' ss'' =>
              rw [getLast?_map_getD_cons_now s s' ss'' cur s.conclusion]; exact hfinCl
        · intro hmg_cur
          rcases hmg_cur with hstep_mg | htail_mg
          · refine ⟨newIdx, nd, hanc_new_fin, ?_, ?_⟩
            · rw [hex1'.2 newIdx hnew_lt]; simp [b1, b1_nodes, newIdx]
            · exact exactNodeIsMerge_of_ext hex1' (hnew_merge_here hstep_mg)
          · exact hmg_tail htail_mg
        · obtain ⟨hnw_new, htail_sides⟩ := hnw_tail hnw_fin
          rw [hdx_new, Bool.or_eq_false_iff] at hnw_new
          refine ⟨hnw_new.1, fun s' hs' => ?_⟩
          rcases List.mem_cons.mp hs' with rfl | hmem_tail
          · refine ⟨sideIdx, hside_mem, hnw_new.2, ?_⟩
            rcases hside_spec.choose_spec.2.2.2.1 with hdt | ⟨c0, hax⟩
            · rw [hdt] at hnw_new; cases hnw_new.2
            · exact ⟨c0, by rw [hside_get, hax]⟩
          · obtain ⟨sIdx, hs_mem, hs_nw, c0, hs_ax⟩ := htail_sides s' hmem_tail
            have hs_lt : sIdx < b.nodes.length := (b.dbOk s'.side sIdx hs_mem).choose_spec.1
            refine ⟨sIdx, hs_mem, ?_, c0, ?_⟩
            · dsimp only [b1, b1_nodes] at hs_nw
              rwa [exactNodeDependsX_push isW _ _ hs_lt] at hs_nw
            · dsimp only [b1, b1_nodes] at hs_ax
              rwa [List.getElem?_append_left hs_lt] at hs_ax

private theorem inputStepsValid_filter_nonTaut_now {n : Nat} {db : List (Clause n)} :
    ∀ {cur : Clause n} {ss : List (InputStep n)},
      inputStepsValid db cur ss → inputStepsValid (db.filter isNonTautBool) cur ss
  | _, [], _ => trivial
  | _, _ :: _, ⟨hs, hnt, hex, hntc, hrest⟩ =>
      ⟨List.mem_filter.mpr ⟨hs, isNonTautBool_iff.mpr hnt⟩, hnt, hex, hntc,
        inputStepsValid_filter_nonTaut_now hrest⟩

private theorem nowExactDAGAncestor_take {n : Nat} {cnf : CNF n} {nodes : List (ExactDAGNode n)}
    (hv : exactDAGNodesValid cnf nodes) (k : Nat) :
    ∀ {a j : Nat}, j < k → ExactDAGAncestor nodes a j → ExactDAGAncestor (nodes.take k) a j := by
  intro a j hjk ha; revert hjk
  induction ha with
  | refl hj =>
      intro hjk; exact .refl a (by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hjk, hj⟩)
  | @stepL iL iR j' v c hj hnd _ ih =>
      intro hjk
      have hs := hv j' hj
      have hnd' : nodes[j'] = .resolveNode iL iR v c :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hnd])
      rw [hnd'] at hs
      exact .stepL (by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hjk, hj⟩)
        (by rw [List.getElem?_take_of_lt hjk]; exact hnd) (ih (Nat.lt_trans hs.1 hjk))
  | @stepR iL iR j' v c hj hnd _ ih =>
      intro hjk
      have hs := hv j' hj
      have hnd' : nodes[j'] = .resolveNode iL iR v c :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hnd])
      rw [hnd'] at hs
      exact .stepR (by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hjk, hj⟩)
        (by rw [List.getElem?_take_of_lt hjk]; exact hnd) (ih (Nat.lt_trans hs.2.1 hjk))

private theorem nowExactNodeIsMerge_take {n : Nat} {cnf : CNF n} {nodes : List (ExactDAGNode n)}
    (hv : exactDAGNodesValid cnf nodes) {k m : Nat} (hmk : m < k) (hm : m < nodes.length)
    (hmg : exactNodeIsMerge nodes nodes[m]) : exactNodeIsMerge (nodes.take k) nodes[m] := by
  have hs := hv m hm
  cases hnd : nodes[m] with
  | axiomNode _ => rw [hnd] at hmg; cases hmg
  | resolveNode iL iR v c =>
      rw [hnd] at hs hmg
      obtain ⟨nL, nR, hnL, hnR, hmp⟩ := hmg
      exact ⟨nL, nR, by rw [List.getElem?_take_of_lt (Nat.lt_trans hs.1 hmk)]; exact hnL,
        by rw [List.getElem?_take_of_lt (Nat.lt_trans hs.2.1 hmk)]; exact hnR, hmp⟩

private noncomputable def compileBlocksNoWExec {n : Nat} (cnf : CNF n) (isW : Fin n → Bool)
    (P : List (Clause n) → InputDeriv n → Prop)
    (hmg : ∀ db ι, ι.ValidFrom db → P db ι → ι.HasMerge)
    (hnoWBlock : ∀ db ι, (∀ c ∈ cnf, IsNonTaut c → c ∈ db) → ι.ValidFrom db → P db ι →
      isWClauseBool isW ι.top = true →
      (∀ c ∈ ι.top :: ι.steps.map InputStep.side, c ∈ cnf ∧ isWClauseBool isW c = true) →
      ι.final ∈ cnf) :
    ∀ (db : List (Clause n)) (bs : List (InputDeriv n)) (hne : bs ≠ [])
      (b : CompileNoWBuild cnf isW),
      (∀ c ∈ cnf, IsNonTaut c → c ∈ db) →
      (∀ c ∈ db, IsNonTaut c → ∃ idx, (c, idx) ∈ b.dbMap) →
      inputStructBlocksValid P db bs →
      (bs.getLast hne).final = [] →
      { π : ExactGeneralRMADAG cnf //
        π.nodes.countP exactDAGNodeIsResolve ≤
          b.nodes.countP exactDAGNodeIsResolve + (bs.map InputDeriv.len).sum ∧
        ∀ j, (hj : j < π.nodes.length) → exactNodeDependsX isW π.nodes j = false →
          (∃ iL iR v cl, π.nodes[j] = .resolveNode iL iR v cl) →
          exactDAGOutdegree π.nodes j ≤ 1 }
  | _, [], hne, _, _, _, _, _ => absurd rfl hne
  | db, [ι], _, b, _, hcov, hv, hnil => by
      dsimp only [inputStructBlocksValid] at hv
      have htop_f : ι.top ∈ db.filter isNonTautBool :=
        List.mem_filter.mpr ⟨hv.1, isNonTautBool_iff.mpr hv.2.1⟩
      have hcov_f : ∀ c ∈ db.filter isNonTautBool, ∃ idx, (c, idx) ∈ b.dbMap := by
        intro c hc; rw [List.mem_filter] at hc
        exact hcov c hc.1 (isNonTautBool_iff.mp hc.2)
      let topSub := lookupNoWIdx b.dbMap hcov_f ι.top htop_f
      let topIdx := topSub.1
      have htop_mem := topSub.2
      have htop_spec := b.dbOk ι.top topIdx htop_mem
      have htop_cl : b.nodes[topIdx].clause = ι.top := by
        obtain ⟨nd, hlt, hget, hcl, _⟩ := htop_spec
        rw [List.getElem?_eq_getElem hlt] at hget; cases hget; exact hcl
      have hst_f : inputStepsValid (db.filter isNonTautBool) ι.top ι.steps :=
        inputStepsValid_filter_nonTaut_now hv.2.2
      have htip : topIdx ∈ b.dbMap.map Prod.snd ∨ exactDAGOutdegree b.nodes topIdx = 0 :=
        Or.inl (List.mem_map.mpr ⟨(ι.top, topIdx), htop_mem, rfl⟩)
      obtain ⟨b', finIdx, _, hcnt_le, hfinLt, hfinCl, _, _, _, _⟩ :=
        compileStepsNoW cnf isW (db.filter isNonTautBool) ι.top ι.steps b hcov_f hst_f
          topIdx htop_spec.choose_spec.1 htop_cl htip
      let nodesFin := b'.nodes.take (finIdx + 1)
      have hlen_fin : nodesFin.length = finIdx + 1 := by
        dsimp only [nodesFin]; rw [List.length_take]; omega
      have hne_fin : nodesFin ≠ [] := fun h => by
        have := congrArg List.length h; rw [hlen_fin] at this; cases this
      have hlast_fin : (nodesFin.getLast hne_fin).clause = [] := by
        rw [List.getLast_eq_getElem]
        have hlt_eq : nodesFin.length - 1 = finIdx := by omega
        have hget1 : nodesFin[nodesFin.length - 1] = b'.nodes[finIdx] := by
          have hopt : some (nodesFin[nodesFin.length - 1]) = some (b'.nodes[finIdx]) := by
            rw [← List.getElem?_eq_getElem, hlt_eq]
            dsimp only [nodesFin]
            rw [List.getElem?_take_of_lt (Nat.lt_succ_self finIdx), List.getElem?_eq_getElem hfinLt]
          exact Option.some.inj hopt
        have hnil' : ι.final = [] := by simpa using hnil
        have hcl_eq : b'.nodes[finIdx].clause = ι.final := by
          have h1 := hfinCl
          have hfin_def : (ι.steps.getLast?.map InputStep.conclusion).getD ι.top = ι.final := by
            dsimp only [InputDeriv.final]; cases ι.steps.getLast? <;> rfl
          rw [List.getElem?_eq_getElem hfinLt, Option.map_some, hfin_def] at h1
          exact Option.some.inj h1
        rw [hget1, hcl_eq, hnil']
      have hreused_fin : ∀ i, (hi : i < nodesFin.length) →
          (∃ iL iR v cl, nodesFin[i] = .resolveNode iL iR v cl) →
          2 ≤ exactDAGOutdegree nodesFin i →
          ∃ m, ExactDAGAncestor nodesFin m i ∧
            ∃ ndm, nodesFin[m]? = some ndm ∧ exactNodeIsMerge nodesFin ndm := by
        intro i hi hrs hout
        have hi_lt : i < finIdx + 1 := by omega
        have hi_b' : i < b'.nodes.length := Nat.lt_of_lt_of_le hi_lt hfinLt
        have hout' : 2 ≤ exactDAGOutdegree b'.nodes i :=
          Nat.le_trans hout (exactDAGOutdegree_take_le b'.nodes (finIdx + 1) i)
        have hnd_eq : nodesFin[i] = b'.nodes[i] := by dsimp [nodesFin]; exact List.getElem_take
        rw [hnd_eq] at hrs
        obtain ⟨m, ndm, ha, hgetm, hmgm⟩ := b'.reusedOk i hi_b' hrs hout'
        have hm_le : m ≤ i := (exactDAGAncestor_le (fun j hj => by
          have hs := b'.valid j hj
          cases hnj : b'.nodes[j] with
          | axiomNode _ => trivial
          | resolveNode iL iR _ _ => rw [hnj] at hs; exact ⟨hs.1, hs.2.1⟩) ha).1
        have hm_lt_fin : m < finIdx + 1 := Nat.lt_of_le_of_lt hm_le hi_lt
        have hm_lt_b' : m < b'.nodes.length := Nat.lt_of_lt_of_le hm_lt_fin hfinLt
        have hndm_eq : b'.nodes[m] = ndm := by
          have hgm := hgetm; rw [List.getElem?_eq_getElem hm_lt_b'] at hgm; exact Option.some.inj hgm
        refine ⟨m, nowExactDAGAncestor_take b'.valid (finIdx + 1) hi_lt ha, ndm,
          by dsimp [nodesFin]; rw [List.getElem?_take_of_lt hm_lt_fin]; exact hgetm, ?_⟩
        rw [← hndm_eq]
        exact nowExactNodeIsMerge_take b'.valid hm_lt_fin hm_lt_b' (by rw [hndm_eq]; exact hmgm)
      have hnoW_fin : ∀ i, (hi : i < nodesFin.length) →
          exactNodeDependsX isW nodesFin i = false →
          (∃ iL iR v cl, nodesFin[i] = .resolveNode iL iR v cl) →
          exactDAGOutdegree nodesFin i ≤ 1 := by
        intro i hi hdx hrs
        have hi_lt : i < finIdx + 1 := by omega
        have hi_b' : i < b'.nodes.length := Nat.lt_of_lt_of_le hi_lt hfinLt
        have hnd_eq : nodesFin[i] = b'.nodes[i] := by dsimp [nodesFin]; exact List.getElem_take
        rw [hnd_eq] at hrs
        dsimp only [nodesFin] at hdx
        rw [exactNodeDependsX_take isW b'.nodes hi_lt] at hdx
        exact Nat.le_trans (exactDAGOutdegree_take_le b'.nodes (finIdx + 1) i)
          (b'.noWReused i hi_b' hdx hrs)
      refine ⟨⟨nodesFin, exactDAGNodesValid_take b'.valid (finIdx + 1), hne_fin, hlast_fin,
        hreused_fin⟩, ?_, hnoW_fin⟩
      have htake_cnt := dagCountP_mono_list (exactDAGNodeIsResolve (n := n)) b'.nodes (finIdx + 1)
      have hlen_map : ([ι].map InputDeriv.len).sum = ι.steps.length := by simp [InputDeriv.len]
      rw [hlen_map]
      exact Nat.le_trans htake_cnt hcnt_le
  | db, ι :: ι' :: rest, hne, b, hcnf_sub, hcov, hv, hnil => by
      dsimp only [inputStructBlocksValid] at hv
      obtain ⟨hval, hadm, hv_rest⟩ := hv
      classical
      by_cases hfin_cnf : ι.final ∈ cnf
      · have hcov2 : ∀ c ∈ db ++ [ι.final], IsNonTaut c → ∃ idx, (c, idx) ∈ b.dbMap := by
          intro c hc hnt
          rcases List.mem_append.mp hc with hdb | hfin_m
          · exact hcov c hdb hnt
          · rw [List.mem_singleton] at hfin_m; subst hfin_m
            exact hcov ι.final (hcnf_sub ι.final hfin_cnf hnt) hnt
        have hcnf_sub2 : ∀ c ∈ cnf, IsNonTaut c → c ∈ db ++ [ι.final] := fun c hc hnt =>
          List.mem_append_left _ (hcnf_sub c hc hnt)
        have hnil_rest : ((ι' :: rest).getLast (List.cons_ne_nil _ _)).final = [] := by
          simpa [List.getLast_cons] using hnil
        obtain ⟨π, hcnt, hnoW⟩ := compileBlocksNoWExec cnf isW P hmg hnoWBlock
          (db ++ [ι.final]) (ι' :: rest) (List.cons_ne_nil _ _) b hcnf_sub2 hcov2 hv_rest hnil_rest
        refine ⟨π, Nat.le_trans hcnt ?_, hnoW⟩
        have hsum : ((ι :: ι' :: rest).map InputDeriv.len).sum =
            ι.steps.length + ((ι' :: rest).map InputDeriv.len).sum := by simp [InputDeriv.len]
        rw [hsum]; omega
      · have htop_f : ι.top ∈ db.filter isNonTautBool :=
          List.mem_filter.mpr ⟨hval.1, isNonTautBool_iff.mpr hval.2.1⟩
        have hcov_f : ∀ c ∈ db.filter isNonTautBool, ∃ idx, (c, idx) ∈ b.dbMap := by
          intro c hc; rw [List.mem_filter] at hc
          exact hcov c hc.1 (isNonTautBool_iff.mp hc.2)
        let topSub := lookupNoWIdx b.dbMap hcov_f ι.top htop_f
        let topIdx := topSub.1
        have htop_mem := topSub.2
        have htop_spec := b.dbOk ι.top topIdx htop_mem
        have htop_cl : b.nodes[topIdx].clause = ι.top := by
          obtain ⟨nd, hlt, hget, hcl, _⟩ := htop_spec
          rw [List.getElem?_eq_getElem hlt] at hget; cases hget; exact hcl
        have hst_f : inputStepsValid (db.filter isNonTautBool) ι.top ι.steps :=
          inputStepsValid_filter_nonTaut_now hval.2.2
        have htip : topIdx ∈ b.dbMap.map Prod.snd ∨ exactDAGOutdegree b.nodes topIdx = 0 :=
          Or.inl (List.mem_map.mpr ⟨(ι.top, topIdx), htop_mem, rfl⟩)
        obtain ⟨b1, finIdx, hex1, hcnt1, hfinLt, hfinCl, _, hdb1_eq, hmg1, _, hnw1⟩ :=
          compileStepsNoW cnf isW (db.filter isNonTautBool) ι.top ι.steps b hcov_f hst_f
            topIdx htop_spec.choose_spec.1 htop_cl htip
        have hfin_cl : b1.nodes[finIdx].clause = ι.final := by
          have h1 := hfinCl
          have hfin_def : (ι.steps.getLast?.map InputStep.conclusion).getD ι.top = ι.final := by
            dsimp only [InputDeriv.final]; cases ι.steps.getLast? <;> rfl
          rw [List.getElem?_eq_getElem hfinLt, Option.map_some, hfin_def] at h1
          exact Option.some.inj h1
        have hfin_depX : exactNodeDependsX isW b1.nodes finIdx = true := by
          by_contra hnf
          have hnf' : exactNodeDependsX isW b1.nodes finIdx = false := Bool.eq_false_iff.mpr hnf
          obtain ⟨htop_nw, hsides_nw⟩ := hnw1 hnf'
          have htop_ax : ι.top ∈ cnf ∧ isWClauseBool isW ι.top = true := by
            obtain ⟨nd_t, hlt_t, hget_t, hcl_t, hdx_t, _⟩ := htop_spec
            rcases hdx_t with hdt | ⟨c0, hax⟩
            · rw [hdt] at htop_nw; cases htop_nw
            · have hnd_t : b.nodes[topIdx]'hlt_t = .axiomNode c0 :=
                Option.some.inj (by rw [← List.getElem?_eq_getElem hlt_t, hget_t, hax])
              have hv_t := b.valid topIdx hlt_t
              rw [hnd_t] at hv_t
              have hcl0 : c0 = ι.top := by
                rw [← htop_cl, hnd_t]; rfl
              subst hcl0
              have hq_b : b.nodes[topIdx]? = some (.axiomNode ι.top) := by
                rw [List.getElem?_eq_getElem hlt_t, hnd_t]
              rw [exactNodeDependsX_axiom isW b.nodes hq_b, Bool.not_eq_false'] at htop_nw
              exact ⟨hv_t.1, htop_nw⟩
          have hall_ax : ∀ c ∈ ι.top :: ι.steps.map InputStep.side,
              c ∈ cnf ∧ isWClauseBool isW c = true := by
            intro c hc
            rcases List.mem_cons.mp hc with rfl | hsm
            · exact htop_ax
            · obtain ⟨s, hs_m, rfl⟩ := List.mem_map.mp hsm
              obtain ⟨sIdx, hs_dbm, hs_nw, c0, hs_ax⟩ := hsides_nw s hs_m
              obtain ⟨nd_s, hlt_s, hs_get, hs_cl, _, _⟩ := b.dbOk s.side sIdx hs_dbm
              have hnd_s : b.nodes[sIdx]'hlt_s = .axiomNode c0 :=
                Option.some.inj (by rw [← List.getElem?_eq_getElem hlt_s, hs_ax])
              have hv_s := b.valid sIdx hlt_s
              rw [hnd_s] at hv_s
              have hcl0 : c0 = s.side := by
                rw [hs_ax] at hs_get
                cases Option.some.inj hs_get
                exact hs_cl
              subst hcl0
              rw [exactNodeDependsX_axiom isW b.nodes hs_ax, Bool.not_eq_false'] at hs_nw
              exact ⟨hv_s.1, hs_nw⟩
          exact hfin_cnf (hnoWBlock db ι hcnf_sub hval hadm htop_ax.2 hall_ax)
        let b2 : CompileNoWBuild cnf isW := {
          nodes := b1.nodes
          valid := b1.valid
          dbMap := (ι.final, finIdx) :: b1.dbMap
          dbOk := fun c' idx' hm => by
            rcases List.mem_cons.mp hm with heq | hm1
            · cases heq
              refine ⟨b1.nodes[finIdx], hfinLt, List.getElem?_eq_getElem hfinLt, hfin_cl,
                Or.inl hfin_depX, fun _ => hmg1 (hmg db ι hval hadm)⟩
            · exact b1.dbOk c' idx' hm1
          noWReused := b1.noWReused
          reusedOk := b1.reusedOk }
        have hcov2 : ∀ c ∈ db ++ [ι.final], IsNonTaut c → ∃ idx, (c, idx) ∈ b2.dbMap := by
          intro c hc hnt
          rcases List.mem_append.mp hc with hdb | hfin_m
          · obtain ⟨idx, hidx⟩ := hcov c hdb hnt
            have h1 : (c, idx) ∈ b1.dbMap := by rw [hdb1_eq]; exact hidx
            exact ⟨idx, List.mem_cons_of_mem _ h1⟩
          · obtain rfl := List.mem_singleton.mp hfin_m
            exact ⟨finIdx, List.mem_cons_self⟩
        have hcnf_sub2 : ∀ c ∈ cnf, IsNonTaut c → c ∈ db ++ [ι.final] := fun c hc hnt =>
          List.mem_append_left _ (hcnf_sub c hc hnt)
        have hnil_rest : ((ι' :: rest).getLast (List.cons_ne_nil _ _)).final = [] := by
          simpa [List.getLast_cons] using hnil
        obtain ⟨π, hcnt, hnoW⟩ := compileBlocksNoWExec cnf isW P hmg hnoWBlock
          (db ++ [ι.final]) (ι' :: rest) (List.cons_ne_nil _ _) b2 hcnf_sub2 hcov2 hv_rest hnil_rest
        refine ⟨π, ?_, hnoW⟩
        have hsum : ((ι :: ι' :: rest).map InputDeriv.len).sum =
            ι.steps.length + ((ι' :: rest).map InputDeriv.len).sum := by simp [InputDeriv.len]
        rw [hsum, ← Nat.add_assoc]
        exact Nat.le_trans hcnt (Nat.add_le_add_right hcnt1 _)

/-- Compile an `InputStructRefutation P cnf` whose pure `W`-axiom blocks can only derive initial
axioms (`ι.final ∈ cnf`) into an `ExactGeneralRMADAG cnf` with `resolveCount ≤ π.deriv.size` and
`NoWReuse` (`exactDAGOutdegree ≤ 1` for every `W`-only derived node). -/
theorem inputStructRefutation_to_exactGeneralRMADAG_noWReuse {n : Nat} {cnf : CNF n}
    (isW : Fin n → Bool) {P : List (Clause n) → InputDeriv n → Prop}
    (hmg : ∀ db ι, ι.ValidFrom db → P db ι → ι.HasMerge)
    (hnoWBlock : ∀ db ι, (∀ c ∈ cnf, IsNonTaut c → c ∈ db) → ι.ValidFrom db → P db ι →
      isWClauseBool isW ι.top = true →
      (∀ c ∈ ι.top :: ι.steps.map InputStep.side, c ∈ cnf ∧ isWClauseBool isW c = true) →
      ι.final ∈ cnf)
    (π : InputStructRefutation P cnf) :
    ∃ π' : ExactGeneralRMADAG cnf,
      exactDAGResolveCount π' ≤ π.deriv.size ∧
      ∀ j, (hj : j < π'.nodes.length) → exactNodeDependsX isW π'.nodes j = false →
        (∃ iL iR v cl, π'.nodes[j] = .resolveNode iL iR v cl) →
        exactDAGOutdegree π'.nodes j ≤ 1 := by
  let init := compileInitNoW cnf isW (cnf.filter isNonTautBool) (fun c hc => by
    rw [List.mem_filter] at hc; exact ⟨hc.1, isNonTautBool_iff.mp hc.2⟩)
  have hcov : ∀ c ∈ cnf, IsNonTaut c → ∃ idx, (c, idx) ∈ init.1.dbMap := fun c hc hnt =>
    init.2.2 c (List.mem_filter.mpr ⟨hc, isNonTautBool_iff.mpr hnt⟩)
  obtain ⟨π', hcnt, hnoW⟩ := compileBlocksNoWExec cnf isW P hmg hnoWBlock cnf π.deriv.blocks
    π.nonempty init.1 (fun c hc _ => hc) hcov π.valid π.refuted
  refine ⟨π', ?_, hnoW⟩
  dsimp only [exactDAGResolveCount, InputStructDeriv.size]
  rw [init.2.1, Nat.zero_add] at hcnt
  exact hcnt

/-- Prunes any `NoWReuse` `ExactGeneralRMADAG cnf`, preserving `NoWReuse`, `resolveCount`, and
`length ≤ 2 * resolveCount + 1`. -/
theorem exactGeneralRMADAG_prune_noWReuse {n : Nat} {cnf : CNF n} (isW : Fin n → Bool)
    (π : ExactGeneralRMADAG cnf)
    (hnoW : ∀ j, (hj : j < π.nodes.length) → exactNodeDependsX isW π.nodes j = false →
      (∃ iL iR v cl, π.nodes[j] = .resolveNode iL iR v cl) →
      exactDAGOutdegree π.nodes j ≤ 1) :
    ∃ π' : ExactGeneralRMADAG cnf,
      exactDAGResolveCount π' ≤ exactDAGResolveCount π ∧
      π'.nodes.length ≤ 2 * exactDAGResolveCount π' + 1 ∧
      ∀ j, (hj : j < π'.nodes.length) → exactNodeDependsX isW π'.nodes j = false →
        (∃ iL iR v cl, π'.nodes[j] = .resolveNode iL iR v cl) →
        exactDAGOutdegree π'.nodes j ≤ 1 := by
  let target := π.nodes.length - 1
  have hlen_pos : 0 < π.nodes.length := List.length_pos_of_ne_nil π.nonempty
  have ht_lt : target < π.nodes.length := by dsimp [target]; omega
  let pNodes := exactDAGPruneToAncestors π.nodes target
  have hspec := prunePrefix_spec π.valid isW target (target + 1) (by dsimp [target]; omega)
  have ht_anc : exactNodeIsAncestor π.nodes target target = true :=
    (exactNodeIsAncestor_iff π.valid target target).mpr (.refl target ht_lt)
  have hp_len : pNodes.length = pruneRemap π.nodes target target + 1 := by
    dsimp only [pNodes, exactDAGPruneToAncestors]
    rw [prunePrefix_length, pruneRemap_succ, ht_anc]; rfl
  have hp_ne : pNodes ≠ [] := fun h => by rw [h] at hp_len; cases hp_len
  have hlast_p : pNodes.length - 1 = pruneRemap π.nodes target target := by omega
  have hp_last : (pNodes.getLast hp_ne).clause = [] := by
    have hp_lt : pNodes.length - 1 < pNodes.length := by omega
    have hget : pNodes[pNodes.length - 1]? =
        some (pruneNode π.nodes target (π.nodes[target]'ht_lt)) := by
      rw [hlast_p]; dsimp only [pNodes, exactDAGPruneToAncestors]
      rw [prunePrefix_getElem? π.nodes target (target + 1) target (by omega)
        (Nat.lt_succ_self target) ht_anc, List.getElem?_eq_getElem ht_lt]; rfl
    have hnd : pNodes[pNodes.length - 1]'hp_lt =
        pruneNode π.nodes target (π.nodes[target]'ht_lt) :=
      Option.some.inj (by rw [← List.getElem?_eq_getElem hp_lt, hget])
    have hcl_pr : (pruneNode π.nodes target (π.nodes[target]'ht_lt)).clause =
        (π.nodes[target]'ht_lt).clause := by cases π.nodes[target]'ht_lt <;> rfl
    have hcl_last : (π.nodes[target]'ht_lt).clause = [] := by
      simpa [target, List.getLast_eq_getElem] using π.last_nil
    rw [List.getLast_eq_getElem hp_ne, hnd, hcl_pr, hcl_last]
  have hp_anc : ∀ u' < pNodes.length, ExactDAGAncestor pNodes u' (pNodes.length - 1) := by
    intro u' hu'
    obtain ⟨u, _, hua, rfl⟩ := prunePrefix_mem_exists π.nodes target (target + 1) u' hu'
    rw [hlast_p]
    exact exactDAGPrune_ancestor_forward π.valid target ht_lt
      ((exactNodeIsAncestor_iff π.valid u target).mp hua) ht_anc
  have hp_reused : ∀ u', (hu' : u' < pNodes.length) →
      (∃ iL' iR' v' c', pNodes[u'] = .resolveNode iL' iR' v' c') →
      2 ≤ exactDAGOutdegree pNodes u' →
      ∃ m', ExactDAGAncestor pNodes m' u' ∧
        ∃ nd', pNodes[m']? = some nd' ∧ exactNodeIsMerge pNodes nd' := by
    intro u' hu' hres' hdeg'
    obtain ⟨u, hu_u1, hua, hu'_eq⟩ := prunePrefix_mem_exists π.nodes target (target + 1) u' hu'
    subst hu'_eq
    have hu_lt : u < π.nodes.length := by omega
    have hp_u : pNodes[pruneRemap π.nodes target u]? =
        some (pruneNode π.nodes target (π.nodes[u]'hu_lt)) := by
      dsimp only [pNodes, exactDAGPruneToAncestors]
      rw [prunePrefix_getElem? π.nodes target (target + 1) u (by omega) hu_u1 hua,
        List.getElem?_eq_getElem hu_lt]; rfl
    have hp_eq : pNodes[pruneRemap π.nodes target u]'hu' =
        pruneNode π.nodes target (π.nodes[u]'hu_lt) :=
      Option.some.inj (by rw [← List.getElem?_eq_getElem hu', hp_u])
    have hres_u : ∃ iL iR v c, π.nodes[u] = .resolveNode iL iR v c := by
      obtain ⟨iL', iR', v', c', hpe⟩ := hres'
      rw [hp_eq] at hpe
      cases hnu : π.nodes[u] with
      | axiomNode _ => rw [hnu] at hpe; cases hpe
      | resolveNode a b v c => exact ⟨a, b, v, c, rfl⟩
    have hdeg_u : 2 ≤ exactDAGOutdegree π.nodes u :=
      Nat.le_trans hdeg' (Nat.le_trans
        (prunePrefix_outdegree π.valid isW target (target + 1) (by omega) u hu_u1 hua)
        (exactDAGOutdegree_take_le π.nodes (target + 1) u))
    obtain ⟨m, hm_anc, nd, hm_q, hm_merge⟩ := π.reused_has_merge_ancestor u hu_lt hres_u hdeg_u
    have hm_t : exactNodeIsAncestor π.nodes m target = true :=
      (exactNodeIsAncestor_iff π.valid m target).mpr
        (exactDAGAncestor_trans hm_anc ((exactNodeIsAncestor_iff π.valid u target).mp hua))
    have hm_le : m ≤ target := (exactDAGAncestor_le (fun j hj => by
      have hsj := π.valid j hj
      cases hnd : π.nodes[j] with
      | axiomNode _ => trivial
      | resolveNode _ _ _ _ => rw [hnd] at hsj; exact ⟨hsj.1, hsj.2.1⟩)
        ((exactNodeIsAncestor_iff π.valid m target).mp hm_t)).1
    have hm_lt : m < π.nodes.length := Nat.lt_of_le_of_lt hm_le ht_lt
    refine ⟨pruneRemap π.nodes target m,
      exactDAGPrune_ancestor_forward π.valid target ht_lt hm_anc hua,
      pruneNode π.nodes target nd, ?_, ?_⟩
    · dsimp only [pNodes, exactDAGPruneToAncestors]
      rw [prunePrefix_getElem? π.nodes target (target + 1) m (by omega) (by omega) hm_t, hm_q]; rfl
    · cases hnd_m : nd with
      | axiomNode _ => rw [hnd_m] at hm_merge; cases hm_merge
      | resolveNode iL iR v c =>
          rw [hnd_m] at hm_merge
          obtain ⟨nL, nR, hnL, hnR, hmp⟩ := hm_merge
          have hsm := π.valid m hm_lt
          have hme : π.nodes[m] = .resolveNode iL iR v c :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hm_lt, hm_q, hnd_m])
          rw [hme] at hsm
          have hmt_anc := (exactNodeIsAncestor_iff π.valid m target).mp hm_t
          have hm_qr : π.nodes[m]? = some (.resolveNode iL iR v c) := by rw [hm_q, hnd_m]
          have haL : exactNodeIsAncestor π.nodes iL target = true :=
            (exactNodeIsAncestor_iff π.valid iL target).mpr
              (exactDAGAncestor_trans (.stepL hm_lt hm_qr (.refl iL (Nat.lt_trans hsm.1 hm_lt)))
                hmt_anc)
          have haR : exactNodeIsAncestor π.nodes iR target = true :=
            (exactNodeIsAncestor_iff π.valid iR target).mpr
              (exactDAGAncestor_trans (.stepR hm_lt hm_qr (.refl iR (Nat.lt_trans hsm.2.1 hm_lt)))
                hmt_anc)
          have hgetL : pNodes[pruneRemap π.nodes target iL]? =
              some (pruneNode π.nodes target nL) := by
            dsimp only [pNodes, exactDAGPruneToAncestors]
            rw [prunePrefix_getElem? π.nodes target (target + 1) iL (by omega) (by omega) haL,
              hnL]; rfl
          have hgetR : pNodes[pruneRemap π.nodes target iR]? =
              some (pruneNode π.nodes target nR) := by
            dsimp only [pNodes, exactDAGPruneToAncestors]
            rw [prunePrefix_getElem? π.nodes target (target + 1) iR (by omega) (by omega) haR,
              hnR]; rfl
          have hclL : (pruneNode π.nodes target nL).clause = nL.clause := by cases nL <;> rfl
          have hclR : (pruneNode π.nodes target nR).clause = nR.clause := by cases nR <;> rfl
          dsimp only [pruneNode, exactNodeIsMerge]
          refine ⟨pruneNode π.nodes target nL, pruneNode π.nodes target nR, hgetL, hgetR, ?_⟩
          rw [hclL, hclR]; exact hmp
  let π' : ExactGeneralRMADAG cnf := ⟨pNodes, hspec.1, hp_ne, hp_last, hp_reused⟩
  have hp_noW : ∀ u', (hu' : u' < π'.nodes.length) → exactNodeDependsX isW π'.nodes u' = false →
      (∃ iL' iR' v' c', π'.nodes[u'] = .resolveNode iL' iR' v' c') →
      exactDAGOutdegree π'.nodes u' ≤ 1 := by
    intro u' hu' hdx hres'
    obtain ⟨u, hu_u1, hua, hu'_eq⟩ := prunePrefix_mem_exists π.nodes target (target + 1) u' hu'
    subst hu'_eq
    have hu_lt : u < π.nodes.length := by omega
    have hdx_u : exactNodeDependsX isW π.nodes u = false := by
      have heq := hspec.2.2.2 u hu_u1 hua
      rw [show prunePrefix π.nodes target (target + 1) = π'.nodes from rfl] at heq
      rw [← heq]; exact hdx
    have hp_u : pNodes[pruneRemap π.nodes target u]? =
        some (pruneNode π.nodes target (π.nodes[u]'hu_lt)) := by
      dsimp only [pNodes, exactDAGPruneToAncestors]
      rw [prunePrefix_getElem? π.nodes target (target + 1) u (by omega) hu_u1 hua,
        List.getElem?_eq_getElem hu_lt]; rfl
    have hp_eq : pNodes[pruneRemap π.nodes target u]'hu' =
        pruneNode π.nodes target (π.nodes[u]'hu_lt) :=
      Option.some.inj (by rw [← List.getElem?_eq_getElem hu', hp_u])
    have hres_u : ∃ iL iR v c, π.nodes[u] = .resolveNode iL iR v c := by
      obtain ⟨iL', iR', v', c', hpe⟩ := hres'
      change pNodes[pruneRemap π.nodes target u]'hu' = .resolveNode iL' iR' v' c' at hpe
      rw [hp_eq] at hpe
      cases hnu : π.nodes[u] with
      | axiomNode _ => rw [hnu] at hpe; cases hpe
      | resolveNode a b v c => exact ⟨a, b, v, c, rfl⟩
    exact Nat.le_trans
      (prunePrefix_outdegree π.valid isW target (target + 1) (by omega) u hu_u1 hua)
      (Nat.le_trans (exactDAGOutdegree_take_le π.nodes (target + 1) u) (hnoW u hu_lt hdx_u hres_u))
  refine ⟨π', ?_, exactDAG_pruned_length_le hp_ne hspec.1 hp_anc, hp_noW⟩
  dsimp only [exactDAGResolveCount, π']
  exact Nat.le_trans hspec.2.1 (dagCountP_mono_list _ π.nodes (target + 1))

/-! ## Section 3: `ChoiceVec` Restriction (`Lemma 5.5`) & `SubstWPres` Pruning (`Lemma 5.6`) -/

/-- List of distinct `W`-block indices `j : Fin k` mentioned in extended clause `c`. -/
def wBlocksOfClauseExt (k m n extra : Nat) (hasTail : Bool) (hn : 0 < n)
    (c : Clause (extNumVars k m n hasTail extra)) : List (Fin k) :=
  (List.finRange k).filter (fun j =>
    c.any (fun lt => decide (wBlockExtOf? k m n hasTail extra hn lt.var = some j)))

/-- Number of distinct `W`-blocks mentioned in extended clause `c`. -/
def wBlockCountExt (k m n extra : Nat) (hasTail : Bool) (hn : 0 < n)
    (c : Clause (extNumVars k m n hasTail extra)) : Nat :=
  (wBlocksOfClauseExt k m n extra hasTail hn c).length

private theorem mem_wBlocksOfClauseExt_iff {k m n extra : Nat} {hasTail : Bool} (hn : 0 < n)
    {c : Clause (extNumVars k m n hasTail extra)} {j : Fin k} :
    j ∈ wBlocksOfClauseExt k m n extra hasTail hn c ↔
      ∃ lt ∈ c, wBlockExtOf? k m n hasTail extra hn lt.var = some j := by
  unfold wBlocksOfClauseExt
  simp only [List.mem_filter, List.mem_finRange, true_and, List.any_eq_true, decide_eq_true_eq]

private theorem wBlocksOfClauseExt_nodup (k m n extra : Nat) (hasTail : Bool) (hn : 0 < n)
    (c : Clause (extNumVars k m n hasTail extra)) :
    (wBlocksOfClauseExt k m n extra hasTail hn c).Nodup :=
  List.Nodup.filter _ (List.nodup_finRange k)

private theorem starPrefix_full_ext : ∀ {l : Nat} (v : ChoiceVec l), starPrefix v l = v.starCount
  | 0, .nil => rfl
  | _ + 1, .cons c r => by
      have ih := starPrefix_full_ext r
      have htl : (ChoiceVec.cons c r).toList = c :: r.toList := rfl
      have hsc : (ChoiceVec.cons c r).starCount =
          (if c.1 < 2 then 1 else 0) + r.starCount := rfl
      unfold starPrefix; rw [htl, hsc, List.take_succ_cons, List.filter_cons]
      by_cases hc : c.1 < 2 <;> simp [hc, starPrefix] at ih ⊢ <;> omega

private theorem choiceVec_toList_len_ext : ∀ {l : Nat} (v : ChoiceVec l), v.toList.length = l
  | 0, .nil => rfl
  | _ + 1, .cons _ r => congrArg (· + 1) (choiceVec_toList_len_ext r)

private theorem choiceVec_toList_get_ext : ∀ {l : Nat} (v : ChoiceVec l) (j : Fin l),
    v.toList[j.1]'((choiceVec_toList_len_ext v).symm ▸ j.2) = v.get j
  | _ + 1, .cons _ _, ⟨0, _⟩ => rfl
  | _ + 1, .cons _ r, ⟨j + 1, hj⟩ => choiceVec_toList_get_ext r ⟨j, Nat.lt_of_succ_lt_succ hj⟩

private theorem starPrefix_succ_ext {l : Nat} (v : ChoiceVec l) {j : Nat} (hj : j < l) :
    starPrefix v (j + 1) = starPrefix v j + if (v.get ⟨j, hj⟩).1 < 2 then 1 else 0 := by
  have hlen : v.toList.length = l := choiceVec_toList_len_ext v
  have hget : v.toList[j]'(hlen.symm ▸ hj) = v.get ⟨j, hj⟩ :=
    choiceVec_toList_get_ext v ⟨j, hj⟩
  unfold starPrefix
  rw [List.take_add_one, List.getElem?_eq_getElem (hlen.symm ▸ hj), Option.toList_some,
    List.filter_append, List.length_append, List.filter_singleton, hget]
  by_cases hc : (v.get ⟨j, hj⟩).1 < 2 <;> simp [hc]

private theorem starPrefix_mono_ext {l : Nat} (v : ChoiceVec l) {j₁ j₂ : Nat} (hle : j₁ ≤ j₂) :
    starPrefix v j₁ ≤ starPrefix v j₂ := by
  induction j₂ with
  | zero => rw [show j₁ = 0 by omega]
  | succ j₂ ih =>
      by_cases hlt : j₁ ≤ j₂
      · refine Nat.le_trans (ih hlt) ?_
        by_cases hj : j₂ < l
        · rw [starPrefix_succ_ext v hj]; exact Nat.le_add_right _ _
        · have hlen := choiceVec_toList_len_ext v
          unfold starPrefix
          rw [List.take_of_length_le (by rw [hlen]; omega),
            List.take_of_length_le (by rw [hlen]; omega)]
      · rw [show j₁ = j₂ + 1 by omega]

private theorem starPrefix_le_starCount_ext {l : Nat} (v : ChoiceVec l) (j : Nat) :
    starPrefix v j ≤ v.starCount := by
  rw [← starPrefix_full_ext v]
  by_cases hj : j ≤ l
  · exact starPrefix_mono_ext v hj
  · have hlen := choiceVec_toList_len_ext v
    unfold starPrefix
    rw [List.take_of_length_le (by rw [hlen]; omega), List.take_of_length_le (by rw [hlen])]

private theorem starPrefix_lt_of_star_ext {l : Nat} (v : ChoiceVec l) {j : Nat} (hj : j < l)
    (hs : (v.get ⟨j, hj⟩).1 < 2) : starPrefix v j < v.starCount := by
  have hs1 : starPrefix v (j + 1) = starPrefix v j + 1 := by
    rw [starPrefix_succ_ext v hj]; simp [hs]
  have hle := starPrefix_le_starCount_ext v (j + 1)
  omega

private theorem starPrefix_inj_ext {l : Nat} (v : ChoiceVec l) {j₁ j₂ : Nat}
    (hj₁ : j₁ < l) (hj₂ : j₂ < l) (hs₁ : (v.get ⟨j₁, hj₁⟩).1 < 2)
    (hs₂ : (v.get ⟨j₂, hj₂⟩).1 < 2) (heq : starPrefix v j₁ = starPrefix v j₂) : j₁ = j₂ := by
  by_cases hlt1 : j₁ < j₂
  · have h1 := starPrefix_succ_ext v hj₁; simp only [hs₁, ↓reduceIte] at h1
    have hm := starPrefix_mono_ext v (show j₁ + 1 ≤ j₂ by omega); omega
  · by_cases hlt2 : j₂ < j₁
    · have h2 := starPrefix_succ_ext v hj₂; simp only [hs₂, ↓reduceIte] at h2
      have hm := starPrefix_mono_ext v (show j₂ + 1 ≤ j₁ by omega); omega
    · omega

private theorem stepCnt_succ_ext {l : Nat} (v : ChoiceVec l) (hl : 0 < l) (i : Nat) :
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
    rw [hdiv, hrm, starPrefix_succ_ext v hmod]; omega
  · have hm_eq : i % l + 1 = l := by omega
    have hdm := Nat.div_add_mod i l
    have heq : i + 1 = (i / l + 1) * l := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ l]; omega
    have hdiv : (i + 1) / l = i / l + 1 := by rw [heq, Nat.mul_div_left _ hl]
    have hrm : (i + 1) % l = 0 := by rw [heq, Nat.mul_mod_left]
    rw [hdiv, hrm, show starPrefix v 0 = 0 from rfl, Nat.add_mul, Nat.one_mul]
    have hfl := starPrefix_full_ext v
    have hm1 := starPrefix_succ_ext v hmod
    rw [hm_eq, hfl] at hm1
    omega

private theorem stepCnt_mono_ext {l : Nat} (v : ChoiceVec l) (hl : 0 < l) {i₁ i₂ : Nat}
    (hle : i₁ ≤ i₂) : stepCnt v i₁ ≤ stepCnt v i₂ := by
  induction i₂ with
  | zero => rw [show i₁ = 0 by omega]
  | succ i₂ ih =>
      by_cases hlt : i₁ ≤ i₂
      · exact Nat.le_trans (ih hlt) (by rw [stepCnt_succ_ext v hl]; exact Nat.le_add_right _ _)
      · rw [show i₁ = i₂ + 1 by omega]

private theorem choiceRhoExt_xBound {l m : Nat} (v : ChoiceVec l) (hl : 0 < l) (hm : 0 < m)
    {r : Nat} (hr : r < m * l - 1) (hpos : 0 < stepCnt v (r + 1)) :
    stepCnt v (r + 1) - 1 < xVarCount v.starCount m (choiceHasTail v hl) := by
  have hle_last := stepCnt_mono_ext v hl (show r + 1 ≤ m * l - 1 by omega)
  have hml_pos : 0 < m * l := Nat.mul_pos hm hl
  have hstep_end := stepCnt_succ_ext v hl (m * l - 1)
  have stepCnt_mul_e : stepCnt v (m * l) = m * v.starCount := by
    unfold stepCnt; rw [Nat.mul_div_left _ hl, Nat.mul_mod_left]; rfl
  rw [show m * l - 1 + 1 = m * l by omega, stepCnt_mul_e] at hstep_end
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

/-- Syntactic restriction `ρ_v` on `ExtChainCNF` induced by `v : ChoiceVec l` and `spec : ExtSpec`,
preserving `*`-block `w_{j, q}` and `extra j e` injectively and assigning non-`*` blocks using
`spec.trueAssign` / `spec.falseAssign`. -/
def choiceRhoExt {l m n extra extraMinQ : Nat} (spec : ExtSpec extra extraMinQ)
    (v : ChoiceVec l) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) :
    Fin (extNumVars l m n false extra) →
      Sum (Fin (extNumVars v.starCount m n (choiceHasTail v hl) extra)) Bool := fun u =>
  if hu : u.1 < xVarCount l m false then
    let c := stepCnt v (u.1 + 1)
    if hc0 : c = 0 then .inr true
    else .inl (xVarExtIdx (c - 1) (choiceRhoExt_xBound v hl hm (by
      simpa [xVarCount] using hu) (Nat.pos_of_ne_zero hc0)))
  else
    let off := u.1 - xVarCount l m false
    let j := off / (n + extra)
    let r := off % (n + extra)
    have hj : j < l := by
      have := u.2; unfold extNumVars at this
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < n + extra)).mpr (by omega)
    let cj := v.get ⟨j, hj⟩
    let isTrueBlock := decide (cj.1 = 3)
    if hr : r < n then
      if hcs : cj.1 < 2 then
        .inl (wVarExtIdx ⟨starPrefix v j, starPrefix_lt_of_star_ext v hj hcs⟩ ⟨r, hr⟩)
      else .inr isTrueBlock
    else
      let e := r - n
      have he : e < extra := by
        have hrm : r < n + extra := Nat.mod_lt _ (by omega : 0 < n + extra)
        omega
      if hcs : cj.1 < 2 then
        .inl (extraVarExtIdx ⟨starPrefix v j, starPrefix_lt_of_star_ext v hj hcs⟩ ⟨e, he⟩)
      else .inr (if isTrueBlock then spec.trueAssign ⟨e, he⟩ else spec.falseAssign ⟨e, he⟩)

private theorem clauseRestrictBool_eq_some_of_map_h {n n' : Nat}
    {ρ : Fin n → Sum (Fin n') Bool} {c : Clause n} {c' : Clause n'}
    (hnd : c'.Nodup) (hnt : IsNonTaut c')
    (hmap : ((c.map (substLit ρ)).any (fun r => decide (r = .inr true))) = false)
    (hlits : ((c.map (substLit ρ)).filterMap (Sum.elim some (fun _ => none))) = c') :
    clauseRestrictBool ρ c = some c' := by
  have hdedup : ∀ xs : List (Lit n'), xs.Nodup → dedupLits xs = xs := by
    intro xs hx; induction xs with
    | nil => rfl
    | cons x xs ih =>
        rw [List.nodup_cons] at hx
        have hmb : memBool x xs = false :=
          Bool.eq_false_iff.mpr fun h => hx.1 ((dagMemBool_eq_true x xs).mp h)
        dsimp only [dedupLits]; rw [hmb]
        simp only [Bool.false_eq_true, ↓reduceIte, ih hx.2]
  have hc_fm : ∀ (f : Sum (Lit n') Bool → Option (Lit n')),
      (∀ r, f r = Sum.elim some (fun _ => none) r) →
      dedupLits ((c.map (substLit ρ)).filterMap f) = c' := fun f hf => by
    have hfeq : f = Sum.elim some (fun _ => none) := funext hf
    rw [hfeq, hlits, hdedup c' hnd]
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

private theorem choiceRhoExt_xVarIdx {l m n extra extraMinQ : Nat}
    (spec : ExtSpec extra extraMinQ) (v : ChoiceVec l) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    {r : Nat} (hr : r < xVarCount l m false) :
    choiceRhoExt spec v hl hm hn (xVarExtIdx r hr) =
      if hc0 : stepCnt v (r + 1) = 0 then .inr true
      else .inl (xVarExtIdx (stepCnt v (r + 1) - 1) (choiceRhoExt_xBound v hl hm (by
        simpa [xVarCount] using hr) (Nat.pos_of_ne_zero hc0))) := by
  unfold choiceRhoExt xVarExtIdx; simp only [hr, ↓reduceDIte]

private theorem choiceRhoExt_wVarIdx {l m n extra extraMinQ : Nat}
    (spec : ExtSpec extra extraMinQ) (v : ChoiceVec l) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    (j : Fin l) (q : Fin n) :
    choiceRhoExt spec v hl hm hn (wVarExtIdx j q) =
      if hcs : (v.get j).1 < 2 then
        .inl (wVarExtIdx ⟨starPrefix v j.1, starPrefix_lt_of_star_ext v j.2 hcs⟩ q)
      else .inr (decide ((v.get j).1 = 3)) := by
  unfold choiceRhoExt wVarExtIdx
  have hge : ¬ xVarCount l m false + j.1 * (n + extra) + q.1 < xVarCount l m false := by omega
  have hoff : xVarCount l m false + j.1 * (n + extra) + q.1 - xVarCount l m false =
      q.1 + j.1 * (n + extra) := by omega
  have hpos : 0 < n + extra := by omega
  have hdiv : (q.1 + j.1 * (n + extra)) / (n + extra) = j.1 := by
    rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hmod : (q.1 + j.1 * (n + extra)) % (n + extra) = q.1 := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  simp only [hge, ↓reduceDIte, hoff, hdiv, hmod, q.2]

private theorem choiceRhoExt_extraVarIdx {l m n extra extraMinQ : Nat}
    (spec : ExtSpec extra extraMinQ) (v : ChoiceVec l) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    (j : Fin l) (e : Fin extra) :
    choiceRhoExt spec v hl hm hn (extraVarExtIdx j e) =
      if hcs : (v.get j).1 < 2 then
        .inl (extraVarExtIdx ⟨starPrefix v j.1, starPrefix_lt_of_star_ext v j.2 hcs⟩ e)
      else .inr (if decide ((v.get j).1 = 3) then spec.trueAssign e else spec.falseAssign e) := by
  unfold choiceRhoExt extraVarExtIdx
  have hge : ¬ xVarCount l m false + j.1 * (n + extra) + n + e.1 < xVarCount l m false := by
    omega
  have hoff : xVarCount l m false + j.1 * (n + extra) + n + e.1 - xVarCount l m false =
      (n + e.1) + j.1 * (n + extra) := by omega
  have hpos : 0 < n + extra := by omega
  have hdiv : ((n + e.1) + j.1 * (n + extra)) / (n + extra) = j.1 := by
    rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hmod : ((n + e.1) + j.1 * (n + extra)) % (n + extra) = n + e.1 := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hnle : ¬ n + e.1 < n := by omega
  simp only [hge, ↓reduceDIte, hoff, hdiv, hmod, hnle, show n + e.1 - n = e.1 by omega]

private theorem list_filterMap_len_le {α β : Type} (f : α → Option β) :
    ∀ xs : List α, (xs.filterMap f).length ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
      have ih := list_filterMap_len_le f xs
      dsimp only [List.filterMap_cons]
      cases f x <;> simp <;> omega

private theorem nodup_len_le_sub {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l₂, hnd, hsub => by
      rw [List.nodup_cons] at hnd
      have ha : a ∈ l₂ := hsub a List.mem_cons_self
      have hsub' : ∀ x ∈ as, x ∈ l₂.erase a := fun x hx =>
        (List.mem_erase_of_ne (fun (h : x = a) => hnd.1 (h ▸ hx))).mpr
          (hsub x (List.mem_cons_of_mem _ hx))
      have ih := nodup_len_le_sub as (l₂.erase a) hnd.2 hsub'
      have hlen : (l₂.erase a).length + 1 = l₂.length := by
        rw [List.length_erase_of_mem ha]
        have := List.length_pos_of_mem ha; omega
      rw [List.length_cons]; omega

/-- `choiceRhoExt` never increases `wBlockCountExt` on surviving clauses. -/
theorem wBlockCountExt_choiceRhoExt_le {l m n extra extraMinQ : Nat}
    (spec : ExtSpec extra extraMinQ) (v : ChoiceVec l) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    {c : Clause (extNumVars l m n false extra)}
    {c' : Clause (extNumVars v.starCount m n (choiceHasTail v hl) extra)}
    (hc' : clauseRestrictBool (choiceRhoExt spec v hl hm hn) c = some c') :
    wBlockCountExt v.starCount m n extra (choiceHasTail v hl) hn c' ≤
      wBlockCountExt l m n extra false hn c := by
  let kept : List (Fin v.starCount) :=
    (wBlocksOfClauseExt l m n extra false hn c).filterMap fun j =>
      if hcs : (v.get j).1 < 2 then some ⟨starPrefix v j.1, starPrefix_lt_of_star_ext v j.2 hcs⟩
      else none
  have hsub : ∀ j' ∈ wBlocksOfClauseExt v.starCount m n extra (choiceHasTail v hl) hn c',
      j' ∈ kept := by
    intro j' hj'
    obtain ⟨lt', hlt', hwb'⟩ := (mem_wBlocksOfClauseExt_iff hn).mp hj'
    obtain ⟨lt, hlt, hsl⟩ := (mem_clauseRestrict_iff hc' lt').mp hlt'
    have hv' : ∃ v', choiceRhoExt spec v hl hm hn lt.var = .inl v' ∧ lt' = ⟨v', lt.sign⟩ := by
      dsimp only [substLit] at hsl
      cases hv : choiceRhoExt spec v hl hm hn lt.var <;> rw [hv] at hsl
      · exact ⟨_, rfl, (Sum.inl.inj hsl).symm⟩
      · cases hsl
    obtain ⟨v', hv', hlt'_eq⟩ := hv'
    have hw_v' : isWExtVar v' = true := by
      rw [hlt'_eq] at hwb'; dsimp only at hwb'
      by_cases hge : xVarCount v.starCount m (choiceHasTail v hl) ≤ v'.1
      · exact decide_eq_true hge
      · exfalso; simp [wBlockExtOf?, hge] at hwb'
    have hge : ¬ lt.var.1 < xVarCount l m false := by
      intro hlt_x
      have hx_eq : choiceRhoExt spec v hl hm hn lt.var =
          choiceRhoExt spec v hl hm hn (xVarExtIdx lt.var.1 hlt_x) := rfl
      rw [hx_eq, choiceRhoExt_xVarIdx] at hv'
      by_cases hc0 : stepCnt v (lt.var.1 + 1) = 0
      · simp only [hc0, ↓reduceDIte] at hv'; cases hv'
      · simp only [hc0, ↓reduceDIte] at hv'
        have hv_inj := Sum.inl.inj hv'
        rw [← hv_inj] at hw_v'
        dsimp [isWExtVar, xVarExtIdx] at hw_v'
        have hw0 := of_decide_eq_true hw_v'
        have hb0 := choiceRhoExt_xBound v hl hm (by simpa [xVarCount] using hlt_x)
          (Nat.pos_of_ne_zero hc0)
        omega
    let off := lt.var.1 - xVarCount l m false
    have hj_lt : off / (n + extra) < l := by
      have := lt.var.2; unfold extNumVars at this
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < n + extra)).mpr (by omega)
    let j : Fin l := ⟨off / (n + extra), hj_lt⟩
    let rem := off % (n + extra)
    have hdm : off = rem + j.1 * (n + extra) := by
      dsimp only [rem, j]
      rw [Nat.add_comm, Nat.mul_comm (off / (n + extra)), Nat.div_add_mod]
    have hj_mem : j ∈ wBlocksOfClauseExt l m n extra false hn c := by
      refine (mem_wBlocksOfClauseExt_iff hn).mpr ⟨lt, hlt, ?_⟩
      unfold wBlockExtOf?
      have hge_l : xVarCount l m false ≤ lt.var.1 := by omega
      simp only [hge_l, ↓reduceDIte]; rfl
    have hrem_lt : rem < n + extra := Nat.mod_lt _ (by omega : 0 < n + extra)
    by_cases hcs : (v.get j).1 < 2
    · by_cases hrn : rem < n
      · have hlt_eq : lt.var = wVarExtIdx j ⟨rem, hrn⟩ := by
          apply Fin.ext; dsimp [wVarExtIdx]; omega
        rw [hlt_eq, choiceRhoExt_wVarIdx] at hv'
        simp only [hcs, ↓reduceDIte] at hv'
        have hv_eq := Sum.inl.inj hv'
        rw [hlt'_eq, ← hv_eq, wBlockExtOf_wVar] at hwb'
        have hj'_eq := Option.some.inj hwb'
        rw [← hj'_eq]
        exact List.mem_filterMap.mpr ⟨j, hj_mem, by simp [hcs]⟩
      · have he_lt : rem - n < extra := by omega
        have hlt_eq : lt.var = extraVarExtIdx j ⟨rem - n, he_lt⟩ := by
          apply Fin.ext; dsimp [extraVarExtIdx]; omega
        rw [hlt_eq, choiceRhoExt_extraVarIdx] at hv'
        simp only [hcs, ↓reduceDIte] at hv'
        have hv_eq := Sum.inl.inj hv'
        rw [hlt'_eq, ← hv_eq, wBlockExtOf_extraVar] at hwb'
        have hj'_eq := Option.some.inj hwb'
        rw [← hj'_eq]
        exact List.mem_filterMap.mpr ⟨j, hj_mem, by simp [hcs]⟩
    · by_cases hrn : rem < n
      · have hlt_eq : lt.var = wVarExtIdx j ⟨rem, hrn⟩ := by
          apply Fin.ext; dsimp [wVarExtIdx]; omega
        rw [hlt_eq, choiceRhoExt_wVarIdx] at hv'
        simp only [hcs, ↓reduceDIte] at hv'; cases hv'
      · have he_lt : rem - n < extra := by omega
        have hlt_eq : lt.var = extraVarExtIdx j ⟨rem - n, he_lt⟩ := by
          apply Fin.ext; dsimp [extraVarExtIdx]; omega
        rw [hlt_eq, choiceRhoExt_extraVarIdx] at hv'
        simp only [hcs, ↓reduceDIte] at hv'; cases hv'
  exact Nat.le_trans
    (nodup_len_le_sub _ kept
      (wBlocksOfClauseExt_nodup v.starCount m n extra (choiceHasTail v hl) hn c') hsub)
    (list_filterMap_len_le _ _)

/-- Killer witness list `(j, bit)` for `c` under `choiceRhoExt spec`. -/
def clauseWBlockWitsExt {extra extraMinQ : Nat} (spec : ExtSpec extra extraMinQ)
    (l m n : Nat) (hn : 0 < n) (c : Clause (extNumVars l m n false extra)) :
    List (Fin l × Bool) :=
  (wBlocksOfClauseExt l m n extra false hn c).filterMap fun j =>
    (c.find? (fun lt => decide (wBlockExtOf? l m n false extra hn lt.var = some j))).map
      fun lt =>
        let r := (lt.var.1 - xVarCount l m false) % (n + extra)
        if _hr : r < n then (j, lt.sign)
        else
          let e := r - n
          if he : e < extra then
            (j, if spec.trueAssign ⟨e, he⟩ == lt.sign then true else false)
          else (j, lt.sign)

private theorem clauseWBlockWitsExt_spec {extra extraMinQ : Nat}
    (spec : ExtSpec extra extraMinQ) (l m n : Nat) (hn : 0 < n)
    (c : Clause (extNumVars l m n false extra)) :
    ((clauseWBlockWitsExt spec l m n hn c).map Prod.fst).Nodup ∧
    (clauseWBlockWitsExt spec l m n hn c).length = wBlockCountExt l m n extra false hn c ∧
    ∀ p ∈ clauseWBlockWitsExt spec l m n hn c,
      ∃ lt ∈ c, wBlockExtOf? l m n false extra hn lt.var = some p.1 ∧
        let r := (lt.var.1 - xVarCount l m false) % (n + extra)
        (r < n → lt.sign = p.2) ∧
        (¬ r < n →
          let e := r - n
          ∃ he2 : e < extra, p.2 = if spec.trueAssign ⟨e, he2⟩ == lt.sign then true else false) := by
  let f := fun (j : Fin l) =>
    (c.find? (fun lt => decide (wBlockExtOf? l m n false extra hn lt.var = some j))).map
      fun lt =>
        let r := (lt.var.1 - xVarCount l m false) % (n + extra)
        if _hr : r < n then (j, lt.sign)
        else
          let e := r - n
          if he : e < extra then
            (j, if spec.trueAssign ⟨e, he⟩ == lt.sign then true else false)
          else (j, lt.sign)
  have hmap_sub : ∀ js : List (Fin l), js.Nodup →
      (∀ j ∈ js, ∃ lt ∈ c, wBlockExtOf? l m n false extra hn lt.var = some j) →
      (js.filterMap f).map Prod.fst = js ∧
      ∀ p ∈ js.filterMap f,
        ∃ lt ∈ c, wBlockExtOf? l m n false extra hn lt.var = some p.1 ∧
          let r := (lt.var.1 - xVarCount l m false) % (n + extra)
          (r < n → lt.sign = p.2) ∧
          (∀ he : ¬ r < n,
            ∃ he2 : (r - n) < extra,
              p.2 = if spec.trueAssign ⟨r - n, he2⟩ == lt.sign then true else false) := by
    intro js hnd hmem
    induction js with
    | nil => exact ⟨rfl, fun _ h => by cases h⟩
    | cons j js ih =>
        rw [List.nodup_cons] at hnd
        obtain ⟨ih1, ih2⟩ := ih hnd.2 (fun j' hj' => hmem j' (List.mem_cons_of_mem _ hj'))
        obtain ⟨lt0, hlt0_m, hlt0_b⟩ := hmem j List.mem_cons_self
        have hfind : ∃ lt, c.find? (fun lt =>
            decide (wBlockExtOf? l m n false extra hn lt.var = some j)) = some lt := by
          cases hf : c.find? (fun lt => decide (wBlockExtOf? l m n false extra hn lt.var = some j)) with
          | some lt => exact ⟨lt, rfl⟩
          | none =>
              exfalso; have := List.find?_eq_none.mp hf lt0 hlt0_m; simp [hlt0_b] at this
        obtain ⟨lt, hlt_f⟩ := hfind
        have hlt_m : lt ∈ c := List.mem_of_find?_eq_some hlt_f
        have hlt_b : wBlockExtOf? l m n false extra hn lt.var = some j :=
          of_decide_eq_true (List.find?_some (p := fun lt : Lit (extNumVars l m n false extra) =>
            decide (wBlockExtOf? l m n false extra hn lt.var = some j)) hlt_f)
        have hf_j : ∃ p0, f j = some p0 ∧ p0.1 = j ∧
            (∀ hr : (lt.var.1 - xVarCount l m false) % (n + extra) < n, lt.sign = p0.2) ∧
            (∀ hr : ¬ (lt.var.1 - xVarCount l m false) % (n + extra) < n,
              ∃ he2 : ((lt.var.1 - xVarCount l m false) % (n + extra) - n) < extra,
                p0.2 = if spec.trueAssign ⟨_, he2⟩ == lt.sign then true else false) := by
          dsimp only [f]; rw [hlt_f, Option.map_some]
          by_cases hr : (lt.var.1 - xVarCount l m false) % (n + extra) < n
          · refine ⟨(j, lt.sign), by simp [hr], rfl, fun _ => rfl, fun h => absurd hr h⟩
          · have hrm : (lt.var.1 - xVarCount l m false) % (n + extra) < n + extra :=
              Nat.mod_lt _ (by omega : 0 < n + extra)
            have he2 : (lt.var.1 - xVarCount l m false) % (n + extra) - n < extra := by omega
            refine ⟨(j, if spec.trueAssign ⟨_, he2⟩ == lt.sign then true else false),
              by simp [hr, he2], rfl, fun h => absurd h hr, fun _ => ⟨he2, rfl⟩⟩
        obtain ⟨p0, hfp0, hp01, hp0r, hp0nr⟩ := hf_j
        change (List.filterMap f (j :: js)).map Prod.fst = j :: js ∧ _
        rw [List.filterMap_cons, hfp0, List.map_cons, hp01, ih1]
        refine ⟨rfl, fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨lt, hlt_m, hp01 ▸ hlt_b, hp0r, hp0nr⟩
        · exact ih2 p hp
  obtain ⟨hm, hmem⟩ := hmap_sub (wBlocksOfClauseExt l m n extra false hn c)
    (wBlocksOfClauseExt_nodup l m n extra false hn c)
    (fun j hj => (mem_wBlocksOfClauseExt_iff hn).mp hj)
  refine ⟨?_, ?_, hmem⟩
  · change ((wBlocksOfClauseExt l m n extra false hn c).filterMap f).map Prod.fst |>.Nodup
    rw [hm]; exact wBlocksOfClauseExt_nodup l m n extra false hn c
  · have hlen := congrArg List.length hm
    rw [List.length_map] at hlen
    exact hlen

private theorem choiceRhoExt_kills_of_witness_hit {extra extraMinQ : Nat}
    (spec : ExtSpec extra extraMinQ) {l m n : Nat} (v : ChoiceVec l)
    (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) {c : Clause (extNumVars l m n false extra)}
    (hfail : avoidsAllWits v (clauseWBlockWitsExt spec l m n hn c) = false) :
    clauseRestrictBool (choiceRhoExt spec v hl hm hn) c = none := by
  unfold avoidsAllWits at hfail
  rw [List.all_eq_false] at hfail
  obtain ⟨p, hp_mem, hp_eq⟩ := hfail
  simp only [Bool.not_eq_true, decide_eq_false_iff_not, ne_eq, not_not] at hp_eq
  obtain ⟨lt, hlt_c, hlt_wb, hr_t, hr_f⟩ := (clauseWBlockWitsExt_spec spec l m n hn c).2.2 p hp_mem
  have hge_l : xVarCount l m false ≤ lt.var.1 := by
    unfold wBlockExtOf? at hlt_wb; split_ifs at hlt_wb with hge; exact hge
  have hj_eq : (lt.var.1 - xVarCount l m false) / (n + extra) = p.1.1 := by
    unfold wBlockExtOf? at hlt_wb
    simp only [hge_l, ↓reduceDIte, Option.some.injEq, Fin.ext_iff] at hlt_wb
    exact hlt_wb
  let rem := (lt.var.1 - xVarCount l m false) % (n + extra)
  have hdm : lt.var.1 - xVarCount l m false = rem + p.1.1 * (n + extra) := by
    dsimp only [rem]; rw [← hj_eq, Nat.add_comm, Nat.mul_comm ((_ - _) / _), Nat.div_add_mod]
  have hns : ¬ (v.get p.1).1 < 2 := by rw [hp_eq]; cases p.2 <;> decide
  have hsub : substLit (choiceRhoExt spec v hl hm hn) lt = .inr true := by
    dsimp only [substLit]
    by_cases hrem : rem < n
    · have hvar : lt.var = wVarExtIdx p.1 ⟨rem, hrem⟩ := by
        apply Fin.ext; dsimp [wVarExtIdx]; omega
      rw [hvar, choiceRhoExt_wVarIdx]; simp only [hns, ↓reduceDIte]
      have hsg := hr_t hrem
      rw [hp_eq, hsg]
      cases p.2 <;> rfl
    · obtain ⟨he2, hp2_eq⟩ := hr_f hrem
      have hvar : lt.var = extraVarExtIdx p.1 ⟨rem - n, he2⟩ := by
        apply Fin.ext; dsimp [extraVarExtIdx]; omega
      rw [hvar, choiceRhoExt_extraVarIdx]; simp only [hns, ↓reduceDIte]
      have hdist : spec.trueAssign ⟨rem - n, he2⟩ ≠ spec.falseAssign ⟨rem - n, he2⟩ := by
        have ha := List.all_eq_true.mp spec.extraDistinct ⟨rem - n, he2⟩ (List.mem_finRange _)
        simpa using ha
      have h3 : decide ((v.get p.1).1 = 3) = p.2 := by rw [hp_eq]; cases p.2 <;> decide
      rw [h3]
      cases hp2 : p.2 <;> cases hta : spec.trueAssign ⟨rem - n, he2⟩ <;>
        cases hfa : spec.falseAssign ⟨rem - n, he2⟩ <;>
        cases hlt_s : lt.sign <;>
        (dsimp only [rem] at hta hfa hdist;
          simp [hp2, hta, hfa, hlt_s] at hp2_eq hdist ⊢)
  exact clauseRestrict_none_iff.mpr (Or.inl ⟨lt, hlt_c, hsub⟩)

/-- **`[VLFK23, Lemma 5.5]` on `ExtChainCNF`:**
For any `ExactGeneralRMADAG` `π` of `ExtChainCNF spec (60 * b) m n` (`π.nodes.length ≤ 8 ^ b`),
constructively produces `v : ChoiceVec (60 * b)` with `15 * b ≤ v.starCount` such that every
surviving clause under `choiceRhoExt spec v` has `wBlockCountExt ≤ 60 * b / 8`. -/
theorem lemma_5_5_ext_restriction {extra extraMinQ b m n : Nat}
    (spec : ExtSpec extra extraMinQ) (hb : 1 ≤ b) (hm : 0 < m) (hn : 2 ≤ n)
    (hnq : extraMinQ ≤ n)
    (π : ExactGeneralRMADAG (ExtChainCNF spec (60 * b) m n (by omega) hm (by omega) hnq false))
    (hπ : π.nodes.length ≤ 8 ^ b) :
    ∃ v : ChoiceVec (60 * b),
      15 * b ≤ v.starCount ∧
      ∀ j, (hj : j < π.nodes.length) →
        ∀ c', clauseRestrictBool (choiceRhoExt spec v (by omega) hm (by omega))
            (π.nodes[j]'hj).clause = some c' →
          wBlockCountExt v.starCount m n extra (choiceHasTail v (by omega)) (by omega) c' ≤
            60 * b / 8 := by
  let hn_pos : 0 < n := by omega
  let wideNodes := π.nodes.filter fun nd =>
    decide (60 * b / 8 + 1 ≤ wBlockCountExt (60 * b) m n extra false hn_pos nd.clause)
  let witsList := wideNodes.map fun nd => clauseWBlockWitsExt spec (60 * b) m n hn_pos nd.clause
  have hlen : witsList.length ≤ 8 ^ b := by
    dsimp only [witsList, wideNodes]
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) hπ
  have hwit : ∀ w ∈ witsList, (w.map Prod.fst).Nodup ∧ 60 * b / 8 + 1 ≤ w.length := by
    intro w hw
    obtain ⟨nd, hnd_m, rfl⟩ := List.mem_map.mp hw
    have hnd_f := of_decide_eq_true (List.mem_filter.mp hnd_m).2
    have hsp := clauseWBlockWitsExt_spec spec (60 * b) m n hn_pos nd.clause
    exact ⟨hsp.1, hsp.2.1 ▸ hnd_f⟩
  obtain ⟨v, hstar, hkill⟩ := lemma_5_5_pure_nat_counting_core hb witsList hlen hwit
  refine ⟨v, hstar, fun j hj c' hc' => ?_⟩
  by_cases hwide : 60 * b / 8 + 1 ≤
      wBlockCountExt (60 * b) m n extra false hn_pos (π.nodes[j]'hj).clause
  · exfalso
    have hnd_m : π.nodes[j]'hj ∈ wideNodes :=
      List.mem_filter.mpr ⟨List.getElem_mem hj, decide_eq_true hwide⟩
    have hw_m : clauseWBlockWitsExt spec (60 * b) m n hn_pos (π.nodes[j]'hj).clause ∈ witsList :=
      List.mem_map.mpr ⟨_, hnd_m, rfl⟩
    have hnone := choiceRhoExt_kills_of_witness_hit spec v (by omega) hm hn_pos (hkill _ hw_m)
    rw [hnone] at hc'; cases hc'
  · have hle := wBlockCountExt_choiceRhoExt_le spec v (by omega) hm hn_pos hc'
    omega

private theorem xChainClauseExt_nodup {k m n extra : Nat} (hk : 0 < k) (_hm : 0 < m)
    (hn : 2 ≤ n) (hasTail : Bool) (_hk2 : 2 ≤ m * k ∨ hasTail = true)
    (i : Fin (m * k)) (b : Bool) :
    (@xChainClauseExt k m n extra hasTail hk (by omega) i b).Nodup := by
  have hnd_g : (aGuardLitsExt (k := k) (m := m) (n := n) (extra := extra) (hasTail := hasTail)
      (by omega) ⟨i.1 % k, Nat.mod_lt _ hk⟩ b).Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_singleton _⟩
    rw [List.mem_singleton] at h
    have hv := congrArg Fin.val (wVarExtIdx_inj (congrArg Lit.var h)).2
    dsimp at hv; omega
  have hnd_x : (aXStepLitsExt k m n hasTail extra i).Nodup := by
    unfold aXStepLitsExt
    by_cases hp : 0 < i.1 <;> by_cases hx : i.1 < xVarCount k m hasTail <;> simp [hp, hx]
  refine List.nodup_append.mpr ⟨hnd_g, hnd_x, fun l1 hl1 l2 hl2 heq => ?_⟩
  subst heq
  simp only [aGuardLitsExt, List.mem_cons, List.not_mem_nil, or_false] at hl1
  unfold aXStepLitsExt at hl2
  rcases List.mem_append.mp hl2 with hL | hR
  · split_ifs at hL with hp
    · rw [List.mem_singleton] at hL; rw [hL] at hl1
      rcases hl1 with h | h
      · exact xVarExtIdx_ne_wVar _ _ _ (by simpa using congrArg Lit.var h)
      · exact xVarExtIdx_ne_wVar _ _ _ (by simpa using congrArg Lit.var h)
    · cases hL
  · split_ifs at hR with hx
    · rw [List.mem_singleton] at hR; rw [hR] at hl1
      rcases hl1 with h | h
      · exact xVarExtIdx_ne_wVar _ _ _ (by simpa using congrArg Lit.var h)
      · exact xVarExtIdx_ne_wVar _ _ _ (by simpa using congrArg Lit.var h)
    · cases hR

private theorem wOnly_singleBlock_and_sat {extra extraMinQ : Nat}
    (spec : ExtSpec extra extraMinQ) {k m n : Nat} (hk : 0 < k) (hm : 0 < m)
    (hn : 2 ≤ n) (hnq : extraMinQ ≤ n) (hasTail : Bool) (hk2 : 2 ≤ m * k ∨ hasTail = true)
    {nodes : List (ExactDAGNode (extNumVars k m n hasTail extra))}
    (hv : exactDAGNodesValid (ExtChainCNF spec k m n hk hm (by omega) hnq hasTail) nodes) :
    ∀ j, (hj : j < nodes.length) → exactNodeDependsX isWExtVar nodes j = false →
      (∀ lt ∈ (nodes[j]'hj).clause, isWExtVar lt.var = true) ∧
      (∀ lt₁ ∈ (nodes[j]'hj).clause, ∀ lt₂ ∈ (nodes[j]'hj).clause,
        wBlockExtOf? k m n hasTail extra (by omega) lt₁.var =
          wBlockExtOf? k m n hasTail extra (by omega) lt₂.var) ∧
      (∀ b : Fin k → Bool,
        Clause.eval (nodes[j]'hj).clause (blockConstVal spec n k m hasTail b) = true) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
      intro hj hdx
      have hs := hv j hj
      cases hnd : nodes[j]'hj with
      | axiomNode c =>
          have hq : nodes[j]? = some (.axiomNode c) := by
            rw [List.getElem?_eq_getElem hj, hnd]
          rw [exactNodeDependsX_axiom isWExtVar nodes hq, Bool.not_eq_false'] at hdx
          rw [hnd] at hs
          obtain ⟨⟨jb, hjb⟩, hsat⟩ :=
            extChainCNF_wAxiom_singleBlock_sat spec hk hm (by omega) hnq hasTail hk2 hs.1 hdx
          refine ⟨fun lt hlt => (List.all_eq_true.mp hdx) lt hlt,
            fun lt₁ h1 lt₂ h2 => by rw [hjb lt₁ h1, hjb lt₂ h2], hsat⟩
      | resolveNode iL iR pv cl =>
          have hq : nodes[j]? = some (.resolveNode iL iR pv cl) := by
            rw [List.getElem?_eq_getElem hj, hnd]
          rw [hnd] at hs
          obtain ⟨hL, hR, nL, nR, hnL, hnR, hres, hnt⟩ := hs
          rw [exactNodeDependsX_resolve isWExtVar nodes hq hL hR, Bool.or_eq_false_iff] at hdx
          have hiL : iL < nodes.length := Nat.lt_trans hL hj
          have hiR : iR < nodes.length := Nat.lt_trans hR hj
          have hnL_e : nodes[iL]'hiL = nL :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hiL, hnL])
          have hnR_e : nodes[iR]'hiR = nR :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hiR, hnR])
          obtain ⟨hwL, hbL, hsL⟩ := ih iL hL hiL hdx.1
          obtain ⟨hwR, hbR, hsR⟩ := ih iR hR hiR hdx.2
          rw [hnL_e] at hwL hbL hsL
          rw [hnR_e] at hwR hbR hsR
          refine ⟨fun lt hlt => ?_, fun lt₁ h1 lt₂ h2 => ?_, fun b => ?_⟩
          · rcases (hres.2.2 lt).mp hlt with ⟨hmL, _⟩ | ⟨hmR, _⟩
            · exact hwL lt hmL
            · exact hwR lt hmR
          · have hbpv : ∀ lt ∈ nL.clause,
                wBlockExtOf? k m n hasTail extra (by omega) lt.var =
                  wBlockExtOf? k m n hasTail extra (by omega) pv := fun lt hlt =>
              hbL lt hlt ⟨pv, true⟩ hres.1
            have hbpvR : ∀ lt ∈ nR.clause,
                wBlockExtOf? k m n hasTail extra (by omega) lt.var =
                  wBlockExtOf? k m n hasTail extra (by omega) pv := fun lt hlt =>
              hbR lt hlt ⟨pv, false⟩ hres.2.1
            have hb_any : ∀ lt ∈ cl,
                wBlockExtOf? k m n hasTail extra (by omega) lt.var =
                  wBlockExtOf? k m n hasTail extra (by omega) pv := fun lt hlt => by
              rcases (hres.2.2 lt).mp hlt with ⟨hmL, _⟩ | ⟨hmR, _⟩
              · exact hbpv lt hmL
              · exact hbpvR lt hmR
            rw [hb_any lt₁ h1, hb_any lt₂ h2]
          · exact hb_exactResolve_eval hres _ (hsL b) (hsR b)

/-- `choiceRhoExt spec v` satisfies `SubstWPres` from `ExtChainCNF spec l m n false` into
`ExtChainCNF spec v.starCount m n (choiceHasTail v hl)` whenever `2 ≤ v.starCount` and `2 ≤ n`. -/
theorem choiceRhoExt_substWPres {extra extraMinQ l m n : Nat}
    (spec : ExtSpec extra extraMinQ) (v : ChoiceVec l) (hl : 0 < l) (hm : 0 < m)
    (hn : 2 ≤ n) (hnq : extraMinQ ≤ n) (hk2 : 2 ≤ v.starCount)
    (π : ExactGeneralRMADAG (ExtChainCNF spec l m n hl hm (by omega) hnq false)) :
    SubstWPres (ExtChainCNF spec v.starCount m n (by omega) hm (by omega) hnq (choiceHasTail v hl))
      π.nodes (choiceRhoExt (n := n) spec v hl hm (by omega)) isWExtVar isWExtVar := by
  let ρ := choiceRhoExt (n := n) spec v hl hm (by omega)
  let hasT := choiceHasTail v hl
  have hl2 : 2 ≤ l := by
    rw [← starPrefix_full_ext v] at hk2
    unfold starPrefix at hk2
    have hfl := List.length_filter_le (fun c : Fin 4 => decide (c.1 < 2)) (v.toList.take l)
    have htk := List.length_take_le l v.toList
    omega
  have hmk2 : 2 ≤ m * l ∨ false = true := Or.inl (by
    calc 2 ≤ l := hl2
    _ = 1 * l := (Nat.one_mul l).symm
    _ ≤ m * l := Nat.mul_le_mul_right l hm)
  have hw_info := wOnly_singleBlock_and_sat spec hl hm hn hnq false hmk2 π.valid
  have hvar_split : ∀ (u : Fin (extNumVars l m n false extra)),
      isWExtVar u = true →
      ∃ j : Fin l, (∃ q : Fin n, u = wVarExtIdx j q) ∨ (∃ e : Fin extra, u = extraVarExtIdx j e) := by
    intro u hu
    have hge : xVarCount l m false ≤ u.1 := of_decide_eq_true hu
    let off := u.1 - xVarCount l m false
    have hj_lt : off / (n + extra) < l := by
      have := u.2; unfold extNumVars at this
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < n + extra)).mpr (by omega)
    let j : Fin l := ⟨off / (n + extra), hj_lt⟩
    let rem := off % (n + extra)
    have hdm : off = rem + j.1 * (n + extra) := by
      dsimp only [rem, j]
      rw [Nat.add_comm, Nat.mul_comm (off / (n + extra)), Nat.div_add_mod]
    have hrem : rem < n + extra := Nat.mod_lt _ (by omega : 0 < n + extra)
    refine ⟨j, ?_⟩
    by_cases hrn : rem < n
    · left; refine ⟨⟨rem, hrn⟩, Fin.ext (by dsimp [wVarExtIdx]; omega)⟩
    · right; refine ⟨⟨rem - n, by omega⟩, Fin.ext (by dsimp [extraVarExtIdx]; omega)⟩
  have hwClause_ok : ∀ j, (hj : j < π.nodes.length) →
      exactNodeDependsX isWExtVar π.nodes j = false →
      ∀ c', clauseRestrictBool ρ (π.nodes[j]'hj).clause = some c' →
        isWClauseBool isWExtVar c' = true ∧
        ∀ lt ∈ (π.nodes[j]'hj).clause,
          ∃ v', ρ lt.var = .inl v' ∧ isWExtVar v' = true ∧
            (∀ u, ρ u = .inl v' → u = lt.var) ∧ ⟨v', lt.sign⟩ ∈ c' := by
    intro j hj hdx c' hc'
    obtain ⟨hw_all, hb_same, hsat⟩ := hw_info j hj hdx
    have hstar_lit : ∀ lt ∈ (π.nodes[j]'hj).clause,
        ∃ j0 : Fin l, wBlockExtOf? l m n false extra (by omega) lt.var = some j0 ∧
          (v.get j0).1 < 2 := by
      intro lt hlt
      obtain ⟨j0, h0⟩ := hvar_split lt.var (hw_all lt hlt)
      have hwb : wBlockExtOf? l m n false extra (by omega) lt.var = some j0 := by
        rcases h0 with ⟨q, hq⟩ | ⟨e, he⟩
        · rw [hq, wBlockExtOf_wVar]
        · rw [he, wBlockExtOf_extraVar]
      refine ⟨j0, hwb, ?_⟩
      by_contra hns
      have hbad : clauseRestrictBool ρ (π.nodes[j]'hj).clause = none := by
        rw [clauseRestrict_none_iff]; left
        have hs := hsat (fun _ => decide ((v.get j0).1 = 3))
        rw [Clause.eval_eq_true_iff] at hs
        obtain ⟨lt0, hlt0, hlt0_ev⟩ := hs
        have hwb0 : wBlockExtOf? l m n false extra (by omega) lt0.var = some j0 := by
          rw [hb_same lt0 hlt0 lt hlt, hwb]
        obtain ⟨j0', h0'⟩ := hvar_split lt0.var (hw_all lt0 hlt0)
        have hj_eq : j0' = j0 := by
          rcases h0' with ⟨q', hq'⟩ | ⟨e', he'⟩
          · rw [hq', wBlockExtOf_wVar] at hwb0; exact Option.some.inj hwb0
          · rw [he', wBlockExtOf_extraVar] at hwb0; exact Option.some.inj hwb0
        subst hj_eq
        refine ⟨lt0, hlt0, ?_⟩
        dsimp only [substLit, ρ]
        rcases h0' with ⟨q', hq'⟩ | ⟨e', he'⟩
        · rw [hq', choiceRhoExt_wVarIdx]; simp only [hns, ↓reduceDIte]
          dsimp [Lit.eval] at hlt0_ev
          rw [hq', blockConstVal_wVar] at hlt0_ev
          have heqb : decide ((v.get j0').1 = 3) = lt0.sign := by
            cases hsg : lt0.sign <;> cases h3 : decide ((v.get j0').1 = 3) <;>
              rw [hsg, h3] at hlt0_ev <;> cases hlt0_ev
          rw [heqb, beq_self_eq_true]
        · rw [he', choiceRhoExt_extraVarIdx]; simp only [hns, ↓reduceDIte]
          dsimp [Lit.eval] at hlt0_ev
          rw [he', blockConstVal_extraVar] at hlt0_ev
          cases htb : decide ((v.get j0').1 = 3) <;> cases hsg : lt0.sign <;>
            cases hta : spec.trueAssign e' <;> cases hfa : spec.falseAssign e' <;>
            (rw [htb, hsg, hta, hfa] at hlt0_ev; simp at hlt0_ev ⊢)
      rw [hbad] at hc'; cases hc'
    have hinj : ∀ lt ∈ (π.nodes[j]'hj).clause,
        ∃ v', ρ lt.var = .inl v' ∧ isWExtVar v' = true ∧
          (∀ u, ρ u = .inl v' → u = lt.var) ∧ ⟨v', lt.sign⟩ ∈ c' := by
      intro lt hlt
      obtain ⟨j0, hwb, hcs⟩ := hstar_lit lt hlt
      obtain ⟨j0', h0'⟩ := hvar_split lt.var (hw_all lt hlt)
      have hj_eq : j0' = j0 := by
        rcases h0' with ⟨q', hq'⟩ | ⟨e', he'⟩
        · rw [hq', wBlockExtOf_wVar] at hwb; exact Option.some.inj hwb
        · rw [he', wBlockExtOf_extraVar] at hwb; exact Option.some.inj hwb
      subst hj_eq
      rcases h0' with ⟨q, hq⟩ | ⟨e, he⟩
      · let j0s : Fin v.starCount := ⟨starPrefix v j0'.1, starPrefix_lt_of_star_ext v j0'.2 hcs⟩
        let v' := wVarExtIdx (k := v.starCount) (m := m) (n := n) (hasTail := hasT) (extra := extra) j0s q
        have hmap : ρ lt.var = .inl v' := by
          dsimp only [ρ]; rw [hq, choiceRhoExt_wVarIdx]; simp only [hcs, ↓reduceDIte]; rfl
        refine ⟨v', hmap, by
            dsimp [v', isWExtVar, wVarExtIdx, hasT]; exact decide_eq_true (by omega),
          fun u hu => ?_, (mem_clauseRestrict_iff hc' ⟨v', lt.sign⟩).mpr ⟨lt, hlt, ?_⟩⟩
        · have hu_w : ¬ u.1 < xVarCount l m false := by
            intro hlt_x
            have hxu : ρ u = ρ (xVarExtIdx u.1 hlt_x) := rfl
            rw [hxu] at hu; dsimp only [ρ] at hu
            rw [choiceRhoExt_xVarIdx] at hu
            by_cases hc0 : stepCnt v (u.1 + 1) = 0
            · simp only [hc0, ↓reduceDIte] at hu; cases hu
            · simp only [hc0, ↓reduceDIte] at hu
              have hxb_u := choiceRhoExt_xBound v hl hm (by simpa [xVarCount] using hlt_x)
                (Nat.pos_of_ne_zero hc0)
              have hv := congrArg Fin.val (Sum.inl.inj hu)
              dsimp [xVarExtIdx, v', wVarExtIdx, hasT] at *
              omega
          obtain ⟨ju, hju⟩ := hvar_split u (decide_eq_true (by omega))
          rcases hju with ⟨qu, hqu⟩ | ⟨eu, heu⟩
          · rw [hqu] at hu ⊢; dsimp only [ρ] at hu
            rw [choiceRhoExt_wVarIdx] at hu
            by_cases hcsu : (v.get ju).1 < 2
            · simp only [hcsu, ↓reduceDIte] at hu
              have hinj_w := wVarExtIdx_inj (Sum.inl.inj hu)
              have hj_eq2 := starPrefix_inj_ext v ju.2 j0'.2 hcsu hcs (congrArg Fin.val hinj_w.1)
              have hju_eq : ju = j0' := Fin.ext hj_eq2
              subst hju_eq
              rw [hq, hinj_w.2]
            · simp only [hcsu, ↓reduceDIte] at hu; cases hu
          · rw [heu] at hu; dsimp only [ρ] at hu
            rw [choiceRhoExt_extraVarIdx] at hu
            by_cases hcsu : (v.get ju).1 < 2
            · simp only [hcsu, ↓reduceDIte] at hu
              exact absurd (Sum.inl.inj hu) (wVarExtIdx_ne_extraVarExtIdx _ _ _ _).symm
            · simp only [hcsu, ↓reduceDIte] at hu; cases hu
        · dsimp only [substLit]; rw [hmap]
      · let j0s : Fin v.starCount := ⟨starPrefix v j0'.1, starPrefix_lt_of_star_ext v j0'.2 hcs⟩
        let v' := extraVarExtIdx (k := v.starCount) (m := m) (n := n) (hasTail := hasT) (extra := extra) j0s e
        have hmap : ρ lt.var = .inl v' := by
          dsimp only [ρ]; rw [he, choiceRhoExt_extraVarIdx]; simp only [hcs, ↓reduceDIte]; rfl
        refine ⟨v', hmap, ?_, fun u hu => ?_, (mem_clauseRestrict_iff hc' ⟨v', lt.sign⟩).mpr ⟨lt, hlt, ?_⟩⟩
        · dsimp [v', isWExtVar, extraVarExtIdx, hasT]
          exact decide_eq_true (by omega)
        · have hu_w : ¬ u.1 < xVarCount l m false := by
            intro hlt_x
            have hxu : ρ u = ρ (xVarExtIdx u.1 hlt_x) := rfl
            rw [hxu] at hu; dsimp only [ρ] at hu
            rw [choiceRhoExt_xVarIdx] at hu
            by_cases hc0 : stepCnt v (u.1 + 1) = 0
            · simp only [hc0, ↓reduceDIte] at hu; cases hu
            · simp only [hc0, ↓reduceDIte] at hu
              have hxb_u := choiceRhoExt_xBound v hl hm (by simpa [xVarCount] using hlt_x)
                (Nat.pos_of_ne_zero hc0)
              have hv := congrArg Fin.val (Sum.inl.inj hu)
              dsimp [xVarExtIdx, v', extraVarExtIdx, hasT] at *
              omega
          obtain ⟨ju, hju⟩ := hvar_split u (decide_eq_true (by omega))
          rcases hju with ⟨qu, hqu⟩ | ⟨eu, heu⟩
          · rw [hqu] at hu; dsimp only [ρ] at hu
            rw [choiceRhoExt_wVarIdx] at hu
            by_cases hcsu : (v.get ju).1 < 2
            · simp only [hcsu, ↓reduceDIte] at hu
              exact absurd (Sum.inl.inj hu) (wVarExtIdx_ne_extraVarExtIdx _ _ _ _)
            · simp only [hcsu, ↓reduceDIte] at hu; cases hu
          · rw [heu] at hu ⊢; dsimp only [ρ] at hu
            rw [choiceRhoExt_extraVarIdx] at hu
            by_cases hcsu : (v.get ju).1 < 2
            · simp only [hcsu, ↓reduceDIte] at hu
              have hinj_e := extraVarExtIdx_inj (Sum.inl.inj hu)
              have hj_eq2 := starPrefix_inj_ext v ju.2 j0'.2 hcsu hcs (congrArg Fin.val hinj_e.1)
              have hju_eq : ju = j0' := Fin.ext hj_eq2
              subst hju_eq
              rw [he, hinj_e.2]
            · simp only [hcsu, ↓reduceDIte] at hu; cases hu
        · dsimp only [substLit]; rw [hmap]
    refine ⟨?_, hinj⟩
    unfold isWClauseBool
    rw [List.all_eq_true]
    intro lt' hlt'
    obtain ⟨m0, hm0, hsl⟩ := (mem_clauseRestrict_iff hc' lt').mp hlt'
    obtain ⟨v', hv', hvw, _, _⟩ := hinj m0 hm0
    dsimp only [substLit] at hsl; rw [hv'] at hsl
    cases (congrArg Lit.var (Sum.inl.inj hsl)); exact hvw
  have hax_mem_ok : ∀ c0 ∈ ExtChainCNF spec l m n hl hm (by omega) hnq false,
      ∀ c', clauseRestrictBool ρ c0 = some c' →
        c' ∈ ExtChainCNF spec v.starCount m n (by omega) hm (by omega) hnq hasT ∧
        (isWClauseBool isWExtVar c0 = false → isWClauseBool isWExtVar c' = false) := by
    intro c0 hc0 c' hc0'
    unfold ExtChainCNF at hc0
    rcases List.mem_append.mp hc0 with hWE | hX
    · have hWE_w : isWClauseBool isWExtVar c0 = true := by
        rcases List.mem_append.mp hWE with hW | hE
        · unfold chainWClausesExt at hW
          simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
            List.not_mem_nil, or_false] at hW
          obtain ⟨jw, q, rfl | rfl⟩ := hW <;>
            unfold wEqClauseExt isWClauseBool <;>
            simp only [List.all_cons, List.all_nil, Bool.and_true, isWExtVar, wVarExtIdx] <;>
            exact Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
        ·
          unfold allExtraWClauses extraBlockClauses at hE
          simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hE
          obtain ⟨jw, c_s, _, rfl⟩ := hE
          unfold isWClauseBool; rw [List.all_eq_true]
          intro lt hlt; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hlt
          rcases p with ⟨p1, p2⟩
          cases p1 <;>
            simp only [instExtLit, isWExtVar, wVarExtIdx, extraVarExtIdx] <;>
            exact decide_eq_true (by omega)
      refine ⟨?_, fun hnw => by rw [hWE_w] at hnw; cases hnw⟩
      rcases List.mem_append.mp hWE with hW | hE
      ·
          unfold chainWClausesExt at hW
          simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
            List.not_mem_nil, or_false] at hW
          obtain ⟨jw, q, hcb⟩ := hW
          have hw_ok : ∀ b : Bool,
              clauseRestrictBool ρ (wEqClauseExt jw q.1 (Nat.add_lt_of_lt_sub q.2) b) =
                some c' →
              c' ∈ chainWClausesExt v.starCount m n hasT extra := fun b hcb_eq => by
            have hq1 : q.1 + 1 < n := Nat.add_lt_of_lt_sub q.2
            by_cases hjw : (v.get jw).1 < 2
            · let jw' : Fin v.starCount := ⟨starPrefix v jw.1, starPrefix_lt_of_star_ext v jw.2 hjw⟩
              have hweq : clauseRestrictBool ρ (wEqClauseExt jw q.1 hq1 b) =
                  some (@wEqClauseExt v.starCount m n extra hasT jw' q.1 hq1 b) := by
                refine clauseRestrictBool_eq_some_of_map_h ?_ ?_ ?_ ?_
                · refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_singleton _⟩
                  rw [List.mem_singleton] at h
                  have hv := congrArg Fin.val (wVarExtIdx_inj (congrArg Lit.var h)).2
                  dsimp at hv; omega
                · intro ⟨lt, hl1, hl2⟩
                  simp only [wEqClauseExt, List.mem_cons, List.not_mem_nil, or_false] at hl1 hl2
                  rcases hl1 with rfl | rfl <;> rcases hl2 with h2 | h2
                  · cases b <;> cases h2
                  · have hv := congrArg Fin.val (wVarExtIdx_inj (congrArg Lit.var h2)).2
                    dsimp at hv; omega
                  · have hv := congrArg Fin.val (wVarExtIdx_inj (congrArg Lit.var h2)).2
                    dsimp at hv; omega
                  · cases b <;> cases h2
                · simp [wEqClauseExt, substLit, ρ, choiceRhoExt_wVarIdx, hjw]
                · simp [wEqClauseExt, substLit, ρ, choiceRhoExt_wVarIdx, hjw, jw']
              rw [hweq] at hcb_eq; cases hcb_eq
              unfold chainWClausesExt
              simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
                List.not_mem_nil, or_false]
              exact ⟨jw', q, by cases b <;> [exact Or.inr rfl; exact Or.inl rfl]⟩
            · have hnone : clauseRestrictBool ρ (wEqClauseExt jw q.1 hq1 b) = none := by
                rw [clauseRestrict_none_iff]; left
                by_cases h3 : (v.get jw).1 = 3
                · cases b
                  · exact ⟨⟨wVarExtIdx jw ⟨q.1 + 1, hq1⟩, true⟩,
                      List.mem_cons_of_mem _ List.mem_cons_self,
                      by simp [substLit, ρ, choiceRhoExt_wVarIdx, h3]⟩
                  · exact ⟨⟨wVarExtIdx jw ⟨q.1, by omega⟩, true⟩, List.mem_cons_self,
                      by simp [substLit, ρ, choiceRhoExt_wVarIdx, h3]⟩
                · cases b
                  · exact ⟨⟨wVarExtIdx jw ⟨q.1, by omega⟩, false⟩, List.mem_cons_self,
                      by simp [substLit, ρ, choiceRhoExt_wVarIdx, hjw, h3]⟩
                  · exact ⟨⟨wVarExtIdx jw ⟨q.1 + 1, hq1⟩, false⟩,
                      List.mem_cons_of_mem _ List.mem_cons_self,
                      by simp [substLit, ρ, choiceRhoExt_wVarIdx, hjw, h3]⟩
              rw [hnone] at hcb_eq; cases hcb_eq
          apply List.mem_append_left; apply List.mem_append_left
          rcases hcb with rfl | rfl
          · exact hw_ok true hc0'
          · exact hw_ok false hc0'
      ·
          unfold allExtraWClauses extraBlockClauses at hE
          simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hE
          obtain ⟨jw, c_s, hc_sm, rfl⟩ := hE
          by_cases hjw : (v.get jw).1 < 2
          · let jw' : Fin v.starCount := ⟨starPrefix v jw.1, starPrefix_lt_of_star_ext v jw.2 hjw⟩
            let mapped := c_s.map (instExtLit (k := v.starCount) (m := m) (n := n)
              (hasTail := hasT) (extra := extra) hnq jw')
            have hnodup_map : mapped.Nodup := by
              have hnd0 := List.all_eq_true.mp spec.clausesNodup c_s hc_sm
              have hnd_prod : (c_s.map Prod.fst).Nodup := of_decide_eq_true (by simpa using hnd0)
              have hinj_lit : ∀ a b : Sum (Fin extraMinQ) (Fin extra) × Bool,
                  instExtLit (k := v.starCount) (m := m) (n := n) (hasTail := hasT)
                    (extra := extra) hnq jw' a =
                  instExtLit (k := v.starCount) (m := m) (n := n) (hasTail := hasT)
                    (extra := extra) hnq jw' b → a.1 = b.1 := fun a b heq =>
                instExtLit_var_inj hnq jw' (by
                  have hv := congrArg Lit.var heq
                  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
                  cases a1 <;> cases b1 <;> exact hv)
              have hnd_gen : ∀ cs : List (Sum (Fin extraMinQ) (Fin extra) × Bool),
                  (cs.map Prod.fst).Nodup →
                  (cs.map (instExtLit (k := v.starCount) (m := m) (n := n)
                    (hasTail := hasT) (extra := extra) hnq jw')).Nodup := fun cs => by
                induction cs with
                | nil => intro _; exact List.nodup_nil
                | cons a as ih =>
                    intro hndp
                    simp only [List.map_cons, List.nodup_cons] at hndp ⊢
                    refine ⟨fun hm => ?_, ih hndp.2⟩
                    obtain ⟨b, hb_m, hb_eq⟩ := List.mem_map.mp hm
                    exact hndp.1 (hinj_lit b a hb_eq ▸ List.mem_map.mpr ⟨b, hb_m, rfl⟩)
              exact hnd_gen c_s hnd_prod
            have hnt_map : IsNonTaut mapped := by
              have hc_mem' : mapped ∈ ExtChainCNF spec v.starCount m n (by omega) hm
                  (by omega) hnq hasT := by
                apply List.mem_append_left; apply List.mem_append_right
                unfold allExtraWClauses extraBlockClauses
                simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
                exact ⟨jw', c_s, hc_sm, rfl⟩
              exact extChainCNF_isNonTaut spec v.starCount m n (by omega) hm (by omega) hnq hasT hc_mem'
            have hsub_map : ∀ p ∈ c_s,
                substLit ρ (instExtLit hnq jw p) = .inl (instExtLit hnq jw' p) := fun p _ => by
              dsimp only [substLit, ρ]
              rcases p with ⟨p1, p2⟩
              cases p1 with
              | inl q0 =>
                  dsimp only [instExtLit]
                  rw [choiceRhoExt_wVarIdx]; simp only [hjw, ↓reduceDIte]; rfl
              | inr e0 =>
                  dsimp only [instExtLit]
                  rw [choiceRhoExt_extraVarIdx]; simp only [hjw, ↓reduceDIte]; rfl
            have hmap_none : ((c_s.map (instExtLit hnq jw)).map (substLit ρ)).any
                (fun r => decide (r = .inr true)) = false := by
              rw [List.any_eq_false]; intro r hr
              obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hr
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hlt
              rw [hsub_map p hp]; simp
            have hmap_fm : ((c_s.map (instExtLit hnq jw)).map (substLit ρ)).filterMap
                (Sum.elim some (fun _ => none)) = mapped := by
              dsimp only [mapped]
              have hfm_gen : ∀ cs : List (Sum (Fin extraMinQ) (Fin extra) × Bool),
                  (∀ p ∈ cs, substLit ρ (instExtLit hnq jw p) = .inl (instExtLit hnq jw' p)) →
                  ((cs.map (instExtLit hnq jw)).map (substLit ρ)).filterMap
                    (Sum.elim some (fun _ => none)) =
                    cs.map (instExtLit (k := v.starCount) (m := m) (n := n)
                      (hasTail := hasT) (extra := extra) hnq jw') := fun cs => by
                induction cs with
                | nil => intro _; rfl
                | cons a as ih =>
                    intro hs
                    simp only [List.map_cons, hs a List.mem_cons_self,
                      List.filterMap_cons, Sum.elim_inl]
                    rw [ih (fun p hp => hs p (List.mem_cons_of_mem _ hp))]
              exact hfm_gen c_s hsub_map
            have hceq := clauseRestrictBool_eq_some_of_map_h hnodup_map hnt_map hmap_none hmap_fm
            have hcm_eq : mapped = c' := Option.some.inj (hceq.symm.trans hc0')
            rw [← hcm_eq]
            apply List.mem_append_left; apply List.mem_append_right
            unfold allExtraWClauses extraBlockClauses
            simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
            exact ⟨jw', c_s, hc_sm, rfl⟩
          · have hnone : clauseRestrictBool ρ (c_s.map (instExtLit hnq jw)) = none := by
              rw [clauseRestrict_none_iff]; left
              by_cases h3 : (v.get jw).1 = 3
              · have hts := List.any_eq_true.mp (List.all_eq_true.mp spec.trueSat c_s hc_sm)
                obtain ⟨p, hp_m, hp_s⟩ := hts
                refine ⟨instExtLit hnq jw p, List.mem_map.mpr ⟨p, hp_m, rfl⟩, ?_⟩
                dsimp only [substLit, ρ]
                rcases p with ⟨p1, p2⟩
                cases p1 with
                | inl q0 =>
                    simp only [beq_iff_eq] at hp_s
                    dsimp only [instExtLit]; rw [choiceRhoExt_wVarIdx]
                    simp only [hjw, ↓reduceDIte]
                    simp only [h3, decide_true, hp_s, beq_self_eq_true]
                | inr e0 =>
                    simp only [beq_iff_eq] at hp_s
                    dsimp only [instExtLit]; rw [choiceRhoExt_extraVarIdx]
                    simp only [hjw, ↓reduceDIte]
                    simp only [h3, decide_true, ↓reduceIte, hp_s, beq_self_eq_true]
              · have hfs := List.any_eq_true.mp (List.all_eq_true.mp spec.falseSat c_s hc_sm)
                obtain ⟨p, hp_m, hp_s⟩ := hfs
                refine ⟨instExtLit hnq jw p, List.mem_map.mpr ⟨p, hp_m, rfl⟩, ?_⟩
                dsimp only [substLit, ρ]
                rcases p with ⟨p1, p2⟩
                cases p1 with
                | inl q0 =>
                    simp only [beq_iff_eq] at hp_s
                    dsimp only [instExtLit]; rw [choiceRhoExt_wVarIdx]
                    simp only [hjw, ↓reduceDIte, decide_eq_false h3, hp_s, beq_self_eq_true]
                | inr e0 =>
                    simp only [beq_iff_eq] at hp_s
                    dsimp only [instExtLit]; rw [choiceRhoExt_extraVarIdx]
                    simp only [hjw, ↓reduceDIte, decide_eq_false h3, Bool.false_eq_true,
                      ↓reduceIte, hp_s, beq_self_eq_true]
            rw [hnone] at hc0'; cases hc0'
    · unfold chainXClausesExt xTailClausesExt at hX
      simp only [Bool.false_eq_true, ↓reduceDIte, List.append_nil, List.mem_flatMap,
        List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false] at hX
      obtain ⟨i, hcb⟩ := hX
      let jg : Fin l := ⟨i.1 % l, Nat.mod_lt i.1 hl⟩
      have hx_ok : ∀ b : Bool,
          clauseRestrictBool ρ (xChainClauseExt (k := l) (m := m) (n := n)
            (hasTail := false) (extra := extra) hl (by omega) i b) = some c' →
          c' ∈ chainXClausesExt v.starCount m n (by omega) hm (by omega) hasT extra ∧
          isWClauseBool isWExtVar c' = false := fun b hcb_eq => by
        have stepCnt_mul_e : stepCnt v (m * l) = m * v.starCount := by
          unfold stepCnt; rw [Nat.mul_div_left _ hl, Nat.mul_mod_left]; rfl
        have hml_pos : 0 < m * l := Nat.mul_pos hm hl
        by_cases hjg : (v.get jg).1 < 2
        · have hi_lt : stepCnt v i.1 < m * v.starCount := by
            have hstep := stepCnt_succ_ext v hl i.1
            dsimp only [jg] at hjg
            simp only [hjg, ↓reduceIte] at hstep
            have hm_le := stepCnt_mono_ext v hl (show i.1 + 1 ≤ m * l by omega)
            rw [stepCnt_mul_e] at hm_le; omega
          let i' : Fin (m * v.starCount) := ⟨stepCnt v i.1, hi_lt⟩
          have hk_pos : 0 < v.starCount := by omega
          have hjg_lt : i.1 % l < l := Nat.mod_lt i.1 hl
          have hmod_eq : i'.1 % v.starCount = starPrefix v (i.1 % l) := by
            dsimp [i', stepCnt]
            rw [Nat.add_comm, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt (starPrefix_lt_of_star_ext v hjg_lt hjg)]
          have hstep1 : stepCnt v (i.1 + 1) = i'.1 + 1 := by
            dsimp [i']; rw [stepCnt_succ_ext v hl]; simp only [jg] at hjg; simp only [hjg, ↓reduceIte]
          have hprev :
              (let ps := if hp : 0 < i.1 then
                  [⟨xVarExtIdx (i.1 - 1) (by have := i.2; unfold xVarCount; simp; omega), false⟩]
                else [];
                let ev := ps.map (substLit ρ);
                (ev.any (fun r => decide (r = .inr true))) = false ∧
                (ev.filterMap (Sum.elim some (fun _ => none))) =
                  if hp' : 0 < i'.1 then
                    [⟨xVarExtIdx (i'.1 - 1) (by
                      have hi2 := i'.2; unfold xVarCount
                      cases choiceHasTail v hl <;> simp <;> omega), false⟩]
                  else []) := by
            by_cases h0 : 0 < i'.1
            · have hi0 : 0 < i.1 := by
                by_contra hnz; have he0 : i.1 = 0 := by omega
                have hsz : i'.1 = 0 := by dsimp [i', stepCnt]; rw [he0]; simp [starPrefix]
                omega
              have hcnt1 : stepCnt v (i.1 - 1 + 1) = i'.1 := by rw [show i.1 - 1 + 1 = i.1 by omega]
              simp only [hi0, h0, ↓reduceDIte, List.map_cons, List.map_nil, substLit, ρ,
                choiceRhoExt_xVarIdx, hcnt1, Nat.ne_of_gt h0, List.any_cons, List.any_nil,
                Bool.or_false, List.filterMap_cons, List.filterMap_nil, Sum.elim_inl]
              exact ⟨by simp, by simp⟩
            · have hi'0 : i'.1 = 0 := by omega
              simp only [h0, ↓reduceDIte]
              by_cases hi0 : 0 < i.1
              · have hcnt1 : stepCnt v (i.1 - 1 + 1) = 0 := by
                  rw [show i.1 - 1 + 1 = i.1 by omega]; exact hi'0
                simp [hi0, ρ, substLit, choiceRhoExt_xVarIdx, hcnt1]
              · simp [hi0]
          have hnext :
              (let ns := if hn_i : i.1 < xVarCount l m false then
                  [⟨xVarExtIdx i.1 hn_i, true⟩] else [];
                let ev := ns.map (substLit ρ);
                (ev.any (fun r => decide (r = .inr true))) = false ∧
                (ev.filterMap (Sum.elim some (fun _ => none))) =
                  if hx' : i'.1 < xVarCount v.starCount m hasT then
                    [⟨xVarExtIdx i'.1 hx', true⟩]
                  else []) := by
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
                  have := hjg; simp only [jg, hie, hmod_end] at this; exact this
                have hht_f : hasT = false := by simp [hasT, choiceHasTail, hjgl]
                have hsc := stepCnt_succ_ext v hl (m * l - 1)
                rw [show m * l - 1 + 1 = m * l by omega, stepCnt_mul_e] at hsc
                have hget_l : (v.get ⟨(m * l - 1) % l, Nat.mod_lt _ hl⟩).1 < 2 := by
                  simpa [hmod_end] using hjgl
                simp only [hget_l, ↓reduceIte] at hsc
                rw [← hie] at hsc
                have hie' : i'.1 = m * v.starCount - 1 := by dsimp [i']; omega
                rw [hht_f] at hx'; unfold xVarCount at hx'; simp at hx'; omega
              simp only [hxi, hx', ↓reduceDIte, List.map_cons, List.map_nil, substLit, ρ,
                choiceRhoExt_xVarIdx, hstep1, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                ↓reduceDIte, List.any_cons, List.any_nil, Bool.or_false,
                List.filterMap_cons, List.filterMap_nil, Sum.elim_inl]
              exact ⟨by simp, by simp⟩
            · have hxi : ¬ (i.1 < xVarCount l m false) := by
                intro hlt
                unfold xVarCount at hlt; simp only [Bool.false_eq_true, ↓reduceIte] at hlt
                have hle1 := stepCnt_mono_ext v hl (show i.1 + 1 ≤ m * l - 1 by omega)
                have hsc := stepCnt_succ_ext v hl (m * l - 1)
                rw [show m * l - 1 + 1 = m * l by omega, stepCnt_mul_e] at hsc
                have h1 : (m - 1 + 1) * l = m * l := by rw [show m - 1 + 1 = m by omega]
                rw [Nat.add_mul, Nat.one_mul] at h1
                have hmod_end : (m * l - 1) % l = l - 1 := by
                  rw [show m * l - 1 = (l - 1) + (m - 1) * l by omega, Nat.add_mul_mod_self_right,
                    Nat.mod_eq_of_lt (Nat.sub_lt hl Nat.one_pos)]
                unfold xVarCount at hx'
                cases hht : hasT with
                | true =>
                    simp only [hht, ↓reduceIte] at hx'
                    have : i'.1 + 1 ≤ m * v.starCount := by
                      rw [← hstep1]; exact Nat.le_trans hle1 (by omega)
                    omega
                | false =>
                    have hjgl : (v.get ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩).1 < 2 := by
                      by_contra hns; have : hasT = true := by simp [hasT, choiceHasTail, hns]
                      rw [this] at hht; cases hht
                    have hget_l : (v.get ⟨(m * l - 1) % l, Nat.mod_lt _ hl⟩).1 < 2 := by
                      simpa [hmod_end] using hjgl
                    simp only [hget_l, ↓reduceIte] at hsc
                    simp only [hht, Bool.false_eq_true, ↓reduceIte] at hx'
                    have : i'.1 + 1 ≤ m * v.starCount - 1 := by
                      rw [← hstep1]; exact Nat.le_trans hle1 (by omega)
                    omega
              simp only [hxi, hx', ↓reduceDIte, List.map_nil, List.any_nil, List.filterMap_nil,
                and_self]
          have hx_eq : clauseRestrictBool ρ (xChainClauseExt (k := l) (m := m) (n := n)
              (hasTail := false) (extra := extra) hl (by omega) i b) =
              some (@xChainClauseExt v.starCount m n extra hasT (by omega) (by omega) i' b) := by
            refine clauseRestrictBool_eq_some_of_map_h
              (xChainClauseExt_nodup (by omega) hm hn hasT (Or.inl (by
                calc 2 ≤ v.starCount := hk2
                _ = 1 * v.starCount := (Nat.one_mul _).symm
                _ ≤ m * v.starCount := Nat.mul_le_mul_right _ hm)) i' b)
              (extChainCNF_isNonTaut spec v.starCount m n (by omega) hm (by omega) hnq hasT (by
                apply List.mem_append_right; unfold chainXClausesExt
                exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i', List.mem_finRange i',
                  by cases b <;> simp⟩))) ?_ ?_
            · unfold xChainClauseExt aXStepLitsExt
              rw [List.map_append, List.any_append, Bool.or_eq_false_iff,
                List.map_append, List.any_append, Bool.or_eq_false_iff]
              have hgd : ((aGuardLitsExt (k := l) (m := m) (n := n) (extra := extra)
                  (hasTail := false) (by omega) jg b).map (substLit ρ)).any
                  (fun r => decide (r = .inr true)) = false := by
                simp [aGuardLitsExt, substLit, ρ, choiceRhoExt_wVarIdx, hjg]
              exact ⟨hgd, hprev.1, hnext.1⟩
            · unfold xChainClauseExt aXStepLitsExt
              rw [List.map_append, List.filterMap_append, List.map_append, List.filterMap_append]
              have hj_eq : (⟨starPrefix v jg.1,
                  starPrefix_lt_of_star_ext v hjg_lt hjg⟩ : Fin v.starCount) =
                  ⟨i'.1 % v.starCount, Nat.mod_lt _ hk_pos⟩ := Fin.ext hmod_eq.symm
              have hgd : (List.map (substLit ρ) (aGuardLitsExt (k := l) (m := m) (n := n)
                  (extra := extra) (hasTail := false) (by omega) jg b)).filterMap
                  (Sum.elim some (fun _ => none)) =
                  aGuardLitsExt (by omega) ⟨i'.1 % v.starCount, Nat.mod_lt _ hk_pos⟩ b := by
                simp only [aGuardLitsExt, List.map_cons, List.map_nil, substLit, ρ,
                  choiceRhoExt_wVarIdx, hjg, ↓reduceDIte, List.filterMap_cons,
                  List.filterMap_nil, Sum.elim_inl]
                rw [hj_eq]
              rw [hgd, hprev.2, hnext.2]
          rw [hx_eq] at hcb_eq; cases hcb_eq
          refine ⟨List.mem_append_left _ (List.mem_flatMap.mpr ⟨i', List.mem_finRange i',
            by cases b <;> simp⟩), ?_⟩
          exact xChainClauseExt_has_xVar (by omega) hm (by omega) hasT (Or.inl (by
            calc 2 ≤ v.starCount := hk2
            _ = 1 * v.starCount := (Nat.one_mul _).symm
            _ ≤ m * v.starCount := Nat.mul_le_mul_right _ hm)) _ _
        · by_cases hsat_b : !b = decide ((v.get jg).1 = 3)
          · have hdg : decide ((v.get jg).1 = 3) = !b := by
              cases b <;> cases h3 : decide ((v.get jg).1 = 3) <;> simp_all
            have hnone : clauseRestrictBool ρ (xChainClauseExt hl (by omega) i b) = none := by
              rw [clauseRestrict_none_iff]; left
              exact ⟨⟨wVarExtIdx jg ⟨0, by omega⟩, !b⟩, List.mem_append_left _ List.mem_cons_self, by
                dsimp only [substLit, ρ]; rw [choiceRhoExt_wVarIdx]
                simp only [hjg, ↓reduceDIte, hdg]; cases b <;> rfl⟩
            rw [hnone] at hcb_eq; cases hcb_eq
          · by_cases hi_last : i.1 < m * l - 1
            · have hsame : stepCnt v (i.1 + 1) = stepCnt v i.1 := by
                rw [stepCnt_succ_ext v hl]; dsimp only [jg] at hjg
                simp only [hjg, ↓reduceIte, Nat.add_zero]
              have hnone : clauseRestrictBool ρ (xChainClauseExt hl (by omega) i b) = none := by
                rw [clauseRestrict_none_iff]
                by_cases h0 : stepCnt v i.1 = 0
                · left
                  refine ⟨⟨xVarExtIdx i.1 (by unfold xVarCount; simp; exact hi_last), true⟩,
                    List.mem_append_right _ (List.mem_append_right _ (by
                      simp [xVarCount, hi_last])), ?_⟩
                  simp [substLit, ρ, choiceRhoExt_xVarIdx, hsame, h0]
                · have hi_pos : 0 < i.1 := by
                    by_contra hnz; have he0 : i.1 = 0 := by omega
                    have hz : stepCnt v 0 = 0 := by simp [stepCnt, starPrefix]
                    rw [he0] at h0; exact h0 hz
                  have hscp : 0 < stepCnt v i.1 := Nat.pos_of_ne_zero h0
                  have h1_b : i.1 - 1 < xVarCount l m false := by unfold xVarCount; simp; omega
                  have h2_b : i.1 < xVarCount l m false := by unfold xVarCount; simp; exact hi_last
                  have hlt1 : (⟨xVarExtIdx (i.1 - 1) h1_b, false⟩ :
                      Lit (extNumVars l m n false extra)) ∈
                      xChainClauseExt (k := l) (m := m) (n := n) (hasTail := false)
                        (extra := extra) hl (by omega) i b := by
                    unfold xChainClauseExt aXStepLitsExt
                    exact List.mem_append_right _ (List.mem_append_left _ (by simp [hi_pos]))
                  have hlt2 : (⟨xVarExtIdx i.1 h2_b, true⟩ :
                      Lit (extNumVars l m n false extra)) ∈
                      xChainClauseExt (k := l) (m := m) (n := n) (hasTail := false)
                        (extra := extra) hl (by omega) i b := by
                    unfold xChainClauseExt aXStepLitsExt
                    exact List.mem_append_right _ (List.mem_append_right _ (by simp [h2_b]))
                  have hbnd : stepCnt v (i.1 - 1 + 1) - 1 < xVarCount v.starCount m hasT :=
                    choiceRhoExt_xBound v hl hm (by omega)
                      (by rw [show i.1 - 1 + 1 = i.1 by omega]; exact hscp)
                  have hci : i.1 - 1 + 1 = i.1 := by omega
                  have hbnd' : stepCnt v i.1 - 1 < xVarCount v.starCount m hasT := by
                    rwa [← hci]
                  refine Or.inr ⟨_, hlt2, _, hlt1, ⟨xVarExtIdx (stepCnt v i.1 - 1) hbnd', true⟩,
                    ?_, ?_⟩
                  · dsimp only [substLit, ρ]; rw [choiceRhoExt_xVarIdx]
                    simp only [hsame, h0, ↓reduceDIte]
                  · dsimp only [substLit, ρ]; rw [choiceRhoExt_xVarIdx]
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
                have hs := stepCnt_succ_ext v hl i.1
                rw [show i.1 + 1 = m * l by omega, stepCnt_mul_e] at hs
                dsimp only [jg] at hjg
                simp only [hjg, ↓reduceIte, Nat.add_zero] at hs
                exact hs.symm
              have hxb : m * v.starCount - 1 < xVarCount v.starCount m hasT := by
                unfold xVarCount; rw [hht_t]; simp; omega
              let tailLit : Lit (extNumVars v.starCount m n hasT extra) :=
                ⟨xVarExtIdx (m * v.starCount - 1) hxb, false⟩
              have hxb_in : i.1 - 1 < xVarCount l m false := by unfold xVarCount; simp; omega
              have hi_nx : ¬ (i.1 < xVarCount l m false) := by unfold xVarCount; simp; omega
              have hxcl_eq : xChainClauseExt (k := l) (m := m) (n := n) (hasTail := false)
                  (extra := extra) hl (by omega) i b =
                  aGuardLitsExt (k := l) (m := m) (n := n) (hasTail := false) (extra := extra)
                    (by omega) jg b ++ [⟨xVarExtIdx (i.1 - 1) hxb_in, false⟩] := by
                unfold xChainClauseExt aXStepLitsExt
                simp only [hi_pos, hi_nx, ↓reduceDIte, List.append_nil]; rfl
              have hsub_g : ∀ q0 : Fin n,
                  substLit ρ ⟨wVarExtIdx (k := l) (m := m) (n := n) (hasTail := false)
                    (extra := extra) jg q0, !b⟩ = .inr false := fun q0 => by
                dsimp only [substLit, ρ]
                rw [choiceRhoExt_wVarIdx spec v hl hm (by omega) jg q0]
                simp only [hjg, ↓reduceDIte]
                cases b <;> cases hb3 : decide ((v.get jg).1 = 3) <;> simp_all
              have hsub_x : substLit ρ ⟨xVarExtIdx (k := l) (m := m) (n := n) (hasTail := false)
                  (extra := extra) (i.1 - 1) hxb_in, false⟩ = .inl tailLit := by
                dsimp only [substLit, ρ]
                rw [choiceRhoExt_xVarIdx spec v hl hm (by omega) hxb_in]
                have hc_m : stepCnt v (i.1 - 1 + 1) = m * v.starCount := by
                  rw [show i.1 - 1 + 1 = i.1 by omega, hsc_full]
                simp only [hc_m, Nat.ne_of_gt hpos_mk, ↓reduceDIte]; rfl
              have hc_tail : clauseRestrictBool ρ (xChainClauseExt (k := l) (m := m) (n := n)
                  (hasTail := false) (extra := extra) hl (by omega) i b) = some [tailLit] := by
                rw [hxcl_eq]
                refine clauseRestrictBool_eq_some_of_map_h (List.nodup_singleton tailLit)
                  (fun ⟨l1, h1, h2⟩ => by
                    simp only [List.mem_singleton] at h1 h2; subst h1
                    cases congrArg Lit.sign h2) ?_ ?_
                · unfold aGuardLitsExt
                  simp [hsub_g ⟨0, by omega⟩,
                    hsub_g ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩, hsub_x]
                · unfold aGuardLitsExt
                  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
                    hsub_g ⟨0, by omega⟩, hsub_g ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩,
                    hsub_x, List.filterMap_cons, List.filterMap_nil]
                  rfl
              rw [hc_tail] at hcb_eq; cases hcb_eq
              refine ⟨List.mem_append_right _ ?_, ?_⟩
              · unfold xTailClausesExt; simp [hht_t]; rfl
              · simp only [isWClauseBool, List.all_cons, List.all_nil, Bool.and_true,
                  tailLit, isWExtVar, xVarExtIdx]
                exact decide_eq_false (by
                  unfold xVarCount; dsimp only [hasT] at hht_t; rw [hht_t]; simp; omega)
      rcases hcb with rfl | rfl
      · obtain ⟨h1, h2⟩ := hx_ok true hc0'
        exact ⟨List.mem_append_right _ h1, fun _ => h2⟩
      · obtain ⟨h1, h2⟩ := hx_ok false hc0'
        exact ⟨List.mem_append_right _ h1, fun _ => h2⟩
  refine ⟨hwClause_ok, ?_, ?_⟩
  · intro j hj c hq hnw c' hc'
    have hs := π.valid j hj
    have heq : π.nodes[j]'hj = .axiomNode c :=
      Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hq])
    rw [heq] at hs
    exact (hax_mem_ok c hs.1 c' hc').2 hnw
  · intro j hj c hq c' hc'
    have hs := π.valid j hj
    have heq : π.nodes[j]'hj = .axiomNode c :=
      Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hq])
    rw [heq] at hs
    exact (hax_mem_ok c hs.1 c' hc').1

/-- **`[VLFK23, Lemma 5.6]` for `ExtChainCNF`:** Truncates and prunes any `NoWReuse`
`ExactGeneralRMADAG` refutation of `ExtChainCNF spec l m n false` under `choiceRhoExt spec v`,
yielding a valid `PruneWOnlyResult` into `ExtChainCNF spec v.starCount m n (choiceHasTail v hl)`. -/
theorem lemma_5_6_ext_pruneWOnly {extra extraMinQ l m n : Nat}
    (spec : ExtSpec extra extraMinQ) (v : ChoiceVec l) (hl : 0 < l) (hm : 0 < m)
    (hn : 2 ≤ n) (hnq : extraMinQ ≤ n) (hk2 : 2 ≤ v.starCount)
    (π : ExactGeneralRMADAG (ExtChainCNF spec l m n hl hm (by omega) hnq false))
    (h_no_w_reuse : ∀ j, (hj : j < π.nodes.length) →
      exactNodeDependsX isWExtVar π.nodes j = false →
      (∃ iL iR vv c, π.nodes[j] = .resolveNode iL iR vv c) →
      exactDAGOutdegree π.nodes j ≤ 1) :
    Nonempty (PruneWOnlyResult
      (ExtChainCNF spec v.starCount m n (by omega) hm (by omega) hnq (choiceHasTail v hl))
      π.nodes (choiceRhoExt spec v hl hm (by omega)) isWExtVar isWExtVar) := by
  have hl2 : 2 ≤ l := by
    rw [← starPrefix_full_ext v] at hk2
    unfold starPrefix at hk2
    have hfl := List.length_filter_le (fun c : Fin 4 => decide (c.1 < 2)) (v.toList.take l)
    have htk := List.length_take_le l v.toList
    omega
  have hmk2 : 2 ≤ m * l ∨ false = true := Or.inl (by
    calc 2 ≤ l := hl2
    _ = 1 * l := (Nat.one_mul l).symm
    _ ≤ m * l := Nat.mul_le_mul_right l hm)
  exact lemma_5_6_pruneWOnly π (choiceRhoExt (n := n) spec v hl hm (by omega)) isWExtVar isWExtVar
    (choiceRhoExt_substWPres spec v hl hm hn hnq hk2 π)
    (extChainCNF_last_depX spec hl hm (by omega) hnq false hmk2 π.valid π.nonempty π.last_nil)
    h_no_w_reuse

end PNP.MergeResolutionHierarchyBase




