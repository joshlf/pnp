/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.WeakAutomatabilityAndReflectionCore

/-!
# Polynomial-Size `Res(2)` and `Res(k + 1)` Refutations of `Res(k)` Reflection

This module constructs Atserias–Bonet (*ICALP 2002* / *Information and Computation* 2004,
Lemma 3.2) explicit polynomial-size `Res(2)` refutations of the `DAGRes` reflection split CNF,
and generalizes the construction uniformly to `Res(k + 1)` refuting the reflection split CNF
of `Res(k)` in polynomial size for every `k ≥ 1`.

## Overview

1. **Syntactic Reflection Encoding (`Section 1–2`):** Given `(k, n, m, s)` with `1 ≤ k`,
   `resKReflSplit k n m s` encodes on Bob's side a satisfying assignment `α : Fin n → Bool`
   for the `m`-clause CNF `F` represented by the shared code bits, and on Alice's side a
   valid `s`-line `Res(k)` derivation from `F` ending in the empty DNF `[]`, over a canonical
   enumeration of all `≤ k`-terms. At `k = 1` this gives `dagResReflSplitCNF n m s`, a
   `ReflectionSplit dagResSystem` via exact `DAGRes`-to-`Res(1)` translation.
2. **Satisfaction-Propagation in `Res(k + 1)` (`Section 3–4`):** Expressing "line `ℓ`
   evaluates to `true` under `α`" as the `(k + 1)`-DNF
   `⋁_{t} (present ℓ t ∧ ⋀_{l ∈ t} α(l))` allows inductive propagation across `ℓ = 0, ..., s - 1`
   to the empty DNF in polynomial size for every fixed `k ≥ 1`
   (`resKSucc_proves_resK_reflection_poly` and `res2_proves_dagRes_reflection_poly`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Res2ProvesResolutionReflection

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.DAGResolutionWidthSize (DAGResProof negLit negLit_negLit)
open PNP.BoundedDepthFregeAndInterpolation (SplitCNF splitVarX splitVarY splitVarZ
  isVarX isVarY isVarZ isAClause isBClause splitAssign splitAssign_varX splitAssign_varY
  splitAssign_varZ dagResSystem)
open PNP.ResKCoreAndHierarchy (ResKTerm ResKDNF isKDNF isKDNF_eq_true_iff isKDNF_mono
  clauseToDNF termSubBool termSubBool_eq_true_iff ResKStep resKStepsValid
  resKStepsValid_append resKStepsValid_isKDNF_inv ResKProof resKSystem ResKBuilder
  ResKBuilder.derived ResKBuilder.push ResKBuilder.get_mono dnfSize one_le_dnfSize
  dnfSize_clauseToDNF resKStepsSymbolSize resKStepsSymbolSize_append dagRes_to_res1_exact
  dagRes_to_res1_exact_lineCount)
open PNP.WeakAutomatabilityAndReflectionCore (codeVarCount codeIdxNat codeIdx
  codeIdxNat_lt codeIdxNat_div codeIdxNat_mod codeIdxNat_parity cnfCode cnfCode_codeIdx
  eval_iff_codeClauseSat ReflectionSplit ProvesReflectionPoly)

/-! ## Section 1: Term Enumeration and Reflection Variable Layout -/

section ReflectionEncoding

/-- Canonical list of all literals over `n` variables (`2 * n` entries). -/
def allLits (n : Nat) : List (Lit n) :=
  (List.finRange n).flatMap (fun i => [⟨i, true⟩, ⟨i, false⟩])

/-- Every literal `l : Lit n` belongs to `allLits n`. -/
theorem mem_allLits {n : Nat} (l : Lit n) : l ∈ allLits n := by
  unfold allLits
  rw [List.mem_flatMap]
  refine ⟨l.var, List.mem_finRange _, ?_⟩
  rcases l with ⟨i, b⟩
  cases b <;> simp

/-- `allLits n` has length `2 * n`. -/
@[simp] theorem allLits_length (n : Nat) : (allLits n).length = 2 * n := by
  unfold allLits
  rw [List.length_flatMap]
  simp [List.map_const', Nat.mul_comm]

/-- `allLits n` has no duplicate literals. -/
theorem allLits_nodup (n : Nat) : (allLits n).Nodup := by
  unfold allLits
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => by simp, ?_⟩
  refine (List.nodup_finRange n).imp (fun {i j} hij l hli hlj => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hli hlj
  rcases hli with rfl | rfl <;> rcases hlj with h | h <;>
    exact absurd (congrArg Lit.var h) hij

/-- Canonical list of all terms over `n` variables of length exactly `r`. -/
def termsOfLen (n : Nat) : Nat → List (ResKTerm n)
  | 0 => [[]]
  | r + 1 => (allLits n).flatMap (fun l => (termsOfLen n r).map (fun t => l :: t))

/-- Every term of length `r` belongs to `termsOfLen n r`. -/
theorem mem_termsOfLen {n : Nat} : ∀ {r : Nat} (t : ResKTerm n),
    t.length = r → t ∈ termsOfLen n r
  | 0, [], _ => by simp [termsOfLen]
  | 0, _ :: _, h => by simp at h
  | r + 1, [], h => by simp at h
  | r + 1, l :: t, h => by
      simp only [termsOfLen, List.mem_flatMap, List.mem_map]
      exact ⟨l, mem_allLits l, t, mem_termsOfLen t (by simp at h; exact h), rfl⟩

/-- Every element of `termsOfLen n r` has length `r`. -/
theorem length_of_mem_termsOfLen {n : Nat} : ∀ {r : Nat} {t : ResKTerm n},
    t ∈ termsOfLen n r → t.length = r
  | 0, t, h => by simp [termsOfLen] at h; subst h; rfl
  | r + 1, t, h => by
      simp only [termsOfLen, List.mem_flatMap, List.mem_map] at h
      obtain ⟨l, _, t', ht', rfl⟩ := h
      simp [length_of_mem_termsOfLen ht']

/-- Length of `termsOfLen n r` is `(2 * n) ^ r`. -/
theorem termsOfLen_length (n : Nat) : ∀ r : Nat, (termsOfLen n r).length = (2 * n) ^ r
  | 0 => rfl
  | r + 1 => by
      simp only [termsOfLen, List.length_flatMap, List.map_map, Function.comp_def,
        List.length_map, termsOfLen_length n r, List.map_const', List.sum_replicate,
        allLits_length, Nat.nsmul_eq_mul, Nat.pow_succ, Nat.mul_comm]

/-- `termsOfLen n r` has no duplicate terms. -/
theorem termsOfLen_nodup (n : Nat) : ∀ r : Nat, (termsOfLen n r).Nodup
  | 0 => by simp [termsOfLen]
  | r + 1 => by
      dsimp only [termsOfLen]
      rw [List.nodup_flatMap]
      refine ⟨fun l _ => ?_, ?_⟩
      · exact (termsOfLen_nodup n r).map (fun _ _ h => List.cons.inj h |>.2)
      · refine (allLits_nodup n).imp (fun {l₁ l₂} hne t ht₁ ht₂ => ?_)
        obtain ⟨t₁, _, rfl⟩ := List.mem_map.mp ht₁
        obtain ⟨t₂, _, heq⟩ := List.mem_map.mp ht₂
        exact hne (List.cons.inj heq).1.symm

/-- Canonical list of all terms over `n` variables of length at most `k`. -/
def allBoundedTerms (k n : Nat) : List (ResKTerm n) :=
  (List.range (k + 1)).flatMap (termsOfLen n)

/-- Every term of length `≤ k` belongs to `allBoundedTerms k n`. -/
theorem mem_allBoundedTerms {k n : Nat} {t : ResKTerm n} (ht : t.length ≤ k) :
    t ∈ allBoundedTerms k n := by
  unfold allBoundedTerms
  rw [List.mem_flatMap]
  exact ⟨t.length, List.mem_range.mpr (Nat.lt_succ_of_le ht), mem_termsOfLen t rfl⟩

/-- Every term in `allBoundedTerms k n` has length at most `k`. -/
theorem length_le_of_mem_allBoundedTerms {k n : Nat} {t : ResKTerm n}
    (ht : t ∈ allBoundedTerms k n) : t.length ≤ k := by
  unfold allBoundedTerms at ht
  rw [List.mem_flatMap] at ht
  obtain ⟨r, hr, hmem⟩ := ht
  rw [length_of_mem_termsOfLen hmem]
  exact Nat.lt_succ_iff.mp (List.mem_range.mp hr)

/-- `allBoundedTerms k n` has no duplicate terms. -/
theorem allBoundedTerms_nodup (k n : Nat) : (allBoundedTerms k n).Nodup := by
  unfold allBoundedTerms
  rw [List.nodup_flatMap]
  refine ⟨fun r _ => termsOfLen_nodup n r, ?_⟩
  refine List.nodup_range.imp (fun {r₁ r₂} hne t ht₁ ht₂ => ?_)
  have h1 := length_of_mem_termsOfLen ht₁
  have h2 := length_of_mem_termsOfLen ht₂
  omega

/-- `allBoundedTerms k n` has length bounded by `(k + 1) * (2 * n + 1) ^ k`. -/
theorem allBoundedTerms_length_le (k n : Nat) :
    (allBoundedTerms k n).length ≤ (k + 1) * (2 * n + 1) ^ k := by
  unfold allBoundedTerms
  rw [List.length_flatMap]
  calc ((List.range (k + 1)).map (fun r => (termsOfLen n r).length)).sum
      ≤ ((List.range (k + 1)).map (fun _ => (2 * n + 1) ^ k)).sum := by
        have : ∀ l : List Nat, (∀ r ∈ l, (termsOfLen n r).length ≤ (2 * n + 1) ^ k) →
            (l.map (fun r => (termsOfLen n r).length)).sum ≤
            (l.map (fun _ => (2 * n + 1) ^ k)).sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons x xs ih =>
              simp only [List.map_cons, List.sum_cons]
              exact Nat.add_le_add (hl x List.mem_cons_self)
                (ih (fun r hr => hl r (List.mem_cons_of_mem _ hr)))
        exact this _ (fun r hr => by
          rw [termsOfLen_length]
          have hr' : r ≤ k := Nat.lt_succ_iff.mp (List.mem_range.mp hr)
          calc (2 * n) ^ r ≤ (2 * n + 1) ^ r := Nat.pow_le_pow_left (by omega) r
            _ ≤ (2 * n + 1) ^ k := Nat.pow_le_pow_right (by omega) hr')
    _ = (k + 1) * (2 * n + 1) ^ k := by
        simp [List.map_const', List.length_range]

/-- Number of bounded terms `T(k, n)`. -/
def numTerms (k n : Nat) : Nat := (allBoundedTerms k n).length

/-- Every `numTerms k n` is positive (`[]` is always present). -/
theorem one_le_numTerms (k n : Nat) : 1 ≤ numTerms k n :=
  List.length_pos_of_mem (mem_allBoundedTerms (k := k) (t := []) (Nat.zero_le _))

/-- Index of a bounded term `t` in `allBoundedTerms k n`. -/
def termIdx (k n : Nat) (t : ResKTerm n) : Nat := (allBoundedTerms k n).idxOf t

/-- `termIdx k n t < numTerms k n` whenever `t.length ≤ k`. -/
theorem termIdx_lt {k n : Nat} {t : ResKTerm n} (ht : t.length ≤ k) :
    termIdx k n t < numTerms k n :=
  List.idxOf_lt_length_iff.mpr (mem_allBoundedTerms ht)

/-- Canonical `Fin (numTerms k n)` index for a bounded term `t`. -/
def termFin {k n : Nat} {t : ResKTerm n} (ht : t.length ≤ k) : Fin (numTerms k n) :=
  ⟨termIdx k n t, termIdx_lt ht⟩

/-- Retrieve the bounded term at index `tidx : Fin (numTerms k n)`. -/
def getTerm {k n : Nat} (tidx : Fin (numTerms k n)) : ResKTerm n :=
  (allBoundedTerms k n).get tidx

/-- Every retrieved term has length at most `k`. -/
theorem getTerm_length_le {k n : Nat} (tidx : Fin (numTerms k n)) :
    (getTerm tidx).length ≤ k :=
  length_le_of_mem_allBoundedTerms (List.get_mem _ tidx)

/-- Retrieving the term at `termFin ht` yields `t`. -/
@[simp] theorem getTerm_termFin {k n : Nat} {t : ResKTerm n} (ht : t.length ≤ k) :
    getTerm (termFin ht) = t := by
  dsimp only [getTerm, termFin, termIdx, List.get_eq_getElem]
  exact List.getElem_idxOf (termIdx_lt ht)

/-- `getTerm` is injective because `allBoundedTerms` is duplicate-free. -/
theorem getTerm_inj {k n : Nat} {t₁ t₂ : Fin (numTerms k n)}
    (h : getTerm t₁ = getTerm t₂) : t₁ = t₂ := by
  dsimp only [getTerm, List.get_eq_getElem] at h
  exact Fin.ext ((allBoundedTerms_nodup k n).getElem_inj_iff.mp h)

/-- `termFin` of `getTerm tidx` returns `tidx`. -/
@[simp] theorem termFin_getTerm {k n : Nat} (tidx : Fin (numTerms k n)) :
    termFin (getTerm_length_le tidx) = tidx :=
  getTerm_inj (getTerm_termFin _)

/-- Alice's stride per derivation line `ℓ`. -/
def aliceStride (k n m s : Nat) : Nat :=
  4 + m + 2 * s + 4 * numTerms k n

/-- Alice's total private variable count in `resKReflSplit k n m s`. -/
def aliceVarCount (k n m s : Nat) : Nat :=
  s * aliceStride k n m s

/-- Alice variable index for `kind ℓ op`. -/
def varKind {k n m s : Nat} (ℓ : Fin s) (op : Fin 4) : Fin (aliceVarCount k n m s) :=
  ⟨ℓ.val * aliceStride k n m s + op.val, by
    have := ℓ.isLt; have := op.isLt; unfold aliceVarCount aliceStride; nlinarith⟩

/-- Alice variable index for `axCl ℓ j`. -/
def varAxCl {k n m s : Nat} (ℓ : Fin s) (j : Fin m) : Fin (aliceVarCount k n m s) :=
  ⟨ℓ.val * aliceStride k n m s + 4 + j.val, by
    have := ℓ.isLt; have := j.isLt; unfold aliceVarCount aliceStride; nlinarith⟩

/-- Alice variable index for `prem1 ℓ u`. -/
def varPrem1 {k n m s : Nat} (ℓ u : Fin s) : Fin (aliceVarCount k n m s) :=
  ⟨ℓ.val * aliceStride k n m s + 4 + m + u.val, by
    have := ℓ.isLt; have := u.isLt; unfold aliceVarCount aliceStride; nlinarith⟩

/-- Alice variable index for `prem2 ℓ u`. -/
def varPrem2 {k n m s : Nat} (ℓ u : Fin s) : Fin (aliceVarCount k n m s) :=
  ⟨ℓ.val * aliceStride k n m s + 4 + m + s + u.val, by
    have := ℓ.isLt; have := u.isLt; unfold aliceVarCount aliceStride; nlinarith⟩

/-- Alice variable index for `present ℓ tidx`. -/
def varPresent {k n m s : Nat} (ℓ : Fin s) (tidx : Fin (numTerms k n)) :
    Fin (aliceVarCount k n m s) :=
  ⟨ℓ.val * aliceStride k n m s + 4 + m + 2 * s + tidx.val, by
    have := ℓ.isLt; have := tidx.isLt; unfold aliceVarCount aliceStride; nlinarith⟩

/-- Alice variable index for `w1 ℓ tidx` (witness `t` for `cut` or `t₁` for `andIntro`). -/
def varW1 {k n m s : Nat} (ℓ : Fin s) (tidx : Fin (numTerms k n)) :
    Fin (aliceVarCount k n m s) :=
  ⟨ℓ.val * aliceStride k n m s + 4 + m + 2 * s + numTerms k n + tidx.val, by
    have := ℓ.isLt; have := tidx.isLt; unfold aliceVarCount aliceStride; nlinarith⟩

/-- Alice variable index for `w2 ℓ tidx` (witness `t₂` for `andIntro`). -/
def varW2 {k n m s : Nat} (ℓ : Fin s) (tidx : Fin (numTerms k n)) :
    Fin (aliceVarCount k n m s) :=
  ⟨ℓ.val * aliceStride k n m s + 4 + m + 2 * s + 2 * numTerms k n + tidx.val, by
    have := ℓ.isLt; have := tidx.isLt; unfold aliceVarCount aliceStride; nlinarith⟩

/-- Alice variable index for `wOut ℓ tidx` (witness `t` for `andIntro`). -/
def varWOut {k n m s : Nat} (ℓ : Fin s) (tidx : Fin (numTerms k n)) :
    Fin (aliceVarCount k n m s) :=
  ⟨ℓ.val * aliceStride k n m s + 4 + m + 2 * s + 3 * numTerms k n + tidx.val, by
    have := ℓ.isLt; have := tidx.isLt; unfold aliceVarCount aliceStride; nlinarith⟩

/-- Bob's private variable count: `α` bits (`n`) plus clause-witness bits `satLit` (`2 * m * n`). -/
def bobVarCount (n m : Nat) : Nat := n + codeVarCount n m

/-- Bob variable index for assignment bit `α i`. -/
def bobVarAlpha {n m : Nat} (i : Fin n) : Fin (bobVarCount n m) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩

/-- Bob variable index for clause-witness `satLit j i b`. -/
def bobVarSat {n m : Nat} (j : Fin m) (i : Fin n) (b : Bool) : Fin (bobVarCount n m) :=
  ⟨n + (codeIdx j i b).val, by
    have := (codeIdx j i b).isLt
    unfold bobVarCount
    omega⟩

/-- Total variable count of `resKReflSplit k n m s`. -/
abbrev totalReflVars (k n m s : Nat) : Nat :=
  aliceVarCount k n m s + bobVarCount n m + codeVarCount n m

/-- Shorthand for an Alice literal in the reflection split variable space. -/
def aLit (k n m s : Nat) (v : Fin (aliceVarCount k n m s)) (sign : Bool) :
    Lit (totalReflVars k n m s) :=
  ⟨splitVarX _ (bobVarCount n m) (codeVarCount n m) v, sign⟩

/-- Shorthand for a Bob `α`-literal (`α i = sign`) in the reflection split variable space. -/
def bLit (k n m s : Nat) (i : Fin n) (sign : Bool) :
    Lit (totalReflVars k n m s) :=
  ⟨splitVarY (aliceVarCount k n m s) (bobVarCount n m) (codeVarCount n m) (bobVarAlpha i), sign⟩

/-- Shorthand for a Bob `satLit` literal in the reflection split variable space. -/
def bSatLit (k n m s : Nat) (j : Fin m) (i : Fin n) (b sign : Bool) :
    Lit (totalReflVars k n m s) :=
  ⟨splitVarY (aliceVarCount k n m s) (bobVarCount n m) (codeVarCount n m) (bobVarSat j i b), sign⟩

/-- Shorthand for a shared code literal (`codeIdx j i b = sign`) in the reflection space. -/
def zLit (k n m s : Nat) (j : Fin m) (i : Fin n) (b sign : Bool) :
    Lit (totalReflVars k n m s) :=
  ⟨splitVarZ (aliceVarCount k n m s) (bobVarCount n m) (codeVarCount n m) (codeIdx j i b), sign⟩

/-- Every `aLit` is an `A`-clause literal (`!isVarY`). -/
theorem aLit_not_varY (k n m s : Nat) (v : Fin (aliceVarCount k n m s)) (sign : Bool) :
    isVarY (aliceVarCount k n m s) (bobVarCount n m) (codeVarCount n m)
      (aLit k n m s v sign).var = false := by
  dsimp only [aLit, isVarY, splitVarX]
  simp [Nat.not_le.mpr v.isLt]

/-- Every `zLit` is a `B`-clause literal (`!isVarX`). -/
theorem zLit_not_varX (k n m s : Nat) (j : Fin m) (i : Fin n) (b sign : Bool) :
    isVarX (aliceVarCount k n m s) (bobVarCount n m) (codeVarCount n m)
      (zLit k n m s j i b sign).var = false := by
  dsimp only [zLit, isVarX, splitVarZ]
  simp only [decide_eq_false_iff_not, Nat.not_lt]; omega

/-- Every `zLit` is an `A`-clause literal (`!isVarY`). -/
theorem zLit_not_varY (k n m s : Nat) (j : Fin m) (i : Fin n) (b sign : Bool) :
    isVarY (aliceVarCount k n m s) (bobVarCount n m) (codeVarCount n m)
      (zLit k n m s j i b sign).var = false := by
  dsimp only [zLit, isVarY, splitVarZ]
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right; omega

/-- Every `bLit` is a `B`-clause literal (`!isVarX`). -/
theorem bLit_not_varX (k n m s : Nat) (i : Fin n) (sign : Bool) :
    isVarX (aliceVarCount k n m s) (bobVarCount n m) (codeVarCount n m)
      (bLit k n m s i sign).var = false := by
  dsimp only [bLit, isVarX, splitVarY]
  simp only [decide_eq_false_iff_not, Nat.not_lt]; omega

/-- Every `bSatLit` is a `B`-clause literal (`!isVarX`). -/
theorem bSatLit_not_varX (k n m s : Nat) (j : Fin m) (i : Fin n) (b sign : Bool) :
    isVarX (aliceVarCount k n m s) (bobVarCount n m) (codeVarCount n m)
      (bSatLit k n m s j i b sign).var = false := by
  dsimp only [bSatLit, isVarX, splitVarY]
  simp only [decide_eq_false_iff_not, Nat.not_lt]; omega

end ReflectionEncoding

/-! ## Section 2: `Res(k)` Reflection Split CNF and Both Sides (`proofSide`, `satSide`) -/

section ReflectionSplitCNF

/-- Bob's clauses asserting that `α` satisfies every coded clause `j : Fin m` via
witness variables `satLit j i b`. -/
def bobClauses (k n m s : Nat) : CNF (totalReflVars k n m s) :=
  (List.finRange m).flatMap fun j =>
    [((allLits n).map fun l => bSatLit k n m s j l.var l.sign true)] ++
    (allLits n).flatMap fun l =>
      [ [bSatLit k n m s j l.var l.sign false, zLit k n m s j l.var l.sign true]
      , [bSatLit k n m s j l.var l.sign false, bLit k n m s l.var l.sign] ]

/-- Every clause in `bobClauses` is a valid `B`-clause. -/
theorem bobClauses_onlyYZ (k n m s : Nat) :
    ∀ c ∈ bobClauses k n m s,
      isBClause (aliceVarCount k n m s) (bobVarCount n m) (codeVarCount n m) c = true := by
  intro c hc
  unfold bobClauses at hc
  rw [List.mem_flatMap] at hc
  obtain ⟨j, _, hj⟩ := hc
  rcases List.mem_append.mp hj with hc1 | hc2
  · rw [List.mem_singleton] at hc1; subst hc1
    rw [isBClause, List.all_eq_true]
    intro l hl
    obtain ⟨l₀, _, rfl⟩ := List.mem_map.mp hl
    simp [bSatLit_not_varX]
  · rw [List.mem_flatMap] at hc2
    obtain ⟨l₀, _, hl₀⟩ := hc2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl₀
    rcases hl₀ with rfl | rfl
    · simp [isBClause, bSatLit_not_varX, zLit_not_varX]
    · simp [isBClause, bSatLit_not_varX, bLit_not_varX]

/-- List of indices `u : Fin s` strictly preceding `ℓ : Fin s`. -/
def prevLines {s : Nat} (ℓ : Fin s) : List (Fin s) :=
  (List.finRange s).filter (fun u => decide (u.val < ℓ.val))

/-- Membership characterization for `prevLines ℓ`. -/
theorem mem_prevLines_iff {s : Nat} {ℓ u : Fin s} : u ∈ prevLines ℓ ↔ u.val < ℓ.val := by
  simp [prevLines]

/-- List of term indices `sidx : Fin (numTerms k n)` whose term is a subterm of `getTerm tidx`. -/
def subTermIdxs (k n : Nat) (tidx : Fin (numTerms k n)) : List (Fin (numTerms k n)) :=
  (List.finRange (numTerms k n)).filter (fun sidx => termSubBool (getTerm sidx) (getTerm tidx))

/-- Membership characterization for `subTermIdxs k n tidx`. -/
theorem mem_subTermIdxs_iff {k n : Nat} {tidx sidx : Fin (numTerms k n)} :
    sidx ∈ subTermIdxs k n tidx ↔ ∀ l ∈ getTerm sidx, l ∈ getTerm tidx := by
  simp [subTermIdxs, termSubBool_eq_true_iff]

/-- Generic transfer clauses asserting that if line `ℓ` uses rule `op` and premise `premVar` at
line `u` with active witness `wVar tidx`, then every term `sidx ≠ tidx` on line `u` transfers to
line `ℓ`. -/
def transferClauses (k n m s : Nat) (ℓ : Fin s) (op : Fin 4)
    (varPrem : Fin s → Fin s → Fin (aliceVarCount k n m s))
    (varWit : Fin s → Fin (numTerms k n) → Fin (aliceVarCount k n m s)) :
    CNF (totalReflVars k n m s) :=
  (prevLines ℓ).flatMap fun u =>
    (List.finRange (numTerms k n)).flatMap fun tidx =>
      ((List.finRange (numTerms k n)).filter (fun sidx => decide (sidx ≠ tidx))).map fun sidx =>
        [ aLit k n m s (varKind ℓ op) false
        , aLit k n m s (varPrem ℓ u) false
        , aLit k n m s (varWit ℓ tidx) false
        , aLit k n m s (varPresent u sidx) false
        , aLit k n m s (varPresent ℓ sidx) true ]

/-- Alice's clauses for line `ℓ : Fin s` in `resKReflSplit k n m s` (`1 ≤ k`). -/
def aliceLineClauses (k n m s : Nat) (hk : 1 ≤ k) (ℓ : Fin s) : CNF (totalReflVars k n m s) :=
  -- Rule selector
  [ [ aLit k n m s (varKind ℓ 0) true, aLit k n m s (varKind ℓ 1) true
    , aLit k n m s (varKind ℓ 2) true, aLit k n m s (varKind ℓ 3) true ] ] ++
  -- Op 0: Axiom
  [ aLit k n m s (varKind ℓ 0) false ::
      (List.finRange m).map (fun j => aLit k n m s (varAxCl ℓ j) true) ] ++
  (List.finRange m).flatMap (fun j =>
    (allLits n).map fun l =>
      let tidx := termFin (k := k) (t := [l]) (by simp; exact hk)
      [ aLit k n m s (varKind ℓ 0) false
      , aLit k n m s (varAxCl ℓ j) false
      , zLit k n m s j l.var l.sign false
      , aLit k n m s (varPresent ℓ tidx) true ]) ++
  -- Op 1: Weaken
  [ aLit k n m s (varKind ℓ 1) false ::
      (prevLines ℓ).map (fun u => aLit k n m s (varPrem1 ℓ u) true) ] ++
  (prevLines ℓ).flatMap (fun u =>
    (List.finRange (numTerms k n)).map fun tidx =>
      [ aLit k n m s (varKind ℓ 1) false
      , aLit k n m s (varPrem1 ℓ u) false
      , aLit k n m s (varPresent u tidx) false ] ++
      (subTermIdxs k n tidx).map (fun sidx => aLit k n m s (varPresent ℓ sidx) true)) ++
  -- Op 2: AndIntro
  [ aLit k n m s (varKind ℓ 2) false ::
      (prevLines ℓ).map (fun u => aLit k n m s (varPrem1 ℓ u) true)
  , aLit k n m s (varKind ℓ 2) false ::
      (prevLines ℓ).map (fun u => aLit k n m s (varPrem2 ℓ u) true)
  , aLit k n m s (varKind ℓ 2) false ::
      (List.finRange (numTerms k n)).map (fun tidx => aLit k n m s (varW1 ℓ tidx) true)
  , aLit k n m s (varKind ℓ 2) false ::
      (List.finRange (numTerms k n)).map (fun tidx => aLit k n m s (varW2 ℓ tidx) true)
  , aLit k n m s (varKind ℓ 2) false ::
      (List.finRange (numTerms k n)).map (fun tidx => aLit k n m s (varWOut ℓ tidx) true) ] ++
  transferClauses k n m s ℓ 2 varPrem1 varW1 ++
  transferClauses k n m s ℓ 2 varPrem2 varW2 ++
  (List.finRange (numTerms k n)).map (fun tidx =>
    [ aLit k n m s (varKind ℓ 2) false
    , aLit k n m s (varWOut ℓ tidx) false
    , aLit k n m s (varPresent ℓ tidx) true ]) ++
  (List.finRange (numTerms k n)).flatMap (fun tidx₁ =>
    (List.finRange (numTerms k n)).flatMap fun tidx₂ =>
      ((List.finRange (numTerms k n)).filter (fun tidx =>
        !((getTerm tidx).all fun l =>
          decide (l ∈ getTerm tidx₁) || decide (l ∈ getTerm tidx₂)))).map fun tidx =>
        [ aLit k n m s (varKind ℓ 2) false
        , aLit k n m s (varW1 ℓ tidx₁) false
        , aLit k n m s (varW2 ℓ tidx₂) false
        , aLit k n m s (varWOut ℓ tidx) false ]) ++
  -- Op 3: Cut
  [ aLit k n m s (varKind ℓ 3) false ::
      (prevLines ℓ).map (fun u => aLit k n m s (varPrem1 ℓ u) true)
  , aLit k n m s (varKind ℓ 3) false ::
      (prevLines ℓ).map (fun u => aLit k n m s (varPrem2 ℓ u) true)
  , aLit k n m s (varKind ℓ 3) false ::
      (List.finRange (numTerms k n)).map (fun tidx => aLit k n m s (varW1 ℓ tidx) true) ] ++
  transferClauses k n m s ℓ 3 varPrem1 varW1 ++
  (prevLines ℓ).flatMap (fun u₂ =>
    (List.finRange (numTerms k n)).flatMap fun tidx =>
      ((List.finRange (numTerms k n)).filter (fun sidx =>
        !((getTerm tidx).any fun l => decide (getTerm sidx = [negLit l])))).map fun sidx =>
        [ aLit k n m s (varKind ℓ 3) false
        , aLit k n m s (varPrem2 ℓ u₂) false
        , aLit k n m s (varW1 ℓ tidx) false
        , aLit k n m s (varPresent u₂ sidx) false
        , aLit k n m s (varPresent ℓ sidx) true ])

/-- Alice's clauses for `resKReflSplit k n m s` (`1 ≤ k`). For `s = 0` emits `[[]]` so no
proof of size `≤ 0` exists and the split CNF is immediately refutable. -/
def aliceClauses (k n m s : Nat) (hk : 1 ≤ k) : CNF (totalReflVars k n m s) :=
  match s with
  | 0 => [[]]
  | s' + 1 =>
      (List.finRange (s' + 1)).flatMap (aliceLineClauses k n m (s' + 1) hk) ++
      (List.finRange (numTerms k n)).map fun tidx =>
        [aLit k n m (s' + 1) (varPresent ⟨s', Nat.lt_succ_self s'⟩ tidx) false]

private theorem isAClause_of_all_aLit_or_zLit {k n m s : Nat}
    {c : Clause (totalReflVars k n m s)}
    (h : ∀ lt ∈ c, (∃ v sg, lt = aLit k n m s v sg) ∨ (∃ j i b sg, lt = zLit k n m s j i b sg)) :
    isAClause (aliceVarCount k n m s) (bobVarCount n m) (codeVarCount n m) c = true := by
  rw [isAClause, List.all_eq_true]
  intro lt hlt
  rcases h lt hlt with ⟨v, sg, rfl⟩ | ⟨j, i, b, sg, rfl⟩
  · simp [aLit_not_varY]
  · simp [zLit_not_varY]

private theorem transferClauses_onlyXZ (k n m s : Nat) (ℓ : Fin s) (op : Fin 4)
    (varPrem : Fin s → Fin s → Fin (aliceVarCount k n m s))
    (varWit : Fin s → Fin (numTerms k n) → Fin (aliceVarCount k n m s)) :
    ∀ c ∈ transferClauses k n m s ℓ op varPrem varWit,
      isAClause (aliceVarCount k n m s) (bobVarCount n m) (codeVarCount n m) c = true := by
  intro c hc
  unfold transferClauses at hc
  rw [List.mem_flatMap] at hc; obtain ⟨u, _, hc⟩ := hc
  rw [List.mem_flatMap] at hc; obtain ⟨tidx, _, hc⟩ := hc
  rw [List.mem_map] at hc; obtain ⟨sidx, _, rfl⟩ := hc
  refine isAClause_of_all_aLit_or_zLit fun lt hlt => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
  rcases hlt with rfl | rfl | rfl | rfl | rfl <;> exact Or.inl ⟨_, _, rfl⟩

/-- Every clause in `aliceClauses` is a valid `A`-clause. -/
theorem aliceClauses_onlyXZ (k n m s : Nat) (hk : 1 ≤ k) :
    ∀ c ∈ aliceClauses k n m s hk,
      isAClause (aliceVarCount k n m s) (bobVarCount n m) (codeVarCount n m) c = true := by
  intro c hc
  unfold aliceClauses at hc
  cases s with
  | zero =>
      simp only [List.mem_singleton] at hc; subst hc; rfl
  | succ s' =>
      simp only at hc
      rcases List.mem_append.mp hc with hline | hfinal
      · rw [List.mem_flatMap] at hline
        obtain ⟨ℓ, _, hline⟩ := hline
        unfold aliceLineClauses at hline
        simp only [List.mem_append] at hline
        rcases hline with (((((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12) | h13
        · rw [List.mem_singleton] at h1; subst h1
          exact isAClause_of_all_aLit_or_zLit fun lt hlt => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
            rcases hlt with rfl | rfl | rfl | rfl <;> exact Or.inl ⟨_, _, rfl⟩
        · rw [List.mem_singleton] at h2; subst h2
          exact isAClause_of_all_aLit_or_zLit fun lt hlt => by
            rcases List.mem_cons.mp hlt with rfl | hlt
            · exact Or.inl ⟨_, _, rfl⟩
            · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hlt; exact Or.inl ⟨_, _, rfl⟩
        · rw [List.mem_flatMap] at h3; obtain ⟨j, _, h3⟩ := h3
          rw [List.mem_map] at h3; obtain ⟨l, _, rfl⟩ := h3
          exact isAClause_of_all_aLit_or_zLit fun lt hlt => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
            rcases hlt with rfl | rfl | rfl | rfl
            · exact Or.inl ⟨_, _, rfl⟩
            · exact Or.inl ⟨_, _, rfl⟩
            · exact Or.inr ⟨_, _, _, _, rfl⟩
            · exact Or.inl ⟨_, _, rfl⟩
        · rw [List.mem_singleton] at h4; subst h4
          exact isAClause_of_all_aLit_or_zLit fun lt hlt => by
            rcases List.mem_cons.mp hlt with rfl | hlt
            · exact Or.inl ⟨_, _, rfl⟩
            · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hlt; exact Or.inl ⟨_, _, rfl⟩
        · rw [List.mem_flatMap] at h5; obtain ⟨u, _, h5⟩ := h5
          rw [List.mem_map] at h5; obtain ⟨tidx, _, rfl⟩ := h5
          exact isAClause_of_all_aLit_or_zLit fun lt hlt => by
            rcases List.mem_append.mp hlt with hlt | hlt
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
              rcases hlt with rfl | rfl | rfl <;> exact Or.inl ⟨_, _, rfl⟩
            · obtain ⟨sidx, _, rfl⟩ := List.mem_map.mp hlt; exact Or.inl ⟨_, _, rfl⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h6
          rcases h6 with rfl | rfl | rfl | rfl | rfl <;>
            exact isAClause_of_all_aLit_or_zLit fun lt hlt => by
              rcases List.mem_cons.mp hlt with rfl | hlt
              · exact Or.inl ⟨_, _, rfl⟩
              · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hlt; exact Or.inl ⟨_, _, rfl⟩
        · exact transferClauses_onlyXZ _ _ _ _ _ _ _ _ c h7
        · exact transferClauses_onlyXZ _ _ _ _ _ _ _ _ c h8
        · rw [List.mem_map] at h9; obtain ⟨tidx, _, rfl⟩ := h9
          exact isAClause_of_all_aLit_or_zLit fun lt hlt => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
            rcases hlt with rfl | rfl | rfl <;> exact Or.inl ⟨_, _, rfl⟩
        · rw [List.mem_flatMap] at h10; obtain ⟨tidx₁, _, h10⟩ := h10
          rw [List.mem_flatMap] at h10; obtain ⟨tidx₂, _, h10⟩ := h10
          rw [List.mem_map] at h10; obtain ⟨tidx, _, rfl⟩ := h10
          exact isAClause_of_all_aLit_or_zLit fun lt hlt => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
            rcases hlt with rfl | rfl | rfl | rfl <;> exact Or.inl ⟨_, _, rfl⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h11
          rcases h11 with rfl | rfl | rfl <;>
            exact isAClause_of_all_aLit_or_zLit fun lt hlt => by
              rcases List.mem_cons.mp hlt with rfl | hlt
              · exact Or.inl ⟨_, _, rfl⟩
              · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hlt; exact Or.inl ⟨_, _, rfl⟩
        · exact transferClauses_onlyXZ _ _ _ _ _ _ _ _ c h12
        · rw [List.mem_flatMap] at h13; obtain ⟨u₂, _, h13⟩ := h13
          rw [List.mem_flatMap] at h13; obtain ⟨tidx, _, h13⟩ := h13
          rw [List.mem_map] at h13; obtain ⟨sidx, _, rfl⟩ := h13
          exact isAClause_of_all_aLit_or_zLit fun lt hlt => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
            rcases hlt with rfl | rfl | rfl | rfl | rfl <;> exact Or.inl ⟨_, _, rfl⟩
      · rw [List.mem_map] at hfinal; obtain ⟨tidx, _, rfl⟩ := hfinal
        exact isAClause_of_all_aLit_or_zLit fun lt hlt => by
          rw [List.mem_singleton] at hlt; subst hlt; exact Or.inl ⟨_, _, rfl⟩

/-- The `Res(k)` reflection split CNF (`k ≥ 1`, `n` variables, `m` clauses, `s` lines). -/
def resKReflSplit (k n m s : Nat) (hk : 1 ≤ k) :
    SplitCNF (aliceVarCount k n m s) (bobVarCount n m) (codeVarCount n m) where
  clausesA := aliceClauses k n m s hk
  clausesB := bobClauses k n m s
  onlyXZ := aliceClauses_onlyXZ k n m s hk
  onlyYZ := bobClauses_onlyYZ k n m s

/-- The `DAGRes` reflection split CNF `dagResReflSplitCNF n m s` is the `k = 1` instance. -/
def dagResReflSplitCNF (n m s : Nat) :
    SplitCNF (aliceVarCount 1 n m s) (bobVarCount n m) (codeVarCount n m) :=
  resKReflSplit 1 n m s (Nat.le_refl 1)

end ReflectionSplitCNF

/-! ## Section 3: Witness Assignments for `satSide` and `proofSide` -/

section ReflectionWitnesses

/-- Bob's witness assignment for a CNF `F` satisfied by `α`. -/
def bobWitness {n m : Nat} (F : CNF n) (α : Assignment n) : Assignment (bobVarCount n m) :=
  fun v =>
    if hv : v.val < n then α ⟨v.val, hv⟩
    else if hn : 0 < n then
      let idx := v.val - n
      cnfCode F m ⟨idx, by have := v.isLt; unfold bobVarCount at this; omega⟩ &&
        (α ⟨idx / 2 % n, Nat.mod_lt _ hn⟩ == (idx % 2 == 1))
    else false

/-- Evaluating `bobWitness` on an `α`-variable yields `α i`. -/
@[simp] theorem bobWitness_alpha {n m : Nat} (F : CNF n) (α : Assignment n) (i : Fin n) :
    bobWitness (m := m) F α (bobVarAlpha i) = α i := by
  dsimp only [bobWitness, bobVarAlpha]
  simp [i.isLt]

/-- Evaluating `bobWitness` on a clause-satisfaction bit yields `cnfCode F m (codeIdx j i b) && (α i == b)`. -/
@[simp] theorem bobWitness_sat {n m : Nat} (F : CNF n) (α : Assignment n)
    (j : Fin m) (i : Fin n) (b : Bool) :
    bobWitness F α (bobVarSat j i b) =
      (cnfCode F m (codeIdx j i b) && (α i == b)) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hnot : ¬ (n + (codeIdx j i b).val < n) := by omega
  dsimp only [bobWitness, bobVarSat]
  simp only [hnot, ↓reduceDIte, hn]
  have hsub : n + (codeIdx j i b).val - n = (codeIdx j i b).val := by omega
  simp only [hsub, Fin.eta]
  have hmod : (codeIdx j i b).val / 2 % n = i.val := codeIdxNat_mod j.val i.val i.isLt b
  have hpar : ((codeIdx j i b).val % 2 == 1) = b := codeIdxNat_parity n j.val i.val b
  simp only [hmod, hpar, Fin.eta]

/-- **Bob's side of `resKReflSplit`:** if `F.eval α = true`, then `(resKReflSplit k n m s hk).evalB`
is satisfied by `bobWitness F α` on `cnfCode F m`. -/
theorem resKReflSplit_satSide (k n m s : Nat) (hk : 1 ≤ k) (F : CNF n) (hm : F.length = m)
    (α : Assignment n) (hα : F.eval α = true) :
    (resKReflSplit k n m s hk).evalB (bobWitness F α) (cnfCode F m) = true := by
  dsimp only [SplitCNF.evalB, resKReflSplit]
  rw [PNP.PigeonholeTreeResolution.CNF.eval_eq_true_iff]
  intro c hc
  unfold bobClauses at hc
  rw [List.mem_flatMap] at hc
  obtain ⟨j, _, hj⟩ := hc
  rcases List.mem_append.mp hj with hc1 | hc2
  · rw [List.mem_singleton] at hc1; subst hc1
    obtain ⟨i, b, hcCode, hαi⟩ := (eval_iff_codeClauseSat F hm α).mp hα j
    rw [PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff]
    refine ⟨bSatLit k n m s j i b true, List.mem_map.mpr ⟨⟨i, b⟩, mem_allLits _, rfl⟩, ?_⟩
    simp [PNP.PigeonholeTreeResolution.Lit.eval, bSatLit, hcCode, hαi]
  · rw [List.mem_flatMap] at hc2
    obtain ⟨l, _, hl⟩ := hc2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rw [PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff]
    rcases hl with rfl | rfl
    · cases hsat : bobWitness F α (bobVarSat j l.var l.sign) with
      | false =>
          refine ⟨bSatLit k n m s j l.var l.sign false, List.mem_cons_self, ?_⟩
          simp [PNP.PigeonholeTreeResolution.Lit.eval, bSatLit, hsat]
      | true =>
          rw [bobWitness_sat, Bool.and_eq_true] at hsat
          refine ⟨zLit k n m s j l.var l.sign true,
            List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          simp [PNP.PigeonholeTreeResolution.Lit.eval, zLit, hsat.1]
    · cases hsat : bobWitness F α (bobVarSat j l.var l.sign) with
      | false =>
          refine ⟨bSatLit k n m s j l.var l.sign false, List.mem_cons_self, ?_⟩
          simp [PNP.PigeonholeTreeResolution.Lit.eval, bSatLit, hsat]
      | true =>
          rw [bobWitness_sat, Bool.and_eq_true] at hsat
          refine ⟨bLit k n m s l.var l.sign,
            List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          simp [PNP.PigeonholeTreeResolution.Lit.eval, bLit, hsat.2]

private theorem div_mod_stride {a b S : Nat} (hb : b < S) :
    (a * S + b) / S = a ∧ (a * S + b) % S = b := by
  have hS : 0 < S := Nat.lt_of_le_of_lt (Nat.zero_le _) hb
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt hb, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  exact ⟨rfl, rfl⟩

/-- Per-line offset decoder for `mkAliceAssign`. -/
def mkAliceAssignAux (k n m s : Nat)
    (kindAt : Fin s → Fin 4) (axAt : Fin s → Fin m)
    (p1At p2At : Fin s → Fin s) (presAt : Fin s → Fin (numTerms k n) → Bool)
    (w1At w2At wOutAt : Fin s → Fin (numTerms k n)) (ℓ : Fin s) (off : Nat) : Bool :=
  let T := numTerms k n
  if off < 4 then decide ((kindAt ℓ).val = off)
  else if off < 4 + m then decide ((axAt ℓ).val = off - 4)
  else if off < 4 + m + s then decide ((p1At ℓ).val = off - (4 + m))
  else if h4 : off < 4 + m + 2 * s then decide ((p2At ℓ).val = off - (4 + m + s))
  else if hoff : off < 4 + m + 2 * s + T then
    presAt ℓ ⟨off - (4 + m + 2 * s), by omega⟩
  else if off < 4 + m + 2 * s + 2 * T then
    decide ((w1At ℓ).val = off - (4 + m + 2 * s + T))
  else if off < 4 + m + 2 * s + 3 * T then
    decide ((w2At ℓ).val = off - (4 + m + 2 * s + 2 * T))
  else
    decide ((wOutAt ℓ).val = off - (4 + m + 2 * s + 3 * T))

/-- Generic Alice assignment constructed from per-line field tables. -/
def mkAliceAssign (k n m s : Nat)
    (kindAt : Fin s → Fin 4) (axAt : Fin s → Fin m)
    (p1At p2At : Fin s → Fin s) (presAt : Fin s → Fin (numTerms k n) → Bool)
    (w1At w2At wOutAt : Fin s → Fin (numTerms k n)) : Assignment (aliceVarCount k n m s) :=
  fun v =>
    let S := aliceStride k n m s
    let ℓ : Fin s := ⟨v.val / S, by
      have hv := v.isLt
      unfold aliceVarCount at hv
      have hS : 0 < S := by dsimp only [S, aliceStride]; omega
      exact (Nat.div_lt_iff_lt_mul hS).mpr hv⟩
    mkAliceAssignAux k n m s kindAt axAt p1At p2At presAt w1At w2At wOutAt ℓ (v.val % S)

private theorem mkAliceAssign_eq_aux {k n m s : Nat}
    (kindAt : Fin s → Fin 4) (axAt : Fin s → Fin m) (p1At p2At : Fin s → Fin s)
    (presAt : Fin s → Fin (numTerms k n) → Bool)
    (w1At w2At wOutAt : Fin s → Fin (numTerms k n))
    (ℓ : Fin s) (off : Nat) (hoff : off < aliceStride k n m s) (v : Fin (aliceVarCount k n m s))
    (hv : v.val = ℓ.val * aliceStride k n m s + off) :
    mkAliceAssign k n m s kindAt axAt p1At p2At presAt w1At w2At wOutAt v =
      mkAliceAssignAux k n m s kindAt axAt p1At p2At presAt w1At w2At wOutAt ℓ off := by
  dsimp only [mkAliceAssign]
  obtain ⟨hd, hm⟩ := div_mod_stride (a := ℓ.val) hoff
  have hd' : v.val / aliceStride k n m s = ℓ.val := by rw [hv]; exact hd
  have hm' : v.val % aliceStride k n m s = off := by rw [hv]; exact hm
  have hℓ : (⟨v.val / aliceStride k n m s, by
      have hvv := v.isLt; unfold aliceVarCount at hvv
      have hS : 0 < aliceStride k n m s := by unfold aliceStride; omega
      exact (Nat.div_lt_iff_lt_mul hS).mpr hvv⟩ : Fin s) = ℓ := Fin.ext hd'
  rw [hℓ, hm']

private theorem mkAliceAssign_varKind {k n m s : Nat}
    (kindAt : Fin s → Fin 4) (axAt : Fin s → Fin m) (p1At p2At : Fin s → Fin s)
    (presAt : Fin s → Fin (numTerms k n) → Bool)
    (w1At w2At wOutAt : Fin s → Fin (numTerms k n)) (ℓ : Fin s) (op : Fin 4) :
    mkAliceAssign k n m s kindAt axAt p1At p2At presAt w1At w2At wOutAt (varKind ℓ op) =
      decide (kindAt ℓ = op) := by
  have hb : op.val < aliceStride k n m s := by have := op.isLt; unfold aliceStride; omega
  rw [mkAliceAssign_eq_aux _ _ _ _ _ _ _ _ ℓ op.val hb _ rfl]
  dsimp only [mkAliceAssignAux]
  simp [op.isLt, Fin.ext_iff]

private theorem mkAliceAssign_varAxCl {k n m s : Nat}
    (kindAt : Fin s → Fin 4) (axAt : Fin s → Fin m) (p1At p2At : Fin s → Fin s)
    (presAt : Fin s → Fin (numTerms k n) → Bool)
    (w1At w2At wOutAt : Fin s → Fin (numTerms k n)) (ℓ : Fin s) (j : Fin m) :
    mkAliceAssign k n m s kindAt axAt p1At p2At presAt w1At w2At wOutAt (varAxCl ℓ j) =
      decide (axAt ℓ = j) := by
  have hb : 4 + j.val < aliceStride k n m s := by have := j.isLt; unfold aliceStride; omega
  rw [mkAliceAssign_eq_aux _ _ _ _ _ _ _ _ ℓ (4 + j.val) hb _ (by dsimp [varAxCl]; omega)]
  dsimp only [mkAliceAssignAux]
  have hn4 : ¬ (4 + j.val < 4) := by omega
  have hltm : 4 + j.val < 4 + m := by have := j.isLt; omega
  simp [hn4, hltm, Fin.ext_iff]

private theorem mkAliceAssign_varPrem1 {k n m s : Nat}
    (kindAt : Fin s → Fin 4) (axAt : Fin s → Fin m) (p1At p2At : Fin s → Fin s)
    (presAt : Fin s → Fin (numTerms k n) → Bool)
    (w1At w2At wOutAt : Fin s → Fin (numTerms k n)) (ℓ u : Fin s) :
    mkAliceAssign k n m s kindAt axAt p1At p2At presAt w1At w2At wOutAt (varPrem1 ℓ u) =
      decide (p1At ℓ = u) := by
  have hb : 4 + m + u.val < aliceStride k n m s := by have := u.isLt; unfold aliceStride; omega
  rw [mkAliceAssign_eq_aux _ _ _ _ _ _ _ _ ℓ (4 + m + u.val) hb _ (by dsimp [varPrem1]; omega)]
  dsimp only [mkAliceAssignAux]
  have hn1 : ¬ (4 + m + u.val < 4) := by omega
  have hn2 : ¬ (4 + m + u.val < 4 + m) := by omega
  have hlt : 4 + m + u.val < 4 + m + s := by have := u.isLt; omega
  simp [hn1, hn2, hlt, Fin.ext_iff]

private theorem mkAliceAssign_varPrem2 {k n m s : Nat}
    (kindAt : Fin s → Fin 4) (axAt : Fin s → Fin m) (p1At p2At : Fin s → Fin s)
    (presAt : Fin s → Fin (numTerms k n) → Bool)
    (w1At w2At wOutAt : Fin s → Fin (numTerms k n)) (ℓ u : Fin s) :
    mkAliceAssign k n m s kindAt axAt p1At p2At presAt w1At w2At wOutAt (varPrem2 ℓ u) =
      decide (p2At ℓ = u) := by
  have hb : 4 + m + s + u.val < aliceStride k n m s := by
    have := u.isLt; unfold aliceStride; omega
  rw [mkAliceAssign_eq_aux _ _ _ _ _ _ _ _ ℓ (4 + m + s + u.val) hb _
    (by dsimp [varPrem2]; omega)]
  dsimp only [mkAliceAssignAux]
  have hn1 : ¬ (4 + m + s + u.val < 4) := by omega
  have hn2 : ¬ (4 + m + s + u.val < 4 + m) := by omega
  have hn3 : ¬ (4 + m + s + u.val < 4 + m + s) := by omega
  have hlt : 4 + m + s + u.val < 4 + m + 2 * s := by have := u.isLt; omega
  simp [hn1, hn2, hn3, hlt, Fin.ext_iff]

private theorem mkAliceAssign_varPresent {k n m s : Nat}
    (kindAt : Fin s → Fin 4) (axAt : Fin s → Fin m) (p1At p2At : Fin s → Fin s)
    (presAt : Fin s → Fin (numTerms k n) → Bool)
    (w1At w2At wOutAt : Fin s → Fin (numTerms k n)) (ℓ : Fin s) (tidx : Fin (numTerms k n)) :
    mkAliceAssign k n m s kindAt axAt p1At p2At presAt w1At w2At wOutAt (varPresent ℓ tidx) =
      presAt ℓ tidx := by
  have hb : 4 + m + 2 * s + tidx.val < aliceStride k n m s := by
    have := tidx.isLt; unfold aliceStride; omega
  rw [mkAliceAssign_eq_aux _ _ _ _ _ _ _ _ ℓ (4 + m + 2 * s + tidx.val) hb _
    (by dsimp [varPresent]; omega)]
  dsimp only [mkAliceAssignAux]
  have hn1 : ¬ (4 + m + 2 * s + tidx.val < 4) := by omega
  have hn2 : ¬ (4 + m + 2 * s + tidx.val < 4 + m) := by omega
  have hn3 : ¬ (4 + m + 2 * s + tidx.val < 4 + m + s) := by omega
  have hn4 : ¬ (4 + m + 2 * s + tidx.val < 4 + m + 2 * s) := by omega
  have hlt : 4 + m + 2 * s + tidx.val < 4 + m + 2 * s + numTerms k n := by
    have := tidx.isLt; omega
  simp [hn1, hn2, hn3, hn4, hlt]

private theorem mkAliceAssign_varW1 {k n m s : Nat}
    (kindAt : Fin s → Fin 4) (axAt : Fin s → Fin m) (p1At p2At : Fin s → Fin s)
    (presAt : Fin s → Fin (numTerms k n) → Bool)
    (w1At w2At wOutAt : Fin s → Fin (numTerms k n)) (ℓ : Fin s) (tidx : Fin (numTerms k n)) :
    mkAliceAssign k n m s kindAt axAt p1At p2At presAt w1At w2At wOutAt (varW1 ℓ tidx) =
      decide (w1At ℓ = tidx) := by
  have hb : 4 + m + 2 * s + numTerms k n + tidx.val < aliceStride k n m s := by
    have := tidx.isLt; unfold aliceStride; omega
  rw [mkAliceAssign_eq_aux _ _ _ _ _ _ _ _ ℓ (4 + m + 2 * s + numTerms k n + tidx.val) hb _
    (by dsimp [varW1]; omega)]
  dsimp only [mkAliceAssignAux]
  have hn1 : ¬ (4 + m + 2 * s + numTerms k n + tidx.val < 4) := by omega
  have hn2 : ¬ (4 + m + 2 * s + numTerms k n + tidx.val < 4 + m) := by omega
  have hn3 : ¬ (4 + m + 2 * s + numTerms k n + tidx.val < 4 + m + s) := by omega
  have hn4 : ¬ (4 + m + 2 * s + numTerms k n + tidx.val < 4 + m + 2 * s) := by omega
  have hn5 : ¬ (4 + m + 2 * s + numTerms k n + tidx.val < 4 + m + 2 * s + numTerms k n) := by
    omega
  have hlt : 4 + m + 2 * s + numTerms k n + tidx.val <
      4 + m + 2 * s + 2 * numTerms k n := by have := tidx.isLt; omega
  simp [hn1, hn2, hn3, hn4, hn5, hlt, Fin.ext_iff]

private theorem mkAliceAssign_varW2 {k n m s : Nat}
    (kindAt : Fin s → Fin 4) (axAt : Fin s → Fin m) (p1At p2At : Fin s → Fin s)
    (presAt : Fin s → Fin (numTerms k n) → Bool)
    (w1At w2At wOutAt : Fin s → Fin (numTerms k n)) (ℓ : Fin s) (tidx : Fin (numTerms k n)) :
    mkAliceAssign k n m s kindAt axAt p1At p2At presAt w1At w2At wOutAt (varW2 ℓ tidx) =
      decide (w2At ℓ = tidx) := by
  have hb : 4 + m + 2 * s + 2 * numTerms k n + tidx.val < aliceStride k n m s := by
    have := tidx.isLt; unfold aliceStride; omega
  rw [mkAliceAssign_eq_aux _ _ _ _ _ _ _ _ ℓ (4 + m + 2 * s + 2 * numTerms k n + tidx.val) hb _
    (by dsimp [varW2]; omega)]
  dsimp only [mkAliceAssignAux]
  have hn1 : ¬ (4 + m + 2 * s + 2 * numTerms k n + tidx.val < 4) := by omega
  have hn2 : ¬ (4 + m + 2 * s + 2 * numTerms k n + tidx.val < 4 + m) := by omega
  have hn3 : ¬ (4 + m + 2 * s + 2 * numTerms k n + tidx.val < 4 + m + s) := by omega
  have hn4 : ¬ (4 + m + 2 * s + 2 * numTerms k n + tidx.val < 4 + m + 2 * s) := by omega
  have hn5 : ¬ (4 + m + 2 * s + 2 * numTerms k n + tidx.val < 4 + m + 2 * s + numTerms k n) := by
    omega
  have hn6 : ¬ (4 + m + 2 * s + 2 * numTerms k n + tidx.val <
      4 + m + 2 * s + 2 * numTerms k n) := by omega
  have hlt : 4 + m + 2 * s + 2 * numTerms k n + tidx.val <
      4 + m + 2 * s + 3 * numTerms k n := by have := tidx.isLt; omega
  simp [hn1, hn2, hn3, hn4, hn5, hn6, hlt, Fin.ext_iff]

private theorem mkAliceAssign_varWOut {k n m s : Nat}
    (kindAt : Fin s → Fin 4) (axAt : Fin s → Fin m) (p1At p2At : Fin s → Fin s)
    (presAt : Fin s → Fin (numTerms k n) → Bool)
    (w1At w2At wOutAt : Fin s → Fin (numTerms k n)) (ℓ : Fin s) (tidx : Fin (numTerms k n)) :
    mkAliceAssign k n m s kindAt axAt p1At p2At presAt w1At w2At wOutAt (varWOut ℓ tidx) =
      decide (wOutAt ℓ = tidx) := by
  have hb : 4 + m + 2 * s + 3 * numTerms k n + tidx.val < aliceStride k n m s := by
    have := tidx.isLt; unfold aliceStride; omega
  rw [mkAliceAssign_eq_aux _ _ _ _ _ _ _ _ ℓ (4 + m + 2 * s + 3 * numTerms k n + tidx.val) hb _
    (by dsimp [varWOut]; omega)]
  dsimp only [mkAliceAssignAux]
  have hn1 : ¬ (4 + m + 2 * s + 3 * numTerms k n + tidx.val < 4) := by omega
  have hn2 : ¬ (4 + m + 2 * s + 3 * numTerms k n + tidx.val < 4 + m) := by omega
  have hn3 : ¬ (4 + m + 2 * s + 3 * numTerms k n + tidx.val < 4 + m + s) := by omega
  have hn4 : ¬ (4 + m + 2 * s + 3 * numTerms k n + tidx.val < 4 + m + 2 * s) := by omega
  have hn5 : ¬ (4 + m + 2 * s + 3 * numTerms k n + tidx.val < 4 + m + 2 * s + numTerms k n) := by
    omega
  have hn6 : ¬ (4 + m + 2 * s + 3 * numTerms k n + tidx.val <
      4 + m + 2 * s + 2 * numTerms k n) := by omega
  have hn7 : ¬ (4 + m + 2 * s + 3 * numTerms k n + tidx.val <
      4 + m + 2 * s + 3 * numTerms k n) := by omega
  simp [hn1, hn2, hn3, hn4, hn5, hn6, hn7, Fin.ext_iff]

private theorem resKStepsValid_prefix_step {k n : Nat} {cnf : CNF n}
    (steps : List (ResKStep n)) (hv : resKStepsValid k cnf [] steps = true)
    {ℓ : Nat} (hℓ : ℓ < steps.length) :
    steps[ℓ].isValid k cnf ((steps.take ℓ).map ResKStep.dnf) = true := by
  have htake : steps = steps.take ℓ ++ steps.drop ℓ := (List.take_append_drop ℓ steps).symm
  have hdrop : steps.drop ℓ = steps[ℓ] :: steps.drop (ℓ + 1) := List.drop_eq_getElem_cons hℓ
  rw [htake, resKStepsValid_append, Bool.and_eq_true] at hv
  have h2 := hv.2
  rw [List.nil_append, hdrop] at h2
  dsimp only [resKStepsValid] at h2
  exact (Bool.and_eq_true _ _).mp h2 |>.1

private theorem resKStepsValid_isKDNF_at {k n : Nat} {cnf : CNF n}
    (steps : List (ResKStep n)) (hv : resKStepsValid k cnf [] steps = true)
    {ℓ : Nat} (hℓ : ℓ < steps.length) : isKDNF k steps[ℓ].dnf = true :=
  resKStepsValid_isKDNF_inv k cnf steps [] hv steps[ℓ] (List.getElem_mem hℓ)

/-- **Alice's side of `resKReflSplit` (line-count bound):** every `ResKProof k F` with
`π.lineCount ≤ s` induces an Alice assignment satisfying `aliceClauses k n m s hk`
relative to `cnfCode F m`. -/
theorem resKReflSplit_proofSide_of_lineCount (k n m s : Nat) (hk : 1 ≤ k)
    (F : CNF n) (hm : F.length = m) (π : ResKProof k F) (hπ : π.lineCount ≤ s) :
    ∃ x : Assignment (aliceVarCount k n m s),
      (resKReflSplit k n m s hk).evalA x (cnfCode F m) = true := by
  have hpos_len : 1 ≤ π.steps.length := π.one_le_lineCount
  have hs_pos : 1 ≤ s := Nat.le_trans hpos_len hπ
  cases s with
  | zero => omega
  | succ s' =>
  have hL : π.steps.length ≤ s' + 1 := hπ
  let stepAt (ℓ : Fin (s' + 1)) : ResKStep n :=
    if h : ℓ.val < π.steps.length then π.steps[ℓ.val]
    else .weaken (π.steps.length - 1) []
  have stepAt_last : (stepAt ⟨s', Nat.lt_succ_self s'⟩).dnf = [] := by
    dsimp only [stepAt]
    split_ifs with hlt
    · have heq : s' = π.steps.length - 1 := by omega
      have := π.last_nil
      rw [List.getLast_eq_getElem] at this
      simpa [heq] using this
    · rfl
  have stepAt_isKDNF : ∀ ℓ : Fin (s' + 1), isKDNF k (stepAt ℓ).dnf = true := by
    intro ℓ
    dsimp only [stepAt]
    split_ifs with hlt
    · exact resKStepsValid_isKDNF_at π.steps π.valid hlt
    · dsimp only [ResKStep.dnf]
      exact isKDNF_eq_true_iff.mpr (fun _ h => by cases h)
  have stepAt_valid : ∀ ℓ : Fin (s' + 1),
      (stepAt ℓ).isValid k F ((List.finRange ℓ.val).map (fun u =>
        (stepAt ⟨u.val, by omega⟩).dnf)) = true := by
    intro ℓ
    dsimp only [stepAt]
    split_ifs with hlt
    · have hprev : (List.finRange ℓ.val).map (fun u =>
          (if h : u.val < π.steps.length then π.steps[u.val]
           else .weaken (π.steps.length - 1) []).dnf) =
          (π.steps.take ℓ.val).map ResKStep.dnf := by
        apply List.ext_getElem
        · simp [Nat.min_eq_left (Nat.le_of_lt hlt)]
        · intro i hi₁ hi₂
          simp only [List.getElem_map, List.getElem_finRange, List.getElem_take]
          have hilt : i < π.steps.length := by simp at hi₁; omega
          simp [hilt]
      rw [hprev]
      exact resKStepsValid_prefix_step π.steps π.valid hlt
    · dsimp only [ResKStep.isValid]
      have hidx : π.steps.length - 1 < ℓ.val := by omega
      let prev := (List.finRange ℓ.val).map (fun u =>
        (if h : u.val < π.steps.length then π.steps[u.val]
         else .weaken (π.steps.length - 1) []).dnf)
      have hget : prev[π.steps.length - 1]? =
          some ((π.steps[π.steps.length - 1]).dnf) := by
        dsimp only [prev]
        rw [List.getElem?_eq_getElem (by simp; exact hidx), List.getElem_map, List.getElem_finRange]
        have hlast_lt : π.steps.length - 1 < π.steps.length := by omega
        simp [hlast_lt]
      show (match prev[π.steps.length - 1]? with
        | none => false
        | some c₀ => isKDNF k [] && c₀.all (fun t => [].any (fun s => termSubBool s t))) = true
      rw [hget]
      have hnil := π.last_nil
      rw [List.getLast_eq_getElem] at hnil
      simp [hnil]
  let kindAt (ℓ : Fin (s' + 1)) : Fin 4 :=
    match stepAt ℓ with
    | .axiomClause _ => 0
    | .weaken _ _ => 1
    | .andIntro _ _ _ _ _ _ => 2
    | .cut _ _ _ _ => 3
  have hm_pos : 0 < m := by
    by_contra hm0
    have hstVal := resKStepsValid_prefix_step π.steps π.valid (by omega : 0 < π.steps.length)
    cases hst0 : π.steps[0] with
    | axiomClause c =>
        rw [hst0] at hstVal
        have hc : c ∈ F := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hstVal).2
        have := List.length_pos_of_mem hc; omega
    | weaken i _ => rw [hst0] at hstVal; simp [ResKStep.isValid] at hstVal
    | andIntro _ _ _ _ _ _ => rw [hst0] at hstVal; simp [ResKStep.isValid] at hstVal
    | cut _ _ _ _ => rw [hst0] at hstVal; simp [ResKStep.isValid] at hstVal
  let axAt (ℓ : Fin (s' + 1)) : Fin m :=
    match stepAt ℓ with
    | .axiomClause c =>
        if hc : c ∈ F then ⟨F.idxOf c, hm ▸ List.idxOf_lt_length_iff.mpr hc⟩
        else ⟨0, hm_pos⟩
    | _ => ⟨0, hm_pos⟩
  let p1At (ℓ : Fin (s' + 1)) : Fin (s' + 1) :=
    match stepAt ℓ with
    | .weaken i _ => ⟨min i s', by omega⟩
    | .andIntro i₁ _ _ _ _ _ => ⟨min i₁ s', by omega⟩
    | .cut i₁ _ _ _ => ⟨min i₁ s', by omega⟩
    | .axiomClause _ => 0
  let p2At (ℓ : Fin (s' + 1)) : Fin (s' + 1) :=
    match stepAt ℓ with
    | .andIntro _ i₂ _ _ _ _ => ⟨min i₂ s', by omega⟩
    | .cut _ i₂ _ _ => ⟨min i₂ s', by omega⟩
    | _ => 0
  let presAt (ℓ : Fin (s' + 1)) (tidx : Fin (numTerms k n)) : Bool :=
    decide (getTerm tidx ∈ (stepAt ℓ).dnf)
  let t0 : Fin (numTerms k n) := ⟨0, one_le_numTerms k n⟩
  let w1At (ℓ : Fin (s' + 1)) : Fin (numTerms k n) :=
    match stepAt ℓ with
    | .andIntro _ _ t₁ _ _ _ =>
        if ht : t₁.length ≤ k then termFin ht else t0
    | .cut _ _ t _ =>
        if ht : t.length ≤ k then termFin ht else t0
    | _ => t0
  let w2At (ℓ : Fin (s' + 1)) : Fin (numTerms k n) :=
    match stepAt ℓ with
    | .andIntro _ _ _ t₂ _ _ =>
        if ht : t₂.length ≤ k then termFin ht else t0
    | _ => t0
  let wOutAt (ℓ : Fin (s' + 1)) : Fin (numTerms k n) :=
    match stepAt ℓ with
    | .andIntro _ _ _ _ t _ =>
        if ht : t.length ≤ k then termFin ht else t0
    | _ => t0
  let x := mkAliceAssign k n m (s' + 1) kindAt axAt p1At p2At presAt w1At w2At wOutAt
  refine ⟨x, ?_⟩
  dsimp only [SplitCNF.evalA, resKReflSplit]
  rw [PNP.PigeonholeTreeResolution.CNF.eval_eq_true_iff]
  intro c hc
  unfold aliceClauses at hc
  simp only at hc
  rcases List.mem_append.mp hc with hline | hfinal
  · rw [List.mem_flatMap] at hline
    obtain ⟨ℓ, _, hline⟩ := hline
    have hval := stepAt_valid ℓ
    let prevLineList := (List.finRange ℓ.val).map (fun u =>
      (stepAt ⟨u.val, by omega⟩).dnf)
    change (stepAt ℓ).isValid k F prevLineList = true at hval
    have hprev_len : prevLineList.length = ℓ.val := by simp [prevLineList]
    have hprev_get : ∀ i (hi : i < ℓ.val),
        prevLineList[i]? = some (stepAt ⟨i, by omega⟩).dnf := by
      intro i hi
      dsimp only [prevLineList]
      rw [List.getElem?_eq_getElem (by simp; exact hi), List.getElem_map, List.getElem_finRange]; rfl
    unfold aliceLineClauses at hline
    simp only [List.mem_append] at hline
    rw [PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff]
    rcases hline with (((((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12) | h13
    · rw [List.mem_singleton] at h1; subst h1
      have hmem : aLit k n m (s' + 1) (varKind ℓ (kindAt ℓ)) true ∈
          [ aLit k n m (s' + 1) (varKind ℓ 0) true, aLit k n m (s' + 1) (varKind ℓ 1) true
          , aLit k n m (s' + 1) (varKind ℓ 2) true, aLit k n m (s' + 1) (varKind ℓ 3) true ] := by
        rcases kindAt ℓ with ⟨kv, hkv⟩
        match kv with
        | 0 => simp [Fin.ext_iff]
        | 1 => simp [Fin.ext_iff]
        | 2 => simp [Fin.ext_iff]
        | 3 => simp [Fin.ext_iff]
        | _ + 4 => omega
      refine ⟨aLit k n m (s' + 1) (varKind ℓ (kindAt ℓ)) true, hmem, ?_⟩
      simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varKind]
    · rw [List.mem_singleton] at h2; subst h2
      by_cases hk0 : kindAt ℓ = 0
      · cases hst : stepAt ℓ with
        | axiomClause cl =>
            rw [hst] at hval
            have hcl : cl ∈ F := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hval).2
            have hax : axAt ℓ = ⟨F.idxOf cl, hm ▸ List.idxOf_lt_length_iff.mpr hcl⟩ := by
              dsimp only [axAt]; rw [hst]; simp [hcl]
            refine ⟨aLit k n m (s' + 1) (varAxCl ℓ (axAt ℓ)) true,
              List.mem_cons_of_mem _ (List.mem_map.mpr ⟨axAt ℓ, List.mem_finRange _, rfl⟩), ?_⟩
            simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varAxCl]
        | weaken _ _ => simp [kindAt, hst] at hk0
        | andIntro _ _ _ _ _ _ => simp [kindAt, hst] at hk0
        | cut _ _ _ _ => simp [kindAt, hst] at hk0
      · refine ⟨aLit k n m (s' + 1) (varKind ℓ 0) false, List.mem_cons_self, ?_⟩
        simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varKind, hk0]
    · rw [List.mem_flatMap] at h3; obtain ⟨j, _, h3⟩ := h3
      rw [List.mem_map] at h3; obtain ⟨l, _, rfl⟩ := h3
      by_cases hk0 : kindAt ℓ = 0
      · by_cases hj : axAt ℓ = j
        · cases hst : stepAt ℓ with
          | axiomClause cl =>
              rw [hst] at hval
              have hcl : cl ∈ F := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hval).2
              have hax : axAt ℓ = ⟨F.idxOf cl, hm ▸ List.idxOf_lt_length_iff.mpr hcl⟩ := by
                dsimp only [axAt]; rw [hst]; simp [hcl]
              have hjcl : F.getD j.val [] = cl := by
                have heq : j.val = F.idxOf cl := by rw [← hj, hax]
                rw [heq, List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.mpr hcl),
                  List.getElem_idxOf]
              by_cases hl : l ∈ cl
              · refine ⟨aLit k n m (s' + 1)
                    (varPresent ℓ (termFin (k := k) (t := [l]) (by simp; exact hk))) true,
                  List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ List.mem_cons_self)), ?_⟩
                simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varPresent,
                  presAt, hst, ResKStep.dnf, clauseToDNF, hl]
              · refine ⟨zLit k n m (s' + 1) j l.var l.sign false, by simp, ?_⟩
                simp only [PNP.PigeonholeTreeResolution.Lit.eval, zLit, splitAssign_varZ,
                  cnfCode_codeIdx, hjcl]
                rcases l with ⟨vi, sb⟩
                simp [hl]
          | weaken _ _ => simp [kindAt, hst] at hk0
          | andIntro _ _ _ _ _ _ => simp [kindAt, hst] at hk0
          | cut _ _ _ _ => simp [kindAt, hst] at hk0
        · refine ⟨aLit k n m (s' + 1) (varAxCl ℓ j) false, by simp, ?_⟩
          simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varAxCl, hj]
      · refine ⟨aLit k n m (s' + 1) (varKind ℓ 0) false, by simp, ?_⟩
        simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varKind, hk0]
    · rw [List.mem_singleton] at h4; subst h4
      by_cases hk1 : kindAt ℓ = 1
      · cases hst : stepAt ℓ with
        | weaken idx G =>
            rw [hst] at hval; dsimp only [ResKStep.isValid] at hval
            cases hget : prevLineList[idx]? with
            | none => rw [hget] at hval; cases hval
            | some G₀ =>
                have hi_lt : idx < ℓ.val := by
                  have := (List.getElem?_eq_some_iff.mp hget).1
                  rw [hprev_len] at this; exact this
                let u : Fin (s' + 1) := ⟨idx, by omega⟩
                have hp1 : p1At ℓ = u := by
                  dsimp only [p1At]; rw [hst]; exact Fin.ext (Nat.min_eq_left (by omega))
                refine ⟨aLit k n m (s' + 1) (varPrem1 ℓ u) true,
                  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u, mem_prevLines_iff.mpr hi_lt, rfl⟩),
                  ?_⟩
                simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varPrem1, hp1]
        | axiomClause _ => simp [kindAt, hst] at hk1
        | andIntro _ _ _ _ _ _ => simp [kindAt, hst] at hk1
        | cut _ _ _ _ => simp [kindAt, hst] at hk1
      · refine ⟨aLit k n m (s' + 1) (varKind ℓ 1) false, List.mem_cons_self, ?_⟩
        simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varKind, hk1]
    · rw [List.mem_flatMap] at h5; obtain ⟨u, hu_prev, h5⟩ := h5
      rw [List.mem_map] at h5; obtain ⟨tidx, _, rfl⟩ := h5
      have hu_lt : u.val < ℓ.val := mem_prevLines_iff.mp hu_prev
      by_cases hk1 : kindAt ℓ = 1
      · by_cases hp1 : p1At ℓ = u
        · by_cases hpres : presAt u tidx = true
          · cases hst : stepAt ℓ with
            | weaken idx G =>
                rw [hst] at hval; dsimp only [ResKStep.isValid] at hval
                have hp1' : idx = u.val := by
                  dsimp only [p1At] at hp1; rw [hst] at hp1
                  have := congrArg Fin.val hp1
                  have hlt_idx : idx < ℓ.val := by
                    cases hget : prevLineList[idx]? with
                    | none => rw [hget] at hval; cases hval
                    | some _ => have := (List.getElem?_eq_some_iff.mp hget).1; rw [hprev_len] at this; exact this
                  dsimp only at this; omega
                subst hp1'
                rw [hprev_get u.val hu_lt] at hval
                rw [Bool.and_eq_true, List.all_eq_true] at hval
                have ht_mem : getTerm tidx ∈ (stepAt u).dnf := by
                  simpa [presAt] using hpres
                obtain ⟨s_term, hsG, hsub⟩ := List.any_eq_true.mp (hval.2 (getTerm tidx) ht_mem)
                have hs_len : s_term.length ≤ k :=
                  (isKDNF_eq_true_iff.mp hval.1) s_term hsG
                let sidx := termFin hs_len
                have hs_sub : sidx ∈ subTermIdxs k n tidx := by
                  rw [mem_subTermIdxs_iff, getTerm_termFin]
                  exact termSubBool_eq_true_iff.mp hsub
                refine ⟨aLit k n m (s' + 1) (varPresent ℓ sidx) true,
                  List.mem_append_right _ (List.mem_map.mpr ⟨sidx, hs_sub, rfl⟩), ?_⟩
                simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varPresent,
                  presAt, hst, ResKStep.dnf, sidx, hsG]
            | axiomClause _ => simp [kindAt, hst] at hk1
            | andIntro _ _ _ _ _ _ => simp [kindAt, hst] at hk1
            | cut _ _ _ _ => simp [kindAt, hst] at hk1
          · refine ⟨aLit k n m (s' + 1) (varPresent u tidx) false, by simp, ?_⟩
            simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varPresent, hpres]
        · refine ⟨aLit k n m (s' + 1) (varPrem1 ℓ u) false, by simp, ?_⟩
          simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varPrem1, hp1]
      · refine ⟨aLit k n m (s' + 1) (varKind ℓ 1) false, by simp, ?_⟩
        simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varKind, hk1]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h6
      by_cases hk2 : kindAt ℓ = 2
      · cases hst : stepAt ℓ with
        | andIntro i₁ i₂ t₁ t₂ t G =>
            rw [hst] at hval; dsimp only [ResKStep.isValid] at hval
            cases h1' : prevLineList[i₁]? with
            | none => rw [h1'] at hval; cases hval
            | some G₁ =>
                cases h2' : prevLineList[i₂]? with
                | none => rw [h1', h2'] at hval; cases hval
                | some G₂ =>
                    rw [h1', h2'] at hval
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
                    have hi₁ : i₁ < ℓ.val := by
                      have := (List.getElem?_eq_some_iff.mp h1').1; rw [hprev_len] at this; exact this
                    have hi₂ : i₂ < ℓ.val := by
                      have := (List.getElem?_eq_some_iff.mp h2').1; rw [hprev_len] at this; exact this
                    rw [hprev_get i₁ hi₁] at h1'; injection h1' with hG₁; subst hG₁
                    rw [hprev_get i₂ hi₂] at h2'; injection h2' with hG₂; subst hG₂
                    have ht₁_len : t₁.length ≤ k :=
                      (isKDNF_eq_true_iff.mp (stepAt_isKDNF ⟨i₁, by omega⟩)) t₁ hval.1.1.1.1.1.2
                    have ht₂_len : t₂.length ≤ k :=
                      (isKDNF_eq_true_iff.mp (stepAt_isKDNF ⟨i₂, by omega⟩)) t₂ hval.1.1.1.1.2
                    have ht_len : t.length ≤ k :=
                      (isKDNF_eq_true_iff.mp hval.1.1.1.1.1.1) t hval.1.1.1.2
                    rcases h6 with rfl | rfl | rfl | rfl | rfl
                    · let u : Fin (s' + 1) := ⟨i₁, by omega⟩
                      have hp1 : p1At ℓ = u := by
                        dsimp only [p1At]; rw [hst]; exact Fin.ext (Nat.min_eq_left (by omega))
                      refine ⟨aLit k n m (s' + 1) (varPrem1 ℓ u) true,
                        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u, mem_prevLines_iff.mpr hi₁, rfl⟩),
                        ?_⟩
                      simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varPrem1, hp1]
                    · let u : Fin (s' + 1) := ⟨i₂, by omega⟩
                      have hp2 : p2At ℓ = u := by
                        dsimp only [p2At]; rw [hst]; exact Fin.ext (Nat.min_eq_left (by omega))
                      refine ⟨aLit k n m (s' + 1) (varPrem2 ℓ u) true,
                        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u, mem_prevLines_iff.mpr hi₂, rfl⟩),
                        ?_⟩
                      simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varPrem2, hp2]
                    · have hw1 : w1At ℓ = termFin ht₁_len := by
                        dsimp only [w1At]; rw [hst]; simp [ht₁_len]
                      refine ⟨aLit k n m (s' + 1) (varW1 ℓ (termFin ht₁_len)) true,
                        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩), ?_⟩
                      simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varW1, hw1]
                    · have hw2 : w2At ℓ = termFin ht₂_len := by
                        dsimp only [w2At]; rw [hst]; simp [ht₂_len]
                      refine ⟨aLit k n m (s' + 1) (varW2 ℓ (termFin ht₂_len)) true,
                        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩), ?_⟩
                      simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varW2, hw2]
                    · have hwO : wOutAt ℓ = termFin ht_len := by
                        dsimp only [wOutAt]; rw [hst]; simp [ht_len]
                      refine ⟨aLit k n m (s' + 1) (varWOut ℓ (termFin ht_len)) true,
                        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩), ?_⟩
                      simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varWOut, hwO]
        | axiomClause _ => simp [kindAt, hst] at hk2
        | weaken _ _ => simp [kindAt, hst] at hk2
        | cut _ _ _ _ => simp [kindAt, hst] at hk2
      · rcases h6 with rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨aLit k n m (s' + 1) (varKind ℓ 2) false, List.mem_cons_self, by
            simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varKind, hk2]⟩
    · unfold transferClauses at h7
      rw [List.mem_flatMap] at h7; obtain ⟨u, hu_prev, h7⟩ := h7
      rw [List.mem_flatMap] at h7; obtain ⟨tidx, _, h7⟩ := h7
      rw [List.mem_map] at h7; obtain ⟨sidx, hsidx_ne, rfl⟩ := h7
      have hne : sidx ≠ tidx := of_decide_eq_true (List.mem_filter.mp hsidx_ne).2
      have hu_lt : u.val < ℓ.val := mem_prevLines_iff.mp hu_prev
      by_cases hk2 : kindAt ℓ = 2
      · by_cases hp1 : p1At ℓ = u
        · by_cases hw1 : w1At ℓ = tidx
          · by_cases hpres : presAt u sidx = true
            · cases hst : stepAt ℓ with
              | andIntro i₁ i₂ t₁ t₂ t G =>
                  rw [hst] at hval; dsimp only [ResKStep.isValid] at hval
                  have hp1' : i₁ = u.val := by
                    dsimp only [p1At] at hp1; rw [hst] at hp1
                    have := congrArg Fin.val hp1; dsimp only at this
                    have hi₁ : i₁ < ℓ.val := by
                      cases hg1 : prevLineList[i₁]? with
                      | none => rw [hg1] at hval; cases hval
                      | some _ => have := (List.getElem?_eq_some_iff.mp hg1).1; rw [hprev_len] at this; exact this
                    omega
                  subst hp1'
                  rw [hprev_get u.val hu_lt] at hval
                  cases hg2 : prevLineList[i₂]? with
                  | none => rw [hg2] at hval; cases hval
                  | some G₂ =>
                      rw [hg2] at hval
                      simp only [Bool.and_eq_true] at hval
                      have ht₁_len : t₁.length ≤ k :=
                        (isKDNF_eq_true_iff.mp (stepAt_isKDNF u)) t₁
                          (of_decide_eq_true hval.1.1.1.1.1.2)
                      have hw1' : w1At ℓ = termFin ht₁_len := by
                        dsimp only [w1At]; rw [hst]; simp [ht₁_len]
                      have hne_t₁ : getTerm sidx ≠ t₁ := by
                        intro heq
                        apply hne
                        rw [← hw1, hw1']
                        exact getTerm_inj (by simpa using heq)
                      have hs_mem : getTerm sidx ∈ (stepAt u).dnf := by
                        simpa [presAt] using hpres
                      rcases List.all_eq_true.mp hval.1.2 (getTerm sidx) hs_mem |> Bool.or_eq_true_iff.mp with
                        h_eq | h_in
                      · exact absurd (of_decide_eq_true h_eq) hne_t₁
                      · refine ⟨aLit k n m (s' + 1) (varPresent ℓ sidx) true, by simp, ?_⟩
                        simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varPresent,
                          presAt, hst, ResKStep.dnf, of_decide_eq_true h_in]
              | axiomClause _ => simp [kindAt, hst] at hk2
              | weaken _ _ => simp [kindAt, hst] at hk2
              | cut _ _ _ _ => simp [kindAt, hst] at hk2
            · refine ⟨aLit k n m (s' + 1) (varPresent u sidx) false, by simp, ?_⟩
              simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varPresent, hpres]
          · refine ⟨aLit k n m (s' + 1) (varW1 ℓ tidx) false, by simp, ?_⟩
            simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varW1, hw1]
        · refine ⟨aLit k n m (s' + 1) (varPrem1 ℓ u) false, by simp, ?_⟩
          simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varPrem1, hp1]
      · refine ⟨aLit k n m (s' + 1) (varKind ℓ 2) false, by simp, ?_⟩
        simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varKind, hk2]
    · unfold transferClauses at h8
      rw [List.mem_flatMap] at h8; obtain ⟨u, hu_prev, h8⟩ := h8
      rw [List.mem_flatMap] at h8; obtain ⟨tidx, _, h8⟩ := h8
      rw [List.mem_map] at h8; obtain ⟨sidx, hsidx_ne, rfl⟩ := h8
      have hne : sidx ≠ tidx := of_decide_eq_true (List.mem_filter.mp hsidx_ne).2
      have hu_lt : u.val < ℓ.val := mem_prevLines_iff.mp hu_prev
      by_cases hk2 : kindAt ℓ = 2
      · by_cases hp2 : p2At ℓ = u
        · by_cases hw2 : w2At ℓ = tidx
          · by_cases hpres : presAt u sidx = true
            · cases hst : stepAt ℓ with
              | andIntro i₁ i₂ t₁ t₂ t G =>
                  rw [hst] at hval; dsimp only [ResKStep.isValid] at hval
                  cases hg1 : prevLineList[i₁]? with
                  | none => rw [hg1] at hval; cases hval
                  | some G₁ =>
                      rw [hg1] at hval
                      have hp2' : i₂ = u.val := by
                        dsimp only [p2At] at hp2; rw [hst] at hp2
                        have := congrArg Fin.val hp2; dsimp only at this
                        have hi₂ : i₂ < ℓ.val := by
                          cases hg2 : prevLineList[i₂]? with
                          | none => rw [hg2] at hval; cases hval
                          | some _ => have := (List.getElem?_eq_some_iff.mp hg2).1; rw [hprev_len] at this; exact this
                        omega
                      subst hp2'
                      rw [hprev_get u.val hu_lt] at hval
                      simp only [Bool.and_eq_true] at hval
                      have ht₂_len : t₂.length ≤ k :=
                        (isKDNF_eq_true_iff.mp (stepAt_isKDNF u)) t₂
                          (of_decide_eq_true hval.1.1.1.1.2)
                      have hw2' : w2At ℓ = termFin ht₂_len := by
                        dsimp only [w2At]; rw [hst]; simp [ht₂_len]
                      have hne_t₂ : getTerm sidx ≠ t₂ := by
                        intro heq
                        apply hne
                        rw [← hw2, hw2']
                        exact getTerm_inj (by simpa using heq)
                      have hs_mem : getTerm sidx ∈ (stepAt u).dnf := by
                        simpa [presAt] using hpres
                      rcases List.all_eq_true.mp hval.2 (getTerm sidx) hs_mem |> Bool.or_eq_true_iff.mp with
                        h_eq | h_in
                      · exact absurd (of_decide_eq_true h_eq) hne_t₂
                      · refine ⟨aLit k n m (s' + 1) (varPresent ℓ sidx) true, by simp, ?_⟩
                        simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varPresent,
                          presAt, hst, ResKStep.dnf, of_decide_eq_true h_in]
              | axiomClause _ => simp [kindAt, hst] at hk2
              | weaken _ _ => simp [kindAt, hst] at hk2
              | cut _ _ _ _ => simp [kindAt, hst] at hk2
            · refine ⟨aLit k n m (s' + 1) (varPresent u sidx) false, by simp, ?_⟩
              simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varPresent, hpres]
          · refine ⟨aLit k n m (s' + 1) (varW2 ℓ tidx) false, by simp, ?_⟩
            simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varW2, hw2]
        · refine ⟨aLit k n m (s' + 1) (varPrem2 ℓ u) false, by simp, ?_⟩
          simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varPrem2, hp2]
      · refine ⟨aLit k n m (s' + 1) (varKind ℓ 2) false, by simp, ?_⟩
        simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varKind, hk2]
    · rw [List.mem_map] at h9; obtain ⟨tidx, _, rfl⟩ := h9
      by_cases hk2 : kindAt ℓ = 2
      · by_cases hwO : wOutAt ℓ = tidx
        · cases hst : stepAt ℓ with
          | andIntro i₁ i₂ t₁ t₂ t G =>
              rw [hst] at hval; dsimp only [ResKStep.isValid] at hval
              cases hg1 : prevLineList[i₁]? with
              | none => rw [hg1] at hval; cases hval
              | some _ =>
                  cases hg2 : prevLineList[i₂]? with
                  | none => rw [hg1, hg2] at hval; cases hval
                  | some _ =>
                      rw [hg1, hg2] at hval
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
                      have ht_len : t.length ≤ k :=
                        (isKDNF_eq_true_iff.mp hval.1.1.1.1.1.1) t hval.1.1.1.2
                      have hwO' : wOutAt ℓ = termFin ht_len := by
                        dsimp only [wOutAt]; rw [hst]; simp [ht_len]
                      have hteq : getTerm tidx = t := by rw [← hwO, hwO', getTerm_termFin]
                      refine ⟨aLit k n m (s' + 1) (varPresent ℓ tidx) true, by simp, ?_⟩
                      simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varPresent,
                        presAt, hst, ResKStep.dnf, hteq, hval.1.1.1.2]
          | axiomClause _ => simp [kindAt, hst] at hk2
          | weaken _ _ => simp [kindAt, hst] at hk2
          | cut _ _ _ _ => simp [kindAt, hst] at hk2
        · refine ⟨aLit k n m (s' + 1) (varWOut ℓ tidx) false, by simp, ?_⟩
          simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varWOut, hwO]
      · refine ⟨aLit k n m (s' + 1) (varKind ℓ 2) false, by simp, ?_⟩
        simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varKind, hk2]
    · rw [List.mem_flatMap] at h10; obtain ⟨tidx₁, _, h10⟩ := h10
      rw [List.mem_flatMap] at h10; obtain ⟨tidx₂, _, h10⟩ := h10
      rw [List.mem_map] at h10; obtain ⟨tidx, ht_bad, rfl⟩ := h10
      by_cases hk2 : kindAt ℓ = 2
      · by_cases hw1 : w1At ℓ = tidx₁
        · by_cases hw2 : w2At ℓ = tidx₂
          · by_cases hwO : wOutAt ℓ = tidx
            · exfalso
              cases hst : stepAt ℓ with
              | andIntro i₁ i₂ t₁ t₂ t G =>
                  rw [hst] at hval; dsimp only [ResKStep.isValid] at hval
                  cases hg1 : prevLineList[i₁]? with
                  | none => rw [hg1] at hval; cases hval
                  | some _ =>
                      cases hg2 : prevLineList[i₂]? with
                      | none => rw [hg1, hg2] at hval; cases hval
                      | some _ =>
                          rw [hg1, hg2] at hval
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
                          have hi₁ : i₁ < ℓ.val := by
                            have := (List.getElem?_eq_some_iff.mp hg1).1; rw [hprev_len] at this; exact this
                          have hi₂ : i₂ < ℓ.val := by
                            have := (List.getElem?_eq_some_iff.mp hg2).1; rw [hprev_len] at this; exact this
                          rw [hprev_get i₁ hi₁] at hg1; injection hg1 with he1; subst he1
                          rw [hprev_get i₂ hi₂] at hg2; injection hg2 with he2; subst he2
                          have ht₁_len : t₁.length ≤ k :=
                            (isKDNF_eq_true_iff.mp (stepAt_isKDNF ⟨i₁, by omega⟩)) t₁ hval.1.1.1.1.1.2
                          have ht₂_len : t₂.length ≤ k :=
                            (isKDNF_eq_true_iff.mp (stepAt_isKDNF ⟨i₂, by omega⟩)) t₂ hval.1.1.1.1.2
                          have ht_len : t.length ≤ k :=
                            (isKDNF_eq_true_iff.mp hval.1.1.1.1.1.1) t hval.1.1.1.2
                          have he1 : getTerm tidx₁ = t₁ := by
                            have : w1At ℓ = termFin ht₁_len := by dsimp only [w1At]; rw [hst]; simp [ht₁_len]
                            rw [← hw1, this, getTerm_termFin]
                          have he2 : getTerm tidx₂ = t₂ := by
                            have : w2At ℓ = termFin ht₂_len := by dsimp only [w2At]; rw [hst]; simp [ht₂_len]
                            rw [← hw2, this, getTerm_termFin]
                          have heO : getTerm tidx = t := by
                            have : wOutAt ℓ = termFin ht_len := by dsimp only [wOutAt]; rw [hst]; simp [ht_len]
                            rw [← hwO, this, getTerm_termFin]
                          have hflt := (List.mem_filter.mp ht_bad).2
                          rw [he1, he2, heO, hval.1.1.2] at hflt
                          simp at hflt
              | axiomClause _ => simp [kindAt, hst] at hk2
              | weaken _ _ => simp [kindAt, hst] at hk2
              | cut _ _ _ _ => simp [kindAt, hst] at hk2
            · refine ⟨aLit k n m (s' + 1) (varWOut ℓ tidx) false, by simp, ?_⟩
              simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varWOut, hwO]
          · refine ⟨aLit k n m (s' + 1) (varW2 ℓ tidx₂) false, by simp, ?_⟩
            simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varW2, hw2]
        · refine ⟨aLit k n m (s' + 1) (varW1 ℓ tidx₁) false, by simp, ?_⟩
          simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varW1, hw1]
      · refine ⟨aLit k n m (s' + 1) (varKind ℓ 2) false, by simp, ?_⟩
        simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varKind, hk2]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h11
      by_cases hk3 : kindAt ℓ = 3
      · cases hst : stepAt ℓ with
        | cut i₁ i₂ t G =>
            rw [hst] at hval; dsimp only [ResKStep.isValid] at hval
            cases hg1 : prevLineList[i₁]? with
            | none => rw [hg1] at hval; cases hval
            | some _ =>
                cases hg2 : prevLineList[i₂]? with
                | none => rw [hg1, hg2] at hval; cases hval
                | some _ =>
                    rw [hg1, hg2] at hval
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
                    have hi₁ : i₁ < ℓ.val := by
                      have := (List.getElem?_eq_some_iff.mp hg1).1; rw [hprev_len] at this; exact this
                    have hi₂ : i₂ < ℓ.val := by
                      have := (List.getElem?_eq_some_iff.mp hg2).1; rw [hprev_len] at this; exact this
                    have ht_len : t.length ≤ k := hval.1.1.2
                    rcases h11 with rfl | rfl | rfl
                    · let u : Fin (s' + 1) := ⟨i₁, by omega⟩
                      have hp1 : p1At ℓ = u := by
                        dsimp only [p1At]; rw [hst]; exact Fin.ext (Nat.min_eq_left (by omega))
                      refine ⟨aLit k n m (s' + 1) (varPrem1 ℓ u) true,
                        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u, mem_prevLines_iff.mpr hi₁, rfl⟩),
                        ?_⟩
                      simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varPrem1, hp1]
                    · let u : Fin (s' + 1) := ⟨i₂, by omega⟩
                      have hp2 : p2At ℓ = u := by
                        dsimp only [p2At]; rw [hst]; exact Fin.ext (Nat.min_eq_left (by omega))
                      refine ⟨aLit k n m (s' + 1) (varPrem2 ℓ u) true,
                        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u, mem_prevLines_iff.mpr hi₂, rfl⟩),
                        ?_⟩
                      simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varPrem2, hp2]
                    · have hw1 : w1At ℓ = termFin ht_len := by
                        dsimp only [w1At]; rw [hst]; simp [ht_len]
                      refine ⟨aLit k n m (s' + 1) (varW1 ℓ (termFin ht_len)) true,
                        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩), ?_⟩
                      simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varW1, hw1]
        | axiomClause _ => simp [kindAt, hst] at hk3
        | weaken _ _ => simp [kindAt, hst] at hk3
        | andIntro _ _ _ _ _ _ => simp [kindAt, hst] at hk3
      · rcases h11 with rfl | rfl | rfl <;>
          exact ⟨aLit k n m (s' + 1) (varKind ℓ 3) false, List.mem_cons_self, by
            simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varKind, hk3]⟩
    · unfold transferClauses at h12
      rw [List.mem_flatMap] at h12; obtain ⟨u, hu_prev, h12⟩ := h12
      rw [List.mem_flatMap] at h12; obtain ⟨tidx, _, h12⟩ := h12
      rw [List.mem_map] at h12; obtain ⟨sidx, hsidx_ne, rfl⟩ := h12
      have hne : sidx ≠ tidx := of_decide_eq_true (List.mem_filter.mp hsidx_ne).2
      have hu_lt : u.val < ℓ.val := mem_prevLines_iff.mp hu_prev
      by_cases hk3 : kindAt ℓ = 3
      · by_cases hp1 : p1At ℓ = u
        · by_cases hw1 : w1At ℓ = tidx
          · by_cases hpres : presAt u sidx = true
            · cases hst : stepAt ℓ with
              | cut i₁ i₂ t G =>
                  rw [hst] at hval; dsimp only [ResKStep.isValid] at hval
                  have hp1' : i₁ = u.val := by
                    dsimp only [p1At] at hp1; rw [hst] at hp1
                    have := congrArg Fin.val hp1; dsimp only at this
                    have hi₁ : i₁ < ℓ.val := by
                      cases hg1 : prevLineList[i₁]? with
                      | none => rw [hg1] at hval; cases hval
                      | some _ => have := (List.getElem?_eq_some_iff.mp hg1).1; rw [hprev_len] at this; exact this
                    omega
                  subst hp1'
                  rw [hprev_get u.val hu_lt] at hval
                  cases hg2 : prevLineList[i₂]? with
                  | none => rw [hg2] at hval; cases hval
                  | some _ =>
                      rw [hg2] at hval
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
                      have ht_len : t.length ≤ k := hval.1.1.2
                      have hw1' : w1At ℓ = termFin ht_len := by
                        dsimp only [w1At]; rw [hst]; simp [ht_len]
                      have hne_t : getTerm sidx ≠ t := by
                        intro heq
                        apply hne
                        rw [← hw1, hw1']
                        exact getTerm_inj (by simpa using heq)
                      have hs_mem : getTerm sidx ∈ (stepAt u).dnf := by
                        simpa [presAt] using hpres
                      rcases List.all_eq_true.mp hval.1.2 (getTerm sidx) hs_mem |> Bool.or_eq_true_iff.mp with
                        h_eq | h_in
                      · exact absurd (of_decide_eq_true h_eq) hne_t
                      · refine ⟨aLit k n m (s' + 1) (varPresent ℓ sidx) true, by simp, ?_⟩
                        simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varPresent,
                          presAt, hst, ResKStep.dnf, of_decide_eq_true h_in]
              | axiomClause _ => simp [kindAt, hst] at hk3
              | weaken _ _ => simp [kindAt, hst] at hk3
              | andIntro _ _ _ _ _ _ => simp [kindAt, hst] at hk3
            · refine ⟨aLit k n m (s' + 1) (varPresent u sidx) false, by simp, ?_⟩
              simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varPresent, hpres]
          · refine ⟨aLit k n m (s' + 1) (varW1 ℓ tidx) false, by simp, ?_⟩
            simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varW1, hw1]
        · refine ⟨aLit k n m (s' + 1) (varPrem1 ℓ u) false, by simp, ?_⟩
          simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varPrem1, hp1]
      · refine ⟨aLit k n m (s' + 1) (varKind ℓ 3) false, by simp, ?_⟩
        simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varKind, hk3]
    · rw [List.mem_flatMap] at h13; obtain ⟨u₂, hu_prev, h13⟩ := h13
      rw [List.mem_flatMap] at h13; obtain ⟨tidx, _, h13⟩ := h13
      rw [List.mem_map] at h13; obtain ⟨sidx, hs_flt, rfl⟩ := h13
      have hneg : ¬ (∃ l ∈ getTerm tidx, getTerm sidx = [negLit l]) := by
        have := (List.mem_filter.mp hs_flt).2
        simpa using this
      have hu_lt : u₂.val < ℓ.val := mem_prevLines_iff.mp hu_prev
      by_cases hk3 : kindAt ℓ = 3
      · by_cases hp2 : p2At ℓ = u₂
        · by_cases hw1 : w1At ℓ = tidx
          · by_cases hpres : presAt u₂ sidx = true
            · cases hst : stepAt ℓ with
              | cut i₁ i₂ t G =>
                  rw [hst] at hval; dsimp only [ResKStep.isValid] at hval
                  cases hg1 : prevLineList[i₁]? with
                  | none => rw [hg1] at hval; cases hval
                  | some _ =>
                      rw [hg1] at hval
                      have hp2' : i₂ = u₂.val := by
                        dsimp only [p2At] at hp2; rw [hst] at hp2
                        have := congrArg Fin.val hp2; dsimp only at this
                        have hi₂ : i₂ < ℓ.val := by
                          cases hg2 : prevLineList[i₂]? with
                          | none => rw [hg2] at hval; cases hval
                          | some _ => have := (List.getElem?_eq_some_iff.mp hg2).1; rw [hprev_len] at this; exact this
                        omega
                      subst hp2'
                      rw [hprev_get u₂.val hu_lt] at hval
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
                      have ht_len : t.length ≤ k := hval.1.1.2
                      have hw1' : w1At ℓ = termFin ht_len := by
                        dsimp only [w1At]; rw [hst]; simp [ht_len]
                      have hteq : getTerm tidx = t := by
                        rw [← hw1, hw1', getTerm_termFin]
                      have hs_mem : getTerm sidx ∈ (stepAt u₂).dnf := by
                        simpa [presAt] using hpres
                      rcases List.all_eq_true.mp hval.2 (getTerm sidx) hs_mem |> Bool.or_eq_true_iff.mp with
                        h_neg | h_in
                      · exfalso
                        obtain ⟨l, hl, heq⟩ := List.any_eq_true.mp h_neg
                        rw [← hteq] at hl
                        exact hneg ⟨l, hl, of_decide_eq_true heq⟩
                      · refine ⟨aLit k n m (s' + 1) (varPresent ℓ sidx) true, by simp, ?_⟩
                        simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varPresent,
                          presAt, hst, ResKStep.dnf, of_decide_eq_true h_in]
              | axiomClause _ => simp [kindAt, hst] at hk3
              | weaken _ _ => simp [kindAt, hst] at hk3
              | andIntro _ _ _ _ _ _ => simp [kindAt, hst] at hk3
            · refine ⟨aLit k n m (s' + 1) (varPresent u₂ sidx) false, by simp, ?_⟩
              simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varPresent, hpres]
          · refine ⟨aLit k n m (s' + 1) (varW1 ℓ tidx) false, by simp, ?_⟩
            simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varW1, hw1]
        · refine ⟨aLit k n m (s' + 1) (varPrem2 ℓ u₂) false, by simp, ?_⟩
          simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varPrem2, hp2]
      · refine ⟨aLit k n m (s' + 1) (varKind ℓ 3) false, by simp, ?_⟩
        simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varKind, hk3]
  · rw [List.mem_map] at hfinal; obtain ⟨tidx, _, rfl⟩ := hfinal
    rw [PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff]
    refine ⟨aLit k n m (s' + 1) (varPresent ⟨s', Nat.lt_succ_self s'⟩ tidx) false,
      List.mem_singleton_self _, ?_⟩
    simp [PNP.PigeonholeTreeResolution.Lit.eval, aLit, x, mkAliceAssign_varPresent, presAt,
      stepAt_last]

/-- **Alice's side of `resKReflSplit`:** every `ResKProof k F` with `π.symbolSize ≤ s`
satisfies `resKReflSplit k n m s hk` on Alice's side. -/
theorem resKReflSplit_proofSide (k n m s : Nat) (hk : 1 ≤ k) (F : CNF n) (hm : F.length = m)
    (π : ResKProof k F) (hπ : π.symbolSize ≤ s) :
    ∃ x : Assignment (aliceVarCount k n m s),
      (resKReflSplit k n m s hk).evalA x (cnfCode F m) = true :=
  resKReflSplit_proofSide_of_lineCount k n m s hk F hm π
    (Nat.le_trans (Nat.le_of_lt π.lineCount_lt_symbolSize) hπ)

/-- **`ReflectionSplit (resKSystem k)`** packaged for every `k ≥ 1`. -/
def resKReflectionSplit (k : Nat) (hk : 1 ≤ k) : ReflectionSplit (resKSystem k) where
  nA := aliceVarCount k
  nB := fun n m _ => bobVarCount n m
  split := fun n m s => resKReflSplit k n m s hk
  proofSide := fun n m s F hm π hπ => resKReflSplit_proofSide k n m s hk F hm π hπ
  satSide := fun n m s F hm α hα => ⟨bobWitness F α, resKReflSplit_satSide k n m s hk F hm α hα⟩

/-- **`ReflectionSplit dagResSystem`** packaged via `dagResReflSplitCNF` and exact
line-preserving `dagRes_to_res1_exact`. -/
def dagResReflectionSplit : ReflectionSplit dagResSystem where
  nA := aliceVarCount 1
  nB := fun n m _ => bobVarCount n m
  split := fun n m s => dagResReflSplitCNF n m s
  proofSide := fun n m s F hm (δ : DAGResProof F) hδ =>
    resKReflSplit_proofSide_of_lineCount 1 n m s (Nat.le_refl 1) F hm
      (dagRes_to_res1_exact δ) (by rw [dagRes_to_res1_exact_lineCount]; exact hδ)
  satSide := fun n m s F hm α hα =>
    ⟨bobWitness F α, resKReflSplit_satSide 1 n m s (Nat.le_refl 1) F hm α hα⟩

end ReflectionWitnesses

/-! ## Section 4: Polynomial-Size `Res(k + 1)` Refutations of `Res(k)` Reflection -/

section ResKSuccRefutation

private def listPos {α : Type} [DecidableEq α] : List α → α → Nat
  | [], _ => 0
  | x :: xs, a => if x = a then 0 else listPos xs a + 1

private theorem getElem?_listPos {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → l[listPos l a]? = some a
  | [], h => by cases h
  | x :: xs, h => by
      dsimp only [listPos]
      split_ifs with heq
      · subst heq; rfl
      · rcases List.mem_cons.mp h with rfl | hxs
        · exact False.elim (heq rfl)
        · exact getElem?_listPos hxs

private theorem dnfSize_le_of_isKDNF {N k : Nat} {F : ResKDNF N}
    (hk : isKDNF k F = true) : dnfSize F ≤ (k + 1) * F.length + 1 := by
  induction F with
  | nil => simp [dnfSize]
  | cons t ts ih =>
      have ht : t.length ≤ k := (isKDNF_eq_true_iff.mp hk) t List.mem_cons_self
      have hts : isKDNF k ts = true :=
        isKDNF_eq_true_iff.mpr fun s hs => (isKDNF_eq_true_iff.mp hk) s (List.mem_cons_of_mem _ hs)
      have iht := ih hts
      dsimp only [dnfSize, PNP.ResKCoreAndHierarchy.termSize, List.length_cons]
      rw [Nat.mul_add, Nat.mul_one]
      omega

private theorem resKStepsSymbolSize_le_mul {N : Nat} (M : Nat) :
    ∀ ss : List (ResKStep N), (∀ s ∈ ss, dnfSize s.dnf ≤ M) →
      resKStepsSymbolSize ss ≤ ss.length * M
  | [], _ => by simp [resKStepsSymbolSize]
  | s :: ss, h => by
      have hs := h s List.mem_cons_self
      have hss := resKStepsSymbolSize_le_mul M ss (fun x hx => h x (List.mem_cons_of_mem _ hx))
      dsimp only [resKStepsSymbolSize, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]
      omega

private structure BoundedResK (k_w N M : Nat) (cnf : CNF N) where
  builder : ResKBuilder k_w cnf
  bound : ∀ s ∈ builder.steps, dnfSize s.dnf ≤ M

private def BoundedResK.empty (k_w N M : Nat) (cnf : CNF N) : BoundedResK k_w N M cnf where
  builder := ResKBuilder.empty k_w cnf
  bound := fun _ h => by cases h

private def BoundedResK.push {k_w N M : Nat} {cnf : CNF N}
    (B : BoundedResK k_w N M cnf) (s : ResKStep N)
    (hv : s.isValid k_w cnf B.builder.derived = true) (hsz : dnfSize s.dnf ≤ M) :
    { B' : BoundedResK k_w N M cnf //
      (∀ x ∈ B.builder.derived, x ∈ B'.builder.derived) ∧
      s.dnf ∈ B'.builder.derived ∧
      B'.builder.steps.length = B.builder.steps.length + 1 } := by
  let r := B.builder.push s hv
  refine ⟨⟨r.val.1, fun st hst => ?_⟩, ?_, ?_, ?_⟩
  · rw [r.property.1] at hst
    rcases List.mem_append.mp hst with h1 | h2
    · exact B.bound st h1
    · rw [List.mem_singleton] at h2; subst h2; exact hsz
  · intro x hx
    dsimp only [ResKBuilder.derived] at hx ⊢
    rw [r.property.1, List.map_append]
    exact List.mem_append_left _ hx
  · exact List.mem_of_getElem? r.property.2.2
  · rw [r.property.1, List.length_append, List.length_singleton]

private theorem deriveAx {k_w N M : Nat} {cnf : CNF N}
    (B : BoundedResK k_w N M cnf) (hk : 1 ≤ k_w) (c : Clause N) (hc : c ∈ cnf)
    (hsz : 2 * c.length + 1 ≤ M) :
    ∃ B' : BoundedResK k_w N M cnf,
      (∀ x ∈ B.builder.derived, x ∈ B'.builder.derived) ∧
      clauseToDNF c ∈ B'.builder.derived ∧
      B'.builder.steps.length ≤ B.builder.steps.length + 1 := by
  let s : ResKStep N := .axiomClause c
  have hv : s.isValid k_w cnf B.builder.derived = true := by
    dsimp only [s, ResKStep.isValid]
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true hk, decide_eq_true hc⟩
  have hsz' : dnfSize s.dnf ≤ M := by
    dsimp only [s, ResKStep.dnf]; rw [dnfSize_clauseToDNF]; exact hsz
  let r := B.push s hv hsz'
  exact ⟨r.val, r.property.1, r.property.2.1, Nat.le_of_eq r.property.2.2⟩

private theorem deriveWeak {k_w N M : Nat} {cnf : CNF N}
    (B : BoundedResK k_w N M cnf) (G F : ResKDNF N)
    (hG : G ∈ B.builder.derived) (hkF : isKDNF k_w F = true)
    (hsub : ∀ t ∈ G, ∃ s ∈ F, ∀ l ∈ s, l ∈ t)
    (hsz : dnfSize F ≤ M) :
    ∃ B' : BoundedResK k_w N M cnf,
      (∀ x ∈ B.builder.derived, x ∈ B'.builder.derived) ∧
      F ∈ B'.builder.derived ∧
      B'.builder.steps.length ≤ B.builder.steps.length + 1 := by
  let s : ResKStep N := .weaken (listPos B.builder.derived G) F
  have hv : s.isValid k_w cnf B.builder.derived = true := by
    dsimp only [s, ResKStep.isValid]
    rw [getElem?_listPos hG, Bool.and_eq_true]
    refine ⟨hkF, List.all_eq_true.mpr fun t ht => ?_⟩
    obtain ⟨u, hu, hut⟩ := hsub t ht
    exact List.any_eq_true.mpr ⟨u, hu, termSubBool_eq_true_iff.mpr hut⟩
  let r := B.push s hv hsz
  exact ⟨r.val, r.property.1, r.property.2.1, Nat.le_of_eq r.property.2.2⟩

private theorem deriveAnd {k_w N M : Nat} {cnf : CNF N}
    (B : BoundedResK k_w N M cnf) (G₁ G₂ F : ResKDNF N) (t₁ t₂ t : ResKTerm N)
    (hG₁ : G₁ ∈ B.builder.derived) (hG₂ : G₂ ∈ B.builder.derived)
    (hkF : isKDNF k_w F = true)
    (ht₁ : t₁ ∈ G₁) (ht₂ : t₂ ∈ G₂) (ht : t ∈ F)
    (hlits : ∀ l ∈ t, l ∈ t₁ ∨ l ∈ t₂)
    (h1 : ∀ s ∈ G₁, s = t₁ ∨ s ∈ F)
    (h2 : ∀ s ∈ G₂, s = t₂ ∨ s ∈ F)
    (hsz : dnfSize F ≤ M) :
    ∃ B' : BoundedResK k_w N M cnf,
      (∀ x ∈ B.builder.derived, x ∈ B'.builder.derived) ∧
      F ∈ B'.builder.derived ∧
      B'.builder.steps.length ≤ B.builder.steps.length + 1 := by
  let s : ResKStep N := .andIntro (listPos B.builder.derived G₁) (listPos B.builder.derived G₂) t₁ t₂ t F
  have hv : s.isValid k_w cnf B.builder.derived = true := by
    dsimp only [s, ResKStep.isValid]
    rw [getElem?_listPos hG₁, getElem?_listPos hG₂]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨hkF, ht₁⟩, ht₂⟩, ht⟩, List.all_eq_true.mpr fun l hl => ?_⟩,
        List.all_eq_true.mpr fun u hu => ?_⟩, List.all_eq_true.mpr fun u hu => ?_⟩
    · rcases hlits l hl with h | h <;> simp [h]
    · rcases h1 u hu with h | h <;> simp [h]
    · rcases h2 u hu with h | h <;> simp [h]
  let r := B.push s hv hsz
  exact ⟨r.val, r.property.1, r.property.2.1, Nat.le_of_eq r.property.2.2⟩

private theorem deriveCut {k_w N M : Nat} {cnf : CNF N}
    (B : BoundedResK k_w N M cnf) (G₁ G₂ F : ResKDNF N) (t : ResKTerm N)
    (hG₁ : G₁ ∈ B.builder.derived) (hG₂ : G₂ ∈ B.builder.derived)
    (hkF : isKDNF k_w F = true) (ht_len : t.length ≤ k_w)
    (h1 : ∀ s ∈ G₁, s = t ∨ s ∈ F)
    (h2 : ∀ s ∈ G₂, (∃ l ∈ t, s = [negLit l]) ∨ s ∈ F)
    (hsz : dnfSize F ≤ M) :
    ∃ B' : BoundedResK k_w N M cnf,
      (∀ x ∈ B.builder.derived, x ∈ B'.builder.derived) ∧
      F ∈ B'.builder.derived ∧
      B'.builder.steps.length ≤ B.builder.steps.length + 1 := by
  let s : ResKStep N := .cut (listPos B.builder.derived G₁) (listPos B.builder.derived G₂) t F
  have hv : s.isValid k_w cnf B.builder.derived = true := by
    dsimp only [s, ResKStep.isValid]
    rw [getElem?_listPos hG₁, getElem?_listPos hG₂]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨hkF, ht_len⟩, List.all_eq_true.mpr fun u hu => ?_⟩,
        List.all_eq_true.mpr fun u hu => ?_⟩
    · rcases h1 u hu with h | h <;> simp [h]
    · rcases h2 u hu with ⟨l, hl, rfl⟩ | h
      · exact Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨l, hl, decide_eq_true rfl⟩))
      · simp [h]
  let r := B.push s hv hsz
  exact ⟨r.val, r.property.1, r.property.2.1, Nat.le_of_eq r.property.2.2⟩

private theorem isKDNF_clauseToDNF_succ {k N : Nat} (c : Clause N) :
    isKDNF (k + 1) (clauseToDNF c) = true :=
  PNP.ResKCoreAndHierarchy.isKDNF_clauseToDNF (by omega) c

private theorem isKDNF_append_iff {k N : Nat} {F G : ResKDNF N} :
    isKDNF k (F ++ G) = true ↔ isKDNF k F = true ∧ isKDNF k G = true := by
  simp only [isKDNF_eq_true_iff, List.mem_append]
  exact ⟨fun h => ⟨fun t ht => h t (Or.inl ht), fun t ht => h t (Or.inr ht)⟩,
    fun ⟨hF, hG⟩ t ht => ht.elim (hF t) (hG t)⟩

private theorem cutFold {α : Type} {k N M : Nat} {cnf : CNF N}
    (_hk : 1 ≤ k) (B : BoundedResK (k + 1) N M cnf)
    (G_base : ResKDNF N) (hBase : G_base ∈ B.builder.derived)
    (xs : List α) (litOf : α → Lit N) (R : ResKDNF N)
    (hkR : isKDNF (k + 1) R = true)
    (H : α → ResKDNF N) (hH_mem : ∀ x ∈ xs, H x ∈ B.builder.derived)
    (hH_sub : ∀ x ∈ xs, ∀ s ∈ H x, s = [negLit (litOf x)] ∨ s ∈ R)
    (hBase_sub : ∀ s ∈ G_base, (∃ x ∈ xs, s = [litOf x]) ∨ s ∈ R)
    (hM : (k + 2) * (xs.length + R.length) + 1 ≤ M) :
    ∃ B' : BoundedResK (k + 1) N M cnf,
      (∀ x ∈ B.builder.derived, x ∈ B'.builder.derived) ∧
      R ∈ B'.builder.derived ∧
      B'.builder.steps.length ≤ B.builder.steps.length + xs.length + 1 := by
  let curr (rem : List α) : ResKDNF N := rem.map (fun y => [litOf y]) ++ R
  have hcurr_kdnf : ∀ rem : List α, isKDNF (k + 1) (curr rem) = true := fun rem => by
    apply isKDNF_append_iff.mpr
    refine ⟨isKDNF_eq_true_iff.mpr fun t ht => ?_, hkR⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht
    simp
  have hcurr_sz : ∀ rem : List α, rem.length ≤ xs.length → dnfSize (curr rem) ≤ M := fun rem hlen => by
    have h1 := dnfSize_le_of_isKDNF (hcurr_kdnf rem)
    have hlen' : (curr rem).length = rem.length + R.length := by simp [curr]
    rw [hlen'] at h1
    change dnfSize (curr rem) ≤ (k + 2) * (rem.length + R.length) + 1 at h1
    have h2 : (k + 2) * (rem.length + R.length) + 1 ≤ (k + 2) * (xs.length + R.length) + 1 := by
      have := Nat.mul_le_mul_left (k + 2) (Nat.add_le_add_right hlen R.length)
      omega
    omega
  obtain ⟨B₀, hB₀_mono, hB₀_curr, hB₀_len⟩ :=
    deriveWeak B G_base (curr xs) hBase (hcurr_kdnf xs) (fun s hs => by
      rcases hBase_sub s hs with ⟨x, hx, rfl⟩ | hsR
      · exact ⟨[litOf x], List.mem_append_left _ (List.mem_map_of_mem hx), fun _ h => h⟩
      · exact ⟨s, List.mem_append_right _ hsR, fun _ h => h⟩) (hcurr_sz xs (Nat.le_refl _))
  suffices hloop : ∀ (rem : List α) (B_cur : BoundedResK (k + 1) N M cnf),
      (∀ x ∈ xs, x ∈ rem → H x ∈ B_cur.builder.derived) →
      (∀ x ∈ rem, x ∈ xs) →
      rem.length ≤ xs.length →
      curr rem ∈ B_cur.builder.derived →
      ∃ B' : BoundedResK (k + 1) N M cnf,
        (∀ x ∈ B_cur.builder.derived, x ∈ B'.builder.derived) ∧
        R ∈ B'.builder.derived ∧
        B'.builder.steps.length ≤ B_cur.builder.steps.length + rem.length by
    obtain ⟨B₁, hB₁_mono, hR, hB₁_len⟩ :=
      hloop xs B₀ (fun x hx _ => hB₀_mono _ (hH_mem x hx)) (fun _ h => h) (Nat.le_refl _) hB₀_curr
    exact ⟨B₁, fun z hz => hB₁_mono _ (hB₀_mono _ hz), hR, by omega⟩
  intro rem
  induction rem with
  | nil =>
      intro B_cur _ _ _ hmem
      exact ⟨B_cur, fun _ h => h, by simpa [curr] using hmem, Nat.le_refl _⟩
  | cons x rest ih =>
      intro B_cur hH_cur hrem_sub hlen hmem
      have hx_xs : x ∈ xs := hrem_sub x List.mem_cons_self
      have hH_x : H x ∈ B_cur.builder.derived := hH_cur x hx_xs List.mem_cons_self
      have hrest_sub : ∀ y ∈ rest, y ∈ xs := fun y hy => hrem_sub y (List.mem_cons_of_mem _ hy)
      have hrest_len : rest.length ≤ xs.length := Nat.le_trans (Nat.le_succ _) hlen
      obtain ⟨B₁, hB₁_mono, hcurr_rest, hB₁_len⟩ :=
        deriveCut B_cur (curr (x :: rest)) (H x) (curr rest) [litOf x]
          hmem hH_x (hcurr_kdnf rest) (by simp)
          (fun s hs => by
            dsimp only [curr] at hs
            rcases List.mem_append.mp hs with hs1 | hs2
            · simp only [List.map_cons] at hs1
              rcases List.mem_cons.mp hs1 with rfl | hs_rest
              · exact Or.inl rfl
              · exact Or.inr (List.mem_append_left _ hs_rest)
            · exact Or.inr (List.mem_append_right _ hs2))
          (fun s hs => by
            rcases hH_sub x hx_xs s hs with rfl | hsR
            · exact Or.inl ⟨litOf x, List.mem_cons_self, rfl⟩
            · exact Or.inr (List.mem_append_right _ hsR))
          (hcurr_sz rest hrest_len)
      obtain ⟨B₂, hB₂_mono, hR, hB₂_len⟩ :=
        ih B₁ (fun y hy_xs hy_rest =>
            hB₁_mono _ (hH_cur y hy_xs (List.mem_cons_of_mem _ hy_rest)))
          hrest_sub hrest_len hcurr_rest
      exact ⟨B₂, fun z hz => hB₂_mono _ (hB₁_mono _ hz), hR, by simp at hB₁_len hB₂_len ⊢; omega⟩

private theorem replaceWithConjoinedClause {k N M : Nat} {cnf : CNF N}
    (hk : 1 ≤ k) (B : BoundedResK (k + 1) N M cnf)
    (G_cur : ResKDNF N) (hG_cur : G_cur ∈ B.builder.derived)
    (R : ResKDNF N) (hkR : isKDNF (k + 1) R = true)
    (p : Lit N) (B₀ : ResKTerm N)
    (hG_sub : ∀ s ∈ G_cur, s = p :: B₀ ∨ s ∈ R)
    (C : Clause N) (hC : C ∈ cnf)
    (prefixLits : List (Lit N)) (pairs : List (Lit N × ResKTerm N))
    (hC_sub : ∀ l ∈ C, l = negLit p ∨ l ∈ prefixLits ∨ ∃ Bs, (l, Bs) ∈ pairs)
    (hpairs : ∀ qp ∈ pairs, qp.2.length ≤ k ∧ ∀ b ∈ qp.2, b ∈ B₀)
    (hM_ax : 2 * C.length + 1 ≤ M)
    (hM_line : (k + 2) * (1 + prefixLits.length + pairs.length + R.length + 1) + 1 ≤ M) :
    ∃ B' : BoundedResK (k + 1) N M cnf,
      (∀ x ∈ B.builder.derived, x ∈ B'.builder.derived) ∧
      (clauseToDNF prefixLits ++ pairs.map (fun qp => qp.1 :: qp.2) ++ R) ∈ B'.builder.derived ∧
      B'.builder.steps.length ≤ B.builder.steps.length + 2 * pairs.length + 4 := by
  let F_out : ResKDNF N := clauseToDNF prefixLits ++ pairs.map (fun qp => qp.1 :: qp.2) ++ R
  have hk_out : isKDNF (k + 1) F_out = true := by
    rw [isKDNF_append_iff, isKDNF_append_iff]
    refine ⟨⟨isKDNF_clauseToDNF_succ prefixLits, isKDNF_eq_true_iff.mpr fun t ht => ?_⟩, hkR⟩
    obtain ⟨qp, hqp, rfl⟩ := List.mem_map.mp ht
    have := (hpairs qp hqp).1
    simp; omega
  have hF_out_sz : dnfSize F_out ≤ M := by
    have h1 := dnfSize_le_of_isKDNF hk_out
    have hlen : F_out.length = prefixLits.length + pairs.length + R.length := by
      simp [F_out, clauseToDNF]; omega
    rw [hlen] at h1
    change dnfSize F_out ≤ (k + 2) * (prefixLits.length + pairs.length + R.length) + 1 at h1
    have h2 : (k + 2) * (prefixLits.length + pairs.length + R.length) + 1 ≤
        (k + 2) * (1 + prefixLits.length + pairs.length + R.length + 1) + 1 := by
      have := Nat.mul_le_mul_left (k + 2) (by omega : prefixLits.length + pairs.length + R.length ≤
        1 + prefixLits.length + pairs.length + R.length + 1)
      omega
    omega
  obtain ⟨B₁, hB₁_mono, hC_mem, hB₁_len⟩ := deriveAx B (by omega : 1 ≤ k + 1) C hC hM_ax
  let pLine : ResKDNF N := [p] :: R
  have hpk : isKDNF (k + 1) pLine = true := isKDNF_eq_true_iff.mpr fun t ht => by
    rcases List.mem_cons.mp ht with rfl | htR
    · simp
    · exact isKDNF_eq_true_iff.mp hkR t htR
  have hpSz : dnfSize pLine ≤ M := by
    have h1 := dnfSize_le_of_isKDNF hpk
    have hlen : pLine.length = 1 + R.length := by dsimp only [pLine]; rw [List.length_cons]; omega
    rw [hlen] at h1
    change dnfSize pLine ≤ (k + 2) * (1 + R.length) + 1 at h1
    have h2 : (k + 2) * (1 + R.length) + 1 ≤
        (k + 2) * (1 + prefixLits.length + pairs.length + R.length + 1) + 1 := by
      have := Nat.mul_le_mul_left (k + 2) (by omega : 1 + R.length ≤
        1 + prefixLits.length + pairs.length + R.length + 1)
      omega
    omega
  obtain ⟨B₂, hB₂_mono, hpLine_mem, hB₂_len⟩ :=
    deriveWeak B₁ G_cur pLine (hB₁_mono _ hG_cur) hpk (fun s hs => by
      rcases hG_sub s hs with rfl | hsR
      · exact ⟨[p], List.mem_cons_self, fun l hl => by
          rcases List.mem_singleton.mp hl with rfl; exact List.mem_cons_self⟩
      · exact ⟨s, List.mem_cons_of_mem _ hsR, fun _ h => h⟩) hpSz
  let curLine (done rem : List (Lit N × ResKTerm N)) : ResKDNF N :=
    clauseToDNF (negLit p :: prefixLits) ++
      done.map (fun qp => qp.1 :: qp.2) ++ rem.map (fun qp => [qp.1]) ++ R
  have hcur_kdnf : ∀ done rem, (∀ qp ∈ done, qp.2.length ≤ k) →
      isKDNF (k + 1) (curLine done rem) = true := by
    intro done rem hdone
    rw [isKDNF_append_iff, isKDNF_append_iff, isKDNF_append_iff]
    refine ⟨⟨⟨isKDNF_clauseToDNF_succ _, isKDNF_eq_true_iff.mpr fun t ht => ?_⟩,
        isKDNF_eq_true_iff.mpr fun t ht => ?_⟩, hkR⟩
    · obtain ⟨qp, hqp, rfl⟩ := List.mem_map.mp ht
      have := hdone qp hqp; simp; omega
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht
      simp
  have hcur_sz : ∀ done rem, done.length + rem.length ≤ pairs.length →
      (∀ qp ∈ done, qp.2.length ≤ k) → dnfSize (curLine done rem) ≤ M := by
    intro done rem hlen hdone
    have h1 := dnfSize_le_of_isKDNF (hcur_kdnf done rem hdone)
    have hclen : (curLine done rem).length =
        1 + prefixLits.length + (done.length + rem.length) + R.length := by
      simp [curLine, clauseToDNF]; omega
    rw [hclen] at h1
    change dnfSize (curLine done rem) ≤
      (k + 2) * (1 + prefixLits.length + (done.length + rem.length) + R.length) + 1 at h1
    have h2 : (k + 2) * (1 + prefixLits.length + (done.length + rem.length) + R.length) + 1 ≤
        (k + 2) * (1 + prefixLits.length + pairs.length + R.length + 1) + 1 := by
      have := Nat.mul_le_mul_left (k + 2)
        (by omega : 1 + prefixLits.length + (done.length + rem.length) + R.length ≤
          1 + prefixLits.length + pairs.length + R.length + 1)
      omega
    omega
  obtain ⟨B₃, hB₃_mono, hcur0_mem, hB₃_len⟩ :=
    deriveWeak B₂ (clauseToDNF C) (curLine [] pairs) (hB₂_mono _ hC_mem)
      (hcur_kdnf [] pairs (fun _ h => by cases h)) (fun s hs => by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
        rcases hC_sub l hl with rfl | hl_pref | ⟨Bs, hBs⟩
        · exact ⟨[negLit p], List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_map_of_mem List.mem_cons_self))), fun _ h => h⟩
        · exact ⟨[l], List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_map_of_mem (List.mem_cons_of_mem _ hl_pref)))),
            fun _ h => h⟩
        · exact ⟨[l], List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr ⟨(l, Bs), hBs, rfl⟩)), fun _ h => h⟩)
      (hcur_sz [] pairs (by simp) (fun _ h => by cases h))
  suffices hloop : ∀ (rem done : List (Lit N × ResKTerm N))
      (B_cur : BoundedResK (k + 1) N M cnf),
      done ++ rem = pairs →
      G_cur ∈ B_cur.builder.derived →
      curLine done rem ∈ B_cur.builder.derived →
      ∃ B' : BoundedResK (k + 1) N M cnf,
        (∀ x ∈ B_cur.builder.derived, x ∈ B'.builder.derived) ∧
        curLine (done ++ rem) [] ∈ B'.builder.derived ∧
        B'.builder.steps.length ≤ B_cur.builder.steps.length + 2 * rem.length by
    obtain ⟨B₄, hB₄_mono, hcurEnd, hB₄_len⟩ :=
      hloop pairs [] B₃ rfl (hB₃_mono _ (hB₂_mono _ (hB₁_mono _ hG_cur))) hcur0_mem
    obtain ⟨B₅, hB₅_mono, hFout, hB₅_len⟩ :=
      deriveCut B₄ pLine (curLine pairs []) F_out [p]
        (hB₄_mono _ (hB₃_mono _ hpLine_mem)) (by simpa using hcurEnd)
        hk_out (by simp)
        (fun s hs => by
          rcases List.mem_cons.mp hs with rfl | hsR
          · exact Or.inl rfl
          · exact Or.inr (List.mem_append_right _ hsR))
        (fun s hs => by
          dsimp only [curLine] at hs
          simp only [List.map_nil, List.append_nil, clauseToDNF, List.map_cons,
            List.cons_append] at hs
          rcases List.mem_cons.mp hs with rfl | hs1
          · exact Or.inl ⟨p, List.mem_cons_self, rfl⟩
          · rcases List.mem_append.mp hs1 with hs2 | hsR
            · rcases List.mem_append.mp hs2 with hsP | hsD
              · exact Or.inr (List.mem_append_left _ (List.mem_append_left _ hsP))
              · exact Or.inr (List.mem_append_left _ (List.mem_append_right _ hsD))
            · exact Or.inr (List.mem_append_right _ hsR))
        hF_out_sz
    refine ⟨B₅, fun z hz => hB₅_mono _ (hB₄_mono _ (hB₃_mono _ (hB₂_mono _ (hB₁_mono _ hz)))),
      hFout, by omega⟩
  intro rem
  induction rem with
  | nil =>
      intro done B_cur _ _ hcur
      exact ⟨B_cur, fun _ h => h, by simpa using hcur, Nat.le_refl _⟩
  | cons qp rest ih =>
      intro done B_cur heq hG_b hcur
      have hqp_mem : qp ∈ pairs := by rw [← heq]; simp
      have hqp_len : qp.2.length ≤ k := (hpairs qp hqp_mem).1
      have hqp_sub : ∀ b ∈ qp.2, b ∈ B₀ := (hpairs qp hqp_mem).2
      let bLine : ResKDNF N := qp.2 :: R
      have hbk : isKDNF (k + 1) bLine = true := isKDNF_eq_true_iff.mpr fun t ht => by
        rcases List.mem_cons.mp ht with rfl | htR
        · omega
        · exact isKDNF_eq_true_iff.mp hkR t htR
      have hb_sz : dnfSize bLine ≤ M := by
        have h1 := dnfSize_le_of_isKDNF hbk
        have hlen : bLine.length = 1 + R.length := by dsimp only [bLine]; rw [List.length_cons]; omega
        rw [hlen] at h1
        change dnfSize bLine ≤ (k + 2) * (1 + R.length) + 1 at h1
        have h2 : (k + 2) * (1 + R.length) + 1 ≤
            (k + 2) * (1 + prefixLits.length + pairs.length + R.length + 1) + 1 := by
          have := Nat.mul_le_mul_left (k + 2) (by omega : 1 + R.length ≤
            1 + prefixLits.length + pairs.length + R.length + 1)
          omega
        omega
      obtain ⟨Bₐ, hBₐ_mono, hbLine_mem, hBₐ_len⟩ :=
        deriveWeak B_cur G_cur bLine hG_b hbk (fun s hs => by
          rcases hG_sub s hs with rfl | hsR
          · exact ⟨qp.2, List.mem_cons_self, fun b hb => List.mem_cons_of_mem _ (hqp_sub b hb)⟩
          · exact ⟨s, List.mem_cons_of_mem _ hsR, fun _ h => h⟩) hb_sz
      have hdone_len : (done ++ [qp]).length + rest.length ≤ pairs.length := by
        have : pairs.length = (done ++ qp :: rest).length := by rw [heq]
        simp at this ⊢; omega
      have hdone_k : ∀ x ∈ done ++ [qp], x.2.length ≤ k := fun x hx =>
        (hpairs x (by
          rw [← heq]
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact List.mem_append_left _ hx1
          · rw [List.mem_singleton] at hx2; subst hx2; exact List.mem_append_right _ List.mem_cons_self)).1
      obtain ⟨B_b, hBb_mono, hcur_next, hBb_len⟩ :=
        deriveAnd Bₐ (curLine done (qp :: rest)) bLine (curLine (done ++ [qp]) rest)
          [qp.1] qp.2 (qp.1 :: qp.2) (hBₐ_mono _ hcur) hbLine_mem
          (hcur_kdnf (done ++ [qp]) rest hdone_k)
          (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
          List.mem_cons_self
          (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (by rw [List.map_append]; exact List.mem_append_right _ List.mem_cons_self))))
          (fun l hl => by
            rcases List.mem_cons.mp hl with rfl | hl'
            · exact Or.inl List.mem_cons_self
            · exact Or.inr hl')
          (fun s hs => by
            dsimp only [curLine] at hs
            rcases List.mem_append.mp hs with hs1 | hsR
            · rcases List.mem_append.mp hs1 with hs2 | hsRem
              · rcases List.mem_append.mp hs2 with hsPref | hsDone
                · exact Or.inr (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_left _ hsPref)))
                · exact Or.inr (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_right _ (by rw [List.map_append]; exact List.mem_append_left _ hsDone))))
              · simp only [List.map_cons] at hsRem
                rcases List.mem_cons.mp hsRem with rfl | hsRest
                · exact Or.inl rfl
                · exact Or.inr (List.mem_append_left _ (List.mem_append_right _ hsRest))
            · exact Or.inr (List.mem_append_right _ hsR))
          (fun s hs => by
            rcases List.mem_cons.mp hs with rfl | hsR
            · exact Or.inl rfl
            · exact Or.inr (List.mem_append_right _ hsR))
          (hcur_sz (done ++ [qp]) rest hdone_len hdone_k)
      have heq' : (done ++ [qp]) ++ rest = pairs := by simpa [List.append_assoc] using heq
      obtain ⟨B_c, hBc_mono, hcur_end, hBc_len⟩ :=
        ih (done ++ [qp]) B_b heq' (hBb_mono _ (hBₐ_mono _ hG_b)) hcur_next
      refine ⟨B_c, fun z hz => hBc_mono _ (hBb_mono _ (hBₐ_mono _ hz)), ?_, ?_⟩
      · simpa [List.append_assoc] using hcur_end
      · simp only [List.length_cons] at *; omega

private def termToBobLits (k n m s : Nat) (t : ResKTerm n) : ResKTerm (totalReflVars k n m s) :=
  t.map (fun l => bLit k n m s l.var l.sign)

private theorem termToBobLits_length (k n m s : Nat) (t : ResKTerm n) :
    (termToBobLits k n m s t).length = t.length :=
  List.length_map _

private def satTerm (k n m s : Nat) (ℓ : Fin s) (tidx : Fin (numTerms k n)) :
    ResKTerm (totalReflVars k n m s) :=
  aLit k n m s (varPresent ℓ tidx) true :: termToBobLits k n m s (getTerm tidx)

private theorem satTerm_length_le {k n m s : Nat} (ℓ : Fin s) (tidx : Fin (numTerms k n)) :
    (satTerm k n m s ℓ tidx).length ≤ k + 1 := by
  dsimp only [satTerm]
  rw [List.length_cons, termToBobLits_length]
  exact Nat.succ_le_succ (getTerm_length_le tidx)

private def satDNF (k n m s : Nat) (ℓ : Fin s) : ResKDNF (totalReflVars k n m s) :=
  (List.finRange (numTerms k n)).map (satTerm k n m s ℓ)

private theorem satDNF_isKDNF (k n m s : Nat) (ℓ : Fin s) :
    isKDNF (k + 1) (satDNF k n m s ℓ) = true := by
  rw [isKDNF_eq_true_iff]
  intro t ht
  obtain ⟨tidx, _, rfl⟩ := List.mem_map.mp ht
  exact satTerm_length_le ℓ tidx

private theorem satDNF_length (k n m s : Nat) (ℓ : Fin s) :
    (satDNF k n m s ℓ).length = numTerms k n := by
  simp [satDNF]

private theorem mem_aliceCNF_of_line {k n m s' : Nat} (hk : 1 ≤ k) (ℓ : Fin (s' + 1))
    {c : Clause (totalReflVars k n m (s' + 1))}
    (hc : c ∈ aliceLineClauses k n m (s' + 1) hk ℓ) :
    c ∈ (resKReflSplit k n m (s' + 1) hk).toCNF :=
  List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨ℓ, List.mem_finRange ℓ, hc⟩))

/-- Uniform size unit `U` for polynomial step and line-size bounds. -/
private def reflU (k n m s : Nat) : Nat := n + m + s + numTerms k n + 1

/-- Uniform per-line DNF symbol-size ceiling `M` for `Res(k + 1)` reflection refutations. -/
private def reflM (k n m s : Nat) : Nat := (k + 2) * (6 * reflU k n m s + 2 * k + 30) + 1

private theorem replaceSatTerms {k n m s' M : Nat} (hk : 1 ≤ k)
    (B : BoundedResK (k + 1) (totalReflVars k n m (s' + 1)) M
      (resKReflSplit k n m (s' + 1) hk).toCNF)
    (u : Fin (s' + 1)) (hu : satDNF k n m (s' + 1) u ∈ B.builder.derived)
    (targetRest : ResKDNF (totalReflVars k n m (s' + 1)))
    (hkT : isKDNF (k + 1) targetRest = true)
    (hstep : ∀ tidx : Fin (numTerms k n),
      (∃ s ∈ targetRest, ∀ b ∈ s, b ∈ satTerm k n m (s' + 1) u tidx) ∨
      ∃ (C : Clause (totalReflVars k n m (s' + 1)))
        (pref : List (Lit (totalReflVars k n m (s' + 1))))
        (pairs : List (Lit (totalReflVars k n m (s' + 1)) × ResKTerm (totalReflVars k n m (s' + 1)))),
        C ∈ (resKReflSplit k n m (s' + 1) hk).toCNF ∧
        pairs.length ≤ numTerms k n ∧
        (∀ l ∈ C, l = negLit (aLit k n m (s' + 1) (varPresent u tidx) true) ∨
          l ∈ pref ∨ ∃ Bs, (l, Bs) ∈ pairs) ∧
        (∀ qp ∈ pairs, qp.2.length ≤ k ∧ ∀ b ∈ qp.2, b ∈ termToBobLits k n m (s' + 1) (getTerm tidx)) ∧
        (∀ l ∈ pref, [l] ∈ targetRest) ∧
        (∀ qp ∈ pairs, (qp.1 :: qp.2) ∈ targetRest) ∧
        2 * C.length + 1 ≤ M ∧
        (k + 2) * (1 + pref.length + pairs.length +
          (numTerms k n + targetRest.length) + 1) + 1 ≤ M)
    (hM_init : (k + 2) * (numTerms k n + targetRest.length) + 1 ≤ M) :
    ∃ B' : BoundedResK (k + 1) (totalReflVars k n m (s' + 1)) M
        (resKReflSplit k n m (s' + 1) hk).toCNF,
      (∀ x ∈ B.builder.derived, x ∈ B'.builder.derived) ∧
      targetRest ∈ B'.builder.derived ∧
      B'.builder.steps.length ≤
        B.builder.steps.length + numTerms k n * (2 * numTerms k n + 7) + 1 := by
  let cnf := (resKReflSplit k n m (s' + 1) hk).toCNF
  let T := numTerms k n
  let curr (rem : List (Fin T)) : ResKDNF (totalReflVars k n m (s' + 1)) :=
    rem.map (satTerm k n m (s' + 1) u) ++ targetRest
  have hcurr_kdnf : ∀ rem : List (Fin T), isKDNF (k + 1) (curr rem) = true := fun rem => by
    rw [isKDNF_append_iff]
    refine ⟨isKDNF_eq_true_iff.mpr fun t ht => ?_, hkT⟩
    obtain ⟨tidx, _, rfl⟩ := List.mem_map.mp ht
    exact satTerm_length_le u tidx
  have hcurr_sz : ∀ rem : List (Fin T), rem.length ≤ T → dnfSize (curr rem) ≤ M := fun rem hlen => by
    have h1 := dnfSize_le_of_isKDNF (hcurr_kdnf rem)
    have hlen' : (curr rem).length = rem.length + targetRest.length := by simp [curr]
    rw [hlen'] at h1
    change dnfSize (curr rem) ≤ (k + 2) * (rem.length + targetRest.length) + 1 at h1
    have h2 : (k + 2) * (rem.length + targetRest.length) + 1 ≤
        (k + 2) * (T + targetRest.length) + 1 := by
      have := Nat.mul_le_mul_left (k + 2) (Nat.add_le_add_right hlen targetRest.length)
      omega
    have h3 : (k + 2) * (T + targetRest.length) + 1 ≤ M := hM_init
    omega
  obtain ⟨B₀, hB₀_mono, hcurr0, hB₀_len⟩ :=
    deriveWeak B (satDNF k n m (s' + 1) u) (curr (List.finRange T)) hu
      (hcurr_kdnf (List.finRange T)) (fun s hs => by
        exact ⟨s, List.mem_append_left _ hs, fun _ h => h⟩)
      (hcurr_sz (List.finRange T) (by simp [T]))
  suffices hloop : ∀ (rem : List (Fin T))
      (B_cur : BoundedResK (k + 1) (totalReflVars k n m (s' + 1)) M cnf),
      rem.length ≤ T →
      curr rem ∈ B_cur.builder.derived →
      ∃ B' : BoundedResK (k + 1) (totalReflVars k n m (s' + 1)) M cnf,
        (∀ x ∈ B_cur.builder.derived, x ∈ B'.builder.derived) ∧
        targetRest ∈ B'.builder.derived ∧
        B'.builder.steps.length ≤ B_cur.builder.steps.length + rem.length * (2 * T + 7) by
    obtain ⟨B₁, hB₁_mono, hT_mem, hB₁_len⟩ :=
      hloop (List.finRange T) B₀ (by simp [T]) hcurr0
    refine ⟨B₁, fun z hz => hB₁_mono _ (hB₀_mono _ hz), hT_mem, ?_⟩
    have hlenT : (List.finRange T).length = numTerms k n := List.length_finRange
    rw [hlenT] at hB₁_len
    change B₁.builder.steps.length ≤ B.builder.steps.length + numTerms k n * (2 * numTerms k n + 7) + 1
    dsimp only [T] at hB₁_len
    omega
  intro rem
  induction rem with
  | nil =>
      intro B_cur _ hmem
      refine ⟨B_cur, fun _ h => h, by simpa [curr] using hmem, ?_⟩
      simp
  | cons tidx rest ih =>
      intro B_cur hlen hmem
      have hrest_len : rest.length ≤ T := Nat.le_trans (Nat.le_succ _) hlen
      have hR_sz := hcurr_sz rest hrest_len
      rcases hstep tidx with ⟨s_sub, hs_mem, hsub⟩ |
          ⟨C, pref, pairs, hC_cnf, hpairs_len, hC_sub, hpairs, hpref, hpairs_mem, hM_ax, hM_line⟩
      · obtain ⟨B₁, hB₁_mono, hcurr_rest, hB₁_len⟩ :=
          deriveWeak B_cur (curr (tidx :: rest)) (curr rest) hmem (hcurr_kdnf rest)
            (fun s hs => by
              dsimp only [curr] at hs
              rcases List.mem_append.mp hs with hs1 | hs2
              · simp only [List.map_cons] at hs1
                rcases List.mem_cons.mp hs1 with rfl | hs_rest
                · exact ⟨s_sub, List.mem_append_right _ hs_mem, hsub⟩
                · exact ⟨s, List.mem_append_left _ hs_rest, fun _ h => h⟩
              · exact ⟨s, List.mem_append_right _ hs2, fun _ h => h⟩) hR_sz
        obtain ⟨B₂, hB₂_mono, hT_mem, hB₂_len⟩ := ih B₁ hrest_len hcurr_rest
        refine ⟨B₂, fun z hz => hB₂_mono _ (hB₁_mono _ hz), hT_mem, ?_⟩
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at *
        omega
      · have hM_line' : (k + 2) * (1 + pref.length + pairs.length +
            (curr rest).length + 1) + 1 ≤ M := by
          have hclen : (curr rest).length ≤ numTerms k n + targetRest.length := by
            dsimp only [curr, T]; rw [List.length_append, List.length_map]
            exact Nat.add_le_add_right hrest_len _
          have hle := Nat.mul_le_mul_left (k + 2) (by omega :
            1 + pref.length + pairs.length + (curr rest).length + 1 ≤
            1 + pref.length + pairs.length + (numTerms k n + targetRest.length) + 1)
          omega
        obtain ⟨B₁, hB₁_mono, hF_mem, hB₁_len⟩ :=
          replaceWithConjoinedClause hk B_cur (curr (tidx :: rest)) hmem (curr rest)
            (hcurr_kdnf rest) (aLit k n m (s' + 1) (varPresent u tidx) true)
            (termToBobLits k n m (s' + 1) (getTerm tidx))
            (fun s hs => by
              dsimp only [curr] at hs
              rcases List.mem_append.mp hs with hs1 | hs2
              · simp only [List.map_cons] at hs1
                rcases List.mem_cons.mp hs1 with rfl | hs_rest
                · exact Or.inl rfl
                · exact Or.inr (List.mem_append_left _ hs_rest)
              · exact Or.inr (List.mem_append_right _ hs2))
            C hC_cnf pref pairs hC_sub hpairs hM_ax hM_line'
        let F_out := clauseToDNF pref ++ pairs.map (fun qp => qp.1 :: qp.2) ++ curr rest
        obtain ⟨B₂, hB₂_mono, hcurr_rest, hB₂_len⟩ :=
          deriveWeak B₁ F_out (curr rest) hF_mem (hcurr_kdnf rest) (fun s hs => by
            dsimp only [F_out] at hs
            rcases List.mem_append.mp hs with hs1 | hsR
            · rcases List.mem_append.mp hs1 with hsP | hsD
              · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hsP
                exact ⟨[l], List.mem_append_right _ (hpref l hl), fun _ h => h⟩
              · obtain ⟨qp, hqp, rfl⟩ := List.mem_map.mp hsD
                exact ⟨qp.1 :: qp.2, List.mem_append_right _ (hpairs_mem qp hqp), fun _ h => h⟩
            · exact ⟨s, hsR, fun _ h => h⟩) hR_sz
        obtain ⟨B₃, hB₃_mono, hT_mem, hB₃_len⟩ := ih B₂ hrest_len hcurr_rest
        refine ⟨B₃, fun z hz => hB₃_mono _ (hB₂_mono _ (hB₁_mono _ hz)), hT_mem, ?_⟩
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at *
        dsimp only [T] at *; omega

private theorem mem_bobCNF_allLits {k n m s' : Nat} (hk : 1 ≤ k) (j : Fin m) :
    (allLits n).map (fun l => bSatLit k n m (s' + 1) j l.var l.sign true) ∈
      (resKReflSplit k n m (s' + 1) hk).toCNF := by
  refine List.mem_append_right _ ?_
  dsimp only [resKReflSplit]
  unfold bobClauses
  rw [List.mem_flatMap]
  exact ⟨j, List.mem_finRange j, List.mem_append_left _ (List.mem_singleton_self _)⟩

private theorem mem_bobCNF_z {k n m s' : Nat} (hk : 1 ≤ k) (j : Fin m) (l : Lit n) :
    [bSatLit k n m (s' + 1) j l.var l.sign false,
      zLit k n m (s' + 1) j l.var l.sign true] ∈
      (resKReflSplit k n m (s' + 1) hk).toCNF := by
  refine List.mem_append_right _ ?_
  dsimp only [resKReflSplit]
  unfold bobClauses
  rw [List.mem_flatMap]
  refine ⟨j, List.mem_finRange j, List.mem_append_right _ ?_⟩
  rw [List.mem_flatMap]
  exact ⟨l, mem_allLits l, List.mem_cons_self⟩

private theorem mem_bobCNF_alpha {k n m s' : Nat} (hk : 1 ≤ k) (j : Fin m) (l : Lit n) :
    [bSatLit k n m (s' + 1) j l.var l.sign false,
      bLit k n m (s' + 1) l.var l.sign] ∈
      (resKReflSplit k n m (s' + 1) hk).toCNF := by
  refine List.mem_append_right _ ?_
  dsimp only [resKReflSplit]
  unfold bobClauses
  rw [List.mem_flatMap]
  refine ⟨j, List.mem_finRange j, List.mem_append_right _ ?_⟩
  rw [List.mem_flatMap]
  exact ⟨l, mem_allLits l, List.mem_cons_of_mem _ List.mem_cons_self⟩

private theorem mem_aliceCNF_ruleSel {k n m s' : Nat} (hk : 1 ≤ k) (ℓ : Fin (s' + 1)) :
    [aLit k n m (s' + 1) (varKind ℓ 0) true, aLit k n m (s' + 1) (varKind ℓ 1) true,
      aLit k n m (s' + 1) (varKind ℓ 2) true, aLit k n m (s' + 1) (varKind ℓ 3) true] ∈
      (resKReflSplit k n m (s' + 1) hk).toCNF := by
  refine mem_aliceCNF_of_line hk ℓ ?_
  unfold aliceLineClauses; simp only [List.mem_append, or_assoc]
  exact Or.inl (List.mem_singleton_self _)

private theorem mem_aliceCNF_op0_sel {k n m s' : Nat} (hk : 1 ≤ k) (ℓ : Fin (s' + 1)) :
    (aLit k n m (s' + 1) (varKind ℓ 0) false ::
      (List.finRange m).map (fun j => aLit k n m (s' + 1) (varAxCl ℓ j) true)) ∈
      (resKReflSplit k n m (s' + 1) hk).toCNF := by
  refine mem_aliceCNF_of_line hk ℓ ?_
  unfold aliceLineClauses; simp only [List.mem_append, or_assoc]
  exact Or.inr (Or.inl (List.mem_singleton_self _))

private theorem mem_aliceCNF_op0_lit {k n m s' : Nat} (hk : 1 ≤ k) (ℓ : Fin (s' + 1))
    (j : Fin m) (l : Lit n) :
    (let tidx := termFin (k := k) (t := [l]) (by simp; exact hk)
     [aLit k n m (s' + 1) (varKind ℓ 0) false, aLit k n m (s' + 1) (varAxCl ℓ j) false,
      zLit k n m (s' + 1) j l.var l.sign false, aLit k n m (s' + 1) (varPresent ℓ tidx) true]) ∈
      (resKReflSplit k n m (s' + 1) hk).toCNF := by
  refine mem_aliceCNF_of_line hk ℓ ?_
  unfold aliceLineClauses; simp only [List.mem_append, or_assoc]
  exact Or.inr (Or.inr (Or.inl (List.mem_flatMap.mpr
    ⟨j, List.mem_finRange j, List.mem_map_of_mem (mem_allLits l)⟩)))

private theorem mem_aliceCNF_op1_sel {k n m s' : Nat} (hk : 1 ≤ k) (ℓ : Fin (s' + 1)) :
    (aLit k n m (s' + 1) (varKind ℓ 1) false ::
      (prevLines ℓ).map (fun u => aLit k n m (s' + 1) (varPrem1 ℓ u) true)) ∈
      (resKReflSplit k n m (s' + 1) hk).toCNF := by
  refine mem_aliceCNF_of_line hk ℓ ?_
  unfold aliceLineClauses; simp only [List.mem_append, or_assoc]
  exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_singleton_self _))))

private theorem mem_aliceCNF_op1_step {k n m s' : Nat} (hk : 1 ≤ k) (ℓ u : Fin (s' + 1))
    (hu : u.val < ℓ.val) (tidx : Fin (numTerms k n)) :
    ([aLit k n m (s' + 1) (varKind ℓ 1) false, aLit k n m (s' + 1) (varPrem1 ℓ u) false,
      aLit k n m (s' + 1) (varPresent u tidx) false] ++
     (subTermIdxs k n tidx).map (fun sidx => aLit k n m (s' + 1) (varPresent ℓ sidx) true)) ∈
      (resKReflSplit k n m (s' + 1) hk).toCNF := by
  refine mem_aliceCNF_of_line hk ℓ ?_
  unfold aliceLineClauses; simp only [List.mem_append, or_assoc]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_flatMap.mpr
    ⟨u, mem_prevLines_iff.mpr hu, List.mem_map_of_mem (List.mem_finRange tidx)⟩)))))

private theorem mem_aliceCNF_op2_sels {k n m s' : Nat} (hk : 1 ≤ k) (ℓ : Fin (s' + 1))
    {c : Clause (totalReflVars k n m (s' + 1))}
    (hc : c ∈
      [ aLit k n m (s' + 1) (varKind ℓ 2) false ::
          (prevLines ℓ).map (fun u => aLit k n m (s' + 1) (varPrem1 ℓ u) true)
      , aLit k n m (s' + 1) (varKind ℓ 2) false ::
          (prevLines ℓ).map (fun u => aLit k n m (s' + 1) (varPrem2 ℓ u) true)
      , aLit k n m (s' + 1) (varKind ℓ 2) false ::
          (List.finRange (numTerms k n)).map (fun tidx => aLit k n m (s' + 1) (varW1 ℓ tidx) true)
      , aLit k n m (s' + 1) (varKind ℓ 2) false ::
          (List.finRange (numTerms k n)).map (fun tidx => aLit k n m (s' + 1) (varW2 ℓ tidx) true)
      , aLit k n m (s' + 1) (varKind ℓ 2) false ::
          (List.finRange (numTerms k n)).map
            (fun tidx => aLit k n m (s' + 1) (varWOut ℓ tidx) true) ]) :
    c ∈ (resKReflSplit k n m (s' + 1) hk).toCNF := by
  refine mem_aliceCNF_of_line hk ℓ ?_
  unfold aliceLineClauses; simp only [List.mem_append, or_assoc]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc)))))

private theorem mem_aliceCNF_op2_transfer1 {k n m s' : Nat} (hk : 1 ≤ k) (ℓ : Fin (s' + 1))
    {c : Clause (totalReflVars k n m (s' + 1))}
    (hc : c ∈ transferClauses k n m (s' + 1) ℓ 2 varPrem1 varW1) :
    c ∈ (resKReflSplit k n m (s' + 1) hk).toCNF := by
  refine mem_aliceCNF_of_line hk ℓ ?_
  unfold aliceLineClauses; simp only [List.mem_append, or_assoc]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc))))))

private theorem mem_aliceCNF_op2_transfer2 {k n m s' : Nat} (hk : 1 ≤ k) (ℓ : Fin (s' + 1))
    {c : Clause (totalReflVars k n m (s' + 1))}
    (hc : c ∈ transferClauses k n m (s' + 1) ℓ 2 varPrem2 varW2) :
    c ∈ (resKReflSplit k n m (s' + 1) hk).toCNF := by
  refine mem_aliceCNF_of_line hk ℓ ?_
  unfold aliceLineClauses; simp only [List.mem_append, or_assoc]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc)))))))

private theorem mem_aliceCNF_op2_wOutPres {k n m s' : Nat} (hk : 1 ≤ k) (ℓ : Fin (s' + 1))
    (tidx : Fin (numTerms k n)) :
    [aLit k n m (s' + 1) (varKind ℓ 2) false, aLit k n m (s' + 1) (varWOut ℓ tidx) false,
      aLit k n m (s' + 1) (varPresent ℓ tidx) true] ∈
      (resKReflSplit k n m (s' + 1) hk).toCNF := by
  refine mem_aliceCNF_of_line hk ℓ ?_
  unfold aliceLineClauses; simp only [List.mem_append, or_assoc]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl (List.mem_map_of_mem (List.mem_finRange tidx))))))))))

private theorem mem_aliceCNF_op2_main {k n m s' : Nat} (hk : 1 ≤ k) (ℓ : Fin (s' + 1))
    (tidx₁ tidx₂ tidx : Fin (numTerms k n))
    (hnot : ¬ ∀ l ∈ getTerm tidx, l ∈ getTerm tidx₁ ∨ l ∈ getTerm tidx₂) :
    [aLit k n m (s' + 1) (varKind ℓ 2) false, aLit k n m (s' + 1) (varW1 ℓ tidx₁) false,
      aLit k n m (s' + 1) (varW2 ℓ tidx₂) false, aLit k n m (s' + 1) (varWOut ℓ tidx) false] ∈
      (resKReflSplit k n m (s' + 1) hk).toCNF := by
  refine mem_aliceCNF_of_line hk ℓ ?_
  unfold aliceLineClauses; simp only [List.mem_append, or_assoc]
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))
  rw [List.mem_flatMap]
  refine ⟨tidx₁, List.mem_finRange _, List.mem_flatMap.mpr ⟨tidx₂, List.mem_finRange _,
    List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange tidx, ?_⟩)⟩⟩
  simp only [Bool.not_eq_true', List.all_eq_false, decide_eq_false_iff_not, not_or]
  rcases Classical.not_forall.mp hnot with ⟨l, hl⟩
  rcases not_imp.mp hl with ⟨hl_in, hnot_12⟩
  exact ⟨l, hl_in, fun h => hnot_12 (by simpa [Bool.or_eq_true] using h)⟩

private theorem mem_aliceCNF_op3_sels {k n m s' : Nat} (hk : 1 ≤ k) (ℓ : Fin (s' + 1))
    {c : Clause (totalReflVars k n m (s' + 1))}
    (hc : c ∈
      [ aLit k n m (s' + 1) (varKind ℓ 3) false ::
          (prevLines ℓ).map (fun u => aLit k n m (s' + 1) (varPrem1 ℓ u) true)
      , aLit k n m (s' + 1) (varKind ℓ 3) false ::
          (prevLines ℓ).map (fun u => aLit k n m (s' + 1) (varPrem2 ℓ u) true)
      , aLit k n m (s' + 1) (varKind ℓ 3) false ::
          (List.finRange (numTerms k n)).map
            (fun tidx => aLit k n m (s' + 1) (varW1 ℓ tidx) true) ]) :
    c ∈ (resKReflSplit k n m (s' + 1) hk).toCNF := by
  refine mem_aliceCNF_of_line hk ℓ ?_
  unfold aliceLineClauses; simp only [List.mem_append, or_assoc]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inl hc))))))))))

private theorem mem_aliceCNF_op3_transfer1 {k n m s' : Nat} (hk : 1 ≤ k) (ℓ : Fin (s' + 1))
    {c : Clause (totalReflVars k n m (s' + 1))}
    (hc : c ∈ transferClauses k n m (s' + 1) ℓ 3 varPrem1 varW1) :
    c ∈ (resKReflSplit k n m (s' + 1) hk).toCNF := by
  refine mem_aliceCNF_of_line hk ℓ ?_
  unfold aliceLineClauses; simp only [List.mem_append, or_assoc]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inl hc)))))))))))

private theorem mem_aliceCNF_op3_main {k n m s' : Nat} (hk : 1 ≤ k) (ℓ u₂ : Fin (s' + 1))
    (hu₂ : u₂.val < ℓ.val) (tidx sidx : Fin (numTerms k n))
    (hnot : ¬ ∃ l ∈ getTerm tidx, getTerm sidx = [negLit l]) :
    [aLit k n m (s' + 1) (varKind ℓ 3) false, aLit k n m (s' + 1) (varPrem2 ℓ u₂) false,
      aLit k n m (s' + 1) (varW1 ℓ tidx) false, aLit k n m (s' + 1) (varPresent u₂ sidx) false,
      aLit k n m (s' + 1) (varPresent ℓ sidx) true] ∈
      (resKReflSplit k n m (s' + 1) hk).toCNF := by
  refine mem_aliceCNF_of_line hk ℓ ?_
  unfold aliceLineClauses; simp only [List.mem_append, or_assoc]
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr ?_)))))))))))
  rw [List.mem_flatMap]
  refine ⟨u₂, mem_prevLines_iff.mpr hu₂, List.mem_flatMap.mpr ⟨tidx, List.mem_finRange _,
    List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange sidx, ?_⟩)⟩⟩
  simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_false_iff_not]
  exact fun l hl h_eq => hnot ⟨l, hl, of_decide_eq_true h_eq⟩

private theorem reflM_ge_60 (k n m s : Nat) : 60 ≤ reflM k n m s := by
  dsimp only [reflM, reflU]; nlinarith

private theorem dnfSize_le_reflM {k n m s' : Nat}
    {F : ResKDNF (totalReflVars k n m (s' + 1))}
    (hkF : isKDNF (k + 1) F = true)
    (hlen : F.length ≤ 6 * reflU k n m (s' + 1) + 2 * k + 30) :
    dnfSize F ≤ reflM k n m (s' + 1) := by
  have h1 := dnfSize_le_of_isKDNF hkF
  change dnfSize F ≤ (k + 2) * F.length + 1 at h1
  have h2 := Nat.mul_le_mul_left (k + 2) hlen
  dsimp only [reflM]
  omega

private theorem axSize_le_reflM {k n m s' len : Nat}
    (hlen : 2 * len + 1 ≤ 6 * reflU k n m (s' + 1) + 2 * k + 30) :
    2 * len + 1 ≤ reflM k n m (s' + 1) := by
  have h1 : 1 * (6 * reflU k n m (s' + 1) + 2 * k + 30) ≤
      (k + 2) * (6 * reflU k n m (s' + 1) + 2 * k + 30) :=
    Nat.mul_le_mul_right _ (by omega)
  dsimp only [reflM]
  omega

private theorem reflM_mul_le {k n m s' a : Nat}
    (ha : a ≤ 6 * reflU k n m (s' + 1) + 2 * k + 30) :
    (k + 2) * a + 1 ≤ reflM k n m (s' + 1) := by
  have := Nat.mul_le_mul_left (k + 2) ha
  dsimp only [reflM]
  omega

private theorem stepPow_mul {len x : Nat} (c p : Nat) (hlen : len ≤ x) (hx : 1 ≤ x) :
    len * (c * x ^ p) + len + 2 ≤ (c + 3) * x ^ (p + 1) := by
  have h1 : len * (c * x ^ p) ≤ x * (c * x ^ p) := Nat.mul_le_mul_right _ hlen
  have h2 : x * (c * x ^ p) = c * x ^ (p + 1) := by ring
  have h3 : x ≤ x ^ (p + 1) := Nat.le_self_pow (Nat.succ_ne_zero p) x
  have h4 : 1 ≤ x ^ (p + 1) := Nat.one_le_pow (p + 1) x hx
  have h5 : (c + 3) * x ^ (p + 1) = c * x ^ (p + 1) + 3 * x ^ (p + 1) := by ring
  omega

private theorem collectAndCut {α : Type} {k n m s' : Nat} (hk : 1 ≤ k)
    (B : BoundedResK (k + 1) (totalReflVars k n m (s' + 1)) (reflM k n m (s' + 1))
      (resKReflSplit k n m (s' + 1) hk).toCNF)
    (xs : List α)
    (litOf : α → Lit (totalReflVars k n m (s' + 1)))
    (prefLits : List (Lit (totalReflVars k n m (s' + 1))))
    (ℓ : Fin (s' + 1))
    (selHead : Lit (totalReflVars k n m (s' + 1)))
    (hselHead : selHead ∈ prefLits)
    (hsel : (selHead :: xs.map litOf) ∈ (resKReflSplit k n m (s' + 1) hk).toCNF)
    (hsel_len : 2 * (xs.length + 1) + 1 ≤ 6 * reflU k n m (s' + 1) + 2 * k + 30)
    (hR_len : xs.length + (prefLits.length + numTerms k n) ≤ 6 * reflU k n m (s' + 1) + 2 * k + 30)
    (stepCost : Nat)
    (hstep : ∀ (x : α), x ∈ xs →
      ∀ (B_cur : BoundedResK (k + 1) (totalReflVars k n m (s' + 1)) (reflM k n m (s' + 1))
        (resKReflSplit k n m (s' + 1) hk).toCNF),
      (∀ z ∈ B.builder.derived, z ∈ B_cur.builder.derived) →
      ∃ B' : BoundedResK (k + 1) (totalReflVars k n m (s' + 1)) (reflM k n m (s' + 1))
        (resKReflSplit k n m (s' + 1) hk).toCNF,
        (∀ z ∈ B_cur.builder.derived, z ∈ B'.builder.derived) ∧
        (clauseToDNF (negLit (litOf x) :: prefLits) ++ satDNF k n m (s' + 1) ℓ) ∈
          B'.builder.derived ∧
        B'.builder.steps.length ≤ B_cur.builder.steps.length + stepCost) :
    ∃ B' : BoundedResK (k + 1) (totalReflVars k n m (s' + 1)) (reflM k n m (s' + 1))
        (resKReflSplit k n m (s' + 1) hk).toCNF,
      (∀ z ∈ B.builder.derived, z ∈ B'.builder.derived) ∧
      (clauseToDNF prefLits ++ satDNF k n m (s' + 1) ℓ) ∈ B'.builder.derived ∧
      B'.builder.steps.length ≤ B.builder.steps.length + xs.length * stepCost + xs.length + 2 := by
  let N := totalReflVars k n m (s' + 1)
  let cnf := (resKReflSplit k n m (s' + 1) hk).toCNF
  let M := reflM k n m (s' + 1)
  let R : ResKDNF N := clauseToDNF prefLits ++ satDNF k n m (s' + 1) ℓ
  have hkR : isKDNF (k + 1) R = true :=
    isKDNF_append_iff.mpr ⟨isKDNF_clauseToDNF_succ _, satDNF_isKDNF k n m (s' + 1) ℓ⟩
  have hxs_loop : ∀ (rem : List α) (B_cur : BoundedResK (k + 1) N M cnf),
      (∀ x ∈ rem, x ∈ xs) →
      (∀ z ∈ B.builder.derived, z ∈ B_cur.builder.derived) →
      ∃ B' : BoundedResK (k + 1) N M cnf,
        (∀ z ∈ B_cur.builder.derived, z ∈ B'.builder.derived) ∧
        (∀ x ∈ rem, ([negLit (litOf x)] :: R) ∈ B'.builder.derived) ∧
        B'.builder.steps.length ≤ B_cur.builder.steps.length + rem.length * stepCost := by
    intro rem
    induction rem with
    | nil =>
        intro B_cur _ _
        exact ⟨B_cur, fun _ h => h, fun _ h => False.elim (List.not_mem_nil h), by simp⟩
    | cons x rest ih =>
        intro B_cur hrem hmono
        obtain ⟨B₁, hB₁_m, hHx_mem, hB₁_l⟩ := hstep x (hrem x List.mem_cons_self) B_cur hmono
        obtain ⟨B₂, hB₂_m, hrest_mem, hB₂_l⟩ :=
          ih B₁ (fun y hy => hrem y (List.mem_cons_of_mem _ hy)) (fun z hz => hB₁_m _ (hmono z hz))
        refine ⟨B₂, fun z hz => hB₂_m _ (hB₁_m _ hz), fun y hy => ?_, ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hrest
          · exact hB₂_m _ hHx_mem
          · exact hrest_mem y hrest
        · rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  obtain ⟨B₁, hB₁_m, hHx_all, hB₁_l⟩ := hxs_loop xs B (fun _ h => h) (fun _ h => h)
  let C_sel := selHead :: xs.map litOf
  have hCsel_len : C_sel.length = xs.length + 1 := by simp [C_sel]
  obtain ⟨B₂, hB₂_m, hSel_mem, hB₂_l⟩ :=
    deriveAx B₁ (by omega : 1 ≤ k + 1) C_sel hsel (axSize_le_reflM (hCsel_len ▸ hsel_len))
  obtain ⟨B₃, hB₃_m, hR_mem, hB₃_l⟩ :=
    cutFold hk B₂ (clauseToDNF C_sel) hSel_mem xs litOf R hkR
      (fun x => [negLit (litOf x)] :: R)
      (fun x hx => hB₂_m _ (hHx_all x hx))
      (fun _ _ s hs => List.mem_cons.mp hs)
      (fun s hs => by
        dsimp only [C_sel, clauseToDNF] at hs
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact Or.inr (List.mem_append_left _ (List.mem_map_of_mem hselHead))
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl'
          exact Or.inl ⟨x, hx, rfl⟩)
      (reflM_mul_le (by
        have hr : R.length = prefLits.length + numTerms k n := by
          dsimp only [R, clauseToDNF]; rw [List.length_append, List.length_map, satDNF_length]
        rw [hr]; exact hR_len))
  exact ⟨B₃, fun z hz => hB₃_m _ (hB₂_m _ (hB₁_m _ hz)), hR_mem, by omega⟩

private theorem prevLines_length_le {s' : Nat} (ℓ : Fin (s' + 1)) :
    (prevLines ℓ).length ≤ s' + 1 := by
  simp only [prevLines]
  simpa [List.length_finRange] using
    List.length_filter_le (fun u => decide (u.val < ℓ.val)) (List.finRange (s' + 1))

private theorem collectPrev {k n m s' : Nat} (hk : 1 ≤ k)
    (B : BoundedResK (k + 1) (totalReflVars k n m (s' + 1)) (reflM k n m (s' + 1))
      (resKReflSplit k n m (s' + 1) hk).toCNF)
    (varPrem : Fin (s' + 1) → Fin (s' + 1) → Fin (aliceVarCount k n m (s' + 1)))
    (prefLits : List (Lit (totalReflVars k n m (s' + 1)))) (hplen : prefLits.length ≤ 4)
    (ℓ : Fin (s' + 1)) (selHead : Lit (totalReflVars k n m (s' + 1))) (hselHead : selHead ∈ prefLits)
    (hsel : (selHead :: (prevLines ℓ).map (fun u => aLit k n m (s' + 1) (varPrem ℓ u) true)) ∈
      (resKReflSplit k n m (s' + 1) hk).toCNF)
    (c p : Nat)
    (hstep : ∀ u ∈ prevLines ℓ, ∀ (B_cur : BoundedResK (k + 1) (totalReflVars k n m (s' + 1))
        (reflM k n m (s' + 1)) (resKReflSplit k n m (s' + 1) hk).toCNF),
      (∀ z ∈ B.builder.derived, z ∈ B_cur.builder.derived) →
      ∃ B' : BoundedResK (k + 1) (totalReflVars k n m (s' + 1)) (reflM k n m (s' + 1))
        (resKReflSplit k n m (s' + 1) hk).toCNF,
        (∀ z ∈ B_cur.builder.derived, z ∈ B'.builder.derived) ∧
        (clauseToDNF (aLit k n m (s' + 1) (varPrem ℓ u) false :: prefLits) ++
          satDNF k n m (s' + 1) ℓ) ∈ B'.builder.derived ∧
        B'.builder.steps.length ≤ B_cur.builder.steps.length + c * (reflU k n m (s' + 1)) ^ p) :
    ∃ B' : BoundedResK (k + 1) (totalReflVars k n m (s' + 1)) (reflM k n m (s' + 1))
        (resKReflSplit k n m (s' + 1) hk).toCNF,
      (∀ z ∈ B.builder.derived, z ∈ B'.builder.derived) ∧
      (clauseToDNF prefLits ++ satDNF k n m (s' + 1) ℓ) ∈ B'.builder.derived ∧
      B'.builder.steps.length ≤ B.builder.steps.length + (c + 3) * (reflU k n m (s' + 1)) ^ (p + 1) := by
  have hprev_le : (prevLines ℓ).length ≤ s' + 1 := prevLines_length_le ℓ
  have hprev_U : (prevLines ℓ).length ≤ reflU k n m (s' + 1) := by dsimp only [reflU]; omega
  have h1_U : 1 ≤ reflU k n m (s' + 1) := by dsimp only [reflU]; omega
  obtain ⟨B', hm, hr, hl⟩ := collectAndCut hk B (prevLines ℓ)
    (fun u => aLit k n m (s' + 1) (varPrem ℓ u) true) prefLits ℓ selHead hselHead hsel
    (by dsimp only [reflU]; omega) (by dsimp only [reflU]; omega) (c * (reflU k n m (s' + 1)) ^ p) hstep
  have hsp := stepPow_mul c p hprev_U h1_U
  exact ⟨B', hm, hr, by omega⟩

private theorem collectTerms {k n m s' : Nat} (hk : 1 ≤ k)
    (B : BoundedResK (k + 1) (totalReflVars k n m (s' + 1)) (reflM k n m (s' + 1))
      (resKReflSplit k n m (s' + 1) hk).toCNF)
    (varWit : Fin (s' + 1) → Fin (numTerms k n) → Fin (aliceVarCount k n m (s' + 1)))
    (prefLits : List (Lit (totalReflVars k n m (s' + 1)))) (hplen : prefLits.length ≤ 5)
    (ℓ : Fin (s' + 1)) (selHead : Lit (totalReflVars k n m (s' + 1))) (hselHead : selHead ∈ prefLits)
    (hsel : (selHead :: (List.finRange (numTerms k n)).map
      (fun tidx => aLit k n m (s' + 1) (varWit ℓ tidx) true)) ∈
      (resKReflSplit k n m (s' + 1) hk).toCNF)
    (c p : Nat)
    (hstep : ∀ tidx ∈ List.finRange (numTerms k n),
      ∀ (B_cur : BoundedResK (k + 1) (totalReflVars k n m (s' + 1)) (reflM k n m (s' + 1))
        (resKReflSplit k n m (s' + 1) hk).toCNF),
      (∀ z ∈ B.builder.derived, z ∈ B_cur.builder.derived) →
      ∃ B' : BoundedResK (k + 1) (totalReflVars k n m (s' + 1)) (reflM k n m (s' + 1))
        (resKReflSplit k n m (s' + 1) hk).toCNF,
        (∀ z ∈ B_cur.builder.derived, z ∈ B'.builder.derived) ∧
        (clauseToDNF (aLit k n m (s' + 1) (varWit ℓ tidx) false :: prefLits) ++
          satDNF k n m (s' + 1) ℓ) ∈ B'.builder.derived ∧
        B'.builder.steps.length ≤ B_cur.builder.steps.length + c * (reflU k n m (s' + 1)) ^ p) :
    ∃ B' : BoundedResK (k + 1) (totalReflVars k n m (s' + 1)) (reflM k n m (s' + 1))
        (resKReflSplit k n m (s' + 1) hk).toCNF,
      (∀ z ∈ B.builder.derived, z ∈ B'.builder.derived) ∧
      (clauseToDNF prefLits ++ satDNF k n m (s' + 1) ℓ) ∈ B'.builder.derived ∧
      B'.builder.steps.length ≤ B.builder.steps.length + (c + 3) * (reflU k n m (s' + 1)) ^ (p + 1) := by
  have hT_U : (List.finRange (numTerms k n)).length ≤ reflU k n m (s' + 1) := by
    rw [List.length_finRange]; dsimp only [reflU]; omega
  have h1_U : 1 ≤ reflU k n m (s' + 1) := by dsimp only [reflU]; omega
  obtain ⟨B', hm, hr, hl⟩ := collectAndCut hk B (List.finRange (numTerms k n))
    (fun tidx => aLit k n m (s' + 1) (varWit ℓ tidx) true) prefLits ℓ selHead hselHead hsel
    (by rw [List.length_finRange]; dsimp only [reflU]; omega)
    (by rw [List.length_finRange]; dsimp only [reflU]; omega) (c * (reflU k n m (s' + 1)) ^ p) hstep
  have hsp := stepPow_mul c p hT_U h1_U
  exact ⟨B', hm, hr, by omega⟩

private theorem deriveOp0 {k n m s' : Nat} (hk : 1 ≤ k) (ℓ : Fin (s' + 1))
    (B : BoundedResK (k + 1) (totalReflVars k n m (s' + 1)) (reflM k n m (s' + 1))
      (resKReflSplit k n m (s' + 1) hk).toCNF) :
    ∃ B' : BoundedResK (k + 1) (totalReflVars k n m (s' + 1)) (reflM k n m (s' + 1))
        (resKReflSplit k n m (s' + 1) hk).toCNF,
      (∀ x ∈ B.builder.derived, x ∈ B'.builder.derived) ∧
      (clauseToDNF [aLit k n m (s' + 1) (varKind ℓ 0) false] ++
        satDNF k n m (s' + 1) ℓ) ∈ B'.builder.derived ∧
      B'.builder.steps.length ≤ B.builder.steps.length + 15 * (reflU k n m (s' + 1)) ^ 2 := by
  let N := totalReflVars k n m (s' + 1)
  let U := reflU k n m (s' + 1)
  let M := reflM k n m (s' + 1)
  obtain ⟨B', hB'_m, hR0, hB'_l⟩ :=
    collectAndCut hk B (List.finRange m)
      (fun j => aLit k n m (s' + 1) (varAxCl ℓ j) true)
      [aLit k n m (s' + 1) (varKind ℓ 0) false] ℓ
      (aLit k n m (s' + 1) (varKind ℓ 0) false) List.mem_cons_self
      (mem_aliceCNF_op0_sel hk ℓ)
      (by rw [List.length_finRange]; dsimp only [reflU]; omega)
      (by rw [List.length_finRange]; simp only [List.length_cons, List.length_nil]
          dsimp only [reflU]; omega)
      (12 * n + 2)
      (fun j _ B_cur _ => by
        let Rj := clauseToDNF [aLit k n m (s' + 1) (varAxCl ℓ j) false,
          aLit k n m (s' + 1) (varKind ℓ 0) false] ++ satDNF k n m (s' + 1) ℓ
        have hkRj : isKDNF (k + 1) Rj = true :=
          isKDNF_append_iff.mpr ⟨isKDNF_clauseToDNF_succ _, satDNF_isKDNF k n m (s' + 1) ℓ⟩
        let H_lit (l : Lit n) : ResKDNF N :=
          [bSatLit k n m (s' + 1) j l.var l.sign false] :: Rj
        have hkH : ∀ l : Lit n, isKDNF (k + 1) (H_lit l) = true := fun l =>
          isKDNF_eq_true_iff.mpr fun t ht => by
            rcases List.mem_cons.mp ht with rfl | htR
            · simp
            · exact isKDNF_eq_true_iff.mp hkRj t htR
        have hH_loop : ∀ (ls : List (Lit n)) (B_in : BoundedResK (k + 1) N M
            (resKReflSplit k n m (s' + 1) hk).toCNF),
            ∃ B' : BoundedResK (k + 1) N M (resKReflSplit k n m (s' + 1) hk).toCNF,
              (∀ x ∈ B_in.builder.derived, x ∈ B'.builder.derived) ∧
              (∀ l ∈ ls, H_lit l ∈ B'.builder.derived) ∧
              B'.builder.steps.length ≤ B_in.builder.steps.length + ls.length * 5 := by
          intro ls
          induction ls with
          | nil =>
              intro B_in
              exact ⟨B_in, fun _ h => h, fun _ h => False.elim (List.not_mem_nil h), by simp⟩
          | cons l _ ih_l =>
              intro B_in
              let tidx := termFin (k := k) (t := [l]) (by simp; exact hk)
              let C_al : Clause N :=
                [ aLit k n m (s' + 1) (varKind ℓ 0) false, aLit k n m (s' + 1) (varAxCl ℓ j) false
                , zLit k n m (s' + 1) j l.var l.sign false, aLit k n m (s' + 1) (varPresent ℓ tidx) true ]
              obtain ⟨B₁, hB₁_m, hC_al_mem, hB₁_l⟩ :=
                deriveAx B_in (by omega : 1 ≤ k + 1) C_al (mem_aliceCNF_op0_lit hk ℓ j l)
                  (axSize_le_reflM (by have : C_al.length = 4 := rfl; dsimp only [reflU]; omega))
              let C_bz : Clause N :=
                [bSatLit k n m (s' + 1) j l.var l.sign false, zLit k n m (s' + 1) j l.var l.sign true]
              obtain ⟨B₂, hB₂_m, hC_bz_mem, hB₂_l⟩ :=
                deriveAx B₁ (by omega : 1 ≤ k + 1) C_bz (mem_bobCNF_z hk j l)
                  (axSize_le_reflM (by have : C_bz.length = 2 := rfl; dsimp only [reflU]; omega))
              let L_mid : ResKDNF N :=
                clauseToDNF [ aLit k n m (s' + 1) (varKind ℓ 0) false, aLit k n m (s' + 1) (varAxCl ℓ j) false
                            , bSatLit k n m (s' + 1) j l.var l.sign false
                            , aLit k n m (s' + 1) (varPresent ℓ tidx) true ]
              have hkL_mid : isKDNF (k + 1) L_mid = true := isKDNF_clauseToDNF_succ _
              obtain ⟨B₃, hB₃_m, hL_mid_mem, hB₃_l⟩ :=
                deriveCut B₂ (clauseToDNF C_bz) (clauseToDNF C_al) L_mid
                  [zLit k n m (s' + 1) j l.var l.sign true]
                  hC_bz_mem (hB₂_m _ hC_al_mem) hkL_mid (by simp)
                  (fun s hs => by
                    dsimp only [C_bz, clauseToDNF] at hs
                    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
                    rcases hs with rfl | rfl <;> [exact Or.inr (by simp [L_mid, clauseToDNF]); exact Or.inl rfl])
                  (fun s hs => by
                    dsimp only [C_al, clauseToDNF] at hs
                    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
                    rcases hs with rfl | rfl | rfl | rfl
                    · exact Or.inr (by simp [L_mid, clauseToDNF])
                    · exact Or.inr (by simp [L_mid, clauseToDNF])
                    · exact Or.inl ⟨zLit k n m (s' + 1) j l.var l.sign true, List.mem_cons_self, rfl⟩
                    · exact Or.inr (by simp [L_mid, clauseToDNF]))
                  (dnfSize_le_reflM hkL_mid (by have : L_mid.length = 4 := rfl; dsimp only [reflU]; omega))
              let C_ba : Clause N :=
                [bSatLit k n m (s' + 1) j l.var l.sign false, bLit k n m (s' + 1) l.var l.sign]
              obtain ⟨B₄, hB₄_m, hC_ba_mem, hB₄_l⟩ := deriveAx B₃ (by omega : 1 ≤ k + 1) C_ba
                (mem_bobCNF_alpha hk j l)
                (axSize_le_reflM (by have : C_ba.length = 2 := rfl; dsimp only [reflU]; omega))
              have hsat_eq : satTerm k n m (s' + 1) ℓ tidx =
                  [aLit k n m (s' + 1) (varPresent ℓ tidx) true, bLit k n m (s' + 1) l.var l.sign] := by
                rw [satTerm, getTerm_termFin]; rfl
              obtain ⟨B₅, hB₅_m, hH_mem, hB₅_l⟩ := deriveAnd B₄ L_mid (clauseToDNF C_ba) (H_lit l)
                [aLit k n m (s' + 1) (varPresent ℓ tidx) true] [bLit k n m (s' + 1) l.var l.sign]
                (satTerm k n m (s' + 1) ℓ tidx) (hB₄_m _ hL_mid_mem) hC_ba_mem (hkH l)
                (by simp [L_mid, clauseToDNF]) (by simp [C_ba, clauseToDNF])
                (List.mem_cons_of_mem _ (List.mem_append_right _
                  (List.mem_map.mpr ⟨tidx, List.mem_finRange _, rfl⟩)))
                (fun b hb => by
                  rw [hsat_eq] at hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
                  rcases hb with rfl | rfl <;> simp)
                (fun s hs => by
                  dsimp only [L_mid, clauseToDNF] at hs
                  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
                  rcases hs with rfl | rfl | rfl | rfl
                  · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_left _ (by simp [clauseToDNF])))
                  · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_left _ (by simp [clauseToDNF])))
                  · exact Or.inr List.mem_cons_self
                  · exact Or.inl rfl)
                (fun s hs => by
                  dsimp only [C_ba, clauseToDNF] at hs
                  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
                  rcases hs with rfl | rfl <;> [exact Or.inr List.mem_cons_self; exact Or.inl rfl])
                (dnfSize_le_reflM (hkH l) (by
                  dsimp only [H_lit, Rj, clauseToDNF]
                  rw [List.length_cons, List.length_append, List.length_map, List.length_cons,
                    List.length_cons, List.length_nil, satDNF_length]
                  dsimp only [reflU]; omega))
              obtain ⟨B₆, hB₆_m, hls_mem, hB₆_l⟩ := ih_l B₅
              refine ⟨B₆, fun z hz => hB₆_m _ (hB₅_m _ (hB₄_m _ (hB₃_m _ (hB₂_m _ (hB₁_m _ hz))))),
                fun l' hl' => ?_, ?_⟩
              · rcases List.mem_cons.mp hl' with rfl | hrest <;>
                  [exact hB₆_m _ hH_mem; exact hls_mem l' hrest]
              · simp only [List.length_cons] at *; omega
        obtain ⟨B₁, hB₁_m, hH_mem, hB₁_l⟩ := hH_loop (allLits n) B_cur
        let C_all : Clause N := (allLits n).map (fun l => bSatLit k n m (s' + 1) j l.var l.sign true)
        obtain ⟨B₂, hB₂_m, hCall_mem, hB₂_l⟩ := deriveAx B₁ (by omega : 1 ≤ k + 1) C_all
          (mem_bobCNF_allLits hk j) (axSize_le_reflM (by
            simp only [C_all, List.length_map, allLits_length]; dsimp only [reflU]; omega))
        obtain ⟨B₃, hB₃_m, hRj_mem, hB₃_l⟩ := cutFold hk B₂ (clauseToDNF C_all) hCall_mem (allLits n)
          (fun l => bSatLit k n m (s' + 1) j l.var l.sign true) Rj hkRj H_lit
          (fun l hl => hB₂_m _ (hH_mem l hl)) (fun l _ s hs => List.mem_cons.mp hs)
          (fun s hs => by
            obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hs
            obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hlt
            exact Or.inl ⟨l, hl, rfl⟩)
          (reflM_mul_le (by
            rw [allLits_length]; dsimp only [Rj, clauseToDNF]
            rw [List.length_append, List.length_map, List.length_cons, List.length_cons,
              List.length_nil, satDNF_length]; dsimp only [reflU]; omega))
        rw [allLits_length] at hB₁_l hB₃_l
        exact ⟨B₃, fun z hz => hB₃_m _ (hB₂_m _ (hB₁_m _ hz)), hRj_mem, by omega⟩)
  refine ⟨B', hB'_m, hR0, ?_⟩
  rw [List.length_finRange] at hB'_l
  have h1 : m ≤ reflU k n m (s' + 1) := by dsimp only [reflU]; omega
  have h2 : 12 * n + 2 ≤ 12 * reflU k n m (s' + 1) := by dsimp only [reflU]; omega
  have h3 : m * (12 * n + 2) ≤ reflU k n m (s' + 1) * (12 * reflU k n m (s' + 1)) := Nat.mul_le_mul h1 h2
  have h4 : 1 ≤ reflU k n m (s' + 1) := by dsimp only [reflU]; omega
  have h5 : m + 2 ≤ 3 * reflU k n m (s' + 1) := by dsimp only [reflU]; omega
  have h6 : reflU k n m (s' + 1) ≤ (reflU k n m (s' + 1)) ^ 2 := Nat.le_self_pow (by omega : 2 ≠ 0) _
  have h7 : reflU k n m (s' + 1) * (12 * reflU k n m (s' + 1)) = 12 * (reflU k n m (s' + 1)) ^ 2 := by ring
  omega

private theorem deriveOp1 {k n m s' : Nat} (hk : 1 ≤ k) (ℓ : Fin (s' + 1))
    (B : BoundedResK (k + 1) (totalReflVars k n m (s' + 1)) (reflM k n m (s' + 1))
      (resKReflSplit k n m (s' + 1) hk).toCNF)
    (hprev : ∀ u : Fin (s' + 1), u.val < ℓ.val →
      satDNF k n m (s' + 1) u ∈ B.builder.derived) :
    ∃ B' : BoundedResK (k + 1) (totalReflVars k n m (s' + 1)) (reflM k n m (s' + 1))
        (resKReflSplit k n m (s' + 1) hk).toCNF,
      (∀ x ∈ B.builder.derived, x ∈ B'.builder.derived) ∧
      (clauseToDNF [aLit k n m (s' + 1) (varKind ℓ 1) false] ++
        satDNF k n m (s' + 1) ℓ) ∈ B'.builder.derived ∧
      B'.builder.steps.length ≤ B.builder.steps.length + 13 * (reflU k n m (s' + 1)) ^ 3 := by
  let T := numTerms k n
  let U := reflU k n m (s' + 1)
  have hT_U : T ≤ U := by dsimp only [U, reflU, T]; omega
  have h1_U : 1 ≤ U := by dsimp only [U, reflU]; omega
  have hT2 : T * (2 * T + 7) + 1 ≤ 10 * U ^ 2 := by
    have : T ^ 2 ≤ U ^ 2 := Nat.pow_le_pow_left hT_U 2
    have : U ≤ U ^ 2 := Nat.le_self_pow (by omega : 2 ≠ 0) U
    nlinarith
  exact collectPrev hk B varPrem1 [aLit k n m (s' + 1) (varKind ℓ 1) false] (by simp) ℓ
    (aLit k n m (s' + 1) (varKind ℓ 1) false) List.mem_cons_self (mem_aliceCNF_op1_sel hk ℓ) 10 2
    (fun u hu B_cur hmono => by
      have hu_lt : u.val < ℓ.val := mem_prevLines_iff.mp hu
      let Ru := clauseToDNF [aLit k n m (s' + 1) (varPrem1 ℓ u) false,
        aLit k n m (s' + 1) (varKind ℓ 1) false] ++ satDNF k n m (s' + 1) ℓ
      have hkRu : isKDNF (k + 1) Ru = true :=
        isKDNF_append_iff.mpr ⟨isKDNF_clauseToDNF_succ _, satDNF_isKDNF k n m (s' + 1) ℓ⟩
      have hr : Ru.length = 2 + T := by
        dsimp only [Ru, clauseToDNF]
        rw [List.length_append, List.length_map, List.length_cons, List.length_cons,
          List.length_nil, satDNF_length]
      obtain ⟨B₁, hB₁_m, hRu_mem, hB₁_l⟩ :=
        replaceSatTerms hk B_cur u (hmono _ (hprev u hu_lt)) Ru hkRu
          (fun tidx => Or.inr <| by
            let C := [aLit k n m (s' + 1) (varKind ℓ 1) false, aLit k n m (s' + 1) (varPrem1 ℓ u) false,
              aLit k n m (s' + 1) (varPresent u tidx) false] ++
              (subTermIdxs k n tidx).map (fun sidx => aLit k n m (s' + 1) (varPresent ℓ sidx) true)
            let pref := [aLit k n m (s' + 1) (varKind ℓ 1) false, aLit k n m (s' + 1) (varPrem1 ℓ u) false]
            let pairs := (subTermIdxs k n tidx).map fun sidx =>
              (aLit k n m (s' + 1) (varPresent ℓ sidx) true, termToBobLits k n m (s' + 1) (getTerm sidx))
            have hlen_sub : (subTermIdxs k n tidx).length ≤ T := by
              simp only [subTermIdxs, T]
              simpa [List.length_finRange] using List.length_filter_le
                (fun sidx => termSubBool (getTerm sidx) (getTerm tidx)) (List.finRange (numTerms k n))
            refine ⟨C, pref, pairs, mem_aliceCNF_op1_step hk ℓ u hu_lt tidx,
              by simp only [pairs, List.length_map]; exact hlen_sub, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro l hl
              rcases List.mem_append.mp hl with h1 | h2
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
                rcases h1 with rfl | rfl | rfl
                · exact Or.inr (Or.inl List.mem_cons_self)
                · exact Or.inr (Or.inl (List.mem_cons_of_mem _ List.mem_cons_self))
                · exact Or.inl rfl
              · obtain ⟨sidx, hsidx, rfl⟩ := List.mem_map.mp h2
                exact Or.inr (Or.inr ⟨_, List.mem_map.mpr ⟨sidx, hsidx, rfl⟩⟩)
            · intro qp hqp
              obtain ⟨sidx, hsidx, rfl⟩ := List.mem_map.mp hqp
              refine ⟨by rw [termToBobLits_length]; exact getTerm_length_le sidx, fun b hb => ?_⟩
              obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hb
              exact List.mem_map_of_mem (mem_subTermIdxs_iff.mp hsidx l₀ hl₀)
            · intro l hl
              simp only [pref, List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl <;> exact List.mem_append_left _ (by simp [clauseToDNF])
            · intro qp hqp
              obtain ⟨sidx, _, rfl⟩ := List.mem_map.mp hqp
              exact List.mem_append_right _ (List.mem_map.mpr ⟨sidx, List.mem_finRange _, rfl⟩)
            · have hcl : C.length ≤ 3 + T := by
                simp only [C, List.length_append, List.length_cons, List.length_nil, List.length_map]; omega
              exact axSize_le_reflM (by dsimp only [reflU, T] at hcl ⊢; omega)
            · simp only [pref, pairs, List.length_cons, List.length_nil, List.length_map, hr]
              exact reflM_mul_le (by dsimp only [reflU, T] at hlen_sub ⊢; omega))
          (by rw [hr]; exact reflM_mul_le (by dsimp only [reflU, T]; omega))
      refine ⟨B₁, hB₁_m, hRu_mem, ?_⟩
      dsimp only [T, U] at hB₁_l hT2 ⊢; omega)

private theorem deriveTransferSideOne {k n m s' : Nat} (hk : 1 ≤ k) (ℓ : Fin (s' + 1))
    (op : Fin 4)
    (varPrem : Fin (s' + 1) → Fin (s' + 1) → Fin (aliceVarCount k n m (s' + 1)))
    (varWit : Fin (s' + 1) → Fin (numTerms k n) → Fin (aliceVarCount k n m (s' + 1)))
    (u : Fin (s' + 1)) (hu_lt : u.val < ℓ.val) (tidx : Fin (numTerms k n))
    (B : BoundedResK (k + 1) (totalReflVars k n m (s' + 1)) (reflM k n m (s' + 1))
      (resKReflSplit k n m (s' + 1) hk).toCNF)
    (hu : satDNF k n m (s' + 1) u ∈ B.builder.derived)
    (h_tr : ∀ c ∈ transferClauses k n m (s' + 1) ℓ op varPrem varWit,
      c ∈ (resKReflSplit k n m (s' + 1) hk).toCNF) :
    ∃ B' : BoundedResK (k + 1) (totalReflVars k n m (s' + 1)) (reflM k n m (s' + 1))
        (resKReflSplit k n m (s' + 1) hk).toCNF,
      (∀ x ∈ B.builder.derived, x ∈ B'.builder.derived) ∧
      (termToBobLits k n m (s' + 1) (getTerm tidx) ::
        (clauseToDNF [aLit k n m (s' + 1) (varKind ℓ op) false,
          aLit k n m (s' + 1) (varPrem ℓ u) false,
          aLit k n m (s' + 1) (varWit ℓ tidx) false] ++
          satDNF k n m (s' + 1) ℓ)) ∈ B'.builder.derived ∧
      B'.builder.steps.length ≤ B.builder.steps.length + 10 * (reflU k n m (s' + 1)) ^ 2 := by
  let N := totalReflVars k n m (s' + 1)
  let T := numTerms k n
  let Rtr : ResKDNF N :=
    termToBobLits k n m (s' + 1) (getTerm tidx) ::
      (clauseToDNF [aLit k n m (s' + 1) (varKind ℓ op) false,
        aLit k n m (s' + 1) (varPrem ℓ u) false,
        aLit k n m (s' + 1) (varWit ℓ tidx) false] ++ satDNF k n m (s' + 1) ℓ)
  have hkRtr : isKDNF (k + 1) Rtr = true := by
    rw [isKDNF_eq_true_iff]; intro t ht
    rcases List.mem_cons.mp ht with rfl | htRest
    · rw [termToBobLits_length]; exact Nat.le_trans (getTerm_length_le tidx) (Nat.le_succ _)
    · rcases List.mem_append.mp htRest with htP | htS
      · exact isKDNF_eq_true_iff.mp (isKDNF_clauseToDNF_succ _) t htP
      · exact isKDNF_eq_true_iff.mp (satDNF_isKDNF k n m (s' + 1) ℓ) t htS
  have hRtr_len : Rtr.length = 4 + T := by
    dsimp only [Rtr, clauseToDNF]
    rw [List.length_cons, List.length_append, List.length_map, List.length_cons,
      List.length_cons, List.length_cons, List.length_nil, satDNF_length]
    dsimp only [T]; omega
  obtain ⟨B₁, hB₁_m, hRtr_mem, hB₁_l⟩ :=
    replaceSatTerms hk B u hu Rtr hkRtr
      (fun sidx => by
        by_cases heq : sidx = tidx
        · subst heq; exact Or.inl ⟨termToBobLits k n m (s' + 1) (getTerm sidx), List.mem_cons_self,
            fun b hb => List.mem_cons_of_mem _ hb⟩
        · refine Or.inr ?_
          let C := [aLit k n m (s' + 1) (varKind ℓ op) false, aLit k n m (s' + 1) (varPrem ℓ u) false,
            aLit k n m (s' + 1) (varWit ℓ tidx) false, aLit k n m (s' + 1) (varPresent u sidx) false,
            aLit k n m (s' + 1) (varPresent ℓ sidx) true]
          have hC_tr : C ∈ transferClauses k n m (s' + 1) ℓ op varPrem varWit := by
            unfold transferClauses; rw [List.mem_flatMap]
            exact ⟨u, mem_prevLines_iff.mpr hu_lt, List.mem_flatMap.mpr
              ⟨tidx, List.mem_finRange _, List.mem_map_of_mem (List.mem_filter.mpr
                ⟨List.mem_finRange sidx, decide_eq_true heq⟩)⟩⟩
          let pref := [aLit k n m (s' + 1) (varKind ℓ op) false,
            aLit k n m (s' + 1) (varPrem ℓ u) false, aLit k n m (s' + 1) (varWit ℓ tidx) false]
          let pairs := [(aLit k n m (s' + 1) (varPresent ℓ sidx) true,
            termToBobLits k n m (s' + 1) (getTerm sidx))]
          refine ⟨C, pref, pairs, h_tr C hC_tr, by simp [pairs, one_le_numTerms], ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro l hl
            simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl | rfl | rfl
            · exact Or.inr (Or.inl List.mem_cons_self)
            · exact Or.inr (Or.inl (List.mem_cons_of_mem _ List.mem_cons_self))
            · exact Or.inr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨_, List.mem_cons_self⟩)
          · intro qp hqp; rw [List.mem_singleton] at hqp; subst hqp
            exact ⟨by rw [termToBobLits_length]; exact getTerm_length_le sidx, fun _ h => h⟩
          · intro l hl
            simp only [pref, List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl <;>
              exact List.mem_cons_of_mem _ (List.mem_append_left _ (by simp [clauseToDNF]))
          · intro qp hqp; rw [List.mem_singleton] at hqp; subst hqp
            exact List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_map.mpr ⟨sidx, List.mem_finRange _, rfl⟩))
          · exact axSize_le_reflM (by have : C.length = 5 := rfl; dsimp only [reflU]; omega)
          · simp only [pref, pairs, List.length_cons, List.length_nil, List.length_singleton, hRtr_len]
            exact reflM_mul_le (by dsimp only [reflU, T]; omega))
      (by rw [hRtr_len]; exact reflM_mul_le (by dsimp only [reflU, T]; omega))
  refine ⟨B₁, hB₁_m, hRtr_mem, ?_⟩
  have hT_U : T ≤ reflU k n m (s' + 1) := by dsimp only [reflU, T]; omega
  have h1_U : 1 ≤ reflU k n m (s' + 1) := by dsimp only [reflU]; omega
  have : reflU k n m (s' + 1) ≤ (reflU k n m (s' + 1)) ^ 2 := Nat.le_self_pow (by omega : 2 ≠ 0) _
  have : T ^ 2 ≤ (reflU k n m (s' + 1)) ^ 2 := Nat.pow_le_pow_left hT_U 2
  nlinarith

private theorem deriveOp2 {k n m s' : Nat} (hk : 1 ≤ k) (ℓ : Fin (s' + 1))
    (B : BoundedResK (k + 1) (totalReflVars k n m (s' + 1)) (reflM k n m (s' + 1))
      (resKReflSplit k n m (s' + 1) hk).toCNF)
    (hprev : ∀ u : Fin (s' + 1), u.val < ℓ.val →
      satDNF k n m (s' + 1) u ∈ B.builder.derived) :
    ∃ B' : BoundedResK (k + 1) (totalReflVars k n m (s' + 1)) (reflM k n m (s' + 1))
        (resKReflSplit k n m (s' + 1) hk).toCNF,
      (∀ x ∈ B.builder.derived, x ∈ B'.builder.derived) ∧
      (clauseToDNF [aLit k n m (s' + 1) (varKind ℓ 2) false] ++
        satDNF k n m (s' + 1) ℓ) ∈ B'.builder.derived ∧
      B'.builder.steps.length ≤ B.builder.steps.length + 38 * (reflU k n m (s' + 1)) ^ 6 := by
  let N := totalReflVars k n m (s' + 1)
  let U := reflU k n m (s' + 1)
  have h1_U : 1 ≤ U := by dsimp only [U, reflU]; omega
  refine collectPrev hk B varPrem1 [aLit k n m (s' + 1) (varKind ℓ 2) false] (by simp) ℓ
    (aLit k n m (s' + 1) (varKind ℓ 2) false) List.mem_cons_self
    (mem_aliceCNF_op2_sels hk ℓ (by simp)) 35 5 fun u₁ hu₁ B₁ hmono₁ => ?_
  have hu₁_lt : u₁.val < ℓ.val := mem_prevLines_iff.mp hu₁
  let p1 := [aLit k n m (s' + 1) (varPrem1 ℓ u₁) false, aLit k n m (s' + 1) (varKind ℓ 2) false]
  refine collectPrev hk B₁ varPrem2 p1 (by simp [p1]) ℓ
    (aLit k n m (s' + 1) (varKind ℓ 2) false) (by simp [p1])
    (mem_aliceCNF_op2_sels hk ℓ (by simp)) 32 4 fun u₂ hu₂ B₂ hmono₂ => ?_
  have hu₂_lt : u₂.val < ℓ.val := mem_prevLines_iff.mp hu₂
  let p2 := aLit k n m (s' + 1) (varPrem2 ℓ u₂) false :: p1
  refine collectTerms hk B₂ varW1 p2 (by simp [p2, p1]) ℓ
    (aLit k n m (s' + 1) (varKind ℓ 2) false) (by simp [p2, p1])
    (mem_aliceCNF_op2_sels hk ℓ (by simp)) 29 3 fun tidx₁ _ B₃ hmono₃ => ?_
  obtain ⟨B_g1, hBg1_m, hG1_mem, hBg1_l⟩ :=
    deriveTransferSideOne hk ℓ 2 varPrem1 varW1 u₁ hu₁_lt tidx₁ B₃
      (hmono₃ _ (hmono₂ _ (hmono₁ _ (hprev u₁ hu₁_lt)))) (fun _ hc => mem_aliceCNF_op2_transfer1 hk ℓ hc)
  let p3 := aLit k n m (s' + 1) (varW1 ℓ tidx₁) false :: p2
  have hstep2 : ∀ tidx₂ ∈ List.finRange (numTerms k n),
      ∀ (B₄ : BoundedResK (k + 1) N (reflM k n m (s' + 1)) (resKReflSplit k n m (s' + 1) hk).toCNF),
      (∀ z ∈ B_g1.builder.derived, z ∈ B₄.builder.derived) →
      ∃ B' : BoundedResK (k + 1) N (reflM k n m (s' + 1)) (resKReflSplit k n m (s' + 1) hk).toCNF,
        (∀ z ∈ B₄.builder.derived, z ∈ B'.builder.derived) ∧
        (clauseToDNF (aLit k n m (s' + 1) (varW2 ℓ tidx₂) false :: p3) ++
          satDNF k n m (s' + 1) ℓ) ∈ B'.builder.derived ∧
        B'.builder.steps.length ≤ B₄.builder.steps.length + 16 * U ^ 2 := by
    intro tidx₂ _ B₄ hmono₄
    obtain ⟨B_g2, hBg2_m, hG2_mem, hBg2_l⟩ :=
      deriveTransferSideOne hk ℓ 2 varPrem2 varW2 u₂ hu₂_lt tidx₂ B₄
        (hmono₄ _ (hBg1_m _ (hmono₃ _ (hmono₂ _ (hmono₁ _ (hprev u₂ hu₂_lt))))))
        (fun _ hc => mem_aliceCNF_op2_transfer2 hk ℓ hc)
    let p4 := aLit k n m (s' + 1) (varW2 ℓ tidx₂) false :: p3
    obtain ⟨B_out, hBout_m, hRout, hBout_l⟩ :=
      collectTerms hk B_g2 varWOut p4 (by simp [p4, p3, p2, p1]) ℓ
        (aLit k n m (s' + 1) (varKind ℓ 2) false) (by simp [p4, p3, p2, p1])
        (mem_aliceCNF_op2_sels hk ℓ (by simp)) 3 0 fun tidx _ B₅ hmono₅ => by
          let H := clauseToDNF (aLit k n m (s' + 1) (varWOut ℓ tidx) false :: p4) ++
            satDNF k n m (s' + 1) ℓ
          have hkH : isKDNF (k + 1) H = true :=
            isKDNF_append_iff.mpr ⟨isKDNF_clauseToDNF_succ _, satDNF_isKDNF k n m (s' + 1) ℓ⟩
          have hH_sz : dnfSize H ≤ reflM k n m (s' + 1) := dnfSize_le_reflM hkH (by
            simp only [H, p4, p3, p2, p1, clauseToDNF, List.length_append, List.length_map,
              List.length_cons, List.length_nil, satDNF_length]; dsimp only [reflU]; omega)
          by_cases hsub : ∀ l ∈ getTerm tidx, l ∈ getTerm tidx₁ ∨ l ∈ getTerm tidx₂
          · let R₁₂ : ResKDNF N :=
              termToBobLits k n m (s' + 1) (getTerm tidx) :: (clauseToDNF p4 ++ satDNF k n m (s' + 1) ℓ)
            have hkR12 : isKDNF (k + 1) R₁₂ = true := isKDNF_eq_true_iff.mpr fun t ht => by
              rcases List.mem_cons.mp ht with rfl | htR
              · rw [termToBobLits_length]; exact Nat.le_trans (getTerm_length_le tidx) (Nat.le_succ _)
              · exact isKDNF_eq_true_iff.mp (isKDNF_append_iff.mpr
                  ⟨isKDNF_clauseToDNF_succ _, satDNF_isKDNF k n m (s' + 1) ℓ⟩) t htR
            have hR12_sz : dnfSize R₁₂ ≤ reflM k n m (s' + 1) := dnfSize_le_reflM hkR12 (by
              simp only [R₁₂, p4, p3, p2, p1, clauseToDNF, List.length_append, List.length_map,
                List.length_cons, List.length_nil, satDNF_length]; dsimp only [reflU]; omega)
            obtain ⟨Bₐ, hBa_m, hR12_mem, hBa_l⟩ := deriveAnd B₅ _ _ R₁₂
              (termToBobLits k n m (s' + 1) (getTerm tidx₁))
              (termToBobLits k n m (s' + 1) (getTerm tidx₂))
              (termToBobLits k n m (s' + 1) (getTerm tidx))
              (hmono₅ _ (hBg2_m _ (hmono₄ _ hG1_mem))) (hmono₅ _ hG2_mem) hkR12
              List.mem_cons_self List.mem_cons_self List.mem_cons_self
              (fun b hb => by
                obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hb
                rcases hsub l hl with h1 | h2 <;> [exact Or.inl (List.mem_map_of_mem h1);
                  exact Or.inr (List.mem_map_of_mem h2)])
              (fun s hs => by
                rcases List.mem_cons.mp hs with rfl | hsRest
                · exact Or.inl rfl
                · rcases List.mem_append.mp hsRest with hsP | hsS
                  · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_left _
                      (by simp only [clauseToDNF, List.map_cons, List.map_nil, List.mem_cons,
                          List.not_mem_nil, or_false] at hsP
                          rcases hsP with rfl | rfl | rfl <;> simp [p4, p3, p2, p1, clauseToDNF])))
                  · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_right _ hsS)))
              (fun s hs => by
                rcases List.mem_cons.mp hs with rfl | hsRest
                · exact Or.inl rfl
                · rcases List.mem_append.mp hsRest with hsP | hsS
                  · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_left _
                      (by simp only [clauseToDNF, List.map_cons, List.map_nil, List.mem_cons,
                          List.not_mem_nil, or_false] at hsP
                          rcases hsP with rfl | rfl | rfl <;> simp [p4, p3, p2, p1, clauseToDNF])))
                  · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_right _ hsS))) hR12_sz
            let C_wp : Clause N := [aLit k n m (s' + 1) (varKind ℓ 2) false,
              aLit k n m (s' + 1) (varWOut ℓ tidx) false, aLit k n m (s' + 1) (varPresent ℓ tidx) true]
            obtain ⟨B_b, hBb_m, hCwp_mem, hBb_l⟩ := deriveAx Bₐ (by omega : 1 ≤ k + 1) C_wp
              (mem_aliceCNF_op2_wOutPres hk ℓ tidx)
              (axSize_le_reflM (by have : C_wp.length = 3 := rfl; dsimp only [reflU]; omega))
            obtain ⟨B_c, hBc_m, hH_mem, hBc_l⟩ := deriveAnd B_b (clauseToDNF C_wp) R₁₂ H
              [aLit k n m (s' + 1) (varPresent ℓ tidx) true]
              (termToBobLits k n m (s' + 1) (getTerm tidx)) (satTerm k n m (s' + 1) ℓ tidx)
              hCwp_mem (hBb_m _ hR12_mem) hkH (by simp [C_wp, clauseToDNF]) List.mem_cons_self
              (List.mem_append_right _ (List.mem_map.mpr ⟨tidx, List.mem_finRange _, rfl⟩))
              (fun b hb => by
                dsimp only [satTerm] at hb
                rcases List.mem_cons.mp hb with rfl | hb2
                · exact Or.inl List.mem_cons_self
                · exact Or.inr hb2)
              (fun s hs => by
                dsimp only [C_wp, clauseToDNF] at hs
                simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
                rcases hs with rfl | rfl | rfl
                · exact Or.inr (List.mem_append_left _ (by simp [p4, p3, p2, p1, clauseToDNF]))
                · exact Or.inr (List.mem_append_left _ (List.mem_map_of_mem List.mem_cons_self))
                · exact Or.inl rfl)
              (fun s hs => by
                rcases List.mem_cons.mp hs with rfl | hsR
                · exact Or.inl rfl
                · rcases List.mem_append.mp hsR with hsP | hsS
                  · exact Or.inr (List.mem_append_left _ (by
                      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hsP
                      exact List.mem_map_of_mem (List.mem_cons_of_mem _ hl)))
                  · exact Or.inr (List.mem_append_right _ hsS)) hH_sz
            exact ⟨B_c, fun z hz => hBc_m _ (hBb_m _ (hBa_m _ hz)), hH_mem,
              by simp only [Nat.pow_zero, Nat.mul_one]; omega⟩
          · let C_m : Clause N :=
              [ aLit k n m (s' + 1) (varKind ℓ 2) false, aLit k n m (s' + 1) (varW1 ℓ tidx₁) false
              , aLit k n m (s' + 1) (varW2 ℓ tidx₂) false, aLit k n m (s' + 1) (varWOut ℓ tidx) false ]
            obtain ⟨Bₐ, hBa_m, hCm_mem, hBa_l⟩ := deriveAx B₅ (by omega : 1 ≤ k + 1) C_m
              (mem_aliceCNF_op2_main hk ℓ tidx₁ tidx₂ tidx hsub)
              (axSize_le_reflM (by have : C_m.length = 4 := rfl; dsimp only [reflU]; omega))
            obtain ⟨B_b, hBb_m, hH_mem, hBb_l⟩ := deriveWeak Bₐ (clauseToDNF C_m) H hCm_mem hkH
              (fun s hs => by
                dsimp only [C_m, clauseToDNF] at hs
                simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
                rcases hs with rfl | rfl | rfl | rfl <;>
                  exact ⟨_, List.mem_append_left _ (by simp [p4, p3, p2, p1, clauseToDNF]), fun _ h => h⟩) hH_sz
            exact ⟨B_b, fun z hz => hBb_m _ (hBa_m _ hz), hH_mem,
              by simp only [Nat.pow_zero, Nat.mul_one]; omega⟩
    have hU12 : U ^ 1 ≤ U ^ 2 := Nat.pow_le_pow_right h1_U (by omega)
    dsimp only [U] at hU12 ⊢
    rw [Nat.zero_add] at hBout_l
    exact ⟨B_out, fun z hz => hBout_m _ (hBg2_m _ hz), hRout,
      by simp only [Nat.pow_one] at hBout_l hU12; omega⟩
  obtain ⟨B_w2, hBw2_m, hRw2, hBw2_l⟩ :=
    collectTerms hk B_g1 varW2 p3 (by simp [p3, p2, p1]) ℓ
      (aLit k n m (s' + 1) (varKind ℓ 2) false) (by simp [p3, p2, p1])
      (mem_aliceCNF_op2_sels hk ℓ (by simp)) 16 2 hstep2
  have hU2 : U ^ 2 ≤ U ^ 3 := Nat.pow_le_pow_right h1_U (by omega)
  have hU23 : U ^ (2 + 1) = U ^ 3 := rfl
  dsimp only [U] at hU2 hU23 ⊢; rw [hU23] at hBw2_l
  exact ⟨B_w2, fun z hz => hBw2_m _ (hBg1_m _ hz), hRw2, by omega⟩

private theorem deriveOp3 {k n m s' : Nat} (hk : 1 ≤ k) (ℓ : Fin (s' + 1))
    (B : BoundedResK (k + 1) (totalReflVars k n m (s' + 1)) (reflM k n m (s' + 1))
      (resKReflSplit k n m (s' + 1) hk).toCNF)
    (hprev : ∀ u : Fin (s' + 1), u.val < ℓ.val →
      satDNF k n m (s' + 1) u ∈ B.builder.derived) :
    ∃ B' : BoundedResK (k + 1) (totalReflVars k n m (s' + 1)) (reflM k n m (s' + 1))
        (resKReflSplit k n m (s' + 1) hk).toCNF,
      (∀ x ∈ B.builder.derived, x ∈ B'.builder.derived) ∧
      (clauseToDNF [aLit k n m (s' + 1) (varKind ℓ 3) false] ++
        satDNF k n m (s' + 1) ℓ) ∈ B'.builder.derived ∧
      B'.builder.steps.length ≤ B.builder.steps.length + 31 * (reflU k n m (s' + 1)) ^ 5 := by
  let N := totalReflVars k n m (s' + 1)
  let T := numTerms k n
  let U := reflU k n m (s' + 1)
  have hT_U : T ≤ U := by dsimp only [U, reflU, T]; omega
  refine collectPrev hk B varPrem1 [aLit k n m (s' + 1) (varKind ℓ 3) false] (by simp) ℓ
    (aLit k n m (s' + 1) (varKind ℓ 3) false) List.mem_cons_self
    (mem_aliceCNF_op3_sels hk ℓ (by simp)) 28 4 fun u₁ hu₁ B₁ hmono₁ => ?_
  have hu₁_lt : u₁.val < ℓ.val := mem_prevLines_iff.mp hu₁
  let p1 := [aLit k n m (s' + 1) (varPrem1 ℓ u₁) false, aLit k n m (s' + 1) (varKind ℓ 3) false]
  refine collectPrev hk B₁ varPrem2 p1 (by simp [p1]) ℓ
    (aLit k n m (s' + 1) (varKind ℓ 3) false) (by simp [p1])
    (mem_aliceCNF_op3_sels hk ℓ (by simp)) 25 3 fun u₂ hu₂ B₂ hmono₂ => ?_
  have hu₂_lt : u₂.val < ℓ.val := mem_prevLines_iff.mp hu₂
  let p2 := aLit k n m (s' + 1) (varPrem2 ℓ u₂) false :: p1
  refine collectTerms hk B₂ varW1 p2 (by simp [p2, p1]) ℓ
    (aLit k n m (s' + 1) (varKind ℓ 3) false) (by simp [p2, p1])
    (mem_aliceCNF_op3_sels hk ℓ (by simp)) 22 2 fun tidx _ B₃ hmono₃ => ?_
  obtain ⟨B_g1, hBg1_m, hG1_mem, hBg1_l⟩ :=
    deriveTransferSideOne hk ℓ 3 varPrem1 varW1 u₁ hu₁_lt tidx B₃
      (hmono₃ _ (hmono₂ _ (hmono₁ _ (hprev u₁ hu₁_lt)))) (fun _ hc => mem_aliceCNF_op3_transfer1 hk ℓ hc)
  let R_w1 := clauseToDNF (aLit k n m (s' + 1) (varW1 ℓ tidx) false :: p2) ++ satDNF k n m (s' + 1) ℓ
  have hk_Rw1 : isKDNF (k + 1) R_w1 = true :=
    isKDNF_append_iff.mpr ⟨isKDNF_clauseToDNF_succ _, satDNF_isKDNF k n m (s' + 1) ℓ⟩
  let G₁' : ResKDNF N := termToBobLits k n m (s' + 1) (getTerm tidx) :: R_w1
  have hk_G1' : isKDNF (k + 1) G₁' = true := isKDNF_eq_true_iff.mpr fun t ht => by
    rcases List.mem_cons.mp ht with rfl | htR
    · rw [termToBobLits_length]; exact Nat.le_trans (getTerm_length_le tidx) (Nat.le_succ _)
    · exact isKDNF_eq_true_iff.mp hk_Rw1 t htR
  have hG1'_sz : dnfSize G₁' ≤ reflM k n m (s' + 1) := dnfSize_le_reflM hk_G1' (by
    simp only [G₁', R_w1, p2, p1, clauseToDNF, List.length_cons, List.length_append, List.length_map,
      List.length_nil, satDNF_length]; dsimp only [reflU]; omega)
  obtain ⟨B_wk, hBwk_m, hG1'_mem, hBwk_l⟩ :=
    deriveWeak B_g1 _ G₁' hG1_mem hk_G1' (fun s hs => by
      rcases List.mem_cons.mp hs with rfl | hsRest
      · exact ⟨_, List.mem_cons_self, fun _ h => h⟩
      · rcases List.mem_append.mp hsRest with hsP | hsS
        · simp only [clauseToDNF, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hsP
          rcases hsP with rfl | rfl | rfl <;>
            exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (by simp [p2, p1, clauseToDNF])), fun _ h => h⟩
        · exact ⟨s, List.mem_cons_of_mem _ (List.mem_append_right _ hsS), fun _ h => h⟩) hG1'_sz
  let negLits : ResKDNF N := (getTerm tidx).map (fun l => [negLit (bLit k n m (s' + 1) l.var l.sign)])
  let targetCut : ResKDNF N := negLits ++ R_w1
  have hk_cut : isKDNF (k + 1) targetCut = true :=
    isKDNF_append_iff.mpr ⟨isKDNF_eq_true_iff.mpr fun t ht => by
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp ht; simp, hk_Rw1⟩
  have hcut_len : targetCut.length ≤ k + 4 + T := by
    have hgt : (getTerm tidx).length ≤ k := getTerm_length_le tidx
    dsimp only [targetCut, negLits, R_w1, p2, p1, clauseToDNF]
    rw [List.length_append, List.length_map, List.length_append, List.length_map, List.length_cons,
      List.length_cons, List.length_cons, List.length_cons, List.length_nil, satDNF_length]
    dsimp only [T]; omega
  obtain ⟨B_rep, hBrep_m, hCut_mem, hBrep_l⟩ :=
    replaceSatTerms hk B_wk u₂ (hBwk_m _ (hBg1_m _ (hmono₃ _ (hmono₂ _ (hmono₁ _ (hprev u₂ hu₂_lt))))))
      targetCut hk_cut
      (fun sidx => by
        by_cases hcut : ∃ l ∈ getTerm tidx, getTerm sidx = [negLit l]
        · obtain ⟨l, hl, hsidx⟩ := hcut
          refine Or.inl ⟨[negLit (bLit k n m (s' + 1) l.var l.sign)],
            List.mem_append_left _ (List.mem_map_of_mem hl), fun b hb => ?_⟩
          rw [List.mem_singleton] at hb; subst hb
          refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨negLit l, ?_, rfl⟩)
          rw [hsidx]; exact List.mem_cons_self
        · refine Or.inr ?_
          let C := [aLit k n m (s' + 1) (varKind ℓ 3) false, aLit k n m (s' + 1) (varPrem2 ℓ u₂) false,
            aLit k n m (s' + 1) (varW1 ℓ tidx) false, aLit k n m (s' + 1) (varPresent u₂ sidx) false,
            aLit k n m (s' + 1) (varPresent ℓ sidx) true]
          let pref := [aLit k n m (s' + 1) (varKind ℓ 3) false,
            aLit k n m (s' + 1) (varPrem2 ℓ u₂) false, aLit k n m (s' + 1) (varW1 ℓ tidx) false]
          let pairs := [(aLit k n m (s' + 1) (varPresent ℓ sidx) true,
            termToBobLits k n m (s' + 1) (getTerm sidx))]
          refine ⟨C, pref, pairs, mem_aliceCNF_op3_main hk ℓ u₂ hu₂_lt tidx sidx hcut,
            by simp [pairs, one_le_numTerms], ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro l hl
            simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl | rfl | rfl
            · exact Or.inr (Or.inl List.mem_cons_self)
            · exact Or.inr (Or.inl (List.mem_cons_of_mem _ List.mem_cons_self))
            · exact Or.inr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨_, List.mem_cons_self⟩)
          · intro qp hqp; rw [List.mem_singleton] at hqp; subst hqp
            exact ⟨by rw [termToBobLits_length]; exact getTerm_length_le sidx, fun _ h => h⟩
          · intro l hl
            simp only [pref, List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl <;>
              exact List.mem_append_right _ (List.mem_append_left _ (by simp [p2, p1, clauseToDNF]))
          · intro qp hqp; rw [List.mem_singleton] at hqp; subst hqp
            exact List.mem_append_right _ (List.mem_append_right _
              (List.mem_map.mpr ⟨sidx, List.mem_finRange _, rfl⟩))
          · exact axSize_le_reflM (by have : C.length = 5 := rfl; dsimp only [reflU]; omega)
          · simp only [pref, pairs, List.length_cons, List.length_nil, List.length_singleton]
            exact reflM_mul_le (by dsimp only [reflU, T] at hcut_len ⊢; omega))
      (reflM_mul_le (by dsimp only [reflU, T] at hcut_len ⊢; omega))
  have hRw1_sz : dnfSize R_w1 ≤ reflM k n m (s' + 1) := dnfSize_le_reflM hk_Rw1 (by
    simp only [R_w1, p2, p1, clauseToDNF, List.length_append, List.length_map, List.length_cons,
      List.length_nil, satDNF_length]; dsimp only [reflU]; omega)
  obtain ⟨B_fin, hBfin_m, hRw1_mem, hBfin_l⟩ :=
    deriveCut B_rep G₁' targetCut R_w1 (termToBobLits k n m (s' + 1) (getTerm tidx))
      (hBrep_m _ hG1'_mem) hCut_mem hk_Rw1
      (by rw [termToBobLits_length]; exact Nat.le_trans (getTerm_length_le tidx) (Nat.le_succ _))
      (fun s hs => List.mem_cons.mp hs)
      (fun s hs => by
        rcases List.mem_append.mp hs with hsN | hsR
        · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hsN
          exact Or.inl ⟨bLit k n m (s' + 1) l.var l.sign, List.mem_map_of_mem hl, rfl⟩
        · exact Or.inr hsR)
      hRw1_sz
  refine ⟨B_fin, fun z hz => hBfin_m _ (hBrep_m _ (hBwk_m _ (hBg1_m _ hz))), hRw1_mem, ?_⟩
  have h1_U : 1 ≤ U := by dsimp only [U, reflU]; omega
  have hU1 : 1 ≤ U ^ 2 := Nat.one_le_pow 2 U h1_U
  have hU2 : U ≤ U ^ 2 := Nat.le_self_pow (by omega : 2 ≠ 0) U
  have hT2 : T ^ 2 ≤ U ^ 2 := Nat.pow_le_pow_left hT_U 2
  dsimp only [U, T] at h1_U hU1 hU2 hT_U hT2 ⊢
  nlinarith

private theorem deriveLine {k n m s' : Nat} (hk : 1 ≤ k) (ℓ : Fin (s' + 1))
    (B : BoundedResK (k + 1) (totalReflVars k n m (s' + 1)) (reflM k n m (s' + 1))
      (resKReflSplit k n m (s' + 1) hk).toCNF)
    (hprev : ∀ u : Fin (s' + 1), u.val < ℓ.val →
      satDNF k n m (s' + 1) u ∈ B.builder.derived) :
    ∃ B' : BoundedResK (k + 1) (totalReflVars k n m (s' + 1)) (reflM k n m (s' + 1))
        (resKReflSplit k n m (s' + 1) hk).toCNF,
      (∀ x ∈ B.builder.derived, x ∈ B'.builder.derived) ∧
      satDNF k n m (s' + 1) ℓ ∈ B'.builder.derived ∧
      B'.builder.steps.length ≤ B.builder.steps.length + 105 * (reflU k n m (s' + 1)) ^ 6 := by
  let U := reflU k n m (s' + 1)
  have h1_U : 1 ≤ U := by dsimp only [U, reflU]; omega
  obtain ⟨B₀, hB₀_m, hR0, hB₀_l⟩ := deriveOp0 hk ℓ B
  obtain ⟨B₁, hB₁_m, hR1, hB₁_l⟩ :=
    deriveOp1 hk ℓ B₀ (fun u hu => hB₀_m _ (hprev u hu))
  obtain ⟨B₂, hB₂_m, hR2, hB₂_l⟩ :=
    deriveOp2 hk ℓ B₁ (fun u hu => hB₁_m _ (hB₀_m _ (hprev u hu)))
  obtain ⟨B₃, hB₃_m, hR3, hB₃_l⟩ :=
    deriveOp3 hk ℓ B₂ (fun u hu => hB₂_m _ (hB₁_m _ (hB₀_m _ (hprev u hu))))
  let C_sel : Clause (totalReflVars k n m (s' + 1)) :=
    [ aLit k n m (s' + 1) (varKind ℓ 0) true, aLit k n m (s' + 1) (varKind ℓ 1) true
    , aLit k n m (s' + 1) (varKind ℓ 2) true, aLit k n m (s' + 1) (varKind ℓ 3) true ]
  obtain ⟨B₄, hB₄_m, hSel, hB₄_l⟩ :=
    deriveAx B₃ (by omega : 1 ≤ k + 1) C_sel (mem_aliceCNF_ruleSel hk ℓ)
      (axSize_le_reflM (by have : C_sel.length = 4 := rfl; dsimp only [reflU]; omega))
  let H (op : Fin 4) :=
    clauseToDNF [aLit k n m (s' + 1) (varKind ℓ op) false] ++ satDNF k n m (s' + 1) ℓ
  obtain ⟨B₅, hB₅_m, hSat, hB₅_l⟩ := cutFold hk B₄ (clauseToDNF C_sel) hSel (List.finRange 4)
    (fun op => aLit k n m (s' + 1) (varKind ℓ op) true) (satDNF k n m (s' + 1) ℓ)
    (satDNF_isKDNF k n m (s' + 1) ℓ) H
    (fun op _ => by
      fin_cases op <;> [exact hB₄_m _ (hB₃_m _ (hB₂_m _ (hB₁_m _ hR0)));
        exact hB₄_m _ (hB₃_m _ (hB₂_m _ hR1)); exact hB₄_m _ (hB₃_m _ hR2); exact hB₄_m _ hR3])
    (fun op _ s hs => by
      dsimp only [H, clauseToDNF] at hs
      rcases List.mem_append.mp hs with hs1 | hs2
      · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs1
        subst hs1; exact Or.inl rfl
      · exact Or.inr hs2)
    (fun s hs => by
      dsimp only [C_sel, clauseToDNF] at hs; obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> exact Or.inl ⟨_, List.mem_finRange _, rfl⟩)
    (reflM_mul_le (by rw [List.length_finRange, satDNF_length]; dsimp only [reflU]; omega))
  refine ⟨B₅, fun z hz => hB₅_m _ (hB₄_m _ (hB₃_m _ (hB₂_m _ (hB₁_m _ (hB₀_m _ hz))))), hSat, ?_⟩
  have hU2 : U ^ 2 ≤ U ^ 6 := Nat.pow_le_pow_right h1_U (by omega)
  have hU3 : U ^ 3 ≤ U ^ 6 := Nat.pow_le_pow_right h1_U (by omega)
  have hU5 : U ^ 5 ≤ U ^ 6 := Nat.pow_le_pow_right h1_U (by omega)
  have h1_6 : 1 ≤ U ^ 6 := Nat.one_le_pow 6 U h1_U
  rw [List.length_finRange] at hB₅_l; dsimp only [U] at *; omega

private theorem mem_aliceCNF_final {k n m s' : Nat} (hk : 1 ≤ k) (tidx : Fin (numTerms k n)) :
    [aLit k n m (s' + 1) (varPresent ⟨s', Nat.lt_succ_self s'⟩ tidx) false] ∈
      (resKReflSplit k n m (s' + 1) hk).toCNF :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange tidx)))

private theorem mem_aliceCNF_zero {k n m : Nat} (hk : 1 ≤ k) :
    ([] : Clause (totalReflVars k n m 0)) ∈ (resKReflSplit k n m 0 hk).toCNF :=
  List.mem_append_left _ List.mem_cons_self

private theorem buildRefutation {k n m s' : Nat} (hk : 1 ≤ k) :
    ∃ π : (resKSystem (k + 1)).Proof (resKReflSplit k n m (s' + 1) hk).toCNF,
      (resKSystem (k + 1)).size π ≤
        110 * (reflU k n m (s' + 1)) ^ 7 * reflM k n m (s' + 1) := by
  let N := totalReflVars k n m (s' + 1)
  let cnf := (resKReflSplit k n m (s' + 1) hk).toCNF
  let T := numTerms k n
  let U := reflU k n m (s' + 1)
  let M := reflM k n m (s' + 1)
  have h1_U : 1 ≤ U := by dsimp only [U, reflU]; omega
  have hlines : ∀ p : Nat, p ≤ s' + 1 →
      ∃ B : BoundedResK (k + 1) N M cnf,
        (∀ u : Fin (s' + 1), u.val < p → satDNF k n m (s' + 1) u ∈ B.builder.derived) ∧
        B.builder.steps.length ≤ p * (105 * U ^ 6) := by
    intro p
    induction p with
    | zero =>
        intro _
        exact ⟨BoundedResK.empty (k + 1) N M cnf, fun _ hu => by omega,
          by simp [BoundedResK.empty, ResKBuilder.empty]⟩
    | succ q ih =>
        intro hq
        obtain ⟨B_q, hsat_q, hlen_q⟩ := ih (Nat.le_trans (Nat.le_succ _) hq)
        obtain ⟨B', hB'_m, hSat_ℓ, hB'_l⟩ := deriveLine hk ⟨q, hq⟩ B_q (fun u hu => hsat_q u hu)
        refine ⟨B', fun u hu => ?_, ?_⟩
        · by_cases heq : u.val = q
          · have huf : u = ⟨q, hq⟩ := Fin.ext heq; rw [huf]; exact hSat_ℓ
          · exact hB'_m _ (hsat_q u (by omega))
        · rw [Nat.succ_mul]; dsimp only [U] at *; omega
  obtain ⟨B_all, hsat_all, hlen_all⟩ := hlines (s' + 1) (Nat.le_refl _)
  let ℓ_last : Fin (s' + 1) := ⟨s', Nat.lt_succ_self s'⟩
  have hlast_sat : satDNF k n m (s' + 1) ℓ_last ∈ B_all.builder.derived :=
    hsat_all ℓ_last (Nat.lt_succ_self s')
  have hfinal_loop : ∀ (rem : List (Fin T)) (B_cur : BoundedResK (k + 1) N M cnf),
      rem.length ≤ T →
      rem.map (satTerm k n m (s' + 1) ℓ_last) ∈ B_cur.builder.derived →
      ∃ B' : BoundedResK (k + 1) N M cnf,
        ([] : ResKDNF N) ∈ B'.builder.derived ∧
        B'.builder.steps.length ≤ B_cur.builder.steps.length + rem.length * 3 := by
    intro rem
    induction rem with
    | nil => intro B_cur _ hmem; exact ⟨B_cur, by simpa using hmem, by simp⟩
    | cons tidx rest ih =>
        intro B_cur hlen hmem
        let F_wk : ResKDNF N :=
          [aLit k n m (s' + 1) (varPresent ℓ_last tidx) true] :: rest.map (satTerm k n m (s' + 1) ℓ_last)
        have hkFwk : isKDNF (k + 1) F_wk = true := isKDNF_eq_true_iff.mpr fun t ht => by
          rcases List.mem_cons.mp ht with rfl | htR
          · simp
          · obtain ⟨sidx, _, rfl⟩ := List.mem_map.mp htR; exact satTerm_length_le ℓ_last sidx
        have hFwk_sz : dnfSize F_wk ≤ M := dnfSize_le_reflM hkFwk (by
          have hfl : F_wk.length = rest.length + 1 := by simp [F_wk]
          simp only [List.length_cons] at hlen; rw [hfl]; dsimp only [reflU, T] at hlen ⊢; omega)
        obtain ⟨B₁, _, hFwk_mem, hB₁_l⟩ := deriveWeak B_cur _ F_wk hmem hkFwk (fun s hs => by
          simp only [List.map_cons] at hs
          rcases List.mem_cons.mp hs with rfl | hsR
          · exact ⟨_, List.mem_cons_self, fun _ h => by simp_all [satTerm]⟩
          · exact ⟨s, List.mem_cons_of_mem _ hsR, fun _ h => h⟩) hFwk_sz
        let C_neg : Clause N := [aLit k n m (s' + 1) (varPresent ℓ_last tidx) false]
        obtain ⟨B₂, hB₂_m, hCneg_mem, hB₂_l⟩ := deriveAx B₁ (by omega : 1 ≤ k + 1) C_neg
          (mem_aliceCNF_final hk tidx)
          (axSize_le_reflM (by have : C_neg.length = 1 := rfl; dsimp only [reflU]; omega))
        let F_rest : ResKDNF N := rest.map (satTerm k n m (s' + 1) ℓ_last)
        have hkFrest : isKDNF (k + 1) F_rest = true := isKDNF_eq_true_iff.mpr fun t ht => by
          obtain ⟨sidx, _, rfl⟩ := List.mem_map.mp ht; exact satTerm_length_le ℓ_last sidx
        have hFrest_sz : dnfSize F_rest ≤ M := dnfSize_le_reflM hkFrest (by
          have hfl : F_rest.length = rest.length := by simp [F_rest]
          simp only [List.length_cons] at hlen; rw [hfl]; dsimp only [reflU, T] at hlen ⊢; omega)
        obtain ⟨B₃, _, hFrest_mem, hB₃_l⟩ := deriveCut B₂ F_wk (clauseToDNF C_neg) F_rest
          [aLit k n m (s' + 1) (varPresent ℓ_last tidx) true] (hB₂_m _ hFwk_mem) hCneg_mem
          hkFrest (by simp) (fun s hs => List.mem_cons.mp hs)
          (fun s hs => by
            dsimp only [C_neg, clauseToDNF] at hs
            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
            subst hs; exact Or.inl ⟨aLit k n m (s' + 1) (varPresent ℓ_last tidx) true, List.mem_cons_self, rfl⟩)
          hFrest_sz
        have hlen' : rest.length ≤ T := by simp only [List.length_cons] at hlen; omega
        obtain ⟨B₄, hNil, hB₄_l⟩ := ih B₃ hlen' hFrest_mem
        refine ⟨B₄, hNil, ?_⟩
        rw [List.length_cons]; omega
  obtain ⟨B_nil, hNil_mem, hlen_nil⟩ := hfinal_loop (List.finRange T) B_all (by simp [T]) hlast_sat
  let lastStep : ResKStep N := .weaken (listPos B_nil.builder.derived []) []
  have hv_last : lastStep.isValid (k + 1) cnf B_nil.builder.derived = true := by
    dsimp only [lastStep, ResKStep.isValid]; rw [getElem?_listPos hNil_mem]; rfl
  let fin := B_nil.builder.push lastStep hv_last
  let π : (resKSystem (k + 1)).Proof cnf := fin.val.1.toProof
    (by rw [fin.property.1]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    (by simp only [fin.property.1, List.getLast_append_singleton]; rfl)
  refine ⟨π, ?_⟩
  have hsteps_bound : fin.val.1.steps.length ≤ 109 * U ^ 7 := by
    rw [List.length_finRange] at hlen_nil
    have hs_U : s' + 1 ≤ U := by dsimp only [U, reflU]; omega
    have hT_U : T ≤ U := by dsimp only [U, reflU, T]; omega
    have hmul_s : (s' + 1) * (105 * U ^ 6) ≤ U * (105 * U ^ 6) := Nat.mul_le_mul_right _ hs_U
    have hU16 : U * (105 * U ^ 6) = 105 * U ^ 7 := by ring
    have hU17 : U ≤ U ^ 7 := Nat.le_self_pow (by omega : 7 ≠ 0) U
    have h1_7 : 1 ≤ U ^ 7 := Nat.one_le_pow 7 U h1_U
    rw [fin.property.1, List.length_append, List.length_singleton]; omega
  have hall_bnd : ∀ s ∈ fin.val.1.steps, dnfSize s.dnf ≤ M := by
    intro s hs; rw [fin.property.1] at hs
    rcases List.mem_append.mp hs with h1 | h2
    · exact B_nil.bound s h1
    · rw [List.mem_singleton] at h2; subst h2; change dnfSize ([] : ResKDNF N) ≤ M
      have h1 : dnfSize ([] : ResKDNF N) = 1 := rfl
      have hm60 := reflM_ge_60 k n m (s' + 1); dsimp only [M] at *; omega
  have hsz := resKStepsSymbolSize_le_mul M fin.val.1.steps hall_bnd
  have hm_pos : 1 ≤ U ^ 7 * M := by
    have hm60 := reflM_ge_60 k n m (s' + 1)
    exact Nat.mul_pos (Nat.one_le_pow 7 U h1_U) (by dsimp only [M]; omega)
  calc (resKSystem (k + 1)).size π = resKStepsSymbolSize fin.val.1.steps + 1 := rfl
    _ ≤ fin.val.1.steps.length * M + 1 := Nat.succ_le_succ hsz
    _ ≤ 109 * U ^ 7 * M + U ^ 7 * M := Nat.add_le_add (Nat.mul_le_mul_right M hsteps_bound) hm_pos
    _ = 110 * reflU k n m (s' + 1) ^ 7 * reflM k n m (s' + 1) := by dsimp only [U, M]; ring

end ResKSuccRefutation

/-! ## Section 5: Polynomial-Size Reflection Theorems and Unsatisfiability -/

section ReflectionTheorems

/-- **Atserias–Bonet (*ICALP 2002* / *Information and Computation* 2004, Lemma 3.2):**
For every `k ≥ 1`, `Res(k + 1)` refutes the `Res(k)` reflection split CNF in size polynomial in
`n + m + s + 1`. -/
theorem resKSucc_proves_resK_reflection_poly (k : Nat) (hk : 1 ≤ k) :
    ProvesReflectionPoly (resKSystem (k + 1)) (resKReflectionSplit k hk) := by
  let c : Nat := 110 * (k + 2) * (2 * k + 37) * ((k + 1) * 2 ^ k + 1) ^ 8
  refine ⟨c, 8 * k, fun n m s => ?_⟩
  cases s with
  | zero =>
      let b0 := (ResKBuilder.empty (k + 1) (resKReflSplit k n m 0 hk).toCNF)
      let st : ResKStep (totalReflVars k n m 0) := .axiomClause []
      have hv : st.isValid (k + 1) (resKReflSplit k n m 0 hk).toCNF b0.derived = true := by
        dsimp only [st, ResKStep.isValid]
        rw [Bool.and_eq_true]
        exact ⟨decide_eq_true (by omega : 1 ≤ k + 1), decide_eq_true (mem_aliceCNF_zero hk)⟩
      let r := b0.push st hv
      let π : (resKSystem (k + 1)).Proof (resKReflSplit k n m 0 hk).toCNF :=
        r.val.1.toProof (by rw [r.property.1]; exact List.cons_ne_nil _ _)
          (by simp [r.property.1, b0, st, ResKStep.dnf, clauseToDNF])
      have hsz : resKStepsSymbolSize r.val.1.steps + 1 = 2 := by
        rw [r.property.1]
        simp [b0, ResKBuilder.empty, st, resKStepsSymbolSize, ResKStep.dnf, dnfSize, clauseToDNF]
      refine ⟨π, ?_⟩
      change resKStepsSymbolSize r.val.1.steps + 1 ≤ c * (n + m + 0 + 1) ^ (8 * k)
      rw [hsz]
      have h1 : 2 ≤ 110 * (k + 2) * (2 * k + 37) := by nlinarith
      have h2 : 1 ≤ ((k + 1) * 2 ^ k + 1) ^ 8 := Nat.one_le_pow _ _ (by omega)
      have hc2 : 2 ≤ c := by dsimp only [c]; nlinarith
      have hp1 : 1 ≤ (n + m + 0 + 1) ^ (8 * k) := Nat.one_le_pow _ _ (by omega)
      nlinarith
  | succ s' =>
      obtain ⟨π, hπ⟩ := buildRefutation (k := k) (n := n) (m := m) (s' := s') hk
      refine ⟨π, le_trans hπ ?_⟩
      let V := n + m + (s' + 1) + 1; let U := reflU k n m (s' + 1)
      have h1_U : 1 ≤ U := by dsimp only [U, reflU]; omega
      have hM_bound : reflM k n m (s' + 1) ≤ (k + 2) * (2 * k + 37) * U := by
        have h1 : 2 * k + 31 ≤ (2 * k + 31) * U := Nat.le_mul_of_pos_right _ h1_U
        have h2 : 6 * U + 2 * k + 31 ≤ (2 * k + 37) * U := by
          have : (2 * k + 37) * U = 6 * U + (2 * k + 31) * U := by ring
          omega
        have h4 := Nat.mul_le_mul_left (k + 2) h2
        have h5 : (k + 2) * (6 * U + 2 * k + 30) + 1 ≤ (k + 2) * (6 * U + 2 * k + 31) := by nlinarith
        dsimp only [reflM]; exact le_trans h5 (by simpa [U, Nat.mul_assoc] using h4)
      have hU_le : U ≤ ((k + 1) * 2 ^ k + 1) * V ^ k := by
        have hV_le : V ≤ V ^ k := Nat.le_self_pow (by omega : k ≠ 0) V
        have hpow : (2 * n + 1) ^ k ≤ 2 ^ k * V ^ k := by
          rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by dsimp only [V]; omega) k
        have hT' : numTerms k n ≤ (k + 1) * (2 ^ k * V ^ k) :=
          le_trans (allBoundedTerms_length_le k n) (Nat.mul_le_mul_left _ hpow)
        calc U = V + numTerms k n := by dsimp only [U, reflU, V]; omega
          _ ≤ V ^ k + (k + 1) * (2 ^ k * V ^ k) := Nat.add_le_add hV_le hT'
          _ = ((k + 1) * 2 ^ k + 1) * V ^ k := by ring
      have hU8 : U ^ 8 ≤ ((k + 1) * 2 ^ k + 1) ^ 8 * V ^ (8 * k) := by
        have hpow := Nat.pow_le_pow_left hU_le 8
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k 8] at hpow; exact hpow
      calc 110 * U ^ 7 * reflM k n m (s' + 1)
          ≤ 110 * U ^ 7 * ((k + 2) * (2 * k + 37) * U) := Nat.mul_le_mul_left _ hM_bound
        _ = 110 * (k + 2) * (2 * k + 37) * U ^ 8 := by ring
        _ ≤ 110 * (k + 2) * (2 * k + 37) * (((k + 1) * 2 ^ k + 1) ^ 8 * V ^ (8 * k)) :=
            Nat.mul_le_mul_left _ hU8
        _ = c * V ^ (8 * k) := by dsimp only [c]; ring

/-- Specialization to `k = 1`: `Res(2)` proves `dagResReflSplitCNF` in polynomial size. -/
theorem res2_proves_dagRes_reflection_poly : ProvesReflectionPoly (resKSystem 2) dagResReflectionSplit :=
  resKSucc_proves_resK_reflection_poly 1 (Nat.le_refl 1)

/-- The `Res(k)` reflection split CNF is unsatisfiable for every `k ≥ 1`, `n`, `m`, `s`. -/
theorem resKReflSplit_unsat (k n m s : Nat) (hk : 1 ≤ k) : (resKReflSplit k n m s hk).toCNF.Unsatisfiable :=
  let ⟨_, _, h⟩ := resKSucc_proves_resK_reflection_poly k hk
  (h n m s).elim fun π _ => (resKSystem (k + 1)).sound π

/-- The `DAGRes` reflection split CNF is unsatisfiable for every `n`, `m`, `s`. -/
theorem dagResReflSplitCNF_unsat (n m s : Nat) : (dagResReflSplitCNF n m s).toCNF.Unsatisfiable :=
  resKReflSplit_unsat 1 n m s (Nat.le_refl 1)

end ReflectionTheorems

end PNP.Res2ProvesResolutionReflection
