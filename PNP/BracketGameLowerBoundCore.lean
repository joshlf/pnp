/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
-/
import PNP.BracketFormulaCore

/-!
# Bracket Prover-Adversary Game & `Theorem 4` Depth Lower Bound (`GMRS25`)

This module formalizes the prover-adversary game characterization (`Proposition 6`) and the
supercritical `n^{\Omega(\log n / \log w)}` DAG-Resolution depth lower bound (`Theorem 4`) for
the bracket principle `brCNF n` from Göös, Maystre, Risse, & Sokolov
(*Supercritical Tradeoffs for Monotone Circuits*, STOC 2025, `arXiv:2411.14268v1`,
`https://doi.org/10.1145/3717823.3718229`):

1. **Section 1 — Prover-Adversary Game & `Proposition 6` (`dagResProof_to_prover`):**
   - Defines explicit finite game trees `BracketProver n`, `BracketAdversary n`, game evaluation
     `runBracketGame`, and the universal winning invariant `ProverForcesWin`, proving
     `Proposition 6`: any `π : DAGResProof (brCNF n)` yields a winning `BracketProver n` using
     peak memory `≤ 4 * π.width + 4` indices and at most `5 * π.depth` rounds (`0` classical choice).
2. **Section 2 — Containers, `HasStrongBuffer`, & `Move`:**
   - Formalizes `ClosedConfig`, `Monotone`, `Dominates`, `Container`, `container_size_le`
     (`|C| ≤ |supp ρ|`), strong intersection-based buffers `HasStrongBuffer` (`[GMRS25-E1]`),
     and symmetric `Move` (`|I_new| ≥ |I~| - 2`, `|area(Move) \ area(C~)| ≤ 2w`).
3. **Section 3 — Recursive `Adversary`, `Size`/`Buffer`/`Cover`/`NotFail` Lemmas, & `Theorem 4`:**
   - Formalizes `AdversaryParams` with explicit finite-regime guards (`w ≥ 2`, `1 ≤ ℓ_0 ≤ d * w`,
     `n / (4w)^{ℓ_0} ≥ max (4 * A_0) (2 * c_0 + 10)` `[GMRS25-E2]`), proves `Size Lemma`,
     `Buffer Lemma`, `AreaDecompose`, `SingleLegacy`, `Cover Lemma`, and `NotFail Lemma`, concluding
     `Theorem 4` (`brCNF_depth_lower_bound`) plus an explicit concrete integer witness.
-/

namespace PNP.BracketGameLowerBoundCore

open PNP.PigeonholeTreeResolution PNP.DAGResolutionWidthSize PNP.TreeCPDensityCore PNP.BracketFormulaCore

/-! ## Section 1: Prover-Adversary Game & `Proposition 6` (`dagResProof_to_prover`) -/

/-- Strategy tree for the Prover in the bracket prover-adversary game over `Fin n`. -/
inductive BracketProver (n : Nat) where
  | done : BracketProver n
  | forget (keep : List (Fin n)) (next : BracketProver n) : BracketProver n
  | query (idx : Fin n) (resp : BracketSym n → BracketProver n) : BracketProver n

/-- Adversary strategy mapping the current partial state and queried position to a valid
bracket symbol. -/
abbrev BracketAdversary (n : Nat) := BracketPartial n → Fin n → BracketSym n

/-- Outcome of playing `P : BracketProver n` against `adv : BracketAdversary n` from
partial assignment `ρ`. Returns `(rounds, peakMem, won)` bounded by `fuel`. -/
def runBracketGame {n : Nat} (adv : BracketAdversary n) : BracketProver n → BracketPartial n → Nat × Nat × Bool
  | .done, ρ => (0, partialSize ρ, falsifiesBracketAxiom ρ)
  | .forget keep next, ρ =>
      let (rds, pk, won) := runBracketGame adv next (restrictPartial ρ keep)
      (rds + 1, max (partialSize ρ) pk, won)
  | .query i resp, ρ =>
      let σ := adv ρ i; let ρ' := setPartial ρ i σ
      let (rds, pk, won) := runBracketGame adv (resp σ) ρ'
      (rds + 1, max (partialSize ρ) (max (partialSize ρ') pk), won)

/-- A prover strategy `P : BracketProver n` wins within `(R, M)` if against every adversary
starting from `emptyPartial n`, it finishes won in `≤ R` rounds and peak memory `≤ M`. -/
def ProverWinsBounded (n R M : Nat) (P : BracketProver n) : Prop :=
  ∀ adv : BracketAdversary n,
    let res := runBracketGame adv P (emptyPartial n); res.2.2 = true ∧ res.1 ≤ R ∧ res.2.1 ≤ M

/-- Indices of `[n]` on which an `ExtVar n` depends (`1` for `.single`, `≤ 4` for `.axSuffix`). -/
def extVarIndices {n : Nat} : ExtVar n → List (Fin n)
  | .single i _ => [i]
  | .axSuffix idx stage => ((wideAxAt n idx).parts.drop stage.val).map Prod.fst

/-- Number of indices on which `e : ExtVar n` depends is at most `4`. -/
theorem extVarIndices_length_le {n : Nat} (e : ExtVar n) : (extVarIndices e).length ≤ 4 := by
  cases e with | single _ _ => simp [extVarIndices] | axSuffix idx stage =>
    dsimp only [extVarIndices]; rw [List.length_map, List.length_drop]; have h4 := (wideAxAt n idx).len_le; omega

/-- Flat list of indices mentioned by variables in clause `c : Clause (brNumVars n)`. -/
def brClauseIndices {n : Nat} (c : Clause (brNumVars n)) : List (Fin n) :=
  (dedupLits c).flatMap fun l => extVarIndices (finToExtVar l.var)

/-- `brClauseIndices c` has length at most `4 * clauseWidth c`. -/
theorem brClauseIndices_length_le {n : Nat} (c : Clause (brNumVars n)) :
    (brClauseIndices c).length ≤ 4 * clauseWidth c := by
  dsimp only [brClauseIndices, clauseWidth]; rw [List.length_flatMap]
  calc ((dedupLits c).map fun l => (extVarIndices (finToExtVar l.var)).length).sum
      ≤ ((dedupLits c).map fun _ => 4).sum := List.sum_le_sum fun _ _ => extVarIndices_length_le _
    _ = 4 * (dedupLits c).length := by simp [List.sum_replicate, Nat.mul_comm]

/-- Partial 3-valued evaluation of `SingleMask n` at position `i` under `ρ`. -/
def evalSingleMaskPartial {n : Nat} (ρ : BracketPartial n) (i : Fin n) (m : SingleMask n) : Option Bool :=
  match ρ i with
  | some σ => some (m.evalSym σ)
  | none => if m.isTaut then some true else if m.isEmpty then some false else none

/-- Partial 3-valued OR combining two `Option Bool` values (`true` short-circuits). -/
def optBoolOr (a b : Option Bool) : Option Bool := match a, b with
  | some true, _ | _, some true => some true | some false, some false => some false | _, _ => none

/-- Partial 3-valued evaluation of a list of `(i, m)` parts. -/
def evalMaskPartsPartial {n : Nat} (ρ : BracketPartial n) : List (Fin n × SingleMask n) → Option Bool
  | [] => some false | (i, m) :: rest => optBoolOr (evalSingleMaskPartial ρ i m) (evalMaskPartsPartial ρ rest)

/-- Partial 3-valued evaluation of extension variable `e : ExtVar n` under `ρ`. -/
def evalExtVarPartial {n : Nat} (ρ : BracketPartial n) : ExtVar n → Option Bool
  | .single i m => evalSingleMaskPartial ρ i m
  | .axSuffix idx stage => evalMaskPartsPartial ρ ((wideAxAt n idx).parts.drop stage.val)

/-- Partial evaluation of a literal `l : Lit (brNumVars n)` under `ρ`. -/
def evalBrLitPartial {n : Nat} (ρ : BracketPartial n) (l : Lit (brNumVars n)) : Option Bool :=
  match evalExtVarPartial ρ (finToExtVar l.var) with | none => none | some b => some (if l.sign then b else !b)

/-- Propositional predicate that `ρ` falsifies every literal of clause `c : Clause (brNumVars n)`. -/
def brClauseFalsified {n : Nat} (ρ : BracketPartial n) (c : Clause (brNumVars n)) : Prop :=
  ∀ l ∈ c, evalBrLitPartial ρ l = some false

/-- Decidable check for `brClauseFalsified`. -/
def brClauseFalsifiedBool {n : Nat} (ρ : BracketPartial n) (c : Clause (brNumVars n)) : Bool :=
  c.all fun l => evalBrLitPartial ρ l == some false

/-- Equivalence between `brClauseFalsifiedBool` and `brClauseFalsified`. -/
theorem brClauseFalsifiedBool_iff {n : Nat} (ρ : BracketPartial n) (c : Clause (brNumVars n)) :
    brClauseFalsifiedBool ρ c = true ↔ brClauseFalsified ρ c := by
  dsimp only [brClauseFalsifiedBool, brClauseFalsified]; rw [List.all_eq_true]
  exact ⟨fun h l hl => eq_of_beq (h l hl), fun h l hl => by rw [h l hl]; rfl⟩

/-- Partial assignment `ρ₂` extends `ρ₁` (`∀ i σ, ρ₁ i = some σ → ρ₂ i = some σ`). -/
def PartialExtends {n : Nat} (ρ₁ ρ₂ : BracketPartial n) : Prop := ∀ i σ, ρ₁ i = some σ → ρ₂ i = some σ
private theorem partialExtends_setPartial {n : Nat} (ρ : BracketPartial n) (i : Fin n) (σ : BracketSym n)
    (hnone : ρ i = none) : PartialExtends ρ (setPartial ρ i σ) := fun j τ hj => by
  dsimp only [setPartial]; split_ifs with heq <;> [subst heq; exact hj]; rw [hnone] at hj; cases hj
private theorem evalSingleMaskPartial_mono {n : Nat} {ρ₁ ρ₂ : BracketPartial n}
    (hext : PartialExtends ρ₁ ρ₂) (i : Fin n) (m : SingleMask n) {b : Bool}
    (h : evalSingleMaskPartial ρ₁ i m = some b) : evalSingleMaskPartial ρ₂ i m = some b := by
  dsimp only [evalSingleMaskPartial] at h ⊢; cases h₁ : ρ₁ i with
  | some σ => rw [h₁] at h; rw [hext i σ h₁]; exact h
  | none =>
      rw [h₁] at h; by_cases ht : m.isTaut = true
      · simp only [ht, ↓reduceIte] at h; cases h
        cases h₂ : ρ₂ i with
        | none => simp [ht] | some _ => simp [SingleMask.evalSym, singleMask_evalBits_of_isTaut _ ht]
      · by_cases he : m.isEmpty = true
        · simp only [ht, Bool.false_eq_true, ↓reduceIte, he] at h; cases h
          cases h₂ : ρ₂ i with
          | none => simp [ht, he] | some _ => simp [SingleMask.evalSym, singleMask_evalBits_of_isEmpty _ he]
        · simp [ht, he] at h
private theorem optBoolOr_mono {a₁ a₂ b₁ b₂ : Option Bool} {v : Bool}
    (ha : ∀ bv, a₁ = some bv → a₂ = some bv) (hb : ∀ bv, b₁ = some bv → b₂ = some bv)
    (h : optBoolOr a₁ b₁ = some v) : optBoolOr a₂ b₂ = some v := by
  cases a₁ with
  | none => cases b₁ with | none => cases h | some bv =>
      cases bv <;> cases h; rw [hb true rfl]; cases a₂ with | none => rfl | some av2 => cases av2 <;> rfl
  | some av => cases av with
      | true => rw [ha true rfl]; cases h; rfl
      | false => cases b₁ with | none => cases h | some bv => rw [ha false rfl, hb bv rfl]; cases bv <;> cases h <;> rfl
private theorem evalMaskPartsPartial_mono {n : Nat} {ρ₁ ρ₂ : BracketPartial n}
    (hext : PartialExtends ρ₁ ρ₂) (ps : List (Fin n × SingleMask n)) {v : Bool}
    (h : evalMaskPartsPartial ρ₁ ps = some v) : evalMaskPartsPartial ρ₂ ps = some v := by
  induction ps generalizing v with | nil => exact h | cons hd tl ih =>
    exact optBoolOr_mono (fun _ => evalSingleMaskPartial_mono hext hd.1 hd.2) (fun _ => ih) h
private theorem evalExtVarPartial_mono {n : Nat} {ρ₁ ρ₂ : BracketPartial n} (hext : PartialExtends ρ₁ ρ₂)
    (e : ExtVar n) {v : Bool} (h : evalExtVarPartial ρ₁ e = some v) : evalExtVarPartial ρ₂ e = some v := by
  cases e with
  | single i m => exact evalSingleMaskPartial_mono hext i m h
  | axSuffix _ _ => exact evalMaskPartsPartial_mono hext _ h
private theorem evalBrLitPartial_mono {n : Nat} {ρ₁ ρ₂ : BracketPartial n} (hext : PartialExtends ρ₁ ρ₂)
    (l : Lit (brNumVars n)) {v : Bool} (h : evalBrLitPartial ρ₁ l = some v) : evalBrLitPartial ρ₂ l = some v := by
  dsimp only [evalBrLitPartial] at h ⊢; cases hv : evalExtVarPartial ρ₁ (finToExtVar l.var) with
  | none => rw [hv] at h; cases h | some bv => rw [hv] at h; rw [evalExtVarPartial_mono hext _ hv]; exact h
private theorem brClauseFalsified_mono {n : Nat} {ρ₁ ρ₂ : BracketPartial n} (hext : PartialExtends ρ₁ ρ₂)
    {c : Clause (brNumVars n)} (hc : brClauseFalsified ρ₁ c) : brClauseFalsified ρ₂ c :=
  fun l hl => evalBrLitPartial_mono hext l (hc l hl)
private theorem evalExtVarPartial_determined {n : Nat} (ρ : BracketPartial n) (e : ExtVar n)
    (hcov : ∀ i ∈ extVarIndices e, (ρ i).isSome = true) : ∃ b : Bool, evalExtVarPartial ρ e = some b := by
  cases e with
  | single i m => obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp (hcov i List.mem_cons_self)
                  exact ⟨m.evalSym σ, by simp [evalExtVarPartial, evalSingleMaskPartial, hσ]⟩
  | axSuffix idx stage =>
      dsimp only [evalExtVarPartial]
      have hcov' : ∀ p ∈ (wideAxAt n idx).parts.drop stage.val, (ρ p.1).isSome = true :=
        fun p hp => hcov p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
      generalize (wideAxAt n idx).parts.drop stage.val = ps at hcov' ⊢; clear hcov
      induction ps with | nil => exact ⟨false, rfl⟩ | cons hd tl ih =>
        obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp (hcov' hd List.mem_cons_self)
        obtain ⟨b_tl, htl⟩ := ih (fun p hp => hcov' p (List.mem_cons_of_mem _ hp))
        have h1 : evalSingleMaskPartial ρ hd.1 hd.2 = some (hd.2.evalSym σ) := by simp [evalSingleMaskPartial, hσ]
        dsimp only [evalMaskPartsPartial]; rw [h1, htl]; cases hd.2.evalSym σ <;> cases b_tl <;> exact ⟨_, rfl⟩
private theorem brClauseFalsified_restrict {n : Nat} (ρ : BracketPartial n) (c : Clause (brNumVars n)) :
    brClauseFalsified (restrictPartial ρ (brClauseIndices c)) c ↔ brClauseFalsified ρ c := by
  have eval_s : ∀ i m, i ∈ brClauseIndices c →
      evalSingleMaskPartial (restrictPartial ρ (brClauseIndices c)) i m =
        evalSingleMaskPartial ρ i m := fun i m hi => by
    dsimp only [evalSingleMaskPartial, restrictPartial]; simp [hi]
  have eval_e : ∀ l ∈ c, evalExtVarPartial (restrictPartial ρ (brClauseIndices c)) (finToExtVar l.var) =
      evalExtVarPartial ρ (finToExtVar l.var) := fun l hl => by
    have hsub : ∀ i ∈ extVarIndices (finToExtVar l.var), i ∈ brClauseIndices c := fun i hi =>
      List.mem_flatMap.mpr ⟨l, mem_dedupLits.mpr hl, hi⟩
    cases he : finToExtVar l.var with
    | single i m => exact eval_s i m (hsub i (by simp [he, extVarIndices]))
    | axSuffix idx stage =>
        dsimp only [evalExtVarPartial]
        have hsub' : ∀ p ∈ (wideAxAt n idx).parts.drop stage.val, p.1 ∈ brClauseIndices c :=
          fun p hp => hsub p.1 (by rw [he]; dsimp only [extVarIndices]; exact List.mem_map.mpr ⟨p, hp, rfl⟩)
        generalize (wideAxAt n idx).parts.drop stage.val = ps at hsub' ⊢
        induction ps with | nil => rfl | cons hd tl ih =>
          dsimp only [evalMaskPartsPartial]
          rw [eval_s hd.1 hd.2 (hsub' hd List.mem_cons_self), ih (fun p hp => hsub' p (List.mem_cons_of_mem _ hp))]
  exact ⟨fun h l hl => by have h1 := h l hl; dsimp [evalBrLitPartial] at h1 ⊢; rwa [eval_e l hl] at h1,
    fun h l hl => by have h1 := h l hl; dsimp [evalBrLitPartial] at h1 ⊢; rwa [eval_e l hl]⟩
private theorem isTaut_of_union {n : Nat} (m₁ m₂ : SingleMask n)
    (ht : m₁.isTaut = true) : (m₁.union m₂).isTaut = true := by
  dsimp only [SingleMask.isTaut, SingleMask.union] at ht ⊢
  have hne : m₁.pos.val &&& m₁.neg.val ≠ 0 := by simpa [bne_iff_ne] using ht
  obtain ⟨k, hk⟩ : ∃ k : Nat, Nat.testBit (m₁.pos.val &&& m₁.neg.val) k = true := by
    by_contra hnone; apply hne; apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
    cases hj : Nat.testBit (m₁.pos.val &&& m₁.neg.val) j with | false => rfl | true => exact absurd ⟨j, hj⟩ hnone
  rw [Nat.testBit_and, Bool.and_eq_true] at hk; refine bne_iff_ne.mpr fun hz => ?_
  have hz' := congrArg (fun x => Nat.testBit x k) hz; simp [Nat.testBit_and, Nat.testBit_or, hk.1, hk.2] at hz'
private theorem singleMask_union_comm {n : Nat} (m₁ m₂ : SingleMask n) : m₁.union m₂ = m₂.union m₁ := by
  apply SingleMask.ext_bits <;> intro k <;> simp [SingleMask.union, Nat.testBit_or, Bool.or_comm]
private theorem isEmpty_of_union_isEmpty {n : Nat} (m₁ m₂ : SingleMask n)
    (h1 : m₁.isEmpty = true) (h2 : m₂.isEmpty = true) : (m₁.union m₂).isEmpty = true := by
  rw [singleMask_eq_empty_of_isEmpty h1, singleMask_eq_empty_of_isEmpty h2]
  simp [SingleMask.isEmpty, SingleMask.union, SingleMask.empty]
private theorem not_isTaut_union_of_both_empty {n : Nat} (m₁ m₂ : SingleMask n)
    (h1 : m₁.isEmpty = true) (h2 : m₂.isEmpty = true) : (m₁.union m₂).isTaut = false := by
  rw [singleMask_eq_empty_of_isEmpty h1, singleMask_eq_empty_of_isEmpty h2]
  simp [SingleMask.isTaut, SingleMask.union, SingleMask.empty]
private theorem evalSingleMaskPartial_none_true_iff {n : Nat} {ρ : BracketPartial n} {i : Fin n}
    (hnone : ρ i = none) (m : SingleMask n) : evalSingleMaskPartial ρ i m = some true ↔ m.isTaut = true := by
  dsimp only [evalSingleMaskPartial]; rw [hnone]; by_cases ht : m.isTaut = true; · simp [ht]
  · by_cases he : m.isEmpty = true <;> simp [ht, he]
private theorem evalSingleMaskPartial_none_false_iff {n : Nat} {ρ : BracketPartial n}
    {i : Fin n} (hnone : ρ i = none) (m : SingleMask n) :
    evalSingleMaskPartial ρ i m = some false ↔ m.isTaut = false ∧ m.isEmpty = true := by
  dsimp only [evalSingleMaskPartial]; rw [hnone]; by_cases ht : m.isTaut = true; · simp [ht]
  · have hnt : m.isTaut = false := by cases h : m.isTaut <;> simp_all
    by_cases he : m.isEmpty = true <;> simp [hnt, he]
private theorem evalSingleMaskPartial_union_imp {n : Nat} (ρ : BracketPartial n) (i : Fin n) (m₁ m₂ : SingleMask n) :
    ¬(evalSingleMaskPartial ρ i m₁ = some true ∧ evalSingleMaskPartial ρ i (m₁.union m₂) = some false) ∧
    ¬(evalSingleMaskPartial ρ i m₂ = some true ∧ evalSingleMaskPartial ρ i (m₁.union m₂) = some false) ∧
    ¬(evalSingleMaskPartial ρ i (m₁.union m₂) = some true ∧
      evalSingleMaskPartial ρ i m₁ = some false ∧ evalSingleMaskPartial ρ i m₂ = some false) := by
  cases hρ : ρ i with
  | some σ => simp only [evalSingleMaskPartial, hρ, Option.some.injEq, SingleMask.evalSym, singleMask_evalBits_union]
              cases m₁.evalBits (encBit σ) <;> cases m₂.evalBits (encBit σ) <;> simp
  | none =>
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨h1, hu⟩; have htu := isTaut_of_union m₁ m₂ ((evalSingleMaskPartial_none_true_iff hρ m₁).mp h1)
        have hfu := ((evalSingleMaskPartial_none_false_iff hρ _).mp hu).1; rw [htu] at hfu; cases hfu
      · rintro ⟨h2, hu⟩
        have htu : (m₁.union m₂).isTaut = true := by
          rw [singleMask_union_comm]; exact isTaut_of_union m₂ m₁ ((evalSingleMaskPartial_none_true_iff hρ m₂).mp h2)
        have hfu := ((evalSingleMaskPartial_none_false_iff hρ _).mp hu).1; rw [htu] at hfu; cases hfu
      · rintro ⟨hu, h1, h2⟩; have htu := (evalSingleMaskPartial_none_true_iff hρ _).mp hu
        have hnt := not_isTaut_union_of_both_empty m₁ m₂
          ((evalSingleMaskPartial_none_false_iff hρ _).mp h1).2 ((evalSingleMaskPartial_none_false_iff hρ _).mp h2).2
        rw [htu] at hnt; cases hnt
private theorem optBoolOr_eq_true_iff (a b : Option Bool) :
    optBoolOr a b = some true ↔ a = some true ∨ b = some true := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp [optBoolOr]
private theorem optBoolOr_eq_false_iff (a b : Option Bool) :
    optBoolOr a b = some false ↔ a = some false ∧ b = some false := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp [optBoolOr]
private theorem maskOfPattern_isEmpty_false_of_some {n : Nat}
    (p : Fin (symBits n) → Option Bool) (k : Fin (symBits n)) (b : Bool)
    (hk : p k = some b) : (maskOfPattern n p).isEmpty = false := by
  obtain ⟨hp, hn⟩ := maskOfPattern_bits p k; cases h : (maskOfPattern n p).isEmpty with | false => rfl | true =>
    have he := singleMask_eq_empty_of_isEmpty h; rw [he] at hp hn; cases b <;> simp [hk, SingleMask.empty] at hp hn
private theorem evalMaskPartsPartial_eq_false_iff {n : Nat} (ρ : BracketPartial n)
    (ps : List (Fin n × SingleMask n)) :
    evalMaskPartsPartial ρ ps = some false ↔ ∀ p ∈ ps, evalSingleMaskPartial ρ p.1 p.2 = some false := by
  induction ps with | nil => simp [evalMaskPartsPartial] | cons hd tl ih =>
    dsimp only [evalMaskPartsPartial]; rw [optBoolOr_eq_false_iff, ih, List.forall_mem_cons]
private theorem invalidPtrAxioms_nonempty : ∀ (n : Nat) (ax : WideAxiom n),
    ax ∈ invalidPtrAxioms n → ∀ p ∈ ax.parts, p.2.isEmpty = false
  | 0, _, h => by simp [invalidPtrAxioms] at h
  | m + 1, ax, h => by
      dsimp only [invalidPtrAxioms] at h; obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
      obtain ⟨b, _, hb⟩ := List.mem_filterMap.mp hi; split_ifs at hb; simp only [Option.some.injEq] at hb
      subst hb; intro p hp; rcases List.mem_singleton.mp hp with rfl
      exact maskOfPattern_isEmpty_false_of_some _ ⟨3 + b.val, by dsimp [symBits]; omega⟩ true (by simp)
private theorem a1Axioms_nonempty : ∀ (n : Nat) (ax : WideAxiom n),
    ax ∈ a1Axioms n → ∀ p ∈ ax.parts, p.2.isEmpty = false
  | 0, _, h => by simp [a1Axioms] at h
  | m + 1, ax, h => by
      dsimp only [a1Axioms] at h; intro p hp; rcases List.mem_append.mp h with h1 | h2 <;>
        [obtain ⟨bk, _, heq⟩ := List.mem_map.mp h1; obtain ⟨bk, _, heq⟩ := List.mem_map.mp h2] <;>
        (subst heq; rcases List.mem_singleton.mp hp with rfl
         exact maskOfPattern_isEmpty_false_of_some _ ⟨0, by dsimp [symBits]; omega⟩
           (Nat.testBit bk.toFin6.val 0) (by simp [kindPat]))
private theorem wideAxAt_parts_nonempty_mask {n : Nat} (idx : Fin (numWideAxioms n))
    (p : Fin n × SingleMask n) (hp : p ∈ (wideAxAt n idx).parts) : p.2.isEmpty = false := by
  have hmem : wideAxAt n idx ∈ wideAxioms n := List.get_mem _ _
  dsimp only [wideAxioms] at hmem; simp only [List.mem_append] at hmem
  let k0 : Fin (symBits n) := ⟨0, by dsimp [symBits]; omega⟩
  let k3 : Fin (symBits n) := ⟨3, by dsimp [symBits, ptrBits]; omega⟩
  rcases hmem with ((((((h | h) | h) | h) | h) | h) | h) | h
  · obtain ⟨i, _, heq⟩ := List.mem_map.mp h; rw [← heq] at hp; rcases List.mem_singleton.mp hp with rfl
    exact maskOfPattern_isEmpty_false_of_some _ ⟨1, by dsimp [symBits]; omega⟩ true (by simp)
  · exact invalidPtrAxioms_nonempty n _ h p hp
  · exact a1Axioms_nonempty n _ h p hp
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h; obtain ⟨bk, _, heq⟩ := List.mem_map.mp hi
    rw [← heq] at hp; rcases List.mem_singleton.mp hp with rfl
    exact maskOfPattern_isEmpty_false_of_some _ k0 (Nat.testBit bk.toFin6.val 0) (by simp [symPat, k0])
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h; obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi
    split_ifs at hj; · cases hj
    · obtain ⟨b, _, heq⟩ := List.mem_map.mp hj; rw [← heq] at hp; rcases List.mem_cons.mp hp with rfl | hp2
      · exact maskOfPattern_isEmpty_false_of_some _ k3 (Nat.testBit j.val 0) (by simp [ptrPat, k3])
      · rcases List.mem_singleton.mp hp2 with rfl
        exact maskOfPattern_isEmpty_false_of_some _ ⟨3 + b.val, by dsimp [symBits]; omega⟩
          (!Nat.testBit i.val b.val) (by simp)
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h; obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi
    split_ifs at hj; swap; · cases hj
    obtain ⟨bp, _, heq⟩ := List.mem_map.mp hj; rw [← heq] at hp; rcases List.mem_cons.mp hp with rfl | hp2
    · exact maskOfPattern_isEmpty_false_of_some _ k0 (Nat.testBit bp.1.toFin6.val 0) (by simp [symPat, k0])
    · rcases List.mem_singleton.mp hp2 with rfl
      exact maskOfPattern_isEmpty_false_of_some _ k0 (Nat.testBit bp.2.toFin6.val 0) (by simp [symPat, k0])
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h; obtain ⟨i', _, hi'⟩ := List.mem_flatMap.mp hi
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi'; obtain ⟨j', _, hj'⟩ := List.mem_filterMap.mp hj
    split_ifs at hj'; rw [← Option.some.inj hj'] at hp
    rcases List.mem_cons.mp hp with rfl | hp <;> [skip; rcases List.mem_cons.mp hp with rfl | hp]
    · exact maskOfPattern_isEmpty_false_of_some _ k3 (Nat.testBit j.val 0) (by simp [ptrPat, k3])
    · exact maskOfPattern_isEmpty_false_of_some _ k3 (Nat.testBit j'.val 0) (by simp [ptrPat, k3])
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact maskOfPattern_isEmpty_false_of_some _ k3 (Nat.testBit i.val 0) (by simp [ptrPat, k3])
      · rcases List.mem_singleton.mp hp with rfl
        exact maskOfPattern_isEmpty_false_of_some _ k3 (Nat.testBit i'.val 0) (by simp [ptrPat, k3])
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h; split_ifs at hi; swap; · cases hi
    obtain ⟨bp, _, heq⟩ := List.mem_map.mp hi; rw [← heq] at hp; rcases List.mem_cons.mp hp with rfl | hp2
    · exact maskOfPattern_isEmpty_false_of_some _ k0 (Nat.testBit bp.1.toFin6.val 0) (by simp [kindPat, k0])
    · rcases List.mem_singleton.mp hp2 with rfl
      exact maskOfPattern_isEmpty_false_of_some _ k0 (Nat.testBit bp.2.toFin6.val 0) (by simp [kindPat, k0])
private theorem encBit_testBit_kindPat {n : Nat} (σ : BracketSym n) (bk : BracketKind) :
    (∀ k : Fin (symBits n), ∀ b, kindPat bk k = some b → encBit σ k = b) ↔ σ.kind = bk := by
  constructor
  · intro h
    have h0 := h ⟨0, by dsimp [symBits]; omega⟩ (Nat.testBit bk.toFin6.val 0) (by simp [kindPat])
    have h1 := h ⟨1, by dsimp [symBits]; omega⟩ (Nat.testBit bk.toFin6.val 1) (by simp [kindPat])
    have h2 := h ⟨2, by dsimp [symBits]; omega⟩ (Nat.testBit bk.toFin6.val 2) (by simp [kindPat])
    dsimp only [encBit] at h0 h1 h2
    simp only [show (0 : Nat) < 3 by omega, show (1 : Nat) < 3 by omega,
      show (2 : Nat) < 3 by omega, ↓reduceIte] at h0 h1 h2
    have hfin : σ.kind.toFin6 = bk.toFin6 := by
      apply Fin.ext; apply Nat.eq_of_testBit_eq; intro j; match j with
      | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | m + 3 =>
          have hpow8 : 8 ≤ 2 ^ (m + 3) :=
            Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
          rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le σ.kind.toFin6.isLt (by omega)),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bk.toFin6.isLt (by omega))]
    simpa using congrArg BracketKind.ofFin6 hfin
  · intro heq k b hk; subst heq; dsimp only [kindPat] at hk; split_ifs at hk with hlt; cases hk; simp [encBit, hlt]
private theorem encBit_testBit_ptrPat {n : Nat} (σ : BracketSym n) (j : Fin n) :
    (∀ k : Fin (symBits n), ∀ b, ptrPat j k = some b → encBit σ k = b) ↔ σ.ptr = j := by
  constructor
  · intro h; apply Fin.ext; apply Nat.eq_of_testBit_eq; intro q; by_cases hq : q < ptrBits n
    · have hk := h ⟨3 + q, by dsimp [symBits]; omega⟩ (Nat.testBit j.val q) (by simp [ptrPat])
      dsimp only [encBit] at hk; simp only [show ¬(3 + q < 3) by omega, ↓reduceIte, Nat.add_sub_cancel_left] at hk
      exact hk
    · have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      have hlog : n ≤ 2 ^ ptrBits n := Nat.le_of_lt (Nat.lt_pow_succ_log_self (by omega) n)
      have hpow : 2 ^ ptrBits n ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hq)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le σ.ptr.isLt (Nat.le_trans hlog hpow)),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le j.isLt (Nat.le_trans hlog hpow))]
  · intro heq k b hk; subst heq; dsimp only [ptrPat] at hk; split_ifs at hk; cases hk; simp [encBit, *]
private theorem encBit_testBit_symPat {n : Nat} (σ : BracketSym n) (bk : BracketKind) (j : Fin n) :
    (∀ k : Fin (symBits n), ∀ b, symPat bk j k = some b → encBit σ k = b) ↔ σ.kind = bk ∧ σ.ptr = j := by
  constructor
  · intro h; refine ⟨(encBit_testBit_kindPat σ bk).mp (fun k b hk => ?_),
      (encBit_testBit_ptrPat σ j).mp (fun k b hk => ?_)⟩
    · dsimp only [kindPat] at hk; split_ifs at hk with hlt; exact h k b (by simp [symPat, hlt, hk])
    · dsimp only [ptrPat] at hk; split_ifs at hk with hlt; exact h k b (by simp [symPat, hlt, hk])
  · rintro ⟨hk, hp⟩ k b hsym; dsimp only [symPat] at hsym; split_ifs at hsym with hlt
    · cases hsym; exact (encBit_testBit_kindPat σ bk).mpr hk k _ (by simp [kindPat, hlt])
    · cases hsym; exact (encBit_testBit_ptrPat σ j).mpr hp k _ (by simp [ptrPat, hlt])
private theorem invalidPtrAxioms_falsified_false : ∀ (n : Nat) (ρ : BracketPartial n)
    (ax : WideAxiom n), ax ∈ invalidPtrAxioms n →
    (∀ p ∈ ax.parts, ∃ σ : BracketSym n, ρ p.1 = some σ ∧ p.2.evalSym σ = false) → False
  | 0, _, _, h, _ => by simp [invalidPtrAxioms] at h
  | m + 1, ρ, ax, h, hparts => by
      dsimp only [invalidPtrAxioms] at h; obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
      obtain ⟨b, _, hb⟩ := List.mem_filterMap.mp hi; split_ifs at hb with htb; simp only [Option.some.injEq] at hb
      subst hb; obtain ⟨σ, _, hf_m⟩ := hparts _ List.mem_cons_self
      have hpat := (maskOfPattern_evalBits_eq_false _ _).mp hf_m; have hlt : σ.ptr.val < m + 1 := σ.ptr.isLt
      have habove : ∀ q, b.val < q → Nat.testBit σ.ptr.val q = Nat.testBit m q := by
        intro q hbq; by_cases hq : q < ptrBits (m + 1)
        · have hpk := hpat ⟨3 + q, by dsimp [symBits]; omega⟩ (Nat.testBit m q)
            (by simp [show ¬(3 + q < 3) by omega, hbq]); simpa [encBit] using hpk
        · have hm1 : m + 1 ≤ 2 ^ ptrBits (m + 1) := Nat.le_of_lt (Nat.lt_pow_succ_log_self (by omega) (m + 1))
          have hpow : 2 ^ ptrBits (m + 1) ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hq)
          rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.le_trans hm1 hpow)),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_trans hm1 hpow))]
      have hbit_b : Nat.testBit σ.ptr.val b.val = true := by
        have hpk := hpat ⟨3 + b.val, by dsimp [symBits]; omega⟩ true (by simp [show ¬(3 + b.val < 3) by omega])
        simpa [encBit] using hpk
      have hdiv : m / 2 ^ (b.val + 1) = σ.ptr.val / 2 ^ (b.val + 1) := by
        apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
        exact (habove (r + (b.val + 1)) (by omega)).symm
      have hmod1 : m % 2 ^ (b.val + 1) < 2 ^ b.val := by
        have hbit_m : Nat.testBit (m % 2 ^ (b.val + 1)) b.val = false := by
          rw [Nat.testBit_mod_two_pow]; simp [show b.val < b.val + 1 by omega, htb]
        by_contra hge_b; have hge_b' : 2 ^ b.val ≤ m % 2 ^ (b.val + 1) := Nat.not_lt.mp hge_b
        have hlt2 : m % 2 ^ (b.val + 1) < 2 ^ (b.val + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
        have hdiv_lt := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt2 (Nat.pow_succ _ _))
        have hdiv_pos := Nat.div_pos hge_b' (Nat.two_pow_pos b.val)
        have hdiv2 : (m % 2 ^ (b.val + 1)) / 2 ^ b.val = 1 := by omega
        have htb1 : Nat.testBit (m % 2 ^ (b.val + 1)) b.val = true := by
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv2]; rfl
        rw [hbit_m] at htb1; cases htb1
      have hmod2 : 2 ^ b.val ≤ σ.ptr.val % 2 ^ (b.val + 1) := by
        by_contra hlt_b; have htb0 := Nat.testBit_lt_two_pow (Nat.lt_of_not_ge hlt_b)
        rw [Nat.testBit_mod_two_pow] at htb0; simp [show b.val < b.val + 1 by omega, hbit_b] at htb0
      have hd1 := Nat.div_add_mod m (2 ^ (b.val + 1)); have hd2 := Nat.div_add_mod σ.ptr.val (2 ^ (b.val + 1))
      rw [hdiv] at hd1; omega
private theorem a1Axioms_falsified_implies : ∀ (n : Nat) (ρ : BracketPartial n) (ax : WideAxiom n), ax ∈ a1Axioms n →
    (∀ p ∈ ax.parts, ∃ σ : BracketSym n, ρ p.1 = some σ ∧ p.2.evalSym σ = false) → falsifiesBracketAxiom ρ = true
  | 0, _, _, h, _ => by simp [a1Axioms] at h
  | m + 1, ρ, ax, h, hparts => by
      dsimp only [a1Axioms] at h; rcases List.mem_append.mp h with h1 | h2 <;>
        [obtain ⟨bk, hbk, heq⟩ := List.mem_map.mp h1; obtain ⟨bk, hbk, heq⟩ := List.mem_map.mp h2] <;>
        (subst heq; obtain ⟨σ, hρx, hf_m⟩ := hparts _ List.mem_cons_self
         have heq_bk := (encBit_testBit_kindPat σ bk).mp ((maskOfPattern_evalBits_eq_false _ _).mp hf_m)
         dsimp only [falsifiesBracketAxiom]; simp only [hρx, Bool.or_eq_true]
         simp only [List.mem_cons, List.not_mem_nil, or_false] at hbk)
      · left; left; left; left; left; rcases hbk with rfl | rfl | rfl | rfl <;> rw [heq_bk] <;> rfl
      · left; left; left; left; right; rcases hbk with rfl | rfl | rfl | rfl <;> rw [heq_bk] <;> rfl
private theorem singleMask_singleton_evalSym_iff {n : Nat} (σ : BracketSym n)
    (k : Fin (symBits n)) (b : Bool) : (SingleMask.singleton k b).evalSym σ = true ↔ encBit σ k = b := by
  dsimp only [SingleMask.evalSym, SingleMask.evalBits, SingleMask.singleton]; rw [List.any_eq_true]; constructor
  · rintro ⟨j, _, hj⟩; cases b <;> by_cases hjk : k.val = j.val
    · have : j = k := Fin.ext hjk.symm; subst this; simpa [Nat.testBit_two_pow] using hj
    · simp [hjk] at hj
    · have : j = k := Fin.ext hjk.symm; subst this; simpa [Nat.testBit_two_pow] using hj
    · simp [hjk] at hj
  · intro heq; refine ⟨k, List.mem_finRange k, ?_⟩; cases b <;> simp [heq]
private theorem evalBrLitPartial_false_var {n : Nat} {ρ : BracketPartial n} {c : Clause (brNumVars n)}
    (hf : brClauseFalsified ρ c) {ev : ExtVar n} {b : Bool} (hmem : (⟨brVar ev, b⟩ : Lit (brNumVars n)) ∈ c) :
    evalExtVarPartial ρ ev = some (!b) := by
  have h1 := hf _ hmem; dsimp only [evalBrLitPartial] at h1; rw [finToExtVar_brVar] at h1
  cases e : evalExtVarPartial ρ ev with
  | none => rw [e] at h1; cases h1 | some v => rw [e] at h1; cases b <;> cases v <;> simp_all
private theorem brCNF_axiom_falsified_implies {n : Nat} (ρ : BracketPartial n)
    {c : Clause (brNumVars n)} (hc : c ∈ brCNF n) (hf : brClauseFalsified ρ c) : falsifiesBracketAxiom ρ = true := by
  dsimp only [brCNF, brAxiomRootClauses, brEmptySingleClauses, brBitNegClauses,
    brSingleUnionClauses, brAxSplitClauses] at hc
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and] at hc
  rcases hc with (((⟨idx, rfl⟩ | ⟨i, rfl⟩) | ⟨i, k, hbit⟩) | ⟨i, m₁, _, m₂, _, hunion⟩) | ⟨idx, stage, hsplit⟩
  · have hlit := hf _ List.mem_cons_self; dsimp only [evalBrLitPartial] at hlit; rw [finToExtVar_brVar] at hlit
    cases hev : evalExtVarPartial ρ (.axSuffix idx ⟨0, by omega⟩) with
    | none => rw [hev] at hlit; cases hlit
    | some b =>
        rw [hev] at hlit; cases b; swap; · simp at hlit
        simp only [↓reduceIte] at hlit
        have hparts : ∀ p ∈ (wideAxAt n idx).parts,
            ∃ σ : BracketSym n, ρ p.1 = some σ ∧ p.2.evalSym σ = false := fun p hp => by
          have hall := (evalMaskPartsPartial_eq_false_iff ρ (wideAxAt n idx).parts).mp hev p hp
          dsimp only [evalSingleMaskPartial] at hall; cases hρ : ρ p.1 with
          | some σ => rw [hρ] at hall; exact ⟨σ, rfl, Option.some.inj hall⟩
          | none => rw [hρ] at hall; by_cases ht : p.2.isTaut = true <;>
                      simp [ht, wideAxAt_parts_nonempty_mask idx p hp] at hall
        have hmem : wideAxAt n idx ∈ wideAxioms n := List.get_mem _ _
        dsimp only [wideAxioms] at hmem; simp only [List.mem_append] at hmem
        rcases hmem with ((((((h | h) | h) | h) | h) | h) | h) | h
        · obtain ⟨i, _, heq⟩ := List.mem_map.mp h; rw [← heq] at hparts
          obtain ⟨σ, _, hf_m⟩ := hparts _ List.mem_cons_self; have hk := (maskOfPattern_evalBits_eq_false _ _).mp hf_m
          have h1 := hk ⟨1, by dsimp [symBits]; omega⟩ true (by simp)
          have h2 := hk ⟨2, by dsimp [symBits]; omega⟩ true (by simp); dsimp only [encBit] at h1 h2
          simp only [show (1 : Nat) < 3 by omega, show (2 : Nat) < 3 by omega, ↓reduceIte] at h1 h2
          exfalso; revert h1 h2; rcases σ.kind with _ | _ | _ | _ | _ | _ <;> decide
        · exact False.elim (invalidPtrAxioms_falsified_false n ρ _ h hparts)
        · exact a1Axioms_falsified_implies n ρ _ h hparts
        · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h; obtain ⟨bk, hbk, heq⟩ := List.mem_map.mp hi
          rw [← heq] at hparts; obtain ⟨σ, hρi, hf_m⟩ := hparts _ List.mem_cons_self
          obtain ⟨heq_bk, heq_ptr⟩ :=
            (encBit_testBit_symPat σ bk i).mp ((maskOfPattern_evalBits_eq_false _ _).mp hf_m)
          dsimp [falsifiesBracketAxiom]; simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and]
          left; left; left; right; refine ⟨i, ?_⟩; rw [hρi]; dsimp only; rw [heq_ptr, heq_bk]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hbk; rcases hbk with rfl | rfl | rfl | rfl <;> simp
        · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h; obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi
          split_ifs at hj; · cases hj
          · obtain ⟨b, _, heq⟩ := List.mem_map.mp hj; rw [← heq] at hparts
            obtain ⟨σi, hρi, hf_i⟩ := hparts _ List.mem_cons_self
            obtain ⟨σj, hρj, hf_j⟩ := hparts _ (List.mem_cons_of_mem _ List.mem_cons_self)
            have hp_i := (encBit_testBit_ptrPat σi j).mp ((maskOfPattern_evalBits_eq_false _ _).mp hf_i)
            have hp_j := (maskOfPattern_evalBits_eq_false _ _).mp hf_j
              ⟨3 + b.val, by dsimp [symBits]; omega⟩ (!Nat.testBit i.val b.val) (by simp)
            have hne_ptr : σj.ptr ≠ i := fun hsame => by subst hsame; simp [encBit] at hp_j
            dsimp [falsifiesBracketAxiom]; simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and]
            left; left; right; refine ⟨i, ?_⟩; rw [hρi]; dsimp only; rw [hp_i, hρj]; simp [hne_ptr]
        · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h; obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi
          split_ifs at hj with hlt; swap; · cases hj
          obtain ⟨bp, hbp, heq⟩ := List.mem_map.mp hj
          have hnotm : isMatchingPairKind bp.1 bp.2 = false := by simpa using (List.mem_filter.mp hbp).2
          rw [← heq] at hparts; obtain ⟨σi, hρi, hf_i⟩ := hparts _ List.mem_cons_self
          obtain ⟨σj, hρj, hf_j⟩ := hparts _ (List.mem_cons_of_mem _ List.mem_cons_self)
          obtain ⟨hk1, hp1⟩ := (encBit_testBit_symPat σi bp.1 j).mp ((maskOfPattern_evalBits_eq_false _ _).mp hf_i)
          obtain ⟨hk2, _⟩ := (encBit_testBit_symPat σj bp.2 i).mp ((maskOfPattern_evalBits_eq_false _ _).mp hf_j)
          dsimp [falsifiesBracketAxiom]; simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and]
          left; left; right; refine ⟨i, ?_⟩; rw [hρi]; dsimp only; rw [hp1, hρj]
          dsimp; rw [hk1, hk2, hnotm]; simp [hlt]
        · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h; obtain ⟨i', _, hi'⟩ := List.mem_flatMap.mp hi
          obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi'; obtain ⟨j', _, hj'⟩ := List.mem_filterMap.mp hj
          split_ifs at hj' with hord; rw [← Option.some.inj hj'] at hparts
          obtain ⟨σi, hρi, hf_i⟩ := hparts _ List.mem_cons_self
          obtain ⟨σi', hρi', hf_i'⟩ := hparts _ (List.mem_cons_of_mem _ List.mem_cons_self)
          obtain ⟨σj, hρj, hf_j⟩ := hparts _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          obtain ⟨σj', hρj', hf_j'⟩ := hparts _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          have pi := (encBit_testBit_ptrPat σi j).mp ((maskOfPattern_evalBits_eq_false _ _).mp hf_i)
          have pi' := (encBit_testBit_ptrPat σi' j').mp ((maskOfPattern_evalBits_eq_false _ _).mp hf_i')
          have pj := (encBit_testBit_ptrPat σj i).mp ((maskOfPattern_evalBits_eq_false _ _).mp hf_j)
          have pj' := (encBit_testBit_ptrPat σj' i').mp ((maskOfPattern_evalBits_eq_false _ _).mp hf_j')
          dsimp [falsifiesBracketAxiom]; simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and]
          left; right; refine ⟨i, ?_⟩; rw [hρi]; dsimp only; rw [pi, hρj]; dsimp only; rw [pj]
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_self_eq_true, and_true,
            List.any_eq_true, List.mem_finRange, true_and]
          refine ⟨hord.1.trans hord.2.1, i', ?_⟩; rw [hρi']; dsimp only; rw [pi', hρj']; dsimp only
          rw [pj']; simp [hord.1, hord.2.1, hord.2.2]
        · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h; split_ifs at hi with hnext; swap; · simp at hi
          obtain ⟨bp, hbp, heq⟩ := List.mem_map.mp hi
          have hforb : isForbiddenAdjKind bp.1 bp.2 = true := (List.mem_filter.mp hbp).2
          rw [← heq] at hparts; obtain ⟨σ1, hρ1, hf_1⟩ := hparts _ List.mem_cons_self
          obtain ⟨σ2, hρ2, hf_2⟩ := hparts _ (List.mem_cons_of_mem _ List.mem_cons_self)
          have hk1 := (encBit_testBit_kindPat σ1 bp.1).mp ((maskOfPattern_evalBits_eq_false _ _).mp hf_1)
          have hk2 := (encBit_testBit_kindPat σ2 bp.2).mp ((maskOfPattern_evalBits_eq_false _ _).mp hf_2)
          dsimp [falsifiesBracketAxiom]; simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and]
          right; exact ⟨i, by simp only [hnext, ↓reduceDIte, hρ1, hρ2, hk1, hk2, hforb]⟩
  · have hlit := hf _ List.mem_cons_self; dsimp [evalBrLitPartial] at hlit
    rw [finToExtVar_brVar] at hlit; dsimp [evalExtVarPartial, evalSingleMaskPartial] at hlit
    have hnt : (SingleMask.empty n).isTaut = false := by simp [SingleMask.isTaut, SingleMask.empty]
    have he : (SingleMask.empty n).isEmpty = true := by simp [SingleMask.isEmpty, SingleMask.empty]
    cases hρ : ρ i with
    | some σ => rw [hρ] at hlit; dsimp [SingleMask.evalSym] at hlit
                rw [singleMask_evalBits_of_isEmpty _ he] at hlit; cases hlit
    | none => rw [hρ] at hlit; simp [hnt, he] at hlit
  · have hnone_imp : ∀ b : Bool, evalSingleMaskPartial ρ i (SingleMask.singleton k true) = some b → ρ i ≠ none := by
      intro b hb hρ; dsimp [evalSingleMaskPartial] at hb; rw [hρ] at hb
      simp [SingleMask.isTaut, SingleMask.isEmpty, SingleMask.singleton] at hb
    rcases List.mem_cons.mp hbit with rfl | hbit2
    · have h1 := evalBrLitPartial_false_var hf List.mem_cons_self
      have h2 := evalBrLitPartial_false_var hf (List.mem_cons_of_mem _ List.mem_cons_self)
      dsimp only [evalExtVarPartial] at h1 h2
      cases hρ : ρ i with | none => exact absurd hρ (hnone_imp false h1) | some σ =>
        dsimp only [evalSingleMaskPartial] at h1 h2; rw [hρ] at h1 h2
        cases hb : encBit σ k <;> [have := (singleMask_singleton_evalSym_iff σ k false).mpr hb;
          have := (singleMask_singleton_evalSym_iff σ k true).mpr hb] <;> simp_all
    · rcases List.mem_singleton.mp hbit2 with rfl
      have h1 := evalBrLitPartial_false_var hf List.mem_cons_self
      have h2 := evalBrLitPartial_false_var hf (List.mem_cons_of_mem _ List.mem_cons_self)
      dsimp only [evalExtVarPartial] at h1 h2
      cases hρ : ρ i with | none => exact absurd hρ (hnone_imp true h1) | some σ =>
        dsimp only [evalSingleMaskPartial] at h1 h2; rw [hρ] at h1 h2
        have e1 := (singleMask_singleton_evalSym_iff σ k true).mp (by simpa using h1)
        have e2 := (singleMask_singleton_evalSym_iff σ k false).mp (by simpa using h2); rw [e1] at e2; cases e2
  · obtain ⟨himp1, himp2, himp3⟩ := evalSingleMaskPartial_union_imp ρ i m₁ m₂
    rcases List.mem_cons.mp hunion with rfl | hunion2
    · exact False.elim (himp1 ⟨evalBrLitPartial_false_var hf List.mem_cons_self,
        evalBrLitPartial_false_var hf (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
    · rcases List.mem_cons.mp hunion2 with rfl | hunion3
      · exact False.elim (himp2 ⟨evalBrLitPartial_false_var hf List.mem_cons_self,
          evalBrLitPartial_false_var hf (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
      · rcases List.mem_singleton.mp hunion3 with rfl
        exact False.elim (himp3 ⟨evalBrLitPartial_false_var hf List.mem_cons_self,
          evalBrLitPartial_false_var hf (List.mem_cons_of_mem _ List.mem_cons_self),
          evalBrLitPartial_false_var hf (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩)
  · cases hrem1 : (wideAxAt n idx).parts.drop stage.val with
    | nil =>
        rw [hrem1] at hsplit; rcases List.mem_singleton.mp hsplit with rfl
        have h1 := evalBrLitPartial_false_var hf List.mem_cons_self
        have he : evalExtVarPartial ρ (.axSuffix idx stage) = some false := by
          simp [evalExtVarPartial, evalMaskPartsPartial, hrem1]
        rw [he] at h1; cases h1
    | cons p1 tl1 =>
        rcases p1 with ⟨i, m⟩; cases hrem2 : tl1 with
        | nil =>
            have hdrop : (wideAxAt n idx).parts.drop stage.val = [(i, m)] := by rw [hrem1, hrem2]
            rw [hdrop] at hsplit; dsimp only at hsplit
            have hsame : evalExtVarPartial ρ (.axSuffix idx stage) = evalExtVarPartial ρ (.single i m) := by
              simp only [evalExtVarPartial, hdrop, evalMaskPartsPartial]
              cases evalSingleMaskPartial ρ i m with | none => rfl | some b => cases b <;> rfl
            rcases List.mem_cons.mp hsplit with rfl | hsplit2 <;> [skip; rcases List.mem_singleton.mp hsplit2 with rfl]
            · have h1 := evalBrLitPartial_false_var hf List.mem_cons_self
              have h2 := evalBrLitPartial_false_var hf (List.mem_cons_of_mem _ List.mem_cons_self)
              rw [hsame] at h1; rw [h1] at h2; cases h2
            · have h1 := evalBrLitPartial_false_var hf List.mem_cons_self
              have h2 := evalBrLitPartial_false_var hf (List.mem_cons_of_mem _ List.mem_cons_self)
              rw [hsame] at h2; rw [h1] at h2; cases h2
        | cons p2 ps =>
            have hrem3 : (wideAxAt n idx).parts.drop stage.val = (i, m) :: p2 :: ps := by rw [hrem1, hrem2]
            rw [hrem3] at hsplit; dsimp only at hsplit; split_ifs at hsplit with hnext; swap; · cases hsplit
            have hdrop_next : (wideAxAt n idx).parts.drop (stage.val + 1) = p2 :: ps := by
              rw [← List.drop_drop, hrem3]; rfl
            have hrel : evalExtVarPartial ρ (.axSuffix idx stage) = optBoolOr (evalExtVarPartial ρ (.single i m))
                (evalExtVarPartial ρ (.axSuffix idx ⟨stage.val + 1, hnext⟩)) := by
              simp [evalExtVarPartial, evalMaskPartsPartial, hrem3, hdrop_next]
            rcases List.mem_cons.mp hsplit with rfl | hsplit2 <;>
              [skip; rcases List.mem_cons.mp hsplit2 with rfl | hsplit3]
            · have h1 := evalBrLitPartial_false_var hf List.mem_cons_self
              have h2 := evalBrLitPartial_false_var hf (List.mem_cons_of_mem _ List.mem_cons_self)
              rw [hrel] at h2; have := (optBoolOr_eq_false_iff _ _).mp h2; rw [h1] at this; cases this.1
            · have h1 := evalBrLitPartial_false_var hf List.mem_cons_self
              have h2 := evalBrLitPartial_false_var hf (List.mem_cons_of_mem _ List.mem_cons_self)
              rw [hrel] at h2; have := (optBoolOr_eq_false_iff _ _).mp h2; rw [h1] at this; cases this.2
            · rcases List.mem_singleton.mp hsplit3 with rfl
              have h1 := evalBrLitPartial_false_var hf List.mem_cons_self
              have h2 := evalBrLitPartial_false_var hf (List.mem_cons_of_mem _ List.mem_cons_self)
              have hN := evalBrLitPartial_false_var hf
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              rw [hrel] at h1; rcases (optBoolOr_eq_true_iff _ _).mp h1 with hSt | hNt <;>
                [rw [h2] at hSt; rw [hN] at hNt] <;> cases ‹_›

/-- Query all unfixed positions in `qs` under `ρ`, then continue with `cont`. -/
def queryListProver {n : Nat} (ρ : BracketPartial n) :
    List (Fin n) → (BracketPartial n → BracketProver n) → BracketProver n
  | [], cont => cont ρ
  | i :: rest, cont => match ρ i with
      | some _ => queryListProver ρ rest cont
      | none => .query i fun σ => queryListProver (setPartial ρ i σ) rest cont
private theorem dagResProof_clause_width_le {n : Nat} {cnf : CNF n} (π : DAGResProof cnf)
    {k : Nat} (hk : k < π.steps.length) : clauseWidth (π.steps[k]'hk).clause ≤ π.width :=
  clauseWidth_le_dagStepsWidth (List.getElem_mem hk)
private theorem dagStepsValid_at {n : Nat} {cnf : CNF n} (steps : List (DAGResStep n))
    (hval : dagStepsValid cnf [] steps = true) {k : Nat} (hk : k < steps.length) :
    (steps[k]'hk).isValid cnf ((steps.take k).map DAGResStep.clause) = true := by
  suffices h : ∀ (ss : List (DAGResStep n)) (prev : List (Clause n)) (k : Nat)
      (hk : k < ss.length), dagStepsValid cnf prev ss = true →
      (ss[k]'hk).isValid cnf (prev ++ (ss.take k).map DAGResStep.clause) = true by
    simpa using h steps [] k hk hval
  intro ss; induction ss with | nil => intro _ k hk; simp at hk | cons s ss ih =>
    intro prev k hk hv; simp only [dagStepsValid, Bool.and_eq_true] at hv
    cases k with | zero => simpa using hv.1 | succ k' =>
      have hk' : k' < ss.length := by simp at hk; omega
      simpa [List.take_succ_cons, List.map_cons, List.append_assoc] using ih (prev ++ [s.clause]) k' hk' hv.2
private theorem dagStepsDepths_at_eq {n : Nat} (steps : List (DAGResStep n)) {k : Nat} (hk : k < steps.length) :
    (dagStepsDepths steps).getD k 0 = dagStepDepth (dagStepsDepths (steps.take k)) (steps[k]'hk) := by
  let ds := dagStepsDepths steps; have hlt : k < ds.length := by dsimp only [ds]; rw [dagStepsDepths_length]; exact hk
  have hget := dagStepsDepths_getElem? steps k hk; change ds.getD k 0 = _; rw [List.getD_eq_getElem ds 0 hlt]
  have heq : ds[k]? = some (ds[k]'hlt) := List.getElem?_eq_getElem hlt; rw [heq] at hget; exact Option.some.inj hget
private theorem dagStepsDepths_append_aux_local {n : Nat} (ss : List (DAGResStep n)) (init : List Nat) :
    (dagStepsDepthsFrom init ss).length = init.length + ss.length ∧
    ∀ j < init.length, getElem? (dagStepsDepthsFrom init ss) j = getElem? init j := by
  induction ss generalizing init with | nil => exact ⟨rfl, fun _ _ => rfl⟩ | cons s ss ih =>
    simp only [dagStepsDepthsFrom, List.foldl_cons, List.length_cons]
    have hsub := ih (init ++ [dagStepDepth init s]); dsimp only [dagStepsDepthsFrom] at hsub
    refine ⟨by rw [hsub.1, List.length_append, List.length_singleton]; omega, fun j hj => ?_⟩
    rw [hsub.2 j (by rw [List.length_append, List.length_singleton]; omega), List.getElem?_append_left hj]
private theorem dagStepsDepths_take_eq {n : Nat} (steps : List (DAGResStep n))
    {k j : Nat} (hj : j < k) (hk : k ≤ steps.length) :
    (dagStepsDepths (steps.take k)).getD j 0 = (dagStepsDepths steps).getD j 0 := by
  suffices h : ∀ (ss : List (DAGResStep n)) (init : List Nat) (k j : Nat), j < init.length + k →
      k ≤ ss.length → (dagStepsDepthsFrom init (ss.take k)).getD j 0 = (dagStepsDepthsFrom init ss).getD j 0 from
    h steps [] k j (by simpa using hj) hk
  intro ss; induction ss with
  | nil => intro init k j _ hk0; simp only [List.length_nil] at hk0; cases Nat.le_zero.mp hk0; rfl
  | cons s ss ih =>
      intro init k j hj hk; cases k with
      | zero =>
          simp only [Nat.add_zero] at hj; let init' := init ++ [dagStepDepth init s]
          have hsub := dagStepsDepths_append_aux_local ss init'; have hj' : j < init'.length := by simp [init']; omega
          have hj_out : j < (dagStepsDepthsFrom init' ss).length := by rw [hsub.1]; omega
          change init.getD j 0 = (dagStepsDepthsFrom init' ss).getD j 0
          rw [List.getD_eq_getElem init 0 hj, List.getD_eq_getElem (dagStepsDepthsFrom init' ss) 0 hj_out]
          have hopt := hsub.2 j hj'; let rhs := dagStepsDepthsFrom init' ss
          have h1 : rhs[j]? = some (rhs[j]'hj_out) := List.getElem?_eq_getElem hj_out
          have h2 : init'[j]? = some (init[j]'hj) := by
            dsimp only [init']; rw [List.getElem?_append_left hj]; exact List.getElem?_eq_getElem hj
          change rhs[j]? = init'[j]? at hopt; rw [h1, h2] at hopt; exact (Option.some.inj hopt).symm
      | succ k' =>
          simp only [List.take_succ_cons, dagStepsDepthsFrom, List.foldl_cons]
          exact ih (init ++ [dagStepDepth init s]) k' j (by simp; omega) (by simp at hk; omega)

/-- Recursive prover strategy walking backwards along `π : DAGResProof (brCNF n)` from step `k`,
querying at most `4` indices per resolution pivot and keeping `≤ 4 * π.width` indices active. -/
def dagResStepToProver {n : Nat} (π : DAGResProof (brCNF n)) (k : Nat)
    (hk : k < π.steps.length) (ρ : BracketPartial n) : BracketProver n :=
  match π.steps[k]'hk with
  | .axiomClause _ => .done
  | .weaken idx _ =>
      if hidx : idx < k then
        let c₀ := (π.steps[idx]'(Nat.lt_trans hidx hk)).clause
        .forget (brClauseIndices c₀)
          (dagResStepToProver π idx (Nat.lt_trans hidx hk) (restrictPartial ρ (brClauseIndices c₀)))
      else .done
  | .resolve v iL iR _ =>
      if hL : iL < k then if hR : iR < k then
        queryListProver ρ (extVarIndices (finToExtVar v)) fun ρ' =>
          match evalExtVarPartial ρ' (finToExtVar v) with
          | some true => let cR := (π.steps[iR]'(Nat.lt_trans hR hk)).clause
              .forget (brClauseIndices cR)
                (dagResStepToProver π iR (Nat.lt_trans hR hk) (restrictPartial ρ' (brClauseIndices cR)))
          | _ => let cL := (π.steps[iL]'(Nat.lt_trans hL hk)).clause
              .forget (brClauseIndices cL)
                (dagResStepToProver π iL (Nat.lt_trans hL hk) (restrictPartial ρ' (brClauseIndices cL)))
      else .done else .done
termination_by k
private theorem list_getLastD_eq_getElem_of_pos (xs : List Nat) (d : Nat)
    (hpos : 0 < xs.length) : xs.getLastD d = xs[xs.length - 1] := by
  induction xs generalizing d with | nil => simp at hpos | cons x xs ih => cases xs with
  | nil => rfl | cons y ys =>
      let tail := y :: ys; let full := x :: tail; have hpos' : 0 < tail.length := by simp [tail]
      have hstep := ih x hpos'; show full.getLastD d = full[full.length - 1]
      have helem : full[full.length - 1] = tail[tail.length - 1]'(Nat.sub_lt hpos' Nat.one_pos) := by simp [full, tail]
      exact (rfl : full.getLastD d = tail.getLastD x).trans (hstep.trans helem.symm)

/-- Universal winning invariant for `BracketProver n`: starting from `ρ`, every possible adversary
response branch terminates won within `R` rounds while keeping `partialSize ≤ M` at every state. -/
def ProverForcesWin (n M : Nat) : Nat → BracketProver n → BracketPartial n → Prop
  | 0, .done, ρ => falsifiesBracketAxiom ρ = true ∧ partialSize ρ ≤ M
  | _ + 1, .done, ρ => falsifiesBracketAxiom ρ = true ∧ partialSize ρ ≤ M
  | 0, .forget _ _, _ => False
  | rds + 1, .forget keep next, ρ => partialSize ρ ≤ M ∧ ProverForcesWin n M rds next (restrictPartial ρ keep)
  | 0, .query _ _, _ => False
  | rds + 1, .query i resp, ρ =>
      partialSize ρ ≤ M ∧ ∀ σ : BracketSym n,
        partialSize (setPartial ρ i σ) ≤ M ∧ ProverForcesWin n M rds (resp σ) (setPartial ρ i σ)
private theorem proverForcesWin_done {n M R : Nat} {ρ : BracketPartial n}
    (hf : falsifiesBracketAxiom ρ = true) (hsz : partialSize ρ ≤ M) :
    ProverForcesWin n M R .done ρ := by cases R <;> exact ⟨hf, hsz⟩
private theorem proverForcesWin_done_elim {n M R : Nat} {ρ : BracketPartial n} (h : ProverForcesWin n M R .done ρ) :
    falsifiesBracketAxiom ρ = true ∧ partialSize ρ ≤ M := by cases R <;> exact h

/-- Monotonicity of `ProverForcesWin` in the round budget `R₁ ≤ R₂`. -/
theorem proverForcesWin_mono {n M R₁ R₂ : Nat} {P : BracketProver n} {ρ : BracketPartial n}
    (hle : R₁ ≤ R₂) (h : ProverForcesWin n M R₁ P ρ) : ProverForcesWin n M R₂ P ρ := by
  induction R₁ generalizing R₂ P ρ with
  | zero => cases P with
    | done => exact proverForcesWin_done (proverForcesWin_done_elim h).1 (proverForcesWin_done_elim h).2
    | forget _ _ | query _ _ => exact False.elim h
  | succ r₁ ih => cases R₂ with | zero => omega | succ r₂ => cases P with
    | done => exact h
    | forget _ _ => exact ⟨h.1, ih (by omega) h.2⟩
    | query _ _ => exact ⟨h.1, fun σ => ⟨(h.2 σ).1, ih (by omega) (h.2 σ).2⟩⟩
private theorem queryListProver_forcesWin {n : Nat} (R M : Nat)
    (ρ : BracketPartial n) (qs : List (Fin n)) (cont : BracketPartial n → BracketProver n)
    (hcont : ∀ ρ' : BracketPartial n, PartialExtends ρ ρ' → (∀ i ∈ qs, (ρ' i).isSome = true) →
      partialSize ρ' ≤ partialSize ρ + qs.length → ProverForcesWin n M R (cont ρ') ρ')
    (hmem : partialSize ρ + qs.length ≤ M) : ProverForcesWin n M (R + qs.length) (queryListProver ρ qs cont) ρ := by
  induction qs generalizing ρ with
  | nil => exact hcont ρ (fun _ _ h => h) (fun _ h => by cases h) (by simp)
  | cons i rest ih =>
      dsimp only [queryListProver]; cases hρi : ρ i with
      | some σ₀ =>
          have hc := ih ρ (fun ρ' hext hrest hsz => hcont ρ' hext (fun j hj => by
            rcases List.mem_cons.mp hj with rfl | hj' <;> [simp [hext j σ₀ hρi]; exact hrest j hj'])
            (by simp only [List.length_cons]; omega)) (by simp only [List.length_cons] at hmem; omega)
          exact proverForcesWin_mono (by simp only [List.length_cons]; omega) hc
      | none =>
          dsimp only [ProverForcesWin]; simp only [List.length_cons] at hmem ⊢; refine ⟨by omega, fun σ => ?_⟩
          let ρ₁ := setPartial ρ i σ
          have hext1 := partialExtends_setPartial ρ i σ hρi; have hsz1 := partialSize_setPartial_le ρ i σ
          have hrec := ih ρ₁ (fun ρ' hext2 hrest hsz2 => hcont ρ' (fun a τ ha => hext2 a τ (hext1 a τ ha))
            (fun j hj => by
              rcases List.mem_cons.mp hj with rfl | hj'
              · have hρ₁ : ρ₁ j = some σ := by simp [ρ₁, setPartial]
                simp [hext2 j σ hρ₁]
              · exact hrest j hj')
            (by simp only [List.length_cons]; dsimp only [ρ₁] at hsz2; omega)) (by dsimp only [ρ₁]; omega)
          dsimp only [ρ₁] at hrec; exact ⟨by omega, hrec⟩
private theorem dagResStepToProver_forcesWin {n : Nat} (π : DAGResProof (brCNF n))
    (k : Nat) (hk : k < π.steps.length) (ρ : BracketPartial n)
    (hfal : brClauseFalsified ρ (π.steps[k]'hk).clause) (hsz : partialSize ρ ≤ 4 * π.width) :
    ProverForcesWin n (4 * π.width + 4) (5 * (dagStepsDepths π.steps).getD k 0) (dagResStepToProver π k hk ρ) ρ := by
  induction k using Nat.strong_induction_on generalizing ρ with
  | h k ih =>
      have hv := dagStepsValid_at π.steps π.valid hk; have hdepth_eq := dagStepsDepths_at_eq π.steps hk
      rw [dagResStepToProver.eq_1]; let prevC := (π.steps.take k).map DAGResStep.clause
      have hprev_eq : ∀ idx (hidx : idx < k) (hlt : idx < π.steps.length) cb
          (hget : prevC[idx]? = some cb), cb = (π.steps[idx]'hlt).clause := fun idx hidx hlt cb hget => by
        have hp : prevC[idx]? = some (π.steps[idx]'hlt).clause := by
          dsimp only [prevC]; rw [List.getElem?_map, List.getElem?_take_of_lt hidx, List.getElem?_eq_getElem hlt]; rfl
        rw [hget] at hp; exact Option.some.inj hp
      cases hs : π.steps[k]'hk with
      | axiomClause c =>
          dsimp only [DAGResStep.isValid] at hv; rw [hs] at hv hfal
          exact proverForcesWin_done (brCNF_axiom_falsified_implies ρ (of_decide_eq_true hv) hfal) (by omega)
      | weaken idx c =>
          rw [hs] at hv hfal; dsimp only [DAGResStep.isValid] at hv
          cases hget : prevC[idx]? with | none => rw [hget] at hv; simp at hv | some c₀ =>
            rw [hget] at hv
            have hidx : idx < k := by
              have hlt := (List.getElem?_eq_some_iff.mp hget).1
              simp only [prevC, List.length_map, List.length_take] at hlt; omega
            have hlt_idx : idx < π.steps.length := Nat.lt_trans hidx hk
            have hc₀_eq := hprev_eq idx hidx hlt_idx c₀ hget
            have hsub : ∀ l ∈ c₀, l ∈ c := fun l hl => of_decide_eq_true ((List.all_eq_true.mp hv) l hl)
            have hfal_c₀ : brClauseFalsified ρ (π.steps[idx]'hlt_idx).clause :=
              fun l hl => hfal l (hsub l (by rw [hc₀_eq]; exact hl))
            let ρ₁ := restrictPartial ρ (brClauseIndices c₀)
            have hfal₁ : brClauseFalsified ρ₁ (π.steps[idx]'hlt_idx).clause := by
              rw [← hc₀_eq]; exact (brClauseFalsified_restrict ρ c₀).mpr (by rw [hc₀_eq]; exact hfal_c₀)
            have hsz₁ : partialSize ρ₁ ≤ 4 * π.width := by
              have h1 := partialSize_restrictPartial_le ρ (brClauseIndices c₀)
              have h2 := brClauseIndices_length_le c₀
              have h3 : clauseWidth c₀ ≤ π.width := by rw [hc₀_eq]; exact dagResProof_clause_width_le π hlt_idx
              dsimp only [ρ₁]; omega
            have hrec := ih idx hidx hlt_idx ρ₁ hfal₁ hsz₁
            have hd_k : (dagStepsDepths π.steps).getD k 0 = (dagStepsDepths π.steps).getD idx 0 + 1 := by
              rw [hdepth_eq, hs]; dsimp only [dagStepDepth]; rw [dagStepsDepths_take_eq π.steps hidx (Nat.le_of_lt hk)]
            simp only [hidx, ↓reduceDIte, ← hc₀_eq]
            rw [hd_k, show 5 * ((dagStepsDepths π.steps).getD idx 0 + 1) =
              (5 * (dagStepsDepths π.steps).getD idx 0 + 4) + 1 by omega]
            exact ⟨by omega, proverForcesWin_mono (by omega) hrec⟩
      | resolve v iL iR c =>
          rw [hs] at hv hfal; dsimp only [DAGResStep.isValid] at hv
          cases hLget : prevC[iL]? with | none => rw [hLget] at hv; simp at hv | some cL =>
            cases hRget : prevC[iR]? with | none => rw [hLget, hRget] at hv; simp at hv | some cR =>
              rw [hLget, hRget] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hv
              obtain ⟨⟨⟨hvL, hvR⟩, hsubL⟩, hsubR⟩ := hv
              have hL : iL < k := by have hlt := (List.getElem?_eq_some_iff.mp hLget).1; simp [prevC] at hlt; omega
              have hR : iR < k := by have hlt := (List.getElem?_eq_some_iff.mp hRget).1; simp [prevC] at hlt; omega
              have hltL : iL < π.steps.length := Nat.lt_trans hL hk
              have hltR : iR < π.steps.length := Nat.lt_trans hR hk
              have hcL_eq := hprev_eq iL hL hltL cL hLget; have hcR_eq := hprev_eq iR hR hltR cR hRget
              have hd_k : (dagStepsDepths π.steps).getD k 0 =
                  max ((dagStepsDepths π.steps).getD iL 0) ((dagStepsDepths π.steps).getD iR 0) + 1 := by
                rw [hdepth_eq, hs]; dsimp only [dagStepDepth]
                rw [dagStepsDepths_take_eq π.steps hL (Nat.le_of_lt hk),
                  dagStepsDepths_take_eq π.steps hR (Nat.le_of_lt hk)]
              let qs := extVarIndices (finToExtVar v); have hqs_len : qs.length ≤ 4 := extVarIndices_length_le _
              let Rchild := 1 + 5 * max ((dagStepsDepths π.steps).getD iL 0) ((dagStepsDepths π.steps).getD iR 0)
              let cont : BracketPartial n → BracketProver n := fun ρ' =>
                match evalExtVarPartial ρ' (finToExtVar v) with
                | some true => .forget (brClauseIndices cR)
                    (dagResStepToProver π iR hltR (restrictPartial ρ' (brClauseIndices cR)))
                | _ => .forget (brClauseIndices cL)
                    (dagResStepToProver π iL hltL (restrictPartial ρ' (brClauseIndices cL)))
              have hcont : ∀ ρ' : BracketPartial n, PartialExtends ρ ρ' →
                  (∀ i ∈ qs, (ρ' i).isSome = true) → partialSize ρ' ≤ partialSize ρ + qs.length →
                  ProverForcesWin n (4 * π.width + 4) Rchild (cont ρ') ρ' := by
                intro ρ' hext hcov hsz'; obtain ⟨bv, hbv⟩ := evalExtVarPartial_determined ρ' (finToExtVar v) hcov
                have hfal'_c : brClauseFalsified ρ' c := brClauseFalsified_mono hext hfal
                have hstep : ∀ {ib : Nat} (hb : ib < k) (hltb : ib < π.steps.length) (cb : Clause (brNumVars n))
                    (hceq : cb = (π.steps[ib]'hltb).clause) (hfb : brClauseFalsified ρ' cb)
                    (hd_le : (dagStepsDepths π.steps).getD ib 0 ≤
                      max ((dagStepsDepths π.steps).getD iL 0) ((dagStepsDepths π.steps).getD iR 0)),
                    ProverForcesWin n (4 * π.width + 4) Rchild (.forget (brClauseIndices cb)
                      (dagResStepToProver π ib hltb (restrictPartial ρ' (brClauseIndices cb)))) ρ' := by
                  intro ib hb hltb cb hceq hfb hd_le
                  have hsz₁ : partialSize (restrictPartial ρ' (brClauseIndices cb)) ≤ 4 * π.width := by
                    have h1 := partialSize_restrictPartial_le ρ' (brClauseIndices cb)
                    have h2 := brClauseIndices_length_le cb
                    have h3 : clauseWidth cb ≤ π.width := by rw [hceq]; exact dagResProof_clause_width_le π hltb
                    omega
                  have hrec := ih ib hb hltb (restrictPartial ρ' (brClauseIndices cb))
                    (by rw [← hceq]; exact (brClauseFalsified_restrict ρ' cb).mpr hfb) hsz₁
                  rw [show Rchild = 5 * max ((dagStepsDepths π.steps).getD iL 0)
                    ((dagStepsDepths π.steps).getD iR 0) + 1 by dsimp only [Rchild]; omega]
                  exact ⟨by omega, proverForcesWin_mono (by omega) hrec⟩
                cases bv with
                | true => dsimp only [cont]; rw [hbv]; exact hstep hR hltR cR hcR_eq (fun l hl =>
                    (hsubR l hl).elim (fun h => h ▸ by simp [evalBrLitPartial, hbv]) (hfal'_c l)) (le_max_right _ _)
                | false => dsimp only [cont]; rw [hbv]; exact hstep hL hltL cL hcL_eq (fun l hl =>
                    (hsubL l hl).elim (fun h => h ▸ by simp [evalBrLitPartial, hbv]) (hfal'_c l)) (le_max_left _ _)
              have hq := queryListProver_forcesWin Rchild (4 * π.width + 4) ρ qs cont hcont (by omega)
              simp only [hL, hR, ↓reduceDIte]
              have hcont_eq : (fun ρ' => match evalExtVarPartial ρ' (finToExtVar v) with
                  | some true => BracketProver.forget (brClauseIndices (π.steps[iR]'hltR).clause)
                      (dagResStepToProver π iR hltR (restrictPartial ρ' (brClauseIndices (π.steps[iR]'hltR).clause)))
                  | _ => BracketProver.forget (brClauseIndices (π.steps[iL]'hltL).clause)
                      (dagResStepToProver π iL hltL (restrictPartial ρ' (brClauseIndices (π.steps[iL]'hltL).clause)))) =
                  cont := by funext ρ'; simp only [cont, hcR_eq, hcL_eq]
              rw [hcont_eq]; exact proverForcesWin_mono (by dsimp only [Rchild]; omega) hq

/-- Every `π : DAGResProof (brCNF n)` forces a win in `ProverForcesWin` within `5 * π.depth` rounds
and memory bound `4 * π.width + 4`. -/
theorem dagResProof_proverForcesWin {n : Nat} (π : DAGResProof (brCNF n)) :
    ∃ P : BracketProver n, ProverForcesWin n (4 * π.width + 4) (5 * π.depth) P (emptyPartial n) := by
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  let kLast := π.steps.length - 1; have hkLast : kLast < π.steps.length := Nat.sub_lt hpos Nat.one_pos
  have hlast_nil : (π.steps[kLast]'hkLast).clause = [] := by
    have heq := π.last_nil; rw [List.getLast_eq_getElem π.nonempty] at heq; exact heq
  have hdepth_last : (dagStepsDepths π.steps).getD kLast 0 = π.depth := by
    have hpos_d : 0 < (dagStepsDepths π.steps).length := by rw [dagStepsDepths_length]; exact hpos
    show (dagStepsDepths π.steps).getD kLast 0 = (dagStepsDepths π.steps).getLastD 0
    rw [list_getLastD_eq_getElem_of_pos _ 0 hpos_d,
      List.getD_eq_getElem _ 0 (by rw [dagStepsDepths_length]; exact hkLast)]
    simp only [kLast, dagStepsDepths_length]
  refine ⟨dagResStepToProver π kLast hkLast (emptyPartial n), ?_⟩
  have hfal0 : brClauseFalsified (emptyPartial n) (π.steps[kLast]'hkLast).clause := by
    rw [hlast_nil]; intro _ h; cases h
  have hsz0 : partialSize (emptyPartial n) = 0 := by dsimp only [partialSize, partialSupport, emptyPartial]; simp
  have hres := dagResStepToProver_forcesWin π kLast hkLast (emptyPartial n) hfal0 (by omega)
  rwa [hdepth_last] at hres

/-- Any prover winning in `ProverForcesWin n M R P ρ` defeats every `BracketAdversary n` in
`runBracketGame` within `R` rounds and peak memory `M`. -/
theorem proverForcesWin_runBracketGame {n M : Nat} (adv : BracketAdversary n) :
    ∀ (R : Nat) (P : BracketProver n) (ρ : BracketPartial n), ProverForcesWin n M R P ρ →
      let res := runBracketGame adv P ρ; res.2.2 = true ∧ res.1 ≤ R ∧ res.2.1 ≤ M
  | 0, .done, ρ, h => by dsimp only [ProverForcesWin] at h; exact ⟨h.1, Nat.zero_le 0, h.2⟩
  | 0, .forget _ _, _, h | 0, .query _ _, _, h => False.elim h
  | rds + 1, .done, ρ, h => by dsimp only [ProverForcesWin] at h; exact ⟨h.1, Nat.zero_le _, h.2⟩
  | rds + 1, .forget keep next, ρ, h => by
      dsimp only [ProverForcesWin] at h
      have hrec := proverForcesWin_runBracketGame adv rds next (restrictPartial ρ keep) h.2
      dsimp only [runBracketGame] at hrec ⊢; exact ⟨hrec.1, Nat.succ_le_succ hrec.2.1, Nat.max_le.mpr ⟨h.1, hrec.2.2⟩⟩
  | rds + 1, .query i resp, ρ, h => by
      dsimp only [ProverForcesWin] at h; let σ := adv ρ i; have hσ := h.2 σ
      have hrec := proverForcesWin_runBracketGame adv rds (resp σ) (setPartial ρ i σ) hσ.2
      dsimp only [runBracketGame] at hrec ⊢
      exact ⟨hrec.1, Nat.succ_le_succ hrec.2.1, Nat.max_le.mpr ⟨h.1, Nat.max_le.mpr ⟨hσ.1, hrec.2.2⟩⟩⟩

/-- Proposition 6 (`dagResProof_to_prover`): every `π : DAGResProof (brCNF n)` yields a
winning `BracketProver n` playing in `≤ 5 * π.depth` rounds and peak memory `≤ 4 * π.width + 4`
indices (100% choice-free). -/
theorem dagResProof_to_prover {n : Nat} (π : DAGResProof (brCNF n)) :
    ∃ P : BracketProver n, ProverWinsBounded n (5 * π.depth) (4 * π.width + 4) P := by
  obtain ⟨P, hP⟩ := dagResProof_proverForcesWin π
  exact ⟨P, fun adv => proverForcesWin_runBracketGame adv (5 * π.depth) P (emptyPartial n) hP⟩

/-! ## Section 2: Containers, `HasStrongBuffer`, & `Move` -/

/-- Two bracket pairs have disjoint covered index intervals `[l, r]`. -/
def pairsDisjoint {n : Nat} (p q : BracketPair n) : Prop := p.r.val < q.l.val ∨ q.r.val < p.l.val
private theorem pairsDisjoint_symm {n : Nat} {p q : BracketPair n} (h : pairsDisjoint p q) : pairsDisjoint q p := h.symm
private theorem pairsDisjoint_not_both_covers {n : Nat} {p q : BracketPair n}
    (hd : pairsDisjoint p q) (i : Fin n) (hp : p.covers i = true) : q.covers i = false := by
  dsimp only [BracketPair.covers] at hp ⊢; rw [decide_eq_true_eq] at hp; rw [decide_eq_false_iff_not]
  intro hq; rcases hd with h | h <;> omega

/-- A list of bracket pairs is top-level (pairwise disjoint covered intervals). -/
def TopLevelPairs {n : Nat} (ps : List (BracketPair n)) : Prop := ps.Pairwise pairsDisjoint
private theorem topLevelPairs_nodup {n : Nat} {ps : List (BracketPair n)} (ht : TopLevelPairs ps) : ps.Nodup := by
  refine List.Pairwise.imp ?_ ht; intro a _ hd heq; subst heq; have := a.hle; rcases hd with h | h <;> omega
private theorem topLevelPairs_erase {n : Nat} {ps : List (BracketPair n)}
    (ht : TopLevelPairs ps) (P : BracketPair n) : TopLevelPairs (ps.erase P) := ht.sublist List.erase_sublist
private theorem topLevelPairs_filter {n : Nat} {ps : List (BracketPair n)} (ht : TopLevelPairs ps)
    (pred : BracketPair n → Bool) : TopLevelPairs (ps.filter pred) := ht.sublist List.filter_sublist
private theorem topLevelPairs_disjoint_of_ne {n : Nat} {ps : List (BracketPair n)}
    (ht : TopLevelPairs ps) {p q : BracketPair n} (hp : p ∈ ps) (hq : q ∈ ps) (hne : p ≠ q) : pairsDisjoint p q := by
  induction ps with | nil => cases hp | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp ht
    rcases List.mem_cons.mp hp with hpx | hp' <;> rcases List.mem_cons.mp hq with hqx | hq'
    · subst hpx hqx; exact absurd rfl hne
    · subst hpx; exact hx q hq'
    · subst hqx; exact pairsDisjoint_symm (hx p hp')
    · exact ih hxs hp' hq'

/-- Whether index `i : Fin n` is covered by at least one bracket pair in `ps`. -/
def coveredByPairs {n : Nat} (ps : List (BracketPair n)) (i : Fin n) : Bool := ps.any fun P => P.covers i
private theorem coveredByPairs_iff {n : Nat} (ps : List (BracketPair n)) (i : Fin n) :
    coveredByPairs ps i = true ↔ ∃ P ∈ ps, P.covers i = true := List.any_eq_true

/-- Deduplicated list of all indices `Fin n` covered by `ps`. -/
def areaIndices {n : Nat} (ps : List (BracketPair n)) : List (Fin n) := (List.finRange n).filter (coveredByPairs ps)
private theorem mem_areaIndices_iff {n : Nat} (ps : List (BracketPair n)) (i : Fin n) :
    i ∈ areaIndices ps ↔ coveredByPairs ps i = true := by
  dsimp [areaIndices]; simp [List.mem_filter, List.mem_finRange]

/-- Number of indices in the half-open interval `[a, b)` covered by `ps`. -/
def areaInInterval {n : Nat} (ps : List (BracketPair n)) (a b : Nat) : Nat :=
  ((List.finRange n).filter fun i => decide (a ≤ i.val ∧ i.val < b) && coveredByPairs ps i).length
private theorem areaInInterval_mono {n : Nat} {ps₁ ps₂ : List (BracketPair n)} (a b : Nat)
    (h : ∀ i : Fin n, coveredByPairs ps₁ i = true → coveredByPairs ps₂ i = true) :
    areaInInterval ps₁ a b ≤ areaInInterval ps₂ a b := by
  dsimp only [areaInInterval]
  refine nodup_length_le_of_subset _ _ (List.Nodup.filter _ (List.nodup_finRange n)) fun i hi => by
    simp only [List.mem_filter, List.mem_finRange, Bool.and_eq_true, true_and] at hi ⊢; exact ⟨hi.1, h i hi.2⟩
private theorem areaInInterval_nil {n : Nat} (a b : Nat) : areaInInterval ([] : List (BracketPair n)) a b = 0 := by
  dsimp only [areaInInterval, coveredByPairs]; simp
private theorem areaInInterval_append_le {n : Nat} (ps₁ ps₂ : List (BracketPair n)) (a b : Nat) :
    areaInInterval (ps₁ ++ ps₂) a b ≤ areaInInterval ps₁ a b + areaInInterval ps₂ a b := by
  dsimp only [areaInInterval]
  let l1 := (List.finRange n).filter fun i => decide (a ≤ i.val ∧ i.val < b) && coveredByPairs ps₁ i
  let l2 := (List.finRange n).filter fun i => decide (a ≤ i.val ∧ i.val < b) && coveredByPairs ps₂ i
  have hsub : ∀ i ∈ (List.finRange n).filter fun i =>
      decide (a ≤ i.val ∧ i.val < b) && coveredByPairs (ps₁ ++ ps₂) i, i ∈ l1 ++ l2 := fun i hi => by
    simp only [List.mem_filter, List.mem_finRange, Bool.and_eq_true, true_and] at hi
    obtain ⟨P, hP, hcov⟩ := (coveredByPairs_iff (ps₁ ++ ps₂) i).mp hi.2; rcases List.mem_append.mp hP with h1 | h2
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_finRange i,
        Bool.and_eq_true_iff.mpr ⟨hi.1, (coveredByPairs_iff ps₁ i).mpr ⟨P, h1, hcov⟩⟩⟩)
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_finRange i,
        Bool.and_eq_true_iff.mpr ⟨hi.1, (coveredByPairs_iff ps₂ i).mpr ⟨P, h2, hcov⟩⟩⟩)
  simpa [l1, l2, List.length_append] using
    nodup_length_le_of_subset _ (l1 ++ l2) (List.Nodup.filter _ (List.nodup_finRange n)) hsub
private theorem areaInInterval_singleton_trivial_le {n : Nat} (P : BracketPair n)
    (ht : P.isTrivial = true) (a b : Nat) : areaInInterval [P] a b ≤ 1 := by
  have heq : P.l = P.r := by dsimp only [BracketPair.isTrivial] at ht; exact of_decide_eq_true ht
  dsimp only [areaInInterval]; let tgt : List (Fin n) := [P.l]
  have hsub : ∀ i ∈ (List.finRange n).filter fun i =>
      decide (a ≤ i.val ∧ i.val < b) && coveredByPairs [P] i, i ∈ tgt := fun i hi => by
    simp only [List.mem_filter, List.mem_finRange, Bool.and_eq_true, true_and] at hi
    obtain ⟨Q, hQ, hcov⟩ := (coveredByPairs_iff [P] i).mp hi.2; rw [List.mem_singleton.mp hQ] at hcov
    dsimp only [BracketPair.covers] at hcov; rw [decide_eq_true_eq] at hcov
    exact (Fin.ext (by have := congrArg Fin.val heq; omega) : i = P.l) ▸ List.mem_singleton_self _
  simpa [tgt] using nodup_length_le_of_subset _ tgt (List.Nodup.filter _ (List.nodup_finRange n)) hsub

/-- Whether closed assignment `σ` agrees with pair `P` on endpoints and covers its area. -/
def MatchesPair {n : Nat} (σ : BracketPartial n) (P : BracketPair n) : Prop :=
  σ P.l = some P.leftSym ∧ σ P.r = some P.rightSym ∧ ∀ i : Fin n, P.covers i = true → (σ i).isSome = true

/-- A closed configuration `σ : BracketPartial n` falsifies no axiom `(A1)–(A4)` and closes
every assigned symbol's pointer inside its own domain. -/
def ClosedConfig {n : Nat} (σ : BracketPartial n) : Prop :=
  falsifiesBracketAxiom σ = false ∧ ∀ i τ, σ i = some τ → (σ τ.ptr).isSome = true

/-- Configuration extension: `σ` matches every top-level pair in `ps`. -/
def ConfigExtends {n : Nat} (ps : List (BracketPair n)) (σ : BracketPartial n) : Prop := ∀ P ∈ ps, MatchesPair σ P

/-- Monotonicity relative to interval `[a, b)`: all `.red` pairs in `ps` end strictly before `a`
and all `.blue` pairs begin at or after `b`. -/
def MonotoneSeparated {n : Nat} (ps : List (BracketPair n)) (a b : Nat) : Prop :=
  ∀ P ∈ ps, (P.color = .red → P.r.val < a) ∧ (P.color = .blue → b ≤ P.l.val)

/-- Domination (`Definition 4`): `supp ρ ⊆ area ps` and some closed configuration `σ` extends
both `ps` and `ρ`. -/
def Dominates {n : Nat} (ps : List (BracketPair n)) (ρ : BracketPartial n) : Prop :=
  (∀ i, (ρ i).isSome = true → coveredByPairs ps i = true) ∧
  ∃ σ : BracketPartial n, ClosedConfig σ ∧ ConfigExtends ps σ ∧ PartialExtends ρ σ

/-- Minimality (`Definition 5 (C2)`): removing any pair from `ps` breaks domination of `ρ`. -/
def MinimalFor {n : Nat} (ps : List (BracketPair n)) (ρ : BracketPartial n) : Prop :=
  ∀ P ∈ ps, ¬ Dominates (ps.erase P) ρ
private theorem minimalFor_witness {n : Nat} {ps : List (BracketPair n)} {ρ : BracketPartial n}
    (hdom : Dominates ps ρ) (hmin : MinimalFor ps ρ) {P : BracketPair n} (hP : P ∈ ps) :
    ∃ i : Fin n, P.covers i = true ∧ (ρ i).isSome = true := by
  by_contra hno; obtain ⟨hsupp, σ, hcc, hce, hpe⟩ := hdom
  refine hmin P hP ⟨fun i hi => ?_, σ, hcc, fun R hR => hce R (List.mem_of_mem_erase hR), hpe⟩
  obtain ⟨R, hR, hRc⟩ := (coveredByPairs_iff ps i).mp (hsupp i hi)
  exact (coveredByPairs_iff (ps.erase P) i).mpr
    ⟨R, (List.mem_erase_of_ne (fun heq : R = P => hno ⟨i, heq ▸ hRc, hi⟩)).mpr hR, hRc⟩
-- Monotonicity of `falsifiesBracketAxiom = false` under `PartialExtends ρ₁ ρ₂`.
private theorem falsifiesBracketAxiom_mono {n : Nat} {ρ₁ ρ₂ : BracketPartial n}
    (hext : PartialExtends ρ₁ ρ₂) (hf2 : falsifiesBracketAxiom ρ₂ = false) : falsifiesBracketAxiom ρ₁ = false := by
  dsimp only [falsifiesBracketAxiom] at hf2 ⊢; simp only [Bool.or_eq_false_iff] at hf2 ⊢
  rcases hf2 with ⟨⟨⟨⟨⟨h1s, h1e⟩, h2s⟩, h2p⟩, h3⟩, h4⟩; refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · cases n with | zero => exact h1s | succ m =>
      dsimp only at h1s ⊢; cases hρ : ρ₁ ⟨0, Nat.zero_lt_succ m⟩ with
      | none => simp | some σ => have h0 := h1s; rw [hext _ _ hρ] at h0; exact h0
  · cases n with | zero => exact h1e | succ m =>
      dsimp only at h1e ⊢; cases hρ : ρ₁ ⟨m, Nat.lt_succ_self m⟩ with
      | none => simp | some σ => have h0 := h1e; rw [hext _ _ hρ] at h0; exact h0
  · refine Bool.eq_false_iff.mpr fun ht => ?_; obtain ⟨i, hi, hit⟩ := List.any_eq_true.mp ht
    cases hρ : ρ₁ i with | none => simp [hρ] at hit | some σ =>
      simp only [hρ] at hit; have hbad := List.any_eq_false.mp h2s i hi; rw [hext i σ hρ] at hbad; exact hbad hit
  · refine Bool.eq_false_iff.mpr fun ht => ?_; obtain ⟨i, hi, hit⟩ := List.any_eq_true.mp ht
    cases hρ1 : ρ₁ i with | none => simp [hρ1] at hit | some σ1 =>
      cases hρ2 : ρ₁ σ1.ptr with | none => simp [hρ1, hρ2] at hit | some σ2 =>
        simp only [hρ1, hρ2] at hit; have hbad := List.any_eq_false.mp h2p i hi
        simp only [hext _ _ hρ1, hext _ _ hρ2] at hbad; exact hbad hit
  · refine Bool.eq_false_iff.mpr fun ht => ?_; obtain ⟨i, hi, hit⟩ := List.any_eq_true.mp ht
    cases hρi : ρ₁ i with | none => simp [hρi] at hit | some σi =>
      cases hρj : ρ₁ σi.ptr with | none => simp [hρi, hρj] at hit | some σj =>
        simp only [hρi, hρj, Bool.and_eq_true] at hit; obtain ⟨⟨h1, h2⟩, hinner⟩ := hit
        obtain ⟨i', hi', hinner_t⟩ := List.any_eq_true.mp hinner
        cases hρi' : ρ₁ i' with | none => simp [hρi'] at hinner_t | some σi' =>
          cases hρj' : ρ₁ σi'.ptr with | none => simp [hρi', hρj'] at hinner_t | some σj' =>
            simp only [hρi', hρj'] at hinner_t; have hbad := List.any_eq_false.mp h3 i hi
            simp only [hext _ _ hρi, hext _ _ hρj, h1, h2, Bool.and_true, Bool.true_and] at hbad
            have hbad' := List.any_eq_false.mp (Bool.eq_false_iff.mpr hbad) i' hi'
            simp only [hext _ _ hρi', hext _ _ hρj', Bool.and_eq_true, decide_eq_true_eq] at hbad' hinner_t
            exact hbad' ⟨hinner_t.1, ⟨⟨hinner_t.2.1.1, hinner_t.2.1.2⟩, hinner_t.2.2⟩⟩
  · refine Bool.eq_false_iff.mpr fun ht => ?_; obtain ⟨i, hi, hit⟩ := List.any_eq_true.mp ht; split_ifs at hit with hlt
    cases hρ1 : ρ₁ i with | none => simp [hρ1] at hit | some σ1 =>
      cases hρ2 : ρ₁ ⟨i.val + 1, hlt⟩ with | none => simp [hρ1, hρ2] at hit | some σ2 =>
        simp only [hρ1, hρ2] at hit; have hbad := List.any_eq_false.mp h4 i hi
        simp only [hlt, ↓reduceDIte, hext _ _ hρ1, hext _ _ hρ2] at hbad; exact hbad hit
-- Helper extracting `(A2)` and `(A3)` properties from `falsifiesBracketAxiom σ = false`.
private theorem closedConfig_self_of_trivial {n : Nat} {σ : BracketPartial n}
    (hc : ClosedConfig σ) {i : Fin n} {τ : BracketSym n} (hσ : σ i = some τ)
    (htriv : τ.kind = .tRed ∨ τ.kind = .tBlue) : τ.ptr = i := by
  have hax := hc.1; dsimp only [falsifiesBracketAxiom] at hax; simp only [Bool.or_eq_false_iff] at hax
  have h2p := hax.1.1.2; have hcl : (σ τ.ptr).isSome = true := hc.2 i τ hσ
  cases hσj : σ τ.ptr with | none => rw [hσj] at hcl; cases hcl | some σj =>
    by_contra hne; have hptr_eq : σj.ptr = i := by
      by_contra hne'; have hbad := List.any_eq_false.mp h2p i (List.mem_finRange i)
      simp only [hσ, hσj] at hbad; exact hbad (by simp [bne_iff_ne, hne'])
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hbad := List.any_eq_false.mp h2p τ.ptr (List.mem_finRange _); simp only [hσj, hptr_eq, hσ] at hbad
      exact hbad (by simp [hlt, (by rcases htriv with h | h <;> simp [isMatchingPairKind, h] :
        isMatchingPairKind σj.kind τ.kind = false)])
    · have hbad := List.any_eq_false.mp h2p i (List.mem_finRange i); simp only [hσ, hσj] at hbad
      exact hbad (by simp [hgt, (by rcases htriv with h | h <;> simp [isMatchingPairKind, h] :
        isMatchingPairKind τ.kind σj.kind = false)])
-- Every `σ`-matched bracket `(j, σ j)` starting inside `P ∈ ps` stays within `[P.l, P.r]`.
private theorem closedConfig_pair_within_top {n : Nat} {σ : BracketPartial n}
    {ps : List (BracketPair n)} (hcc : ClosedConfig σ) (hce : ConfigExtends ps σ)
    {P : BracketPair n} (hP : P ∈ ps) {j : Fin n} {τ : BracketSym n}
    (hjcov : P.covers j = true) (hσj : σ j = some τ) : P.l.val ≤ τ.ptr.val ∧ τ.ptr.val ≤ P.r.val := by
  have hcov : P.l.val ≤ j.val ∧ j.val ≤ P.r.val := by dsimp [BracketPair.covers] at hjcov; exact of_decide_eq_true hjcov
  have hMP := hce P hP; by_cases hjl : j = P.l
  · subst hjl; rw [hMP.1] at hσj; rw [← congrArg BracketSym.ptr (Option.some.inj hσj)]; exact ⟨P.hle, le_rfl⟩
  · by_cases hjr : j = P.r
    · subst hjr; rw [hMP.2.1] at hσj; rw [← congrArg BracketSym.ptr (Option.some.inj hσj)]; exact ⟨le_rfl, P.hle⟩
    · have hltL : P.l.val < j.val := Nat.lt_of_le_of_ne hcov.1 (Ne.symm (Fin.val_ne_of_ne hjl))
      have hltR : j.val < P.r.val := Nat.lt_of_le_of_ne hcov.2 (Fin.val_ne_of_ne hjr)
      by_cases htriv : τ.kind = .tRed ∨ τ.kind = .tBlue
      · rw [closedConfig_self_of_trivial hcc hσj htriv]; exact hcov
      · have hax := hcc.1; dsimp only [falsifiesBracketAxiom] at hax; simp only [Bool.or_eq_false_iff] at hax
        have h2s := hax.1.1.1.2; have h2p := hax.1.1.2; have h3 := hax.1.2
        cases hσp : σ τ.ptr with | none => have hs := hcc.2 j τ hσj; rw [hσp] at hs; cases hs | some τ' =>
          have hp : τ'.ptr = j := by
            by_contra hne; have hb := List.any_eq_false.mp h2p j (List.mem_finRange _)
            simp only [hσj, hσp] at hb; exact hb (by simp [bne_iff_ne, hne])
          have hne_j : τ.ptr ≠ j := fun heq => by
            have hb := List.any_eq_false.mp h2s j (List.mem_finRange _); simp only [hσj] at hb
            have hnt : (τ.kind == .tRed || τ.kind == .tBlue) = false := by cases hk : τ.kind <;> simp_all
            exact hb (by simp [heq, hnt])
          have hne_l : τ.ptr ≠ P.l := fun heq => by
            rw [heq, hMP.1] at hσp; exact hjr (hp ▸ congrArg BracketSym.ptr (Option.some.inj hσp)).symm
          have hne_r : τ.ptr ≠ P.r := fun heq => by
            rw [heq, hMP.2.1] at hσp; exact hjl (hp ▸ congrArg BracketSym.ptr (Option.some.inj hσp)).symm
          have hLsym : P.leftSym.ptr = P.r := rfl; have hRsym : P.rightSym.ptr = P.l := rfl; by_contra _
          rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne_j) with hlt_p | hgt_p
          · have hlt_jP : τ.ptr.val < P.l.val := by have := Nat.le_trans (Nat.le_of_lt hlt_p) (Nat.le_of_lt hltR); omega
            have hbad := List.any_eq_false.mp h3 τ.ptr (List.mem_finRange _)
            simp only [hσp, hp, hσj, Bool.and_eq_true, decide_eq_true_eq, beq_self_eq_true, hlt_p, true_and] at hbad
            have hbad' := List.any_eq_false.mp (Bool.eq_false_iff.mpr hbad) P.l (List.mem_finRange _)
            simp only [hMP.1, hLsym, hMP.2.1, hRsym] at hbad'; exact hbad' (by simp [hlt_jP, hltL, hltR])
          · have hgt_Pr : P.r.val < τ.ptr.val := by have := Nat.le_trans (Nat.le_of_lt hltL) (Nat.le_of_lt hgt_p); omega
            have hbad := List.any_eq_false.mp h3 P.l (List.mem_finRange _)
            have hlt_lr : P.l.val < P.r.val := Nat.lt_trans hltL hltR
            simp only [hMP.1, hLsym, hMP.2.1, hRsym, Bool.and_eq_true, decide_eq_true_eq,
              beq_self_eq_true, hlt_lr, true_and] at hbad
            have hbad' := List.any_eq_false.mp (Bool.eq_false_iff.mpr hbad) j (List.mem_finRange _)
            simp only [hσj, hσp, hp] at hbad'; exact hbad' (by simp [hltL, hltR, hgt_Pr])
private theorem restrictClosedConfig_to_area {n : Nat} {ps : List (BracketPair n)}
    {σ ρ : BracketPartial n} (hcc : ClosedConfig σ) (hce : ConfigExtends ps σ)
    (hsub : ∀ i, (ρ i).isSome = true → coveredByPairs ps i = true) (hpe : PartialExtends ρ σ) :
    let σ_in := restrictPartial σ (areaIndices ps)
    ClosedConfig σ_in ∧ ConfigExtends ps σ_in ∧ PartialExtends ρ σ_in ∧
      ∀ i : Fin n, (σ_in i).isSome = true → coveredByPairs ps i = true := by
  let σ_in := restrictPartial σ (areaIndices ps)
  have hpe_in : PartialExtends σ_in σ := fun i τ h => by dsimp [σ_in, restrictPartial] at h; split_ifs at h; exact h
  have hax_in : falsifiesBracketAxiom σ_in = false := falsifiesBracketAxiom_mono hpe_in hcc.1
  have hpc_in : ∀ i τ, σ_in i = some τ → (σ_in τ.ptr).isSome = true := fun i τ hσi => by
    dsimp [σ_in, restrictPartial] at hσi; split_ifs at hσi with him
    obtain ⟨P, hP, hPcov⟩ := (coveredByPairs_iff ps i).mp ((mem_areaIndices_iff ps i).mp him)
    have hbd := closedConfig_pair_within_top hcc hce hP hPcov hσi
    have hj_cov : P.covers τ.ptr = true := by dsimp [BracketPair.covers]; rw [decide_eq_true_eq]; exact hbd
    have hj_in := (mem_areaIndices_iff ps τ.ptr).mpr ((coveredByPairs_iff ps τ.ptr).mpr ⟨P, hP, hj_cov⟩)
    simp [σ_in, restrictPartial, hj_in, hcc.2 i τ hσi]
  refine ⟨⟨hax_in, hpc_in⟩, fun P hP => ?_, fun i v hρ => ?_, fun i hsome => ?_⟩
  · have hMP := hce P hP
    have hPl := (mem_areaIndices_iff ps P.l).mpr
      ((coveredByPairs_iff ps P.l).mpr ⟨P, hP, by simp [BracketPair.covers, P.hle]⟩)
    have hPr := (mem_areaIndices_iff ps P.r).mpr
      ((coveredByPairs_iff ps P.r).mpr ⟨P, hP, by simp [BracketPair.covers, P.hle]⟩)
    exact ⟨by simp [restrictPartial, hPl, hMP.1], by simp [restrictPartial, hPr, hMP.2.1], fun i hi => by
      have him := (mem_areaIndices_iff ps i).mpr ((coveredByPairs_iff ps i).mpr ⟨P, hP, hi⟩)
      simp [restrictPartial, him, hMP.2.2 i hi]⟩
  · simp [restrictPartial, (mem_areaIndices_iff ps i).mpr (hsub i (by simp [hρ])), hpe i v hρ]
  · dsimp [σ_in, restrictPartial] at hsome; split_ifs at hsome with hm
    · exact (mem_areaIndices_iff ps i).mp hm
    · simp at hsome

/-- Proposition 9 (`container_size_le`): every minimal top-level container `ps` of `ρ` contains
at most `partialSize ρ` bracket pairs. -/
theorem container_size_le {n : Nat} {ps : List (BracketPair n)} {ρ : BracketPartial n}
    (htop : TopLevelPairs ps) (hdom : Dominates ps ρ) (hmin : MinimalFor ps ρ) : ps.length ≤ partialSize ρ := by
  have hcov_pair : ∀ P ∈ ps, ∃ i ∈ partialSupport ρ, P.covers i = true := fun P hP =>
    let ⟨i, hc, hs⟩ := minimalFor_witness hdom hmin hP; ⟨i, (mem_partialSupport_iff ρ i).mpr hs, hc⟩
  let witness : BracketPair n → Option (Fin n) := fun P => (partialSupport ρ).find? fun i => P.covers i
  have hwit_spec : ∀ P ∈ ps, ∃ i, witness P = some i ∧ i ∈ partialSupport ρ ∧ P.covers i = true := fun P hP => by
    obtain ⟨i, hi_supp, hi_cov⟩ := hcov_pair P hP; cases hfd : witness P with
    | none => exact absurd (List.find?_eq_none.mp hfd i hi_supp hi_cov) (by decide)
    | some j => exact ⟨j, rfl, List.mem_of_find?_eq_some hfd, List.find?_some hfd⟩
  suffices h : ∀ (qs : List (BracketPair n)), TopLevelPairs qs →
      (∀ P ∈ qs, ∃ i, witness P = some i ∧ i ∈ partialSupport ρ ∧ P.covers i = true) →
      (qs.filterMap witness).length = qs.length ∧ (qs.filterMap witness).Nodup by
    have hs := h ps htop hwit_spec
    have hle := nodup_length_le_of_subset (ps.filterMap witness) (partialSupport ρ) hs.2 fun i hi => by
      obtain ⟨_, _, hPw⟩ := List.mem_filterMap.mp hi; exact List.mem_of_find?_eq_some hPw
    dsimp only [partialSize]; omega
  intro qs; induction qs with | nil => intro _ _; exact ⟨rfl, List.nodup_nil⟩ | cons P rest ih =>
    intro hqs hspec; obtain ⟨hP_disj, hrest⟩ := List.pairwise_cons.mp hqs
    obtain ⟨j, hj, _, hj_cov⟩ := hspec P List.mem_cons_self
    have ih_res := ih hrest (fun Q hQ => hspec Q (List.mem_cons_of_mem P hQ))
    simp only [List.filterMap_cons, hj, List.length_cons]
    refine ⟨congrArg Nat.succ ih_res.1, List.nodup_cons.mpr ⟨fun hmem => ?_, ih_res.2⟩⟩
    obtain ⟨Q, hQ, hQw⟩ := List.mem_filterMap.mp hmem
    have hfalse := pairsDisjoint_not_both_covers (hP_disj Q hQ) j hj_cov
    rw [List.find?_some hQw] at hfalse; cases hfalse

/-- Prune `ps` to pairs covering at least one index of `partialSupport ρ` (`PlayRound` forget). -/
def pruneConfig {n : Nat} (ps : List (BracketPair n)) (ρ : BracketPartial n) : List (BracketPair n) :=
  ps.filter fun P => (partialSupport ρ).any fun i => P.covers i
private theorem pruneConfig_sub {n : Nat} (ps : List (BracketPair n)) (ρ : BracketPartial n) :
    ∀ P ∈ pruneConfig ps ρ, P ∈ ps := fun _ hP => (List.mem_filter.mp hP).1
private theorem pruneConfig_spec {n : Nat} {ps : List (BracketPair n)} {ρ : BracketPartial n}
    (htop : TopLevelPairs ps) (hdom : Dominates ps ρ) :
    TopLevelPairs (pruneConfig ps ρ) ∧ Dominates (pruneConfig ps ρ) ρ ∧ MinimalFor (pruneConfig ps ρ) ρ := by
  have htop' := topLevelPairs_filter htop (fun P => (partialSupport ρ).any fun i => P.covers i)
  obtain ⟨hsupp, σ, hcc, hce, hpe⟩ := hdom
  have hdom' : Dominates (pruneConfig ps ρ) ρ := by
    refine ⟨fun i hi => ?_, σ, hcc, fun P hP => hce P (pruneConfig_sub ps ρ P hP), hpe⟩
    obtain ⟨P, hP, hPcov⟩ := (coveredByPairs_iff ps i).mp (hsupp i hi)
    exact (coveredByPairs_iff (pruneConfig ps ρ) i).mpr ⟨P, List.mem_filter.mpr
      ⟨hP, List.any_eq_true.mpr ⟨i, (mem_partialSupport_iff ρ i).mpr hi, hPcov⟩⟩, hPcov⟩
  refine ⟨htop', hdom', fun P hP hdom_er => ?_⟩
  obtain ⟨i, hi_supp, hPcov⟩ := List.any_eq_true.mp (List.mem_filter.mp hP).2
  have hi_some : (ρ i).isSome = true := (mem_partialSupport_iff ρ i).mp hi_supp
  obtain ⟨Q, hQ_er, hQcov⟩ := (coveredByPairs_iff ((pruneConfig ps ρ).erase P) i).mp (hdom_er.1 i hi_some)
  have hdisj := topLevelPairs_disjoint_of_ne htop' hP (List.mem_of_mem_erase hQ_er)
    (fun heq => List.Nodup.not_mem_erase (topLevelPairs_nodup htop') (heq ▸ hQ_er))
  have hfalse := pairsDisjoint_not_both_covers hdisj i hPcov; rw [hQcov] at hfalse; cases hfalse

/-- `[GMRS25-E1]` Strong intersection buffer: no non-trivial red pair (and no blue pair) intersects
`[0, a + s)`, and no non-trivial blue pair (and no red pair) intersects `[b - s, n)`. -/
def HasStrongBuffer {n : Nat} (ps : List (BracketPair n)) (s a b : Nat) : Prop :=
  ∀ P ∈ ps,
    (P.l.val < a + s → P.isTrivial = true ∧ P.color = .red) ∧
    (b - s ≤ P.r.val → P.isTrivial = true ∧ P.color = .blue)
private theorem hasStrongBuffer_mono {n : Nat} {ps : List (BracketPair n)} {s₁ s₂ a₁ b₁ a₂ b₂ : Nat}
    (hs : s₂ ≤ s₁) (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) (h : HasStrongBuffer ps s₁ a₁ b₁) : HasStrongBuffer ps s₂ a₂ b₂ :=
  fun P hP => ⟨fun hlt => (h P hP).1 (by omega), fun hge => (h P hP).2 (by omega)⟩
-- Trivial extension of `PlayRound` outside `area ps` preserves `ClosedConfig` and adds `≤ 1` trivial pair.
private theorem playRound_extend_trivial {n : Nat} {ps : List (BracketPair n)}
    {ρ : BracketPartial n} {a b : Nat} (hb : b ≤ n) (hlen : 2 ≤ b - a)
    (htop : TopLevelPairs ps) (hmon : MonotoneSeparated ps a b) (hdom : Dominates ps ρ)
    (i : Fin n) (hnot : coveredByPairs ps i = false) :
    let color := if i.val < (a + b) / 2 then BracketColor.red else BracketColor.blue
    let P_new : BracketPair n := ⟨color, i, i, le_rfl⟩; let τ : BracketSym n := ⟨color.trivialKind, i⟩
    let ρ' := setPartial ρ i τ; TopLevelPairs (P_new :: ps) ∧ Dominates (P_new :: ps) ρ' ∧
    (∃ sL sR : Nat, sL ≤ sR ∧ sR ≤ n ∧ (b - a) / 2 ≤ sR - sL ∧ MonotoneSeparated (P_new :: ps) sL sR) := by
  let color := if i.val < (a + b) / 2 then BracketColor.red else BracketColor.blue
  let P_new : BracketPair n := ⟨color, i, i, le_rfl⟩; let τ : BracketSym n := ⟨color.trivialKind, i⟩
  let ρ' := setPartial ρ i τ; obtain ⟨hsupp, σ, hcc, hce, hpe⟩ := hdom
  obtain ⟨hcc_in, hce_in, hpe_in, hcov_in⟩ := restrictClosedConfig_to_area hcc hce hsupp hpe
  let σ_in := restrictPartial σ (areaIndices ps)
  have hσ_cov : ∀ k s, σ_in k = some s → coveredByPairs ps k = true := fun k s hk =>
    hcov_in k (by show (restrictPartial σ (areaIndices ps) k).isSome = true
                  rw [show restrictPartial σ (areaIndices ps) k = σ_in k from rfl, hk]; rfl)
  have hσ_in_none : σ_in i = none := by
    cases hσ : σ_in i with | none => rfl | some s => rw [hσ_cov i s hσ] at hnot; cases hnot
  have hptr_ne_i : ∀ x sx, σ_in x = some sx → sx.ptr ≠ i := fun x sx hσx heq => by
    have hcl := hcc_in.2 x sx hσx; change (σ_in sx.ptr).isSome = true at hcl; rw [heq, hσ_in_none] at hcl; cases hcl
  have hP_disj : ∀ Q ∈ ps, pairsDisjoint P_new Q := fun Q hQ => by
    by_contra hnd; dsimp only [pairsDisjoint, P_new] at hnd
    have hcov : Q.covers i = true := by dsimp [BracketPair.covers]; rw [decide_eq_true_eq]; omega
    rw [(coveredByPairs_iff ps i).mpr ⟨Q, hQ, hcov⟩] at hnot; cases hnot
  have htop' : TopLevelPairs (P_new :: ps) := List.pairwise_cons.mpr ⟨hP_disj, htop⟩; let σ' := setPartial σ_in i τ
  have hcc'_ptr : ∀ j s, σ' j = some s → (σ' s.ptr).isSome = true := fun j s hσj => by
    dsimp only [σ', setPartial] at hσj ⊢; by_cases hji : j = i
    · subst hji; simp only [↓reduceIte, Option.some.injEq] at hσj; subst hσj; simp [τ]
    · simp only [hji, ↓reduceIte] at hσj
      by_cases hpi : s.ptr = i <;> simp only [hpi, ↓reduceIte] <;> [rfl; exact hcc_in.2 j s hσj]
  have hcc'_ax : falsifiesBracketAxiom σ' = false := by
    have hax := hcc_in.1; dsimp only [falsifiesBracketAxiom] at hax ⊢; simp only [Bool.or_eq_false_iff] at hax ⊢
    rcases hax with ⟨⟨⟨⟨⟨h1s, h1e⟩, h2s⟩, h2p⟩, h3⟩, h4⟩
    have hi_red : i.val < (a + b) / 2 → τ.kind = .tRed := fun h => by simp [τ, color, h, BracketColor.trivialKind]
    have hi_blue : ¬ i.val < (a + b) / 2 → τ.kind = .tBlue := fun h => by simp [τ, color, h, BracketColor.trivialKind]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · cases n with | zero => exact h1s | succ m =>
        dsimp only [σ', setPartial]; by_cases h0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = i
        · have hval : i.val = 0 := (congrArg Fin.val h0).symm; simp only [h0, ↓reduceIte, hi_red (by omega)]; rfl
        · simp only [h0, ↓reduceIte]; exact h1s
    · cases n with | zero => exact h1e | succ m =>
        dsimp only [σ', setPartial]; by_cases hm : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = i
        · have hval : i.val = m := (congrArg Fin.val hm).symm; simp only [hm, ↓reduceIte, hi_blue (by omega)]; rfl
        · simp only [hm, ↓reduceIte]; exact h1e
    · rw [List.any_eq_false]; intro j _; dsimp only [σ', setPartial]; by_cases hji : j = i
      · subst hji; cases hcol : color <;> simp [τ, BracketColor.trivialKind, hcol]
      · simp only [hji, ↓reduceIte]; exact List.any_eq_false.mp h2s j (List.mem_finRange _)
    · rw [List.any_eq_false]; intro j _; dsimp only [σ', setPartial]; by_cases hji : j = i
      · subst hji; simp [τ]
      · simp only [hji, ↓reduceIte]; cases hσj : σ_in j with | none => simp | some s =>
          dsimp only; simp only [hptr_ne_i j s hσj, ↓reduceIte]
          have hb := List.any_eq_false.mp h2p j (List.mem_finRange _)
          dsimp only [σ_in] at hσj; rw [hσj] at hb; exact hb
    · refine Bool.eq_false_iff.mpr fun ht => ?_; obtain ⟨j, hj, hjt⟩ := List.any_eq_true.mp ht
      dsimp only [σ', setPartial] at hjt; by_cases hji : j = i
      · subst hji; simp [τ] at hjt
      · simp only [hji, ↓reduceIte] at hjt; cases hσj : σ_in j with
        | none => rw [hσj] at hjt; cases hjt
        | some s =>
            rw [hσj] at hjt; simp only [hptr_ne_i j s hσj, ↓reduceIte] at hjt; cases hσp : σ_in s.ptr with
            | none => rw [hσp] at hjt; cases hjt
            | some s₂ =>
                rw [hσp] at hjt; simp only [Bool.and_eq_true] at hjt
                obtain ⟨⟨h1, h2⟩, hinner⟩ := hjt; obtain ⟨x, hx, hxt⟩ := List.any_eq_true.mp hinner
                by_cases hxi : x = i
                · subst hxi; simp only [↓reduceIte, τ, Bool.and_eq_true, decide_eq_true_eq] at hxt; omega
                · simp only [hxi, ↓reduceIte] at hxt; cases hσx : σ_in x with
                  | none => rw [hσx] at hxt; cases hxt
                  | some sx =>
                      rw [hσx] at hxt; simp only [hptr_ne_i x sx hσx, ↓reduceIte] at hxt
                      have hbad := List.any_eq_false.mp h3 j hj; dsimp only [σ_in] at hσj hσp hσx
                      rw [hσj] at hbad; dsimp only at hbad; rw [hσp] at hbad
                      exact hbad (by simp only [Bool.and_eq_true, h1, h2, true_and]
                                     exact List.any_eq_true.mpr ⟨x, hx, by rw [hσx]; exact hxt⟩)
    · rw [List.any_eq_false]; intro j _; by_cases hj1 : j.val + 1 < n; swap; · simp [hj1]
      simp only [hj1, ↓reduceDIte]; dsimp only [σ', setPartial]; by_cases hji : j = i
      · subst hji; have hne1 : (⟨j.val + 1, hj1⟩ : Fin n) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
        simp only [↓reduceIte, hne1]; cases hnxt : σ_in ⟨j.val + 1, hj1⟩ with | none => simp | some s₂ =>
          dsimp only; intro hjt; by_cases hlt : j.val < (a + b) / 2
          · obtain ⟨Q, hQ, hQcov⟩ := (coveredByPairs_iff ps _).mp (hσ_cov ⟨j.val + 1, hj1⟩ s₂ hnxt)
            have hnotQ : Q.covers j = false := Bool.eq_false_iff.mpr fun htr => by
              rw [(coveredByPairs_iff ps j).mpr ⟨Q, hQ, htr⟩] at hnot; cases hnot
            dsimp only [BracketPair.covers] at hQcov hnotQ; rw [decide_eq_true_eq] at hQcov
            rw [decide_eq_false_iff_not] at hnotQ; have := Q.hle
            have hi_next_l : (⟨j.val + 1, hj1⟩ : Fin n) = Q.l := Fin.ext (by dsimp; omega); cases hc : Q.color with
            | red => have hs2 := (hce_in Q hQ).1; rw [← hi_next_l] at hs2
                     change σ_in ⟨j.val + 1, hj1⟩ = some Q.leftSym at hs2; rw [hnxt] at hs2
                     rw [← (Option.some.inj hs2).symm, hi_red hlt] at hjt; dsimp only [BracketPair.leftSym] at hjt
                     split_ifs at hjt <;>
                       simp [isForbiddenAdjKind, hc, BracketColor.openKind, BracketColor.trivialKind] at hjt
            | blue => have := (hmon Q hQ).2 hc; have := congrArg Fin.val hi_next_l; omega
          · rw [hi_blue hlt] at hjt; simp [isForbiddenAdjKind] at hjt
      · by_cases hne1 : (⟨j.val + 1, hj1⟩ : Fin n) = i
        · have heq_i : i.val = j.val + 1 := (congrArg Fin.val hne1).symm
          simp only [hji, ↓reduceIte, hne1]; cases hprv : σ_in j with | none => simp | some s₁ =>
            dsimp only; intro hjt; by_cases hlt : i.val < (a + b) / 2
            · rw [hi_red hlt] at hjt; simp [isForbiddenAdjKind] at hjt
            · obtain ⟨Q, hQ, hQcov⟩ := (coveredByPairs_iff ps j).mp (hσ_cov j s₁ hprv)
              have hnotQ : Q.covers i = false := Bool.eq_false_iff.mpr fun htr => by
                rw [(coveredByPairs_iff ps i).mpr ⟨Q, hQ, htr⟩] at hnot; cases hnot
              dsimp only [BracketPair.covers] at hQcov hnotQ; rw [decide_eq_true_eq] at hQcov
              rw [decide_eq_false_iff_not] at hnotQ; have := Q.hle; have hj_r : j = Q.r := Fin.ext (by omega)
              cases hc : Q.color with
              | blue => have hs1 := (hce_in Q hQ).2.1; rw [← hj_r] at hs1
                        change σ_in j = some Q.rightSym at hs1; rw [hprv] at hs1
                        rw [← (Option.some.inj hs1).symm, hi_blue hlt] at hjt; dsimp only [BracketPair.rightSym] at hjt
                        split_ifs at hjt <;>
                          simp [isForbiddenAdjKind, hc, BracketColor.closeKind, BracketColor.trivialKind] at hjt
              | red => have := (hmon Q hQ).1 hc; have := congrArg Fin.val hj_r; omega
        · simp only [hji, ↓reduceIte, hne1]; exact List.any_eq_false.mp h4 j (List.mem_finRange _) |> fun hb => by
            simp only [hj1, ↓reduceDIte] at hb; exact hb
  refine ⟨htop', ⟨fun x hx => ?_, σ', ⟨hcc'_ax, hcc'_ptr⟩, fun Q hQ => ?_, fun x v hx => ?_⟩, ?_⟩
  · dsimp only [ρ', setPartial] at hx; by_cases hxi : x = i
    · exact (coveredByPairs_iff (P_new :: ps) x).mpr
        ⟨P_new, List.mem_cons_self, by subst hxi; simp [P_new, BracketPair.covers]⟩
    · simp only [hxi, ↓reduceIte] at hx; obtain ⟨Q, hQ, hQcov⟩ := (coveredByPairs_iff ps x).mp (hsupp x hx)
      exact (coveredByPairs_iff (P_new :: ps) x).mpr ⟨Q, List.mem_cons_of_mem P_new hQ, hQcov⟩
  · rcases List.mem_cons.mp hQ with rfl | hQ'
    · refine ⟨by dsimp [σ', setPartial, P_new, BracketPair.leftSym, τ, color]; simp,
        by dsimp [σ', setPartial, P_new, BracketPair.rightSym, τ, color]; simp, fun x hx => ?_⟩
      have hxi : x = i := Fin.ext (by dsimp [BracketPair.covers, P_new] at hx; rw [decide_eq_true_eq] at hx; omega)
      subst hxi; simp [σ', setPartial]
    · have hMP := hce_in Q hQ'
      have hne_cov : ∀ x, Q.covers x = true → x ≠ i := fun x hx heq => by
        have := (coveredByPairs_iff ps i).mpr ⟨Q, hQ', heq ▸ hx⟩; rw [this] at hnot; cases hnot
      have hne_l := hne_cov Q.l (by simp [BracketPair.covers, Q.hle])
      have hne_r := hne_cov Q.r (by simp [BracketPair.covers, Q.hle])
      refine ⟨by simpa [σ', setPartial, hne_l] using hMP.1, by simpa [σ', setPartial, hne_r] using hMP.2.1,
        fun x hx => by simpa [σ', setPartial, hne_cov x hx] using hMP.2.2 x hx⟩
  · dsimp only [ρ', setPartial] at hx; by_cases hxi : x = i
    · subst hxi; simp only [↓reduceIte, Option.some.injEq] at hx; subst hx; simp [σ', setPartial, τ, color]
    · simp only [hxi, ↓reduceIte] at hx; dsimp only [σ', setPartial]; simp only [hxi, ↓reduceIte]; exact hpe_in x v hx
  · by_cases hlt : i.val < (a + b) / 2
    · refine ⟨(a + b) / 2, b, by omega, hb, by omega, fun Q hQ => ?_⟩
      rcases List.mem_cons.mp hQ with rfl | hQ'
      · exact ⟨fun _ => by dsimp [P_new]; exact hlt, fun hc => by dsimp [P_new, color] at hc; simp [hlt] at hc⟩
      · exact ⟨fun hc => Nat.lt_of_lt_of_le ((hmon Q hQ').1 hc) (by omega), fun hc => (hmon Q hQ').2 hc⟩
    · refine ⟨a, (a + b) / 2, by omega, by omega, by omega, fun Q hQ => ?_⟩
      rcases List.mem_cons.mp hQ with rfl | hQ'
      · exact ⟨fun hc => by dsimp [P_new, color] at hc; simp [hlt] at hc, fun _ => by dsimp [P_new]; omega⟩
      · exact ⟨fun hc => (hmon Q hQ').1 hc, fun hc => Nat.le_trans (by omega) ((hmon Q hQ').2 hc)⟩

/-! ### Section 2B: `findMaxGap` (`Size Lemma`) and `moveConfig` (`Algorithm 3`) -/

/-- Global monotonicity: every `.red` pair in `ps` lies strictly left of every `.blue` pair in `ps`. -/
def GlobalMonotone {n : Nat} (ps : List (BracketPair n)) : Prop :=
  ∀ R ∈ ps, ∀ B ∈ ps, R.color = .red → B.color = .blue → R.r.val < B.l.val
-- Any `MonotoneSeparated ps a b` configuration with `a ≤ b` satisfies `GlobalMonotone ps`.
private theorem monotoneSeparated_to_globalMonotone {n : Nat} {ps : List (BracketPair n)}
    {a b : Nat} (hab : a ≤ b) (hmon : MonotoneSeparated ps a b) : GlobalMonotone ps := by
  intro R hR B hB hRc hBc; have h1 := (hmon R hR).1 hRc; have h2 := (hmon B hB).2 hBc; omega

/-- Sort pairs in ascending order of their left endpoint `P.l.val`. -/
def insertPairByL {n : Nat} (P : BracketPair n) : List (BracketPair n) → List (BracketPair n)
  | [] => [P] | Q :: rest => if P.l.val ≤ Q.l.val then P :: Q :: rest else Q :: insertPairByL P rest

/-- Insertion sort of a pair list by ascending `P.l.val`. -/
def sortPairsByL {n : Nat} : List (BracketPair n) → List (BracketPair n)
  | [] => [] | P :: rest => insertPairByL P (sortPairsByL rest)
-- Helper: `insertPairByL` preserves list length.
private theorem insertPairByL_length {n : Nat} (P : BracketPair n) (ps : List (BracketPair n)) :
    (insertPairByL P ps).length = ps.length + 1 := by
  induction ps with | nil => rfl | cons _ _ ih => dsimp only [insertPairByL]; split_ifs <;> simp [ih]
private theorem sortPairsByL_length {n : Nat} (ps : List (BracketPair n)) : (sortPairsByL ps).length = ps.length := by
  induction ps with
  | nil => rfl | cons _ _ ih => dsimp [sortPairsByL]; rw [insertPairByL_length, ih]
private theorem mem_insertPairByL {n : Nat} (P X : BracketPair n) (ps : List (BracketPair n)) :
    X ∈ insertPairByL P ps ↔ X = P ∨ X ∈ ps := by
  induction ps with | nil => simp [insertPairByL] | cons _ _ ih =>
    dsimp only [insertPairByL]; split_ifs <;> [simp; (simp only [List.mem_cons, ih]; tauto)]
private theorem insertPairByL_perm {n : Nat} (P : BracketPair n) (ps : List (BracketPair n)) :
    List.Perm (insertPairByL P ps) (P :: ps) := by
  induction ps with | nil => exact List.Perm.refl _ | cons Q rest ih =>
    dsimp only [insertPairByL]; split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons Q ih).trans (List.Perm.swap P Q rest)
private theorem sortPairsByL_perm {n : Nat} (ps : List (BracketPair n)) : List.Perm (sortPairsByL ps) ps := by
  induction ps with | nil => exact List.Perm.nil | cons P _ ih => exact (insertPairByL_perm P _).trans (ih.cons P)
private theorem list_perm_map_sum {α : Type _} (f : α → Nat) {l₁ l₂ : List α}
    (hp : List.Perm l₁ l₂) : (l₁.map f).sum = (l₂.map f).sum := by
  induction hp with
  | nil => rfl | cons _ _ ih => simp [ih] | swap _ _ _ => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
private theorem filter_map_sum_split {α : Type _} (f : α → Nat) (p : α → Bool) (l : List α) :
    ((l.filter p).map f).sum + ((l.filter fun x => !p x).map f).sum = (l.map f).sum := by
  induction l with | nil => simp | cons x _ ih =>
    by_cases hx : p x = true <;> [simp [hx]; simp [Bool.eq_false_iff.mpr hx]] <;> omega
private theorem mem_sortPairsByL {n : Nat} (ps : List (BracketPair n)) (X : BracketPair n) :
    X ∈ sortPairsByL ps ↔ X ∈ ps := by
  induction ps with
  | nil => simp [sortPairsByL] | cons _ _ ih => dsimp [sortPairsByL]; rw [mem_insertPairByL, ih, List.mem_cons]
private def SortedByL {n : Nat} : List (BracketPair n) → Prop
  | [] => True | P :: rest => (∀ Q ∈ rest, P.l.val ≤ Q.l.val) ∧ SortedByL rest
private theorem insertPairByL_sorted {n : Nat} (P : BracketPair n) {ps : List (BracketPair n)}
    (hs : SortedByL ps) : SortedByL (insertPairByL P ps) := by
  induction ps with | nil => exact ⟨fun _ h => (by cases h), trivial⟩ | cons Q rest ih =>
    dsimp only [insertPairByL]; obtain ⟨hQ, hrest⟩ := hs; split_ifs with hPQ
    · exact ⟨fun X hX => (List.mem_cons.mp hX).elim (· ▸ hPQ) (fun h => Nat.le_trans hPQ (hQ X h)), hQ, hrest⟩
    · exact ⟨fun X hX => by
        rcases (mem_insertPairByL P X rest).mp hX with rfl | hX' <;> [omega; exact hQ X hX'], ih hrest⟩
private theorem sortPairsByL_sorted {n : Nat} (ps : List (BracketPair n)) : SortedByL (sortPairsByL ps) := by
  induction ps with | nil => trivial | cons P _ ih => exact insertPairByL_sorted P ih
private theorem insertPairByL_topLevel {n : Nat} {P : BracketPair n} {ps : List (BracketPair n)}
    (hdisj : ∀ Q ∈ ps, pairsDisjoint P Q) (htop : TopLevelPairs ps) : TopLevelPairs (insertPairByL P ps) := by
  induction ps with | nil => exact List.pairwise_singleton _ _ | cons Q rest ih =>
    dsimp only [insertPairByL]; obtain ⟨hQ, hrest⟩ := List.pairwise_cons.mp htop; split_ifs
    · exact List.pairwise_cons.mpr ⟨hdisj, List.pairwise_cons.mpr ⟨hQ, hrest⟩⟩
    · refine List.pairwise_cons.mpr ⟨fun X hX => ?_, ih (fun X hX => hdisj X (List.mem_cons_of_mem Q hX)) hrest⟩
      rcases (mem_insertPairByL P X rest).mp hX with rfl | hX'
      · exact pairsDisjoint_symm (hdisj Q List.mem_cons_self)
      · exact hQ X hX'
private theorem sortPairsByL_topLevel {n : Nat} {ps : List (BracketPair n)}
    (htop : TopLevelPairs ps) : TopLevelPairs (sortPairsByL ps) := by
  induction ps with | nil => exact List.Pairwise.nil | cons P rest ih =>
    obtain ⟨hP, hrest⟩ := List.pairwise_cons.mp htop
    exact insertPairByL_topLevel (fun Q hQ => hP Q ((mem_sortPairsByL rest Q).mp hQ)) (ih hrest)
private theorem sorted_topLevel_strict {n : Nat} {P : BracketPair n} {rest : List (BracketPair n)}
    (hs : SortedByL (P :: rest)) (htop : TopLevelPairs (P :: rest)) : ∀ Q ∈ rest, P.r.val < Q.l.val := by
  intro Q hQ; have hle := hs.1 Q hQ; have hdisj := (List.pairwise_cons.mp htop).1 Q hQ
  dsimp only [pairsDisjoint] at hdisj; have := P.hle; have := Q.hle; omega
private theorem coveredByPairs_sortPairsByL {n : Nat} (ps : List (BracketPair n)) (i : Fin n) :
    coveredByPairs (sortPairsByL ps) i = coveredByPairs ps i :=
  Bool.eq_iff_iff.mpr (by simp only [coveredByPairs_iff, mem_sortPairsByL])

/-- Scan sorted top-level pairs `qs` inside `[cur, b)` to pick the widest uncovered gap `[a', b')`. -/
def findMaxGapAux {n : Nat} : List (BracketPair n) → Nat → Nat → Nat → Nat → Nat × Nat
  | [], cur, b, bestA, bestB => if b - cur > bestB - bestA then (cur, b) else (bestA, bestB)
  | P :: rest, cur, b, bestA, bestB =>
      if P.r.val < cur ∨ b ≤ P.l.val then findMaxGapAux rest cur b bestA bestB
      else let gapEnd := min P.l.val b
        let (nA, nB) := if gapEnd - cur > bestB - bestA then (cur, gapEnd) else (bestA, bestB)
        findMaxGapAux rest (min b (P.r.val + 1)) b nA nB

/-- `[GMRS25 Size Lemma §4.1]` Find a maximum uncovered half-open sub-interval `[a', b') ⊆ [a, b)`. -/
def findMaxGap {n : Nat} (ps : List (BracketPair n)) (a b : Nat) : Nat × Nat :=
  findMaxGapAux (sortPairsByL ps) a b a a
private theorem range_interval_length (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) :
    ((List.range n).filter fun k => decide (lo ≤ k ∧ k < hi)).length = hi - lo := by
  induction n generalizing hi with
  | zero => cases Nat.le_zero.mp hhi; cases Nat.le_zero.mp hlo; rfl
  | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append]; by_cases he : hi = m + 1
      · subst he
        have hflt : (List.range m).filter (fun k => decide (lo ≤ k ∧ k < m + 1)) =
            (List.range m).filter (fun k => decide (lo ≤ k ∧ k < m)) := List.filter_congr fun k hk => by
          rw [List.mem_range] at hk; simp [hk, show k < m + 1 from by omega]
        by_cases hlm : lo ≤ m
        · rw [hflt, ih m hlm le_rfl]; simp [hlm]; omega
        · have hem : (List.range m).filter (fun k => decide (lo ≤ k ∧ k < m)) = [] :=
            List.filter_eq_nil_iff.mpr fun k hk => by rw [List.mem_range] at hk; simp; omega
          have hflt_m : ([m].filter fun k => decide (lo ≤ k ∧ k < m + 1)).length = 0 := by
            simp [List.filter_cons]; omega
          rw [hflt, hem, hflt_m, List.length_nil]; omega
      · have hm : hi ≤ m := by omega
        have hflt_m : ([m].filter fun k => decide (lo ≤ k ∧ k < hi)).length = 0 := by simp [List.filter_cons]; omega
        rw [ih hi hlo hm, hflt_m]; omega
private theorem finRange_interval_length (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) :
    ((List.finRange n).filter fun i => decide (lo ≤ i.val ∧ i.val < hi)).length = hi - lo := by
  have hmap : ((List.finRange n).filter fun i => decide (lo ≤ i.val ∧ i.val < hi)).map Fin.val =
      (List.range n).filter fun k => decide (lo ≤ k ∧ k < hi) := by
    rw [← (List.map_coe_finRange_eq_range : (List.finRange n).map Fin.val = List.range n), List.filter_map]; rfl
  rw [← List.length_map Fin.val, hmap]; exact range_interval_length n lo hi hlo hhi
private theorem bracket_filter_length_split {α : Type*} (xs : List α) (p q r : α → Bool)
    (hspec : ∀ x ∈ xs, (r x = true ↔ (p x = true ∨ q x = true)) ∧ ¬ (p x = true ∧ q x = true)) :
    (xs.filter r).length = (xs.filter p).length + (xs.filter q).length := by
  induction xs with | nil => rfl | cons y ys ih =>
    have hys := ih fun x hx => hspec x (List.mem_cons_of_mem y hx); have hy := hspec y List.mem_cons_self
    simp only [List.filter_cons]; by_cases hp : p y = true <;> by_cases hq : q y = true
    · exact False.elim (hy.2 ⟨hp, hq⟩)
    · simp [hy.1.mpr (Or.inl hp), hp, Bool.eq_false_iff.mpr hq, hys]; omega
    · simp [hy.1.mpr (Or.inr hq), Bool.eq_false_iff.mpr hp, hq, hys]; omega
    · simp [Bool.eq_false_iff.mpr fun h => (hy.1.mp h).elim (by intro _; contradiction) (by intro _; contradiction),
        Bool.eq_false_iff.mpr hp, Bool.eq_false_iff.mpr hq, hys]
private theorem areaInInterval_split {n : Nat} (ps : List (BracketPair n)) {lo m hi : Nat}
    (hlm : lo ≤ m) (hmh : m ≤ hi) : areaInInterval ps lo hi = areaInInterval ps lo m + areaInInterval ps m hi := by
  refine bracket_filter_length_split (List.finRange n)
    (fun i => decide (lo ≤ i.val ∧ i.val < m) && coveredByPairs ps i)
    (fun i => decide (m ≤ i.val ∧ i.val < hi) && coveredByPairs ps i)
    (fun i => decide (lo ≤ i.val ∧ i.val < hi) && coveredByPairs ps i) fun i _ => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨fun ⟨⟨h1, h2⟩, h3⟩ => (Nat.lt_or_ge i.val m).elim (fun h => Or.inl ⟨⟨h1, h⟩, h3⟩)
      (fun h => Or.inr ⟨⟨h, h2⟩, h3⟩),
    fun h => h.elim (fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨by omega, by omega⟩, h3⟩)
      (fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨by omega, by omega⟩, h3⟩)⟩, fun ⟨⟨⟨_, hlt⟩, _⟩, ⟨⟨hge, _⟩, _⟩⟩ => by omega⟩
private theorem areaInInterval_pair_full {n : Nat} (P : BracketPair n) (ps : List (BracketPair n))
    (hP : P ∈ ps) {lo hi : Nat} (hlo : lo ≤ hi) (hhi : hi ≤ n) (hPl : P.l.val ≤ lo) (hPr : hi ≤ P.r.val + 1) :
    areaInInterval ps lo hi = hi - lo := by
  dsimp only [areaInInterval]
  have hflt : (List.finRange n).filter (fun i => decide (lo ≤ i.val ∧ i.val < hi) && coveredByPairs ps i) =
      (List.finRange n).filter (fun i => decide (lo ≤ i.val ∧ i.val < hi)) := by
    apply List.filter_congr; intro i _; by_cases hin : decide (lo ≤ i.val ∧ i.val < hi) = true
    · simp only [hin, Bool.true_and]; rw [decide_eq_true_eq] at hin
      refine (coveredByPairs_iff ps i).mpr ⟨P, hP, ?_⟩; dsimp only [BracketPair.covers]; rw [decide_eq_true_eq]; omega
    · simp only [Bool.eq_false_iff.mpr hin, Bool.false_and]
  rw [hflt]; exact finRange_interval_length n lo hi hlo hhi
-- Helper invariant lemma for `findMaxGapAux`.
private theorem findMaxGapAux_spec {n : Nat} (full : List (BracketPair n))
    (qs : List (BracketPair n)) {a0 cur b bestA bestB : Nat}
    (ha0 : a0 ≤ cur) (hcur : cur ≤ b) (hb : b ≤ n)
    (haBest : a0 ≤ bestA) (hbest : bestA ≤ bestB) (hbestB : bestB ≤ b)
    (hsort : SortedByL qs) (htop : TopLevelPairs qs) (hsub : ∀ P ∈ qs, P ∈ full)
    (hmiss : ∀ Q ∈ full, Q ∉ qs → cur < b → Q.r.val < cur ∨ b ≤ Q.l.val)
    (hbestUncov : bestA < bestB → ∀ Q ∈ full, Q.r.val < bestA ∨ bestB ≤ Q.l.val) :
    let res := findMaxGapAux qs cur b bestA bestB; a0 ≤ res.1 ∧ res.1 ≤ res.2 ∧ res.2 ≤ b ∧
    (res.1 < res.2 → ∀ Q ∈ full, Q.r.val < res.1 ∨ res.2 ≤ Q.l.val) ∧
    (b - cur) - areaInInterval qs cur b ≤ (res.2 - res.1) * (qs.length + 1) := by
  induction qs generalizing cur bestA bestB with
  | nil =>
      dsimp only [findMaxGapAux]; rw [areaInInterval_nil]; split_ifs
      · exact ⟨ha0, hcur, le_rfl, fun _ Q hQ => hmiss Q hQ (by simp) (by omega), by simp⟩
      · exact ⟨haBest, hbest, hbestB, hbestUncov, by simp; omega⟩
  | cons P rest ih =>
      dsimp only [findMaxGapAux]; have hsort_r : SortedByL rest := hsort.2
      have htop_r : TopLevelPairs rest := (List.pairwise_cons.mp htop).2
      have hsub_r : ∀ Q ∈ rest, Q ∈ full := fun Q hQ => hsub Q (List.mem_cons_of_mem P hQ)
      by_cases hskip : P.r.val < cur ∨ b ≤ P.l.val
      · simp only [hskip, ↓reduceIte]
        have hmiss_r : ∀ Q ∈ full, Q ∉ rest → cur < b → Q.r.val < cur ∨ b ≤ Q.l.val := fun Q hQ hnot hlt => by
          by_cases hQP : Q = P; · subst hQP; exact hskip
          · exact hmiss Q hQ (fun hm => by rcases List.mem_cons.mp hm with rfl | hr <;> contradiction) hlt
        obtain ⟨r1, r2, r3, r4, r5⟩ := ih ha0 hcur haBest hbest hbestB hsort_r htop_r hsub_r hmiss_r hbestUncov
        refine ⟨r1, r2, r3, r4, ?_⟩; have harea : areaInInterval (P :: rest) cur b = areaInInterval rest cur b := by
          dsimp only [areaInInterval]; congr 1; apply List.filter_congr; intro i _
          by_cases hin : decide (cur ≤ i.val ∧ i.val < b) = true
          · simp only [hin, Bool.true_and]; rw [decide_eq_true_eq] at hin; apply Bool.eq_iff_iff.mpr
            simp only [coveredByPairs_iff]; constructor
            · rintro ⟨Q, hQ, hQcov⟩; rcases List.mem_cons.mp hQ with rfl | hQr
              · dsimp [BracketPair.covers] at hQcov; rw [decide_eq_true_eq] at hQcov
                rcases hskip with h1 | h2 <;> omega
              · exact ⟨Q, hQr, hQcov⟩
            · rintro ⟨Q, hQr, hQcov⟩; exact ⟨Q, List.mem_cons_of_mem P hQr, hQcov⟩
          · simp only [Bool.eq_false_iff.mpr hin, Bool.false_and]
        rw [harea, List.length_cons]
        have hmle := Nat.mul_le_mul_left ((findMaxGapAux rest cur b bestA bestB).2 -
          (findMaxGapAux rest cur b bestA bestB).1) (show rest.length + 1 ≤ rest.length + 1 + 1 by omega)
        omega
      · simp only [hskip, ↓reduceIte]; let gapEnd := min P.l.val b
        have hgapEnd_le_b : gapEnd ≤ b := min_le_right _ _; have hgapEnd_le_Pl : gapEnd ≤ P.l.val := min_le_left _ _
        have hcur'_le : min b (P.r.val + 1) ≤ b := min_le_left _ _; have ha0' : a0 ≤ min b (P.r.val + 1) := by omega
        have hgapUncov : cur < gapEnd → ∀ Q ∈ full, Q.r.val < cur ∨ gapEnd ≤ Q.l.val := fun _ Q hQ => by
          by_cases hQP : Q = P; · subst hQP; exact Or.inr hgapEnd_le_Pl
          · by_cases hQr : Q ∈ rest
            · have := sorted_topLevel_strict hsort htop Q hQr; have := P.hle; exact Or.inr (by omega)
            · exact (hmiss Q hQ (fun hm => by rcases List.mem_cons.mp hm with rfl | hr <;> contradiction)
                (by omega)).elim Or.inl fun h2 => Or.inr (le_trans hgapEnd_le_b h2)
        have hmiss_r : ∀ Q ∈ full, Q ∉ rest → min b (P.r.val + 1) < b →
            Q.r.val < min b (P.r.val + 1) ∨ b ≤ Q.l.val := fun Q hQ _ _ => by
          by_cases hQP : Q = P; · subst hQP; exact Or.inl (by omega)
          · exact (hmiss Q hQ (fun hm => by rcases List.mem_cons.mp hm with rfl | hr <;> contradiction)
              (by omega)).elim (fun h1 => Or.inl (by omega)) Or.inr
        let nBest := if gapEnd - cur > bestB - bestA then (cur, gapEnd) else (bestA, bestB)
        have hnBest : a0 ≤ nBest.1 ∧ nBest.1 ≤ nBest.2 ∧ nBest.2 ≤ b ∧
            (nBest.1 < nBest.2 → ∀ Q ∈ full, Q.r.val < nBest.1 ∨ nBest.2 ≤ Q.l.val) := by
          by_cases hgt : gapEnd - cur > bestB - bestA <;> simp only [nBest, hgt, ↓reduceIte]
          · exact ⟨ha0, by dsimp [gapEnd]; omega, hgapEnd_le_b, fun hlt => hgapUncov hlt⟩
          · exact ⟨haBest, hbest, hbestB, hbestUncov⟩
        obtain ⟨r1, r2, r3, r4, r5⟩ := ih ha0' hcur'_le hnBest.1 hnBest.2.1 hnBest.2.2.1
          hsort_r htop_r hsub_r hmiss_r hnBest.2.2.2
        let resR := findMaxGapAux rest (min b (P.r.val + 1)) b nBest.1 nBest.2
        have hgap_le_res : gapEnd - cur ≤ resR.2 - resR.1 := by
          have hnle : gapEnd - cur ≤ nBest.2 - nBest.1 := by
            by_cases hgt : gapEnd - cur > bestB - bestA <;> [simp [nBest, hgt]; (simp [nBest, hgt]; omega)]
          have hmon_res : ∀ (qs' : List (BracketPair n)) c' bA bB, bA ≤ bB →
              bB - bA ≤ (findMaxGapAux qs' c' b bA bB).2 - (findMaxGapAux qs' c' b bA bB).1 := fun qs' => by
            induction qs' with
            | nil => intro c' bA bB _; dsimp [findMaxGapAux]; split_ifs <;> dsimp <;> omega
            | cons X xs ihx =>
                intro c' bA bB hbb; dsimp only [findMaxGapAux]; by_cases hxs : X.r.val < c' ∨ b ≤ X.l.val
                · simp only [hxs, ↓reduceIte]; exact ihx c' bA bB hbb
                · simp only [hxs, ↓reduceIte]; by_cases hgt : min X.l.val b - c' > bB - bA
                  · simp only [hgt, ↓reduceIte]; have := ihx (min b (X.r.val + 1)) c' (min X.l.val b) (by omega); omega
                  · simp only [hgt, ↓reduceIte]; exact ihx (min b (X.r.val + 1)) bA bB hbb
          exact le_trans hnle (hmon_res rest (min b (P.r.val + 1)) nBest.1 nBest.2 hnBest.2.1)
        refine ⟨r1, r2, r3, r4, ?_⟩
        change (b - cur) - areaInInterval (P :: rest) cur b ≤ (resR.2 - resR.1) * ((P :: rest).length + 1)
        let mid := max cur gapEnd; have hcur_mid : cur ≤ mid := le_max_left _ _
        have hmid_cur' : mid ≤ min b (P.r.val + 1) := by dsimp [mid, gapEnd]; have := P.hle; omega
        have hsp1 := areaInInterval_split (P :: rest) hcur_mid (le_trans hmid_cur' hcur'_le)
        have hsp2 := areaInInterval_split (P :: rest) hmid_cur' hcur'_le
        have hmid_area : areaInInterval (P :: rest) mid (min b (P.r.val + 1)) = min b (P.r.val + 1) - mid :=
          areaInInterval_pair_full P (P :: rest) List.mem_cons_self hmid_cur' (le_trans hcur'_le hb)
            (by dsimp [mid, gapEnd]; omega) (min_le_right _ _)
        have hrest_le : areaInInterval rest (min b (P.r.val + 1)) b ≤
            areaInInterval (P :: rest) (min b (P.r.val + 1)) b :=
          areaInInterval_mono _ _ fun i hi => by
            obtain ⟨Q, hQ, hQc⟩ := (coveredByPairs_iff rest i).mp hi
            exact (coveredByPairs_iff (P :: rest) i).mpr ⟨Q, List.mem_cons_of_mem P hQ, hQc⟩
        have hmid_le : mid - cur ≤ gapEnd - cur := by dsimp [mid]; omega
        rw [hsp1, hsp2, hmid_area, List.length_cons]
        have hr_mul : (resR.2 - resR.1) + (resR.2 - resR.1) * (rest.length + 1) =
            (resR.2 - resR.1) * (rest.length + 1 + 1) := by ring
        have hr5 : (b - min b (P.r.val + 1)) - areaInInterval rest (min b (P.r.val + 1)) b ≤
            (resR.2 - resR.1) * (rest.length + 1) := r5
        omega

/-- `[GMRS25 Size Lemma §4.1]` Soundness of `findMaxGap`: returns `[a', b') ⊆ [a, b)` uncovered
by `ps` with `(b' - a') * (ps.length + 1) ≥ (b - a) - areaInInterval ps a b`. -/
theorem findMaxGap_spec {n : Nat} (ps : List (BracketPair n)) {a b : Nat}
    (hab : a ≤ b) (hb : b ≤ n) (htop : TopLevelPairs ps) :
    let res := findMaxGap ps a b; a ≤ res.1 ∧ res.1 ≤ res.2 ∧ res.2 ≤ b ∧
    (res.1 < res.2 → ∀ P ∈ ps, P.r.val < res.1 ∨ res.2 ≤ P.l.val) ∧
    (b - a) - areaInInterval ps a b ≤ (res.2 - res.1) * (ps.length + 1) := by
  dsimp only [findMaxGap]
  have hres := findMaxGapAux_spec (sortPairsByL ps) (sortPairsByL ps) le_rfl hab hb le_rfl le_rfl hab
    (sortPairsByL_sorted ps) (sortPairsByL_topLevel htop) (fun _ h => h)
    (fun Q _ hnot => False.elim (hnot (by exact ‹Q ∈ sortPairsByL ps›))) (fun hlt => False.elim (Nat.lt_irrefl a hlt))
  have harea : areaInInterval (sortPairsByL ps) a b = areaInInterval ps a b := by
    dsimp only [areaInInterval]; congr 1; apply List.filter_congr; intro i _; rw [coveredByPairs_sortPairsByL]
  rw [harea, sortPairsByL_length] at hres; exact ⟨hres.1, hres.2.1, hres.2.2.1,
    fun hlt P hP => hres.2.2.2.1 hlt P ((mem_sortPairsByL ps P).mpr hP), hres.2.2.2.2⟩

/-- Helper grouping sorted disjoint pairs into maximal runs separated by empty gaps `≤ 1`. -/
def gapRunsAux {n : Nat} (curL curR : Nat) : List (BracketPair n) → List (Nat × Nat)
  | [] => [(curL, curR)]
  | Q :: rest => if Q.l.val ≤ curR + 2 then gapRunsAux curL Q.r.val rest
      else (curL, curR) :: gapRunsAux Q.l.val Q.r.val rest

/-- Partition sorted disjoint pairs into maximal `gap ≤ 1` runs `(L, R)`. -/
def gapRuns {n : Nat} : List (BracketPair n) → List (Nat × Nat)
  | [] => []
  | P :: rest => gapRunsAux P.l.val P.r.val rest
private theorem gapRunsAux_has_start {n : Nat} (a b : Nat) (hab : a ≤ b)
    (rest : List (BracketPair n)) (hafter : ∀ Q ∈ rest, b < Q.l.val)
    (hs : SortedByL rest) (ht : TopLevelPairs rest) :
    ∃ b', b ≤ b' ∧ (a, b') ∈ gapRunsAux a b rest := by
  induction rest generalizing b with
  | nil => exact ⟨b, le_rfl, List.mem_singleton_self _⟩
  | cons Q tl ih =>
      dsimp only [gapRunsAux]; have hQl := hafter Q List.mem_cons_self; have hQr := Q.hle; split_ifs
      · obtain ⟨b', hb', hmem⟩ := ih Q.r.val (by omega) (sorted_topLevel_strict hs ht) hs.2 (List.pairwise_cons.mp ht).2
        exact ⟨b', by omega, hmem⟩
      · exact ⟨b, le_rfl, List.mem_cons_self⟩
private theorem gapRunsAux_spec {n : Nat} (curL curR : Nat) (hcur : curL ≤ curR)
    (rest : List (BracketPair n)) (hs : SortedByL rest) (ht : TopLevelPairs rest)
    (hafter : ∀ Q ∈ rest, curR < Q.l.val) :
    let rs := gapRunsAux curL curR rest; rs ≠ [] ∧ (rs.Pairwise fun r₁ r₂ => r₁.2 + 3 ≤ r₂.1) ∧
    (∀ r ∈ rs, curL ≤ r.1 ∧ r.1 ≤ r.2 ∧
      (r.1 = curL ∨ ∃ Q ∈ rest, Q.l.val = r.1) ∧ (r.2 = curR ∨ ∃ Q ∈ rest, Q.r.val = r.2)) ∧
    (∀ Q ∈ rest, ∃ r ∈ rs, r.1 ≤ Q.l.val ∧ Q.r.val ≤ r.2) ∧
    (∀ x : Nat, (∃ r ∈ rs, r.1 ≤ x ∧ x ≤ r.2) →
      (∀ Q ∈ rest, ¬ (Q.l.val ≤ x ∧ x ≤ Q.r.val)) → ¬ (curL ≤ x ∧ x ≤ curR) →
      ((x = curR + 1 ∨ ∃ P ∈ rest, x = P.r.val + 1) ∧ ∃ Q ∈ rest, x + 1 = Q.l.val)) ∧
    ((rs.map fun r => r.2 - r.1 + 3).sum ≤ (curR - curL + 3) + (rest.map fun Q => Q.r.val - Q.l.val + 3).sum) := by
  induction rest generalizing curL curR with
  | nil =>
      dsimp only [gapRunsAux]
      refine ⟨by simp, List.pairwise_singleton _ _, fun r hr => ?_, fun _ h => (by cases h), ?_, by simp⟩
      · rcases List.mem_singleton.mp hr with rfl; exact ⟨le_rfl, hcur, Or.inl rfl, Or.inl rfl⟩
      · intro x ⟨r, hr, hx1, hx2⟩ _ hnot; rcases List.mem_singleton.mp hr with rfl; exact absurd ⟨hx1, hx2⟩ hnot
  | cons Q tl ih =>
      dsimp only [gapRunsAux]; have hs_tl := hs.2; have ht_tl := (List.pairwise_cons.mp ht).2
      have hQ_gt : curR < Q.l.val := hafter Q List.mem_cons_self; have hQl := Q.hle
      have hafter_tl : ∀ X ∈ tl, Q.r.val < X.l.val := sorted_topLevel_strict hs ht
      by_cases hmerge : Q.l.val ≤ curR + 2
      · simp only [hmerge, ↓reduceIte]; have hrec := ih curL Q.r.val (by omega) hs_tl ht_tl hafter_tl
        dsimp only at hrec; refine ⟨hrec.1, hrec.2.1, fun r hr => ?_, fun X hX => ?_, ?_, ?_⟩
        · have h := hrec.2.2.1 r hr; refine ⟨h.1, h.2.1,
            h.2.2.1.elim Or.inl fun ⟨X, hX, hXeq⟩ => Or.inr ⟨X, List.mem_cons_of_mem Q hX, hXeq⟩,
            h.2.2.2.elim (fun h2 => Or.inr ⟨Q, List.mem_cons_self, h2.symm⟩)
              fun ⟨X, hX, hXeq⟩ => Or.inr ⟨X, List.mem_cons_of_mem Q hX, hXeq⟩⟩
        · rcases List.mem_cons.mp hX with hXQ | hXtl
          · rw [hXQ]; obtain ⟨b', hb', hmem'⟩ := gapRunsAux_has_start curL Q.r.val (by omega) tl hafter_tl hs_tl ht_tl
            exact ⟨(curL, b'), hmem', by omega, hb'⟩
          · exact hrec.2.2.2.1 X hXtl
        · intro x hx hnot_all hnot_cur; have hnot_Q := hnot_all Q List.mem_cons_self
          have hnot_tl : ∀ X ∈ tl, ¬ (X.l.val ≤ x ∧ x ≤ X.r.val) := fun X hX => hnot_all X (List.mem_cons_of_mem Q hX)
          by_cases hx_curQ : curL ≤ x ∧ x ≤ Q.r.val
          · exact ⟨Or.inl (by omega), Q, List.mem_cons_self, by omega⟩
          · have hstep := hrec.2.2.2.2.1 x hx hnot_tl hx_curQ; obtain ⟨X, hX, hXeq⟩ := hstep.2
            exact ⟨hstep.1.elim (fun h1 => Or.inr ⟨Q, List.mem_cons_self, h1⟩)
              fun ⟨P, hP, hPeq⟩ => Or.inr ⟨P, List.mem_cons_of_mem Q hP, hPeq⟩, X, List.mem_cons_of_mem Q hX, hXeq⟩
        · have hle := hrec.2.2.2.2.2; rw [List.map_cons, List.sum_cons]; omega
      · simp only [hmerge, ↓reduceIte]; have hrec := ih Q.l.val Q.r.val hQl hs_tl ht_tl hafter_tl; dsimp only at hrec
        refine ⟨by simp, List.pairwise_cons.mpr ⟨fun r hr => ?_, hrec.2.1⟩, fun r hr => ?_, fun X hX => ?_, ?_, ?_⟩
        · have hr1 := (hrec.2.2.1 r hr).1; omega
        · rcases List.mem_cons.mp hr with rfl | hrtl
          · exact ⟨le_rfl, hcur, Or.inl rfl, Or.inl rfl⟩
          · have hr' := hrec.2.2.1 r hrtl; refine ⟨by omega, hr'.2.1,
              hr'.2.2.1.elim (fun h1 => Or.inr ⟨Q, List.mem_cons_self, h1.symm⟩)
                fun ⟨X, hX, hXeq⟩ => Or.inr ⟨X, List.mem_cons_of_mem Q hX, hXeq⟩,
              hr'.2.2.2.elim (fun h2 => Or.inr ⟨Q, List.mem_cons_self, h2.symm⟩)
                fun ⟨X, hX, hXeq⟩ => Or.inr ⟨X, List.mem_cons_of_mem Q hX, hXeq⟩⟩
        · rcases List.mem_cons.mp hX with hXQ | hXtl
          · rw [hXQ]; obtain ⟨b', hb', hmem'⟩ := gapRunsAux_has_start Q.l.val Q.r.val hQl tl hafter_tl hs_tl ht_tl
            exact ⟨(Q.l.val, b'), List.mem_cons_of_mem _ hmem', le_rfl, hb'⟩
          · obtain ⟨r, hr, hr1, hr2⟩ := hrec.2.2.2.1 X hXtl; exact ⟨r, List.mem_cons_of_mem _ hr, hr1, hr2⟩
        · intro x ⟨r, hr, hx1, hx2⟩ hnot_all hnot_cur; rcases List.mem_cons.mp hr with rfl | hrtl
          · exact absurd ⟨hx1, hx2⟩ hnot_cur
          · have hnot_Q := hnot_all Q List.mem_cons_self
            have hnot_tl : ∀ X ∈ tl, ¬ (X.l.val ≤ x ∧ x ≤ X.r.val) := fun X hX => hnot_all X (List.mem_cons_of_mem Q hX)
            have hstep := hrec.2.2.2.2.1 x ⟨r, hrtl, hx1, hx2⟩ hnot_tl hnot_Q; obtain ⟨X, hX, hXeq⟩ := hstep.2
            exact ⟨hstep.1.elim (fun h1 => Or.inr ⟨Q, List.mem_cons_self, h1⟩)
              fun ⟨P, hP, hPeq⟩ => Or.inr ⟨P, List.mem_cons_of_mem Q hP, hPeq⟩, X, List.mem_cons_of_mem Q hX, hXeq⟩
        · have hle := hrec.2.2.2.2.2; rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]; omega

/-- Wrap a list of `(L, R)` runs into `BracketPair n` of color `c` via `[L - 1, R + 1]`. -/
def wrapRuns {n : Nat} (c : BracketColor) (rs : List (Nat × Nat)) : List (BracketPair n) :=
  rs.filterMap fun r =>
    if h : 0 < r.1 ∧ r.1 ≤ r.2 ∧ r.2 + 1 < n then
      some ⟨c, ⟨r.1 - 1, by omega⟩, ⟨r.2 + 1, h.2.2⟩, Fin.mk_le_mk.mpr (by omega)⟩
    else none

/-- `[GMRS25 Algorithm 3 Move]` Transform top-level pairs around gap `[a, b)` into
`MonotoneSeparated` pairs over `[moveA, moveB)`: untouched `redLeft`/`blueRight`, wrapped
`blueLeft` (`.red`), and wrapped `redRight` (`.blue`). -/
def movePairs {n : Nat} (ps : List (BracketPair n)) (a b : Nat) : List (BracketPair n) :=
  let redLeft := ps.filter fun P => P.color == .red && decide (P.r.val < a)
  let blueRight := ps.filter fun P => P.color == .blue && decide (b ≤ P.l.val)
  let redRightS := sortPairsByL (ps.filter fun P => P.color == .red && decide (b ≤ P.l.val))
  let blueLeftS := sortPairsByL (ps.filter fun P => P.color == .blue && decide (P.r.val < a))
  redLeft ++ wrapRuns .red (gapRuns blueLeftS) ++ wrapRuns .blue (gapRuns redRightS) ++ blueRight

/-- Adjusted left endpoint of `I_new` after `Move` (`≥ a`, at most `a + 1`). -/
def moveA {n : Nat} (ps : List (BracketPair n)) (a : Nat) : Nat :=
  if (ps.filter fun P => P.color == .blue && decide (P.r.val < a)).any fun P => decide (P.r.val + 1 == a)
  then a + 1 else a

/-- Adjusted right endpoint of `I_new` after `Move` (`≤ b`, at least `b - 1`). -/
def moveB {n : Nat} (ps : List (BracketPair n)) (b : Nat) : Nat :=
  if (ps.filter fun P => P.color == .red && decide (b ≤ P.l.val)).any fun P => decide (P.l.val == b)
  then b - 1 else b

/-- Single-run witness partial symbol assignment for `Move` over `redRuns` and `blueRuns`. -/
def moveAssign {n : Nat} (redRuns blueRuns : List (Nat × Nat))
    (σ_in : BracketPartial n) : BracketPartial n := fun i =>
  match σ_in i with
  | some τ => some τ
  | none =>
      match redRuns.find? fun r => decide (r.1 - 1 == i.val || r.2 + 1 == i.val || (r.1 ≤ i.val ∧ i.val ≤ r.2)) with
      | some r =>
          if i.val = r.1 - 1 then if h : r.2 + 1 < n then some ⟨.lBlue, ⟨r.2 + 1, h⟩⟩ else none
          else if i.val = r.2 + 1 then if h : r.1 - 1 < n then some ⟨.rBlue, ⟨r.1 - 1, h⟩⟩ else none
          else some ⟨.tRed, i⟩
      | none =>
          match blueRuns.find? fun r =>
              decide (r.1 - 1 == i.val || r.2 + 1 == i.val || (r.1 ≤ i.val ∧ i.val ≤ r.2)) with
          | some r =>
              if i.val = r.1 - 1 then if h : r.2 + 1 < n then some ⟨.lRed, ⟨r.2 + 1, h⟩⟩ else none
              else if i.val = r.2 + 1 then if h : r.1 - 1 < n then some ⟨.rRed, ⟨r.1 - 1, h⟩⟩ else none
              else some ⟨.tBlue, i⟩
          | none => none
private theorem closedConfig_red_r_lt {n : Nat} {σ : BracketPartial n} {ps : List (BracketPair n)}
    (hcc : ClosedConfig σ) (hce : ConfigExtends ps σ) {P : BracketPair n} (hP : P ∈ ps)
    (hcol : P.color = .red) : P.r.val + 1 < n := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) P.r.isLt; cases n with | zero => cases hn | succ m =>
    by_contra hge; have hm : P.r = ⟨m, by omega⟩ := Fin.ext (by have := P.r.isLt; dsimp; omega)
    have hsr := (hce P hP).2.1; rw [hm] at hsr
    have hax := hcc.1; dsimp only [falsifiesBracketAxiom] at hax; simp only [Bool.or_eq_false_iff] at hax
    have h1e := hax.1.1.1.1.2; rw [hsr] at h1e
    dsimp only [BracketPair.rightSym, BracketColor.closeKind, BracketColor.trivialKind] at h1e
    split_ifs at h1e <;> simp [hcol] at h1e
private theorem closedConfig_blue_l_pos {n : Nat} {σ : BracketPartial n} {ps : List (BracketPair n)}
    (hcc : ClosedConfig σ) (hce : ConfigExtends ps σ) {P : BracketPair n} (hP : P ∈ ps)
    (hcol : P.color = .blue) : 0 < P.l.val := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) P.l.isLt; cases n with | zero => cases hn | succ m =>
    by_contra hle; have h0 : P.l = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    have hsl := (hce P hP).1; rw [h0] at hsl
    have hax := hcc.1; dsimp only [falsifiesBracketAxiom] at hax; simp only [Bool.or_eq_false_iff] at hax
    have h1s := hax.1.1.1.1.1; rw [hsl] at h1s
    dsimp only [BracketPair.leftSym, BracketColor.openKind, BracketColor.trivialKind] at h1s
    split_ifs at h1s <;> simp [hcol] at h1s
private theorem gapRuns_spec {n : Nat} (qs : List (BracketPair n)) (hs : SortedByL qs) (ht : TopLevelPairs qs) :
    let rs := gapRuns qs; (rs.Pairwise fun r₁ r₂ => r₁.2 + 3 ≤ r₂.1) ∧
    (∀ r ∈ rs, r.1 ≤ r.2 ∧ (∃ Q ∈ qs, Q.l.val = r.1) ∧ (∃ Q ∈ qs, Q.r.val = r.2)) ∧
    (∀ Q ∈ qs, ∃ r ∈ rs, r.1 ≤ Q.l.val ∧ Q.r.val ≤ r.2) ∧
    (∀ x : Nat, (∃ r ∈ rs, r.1 ≤ x ∧ x ≤ r.2) → (∀ Q ∈ qs, ¬ (Q.l.val ≤ x ∧ x ≤ Q.r.val)) →
      (∃ P ∈ qs, x = P.r.val + 1) ∧ (∃ Q ∈ qs, x + 1 = Q.l.val)) ∧
    ((rs.map fun r => r.2 - r.1 + 3).sum ≤ (qs.map fun Q => Q.r.val - Q.l.val + 3).sum) := by
  cases qs with | nil => simp [gapRuns] | cons P rest =>
    dsimp only [gapRuns]; have hg := gapRunsAux_spec P.l.val P.r.val P.hle rest hs.2 (List.pairwise_cons.mp ht).2
      (sorted_topLevel_strict hs ht); dsimp only at hg
    refine ⟨hg.2.1, fun r hr => ?_, fun Q hQ => ?_, fun x hx hnot => ?_, ?_⟩
    · have h1 := hg.2.2.1 r hr; refine ⟨h1.2.1, ?_, ?_⟩
      · exact h1.2.2.1.elim (fun heq => ⟨P, List.mem_cons_self, heq.symm⟩)
          fun ⟨Q, hQ, hQeq⟩ => ⟨Q, List.mem_cons_of_mem P hQ, hQeq⟩
      · exact h1.2.2.2.elim (fun heq => ⟨P, List.mem_cons_self, heq.symm⟩)
          fun ⟨Q, hQ, hQeq⟩ => ⟨Q, List.mem_cons_of_mem P hQ, hQeq⟩
    · rcases List.mem_cons.mp hQ with hQP | hQr
      · rw [hQP]; obtain ⟨b', hb', hmem'⟩ := gapRunsAux_has_start P.l.val P.r.val P.hle rest
          (sorted_topLevel_strict hs ht) hs.2 (List.pairwise_cons.mp ht).2
        exact ⟨(P.l.val, b'), hmem', le_rfl, hb'⟩
      · exact hg.2.2.2.1 Q hQr
    · have hst := hg.2.2.2.2.1 x hx (fun Q hQ => hnot Q (List.mem_cons_of_mem P hQ)) (hnot P List.mem_cons_self)
      obtain ⟨Q, hQ, hQeq⟩ := hst.2; exact ⟨hst.1.elim (fun h1 => ⟨P, List.mem_cons_self, h1⟩)
        fun ⟨Q, hQ, hQeq⟩ => ⟨Q, List.mem_cons_of_mem P hQ, hQeq⟩, Q, List.mem_cons_of_mem P hQ, hQeq⟩
    · rw [List.map_cons, List.sum_cons]; exact hg.2.2.2.2.2
private theorem mem_wrapRuns_iff {n : Nat} {c : BracketColor} {rs : List (Nat × Nat)}
    (hb : ∀ r ∈ rs, 0 < r.1 ∧ r.1 ≤ r.2 ∧ r.2 + 1 < n) (Q : BracketPair n) :
    Q ∈ wrapRuns c rs ↔ ∃ r ∈ rs, Q.color = c ∧ Q.l.val = r.1 - 1 ∧ Q.r.val = r.2 + 1 := by
  dsimp only [wrapRuns]; rw [List.mem_filterMap]; constructor
  · rintro ⟨r, hr, hsome⟩; have hbr := hb r hr; by_cases hok : 0 < r.1 ∧ r.1 ≤ r.2 ∧ r.2 + 1 < n
    · simp [hok] at hsome; rcases hsome with rfl; exact ⟨r, hr, rfl, rfl, rfl⟩
    · exact False.elim (hok hbr)
  · rintro ⟨r, hr, hc, hl, hrr⟩; have hbr := hb r hr; refine ⟨r, hr, ?_⟩
    by_cases hok : 0 < r.1 ∧ r.1 ≤ r.2 ∧ r.2 + 1 < n
    · simp [hok]; cases Q; dsimp only at hc hl hrr; subst hc; simp [Fin.ext_iff, hl, hrr]
    · exact False.elim (hok hbr)
private theorem wrapRuns_pairLen_sum {n : Nat} {c : BracketColor} (rs : List (Nat × Nat))
    (hb : ∀ r ∈ rs, 0 < r.1 ∧ r.1 ≤ r.2 ∧ r.2 + 1 < n) :
    ((wrapRuns (n := n) c rs).map fun P => P.r.val - P.l.val + 1).sum ≤ (rs.map fun r => r.2 - r.1 + 3).sum := by
  induction rs with | nil => simp [wrapRuns] | cons r tl ih =>
    obtain ⟨hr1, hr12, hr2⟩ := hb r List.mem_cons_self
    have htl := ih fun x hx => hb x (List.mem_cons_of_mem r hx); dsimp only [wrapRuns] at htl ⊢
    rw [List.filterMap_cons, dite_eq_left_of_eq_true (eq_true ⟨hr1, hr12, hr2⟩)]
    simp only [List.map_cons, List.sum_cons]; omega
private theorem runs_pairwise_trichotomy (rs : List (Nat × Nat))
    (hpw : rs.Pairwise fun r₁ r₂ => r₁.2 + 3 ≤ r₂.1) {r₁ r₂ : Nat × Nat} (h₁ : r₁ ∈ rs) (h₂ : r₂ ∈ rs) :
    r₁ = r₂ ∨ r₁.2 + 3 ≤ r₂.1 ∨ r₂.2 + 3 ≤ r₁.1 := by
  induction rs with | nil => cases h₁ | cons r tl ih =>
    have hp := List.pairwise_cons.mp hpw
    rcases List.mem_cons.mp h₁ with rfl | h₁t <;> rcases List.mem_cons.mp h₂ with rfl | h₂t
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (hp.1 r₂ h₂t))
    · exact Or.inr (Or.inr (hp.1 r₁ h₁t))
    · exact ih hp.2 h₁t h₂t
private theorem closedConfig_red_blue_adj_ne {n : Nat} {σ : BracketPartial n}
    {ps : List (BracketPair n)} (hcc : ClosedConfig σ) (hce : ConfigExtends ps σ)
    {P Q : BracketPair n} (hP : P ∈ ps) (hQ : Q ∈ ps) (hPc : P.color = .red) (hQc : Q.color = .blue) :
    P.r.val + 1 ≠ Q.l.val := fun heq => by
  have hax := hcc.1; dsimp only [falsifiesBracketAxiom] at hax; simp only [Bool.or_eq_false_iff] at hax
  have hbad := List.any_eq_false.mp hax.2 P.r (List.mem_finRange _); have hlt1 : P.r.val + 1 < n := by omega
  simp only [hlt1, ↓reduceDIte] at hbad; have h1 : (⟨P.r.val + 1, hlt1⟩ : Fin n) = Q.l := Fin.ext (by dsimp; omega)
  rw [(hce P hP).2.1, h1, (hce Q hQ).1] at hbad
  dsimp [BracketPair.rightSym, BracketPair.leftSym, BracketColor.closeKind,
    BracketColor.openKind, BracketColor.trivialKind] at hbad
  split_ifs at hbad <;> simp [isForbiddenAdjKind, hPc, hQc] at hbad
private theorem find?_run_eq_some {n : Nat} (rs : List (Nat × Nat))
    (hpw : rs.Pairwise fun r₁ r₂ => r₁.2 + 3 ≤ r₂.1)
    (hb : ∀ r ∈ rs, 0 < r.1 ∧ r.1 ≤ r.2 ∧ r.2 + 1 < n) (r₀ : Nat × Nat) (hr₀ : r₀ ∈ rs) (i : Fin n)
    (hit : decide (r₀.1 - 1 == i.val || r₀.2 + 1 == i.val || (r₀.1 ≤ i.val ∧ i.val ≤ r₀.2)) = true) :
    rs.find? (fun r => decide (r.1 - 1 == i.val || r.2 + 1 == i.val || (r.1 ≤ i.val ∧ i.val ≤ r.2))) = some r₀ := by
  induction rs with | nil => cases hr₀ | cons r tl ih =>
    have hp := List.pairwise_cons.mp hpw
    obtain ⟨hr1, hr12, hr2⟩ := hb r List.mem_cons_self; obtain ⟨hr01, hr012, hr02⟩ := hb r₀ hr₀
    have hit_bd : r₀.1 - 1 ≤ i.val ∧ i.val ≤ r₀.2 + 1 := by
      simp only [decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hit; rcases hit with (h | h) | h <;> omega
    by_cases hrr : r = r₀
    · subst hrr; dsimp only [List.find?_cons]; rw [hit]
    · have htl : r₀ ∈ tl := (List.mem_cons.mp hr₀).resolve_left (Ne.symm hrr); have hsep := hp.1 r₀ htl
      have hf : decide (r.1 - 1 == i.val || r.2 + 1 == i.val || (r.1 ≤ i.val ∧ i.val ≤ r.2)) = false := by
        simp only [decide_eq_false_iff_not, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_and]
        exact ⟨⟨by omega, by omega⟩, fun _ => by omega⟩
      dsimp only [List.find?_cons]; rw [hf]; exact ih hp.2 (fun x hx => hb x (List.mem_cons_of_mem r hx)) htl
private theorem topLevelPairs_wrapRuns {n : Nat} (c : BracketColor) (rs : List (Nat × Nat))
    (hpw : rs.Pairwise fun r₁ r₂ => r₁.2 + 3 ≤ r₂.1) : TopLevelPairs (wrapRuns (n := n) c rs) := by
  dsimp only [TopLevelPairs, wrapRuns]; refine hpw.filterMap _ fun r₁ r₂ hr12 x h₁ y h₂ => ?_
  by_cases ok₁ : 0 < r₁.1 ∧ r₁.1 ≤ r₁.2 ∧ r₁.2 + 1 < n
  · simp [ok₁] at h₁; by_cases ok₂ : 0 < r₂.1 ∧ r₂.1 ≤ r₂.2 ∧ r₂.2 + 1 < n
    · simp [ok₂] at h₂; subst h₁; subst h₂; exact Or.inl (by dsimp [pairsDisjoint]; omega)
    · simp [ok₂] at h₂
  · simp [ok₁] at h₁
private theorem topLevelPairs_append {n : Nat} {xs ys : List (BracketPair n)}
    (hx : TopLevelPairs xs) (hy : TopLevelPairs ys) (hxy : ∀ P ∈ xs, ∀ Q ∈ ys, pairsDisjoint P Q) :
    TopLevelPairs (xs ++ ys) := List.pairwise_append.mpr ⟨hx, hy, hxy⟩
private theorem filter_part_sum_len {n : Nat} {a b : Nat} (hab : a ≤ b)
    (l : List (BracketPair n)) (hl : ∀ P ∈ l, P.r.val < a ∨ b ≤ P.l.val) :
    ((l.filter fun P => P.color == .red && decide (P.r.val < a)).map fun P => P.r.val - P.l.val + 1).sum +
      ((l.filter fun P => P.color == .blue && decide (P.r.val < a)).map fun P => P.r.val - P.l.val + 1).sum +
      ((l.filter fun P => P.color == .red && decide (b ≤ P.l.val)).map fun P => P.r.val - P.l.val + 1).sum +
      ((l.filter fun P => P.color == .blue && decide (b ≤ P.l.val)).map fun P => P.r.val - P.l.val + 1).sum =
      (l.map fun P => P.r.val - P.l.val + 1).sum ∧
    (l.filter fun P => P.color == .blue && decide (P.r.val < a)).length +
      (l.filter fun P => P.color == .red && decide (b ≤ P.l.val)).length ≤ l.length := by
  have hrb : (BracketColor.red == BracketColor.blue) = false := rfl
  have hbr : (BracketColor.blue == BracketColor.red) = false := rfl
  induction l with | nil => simp | cons P tl ih =>
    obtain ⟨htl1, htl2⟩ := ih fun Q hQ => hl Q (List.mem_cons_of_mem P hQ); have hle := P.hle
    rcases hl P List.mem_cons_self with h1 | h2
    · have hn : ¬(b ≤ P.l.val) := by omega
      cases hcol : P.color <;> simp only [List.filter_cons, hcol, beq_self_eq_true, hrb, hbr,
        decide_eq_true h1, decide_eq_false hn, Bool.true_and, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, List.sum_cons, List.length_cons] <;> omega
    · have hn : ¬(P.r.val < a) := by omega
      cases hcol : P.color <;> simp only [List.filter_cons, hcol, beq_self_eq_true, hrb, hbr,
        decide_eq_false hn, decide_eq_true h2, Bool.true_and, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, List.sum_cons, List.length_cons] <;> omega
private theorem moveAssign_eq_some_of_in {n : Nat} (redRuns blueRuns : List (Nat × Nat))
    (σ_in : BracketPartial n) {i : Fin n} {τ : BracketSym n}
    (h : σ_in i = some τ) : moveAssign redRuns blueRuns σ_in i = some τ := by dsimp [moveAssign]; rw [h]
private theorem moveAssign_redL {n : Nat} (redRuns blueRuns : List (Nat × Nat))
    (σ_in : BracketPartial n) (hrr_pw : redRuns.Pairwise fun r₁ r₂ => r₁.2 + 3 ≤ r₂.1)
    (hrr_hb : ∀ r ∈ redRuns, 0 < r.1 ∧ r.1 ≤ r.2 ∧ r.2 + 1 < n)
    {r : Nat × Nat} (hr : r ∈ redRuns) (h : r.1 - 1 < n) (hnone : σ_in ⟨r.1 - 1, h⟩ = none) :
    moveAssign redRuns blueRuns σ_in ⟨r.1 - 1, h⟩ = some ⟨.lBlue, ⟨r.2 + 1, (hrr_hb r hr).2.2⟩⟩ := by
  have hrb := hrr_hb r hr; dsimp [moveAssign]; rw [hnone]; dsimp
  rw [find?_run_eq_some redRuns hrr_pw hrr_hb r hr ⟨r.1 - 1, h⟩ (by simp)]; dsimp; split_ifs <;> first | rfl | omega
private theorem moveAssign_redR {n : Nat} (redRuns blueRuns : List (Nat × Nat))
    (σ_in : BracketPartial n) (hrr_pw : redRuns.Pairwise fun r₁ r₂ => r₁.2 + 3 ≤ r₂.1)
    (hrr_hb : ∀ r ∈ redRuns, 0 < r.1 ∧ r.1 ≤ r.2 ∧ r.2 + 1 < n) {r : Nat × Nat} (hr : r ∈ redRuns)
    (hnone : σ_in ⟨r.2 + 1, (hrr_hb r hr).2.2⟩ = none) :
    moveAssign redRuns blueRuns σ_in ⟨r.2 + 1, (hrr_hb r hr).2.2⟩ =
      some ⟨.rBlue, ⟨r.1 - 1, by obtain ⟨_, _, _⟩ := hrr_hb r hr; omega⟩⟩ := by
  have hrb := hrr_hb r hr; dsimp [moveAssign]; rw [hnone]; dsimp
  rw [find?_run_eq_some redRuns hrr_pw hrr_hb r hr ⟨r.2 + 1, hrb.2.2⟩ (by simp)]
  dsimp; split_ifs <;> first | rfl | omega
private theorem moveAssign_red_none {n : Nat} (redRuns blueRuns : List (Nat × Nat))
    (hrr_hb : ∀ r ∈ redRuns, 0 < r.1 ∧ r.1 ≤ r.2 ∧ r.2 + 1 < n)
    (hbl_hb : ∀ r ∈ blueRuns, 0 < r.1 ∧ r.1 ≤ r.2 ∧ r.2 + 1 < n)
    (hsep_rb : ∀ r ∈ redRuns, ∀ s ∈ blueRuns, s.2 + 4 ≤ r.1) {s : Nat × Nat} (hs : s ∈ blueRuns)
    (k : Fin n) (hk : k.val ≤ s.2 + 1) :
    redRuns.find? (fun x => decide (x.1 - 1 == k.val || x.2 + 1 == k.val || (x.1 ≤ k.val ∧ k.val ≤ x.2))) = none := by
  rw [List.find?_eq_none]; intro x hx; obtain ⟨_, _, _⟩ := hrr_hb x hx; have := hbl_hb s hs; have := hsep_rb x hx s hs
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_and]
  exact ⟨⟨by omega, by omega⟩, fun _ => by omega⟩
private theorem moveAssign_blueL {n : Nat} (redRuns blueRuns : List (Nat × Nat))
    (σ_in : BracketPartial n) (hbl_pw : blueRuns.Pairwise fun r₁ r₂ => r₁.2 + 3 ≤ r₂.1)
    (hrr_hb : ∀ r ∈ redRuns, 0 < r.1 ∧ r.1 ≤ r.2 ∧ r.2 + 1 < n)
    (hbl_hb : ∀ r ∈ blueRuns, 0 < r.1 ∧ r.1 ≤ r.2 ∧ r.2 + 1 < n)
    (hsep_rb : ∀ r ∈ redRuns, ∀ s ∈ blueRuns, s.2 + 4 ≤ r.1)
    {r : Nat × Nat} (hr : r ∈ blueRuns) (h : r.1 - 1 < n) (hnone : σ_in ⟨r.1 - 1, h⟩ = none) :
    moveAssign redRuns blueRuns σ_in ⟨r.1 - 1, h⟩ = some ⟨.lRed, ⟨r.2 + 1, (hbl_hb r hr).2.2⟩⟩ := by
  have hrb := hbl_hb r hr
  have hrn := moveAssign_red_none redRuns blueRuns hrr_hb hbl_hb hsep_rb hr ⟨r.1 - 1, h⟩ (by dsimp; omega)
  dsimp [moveAssign]; rw [hnone]; dsimp; rw [hrn]; dsimp
  rw [find?_run_eq_some blueRuns hbl_pw hbl_hb r hr ⟨r.1 - 1, h⟩ (by simp)]; dsimp; split_ifs <;> first | rfl | omega
private theorem moveAssign_blueR {n : Nat} (redRuns blueRuns : List (Nat × Nat))
    (σ_in : BracketPartial n) (hbl_pw : blueRuns.Pairwise fun r₁ r₂ => r₁.2 + 3 ≤ r₂.1)
    (hrr_hb : ∀ r ∈ redRuns, 0 < r.1 ∧ r.1 ≤ r.2 ∧ r.2 + 1 < n)
    (hbl_hb : ∀ r ∈ blueRuns, 0 < r.1 ∧ r.1 ≤ r.2 ∧ r.2 + 1 < n)
    (hsep_rb : ∀ r ∈ redRuns, ∀ s ∈ blueRuns, s.2 + 4 ≤ r.1)
    {r : Nat × Nat} (hr : r ∈ blueRuns) (hnone : σ_in ⟨r.2 + 1, (hbl_hb r hr).2.2⟩ = none) :
    moveAssign redRuns blueRuns σ_in ⟨r.2 + 1, (hbl_hb r hr).2.2⟩ =
      some ⟨.rRed, ⟨r.1 - 1, by obtain ⟨_, _, _⟩ := hbl_hb r hr; omega⟩⟩ := by
  have hrb := hbl_hb r hr
  have hrn := moveAssign_red_none redRuns blueRuns hrr_hb hbl_hb hsep_rb hr ⟨r.2 + 1, hrb.2.2⟩ (Nat.le_refl _)
  dsimp [moveAssign]; rw [hnone]; dsimp; rw [hrn]; dsimp
  rw [find?_run_eq_some blueRuns hbl_pw hbl_hb r hr ⟨r.2 + 1, hrb.2.2⟩ (by simp)]
  dsimp; split_ifs <;> first | rfl | omega
private theorem moveAssign_cases {n : Nat} {redRuns blueRuns : List (Nat × Nat)}
    {σ_in : BracketPartial n} (hrr_hb : ∀ r ∈ redRuns, 0 < r.1 ∧ r.1 ≤ r.2 ∧ r.2 + 1 < n)
    (hbl_hb : ∀ r ∈ blueRuns, 0 < r.1 ∧ r.1 ≤ r.2 ∧ r.2 + 1 < n) {i : Fin n} {τ : BracketSym n}
    (hσi : moveAssign redRuns blueRuns σ_in i = some τ) :
    σ_in i = some τ ∨
    (σ_in i = none ∧ (
      (∃ r ∈ redRuns, (i.val = r.1 - 1 ∧ τ.kind = .lBlue ∧ τ.ptr.val = r.2 + 1) ∨
        (i.val = r.2 + 1 ∧ τ.kind = .rBlue ∧ τ.ptr.val = r.1 - 1) ∨
        (r.1 ≤ i.val ∧ i.val ≤ r.2 ∧ τ = ⟨.tRed, i⟩)) ∨
      (∃ r ∈ blueRuns, (i.val = r.1 - 1 ∧ τ.kind = .lRed ∧ τ.ptr.val = r.2 + 1) ∨
        (i.val = r.2 + 1 ∧ τ.kind = .rRed ∧ τ.ptr.val = r.1 - 1) ∨
        (r.1 ≤ i.val ∧ i.val ≤ r.2 ∧ τ = ⟨.tBlue, i⟩)))) := by
  dsimp only [moveAssign] at hσi; cases h0 : σ_in i with
  | some _ => rw [h0] at hσi; cases hσi; exact Or.inl rfl
  | none =>
    rw [h0] at hσi; dsimp only at hσi; right; refine ⟨rfl, ?_⟩
    have hrun : ∀ (runs : List (Nat × Nat)) (kl kr kt : BracketKind),
        (∀ r ∈ runs, 0 < r.1 ∧ r.1 ≤ r.2 ∧ r.2 + 1 < n) → ∀ r, runs.find?
          (fun r => decide (r.1 - 1 == i.val || r.2 + 1 == i.val || (r.1 ≤ i.val ∧ i.val ≤ r.2))) = some r →
        (if i.val = r.1 - 1 then if h : r.2 + 1 < n then some ⟨kl, ⟨r.2 + 1, h⟩⟩ else none
         else if i.val = r.2 + 1 then if h : r.1 - 1 < n then some ⟨kr, ⟨r.1 - 1, h⟩⟩ else none
         else some ⟨kt, i⟩) = some τ →
        ∃ r ∈ runs, (i.val = r.1 - 1 ∧ τ.kind = kl ∧ τ.ptr.val = r.2 + 1) ∨
          (i.val = r.2 + 1 ∧ τ.kind = kr ∧ τ.ptr.val = r.1 - 1) ∨ (r.1 ≤ i.val ∧ i.val ≤ r.2 ∧ τ = ⟨kt, i⟩) := by
      intro runs kl kr kt hb r hf hres
      have hr := List.mem_of_find?_eq_some hf; have hp := List.find?_some hf; have := hb r hr
      simp only [decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hp; refine ⟨r, hr, ?_⟩
      by_cases heq1 : i.val = r.1 - 1
      · simp only [heq1, ↓reduceIte, show r.2 + 1 < n by omega, ↓reduceDIte] at hres
        cases hres; exact Or.inl ⟨heq1, rfl, rfl⟩
      · by_cases heq2 : i.val = r.2 + 1
        · simp only [heq2, show r.2 + 1 ≠ r.1 - 1 by omega, ↓reduceIte, show r.1 - 1 < n by omega,
            ↓reduceDIte] at hres; cases hres; exact Or.inr (Or.inl ⟨heq2, rfl, rfl⟩)
        · simp only [heq1, ↓reduceIte, heq2] at hres; cases hres
          exact Or.inr (Or.inr
            ⟨by rcases hp with (h | h) | h <;> omega, by rcases hp with (h | h) | h <;> omega, rfl⟩)
    cases hf1 : redRuns.find?
        (fun r => decide (r.1 - 1 == i.val || r.2 + 1 == i.val || (r.1 ≤ i.val ∧ i.val ≤ r.2))) with
    | some r => rw [hf1] at hσi; exact Or.inl (hrun redRuns .lBlue .rBlue .tRed hrr_hb r hf1 hσi)
    | none =>
        rw [hf1] at hσi; dsimp only at hσi; cases hf2 : blueRuns.find?
            (fun r => decide (r.1 - 1 == i.val || r.2 + 1 == i.val || (r.1 ≤ i.val ∧ i.val ≤ r.2))) with
        | none => rw [hf2] at hσi; cases hσi
        | some r => rw [hf2] at hσi; exact Or.inr (hrun blueRuns .lRed .rRed .tBlue hbl_hb r hf2 hσi)
private theorem moveAssign_closedConfig {n : Nat} (redRuns blueRuns : List (Nat × Nat))
    (σ_in : BracketPartial n) (hcc_in : ClosedConfig σ_in)
    (hrr_pw : redRuns.Pairwise fun r₁ r₂ => r₁.2 + 3 ≤ r₂.1)
    (hbl_pw : blueRuns.Pairwise fun r₁ r₂ => r₁.2 + 3 ≤ r₂.1)
    (hrr_hb : ∀ r ∈ redRuns, 0 < r.1 ∧ r.1 ≤ r.2 ∧ r.2 + 1 < n)
    (hbl_hb : ∀ r ∈ blueRuns, 0 < r.1 ∧ r.1 ≤ r.2 ∧ r.2 + 1 < n)
    (hsep_rb : ∀ r ∈ redRuns, ∀ s ∈ blueRuns, s.2 + 4 ≤ r.1)
    (hrr_min : ∀ r ∈ redRuns, 1 < r.1) (hbl_max : ∀ s ∈ blueRuns, s.2 + 2 < n)
    (hrr_none : ∀ r ∈ redRuns, ∀ j : Fin n, (j.val = r.1 - 1 ∨ j.val = r.2 + 1) → σ_in j = none)
    (hbl_none : ∀ s ∈ blueRuns, ∀ j : Fin n, (j.val = s.1 - 1 ∨ j.val = s.2 + 1) → σ_in j = none)
    (hax3_rr : ∀ r ∈ redRuns, ∀ x sx, σ_in x = some sx → x.val < sx.ptr.val →
      sx.ptr.val < r.1 - 1 ∨ r.2 + 1 < x.val ∨ (r.1 ≤ x.val ∧ sx.ptr.val ≤ r.2))
    (hax3_bl : ∀ s ∈ blueRuns, ∀ x sx, σ_in x = some sx → x.val < sx.ptr.val →
      sx.ptr.val < s.1 - 1 ∨ s.2 + 1 < x.val ∨ (s.1 ≤ x.val ∧ sx.ptr.val ≤ s.2))
    (ha4_rr_left : ∀ s ∈ redRuns, ∀ j : Fin n, j.val + 1 = s.1 - 1 →
      ∀ σ₁, σ_in j = some σ₁ → σ₁.kind ≠ .rRed ∧ σ₁.kind ≠ .tRed)
    (ha4_bl_in : ∀ s ∈ blueRuns, ∀ (j k : Fin n), j.val + 1 = k.val → s.1 ≤ k.val →
      k.val ≤ s.2 → σ_in k = none → ∀ σ₁, σ_in j = some σ₁ → σ₁.kind ≠ .rRed ∧ σ₁.kind ≠ .tRed)
    (ha4_rr_in : ∀ r ∈ redRuns, ∀ (j k : Fin n), j.val + 1 = k.val → r.1 ≤ j.val →
      j.val ≤ r.2 → σ_in j = none → ∀ σ₂, σ_in k = some σ₂ → σ₂.kind ≠ .lBlue ∧ σ₂.kind ≠ .tBlue)
    (ha4_bl_right : ∀ r ∈ blueRuns, ∀ k : Fin n, r.2 + 2 = k.val →
      ∀ σ₂, σ_in k = some σ₂ → σ₂.kind ≠ .lBlue ∧ σ₂.kind ≠ .tBlue) :
    ClosedConfig (moveAssign redRuns blueRuns σ_in) := by
  let σ' := moveAssign redRuns blueRuns σ_in; change ClosedConfig σ'
  have hσ'_in : ∀ i τ, σ_in i = some τ → σ' i = some τ := fun i τ h => moveAssign_eq_some_of_in redRuns blueRuns σ_in h
  have hσ'_redL : ∀ r (hr : r ∈ redRuns) (h : r.1 - 1 < n),
      σ' ⟨r.1 - 1, h⟩ = some ⟨.lBlue, ⟨r.2 + 1, (hrr_hb r hr).2.2⟩⟩ :=
    fun r hr h => moveAssign_redL redRuns blueRuns σ_in hrr_pw hrr_hb hr h (hrr_none r hr _ (Or.inl rfl))
  have hσ'_redR : ∀ r (hr : r ∈ redRuns), σ' ⟨r.2 + 1, (hrr_hb r hr).2.2⟩ =
      some ⟨.rBlue, ⟨r.1 - 1, by obtain ⟨_, _, _⟩ := hrr_hb r hr; omega⟩⟩ :=
    fun r hr => moveAssign_redR redRuns blueRuns σ_in hrr_pw hrr_hb hr (hrr_none r hr _ (Or.inr rfl))
  have hσ'_blueL : ∀ s (hs : s ∈ blueRuns) (h : s.1 - 1 < n),
      σ' ⟨s.1 - 1, h⟩ = some ⟨.lRed, ⟨s.2 + 1, (hbl_hb s hs).2.2⟩⟩ := fun s hs h =>
    moveAssign_blueL redRuns blueRuns σ_in hbl_pw hrr_hb hbl_hb hsep_rb hs h (hbl_none s hs _ (Or.inl rfl))
  have hσ'_blueR : ∀ s (hs : s ∈ blueRuns), σ' ⟨s.2 + 1, (hbl_hb s hs).2.2⟩ =
      some ⟨.rRed, ⟨s.1 - 1, by obtain ⟨_, _, _⟩ := hbl_hb s hs; omega⟩⟩ :=
    fun s hs => moveAssign_blueR redRuns blueRuns σ_in hbl_pw hrr_hb hbl_hb hsep_rb hs (hbl_none s hs _ (Or.inr rfl))
  have hax_in := hcc_in.1; dsimp only [falsifiesBracketAxiom] at hax_in; simp only [Bool.or_eq_false_iff] at hax_in
  refine ⟨?_, ?_⟩
  · dsimp only [falsifiesBracketAxiom]; simp only [Bool.or_eq_false_iff]; refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · cases n with | zero => exact hax_in.1.1.1.1.1 | succ m =>
        have h0v : (0 : Fin (m + 1)).val = 0 := Fin.val_zero _
        dsimp at *; cases h0 : σ' (0 : Fin (m + 1)) with | none => rfl | some τ =>
          rcases moveAssign_cases hrr_hb hbl_hb h0 with hin | ⟨_, hrb | hbb⟩
          · have h1 := hax_in.1.1.1.1.1; rw [hin] at h1; exact h1
          · rcases hrb with ⟨r, hr, h1 | h2 | h3⟩ <;> dsimp at * <;> have := hrr_hb r hr <;>
              [have := hrr_min r hr; skip; skip] <;> omega
          · rcases hbb with ⟨s, hs, ⟨_, hk, _⟩ | ⟨_, _⟩ | ⟨_, _⟩⟩ <;> dsimp at * <;>
              [simp [hk]; have := hbl_hb s hs; have := hbl_hb s hs] <;> omega
    · cases n with | zero => exact hax_in.1.1.1.1.2 | succ m =>
        dsimp at *; cases hm : σ' ⟨m, Nat.lt_succ_self m⟩ with | none => rfl | some τ =>
          rcases moveAssign_cases hrr_hb hbl_hb hm with hin | ⟨_, hrb | hbb⟩
          · have h1 := hax_in.1.1.1.1.2; rw [hin] at h1; exact h1
          · rcases hrb with ⟨r, hr, ⟨_, _⟩ | ⟨_, hk, _⟩ | ⟨_, _⟩⟩ <;> dsimp at * <;>
              [have := hrr_hb r hr; simp [hk]; have := hrr_hb r hr] <;> omega
          · rcases hbb with ⟨s, hs, h1 | h2 | h3⟩ <;> dsimp at * <;> have := hbl_hb s hs <;>
              [skip; have := hbl_max s hs; have := hbl_max s hs] <;> omega
    · rw [List.any_eq_false]; intro i _; cases hσi : σ' i with | none => simp | some τ =>
        rcases moveAssign_cases hrr_hb hbl_hb hσi with hin | ⟨_, ⟨r, hr, ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, hτ⟩⟩ |
            ⟨s, hs, ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, hτ⟩⟩⟩ <;> dsimp at *
        · have hbad := List.any_eq_false.mp hax_in.1.1.1.2 i (List.mem_finRange _); rw [hin] at hbad; exact hbad
        · have := hrr_hb r hr; have hne : τ.ptr ≠ i := Fin.ne_of_val_ne (by omega); simp [hne]
        · have := hrr_hb r hr; have hne : τ.ptr ≠ i := Fin.ne_of_val_ne (by omega); simp [hne]
        · simp [hτ]
        · have := hbl_hb s hs; have hne : τ.ptr ≠ i := Fin.ne_of_val_ne (by omega); simp [hne]
        · have := hbl_hb s hs; have hne : τ.ptr ≠ i := Fin.ne_of_val_ne (by omega); simp [hne]
        · simp [hτ]
    · rw [List.any_eq_false]; intro i _; cases hσi : σ' i with | none => simp | some σi =>
        dsimp only; rcases moveAssign_cases hrr_hb hbl_hb hσi with hin |
            ⟨_, ⟨r, hr, ⟨h1, hk, hp⟩ | ⟨h2, hk, hp⟩ | ⟨_, _, hτ⟩⟩ | ⟨s, hs, ⟨h1, hk, hp⟩ | ⟨h2, hk, hp⟩ | ⟨_, _, hτ⟩⟩⟩
        · obtain ⟨σj, hσj⟩ := Option.isSome_iff_exists.mp (hcc_in.2 i σi hin); rw [hσ'_in _ _ hσj]
          have hbad := List.any_eq_false.mp hax_in.1.1.2 i (List.mem_finRange _)
          rw [hin] at hbad; dsimp only at hbad; rw [hσj] at hbad; exact hbad
        · have := hrr_hb r hr; rw [show σi.ptr = ⟨r.2 + 1, (hrr_hb r hr).2.2⟩ from Fin.ext hp, hσ'_redR r hr]
          simp [Fin.ext_iff, h1, hk, isMatchingPairKind]
        · have := hrr_hb r hr; rw [show σi.ptr = ⟨r.1 - 1, by omega⟩ from Fin.ext hp, hσ'_redL r hr _]
          simp [Fin.ext_iff, h2, decide_eq_false (show ¬(r.2 + 1 < r.1 - 1) by omega)]
        · subst hτ; dsimp only; rw [hσi]; simp [isMatchingPairKind]
        · have := hbl_hb s hs; rw [show σi.ptr = ⟨s.2 + 1, (hbl_hb s hs).2.2⟩ from Fin.ext hp, hσ'_blueR s hs]
          simp [Fin.ext_iff, h1, hk, isMatchingPairKind]
        · have := hbl_hb s hs; rw [show σi.ptr = ⟨s.1 - 1, by omega⟩ from Fin.ext hp, hσ'_blueL s hs _]
          simp [Fin.ext_iff, h2, decide_eq_false (show ¬(s.2 + 1 < s.1 - 1) by omega)]
        · subst hτ; dsimp only; rw [hσi]; simp [isMatchingPairKind]
    · rw [List.any_eq_false]; intro i _; cases hσi : σ' i with | none => simp | some σi =>
        dsimp only; let j := σi.ptr; cases hσj : σ' j with | none => simp | some σj =>
          dsimp only; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.any_eq_true]
          rintro ⟨⟨hij, hji⟩, i', hi', h3'⟩
          cases hσi' : σ' i' with | none => rw [hσi'] at h3'; cases h3' | some σi' =>
            rw [hσi'] at h3'; dsimp only at h3'
            cases hσj' : σ' σi'.ptr with | none => rw [hσj'] at h3'; cases h3' | some σj' =>
              rw [hσj'] at h3'; dsimp only at h3'; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h3'
              obtain ⟨hj'i', ⟨⟨hii', hij'⟩, hjj'⟩⟩ := h3'; have hij'_lt : i'.val < σi'.ptr.val := by omega
              have hpair : ∀ x sx, σ' x = some sx → x.val < sx.ptr.val → (σ_in x = some sx) ∨
                  (∃ r ∈ redRuns, x.val = r.1 - 1 ∧ sx.ptr.val = r.2 + 1) ∨
                  (∃ s ∈ blueRuns, x.val = s.1 - 1 ∧ sx.ptr.val = s.2 + 1) := fun x sx hσx hxlt => by
                rcases moveAssign_cases hrr_hb hbl_hb hσx with hin |
                    ⟨_, ⟨r, hr, ⟨h1, _, hp⟩ | ⟨_, _, _⟩ | ⟨_, _, hτ⟩⟩ |
                    ⟨s, hs, ⟨h1, _, hp⟩ | ⟨_, _, _⟩ | ⟨_, _, hτ⟩⟩⟩ <;>
                  [exact Or.inl hin; exact Or.inr (Or.inl ⟨r, hr, h1, hp⟩); (have := hrr_hb r hr; omega);
                   (subst hτ; exact absurd hxlt (Nat.lt_irrefl _)); exact Or.inr (Or.inr ⟨s, hs, h1, hp⟩);
                   (have := hbl_hb s hs; omega); (subst hτ; exact absurd hxlt (Nat.lt_irrefl _))]
              rcases hpair i σi hσi hij with hin1 | ⟨r₁, hr₁, _, _⟩ | ⟨s₁, hs₁, _, _⟩ <;>
                rcases hpair i' σi' hσi' hij'_lt with hin2 | ⟨r₂, hr₂, _, _⟩ | ⟨s₂, hs₂, _, _⟩
              · obtain ⟨σj_in, hσj_in⟩ := Option.isSome_iff_exists.mp (hcc_in.2 i σi hin1)
                obtain ⟨σj'_in, hσj'_in⟩ := Option.isSome_iff_exists.mp (hcc_in.2 i' σi' hin2)
                have heqj : σj_in = σj := Option.some.inj (by rw [← hσj, hσ'_in _ _ hσj_in])
                have heqj' : σj'_in = σj' := Option.some.inj (by rw [← hσj', hσ'_in _ _ hσj'_in])
                have hbad := List.any_eq_false.mp hax_in.1.2 i (List.mem_finRange _)
                simp only [hin1, hσj_in, heqj, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
                  hij, hji, true_and] at hbad
                have hbad' := List.any_eq_false.mp (Bool.eq_false_iff.mpr hbad) i' hi'
                simp only [hin2, hσj'_in, heqj', Bool.and_eq_true, beq_iff_eq,
                  decide_eq_true_eq, hj'i', hii', hij', hjj'] at hbad'
                exact hbad' ⟨trivial, ⟨trivial, trivial⟩, trivial⟩
              · have := hrr_hb r₂ hr₂; rcases hax3_rr r₂ hr₂ i σi hin1 hij with h | h | h <;> omega
              · have := hbl_hb s₂ hs₂; rcases hax3_bl s₂ hs₂ i σi hin1 hij with h | h | h <;> omega
              · have := hrr_hb r₁ hr₁; rcases hax3_rr r₁ hr₁ i' σi' hin2 hij'_lt with h | h | h <;> omega
              · rcases runs_pairwise_trichotomy redRuns hrr_pw hr₁ hr₂ with rfl | h | h <;> omega
              · have := hsep_rb r₁ hr₁ s₂ hs₂; have := hrr_hb r₁ hr₁; have := hbl_hb s₂ hs₂; omega
              · have := hbl_hb s₁ hs₁; rcases hax3_bl s₁ hs₁ i' σi' hin2 hij'_lt with h | h | h <;> omega
              · have := hsep_rb r₂ hr₂ s₁ hs₁; have := hrr_hb r₂ hr₂; have := hbl_hb s₁ hs₁; omega
              · rcases runs_pairwise_trichotomy blueRuns hbl_pw hs₁ hs₂ with rfl | h | h <;> omega
    · rw [List.any_eq_false]; intro j _; by_cases hj1 : j.val + 1 < n; swap; · simp [hj1]
      simp only [hj1, ↓reduceDIte]; let k : Fin n := ⟨j.val + 1, hj1⟩
      show ¬(match σ' j, σ' k with | some σ₁, some σ₂ => isForbiddenAdjKind σ₁.kind σ₂.kind | _, _ => false) = true
      cases hσ1 : σ' j with | none => simp | some σ₁ => cases hσ2 : σ' k with | none => simp | some σ₂ =>
        dsimp only; intro hbadt
        have hsp : (σ₁.kind = .rRed ∨ σ₁.kind = .tRed) ∧ (σ₂.kind = .lBlue ∨ σ₂.kind = .tBlue) := by
          dsimp only [isForbiddenAdjKind] at hbadt; rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true] at hbadt
          exact ⟨hbadt.1.imp eq_of_beq eq_of_beq, hbadt.2.imp eq_of_beq eq_of_beq⟩
        have hc1 : (σ_in j = some σ₁) ∨ (σ_in j = none ∧ ∃ r ∈ redRuns, r.1 ≤ j.val ∧ j.val ≤ r.2) ∨
            (∃ r ∈ blueRuns, j.val = r.2 + 1) := by
          rcases moveAssign_cases hrr_hb hbl_hb hσ1 with hin |
              ⟨hnone, ⟨r, hr, ⟨_, hkd, _⟩ | ⟨_, hkd, _⟩ | ⟨ha, hb, _⟩⟩ |
              ⟨r, hr, ⟨_, hkd, _⟩ | ⟨heq, _, _⟩ | ⟨_, _, hτ⟩⟩⟩ <;>
            [exact Or.inl hin; simp [hkd] at hsp; simp [hkd] at hsp; exact Or.inr (Or.inl ⟨hnone, r, hr, ha, hb⟩);
             simp [hkd] at hsp; exact Or.inr (Or.inr ⟨r, hr, heq⟩); (subst hτ; exact absurd hsp.1 (by simp))]
        have hc2 : (σ_in k = some σ₂) ∨ (∃ s ∈ redRuns, k.val = s.1 - 1) ∨
            (σ_in k = none ∧ ∃ s ∈ blueRuns, s.1 ≤ k.val ∧ k.val ≤ s.2) := by
          rcases moveAssign_cases hrr_hb hbl_hb hσ2 with hin |
              ⟨hnone, ⟨s, hs, ⟨heq, _, _⟩ | ⟨_, hkd, _⟩ | ⟨_, _, hτ⟩⟩ |
              ⟨s, hs, ⟨_, hkd, _⟩ | ⟨_, hkd, _⟩ | ⟨ha, hb, _⟩⟩⟩ <;>
            [exact Or.inl hin; exact Or.inr (Or.inl ⟨s, hs, heq⟩); simp [hkd] at hsp;
             (subst hτ; exact absurd hsp.2 (by simp)); simp [hkd] at hsp; simp [hkd] at hsp;
             exact Or.inr (Or.inr ⟨hnone, s, hs, ha, hb⟩)]
        rcases hc1 with hin1 | ⟨hn1, r, hr, hr1, hr2⟩ | ⟨r, hr, hjr⟩ <;>
          rcases hc2 with hin2 | ⟨s, hs, hks⟩ | ⟨hn2, s, hs, hs1, hs2⟩
        · have hbad_in := List.any_eq_false.mp hax_in.2 j (List.mem_finRange _)
          dsimp only [k] at hin2; simp only [hj1, ↓reduceDIte, hin1, hin2] at hbad_in; exact hbad_in hbadt
        · have hno := ha4_rr_left s hs j (by dsimp [k] at hks; exact hks) σ₁ hin1; exact hsp.1.elim hno.1 hno.2
        · have hno := ha4_bl_in s hs j k rfl hs1 hs2 hn2 σ₁ hin1; exact hsp.1.elim hno.1 hno.2
        · have hno := ha4_rr_in r hr j k rfl hr1 hr2 hn1 σ₂ hin2; exact hsp.2.elim hno.1 hno.2
        · have := hrr_hb r hr; have := hrr_hb s hs
          rcases runs_pairwise_trichotomy redRuns hrr_pw hr hs with rfl | h | h <;> dsimp [k] at hks <;> omega
        · have := hsep_rb r hr s hs; have := hrr_hb r hr; have := hbl_hb s hs; dsimp [k] at *; omega
        · have hno := ha4_bl_right r hr k (by dsimp [k]; omega) σ₂ hin2; exact hsp.2.elim hno.1 hno.2
        · have := hsep_rb s hs r hr; have := hrr_hb s hs; have := hbl_hb r hr; dsimp [k] at hks; omega
        · have := hbl_hb r hr; have := hbl_hb s hs
          rcases runs_pairwise_trichotomy blueRuns hbl_pw hr hs with rfl | h | h <;> dsimp [k] at * <;> omega
  · intro i τ hσi
    rcases moveAssign_cases hrr_hb hbl_hb hσi with hin |
        ⟨_, ⟨r, hr, ⟨_, _, hp⟩ | ⟨_, _, hp⟩ | ⟨_, _, hτ⟩⟩ | ⟨s, hs, ⟨_, _, hp⟩ | ⟨_, _, hp⟩ | ⟨_, _, hτ⟩⟩⟩
    · obtain ⟨σp, hσp⟩ := Option.isSome_iff_exists.mp (hcc_in.2 i τ hin); rw [hσ'_in _ _ hσp]; rfl
    · have := hrr_hb r hr; rw [show τ.ptr = ⟨r.2 + 1, (hrr_hb r hr).2.2⟩ from Fin.ext hp, hσ'_redR r hr]; rfl
    · have := hrr_hb r hr; have hlt1 : r.1 - 1 < n := by omega
      rw [show τ.ptr = ⟨r.1 - 1, hlt1⟩ from Fin.ext hp, hσ'_redL r hr hlt1]; rfl
    · rw [hτ, hσi]; rfl
    · have := hbl_hb s hs; rw [show τ.ptr = ⟨s.2 + 1, (hbl_hb s hs).2.2⟩ from Fin.ext hp, hσ'_blueR s hs]; rfl
    · have := hbl_hb s hs; have hlt1 : s.1 - 1 < n := by omega
      rw [show τ.ptr = ⟨s.1 - 1, hlt1⟩ from Fin.ext hp, hσ'_blueL s hs hlt1]; rfl
    · rw [hτ, hσi]; rfl

private def pairLen {n : Nat} (P : BracketPair n) : Nat := P.r.val - P.l.val + 1

/-- `[GMRS25 Algorithm 3 Move]` Complete specification of `movePairs` / `moveA` / `moveB`. -/
theorem moveConfig_spec {n : Nat} {ps : List (BracketPair n)} {ρ : BracketPartial n}
    {a b : Nat} (hab : a ≤ b) (hb : b ≤ n) (hlen : 4 ≤ b - a)
    (htop : TopLevelPairs ps) (hdom : Dominates ps ρ) (hmin : MinimalFor ps ρ)
    (huncov : ∀ P ∈ ps, P.r.val < a ∨ b ≤ P.l.val) (hglob : GlobalMonotone ps) :
    let ps' := movePairs ps a b; let a' := moveA ps a; let b' := moveB ps b
    a ≤ a' ∧ a' ≤ a + 1 ∧ b - 1 ≤ b' ∧ b' ≤ b ∧ a' ≤ b' ∧ (b - a) - 2 ≤ b' - a' ∧
    TopLevelPairs ps' ∧ MonotoneSeparated ps' a' b' ∧ Dominates ps' ρ ∧ MinimalFor ps' ρ ∧
    ((ps'.map pairLen).sum ≤ (ps.map pairLen).sum + 2 * ps.length) ∧
    (∀ Q ∈ ps', Q ∈ ps ∨ (Q.color = .red ∧ (∃ P₁ ∈ ps, P₁.color = .blue ∧ P₁.r.val < a ∧ P₁.l.val - 1 = Q.l.val) ∧
        (∃ P₂ ∈ ps, P₂.color = .blue ∧ P₂.r.val < a ∧ P₂.r.val + 1 = Q.r.val) ∧
        (∀ R ∈ ps, R.r.val < Q.l.val ∨ Q.r.val < R.l.val ∨ (Q.l.val < R.l.val ∧ R.r.val < Q.r.val)) ∧
        (∀ x, Q.l.val < x → x < Q.r.val → (∀ R ∈ ps, ¬ (R.l.val ≤ x ∧ x ≤ R.r.val)) →
          (∃ R₁ ∈ ps, x = R₁.r.val + 1) ∧ ∃ R₂ ∈ ps, x + 1 = R₂.l.val)) ∨
      (Q.color = .blue ∧ (∃ P₁ ∈ ps, P₁.color = .red ∧ b ≤ P₁.l.val ∧ P₁.l.val - 1 = Q.l.val) ∧
        (∃ P₂ ∈ ps, P₂.color = .red ∧ b ≤ P₂.l.val ∧ P₂.r.val + 1 = Q.r.val) ∧
        (∀ R ∈ ps, R.r.val < Q.l.val ∨ Q.r.val < R.l.val ∨ (Q.l.val < R.l.val ∧ R.r.val < Q.r.val)) ∧
        (∀ x, Q.l.val < x → x < Q.r.val → (∀ R ∈ ps, ¬ (R.l.val ≤ x ∧ x ≤ R.r.val)) →
          (∃ R₁ ∈ ps, x = R₁.r.val + 1) ∧ ∃ R₂ ∈ ps, x + 1 = R₂.l.val))) := by
  let redLeft := ps.filter fun P => P.color == .red && decide (P.r.val < a)
  let blueRight := ps.filter fun P => P.color == .blue && decide (b ≤ P.l.val)
  let redRightS := sortPairsByL (ps.filter fun P => P.color == .red && decide (b ≤ P.l.val))
  let blueLeftS := sortPairsByL (ps.filter fun P => P.color == .blue && decide (P.r.val < a))
  let redRuns := gapRuns redRightS; let blueRuns := gapRuns blueLeftS; obtain ⟨hsupp, σ, hcc, hce, hpe⟩ := hdom
  obtain ⟨hcc_in, hce_in, hpe_in, hcov_in⟩ := restrictClosedConfig_to_area hcc hce hsupp hpe
  let σ_in := restrictPartial σ (areaIndices ps)
  have hσ_cov : ∀ k s, σ_in k = some s → coveredByPairs ps k = true := fun k s hk =>
    hcov_in k (by change (σ_in k).isSome = true; rw [hk]; rfl)
  have hσ_none : ∀ k, coveredByPairs ps k = false → σ_in k = none := fun k hk => by
    cases h : σ_in k with | none => rfl | some s => have := hσ_cov k s h; rw [this] at hk; cases hk
  have hrr_sub : ∀ P ∈ redRightS, P ∈ ps ∧ P.color = .red ∧ b ≤ P.l.val := fun P hP => by
    simpa [Bool.and_eq_true, decide_eq_true_eq] using List.mem_filter.mp ((mem_sortPairsByL _ P).mp hP)
  have hbl_sub : ∀ P ∈ blueLeftS, P ∈ ps ∧ P.color = .blue ∧ P.r.val < a := fun P hP => by
    simpa [Bool.and_eq_true, decide_eq_true_eq] using List.mem_filter.mp ((mem_sortPairsByL _ P).mp hP)
  have hrr_spec := gapRuns_spec redRightS (sortPairsByL_sorted _) (sortPairsByL_topLevel (topLevelPairs_filter htop _))
  have hbl_spec := gapRuns_spec blueLeftS (sortPairsByL_sorted _) (sortPairsByL_topLevel (topLevelPairs_filter htop _))
  have hrr_b : ∀ r ∈ redRuns, b ≤ r.1 ∧ r.1 ≤ r.2 ∧ r.2 + 1 < n ∧ 0 < r.1 := fun r hr => by
    obtain ⟨h12, ⟨P₁, hP₁, _⟩, ⟨P₂, hP₂, _⟩⟩ := hrr_spec.2.1 r hr
    have := closedConfig_red_r_lt hcc_in hce_in (hrr_sub P₂ hP₂).1 (hrr_sub P₂ hP₂).2.1
    have := (hrr_sub P₁ hP₁).2.2; exact ⟨by omega, h12, by omega, by omega⟩
  have hbl_b : ∀ r ∈ blueRuns, 0 < r.1 ∧ r.1 ≤ r.2 ∧ r.2 < a ∧ r.2 + 1 < n := fun r hr => by
    obtain ⟨h12, ⟨P₁, hP₁, _⟩, ⟨P₂, hP₂, _⟩⟩ := hbl_spec.2.1 r hr
    have := closedConfig_blue_l_pos hcc_in hce_in (hbl_sub P₁ hP₁).1 (hbl_sub P₁ hP₁).2.1
    have := (hbl_sub P₂ hP₂).2.2; exact ⟨by omega, h12, by omega, by omega⟩
  have hrr_hb : ∀ r ∈ redRuns, 0 < r.1 ∧ r.1 ≤ r.2 ∧ r.2 + 1 < n := fun r hr =>
    let h := hrr_b r hr; ⟨h.2.2.2, h.2.1, h.2.2.1⟩
  have hbl_hb : ∀ r ∈ blueRuns, 0 < r.1 ∧ r.1 ≤ r.2 ∧ r.2 + 1 < n := fun r hr =>
    let h := hbl_b r hr; ⟨h.1, h.2.1, h.2.2.2⟩
  have hrr_free : ∀ r ∈ redRuns, ∀ P ∈ ps, P.r.val < r.1 - 1 ∨ r.2 + 1 < P.l.val ∨ (r.1 ≤ P.l.val ∧ P.r.val ≤ r.2) :=
    fun r hr P hP => by
    have := hrr_b r hr; obtain ⟨_, _, ⟨P₂, hP₂, _⟩⟩ := hrr_spec.2.1 r hr; have hp2 := hrr_sub P₂ hP₂
    rcases huncov P hP with _ | hright; · exact Or.inl (by omega)
    cases hcol : P.color
    · obtain ⟨r', hr', hr'1, hr'2⟩ := hrr_spec.2.2.1 P
        ((mem_sortPairsByL _ P).mpr (List.mem_filter.mpr ⟨hP, by simp [hcol, hright]⟩))
      rcases runs_pairwise_trichotomy redRuns hrr_spec.1 hr' hr with rfl | _ | _ <;>
        [exact Or.inr (Or.inr ⟨hr'1, hr'2⟩); exact Or.inl (by omega); exact Or.inr (Or.inl (by omega))]
    · have := hglob P₂ hp2.1 P hP hp2.2.1 hcol; have := closedConfig_red_blue_adj_ne hcc_in hce_in hp2.1 hP hp2.2.1 hcol
      exact Or.inr (Or.inl (by omega))
  have hbl_free : ∀ r ∈ blueRuns,
      ∀ P ∈ ps, P.r.val < r.1 - 1 ∨ r.2 + 1 < P.l.val ∨ (r.1 ≤ P.l.val ∧ P.r.val ≤ r.2) := fun r hr P hP => by
    have := hbl_b r hr; obtain ⟨_, ⟨P₁, hP₁, _⟩, _⟩ := hbl_spec.2.1 r hr; have hp1 := hbl_sub P₁ hP₁
    rcases huncov P hP with hleft | _; swap; · exact Or.inr (Or.inl (by omega))
    cases hcol : P.color
    · have := hglob P hP P₁ hp1.1 hcol hp1.2.1; have := closedConfig_red_blue_adj_ne hcc_in hce_in hP hp1.1 hcol hp1.2.1
      exact Or.inl (by omega)
    · obtain ⟨r', hr', hr'1, hr'2⟩ := hbl_spec.2.2.1 P
        ((mem_sortPairsByL _ P).mpr (List.mem_filter.mpr ⟨hP, by simp [hcol, hleft]⟩))
      rcases runs_pairwise_trichotomy blueRuns hbl_spec.1 hr' hr with rfl | _ | _ <;>
        [exact Or.inr (Or.inr ⟨hr'1, hr'2⟩); exact Or.inl (by omega); exact Or.inr (Or.inl (by omega))]
  have hσ'_in_cov : ∀ (j : Fin n) (τ : BracketSym n), σ_in j = some τ → ∃ P ∈ ps, P.covers j = true :=
    fun j τ h => (coveredByPairs_iff ps j).mp (hσ_cov j τ h)
  let σ' := moveAssign redRuns blueRuns σ_in
  have hσ'_in : ∀ i τ, σ_in i = some τ → σ' i = some τ := fun i τ h => moveAssign_eq_some_of_in redRuns blueRuns σ_in h
  have hsep_rb : ∀ r ∈ redRuns, ∀ s ∈ blueRuns, s.2 + 4 ≤ r.1 := fun r hr s hs => by
    have := hrr_b r hr; have := hbl_b s hs; omega
  have hrr_none : ∀ r ∈ redRuns, ∀ j : Fin n, (j.val = r.1 - 1 ∨ j.val = r.2 + 1) → σ_in j = none := fun r hr j hj =>
    hσ_none j (Bool.eq_false_iff.mpr fun hc => by
      obtain ⟨P, hP, hPcov⟩ := (coveredByPairs_iff ps j).mp hc
      dsimp only [BracketPair.covers] at hPcov; rw [decide_eq_true_eq] at hPcov; have := hrr_b r hr
      rcases hrr_free r hr P hP with _ | _ | _ <;> rcases hj with _ | _ <;> omega)
  have hbl_none : ∀ s ∈ blueRuns, ∀ j : Fin n, (j.val = s.1 - 1 ∨ j.val = s.2 + 1) → σ_in j = none := fun s hs j hj =>
    hσ_none j (Bool.eq_false_iff.mpr fun hc => by
      obtain ⟨P, hP, hPcov⟩ := (coveredByPairs_iff ps j).mp hc
      dsimp only [BracketPair.covers] at hPcov; rw [decide_eq_true_eq] at hPcov; have := hbl_b s hs
      rcases hbl_free s hs P hP with _ | _ | _ <;> rcases hj with _ | _ <;> omega)
  have hcc' : ClosedConfig σ' := by
    refine moveAssign_closedConfig redRuns blueRuns σ_in hcc_in hrr_spec.1 hbl_spec.1 hrr_hb hbl_hb
      hsep_rb (fun r hr => by have := hrr_b r hr; omega) (fun s hs => by have := hbl_b s hs; omega)
      hrr_none hbl_none ?_ ?_ ?_ ?_ ?_ ?_
    · intro r hr x sx hin _; obtain ⟨P, hP, hPcov⟩ := hσ'_in_cov x sx hin
      have := closedConfig_pair_within_top hcc_in hce_in hP hPcov hin; dsimp [BracketPair.covers] at hPcov
      rw [decide_eq_true_eq] at hPcov; rcases hrr_free r hr P hP with _ | _ | _ <;> omega
    · intro s hs x sx hin _; obtain ⟨P, hP, hPcov⟩ := hσ'_in_cov x sx hin
      have := closedConfig_pair_within_top hcc_in hce_in hP hPcov hin; dsimp [BracketPair.covers] at hPcov
      rw [decide_eq_true_eq] at hPcov; rcases hbl_free s hs P hP with _ | _ | _ <;> omega
    · intro s hs j hjs σ₁ hin1; obtain ⟨P, hP, hPcov⟩ := hσ'_in_cov j σ₁ hin1
      dsimp [BracketPair.covers] at hPcov; rw [decide_eq_true_eq] at hPcov; have := hrr_b s hs
      rcases hrr_free s hs P hP with _ | _ | _ <;> try omega
      cases hcol : P.color
      · have hPb : b ≤ P.l.val := (huncov P hP).resolve_left (by omega)
        obtain ⟨s', hs', _, _⟩ := hrr_spec.2.2.1 P
          ((mem_sortPairsByL _ P).mpr (List.mem_filter.mpr ⟨hP, by simp [hcol, hPb]⟩))
        rcases runs_pairwise_trichotomy redRuns hrr_spec.1 hs' hs with rfl | _ | _ <;> omega
      · have hsym := (hce_in P hP).2.1; rw [show P.r = j from Fin.ext (by omega)] at hsym
        change σ_in j = some P.rightSym at hsym; rw [hin1] at hsym; cases Option.some.inj hsym
        dsimp [BracketPair.rightSym]; split_ifs <;> simp [BracketColor.closeKind, BracketColor.trivialKind, hcol]
    · intro s hs j k hjk hs1 hs2 hk_none σ₁ hin1
      obtain ⟨⟨Q, hQ, _⟩, _⟩ := hbl_spec.2.2.2.1 k.val ⟨s, hs, hs1, hs2⟩ fun Q hQ hc => by
        have hsm := (hce_in Q (hbl_sub Q hQ).1).2.2 k (decide_eq_true hc)
        change (σ_in k).isSome = true at hsm; rw [hk_none] at hsm; cases hsm
      have hQp := hbl_sub Q hQ; have hsym := (hce_in Q hQp.1).2.1
      rw [show Q.r = j from Fin.ext (by omega)] at hsym; change σ_in j = some Q.rightSym at hsym
      rw [hin1] at hsym; cases Option.some.inj hsym; dsimp [BracketPair.rightSym]
      split_ifs <;> simp [BracketColor.closeKind, BracketColor.trivialKind, hQp.2.1]
    · intro r hr j k hjk hr1 hr2 hj_none σ₂ hin2
      obtain ⟨_, ⟨Q, hQ, _⟩⟩ := hrr_spec.2.2.2.1 j.val ⟨r, hr, hr1, hr2⟩ fun Q hQ hc => by
        have hsm := (hce_in Q (hrr_sub Q hQ).1).2.2 j (decide_eq_true hc)
        change (σ_in j).isSome = true at hsm; rw [hj_none] at hsm; cases hsm
      have hQp := hrr_sub Q hQ; have hsym := (hce_in Q hQp.1).1
      rw [show Q.l = k from Fin.ext (by omega)] at hsym; change σ_in k = some Q.leftSym at hsym
      rw [hin2] at hsym; cases Option.some.inj hsym; dsimp [BracketPair.leftSym]
      split_ifs <;> simp [BracketColor.openKind, BracketColor.trivialKind, hQp.2.1]
    · intro r hr k hkr σ₂ hin2; obtain ⟨P, hP, hPcov⟩ := hσ'_in_cov k σ₂ hin2
      dsimp [BracketPair.covers] at hPcov; rw [decide_eq_true_eq] at hPcov; have := hbl_b r hr
      rcases hbl_free r hr P hP with _ | _ | _ <;> try omega
      cases hcol : P.color
      · have hsym := (hce_in P hP).1; rw [show P.l = k from Fin.ext (by omega)] at hsym
        change σ_in k = some P.leftSym at hsym; rw [hin2] at hsym; cases Option.some.inj hsym
        dsimp [BracketPair.leftSym]; split_ifs <;> simp [BracketColor.openKind, BracketColor.trivialKind, hcol]
      · have hPa : P.r.val < a := (huncov P hP).resolve_right (by omega)
        obtain ⟨s', hs', _, _⟩ := hbl_spec.2.2.1 P
          ((mem_sortPairsByL _ P).mpr (List.mem_filter.mpr ⟨hP, by simp [hcol, hPa]⟩))
        rcases runs_pairwise_trichotomy blueRuns hbl_spec.1 hr hs' with rfl | _ | _ <;> omega
  have ha'_le : a ≤ moveA ps a ∧ moveA ps a ≤ a + 1 := by dsimp [moveA]; split_ifs <;> omega
  have hb'_le : b - 1 ≤ moveB ps b ∧ moveB ps b ≤ b := by dsimp [moveB]; split_ifs <;> omega
  have hlen' : moveA ps a ≤ moveB ps b ∧ (b - a) - 2 ≤ moveB ps b - moveA ps a := by omega
  have htop_all : TopLevelPairs (movePairs ps a b) := by
    dsimp only [movePairs]
    refine topLevelPairs_append (topLevelPairs_append (topLevelPairs_append (topLevelPairs_filter htop _)
      (topLevelPairs_wrapRuns .red blueRuns hbl_spec.1) ?_) (topLevelPairs_wrapRuns .blue redRuns hrr_spec.1) ?_)
      (topLevelPairs_filter htop _) ?_
    · intro P hP Q hQ; have hp := List.mem_filter.mp hP; have hm := Bool.and_eq_true_iff.mp hp.2
      have := of_decide_eq_true hm.2; have hpc : P.color = .red := eq_of_beq hm.1
      obtain ⟨r, hr, _, _, _⟩ := (mem_wrapRuns_iff hbl_hb Q).mp hQ
      obtain ⟨_, ⟨P₁, hP₁, _⟩, _⟩ := hbl_spec.2.1 r hr; have hp1 := hbl_sub P₁ hP₁
      have := hglob P hp.1 P₁ hp1.1 hpc hp1.2.1
      have := closedConfig_red_blue_adj_ne hcc_in hce_in hp.1 hp1.1 hpc hp1.2.1; exact Or.inl (by omega)
    · intro P hP Q hQ; obtain ⟨r, hr, _, _, _⟩ := (mem_wrapRuns_iff hrr_hb Q).mp hQ; have := hrr_b r hr
      rcases List.mem_append.mp hP with h1 | h2
      · have := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp h1).2).2; exact Or.inl (by omega)
      · obtain ⟨s, hs, _, _, _⟩ := (mem_wrapRuns_iff hbl_hb P).mp h2; have := hbl_b s hs; exact Or.inl (by omega)
    · intro P hP Q hQ; have hq := List.mem_filter.mp hQ; have hm := Bool.and_eq_true_iff.mp hq.2
      have := of_decide_eq_true hm.2; have hqc : Q.color = .blue := eq_of_beq hm.1
      rcases List.mem_append.mp hP with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · have := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp h1).2).2; exact Or.inl (by omega)
        · obtain ⟨s, hs, _, _, _⟩ := (mem_wrapRuns_iff hbl_hb P).mp h2; have := hbl_b s hs; exact Or.inl (by omega)
      · obtain ⟨r, hr, _, _, _⟩ := (mem_wrapRuns_iff hrr_hb P).mp h3
        obtain ⟨_, _, ⟨P₂, hP₂, _⟩⟩ := hrr_spec.2.1 r hr; have hp2 := hrr_sub P₂ hP₂
        have := hglob P₂ hp2.1 Q hq.1 hp2.2.1 hqc
        have := closedConfig_red_blue_adj_ne hcc_in hce_in hp2.1 hq.1 hp2.2.1 hqc; exact Or.inl (by omega)
  have hmon_new : MonotoneSeparated (movePairs ps a b) (moveA ps a) (moveB ps b) := by
    intro Q hQ; dsimp only [movePairs] at hQ; rcases List.mem_append.mp hQ with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · have hm := Bool.and_eq_true_iff.mp (List.mem_filter.mp h1).2
          have hc : Q.color = .red := eq_of_beq hm.1; have _ := of_decide_eq_true hm.2
          exact ⟨fun _ => by omega, fun hb' => by rw [hc] at hb'; cases hb'⟩
        · obtain ⟨s, hs, hQc, _, _⟩ := (mem_wrapRuns_iff hbl_hb Q).mp h2; have := hbl_b s hs
          refine ⟨fun _ => ?_, fun hb' => by rw [hQc] at hb'; cases hb'⟩; by_cases hhit : s.2 + 1 = a
          · obtain ⟨_, _, ⟨P₂, hP₂, _⟩⟩ := hbl_spec.2.1 s hs; have hp2 := hbl_sub P₂ hP₂
            have hany : (ps.filter fun P => P.color == .blue && decide (P.r.val < a)).any
                (fun P => decide (P.r.val + 1 == a)) = true := List.any_eq_true.mpr
              ⟨P₂, List.mem_filter.mpr ⟨hp2.1, by simp [hp2.2]⟩, decide_eq_true (beq_iff_eq.mpr (by omega))⟩
            dsimp [moveA]; rw [hany]; simp; omega
          · omega
      · obtain ⟨r, hr, hQc, _, _⟩ := (mem_wrapRuns_iff hrr_hb Q).mp h3; have := hrr_b r hr
        refine ⟨(by intro hrc; rw [hQc] at hrc; cases hrc), fun _ => ?_⟩; by_cases hhit : r.1 = b
        · obtain ⟨_, ⟨P₁, hP₁, _⟩, _⟩ := hrr_spec.2.1 r hr; have hp1 := hrr_sub P₁ hP₁
          have hany : (ps.filter fun P => P.color == .red && decide (b ≤ P.l.val)).any
              (fun P => decide (P.l.val == b)) = true := List.any_eq_true.mpr
            ⟨P₁, List.mem_filter.mpr ⟨hp1.1, by simp [hp1.2]⟩, decide_eq_true (beq_iff_eq.mpr (by omega))⟩
          dsimp [moveB]; rw [hany]; simp; omega
        · omega
    · have hm := Bool.and_eq_true_iff.mp (List.mem_filter.mp h4).2
      have hc : Q.color = .blue := eq_of_beq hm.1; have _ := of_decide_eq_true hm.2
      exact ⟨(by intro hrc; rw [hc] at hrc; cases hrc), fun _ => by omega⟩
  have hce' : ConfigExtends (movePairs ps a b) σ' := by
    have hMP_ext : ∀ Q, MatchesPair σ_in Q → MatchesPair σ' Q := fun Q hMP =>
      ⟨hσ'_in _ _ hMP.1, hσ'_in _ _ hMP.2.1, fun i hi => by
        obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp (hMP.2.2 i hi)
        change σ_in i = some τ at hτ; rw [hσ'_in i τ hτ]; rfl⟩
    intro Q hQ; dsimp only [movePairs] at hQ; rcases List.mem_append.mp hQ with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact hMP_ext Q (hce_in Q (List.mem_filter.mp h1).1)
        · obtain ⟨s, hs, hQc, _, _⟩ := (mem_wrapRuns_iff hbl_hb Q).mp h2; have hsb := hbl_hb s hs
          have hlt1 : s.1 - 1 < n := by omega
          have heql : Q.l = ⟨s.1 - 1, hlt1⟩ := Fin.ext (by dsimp; omega)
          have heqr : Q.r = ⟨s.2 + 1, hsb.2.2⟩ := Fin.ext (by dsimp; omega)
          have hne_lr : Q.l ≠ Q.r := Fin.ne_of_val_ne (by omega); refine ⟨?_, ?_, fun i hi => ?_⟩
          · dsimp only [σ']; rw [heql, moveAssign_blueL redRuns blueRuns σ_in hbl_spec.1 hrr_hb hbl_hb hsep_rb hs
              hlt1 (hbl_none s hs ⟨s.1 - 1, hlt1⟩ (Or.inl rfl))]
            dsimp [BracketPair.leftSym]; simp only [hne_lr, ↓reduceIte, hQc, BracketColor.openKind]; rw [heqr]
          · dsimp only [σ']; rw [heqr, moveAssign_blueR redRuns blueRuns σ_in hbl_spec.1 hrr_hb hbl_hb hsep_rb hs
              (hbl_none s hs ⟨s.2 + 1, hsb.2.2⟩ (Or.inr rfl))]
            dsimp [BracketPair.rightSym]; simp only [hne_lr, ↓reduceIte, hQc, BracketColor.closeKind]; rw [heql]
          · cases hσ : σ_in i with | some τ => rw [hσ'_in i τ hσ]; rfl | none =>
              dsimp [BracketPair.covers] at hi; rw [decide_eq_true_eq] at hi
              have hrn := moveAssign_red_none redRuns blueRuns hrr_hb hbl_hb hsep_rb hs i (by omega)
              have hit : decide (s.1 - 1 == i.val || s.2 + 1 == i.val || (s.1 ≤ i.val ∧ i.val ≤ s.2)) = true := by
                simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
              dsimp only [σ', moveAssign]; rw [hσ, hrn, find?_run_eq_some blueRuns hbl_spec.1 hbl_hb s hs i hit]
              dsimp only; split_ifs <;> first | rfl | omega
      · obtain ⟨r, hr, hQc, _, _⟩ := (mem_wrapRuns_iff hrr_hb Q).mp h3; have hrb := hrr_hb r hr
        have hlt1 : r.1 - 1 < n := by omega
        have heql : Q.l = ⟨r.1 - 1, hlt1⟩ := Fin.ext (by dsimp; omega)
        have heqr : Q.r = ⟨r.2 + 1, hrb.2.2⟩ := Fin.ext (by dsimp; omega)
        have hne_lr : Q.l ≠ Q.r := Fin.ne_of_val_ne (by omega); refine ⟨?_, ?_, fun i hi => ?_⟩
        · dsimp only [σ']; rw [heql, moveAssign_redL redRuns blueRuns σ_in hrr_spec.1 hrr_hb hr hlt1
            (hrr_none r hr ⟨r.1 - 1, hlt1⟩ (Or.inl rfl))]
          dsimp [BracketPair.leftSym]; simp only [hne_lr, ↓reduceIte, hQc, BracketColor.openKind]; rw [heqr]
        · dsimp only [σ']; rw [heqr, moveAssign_redR redRuns blueRuns σ_in hrr_spec.1 hrr_hb hr
            (hrr_none r hr ⟨r.2 + 1, hrb.2.2⟩ (Or.inr rfl))]
          dsimp [BracketPair.rightSym]; simp only [hne_lr, ↓reduceIte, hQc, BracketColor.closeKind]; rw [heql]
        · cases hσ : σ_in i with | some τ => rw [hσ'_in i τ hσ]; rfl | none =>
            dsimp [BracketPair.covers] at hi; rw [decide_eq_true_eq] at hi
            have hit : decide (r.1 - 1 == i.val || r.2 + 1 == i.val || (r.1 ≤ i.val ∧ i.val ≤ r.2)) = true := by
              simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
            dsimp only [σ', moveAssign]; rw [hσ, find?_run_eq_some redRuns hrr_spec.1 hrr_hb r hr i hit]
            dsimp only; split_ifs <;> first | rfl | omega
    · exact hMP_ext Q (hce_in Q (List.mem_filter.mp h4).1)
  have hstep1 : ∀ Q ∈ movePairs ps a b, Q ∈ ps ∨
      (Q.color = .red ∧ (∃ P₁ ∈ ps, P₁.color = .blue ∧ P₁.r.val < a ∧ P₁.l.val - 1 = Q.l.val) ∧
        (∃ P₂ ∈ ps, P₂.color = .blue ∧ P₂.r.val < a ∧ P₂.r.val + 1 = Q.r.val) ∧
        (∀ R ∈ ps, R.r.val < Q.l.val ∨ Q.r.val < R.l.val ∨ (Q.l.val < R.l.val ∧ R.r.val < Q.r.val)) ∧
        (∀ x, Q.l.val < x → x < Q.r.val → (∀ R ∈ ps, ¬ (R.l.val ≤ x ∧ x ≤ R.r.val)) →
          (∃ R₁ ∈ ps, x = R₁.r.val + 1) ∧ ∃ R₂ ∈ ps, x + 1 = R₂.l.val)) ∨
      (Q.color = .blue ∧ (∃ P₁ ∈ ps, P₁.color = .red ∧ b ≤ P₁.l.val ∧ P₁.l.val - 1 = Q.l.val) ∧
        (∃ P₂ ∈ ps, P₂.color = .red ∧ b ≤ P₂.l.val ∧ P₂.r.val + 1 = Q.r.val) ∧
        (∀ R ∈ ps, R.r.val < Q.l.val ∨ Q.r.val < R.l.val ∨ (Q.l.val < R.l.val ∧ R.r.val < Q.r.val)) ∧
        (∀ x, Q.l.val < x → x < Q.r.val → (∀ R ∈ ps, ¬ (R.l.val ≤ x ∧ x ≤ R.r.val)) →
          (∃ R₁ ∈ ps, x = R₁.r.val + 1) ∧ ∃ R₂ ∈ ps, x + 1 = R₂.l.val)) := fun Q hQ => by
    dsimp only [movePairs] at hQ; rcases List.mem_append.mp hQ with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2; · exact Or.inl (List.mem_filter.mp h1).1
        · obtain ⟨r, hr, hQc, _, _⟩ := (mem_wrapRuns_iff hbl_hb Q).mp h2
          obtain ⟨_, ⟨P₁, hP₁, _⟩, ⟨P₂, hP₂, _⟩⟩ := hbl_spec.2.1 r hr
          have hp1 := hbl_sub P₁ hP₁; have hp2 := hbl_sub P₂ hP₂; have := hbl_b r hr
          refine Or.inr (Or.inl ⟨hQc, ⟨P₁, hp1.1, hp1.2.1, hp1.2.2, by omega⟩,
            ⟨P₂, hp2.1, hp2.2.1, hp2.2.2, by omega⟩, fun R hR => ?_, fun x hx1 hx2 hno => ?_⟩)
          · rcases hbl_free r hr R hR with h | h | ⟨h1, h2⟩ <;>
              [exact Or.inl (by omega); exact Or.inr (Or.inl (by omega)); exact Or.inr (Or.inr ⟨by omega, by omega⟩)]
          · obtain ⟨⟨R₁, hR₁, h1⟩, ⟨R₂, hR₂, h2⟩⟩ :=
              hbl_spec.2.2.2.1 x ⟨r, hr, by omega, by omega⟩ fun R hR => hno R (hbl_sub R hR).1
            exact ⟨⟨R₁, (hbl_sub R₁ hR₁).1, h1⟩, ⟨R₂, (hbl_sub R₂ hR₂).1, h2⟩⟩
      · obtain ⟨r, hr, hQc, _, _⟩ := (mem_wrapRuns_iff hrr_hb Q).mp h3
        obtain ⟨_, ⟨P₁, hP₁, _⟩, ⟨P₂, hP₂, _⟩⟩ := hrr_spec.2.1 r hr
        have hp1 := hrr_sub P₁ hP₁; have hp2 := hrr_sub P₂ hP₂; have := hrr_b r hr
        refine Or.inr (Or.inr ⟨hQc, ⟨P₁, hp1.1, hp1.2.1, hp1.2.2, by omega⟩,
          ⟨P₂, hp2.1, hp2.2.1, hp2.2.2, by omega⟩, fun R hR => ?_, fun x hx1 hx2 hno => ?_⟩)
        · rcases hrr_free r hr R hR with h | h | ⟨h1, h2⟩ <;>
            [exact Or.inl (by omega); exact Or.inr (Or.inl (by omega)); exact Or.inr (Or.inr ⟨by omega, by omega⟩)]
        · obtain ⟨⟨R₁, hR₁, h1⟩, ⟨R₂, hR₂, h2⟩⟩ :=
            hrr_spec.2.2.2.1 x ⟨r, hr, by omega, by omega⟩ fun R hR => hno R (hrr_sub R hR).1
          exact ⟨⟨R₁, (hrr_sub R₁ hR₁).1, h1⟩, ⟨R₂, (hrr_sub R₂ hR₂).1, h2⟩⟩
    · exact Or.inl (List.mem_filter.mp h4).1
  have hmin' : MinimalFor (movePairs ps a b) ρ := by
    intro Q hQ hdomQ; obtain ⟨P, hP, hPl, hPr⟩ : ∃ P ∈ ps, Q.l.val ≤ P.l.val ∧ P.r.val ≤ Q.r.val := by
      dsimp only [movePairs] at hQ; rcases List.mem_append.mp hQ with h123 | h4
      · rcases List.mem_append.mp h123 with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2; · exact ⟨Q, (List.mem_filter.mp h1).1, le_rfl, le_rfl⟩
          · obtain ⟨s, hs, _, _, _⟩ := (mem_wrapRuns_iff hbl_hb Q).mp h2
            obtain ⟨_, ⟨P₁, hP₁, _⟩, _⟩ := hbl_spec.2.1 s hs
            obtain ⟨s', hs', _, _⟩ := hbl_spec.2.2.1 P₁ hP₁; have := P₁.hle; have := hbl_b s hs
            rcases runs_pairwise_trichotomy blueRuns hbl_spec.1 hs' hs with rfl | _ | _ <;>
              exact ⟨P₁, (hbl_sub P₁ hP₁).1, by omega, by omega⟩
        · obtain ⟨r, hr, _, _, _⟩ := (mem_wrapRuns_iff hrr_hb Q).mp h3
          obtain ⟨_, ⟨P₁, hP₁, _⟩, _⟩ := hrr_spec.2.1 r hr
          obtain ⟨r', hr', _, _⟩ := hrr_spec.2.2.1 P₁ hP₁; have := P₁.hle; have := hrr_b r hr
          rcases runs_pairwise_trichotomy redRuns hrr_spec.1 hr' hr with rfl | _ | _ <;>
            exact ⟨P₁, (hrr_sub P₁ hP₁).1, by omega, by omega⟩
      · exact ⟨Q, (List.mem_filter.mp h4).1, le_rfl, le_rfl⟩
    obtain ⟨i, hPcov, hi_some⟩ := minimalFor_witness ⟨hsupp, σ, hcc, hce, hpe⟩ hmin hP
    have hQcov : Q.covers i = true := by dsimp [BracketPair.covers] at hPcov ⊢; rw [decide_eq_true_eq] at hPcov ⊢; omega
    obtain ⟨R, hR_er, hRcov⟩ := (coveredByPairs_iff ((movePairs ps a b).erase Q) i).mp (hdomQ.1 i hi_some)
    have hnodup : (movePairs ps a b).Nodup := htop_all.imp fun {x y} hxy heq => by
      subst heq; dsimp only [pairsDisjoint] at hxy; have := x.hle; omega
    have hdisj := topLevelPairs_disjoint_of_ne htop_all (List.mem_of_mem_erase hR_er) hQ
      (fun heq => List.Nodup.not_mem_erase hnodup (heq ▸ hR_er))
    dsimp [BracketPair.covers] at hQcov hRcov; rw [decide_eq_true_eq] at hQcov hRcov
    rcases hdisj with _ | _ <;> dsimp [pairsDisjoint] at * <;> omega
  have hlen_sum : ((movePairs ps a b).map fun P => P.r.val - P.l.val + 1).sum ≤
      (ps.map fun P => P.r.val - P.l.val + 1).sum + 2 * ps.length := by
    let areaFn (P : BracketPair n) : Nat := P.r.val - P.l.val + 1
    let areaPlus2 (P : BracketPair n) : Nat := P.r.val - P.l.val + 3
    have hplus2 : ∀ l : List (BracketPair n), (l.map areaPlus2).sum = (l.map areaFn).sum + 2 * l.length := fun l => by
      induction l with | nil => simp | cons x tl ih => simp [areaPlus2, areaFn, ih]; omega
    have hwrap_bound : ∀ c (sub : List (BracketPair n))
        (hb_runs : ∀ r ∈ gapRuns (sortPairsByL sub), 0 < r.1 ∧ r.1 ≤ r.2 ∧ r.2 + 1 < n),
        ((gapRuns (sortPairsByL sub)).map fun r => r.2 - r.1 + 3).sum ≤
          ((sortPairsByL sub).map fun Q => Q.r.val - Q.l.val + 3).sum →
        ((wrapRuns (n := n) c (gapRuns (sortPairsByL sub))).map areaFn).sum ≤
          (sub.map areaFn).sum + 2 * sub.length := fun c sub hb_runs _ => by
      have h1 := wrapRuns_pairLen_sum (n := n) (c := c) (gapRuns (sortPairsByL sub)) hb_runs
      have hp := sortPairsByL_perm sub; have h3 := list_perm_map_sum areaPlus2 hp
      have hsum_fn := list_perm_map_sum areaFn hp; have hlen := hp.length_eq
      have h4 := hplus2 sub; have h5 := hplus2 (sortPairsByL sub)
      dsimp only [areaFn, areaPlus2] at h1 h3 hsum_fn h4 h5 hlen ⊢; omega
    have hsum_bRuns := hwrap_bound .red _ hbl_hb hbl_spec.2.2.2.2
    have hsum_rRuns := hwrap_bound .blue _ hrr_hb hrr_spec.2.2.2.2
    obtain ⟨hpart_sum, hpart_len⟩ := filter_part_sum_len hab ps huncov
    dsimp only [movePairs, redLeft, blueRight, blueRuns, redRuns, blueLeftS, redRightS, areaFn]
      at hsum_bRuns hsum_rRuns ⊢
    simp only [List.map_append, List.sum_append]; omega
  have hsupp' : ∀ i, (ρ i).isSome = true → coveredByPairs (movePairs ps a b) i = true := by
    intro i hi; obtain ⟨P, hP, hPcov⟩ := (coveredByPairs_iff ps i).mp (hsupp i hi)
    dsimp [BracketPair.covers] at hPcov; rw [decide_eq_true_eq] at hPcov
    rcases huncov P hP with hleft | hright <;> cases hcol : P.color
    · exact (coveredByPairs_iff _ i).mpr ⟨P, by simp [movePairs, List.mem_filter, hP, hcol, hleft],
        decide_eq_true hPcov⟩
    · obtain ⟨s, hs, _, _⟩ := hbl_spec.2.2.1 P ((mem_sortPairsByL _ P).mpr (by simp [List.mem_filter, hP, hcol, hleft]))
      obtain ⟨_, _, hsb2⟩ := hbl_hb s hs
      let Q : BracketPair n := ⟨.red, ⟨s.1 - 1, by omega⟩, ⟨s.2 + 1, hsb2⟩, Fin.mk_le_mk.mpr (by omega)⟩
      exact (coveredByPairs_iff _ i).mpr ⟨Q, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          ((mem_wrapRuns_iff hbl_hb Q).mpr ⟨s, hs, rfl, rfl, rfl⟩))), by dsimp [BracketPair.covers, Q]; simp; omega⟩
    · obtain ⟨r, hr, _, _⟩ := hrr_spec.2.2.1 P
        ((mem_sortPairsByL _ P).mpr (by simp [List.mem_filter, hP, hcol, hright]))
      obtain ⟨_, _, hrb2⟩ := hrr_hb r hr
      let Q : BracketPair n := ⟨.blue, ⟨r.1 - 1, by omega⟩, ⟨r.2 + 1, hrb2⟩, Fin.mk_le_mk.mpr (by omega)⟩
      exact (coveredByPairs_iff _ i).mpr ⟨Q, List.mem_append_left _ (List.mem_append_right _
          ((mem_wrapRuns_iff hrr_hb Q).mpr ⟨r, hr, rfl, rfl, rfl⟩)), by dsimp [BracketPair.covers, Q]; simp; omega⟩
    · exact (coveredByPairs_iff _ i).mpr
        ⟨P, by simp [movePairs, List.mem_filter, hP, hcol, hright], decide_eq_true hPcov⟩
  exact ⟨ha'_le.1, ha'_le.2, hb'_le.1, hb'_le.2, hlen'.1, hlen'.2, htop_all, hmon_new,
    ⟨hsupp', σ', hcc', hce', fun i v hi => hσ'_in i v (hpe_in i v hi)⟩, hmin',
    by delta pairLen; exact hlen_sum, hstep1⟩

/-! ## Section 3: Recursive Adversary, Cover Lemma, Theorem 4 & `[GMRS25-E2]` -/

/-- `[GMRS25 Cover Recurrence A_ℓ]` Recursive cover bound `A_0 = 3 d`, `A_{k+1} = w (A_k + 3 d)`. -/
def coverBoundAux (w d : Nat) : Nat → Nat
  | 0 => 3 * d | k + 1 => w * (coverBoundAux w d k + 3 * d)
private theorem coverBoundAux_mono (w d : Nat) (hw : 1 ≤ w) :
    ∀ {k₁ k₂ : Nat}, k₁ ≤ k₂ → coverBoundAux w d k₁ ≤ coverBoundAux w d k₂ := by
  suffices hstep : ∀ k, coverBoundAux w d k ≤ coverBoundAux w d (k + 1) from fun {k₁ k₂} hle => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction m with | zero => exact le_rfl | succ m ih => exact le_trans (ih (Nat.le_add_right k₁ m)) (hstep (k₁ + m))
  intro k; dsimp only [coverBoundAux]
  exact le_trans (Nat.le_add_right _ (3 * d)) (Nat.le_mul_of_pos_left _ hw)

/-- `[GMRS25-E2]` Valid parameter regime for Theorem 4 (`w ≥ 2`, `1 ≤ l0 ≤ d * w`, large `n`). -/
structure AdversaryParams where
  w : Nat
  d : Nat
  l0 : Nat
  n : Nat
  hw : 2 ≤ w
  hd : 1 ≤ d
  hl0 : 1 ≤ l0
  hl0_dw : l0 ≤ d * w
  hn_big : max (4 * coverBoundAux w d l0) (2 * (4 * d * w) + 10) ≤ n / (4 * w) ^ l0

/-- `[GMRS25 Buffer]` Buffer parameter `c_ℓ = 4 d w - (l0 - ℓ)` at level `ℓ` (`≥ 3 d w`). -/
def cBuf (p : AdversaryParams) (ℓ : Nat) : Nat := 4 * p.d * p.w - (p.l0 - ℓ)
-- Empty configuration satisfies `HasStrongBuffer` (`[GMRS25-E1]`).
private theorem hasStrongBuffer_empty {n s a b : Nat} : HasStrongBuffer ([] : List (BracketPair n)) s a b :=
  fun _ h => False.elim (by cases h)
-- Monotonicity of `ProverForcesWin` in memory limit `M₁ ≤ M₂`.
private theorem proverForcesWin_mono_mem {n M₁ M₂ R : Nat} (hM : M₁ ≤ M₂)
    {P : BracketProver n} {ρ : BracketPartial n} (h : ProverForcesWin n M₁ R P ρ) : ProverForcesWin n M₂ R P ρ := by
  induction R generalizing P ρ with
  | zero => cases P with | done => exact ⟨h.1, le_trans h.2 hM⟩ | forget _ _ | query _ _ => exact False.elim h
  | succ r ih =>
    cases P with
    | done => exact ⟨h.1, le_trans h.2 hM⟩
    | forget keep next => exact ⟨le_trans h.1 hM, ih h.2⟩
    | query i resp => exact ⟨le_trans h.1 hM, fun σ => ⟨le_trans (h.2 σ).1 hM, ih (h.2 σ).2⟩⟩
private theorem advBaseStep {n M R : Nat} {ps : List (BracketPair n)} {a b : Nat} {ρ : BracketPartial n}
    {P : BracketProver n} (ha : a ≤ b) (hb : b ≤ n) (hlen : 2 ≤ b - a)
    (hProver : ProverForcesWin n M (R + 1) P ρ)
    (htop : TopLevelPairs ps) (hmon : MonotoneSeparated ps a b) (hdom : Dominates ps ρ) (_hmin : MinimalFor ps ρ) :
    ∃ (P' : BracketProver n) (ps' : List (BracketPair n)) (ρ' : BracketPartial n),
      ProverForcesWin n M R P' ρ' ∧ TopLevelPairs ps' ∧ Dominates ps' ρ' ∧ MinimalFor ps' ρ' ∧ GlobalMonotone ps' ∧
      (∀ Q ∈ ps', Q ∈ ps ∨ (Q.isTrivial = true ∧ a ≤ Q.l.val ∧ Q.r.val < b) ∨
        (Q.isTrivial = true ∧ ((Q.l.val < a ∧ Q.color = .red) ∨ (b ≤ Q.l.val ∧ Q.color = .blue)))) ∧
      ((ps'.filter fun Q => decide (Q ∉ ps)).map pairLen).sum ≤ 1 := by
  cases P with
  | done =>
      obtain ⟨_, σ, hcc, _, hpe⟩ := hdom; have hax := falsifiesBracketAxiom_mono hpe hcc.1
      rw [(proverForcesWin_done_elim hProver).1] at hax; cases hax
  | forget keep next =>
      let ρ' := restrictPartial ρ keep; let ps' := pruneConfig ps ρ'; obtain ⟨hsupp, σ, hcc, hce, hpe⟩ := hdom
      have hdom_r : Dominates ps ρ' := ⟨fun i hi => by
          dsimp [ρ', restrictPartial] at hi; split_ifs at hi <;> [exact hsupp i hi; cases hi],
        σ, hcc, hce, fun i v hv => by dsimp [ρ', restrictPartial] at hv; split_ifs at hv; exact hpe i v hv⟩
      obtain ⟨htop', hdom', hmin'⟩ := pruneConfig_spec htop hdom_r
      have hflt : ps'.filter (fun Q => decide (Q ∉ ps)) = [] :=
        List.filter_eq_nil_iff.mpr fun Q hQ => by simp [pruneConfig_sub ps ρ' Q hQ]
      refine ⟨next, ps', ρ', hProver.2, htop', hdom', hmin',
        monotoneSeparated_to_globalMonotone ha fun P hP => hmon P (pruneConfig_sub ps ρ' P hP),
        fun Q hQ => Or.inl (pruneConfig_sub ps ρ' Q hQ), by rw [hflt]; simp⟩
  | query i resp =>
      by_cases hcov : coveredByPairs ps i = true
      · obtain ⟨hsupp, σ, hcc, hce, hpe⟩ := hdom; obtain ⟨P₀, hP₀, hP₀c⟩ := (coveredByPairs_iff ps i).mp hcov
        obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp ((hce P₀ hP₀).2.2 i hP₀c)
        let ρ' := setPartial ρ i τ; let ps' := pruneConfig ps ρ'; have hdom_r : Dominates ps ρ' := ⟨fun j hj => by
            dsimp [ρ', setPartial] at hj; split_ifs at hj with hji <;> [(subst hji; exact hcov); exact hsupp j hj],
          σ, hcc, hce, fun j v hv => by
            dsimp [ρ', setPartial] at hv; split_ifs at hv with hji <;>
              [(subst hji; exact (Option.some.inj hv).symm ▸ hτ); exact hpe j v hv]⟩
        obtain ⟨htop', hdom', hmin'⟩ := pruneConfig_spec htop hdom_r
        have hflt : ps'.filter (fun Q => decide (Q ∉ ps)) = [] :=
          List.filter_eq_nil_iff.mpr fun Q hQ => by simp [pruneConfig_sub ps ρ' Q hQ]
        refine ⟨resp τ, ps', ρ', (hProver.2 τ).2, htop', hdom', hmin',
          monotoneSeparated_to_globalMonotone ha fun P hP => hmon P (pruneConfig_sub ps ρ' P hP),
          fun Q hQ => Or.inl (pruneConfig_sub ps ρ' Q hQ), by rw [hflt]; simp⟩
      · have hnot : coveredByPairs ps i = false := Bool.eq_false_iff.mpr hcov
        obtain ⟨htop1, hdom1, sL, sR, hslr, _, _, hmon1⟩ := playRound_extend_trivial hb hlen htop hmon hdom i hnot
        let col := if i.val < (a + b) / 2 then BracketColor.red else BracketColor.blue
        let P_new : BracketPair n := ⟨col, i, i, le_rfl⟩; let τ : BracketSym n := ⟨col.trivialKind, i⟩
        let ρ' := setPartial ρ i τ; let ps' := pruneConfig (P_new :: ps) ρ'
        obtain ⟨htop', hdom', hmin'⟩ := pruneConfig_spec htop1 hdom1
        have hnew_sum : ((ps'.filter fun Q => decide (Q ∉ ps)).map pairLen).sum ≤ 1 := by
          have hnd : (ps'.filter fun Q => decide (Q ∉ ps)).Nodup :=
            (topLevelPairs_nodup htop').sublist List.filter_sublist
          have hsub : ∀ Q ∈ ps'.filter (fun Q => decide (Q ∉ ps)), Q ∈ [P_new] := fun Q hQ => by
            obtain ⟨hQp, hQn⟩ := List.mem_filter.mp hQ
            rcases List.mem_cons.mp (pruneConfig_sub _ _ Q hQp) with rfl | hmem
            · exact List.mem_cons_self
            · exact absurd hmem (of_decide_eq_true hQn)
          have hlen1 := nodup_length_le_of_subset _ [P_new] hnd hsub
          cases hfe : ps'.filter (fun Q => decide (Q ∉ ps)) with | nil => simp | cons Q tl =>
            rw [hfe] at hlen1 hsub
            have htl : tl = [] := List.length_eq_zero_iff.mp
              (by simp only [List.length_cons, List.length_nil] at hlen1; omega)
            subst htl; rcases List.mem_singleton.mp (hsub Q List.mem_cons_self) with rfl; simp [pairLen, P_new]
        refine ⟨resp τ, ps', ρ', (hProver.2 τ).2, htop', hdom', hmin',
          monotoneSeparated_to_globalMonotone hslr fun P hP => hmon1 P (pruneConfig_sub _ _ P hP),
          fun Q hQ => ?_, hnew_sum⟩
        rcases List.mem_cons.mp (pruneConfig_sub _ _ Q hQ) with rfl | hmem
        · by_cases hin : a ≤ i.val ∧ i.val < b
          · exact Or.inr (Or.inl ⟨by simp [P_new, BracketPair.isTrivial], hin⟩)
          · refine Or.inr (Or.inr ⟨by simp [P_new, BracketPair.isTrivial], ?_⟩)
            rcases Nat.lt_or_ge i.val a with hlt | hge
            · left; refine ⟨by dsimp [P_new]; exact hlt, by simp [P_new, col, show i.val < (a + b) / 2 by omega]⟩
            · right; refine ⟨by dsimp [P_new]; omega, by simp [P_new, col, show ¬ i.val < (a + b) / 2 by omega]⟩
        · exact Or.inl hmem
private def minLen (p : AdversaryParams) (k : Nat) : Nat := (p.n / (4 * p.w) ^ p.l0) * (4 * p.w) ^ k
private theorem minLen_succ (p : AdversaryParams) (k : Nat) :
    minLen p (k + 1) = 4 * p.w * minLen p k := by dsimp only [minLen]; rw [Nat.pow_succ]; ring
private theorem minLen_l0 (p : AdversaryParams) : minLen p p.l0 ≤ p.n := Nat.div_mul_le_self _ _
private theorem coverBoundAux_ge_step (w d k : Nat) (hw : 1 ≤ w) :
    coverBoundAux w d 1 ≤ coverBoundAux w d (k + 1) := coverBoundAux_mono w d hw (by omega)
private theorem moat_gap_ge {w d K L Ak1 gap : Nat} (hw : 2 ≤ w) (hd : 1 ≤ d)
    (hL : 4 * w * K ≤ L) (hAk : 4 * Ak1 ≤ K) (hKd : 8 * d * w + 10 ≤ K)
    (hscan : L - 2 * (d + 2) - Ak1 ≤ gap * (w + 1)) : K + 6 * d * w + 2 ≤ gap := by
  by_contra hlt; have hgap_le : gap ≤ K + 6 * d * w + 1 := by omega
  have hm : 4 * (gap * (w + 1)) ≤ 4 * ((K + 6 * d * w + 1) * (w + 1)) :=
    Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hgap_le)
  have h1 : 4 * L ≤ 4 * ((K + 6 * d * w + 1) * (w + 1)) + 8 * (d + 2) + 4 * Ak1 := by omega
  have hkw : 8 * d * w * w + 10 * w ≤ K * w := by have hm2 := Nat.mul_le_mul_right w hKd; nlinarith
  have hd_le : d ≤ d * w := Nat.le_mul_of_pos_right d (by omega); nlinarith
private def grpLen {n : Nat} (ps : List (BracketPair n)) (grp : BracketPair n → Nat) (g : Nat) : Nat :=
  ((ps.filter fun P => decide (grp P == g)).map pairLen).sum
private theorem list_map_sum_le {α : Type} (f g : α → Nat) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
      have := h x List.mem_cons_self; have := list_map_sum_le f g xs fun y hy => h y (List.mem_cons_of_mem x hy)
      simp; omega
private def dedupNats : List Nat → List Nat
  | [] => [] | x :: xs => let tl := dedupNats xs; if x ∈ tl then tl else x :: tl
private theorem mem_dedupNats (x : Nat) : ∀ xs : List Nat, x ∈ dedupNats xs ↔ x ∈ xs
  | [] => Iff.rfl | y :: ys => by
      dsimp only [dedupNats]; split_ifs with hy
      · simp only [List.mem_cons, mem_dedupNats]
        exact ⟨Or.inr, fun h => h.elim (fun h' => h' ▸ (mem_dedupNats y ys).mp hy) id⟩
      · simp only [List.mem_cons, mem_dedupNats]
private theorem dedupNats_nodup : ∀ xs : List Nat, (dedupNats xs).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
      dsimp only [dedupNats]; split_ifs with hx
      · exact dedupNats_nodup xs
      · exact List.nodup_cons.mpr ⟨hx, dedupNats_nodup xs⟩
private theorem dedupNats_length_le : ∀ xs : List Nat, (dedupNats xs).length ≤ xs.length
  | [] => Nat.le_refl 0 | x :: xs => by
      dsimp only [dedupNats]; have := dedupNats_length_le xs; split_ifs <;> simp <;> omega
private theorem list_nodup_map_sum_le {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → (xs.map f).sum ≤ (ys.map f).sum
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd; have hxy : x ∈ ys := hsub x List.mem_cons_self
      have ih := list_nodup_map_sum_le f xs (ys.erase x) hxs_nd fun y hy =>
        (List.mem_erase_of_ne (fun heq : y = x => hx_not (heq ▸ hy))).mpr (hsub y (List.mem_cons_of_mem x hy))
      have hperm : (ys.map f).sum = f x + ((ys.erase x).map f).sum := by
        simpa [List.map_cons, List.sum_cons] using List.Perm.sum_eq ((List.perm_cons_erase hxy).map f)
      simp only [List.map_cons, List.sum_cons]; omega
private theorem grpLen_cons_le {n : Nat} (grp : BracketPair n → Nat) (P : BracketPair n) (rest : List (BracketPair n)) :
    ∀ ts : List Nat, (∀ g ∈ ts, g ≠ 0) → (grp P = 0 ∨ grp P ∈ ts) →
      pairLen P + grpLen rest grp 0 + (ts.map (grpLen rest grp)).sum ≤
        grpLen (P :: rest) grp 0 + (ts.map (grpLen (P :: rest) grp)).sum
  | [], _, hmem => by simp [grpLen, hmem.resolve_right (by intro h; cases h), List.map_cons, List.sum_cons]
  | g :: tl, hnz, hmem => by
      have hmono : ∀ u, grpLen rest grp u ≤ grpLen (P :: rest) grp u := fun u => by
        dsimp only [grpLen]; simp only [List.filter_cons]
        split_ifs <;> [(simp only [List.map_cons, List.sum_cons]; omega); exact le_rfl]
      by_cases hPg : grp P = g
      · have heq : grpLen (P :: rest) grp g = pairLen P + grpLen rest grp g := by
          simp [grpLen, hPg, List.map_cons, List.sum_cons]
        have htl := list_map_sum_le (grpLen rest grp) (grpLen (P :: rest) grp) tl fun u _ => hmono u
        have hg0 := hmono 0; simp only [List.map_cons, List.sum_cons]; omega
      · have ih := grpLen_cons_le grp P rest tl (fun u hu => hnz u (List.mem_cons_of_mem g hu))
          (hmem.elim Or.inl fun hg => Or.inr ((List.mem_cons.mp hg).resolve_left hPg))
        have hgg := hmono g; simp only [List.map_cons, List.sum_cons]; omega
private theorem ps_sum_le_coverBound {n w d Ak : Nat} (ps : List (BracketPair n))
    (grp : BracketPair n → Nat) (e : Nat → Nat) (hlen : ps.length ≤ w) (hgrp_le : ∀ P ∈ ps, grp P ≤ d)
    (hgrp_e : ∀ g, 1 ≤ g → g ≤ d → grpLen ps grp g ≤ Ak + e g)
    (hzero : grpLen ps grp 0 + ((List.range (d + 1)).map e).sum ≤ 3 * d * w) :
    (ps.map pairLen).sum ≤ w * (Ak + 3 * d) := by
  let gs := dedupNats ((ps.map grp).filter fun g => decide (0 < g)); have hgs_nd : gs.Nodup := dedupNats_nodup _
  have hgs_len : gs.length ≤ ps.length :=
    le_trans (dedupNats_length_le _) (le_trans (List.length_filter_le _ _) (by rw [List.length_map]))
  have hgs_mem : ∀ g ∈ gs, 1 ≤ g ∧ g ≤ d := fun g hg => by
    obtain ⟨hm, hpos⟩ := List.mem_filter.mp ((mem_dedupNats g _).mp hg); obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hm
    exact ⟨of_decide_eq_true hpos, hgrp_le P hP⟩
  have hpart : ∀ (qs : List (BracketPair n)), (∀ P ∈ qs, P ∈ ps) →
      (qs.map pairLen).sum ≤ grpLen qs grp 0 + (gs.map (grpLen qs grp)).sum := fun qs => by
    induction qs with | nil => intro _; simp [grpLen] | cons P rest ih =>
      intro hmem; have ih_r := ih fun Q hQ => hmem Q (List.mem_cons_of_mem P hQ)
      simp only [List.map_cons, List.sum_cons]
      have hPin : grp P = 0 ∨ grp P ∈ gs := by_cases (fun hz : grp P = 0 => Or.inl hz) fun hnz =>
        Or.inr ((mem_dedupNats _ _).mpr (List.mem_filter.mpr
          ⟨List.mem_map.mpr ⟨P, hmem P List.mem_cons_self, rfl⟩, decide_eq_true (by omega)⟩))
      exact le_trans (by omega) (grpLen_cons_le grp P rest gs (fun g hg => Nat.ne_of_gt (hgs_mem g hg).1) hPin)
  have hsum_g : (gs.map (grpLen ps grp)).sum ≤ (gs.map fun g => Ak + e g).sum :=
    list_map_sum_le _ _ gs fun g hg => let ⟨h1, h2⟩ := hgs_mem g hg; hgrp_e g h1 h2
  have hsplit_e : (gs.map fun g => Ak + e g).sum = gs.length * Ak + (gs.map e).sum := by
    clear hsum_g hpart hgrp_e hgs_mem hzero hgs_len hgrp_le hlen
    induction gs with | nil => simp | cons _ _ ih => simp [List.length_cons, Nat.add_mul]; omega
  have he_le := list_nodup_map_sum_le e gs (List.range (d + 1)) hgs_nd fun g hg =>
    List.mem_range.mpr (by have := (hgs_mem g hg).2; omega)
  have hp_all := hpart ps fun _ h => h
  have hmul : gs.length * Ak ≤ w * Ak := Nat.mul_le_mul_right Ak (le_trans hgs_len hlen)
  have hwd : w * (Ak + 3 * d) = w * Ak + 3 * d * w := by ring
  omega
private theorem interval_cover_sum_le {n : Nat} (lo hi : Nat) (hlo : lo ≤ hi) (hi_n : hi ≤ n)
    (rs : List (BracketPair n)) (ends : List (Fin n))
    (hcov : ∀ x : Fin n, lo ≤ x.val → x.val < hi → x ∈ ends ∨ ∃ R ∈ rs, R.l.val ≤ x.val ∧ x.val ≤ R.r.val + 1) :
    hi - lo ≤ ends.length + (rs.map fun R => pairLen R + 1).sum := by
  let tgt := ends ++ rs.flatMap fun R =>
    (List.finRange n).filter fun x => decide (R.l.val ≤ x.val ∧ x.val ≤ R.r.val + 1)
  have hsub : ∀ x ∈ (List.finRange n).filter (fun x => decide (lo ≤ x.val ∧ x.val < hi)), x ∈ tgt := fun x hx => by
    simp only [List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and] at hx
    rcases hcov x hx.1 hx.2 with he | ⟨R, hR, hl, hr⟩
    · exact List.mem_append_left _ he
    · exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨R, hR, List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true ⟨hl, hr⟩⟩⟩)
  have hle := nodup_length_le_of_subset _ tgt (List.Nodup.filter _ (List.nodup_finRange n)) hsub
  rw [finRange_interval_length n lo hi hlo hi_n, List.length_append, List.length_flatMap] at hle
  have hflat : (rs.map fun R =>
      ((List.finRange n).filter fun x => decide (R.l.val ≤ x.val ∧ x.val ≤ R.r.val + 1)).length).sum ≤
      (rs.map fun R => pairLen R + 1).sum := list_map_sum_le _ _ rs fun R _ => by
    have hrl : R.l.val ≤ min n (R.r.val + 2) := by have := R.hle; have := R.r.isLt; exact le_min (by omega) (by omega)
    have h1 := nodup_length_le_of_subset
      ((List.finRange n).filter fun x => decide (R.l.val ≤ x.val ∧ x.val ≤ R.r.val + 1))
      ((List.finRange n).filter fun x => decide (R.l.val ≤ x.val ∧ x.val < min n (R.r.val + 2)))
      (List.Nodup.filter _ (List.nodup_finRange n)) fun x hx => by
        simp only [List.mem_filter, List.mem_finRange, true_and] at hx; have hxb := of_decide_eq_true hx
        exact List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true ⟨hxb.1, lt_min x.isLt (by omega)⟩⟩
    rw [finRange_interval_length n R.l.val (min n (R.r.val + 2)) hrl (min_le_left _ _)] at h1
    dsimp only [pairLen]; omega
  omega
private theorem areaInInterval_le_sum {n : Nat} (ps psSub : List (BracketPair n)) {lo hi : Nat}
    (_hi_n : hi ≤ n) (hcov_sub : ∀ P ∈ ps, lo ≤ P.r.val → P.l.val < hi → P ∈ psSub) :
    areaInInterval ps lo hi ≤ (psSub.map pairLen).sum := by
  let tgt := psSub.flatMap fun P => (List.finRange n).filter fun i => P.covers i
  have hsub : ∀ i ∈ (List.finRange n).filter
      (fun i => decide (lo ≤ i.val ∧ i.val < hi) && coveredByPairs ps i), i ∈ tgt := fun i hi => by
    simp only [List.mem_filter, List.mem_finRange, Bool.and_eq_true, decide_eq_true_eq, true_and] at hi
    obtain ⟨P, hP, hPc⟩ := (coveredByPairs_iff ps i).mp hi.2; dsimp [BracketPair.covers] at hPc
    rw [decide_eq_true_eq] at hPc; exact List.mem_flatMap.mpr ⟨P, hcov_sub P hP (by omega) (by omega),
      List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hPc⟩⟩
  have hle := nodup_length_le_of_subset _ tgt (List.Nodup.filter _ (List.nodup_finRange n)) hsub
  rw [List.length_flatMap] at hle; refine le_trans hle (list_map_sum_le _ _ psSub fun P _ => ?_)
  have h1 := finRange_interval_length n P.l.val (P.r.val + 1) (by have := P.hle; omega) P.r.isLt
  have hfe : (List.finRange n).filter (fun i => P.covers i) =
      (List.finRange n).filter (fun i => decide (P.l.val ≤ i.val ∧ i.val < P.r.val + 1)) :=
    List.filter_congr fun i _ => by dsimp only [BracketPair.covers]; simp
  rw [hfe, h1]; dsimp only [pairLen]; have := P.hle; omega
private theorem subintervals_right_gap_le {n : Nat} {xs ys : List (BracketPair n)}
    (hxs : TopLevelPairs xs) (hys : TopLevelPairs ys)
    (hcov : ∀ P ∈ ys, ∃ W ∈ xs, W.l.val ≤ P.l.val ∧ P.r.val ≤ W.r.val) :
    (ys.map pairLen).sum ≤ (xs.map pairLen).sum ∧
    (∀ W ∈ xs, (∃ P ∈ ys, W.l.val ≤ P.l.val ∧ P.r.val ≤ W.r.val) →
      ∃ Pmax ∈ ys, W.l.val ≤ Pmax.l.val ∧ Pmax.r.val ≤ W.r.val ∧
        (∀ P ∈ ys, W.l.val ≤ P.l.val → P.r.val ≤ W.r.val → P.r.val ≤ Pmax.r.val) ∧
        W.r.val - Pmax.r.val ≤ (xs.map pairLen).sum - (ys.map pairLen).sum) ∧
    (∀ W ∈ xs, (∃ P ∈ ys, W.l.val ≤ P.l.val ∧ P.r.val ≤ W.r.val) →
      ∃ Pmin ∈ ys, W.l.val ≤ Pmin.l.val ∧ Pmin.r.val ≤ W.r.val ∧
        (∀ P ∈ ys, W.l.val ≤ P.l.val → P.r.val ≤ W.r.val → Pmin.l.val ≤ P.l.val) ∧
        Pmin.l.val - W.l.val ≤ (xs.map pairLen).sum - (ys.map pairLen).sum) := by
  have hsub_sum : ∀ {A B : Nat} (hB : B ≤ n) (qs : List (BracketPair n)), TopLevelPairs qs →
      (∀ P ∈ qs, A ≤ P.l.val ∧ P.r.val < B) → (qs.map pairLen).sum ≤ B - A := fun {A B} hB qs hqt hqin => by
    by_cases hAB : A ≤ B
    · let tgt := (List.finRange n).filter fun i => decide (A ≤ i.val ∧ i.val < B)
      have hnd_fn : ∀ rs : List (BracketPair n), TopLevelPairs rs →
          (rs.flatMap fun P => (List.finRange n).filter fun i => P.covers i).Nodup := fun rs => by
        induction rs with | nil => exact fun _ => List.nodup_nil | cons P _ ih =>
          intro hrt; have hp := List.pairwise_cons.mp hrt
          refine List.nodup_append.mpr ⟨List.Nodup.filter _ (List.nodup_finRange n), ih hp.2, fun i hi1 _ hi2 heq => ?_⟩
          subst heq; obtain ⟨_, hi1c⟩ := List.mem_filter.mp hi1; obtain ⟨Q, hQ, hi2f⟩ := List.mem_flatMap.mp hi2
          have hf := pairsDisjoint_not_both_covers (hp.1 Q hQ) i hi1c; rw [(List.mem_filter.mp hi2f).2] at hf; cases hf
      have hle := nodup_length_le_of_subset _ tgt (hnd_fn qs hqt) fun i hi => by
        obtain ⟨P, hP, hif⟩ := List.mem_flatMap.mp hi; have hPc := (List.mem_filter.mp hif).2
        dsimp only [BracketPair.covers] at hPc; rw [decide_eq_true_eq] at hPc; have := hqin P hP
        exact List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true ⟨by omega, by omega⟩⟩
      rw [finRange_interval_length n A B hAB hB, List.length_flatMap] at hle; have heq : (qs.map pairLen).sum =
          (qs.map fun P => ((List.finRange n).filter fun i => P.covers i).length).sum := by
        congr 1; refine List.map_congr_left fun P _ => ?_; dsimp only [pairLen]
        have hfe : (List.finRange n).filter (fun i => P.covers i) =
            (List.finRange n).filter (fun i => decide (P.l.val ≤ i.val ∧ i.val < P.r.val + 1)) :=
          List.filter_congr fun i _ => by dsimp only [BracketPair.covers]; simp
        rw [hfe, finRange_interval_length n P.l.val (P.r.val + 1) (by have := P.hle; omega) P.r.isLt]
        have := P.hle; omega
      omega
    · cases qs with | nil => simp | cons P _ => have := hqin P List.mem_cons_self; have := P.hle; omega
  have hw_gap : ∀ (xs' : List (BracketPair n)), TopLevelPairs xs' →
      ∀ (ys' : List (BracketPair n)), TopLevelPairs ys' →
      (∀ P ∈ ys', ∃ W ∈ xs', W.l.val ≤ P.l.val ∧ P.r.val ≤ W.r.val) → (ys'.map pairLen).sum ≤ (xs'.map pairLen).sum ∧
      (∀ W ∈ xs', ∀ (lo hi : Nat), hi ≤ W.r.val + 1 → W.l.val ≤ lo →
        (∀ P ∈ ys', W.l.val ≤ P.l.val → P.r.val ≤ W.r.val → lo ≤ P.l.val ∧ P.r.val < hi) →
        pairLen W - (hi - lo) ≤ (xs'.map pairLen).sum - (ys'.map pairLen).sum) := fun xs' hxs' => by
    induction xs' with
    | nil => exact fun ys' _ h => match ys' with
        | [] => ⟨Nat.le_refl 0, fun _ hw => by cases hw⟩
        | P :: _ => let ⟨_, hw, _⟩ := h P List.mem_cons_self; False.elim (by cases hw)
    | cons W tl ih =>
        intro ys' hys' hcov'; let ysW := ys'.filter fun P => decide (W.l.val ≤ P.l.val ∧ P.r.val ≤ W.r.val)
        let ysRest := ys'.filter fun P => !decide (W.l.val ≤ P.l.val ∧ P.r.val ≤ W.r.val)
        have hsum_part : (ys'.map pairLen).sum = (ysW.map pairLen).sum + (ysRest.map pairLen).sum :=
          (filter_map_sum_split pairLen (fun P => decide (W.l.val ≤ P.l.val ∧ P.r.val ≤ W.r.val)) ys').symm
        have hW_bound : (ysW.map pairLen).sum ≤ pairLen W := by
          have hb := hsub_sum W.r.isLt ysW (topLevelPairs_filter hys' _) fun P hP => by
            have hp := of_decide_eq_true (List.mem_filter.mp hP).2; exact ⟨hp.1, by omega⟩
          dsimp only [pairLen]; have := W.hle; omega
        have hcov_rest : ∀ P ∈ ysRest, ∃ W' ∈ tl, W'.l.val ≤ P.l.val ∧ P.r.val ≤ W'.r.val := fun P hP => by
          obtain ⟨hPy, hnot⟩ := List.mem_filter.mp hP; obtain ⟨W', hW', h1, h2⟩ := hcov' P hPy
          rcases List.mem_cons.mp hW' with rfl | hWtl; · simp [h1, h2] at hnot
          · exact ⟨W', hWtl, h1, h2⟩
        obtain ⟨ih_sum, ih_gap⟩ := ih (List.pairwise_cons.mp hxs').2 ysRest (topLevelPairs_filter hys' _) hcov_rest
        have htot : (ys'.map pairLen).sum ≤ ((W :: tl).map pairLen).sum := by
          simp only [List.map_cons, List.sum_cons]; omega
        refine ⟨htot, fun W₀ hW₀ lo hi hhi hlo hbox => ?_⟩; rcases List.mem_cons.mp hW₀ with rfl | hWtl
        · have hsubW : (ysW.map pairLen).sum ≤ hi - lo :=
            hsub_sum (le_trans hhi W₀.r.isLt) ysW (topLevelPairs_filter hys' _) fun P hP => by
              have hp := List.mem_filter.mp hP; have hb := of_decide_eq_true hp.2; exact hbox P hp.1 hb.1 hb.2
          simp only [List.map_cons, List.sum_cons]; omega
        · have hg := ih_gap W₀ hWtl lo hi hhi hlo fun P hP h1 h2 => hbox P (List.mem_filter.mp hP).1 h1 h2
          simp only [List.map_cons, List.sum_cons]; omega
  obtain ⟨htot, hgap⟩ := hw_gap xs hxs ys hys hcov; have hpick_ex : ∀ {α : Type} (l : List α) (f : α → Nat), l ≠ [] →
      (∃ x ∈ l, ∀ y ∈ l, f y ≤ f x) ∧ ∃ x ∈ l, ∀ y ∈ l, f x ≤ f y := fun {α} l f hne => by
    induction l with | nil => contradiction | cons x tl ih => cases tl with
      | nil => exact ⟨⟨x, List.mem_cons_self, fun _ hy => by rw [List.mem_singleton.mp hy]⟩,
          ⟨x, List.mem_cons_self, fun _ hy => by rw [List.mem_singleton.mp hy]⟩⟩
      | cons _ _ =>
          obtain ⟨⟨mx, hmx, hmfx⟩, ⟨mn, hmn, hmfn⟩⟩ := ih (by simp)
          refine ⟨?_, ?_⟩ <;> [by_cases hxm : f mx ≤ f x; by_cases hxm : f x ≤ f mn]
          · exact ⟨x, List.mem_cons_self, fun z hz =>
              (List.mem_cons.mp hz).elim (· ▸ le_rfl) fun hz' => le_trans (hmfx z hz') hxm⟩
          · exact ⟨mx, List.mem_cons_of_mem x hmx, fun z hz =>
              (List.mem_cons.mp hz).elim (· ▸ by omega) (hmfx z)⟩
          · exact ⟨x, List.mem_cons_self, fun z hz =>
              (List.mem_cons.mp hz).elim (· ▸ le_rfl) fun hz' => le_trans hxm (hmfn z hz')⟩
          · exact ⟨mn, List.mem_cons_of_mem x hmn, fun z hz =>
              (List.mem_cons.mp hz).elim (· ▸ by omega) (hmfn z)⟩
  refine ⟨htot, fun W hW ⟨P₀, hP₀, h1, h2⟩ => ?_, fun W hW ⟨P₀, hP₀, h1, h2⟩ => ?_⟩ <;>
    let l := ys.filter fun P => decide (W.l.val ≤ P.l.val ∧ P.r.val ≤ W.r.val) <;>
    have hne : l ≠ [] := fun hem => by
      have : P₀ ∈ l := List.mem_filter.mpr ⟨hP₀, decide_eq_true ⟨h1, h2⟩⟩; simp [hem] at this
  · obtain ⟨Pm, hPm, hm⟩ := (hpick_ex l (fun P => P.r.val) hne).1
    obtain ⟨hPmy, hPmb⟩ := List.mem_filter.mp hPm; obtain ⟨hlm, hrm⟩ := of_decide_eq_true hPmb
    have hgapm := hgap W hW W.l.val (Pm.r.val + 1) (by omega) le_rfl fun P hP ha hb =>
      ⟨ha, by have := hm P (List.mem_filter.mpr ⟨hP, decide_eq_true ⟨ha, hb⟩⟩); omega⟩
    dsimp [pairLen] at hgapm; have := W.hle; have := Pm.hle
    exact ⟨Pm, hPmy, hlm, hrm, fun P hP ha hb => hm P (List.mem_filter.mpr ⟨hP, decide_eq_true ⟨ha, hb⟩⟩), by omega⟩
  · obtain ⟨Pm, hPm, hm⟩ := (hpick_ex l (fun P => P.l.val) hne).2
    obtain ⟨hPmy, hPmb⟩ := List.mem_filter.mp hPm; obtain ⟨hlm, hrm⟩ := of_decide_eq_true hPmb
    have hgapm := hgap W hW Pm.l.val (W.r.val + 1) le_rfl hlm fun P hP ha hb =>
      ⟨hm P (List.mem_filter.mpr ⟨hP, decide_eq_true ⟨ha, hb⟩⟩), by omega⟩
    dsimp [pairLen] at hgapm; have := W.hle; have := Pm.hle
    exact ⟨Pm, hPmy, hlm, hrm, fun P hP ha hb => hm P (List.mem_filter.mpr ⟨hP, decide_eq_true ⟨ha, hb⟩⟩), by omega⟩
private theorem no_two_groups_in_wrapped {n w d j : Nat} (hw : 2 ≤ w) (hj : j + 1 ≤ d)
    {ps : List (BracketPair n)} {isNew : BracketPair n → Bool} {Q : BracketPair n}
    {grp : BracketPair n → Nat} {e : Nat → Nat}
    (htop : TopLevelPairs ps) (hlen : ps.length ≤ w) (hgrp_le : ∀ P ∈ ps, grp P ≤ d)
    (hQ_in : ∀ R ∈ ps, R.r.val < Q.l.val ∨ Q.r.val < R.l.val ∨ (Q.l.val < R.l.val ∧ R.r.val < Q.r.val))
    (hQ_gap : ∀ x, Q.l.val < x → x < Q.r.val → (∀ R ∈ ps, ¬ (R.l.val ≤ x ∧ x ≤ R.r.val)) →
      (∃ R₁ ∈ ps, x = R₁.r.val + 1) ∧ ∃ R₂ ∈ ps, x + 1 = R₂.l.val)
    (hQ_new : ∀ R ∈ ps, Q.l.val < R.l.val → R.r.val < Q.r.val → isNew R = true)
    (hzero : grpLen (ps.filter isNew) grp 0 + ((List.range (d + 1)).map e).sum ≤ 3 * j * w)
    (hsep : ∀ P Q', P ∈ ps → Q' ∈ ps → isNew P = true → isNew Q' = true →
      1 ≤ grp P → 1 ≤ grp Q' → grp P ≠ grp Q' → P.r.val < Q'.l.val →
      3 * d * w ≤ (Q'.l.val - P.r.val) + e (grp P) + e (grp Q')) :
    ∀ P₁ P₂, P₁ ∈ ps → P₂ ∈ ps → isNew P₁ = true → isNew P₂ = true →
      Q.l.val < P₁.l.val → P₁.r.val < Q.r.val → Q.l.val < P₂.l.val → P₂.r.val < Q.r.val →
      1 ≤ grp P₁ → 1 ≤ grp P₂ → grp P₁ = grp P₂ := by
  let psNew := ps.filter isNew; suffices h : ∀ (dist : Nat) (P₁ P₂ : BracketPair n), P₂.l.val - P₁.r.val = dist →
      P₁ ∈ ps → P₂ ∈ ps → isNew P₁ = true → isNew P₂ = true →
      Q.l.val < P₁.l.val → P₁.r.val < Q.r.val → Q.l.val < P₂.l.val → P₂.r.val < Q.r.val →
      1 ≤ grp P₁ → 1 ≤ grp P₂ → P₁.r.val < P₂.l.val → grp P₁ = grp P₂ by
    intro P₁ P₂ hP₁ hP₂ hn1 hn2 h11 h12 h21 h22 hg1 hg2; by_cases heq : P₁ = P₂
    · rw [heq]
    · rcases topLevelPairs_disjoint_of_ne htop hP₁ hP₂ heq with hlt | hlt
      · exact h _ P₁ P₂ rfl hP₁ hP₂ hn1 hn2 h11 h12 h21 h22 hg1 hg2 hlt
      · exact (h _ P₂ P₁ rfl hP₂ hP₁ hn2 hn1 h21 h22 h11 h12 hg2 hg1 hlt).symm
  intro dist; induction dist using Nat.strong_induction_on with | h dist ih =>
    intro P₁ P₂ rfl hP₁ hP₂ hn1 hn2 h11 h12 h21 h22 hg1 hg2 hlt
    have hP1le := P₁.hle; have hP2le := P₂.hle; have hQle := Q.hle; by_contra hne
    have hm12 := hsep P₁ P₂ hP₁ hP₂ hn1 hn2 hg1 hg2 hne hlt
    by_cases hex : ∃ R ∈ ps, isNew R = true ∧ P₁.r.val < R.l.val ∧ R.r.val < P₂.l.val ∧ 1 ≤ grp R
    · obtain ⟨R, hR, hRn, hRl, hRr, hgR⟩ := hex; have hRle := R.hle
      by_cases hR1 : grp R = grp P₁
      · exact absurd (ih (P₂.l.val - R.r.val) (by omega) R P₂ rfl hR hP₂ hRn hn2 (by omega)
          (by omega) h21 h22 hgR hg2 hRr) (by rw [hR1]; exact hne)
      · exact absurd (ih (R.l.val - P₁.r.val) (by omega) P₁ R rfl hP₁ hR hn1 hRn h11 h12
          (by omega) (by omega) hg1 hgR hRl) (fun h => hR1 h.symm)
    · let rs := psNew.filter fun R => decide (P₁.r.val < R.l.val ∧ R.r.val < P₂.l.val)
      have hrs_zero : ∀ R ∈ rs, grp R = 0 := fun R hR => by
        obtain ⟨hm, hb⟩ := List.mem_filter.mp hR; obtain ⟨hRp, hRn⟩ := List.mem_filter.mp hm
        obtain ⟨h1, h2⟩ := of_decide_eq_true hb; by_contra hnz; exact hex ⟨R, hRp, hRn, h1, h2, Nat.pos_of_ne_zero hnz⟩
      have hrs_len : rs.length ≤ w := le_trans (List.length_filter_le _ _) (le_trans (List.length_filter_le _ _) hlen)
      have hrs_sub : (rs.map fun R => pairLen R + 1).sum ≤ grpLen psNew grp 0 + w := by
        have hsp : ∀ l : List (BracketPair n), (l.map fun R => pairLen R + 1).sum = (l.map pairLen).sum + l.length :=
          fun l => by induction l with | nil => simp | cons _ _ ihl => simp [ihl]; omega
        have h2 := list_nodup_map_sum_le pairLen rs (psNew.filter fun P => decide (grp P == 0))
          ((topLevelPairs_nodup htop).sublist (List.filter_sublist.trans List.filter_sublist))
          fun R hR => List.mem_filter.mpr ⟨(List.mem_filter.mp hR).1, decide_eq_true (beq_iff_eq.mpr (hrs_zero R hR))⟩
        have h1 : (rs.map pairLen).sum ≤ grpLen psNew grp 0 := h2; rw [hsp]; omega
      have hcnt : P₂.l.val - (P₁.r.val + 1) ≤ 1 + (rs.map fun R => pairLen R + 1).sum := by
        have h1lt : P₁.r.val + 1 < n := by have := P₂.l.isLt; omega
        refine le_trans (interval_cover_sum_le (P₁.r.val + 1) P₂.l.val (by omega) (Nat.le_of_lt P₂.l.isLt)
          rs [⟨P₁.r.val + 1, h1lt⟩] fun x hx1 hx2 => ?_) (by simp)
        by_cases hcv : ∃ R ∈ ps, R.l.val ≤ x.val ∧ x.val ≤ R.r.val
        · obtain ⟨R, hR, hRl, hRr⟩ := hcv; have hRle := R.hle
          have hRin : Q.l.val < R.l.val ∧ R.r.val < Q.r.val := by
            rcases hQ_in R hR with h | h | h <;> [omega; omega; exact h]
          have hd1 := topLevelPairs_disjoint_of_ne htop hR hP₁ (fun heq => by subst heq; omega)
          have hd2 := topLevelPairs_disjoint_of_ne htop hR hP₂ (fun heq => by subst heq; omega)
          have hbt : P₁.r.val < R.l.val ∧ R.r.val < P₂.l.val := by
            rcases hd1 with _ | _ <;> rcases hd2 with _ | _ <;> omega
          exact Or.inr ⟨R, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hR, hQ_new R hR hRin.1 hRin.2⟩,
            decide_eq_true hbt⟩, hRl, by omega⟩
        · obtain ⟨⟨R₁, hR₁, hR₁eq⟩, _⟩ := hQ_gap x.val (by omega) (by omega) fun R hR hc => hcv ⟨R, hR, hc⟩
          have hR1le := R₁.hle; by_cases hRP1 : R₁ = P₁
          · subst hRP1; exact Or.inl (List.mem_singleton.mpr (Fin.ext (by dsimp; omega)))
          · have hRin : Q.l.val < R₁.l.val ∧ R₁.r.val < Q.r.val := by
              rcases hQ_in R₁ hR₁ with h | h | h <;> [omega; omega; exact h]
            have hd1 := topLevelPairs_disjoint_of_ne htop hR₁ hP₁ hRP1
            have hRl1 : P₁.r.val < R₁.l.val := by rcases hd1 with _ | _ <;> omega
            exact Or.inr ⟨R₁, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hR₁, hQ_new R₁ hR₁ hRin.1 hRin.2⟩,
              decide_eq_true ⟨hRl1, by omega⟩⟩, by omega, by omega⟩
      have he_two : e (grp P₁) + e (grp P₂) ≤ ((List.range (d + 1)).map e).sum := by
        have h12 := list_nodup_map_sum_le e [grp P₁, grp P₂] (List.range (d + 1)) (by simp [hne]) fun g hg =>
          List.mem_range.mpr (by
            rcases List.mem_cons.mp hg with rfl | hg'
            · have := hgrp_le P₁ hP₁; omega
            · rcases List.mem_singleton.mp hg' with rfl; have := hgrp_le P₂ hP₂; omega)
        simpa [List.map_cons, List.sum_cons] using h12
      dsimp only [psNew] at hm12 hrs_sub hzero he_two; have hbad : 3 * d * w ≤ 3 * j * w + w + 2 := by omega
      have hgood : 3 * j * w + w + 2 < 3 * d * w := by nlinarith
      omega
private theorem sum_grpLen_partition {n : Nat} (grp : BracketPair n → Nat) :
    ∀ (d : Nat) (ps : List (BracketPair n)), (∀ P ∈ ps, grp P ≤ d) →
      (ps.map pairLen).sum = grpLen ps grp 0 + ((List.range d).map fun k => grpLen ps grp (k + 1)).sum
  | 0, ps, h => by
      have hf : ps.filter (fun P => decide (grp P == 0)) = ps :=
        List.filter_eq_self.mpr fun P hP => decide_eq_true (beq_iff_eq.mpr (Nat.le_zero.mp (h P hP)))
      dsimp only [grpLen]; rw [hf]; simp
  | d + 1, ps, h => by
      let psLe := ps.filter fun P => decide (grp P ≤ d); let psTop := ps.filter fun P => !decide (grp P ≤ d)
      have hsplit := filter_map_sum_split pairLen (fun P => decide (grp P ≤ d)) ps
      have ih := sum_grpLen_partition grp d psLe fun P hP => of_decide_eq_true (List.mem_filter.mp hP).2
      have hgl : ∀ g, g ≤ d → grpLen ps grp g = grpLen psLe grp g := fun g hg => by
        dsimp only [grpLen, psLe]; rw [List.filter_filter]; congr 2; refine List.filter_congr fun P _ => ?_
        apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨fun h1 => ⟨h1, by omega⟩, (·.1)⟩
      have htop_eq : psTop = ps.filter fun P => decide (grp P == d + 1) := List.filter_congr fun P hP => by
        have := h P hP; cases hb : decide (grp P ≤ d) <;>
          [ (have hf := of_decide_eq_false hb; simp [show grp P = d + 1 by omega]);
            (have ht := of_decide_eq_true hb; simp [show ¬(grp P = d + 1) by omega]) ]
      have htop_sum : grpLen ps grp (d + 1) = (psTop.map pairLen).sum := by dsimp only [grpLen]; rw [htop_eq]
      have hmap : (List.range d).map (fun k => grpLen ps grp (k + 1)) =
          (List.range d).map (fun k => grpLen psLe grp (k + 1)) :=
        List.map_congr_left fun k hk => hgl (k + 1) (by rw [List.mem_range] at hk; omega)
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hmap,
        hgl 0 (Nat.zero_le _), htop_sum]; dsimp only [psLe, psTop] at hsplit ih ⊢; omega

private theorem proverForcesWin_active {n M R : Nat} {P : BracketProver n}
    {ps : List (BracketPair n)} {ρ : BracketPartial n} (hProver : ProverForcesWin n M R P ρ) (hdom : Dominates ps ρ) :
    0 < R ∧ partialSize ρ ≤ M := by
  cases P with
  | done =>
      obtain ⟨_, σ, hcc, _, hpe⟩ := hdom; have hax := falsifiesBracketAxiom_mono hpe hcc.1
      rw [(proverForcesWin_done_elim hProver).1] at hax; cases hax
  | forget _ _ => cases R with | zero => exact False.elim hProver | succ _ => exact ⟨Nat.zero_lt_succ _, hProver.1⟩
  | query _ _ => cases R with | zero => exact False.elim hProver | succ _ => exact ⟨Nat.zero_lt_succ _, hProver.1⟩
private theorem move_preserves_grp {n w d j Ak a₀ b₀ gA gB : Nat} (hw : 2 ≤ w) (hd : 1 ≤ d)
    (hj : j + 1 ≤ d) (ha₀ : a₀ ≤ b₀) (hb₀ : b₀ ≤ n) (hlo : a₀ + (d + 2) ≤ gA) (hgAB : 4 ≤ gB - gA)
    (hhi : gB ≤ b₀ - (d + 2)) {ps : List (BracketPair n)} {ρ : BracketPartial n}
    (htop : TopLevelPairs ps) (hlen : ps.length ≤ w) (hdom : Dominates ps ρ) (hmin : MinimalFor ps ρ)
    (huncov : ∀ P ∈ ps, P.r.val < gA ∨ gB ≤ P.l.val) (hglob : GlobalMonotone ps)
    (hmoat : ∀ P ∈ ps,
      (P.color = .red → P.r.val < a₀ ∨ (a₀ ≤ P.l.val ∧ P.r.val + (d - j) + 2 ≤ b₀)) ∧
      (P.color = .blue → b₀ ≤ P.l.val ∨ (a₀ + (d - j) + 2 ≤ P.l.val ∧ P.r.val < b₀)))
    {grp : BracketPair n → Nat} {e : Nat → Nat}
    (hgrp_le : ∀ P ∈ (ps.filter fun P => decide (a₀ ≤ P.l.val ∧ P.r.val < b₀)), grp P ≤ j)
    (he_zero : ∀ g, j < g → e g = 0)
    (hgrp_e : ∀ g, 1 ≤ g → g ≤ d → grpLen (ps.filter fun P => decide (a₀ ≤ P.l.val ∧ P.r.val < b₀)) grp g ≤ Ak + e g)
    (hzero : grpLen (ps.filter fun P => decide (a₀ ≤ P.l.val ∧ P.r.val < b₀)) grp 0 +
      ((List.range (d + 1)).map e).sum ≤ 3 * j * w)
    (hsep : ∀ P Q, P ∈ (ps.filter fun P => decide (a₀ ≤ P.l.val ∧ P.r.val < b₀)) →
      Q ∈ (ps.filter fun P => decide (a₀ ≤ P.l.val ∧ P.r.val < b₀)) → 1 ≤ grp P → 1 ≤ grp Q → grp P ≠ grp Q →
      P.r.val < Q.l.val → 3 * d * w ≤ (Q.l.val - P.r.val) + e (grp P) + e (grp Q)) :
    let ps' := movePairs ps gA gB; let gA' := moveA ps gA; let gB' := moveB ps gB
    let psInt' := ps'.filter fun P => decide (a₀ ≤ P.l.val ∧ P.r.val < b₀)
    ∃ (grp' : BracketPair n → Nat) (e' : Nat → Nat),
      gA ≤ gA' ∧ gA' ≤ gA + 1 ∧ gB - 1 ≤ gB' ∧ gB' ≤ gB ∧ gA' ≤ gB' ∧ (gB - gA) - 2 ≤ gB' - gA' ∧
      TopLevelPairs ps' ∧ MonotoneSeparated ps' gA' gB' ∧ Dominates ps' ρ ∧ MinimalFor ps' ρ ∧
      (∀ Q ∈ ps', Q ∈ ps ∨ (a₀ ≤ Q.l.val ∧ Q.r.val < b₀)) ∧
      (∀ Q ∈ ps', (Q.color = .red → Q.r.val < a₀ ∨ (a₀ ≤ Q.l.val ∧ Q.r.val + (d - (j + 1)) + 2 ≤ b₀)) ∧
        (Q.color = .blue → b₀ ≤ Q.l.val ∨ (a₀ + (d - (j + 1)) + 2 ≤ Q.l.val ∧ Q.r.val < b₀))) ∧
      (∀ W ∈ psInt', grp' W ≤ j) ∧ (∀ g, j < g → e' g = 0) ∧
      (∀ g, 1 ≤ g → g ≤ d → grpLen psInt' grp' g ≤ Ak + e' g) ∧
      grpLen psInt' grp' 0 + ((List.range (d + 1)).map e').sum ≤ 3 * j * w + 2 * w ∧
      (∀ W₁ W₂, W₁ ∈ psInt' → W₂ ∈ psInt' → 1 ≤ grp' W₁ → 1 ≤ grp' W₂ → grp' W₁ ≠ grp' W₂ → W₁.r.val < W₂.l.val →
        3 * d * w ≤ (W₂.l.val - W₁.r.val) + e' (grp' W₁) + e' (grp' W₂)) := by
  let isInt : BracketPair n → Bool := fun P => decide (a₀ ≤ P.l.val ∧ P.r.val < b₀)
  let psInt := ps.filter isInt; let ps' := movePairs ps gA gB; let psInt' := ps'.filter isInt
  change ∀ P ∈ psInt, grp P ≤ j at hgrp_le; change ∀ g, 1 ≤ g → g ≤ d → grpLen psInt grp g ≤ Ak + e g at hgrp_e
  change grpLen psInt grp 0 + ((List.range (d + 1)).map e).sum ≤ 3 * j * w at hzero
  change ∀ P Q, P ∈ psInt → Q ∈ psInt → 1 ≤ grp P → 1 ≤ grp Q → grp P ≠ grp Q → P.r.val < Q.l.val →
    3 * d * w ≤ (Q.l.val - P.r.val) + e (grp P) + e (grp Q) at hsep
  obtain ⟨ha1, ha2, hb1, hb2, hab', hlen', htop', hmon', hdom', hmin', hsum', hline'⟩ :=
    moveConfig_spec (a := gA) (b := gB) (by omega) (by omega) hgAB htop hdom hmin huncov hglob
  have hwrap_moat : ∀ Q ∈ ps', Q ∉ ps → a₀ + (d - (j + 1)) + 2 ≤ Q.l.val ∧ Q.r.val + (d - (j + 1)) + 2 ≤ b₀ :=
    fun Q hQ hQnot => by
    rcases hline' Q hQ with h | ⟨_, ⟨P₁, hP₁, hP1c, _⟩, _⟩ | ⟨_, _, ⟨P₂, hP₂, hP2c, _⟩, _⟩
    · exact absurd h hQnot
    · have := (hmoat P₁ hP₁).2 hP1c; have := P₁.hle; omega
    · have := (hmoat P₂ hP₂).1 hP2c; have := P₂.hle; omega
  have hmoat' : ∀ Q ∈ ps', (Q.color = .red → Q.r.val < a₀ ∨ (a₀ ≤ Q.l.val ∧ Q.r.val + (d - (j + 1)) + 2 ≤ b₀)) ∧
      (Q.color = .blue → b₀ ≤ Q.l.val ∨ (a₀ + (d - (j + 1)) + 2 ≤ Q.l.val ∧ Q.r.val < b₀)) := fun Q hQ => by
    by_cases hQp : Q ∈ ps
    · exact ⟨fun hc => ((hmoat Q hQp).1 hc).imp id (fun h => ⟨h.1, by omega⟩),
        fun hc => ((hmoat Q hQp).2 hc).imp id (fun h => ⟨by omega, h.2⟩)⟩
    · have hwq := hwrap_moat Q hQ hQp; exact ⟨fun _ => Or.inr (by omega), fun _ => Or.inr (by omega)⟩
  let grp' : BracketPair n → Nat := fun W =>
    (psInt.find? fun P => decide (W.l.val ≤ P.l.val ∧ P.r.val ≤ W.r.val ∧ 1 ≤ grp P)).elim 0 grp
  have hgrp'_uniq : ∀ {W P : BracketPair n}, W ∈ ps' → P ∈ psInt → W.l.val ≤ P.l.val → P.r.val ≤ W.r.val →
      1 ≤ grp P → grp' W = grp P := fun {W P} hW hP h1 h2 hg => by
    have hp_mem : P ∈ ps := (List.mem_filter.mp hP).1
    cases hf : psInt.find? fun R => decide (W.l.val ≤ R.l.val ∧ R.r.val ≤ W.r.val ∧ 1 ≤ grp R) with
    | none => exact absurd (List.find?_eq_none.mp hf P hP) (by simp [h1, h2, hg])
    | some P₀ =>
        have hP₀ := List.mem_of_find?_eq_some hf; obtain ⟨hl₀, hr₀, hg₀⟩ := of_decide_eq_true
          (List.find?_some (p := fun R => decide (W.l.val ≤ R.l.val ∧ R.r.val ≤ W.r.val ∧ 1 ≤ grp R)) hf)
        have hP₀_mem := (List.mem_filter.mp hP₀).1; dsimp only [grp']; rw [hf]; dsimp only [Option.elim]
        have := W.hle; have := P₀.hle; have := P.hle; by_cases hWp : W ∈ ps
        · have e1 : W = P₀ := by_contra fun hn => by
            rcases topLevelPairs_disjoint_of_ne htop hWp hP₀_mem hn with h | h <;> omega
          have e2 : W = P := by_contra fun hn => by
            rcases topLevelPairs_disjoint_of_ne htop hWp hp_mem hn with h | h <;> omega
          rw [← e1, ← e2]
        · obtain ⟨hW_in, hW_gap⟩ :
              (∀ R ∈ ps, R.r.val < W.l.val ∨ W.r.val < R.l.val ∨ (W.l.val < R.l.val ∧ R.r.val < W.r.val)) ∧
              (∀ x, W.l.val < x → x < W.r.val → (∀ R ∈ ps, ¬ (R.l.val ≤ x ∧ x ≤ R.r.val)) →
                (∃ R₁ ∈ ps, x = R₁.r.val + 1) ∧ ∃ R₂ ∈ ps, x + 1 = R₂.l.val) := by
            rcases hline' W hW with h | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩
            · exact absurd h hWp
            · exact ⟨h1, h2⟩
            · exact ⟨h1, h2⟩
          have hwm := hwrap_moat W hW hWp; have hlt0 : W.l.val < P₀.l.val ∧ P₀.r.val < W.r.val := by
            rcases hW_in P₀ hP₀_mem with h | h | h <;> [omega; omega; exact h]
          have hltP : W.l.val < P.l.val ∧ P.r.val < W.r.val := by
            rcases hW_in P hp_mem with h | h | h <;> [omega; omega; exact h]
          let grp0 : BracketPair n → Nat := fun R => if isInt R then grp R else 0
          have h0_le : ∀ R ∈ ps, grp0 R ≤ d := fun R hR => by
            dsimp only [grp0]; split_ifs with hi
            · exact Nat.le_trans (hgrp_le R (List.mem_filter.mpr ⟨hR, hi⟩)) (by omega)
            · exact Nat.zero_le d
          have h0_eq : grpLen (ps.filter isInt) grp0 0 = grpLen psInt grp 0 := by
            dsimp only [grpLen, psInt]; congr 2; refine List.filter_congr fun R hR => ?_
            have hi := (List.mem_filter.mp hR).2; simp [grp0, hi]
          have h0_eq' := no_two_groups_in_wrapped (isNew := isInt) hw hj htop hlen h0_le hW_in hW_gap
            (fun R _ h1 h2 => decide_eq_true ⟨by omega, by omega⟩) (by rwa [h0_eq])
            (fun R₁ R₂ hR₁ hR₂ hi1 hi2 hg1 hg2 hne hlt => by
              have e1 : grp0 R₁ = grp R₁ := by simp [grp0, hi1]
              have e2 : grp0 R₂ = grp R₂ := by simp [grp0, hi2]
              rw [e1] at hg1; rw [e2] at hg2; rw [e1, e2] at hne ⊢
              exact hsep R₁ R₂ (List.mem_filter.mpr ⟨hR₁, hi1⟩) (List.mem_filter.mpr ⟨hR₂, hi2⟩) hg1 hg2 hne hlt)
            P₀ P hP₀_mem hp_mem (List.mem_filter.mp hP₀).2 (List.mem_filter.mp hP).2 hlt0.1 hlt0.2 hltP.1 hltP.2
            (by simp [grp0, (List.mem_filter.mp hP₀).2, hg₀]) (by simp [grp0, (List.mem_filter.mp hP).2, hg])
          simpa [grp0, (List.mem_filter.mp hP₀).2, (List.mem_filter.mp hP).2] using h0_eq'
  have hcov_old : ∀ P ∈ psInt, 1 ≤ grp P →
      ∃ W ∈ psInt', W.l.val ≤ P.l.val ∧ P.r.val ≤ W.r.val ∧ grp' W = grp P := fun P hP hg => by
    obtain ⟨hsupp, σ, hcc, hce, hpe⟩ := hdom; have hp_mem : P ∈ ps := (List.mem_filter.mp hP).1
    obtain ⟨i, hPicov, hi_some⟩ := minimalFor_witness ⟨hsupp, σ, hcc, hce, hpe⟩ hmin hp_mem
    obtain ⟨W, hW, hWcov⟩ := (coveredByPairs_iff ps' i).mp (hdom'.1 i hi_some)
    dsimp only [BracketPair.covers] at hPicov hWcov; rw [decide_eq_true_eq] at hPicov hWcov
    have hWP_eq : W ∈ ps → W = P := fun hWp => by_contra fun hn => by
      rcases topLevelPairs_disjoint_of_ne htop hWp hp_mem hn with h | h <;> omega
    have hWsub : W.l.val ≤ P.l.val ∧ P.r.val ≤ W.r.val := by
      rcases hline' W hW with hWp | ⟨_, _, _, hW_in, _⟩ | ⟨_, _, _, hW_in, _⟩
      · rw [hWP_eq hWp]; exact ⟨le_rfl, le_rfl⟩
      · rcases hW_in P hp_mem with h | h | h <;> [omega; omega; exact ⟨by omega, by omega⟩]
      · rcases hW_in P hp_mem with h | h | h <;> [omega; omega; exact ⟨by omega, by omega⟩]
    have hWint : isInt W = true := by
      by_cases hWp : W ∈ ps
      · rw [hWP_eq hWp]; exact (List.mem_filter.mp hP).2
      · have hwm := hwrap_moat W hW hWp; exact decide_eq_true ⟨by omega, by omega⟩
    exact ⟨W, List.mem_filter.mpr ⟨hW, hWint⟩, hWsub.1, hWsub.2, hgrp'_uniq hW hP hWsub.1 hWsub.2 hg⟩
  have hgrp'_le : ∀ W ∈ psInt', grp' W ≤ j := fun W _ => by
    dsimp only [grp']; cases hf : psInt.find? fun R => decide (W.l.val ≤ R.l.val ∧ R.r.val ≤ W.r.val ∧ 1 ≤ grp R) with
    | none => exact Nat.zero_le _ | some P₀ => exact hgrp_le P₀ (List.mem_of_find?_eq_some hf)
  let e' : Nat → Nat := fun g => if 1 ≤ g ∧ g ≤ j then e g + (grpLen psInt' grp' g - grpLen psInt grp g) else 0
  have hsub_gap : ∀ g, 1 ≤ g → g ≤ d →
      let xs := psInt'.filter fun W => decide (grp' W == g); let ys := psInt.filter fun P => decide (grp P == g)
      (ys.map pairLen).sum ≤ (xs.map pairLen).sum ∧
      (∀ W ∈ xs, (∃ P ∈ ys, W.l.val ≤ P.l.val ∧ P.r.val ≤ W.r.val) → ∃ Pmax ∈ ys, W.l.val ≤ Pmax.l.val ∧
        Pmax.r.val ≤ W.r.val ∧ (∀ P ∈ ys, W.l.val ≤ P.l.val → P.r.val ≤ W.r.val → P.r.val ≤ Pmax.r.val) ∧
        W.r.val - Pmax.r.val ≤ (xs.map pairLen).sum - (ys.map pairLen).sum) ∧
      (∀ W ∈ xs, (∃ P ∈ ys, W.l.val ≤ P.l.val ∧ P.r.val ≤ W.r.val) → ∃ Pmin ∈ ys, W.l.val ≤ Pmin.l.val ∧
        Pmin.r.val ≤ W.r.val ∧ (∀ P ∈ ys, W.l.val ≤ P.l.val → P.r.val ≤ W.r.val → Pmin.l.val ≤ P.l.val) ∧
        Pmin.l.val - W.l.val ≤ (xs.map pairLen).sum - (ys.map pairLen).sum) := fun g _ _ => by
    refine subintervals_right_gap_le (topLevelPairs_filter (topLevelPairs_filter htop' _) _)
      (topLevelPairs_filter (topLevelPairs_filter htop _) _) fun P hP => ?_
    obtain ⟨hPi, hPg⟩ := List.mem_filter.mp hP
    obtain ⟨W, hWi, h1, h2, hWg⟩ := hcov_old P hPi (by rw [decide_eq_true_eq, beq_iff_eq] at hPg; omega)
    exact ⟨W, List.mem_filter.mpr ⟨hWi,
      decide_eq_true (beq_iff_eq.mpr (by rw [hWg]; exact eq_of_beq (of_decide_eq_true hPg)))⟩, h1, h2⟩
  have h_ext_eq : (ps'.filter (fun P => !isInt P) |>.map pairLen).sum =
      (ps.filter (fun P => !isInt P) |>.map pairLen).sum := by
    let ext' := ps'.filter fun P => !isInt P; let ext := ps.filter fun P => !isInt P; refine Nat.le_antisymm
      (list_nodup_map_sum_le pairLen ext' ext ((topLevelPairs_nodup htop').sublist List.filter_sublist) fun Q hQ => ?_)
      (list_nodup_map_sum_le pairLen ext ext' ((topLevelPairs_nodup htop).sublist List.filter_sublist) fun Q hQ => ?_)
    · obtain ⟨hQp, hQn⟩ := List.mem_filter.mp hQ
      have hQ_ps : Q ∈ ps := by_contra fun hn => by
        have hwm := hwrap_moat Q hQp hn; simp [isInt, show a₀ ≤ Q.l.val ∧ Q.r.val < b₀ by omega] at hQn
      exact List.mem_filter.mpr ⟨hQ_ps, hQn⟩
    · obtain ⟨hQp, hQn⟩ := List.mem_filter.mp hQ
      have hni : ¬(a₀ ≤ Q.l.val ∧ Q.r.val < b₀) := fun h => by
        have htr : isInt Q = true := decide_eq_true h; simp [htr] at hQn
      have hQp' : Q ∈ ps' := by
        cases hc : Q.color with
        | red =>
            rcases (hmoat Q hQp).1 hc with h | h
            · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_filter.mpr ⟨hQp, by simp [hc, show Q.r.val < gA by omega]⟩)))
            · exact absurd ⟨h.1, by omega⟩ hni
        | blue =>
            rcases (hmoat Q hQp).2 hc with h | h
            · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hQp, by simp [hc, show gB ≤ Q.l.val by omega]⟩)
            · exact absurd ⟨by omega, h.2⟩ hni
      exact List.mem_filter.mpr ⟨hQp', hQn⟩
  have hsum_int : (psInt'.map pairLen).sum ≤ (psInt.map pairLen).sum + 2 * w := by
    have hs1 := filter_map_sum_split pairLen isInt ps; have hs2 := filter_map_sum_split pairLen isInt ps'
    change (psInt.map pairLen).sum + (ps.filter (fun P => !isInt P) |>.map pairLen).sum = _ at hs1
    change (psInt'.map pairLen).sum + (ps'.filter (fun P => !isInt P) |>.map pairLen).sum = _ at hs2
    change (ps'.map pairLen).sum ≤ (ps.map pairLen).sum + 2 * ps.length at hsum'; omega
  have hp1 := sum_grpLen_partition grp d psInt fun P hP => Nat.le_trans (hgrp_le P hP) (by omega)
  have hp2 := sum_grpLen_partition grp' d psInt' fun W hW => Nat.le_trans (hgrp'_le W hW) (by omega)
  have he_diff : ∀ k ∈ List.range d,
      e' (k + 1) + grpLen psInt grp (k + 1) = e (k + 1) + grpLen psInt' grp' (k + 1) := fun k hk => by
    have hkd : k + 1 ≤ d := by rw [List.mem_range] at hk; omega
    by_cases hkj : k + 1 ≤ j
    · have hge := (hsub_gap (k + 1) (by omega) hkd).1
      simp only [e', hkj, Nat.le_add_left, and_self, ↓reduceIte]; dsimp only [grpLen] at hge ⊢; omega
    · have hjlt : j < k + 1 := by omega
      have hz1 : grpLen psInt grp (k + 1) = 0 := by
        dsimp [grpLen]; rw [List.filter_eq_nil_iff.mpr fun P hP => by have := hgrp_le P hP; simp; omega]; simp
      have hz2 : grpLen psInt' grp' (k + 1) = 0 := by
        dsimp [grpLen]; rw [List.filter_eq_nil_iff.mpr fun W hW => by have := hgrp'_le W hW; simp; omega]; simp
      simp [e', hkj, he_zero (k + 1) hjlt, hz1, hz2]
  have hsum_range_add : ∀ (f g : Nat → Nat) (l : List Nat),
      (l.map fun k => f k + g k).sum = (l.map f).sum + (l.map g).sum := fun f g l => by
    induction l with | nil => simp | cons _ _ ihl => simp [ihl]; omega
  have hrange_split : ∀ (m : Nat) (fn : Nat → Nat),
      ((List.range (m + 1)).map fn).sum = fn 0 + ((List.range m).map fun k => fn (k + 1)).sum := fun m fn => by
    induction m with | zero => simp | succ _ ihm =>
      simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at ihm ⊢
      omega
  have he_sum_le : ((List.range (d + 1)).map e').sum + ((List.range d).map fun k => grpLen psInt grp (k + 1)).sum ≤
      ((List.range (d + 1)).map e).sum + ((List.range d).map fun k => grpLen psInt' grp' (k + 1)).sum := by
    have h0e := hrange_split d e; have h0e' := hrange_split d e'; have he0' : e' 0 = 0 := by simp [e']
    have hc : ((List.range d).map fun k => e' (k + 1) + grpLen psInt grp (k + 1)).sum =
        ((List.range d).map fun k => e (k + 1) + grpLen psInt' grp' (k + 1)).sum := by
      congr 1; exact List.map_congr_left he_diff
    rw [hsum_range_add, hsum_range_add] at hc; rw [h0e, h0e', he0', Nat.zero_add]; omega
  refine ⟨grp', e', ha1, ha2, hb1, hb2, hab', hlen', htop', hmon', hdom', hmin',
    (fun Q hQ => by_cases (fun h : Q ∈ ps => Or.inl h) fun h =>
      let hwq := hwrap_moat Q hQ h; Or.inr ⟨by omega, by omega⟩),
    hmoat', hgrp'_le, fun g hg => by simp [e', show ¬(g ≤ j) by omega], fun g hg1 hg2 => ?_,
    (by change grpLen psInt' grp' 0 + ((List.range (d + 1)).map e').sum ≤ 3 * j * w + 2 * w; omega),
    fun W₁ W₂ hW₁ hW₂ hg1 hg2 hne hlt => ?_⟩
  · by_cases hgj : g ≤ j
    · have h1 := (hsub_gap g hg1 hg2).1; have h2 := hgrp_e g hg1 hg2
      simp only [e', hg1, hgj, and_self, ↓reduceIte]
      change grpLen psInt' grp' g ≤ Ak + (e g + (grpLen psInt' grp' g - grpLen psInt grp g))
      dsimp only [grpLen] at h1 h2 ⊢; omega
    · have hzm : grpLen psInt' grp' g = 0 := by
        dsimp [grpLen]; rw [List.filter_eq_nil_iff.mpr fun W hW => by have := hgrp'_le W hW; simp; omega]; simp
      change grpLen psInt' grp' g ≤ Ak + e' g; simp only [e', hgj, and_false, ↓reduceIte]; rw [hzm]; exact Nat.zero_le _
  · have pick_end : ∀ W ∈ psInt', 1 ≤ grp' W → ∃ Pmax Pmin : BracketPair n, Pmax ∈ psInt ∧ Pmin ∈ psInt ∧
        grp Pmax = grp' W ∧ grp Pmin = grp' W ∧ Pmax.r.val ≤ W.r.val ∧ W.l.val ≤ Pmin.l.val ∧
        e (grp' W) ≤ e' (grp' W) ∧ W.r.val - Pmax.r.val ≤ e' (grp' W) - e (grp' W) ∧
        Pmin.l.val - W.l.val ≤ e' (grp' W) - e (grp' W) := fun W hWi hg => by
      have hgj : grp' W ≤ j := hgrp'_le W hWi; obtain ⟨_, hright, hleft⟩ := hsub_gap (grp' W) hg (by omega)
      have hW_mem : W ∈ psInt'.filter (fun R => decide (grp' R == grp' W)) := List.mem_filter.mpr ⟨hWi, by simp⟩
      have hexP : ∃ P ∈ psInt.filter (fun R => decide (grp R == grp' W)), W.l.val ≤ P.l.val ∧ P.r.val ≤ W.r.val := by
        have hg_find := hg; dsimp only [grp'] at hg_find
        cases hf : psInt.find? fun R => decide (W.l.val ≤ R.l.val ∧ R.r.val ≤ W.r.val ∧ 1 ≤ grp R) with
        | none => rw [hf] at hg_find; cases hg_find
        | some P₀ =>
            have hP₀ := List.mem_of_find?_eq_some hf; obtain ⟨hl₀, hr₀, _⟩ := of_decide_eq_true
              (List.find?_some (p := fun R => decide (W.l.val ≤ R.l.val ∧ R.r.val ≤ W.r.val ∧ 1 ≤ grp R)) hf)
            exact ⟨P₀, List.mem_filter.mpr
              ⟨hP₀, decide_eq_true (beq_iff_eq.mpr (by dsimp [grp']; rw [hf]; rfl))⟩, hl₀, hr₀⟩
      obtain ⟨Pmax, hPm1, _, hPmR, _, hdR⟩ := hright W hW_mem hexP
      obtain ⟨Pmin, hPmn1, hPmnL, _, _, hdL⟩ := hleft W hW_mem hexP
      obtain ⟨hPm_i, hPm_g⟩ := List.mem_filter.mp hPm1; obtain ⟨hPmn_i, hPmn_g⟩ := List.mem_filter.mp hPmn1
      have he_le : e (grp' W) ≤ e' (grp' W) := by
        simp only [e', hg, hgj, and_self, ↓reduceIte]; exact Nat.le_add_right _ _
      have he_eq : e' (grp' W) - e (grp' W) = grpLen psInt' grp' (grp' W) - grpLen psInt grp (grp' W) := by
        simp only [e', hg, hgj, and_self, ↓reduceIte]; omega
      refine ⟨Pmax, Pmin, hPm_i, hPmn_i, eq_of_beq (of_decide_eq_true hPm_g), eq_of_beq (of_decide_eq_true hPmn_g),
        hPmR, hPmnL, he_le, he_eq ▸ hdR, he_eq ▸ hdL⟩
    obtain ⟨Pmax, _, hPm_i, _, hPm_g, _, hPmR, _, he1, hdR, _⟩ := pick_end W₁ hW₁ hg1
    obtain ⟨_, Qmin, _, hQm_i, _, hQm_g, _, hQmL, he2, _, hdL⟩ := pick_end W₂ hW₂ hg2
    have hsp := hsep Pmax Qmin hPm_i hQm_i (by omega) (by omega) (by omega) (by omega)
    rw [hPm_g, hQm_g] at hsp; omega
private theorem advStepLevel (p : AdversaryParams) :
    ∀ (k : Nat), k ≤ p.l0 → ∀ (R a₀ b₀ : Nat) (ps : List (BracketPair p.n))
      (ρ : BracketPartial p.n) (P : BracketProver p.n),
      a₀ ≤ b₀ → b₀ ≤ p.n → minLen p k ≤ b₀ - a₀ → ProverForcesWin p.n p.w (R + p.d ^ k) P ρ →
      TopLevelPairs ps → MonotoneSeparated ps a₀ b₀ → Dominates ps ρ → MinimalFor ps ρ →
      ∃ (P' : BracketProver p.n) (ps' : List (BracketPair p.n)) (ρ' : BracketPartial p.n),
        ProverForcesWin p.n p.w R P' ρ' ∧ TopLevelPairs ps' ∧ Dominates ps' ρ' ∧ MinimalFor ps' ρ' ∧
        GlobalMonotone ps' ∧ (∀ Q ∈ ps', Q ∈ ps ∨ (a₀ ≤ Q.l.val ∧ Q.r.val < b₀) ∨
          (Q.isTrivial = true ∧ ((Q.l.val < a₀ ∧ Q.color = .red) ∨ (b₀ ≤ Q.l.val ∧ Q.color = .blue)))) ∧
        ((ps'.filter fun Q => decide (a₀ ≤ Q.l.val ∧ Q.r.val < b₀ ∧ Q ∉ ps)).map pairLen).sum ≤ coverBoundAux p.w p.d k
  | 0, _, R, a₀, b₀, ps, ρ, P, ha₀, hb₀, hlen, hP, htop, hmon, hdom, hmin => by
      have hmin0 : 2 ≤ b₀ - a₀ := by have := p.hn_big; dsimp [minLen] at hlen; simp only [Nat.mul_one] at hlen; omega
      have hP1 : ProverForcesWin p.n p.w (R + 1) P ρ := by simpa [Nat.pow_zero] using hP
      obtain ⟨P', ps', ρ', hP', htop', hdom', hmin', hglob', hmem', hsum'⟩ :=
        advBaseStep ha₀ hb₀ hmin0 hP1 htop hmon hdom hmin
      have hflt_le : ((ps'.filter fun Q => decide (a₀ ≤ Q.l.val ∧ Q.r.val < b₀ ∧ Q ∉ ps)).map pairLen).sum ≤
          ((ps'.filter fun Q => decide (Q ∉ ps)).map pairLen).sum :=
        list_nodup_map_sum_le pairLen _ _ ((topLevelPairs_nodup htop').sublist List.filter_sublist) fun Q hQ => by
          obtain ⟨hQp, hb⟩ := List.mem_filter.mp hQ
          exact List.mem_filter.mpr ⟨hQp, decide_eq_true (of_decide_eq_true hb).2.2⟩
      exact ⟨P', ps', ρ', hP', htop', hdom', hmin', hglob', fun Q hQ => (hmem' Q hQ).elim Or.inl
        (·.elim (fun h => Or.inr (Or.inl ⟨h.2.1, h.2.2⟩)) (Or.inr ∘ Or.inr)),
        by have := p.hd; dsimp [coverBoundAux]; omega⟩
  | k + 1, hk1, R, a₀, b₀, ps₀, ρ₀, P₀, ha₀, hb₀, hlen, hP₀, htop₀, hmon₀, hdom₀, hmin₀ => by
      let Ak := coverBoundAux p.w p.d k; let Ak1 := coverBoundAux p.w p.d (k + 1)
      let isInt : BracketPair p.n → Bool := fun P => decide (a₀ ≤ P.l.val ∧ P.r.val < b₀)
      let StepInv (j : Nat) (P : BracketProver p.n) (ps : List (BracketPair p.n))
          (ρ : BracketPartial p.n) (grp : BracketPair p.n → Nat) (e : Nat → Nat) : Prop :=
        ProverForcesWin p.n p.w (R + (p.d - j) * p.d ^ k) P ρ ∧ TopLevelPairs ps ∧ Dominates ps ρ ∧
        MinimalFor ps ρ ∧ GlobalMonotone ps ∧
        (∀ Q ∈ ps, Q ∈ ps₀ ∨ (a₀ ≤ Q.l.val ∧ Q.r.val < b₀) ∨
          (Q.isTrivial = true ∧ ((Q.l.val < a₀ ∧ Q.color = .red) ∨ (b₀ ≤ Q.l.val ∧ Q.color = .blue)))) ∧
        (∀ Q ∈ ps, (Q.color = .red → Q.r.val < a₀ ∨ (a₀ ≤ Q.l.val ∧ Q.r.val + (p.d - j) + 2 ≤ b₀)) ∧
          (Q.color = .blue → b₀ ≤ Q.l.val ∨ (a₀ + (p.d - j) + 2 ≤ Q.l.val ∧ Q.r.val < b₀))) ∧
        (∀ Q ∈ ps.filter isInt, grp Q ≤ j) ∧ (∀ g, j < g → e g = 0) ∧
        (∀ g, 1 ≤ g → g ≤ p.d → grpLen (ps.filter isInt) grp g ≤ Ak + e g) ∧
        grpLen (ps.filter isInt) grp 0 + ((List.range (p.d + 1)).map e).sum ≤ 3 * j * p.w ∧
        (∀ P₁ P₂, P₁ ∈ ps.filter isInt → P₂ ∈ ps.filter isInt → 1 ≤ grp P₁ → 1 ≤ grp P₂ →
          grp P₁ ≠ grp P₂ → P₁.r.val < P₂.l.val → 3 * p.d * p.w ≤ (P₂.l.val - P₁.r.val) + e (grp P₁) + e (grp P₂))
      have hinv : ∀ j, j ≤ p.d → ∃ P ps ρ grp e, StepInv j P ps ρ grp e := by
        intro j; induction j with
        | zero =>
            intro _; have hpow : (p.d - 0) * p.d ^ k = p.d ^ (k + 1) := by rw [Nat.sub_zero, Nat.pow_succ, Nat.mul_comm]
            have hnil : ps₀.filter isInt = [] := List.filter_eq_nil_iff.mpr fun Q hQ => by
              dsimp only [isInt]; simp only [decide_eq_true_eq, not_and]; intro hQl hQr
              have := Q.hle; cases hc : Q.color
              · have := (hmon₀ Q hQ).1 hc; omega
              · have := (hmon₀ Q hQ).2 hc; omega
            refine ⟨P₀, ps₀, ρ₀, (fun _ => 0), (fun _ => 0), hpow ▸ hP₀, htop₀, hdom₀, hmin₀,
              monotoneSeparated_to_globalMonotone ha₀ hmon₀, fun _ hQ => Or.inl hQ, fun Q hQ =>
              ⟨fun hc => Or.inl ((hmon₀ Q hQ).1 hc), fun hc => Or.inl ((hmon₀ Q hQ).2 hc)⟩, ?_⟩
            simp [hnil, grpLen]
        | succ j ihj =>
            intro hj1; obtain ⟨P, ps, ρ, grp, e, hP, htop, hdom, hmin, hglob, hfrom, hmoat, hgrp_le, he_zero,
              hgrp_e, hzero, hsep⟩ := ihj (Nat.le_of_succ_le hj1)
            let dw := p.d * p.w; have hps_len : ps.length ≤ p.w :=
              le_trans (container_size_le htop hdom hmin) (proverForcesWin_active hP hdom).2
            have hmin0 : p.n / (4 * p.w) ^ p.l0 ≤ minLen p k :=
              Nat.le_mul_of_pos_right _ (Nat.pow_pos (by have := p.hw; omega))
            have hbig1 : 4 * coverBoundAux p.w p.d p.l0 ≤ p.n / (4 * p.w) ^ p.l0 := le_trans (le_max_left _ _) p.hn_big
            have hbig2 : 2 * (4 * dw) + 10 ≤ p.n / (4 * p.w) ^ p.l0 :=
              le_trans (le_max_right _ _) (by rw [show 4 * dw = 4 * p.d * p.w by dsimp [dw]; ring]; exact p.hn_big)
            have hAk1_big : 4 * Ak1 ≤ minLen p k := by
              have hcm := coverBoundAux_mono p.w p.d (by have := p.hw; omega) hk1; dsimp [Ak1]; omega
            have hKd : 8 * dw + 10 ≤ minLen p k := by clear * - hmin0 hbig2; omega
            have h3d_le : p.d + 2 ≤ 3 * dw := by have := p.hw; have := p.hd; dsimp [dw]; nlinarith
            have hL : 4 * p.w * minLen p k ≤ b₀ - a₀ := by rw [← minLen_succ]; exact hlen
            have hmin_ge : minLen p k ≤ 4 * p.w * minLen p k := Nat.le_mul_of_pos_left _ (by have := p.hw; omega)
            have hL' : minLen p k ≤ b₀ - a₀ := le_trans hmin_ge hL
            have htmp : 2 * (p.d + 2) ≤ b₀ - a₀ := by clear * - h3d_le hKd hL'; omega
            have hlohi : a₀ + (p.d + 2) ≤ b₀ - (p.d + 2) := by clear * - ha₀ htmp; omega
            let lo := a₀ + (p.d + 2); let hi := b₀ - (p.d + 2)
            obtain ⟨gA, gB, hgap_eq⟩ : ∃ gA gB, findMaxGap ps lo hi = (gA, gB) :=
              ⟨(findMaxGap ps lo hi).1, (findMaxGap ps lo hi).2, rfl⟩
            have hspec := findMaxGap_spec ps hlohi (Nat.le_trans (Nat.sub_le _ _) hb₀) htop
            rw [hgap_eq] at hspec; dsimp only at hspec; obtain ⟨hg1, hg12, hg2, hg_unc, hg_scan⟩ := hspec
            have harea_le : areaInInterval ps lo hi ≤ ((ps.filter isInt).map pairLen).sum :=
              areaInInterval_le_sum ps (ps.filter isInt) (by clear * - hb₀ hi; dsimp [hi]; omega) fun Q hQ hr hl => by
                refine List.mem_filter.mpr ⟨hQ, decide_eq_true ⟨?_, ?_⟩⟩ <;> cases hc : Q.color
                · exact ((hmoat Q hQ).1 hc).elim (fun h => by dsimp [lo] at hr; omega) (·.1)
                · exact ((hmoat Q hQ).2 hc).elim (fun h => by dsimp [hi] at hl; omega) fun h => by
                    have := p.hd; dsimp [lo] at hr; omega
                · exact ((hmoat Q hQ).1 hc).elim (fun h => by dsimp [lo] at hr; omega) fun h => by
                    have := p.hd; dsimp [hi] at hl; omega
                · exact ((hmoat Q hQ).2 hc).elim (fun h => by dsimp [hi] at hl; omega) (·.2)
            have hps_sum : ((ps.filter isInt).map pairLen).sum ≤ Ak1 := by
              change ((ps.filter isInt).map pairLen).sum ≤ p.w * (Ak + 3 * p.d)
              exact ps_sum_le_coverBound (ps.filter isInt) grp e (le_trans (List.length_filter_le _ _) hps_len)
                (fun Q hQ => Nat.le_trans (hgrp_le Q hQ) (by omega)) hgrp_e
                (le_trans hzero (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (by omega))))
            have hscan' : (b₀ - a₀) - 2 * (p.d + 2) - Ak1 ≤ (gB - gA) * (p.w + 1) := by
              have hm : (gB - gA) * (ps.length + 1) ≤ (gB - gA) * (p.w + 1) :=
                Nat.mul_le_mul_left _ (Nat.succ_le_succ hps_len)
              dsimp [lo, hi] at hg_scan harea_le; clear * - ha₀ htmp hg_scan harea_le hps_sum hm; omega
            have hgap_ge : minLen p k + 6 * dw + 2 ≤ gB - gA := by
              rw [show 6 * dw = 6 * p.d * p.w by dsimp [dw]; ring]; exact moat_gap_ge p.hw p.hd hL hAk1_big
                (by rw [show 8 * p.d * p.w = 8 * dw by dsimp [dw]; ring]; exact hKd) hscan'
            obtain ⟨grp_m, e_m, hgm_a1, hgm_a2, hgm_b1, hgm_b2, hgm_le, hgm_len, htop_m, hmon_m, hdom_m, hmin_m,
              hfrom_m, hmoat_m, hgrp_m_le, he_m_zero, hgrp_m_e, hzero_m, hsep_m⟩ :=
              move_preserves_grp p.hw p.hd hj1 ha₀ hb₀ hg1 (by clear * - hgap_ge hKd; omega)
                hg2 htop hps_len hdom hmin
                (fun Q hQ => hg_unc (by clear * - hgap_ge; omega) Q hQ) hglob hmoat hgrp_le he_zero hgrp_e hzero hsep
            let ps_m := movePairs ps gA gB; let gA' := moveA ps gA; let gB' := moveB ps gB
            let subA := gA' + 3 * dw; let subB := gB' - 3 * dw; have hsub_len : minLen p k ≤ subB - subA := by
              dsimp [subA, subB, gA', gB']; clear * - hgap_ge hgm_len; omega
            have hsub_le : subA ≤ subB := by dsimp [subA, subB, gA', gB']; clear * - hgap_ge hgm_len hgm_le; omega
            have hga_lo : a₀ + (p.d + 2) ≤ subA := by dsimp [subA, lo] at hg1 hgm_a1 ⊢; clear * - hg1 hgm_a1; omega
            have hgb_hi : subB ≤ b₀ - (p.d + 2) := by dsimp [subB, hi] at hg2 hgm_b2 ⊢; clear * - hg2 hgm_b2; omega
            have hmon_sub : MonotoneSeparated ps_m subA subB := fun Q hQ =>
              ⟨fun hc => Nat.lt_of_lt_of_le ((hmon_m Q hQ).1 hc) (Nat.le_add_right _ _),
               fun hc => Nat.le_trans (Nat.sub_le _ _) ((hmon_m Q hQ).2 hc)⟩
            have hP_rw : R + (p.d - j) * p.d ^ k = (R + (p.d - (j + 1)) * p.d ^ k) + p.d ^ k := by
              rw [show p.d - j = (p.d - (j + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
            obtain ⟨P', ps', ρ', hP', htop', hdom', hmin', hglob', hfrom', hsum'⟩ :=
              advStepLevel p k (Nat.le_of_succ_le hk1) (R + (p.d - (j + 1)) * p.d ^ k) subA subB
                ps_m ρ P hsub_le (by clear * - hgb_hi hb₀; omega) hsub_len (hP_rw ▸ hP) htop_m hmon_sub hdom_m hmin_m
            have hps'_len : ps'.length ≤ p.w :=
              le_trans (container_size_le htop' hdom' hmin') (proverForcesWin_active hP' hdom').2
            let grp' : BracketPair p.n → Nat := fun Q =>
              if decide (Q ∈ ps_m) then grp_m Q else if decide (subA ≤ Q.l.val ∧ Q.r.val < subB) then j + 1 else 0
            have hsub_in_int : ∀ Q : BracketPair p.n, subA ≤ Q.l.val ∧ Q.r.val < subB → a₀ ≤ Q.l.val ∧ Q.r.val < b₀ :=
              fun Q hQ => by clear * - hga_lo hgb_hi hQ; omega
            have hfrom_all : ∀ Q ∈ ps', Q ∈ ps₀ ∨ (a₀ ≤ Q.l.val ∧ Q.r.val < b₀) ∨
                (Q.isTrivial = true ∧ ((Q.l.val < a₀ ∧ Q.color = .red) ∨ (b₀ ≤ Q.l.val ∧ Q.color = .blue))) := by
              intro Q hQ; rcases hfrom' Q hQ with hm | hin | ⟨htr, hside⟩
              · rcases hfrom_m Q hm with hp | hi
                · exact hfrom Q hp
                · exact Or.inr (Or.inl hi)
              · exact Or.inr (Or.inl (hsub_in_int Q hin))
              · have hQr : Q.r.val = Q.l.val := (congrArg Fin.val (of_decide_eq_true htr)).symm
                rcases hside with ⟨hlt, hc⟩ | ⟨hge, hc⟩
                · by_cases haQ : Q.l.val < a₀ <;>
                    [exact Or.inr (Or.inr ⟨htr, Or.inl ⟨haQ, hc⟩⟩); exact Or.inr (Or.inl ⟨by omega, by omega⟩)]
                · by_cases hbQ : b₀ ≤ Q.l.val <;>
                    [exact Or.inr (Or.inr ⟨htr, Or.inr ⟨hbQ, hc⟩⟩); exact Or.inr (Or.inl ⟨by omega, by omega⟩)]
            have hmoat_all : ∀ Q ∈ ps',
                (Q.color = .red → Q.r.val < a₀ ∨ (a₀ ≤ Q.l.val ∧ Q.r.val + (p.d - (j + 1)) + 2 ≤ b₀)) ∧
                (Q.color = .blue → b₀ ≤ Q.l.val ∨ (a₀ + (p.d - (j + 1)) + 2 ≤ Q.l.val ∧ Q.r.val < b₀)) := by
              intro Q hQ; rcases hfrom' Q hQ with hm | hin | ⟨htr, hside⟩
              · exact hmoat_m Q hm
              · clear * - hin hga_lo hgb_hi
                exact ⟨fun _ => Or.inr ⟨by omega, by omega⟩, fun _ => Or.inr ⟨by omega, by omega⟩⟩
              · have hQr : Q.r.val = Q.l.val := (congrArg Fin.val (of_decide_eq_true htr)).symm
                rcases hside with ⟨hlt, hc⟩ | ⟨hge, hc⟩
                · refine ⟨fun _ => ?_, (fun hb => by rw [hc] at hb; cases hb)⟩
                  by_cases haQ : Q.l.val < a₀ <;> [exact Or.inl (by omega); exact Or.inr ⟨by omega, by omega⟩]
                · refine ⟨(fun hr => by rw [hc] at hr; cases hr), fun _ => ?_⟩
                  by_cases hbQ : b₀ ≤ Q.l.val <;> [exact Or.inl hbQ; exact Or.inr ⟨by omega, by omega⟩]
            have hgrp'_le : ∀ Q ∈ ps'.filter isInt, grp' Q ≤ j + 1 := fun Q hQ => by
              dsimp only [grp']; split_ifs with hm _
              · exact Nat.le_trans (hgrp_m_le Q (List.mem_filter.mpr
                  ⟨of_decide_eq_true hm, (List.mem_filter.mp hQ).2⟩)) (by omega)
              · exact le_rfl
              · exact Nat.zero_le _
            have hgrp'_e : ∀ g, 1 ≤ g → g ≤ p.d → grpLen (ps'.filter isInt) grp' g ≤ Ak + e_m g := by
              intro g hg1 hg2; by_cases hgj : g ≤ j
              · have hle := list_nodup_map_sum_le pairLen ((ps'.filter isInt).filter fun Q => decide (grp' Q == g))
                    ((ps_m.filter isInt).filter fun Q => decide (grp_m Q == g))
                    ((topLevelPairs_nodup htop').sublist (List.filter_sublist.trans List.filter_sublist)) fun Q hQ => by
                  obtain ⟨hQi, hQg⟩ := List.mem_filter.mp hQ; have hQg' := eq_of_beq (of_decide_eq_true hQg)
                  have hQm : Q ∈ ps_m := by
                    by_contra hn; dsimp [grp'] at hQg'; simp [hn] at hQg'; split_ifs at hQg' <;> omega
                  have hmg : grp_m Q = g := by dsimp [grp'] at hQg'; simpa [hQm] using hQg'
                  exact List.mem_filter.mpr
                    ⟨List.mem_filter.mpr ⟨hQm, (List.mem_filter.mp hQi).2⟩, decide_eq_true (beq_iff_eq.mpr hmg)⟩
                exact le_trans hle (hgrp_m_e g hg1 hg2)
              · by_cases hgj1 : g = j + 1
                · subst hgj1
                  have hle := list_nodup_map_sum_le pairLen
                      ((ps'.filter isInt).filter fun Q => decide (grp' Q == j + 1))
                      (ps'.filter fun Q => decide (subA ≤ Q.l.val ∧ Q.r.val < subB ∧ Q ∉ ps_m))
                      ((topLevelPairs_nodup htop').sublist (List.filter_sublist.trans List.filter_sublist))
                      fun Q hQ => by
                    obtain ⟨hQi, hQg⟩ := List.mem_filter.mp hQ; have hQg' := eq_of_beq (of_decide_eq_true hQg)
                    have hnotm : Q ∉ ps_m := fun hm => by
                      have hgl := hgrp_m_le Q (List.mem_filter.mpr ⟨hm, (List.mem_filter.mp hQi).2⟩)
                      dsimp [grp'] at hQg'; simp [hm] at hQg'; omega
                    have hsub : subA ≤ Q.l.val ∧ Q.r.val < subB := by
                      by_contra hn; dsimp [grp'] at hQg'; simp [hnotm, hn] at hQg'
                    exact List.mem_filter.mpr ⟨(List.mem_filter.mp hQi).1, decide_eq_true ⟨hsub.1, hsub.2, hnotm⟩⟩
                  exact le_trans hle (le_trans hsum' (Nat.le_add_right _ _))
                · have hnil : (ps'.filter isInt).filter (fun Q => decide (grp' Q == g)) = [] :=
                    List.filter_eq_nil_iff.mpr fun Q hQ => by have := hgrp'_le Q hQ; simp; omega
                  dsimp [grpLen]; rw [hnil]; simp
            have hzero' : grpLen (ps'.filter isInt) grp' 0 +
                ((List.range (p.d + 1)).map e_m).sum ≤ 3 * (j + 1) * p.w := by
              let zList := (ps'.filter isInt).filter fun Q => decide (grp' Q == 0)
              have hsp := filter_map_sum_split pairLen (fun Q => decide (Q ∈ ps_m)) zList
              have hz_old : ((zList.filter fun Q => decide (Q ∈ ps_m)).map pairLen).sum ≤
                  grpLen (ps_m.filter isInt) grp_m 0 :=
                list_nodup_map_sum_le pairLen _ _
                  ((topLevelPairs_nodup htop').sublist
                    ((List.filter_sublist.trans List.filter_sublist).trans List.filter_sublist))
                  fun Q hQ => by
                  obtain ⟨hzQ, hmQ⟩ := List.mem_filter.mp hQ; obtain ⟨hQi, hQg⟩ := List.mem_filter.mp hzQ
                  have hQm := of_decide_eq_true hmQ; have hQg' := eq_of_beq (of_decide_eq_true hQg)
                  have hmg : grp_m Q = 0 := by dsimp [grp'] at hQg'; simpa [hQm] using hQg'
                  exact List.mem_filter.mpr
                    ⟨List.mem_filter.mpr ⟨hQm, (List.mem_filter.mp hQi).2⟩, decide_eq_true (beq_iff_eq.mpr hmg)⟩
              have hz_new : ((zList.filter fun Q => !decide (Q ∈ ps_m)).map pairLen).sum ≤ p.w := by
                let zN := zList.filter fun Q => !decide (Q ∈ ps_m)
                have h1 : (zN.map pairLen).sum ≤ (zN.map fun _ => 1).sum :=
                  list_map_sum_le pairLen _ zN fun Q hQ => by
                    obtain ⟨hzQ, hnmQ⟩ := List.mem_filter.mp hQ; obtain ⟨hQi, hQg⟩ := List.mem_filter.mp hzQ
                    have hnotm : Q ∉ ps_m := fun hm => by simp [hm] at hnmQ
                    have hQg' := eq_of_beq (of_decide_eq_true hQg)
                    have hnsub : ¬(subA ≤ Q.l.val ∧ Q.r.val < subB) := by
                      intro hsub; dsimp [grp'] at hQg'; simp [hnotm, hsub] at hQg'
                    rcases hfrom' Q (List.mem_filter.mp hQi).1 with hm | hsub | ⟨htr, _⟩
                    · exact absurd hm hnotm
                    · exact absurd hsub hnsub
                    · have hQr : Q.r.val = Q.l.val := (congrArg Fin.val (of_decide_eq_true htr)).symm
                      dsimp [pairLen]; omega
                have hlen_zN : zN.length ≤ ps'.length :=
                  le_trans (List.length_filter_le _ _)
                    (le_trans (List.length_filter_le _ _) (List.length_filter_le _ _))
                have hs_one : (zN.map fun _ => 1).sum = zN.length := by simp [List.sum_replicate]
                exact le_trans h1 (by rw [hs_one]; exact le_trans hlen_zN hps'_len)
              have hzero_eq : grpLen (ps'.filter isInt) grp' 0 =
                  ((zList.filter fun Q => decide (Q ∈ ps_m)).map pairLen).sum +
                  ((zList.filter fun Q => !decide (Q ∈ ps_m)).map pairLen).sum := hsp.symm
              have hmul_j1 : 3 * j * p.w + 2 * p.w + p.w = 3 * (j + 1) * p.w := by ring
              have hzero_m' : grpLen (ps_m.filter isInt) grp_m 0 +
                  ((List.range (p.d + 1)).map e_m).sum ≤ 3 * j * p.w + 2 * p.w := hzero_m
              clear * - hzero_eq hz_old hz_new hzero_m' hmul_j1; omega
            have hsep' : ∀ P₁ P₂, P₁ ∈ ps'.filter isInt → P₂ ∈ ps'.filter isInt →
                1 ≤ grp' P₁ → 1 ≤ grp' P₂ → grp' P₁ ≠ grp' P₂ → P₁.r.val < P₂.l.val →
                3 * p.d * p.w ≤ (P₂.l.val - P₁.r.val) + e_m (grp' P₁) + e_m (grp' P₂) := by
              intro P₁ P₂ hP₁ hP₂ hg1 hg2 hne hlt; have hcl : ∀ Q, Q ∈ ps'.filter isInt → 1 ≤ grp' Q →
                  (Q ∈ ps_m ∧ grp' Q = grp_m Q ∧ (Q.r.val < gA' ∨ gB' ≤ Q.l.val)) ∨
                  (Q ∉ ps_m ∧ grp' Q = j + 1 ∧ subA ≤ Q.l.val ∧ Q.r.val < subB) := fun Q hQi hgQ => by
                by_cases hQm : Q ∈ ps_m
                · left; refine ⟨hQm, by dsimp [grp']; simp [hQm], ?_⟩
                  have := Q.hle; cases hc : Q.color
                  · left; exact (hmon_m Q hQm).1 hc
                  · right; exact (hmon_m Q hQm).2 hc
                · right; have hsub : subA ≤ Q.l.val ∧ Q.r.val < subB := by
                    by_contra hn; dsimp [grp'] at hgQ; simp [hQm, hn] at hgQ
                  exact ⟨hQm, by dsimp [grp']; simp [hQm, hsub], hsub.1, hsub.2⟩
              rcases hcl P₁ hP₁ hg1 with ⟨hm1, e1, hs1⟩ | ⟨hn1, e1, h1a, h1b⟩ <;>
                rcases hcl P₂ hP₂ hg2 with ⟨hm2, e2, hs2⟩ | ⟨hn2, e2, h2a, h2b⟩
              · rw [e1, e2] at hne ⊢
                exact hsep_m P₁ P₂ (List.mem_filter.mpr ⟨hm1, (List.mem_filter.mp hP₁).2⟩)
                  (List.mem_filter.mpr ⟨hm2, (List.mem_filter.mp hP₂).2⟩)
                  (by rw [← e1]; exact hg1) (by rw [← e2]; exact hg2) hne hlt
              · have hP1le := P₁.hle; have hP2le := P₂.hle; have h3rw : 3 * p.d * p.w = 3 * dw := by dsimp [dw]; ring
                rcases hs1 with h1l | h1r <;> dsimp [subA, subB] at h2a h2b
                · clear * - h1l h2a h2b hlt h3rw hP1le hP2le; omega
                · clear * - h1r h2a h2b hlt h3rw hP1le hP2le; omega
              · have hP1le := P₁.hle; have hP2le := P₂.hle; have h3rw : 3 * p.d * p.w = 3 * dw := by dsimp [dw]; ring
                rcases hs2 with h2l | h2r <;> dsimp [subA, subB] at h1a h1b
                · clear * - h2l h1a h1b hlt h3rw hP1le hP2le; omega
                · clear * - h2r h1a h1b hlt h3rw hP1le hP2le; omega
              · rw [e1, e2] at hne; exact absurd rfl hne
            exact ⟨P', ps', ρ', grp', e_m, hP', htop', hdom', hmin', hglob', hfrom_all, hmoat_all,
              hgrp'_le, fun g hg => he_m_zero g (by omega), hgrp'_e, hzero', hsep'⟩
      obtain ⟨P_d, ps_d, ρ_d, grp_d, e_d, hPd, htopd, hdomd, hmind, hglobd, hfromd,
        _, hgrpd_le, _, hgrpd_e, hzerod, _⟩ := hinv p.d le_rfl
      have hPd0 : ProverForcesWin p.n p.w R P_d ρ_d := by simpa using hPd
      have hpsd_len : ps_d.length ≤ p.w :=
        le_trans (container_size_le htopd hdomd hmind) (proverForcesWin_active hPd0 hdomd).2
      have hsum_int : ((ps_d.filter isInt).map pairLen).sum ≤ Ak1 := by
        change ((ps_d.filter isInt).map pairLen).sum ≤ p.w * (Ak + 3 * p.d)
        exact ps_sum_le_coverBound (ps_d.filter isInt) grp_d e_d
          (le_trans (List.length_filter_le _ _) hpsd_len) hgrpd_le hgrpd_e hzerod
      have hsum_flt : ((ps_d.filter fun Q => decide (a₀ ≤ Q.l.val ∧ Q.r.val < b₀ ∧ Q ∉ ps₀)).map pairLen).sum ≤
          ((ps_d.filter isInt).map pairLen).sum :=
        list_nodup_map_sum_le pairLen _ _ ((topLevelPairs_nodup htopd).sublist List.filter_sublist) fun Q hQ => by
          obtain ⟨hQp, hb⟩ := List.mem_filter.mp hQ; have hq := of_decide_eq_true hb
          exact List.mem_filter.mpr ⟨hQp, decide_eq_true ⟨hq.1, hq.2.1⟩⟩
      exact ⟨P_d, ps_d, ρ_d, hPd0, htopd, hdomd, hmind, hglobd, hfromd, le_trans hsum_flt hsum_int⟩

/-- `[GMRS25 Buffer Lower Bound]` At every level `ℓ ≤ p.l0`, buffer `cBuf p ℓ ≥ 3 * p.d * p.w`. -/
theorem cBuf_ge_three_dw (p : AdversaryParams) {ℓ : Nat} (_hℓ : ℓ ≤ p.l0) : 3 * p.d * p.w ≤ cBuf p ℓ := by
  have := p.hl0_dw; have h34 : 3 * p.d * p.w + p.d * p.w = 4 * p.d * p.w := by ring
  dsimp only [cBuf]; omega
private theorem closedConfig_empty (n : Nat) : ClosedConfig (emptyPartial n) := by
  refine ⟨?_, fun _ _ h => by cases h⟩; cases n <;> simp [falsifiesBracketAxiom, emptyPartial]

/-- `[GMRS25 Theorem 4]` No `BracketProver` forces a win on `brCNF p.n` in `p.d ^ p.l0` rounds
with memory `p.w`, and every `π : DAGResProof (brCNF p.n)` of width `4 * π.width + 4 ≤ p.w`
requires depth `p.d ^ p.l0 < 5 * π.depth`. -/
theorem brCNF_depth_lower_bound (p : AdversaryParams) :
    (∀ P : BracketProver p.n, ¬ ProverForcesWin p.n p.w (p.d ^ p.l0) P (emptyPartial p.n)) ∧
    ∀ π : DAGResProof (brCNF p.n), 4 * π.width + 4 ≤ p.w → p.d ^ p.l0 < 5 * π.depth := by
  have _ : HasStrongBuffer ([] : List (BracketPair p.n)) (cBuf p p.l0) 0 p.n := hasStrongBuffer_empty
  have hdom0 : Dominates ([] : List (BracketPair p.n)) (emptyPartial p.n) :=
    ⟨(fun _ hi => by cases hi), emptyPartial p.n, closedConfig_empty p.n, (fun _ h => by cases h), fun _ _ h => h⟩
  have hmin0 : MinimalFor ([] : List (BracketPair p.n)) (emptyPartial p.n) := fun _ h => by cases h
  have hpart1 : ∀ P : BracketProver p.n, ¬ ProverForcesWin p.n p.w (p.d ^ p.l0) P (emptyPartial p.n) := by
    intro P hP; obtain ⟨P', ps', ρ', hP', _, hdom', _, _, _, _⟩ := advStepLevel p p.l0 le_rfl 0 0 p.n []
      (emptyPartial p.n) P (Nat.zero_le _) le_rfl (by simpa using minLen_l0 p)
      (by simpa [Nat.zero_add] using hP) List.Pairwise.nil (fun _ h => by cases h) hdom0 hmin0
    exact Nat.lt_irrefl 0 (proverForcesWin_active hP' hdom').1
  refine ⟨hpart1, fun π hw => by_contra fun hle => ?_⟩; obtain ⟨P, hP⟩ := dagResProof_proverForcesWin π
  exact hpart1 P (proverForcesWin_mono (Nat.not_lt.mp hle) (proverForcesWin_mono_mem hw hP))

/-- Explicit non-vacuous finite witness of `AdversaryParams` (`w = 8`, `d = 100`, `l0 = 4`,
`n = 11042763571200`), establishing `10^8 < 5 * π.depth` for every width-`1` DAG-Resolution
refutation of `brCNF 11042763571200` (`[GMRS25-E2]`). -/
def gmrs25E2Params : AdversaryParams :=
  { w := 8, d := 100, l0 := 4, n := 11042763571200, hw := by decide, hd := by decide,
    hl0 := by decide, hl0_dw := by decide, hn_big := by decide }

end PNP.BracketGameLowerBoundCore

