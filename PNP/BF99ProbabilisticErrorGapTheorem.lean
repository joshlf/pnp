/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BF99OneSidedTwoSidedCore
import PNP.BF99BPPInPRPSeparationCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Buhrman–Fortnow (1999) Relativized Oracle Separations & Promise-vs-Language Gap

This module formalizes the relativized oracle separation half of Harry Buhrman & Lance Fortnow,
*"One-Sided Versus Two-Sided Error in Probabilistic Computation"*, *STACS 1999*, LNCS 1563,
pp. 100–109 (`doi:10.1007/3-540-49116-3_9`), together with the sharp contrast between
promise-problem `PromiseRP` oracles (from `PNP.BF99BPPInPRPSeparationCore`) and total-language
`RP` oracles.

## Main Results

1. **Unconditional single-slice query-complexity barriers (for arbitrary `ProbOracleMachine`s):**
   - `bf99_slice_foil_rp`: for any machine `M` with `M.timeBound n ≤ 2 ^ (n - 2)`, there is a
     valid density slice `R` on `{0,1}^n` (`≤ 1/4` or `≥ 3/4` ones) defeating `DecidesRP M`.
   - `bf99_slice_foil_corp`: symmetric single-slice barrier defeating `DecidesCoRP M`.
   - `bf99_slice_foil_p_rp`: for any deterministic oracle machine `D` and `RP` oracle machine `M`
     with `D.timeBound n * max 1 (M.timeBound (D.timeBound n)) ≤ 2 ^ (n - 2)`, there is a valid
     density slice `R` defeating `D^{L(M)}` against the unary density language on `1^n`.
2. **Full single-oracle diagonalizations over any countable `UniformOracleModel`:**
   - `bf99_oracle_bpp_not_in_rp_cup_corp`: `∃ A L, BPP^A(L) ∧ ¬ RP^A(L) ∧ ¬ coRP^A(L)`.
   - `bf99_oracle_bpp_not_in_p_rp`: `∃ B L, BPP^B(L) ∧ ¬ P^{RP^B}(L)`.
3. **Zero-hypothesis concrete instantiation & Promise-vs-Language dichotomy:**
   - `concreteOracleModel : UniformOracleModel`: an explicit countable algebra of clocked oracle
     machines (`ConcreteOracleProg`) closed under complement, Sipser–Lautemann uncovered-point
     promise verifiers, shift-sampler `coRP` composition, and auxiliary-oracle querying.
   - `bf99_concrete_oracle_bpp_not_in_rp_cup_corp` and `bf99_concrete_oracle_bpp_not_in_p_rp`.
   - `bf99_promise_vs_language_rp_gap`: exhibits a single oracle `B` where simultaneously
     `BPP^B ⊆ RP^{PromiseRP^B}` holds unconditionally, `BPP^B ⊄ P^{RP^B}` (hence
     `BPP^B ⊄ RP^B ∪ coRP^B`, `BPP^B ≠ ZPP^B`, `BPP^B ≠ P^B`), and both
     `PromiseRP^B ⊄ P^B` and `PromiseRP^B ⊄ coRP^B` fail in `concreteOracleModel`.

## Scope Note

All diagonalizations target the concrete clocked adaptive query-tree model (`ProbOracleMachine`)
with explicit countable enumerations (`UniformOracleModel` / `concreteOracleModel`). The stronger
self-referential oracle `∃ B, P^B = RP^B ∧ BPP^B ≠ P^B` (which requires encoding `RP^B` queries
self-referentially into `B` alongside sparse density slices) is not claimed here; instead we prove
the strictly query-clean separation `∃ B, BPP^B ⊄ P^{RP^B}` together with the exact promise-vs-language
gap separating `BPP^B ⊆ RP^{PromiseRP^B}` from `BPP^B ⊄ P^{RP^B}`.
-/

namespace PNP.BF99ProbabilisticErrorGapTheorem

open PNP.BF99OneSidedTwoSidedCore
open PNP.BF99BPPInPRPSeparationCore

/-! ## Section 1: Unary Density Slices & the `densityBPP` Machine -/

/-- A Boolean truth-table slice on length-`n` words, indexed by `Fin (2 ^ n)`. -/
abbrev Slice (n : Nat) := Fin (2 ^ n) → Bool

/-- Number of `true` entries in a length-`n` oracle slice `R`. -/
def sliceCount {n : Nat} (R : Slice n) : Nat :=
  (Finset.univ.filter fun u : Fin (2 ^ n) => R u = true).card

/-- A length-`n` slice `R` obeys the `(1/4, 3/4)` density promise if its number of `true` entries
is either at most `2 ^ (n - 2)` or at least `3 * 2 ^ (n - 2)`. -/
def ValidSlice (n : Nat) (R : Slice n) : Prop :=
  sliceCount R ≤ 2 ^ (n - 2) ∨ 3 * 2 ^ (n - 2) ≤ sliceCount R

/-- Extract the length-`n` truth-table slice of oracle `A`. -/
def sliceOf (A : Oracle) (n : Nat) : Slice n :=
  fun u => A (bitsOfFin n u)

/-- Replace oracle `A` on all words of length `n` with slice `R`, leaving all other lengths
unchanged. -/
def patchOracle (A : Oracle) (n : Nat) (R : Slice n) : Oracle :=
  fun w =>
    if h : w.length = n then R ((finOfBits w).cast (by rw [h]))
    else A w

/-- Unary input word `1^n` of length `n`. -/
def unaryWord (n : Nat) : Word := List.replicate n true

/-- Length of `unaryWord n` is `n`. -/
@[simp] theorem unaryWord_length (n : Nat) : (unaryWord n).length = n :=
  List.length_replicate

/-- Extracting the length-`n` slice of `patchOracle A n R` recovers `R`. -/
theorem sliceOf_patchOracle (A : Oracle) (n : Nat) (R : Slice n) :
    sliceOf (patchOracle A n R) n = R := by
  funext u
  simp only [sliceOf, patchOracle, bitsOfFin_length, ↓reduceDIte]
  congr 1
  ext
  simp [finOfBits]

/-- `patchOracle A n R` agrees with `A` on every word whose length differs from `n`. -/
theorem patchOracle_of_ne (A : Oracle) (n : Nat) (R : Slice n) {w : Word} (h : w.length ≠ n) :
    patchOracle A n R w = A w := by
  simp [patchOracle, h]

/-- `patchOracle A n R` evaluates `R` on every word of length `n`. -/
theorem patchOracle_len_eq (A : Oracle) (n : Nat) (R : Slice n) {w : Word} (h : w.length = n) :
    patchOracle A n R w = R ((finOfBits w).cast (by rw [h])) := by
  simp [patchOracle, h]

/-- Unary density language `L(A)`: accepts `1^n` (`n ≥ 2`) iff at least `3/4` of length-`n` words
are in `A`. -/
def densityLang (A : Oracle) : Language :=
  fun x =>
    decide (2 ≤ x.length ∧ x = unaryWord x.length ∧
      3 * 2 ^ (x.length - 2) ≤ sliceCount (sliceOf A x.length))

/-- If `n ≥ 2` and `sliceCount R ≥ 3 * 2 ^ (n - 2)`, then `densityLang (patchOracle A n R)`
accepts `unaryWord n`. -/
theorem densityLang_patchOracle_true (A : Oracle) {n : Nat} (hn : 2 ≤ n) {R : Slice n}
    (hge : 3 * 2 ^ (n - 2) ≤ sliceCount R) :
    densityLang (patchOracle A n R) (unaryWord n) = true := by
  simp only [densityLang, decide_eq_true_eq]
  rw [unaryWord_length]
  refine ⟨hn, rfl, ?_⟩
  simpa [sliceOf_patchOracle] using hge

/-- If `n ≥ 2` and `sliceCount R ≤ 2 ^ (n - 2)`, then `densityLang (patchOracle A n R)`
rejects `unaryWord n`. -/
theorem densityLang_patchOracle_false (A : Oracle) {n : Nat} (_hn : 2 ≤ n) {R : Slice n}
    (hle : sliceCount R ≤ 2 ^ (n - 2)) :
    densityLang (patchOracle A n R) (unaryWord n) = false := by
  simp only [densityLang, decide_eq_false_iff_not]
  rw [unaryWord_length]
  rintro ⟨_, _, hge⟩
  rw [sliceOf_patchOracle] at hge
  have hpos : 0 < 2 ^ (n - 2) := Nat.two_pow_pos _
  omega

/-- Single-query randomized machine deciding `densityLang A` whenever `A` satisfies the
`(1/4, 3/4)` density promise at every length `n ≥ 2`. -/
def densityBPP : ProbOracleMachine where
  polyCoeff := 1
  polyExp := 1
  coinBound := fun n => n
  coinBound_le := fun n => by simp [polyBound]
  tree := fun x r =>
    if 2 ≤ x.length ∧ x = unaryWord x.length then
      QueryTree.query (bitsOfFin x.length r) (QueryTree.ret false) (QueryTree.ret true)
    else QueryTree.ret false
  depth_le := fun x r => by
    split_ifs <;> simp [QueryTree.depth, polyBound]
  qlen_le := fun x r => by
    split_ifs <;> simp [QueryTree.maxQueryLen, polyBound, bitsOfFin_length]

/-- On `unaryWord n` (`n ≥ 2`), `densityBPP` accepts with exact probability
`sliceCount (sliceOf A n) / 2 ^ n`. -/
theorem accProb_densityBPP_unary (A : Oracle) {n : Nat} (hn : 2 ≤ n) :
    accProb densityBPP A (unaryWord n) = (sliceCount (sliceOf A n) : ℚ) / (2 ^ n : ℚ) := by
  unfold accProb accCount sliceCount
  simp only [densityBPP, evalRun, unaryWord_length, hn, true_and, ↓reduceIte, QueryTree.eval,
    sliceOf]
  have hcard :
      (Finset.univ.filter fun r : Fin (2 ^ (unaryWord n).length) =>
        (if A (bitsOfFin (unaryWord n).length r) = true then true else false) = true).card =
      (Finset.univ.filter fun u : Fin (2 ^ n) => A (bitsOfFin n u) = true).card := by
    refine Finset.card_bij (fun r _ => r.cast (by simp)) ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_filter] at hr ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 := hr.2
      have hbits : bitsOfFin (unaryWord n).length r = bitsOfFin n (r.cast (by simp)) := by
        apply List.ext_getElem
        · simp [bitsOfFin_length]
        · intro i h1 h2
          simp [bitsOfFin]
      rw [hbits] at h1
      cases hA : A (bitsOfFin n (r.cast (by simp))) <;> simp [hA] at h1 ⊢
    · intro r₁ _ r₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro u hu
      refine ⟨u.cast (by simp), ?_, by ext; rfl⟩
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hbits : bitsOfFin (unaryWord n).length (u.cast (by simp)) = bitsOfFin n u := by
        apply List.ext_getElem
        · simp [bitsOfFin_length]
        · intro i h1 h2
          simp [bitsOfFin]
      rw [hbits, hu.2]
      rfl
  exact congrArg (fun c : Nat => (c : ℚ) / (2 ^ n : ℚ)) hcard

/-- Whenever every length `n ≥ 2` slice of `A` obeys `ValidSlice`, `densityBPP` decides
`densityLang A` with `BPP` two-sided error `(≤ 1/4 < 1/3)` and `(≥ 3/4 > 2/3)`. -/
theorem densityBPP_decidesBPP {A : Oracle} (hval : ∀ n, 2 ≤ n → ValidSlice n (sliceOf A n)) :
    DecidesBPP densityBPP A (densityLang A) := by
  intro x
  by_cases hx : 2 ≤ x.length ∧ x = unaryWord x.length
  · rcases hx with ⟨hn, hxeq⟩
    have hacc : accProb densityBPP A x =
        (sliceCount (sliceOf A x.length) : ℚ) / (2 ^ x.length : ℚ) := by
      conv_lhs => rw [hxeq]
      exact accProb_densityBPP_unary A hn
    have hpow : (2 ^ x.length : ℚ) = 4 * (2 ^ (x.length - 2) : ℚ) := by
      have hsub : x.length = (x.length - 2) + 2 := by omega
      conv_lhs => rw [hsub, pow_add]
      ring
    have hpos : (0 : ℚ) < (2 ^ (x.length - 2) : ℚ) := by positivity
    rcases hval x.length hn with hlo | hhi
    · have hfalse : densityLang A x = false := by
        simp only [densityLang, decide_eq_false_iff_not]
        rintro ⟨_, _, hge⟩
        have hposN : 0 < 2 ^ (x.length - 2) := Nat.two_pow_pos _
        omega
      constructor
      · intro ht; rw [hfalse] at ht; exact Bool.noConfusion ht
      · intro _
        rw [hacc, hpow]
        have hloQ : (sliceCount (sliceOf A x.length) : ℚ) ≤ (2 ^ (x.length - 2) : ℚ) := by
          exact_mod_cast hlo
        have h14 : (sliceCount (sliceOf A x.length) : ℚ) / (4 * (2 ^ (x.length - 2) : ℚ)) ≤
            1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        linarith
    · have htrue : densityLang A x = true := by
        simp only [densityLang, decide_eq_true_eq]
        exact ⟨hn, hxeq, hhi⟩
      constructor
      · intro _
        rw [hacc, hpow]
        have hhiQ : 3 * (2 ^ (x.length - 2) : ℚ) ≤ (sliceCount (sliceOf A x.length) : ℚ) := by
          exact_mod_cast hhi
        have h34 : (3 / 4 : ℚ) ≤
            (sliceCount (sliceOf A x.length) : ℚ) / (4 * (2 ^ (x.length - 2) : ℚ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        linarith
      · intro hf; rw [htrue] at hf; exact Bool.noConfusion hf
  · have hfalse : densityLang A x = false := by
      simp only [densityLang, decide_eq_false_iff_not]
      rintro ⟨h1, h2, _⟩
      exact hx ⟨h1, h2⟩
    have hzero : accProb densityBPP A x = 0 := by
      rw [accProb_eq_zero_iff]
      intro r
      simp only [evalRun, densityBPP, hx, ↓reduceIte, QueryTree.eval]
    constructor
    · intro ht; rw [hfalse] at ht; exact Bool.noConfusion ht
    · intro _; rw [hzero]; norm_num

/-! ## Section 2: Partial Restrictions & Unconditional Single-Slice Query Barriers -/

/-- A partial restriction fixing a subset of entries on the length-`n` slice `{0,1}^n`. -/
abbrev SliceRestr (n : Nat) := Fin (2 ^ n) → Option Bool

/-- The empty restriction on `{0,1}^n` fixing zero coordinates. -/
def emptyRestr (n : Nat) : SliceRestr n := fun _ => none

/-- Number of coordinates fixed by partial restriction `ρ`. -/
def restrSize {n : Nat} (ρ : SliceRestr n) : Nat :=
  (Finset.univ.filter fun u : Fin (2 ^ n) => (ρ u).isSome = true).card

/-- Slice `R` extends partial restriction `ρ` if `R` agrees with every coordinate fixed by `ρ`. -/
def Extends {n : Nat} (ρ : SliceRestr n) (R : Slice n) : Prop :=
  ∀ u b, ρ u = some b → R u = b

/-- Complete partial restriction `ρ` to a total slice by assigning `defaultBit` to every unfixed
coordinate. -/
def fillRestr {n : Nat} (ρ : SliceRestr n) (defaultBit : Bool) : Slice n :=
  fun u => (ρ u).getD defaultBit

/-- Set coordinate `u` of partial restriction `ρ` to `some b`. -/
def setBit {n : Nat} (ρ : SliceRestr n) (u : Fin (2 ^ n)) (b : Bool) : SliceRestr n :=
  fun v => if v = u then some b else ρ v

/-- Freeze all length-`n` queries appearing in trace `ws` to match slice `R`. -/
def freezeTrace {n : Nat} (ρ : SliceRestr n) (R : Slice n) : List Word → SliceRestr n
  | [] => ρ
  | w :: ws =>
      if h : w.length = n then
        let idx : Fin (2 ^ n) := (finOfBits w).cast (by rw [h])
        setBit (freezeTrace ρ R ws) idx (R idx)
      else freezeTrace ρ R ws

/-- `emptyRestr n` has size `0`. -/
@[simp] theorem restrSize_emptyRestr (n : Nat) : restrSize (emptyRestr n) = 0 := by
  simp [restrSize, emptyRestr]

/-- Every slice extends `emptyRestr n`. -/
theorem extends_emptyRestr {n : Nat} (R : Slice n) : Extends (emptyRestr n) R := by
  intro _ _ h; simp [emptyRestr] at h

/-- `fillRestr ρ defaultBit` always extends `ρ`. -/
theorem extends_fillRestr {n : Nat} (ρ : SliceRestr n) (b : Bool) : Extends ρ (fillRestr ρ b) := by
  intro u c hc
  simp [fillRestr, hc]

/-- Filling unfixed coordinates with `false` yields at most `restrSize ρ` `true` entries. -/
theorem sliceCount_fillRestr_false_le {n : Nat} (ρ : SliceRestr n) :
    sliceCount (fillRestr ρ false) ≤ restrSize ρ := by
  unfold sliceCount restrSize
  refine Finset.card_le_card ?_
  intro u hu
  rw [Finset.mem_filter] at hu ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  have hget := hu.2
  dsimp only [fillRestr] at hget
  cases h : ρ u with
  | none => rw [h] at hget; simp at hget
  | some _ => simp

/-- Filling unfixed coordinates with `true` yields at least `2 ^ n - restrSize ρ` `true` entries. -/
theorem sliceCount_fillRestr_true_ge {n : Nat} (ρ : SliceRestr n) :
    2 ^ n - restrSize ρ ≤ sliceCount (fillRestr ρ true) := by
  have hpart :
      (Finset.univ.filter fun u : Fin (2 ^ n) => (ρ u).isSome = true).card +
      (Finset.univ.filter fun u : Fin (2 ^ n) => ¬ ((ρ u).isSome = true)).card = 2 ^ n := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 ^ n)))) (p := fun u => (ρ u).isSome = true)
    simpa [Fintype.card_fin] using h
  have hsub :
      (Finset.univ.filter fun u : Fin (2 ^ n) => ¬ ((ρ u).isSome = true)).card ≤
      sliceCount (fillRestr ρ true) := by
    unfold sliceCount
    refine Finset.card_le_card ?_
    intro u hu
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hns := hu.2
    dsimp only [fillRestr]
    cases h : ρ u with
    | none => simp
    | some _ => rw [h] at hns; simp at hns
  unfold restrSize at *
  omega

/-- If `n ≥ 2` and `restrSize ρ ≤ 2 ^ (n - 2)`, then `fillRestr ρ false` is a valid NO slice. -/
theorem validSlice_fillRestr_false {n : Nat} (_hn : 2 ≤ n) {ρ : SliceRestr n}
    (hsz : restrSize ρ ≤ 2 ^ (n - 2)) :
    ValidSlice n (fillRestr ρ false) ∧ sliceCount (fillRestr ρ false) ≤ 2 ^ (n - 2) := by
  have hle := le_trans (sliceCount_fillRestr_false_le ρ) hsz
  exact ⟨Or.inl hle, hle⟩

/-- If `n ≥ 2` and `restrSize ρ ≤ 2 ^ (n - 2)`, then `fillRestr ρ true` is a valid YES slice. -/
theorem validSlice_fillRestr_true {n : Nat} (hn : 2 ≤ n) {ρ : SliceRestr n}
    (hsz : restrSize ρ ≤ 2 ^ (n - 2)) :
    ValidSlice n (fillRestr ρ true) ∧ 3 * 2 ^ (n - 2) ≤ sliceCount (fillRestr ρ true) := by
  have hge := sliceCount_fillRestr_true_ge ρ
  have hpow : 2 ^ n = 4 * 2 ^ (n - 2) := by
    have hsub : n = (n - 2) + 2 := by omega
    conv_lhs => rw [hsub, pow_add]
    ring
  have h3 : 3 * 2 ^ (n - 2) ≤ sliceCount (fillRestr ρ true) := by omega
  exact ⟨Or.inr h3, h3⟩

/-- Fixing one coordinate increases `restrSize` by at most `1`. -/
theorem restrSize_setBit_le {n : Nat} (ρ : SliceRestr n) (u : Fin (2 ^ n)) (b : Bool) :
    restrSize (setBit ρ u b) ≤ restrSize ρ + 1 := by
  unfold restrSize
  have hsub :
      (Finset.univ.filter fun v : Fin (2 ^ n) => (setBit ρ u b v).isSome = true) ⊆
      insert u (Finset.univ.filter fun v : Fin (2 ^ n) => (ρ v).isSome = true) := by
    intro v hv
    rw [Finset.mem_filter] at hv
    have hvs := hv.2
    rw [Finset.mem_insert, Finset.mem_filter]
    by_cases hvu : v = u
    · exact Or.inl hvu
    · dsimp only [setBit] at hvs
      simp only [hvu, ↓reduceIte] at hvs
      exact Or.inr ⟨Finset.mem_univ _, hvs⟩
  exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)

/-- Freezing a query trace of length `L` increases `restrSize` by at most `L`. -/
theorem restrSize_freezeTrace_le {n : Nat} (ρ : SliceRestr n) (R : Slice n) :
    ∀ ws : List Word, restrSize (freezeTrace ρ R ws) ≤ restrSize ρ + ws.length
  | [] => by simp [freezeTrace]
  | w :: ws => by
      have ih := restrSize_freezeTrace_le ρ R ws
      simp only [freezeTrace, List.length_cons]
      split_ifs
      · exact le_trans (restrSize_setBit_le _ _ _) (by omega)
      · omega

/-- If `R` extends `ρ`, then `R` also extends `freezeTrace ρ R ws`. -/
theorem extends_freezeTrace_self {n : Nat} {ρ : SliceRestr n} {R : Slice n} (hExt : Extends ρ R) :
    ∀ ws : List Word, Extends (freezeTrace ρ R ws) R
  | [] => hExt
  | w :: ws => by
      have ih := extends_freezeTrace_self hExt ws
      intro u b hb
      simp only [freezeTrace] at hb
      split_ifs at hb with hw
      · simp only [setBit] at hb
        split_ifs at hb with hu
        · subst hu
          exact Option.some.inj hb
        · exact ih u b hb
      · exact ih u b hb

/-- If `R` extends `ρ` and `R'` extends `freezeTrace ρ R ws`, then `R'` also extends `ρ`. -/
theorem extends_freezeTrace_mono {n : Nat} {ρ : SliceRestr n} {R R' : Slice n}
    (hExt : Extends ρ R) :
    ∀ ws : List Word, Extends (freezeTrace ρ R ws) R' → Extends ρ R'
  | [], h => h
  | w :: ws, h => by
      apply extends_freezeTrace_mono hExt ws
      intro u b hb
      simp only [freezeTrace] at h
      split_ifs at h with hw
      · by_cases hu : u = (finOfBits w).cast (by rw [hw])
        · subst hu
          have hself := extends_freezeTrace_self hExt ws _ b hb
          have hR' := h ((finOfBits w).cast (by rw [hw])) (R ((finOfBits w).cast (by rw [hw])))
            (by simp [setBit])
          exact hR'.trans hself
        · exact h u b (by simp [setBit, hu, hb])
      · exact h u b hb

/-- Any slice `R'` extending `freezeTrace ρ R ws` agrees with `R` on every query in `ws`. -/
theorem freezeTrace_agree {n : Nat} (A : Oracle) {ρ : SliceRestr n} {R R' : Slice n}
    (hExt : Extends ρ R) :
    ∀ ws : List Word, Extends (freezeTrace ρ R ws) R' →
      ∀ w ∈ ws, patchOracle A n R' w = patchOracle A n R w
  | [], _, _, hw => by simp at hw
  | v :: ws, h, w, hw => by
      have hws : Extends (freezeTrace ρ R ws) R' := by
        intro u b hb
        simp only [freezeTrace] at h
        split_ifs at h with hv
        · by_cases hu : u = (finOfBits v).cast (by rw [hv])
          · subst hu
            have hself := extends_freezeTrace_self hExt ws _ b hb
            have hR' := h ((finOfBits v).cast (by rw [hv])) (R ((finOfBits v).cast (by rw [hv])))
              (by simp [setBit])
            exact hR'.trans hself
          · exact h u b (by simp [setBit, hu, hb])
        · exact h u b hb
      rcases List.mem_cons.mp hw with rfl | hmem
      · by_cases hv : w.length = n
        · rw [patchOracle_len_eq A n R' hv, patchOracle_len_eq A n R hv]
          simp only [freezeTrace, hv, ↓reduceDIte] at h
          exact h _ _ (by simp [setBit])
        · rw [patchOracle_of_ne A n R' hv, patchOracle_of_ne A n R hv]
      · exact freezeTrace_agree A hExt ws hws w hmem

/-- Freezing the trace of `t` under `patchOracle A n R` preserves `t.eval` for every extension `R'`
of the frozen restriction. -/
theorem eval_eq_of_extends_freezeTrace {n : Nat} (A : Oracle) {ρ : SliceRestr n} {R R' : Slice n}
    (hExt : Extends ρ R) (t : QueryTree)
    (hExt' : Extends (freezeTrace ρ R (t.trace (patchOracle A n R))) R') :
    t.eval (patchOracle A n R') = t.eval (patchOracle A n R) :=
  (QueryTree.eval_eq_of_trace_agree t
    (fun w hw => (freezeTrace_agree A hExt _ hExt' w hw).symm)).symm

/-- **Single-Slice `RP` Query Barrier:** any machine `M` making at most `2 ^ (n - 2)` queries on
`1^n` (`n ≥ 2`) is defeated at `unaryWord n` as an `RP` decider for `densityLang` by some valid
slice `R`. -/
theorem bf99_slice_foil_rp (M : ProbOracleMachine) (A : Oracle) {n : Nat} (hn : 2 ≤ n)
    (hbound : M.timeBound n ≤ 2 ^ (n - 2)) :
    ∃ R : Slice n, ValidSlice n R ∧
      ¬ ((densityLang (patchOracle A n R) (unaryWord n) = true →
            (1 / 2 : ℚ) ≤ accProb M (patchOracle A n R) (unaryWord n)) ∧
         (densityLang (patchOracle A n R) (unaryWord n) = false →
            accProb M (patchOracle A n R) (unaryWord n) = 0)) := by
  by_cases hacc : ∃ R0 : Slice n, ∃ r : Fin (2 ^ M.coinBound n),
      evalRun M (patchOracle A n R0) (unaryWord n) (r.cast (by simp)) = true
  · rcases hacc with ⟨R0, r, hr⟩
    let r' : Fin (2 ^ M.coinBound (unaryWord n).length) := r.cast (by simp)
    let tr := (M.tree (unaryWord n) r').trace (patchOracle A n R0)
    let ρ := freezeTrace (emptyRestr n) R0 tr
    have hsz : restrSize ρ ≤ 2 ^ (n - 2) := by
      have h1 := restrSize_freezeTrace_le (emptyRestr n) R0 tr
      have h2 := QueryTree.trace_length_le_depth (patchOracle A n R0) (M.tree (unaryWord n) r')
      have h3 := M.depth_le (unaryWord n) r'
      simp only [restrSize_emptyRestr, Nat.zero_add, unaryWord_length] at h1 h3
      exact le_trans h1 (le_trans h2 (le_trans h3 hbound))
    let R := fillRestr ρ false
    have hval := validSlice_fillRestr_false hn hsz
    refine ⟨R, hval.1, fun hdec => ?_⟩
    have hLfalse := densityLang_patchOracle_false A hn hval.2
    have h0 := hdec.2 hLfalse
    have hall0 := (accProb_eq_zero_iff M (patchOracle A n R) (unaryWord n)).1 h0 r'
    have hsame : evalRun M (patchOracle A n R) (unaryWord n) r' = true := by
      unfold evalRun
      rw [eval_eq_of_extends_freezeTrace A (extends_emptyRestr R0) (M.tree (unaryWord n) r')
        (extends_fillRestr ρ false)]
      exact hr
    rw [hsame] at hall0
    exact Bool.noConfusion hall0
  · let R := fillRestr (emptyRestr n) true
    have hval := validSlice_fillRestr_true hn (by rw [restrSize_emptyRestr]; exact Nat.zero_le _)
    refine ⟨R, hval.1, fun hdec => ?_⟩
    have hLtrue := densityLang_patchOracle_true A hn hval.2
    have hge := hdec.1 hLtrue
    have h0 : accProb M (patchOracle A n R) (unaryWord n) = 0 := by
      rw [accProb_eq_zero_iff]
      intro r
      cases hr : evalRun M (patchOracle A n R) (unaryWord n) r with
      | false => rfl
      | true =>
          exfalso
          apply hacc
          refine ⟨R, r.cast (by simp), ?_⟩
          have hcast : (r.cast (by simp : 2 ^ M.coinBound (unaryWord n).length =
              2 ^ M.coinBound n)).cast (by simp) = r := by ext; rfl
          rwa [hcast]
    linarith

/-- **Single-Slice `coRP` Query Barrier:** any machine `M` making at most `2 ^ (n - 2)` queries on
`1^n` (`n ≥ 2`) is defeated at `unaryWord n` as a `coRP` decider for `densityLang` by some valid
slice `R`. -/
theorem bf99_slice_foil_corp (M : ProbOracleMachine) (A : Oracle) {n : Nat} (hn : 2 ≤ n)
    (hbound : M.timeBound n ≤ 2 ^ (n - 2)) :
    ∃ R : Slice n, ValidSlice n R ∧
      ¬ ((densityLang (patchOracle A n R) (unaryWord n) = true →
            accProb M (patchOracle A n R) (unaryWord n) = 1) ∧
         (densityLang (patchOracle A n R) (unaryWord n) = false →
            accProb M (patchOracle A n R) (unaryWord n) ≤ 1 / 2)) := by
  by_cases hrej : ∃ R0 : Slice n, ∃ r : Fin (2 ^ M.coinBound n),
      evalRun M (patchOracle A n R0) (unaryWord n) (r.cast (by simp)) = false
  · rcases hrej with ⟨R0, r, hr⟩
    let r' : Fin (2 ^ M.coinBound (unaryWord n).length) := r.cast (by simp)
    let tr := (M.tree (unaryWord n) r').trace (patchOracle A n R0)
    let ρ := freezeTrace (emptyRestr n) R0 tr
    have hsz : restrSize ρ ≤ 2 ^ (n - 2) := by
      have h1 := restrSize_freezeTrace_le (emptyRestr n) R0 tr
      have h2 := QueryTree.trace_length_le_depth (patchOracle A n R0) (M.tree (unaryWord n) r')
      have h3 := M.depth_le (unaryWord n) r'
      simp only [restrSize_emptyRestr, Nat.zero_add, unaryWord_length] at h1 h3
      exact le_trans h1 (le_trans h2 (le_trans h3 hbound))
    let R := fillRestr ρ true
    have hval := validSlice_fillRestr_true hn hsz
    refine ⟨R, hval.1, fun hdec => ?_⟩
    have hLtrue := densityLang_patchOracle_true A hn hval.2
    have h1 := hdec.1 hLtrue
    have hall1 := (accProb_eq_one_iff M (patchOracle A n R) (unaryWord n)).1 h1 r'
    have hsame : evalRun M (patchOracle A n R) (unaryWord n) r' = false := by
      unfold evalRun
      rw [eval_eq_of_extends_freezeTrace A (extends_emptyRestr R0) (M.tree (unaryWord n) r')
        (extends_fillRestr ρ true)]
      exact hr
    rw [hsame] at hall1
    exact Bool.noConfusion hall1
  · let R := fillRestr (emptyRestr n) false
    have hval := validSlice_fillRestr_false hn (by rw [restrSize_emptyRestr]; exact Nat.zero_le _)
    refine ⟨R, hval.1, fun hdec => ?_⟩
    have hLfalse := densityLang_patchOracle_false A hn hval.2
    have hle := hdec.2 hLfalse
    have h1 : accProb M (patchOracle A n R) (unaryWord n) = 1 := by
      rw [accProb_eq_one_iff]
      intro r
      cases hr : evalRun M (patchOracle A n R) (unaryWord n) r with
      | true => rfl
      | false =>
          exfalso
          apply hrej
          refine ⟨R, r.cast (by simp), ?_⟩
          have hcast : (r.cast (by simp : 2 ^ M.coinBound (unaryWord n).length =
              2 ^ M.coinBound n)).cast (by simp) = r := by ext; rfl
          rwa [hcast]
    linarith

/-- Bounded `RP` decision predicate: `M` with oracle `A` decides `E` with one-sided `RP` error on
all inputs of length at most `B`. -/
def DecidesRPUpTo (M : ProbOracleMachine) (A : Oracle) (E : Language) (B : Nat) : Prop :=
  ∀ y : Word, y.length ≤ B →
    (E y = true → (1 / 2 : ℚ) ≤ accProb M A y) ∧ (E y = false → accProb M A y = 0)

/-- Full `DecidesRP` implies `DecidesRPUpTo` at every length bound `B`. -/
theorem decidesRP_imp_upTo {M : ProbOracleMachine} {A : Oracle} {E : Language}
    (h : DecidesRP M A E) (B : Nat) : DecidesRPUpTo M A E B :=
  fun y _ => h y

private theorem foilTree_p_rp (M : ProbOracleMachine) (A : Oracle) {n : Nat} (hn : 2 ≤ n)
    (B : Nat) :
    ∀ (t : QueryTree) (ρ : SliceRestr n),
      t.maxQueryLen ≤ B →
      restrSize ρ + t.depth * max 1 (M.timeBound B) ≤ 2 ^ (n - 2) →
      ∃ R : Slice n, ValidSlice n R ∧ Extends ρ R ∧
        ∀ E : Language, DecidesRPUpTo M (patchOracle A n R) E B →
          t.eval (oracleSum (patchOracle A n R) E) ≠
            densityLang (patchOracle A n R) (unaryWord n)
  | .ret b, ρ, _, hbud => by
      have hsz : restrSize ρ ≤ 2 ^ (n - 2) := by
        simp only [QueryTree.depth, Nat.zero_mul, Nat.add_zero] at hbud
        exact hbud
      cases b with
      | true =>
          let R := fillRestr ρ false
          have hval := validSlice_fillRestr_false hn hsz
          refine ⟨R, hval.1, extends_fillRestr ρ false, fun _ _ => ?_⟩
          rw [densityLang_patchOracle_false A hn hval.2]
          simp [QueryTree.eval]
      | false =>
          let R := fillRestr ρ true
          have hval := validSlice_fillRestr_true hn hsz
          refine ⟨R, hval.1, extends_fillRestr ρ true, fun _ _ => ?_⟩
          rw [densityLang_patchOracle_true A hn hval.2]
          simp [QueryTree.eval]
  | .query [] onFalse onTrue, ρ, hqlen, hbud => by
      have hqF : onFalse.maxQueryLen ≤ B := by
        simp only [QueryTree.maxQueryLen] at hqlen; omega
      have hbudF : restrSize ρ + onFalse.depth * max 1 (M.timeBound B) ≤ 2 ^ (n - 2) := by
        simp only [QueryTree.depth] at hbud
        have hle : onFalse.depth ≤ 1 + max onFalse.depth onTrue.depth := by omega
        exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _) hbud
      rcases foilTree_p_rp M A hn B onFalse ρ hqF hbudF with ⟨R, hval, hExt, hfoil⟩
      exact ⟨R, hval, hExt, fun E hE => by
        simpa [QueryTree.eval, oracleSum] using hfoil E hE⟩
  | .query (false :: u) onFalse onTrue, ρ, hqlen, hbud => by
      have hqF : onFalse.maxQueryLen ≤ B := by
        simp only [QueryTree.maxQueryLen] at hqlen; omega
      have hqT : onTrue.maxQueryLen ≤ B := by
        simp only [QueryTree.maxQueryLen] at hqlen; omega
      have hstep_pos : 1 ≤ max 1 (M.timeBound B) := le_max_left _ _
      by_cases hu : u.length = n
      · let idx : Fin (2 ^ n) := (finOfBits u).cast (by rw [hu])
        cases hfix : ρ idx with
        | some b =>
            cases b with
            | true =>
                have hbudT : restrSize ρ + onTrue.depth * max 1 (M.timeBound B) ≤ 2 ^ (n - 2) := by
                  simp only [QueryTree.depth] at hbud
                  have hle : onTrue.depth ≤ 1 + max onFalse.depth onTrue.depth := by omega
                  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _) hbud
                rcases foilTree_p_rp M A hn B onTrue ρ hqT hbudT with ⟨R, hval, hExt, hfoil⟩
                refine ⟨R, hval, hExt, fun E hE => ?_⟩
                have hRu : patchOracle A n R u = true := by
                  rw [patchOracle_len_eq A n R hu]
                  exact hExt idx true hfix
                simpa [QueryTree.eval, oracleSum, hRu] using hfoil E hE
            | false =>
                have hbudF : restrSize ρ + onFalse.depth * max 1 (M.timeBound B) ≤ 2 ^ (n - 2) := by
                  simp only [QueryTree.depth] at hbud
                  have hle : onFalse.depth ≤ 1 + max onFalse.depth onTrue.depth := by omega
                  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _) hbud
                rcases foilTree_p_rp M A hn B onFalse ρ hqF hbudF with ⟨R, hval, hExt, hfoil⟩
                refine ⟨R, hval, hExt, fun E hE => ?_⟩
                have hRu : patchOracle A n R u = false := by
                  rw [patchOracle_len_eq A n R hu]
                  exact hExt idx false hfix
                simpa [QueryTree.eval, oracleSum, hRu] using hfoil E hE
        | none =>
            let ρ' := setBit ρ idx false
            have hbudF : restrSize ρ' + onFalse.depth * max 1 (M.timeBound B) ≤ 2 ^ (n - 2) := by
              have hsz' := restrSize_setBit_le ρ idx false
              simp only [QueryTree.depth] at hbud
              have hle : 1 + onFalse.depth ≤ 1 + max onFalse.depth onTrue.depth :=
                Nat.add_le_add_left (le_max_left _ _) 1
              have hm : (1 + onFalse.depth) * max 1 (M.timeBound B) ≤
                  (1 + max onFalse.depth onTrue.depth) * max 1 (M.timeBound B) :=
                Nat.mul_le_mul_right _ hle
              have hexp : 1 + onFalse.depth * max 1 (M.timeBound B) ≤
                  (1 + onFalse.depth) * max 1 (M.timeBound B) := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              dsimp only [ρ']
              omega
            rcases foilTree_p_rp M A hn B onFalse ρ' hqF hbudF with ⟨R, hval, hExt', hfoil⟩
            have hExt : Extends ρ R := by
              intro v c hvc
              have hne : v ≠ idx := by
                intro h; subst h; rw [hfix] at hvc; simp at hvc
              exact hExt' v c (by simp [ρ', setBit, hne, hvc])
            refine ⟨R, hval, hExt, fun E hE => ?_⟩
            have hRu : patchOracle A n R u = false := by
              rw [patchOracle_len_eq A n R hu]
              exact hExt' idx false (by simp [ρ', setBit])
            simpa [QueryTree.eval, oracleSum, hRu] using hfoil E hE
      · cases hAu : A u with
        | true =>
            have hbudT : restrSize ρ + onTrue.depth * max 1 (M.timeBound B) ≤ 2 ^ (n - 2) := by
              simp only [QueryTree.depth] at hbud
              have hle : onTrue.depth ≤ 1 + max onFalse.depth onTrue.depth := by omega
              exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _) hbud
            rcases foilTree_p_rp M A hn B onTrue ρ hqT hbudT with ⟨R, hval, hExt, hfoil⟩
            refine ⟨R, hval, hExt, fun E hE => ?_⟩
            have hRu : patchOracle A n R u = true := by rw [patchOracle_of_ne A n R hu, hAu]
            simpa [QueryTree.eval, oracleSum, hRu] using hfoil E hE
        | false =>
            have hbudF : restrSize ρ + onFalse.depth * max 1 (M.timeBound B) ≤ 2 ^ (n - 2) := by
              simp only [QueryTree.depth] at hbud
              have hle : onFalse.depth ≤ 1 + max onFalse.depth onTrue.depth := by omega
              exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _) hbud
            rcases foilTree_p_rp M A hn B onFalse ρ hqF hbudF with ⟨R, hval, hExt, hfoil⟩
            refine ⟨R, hval, hExt, fun E hE => ?_⟩
            have hRu : patchOracle A n R u = false := by rw [patchOracle_of_ne A n R hu, hAu]
            simpa [QueryTree.eval, oracleSum, hRu] using hfoil E hE
  | .query (true :: y) onFalse onTrue, ρ, hqlen, hbud => by
      have hyB : y.length ≤ B := by
        simp only [QueryTree.maxQueryLen, List.length_cons] at hqlen; omega
      have hqF : onFalse.maxQueryLen ≤ B := by
        simp only [QueryTree.maxQueryLen] at hqlen; omega
      have hqT : onTrue.maxQueryLen ≤ B := by
        simp only [QueryTree.maxQueryLen] at hqlen; omega
      by_cases hacc : ∃ R0 : Slice n, Extends ρ R0 ∧
          ∃ r : Fin (2 ^ M.coinBound y.length), evalRun M (patchOracle A n R0) y r = true
      · rcases hacc with ⟨R0, hExt0, r, hr⟩
        let tr := (M.tree y r).trace (patchOracle A n R0)
        let ρ' := freezeTrace ρ R0 tr
        have htr_le : tr.length ≤ max 1 (M.timeBound B) := by
          have h1 := QueryTree.trace_length_le_depth (patchOracle A n R0) (M.tree y r)
          have h2 := M.depth_le y r
          have h3 : M.timeBound y.length ≤ M.timeBound B := polyBound_mono_n hyB
          exact le_trans h1 (le_trans h2 (le_trans h3 (le_max_right _ _)))
        have hbudT : restrSize ρ' + onTrue.depth * max 1 (M.timeBound B) ≤ 2 ^ (n - 2) := by
          have hsz' := restrSize_freezeTrace_le ρ R0 tr
          simp only [QueryTree.depth] at hbud
          have hle : 1 + onTrue.depth ≤ 1 + max onFalse.depth onTrue.depth :=
            Nat.add_le_add_left (le_max_right _ _) 1
          have hm : (1 + onTrue.depth) * max 1 (M.timeBound B) ≤
              (1 + max onFalse.depth onTrue.depth) * max 1 (M.timeBound B) :=
            Nat.mul_le_mul_right _ hle
          have hexp : tr.length + onTrue.depth * max 1 (M.timeBound B) ≤
              (1 + onTrue.depth) * max 1 (M.timeBound B) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          dsimp only [ρ']
          omega
        rcases foilTree_p_rp M A hn B onTrue ρ' hqT hbudT with ⟨R, hval, hExt', hfoil⟩
        have hExt : Extends ρ R := extends_freezeTrace_mono hExt0 tr hExt'
        refine ⟨R, hval, hExt, fun E hE => ?_⟩
        have hEy : E y = true := by
          cases hEyv : E y with
          | true => rfl
          | false =>
              exfalso
              have h0 := (hE y hyB).2 hEyv
              have hall0 := (accProb_eq_zero_iff M (patchOracle A n R) y).1 h0 r
              have hsame : evalRun M (patchOracle A n R) y r = true := by
                unfold evalRun
                rw [eval_eq_of_extends_freezeTrace A hExt0 (M.tree y r) hExt']
                exact hr
              rw [hsame] at hall0
              exact Bool.noConfusion hall0
        simpa [QueryTree.eval, oracleSum, hEy] using hfoil E hE
      · have hbudF : restrSize ρ + onFalse.depth * max 1 (M.timeBound B) ≤ 2 ^ (n - 2) := by
          simp only [QueryTree.depth] at hbud
          have hle : onFalse.depth ≤ 1 + max onFalse.depth onTrue.depth := by omega
          exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _) hbud
        rcases foilTree_p_rp M A hn B onFalse ρ hqF hbudF with ⟨R, hval, hExt, hfoil⟩
        refine ⟨R, hval, hExt, fun E hE => ?_⟩
        have hEy : E y = false := by
          cases hEyv : E y with
          | false => rfl
          | true =>
              exfalso
              have hge := (hE y hyB).1 hEyv
              have h0 : accProb M (patchOracle A n R) y = 0 := by
                rw [accProb_eq_zero_iff]
                intro r
                cases hr : evalRun M (patchOracle A n R) y r with
                | false => rfl
                | true => exact absurd ⟨R, hExt, r, hr⟩ hacc
              linarith
        simpa [QueryTree.eval, oracleSum, hEy] using hfoil E hE

/-- **Single-Slice `P^{RP}` Query Barrier:** for any deterministic machine `D` and `RP` oracle
machine `M` with `D.timeBound n * max 1 (M.timeBound (D.timeBound n)) ≤ 2 ^ (n - 2)` (`n ≥ 2`),
there exists a valid slice `R` on `{0,1}^n` defeating `D^{E}` on `1^n` for every oracle `E`
decided up to length `D.timeBound n` by `M` with `RP` error. -/
theorem bf99_slice_foil_p_rp (D M : ProbOracleMachine) (A : Oracle) {n : Nat} (hn : 2 ≤ n)
    (hDcoin : ∀ m, D.coinBound m = 0)
    (hbound : D.timeBound n * max 1 (M.timeBound (D.timeBound n)) ≤ 2 ^ (n - 2)) :
    ∃ R : Slice n, ValidSlice n R ∧
      ∀ E : Language, DecidesRPUpTo M (patchOracle A n R) E (D.timeBound n) →
        (D.tree (unaryWord n) ⟨0, Nat.two_pow_pos _⟩).eval (oracleSum (patchOracle A n R) E) ≠
          densityLang (patchOracle A n R) (unaryWord n) := by
  let t := D.tree (unaryWord n) ⟨0, Nat.two_pow_pos _⟩
  have hqlen : t.maxQueryLen ≤ D.timeBound n := by
    have h := D.qlen_le (unaryWord n) ⟨0, Nat.two_pow_pos _⟩
    simpa [t, ProbOracleMachine.timeBound, unaryWord_length] using h
  have hbud : restrSize (emptyRestr n) + t.depth * max 1 (M.timeBound (D.timeBound n)) ≤
      2 ^ (n - 2) := by
    have hd : t.depth ≤ D.timeBound n := by
      have h := D.depth_le (unaryWord n) ⟨0, Nat.two_pow_pos _⟩
      simpa [t, ProbOracleMachine.timeBound, unaryWord_length] using h
    rw [restrSize_emptyRestr, Nat.zero_add]
    exact le_trans (Nat.mul_le_mul_right _ hd) hbound
  have _ := hDcoin
  rcases foilTree_p_rp M A hn (D.timeBound n) t (emptyRestr n) hqlen hbud with ⟨R, hval, _, hfoil⟩
  exact ⟨R, hval, hfoil⟩

/-! ## Section 3: Explicit Stage Lengths & Limit-Oracle Stability -/

private theorem quad_le_two_pow : ∀ m : Nat, 6 ≤ m → m * m + 2 * m + 2 ≤ 2 ^ m
  | 0, hm => by omega
  | 1, hm => by omega
  | 2, hm => by omega
  | 3, hm => by omega
  | 4, hm => by omega
  | 5, hm => by omega
  | 6, _ => by decide
  | m + 7, _ => by
      have ih := quad_le_two_pow (m + 6) (by omega)
      rw [Nat.pow_succ]
      nlinarith

/-- Explicit stage length `2 ^ max (base + 6) (c + d + 6)` at which `2 ^ (n - 2)` dominates
`polyBound c d n`. -/
def dominatingStage (base c d : Nat) : Nat :=
  2 ^ max (base + 6) (c + d + 6)

/-- `dominatingStage base c d` is at least `max base 2` and satisfies
`polyBound c d n ≤ 2 ^ (n - 2)`. -/
theorem dominatingStage_spec (base c d : Nat) :
    base ≤ dominatingStage base c d ∧
    2 ≤ dominatingStage base c d ∧
    polyBound c d (dominatingStage base c d) ≤ 2 ^ (dominatingStage base c d - 2) := by
  let k := max (base + 6) (c + d + 6)
  have hk6 : 6 ≤ k := by dsimp [k]; omega
  have hbase : base ≤ k := by dsimp [k]; omega
  have hc : c ≤ k := by dsimp [k]; omega
  have hd : d ≤ k := by dsimp [k]; omega
  have hpow_ge : k ≤ 2 ^ k := le_of_lt Nat.lt_two_pow_self
  have hquad : k * k + 2 * k + 2 ≤ 2 ^ k := quad_le_two_pow k hk6
  have hn : dominatingStage base c d = 2 ^ k := rfl
  refine ⟨by rw [hn]; omega, by rw [hn]; omega, ?_⟩
  rw [hn]
  dsimp only [polyBound]
  have hc_pow : c ≤ 2 ^ k := le_trans hc hpow_ge
  have hsucc : 2 ^ k + 1 ≤ 2 ^ (k + 1) := by
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have hmul : c * (2 ^ k + 1) ^ d ≤ 2 ^ (k + (k + 1) * d) := by
    calc
      c * (2 ^ k + 1) ^ d ≤ 2 ^ k * (2 ^ (k + 1)) ^ d :=
        Nat.mul_le_mul hc_pow (Nat.pow_le_pow_left hsucc d)
      _ = 2 ^ k * 2 ^ ((k + 1) * d) := by rw [← Nat.pow_mul]
      _ = 2 ^ (k + (k + 1) * d) := by rw [← Nat.pow_add]
  have hexp : k + (k + 1) * d ≤ 2 ^ k - 2 := by
    have hkd : (k + 1) * d ≤ (k + 1) * k := Nat.mul_le_mul_left _ hd
    have hlin : k + (k + 1) * k + 2 = k * k + 2 * k + 2 := by ring
    omega
  exact le_trans hmul (Nat.pow_le_pow_right (by omega) hexp)

/-- Stage-by-stage oracle construction state pairing the current oracle with a lower bound on the
next stage length. -/
structure StageState where
  -- Current partial-stage oracle.
  ora : Oracle
  -- Strict lower bound for the next stage length (greater than all past stage queries).
  minLen : Nat

/-- Limit oracle built from a strictly increasing sequence of stage lengths `stageLen` and stage
oracles `stageOra` (`stageOra (k + 1) = patchOracle (stageOra k) (stageLen k) (stageSlice k)`). -/
def limitOracleOf (stageOra : Nat → Oracle) : Oracle :=
  fun w => stageOra (w.length + 1) w

private theorem stageLen_ge_add_two {stageLen : Nat → Nat}
    (h0 : 2 ≤ stageLen 0) (hinc : ∀ k, stageLen k < stageLen (k + 1)) :
    ∀ k, k + 2 ≤ stageLen k
  | 0 => h0
  | k + 1 => by
      have ih := stageLen_ge_add_two h0 hinc k
      have hlt := hinc k
      omega

private theorem stageLen_mono {stageLen : Nat → Nat}
    (hinc : ∀ k, stageLen k < stageLen (k + 1)) :
    ∀ {a b}, a ≤ b → stageLen a ≤ stageLen b := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih => exact le_trans ih (le_of_lt (hinc m))

private theorem stageOra_stable {stageLen : Nat → Nat} {stageOra : Nat → Oracle}
    (hstep : ∀ k w, w.length ≠ stageLen k → stageOra (k + 1) w = stageOra k w)
    {m : Nat} {w : Word} (hgt : ∀ j, m ≤ j → w.length ≠ stageLen j) :
    ∀ t, m ≤ t → stageOra t w = stageOra m w := by
  intro t hmt
  induction hmt with
  | refl => rfl
  | @step k hmk ih =>
      rw [hstep k w (hgt k hmk), ih]

private theorem limitOracleOf_agree_below {stageLen : Nat → Nat} {stageOra : Nat → Oracle}
    (h0 : 2 ≤ stageLen 0) (hinc : ∀ k, stageLen k < stageLen (k + 1))
    (hstep : ∀ k w, w.length ≠ stageLen k → stageOra (k + 1) w = stageOra k w)
    {k : Nat} {w : Word} (hw : w.length < stageLen (k + 1)) :
    limitOracleOf stageOra w = stageOra (k + 1) w := by
  let t := max (k + 1) (w.length + 1)
  have h1 : stageOra t w = stageOra (w.length + 1) w := by
    apply stageOra_stable hstep _ t (le_max_right _ _)
    intro j hj
    have hge := stageLen_ge_add_two h0 hinc j
    omega
  have h2 : stageOra t w = stageOra (k + 1) w := by
    apply stageOra_stable hstep _ t (le_max_left _ _)
    intro j hj
    have hge := stageLen_mono hinc hj
    omega
  exact h1.symm.trans h2

private theorem limitOracleOf_validSlice {stageLen : Nat → Nat} {stageOra : Nat → Oracle}
    (hinit : stageOra 0 = fun _ => false)
    (h0 : 2 ≤ stageLen 0) (hinc : ∀ k, stageLen k < stageLen (k + 1))
    (hstep : ∀ k w, w.length ≠ stageLen k → stageOra (k + 1) w = stageOra k w)
    (hval : ∀ k, ValidSlice (stageLen k) (sliceOf (stageOra (k + 1)) (stageLen k))) :
    ∀ n, 2 ≤ n → ValidSlice n (sliceOf (limitOracleOf stageOra) n) := by
  intro n hn
  by_cases hex : ∃ k, stageLen k = n
  · rcases hex with ⟨k, rfl⟩
    have hslice : sliceOf (limitOracleOf stageOra) (stageLen k) =
        sliceOf (stageOra (k + 1)) (stageLen k) := by
      funext u
      simp only [sliceOf]
      exact limitOracleOf_agree_below h0 hinc hstep
        (by rw [bitsOfFin_length]; exact hinc k)
    rw [hslice]
    exact hval k
  · have hfalse : sliceOf (limitOracleOf stageOra) n = fun _ => false := by
      funext u
      simp only [sliceOf, limitOracleOf]
      have hne : ∀ j, 0 ≤ j → (bitsOfFin n u).length ≠ stageLen j := by
        intro j _ heq
        rw [bitsOfFin_length] at heq
        exact hex ⟨j, heq.symm⟩
      rw [stageOra_stable hstep hne ((bitsOfFin n u).length + 1) (Nat.zero_le _), hinit]
    rw [hfalse]
    left
    simp [sliceCount]

private theorem accProb_eq_of_len_agree (M : ProbOracleMachine) (A B : Oracle) (x : Word)
    (hagree : ∀ w : Word, w.length ≤ M.timeBound x.length → A w = B w) :
    accProb M A x = accProb M B x := by
  unfold accProb accCount
  refine congrArg (fun c : Nat => (c : ℚ) / (2 ^ M.coinBound x.length : ℚ)) (congrArg Finset.card ?_)
  ext r
  rw [Finset.mem_filter, Finset.mem_filter]
  have hev : evalRun M A x r = evalRun M B x r :=
    QueryTree.eval_eq_of_len_agree (M.tree x r)
      (fun q hq => hagree q (le_trans hq (M.qlen_le x r)))
  rw [hev]

/-! ## Section 4: Uniform Countable Oracle Models & Theorems 2–3 -/

/-- A countable enumeration of clocked oracle probabilistic machines containing `densityBPP`. -/
structure UniformOracleModel where
  -- Countable enumeration of candidate machines.
  enum : Nat → ProbOracleMachine
  -- Index of `densityBPP` in `enum`.
  densityIdx : Nat
  -- Proof that `enum densityIdx = densityBPP`.
  density_eq : enum densityIdx = densityBPP

/-- Uniform relativized `P^A` over oracle model `U`. -/
def InUniformP (U : UniformOracleModel) (A : Oracle) (L : Language) : Prop :=
  ∃ i, DecidesDet (U.enum i) A L

/-- Uniform relativized `RP^A` over oracle model `U`. -/
def InUniformRP (U : UniformOracleModel) (A : Oracle) (L : Language) : Prop :=
  ∃ i, DecidesRP (U.enum i) A L

/-- Uniform relativized `coRP^A` over oracle model `U`. -/
def InUniformCoRP (U : UniformOracleModel) (A : Oracle) (L : Language) : Prop :=
  ∃ i, DecidesCoRP (U.enum i) A L

/-- Uniform relativized `ZPP^A = RP^A ∩ coRP^A` over oracle model `U`. -/
def InUniformZPP (U : UniformOracleModel) (A : Oracle) (L : Language) : Prop :=
  InUniformRP U A L ∧ InUniformCoRP U A L

/-- Uniform relativized `BPP^A` over oracle model `U`. -/
def InUniformBPP (U : UniformOracleModel) (A : Oracle) (L : Language) : Prop :=
  ∃ i, DecidesBPP (U.enum i) A L

/-- Uniform relativized `P^{RP^A}` over oracle model `U`. -/
def InUniformP_RP (U : UniformOracleModel) (A : Oracle) (L : Language) : Prop :=
  ∃ E : Language, InUniformRP U A E ∧ ∃ i, DecidesDet (U.enum i) (oracleSum A E) L

/-- Uniform relativized `PromiseRP^A` over oracle model `U`. -/
def InUniformPromiseRP (U : UniformOracleModel) (A : Oracle) (P : PromiseProblem) : Prop :=
  ∃ i, DecidesPromiseRP (U.enum i) A P

/-- Uniform collapse hypothesis `PromiseRP^A ⊆ P^A` over oracle model `U`. -/
def UniformPromiseRPInP (U : UniformOracleModel) (A : Oracle) : Prop :=
  ∀ P : PromiseProblem, InUniformPromiseRP U A P → ∃ O : Language, SolvesPromise O P ∧ InUniformP U A O

/-- Uniform collapse hypothesis `PromiseRP^A ⊆ coRP^A` over oracle model `U`. -/
def UniformPromiseRPInCoRP (U : UniformOracleModel) (A : Oracle) : Prop :=
  ∀ P : PromiseProblem, InUniformPromiseRP U A P → ∃ O : Language, SolvesPromise O P ∧ InUniformCoRP U A O

/-- Every language in `InUniformBPP U A` also lies in `InBPP A`. -/
theorem inUniformBPP_imp_inBPP {U : UniformOracleModel} {A : Oracle} {L : Language}
    (h : InUniformBPP U A L) : InBPP A L :=
  let ⟨i, hi⟩ := h; ⟨U.enum i, hi⟩

/-- Every deterministic decider is automatically a `coRP` decider. -/
theorem decidesDet_imp_decidesCoRP {M : ProbOracleMachine} {A : Oracle} {L : Language}
    (h : DecidesDet M A L) : DecidesCoRP M A L := by
  intro x
  have hx := h.2 x
  constructor
  · intro ht; simpa [ht] using hx
  · intro hf; rw [hf] at hx; simp only [Bool.false_eq_true, ↓reduceIte] at hx; linarith

/-- Uniform `P^A ⊆ coRP^A` holds for every `UniformOracleModel`. -/
theorem inUniformP_imp_inUniformCoRP {U : UniformOracleModel} {A : Oracle} {L : Language}
    (h : InUniformP U A L) : InUniformCoRP U A L :=
  let ⟨i, hi⟩ := h; ⟨i, decidesDet_imp_decidesCoRP hi⟩

/-- `UniformPromiseRPInP U A` implies `UniformPromiseRPInCoRP U A`. -/
theorem uniformPromiseRPInP_imp_inCoRP {U : UniformOracleModel} {A : Oracle}
    (h : UniformPromiseRPInP U A) : UniformPromiseRPInCoRP U A := by
  intro P hP
  rcases h P hP with ⟨O, hO, hP_O⟩
  exact ⟨O, hO, inUniformP_imp_inUniformCoRP hP_O⟩

/-- **Buhrman–Fortnow (1999) Theorem 2 (`∃ A, BPP^A ⊄ RP^A ∪ coRP^A`):**
for any countable `UniformOracleModel`, there exists an oracle `A` whose unary density language
lies in `BPP^A` yet outside `RP^A ∪ coRP^A`. -/
theorem bf99_oracle_bpp_not_in_rp_cup_corp (U : UniformOracleModel) :
    ∃ A : Oracle, ∃ L : Language,
      InUniformBPP U A L ∧ ¬ InUniformRP U A L ∧ ¬ InUniformCoRP U A L := by
  let stageStep : Nat → StageState → StageState := fun k st =>
    let M := U.enum (k / 2)
    let n := dominatingStage st.minLen M.polyCoeff M.polyExp
    have hspec := dominatingStage_spec st.minLen M.polyCoeff M.polyExp
    if k % 2 = 0 then
      let R := Classical.choose (bf99_slice_foil_rp M st.ora hspec.2.1 hspec.2.2)
      { ora := patchOracle st.ora n R, minLen := max n (M.timeBound n) + 1 }
    else
      let R := Classical.choose (bf99_slice_foil_corp M st.ora hspec.2.1 hspec.2.2)
      { ora := patchOracle st.ora n R, minLen := max n (M.timeBound n) + 1 }
  let states : Nat → StageState := Nat.rec { ora := fun _ => false, minLen := 2 } stageStep
  let stageLen : Nat → Nat := fun k =>
    let M := U.enum (k / 2)
    dominatingStage (states k).minLen M.polyCoeff M.polyExp
  let stageOra : Nat → Oracle := fun k => (states k).ora
  have hstates_succ : ∀ k, states (k + 1) = stageStep k (states k) := fun _ => rfl
  have hmin_ge : ∀ k, stageLen k < (states (k + 1)).minLen := by
    intro k
    rw [hstates_succ]
    dsimp only [stageStep, stageLen]
    split_ifs <;> dsimp only <;> omega
  have hq_lt : ∀ k, (U.enum (k / 2)).timeBound (stageLen k) < (states (k + 1)).minLen := by
    intro k
    rw [hstates_succ]
    dsimp only [stageStep, stageLen]
    split_ifs <;> dsimp only <;> omega
  have hle_dom : ∀ k, (states k).minLen ≤ stageLen k := fun k =>
    (dominatingStage_spec _ _ _).1
  have h0 : 2 ≤ stageLen 0 := (dominatingStage_spec _ _ _).2.1
  have hinc : ∀ k, stageLen k < stageLen (k + 1) := fun k =>
    lt_of_lt_of_le (hmin_ge k) (hle_dom (k + 1))
  have hstep : ∀ k w, w.length ≠ stageLen k → stageOra (k + 1) w = stageOra k w := by
    intro k w hw
    dsimp only [stageOra]
    rw [hstates_succ]
    dsimp only [stageStep]
    split_ifs <;> dsimp only <;> exact patchOracle_of_ne _ _ _ hw
  have hval : ∀ k, ValidSlice (stageLen k) (sliceOf (stageOra (k + 1)) (stageLen k)) := by
    intro k
    dsimp only [stageOra]
    rw [hstates_succ]
    dsimp only [stageStep]
    split_ifs with hpar
    · rw [sliceOf_patchOracle]
      exact (Classical.choose_spec (bf99_slice_foil_rp (U.enum (k / 2)) (states k).ora
        (dominatingStage_spec _ _ _).2.1 (dominatingStage_spec _ _ _).2.2)).1
    · rw [sliceOf_patchOracle]
      exact (Classical.choose_spec (bf99_slice_foil_corp (U.enum (k / 2)) (states k).ora
        (dominatingStage_spec _ _ _).2.1 (dominatingStage_spec _ _ _).2.2)).1
  let A := limitOracleOf stageOra
  have hA_val : ∀ n, 2 ≤ n → ValidSlice n (sliceOf A n) :=
    limitOracleOf_validSlice rfl h0 hinc hstep hval
  have hBPP : InUniformBPP U A (densityLang A) :=
    ⟨U.densityIdx, by rw [U.density_eq]; exact densityBPP_decidesBPP hA_val⟩
  have hnotRP : ¬ InUniformRP U A (densityLang A) := by
    rintro ⟨i, hi⟩
    let k := 2 * i
    have hk2 : k / 2 = i := by omega
    have hkpar : k % 2 = 0 := by omega
    let n := stageLen k
    have hsp := dominatingStage_spec (states k).minLen (U.enum (k / 2)).polyCoeff
      (U.enum (k / 2)).polyExp
    have hfoil := (Classical.choose_spec
      (bf99_slice_foil_rp (U.enum (k / 2)) (states k).ora hsp.2.1 hsp.2.2)).2
    have hEqOra : stageOra (k + 1) =
        patchOracle (states k).ora n
          (Classical.choose (bf99_slice_foil_rp (U.enum (k / 2)) (states k).ora
            hsp.2.1 hsp.2.2)) := by
      dsimp only [stageOra]
      rw [hstates_succ]
      dsimp only [stageStep]
      simp [hkpar, n, stageLen]
    rw [← hEqOra] at hfoil
    -- Show `A` and `stageOra (k + 1)` agree on all words up to `M.timeBound n` and on length `n`.
    have hagree_M : ∀ w : Word, w.length ≤ (U.enum (k / 2)).timeBound n →
        A w = stageOra (k + 1) w := by
      intro w hw
      have hlt : w.length < stageLen (k + 1) :=
        lt_of_le_of_lt hw (lt_of_lt_of_le (hq_lt k) (hle_dom (k + 1)))
      exact limitOracleOf_agree_below h0 hinc hstep hlt
    have hacc_eq : accProb (U.enum i) A (unaryWord n) =
        accProb (U.enum i) (stageOra (k + 1)) (unaryWord n) := by
      apply accProb_eq_of_len_agree
      intro w hw
      rw [unaryWord_length] at hw
      rw [← hk2] at hw
      exact hagree_M w hw
    have hlang_eq : densityLang A (unaryWord n) = densityLang (stageOra (k + 1)) (unaryWord n) := by
      have hslice : sliceOf A n = sliceOf (stageOra (k + 1)) n := by
        funext u
        simp only [sliceOf]
        exact limitOracleOf_agree_below h0 hinc hstep (by rw [bitsOfFin_length]; exact hinc k)
      dsimp only [densityLang]
      rw [unaryWord_length, hslice]
    have hhi := hi (unaryWord n)
    rw [hlang_eq, hacc_eq, ← hk2] at hhi
    exact hfoil hhi
  have hnotCoRP : ¬ InUniformCoRP U A (densityLang A) := by
    rintro ⟨i, hi⟩
    let k := 2 * i + 1
    have hk2 : k / 2 = i := by omega
    have hkpar : ¬ k % 2 = 0 := by omega
    let n := stageLen k
    have hsp := dominatingStage_spec (states k).minLen (U.enum (k / 2)).polyCoeff
      (U.enum (k / 2)).polyExp
    have hfoil := (Classical.choose_spec
      (bf99_slice_foil_corp (U.enum (k / 2)) (states k).ora hsp.2.1 hsp.2.2)).2
    have hEqOra : stageOra (k + 1) =
        patchOracle (states k).ora n
          (Classical.choose (bf99_slice_foil_corp (U.enum (k / 2)) (states k).ora
            hsp.2.1 hsp.2.2)) := by
      dsimp only [stageOra]
      rw [hstates_succ]
      dsimp only [stageStep]
      simp [hkpar, n, stageLen]
    rw [← hEqOra] at hfoil
    have hagree_M : ∀ w : Word, w.length ≤ (U.enum (k / 2)).timeBound n →
        A w = stageOra (k + 1) w := by
      intro w hw
      have hlt : w.length < stageLen (k + 1) :=
        lt_of_le_of_lt hw (lt_of_lt_of_le (hq_lt k) (hle_dom (k + 1)))
      exact limitOracleOf_agree_below h0 hinc hstep hlt
    have hacc_eq : accProb (U.enum i) A (unaryWord n) =
        accProb (U.enum i) (stageOra (k + 1)) (unaryWord n) := by
      apply accProb_eq_of_len_agree
      intro w hw
      rw [unaryWord_length] at hw
      rw [← hk2] at hw
      exact hagree_M w hw
    have hlang_eq : densityLang A (unaryWord n) = densityLang (stageOra (k + 1)) (unaryWord n) := by
      have hslice : sliceOf A n = sliceOf (stageOra (k + 1)) n := by
        funext u
        simp only [sliceOf]
        exact limitOracleOf_agree_below h0 hinc hstep (by rw [bitsOfFin_length]; exact hinc k)
      dsimp only [densityLang]
      rw [unaryWord_length, hslice]
    have hhi := hi (unaryWord n)
    rw [hlang_eq, hacc_eq, ← hk2] at hhi
    exact hfoil hhi
  exact ⟨A, densityLang A, hBPP, hnotRP, hnotCoRP⟩

private theorem pair_poly_bound (D M : ProbOracleMachine) (n : Nat) :
    D.timeBound n * max 1 (M.timeBound (D.timeBound n)) ≤
      polyBound (D.polyCoeff * (M.polyCoeff * (D.polyCoeff + 1) ^ M.polyExp + 1))
        (D.polyExp + M.polyExp * D.polyExp) n := by
  have hcomp : M.timeBound (D.timeBound n) ≤
      polyBound (M.polyCoeff * (D.polyCoeff + 1) ^ M.polyExp) (M.polyExp * D.polyExp) n :=
    polyBound_comp_le M.polyCoeff M.polyExp D.polyCoeff D.polyExp n
  have hmax : max 1 (M.timeBound (D.timeBound n)) ≤
      polyBound (M.polyCoeff * (D.polyCoeff + 1) ^ M.polyExp + 1) (M.polyExp * D.polyExp) n := by
    have hone : 1 ≤ (n + 1) ^ (M.polyExp * D.polyExp) := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have h1 : 1 ≤ polyBound (M.polyCoeff * (D.polyCoeff + 1) ^ M.polyExp + 1)
        (M.polyExp * D.polyExp) n := by
      simp only [polyBound, Nat.add_mul, Nat.one_mul]; omega
    have h2 : M.timeBound (D.timeBound n) ≤
        polyBound (M.polyCoeff * (D.polyCoeff + 1) ^ M.polyExp + 1) (M.polyExp * D.polyExp) n :=
      le_trans hcomp (polyBound_mono_cd (Nat.le_succ _) le_rfl)
    exact max_le h1 h2
  calc
    D.timeBound n * max 1 (M.timeBound (D.timeBound n))
        ≤ polyBound D.polyCoeff D.polyExp n *
            polyBound (M.polyCoeff * (D.polyCoeff + 1) ^ M.polyExp + 1)
              (M.polyExp * D.polyExp) n := Nat.mul_le_mul le_rfl hmax
    _ = polyBound (D.polyCoeff * (M.polyCoeff * (D.polyCoeff + 1) ^ M.polyExp + 1))
          (D.polyExp + M.polyExp * D.polyExp) n := polyBound_mul_eq _ _ _ _ _

/-- **Buhrman–Fortnow (1999) Theorem 3 (`∃ B, BPP^B ⊄ P^{RP^B}`):**
for any countable `UniformOracleModel`, there exists a single oracle `B` whose unary density
language belongs to `BPP^B` yet cannot be decided by any deterministic polynomial-time machine
with access to any `RP^B` language oracle. -/
theorem bf99_oracle_bpp_not_in_p_rp (U : UniformOracleModel) :
    ∃ B : Oracle, ∃ L : Language, InUniformBPP U B L ∧ ¬ InUniformP_RP U B L := by
  classical
  let coeffOf : Nat → Nat := fun k =>
    let p := Nat.unpair k
    let D := U.enum p.1
    let M := U.enum p.2
    D.polyCoeff * (M.polyCoeff * (D.polyCoeff + 1) ^ M.polyExp + 1)
  let expOf : Nat → Nat := fun k =>
    let p := Nat.unpair k
    let D := U.enum p.1
    let M := U.enum p.2
    D.polyExp + M.polyExp * D.polyExp
  let stageStep : Nat → StageState → StageState := fun k st =>
    let p := Nat.unpair k
    let D := U.enum p.1
    let M := U.enum p.2
    let n := dominatingStage st.minLen (coeffOf k) (expOf k)
    have hspec := dominatingStage_spec st.minLen (coeffOf k) (expOf k)
    have hbound : D.timeBound n * max 1 (M.timeBound (D.timeBound n)) ≤ 2 ^ (n - 2) :=
      le_trans (pair_poly_bound D M n) hspec.2.2
    if hDcoin : ∀ m, D.coinBound m = 0 then
      let R := Classical.choose (bf99_slice_foil_p_rp D M st.ora hspec.2.1 hDcoin hbound)
      { ora := patchOracle st.ora n R,
        minLen := max n (max (D.timeBound n) (M.timeBound (D.timeBound n))) + 1 }
    else
      { ora := patchOracle st.ora n (fun _ => false),
        minLen := max n (max (D.timeBound n) (M.timeBound (D.timeBound n))) + 1 }
  let states : Nat → StageState := Nat.rec { ora := fun _ => false, minLen := 2 } stageStep
  let stageLen : Nat → Nat := fun k => dominatingStage (states k).minLen (coeffOf k) (expOf k)
  let stageOra : Nat → Oracle := fun k => (states k).ora
  have hstates_succ : ∀ k, states (k + 1) = stageStep k (states k) := fun _ => rfl
  have hle_dom : ∀ k, (states k).minLen ≤ stageLen k := fun k =>
    (dominatingStage_spec _ _ _).1
  have hmin_ge : ∀ k, stageLen k < (states (k + 1)).minLen := by
    intro k
    rw [hstates_succ]
    dsimp only [stageStep, stageLen]
    split_ifs <;> dsimp only <;> omega
  have hD_lt : ∀ k, (U.enum (Nat.unpair k).1).timeBound (stageLen k) < (states (k + 1)).minLen := by
    intro k
    rw [hstates_succ]
    dsimp only [stageStep, stageLen]
    split_ifs <;> dsimp only <;> omega
  have hM_lt : ∀ k,
      (U.enum (Nat.unpair k).2).timeBound ((U.enum (Nat.unpair k).1).timeBound (stageLen k)) <
        (states (k + 1)).minLen := by
    intro k
    rw [hstates_succ]
    dsimp only [stageStep, stageLen]
    split_ifs <;> dsimp only <;> omega
  have h0 : 2 ≤ stageLen 0 := (dominatingStage_spec _ _ _).2.1
  have hinc : ∀ k, stageLen k < stageLen (k + 1) := fun k =>
    lt_of_lt_of_le (hmin_ge k) (hle_dom (k + 1))
  have hstep : ∀ k w, w.length ≠ stageLen k → stageOra (k + 1) w = stageOra k w := by
    intro k w hw
    dsimp only [stageOra]
    rw [hstates_succ]
    dsimp only [stageStep]
    split_ifs <;> dsimp only <;> exact patchOracle_of_ne _ _ _ hw
  have hval : ∀ k, ValidSlice (stageLen k) (sliceOf (stageOra (k + 1)) (stageLen k)) := by
    intro k
    dsimp only [stageOra]
    rw [hstates_succ]
    dsimp only [stageStep]
    split_ifs with hDcoin
    · rw [sliceOf_patchOracle]
      exact (Classical.choose_spec (bf99_slice_foil_p_rp (U.enum (Nat.unpair k).1)
        (U.enum (Nat.unpair k).2) (states k).ora (dominatingStage_spec _ _ _).2.1 hDcoin
        (le_trans (pair_poly_bound _ _ _) (dominatingStage_spec _ _ _).2.2))).1
    · rw [sliceOf_patchOracle]
      left
      simp [sliceCount]
  let B := limitOracleOf stageOra
  have hB_val : ∀ n, 2 ≤ n → ValidSlice n (sliceOf B n) :=
    limitOracleOf_validSlice rfl h0 hinc hstep hval
  have hBPP : InUniformBPP U B (densityLang B) :=
    ⟨U.densityIdx, by rw [U.density_eq]; exact densityBPP_decidesBPP hB_val⟩
  have hnotPRP : ¬ InUniformP_RP U B (densityLang B) := by
    rintro ⟨E, ⟨iM, hM⟩, ⟨iD, hD⟩⟩
    let k := Nat.pair iD iM
    have hpair : Nat.unpair k = (iD, iM) := Nat.unpair_pair iD iM
    have hp1 : (Nat.unpair k).1 = iD := by rw [hpair]
    have hp2 : (Nat.unpair k).2 = iM := by rw [hpair]
    let D := U.enum iD
    let M := U.enum iM
    let n := stageLen k
    have hDcoin : ∀ m, (U.enum (Nat.unpair k).1).coinBound m = 0 := by rw [hp1]; exact hD.1
    have hsp := dominatingStage_spec (states k).minLen (coeffOf k) (expOf k)
    have hbd : (U.enum (Nat.unpair k).1).timeBound n *
        max 1 ((U.enum (Nat.unpair k).2).timeBound ((U.enum (Nat.unpair k).1).timeBound n)) ≤
        2 ^ (n - 2) :=
      le_trans (pair_poly_bound (U.enum (Nat.unpair k).1) (U.enum (Nat.unpair k).2) n) hsp.2.2
    have hfoil := (Classical.choose_spec (bf99_slice_foil_p_rp (U.enum (Nat.unpair k).1)
      (U.enum (Nat.unpair k).2) (states k).ora hsp.2.1 hDcoin hbd)).2
    have hEqOra : stageOra (k + 1) =
        patchOracle (states k).ora n
          (Classical.choose (bf99_slice_foil_p_rp (U.enum (Nat.unpair k).1)
            (U.enum (Nat.unpair k).2) (states k).ora hsp.2.1 hDcoin hbd)) := by
      dsimp only [stageOra]
      rw [hstates_succ]
      dsimp only [stageStep]
      simp [hDcoin, n, stageLen]
    rw [← hEqOra] at hfoil
    have hE_upTo : DecidesRPUpTo (U.enum (Nat.unpair k).2) (stageOra (k + 1)) E
        ((U.enum (Nat.unpair k).1).timeBound n) := by
      intro y hy
      have hacc_eq : accProb (U.enum (Nat.unpair k).2) (stageOra (k + 1)) y =
          accProb (U.enum (Nat.unpair k).2) B y := by
        apply accProb_eq_of_len_agree
        intro w hw
        have hw_le : w.length ≤
            (U.enum (Nat.unpair k).2).timeBound ((U.enum (Nat.unpair k).1).timeBound n) :=
          le_trans hw (polyBound_mono_n hy)
        have hlt : w.length < stageLen (k + 1) :=
          lt_of_le_of_lt hw_le (lt_of_lt_of_le (hM_lt k) (hle_dom (k + 1)))
        exact (limitOracleOf_agree_below h0 hinc hstep hlt).symm
      rw [hacc_eq, hp2]
      exact hM y
    have hdis := hfoil E hE_upTo
    have hDeval_eq :
        ((U.enum (Nat.unpair k).1).tree (unaryWord n) ⟨0, Nat.two_pow_pos _⟩).eval
          (oracleSum (stageOra (k + 1)) E) =
        ((U.enum (Nat.unpair k).1).tree (unaryWord n) ⟨0, Nat.two_pow_pos _⟩).eval
          (oracleSum B E) := by
      apply QueryTree.eval_eq_of_len_agree
      intro w hw
      have hw_le : w.length ≤ (U.enum (Nat.unpair k).1).timeBound (stageLen k) := by
        have hq := (U.enum (Nat.unpair k).1).qlen_le (unaryWord n) ⟨0, Nat.two_pow_pos _⟩
        have hq' : ((U.enum (Nat.unpair k).1).tree (unaryWord n) ⟨0, Nat.two_pow_pos _⟩).maxQueryLen ≤
            (U.enum (Nat.unpair k).1).timeBound n := by
          simpa [ProbOracleMachine.timeBound, unaryWord_length] using hq
        exact le_trans hw hq'
      cases w with
      | nil => rfl
      | cons b u =>
          cases b with
          | true => rfl
          | false =>
              simp only [oracleSum]
              have hu_lt : u.length < stageLen (k + 1) := by
                simp only [List.length_cons] at hw_le
                exact lt_of_lt_of_le (by omega)
                  (le_trans (le_of_lt (hD_lt k)) (hle_dom (k + 1)))
              exact (limitOracleOf_agree_below h0 hinc hstep hu_lt).symm
    have hlang_eq : densityLang (stageOra (k + 1)) (unaryWord n) = densityLang B (unaryWord n) := by
      have hslice : sliceOf B n = sliceOf (stageOra (k + 1)) n := by
        funext u
        simp only [sliceOf]
        exact limitOracleOf_agree_below h0 hinc hstep (by rw [bitsOfFin_length]; exact hinc k)
      dsimp only [densityLang]
      rw [unaryWord_length, hslice]
    have hD_ans :
        ((U.enum (Nat.unpair k).1).tree (unaryWord n) ⟨0, Nat.two_pow_pos _⟩).eval
          (oracleSum B E) = densityLang B (unaryWord n) := by
      rw [hp1]
      have haccD := hD.2 (unaryWord n)
      cases hL : densityLang B (unaryWord n) with
      | true =>
          rw [hL] at haccD
          simp only [↓reduceIte] at haccD
          exact (accProb_eq_one_iff D (oracleSum B E) (unaryWord n)).1 haccD
            ⟨0, Nat.two_pow_pos _⟩
      | false =>
          rw [hL] at haccD
          simp only [Bool.false_eq_true, ↓reduceIte] at haccD
          exact (accProb_eq_zero_iff D (oracleSum B E) (unaryWord n)).1 haccD
            ⟨0, Nat.two_pow_pos _⟩
    rw [hDeval_eq, hlang_eq] at hdis
    exact hdis hD_ans
  exact ⟨B, densityLang B, hBPP, hnotPRP⟩

/-! ## Section 5: Concrete Closed Oracle Program Algebra & Promise-vs-Language Dichotomy -/

/-- Deterministic one-query machine returning the auxiliary oracle bit `E x` by querying
`true :: x` against `oracleSum A E`. -/
def queryAuxMachine : ProbOracleMachine where
  polyCoeff := 2
  polyExp := 1
  coinBound := fun _ => 0
  coinBound_le := fun _ => by simp [polyBound]
  tree := fun x _ => QueryTree.query (true :: x) (QueryTree.ret false) (QueryTree.ret true)
  depth_le := fun x _ => by simp [QueryTree.depth, polyBound]; omega
  qlen_le := fun x _ => by simp [QueryTree.maxQueryLen, polyBound]

/-- `queryAuxMachine` deterministically decides any auxiliary language `E` given `oracleSum A E`. -/
theorem queryAuxMachine_decidesDet (A : Oracle) (E : Language) :
    DecidesDet queryAuxMachine (oracleSum A E) E := by
  refine ⟨fun _ => rfl, fun x => ?_⟩
  unfold accProb accCount
  cases hEx : E x with
  | true =>
      have h1 : (Finset.univ.filter fun r : Fin (2 ^ queryAuxMachine.coinBound x.length) =>
          evalRun queryAuxMachine (oracleSum A E) x r = true) = Finset.univ := by
        ext r; simp [evalRun, queryAuxMachine, QueryTree.eval, oracleSum, hEx]
      rw [h1, Finset.card_univ, Fintype.card_fin]
      simp [queryAuxMachine]
  | false =>
      have h0 : (Finset.univ.filter fun r : Fin (2 ^ queryAuxMachine.coinBound x.length) =>
          evalRun queryAuxMachine (oracleSum A E) x r = true) = ∅ := by
        ext r; simp [evalRun, queryAuxMachine, QueryTree.eval, oracleSum, hEx]
      rw [h0, Finset.card_empty]
      simp [queryAuxMachine]

/-- Explicit single-shot composition of `slShiftSamplerMachine M` with an `RP` decider `N` for the
complement of a `PromiseRP` separator, followed by `3`-fold `OR`-amplification. -/
def slComposeCoRPMachine (M N : ProbOracleMachine) : ProbOracleMachine :=
  let S := slShiftSamplerMachine M
  let kFn : Nat → Nat := fun n => slShiftCount (M.coinBound n)
  let mFn : Nat → Nat := fun n => slAmpCoinLen (M.coinBound n)
  let qLenMax : Nat → Nat := fun n => S.timeBound n
  let C : Nat → Nat := fun n => N.timeBound (qLenMax n)
  have hC_le : ∀ n, C n ≤
      polyBound (N.polyCoeff * (S.polyCoeff + 1) ^ N.polyExp) (N.polyExp * S.polyExp) n :=
    fun n => polyBound_comp_le N.polyCoeff N.polyExp S.polyCoeff S.polyExp n
  let cC := N.polyCoeff * (S.polyCoeff + 1) ^ N.polyExp
  let dC := N.polyExp * S.polyExp
  let cTot := S.polyCoeff + cC
  let dTot := max S.polyExp dC
  let compM : ProbOracleMachine := {
    polyCoeff := cTot
    polyExp := dTot
    coinBound := fun n => S.coinBound n + C n
    coinBound_le := fun n =>
      (Nat.add_le_add (S.coinBound_le n) (hC_le n)).trans (polyBound_add_le _ _ _ _ _)
    tree := fun x r =>
      let n := x.length
      let p := unpairCoins (S.coinBound n) (C n) r
      let q := pairWord x (bitsOfFin (kFn n * mFn n) p.1)
      have hq_le : q.length ≤ qLenMax n := by
        have hql := S.qlen_le x p.1
        simp only [S, slShiftSamplerMachine, QueryTree.maxQueryLen, List.length_cons,
          Nat.max_self, Nat.max_zero] at hql
        dsimp only [qLenMax, ProbOracleMachine.timeBound, q, kFn, mFn, n, S,
          slShiftSamplerMachine] at hql ⊢
        omega
      have hcb_le : N.coinBound q.length ≤ C n :=
        le_trans (N.coinBound_le q.length) (polyBound_mono_n hq_le)
      N.tree q (truncCoins hcb_le p.2)
    depth_le := fun x r => by
      let n := x.length
      let p := unpairCoins (S.coinBound n) (C n) r
      let q := pairWord x (bitsOfFin (kFn n * mFn n) p.1)
      have hq_le : q.length ≤ qLenMax n := by
        have hql := S.qlen_le x p.1
        simp only [S, slShiftSamplerMachine, QueryTree.maxQueryLen, List.length_cons,
          Nat.max_self, Nat.max_zero] at hql
        dsimp only [qLenMax, ProbOracleMachine.timeBound, q, kFn, mFn, n, S,
          slShiftSamplerMachine] at hql ⊢
        omega
      exact le_trans (N.depth_le q _)
        (le_trans (polyBound_mono_n hq_le)
          (le_trans (hC_le n) (polyBound_mono_cd (by dsimp [cTot]; omega) (le_max_right _ _))))
    qlen_le := fun x r => by
      let n := x.length
      let p := unpairCoins (S.coinBound n) (C n) r
      let q := pairWord x (bitsOfFin (kFn n * mFn n) p.1)
      have hq_le : q.length ≤ qLenMax n := by
        have hql := S.qlen_le x p.1
        simp only [S, slShiftSamplerMachine, QueryTree.maxQueryLen, List.length_cons,
          Nat.max_self, Nat.max_zero] at hql
        dsimp only [qLenMax, ProbOracleMachine.timeBound, q, kFn, mFn, n, S,
          slShiftSamplerMachine] at hql ⊢
        omega
      exact le_trans (N.qlen_le q _)
        (le_trans (polyBound_mono_n hq_le)
          (le_trans (hC_le n) (polyBound_mono_cd (by dsimp [cTot]; omega) (le_max_right _ _))))
  }
  orAmplify compM 3

/-- Correctness of `slComposeCoRPMachine`: if `M` decides `L` in `BPP^A`, `O` solves
`slUncoveredPromise M A`, and `N` decides `!O` in `RP^A`, then `slComposeCoRPMachine M N` decides
`L` in `RP^A`. -/
theorem slComposeCoRPMachine_decidesRP {M N : ProbOracleMachine} {A : Oracle} {O L : Language}
    (hM : DecidesBPP M A L) (hO : SolvesPromise O (slUncoveredPromise M A))
    (hN : DecidesRP N A (fun w => !(O w))) :
    DecidesRP (slComposeCoRPMachine M N) A L := by
  let S := slShiftSamplerMachine M
  let kFn : Nat → Nat := fun n => slShiftCount (M.coinBound n)
  let mFn : Nat → Nat := fun n => slAmpCoinLen (M.coinBound n)
  let qLenMax : Nat → Nat := fun n => S.timeBound n
  let C : Nat → Nat := fun n => N.timeBound (qLenMax n)
  have hC_le : ∀ n, C n ≤
      polyBound (N.polyCoeff * (S.polyCoeff + 1) ^ N.polyExp) (N.polyExp * S.polyExp) n :=
    fun n => polyBound_comp_le N.polyCoeff N.polyExp S.polyCoeff S.polyExp n
  let cC := N.polyCoeff * (S.polyCoeff + 1) ^ N.polyExp
  let dC := N.polyExp * S.polyExp
  let cTot := S.polyCoeff + cC
  let dTot := max S.polyExp dC
  let compM : ProbOracleMachine := {
    polyCoeff := cTot
    polyExp := dTot
    coinBound := fun n => S.coinBound n + C n
    coinBound_le := fun n =>
      (Nat.add_le_add (S.coinBound_le n) (hC_le n)).trans (polyBound_add_le _ _ _ _ _)
    tree := fun x r =>
      let n := x.length
      let p := unpairCoins (S.coinBound n) (C n) r
      let q := pairWord x (bitsOfFin (kFn n * mFn n) p.1)
      have hq_le : q.length ≤ qLenMax n := by
        have hql := S.qlen_le x p.1
        simp only [S, slShiftSamplerMachine, QueryTree.maxQueryLen, List.length_cons,
          Nat.max_self, Nat.max_zero] at hql
        dsimp only [qLenMax, ProbOracleMachine.timeBound, q, kFn, mFn, n, S,
          slShiftSamplerMachine] at hql ⊢
        omega
      have hcb_le : N.coinBound q.length ≤ C n :=
        le_trans (N.coinBound_le q.length) (polyBound_mono_n hq_le)
      N.tree q (truncCoins hcb_le p.2)
    depth_le := fun x r => by
      let n := x.length
      let p := unpairCoins (S.coinBound n) (C n) r
      let q := pairWord x (bitsOfFin (kFn n * mFn n) p.1)
      have hq_le : q.length ≤ qLenMax n := by
        have hql := S.qlen_le x p.1
        simp only [S, slShiftSamplerMachine, QueryTree.maxQueryLen, List.length_cons,
          Nat.max_self, Nat.max_zero] at hql
        dsimp only [qLenMax, ProbOracleMachine.timeBound, q, kFn, mFn, n, S,
          slShiftSamplerMachine] at hql ⊢
        omega
      exact le_trans (N.depth_le q _)
        (le_trans (polyBound_mono_n hq_le)
          (le_trans (hC_le n) (polyBound_mono_cd (by dsimp [cTot]; omega) (le_max_right _ _))))
    qlen_le := fun x r => by
      let n := x.length
      let p := unpairCoins (S.coinBound n) (C n) r
      let q := pairWord x (bitsOfFin (kFn n * mFn n) p.1)
      have hq_le : q.length ≤ qLenMax n := by
        have hql := S.qlen_le x p.1
        simp only [S, slShiftSamplerMachine, QueryTree.maxQueryLen, List.length_cons,
          Nat.max_self, Nat.max_zero] at hql
        dsimp only [qLenMax, ProbOracleMachine.timeBound, q, kFn, mFn, n, S,
          slShiftSamplerMachine] at hql ⊢
        omega
      exact le_trans (N.qlen_le q _)
        (le_trans (polyBound_mono_n hq_le)
          (le_trans (hC_le n) (polyBound_mono_cd (by dsimp [cTot]; omega) (le_max_right _ _))))
  }
  have hSdec := slShiftSampler_decidesRP hM hO
  have hzero : ∀ x, L x = false → accProb compM A x = 0 := by
    intro x hLx
    rw [accProb_eq_zero_iff]
    intro r
    let n := x.length
    let p := unpairCoins (S.coinBound n) (C n) r
    let q := pairWord x (bitsOfFin (kFn n * mFn n) p.1)
    have hS0 := (accProb_eq_zero_iff S (oracleSum A O) x).1 ((hSdec x).2 hLx) p.1
    simp only [evalRun, S, slShiftSamplerMachine, QueryTree.eval, oracleSum] at hS0
    have hOt : O q = true := by
      change (if O q = true then false else true) = false at hS0
      cases hOq : O q with
      | true => rfl
      | false => rw [hOq] at hS0; exact Bool.noConfusion hS0
    have hN0 := (accProb_eq_zero_iff N A q).1 ((hN q).2 (by simp [hOt]))
    exact hN0 _
  have hge : ∀ x, L x = true → (1 / 4 : ℚ) ≤ accProb compM A x := by
    intro x hLx
    let n := x.length
    let goodR1 : Finset (Fin (2 ^ S.coinBound n)) :=
      Finset.univ.filter fun r1 => evalRun S (oracleSum A O) x r1 = true
    have hR1 : (1 / 2 : ℚ) ≤ (goodR1.card : ℚ) / (2 ^ S.coinBound n : ℚ) := (hSdec x).1 hLx
    let goodPairs : Finset (Fin (2 ^ S.coinBound n) × Fin (2 ^ C n)) :=
      Finset.univ.filter fun p => evalRun compM A x (pairCoins (S.coinBound n) (C n) p.1 p.2) = true
    have hbij : accCount compM A x = goodPairs.card := by
      unfold accCount
      refine Finset.card_bij (fun r _ => unpairCoins (S.coinBound n) (C n) r) ?_ ?_ ?_
      · intro r hr
        simp only [goodPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        have hl : pairCoins (S.coinBound n) (C n)
            (unpairCoins (S.coinBound n) (C n) r).1
            (unpairCoins (S.coinBound n) (C n) r).2 = r :=
          (pairCoinsEquiv (S.coinBound n) (C n)).left_inv r
        rwa [hl]
      · intro r₁ _ r₂ _ heq
        have h1 := congrArg (fun p : Fin (2 ^ S.coinBound n) × Fin (2 ^ C n) =>
          pairCoins (S.coinBound n) (C n) p.1 p.2) heq
        have hl1 : pairCoins (S.coinBound n) (C n)
            (unpairCoins (S.coinBound n) (C n) r₁).1
            (unpairCoins (S.coinBound n) (C n) r₁).2 = r₁ :=
          (pairCoinsEquiv (S.coinBound n) (C n)).left_inv r₁
        have hl2 : pairCoins (S.coinBound n) (C n)
            (unpairCoins (S.coinBound n) (C n) r₂).1
            (unpairCoins (S.coinBound n) (C n) r₂).2 = r₂ :=
          (pairCoinsEquiv (S.coinBound n) (C n)).left_inv r₂
        rwa [hl1, hl2] at h1
      · intro p hp
        refine ⟨pairCoins (S.coinBound n) (C n) p.1 p.2, ?_,
          (pairCoinsEquiv (S.coinBound n) (C n)).right_inv p⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    have hfiber : ∀ r1 ∈ goodR1,
        (1 / 2 : ℚ) * (2 ^ C n : ℚ) ≤
          ((Finset.univ.filter fun r2 : Fin (2 ^ C n) =>
            evalRun compM A x (pairCoins (S.coinBound n) (C n) r1 r2) = true).card : ℚ) := by
      intro r1 hr1
      let q := pairWord x (bitsOfFin (kFn n * mFn n) r1)
      have hSt := (Finset.mem_filter.mp hr1).2
      simp only [evalRun, S, slShiftSamplerMachine, QueryTree.eval, oracleSum] at hSt
      have hOf : O q = false := by
        change (if O q = true then false else true) = true at hSt
        cases hOq : O q with
        | false => rfl
        | true => rw [hOq] at hSt; exact Bool.noConfusion hSt
      have hq_le : q.length ≤ qLenMax n := by
        have hql := S.qlen_le x r1
        simp only [S, slShiftSamplerMachine, QueryTree.maxQueryLen, List.length_cons,
          Nat.max_self, Nat.max_zero] at hql
        dsimp only [qLenMax, ProbOracleMachine.timeBound, q, kFn, mFn, n, S,
          slShiftSamplerMachine] at hql ⊢
        omega
      have hcb_le : N.coinBound q.length ≤ C n :=
        le_trans (N.coinBound_le q.length) (polyBound_mono_n hq_le)
      have hNge : (1 / 2 : ℚ) ≤ accProb N A q := (hN q).1 (by simp [hOf])
      have htrunc := prob_truncCoins hcb_le (fun s => evalRun N A q s)
      have hEqSet :
          (Finset.univ.filter fun r2 : Fin (2 ^ C n) =>
            evalRun compM A x (pairCoins (S.coinBound n) (C n) r1 r2) = true) =
          (Finset.univ.filter fun r2 : Fin (2 ^ C n) =>
            evalRun N A q (truncCoins hcb_le r2) = true) := by
        ext r2
        have hunp : unpairCoins (S.coinBound n) (C n)
            (pairCoins (S.coinBound n) (C n) r1 r2) = (r1, r2) :=
          (pairCoinsEquiv (S.coinBound n) (C n)).right_inv (r1, r2)
        have hev_pair : ∀ (p : Fin (2 ^ S.coinBound n) × Fin (2 ^ C n)), p = (r1, r2) →
            ∀ (hcb : N.coinBound (pairWord x (bitsOfFin (kFn n * mFn n) p.1)).length ≤ C n),
              (N.tree (pairWord x (bitsOfFin (kFn n * mFn n) p.1)) (truncCoins hcb p.2)).eval A =
              (N.tree q (truncCoins hcb_le r2)).eval A := by
          rintro ⟨a, b⟩ h
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          intro hcb; rfl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [evalRun, compM]
        rw [hev_pair _ hunp]
      rw [hEqSet]
      have hge' : (1 / 2 : ℚ) ≤
          ((Finset.univ.filter fun r2 : Fin (2 ^ C n) =>
            evalRun N A q (truncCoins hcb_le r2) = true).card : ℚ) / (2 ^ C n : ℚ) := by
        rw [htrunc]; exact hNge
      have hposC : (0 : ℚ) < (2 ^ C n : ℚ) := by positivity
      exact (le_div_iff₀ hposC).1 hge'
    have hsum_le :
        (∑ r1 ∈ goodR1, (Finset.univ.filter fun r2 : Fin (2 ^ C n) =>
          evalRun compM A x (pairCoins (S.coinBound n) (C n) r1 r2) = true).card) ≤
        goodPairs.card := by
      have hbi :
          (goodR1.biUnion fun r1 =>
            (Finset.univ.filter fun r2 : Fin (2 ^ C n) =>
              evalRun compM A x (pairCoins (S.coinBound n) (C n) r1 r2) = true).image
              (fun r2 => (r1, r2))) ⊆ goodPairs := by
        intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨r1, _, hp'⟩
        rcases Finset.mem_image.mp hp' with ⟨r2, hr2, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr2).2⟩
      have hdisj :
          Set.PairwiseDisjoint (↑goodR1 : Set (Fin (2 ^ S.coinBound n)))
            (fun r1 =>
              (Finset.univ.filter fun r2 : Fin (2 ^ C n) =>
                evalRun compM A x (pairCoins (S.coinBound n) (C n) r1 r2) = true).image
                (fun r2 => (r1, r2))) := by
        intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hpa hpb
        rcases Finset.mem_image.mp hpa with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hpb with ⟨_, _, heq⟩
        exact hab (Prod.mk.inj heq).1.symm
      have hcard_bi := Finset.card_biUnion hdisj
      have hcard_img : ∀ r1 ∈ goodR1,
          ((Finset.univ.filter fun r2 : Fin (2 ^ C n) =>
            evalRun compM A x (pairCoins (S.coinBound n) (C n) r1 r2) = true).image
            (fun r2 => (r1, r2))).card =
          (Finset.univ.filter fun r2 : Fin (2 ^ C n) =>
            evalRun compM A x (pairCoins (S.coinBound n) (C n) r1 r2) = true).card := by
        intro r1 _
        exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      calc
        ∑ r1 ∈ goodR1, (Finset.univ.filter fun r2 : Fin (2 ^ C n) =>
            evalRun compM A x (pairCoins (S.coinBound n) (C n) r1 r2) = true).card
            = ∑ r1 ∈ goodR1, ((Finset.univ.filter fun r2 : Fin (2 ^ C n) =>
                evalRun compM A x (pairCoins (S.coinBound n) (C n) r1 r2) = true).image
                (fun r2 => (r1, r2))).card :=
          Finset.sum_congr rfl fun r1 hr1 => (hcard_img r1 hr1).symm
        _ = (goodR1.biUnion fun r1 =>
              (Finset.univ.filter fun r2 : Fin (2 ^ C n) =>
                evalRun compM A x (pairCoins (S.coinBound n) (C n) r1 r2) = true).image
                (fun r2 => (r1, r2))).card := hcard_bi.symm
        _ ≤ goodPairs.card := Finset.card_le_card hbi
    have hgood_ge :
        (goodR1.card : ℚ) * ((1 / 2 : ℚ) * (2 ^ C n : ℚ)) ≤ (goodPairs.card : ℚ) := by
      calc
        (goodR1.card : ℚ) * ((1 / 2 : ℚ) * (2 ^ C n : ℚ))
            = ∑ _r1 ∈ goodR1, ((1 / 2 : ℚ) * (2 ^ C n : ℚ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r1 ∈ goodR1, ((Finset.univ.filter fun r2 : Fin (2 ^ C n) =>
              evalRun compM A x (pairCoins (S.coinBound n) (C n) r1 r2) = true).card : ℚ) :=
            Finset.sum_le_sum hfiber
        _ ≤ (goodPairs.card : ℚ) := by exact_mod_cast hsum_le
    have hpos1 : (0 : ℚ) < (2 ^ S.coinBound n : ℚ) := by positivity
    have hpos2 : (0 : ℚ) < (2 ^ C n : ℚ) := by positivity
    have hR1_mul : (1 / 2 : ℚ) * (2 ^ S.coinBound n : ℚ) ≤ (goodR1.card : ℚ) :=
      (le_div_iff₀ hpos1).1 hR1
    have hpow : (2 ^ (S.coinBound n + C n) : ℚ) = (2 ^ S.coinBound n : ℚ) * (2 ^ C n : ℚ) := by
      rw [pow_add]
    unfold accProb
    rw [hbij]
    change (1 / 4 : ℚ) ≤ (goodPairs.card : ℚ) / (2 ^ (S.coinBound n + C n) : ℚ)
    rw [le_div_iff₀ (by positivity), hpow]
    nlinarith
  change DecidesRP (orAmplify compM 3) A L
  intro x
  rw [orAmplify_accProb]
  constructor
  · intro hLx
    have h14 := hge x hLx
    have h34 : 1 - accProb compM A x ≤ 3 / 4 := by linarith
    have hnn : 0 ≤ 1 - accProb compM A x := by
      have hle1 := accProb_le_one compM A x
      linarith
    have hpow3 : (1 - accProb compM A x) ^ 3 ≤ (3 / 4 : ℚ) ^ 3 :=
      pow_le_pow_left₀ hnn h34 3
    norm_num at hpow3
    linarith
  · intro hLx
    rw [hzero x hLx]
    norm_num

/-- Concrete finite-AST algebra of clocked oracle machines closed under `densityBPP`, auxiliary
oracle querying, complement, Sipser–Lautemann uncovered-point promise verifiers, and `coRP`
shift-sampler composition. -/
inductive ConcreteOracleProg where
  -- The two-sided density verifier `densityBPP`.
  | density : ConcreteOracleProg
  -- The 1-query deterministic auxiliary oracle reader `queryAuxMachine`.
  | queryAux : ConcreteOracleProg
  -- Boolean complement of a machine.
  | complement : ConcreteOracleProg → ConcreteOracleProg
  -- Sipser–Lautemann uncovered-point `PromiseRP` verifier for a `BPP` machine.
  | slUncovered : ConcreteOracleProg → ConcreteOracleProg
  -- `3`-fold amplified composition of `slShiftSamplerMachine` with an `RP` decider.
  | slComposeCoRP : ConcreteOracleProg → ConcreteOracleProg → ConcreteOracleProg

/-- Interpret a `ConcreteOracleProg` syntax tree as a `ProbOracleMachine`. -/
def ConcreteOracleProg.toMachine : ConcreteOracleProg → ProbOracleMachine
  | .density => densityBPP
  | .queryAux => queryAuxMachine
  | .complement p => complementMachine p.toMachine
  | .slUncovered p => slUncoveredVerifier p.toMachine
  | .slComposeCoRP p q => slComposeCoRPMachine p.toMachine q.toMachine

/-- Gödel encoding of `ConcreteOracleProg` into `Nat`. -/
def ConcreteOracleProg.encode : ConcreteOracleProg → Nat
  | .density => 0
  | .queryAux => 1
  | .complement p => 3 * p.encode + 2
  | .slUncovered p => 3 * p.encode + 3
  | .slComposeCoRP p q => 3 * Nat.pair p.encode q.encode + 4

/-- Total decoder inverting `ConcreteOracleProg.encode`. -/
def ConcreteOracleProg.decode : Nat → ConcreteOracleProg
  | 0 => .density
  | 1 => .queryAux
  | n + 2 =>
      let q := n / 3
      match n % 3 with
      | 0 => .complement (decode q)
      | 1 => .slUncovered (decode q)
      | _ =>
          let pr := Nat.unpair q
          .slComposeCoRP (decode pr.1) (decode pr.2)
termination_by n => n
decreasing_by
  · omega
  · omega
  · have h1 := Nat.unpair_left_le (n / 3); omega
  · have h2 := Nat.unpair_right_le (n / 3); omega

/-- `ConcreteOracleProg.decode` is a left inverse to `ConcreteOracleProg.encode`. -/
theorem ConcreteOracleProg.decode_encode : ∀ p : ConcreteOracleProg, decode p.encode = p
  | .density => by rw [encode, decode]
  | .queryAux => by rw [encode, decode]
  | .complement p => by
      have ih := decode_encode p
      change decode (3 * p.encode + 2) = .complement p
      rw [decode]
      have hdiv : (3 * p.encode) / 3 = p.encode := by omega
      have hmod : (3 * p.encode) % 3 = 0 := by omega
      simp [hdiv, hmod, ih]
  | .slUncovered p => by
      have ih := decode_encode p
      change decode ((3 * p.encode + 1) + 2) = .slUncovered p
      rw [decode]
      have hdiv : (3 * p.encode + 1) / 3 = p.encode := by omega
      have hmod : (3 * p.encode + 1) % 3 = 1 := by omega
      simp [hdiv, hmod, ih]
  | .slComposeCoRP p q => by
      have ihp := decode_encode p
      have ihq := decode_encode q
      change decode ((3 * Nat.pair p.encode q.encode + 2) + 2) = .slComposeCoRP p q
      rw [decode]
      have hdiv : (3 * Nat.pair p.encode q.encode + 2) / 3 = Nat.pair p.encode q.encode := by omega
      have hmod : (3 * Nat.pair p.encode q.encode + 2) % 3 = 2 := by omega
      simp [hdiv, hmod, Nat.unpair_pair, ihp, ihq]

/-- Concrete, zero-hypothesis countable `UniformOracleModel` generated by `ConcreteOracleProg`. -/
def concreteOracleModel : UniformOracleModel where
  enum := fun n => (ConcreteOracleProg.decode n).toMachine
  densityIdx := 0
  density_eq := by rw [ConcreteOracleProg.decode]; rfl

/-- Helper: every `ConcreteOracleProg` appears in `concreteOracleModel.enum` at index `p.encode`. -/
theorem concreteOracleModel_enum_encode (p : ConcreteOracleProg) :
    concreteOracleModel.enum p.encode = p.toMachine := by
  simp [concreteOracleModel, ConcreteOracleProg.decode_encode]

/-- In `concreteOracleModel`, `InUniformRP` embeds into `InUniformP_RP` via `queryAuxMachine`. -/
theorem concrete_inUniformRP_imp_inUniformP_RP {A : Oracle} {L : Language}
    (h : InUniformRP concreteOracleModel A L) :
    InUniformP_RP concreteOracleModel A L :=
  ⟨L, h, ConcreteOracleProg.queryAux.encode, by
    rw [concreteOracleModel_enum_encode]
    exact queryAuxMachine_decidesDet A L⟩

/-- In `concreteOracleModel`, if `PromiseRP^A ⊆ coRP^A`, then `BPP^A ⊆ RP^A`. -/
theorem concrete_promiseRP_in_coRP_imp_bpp_subset_rp {A : Oracle} {L : Language}
    (hPR : UniformPromiseRPInCoRP concreteOracleModel A)
    (hL : InUniformBPP concreteOracleModel A L) :
    InUniformRP concreteOracleModel A L := by
  rcases hL with ⟨iM, hM⟩
  let pM := ConcreteOracleProg.decode iM
  have hM' : DecidesBPP pM.toMachine A L := by simpa [pM, concreteOracleModel] using hM
  have hProm : InUniformPromiseRP concreteOracleModel A (slUncoveredPromise pM.toMachine A) := by
    refine ⟨(ConcreteOracleProg.slUncovered pM).encode, ?_⟩
    rw [concreteOracleModel_enum_encode]
    dsimp only [ConcreteOracleProg.toMachine]
    exact ⟨fun w hw => by
      rcases hw with ⟨x, shiftsFlat, rfl, hge⟩
      rw [accProb_slUncoveredVerifier]; exact hge,
      fun w hw => by
        rcases hw with ⟨x, shiftsFlat, rfl, hcov⟩
        rw [accProb_slUncoveredVerifier]
        have hempty :
            (Finset.univ.filter fun y : Fin (2 ^ slAmpCoinLen (pM.toMachine.coinBound x.length)) =>
              isCoveredAt (slAmpCoinLen (pM.toMachine.coinBound x.length))
                (slShiftCount (pM.toMachine.coinBound x.length))
                (fun z => evalRun (slAmplifiedMachine pM.toMachine) A x (z.cast (by simp)))
                (coinSlice _ _ shiftsFlat) y = false) = ∅ := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          have ht : isCoveredAt (slAmpCoinLen (pM.toMachine.coinBound x.length))
              (slShiftCount (pM.toMachine.coinBound x.length))
              (fun z => evalRun (slAmplifiedMachine pM.toMachine) A x (z.cast (by simp)))
              (coinSlice _ _ shiftsFlat) y = true :=
            (isCoveredAt_eq_true_iff _ _ _ _ _).2 (hcov y)
          rw [ht]; decide
        rw [hempty]; simp⟩
  rcases hPR _ hProm with ⟨O, hO, ⟨iO, hCoRP⟩⟩
  let pO := ConcreteOracleProg.decode iO
  have hCoRP' : DecidesCoRP pO.toMachine A O := by simpa [pO, concreteOracleModel] using hCoRP
  have hRP_notO : DecidesRP (ConcreteOracleProg.complement pO).toMachine A (fun w => !(O w)) := by
    intro w
    have hc := hCoRP' w
    simp only [ConcreteOracleProg.toMachine, accProb_complement]
    constructor
    · intro hnot
      have hOf : O w = false := by cases hOw : O w <;> simp [hOw] at hnot ⊢
      have hle := hc.2 hOf
      linarith
    · intro hnot
      have hOt : O w = true := by cases hOw : O w <;> simp [hOw] at hnot ⊢
      have h1 := hc.1 hOt
      linarith
  refine ⟨(ConcreteOracleProg.slComposeCoRP pM (.complement pO)).encode, ?_⟩
  rw [concreteOracleModel_enum_encode]
  exact slComposeCoRPMachine_decidesRP hM' hO hRP_notO

/-- **Concrete Zero-Hypothesis Theorem 2 (`∃ A, BPP^A ⊄ RP^A ∪ coRP^A`):**
unconditional instantiation of `bf99_oracle_bpp_not_in_rp_cup_corp` on `concreteOracleModel`. -/
theorem bf99_concrete_oracle_bpp_not_in_rp_cup_corp :
    ∃ A : Oracle, ∃ L : Language,
      InUniformBPP concreteOracleModel A L ∧
      ¬ InUniformRP concreteOracleModel A L ∧
      ¬ InUniformCoRP concreteOracleModel A L :=
  bf99_oracle_bpp_not_in_rp_cup_corp concreteOracleModel

/-- **Concrete Zero-Hypothesis Theorem 3 (`∃ B, BPP^B ⊄ P^{RP^B}`):**
unconditional instantiation of `bf99_oracle_bpp_not_in_p_rp` on `concreteOracleModel`. -/
theorem bf99_concrete_oracle_bpp_not_in_p_rp :
    ∃ B : Oracle, ∃ L : Language,
      InUniformBPP concreteOracleModel B L ∧ ¬ InUniformP_RP concreteOracleModel B L :=
  bf99_oracle_bpp_not_in_p_rp concreteOracleModel

/-- **Buhrman–Fortnow (1999) Promise-vs-Language Dichotomy (`bf99_promise_vs_language_rp_gap`):**
exhibits a single oracle `B` witnessing the exact separation between promise-class `PromiseRP`
oracles and total-language `RP` oracles:
1. Relativizing upper bound (M2): EVERY `BPP^B` language lies in `RP^{PromiseRP^B}` and `ZPP^{NP^B}`.
2. Language-oracle lower bound (M3): there is a `BPP^B` language outside `P^{RP^B}`, hence also
   outside `RP^B`, `ZPP^B`, and `P^B`.
3. Promise-collapse obstruction: neither `PromiseRP^B ⊆ P^B` nor `PromiseRP^B ⊆ coRP^B` holds
   relative to `B` in `concreteOracleModel` (since either would force `BPP^B ⊆ RP^B ⊆ P^{RP^B}`). -/
theorem bf99_promise_vs_language_rp_gap :
    ∃ B : Oracle,
      (∀ L : Language, InUniformBPP concreteOracleModel B L →
        InRP_PromiseRP B L ∧ InZPP_NP B L) ∧
      (∃ L : Language,
        InUniformBPP concreteOracleModel B L ∧
        ¬ InUniformP_RP concreteOracleModel B L ∧
        ¬ InUniformRP concreteOracleModel B L ∧
        ¬ InUniformZPP concreteOracleModel B L ∧
        ¬ InUniformP concreteOracleModel B L) ∧
      ¬ UniformPromiseRPInP concreteOracleModel B ∧
      ¬ UniformPromiseRPInCoRP concreteOracleModel B := by
  rcases bf99_concrete_oracle_bpp_not_in_p_rp with ⟨B, L, hBPP, hnotPRP⟩
  have hnotRP : ¬ InUniformRP concreteOracleModel B L := fun hRP =>
    hnotPRP (concrete_inUniformRP_imp_inUniformP_RP hRP)
  have hnotZPP : ¬ InUniformZPP concreteOracleModel B L := fun hZPP => hnotRP hZPP.1
  have hnotP : ¬ InUniformP concreteOracleModel B L := by
    rintro ⟨iP, hP⟩
    apply hnotRP
    refine ⟨iP, fun x => ?_⟩
    have hx := hP.2 x
    constructor
    · intro ht; rw [ht] at hx; simp only [↓reduceIte] at hx; linarith
    · intro hf; rw [hf] at hx; simp only [Bool.false_eq_true, ↓reduceIte] at hx; exact hx
  have hnotPromCoRP : ¬ UniformPromiseRPInCoRP concreteOracleModel B := fun hPR =>
    hnotRP (concrete_promiseRP_in_coRP_imp_bpp_subset_rp hPR hBPP)
  have hnotPromP : ¬ UniformPromiseRPInP concreteOracleModel B := fun hPR =>
    hnotPromCoRP (uniformPromiseRPInP_imp_inCoRP hPR)
  refine ⟨B, fun L' hL' => ?_, ⟨L, hBPP, hnotPRP, hnotRP, hnotZPP, hnotP⟩, hnotPromP, hnotPromCoRP⟩
  have hBPP' : InBPP B L' := inUniformBPP_imp_inBPP hL'
  exact ⟨bf99_bpp_subset_rp_promise_rp hBPP', bf99_bpp_subset_zpp_np hBPP'⟩

end PNP.BF99ProbabilisticErrorGapTheorem
