/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.WeakPigeonholeTFNPSubclasses
import PNP.APC1RandomizedComplexity

/-!
# `APC₁` `dWPHP` Witnessing Core and Half-Dense Randomized Bounds

This module formalizes the core bounded-arithmetic `dWPHP` realization and `∀Σ₁ᵇ`-witnessing
theorems of Jeřábek (*Dual weak pigeonhole principle, Boolean complexity, and derandomization*,
*APAL* 129(1–3):1–37, 2004; *Approximate counting in bounded arithmetic*, *J. Symbolic Logic*
72(3):959–993, 2007; *Approximate counting by hashing in bounded arithmetic*, *APAL*
147(1–2):83–104, 2007):

1. **Syntactic `APC₁` Realization of `rWPHP` & Half-Dense `dWPHP` Avoidance:**
   - Bridges `PV1RWPHPInstance` into `APC1Proof` (`apc1_proves_rwphpInstance`).
   - Proves choice-free (`[propext, Quot.sound]`) finite counting bounds showing that for every
     `2 * a ≤ b` (`0 < b`), at least half of `[0, b)` avoids `range(f : [0, a) → [0, b))`
     (`dwphp_avoided_dense_half`), yielding exponential `RP`/`BPP` error amplification
     (`dwphp_amplified_bad_tuples_bound`).
2. **`APC₁` `∀Σ₁ᵇ`-Witnessing via Adaptive `dWPHP` Query Trees (`apc1_sigma1b_witnessed_by_dwphp`):**
   - Defines `DWPHPQueryTree`, proving totality (`dwphpQueryTree_total`), candidate-section
     reduction to `sWPHP`/`rWPHP` failures (`dwphpQueryTree_with_sections_sound`), and syntactic
     witness extraction from `APC1WitnessProof` (which embeds directly into `APC1Proof`).

Note: `cslib-frontier` (`Computability/Complexity/Classes/PH/SipserLautemann.lean`,
`Computability/Complexity/RangeAvoidance.lean`) formalizes standard-model Sipser–Lautemann and
range avoidance; here we formalize bounded-arithmetic sequent witnessing and finite avoidance.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.APC1WitnessingCore

open PNP.PV1BoundedArithmetic
open PNP.KPTStudentTeacherAndT12PLS
open PNP.TFNPBoundedArithLattice
open PNP.APC1ApproxCounting
open PNP.APC1RandomizedComplexity
open PNP.WeakPigeonholeTFNPSubclasses

/-! ## Section 1: `APC₁` `rWPHP` Realization & Half-Dense `dWPHP` Probabilistic Bounds -/

/-- Pure `PV₁` term for the small domain size `2^M` (`M = |lenParam| + 1`) of a `PV1RWPHPInstance`. -/
def rwphpSmallSizeTerm {ctx : Nat} (I : PV1RWPHPInstance ctx) : PV1Term false ctx :=
  twoPowTerm (s1Term I.lenParam)

/-- Evaluating `rwphpSmallSizeTerm I` yields `I.codBound + 1 = 2^(|lenParam| + 1) ≥ 2`. -/
theorem eval_rwphpSmallSizeTerm {ctx : Nat} (I : PV1RWPHPInstance ctx)
    (ρ : Fin ctx → Nat) :
    evalTermPure ρ (rwphpSmallSizeTerm I) = evalTermPure ρ I.codBound + 1 ∧
      2 ≤ evalTermPure ρ (rwphpSmallSizeTerm I) := by
  have hs1 : evalTermPure ρ (s1Term I.lenParam) = 2 * evalTermPure ρ I.lenParam + 1 :=
    evalTermPure_s1Term ρ I.lenParam
  have hpow : evalTermPure ρ (rwphpSmallSizeTerm I) =
      2 ^ (bitLen (evalTermPure ρ I.lenParam) + 1) := by
    change evalTerm defaultOracleFamily ρ (twoPowTerm (s1Term I.lenParam)) = _
    rw [evalTerm_twoPowTerm]
    change 2 ^ bitLen (evalTermPure ρ (s1Term I.lenParam)) = _
    rw [hs1, bitLen_s1]
  have hcod : evalTermPure ρ I.codBound = 2 ^ (bitLen (evalTermPure ρ I.lenParam) + 1) - 1 := by
    simp only [PV1RWPHPInstance.codBound, evalTermPure_onesLenTerm, evalTermPure_s1Term,
      bitLen_s1, onesWord]
  have hge1 : 1 ≤ bitLen (evalTermPure ρ I.lenParam) + 1 := Nat.le_add_left 1 _
  have h2 : 2 ≤ 2 ^ (bitLen (evalTermPure ρ I.lenParam) + 1) := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega) hge1
  exact ⟨by omega, hpow ▸ h2⟩

/-- Syntactic `APC₁` derivation of the retraction weak pigeonhole formula for `I : PV1RWPHPInstance`
(`rwphpForm (rwphpSmallSizeTerm I) I.fFn I.gFn`) under `rwphpSmallSizeTerm I ≠ 0`. -/
theorem apc1_proves_rwphpInstance {ctx : Nat} (I : PV1RWPHPInstance ctx)
    {Γ Δ : List (BussS12Witnessing.BussForm ctx)}
    (hne : .neg (.eq (rwphpSmallSizeTerm I) zeroTerm) ∈ Γ)
    (hgoal : rwphpForm (rwphpSmallSizeTerm I) I.fFn I.gFn ∈ Δ) : APC1Proof Γ Δ :=
  apc1_proves_retraction_wphp (rwphpSmallSizeTerm I) I.fFn I.gFn hne hgoal

/-- Any witness `y` satisfying `rwphpForm (rwphpSmallSizeTerm I) I.fFn I.gFn` yields a valid
`PV1RWPHPInstance` solution `I.IsSolution ρ y`. -/
theorem rwphpInstance_sol_of_sat_rwphpForm {ctx : Nat} (I : PV1RWPHPInstance ctx)
    (ρ : Fin ctx → Nat)
    (hsat : BussS12Witnessing.Sat ρ (rwphpForm (rwphpSmallSizeTerm I) I.fFn I.gFn)) :
    ∃ y : Nat, I.IsSolution ρ y := by
  simp only [rwphpForm, rwphpMatrix, BussS12Witnessing.Sat] at hsat
  rcases hsat with ⟨y, _, hyLt, himp⟩
  have hyLt' : y < evalTermPure ρ (s0Term (rwphpSmallSizeTerm I)) := by
    change ¬ evalTermPure (consEnv y ρ) ((s0Term (rwphpSmallSizeTerm I)).rename Fin.succ) ≤
        evalTermPure (consEnv y ρ) (.var 0) at hyLt
    simp only [evalTermPure_var, evalTermPure_weaken, consEnv_zero] at hyLt
    omega
  rw [evalTermPure_s0Term] at hyLt'
  obtain ⟨hsz, _⟩ := eval_rwphpSmallSizeTerm I ρ
  have hdom : evalTermPure ρ I.domBound + 1 =
      2 ^ (2 * (bitLen (evalTermPure ρ I.lenParam) + 1)) := by
    simp only [PV1RWPHPInstance.domBound, evalTermPure_ones2LenTerm, evalTermPure_s1Term,
      bitLen_s1, onesWord]
    have hp : 1 ≤ 2 ^ (2 * (bitLen (evalTermPure ρ I.lenParam) + 1)) := Nat.one_le_two_pow
    omega
  have hszPow : evalTermPure ρ (rwphpSmallSizeTerm I) =
      2 ^ (bitLen (evalTermPure ρ I.lenParam) + 1) := by
    have hcod : evalTermPure ρ I.codBound = 2 ^ (bitLen (evalTermPure ρ I.lenParam) + 1) - 1 := by
      simp only [PV1RWPHPInstance.codBound, evalTermPure_onesLenTerm, evalTermPure_s1Term,
        bitLen_s1, onesWord]
    have hp : 1 ≤ 2 ^ (bitLen (evalTermPure ρ I.lenParam) + 1) := Nat.one_le_two_pow
    omega
  have h2le : 2 * evalTermPure ρ (rwphpSmallSizeTerm I) ≤ evalTermPure ρ I.domBound + 1 := by
    rw [hszPow, hdom]
    set k := bitLen (evalTermPure ρ I.lenParam) + 1
    have hk : 1 ≤ k := Nat.le_add_left 1 _
    rw [Nat.mul_comm 2 (2 ^ k), ← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hgLt : evalTermPure (consEnv y ρ) I.gFn < evalTermPure ρ (rwphpSmallSizeTerm I) := by
    have hgLe : evalTermPure (consEnv y ρ) I.gFn ≤ evalTermPure ρ I.codBound := by
      simp only [PV1RWPHPInstance.gFn, evalTermPure_minTerm, evalTermPure_weaken]
      exact Nat.min_le_right _ _
    omega
  have himp' : evalTermPure (consEnv y ρ) I.gFn < evalTermPure ρ (rwphpSmallSizeTerm I) →
      evalTermPure (consEnv y ρ) (I.fFn.subst (substZeroInPlace I.gFn)) ≠ y := by
    change (¬ evalTermPure (consEnv y ρ) ((rwphpSmallSizeTerm I).rename Fin.succ) ≤
        evalTermPure (consEnv y ρ) I.gFn) →
      evalTermPure (consEnv y ρ) (I.fFn.subst (substZeroInPlace I.gFn)) ≠
        evalTermPure (consEnv y ρ) (.var 0) at himp
    simp only [evalTermPure_weaken, evalTermPure_var, consEnv_zero] at himp
    intro hlt; exact himp (by omega)
  have hneq := himp' hgLt
  have hfEq : evalTermPure (consEnv y ρ) (I.fFn.subst (substZeroInPlace I.gFn)) =
      evalTermPure (consEnv (evalTermPure (consEnv y ρ) I.gFn) ρ) I.fFn := by
    rw [evalTermPure_subst]
    congr 1; funext i; cases i using Fin.cases <;> rfl
  rw [hfEq] at hneq
  exact ⟨y, by omega, hneq⟩

/-- Decidable `Finset` of avoided points in `[0, b)` for `f : Nat → Nat` on domain `[0, a)`. -/
def avoidedFinset (a b : Nat) (f : Nat → Nat) : Finset (Fin b) :=
  Finset.univ.filter fun y => decide (∀ x < a, f x ≠ y.val)

/-- Membership in `avoidedFinset a b f` characterizes `DWPHPWitness f a b y.val`. -/
theorem mem_avoidedFinset_iff {a b : Nat} {f : Nat → Nat} {y : Fin b} :
    y ∈ avoidedFinset a b f ↔ DWPHPWitness f a b y.val := by
  simp only [avoidedFinset, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
    DWPHPWitness]
  exact ⟨fun h => ⟨y.isLt, h⟩, fun h => h.2⟩

/-- **Choice-Free Half-Density Counting Bound (`dwphp_avoided_dense_half`, `[propext, Quot.sound]`):**
For any map `f : Nat → Nat` and bounds `0 < b` with `2 * a ≤ b`, at least `b - a ≥ b / 2` points
in `Fin b` avoid `f([0, a))`: concretely `b ≤ 2 * (avoidedFinset a b f).card`. -/
theorem dwphp_avoided_dense_half (a b : Nat) (hb : 0 < b) (hab : 2 * a ≤ b) (f : Nat → Nat) :
    b ≤ 2 * (avoidedFinset a b f).card := by
  let clamp : Fin a → Fin b := fun x =>
    if h : f x.val < b then ⟨f x.val, h⟩ else ⟨0, hb⟩
  have hsub : (avoidedFinset a b f)ᶜ ⊆ Finset.univ.image clamp := by
    intro y hy
    simp only [Finset.mem_compl, mem_avoidedFinset_iff, DWPHPWitness, not_and, not_forall,
      Classical.not_not] at hy
    obtain ⟨x, hxlt, hfx⟩ : ∃ x < a, f x = y.val := by
      rcases hy y.isLt with ⟨x, hxlt, hfx⟩
      exact ⟨x, hxlt, hfx⟩
    refine Finset.mem_image.mpr ⟨⟨x, hxlt⟩, Finset.mem_univ _, ?_⟩
    dsimp only [clamp]
    rw [dite_eq_left (hfx ▸ y.isLt)]
    exact Fin.ext hfx
  have hcompl : (avoidedFinset a b f)ᶜ.card ≤ a := by
    calc (avoidedFinset a b f)ᶜ.card
        ≤ (Finset.univ.image clamp).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin a)).card := Finset.card_image_le
      _ = a := Fintype.card_fin a
  have hsum : (avoidedFinset a b f).card + (avoidedFinset a b f)ᶜ.card = b := by
    simpa only [Fintype.card_fin] using Finset.card_add_card_compl (avoidedFinset a b f)
  omega

/-- Decidable `Bool` predicate checking whether `y : Fin b` avoids `f([0, a))`. -/
def isAvoidedBool (a b : Nat) (f : Nat → Nat) (y : Fin b) : Bool :=
  decide (∀ x < a, f x ≠ y.val)

/-- Failure predicate (hit by `f([0, a))`) on `Fin b`. -/
def isHitBool (a b : Nat) (f : Nat → Nat) (y : Fin b) : Bool :=
  !(isAvoidedBool a b f y)

/-- The failure set `acceptSet (isHitBool a b f)` is exactly `(avoidedFinset a b f)ᶜ`. -/
theorem acceptSet_isHitBool_eq (a b : Nat) (f : Nat → Nat) :
    acceptSet (isHitBool a b f) = (avoidedFinset a b f)ᶜ := by
  ext y
  simp only [mem_acceptSet, Finset.mem_compl, mem_avoidedFinset_iff, isHitBool, isAvoidedBool,
    Bool.not_eq_true', decide_eq_false_iff_not, DWPHPWitness]
  constructor
  · intro h hdw; exact h hdw.2
  · intro h; exact fun hall => h ⟨y.isLt, hall⟩

/-- **Exponentially Small Error Set Under `t`-Fold Repetition (`dwphp_amplified_bad_tuples_bound`):**
Sampling `t` independent candidate codomain elements `rs : Fin t → Fin b` (for `0 < b`, `2 * a ≤ b`)
fails to find an avoided point (`∀ i, isHitBool a b f (rs i)`) on at most `2^(-t)` of tuples:
`2 ^ t * (manyBad (acceptSet (isHitBool a b f)) t t).card ≤ Fintype.card (Fin t → Fin b)`. -/
theorem dwphp_amplified_bad_tuples_bound (a b t : Nat) (hb : 0 < b) (hab : 2 * a ≤ b)
    (f : Nat → Nat) :
    2 ^ t * (Finset.univ.filter (fun rs : Fin t → Fin b =>
      ∀ i : Fin t, isHitBool a b f (rs i) = true)).card ≤
      Fintype.card (Fin t → Fin b) := by
  let B := acceptSet (isHitBool a b f)
  have hB : 2 * B.card ≤ Fintype.card (Fin b) := by
    have hd := dwphp_avoided_dense_half a b hb hab f
    have hsum := Finset.card_add_card_compl (avoidedFinset a b f)
    rw [← acceptSet_isHitBool_eq a b f] at hsum
    change (avoidedFinset a b f).card + B.card = Fintype.card (Fin b) at hsum
    rw [Fintype.card_fin] at hsum ⊢
    omega
  let S : Finset (Fin t → Fin b) :=
    Finset.univ.filter fun rs => ∀ i : Fin t, rs i ∈ B
  have hfilt : (Finset.univ.filter fun rs : Fin t → Fin b =>
      ∀ i : Fin t, isHitBool a b f (rs i) = true) = S := by
    ext rs
    simp only [S, B, Finset.mem_filter, Finset.mem_univ, true_and, mem_acceptSet]
  rw [hfilt]
  have hpi : S = Fintype.piFinset (fun _ : Fin t => B) := by
    ext rs
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
  rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, ← Nat.mul_pow]
  rw [Fintype.card_fin] at hB
  simp only [Fintype.card_fin]
  exact Nat.pow_le_pow_left hB t

/-- Every `PV1DWPHPInstance` satisfies the `2 * a ≤ b` half-density condition (`0 < b`), giving a
sound randomized sampler `dwphpSampler` succeeding with probability `≥ 1 - 2^(-t)`. -/
theorem dwphpInstance_avoided_half_dense {ctx : Nat} (I : PV1DWPHPInstance ctx)
    (ρ : Fin ctx → Nat) :
    let a := evalTermPure ρ I.domBound + 1
    let b := evalTermPure ρ I.codBound + 1
    let f := fun x => evalTermPure (consEnv x ρ) I.fn
    0 < b ∧ 2 * a ≤ b ∧ b ≤ 2 * (avoidedFinset a b f).card := by
  intro a b f
  have ha : a = 2 ^ (bitLen (evalTermPure ρ I.lenParam) + 1) := by
    simp only [a, PV1DWPHPInstance.domBound, evalTermPure_onesLenTerm, evalTermPure_s1Term,
      bitLen_s1, onesWord]
    have hp : 1 ≤ 2 ^ (bitLen (evalTermPure ρ I.lenParam) + 1) := Nat.one_le_two_pow
    omega
  have hb : b = 2 ^ (bitLen (evalTermPure ρ I.lenParam) + 2) := by
    have hs11 : bitLen (evalTermPure ρ (s1Term (s1Term I.lenParam))) =
        bitLen (evalTermPure ρ I.lenParam) + 2 := by
      rw [evalTermPure_s1Term, bitLen_s1, evalTermPure_s1Term, bitLen_s1]
    simp only [b, PV1DWPHPInstance.codBound, evalTermPure_onesLenTerm, hs11, onesWord]
    have hp : 1 ≤ 2 ^ (bitLen (evalTermPure ρ I.lenParam) + 2) := Nat.one_le_two_pow
    omega
  have hbpos : 0 < b := by rw [hb]; exact Nat.two_pow_pos _
  have h2ab : 2 * a ≤ b := by
    rw [ha, hb, Nat.pow_succ, Nat.mul_comm]
    exact Nat.le_refl _
  exact ⟨hbpos, h2ab, dwphp_avoided_dense_half a b hbpos h2ab f⟩

/-! ## Section 2: `APC₁` Witnessing via `dWPHP` Query Trees (`apc1_sigma1b_witnessed_by_dwphp`) -/

/-- Adaptive `PV₁` oracle query tree with `dWPHP` oracle calls `(a, f) ↦ y` returning any avoided
element `y < 2 * a` satisfying `∀ x < a, f(x) ≠ y` whenever `a > 0`. -/
inductive DWPHPQueryTree : Nat → Type
  | leaf {ctx : Nat} (out : PV1Term false ctx) : DWPHPQueryTree ctx
  | branch {ctx : Nat} (c : PV1SharpFormula ctx) (t e : DWPHPQueryTree ctx) : DWPHPQueryTree ctx
  | askDWPHP {ctx : Nat} (a : PV1Term false ctx) (f : PV1Term false (ctx + 1))
      (cont : DWPHPQueryTree (ctx + 1)) : DWPHPQueryTree ctx

/-- Maximum number of `dWPHP` oracle queries along any branch of a `DWPHPQueryTree`. -/
def DWPHPQueryTree.maxQueries : {ctx : Nat} → DWPHPQueryTree ctx → Nat
  | _, .leaf _ => 0
  | _, .branch _ t e => Nat.max t.maxQueries e.maxQueries
  | _, .askDWPHP _ _ cont => cont.maxQueries + 1

/-- Rename free variables in a `DWPHPQueryTree`. -/
def DWPHPQueryTree.rename :
    {ctx₁ ctx₂ : Nat} → (Fin ctx₁ → Fin ctx₂) → DWPHPQueryTree ctx₁ → DWPHPQueryTree ctx₂
  | _, _, r, .leaf out => .leaf (out.rename r)
  | _, _, r, .branch c t e => .branch (c.rename r) (t.rename r) (e.rename r)
  | _, _, r, .askDWPHP a f cont =>
      .askDWPHP (a.rename r) (f.rename (liftRen r)) (cont.rename (liftRen r))

/-- `rename` preserves `maxQueries`. -/
@[simp] theorem DWPHPQueryTree.maxQueries_rename :
    ∀ {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (T : DWPHPQueryTree ctx₁),
      (T.rename r).maxQueries = T.maxQueries
  | _, _, _, .leaf _ => rfl
  | _, _, r, .branch _ t e => by
      simp only [DWPHPQueryTree.rename, DWPHPQueryTree.maxQueries,
        DWPHPQueryTree.maxQueries_rename r t, DWPHPQueryTree.maxQueries_rename r e]
  | _, _, r, .askDWPHP _ _ cont => by
      simp only [DWPHPQueryTree.rename, DWPHPQueryTree.maxQueries,
        DWPHPQueryTree.maxQueries_rename (liftRen r) cont]

/-- Substitute `PV₁` terms into a `DWPHPQueryTree`. -/
def DWPHPQueryTree.subst :
    {ctx₁ ctx₂ : Nat} → (Fin ctx₁ → PV1Term false ctx₂) → DWPHPQueryTree ctx₁ → DWPHPQueryTree ctx₂
  | _, _, σ, .leaf out => .leaf (out.subst σ)
  | _, _, σ, .branch c t e => .branch (c.subst σ) (t.subst σ) (e.subst σ)
  | _, _, σ, .askDWPHP a f cont =>
      .askDWPHP (a.subst σ) (f.subst (liftSubst σ)) (cont.subst (liftSubst σ))

/-- `subst` preserves `maxQueries`. -/
@[simp] theorem DWPHPQueryTree.maxQueries_subst :
    ∀ {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂) (T : DWPHPQueryTree ctx₁),
      (T.subst σ).maxQueries = T.maxQueries
  | _, _, _, .leaf _ => rfl
  | _, _, σ, .branch _ t e => by
      simp only [DWPHPQueryTree.subst, DWPHPQueryTree.maxQueries,
        DWPHPQueryTree.maxQueries_subst σ t, DWPHPQueryTree.maxQueries_subst σ e]
  | _, _, σ, .askDWPHP _ _ cont => by
      simp only [DWPHPQueryTree.subst, DWPHPQueryTree.maxQueries,
        DWPHPQueryTree.maxQueries_subst (liftSubst σ) cont]

/-- Apply a `PV₁` post-processing term `g` (`slot 0 = leaf output`) to every leaf. -/
def DWPHPQueryTree.mapOut {ctx : Nat} (g : PV1Term false (ctx + 1)) :
    DWPHPQueryTree ctx → DWPHPQueryTree ctx
  | .leaf out => .leaf (g.subst (substOne out))
  | .branch c t e => .branch c (t.mapOut g) (e.mapOut g)
  | .askDWPHP a f cont => .askDWPHP a f (cont.mapOut (g.rename (liftRen Fin.succ)))

/-- `mapOut` preserves `maxQueries`. -/
@[simp] theorem DWPHPQueryTree.maxQueries_mapOut :
    ∀ {ctx : Nat} (g : PV1Term false (ctx + 1)) (T : DWPHPQueryTree ctx),
      (T.mapOut g).maxQueries = T.maxQueries
  | _, _, .leaf _ => rfl
  | _, g, .branch _ t e => by
      simp only [DWPHPQueryTree.mapOut, DWPHPQueryTree.maxQueries,
        DWPHPQueryTree.maxQueries_mapOut g t, DWPHPQueryTree.maxQueries_mapOut g e]
  | _, g, .askDWPHP _ _ cont => by
      simp only [DWPHPQueryTree.mapOut, DWPHPQueryTree.maxQueries,
        DWPHPQueryTree.maxQueries_mapOut (g.rename (liftRen Fin.succ)) cont]

/-- Sequential composition (`bind`) of a `DWPHPQueryTree` with a continuation in `ctx + 1`. -/
def DWPHPQueryTree.bind :
    {ctx : Nat} → DWPHPQueryTree ctx → DWPHPQueryTree (ctx + 1) → DWPHPQueryTree ctx
  | _, .leaf out, k => k.subst (substOne out)
  | _, .branch c t e, k => .branch c (t.bind k) (e.bind k)
  | _, .askDWPHP a f cont, k => .askDWPHP a f (cont.bind (k.rename (liftRen Fin.succ)))

/-- Query depth of `T.bind k` is bounded by `T.maxQueries + k.maxQueries`. -/
theorem DWPHPQueryTree.maxQueries_bind :
    ∀ {ctx : Nat} (T : DWPHPQueryTree ctx) (k : DWPHPQueryTree (ctx + 1)),
      (T.bind k).maxQueries ≤ T.maxQueries + k.maxQueries
  | _, .leaf out, k => by
      simp only [DWPHPQueryTree.bind, DWPHPQueryTree.maxQueries_subst, DWPHPQueryTree.maxQueries,
        Nat.zero_add, Nat.le_refl]
  | _, .branch c t e, k => by
      have h1 := DWPHPQueryTree.maxQueries_bind t k
      have h2 := DWPHPQueryTree.maxQueries_bind e k
      simp only [DWPHPQueryTree.bind, DWPHPQueryTree.maxQueries]
      exact Nat.max_le.mpr
        ⟨h1.trans (Nat.add_le_add_right (Nat.le_max_left _ _) _),
         h2.trans (Nat.add_le_add_right (Nat.le_max_right _ _) _)⟩
  | _, .askDWPHP a f cont, k => by
      have h1 := DWPHPQueryTree.maxQueries_bind cont (k.rename (liftRen Fin.succ))
      rw [DWPHPQueryTree.maxQueries_rename] at h1
      simp only [DWPHPQueryTree.bind, DWPHPQueryTree.maxQueries]
      omega

/-- Relational oracle semantics for `DWPHPQueryTree`: whenever `askDWPHP a f cont` queries `a(ρ)`,
if `eval a = 0` it passes `y = 0`, otherwise it may return ANY `y < 2 * eval a` avoiding `f([0, a))`. -/
inductive DWPHPQueryTree.RelEval :
    {ctx : Nat} → DWPHPQueryTree ctx → (Fin ctx → Nat) → Nat → Prop
  | leaf {ctx : Nat} (out : PV1Term false ctx) (ρ : Fin ctx → Nat) :
      DWPHPQueryTree.RelEval (.leaf out) ρ (evalTermPure ρ out)
  | branchTrue {ctx : Nat} {c : PV1SharpFormula ctx} {t e : DWPHPQueryTree ctx}
      {ρ : Fin ctx → Nat} {y : Nat} :
      evalSharp ρ c = true → t.RelEval ρ y → DWPHPQueryTree.RelEval (.branch c t e) ρ y
  | branchFalse {ctx : Nat} {c : PV1SharpFormula ctx} {t e : DWPHPQueryTree ctx}
      {ρ : Fin ctx → Nat} {y : Nat} :
      evalSharp ρ c = false → e.RelEval ρ y → DWPHPQueryTree.RelEval (.branch c t e) ρ y
  | askZero {ctx : Nat} {a : PV1Term false ctx} {f : PV1Term false (ctx + 1)}
      {cont : DWPHPQueryTree (ctx + 1)} {ρ : Fin ctx → Nat} {z : Nat} :
      evalTermPure ρ a = 0 → cont.RelEval (consEnv 0 ρ) z →
      DWPHPQueryTree.RelEval (.askDWPHP a f cont) ρ z
  | askPos {ctx : Nat} {a : PV1Term false ctx} {f : PV1Term false (ctx + 1)}
      {cont : DWPHPQueryTree (ctx + 1)} {ρ : Fin ctx → Nat} {y z : Nat} :
      0 < evalTermPure ρ a →
      DWPHPWitness (fun x => evalTermPure (consEnv x ρ) f)
        (evalTermPure ρ a) (2 * evalTermPure ρ a) y →
      cont.RelEval (consEnv y ρ) z →
      DWPHPQueryTree.RelEval (.askDWPHP a f cont) ρ z

/-- **Choice-Free Totality of `DWPHPQueryTree` (`dwphpQueryTree_total`, `[propext, Quot.sound]`):**
Every `DWPHPQueryTree` admits a valid evaluation trace on every input assignment `ρ`. -/
theorem dwphpQueryTree_total :
    ∀ {ctx : Nat} (T : DWPHPQueryTree ctx) (ρ : Fin ctx → Nat), ∃ y : Nat, T.RelEval ρ y
  | _, .leaf out, ρ => ⟨evalTermPure ρ out, .leaf out ρ⟩
  | _, .branch c t e, ρ => by
      cases hc : evalSharp ρ c with
      | true =>
          obtain ⟨y, hy⟩ := dwphpQueryTree_total t ρ
          exact ⟨y, .branchTrue hc hy⟩
      | false =>
          obtain ⟨y, hy⟩ := dwphpQueryTree_total e ρ
          exact ⟨y, .branchFalse hc hy⟩
  | _, .askDWPHP a f cont, ρ => by
      cases ha : evalTermPure ρ a with
      | zero =>
          obtain ⟨z, hz⟩ := dwphpQueryTree_total cont (consEnv 0 ρ)
          exact ⟨z, .askZero ha hz⟩
      | succ m =>
          have hlt : evalTermPure ρ a < 2 * evalTermPure ρ a := by omega
          obtain ⟨y, hy⟩ := dwphp_witness_exists (evalTermPure ρ a)
            (fun x => evalTermPure (consEnv x ρ) f) (2 * evalTermPure ρ a) hlt
          obtain ⟨z, hz⟩ := dwphpQueryTree_total cont (consEnv y ρ)
          exact ⟨z, .askPos (by omega) hy hz⟩

private theorem consEnv_liftRen {ctx₁ ctx₂ : Nat} (y : Nat) (r : Fin ctx₁ → Fin ctx₂)
    (ρ : Fin ctx₂ → Nat) :
    (fun i : Fin (ctx₁ + 1) => consEnv y ρ (liftRen r i)) =
      consEnv y (fun i => ρ (r i)) := by
  funext i; cases i using Fin.cases <;> rfl

private theorem consEnv_liftSubst {ctx₁ ctx₂ : Nat} (y : Nat)
    (σ : Fin ctx₁ → PV1Term false ctx₂) (ρ : Fin ctx₂ → Nat) :
    (fun i : Fin (ctx₁ + 1) => evalTermPure (consEnv y ρ) (liftSubst σ i)) =
      consEnv y (fun i => evalTermPure ρ (σ i)) := by
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j => simp only [liftSubst, Fin.cases_succ, evalTermPure_weaken]; rfl

/-- Relational evaluation commutes with `rename`. -/
theorem DWPHPQueryTree.relEval_rename :
    ∀ {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (T : DWPHPQueryTree ctx₁)
      (ρ : Fin ctx₂ → Nat) (y : Nat),
      (T.rename r).RelEval ρ y → T.RelEval (fun i => ρ (r i)) y
  | _, _, r, .leaf out, ρ, _, h => by
      cases h; rw [evalTermPure_rename]; exact .leaf out _
  | _, _, r, .branch c t e, ρ, y, h => by
      cases h with
      | branchTrue hc ht =>
          rw [evalSharp_rename] at hc
          exact .branchTrue hc (relEval_rename r t ρ y ht)
      | branchFalse hc he =>
          rw [evalSharp_rename] at hc
          exact .branchFalse hc (relEval_rename r e ρ y he)
  | _, _, r, .askDWPHP a f cont, ρ, z, h => by
      cases h with
      | askZero ha hcont =>
          rw [evalTermPure_rename] at ha
          have h1 := relEval_rename (liftRen r) cont (consEnv 0 ρ) z hcont
          rw [consEnv_liftRen] at h1
          exact .askZero ha h1
      | askPos hpos hy hcont =>
          rw [evalTermPure_rename] at hpos hy
          have h1 := relEval_rename (liftRen r) cont (consEnv _ ρ) z hcont
          rw [consEnv_liftRen] at h1
          refine .askPos hpos ⟨hy.1, fun x hx => ?_⟩ h1
          have hfx := hy.2 x hx
          dsimp only at hfx
          rw [evalTermPure_rename, consEnv_liftRen] at hfx
          exact hfx

/-- Relational evaluation commutes with `subst`. -/
theorem DWPHPQueryTree.relEval_subst :
    ∀ {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂) (T : DWPHPQueryTree ctx₁)
      (ρ : Fin ctx₂ → Nat) (y : Nat),
      (T.subst σ).RelEval ρ y → T.RelEval (fun i => evalTermPure ρ (σ i)) y
  | _, _, σ, .leaf out, ρ, _, h => by
      cases h; rw [evalTermPure_subst]; exact .leaf out _
  | _, _, σ, .branch c t e, ρ, y, h => by
      cases h with
      | branchTrue hc ht =>
          rw [evalSharp_subst] at hc
          exact .branchTrue hc (relEval_subst σ t ρ y ht)
      | branchFalse hc he =>
          rw [evalSharp_subst] at hc
          exact .branchFalse hc (relEval_subst σ e ρ y he)
  | _, _, σ, .askDWPHP a f cont, ρ, z, h => by
      cases h with
      | askZero ha hcont =>
          rw [evalTermPure_subst] at ha
          have h1 := relEval_subst (liftSubst σ) cont (consEnv 0 ρ) z hcont
          rw [consEnv_liftSubst] at h1
          exact .askZero ha h1
      | askPos hpos hy hcont =>
          rw [evalTermPure_subst] at hpos hy
          have h1 := relEval_subst (liftSubst σ) cont (consEnv _ ρ) z hcont
          rw [consEnv_liftSubst] at h1
          refine .askPos hpos ⟨hy.1, fun x hx => ?_⟩ h1
          have hfx := hy.2 x hx
          dsimp only at hfx
          rw [evalTermPure_subst, consEnv_liftSubst] at hfx
          exact hfx

/-- Relational evaluation decomposition for `mapOut`. -/
theorem DWPHPQueryTree.relEval_mapOut :
    ∀ {ctx : Nat} (g : PV1Term false (ctx + 1)) (T : DWPHPQueryTree ctx)
      (ρ : Fin ctx → Nat) (w : Nat),
      (T.mapOut g).RelEval ρ w → ∃ z : Nat, T.RelEval ρ z ∧ w = evalTermPure (consEnv z ρ) g
  | _, g, .leaf out, ρ, _, h => by
      cases h
      refine ⟨evalTermPure ρ out, .leaf out ρ, ?_⟩
      rw [evalTermPure_subst]
      congr 1; funext i; cases i using Fin.cases <;> rfl
  | _, g, .branch c t e, ρ, w, h => by
      cases h with
      | branchTrue hc ht =>
          obtain ⟨z, hz, hw⟩ := relEval_mapOut g t ρ w ht
          exact ⟨z, .branchTrue hc hz, hw⟩
      | branchFalse hc he =>
          obtain ⟨z, hz, hw⟩ := relEval_mapOut g e ρ w he
          exact ⟨z, .branchFalse hc hz, hw⟩
  | _, g, .askDWPHP a f cont, ρ, w, h => by
      cases h with
      | askZero ha hcont =>
          obtain ⟨z, hz, hw⟩ := relEval_mapOut (g.rename (liftRen Fin.succ)) cont (consEnv 0 ρ) w hcont
          rw [evalTermPure_rename, consEnv_liftRen] at hw
          exact ⟨z, .askZero ha hz, hw⟩
      | askPos hpos hy hcont =>
          obtain ⟨z, hz, hw⟩ := relEval_mapOut (g.rename (liftRen Fin.succ)) cont (consEnv _ ρ) w hcont
          rw [evalTermPure_rename, consEnv_liftRen] at hw
          exact ⟨z, .askPos hpos hy hz, hw⟩

/-- Relational evaluation decomposition for `bind`. -/
theorem DWPHPQueryTree.relEval_bind :
    ∀ {ctx : Nat} (T : DWPHPQueryTree ctx) (k : DWPHPQueryTree (ctx + 1))
      (ρ : Fin ctx → Nat) (w : Nat),
      (T.bind k).RelEval ρ w → ∃ z : Nat, T.RelEval ρ z ∧ k.RelEval (consEnv z ρ) w
  | _, .leaf out, k, ρ, w, h => by
      have h' := relEval_subst (substOne out) k ρ w h
      have henv : (fun i => evalTermPure ρ (substOne out i)) = consEnv (evalTermPure ρ out) ρ := by
        funext i; cases i using Fin.cases <;> rfl
      rw [henv] at h'
      exact ⟨evalTermPure ρ out, .leaf out ρ, h'⟩
  | _, .branch c t e, k, ρ, w, h => by
      cases h with
      | branchTrue hc ht =>
          obtain ⟨z, hz, hk⟩ := relEval_bind t k ρ w ht
          exact ⟨z, .branchTrue hc hz, hk⟩
      | branchFalse hc he =>
          obtain ⟨z, hz, hk⟩ := relEval_bind e k ρ w he
          exact ⟨z, .branchFalse hc hz, hk⟩
  | _, .askDWPHP a f cont, k, ρ, w, h => by
      cases h with
      | askZero ha hcont =>
          obtain ⟨z, hz, hk⟩ := relEval_bind cont (k.rename (liftRen Fin.succ)) (consEnv 0 ρ) w hcont
          have hk' := relEval_rename (liftRen Fin.succ) k (consEnv z (consEnv 0 ρ)) w hk
          rw [consEnv_liftRen] at hk'
          exact ⟨z, .askZero ha hz, hk'⟩
      | askPos hpos hy hcont =>
          obtain ⟨z, hz, hk⟩ := relEval_bind cont (k.rename (liftRen Fin.succ)) (consEnv _ ρ) w hcont
          have hk' := relEval_rename (liftRen Fin.succ) k (consEnv z (consEnv _ ρ)) w hk
          rw [consEnv_liftRen] at hk'
          exact ⟨z, .askPos hpos hy hz, hk'⟩

/-- Explicit `dWPHP` hypothesis entry `(a, f, y)` in context `ctx`, representing Jeřábek's
Skolemized `dWPHP` assumption `a ≠ 0 → y < 2 * a ∧ ∀ x < a, f(x) ≠ y`. -/
structure DWPHPHyp (ctx : Nat) where
  -- Small domain bound `a(ρ)`.
  a : PV1Term false ctx
  -- Expanding map `f(x, ρ)` (`slot 0 = x`).
  f : PV1Term false (ctx + 1)
  -- Witness term `y(ρ)` returned by the `dWPHP` axiom/oracle.
  y : PV1Term false ctx

/-- Rename variables inside a `DWPHPHyp`. -/
def DWPHPHyp.rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (h : DWPHPHyp ctx₁) :
    DWPHPHyp ctx₂ where
  a := h.a.rename r
  f := h.f.rename (liftRen r)
  y := h.y.rename r

/-- Substitute terms inside a `DWPHPHyp`. -/
def DWPHPHyp.subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂) (h : DWPHPHyp ctx₁) :
    DWPHPHyp ctx₂ where
  a := h.a.subst σ
  f := h.f.subst (liftSubst σ)
  y := h.y.subst σ

/-- Semantic invariant for a `DWPHPHyp` at valuation `ρ`. -/
def DWPHPHyp.Satisfied {ctx : Nat} (ρ : Fin ctx → Nat) (h : DWPHPHyp ctx) : Prop :=
  evalTermPure ρ h.a = 0 ∨
    DWPHPWitness (fun x => evalTermPure (consEnv x ρ) h.f)
      (evalTermPure ρ h.a) (2 * evalTermPure ρ h.a) (evalTermPure ρ h.y)

/-- Translate a `DWPHPHyp` into the corresponding `APC₁` `BussForm` witnessing assumption
`a ≠ 0 → y < 2a ∧ ∀ x ≤ a, (x < a → f(x) ≠ y)`. -/
def DWPHPHyp.toBussForm {ctx : Nat} (h : DWPHPHyp ctx) : BussS12Witnessing.BussForm ctx :=
  .impl (.neg (.eq h.a zeroTerm))
    (.conj (ltForm h.y (s0Term h.a))
      (.allB h.a (.impl (ltForm (.var 0) (h.a.rename Fin.succ))
        (.neg (.eq (h.f.subst (substZeroInPlace (.var 0))) (h.y.rename Fin.succ))))))

/-- Syntactic `APC₁` `Σ₁ᵇ + dWPHP(PV₁)` witnessing calculus `APC1WitnessProof Γ Δ hyps`:
every `PV₁(Th_∀)` step (`PV1PlusAxProof true .none`), `Σ₁ᵇ` connective/cut/quantifier rule, and
Skolemized `dWPHP` elimination (`.dwphpElim`) + instantiation (`.dwphpInst`) is tracked together
with explicit `DWPHPHyp` context `hyps`. -/
inductive APC1WitnessProof :
    {ctx : Nat} → List (Sigma1bFormula ctx) → List (Sigma1bFormula ctx) →
    List (DWPHPHyp ctx) → Type
  | liftPV1 {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {hyps : List (DWPHPHyp ctx)}
      (π : PV1PlusAxProof true .none Γ Δ) : APC1WitnessProof Γ Δ hyps
  | weakenL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {hyps : List (DWPHPHyp ctx)}
      {φ : Sigma1bFormula ctx} (π : APC1WitnessProof Γ Δ hyps) :
      APC1WitnessProof (φ :: Γ) Δ hyps
  | weakenR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {hyps : List (DWPHPHyp ctx)}
      {φ : Sigma1bFormula ctx} (π : APC1WitnessProof Γ Δ hyps) :
      APC1WitnessProof Γ (φ :: Δ) hyps
  | contractL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {hyps : List (DWPHPHyp ctx)}
      {φ : Sigma1bFormula ctx} (π : APC1WitnessProof (φ :: φ :: Γ) Δ hyps) :
      APC1WitnessProof (φ :: Γ) Δ hyps
  | contractR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {hyps : List (DWPHPHyp ctx)}
      {φ : Sigma1bFormula ctx} (π : APC1WitnessProof Γ (φ :: φ :: Δ) hyps) :
      APC1WitnessProof Γ (φ :: Δ) hyps
  | exchangeL {ctx : Nat} {Γ₁ Γ₂ Δ : List (Sigma1bFormula ctx)} {hyps : List (DWPHPHyp ctx)}
      {φ ψ : Sigma1bFormula ctx} (π : APC1WitnessProof (Γ₁ ++ φ :: ψ :: Γ₂) Δ hyps) :
      APC1WitnessProof (Γ₁ ++ ψ :: φ :: Γ₂) Δ hyps
  | exchangeR {ctx : Nat} {Γ Δ₁ Δ₂ : List (Sigma1bFormula ctx)} {hyps : List (DWPHPHyp ctx)}
      {φ ψ : Sigma1bFormula ctx} (π : APC1WitnessProof Γ (Δ₁ ++ φ :: ψ :: Δ₂) hyps) :
      APC1WitnessProof Γ (Δ₁ ++ ψ :: φ :: Δ₂) hyps
  | sharpConjR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {hyps : List (DWPHPHyp ctx)}
      {q₁ q₂ : PV1SharpFormula ctx}
      (d₁ : APC1WitnessProof Γ (.sharp q₁ :: Δ) hyps)
      (d₂ : APC1WitnessProof Γ (.sharp q₂ :: Δ) hyps) :
      APC1WitnessProof Γ (.sharp (.conj q₁ q₂) :: Δ) hyps
  | sharpDisjL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {hyps : List (DWPHPHyp ctx)}
      {q₁ q₂ : PV1SharpFormula ctx}
      (d₁ : APC1WitnessProof (.sharp q₁ :: Γ) Δ hyps)
      (d₂ : APC1WitnessProof (.sharp q₂ :: Γ) Δ hyps) :
      APC1WitnessProof (.sharp (.disj q₁ q₂) :: Γ) Δ hyps
  | sharpImplL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {hyps : List (DWPHPHyp ctx)}
      {q₁ q₂ : PV1SharpFormula ctx}
      (d₁ : APC1WitnessProof Γ (.sharp q₁ :: Δ) hyps)
      (d₂ : APC1WitnessProof (.sharp q₂ :: Γ) Δ hyps) :
      APC1WitnessProof (.sharp (.impl q₁ q₂) :: Γ) Δ hyps
  | sAllL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {hyps : List (DWPHPHyp ctx)}
      {b : PV1Term false ctx} {q : PV1SharpFormula (ctx + 1)} (t : PV1Term false ctx)
      (π : APC1WitnessProof (.sharp (q.subst (substOne t)) :: Γ) Δ hyps) :
      APC1WitnessProof (.sharp (.le t (bitLenTerm b)) :: .sharp (.sAll b q) :: Γ) Δ hyps
  | sAllR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {hyps : List (DWPHPHyp ctx)}
      {b : PV1Term false ctx} {q : PV1SharpFormula (ctx + 1)}
      (π : APC1WitnessProof
        (.sharp (.le (.var 0) (bitLenTerm (b.rename Fin.succ))) ::
          Γ.map (Sigma1bFormula.rename Fin.succ))
        (.sharp q :: Δ.map (Sigma1bFormula.rename Fin.succ))
        (hyps.map (DWPHPHyp.rename Fin.succ))) :
      APC1WitnessProof Γ (.sharp (.sAll b q) :: Δ) hyps
  | sExL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {hyps : List (DWPHPHyp ctx)}
      {b : PV1Term false ctx} {q : PV1SharpFormula (ctx + 1)}
      (π : APC1WitnessProof
        (.sharp (.le (.var 0) (bitLenTerm (b.rename Fin.succ))) :: .sharp q ::
          Γ.map (Sigma1bFormula.rename Fin.succ))
        (Δ.map (Sigma1bFormula.rename Fin.succ))
        (hyps.map (DWPHPHyp.rename Fin.succ))) :
      APC1WitnessProof (.sharp (.sEx b q) :: Γ) Δ hyps
  | sExR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {hyps : List (DWPHPHyp ctx)}
      {b : PV1Term false ctx} {q : PV1SharpFormula (ctx + 1)} (t : PV1Term false ctx)
      (π : APC1WitnessProof Γ (.sharp (q.subst (substOne t)) :: Δ) hyps) :
      APC1WitnessProof (.sharp (.le t (bitLenTerm b)) :: Γ) (.sharp (.sEx b q) :: Δ) hyps
  | conjL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {hyps : List (DWPHPHyp ctx)}
      {φ ψ : Sigma1bFormula ctx} (π : APC1WitnessProof (φ :: ψ :: Γ) Δ hyps) :
      APC1WitnessProof (.conj φ ψ :: Γ) Δ hyps
  | conjR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {hyps : List (DWPHPHyp ctx)}
      {φ ψ : Sigma1bFormula ctx}
      (d₁ : APC1WitnessProof Γ (φ :: Δ) hyps) (d₂ : APC1WitnessProof Γ (ψ :: Δ) hyps) :
      APC1WitnessProof Γ (.conj φ ψ :: Δ) hyps
  | disjL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {hyps : List (DWPHPHyp ctx)}
      {φ ψ : Sigma1bFormula ctx}
      (d₁ : APC1WitnessProof (φ :: Γ) Δ hyps) (d₂ : APC1WitnessProof (ψ :: Γ) Δ hyps) :
      APC1WitnessProof (.disj φ ψ :: Γ) Δ hyps
  | disjR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {hyps : List (DWPHPHyp ctx)}
      {φ ψ : Sigma1bFormula ctx} (π : APC1WitnessProof Γ (φ :: ψ :: Δ) hyps) :
      APC1WitnessProof Γ (.disj φ ψ :: Δ) hyps
  | bExL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {hyps : List (DWPHPHyp ctx)}
      {b : PV1Term false ctx} {φ : Sigma1bFormula (ctx + 1)}
      (π : APC1WitnessProof
        (.sharp (.le (.var 0) (b.rename Fin.succ)) :: φ ::
          Γ.map (Sigma1bFormula.rename Fin.succ))
        (Δ.map (Sigma1bFormula.rename Fin.succ))
        (hyps.map (DWPHPHyp.rename Fin.succ))) :
      APC1WitnessProof (.bEx b φ :: Γ) Δ hyps
  | bExR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {hyps : List (DWPHPHyp ctx)}
      {b : PV1Term false ctx} {φ : Sigma1bFormula (ctx + 1)} (t : PV1Term false ctx)
      (d₁ : APC1WitnessProof Γ (.sharp (.le t b) :: Δ) hyps)
      (d₂ : APC1WitnessProof Γ (φ.subst (substOne t) :: Δ) hyps) :
      APC1WitnessProof Γ (.bEx b φ :: Δ) hyps
  | cut {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {hyps : List (DWPHPHyp ctx)}
      (A : Sigma1bFormula ctx)
      (d₁ : APC1WitnessProof Γ (A :: Δ) hyps) (d₂ : APC1WitnessProof (A :: Γ) Δ hyps) :
      APC1WitnessProof Γ Δ hyps
  | dwphpElim {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {hyps : List (DWPHPHyp ctx)}
      (a : PV1Term false ctx) (f : PV1Term false (ctx + 1))
      (π : APC1WitnessProof (Γ.map (Sigma1bFormula.rename Fin.succ))
        (Δ.map (Sigma1bFormula.rename Fin.succ))
        (⟨a.rename Fin.succ, f.rename (liftRen Fin.succ), .var 0⟩ ::
          hyps.map (DWPHPHyp.rename Fin.succ))) :
      APC1WitnessProof Γ Δ hyps
  | dwphpInst {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {hyps : List (DWPHPHyp ctx)}
      (h : DWPHPHyp ctx) (hmem : h ∈ hyps) (u : PV1Term false ctx)
      (π : APC1WitnessProof
        (.sharp (.impl (.neg (.eq h.a zeroTerm))
          (.conj (.neg (.le (s0Term h.a) h.y))
            (.impl (.neg (.le h.a u)) (.neg (.eq (h.f.subst (substOne u)) h.y))))) :: Γ)
        Δ hyps) :
      APC1WitnessProof Γ Δ hyps

/-- Number of `dWPHP` oracle queries (`dwphpDepth`) along the deepest path in `APC1WitnessProof`. -/
def APC1WitnessProof.dwphpDepth :
    {ctx : Nat} → {Γ Δ : List (Sigma1bFormula ctx)} → {hyps : List (DWPHPHyp ctx)} →
    APC1WitnessProof Γ Δ hyps → Nat
  | _, _, _, _, .liftPV1 _ => 0
  | _, _, _, _, .weakenL π => π.dwphpDepth
  | _, _, _, _, .weakenR π => π.dwphpDepth
  | _, _, _, _, .contractL π => π.dwphpDepth
  | _, _, _, _, .contractR π => π.dwphpDepth
  | _, _, _, _, .exchangeL π => π.dwphpDepth
  | _, _, _, _, .exchangeR π => π.dwphpDepth
  | _, _, _, _, .sharpConjR d₁ d₂ => Nat.max d₁.dwphpDepth d₂.dwphpDepth
  | _, _, _, _, .sharpDisjL d₁ d₂ => Nat.max d₁.dwphpDepth d₂.dwphpDepth
  | _, _, _, _, .sharpImplL d₁ d₂ => Nat.max d₁.dwphpDepth d₂.dwphpDepth
  | _, _, _, _, .sAllL _ π => π.dwphpDepth
  | _, _, _, _, .sAllR π => π.dwphpDepth
  | _, _, _, _, .sExL π => π.dwphpDepth
  | _, _, _, _, .sExR _ π => π.dwphpDepth
  | _, _, _, _, .conjL π => π.dwphpDepth
  | _, _, _, _, .conjR d₁ d₂ => d₁.dwphpDepth + d₂.dwphpDepth
  | _, _, _, _, .disjL d₁ d₂ => Nat.max d₁.dwphpDepth d₂.dwphpDepth
  | _, _, _, _, .disjR π => π.dwphpDepth
  | _, _, _, _, .bExL π => π.dwphpDepth
  | _, _, _, _, .bExR _ d₁ d₂ => d₁.dwphpDepth + d₂.dwphpDepth
  | _, _, _, _, .cut _ d₁ d₂ => d₁.dwphpDepth + d₂.dwphpDepth
  | _, _, _, _, .dwphpElim _ _ π => π.dwphpDepth + 1
  | _, _, _, _, .dwphpInst _ _ _ π => π.dwphpDepth

/-- Helper: `ltForm t₁ t₂` in `BussForm` matches `.neg (.le t₂ t₁)` in `PV1SharpFormula`. -/
private theorem dwphpInst_sharp_sound {ctx : Nat} (ρ : Fin ctx → Nat) (h : DWPHPHyp ctx)
    (hsat : h.Satisfied ρ) (u : PV1Term false ctx) :
    evalSharp ρ (.impl (.neg (.eq h.a zeroTerm))
      (.conj (.neg (.le (s0Term h.a) h.y))
        (.impl (.neg (.le h.a u)) (.neg (.eq (h.f.subst (substOne u)) h.y))))) = true := by
  have himpl : ∀ a b : Bool, ((!a || b) = true) ↔ (a = true → b = true) := by
    intro a b; cases a <;> simp
  simp only [evalSharp, himpl, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, evalTermPure_zeroTerm, evalTermPure_s0Term]
  intro hne
  rcases hsat with h0 | ⟨hyLt, hall⟩
  · exact absurd h0 (fun h => by simp [h] at hne)
  · refine ⟨by omega, fun hnu => ?_⟩
    have huLt : evalTermPure ρ u < evalTermPure ρ h.a := by omega
    have hneq := hall (evalTermPure ρ u) huLt
    have hsub : evalTermPure ρ (h.f.subst (substOne u)) =
        evalTermPure (consEnv (evalTermPure ρ u) ρ) h.f := by
      rw [evalTermPure_subst]
      congr 1; funext i; cases i using Fin.cases <;> rfl
    rwa [hsub]

/-- Translate a `PV1SharpFormula` into `BussS12Witnessing.BussForm`. -/
def sharpToBuss : {ctx : Nat} → PV1SharpFormula ctx → BussS12Witnessing.BussForm ctx
  | _, .bot => .bot
  | _, .top => .top
  | _, .eq t₁ t₂ => .eq t₁ t₂
  | _, .le t₁ t₂ => .le t₁ t₂
  | _, .neg φ => .neg (sharpToBuss φ)
  | _, .conj φ ψ => .conj (sharpToBuss φ) (sharpToBuss ψ)
  | _, .disj φ ψ => .disj (sharpToBuss φ) (sharpToBuss ψ)
  | _, .impl φ ψ => .impl (sharpToBuss φ) (sharpToBuss ψ)
  | _, .sAll b φ => .allSharp b (sharpToBuss φ)
  | _, .sEx b φ => .exSharp b (sharpToBuss φ)

/-- Translate a `Sigma1bFormula` into `BussS12Witnessing.BussForm`. -/
def sigma1bToBuss : {ctx : Nat} → Sigma1bFormula ctx → BussS12Witnessing.BussForm ctx
  | _, .sharp q => sharpToBuss q
  | _, .conj φ ψ => .conj (sigma1bToBuss φ) (sigma1bToBuss ψ)
  | _, .disj φ ψ => .disj (sigma1bToBuss φ) (sigma1bToBuss ψ)
  | _, .bEx b φ => .exB b (sigma1bToBuss φ)

/-- `sharpToBuss` preserves standard-model evaluation. -/
@[simp] theorem sat_sharpToBuss_iff {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ φ : PV1SharpFormula ctx, BussS12Witnessing.Sat ρ (sharpToBuss φ) ↔ evalSharp ρ φ = true
  | .bot => by simp [sharpToBuss, BussS12Witnessing.Sat, evalSharp]
  | .top => by simp [sharpToBuss, BussS12Witnessing.Sat, evalSharp]
  | .eq _ _ => by simp [sharpToBuss, BussS12Witnessing.Sat, evalSharp]; rfl
  | .le _ _ => by simp [sharpToBuss, BussS12Witnessing.Sat, evalSharp]; rfl
  | .neg φ => by
      simp [sharpToBuss, BussS12Witnessing.Sat, evalSharp, sat_sharpToBuss_iff ρ φ]
  | .conj φ ψ => by
      simp [sharpToBuss, BussS12Witnessing.Sat, evalSharp, sat_sharpToBuss_iff ρ φ,
        sat_sharpToBuss_iff ρ ψ]
  | .disj φ ψ => by
      simp [sharpToBuss, BussS12Witnessing.Sat, evalSharp, sat_sharpToBuss_iff ρ φ,
        sat_sharpToBuss_iff ρ ψ]
  | .impl φ ψ => by
      simp [sharpToBuss, BussS12Witnessing.Sat, evalSharp, sat_sharpToBuss_iff ρ φ,
        sat_sharpToBuss_iff ρ ψ]
      exact by cases h : evalSharp ρ φ <;> simp [h]
  | .sAll b φ => by
      simp only [sharpToBuss, BussS12Witnessing.Sat, evalSharp_sAll_iff]
      constructor
      · intro h y hy; exact (sat_sharpToBuss_iff (consEnv y ρ) φ).mp (h y hy)
      · intro h y hy; exact (sat_sharpToBuss_iff (consEnv y ρ) φ).mpr (h y hy)
  | .sEx b φ => by
      simp only [sharpToBuss, BussS12Witnessing.Sat, evalSharp_sEx_iff]
      constructor
      · rintro ⟨y, hy, hp⟩; exact ⟨y, hy, (sat_sharpToBuss_iff (consEnv y ρ) φ).mp hp⟩
      · rintro ⟨y, hy, hp⟩; exact ⟨y, hy, (sat_sharpToBuss_iff (consEnv y ρ) φ).mpr hp⟩

/-- `sigma1bToBuss` preserves standard-model truth. -/
@[simp] theorem sat_sigma1bToBuss_iff {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ φ : Sigma1bFormula ctx, BussS12Witnessing.Sat ρ (sigma1bToBuss φ) ↔ evalSigma1b ρ φ
  | .sharp q => sat_sharpToBuss_iff ρ q
  | .conj φ ψ => by
      simp [sigma1bToBuss, BussS12Witnessing.Sat, evalSigma1b, sat_sigma1bToBuss_iff ρ φ,
        sat_sigma1bToBuss_iff ρ ψ]
  | .disj φ ψ => by
      simp [sigma1bToBuss, BussS12Witnessing.Sat, evalSigma1b, sat_sigma1bToBuss_iff ρ φ,
        sat_sigma1bToBuss_iff ρ ψ]
  | .bEx b φ => by
      simp only [sigma1bToBuss, BussS12Witnessing.Sat, evalSigma1b]
      constructor
      · rintro ⟨y, hy, hp⟩; exact ⟨y, hy, (sat_sigma1bToBuss_iff (consEnv y ρ) φ).mp hp⟩
      · rintro ⟨y, hy, hp⟩; exact ⟨y, hy, (sat_sigma1bToBuss_iff (consEnv y ρ) φ).mpr hp⟩

/-- Tail projection of `consEnv y ρ` along `Fin.succ` equals `ρ`. -/
private theorem consEnv_tail {ctx : Nat} (y : Nat) (ρ : Fin ctx → Nat) :
    (fun i => consEnv y ρ i.succ) = ρ := rfl

/-- Renaming a list of `DWPHPHyp` hypotheses preserves satisfaction under `consEnv y ρ`. -/
private theorem hyps_rename_sound {ctx : Nat} {hyps : List (DWPHPHyp ctx)} (y : Nat)
    (ρ : Fin ctx → Nat) (hhyps : ∀ h ∈ hyps, DWPHPHyp.Satisfied ρ h) :
    ∀ h' ∈ hyps.map (DWPHPHyp.rename Fin.succ), DWPHPHyp.Satisfied (consEnv y ρ) h' := by
  intro h' hh'
  obtain ⟨h0, hm0, rfl⟩ := List.mem_map.mp hh'
  rcases hhyps h0 hm0 with ha0 | ⟨hyLt, hall0⟩
  · left; simpa only [DWPHPHyp.rename, evalTermPure_weaken] using ha0
  · right; simp only [DWPHPHyp.rename, evalTermPure_weaken]
    exact ⟨hyLt, fun x hx => by
      simpa only [evalTermPure_rename, consEnv_liftRen, consEnv_tail] using hall0 x hx⟩

/-- Evaluation of `bitLenTerm` under `evalTermPure`. -/
@[simp] private theorem evalTermPure_bitLenTerm' {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : PV1Term false ctx) : evalTermPure ρ (bitLenTerm t) = bitLen (evalTermPure ρ t) :=
  KPTStudentTeacherAndT12PLS.evalTerm_bitLenTerm defaultOracleFamily ρ t

/-- Sequential invariant: every `h ∈ hyps` holds at `ρ` and every formula in `Γ` holds, while at
least one formula in `Δ` holds (`apc1Witness_sound`). -/
theorem apc1Witness_sound :
    ∀ {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {hyps : List (DWPHPHyp ctx)}
      (_ : APC1WitnessProof Γ Δ hyps) (ρ : Fin ctx → Nat),
      (∀ h ∈ hyps, DWPHPHyp.Satisfied ρ h) →
      (∀ γ ∈ Γ, evalSigma1b ρ γ) →
      ∃ δ ∈ Δ, evalSigma1b ρ δ
  | _, _, _, _, .liftPV1 π, ρ, _, hΓ =>
      pv1PlusAx_sound π ρ hΓ
  | _, _, _, _, .weakenL π, ρ, hhyps, hΓ =>
      apc1Witness_sound π ρ hhyps fun γ hmem => hΓ γ (List.mem_cons_of_mem _ hmem)
  | _, _, _, _, .weakenR π, ρ, hhyps, hΓ =>
      let ⟨δ, hmem, hsat⟩ := apc1Witness_sound π ρ hhyps hΓ
      ⟨δ, List.mem_cons_of_mem _ hmem, hsat⟩
  | _, _, _, _, .contractL π, ρ, hhyps, hΓ =>
      apc1Witness_sound π ρ hhyps fun γ hmem =>
        match List.mem_cons.mp hmem with
        | Or.inl h => h ▸ hΓ _ List.mem_cons_self
        | Or.inr h' => hΓ γ h'
  | _, _, _, _, .contractR π, ρ, hhyps, hΓ =>
      let ⟨δ, hmem, hsat⟩ := apc1Witness_sound π ρ hhyps hΓ
      match List.mem_cons.mp hmem with
      | Or.inl h => ⟨_, List.mem_cons_self, h ▸ hsat⟩
      | Or.inr h' => ⟨δ, h', hsat⟩
  | _, _, _, _, .exchangeL π, ρ, hhyps, hΓ =>
      apc1Witness_sound π ρ hhyps fun γ hmem => by
        rw [List.mem_append, List.mem_cons, List.mem_cons] at hmem
        apply hΓ
        rw [List.mem_append, List.mem_cons, List.mem_cons]
        tauto
  | _, _, _, _, .exchangeR π, ρ, hhyps, hΓ => by
      obtain ⟨δ, hmem, hsat⟩ := apc1Witness_sound π ρ hhyps hΓ
      rw [List.mem_append, List.mem_cons, List.mem_cons] at hmem
      refine ⟨δ, ?_, hsat⟩
      rw [List.mem_append, List.mem_cons, List.mem_cons]
      tauto
  | _, _, _, _, .sharpConjR d₁ d₂, ρ, hhyps, hΓ => by
      obtain ⟨δ₁, hm₁, hs₁⟩ := apc1Witness_sound d₁ ρ hhyps hΓ
      rcases List.mem_cons.mp hm₁ with rfl | hΔ₁
      · obtain ⟨δ₂, hm₂, hs₂⟩ := apc1Witness_sound d₂ ρ hhyps hΓ
        rcases List.mem_cons.mp hm₂ with rfl | hΔ₂
        · exact ⟨_, List.mem_cons_self, by simp only [evalSigma1b, evalSharp, Bool.and_eq_true] at *; exact ⟨hs₁, hs₂⟩⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hΔ₂, hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hΔ₁, hs₁⟩
  | _, _, _, _, .sharpDisjL d₁ d₂, ρ, hhyps, hΓ => by
      have hhd : evalSigma1b ρ (.sharp (.disj _ _)) := hΓ _ List.mem_cons_self
      simp only [evalSigma1b, evalSharp, Bool.or_eq_true] at hhd
      rcases hhd with h1 | h2
      · exact apc1Witness_sound d₁ ρ hhyps fun γ hm =>
          match List.mem_cons.mp hm with
          | Or.inl h => h ▸ h1
          | Or.inr hm' => hΓ γ (List.mem_cons_of_mem _ hm')
      · exact apc1Witness_sound d₂ ρ hhyps fun γ hm =>
          match List.mem_cons.mp hm with
          | Or.inl h => h ▸ h2
          | Or.inr hm' => hΓ γ (List.mem_cons_of_mem _ hm')
  | _, _, _, _, .sharpImplL (q₁ := q₁) (q₂ := q₂) d₁ d₂, ρ, hhyps, hΓ => by
      have hhd : evalSigma1b ρ (.sharp (.impl q₁ q₂)) := hΓ _ List.mem_cons_self
      simp only [evalSigma1b, evalSharp, Bool.or_eq_true, Bool.not_eq_true'] at hhd
      obtain ⟨δ₁, hm₁, hs₁⟩ := apc1Witness_sound d₁ ρ hhyps fun γ hm => hΓ γ (List.mem_cons_of_mem _ hm)
      rcases List.mem_cons.mp hm₁ with rfl | hΔ₁
      · dsimp only [evalSigma1b] at hs₁
        have hq₂ : evalSharp ρ q₂ = true := by
          cases hhd with | inl hf => rw [hs₁] at hf; cases hf | inr ht => exact ht
        exact apc1Witness_sound d₂ ρ hhyps fun γ hm =>
          match List.mem_cons.mp hm with
          | Or.inl h => h ▸ hq₂
          | Or.inr hm' => hΓ γ (List.mem_cons_of_mem _ hm')
      · exact ⟨δ₁, hΔ₁, hs₁⟩
  | _, _, _, _, .sAllL (q := q) t π, ρ, hhyps, hΓ => by
      have hle := hΓ _ List.mem_cons_self
      have hall := hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [evalSigma1b, evalSharp, decide_eq_true_eq, evalTermPure_bitLenTerm'] at hle
      rw [evalSigma1b, evalSharp_sAll_iff] at hall
      exact apc1Witness_sound π ρ hhyps fun γ hm =>
        match List.mem_cons.mp hm with
        | Or.inl h => by
            subst h; dsimp only [evalSigma1b]
            rw [KPTStudentTeacherAndT12PLS.evalSharp_substOne]
            exact hall _ hle
        | Or.inr hm' => hΓ γ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm'))
  | _, _, _, _, .sAllR (b := b) (q := q) π, ρ, hhyps, hΓ => by
      by_cases hall : ∀ y ≤ bitLen (evalTermPure ρ b), evalSharp (consEnv y ρ) q = true
      · refine ⟨_, List.mem_cons_self, ?_⟩
        simpa only [evalSigma1b, evalSharp_sAll_iff] using hall
      · have hex : ∃ y ≤ bitLen (evalTermPure ρ b), evalSharp (consEnv y ρ) q = false := by
          by_contra hnone; apply hall; intro y hy
          cases hv : evalSharp (consEnv y ρ) q with
          | true => rfl
          | false => exact False.elim (hnone ⟨y, hy, hv⟩)
        obtain ⟨y, hy, hfalse⟩ := hex
        obtain ⟨δ, hm, hsat⟩ := apc1Witness_sound π (consEnv y ρ)
          (hyps_rename_sound y ρ hhyps)
          (fun γ hgm => by
            rcases List.mem_cons.mp hgm with rfl | hrest
            · simpa only [evalSigma1b, evalSharp, decide_eq_true_eq, evalTermPure_var,
                evalTermPure_bitLenTerm', evalTermPure_weaken, consEnv_zero] using hy
            · obtain ⟨γ₀, hm₀, rfl⟩ := List.mem_map.mp hrest
              simpa only [evalSigma1b_weaken] using hΓ γ₀ hm₀)
        rcases List.mem_cons.mp hm with rfl | hrest
        · change evalSharp (consEnv y ρ) q = true at hsat
          rw [hsat] at hfalse; cases hfalse
        · obtain ⟨δ₀, hm₀, rfl⟩ := List.mem_map.mp hrest
          rw [evalSigma1b_weaken] at hsat
          exact ⟨δ₀, List.mem_cons_of_mem _ hm₀, hsat⟩
  | _, _, _, _, .sExL π, ρ, hhyps, hΓ => by
      have hex := hΓ _ List.mem_cons_self
      simp only [evalSigma1b, evalSharp_sEx_iff] at hex
      obtain ⟨y, hy, hq⟩ := hex
      obtain ⟨δ, hm, hsat⟩ := apc1Witness_sound π (consEnv y ρ)
        (hyps_rename_sound y ρ hhyps)
        (fun γ hgm => by
          rcases List.mem_cons.mp hgm with rfl | hrest
          · simpa only [evalSigma1b, evalSharp, decide_eq_true_eq, evalTermPure_var,
              evalTermPure_bitLenTerm', evalTermPure_weaken, consEnv_zero] using hy
          · rcases List.mem_cons.mp hrest with rfl | hrest2
            · exact hq
            · obtain ⟨γ₀, hm₀, rfl⟩ := List.mem_map.mp hrest2
              simpa only [evalSigma1b_weaken] using hΓ γ₀ (List.mem_cons_of_mem _ hm₀))
      obtain ⟨δ₀, hm₀, rfl⟩ := List.mem_map.mp hm
      rw [evalSigma1b_weaken] at hsat
      exact ⟨δ₀, hm₀, hsat⟩
  | _, _, _, _, .sExR (q := q) t π, ρ, hhyps, hΓ => by
      obtain ⟨δ, hm, hsat⟩ := apc1Witness_sound π ρ hhyps fun γ hgm => hΓ γ (List.mem_cons_of_mem _ hgm)
      rcases List.mem_cons.mp hm with rfl | hrest
      · refine ⟨_, List.mem_cons_self, ?_⟩
        have hle := hΓ _ List.mem_cons_self
        rw [evalSigma1b, evalSharp, decide_eq_true_eq, evalTermPure_bitLenTerm'] at hle
        dsimp only [evalSigma1b] at hsat
        rw [evalSigma1b, evalSharp_sEx_iff]
        refine ⟨evalTermPure ρ t, hle, ?_⟩
        rwa [← KPTStudentTeacherAndT12PLS.evalSharp_substOne ρ t q]
      · exact ⟨δ, List.mem_cons_of_mem _ hrest, hsat⟩
  | _, _, _, _, .conjL π, ρ, hhyps, hΓ => by
      have hc := hΓ _ List.mem_cons_self
      simp only [evalSigma1b] at hc
      exact apc1Witness_sound π ρ hhyps fun γ hm =>
        match List.mem_cons.mp hm with
        | Or.inl h => h ▸ hc.1
        | Or.inr hm' =>
            match List.mem_cons.mp hm' with
            | Or.inl h => h ▸ hc.2
            | Or.inr hm'' => hΓ γ (List.mem_cons_of_mem _ hm'')
  | _, _, _, _, .conjR d₁ d₂, ρ, hhyps, hΓ => by
      obtain ⟨δ₁, hm₁, hs₁⟩ := apc1Witness_sound d₁ ρ hhyps hΓ
      rcases List.mem_cons.mp hm₁ with rfl | hΔ₁
      · obtain ⟨δ₂, hm₂, hs₂⟩ := apc1Witness_sound d₂ ρ hhyps hΓ
        rcases List.mem_cons.mp hm₂ with rfl | hΔ₂
        · exact ⟨_, List.mem_cons_self, ⟨hs₁, hs₂⟩⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hΔ₂, hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hΔ₁, hs₁⟩
  | _, _, _, _, .disjL d₁ d₂, ρ, hhyps, hΓ => by
      have hd := hΓ _ List.mem_cons_self
      simp only [evalSigma1b] at hd
      rcases hd with h1 | h2
      · exact apc1Witness_sound d₁ ρ hhyps fun γ hm =>
          match List.mem_cons.mp hm with
          | Or.inl h => h ▸ h1
          | Or.inr hm' => hΓ γ (List.mem_cons_of_mem _ hm')
      · exact apc1Witness_sound d₂ ρ hhyps fun γ hm =>
          match List.mem_cons.mp hm with
          | Or.inl h => h ▸ h2
          | Or.inr hm' => hΓ γ (List.mem_cons_of_mem _ hm')
  | _, _, _, _, .disjR π, ρ, hhyps, hΓ => by
      obtain ⟨δ, hm, hsat⟩ := apc1Witness_sound π ρ hhyps hΓ
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact ⟨_, List.mem_cons_self, Or.inl hsat⟩
      · rcases List.mem_cons.mp hrest with rfl | hrest2
        · exact ⟨_, List.mem_cons_self, Or.inr hsat⟩
        · exact ⟨δ, List.mem_cons_of_mem _ hrest2, hsat⟩
  | _, _, _, _, .bExL π, ρ, hhyps, hΓ => by
      have hex := hΓ _ List.mem_cons_self
      simp only [evalSigma1b] at hex
      obtain ⟨y, hy, hφ⟩ := hex
      obtain ⟨δ, hm, hsat⟩ := apc1Witness_sound π (consEnv y ρ)
        (fun h' hh' => by
          obtain ⟨h0, hm0, rfl⟩ := List.mem_map.mp hh'
          rcases hhyps h0 hm0 with ha0 | ⟨hyLt, hall0⟩
          · left; simpa only [DWPHPHyp.rename, evalTermPure_weaken] using ha0
          · right; simp only [DWPHPHyp.rename, evalTermPure_weaken]
            exact ⟨hyLt, fun x hx => by
              simpa only [evalTermPure_rename, consEnv_liftRen, consEnv_tail] using hall0 x hx⟩)
        (fun γ hgm => by
          rcases List.mem_cons.mp hgm with rfl | hrest
          · simpa only [evalSigma1b, evalSharp, decide_eq_true_eq, evalTermPure_var,
              evalTermPure_weaken, consEnv_zero] using hy
          · rcases List.mem_cons.mp hrest with rfl | hrest2
            · exact hφ
            · obtain ⟨γ₀, hm₀, rfl⟩ := List.mem_map.mp hrest2
              simpa only [evalSigma1b_weaken] using hΓ γ₀ (List.mem_cons_of_mem _ hm₀))
      obtain ⟨δ₀, hm₀, rfl⟩ := List.mem_map.mp hm
      rw [evalSigma1b_weaken] at hsat
      exact ⟨δ₀, hm₀, hsat⟩
  | _, _, _, _, .bExR t d₁ d₂, ρ, hhyps, hΓ => by
      obtain ⟨δ₁, hm₁, hs₁⟩ := apc1Witness_sound d₁ ρ hhyps hΓ
      rcases List.mem_cons.mp hm₁ with rfl | hΔ₁
      · obtain ⟨δ₂, hm₂, hs₂⟩ := apc1Witness_sound d₂ ρ hhyps hΓ
        rcases List.mem_cons.mp hm₂ with rfl | hΔ₂
        · refine ⟨_, List.mem_cons_self, evalTermPure ρ t, ?_, ?_⟩
          · simpa only [evalSigma1b, evalSharp, decide_eq_true_eq] using hs₁
          · exact (evalSigma1b_substOne ρ t _).mp hs₂
        · exact ⟨δ₂, List.mem_cons_of_mem _ hΔ₂, hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hΔ₁, hs₁⟩
  | _, _, _, _, .cut A d₁ d₂, ρ, hhyps, hΓ => by
      obtain ⟨δ₁, hm₁, hs₁⟩ := apc1Witness_sound d₁ ρ hhyps hΓ
      rcases List.mem_cons.mp hm₁ with heq | hΔ₁
      · exact apc1Witness_sound d₂ ρ hhyps fun γ hm =>
          match List.mem_cons.mp hm with
          | Or.inl h => h ▸ heq ▸ hs₁
          | Or.inr hm' => hΓ γ hm'
      · exact ⟨δ₁, hΔ₁, hs₁⟩
  | _, _, _, _, .dwphpElim a f π, ρ, hhyps, hΓ => by
      have hpick : ∃ y : Nat, evalTermPure ρ a = 0 ∨
          DWPHPWitness (fun x => evalTermPure (consEnv x ρ) f)
            (evalTermPure ρ a) (2 * evalTermPure ρ a) y := by
        by_cases ha0 : evalTermPure ρ a = 0
        · exact ⟨0, Or.inl ha0⟩
        · have hlt : evalTermPure ρ a < 2 * evalTermPure ρ a := by omega
          obtain ⟨y, hy⟩ := dwphp_witness_exists (evalTermPure ρ a)
            (fun x => evalTermPure (consEnv x ρ) f) (2 * evalTermPure ρ a) hlt
          exact ⟨y, Or.inr hy⟩
      obtain ⟨y, hy⟩ := hpick
      obtain ⟨δ, hm, hsat⟩ := apc1Witness_sound π (consEnv y ρ)
        (fun h' hh' => by
          rcases List.mem_cons.mp hh' with rfl | hrest
          · rcases hy with h0 | ⟨hyLt, hall0⟩
            · left; simpa only [evalTermPure_weaken] using h0
            · right; simp only [evalTermPure_weaken, evalTermPure_var, consEnv_zero]
              refine ⟨hyLt, fun x hx => ?_⟩
              simpa only [evalTermPure_rename, consEnv_liftRen, consEnv_tail] using hall0 x hx
          · obtain ⟨h0, hm0, rfl⟩ := List.mem_map.mp hrest
            rcases hhyps h0 hm0 with ha0 | ⟨hyLt, hall0⟩
            · left; simpa only [DWPHPHyp.rename, evalTermPure_weaken] using ha0
            · right; simp only [DWPHPHyp.rename, evalTermPure_weaken]
              exact ⟨hyLt, fun x hx => by
                simpa only [evalTermPure_rename, consEnv_liftRen, consEnv_tail] using hall0 x hx⟩)
        (fun γ hgm => by
          obtain ⟨γ₀, hm₀, rfl⟩ := List.mem_map.mp hgm
          simpa only [evalSigma1b_weaken] using hΓ γ₀ hm₀)
      obtain ⟨δ₀, hm₀, rfl⟩ := List.mem_map.mp hm
      rw [evalSigma1b_weaken] at hsat
      exact ⟨δ₀, hm₀, hsat⟩
  | _, _, _, _, .dwphpInst h hmem u π, ρ, hhyps, hΓ =>
      apc1Witness_sound π ρ hhyps fun γ hgm =>
        match List.mem_cons.mp hgm with
        | Or.inl heq => heq ▸ dwphpInst_sharp_sound ρ h (hhyps h hmem) u
        | Or.inr hm' => hΓ γ hm'
termination_by _ _ _ _ π => sizeOf π

/-- Semantic `dWPHP` witnessing predicate for `APC1WitnessProof`: any `wIn` checking `listConj Γ`
under `hyps` produces a `wOut` along `T` checking `listDisj Δ`. -/
def DWPHPWitnessesSequent {ctx : Nat} (hyps : List (DWPHPHyp ctx))
    (Γ Δ : List (Sigma1bFormula ctx)) (T : DWPHPQueryTree (ctx + 1)) : Prop :=
  ∀ (ρ : Fin ctx → Nat) (wIn wOut : Nat),
    (∀ h ∈ hyps, DWPHPHyp.Satisfied ρ h) →
    evalSharp (consEnv wIn ρ) (listConj Γ).checkWitForm = true →
    T.RelEval (consEnv wIn ρ) wOut →
    evalSharp (consEnv wOut ρ) (listDisj Δ).checkWitForm = true

/-- Helper: `checkWitForm` of `listConj (φ :: Γ)`. -/
theorem checkWit_listConj_cons {ctx : Nat} (ρ : Fin ctx → Nat)
    (φ : Sigma1bFormula ctx) (Γ : List (Sigma1bFormula ctx)) (w : Nat) :
    evalSharp (consEnv w ρ) (listConj (φ :: Γ)).checkWitForm = true ↔
      evalSharp (consEnv (fstNat w) ρ) φ.checkWitForm = true ∧
      evalSharp (consEnv (sndNat w) ρ) (listConj Γ).checkWitForm = true := by
  simp only [listConj, Sigma1bFormula.checkWitForm, evalSharp, Bool.and_eq_true,
    evalSharp_subst, env_substZero_fst, env_substZero_snd]

/-- Helper: `checkWitForm` of `listDisj (φ :: Δ)`. -/
theorem checkWit_listDisj_cons {ctx : Nat} (ρ : Fin ctx → Nat)
    (φ : Sigma1bFormula ctx) (Δ : List (Sigma1bFormula ctx)) (w : Nat) :
    evalSharp (consEnv w ρ) (listDisj (φ :: Δ)).checkWitForm = true ↔
      (fstNat w = 0 ∧ evalSharp (consEnv (sndNat w) ρ) φ.checkWitForm = true) ∨
      (fstNat w ≠ 0 ∧ evalSharp (consEnv (sndNat w) ρ) (listDisj Δ).checkWitForm = true) := by
  simp only [listDisj, Sigma1bFormula.checkWitForm, evalSharp, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, Ne, decide_eq_true_eq, evalSharp_subst, env_substZero_snd,
    evalTermPure_fstTerm, evalTermPure_var, evalTermPure_zeroTerm, consEnv_zero]

/-- Helper: `checkWitForm` of `.sharp q`. -/
theorem checkWit_sharp {ctx : Nat} (ρ : Fin ctx → Nat) (q : PV1SharpFormula ctx) (w : Nat) :
    evalSharp (consEnv w ρ) (Sigma1bFormula.sharp q).checkWitForm = true ↔ evalSharp ρ q = true := by
  simp only [Sigma1bFormula.checkWitForm, evalSharp_weaken]

/-- Helper: `checkWitForm` of `.conj φ ψ`. -/
theorem checkWit_conj {ctx : Nat} (ρ : Fin ctx → Nat)
    (φ ψ : Sigma1bFormula ctx) (w : Nat) :
    evalSharp (consEnv w ρ) (Sigma1bFormula.conj φ ψ).checkWitForm = true ↔
      evalSharp (consEnv (fstNat w) ρ) φ.checkWitForm = true ∧
      evalSharp (consEnv (sndNat w) ρ) ψ.checkWitForm = true := by
  simp only [Sigma1bFormula.checkWitForm, evalSharp, Bool.and_eq_true,
    evalSharp_subst, env_substZero_fst, env_substZero_snd]

/-- Helper: `checkWitForm` of `.disj φ ψ`. -/
theorem checkWit_disj {ctx : Nat} (ρ : Fin ctx → Nat)
    (φ ψ : Sigma1bFormula ctx) (w : Nat) :
    evalSharp (consEnv w ρ) (Sigma1bFormula.disj φ ψ).checkWitForm = true ↔
      (fstNat w = 0 ∧ evalSharp (consEnv (sndNat w) ρ) φ.checkWitForm = true) ∨
      (fstNat w ≠ 0 ∧ evalSharp (consEnv (sndNat w) ρ) ψ.checkWitForm = true) := by
  simp only [Sigma1bFormula.checkWitForm, evalSharp, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, Ne, decide_eq_true_eq, evalSharp_subst, env_substZero_snd,
    evalTermPure_fstTerm, evalTermPure_var, evalTermPure_zeroTerm, consEnv_zero]

/-- Helper: `checkWitForm` of `.bEx b body`. -/
theorem checkWit_bEx {ctx : Nat} (ρ : Fin ctx → Nat)
    (b : PV1Term false ctx) (body : Sigma1bFormula (ctx + 1)) (w : Nat) :
    evalSharp (consEnv w ρ) (Sigma1bFormula.bEx b body).checkWitForm = true ↔
      fstNat w ≤ evalTermPure ρ b ∧
      evalSharp (consEnv (sndNat w) (consEnv (fstNat w) ρ)) body.checkWitForm = true := by
  simp only [Sigma1bFormula.checkWitForm, evalSharp, Bool.and_eq_true, decide_eq_true_eq,
    evalTermPure_fstTerm, evalTermPure_var, evalTermPure_weaken, consEnv_zero, evalSharp_subst,
    env_substBEx]

/-- Collapse any `OracleQueryTree 1 ctx` over the trivial `.none` principle (`0` always solves
`trivialSearchProblem`) into an equivalent zero-query `DWPHPQueryTree ctx`. -/
private def oracleTreeNoneToDWPHP :
    {ctx : Nat} → OracleQueryTree 1 ctx → DWPHPQueryTree ctx
  | _, .leaf out => .leaf out
  | _, .branch c t e => .branch c (oracleTreeNoneToDWPHP t) (oracleTreeNoneToDWPHP e)
  | _, .ask _ cont => (oracleTreeNoneToDWPHP cont).subst (Fin.cases zeroTerm PV1Term.var)

/-- `oracleTreeNoneToDWPHP` always has zero `dWPHP` queries. -/
private theorem oracleTreeNoneToDWPHP_maxQueries :
    ∀ {ctx : Nat} (T : OracleQueryTree 1 ctx), (oracleTreeNoneToDWPHP T).maxQueries = 0
  | _, .leaf _ => rfl
  | _, .branch _ t e => by
      simp only [oracleTreeNoneToDWPHP, DWPHPQueryTree.maxQueries,
        oracleTreeNoneToDWPHP_maxQueries t, oracleTreeNoneToDWPHP_maxQueries e, Nat.max_self]
  | _, .ask _ cont => by
      simp only [oracleTreeNoneToDWPHP, DWPHPQueryTree.maxQueries_subst,
        oracleTreeNoneToDWPHP_maxQueries cont]

/-- `oracleTreeNoneToDWPHP` preserves evaluation against `(I : AxInstance .none 1).toSearchProblem`. -/
private theorem oracleTreeNoneToDWPHP_relEval :
    ∀ {ctx : Nat} (T : OracleQueryTree 1 ctx) (I : AxInstance .none 1)
      (ρ : Fin ctx → Nat) (y : Nat),
      (oracleTreeNoneToDWPHP T).RelEval ρ y → T.RelEval I.toSearchProblem ρ y
  | _, .leaf out, _, ρ, _, h => by cases h; exact .leaf out ρ
  | _, .branch c t e, I, ρ, y, h => by
      cases h with
      | branchTrue hc ht => exact .branchTrue hc (oracleTreeNoneToDWPHP_relEval t I ρ y ht)
      | branchFalse hc he => exact .branchFalse hc (oracleTreeNoneToDWPHP_relEval e I ρ y he)
  | _, .ask q cont, I, ρ, y, h => by
      change ((oracleTreeNoneToDWPHP cont).subst (Fin.cases zeroTerm PV1Term.var)).RelEval ρ y at h
      have hsub := DWPHPQueryTree.relEval_subst (Fin.cases zeroTerm PV1Term.var)
        (oracleTreeNoneToDWPHP cont) ρ y h
      have henv : (fun i => evalTermPure ρ (Fin.cases zeroTerm PV1Term.var i)) = consEnv 0 ρ := by
        funext i; cases i using Fin.cases <;> rfl
      rw [henv] at hsub
      have hsol : I.toSearchProblem.IsSolution (fun j => evalTermPure ρ (q j)) 0 := by
        simp only [AxInstance.toSearchProblem, trivialSearchProblem, PV1SearchProblem.IsSolution,
          evalTermPure_zeroTerm, evalPV1Pure, evalPV1_oneFunc]
        exact ⟨Nat.le_refl 0, trivial⟩
      exact .ask hsol (oracleTreeNoneToDWPHP_relEval cont I (consEnv 0 ρ) y hsub)

/-- Reorder witness pair for `L ++ ψ :: φ :: Γ₂` into `L ++ φ :: ψ :: Γ₂`. -/
def reorderTermL {ctx : Nat} :
    List (Sigma1bFormula ctx) → PV1Term false (ctx + 1) → PV1Term false (ctx + 1)
  | [], t => pairTerm (fstTerm (sndTerm t)) (pairTerm (fstTerm t) (sndTerm (sndTerm t)))
  | _ :: L', t => pairTerm (fstTerm t) (reorderTermL L' (sndTerm t))

/-- Witness preservation under `reorderTermL` for left-conjunction reordering. -/
theorem checkWit_reorderTermL {ctx : Nat} (Γ₂ : List (Sigma1bFormula ctx)) :
    ∀ (L : List (Sigma1bFormula ctx)) (φ ψ : Sigma1bFormula ctx)
      (t : PV1Term false (ctx + 1)) (w : Nat) (ρ : Fin ctx → Nat),
      evalSharp (consEnv (evalTermPure (consEnv w ρ) t) ρ)
        (listConj (L ++ ψ :: φ :: Γ₂)).checkWitForm = true →
      evalSharp (consEnv (evalTermPure (consEnv w ρ) (reorderTermL L t)) ρ)
        (listConj (L ++ φ :: ψ :: Γ₂)).checkWitForm = true
  | [], φ, ψ, t, w, ρ, ht => by
      rw [List.nil_append] at ht ⊢
      rw [checkWit_listConj_cons, checkWit_listConj_cons] at ht ⊢
      simp only [reorderTermL, evalTermPure_pairTerm, evalTermPure_fstTerm,
        evalTermPure_sndTerm, fstNat_pairNat, sndNat_pairNat]
      exact ⟨ht.2.1, ht.1, ht.2.2⟩
  | a :: L', φ, ψ, t, w, ρ, ht => by
      rw [List.cons_append, checkWit_listConj_cons] at ht
      rw [List.cons_append, reorderTermL, checkWit_listConj_cons]
      simp only [evalTermPure_pairTerm, evalTermPure_fstTerm, fstNat_pairNat, sndNat_pairNat]
      refine ⟨ht.1, ?_⟩
      rw [← evalTermPure_sndTerm] at ht
      exact checkWit_reorderTermL Γ₂ L' φ ψ (sndTerm t) w ρ ht.2

/-- Reorder disjunction witness tag from `L ++ φ :: ψ :: Δ₂` into `L ++ ψ :: φ :: Δ₂`. -/
def reorderTermR {ctx k : Nat} :
    List (Sigma1bFormula ctx) → PV1Term false k → PV1Term false k
  | [], t =>
      condSharp (.eq (fstTerm t) zeroTerm)
        (pairTerm oneTerm (pairTerm zeroTerm (sndTerm t)))
        (condSharp (.eq (fstTerm (sndTerm t)) zeroTerm)
          (pairTerm zeroTerm (sndTerm (sndTerm t)))
          (pairTerm oneTerm (pairTerm oneTerm (sndTerm (sndTerm t)))))
  | _ :: L', t =>
      condSharp (.eq (fstTerm t) zeroTerm) t (pairTerm oneTerm (reorderTermR L' (sndTerm t)))

/-- Witness preservation under `reorderTermR` for right-disjunction reordering. -/
theorem checkWit_reorderTermR {ctx k : Nat} (Δ₂ : List (Sigma1bFormula ctx)) :
    ∀ (L : List (Sigma1bFormula ctx)) (φ ψ : Sigma1bFormula ctx)
      (t : PV1Term false k) (ρ' : Fin k → Nat) (ρ : Fin ctx → Nat),
      evalSharp (consEnv (evalTermPure ρ' t) ρ)
        (listDisj (L ++ φ :: ψ :: Δ₂)).checkWitForm = true →
      evalSharp (consEnv (evalTermPure ρ' (reorderTermR L t)) ρ)
        (listDisj (L ++ ψ :: φ :: Δ₂)).checkWitForm = true
  | [], φ, ψ, t, ρ', ρ, ht => by
      rw [List.nil_append] at ht ⊢
      rw [checkWit_listDisj_cons] at ht
      rcases ht with ⟨h0, hφ⟩ | ⟨hne0, hrest⟩
      · simp only [reorderTermR, evalTermPure_condSharp, evalSharp, decide_eq_true_eq,
          evalTermPure_fstTerm, evalTermPure_zeroTerm, h0, ↓reduceIte]
        rw [checkWit_listDisj_cons]; right
        simp only [evalTermPure_pairTerm, evalTermPure_oneTerm, evalTermPure_zeroTerm,
          evalTermPure_sndTerm, fstNat_pairNat, sndNat_pairNat]
        refine ⟨Nat.one_ne_zero, ?_⟩
        rw [checkWit_listDisj_cons]
        simp only [fstNat_pairNat, sndNat_pairNat]
        exact Or.inl ⟨trivial, hφ⟩
      · rw [checkWit_listDisj_cons] at hrest
        rcases hrest with ⟨h1, hψ⟩ | ⟨hne1, hΔ₂⟩
        · simp only [reorderTermR, evalTermPure_condSharp, evalSharp, decide_eq_true_eq,
            evalTermPure_fstTerm, evalTermPure_sndTerm, evalTermPure_zeroTerm, hne0, h1, ↓reduceIte]
          rw [checkWit_listDisj_cons]
          simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_sndTerm,
            fstNat_pairNat, sndNat_pairNat]
          exact Or.inl ⟨trivial, hψ⟩
        · simp only [reorderTermR, evalTermPure_condSharp, evalSharp, decide_eq_true_eq,
            evalTermPure_fstTerm, evalTermPure_sndTerm, evalTermPure_zeroTerm, hne0, hne1, ↓reduceIte]
          rw [checkWit_listDisj_cons]; right
          simp only [evalTermPure_pairTerm, evalTermPure_oneTerm, evalTermPure_sndTerm,
            fstNat_pairNat, sndNat_pairNat]
          refine ⟨Nat.one_ne_zero, ?_⟩
          rw [checkWit_listDisj_cons]
          simp only [fstNat_pairNat, sndNat_pairNat]
          exact Or.inr ⟨Nat.one_ne_zero, hΔ₂⟩
  | a :: L', φ, ψ, t, ρ', ρ, ht => by
      rw [List.cons_append, checkWit_listDisj_cons] at ht
      rw [List.cons_append, reorderTermR]
      rcases ht with ⟨h0, ha⟩ | ⟨hne0, hrest⟩
      · simp only [evalTermPure_condSharp, evalSharp, decide_eq_true_eq,
          evalTermPure_fstTerm, evalTermPure_zeroTerm, h0, ↓reduceIte]
        rw [checkWit_listDisj_cons]; exact Or.inl ⟨h0, ha⟩
      · simp only [evalTermPure_condSharp, evalSharp, decide_eq_true_eq,
          evalTermPure_fstTerm, evalTermPure_zeroTerm, hne0, ↓reduceIte]
        rw [checkWit_listDisj_cons]; right
        simp only [evalTermPure_pairTerm, evalTermPure_oneTerm, fstNat_pairNat, sndNat_pairNat]
        refine ⟨Nat.one_ne_zero, ?_⟩
        rw [← evalTermPure_sndTerm] at hrest
        exact checkWit_reorderTermR Δ₂ L' φ ψ (sndTerm t) ρ' ρ hrest

/-- **Sequent Witnessing for `APC1WitnessProof` (`apc1Witness_sequent_witnessing`):**
Every derivation in `APC1WitnessProof Γ Δ hyps` constructively extracts a `DWPHPQueryTree` of
query depth `≤ π.dwphpDepth` witnessing `Γ ⊢ Δ` under the `dWPHP` invariants `hyps`. -/
theorem apc1Witness_sequent_witnessing :
    ∀ {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {hyps : List (DWPHPHyp ctx)}
      (π : APC1WitnessProof Γ Δ hyps),
      ∃ T : DWPHPQueryTree (ctx + 1),
        T.maxQueries ≤ π.dwphpDepth ∧ DWPHPWitnessesSequent hyps Γ Δ T
  | _, _, _, _, .liftPV1 π => by
      obtain ⟨I, T₀, _, hw⟩ := pv1PlusAx_sequent_witnessing π
      refine ⟨oracleTreeNoneToDWPHP T₀,
        by rw [oracleTreeNoneToDWPHP_maxQueries]; exact Nat.zero_le _,
        fun ρ wIn wOut _ hIn hrel =>
          hw ρ wIn wOut hIn (oracleTreeNoneToDWPHP_relEval T₀ I (consEnv wIn ρ) wOut hrel)⟩
  | _, _, _, _, .weakenL π => by
      obtain ⟨T, hq, hw⟩ := apc1Witness_sequent_witnessing π
      refine ⟨T.subst (substZeroInPlace (sndTerm (.var 0))),
        by rw [DWPHPQueryTree.maxQueries_subst]; exact hq, fun ρ wIn wOut hhyps hIn hrel => ?_⟩
      rw [checkWit_listConj_cons] at hIn
      have hrel' := T.relEval_subst (substZeroInPlace (sndTerm (.var 0))) (consEnv wIn ρ) wOut hrel
      have henv : (fun i => evalTermPure (consEnv wIn ρ) (substZeroInPlace (sndTerm (.var 0)) i)) =
          consEnv (sndNat wIn) ρ := by
        funext i; cases i using Fin.cases with
        | zero => simp [substZeroInPlace, evalTermPure_sndTerm]
        | succ j => rfl
      rw [henv] at hrel'
      exact hw ρ (sndNat wIn) wOut hhyps hIn.2 hrel'
  | _, _, _, _, .weakenR π => by
      obtain ⟨T, hq, hw⟩ := apc1Witness_sequent_witnessing π
      refine ⟨T.mapOut (pairTerm oneTerm (.var 0)),
        by rw [DWPHPQueryTree.maxQueries_mapOut]; exact hq, fun ρ wIn wOut hhyps hIn hrel => ?_⟩
      obtain ⟨z, hz, rfl⟩ := T.relEval_mapOut (pairTerm oneTerm (.var 0)) (consEnv wIn ρ) wOut hrel
      rw [checkWit_listDisj_cons]; right
      simp only [evalTermPure_pairTerm, evalTermPure_oneTerm, evalTermPure_var, consEnv_zero,
        fstNat_pairNat, sndNat_pairNat]
      exact ⟨Nat.one_ne_zero, hw ρ wIn z hhyps hIn hz⟩
  | ctx, _, _, _, .contractL (φ := φ) (Γ := Γ₀) π => by
      obtain ⟨T, hq, hw⟩ := apc1Witness_sequent_witnessing π
      let σ : Fin (ctx + 1) → PV1Term false (ctx + 1) :=
        substZeroInPlace (pairTerm (fstTerm (.var 0)) (.var 0))
      refine ⟨T.subst σ, by rw [DWPHPQueryTree.maxQueries_subst]; exact hq,
        fun ρ wIn wOut hhyps hIn hrel => ?_⟩
      have hInPair := hIn
      rw [checkWit_listConj_cons] at hIn
      have hrel' := T.relEval_subst σ (consEnv wIn ρ) wOut hrel
      have henv : (fun i => evalTermPure (consEnv wIn ρ) (σ i)) =
          consEnv (pairNat (fstNat wIn) wIn) ρ := by
        funext i; cases i using Fin.cases with
        | zero => simp [σ, substZeroInPlace, evalTermPure_pairTerm, evalTermPure_fstTerm]
        | succ j => rfl
      rw [henv] at hrel'
      exact hw ρ (pairNat (fstNat wIn) wIn) wOut hhyps (by
        rw [checkWit_listConj_cons, fstNat_pairNat, sndNat_pairNat]; exact ⟨hIn.1, hInPair⟩) hrel'
  | ctx, _, _, _, .contractR π => by
      obtain ⟨T, hq, hw⟩ := apc1Witness_sequent_witnessing π
      let tagCheck : PV1SharpFormula (ctx + 1 + 1) := .eq (fstTerm (.var 0)) zeroTerm
      let payload : PV1Term false (ctx + 1 + 1) := sndTerm (.var 0)
      let g : PV1Term false (ctx + 1 + 1) :=
        condSharp tagCheck (.var 0) payload
      refine ⟨T.mapOut g, by rw [DWPHPQueryTree.maxQueries_mapOut]; exact hq,
        fun ρ wIn wOut hhyps hIn hrel => ?_⟩
      obtain ⟨z, hz, rfl⟩ := T.relEval_mapOut g (consEnv wIn ρ) wOut hrel
      have hz' := hw ρ wIn z hhyps hIn hz
      rw [checkWit_listDisj_cons] at hz'
      rcases hz' with ⟨h0, hφ⟩ | ⟨hne0, hrest⟩
      · simp only [g, tagCheck, evalTermPure_condSharp, evalSharp, decide_eq_true_eq,
          evalTermPure_fstTerm, evalTermPure_var, evalTermPure_zeroTerm, consEnv_zero,
          h0, ↓reduceIte]
        rw [checkWit_listDisj_cons]; exact Or.inl ⟨h0, hφ⟩
      · simp only [g, tagCheck, payload, evalTermPure_condSharp, evalSharp, decide_eq_true_eq,
          evalTermPure_fstTerm, evalTermPure_var, evalTermPure_zeroTerm, consEnv_zero,
          hne0, ↓reduceIte, evalTermPure_sndTerm]
        exact hrest
  | ctx, _, _, _, .exchangeL (Γ₁ := Γ₁) (Γ₂ := Γ₂) (φ := φ) (ψ := ψ) π => by
      obtain ⟨T, hq, hw⟩ := apc1Witness_sequent_witnessing π
      let rt := reorderTermL Γ₁ (.var 0)
      refine ⟨T.subst (substZeroInPlace rt),
        by rw [DWPHPQueryTree.maxQueries_subst]; exact hq, fun ρ wIn wOut hhyps hIn hrel => ?_⟩
      have hrel' := T.relEval_subst (substZeroInPlace rt) (consEnv wIn ρ) wOut hrel
      have henv : (fun i => evalTermPure (consEnv wIn ρ) (substZeroInPlace rt i)) =
          consEnv (evalTermPure (consEnv wIn ρ) rt) ρ := by
        funext i; cases i using Fin.cases <;> rfl
      rw [henv] at hrel'
      exact hw ρ _ wOut hhyps (checkWit_reorderTermL Γ₂ Γ₁ φ ψ (.var 0) wIn ρ hIn) hrel'
  | ctx, _, _, _, .exchangeR (Δ₁ := Δ₁) (Δ₂ := Δ₂) (φ := φ) (ψ := ψ) π => by
      obtain ⟨T, hq, hw⟩ := apc1Witness_sequent_witnessing π
      let rr : PV1Term false (ctx + 1 + 1) := reorderTermR Δ₁ (.var 0)
      refine ⟨T.mapOut rr,
        by rw [DWPHPQueryTree.maxQueries_mapOut]; exact hq, fun ρ wIn wOut hhyps hIn hrel => ?_⟩
      obtain ⟨z, hz, rfl⟩ := T.relEval_mapOut rr (consEnv wIn ρ) wOut hrel
      exact checkWit_reorderTermR Δ₂ Δ₁ φ ψ (.var 0) (consEnv z (consEnv wIn ρ)) ρ
        (by simpa only [evalTermPure_var, consEnv_zero] using hw ρ wIn z hhyps hIn hz)
  | ctx, _, _, _, .sharpConjR (q₁ := q₁) d₁ d₂ => by
      obtain ⟨T₁, hq₁, hw₁⟩ := apc1Witness_sequent_witnessing d₁
      obtain ⟨T₂, hq₂, hw₂⟩ := apc1Witness_sequent_witnessing d₂
      let T : DWPHPQueryTree (ctx + 1) := .branch (q₁.rename Fin.succ) T₂ T₁
      refine ⟨T, ?_, fun ρ wIn wOut hhyps hIn hrel => ?_⟩
      · simp only [T, DWPHPQueryTree.maxQueries, APC1WitnessProof.dwphpDepth]
        exact Nat.max_le.mpr ⟨Nat.le_trans hq₂ (Nat.le_max_right _ _),
          Nat.le_trans hq₁ (Nat.le_max_left _ _)⟩
      · dsimp only [T] at hrel
        cases hrel with
        | branchTrue hc ht =>
            rw [evalSharp_weaken] at hc
            have h2 := hw₂ ρ wIn wOut hhyps hIn ht
            rw [checkWit_listDisj_cons] at h2 ⊢
            rcases h2 with ⟨h0, hq₂t⟩ | ⟨hne0, hΔ⟩
            · left; refine ⟨h0, ?_⟩
              rw [checkWit_sharp] at hq₂t ⊢
              simp only [evalSharp, Bool.and_eq_true]
              exact ⟨hc, hq₂t⟩
            · exact Or.inr ⟨hne0, hΔ⟩
        | branchFalse hc he =>
            rw [evalSharp_weaken] at hc
            have h1 := hw₁ ρ wIn wOut hhyps hIn he
            rw [checkWit_listDisj_cons] at h1 ⊢
            rcases h1 with ⟨_, hq₁t⟩ | ⟨hne0, hΔ⟩
            · rw [checkWit_sharp] at hq₁t; rw [hq₁t] at hc; cases hc
            · exact Or.inr ⟨hne0, hΔ⟩
  | ctx, _, _, _, .sharpDisjL (q₁ := q₁) d₁ d₂ => by
      obtain ⟨T₁, hq₁, hw₁⟩ := apc1Witness_sequent_witnessing d₁
      obtain ⟨T₂, hq₂, hw₂⟩ := apc1Witness_sequent_witnessing d₂
      let T : DWPHPQueryTree (ctx + 1) := .branch (q₁.rename Fin.succ) T₁ T₂
      refine ⟨T, ?_, fun ρ wIn wOut hhyps hIn hrel => ?_⟩
      · simp only [T, DWPHPQueryTree.maxQueries, APC1WitnessProof.dwphpDepth]
        exact Nat.max_le.mpr ⟨Nat.le_trans hq₁ (Nat.le_max_left _ _),
          Nat.le_trans hq₂ (Nat.le_max_right _ _)⟩
      · rw [checkWit_listConj_cons, checkWit_sharp] at hIn
        simp only [evalSharp, Bool.or_eq_true] at hIn
        dsimp only [T] at hrel
        cases hrel with
        | branchTrue hc ht =>
            rw [evalSharp_weaken] at hc
            refine hw₁ ρ wIn wOut hhyps ?_ ht
            rw [checkWit_listConj_cons, checkWit_sharp]; exact ⟨hc, hIn.2⟩
        | branchFalse hc he =>
            rw [evalSharp_weaken] at hc
            rcases hIn.1 with h1 | h2
            · rw [h1] at hc; cases hc
            · refine hw₂ ρ wIn wOut hhyps ?_ he
              rw [checkWit_listConj_cons, checkWit_sharp]; exact ⟨h2, hIn.2⟩
  | ctx, _, _, _, .sharpImplL (q₁ := q₁) (q₂ := q₂) d₁ d₂ => by
      obtain ⟨T₁, hq₁, hw₁⟩ := apc1Witness_sequent_witnessing d₁
      obtain ⟨T₂, hq₂, hw₂⟩ := apc1Witness_sequent_witnessing d₂
      let σ₂ : Fin (ctx + 1) → PV1Term false (ctx + 1) :=
        substZeroInPlace (pairTerm zeroTerm (sndTerm (.var 0)))
      let σ₁ : Fin (ctx + 1) → PV1Term false (ctx + 1) :=
        substZeroInPlace (sndTerm (.var 0))
      let post₁ : PV1Term false (ctx + 1 + 1) := sndTerm (.var 0)
      let T : DWPHPQueryTree (ctx + 1) :=
        .branch (q₁.rename Fin.succ) (T₂.subst σ₂) ((T₁.subst σ₁).mapOut post₁)
      refine ⟨T, ?_, fun ρ wIn wOut hhyps hIn hrel => ?_⟩
      · simp only [T, DWPHPQueryTree.maxQueries, DWPHPQueryTree.maxQueries_subst,
          DWPHPQueryTree.maxQueries_mapOut, APC1WitnessProof.dwphpDepth]
        exact Nat.max_le.mpr ⟨Nat.le_trans hq₂ (Nat.le_max_right _ _),
          Nat.le_trans hq₁ (Nat.le_max_left _ _)⟩
      · rw [checkWit_listConj_cons, checkWit_sharp] at hIn
        simp only [evalSharp, Bool.or_eq_true, Bool.not_eq_true'] at hIn
        dsimp only [T] at hrel
        cases hrel with
        | branchTrue hc ht =>
            rw [evalSharp_weaken] at hc
            rcases hIn.1 with h1 | hq₂
            · rw [hc] at h1; cases h1
            · have ht' := T₂.relEval_subst σ₂ (consEnv wIn ρ) wOut ht
              have henv2 : (fun i => evalTermPure (consEnv wIn ρ) (σ₂ i)) =
                  consEnv (pairNat 0 (sndNat wIn)) ρ := by
                funext i; cases i using Fin.cases with
                | zero => simp [σ₂, substZeroInPlace, evalTermPure_pairTerm, evalTermPure_zeroTerm,
                    evalTermPure_sndTerm]
                | succ j => rfl
              rw [henv2] at ht'
              exact hw₂ ρ (pairNat 0 (sndNat wIn)) wOut hhyps (by
                rw [checkWit_listConj_cons, checkWit_sharp, sndNat_pairNat]
                exact ⟨hq₂, hIn.2⟩) ht'
        | branchFalse hc he =>
            rw [evalSharp_weaken] at hc
            obtain ⟨z, hz, rfl⟩ := DWPHPQueryTree.relEval_mapOut post₁ (T₁.subst σ₁)
              (consEnv wIn ρ) wOut he
            have hz' := T₁.relEval_subst σ₁ (consEnv wIn ρ) z hz
            have henv1 : (fun i => evalTermPure (consEnv wIn ρ) (σ₁ i)) =
                consEnv (sndNat wIn) ρ := by
              funext i; cases i using Fin.cases with
              | zero => simp [σ₁, substZeroInPlace, evalTermPure_sndTerm]
              | succ j => rfl
            rw [henv1] at hz'
            have hres := hw₁ ρ (sndNat wIn) z hhyps hIn.2 hz'
            rw [checkWit_listDisj_cons] at hres
            rcases hres with ⟨_, hq₁t⟩ | ⟨_, hΔ⟩
            · rw [checkWit_sharp] at hq₁t; rw [hq₁t] at hc; cases hc
            · simpa only [post₁, evalTermPure_sndTerm, evalTermPure_var, consEnv_zero] using hΔ
  | ctx, _, _, _, .sAllL (q := q) t π => by
      obtain ⟨T, hq, hw⟩ := apc1Witness_sequent_witnessing π
      let σ : Fin (ctx + 1) → PV1Term false (ctx + 1) :=
        substZeroInPlace (pairTerm zeroTerm (sndTerm (sndTerm (.var 0))))
      refine ⟨T.subst σ, by rw [DWPHPQueryTree.maxQueries_subst]; exact hq,
        fun ρ wIn wOut hhyps hIn hrel => ?_⟩
      rw [checkWit_listConj_cons, checkWit_sharp] at hIn
      have hIn2 := hIn.2
      rw [checkWit_listConj_cons, checkWit_sharp] at hIn2
      rw [evalSharp, decide_eq_true_eq, evalTermPure_bitLenTerm'] at hIn
      have hAll := hIn2.1
      rw [evalSharp_sAll_iff] at hAll
      have hrel' := T.relEval_subst σ (consEnv wIn ρ) wOut hrel
      have henv : (fun i => evalTermPure (consEnv wIn ρ) (σ i)) =
          consEnv (pairNat 0 (sndNat (sndNat wIn))) ρ := by
        funext i; cases i using Fin.cases with
        | zero => simp [σ, substZeroInPlace, evalTermPure_pairTerm, evalTermPure_zeroTerm,
            evalTermPure_sndTerm]
        | succ j => rfl
      rw [henv] at hrel'
      refine hw ρ (pairNat 0 (sndNat (sndNat wIn))) wOut hhyps ?_ hrel'
      rw [checkWit_listConj_cons, checkWit_sharp, sndNat_pairNat]
      refine ⟨?_, hIn2.2⟩
      rw [KPTStudentTeacherAndT12PLS.evalSharp_substOne]
      exact hAll _ hIn.1
  | ctx, _, _, _, .sAllR (b := b) (q := q) π => by
      obtain ⟨T, hq, hw⟩ := apc1Witness_sequent_witnessing π
      let ce : PV1Term false (ctx + 1) := (sAllCounterexTerm b q).rename Fin.succ
      let cond : PV1SharpFormula (ctx + 1) := (PV1SharpFormula.sAll b q).rename Fin.succ
      let σ : Fin (ctx + 2) → PV1Term false (ctx + 1) :=
        Fin.cases (pairTerm zeroTerm (.var 0)) (Fin.cases ce (fun i => .var i.succ))
      let post : DWPHPQueryTree (ctx + 1) :=
        .branch cond (.leaf (pairTerm zeroTerm zeroTerm)) (T.subst σ)
      refine ⟨post, ?_, fun ρ wIn wOut hhyps hIn hrel => ?_⟩
      · simp only [post, DWPHPQueryTree.maxQueries, DWPHPQueryTree.maxQueries_subst,
          APC1WitnessProof.dwphpDepth, Nat.zero_le, Nat.max_eq_right]
        exact hq
      · dsimp only [post] at hrel
        cases hrel with
        | branchTrue hc ht =>
            cases ht
            rw [evalSharp_weaken] at hc
            rw [checkWit_listDisj_cons]; left
            simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, fstNat_pairNat,
              sndNat_pairNat, checkWit_sharp]
            exact ⟨trivial, hc⟩
        | branchFalse hc he =>
            rw [evalSharp_weaken] at hc
            have hce := evalSharp_sAllCounterexTerm ρ b q hc
            let y := evalTermPure ρ (sAllCounterexTerm b q)
            have hy : y ≤ bitLen (evalTermPure ρ b) := hce.1
            have hfalse : evalSharp (consEnv y ρ) q = false := hce.2
            have he' := T.relEval_subst σ (consEnv wIn ρ) wOut he
            have henv : (fun i => evalTermPure (consEnv wIn ρ) (σ i)) =
                consEnv (pairNat 0 wIn) (consEnv y ρ) := by
              funext i; cases i using Fin.cases with
              | zero => simp [σ, evalTermPure_pairTerm, evalTermPure_zeroTerm]
              | succ j =>
                  cases j using Fin.cases with
                  | zero =>
                      change evalTermPure (consEnv wIn ρ) ce = y
                      simp [ce, evalTermPure_weaken, y]
                  | succ k => rfl
            rw [henv] at he'
            have hres := hw (consEnv y ρ) (pairNat 0 wIn) wOut
              (hyps_rename_sound y ρ hhyps)
              (by
                rw [checkWit_listConj_cons, checkWit_sharp, sndNat_pairNat,
                  listConj_map_rename, evalSharp_checkWit_rename]
                refine ⟨?_, hIn⟩
                simp only [evalSharp, decide_eq_true_eq, evalTermPure_var,
                  evalTermPure_bitLenTerm', evalTermPure_weaken, consEnv_zero]
                exact hy)
              he'
            rw [checkWit_listDisj_cons] at hres
            rcases hres with ⟨_, hqT⟩ | ⟨hne, hΔ⟩
            · rw [checkWit_sharp] at hqT
              exact absurd hqT (by simp [hfalse])
            · rw [listDisj_map_rename, evalSharp_checkWit_rename] at hΔ
              rw [checkWit_listDisj_cons]; exact Or.inr ⟨hne, hΔ⟩
  | ctx, _, _, _, .sExL (b := b) (q := q) π => by
      obtain ⟨T, hq, hw⟩ := apc1Witness_sequent_witnessing π
      let wWit : PV1Term false (ctx + 1) := (sExWitnessTerm b q).rename Fin.succ
      let σ : Fin (ctx + 2) → PV1Term false (ctx + 1) :=
        Fin.cases (pairTerm zeroTerm (pairTerm zeroTerm (sndTerm (.var 0))))
          (Fin.cases wWit (fun i => .var i.succ))
      refine ⟨T.subst σ, by rw [DWPHPQueryTree.maxQueries_subst]; exact hq,
        fun ρ wIn wOut hhyps hIn hrel => ?_⟩
      rw [checkWit_listConj_cons, checkWit_sharp] at hIn
      have hEx := evalSharp_sExWitnessTerm ρ b q hIn.1
      let y := evalTermPure ρ (sExWitnessTerm b q)
      have hy : y ≤ bitLen (evalTermPure ρ b) := hEx.1
      have hqT : evalSharp (consEnv y ρ) q = true := hEx.2
      have hrel' := T.relEval_subst σ (consEnv wIn ρ) wOut hrel
      have henv : (fun i => evalTermPure (consEnv wIn ρ) (σ i)) =
          consEnv (pairNat 0 (pairNat 0 (sndNat wIn))) (consEnv y ρ) := by
        funext i; cases i using Fin.cases with
        | zero => simp [σ, evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_sndTerm]
        | succ j =>
            cases j using Fin.cases with
            | zero =>
                change evalTermPure (consEnv wIn ρ) wWit = y
                simp [wWit, evalTermPure_weaken, y]
            | succ k => rfl
      rw [henv] at hrel'
      have hres := hw (consEnv y ρ) (pairNat 0 (pairNat 0 (sndNat wIn))) wOut
        (hyps_rename_sound y ρ hhyps)
        (by
          rw [checkWit_listConj_cons, checkWit_sharp, sndNat_pairNat,
            checkWit_listConj_cons, checkWit_sharp, sndNat_pairNat,
            listConj_map_rename, evalSharp_checkWit_rename]
          refine ⟨?_, hqT, hIn.2⟩
          simp only [evalSharp, decide_eq_true_eq, evalTermPure_var,
            evalTermPure_bitLenTerm', evalTermPure_weaken, consEnv_zero]
          exact hy)
        hrel'
      rwa [listDisj_map_rename, evalSharp_checkWit_rename] at hres
  | ctx, _, _, _, .sExR (q := q) t π => by
      obtain ⟨T, hq, hw⟩ := apc1Witness_sequent_witnessing π
      let σ : Fin (ctx + 1) → PV1Term false (ctx + 1) :=
        substZeroInPlace (sndTerm (.var 0))
      refine ⟨T.subst σ, by rw [DWPHPQueryTree.maxQueries_subst]; exact hq,
        fun ρ wIn wOut hhyps hIn hrel => ?_⟩
      rw [checkWit_listConj_cons, checkWit_sharp] at hIn
      simp only [evalSharp, decide_eq_true_eq, evalTermPure_bitLenTerm'] at hIn
      have hrel' := T.relEval_subst σ (consEnv wIn ρ) wOut hrel
      have henv : (fun i => evalTermPure (consEnv wIn ρ) (σ i)) = consEnv (sndNat wIn) ρ := by
        funext i; cases i using Fin.cases with
        | zero => simp [σ, substZeroInPlace, evalTermPure_sndTerm]
        | succ j => rfl
      rw [henv] at hrel'
      have hres := hw ρ (sndNat wIn) wOut hhyps hIn.2 hrel'
      rw [checkWit_listDisj_cons] at hres ⊢
      rcases hres with ⟨h0, hqt⟩ | ⟨hne, hΔ⟩
      · left; refine ⟨h0, ?_⟩
        rw [checkWit_sharp] at hqt ⊢
        rw [evalSharp_sEx_iff]
        refine ⟨evalTermPure ρ t, hIn.1, ?_⟩
        rwa [← KPTStudentTeacherAndT12PLS.evalSharp_substOne ρ t q]
      · exact Or.inr ⟨hne, hΔ⟩
  | ctx, _, _, _, .conjL π => by
      obtain ⟨T, hq, hw⟩ := apc1Witness_sequent_witnessing π
      let σ : Fin (ctx + 1) → PV1Term false (ctx + 1) :=
        substZeroInPlace (pairTerm (fstTerm (fstTerm (.var 0)))
          (pairTerm (sndTerm (fstTerm (.var 0))) (sndTerm (.var 0))))
      refine ⟨T.subst σ, by rw [DWPHPQueryTree.maxQueries_subst]; exact hq,
        fun ρ wIn wOut hhyps hIn hrel => ?_⟩
      rw [checkWit_listConj_cons, checkWit_conj] at hIn
      have hrel' := T.relEval_subst σ (consEnv wIn ρ) wOut hrel
      have henv : (fun i => evalTermPure (consEnv wIn ρ) (σ i)) =
          consEnv (pairNat (fstNat (fstNat wIn)) (pairNat (sndNat (fstNat wIn)) (sndNat wIn))) ρ := by
        funext i; cases i using Fin.cases with
        | zero => simp [σ, substZeroInPlace, evalTermPure_pairTerm, evalTermPure_fstTerm,
            evalTermPure_sndTerm]
        | succ j => rfl
      rw [henv] at hrel'
      refine hw ρ _ wOut hhyps ?_ hrel'
      rw [checkWit_listConj_cons, fstNat_pairNat, sndNat_pairNat,
        checkWit_listConj_cons, fstNat_pairNat, sndNat_pairNat]
      exact ⟨hIn.1.1, hIn.1.2, hIn.2⟩
  | ctx, _, _, _, .conjR (φ := φ) d₁ d₂ => by
      obtain ⟨T₁, hq₁, hw₁⟩ := apc1Witness_sequent_witnessing d₁
      obtain ⟨T₂, hq₂, hw₂⟩ := apc1Witness_sequent_witnessing d₂
      let post : DWPHPQueryTree (ctx + 2) :=
        .branch (.eq (fstTerm (.var 0)) zeroTerm)
          ((T₂.rename Fin.succ).mapOut
            (condSharp (.eq (fstTerm (.var 0)) zeroTerm)
              (pairTerm zeroTerm (pairTerm (sndTerm (.var 1)) (sndTerm (.var 0))))
              (.var 0)))
          (.leaf (.var 0))
      let T : DWPHPQueryTree (ctx + 1) := T₁.bind post
      refine ⟨T, ?_, fun ρ wIn wOut hhyps hIn hrel => ?_⟩
      · have hb := DWPHPQueryTree.maxQueries_bind T₁ post
        simp only [post, DWPHPQueryTree.maxQueries, DWPHPQueryTree.maxQueries_mapOut,
          DWPHPQueryTree.maxQueries_rename, Nat.max_zero] at hb
        simp only [T, APC1WitnessProof.dwphpDepth]
        exact Nat.le_trans hb (Nat.add_le_add hq₁ hq₂)
      · obtain ⟨z₁, hz₁, hpost⟩ := DWPHPQueryTree.relEval_bind T₁ post (consEnv wIn ρ) wOut hrel
        have h1 := hw₁ ρ wIn z₁ hhyps hIn hz₁
        rw [checkWit_listDisj_cons] at h1
        dsimp only [post] at hpost
        cases hpost with
        | branchTrue hc ht =>
            simp only [evalSharp, decide_eq_true_eq, evalTermPure_fstTerm, evalTermPure_var,
              evalTermPure_zeroTerm, consEnv_zero] at hc
            have hφ : evalSharp (consEnv (sndNat z₁) ρ) φ.checkWitForm = true := by
              rcases h1 with ⟨_, hφ⟩ | ⟨hne, _⟩
              · exact hφ
              · exact absurd hc hne
            obtain ⟨z₂, hz₂, rfl⟩ := DWPHPQueryTree.relEval_mapOut _ (T₂.rename Fin.succ)
              (consEnv z₁ (consEnv wIn ρ)) wOut ht
            have hz₂' := T₂.relEval_rename Fin.succ (consEnv z₁ (consEnv wIn ρ)) z₂ hz₂
            have h2 := hw₂ ρ wIn z₂ hhyps hIn hz₂'
            rw [checkWit_listDisj_cons] at h2
            simp only [evalTermPure_condSharp, evalSharp, decide_eq_true_eq, evalTermPure_fstTerm,
              evalTermPure_var, evalTermPure_zeroTerm, consEnv_zero]
            rcases h2 with ⟨h0, hψ⟩ | ⟨hne, hΔ⟩
            · simp only [h0, ↓reduceIte]
              rw [checkWit_listDisj_cons]; left
              simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_sndTerm,
                evalTermPure_var, consEnv_zero, consEnv_succ, fstNat_pairNat, sndNat_pairNat,
                checkWit_conj]
              exact ⟨trivial, hφ, hψ⟩
            · simp only [hne, ↓reduceIte]
              rw [checkWit_listDisj_cons]; exact Or.inr ⟨hne, hΔ⟩
        | branchFalse hc he =>
            simp only [evalSharp, decide_eq_false_iff_not, evalTermPure_fstTerm, evalTermPure_var,
              evalTermPure_zeroTerm, consEnv_zero] at hc
            cases he
            rw [checkWit_listDisj_cons]
            rcases h1 with ⟨h0, _⟩ | ⟨hne, hΔ⟩
            · exact absurd h0 hc
            · simp only [evalTermPure_var, consEnv_zero]; exact Or.inr ⟨hne, hΔ⟩
  | ctx, _, _, _, .disjL (φ := φ) (ψ := ψ) d₁ d₂ => by
      obtain ⟨T₁, hq₁, hw₁⟩ := apc1Witness_sequent_witnessing d₁
      obtain ⟨T₂, hq₂, hw₂⟩ := apc1Witness_sequent_witnessing d₂
      let σ : Fin (ctx + 1) → PV1Term false (ctx + 1) :=
        substZeroInPlace (pairTerm (sndTerm (fstTerm (.var 0))) (sndTerm (.var 0)))
      let T : DWPHPQueryTree (ctx + 1) :=
        .branch (.eq (fstTerm (fstTerm (.var 0))) zeroTerm) (T₁.subst σ) (T₂.subst σ)
      refine ⟨T, ?_, fun ρ wIn wOut hhyps hIn hrel => ?_⟩
      · simp only [T, DWPHPQueryTree.maxQueries, DWPHPQueryTree.maxQueries_subst,
          APC1WitnessProof.dwphpDepth]
        exact Nat.max_le.mpr ⟨Nat.le_trans hq₁ (Nat.le_max_left _ _),
          Nat.le_trans hq₂ (Nat.le_max_right _ _)⟩
      · rw [checkWit_listConj_cons, checkWit_disj] at hIn
        have henv : (fun i => evalTermPure (consEnv wIn ρ) (σ i)) =
            consEnv (pairNat (sndNat (fstNat wIn)) (sndNat wIn)) ρ := by
          funext i; cases i using Fin.cases with
          | zero => simp [σ, substZeroInPlace, evalTermPure_pairTerm, evalTermPure_fstTerm,
              evalTermPure_sndTerm]
          | succ j => rfl
        dsimp only [T] at hrel
        cases hrel with
        | branchTrue hc ht =>
            simp only [evalSharp, decide_eq_true_eq, evalTermPure_fstTerm, evalTermPure_var,
              evalTermPure_zeroTerm, consEnv_zero] at hc
            have hφ : evalSharp (consEnv (sndNat (fstNat wIn)) ρ) φ.checkWitForm = true := by
              rcases hIn.1 with ⟨_, hφ⟩ | ⟨hne, _⟩
              · exact hφ
              · exact absurd hc hne
            have ht' := T₁.relEval_subst σ (consEnv wIn ρ) wOut ht
            rw [henv] at ht'
            exact hw₁ ρ _ wOut hhyps (by
              rw [checkWit_listConj_cons, fstNat_pairNat, sndNat_pairNat]; exact ⟨hφ, hIn.2⟩) ht'
        | branchFalse hc he =>
            simp only [evalSharp, decide_eq_false_iff_not, evalTermPure_fstTerm, evalTermPure_var,
              evalTermPure_zeroTerm, consEnv_zero] at hc
            have hψ : evalSharp (consEnv (sndNat (fstNat wIn)) ρ) ψ.checkWitForm = true := by
              rcases hIn.1 with ⟨h0, _⟩ | ⟨_, hψ⟩
              · exact absurd h0 hc
              · exact hψ
            have he' := T₂.relEval_subst σ (consEnv wIn ρ) wOut he
            rw [henv] at he'
            exact hw₂ ρ _ wOut hhyps (by
              rw [checkWit_listConj_cons, fstNat_pairNat, sndNat_pairNat]; exact ⟨hψ, hIn.2⟩) he'
  | ctx, _, _, _, .disjR π => by
      obtain ⟨T, hq, hw⟩ := apc1Witness_sequent_witnessing π
      let tag0 : PV1SharpFormula (ctx + 1 + 1) := .eq (fstTerm (.var 0)) zeroTerm
      let tag1 : PV1SharpFormula (ctx + 1 + 1) := .eq (fstTerm (sndTerm (.var 0))) zeroTerm
      let post : PV1Term false (ctx + 1 + 1) :=
        condSharp tag0
          (pairTerm zeroTerm (pairTerm zeroTerm (sndTerm (.var 0))))
          (condSharp tag1
            (pairTerm zeroTerm (pairTerm oneTerm (sndTerm (sndTerm (.var 0)))))
            (pairTerm oneTerm (sndTerm (sndTerm (.var 0)))))
      refine ⟨T.mapOut post, by rw [DWPHPQueryTree.maxQueries_mapOut]; exact hq,
        fun ρ wIn wOut hhyps hIn hrel => ?_⟩
      obtain ⟨z, hz, rfl⟩ := T.relEval_mapOut post (consEnv wIn ρ) wOut hrel
      have hz' := hw ρ wIn z hhyps hIn hz
      rw [checkWit_listDisj_cons] at hz'
      simp only [post, tag0, tag1, evalTermPure_condSharp, evalSharp, decide_eq_true_eq,
        evalTermPure_fstTerm, evalTermPure_var, evalTermPure_zeroTerm, consEnv_zero]
      rcases hz' with ⟨h0, hφ⟩ | ⟨hne0, hrest⟩
      · simp only [h0, ↓reduceIte]
        rw [checkWit_listDisj_cons]; left
        simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_sndTerm,
          evalTermPure_var, consEnv_zero, fstNat_pairNat, sndNat_pairNat, checkWit_disj]
        exact ⟨trivial, Or.inl ⟨trivial, hφ⟩⟩
      · simp only [hne0, ↓reduceIte]
        rw [checkWit_listDisj_cons] at hrest
        rcases hrest with ⟨h1, hψ⟩ | ⟨hne1, hΔ⟩
        · simp only [evalTermPure_sndTerm, evalTermPure_var, consEnv_zero, h1, ↓reduceIte]
          rw [checkWit_listDisj_cons]; left
          simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_oneTerm,
            evalTermPure_sndTerm, evalTermPure_var, consEnv_zero, fstNat_pairNat, sndNat_pairNat,
            checkWit_disj]
          exact ⟨trivial, Or.inr ⟨Nat.one_ne_zero, hψ⟩⟩
        · simp only [evalTermPure_sndTerm, evalTermPure_var, consEnv_zero, hne1, ↓reduceIte]
          rw [checkWit_listDisj_cons]; right
          simp only [evalTermPure_pairTerm, evalTermPure_oneTerm, evalTermPure_sndTerm,
            evalTermPure_var, consEnv_zero, fstNat_pairNat, sndNat_pairNat]
          exact ⟨Nat.one_ne_zero, hΔ⟩
  | ctx, _, _, _, .bExL π => by
      obtain ⟨T, hq, hw⟩ := apc1Witness_sequent_witnessing π
      let σ : Fin (ctx + 1 + 1) → PV1Term false (ctx + 1) :=
        Fin.cases (pairTerm zeroTerm (pairTerm (sndTerm (fstTerm (.var 0))) (sndTerm (.var 0))))
          (Fin.cases (fstTerm (fstTerm (.var 0))) (fun i => .var i.succ))
      refine ⟨T.subst σ, by rw [DWPHPQueryTree.maxQueries_subst]; exact hq,
        fun ρ wIn wOut hhyps hIn hrel => ?_⟩
      rw [checkWit_listConj_cons, checkWit_bEx] at hIn
      have hrel' := T.relEval_subst σ (consEnv wIn ρ) wOut hrel
      let y := fstNat (fstNat wIn)
      let wb := sndNat (fstNat wIn)
      have henv : (fun i => evalTermPure (consEnv wIn ρ) (σ i)) =
          consEnv (pairNat 0 (pairNat wb (sndNat wIn))) (consEnv y ρ) := by
        funext i; cases i using Fin.cases with
        | zero => simp [σ, evalTermPure_pairTerm, evalTermPure_fstTerm, evalTermPure_sndTerm, wb]
        | succ j =>
            cases j using Fin.cases with
            | zero =>
                change evalTermPure (consEnv wIn ρ) (fstTerm (fstTerm (.var 0))) = y
                simp [evalTermPure_fstTerm, y]
            | succ k => rfl
      rw [henv] at hrel'
      have hres := hw (consEnv y ρ) (pairNat 0 (pairNat wb (sndNat wIn))) wOut
        (hyps_rename_sound y ρ hhyps)
        (by
          rw [checkWit_listConj_cons, checkWit_sharp, sndNat_pairNat,
            checkWit_listConj_cons, fstNat_pairNat, sndNat_pairNat]
          refine ⟨?_, hIn.1.2, ?_⟩
          · simp only [evalSharp, decide_eq_true_eq, evalTermPure_var, evalTermPure_weaken,
              consEnv_zero]
            exact hIn.1.1
          · rw [listConj_map_rename, evalSharp_checkWit_rename]; exact hIn.2)
        hrel'
      rwa [listDisj_map_rename, evalSharp_checkWit_rename] at hres
  | ctx, _, _, _, .bExR (b := b) (φ := φ) t d₁ d₂ => by
      obtain ⟨T₁, hq₁, hw₁⟩ := apc1Witness_sequent_witnessing d₁
      obtain ⟨T₂, hq₂, hw₂⟩ := apc1Witness_sequent_witnessing d₂
      let tW : PV1Term false (ctx + 1 + 1) := (t.rename Fin.succ).rename Fin.succ
      let post : DWPHPQueryTree (ctx + 1 + 1) :=
        .branch (.eq (fstTerm (.var 0)) zeroTerm)
          ((T₂.rename Fin.succ).mapOut
            (condSharp (.eq (fstTerm (.var 0)) zeroTerm)
              (pairTerm zeroTerm (pairTerm (tW.rename Fin.succ) (sndTerm (.var 0))))
              (.var 0)))
          (.leaf (.var 0))
      let T : DWPHPQueryTree (ctx + 1) := T₁.bind post
      refine ⟨T, ?_, fun ρ wIn wOut hhyps hIn hrel => ?_⟩
      · have hb := DWPHPQueryTree.maxQueries_bind T₁ post
        simp only [post, DWPHPQueryTree.maxQueries, DWPHPQueryTree.maxQueries_mapOut,
          DWPHPQueryTree.maxQueries_rename, Nat.max_zero] at hb
        simp only [T, APC1WitnessProof.dwphpDepth]
        exact Nat.le_trans hb (Nat.add_le_add hq₁ hq₂)
      · obtain ⟨z₁, hz₁, hpost⟩ := DWPHPQueryTree.relEval_bind T₁ post (consEnv wIn ρ) wOut hrel
        have h1 := hw₁ ρ wIn z₁ hhyps hIn hz₁
        rw [checkWit_listDisj_cons, checkWit_sharp] at h1
        dsimp only [post] at hpost
        cases hpost with
        | branchTrue hc ht =>
            simp only [evalSharp, decide_eq_true_eq, evalTermPure_fstTerm, evalTermPure_var,
              evalTermPure_zeroTerm, consEnv_zero] at hc
            have hle : evalTermPure ρ t ≤ evalTermPure ρ b := by
              rcases h1 with ⟨_, hle⟩ | ⟨hne, _⟩
              · simp only [evalSharp, decide_eq_true_eq] at hle; exact hle
              · exact absurd hc hne
            obtain ⟨z₂, hz₂, rfl⟩ := DWPHPQueryTree.relEval_mapOut _ (T₂.rename Fin.succ)
              (consEnv z₁ (consEnv wIn ρ)) wOut ht
            have hz₂' := T₂.relEval_rename Fin.succ (consEnv z₁ (consEnv wIn ρ)) z₂ hz₂
            have h2 := hw₂ ρ wIn z₂ hhyps hIn hz₂'
            rw [checkWit_listDisj_cons] at h2
            simp only [evalTermPure_condSharp, evalSharp, decide_eq_true_eq, evalTermPure_fstTerm,
              evalTermPure_var, evalTermPure_zeroTerm, consEnv_zero]
            rcases h2 with ⟨h0, hφt⟩ | ⟨hne, hΔ⟩
            · simp only [h0, ↓reduceIte]
              rw [checkWit_listDisj_cons]; left
              simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_sndTerm,
                evalTermPure_var, consEnv_zero, fstNat_pairNat, sndNat_pairNat, checkWit_bEx,
                tW, evalTermPure_weaken]
              refine ⟨trivial, hle, ?_⟩
              rw [evalSharp_checkWit_subst] at hφt
              have henv : (fun i => evalTermPure ρ (substOne t i)) = consEnv (evalTermPure ρ t) ρ := by
                funext i; cases i using Fin.cases <;> rfl
              rw [henv] at hφt; exact hφt
            · simp only [hne, ↓reduceIte]
              rw [checkWit_listDisj_cons]; exact Or.inr ⟨hne, hΔ⟩
        | branchFalse hc he =>
            simp only [evalSharp, decide_eq_false_iff_not, evalTermPure_fstTerm, evalTermPure_var,
              evalTermPure_zeroTerm, consEnv_zero] at hc
            cases he
            rw [checkWit_listDisj_cons]
            rcases h1 with ⟨h0, _⟩ | ⟨hne, hΔ⟩
            · exact absurd h0 hc
            · simp only [evalTermPure_var, consEnv_zero]; exact Or.inr ⟨hne, hΔ⟩
  | ctx, _, _, _, .cut A d₁ d₂ => by
      obtain ⟨T₁, hq₁, hw₁⟩ := apc1Witness_sequent_witnessing d₁
      obtain ⟨T₂, hq₂, hw₂⟩ := apc1Witness_sequent_witnessing d₂
      let σ₂ : Fin (ctx + 1) → PV1Term false (ctx + 1 + 1) :=
        Fin.cases (pairTerm (sndTerm (.var 0)) (.var 1)) (fun i => .var i.succ.succ)
      let post : DWPHPQueryTree (ctx + 1 + 1) :=
        .branch (.eq (fstTerm (.var 0)) zeroTerm)
          (T₂.subst σ₂)
          (.leaf (sndTerm (.var 0)))
      let T : DWPHPQueryTree (ctx + 1) := T₁.bind post
      refine ⟨T, ?_, fun ρ wIn wOut hhyps hIn hrel => ?_⟩
      · have hb := DWPHPQueryTree.maxQueries_bind T₁ post
        simp only [post, DWPHPQueryTree.maxQueries, DWPHPQueryTree.maxQueries_subst, Nat.max_zero] at hb
        simp only [T, APC1WitnessProof.dwphpDepth]
        exact Nat.le_trans hb (Nat.add_le_add hq₁ hq₂)
      · obtain ⟨z₁, hz₁, hpost⟩ := DWPHPQueryTree.relEval_bind T₁ post (consEnv wIn ρ) wOut hrel
        have h1 := hw₁ ρ wIn z₁ hhyps hIn hz₁
        rw [checkWit_listDisj_cons] at h1
        dsimp only [post] at hpost
        cases hpost with
        | branchTrue hc ht =>
            simp only [evalSharp, decide_eq_true_eq, evalTermPure_fstTerm, evalTermPure_var,
              evalTermPure_zeroTerm, consEnv_zero] at hc
            have hA : evalSharp (consEnv (sndNat z₁) ρ) A.checkWitForm = true := by
              rcases h1 with ⟨_, hA⟩ | ⟨hne, _⟩
              · exact hA
              · exact absurd hc hne
            have ht' := T₂.relEval_subst σ₂ (consEnv z₁ (consEnv wIn ρ)) wOut ht
            have henv : (fun i => evalTermPure (consEnv z₁ (consEnv wIn ρ)) (σ₂ i)) =
                consEnv (pairNat (sndNat z₁) wIn) ρ := by
              funext i; cases i using Fin.cases with
              | zero =>
                  simp only [σ₂, Fin.cases_zero, evalTermPure_pairTerm, evalTermPure_sndTerm,
                    evalTermPure_var, consEnv_zero]; rfl
              | succ j => rfl
            rw [henv] at ht'
            exact hw₂ ρ _ wOut hhyps (by
              rw [checkWit_listConj_cons, fstNat_pairNat, sndNat_pairNat]; exact ⟨hA, hIn⟩) ht'
        | branchFalse hc he =>
            simp only [evalSharp, decide_eq_false_iff_not, evalTermPure_fstTerm, evalTermPure_var,
              evalTermPure_zeroTerm, consEnv_zero] at hc
            cases he
            rcases h1 with ⟨h0, _⟩ | ⟨_, hΔ⟩
            · exact absurd h0 hc
            · simp only [evalTermPure_sndTerm, evalTermPure_var, consEnv_zero]; exact hΔ
  | ctx, _, _, _, .dwphpElim (Δ := Δ) a f π => by
      obtain ⟨T, hq, hw⟩ := apc1Witness_sequent_witnessing π
      let σ : Fin (ctx + 2) → PV1Term false (ctx + 2) :=
        Fin.cases (.var 1) (Fin.cases (.var 0) (fun i => .var i.succ.succ))
      let T' : DWPHPQueryTree (ctx + 1) := .askDWPHP (a.rename Fin.succ) (f.rename (liftRen Fin.succ)) (T.subst σ)
      refine ⟨T', ?_, fun ρ wIn wOut hhyps hIn hrel => ?_⟩
      · simp only [T', DWPHPQueryTree.maxQueries, DWPHPQueryTree.maxQueries_subst,
          APC1WitnessProof.dwphpDepth]
        exact Nat.succ_le_succ hq
      · have hstep : ∀ y : Nat,
            (evalTermPure ρ a = 0 ∨ DWPHPWitness (fun x => evalTermPure (consEnv x ρ) f)
              (evalTermPure ρ a) (2 * evalTermPure ρ a) y) →
            (T.subst σ).RelEval (consEnv y (consEnv wIn ρ)) wOut →
            evalSharp (consEnv wOut ρ) (listDisj Δ).checkWitForm = true := by
          intro y hy hsub
          have hsub' := T.relEval_subst σ (consEnv y (consEnv wIn ρ)) wOut hsub
          have henv : (fun i => evalTermPure (consEnv y (consEnv wIn ρ)) (σ i)) =
              consEnv wIn (consEnv y ρ) := by
            funext i; cases i using Fin.cases with
            | zero => rfl
            | succ j => cases j using Fin.cases with | zero => rfl | succ k => rfl
          rw [henv] at hsub'
          have hres := hw (consEnv y ρ) wIn wOut
            (fun h' hh' => by
              rcases List.mem_cons.mp hh' with rfl | hrest
              · rcases hy with h0 | ⟨hyLt, hall0⟩
                · left; simpa only [evalTermPure_weaken] using h0
                · right; simp only [evalTermPure_weaken, evalTermPure_var, consEnv_zero]
                  refine ⟨hyLt, fun x hx => ?_⟩
                  simpa only [evalTermPure_rename, consEnv_liftRen, consEnv_tail] using hall0 x hx
              · exact hyps_rename_sound y ρ hhyps h' hrest)
            (by rw [listConj_map_rename, evalSharp_checkWit_rename]; exact hIn)
            hsub'
          rwa [listDisj_map_rename, evalSharp_checkWit_rename] at hres
        dsimp only [T'] at hrel
        cases hrel with
        | askZero ha hcont =>
            rw [evalTermPure_weaken] at ha
            exact hstep 0 (Or.inl ha) hcont
        | askPos hpos hy hcont =>
            rw [evalTermPure_weaken] at hpos hy
            exact hstep _ (Or.inr ⟨hy.1, fun x hx => by
              simpa only [evalTermPure_rename, consEnv_liftRen, consEnv_tail] using hy.2 x hx⟩) hcont
  | ctx, _, _, _, .dwphpInst h hmem u π => by
      obtain ⟨T, hq, hw⟩ := apc1Witness_sequent_witnessing π
      let σ : Fin (ctx + 1) → PV1Term false (ctx + 1) :=
        substZeroInPlace (pairTerm zeroTerm (.var 0))
      refine ⟨T.subst σ, by rw [DWPHPQueryTree.maxQueries_subst]; exact hq,
        fun ρ wIn wOut hhyps hIn hrel => ?_⟩
      have hrel' := T.relEval_subst σ (consEnv wIn ρ) wOut hrel
      have henv : (fun i => evalTermPure (consEnv wIn ρ) (σ i)) = consEnv (pairNat 0 wIn) ρ := by
        funext i; cases i using Fin.cases with
        | zero => simp [σ, substZeroInPlace, evalTermPure_pairTerm, evalTermPure_zeroTerm]
        | succ j => rfl
      rw [henv] at hrel'
      refine hw ρ (pairNat 0 wIn) wOut hhyps ?_ hrel'
      rw [checkWit_listConj_cons, checkWit_sharp, sndNat_pairNat]
      exact ⟨dwphpInst_sharp_sound ρ h (hhyps h hmem) u, hIn⟩

/-- **Main `APC₁` `∀Σ₁ᵇ`-Witnessing Theorem (`apc1_sigma1b_witnessed_by_dwphp`):**
Every search problem `R : PV1SearchProblem ctx` whose totality `[] ⊢ [R.toSigma1b]` is provable
in `APC1WitnessProof` constructively extracts a bounded-depth `DWPHPQueryTree` `T` (`T.maxQueries ≤
π.dwphpDepth`) whose every valid `dWPHP` oracle trace outputs a verified witness `R.IsSolution ρ y`. -/
theorem apc1_sigma1b_witnessed_by_dwphp {ctx : Nat} (R : PV1SearchProblem ctx)
    (π : APC1WitnessProof [] [R.toSigma1b] []) :
    ∃ T : DWPHPQueryTree ctx,
      T.maxQueries ≤ π.dwphpDepth ∧
      ∀ (ρ : Fin ctx → Nat) (y : Nat), T.RelEval ρ y → R.IsSolution ρ y := by
  obtain ⟨T₀, hq, hw⟩ := apc1Witness_sequent_witnessing π
  let T : DWPHPQueryTree ctx :=
    (T₀.subst (Fin.cases zeroTerm PV1Term.var)).mapOut (fstTerm (sndTerm (.var 0)))
  refine ⟨T, ?_, fun ρ y hy => ?_⟩
  · simp only [T, DWPHPQueryTree.maxQueries_mapOut, DWPHPQueryTree.maxQueries_subst]
    exact hq
  · dsimp only [T] at hy
    obtain ⟨z, hz, rfl⟩ := DWPHPQueryTree.relEval_mapOut _ _ ρ y hy
    have hz' := T₀.relEval_subst (Fin.cases zeroTerm PV1Term.var) ρ z hz
    have henv : (fun i => evalTermPure ρ (Fin.cases zeroTerm PV1Term.var i)) = consEnv 0 ρ := by
      funext i; cases i using Fin.cases <;> rfl
    rw [henv] at hz'
    have hdisj := hw ρ 0 z (fun _ hm => nomatch hm)
      (by simp [listConj, Sigma1bFormula.checkWitForm, PV1SharpFormula.rename, evalSharp]) hz'
    rw [checkWit_listDisj_cons] at hdisj
    rcases hdisj with ⟨_, hbex⟩ | ⟨_, hbot⟩
    · rw [PV1SearchProblem.toSigma1b, checkWit_bEx, checkWit_sharp] at hbex
      simp only [evalTermPure_fstTerm, evalTermPure_sndTerm, evalTermPure_var, consEnv_zero]
      refine ⟨hbex.1, ?_⟩
      have hv := hbex.2
      simp only [PV1SearchProblem.verForm, evalSharp, evalTermPure, evalTerm, evalTerm_oneTerm] at hv
      exact of_decide_eq_true hv
    · simp only [listDisj, checkWit_sharp, evalSharp] at hbot; cases hbot

/-- **Sectioned `DWPHPQueryTree` Retraction Bridge (`DWPHPWithSections`):**
Pairing each `askDWPHP` query `(a, f)` of a `DWPHPQueryTree` with a candidate `PV₁` section `g`
connects `dWPHP` oracle queries directly to `rWPHP` (`PV1RWPHPInstance`) retraction failures:
under any candidate oracle `chooseY`, either every query yields an avoided point and completes a
`DWPHPQueryTree.RelEval` trace, or some queried node exposes an out-of-range `y`, an explicit
`rWPHP` retraction failure (`g(y) < a → f(g(y)) ≠ y`), or a true right inverse `f(g(y)) = y`. -/
inductive DWPHPWithSections : Nat → Type
  | leaf {ctx : Nat} (out : PV1Term false ctx) : DWPHPWithSections ctx
  | branch {ctx : Nat} (c : PV1SharpFormula ctx) (t e : DWPHPWithSections ctx) :
      DWPHPWithSections ctx
  | ask {ctx : Nat} (a : PV1Term false ctx) (f g : PV1Term false (ctx + 1))
      (cont : DWPHPWithSections (ctx + 1)) : DWPHPWithSections ctx

/-- Forget candidate sections to recover the underlying `DWPHPQueryTree`. -/
def DWPHPWithSections.toDWPHPTree : {ctx : Nat} → DWPHPWithSections ctx → DWPHPQueryTree ctx
  | _, .leaf out => .leaf out
  | _, .branch c t e => .branch c t.toDWPHPTree e.toDWPHPTree
  | _, .ask a f _ cont => .askDWPHP a f cont.toDWPHPTree

/-- Given any oracle `chooseY` choosing candidate codomain points at each `.ask` node, either
`chooseY` drives a valid `DWPHPQueryTree.RelEval` trace along `S.toDWPHPTree`, or some queried
`(a, f, g, ρ')` witnesses either `2 * a ≤ y` or a hit `y < 2 * a` failing avoidance (splitting into
an `rWPHP` witness `g(y) < a → f(g(y)) ≠ y` or an exact inversion `f(g(y)) = y`). -/
theorem dwphpWithSections_oracle_dichotomy :
    ∀ {ctx : Nat} (S : DWPHPWithSections ctx)
      (chooseY : ∀ c, PV1Term false c → PV1Term false (c + 1) → (Fin c → Nat) → Nat)
      (ρ : Fin ctx → Nat),
      (∃ out : Nat, S.toDWPHPTree.RelEval ρ out) ∨
      (∃ (c : Nat) (a : PV1Term false c) (f g : PV1Term false (c + 1)) (ρ' : Fin c → Nat),
        0 < evalTermPure ρ' a ∧
        let y := chooseY c a f ρ'
        (2 * evalTermPure ρ' a ≤ y) ∨
          (y < 2 * evalTermPure ρ' a ∧
            ((evalTermPure (consEnv y ρ') g < evalTermPure ρ' a →
                evalTermPure (consEnv (evalTermPure (consEnv y ρ') g) ρ') f ≠ y) ∨
             (evalTermPure (consEnv y ρ') g < evalTermPure ρ' a ∧
                evalTermPure (consEnv (evalTermPure (consEnv y ρ') g) ρ') f = y))))
  | _, .leaf out, _, ρ => Or.inl ⟨evalTermPure ρ out, .leaf out ρ⟩
  | _, .branch c t e, chooseY, ρ => by
      cases hc : evalSharp ρ c with
      | true =>
          rcases dwphpWithSections_oracle_dichotomy t chooseY ρ with ⟨out, hout⟩ | hbad
          · exact Or.inl ⟨out, .branchTrue hc hout⟩
          · exact Or.inr hbad
      | false =>
          rcases dwphpWithSections_oracle_dichotomy e chooseY ρ with ⟨out, hout⟩ | hbad
          · exact Or.inl ⟨out, .branchFalse hc hout⟩
          · exact Or.inr hbad
  | ctx, .ask a f g cont, chooseY, ρ => by
      cases ha : evalTermPure ρ a with
      | zero =>
          rcases dwphpWithSections_oracle_dichotomy cont chooseY (consEnv 0 ρ) with
            ⟨out, hout⟩ | hbad
          · exact Or.inl ⟨out, .askZero ha hout⟩
          · exact Or.inr hbad
      | succ m =>
          let y := chooseY ctx a f ρ
          by_cases hbd : y < 2 * evalTermPure ρ a
          · by_cases hall : ∀ x < evalTermPure ρ a, evalTermPure (consEnv x ρ) f ≠ y
            · rcases dwphpWithSections_oracle_dichotomy cont chooseY (consEnv y ρ) with
                ⟨out, hout⟩ | hbad
              · exact Or.inl ⟨out, .askPos (by omega) ⟨hbd, hall⟩ hout⟩
              · exact Or.inr hbad
            · by_cases hinv :
                evalTermPure (consEnv y ρ) g < evalTermPure ρ a ∧
                  evalTermPure (consEnv (evalTermPure (consEnv y ρ) g) ρ) f = y
              · exact Or.inr ⟨ctx, a, f, g, ρ, by omega, Or.inr ⟨hbd, Or.inr hinv⟩⟩
              · exact Or.inr ⟨ctx, a, f, g, ρ, by omega,
                  Or.inr ⟨hbd, Or.inl fun hlt heq => hinv ⟨hlt, heq⟩⟩⟩
          · exact Or.inr ⟨ctx, a, f, g, ρ, by omega, Or.inl (by omega)⟩


end PNP.APC1WitnessingCore
