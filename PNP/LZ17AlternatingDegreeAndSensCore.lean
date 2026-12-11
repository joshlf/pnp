/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.BBCMWBlockSensitivityDegreeCore
import PNP.CriticalBlockSensitivityCore
import PNP.DeterministicQueryLiftingCore
import PNP.HHLAffineSubspaceFourierCore

/-!
# Alternating Number, Hypercube Order, Sensitivity, Certificates, and `𝔽₂`-Degree Core (Lin–Zhang '17)

This module develops the Boolean-cube order, alternating number, sensitivity, certificate, and
`𝔽₂`-polynomial foundations for Chengyu Lin and Shengyu Zhang (*ICALP 2017*, LIPIcs Vol. 80,
pp. 51:1–51:15, `https://doi.org/10.4230/LIPIcs.ICALP.2017.51`; full preprint `arXiv:1602.06627v2`,
`https://doi.org/10.48550/arXiv.1602.06627`):

1. **Boolean Cube Partial Order & Subcube Restrictions (`Section 1`):**
   - Pointwise hypercube order `leAssign` (`x ≼ y`) and strict order `ltAssign` (`x ≺ y`),
     all-ones vector `allOnes`, complement `flipAll`, single-coordinate flip `flipBit`, Boolean
     complement `negFn1`, dualization `dualFn f x = f (flipAll x)`, coordinate/subcube restrictions
     `fixBit`, `restrictSubcube`, `restrictBelow` (`{x : x ≼ u}`), `restrictAbove` (`{x : x ≽ d}`),
     and zero-coordinate set `zeroCoords u`.
2. **Alternating Number, Endpoints Parity, Max/Min Terms, & Split Bound (`Section 2`):**
   - Defines `HasAltChainTo`, `altNumAt`, `altNum`, `HasAltChainFrom`, and `altNumFrom`.
   - Proves exact endpoint parity `altNum_mod_two_eq_endpoints` (`alt(f) % 2 = 0 ↔ f(0^n) = f(1^n)`),
     max-term / min-term existence (`IsMaxTerm`, `IsMinTerm`), strict alternation drop below max terms
     and above min terms, the subcube split inequality `altNum_restrictBelow_add_restrictAbove_le`
     (`alt(f|_{≼ w}) + alt(f|_{≽ w}) ≤ alt(f)`), restriction monotonicity, and characterizations of
     `alt(f) = 0` (constant) and `alt(f) = 1` (monotone or anti-monotone).
3. **Sensitivity, Block Sensitivity, & Certificate Complexity (`Section 3`):**
   - Defines `sensAt`, `sens`, `certAt`, `cert`, `minCert`, and `minCertClo`.
   - Proves `sens ≤ bs ≤ cert`, invariance under `negFn1` and `dualFn`, downward monotonicity under
     `restrictSubcube`, and the restriction certificate bound `certAt f x ≤ S.card + certAt (f|_S) x`.
4. **Foundational Facts, `Theorem 6` (`𝔽₂`-Basis Shift), & `Lemma 12` (`Section 4`):**
   - Inlines `Fact 4` (`f2Deg f = n ↔ Odd |f⁻¹(1)|`), repaired `Fact 5` (`f ≢ 0` guard for
     `2 ^ deg₂(f) ≤ ‖f̂_{01}‖₀` plus `f ≡ false` witness via `HHLAffineSubspaceFourierCore`),
     `Fact 7` (`s = bs = C` for monotone and anti-monotone `f`), `Fact 8` (`s ≤ deg₂` for monotone
     `f`), inlined 6-line `𝔽₂`-basis-shift `Theorem 6` (`DT(f) ≤ C_min^{clo}(f) · deg₂(f)`), and
     `Lemma 12 (1 & 2)` (`max(C(f, 0^n), C(f, 1^n)) ≤ alt(f) · min(s(f), deg₂(f))`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LZ17AlternatingDegreeAndSensCore

open Finset
open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth dtComputeFn HasDTDepth fullQueryDT_spec)
open PNP.CriticalBlockSensitivityCore (flipBlock flipBlock_empty flipBlock_of_mem
  flipBlock_of_not_mem BlocksDisjoint HasSensitiveBlocks sensitive_block_nonempty)
open PNP.BBCMWBlockSensitivityDegreeCore (bsAt bs hasSensitiveBlocks_bsAt le_bsAt bsAt_le_bs
  hasSensitiveBlocks_bs exists_bsAt_eq_bs le_bs bs_le_n)
open PNP.XORCommFourierSparsityCore (vecZero vecUnit vecXor vecXor_assoc vecXor_self
  vecXor_zero_right vecXor_comm fourierSparsity boolZeroOne)
open PNP.HHLAffineSubspaceFourierCore (bitSubset bitSubset_eq_true hammingWeight anfCoeff
  anf_inversion anfSupport f2Deg f2Deg_le_log2_fourierSparsity_zeroOne
  two_pow_f2Deg_le_fourierSparsity_zeroOne)

/-! ## Section 1: Boolean Cube Order, Duals, and Subcube Restrictions -/

section HypercubeOrder

variable {n : ℕ}

/-- Pointwise order `x ≼ y` on `Assignment n = Fin n → Bool` (`x i = true → y i = true`). -/
def leAssign (x y : Assignment n) : Prop :=
  ∀ i : Fin n, x i = true → y i = true

/-- Decidability of `leAssign`. -/
instance instDecidableLeAssign (x y : Assignment n) : Decidable (leAssign x y) :=
  inferInstanceAs (Decidable (∀ i : Fin n, x i = true → y i = true))

/-- Strict pointwise order `x ≺ y` on `Assignment n`. -/
def ltAssign (x y : Assignment n) : Prop :=
  leAssign x y ∧ x ≠ y

/-- Decidability of `ltAssign`. -/
instance instDecidableLtAssign (x y : Assignment n) : Decidable (ltAssign x y) :=
  inferInstanceAs (Decidable (leAssign x y ∧ x ≠ y))

/-- All-ones Boolean assignment `1^n`. -/
def allOnes (n : ℕ) : Assignment n := fun _ => true

/-- Bitwise complement `x̄` of an assignment `x`. -/
def flipAll (x : Assignment n) : Assignment n := fun i => !x i

/-- Flip a single coordinate `i` of `x`. -/
def flipBit (x : Assignment n) (i : Fin n) : Assignment n :=
  fun j => if j = i then !x j else x j

/-- Boolean negation `¬f` of a Boolean function `f : Assignment n → Bool`. -/
def negFn1 (f : Assignment n → Bool) : Assignment n → Bool := fun x => !f x

/-- Dual function `f(x̄)` obtained by complementing all input bits. -/
def dualFn (f : Assignment n → Bool) : Assignment n → Bool := fun x => f (flipAll x)

/-- Single-coordinate Boolean restriction `f|_{x_i = b}`. -/
def fixBit (f : Assignment n → Bool) (i : Fin n) (b : Bool) : Assignment n → Bool :=
  fun x => f (fun j => if j = i then b else x j)

/-- Subcube restriction `f|_{S = a|_S}` fixing every coordinate in `S` to `a`. -/
def restrictSubcube (f : Assignment n → Bool) (S : Finset (Fin n)) (a : Assignment n) :
    Assignment n → Bool :=
  fun x => f (fun i => if i ∈ S then a i else x i)

/-- Restriction of `f` to the subcube `{z : z ≼ u}` (`f(z ∧ u)`). -/
def restrictBelow (f : Assignment n → Bool) (u : Assignment n) : Assignment n → Bool :=
  fun x => f (fun i => x i && u i)

/-- Restriction of `f` to the subcube `{z : z ≽ d}` (`f(z ∨ d)`). -/
def restrictAbove (f : Assignment n → Bool) (d : Assignment n) : Assignment n → Bool :=
  fun x => f (fun i => x i || d i)

/-- Set of coordinates `S₀(u) = {i | u i = false}` where `u` is zero. -/
def zeroCoords (u : Assignment n) : Finset (Fin n) :=
  Finset.univ.filter fun i => u i = false

/-- Set of coordinates `D(d) = {i | d i = true}` where `d` is one. -/
def oneCoords (d : Assignment n) : Finset (Fin n) :=
  Finset.univ.filter fun i => d i = true

/-- `leAssign x y` holds iff `bitSubset x y = true`. -/
theorem leAssign_iff_bitSubset (x y : Assignment n) :
    leAssign x y ↔ bitSubset x y = true :=
  (bitSubset_eq_true x y).symm

/-- Reflexivity of `leAssign`. -/
@[simp] theorem leAssign_refl (x : Assignment n) : leAssign x x :=
  fun _ h => h

/-- Antisymmetry of `leAssign`. -/
theorem leAssign_antisymm {x y : Assignment n} (h1 : leAssign x y) (h2 : leAssign y x) :
    x = y := by
  funext i
  cases hxi : x i <;> cases hyi : y i
  · rfl
  · exact hxi.symm.trans (h2 i hyi)
  · exact (h1 i hxi).symm.trans hyi
  · rfl

/-- Transitivity of `leAssign`. -/
theorem leAssign_trans {x y z : Assignment n} (h1 : leAssign x y) (h2 : leAssign y z) :
    leAssign x z :=
  fun i hi => h2 i (h1 i hi)

/-- `vecZero n ≼ x` for every `x`. -/
@[simp] theorem vecZero_leAssign (x : Assignment n) : leAssign (vecZero n) x := by
  intro i hi
  simp [vecZero] at hi

/-- `x ≼ allOnes n` for every `x`. -/
@[simp] theorem leAssign_allOnes (x : Assignment n) : leAssign x (allOnes n) :=
  fun _ _ => rfl

/-- Complementing all bits twice is the identity. -/
@[simp] theorem flipAll_flipAll (x : Assignment n) : flipAll (flipAll x) = x := by
  funext i; simp [flipAll]

/-- `flipAll` maps `vecZero n` to `allOnes n`. -/
@[simp] theorem flipAll_vecZero (n : ℕ) : flipAll (vecZero n) = allOnes n := by
  funext i; simp [flipAll, vecZero, allOnes]

/-- `flipAll` maps `allOnes n` to `vecZero n`. -/
@[simp] theorem flipAll_allOnes (n : ℕ) : flipAll (allOnes n) = vecZero n := by
  funext i; simp [flipAll, vecZero, allOnes]

/-- `flipAll` reverses the hypercube order. -/
theorem leAssign_flipAll_iff (x y : Assignment n) :
    leAssign (flipAll x) (flipAll y) ↔ leAssign y x := by
  constructor
  · intro h i hy
    by_contra hxn
    have hxf : x i = false := Bool.eq_false_iff.mpr hxn
    have h1 : flipAll x i = true := by simp [flipAll, hxf]
    have h2 := h i h1
    simp [flipAll, hy] at h2
  · intro h i hxf
    have hx : x i = false := by cases hxi : x i <;> simp_all [flipAll]
    cases hyi : y i
    · simp [flipAll, hyi]
    · have := h i hyi; rw [hx] at this; exact Bool.noConfusion this

/-- `flipAll` reverses the strict hypercube order. -/
theorem ltAssign_flipAll_iff (x y : Assignment n) :
    ltAssign (flipAll x) (flipAll y) ↔ ltAssign y x := by
  constructor
  · rintro ⟨hle, hne⟩
    refine ⟨(leAssign_flipAll_iff x y).mp hle, fun heq => hne ?_⟩
    rw [heq]
  · rintro ⟨hle, hne⟩
    refine ⟨(leAssign_flipAll_iff x y).mpr hle, fun heq => hne ?_⟩
    have := congrArg flipAll heq
    simpa using this.symm

/-- `flipAll` commutes with `flipBit`. -/
theorem flipAll_flipBit (x : Assignment n) (i : Fin n) :
    flipAll (flipBit x i) = flipBit (flipAll x) i := by
  funext j
  by_cases h : j = i <;> simp [flipAll, flipBit, h]

/-- `flipAll` commutes with `flipBlock`. -/
theorem flipAll_flipBlock (x : Assignment n) (B : Finset (Fin n)) :
    flipAll (flipBlock x B) = flipBlock (flipAll x) B := by
  funext j
  by_cases h : j ∈ B <;> simp [flipAll, flipBlock, h]

/-- Flipping coordinate `i` twice is the identity. -/
@[simp] theorem flipBit_flipBit (x : Assignment n) (i : Fin n) :
    flipBit (flipBit x i) i = x := by
  funext j
  by_cases h : j = i <;> simp [flipBit, h]

/-- `flipBit x i` agrees with `flipBlock x {i}`. -/
theorem flipBit_eq_flipBlock (x : Assignment n) (i : Fin n) :
    flipBit x i = flipBlock x {i} := by
  funext j
  by_cases h : j = i <;> simp [flipBit, flipBlock, h]

/-- `flipBit x i` agrees with `vecXor x (vecUnit n i)`. -/
theorem flipBit_eq_vecXor (x : Assignment n) (i : Fin n) :
    flipBit x i = vecXor x (vecUnit n i) := by
  funext j
  by_cases h : j = i
  · subst h; cases x j <;> simp [flipBit, vecXor, vecUnit]
  · simp [flipBit, vecXor, vecUnit, h]

/-- If `x i = false`, then `x ≺ flipBit x i`. -/
theorem ltAssign_flipBit_of_false {x : Assignment n} {i : Fin n} (h : x i = false) :
    ltAssign x (flipBit x i) := by
  refine ⟨fun j hj => ?_, fun heq => ?_⟩
  · by_cases hji : j = i
    · subst hji; rw [h] at hj; exact Bool.noConfusion hj
    · simp [flipBit, hji, hj]
  · have := congrFun heq i
    simp [flipBit, h] at this

/-- If `x i = true`, then `flipBit x i ≺ x`. -/
theorem flipBit_ltAssign_of_true {x : Assignment n} {i : Fin n} (h : x i = true) :
    ltAssign (flipBit x i) x := by
  refine ⟨fun j hj => ?_, fun heq => ?_⟩
  · by_cases hji : j = i
    · subst hji; exact h
    · simpa [flipBit, hji] using hj
  · have := congrFun heq i
    simp [flipBit, h] at this

/-- Strict order `x ≺ y` strictly increases Hamming weight. -/
theorem hammingWeight_lt_of_ltAssign {x y : Assignment n} (h : ltAssign x y) :
    hammingWeight x < hammingWeight y := by
  obtain ⟨hle, hne⟩ := h
  have hsub : (Finset.univ.filter fun i => x i = true) ⊂
      Finset.univ.filter fun i => y i = true := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hle i (Finset.mem_filter.mp hi).2⟩, fun heq => hne ?_⟩
    funext i
    have hiff : x i = true ↔ y i = true := by
      have hm := congrArg (fun S => i ∈ S) heq
      simpa using hm
    cases hxi : x i <;> cases hyi : y i
    · rfl
    · exact absurd (hiff.mpr hyi) (by simp [hxi])
    · exact absurd (hiff.mp hxi) (by simp [hyi])
    · rfl
  exact Finset.card_lt_card hsub

/-- `x ≼ u` holds iff `(fun i => x i && u i) = x`. -/
theorem and_eq_self_of_leAssign {x u : Assignment n} (h : leAssign x u) :
    (fun i => x i && u i) = x := by
  funext i
  cases hxi : x i
  · simp
  · simp [h i hxi]

/-- `d ≼ x` holds iff `(fun i => x i || d i) = x`. -/
theorem or_eq_self_of_leAssign {d x : Assignment n} (h : leAssign d x) :
    (fun i => x i || d i) = x := by
  funext i
  cases hdi : d i
  · simp
  · simp [h i hdi]

/-- `restrictBelow f u` equals `restrictSubcube f (zeroCoords u) (vecZero n)`. -/
theorem restrictBelow_eq_restrictSubcube (f : Assignment n → Bool) (u : Assignment n) :
    restrictBelow f u = restrictSubcube f (zeroCoords u) (vecZero n) := by
  funext x
  dsimp only [restrictBelow, restrictSubcube]
  congr 1
  funext i
  cases hui : u i <;> simp [zeroCoords, vecZero, hui]

/-- `restrictAbove f d` equals `restrictSubcube f (oneCoords d) (allOnes n)`. -/
theorem restrictAbove_eq_restrictSubcube (f : Assignment n → Bool) (d : Assignment n) :
    restrictAbove f d = restrictSubcube f (oneCoords d) (allOnes n) := by
  funext x
  dsimp only [restrictAbove, restrictSubcube]
  congr 1
  funext i
  cases hdi : d i <;> simp [oneCoords, allOnes, hdi]

/-- Composing two `restrictSubcube` operations merges their fixed sets. -/
theorem restrictSubcube_restrictSubcube (f : Assignment n → Bool)
    (S T : Finset (Fin n)) (a b : Assignment n) :
    restrictSubcube (restrictSubcube f S a) T b =
      restrictSubcube f (S ∪ T) (fun i => if i ∈ S then a i else b i) := by
  funext x
  dsimp only [restrictSubcube]
  congr 1
  funext i
  by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> simp [Finset.mem_union, hiS, hiT]

/-- `negFn1` is an involution. -/
@[simp] theorem negFn1_negFn1 (f : Assignment n → Bool) : negFn1 (negFn1 f) = f := by
  funext x; simp [negFn1]

/-- `dualFn` is an involution. -/
@[simp] theorem dualFn_dualFn (f : Assignment n → Bool) : dualFn (dualFn f) = f := by
  funext x; simp [dualFn]

/-- `dualFn` commutes with `restrictSubcube` via `flipAll`. -/
theorem restrictSubcube_dualFn (f : Assignment n → Bool) (S : Finset (Fin n)) (a : Assignment n) :
    restrictSubcube (dualFn f) S a = dualFn (restrictSubcube f S (flipAll a)) := by
  funext x
  dsimp only [restrictSubcube, dualFn]
  congr 1
  funext i
  by_cases hi : i ∈ S <;> simp [flipAll, hi]

end HypercubeOrder

/-! ## Section 2: Alternating Number, Endpoint Parity, Max/Min Terms, and Split Bound -/

section AlternatingNumber

variable {n : ℕ}

/-- Existence of a monotone chain `c₀ ≺ c₁ ≺ ... ≺ c_k ≼ x` on which `f` alternates at every step. -/
def HasAltChainTo (f : Assignment n → Bool) (x : Assignment n) (k : ℕ) : Prop :=
  ∃ c : Fin (k + 1) → Assignment n,
    (∀ i : Fin k, leAssign (c i.castSucc) (c i.succ) ∧ f (c i.castSucc) ≠ f (c i.succ)) ∧
    leAssign (c (Fin.last k)) x

/-- Existence of a monotone chain `x ≼ c₀ ≺ c₁ ≺ ... ≺ c_k` on which `f` alternates at every step. -/
def HasAltChainFrom (f : Assignment n → Bool) (x : Assignment n) (k : ℕ) : Prop :=
  ∃ c : Fin (k + 1) → Assignment n,
    leAssign x (c 0) ∧
    (∀ i : Fin k, leAssign (c i.castSucc) (c i.succ) ∧ f (c i.castSucc) ≠ f (c i.succ))

/-- Any alternating chain of length `k` satisfies `k ≤ n`. -/
theorem hasAltChainTo_le_n {f : Assignment n → Bool} {x : Assignment n} {k : ℕ}
    (h : HasAltChainTo f x k) : k ≤ n := by
  obtain ⟨c, hstep, _⟩ := h
  have hmono : ∀ j : Fin (k + 1), j.val ≤ hammingWeight (c j) := by
    intro ⟨j, hj⟩
    induction j with
    | zero => exact Nat.zero_le _
    | succ m ih =>
        have hm := ih (Nat.lt_of_succ_lt hj)
        let idx : Fin k := ⟨m, Nat.lt_of_succ_lt_succ hj⟩
        have hs := hstep idx
        have hlt : ltAssign (c idx.castSucc) (c idx.succ) :=
          ⟨hs.1, fun heq => hs.2 (congrArg f heq)⟩
        have hhw := hammingWeight_lt_of_ltAssign hlt
        change m ≤ hammingWeight (c idx.castSucc) at hm
        change m + 1 ≤ hammingWeight (c idx.succ)
        omega
  have hlast := hmono (Fin.last k)
  have hcard : hammingWeight (c (Fin.last k)) ≤ n := by
    dsimp only [hammingWeight]
    exact (Finset.card_filter_le _ _).trans (by simp)
  rw [Fin.val_last] at hlast
  omega

/-- Any upward alternating chain from `x` of length `k` satisfies `k ≤ n`. -/
theorem hasAltChainFrom_le_n {f : Assignment n → Bool} {x : Assignment n} {k : ℕ}
    (h : HasAltChainFrom f x k) : k ≤ n := by
  obtain ⟨c, _, hstep⟩ := h
  exact hasAltChainTo_le_n (x := allOnes n) ⟨c, hstep, leAssign_allOnes _⟩

/-- Every input admits the trivial `0`-alternation chain ending at `x`. -/
theorem hasAltChainTo_zero (f : Assignment n → Bool) (x : Assignment n) : HasAltChainTo f x 0 :=
  ⟨fun _ => x, fun i => i.elim0, leAssign_refl x⟩

/-- Every input admits the trivial `0`-alternation chain starting at `x`. -/
theorem hasAltChainFrom_zero (f : Assignment n → Bool) (x : Assignment n) : HasAltChainFrom f x 0 :=
  ⟨fun _ => x, leAssign_refl x, fun i => i.elim0⟩

/-- Alternating number `alt(f, x)` up to `x` (`0^n → x`). -/
noncomputable def altNumAt (f : Assignment n → Bool) (x : Assignment n) : ℕ := by
  classical
  exact Nat.findGreatest (HasAltChainTo f x) n

/-- Alternating number `alt(f) = alt(f, 1^n)` of a Boolean function `f`. -/
noncomputable def altNum (f : Assignment n → Bool) : ℕ :=
  altNumAt f (allOnes n)

/-- Upward alternating number `alt^+(f, x)` on monotone paths from `x` to `1^n`. -/
noncomputable def altNumFrom (f : Assignment n → Bool) (x : Assignment n) : ℕ := by
  classical
  exact Nat.findGreatest (HasAltChainFrom f x) n

/-- `altNumAt f x` is witnessed by an alternating chain. -/
theorem hasAltChainTo_altNumAt (f : Assignment n → Bool) (x : Assignment n) :
    HasAltChainTo f x (altNumAt f x) := by
  classical
  unfold altNumAt
  exact Nat.findGreatest_spec (Nat.zero_le n) (hasAltChainTo_zero f x)

/-- Every alternating chain up to `x` has length at most `altNumAt f x`. -/
theorem le_altNumAt {f : Assignment n → Bool} {x : Assignment n} {k : ℕ}
    (h : HasAltChainTo f x k) : k ≤ altNumAt f x := by
  classical
  unfold altNumAt
  exact Nat.le_findGreatest (hasAltChainTo_le_n h) h

/-- `altNum f` is witnessed by an alternating chain of length `altNum f`. -/
theorem hasAltChainTo_altNum (f : Assignment n → Bool) :
    HasAltChainTo f (allOnes n) (altNum f) :=
  hasAltChainTo_altNumAt f (allOnes n)

/-- Every alternating chain has length at most `altNum f`. -/
theorem le_altNum {f : Assignment n → Bool} {x : Assignment n} {k : ℕ}
    (h : HasAltChainTo f x k) : k ≤ altNum f := by
  obtain ⟨c, hs, _⟩ := h
  exact le_altNumAt ⟨c, hs, leAssign_allOnes _⟩

/-- `altNumFrom f x` is witnessed by an upward alternating chain. -/
theorem hasAltChainFrom_altNumFrom (f : Assignment n → Bool) (x : Assignment n) :
    HasAltChainFrom f x (altNumFrom f x) := by
  classical
  unfold altNumFrom
  exact Nat.findGreatest_spec (Nat.zero_le n) (hasAltChainFrom_zero f x)

/-- Every upward alternating chain from `x` has length at most `altNumFrom f x`. -/
theorem le_altNumFrom {f : Assignment n → Bool} {x : Assignment n} {k : ℕ}
    (h : HasAltChainFrom f x k) : k ≤ altNumFrom f x := by
  classical
  unfold altNumFrom
  exact Nat.le_findGreatest (hasAltChainFrom_le_n h) h

/-- `altNumAt` is monotone in the endpoint `x`. -/
theorem altNumAt_mono {f : Assignment n → Bool} {x y : Assignment n} (h : leAssign x y) :
    altNumAt f x ≤ altNumAt f y := by
  obtain ⟨c, hs, hl⟩ := hasAltChainTo_altNumAt f x
  exact le_altNumAt ⟨c, hs, leAssign_trans hl h⟩

/-- `altNumAt f x ≤ altNum f` for every `x`. -/
theorem altNumAt_le_altNum (f : Assignment n → Bool) (x : Assignment n) :
    altNumAt f x ≤ altNum f :=
  altNumAt_mono (leAssign_allOnes x)

/-- Endpoint parity helper: in any alternating chain `c` of length `k`, `f (c k)` equals `f (c 0)`
flipped `k % 2` times. -/
private theorem altChain_endpoint_parity {f : Assignment n → Bool} :
    ∀ {k : ℕ} (c : Fin (k + 1) → Assignment n),
      (∀ i : Fin k, f (c i.castSucc) ≠ f (c i.succ)) →
      (k % 2 = 0 → f (c (Fin.last k)) = f (c 0)) ∧
      (k % 2 = 1 → f (c (Fin.last k)) ≠ f (c 0))
  | 0, c, _ => ⟨fun _ => rfl, fun h => by omega⟩
  | k + 1, c, hstep => by
      let c' : Fin (k + 1) → Assignment n := fun i => c i.castSucc
      have ih := altChain_endpoint_parity c' (fun i => hstep i.castSucc)
      have hlast : f (c' (Fin.last k)) ≠ f (c (Fin.last (k + 1))) := by
        simpa [c'] using hstep (Fin.last k)
      have hpar : k % 2 = 0 ∨ k % 2 = 1 := Nat.mod_two_eq_zero_or_one k
      rcases hpar with hk0 | hk1
      · have heq := ih.1 hk0
        have h0 : c' 0 = c 0 := rfl
        rw [h0] at heq
        constructor
        · intro hm; omega
        · intro _ hcontra; apply hlast; rw [heq, hcontra]
      · have hne := ih.2 hk1
        have h0 : c' 0 = c 0 := rfl
        rw [h0] at hne
        constructor
        · intro _
          cases hfc0 : f (c 0) <;> cases hfck : f (c' (Fin.last k)) <;>
            cases hfl : f (c (Fin.last (k + 1))) <;> simp_all
        · intro hm; omega

/-- Prepending `vecZero n` to an alternating chain if `f (vecZero n) ≠ f (c 0)`. -/
private theorem hasAltChainTo_prepend_zero {f : Assignment n → Bool} {x : Assignment n}
    {k : ℕ} {c : Fin (k + 1) → Assignment n}
    (hs : ∀ i : Fin k, leAssign (c i.castSucc) (c i.succ) ∧ f (c i.castSucc) ≠ f (c i.succ))
    (hl : leAssign (c (Fin.last k)) x) (hne : f (vecZero n) ≠ f (c 0)) :
    HasAltChainTo f x (k + 1) := by
  refine ⟨Fin.cons (vecZero n) c, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨vecZero_leAssign _, hne⟩
    · exact hs j
  · exact hl

/-- Appending `x` to an alternating chain if `f (c (Fin.last k)) ≠ f x`. -/
private theorem hasAltChainTo_append_top {f : Assignment n → Bool} {x : Assignment n}
    {k : ℕ} {c : Fin (k + 1) → Assignment n}
    (hs : ∀ i : Fin k, leAssign (c i.castSucc) (c i.succ) ∧ f (c i.castSucc) ≠ f (c i.succ))
    (hl : leAssign (c (Fin.last k)) x) (hne : f (c (Fin.last k)) ≠ f x) :
    HasAltChainTo f x (k + 1) := by
  let c' : Fin (k + 2) → Assignment n := fun idx =>
    if h : idx.val ≤ k then c ⟨idx.val, Nat.lt_succ_of_le h⟩ else x
  refine ⟨c', fun i => ?_, ?_⟩
  · by_cases hik : i.val < k
    · have hi1 : i.val ≤ k := by omega
      have hi2 : i.val + 1 ≤ k := by omega
      have hc1 : c' i.castSucc = c (⟨i.val, hik⟩ : Fin k).castSucc := by
        dsimp only [c']; split_ifs with h
        · rfl
        · simp at h; omega
      have hc2 : c' i.succ = c (⟨i.val, hik⟩ : Fin k).succ := by
        dsimp only [c']; split_ifs with h
        · rfl
        · simp at h; omega
      rw [hc1, hc2]
      exact hs ⟨i.val, hik⟩
    · have hieq : i.val = k := by omega
      have hc1 : c' i.castSucc = c (Fin.last k) := by
        dsimp only [c']; split_ifs with h
        · congr 1; ext; simp [hieq]
        · simp [hieq] at h
      have hc2 : c' i.succ = x := by
        dsimp only [c']; split_ifs with h
        · simp [hieq] at h
        · rfl
      rw [hc1, hc2]
      exact ⟨hl, hne⟩
  · have hlast : c' (Fin.last (k + 1)) = x := by
      dsimp only [c']; split_ifs with h
      · simp at h
      · rfl
    rw [hlast]
    exact leAssign_refl x

/-- Exact endpoint-parity characterization for `altNumAt`: `alt(f, x)` is even iff `f(0^n) = f(x)`. -/
theorem altNumAt_mod_two_eq_endpoints (f : Assignment n → Bool) (x : Assignment n) :
    altNumAt f x % 2 = 0 ↔ f (vecZero n) = f x := by
  obtain ⟨c, hs, hl⟩ := hasAltChainTo_altNumAt f x
  have hmax : ∀ m, HasAltChainTo f x m → m ≤ altNumAt f x := fun _ hm => le_altNumAt hm
  have hc0 : f (c 0) = f (vecZero n) := by
    by_contra hne
    have h1 := hmax _ (hasAltChainTo_prepend_zero hs hl (Ne.symm hne))
    omega
  have hcl : f (c (Fin.last (altNumAt f x))) = f x := by
    by_contra hne
    have h1 := hmax _ (hasAltChainTo_append_top hs hl hne)
    omega
  have hpar := altChain_endpoint_parity c (fun i => (hs i).2)
  rcases Nat.mod_two_eq_zero_or_one (altNumAt f x) with h0 | h1
  · simp only [h0, true_iff]
    rw [← hc0, ← hcl]
    exact (hpar.1 h0).symm
  · simp only [h1]
    constructor
    · intro h01; omega
    · intro heq
      exfalso
      apply hpar.2 h1
      rw [hc0, hcl, heq]

/-- **Exact Endpoint Parity (`altNum_mod_two_eq_endpoints`):** `alt(f)` is even iff
`f(0^n) = f(1^n)`. -/
theorem altNum_mod_two_eq_endpoints (f : Assignment n → Bool) :
    altNum f % 2 = 0 ↔ f (vecZero n) = f (allOnes n) :=
  altNumAt_mod_two_eq_endpoints f (allOnes n)

/-- Prepending `x` to an upward alternating chain from `x` if `f x ≠ f (c 0)`. -/
private theorem hasAltChainFrom_prepend_bottom {f : Assignment n → Bool} {x : Assignment n}
    {k : ℕ} {c : Fin (k + 1) → Assignment n}
    (hx : leAssign x (c 0))
    (hs : ∀ i : Fin k, leAssign (c i.castSucc) (c i.succ) ∧ f (c i.castSucc) ≠ f (c i.succ))
    (hne : f x ≠ f (c 0)) :
    HasAltChainFrom f x (k + 1) := by
  refine ⟨Fin.cons x c, leAssign_refl x, ?_⟩
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨hx, hne⟩
  · exact hs j

/-- Appending `allOnes n` to an upward alternating chain if `f (c (Fin.last k)) ≠ f (allOnes n)`. -/
private theorem hasAltChainFrom_append_ones {f : Assignment n → Bool} {x : Assignment n}
    {k : ℕ} {c : Fin (k + 1) → Assignment n}
    (hx : leAssign x (c 0))
    (hs : ∀ i : Fin k, leAssign (c i.castSucc) (c i.succ) ∧ f (c i.castSucc) ≠ f (c i.succ))
    (hne : f (c (Fin.last k)) ≠ f (allOnes n)) :
    HasAltChainFrom f x (k + 1) := by
  let c' : Fin (k + 2) → Assignment n := fun idx =>
    if h : idx.val ≤ k then c ⟨idx.val, Nat.lt_succ_of_le h⟩ else allOnes n
  refine ⟨c', ?_, fun i => ?_⟩
  · have hc0 : c' 0 = c 0 := by
      dsimp only [c']; split_ifs with h
      · rfl
      · simp at h
    rw [hc0]; exact hx
  · by_cases hik : i.val < k
    · have hc1 : c' i.castSucc = c (⟨i.val, hik⟩ : Fin k).castSucc := by
        dsimp only [c']; split_ifs with h
        · rfl
        · simp at h; omega
      have hc2 : c' i.succ = c (⟨i.val, hik⟩ : Fin k).succ := by
        dsimp only [c']; split_ifs with h
        · rfl
        · simp at h; omega
      rw [hc1, hc2]
      exact hs ⟨i.val, hik⟩
    · have hieq : i.val = k := by omega
      have hc1 : c' i.castSucc = c (Fin.last k) := by
        dsimp only [c']; split_ifs with h
        · congr 1; ext; simp [hieq]
        · simp [hieq] at h
      have hc2 : c' i.succ = allOnes n := by
        dsimp only [c']; split_ifs with h
        · simp [hieq] at h
        · rfl
      rw [hc1, hc2]
      exact ⟨leAssign_allOnes _, hne⟩

/-- Endpoint-parity characterization for `altNumFrom`: `alt^+(f, x)` is even iff `f(x) = f(1^n)`. -/
theorem altNumFrom_mod_two_eq_endpoints (f : Assignment n → Bool) (x : Assignment n) :
    altNumFrom f x % 2 = 0 ↔ f x = f (allOnes n) := by
  obtain ⟨c, hx, hs⟩ := hasAltChainFrom_altNumFrom f x
  have hmax : ∀ m, HasAltChainFrom f x m → m ≤ altNumFrom f x := fun _ hm => le_altNumFrom hm
  have hc0 : f (c 0) = f x := by
    by_contra hne
    have h1 := hmax _ (hasAltChainFrom_prepend_bottom hx hs (Ne.symm hne))
    omega
  have hcl : f (c (Fin.last (altNumFrom f x))) = f (allOnes n) := by
    by_contra hne
    have h1 := hmax _ (hasAltChainFrom_append_ones hx hs hne)
    omega
  have hpar := altChain_endpoint_parity c (fun i => (hs i).2)
  rcases Nat.mod_two_eq_zero_or_one (altNumFrom f x) with h0 | h1
  · simp only [h0, true_iff]
    rw [← hc0, ← hcl]
    exact (hpar.1 h0).symm
  · simp only [h1]
    constructor
    · intro h01; omega
    · intro heq
      exfalso
      apply hpar.2 h1
      rw [hc0, hcl, heq]

/-- A max term of `f` is an input `u ≠ 1^n` with `f(u) ≠ f(1^n)` and `f(x) = f(1^n)` for all
`x ≻ u`. -/
def IsMaxTerm (f : Assignment n → Bool) (u : Assignment n) : Prop :=
  u ≠ allOnes n ∧ f u ≠ f (allOnes n) ∧ ∀ x, ltAssign u x → f x = f (allOnes n)

/-- A min term of `f` is an input `d ≠ 0^n` with `f(d) ≠ f(0^n)` and `f(x) = f(0^n)` for all
`x ≺ d`. -/
def IsMinTerm (f : Assignment n → Bool) (d : Assignment n) : Prop :=
  d ≠ vecZero n ∧ f d ≠ f (vecZero n) ∧ ∀ x, ltAssign x d → f x = f (vecZero n)

/-- Every input `x` with `f x ≠ f (allOnes n)` lies below some max term `u ≽ x`. -/
theorem exists_isMaxTerm_ge {f : Assignment n → Bool} {x : Assignment n}
    (hx : f x ≠ f (allOnes n)) : ∃ u : Assignment n, leAssign x u ∧ IsMaxTerm f u := by
  classical
  let S : Finset (Assignment n) :=
    Finset.univ.filter fun u => leAssign x u ∧ f u ≠ f (allOnes n)
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, leAssign_refl x, hx⟩
  obtain ⟨u, huS, huMax⟩ := Finset.exists_max_image S hammingWeight ⟨x, hxS⟩
  have huProp := (Finset.mem_filter.mp huS).2
  refine ⟨u, huProp.1, ?_, huProp.2, ?_⟩
  · intro heq; rw [heq] at huProp; exact huProp.2 rfl
  · intro z hlt
    by_contra hne
    have hzS : z ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, leAssign_trans huProp.1 hlt.1, hne⟩
    have hhw1 := huMax z hzS
    have hhw2 := hammingWeight_lt_of_ltAssign hlt
    omega

/-- Every input `x` with `f x ≠ f (vecZero n)` lies above some min term `d ≼ x`. -/
theorem exists_isMinTerm_le {f : Assignment n → Bool} {x : Assignment n}
    (hx : f x ≠ f (vecZero n)) : ∃ d : Assignment n, leAssign d x ∧ IsMinTerm f d := by
  classical
  let S : Finset (Assignment n) :=
    Finset.univ.filter fun d => leAssign d x ∧ f d ≠ f (vecZero n)
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, leAssign_refl x, hx⟩
  obtain ⟨d, hdS, hdMin⟩ := Finset.exists_min_image S hammingWeight ⟨x, hxS⟩
  have hdProp := (Finset.mem_filter.mp hdS).2
  refine ⟨d, hdProp.1, ?_, hdProp.2, ?_⟩
  · intro heq; rw [heq] at hdProp; exact hdProp.2 rfl
  · intro z hlt
    by_contra hne
    have hzS : z ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, leAssign_trans hlt.1 hdProp.1, hne⟩
    have hhw1 := hdMin z hzS
    have hhw2 := hammingWeight_lt_of_ltAssign hlt
    omega

/-- Dualization swaps max terms of `f` and min terms of `dualFn f`. -/
theorem isMaxTerm_dualFn_iff (f : Assignment n → Bool) (u : Assignment n) :
    IsMaxTerm (dualFn f) (flipAll u) ↔ IsMinTerm f u := by
  constructor
  · rintro ⟨hne, hval, hall⟩
    refine ⟨fun hu => hne (by rw [hu, flipAll_vecZero]), ?_, ?_⟩
    · simpa [dualFn, flipAll_vecZero] using hval
    · intro x hlt
      have hlt' : ltAssign (flipAll u) (flipAll x) := (ltAssign_flipAll_iff u x).mpr hlt
      simpa [dualFn, flipAll_vecZero] using hall (flipAll x) hlt'
  · rintro ⟨hne, hval, hall⟩
    refine ⟨fun hu => hne (by have := congrArg flipAll hu; simpa using this), ?_, ?_⟩
    · simpa [dualFn, flipAll_allOnes] using hval
    · intro x hlt
      have hlt' : ltAssign (flipAll x) u := by
        apply (ltAssign_flipAll_iff u (flipAll x)).mp
        simpa [flipAll_flipAll] using hlt
      simpa [dualFn, flipAll_allOnes] using hall (flipAll x) hlt'

/-- Every coordinate in `zeroCoords u` is sensitive at a max term `u`. -/
theorem zeroCoords_subset_sens_of_isMaxTerm {f : Assignment n → Bool} {u : Assignment n}
    (hu : IsMaxTerm f u) : ∀ i ∈ zeroCoords u, f (flipBit u i) ≠ f u := by
  intro i hi
  have hui : u i = false := (Finset.mem_filter.mp hi).2
  have hlt := ltAssign_flipBit_of_false hui
  rw [hu.2.2 _ hlt]
  exact Ne.symm hu.2.1

/-- If `u` is a max term of `f`, then `alt(f, u) + 1 ≤ alt(f)`. -/
theorem altNumAt_add_one_le_altNum_of_isMaxTerm {f : Assignment n → Bool} {u : Assignment n}
    (hu : IsMaxTerm f u) : altNumAt f u + 1 ≤ altNum f := by
  obtain ⟨c, hs, hl⟩ := hasAltChainTo_altNumAt f u
  have hcl : f (c (Fin.last (altNumAt f u))) = f u := by
    by_contra hne
    have h1 := le_altNumAt (hasAltChainTo_append_top hs hl hne)
    omega
  have hne : f (c (Fin.last (altNumAt f u))) ≠ f (allOnes n) := by
    rw [hcl]; exact hu.2.1
  exact le_altNum (hasAltChainTo_append_top hs (leAssign_trans hl (leAssign_allOnes u)) hne)

/-- If `d` is a min term of `f`, then `alt^+(f, d) + 1 ≤ alt(f)`. -/
theorem altNumFrom_add_one_le_altNum_of_isMinTerm {f : Assignment n → Bool} {d : Assignment n}
    (hd : IsMinTerm f d) : altNumFrom f d + 1 ≤ altNum f := by
  obtain ⟨c, hx, hs⟩ := hasAltChainFrom_altNumFrom f d
  have hc0 : f (c 0) = f d := by
    by_contra hne
    have h1 := le_altNumFrom (hasAltChainFrom_prepend_bottom hx hs (Ne.symm hne))
    omega
  have hne : f (vecZero n) ≠ f (c 0) := by
    rw [hc0]; exact Ne.symm hd.2.1
  exact le_altNum ⟨Fin.cons (vecZero n) c,
    fun i => Fin.cases ⟨vecZero_leAssign _, hne⟩ (fun j => hs j) i,
    leAssign_allOnes _⟩

private theorem altNum_concat_helper {f : Assignment n → Bool} {w : Assignment n} :
    ∀ k₁ k₂ : ℕ,
      HasAltChainTo (restrictBelow f w) (allOnes n) k₁ →
      HasAltChainTo (restrictAbove f w) (allOnes n) k₂ →
      k₁ + k₂ ≤ altNum f
  | 0, _, _, h₂ => by
      obtain ⟨c₂, hs₂, _⟩ := h₂
      let d₂ : Fin (_ + 1) → Assignment n := fun i j => c₂ i j || w j
      rw [Nat.zero_add]
      refine le_altNum ⟨d₂, fun i => ⟨fun j hj => ?_, (hs₂ i).2⟩, leAssign_allOnes _⟩
      simp only [d₂, Bool.or_eq_true] at hj ⊢
      rcases hj with h | h
      · exact Or.inl ((hs₂ i).1 j h)
      · exact Or.inr h
  | m₁ + 1, 0, h₁, _ => by
      obtain ⟨c₁, hs₁, _⟩ := h₁
      let d₁ : Fin (m₁ + 2) → Assignment n := fun i j => c₁ i j && w j
      refine le_altNum ⟨d₁, fun i => ⟨fun j hj => ?_, (hs₁ i).2⟩, leAssign_allOnes _⟩
      simp only [d₁, Bool.and_eq_true] at hj ⊢
      exact ⟨(hs₁ i).1 j hj.1, hj.2⟩
  | m₁ + 1, m₂ + 1, h₁, h₂ => by
      obtain ⟨c₁, hs₁, _⟩ := h₁
      obtain ⟨c₂, hs₂, _⟩ := h₂
      let d₁ : Fin (m₁ + 2) → Assignment n := fun i j => c₁ i j && w j
      let d₂ : Fin (m₂ + 2) → Assignment n := fun i j => c₂ i j || w j
      have hd₁_step : ∀ i : Fin (m₁ + 1), leAssign (d₁ i.castSucc) (d₁ i.succ) ∧
          f (d₁ i.castSucc) ≠ f (d₁ i.succ) := by
        intro i
        refine ⟨fun j hj => ?_, (hs₁ i).2⟩
        simp only [d₁, Bool.and_eq_true] at hj ⊢
        exact ⟨(hs₁ i).1 j hj.1, hj.2⟩
      have hd₂_step : ∀ i : Fin (m₂ + 1), leAssign (d₂ i.castSucc) (d₂ i.succ) ∧
          f (d₂ i.castSucc) ≠ f (d₂ i.succ) := by
        intro i
        refine ⟨fun j hj => ?_, (hs₂ i).2⟩
        simp only [d₂, Bool.or_eq_true] at hj ⊢
        rcases hj with h | h
        · exact Or.inl ((hs₂ i).1 j h)
        · exact Or.inr h
      have hd₁_le_w : ∀ i, leAssign (d₁ i) w := fun i j hj => (Bool.and_eq_true _ _ ▸ hj).2
      have hw_le_d₂ : ∀ i, leAssign w (d₂ i) := fun i j hj => by simp [d₂, hj]
      have hmid : leAssign (d₁ (Fin.last (m₁ + 1))) (d₂ 0) :=
        leAssign_trans (hd₁_le_w _) (hw_le_d₂ 0)
      by_cases heq : f (d₁ (Fin.last (m₁ + 1))) = f (d₂ 0)
      · let cat : Fin ((m₁ + 1) + (m₂ + 1) + 1) → Assignment n := fun idx =>
          if h : idx.val ≤ m₁ then d₁ ⟨idx.val, by omega⟩
          else d₂ ⟨idx.val - (m₁ + 1), by omega⟩
        refine le_altNum ⟨cat, ?_, leAssign_allOnes _⟩
        intro i
        by_cases hi : i.val < m₁
        · have hc1 : cat i.castSucc = d₁ (⟨i.val, by omega⟩ : Fin (m₁ + 1)).castSucc := by
            dsimp only [cat]; split_ifs with h
            · rfl
            · simp at h; omega
          have hc2 : cat i.succ = d₁ (⟨i.val, by omega⟩ : Fin (m₁ + 1)).succ := by
            dsimp only [cat]; split_ifs with h
            · rfl
            · simp at h; omega
          rw [hc1, hc2]
          exact hd₁_step ⟨i.val, by omega⟩
        · by_cases hiEq : i.val = m₁
          · have hc1 : cat i.castSucc = d₁ (Fin.last m₁).castSucc := by
              dsimp only [cat]; split_ifs with h
              · congr 1; ext; simp [hiEq]
              · simp [hiEq] at h
            have hc2 : cat i.succ = d₂ 0 := by
              dsimp only [cat]; split_ifs with h
              · simp [hiEq] at h
              · congr 1; ext; simp [hiEq]
            have hs_last := hd₁_step (Fin.last m₁)
            have hle_last : leAssign (d₁ (Fin.last m₁).succ) (d₂ 0) := by
              have hls : (Fin.last m₁).succ = Fin.last (m₁ + 1) := by ext; simp
              simpa [hls] using hmid
            have heq_last : f (d₁ (Fin.last m₁).succ) = f (d₂ 0) := by
              have hls : (Fin.last m₁).succ = Fin.last (m₁ + 1) := by ext; simp
              simpa [hls] using heq
            rw [hc1, hc2]
            exact ⟨leAssign_trans hs_last.1 hle_last, fun hc => hs_last.2 (hc.trans heq_last.symm)⟩
          · have hc1 : cat i.castSucc = d₂ (⟨i.val - (m₁ + 1), by omega⟩ : Fin (m₂ + 1)).castSucc := by
              dsimp only [cat]; split_ifs with h
              · simp at h; omega
              · rfl
            have hc2 : cat i.succ = d₂ (⟨i.val - (m₁ + 1), by omega⟩ : Fin (m₂ + 1)).succ := by
              dsimp only [cat]; split_ifs with h
              · simp at h; omega
              · congr 1; ext; simp; omega
            rw [hc1, hc2]
            exact hd₂_step ⟨i.val - (m₁ + 1), by omega⟩
      · let cat : Fin ((m₁ + 1) + (m₂ + 1) + 1 + 1) → Assignment n := fun idx =>
          if h : idx.val ≤ m₁ + 1 then d₁ ⟨idx.val, by omega⟩
          else d₂ ⟨idx.val - (m₁ + 2), by omega⟩
        have hbig : (m₁ + 1) + (m₂ + 1) + 1 ≤ altNum f := by
          refine le_altNum ⟨cat, ?_, leAssign_allOnes _⟩
          intro i
          by_cases hi : i.val < m₁ + 1
          · have hc1 : cat i.castSucc = d₁ (⟨i.val, by omega⟩ : Fin (m₁ + 1)).castSucc := by
              dsimp only [cat]; split_ifs with h
              · rfl
              · simp at h; omega
            have hc2 : cat i.succ = d₁ (⟨i.val, by omega⟩ : Fin (m₁ + 1)).succ := by
              dsimp only [cat]; split_ifs with h
              · rfl
              · simp at h; omega
            rw [hc1, hc2]
            exact hd₁_step ⟨i.val, by omega⟩
          · by_cases hiEq : i.val = m₁ + 1
            · have hc1 : cat i.castSucc = d₁ (Fin.last (m₁ + 1)) := by
                dsimp only [cat]; split_ifs with h
                · congr 1; ext; simp [hiEq]
                · simp [hiEq] at h
              have hc2 : cat i.succ = d₂ 0 := by
                dsimp only [cat]; split_ifs with h
                · simp [hiEq] at h
                · congr 1; ext; simp [hiEq]
              rw [hc1, hc2]
              exact ⟨hmid, heq⟩
            · have hc1 : cat i.castSucc = d₂ (⟨i.val - (m₁ + 2), by omega⟩ : Fin (m₂ + 1)).castSucc := by
                dsimp only [cat]; split_ifs with h
                · simp at h; omega
                · rfl
              have hc2 : cat i.succ = d₂ (⟨i.val - (m₁ + 2), by omega⟩ : Fin (m₂ + 1)).succ := by
                dsimp only [cat]; split_ifs with h
                · simp at h; omega
                · congr 1; ext; simp; omega
              rw [hc1, hc2]
              exact hd₂_step ⟨i.val - (m₁ + 2), by omega⟩
        omega

/-- Concatenating chains in `restrictBelow f w` and `restrictAbove f w` bounds
`alt(f|_{≼ w}) + alt(f|_{≽ w}) ≤ alt(f)`. -/
theorem altNum_restrictBelow_add_restrictAbove_le (f : Assignment n → Bool) (w : Assignment n) :
    altNum (restrictBelow f w) + altNum (restrictAbove f w) ≤ altNum f :=
  altNum_concat_helper _ _
    (hasAltChainTo_altNum (restrictBelow f w))
    (hasAltChainTo_altNum (restrictAbove f w))

/-- Alternating number of `restrictBelow f w` is bounded by `alt(f, w)`. -/
theorem altNum_restrictBelow_le_altNumAt (f : Assignment n → Bool) (w : Assignment n) :
    altNum (restrictBelow f w) ≤ altNumAt f w := by
  obtain ⟨c, hs, _⟩ := hasAltChainTo_altNum (restrictBelow f w)
  let d : Fin (altNum (restrictBelow f w) + 1) → Assignment n := fun i j => c i j && w j
  refine le_altNumAt ⟨d, fun i => ⟨fun j hj => ?_, (hs i).2⟩, fun j hj => ?_⟩
  · simp only [d, Bool.and_eq_true] at hj ⊢
    exact ⟨(hs i).1 j hj.1, hj.2⟩
  · exact (Bool.and_eq_true _ _ ▸ hj).2

/-- Alternating number of `restrictAbove f w` is bounded by `alt^+(f, w)`. -/
theorem altNum_restrictAbove_le_altNumFrom (f : Assignment n → Bool) (w : Assignment n) :
    altNum (restrictAbove f w) ≤ altNumFrom f w := by
  obtain ⟨c, hs, _⟩ := hasAltChainTo_altNum (restrictAbove f w)
  let d : Fin (altNum (restrictAbove f w) + 1) → Assignment n := fun i j => c i j || w j
  refine le_altNumFrom ⟨d, fun j hj => by simp [d, hj], fun i => ⟨fun j hj => ?_, (hs i).2⟩⟩
  simp only [d, Bool.or_eq_true] at hj ⊢
  rcases hj with h | h
  · exact Or.inl ((hs i).1 j h)
  · exact Or.inr h

/-- Subcube restrictions never increase alternating number. -/
theorem altNum_restrictSubcube_le (f : Assignment n → Bool) (S : Finset (Fin n))
    (a : Assignment n) : altNum (restrictSubcube f S a) ≤ altNum f := by
  obtain ⟨c, hs, _⟩ := hasAltChainTo_altNum (restrictSubcube f S a)
  let d : Fin (altNum (restrictSubcube f S a) + 1) → Assignment n :=
    fun i j => if j ∈ S then a j else c i j
  refine le_altNum ⟨d, fun i => ⟨fun j hj => ?_, (hs i).2⟩, leAssign_allOnes _⟩
  by_cases hjS : j ∈ S
  · simp [d, hjS] at hj ⊢; exact hj
  · simp only [d, hjS, ↓reduceIte] at hj ⊢
    exact (hs i).1 j hj

/-- `alt(¬f) = alt(f)`. -/
theorem altNum_negFn1 (f : Assignment n → Bool) : altNum (negFn1 f) = altNum f := by
  apply Nat.le_antisymm
  · obtain ⟨c, hs, _⟩ := hasAltChainTo_altNum (negFn1 f)
    exact le_altNum ⟨c, fun i => ⟨(hs i).1, fun h => (hs i).2 (by simp [negFn1, h])⟩,
      leAssign_allOnes _⟩
  · obtain ⟨c, hs, _⟩ := hasAltChainTo_altNum f
    exact le_altNum ⟨c, fun i => ⟨(hs i).1, fun h => (hs i).2 (by simpa [negFn1] using h)⟩,
      leAssign_allOnes _⟩

/-- `alt(f(x̄)) = alt(f)`. -/
theorem altNum_dualFn (f : Assignment n → Bool) : altNum (dualFn f) = altNum f := by
  have hle : ∀ g : Assignment n → Bool, altNum (dualFn g) ≤ altNum g := by
    intro g
    obtain ⟨c, hs, _⟩ := hasAltChainTo_altNum (dualFn g)
    let k := altNum (dualFn g)
    let c' : Fin (k + 1) → Assignment n := fun i => flipAll (c ⟨k - i.val, by omega⟩)
    refine le_altNum ⟨c', fun i => ?_, leAssign_allOnes _⟩
    have idx_lt : k - (i.val + 1) < k := by omega
    let j : Fin k := ⟨k - (i.val + 1), idx_lt⟩
    have hstep := hs j
    have hj1 : j.castSucc = ⟨k - (i.val + 1), by omega⟩ := rfl
    have hj2 : j.succ = ⟨k - i.val, by omega⟩ := by ext; simp [j]; omega
    have hord := (leAssign_flipAll_iff _ _).mpr hstep.1
    have hc1 : c' i.castSucc = flipAll (c j.succ) := by
      dsimp only [c']; congr 2; rw [hj2]; ext; simp
    have hc2 : c' i.succ = flipAll (c j.castSucc) := by
      dsimp only [c']; congr 2
    rw [hc1, hc2]
    exact ⟨hord, fun heq => hstep.2 heq.symm⟩
  exact Nat.le_antisymm (hle f) (by simpa using hle (dualFn f))

/-- `alt(f) = 0` iff `f` is a constant function. -/
theorem altNum_eq_zero_iff (f : Assignment n → Bool) :
    altNum f = 0 ↔ ∃ b : Bool, ∀ x : Assignment n, f x = b := by
  constructor
  · intro h0
    refine ⟨f (vecZero n), fun x => ?_⟩
    by_contra hne
    have h1 : 1 ≤ altNum f := le_altNum (k := 1) ⟨![vecZero n, x], fun i => by
      fin_cases i; exact ⟨vecZero_leAssign x, Ne.symm hne⟩, leAssign_allOnes x⟩
    omega
  · rintro ⟨b, hb⟩
    by_contra hne
    have h1 : 1 ≤ altNum f := Nat.pos_of_ne_zero hne
    obtain ⟨c, hs, _⟩ := hasAltChainTo_altNum f
    have hstep := hs ⟨0, h1⟩
    apply hstep.2
    rw [hb _, hb _]

/-- Monotonicity predicate `x ≼ y → f(x) ≤ f(y)`. -/
def IsMonotone (f : Assignment n → Bool) : Prop :=
  ∀ x y : Assignment n, leAssign x y → f x = true → f y = true

/-- Anti-monotonicity predicate `x ≼ y → f(y) ≤ f(x)`. -/
def IsAntiMonotone (f : Assignment n → Bool) : Prop :=
  ∀ x y : Assignment n, leAssign x y → f y = true → f x = true

/-- `IsAntiMonotone f ↔ IsMonotone (negFn1 f)`. -/
theorem isAntiMonotone_iff_isMonotone_negFn1 (f : Assignment n → Bool) :
    IsAntiMonotone f ↔ IsMonotone (negFn1 f) := by
  constructor
  · intro h x y hxy hfx
    cases hfy : f y
    · simp [negFn1, hfy]
    · have := h x y hxy hfy
      simp [negFn1, this] at hfx
  · intro h x y hxy hfy
    by_contra hxf
    have hx : negFn1 f x = true := by simp [negFn1, Bool.eq_false_iff.mpr hxf]
    have hy := h x y hxy hx
    simp [negFn1, hfy] at hy

/-- Monotone or anti-monotone functions have `alt(f) ≤ 1`. -/
theorem altNum_le_one_of_monotone_or_anti {f : Assignment n → Bool}
    (h : IsMonotone f ∨ IsAntiMonotone f) : altNum f ≤ 1 := by
  by_contra hgt
  have h2 : 2 ≤ altNum f := by omega
  obtain ⟨c, hs, _⟩ := hasAltChainTo_altNum f
  have h01 := hs ⟨0, by omega⟩
  have h12 := hs ⟨1, by omega⟩
  have h0eq : (⟨0, by omega⟩ : Fin (altNum f)).castSucc = (0 : Fin (altNum f + 1)) := by ext; simp
  have h1eq : (⟨0, by omega⟩ : Fin (altNum f)).succ = ⟨1, by omega⟩ := by ext; simp
  have h1c : (⟨1, by omega⟩ : Fin (altNum f)).castSucc = ⟨1, by omega⟩ := by ext; simp
  have h2eq : (⟨1, by omega⟩ : Fin (altNum f)).succ = ⟨2, by omega⟩ := by ext; simp
  rw [h0eq, h1eq] at h01
  rw [h1c, h2eq] at h12
  rcases h with hm | ha
  · cases hf0 : f (c 0)
    · have hf1 : f (c ⟨1, by omega⟩) = true :=
        Bool.eq_true_of_not_eq_false (by simpa [hf0] using h01.2.symm)
      have hf2 : f (c ⟨2, by omega⟩) = true := hm _ _ h12.1 hf1
      exact h12.2 (hf1.trans hf2.symm)
    · have hf1 : f (c ⟨1, by omega⟩) = true := hm _ _ h01.1 hf0
      exact h01.2 (hf0.trans hf1.symm)
  · cases hf0 : f (c 0)
    · have hf1 : f (c ⟨1, by omega⟩) = true :=
        Bool.eq_true_of_not_eq_false (by simpa [hf0] using h01.2.symm)
      have hf0' := ha _ _ h01.1 hf1
      rw [hf0] at hf0'; exact Bool.noConfusion hf0'
    · have hf1 : f (c ⟨1, by omega⟩) = false :=
        Bool.eq_false_iff.mpr (by simpa [hf0] using h01.2.symm)
      have hf2 : f (c ⟨2, by omega⟩) = true :=
        Bool.eq_true_of_not_eq_false (by simpa [hf1] using h12.2.symm)
      have hf1' := ha _ _ h12.1 hf2
      rw [hf1] at hf1'; exact Bool.noConfusion hf1'

/-- Any function with `alt(f) ≤ 1` is monotone or anti-monotone. -/
theorem monotone_or_anti_of_altNum_le_one {f : Assignment n → Bool} (h : altNum f ≤ 1) :
    IsMonotone f ∨ IsAntiMonotone f := by
  cases h0 : f (vecZero n)
  · left
    intro x y hxy hfx
    by_contra hfy
    have hfy' : f y = false := Bool.eq_false_iff.mpr hfy
    let ch : Fin 3 → Assignment n := fun i => match i with
      | ⟨0, _⟩ => vecZero n
      | ⟨1, _⟩ => x
      | ⟨2, _⟩ => y
    have h2 : 2 ≤ altNum f := le_altNum (k := 2) ⟨ch, fun i => by
      fin_cases i
      · exact ⟨vecZero_leAssign x, by dsimp [ch]; rw [h0, hfx]; decide⟩
      · exact ⟨hxy, by dsimp [ch]; rw [hfx, hfy']; decide⟩, leAssign_allOnes y⟩
    omega
  · right
    intro x y hxy hfy
    by_contra hfx
    have hfx' : f x = false := Bool.eq_false_iff.mpr hfx
    let ch : Fin 3 → Assignment n := fun i => match i with
      | ⟨0, _⟩ => vecZero n
      | ⟨1, _⟩ => x
      | ⟨2, _⟩ => y
    have h2 : 2 ≤ altNum f := le_altNum (k := 2) ⟨ch, fun i => by
      fin_cases i
      · exact ⟨vecZero_leAssign x, by dsimp [ch]; rw [h0, hfx']; decide⟩
      · exact ⟨hxy, by dsimp [ch]; rw [hfx', hfy]; decide⟩, leAssign_allOnes y⟩
    omega

/-- `alt(f) = 1` iff `f` is non-constant and monotone or anti-monotone. -/
theorem altNum_eq_one_iff (f : Assignment n → Bool) :
    altNum f = 1 ↔ (∃ x y, f x ≠ f y) ∧ (IsMonotone f ∨ IsAntiMonotone f) := by
  constructor
  · intro h1
    refine ⟨?_, monotone_or_anti_of_altNum_le_one (h1 ▸ le_rfl)⟩
    by_contra hconst
    push Not at hconst
    have h0 : altNum f = 0 := (altNum_eq_zero_iff f).mpr ⟨f (vecZero n), fun x => hconst x _⟩
    omega
  · rintro ⟨⟨x, y, hxy⟩, hm⟩
    have hle := altNum_le_one_of_monotone_or_anti hm
    have hne0 : altNum f ≠ 0 := by
      intro h0
      obtain ⟨b, hb⟩ := (altNum_eq_zero_iff f).mp h0
      exact hxy ((hb x).trans (hb y).symm)
    omega

end AlternatingNumber

/-! ## Section 3: Sensitivity, Block Sensitivity, and Certificate Complexity -/

section SensitivityAndCertificates

variable {n : ℕ}

/-- Sensitivity `s(f, x)` of `f` at input `x`. -/
def sensAt (f : Assignment n → Bool) (x : Assignment n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => f (flipBit x i) ≠ f x).card

/-- Global sensitivity `s(f) = max_x s(f, x)`. -/
def sens (f : Assignment n → Bool) : ℕ :=
  Finset.univ.sup (sensAt f)

/-- `s(f, x) ≤ s(f)` for every `x`. -/
theorem sensAt_le_sens (f : Assignment n → Bool) (x : Assignment n) : sensAt f x ≤ sens f :=
  Finset.le_sup (Finset.mem_univ x)

/-- If every `i ∈ S` is sensitive at `x`, then `S.card ≤ sensAt f x`. -/
theorem card_le_sensAt {f : Assignment n → Bool} {x : Assignment n} {S : Finset (Fin n)}
    (h : ∀ i ∈ S, f (flipBit x i) ≠ f x) : S.card ≤ sensAt f x :=
  Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, h i hi⟩

/-- `s(f, x) ≤ bs(f, x)` via singleton sensitive blocks `{i}`. -/
theorem sensAt_le_bsAt (f : Assignment n → Bool) (x : Assignment n) : sensAt f x ≤ bsAt f x := by
  classical
  let S := Finset.univ.filter fun i : Fin n => f (flipBit x i) ≠ f x
  let e := (S.orderEmbOfFin rfl : Fin S.card ↪o Fin n)
  refine le_bsAt ⟨fun k => {e k}, fun i j hij => ?_, fun k => ?_⟩
  · rw [Finset.disjoint_singleton]
    exact fun heq => hij (e.injective heq)
  · rw [← flipBit_eq_flipBlock]
    have hm : e k ∈ S := Finset.orderEmbOfFin_mem S rfl k
    exact (Finset.mem_filter.mp hm).2

/-- `s(f) ≤ bs(f)` for every Boolean function `f`. -/
theorem sens_le_bs (f : Assignment n → Bool) : sens f ≤ bs f :=
  Finset.sup_le fun x _ => (sensAt_le_bsAt f x).trans (bsAt_le_bs f x)

/-- `s(¬f) = s(f)`. -/
@[simp] theorem sens_negFn1 (f : Assignment n → Bool) : sens (negFn1 f) = sens f := by
  have h1 : ∀ x, sensAt (negFn1 f) x = sensAt f x := by
    intro x; dsimp only [sensAt, negFn1]
    congr 1; ext i; simp
  unfold sens; congr 1; funext x; exact h1 x

/-- `bs(¬f, x) = bs(f, x)` and `bs(¬f) = bs(f)`. -/
@[simp] theorem bs_negFn1 (f : Assignment n → Bool) : bs (negFn1 f) = bs f := by
  have h1 : ∀ x k, HasSensitiveBlocks (negFn1 f) x k ↔ HasSensitiveBlocks f x k := by
    intro x k
    refine ⟨fun ⟨B, hd, hs⟩ => ⟨B, hd, fun i => ?_⟩, fun ⟨B, hd, hs⟩ => ⟨B, hd, fun i => ?_⟩⟩
    · intro heq; apply hs i; simp [negFn1, heq]
    · intro heq; apply hs i; simpa [negFn1] using heq
  have h2 : ∀ x, bsAt (negFn1 f) x = bsAt f x := by
    intro x
    apply Nat.le_antisymm
    · exact le_bsAt ((h1 x _).mp (hasSensitiveBlocks_bsAt (negFn1 f) x))
    · exact le_bsAt ((h1 x _).mpr (hasSensitiveBlocks_bsAt f x))
  unfold bs; congr 1; funext x; exact h2 x

/-- `s(dualFn f, flipAll x) = s(f, x)` and `s(dualFn f) = s(f)`. -/
@[simp] theorem sens_dualFn (f : Assignment n → Bool) : sens (dualFn f) = sens f := by
  have h1 : ∀ x, sensAt (dualFn f) x = sensAt f (flipAll x) := by
    intro x; dsimp only [sensAt, dualFn]
    congr 1; ext i
    simp [flipAll_flipBit]
  unfold sens
  apply Nat.le_antisymm
  · exact Finset.sup_le fun x _ => (h1 x) ▸ Finset.le_sup (Finset.mem_univ (flipAll x))
  · exact Finset.sup_le fun x _ => by
      have hx := Finset.le_sup (f := sensAt (dualFn f)) (Finset.mem_univ (flipAll x))
      simpa [h1] using hx

/-- `bs(dualFn f, flipAll x) = bs(f, x)`. -/
theorem bsAt_dualFn (f : Assignment n → Bool) (x : Assignment n) :
    bsAt (dualFn f) (flipAll x) = bsAt f x := by
  have h1 : ∀ k, HasSensitiveBlocks (dualFn f) (flipAll x) k ↔ HasSensitiveBlocks f x k := by
    intro k
    refine ⟨fun ⟨B, hd, hs⟩ => ⟨B, hd, fun i => ?_⟩, fun ⟨B, hd, hs⟩ => ⟨B, hd, fun i => ?_⟩⟩
    · have hsi := hs i
      simpa [dualFn, flipAll_flipBlock] using hsi
    · have hsi := hs i
      simpa [dualFn, flipAll_flipBlock] using hsi
  apply Nat.le_antisymm
  · exact le_bsAt ((h1 _).mp (hasSensitiveBlocks_bsAt (dualFn f) (flipAll x)))
  · exact le_bsAt ((h1 _).mpr (hasSensitiveBlocks_bsAt f x))

/-- `bs(dualFn f) = bs(f)`. -/
@[simp] theorem bs_dualFn (f : Assignment n → Bool) : bs (dualFn f) = bs f := by
  unfold bs
  apply Nat.le_antisymm
  · refine Finset.sup_le fun x _ => ?_
    have hx := bsAt_dualFn f (flipAll x)
    rw [flipAll_flipAll] at hx
    rw [hx]
    exact Finset.le_sup (Finset.mem_univ (flipAll x))
  · refine Finset.sup_le fun x _ => ?_
    rw [← bsAt_dualFn f x]
    exact Finset.le_sup (Finset.mem_univ (flipAll x))

/-- Subcube restrictions never increase sensitivity. -/
theorem sens_restrictSubcube_le (f : Assignment n → Bool) (S : Finset (Fin n)) (a : Assignment n) :
    sens (restrictSubcube f S a) ≤ sens f := by
  refine Finset.sup_le fun x _ => ?_
  let x' : Assignment n := fun j => if j ∈ S then a j else x j
  have hsub : (Finset.univ.filter fun i => restrictSubcube f S a (flipBit x i) ≠
      restrictSubcube f S a x) ⊆
      Finset.univ.filter fun i => f (flipBit x' i) ≠ f x' := by
    intro i hi
    have hne := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases hiS : i ∈ S
    · exfalso; apply hne; dsimp only [restrictSubcube]; congr 1; funext j
      by_cases hjS : j ∈ S
      · simp [hjS]
      · have hji : j ≠ i := fun heq => hjS (heq ▸ hiS)
        simp [hjS, flipBit, hji]
    · have heq : (fun j => if j ∈ S then a j else flipBit x i j) = flipBit x' i := by
        funext j
        by_cases hjS : j ∈ S
        · have hji : j ≠ i := fun heq => hiS (heq ▸ hjS)
          simp [hjS, flipBit, hji, x']
        · by_cases hji : j = i
          · subst hji; simp [hjS, flipBit, x']
          · simp [hjS, flipBit, hji, x']
      simpa [restrictSubcube, heq, x'] using hne
  exact (Finset.card_le_card hsub).trans (sensAt_le_sens f x')

/-- `restrictBelow` never increases sensitivity. -/
theorem sens_restrictBelow_le (f : Assignment n → Bool) (u : Assignment n) :
    sens (restrictBelow f u) ≤ sens f := by
  rw [restrictBelow_eq_restrictSubcube]
  exact sens_restrictSubcube_le f _ _

/-- `restrictAbove` never increases sensitivity. -/
theorem sens_restrictAbove_le (f : Assignment n → Bool) (d : Assignment n) :
    sens (restrictAbove f d) ≤ sens f := by
  rw [restrictAbove_eq_restrictSubcube]
  exact sens_restrictSubcube_le f _ _

/-- Subcube restrictions never increase block sensitivity. -/
theorem bs_restrictSubcube_le (f : Assignment n → Bool) (S : Finset (Fin n)) (a : Assignment n) :
    bs (restrictSubcube f S a) ≤ bs f := by
  refine Finset.sup_le fun x _ => ?_
  obtain ⟨B, hdisj, hsens⟩ := hasSensitiveBlocks_bsAt (restrictSubcube f S a) x
  let x' : Assignment n := fun j => if j ∈ S then a j else x j
  have hB' : HasSensitiveBlocks f x' (bsAt (restrictSubcube f S a) x) := by
    refine ⟨fun i => B i \ S, fun i j hij => (hdisj i j hij).mono sdiff_subset sdiff_subset,
      fun i => ?_⟩
    have heq : (fun j => if j ∈ S then a j else flipBlock x (B i) j) =
        flipBlock x' (B i \ S) := by
      funext j
      by_cases hjS : j ∈ S
      · simp [hjS, flipBlock, x']
      · by_cases hjB : j ∈ B i <;> simp [hjS, flipBlock, hjB, x']
    have hsi := hsens i
    simpa [restrictSubcube, heq, x'] using hsi
  exact le_bs hB'

/-- `S` is a certificate for `f` at `x` if agreeing with `x` on `S` fixes `f` to `f x`. -/
def IsCertificate (f : Assignment n → Bool) (x : Assignment n) (S : Finset (Fin n)) : Prop :=
  ∀ y : Assignment n, (∀ i ∈ S, y i = x i) → f y = f x

/-- Certificate complexity `C(f, x)` at `x`. -/
noncomputable def certAt (f : Assignment n → Bool) (x : Assignment n) : ℕ := by
  classical
  exact Nat.find (⟨n, Finset.univ, by simp, fun y h => by
    have : y = x := funext fun i => h i (Finset.mem_univ i)
    rw [this]⟩ : ∃ k, ∃ S : Finset (Fin n), S.card ≤ k ∧ IsCertificate f x S)

/-- `certAt f x` is witnessed by an actual certificate `S` with `S.card ≤ certAt f x`. -/
theorem certAt_spec (f : Assignment n → Bool) (x : Assignment n) :
    ∃ S : Finset (Fin n), S.card ≤ certAt f x ∧ IsCertificate f x S := by
  classical
  unfold certAt
  exact Nat.find_spec (⟨n, Finset.univ, by simp, fun y h => by
    have : y = x := funext fun i => h i (Finset.mem_univ i)
    rw [this]⟩ : ∃ k, ∃ S : Finset (Fin n), S.card ≤ k ∧ IsCertificate f x S)

/-- Any certificate `S` at `x` bounds `C(f, x) ≤ S.card`. -/
theorem certAt_le_of_isCertificate {f : Assignment n → Bool} {x : Assignment n}
    {S : Finset (Fin n)} (h : IsCertificate f x S) : certAt f x ≤ S.card := by
  classical
  unfold certAt
  have hwit : ∃ T : Finset (Fin n), T.card ≤ S.card ∧ IsCertificate f x T := ⟨S, le_rfl, h⟩
  exact Nat.find_le hwit

/-- Certificate complexity `C(f) = max_x C(f, x)`. -/
noncomputable def cert (f : Assignment n → Bool) : ℕ :=
  Finset.univ.sup (certAt f)

/-- Minimum certificate complexity `C_min(f) = min_x C(f, x)`. -/
noncomputable def minCert (f : Assignment n → Bool) : ℕ :=
  Finset.univ.inf' ⟨vecZero n, Finset.mem_univ _⟩ (certAt f)

/-- Restriction closure `C_min^{clo}(f) = max_{f'} C_min(f')` over all subfunctions `f'`. -/
noncomputable def minCertClo (f : Assignment n → Bool) : ℕ :=
  Finset.univ.sup fun p : Finset (Fin n) × Assignment n => minCert (restrictSubcube f p.1 p.2)

/-- `C(f, x) ≤ C(f)` for every `x`. -/
theorem certAt_le_cert (f : Assignment n → Bool) (x : Assignment n) : certAt f x ≤ cert f :=
  Finset.le_sup (Finset.mem_univ x)

/-- `C_min(f) ≤ C(f, x)` for every `x`. -/
theorem minCert_le_certAt (f : Assignment n → Bool) (x : Assignment n) : minCert f ≤ certAt f x :=
  Finset.inf'_le _ (Finset.mem_univ x)

/-- `C_min(f)` is attained at some input `x`. -/
theorem exists_certAt_eq_minCert (f : Assignment n → Bool) :
    ∃ x : Assignment n, certAt f x = minCert f := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_inf' ⟨vecZero n, Finset.mem_univ _⟩ (certAt f)
  exact ⟨x, hx.symm⟩

/-- `C_min(f) ≤ C_min^{clo}(f)`. -/
theorem minCert_le_minCertClo (f : Assignment n → Bool) : minCert f ≤ minCertClo f := by
  have heq : restrictSubcube f ∅ (vecZero n) = f := by funext x; simp [restrictSubcube]
  have h := Finset.le_sup (f := fun p : Finset (Fin n) × Assignment n =>
    minCert (restrictSubcube f p.1 p.2)) (Finset.mem_univ ((∅ : Finset (Fin n)), vecZero n))
  dsimp only [minCertClo]
  rw [← heq]
  exact h

/-- Abstract `Finset.univ.sup` map helper (avoids `whnf` unfolding of `minCert`). -/
private theorem sup_comp_le_sup {α β : Type*} [Fintype α] [Fintype β]
    (h : α → ℕ) (k : β → ℕ) (φ : α → β) (hφ : ∀ a, h a = k (φ a)) :
    Finset.univ.sup h ≤ Finset.univ.sup k :=
  Finset.sup_le fun a _ => by rw [hφ a]; exact Finset.le_sup (Finset.mem_univ (φ a))

/-- `C_min^{clo}` is downward non-increasing under subcube restrictions. -/
theorem minCertClo_restrictSubcube_le (f : Assignment n → Bool) (S : Finset (Fin n))
    (a : Assignment n) : minCertClo (restrictSubcube f S a) ≤ minCertClo f :=
  sup_comp_le_sup _ _ (fun p => (S ∪ p.1, fun i => if i ∈ S then a i else p.2 i))
    fun p => congrArg minCert (restrictSubcube_restrictSubcube f S p.1 a p.2)

/-- Every sensitive block at `x` intersects every certificate at `x`, so `bs(f, x) ≤ C(f, x)`. -/
theorem bsAt_le_certAt (f : Assignment n → Bool) (x : Assignment n) : bsAt f x ≤ certAt f x := by
  classical
  obtain ⟨B, hdisj, hsens⟩ := hasSensitiveBlocks_bsAt f x
  obtain ⟨S, hScard, hcert⟩ := certAt_spec f x
  have hmeet : ∀ k : Fin (bsAt f x), ∃ i ∈ S, i ∈ B k := by
    intro k
    by_contra hnone
    push Not at hnone
    apply hsens k
    apply hcert
    intro i hiS
    exact flipBlock_of_not_mem (hnone i hiS)
  choose g hg using hmeet
  have hinj : Function.Injective g := by
    intro k₁ k₂ heq
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj k₁ k₂ hne) (hg k₁).2 (heq ▸ (hg k₂).2)
  have hcard : bsAt f x ≤ S.card := by
    have h0 : (Finset.univ : Finset (Fin (bsAt f x))).card ≤ S.card :=
      Finset.card_le_card_of_injOn g (fun k _ => (hg k).1) (fun k₁ _ k₂ _ heq => hinj heq)
    simpa [Finset.card_fin] using h0
  exact hcard.trans hScard

/-- `bs(f) ≤ C(f)` for every Boolean function `f`. -/
theorem bs_le_cert (f : Assignment n → Bool) : bs f ≤ cert f :=
  Finset.sup_le fun x _ => (bsAt_le_certAt f x).trans (certAt_le_cert f x)

/-- `C(¬f, x) = C(f, x)`. -/
@[simp] theorem certAt_negFn1 (f : Assignment n → Bool) (x : Assignment n) :
    certAt (negFn1 f) x = certAt f x := by
  have hiff : ∀ S, IsCertificate (negFn1 f) x S ↔ IsCertificate f x S := by
    intro S
    refine ⟨fun h y hy => ?_, fun h y hy => by simp [negFn1, h y hy]⟩
    have := h y hy
    simpa [negFn1] using this
  apply Nat.le_antisymm
  · obtain ⟨S, hSc, hS⟩ := certAt_spec f x
    exact (certAt_le_of_isCertificate ((hiff S).mpr hS)).trans hSc
  · obtain ⟨S, hSc, hS⟩ := certAt_spec (negFn1 f) x
    exact (certAt_le_of_isCertificate ((hiff S).mp hS)).trans hSc

/-- `C(dualFn f, flipAll x) = C(f, x)`. -/
theorem certAt_dualFn (f : Assignment n → Bool) (x : Assignment n) :
    certAt (dualFn f) (flipAll x) = certAt f x := by
  have hiff : ∀ S, IsCertificate (dualFn f) (flipAll x) S ↔ IsCertificate f x S := by
    intro S
    constructor
    · intro h y hy
      have hy' : ∀ i ∈ S, flipAll y i = flipAll x i := fun i hi => by simp [flipAll, hy i hi]
      simpa [dualFn, flipAll_flipAll] using h (flipAll y) hy'
    · intro h y hy
      have hy' : ∀ i ∈ S, flipAll y i = x i := fun i hi => by
        have := congrArg Bool.not (hy i hi)
        simpa [flipAll] using this
      simpa [dualFn] using h (flipAll y) hy'
  apply Nat.le_antisymm
  · obtain ⟨S, hSc, hS⟩ := certAt_spec f x
    exact (certAt_le_of_isCertificate ((hiff S).mpr hS)).trans hSc
  · obtain ⟨S, hSc, hS⟩ := certAt_spec (dualFn f) (flipAll x)
    exact (certAt_le_of_isCertificate ((hiff S).mp hS)).trans hSc

/-- `C(f, x) ≤ |S| + C(f|_{S = x|_S}, x)`. -/
theorem certAt_le_card_add_restrictSubcube (f : Assignment n → Bool) (S : Finset (Fin n))
    (x : Assignment n) :
    certAt f x ≤ S.card + certAt (restrictSubcube f S x) x := by
  obtain ⟨T, hTc, hT⟩ := certAt_spec (restrictSubcube f S x) x
  have hcert : IsCertificate f x (S ∪ T) := by
    intro y hy
    have h1 : f y = restrictSubcube f S x y := by
      dsimp only [restrictSubcube]
      congr 1; funext i
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]; exact hy i (Finset.mem_union_left T hi)
      · simp [hi]
    have h2 := hT y fun i hi => hy i (Finset.mem_union_right S hi)
    have h3 : restrictSubcube f S x x = f x := by
      dsimp only [restrictSubcube]; congr 1; funext i; simp
    rw [h1, h2, h3]
  exact (certAt_le_of_isCertificate hcert).trans ((Finset.card_union_le S T).trans (by omega))

/-- `C(f, 0^n) ≤ |zeroCoords u| + C(restrictBelow f u, 0^n)`. -/
theorem certAt_zero_le_zeroCoords_add_restrictBelow (f : Assignment n → Bool) (u : Assignment n) :
    certAt f (vecZero n) ≤ (zeroCoords u).card + certAt (restrictBelow f u) (vecZero n) := by
  rw [restrictBelow_eq_restrictSubcube]
  exact certAt_le_card_add_restrictSubcube f (zeroCoords u) (vecZero n)

end SensitivityAndCertificates

/-! ## Section 4: Facts 4, 5 (`[LZ17-E5]`), 7, 8, `Theorem 6`, and `Lemma 12` -/

section CoreFactsAndLemmas

variable {n : ℕ}

private theorem zmod2_natCast_ne_zero_iff_odd (c : ℕ) : (c : ZMod 2) ≠ 0 ↔ Odd c := by
  rcases Nat.even_or_odd c with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    have hc : (c : ZMod 2) = 0 := by
      rw [hm, ← two_mul, Nat.cast_mul, h2, zero_mul]
    refine ⟨fun h => absurd hc h, fun ⟨k, hk⟩ => by omega⟩
  · have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    have hc : (c : ZMod 2) = 1 := by
      rw [hm, Nat.cast_add, Nat.cast_mul, h2, zero_mul, zero_add, Nat.cast_one]
    exact ⟨fun _ => ⟨m, hm⟩, fun _ => by rw [hc]; decide⟩

private theorem zmod2_natCast_eq_one_of_odd {c : ℕ} (h : Odd c) : (c : ZMod 2) = 1 := by
  obtain ⟨m, hm⟩ := h
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [hm, Nat.cast_add, Nat.cast_mul, h2, zero_mul, zero_add, Nat.cast_one]

/-- **Lin–Zhang '17 Fact 4 (`lz17_fact4_odd_implies_f2Deg_eq`):**
For every `n : ℕ` and `f : Assignment n → Bool`, if `|f⁻¹(1)|` is odd, then `deg₂(f) = n`. -/
theorem lz17_fact4_odd_implies_f2Deg_eq (f : Assignment n → Bool)
    (hodd : Odd (Finset.univ.filter fun x : Assignment n => f x = true).card) :
    f2Deg f = n := by
  have hall1 : hammingWeight (allOnes n) = n := by
    dsimp only [hammingWeight, allOnes]; simp
  have hcoeff : anfCoeff f (allOnes n) =
      ((Finset.univ.filter fun x : Assignment n => f x = true).card : ZMod 2) := by
    dsimp only [anfCoeff]
    have hsub : ∀ x : Assignment n, bitSubset x (allOnes n) = true := by
      intro x; rw [bitSubset_eq_true]; intro i _; rfl
    calc ∑ x : Assignment n, (if bitSubset x (allOnes n) then (if f x then (1 : ZMod 2) else 0) else 0)
        = ∑ x : Assignment n, (if f x = true then (1 : ZMod 2) else 0) :=
            Finset.sum_congr rfl fun x _ => by simp [hsub x]
      _ = _ := by rw [← Finset.sum_filter]; simp
  have hne : anfCoeff f (allOnes n) ≠ 0 := by
    rw [hcoeff]
    exact (zmod2_natCast_ne_zero_iff_odd _).mpr hodd
  have hmem : allOnes n ∈ anfSupport f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  have hle_n : ∀ S : Assignment n, hammingWeight S ≤ n := fun S => by
    dsimp only [hammingWeight]; exact (Finset.card_filter_le _ _).trans (by simp)
  have hle := Finset.le_sup (f := hammingWeight) hmem
  rw [hall1] at hle
  exact le_antisymm (Finset.sup_le fun S _ => hle_n S) hle

/-- **Lin–Zhang '17 Fact 4 (`lz17_fact4_f2Deg_eq_n_iff_odd_of_ne_zero`):**
For every `f : Assignment n → Bool` not identically `false`, `deg₂(f) = n ↔ Odd |f⁻¹(1)|`. -/
theorem lz17_fact4_f2Deg_eq_n_iff_odd_of_ne_zero (f : Assignment n → Bool)
    (hne : ∃ x : Assignment n, f x = true) :
    f2Deg f = n ↔ Odd (Finset.univ.filter fun x : Assignment n => f x = true).card := by
  have hcoeff : anfCoeff f (allOnes n) =
      ((Finset.univ.filter fun x : Assignment n => f x = true).card : ZMod 2) := by
    dsimp only [anfCoeff]
    have hsub : ∀ x : Assignment n, bitSubset x (allOnes n) = true := by
      intro x; rw [bitSubset_eq_true]; intro i _; rfl
    calc ∑ x : Assignment n, (if bitSubset x (allOnes n) then (if f x then (1 : ZMod 2) else 0) else 0)
        = ∑ x : Assignment n, (if f x = true then (1 : ZMod 2) else 0) :=
            Finset.sum_congr rfl fun x _ => by simp [hsub x]
      _ = _ := by rw [← Finset.sum_filter]; simp
  have huniq : ∀ S : Assignment n, hammingWeight S = n → S = allOnes n := by
    intro S hS
    have hsub : (Finset.univ.filter fun i : Fin n => S i = true) = Finset.univ := by
      apply Finset.eq_univ_of_card; simpa [hammingWeight] using hS
    funext i
    have him : i ∈ Finset.univ.filter (fun j : Fin n => S j = true) := by
      rw [hsub]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp him).2
  constructor
  · intro hdeg
    have hemp : (anfSupport f).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      obtain ⟨x, hx⟩ := hne
      have hinv := anf_inversion f x
      have hall0 : ∀ S, anfCoeff f S = 0 := fun S => by
        have hnot : S ∉ anfSupport f := by rw [hem]; simp
        simpa [anfSupport] using hnot
      simp [hall0, hx] at hinv
    obtain ⟨S, hSm, hSmax⟩ := Finset.exists_max_image (anfSupport f) hammingWeight hemp
    have hSw : hammingWeight S = f2Deg f :=
      le_antisymm (Finset.le_sup (f := hammingWeight) hSm) (Finset.sup_le hSmax)
    rw [hdeg] at hSw
    have hnz : anfCoeff f (allOnes n) ≠ 0 := by
      rw [← huniq S hSw]; exact (Finset.mem_filter.mp hSm).2
    rw [hcoeff] at hnz
    exact (zmod2_natCast_ne_zero_iff_odd _).mp hnz
  · exact lz17_fact4_odd_implies_f2Deg_eq f

/-- **Lin–Zhang '17 Fact 4 (`lz17_fact4_f2Deg_eq_n_iff_odd`):**
For every `1 ≤ n` and `f : Assignment n → Bool`, `deg₂(f) = n` iff `|f⁻¹(1)|` is odd. -/
theorem lz17_fact4_f2Deg_eq_n_iff_odd (hn : 1 ≤ n) (f : Assignment n → Bool) :
    f2Deg f = n ↔ Odd (Finset.univ.filter fun x : Assignment n => f x = true).card := by
  constructor
  · intro hdeg
    have hne : ∃ x : Assignment n, f x = true := by
      by_contra hall
      push Not at hall
      have h0 : f2Deg f = 0 := by
        have hanf : ∀ S, anfCoeff f S = 0 := fun S => by
          dsimp only [anfCoeff]
          refine Finset.sum_eq_zero fun x _ => ?_
          have hxf : f x = false := Bool.eq_false_iff.mpr (hall x)
          simp [hxf]
        have hemp : anfSupport f = ∅ := by ext S; simp [anfSupport, hanf S]
        simp [f2Deg, hemp]
      omega
    exact (lz17_fact4_f2Deg_eq_n_iff_odd_of_ne_zero f hne).mp hdeg
  · exact lz17_fact4_odd_implies_f2Deg_eq f

/-- **Lin–Zhang '17 Fact 5 (Unconditional `Nat.log 2` Form):**
`deg₂(f) ≤ Nat.log 2 (sparsity₀₁(f))` for every `f : Assignment n → Bool`. -/
theorem lz17_fact5_f2Deg_le_log2_fourierSparsity (f : Assignment n → Bool) :
    f2Deg f ≤ Nat.log 2 (fourierSparsity ℚ (boolZeroOne ℚ f)) :=
  f2Deg_le_log2_fourierSparsity_zeroOne f

/-- **Repaired Lin–Zhang '17 Fact 5 (`[LZ17-E5]`, Exponential Form with `f ≢ 0` Guard):**
Whenever `f` is not identically `false`, `2 ^ deg₂(f) ≤ sparsity₀₁(f)`. -/
theorem lz17_fact5_two_pow_f2Deg_le_fourierSparsity (f : Assignment n → Bool)
    (hne : ∃ x : Assignment n, f x = true) :
    2 ^ f2Deg f ≤ fourierSparsity ℚ (boolZeroOne ℚ f) :=
  two_pow_f2Deg_le_fourierSparsity_zeroOne hne

/-- **`[LZ17-E5]` Counterexample Witness (`f ≡ false`):**
On `f(x₀) = false`, `deg₂(f) = 0` while `‖f̂_{01}‖₀ = 0`, refuting `2 ^ deg₂(f) ≤ ‖f̂_{01}‖₀`
without the `f ≢ 0` guard. -/
theorem lz17_e5_fact5_zero_counterexample :
    let f : Assignment 1 → Bool := fun _ => false
    f2Deg f = 0 ∧
    fourierSparsity ℚ (boolZeroOne ℚ f) = 0 ∧
    ¬ (2 ^ f2Deg f ≤ fourierSparsity ℚ (boolZeroOne ℚ f)) := by
  intro f
  have hdeg : f2Deg f = 0 := by
    have hanf : ∀ S, anfCoeff f S = 0 := fun S => by simp [anfCoeff, f]
    have hemp : anfSupport f = ∅ := by ext S; simp [anfSupport, hanf S]
    simp [f2Deg, hemp]
  have hsp : fourierSparsity ℚ (boolZeroOne ℚ f) = 0 := by
    have hcoeff : ∀ S, PNP.XORCommFourierSparsityCore.fourierCoeff ℚ (boolZeroOne ℚ f) S = 0 := by
      intro S; simp [PNP.XORCommFourierSparsityCore.fourierCoeff, boolZeroOne, f]
    have hemp : PNP.XORCommFourierSparsityCore.fourierSupport ℚ (boolZeroOne ℚ f) = ∅ := by
      ext S; simp [PNP.XORCommFourierSparsityCore.fourierSupport, hcoeff S]
    simp [fourierSparsity, hemp]
  refine ⟨hdeg, hsp, ?_⟩
  rw [hdeg, hsp]
  decide

/-- **Lin–Zhang '17 Fact 7 (Monotone Case):**
If `f : Assignment n → Bool` is monotone, then `s(f) = bs(f) = C(f)`. -/
theorem lz17_fact7_monotone_sens_eq_bs_eq_cert {f : Assignment n → Bool} (hf : IsMonotone f) :
    sens f = bs f ∧ bs f = cert f := by
  have hcb : cert f ≤ sens f := by
    refine Finset.sup_le fun x _ => ?_
    cases hfx : f x
    · let S : Finset (Assignment n) := Finset.univ.filter fun y => leAssign x y ∧ f y = false
      have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, leAssign_refl x, hfx⟩
      obtain ⟨y, hyS, hyMax⟩ := Finset.exists_max_image S hammingWeight ⟨x, hxS⟩
      have hyProp := (Finset.mem_filter.mp hyS).2
      let T : Finset (Fin n) := Finset.univ.filter fun i => y i = false
      have hcert : IsCertificate f x T := by
        intro z hz
        have hzy : leAssign z y := by
          intro i hzi
          by_contra hyn
          have hyf : y i = false := Bool.eq_false_iff.mpr hyn
          have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyf⟩
          have hzx := hz i hiT
          have hxy := hyProp.1 i
          have hxi : x i = false := by
            cases hx0 : x i
            · rfl
            · rw [hxy hx0] at hyf; exact Bool.noConfusion hyf
          rw [hzx, hxi] at hzi
          exact Bool.noConfusion hzi
        cases hfz : f z
        · exact hfx.symm
        · have := hf z y hzy hfz
          rw [hyProp.2] at this
          exact Bool.noConfusion this
      have hsensT : ∀ i ∈ T, f (flipBit y i) ≠ f y := by
        intro i hi
        have hyf : y i = false := (Finset.mem_filter.mp hi).2
        have hlt := ltAssign_flipBit_of_false hyf
        have hfy' : f (flipBit y i) = true := by
          by_contra hfn
          have hff : f (flipBit y i) = false := Bool.eq_false_iff.mpr hfn
          have hmem : flipBit y i ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, leAssign_trans hyProp.1 hlt.1, hff⟩
          have hhw1 := hyMax _ hmem
          have hhw2 := hammingWeight_lt_of_ltAssign hlt
          omega
        rw [hfy', hyProp.2]; decide
      exact (certAt_le_of_isCertificate hcert).trans
        ((card_le_sensAt hsensT).trans (sensAt_le_sens f y))
    · let S : Finset (Assignment n) := Finset.univ.filter fun y => leAssign y x ∧ f y = true
      have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, leAssign_refl x, hfx⟩
      obtain ⟨y, hyS, hyMin⟩ := Finset.exists_min_image S hammingWeight ⟨x, hxS⟩
      have hyProp := (Finset.mem_filter.mp hyS).2
      let T : Finset (Fin n) := Finset.univ.filter fun i => y i = true
      have hcert : IsCertificate f x T := by
        intro z hz
        have hyz : leAssign y z := by
          intro i hyi
          have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi⟩
          rw [hz i hiT]
          exact hyProp.1 i hyi
        exact (hf y z hyz hyProp.2).trans hfx.symm
      have hsensT : ∀ i ∈ T, f (flipBit y i) ≠ f y := by
        intro i hi
        have hyt : y i = true := (Finset.mem_filter.mp hi).2
        have hlt := flipBit_ltAssign_of_true hyt
        have hfy' : f (flipBit y i) = false := by
          by_contra hfn
          have hft : f (flipBit y i) = true := Bool.eq_true_of_not_eq_false hfn
          have hmem : flipBit y i ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, leAssign_trans hlt.1 hyProp.1, hft⟩
          have hhw1 := hyMin _ hmem
          have hhw2 := hammingWeight_lt_of_ltAssign hlt
          omega
        rw [hfy', hyProp.2]; decide
      exact (certAt_le_of_isCertificate hcert).trans
        ((card_le_sensAt hsensT).trans (sensAt_le_sens f y))
  have h1 := sens_le_bs f
  have h2 := bs_le_cert f
  exact ⟨by omega, by omega⟩

/-- **Lin–Zhang '17 Fact 7 (Monotone or Anti-Monotone):**
If `f` is monotone or anti-monotone, then `s(f) = bs(f) = C(f)`. -/
theorem lz17_fact7_sens_eq_bs_eq_cert_of_alt_le_one {f : Assignment n → Bool}
    (h : altNum f ≤ 1) : sens f = bs f ∧ bs f = cert f := by
  rcases monotone_or_anti_of_altNum_le_one h with hm | ha
  · exact lz17_fact7_monotone_sens_eq_bs_eq_cert hm
  · have hm : IsMonotone (negFn1 f) := (isAntiMonotone_iff_isMonotone_negFn1 f).mp ha
    have h7 := lz17_fact7_monotone_sens_eq_bs_eq_cert hm
    have hcert_neg : cert (negFn1 f) = cert f := by
      unfold cert; congr 1; funext x; exact certAt_negFn1 f x
    simpa [sens_negFn1, bs_negFn1, hcert_neg] using h7

/-- Single-bit flip helper: `anfCoeff (fun x => f (flipBit x i)) T` equals `anfCoeff f T` if
`T i = true`, and `anfCoeff f T + anfCoeff f (flipBit T i)` if `T i = false`. -/
private theorem anfCoeff_flipCoord (f : Assignment n → Bool) (i : Fin n) (T : Assignment n) :
    anfCoeff (fun x => f (flipBit x i)) T =
      if T i then anfCoeff f T else anfCoeff f T + anfCoeff f (flipBit T i) := by
  by_cases hTi : T i = true
  · simp only [hTi, ↓reduceIte]
    dsimp only [anfCoeff]
    refine Finset.sum_bij (fun x _ => flipBit x i) (fun _ _ => Finset.mem_univ _)
      (fun x₁ _ x₂ _ h => by have := congrArg (fun z => flipBit z i) h; simpa using this)
      (fun y _ => ⟨flipBit y i, Finset.mem_univ _, by simp⟩) (fun x _ => ?_)
    have hiff : bitSubset x T = true ↔ bitSubset (flipBit x i) T = true := by
      rw [bitSubset_eq_true, bitSubset_eq_true]
      constructor
      · intro h j hj
        by_cases hji : j = i
        · subst hji; exact hTi
        · simp [flipBit, hji] at hj; exact h j hj
      · intro h j hj
        by_cases hji : j = i
        · subst hji; exact hTi
        · apply h j; simp [flipBit, hji, hj]
    by_cases hbx : bitSubset x T = true
    · have hbx' := hiff.mp hbx; simp [hbx, hbx']
    · have hbx' : bitSubset (flipBit x i) T = false := by
        by_contra hc; exact hbx (hiff.mpr (Bool.eq_true_of_not_eq_false hc))
      simp [hbx, hbx']
  · have hTf : T i = false := Bool.eq_false_iff.mpr hTi
    simp only [hTf, Bool.false_eq_true, ↓reduceIte]
    let T' := flipBit T i
    have hT'i : T' i = true := by simp [T', flipBit, hTf]
    have hsum_split : anfCoeff f T + anfCoeff f T' =
        ∑ y : Assignment n,
          ((if bitSubset y T then (if f y then (1 : ZMod 2) else 0) else 0) +
           (if bitSubset y T' then (if f y then (1 : ZMod 2) else 0) else 0)) := by
      dsimp only [anfCoeff]; rw [Finset.sum_add_distrib]
    have hterm : ∀ y : Assignment n,
        ((if bitSubset y T then (if f y then (1 : ZMod 2) else 0) else 0) +
         (if bitSubset y T' then (if f y then (1 : ZMod 2) else 0) else 0)) =
        if bitSubset y T' = true ∧ y i = true then (if f y then (1 : ZMod 2) else 0) else 0 := by
      intro y
      by_cases hyi : y i = true
      · have hnot : bitSubset y T = false := by
          by_contra hc
          have ht := (bitSubset_eq_true y T).mp (Bool.eq_true_of_not_eq_false hc) i hyi
          rw [hTf] at ht; exact Bool.noConfusion ht
        by_cases hsub : bitSubset y T' = true <;> simp [hyi, hnot, hsub]
      · have hyf : y i = false := Bool.eq_false_iff.mpr hyi
        have hiff : bitSubset y T = true ↔ bitSubset y T' = true := by
          rw [bitSubset_eq_true, bitSubset_eq_true]
          constructor
          · intro h j hj
            by_cases hji : j = i
            · subst hji; exact hT'i
            · simp [T', flipBit, hji, h j hj]
          · intro h j hj
            by_cases hji : j = i
            · subst hji; rw [hyf] at hj; exact Bool.noConfusion hj
            · have := h j hj; simpa [T', flipBit, hji] using this
        by_cases hsub : bitSubset y T = true
        · have hsub' := hiff.mp hsub
          simp only [hsub, ↓reduceIte, hsub', hyf, Bool.false_eq_true, and_false]
          cases f y
          · simp
          · exact (by decide : (1 : ZMod 2) + 1 = 0)
        · have hsub' : bitSubset y T' = false := by
            by_contra hc; exact hsub (hiff.mpr (Bool.eq_true_of_not_eq_false hc))
          simp [hsub, hsub', hyf]
    rw [hsum_split, Finset.sum_congr rfl fun y _ => hterm y]
    symm
    dsimp only [anfCoeff]
    refine Finset.sum_bij (fun x _ => flipBit x i) (fun _ _ => Finset.mem_univ _)
      (fun x₁ _ x₂ _ h => by have := congrArg (fun z => flipBit z i) h; simpa using this)
      (fun y _ => ⟨flipBit y i, Finset.mem_univ _, by simp⟩) (fun x _ => ?_)
    have hiff : (bitSubset x T' = true ∧ x i = true) ↔ bitSubset (flipBit x i) T = true := by
      constructor
      · rintro ⟨hx', hxi⟩
        rw [bitSubset_eq_true]
        intro j hj
        by_cases hji : j = i
        · subst hji; simp [flipBit, hxi] at hj
        · have hxj : x j = true := by simpa [flipBit, hji] using hj
          have hT'j := (bitSubset_eq_true _ _).mp hx' j hxj
          simpa [T', flipBit, hji] using hT'j
      · intro hx
        have hxi_f : (flipBit x i) i = false := by
          by_contra hc
          have := (bitSubset_eq_true _ T).mp hx i (Bool.eq_true_of_not_eq_false hc)
          rw [hTf] at this; exact Bool.noConfusion this
        have hxi : x i = true := by
          cases hxi' : x i
          · simp [flipBit, hxi'] at hxi_f
          · rfl
        refine ⟨(bitSubset_eq_true _ _).mpr fun j hj => ?_, hxi⟩
        by_cases hji : j = i
        · subst hji; exact hT'i
        · have hfj : flipBit x i j = true := by simp [flipBit, hji, hj]
          have hTj := (bitSubset_eq_true _ T).mp hx j hfj
          simp [T', flipBit, hji, hTj]
    by_cases hpair : bitSubset x T' = true ∧ x i = true
    · have hx := hiff.mp hpair
      simp only [hpair.1, hpair.2, and_self, hx, ↓reduceIte, flipBit_flipBit]
    · have hx : bitSubset (flipBit x i) T = false := by
        by_contra hc; exact hpair (hiff.mpr (Bool.eq_true_of_not_eq_false hc))
      simp only [hpair, hx, Bool.false_eq_true, ↓reduceIte]

/-- Flipping one coordinate never increases `f2Deg`. -/
theorem f2Deg_flipCoord_le (f : Assignment n → Bool) (i : Fin n) :
    f2Deg (fun x => f (flipBit x i)) ≤ f2Deg f := by
  refine Finset.sup_le fun T hT => ?_
  have hnz : anfCoeff (fun x => f (flipBit x i)) T ≠ 0 := (Finset.mem_filter.mp hT).2
  rw [anfCoeff_flipCoord] at hnz
  by_cases hTi : T i = true
  · simp only [hTi, ↓reduceIte] at hnz
    exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
  · have hTf : T i = false := Bool.eq_false_iff.mpr hTi
    simp only [hTf, Bool.false_eq_true, ↓reduceIte] at hnz
    by_cases h1 : anfCoeff f T ≠ 0
    · exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · have h1z : anfCoeff f T = 0 := not_not.mp h1
      rw [h1z, zero_add] at hnz
      have hle : hammingWeight T ≤ hammingWeight (flipBit T i) := by
        have hlt := ltAssign_flipBit_of_false hTf
        exact (hammingWeight_lt_of_ltAssign hlt).le
      exact hle.trans (Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩))

private def prefixShift {n : ℕ} (x : Assignment n) :
    (k : ℕ) → k ≤ n → (Assignment n → Bool) → (Assignment n → Bool)
  | 0, _, g => g
  | k + 1, hk, g =>
      let g' := prefixShift x k (Nat.le_of_lt hk) g
      if x ⟨k, hk⟩ then fun w => g' (flipBit w ⟨k, hk⟩) else g'

/-- XOR-shifting the domain preserves `deg₂(f)` exactly. -/
theorem f2Deg_vecXor_shift (f : Assignment n → Bool) (x : Assignment n) :
    f2Deg (fun w => f (vecXor w x)) = f2Deg f := by
  have hdeg_prefix : ∀ (k : ℕ) (hk : k ≤ n) (g : Assignment n → Bool),
      f2Deg (prefixShift x k hk g) ≤ f2Deg g := by
    intro k
    induction k with
    | zero => intro _ g; exact le_rfl
    | succ k ih =>
        intro hk g
        dsimp only [prefixShift]
        by_cases hxk : x ⟨k, hk⟩ = true
        · simp only [hxk, ↓reduceIte]
          exact (f2Deg_flipCoord_le _ _).trans (ih (Nat.le_of_lt hk) g)
        · simp only [hxk, Bool.false_eq_true, ↓reduceIte]
          exact ih (Nat.le_of_lt hk) g
  have hval_prefix : ∀ (k : ℕ) (hk : k ≤ n) (g : Assignment n → Bool) (w : Assignment n),
      prefixShift x k hk g w = g (fun j => if j.val < k then xor (w j) (x j) else w j) := by
    intro k
    induction k with
    | zero => intro _ g w; simp [prefixShift]
    | succ k ih =>
        intro hk g w
        dsimp only [prefixShift]
        by_cases hxk : x ⟨k, hk⟩ = true
        · simp only [hxk, ↓reduceIte]
          rw [ih (Nat.le_of_lt hk) g (flipBit w ⟨k, hk⟩)]
          congr 1; funext j
          by_cases hjk : j.val < k
          · have hjne : j ≠ ⟨k, hk⟩ := fun h => by
              have hv := congrArg Fin.val h; simp at hv; omega
            have hj1 : j.val < k + 1 := by omega
            simp [hjk, hj1, flipBit, hjne]
          · by_cases hjeq : j = ⟨k, hk⟩
            · subst hjeq; simp [flipBit, hxk]
            · have hj1 : ¬ j.val < k + 1 := by
                intro hlt; apply hjeq; ext; simp; omega
              simp [hjk, hj1, flipBit, hjeq]
        · have hxf : x ⟨k, hk⟩ = false := Bool.eq_false_iff.mpr hxk
          simp only [hxf, Bool.false_eq_true, ↓reduceIte]
          rw [ih (Nat.le_of_lt hk) g w]
          congr 1; funext j
          by_cases hjk : j.val < k
          · have hj1 : j.val < k + 1 := by omega
            simp [hjk, hj1]
          · by_cases hjeq : j = ⟨k, hk⟩
            · subst hjeq; simp [hxf]
            · have hj1 : ¬ j.val < k + 1 := by
                intro hlt; apply hjeq; ext; simp; omega
              simp [hjk, hj1]
  have hle : ∀ g : Assignment n → Bool, f2Deg (fun w => g (vecXor w x)) ≤ f2Deg g := by
    intro g
    have heq : (fun w => g (vecXor w x)) = prefixShift x n (le_rfl) g := by
      funext w
      rw [hval_prefix n le_rfl g w]
      congr 1; funext j
      simp [vecXor, j.isLt]
    rw [heq]
    exact hdeg_prefix n le_rfl g
  apply Nat.le_antisymm (hle f)
  have hback : f = fun w => (fun u => f (vecXor u x)) (vecXor w x) := by
    funext w; simp [vecXor_assoc, vecXor_self, vecXor_zero_right]
  conv_lhs => rw [hback]
  exact hle (fun u => f (vecXor u x))

/-- Dualization `f(x̄)` preserves `deg₂(f)` exactly. -/
@[simp] theorem f2Deg_dualFn (f : Assignment n → Bool) : f2Deg (dualFn f) = f2Deg f := by
  have heq : dualFn f = fun w => f (vecXor w (allOnes n)) := by
    funext w; dsimp only [dualFn]
    congr 1; funext i; cases h : w i <;> simp [flipAll, vecXor, allOnes, h]
  rw [heq]
  exact f2Deg_vecXor_shift f (allOnes n)

/-- Negating the output `¬f` preserves `deg₂(f)` exactly. -/
@[simp] theorem f2Deg_negFn1 (f : Assignment n → Bool) : f2Deg (negFn1 f) = f2Deg f := by
  have hnz : ∀ (g : Assignment n → Bool) {T : Assignment n}, T ≠ vecZero n →
      anfCoeff (negFn1 g) T = anfCoeff g T := by
    intro g T hT
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, T i₀ = true := by
      by_contra hnone; push Not at hnone
      apply hT; funext i; exact Bool.eq_false_iff.mpr (hnone i)
    dsimp only [anfCoeff, negFn1]
    have hsum1 : ∑ x : Assignment n,
        (if bitSubset x T then (if !g x then (1 : ZMod 2) else 0) else 0) =
        ∑ x : Assignment n,
          ((if bitSubset x T then (1 : ZMod 2) else 0) -
           (if bitSubset x T then (if g x then (1 : ZMod 2) else 0) else 0)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : bitSubset x T = true
      · cases hgx : g x <;> simp [hx, hgx]
      · simp [hx]
    have hconst0 : ∑ x : Assignment n, (if bitSubset x T then (1 : ZMod 2) else 0) = 0 := by
      let S0 := Finset.univ.filter fun x : Assignment n => bitSubset x T = true ∧ x i₀ = false
      let S1 := Finset.univ.filter fun x : Assignment n => bitSubset x T = true ∧ x i₀ = true
      have hsplit : ∑ x : Assignment n, (if bitSubset x T then (1 : ZMod 2) else 0) =
          (S0.card : ZMod 2) + (S1.card : ZMod 2) := by
        have hs : ∑ x : Assignment n, (if bitSubset x T then (1 : ZMod 2) else 0) =
            (Finset.univ.filter fun x : Assignment n => bitSubset x T = true).card := by
          rw [← Finset.sum_filter]; simp
        rw [hs]
        have hdisj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun x h0 h1 => by
          have := (Finset.mem_filter.mp h0).2.2
          have := (Finset.mem_filter.mp h1).2.2
          simp_all
        have hunion : Finset.univ.filter (fun x : Assignment n => bitSubset x T = true) = S0 ∪ S1 := by
          ext x; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hx; by_cases hi : x i₀ = true
            · exact Or.inr ⟨hx, hi⟩
            · exact Or.inl ⟨hx, Bool.eq_false_iff.mpr hi⟩
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
      have hcard_eq : S0.card = S1.card := by
        refine Finset.card_bij (fun x _ => flipBit x i₀) ?_ ?_ ?_
        · intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (bitSubset_eq_true _ _).mpr fun j hj => ?_, ?_⟩
          · by_cases hji : j = i₀
            · subst hji; exact hi₀
            · simp [flipBit, hji] at hj; exact (bitSubset_eq_true _ _).mp hx'.1 j hj
          · simp [flipBit, hx'.2]
        · intro x₁ _ x₂ _ h; have := congrArg (fun z => flipBit z i₀) h; simpa using this
        · intro y hy
          have hy' := (Finset.mem_filter.mp hy).2
          refine ⟨flipBit y i₀, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (bitSubset_eq_true _ _).mpr fun j hj => ?_, ?_⟩, by simp⟩
          · by_cases hji : j = i₀
            · subst hji; exact hi₀
            · simp [flipBit, hji] at hj; exact (bitSubset_eq_true _ _).mp hy'.1 j hj
          · simp [flipBit, hy'.2]
      rw [hsplit, hcard_eq, ← two_mul]
      have h20 : (2 : ZMod 2) = 0 := by decide
      rw [h20, zero_mul]
    calc (∑ x : Assignment n,
            if bitSubset x T = true then if (!g x) = true then (1 : ZMod 2) else 0 else 0)
        = ∑ x : Assignment n,
            ((if bitSubset x T = true then (1 : ZMod 2) else 0) -
             (if bitSubset x T = true then if g x = true then (1 : ZMod 2) else 0 else 0)) := hsum1
      _ = (∑ x : Assignment n, if bitSubset x T = true then (1 : ZMod 2) else 0) -
          (∑ x : Assignment n, if bitSubset x T = true then if g x = true then (1 : ZMod 2) else 0 else 0) := by
            rw [Finset.sum_sub_distrib]
      _ = (0 : ZMod 2) - (∑ x : Assignment n,
            if bitSubset x T = true then if g x = true then (1 : ZMod 2) else 0 else 0) := by
            rw [hconst0]
      _ = ∑ x : Assignment n, if bitSubset x T = true then if g x = true then (1 : ZMod 2) else 0 else 0 :=
            (by decide : ∀ z : ZMod 2, (0 : ZMod 2) - z = z) _
  have hle : ∀ g : Assignment n → Bool, f2Deg (negFn1 g) ≤ f2Deg g := by
    intro g
    refine Finset.sup_le fun T hT => ?_
    by_cases hT0 : T = vecZero n
    · subst hT0; simp [hammingWeight, vecZero]
    · have hnz : anfCoeff g T ≠ 0 := by
        rw [← hnz g hT0]; exact (Finset.mem_filter.mp hT).2
      exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
  exact Nat.le_antisymm (hle f) (by simpa using hle (negFn1 f))

/-- Single-bit restriction `fixBit f i b` satisfies `deg₂(f|_{x_i = b}) ≤ deg₂(f)`. -/
theorem f2Deg_fixBit_le (f : Assignment n → Bool) (i : Fin n) (b : Bool) :
    f2Deg (fixBit f i b) ≤ f2Deg f := by
  have hanf : ∀ T : Assignment n,
      anfCoeff (fixBit f i b) T =
        if T i then 0
        else if b then anfCoeff f T + anfCoeff f (flipBit T i) else anfCoeff f T := by
    intro T
    by_cases hTi : T i = true
    · simp only [hTi, ↓reduceIte]
      let S0 := Finset.univ.filter fun x : Assignment n =>
        bitSubset x T = true ∧ fixBit f i b x = true ∧ x i = false
      let S1 := Finset.univ.filter fun x : Assignment n =>
        bitSubset x T = true ∧ fixBit f i b x = true ∧ x i = true
      have hsum : anfCoeff (fixBit f i b) T = (S0.card : ZMod 2) + (S1.card : ZMod 2) := by
        dsimp only [anfCoeff]
        have hs : ∑ x : Assignment n,
            (if bitSubset x T then (if fixBit f i b x then (1 : ZMod 2) else 0) else 0) =
            (Finset.univ.filter fun x : Assignment n =>
              bitSubset x T = true ∧ fixBit f i b x = true).card := by
          have hpt : ∀ x : Assignment n,
              (if bitSubset x T then (if fixBit f i b x then (1 : ZMod 2) else 0) else 0) =
              if bitSubset x T = true ∧ fixBit f i b x = true then 1 else 0 := by
            intro x
            by_cases h1 : bitSubset x T = true <;> by_cases h2 : fixBit f i b x = true <;> simp [h1, h2]
          rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_boole]
        rw [hs]
        have hdisj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun x h0 h1 => by
          have := (Finset.mem_filter.mp h0).2.2.2
          have := (Finset.mem_filter.mp h1).2.2.2
          simp_all
        have hunion : Finset.univ.filter (fun x : Assignment n =>
            bitSubset x T = true ∧ fixBit f i b x = true) = S0 ∪ S1 := by
          ext x; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases hi : x i = true
            · exact Or.inr ⟨h1, h2, hi⟩
            · exact Or.inl ⟨h1, h2, Bool.eq_false_iff.mpr hi⟩
          · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
        rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
      have hfix_flip : ∀ x : Assignment n, fixBit f i b (flipBit x i) = fixBit f i b x := by
        intro x; dsimp only [fixBit]; congr 1; funext j
        by_cases hji : j = i <;> simp [flipBit, hji]
      have hcard_eq : S0.card = S1.card := by
        refine Finset.card_bij (fun x _ => flipBit x i) ?_ ?_ ?_
        · intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (bitSubset_eq_true _ _).mpr fun j hj => ?_, ?_, ?_⟩
          · by_cases hji : j = i
            · subst hji; exact hTi
            · simp [flipBit, hji] at hj; exact (bitSubset_eq_true _ _).mp hx'.1 j hj
          · rw [hfix_flip]; exact hx'.2.1
          · simp [flipBit, hx'.2.2]
        · intro x₁ _ x₂ _ h; have := congrArg (fun z => flipBit z i) h; simpa using this
        · intro y hy
          have hy' := (Finset.mem_filter.mp hy).2
          refine ⟨flipBit y i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (bitSubset_eq_true _ _).mpr fun j hj => ?_, ?_, ?_⟩, by simp⟩
          · by_cases hji : j = i
            · subst hji; exact hTi
            · simp [flipBit, hji] at hj; exact (bitSubset_eq_true _ _).mp hy'.1 j hj
          · rw [hfix_flip]; exact hy'.2.1
          · simp [flipBit, hy'.2.2]
      rw [hsum, hcard_eq, ← two_mul]
      have h20 : (2 : ZMod 2) = 0 := by decide
      rw [h20, zero_mul]
    · have hTf : T i = false := Bool.eq_false_iff.mpr hTi
      simp only [hTf, Bool.false_eq_true, ↓reduceIte]
      cases b
      · dsimp only [anfCoeff]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : bitSubset x T = true
        · have hxi : x i = false := by
            by_contra hc
            have := (bitSubset_eq_true x T).mp hx i (Bool.eq_true_of_not_eq_false hc)
            rw [hTf] at this; exact Bool.noConfusion this
          have heq : (fun j => if j = i then false else x j) = x := by
            funext j; by_cases hji : j = i <;> simp [hji, hxi]
          have hf_eq : fixBit f i false x = f x := by dsimp only [fixBit]; rw [heq]
          simp [hx, hf_eq]
        · simp [hx]
      · have hsum_eq : anfCoeff (fixBit f i true) T =
            anfCoeff (fun z => f (flipBit z i)) T := by
          dsimp only [anfCoeff]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : bitSubset x T = true
          · have hxi : x i = false := by
              by_contra hc
              have := (bitSubset_eq_true x T).mp hx i (Bool.eq_true_of_not_eq_false hc)
              rw [hTf] at this; exact Bool.noConfusion this
            have heq : (fun j => if j = i then true else x j) = flipBit x i := by
              funext j; by_cases hji : j = i <;> simp [flipBit, hji, hxi]
            have hf_eq : fixBit f i true x = f (flipBit x i) := by dsimp only [fixBit]; rw [heq]
            simp [hx, hf_eq]
          · simp [hx]
        rw [hsum_eq, anfCoeff_flipCoord]
        simp [hTf]
  refine Finset.sup_le fun T hT => ?_
  have hnz : anfCoeff (fixBit f i b) T ≠ 0 := (Finset.mem_filter.mp hT).2
  rw [hanf T] at hnz
  by_cases hTi : T i = true
  · simp [hTi] at hnz
  · have hTf : T i = false := Bool.eq_false_iff.mpr hTi
    simp only [hTf, Bool.false_eq_true, ↓reduceIte] at hnz
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hnz
      exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
    · simp only [↓reduceIte] at hnz
      by_cases h1 : anfCoeff f T ≠ 0
      · exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · have h1z : anfCoeff f T = 0 := not_not.mp h1
        rw [h1z, zero_add] at hnz
        have hle : hammingWeight T ≤ hammingWeight (flipBit T i) :=
          (hammingWeight_lt_of_ltAssign (ltAssign_flipBit_of_false hTf)).le
        exact hle.trans (Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩))

/-- Subcube restrictions never increase `deg₂(f)`. -/
theorem f2Deg_restrictSubcube_le (f : Assignment n → Bool) (S : Finset (Fin n))
    (a : Assignment n) : f2Deg (restrictSubcube f S a) ≤ f2Deg f := by
  induction S using Finset.induction_on with
  | empty =>
      have heq : restrictSubcube f ∅ a = f := by funext x; simp [restrictSubcube]
      rw [heq]
  | @insert i S hi ih =>
      have heq : restrictSubcube f (insert i S) a = fixBit (restrictSubcube f S a) i (a i) := by
        funext x; dsimp only [restrictSubcube, fixBit]; congr 1; funext j
        by_cases hjS : j ∈ S <;> by_cases hji : j = i
        · subst hji; exact absurd hjS hi
        · simp [hjS, hji]
        · subst hji; simp [hjS]
        · simp [hjS, hji]
      rw [heq]
      exact (f2Deg_fixBit_le _ i (a i)).trans ih

/-- `restrictBelow` never increases `deg₂(f)`. -/
theorem f2Deg_restrictBelow_le (f : Assignment n → Bool) (u : Assignment n) :
    f2Deg (restrictBelow f u) ≤ f2Deg f := by
  rw [restrictBelow_eq_restrictSubcube]
  exact f2Deg_restrictSubcube_le f _ _

/-- `restrictAbove` never increases `deg₂(f)`. -/
theorem f2Deg_restrictAbove_le (f : Assignment n → Bool) (d : Assignment n) :
    f2Deg (restrictAbove f d) ≤ f2Deg f := by
  rw [restrictAbove_eq_restrictSubcube]
  exact f2Deg_restrictSubcube_le f _ _

/-- **Lin–Zhang '17 Fact 8 ([42]) (`lz17_fact8_monotone_sens_le_f2Deg`):**
If `f : Assignment n → Bool` is monotone, then `s(f) ≤ deg₂(f)`. -/
theorem lz17_fact8_monotone_sens_le_f2Deg {f : Assignment n → Bool} (hf : IsMonotone f) :
    sens f ≤ f2Deg f := by
  classical
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Assignment n))
    ⟨vecZero n, Finset.mem_univ _⟩ (sensAt f)
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => f (flipBit x i) ≠ f x
  have hScard : S.card = sens f := by unfold sens; rw [hx]; rfl
  rw [← hScard]
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · let g := restrictSubcube f Sᶜ x
    let U : Assignment n := fun i => decide (i ∈ S)
    have hUw : hammingWeight U = S.card := by
      dsimp only [hammingWeight, U]
      congr 1; ext i; simp
    have hcoeff : anfCoeff g U = 1 := by
      dsimp only [anfCoeff]
      cases hfx : f x
      · have hsens0 : ∀ i ∈ S, x i = false := by
          intro i hi
          by_contra hxi
          have hxt : x i = true := Bool.eq_true_of_not_eq_false hxi
          have hlt := flipBit_ltAssign_of_true hxt
          have hne := (Finset.mem_filter.mp hi).2
          have hf0 := hf (flipBit x i) x hlt.1
          cases hfb : f (flipBit x i)
          · exact absurd hfb (by simpa [hfx] using hne)
          · rw [hf0 hfb] at hfx; exact Bool.noConfusion hfx
        have hgy : ∀ y : Assignment n, bitSubset y U = true →
            g y = if y = vecZero n then false else true := by
          intro y hy
          by_cases hy0 : y = vecZero n
          · subst hy0
            have heq : (fun i => if i ∈ Sᶜ then x i else vecZero n i) = x := by
              funext i
              by_cases hiS : i ∈ S
              · simp [Finset.mem_compl, hiS, vecZero, hsens0 i hiS]
              · simp [Finset.mem_compl, hiS]
            dsimp only [g, restrictSubcube]; rw [heq, hfx]; simp
          · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, y i₀ = true := by
              by_contra hnone; push Not at hnone
              apply hy0; funext i; exact Bool.eq_false_iff.mpr (hnone i)
            have hi₀S : i₀ ∈ S := by
              have := (bitSubset_eq_true y U).mp hy i₀ hi₀
              simpa [U] using this
            have hle : leAssign (flipBit x i₀) (fun i => if i ∈ Sᶜ then x i else y i) := by
              intro i hi
              by_cases hiS : i ∈ S
              · have hiSc : i ∉ Sᶜ := by simp [hiS]
                by_cases hii₀ : i = i₀
                · subst hii₀; simp [hiSc, hi₀]
                · have hxi : x i = false := hsens0 i hiS
                  simp [flipBit, hii₀, hxi] at hi
              · have hiSc : i ∈ Sᶜ := by simp [hiS]
                have hii₀ : i ≠ i₀ := fun heq => hiS (heq ▸ hi₀S)
                simp [flipBit, hii₀] at hi
                simp [hiSc, hi]
            have hft : f (flipBit x i₀) = true := by
              have hne := (Finset.mem_filter.mp hi₀S).2
              cases hfv : f (flipBit x i₀)
              · exact absurd hfv (by simpa [hfx] using hne)
              · rfl
            have hgt : g y = true := hf _ _ hle hft
            simp [hy0, hgt]
        let A := Finset.univ.filter fun y : Assignment n => bitSubset y U = true
        have hsumA : ∑ y : Assignment n,
            (if bitSubset y U then (if g y then (1 : ZMod 2) else 0) else 0) =
            ((A.erase (vecZero n)).card : ZMod 2) := by
          have h1 : ∀ y : Assignment n,
              (if bitSubset y U then (if g y then (1 : ZMod 2) else 0) else 0) =
              if y ∈ A.erase (vecZero n) then 1 else 0 := by
            intro y
            by_cases hy : bitSubset y U = true
            · rw [hgy y hy]
              by_cases hy0 : y = vecZero n
              · subst hy0; simp [A]
              · have hm : y ∈ A.erase (vecZero n) :=
                  Finset.mem_erase.mpr ⟨hy0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
                simp [hy, hy0, hm]
            · have hm : y ∉ A.erase (vecZero n) := fun h =>
                hy (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2
              simp [hy, hm]
          rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_boole]
          congr 1; congr 1; ext y; simp
        have hAcard : A.card = 2 ^ S.card := by
          let e : A ≃ (S → Bool) :=
            { toFun := fun y i => y.1 i.1
              invFun := fun v => ⟨fun i => if hi : i ∈ S then v ⟨i, hi⟩ else false,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (bitSubset_eq_true _ _).mpr fun j hj => by
                  by_cases hjS : j ∈ S <;> simp [U, hjS] at hj ⊢⟩⟩
              left_inv := fun ⟨y, hy⟩ => by
                apply Subtype.ext; funext i; dsimp only
                by_cases hiS : i ∈ S
                · simp [hiS]
                · have hyb := (bitSubset_eq_true y U).mp (Finset.mem_filter.mp hy).2 i
                  cases hyi : y i
                  · simp [hiS, hyi]
                  · have := hyb hyi; simp [U, hiS] at this
              right_inv := fun v => by funext ⟨i, hi⟩; simp [hi] }
          rw [← Fintype.card_coe A, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_coe]
        have h0mem : vecZero n ∈ A :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (bitSubset_eq_true _ _).mpr fun i hi => by
            simp [vecZero] at hi⟩
        have hErase : (A.erase (vecZero n)).card = 2 ^ S.card - 1 := by
          rw [Finset.card_erase_of_mem h0mem, hAcard]
        rw [hsumA, hErase]
        have hodd : Odd (2 ^ S.card - 1) := by
          rcases Nat.exists_eq_succ_of_ne_zero hpos.ne' with ⟨m, hm⟩
          rw [hm, pow_succ']
          refine ⟨2 ^ m - 1, ?_⟩
          have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
          omega
        exact zmod2_natCast_eq_one_of_odd hodd
      · have hsens1 : ∀ i ∈ S, x i = true := by
          intro i hi
          by_contra hxi
          have hxf : x i = false := Bool.eq_false_iff.mpr hxi
          have hlt := ltAssign_flipBit_of_false hxf
          have hne := (Finset.mem_filter.mp hi).2
          have ht := hf x (flipBit x i) hlt.1 hfx
          exact hne (ht.trans hfx.symm)
        have hgy : ∀ y : Assignment n, bitSubset y U = true → g y = decide (y = U) := by
          intro y hy
          by_cases hyU : y = U
          · subst hyU
            have heq : (fun i => if i ∈ Sᶜ then x i else U i) = x := by
              funext i
              by_cases hiS : i ∈ S
              · simp [Finset.mem_compl, hiS, U, hsens1 i hiS]
              · simp [Finset.mem_compl, hiS]
            dsimp only [g, restrictSubcube]; rw [heq, hfx]; simp
          · obtain ⟨i₀, hi₀S, hy₀⟩ : ∃ i₀ ∈ S, y i₀ = false := by
              by_contra hnone; push Not at hnone
              apply hyU; funext i
              by_cases hiS : i ∈ S
              · simp [U, hiS, Bool.eq_true_of_not_eq_false (hnone i hiS)]
              · cases hyi : y i
                · simp [U, hiS]
                · have := (bitSubset_eq_true y U).mp hy i hyi; simp [U, hiS] at this
            have hle : leAssign (fun i => if i ∈ Sᶜ then x i else y i) (flipBit x i₀) := by
              intro i hi
              by_cases hiS : i ∈ S
              · have hiSc : i ∉ Sᶜ := by simp [hiS]
                simp only [hiSc, ↓reduceIte] at hi
                have hii₀ : i ≠ i₀ := fun heq => by subst heq; rw [hi] at hy₀; exact Bool.noConfusion hy₀
                simp [flipBit, hii₀, hsens1 i hiS]
              · have hiSc : i ∈ Sᶜ := by simp [hiS]
                have hii₀ : i ≠ i₀ := fun heq => hiS (heq ▸ hi₀S)
                simp only [hiSc, ↓reduceIte] at hi
                simp [flipBit, hii₀, hi]
            have hff : f (flipBit x i₀) = false := by
              have hne := (Finset.mem_filter.mp hi₀S).2
              cases hfv : f (flipBit x i₀)
              · rfl
              · exact absurd hfv (by simpa [hfx] using hne)
            have hgf : g y = false := by
              by_contra hc
              have hgt : g y = true := Bool.eq_true_of_not_eq_false hc
              have := hf _ _ hle hgt
              rw [hff] at this; exact Bool.noConfusion this
            simp [hyU, hgf]
        have hUsub : bitSubset U U = true := (bitSubset_eq_true U U).mpr fun _ h => h
        rw [Finset.sum_eq_single U]
        · simp [hUsub, hgy U hUsub]
        · intro y _ hyU
          by_cases hy : bitSubset y U = true
          · rw [hgy y hy]; simp [hyU]
          · simp [hy]
        · intro h; exact absurd (Finset.mem_univ U) h
    have hmem : U ∈ anfSupport g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcoeff]; decide⟩
    exact hUw ▸ (Finset.le_sup hmem).trans (f2Deg_restrictSubcube_le f Sᶜ x)

/-- **Lin–Zhang '17 Fact 8 (`lz17_fact8_sens_le_f2Deg_of_alt_le_one`):**
If `alt(f) ≤ 1` (monotone or anti-monotone), then `s(f) ≤ deg₂(f)`. -/
theorem lz17_fact8_sens_le_f2Deg_of_alt_le_one {f : Assignment n → Bool} (h : altNum f ≤ 1) :
    sens f ≤ f2Deg f := by
  rcases monotone_or_anti_of_altNum_le_one h with hm | ha
  · exact lz17_fact8_monotone_sens_le_f2Deg hm
  · have hm : IsMonotone (negFn1 f) := (isAntiMonotone_iff_isMonotone_negFn1 f).mp ha
    simpa [sens_negFn1, f2Deg_negFn1] using lz17_fact8_monotone_sens_le_f2Deg hm

/-- Helper: `f2Deg f = 0` implies `f` is constant. -/
private theorem eq_const_of_f2Deg_eq_zero {f : Assignment n → Bool} (h0 : f2Deg f = 0) :
    ∀ x : Assignment n, f x = f (vecZero n) := by
  have hsupp : ∀ S : Assignment n, S ≠ vecZero n → anfCoeff f S = 0 := by
    intro S hS
    by_contra hnz
    have hmem : S ∈ anfSupport f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
    have hle := (Finset.le_sup (f := hammingWeight) hmem).trans h0.le
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, S i₀ = true := by
      by_contra hnone; push Not at hnone
      apply hS; funext i; exact Bool.eq_false_iff.mpr (hnone i)
    have hpos : 0 < hammingWeight S := Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    omega
  have hval : ∀ x : Assignment n, (if f x then (1 : ZMod 2) else 0) = anfCoeff f (vecZero n) := by
    intro x
    rw [anf_inversion f x, Finset.sum_eq_single (vecZero n)]
    · have hsub : bitSubset (vecZero n) x = true :=
        (bitSubset_eq_true _ _).mpr fun i hi => by simp [vecZero] at hi
      simp [hsub]
    · intro S _ hS0
      simp [hsupp S hS0]
    · intro h; exact absurd (Finset.mem_univ _) h
  intro x
  have hx := hval x
  have h0v := hval (vecZero n)
  rw [← h0v] at hx
  cases hfx : f x <;> cases hf0 : f (vecZero n) <;> simp_all

/-- Certificate degree-drop lemma: if `IsCertificate f x S` and `1 ≤ deg₂(f)`, then for every
`v : Assignment n`, `deg₂(f|_{S = v|_S}) ≤ deg₂(f) - 1`. -/
private theorem f2Deg_restrictSubcube_of_isCertificate_le {f : Assignment n → Bool}
    {x : Assignment n} {S : Finset (Fin n)} (hcert : IsCertificate f x S)
    (hdeg : 1 ≤ f2Deg f) (v : Assignment n) :
    f2Deg (restrictSubcube f S v) ≤ f2Deg f - 1 := by
  let h : Assignment n → Bool := fun w => xor (f (vecXor w x)) (f x)
  have hdeg_h : f2Deg h ≤ f2Deg f := by
    have h1 : f2Deg (fun w => f (vecXor w x)) = f2Deg f := f2Deg_vecXor_shift f x
    cases hfx : f x
    · have heq : h = fun w => f (vecXor w x) := by funext w; simp [h, hfx]
      rw [heq, h1]
    · have heq : h = negFn1 (fun w => f (vecXor w x)) := by funext w; simp [h, hfx, negFn1]
      rw [heq, f2Deg_negFn1, h1]
  have hvanish : ∀ w : Assignment n, (∀ i ∈ S, w i = false) → h w = false := by
    intro w hw
    have hag : ∀ i ∈ S, vecXor w x i = x i := fun i hi => by simp [vecXor, hw i hi]
    dsimp only [h]
    rw [hcert (vecXor w x) hag]
    simp
  have hcoeff_h0 : ∀ T : Assignment n, (∀ i ∈ S, T i = false) → anfCoeff h T = 0 := by
    intro T hT
    dsimp only [anfCoeff]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : bitSubset y T = true
    · have hyS : ∀ i ∈ S, y i = false := fun i hi => by
        by_contra hyn
        have := (bitSubset_eq_true y T).mp hy i (Bool.eq_true_of_not_eq_false hyn)
        rw [hT i hi] at this; exact Bool.noConfusion this
      simp [hy, hvanish y hyS]
    · simp [hy]
  let v' := vecXor v x
  let g₀ := restrictSubcube h S v'
  have hrel : restrictSubcube f S v =
      fun z => xor (g₀ (vecXor z x)) (f x) := by
    funext z
    dsimp only [restrictSubcube, g₀, h, v']
    have heq : (fun i => if i ∈ S then v i else z i) =
        vecXor (fun i => if i ∈ S then vecXor v x i else vecXor z x i) x := by
      funext i
      by_cases hi : i ∈ S <;> cases hxi : x i <;> cases hvi : v i <;> cases hzi : z i <;>
        simp [hi, vecXor, hxi, hvi, hzi]
    rw [heq]
    cases f (vecXor (fun i => if i ∈ S then vecXor v x i else vecXor z x i) x) <;>
      cases f x <;> decide
  have hg₀_deg : f2Deg g₀ ≤ f2Deg f - 1 := by
    refine Finset.sup_le fun T hT => ?_
    have hnz : anfCoeff g₀ T ≠ 0 := (Finset.mem_filter.mp hT).2
    by_cases hTS : ∃ i ∈ S, T i = true
    · exfalso; apply hnz
      obtain ⟨i₀, hi₀S, hi₀T⟩ := hTS
      dsimp only [anfCoeff]
      let A0 := Finset.univ.filter fun y : Assignment n =>
        bitSubset y T = true ∧ g₀ y = true ∧ y i₀ = false
      let A1 := Finset.univ.filter fun y : Assignment n =>
        bitSubset y T = true ∧ g₀ y = true ∧ y i₀ = true
      have hs : ∑ y : Assignment n,
          (if bitSubset y T then (if g₀ y then (1 : ZMod 2) else 0) else 0) =
          (A0.card : ZMod 2) + (A1.card : ZMod 2) := by
        have h1 : ∑ y : Assignment n,
            (if bitSubset y T then (if g₀ y then (1 : ZMod 2) else 0) else 0) =
            (Finset.univ.filter fun y : Assignment n =>
              bitSubset y T = true ∧ g₀ y = true).card := by
          have hpt : ∀ y : Assignment n,
              (if bitSubset y T then (if g₀ y then (1 : ZMod 2) else 0) else 0) =
              if bitSubset y T = true ∧ g₀ y = true then 1 else 0 := by
            intro y
            by_cases h1 : bitSubset y T = true <;> by_cases h2 : g₀ y = true <;> simp [h1, h2]
          rw [Finset.sum_congr rfl fun y _ => hpt y, Finset.sum_boole]
        rw [h1]
        have hdisj : Disjoint A0 A1 := Finset.disjoint_left.mpr fun y h0 h1 => by
          have := (Finset.mem_filter.mp h0).2.2.2
          have := (Finset.mem_filter.mp h1).2.2.2
          simp_all
        have hunion : Finset.univ.filter (fun y : Assignment n =>
            bitSubset y T = true ∧ g₀ y = true) = A0 ∪ A1 := by
          ext y; simp only [A0, A1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases hi : y i₀ = true
            · exact Or.inr ⟨h1, h2, hi⟩
            · exact Or.inl ⟨h1, h2, Bool.eq_false_iff.mpr hi⟩
          · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
        rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
      have hg₀_flip : ∀ y : Assignment n, g₀ (flipBit y i₀) = g₀ y := by
        intro y; dsimp only [g₀, restrictSubcube]; congr 1; funext j
        by_cases hjS : j ∈ S
        · simp [hjS]
        · have hjne : j ≠ i₀ := fun heq => hjS (heq ▸ hi₀S)
          simp [hjS, flipBit, hjne]
      have hcard_eq : A0.card = A1.card := by
        refine Finset.card_bij (fun y _ => flipBit y i₀) ?_ ?_ ?_
        · intro y hy
          have hy' := (Finset.mem_filter.mp hy).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (bitSubset_eq_true _ _).mpr fun j hj => ?_, ?_, ?_⟩
          · by_cases hj0 : j = i₀
            · subst hj0; exact hi₀T
            · simp [flipBit, hj0] at hj; exact (bitSubset_eq_true _ _).mp hy'.1 j hj
          · rw [hg₀_flip]; exact hy'.2.1
          · simp [flipBit, hy'.2.2]
        · intro y₁ _ y₂ _ heq; have := congrArg (fun z => flipBit z i₀) heq; simpa using this
        · intro y hy
          have hy' := (Finset.mem_filter.mp hy).2
          refine ⟨flipBit y i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (bitSubset_eq_true _ _).mpr fun j hj => ?_, ?_, ?_⟩, by simp⟩
          · by_cases hj0 : j = i₀
            · subst hj0; exact hi₀T
            · simp [flipBit, hj0] at hj; exact (bitSubset_eq_true _ _).mp hy'.1 j hj
          · rw [hg₀_flip]; exact hy'.2.1
          · simp [flipBit, hy'.2.2]
      rw [hs, hcard_eq, ← two_mul]
      have h20 : (2 : ZMod 2) = 0 := by decide
      rw [h20, zero_mul]
    · push Not at hTS
      have hTf : ∀ i ∈ S, T i = false := fun i hi => Bool.eq_false_iff.mpr (hTS i hi)
      have hexp : anfCoeff g₀ T =
          ∑ U : Assignment n, anfCoeff h U *
            ∑ y : Assignment n,
              if bitSubset y T = true ∧ bitSubset U (fun i => if i ∈ S then v' i else y i) = true
              then (1 : ZMod 2) else 0 := by
        have hpoint : ∀ y : Assignment n,
            (if bitSubset y T then (if g₀ y then (1 : ZMod 2) else 0) else 0) =
            ∑ U : Assignment n, anfCoeff h U *
              (if bitSubset y T = true ∧
                bitSubset U (fun i => if i ∈ S then v' i else y i) = true then 1 else 0) := by
          intro y
          by_cases hy : bitSubset y T = true
          · have hgy : g₀ y = h (fun i => if i ∈ S then v' i else y i) := rfl
            simp only [hy, ↓reduceIte]
            rw [hgy, anf_inversion h]
            refine Finset.sum_congr rfl fun U _ => ?_
            simp [hy]
          · simp [hy]
        calc anfCoeff g₀ T
            = ∑ y : Assignment n, (if bitSubset y T then (if g₀ y then (1 : ZMod 2) else 0) else 0) := rfl
          _ = ∑ y : Assignment n, ∑ U : Assignment n, anfCoeff h U *
                (if bitSubset y T = true ∧
                  bitSubset U (fun i => if i ∈ S then v' i else y i) = true then 1 else 0) :=
                Finset.sum_congr rfl fun y _ => hpoint y
          _ = ∑ U : Assignment n, ∑ y : Assignment n, anfCoeff h U *
                (if bitSubset y T = true ∧
                  bitSubset U (fun i => if i ∈ S then v' i else y i) = true then 1 else 0) :=
                Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun U _ => by rw [Finset.mul_sum]
      rw [hexp] at hnz
      have hexU : ∃ U : Assignment n, anfCoeff h U ≠ 0 ∧
          (∑ y : Assignment n,
            if bitSubset y T = true ∧
              bitSubset U (fun i => if i ∈ S then v' i else y i) = true
            then (1 : ZMod 2) else 0) ≠ 0 := by
        by_contra hnone; push Not at hnone
        apply hnz
        refine Finset.sum_eq_zero fun U _ => ?_
        by_cases hU : anfCoeff h U = 0
        · rw [hU, zero_mul]
        · rw [hnone U hU, mul_zero]
      obtain ⟨U, hUnz, hUsum⟩ := hexU
      let Uout : Assignment n := fun i => if i ∈ S then false else U i
      have hUout_eq : Uout = T := by
        by_contra hne
        apply hUsum
        have hsplit : ∀ y : Assignment n,
            (bitSubset y T = true ∧
              bitSubset U (fun i => if i ∈ S then v' i else y i) = true) ↔
            ((∀ i ∈ S, U i = true → v' i = true) ∧
              bitSubset y T = true ∧ bitSubset Uout y = true) := by
          intro y
          rw [bitSubset_eq_true, bitSubset_eq_true, bitSubset_eq_true]
          constructor
          · rintro ⟨hyT, hUy⟩
            refine ⟨fun i hiS hUi => ?_, hyT, fun i hi => ?_⟩
            · simpa [hiS] using hUy i hUi
            · by_cases hiS : i ∈ S
              · simp [Uout, hiS] at hi
              · have hUi : U i = true := by simpa [Uout, hiS] using hi
                simpa [hiS] using hUy i hUi
          · rintro ⟨hUv, hyT, hUoy⟩
            refine ⟨hyT, fun i hUi => ?_⟩
            by_cases hiS : i ∈ S
            · simp [hiS, hUv i hiS hUi]
            · simp [hiS]; exact hUoy i (by simp [Uout, hiS, hUi])
        by_cases hUv : ∀ i ∈ S, U i = true → v' i = true
        · by_cases hUoT : bitSubset Uout T = true
          · obtain ⟨j₀, hj₀T, hj₀Uo⟩ : ∃ j₀ : Fin n, T j₀ = true ∧ Uout j₀ = false := by
              by_contra hnone; push Not at hnone
              apply hne; funext i
              cases hTi : T i <;> cases hUi : Uout i
              · rfl
              · have := (bitSubset_eq_true Uout T).mp hUoT i hUi
                rw [hTi] at this; exact Bool.noConfusion this
              · exact False.elim (hnone i hTi hUi)
              · rfl
            let A0 := Finset.univ.filter fun y : Assignment n =>
              bitSubset y T = true ∧ bitSubset Uout y = true ∧ y j₀ = false
            let A1 := Finset.univ.filter fun y : Assignment n =>
              bitSubset y T = true ∧ bitSubset Uout y = true ∧ y j₀ = true
            have hsum_A : (∑ y : Assignment n,
                if bitSubset y T = true ∧
                  bitSubset U (fun i => if i ∈ S then v' i else y i) = true
                then (1 : ZMod 2) else 0) = (A0.card : ZMod 2) + (A1.card : ZMod 2) := by
              have h1 : (∑ y : Assignment n,
                  if bitSubset y T = true ∧
                    bitSubset U (fun i => if i ∈ S then v' i else y i) = true
                  then (1 : ZMod 2) else 0) =
                  (Finset.univ.filter fun y : Assignment n =>
                    bitSubset y T = true ∧ bitSubset Uout y = true).card := by
                have hpoint : ∀ y : Assignment n,
                    (if bitSubset y T = true ∧
                      bitSubset U (fun i => if i ∈ S then v' i else y i) = true
                    then (1 : ZMod 2) else 0) =
                    if bitSubset y T = true ∧ bitSubset Uout y = true then 1 else 0 := by
                  intro y
                  by_cases hcond : bitSubset y T = true ∧ bitSubset Uout y = true
                  · have hc' : bitSubset y T = true ∧
                        bitSubset U (fun i => if i ∈ S then v' i else y i) = true :=
                      (hsplit y).mpr ⟨hUv, hcond⟩
                    simp only [hcond, hc', ↓reduceIte]
                  · have hc' : ¬ (bitSubset y T = true ∧
                        bitSubset U (fun i => if i ∈ S then v' i else y i) = true) :=
                      fun hh => hcond ((hsplit y).mp hh).2
                    simp only [hcond, hc', ↓reduceIte]
                rw [Finset.sum_congr rfl fun y _ => hpoint y, Finset.sum_boole]
              rw [h1]
              have hdisj : Disjoint A0 A1 := Finset.disjoint_left.mpr fun y h0 h1 => by
                have := (Finset.mem_filter.mp h0).2.2.2
                have := (Finset.mem_filter.mp h1).2.2.2
                simp_all
              have hunion : Finset.univ.filter (fun y : Assignment n =>
                  bitSubset y T = true ∧ bitSubset Uout y = true) = A0 ∪ A1 := by
                ext y; simp only [A0, A1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                  true_and]
                constructor
                · rintro ⟨h1, h2⟩
                  by_cases hi : y j₀ = true
                  · exact Or.inr ⟨h1, h2, hi⟩
                  · exact Or.inl ⟨h1, h2, Bool.eq_false_iff.mpr hi⟩
                · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
              rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
            have hcard_eq : A0.card = A1.card := by
              refine Finset.card_bij (fun y _ => flipBit y j₀) ?_ ?_ ?_
              · intro y hy
                have hy' := (Finset.mem_filter.mp hy).2
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (bitSubset_eq_true _ _).mpr fun j hj => ?_,
                  (bitSubset_eq_true _ _).mpr fun j hj => ?_, ?_⟩
                · by_cases hjj : j = j₀
                  · subst hjj; exact hj₀T
                  · simp [flipBit, hjj] at hj; exact (bitSubset_eq_true _ _).mp hy'.1 j hj
                · have hne_j : j ≠ j₀ := fun heq => by
                    subst heq; rw [hj] at hj₀Uo; exact Bool.noConfusion hj₀Uo
                  simp [flipBit, hne_j]; exact (bitSubset_eq_true _ _).mp hy'.2.1 j hj
                · simp [flipBit, hy'.2.2]
              · intro y₁ _ y₂ _ heq; have := congrArg (fun z => flipBit z j₀) heq; simpa using this
              · intro y hy
                have hy' := (Finset.mem_filter.mp hy).2
                refine ⟨flipBit y j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (bitSubset_eq_true _ _).mpr fun j hj => ?_,
                  (bitSubset_eq_true _ _).mpr fun j hj => ?_, ?_⟩, by simp⟩
                · by_cases hjj : j = j₀
                  · subst hjj; exact hj₀T
                  · simp [flipBit, hjj] at hj; exact (bitSubset_eq_true _ _).mp hy'.1 j hj
                · have hne_j : j ≠ j₀ := fun heq => by
                    subst heq; rw [hj] at hj₀Uo; exact Bool.noConfusion hj₀Uo
                  simp [flipBit, hne_j]; exact (bitSubset_eq_true _ _).mp hy'.2.1 j hj
                · simp [flipBit, hy'.2.2]
            rw [hsum_A, hcard_eq, ← two_mul]
            have h20 : (2 : ZMod 2) = 0 := by decide
            rw [h20, zero_mul]
          · refine Finset.sum_eq_zero fun y _ => ?_
            have hno : ¬ (bitSubset y T = true ∧
                bitSubset U (fun i => if i ∈ S then v' i else y i) = true) := by
              intro hcond
              have h2 := ((hsplit y).mp hcond).2
              exact hUoT ((bitSubset_eq_true Uout T).mpr fun i hi =>
                (bitSubset_eq_true y T).mp h2.1 i ((bitSubset_eq_true Uout y).mp h2.2 i hi))
            simp only [hno, ↓reduceIte]
        · refine Finset.sum_eq_zero fun y _ => ?_
          have hno : ¬ (bitSubset y T = true ∧
              bitSubset U (fun i => if i ∈ S then v' i else y i) = true) :=
            fun hcond => hUv ((hsplit y).mp hcond).1
          simp only [hno, ↓reduceIte]
      have hUT_ne : U ≠ T := fun heq => hUnz (heq ▸ hcoeff_h0 T hTf)
      have hTU_lt : ltAssign T U := by
        refine ⟨fun i hiT => ?_, fun heq => hUT_ne heq.symm⟩
        have hiS : i ∉ S := fun hiS => by rw [hTf i hiS] at hiT; exact Bool.noConfusion hiT
        have hUi : Uout i = T i := congrFun hUout_eq i
        rw [hiT] at hUi
        dsimp only [Uout] at hUi
        simp only [hiS, ↓reduceIte] at hUi
        exact hUi
      have hlt_hw : hammingWeight T < hammingWeight U := hammingWeight_lt_of_ltAssign hTU_lt
      have hUle : hammingWeight U ≤ f2Deg h :=
        Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUnz⟩)
      have hle_deg := hlt_hw.trans_le (hUle.trans hdeg_h)
      omega
  rw [hrel]
  cases hfx : f x
  · have heq : (fun z => xor (g₀ (vecXor z x)) false) = fun z => g₀ (vecXor z x) := by
      funext z; simp
    rw [heq, f2Deg_vecXor_shift]
    exact hg₀_deg
  · have heq : (fun z => xor (g₀ (vecXor z x)) true) = negFn1 (fun z => g₀ (vecXor z x)) := by
      funext z; simp [negFn1]
    rw [heq, f2Deg_negFn1, f2Deg_vecXor_shift]
    exact hg₀_deg

/-- Sequential query tree querying every coordinate in `L` and passing the queried values
into continuation `cont`. -/
private def queryListDT {n : ℕ} :
    List (Fin n) → (Assignment n → QueryDT n Bool) → Assignment n → QueryDT n Bool
  | [], cont, acc => cont acc
  | i :: rest, cont, acc =>
      .branch i fun b => queryListDT rest cont (fun j => if j = i then b else acc j)

/-- Depth of `queryListDT L cont acc` is at most `L.length + sup_{v} dtDepth (cont v)`. -/
private theorem queryListDT_depth {n : ℕ} (L : List (Fin n)) (cont : Assignment n → QueryDT n Bool)
    (d : ℕ) (hd : ∀ v : Assignment n, dtDepth (cont v) ≤ d) :
    ∀ acc : Assignment n, dtDepth (queryListDT L cont acc) ≤ L.length + d := by
  induction L with
  | nil => intro acc; simpa [queryListDT] using hd acc
  | cons i rest ih =>
      intro acc
      dsimp only [queryListDT, dtDepth, List.length_cons]
      have hF := ih (fun j => if j = i then false else acc j)
      have hT := ih (fun j => if j = i then true else acc j)
      have hmax := max_le hF hT
      omega

/-- Evaluation of `queryListDT L cont acc` on `z` when `L` has no duplicates. -/
private theorem queryListDT_eval {n : ℕ} (L : List (Fin n)) (hnd : L.Nodup)
    (cont : Assignment n → QueryDT n Bool) (acc z : Assignment n) :
    (queryListDT L cont acc).eval z = (cont (fun j => if j ∈ L then z j else acc j)).eval z := by
  induction L generalizing acc with
  | nil => simp [queryListDT]
  | cons i rest ih =>
      have hnd' := List.nodup_cons.mp hnd
      dsimp only [queryListDT, PNP.QueryTFNP.QueryDT.eval]
      rw [ih hnd'.2]
      congr 2; funext j
      by_cases hjr : j ∈ rest
      · have hji : j ≠ i := fun heq => hnd'.1 (heq ▸ hjr)
        simp [List.mem_cons, hjr, hji]
      · by_cases hji : j = i
        · subst hji; simp [List.mem_cons, hjr]
        · simp [List.mem_cons, hjr, hji]

/-- **Lin–Zhang '17 Theorem 6 ([59]) (`lz17_theorem6_dtDepth_le_minCertClo_mul_f2Deg`):**
For every Boolean function `f : Assignment n → Bool`, `DT(f) ≤ C_min^{clo}(f) · deg₂(f)`. -/
theorem lz17_theorem6_dtDepth_le_minCertClo_mul_f2Deg (f : Assignment n → Bool) :
    HasDTDepth f (minCertClo f * f2Deg f) := by
  have hgen : ∀ (d : ℕ) {m : ℕ} (g : Assignment m → Bool),
      f2Deg g ≤ d → HasDTDepth g (minCertClo g * d) := by
    intro d
    induction d with
    | zero =>
        intro m g hdeg
        have hg0 : f2Deg g = 0 := Nat.eq_zero_of_le_zero hdeg
        have hconst := eq_const_of_f2Deg_eq_zero hg0
        refine ⟨.leaf (g (vecZero m)), by simp [dtDepth], fun z => ?_⟩
        exact (hconst z).symm
    | succ d ih =>
        intro m g hdeg
        rcases Nat.eq_zero_or_pos (f2Deg g) with hg0 | hgpos
        · obtain ⟨t, ht, hc⟩ := ih g (hg0 ▸ Nat.zero_le d)
          exact ⟨t, ht.trans (Nat.mul_le_mul_left (minCertClo g) (Nat.le_succ d)), hc⟩
        · obtain ⟨x, hx⟩ := exists_certAt_eq_minCert g
          obtain ⟨S, hScard, hcert⟩ := certAt_spec g x
          have hS_le_clo : S.card ≤ minCertClo g :=
            hScard.trans (hx.symm ▸ minCert_le_minCertClo g)
          have hsub : ∀ v : Assignment m, ∃ t : QueryDT m Bool,
              dtDepth t ≤ minCertClo g * d ∧ dtComputeFn t (restrictSubcube g S v) := by
            intro v
            have hdv : f2Deg (restrictSubcube g S v) ≤ d := by
              have := f2Deg_restrictSubcube_of_isCertificate_le hcert hgpos v
              omega
            obtain ⟨t, ht, hc⟩ := ih (restrictSubcube g S v) hdv
            have hclo : minCertClo (restrictSubcube g S v) ≤ minCertClo g :=
              minCertClo_restrictSubcube_le g S v
            exact ⟨t, ht.trans (Nat.mul_le_mul_right d hclo), hc⟩
          choose subT hsub_spec using hsub
          refine ⟨queryListDT S.toList subT (vecZero m), ?_, fun z => ?_⟩
          · have hlen : S.toList.length = S.card := S.length_toList
            have hd := queryListDT_depth S.toList subT (minCertClo g * d)
              (fun v => (hsub_spec v).1) (vecZero m)
            rw [hlen] at hd
            calc dtDepth (queryListDT S.toList subT (vecZero m))
                ≤ S.card + minCertClo g * d := hd
              _ ≤ minCertClo g + minCertClo g * d := Nat.add_le_add_right hS_le_clo _
              _ = minCertClo g * (d + 1) := by ring
          · rw [queryListDT_eval S.toList S.nodup_toList]
            let v := fun j => if j ∈ S.toList then z j else vecZero m j
            rw [(hsub_spec v).2 z]
            dsimp only [restrictSubcube]
            congr 1; funext j
            by_cases hj : j ∈ S
            · have hjl : j ∈ S.toList := S.mem_toList.mpr hj
              simp [v, hj, hjl]
            · simp [hj]
  exact hgen (f2Deg f) f le_rfl

/-- **Lin–Zhang '17 Lemma 12 (1 & 2, Combined Bound):**
For every `f : Assignment n → Bool`, `C(f, 0^n) ≤ alt(f) · min(s(f), deg₂(f))`. -/
theorem lz17_lemma12_cert_zero_le_altNum_mul_min (f : Assignment n → Bool) :
    certAt f (vecZero n) ≤ altNum f * min (sens f) (f2Deg f) := by
  have hgen : ∀ (a : ℕ) {m : ℕ} (g : Assignment m → Bool),
      altNum g ≤ a → certAt g (vecZero m) ≤ a * min (sens g) (f2Deg g) := by
    intro a
    induction a with
    | zero =>
        intro m g ha
        have h0 : altNum g = 0 := Nat.eq_zero_of_le_zero ha
        obtain ⟨b, hb⟩ := (altNum_eq_zero_iff g).mp h0
        have hcert0 : IsCertificate g (vecZero m) ∅ := fun y _ => (hb y).trans (hb _).symm
        simpa using certAt_le_of_isCertificate hcert0
    | succ a ih =>
        intro m g ha
        by_cases hconst : ∃ b : Bool, ∀ x : Assignment m, g x = b
        · obtain ⟨b, hb⟩ := hconst
          have hcert0 : IsCertificate g (vecZero m) ∅ := fun y _ => (hb y).trans (hb _).symm
          exact (certAt_le_of_isCertificate hcert0).trans (by simp)
        · have hne_ones : ∃ x : Assignment m, g x ≠ g (allOnes m) := by
            by_contra hnone; push Not at hnone
            exact hconst ⟨g (allOnes m), hnone⟩
          obtain ⟨x₀, hx₀⟩ := hne_ones
          obtain ⟨u, _, hu⟩ := exists_isMaxTerm_ge hx₀
          have hS0_sens : (zeroCoords u).card ≤ sens g :=
            (card_le_sensAt (zeroCoords_subset_sens_of_isMaxTerm hu)).trans (sensAt_le_sens g u)
          have hS0_deg : (zeroCoords u).card ≤ f2Deg g := by
            let g' := restrictAbove g u
            let S0u : Assignment m := fun i => decide (i ∈ zeroCoords u)
            have hS0_ne : (zeroCoords u).Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty] at hemp
              apply hu.1; funext i
              have : i ∉ zeroCoords u := by rw [hemp]; simp
              simp only [zeroCoords, Finset.mem_filter, Finset.mem_univ, true_and] at this
              exact Bool.eq_true_of_not_eq_false this
            have hUw : hammingWeight S0u = (zeroCoords u).card := by
              dsimp only [hammingWeight, S0u]; congr 1; ext i; simp
            let A := Finset.univ.filter fun y : Assignment m => bitSubset y S0u = true
            have hAcard : A.card = 2 ^ (zeroCoords u).card := by
              let e : A ≃ (zeroCoords u → Bool) :=
                { toFun := fun y i => y.1 i.1
                  invFun := fun v => ⟨fun i => if hi : i ∈ zeroCoords u then v ⟨i, hi⟩ else false,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (bitSubset_eq_true _ _).mpr fun j hj => by
                      by_cases hjS : j ∈ zeroCoords u <;> simp [S0u, hjS] at hj ⊢⟩⟩
                  left_inv := fun ⟨y, hy⟩ => by
                    apply Subtype.ext; funext i; dsimp only
                    by_cases hiS : i ∈ zeroCoords u
                    · simp [hiS]
                    · cases hyi : y i
                      · simp [hiS, hyi]
                      · have := (bitSubset_eq_true y S0u).mp (Finset.mem_filter.mp hy).2 i hyi
                        simp [S0u, hiS] at this
                  right_inv := fun v => by funext ⟨i, hi⟩; simp [hi] }
              rw [← Fintype.card_coe A, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
                Fintype.card_coe]
            have hgy : ∀ y ∈ A, g' y = if y = vecZero m then g u else g (allOnes m) := by
              intro y hy
              by_cases hy0 : y = vecZero m
              · subst hy0
                have heq : (fun i => vecZero m i || u i) = u := by funext i; simp [vecZero]
                dsimp only [g', restrictAbove]; rw [heq]; simp
              · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, y i₀ = true := by
                  by_contra hnone; push Not at hnone
                  apply hy0; funext i; exact Bool.eq_false_iff.mpr (hnone i)
                have hi₀S : i₀ ∈ zeroCoords u := by
                  have := (bitSubset_eq_true y S0u).mp (Finset.mem_filter.mp hy).2 i₀ hi₀
                  simpa [S0u] using this
                have hui₀ : u i₀ = false := (Finset.mem_filter.mp hi₀S).2
                have hlt : ltAssign u (fun i => y i || u i) := by
                  refine ⟨fun i hi => by simp [hi], fun heq => ?_⟩
                  have := congrFun heq i₀
                  simp [hi₀, hui₀] at this
                dsimp only [g', restrictAbove]
                rw [hu.2.2 _ hlt]
                simp [hy0]
            have hcoeff : anfCoeff g' S0u = 1 := by
              dsimp only [anfCoeff]
              have h0mem : vecZero m ∈ A :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (bitSubset_eq_true _ _).mpr fun i hi => by
                  simp [vecZero] at hi⟩
              cases hf1 : g (allOnes m)
              · have hgu : g u = true := by
                  cases hgu' : g u
                  · exact absurd (hgu'.trans hf1.symm) hu.2.1
                  · rfl
                rw [Finset.sum_eq_single (vecZero m)]
                · have hsub0 : bitSubset (vecZero m) S0u = true :=
                    (Finset.mem_filter.mp h0mem).2
                  rw [hgy (vecZero m) h0mem]
                  simp [hsub0, hgu]
                · intro y _ hy0
                  by_cases hy : y ∈ A
                  · rw [hgy y hy]; simp [hy0, hf1, (Finset.mem_filter.mp hy).2]
                  · have hyb : bitSubset y S0u = false := by
                      by_contra hc
                      exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hc⟩)
                    simp [hyb]
                · intro h; exact absurd (Finset.mem_univ _) h
              · have hgu : g u = false := by
                  cases hgu' : g u
                  · rfl
                  · exact absurd (hgu'.trans hf1.symm) hu.2.1
                have hsumA : ∑ y : Assignment m,
                    (if bitSubset y S0u then (if g' y then (1 : ZMod 2) else 0) else 0) =
                    ((A.erase (vecZero m)).card : ZMod 2) := by
                  have hpoint : ∀ y : Assignment m,
                      (if bitSubset y S0u then (if g' y then (1 : ZMod 2) else 0) else 0) =
                      if y ∈ A.erase (vecZero m) then 1 else 0 := by
                    intro y
                    by_cases hy : y ∈ A
                    · rw [hgy y hy]
                      by_cases hy0 : y = vecZero m
                      · subst hy0; simp [(Finset.mem_filter.mp hy).2, hgu]
                      · have hm : y ∈ A.erase (vecZero m) := Finset.mem_erase.mpr ⟨hy0, hy⟩
                        simp [hy0, hf1, (Finset.mem_filter.mp hy).2, hm]
                    · have hm : y ∉ A.erase (vecZero m) := fun h => hy (Finset.mem_erase.mp h).2
                      have hyb : bitSubset y S0u = false := by
                        by_contra hc
                        exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hc⟩)
                      simp [hyb, hm]
                  rw [Finset.sum_congr rfl fun y _ => hpoint y, Finset.sum_boole]
                  congr 1; congr 1; ext y; simp
                rw [hsumA, Finset.card_erase_of_mem h0mem, hAcard]
                have hpos : 0 < (zeroCoords u).card := Finset.card_pos.mpr hS0_ne
                have hodd : Odd (2 ^ (zeroCoords u).card - 1) := by
                  rcases Nat.exists_eq_succ_of_ne_zero hpos.ne' with ⟨k, hk⟩
                  rw [hk, pow_succ']
                  refine ⟨2 ^ k - 1, ?_⟩
                  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
                  omega
                exact zmod2_natCast_eq_one_of_odd hodd
            have hmem : S0u ∈ anfSupport g' :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcoeff]; decide⟩
            exact hUw ▸ (Finset.le_sup hmem).trans (f2Deg_restrictAbove_le g u)
          have hS0_min : (zeroCoords u).card ≤ min (sens g) (f2Deg g) :=
            le_min hS0_sens hS0_deg
          let g'' := restrictBelow g u
          have halt_lt : altNum (restrictBelow g u) ≤ a := by
            have h1 := altNum_restrictBelow_le_altNumAt g u
            have h2 := altNumAt_add_one_le_altNum_of_isMaxTerm hu
            omega
          have hih := ih g'' halt_lt
          have hsens_le : sens g'' ≤ sens g := sens_restrictBelow_le g u
          have hdeg_le : f2Deg g'' ≤ f2Deg g := f2Deg_restrictBelow_le g u
          have hmin_le : min (sens g'') (f2Deg g'') ≤ min (sens g) (f2Deg g) :=
            le_min ((min_le_left _ _).trans hsens_le) ((min_le_right _ _).trans hdeg_le)
          have hcert_split := certAt_zero_le_zeroCoords_add_restrictBelow g u
          calc certAt g (vecZero m)
              ≤ (zeroCoords u).card + certAt g'' (vecZero m) := hcert_split
            _ ≤ min (sens g) (f2Deg g) + a * min (sens g'') (f2Deg g'') :=
                Nat.add_le_add hS0_min hih
            _ ≤ min (sens g) (f2Deg g) + a * min (sens g) (f2Deg g) :=
                Nat.add_le_add_left (Nat.mul_le_mul_left a hmin_le) _
            _ = (a + 1) * min (sens g) (f2Deg g) := by ring
  exact hgen (altNum f) f le_rfl

/-- **Lin–Zhang '17 Lemma 12 (`lz17_lemma12_cert_endpoints_le_altNum_mul_sens` &
`lz17_lemma12_cert_endpoints_le_altNum_mul_f2Deg`):**
For every `f : Assignment n → Bool`, both `C(f, 0^n)` and `C(f, 1^n)` are at most
`alt(f) · s(f)` and `alt(f) · deg₂(f)`. -/
theorem lz17_lemma12_cert_endpoints_le_altNum_mul_sens (f : Assignment n → Bool) :
    max (certAt f (vecZero n)) (certAt f (allOnes n)) ≤ altNum f * sens f := by
  have h0 : certAt f (vecZero n) ≤ altNum f * sens f :=
    (lz17_lemma12_cert_zero_le_altNum_mul_min f).trans
      (Nat.mul_le_mul_left _ (min_le_left _ _))
  have h1 : certAt f (allOnes n) ≤ altNum f * sens f := by
    have hd := lz17_lemma12_cert_zero_le_altNum_mul_min (dualFn f)
    have heq : certAt (dualFn f) (vecZero n) = certAt f (allOnes n) := by
      simpa [flipAll_allOnes] using certAt_dualFn f (allOnes n)
    rw [heq, altNum_dualFn, sens_dualFn] at hd
    exact hd.trans (Nat.mul_le_mul_left _ (min_le_left _ _))
  exact max_le h0 h1

/-- **Lin–Zhang '17 Lemma 12 Part 2 (`lz17_lemma12_cert_endpoints_le_altNum_mul_f2Deg`):**
`max (C(f, 0^n), C(f, 1^n)) ≤ alt(f) · deg₂(f)`. -/
theorem lz17_lemma12_cert_endpoints_le_altNum_mul_f2Deg (f : Assignment n → Bool) :
    max (certAt f (vecZero n)) (certAt f (allOnes n)) ≤ altNum f * f2Deg f := by
  have h0 : certAt f (vecZero n) ≤ altNum f * f2Deg f :=
    (lz17_lemma12_cert_zero_le_altNum_mul_min f).trans
      (Nat.mul_le_mul_left _ (min_le_right _ _))
  have h1 : certAt f (allOnes n) ≤ altNum f * f2Deg f := by
    have hd := lz17_lemma12_cert_zero_le_altNum_mul_min (dualFn f)
    have heq : certAt (dualFn f) (vecZero n) = certAt f (allOnes n) := by
      simpa [flipAll_allOnes] using certAt_dualFn f (allOnes n)
    rw [heq, altNum_dualFn, f2Deg_dualFn] at hd
    exact hd.trans (Nat.mul_le_mul_left _ (min_le_right _ _))
  exact max_le h0 h1

end CoreFactsAndLemmas

end PNP.LZ17AlternatingDegreeAndSensCore


