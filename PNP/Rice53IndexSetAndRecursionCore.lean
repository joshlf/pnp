/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.Halting
import Mathlib.Computability.Reduce
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Gödel-Numbered Index Sets, Finite-Set Codes, and Recursion Core (Rice 1953)

This module establishes the foundational computability infrastructure for formalizing
H. G. Rice, *Classes of recursively enumerable sets and their decision problems*,
Transactions of the American Mathematical Society 74(2):358–366 (March 1953),
`doi:10.1090/s0002-9947-1953-0053041-6`.

Building directly on Mathlib's concrete Gödel-numbered partial recursive functions
(`Nat.Partrec.Code`, `Mathlib.Computability.PartrecCode`, `Mathlib.Computability.RE`,
`Mathlib.Computability.Halting`, and `Mathlib.Computability.Reduce`), this module provides:

1. **Concrete Gödel numbering of partial functions and RE sets:**
   - `decodeCode e : Nat.Partrec.Code` (`Nat.Partrec.Code.ofNatCode e`),
   - `phi e : ℕ →. ℕ` (the `e`-th partial recursive function),
   - `W e : Set ℕ` (the `e`-th recursively enumerable set, `(phi e).Dom`),
   - `phiN k e x : Option ℕ` and `WStage k e : Set ℕ` (primitive-recursive `k`-step
     bounded approximations with soundness, completeness, monotonicity, and `x < k` bound).
2. **Extensional index sets:**
   - `IndexSet 𝒜 := { e : ℕ | W e ∈ 𝒜 }` for classes of RE sets,
   - `FnIndexSet ℱ := { e : ℕ | phi e ∈ ℱ }` for classes of partial recursive functions.
3. **Canonical bijective finite-set encoding (`finsetCode` / `decodeFinset` / `codeOfFinset`):**
   - Binary bitmask encoding `finsetCode D = ∑ x ∈ D, 2 ^ x` and inverse `decodeFinset k`,
   - Primitive-recursive `codeOfBitmask : ℕ → Nat.Partrec.Code` and `codeOfFinset : Finset ℕ →
     Nat.Partrec.Code` satisfying `W (encode (codeOfFinset D)) = (D : Set ℕ)`.
4. **Core recursion-theoretic primitives on `ℕ`-indices:**
   - `smnCode` and `smn` (the `s-m-n` parametrization theorem),
   - `kleene_fixed_point` and `kleene_second_recursion` (Rogers and Kleene recursion theorems),
   - The diagonal halting set `K := { e : ℕ | (phi e e).Dom }` (`K_isRE`, `K_compl_not_isRE`,
     `K_not_computable`),
   - Computable many-one reducibility `ManyOneRed` preserving `ComputablePred` and `REPred`.
-/

namespace PNP.Rice53

open Encodable Denumerable
open Nat.Partrec (Code)

/-! ## Section 1: Concrete Gödel Numbering of Partial Recursive Functions and RE Sets -/

/-- Decodes a natural number `e` into its `Nat.Partrec.Code` via Mathlib's bijection
`Nat.Partrec.Code.ofNatCode`. -/
def decodeCode (e : ℕ) : Code :=
  Code.ofNatCode e

/-- Encoding followed by `decodeCode` recovers the original `Nat.Partrec.Code`. -/
@[simp]
theorem decodeCode_encode (c : Code) : decodeCode (encode c) = c := by
  change ofNat Code (encode c) = c
  exact ofNat_encode c

/-- `decodeCode` followed by encoding recovers the original natural-number index. -/
@[simp]
theorem encode_decodeCode (e : ℕ) : encode (decodeCode e) = e := by
  change encode (ofNat Code e) = e
  exact encode_ofNat (α := Code) e

/-- Decoding a natural number to `Nat.Partrec.Code` is primitive recursive. -/
theorem primrec_decodeCode : Primrec decodeCode :=
  Primrec.ofNat Code

/-- The `e`-th partial recursive function `φ_e : ℕ →. ℕ`, obtained by evaluating `decodeCode e`. -/
def phi (e : ℕ) : ℕ →. ℕ :=
  (decodeCode e).eval

/-- Evaluating `phi` at an encoded `Nat.Partrec.Code` coincides with `Code.eval`. -/
@[simp]
theorem phi_encode (c : Code) : phi (encode c) = c.eval := by
  simp [phi]

/-- The universal binary evaluation `(e, x) ↦ phi e x` is partial recursive. -/
theorem partrec₂_phi : Partrec₂ phi :=
  Code.eval_part.comp (primrec_decodeCode.to_comp.comp Computable.fst) Computable.snd

/-- Every fixed index `e` defines a `Partrec` unary partial function `phi e`. -/
theorem partrec_phi (e : ℕ) : Partrec (phi e) :=
  partrec₂_phi.comp (Computable.const e) Computable.id

/-- Every `Nat.Partrec` function admits a natural-number Gödel index `e` with `phi e = f`. -/
theorem exists_index_of_nat_partrec {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ e : ℕ, phi e = f := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp hf
  exact ⟨encode c, by simp [hc]⟩

/-- Every `Partrec` function `ℕ →. ℕ` admits a natural-number Gödel index `e` with `phi e = f`. -/
theorem exists_index_of_partrec {f : ℕ →. ℕ} (hf : Partrec f) :
    ∃ e : ℕ, phi e = f :=
  exists_index_of_nat_partrec (Partrec.nat_iff.mp hf)

/-- The `e`-th recursively enumerable set `W_e : Set ℕ`, defined as the halting domain of `φ_e`. -/
def W (e : ℕ) : Set ℕ :=
  { x : ℕ | (phi e x).Dom }

/-- Membership in `W e` is definitionally halting of `phi e`. -/
@[simp]
theorem mem_W_iff (e x : ℕ) : x ∈ W e ↔ (phi e x).Dom :=
  Iff.rfl

/-- `W (encode c)` equals the halting domain of `c.eval`. -/
@[simp]
theorem W_encode (c : Code) : W (encode c) = { x : ℕ | (c.eval x).Dom } := by
  ext x
  simp [W]

/-- A set `L : Set ℕ` is recursively enumerable (`isRE L`) if it equals `W e` for some index `e`. -/
def isRE (L : Set ℕ) : Prop :=
  ∃ e : ℕ, W e = L

/-- Every `W e` is recursively enumerable. -/
theorem isRE_W (e : ℕ) : isRE (W e) :=
  ⟨e, rfl⟩

/-- Domain characterization for `Part.assert P (fun _ => Part.some a)`. -/
@[simp]
theorem dom_assert_some {α : Type*} (P : Prop) (a : α) :
    (Part.assert P fun _ => Part.some a).Dom ↔ P :=
  ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, trivial⟩⟩

/-- `isRE L` is equivalent to Mathlib's `REPred L`. -/
theorem isRE_iff_rePred (L : Set ℕ) : isRE L ↔ REPred L := by
  constructor
  · rintro ⟨e, rfl⟩
    exact (partrec_phi e).dom_re
  · intro hRE
    have hNat : Partrec (fun x : ℕ => Part.assert (x ∈ L) fun _ => Part.some (0 : ℕ)) :=
      (hRE.map (Computable.const (0 : ℕ)).to₂).of_eq fun x =>
        Part.ext fun y => by
          simp only [Part.mem_map_iff, Part.mem_assert_iff, Part.mem_some_iff,
            exists_prop, exists_const, and_true]
          exact ⟨fun ⟨hx, hy⟩ => ⟨hx, hy.symm⟩, fun ⟨hx, hy⟩ => ⟨hx, hy.symm⟩⟩
    obtain ⟨e, he⟩ := exists_index_of_partrec hNat
    refine ⟨e, ?_⟩
    ext x
    simp [W, he]

/-- `k`-step bounded evaluation of index `e` on input `x` via `Nat.Partrec.Code.evaln`. -/
def phiN (k e x : ℕ) : Option ℕ :=
  Code.evaln k (decodeCode e) x

/-- The bounded evaluation `phiN` is primitive recursive in `(k, e, x)`. -/
theorem primrec_phiN : Primrec fun p : (ℕ × ℕ) × ℕ => phiN p.1.1 p.1.2 p.2 :=
  Code.primrec_evaln.comp <|
    (Primrec.fst.comp Primrec.fst |>.pair (primrec_decodeCode.comp (Primrec.snd.comp Primrec.fst))).pair
      Primrec.snd

/-- `phiN` is monotone in the step bound `k`. -/
theorem phiN_mono {k₁ k₂ e x y : ℕ} (hk : k₁ ≤ k₂) (h : y ∈ phiN k₁ e x) :
    y ∈ phiN k₂ e x :=
  Code.evaln_mono hk h

/-- `phiN` is sound with respect to unbounded `phi` evaluation. -/
theorem phiN_sound {k e x y : ℕ} (h : y ∈ phiN k e x) : y ∈ phi e x :=
  Code.evaln_sound h

/-- `phiN` is complete with respect to unbounded `phi` evaluation. -/
theorem phiN_complete {e x y : ℕ} : y ∈ phi e x ↔ ∃ k, y ∈ phiN k e x :=
  Code.evaln_complete

/-- Any input terminating in `phiN k e x` satisfies the strict bound `x < k`. -/
theorem phiN_bound {k e x y : ℕ} (h : y ∈ phiN k e x) : x < k :=
  Code.evaln_bound h

/-- Stage-`k` finite approximation `W_{e, k}` of the RE set `W e`. -/
def WStage (k e : ℕ) : Set ℕ :=
  { x : ℕ | (phiN k e x).isSome = true }

/-- Membership in `WStage k e` is equivalent to `phiN k e x` returning `some y`. -/
theorem mem_WStage_iff (k e x : ℕ) :
    x ∈ WStage k e ↔ ∃ y, y ∈ phiN k e x := by
  simp only [WStage, Set.mem_ofPred_eq, Option.isSome_iff_exists, Option.mem_def]

/-- `WStage` is monotone in the stage index `k`. -/
theorem WStage_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (e : ℕ) :
    WStage k₁ e ⊆ WStage k₂ e := by
  intro x hx
  rw [mem_WStage_iff] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, phiN_mono hk hy⟩

/-- Every stage `WStage k e` is contained in `W e`. -/
theorem WStage_subset_W (k e : ℕ) : WStage k e ⊆ W e := by
  intro x hx
  rw [mem_WStage_iff] at hx
  obtain ⟨y, hy⟩ := hx
  exact Part.dom_iff_mem.mpr ⟨y, phiN_sound hy⟩

/-- Membership in `W e` is equivalent to membership in some finite stage `WStage k e`. -/
theorem mem_W_iff_exists_stage (e x : ℕ) :
    x ∈ W e ↔ ∃ k, x ∈ WStage k e := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hx
    obtain ⟨k, hk⟩ := phiN_complete.mp hy
    exact ⟨k, (mem_WStage_iff k e x).mpr ⟨y, hk⟩⟩
  · rintro ⟨k, hk⟩
    exact WStage_subset_W k e hk

/-- Every element of `WStage k e` is strictly less than `k`. -/
theorem WStage_lt (k e x : ℕ) (hx : x ∈ WStage k e) : x < k := by
  rw [mem_WStage_iff] at hx
  obtain ⟨y, hy⟩ := hx
  exact phiN_bound hy

/-- Every stage `WStage k e` is a finite set of natural numbers. -/
theorem WStage_finite (k e : ℕ) : (WStage k e).Finite :=
  (Finset.range k).finite_toSet.subset fun x hx =>
    Finset.mem_range.mpr (WStage_lt k e x hx)

/-- Any finite subset `D ⊆ W e` is already contained in some single finite stage `WStage k e`. -/
theorem finset_subset_WStage_of_subset_W {e : ℕ} {D : Finset ℕ} (hD : (D : Set ℕ) ⊆ W e) :
    ∃ k : ℕ, (D : Set ℕ) ⊆ WStage k e := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp⟩
  | @insert a s _ ih =>
    have ha : a ∈ W e := hD (by simp)
    have hs : (s : Set ℕ) ⊆ W e := fun x hx => hD (by simp [hx])
    obtain ⟨ka, hka⟩ := (mem_W_iff_exists_stage e a).mp ha
    obtain ⟨ks, hks⟩ := ih hs
    refine ⟨max ka ks, fun x hx => ?_⟩
    simp only [Finset.coe_insert, Set.mem_insert_iff] at hx
    rcases hx with rfl | hxs
    · exact WStage_mono (le_max_left ka ks) e hka
    · exact WStage_mono (le_max_right ka ks) e (hks hxs)

/-! ## Section 2: Extensional Index Sets -/

/-- The RE-set index set of a family `𝒜 : Set (Set ℕ)` of subsets of `ℕ`. -/
def IndexSet (𝒜 : Set (Set ℕ)) : Set ℕ :=
  { e : ℕ | W e ∈ 𝒜 }

/-- The partial-function index set of a family `ℱ : Set (ℕ →. ℕ)` of partial functions. -/
def FnIndexSet (ℱ : Set (ℕ →. ℕ)) : Set ℕ :=
  { e : ℕ | phi e ∈ ℱ }

/-- Membership characterization of `IndexSet`. -/
@[simp]
theorem mem_IndexSet_iff (𝒜 : Set (Set ℕ)) (e : ℕ) :
    e ∈ IndexSet 𝒜 ↔ W e ∈ 𝒜 :=
  Iff.rfl

/-- Membership characterization of `FnIndexSet`. -/
@[simp]
theorem mem_FnIndexSet_iff (ℱ : Set (ℕ →. ℕ)) (e : ℕ) :
    e ∈ FnIndexSet ℱ ↔ phi e ∈ ℱ :=
  Iff.rfl

/-- `IndexSet 𝒜` is extensional: indices with the same RE set share membership. -/
theorem IndexSet_extensional (𝒜 : Set (Set ℕ)) {e₁ e₂ : ℕ} (h : W e₁ = W e₂) :
    e₁ ∈ IndexSet 𝒜 ↔ e₂ ∈ IndexSet 𝒜 := by
  simp [IndexSet, h]

/-- `FnIndexSet ℱ` is extensional: indices with the same partial function share membership. -/
theorem FnIndexSet_extensional (ℱ : Set (ℕ →. ℕ)) {e₁ e₂ : ℕ} (h : phi e₁ = phi e₂) :
    e₁ ∈ FnIndexSet ℱ ↔ e₂ ∈ FnIndexSet ℱ := by
  simp [FnIndexSet, h]

/-- Complementation commutes with `IndexSet`. -/
theorem IndexSet_compl (𝒜 : Set (Set ℕ)) : (IndexSet 𝒜)ᶜ = IndexSet 𝒜ᶜ :=
  rfl

/-- Complementation commutes with `FnIndexSet`. -/
theorem FnIndexSet_compl (ℱ : Set (ℕ →. ℕ)) : (FnIndexSet ℱ)ᶜ = FnIndexSet ℱᶜ :=
  rfl

/-- Every `IndexSet 𝒜` is a special case of `FnIndexSet` obtained by taking domains. -/
theorem IndexSet_eq_FnIndexSet (𝒜 : Set (Set ℕ)) :
    IndexSet 𝒜 = FnIndexSet { f : ℕ →. ℕ | { x : ℕ | (f x).Dom } ∈ 𝒜 } :=
  rfl

/-! ## Section 3: Canonical Finite-Set Bitmask Encoding and `codeOfFinset` -/

/-- Canonical bijective encoding of a finite set `D : Finset ℕ` as the binary bitmask
`∑ x ∈ D, 2 ^ x`. -/
def finsetCode (D : Finset ℕ) : ℕ :=
  D.sum fun x => 2 ^ x

/-- Inverse decoder recovering the finite set of bit positions set in `k : ℕ`. -/
def decodeFinset (k : ℕ) : Finset ℕ :=
  (Finset.range k).filter fun x => k.testBit x

/-- Every set bit `x` of `k` satisfies `x < k`. -/
theorem lt_of_testBit_eq_true {k x : ℕ} (h : k.testBit x = true) : x < k := by
  have hpow : 2 ^ x ≤ k := Nat.ge_two_pow_of_testBit h
  exact lt_of_lt_of_le Nat.lt_two_pow_self hpow

/-- Membership in `decodeFinset k` is equivalent to `k.testBit x = true`. -/
@[simp]
theorem mem_decodeFinset_iff (k x : ℕ) :
    x ∈ decodeFinset k ↔ k.testBit x = true := by
  simp only [decodeFinset, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  exact lt_of_testBit_eq_true

/-- Adding `2 ^ a` to `n` when bit `a` of `n` is `false` sets bit `a` without affecting other
bits. -/
theorem testBit_two_pow_add_of_false {n a : ℕ} (ha : n.testBit a = false) (x : ℕ) :
    (2 ^ a + n).testBit x = (decide (x = a) || n.testBit x) := by
  induction a generalizing n x with
  | zero =>
    have hmod : n % 2 = 0 := by
      rw [Nat.testBit_zero] at ha
      simp only [decide_eq_false_iff_not] at ha
      omega
    cases x with
    | zero =>
      simp only [pow_zero, decide_true, Bool.true_or]
      rw [Nat.testBit_zero]
      have : (1 + n) % 2 = 1 := by omega
      simp [this]
    | succ x' =>
      simp only [pow_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false,
        Bool.false_or, Nat.testBit_succ]
      have hdiv : (1 + n) / 2 = n / 2 := by omega
      rw [hdiv]
  | succ a' ih =>
    have ha' : (n / 2).testBit a' = false := by
      rwa [← Nat.testBit_succ]
    have hpow : 2 ^ (a' + 1) = 2 * 2 ^ a' := by
      rw [Nat.pow_succ, mul_comm]
    cases x with
    | zero =>
      simp only [Nat.zero_ne_add_one, decide_false, Bool.false_or]
      rw [Nat.testBit_zero, Nat.testBit_zero, hpow]
      have : (2 * 2 ^ a' + n) % 2 = n % 2 := by omega
      rw [this]
    | succ x' =>
      simp only [Nat.succ.injEq, Nat.testBit_succ]
      have hdiv : (2 ^ (a' + 1) + n) / 2 = 2 ^ a' + n / 2 := by
        rw [hpow]
        omega
      rw [hdiv, ih ha' x']

/-- Bit `x` of `finsetCode D` is `true` iff `x ∈ D`. -/
@[simp]
theorem testBit_finsetCode (D : Finset ℕ) (x : ℕ) :
    (finsetCode D).testBit x = decide (x ∈ D) := by
  classical
  induction D using Finset.induction_on generalizing x with
  | empty =>
    simp [finsetCode]
  | @insert a s has ih =>
    rw [finsetCode, Finset.sum_insert has]
    have ha : (finsetCode s).testBit a = false := by
      rw [ih a]
      simp [has]
    change (2 ^ a + finsetCode s).testBit x = decide (x ∈ insert a s)
    rw [testBit_two_pow_add_of_false ha x, ih x]
    by_cases hxa : x = a <;> simp [hxa]

/-- `decodeFinset` is a left inverse of `finsetCode`. -/
@[simp]
theorem decodeFinset_finsetCode (D : Finset ℕ) :
    decodeFinset (finsetCode D) = D := by
  ext x
  simp [mem_decodeFinset_iff, testBit_finsetCode]

/-- `finsetCode` is a left inverse of `decodeFinset`. -/
@[simp]
theorem finsetCode_decodeFinset (k : ℕ) :
    finsetCode (decodeFinset k) = k := by
  apply Nat.eq_of_testBit_eq
  intro x
  rw [testBit_finsetCode]
  cases h : k.testBit x <;> simp [mem_decodeFinset_iff, h]

/-- `finsetCode` is injective on `Finset ℕ`. -/
theorem finsetCode_injective : Function.Injective finsetCode := by
  intro D₁ D₂ h
  have := congrArg decodeFinset h
  simpa using this

/-- Natural-number exponentiation is primitive recursive. -/
theorem primrec₂_nat_pow : Primrec₂ (fun a b : ℕ => a ^ b) :=
  (Primrec.nat_iff.mpr Nat.Primrec.pow).comp Primrec₂.natPair |>.of_eq fun p => by
    simp [Nat.unpaired]

/-- Binary bit-testing `(k, x) ↦ k.testBit x` is primitive recursive. -/
theorem primrec₂_testBit : Primrec₂ Nat.testBit := by
  have h : Primrec₂ (fun k x : ℕ => decide ((k / 2 ^ x) % 2 = 1)) :=
    (Primrec.eq.comp
      (Primrec.nat_mod.comp
        (Primrec.nat_div.comp Primrec.fst
          (primrec₂_nat_pow.comp (Primrec.const 2) Primrec.snd))
        (Primrec.const 2))
      (Primrec.const 1)).decide
  exact h.of_eq fun _ _ => Nat.testBit_eq_decide_div_mod_eq.symm

/-- Partial recursive characteristic semidecider for bitmask membership: halts with `0` on
`Nat.pair k x` iff `k.testBit x = true`. -/
private def bitmaskSemidec (p : ℕ) : Part ℕ :=
  Part.assert (p.unpair.1.testBit p.unpair.2 = true) fun _ => Part.some 0

private theorem partrec_bitmaskSemidec : Nat.Partrec bitmaskSemidec := by
  have htest : Computable (fun p : ℕ => p.unpair.1.testBit p.unpair.2) :=
    (primrec₂_testBit.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp Primrec.unpair)).to_comp
  have hp : Partrec bitmaskSemidec :=
    (Partrec.cond htest (Computable.const (0 : ℕ)).partrec Partrec.none).of_eq fun p =>
      Part.ext fun y => by
        unfold bitmaskSemidec
        cases h : p.unpair.1.testBit p.unpair.2 <;> simp [Part.mem_assert_iff]
  exact Partrec.nat_iff.mp hp

/-- Fixed `Nat.Partrec.Code` implementing `bitmaskSemidec`. -/
noncomputable def bitmaskUniversalCode : Code :=
  (Code.exists_code.mp partrec_bitmaskSemidec).choose

/-- Evaluation specification of `bitmaskUniversalCode`. -/
theorem eval_bitmaskUniversalCode (k x : ℕ) :
    bitmaskUniversalCode.eval (Nat.pair k x) =
      Part.assert (k.testBit x = true) fun _ => Part.some 0 := by
  have h : bitmaskUniversalCode.eval = bitmaskSemidec :=
    (Code.exists_code.mp partrec_bitmaskSemidec).choose_spec
  rw [h]
  exact Part.ext fun y => by simp [bitmaskSemidec, Part.mem_assert_iff]

/-- Primitive-recursive compiler mapping a bitmask `k : ℕ` to a `Nat.Partrec.Code` whose
halting domain is `(decodeFinset k : Set ℕ)`. -/
noncomputable def codeOfBitmask (k : ℕ) : Code :=
  Code.curry bitmaskUniversalCode k

/-- `codeOfBitmask` is primitive recursive. -/
theorem primrec_codeOfBitmask : Primrec codeOfBitmask :=
  Code.primrec₂_curry.comp (Primrec.const bitmaskUniversalCode) Primrec.id

/-- Evaluating `codeOfBitmask k` on `x` halts iff `k.testBit x = true`. -/
theorem eval_codeOfBitmask (k x : ℕ) :
    (codeOfBitmask k).eval x = Part.assert (k.testBit x = true) fun _ => Part.some 0 := by
  simp [codeOfBitmask, eval_bitmaskUniversalCode]

/-- The RE set of `codeOfBitmask k` is `(decodeFinset k : Set ℕ)`. -/
@[simp]
theorem W_codeOfBitmask (k : ℕ) :
    W (encode (codeOfBitmask k)) = (decodeFinset k : Set ℕ) := by
  ext x
  simp [W, eval_codeOfBitmask, mem_decodeFinset_iff]

/-- Canonical `Nat.Partrec.Code` recognizing a finite set `D : Finset ℕ`. -/
noncomputable def codeOfFinset (D : Finset ℕ) : Code :=
  codeOfBitmask (finsetCode D)

/-- The RE set of `codeOfFinset D` is `(D : Set ℕ)`. -/
@[simp]
theorem W_codeOfFinset (D : Finset ℕ) :
    W (encode (codeOfFinset D)) = (D : Set ℕ) := by
  rw [codeOfFinset, W_codeOfBitmask, decodeFinset_finsetCode]

/-- Every finite set `D : Finset ℕ` is recursively enumerable. -/
theorem isRE_finset (D : Finset ℕ) : isRE (D : Set ℕ) :=
  ⟨encode (codeOfFinset D), W_codeOfFinset D⟩

/-- Every finite subset of `ℕ` is recursively enumerable. -/
theorem isRE_of_finite {L : Set ℕ} (hL : L.Finite) : isRE L := by
  have hcoe : (hL.toFinset : Set ℕ) = L := hL.coe_toFinset
  rw [← hcoe]
  exact isRE_finset hL.toFinset

/-! ## Section 4: `s-m-n`, Kleene Recursion, Halting Set `K`, and Many-One Reducibility -/

/-- Explicit primitive-recursive `s-m-n` index transformer `smnCode e a`, fixing the first
argument of the paired input to `a`. -/
def smnCode (e a : ℕ) : ℕ :=
  encode (Code.curry (decodeCode e) a)

/-- `smnCode` is primitive recursive in `(e, a)`. -/
theorem primrec₂_smnCode : Primrec₂ smnCode :=
  Primrec.encode.comp <|
    Code.primrec₂_curry.comp (primrec_decodeCode.comp Primrec.fst) Primrec.snd

/-- Evaluation identity for `smnCode`: `φ_{smnCode e a}(x) = φ_e(⟨a, x⟩)`. -/
@[simp]
theorem phi_smnCode (e a x : ℕ) : phi (smnCode e a) x = phi e (Nat.pair a x) := by
  simp [smnCode, phi]

/-- **`s-m-n` Parametrization Theorem (`smn`):** For every binary partial recursive function
`f : ℕ → ℕ →. ℕ`, there is a computable (in fact primitive recursive) index transformer
`s : ℕ → ℕ` such that `φ_{s(a)}(x) = f a x` for all `a, x : ℕ`. -/
theorem smn {f : ℕ → ℕ →. ℕ} (hf : Partrec₂ f) :
    ∃ s : ℕ → ℕ, Computable s ∧ ∀ a x, phi (s a) x = f a x := by
  have hunp : Partrec (fun p : ℕ => f p.unpair.1 p.unpair.2) :=
    hf.comp (Primrec.fst.comp Primrec.unpair).to_comp (Primrec.snd.comp Primrec.unpair).to_comp
  obtain ⟨e, he⟩ := exists_index_of_partrec hunp
  refine ⟨fun a => smnCode e a, (primrec₂_smnCode.comp (Primrec.const e) Primrec.id).to_comp, ?_⟩
  intro a x
  rw [phi_smnCode, he]
  simp

/-- **Rogers' Fixed-Point Theorem (`kleene_fixed_point`):** Every total computable index
transformer `f : ℕ → ℕ` admits a fixed point `e : ℕ` with `φ_{f(e)} = φ_e`. -/
theorem kleene_fixed_point {f : ℕ → ℕ} (hf : Computable f) :
    ∃ e : ℕ, phi (f e) = phi e := by
  have hcode : Computable (fun c : Code => decodeCode (f (encode c))) :=
    primrec_decodeCode.to_comp.comp (hf.comp Computable.encode)
  obtain ⟨c, hc⟩ := Code.fixed_point hcode
  refine ⟨encode c, ?_⟩
  simpa [phi] using hc

/-- Domain corollary of `kleene_fixed_point`: `W (f e) = W e`. -/
theorem kleene_fixed_point_W {f : ℕ → ℕ} (hf : Computable f) :
    ∃ e : ℕ, W (f e) = W e := by
  obtain ⟨e, he⟩ := kleene_fixed_point hf
  exact ⟨e, by ext x; simp [W, he]⟩

/-- **Kleene's Second Recursion Theorem (`kleene_second_recursion`):** For every binary partial
recursive function `f : ℕ → ℕ →. ℕ`, there is a self-referential index `e` with `φ_e = f e`. -/
theorem kleene_second_recursion {f : ℕ → ℕ →. ℕ} (hf : Partrec₂ f) :
    ∃ e : ℕ, phi e = f e := by
  have hcode : Partrec₂ (fun c : Code => fun x : ℕ => f (encode c) x) :=
    hf.comp (Computable.encode.comp Computable.fst) Computable.snd
  obtain ⟨c, hc⟩ := Code.fixed_point₂ hcode
  refine ⟨encode c, ?_⟩
  simpa [phi] using hc

/-- The diagonal halting set `K := { e : ℕ | (phi e e).Dom } = { e : ℕ | e ∈ W e }`. -/
def K : Set ℕ :=
  { e : ℕ | (phi e e).Dom }

/-- Membership in `K` is equivalent to self-halting `e ∈ W e`. -/
@[simp]
theorem mem_K_iff (e : ℕ) : e ∈ K ↔ (phi e e).Dom :=
  Iff.rfl

/-- The diagonal halting set `K` is recursively enumerable (`REPred K`). -/
theorem K_isRE : REPred K :=
  (partrec₂_phi.comp Computable.id Computable.id).dom_re

/-- `K` is RE under `isRE`. -/
theorem isRE_K : isRE K :=
  (isRE_iff_rePred K).mpr K_isRE

/-- The complement `Kᶜ` of the diagonal halting set is NOT recursively enumerable. -/
theorem K_compl_not_isRE : ¬ REPred Kᶜ := by
  intro hRE
  obtain ⟨e, he⟩ := (isRE_iff_rePred Kᶜ).mpr hRE
  have hmem : e ∈ W e ↔ e ∈ Kᶜ := by rw [he]
  change (phi e e).Dom ↔ ¬ (phi e e).Dom at hmem
  exact iff_not_self hmem

/-- The diagonal halting set `K` is NOT computable (`¬ ComputablePred K`). -/
theorem K_not_computable : ¬ ComputablePred K := fun hcomp =>
  K_compl_not_isRE hcomp.not.to_re

/-- Computable many-one reducibility on sets of natural numbers: `A ≤_m B` iff there exists a
total computable `f : ℕ → ℕ` with `∀ x, x ∈ A ↔ f x ∈ B`. -/
def ManyOneRed (A B : Set ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Computable f ∧ ∀ x, x ∈ A ↔ f x ∈ B

/-- `ManyOneRed` agrees definitionally with Mathlib's `ManyOneReducible` on `Set ℕ`. -/
theorem manyOneRed_iff_mathlib (A B : Set ℕ) :
    ManyOneRed A B ↔ ManyOneReducible A B :=
  Iff.rfl

/-- `ManyOneRed` is reflexive. -/
theorem ManyOneRed.refl (A : Set ℕ) : ManyOneRed A A :=
  ⟨id, Computable.id, fun _ => Iff.rfl⟩

/-- `ManyOneRed` is transitive. -/
theorem ManyOneRed.trans {A B C : Set ℕ} (hAB : ManyOneRed A B) (hBC : ManyOneRed B C) :
    ManyOneRed A C := by
  rcases hAB with ⟨f, hf, hiff₁⟩
  rcases hBC with ⟨g, hg, hiff₂⟩
  exact ⟨g ∘ f, hg.comp hf, fun x => (hiff₁ x).trans (hiff₂ (f x))⟩

/-- `ManyOneRed` commutes with set complementation. -/
theorem ManyOneRed.compl {A B : Set ℕ} (h : ManyOneRed A B) :
    ManyOneRed Aᶜ Bᶜ := by
  rcases h with ⟨f, hf, hiff⟩
  exact ⟨f, hf, fun x => not_congr (hiff x)⟩

/-- `ComputablePred` pulls back along computable many-one reductions. -/
theorem ManyOneRed.computable_of {A B : Set ℕ} (h : ManyOneRed A B) (hB : ComputablePred B) :
    ComputablePred A :=
  ComputablePred.computable_of_manyOneReducible h hB

/-- `REPred` pulls back along computable many-one reductions. -/
theorem ManyOneRed.re_of {A B : Set ℕ} (h : ManyOneRed A B) (hB : REPred B) :
    REPred A := by
  rcases h with ⟨f, hf, hiff⟩
  have hcomp : Partrec (fun x : ℕ => Part.assert (f x ∈ B) fun _ => Part.some ()) :=
    hB.comp hf
  exact hcomp.of_eq fun x => Part.ext fun u => by
    simp only [Part.mem_assert_iff, Part.mem_some_iff, exists_prop, and_true]
    exact (hiff x).symm

/-- Contrapositive: non-RE-ness pushes forward along computable many-one reductions. -/
theorem ManyOneRed.not_re_of {A B : Set ℕ} (h : ManyOneRed A B) (hA : ¬ REPred A) :
    ¬ REPred B :=
  fun hB => hA (h.re_of hB)

/-- Contrapositive: uncomputability pushes forward along computable many-one reductions. -/
theorem ManyOneRed.not_computable_of {A B : Set ℕ} (h : ManyOneRed A B)
    (hA : ¬ ComputablePred A) : ¬ ComputablePred B :=
  fun hB => hA (h.computable_of hB)

/-- Any set `B` to which `Kᶜ` many-one reduces is not RE (hence not computable). -/
theorem not_re_of_K_compl_red {B : Set ℕ} (h : ManyOneRed Kᶜ B) : ¬ REPred B :=
  h.not_re_of K_compl_not_isRE

/-- Any set `B` to which `K` many-one reduces is not co-RE (hence not computable). -/
theorem not_core_of_K_red {B : Set ℕ} (h : ManyOneRed K B) : ¬ REPred Bᶜ :=
  h.compl.not_re_of K_compl_not_isRE

/-- Any set `B` to which `K` many-one reduces is not computable. -/
theorem not_computable_of_K_red {B : Set ℕ} (h : ManyOneRed K B) : ¬ ComputablePred B :=
  h.not_computable_of K_not_computable

/-- Any set `B` to which `Kᶜ` many-one reduces is not computable. -/
theorem not_computable_of_K_compl_red {B : Set ℕ} (h : ManyOneRed Kᶜ B) : ¬ ComputablePred B :=
  fun hB => not_re_of_K_compl_red h hB.to_re

end PNP.Rice53
