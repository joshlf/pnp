/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.Halting
import Mathlib.Computability.Reduce
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Post (1944) Simple Sets, Strong Arrays, and Immunity Core

This module establishes the self-contained computability foundations for formalizing
Emil L. Post, *Recursively enumerable sets of positive integers and their decision problems*,
Bulletin of the American Mathematical Society 50(5):284–316 (1944),
`doi:10.1090/s0002-9904-1944-08111-1`, and J. C. E. Dekker, *A theorem on hypersimple sets*,
Proceedings of the American Mathematical Society 5(5):791–796 (1954),
`doi:10.1090/s0002-9939-1954-0063995-6`.

Building directly on Mathlib's concrete Gödel-numbered partial recursive functions
(`Nat.Partrec.Code`, `Mathlib.Computability.RE`, `Mathlib.Computability.Reduce`, and
`Mathlib.Computability.Halting`), this module provides:

1. **Concrete Gödel numbering and stage approximations:**
   - `decodeCode e`, `phi e : ℕ →. ℕ`, `W e : Set ℕ`, `IsRE S`,
   - `phiN k e x : Option ℕ` and `WStage k e : Set ℕ` with soundness, completeness, monotonicity,
     and the strict bound `x < k`,
   - Diagonal halting set `K := { e | (phi e e).Dom }` with `K_isRE`, `K_compl_not_isRE`,
     `K_not_computable`, `K_compl_infinite`, and many-one completeness `K_manyOne_complete`.
2. **Many-one reducibility and canonical finite-set bitmask indexing:**
   - `ManyOneRed A B` with reflexivity, transitivity, and pullback of `ComputablePred` and `IsRE`,
   - Canonical bijective finite-set encoding `finsetCode` / `decodeFinset` and interval bitmasks,
   - `StrongArray`: computable sequences of canonical indices of pairwise-disjoint finite sets.
3. **Immunity, simplicity, hyperimmunity, and hypersimplicity:**
   - `IsImmune`, `IsSimple`, `IsHyperimmune`, `IsHypersimple`,
   - Equivalence of `IsHyperimmune A` with non-majorization of the principal enumeration
     `Nat.nth (· ∈ A)` by any total computable function (`isHyperimmune_iff_not_majorized`),
   - Implication `IsHyperimmune → IsImmune` and `IsHypersimple → IsSimple`.
4. **Flagship Theorem 1 (Post 1944 Simple Set Theorem):**
   - Constructive `postSimpleSet` collecting the first witness `x > 2 * e` from each `W e`,
   - Proofs that `postSimpleSet` is simple (`postSimpleSet_isSimple`), non-computable, and
     not many-one complete (`not_manyOneRed_K_of_isSimple`), strictly separating computable,
     simple, and many-one-complete RE sets (`post1944_simple_set_separation`).
-/

namespace PNP.Dekker54

open Encodable Denumerable
open Nat.Partrec (Code)

/-! ## Section 1: Concrete Gödel Numbering, `W e`, `IsRE`, and `K` -/

/-- Decodes a natural number `e` into its `Nat.Partrec.Code`. -/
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

/-- The `e`-th partial recursive function `φ_e : ℕ →. ℕ`. -/
def phi (e : ℕ) : ℕ →. ℕ :=
  (decodeCode e).eval

/-- Evaluating `phi` at an encoded code coincides with `Code.eval`. -/
@[simp]
theorem phi_encode (c : Code) : phi (encode c) = c.eval := by
  simp [phi]

/-- The universal binary evaluation `(e, x) ↦ phi e x` is partial recursive. -/
theorem partrec₂_phi : Partrec₂ phi :=
  Code.eval_part.comp (primrec_decodeCode.to_comp.comp Computable.fst) Computable.snd

/-- Every fixed index `e` defines a `Partrec` unary partial function `phi e`. -/
theorem partrec_phi (e : ℕ) : Partrec (phi e) :=
  partrec₂_phi.comp (Computable.const e) Computable.id

/-- Every `Partrec` function `ℕ →. ℕ` admits a natural-number Gödel index `e` with `phi e = f`. -/
theorem exists_index_of_partrec {f : ℕ →. ℕ} (hf : Partrec f) :
    ∃ e : ℕ, phi e = f := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf)
  exact ⟨encode c, by simp [hc]⟩

/-- The `e`-th recursively enumerable set `W_e := { x : ℕ | (phi e x).Dom }`. -/
def W (e : ℕ) : Set ℕ :=
  { x : ℕ | (phi e x).Dom }

/-- Membership in `W e` is halting of `phi e`. -/
@[simp]
theorem mem_W_iff (e x : ℕ) : x ∈ W e ↔ (phi e x).Dom :=
  Iff.rfl

/-- `W (encode c)` is the halting domain of `c.eval`. -/
@[simp]
theorem W_encode (c : Code) : W (encode c) = { x : ℕ | (c.eval x).Dom } := by
  ext x
  simp [W]

/-- A set `S : Set ℕ` is recursively enumerable (`IsRE S`) if `S = W e` for some index `e`. -/
def IsRE (S : Set ℕ) : Prop :=
  ∃ e : ℕ, W e = S

/-- Every `W e` is recursively enumerable. -/
theorem isRE_W (e : ℕ) : IsRE (W e) :=
  ⟨e, rfl⟩

/-- `IsRE S` is equivalent to Mathlib's `REPred (· ∈ S)`. -/
theorem isRE_iff_rePred (S : Set ℕ) : IsRE S ↔ REPred (fun x : ℕ => x ∈ S) := by
  constructor
  · rintro ⟨e, rfl⟩
    exact (partrec_phi e).dom_re
  · intro hRE
    have hPart : Partrec (fun x : ℕ => Part.assert (x ∈ S) fun _ => Part.some (0 : ℕ)) :=
      (hRE.map (Computable.const (0 : ℕ)).to₂).of_eq fun x =>
        Part.ext fun y => by
          simp only [Part.mem_map_iff, Part.mem_assert_iff, Part.mem_some_iff,
            exists_prop, exists_const, and_true]
          exact ⟨fun ⟨hx, hy⟩ => ⟨hx, hy.symm⟩, fun ⟨hx, hy⟩ => ⟨hx, hy.symm⟩⟩
    obtain ⟨e, he⟩ := exists_index_of_partrec hPart
    refine ⟨e, ?_⟩
    ext x
    simp only [W, Set.mem_ofPred_eq, he]
    exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, trivial⟩⟩

/-- Every computable set is recursively enumerable. -/
theorem isRE_of_computablePred {S : Set ℕ} (hS : ComputablePred (fun x : ℕ => x ∈ S)) :
    IsRE S :=
  (isRE_iff_rePred S).mpr hS.to_re

/-- Post's theorem: a set is computable iff both it and its complement are recursively enumerable. -/
theorem computablePred_iff_isRE_and_compl (S : Set ℕ) :
    ComputablePred (fun x : ℕ => x ∈ S) ↔ IsRE S ∧ IsRE Sᶜ := by
  rw [ComputablePred.computable_iff_re_compl_re', isRE_iff_rePred, isRE_iff_rePred]
  rfl

/-- `k`-step bounded evaluation of index `e` on input `x` via `Nat.Partrec.Code.evaln`. -/
def phiN (k e x : ℕ) : Option ℕ :=
  Code.evaln k (decodeCode e) x

/-- The bounded evaluation `phiN` is primitive recursive in `((k, e), x)`. -/
theorem primrec_phiN : Primrec fun p : (ℕ × ℕ) × ℕ => phiN p.1.1 p.1.2 p.2 :=
  Code.primrec_evaln.comp <|
    (Primrec.fst.comp Primrec.fst |>.pair
      (primrec_decodeCode.comp (Primrec.snd.comp Primrec.fst))).pair
      Primrec.snd

/-- `phiN` is monotone in the step bound `k`. -/
theorem phiN_mono {k₁ k₂ e x y : ℕ} (hk : k₁ ≤ k₂) (h : y ∈ phiN k₁ e x) :
    y ∈ phiN k₂ e x :=
  Code.evaln_mono hk h

/-- `phiN` is sound with respect to `phi`. -/
theorem phiN_sound {k e x y : ℕ} (h : y ∈ phiN k e x) : y ∈ phi e x :=
  Code.evaln_sound h

/-- `phiN` is complete with respect to `phi`. -/
theorem phiN_complete {e x y : ℕ} : y ∈ phi e x ↔ ∃ k, y ∈ phiN k e x :=
  Code.evaln_complete

/-- Any input terminating in `phiN k e x` satisfies `x < k`. -/
theorem phiN_bound {k e x y : ℕ} (h : y ∈ phiN k e x) : x < k :=
  Code.evaln_bound h

/-- Stage-`k` finite approximation `W_{e, k}` of `W e`. -/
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

/-- Existential projection of a computable binary predicate is recursively enumerable. -/
theorem isRE_exists_of_computablePred {P : ℕ → ℕ → Prop}
    (hP : ComputablePred (fun p : ℕ × ℕ => P p.1 p.2)) :
    IsRE { x : ℕ | ∃ k : ℕ, P x k } := by
  rw [isRE_iff_rePred]
  obtain ⟨f, hfComp, hfEq⟩ := ComputablePred.computable_iff.mp hP
  let pred : ℕ → ℕ →. Bool := fun x k => Part.some (f (x, k))
  have hSearch : Partrec (fun x : ℕ => Nat.rfind (pred x)) :=
    Partrec.rfind hfComp.partrec
  refine hSearch.dom_re.of_eq fun x => ?_
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨k, hk, _⟩
    have htrue : f (x, k) = true := by simpa [pred, Part.mem_some_iff] using hk
    have hiff : P x k ↔ (f (x, k) : Prop) := of_eq (congrFun hfEq (x, k))
    exact ⟨k, hiff.mpr htrue⟩
  · rintro ⟨k, hk⟩
    have hiff : P x k ↔ (f (x, k) : Prop) := of_eq (congrFun hfEq (x, k))
    exact ⟨k, by simpa [pred, Part.mem_some_iff] using hiff.mp hk, fun _ => trivial⟩

/-- The range of any partial recursive function `f : ℕ →. ℕ` is recursively enumerable. -/
theorem isRE_range_partrec {f : ℕ →. ℕ} (hf : Partrec f) :
    IsRE { y : ℕ | ∃ x : ℕ, y ∈ f x } := by
  obtain ⟨e, he⟩ := exists_index_of_partrec hf
  have h1 : Primrec (fun p : ℕ × ℕ => phiN (Nat.unpair p.2).1 e (Nat.unpair p.2).2) :=
    primrec_phiN.comp
      (((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair (Primrec.const e)).pair
        (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
  have h2 : Primrec (fun p : ℕ × ℕ => some p.1) :=
    Primrec.option_some.comp Primrec.fst
  have hEqPred : PrimrecPred (fun p : ℕ × ℕ =>
      phiN (Nat.unpair p.2).1 e (Nat.unpair p.2).2 = some p.1) :=
    Primrec.eq.comp h1 h2
  have hRE := isRE_exists_of_computablePred (P := fun y p =>
      phiN (Nat.unpair p).1 e (Nat.unpair p).2 = some y) hEqPred.computablePred
  rw [isRE_iff_rePred] at hRE ⊢
  refine hRE.of_eq fun y => ?_
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨(Nat.unpair p).2, by rw [← he]; exact phiN_sound hp⟩
  · rintro ⟨x, hx⟩
    rw [← he] at hx
    obtain ⟨k, hk⟩ := phiN_complete.mp hx
    refine ⟨Nat.pair k x, ?_⟩
    simpa [Nat.unpair_pair] using hk

/-- The range of any total computable function `f : ℕ → ℕ` is recursively enumerable. -/
theorem isRE_range_computable {f : ℕ → ℕ} (hf : Computable f) :
    IsRE (Set.range f) := by
  have h := isRE_range_partrec hf.partrec
  rw [isRE_iff_rePred] at h ⊢
  refine h.of_eq fun y => ?_
  simp [Set.mem_range, eq_comm]

/-- Union of two recursively enumerable sets is recursively enumerable. -/
theorem isRE_union {A B : Set ℕ} (hA : IsRE A) (hB : IsRE B) : IsRE (A ∪ B) := by
  obtain ⟨eA, rfl⟩ := hA
  obtain ⟨eB, rfl⟩ := hB
  obtain ⟨m, hmPart, hmSpec⟩ := Partrec.merge' (partrec_phi eA) (partrec_phi eB)
  rw [isRE_iff_rePred]
  refine hmPart.dom_re.of_eq fun x => ?_
  exact (hmSpec x).2

/-- Every finite subset of `ℕ` is computable. -/
theorem computablePred_of_finite {S : Set ℕ} (hS : S.Finite) :
    ComputablePred (fun x : ℕ => x ∈ S) := by
  classical
  let l : List ℕ := hS.toFinset.toList
  have hPrim : Primrec (fun x : ℕ => decide (x ∈ l)) := by
    have hMem : PrimrecPred (fun x : ℕ => x ∈ l) := by
      have hIdx : Primrec (fun x : ℕ => l.idxOf x) := Primrec.list_idxOf₁ l
      have hLt : PrimrecPred (fun x : ℕ => l.idxOf x < l.length) :=
        PrimrecRel.comp Primrec.nat_lt hIdx (Primrec.const l.length)
      exact hLt.of_eq fun x => List.idxOf_lt_length_iff
    exact hMem.decide
  refine ComputablePred.computable_iff.mpr ⟨_, hPrim.to_comp, funext fun x => propext ?_⟩
  simp [l, hS.mem_toFinset]

/-- The diagonal halting set `K := { e : ℕ | (phi e e).Dom }`. -/
def K : Set ℕ :=
  { e : ℕ | (phi e e).Dom }

/-- Membership in `K` is self-halting `e ∈ W e`. -/
@[simp]
theorem mem_K_iff (e : ℕ) : e ∈ K ↔ (phi e e).Dom :=
  Iff.rfl

/-- `K` is recursively enumerable. -/
theorem K_isRE : IsRE K := by
  rw [isRE_iff_rePred]
  exact (partrec₂_phi.comp Computable.id Computable.id).dom_re

/-- `Kᶜ` is productive: every RE subset `W e ⊆ Kᶜ` omits its own index `e`. -/
theorem K_compl_productive {e : ℕ} (hsub : W e ⊆ Kᶜ) : e ∈ Kᶜ ∧ e ∉ W e := by
  have he : e ∉ W e := fun h => hsub h h
  exact ⟨he, he⟩

/-- `Kᶜ` is not recursively enumerable. -/
theorem K_compl_not_isRE : ¬ IsRE Kᶜ := by
  rintro ⟨e, he⟩
  have h := K_compl_productive (le_of_eq he)
  exact h.2 (he.symm ▸ h.1)

/-- `K` is not computable. -/
theorem K_not_computable : ¬ ComputablePred (fun e : ℕ => e ∈ K) := fun h =>
  K_compl_not_isRE ((computablePred_iff_isRE_and_compl K).mp h).2

/-- `Kᶜ` is infinite (otherwise `Kᶜ` would be computable and hence RE). -/
theorem K_compl_infinite : Kᶜ.Infinite := fun hFin =>
  K_compl_not_isRE (isRE_of_computablePred (computablePred_of_finite hFin))

/-- `K` is infinite (otherwise `K` would be computable). -/
theorem K_infinite : K.Infinite := fun hFin =>
  K_not_computable (computablePred_of_finite hFin)

/-! ## Section 2: Many-One Reducibility and Completeness of `K` -/

/-- Computable many-one reducibility `A ≤_m B` between subsets of `ℕ`. -/
def ManyOneRed (A B : Set ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Computable f ∧ ∀ x : ℕ, x ∈ A ↔ f x ∈ B

/-- `ManyOneRed` coincides with Mathlib's `ManyOneReducible` on membership predicates. -/
theorem manyOneRed_iff_manyOneReducible (A B : Set ℕ) :
    ManyOneRed A B ↔ ManyOneReducible (fun x : ℕ => x ∈ A) (fun x : ℕ => x ∈ B) :=
  Iff.rfl

/-- Many-one reducibility is reflexive. -/
theorem ManyOneRed.refl (A : Set ℕ) : ManyOneRed A A :=
  ⟨id, Computable.id, fun _ => Iff.rfl⟩

/-- Many-one reducibility is transitive. -/
theorem ManyOneRed.trans {A B C : Set ℕ} (hAB : ManyOneRed A B) (hBC : ManyOneRed B C) :
    ManyOneRed A C := by
  obtain ⟨f, hf, h1⟩ := hAB
  obtain ⟨g, hg, h2⟩ := hBC
  exact ⟨g ∘ f, hg.comp hf, fun x => (h1 x).trans (h2 (f x))⟩

/-- Many-one reducibility pulls back `ComputablePred`. -/
theorem ManyOneRed.computable_of {A B : Set ℕ} (hAB : ManyOneRed A B)
    (hB : ComputablePred (fun x : ℕ => x ∈ B)) :
    ComputablePred (fun x : ℕ => x ∈ A) :=
  ComputablePred.computable_of_manyOneReducible hAB hB

/-- Many-one reducibility pulls back `IsRE`. -/
theorem ManyOneRed.isRE_of {A B : Set ℕ} (hAB : ManyOneRed A B) (hB : IsRE B) :
    IsRE A := by
  obtain ⟨f, hf, hEq⟩ := hAB
  obtain ⟨e, rfl⟩ := hB
  rw [isRE_iff_rePred]
  exact ((partrec_phi e).comp hf).dom_re.of_eq fun x => (hEq x).symm

/-- `K` is many-one complete for all recursively enumerable sets. -/
theorem K_manyOne_complete {S : Set ℕ} (hS : IsRE S) : ManyOneRed S K := by
  obtain ⟨e, rfl⟩ := hS
  have hPart : Partrec (fun p : ℕ => phi e (Nat.unpair p).1) :=
    (partrec_phi e).comp (Primrec.fst.comp Primrec.unpair).to_comp
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hPart)
  refine ⟨fun x => encode (c.curry x), ?_, fun x => ?_⟩
  · exact Primrec.encode.to_comp.comp
      (Code.primrec₂_curry.to_comp.comp (Computable.const c) Computable.id)
  · simp [K, W, Code.eval_curry, hc, Nat.unpair_pair]

/-! ## Section 3: Canonical Finite-Set Bitmasks and Computable Strong Arrays -/

/-- Canonical bijective encoding of a finite set `D : Finset ℕ` as the bitmask `∑ x ∈ D, 2 ^ x`. -/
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

/-- Adding `2 ^ a` when bit `a` is `false` sets bit `a` without affecting other bits. -/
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
    | succ x =>
      simp only [pow_zero, Nat.succ_ne_zero, decide_false, Bool.false_or]
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (1 + n) / 2 = n / 2 := by omega
      rw [hdiv]
  | succ a ih =>
    have ha' : (n / 2).testBit a = false := by
      rw [← Nat.testBit_succ]
      exact ha
    cases x with
    | zero =>
      simp only [Nat.zero_ne_add_one, decide_false, Bool.false_or]
      rw [Nat.testBit_zero, Nat.testBit_zero]
      have hpow : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ']
      rw [hpow]
      simp
    | succ x =>
      simp only [Nat.add_right_cancel_iff]
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have hpow : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ']
      have hdiv : (2 ^ (a + 1) + n) / 2 = 2 ^ a + n / 2 := by
        rw [hpow]
        omega
      rw [hdiv]
      exact ih ha' x

/-- Decoding `finsetCode D` recovers `D` exactly. -/
@[simp]
theorem decodeFinset_finsetCode (D : Finset ℕ) : decodeFinset (finsetCode D) = D := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    ext x
    simp [finsetCode]
  | @insert a s ha ih =>
    have hfalse : (finsetCode s).testBit a = false := by
      cases h : (finsetCode s).testBit a with
      | false => rfl
      | true =>
        have hmem : a ∈ decodeFinset (finsetCode s) := (mem_decodeFinset_iff _ _).mpr h
        rw [ih] at hmem
        exact absurd hmem ha
    have hsum : finsetCode (insert a s) = 2 ^ a + finsetCode s :=
      Finset.sum_insert ha
    ext x
    simp only [mem_decodeFinset_iff, Finset.mem_insert]
    rw [hsum, testBit_two_pow_add_of_false hfalse x]
    have hx : (finsetCode s).testBit x = true ↔ x ∈ s := by
      rw [← mem_decodeFinset_iff, ih]
    simp [hx]

/-- Sum of powers of two over `Finset.range b` equals `2 ^ b - 1`. -/
theorem sum_two_pow_range (b : ℕ) : ∑ x ∈ Finset.range b, 2 ^ x = 2 ^ b - 1 := by
  induction b with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

/-- Every finite set `D ⊆ Finset.range b` has bitmask strictly less than `2 ^ b`. -/
theorem finsetCode_lt_two_pow {D : Finset ℕ} {b : ℕ} (hD : ∀ x ∈ D, x < b) :
    finsetCode D < 2 ^ b := by
  have hsub : D ⊆ Finset.range b := fun x hx => Finset.mem_range.mpr (hD x hx)
  have hdisj : Disjoint D (Finset.range b \ D) := Finset.disjoint_sdiff
  have hunion : D ∪ (Finset.range b \ D) = Finset.range b := Finset.union_sdiff_of_subset hsub
  have hle : finsetCode D ≤ ∑ x ∈ Finset.range b, 2 ^ x := by
    unfold finsetCode
    rw [← hunion, Finset.sum_union hdisj]
    exact Nat.le_add_right _ _
  rw [sum_two_pow_range] at hle
  have hpos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  omega

/-- The bitmask of a half-open interval `Finset.Ico a c` (for `a ≤ c`) equals `2 ^ c - 2 ^ a`. -/
theorem finsetCode_Ico {a c : ℕ} (hac : a ≤ c) :
    finsetCode (Finset.Ico a c) = 2 ^ c - 2 ^ a := by
  have hsplit : Finset.range a ∪ Finset.Ico a c = Finset.range c := by
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range a) (Finset.Ico a c) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
    omega
  have hadd : (∑ x ∈ Finset.range a, 2 ^ x) + finsetCode (Finset.Ico a c) =
      ∑ x ∈ Finset.range c, 2 ^ x := by
    unfold finsetCode
    rw [← Finset.sum_union hdisj, hsplit]
  rw [sum_two_pow_range a, sum_two_pow_range c] at hadd
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have h2 : 2 ^ a ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) hac
  omega

/-- Exponentiation `(a, b) ↦ a ^ b` is primitive recursive. -/
theorem primrec₂_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  have hrec : Primrec₂ (fun a n : ℕ =>
      Nat.rec (motive := fun _ => ℕ) 1 (fun _ acc => acc * a) n) :=
    Primrec.nat_rec (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂
  refine Primrec.of_eq hrec fun p => ?_
  induction p.2 with
  | zero => simp
  | succ n ih => simpa [pow_succ] using congrArg (· * p.1) ih

/-- `n ↦ 2 ^ n` is primitive recursive. -/
theorem primrec_two_pow : Primrec (fun n : ℕ => 2 ^ n) :=
  primrec₂_pow.comp (Primrec.const 2) Primrec.id

/-- Explicit division/modulo characterization of `Nat.testBit`. -/
theorem testBit_eq_decide_div_mod (k x : ℕ) :
    k.testBit x = decide ((k / 2 ^ x) % 2 = 1) := by
  induction x generalizing k with
  | zero =>
    rw [Nat.testBit_zero, pow_zero, Nat.div_one]
  | succ n ih =>
    rw [Nat.testBit_succ, ih (k / 2), Nat.div_div_eq_div_mul, pow_succ']

/-- `Nat.testBit` is primitive recursive as a binary function `ℕ → ℕ → Bool`. -/
theorem primrec₂_testBit : Primrec₂ Nat.testBit := by
  have hdiv : Primrec₂ (fun k x : ℕ => k / 2 ^ x) :=
    Primrec.nat_div.comp Primrec.fst (primrec_two_pow.comp Primrec.snd)
  have hmod : Primrec₂ (fun k x : ℕ => (k / 2 ^ x) % 2) :=
    Primrec.nat_mod.comp hdiv (Primrec.const 2)
  have hdec : Primrec₂ (fun k x : ℕ => decide ((k / 2 ^ x) % 2 = 1)) :=
    (Primrec.eq.comp hmod (Primrec.const 1)).decide
  exact Primrec.of_eq hdec fun p => (testBit_eq_decide_div_mod p.1 p.2).symm

/-- A computable strong array: a computable sequence of canonical finite-set indices `code`
(`computable : Computable code`) whose decoded finite sets are pairwise disjoint
(`pairwiseDisjoint`). -/
structure StrongArray where
  -- Canonical bitmask index `F.code n` of the `n`-th finite set `D_n`.
  code : ℕ → ℕ
  -- Computability of the index sequence `n ↦ F.code n`.
  computable : Computable code
  -- Pairwise disjointness of distinct members `D_i` and `D_j`.
  pairwiseDisjoint : ∀ i j : ℕ, i ≠ j →
    Disjoint (decodeFinset (code i)) (decodeFinset (code j))

/-- A strong array `F` hits every member in `A` if every `D_n = decodeFinset (F.code n)`
intersects `A`. -/
def StrongArray.HitsEvery (F : StrongArray) (A : Set ℕ) : Prop :=
  ∀ n : ℕ, ∃ x ∈ decodeFinset (F.code n), x ∈ A

/-! ## Section 4: Immunity, Simplicity, Hyperimmunity, and Hypersimplicity -/

/-- A set `A : Set ℕ` is immune if it is infinite and contains no infinite RE subset. -/
def IsImmune (A : Set ℕ) : Prop :=
  A.Infinite ∧ ∀ E : Set ℕ, IsRE E → E ⊆ A → E.Finite

/-- A set `S : Set ℕ` is simple if it is RE and its complement `Sᶜ` is immune. -/
def IsSimple (S : Set ℕ) : Prop :=
  IsRE S ∧ IsImmune Sᶜ

/-- Equivalent characterization of `IsSimple S`: `S` is RE, `Sᶜ` is infinite, and `S` meets every
infinite RE set. -/
theorem isSimple_iff (S : Set ℕ) :
    IsSimple S ↔ IsRE S ∧ Sᶜ.Infinite ∧ ∀ E : Set ℕ, IsRE E → E.Infinite → (E ∩ S).Nonempty := by
  constructor
  · rintro ⟨hRE, hInf, hImm⟩
    refine ⟨hRE, hInf, fun E hERE hEInf => ?_⟩
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    have hSub : E ⊆ Sᶜ := fun x hx hS => by
      have : x ∈ E ∩ S := ⟨hx, hS⟩
      rw [hEmpty] at this
      exact this
    exact hEInf (hImm E hERE hSub)
  · rintro ⟨hRE, hInf, hMeet⟩
    refine ⟨hRE, hInf, fun E hERE hSub => ?_⟩
    by_contra hEInf
    obtain ⟨x, hxE, hxS⟩ := hMeet E hERE hEInf
    exact hSub hxE hxS

/-- A set `A : Set ℕ` is hyperimmune if it is infinite and no computable strong array hits `A`
in every member. -/
def IsHyperimmune (A : Set ℕ) : Prop :=
  A.Infinite ∧ ∀ F : StrongArray, ¬ F.HitsEvery A

/-- A set `S : Set ℕ` is hypersimple if it is RE and its complement `Sᶜ` is hyperimmune. -/
def IsHypersimple (S : Set ℕ) : Prop :=
  IsRE S ∧ IsHyperimmune Sᶜ

/-- Helper: if a finite set `T ⊆ A` has cardinality `> n` and every `x ∈ T` satisfies `x ≤ B`,
then the `n`-th principal element `Nat.nth (· ∈ A) n` satisfies `Nat.nth (· ∈ A) n ≤ B`. -/
theorem nth_le_of_finset_subset {A : Set ℕ} (hInf : A.Infinite) {T : Finset ℕ} {n B : ℕ}
    (hSub : ∀ x ∈ T, x ∈ A) (hBound : ∀ x ∈ T, x ≤ B) (hCard : n < T.card) :
    Nat.nth (· ∈ A) n ≤ B := by
  classical
  by_contra hGt
  push Not at hGt
  have hCount : ∀ x ∈ T, Nat.count (· ∈ A) x < n := by
    intro x hx
    have hxA : x ∈ A := hSub x hx
    have hlt : Nat.nth (· ∈ A) (Nat.count (· ∈ A) x) < Nat.nth (· ∈ A) n := by
      rw [Nat.nth_count hxA]
      exact lt_of_le_of_lt (hBound x hx) hGt
    exact (Nat.nth_lt_nth hInf).mp hlt
  have hInj : Set.InjOn (Nat.count (· ∈ A)) (T : Set ℕ) := by
    intro x hx y hy hEq
    have hxA : x ∈ A := hSub x hx
    have hyA : y ∈ A := hSub y hy
    calc
      x = Nat.nth (· ∈ A) (Nat.count (· ∈ A) x) := (Nat.nth_count hxA).symm
      _ = Nat.nth (· ∈ A) (Nat.count (· ∈ A) y) := by rw [hEq]
      _ = y := Nat.nth_count hyA
  have hImg : T.image (Nat.count (· ∈ A)) ⊆ Finset.range n := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (hCount x hx)
  have hCardLe : T.card ≤ n := by
    calc
      T.card = (T.image (Nat.count (· ∈ A))).card := (Finset.card_image_of_injOn hInj).symm
      _ ≤ (Finset.range n).card := Finset.card_le_card hImg
      _ = n := Finset.card_range n
  omega

/-- Helper: computable recursion `Nat.rec base step` when `step` is computable. -/
theorem computable_nat_rec₁ {α : Type*} [Primcodable α] (base : α) (step : ℕ → α → α)
    (hstep : Computable₂ step) :
    Computable (fun n : ℕ => Nat.rec (motive := fun _ => α) base step n) := by
  have h : Partrec (fun n : ℕ =>
      Nat.rec (motive := fun _ => Part α) (Part.some base)
        (fun y ih => ih.bind fun b => Part.some (step y b)) n) :=
    Partrec.nat_rec Computable.id (Computable.const base).partrec
      (hstep.comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd)).partrec.to₂
  refine h.of_eq_tot fun n => ?_
  induction n with
  | zero => exact Part.mem_some base
  | succ k ih =>
    change step k (Nat.rec (motive := fun _ => α) base step k) ∈
      (Nat.rec (motive := fun _ => Part α) (Part.some base)
        (fun y ih => ih.bind fun b => Part.some (step y b)) k).bind
        (fun b => Part.some (step k b))
    rw [Part.mem_bind_iff]
    exact ⟨Nat.rec (motive := fun _ => α) base step k, ih, Part.mem_some _⟩

/-- **Principal-Enumeration Characterization of Hyperimmunity (Post / Kuznecov–Medvedev–Uspenskii):**
An infinite set `A : Set ℕ` is hyperimmune if and only if no total computable function majorizes
its strictly increasing principal enumeration `Nat.nth (· ∈ A)`. -/
theorem isHyperimmune_iff_not_majorized {A : Set ℕ} (hInf : A.Infinite) :
    IsHyperimmune A ↔ ¬ ∃ g : ℕ → ℕ, Computable g ∧ ∀ n : ℕ, Nat.nth (· ∈ A) n ≤ g n := by
  constructor
  · rintro ⟨_, hNoArr⟩ ⟨g, hgComp, hgMaj⟩
    -- Build strictly increasing bounds `b 0 = 0`, `b (k + 1) = max (b k) (g (b k)) + 1`.
    let b : ℕ → ℕ := Nat.rec 0 fun _ bk => max bk (g bk) + 1
    have hbComp : Computable b := by
      have hStep : Computable₂ (fun (_ : ℕ) (bk : ℕ) => max bk (g bk) + 1) := by
        have hMax : Primrec₂ (max : ℕ → ℕ → ℕ) :=
          Primrec.ite (PrimrecRel.comp Primrec.nat_le Primrec.fst Primrec.snd)
            Primrec.snd Primrec.fst |>.of_eq fun p => by
              simp [max_def]
        exact Primrec.succ.to_comp.comp
          (hMax.to_comp.comp Computable.snd (hgComp.comp Computable.snd))
      exact computable_nat_rec₁ 0 _ hStep
    have hbStep : ∀ k : ℕ, b (k + 1) = max (b k) (g (b k)) + 1 := fun _ => rfl
    have hbStrict : StrictMono b := strictMono_nat_of_lt_succ fun k => by
      rw [hbStep k]
      omega
    have hCodeComp : Computable (fun k : ℕ => 2 ^ b (k + 1) - 2 ^ b k) :=
      Primrec.nat_sub.to_comp.comp
        (primrec_two_pow.to_comp.comp (hbComp.comp Primrec.succ.to_comp))
        (primrec_two_pow.to_comp.comp hbComp)
    have hDecode : ∀ k : ℕ, decodeFinset (2 ^ b (k + 1) - 2 ^ b k) =
        Finset.Ico (b k) (b (k + 1)) := fun k => by
      rw [← finsetCode_Ico (le_of_lt (hbStrict (Nat.lt_succ_self k))), decodeFinset_finsetCode]
    let F : StrongArray := {
      code := fun k => 2 ^ b (k + 1) - 2 ^ b k
      computable := hCodeComp
      pairwiseDisjoint := fun i j hij => by
        rw [hDecode i, hDecode j, Finset.disjoint_left]
        intro x hxi hxj
        simp only [Finset.mem_Ico] at hxi hxj
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hle : b (i + 1) ≤ b j := hbStrict.monotone (Nat.succ_le_of_lt hlt)
          omega
        · have hle : b (j + 1) ≤ b i := hbStrict.monotone (Nat.succ_le_of_lt hgt)
          omega
    }
    apply hNoArr F
    intro k
    refine ⟨Nat.nth (· ∈ A) (b k), ?_, Nat.nth_mem_of_infinite hInf (b k)⟩
    rw [hDecode k, Finset.mem_Ico]
    have hGe : b k ≤ Nat.nth (· ∈ A) (b k) := (Nat.nth_strictMono hInf).id_le (b k)
    have hLe : Nat.nth (· ∈ A) (b k) ≤ g (b k) := hgMaj (b k)
    rw [hbStep k]
    omega
  · intro hNoMaj
    refine ⟨hInf, fun F hHits => hNoMaj ?_⟩
    -- Define `g n := ∑ i ∈ range (n + 1), F.code i` (upper bound on every element of `D_0 ∪ ... ∪ D_n`).
    let g : ℕ → ℕ := Nat.rec (F.code 0) fun i acc => acc + F.code (i + 1)
    have hgComp : Computable g := by
      have hStep : Computable₂ (fun (i : ℕ) (acc : ℕ) => acc + F.code (i + 1)) :=
        Primrec.nat_add.to_comp.comp Computable.snd
          (F.computable.comp (Primrec.succ.to_comp.comp Computable.fst))
      exact computable_nat_rec₁ (F.code 0) _ hStep
    have hgGe : ∀ i n : ℕ, i ≤ n → F.code i ≤ g n := by
      intro i n
      induction n with
      | zero =>
        intro hi
        have : i = 0 := by omega
        subst this
        exact le_rfl
      | succ m ih =>
        intro hi
        change F.code i ≤ g m + F.code (m + 1)
        rcases eq_or_lt_of_le hi with rfl | hlt
        · omega
        · have := ih (Nat.lt_succ_iff.mp hlt)
          omega
    refine ⟨g, hgComp, fun n => ?_⟩
    classical
    choose w hwMem hwA using hHits
    let T : Finset ℕ := (Finset.range (n + 1)).image w
    have hInj : Set.InjOn w (Finset.range (n + 1) : Set ℕ) := by
      intro i _ j _ hEq
      by_contra hne
      have hDisj := F.pairwiseDisjoint i j hne
      exact Finset.disjoint_left.mp hDisj (hwMem i) (hEq ▸ hwMem j)
    have hCard : n < T.card := by
      rw [Finset.card_image_of_injOn hInj, Finset.card_range]
      omega
    refine nth_le_of_finset_subset hInf ?_ ?_ hCard
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hwA i
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hiLe : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hlt : w i < F.code i := lt_of_testBit_eq_true ((mem_decodeFinset_iff _ _).mp (hwMem i))
      exact le_trans (le_of_lt hlt) (hgGe i n hiLe)

/-- Every hyperimmune set is immune. -/
theorem isImmune_of_isHyperimmune {A : Set ℕ} (hHyp : IsHyperimmune A) : IsImmune A := by
  refine ⟨hHyp.1, fun E hERE hSub => ?_⟩
  by_contra hEInf
  obtain ⟨e, rfl⟩ := hERE
  -- Construct a strictly increasing computable sequence `h : ℕ → ℕ` inside `W e ⊆ A`.
  have hNextEx : ∀ b : ℕ, ∃ p : ℕ,
      (phiN (Nat.unpair p).1 e (Nat.unpair p).2).isSome = true ∧ b ≤ (Nat.unpair p).2 := by
    intro b
    have hExists : ∃ x ∈ W e, b ≤ x := by
      by_contra hAll
      push Not at hAll
      exact hEInf ((Finset.range b).finite_toSet.subset fun x hx =>
        Finset.mem_range.mpr (hAll x hx))
    obtain ⟨x, hxW, hbx⟩ := hExists
    obtain ⟨k, hk⟩ := (mem_W_iff_exists_stage e x).mp hxW
    have hk' : (phiN k e x).isSome = true := hk
    exact ⟨Nat.pair k x, by simpa [Nat.unpair_pair] using hk', by simpa [Nat.unpair_pair] using hbx⟩
  let nextEl : ℕ → ℕ := fun b => (Nat.unpair (Nat.find (hNextEx b))).2
  have hNextComp : Computable nextEl := by
    have hPredPrim : PrimrecPred (fun q : ℕ × ℕ =>
        (phiN (Nat.unpair q.2).1 e (Nat.unpair q.2).2).isSome = true ∧
          q.1 ≤ (Nat.unpair q.2).2) := by
      have h1 : PrimrecPred (fun q : ℕ × ℕ =>
          (phiN (Nat.unpair q.2).1 e (Nat.unpair q.2).2).isSome = true) :=
        Primrec.eq.comp
          (Primrec.option_isSome.comp <| primrec_phiN.comp <|
            ((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair (Primrec.const e)).pair
              (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
          (Primrec.const true)
      have h2 : PrimrecPred (fun q : ℕ × ℕ => q.1 ≤ (Nat.unpair q.2).2) :=
        PrimrecRel.comp Primrec.nat_le Primrec.fst
          (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
      exact h1.and h2
    have hFind : Computable (fun b : ℕ => Nat.find (hNextEx b)) :=
      Computable.find hPredPrim.computablePred hNextEx
    exact (Primrec.snd.comp Primrec.unpair).to_comp.comp hFind
  have hNextSpec : ∀ b : ℕ, nextEl b ∈ W e ∧ b ≤ nextEl b := fun b => by
    have h := Nat.find_spec (hNextEx b)
    exact ⟨WStage_subset_W _ e h.1, h.2⟩
  let seq : ℕ → ℕ := Nat.rec (nextEl 0) fun _ prev => nextEl (prev + 1)
  have hSeqComp : Computable seq :=
    computable_nat_rec₁ (nextEl 0) (fun _ prev => nextEl (prev + 1))
      (hNextComp.comp (Primrec.succ.to_comp.comp Computable.snd))
  have hSeqMem : ∀ n : ℕ, seq n ∈ A := fun n => by
    cases n with
    | zero => exact hSub (hNextSpec 0).1
    | succ k => exact hSub (hNextSpec (seq k + 1)).1
  have hSeqStrict : StrictMono seq := strictMono_nat_of_lt_succ fun k => by
    have hge := (hNextSpec (seq k + 1)).2
    change seq k < nextEl (seq k + 1)
    omega
  have hMaj : ∀ n : ℕ, Nat.nth (· ∈ A) n ≤ seq n := fun n => by
    let T : Finset ℕ := (Finset.range (n + 1)).image seq
    have hCard : n < T.card := by
      rw [Finset.card_image_of_injective _ hSeqStrict.injective, Finset.card_range]
      omega
    refine nth_le_of_finset_subset hHyp.1 ?_ ?_ hCard
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hSeqMem i
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hSeqStrict.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  exact ((isHyperimmune_iff_not_majorized hHyp.1).mp hHyp) ⟨seq, hSeqComp, hMaj⟩

/-- Every hypersimple set is simple. -/
theorem isSimple_of_isHypersimple {S : Set ℕ} (hHyp : IsHypersimple S) : IsSimple S :=
  ⟨hHyp.1, isImmune_of_isHyperimmune hHyp.2⟩

/-- No simple set is computable. -/
theorem not_computable_of_isSimple {S : Set ℕ} (hSimp : IsSimple S) :
    ¬ ComputablePred (fun x : ℕ => x ∈ S) := by
  intro hComp
  have hComplRE : IsRE Sᶜ := ((computablePred_iff_isRE_and_compl S).mp hComp).2
  exact hSimp.2.1 (hSimp.2.2 Sᶜ hComplRE subset_rfl)

/-- **Post (1944) Non-`m`-Completeness of Simple Sets:**
No simple set is many-one complete for RE (`¬ ManyOneRed K S`). -/
theorem not_manyOneRed_K_of_isSimple {S : Set ℕ} (hSimp : IsSimple S) :
    ¬ ManyOneRed K S := by
  rintro ⟨f, hfComp, hfEq⟩
  -- For any bitmask `m`, `idx m` is a code whose domain is `{ x | f x ∈ decodeFinset m }`.
  have hPart : Partrec (fun p : ℕ =>
      if (Nat.unpair p).1.testBit (f (Nat.unpair p).2) then Part.some (0 : ℕ) else Part.none) := by
    have hCond : Computable (fun p : ℕ => (Nat.unpair p).1.testBit (f (Nat.unpair p).2)) :=
      primrec₂_testBit.to_comp.comp
        (Primrec.fst.comp Primrec.unpair).to_comp
        (hfComp.comp (Primrec.snd.comp Primrec.unpair).to_comp)
    exact (Partrec.cond hCond (Computable.const (0 : ℕ)).partrec Partrec.none).of_eq fun p => by
      cases (Nat.unpair p).1.testBit (f (Nat.unpair p).2) <;> rfl
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hPart)
  let idx : ℕ → ℕ := fun m => encode (c.curry m)
  have hIdxComp : Computable idx :=
    Primrec.encode.to_comp.comp
      (Code.primrec₂_curry.to_comp.comp (Computable.const c) Computable.id)
  have hWIdx : ∀ m x : ℕ, x ∈ W (idx m) ↔ f x ∈ decodeFinset m := fun m x => by
    simp only [W, idx, Set.mem_ofPred_eq, phi_encode, Code.eval_curry, hc, Nat.unpair_pair,
      mem_decodeFinset_iff]
    cases m.testBit (f x) <;> simp
  -- Iterate `m_0 = 0`, `m_{n+1} = m_n + 2 ^ f (idx m_n)` producing pairwise distinct elements in `Sᶜ`.
  let mask : ℕ → ℕ := Nat.rec 0 fun _ m => 2 ^ (f (idx m)) + m
  have hMaskComp : Computable mask :=
    computable_nat_rec₁ 0 (fun _ m => 2 ^ (f (idx m)) + m)
      (Primrec.nat_add.to_comp.comp
        (primrec_two_pow.to_comp.comp (hfComp.comp (hIdxComp.comp Computable.snd)))
        Computable.snd)
  let enum : ℕ → ℕ := fun n => f (idx (mask n))
  have hEnumComp : Computable enum := hfComp.comp (hIdxComp.comp hMaskComp)
  have hInv : ∀ n : ℕ,
      (∀ x ∈ decodeFinset (mask n), x ∈ Sᶜ) ∧
      (enum n ∈ Sᶜ ∧ enum n ∉ decodeFinset (mask n)) ∧
      (∀ i < n, enum i ∈ decodeFinset (mask n)) := by
    intro n
    induction n with
    | zero =>
      have hSub : W (idx 0) ⊆ Kᶜ := fun x hx => by
        have : f x ∈ decodeFinset 0 := (hWIdx 0 x).mp hx
        simp at this
      have hProd := K_compl_productive hSub
      refine ⟨fun x hx => by simp [mask] at hx, ?_, fun i hi => by omega⟩
      refine ⟨fun hIn => hProd.1 ((hfEq (idx 0)).mpr hIn), fun hMem => ?_⟩
      exact hProd.2 ((hWIdx 0 (idx 0)).mpr hMem)
    | succ k ih =>
      obtain ⟨hMaskSub, ⟨hNewSc, hNewNotMem⟩, hPrevMem⟩ := ih
      have hFalse : (mask k).testBit (enum k) = false := by
        cases h : (mask k).testBit (enum k) with
        | false => rfl
        | true => exact absurd ((mem_decodeFinset_iff _ _).mpr h) hNewNotMem
      have hDecodeNext : ∀ x : ℕ,
          x ∈ decodeFinset (mask (k + 1)) ↔ x = enum k ∨ x ∈ decodeFinset (mask k) := fun x => by
        rw [mem_decodeFinset_iff]
        change (2 ^ enum k + mask k).testBit x = true ↔ _
        rw [testBit_two_pow_add_of_false hFalse x, Bool.or_eq_true, decide_eq_true_eq,
          mem_decodeFinset_iff]
      have hMaskNextSub : ∀ x ∈ decodeFinset (mask (k + 1)), x ∈ Sᶜ := fun x hx => by
        rcases (hDecodeNext x).mp hx with rfl | hOld
        · exact hNewSc
        · exact hMaskSub x hOld
      have hSub : W (idx (mask (k + 1))) ⊆ Kᶜ := fun x hx => by
        have hfx : f x ∈ Sᶜ := hMaskNextSub (f x) ((hWIdx (mask (k + 1)) x).mp hx)
        exact fun hxK => hfx ((hfEq x).mp hxK)
      have hProd := K_compl_productive hSub
      refine ⟨hMaskNextSub, ?_, fun i hi => ?_⟩
      · refine ⟨fun hIn => hProd.1 ((hfEq (idx (mask (k + 1)))).mpr hIn), fun hMem => ?_⟩
        exact hProd.2 ((hWIdx (mask (k + 1)) (idx (mask (k + 1)))).mpr hMem)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact (hDecodeNext _).mpr (Or.inr (hPrevMem i hlt))
        · exact (hDecodeNext _).mpr (Or.inl rfl)
  have hEnumInj : Function.Injective enum := by
    intro i j hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hInv j).2.1.2 (hEq ▸ (hInv j).2.2 i hlt)
    · exact (hInv i).2.1.2 (hEq.symm ▸ (hInv i).2.2 j hgt)
  have hRangeInf : (Set.range enum).Infinite := Set.infinite_range_of_injective hEnumInj
  have hRangeSub : Set.range enum ⊆ Sᶜ := by
    rintro _ ⟨n, rfl⟩
    exact (hInv n).2.1.1
  exact hRangeInf (hSimp.2.2 (Set.range enum) (isRE_range_computable hEnumComp) hRangeSub)

/-! ## Section 5: Flagship Theorem 1 — Post's (1944) Simple Set Construction -/

/-- Partial recursive witness function for Post's simple set: on index `e`, searches for the least
code `p = Nat.pair k x` such that `x ∈ WStage k e` and `2 * e < x`, and outputs `x`. -/
def postWitness (e : ℕ) : Part ℕ :=
  (Nat.rfind fun p : ℕ =>
    Part.some ((phiN (Nat.unpair p).1 e (Nat.unpair p).2).isSome &&
      decide (2 * e < (Nat.unpair p).2))).map fun p => (Nat.unpair p).2

/-- `postWitness` is partial recursive. -/
theorem partrec_postWitness : Partrec postWitness := by
  have hPred : Primrec₂ (fun e p : ℕ =>
      (phiN (Nat.unpair p).1 e (Nat.unpair p).2).isSome &&
        decide (2 * e < (Nat.unpair p).2)) := by
    have h1 : Primrec₂ (fun e p : ℕ => (phiN (Nat.unpair p).1 e (Nat.unpair p).2).isSome) :=
      Primrec.option_isSome.comp <| primrec_phiN.comp <|
        ((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair Primrec.fst).pair
          (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
    have h2 : Primrec₂ (fun e p : ℕ => decide (2 * e < (Nat.unpair p).2)) :=
      (PrimrecRel.comp Primrec.nat_lt
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)
        (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))).decide
    exact Primrec.and.comp h1 h2
  exact (Partrec.rfind hPred.to_comp.partrec.to₂).map
    ((Primrec.snd.comp Primrec.unpair).to_comp.comp Computable.snd)

/-- Every witness `x ∈ postWitness e` lies in `W e` and satisfies `2 * e < x`. -/
theorem postWitness_spec {e x : ℕ} (hx : x ∈ postWitness e) :
    x ∈ W e ∧ 2 * e < x := by
  simp only [postWitness, Part.mem_map_iff] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  have hSpec : ((phiN (Nat.unpair p).1 e (Nat.unpair p).2).isSome &&
      decide (2 * e < (Nat.unpair p).2)) = true :=
    (Part.mem_some_iff.mp (Nat.rfind_spec hp)).symm
  rw [Bool.and_eq_true, decide_eq_true_eq] at hSpec
  exact ⟨WStage_subset_W _ e hSpec.1, hSpec.2⟩

/-- Whenever `W e` contains some element `x > 2 * e`, `postWitness e` halts. -/
theorem postWitness_dom_of_exists {e x : ℕ} (hxW : x ∈ W e) (hgt : 2 * e < x) :
    (postWitness e).Dom := by
  obtain ⟨k, hk⟩ := (mem_W_iff_exists_stage e x).mp hxW
  have hk' : (phiN k e x).isSome = true := hk
  let pred : ℕ →. Bool := fun p =>
    Part.some ((phiN (Nat.unpair p).1 e (Nat.unpair p).2).isSome &&
      decide (2 * e < (Nat.unpair p).2))
  have hDom : (Nat.rfind pred).Dom := by
    rw [Nat.rfind_dom]
    refine ⟨Nat.pair k x, ?_, fun _ => trivial⟩
    rw [Part.mem_some_iff]
    exact Eq.symm (by simp [Nat.unpair_pair, hk', hgt])
  refine Part.dom_iff_mem.mpr ⟨(Nat.unpair ((Nat.rfind pred).get hDom)).2, ?_⟩
  change _ ∈ (Nat.rfind pred).map fun p => (Nat.unpair p).2
  rw [Part.mem_map_iff]
  exact ⟨(Nat.rfind pred).get hDom, Part.get_mem hDom, rfl⟩

/-- **Post's Simple Set (1944):** The range of `postWitness`, collecting at most one element
`x > 2 * e` from each RE set `W e`. -/
def postSimpleSet : Set ℕ :=
  { x : ℕ | ∃ e : ℕ, x ∈ postWitness e }

/-- `postSimpleSet` is recursively enumerable. -/
theorem postSimpleSet_isRE : IsRE postSimpleSet :=
  isRE_range_partrec partrec_postWitness

/-- Density bound: for every `n : ℕ`, at most `n` elements of `{0, ..., 2 * n}` belong to
`postSimpleSet`. -/
theorem postSimpleSet_card_le (n : ℕ) :
    ((Finset.range (2 * n + 1)).filter (fun x =>
      @decide (x ∈ postSimpleSet) (Classical.propDecidable _))).card ≤ n := by
  classical
  let S_n := (Finset.range (2 * n + 1)).filter (fun x =>
    @decide (x ∈ postSimpleSet) (Classical.propDecidable _))
  -- Map each `x ∈ S_n` to a witness index `e < n` with `x ∈ postWitness e`.
  have hEx : ∀ x ∈ S_n, ∃ e < n, x ∈ postWitness e := by
    intro x hx
    simp only [S_n, Finset.mem_filter, Finset.mem_range, decide_eq_true_eq] at hx
    obtain ⟨hLt, ⟨e, he⟩⟩ := hx
    have hgt := (postWitness_spec he).2
    exact ⟨e, by omega, he⟩
  let pick : ℕ → ℕ := fun x =>
    if h : x ∈ S_n then Classical.choose (hEx x h) else 0
  have hInj : Set.InjOn pick (S_n : Set ℕ) := by
    intro x hx y hy hEq
    have hxS : x ∈ S_n := Finset.mem_coe.mp hx
    have hyS : y ∈ S_n := Finset.mem_coe.mp hy
    have hx' : x ∈ postWitness (pick x) := by
      have hp : pick x = Classical.choose (hEx x hxS) := by simp [pick, hxS]
      rw [hp]
      exact (Classical.choose_spec (hEx x hxS)).2
    have hy' : y ∈ postWitness (pick y) := by
      have hp : pick y = Classical.choose (hEx y hyS) := by simp [pick, hyS]
      rw [hp]
      exact (Classical.choose_spec (hEx y hyS)).2
    rw [hEq] at hx'
    exact Part.mem_unique hx' hy'
  have hImg : S_n.image pick ⊆ Finset.range n := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    have hp : pick x = Classical.choose (hEx x hx) := by simp [pick, hx]
    rw [hp, Finset.mem_range]
    exact (Classical.choose_spec (hEx x hx)).1
  calc
    S_n.card = (S_n.image pick).card := (Finset.card_image_of_injOn hInj).symm
    _ ≤ (Finset.range n).card := Finset.card_le_card hImg
    _ = n := Finset.card_range n

/-- The complement of `postSimpleSet` is infinite (at least `n + 1` elements in `[0, 2 * n]`). -/
theorem postSimpleSet_compl_infinite : postSimpleSetᶜ.Infinite := by
  classical
  intro hFin
  let N := hFin.toFinset.card
  let A := (Finset.range (2 * N + 1)).filter (fun x =>
    @decide (x ∈ postSimpleSet) (Classical.propDecidable _))
  let B := (Finset.range (2 * N + 1)).filter (fun x =>
    !(@decide (x ∈ postSimpleSet) (Classical.propDecidable _)))
  have hDisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Finset.mem_filter, Bool.not_eq_true'] at hxA hxB
    rw [hxA.2] at hxB
    exact Bool.noConfusion hxB.2
  have hUnion : A ∪ B = Finset.range (2 * N + 1) := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Bool.not_eq_true']
    cases @decide (x ∈ postSimpleSet) (Classical.propDecidable _) <;> simp
  have hPart : A.card + B.card = 2 * N + 1 := by
    rw [← Finset.card_union_of_disjoint hDisj, hUnion, Finset.card_range]
  have hA : A.card ≤ N := postSimpleSet_card_le N
  have hBSub : B ⊆ hFin.toFinset := by
    intro x hx
    simp only [B, Finset.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hx
    exact hFin.mem_toFinset.mpr hx.2
  have hB : B.card ≤ N := Finset.card_le_card hBSub
  omega

/-- `postSimpleSet` intersects every infinite RE set. -/
theorem postSimpleSet_meets_infinite_re {E : Set ℕ} (hRE : IsRE E) (hInf : E.Infinite) :
    (E ∩ postSimpleSet).Nonempty := by
  obtain ⟨e, rfl⟩ := hRE
  have hExists : ∃ x ∈ W e, 2 * e < x := by
    by_contra hAll
    push Not at hAll
    exact hInf ((Finset.range (2 * e + 1)).finite_toSet.subset fun x hx =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hAll x hx)))
  obtain ⟨x, hxW, hgt⟩ := hExists
  have hDom := postWitness_dom_of_exists hxW hgt
  let y := (postWitness e).get hDom
  have hyMem : y ∈ postWitness e := Part.get_mem hDom
  exact ⟨y, (postWitness_spec hyMem).1, ⟨e, hyMem⟩⟩

/-- **Flagship Theorem 1 (Post 1944 Simple Set Theorem):** `postSimpleSet` is simple. -/
theorem postSimpleSet_isSimple : IsSimple postSimpleSet :=
  (isSimple_iff postSimpleSet).mpr
    ⟨postSimpleSet_isRE, postSimpleSet_compl_infinite, fun _ hRE hInf =>
      postSimpleSet_meets_infinite_re hRE hInf⟩

/-- **Strict Three-Way Separation on RE Sets (Post 1944):**
`postSimpleSet` is RE, non-computable, and strictly below `K` under many-one reducibility
(`postSimpleSet ≤_m K` yet `¬ (K ≤_m postSimpleSet)`), while `∅` is computable and strictly
below `postSimpleSet` under `≤_m`. -/
theorem post1944_simple_set_separation :
    IsSimple postSimpleSet ∧
    ¬ ComputablePred (fun x : ℕ => x ∈ postSimpleSet) ∧
    ManyOneRed postSimpleSet K ∧
    ¬ ManyOneRed K postSimpleSet ∧
    (IsRE (∅ : Set ℕ) ∧ ComputablePred (fun x : ℕ => x ∈ (∅ : Set ℕ)) ∧
      ¬ ManyOneRed postSimpleSet (∅ : Set ℕ)) := by
  refine ⟨postSimpleSet_isSimple, not_computable_of_isSimple postSimpleSet_isSimple,
    K_manyOne_complete postSimpleSet_isRE, not_manyOneRed_K_of_isSimple postSimpleSet_isSimple, ?_⟩
  have hEmptyComp : ComputablePred (fun x : ℕ => x ∈ (∅ : Set ℕ)) :=
    computablePred_of_finite Set.finite_empty
  refine ⟨isRE_of_computablePred hEmptyComp, hEmptyComp, fun hRed => ?_⟩
  exact not_computable_of_isSimple postSimpleSet_isSimple (hRed.computable_of hEmptyComp)

end PNP.Dekker54
