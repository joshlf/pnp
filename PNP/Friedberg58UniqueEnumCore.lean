/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.Halting
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic

/-!
# Friedberg (1958) Theorem III: Duplication-Free Enumeration of All RE Sets

This module establishes the self-contained computability foundation over Mathlib's
`Nat.Partrec.Code` and formalizes **Theorem III** of:

- **Richard M. Friedberg**, *Three theorems on recursive enumeration. I. Decomposition.
  II. Maximal set. III. Enumeration without duplication*, Journal of Symbolic Logic
  23(3):309–316 (1958), `doi:10.2307/2964290`.

## Main Components

1. **Computability foundation (`Section 1`):**
   Concrete Gödel numbering `phi e`, `W e`, bounded stage approximations `phiN k e x`,
   `WStageBool e s x`, and `WStage e s` with soundness, completeness, monotonicity, and the
   strict input bound `x < s`; `IsRE`, Post's theorem (`computablePred_iff_isRE_and_compl`),
   the diagonal halting set `K`, and uniformly RE families `REFam`.
2. **Rogers' padding lemma vs. injective numberings (`Section 2`):**
   Constructive `Primrec` padding function `padIndex e k` for the standard Gödel numbering `W`
   (`W_hasSelfPadding`), contrasted with the impossibility of self-padding
   (`not_hasSelfPadding_of_injective`) and the impossibility of any computable translation from
   `W` into an injective RE numbering (`no_computable_translation_W_to_injective`).
3. **Friedberg Theorem III (`Section 3`):**
   Constructive follower-displacement enumeration `friedbergEnum : ℕ → ℕ →. ℕ` and its induced
   uniformly RE family `friedbergSet : ℕ → Set ℕ`, proved to be:
   - uniformly recursively enumerable (`friedbergSet_reFam`, `partrec₂_friedbergEnum`),
   - surjective onto all RE sets (`friedbergSet_surjective`), and
   - strictly injective / duplication-free (`friedbergSet_injective`).
   Combined with Section 2, this yields `friedberg58_theorem_iii_and_non_acceptable`:
   Friedberg numberings exist and are strictly non-isomorphic to standard Gödel numberings.
-/

namespace PNP.Friedberg58

open Encodable Denumerable
open Nat.Partrec (Code)

/-! ## Section 1: Self-Contained Computability Foundation -/

/-- Decodes a natural number `e` into its `Nat.Partrec.Code`. -/
def decodeCode (e : ℕ) : Code :=
  Code.ofNatCode e

/-- Encoding followed by `decodeCode` recovers the original `Nat.Partrec.Code`. -/
@[simp]
theorem decodeCode_encode (c : Code) : decodeCode (encode c) = c := by
  change ofNat Code (encode c) = c
  exact ofNat_encode c

/-- `decodeCode` followed by encoding recovers the original index. -/
@[simp]
theorem encode_decodeCode (e : ℕ) : encode (decodeCode e) = e := by
  change encode (ofNat Code e) = e
  exact encode_ofNat (α := Code) e

/-- Decoding natural-number indices to `Nat.Partrec.Code` is primitive recursive. -/
theorem primrec_decodeCode : Primrec decodeCode :=
  Primrec.ofNat Code

/-- The `e`-th partial recursive function `φ_e : ℕ →. ℕ`. -/
def phi (e : ℕ) : ℕ →. ℕ :=
  (decodeCode e).eval

/-- Evaluating `phi` on an encoded code coincides with `Code.eval`. -/
@[simp]
theorem phi_encode (c : Code) : phi (encode c) = c.eval := by
  simp [phi]

/-- The universal binary evaluation `(e, x) ↦ phi e x` is partial recursive. -/
theorem partrec₂_phi : Partrec₂ phi :=
  Code.eval_part.comp (primrec_decodeCode.to_comp.comp Computable.fst) Computable.snd

/-- Every fixed index `e` defines a partial recursive function `phi e`. -/
theorem partrec_phi (e : ℕ) : Partrec (phi e) :=
  partrec₂_phi.comp (Computable.const e) Computable.id

/-- Every partial recursive function `ℕ →. ℕ` has a natural-number Gödel index. -/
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

/-- Every computable predicate on `ℕ` defines an RE set. -/
theorem isRE_of_computablePred {S : Set ℕ} (hS : ComputablePred (fun x : ℕ => x ∈ S)) :
    IsRE S :=
  (isRE_iff_rePred S).mpr hS.to_re

/-- Post's theorem: a set is computable iff both it and its complement are RE. -/
theorem computablePred_iff_isRE_and_compl (S : Set ℕ) :
    ComputablePred (fun x : ℕ => x ∈ S) ↔ IsRE S ∧ IsRE Sᶜ := by
  rw [ComputablePred.computable_iff_re_compl_re', isRE_iff_rePred, isRE_iff_rePred]
  rfl

/-- `k`-step bounded evaluation of index `e` on input `x` via `Nat.Partrec.Code.evaln`. -/
def phiN (k e x : ℕ) : Option ℕ :=
  Code.evaln k (decodeCode e) x

/-- Bounded evaluation `phiN` is primitive recursive in `((k, e), x)`. -/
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

/-- Any input halting within `k` steps satisfies `x < k`. -/
theorem phiN_bound {k e x y : ℕ} (h : y ∈ phiN k e x) : x < k :=
  Code.evaln_bound h

/-- Boolean stage-`s` membership test for `W_e`: true iff `phiN s e x` halts. -/
def WStageBool (e s x : ℕ) : Bool :=
  (phiN s e x).isSome

/-- `WStageBool` is primitive recursive in `((e, s), x)`. -/
theorem primrec_WStageBool : Primrec fun p : (ℕ × ℕ) × ℕ => WStageBool p.1.1 p.1.2 p.2 :=
  Primrec.option_isSome.comp <|
    primrec_phiN.comp <|
      ((Primrec.snd.comp Primrec.fst).pair (Primrec.fst.comp Primrec.fst)).pair Primrec.snd

/-- Stage-`s` finite approximation `W_{e, s}` of `W e`. -/
def WStage (e s : ℕ) : Set ℕ :=
  { x : ℕ | WStageBool e s x = true }

/-- Membership in `WStage e s` is `WStageBool e s x = true`. -/
@[simp]
theorem mem_WStage_iff (e s x : ℕ) : x ∈ WStage e s ↔ WStageBool e s x = true :=
  Iff.rfl

/-- `WStageBool` is monotone in the stage `s`. -/
theorem WStageBool_mono {e s₁ s₂ x : ℕ} (hs : s₁ ≤ s₂) (h : WStageBool e s₁ x = true) :
    WStageBool e s₂ x = true := by
  rw [WStageBool, Option.isSome_iff_exists] at h ⊢
  obtain ⟨y, hy⟩ := h
  exact ⟨y, phiN_mono hs hy⟩

/-- `WStage` is monotone in `s`. -/
theorem WStage_mono {e s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) : WStage e s₁ ⊆ WStage e s₂ :=
  fun _ hx => WStageBool_mono hs hx

/-- Every element of `WStage e s` belongs to `W e`. -/
theorem WStage_subset_W (e s : ℕ) : WStage e s ⊆ W e := by
  intro x hx
  rw [mem_WStage_iff, WStageBool, Option.isSome_iff_exists] at hx
  obtain ⟨y, hy⟩ := hx
  exact Part.dom_iff_mem.mpr ⟨y, phiN_sound hy⟩

/-- Every element of `WStageBool e s x = true` satisfies the strict bound `x < s`. -/
theorem WStageBool_bound {e s x : ℕ} (h : WStageBool e s x = true) : x < s := by
  rw [WStageBool, Option.isSome_iff_exists] at h
  obtain ⟨y, hy⟩ := h
  exact phiN_bound hy

/-- At stage `s`, `WStageBool e s s` is always `false`. -/
@[simp]
theorem WStageBool_self_false (e s : ℕ) : WStageBool e s s = false := by
  cases h : WStageBool e s s
  · rfl
  · exact absurd (WStageBool_bound h) (Nat.lt_irrefl s)

/-- `x ∈ W e` iff `x ∈ WStage e s` for some stage `s`. -/
theorem mem_W_iff_exists_WStage (e x : ℕ) : x ∈ W e ↔ ∃ s, WStageBool e s x = true := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hx
    obtain ⟨s, hs⟩ := phiN_complete.mp hy
    exact ⟨s, by rw [WStageBool, Option.isSome_iff_exists]; exact ⟨y, hs⟩⟩
  · rintro ⟨s, hs⟩
    exact WStage_subset_W e s hs

/-- Partial-function view of a binary Boolean predicate `pred` for `Nat.rfind`. -/
def boolSearchPFun (pred : ℕ → ℕ → Bool) (n : ℕ) : ℕ →. Bool :=
  fun s => Part.some (pred n s)

/-- `Nat.rfind` over any computable binary Boolean predicate is partial recursive. -/
theorem partrec_rfind_bool {pred : ℕ → ℕ → Bool}
    (hpred : Computable fun p : ℕ × ℕ => pred p.1 p.2) :
    Partrec (fun n : ℕ => Nat.rfind (boolSearchPFun pred n)) :=
  Partrec.rfind hpred.partrec

/-- Domain characterization of `Nat.rfind (boolSearchPFun pred n)`. -/
theorem rfind_boolSearchPFun_dom (pred : ℕ → ℕ → Bool) (n : ℕ) :
    (Nat.rfind (boolSearchPFun pred n)).Dom ↔ ∃ s : ℕ, pred n s = true := by
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨s, hs, _⟩
    exact ⟨s, by simpa [boolSearchPFun, Part.mem_some_iff] using hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, by simpa [boolSearchPFun, Part.mem_some_iff] using hs, fun _ => trivial⟩

/-- Any set of the form `{ x | ∃ s, pred x s = true }` with computable `pred` is RE. -/
theorem isRE_of_exists_computable_bool {pred : ℕ → ℕ → Bool}
    (hpred : Computable fun p : ℕ × ℕ => pred p.1 p.2) :
    IsRE { x : ℕ | ∃ s : ℕ, pred x s = true } := by
  rw [isRE_iff_rePred]
  exact (partrec_rfind_bool hpred).dom_re.of_eq (rfind_boolSearchPFun_dom pred)

/-- Existential projection over a computable binary predicate yields an RE set. -/
theorem isRE_exists_of_computablePred {P : ℕ → ℕ → Prop}
    (hP : ComputablePred fun p : ℕ × ℕ => P p.1 p.2) :
    IsRE { x : ℕ | ∃ s : ℕ, P x s } := by
  obtain ⟨f, hf, hEq⟩ := ComputablePred.computable_iff.mp hP
  have hSet : { x : ℕ | ∃ s : ℕ, P x s } = { x : ℕ | ∃ s : ℕ, f (x, s) = true } := by
    ext x
    constructor <;> rintro ⟨s, hs⟩
    · refine ⟨s, ?_⟩
      have h1 : P x s = (f (x, s) = true) := congrFun hEq (x, s)
      exact h1 ▸ hs
    · refine ⟨s, ?_⟩
      have h1 : P x s = (f (x, s) = true) := congrFun hEq (x, s)
      exact h1.symm ▸ hs
  rw [hSet]
  exact isRE_of_exists_computable_bool hf

/-- Every finite subset of `ℕ` is computable. -/
theorem computablePred_of_finite {F : Set ℕ} (hF : F.Finite) :
    ComputablePred (fun x : ℕ => x ∈ F) := by
  classical
  let l : List ℕ := hF.toFinset.toList
  have hComp : Computable (fun x : ℕ => decide (x ∈ l)) := by
    have hP : Primrec (fun x : ℕ => l.foldl (fun acc y => acc || decide (x = y)) false) :=
      Primrec.list_foldl (Primrec.const l) (Primrec.const false) <|
        (Primrec.or.comp (Primrec.fst.comp Primrec.snd)
          ((Primrec.eq.comp Primrec.fst (Primrec.snd.comp Primrec.snd)).decide)).to₂
    refine hP.to_comp.of_eq fun x => ?_
    have hFold : ∀ (xs : List ℕ) (b : Bool),
        xs.foldl (fun acc y => acc || decide (x = y)) b = (b || decide (x ∈ xs)) := by
      intro xs
      induction xs with
      | nil => intro b; simp
      | cons a tl ih =>
        intro b
        rw [List.foldl_cons, ih]
        by_cases hxa : x = a <;> by_cases hxt : x ∈ tl <;> simp [hxa, hxt]
    simp [hFold]
  refine ComputablePred.computable_iff.mpr ⟨fun x => decide (x ∈ l), hComp, ?_⟩
  funext x
  simp [l]

/-- The union of two RE sets is RE. -/
theorem isRE_union {A B : Set ℕ} (hA : IsRE A) (hB : IsRE B) : IsRE (A ∪ B) := by
  obtain ⟨eA, rfl⟩ := hA
  obtain ⟨eB, rfl⟩ := hB
  have hPred : Computable fun p : ℕ × ℕ => WStageBool eA p.2 p.1 || WStageBool eB p.2 p.1 :=
    (Primrec.or.comp
      (primrec_WStageBool.comp (((Primrec.const eA).pair Primrec.snd).pair Primrec.fst))
      (primrec_WStageBool.comp (((Primrec.const eB).pair Primrec.snd).pair Primrec.fst))).to_comp
  have hEq : W eA ∪ W eB = { x : ℕ | ∃ s : ℕ, (WStageBool eA s x || WStageBool eB s x) = true } := by
    ext x
    simp only [Set.mem_union, mem_W_iff_exists_WStage, Set.mem_ofPred_eq, Bool.or_eq_true]
    constructor
    · rintro (⟨s, hs⟩ | ⟨s, hs⟩)
      · exact ⟨s, Or.inl hs⟩
      · exact ⟨s, Or.inr hs⟩
    · rintro ⟨s, hs | hs⟩
      · exact Or.inl ⟨s, hs⟩
      · exact Or.inr ⟨s, hs⟩
  rw [hEq]
  exact isRE_of_exists_computable_bool hPred

/-- The intersection of two RE sets is RE. -/
theorem isRE_inter {A B : Set ℕ} (hA : IsRE A) (hB : IsRE B) : IsRE (A ∩ B) := by
  obtain ⟨eA, rfl⟩ := hA
  obtain ⟨eB, rfl⟩ := hB
  have hPred : Computable fun p : ℕ × ℕ => WStageBool eA p.2 p.1 && WStageBool eB p.2 p.1 :=
    (Primrec.and.comp
      (primrec_WStageBool.comp (((Primrec.const eA).pair Primrec.snd).pair Primrec.fst))
      (primrec_WStageBool.comp (((Primrec.const eB).pair Primrec.snd).pair Primrec.fst))).to_comp
  have hEq : W eA ∩ W eB = { x : ℕ | ∃ s : ℕ, (WStageBool eA s x && WStageBool eB s x) = true } := by
    ext x
    simp only [Set.mem_inter_iff, mem_W_iff_exists_WStage, Set.mem_ofPred_eq, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩
      exact ⟨max s₁ s₂, WStageBool_mono (le_max_left _ _) hs₁,
        WStageBool_mono (le_max_right _ _) hs₂⟩
    · rintro ⟨s, h₁, h₂⟩
      exact ⟨⟨s, h₁⟩, ⟨s, h₂⟩⟩
  rw [hEq]
  exact isRE_of_exists_computable_bool hPred

/-- Removing a finite set from an RE set preserves recursive enumerability. -/
theorem isRE_sdiff_finite {A F : Set ℕ} (hA : IsRE A) (hF : F.Finite) : IsRE (A \ F) :=
  isRE_inter hA (isRE_of_computablePred (computablePred_of_finite hF).not)

/-- The empty set is RE. -/
theorem isRE_empty : IsRE (∅ : Set ℕ) :=
  isRE_of_computablePred (computablePred_of_finite Set.finite_empty)

/-- The universal set `Set.univ` is RE. -/
theorem isRE_univ : IsRE (Set.univ : Set ℕ) :=
  isRE_of_computablePred <|
    ComputablePred.computable_iff.mpr ⟨fun _ => true, Computable.const true, funext fun _ => by simp⟩

/-- Every singleton `{a}` is RE. -/
theorem isRE_singleton (a : ℕ) : IsRE ({a} : Set ℕ) :=
  isRE_of_computablePred (computablePred_of_finite (Set.finite_singleton a))

/-- The diagonal halting set `K := { e : ℕ | e ∈ W e }`. -/
def K : Set ℕ :=
  { e : ℕ | e ∈ W e }

/-- Membership in `K` is self-halting. -/
@[simp]
theorem mem_K_iff (e : ℕ) : e ∈ K ↔ (phi e e).Dom :=
  Iff.rfl

/-- `K` is recursively enumerable. -/
theorem K_isRE : IsRE K := by
  rw [isRE_iff_rePred]
  exact (partrec₂_phi.comp Computable.id Computable.id).dom_re

/-- The complement `Kᶜ` is not recursively enumerable. -/
theorem K_compl_not_isRE : ¬ IsRE Kᶜ := by
  rintro ⟨e, he⟩
  have hMem : e ∈ Kᶜ ↔ e ∈ W e := by
    have := Set.ext_iff.mp he e
    exact this.symm
  simp only [Set.mem_compl_iff, mem_K_iff, mem_W_iff] at hMem
  exact not_iff_self hMem

/-- The diagonal halting set `K` is not computable. -/
theorem K_not_computable : ¬ ComputablePred (fun e : ℕ => e ∈ K) := by
  intro hComp
  exact K_compl_not_isRE ((computablePred_iff_isRE_and_compl K).mp hComp).2

/-- A uniformly recursively enumerable family of sets `F : ℕ → Set ℕ` is given by the
domains of a binary partial recursive function `g : ℕ → ℕ →. ℕ`. -/
def REFam (F : ℕ → Set ℕ) : Prop :=
  ∃ g : ℕ → ℕ →. ℕ, Partrec₂ g ∧ ∀ i x, x ∈ F i ↔ (g i x).Dom

/-- Every member of a uniformly RE family is individually RE. -/
theorem REFam.isRE {F : ℕ → Set ℕ} (hF : REFam F) (i : ℕ) : IsRE (F i) := by
  obtain ⟨g, hg, hEq⟩ := hF
  rw [isRE_iff_rePred]
  exact (hg.comp (Computable.const i) Computable.id).dom_re.of_eq fun x => (hEq i x).symm

/-- The standard Gödel numbering `W` is a uniformly RE family. -/
theorem reFam_W : REFam W :=
  ⟨phi, partrec₂_phi, fun _ _ => Iff.rfl⟩

/-- Any family `F i = { x | ∃ s, pred ((i, s), x) = true }` with computable `pred` is
uniformly RE (`REFam F`). -/
theorem reFam_of_exists_computable_bool {pred : ℕ → ℕ → ℕ → Bool}
    (hpred : Computable fun p : (ℕ × ℕ) × ℕ => pred p.1.1 p.1.2 p.2) :
    REFam (fun i => { x : ℕ | ∃ s : ℕ, pred i s x = true }) := by
  let pfun : ℕ → ℕ →. Bool := fun n s => Part.some (pred n.unpair.1 s n.unpair.2)
  have hBool : Computable fun q : ℕ × ℕ => pred q.1.unpair.1 q.2 q.1.unpair.2 :=
    hpred.comp <|
      (((Primrec.fst.comp Primrec.unpair).to_comp.comp Computable.fst).pair Computable.snd).pair
        ((Primrec.snd.comp Primrec.unpair).to_comp.comp Computable.fst)
  have hPartNat : Partrec (fun n : ℕ => Nat.rfind (pfun n)) :=
    Partrec.rfind hBool.partrec
  refine ⟨fun i x => Nat.rfind (pfun (Nat.pair i x)),
    hPartNat.comp Primrec₂.natPair.to_comp, ?_⟩
  intro i x
  change (∃ s : ℕ, pred i s x = true) ↔ (Nat.rfind (pfun (Nat.pair i x))).Dom
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, by simpa [pfun, Nat.unpair_pair, Part.mem_some_iff] using hs, fun _ => trivial⟩
  · rintro ⟨s, hs, _⟩
    exact ⟨s, by simpa [pfun, Nat.unpair_pair, Part.mem_some_iff] using hs⟩

/-- A **Friedberg numbering** is a uniformly RE family `F : ℕ → Set ℕ` that enumerates
every RE set **exactly once** (surjective onto all RE sets and injective). -/
def IsFriedbergNumbering (F : ℕ → Set ℕ) : Prop :=
  REFam F ∧ (∀ A : Set ℕ, IsRE A → ∃ i : ℕ, F i = A) ∧ Function.Injective F

/-! ## Section 2: Rogers' Padding Lemma vs. Injective Numberings -/

/-- Wraps a `Nat.Partrec.Code` in `k` identity compositions without altering its semantics. -/
def padCode : ℕ → Code → Code
  | 0, c => c
  | k + 1, c => Code.comp Code.id (padCode k c)

/-- Padding a code preserves its partial evaluation identically. -/
@[simp]
theorem eval_padCode (k : ℕ) (c : Code) : (padCode k c).eval = c.eval := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    simp only [padCode, Code.eval, ih]
    change (c.eval x).bind Code.id.eval = c.eval x
    have hId : Code.id.eval = Part.some := funext Code.eval_id
    rw [hId, Part.bind_some_right]

/-- Composing on the left with `Code.id` strictly increases `encodeCode`. -/
theorem encode_comp_id_gt (c : Code) : encode c < encode (Code.comp Code.id c) := by
  change Code.encodeCode c < Code.encodeCode (Code.comp Code.id c)
  simp only [Code.encodeCode]
  have hle : Code.encodeCode c ≤ Nat.pair (Code.encodeCode Code.id) (Code.encodeCode c) :=
    Nat.right_le_pair _ _
  omega

/-- `padCode` strictly increases `encode` with `k`. -/
theorem encode_padCode_strictMono (c : Code) : StrictMono fun k => encode (padCode k c) :=
  strictMono_nat_of_lt_succ fun k => encode_comp_id_gt (padCode k c)

/-- Constructive Rogers padding function on natural-number Gödel indices. -/
def padIndex (e k : ℕ) : ℕ :=
  encode (padCode k (decodeCode e))

/-- `padIndex` is primitive recursive. -/
theorem primrec_padIndex : Primrec fun p : ℕ × ℕ => padIndex p.1 p.2 := by
  have hStep : Primrec₂ fun (_ : ℕ × ℕ) (p : ℕ × Code) => Code.comp Code.id p.2 :=
    (Code.primrec₂_comp.comp (Primrec.const Code.id) (Primrec.snd.comp Primrec.snd)).to₂
  have hPad : Primrec fun p : ℕ × ℕ => padCode p.2 (decodeCode p.1) := by
    have hRec := Primrec.nat_rec' Primrec.snd (primrec_decodeCode.comp Primrec.fst) hStep
    refine hRec.of_eq fun p => ?_
    induction p.2 with
    | zero => rfl
    | succ k ih => simpa [padCode] using congrArg (Code.comp Code.id) ih
  exact Primrec.encode.comp hPad

/-- Padding an index preserves its RE set `W`. -/
@[simp]
theorem W_padIndex (e k : ℕ) : W (padIndex e k) = W e := by
  ext x
  simp [W, padIndex, phi]

/-- For every fixed `e`, `k ↦ padIndex e k` is strictly increasing (hence injective). -/
theorem padIndex_strictMono (e : ℕ) : StrictMono (padIndex e) :=
  encode_padCode_strictMono (decodeCode e)

/-- **Rogers' Padding Lemma for `W`:** every RE index `e` admits a computable strictly
increasing sequence of equivalent indices `padIndex e k`. -/
theorem rogers_padding_W :
    ∃ p : ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ => p q.1 q.2) ∧
      (∀ e, StrictMono (p e)) ∧ ∀ e k, W (p e k) = W e :=
  ⟨padIndex, primrec_padIndex.to_comp, padIndex_strictMono, W_padIndex⟩

/-- A numbering `F : ℕ → Set ℕ` admits computable self-padding if some computable
fixed-point-free map `p : ℕ → ℕ` preserves all sets `F (p e) = F e`. -/
def HasSelfPadding (F : ℕ → Set ℕ) : Prop :=
  ∃ p : ℕ → ℕ, Computable p ∧ ∀ e : ℕ, p e ≠ e ∧ F (p e) = F e

/-- The standard Gödel numbering `W` admits computable self-padding. -/
theorem W_hasSelfPadding : HasSelfPadding W := by
  refine ⟨fun e => padIndex e 1,
    primrec_padIndex.to_comp.comp (Computable.id.pair (Computable.const 1)), fun e => ?_⟩
  refine ⟨?_, W_padIndex e 1⟩
  have hlt : padIndex e 0 < padIndex e 1 := padIndex_strictMono e Nat.zero_lt_one
  have h0 : padIndex e 0 = e := by simp [padIndex, padCode]
  exact ne_of_gt (by simpa [h0] using hlt)

/-- No injective numbering can support self-padding. -/
theorem not_hasSelfPadding_of_injective {F : ℕ → Set ℕ} (hInj : Function.Injective F) :
    ¬ HasSelfPadding F := by
  rintro ⟨p, _, hp⟩
  exact (hp 0).1 (hInj (hp 0).2)

/-- `Code.const` is primitive recursive. -/
theorem primrec_codeConst : Primrec Code.const := by
  have hRec : Primrec (Nat.rec Code.zero fun _ c => Code.comp Code.succ c) :=
    Primrec.nat_rec₁ Code.zero
      (Code.primrec₂_comp.comp (Primrec.const Code.succ) Primrec.snd).to₂
  refine hRec.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [Code.const, ih]

/-- Evaluating `Code.const n` always returns `n`. -/
@[simp]
theorem eval_codeConst (n x : ℕ) : (Code.const n).eval x = Part.some n :=
  Code.eval_const n x

/-- Emptiness of `W e` is undecidable (reduces `Kᶜ` via constant-input composition). -/
theorem W_eq_empty_not_computable : ¬ ComputablePred (fun e : ℕ => W e = ∅) := by
  intro hEmp
  let r : ℕ → ℕ := fun x => encode (Code.comp (decodeCode x) (Code.const x))
  have hrComp : Computable r :=
    (Primrec.encode.comp
      (Code.primrec₂_comp.comp primrec_decodeCode primrec_codeConst)).to_comp
  have hrSpec : ∀ x : ℕ, W (r x) = ∅ ↔ x ∉ K := by
    intro x
    have hEval : ∀ y : ℕ, phi (r x) y = phi x x := by
      intro y
      simp only [r, phi, decodeCode_encode, Code.eval, Code.eval_const]
      exact Part.bind_some x (decodeCode x).eval
    constructor
    · intro hW hxK
      have h0 : (0 : ℕ) ∈ W (r x) := by
        rw [mem_W_iff, hEval 0]
        exact hxK
      rw [hW] at h0
      exact Set.notMem_empty 0 h0
    · intro hxNotK
      ext y
      simp only [mem_W_iff, hEval y, Set.mem_empty_iff_false, iff_false]
      exact hxNotK
  obtain ⟨f, hfComp, hfEq⟩ := ComputablePred.computable_iff.mp hEmp
  have hKCompl : ComputablePred (fun x : ℕ => x ∉ K) := by
    refine ComputablePred.computable_iff.mpr ⟨fun x => f (r x), hfComp.comp hrComp, ?_⟩
    funext x
    have h1 : (W (r x) = ∅) = (f (r x) = true) := congrFun hfEq (r x)
    exact propext ((hrSpec x).symm.trans (by rw [h1]))
  exact K_not_computable (hKCompl.not.of_eq fun x => by simp)

/-- **Non-acceptability of Friedberg numberings:** no injective numbering `F : ℕ → Set ℕ`
admits *any* computable translation `t : ℕ → ℕ` from the standard Gödel numbering `W`
satisfying `∀ e, W e = F (t e)`. In particular, no Friedberg numbering is computably
isomorphic to `W`. -/
theorem no_computable_translation_W_to_injective {F : ℕ → Set ℕ}
    (hInj : Function.Injective F) :
    ¬ ∃ t : ℕ → ℕ, Computable t ∧ ∀ e : ℕ, W e = F (t e) := by
  rintro ⟨t, htComp, htEq⟩
  obtain ⟨e0, he0⟩ := isRE_empty
  have hDec : ComputablePred (fun e : ℕ => W e = ∅) := by
    refine ComputablePred.computable_iff.mpr
      ⟨fun e => decide (t e = t e0),
        ((Primrec.eq.comp Primrec.fst Primrec.snd).decide.to_comp.comp
          (htComp.pair (Computable.const (t e0)))), ?_⟩
    funext e
    simp only [decide_eq_true_eq]
    refine propext ?_
    rw [htEq e, ← he0, htEq e0]
    exact ⟨fun h => hInj h, fun h => by rw [h]⟩
  exact W_eq_empty_not_computable hDec

/-! ## Section 3: Friedberg (1958) Theorem III — Follower-Displacement Construction -/

/-- Entry type in the stage-`s` state table of Friedberg's Theorem III enumeration:
- tag `0`: dedicated index for `Set.univ` (`((0, 0), (0, 0))`),
- tag `1`: active follower of `W e` with forbidden element `g` and agreement threshold `t`
  (`((1, e), (g, t))`),
- tag `2`: permanently displaced finite initial segment `{ x | x < m }` (`((2, m), (0, 0))`). -/
abbrev Entry : Type := (ℕ × ℕ) × (ℕ × ℕ)

/-- Constructor for the dedicated `Set.univ` entry at index `0`. -/
def mkAllNat : Entry := ((0, 0), (0, 0))

/-- Constructor for an active follower of `W e` with forbidden element `g` and threshold `t`. -/
def mkFollower (e g t : ℕ) : Entry := ((1, e), (g, t))

/-- Constructor for a permanently displaced initial segment `{ x | x < m }`. -/
def mkSegment (m : ℕ) : Entry := ((2, m), (0, 0))

/-- Checks whether `WStageBool e₁ s` and `WStageBool e₂ s` agree on `[0, t]`. -/
def agreeWOn (e₁ e₂ s t : ℕ) : Bool :=
  (List.range (t + 1)).foldl
    (fun acc x => acc && (WStageBool e₁ s x == WStageBool e₂ s x)) true

/-- Specification of `agreeWOn`. -/
theorem agreeWOn_eq_true_iff (e₁ e₂ s t : ℕ) :
    agreeWOn e₁ e₂ s t = true ↔ ∀ x ≤ t, WStageBool e₁ s x = WStageBool e₂ s x := by
  have hGen : ∀ (xs : List ℕ) (b : Bool),
      xs.foldl (fun acc x => acc && (WStageBool e₁ s x == WStageBool e₂ s x)) b = true ↔
        b = true ∧ ∀ x ∈ xs, WStageBool e₁ s x = WStageBool e₂ s x := by
    intro xs
    induction xs with
    | nil => intro b; simp
    | cons a tl ih =>
      intro b
      simp only [List.foldl_cons, ih, Bool.and_eq_true, beq_iff_eq, List.mem_cons,
        forall_eq_or_imp, and_assoc]
  rw [agreeWOn, hGen]
  simp only [true_and, List.mem_range, Nat.lt_succ_iff]

/-- `agreeWOn` is primitive recursive. -/
theorem primrec_agreeWOn :
    Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) => agreeWOn p.1.1 p.1.2 p.2.1 p.2.2 := by
  unfold agreeWOn
  have hStep : Primrec₂ fun (p : (ℕ × ℕ) × (ℕ × ℕ)) (q : Bool × ℕ) =>
      q.1 && (WStageBool p.1.1 p.2.1 q.2 == WStageBool p.1.2 p.2.1 q.2) := by
    have he1 : Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (Bool × ℕ) => q.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have he2 : Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (Bool × ℕ) => q.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hs : Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (Bool × ℕ) => q.1.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hacc : Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (Bool × ℕ) => q.2.1 :=
      Primrec.fst.comp Primrec.snd
    have hx : Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (Bool × ℕ) => q.2.2 :=
      Primrec.snd.comp Primrec.snd
    have hw1 : Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (Bool × ℕ) =>
        WStageBool q.1.1.1 q.1.2.1 q.2.2 :=
      primrec_WStageBool.comp ((he1.pair hs).pair hx)
    have hw2 : Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (Bool × ℕ) =>
        WStageBool q.1.1.2 q.1.2.1 q.2.2 :=
      primrec_WStageBool.comp ((he2.pair hs).pair hx)
    have hBody : Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (Bool × ℕ) =>
        q.2.1 && (WStageBool q.1.1.1 q.1.2.1 q.2.2 == WStageBool q.1.1.2 q.1.2.1 q.2.2) :=
      (Primrec.and.comp hacc (Primrec.eq.comp hw1 hw2).decide).of_eq fun q => by
        cases WStageBool q.1.1.1 q.1.2.1 q.2.2 <;> cases WStageBool q.1.1.2 q.1.2.1 q.2.2 <;> rfl
    exact hBody.to₂
  exact Primrec.list_foldl
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.const true) hStep

/-- Checks whether the initial segment `{ x | x < m }` and `WStageBool e s` agree on `[0, t]`. -/
def agreeSegOn (m e s t : ℕ) : Bool :=
  (List.range (t + 1)).foldl
    (fun acc x => acc && (decide (x < m) == WStageBool e s x)) true

/-- Specification of `agreeSegOn`. -/
theorem agreeSegOn_eq_true_iff (m e s t : ℕ) :
    agreeSegOn m e s t = true ↔ ∀ x ≤ t, decide (x < m) = WStageBool e s x := by
  have hGen : ∀ (xs : List ℕ) (b : Bool),
      xs.foldl (fun acc x => acc && (decide (x < m) == WStageBool e s x)) b = true ↔
        b = true ∧ ∀ x ∈ xs, decide (x < m) = WStageBool e s x := by
    intro xs
    induction xs with
    | nil => intro b; simp
    | cons a tl ih =>
      intro b
      simp only [List.foldl_cons, ih, Bool.and_eq_true, beq_iff_eq, List.mem_cons,
        forall_eq_or_imp, and_assoc]
  rw [agreeSegOn, hGen]
  simp only [true_and, List.mem_range, Nat.lt_succ_iff]

/-- `agreeSegOn` is primitive recursive. -/
theorem primrec_agreeSegOn :
    Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) => agreeSegOn p.1.1 p.1.2 p.2.1 p.2.2 := by
  unfold agreeSegOn
  have hStep : Primrec₂ fun (p : (ℕ × ℕ) × (ℕ × ℕ)) (q : Bool × ℕ) =>
      q.1 && (decide (q.2 < p.1.1) == WStageBool p.1.2 p.2.1 q.2) := by
    have hm : Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (Bool × ℕ) => q.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have he : Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (Bool × ℕ) => q.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hs : Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (Bool × ℕ) => q.1.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hacc : Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (Bool × ℕ) => q.2.1 :=
      Primrec.fst.comp Primrec.snd
    have hx : Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (Bool × ℕ) => q.2.2 :=
      Primrec.snd.comp Primrec.snd
    have hlt : Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (Bool × ℕ) => decide (q.2.2 < q.1.1.1) :=
      (PrimrecRel.comp Primrec.nat_lt hx hm).decide
    have hw : Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (Bool × ℕ) =>
        WStageBool q.1.1.2 q.1.2.1 q.2.2 :=
      primrec_WStageBool.comp ((he.pair hs).pair hx)
    have hBody : Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (Bool × ℕ) =>
        q.2.1 && (decide (q.2.2 < q.1.1.1) == WStageBool q.1.1.2 q.1.2.1 q.2.2) :=
      (Primrec.and.comp hacc (Primrec.eq.comp hlt hw).decide).of_eq fun q => by
        cases decide (q.2.2 < q.1.1.1) <;> cases WStageBool q.1.1.2 q.1.2.1 q.2.2 <;> rfl
    exact hBody.to₂
  exact Primrec.list_foldl
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.const true) hStep

/-- Displacement test for a follower `(e, g, t)` at stage `s` against snapshot `snap`:
fires iff (D1) `g ∈ W_{e, s}`, or (D2a) some higher-priority `e' < e` agrees with `W_{e, s}`
on `[0, t]`, or (D2b) some existing displaced segment `I_m` in `snap` agrees with `W_{e, s}`
on `[0, t]`. -/
def shouldDisplace (snap : List Entry) (s e g t : ℕ) : Bool :=
  WStageBool e s g ||
  (List.range e).foldl (fun acc e' => acc || agreeWOn e' e s t) false ||
  snap.foldl (fun acc u => acc || (decide (u.1.1 = 2) && agreeSegOn u.1.2 e s t)) false

/-- Exact logical specification of `shouldDisplace`. -/
theorem shouldDisplace_eq_true_iff (snap : List Entry) (s e g t : ℕ) :
    shouldDisplace snap s e g t = true ↔
      WStageBool e s g = true ∨
      (∃ e' < e, ∀ x ≤ t, WStageBool e' s x = WStageBool e s x) ∨
      (∃ u ∈ snap, u.1.1 = 2 ∧ ∀ x ≤ t, decide (x < u.1.2) = WStageBool e s x) := by
  have hA : ∀ (xs : List ℕ) (b : Bool),
      xs.foldl (fun acc e' => acc || agreeWOn e' e s t) b = true ↔
        b = true ∨ ∃ e' ∈ xs, agreeWOn e' e s t = true := by
    intro xs
    induction xs with
    | nil => intro b; simp
    | cons a tl ih =>
      intro b
      simp only [List.foldl_cons, ih, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp, or_assoc]
  have hB : ∀ (xs : List Entry) (b : Bool),
      xs.foldl (fun acc u => acc || (decide (u.1.1 = 2) && agreeSegOn u.1.2 e s t)) b = true ↔
        b = true ∨ ∃ u ∈ xs, u.1.1 = 2 ∧ agreeSegOn u.1.2 e s t = true := by
    intro xs
    induction xs with
    | nil => intro b; simp
    | cons a tl ih =>
      intro b
      simp only [List.foldl_cons, ih, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        List.mem_cons, exists_eq_or_imp, or_assoc]
  simp only [shouldDisplace, Bool.or_eq_true, hA, hB, List.mem_range,
    agreeWOn_eq_true_iff, agreeSegOn_eq_true_iff, Bool.false_eq_true, false_or, or_assoc]

/-- `shouldDisplace` is primitive recursive. -/
theorem primrec_shouldDisplace :
    Primrec fun p : (List Entry × ℕ) × (ℕ × ℕ × ℕ) =>
      shouldDisplace p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold shouldDisplace
  have hSnap : Primrec fun p : (List Entry × ℕ) × (ℕ × ℕ × ℕ) => p.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hS : Primrec fun p : (List Entry × ℕ) × (ℕ × ℕ × ℕ) => p.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hE : Primrec fun p : (List Entry × ℕ) × (ℕ × ℕ × ℕ) => p.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hG : Primrec fun p : (List Entry × ℕ) × (ℕ × ℕ × ℕ) => p.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hT : Primrec fun p : (List Entry × ℕ) × (ℕ × ℕ × ℕ) => p.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hD1 : Primrec fun p : (List Entry × ℕ) × (ℕ × ℕ × ℕ) =>
      WStageBool p.2.1 p.1.2 p.2.2.1 :=
    primrec_WStageBool.comp ((hE.pair hS).pair hG)
  have hD2a : Primrec fun p : (List Entry × ℕ) × (ℕ × ℕ × ℕ) =>
      (List.range p.2.1).foldl (fun acc e' => acc || agreeWOn e' p.2.1 p.1.2 p.2.2.2) false := by
    have hStep : Primrec₂ fun (p : (List Entry × ℕ) × (ℕ × ℕ × ℕ)) (q : Bool × ℕ) =>
        q.1 || agreeWOn q.2 p.2.1 p.1.2 p.2.2.2 := by
      have hp := Primrec.fst (α := (List Entry × ℕ) × (ℕ × ℕ × ℕ)) (β := Bool × ℕ)
      have hacc := Primrec.fst.comp (Primrec.snd (α := (List Entry × ℕ) × (ℕ × ℕ × ℕ)) (β := Bool × ℕ))
      have he' := Primrec.snd.comp (Primrec.snd (α := (List Entry × ℕ) × (ℕ × ℕ × ℕ)) (β := Bool × ℕ))
      exact (Primrec.or.comp hacc
        (primrec_agreeWOn.comp ((he'.pair (hE.comp hp)).pair ((hS.comp hp).pair (hT.comp hp))))).to₂
    exact Primrec.list_foldl (Primrec.list_range.comp hE) (Primrec.const false) hStep
  have hD2b : Primrec fun p : (List Entry × ℕ) × (ℕ × ℕ × ℕ) =>
      p.1.1.foldl (fun acc u => acc || (decide (u.1.1 = 2) && agreeSegOn u.1.2 p.2.1 p.1.2 p.2.2.2))
        false := by
    have hStep : Primrec₂ fun (p : (List Entry × ℕ) × (ℕ × ℕ × ℕ)) (q : Bool × Entry) =>
        q.1 || (decide (q.2.1.1 = 2) && agreeSegOn q.2.1.2 p.2.1 p.1.2 p.2.2.2) := by
      have hp := Primrec.fst (α := (List Entry × ℕ) × (ℕ × ℕ × ℕ)) (β := Bool × Entry)
      have hacc := Primrec.fst.comp
        (Primrec.snd (α := (List Entry × ℕ) × (ℕ × ℕ × ℕ)) (β := Bool × Entry))
      have hu := Primrec.snd.comp
        (Primrec.snd (α := (List Entry × ℕ) × (ℕ × ℕ × ℕ)) (β := Bool × Entry))
      have hTag : Primrec fun q : ((List Entry × ℕ) × (ℕ × ℕ × ℕ)) × (Bool × Entry) =>
          decide (q.2.2.1.1 = 2) :=
        (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp hu)) (Primrec.const 2)).decide
      have hAgr := primrec_agreeSegOn.comp
        (((Primrec.snd.comp (Primrec.fst.comp hu)).pair (hE.comp hp)).pair
          ((hS.comp hp).pair (hT.comp hp)))
      exact (Primrec.or.comp hacc (Primrec.and.comp hTag hAgr)).to₂
    exact Primrec.list_foldl hSnap (Primrec.const false) hStep
  exact Primrec.or.comp (Primrec.or.comp hD1 hD2a) hD2b

/-- Single-entry displacement step for `displacePass`. -/
def displaceOne (snap : List Entry) (s : ℕ) (acc : List Entry × ℕ) (u : Entry) :
    List Entry × ℕ :=
  if u.1.1 = 1 ∧ shouldDisplace snap s u.1.2 u.2.1 u.2.2 = true then
    let m := max acc.2 s
    (acc.1 ++ [mkSegment m], m + 1)
  else
    (acc.1 ++ [u], acc.2)

/-- Displacement pass over all existing entries at stage `s`, returning the updated list
and incremented `nextSeg` counter. -/
def displacePass (snap : List Entry) (s nextSeg : ℕ) : List Entry × ℕ :=
  snap.foldl (displaceOne snap s) ([], nextSeg)

/-- `displacePass` is primitive recursive. -/
theorem primrec_displacePass :
    Primrec fun p : (List Entry × ℕ) × ℕ => displacePass p.1.1 p.1.2 p.2 := by
  unfold displacePass
  have hStep : Primrec₂ fun (p : (List Entry × ℕ) × ℕ) (q : (List Entry × ℕ) × Entry) =>
      displaceOne p.1.1 p.1.2 q.1 q.2 := by
    have hp := Primrec.fst (α := (List Entry × ℕ) × ℕ) (β := (List Entry × ℕ) × Entry)
    have hSnap : Primrec fun q : ((List Entry × ℕ) × ℕ) × ((List Entry × ℕ) × Entry) => q.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp hp)
    have hS : Primrec fun q : ((List Entry × ℕ) × ℕ) × ((List Entry × ℕ) × Entry) => q.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp hp)
    have hAccL : Primrec fun q : ((List Entry × ℕ) × ℕ) × ((List Entry × ℕ) × Entry) => q.2.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have hAccSeg : Primrec fun q : ((List Entry × ℕ) × ℕ) × ((List Entry × ℕ) × Entry) => q.2.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have hU : Primrec fun q : ((List Entry × ℕ) × ℕ) × ((List Entry × ℕ) × Entry) => q.2.2 :=
      Primrec.snd.comp Primrec.snd
    have hCond : PrimrecPred fun q : ((List Entry × ℕ) × ℕ) × ((List Entry × ℕ) × Entry) =>
        q.2.2.1.1 = 1 ∧ shouldDisplace q.1.1.1 q.1.1.2 q.2.2.1.2 q.2.2.2.1 q.2.2.2.2 = true := by
      have h1 : Primrec fun q : ((List Entry × ℕ) × ℕ) × ((List Entry × ℕ) × Entry) =>
          decide (q.2.2.1.1 = 1) :=
        (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp hU)) (Primrec.const 1)).decide
      have h2 : Primrec fun q : ((List Entry × ℕ) × ℕ) × ((List Entry × ℕ) × Entry) =>
          shouldDisplace q.1.1.1 q.1.1.2 q.2.2.1.2 q.2.2.2.1 q.2.2.2.2 :=
        primrec_shouldDisplace.comp
          ((hSnap.pair hS).pair
            ((Primrec.snd.comp (Primrec.fst.comp hU)).pair
              ((Primrec.fst.comp (Primrec.snd.comp hU)).pair
                (Primrec.snd.comp (Primrec.snd.comp hU)))))
      refine ⟨inferInstance, (Primrec.and.comp h1 h2).of_eq fun q => ?_⟩
      simp
    have hMax : Primrec fun q : ((List Entry × ℕ) × ℕ) × ((List Entry × ℕ) × Entry) =>
        max q.2.1.2 q.1.1.2 :=
      Primrec.ite (PrimrecRel.comp Primrec.nat_le hAccSeg hS) hS hAccSeg |>.of_eq fun q => by
        by_cases h : q.2.1.2 ≤ q.1.1.2 <;> simp [h, Nat.le_of_not_ge]
    have hMkSeg : Primrec fun q : ((List Entry × ℕ) × ℕ) × ((List Entry × ℕ) × Entry) =>
        mkSegment (max q.2.1.2 q.1.1.2) :=
      ((Primrec.const 2).pair hMax).pair (Primrec.const (0, 0))
    have hThen : Primrec fun q : ((List Entry × ℕ) × ℕ) × ((List Entry × ℕ) × Entry) =>
        (q.2.1.1 ++ [mkSegment (max q.2.1.2 q.1.1.2)], max q.2.1.2 q.1.1.2 + 1) :=
      (Primrec.list_concat.comp hAccL hMkSeg).pair (Primrec.succ.comp hMax)
    have hElse : Primrec fun q : ((List Entry × ℕ) × ℕ) × ((List Entry × ℕ) × Entry) =>
        (q.2.1.1 ++ [q.2.2], q.2.1.2) :=
      (Primrec.list_concat.comp hAccL hU).pair hAccSeg
    exact ((Primrec.ite hCond hThen hElse).of_eq fun _ => rfl).to₂
  exact Primrec.list_foldl (Primrec.fst.comp Primrec.fst)
    ((Primrec.const ([] : List Entry)).pair Primrec.snd) hStep

/-- The least natural number not in `WStage e s` (always `≤ s`). -/
def firstMissing (e s : ℕ) : ℕ :=
  (List.range s).foldr (fun x acc => if WStageBool e s x then acc else x) s

/-- Helper specification for `firstMissing` over `List.range j` with fallback `d ≥ j`. -/
private theorem firstMissing_range (e s : ℕ) :
    ∀ (j d : ℕ), j ≤ d → WStageBool e s d = false →
      (∀ y, j ≤ y → y < d → WStageBool e s y = true) →
      let m := (List.range j).foldr (fun x acc => if WStageBool e s x then acc else x) d
      m ≤ d ∧ WStageBool e s m = false ∧ ∀ x < m, WStageBool e s x = true := by
  intro j
  induction j with
  | zero =>
    intro d _ hd hall
    exact ⟨le_rfl, hd, fun x hx => hall x (Nat.zero_le x) hx⟩
  | succ r ih =>
    intro d hjd hd hall
    rw [List.range_succ, List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil]
    cases hr : WStageBool e s r
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := ih r le_rfl hr (fun _ hy1 hy2 => by omega)
      exact ⟨le_trans h1 (Nat.le_of_succ_le hjd), h2, h3⟩
    · simp only [↓reduceIte]
      refine ih d (Nat.le_of_succ_le hjd) hd fun y hy1 hy2 => ?_
      by_cases hyr : y = r
      · subst hyr; exact hr
      · exact hall y (by omega) hy2

/-- `firstMissing e s` is the exact least natural number not in `WStage e s`. -/
theorem firstMissing_spec (e s : ℕ) :
    firstMissing e s ≤ s ∧
    WStageBool e s (firstMissing e s) = false ∧
    ∀ x < firstMissing e s, WStageBool e s x = true :=
  firstMissing_range e s s s le_rfl (WStageBool_self_false e s) (fun _ h1 h2 => by omega)

/-- `firstMissing` is primitive recursive. -/
theorem primrec_firstMissing : Primrec fun p : ℕ × ℕ => firstMissing p.1 p.2 := by
  unfold firstMissing
  have hStep : Primrec₂ fun (p : ℕ × ℕ) (q : ℕ × ℕ) =>
      if WStageBool p.1 p.2 q.1 then q.2 else q.1 := by
    have hp := Primrec.fst (α := ℕ × ℕ) (β := ℕ × ℕ)
    have hx := Primrec.fst.comp (Primrec.snd (α := ℕ × ℕ) (β := ℕ × ℕ))
    have hacc := Primrec.snd.comp (Primrec.snd (α := ℕ × ℕ) (β := ℕ × ℕ))
    have hCond : PrimrecPred fun q : (ℕ × ℕ) × (ℕ × ℕ) => WStageBool q.1.1 q.1.2 q.2.1 = true :=
      ⟨inferInstance, (primrec_WStageBool.comp (hp.pair hx)).of_eq fun _ => by simp⟩
    have hBody : Primrec fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
        if WStageBool q.1.1 q.1.2 q.2.1 then q.2.2 else q.2.1 :=
      (Primrec.ite hCond hacc hx).of_eq fun q => by
        cases h : WStageBool q.1.1 q.1.2 q.2.1 <;> simp
    exact hBody.to₂
  exact Primrec.list_foldr (Primrec.list_range.comp Primrec.snd) Primrec.snd hStep

/-- Tests whether list `L` contains an active follower for `e`. -/
def hasActiveFollower (L : List Entry) (e : ℕ) : Bool :=
  L.foldl (fun acc u => acc || (decide (u.1.1 = 1) && decide (u.1.2 = e))) false

/-- Exact specification of `hasActiveFollower`. -/
theorem hasActiveFollower_eq_true_iff (L : List Entry) (e : ℕ) :
    hasActiveFollower L e = true ↔ ∃ u ∈ L, u.1.1 = 1 ∧ u.1.2 = e := by
  have hGen : ∀ (xs : List Entry) (b : Bool),
      xs.foldl (fun acc u => acc || (decide (u.1.1 = 1) && decide (u.1.2 = e))) b = true ↔
        b = true ∨ ∃ u ∈ xs, u.1.1 = 1 ∧ u.1.2 = e := by
    intro xs
    induction xs with
    | nil => intro b; simp
    | cons a tl ih =>
      intro b
      simp only [List.foldl_cons, ih, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        List.mem_cons, exists_eq_or_imp, or_assoc]
  rw [hasActiveFollower, hGen]
  simp

/-- `hasActiveFollower` is primitive recursive. -/
theorem primrec_hasActiveFollower : Primrec fun p : List Entry × ℕ => hasActiveFollower p.1 p.2 := by
  unfold hasActiveFollower
  have hStep : Primrec₂ fun (p : List Entry × ℕ) (q : Bool × Entry) =>
      q.1 || (decide (q.2.1.1 = 1) && decide (q.2.1.2 = p.2)) := by
    have he := Primrec.snd.comp (Primrec.fst (α := List Entry × ℕ) (β := Bool × Entry))
    have hacc := Primrec.fst.comp (Primrec.snd (α := List Entry × ℕ) (β := Bool × Entry))
    have hu := Primrec.snd.comp (Primrec.snd (α := List Entry × ℕ) (β := Bool × Entry))
    have h1 := (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp hu)) (Primrec.const 1)).decide
    have h2 := (Primrec.eq.comp (Primrec.snd.comp (Primrec.fst.comp hu)) he).decide
    exact (Primrec.or.comp hacc (Primrec.and.comp h1 h2)).to₂
  exact Primrec.list_foldl Primrec.fst (Primrec.const false) hStep

/-- Allocation pass at stage `s`: ensures every `e ≤ s` has an active follower. -/
def allocPass (L : List Entry) (s : ℕ) : List Entry :=
  (List.range (s + 1)).foldl
    (fun acc e => if hasActiveFollower acc e then acc
      else acc ++ [mkFollower e (firstMissing e s) s])
    L

/-- `allocPass` is primitive recursive. -/
theorem primrec_allocPass : Primrec fun p : List Entry × ℕ => allocPass p.1 p.2 := by
  unfold allocPass
  have hStep : Primrec₂ fun (p : List Entry × ℕ) (q : List Entry × ℕ) =>
      if hasActiveFollower q.1 q.2 then q.1
      else q.1 ++ [mkFollower q.2 (firstMissing q.2 p.2) p.2] := by
    have hs := Primrec.snd.comp (Primrec.fst (α := List Entry × ℕ) (β := List Entry × ℕ))
    have hacc := Primrec.fst.comp (Primrec.snd (α := List Entry × ℕ) (β := List Entry × ℕ))
    have he := Primrec.snd.comp (Primrec.snd (α := List Entry × ℕ) (β := List Entry × ℕ))
    have hCond : PrimrecPred fun q : (List Entry × ℕ) × (List Entry × ℕ) =>
        hasActiveFollower q.2.1 q.2.2 = true :=
      ⟨inferInstance, (primrec_hasActiveFollower.comp (hacc.pair he)).of_eq fun _ => by simp⟩
    have hNew : Primrec fun q : (List Entry × ℕ) × (List Entry × ℕ) =>
        mkFollower q.2.2 (firstMissing q.2.2 q.1.2) q.1.2 :=
      ((Primrec.const 1).pair he).pair ((primrec_firstMissing.comp (he.pair hs)).pair hs)
    have hBody : Primrec fun q : (List Entry × ℕ) × (List Entry × ℕ) =>
        if hasActiveFollower q.2.1 q.2.2 then q.2.1
        else q.2.1 ++ [mkFollower q.2.2 (firstMissing q.2.2 q.1.2) q.1.2] :=
      (Primrec.ite hCond hacc (Primrec.list_concat.comp hacc hNew)).of_eq fun q => by
        cases h : hasActiveFollower q.2.1 q.2.2 <;> simp
    exact hBody.to₂
  exact Primrec.list_foldl (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) Primrec.fst hStep

/-- Single stage transition of Friedberg's Theorem III construction. -/
def friedbergStep (s : ℕ) (st : List Entry × ℕ) : List Entry × ℕ :=
  let d := displacePass st.1 s st.2
  (allocPass d.1 s, d.2)

/-- Stage-`s` state `(entries, nextSeg)` of Friedberg's Theorem III construction. -/
def friedbergState : ℕ → List Entry × ℕ
  | 0 => ([mkAllNat], 0)
  | s + 1 => friedbergStep s (friedbergState s)

/-- `friedbergState` is primitive recursive in the stage `s`. -/
theorem primrec_friedbergState : Primrec friedbergState := by
  have hStep : Primrec₂ fun s (st : List Entry × ℕ) => friedbergStep s st := by
    unfold friedbergStep
    have hD : Primrec fun p : ℕ × (List Entry × ℕ) => displacePass p.2.1 p.1 p.2.2 :=
      primrec_displacePass.comp
        (((Primrec.fst.comp Primrec.snd).pair Primrec.fst).pair (Primrec.snd.comp Primrec.snd))
    exact (primrec_allocPass.comp ((Primrec.fst.comp hD).pair Primrec.fst)).pair
      (Primrec.snd.comp hD)
  have hRec : Primrec (Nat.rec ([mkAllNat], 0) friedbergStep) :=
    Primrec.nat_rec₁ ([mkAllNat], 0) hStep
  refine hRec.of_eq fun s => ?_
  induction s with
  | zero => rfl
  | succ s ih => simp [friedbergState, ih]

/-- Stage-`s` Boolean membership predicate for the `i`-th Friedberg set. -/
def friedbergStageBool (i s x : ℕ) : Bool :=
  match (friedbergState (s + 1)).1[i]? with
  | none => false
  | some u =>
      if u.1.1 = 0 then decide (x < s)
      else if u.1.1 = 1 then WStageBool u.1.2 s x && decide (x ≠ u.2.1)
      else if u.1.1 = 2 then decide (x < u.1.2)
      else false

/-- `friedbergStageBool` is primitive recursive in `((i, s), x)`. -/
theorem primrec_friedbergStageBool :
    Primrec fun p : (ℕ × ℕ) × ℕ => friedbergStageBool p.1.1 p.1.2 p.2 := by
  unfold friedbergStageBool
  have hi : Primrec fun p : (ℕ × ℕ) × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
  have hs : Primrec fun p : (ℕ × ℕ) × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
  have hx : Primrec fun p : (ℕ × ℕ) × ℕ => p.2 := Primrec.snd
  have hOpt : Primrec fun p : (ℕ × ℕ) × ℕ => (friedbergState (p.1.2 + 1)).1[p.1.1]? :=
    Primrec.list_getElem?.comp (Primrec.fst.comp (primrec_friedbergState.comp (Primrec.succ.comp hs))) hi
  refine (Primrec.option_casesOn hOpt (Primrec.const false) ?_).of_eq fun p => by
    cases (friedbergState (p.1.2 + 1)).1[p.1.1]? <;> rfl
  have hp := Primrec.fst (α := (ℕ × ℕ) × ℕ) (β := Entry)
  have hu := Primrec.snd (α := (ℕ × ℕ) × ℕ) (β := Entry)
  have hTag := Primrec.fst.comp (Primrec.fst.comp hu)
  have hArg1 := Primrec.snd.comp (Primrec.fst.comp hu)
  have hArg2 := Primrec.fst.comp (Primrec.snd.comp hu)
  have h0 : PrimrecPred fun q : ((ℕ × ℕ) × ℕ) × Entry => q.2.1.1 = 0 :=
    Primrec.eq.comp hTag (Primrec.const 0)
  have h1 : PrimrecPred fun q : ((ℕ × ℕ) × ℕ) × Entry => q.2.1.1 = 1 :=
    Primrec.eq.comp hTag (Primrec.const 1)
  have h2 : PrimrecPred fun q : ((ℕ × ℕ) × ℕ) × Entry => q.2.1.1 = 2 :=
    Primrec.eq.comp hTag (Primrec.const 2)
  have hB0 : Primrec fun q : ((ℕ × ℕ) × ℕ) × Entry => decide (q.1.2 < q.1.1.2) :=
    (PrimrecRel.comp Primrec.nat_lt (hx.comp hp) (hs.comp hp)).decide
  have hB1 : Primrec fun q : ((ℕ × ℕ) × ℕ) × Entry =>
      WStageBool q.2.1.2 q.1.1.2 q.1.2 && decide (q.1.2 ≠ q.2.2.1) :=
    Primrec.and.comp
      (primrec_WStageBool.comp ((hArg1.pair (hs.comp hp)).pair (hx.comp hp)))
      ((Primrec.not.comp (Primrec.eq.comp (hx.comp hp) hArg2).decide).of_eq fun q => by simp)
  have hB2 : Primrec fun q : ((ℕ × ℕ) × ℕ) × Entry => decide (q.1.2 < q.2.1.2) :=
    (PrimrecRel.comp Primrec.nat_lt (hx.comp hp) hArg1).decide
  exact (Primrec.ite h0 hB0 (Primrec.ite h1 hB1 (Primrec.ite h2 hB2 (Primrec.const false)))).to₂

/-- Binary `Nat.rfind` over a 3-argument stage Boolean predicate `f i s x`. -/
def rfindStageBool (f : ℕ → ℕ → ℕ → Bool) (i x : ℕ) : Part ℕ :=
  Nat.rfind (boolSearchPFun (fun n s => f n.unpair.1 s n.unpair.2) (Nat.pair i x))

/-- Reindexes a 3-argument `Primrec` Boolean predicate by pairing `(i, x)` into `n = Nat.pair i x`. -/
theorem primrec_unpair_stage_bool {f : ℕ → ℕ → ℕ → Bool}
    (hf : Primrec fun p : (ℕ × ℕ) × ℕ => f p.1.1 p.1.2 p.2) :
    Primrec fun q : ℕ × ℕ => f q.1.unpair.1 q.2 q.1.unpair.2 :=
  hf.comp <|
    (((Primrec.fst.comp Primrec.unpair).comp Primrec.fst).pair Primrec.snd).pair
      ((Primrec.snd.comp Primrec.unpair).comp Primrec.fst)

/-- `rfindStageBool f` is `Partrec₂` for any 3-argument `Primrec` Boolean predicate `f`. -/
theorem partrec₂_rfindStageBool {f : ℕ → ℕ → ℕ → Bool}
    (hf : Primrec fun p : (ℕ × ℕ) × ℕ => f p.1.1 p.1.2 p.2) :
    Partrec₂ (rfindStageBool f) :=
  (partrec_rfind_bool (primrec_unpair_stage_bool hf).to_comp).comp Primrec₂.natPair.to_comp

/-- The constructive partial recursive universal function for Friedberg's duplication-free
enumeration of all RE sets. -/
abbrev friedbergEnum : ℕ → ℕ →. ℕ :=
  rfindStageBool friedbergStageBool

/-- The `i`-th RE set in Friedberg's duplication-free enumeration. -/
def friedbergSet (i : ℕ) : Set ℕ :=
  { x : ℕ | ∃ s : ℕ, friedbergStageBool i s x = true }

/-- `friedbergEnum` is binary partial recursive (`Partrec₂`). -/
theorem partrec₂_friedbergEnum : Partrec₂ friedbergEnum :=
  partrec₂_rfindStageBool primrec_friedbergStageBool

/-- `friedbergSet i` is the halting domain of `friedbergEnum i`. -/
theorem mem_friedbergSet_iff_dom (i x : ℕ) :
    x ∈ friedbergSet i ↔ (friedbergEnum i x).Dom := by
  rw [friedbergEnum, rfindStageBool, rfind_boolSearchPFun_dom]
  simp [friedbergSet, Nat.unpair_pair]

/-- `friedbergSet` is a uniformly RE family (`REFam friedbergSet`). -/
theorem friedbergSet_reFam : REFam friedbergSet :=
  ⟨friedbergEnum, partrec₂_friedbergEnum, mem_friedbergSet_iff_dom⟩

/-! ### Structural Invariants of `friedbergState` -/

/-- Fold invariant for `displaceOne`: characterizes list length, entry transitions,
`nextSeg` monotonicity, and freshness/uniqueness of segment bounds. -/
private theorem displaceOne_foldl_inv (snap : List Entry) (s : ℕ) :
    ∀ (xs accL : List Entry) (curSeg : ℕ),
      (∀ u ∈ accL, u.1.1 = 2 → u.1.2 < curSeg) →
      (∀ i j, i < accL.length → j < accL.length → i ≠ j →
        ∀ u v, accL[i]? = some u → accL[j]? = some v → u.1.1 = 2 → v.1.1 = 2 →
        u.1.2 ≠ v.1.2) →
      (∀ u ∈ xs, u.1.1 = 2 → u.1.2 < curSeg) →
      (∀ i j, i < xs.length → j < xs.length → i ≠ j →
        ∀ u v, xs[i]? = some u → xs[j]? = some v → u.1.1 = 2 → v.1.1 = 2 →
        u.1.2 ≠ v.1.2) →
      (∀ u ∈ accL, ∀ v ∈ xs, u.1.1 = 2 → v.1.1 = 2 → u.1.2 ≠ v.1.2) →
      let res := xs.foldl (displaceOne snap s) (accL, curSeg)
      res.1.length = accL.length + xs.length ∧
      curSeg ≤ res.2 ∧
      (∀ i < accL.length, res.1[i]? = accL[i]?) ∧
      (∀ k < xs.length, ∀ u, xs[k]? = some u →
        (u.1.1 = 1 ∧ shouldDisplace snap s u.1.2 u.2.1 u.2.2 = true →
          ∃ m, curSeg ≤ m ∧ s ≤ m ∧ m < res.2 ∧ res.1[accL.length + k]? = some (mkSegment m)) ∧
        (¬ (u.1.1 = 1 ∧ shouldDisplace snap s u.1.2 u.2.1 u.2.2 = true) →
          res.1[accL.length + k]? = some u)) ∧
      (∀ u ∈ res.1, u.1.1 = 2 → u.1.2 < res.2) ∧
      (∀ i j, i < res.1.length → j < res.1.length → i ≠ j →
        ∀ u v, res.1[i]? = some u → res.1[j]? = some v → u.1.1 = 2 → v.1.1 = 2 →
        u.1.2 ≠ v.1.2) := by
  intro xs
  induction xs with
  | nil =>
    intro accL curSeg hAccLt hAccUniq _ _ _
    refine ⟨by simp, le_rfl, fun _ _ => rfl, fun k hk => by simp at hk, hAccLt, hAccUniq⟩
  | cons hd tl ih =>
    intro accL curSeg hAccLt hAccUniq hXsLt hXsUniq hDisj
    simp only [List.foldl_cons]
    have hTlLt : ∀ u ∈ tl, u.1.1 = 2 → u.1.2 < curSeg :=
      fun u hu => hXsLt u (List.mem_cons_of_mem hd hu)
    have hTlUniq : ∀ i j, i < tl.length → j < tl.length → i ≠ j →
        ∀ u v, tl[i]? = some u → tl[j]? = some v → u.1.1 = 2 → v.1.1 = 2 → u.1.2 ≠ v.1.2 := by
      intro i j hi hj hne u v hu hv hu2 hv2
      exact hXsUniq (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
        (by omega) u v (by simpa using hu) (by simpa using hv) hu2 hv2
    by_cases hDisp : hd.1.1 = 1 ∧ shouldDisplace snap s hd.1.2 hd.2.1 hd.2.2 = true
    · set m := max curSeg s with hmDef
      have hm1 : curSeg ≤ m := le_max_left _ _
      have hm2 : s ≤ m := le_max_right _ _
      have hOne : displaceOne snap s (accL, curSeg) hd = (accL ++ [mkSegment m], m + 1) := by
        simp [displaceOne, hDisp, hmDef]
      rw [hOne]
      have hAccLt' : ∀ u ∈ accL ++ [mkSegment m], u.1.1 = 2 → u.1.2 < m + 1 := by
        intro u hu hu2
        rcases List.mem_append.mp hu with h | h
        · exact lt_of_lt_of_le (hAccLt u h hu2) (Nat.le_succ_of_le hm1)
        · simp only [List.mem_singleton] at h; subst h; simp [mkSegment]
      have hAccUniq' : ∀ i j, i < (accL ++ [mkSegment m]).length →
          j < (accL ++ [mkSegment m]).length → i ≠ j →
          ∀ u v, (accL ++ [mkSegment m])[i]? = some u → (accL ++ [mkSegment m])[j]? = some v →
          u.1.1 = 2 → v.1.1 = 2 → u.1.2 ≠ v.1.2 := by
        intro i j hi hj hne u v hu hv hu2 hv2
        rw [List.length_append, List.length_singleton] at hi hj
        by_cases hi' : i < accL.length <;> by_cases hj' : j < accL.length
        · rw [List.getElem?_append_left hi'] at hu
          rw [List.getElem?_append_left hj'] at hv
          exact hAccUniq i j hi' hj' hne u v hu hv hu2 hv2
        · have hjEq : j = accL.length := by omega
          subst hjEq
          rw [List.getElem?_append_left hi'] at hu
          rw [List.getElem?_append_right le_rfl] at hv
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hv
          subst hv
          have huMem : u ∈ accL := List.mem_of_getElem? hu
          have hlt := hAccLt u huMem hu2
          simp only [mkSegment]
          omega
        · have hiEq : i = accL.length := by omega
          subst hiEq
          rw [List.getElem?_append_right le_rfl] at hu
          rw [List.getElem?_append_left hj'] at hv
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hu
          subst hu
          have hvMem : v ∈ accL := List.mem_of_getElem? hv
          have hlt := hAccLt v hvMem hv2
          simp only [mkSegment]
          omega
        · omega
      have hTlLt' : ∀ u ∈ tl, u.1.1 = 2 → u.1.2 < m + 1 :=
        fun u hu hu2 => lt_of_lt_of_le (hTlLt u hu hu2) (Nat.le_succ_of_le hm1)
      have hDisj' : ∀ u ∈ accL ++ [mkSegment m], ∀ v ∈ tl, u.1.1 = 2 → v.1.1 = 2 → u.1.2 ≠ v.1.2 := by
        intro u hu v hv hu2 hv2
        rcases List.mem_append.mp hu with h | h
        · exact hDisj u h v (List.mem_cons_of_mem hd hv) hu2 hv2
        · simp only [List.mem_singleton] at h; subst h
          have hlt := hTlLt v hv hv2
          simp only [mkSegment]
          omega
      obtain ⟨hLen, hSeg, hPref, hTail, hLt, hUniq⟩ :=
        ih (accL ++ [mkSegment m]) (m + 1) hAccLt' hAccUniq' hTlLt' hTlUniq hDisj'
      refine ⟨?_, le_trans hm1 (Nat.le_of_succ_le hSeg), ?_, ?_, hLt, hUniq⟩
      · simp only [hLen, List.length_append, List.length_cons, List.length_nil]
        omega
      · intro i hi
        have hi' : i < (accL ++ [mkSegment m]).length := by simp; omega
        rw [hPref i hi', List.getElem?_append_left hi]
      · intro k hk u hu
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
          subst hu
          refine ⟨fun _ => ⟨m, hm1, hm2, hSeg, ?_⟩, fun hn => absurd hDisp hn⟩
          have hIdx : accL.length + 0 < (accL ++ [mkSegment m]).length := by simp
          rw [hPref (accL.length + 0) hIdx]
          simp
        | succ k' =>
          have hk' : k' < tl.length := Nat.lt_of_succ_lt_succ hk
          have hu' : tl[k']? = some u := by simpa using hu
          obtain ⟨hT1, hT2⟩ := hTail k' hk' u hu'
          have hIdxEq : (accL ++ [mkSegment m]).length + k' = accL.length + (k' + 1) := by
            simp; omega
          rw [hIdxEq] at hT1 hT2
          refine ⟨fun h => ?_, hT2⟩
          obtain ⟨m', hm'1, hm'2, hm'3, hm'4⟩ := hT1 h
          exact ⟨m', le_trans hm1 (Nat.le_of_succ_le hm'1), hm'2, hm'3, hm'4⟩
    · have hOne : displaceOne snap s (accL, curSeg) hd = (accL ++ [hd], curSeg) := by
        simp [displaceOne, hDisp]
      rw [hOne]
      have hAccLt' : ∀ u ∈ accL ++ [hd], u.1.1 = 2 → u.1.2 < curSeg := by
        intro u hu hu2
        rcases List.mem_append.mp hu with h | h
        · exact hAccLt u h hu2
        · simp only [List.mem_singleton] at h
          rw [h] at hu2 ⊢
          exact hXsLt hd List.mem_cons_self hu2
      have hAccUniq' : ∀ i j, i < (accL ++ [hd]).length → j < (accL ++ [hd]).length → i ≠ j →
          ∀ u v, (accL ++ [hd])[i]? = some u → (accL ++ [hd])[j]? = some v →
          u.1.1 = 2 → v.1.1 = 2 → u.1.2 ≠ v.1.2 := by
        intro i j hi hj hne u v hu hv hu2 hv2
        rw [List.length_append, List.length_singleton] at hi hj
        by_cases hi' : i < accL.length <;> by_cases hj' : j < accL.length
        · rw [List.getElem?_append_left hi'] at hu
          rw [List.getElem?_append_left hj'] at hv
          exact hAccUniq i j hi' hj' hne u v hu hv hu2 hv2
        · have hjEq : j = accL.length := by omega
          subst hjEq
          rw [List.getElem?_append_left hi'] at hu
          rw [List.getElem?_append_right le_rfl] at hv
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hv
          rw [← hv] at hv2 ⊢
          exact hDisj u (List.mem_of_getElem? hu) hd List.mem_cons_self hu2 hv2
        · have hiEq : i = accL.length := by omega
          subst hiEq
          rw [List.getElem?_append_right le_rfl] at hu
          rw [List.getElem?_append_left hj'] at hv
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hu
          rw [← hu] at hu2 ⊢
          exact (hDisj v (List.mem_of_getElem? hv) hd List.mem_cons_self hv2 hu2).symm
        · omega
      have hDisj' : ∀ u ∈ accL ++ [hd], ∀ v ∈ tl, u.1.1 = 2 → v.1.1 = 2 → u.1.2 ≠ v.1.2 := by
        intro u hu v hv hu2 hv2
        rcases List.mem_append.mp hu with h | h
        · exact hDisj u h v (List.mem_cons_of_mem hd hv) hu2 hv2
        · simp only [List.mem_singleton] at h
          rw [h] at hu2 ⊢
          obtain ⟨j, hj, hvEq⟩ := List.getElem_of_mem hv
          exact hXsUniq 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (by omega)
            hd v rfl (by simp [List.getElem?_eq_getElem hj, hvEq]) hu2 hv2
      obtain ⟨hLen, hSeg, hPref, hTail, hLt, hUniq⟩ :=
        ih (accL ++ [hd]) curSeg hAccLt' hAccUniq' hTlLt hTlUniq hDisj'
      refine ⟨?_, hSeg, ?_, ?_, hLt, hUniq⟩
      · simp only [hLen, List.length_append, List.length_cons, List.length_nil]
        omega
      · intro i hi
        have hi' : i < (accL ++ [hd]).length := by simp; omega
        rw [hPref i hi', List.getElem?_append_left hi]
      · intro k hk u hu
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
          rw [← hu]
          refine ⟨fun h => absurd h hDisp, fun _ => ?_⟩
          have hIdx : accL.length + 0 < (accL ++ [hd]).length := by simp
          rw [hPref (accL.length + 0) hIdx]
          simp
        | succ k' =>
          have hk' : k' < tl.length := Nat.lt_of_succ_lt_succ hk
          have hu' : tl[k']? = some u := by simpa using hu
          obtain ⟨hT1, hT2⟩ := hTail k' hk' u hu'
          have hIdxEq : (accL ++ [hd]).length + k' = accL.length + (k' + 1) := by
            simp; omega
          rw [hIdxEq] at hT1 hT2
          exact ⟨hT1, hT2⟩

/-- Helper invariant for `allocPass`: extends `L` only by appending followers, preserving
all prior indices, uniqueness of active followers per `e`, and covering every `e ≤ s`. -/
private theorem allocPass_foldl_inv (s : ℕ) :
    ∀ (L : List Entry) (ns : List ℕ),
      (∀ i j, i < L.length → j < L.length → i ≠ j →
        ∀ u v, L[i]? = some u → L[j]? = some v →
        u.1.1 = 1 → v.1.1 = 1 → u.1.2 ≠ v.1.2) →
      let res := ns.foldl
        (fun acc e => if hasActiveFollower acc e then acc
          else acc ++ [mkFollower e (firstMissing e s) s]) L
      L.length ≤ res.length ∧
      (∀ i < L.length, res[i]? = L[i]?) ∧
      (∀ i, L.length ≤ i → i < res.length →
        ∃ e ∈ ns, res[i]? = some (mkFollower e (firstMissing e s) s)) ∧
      (∀ e ∈ ns, hasActiveFollower res e = true) ∧
      (∀ i j, i < res.length → j < res.length → i ≠ j →
        ∀ u v, res[i]? = some u → res[j]? = some v →
        u.1.1 = 1 → v.1.1 = 1 → u.1.2 ≠ v.1.2) := by
  intro L ns
  induction ns generalizing L with
  | nil =>
    intro hUniq
    exact ⟨le_rfl, fun _ _ => rfl, fun _ h1 h2 => by simp at h2; omega, fun _ h => by simp at h, hUniq⟩
  | cons a tl ih =>
    intro hUniq
    simp only [List.foldl_cons]
    by_cases hHas : hasActiveFollower L a = true
    · simp only [hHas, ↓reduceIte]
      obtain ⟨hLen, hPref, hNew, hCov, hUniq'⟩ := ih L hUniq
      refine ⟨hLen, hPref, ?_, ?_, hUniq'⟩
      · intro i hi1 hi2
        obtain ⟨e, he, hEq⟩ := hNew i hi1 hi2
        exact ⟨e, List.mem_cons_of_mem a he, hEq⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | htl
        · rw [hasActiveFollower_eq_true_iff] at hHas ⊢
          obtain ⟨u, huMem, hu1, hu2⟩ := hHas
          obtain ⟨k, hk, hkEq⟩ := List.getElem_of_mem huMem
          refine ⟨u, ?_, hu1, hu2⟩
          have hAt : (tl.foldl
            (fun acc e => if hasActiveFollower acc e then acc
              else acc ++ [mkFollower e (firstMissing e s) s]) L)[k]? = some u := by
            rw [hPref k hk, List.getElem?_eq_getElem hk, hkEq]
          exact List.mem_of_getElem? hAt
        · exact hCov e htl
    · simp only [hHas, Bool.false_eq_true, ↓reduceIte]
      let f := mkFollower a (firstMissing a s) s
      let L' := L ++ [f]
      have hUniqL' : ∀ i j, i < L'.length → j < L'.length → i ≠ j →
          ∀ u v, L'[i]? = some u → L'[j]? = some v →
          u.1.1 = 1 → v.1.1 = 1 → u.1.2 ≠ v.1.2 := by
        intro i j hi hj hne u v hu hv hu1 hv1
        have hLen' : L'.length = L.length + 1 := by simp [L']
        rw [hLen'] at hi hj
        by_cases hi' : i < L.length <;> by_cases hj' : j < L.length
        · rw [List.getElem?_append_left hi'] at hu
          rw [List.getElem?_append_left hj'] at hv
          exact hUniq i j hi' hj' hne u v hu hv hu1 hv1
        · have hjEq : j = L.length := by omega
          subst hjEq
          rw [List.getElem?_append_left hi'] at hu
          rw [List.getElem?_append_right le_rfl] at hv
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hv
          subst hv
          intro hEq
          apply hHas
          rw [hasActiveFollower_eq_true_iff]
          exact ⟨u, List.mem_of_getElem? hu, hu1, hEq⟩
        · have hiEq : i = L.length := by omega
          subst hiEq
          rw [List.getElem?_append_right le_rfl] at hu
          rw [List.getElem?_append_left hj'] at hv
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hu
          subst hu
          intro hEq
          apply hHas
          rw [hasActiveFollower_eq_true_iff]
          exact ⟨v, List.mem_of_getElem? hv, hv1, hEq.symm⟩
        · omega
      obtain ⟨hLen, hPref, hNew, hCov, hUniq'⟩ := ih L' hUniqL'
      have hLlen : L.length < L'.length := by simp [L']
      refine ⟨le_trans (Nat.le_of_lt hLlen) hLen, ?_, ?_, ?_, hUniq'⟩
      · intro i hi
        rw [hPref i (lt_trans hi hLlen), List.getElem?_append_left hi]
      · intro i hi1 hi2
        by_cases hiEq : i = L.length
        · subst hiEq
          refine ⟨a, List.mem_cons_self, ?_⟩
          rw [hPref L.length hLlen, List.getElem?_append_right le_rfl]
          simp [f]
        · have hi1' : L'.length ≤ i := by simp [L']; omega
          obtain ⟨e, he, hEq⟩ := hNew i hi1' hi2
          exact ⟨e, List.mem_cons_of_mem a he, hEq⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | htl
        · rw [hasActiveFollower_eq_true_iff]
          refine ⟨f, ?_, rfl, rfl⟩
          have hAt : (tl.foldl
            (fun acc e => if hasActiveFollower acc e then acc
              else acc ++ [mkFollower e (firstMissing e s) s]) L')[L.length]? = some f := by
            rw [hPref L.length hLlen, List.getElem?_append_right le_rfl]
            simp
          exact List.mem_of_getElem? hAt
        · exact hCov e htl

/-- Clean wrapper for `allocPass_foldl_inv` stated directly in terms of `allocPass L s`. -/
private theorem allocPass_inv (L : List Entry) (s : ℕ)
    (hUniq : ∀ i j, i < L.length → j < L.length → i ≠ j →
      ∀ u v, L[i]? = some u → L[j]? = some v →
      u.1.1 = 1 → v.1.1 = 1 → u.1.2 ≠ v.1.2) :
    L.length ≤ (allocPass L s).length ∧
    (∀ i < L.length, (allocPass L s)[i]? = L[i]?) ∧
    (∀ i, L.length ≤ i → i < (allocPass L s).length →
      ∃ e ≤ s, (allocPass L s)[i]? = some (mkFollower e (firstMissing e s) s)) ∧
    (∀ e ≤ s, hasActiveFollower (allocPass L s) e = true) ∧
    (∀ i j, i < (allocPass L s).length → j < (allocPass L s).length → i ≠ j →
      ∀ u v, (allocPass L s)[i]? = some u → (allocPass L s)[j]? = some v →
      u.1.1 = 1 → v.1.1 = 1 → u.1.2 ≠ v.1.2) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := allocPass_foldl_inv s L (List.range (s + 1)) hUniq
  refine ⟨h1, h2, ?_, ?_, h5⟩
  · intro i hi1 hi2
    obtain ⟨e, he, hEq⟩ := h3 i hi1 hi2
    exact ⟨e, Nat.lt_succ_iff.mp (List.mem_range.mp he), hEq⟩
  · intro e he
    exact h4 e (List.mem_range.mpr (Nat.lt_succ_of_le he))

/-- Master structural invariant of `friedbergState s` for every stage `s`. -/
theorem friedbergState_inv (s : ℕ) :
    let st := friedbergState s
    st.1.length ≥ s + 1 ∧
    st.1[0]? = some mkAllNat ∧
    (∀ i, 0 < i → ∀ u, st.1[i]? = some u → u.1.1 = 1 ∨ u.1.1 = 2) ∧
    (∀ u ∈ st.1, u.1.1 = 2 → u.1.2 < st.2) ∧
    (∀ i j, i < st.1.length → j < st.1.length → i ≠ j →
      ∀ u v, st.1[i]? = some u → st.1[j]? = some v → u.1.1 = 2 → v.1.1 = 2 → u.1.2 ≠ v.1.2) ∧
    (∀ i j, i < st.1.length → j < st.1.length → i ≠ j →
      ∀ u v, st.1[i]? = some u → st.1[j]? = some v → u.1.1 = 1 → v.1.1 = 1 → u.1.2 ≠ v.1.2) ∧
    (∀ u ∈ st.1, u.1.1 = 1 → u.1.2 < s ∧ u.2.2 < s) := by
  induction s with
  | zero =>
    refine ⟨by simp [friedbergState], rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi u hu
      have hi1 : i ≥ 1 := hi
      simp [friedbergState, List.getElem?_eq_none (show [mkAllNat].length ≤ i by simp; omega)] at hu
    · intro u hu hu2
      simp only [friedbergState, List.mem_singleton] at hu
      subst hu; simp [mkAllNat] at hu2
    · intro i j hi hj hne
      simp only [friedbergState, List.length_singleton] at hi hj
      omega
    · intro i j hi hj hne
      simp only [friedbergState, List.length_singleton] at hi hj
      omega
    · intro u hu hu1
      simp only [friedbergState, List.mem_singleton] at hu
      subst hu; simp [mkAllNat] at hu1
  | succ s ih =>
    obtain ⟨hLen, h0, hPos, hSegLt, hSegUniq, hFolUniq, hFolLt⟩ := ih
    set st := friedbergState s
    set d := displacePass st.1 s st.2
    obtain ⟨hDLen, hDSeg, _, hDTail, hDSegLt, hDSegUniq⟩ :=
      displaceOne_foldl_inv st.1 s st.1 [] st.2
        (fun _ h => by simp at h)
        (fun _ _ hi => by simp at hi)
        hSegLt hSegUniq (fun _ h => by simp at h)
    have hDLen' : d.1.length = st.1.length := by simpa [d, displacePass] using hDLen
    have hDEntry : ∀ k < st.1.length, ∀ u, st.1[k]? = some u →
        (u.1.1 = 1 ∧ shouldDisplace st.1 s u.1.2 u.2.1 u.2.2 = true →
          ∃ m, st.2 ≤ m ∧ s ≤ m ∧ m < d.2 ∧ d.1[k]? = some (mkSegment m)) ∧
        (¬ (u.1.1 = 1 ∧ shouldDisplace st.1 s u.1.2 u.2.1 u.2.2 = true) →
          d.1[k]? = some u) := by
      intro k hk u hu
      simpa [d, displacePass] using hDTail k hk u hu
    have hD0 : d.1[0]? = some mkAllNat := by
      have h0lt : 0 < st.1.length := by omega
      exact (hDEntry 0 h0lt mkAllNat h0).2 (by simp [mkAllNat])
    have hDFolUniq : ∀ i j, i < d.1.length → j < d.1.length → i ≠ j →
        ∀ u v, d.1[i]? = some u → d.1[j]? = some v → u.1.1 = 1 → v.1.1 = 1 → u.1.2 ≠ v.1.2 := by
      intro i j hi hj hne u v hu hv hu1 hv1
      rw [hDLen'] at hi hj
      obtain ⟨u0, hu0⟩ : ∃ u0, st.1[i]? = some u0 := Option.isSome_iff_exists.mp (by simp [hi])
      obtain ⟨v0, hv0⟩ : ∃ v0, st.1[j]? = some v0 := Option.isSome_iff_exists.mp (by simp [hj])
      have huEq : u0 = u := by
        by_cases hc : u0.1.1 = 1 ∧ shouldDisplace st.1 s u0.1.2 u0.2.1 u0.2.2 = true
        · obtain ⟨m, _, _, _, hm⟩ := (hDEntry i hi u0 hu0).1 hc
          rw [hm, Option.some.injEq] at hu; subst hu; simp [mkSegment] at hu1
        · have hKeep := (hDEntry i hi u0 hu0).2 hc
          rw [hKeep, Option.some.injEq] at hu; exact hu
      have hvEq : v0 = v := by
        by_cases hc : v0.1.1 = 1 ∧ shouldDisplace st.1 s v0.1.2 v0.2.1 v0.2.2 = true
        · obtain ⟨m, _, _, _, hm⟩ := (hDEntry j hj v0 hv0).1 hc
          rw [hm, Option.some.injEq] at hv; subst hv; simp [mkSegment] at hv1
        · have hKeep := (hDEntry j hj v0 hv0).2 hc
          rw [hKeep, Option.some.injEq] at hv; exact hv
      subst huEq; subst hvEq
      exact hFolUniq i j hi hj hne u0 v0 hu0 hv0 hu1 hv1
    have hDFolLt : ∀ u ∈ d.1, u.1.1 = 1 → u.1.2 < s ∧ u.2.2 < s := by
      intro u hu hu1
      obtain ⟨k, hk, hkEq⟩ := List.getElem_of_mem hu
      have hk' : k < st.1.length := by rw [← hDLen']; exact hk
      obtain ⟨u0, hu0⟩ : ∃ u0, st.1[k]? = some u0 := Option.isSome_iff_exists.mp (by simp [hk'])
      have hdAt : d.1[k]? = some u := by rw [List.getElem?_eq_getElem hk, hkEq]
      by_cases hc : u0.1.1 = 1 ∧ shouldDisplace st.1 s u0.1.2 u0.2.1 u0.2.2 = true
      · obtain ⟨m, _, _, _, hm⟩ := (hDEntry k hk' u0 hu0).1 hc
        rw [hm, Option.some.injEq] at hdAt; subst hdAt; simp [mkSegment] at hu1
      · have hKeep := (hDEntry k hk' u0 hu0).2 hc
        rw [hKeep, Option.some.injEq] at hdAt; subst hdAt
        exact hFolLt u0 (List.mem_of_getElem? hu0) hu1
    obtain ⟨hALen, hAPref, hANew, hACov, hAFolUniq⟩ :=
      allocPass_inv d.1 s hDFolUniq
    have hStepEq : friedbergState (s + 1) = (allocPass d.1 s, d.2) := rfl
    rw [hStepEq]
    dsimp only
    have hStrictGrow : d.1.length < (allocPass d.1 s).length := by
      have hHasS : hasActiveFollower (allocPass d.1 s) s = true := hACov s le_rfl
      rw [hasActiveFollower_eq_true_iff] at hHasS
      obtain ⟨u, huMem, hu1, hu2⟩ := hHasS
      obtain ⟨k, hk, hkEq⟩ := List.getElem_of_mem huMem
      by_contra hLe
      have hLenEq : (allocPass d.1 s).length = d.1.length := by omega
      have hk' : k < d.1.length := by omega
      have hAt : (allocPass d.1 s)[k]? = d.1[k]? := hAPref k hk'
      rw [List.getElem?_eq_getElem hk, hkEq] at hAt
      have hInD : u ∈ d.1 := List.mem_of_getElem? hAt.symm
      have hLtS := (hDFolLt u hInD hu1).1
      omega
    refine ⟨by omega, ?_, ?_, ?_, ?_, hAFolUniq, ?_⟩
    · have h0lt : 0 < d.1.length := by omega
      rw [hAPref 0 h0lt, hD0]
    · intro i hi u hu
      by_cases hiD : i < d.1.length
      · rw [hAPref i hiD] at hu
        have hiSt : i < st.1.length := by omega
        obtain ⟨u0, hu0⟩ : ∃ u0, st.1[i]? = some u0 := Option.isSome_iff_exists.mp (by simp [hiSt])
        by_cases hc : u0.1.1 = 1 ∧ shouldDisplace st.1 s u0.1.2 u0.2.1 u0.2.2 = true
        · obtain ⟨m, _, _, _, hm⟩ := (hDEntry i hiSt u0 hu0).1 hc
          rw [hm, Option.some.injEq] at hu; subst hu; exact Or.inr rfl
        · have hKeep := (hDEntry i hiSt u0 hu0).2 hc
          rw [hKeep, Option.some.injEq] at hu; subst hu
          exact hPos i hi u0 hu0
      · have hiLt : i < (allocPass d.1 s).length := by
          by_contra hGe
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hGe)] at hu
          cases hu
        obtain ⟨e, _, heEq⟩ := hANew i (Nat.le_of_not_lt hiD) hiLt
        rw [heEq, Option.some.injEq] at hu; subst hu; exact Or.inl rfl
    · intro u hu hu2
      obtain ⟨k, hk, hkEq⟩ := List.getElem_of_mem hu
      by_cases hkD : k < d.1.length
      · have hAt : (allocPass d.1 s)[k]? = d.1[k]? := hAPref k hkD
        rw [List.getElem?_eq_getElem hk, hkEq] at hAt
        exact hDSegLt u (List.mem_of_getElem? hAt.symm) hu2
      · obtain ⟨e, _, heEq⟩ := hANew k (Nat.le_of_not_lt hkD) hk
        rw [List.getElem?_eq_getElem hk, hkEq, Option.some.injEq] at heEq
        subst heEq; simp [mkFollower] at hu2
    · intro i j hi hj hne u v hu hv hu2 hv2
      have hiD : i < d.1.length := by
        by_contra hGe
        obtain ⟨e, _, heEq⟩ := hANew i (Nat.le_of_not_lt hGe) hi
        rw [heEq, Option.some.injEq] at hu; subst hu; simp [mkFollower] at hu2
      have hjD : j < d.1.length := by
        by_contra hGe
        obtain ⟨e, _, heEq⟩ := hANew j (Nat.le_of_not_lt hGe) hj
        rw [heEq, Option.some.injEq] at hv; subst hv; simp [mkFollower] at hv2
      rw [hAPref i hiD] at hu
      rw [hAPref j hjD] at hv
      exact hDSegUniq i j hiD hjD hne u v hu hv hu2 hv2
    · intro u hu hu1
      obtain ⟨k, hk, hkEq⟩ := List.getElem_of_mem hu
      by_cases hkD : k < d.1.length
      · have hAt : (allocPass d.1 s)[k]? = d.1[k]? := hAPref k hkD
        rw [List.getElem?_eq_getElem hk, hkEq] at hAt
        have hlt := hDFolLt u (List.mem_of_getElem? hAt.symm) hu1
        exact ⟨Nat.lt_succ_of_lt hlt.1, Nat.lt_succ_of_lt hlt.2⟩
      · obtain ⟨e, heLe, heEq⟩ := hANew k (Nat.le_of_not_lt hkD) hk
        rw [List.getElem?_eq_getElem hk, hkEq, Option.some.injEq] at heEq
        subst heEq
        simp only [mkFollower]
        exact ⟨Nat.lt_succ_of_le heLe, Nat.lt_succ_self s⟩

/-- One-step transition lemma for an existing entry at index `i` from `friedbergState s`
to `friedbergState (s + 1)`. -/
theorem friedbergState_step_entry {s i : ℕ} {u : Entry}
    (hu : (friedbergState s).1[i]? = some u) :
    (u.1.1 = 1 ∧ shouldDisplace (friedbergState s).1 s u.1.2 u.2.1 u.2.2 = true →
      ∃ m, (friedbergState s).2 ≤ m ∧ s ≤ m ∧ m < (friedbergState (s + 1)).2 ∧
        (friedbergState (s + 1)).1[i]? = some (mkSegment m)) ∧
    (¬ (u.1.1 = 1 ∧ shouldDisplace (friedbergState s).1 s u.1.2 u.2.1 u.2.2 = true) →
      (friedbergState (s + 1)).1[i]? = some u) := by
  obtain ⟨_, _, _, hSegLt, hSegUniq, hFolUniq, _⟩ := friedbergState_inv s
  set st := friedbergState s
  set d := displacePass st.1 s st.2
  have hi : i < st.1.length := by
    by_contra hGe
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hGe)] at hu
    cases hu
  obtain ⟨hDLen, _, _, hDTail, _, _⟩ :=
    displaceOne_foldl_inv st.1 s st.1 [] st.2
      (fun _ h => by simp at h)
      (fun _ _ hk => by simp at hk)
      hSegLt hSegUniq (fun _ h => by simp at h)
  have hDLen' : d.1.length = st.1.length := by simpa [d, displacePass] using hDLen
  have hDFolUniq : ∀ a b, a < d.1.length → b < d.1.length → a ≠ b →
      ∀ x y, d.1[a]? = some x → d.1[b]? = some y → x.1.1 = 1 → y.1.1 = 1 → x.1.2 ≠ y.1.2 := by
    intro a b ha hb hne x y hx hy hx1 hy1
    rw [hDLen'] at ha hb
    obtain ⟨x0, hx0⟩ : ∃ x0, st.1[a]? = some x0 := Option.isSome_iff_exists.mp (by simp [ha])
    obtain ⟨y0, hy0⟩ : ∃ y0, st.1[b]? = some y0 := Option.isSome_iff_exists.mp (by simp [hb])
    have hxEq : x0 = x := by
      have hT := hDTail a ha x0 hx0
      by_cases hc : x0.1.1 = 1 ∧ shouldDisplace st.1 s x0.1.2 x0.2.1 x0.2.2 = true
      · obtain ⟨m, _, _, _, hm⟩ := hT.1 hc
        simp only [List.length_nil, Nat.zero_add] at hm
        change d.1[a]? = some (mkSegment m) at hm
        rw [hm, Option.some.injEq] at hx; subst hx; simp [mkSegment] at hx1
      · have hKeep := hT.2 hc
        simp only [List.length_nil, Nat.zero_add] at hKeep
        change d.1[a]? = some x0 at hKeep
        rw [hKeep, Option.some.injEq] at hx; exact hx
    have hyEq : y0 = y := by
      have hT := hDTail b hb y0 hy0
      by_cases hc : y0.1.1 = 1 ∧ shouldDisplace st.1 s y0.1.2 y0.2.1 y0.2.2 = true
      · obtain ⟨m, _, _, _, hm⟩ := hT.1 hc
        simp only [List.length_nil, Nat.zero_add] at hm
        change d.1[b]? = some (mkSegment m) at hm
        rw [hm, Option.some.injEq] at hy; subst hy; simp [mkSegment] at hy1
      · have hKeep := hT.2 hc
        simp only [List.length_nil, Nat.zero_add] at hKeep
        change d.1[b]? = some y0 at hKeep
        rw [hKeep, Option.some.injEq] at hy; exact hy
    subst hxEq; subst hyEq
    exact hFolUniq a b ha hb hne x0 y0 hx0 hy0 hx1 hy1
  obtain ⟨_, hAPref, _, _, _⟩ := allocPass_inv d.1 s hDFolUniq
  have hiD : i < d.1.length := by omega
  have hAt : (friedbergState (s + 1)).1[i]? = d.1[i]? := hAPref i hiD
  have hT := hDTail i hi u hu
  simp only [List.length_nil, Nat.zero_add] at hT
  constructor
  · intro hc
    obtain ⟨m, hm1, hm2, hm3, hm4⟩ := hT.1 hc
    exact ⟨m, hm1, hm2, hm3, by rw [hAt]; exact hm4⟩
  · intro hc
    rw [hAt]
    exact hT.2 hc

/-- Once an index enters `mkSegment m`, it stays `mkSegment m` permanently. -/
theorem friedbergState_segment_permanent {s i m : ℕ}
    (h : (friedbergState s).1[i]? = some (mkSegment m)) :
    ∀ t ≥ s, (friedbergState t).1[i]? = some (mkSegment m) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    exact (friedbergState_step_entry ih).2 (by simp [mkSegment])

/-- At stage `s + 1`, every `e ≤ s` has an active follower in `(friedbergState (s + 1)).1`. -/
theorem friedbergState_hasActiveFollower {s e : ℕ} (he : e ≤ s) :
    ∃ (i : ℕ) (g t : ℕ), (friedbergState (s + 1)).1[i]? = some (mkFollower e g t) := by
  obtain ⟨_, _, _, hSegLt, hSegUniq, hFolUniq, _⟩ := friedbergState_inv s
  set st := friedbergState s
  set d := displacePass st.1 s st.2
  obtain ⟨hDLen, _, _, hDTail, _, _⟩ :=
    displaceOne_foldl_inv st.1 s st.1 [] st.2
      (fun _ h => by simp at h)
      (fun _ _ hk => by simp at hk)
      hSegLt hSegUniq (fun _ h => by simp at h)
  have hDLen' : d.1.length = st.1.length := by simpa [d, displacePass] using hDLen
  have hDFolUniq : ∀ a b, a < d.1.length → b < d.1.length → a ≠ b →
      ∀ x y, d.1[a]? = some x → d.1[b]? = some y → x.1.1 = 1 → y.1.1 = 1 → x.1.2 ≠ y.1.2 := by
    intro a b ha hb hne x y hx hy hx1 hy1
    rw [hDLen'] at ha hb
    obtain ⟨x0, hx0⟩ : ∃ x0, st.1[a]? = some x0 := Option.isSome_iff_exists.mp (by simp [ha])
    obtain ⟨y0, hy0⟩ : ∃ y0, st.1[b]? = some y0 := Option.isSome_iff_exists.mp (by simp [hb])
    have hxEq : x0 = x := by
      have hT := hDTail a ha x0 hx0
      by_cases hc : x0.1.1 = 1 ∧ shouldDisplace st.1 s x0.1.2 x0.2.1 x0.2.2 = true
      · obtain ⟨m, _, _, _, hm⟩ := hT.1 hc
        simp only [List.length_nil, Nat.zero_add] at hm
        change d.1[a]? = some (mkSegment m) at hm
        rw [hm, Option.some.injEq] at hx; subst hx; simp [mkSegment] at hx1
      · have hKeep := hT.2 hc
        simp only [List.length_nil, Nat.zero_add] at hKeep
        change d.1[a]? = some x0 at hKeep
        rw [hKeep, Option.some.injEq] at hx; exact hx
    have hyEq : y0 = y := by
      have hT := hDTail b hb y0 hy0
      by_cases hc : y0.1.1 = 1 ∧ shouldDisplace st.1 s y0.1.2 y0.2.1 y0.2.2 = true
      · obtain ⟨m, _, _, _, hm⟩ := hT.1 hc
        simp only [List.length_nil, Nat.zero_add] at hm
        change d.1[b]? = some (mkSegment m) at hm
        rw [hm, Option.some.injEq] at hy; subst hy; simp [mkSegment] at hy1
      · have hKeep := hT.2 hc
        simp only [List.length_nil, Nat.zero_add] at hKeep
        change d.1[b]? = some y0 at hKeep
        rw [hKeep, Option.some.injEq] at hy; exact hy
    subst hxEq; subst hyEq
    exact hFolUniq a b ha hb hne x0 y0 hx0 hy0 hx1 hy1
  obtain ⟨_, _, _, hACov, _⟩ := allocPass_inv d.1 s hDFolUniq
  have hHas := hACov e he
  rw [hasActiveFollower_eq_true_iff] at hHas
  obtain ⟨u, huMem, hu1, hu2⟩ := hHas
  obtain ⟨i, hi, hiEq⟩ := List.getElem_of_mem huMem
  refine ⟨i, u.2.1, u.2.2, ?_⟩
  change (allocPass d.1 s)[i]? = some (mkFollower e u.2.1 u.2.2)
  rw [List.getElem?_eq_getElem hi, hiEq]
  congr 1
  rcases u with ⟨⟨t1, a1⟩, ⟨a2, a3⟩⟩
  simp only at hu1 hu2
  subst hu1; subst hu2; rfl

/-- If an index `i` is newly allocated at stage `s` (i.e., `none` at `s` and `some u` at `s + 1`),
then `u = mkFollower e (firstMissing e s) s` for some `e ≤ s`. -/
theorem friedbergState_new_alloc {s i : ℕ} {u : Entry}
    (hNone : (friedbergState s).1[i]? = none)
    (hSome : (friedbergState (s + 1)).1[i]? = some u) :
    ∃ e ≤ s, u = mkFollower e (firstMissing e s) s := by
  obtain ⟨_, _, _, hSegLt, hSegUniq, hFolUniq, _⟩ := friedbergState_inv s
  set st := friedbergState s
  set d := displacePass st.1 s st.2
  obtain ⟨hDLen, _, _, hDTail, _, _⟩ :=
    displaceOne_foldl_inv st.1 s st.1 [] st.2
      (fun _ h => by simp at h)
      (fun _ _ hk => by simp at hk)
      hSegLt hSegUniq (fun _ h => by simp at h)
  have hDLen' : d.1.length = st.1.length := by simpa [d, displacePass] using hDLen
  have hDFolUniq : ∀ a b, a < d.1.length → b < d.1.length → a ≠ b →
      ∀ x y, d.1[a]? = some x → d.1[b]? = some y → x.1.1 = 1 → y.1.1 = 1 → x.1.2 ≠ y.1.2 := by
    intro a b ha hb hne x y hx hy hx1 hy1
    rw [hDLen'] at ha hb
    obtain ⟨x0, hx0⟩ : ∃ x0, st.1[a]? = some x0 := Option.isSome_iff_exists.mp (by simp [ha])
    obtain ⟨y0, hy0⟩ : ∃ y0, st.1[b]? = some y0 := Option.isSome_iff_exists.mp (by simp [hb])
    have hxEq : x0 = x := by
      have hT := hDTail a ha x0 hx0
      by_cases hc : x0.1.1 = 1 ∧ shouldDisplace st.1 s x0.1.2 x0.2.1 x0.2.2 = true
      · obtain ⟨m, _, _, _, hm⟩ := hT.1 hc
        simp only [List.length_nil, Nat.zero_add] at hm
        change d.1[a]? = some (mkSegment m) at hm
        rw [hm, Option.some.injEq] at hx; subst hx; simp [mkSegment] at hx1
      · have hKeep := hT.2 hc
        simp only [List.length_nil, Nat.zero_add] at hKeep
        change d.1[a]? = some x0 at hKeep
        rw [hKeep, Option.some.injEq] at hx; exact hx
    have hyEq : y0 = y := by
      have hT := hDTail b hb y0 hy0
      by_cases hc : y0.1.1 = 1 ∧ shouldDisplace st.1 s y0.1.2 y0.2.1 y0.2.2 = true
      · obtain ⟨m, _, _, _, hm⟩ := hT.1 hc
        simp only [List.length_nil, Nat.zero_add] at hm
        change d.1[b]? = some (mkSegment m) at hm
        rw [hm, Option.some.injEq] at hy; subst hy; simp [mkSegment] at hy1
      · have hKeep := hT.2 hc
        simp only [List.length_nil, Nat.zero_add] at hKeep
        change d.1[b]? = some y0 at hKeep
        rw [hKeep, Option.some.injEq] at hy; exact hy
    subst hxEq; subst hyEq
    exact hFolUniq a b ha hb hne x0 y0 hx0 hy0 hx1 hy1
  obtain ⟨_, _, hANew, _, _⟩ := allocPass_inv d.1 s hDFolUniq
  have hiGe : st.1.length ≤ i := List.getElem?_eq_none_iff.mp hNone
  have hiLt : i < (allocPass d.1 s).length := by
    by_contra hGe
    have : (friedbergState (s + 1)).1[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hGe)
    rw [this] at hSome; cases hSome
  obtain ⟨e, heLe, heEq⟩ := hANew i (by omega) hiLt
  change (allocPass d.1 s)[i]? = some u at hSome
  rw [heEq, Option.some.injEq] at hSome
  exact ⟨e, heLe, hSome.symm⟩

/-- Index `0` permanently enumerates all of `Set.univ`. -/
theorem friedbergSet_zero : friedbergSet 0 = Set.univ := by
  ext x
  simp only [friedbergSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  refine ⟨x + 1, ?_⟩
  have h0 := (friedbergState_inv (x + 2)).2.1
  simp [friedbergStageBool, h0, mkAllNat]

/-- Every index `i ≥ 1` has a definitive fate: either it becomes a permanent follower
`(e, g, t)` from its birth stage `s₀` onward (in which case `friedbergSet i = W e` and
`g ∉ W e`), or it is displaced at some stage `d` into a permanent segment `mkSegment m`
(in which case `friedbergSet i = { x | x < m }`). -/
theorem friedbergSet_index_fate {i : ℕ} (hi : 0 < i) :
    (∃ s₀ e g t,
      (∀ s ≥ s₀, (friedbergState (s + 1)).1[i]? = some (mkFollower e g t)) ∧
      (∀ s ≥ s₀ + 1, shouldDisplace (friedbergState s).1 s e g t = false) ∧
      g ∉ W e ∧
      friedbergSet i = W e) ∨
    (∃ d m,
      (∀ s ≥ d, (friedbergState s).1[i]? = some (mkSegment m)) ∧
      friedbergSet i = { x : ℕ | x < m }) := by
  have hBorn : ∃ s, ((friedbergState s).1[i]?).isSome := by
    refine ⟨i, ?_⟩
    have hLen := (friedbergState_inv i).1
    simp only [Option.isSome_iff_exists]
    exact ⟨(friedbergState i).1[i]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  classical
  set sBirth := Nat.find hBorn with hsBirthDef
  have hsBirthSpec : ((friedbergState sBirth).1[i]?).isSome = true := Nat.find_spec hBorn
  have hsBirthPos : 0 < sBirth := by
    by_contra h0
    have hs0 : sBirth = 0 := by omega
    rw [hs0] at hsBirthSpec
    have hNone : (friedbergState 0).1[i]? = none :=
      List.getElem?_eq_none (by simp [friedbergState]; omega)
    rw [hNone] at hsBirthSpec; cases hsBirthSpec
  let s₀ := sBirth - 1
  have hsBirthEq : sBirth = s₀ + 1 := by omega
  have hNoneBefore : (friedbergState s₀).1[i]? = none := by
    have hLt : s₀ < sBirth := by omega
    have hNot := Nat.find_min hBorn hLt
    cases h : (friedbergState s₀).1[i]?
    · rfl
    · simp [h] at hNot
  obtain ⟨u0, hu0⟩ := Option.isSome_iff_exists.mp (hsBirthEq ▸ hsBirthSpec)
  obtain ⟨e, _, hu0Eq⟩ := friedbergState_new_alloc hNoneBefore hu0
  subst hu0Eq
  -- All stages `< s₀` have `none` at index `i`.
  have hNoneAll : ∀ s < s₀, (friedbergState (s + 1)).1[i]? = none := by
    intro s hs
    have hLt : s + 1 < sBirth := by omega
    have hNot := Nat.find_min hBorn hLt
    cases h : (friedbergState (s + 1)).1[i]?
    · rfl
    · simp [h] at hNot
  by_cases hEverDisp : ∃ s ≥ s₀ + 1,
      shouldDisplace (friedbergState s).1 s e (firstMissing e s₀) s₀ = true
  · right
    let d := Nat.find hEverDisp
    obtain ⟨hdGe, hdTrue⟩ := Nat.find_spec hEverDisp
    have hStayUntilD : ∀ s, s₀ ≤ s → s < d →
        (friedbergState (s + 1)).1[i]? = some (mkFollower e (firstMissing e s₀) s₀) := by
      intro s hs1 hs2
      induction s, hs1 using Nat.le_induction with
      | base => exact hu0
      | succ k hk ih =>
        have hkLt : k + 1 < d := hs2
        have hNotDisp : shouldDisplace (friedbergState (k + 1)).1 (k + 1)
            e (firstMissing e s₀) s₀ = false := by
          have hMin := Nat.find_min hEverDisp hkLt
          push Not at hMin
          exact Bool.eq_false_iff.mpr (hMin (by omega))
        have hPrev := ih (Nat.lt_of_succ_lt hs2)
        exact (friedbergState_step_entry hPrev).2 (by simp [mkFollower, hNotDisp])
    have hAtD : (friedbergState d).1[i]? = some (mkFollower e (firstMissing e s₀) s₀) := by
      have hdSub : d - 1 + 1 = d := by omega
      rw [← hdSub]
      exact hStayUntilD (d - 1) (by omega) (by omega)
    obtain ⟨m, _, hmGeD, _, hmAt⟩ :=
      (friedbergState_step_entry hAtD).1 ⟨rfl, hdTrue⟩
    refine ⟨d + 1, m, friedbergState_segment_permanent hmAt, ?_⟩
    ext x
    simp only [friedbergSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, hs⟩
      by_cases h1 : s < s₀
      · simp [friedbergStageBool, hNoneAll s h1] at hs
      · by_cases h2 : s < d
        · have hFol := hStayUntilD s (Nat.le_of_not_lt h1) h2
          simp only [friedbergStageBool, hFol, mkFollower, Nat.one_ne_zero, ↓reduceIte,
            Bool.and_eq_true, decide_eq_true_eq] at hs
          exact lt_of_lt_of_le (lt_trans (WStageBool_bound hs.1) h2) hmGeD
        · have hSeg := friedbergState_segment_permanent hmAt (s + 1) (by omega)
          simp only [friedbergStageBool, hSeg, mkSegment, OfNat.ofNat_ne_zero, ↓reduceIte,
            Nat.reduceEqDiff, decide_eq_true_eq] at hs
          exact hs
    · intro hxm
      refine ⟨d, ?_⟩
      simp [friedbergStageBool, hmAt, mkSegment, hxm]
  · left
    push Not at hEverDisp
    have hNoDisp : ∀ s ≥ s₀ + 1,
        shouldDisplace (friedbergState s).1 s e (firstMissing e s₀) s₀ = false :=
      fun s hs => Bool.eq_false_iff.mpr (hEverDisp s hs)
    have hStay : ∀ s ≥ s₀,
        (friedbergState (s + 1)).1[i]? = some (mkFollower e (firstMissing e s₀) s₀) := by
      intro s hs
      induction s, hs using Nat.le_induction with
      | base => exact hu0
      | succ k hk ih =>
        exact (friedbergState_step_entry ih).2 (by simp [mkFollower, hNoDisp (k + 1) (by omega)])
    have hgNotW : firstMissing e s₀ ∉ W e := by
      intro hgW
      obtain ⟨s, hs⟩ := (mem_W_iff_exists_WStage e (firstMissing e s₀)).mp hgW
      let s' := max s (s₀ + 1)
      have hW' : WStageBool e s' (firstMissing e s₀) = true :=
        WStageBool_mono (le_max_left _ _) hs
      have hTrue : shouldDisplace (friedbergState s').1 s' e (firstMissing e s₀) s₀ = true :=
        (shouldDisplace_eq_true_iff _ _ _ _ _).mpr (Or.inl hW')
      rw [hNoDisp s' (le_max_right _ _)] at hTrue
      cases hTrue
    refine ⟨s₀, e, firstMissing e s₀, s₀, hStay, hNoDisp, hgNotW, ?_⟩
    ext x
    simp only [friedbergSet, Set.mem_ofPred_eq, mem_W_iff_exists_WStage]
    constructor
    · rintro ⟨s, hs⟩
      by_cases h1 : s < s₀
      · simp [friedbergStageBool, hNoneAll s h1] at hs
      · have hFol := hStay s (Nat.le_of_not_lt h1)
        simp only [friedbergStageBool, hFol, mkFollower, Nat.one_ne_zero, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq] at hs
        exact ⟨s, hs.1⟩
    · rintro ⟨s, hs⟩
      have hxNe : x ≠ firstMissing e s₀ := by
        intro hEq
        subst hEq
        exact hgNotW (WStage_subset_W e s hs)
      let s' := max s s₀
      refine ⟨s', ?_⟩
      have hFol := hStay s' (le_max_right _ _)
      simp only [friedbergStageBool, hFol, mkFollower, Nat.one_ne_zero, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨WStageBool_mono (le_max_left _ _) hs, hxNe⟩

/-- **Friedberg Theorem III — Injectivity (No Duplication):** distinct indices in
`friedbergSet` always yield distinct RE sets. -/
theorem friedbergSet_injective : Function.Injective friedbergSet := by
  intro i j hEq
  by_contra hNe
  -- Handle the case where one index is `0` (`Set.univ`).
  by_cases hi0 : i = 0
  · subst hi0
    have hjPos : 0 < j := Nat.pos_of_ne_zero (Ne.symm hNe)
    rcases friedbergSet_index_fate hjPos with
      ⟨_, e, g, _, _, _, hgNotW, hFj⟩ | ⟨_, m, _, hFj⟩
    · have hMem : g ∈ friedbergSet 0 := by rw [friedbergSet_zero]; trivial
      rw [hEq, hFj] at hMem
      exact hgNotW hMem
    · have hMem : m ∈ friedbergSet 0 := by rw [friedbergSet_zero]; trivial
      rw [hEq, hFj] at hMem
      exact Nat.lt_irrefl m hMem
  by_cases hj0 : j = 0
  · subst hj0
    have hiPos : 0 < i := Nat.pos_of_ne_zero hi0
    rcases friedbergSet_index_fate hiPos with
      ⟨_, e, g, _, _, _, hgNotW, hFi⟩ | ⟨_, m, _, hFi⟩
    · have hMem : g ∈ friedbergSet 0 := by rw [friedbergSet_zero]; trivial
      rw [← hEq, hFi] at hMem
      exact hgNotW hMem
    · have hMem : m ∈ friedbergSet 0 := by rw [friedbergSet_zero]; trivial
      rw [← hEq, hFi] at hMem
      exact Nat.lt_irrefl m hMem
  have hiPos : 0 < i := Nat.pos_of_ne_zero hi0
  have hjPos : 0 < j := Nat.pos_of_ne_zero hj0
  -- Helper: a permanent follower `(e, g, t)` cannot equal a permanent segment `mkSegment m`.
  have hFolNeSeg : ∀ (a b s₀ e g t d m : ℕ),
      (∀ s ≥ s₀ + 1, shouldDisplace (friedbergState s).1 s e g t = false) →
      (∀ s ≥ d, (friedbergState s).1[a]? = some (mkSegment m)) →
      W e = { x : ℕ | x < m } → False := by
    intro a _ s₀ e g t d m hNoDisp hSeg hWEq
    -- Find a stage `s₁` where `WStage e s₁` has stabilized on `[0, t]`.
    have hStab : ∃ s₁, ∀ x ≤ t, WStageBool e s₁ x = true ↔ x ∈ W e := by
      have hEx : ∀ x ≤ t, ∃ sx, WStageBool e sx x = true ↔ x ∈ W e := by
        intro x _
        by_cases hx : x ∈ W e
        · obtain ⟨sx, hsx⟩ := (mem_W_iff_exists_WStage e x).mp hx
          exact ⟨sx, by simp [hsx, hx]⟩
        · refine ⟨0, ?_⟩
          constructor
          · intro h; exact absurd (WStage_subset_W e 0 h) hx
          · intro h; exact absurd h hx
      classical
      let f : ℕ → ℕ := fun x => if h : x ≤ t then Classical.choose (hEx x h) else 0
      refine ⟨(Finset.range (t + 1)).sup f, fun x hx => ?_⟩
      have hfx : f x ≤ (Finset.range (t + 1)).sup f :=
        Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le hx))
      have hSpec := Classical.choose_spec (hEx x hx)
      have hfxEq : f x = Classical.choose (hEx x hx) := by simp [f, hx]
      constructor
      · intro h; exact WStage_subset_W e _ h
      · intro hxW
        exact WStageBool_mono (hfxEq ▸ hfx) (hSpec.mpr hxW)
    obtain ⟨s₁, hs₁⟩ := hStab
    let s := max (max s₁ (s₀ + 1)) d
    have hTrue : shouldDisplace (friedbergState s).1 s e g t = true := by
      rw [shouldDisplace_eq_true_iff]
      refine Or.inr (Or.inr ⟨mkSegment m, List.mem_of_getElem? (hSeg s (le_max_right _ _)), rfl, ?_⟩)
      intro x hx
      have hMono : WStageBool e s x = true ↔ x ∈ W e :=
        ⟨fun h => WStage_subset_W e s h, fun hxW =>
          WStageBool_mono (le_trans (le_max_left _ _) (le_max_left _ _)) ((hs₁ x hx).mpr hxW)⟩
      have hMem : x ∈ W e ↔ x < m := by rw [hWEq]; rfl
      cases hW : WStageBool e s x
      · simp only [decide_eq_false_iff_not]
        intro hlt
        have hT := hMono.mpr (hMem.mpr hlt)
        rw [hW] at hT; cases hT
      · simp only [decide_eq_true_eq]
        exact hMem.mp (hMono.mp hW)
    rw [hNoDisp s (le_trans (le_max_right _ _) (le_max_left _ _))] at hTrue
    cases hTrue
  -- Helper: two permanent followers with `e₁ < e₂` cannot have `W e₁ = W e₂`.
  have hFolNeFol : ∀ (s₀ e₁ e₂ g₂ t₂ : ℕ),
      e₁ < e₂ →
      (∀ s ≥ s₀ + 1, shouldDisplace (friedbergState s).1 s e₂ g₂ t₂ = false) →
      W e₁ = W e₂ → False := by
    intro s₀ e₁ e₂ g₂ t₂ hLt hNoDisp hWEq
    have hStab : ∃ s₁, ∀ x ≤ t₂,
        (WStageBool e₁ s₁ x = true ↔ x ∈ W e₁) ∧ (WStageBool e₂ s₁ x = true ↔ x ∈ W e₂) := by
      have hEx : ∀ x ≤ t₂, ∃ sx,
          (WStageBool e₁ sx x = true ↔ x ∈ W e₁) ∧ (WStageBool e₂ sx x = true ↔ x ∈ W e₂) := by
        intro x _
        by_cases hx : x ∈ W e₁
        · have hx2 : x ∈ W e₂ := hWEq ▸ hx
          obtain ⟨s1, hs1⟩ := (mem_W_iff_exists_WStage e₁ x).mp hx
          obtain ⟨s2, hs2⟩ := (mem_W_iff_exists_WStage e₂ x).mp hx2
          exact ⟨max s1 s2,
            ⟨fun _ => hx, fun _ => WStageBool_mono (le_max_left _ _) hs1⟩,
            ⟨fun _ => hx2, fun _ => WStageBool_mono (le_max_right _ _) hs2⟩⟩
        · have hx2 : x ∉ W e₂ := hWEq ▸ hx
          exact ⟨0,
            ⟨fun h => absurd (WStage_subset_W e₁ 0 h) hx, fun h => absurd h hx⟩,
            ⟨fun h => absurd (WStage_subset_W e₂ 0 h) hx2, fun h => absurd h hx2⟩⟩
      classical
      let f : ℕ → ℕ := fun x => if h : x ≤ t₂ then Classical.choose (hEx x h) else 0
      refine ⟨(Finset.range (t₂ + 1)).sup f, fun x hx => ?_⟩
      have hfx : f x ≤ (Finset.range (t₂ + 1)).sup f :=
        Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le hx))
      have hSpec := Classical.choose_spec (hEx x hx)
      have hfxEq : f x = Classical.choose (hEx x hx) := by simp [f, hx]
      exact ⟨⟨fun h => WStage_subset_W e₁ _ h,
          fun hxW => WStageBool_mono (hfxEq ▸ hfx) (hSpec.1.mpr hxW)⟩,
        ⟨fun h => WStage_subset_W e₂ _ h,
          fun hxW => WStageBool_mono (hfxEq ▸ hfx) (hSpec.2.mpr hxW)⟩⟩
    obtain ⟨s₁, hs₁⟩ := hStab
    let s := max s₁ (s₀ + 1)
    have hTrue : shouldDisplace (friedbergState s).1 s e₂ g₂ t₂ = true := by
      rw [shouldDisplace_eq_true_iff]
      refine Or.inr (Or.inl ⟨e₁, hLt, fun x hx => ?_⟩)
      have h1 : WStageBool e₁ s x = true ↔ x ∈ W e₁ :=
        ⟨fun h => WStage_subset_W e₁ s h,
          fun hxW => WStageBool_mono (le_max_left _ _) ((hs₁ x hx).1.mpr hxW)⟩
      have h2 : WStageBool e₂ s x = true ↔ x ∈ W e₂ :=
        ⟨fun h => WStage_subset_W e₂ s h,
          fun hxW => WStageBool_mono (le_max_left _ _) ((hs₁ x hx).2.mpr hxW)⟩
      cases hb1 : WStageBool e₁ s x <;> cases hb2 : WStageBool e₂ s x
      · rfl
      · have : x ∈ W e₁ := hWEq ▸ (h2.mp hb2)
        have hT := h1.mpr this; rw [hb1] at hT; cases hT
      · have : x ∈ W e₂ := hWEq ▸ (h1.mp hb1)
        have hT := h2.mpr this; rw [hb2] at hT; cases hT
      · rfl
    rw [hNoDisp s (le_max_right _ _)] at hTrue
    cases hTrue
  rcases friedbergSet_index_fate hiPos with
    ⟨si, ei, gi, ti, hStayI, hNoDispI, _, hFi⟩ | ⟨di, mi, hSegI, hFi⟩ <;>
  rcases friedbergSet_index_fate hjPos with
    ⟨sj, ej, gj, tj, hStayJ, hNoDispJ, _, hFj⟩ | ⟨dj, mj, hSegJ, hFj⟩
  · -- Both permanent followers
    have hWEq : W ei = W ej := by rw [← hFi, ← hFj, hEq]
    have hENe : ei ≠ ej := by
      let s := max si sj
      have hInv := (friedbergState_inv (s + 1)).2.2.2.2.2.1
      have hI := hStayI s (le_max_left _ _)
      have hJ := hStayJ s (le_max_right _ _)
      have hiLt : i < (friedbergState (s + 1)).1.length := by
        by_contra hGe; rw [List.getElem?_eq_none (Nat.le_of_not_lt hGe)] at hI; cases hI
      have hjLt : j < (friedbergState (s + 1)).1.length := by
        by_contra hGe; rw [List.getElem?_eq_none (Nat.le_of_not_lt hGe)] at hJ; cases hJ
      exact hInv i j hiLt hjLt hNe _ _ hI hJ rfl rfl
    rcases lt_or_gt_of_ne hENe with hLt | hGt
    · exact hFolNeFol sj ei ej gj tj hLt hNoDispJ hWEq
    · exact hFolNeFol si ej ei gi ti hGt hNoDispI hWEq.symm
  · -- `i` follower, `j` segment
    exact hFolNeSeg j i si ei gi ti dj mj hNoDispI hSegJ (by rw [← hFi, hEq, hFj])
  · -- `i` segment, `j` follower
    exact hFolNeSeg i j sj ej gj tj di mi hNoDispJ hSegI (by rw [← hFj, ← hEq, hFi])
  · -- Both permanent segments
    let s := max di dj
    have hInv := (friedbergState_inv s).2.2.2.2.1
    have hI := hSegI s (le_max_left _ _)
    have hJ := hSegJ s (le_max_right _ _)
    have hiLt : i < (friedbergState s).1.length := by
      by_contra hGe; rw [List.getElem?_eq_none (Nat.le_of_not_lt hGe)] at hI; cases hI
    have hjLt : j < (friedbergState s).1.length := by
      by_contra hGe; rw [List.getElem?_eq_none (Nat.le_of_not_lt hGe)] at hJ; cases hJ
    have hmNe : mi ≠ mj := hInv i j hiLt hjLt hNe _ _ hI hJ rfl rfl
    have hSetEq : { x : ℕ | x < mi } = { x : ℕ | x < mj } := by rw [← hFi, ← hFj, hEq]
    rcases lt_or_gt_of_ne hmNe with hlt | hgt
    · have : mi ∈ ({ x : ℕ | x < mj } : Set ℕ) := hlt
      rw [← hSetEq] at this
      exact Nat.lt_irrefl mi this
    · have : mj ∈ ({ x : ℕ | x < mi } : Set ℕ) := hgt
      rw [hSetEq] at this
      exact Nat.lt_irrefl mj this

/-- **Friedberg Theorem III — Surjectivity:** every recursively enumerable set `A` appears
in `friedbergSet`. -/
theorem friedbergSet_surjective : ∀ A : Set ℕ, IsRE A → ∃ i : ℕ, friedbergSet i = A := by
  intro A hARE
  by_cases hUniv : A = Set.univ
  · exact ⟨0, by rw [friedbergSet_zero, hUniv]⟩
  by_cases hSegHit : ∃ s u, u ∈ (friedbergState s).1 ∧ u.1.1 = 2 ∧ { x : ℕ | x < u.1.2 } = A
  · obtain ⟨s, u, huMem, hu2, hSetA⟩ := hSegHit
    obtain ⟨i, hi, hiEq⟩ := List.getElem_of_mem huMem
    have hAt : (friedbergState s).1[i]? = some u := by rw [List.getElem?_eq_getElem hi, hiEq]
    have hiPos : 0 < i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      subst hi0
      have h0 := (friedbergState_inv s).2.1
      rw [h0, Option.some.injEq] at hAt; subst hAt; simp [mkAllNat] at hu2
    rcases friedbergSet_index_fate hiPos with
      ⟨s₀, e, g, t, hStay, _, _, _⟩ | ⟨d, m, hSeg, hFi⟩
    · -- Impossible: a segment entry can never become a follower again!
      exfalso
      have hPerm : ∀ k ≥ s, (friedbergState k).1[i]? = some u := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => exact hAt
        | succ n _ ih =>
          exact (friedbergState_step_entry ih).2 (by intro hc; rw [hu2] at hc; cases hc.1)
      let k := max s (s₀ + 1)
      have h1 := hPerm k (le_max_left _ _)
      have h2 := hStay (k - 1) (by omega)
      have hkEq : k - 1 + 1 = k := by omega
      rw [hkEq] at h2
      rw [h1, Option.some.injEq] at h2
      subst h2; simp [mkFollower] at hu2
    · have hPerm : ∀ k ≥ s, (friedbergState k).1[i]? = some u := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => exact hAt
        | succ n _ ih =>
          exact (friedbergState_step_entry ih).2 (by intro hc; rw [hu2] at hc; cases hc.1)
      let k := max s d
      have h1 := hPerm k (le_max_left _ _)
      have h2 := hSeg k (le_max_right _ _)
      rw [h1, Option.some.injEq] at h2
      have hmEq : m = u.1.2 := by
        have := congrArg (fun z : Entry => z.1.2) h2
        simpa [mkSegment] using this.symm
      exact ⟨i, by rw [hFi, hmEq, hSetA]⟩
  -- Main case: `A ≠ Set.univ` and no displaced segment ever equals `A`.
  push Not at hSegHit
  classical
  -- Choose the least Gödel index `e` with `W e = A`.
  let e : ℕ := Nat.find hARE
  have heEq : W e = A := Nat.find_spec hARE
  have heMin : ∀ e' < e, W e' ≠ A := fun e' hlt => Nat.find_min hARE hlt
  -- Choose the least missing element `gStar ∉ A`.
  have hMissEx : ∃ x, x ∉ A := by
    by_contra hAll
    push Not at hAll
    exact hUniv (Set.eq_univ_of_forall hAll)
  let gStar : ℕ := Nat.find hMissEx
  have hgNotA : gStar ∉ A := Nat.find_spec hMissEx
  have hBelowA : ∀ x < gStar, x ∈ A := fun x hx => by
    by_contra hxNot
    exact Nat.find_min hMissEx hx hxNot
  -- For each `e' < e`, pick a witnessing disagreement `d(e')` and stage where it settles.
  have hDiffEx : ∀ e' < e, ∃ d s,
      (∀ u ≥ s, WStageBool e' u d ≠ WStageBool e u d) := by
    intro e' hlt
    have hNe : W e' ≠ W e := heEq.symm ▸ heMin e' hlt
    have hEx : ∃ d, ¬ (d ∈ W e' ↔ d ∈ W e) := by
      by_contra hAll; push Not at hAll; exact hNe (Set.ext hAll)
    obtain ⟨d, hd⟩ := hEx
    by_cases h1 : d ∈ W e'
    · have h2 : d ∉ W e := fun h => hd (iff_of_true h1 h)
      obtain ⟨s, hs⟩ := (mem_W_iff_exists_WStage e' d).mp h1
      refine ⟨d, s, fun u hu => ?_⟩
      have hT : WStageBool e' u d = true := WStageBool_mono hu hs
      have hF : WStageBool e u d = false := by
        cases hc : WStageBool e u d
        · rfl
        · exact absurd (WStage_subset_W e u hc) h2
      rw [hT, hF]; decide
    · have h2 : d ∈ W e := by
        by_contra h2; exact hd (iff_of_false h1 h2)
      obtain ⟨s, hs⟩ := (mem_W_iff_exists_WStage e d).mp h2
      refine ⟨d, s, fun u hu => ?_⟩
      have hT : WStageBool e u d = true := WStageBool_mono hu hs
      have hF : WStageBool e' u d = false := by
        cases hc : WStageBool e' u d
        · rfl
        · exact absurd (WStage_subset_W e' u hc) h1
      rw [hF, hT]; decide
  -- Bound `D` on disagreement witnesses and stage `sDiff` where all `e' < e` disagree permanently.
  let dWit : ℕ → ℕ := fun e' => if h : e' < e then Classical.choose (hDiffEx e' h) else 0
  let sWit : ℕ → ℕ := fun e' =>
    if h : e' < e then Classical.choose (Classical.choose_spec (hDiffEx e' h)) else 0
  let D : ℕ := (Finset.range e).sup dWit
  let sDiff : ℕ := (Finset.range e).sup sWit
  have hD2aBlocked : ∀ u ≥ sDiff, ∀ t ≥ D,
      ¬ ∃ e' < e, ∀ x ≤ t, WStageBool e' u x = WStageBool e u x := by
    intro u hu t ht ⟨e', he'Lt, hAgr⟩
    have hdLe : dWit e' ≤ D := Finset.le_sup (f := dWit) (Finset.mem_range.mpr he'Lt)
    have hsLe : sWit e' ≤ sDiff := Finset.le_sup (f := sWit) (Finset.mem_range.mpr he'Lt)
    have hSpec := Classical.choose_spec (Classical.choose_spec (hDiffEx e' he'Lt))
    have hdEq : dWit e' = Classical.choose (hDiffEx e' he'Lt) := by simp [dWit, he'Lt]
    have hsEq : sWit e' = Classical.choose (Classical.choose_spec (hDiffEx e' he'Lt)) := by
      simp [sWit, he'Lt]
    have hNe := hSpec u (by omega)
    exact hNe (hAgr (Classical.choose (hDiffEx e' he'Lt)) (by omega))
  -- Stage `sBelow` where all `x < gStar` have entered `WStage e`.
  have hBelowEx : ∀ x < gStar, ∃ sx, WStageBool e sx x = true := by
    intro x hx
    exact (mem_W_iff_exists_WStage e x).mp (heEq.symm ▸ hBelowA x hx)
  let sBelFn : ℕ → ℕ := fun x => if h : x < gStar then Classical.choose (hBelowEx x h) else 0
  let sBelow : ℕ := (Finset.range gStar).sup sBelFn
  have hBelowReady : ∀ u ≥ sBelow, ∀ x < gStar, WStageBool e u x = true := by
    intro u hu x hx
    have hLe : sBelFn x ≤ sBelow := Finset.le_sup (f := sBelFn) (Finset.mem_range.mpr hx)
    have hSpec := Classical.choose_spec (hBelowEx x hx)
    have hEq : sBelFn x = Classical.choose (hBelowEx x hx) := by simp [sBelFn, hx]
    exact WStageBool_mono (by omega) hSpec
  -- Also handle the case `A ≠ { x | x < gStar }` by picking `yStar > gStar` with `yStar ∈ A`.
  have hSegBlockedEx : ∃ Y sSeg, sBelow ≤ sSeg ∧ gStar ≤ Y ∧
      ∀ u ≥ sSeg, ∀ t ≥ Y,
        ¬ ∃ w ∈ (friedbergState u).1, w.1.1 = 2 ∧
          ∀ x ≤ t, decide (x < w.1.2) = WStageBool e u x := by
    by_cases hIsSeg : A = { x : ℕ | x < gStar }
    · refine ⟨gStar, sBelow, le_rfl, le_rfl, fun u hu t ht ⟨w, hwMem, hw2, hAgr⟩ => ?_⟩
      have hmNe : w.1.2 ≠ gStar := by
        intro hmEq
        exact hSegHit u w hwMem hw2 (by rw [hmEq, hIsSeg])
      rcases lt_or_gt_of_ne hmNe with hlt | hgt
      · have hW := hBelowReady u hu w.1.2 hlt
        have hEq := hAgr w.1.2 (by omega)
        simp [hW] at hEq
      · have hW : WStageBool e u gStar = false := by
          cases hc : WStageBool e u gStar
          · rfl
          · exact absurd (heEq ▸ WStage_subset_W e u hc) hgNotA
        have hEq := hAgr gStar ht
        simp [hgt, hW] at hEq
    · have hYEx : ∃ y, gStar < y ∧ y ∈ A := by
        by_contra hNone
        push Not at hNone
        apply hIsSeg
        ext x
        constructor
        · intro hxA
          by_contra hGe
          have hLe : gStar ≤ x := Nat.le_of_not_lt hGe
          rcases lt_or_eq_of_le hLe with hlt | rfl
          · exact hNone x hlt hxA
          · exact hgNotA hxA
        · intro hlt; exact hBelowA x hlt
      obtain ⟨yStar, hyGt, hyA⟩ := hYEx
      obtain ⟨sy, hsy⟩ := (mem_W_iff_exists_WStage e yStar).mp (heEq.symm ▸ hyA)
      refine ⟨yStar, max sBelow sy, le_max_left _ _, Nat.le_of_lt hyGt,
        fun u hu t ht ⟨w, _, _, hAgr⟩ => ?_⟩
      rcases lt_trichotomy w.1.2 gStar with hlt | hmEq | hgt
      · have hW := hBelowReady u (le_trans (le_max_left _ _) hu) w.1.2 hlt
        have hEq := hAgr w.1.2 (by omega)
        simp [hW] at hEq
      · have hW := WStageBool_mono (le_trans (le_max_right _ _) hu) hsy
        have hEq := hAgr yStar ht
        rw [hmEq] at hEq
        have hNotLt : ¬ yStar < gStar := by omega
        simp [hNotLt, hW] at hEq
      · have hW : WStageBool e u gStar = false := by
          cases hc : WStageBool e u gStar
          · rfl
          · exact absurd (heEq ▸ WStage_subset_W e u hc) hgNotA
        have hEq := hAgr gStar (by omega)
        simp [hgt, hW] at hEq
  obtain ⟨Y, sSeg, hsBelowLe, hgLeY, hD2bBlocked⟩ := hSegBlockedEx
  -- Choose `s₀` past all thresholds; track the active follower of `e` at stage `s₀ + 1`.
  let s₀ : ℕ := max (max e (max sDiff sSeg)) (max D Y)
  have heLeS0 : e ≤ s₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  obtain ⟨i0, g0, t0, hi0⟩ := friedbergState_hasActiveFollower heLeS0
  have hi0Pos : 0 < i0 := by
    by_contra h0
    have hEq0 : i0 = 0 := by omega
    subst hEq0
    have hAt0 := (friedbergState_inv (s₀ + 1)).2.1
    rw [hAt0, Option.some.injEq] at hi0; simp [mkAllNat, mkFollower] at hi0
  -- Check whether `i0` survives forever or is displaced at some stage `u₀ ≥ s₀ + 1`.
  by_cases hI0Disp : ∃ u ≥ s₀ + 1,
      shouldDisplace (friedbergState u).1 u e g0 t0 = true
  · -- At the least stage `u₀ ≥ s₀ + 1` where `i0` is displaced, `e` receives a fresh
    -- follower `i*` at stage `u₀ + 1` with `g = gStar` and `t = u₀`, which is never displaced.
    let u₀ : ℕ := Nat.find hI0Disp
    obtain ⟨hu0Ge, hu0True⟩ := Nat.find_spec hI0Disp
    have hI0AtU0 : (friedbergState u₀).1[i0]? = some (mkFollower e g0 t0) := by
      have hStay : ∀ s, s₀ ≤ s → s < u₀ →
          (friedbergState (s + 1)).1[i0]? = some (mkFollower e g0 t0) := by
        intro s hs1 hs2
        induction s, hs1 using Nat.le_induction with
        | base => exact hi0
        | succ k hk ih =>
          have hMin := Nat.find_min hI0Disp hs2
          push Not at hMin
          have hF : shouldDisplace (friedbergState (k + 1)).1 (k + 1) e g0 t0 = false :=
            Bool.eq_false_iff.mpr (hMin (by omega))
          exact (friedbergState_step_entry (ih (Nat.lt_of_succ_lt hs2))).2
            (by simp [mkFollower, hF])
      have hSub : u₀ - 1 + 1 = u₀ := by omega
      rw [← hSub]
      exact hStay (u₀ - 1) (by omega) (by omega)
    -- At stage `u₀`, `i0` is displaced into a segment, so after `displacePass` there is
    -- NO active follower of `e` (by uniqueness of active followers in `friedbergState u₀`).
    obtain ⟨m0, _, _, _, hi0Seg⟩ := (friedbergState_step_entry hI0AtU0).1 ⟨rfl, hu0True⟩
    have heLeU0 : e ≤ u₀ := by omega
    obtain ⟨iStar, gStar', tStar', hiStar⟩ := friedbergState_hasActiveFollower heLeU0
    -- Show `iStar` MUST be newly allocated at stage `u₀` (hence `gStar' = firstMissing e u₀`,
    -- `tStar' = u₀`)!
    have hiStarNone : (friedbergState u₀).1[iStar]? = none := by
      cases hOld : (friedbergState u₀).1[iStar]? with
      | none => rfl
      | some w =>
        exfalso
        have hwKeep : w = mkFollower e gStar' tStar' := by
          by_cases hc : w.1.1 = 1 ∧ shouldDisplace (friedbergState u₀).1 u₀ w.1.2 w.2.1 w.2.2 = true
          · obtain ⟨mw, _, _, _, hmw⟩ := (friedbergState_step_entry hOld).1 hc
            rw [hmw, Option.some.injEq] at hiStar; simp [mkSegment, mkFollower] at hiStar
          · have hKeep := (friedbergState_step_entry hOld).2 hc
            rw [hKeep, Option.some.injEq] at hiStar; exact hiStar
        subst hwKeep
        have hiStarNeI0 : iStar ≠ i0 := by
          intro hEq; subst hEq
          rw [hi0Seg, Option.some.injEq] at hiStar; simp [mkSegment, mkFollower] at hiStar
        have hiStarLt : iStar < (friedbergState u₀).1.length := by
          by_contra hGe; rw [List.getElem?_eq_none (Nat.le_of_not_lt hGe)] at hOld; cases hOld
        have hi0Lt : i0 < (friedbergState u₀).1.length := by
          by_contra hGe; rw [List.getElem?_eq_none (Nat.le_of_not_lt hGe)] at hI0AtU0; cases hI0AtU0
        exact (friedbergState_inv u₀).2.2.2.2.2.1 iStar i0 hiStarLt hi0Lt hiStarNeI0
          _ _ hOld hI0AtU0 rfl rfl rfl
    obtain ⟨eNew, _, hNewEq⟩ := friedbergState_new_alloc hiStarNone hiStar
    have heNewEq : eNew = e := by
      have := congrArg (fun z : Entry => z.1.2) hNewEq
      simpa [mkFollower] using this.symm
    subst heNewEq
    have hgEq : gStar' = firstMissing e u₀ := by
      have := congrArg (fun z : Entry => z.2.1) hNewEq
      simpa [mkFollower] using this
    have htEq : tStar' = u₀ := by
      have := congrArg (fun z : Entry => z.2.2) hNewEq
      simpa [mkFollower] using this
    subst hgEq; subst htEq
    -- Moreover `firstMissing e u₀ = gStar`!
    have hFirstEq : firstMissing e u₀ = gStar := by
      obtain ⟨_, hFmF, hFmBelow⟩ := firstMissing_spec e u₀
      have hu0Below : sBelow ≤ u₀ := by
        have : sSeg ≤ s₀ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
        omega
      rcases lt_trichotomy (firstMissing e u₀) gStar with hlt | hEq | hgt
      · have hT := hBelowReady u₀ hu0Below (firstMissing e u₀) hlt
        rw [hFmF] at hT; cases hT
      · exact hEq
      · have hT := hFmBelow gStar hgt
        exact absurd (heEq ▸ WStage_subset_W e u₀ hT) hgNotA
    rw [hFirstEq] at hiStar
    -- Show `iStar` is NEVER displaced at any stage `u ≥ u₀ + 1`!
    have hNeverDisp : ∀ u ≥ u₀ + 1,
        shouldDisplace (friedbergState u).1 u e gStar u₀ = false := by
      intro u hu
      cases hc : shouldDisplace (friedbergState u).1 u e gStar u₀
      · rfl
      · exfalso
        rw [shouldDisplace_eq_true_iff] at hc
        rcases hc with h1 | h2 | h3
        · exact hgNotA (heEq ▸ WStage_subset_W e u h1)
        · have hsDiffLe : sDiff ≤ s₀ :=
            le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
          have hDLe : D ≤ s₀ := le_trans (le_max_left _ _) (le_max_right _ _)
          exact hD2aBlocked u (by omega) u₀ (by omega) h2
        · have hsSegLe : sSeg ≤ s₀ :=
            le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
          have hYLe : Y ≤ s₀ := le_trans (le_max_right _ _) (le_max_right _ _)
          exact hD2bBlocked u (by omega) u₀ (by omega) h3
    have hStayStar : ∀ s ≥ u₀, (friedbergState (s + 1)).1[iStar]? = some (mkFollower e gStar u₀) := by
      intro s hs
      induction s, hs using Nat.le_induction with
      | base => exact hiStar
      | succ k hk ih =>
        exact (friedbergState_step_entry ih).2 (by simp [mkFollower, hNeverDisp (k + 1) (by omega)])
    have hiStarPos : 0 < iStar := by
      by_contra h0
      have hEq0 : iStar = 0 := by omega
      subst hEq0
      have hAt0 := (friedbergState_inv (u₀ + 1)).2.1
      rw [hAt0, Option.some.injEq] at hiStar; simp [mkAllNat, mkFollower] at hiStar
    rcases friedbergSet_index_fate hiStarPos with
      ⟨s1, e1, g1, t1, hStay1, _, _, hFiStar⟩ | ⟨d1, m1, hSeg1, _⟩
    · let k := max u₀ s1
      have hA := hStayStar k (le_max_left _ _)
      have hB := hStay1 k (le_max_right _ _)
      rw [hA, Option.some.injEq] at hB
      have he1Eq : e1 = e := by
        have := congrArg (fun z : Entry => z.1.2) hB
        simpa [mkFollower] using this.symm
      exact ⟨iStar, by rw [hFiStar, he1Eq, heEq]⟩
    · exfalso
      let k := max u₀ d1
      have hA := hStayStar k (le_max_left _ _)
      have hB := hSeg1 (k + 1) (by omega)
      rw [hA, Option.some.injEq] at hB
      simp [mkFollower, mkSegment] at hB
  · -- `i0` is never displaced after `s₀`, so `friedbergSet i0 = W e = A`!
    push Not at hI0Disp
    have hStay0 : ∀ s ≥ s₀, (friedbergState (s + 1)).1[i0]? = some (mkFollower e g0 t0) := by
      intro s hs
      induction s, hs using Nat.le_induction with
      | base => exact hi0
      | succ k hk ih =>
        have hF : shouldDisplace (friedbergState (k + 1)).1 (k + 1) e g0 t0 = false :=
          Bool.eq_false_iff.mpr (hI0Disp (k + 1) (by omega))
        exact (friedbergState_step_entry ih).2 (by simp [mkFollower, hF])
    rcases friedbergSet_index_fate hi0Pos with
      ⟨s1, e1, g1, t1, hStay1, _, _, hFi0⟩ | ⟨d1, m1, hSeg1, _⟩
    · let k := max s₀ s1
      have hA := hStay0 k (le_max_left _ _)
      have hB := hStay1 k (le_max_right _ _)
      rw [hA, Option.some.injEq] at hB
      have he1Eq : e1 = e := by
        have := congrArg (fun z : Entry => z.1.2) hB
        simpa [mkFollower] using this.symm
      exact ⟨i0, by rw [hFi0, he1Eq, heEq]⟩
    · exfalso
      let k := max s₀ d1
      have hA := hStay0 k (le_max_left _ _)
      have hB := hSeg1 (k + 1) (by omega)
      rw [hA, Option.some.injEq] at hB
      simp [mkFollower, mkSegment] at hB

/-- **Friedberg (1958) Theorem III (Enumeration Without Duplication):** `friedbergSet` is a
Friedberg numbering of all recursively enumerable sets. -/
theorem friedberg58_theorem_iii_unique_enum : IsFriedbergNumbering friedbergSet :=
  ⟨friedbergSet_reFam, friedbergSet_surjective, friedbergSet_injective⟩

/-- **Friedberg Theorem III & Strict Non-Acceptability Contrast:**
There exists a uniformly RE duplication-free enumeration `friedbergSet` of all RE sets,
and it strictly separates from the standard Gödel numbering `W` by having neither
computable self-padding nor any computable translation from `W`. -/
theorem friedberg58_theorem_iii_and_non_acceptable :
    IsFriedbergNumbering friedbergSet ∧
    HasSelfPadding W ∧
    ¬ HasSelfPadding friedbergSet ∧
    ¬ ∃ t : ℕ → ℕ, Computable t ∧ ∀ e : ℕ, W e = friedbergSet (t e) :=
  ⟨friedberg58_theorem_iii_unique_enum,
   W_hasSelfPadding,
   not_hasSelfPadding_of_injective friedbergSet_injective,
   no_computable_translation_W_to_injective friedbergSet_injective⟩

end PNP.Friedberg58
