/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.Reduce
import Mathlib.Computability.Halting
import Mathlib.Data.Set.Finite.Basic

/-!
# Myhill (`1955`) Reducibilities, Recursive Isomorphism, & Productive/Creative Sets Core

Foundational computability core for John Myhill, *"Creative sets"*, *Zeitschrift für Mathematische
Logik und Grundlagen der Mathematik* 1(2):97–108 (1955) (`doi:10.1002/malq.19550010205`), built
directly on Mathlib's `Nat.Partrec.Code`, `Computable`, `REPred`, and `Mathlib.Computability.Reduce`
infrastructure.

## Main Definitions & Results

1. **Standard r.e. indexing & diagonal halting set:**
   - `W e` (`{x | (Code.eval (ofNat Code e) x).Dom}`), `rePred_W`, and `rePred_iff_exists_W`.
   - Diagonal halting set `K := {e | e ∈ W e}` and `K_re : REPred K`.
2. **Reducibilities & recursive isomorphism on `Set ℕ`:**
   - `ManyOneRed`, `ManyOneEquiv`, `OneOneRed`, `OneOneEquiv`, and `RecIso`, together with
     equivalence-relation instances, bridges to Mathlib's `ManyOneReducible` / `OneOneReducible`,
     and automatic computability of inverses of computable bijections
     (`computable_symm_of_computable_equiv`).
3. **Productive, completely productive, & creative sets:**
   - `IsProductiveFn`, `IsProductive`, `IsCompletelyProductiveFn`, `IsCompletelyProductive`, and
     `IsCreative`.
   - `myhill55_halting_is_creative`: `K` is creative with completely productive witness `id` on
     `Kᶜ`.
   - `productive_not_re` and `creative_not_computable`.
   - `manyOneRed_preserves_productive` and `manyOneRed_preserves_completely_productive` (upward
     invariance under many-one reducibility via uniform `s-m-n` preimage codes).
   - `productive_contains_infinite_re`: every productive set contains an infinite recursively
     enumerable subset, constructed via iterated `s-m-n` element-insertion chains (`prodChain`).

## Prior-Art Note

Mathlib provides `Nat.Partrec.Code`, `Computable`, `REPred`, `ManyOneReducible`, `OneOneReducible`,
and Kleene's recursion theorem (`Nat.Partrec.Code.fixed_point₂`); classical computability libraries
in Coq and Isabelle also study reducibilities and productive/creative sets. This module packages
the `Set ℕ` interface and core theorems leading to Myhill's Isomorphism Theorem and the 5-way
creative completeness characterization in the companion modules.
-/

namespace PNP.Myhill55

open Denumerable Encodable
open Nat.Partrec (Code)
open Nat.Partrec.Code

/-! ## Section 1: Standard Recursively Enumerable Indexing `W` and Halting Set `K` -/

/-- The `e`-th recursively enumerable set `W_e`, defined as the halting domain of `ofNat Code e`. -/
def W (e : ℕ) : Set ℕ :=
  {x | (Code.eval (ofNat Code e) x).Dom}

/-- Membership characterization of `W e` in terms of `Code.eval`. -/
@[simp] theorem mem_W_iff (e x : ℕ) :
    x ∈ W e ↔ (Code.eval (ofNat Code e) x).Dom :=
  Iff.rfl

/-- Membership characterization of `W (encode c)` for a concrete `Nat.Partrec.Code`. -/
@[simp] theorem mem_W_encode_iff (c : Code) (x : ℕ) :
    x ∈ W (encode c) ↔ (Code.eval c x).Dom := by
  simp [W]

/-- Every indexed set `W e` is recursively enumerable (`REPred`). -/
theorem rePred_W (e : ℕ) : REPred (W e) :=
  (Code.eval_part.comp (Computable.const (ofNat Code e)) Computable.id).dom_re

/-- A predicate on `ℕ` is recursively enumerable iff it equals `W e` for some index `e`. -/
theorem rePred_iff_exists_W {A : Set ℕ} : REPred A ↔ ∃ e : ℕ, W e = A := by
  constructor
  · intro hA
    have hpart : Nat.Partrec (fun x : ℕ => Part.assert (x ∈ A) fun _ => Part.some 0) := by
      have h1 : Partrec (fun x : ℕ => Part.assert (x ∈ A) fun _ => Part.some 0) :=
        (hA.map (Computable.const 0).to₂).of_eq fun x =>
          Part.ext fun n => by
            simp only [Part.mem_map_iff, Part.mem_assert_iff, Part.mem_some_iff,
              exists_prop, exists_const]
            exact ⟨fun ⟨h, hn⟩ => ⟨h.1, hn.symm⟩, fun ⟨h, hn⟩ => ⟨⟨h, trivial⟩, hn.symm⟩⟩
      exact Partrec.nat_iff.mp h1
    obtain ⟨c, hc⟩ := Code.exists_code.mp hpart
    refine ⟨encode c, Set.ext fun x => ?_⟩
    simp [hc]
    exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, trivial⟩⟩
  · rintro ⟨e, rfl⟩
    exact rePred_W e

/-- Equality on `ℕ × ℕ` has a computable Boolean decider. -/
theorem computable_nat_eq_decide : Computable (fun p : ℕ × ℕ => decide (p.1 = p.2)) :=
  (PrimrecPred.computablePred (Primrec.eq (α := ℕ))).decide

/-- The range of any total computable function `f : ℕ → ℕ` is recursively enumerable. -/
theorem range_computable_re {f : ℕ → ℕ} (hf : Computable f) : REPred (Set.range f) := by
  have hdec : Computable₂ (fun x n : ℕ => decide (f n = x)) :=
    computable_nat_eq_decide.comp ((hf.comp Computable.snd).pair Computable.fst)
  let p : ℕ → ℕ →. Bool := fun x n => Part.some (decide (f n = x))
  have hr : Partrec (fun x : ℕ => Nat.rfind (p x)) :=
    Partrec.rfind hdec.partrec₂
  refine REPred.of_eq hr.dom_re fun x => ?_
  have hdom : (Nat.rfind (p x)).Dom ↔ ∃ n, f n = x := by
    rw [Nat.rfind_dom]
    constructor
    · rintro ⟨n, hn, _⟩
      exact ⟨n, of_decide_eq_true (Part.mem_some_iff.mp hn).symm⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, Part.mem_some_iff.mpr (decide_eq_true hn).symm, fun _ => trivial⟩
  exact hdom

/-- The diagonal halting set `K := {e | e ∈ W e}`. -/
def K : Set ℕ :=
  {e | e ∈ W e}

/-- Membership characterization of the diagonal halting set `K`. -/
@[simp] theorem mem_K_iff (e : ℕ) : e ∈ K ↔ e ∈ W e :=
  Iff.rfl

/-- The diagonal halting set `K` is recursively enumerable. -/
theorem K_re : REPred K :=
  (Code.eval_part.comp (Computable.ofNat Code) Computable.id).dom_re

/-! ## Section 2: Many-One Reducibility, One-One Reducibility, and Recursive Isomorphism -/

/-- `A` is many-one reducible to `B` (`A ≤_m B`) via a total computable reduction `f : ℕ → ℕ`. -/
def ManyOneRed (A B : Set ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Computable f ∧ ∀ x, x ∈ A ↔ f x ∈ B

/-- `A` and `B` are many-one equivalent (`A ≡_m B`). -/
def ManyOneEquiv (A B : Set ℕ) : Prop :=
  ManyOneRed A B ∧ ManyOneRed B A

/-- `A` is one-one reducible to `B` (`A ≤_1 B`) via an injective total computable function. -/
def OneOneRed (A B : Set ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Computable f ∧ Function.Injective f ∧ ∀ x, x ∈ A ↔ f x ∈ B

/-- `A` and `B` are one-one equivalent (`A ≡_1 B`). -/
def OneOneEquiv (A B : Set ℕ) : Prop :=
  OneOneRed A B ∧ OneOneRed B A

/-- `A` and `B` are recursively isomorphic (`A ≡ B`) via a computable bijection `p : ℕ ≃ ℕ`
with computable inverse `p.symm`. -/
def RecIso (A B : Set ℕ) : Prop :=
  ∃ p : ℕ ≃ ℕ, Computable p ∧ Computable p.symm ∧ ∀ x, x ∈ A ↔ p x ∈ B

/-- `ManyOneRed` agrees with Mathlib's `ManyOneReducible` on `Set ℕ`. -/
theorem manyOneRed_iff_mathlib (A B : Set ℕ) : ManyOneRed A B ↔ ManyOneReducible A B :=
  Iff.rfl

/-- `OneOneRed` agrees with Mathlib's `OneOneReducible` on `Set ℕ`. -/
theorem oneOneRed_iff_mathlib (A B : Set ℕ) : OneOneRed A B ↔ OneOneReducible A B :=
  Iff.rfl

/-- `ManyOneEquiv` agrees with Mathlib's `_root_.ManyOneEquiv` on `Set ℕ`. -/
theorem manyOneEquiv_iff_mathlib (A B : Set ℕ) : ManyOneEquiv A B ↔ _root_.ManyOneEquiv A B :=
  Iff.rfl

/-- `OneOneEquiv` agrees with Mathlib's `_root_.OneOneEquiv` on `Set ℕ`. -/
theorem oneOneEquiv_iff_mathlib (A B : Set ℕ) : OneOneEquiv A B ↔ _root_.OneOneEquiv A B :=
  Iff.rfl

/-- Any computable bijection `p : ℕ ≃ ℕ` automatically has a computable inverse `p.symm`
by unbounded search `Nat.find` for the unique preimage. -/
theorem computable_symm_of_computable_equiv {p : ℕ ≃ ℕ} (hp : Computable p) :
    Computable p.symm := by
  have hrel : ComputablePred (fun q : ℕ × ℕ => p q.2 = q.1) :=
    (computable_nat_eq_decide.comp ((hp.comp Computable.snd).pair Computable.fst)).computablePred
  have hex : ∀ y : ℕ, ∃ x : ℕ, p x = y := fun y => ⟨p.symm y, p.apply_symm_apply y⟩
  have hfind : Computable (fun y : ℕ => Nat.find (hex y)) :=
    Computable.find hrel hex
  refine hfind.of_eq fun y => ?_
  have hspec : p (Nat.find (hex y)) = y := Nat.find_spec (hex y)
  exact p.injective (by rw [p.apply_symm_apply, hspec])

/-- Reflexivity of `ManyOneRed`. -/
theorem ManyOneRed.refl (A : Set ℕ) : ManyOneRed A A :=
  ⟨id, Computable.id, fun _ => Iff.rfl⟩

/-- Transitivity of `ManyOneRed`. -/
theorem ManyOneRed.trans {A B C : Set ℕ} (hAB : ManyOneRed A B) (hBC : ManyOneRed B C) :
    ManyOneRed A C := by
  rcases hAB with ⟨f, hf, hAf⟩
  rcases hBC with ⟨g, hg, hBg⟩
  exact ⟨g ∘ f, hg.comp hf, fun x => (hAf x).trans (hBg (f x))⟩

/-- Reflexivity of `ManyOneEquiv`. -/
theorem ManyOneEquiv.refl (A : Set ℕ) : ManyOneEquiv A A :=
  ⟨ManyOneRed.refl A, ManyOneRed.refl A⟩

/-- Symmetry of `ManyOneEquiv`. -/
theorem ManyOneEquiv.symm {A B : Set ℕ} (h : ManyOneEquiv A B) : ManyOneEquiv B A :=
  ⟨h.2, h.1⟩

/-- Transitivity of `ManyOneEquiv`. -/
theorem ManyOneEquiv.trans {A B C : Set ℕ} (hAB : ManyOneEquiv A B) (hBC : ManyOneEquiv B C) :
    ManyOneEquiv A C :=
  ⟨hAB.1.trans hBC.1, hBC.2.trans hAB.2⟩

/-- `ManyOneEquiv` is an equivalence relation on `Set ℕ`. -/
theorem manyOneEquiv_equivalence : Equivalence ManyOneEquiv :=
  ⟨ManyOneEquiv.refl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- Reflexivity of `OneOneRed`. -/
theorem OneOneRed.refl (A : Set ℕ) : OneOneRed A A :=
  ⟨id, Computable.id, Function.injective_id, fun _ => Iff.rfl⟩

/-- Transitivity of `OneOneRed`. -/
theorem OneOneRed.trans {A B C : Set ℕ} (hAB : OneOneRed A B) (hBC : OneOneRed B C) :
    OneOneRed A C := by
  rcases hAB with ⟨f, hf, hfi, hAf⟩
  rcases hBC with ⟨g, hg, hgi, hBg⟩
  exact ⟨g ∘ f, hg.comp hf, hgi.comp hfi, fun x => (hAf x).trans (hBg (f x))⟩

/-- Every one-one reduction is in particular a many-one reduction. -/
theorem OneOneRed.toManyOneRed {A B : Set ℕ} (h : OneOneRed A B) : ManyOneRed A B := by
  rcases h with ⟨f, hf, _, hAB⟩
  exact ⟨f, hf, hAB⟩

/-- Reflexivity of `OneOneEquiv`. -/
theorem OneOneEquiv.refl (A : Set ℕ) : OneOneEquiv A A :=
  ⟨OneOneRed.refl A, OneOneRed.refl A⟩

/-- Symmetry of `OneOneEquiv`. -/
theorem OneOneEquiv.symm {A B : Set ℕ} (h : OneOneEquiv A B) : OneOneEquiv B A :=
  ⟨h.2, h.1⟩

/-- Transitivity of `OneOneEquiv`. -/
theorem OneOneEquiv.trans {A B C : Set ℕ} (hAB : OneOneEquiv A B) (hBC : OneOneEquiv B C) :
    OneOneEquiv A C :=
  ⟨hAB.1.trans hBC.1, hBC.2.trans hAB.2⟩

/-- `OneOneEquiv` is an equivalence relation on `Set ℕ`. -/
theorem oneOneEquiv_equivalence : Equivalence OneOneEquiv :=
  ⟨OneOneEquiv.refl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- One-one equivalence implies many-one equivalence. -/
theorem OneOneEquiv.toManyOneEquiv {A B : Set ℕ} (h : OneOneEquiv A B) : ManyOneEquiv A B :=
  ⟨h.1.toManyOneRed, h.2.toManyOneRed⟩

/-- Reflexivity of `RecIso`. -/
theorem RecIso.refl (A : Set ℕ) : RecIso A A :=
  ⟨Equiv.refl ℕ, Computable.id, Computable.id, fun _ => Iff.rfl⟩

/-- Symmetry of `RecIso`. -/
theorem RecIso.symm {A B : Set ℕ} (h : RecIso A B) : RecIso B A := by
  rcases h with ⟨p, hp, hps, hAB⟩
  refine ⟨p.symm, hps, hp, fun y => ?_⟩
  simpa using (hAB (p.symm y)).symm

/-- Transitivity of `RecIso`. -/
theorem RecIso.trans {A B C : Set ℕ} (hAB : RecIso A B) (hBC : RecIso B C) : RecIso A C := by
  rcases hAB with ⟨p, hp, hps, h1⟩
  rcases hBC with ⟨q, hq, hqs, h2⟩
  exact ⟨p.trans q, hq.comp hp, hps.comp hqs, fun x => (h1 x).trans (h2 (p x))⟩

/-- `RecIso` is an equivalence relation on `Set ℕ`. -/
theorem recIso_equivalence : Equivalence RecIso :=
  ⟨RecIso.refl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- Recursive isomorphism immediately implies one-one equivalence. -/
theorem RecIso.toOneOneEquiv {A B : Set ℕ} (h : RecIso A B) : OneOneEquiv A B := by
  rcases h with ⟨p, hp, hps, hAB⟩
  refine ⟨⟨p, hp, p.injective, hAB⟩, ⟨p.symm, hps, p.symm.injective, fun y => ?_⟩⟩
  simpa using (hAB (p.symm y)).symm

/-- `ManyOneRed` respects set complements. -/
theorem ManyOneRed.compl {A B : Set ℕ} (h : ManyOneRed A B) : ManyOneRed Aᶜ Bᶜ := by
  rcases h with ⟨f, hf, hAB⟩
  exact ⟨f, hf, fun x => not_congr (hAB x)⟩

/-- `OneOneRed` respects set complements. -/
theorem OneOneRed.compl {A B : Set ℕ} (h : OneOneRed A B) : OneOneRed Aᶜ Bᶜ := by
  rcases h with ⟨f, hf, hfi, hAB⟩
  exact ⟨f, hf, hfi, fun x => not_congr (hAB x)⟩

/-- `RecIso` respects set complements. -/
theorem RecIso.compl {A B : Set ℕ} (h : RecIso A B) : RecIso Aᶜ Bᶜ := by
  rcases h with ⟨p, hp, hps, hAB⟩
  exact ⟨p, hp, hps, fun x => not_congr (hAB x)⟩

/-- Recursively enumerable predicates are closed downward under many-one reducibility. -/
theorem ManyOneRed.rePred {A B : Set ℕ} (hAB : ManyOneRed A B) (hB : REPred B) : REPred A := by
  rcases hAB with ⟨f, hf, hmem⟩
  exact REPred.of_eq (hB.comp hf) fun x => (hmem x).symm

/-- Computable predicates are closed downward under many-one reducibility. -/
theorem ManyOneRed.computablePred {A B : Set ℕ} (hAB : ManyOneRed A B) (hB : ComputablePred B) :
    ComputablePred A :=
  ComputablePred.computable_of_manyOneReducible hAB hB

/-! ## Section 3: Productive, Completely Productive, and Creative Sets -/

/-- `p : ℕ → ℕ` is a productive function for `P` if `p` is computable and produces a witness
`p e ∈ P \ W e` whenever `W e ⊆ P`. -/
def IsProductiveFn (P : Set ℕ) (p : ℕ → ℕ) : Prop :=
  Computable p ∧ ∀ e : ℕ, W e ⊆ P → p e ∈ P \ W e

/-- `P` is productive if it admits a total computable productive function. -/
def IsProductive (P : Set ℕ) : Prop :=
  ∃ p : ℕ → ℕ, IsProductiveFn P p

/-- `p : ℕ → ℕ` is a completely productive function for `P` if `p` is computable and for every
code `e`, `p e ∈ P ↔ p e ∉ W e`. -/
def IsCompletelyProductiveFn (P : Set ℕ) (p : ℕ → ℕ) : Prop :=
  Computable p ∧ ∀ e : ℕ, p e ∈ P ↔ p e ∉ W e

/-- `P` is completely productive if it admits a total computable completely productive function. -/
def IsCompletelyProductive (P : Set ℕ) : Prop :=
  ∃ p : ℕ → ℕ, IsCompletelyProductiveFn P p

/-- `C` is creative (Post 1944; Myhill 1955) if `C` is recursively enumerable and `Cᶜ` is
productive. -/
def IsCreative (C : Set ℕ) : Prop :=
  REPred C ∧ IsProductive Cᶜ

/-- Every completely productive function is a productive function. -/
theorem IsCompletelyProductiveFn.toProductiveFn {P : Set ℕ} {p : ℕ → ℕ}
    (h : IsCompletelyProductiveFn P p) : IsProductiveFn P p := by
  refine ⟨h.1, fun e hsub => ?_⟩
  have hnot : p e ∉ W e := fun hmem => (h.2 e).mp (hsub hmem) hmem
  exact ⟨(h.2 e).mpr hnot, hnot⟩

/-- Every completely productive set is productive. -/
theorem IsCompletelyProductive.toProductive {P : Set ℕ} (h : IsCompletelyProductive P) :
    IsProductive P :=
  let ⟨p, hp⟩ := h
  ⟨p, hp.toProductiveFn⟩

/-- The complement `Kᶜ` of the diagonal halting set is completely productive via the identity
function `id`. -/
theorem halting_compl_completely_productive : IsCompletelyProductiveFn Kᶜ id :=
  ⟨Computable.id, fun _ => Iff.rfl⟩

/-- The complement `Kᶜ` of the diagonal halting set is productive via `id`. -/
theorem halting_compl_productive : IsProductive Kᶜ :=
  ⟨id, halting_compl_completely_productive.toProductiveFn⟩

/-- **Myhill (1955) / Post (1944) Base Example:** The diagonal halting set `K` is creative,
with productive function `id` on `Kᶜ`. -/
theorem myhill55_halting_is_creative : IsCreative K :=
  ⟨K_re, halting_compl_productive⟩

/-- No productive set is recursively enumerable. -/
theorem productive_not_re {P : Set ℕ} (hP : IsProductive P) : ¬ REPred P := by
  intro hre
  rcases hP with ⟨p, _, hp⟩
  rcases rePred_iff_exists_W.mp hre with ⟨e, he⟩
  have hmem := hp e (he ▸ Set.Subset.rfl)
  exact hmem.2 (he.symm ▸ hmem.1)

/-- No creative set is computable (decidable). -/
theorem creative_not_computable {C : Set ℕ} (hC : IsCreative C) : ¬ ComputablePred C := by
  intro hcomp
  exact productive_not_re hC.2 hcomp.not.to_re

/-! ## Section 4: Uniform `s-m-n` Preimage Codes and Upward Invariance of Productivity -/

/-- Given any computable `f : ℕ → ℕ`, there is a computable code-transformer `s : ℕ → ℕ` such that
`W (s e) = f ⁻¹' W e` for every `e`. -/
theorem exists_preimage_code {f : ℕ → ℕ} (hf : Computable f) :
    ∃ s : ℕ → ℕ, Computable s ∧ ∀ e x, x ∈ W (s e) ↔ f x ∈ W e := by
  have hg : Partrec₂ (fun e x : ℕ => Code.eval (ofNat Code e) (f x)) :=
    Code.eval_part.comp ((Computable.ofNat Code).comp Computable.fst) (hf.comp Computable.snd)
  obtain ⟨cg, hcg⟩ := Code.exists_code.mp (Partrec₂.unpaired'.mpr hg)
  refine ⟨fun e => encode (Code.curry cg e), ?_, fun e x => ?_⟩
  · exact Primrec.encode.to_comp.comp
      ((Code.primrec₂_curry.comp (Primrec.const cg) Primrec.id).to_comp)
  · simp [W, hcg, Nat.unpaired]

/-- **Upward invariance of productivity under many-one reducibility:** if `P ≤_m Q` and `P` is
productive, then `Q` is productive. -/
theorem manyOneRed_preserves_productive {P Q : Set ℕ} (hPQ : ManyOneRed P Q)
    (hP : IsProductive P) : IsProductive Q := by
  rcases hPQ with ⟨f, hf, hmem⟩
  rcases hP with ⟨p, hp_comp, hp⟩
  obtain ⟨s, hs_comp, hs⟩ := exists_preimage_code hf
  refine ⟨fun e => f (p (s e)), hf.comp (hp_comp.comp hs_comp), fun e hsub => ?_⟩
  have hsubP : W (s e) ⊆ P := fun x hx => (hmem x).mpr (hsub ((hs e x).mp hx))
  have hwit := hp (s e) hsubP
  exact ⟨(hmem _).mp hwit.1, fun hW => hwit.2 ((hs e _).mpr hW)⟩

/-- **Upward invariance of complete productivity under many-one reducibility:** if `P ≤_m Q` and
`P` is completely productive, then `Q` is completely productive. -/
theorem manyOneRed_preserves_completely_productive {P Q : Set ℕ} (hPQ : ManyOneRed P Q)
    (hP : IsCompletelyProductive P) : IsCompletelyProductive Q := by
  rcases hPQ with ⟨f, hf, hmem⟩
  rcases hP with ⟨p, hp_comp, hp⟩
  obtain ⟨s, hs_comp, hs⟩ := exists_preimage_code hf
  refine ⟨fun e => f (p (s e)), hf.comp (hp_comp.comp hs_comp), fun e => ?_⟩
  calc
    f (p (s e)) ∈ Q ↔ p (s e) ∈ P := (hmem _).symm
    _ ↔ p (s e) ∉ W (s e) := hp (s e)
    _ ↔ f (p (s e)) ∉ W e := not_congr (hs e _)

/-! ## Section 5: Element Insertion Codes, Productive Chains, and Infinite r.e. Subsets -/

/-- There exists an r.e. index `e₀` whose domain `W e₀` is empty. -/
theorem exists_empty_code : ∃ e₀ : ℕ, W e₀ = ∅ := by
  have hre : REPred (∅ : Set ℕ) :=
    (ComputablePred.computable_iff.mpr ⟨fun _ => false, Computable.const false,
      funext fun _ => propext ⟨False.elim, Bool.noConfusion⟩⟩).to_re
  exact rePred_iff_exists_W.mp hre

/-- There exists a computable binary code-transformer `ins : ℕ → ℕ → ℕ` such that
`W (ins e a) = insert a (W e)` for all `e, a : ℕ`. -/
theorem exists_insert_code :
    ∃ ins : ℕ → ℕ → ℕ, Computable₂ ins ∧ ∀ e a x, x ∈ W (ins e a) ↔ x = a ∨ x ∈ W e := by
  have hcond : Computable (fun p : (ℕ × ℕ) × ℕ => decide (p.2 = p.1.2)) :=
    computable_nat_eq_decide.comp (Computable.snd.pair (Computable.snd.comp Computable.fst))
  have hpart : Partrec (fun p : (ℕ × ℕ) × ℕ =>
      cond (decide (p.2 = p.1.2)) (Part.some 0) (Code.eval (ofNat Code p.1.1) p.2)) :=
    Partrec.cond hcond (Computable.const 0).partrec
      (Code.eval_part.comp ((Computable.ofNat Code).comp (Computable.fst.comp Computable.fst))
        Computable.snd)
  have hunp : Computable (fun z : ℕ => ((z.unpair.1.unpair.1, z.unpair.1.unpair.2), z.unpair.2)) :=
    ((Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)).pair
      (Primrec.snd.comp Primrec.unpair)).to_comp
  have hnat : Nat.Partrec (fun z : ℕ =>
      cond (decide (z.unpair.2 = z.unpair.1.unpair.2)) (Part.some 0)
        (Code.eval (ofNat Code z.unpair.1.unpair.1) z.unpair.2)) :=
    Partrec.nat_iff.mp (hpart.comp hunp)
  obtain ⟨c, hc⟩ := Code.exists_code.mp hnat
  refine ⟨fun e a => encode (Code.curry c (Nat.pair e a)), ?_, fun e a x => ?_⟩
  · exact Primrec.encode.to_comp.comp
      ((Code.primrec₂_curry.comp (Primrec.const c) Primrec₂.natPair).to_comp)
  · simp only [mem_W_encode_iff, Code.eval_curry, hc, Nat.unpair_pair]
    by_cases hxa : x = a
    · simp [hxa]
    · simp [hxa, W]

/-- Iterated productive code chain starting at code `e`: `prodChain ins p e 0 = e` and
`prodChain ins p e (k + 1) = ins (prodChain ins p e k) (p (prodChain ins p e k))`. -/
def prodChain (ins : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (e : ℕ) : ℕ → ℕ
  | 0 => e
  | k + 1 => ins (prodChain ins p e k) (p (prodChain ins p e k))

/-- `prodChain ins p` is computable in `(e, k)` whenever `ins` and `p` are computable. -/
theorem prodChain_computable {ins : ℕ → ℕ → ℕ} {p : ℕ → ℕ}
    (hins : Computable₂ ins) (hp : Computable p) :
    Computable₂ (prodChain ins p) := by
  have hstep : Computable₂ (fun (_ : ℕ × ℕ) (yi : ℕ × ℕ) => ins yi.2 (p yi.2)) :=
    (hins.comp (Computable.snd.comp Computable.snd)
      (hp.comp (Computable.snd.comp Computable.snd))).to₂
  have hrec : Computable (fun q : ℕ × ℕ =>
      Nat.rec (motive := fun _ => ℕ) q.1 (fun _ ih => ins ih (p ih)) q.2) :=
    Computable.nat_rec Computable.snd Computable.fst hstep
  refine hrec.of_eq fun ⟨e, k⟩ => ?_
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun u => ins u (p u)) ih

/-- Exact domain invariant for `prodChain`: `W (prodChain ins p e k)` equals `W e` together with
all earlier witnesses `p (prodChain ins p e j)` for `j < k`. -/
theorem mem_W_prodChain {ins : ℕ → ℕ → ℕ} (hins : ∀ e a x, x ∈ W (ins e a) ↔ x = a ∨ x ∈ W e)
    (p : ℕ → ℕ) (e k x : ℕ) :
    x ∈ W (prodChain ins p e k) ↔ x ∈ W e ∨ ∃ j < k, x = p (prodChain ins p e j) := by
  induction k with
  | zero => simp [prodChain]
  | succ k ih =>
    simp only [prodChain, hins, ih]
    constructor
    · rintro (rfl | hx | ⟨j, hj, rfl⟩)
      · exact Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩
      · exact Or.inl hx
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    · rintro (hx | ⟨j, hj, rfl⟩)
      · exact Or.inr (Or.inl hx)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact Or.inr (Or.inr ⟨j, hlt, rfl⟩)
        · exact Or.inl rfl

/-- When `W e ⊆ P` and `p` is productive for `P`, every step of `prodChain ins p e` remains
inside `P` and produces pairwise distinct witnesses in `P \ W e`. -/
theorem prodChain_spec {P : Set ℕ} {ins : ℕ → ℕ → ℕ} {p : ℕ → ℕ}
    (hins : ∀ e a x, x ∈ W (ins e a) ↔ x = a ∨ x ∈ W e)
    (hp : IsProductiveFn P p) {e : ℕ} (hsub : W e ⊆ P) :
    (∀ k, W (prodChain ins p e k) ⊆ P) ∧
    (∀ k, p (prodChain ins p e k) ∈ P \ W e) ∧
    Function.Injective (fun k => p (prodChain ins p e k)) := by
  have hWsub : ∀ k, W (prodChain ins p e k) ⊆ P := by
    intro k
    induction k with
    | zero => exact hsub
    | succ k ih =>
      intro x hx
      rcases (hins _ _ _).mp hx with rfl | hx'
      · exact (hp.2 _ ih).1
      · exact ih hx'
  have hmem : ∀ k, p (prodChain ins p e k) ∈ P \ W e := fun k => by
    have hk := hp.2 _ (hWsub k)
    refine ⟨hk.1, fun hWe => hk.2 ?_⟩
    exact (mem_W_prodChain hins p e k _).mpr (Or.inl hWe)
  have hinj : Function.Injective (fun k => p (prodChain ins p e k)) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hj := (hp.2 _ (hWsub j)).2
      exact hj ((mem_W_prodChain hins p e j _).mpr (Or.inr ⟨i, hlt, hij.symm⟩))
    · have hi := (hp.2 _ (hWsub i)).2
      exact hi ((mem_W_prodChain hins p e i _).mpr (Or.inr ⟨j, hgt, hij⟩))
  exact ⟨hWsub, hmem, hinj⟩

/-- Every productive set contains an infinite recursively enumerable subset. -/
theorem productive_contains_infinite_re {P : Set ℕ} (hP : IsProductive P) :
    ∃ A : Set ℕ, A ⊆ P ∧ REPred A ∧ A.Infinite := by
  rcases hP with ⟨p, hp⟩
  obtain ⟨e₀, he₀⟩ := exists_empty_code
  obtain ⟨ins, hins_comp, hins⟩ := exists_insert_code
  let elem : ℕ → ℕ := fun k => p (prodChain ins p e₀ k)
  have helem_comp : Computable elem :=
    hp.1.comp ((prodChain_computable hins_comp hp.1).comp (Computable.const e₀) Computable.id)
  have hspec := prodChain_spec hins hp (e := e₀) (by simp [he₀])
  refine ⟨Set.range elem, ?_, range_computable_re helem_comp, Set.infinite_range_of_injective hspec.2.2⟩
  rintro _ ⟨k, rfl⟩
  exact (hspec.2.1 k).1

end PNP.Myhill55
