/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Computability.Halting
import PNP.Post43CanonicalSystemCore
import PNP.Post43NormalReductionCore

/-!
# Post (1943) Four-Way Equivalence, Undecidability, Sharpness, and Kernel Traces

This module completes the formalization of Emil L. Post's 1943 reduction paper
(*Formal Reductions of the General Combinatorial Decision Problem*,
*American Journal of Mathematics* 65(2):197–215, doi:10.2307/2371809) by proving:

1. **Four-Way Equivalence (`post43_four_way_equivalence`):** Over any finite alphabet `Γ`
   carrying `[Fintype Γ] [DecidableEq Γ] [Primcodable Γ]`, the classes of Post Normal
   languages, Semi-Thue languages, Post Canonical languages, finite Turing machine
   languages, and recursively enumerable (`REPred`) languages coincide.
2. **Undecidability of Post Normal System Membership (`post43_normal_membership_undecidable`):**
   Reducing the Turing-machine Halting Problem `K` via unary encoding and Post's universality
   theorem yields a concrete finite-alphabet Post Normal System whose membership problem is
   not `ComputablePred`, together with non-closure of Post Normal languages under complement
   (`post43_normal_not_closed_under_compl`).
3. **Sharpness Contrasts (`post43_monotone_normal_decidable`,
   `post43_monotone_normal_computablePred`, `post43_prefix_deleting_suffix_collapse`,
   `post43_length_preserving_finite`, `post43_single_rotation_collapse`):** Length-non-decreasing
   (monotone) Post Normal Systems have a decidable (`ComputablePred`) membership problem via
   bounded finite-space reachability; prefix-deleting systems collapse to suffixes of axioms;
   length-preserving systems generate finite languages; pure single-symbol rotations generate
   exact cyclic shifts of axioms.
4. **Kernel-Verified Concrete Traces:** Executable `checkNormalTrace` soundness together with
   `rfl`-verified derivations in a concrete 4-symbol Post Normal System generating
   `{ a^n b^n | n ≥ 1 }` and a concrete cyclic-rotation trace.
-/

namespace PNP.Post43

/-! ## Section 1: Four-Way Equivalence (`PostNormal ↔ SemiThue ↔ PostCanonical ↔ TM ↔ RE`) -/

/-- **Post (1943) Four-Way Equivalence (`post43_four_way_equivalence`):** For every language `L`
over a finite alphabet `Γ`, the five presentations — Post Normal System, Semi-Thue System,
Post Canonical System, finite Turing machine (`FinTM`), and recursively enumerable predicate
(`REPred`) — are mutually equivalent. -/
theorem post43_four_way_equivalence {Γ : Type} [Fintype Γ] [DecidableEq Γ] [Primcodable Γ]
    (L : Set (List Γ)) :
    (IsPostNormalLang L ↔ IsSemiThueLang L) ∧
    (IsSemiThueLang L ↔ IsPostCanonicalLang L) ∧
    (IsPostCanonicalLang L ↔ IsTMLang L) ∧
    (IsTMLang L ↔ REPred (fun w : List Γ => w ∈ L)) := by
  have hNS : IsPostNormalLang L → IsSemiThueLang L := isPostNormalLang_to_isSemiThueLang
  have hSC : IsSemiThueLang L → IsPostCanonicalLang L := isSemiThueLang_to_isPostCanonicalLang
  have hCR : IsPostCanonicalLang L → REPred (fun w : List Γ => w ∈ L) := postCanonical_isRE
  have hRT : REPred (fun w : List Γ => w ∈ L) → IsTMLang L := re_to_finTM
  have hTN : IsTMLang L → IsPostNormalLang L := isTMLang_to_isPostNormalLang
  exact ⟨⟨hNS, isSemiThueLang_to_isPostNormalLang⟩,
         ⟨hSC, fun hC => hNS (hTN (hRT (hCR hC)))⟩,
         ⟨fun hC => hRT (hCR hC), fun hT => hSC (hNS (hTN hT))⟩,
         ⟨fun hT => hCR (hSC (hNS (hTN hT))), hRT⟩⟩

/-- Semi-Thue languages over a finite alphabet coincide with `REPred`. -/
theorem post43_semiThue_iff_re {Γ : Type} [Fintype Γ] [DecidableEq Γ] [Primcodable Γ]
    (L : Set (List Γ)) :
    IsSemiThueLang L ↔ REPred (fun w : List Γ => w ∈ L) := by
  have h := post43_four_way_equivalence L
  exact h.2.1.trans (h.2.2.1.trans h.2.2.2)

/-- Post Canonical languages over a finite alphabet coincide with `REPred`. -/
theorem post43_postCanonical_iff_re {Γ : Type} [Fintype Γ] [DecidableEq Γ] [Primcodable Γ]
    (L : Set (List Γ)) :
    IsPostCanonicalLang L ↔ REPred (fun w : List Γ => w ∈ L) := by
  have h := post43_four_way_equivalence L
  exact h.2.2.1.trans h.2.2.2

/-- Finite Turing machine languages over a finite alphabet coincide with `REPred`. -/
theorem post43_tm_iff_re {Γ : Type} [Fintype Γ] [DecidableEq Γ] [Primcodable Γ]
    (L : Set (List Γ)) :
    IsTMLang L ↔ REPred (fun w : List Γ => w ∈ L) :=
  (post43_four_way_equivalence L).2.2.2

/-! ## Section 2: Undecidability of Post Normal System Membership -/

/-- Unary encoding of a natural number as a list of `true` bits. -/
def unaryTrue (n : Nat) : List Bool :=
  List.replicate n true

/-- `unaryTrue` is injective because the word length recovers `n`. -/
theorem unaryTrue_injective : Function.Injective unaryTrue := by
  intro m n h
  have hlen := congrArg List.length h
  simpa [unaryTrue] using hlen

/-- `unaryTrue` is primitive recursive. -/
theorem primrec_unaryTrue : Primrec unaryTrue := by
  have heq : unaryTrue =
      Nat.rec (motive := fun _ => List Bool) [] (fun _ acc => true :: acc) := by
    funext n
    induction n with
    | zero => rfl
    | succ k ih =>
      change List.replicate (k + 1) true = true :: Nat.rec [] (fun _ acc => true :: acc) k
      rw [List.replicate_succ]
      exact congrArg (List.cons true) ih
  rw [heq]
  exact Primrec.nat_rec₁ ([] : List Bool)
    (Primrec.list_cons.comp (Primrec.const true) Primrec.snd)

/-- Unary-encoded Halting Problem language over `{false, true}`: `true^{encode c}` belongs to
`haltingUnaryLang` iff the partial recursive code `c` halts on input `0`. -/
def haltingUnaryLang : Set (List Bool) :=
  { w | ∃ c : Nat.Partrec.Code, w = unaryTrue (Encodable.encode c) ∧ (c.eval 0).Dom }

/-- Extract the unique `Nat.Partrec.Code` encoded in unary by `w`, if `w` is a valid unary code. -/
def decodeUnaryCode (w : List Bool) : Option Nat.Partrec.Code :=
  Option.casesOn (Encodable.decode (α := Nat.Partrec.Code) w.length) none
    (fun c => if w = unaryTrue (Encodable.encode c) then some c else none)

/-- `decodeUnaryCode` is primitive recursive. -/
theorem primrec_decodeUnaryCode : Primrec decodeUnaryCode := by
  unfold decodeUnaryCode
  refine Primrec.option_casesOn
    (o := fun w : List Bool => Encodable.decode (α := Nat.Partrec.Code) w.length)
    (f := fun _ : List Bool => (none : Option Nat.Partrec.Code))
    (g := fun (w : List Bool) (c : Nat.Partrec.Code) =>
      if w = unaryTrue (Encodable.encode c) then some c else none)
    ((Primrec.decode (α := Nat.Partrec.Code)).comp Primrec.list_length)
    (Primrec.const (none : Option Nat.Partrec.Code)) ?_
  refine Primrec.ite
    (PrimrecRel.comp Primrec.eq Primrec.fst
      (primrec_unaryTrue.comp (Primrec.encode.comp Primrec.snd)))
    (Primrec.option_some.comp Primrec.snd) (Primrec.const (none : Option Nat.Partrec.Code))

/-- `decodeUnaryCode w = some c` holds iff `w = unaryTrue (encode c)`. -/
theorem decodeUnaryCode_eq_some_iff (w : List Bool) (c : Nat.Partrec.Code) :
    decodeUnaryCode w = some c ↔ w = unaryTrue (Encodable.encode c) := by
  unfold decodeUnaryCode
  constructor
  · intro h
    cases hd : Encodable.decode (α := Nat.Partrec.Code) w.length with
    | none =>
      rw [hd] at h
      cases h
    | some c' =>
      rw [hd] at h
      dsimp only at h
      split_ifs at h with hw
      cases h
      exact hw
  · intro hw
    subst hw
    have hlen : (unaryTrue (Encodable.encode c)).length = Encodable.encode c :=
      List.length_replicate
    rw [hlen, Encodable.encodek]
    simp

/-- The unary Halting Problem language `haltingUnaryLang` is recursively enumerable. -/
theorem haltingUnaryLang_isRE : REPred (fun w : List Bool => w ∈ haltingUnaryLang) := by
  have hHalt : REPred (fun c : Nat.Partrec.Code => (c.eval 0).Dom) :=
    ComputablePred.halting_problem_re 0
  have hPart : Partrec (fun w : List Bool =>
      (Part.ofOption (decodeUnaryCode w)).bind fun c =>
        Part.assert ((c.eval 0).Dom) fun _ => Part.some ()) := by
    refine Partrec.bind (primrec_decodeUnaryCode.to_comp.ofOption) ?_
    exact hHalt.comp Computable.snd
  have hdom : (fun w : List Bool => w ∈ haltingUnaryLang) =
      fun w => ((Part.ofOption (decodeUnaryCode w)).bind fun c =>
        Part.assert ((c.eval 0).Dom) fun _ => Part.some ()).Dom := by
    funext w
    apply propext
    simp only [Part.bind_dom]
    constructor
    · rintro ⟨c, rfl, hc⟩
      have hdec : decodeUnaryCode (unaryTrue (Encodable.encode c)) = some c :=
        (decodeUnaryCode_eq_some_iff _ c).mpr rfl
      have hdomOpt : (Part.ofOption (decodeUnaryCode (unaryTrue (Encodable.encode c)))).Dom := by
        rw [hdec]; simp
      refine ⟨hdomOpt, ?_⟩
      have hget : (Part.ofOption (decodeUnaryCode (unaryTrue (Encodable.encode c)))).get
          hdomOpt = c := by
        apply Part.get_eq_of_mem
        simp [hdec]
      rw [hget]
      simpa [Part.dom_iff_mem, Part.mem_assert_iff] using hc
    · rintro ⟨hdomOpt, hdomA⟩
      cases hdec : decodeUnaryCode w with
      | none => simp [hdec] at hdomOpt
      | some c =>
        have hget : (Part.ofOption (decodeUnaryCode w)).get hdomOpt = c := by
          apply Part.get_eq_of_mem
          simp [hdec]
        rw [hget] at hdomA
        have hc : (c.eval 0).Dom := by
          simpa [Part.dom_iff_mem, Part.mem_assert_iff] using hdomA
        exact ⟨c, (decodeUnaryCode_eq_some_iff w c).mp hdec, hc⟩
  rw [hdom]
  exact hPart.dom_re

private theorem computablePred_comp {α β : Type} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred (fun a => p (f a)) := by
  rcases hp with ⟨inst, hdec⟩
  let : DecidablePred (fun a => p (f a)) := fun a => inst (f a)
  exact ⟨inferInstance, hdec.comp hf⟩

/-- The unary Halting Problem language `haltingUnaryLang` is not computable. -/
theorem haltingUnaryLang_not_computable :
    ¬ ComputablePred (fun w : List Bool => w ∈ haltingUnaryLang) := by
  intro hComp
  have hEnc : Computable (fun c : Nat.Partrec.Code => unaryTrue (Encodable.encode c)) :=
    (primrec_unaryTrue.comp Primrec.encode).to_comp
  have hPull : ComputablePred (fun c : Nat.Partrec.Code =>
      unaryTrue (Encodable.encode c) ∈ haltingUnaryLang) :=
    computablePred_comp hComp hEnc
  have heq : (fun c : Nat.Partrec.Code => unaryTrue (Encodable.encode c) ∈ haltingUnaryLang) =
      (fun c : Nat.Partrec.Code => (c.eval 0).Dom) := by
    funext c
    apply propext
    constructor
    · rintro ⟨c', hEq, hc'⟩
      have hcc' : c = c' := Encodable.encode_injective (unaryTrue_injective hEq)
      subst hcc'
      exact hc'
    · intro hc
      exact ⟨c, rfl, hc⟩
  rw [heq] at hPull
  exact ComputablePred.halting_problem 0 hPull

/-- The complement of `haltingUnaryLang` is not recursively enumerable. -/
theorem haltingUnaryLang_compl_not_re :
    ¬ REPred (fun w : List Bool => w ∉ haltingUnaryLang) := by
  intro hCompl
  have hComp : ComputablePred (fun w : List Bool => w ∈ haltingUnaryLang) :=
    ComputablePred.computable_iff_re_compl_re'.mpr ⟨haltingUnaryLang_isRE, hCompl⟩
  exact haltingUnaryLang_not_computable hComp

/-- Map a Post Normal System along a symbol function `f : α → β`. -/
def PostNormalSys.map {α β : Type} [DecidableEq β] (f : α → β) (N : PostNormalSys α) :
    PostNormalSys β where
  terminals := N.terminals.image f
  axioms := N.axioms.map (List.map f)
  rules := N.rules.map fun r => { lhs := r.lhs.map f, rhs := r.rhs.map f }

/-- Mapping a Post Normal System along an equivalence `e : α ≃ β` preserves derivability. -/
theorem normalDerives_map_equiv {α β : Type} [DecidableEq β] (e : α ≃ β)
    (N : PostNormalSys α) (w : List α) :
    NormalDerives (N.map e) (w.map e) ↔ NormalDerives N w := by
  constructor
  · intro h
    suffices ∀ u, NormalDerives (N.map e) u → NormalDerives N (u.map e.symm) by
      simpa [List.map_map] using this (w.map e) h
    intro u hu
    induction hu with
    | axiom_mem hax =>
      rcases List.mem_map.mp hax with ⟨a0, ha0, rfl⟩
      simpa [List.map_map] using NormalDerives.axiom_mem (N := N) ha0
    | step _ hstep ih =>
      rcases hstep with ⟨r, hr, P, rfl, rfl⟩
      rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
      refine NormalDerives.step ih ⟨r0, hr0, P.map e.symm, ?_, ?_⟩
      · simp [List.map_append, List.map_map]
      · simp [List.map_append, List.map_map]
  · intro h
    induction h with
    | axiom_mem hax =>
      exact NormalDerives.axiom_mem (List.mem_map.mpr ⟨_, hax, rfl⟩)
    | step _ hstep ih =>
      rcases hstep with ⟨r, hr, P, rfl, rfl⟩
      refine NormalDerives.step ih
        ⟨{ lhs := r.lhs.map e, rhs := r.rhs.map e },
         List.mem_map.mpr ⟨r, hr, rfl⟩, P.map e, ?_, ?_⟩
      · simp [List.map_append]
      · simp [List.map_append]

/-- **Undecidability of Post Normal System Membership (`post43_normal_membership_undecidable`):**
There exists a concrete finite alphabet `Fin k`, a Post Normal System `N` over `Fin k`, and an
injective terminal embedding `ι : Bool → Fin k` such that neither the terminal-word membership
predicate `fun w : List Bool => NormalDerives N (w.map ι)` nor the full word membership predicate
`fun w : List (Fin k) => NormalDerives N w` is computable (`ComputablePred`). -/
theorem post43_normal_membership_undecidable :
    ∃ (k : Nat) (N : PostNormalSys (Fin k)) (ι : Bool → Fin k),
      Function.Injective ι ∧
      ¬ ComputablePred (fun w : List Bool => NormalDerives N (w.map ι)) ∧
      ¬ ComputablePred (fun w : List (Fin k) => NormalDerives N w) := by
  have hNorm : IsPostNormalLang haltingUnaryLang :=
    (post43_normal_iff_re haltingUnaryLang).mpr haltingUnaryLang_isRE
  rcases hNorm with ⟨α, _, _, ι0, N0, hι0, hlang⟩
  let k := Fintype.card α
  let e : α ≃ Fin k := (Fintype.truncEquivFin α).out
  let N : PostNormalSys (Fin k) := N0.map e
  let ι : Bool → Fin k := fun b => e (ι0 b)
  have hι : Function.Injective ι := e.injective.comp hι0
  have hEquiv : ∀ w : List Bool, NormalDerives N (w.map ι) ↔ w ∈ haltingUnaryLang := by
    intro w
    have hmap : w.map ι = (w.map ι0).map e := by simp [ι, List.map_map]
    rw [hmap, normalDerives_map_equiv e N0 (w.map ι0)]
    exact (hlang w).symm
  have hNotTerm : ¬ ComputablePred (fun w : List Bool => NormalDerives N (w.map ι)) := by
    intro hComp
    have heq : (fun w : List Bool => NormalDerives N (w.map ι)) =
        (fun w : List Bool => w ∈ haltingUnaryLang) := by
      funext w
      exact propext (hEquiv w)
    rw [heq] at hComp
    exact haltingUnaryLang_not_computable hComp
  have hNotFull : ¬ ComputablePred (fun w : List (Fin k) => NormalDerives N w) := by
    intro hComp
    have hMapPrim : Primrec (fun w : List Bool => w.map ι) :=
      Primrec.list_map Primrec.id ((primrec_of_fintype ι).comp Primrec.snd)
    exact hNotTerm (computablePred_comp hComp hMapPrim.to_comp)
  exact ⟨k, N, ι, hι, hNotTerm, hNotFull⟩

/-- **Non-Closure of Post Normal Languages under Complement
(`post43_normal_not_closed_under_compl`):** There exists a Post Normal language over `Bool`
whose complement is not a Post Normal language. -/
theorem post43_normal_not_closed_under_compl :
    ∃ L : Set (List Bool), IsPostNormalLang L ∧ ¬ IsPostNormalLang Lᶜ := by
  refine ⟨haltingUnaryLang, (post43_normal_iff_re haltingUnaryLang).mpr haltingUnaryLang_isRE, ?_⟩
  intro hCompl
  have hRE : REPred (fun w : List Bool => w ∈ haltingUnaryLangᶜ) := postNormal_isRE hCompl
  exact haltingUnaryLang_compl_not_re hRE

/-- **Undecidability of Semi-Thue Word Membership (`post43_semiThue_word_problem_undecidable`):**
Immediate corollary of Post's reduction and `post43_normal_membership_undecidable`. -/
theorem post43_semiThue_word_problem_undecidable :
    ∃ (k : Nat) (S : SemiThueSys (Fin k)) (ι : Bool → Fin k),
      Function.Injective ι ∧
      ¬ ComputablePred (fun w : List Bool => SemiThueDerives S (w.map ι)) := by
  have hST : IsSemiThueLang haltingUnaryLang :=
    (post43_semiThue_iff_re haltingUnaryLang).mpr haltingUnaryLang_isRE
  rcases hST with ⟨α, _, _, ι0, S0, hι0, hlang⟩
  let k := Fintype.card α
  let e : α ≃ Fin k := (Fintype.truncEquivFin α).out
  let S : SemiThueSys (Fin k) :=
    { terminals := S0.terminals.image e
      axioms := S0.axioms.map (List.map e)
      rules := S0.rules.map fun r => { lhs := r.lhs.map e, rhs := r.rhs.map e } }
  let ι : Bool → Fin k := fun b => e (ι0 b)
  have hι : Function.Injective ι := e.injective.comp hι0
  have hDer : ∀ u : List α, SemiThueDerives S (u.map e) ↔ SemiThueDerives S0 u := by
    intro u
    constructor
    · intro h
      suffices ∀ v, SemiThueDerives S v → SemiThueDerives S0 (v.map e.symm) by
        simpa [List.map_map] using this (u.map e) h
      intro v hv
      induction hv with
      | axiom_mem hax =>
        rcases List.mem_map.mp hax with ⟨a0, ha0, rfl⟩
        simpa [List.map_map] using SemiThueDerives.axiom_mem (S := S0) ha0
      | step _ hstep ih =>
        rcases hstep with ⟨r, hr, pre, suf, rfl, rfl⟩
        rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
        refine SemiThueDerives.step ih
          ⟨r0, hr0, pre.map e.symm, suf.map e.symm, ?_, ?_⟩
        · simp [List.map_append, List.map_map]
        · simp [List.map_append, List.map_map]
    · intro h
      induction h with
      | axiom_mem hax =>
        exact SemiThueDerives.axiom_mem (List.mem_map.mpr ⟨_, hax, rfl⟩)
      | step _ hstep ih =>
        rcases hstep with ⟨r, hr, pre, suf, rfl, rfl⟩
        refine SemiThueDerives.step ih
          ⟨{ lhs := r.lhs.map e, rhs := r.rhs.map e },
           List.mem_map.mpr ⟨r, hr, rfl⟩, pre.map e, suf.map e, ?_, ?_⟩
        · simp [List.map_append]
        · simp [List.map_append]
  refine ⟨k, S, ι, hι, ?_⟩
  intro hComp
  have heq : (fun w : List Bool => SemiThueDerives S (w.map ι)) =
      (fun w : List Bool => w ∈ haltingUnaryLang) := by
    funext w
    apply propext
    have hmap : w.map ι = (w.map ι0).map e := by simp [ι, List.map_map]
    rw [hmap, hDer (w.map ι0)]
    exact (hlang w).symm
  rw [heq] at hComp
  exact haltingUnaryLang_not_computable hComp

/-- **Undecidability of Post Canonical System Membership
(`post43_canonical_membership_undecidable`):** Immediate corollary via `normalToCanon`. -/
theorem post43_canonical_membership_undecidable :
    ∃ (k : Nat) (S : PostCanonicalSys (Fin k)) (ι : Bool → Fin k),
      Function.Injective ι ∧
      ¬ ComputablePred (fun w : List Bool => CanonDerives S (w.map ι)) := by
  rcases post43_normal_membership_undecidable with ⟨k, N, ι, hι, hNotTerm, _⟩
  refine ⟨k, normalToCanon N, ι, hι, ?_⟩
  intro hComp
  have heq : (fun w : List Bool => CanonDerives (normalToCanon N) (w.map ι)) =
      (fun w : List Bool => NormalDerives N (w.map ι)) := by
    funext w
    exact propext (normalToCanon_derives_iff N (w.map ι))
  rw [heq] at hComp
  exact hNotTerm hComp

/-! ## Section 3: Sharpness Contrasts — Monotone Decidability and Degenerate Collapses -/

/-- A Post Normal System is **monotone** (length-non-decreasing) if every rule satisfies
`|lhs| ≤ |rhs|`. -/
def PostNormalSys.IsMonotone {α : Type} (N : PostNormalSys α) : Prop :=
  ∀ r ∈ N.rules, r.lhs.length ≤ r.rhs.length

/-- Every step in a monotone Post Normal System is length-non-decreasing. -/
theorem normalStep_length_le_of_isMonotone {α : Type} {N : PostNormalSys α}
    (hMono : N.IsMonotone) {w₁ w₂ : List α} (hstep : NormalStep N w₁ w₂) :
    w₁.length ≤ w₂.length := by
  rcases hstep with ⟨r, hr, P, rfl, rfl⟩
  have hle := hMono r hr
  simp only [List.length_append]
  omega

/-- All one-step Post Normal successors of `w` whose length does not exceed `L`. -/
def normalStepBounded {α : Type} [DecidableEq α] (N : PostNormalSys α) (L : Nat)
    (w : List α) : List (List α) :=
  N.rules.flatMap fun r =>
    if w.take r.lhs.length = r.lhs then
      let w' := w.drop r.lhs.length ++ r.rhs
      if w'.length ≤ L then [w'] else []
    else []

/-- Exact characterization of membership in `normalStepBounded N L w`. -/
theorem mem_normalStepBounded_iff {α : Type} [DecidableEq α] (N : PostNormalSys α) (L : Nat)
    (w w' : List α) :
    w' ∈ normalStepBounded N L w ↔ NormalStep N w w' ∧ w'.length ≤ L := by
  unfold normalStepBounded
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨r, hr, hw'⟩
    by_cases hpre : w.take r.lhs.length = r.lhs
    · simp only [hpre, ↓reduceIte] at hw'
      by_cases hlen : (w.drop r.lhs.length ++ r.rhs).length ≤ L
      · simp only [hlen, ↓reduceIte, List.mem_singleton] at hw'
        subst hw'
        refine ⟨⟨r, hr, w.drop r.lhs.length, ?_, rfl⟩, hlen⟩
        exact (hpre ▸ List.take_append_drop r.lhs.length w).symm
      · simp only [hlen, ↓reduceIte, List.not_mem_nil] at hw'
    · simp only [hpre, ↓reduceIte, List.not_mem_nil] at hw'
  · rintro ⟨⟨r, hr, P, rfl, rfl⟩, hlen⟩
    refine ⟨r, hr, ?_⟩
    have htake : (r.lhs ++ P).take r.lhs.length = r.lhs := by simp
    have hdrop : (r.lhs ++ P).drop r.lhs.length = P := by simp
    simp only [htake, hdrop, ↓reduceIte, hlen, List.mem_singleton]

/-- Iterated length-bounded reachability layers for a Post Normal System: layer `0` contains
axioms of length `≤ L`, and layer `n + 1` appends all length-`≤ L` one-step successors of
layer `n`. -/
def monotoneLayer {α : Type} [DecidableEq α] (N : PostNormalSys α) (L : Nat) :
    Nat → List (List α)
  | 0 => N.axioms.filter (fun w => decide (w.length ≤ L))
  | n + 1 =>
    let prev := monotoneLayer N L n
    prev ++ prev.flatMap (normalStepBounded N L)

/-- Every word in `monotoneLayer N L n` has length `≤ L` and is derivable in `N`. -/
theorem monotoneLayer_sound {α : Type} [DecidableEq α] (N : PostNormalSys α) (L : Nat) :
    ∀ n w, w ∈ monotoneLayer N L n → NormalDerives N w ∧ w.length ≤ L := by
  intro n
  induction n with
  | zero =>
    intro w hw
    simp only [monotoneLayer, List.mem_filter, decide_eq_true_eq] at hw
    exact ⟨NormalDerives.axiom_mem hw.1, hw.2⟩
  | succ k ih =>
    intro w hw
    simp only [monotoneLayer, List.mem_append, List.mem_flatMap] at hw
    rcases hw with hprev | ⟨u, hu, hstep⟩
    · exact ih w hprev
    · have ⟨hder, _⟩ := ih u hu
      have ⟨hns, hlen⟩ := (mem_normalStepBounded_iff N L u w).mp hstep
      exact ⟨NormalDerives.step hder hns, hlen⟩

/-- `monotoneLayer` is monotone in its step count `n`. -/
theorem monotoneLayer_mono {α : Type} [DecidableEq α] (N : PostNormalSys α) (L : Nat)
    {m n : Nat} (hmn : m ≤ n) :
    ∀ w, w ∈ monotoneLayer N L m → w ∈ monotoneLayer N L n := by
  induction hmn with
  | refl => intro w hw; exact hw
  | @step k _ ih =>
    intro w hw
    simp only [monotoneLayer, List.mem_append]
    exact Or.inl (ih w hw)

/-- Pigeonhole lemma for monotone sequences of finite subsets of a finite universe of size `M`:
within at most `M` steps, two consecutive layers have the exact same cardinality. -/
private theorem exists_card_eq_le {β : Type} [DecidableEq β]
    (F : Nat → Finset β) (M : Nat)
    (hmono : ∀ n, F n ⊆ F (n + 1))
    (hbound : ∀ n, (F n).card ≤ M) :
    ∃ k ≤ M, (F k).card = (F (k + 1)).card := by
  by_contra hno
  push Not at hno
  have hlt : ∀ n, n ≤ M + 1 → n ≤ (F n).card := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have hjM : j ≤ M := Nat.le_of_succ_le_succ hj
      have hle : (F j).card ≤ (F (j + 1)).card := Finset.card_le_card (hmono j)
      have hne : (F j).card ≠ (F (j + 1)).card := hno j hjM
      have hstep : (F j).card < (F (j + 1)).card := Nat.lt_of_le_of_ne hle hne
      have hjle := ih (Nat.le_succ_of_le hjM)
      omega
  have hbig := hlt (M + 1) (Nat.le_refl _)
  have hcap := hbound (M + 1)
  omega

/-- Completeness of `monotoneLayer` at step `(wordsUpTo alpha L).length`: for any monotone
Post Normal System `N` over a finite alphabet listed in `alpha`, every derivable word `w`
of length `≤ L` belongs to `monotoneLayer N L (wordsUpTo alpha L).length`. -/
theorem monotoneLayer_complete {α : Type} [DecidableEq α] (N : PostNormalSys α)
    (alpha : List α) (halpha : ∀ a : α, a ∈ alpha) (hMono : N.IsMonotone) (L : Nat) :
    ∀ w, NormalDerives N w → w.length ≤ L →
      w ∈ monotoneLayer N L (wordsUpTo alpha L).length := by
  let M := (wordsUpTo alpha L).length
  let F : Nat → Finset (List α) := fun n => (monotoneLayer N L n).toFinset
  have hmonoF : ∀ n, F n ⊆ F (n + 1) := by
    intro n u hu
    rw [List.mem_toFinset] at hu ⊢
    exact monotoneLayer_mono N L (Nat.le_succ n) u hu
  have hboundF : ∀ n, (F n).card ≤ M := by
    intro n
    have hsub : F n ⊆ (wordsUpTo alpha L).toFinset := by
      intro u hu
      rw [List.mem_toFinset] at hu ⊢
      have hlen := (monotoneLayer_sound N L n u hu).2
      exact (mem_wordsUpTo_iff alpha L u).mpr ⟨hlen, fun a _ => halpha a⟩
    calc
      (F n).card ≤ (wordsUpTo alpha L).toFinset.card := Finset.card_le_card hsub
      _ ≤ (wordsUpTo alpha L).length := List.toFinset_card_le _
  obtain ⟨k, hkM, hcard⟩ := exists_card_eq_le F M hmonoF hboundF
  have hfix : F k = F (k + 1) :=
    Finset.eq_of_subset_of_card_le (hmonoF k) (Nat.le_of_eq hcard.symm)
  have hclosed : ∀ w, NormalDerives N w → w.length ≤ L → w ∈ monotoneLayer N L k := by
    intro w hder
    induction hder with
    | @axiom_mem ax hax =>
      intro hlen
      have h0 : ax ∈ monotoneLayer N L 0 := by
        simp [monotoneLayer, hax, hlen]
      exact monotoneLayer_mono N L (Nat.zero_le k) ax h0
    | @step w₁ w₂ _ hstep ih =>
      intro hlen₂
      have hlen₁ : w₁.length ≤ L :=
        Nat.le_trans (normalStep_length_le_of_isMonotone hMono hstep) hlen₂
      have hw₁ : w₁ ∈ monotoneLayer N L k := ih hlen₁
      have hw₂_next : w₂ ∈ monotoneLayer N L (k + 1) := by
        simp only [monotoneLayer, List.mem_append, List.mem_flatMap]
        exact Or.inr ⟨w₁, hw₁, (mem_normalStepBounded_iff N L w₁ w₂).mpr ⟨hstep, hlen₂⟩⟩
      have hw₂_fin : w₂ ∈ F (k + 1) := List.mem_toFinset.mpr hw₂_next
      rw [← hfix, List.mem_toFinset] at hw₂_fin
      exact hw₂_fin
  intro w hder hlen
  exact monotoneLayer_mono N L hkM w (hclosed w hder hlen)

/-- Executable decision procedure for membership in a monotone Post Normal System `N` over an
explicitly enumerated finite alphabet `alpha`. -/
def monotoneDecide {α : Type} [DecidableEq α] (N : PostNormalSys α) (alpha : List α)
    (w : List α) : Bool :=
  decide (w ∈ monotoneLayer N w.length (wordsUpTo alpha w.length).length)

/-- Exact correctness of `monotoneDecide` for every monotone Post Normal System. -/
theorem monotoneDecide_eq_true_iff {α : Type} [DecidableEq α] (N : PostNormalSys α)
    (alpha : List α) (halpha : ∀ a : α, a ∈ alpha) (hMono : N.IsMonotone) (w : List α) :
    monotoneDecide N alpha w = true ↔ NormalDerives N w := by
  unfold monotoneDecide
  rw [decide_eq_true_eq]
  exact ⟨fun h => (monotoneLayer_sound N w.length _ w h).1,
         fun h => monotoneLayer_complete N alpha halpha hMono w.length w h (Nat.le_refl _)⟩

/-- **Decidability of Monotone Post Normal Systems (`post43_monotone_normal_decidable`):**
Every length-non-decreasing Post Normal System over an explicitly enumerated finite alphabet
has an executable `DecidablePred` for word derivability. -/
@[instance_reducible]
def post43_monotone_normal_decidable {α : Type} [DecidableEq α] (N : PostNormalSys α)
    (alpha : List α) (halpha : ∀ a : α, a ∈ alpha) (hMono : N.IsMonotone) :
    DecidablePred (NormalDerives N) := fun w =>
  if h : monotoneDecide N alpha w = true then
    isTrue ((monotoneDecide_eq_true_iff N alpha halpha hMono w).mp h)
  else
    isFalse fun hder => h ((monotoneDecide_eq_true_iff N alpha halpha hMono w).mpr hder)

private theorem primrec_wordsUpTo {α : Type} [Primcodable α] (alpha : List α) :
    Primrec (wordsUpTo alpha) := by
  have heq : wordsUpTo alpha =
      Nat.rec (motive := fun _ => List (List α)) [[]]
        (fun _ prev => prev ++ alpha.flatMap (fun a => prev.map (fun w => a :: w))) := by
    funext n
    induction n with
    | zero => rfl
    | succ k ih => simp only [wordsUpTo, ih]
  rw [heq]
  refine Primrec.nat_rec₁ ([[]] : List (List α)) ?_
  have hcons : Primrec (fun p : α × List α => p.1 :: p.2) :=
    Primrec.list_cons.comp Primrec.fst Primrec.snd
  have hexpand : Primrec (fun p : Nat × List (List α) =>
      alpha.flatMap (fun a => p.2.map (fun w => a :: w))) := by
    refine Primrec.list_flatMap (Primrec.const alpha) ?_
    exact Primrec.list_map (Primrec.snd.comp Primrec.fst)
      (hcons.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
  exact Primrec.list_append.comp Primrec.snd hexpand

private theorem primrec_list_take {α : Type} [Primcodable α] :
    Primrec₂ (fun (n : Nat) (l : List α) => l.take n) := by
  let recStep : List α → Nat → List α := fun l n =>
    Nat.rec (motive := fun _ => List α) []
      (fun k acc => Option.casesOn l[k]? acc (fun x => acc ++ [x])) n
  have heq : ∀ n (l : List α), l.take n = recStep l n := by
    intro n l
    induction n with
    | zero => simp [recStep]
    | succ k ih =>
      change l.take (k + 1) = Option.casesOn l[k]? (recStep l k) (fun x => recStep l k ++ [x])
      rw [← ih]
      by_cases hk : k < l.length
      · rw [List.getElem?_eq_getElem hk, List.take_succ_eq_append_getElem hk]
      · have hge : l.length ≤ k := Nat.le_of_not_lt hk
        rw [List.getElem?_eq_none hge, List.take_of_length_le hge,
          List.take_of_length_le (Nat.le_succ_of_le hge)]
  have hprim : Primrec₂ (fun (n : Nat) (l : List α) => recStep l n) := by
    change Primrec (fun p : Nat × List α =>
      p.1.rec (motive := fun _ => List α) []
        (fun k acc => Option.casesOn p.2[k]? acc (fun x => acc ++ [x])))
    refine Primrec.nat_rec'
      (f := fun p : Nat × List α => p.1)
      (g := fun _ : Nat × List α => ([] : List α))
      (h := fun (p : Nat × List α) (q : Nat × List α) =>
        Option.casesOn p.2[q.1]? q.2 (fun x => q.2 ++ [x]))
      Primrec.fst (Primrec.const ([] : List α)) ?_
    refine Primrec.option_casesOn
      (o := fun p : (Nat × List α) × (Nat × List α) => p.1.2[p.2.1]?)
      (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd) ?_
    exact Primrec.list_append.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : List α)))
  simpa [Primrec₂, funext₂ heq] using hprim

private theorem primrec_list_drop {α : Type} [Primcodable α] :
    Primrec₂ (fun (n : Nat) (l : List α) => l.drop n) := by
  have hdrop_succ : ∀ k (l : List α), l.drop (k + 1) = (l.drop k).tail := by
    intro k l
    induction l generalizing k with
    | nil => simp
    | cons x xs ih =>
      cases k with
      | zero => simp
      | succ k' => exact ih k'
  have heq : ∀ n (l : List α), l.drop n =
      Nat.rec (motive := fun _ => List α) l (fun _ acc => acc.tail) n := by
    intro n l
    induction n with
    | zero => simp
    | succ k ih =>
      change l.drop (k + 1) = (Nat.rec (motive := fun _ => List α) l (fun _ acc => acc.tail) k).tail
      rw [← ih, hdrop_succ]
  have hprim : Primrec₂ (fun (n : Nat) (l : List α) =>
      Nat.rec (motive := fun _ => List α) l (fun _ acc => acc.tail) n) := by
    change Primrec (fun p : Nat × List α =>
      p.1.rec (motive := fun _ => List α) p.2 (fun _ acc => acc.tail))
    exact Primrec.nat_rec'
      (f := fun p : Nat × List α => p.1)
      (g := fun p : Nat × List α => p.2)
      (h := fun (_ : Nat × List α) (q : Nat × List α) => q.2.tail)
      Primrec.fst Primrec.snd
      (Primrec.list_tail.comp (Primrec.snd.comp Primrec.snd))
  simpa [Primrec₂, funext₂ heq] using hprim

private theorem primrec_applyNormalRuleBounded {α : Type} [Primcodable α] [DecidableEq α]
    (r : NormalRule α) :
    Primrec₂ (fun (L : Nat) (w : List α) =>
      if w.take r.lhs.length = r.lhs then
        let w' := w.drop r.lhs.length ++ r.rhs
        if w'.length ≤ L then [w'] else []
      else []) := by
  have hpre : PrimrecPred (fun p : Nat × List α => p.2.take r.lhs.length = r.lhs) :=
    PrimrecRel.comp Primrec.eq
      (primrec_list_take.comp (Primrec.const r.lhs.length) Primrec.snd) (Primrec.const r.lhs)
  have hw' : Primrec (fun p : Nat × List α => p.2.drop r.lhs.length ++ r.rhs) :=
    Primrec.list_append.comp
      (primrec_list_drop.comp (Primrec.const r.lhs.length) Primrec.snd)
      (Primrec.const r.rhs)
  have hlen : PrimrecPred (fun p : Nat × List α =>
      (p.2.drop r.lhs.length ++ r.rhs).length ≤ p.1) :=
    PrimrecRel.comp Primrec.nat_le (Primrec.list_length.comp hw') Primrec.fst
  have hinner : Primrec (fun p : Nat × List α =>
      if (p.2.drop r.lhs.length ++ r.rhs).length ≤ p.1 then
        [p.2.drop r.lhs.length ++ r.rhs]
      else []) :=
    Primrec.ite hlen (Primrec.list_cons.comp hw' (Primrec.const [])) (Primrec.const [])
  exact Primrec.ite hpre hinner (Primrec.const [])

private theorem primrec_normalStepBounded_list {α : Type} [Primcodable α] [DecidableEq α]
    (rs : List (NormalRule α)) :
    Primrec₂ (fun (L : Nat) (w : List α) =>
      rs.flatMap fun r =>
        if w.take r.lhs.length = r.lhs then
          let w' := w.drop r.lhs.length ++ r.rhs
          if w'.length ≤ L then [w'] else []
        else []) := by
  induction rs with
  | nil => exact Primrec.const []
  | cons r rs' ih =>
    change Primrec (fun p : Nat × List α =>
      (r :: rs').flatMap fun r =>
        if p.2.take r.lhs.length = r.lhs then
          let w' := p.2.drop r.lhs.length ++ r.rhs
          if w'.length ≤ p.1 then [w'] else []
        else [])
    simpa only [List.flatMap_cons] using
      Primrec.list_append.comp (primrec_applyNormalRuleBounded r) ih

private theorem primrec_normalStepBounded {α : Type} [Primcodable α] [DecidableEq α]
    (N : PostNormalSys α) :
    Primrec₂ (normalStepBounded N) :=
  primrec_normalStepBounded_list N.rules

private theorem primrec_filterLenLe {α : Type} [Primcodable α] (axs : List (List α)) :
    Primrec (fun L : Nat => axs.filter (fun w => decide (w.length ≤ L))) := by
  induction axs with
  | nil => exact Primrec.const []
  | cons ax axs' ih =>
    have hstep : (fun L : Nat => (ax :: axs').filter (fun w => decide (w.length ≤ L))) =
        fun L => if ax.length ≤ L then ax :: axs'.filter (fun w => decide (w.length ≤ L))
          else axs'.filter (fun w => decide (w.length ≤ L)) := by
      funext L
      by_cases h : ax.length ≤ L <;> simp [h]
    rw [hstep]
    exact Primrec.ite (PrimrecRel.comp Primrec.nat_le (Primrec.const ax.length) Primrec.id)
      (Primrec.list_cons.comp (Primrec.const ax) ih) ih

private theorem primrec_monotoneLayer {α : Type} [Primcodable α] [DecidableEq α]
    (N : PostNormalSys α) :
    Primrec₂ (fun (L : Nat) (n : Nat) => monotoneLayer N L n) := by
  have heq : (fun p : Nat × Nat => monotoneLayer N p.1 p.2) =
      fun p => Nat.rec (motive := fun _ => List (List α))
        (N.axioms.filter (fun w => decide (w.length ≤ p.1)))
        (fun _ prev => prev ++ prev.flatMap (normalStepBounded N p.1)) p.2 := by
    funext ⟨L, n⟩
    induction n with
    | zero => rfl
    | succ k ih => simp only [monotoneLayer, ih]
  change Primrec (fun p : Nat × Nat => monotoneLayer N p.1 p.2)
  rw [heq]
  refine Primrec.nat_rec'
    (f := fun p : Nat × Nat => p.2)
    (g := fun p : Nat × Nat => N.axioms.filter (fun w => decide (w.length ≤ p.1)))
    (h := fun (p : Nat × Nat) (q : Nat × List (List α)) =>
      q.2 ++ q.2.flatMap (normalStepBounded N p.1))
    Primrec.snd ((primrec_filterLenLe N.axioms).comp Primrec.fst) ?_
  have hflat : Primrec (fun p : (Nat × Nat) × (Nat × List (List α)) =>
      p.2.2.flatMap (normalStepBounded N p.1.1)) :=
    Primrec.list_flatMap (Primrec.snd.comp Primrec.snd)
      ((primrec_normalStepBounded N).comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
  exact Primrec.list_append.comp (Primrec.snd.comp Primrec.snd) hflat

private def listMemBool {α : Type} [DecidableEq α] (x : α) (xs : List α) : Bool :=
  xs.foldl (fun acc y => acc || decide (y = x)) false

private theorem listMemBool_eq_true_iff {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    listMemBool x xs = true ↔ x ∈ xs := by
  have hgen : ∀ (b : Bool) (ys : List α),
      ys.foldl (fun acc y => acc || decide (y = x)) b = true ↔ b = true ∨ x ∈ ys := by
    intro b ys
    induction ys generalizing b with
    | nil => simp
    | cons y ys' ih =>
      simp only [List.foldl_cons, ih, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
      tauto
  simpa [listMemBool] using hgen false xs

private theorem primrec_listMemBool {α : Type} [Primcodable α] [DecidableEq α] :
    Primrec₂ (listMemBool (α := α)) := by
  change Primrec (fun p : α × List α =>
    p.2.foldl (fun acc y => acc || decide (y = p.1)) false)
  refine Primrec.list_foldl
    (f := fun p : α × List α => p.2)
    (g := fun _ : α × List α => false)
    (h := fun (p : α × List α) (q : Bool × α) => q.1 || decide (q.2 = p.1))
    Primrec.snd (Primrec.const false) ?_
  have hbeq : Primrec (fun p : (α × List α) × (Bool × α) => decide (p.2.2 = p.1.1)) :=
    Primrec.beq.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
  exact Primrec.or.comp (Primrec.fst.comp Primrec.snd) hbeq

/-- **Computability of Monotone Post Normal Systems (`post43_monotone_normal_computablePred`):**
Every length-non-decreasing Post Normal System over a finite alphabet `α` has a primitive
recursive (hence `ComputablePred`) word-membership predicate, sharply contrasting with
`post43_normal_membership_undecidable`. -/
theorem post43_monotone_normal_computablePred {α : Type} [Fintype α] [DecidableEq α]
    [Primcodable α] (N : PostNormalSys α) (hMono : N.IsMonotone) :
    ComputablePred (fun w : List α => NormalDerives N w) := by
  let alpha : List α := Finset.univ.toList
  have halpha : ∀ a : α, a ∈ alpha := fun a => Finset.mem_toList.mpr (Finset.mem_univ a)
  have hprim : Primrec (fun w : List α =>
      listMemBool w (monotoneLayer N w.length (wordsUpTo alpha w.length).length)) :=
    primrec_listMemBool.comp Primrec.id
      ((primrec_monotoneLayer N).comp Primrec.list_length
        (Primrec.list_length.comp ((primrec_wordsUpTo alpha).comp Primrec.list_length)))
  have hpred : PrimrecPred (fun w : List α => NormalDerives N w) :=
    PrimrecPred.of_eq (PrimrecRel.comp Primrec.eq hprim (Primrec.const true)) fun w => by
      rw [listMemBool_eq_true_iff]
      exact ⟨fun h => (monotoneLayer_sound N w.length _ w h).1,
             fun h => monotoneLayer_complete N alpha halpha hMono w.length w h (Nat.le_refl _)⟩
  exact hpred.computablePred

/-- A Post Normal System is **prefix-deleting** if every rule has an empty right-hand side
(`u P ⊢ P`). -/
def PostNormalSys.IsPrefixDeleting {α : Type} (N : PostNormalSys α) : Prop :=
  ∀ r ∈ N.rules, r.rhs = []

private theorem mem_tails_of_suffix {α : Type} : ∀ {w ax : List α}, w <:+ ax → w ∈ ax.tails
  | _, [], h => by
    rcases h with ⟨t, ht⟩
    cases t <;> cases ht
    simp
  | w, a :: ax', h => by
    rcases h with ⟨t, ht⟩
    cases t with
    | nil =>
      simp only [List.nil_append] at ht
      subst ht
      simp
    | cons b t' =>
      simp only [List.cons_append, List.cons.injEq] at ht
      rcases ht with ⟨_, htail⟩
      exact List.mem_cons_of_mem _ (mem_tails_of_suffix ⟨t', htail⟩)

/-- **Prefix-Deleting Sharpness Collapse (`post43_prefix_deleting_suffix_collapse`):**
In a prefix-deleting Post Normal System (`u P ⊢ P`), every derivable word is a suffix of some
axiom; consequently, its language is finite (`Set.Finite`). -/
theorem post43_prefix_deleting_suffix_collapse {α : Type} (N : PostNormalSys α)
    (hDel : N.IsPrefixDeleting) :
    (∀ w, NormalDerives N w → ∃ ax ∈ N.axioms, w <:+ ax) ∧ Set.Finite N.normalLang := by
  have hsuf : ∀ w, NormalDerives N w → ∃ ax ∈ N.axioms, w <:+ ax := by
    intro w hder
    induction hder with
    | axiom_mem hax => exact ⟨_, hax, List.suffix_refl _⟩
    | step _ hstep ih =>
      rcases hstep with ⟨r, hr, P, rfl, rfl⟩
      rcases ih with ⟨ax, hax, hsub⟩
      have hrhs : r.rhs = [] := hDel r hr
      rw [hrhs, List.append_nil]
      exact ⟨ax, hax, (List.suffix_append r.lhs P).trans hsub⟩
  refine ⟨hsuf, ?_⟩
  classical
  have hsub : N.normalLang ⊆ ↑(N.axioms.flatMap List.tails).toFinset := by
    intro w hw
    rcases hsuf w hw.2 with ⟨ax, hax, hs⟩
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_flatMap]
    exact ⟨ax, hax, mem_tails_of_suffix hs⟩
  exact Set.Finite.subset (Finset.finite_toSet _) hsub

/-- A Post Normal System is **length-preserving** if every rule satisfies `|lhs| = |rhs|`. -/
def PostNormalSys.IsLengthPreserving {α : Type} (N : PostNormalSys α) : Prop :=
  ∀ r ∈ N.rules, r.lhs.length = r.rhs.length

/-- **Length-Preserving Sharpness Collapse (`post43_length_preserving_finite`):**
In a length-preserving Post Normal System over a finite alphabet `α`, every derivable word has
the same length as some axiom; consequently, the system is monotone and generates a finite
language. -/
theorem post43_length_preserving_finite {α : Type} [Fintype α] (N : PostNormalSys α)
    (hLen : N.IsLengthPreserving) :
    N.IsMonotone ∧
    (∀ w, NormalDerives N w → ∃ ax ∈ N.axioms, w.length = ax.length) ∧
    Set.Finite N.normalLang := by
  have hMono : N.IsMonotone := fun r hr => Nat.le_of_eq (hLen r hr)
  have heqLen : ∀ w, NormalDerives N w → ∃ ax ∈ N.axioms, w.length = ax.length := by
    intro w hder
    induction hder with
    | axiom_mem hax => exact ⟨_, hax, rfl⟩
    | step _ hstep ih =>
      rcases hstep with ⟨r, hr, P, rfl, rfl⟩
      rcases ih with ⟨ax, hax, hl⟩
      refine ⟨ax, hax, ?_⟩
      have hrlen := hLen r hr
      simp only [List.length_append] at hl ⊢
      omega
  refine ⟨hMono, heqLen, ?_⟩
  classical
  let maxL : Nat := N.axioms.foldr (fun ax m => max ax.length m) 0
  have haxLe : ∀ ax ∈ N.axioms, ax.length ≤ maxL := by
    have hgen : ∀ (xs : List (List α)) ax, ax ∈ xs →
        ax.length ≤ xs.foldr (fun a m => max a.length m) 0 := by
      intro xs ax hmem
      induction xs with
      | nil => cases hmem
      | cons a xs' ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hmem with rfl | htail
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih htail) (Nat.le_max_right _ _)
    exact hgen N.axioms
  let alpha : List α := Finset.univ.toList
  have hsub : N.normalLang ⊆ ↑(wordsUpTo alpha maxL).toFinset := by
    intro w hw
    rcases heqLen w hw.2 with ⟨ax, hax, hl⟩
    rw [Finset.mem_coe, List.mem_toFinset]
    exact (mem_wordsUpTo_iff alpha maxL w).mpr
      ⟨hl.symm ▸ haxLe ax hax, fun a _ => Finset.mem_toList.mpr (Finset.mem_univ a)⟩
  exact Set.Finite.subset (Finset.finite_toSet _) hsub

/-- A Post Normal System is a **pure single-symbol rotation system** if every rule has the form
`[a] P ⊢ P [a]`. -/
def PostNormalSys.IsPureSingleRotation {α : Type} (N : PostNormalSys α) : Prop :=
  ∀ r ∈ N.rules, ∃ a : α, r.lhs = [a] ∧ r.rhs = [a]

/-- **Single-Symbol Rotation Collapse (`post43_single_rotation_collapse`):**
In a pure single-symbol rotation Post Normal System (`[a] P ⊢ P [a]`), every derivable word is
an exact cyclic rotation of some axiom (`ax = u ++ v` and `w = v ++ u`). -/
theorem post43_single_rotation_collapse {α : Type} (N : PostNormalSys α)
    (hRot : N.IsPureSingleRotation) :
    ∀ w, NormalDerives N w → ∃ ax ∈ N.axioms, ∃ u v : List α, ax = u ++ v ∧ w = v ++ u := by
  intro w hder
  induction hder with
  | axiom_mem hax => exact ⟨_, hax, [], _, rfl, by simp⟩
  | step _ hstep ih =>
    rcases hstep with ⟨r, hr, P, rfl, rfl⟩
    rcases hRot r hr with ⟨a, hlhs, hrhs⟩
    rw [hlhs] at ih
    rw [hrhs]
    rcases ih with ⟨ax, hax, u, v, haxEq, hrotEq⟩
    cases v with
    | nil =>
      simp only [List.nil_append] at hrotEq
      rw [List.append_nil] at haxEq
      refine ⟨ax, hax, [a], P, ?_, rfl⟩
      rw [haxEq, ← hrotEq]
    | cons b v' =>
      simp only [List.cons_append, List.cons.injEq] at hrotEq
      rcases hrotEq with ⟨rfl, rfl⟩
      refine ⟨ax, hax, u ++ [a], v', ?_, ?_⟩
      · rw [haxEq, List.append_assoc]
        rfl
      · simp [List.append_assoc]

/-! ## Section 4: Kernel-Verified Concrete Derivation Traces (`rfl` / `decide`) -/

/-- Apply a single Post Normal rule `r` to `w`, returning `some (P ++ r.rhs)` if `r.lhs` is a
prefix of `w` with remainder `P`, and `none` otherwise. -/
def applyNormalRule? {α : Type} [DecidableEq α] (r : NormalRule α) (w : List α) :
    Option (List α) :=
  if w.take r.lhs.length = r.lhs then
    some (w.drop r.lhs.length ++ r.rhs)
  else
    none

/-- Soundness of `applyNormalRule?`: a `some w'` result witnesses a genuine `NormalStep`. -/
theorem normalStep_of_applyNormalRule? {α : Type} [DecidableEq α] {N : PostNormalSys α}
    {r : NormalRule α} (hr : r ∈ N.rules) {w w' : List α}
    (h : applyNormalRule? r w = some w') :
    NormalStep N w w' := by
  unfold applyNormalRule? at h
  split_ifs at h with hpre
  cases h
  refine ⟨r, hr, w.drop r.lhs.length, ?_, rfl⟩
  exact (hpre ▸ List.take_append_drop r.lhs.length w).symm

/-- Execute a finite sequence of rule indices starting from `cur` in Post Normal System `N`. -/
def runNormalTrace {α : Type} [DecidableEq α] (N : PostNormalSys α) :
    List α → List Nat → Option (List α)
  | cur, [] => some cur
  | cur, idx :: rest =>
    match N.rules[idx]? with
    | none => none
    | some r =>
      match applyNormalRule? r cur with
      | none => none
      | some next => runNormalTrace N next rest

/-- Executable certificate checker for a Post Normal derivation from axiom `start` via rule
indices `steps` to `target`. -/
def checkNormalTrace {α : Type} [DecidableEq α] (N : PostNormalSys α)
    (start : List α) (steps : List Nat) (target : List α) : Bool :=
  decide (start ∈ N.axioms) && decide (runNormalTrace N start steps = some target)

/-- Soundness of `runNormalTrace`: a `some target` execution produces a `NormalReach` proof. -/
theorem normalReach_of_runNormalTrace {α : Type} [DecidableEq α] (N : PostNormalSys α) :
    ∀ steps start target, runNormalTrace N start steps = some target →
      NormalReach N start target := by
  intro steps
  induction steps with
  | nil =>
    intro start target h
    simp only [runNormalTrace, Option.some.injEq] at h
    subst h
    exact Relation.ReflTransGen.refl
  | cons idx rest ih =>
    intro start target h
    simp only [runNormalTrace] at h
    cases hget : N.rules[idx]? with
    | none => simp [hget] at h
    | some r =>
      simp only [hget] at h
      cases happ : applyNormalRule? r start with
      | none => simp [happ] at h
      | some next =>
        simp only [happ] at h
        have hr : r ∈ N.rules := List.mem_of_getElem? hget
        exact Relation.ReflTransGen.head (normalStep_of_applyNormalRule? hr happ)
          (ih next target h)

/-- Soundness of `checkNormalTrace`: any `true` certificate yields a kernel `NormalDerives`
proof. -/
theorem normalDerives_of_checkNormalTrace {α : Type} [DecidableEq α] {N : PostNormalSys α}
    {start target : List α} {steps : List Nat}
    (h : checkNormalTrace N start steps target = true) :
    NormalDerives N target := by
  unfold checkNormalTrace at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact normalDerives_of_reach (NormalDerives.axiom_mem h.1)
    (normalReach_of_runNormalTrace N steps start target h.2)

/-- Four-symbol alphabet for the concrete Post Normal System generating `{ a^n b^n | n ≥ 1 }`
via Post's primed cyclic-rotation mechanism. -/
inductive AnBnSym where
  | a
  | b
  | a'
  | b'
  deriving DecidableEq

/-- Concrete 4-symbol, 5-rule, 1-axiom Post Normal System whose unprimed derivable words are
precisely `{ a^n b^n | n ≥ 1 }`. -/
def anbnNormalSys : PostNormalSys AnBnSym where
  terminals := {AnBnSym.a, AnBnSym.b}
  axioms := [[.a, .b]]
  rules :=
    [ { lhs := [.a], rhs := [.a'] },
      { lhs := [.a, .b], rhs := [.a', .a', .b', .b'] },
      { lhs := [.b], rhs := [.b'] },
      { lhs := [.a'], rhs := [.a] },
      { lhs := [.b'], rhs := [.b] } ]

/-- Helper word `a^n b^n` over `AnBnSym`. -/
def anbnWord (n : Nat) : List AnBnSym :=
  List.replicate n AnBnSym.a ++ List.replicate n AnBnSym.b

/-- `anbnNormalSys` is monotone (`|lhs| ≤ |rhs|` for every rule). -/
theorem anbnNormalSys_isMonotone : anbnNormalSys.IsMonotone := by
  intro r hr
  simp only [anbnNormalSys, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Four-phase cyclic invariant characterizing every word reachable in `anbnNormalSys`. -/
private inductive AnBnInv : List AnBnSym → Prop where
  | phase1 (n i j : Nat) (hn : 1 ≤ n) (hij : i + j = n) :
      AnBnInv (List.replicate i AnBnSym.a ++ List.replicate n AnBnSym.b ++
        List.replicate j AnBnSym.a')
  | phase2 (m i j : Nat) (hm : 1 ≤ m) (hij : i + j = m) :
      AnBnInv (List.replicate i AnBnSym.b ++ List.replicate m AnBnSym.a' ++
        List.replicate j AnBnSym.b')
  | phase3 (m i j : Nat) (hm : 1 ≤ m) (hij : i + j = m) :
      AnBnInv (List.replicate i AnBnSym.a' ++ List.replicate m AnBnSym.b' ++
        List.replicate j AnBnSym.a)
  | phase4 (m i j : Nat) (hm : 1 ≤ m) (hij : i + j = m) :
      AnBnInv (List.replicate i AnBnSym.b' ++ List.replicate m AnBnSym.a ++
        List.replicate j AnBnSym.b)

private theorem anbnInv_step {w₁ w₂ : List AnBnSym} (hinv : AnBnInv w₁)
    (hstep : NormalStep anbnNormalSys w₁ w₂) : AnBnInv w₂ := by
  rcases hstep with ⟨r, hr, P, hw₁, rfl⟩
  simp only [anbnNormalSys, List.mem_cons, List.not_mem_nil, or_false] at hr
  cases hinv with
  | phase1 n i j hn hij =>
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · -- Rule 0: `[.a] ⊢ [.a']`
      cases i with
      | zero =>
        cases n with
        | zero => omega
        | succ n' => simp [List.replicate_succ] at hw₁
      | succ i' =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at hw₁
        subst hw₁
        have heq : List.replicate i' AnBnSym.a ++ List.replicate n AnBnSym.b ++
            List.replicate j AnBnSym.a' ++ [AnBnSym.a'] =
            List.replicate i' AnBnSym.a ++ List.replicate n AnBnSym.b ++
            List.replicate (j + 1) AnBnSym.a' := by
          simp [List.replicate_succ', List.append_assoc]
        rw [heq]
        exact AnBnInv.phase1 n i' (j + 1) hn (by omega)
    · -- Rule 1: `[.a, .b] ⊢ [.a', .a', .b', .b']`
      cases i with
      | zero =>
        cases n with
        | zero => omega
        | succ n' => simp [List.replicate_succ] at hw₁
      | succ i' =>
        cases i' with
        | succ i'' =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hw₁
          exact False.elim (by cases hw₁.2.1)
        | zero =>
          cases n with
          | zero => omega
          | succ n' =>
            simp only [List.replicate_succ, List.replicate_zero, List.nil_append,
              List.cons_append, List.cons.injEq, true_and] at hw₁
            subst hw₁
            have heq : List.replicate n' AnBnSym.b ++ List.replicate j AnBnSym.a' ++
                [AnBnSym.a', AnBnSym.a', AnBnSym.b', AnBnSym.b'] =
                List.replicate n' AnBnSym.b ++ List.replicate (j + 2) AnBnSym.a' ++
                List.replicate 2 AnBnSym.b' := by
              simp [List.replicate_succ', List.append_assoc]
            rw [heq]
            have hj : j + 2 = n' + 2 := by omega
            rw [hj]
            exact AnBnInv.phase2 (n' + 2) n' 2 (by omega) (by omega)
    · -- Rule 2: `[.b] ⊢ [.b']`
      cases i with
      | succ i' => simp [List.replicate_succ] at hw₁
      | zero =>
        cases n with
        | zero => omega
        | succ n' =>
          simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
            List.cons_append, List.cons.injEq, true_and] at hw₁
          subst hw₁
          have heq : List.replicate n' AnBnSym.b ++ List.replicate j AnBnSym.a' ++
              [AnBnSym.b'] =
              List.replicate n' AnBnSym.b ++ List.replicate (n' + 1) AnBnSym.a' ++
              List.replicate 1 AnBnSym.b' := by
            have hj : j = n' + 1 := by omega
            subst hj
            simp [List.append_assoc]
          rw [heq]
          exact AnBnInv.phase2 (n' + 1) n' 1 (by omega) (by omega)
    · -- Rule 3: `[.a'] ⊢ [.a]` impossible in phase1 since `n ≥ 1`
      cases i with
      | succ i' => simp [List.replicate_succ] at hw₁
      | zero =>
        cases n with
        | zero => omega
        | succ n' => simp [List.replicate_succ] at hw₁
    · -- Rule 4: `[.b'] ⊢ [.b]` impossible in phase1
      cases i with
      | succ i' => simp [List.replicate_succ] at hw₁
      | zero =>
        cases n with
        | zero => omega
        | succ n' => simp [List.replicate_succ] at hw₁
  | phase2 m i j hm hij =>
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · cases i with
      | succ i' => simp [List.replicate_succ] at hw₁
      | zero =>
        cases m with
        | zero => omega
        | succ m' => simp [List.replicate_succ] at hw₁
    · cases i with
      | succ i' => simp [List.replicate_succ] at hw₁
      | zero =>
        cases m with
        | zero => omega
        | succ m' => simp [List.replicate_succ] at hw₁
    · -- Rule 2: `[.b] ⊢ [.b']`
      cases i with
      | zero =>
        cases m with
        | zero => omega
        | succ m' => simp [List.replicate_succ] at hw₁
      | succ i' =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at hw₁
        subst hw₁
        have heq : List.replicate i' AnBnSym.b ++ List.replicate m AnBnSym.a' ++
            List.replicate j AnBnSym.b' ++ [AnBnSym.b'] =
            List.replicate i' AnBnSym.b ++ List.replicate m AnBnSym.a' ++
            List.replicate (j + 1) AnBnSym.b' := by
          simp [List.replicate_succ', List.append_assoc]
        rw [heq]
        exact AnBnInv.phase2 m i' (j + 1) hm (by omega)
    · -- Rule 3: `[.a'] ⊢ [.a]`
      cases i with
      | succ i' => simp [List.replicate_succ] at hw₁
      | zero =>
        cases m with
        | zero => omega
        | succ m' =>
          simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
            List.cons_append, List.cons.injEq, true_and] at hw₁
          subst hw₁
          have hj : j = m' + 1 := by omega
          subst hj
          have heq : List.replicate m' AnBnSym.a' ++ List.replicate (m' + 1) AnBnSym.b' ++
              [AnBnSym.a] =
              List.replicate m' AnBnSym.a' ++ List.replicate (m' + 1) AnBnSym.b' ++
              List.replicate 1 AnBnSym.a := by
            simp
          rw [heq]
          exact AnBnInv.phase3 (m' + 1) m' 1 (by omega) (by omega)
    · cases i with
      | succ i' => simp [List.replicate_succ] at hw₁
      | zero =>
        cases m with
        | zero => omega
        | succ m' => simp [List.replicate_succ] at hw₁
  | phase3 m i j hm hij =>
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · cases i with
      | succ i' => simp [List.replicate_succ] at hw₁
      | zero =>
        cases m with
        | zero => omega
        | succ m' => simp [List.replicate_succ] at hw₁
    · cases i with
      | succ i' => simp [List.replicate_succ] at hw₁
      | zero =>
        cases m with
        | zero => omega
        | succ m' => simp [List.replicate_succ] at hw₁
    · cases i with
      | succ i' => simp [List.replicate_succ] at hw₁
      | zero =>
        cases m with
        | zero => omega
        | succ m' => simp [List.replicate_succ] at hw₁
    · -- Rule 3: `[.a'] ⊢ [.a]`
      cases i with
      | zero =>
        cases m with
        | zero => omega
        | succ m' => simp [List.replicate_succ] at hw₁
      | succ i' =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at hw₁
        subst hw₁
        have heq : List.replicate i' AnBnSym.a' ++ List.replicate m AnBnSym.b' ++
            List.replicate j AnBnSym.a ++ [AnBnSym.a] =
            List.replicate i' AnBnSym.a' ++ List.replicate m AnBnSym.b' ++
            List.replicate (j + 1) AnBnSym.a := by
          simp [List.replicate_succ', List.append_assoc]
        rw [heq]
        exact AnBnInv.phase3 m i' (j + 1) hm (by omega)
    · -- Rule 4: `[.b'] ⊢ [.b]`
      cases i with
      | succ i' => simp [List.replicate_succ] at hw₁
      | zero =>
        cases m with
        | zero => omega
        | succ m' =>
          simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
            List.cons_append, List.cons.injEq, true_and] at hw₁
          subst hw₁
          have hj : j = m' + 1 := by omega
          subst hj
          have heq : List.replicate m' AnBnSym.b' ++ List.replicate (m' + 1) AnBnSym.a ++
              [AnBnSym.b] =
              List.replicate m' AnBnSym.b' ++ List.replicate (m' + 1) AnBnSym.a ++
              List.replicate 1 AnBnSym.b := by
            simp
          rw [heq]
          exact AnBnInv.phase4 (m' + 1) m' 1 (by omega) (by omega)
  | phase4 m i j hm hij =>
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · -- Rule 0: `[.a] ⊢ [.a']` (when `i = 0`)
      cases i with
      | succ i' => simp [List.replicate_succ] at hw₁
      | zero =>
        cases m with
        | zero => omega
        | succ m' =>
          simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
            List.cons_append, List.cons.injEq, true_and] at hw₁
          subst hw₁
          have hj : j = m' + 1 := by omega
          subst hj
          have heq : List.replicate m' AnBnSym.a ++ List.replicate (m' + 1) AnBnSym.b ++
              [AnBnSym.a'] =
              List.replicate m' AnBnSym.a ++ List.replicate (m' + 1) AnBnSym.b ++
              List.replicate 1 AnBnSym.a' := by
            simp
          rw [heq]
          exact AnBnInv.phase1 (m' + 1) m' 1 (by omega) (by omega)
    · -- Rule 1: `[.a, .b] ⊢ [.a', .a', .b', .b']` (when `i = 0`, `m = 1`)
      cases i with
      | succ i' => simp [List.replicate_succ] at hw₁
      | zero =>
        cases m with
        | zero => omega
        | succ m' =>
          cases m' with
          | succ m'' =>
            simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
              List.cons_append, List.cons.injEq] at hw₁
            exact False.elim (by cases hw₁.2.1)
          | zero =>
            have hj : j = 1 := by omega
            subst hj
            simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
              List.cons_append, List.cons.injEq, true_and] at hw₁
            subst hw₁
            have heq : [AnBnSym.a', AnBnSym.a', AnBnSym.b', AnBnSym.b'] =
                List.replicate 0 AnBnSym.b ++ List.replicate 2 AnBnSym.a' ++
                List.replicate 2 AnBnSym.b' := rfl
            rw [heq]
            exact AnBnInv.phase2 2 0 2 (by omega) (by omega)
    · cases i with
      | succ i' => simp [List.replicate_succ] at hw₁
      | zero =>
        cases m with
        | zero => omega
        | succ m' => simp [List.replicate_succ] at hw₁
    · cases i with
      | succ i' => simp [List.replicate_succ] at hw₁
      | zero =>
        cases m with
        | zero => omega
        | succ m' => simp [List.replicate_succ] at hw₁
    · -- Rule 4: `[.b'] ⊢ [.b]`
      cases i with
      | zero =>
        cases m with
        | zero => omega
        | succ m' => simp [List.replicate_succ] at hw₁
      | succ i' =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at hw₁
        subst hw₁
        have heq : List.replicate i' AnBnSym.b' ++ List.replicate m AnBnSym.a ++
            List.replicate j AnBnSym.b ++ [AnBnSym.b] =
            List.replicate i' AnBnSym.b' ++ List.replicate m AnBnSym.a ++
            List.replicate (j + 1) AnBnSym.b := by
          simp [List.replicate_succ', List.append_assoc]
        rw [heq]
        exact AnBnInv.phase4 m i' (j + 1) hm (by omega)

private theorem anbnInv_of_derives {w : List AnBnSym} (h : NormalDerives anbnNormalSys w) :
    AnBnInv w := by
  induction h with
  | axiom_mem hax =>
    simp only [anbnNormalSys, List.mem_singleton] at hax
    subst hax
    exact AnBnInv.phase1 1 1 0 (by omega) (by omega)
  | step _ hstep ih => exact anbnInv_step ih hstep

private theorem anbnNormalSys_iter_step (n : Nat) (hn : 1 ≤ n) :
    NormalReach anbnNormalSys (anbnWord n) (anbnWord (n + 1)) := by
  -- Phase A: rotate `n - 1` copies of `.a` via Rule 0 (`a ⊢ a'`).
  have hrotA : ∀ k (m : Nat) (suf : List AnBnSym),
      NormalReach anbnNormalSys (List.replicate k AnBnSym.a ++ suf ++
        List.replicate m AnBnSym.a') (suf ++ List.replicate (m + k) AnBnSym.a') := by
    intro k
    induction k with
    | zero => intro m suf; simp; exact Relation.ReflTransGen.refl
    | succ k' ih =>
      intro m suf
      have hstep : NormalStep anbnNormalSys
          (List.replicate (k' + 1) AnBnSym.a ++ suf ++ List.replicate m AnBnSym.a')
          (List.replicate k' AnBnSym.a ++ suf ++ List.replicate (m + 1) AnBnSym.a') := by
        refine ⟨{ lhs := [AnBnSym.a], rhs := [AnBnSym.a'] }, by simp [anbnNormalSys],
          List.replicate k' AnBnSym.a ++ suf ++ List.replicate m AnBnSym.a', ?_, ?_⟩
        · simp [List.replicate_succ, List.append_assoc]
        · simp [List.replicate_succ', List.append_assoc]
      have hrest := ih (m + 1) suf
      have hadd : m + 1 + k' = m + (k' + 1) := by omega
      rw [hadd] at hrest
      exact Relation.ReflTransGen.head hstep hrest
  -- Phase B: rotate `k` copies of `.b` via Rule 2 (`b ⊢ b'`).
  have hrotB : ∀ k (m : Nat) (mid : List AnBnSym),
      NormalReach anbnNormalSys (List.replicate k AnBnSym.b ++ mid ++
        List.replicate m AnBnSym.b') (mid ++ List.replicate (m + k) AnBnSym.b') := by
    intro k
    induction k with
    | zero => intro m mid; simp; exact Relation.ReflTransGen.refl
    | succ k' ih =>
      intro m mid
      have hstep : NormalStep anbnNormalSys
          (List.replicate (k' + 1) AnBnSym.b ++ mid ++ List.replicate m AnBnSym.b')
          (List.replicate k' AnBnSym.b ++ mid ++ List.replicate (m + 1) AnBnSym.b') := by
        refine ⟨{ lhs := [AnBnSym.b], rhs := [AnBnSym.b'] }, by simp [anbnNormalSys],
          List.replicate k' AnBnSym.b ++ mid ++ List.replicate m AnBnSym.b', ?_, ?_⟩
        · simp [List.replicate_succ, List.append_assoc]
        · simp [List.replicate_succ', List.append_assoc]
      have hrest := ih (m + 1) mid
      have hadd : m + 1 + k' = m + (k' + 1) := by omega
      rw [hadd] at hrest
      exact Relation.ReflTransGen.head hstep hrest
  -- Phase C: rotate `k` copies of `.a'` via Rule 3 (`a' ⊢ a`).
  have hrotA' : ∀ k (m : Nat) (mid : List AnBnSym),
      NormalReach anbnNormalSys (List.replicate k AnBnSym.a' ++ mid ++
        List.replicate m AnBnSym.a) (mid ++ List.replicate (m + k) AnBnSym.a) := by
    intro k
    induction k with
    | zero => intro m mid; simp; exact Relation.ReflTransGen.refl
    | succ k' ih =>
      intro m mid
      have hstep : NormalStep anbnNormalSys
          (List.replicate (k' + 1) AnBnSym.a' ++ mid ++ List.replicate m AnBnSym.a)
          (List.replicate k' AnBnSym.a' ++ mid ++ List.replicate (m + 1) AnBnSym.a) := by
        refine ⟨{ lhs := [AnBnSym.a'], rhs := [AnBnSym.a] }, by simp [anbnNormalSys],
          List.replicate k' AnBnSym.a' ++ mid ++ List.replicate m AnBnSym.a, ?_, ?_⟩
        · simp [List.replicate_succ, List.append_assoc]
        · simp [List.replicate_succ', List.append_assoc]
      have hrest := ih (m + 1) mid
      have hadd : m + 1 + k' = m + (k' + 1) := by omega
      rw [hadd] at hrest
      exact Relation.ReflTransGen.head hstep hrest
  -- Phase D: rotate `k` copies of `.b'` via Rule 4 (`b' ⊢ b`).
  have hrotB' : ∀ k (m : Nat) (mid : List AnBnSym),
      NormalReach anbnNormalSys (List.replicate k AnBnSym.b' ++ mid ++
        List.replicate m AnBnSym.b) (mid ++ List.replicate (m + k) AnBnSym.b) := by
    intro k
    induction k with
    | zero => intro m mid; simp; exact Relation.ReflTransGen.refl
    | succ k' ih =>
      intro m mid
      have hstep : NormalStep anbnNormalSys
          (List.replicate (k' + 1) AnBnSym.b' ++ mid ++ List.replicate m AnBnSym.b)
          (List.replicate k' AnBnSym.b' ++ mid ++ List.replicate (m + 1) AnBnSym.b) := by
        refine ⟨{ lhs := [AnBnSym.b'], rhs := [AnBnSym.b] }, by simp [anbnNormalSys],
          List.replicate k' AnBnSym.b' ++ mid ++ List.replicate m AnBnSym.b, ?_, ?_⟩
        · simp [List.replicate_succ, List.append_assoc]
        · simp [List.replicate_succ', List.append_assoc]
      have hrest := ih (m + 1) mid
      have hadd : m + 1 + k' = m + (k' + 1) := by omega
      rw [hadd] at hrest
      exact Relation.ReflTransGen.head hstep hrest
  -- Assemble the full cycle `a^n b^n ->* a^{n+1} b^{n+1}`.
  cases n with
  | zero => omega
  | succ n' =>
    have hA : NormalReach anbnNormalSys (anbnWord (n' + 1))
        ([AnBnSym.a, AnBnSym.b] ++ List.replicate n' AnBnSym.b ++
          List.replicate n' AnBnSym.a') := by
      have h1 := hrotA n' 0 ([AnBnSym.a, AnBnSym.b] ++ List.replicate n' AnBnSym.b)
      have heq1 : List.replicate n' AnBnSym.a ++
          ([AnBnSym.a, AnBnSym.b] ++ List.replicate n' AnBnSym.b) ++
          List.replicate 0 AnBnSym.a' = anbnWord (n' + 1) := by
        rw [anbnWord, List.replicate_succ', List.replicate_succ, List.replicate_zero,
          List.append_nil]
        simp [List.append_assoc]
      rw [heq1] at h1
      simpa using h1
    have hExp : NormalStep anbnNormalSys
        ([AnBnSym.a, AnBnSym.b] ++ List.replicate n' AnBnSym.b ++
          List.replicate n' AnBnSym.a')
        (List.replicate n' AnBnSym.b ++ List.replicate (n' + 2) AnBnSym.a' ++
          List.replicate 2 AnBnSym.b') := by
      refine ⟨{ lhs := [AnBnSym.a, AnBnSym.b],
                rhs := [AnBnSym.a', AnBnSym.a', AnBnSym.b', AnBnSym.b'] },
        by simp [anbnNormalSys],
        List.replicate n' AnBnSym.b ++ List.replicate n' AnBnSym.a', ?_, ?_⟩
      · simp
      · simp [List.replicate_succ', List.append_assoc]
    have hB : NormalReach anbnNormalSys
        (List.replicate n' AnBnSym.b ++ List.replicate (n' + 2) AnBnSym.a' ++
          List.replicate 2 AnBnSym.b')
        (List.replicate (n' + 2) AnBnSym.a' ++ List.replicate (n' + 2) AnBnSym.b') := by
      have h2 := hrotB n' 2 (List.replicate (n' + 2) AnBnSym.a')
      have hadd : 2 + n' = n' + 2 := by omega
      rwa [hadd] at h2
    have hA' : NormalReach anbnNormalSys
        (List.replicate (n' + 2) AnBnSym.a' ++ List.replicate (n' + 2) AnBnSym.b')
        (List.replicate (n' + 2) AnBnSym.b' ++ List.replicate (n' + 2) AnBnSym.a) := by
      simpa using hrotA' (n' + 2) 0 (List.replicate (n' + 2) AnBnSym.b')
    have hB' : NormalReach anbnNormalSys
        (List.replicate (n' + 2) AnBnSym.b' ++ List.replicate (n' + 2) AnBnSym.a)
        (anbnWord (n' + 2)) := by
      simpa [anbnWord] using hrotB' (n' + 2) 0 (List.replicate (n' + 2) AnBnSym.a)
    exact Relation.ReflTransGen.trans hA
      (Relation.ReflTransGen.head hExp
        (Relation.ReflTransGen.trans hB (Relation.ReflTransGen.trans hA' hB')))

/-- **Exact Language Characterization of `anbnNormalSys`:** An unprimed word `w` over `{a, b}`
is derivable in `anbnNormalSys` if and only if `w = a^n b^n` for some `n ≥ 1`. -/
theorem anbnNormalSys_unprimed_iff (w : List AnBnSym)
    (hunp : ∀ s ∈ w, s = AnBnSym.a ∨ s = AnBnSym.b) :
    NormalDerives anbnNormalSys w ↔ ∃ n ≥ 1, w = anbnWord n := by
  constructor
  · intro hder
    have hinv := anbnInv_of_derives hder
    cases hinv with
    | phase1 n i j hn hij =>
      have hj0 : j = 0 := by
        cases j with
        | zero => rfl
        | succ j' =>
          have hmem : AnBnSym.a' ∈ List.replicate i AnBnSym.a ++ List.replicate n AnBnSym.b ++
              List.replicate (j' + 1) AnBnSym.a' := by simp [List.replicate_succ]
          rcases hunp AnBnSym.a' hmem with h | h <;> cases h
      subst hj0
      have hin : i = n := by omega
      subst hin
      exact ⟨i, hn, by simp [anbnWord]⟩
    | phase2 m i j hm hij =>
      cases m with
      | zero => omega
      | succ m' =>
        have hmem : AnBnSym.a' ∈ List.replicate i AnBnSym.b ++
            List.replicate (m' + 1) AnBnSym.a' ++ List.replicate j AnBnSym.b' := by
          simp [List.replicate_succ]
        rcases hunp AnBnSym.a' hmem with h | h <;> cases h
    | phase3 m i j hm hij =>
      cases m with
      | zero => omega
      | succ m' =>
        have hmem : AnBnSym.b' ∈ List.replicate i AnBnSym.a' ++
            List.replicate (m' + 1) AnBnSym.b' ++ List.replicate j AnBnSym.a := by
          simp [List.replicate_succ]
        rcases hunp AnBnSym.b' hmem with h | h <;> cases h
    | phase4 m i j hm hij =>
      have hi0 : i = 0 := by
        cases i with
        | zero => rfl
        | succ i' =>
          have hmem : AnBnSym.b' ∈ List.replicate (i' + 1) AnBnSym.b' ++
              List.replicate m AnBnSym.a ++ List.replicate j AnBnSym.b := by
            simp [List.replicate_succ]
          rcases hunp AnBnSym.b' hmem with h | h <;> cases h
      subst hi0
      have hjm : j = m := by omega
      subst hjm
      exact ⟨j, hm, by simp [anbnWord]⟩
  · rintro ⟨n, hn, rfl⟩
    clear hunp
    cases n with
    | zero => omega
    | succ n' =>
      induction n' with
      | zero => exact NormalDerives.axiom_mem (by simp [anbnNormalSys, anbnWord])
      | succ k ih =>
        exact normalDerives_of_reach (ih (by omega))
          (anbnNormalSys_iter_step (k + 1) (by omega))

/-- Kernel-verified (`rfl`) concrete trace deriving `a a b b` in `anbnNormalSys`. -/
theorem trace_anbn_2_cert :
    checkNormalTrace anbnNormalSys [.a, .b] [1, 3, 3, 4, 4] [.a, .a, .b, .b] = true := rfl

/-- Kernel derivation proof for `a a b b` in `anbnNormalSys` extracted from the `rfl` trace. -/
theorem trace_anbn_2_derives : NormalDerives anbnNormalSys [.a, .a, .b, .b] :=
  normalDerives_of_checkNormalTrace trace_anbn_2_cert

/-- Kernel-verified (`rfl`) concrete trace deriving `a a a b b b` in `anbnNormalSys`. -/
theorem trace_anbn_3_cert :
    checkNormalTrace anbnNormalSys [.a, .b] [1, 3, 3, 4, 4, 0, 1, 2, 3, 3, 3, 4, 4, 4]
      [.a, .a, .a, .b, .b, .b] = true := rfl

/-- Kernel derivation proof for `a a a b b b` in `anbnNormalSys` extracted from the `rfl`
trace. -/
theorem trace_anbn_3_derives : NormalDerives anbnNormalSys [.a, .a, .a, .b, .b, .b] :=
  normalDerives_of_checkNormalTrace trace_anbn_3_cert

/-- Negative membership witness: `a b a` is not derivable in `anbnNormalSys`. -/
theorem trace_aba_not_derives : ¬ NormalDerives anbnNormalSys [.a, .b, .a] := by
  intro hder
  have hunp : ∀ s ∈ ([AnBnSym.a, AnBnSym.b, AnBnSym.a] : List AnBnSym),
      s = AnBnSym.a ∨ s = AnBnSym.b := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> simp
  rcases (anbnNormalSys_unprimed_iff [.a, .b, .a] hunp).mp hder with ⟨n, _, heq⟩
  have hlen := congrArg List.length heq
  simp [anbnWord] at hlen
  omega

/-- Kernel-verified (`rfl`) full cyclic-rotation trace `a b ⊢ b a' ⊢ a' b' ⊢ b' a ⊢ a b` in
`anbnNormalSys` demonstrating Post's two-phase unprimed/primed cyclic sweep. -/
theorem trace_cyclic_rotation_cert :
    checkNormalTrace anbnNormalSys [.a, .b] [0, 2, 3, 4] [.a, .b] = true := rfl

/-- Kernel-verified (`rfl`) concrete Post Normal System simulating a single interior Semi-Thue
rewrite `b ⊢ a` inside the word `a b a` via primed cyclic rotation. -/
def cyclicDemoNormalSys : PostNormalSys (PostPrimedSym Bool) where
  terminals := {.unprimed false, .unprimed true}
  axioms := [[.unprimed false, .unprimed true, .unprimed false]]
  rules :=
    [ { lhs := [.unprimed false], rhs := [.primed false] },
      { lhs := [.unprimed true], rhs := [.primed true] },
      { lhs := [.unprimed true], rhs := [.primed false] },
      { lhs := [.primed false], rhs := [.unprimed false] },
      { lhs := [.primed true], rhs := [.unprimed true] } ]

/-- Kernel-verified (`rfl`) trace showing how `cyclicDemoNormalSys` rotates `false` to the
back as `false'`, applies the interior rule `true ⊢ false'`, rotates the trailing `false` to
`false'`, and unprimes all three symbols back to `[false, false, false]`. -/
theorem trace_cyclic_interior_rewrite_cert :
    checkNormalTrace cyclicDemoNormalSys
      [.unprimed false, .unprimed true, .unprimed false]
      [0, 2, 0, 3, 3, 3]
      [.unprimed false, .unprimed false, .unprimed false] = true := rfl

/-- Kernel derivation proof for the interior Semi-Thue rewrite simulated by cyclic rotation. -/
theorem trace_cyclic_interior_rewrite_derives :
    NormalDerives cyclicDemoNormalSys
      [.unprimed false, .unprimed false, .unprimed false] :=
  normalDerives_of_checkNormalTrace trace_cyclic_interior_rewrite_cert

end PNP.Post43
