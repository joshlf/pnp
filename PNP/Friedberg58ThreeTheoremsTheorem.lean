/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Friedberg58SplittingAndMaximalCore

/-!
# Friedberg (1958) Three Theorems: Unified Flagship Package, Sharpness, and Concrete Witnesses

This module unifies the three classical computability theorems of:

- **Richard M. Friedberg**, *Three theorems on recursive enumeration. I. Decomposition.
  II. Maximal set. III. Enumeration without duplication*, Journal of Symbolic Logic
  23(3):309–316 (1958), `doi:10.2307/2964290`,

into the flagship theorem `friedberg58_three_theorems`, proves three sharp boundary results
contrasting each theorem with its computable/lattice/acceptable-numbering counterpart, and
provides kernel-verified concrete finite-stage witnesses (`rfl`/`decide`) illustrating each
construction's conflict-resolution step.

## Main Components

1. **Sharpness results (`Section 1`):**
   - *Theorem I sharpness:* Every computable set splits into computable halves
     (`computable_splits_computably`), and no computable set splits into two disjoint
     non-computable RE sets (`computable_no_noncomputable_re_split`), yielding the exact
     characterization `re_splits_into_noncomputable_re_iff`.
   - *Theorem II sharpness:* Lattice-coatom characterization of maximality in `ℰ / Fin`
     (`isMaximal_iff_coatom`), impossibility of non-trivially splitting `Mᶜ` by RE sets
     (`maximal_compl_no_nontrivial_re_split`), and the direct Theorem I vs. Theorem II contrast
     on `friedbergMaximalSet` (`maximal_self_splits_yet_compl_unsplit`).
   - *Theorem III sharpness:* The standard Gödel numbering `W` admits computable union and
     singleton index operators (`W_hasComputableUnionAndSingleton`), whereas NO Friedberg
     numbering can support both (`not_hasComputableUnionAndSingleton_of_friedberg`).
2. **Flagship unified package (`Section 2`):**
   `friedberg58_three_theorems` bundling Theorems I, II, III, the `Maximal → Hypersimple → Simple`
   hierarchy, and the acceptable-numbering separation.
3. **Kernel-verified concrete finite-stage witnesses (`Section 3`):**
   Executable finite-table models of Theorem I priority splitting, Theorem II `e`-state marker
   shifts, and Theorem III follower-displacement transitions verified directly by `rfl`/`decide`.
-/

namespace PNP.Friedberg58

open Encodable Denumerable
open Nat.Partrec (Code)

/-! ## Section 1: Sharpness Results Contrasting Theorems I, II, and III -/

/-- Every computable set `A` splits into two disjoint computable halves
`(A ∩ Even, A ∩ Odd)`. -/
theorem computable_splits_computably {A : Set ℕ}
    (hA : ComputablePred (fun x : ℕ => x ∈ A)) :
    ∃ B₀ B₁ : Set ℕ,
      ComputablePred (fun x : ℕ => x ∈ B₀) ∧
      ComputablePred (fun x : ℕ => x ∈ B₁) ∧
      B₀ ∪ B₁ = A ∧ B₀ ∩ B₁ = ∅ := by
  obtain ⟨f, hfComp, hfEq⟩ := ComputablePred.computable_iff.mp hA
  let B₀ : Set ℕ := { x : ℕ | x ∈ A ∧ x % 2 = 0 }
  let B₁ : Set ℕ := { x : ℕ | x ∈ A ∧ x % 2 = 1 }
  have hMod : Computable (fun x : ℕ => x % 2) :=
    (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)).to_comp
  have hB0Comp : ComputablePred (fun x : ℕ => x ∈ B₀) := by
    refine ComputablePred.computable_iff.mpr
      ⟨fun x => f x && decide (x % 2 = 0),
        Primrec.and.to_comp.comp hfComp
          ((Primrec.eq.comp Primrec.fst Primrec.snd).decide.to_comp.comp
            (hMod.pair (Computable.const 0))), ?_⟩
    funext x
    have hx : (x ∈ A) = (f x = true) := congrFun hfEq x
    simp [B₀, hx]
  have hB1Comp : ComputablePred (fun x : ℕ => x ∈ B₁) := by
    refine ComputablePred.computable_iff.mpr
      ⟨fun x => f x && decide (x % 2 = 1),
        Primrec.and.to_comp.comp hfComp
          ((Primrec.eq.comp Primrec.fst Primrec.snd).decide.to_comp.comp
            (hMod.pair (Computable.const 1))), ?_⟩
    funext x
    have hx : (x ∈ A) = (f x = true) := congrFun hfEq x
    simp [B₁, hx]
  refine ⟨B₀, B₁, hB0Comp, hB1Comp, ?_, ?_⟩
  · ext x
    simp only [Set.mem_union, B₀, B₁, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hxA
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · exact Or.inl ⟨hxA, h⟩
      · exact Or.inr ⟨hxA, h⟩
  · ext x
    simp only [Set.mem_inter_iff, B₀, B₁, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, h0⟩, ⟨_, h1⟩⟩
    omega

/-- Any disjoint RE splitting `B₀ ∪ B₁ = A` of a *computable* set `A` forces both pieces
`B₀` and `B₁` to be computable (via Post's theorem). -/
theorem computable_no_noncomputable_re_split {A B₀ B₁ : Set ℕ}
    (hA : ComputablePred (fun x : ℕ => x ∈ A))
    (h0 : IsRE B₀) (h1 : IsRE B₁)
    (hU : B₀ ∪ B₁ = A) (hD : B₀ ∩ B₁ = ∅) :
    ComputablePred (fun x : ℕ => x ∈ B₀) ∧ ComputablePred (fun x : ℕ => x ∈ B₁) := by
  have hAComplRE : IsRE Aᶜ := ((computablePred_iff_isRE_and_compl A).mp hA).2
  have hB0Compl : B₀ᶜ = Aᶜ ∪ B₁ := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_union]
    constructor
    · intro hxNot0
      by_cases hxA : x ∈ A
      · rw [← hU] at hxA
        rcases hxA with hx0 | hx1
        · exact absurd hx0 hxNot0
        · exact Or.inr hx1
      · exact Or.inl hxA
    · rintro (hxNotA | hx1) hx0
      · exact hxNotA (hU ▸ Or.inl hx0)
      · have hE : x ∈ (∅ : Set ℕ) := hD ▸ ⟨hx0, hx1⟩
        exact Set.notMem_empty x hE
  have hB1Compl : B₁ᶜ = Aᶜ ∪ B₀ := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_union]
    constructor
    · intro hxNot1
      by_cases hxA : x ∈ A
      · rw [← hU] at hxA
        rcases hxA with hx0 | hx1
        · exact Or.inr hx0
        · exact absurd hx1 hxNot1
      · exact Or.inl hxA
    · rintro (hxNotA | hx0) hx1
      · exact hxNotA (hU ▸ Or.inr hx1)
      · have hE : x ∈ (∅ : Set ℕ) := hD ▸ ⟨hx0, hx1⟩
        exact Set.notMem_empty x hE
  exact ⟨(computablePred_iff_isRE_and_compl B₀).mpr ⟨h0, hB0Compl ▸ isRE_union hAComplRE h1⟩,
         (computablePred_iff_isRE_and_compl B₁).mpr ⟨h1, hB1Compl ▸ isRE_union hAComplRE h0⟩⟩

/-- **Exact Sharpness Characterization of Theorem I:** an RE set `A` admits a disjoint
RE splitting into two non-computable RE sets *if and only if* `A` is non-computable. -/
theorem re_splits_into_noncomputable_re_iff {A : Set ℕ} (hA : IsRE A) :
    (∃ B₀ B₁ : Set ℕ,
      IsRE B₀ ∧ IsRE B₁ ∧ B₀ ∪ B₁ = A ∧ B₀ ∩ B₁ = ∅ ∧
      ¬ ComputablePred (fun x : ℕ => x ∈ B₀) ∧
      ¬ ComputablePred (fun x : ℕ => x ∈ B₁)) ↔
    ¬ ComputablePred (fun x : ℕ => x ∈ A) := by
  constructor
  · rintro ⟨B₀, B₁, h0, h1, hU, hD, hNot0, _⟩ hAComp
    exact hNot0 (computable_no_noncomputable_re_split hAComp h0 h1 hU hD).1
  · intro hANonComp
    obtain ⟨B₀, B₁, h0, h1, hU, hD, hNot0, hNot1, _, _⟩ :=
      friedberg58_theorem_i_splitting hA hANonComp
    exact ⟨B₀, B₁, h0, h1, hU, hD, hNot0, hNot1⟩

/-- Inclusion modulo finite sets (`A ⊆* B`): `A \ B` is finite. -/
def SubModFin (A B : Set ℕ) : Prop :=
  (A \ B).Finite

/-- Equality modulo finite sets (`A =* B`): both `A \ B` and `B \ A` are finite. -/
def EqModFin (A B : Set ℕ) : Prop :=
  (A \ B).Finite ∧ (B \ A).Finite

/-- **Lattice Coatom Characterization of Maximality in `ℰ / Fin`:**
`M` is maximal iff `M` is RE, `M ≠* Set.univ`, and every RE superset modulo finite sets
(`M ⊆* R`) satisfies `R =* M` or `R =* Set.univ`. -/
theorem isMaximal_iff_coatom (M : Set ℕ) :
    IsMaximal M ↔
      IsRE M ∧ ¬ EqModFin M Set.univ ∧
      ∀ R : Set ℕ, IsRE R → SubModFin M R → EqModFin R M ∨ EqModFin R Set.univ := by
  constructor
  · rintro ⟨hMRE, hMInf, hMax⟩
    refine ⟨hMRE, ?_, ?_⟩
    · rintro ⟨_, hUnivDiff⟩
      have hEq : Set.univ \ M = Mᶜ := by ext x; simp
      exact hMInf (hEq ▸ hUnivDiff)
    · intro R hRRE hSub
      rcases hMax R hRRE with hFin | hFin
      · left
        have hEq : R \ M = R ∩ Mᶜ := rfl
        exact ⟨hEq ▸ hFin, hSub⟩
      · right
        refine ⟨by simp, ?_⟩
        have hSubDiff : Set.univ \ R ⊆ (Mᶜ \ R) ∪ (M \ R) := by
          intro x hx
          simp only [Set.mem_sdiff, Set.mem_univ, true_and] at hx
          by_cases hxM : x ∈ M
          · exact Or.inr ⟨hxM, hx⟩
          · exact Or.inl ⟨hxM, hx⟩
        exact (hFin.union hSub).subset hSubDiff
  · rintro ⟨hMRE, hNotUniv, hCoatom⟩
    refine ⟨hMRE, ?_, ?_⟩
    · intro hComplFin
      apply hNotUniv
      refine ⟨by simp, ?_⟩
      have hEq : Set.univ \ M = Mᶜ := by ext x; simp
      exact hEq ▸ hComplFin
    · intro R hRRE
      have hUR : IsRE (M ∪ R) := isRE_union hMRE hRRE
      have hSub : SubModFin M (M ∪ R) := by
        have hEmpty : M \ (M ∪ R) = ∅ := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_union, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hx, hNot⟩
          exact hNot (Or.inl hx)
        simp [SubModFin, hEmpty]
      rcases hCoatom (M ∪ R) hUR hSub with ⟨hDiff, _⟩ | ⟨_, hUnivDiff⟩
      · left
        have hSubRM : R ∩ Mᶜ ⊆ (M ∪ R) \ M := by
          intro x ⟨hxR, hxNotM⟩
          exact ⟨Or.inr hxR, hxNotM⟩
        exact hDiff.subset hSubRM
      · right
        have hSubMR : Mᶜ \ R ⊆ Set.univ \ (M ∪ R) := by
          intro x ⟨hxNotM, hxNotR⟩
          simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, not_or, true_and]
          exact ⟨hxNotM, hxNotR⟩
        exact hUnivDiff.subset hSubMR

/-- **Complement Splitting Obstruction for Maximal Sets:** no two disjoint RE sets can
split the complement of a maximal set into two infinite pieces. -/
theorem maximal_compl_no_nontrivial_re_split {M B₀ B₁ : Set ℕ}
    (hM : IsMaximal M) (h0 : IsRE B₀) (_h1 : IsRE B₁)
    (hDisj : B₀ ∩ B₁ = ∅) (_hCov : Mᶜ ⊆ B₀ ∪ B₁) :
    (B₀ ∩ Mᶜ).Finite ∨ (B₁ ∩ Mᶜ).Finite := by
  rcases hM.2.2 B₀ h0 with hFin | hFin
  · exact Or.inl hFin
  · right
    refine hFin.subset ?_
    rintro x ⟨hx1, hxCompl⟩
    refine ⟨hxCompl, fun hx0 => ?_⟩
    have hE : x ∈ (∅ : Set ℕ) := hDisj ▸ ⟨hx0, hx1⟩
    exact Set.notMem_empty x hE

/-- **Direct Theorem I vs. Theorem II Contrast:** `friedbergMaximalSet` itself splits into
two disjoint non-computable RE halves, yet its complement cannot be split into two infinite
pieces by any RE set. -/
theorem maximal_self_splits_yet_compl_unsplit :
    (∃ B₀ B₁ : Set ℕ,
      IsRE B₀ ∧ IsRE B₁ ∧
      B₀ ∪ B₁ = friedbergMaximalSet ∧ B₀ ∩ B₁ = ∅ ∧
      ¬ ComputablePred (fun x : ℕ => x ∈ B₀) ∧
      ¬ ComputablePred (fun x : ℕ => x ∈ B₁)) ∧
    (∀ R : Set ℕ, IsRE R →
      (R ∩ friedbergMaximalSetᶜ).Finite ∨ (friedbergMaximalSetᶜ \ R).Finite) := by
  have hProps := friedbergMaximalSet_full_properties
  obtain ⟨B₀, B₁, h0, h1, hU, hD, hNot0, hNot1, _, _⟩ :=
    friedberg58_theorem_i_splitting hProps.1.1 hProps.2.2.2.1
  exact ⟨⟨B₀, B₁, h0, h1, hU, hD, hNot0, hNot1⟩, hProps.1.2.2⟩

/-- A numbering `F : ℕ → Set ℕ` has computable union and singleton operators if there exist
computable `u : ℕ → ℕ → ℕ` and `s : ℕ → ℕ` realizing `F (u i j) = F i ∪ F j` and
`F (s x) = {x}`. -/
def HasComputableUnionAndSingleton (F : ℕ → Set ℕ) : Prop :=
  (∃ u : ℕ → ℕ → ℕ, Computable (fun p : ℕ × ℕ => u p.1 p.2) ∧
    ∀ i j, F (u i j) = F i ∪ F j) ∧
  (∃ s : ℕ → ℕ, Computable s ∧ ∀ x, F (s x) = {x})

/-- The standard Gödel numbering `W` admits computable union and singleton index operators. -/
theorem W_hasComputableUnionAndSingleton : HasComputableUnionAndSingleton W := by
  constructor
  · -- Binary union operator via `Code.curry` on bounded stage disjunction.
    let predU : ℕ → ℕ → Bool :=
      fun n s =>
        WStageBool n.unpair.1.unpair.1 s n.unpair.2 || WStageBool n.unpair.1.unpair.2 s n.unpair.2
    have hBool : Computable fun q : ℕ × ℕ => predU q.1 q.2 :=
      (Primrec.or.comp
        (primrec_WStageBool.comp
          (((Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))).pair
            Primrec.snd).pair
            (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))))
        (primrec_WStageBool.comp
          (((Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))).pair
            Primrec.snd).pair
            (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))))).to_comp
    have hPartU : Partrec (fun n : ℕ => Nat.rfind (boolSearchPFun predU n)) :=
      partrec_rfind_bool hBool
    obtain ⟨cU, hcU⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hPartU)
    let u : ℕ → ℕ → ℕ := fun i j => encode (Code.curry cU (Nat.pair i j))
    have huComp : Computable fun p : ℕ × ℕ => u p.1 p.2 :=
      (Primrec.encode.comp
        (Code.primrec₂_curry.comp (Primrec.const cU)
          (Primrec₂.natPair.comp Primrec.fst Primrec.snd))).to_comp
    refine ⟨u, huComp, fun i j => ?_⟩
    ext x
    simp only [W, Set.mem_ofPred_eq, u, phi_encode, Code.eval_curry, Set.mem_union]
    rw [congrFun hcU (Nat.pair (Nat.pair i j) x), rfind_boolSearchPFun_dom]
    simp only [predU, Nat.unpair_pair, Bool.or_eq_true, ← mem_W_iff, mem_W_iff_exists_WStage]
    exact ⟨fun ⟨s, h⟩ => h.elim (fun h1 => Or.inl ⟨s, h1⟩) (fun h2 => Or.inr ⟨s, h2⟩),
      fun h => h.elim (fun ⟨s, h1⟩ => ⟨s, Or.inl h1⟩) (fun ⟨s, h2⟩ => ⟨s, Or.inr h2⟩)⟩
  · -- Singleton operator via `Code.curry` on equality test.
    let predS : ℕ → ℕ → Bool := fun n _ => decide (n.unpair.2 = n.unpair.1)
    have hBool : Computable fun q : ℕ × ℕ => predS q.1 q.2 :=
      (Primrec.eq.comp
        (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
        (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))).decide.to_comp
    have hPartS : Partrec (fun n : ℕ => Nat.rfind (boolSearchPFun predS n)) :=
      partrec_rfind_bool hBool
    obtain ⟨cS, hcS⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hPartS)
    let s : ℕ → ℕ := fun a => encode (Code.curry cS a)
    have hsComp : Computable s :=
      (Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const cS) Primrec.id)).to_comp
    refine ⟨s, hsComp, fun a => ?_⟩
    ext x
    simp only [W, Set.mem_ofPred_eq, s, phi_encode, Code.eval_curry, Set.mem_singleton_iff]
    rw [congrFun hcS (Nat.pair a x), rfind_boolSearchPFun_dom]
    simp [predS, Nat.unpair_pair]

/-- **Sharpness of Theorem III:** NO Friedberg numbering can support both computable binary
union and computable singleton index operators (otherwise diagonalization produces a
computable RE set contradicting surjectivity). -/
theorem not_hasComputableUnionAndSingleton_of_friedberg {F : ℕ → Set ℕ}
    (hF : IsFriedbergNumbering F) :
    ¬ HasComputableUnionAndSingleton F := by
  rintro ⟨⟨u, huComp, huSpec⟩, ⟨s, hsComp, hsSpec⟩⟩
  obtain ⟨_, hSurj, hInj⟩ := hF
  -- Diagonal set `D := { i | i ∉ F i }` is computable via `u i (s i) ≠ i`.
  let D : Set ℕ := { i : ℕ | i ∉ F i }
  have hMemIff : ∀ i : ℕ, i ∈ F i ↔ u i (s i) = i := by
    intro i
    constructor
    · intro hi
      apply hInj
      rw [huSpec, hsSpec]
      ext x
      simp only [Set.mem_union, Set.mem_singleton_iff]
      exact ⟨fun h => h.elim id (fun hEq => hEq ▸ hi), Or.inl⟩
    · intro hEq
      have hIn : i ∈ F (u i (s i)) := by
        rw [huSpec, hsSpec]
        exact Or.inr rfl
      rwa [hEq] at hIn
  have hDComp : ComputablePred (fun i : ℕ => i ∈ D) := by
    have hUS : Computable fun i : ℕ => u i (s i) := huComp.comp (Computable.id.pair hsComp)
    refine ComputablePred.computable_iff.mpr
      ⟨fun i => !decide (u i (s i) = i),
        Primrec.not.to_comp.comp
          ((Primrec.eq.comp Primrec.fst Primrec.snd).decide.to_comp.comp
            (hUS.pair Computable.id)), ?_⟩
    funext i
    simp [D, hMemIff]
  obtain ⟨k, hk⟩ := hSurj D (isRE_of_computablePred hDComp)
  have hDiag : k ∈ F k ↔ k ∉ F k := by
    have := Set.ext_iff.mp hk k
    exact this
  exact not_iff_self hDiag.symm

/-- `friedbergSet` cannot support computable union and singleton operators. -/
theorem friedbergSet_no_computable_union_and_singleton :
    ¬ HasComputableUnionAndSingleton friedbergSet :=
  not_hasComputableUnionAndSingleton_of_friedberg friedberg58_theorem_iii_unique_enum

/-! ## Section 2: Flagship Unified Package (`friedberg58_three_theorems`) -/

/-- **Flagship Unified Package — Friedberg (1958) Three Theorems on Recursive Enumeration:**
Combines all three landmark theorems of Friedberg (*J. Symbolic Logic* 23(3):309–316, 1958)
together with their structural consequences and sharpness separations:
1. **Theorem I (RE Decomposition / Splitting):** Every non-computable RE set splits into two
   disjoint non-computable RE sets satisfying Friedberg's strong splitting property.
2. **Theorem II (Maximal RE Set):** `friedbergMaximalSet` is a maximal RE set (a coatom of
   `ℰ / Fin`), hence hypersimple, simple, non-computable, and not many-one complete.
3. **Theorem III (Enumeration Without Duplication):** `friedbergSet` is a uniformly RE,
   surjective, strictly injective numbering of all RE sets, possessing neither computable
   self-padding, nor any computable translation from `W`, nor computable union+singleton
   operators (contrasting sharply with the standard Gödel numbering `W`). -/
theorem friedberg58_three_theorems :
    (∀ A : Set ℕ, IsRE A → ¬ ComputablePred (fun x : ℕ => x ∈ A) →
      ∃ B₀ B₁ : Set ℕ,
        IsRE B₀ ∧ IsRE B₁ ∧ B₀ ∪ B₁ = A ∧ B₀ ∩ B₁ = ∅ ∧
        ¬ ComputablePred (fun x : ℕ => x ∈ B₀) ∧
        ¬ ComputablePred (fun x : ℕ => x ∈ B₁)) ∧
    (IsMaximal friedbergMaximalSet ∧
      IsHypersimple friedbergMaximalSet ∧
      IsSimple friedbergMaximalSet ∧
      ¬ ComputablePred (fun x : ℕ => x ∈ friedbergMaximalSet) ∧
      ¬ ManyOneRed K friedbergMaximalSet) ∧
    (IsFriedbergNumbering friedbergSet ∧
      HasSelfPadding W ∧
      ¬ HasSelfPadding friedbergSet ∧
      HasComputableUnionAndSingleton W ∧
      ¬ HasComputableUnionAndSingleton friedbergSet ∧
      ¬ ∃ t : ℕ → ℕ, Computable t ∧ ∀ e : ℕ, W e = friedbergSet (t e)) := by
  refine ⟨?_, friedbergMaximalSet_full_properties, ?_⟩
  · intro A hARE hANonComp
    obtain ⟨B₀, B₁, h0, h1, hU, hD, hNot0, hNot1, _, _⟩ :=
      friedberg58_theorem_i_splitting hARE hANonComp
    exact ⟨B₀, B₁, h0, h1, hU, hD, hNot0, hNot1⟩
  · exact ⟨friedberg58_theorem_iii_unique_enum,
           W_hasSelfPadding,
           not_hasSelfPadding_of_injective friedbergSet_injective,
           W_hasComputableUnionAndSingleton,
           friedbergSet_no_computable_union_and_singleton,
           no_computable_translation_W_to_injective friedbergSet_injective⟩

/-! ## Section 3: Kernel-Verified Concrete Finite-Stage Witnesses (`rfl`/`decide`) -/

/-- Executable finite-table `e`-state evaluator for a concrete stage-table `tbl e s x : Bool`. -/
def finEState (tbl : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, x, s => if tbl 0 s x then 1 else 0
  | e + 1, x, s => 2 * finEState tbl e x s + (if tbl (e + 1) s x then 1 else 0)

/-- Executable finite-table `findBetterJ` for marker transitions. -/
def finFindBetterJ (tbl : ℕ → ℕ → ℕ → Bool) (shifts : List (ℕ × ℕ)) (s e : ℕ) : Option ℕ :=
  (List.range (s + 1)).foldr
    (fun j acc =>
      if e < j ∧ finEState tbl e (applyShifts shifts e) s < finEState tbl e (applyShifts shifts j) s
      then some j else acc)
    none

/-- Executable finite-table single-stage marker shift step. -/
def finMaxStep (tbl : ℕ → ℕ → ℕ → Bool) (s : ℕ) (shifts : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let pick := (List.range s).foldr
    (fun e acc => match finFindBetterJ tbl shifts s e with
      | some j => some (e, j - e)
      | none => acc)
    none
  match pick with
  | none => shifts
  | some p => p :: shifts

/-- Concrete finite stage table illustrating two successive `e`-state marker shifts:
- At stage `s = 2`: `2 ∈ W_{0, 2}` (giving position `2` a `0`-state of `1` > `0`), so marker `0`
  jumps from `0` to `2` (enumerating `{0, 1}` into `M`).
- At stage `s = 3`: `4 ∈ W_{0, 3} ∩ W_{1, 3}` (giving position `4`, then at marker index `2`,
  a `1`-state of `3` > `0`), so marker `1` jumps from `3` to `4` (enumerating `3` into `M`). -/
def sampleMaxTable (e s x : ℕ) : Bool :=
  match e with
  | 0 => (s ≥ 2 && x == 2) || (s ≥ 3 && x == 4)
  | 1 => s ≥ 3 && x == 4
  | _ => false

/-- Kernel-verified concrete witness: at stage `s = 2`, marker `0` shifts by `(0, 2)` from
position `0` to `2`, moving markers `[0, 1, 2]` to `[2, 3, 4]`. -/
theorem concrete_maximal_shift_stage2 :
    let sh2 := finMaxStep sampleMaxTable 2 []
    sh2 = [(0, 2)] ∧
    [applyShifts sh2 0, applyShifts sh2 1, applyShifts sh2 2] = [2, 3, 4] := by
  decide

/-- Kernel-verified concrete witness: at stage `s = 3`, marker `1` (at `3`, `1`-state `0`)
improves its `1`-state to `3` by shifting `(1, 1)` to position `4`, yielding markers `[2, 4, 5]`. -/
theorem concrete_maximal_shift_stage3 :
    let sh2 := finMaxStep sampleMaxTable 2 []
    let sh3 := finMaxStep sampleMaxTable 3 sh2
    sh3 = [(1, 1), (0, 2)] ∧
    [applyShifts sh3 0, applyShifts sh3 1, applyShifts sh3 2] = [2, 4, 5] := by
  decide

/-- Executable finite-table follower-displacement step mirroring `displacePass` on an
explicit stage-membership table `tbl e s x : Bool`. -/
def finShouldDisplace (tbl : ℕ → ℕ → ℕ → Bool) (snap : List Entry) (s e g t : ℕ) : Bool :=
  tbl e s g ||
  (List.range e).foldl (fun acc e' =>
    acc || (List.range (t + 1)).foldl (fun a x => a && (tbl e' s x == tbl e s x)) true) false ||
  snap.foldl (fun acc u =>
    acc || (decide (u.1.1 = 2) &&
      (List.range (t + 1)).foldl (fun a x => a && (decide (x < u.1.2) == tbl e s x)) true)) false

/-- Executable finite-table single-stage displacement pass. -/
def finDisplacePass (tbl : ℕ → ℕ → ℕ → Bool) (snap : List Entry) (s nextSeg : ℕ) :
    List Entry × ℕ :=
  snap.foldl (fun acc u =>
    if u.1.1 = 1 ∧ finShouldDisplace tbl snap s u.1.2 u.2.1 u.2.2 = true then
      let m := max acc.2 s
      (acc.1 ++ [mkSegment m], m + 1)
    else
      (acc.1 ++ [u], acc.2)) ([], nextSeg)

/-- Concrete stage table illustrating all three Friedberg Theorem III displacement triggers:
- `e = 0` enumerates `0` at stage `2` (triggering `(D1)` forbidden-element displacement on
  a follower with `g = 0`),
- `e = 1` agrees with `e = 0` on `[0, 1]` at stage `2` (triggering `(D2a)` priority agreement),
- `e = 2` matches an already-created segment `I_2 = {0, 1}` on `[0, 2]` (triggering `(D2b)`). -/
def sampleDispTable (e s x : ℕ) : Bool :=
  match e with
  | 0 => s ≥ 2 && x == 0
  | 1 => s ≥ 2 && x == 0
  | 2 => s ≥ 2 && (x == 0 || x == 1)
  | _ => false

/-- Kernel-verified concrete witness: all three displacement triggers `(D1)`, `(D2a)`, `(D2b)`
fire cleanly and assign strictly increasing fresh segment sizes `3, 4, 5` with `nextSeg = 6`. -/
theorem concrete_follower_displacement_witness :
    let snap : List Entry :=
      [mkAllNat, mkSegment 2, mkFollower 0 0 1, mkFollower 1 1 1, mkFollower 2 2 2]
    finDisplacePass sampleDispTable snap 3 3 =
      ([mkAllNat, mkSegment 2, mkSegment 3, mkSegment 4, mkSegment 5], 6) := by
  decide

/-- Executable finite-table Theorem I splitting step on an explicit enumeration `f` and
stage table `tbl`. -/
def finSplitStep (tbl : ℕ → ℕ → ℕ → Bool) (f : ℕ → ℕ) (s : ℕ) (st : List ℕ × Bool) :
    List ℕ × Bool :=
  let pick := (List.range (s + 1)).foldr
    (fun r acc => if !listMemNat st.1 r && tbl (r / 2) s (f s) then some r else acc)
    none
  match pick with
  | none => (st.1, false)
  | some r => (r :: st.1, decide (r % 2 = 1))

/-- Kernel-verified concrete witness for Theorem I priority splitting: requirement `r = 0`
acts at stage `0` (placing `f 0` into `B₀`), and requirement `r = 1` acts at stage `1`
(placing `f 1` into `B₁`), with neither requirement firing again at stage `2`. -/
theorem concrete_splitting_trace_witness :
    let tbl : ℕ → ℕ → ℕ → Bool := fun e _ x => e == 0 && (x == 10 || x == 20)
    let f : ℕ → ℕ := fun s => 10 * (s + 1)
    let st1 := finSplitStep tbl f 0 ([], false)
    let st2 := finSplitStep tbl f 1 st1
    let st3 := finSplitStep tbl f 2 st2
    st1 = ([0], false) ∧ st2 = ([1, 0], true) ∧ st3 = ([1, 0], false) := by
  decide

end PNP.Friedberg58
