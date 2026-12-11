/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HR23SymFormulaCore
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.ENat.Lattice
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# He–Rossman (2023) Subgroup-Lattice Complexity Game `β_{Q, Ω, d}`, `Lemma 10`, and Repaired `Lemma 11`

This module formalizes Section 3 (`Definition 9`, `Lemma 10`, and `Lemma 11`) of William He and
Benjamin Rossman, *Symmetric Formulas for Products of Permutations* (ITCS 2023, LIPIcs vol. 251,
pp. 68:1–68:23, `https://doi.org/10.4230/LIPIcs.ITCS.2023.68`; full version arXiv:2211.15520,
`https://doi.org/10.48550/arXiv.2211.15520`):

1. **Repaired `Definition 9` (`GoodTuple`, `betaZero`, `beta`, `betaInf`):**
   - Uses the syntactic depth-`0` base condition `H = coordStab Q i` (instead of the published
     semantic `∃ i, Stab_Q(x_i|_Ω) = K`, which fails when `Φ` is a gate of identical/constant
     subformulas or when a non-coordinate Boolean function matches a coordinate stabilizer on `Ω`).
2. **Unconditional `Lemma 10` (`hr23_lemma10_beta_le_leafSize`):**
   - Proves `β_{Q, Ω, d}(Stab_Q(Φ), Stab_Q(⟦Φ⟧|_Ω)) ≤ size(Φ)` for every `TCFormula` of depth `≤ d`,
     arbitrary `Q`-invariant domain `Ω`, and arbitrary duplicate gate children (multiset orbits).
3. **Repaired Integer-`m` `Lemma 11` & Real-`m` Counterexample:**
   - Proves the weighted AM-GM step (`hr23_am_gm_step`) and integer inequality `log_2 m ≤ m - 1`
     (`hr23_logb2_le_sub_one`), establishing both the depth-`d` bound `c^{d(μ^{1/d} - 1)}`
     (`hr23_lemma11_depth_bound`) and unbounded-depth bound `c^{log_2 μ}`
     (`hr23_lemma11_unbounded_bound`) from an integer-`m` `HR23Witness`.
   - Proves `hr23_lemma11_real_m_counterexample`, showing that at `μ = 100, c = 4, m = 3/2` the
     unrepaired real-`m` induction step fails (`8978 < 10000`).
-/

set_option autoImplicit false

namespace PNP.HR23ComplexityGameCore

open PNP.HR23SymFormulaCore

/-! ## Section 1: Subgroup-Lattice Complexity Game `β_{Q, Ω, d}` (`Definition 9`) -/

/-- Normal core of `B` under conjugation by `A`: `{q | ∀ h ∈ A, h⁻¹ * q * h ∈ B}`. -/
def normalCoreIn {G : Type*} [Group G] (A B : Subgroup G) : Subgroup G where
  carrier := {q : G | ∀ h ∈ A, h⁻¹ * q * h ∈ B}
  mul_mem' {x y} hx hy h hh := by
    have : h⁻¹ * (x * y) * h = (h⁻¹ * x * h) * (h⁻¹ * y * h) := by group
    rw [this]; exact B.mul_mem (hx h hh) (hy h hh)
  one_mem' _ _ := by simp
  inv_mem' {x} hx h hh := by
    have : h⁻¹ * x⁻¹ * h = (h⁻¹ * x * h)⁻¹ := by group
    rw [this]; exact B.inv_mem (hx h hh)

/-- Membership in `normalCoreIn A B` is equivalently closed under `h * q * h⁻¹`. -/
theorem mem_normalCoreIn_iff_conj {G : Type*} [Group G] {A B : Subgroup G} {q : G} :
    q ∈ normalCoreIn A B ↔ ∀ h ∈ A, h * q * h⁻¹ ∈ B :=
  ⟨fun hq h hh => by simpa using hq h⁻¹ (A.inv_mem hh),
   fun hq h hh => by simpa using hq h⁻¹ (A.inv_mem hh)⟩

/-- An `(H, K)`-good tuple of subgroups in `Definition 9` of He–Rossman (2023). -/
structure GoodTuple {m : Nat} (Q : Subgroup (Equiv.Perm (Fin m)))
    (Ω : Set (Fin m → Bool)) (hΩ : IsDomainInvariant Q Ω) (H K : Subgroup Q) : Type where
  -- Number of orbit groups `r`.
  r : Nat
  -- Orbit syntactic stabilizers `H_1, ..., H_r ≤ Q`.
  Hs : Fin r → Subgroup Q
  -- Representative subformula syntactic stabilizers `U_1, ..., U_r ≤ Q`.
  Us : Fin r → Subgroup Q
  -- Orbit Hamming-weight semantic stabilizers `L_1, ..., L_r ∈ N_{Q, Ω}`.
  Ls : Fin r → Subgroup Q
  -- Representative subformula semantic stabilizers `V_1, ..., V_r ∈ B_{Q, Ω}`.
  Vs : Fin r → Subgroup Q
  -- Item (a₁): `U_i ≤ V_i` for every `i`.
  hU_le_V : ∀ i, Us i ≤ Vs i
  -- Item (a₂): `H_i ≤ L_i` for every `i`.
  hH_le_L : ∀ i, Hs i ≤ Ls i
  -- `L_i ∈ N_{Q, Ω}` for every `i`.
  hL_mem : ∀ i, Ls i ∈ NatStabs Q Ω hΩ
  -- `V_i ∈ B_{Q, Ω}` for every `i`.
  hV_mem : ∀ i, Vs i ∈ BoolStabs Q Ω hΩ
  -- Item (b): `⋂_i H_i = H`.
  hH_inf : (⨅ i, Hs i) = H
  -- Item (c): `⋂_i L_i ≤ K`.
  hL_inf : (⨅ i, Ls i) ≤ K
  -- Item (d): `⋂_{h ∈ H_i} h⁻¹ U_i h ≤ H_i`.
  hU_core : ∀ i, normalCoreIn (Hs i) (Us i) ≤ Hs i
  -- Item (e): `⋂_{h ∈ H_i} h⁻¹ V_i h ≤ L_i`.
  hV_core : ∀ i, normalCoreIn (Hs i) (Vs i) ≤ Ls i

/-- Repaired depth-`0` base case of `Definition 9` using syntactic coordinate stabilizers
`H = coordStab Q i`. -/
noncomputable def betaZero {m : Nat} (Q : Subgroup (Equiv.Perm (Fin m))) (H : Subgroup Q) : ENat :=
  letI := Classical.propDecidable
  if H = ⊤ then 0 else if ∃ i : Fin m, H = coordStab Q i then 1 else ⊤

/-- Inductive subgroup-lattice complexity game `β_{Q, Ω, d}(H, K)` (`Definition 9`). -/
noncomputable def beta {m : Nat} (Q : Subgroup (Equiv.Perm (Fin m)))
    (Ω : Set (Fin m → Bool)) (hΩ : IsDomainInvariant Q Ω) :
    Nat → Subgroup Q → Subgroup Q → ENat
  | 0, H, _ => betaZero Q H
  | d + 1, H, K =>
    ⨅ (t : GoodTuple Q Ω hΩ H K),
      Finset.univ.sup fun i : Fin t.r =>
        ((t.Us i).relIndex (t.Hs i) : ENat) * beta Q Ω hΩ d (t.Us i) (t.Vs i)

/-- Unbounded-depth subgroup-lattice complexity `β_{Q, Ω}(H, K) = inf_d β_{Q, Ω, d}(H, K)`. -/
noncomputable def betaInf {m : Nat} (Q : Subgroup (Equiv.Perm (Fin m)))
    (Ω : Set (Fin m → Bool)) (hΩ : IsDomainInvariant Q Ω) (H K : Subgroup Q) : ENat :=
  ⨅ d : Nat, beta Q Ω hΩ d H K

/-- Trivial 1-element `(H, K)`-good tuple witnessing monotonicity of `beta` in `d`. -/
def trivialGoodTuple {m : Nat} (Q : Subgroup (Equiv.Perm (Fin m)))
    (Ω : Set (Fin m → Bool)) (hΩ : IsDomainInvariant Q Ω)
    {H K : Subgroup Q} (hHK : H ≤ K) (hK : K ∈ BoolStabs Q Ω hΩ) :
    GoodTuple Q Ω hΩ H K where
  r := 1
  Hs _ := H
  Us _ := H
  Ls _ := K
  Vs _ := K
  hU_le_V _ := hHK
  hH_le_L _ := hHK
  hL_mem _ := boolStabs_subset_natStabs Q Ω hΩ hK
  hV_mem _ := hK
  hH_inf := by simp
  hL_inf := by simp
  hU_core _ _ hq := by simpa using hq 1 H.one_mem
  hV_core _ _ hq := by simpa using hq 1 H.one_mem

/-- Monotonicity of `beta` in depth: `β_{Q, Ω, d+1}(H, K) ≤ β_{Q, Ω, d}(H, K)`. -/
theorem beta_step_le {m : Nat} (Q : Subgroup (Equiv.Perm (Fin m)))
    (Ω : Set (Fin m → Bool)) (hΩ : IsDomainInvariant Q Ω)
    (d : Nat) {H K : Subgroup Q} (hHK : H ≤ K) (hK : K ∈ BoolStabs Q Ω hΩ) :
    beta Q Ω hΩ (d + 1) H K ≤ beta Q Ω hΩ d H K := by
  have hle := iInf_le (fun t : GoodTuple Q Ω hΩ H K =>
    Finset.univ.sup fun i : Fin t.r =>
      ((t.Us i).relIndex (t.Hs i) : ENat) * beta Q Ω hΩ d (t.Us i) (t.Vs i))
    (trivialGoodTuple Q Ω hΩ hHK hK)
  refine le_trans hle (Finset.sup_le fun _ _ => ?_)
  simp [trivialGoodTuple, Subgroup.relIndex_self]

/-- Antitonicity of `beta` in depth: `d₁ ≤ d₂ → β_{Q, Ω, d₂}(H, K) ≤ β_{Q, Ω, d₁}(H, K)`. -/
theorem beta_antitone {m : Nat} (Q : Subgroup (Equiv.Perm (Fin m)))
    (Ω : Set (Fin m → Bool)) (hΩ : IsDomainInvariant Q Ω)
    {d₁ d₂ : Nat} (hd : d₁ ≤ d₂) {H K : Subgroup Q} (hHK : H ≤ K) (hK : K ∈ BoolStabs Q Ω hΩ) :
    beta Q Ω hΩ d₂ H K ≤ beta Q Ω hΩ d₁ H K := by
  induction hd with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (beta_step_le Q Ω hΩ _ hHK hK) ih

/-! ## Section 2: Unconditional `Lemma 10` (`β_{Q, Ω, d} ≤ size`) -/

private theorem relIndex_le_orbit_card {m : Nat} (Q : Subgroup (Equiv.Perm (Fin m)))
    (Hi : Subgroup Q) (O : Finset (TCFormula m))
    (hO_act : ∀ h ∈ Hi, ∀ Ψ ∈ O, h.1 • Ψ ∈ O)
    (Ψ₀ : TCFormula m) (hΨ₀ : Ψ₀ ∈ O) :
    (formulaStab Q Ψ₀).relIndex Hi ≤ O.card := by
  let Usub : Subgroup Hi := (formulaStab Q Ψ₀).subgroupOf Hi
  let f : Hi ⧸ Usub → O := fun q =>
    Quotient.liftOn' q (fun h : Hi => (⟨h.1.1 • Ψ₀, hO_act h.1 h.2 Ψ₀ hΨ₀⟩ : O))
      (fun a b hab => by
      apply Subtype.ext
      rw [QuotientGroup.leftRel_apply] at hab
      have hmem : (a.1⁻¹ * b.1).1 • Ψ₀ = Ψ₀ := hab
      calc a.1.1 • Ψ₀ = a.1.1 • ((a.1⁻¹ * b.1).1 • Ψ₀) := by rw [hmem]
        _ = (a.1 * (a.1⁻¹ * b.1)).1 • Ψ₀ := by rw [← mul_smul]; rfl
        _ = b.1.1 • Ψ₀ := by simp)
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn' with
    | _ a =>
      induction q₂ using Quotient.inductionOn' with
      | _ b =>
        apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply]
        change (a.1⁻¹ * b.1).1 • Ψ₀ = Ψ₀
        have heq : a.1.1 • Ψ₀ = b.1.1 • Ψ₀ := congrArg Subtype.val hq
        calc (a.1⁻¹ * b.1).1 • Ψ₀ = a.1.1⁻¹ • (b.1.1 • Ψ₀) := by rw [← mul_smul]; rfl
          _ = a.1.1⁻¹ • (a.1.1 • Ψ₀) := by rw [← heq]
          _ = (a.1.1⁻¹ * a.1.1) • Ψ₀ := by rw [← mul_smul]
          _ = Ψ₀ := by rw [inv_mul_cancel, one_smul]
  have hcard : Nat.card (Hi ⧸ Usub) ≤ Nat.card O := Nat.card_le_card_of_injective f hf_inj
  simpa [Subgroup.relIndex, Subgroup.index, Usub, Nat.card_eq_fintype_card, Fintype.card_coe]
    using hcard

/-- **He–Rossman (2023) Lemma 10 (`hr23_lemma10_beta_le_leafSize`):**
For every `TCFormula` `Φ` of depth `≤ d`, its leaf size is lower-bounded by
`β_{Q, Ω, d}(Stab_Q(Φ), Stab_Q(⟦Φ⟧|_Ω))`, unconditionally even for duplicate gate children and
arbitrary `Q`-invariant domains `Ω`. -/
theorem hr23_lemma10_beta_le_leafSize {m : Nat} (Q : Subgroup (Equiv.Perm (Fin m)))
    (Ω : Set (Fin m → Bool)) (hΩ : IsDomainInvariant Q Ω) (d : Nat) :
    ∀ Φ : TCFormula m, Φ.depth ≤ d →
      beta Q Ω hΩ d (formulaStab Q Φ) (funcStab Q Ω hΩ Φ.evalTC) ≤ (Φ.leafSize : ENat) := by
  classical
  induction d with
  | zero =>
    intro Φ hdep
    rcases SymFormula.cases Φ with ⟨b, rfl⟩ | ⟨i, pol, rfl⟩ | ⟨op, I, rfl⟩
    · have htop : formulaStab Q (SymFormula.const b : TCFormula m) = ⊤ := by
        ext q; simp [formulaStab]
      simp [beta, betaZero, htop]
    · have hcoord : formulaStab Q (SymFormula.lit i pol : TCFormula m) = coordStab Q i := by
        ext q
        change q.1 • (SymFormula.lit i pol : TCFormula m) = SymFormula.lit i pol ↔ q.1 i = i
        rw [SymFormula.smul_lit]
        exact ⟨fun h => (SymFormula.lit_inj h).1, fun h => by rw [h]⟩
      simp only [beta, betaZero, hcoord, SymFormula.leafSize_lit]
      split_ifs with h1 h2
      · exact zero_le
      · exact le_rfl
      · exact absurd ⟨i, rfl⟩ h2
    · exfalso
      have h1 : 1 ≤ (SymFormula.gate op I).depth := by
        induction I using Quot.inductionOn with
        | _ l =>
          change 1 ≤ (RawSymFormula.gate op (l.map SymFormula.rep)).depth
          simp only [RawSymFormula.depth]; omega
      omega
  | succ d ih =>
    intro Φ hdep
    rcases SymFormula.cases Φ with ⟨b, rfl⟩ | ⟨i, pol, rfl⟩ | ⟨op, I, rfl⟩
    · exact le_trans (beta_step_le Q Ω hΩ d
        (formulaStab_le_funcStab Q Ω hΩ _) ⟨_, rfl⟩) (ih _ (by simp))
    · exact le_trans (beta_step_le Q Ω hΩ d
        (formulaStab_le_funcStab Q Ω hΩ _) ⟨_, rfl⟩) (ih _ (by simp))
    · cases op
      change (SymFormula.gate () I).depth ≤ d + 1 at hdep
      let H := formulaStab Q (TCFormula.maj I)
      let K := funcStab Q Ω hΩ (TCFormula.maj I).evalTC
      have hH_mem : ∀ q : Q, q ∈ H ↔ I.map (q.1 • ·) = I := by
        intro q
        change q.1 • TCFormula.maj I = TCFormula.maj I ↔ I.map (q.1 • ·) = I
        rw [SymFormula.smul_gate]
        exact ⟨TCFormula.maj_inj, fun h => by rw [h]⟩
      let orbOf : TCFormula m → Finset (TCFormula m) := fun Ψ =>
        Finset.univ.image fun h : H => h.1.1 • Ψ
      let allOrbs : Finset (Finset (TCFormula m)) := I.toFinset.image orbOf
      let orbList : List (Finset (TCFormula m)) := allOrbs.toList
      let r : Nat := orbList.length
      let O : Fin r → Finset (TCFormula m) := fun idx => orbList[idx]
      have hO_mem_all : ∀ idx : Fin r, O idx ∈ allOrbs := fun idx =>
        Finset.mem_toList.mp (List.getElem_mem idx.2)
      have hO_sub : ∀ idx : Fin r, ∀ Ψ ∈ O idx, Ψ ∈ I := by
        intro idx Ψ hΨ
        rcases Finset.mem_image.mp (hO_mem_all idx) with ⟨Ψ₀, hΨ₀, hOeq⟩
        rw [← hOeq] at hΨ
        rcases Finset.mem_image.mp hΨ with ⟨h, _, rfl⟩
        rw [← (hH_mem h.1).mp h.2]
        exact Multiset.mem_map_of_mem _ (Multiset.mem_toFinset.mp hΨ₀)
      have hO_nonempty : ∀ idx : Fin r, (O idx).Nonempty := by
        intro idx
        rcases Finset.mem_image.mp (hO_mem_all idx) with ⟨Ψ₀, _, hOeq⟩
        refine ⟨Ψ₀, ?_⟩; rw [← hOeq]
        exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, one_smul _ _⟩
      have hO_H_trans : ∀ idx : Fin r, ∀ Ψ₁ ∈ O idx, ∀ Ψ₂ ∈ O idx,
          ∃ h : H, h.1.1 • Ψ₁ = Ψ₂ := by
        intro idx Ψ₁ h₁ Ψ₂ h₂
        rcases Finset.mem_image.mp (hO_mem_all idx) with ⟨Ψ₀, _, hOeq⟩
        rw [← hOeq] at h₁ h₂
        rcases Finset.mem_image.mp h₁ with ⟨g₁, _, rfl⟩
        rcases Finset.mem_image.mp h₂ with ⟨g₂, _, rfl⟩
        refine ⟨g₂ * g₁⁻¹, ?_⟩
        change (g₂.1.1 * g₁.1.1⁻¹) • (g₁.1.1 • Ψ₀) = g₂.1.1 • Ψ₀
        rw [← mul_smul, mul_assoc, inv_mul_cancel, mul_one]
      have hO_H_inv : ∀ idx : Fin r, ∀ h : H, ∀ Ψ ∈ O idx, h.1.1 • Ψ ∈ O idx := by
        intro idx h Ψ hΨ
        rcases Finset.mem_image.mp (hO_mem_all idx) with ⟨Ψ₀, _, hOeq⟩
        rw [← hOeq] at hΨ ⊢
        rcases Finset.mem_image.mp hΨ with ⟨h₁, _, rfl⟩
        exact Finset.mem_image.mpr ⟨h * h₁, Finset.mem_univ _, mul_smul _ _ _⟩
      have hO_disj : Pairwise fun i j : Fin r => Disjoint (O i) (O j) := by
        intro i j hij
        rw [Finset.disjoint_left]
        intro Ψ hΨi hΨj
        have hEq : O i = O j := by
          ext χ
          exact ⟨fun hχ => by
              obtain ⟨h, rfl⟩ := hO_H_trans i Ψ hΨi χ hχ; exact hO_H_inv j h Ψ hΨj,
            fun hχ => by
              obtain ⟨h, rfl⟩ := hO_H_trans j Ψ hΨj χ hχ; exact hO_H_inv i h Ψ hΨi⟩
        exact hij (Fin.ext ((List.Nodup.getElem_inj_iff (Finset.nodup_toList allOrbs)).mp hEq))
      have hO_cover : ∀ Ψ ∈ I, ∃ idx : Fin r, Ψ ∈ O idx := by
        intro Ψ hΨ
        have hlist_mem : orbOf Ψ ∈ orbList :=
          Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨Ψ, Multiset.mem_toFinset.mpr hΨ, rfl⟩)
        rw [List.mem_iff_getElem] at hlist_mem
        rcases hlist_mem with ⟨k, hk, heq⟩
        refine ⟨⟨k, hk⟩, ?_⟩
        change Ψ ∈ orbList[k]; rw [heq]
        exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, one_smul _ _⟩
      let Isub : Fin r → Multiset (TCFormula m) := fun idx => I.filter (· ∈ O idx)
      have hI_sum : (∑ idx : Fin r, Isub idx) = I := by
        ext Ψ
        rw [Multiset.count_sum']
        by_cases hΨ : Ψ ∈ I
        · obtain ⟨idx₀, hidx₀⟩ := hO_cover Ψ hΨ
          rw [Finset.sum_eq_single idx₀]
          · simp [Isub, hidx₀]
          · intro j _ hne
            have hnot : Ψ ∉ O j := Finset.disjoint_left.mp (hO_disj hne.symm) hidx₀
            simp [Isub, hnot]
          · intro h; exact absurd (Finset.mem_univ idx₀) h
        · have hc0 : Multiset.count Ψ I = 0 := Multiset.count_eq_zero.mpr hΨ
          rw [hc0]; exact Finset.sum_eq_zero fun j _ => by simp [Isub, Multiset.count_filter, hc0]
      let rep : Fin r → TCFormula m := fun idx => (hO_nonempty idx).choose
      have hrep_mem : ∀ idx, rep idx ∈ O idx := fun idx => (hO_nonempty idx).choose_spec
      let Hs : Fin r → Subgroup Q := fun idx => formulaStab Q (TCFormula.maj (Isub idx))
      let Us : Fin r → Subgroup Q := fun idx => formulaStab Q (rep idx)
      let fOrb : Fin r → (Fin m → Bool) → Nat := fun idx x =>
        ((Isub idx).filter (fun Ψ => Ψ.evalTC x = true)).card
      let Ls : Fin r → Subgroup Q := fun idx => funcStab Q Ω hΩ (fOrb idx)
      let Vs : Fin r → Subgroup Q := fun idx => funcStab Q Ω hΩ (rep idx).evalTC
      have hHs_mem : ∀ idx (q : Q), q ∈ Hs idx ↔ (Isub idx).map (q.1 • ·) = Isub idx := fun idx q => by
        change q.1 • TCFormula.maj (Isub idx) = TCFormula.maj (Isub idx) ↔ _
        rw [SymFormula.smul_gate]
        exact ⟨TCFormula.maj_inj, fun h => by rw [h]⟩
      have hHs_O : ∀ idx (q : Q), q ∈ Hs idx → ∀ Ψ ∈ O idx, q.1 • Ψ ∈ O idx := by
        intro idx q hq Ψ hΨ
        have hmem_q : q.1 • Ψ ∈ Isub idx := by
          rw [← (hHs_mem idx q).mp hq]
          exact Multiset.mem_map_of_mem _ (Multiset.mem_filter.mpr ⟨hO_sub idx Ψ hΨ, hΨ⟩)
        exact (Multiset.mem_filter.mp hmem_q).2
      have hH_le_Hs : ∀ idx, H ≤ Hs idx := by
        intro idx h hh
        rw [hHs_mem]
        have hIeq : I.map (h.1 • ·) = I := (hH_mem h).mp hh
        ext Ψ
        rw [Multiset.count_filter]
        have hcnt_map : ∀ (M : Multiset (TCFormula m)) (π : Equiv.Perm (Fin m)) (x : TCFormula m),
            Multiset.count x (M.map (π • ·)) = Multiset.count (π⁻¹ • x) M := by
          intro M π x
          rw [Multiset.count_map]
          have hpred : (fun a => x = π • a) = (fun a => π⁻¹ • x = a) := by
            funext a; apply propext
            exact ⟨fun h => by rw [h, ← mul_smul, inv_mul_cancel, one_smul],
              fun h => by rw [← h, ← mul_smul, mul_inv_cancel, one_smul]⟩
          simp [Multiset.count_eq_card_filter_eq, hpred, eq_comm]
        rw [hcnt_map, Multiset.count_filter]
        have hiff : h.1⁻¹ • Ψ ∈ O idx ↔ Ψ ∈ O idx :=
          ⟨fun hm => by simpa [← mul_smul] using hO_H_inv idx ⟨h, hh⟩ (h.1⁻¹ • Ψ) hm,
           fun hm => hO_H_inv idx ⟨h⁻¹, H.inv_mem hh⟩ Ψ hm⟩
        have hcntI : Multiset.count (h.1⁻¹ • Ψ) I = Multiset.count Ψ I := by
          rw [← hcnt_map, hIeq]
        simp [hiff, hcntI]
      have hHs_le_Ls : ∀ idx, Hs idx ≤ Ls idx := by
        intro idx q hq x _
        have hinv : (Isub idx).map (q.1 • ·) = Isub idx := (hHs_mem idx q).mp hq
        change ((Isub idx).filter (fun Ψ => Ψ.evalTC (permActInput q.1 x) = true)).card =
          ((Isub idx).filter (fun Ψ => Ψ.evalTC x = true)).card
        conv_lhs => rw [← hinv]
        rw [Multiset.filter_map, Multiset.card_map]
        congr 2; funext Ψ
        exact congrArg (· = true) (SymFormula.evalWith_smul tcGateEval tcGateEval_perm q.1 Ψ x)
      have hH_inf : (⨅ idx, Hs idx) = H := by
        apply le_antisymm
        · intro q hq
          rw [Subgroup.mem_iInf] at hq
          rw [hH_mem, ← hI_sum]
          have hmap_sum : ∀ (S : Finset (Fin r)),
              (∑ idx ∈ S, Isub idx).map (q.1 • ·) = ∑ idx ∈ S, (Isub idx).map (q.1 • ·) := by
            intro S; induction S using Finset.induction with
            | empty => simp
            | insert a s ha ihs => rw [Finset.sum_insert ha, Multiset.map_add, ihs, Finset.sum_insert ha]
          rw [hmap_sum]
          exact Finset.sum_congr rfl fun idx _ => (hHs_mem idx q).mp (hq idx)
        · exact le_iInf hH_le_Hs
      have hL_inf : (⨅ idx, Ls idx) ≤ K := by
        intro q hq x hx
        rw [Subgroup.mem_iInf] at hq
        rw [TCFormula.eval_maj, TCFormula.eval_maj]
        have hsum_card : ∀ y : Fin m → Bool,
            (I.filter (fun Ψ => Ψ.evalTC y = true)).card = ∑ idx : Fin r, fOrb idx y := by
          intro y; conv_lhs => rw [← hI_sum]
          have hfilt_sum : ∀ (S : Finset (Fin r)),
              ((∑ idx ∈ S, Isub idx).filter (fun Ψ => Ψ.evalTC y = true)).card =
                ∑ idx ∈ S, fOrb idx y := by
            intro S; induction S using Finset.induction with
            | empty => simp
            | insert a s ha ihs =>
              rw [Finset.sum_insert ha, Multiset.filter_add, Multiset.card_add, ihs,
                Finset.sum_insert ha]
          exact hfilt_sum Finset.univ
        rw [hsum_card, hsum_card]
        congr 3; exact Finset.sum_congr rfl fun idx _ => hq idx x hx
      have hU_core : ∀ idx, normalCoreIn (Hs idx) (Us idx) ≤ Hs idx := by
        intro idx q hq
        rw [hHs_mem]
        have hfix : ∀ Ψ ∈ Isub idx, q.1 • Ψ = Ψ := by
          intro Ψ hΨ
          obtain ⟨h, hh⟩ := hO_H_trans idx (rep idx) (hrep_mem idx) Ψ (Multiset.mem_filter.mp hΨ).2
          have hact : (h.1.1⁻¹ * q.1 * h.1.1) • rep idx = rep idx := hq h.1 (hH_le_Hs idx h.2)
          calc q.1 • Ψ = q.1 • (h.1.1 • rep idx) := by rw [hh]
            _ = (h.1.1 * (h.1.1⁻¹ * q.1 * h.1.1)) • rep idx := by rw [← mul_smul]; congr 1; group
            _ = h.1.1 • ((h.1.1⁻¹ * q.1 * h.1.1) • rep idx) := by rw [mul_smul]
            _ = Ψ := by rw [hact, hh]
        conv_rhs => rw [← Multiset.map_id (Isub idx)]
        exact Multiset.map_congr rfl hfix
      have hV_core : ∀ idx, normalCoreIn (Hs idx) (Vs idx) ≤ Ls idx := by
        intro idx q hq x hx
        change ((Isub idx).filter (fun Ψ => Ψ.evalTC (permActInput q.1 x) = true)).card =
          ((Isub idx).filter (fun Ψ => Ψ.evalTC x = true)).card
        have heval_eq : ∀ Ψ ∈ Isub idx, Ψ.evalTC (permActInput q.1 x) = Ψ.evalTC x := by
          intro Ψ hΨ
          obtain ⟨h, hh⟩ := hO_H_trans idx (rep idx) (hrep_mem idx) Ψ (Multiset.mem_filter.mp hΨ).2
          have hact := hq h.1 (hH_le_Hs idx h.2) (permActInput h.1.1⁻¹ x) (hΩ h.1⁻¹ x hx)
          rw [← hh, TCFormula.eval_smul_eq, TCFormula.eval_smul_eq]
          have hmul : permActInput h.1.1⁻¹ (permActInput q.1 x) =
              permActInput (h.1⁻¹ * q * h.1).1 (permActInput h.1.1⁻¹ x) := by
            simp only [← permActInput_mul]; congr 1
            simp only [Subgroup.coe_mul, InvMemClass.coe_inv]; group
          rw [hmul, hact]
        congr 1; exact Multiset.filter_congr fun Ψ hΨ => by rw [heval_eq Ψ hΨ]
      let t : GoodTuple Q Ω hΩ H K :=
        { r := r, Hs := Hs, Us := Us, Ls := Ls, Vs := Vs,
          hU_le_V := fun idx => formulaStab_le_funcStab Q Ω hΩ (rep idx),
          hH_le_L := hHs_le_Ls,
          hL_mem := fun idx => ⟨fOrb idx, rfl⟩,
          hV_mem := fun idx => ⟨(rep idx).evalTC, rfl⟩,
          hH_inf := hH_inf, hL_inf := hL_inf, hU_core := hU_core, hV_core := hV_core }
      refine le_trans (iInf_le _ t) (Finset.sup_le fun idx _ => ?_)
      have hrep_in_I : rep idx ∈ I := hO_sub idx (rep idx) (hrep_mem idx)
      have hdep_rep : (rep idx).depth ≤ d := by
        have := SymFormula.depth_lt_depth_gate () hrep_in_I; omega
      have hih_rep := ih (rep idx) hdep_rep
      have horb_le : (Us idx).relIndex (Hs idx) ≤ (O idx).card :=
        relIndex_le_orbit_card Q (Hs idx) (O idx) (hHs_O idx) (rep idx) (hrep_mem idx)
      have hleaf_le : (O idx).card * (rep idx).leafSize ≤ (TCFormula.maj I).leafSize := by
        rw [SymFormula.leafSize_gate]
        have hsub_le : (O idx).val ≤ I := by
          rw [Multiset.le_iff_count]
          intro Ψ
          by_cases hΨ : Ψ ∈ O idx
          · have h1 := Multiset.count_eq_one_of_mem (O idx).nodup hΨ
            have h2 := Multiset.one_le_count_iff_mem.mpr (hO_sub idx Ψ hΨ)
            omega
          · simp [Multiset.count_eq_zero.mpr hΨ]
        have hsum_le : ((O idx).val.map SymFormula.leafSize).sum ≤
            (I.map SymFormula.leafSize).sum := by
          rcases Multiset.le_iff_exists_add.mp (Multiset.map_le_map hsub_le) with ⟨s, hs⟩
          rw [hs, Multiset.sum_add]; exact Nat.le_add_right _ _
        refine le_trans ?_ hsum_le
        have hconst : (O idx).val.map SymFormula.leafSize =
            Multiset.replicate (O idx).card (rep idx).leafSize := by
          calc (O idx).val.map SymFormula.leafSize
              = (O idx).val.map (fun _ => (rep idx).leafSize) :=
                Multiset.map_congr rfl fun Ψ hΨ => by
                  obtain ⟨h, rfl⟩ := hO_H_trans idx (rep idx) (hrep_mem idx) Ψ hΨ
                  exact SymFormula.leafSize_relab _ _
            _ = Multiset.replicate (O idx).val.card (rep idx).leafSize := Multiset.map_const' _ _
            _ = Multiset.replicate (O idx).card (rep idx).leafSize := rfl
        rw [hconst, Multiset.sum_replicate, smul_eq_mul]
      calc ((Us idx).relIndex (Hs idx) : ENat) * beta Q Ω hΩ d (Us idx) (Vs idx)
          ≤ ((Us idx).relIndex (Hs idx) : ENat) * ((rep idx).leafSize : ENat) :=
            mul_le_mul' le_rfl hih_rep
        _ ≤ ((O idx).card : ENat) * ((rep idx).leafSize : ENat) :=
            mul_le_mul' (Nat.cast_le.mpr horb_le) le_rfl
        _ = (((O idx).card * (rep idx).leafSize : Nat) : ENat) := by rw [Nat.cast_mul]
        _ ≤ ((TCFormula.maj I).leafSize : ENat) := Nat.cast_le.mpr hleaf_le

/-- Unbounded-depth consequence of `Lemma 10`: `β_{Q, Ω}(Stab_Q(Φ), Stab_Q(⟦Φ⟧|_Ω)) ≤ size(Φ)`. -/
theorem hr23_lemma10_betaInf_le_leafSize {m : Nat} (Q : Subgroup (Equiv.Perm (Fin m)))
    (Ω : Set (Fin m → Bool)) (hΩ : IsDomainInvariant Q Ω) (Φ : TCFormula m) :
    betaInf Q Ω hΩ (formulaStab Q Φ) (funcStab Q Ω hΩ Φ.evalTC) ≤ (Φ.leafSize : ENat) :=
  le_trans (iInf_le _ Φ.depth) (hr23_lemma10_beta_le_leafSize Q Ω hΩ Φ.depth Φ le_rfl)

/-! ## Section 3: Analytic Inequalities & Repaired Integer-`m` `Lemma 11` -/

/-- Weighted AM-GM induction step for depth-`d` bounds:
`(d + 1)(μ^{1/(d+1)} - 1) ≤ (m - 1) + d ((μ/m)^{1/d} - 1)` for all `d ≥ 1`, `m ≥ 1`, `μ ≥ 1`. -/
theorem hr23_am_gm_step {d : Nat} (hd : 1 ≤ d) {m μ : ℝ} (hm : 1 ≤ m) (hμ : 1 ≤ μ) :
    ((d + 1 : Nat) : ℝ) * (μ ^ (1 / ((d + 1 : Nat) : ℝ)) - 1) ≤
      (m - 1) + (d : ℝ) * ((μ / m) ^ (1 / (d : ℝ)) - 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < m := by linarith
  have hμ_pos : (0 : ℝ) < μ := by linarith
  have hdiv_pos : (0 : ℝ) < μ / m := div_pos hμ_pos hm_pos
  have hw1 : (0 : ℝ) ≤ 1 / (d + 1 : ℝ) := by positivity
  have hw2 : (0 : ℝ) ≤ (d : ℝ) / (d + 1 : ℝ) := by positivity
  have hwsum : 1 / (d + 1 : ℝ) + (d : ℝ) / (d + 1 : ℝ) = 1 := by field_simp; ring
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (le_of_lt hm_pos) (Real.rpow_nonneg (le_of_lt hdiv_pos) (1 / (d : ℝ))) hwsum
  have hlhs : m ^ (1 / (d + 1 : ℝ)) * ((μ / m) ^ (1 / (d : ℝ))) ^ ((d : ℝ) / (d + 1 : ℝ)) =
      μ ^ (1 / (d + 1 : ℝ)) := by
    rw [← Real.rpow_mul (le_of_lt hdiv_pos)]
    have hexp : 1 / (d : ℝ) * ((d : ℝ) / (d + 1 : ℝ)) = 1 / (d + 1 : ℝ) := by field_simp
    rw [hexp, ← Real.mul_rpow (le_of_lt hm_pos) (le_of_lt hdiv_pos)]
    rw [show m * (μ / m) = μ by field_simp]
  rw [hlhs] at hamgm
  have hmul_d1 : (d + 1 : ℝ) * μ ^ (1 / (d + 1 : ℝ)) ≤
      m + (d : ℝ) * (μ / m) ^ (1 / (d : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hamgm (le_of_lt hd1_pos)
    have hrhs : (d + 1 : ℝ) * (1 / (d + 1 : ℝ) * m + (d : ℝ) / (d + 1 : ℝ) *
        (μ / m) ^ (1 / (d : ℝ))) = m + (d : ℝ) * (μ / m) ^ (1 / (d : ℝ)) := by field_simp
    linarith
  push_cast; linarith

/-- Elementary integer bound `m ≤ 2 ^ (m - 1)` for every positive integer `m ≥ 1`. -/
theorem hr23_int_pow2_ge {m : Nat} (hm : 1 ≤ m) : m ≤ 2 ^ (m - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

/-- Logarithmic consequence for integer `m ≥ 1`: `log_2 m ≤ m - 1`. -/
theorem hr23_logb2_le_sub_one {m : Nat} (hm : 1 ≤ m) :
    Real.logb 2 (m : ℝ) ≤ ((m - 1 : Nat) : ℝ) := by
  have hpow : (m : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by exact_mod_cast hr23_int_pow2_ge hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  calc Real.logb 2 (m : ℝ)
      ≤ Real.logb 2 ((2 : ℝ) ^ (m - 1)) := Real.logb_le_logb_of_le (by norm_num) hm_pos hpow
    _ = ((m - 1 : Nat) : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- Repaired integer-`m` lower-bound witness structure for `Lemma 11` of He–Rossman (2023). -/
structure HR23Witness {m : Nat} (Q : Subgroup (Equiv.Perm (Fin m)))
    (Ω : Set (Fin m → Bool)) (hΩ : IsDomainInvariant Q Ω) (c : Nat) : Type where
  -- Subgroup-pair complexity measure `μ(H, L) ∈ ℕ`.
  mu : Subgroup Q → Subgroup Q → Nat
  -- Item (i): intersection stability when `μ(H, K) ≥ 1`.
  item_i : ∀ {H K : Subgroup Q}, H ≤ K → K ∈ BoolStabs Q Ω hΩ → 1 ≤ mu H K →
    ∀ (t : GoodTuple Q Ω hΩ H K), ∃ i : Fin t.r, mu H K ≤ mu (t.Hs i) (t.Ls i)
  -- Repaired Item (ii): integer-`m` index-vs-witness drop (`1 ≤ k`, `c^{k-1} ≤ [H : H ∩ U]`).
  item_ii : ∀ {H L U V : Subgroup Q}, H ≤ L → L ∈ NatStabs Q Ω hΩ →
    U ≤ V → V ∈ BoolStabs Q Ω hΩ →
    normalCoreIn H U ≤ H → normalCoreIn H V ≤ L →
    ∃ k : Nat, 1 ≤ k ∧ c ^ (k - 1) ≤ U.relIndex H ∧ mu H L ≤ k * mu U V
  -- Item (iii): coordinate stabilizers have `μ ≤ 1`.
  item_iii : ∀ (i : Fin m) (K : Subgroup Q), coordStab Q i ≤ K → K ∈ BoolStabs Q Ω hΩ →
    mu (coordStab Q i) K ≤ 1
  -- Item (iv): top group has `μ(⊤, ⊤) = 0`.
  item_iv : mu ⊤ ⊤ = 0

/-- Helper lifting `ENat` comparison to `ℝ`: every finite `s ≥ e` obeys `r ≤ s`. -/
def realLeENat (r : ℝ) (e : ENat) : Prop :=
  ∀ s : Nat, e ≤ (s : ENat) → r ≤ (s : ℝ)

private theorem realLeENat_top (r : ℝ) : realLeENat r ⊤ := fun s hs =>
  absurd (top_le_iff.mp hs) (WithTop.coe_ne_top (a := s))

private theorem realLeENat_mono {r₁ r₂ : ℝ} {e₁ e₂ : ENat}
    (hr : r₁ ≤ r₂) (he : e₁ ≤ e₂) (h : realLeENat r₂ e₁) : realLeENat r₁ e₂ :=
  fun s hs => le_trans hr (h s (le_trans he hs))

private theorem realLeENat_mul_nat {r : ℝ} {a : Nat} {e : ENat} (ha : 1 ≤ a)
    (h : realLeENat r e) : realLeENat ((a : ℝ) * r) ((a : ENat) * e) := by
  intro s hs
  cases e with
  | top =>
    have ha0 : (a : ENat) ≠ 0 := by
      intro h0; exact absurd (Nat.cast_eq_zero.mp h0) (by omega)
    rw [ENat.mul_top ha0] at hs
    exact absurd (top_le_iff.mp hs) (WithTop.coe_ne_top (a := s))
  | coe n =>
    have hs' : ((a * n : Nat) : ENat) ≤ (s : ENat) := by
      rw [Nat.cast_mul]; exact hs
    have hmul : a * n ≤ s := Nat.cast_le.mp hs'
    calc (a : ℝ) * r
        ≤ (a : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left (h n le_rfl) (Nat.cast_nonneg a)
      _ = ((a * n : Nat) : ℝ) := by rw [Nat.cast_mul]
      _ ≤ (s : ℝ) := Nat.cast_le.mpr hmul

private theorem realLeENat_iInf {ι : Sort*} {r : ℝ} {f : ι → ENat}
    (h : ∀ i, realLeENat r (f i)) : realLeENat r (⨅ i, f i) := by
  intro s hs
  by_contra hlt
  push Not at hlt
  have hgt : ∀ i, (s : ENat) < f i := fun i => by
    by_contra hle; push Not at hle; linarith [h i s hle]
  have hs1 : (s + 1 : ENat) ≤ ⨅ i, f i := le_iInf fun i => Order.add_one_le_of_lt (hgt i)
  have hbad : s + 1 ≤ s :=
    Nat.cast_le.mp (by simpa [Nat.cast_add, Nat.cast_one] using le_trans hs1 hs)
  omega

/-- **Repaired He–Rossman (2023) Lemma 11 (Depth-`d` Bound, `hr23_lemma11_depth_bound`):**
For `c ≥ 2`, any witness `W : HR23Witness Q Ω hΩ c`, any `H ≤ K ≤ Q` with `K ∈ B_{Q, Ω}` and
`1 ≤ W.mu H K`, and any depth `d ≥ 1`, every finite upper bound `s ≥ β_{Q, Ω, d}(H, K)` obeys
`c ^ (d * (μ(H, K)^{1/d} - 1)) ≤ s`. -/
theorem hr23_lemma11_depth_bound {m c : Nat} (hc : 2 ≤ c)
    {Q : Subgroup (Equiv.Perm (Fin m))} {Ω : Set (Fin m → Bool)} {hΩ : IsDomainInvariant Q Ω}
    (W : HR23Witness Q Ω hΩ c) :
    ∀ (d : Nat), 1 ≤ d →
      ∀ {H K : Subgroup Q}, H ≤ K → K ∈ BoolStabs Q Ω hΩ → 1 ≤ W.mu H K →
        realLeENat ((c : ℝ) ^ ((d : ℝ) * ((W.mu H K : ℝ) ^ (1 / (d : ℝ)) - 1)))
          (beta Q Ω hΩ d H K) := by
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show 1 ≤ c by omega)
  have hc0 : (0 : ℝ) < (c : ℝ) := by linarith
  intro d hd
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  clear hd
  induction d' with
  | zero =>
    intro H K hHK hK hmu
    simp only [Nat.zero_add, Nat.cast_one, div_one, one_mul, Real.rpow_one]
    change realLeENat _ (⨅ t : GoodTuple Q Ω hΩ H K, _)
    refine realLeENat_iInf fun t => ?_
    obtain ⟨i, hi⟩ := W.item_i hHK hK hmu t
    obtain ⟨k, hk1, hk_idx, hk_mu⟩ :=
      W.item_ii (t.hH_le_L i) (t.hL_mem i) (t.hU_le_V i) (t.hV_mem i) (t.hU_core i) (t.hV_core i)
    have hidx_pos : 1 ≤ (t.Us i).relIndex (t.Hs i) :=
      Nat.one_le_of_lt (lt_of_lt_of_le (Nat.pow_pos (by omega)) hk_idx)
    have hsup : ((t.Us i).relIndex (t.Hs i) : ENat) * beta Q Ω hΩ 0 (t.Us i) (t.Vs i) ≤
        Finset.univ.sup fun j : Fin t.r =>
          ((t.Us j).relIndex (t.Hs j) : ENat) * beta Q Ω hΩ 0 (t.Us j) (t.Vs j) :=
      Finset.le_sup (f := fun j : Fin t.r =>
        ((t.Us j).relIndex (t.Hs j) : ENat) * beta Q Ω hΩ 0 (t.Us j) (t.Vs j))
        (Finset.mem_univ i)
    have hmuU_pos : 1 ≤ W.mu (t.Us i) (t.Vs i) := by
      by_contra h0; have hz : W.mu (t.Us i) (t.Vs i) = 0 := by omega
      rw [hz, mul_zero] at hk_mu; omega
    have hU_ne_top : t.Us i ≠ ⊤ := by
      intro htop
      have hVtop : t.Vs i = ⊤ := top_le_iff.mp (htop ▸ t.hU_le_V i)
      rw [htop, hVtop, W.item_iv] at hmuU_pos; omega
    by_cases hmuU1 : W.mu (t.Us i) (t.Vs i) = 1
    · have hmu_le_k : W.mu H K ≤ k := by
        have := le_trans hi hk_mu; rw [hmuU1, mul_one] at this; exact this
      have hbeta_ge1 : (1 : ENat) ≤ beta Q Ω hΩ 0 (t.Us i) (t.Vs i) := by
        simp only [beta, betaZero, hU_ne_top, ↓reduceIte]; split_ifs <;> simp
      have hpow_le : (c : ℝ) ^ ((W.mu H K : ℝ) - 1) ≤ ((t.Us i).relIndex (t.Hs i) : ℝ) := by
        have h1 : (W.mu H K : ℝ) - 1 ≤ ((k - 1 : Nat) : ℝ) := by
          have hcast : ((W.mu H K - 1 : Nat) : ℝ) = (W.mu H K : ℝ) - 1 := by
            rw [Nat.cast_sub hmu, Nat.cast_one]
          rw [← hcast]; exact_mod_cast (show W.mu H K - 1 ≤ k - 1 by omega)
        calc (c : ℝ) ^ ((W.mu H K : ℝ) - 1)
            ≤ (c : ℝ) ^ (((k - 1 : Nat) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hc1 h1
          _ = ((c ^ (k - 1) : Nat) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow]
          _ ≤ ((t.Us i).relIndex (t.Hs i) : ℝ) := Nat.cast_le.mpr hk_idx
      refine realLeENat_mono hpow_le hsup ?_
      have hmul_le : ((t.Us i).relIndex (t.Hs i) : ENat) ≤
          ((t.Us i).relIndex (t.Hs i) : ENat) * beta Q Ω hΩ 0 (t.Us i) (t.Vs i) := by
        simpa using mul_le_mul' (le_refl ((t.Us i).relIndex (t.Hs i) : ENat)) hbeta_ge1
      exact fun s hs => Nat.cast_le.mpr (Nat.cast_le.mp (le_trans hmul_le hs))
    · have hnot_coord : ¬ ∃ j : Fin m, t.Us i = coordStab Q j := by
        rintro ⟨j, hj⟩
        have hle1 := W.item_iii j (t.Vs i) (hj ▸ t.hU_le_V i) (t.hV_mem i)
        rw [← hj] at hle1; omega
      have hbeta_top : beta Q Ω hΩ 0 (t.Us i) (t.Vs i) = ⊤ := by
        simp [beta, betaZero, hU_ne_top, hnot_coord]
      have htop_prod :
          ((t.Us i).relIndex (t.Hs i) : ENat) * beta Q Ω hΩ 0 (t.Us i) (t.Vs i) = ⊤ := by
        rw [hbeta_top]
        exact ENat.mul_top (fun h0 => absurd (Nat.cast_eq_zero.mp h0) (by omega))
      exact realLeENat_mono le_rfl (htop_prod ▸ hsup) (realLeENat_top _)
  | succ d' ih =>
    intro H K hHK hK hmu
    change realLeENat _ (⨅ t : GoodTuple Q Ω hΩ H K, _)
    refine realLeENat_iInf fun t => ?_
    obtain ⟨i, hi⟩ := W.item_i hHK hK hmu t
    obtain ⟨k, hk1, hk_idx, hk_mu⟩ :=
      W.item_ii (t.hH_le_L i) (t.hL_mem i) (t.hU_le_V i) (t.hV_mem i) (t.hU_core i) (t.hV_core i)
    have hidx_pos : 1 ≤ (t.Us i).relIndex (t.Hs i) :=
      Nat.one_le_of_lt (lt_of_lt_of_le (Nat.pow_pos (by omega)) hk_idx)
    have hmuU_pos : 1 ≤ W.mu (t.Us i) (t.Vs i) := by
      by_contra h0; have hz : W.mu (t.Us i) (t.Vs i) = 0 := by omega
      rw [hz, mul_zero] at hk_mu; omega
    have hmul_bound := realLeENat_mul_nat hidx_pos (ih (t.hU_le_V i) (t.hV_mem i) hmuU_pos)
    have hsup : ((t.Us i).relIndex (t.Hs i) : ENat) * beta Q Ω hΩ (d' + 1) (t.Us i) (t.Vs i) ≤
        Finset.univ.sup fun j : Fin t.r =>
          ((t.Us j).relIndex (t.Hs j) : ENat) * beta Q Ω hΩ (d' + 1) (t.Us j) (t.Vs j) :=
      Finset.le_sup (f := fun j : Fin t.r =>
        ((t.Us j).relIndex (t.Hs j) : ENat) * beta Q Ω hΩ (d' + 1) (t.Us j) (t.Vs j))
        (Finset.mem_univ i)
    have hmu_div : (W.mu H K : ℝ) / (k : ℝ) ≤ (W.mu (t.Us i) (t.Vs i) : ℝ) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
      have : W.mu H K ≤ W.mu (t.Us i) (t.Vs i) * k := by
        rw [Nat.mul_comm]; exact le_trans hi hk_mu
      exact_mod_cast this
    have hrpow_mono : ((W.mu H K : ℝ) / (k : ℝ)) ^ (1 / ((d' + 1 : Nat) : ℝ)) ≤
        (W.mu (t.Us i) (t.Vs i) : ℝ) ^ (1 / ((d' + 1 : Nat) : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hmu_div (by positivity)
    have hamgm := hr23_am_gm_step (d := d' + 1) (by omega)
      (m := (k : ℝ)) (by exact_mod_cast hk1) (μ := (W.mu H K : ℝ)) (by exact_mod_cast hmu)
    have hexp_le :
        ((d' + 2 : Nat) : ℝ) * ((W.mu H K : ℝ) ^ (1 / ((d' + 2 : Nat) : ℝ)) - 1) ≤
        ((k - 1 : Nat) : ℝ) + ((d' + 1 : Nat) : ℝ) *
          ((W.mu (t.Us i) (t.Vs i) : ℝ) ^ (1 / ((d' + 1 : Nat) : ℝ)) - 1) := by
      rw [Nat.cast_sub hk1, Nat.cast_one]
      have hstep :
          ((d' + 1 : Nat) : ℝ) *
              (((W.mu H K : ℝ) / (k : ℝ)) ^ (1 / ((d' + 1 : Nat) : ℝ)) - 1) ≤
          ((d' + 1 : Nat) : ℝ) *
              ((W.mu (t.Us i) (t.Vs i) : ℝ) ^ (1 / ((d' + 1 : Nat) : ℝ)) - 1) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hrpow_mono 1) (Nat.cast_nonneg _)
      exact le_trans hamgm (add_le_add le_rfl hstep)
    have hreal_le :
        (c : ℝ) ^ (((d' + 2 : Nat) : ℝ) * ((W.mu H K : ℝ) ^ (1 / ((d' + 2 : Nat) : ℝ)) - 1)) ≤
        ((t.Us i).relIndex (t.Hs i) : ℝ) *
          (c : ℝ) ^ (((d' + 1 : Nat) : ℝ) *
            ((W.mu (t.Us i) (t.Vs i) : ℝ) ^ (1 / ((d' + 1 : Nat) : ℝ)) - 1)) := by
      calc (c : ℝ) ^ (((d' + 2 : Nat) : ℝ) * ((W.mu H K : ℝ) ^ (1 / ((d' + 2 : Nat) : ℝ)) - 1))
          ≤ (c : ℝ) ^ (((k - 1 : Nat) : ℝ) + ((d' + 1 : Nat) : ℝ) *
              ((W.mu (t.Us i) (t.Vs i) : ℝ) ^ (1 / ((d' + 1 : Nat) : ℝ)) - 1)) :=
            Real.rpow_le_rpow_of_exponent_le hc1 hexp_le
        _ = (c : ℝ) ^ (((k - 1 : Nat) : ℝ)) *
            (c : ℝ) ^ (((d' + 1 : Nat) : ℝ) *
              ((W.mu (t.Us i) (t.Vs i) : ℝ) ^ (1 / ((d' + 1 : Nat) : ℝ)) - 1)) :=
            Real.rpow_add hc0 _ _
        _ = ((c ^ (k - 1) : Nat) : ℝ) *
            (c : ℝ) ^ (((d' + 1 : Nat) : ℝ) *
              ((W.mu (t.Us i) (t.Vs i) : ℝ) ^ (1 / ((d' + 1 : Nat) : ℝ)) - 1)) := by
            rw [Real.rpow_natCast, Nat.cast_pow]
        _ ≤ ((t.Us i).relIndex (t.Hs i) : ℝ) *
            (c : ℝ) ^ (((d' + 1 : Nat) : ℝ) *
              ((W.mu (t.Us i) (t.Vs i) : ℝ) ^ (1 / ((d' + 1 : Nat) : ℝ)) - 1)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_idx) (Real.rpow_nonneg (le_of_lt hc0) _)
    exact realLeENat_mono hreal_le hsup hmul_bound

/-- **Repaired He–Rossman (2023) Lemma 11 (Unbounded-Depth Bound at Any Depth `d`):**
Using integer `m ≥ 1` (`m ≤ 2 ^ (m - 1)`), `c ^ (log_2 μ(H, K)) ≤ β_{Q, Ω, d}(H, K)`. -/
theorem hr23_lemma11_unbounded_bound_at_depth {m c : Nat} (hc : 2 ≤ c)
    {Q : Subgroup (Equiv.Perm (Fin m))} {Ω : Set (Fin m → Bool)} {hΩ : IsDomainInvariant Q Ω}
    (W : HR23Witness Q Ω hΩ c) :
    ∀ (d : Nat) {H K : Subgroup Q}, H ≤ K → K ∈ BoolStabs Q Ω hΩ → 1 ≤ W.mu H K →
      realLeENat ((c : ℝ) ^ Real.logb 2 (W.mu H K : ℝ)) (beta Q Ω hΩ d H K) := by
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show 1 ≤ c by omega)
  have hc0 : (0 : ℝ) < (c : ℝ) := by linarith
  intro d
  induction d with
  | zero =>
    intro H K hHK hK hmu
    have hH_ne_top : H ≠ ⊤ := by
      intro htop
      have hKtop : K = ⊤ := top_le_iff.mp (htop ▸ hHK)
      rw [htop, hKtop, W.item_iv] at hmu; omega
    by_cases hmu1 : W.mu H K = 1
    · rw [hmu1, Nat.cast_one, Real.logb_one, Real.rpow_zero]
      have hbeta_ge1 : (1 : ENat) ≤ beta Q Ω hΩ 0 H K := by
        simp only [beta, betaZero, hH_ne_top, ↓reduceIte]; split_ifs <;> simp
      intro s hs
      have h1s : 1 ≤ s := Nat.cast_le.mp (le_trans hbeta_ge1 hs)
      exact_mod_cast h1s
    · have hnot_coord : ¬ ∃ j : Fin m, H = coordStab Q j := by
        rintro ⟨j, hj⟩
        have hle1 := W.item_iii j K (hj ▸ hHK) hK
        rw [← hj] at hle1; omega
      have hbeta_top : beta Q Ω hΩ 0 H K = ⊤ := by
        simp [beta, betaZero, hH_ne_top, hnot_coord]
      rw [hbeta_top]; exact realLeENat_top _
  | succ d ih =>
    intro H K hHK hK hmu
    change realLeENat _ (⨅ t : GoodTuple Q Ω hΩ H K, _)
    refine realLeENat_iInf fun t => ?_
    obtain ⟨i, hi⟩ := W.item_i hHK hK hmu t
    obtain ⟨k, hk1, hk_idx, hk_mu⟩ :=
      W.item_ii (t.hH_le_L i) (t.hL_mem i) (t.hU_le_V i) (t.hV_mem i) (t.hU_core i) (t.hV_core i)
    have hidx_pos : 1 ≤ (t.Us i).relIndex (t.Hs i) :=
      Nat.one_le_of_lt (lt_of_lt_of_le (Nat.pow_pos (by omega)) hk_idx)
    have hmuU_pos : 1 ≤ W.mu (t.Us i) (t.Vs i) := by
      by_contra h0; have hz : W.mu (t.Us i) (t.Vs i) = 0 := by omega
      rw [hz, mul_zero] at hk_mu; omega
    have hmul_bound := realLeENat_mul_nat hidx_pos (ih (t.hU_le_V i) (t.hV_mem i) hmuU_pos)
    have hsup : ((t.Us i).relIndex (t.Hs i) : ENat) * beta Q Ω hΩ d (t.Us i) (t.Vs i) ≤
        Finset.univ.sup fun j : Fin t.r =>
          ((t.Us j).relIndex (t.Hs j) : ENat) * beta Q Ω hΩ d (t.Us j) (t.Vs j) :=
      Finset.le_sup (f := fun j : Fin t.r =>
        ((t.Us j).relIndex (t.Hs j) : ENat) * beta Q Ω hΩ d (t.Us j) (t.Vs j))
        (Finset.mem_univ i)
    have hexp_le :
        Real.logb 2 (W.mu H K : ℝ) ≤
          ((k - 1 : Nat) : ℝ) + Real.logb 2 (W.mu (t.Us i) (t.Vs i) : ℝ) := by
      have hmul_real : (W.mu H K : ℝ) ≤ (k : ℝ) * (W.mu (t.Us i) (t.Vs i) : ℝ) := by
        exact_mod_cast le_trans hi hk_mu
      have hmu_pos : (0 : ℝ) < (W.mu H K : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmuU_ne : (W.mu (t.Us i) (t.Vs i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      calc Real.logb 2 (W.mu H K : ℝ)
          ≤ Real.logb 2 ((k : ℝ) * (W.mu (t.Us i) (t.Vs i) : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) hmu_pos hmul_real
        _ = Real.logb 2 (k : ℝ) + Real.logb 2 (W.mu (t.Us i) (t.Vs i) : ℝ) :=
            Real.logb_mul hk_ne hmuU_ne
        _ ≤ ((k - 1 : Nat) : ℝ) + Real.logb 2 (W.mu (t.Us i) (t.Vs i) : ℝ) :=
            add_le_add (hr23_logb2_le_sub_one hk1) le_rfl
    have hreal_le :
        (c : ℝ) ^ Real.logb 2 (W.mu H K : ℝ) ≤
        ((t.Us i).relIndex (t.Hs i) : ℝ) *
          (c : ℝ) ^ Real.logb 2 (W.mu (t.Us i) (t.Vs i) : ℝ) := by
      calc (c : ℝ) ^ Real.logb 2 (W.mu H K : ℝ)
          ≤ (c : ℝ) ^ (((k - 1 : Nat) : ℝ) + Real.logb 2 (W.mu (t.Us i) (t.Vs i) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hc1 hexp_le
        _ = (c : ℝ) ^ (((k - 1 : Nat) : ℝ)) *
            (c : ℝ) ^ Real.logb 2 (W.mu (t.Us i) (t.Vs i) : ℝ) := Real.rpow_add hc0 _ _
        _ = ((c ^ (k - 1) : Nat) : ℝ) *
            (c : ℝ) ^ Real.logb 2 (W.mu (t.Us i) (t.Vs i) : ℝ) := by
            rw [Real.rpow_natCast, Nat.cast_pow]
        _ ≤ ((t.Us i).relIndex (t.Hs i) : ℝ) *
            (c : ℝ) ^ Real.logb 2 (W.mu (t.Us i) (t.Vs i) : ℝ) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_idx) (Real.rpow_nonneg (le_of_lt hc0) _)
    exact realLeENat_mono hreal_le hsup hmul_bound

/-- **Repaired He–Rossman (2023) Lemma 11 (Unbounded-Depth `betaInf` Bound):**
`c ^ (log_2 μ(H, K)) ≤ β_{Q, Ω}(H, K)`. -/
theorem hr23_lemma11_unbounded_bound {m c : Nat} (hc : 2 ≤ c)
    {Q : Subgroup (Equiv.Perm (Fin m))} {Ω : Set (Fin m → Bool)} {hΩ : IsDomainInvariant Q Ω}
    (W : HR23Witness Q Ω hΩ c) {H K : Subgroup Q} (hHK : H ≤ K)
    (hK : K ∈ BoolStabs Q Ω hΩ) (hmu : 1 ≤ W.mu H K) :
    realLeENat ((c : ℝ) ^ Real.logb 2 (W.mu H K : ℝ)) (betaInf Q Ω hΩ H K) :=
  realLeENat_iInf fun d => hr23_lemma11_unbounded_bound_at_depth hc W d hHK hK hmu

/-- **Exact Counterexample Refuting Real-`m` `Lemma 11(ii)` (`hr23_lemma11_real_m_counterexample`):**
At `μ = 100`, `c = 4`, `[H : H ∩ U] = 2`, the published real-valued `m = 1 + log_4 2 = 3/2` allows
`μ' = ⌈100 / (3/2)⌉ = 67` (`3 * 67 ≥ 2 * 100`), yet
`4 ^ (3/2 - 1) * 4 ^ (log_2 67) = 2 * 67^2 = 8978 < 10000 = 100^2 = 4 ^ (log_2 100)`. -/
theorem hr23_lemma11_real_m_counterexample :
    (3 * 67 ≥ 2 * 100) ∧
    (2 * 67 ^ 2 = 8978) ∧
    (8978 < 10000) ∧
    ((4 : ℝ) ^ ((3 : ℝ) / 2 - 1) * (4 : ℝ) ^ Real.logb 2 (67 : ℝ) <
      (4 : ℝ) ^ Real.logb 2 (100 : ℝ)) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have h4pow : ∀ x : ℝ, 0 < x → (4 : ℝ) ^ Real.logb 2 x = x ^ 2 := by
    intro x hx
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hx]
    norm_cast
  have h4half : (4 : ℝ) ^ ((3 : ℝ) / 2 - 1) = 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [h4half, h4pow 67 (by norm_num), h4pow 100 (by norm_num)]
  norm_num

end PNP.HR23ComplexityGameCore
