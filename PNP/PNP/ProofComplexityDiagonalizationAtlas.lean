/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FinitisticConsistencyAndRefCore
import PNP.PudlakFinitisticSecondIncompleteness
import PNP.KrajicekDiagonalizationHierarchy
import PNP.EFReflectionPrinciple
import PNP.WeakVsStrongAutomatabilityAtlas

/-!
# Atlas: Finitistic Consistency, Reflection, and Diagonalization in Proof Complexity

This module collects the main results of `PNP.FinitisticConsistencyAndRefCore`,
`PNP.PudlakFinitisticSecondIncompleteness`, and `PNP.KrajicekDiagonalizationHierarchy` and
places them next to the related published results of `PNP.OptimalProofSystems`,
`PNP.PudlakFinitisticConsistencyBounds`, `PNP.EFReflectionPrinciple`, and
`PNP.WeakVsStrongAutomatabilityAtlas`. Each atlas theorem is a conjunction whose components are
proved by the cited results; no new hypotheses are introduced.

1. **`consistency_reflection_atlas`:** semantics of `Ref_P` and `Con_P`, the simulation preorder,
   upward transfer of reflection, the Krajíček–Pudlák reflection lemma, and the bridge between
   abstract optimality and `IsOptimalProofSystem` for Cook–Reckhow verifiers.
2. **`pudlak_finitistic_godel_atlas`:** Pudlák's `n ^ ε` lower bound for every
   polynomial-overhead finitistic system, its corollaries (superpolynomial in the sentence size,
   second incompleteness), the finitistic diagonal lemma, and the linear `Ω(n)` bound of
   `PNP.PudlakFinitisticConsistencyBounds` with its concrete instance `reflProofSystem`.
3. **`krajicek_reflection_hierarchy_atlas`:** reflection extensions, the strict reflection
   tower, optimality via self-reflection, Krajíček's criterion for non-optimal systems, and
   uniform diagonalization.
4. **`weak_systems_and_ef_reflection_atlas`:** the unconditional strict `Res(k)` hierarchy and
   the uniform diagonal sequence over `Res(k)` with `AC⁰`-Frege refutations, the collapse of weak
   automatability along `Res(k)`, the Krajíček–Pudlák optimality criterion for Extended Frege,
   and the `CoNP_Q4` consequence of optimality.
5. **`proof_complexity_diagonalization_atlas`:** the conjunction of the four atlases.
-/

namespace PNP.ProofComplexityDiagonalizationAtlas

open PNP.FinitisticConsistencyAndRefCore
open PNP.FinitisticConsistencyAndRefCore.ProofRel
open PNP.PudlakFinitisticSecondIncompleteness
open PNP.KrajicekDiagonalizationHierarchy
open PNP.OptimalProofSystems (CookReckhowVerifier IsOptimalProofSystem CoNP_Q4_Model)
open PNP.PudlakFinitisticConsistencyBounds (FinitisticProofSystem reflProofSystem)
open PNP.ResKCoreAndHierarchy (resKSystem)
open PNP.ParisWilkieAC0FregeIndependence (ac0PKFregeSystem)
open PNP.BoundedDepthFregeAndInterpolation (dagResSystem)

/-! ## Section 1: Consistency and reflection -/

/-- **Consistency and reflection atlas:** the semantic characterizations of `Ref_P` and `Con_P`,
transitivity of simulation, upward transfer of reflection, the Krajíček–Pudlák reflection lemma,
and the bridge to Cook–Reckhow optimality. -/
theorem consistency_reflection_atlas :
    (∀ (L : PropLanguage) (P : ProofRel L) (R : RefData P),
      (∀ n m : Nat, L.Taut (R.ref n m)) ↔ P.IsSound) ∧
    (∀ (L : PropLanguage) (P : ProofRel L) (C : ConData P),
      (∀ n : Nat, L.Taut (C.con n)) ↔ ∀ n : Nat, ¬ P.Proves C.falsum n) ∧
    (∀ (L : PropLanguage) (P : ProofRel L) (R : RefData P) (C : ConData P) (n m : Nat),
      L.size C.falsum ≤ m → L.Taut (R.ref n m) → L.Taut (C.con n)) ∧
    (∀ (L : PropLanguage) (P Q S : ProofRel L), Simulates S Q → Simulates Q P → Simulates S P) ∧
    (∀ (L : PropLanguage) (P Q S : ProofRel L) (R : RefData P),
      Simulates S Q → PolyProvesRef Q R → PolyProvesRef S R) ∧
    (∀ (L : PropLanguage) (P Q : ProofRel L) (R : RefData P),
      PolyProvesRef Q R → Instantiates Q R → Simulates Q P) ∧
    (∀ U : CookReckhowVerifier, IsOptimalProofSystem U ↔ OptimalIn VerifierAdm (ofVerifier U)) :=
  ⟨fun _ _ R => ref_all_taut_iff_sound R,
   fun _ _ C => con_all_taut_iff_consistent C,
   fun _ _ R C _ _ hm h => ref_taut_implies_con_taut R C hm h,
   fun _ _ _ _ h₁ h₂ => simulates_trans h₁ h₂,
   fun _ _ _ _ _ h₁ h₂ => PolyProvesRef.of_simulates h₁ h₂,
   fun _ _ _ _ h₁ h₂ => simulates_of_polyProvesRef h₁ h₂,
   isOptimalProofSystem_iff_optimalIn⟩

/-! ## Section 2: Pudlák's finitistic second incompleteness theorem -/

/-- **Finitistic Gödel atlas:** Pudlák's `n ^ ε` bound and its corollaries for polynomial-overhead
systems, the finitistic diagonal lemma for substitution data, and the linear bound of
`PNP.PudlakFinitisticConsistencyBounds` with its concrete reflection calculus. -/
theorem pudlak_finitistic_godel_atlas :
    (∀ S : PolyFinitisticSystem, ∃ C d N₀ : Nat, ∀ n m : Nat, N₀ ≤ n →
      S.ProvLe (S.conSent n) m → n ≤ C * (m + 1) ^ d) ∧
    (∀ (S : PolyFinitisticSystem) (p : PNP.PV1BoundedArithmetic.PolyBound), ∃ N₀ : Nat,
      ∀ n m : Nat, N₀ ≤ n → S.ProvLe (S.conSent n) m → p.eval (S.formLen (S.conSent n)) < m) ∧
    (∀ (S : PolyFinitisticSystem) (L : Nat), ¬ S.ProvLe S.allCon L) ∧
    (∀ (B : PolyFinitisticBase) (G : SubstSyntax B) (k : Nat),
      B.formLen (G.diag k) ≤ G.diagQ.eval (PNP.PV1BoundedArithmetic.bitLen k) ∧
      B.ProvLe (B.conj (B.impl (G.diag k) (B.neg (B.prfSent (G.diag k) k)))
        (B.impl (B.neg (B.prfSent (G.diag k) k)) (G.diag k)))
        (G.diagQ.eval (PNP.PV1BoundedArithmetic.bitLen k))) ∧
    (∀ S : FinitisticProofSystem, ∃ C N₀ : Nat, 1 ≤ C ∧
      ∀ n m : Nat, N₀ ≤ n → S.ProvLe (S.conSent n) m → n ≤ C * m) ∧
    (∃ C d N₀ : Nat, ∀ n m : Nat, N₀ ≤ n →
      reflProofSystem.ProvLe (reflProofSystem.conSent n) m → n ≤ C * (m + 1) ^ d) :=
  ⟨fun S => S.pudlak_con_lower_bound,
   fun S p => S.pudlak_con_superpolynomial_in_sentence_size p,
   fun S L => S.poly_second_incompleteness L,
   fun _ G k => ⟨G.diag_size_le k, G.diag_fixed_point k⟩,
   fun S => by
     obtain ⟨C, N₀, hC, hLB, _⟩ := PNP.PudlakFinitisticConsistencyBounds.pudlak_con_n_length_lower_bound S
     exact ⟨C, N₀, hC, hLB⟩,
   reflProof_pudlak_poly_lower_bound⟩

/-! ## Section 3: Reflection extensions, the strict tower, and diagonalization -/

/-- **Reflection hierarchy atlas:** strictness of reflection extensions, the strict reflection
tower, optimality via self-reflection, Krajíček's criterion, and uniform diagonalization. -/
theorem krajicek_reflection_hierarchy_atlas :
    (∀ (L : PropLanguage) (P Q : ProofRel L) (R : RefData Q),
      ¬ PolyProvesRef P R → Simulates (addRef P R) P ∧ ¬ Simulates P (addRef P R)) ∧
    (∀ (L : PropLanguage) (Rs : RefScheme L) (P : ProofRel L),
      (∀ i : Nat, ¬ PolyProvesRef (iterRef Rs P i) (Rs (iterRef Rs P i))) →
        ∀ i j : Nat, i < j → ¬ Simulates (iterRef Rs P i) (iterRef Rs P j)) ∧
    (∀ (L : PropLanguage) (Rs : RefScheme L) (Adm : ProofRel L → Prop) (P : ProofRel L),
      (∀ Q : ProofRel L, Adm Q → Instantiates P (Rs Q)) →
      (∀ Q : ProofRel L, Adm Q → Adm (addRef P (Rs Q))) →
        (OptimalIn Adm P ↔ ∀ Q : ProofRel L, Adm Q → PolyProvesRef P (Rs Q))) ∧
    (∀ (L : PropLanguage) (Rs : RefScheme L) (Adm : ProofRel L → Prop) (P : ProofRel L),
      (∀ Q : ProofRel L, Adm Q → Instantiates P (Rs Q)) → ¬ OptimalIn Adm P →
        ∃ Q : ProofRel L, Adm Q ∧ ¬ PolyProvesRef P (Rs Q) ∧
          PolyProvesRef (addRef P (Rs Q)) (Rs Q) ∧ ¬ Simulates P (addRef P (Rs Q))) ∧
    (∀ (L : PropLanguage) (P : Nat → ProofRel L) (Q : ProofRel L),
      (∀ i : Nat, ¬ Simulates (P i) Q) →
        ∃ (φ : Nat → L.F) (len : Nat → Nat), (∀ j : Nat, Q.Proves (φ j) (len j)) ∧
          ∀ i c k N : Nat, ∃ j : Nat, N ≤ j ∧
            ¬ (P i).Proves (φ j) (c * (L.size (φ j) + len j + 1) ^ k)) :=
  ⟨fun _ _ _ _ h => addRef_strict h,
   fun _ Rs P h _ _ hij => iterRef_strict_hierarchy Rs P h hij,
   fun _ Rs Adm P hInst hAdm => (p_optimal_iff_self_reflection Rs Adm P hInst hAdm).2,
   fun _ Rs Adm P hInst hnot => by
     obtain ⟨Q, hQ, _, hnr, hpr, _, hns⟩ := krajicek_hard_reflection_of_not_optimal Rs Adm P hInst hnot
     exact ⟨Q, hQ, hnr, hpr, hns⟩,
   fun _ P Q h => uniform_diagonal_separation P Q h⟩

/-! ## Section 4: Weak systems, Extended Frege, and optimal proof systems -/

/-- **Weak systems and Extended Frege atlas:** the strict `Res(k)` hierarchy and the uniform
diagonal sequence over it (unconditional), the collapse of weak automatability along `Res(k)`,
the Krajíček–Pudlák optimality criterion for Extended Frege, and the `CoNP_Q4` consequence of
Krajíček–Pudlák optimality. -/
theorem weak_systems_and_ef_reflection_atlas :
    (∀ i j : Nat, 1 ≤ i → i < j →
      ¬ Simulates (ofCNFSystem (resKSystem i)) (ofCNFSystem (resKSystem j))) ∧
    (∀ d : Nat, 1 ≤ d → ∃ (φ : Nat → cnfLang.F) (len : Nat → Nat),
      (∀ j : Nat, (ofCNFSystem (ac0PKFregeSystem d)).Proves (φ j) (len j)) ∧
      ∀ i c k N : Nat, ∃ j : Nat, N ≤ j ∧
        ¬ (ofCNFSystem (resKSystem (i + 1))).Proves (φ j)
          (c * (cnfLang.size (φ j) + len j + 1) ^ k)) ∧
    (∀ k : Nat, 1 ≤ k →
      (PNP.WeakVsStrongAutomatabilityAtlas.WeaklyAutomatableCNF (resKSystem k) ↔
        PNP.WeakVsStrongAutomatabilityAtlas.WeaklyAutomatableCNF dagResSystem)) ∧
    (PNP.EFReflectionPrinciple.EFIsPOptimal ↔ PNP.EFReflectionPrinciple.EFProvesAllSoundRfn) ∧
    (∀ U : CookReckhowVerifier, IsOptimalProofSystem U → CoNP_Q4_Model) :=
  ⟨fun _ _ hi hij => resK_strict_chain hi hij,
   fun d hd => ac0Frege_uniform_diagonal_over_resK d hd,
   PNP.WeakVsStrongAutomatabilityAtlas.resK_hierarchy_strong_hard_but_weak_collapses.2.2.2.1,
   PNP.EFReflectionPrinciple.ef_p_optimal_iff_ef_proves_all_sound_rfn,
   PNP.OptimalProofSystems.optimal_proofSystem_implies_coNP_Q4⟩

/-! ## Section 5: Grand synthesis -/

/-- **Proof-complexity diagonalization atlas:** the conjunction of the consistency and reflection,
finitistic Gödel, reflection hierarchy, and weak systems / Extended Frege atlases. -/
theorem proof_complexity_diagonalization_atlas :
    (∀ U : CookReckhowVerifier, IsOptimalProofSystem U ↔ OptimalIn VerifierAdm (ofVerifier U)) ∧
    (∀ S : PolyFinitisticSystem, ∃ C d N₀ : Nat, ∀ n m : Nat, N₀ ≤ n →
      S.ProvLe (S.conSent n) m → n ≤ C * (m + 1) ^ d) ∧
    (∀ (S : PolyFinitisticSystem) (L : Nat), ¬ S.ProvLe S.allCon L) ∧
    (∀ (L : PropLanguage) (Rs : RefScheme L) (P : ProofRel L),
      (∀ i : Nat, ¬ PolyProvesRef (iterRef Rs P i) (Rs (iterRef Rs P i))) →
        ∀ i j : Nat, i < j → ¬ Simulates (iterRef Rs P i) (iterRef Rs P j)) ∧
    (∀ i j : Nat, 1 ≤ i → i < j →
      ¬ Simulates (ofCNFSystem (resKSystem i)) (ofCNFSystem (resKSystem j))) ∧
    (PNP.EFReflectionPrinciple.EFIsPOptimal ↔ PNP.EFReflectionPrinciple.EFProvesAllSoundRfn) :=
  ⟨consistency_reflection_atlas.2.2.2.2.2.2,
   pudlak_finitistic_godel_atlas.1,
   pudlak_finitistic_godel_atlas.2.2.1,
   krajicek_reflection_hierarchy_atlas.2.1,
   weak_systems_and_ef_reflection_atlas.1,
   weak_systems_and_ef_reflection_atlas.2.2.2.1⟩

end PNP.ProofComplexityDiagonalizationAtlas
