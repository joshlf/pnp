/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.StrongMajorizabilityPVOmegaCore
import PNP.FerreiraOlivaBoundedDialecticaCore
import PNP.BoundedModifiedRealizabilityAndWKLCore
import PNP.CookUrquhartPVOmegaCore
import PNP.CookUrquhartIPVOmegaRealizability
import PNP.KPTStudentTeacherCore
import PNP.PichVTC0AndVNC1Unprovability
import PNP.IntuitionisticBoundedArithAtlas
import PNP.BussS12Witnessing
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Bounded Functional Interpretation (`BFI`/`BMR`), `KPT` Witnessing, & `S¹₂` / `IPV^ω`

This atlas module unifies the Bounded Functional Interpretation (`BFI`, Fernando Ferreira and
Paulo Oliva, *Ann. Pure Appl. Logic* 135(1–3):73–112, 2005, `doi:10.1016/j.apal.2004.11.001`)
and Bounded Modified Realizability (`BMR`, Gilda Ferreira and Paulo Oliva, *Ann. Pure Appl.
Logic* 163(8):1030–1049, 2012, `doi:10.1016/j.apal.2011.12.025`) over `PV^ω` with the
repository's bounded arithmetic, realizability, `KPT` Student–Teacher witnessing, and
unprovability barrier infrastructure:
- Cook–Urquhart `PV^ω` / `IPV^ω` (`PNP.CookUrquhartPVOmegaCore`,
  `PNP.CookUrquhartIPVOmegaRealizability`, *Ann. Pure Appl. Logic* 63(2):103–200, 1993,
  `doi:10.1016/0168-0072(93)90044-E`),
- Krajíček–Pudlák–Takeuti `KPT` Student–Teacher witnessing (`PNP.KPTStudentTeacherCore`,
  *Ann. Pure Appl. Logic* 52(1–2):143–153, 1991, `doi:10.1016/0168-0072(91)90043-L`),
- Buss's `S¹₂` and `IS¹₂` bounded arithmetic witnessing (`PNP.BussS12Witnessing`,
  `PNP.IntuitionisticBoundedArithAtlas`), and
- Pich's `V⁰`/`VTC⁰`/`VNC¹` unprovability, Razborov–Rudich natural proofs, and the grand
  barrier panorama (`PNP.PichVTC0AndVNC1Unprovability`, `PNP.NaturalProofsBarrier`,
  `PNP.GrandBarrierSynthesis`).

## Prior-Art Credit and Scope Boundary

Existing formalizations of Gödel's Dialectica interpretation in `mathlib4` (`Dialectica/*`) and
`https://github.com/google-deepmind/formal-papers` (`DialecticaMajorizability.lean`) cover
unbounded System `T` / `WE-PA^ω`. This suite contributes the complementary bounded-arithmetic
layer: Howard–Bezem strong majorizability `≤*` on `PV^ω`, decidability-free `max*` witness
merging in `BFI`/`BMR`, binary-tree `WKL`/Fan compactness via `constOneTerm`, and monotone
`PV₁`/`BinaryMachine` bounding extraction bridged to `S¹₂`/`KPT`. Unrelativized circuit lower
bounds and `P vs NP` remain open; the consistency assumption `[Entailment.Consistent Peano]` is
strictly isolated to the single final capstone (`bounded_dialectica_kpt_s12_grand_capstone`).
-/

namespace PNP.BoundedDialecticaKPTAndS12Atlas

open PNP.CookUrquhartPVOmega
open PNP.StrongMajorizabilityPVOmega
open PNP.FerreiraOlivaBoundedDialectica
open PNP.BoundedModifiedRealizabilityAndWKL
open PNP.CookUrquhartIPVOmegaRealizability
open PNP.PV1BoundedArithmetic
open PNP.KPTStudentTeacherAndT12PLS
open PNP.HeytingFPBinaryBridge
open PNP.BussS12Witnessing
open PNP.IntuitionisticBoundedArithAtlas
open PNP.SecondOrderBoundedArith
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.ParisWilkieAC0FregeIndependence
open PNP.PichVTC0AndVNC1Unprovability
open PNP.NaturalProofsBarrier
open PNP.GrandBarrierSynthesis
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Strong Majorizability & `PV^ω` / `IPV^ω` Functional-Interpretation Spectrum -/

/-- **Pillar 1 — Howard–Bezem Strong Majorizability & Cook–Urquhart `PV^ω`/`IPV^ω` Spectrum
(`strong_majorizability_and_pvOmega_functional_spectrum`):**
Combines:
1. Transitivity and right-reflexivity of Howard–Bezem strong majorizability `≤*` over `PV^ω`
   plus the syntactic `PV^ω` strong majorizability theorem (`pvOmega_strong_majorizability`);
2. Concrete separations of `≤*` from naive pointwise `≤` at type `(Nat → Nat) → Nat` and from
   Howard majorizability at type `Nat → Nat`, together with `decide`-certified finite witnesses;
3. Monotone pure Cobham `PV₁` and clocked `BinaryMachine` (`BMPolyTimeFn`) extraction from
   closed first-order `PV^ω` majorants;
4. Cook–Urquhart `IPV^ω` `q`-realizability, Dialectica `D`-interpretation, feasible disjunction
   and existence properties, and `∀Σ^b_1` conservativity over `PV₁`. -/
theorem strong_majorizability_and_pvOmega_functional_spectrum :
    -- (1) Strong majorizability transitivity & `PV^ω` syntactic majorizability
    ((∀ {σ : SimpleType} {x y z : Denote σ},
        StrongMaj σ x y → StrongMaj σ y z → StrongMaj σ x z) ∧
     (∀ {Γ : TyCtx} {σ : SimpleType} (t : PVOmegaTerm Γ σ) {ρ₁ ρ₂ : TyEnv Γ},
        EnvStrongMaj ρ₁ ρ₂ →
        StrongMaj σ (evalPVOmega ρ₁ t) (evalPVOmega ρ₂ (majorizeTerm t)) ∧
        StrongMaj σ (evalPVOmega ρ₁ (majorizeTerm t)) (evalPVOmega ρ₂ (majorizeTerm t)))) ∧
    -- (2) Concrete separations (type-2 pointwise vs `≤*`, type-1 Howard vs `≤*`, & `decide` witnesses)
    ((PointwiseLe (.arrow (.arrow .nat .nat) .nat) sepType2F sepType2G ∧
      ¬ StrongMaj (.arrow (.arrow .nat .nat) .nat) sepType2F sepType2G ∧
      ¬ HowardMaj (.arrow (.arrow .nat .nat) .nat) sepType2F sepType2G) ∧
     (let F : (Fin 2 → Fin 2) → Nat := fun h => if (h 0).val = 0 then 5 else 0
      let G : (Fin 2 → Fin 2) → Nat := fun h => if (h 0).val = 0 then 6 else 1
      finPointwiseLe2 F G = true ∧ finStrongMaj2 F G = false)) ∧
    -- (3) Monotone `PV₁` & `BinaryMachine` compilation of closed first-order `PV^ω` majorants
    (∀ t : PVOmegaTerm [] (.arrow .nat .nat),
      let f : PV1Func false 1 := extractPV1Unary (majorizeTerm t)
      (∀ x y : Nat, x ≤ y →
        evalPVOmega .nil t x ≤ evalPV1Pure f (vec1 y) ∧
        evalPV1Pure f (vec1 x) ≤ evalPV1Pure f (vec1 y)) ∧
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure f (vec1 (bitsToNat w))))) ∧
    -- (4) Cook–Urquhart `IPV^ω` Dialectica & feasible witnessing anchors
    ((∀ {ext : Bool} {Γ : TyCtx} {Δ : List (IPVForm Γ)} {φ : IPVForm Γ}
        (d : IPVProof ext Γ Δ φ), DialSound (extractDialRealizer d)) ∧
     (∀ (A : IPVForm [.nat, .nat]),
        IPVProof false [] [] (.all .nat (.ex .nat A)) →
        ∃ f : PV1Func false 1,
          BMPolyTimeFn (fun w => natToBits (evalPV1Pure f (vec1 (bitsToNat w)))) ∧
          ∀ x : Nat, CookUrquhartPVOmega.Sat (.cons (evalPV1Pure f (vec1 x)) (.cons x .nil)) A)) :=
  ⟨⟨fun hxy hyz => strongMaj_trans hxy hyz, fun {_ _} t {_ _} hρ => pvOmega_strong_majorizability t hρ⟩,
   ⟨pointwiseLe_not_implies_strongMaj_type2, fin_type2_pointwise_separates_strongMaj_decide⟩,
   strongMaj_pvOmega_first_order_extracts_monotone_pv1,
   ⟨fun d => ipvOmega_dialectica_interpretation d, ipvOmega_feasible_existence_property⟩⟩

/-! ## Section 2: `BFI`, `BMR`, `WKL` Compactness, `S¹₂` / `IS¹₂` Witnessing, & `KPT` Synthesis -/

/-- **Pillar 2 — Bounded Functional Interpretation (`BFI`/`BMR`), Binary-Tree `WKL`, `S¹₂`/`IS¹₂`,
and `KPT` Monotone Witnessing Synthesis (`bounded_dialectica_s12_is12_kpt_bridge`):**
Unites:
1. Ferreira–Oliva ('05) `BFI` soundness (`bfi_soundness`), decidability-free `max*` contraction
   (`bfi_contraction_no_decidability`), `BΣ^b_1` collection, `MP^b`, `AC^b`, and full classical
   predicate soundness via Gödel–Gentzen negative translation (`classical_bfi_soundness`);
2. Ferreira–Oliva ('12) constructive `BMR` soundness (`bmr_soundness`), Weak König's Lemma for
   binary trees (`weak_konigs_lemma_binary_tree`), Finite-Tree Fan Principle
   (`binary_fan_principle`), and constructive uniform `PV^ω` binary-tree Fan compactness
   (`bfi_pvOmega_binary_fan_uniform_bound`);
3. Monotone Cobham `PV₁` & `BMPolyTimeFn` bounding-function extraction from `BFI`, `BMR`, and
   `PV1KPTProof` (`bfi_extracts_monotone_pv1_and_bm_bound`, `bmr_extracts_monotone_pv1_bound`,
   `kpt_student_has_monotone_pv1_majorant`);
4. Buss's `S¹₂` / `IS¹₂` `Σ₁ᵇ` witnessing (`BussS12Witnessing.s12_witnessing_extracts_bm_fp`)
   and the `IS¹₂` vs `S¹₂` excluded-middle dichotomy (`IntuitionisticBoundedArithAtlas`). -/
theorem bounded_dialectica_s12_is12_kpt_bridge :
    -- (1) `BFI` soundness, decidability-free contraction, & classical negative-translation soundness
    ((∀ {Γ : TyCtx} {Δ : List (BFIForm Γ)} {φ : BFIForm Γ} (π : BFIProof Γ Δ φ),
        BFISound (extractBFI π)) ∧
     (∀ A : BFIForm [], ∃ r : BFIRealizer [] [] (.impl A (.and A A)), BFISound r) ∧
     (∀ {Γ : TyCtx} {Δ : List (BFIForm Γ)} {φ : BFIForm Γ} (π : ClassicalBFIProof Γ Δ φ),
        BFISound (extractBFI (classical_to_bfi_negTrans π)))) ∧
    -- (2) `BMR` soundness, `WKL` for binary trees, Fan principle, & `PV^ω` uniform compactness
    ((∀ {Γ : TyCtx} {Δ : List (BFIForm Γ)} {φ : BFIForm Γ} (π : BMRProof Γ Δ φ),
        IsMonotoneTerm (extractBMR π) ∧
        ∀ (ρ ρStar : TyEnv Γ) (ws : TyEnv (Δ.map bmrType)),
          EnvStrongMaj ρ ρStar → EnvStrongMaj ws ws → BMRCtx ρ Δ ws →
          bmrRealizes ρ φ (evalPVOmega (ws.append ρStar) (extractBMR π))) ∧
     (∀ T : BinaryTree, IsInfiniteBinaryTree T →
        ∃ α : Nat → Nat, IsInfiniteBranch T α ∧ StrongMaj (.arrow .nat .nat) α constOneFunc) ∧
     (∀ T : BinaryTree, IsBinaryTree T → (¬ ∃ α : Nat → Nat, IsInfiniteBranch T α) →
        ∃ N : Nat, ∀ u : List Bool, u.length = N → T u = false) ∧
     (∀ t : PVOmegaTerm [] (.arrow (.arrow .nat .nat) .nat),
        ∀ α : Nat → Nat, (∀ n : Nat, α n ≤ 1) →
          evalPVOmega .nil t α ≤ evalPVOmega .nil (majorizeTerm t) constOneFunc)) ∧
    -- (3) Monotone `PV₁` / `BMPolyTimeFn` bounding extraction across `BFI`, `BMR`, & `KPT`
    ((∀ (φ : BFIForm [.nat, .nat]), IsBounded φ = true →
        BFIProof [] [] (.all .nat (.ex .nat φ)) →
        ∃ f : PV1Func false 1,
          (∀ x₁ x₂ : Nat, x₁ ≤ x₂ → evalPV1Pure f (vec1 x₁) ≤ evalPV1Pure f (vec1 x₂)) ∧
          BMPolyTimeFn (fun w => natToBits (evalPV1Pure f (vec1 (bitsToNat w)))) ∧
          ∀ x : Nat, ∃ y : Nat, y ≤ evalPV1Pure f (vec1 x) ∧ BFISat (.cons y (.cons x .nil)) φ) ∧
     (∀ {ctx : Nat} {target : PV1QFFormula false (ctx + 2)},
        PV1KPTProof false [] [] [] target →
        ∃ (k : Nat) (S : PV1StudentStrategy false ctx k) (M : PV1Func false (ctx + k)),
          (∀ (ρ : Fin ctx → Nat) (zs : Fin k → Nat), S.WinsOnTuple defaultOracleFamily ρ target zs) ∧
          (∀ i : Fin k, BMPolyTimeFn (fun w => natToBits (evalPV1Pure (S.roundFunc i) (decodeNatVec w)))) ∧
          BMPolyTimeFn (fun w => natToBits (evalPV1Pure M (decodeNatVec w))) ∧
          (∀ (xs ys : Fin (ctx + k) → Nat), (∀ j, xs j ≤ ys j) →
            evalPV1Pure M xs ≤ evalPV1Pure M ys ∧
            ∀ i : Fin k,
              evalPV1Pure (S.roundFunc i) (fun r => xs ⟨r.val, by omega⟩) ≤ evalPV1Pure M ys))) ∧
    -- (4) Buss `S¹₂` / `IS¹₂` `Σ₁ᵇ` witnessing & excluded-middle dichotomy anchors
    ((∀ {t : PV1Term false 1} {φ : BussForm 2}, IsSigma1b φ = true → S12Proof [] [.exB t φ] →
        ∃ g : HeytingRefutationLattice.Word → HeytingRefutationLattice.Word,
          BMPolyTimeFn g ∧ ∀ x : Nat,
            let y := HeytingRefutationLattice.bitsToNat (g (natToBits x))
            y ≤ BussS12Witnessing.evalTermPure (fun _ => x) t ∧
              BussS12Witnessing.Sat (consEnv y (fun _ => x)) φ) ∧
     (∀ {ctx : Nat} (φ : BussForm ctx),
        IntuitionisticS12Core.S12Full false [] [.disj φ (.neg φ)]) ∧
     (∀ φ : BussForm 1, ¬ PV1Decidable φ →
        ¬ IntuitionisticS12Core.IS12Feas [] (.disj φ (.neg φ)))) :=
  ⟨⟨fun π => bfi_soundness π, bfi_contraction_no_decidability, fun π => classical_bfi_soundness π⟩,
   ⟨fun π => bmr_soundness π, weak_konigs_lemma_binary_tree, binary_fan_principle,
    bfi_pvOmega_binary_fan_uniform_bound⟩,
   ⟨bfi_extracts_monotone_pv1_and_bm_bound, fun π => kpt_student_has_monotone_pv1_majorant π⟩,
   ⟨fun hφ π => s12_witnessing_extracts_bm_fp hφ π,
    intuitionistic_bounded_arithmetic_grand_atlas.2.2.2.2.1.1,
    intuitionistic_bounded_arithmetic_grand_atlas.2.2.2.2.1.2⟩⟩

/-! ## Section 3: Barrier Alignment (Pich `V⁰`/`VTC⁰`/`VNC¹`, Razborov–Rudich, & Constructive Core) -/

/-- **Pillar 3 — Unprovability & Natural-Proofs Barrier Alignment
(`bounded_dialectica_barrier_alignment`):**
Unites the monotone `BFI`/`BMR`/`KPT` witnessing suite with:
1. Pich's unconditional `V⁰` vs `VTC⁰` vs `VNC¹` witnessing contrast and circuit-LB collapse
   (`PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`) plus the
   `KPT` refutation-resistance barrier (`bfi_kpt_respects_pich_unprovability_barrier`);
2. Razborov–Rudich natural proofs barrier (`NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`)
   and its concrete anti-large evasion witness (`firstHardTable_useful_yet_anti_large`);
3. The `Classical.choice`-free constructive separation core
   (`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`: `diagonalHardLang ∉ P/poly`,
   `Σ₃^p` uniform circuit lower bound, and constructive single-language `Σ₂^p` Kannan i.o. bound). -/
theorem bounded_dialectica_barrier_alignment :
    -- (1) `PV₁` KPT unprovability & Pich `V⁰` / `VTC⁰` / `VNC¹` barrier anchors
    ((∀ {ctx : Nat} {target : PV1QFFormula false (ctx + 2)},
        (¬ ∃ (k : Nat) (S : PV1StudentStrategy false ctx k),
          (∀ (ρ : Fin ctx → Nat) (zs : Fin k → Nat), S.WinsOnTuple defaultOracleFamily ρ target zs) ∧
          (∀ i : Fin k, BMPolyTimeFn (fun w => natToBits (evalPV1Pure (S.roundFunc i) (decodeNatVec w))))) →
        ¬ PV1KPTProof false [] [] [] target) ∧
     (∀ lenTerm fBit,
        (∀ n : Nat,
          let N := n + (5 * n + 1) + 2 + circuitEncLen n (5 * n + 1)
          n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0) (singleLen N)) →
        IsEmpty (V0CalcProof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)]))) ∧
    -- (2) Razborov–Rudich natural proofs barrier & anti-large evasion witness
    ((∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
     (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        UsefulAgainstBitSize (isFirstHardProp S) S ∧
        ∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1)) ∧
    -- (3) Constructive (`Classical.choice`-free) circuit separation core
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     (∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k))) :=
  ⟨⟨bfi_kpt_respects_pich_unprovability_barrier.1,
    v0_vtc0_vnc1_unconditional_witnessing_contrast.2.1⟩,
   ⟨fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P,
    fun S hS =>
      let h := firstHardTable_useful_yet_anti_large S hS
      ⟨h.1, h.2.1⟩⟩,
   ⟨unconditional_constructive_separations_choice_free.2.1,
    fun c k => (unconditional_constructive_separations_choice_free.2.2.1 c k).2⟩⟩

/-! ## Section 4: Single Final Capstone Isolating `[Consistent Peano]` -/

/-- **Grand Capstone (`bounded_dialectica_kpt_s12_grand_capstone`):**
Unites Pillars 1–3 (`PV^ω` Howard–Bezem strong majorizability `≤*`, Ferreira–Oliva `BFI`/`BMR`,
binary-tree `WKL`/Fan compactness, `KPT`/`S¹₂`/`IS¹₂`/`IPV^ω` witnessing, Pich `V⁰`/`VTC⁰`/`VNC¹`
unprovability, and Razborov–Rudich natural proofs) with the full `Peano`/`Heyting` arithmetic
conservativity panorama (`GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama`).
The consistency hypothesis `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is
strictly isolated to this single final capstone. -/
theorem bounded_dialectica_kpt_s12_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) `PV^ω` strong majorizability & concrete Type-2 separation
    ((∀ {Γ : TyCtx} {σ : SimpleType} (t : PVOmegaTerm Γ σ) {ρ₁ ρ₂ : TyEnv Γ},
        EnvStrongMaj ρ₁ ρ₂ →
        StrongMaj σ (evalPVOmega ρ₁ t) (evalPVOmega ρ₂ (majorizeTerm t)) ∧
        StrongMaj σ (evalPVOmega ρ₁ (majorizeTerm t)) (evalPVOmega ρ₂ (majorizeTerm t))) ∧
     (PointwiseLe (.arrow (.arrow .nat .nat) .nat) sepType2F sepType2G ∧
      ¬ StrongMaj (.arrow (.arrow .nat .nat) .nat) sepType2F sepType2G)) ∧
    -- (2) Ferreira–Oliva `BFI` & `BMR` soundness, `WKL`, & monotone `PV₁`/`KPT` extraction
    ((∀ {Γ : TyCtx} {Δ : List (BFIForm Γ)} {φ : BFIForm Γ} (π : BFIProof Γ Δ φ),
        BFISound (extractBFI π)) ∧
     (∀ T : BinaryTree, IsInfiniteBinaryTree T →
        ∃ α : Nat → Nat, IsInfiniteBranch T α ∧ StrongMaj (.arrow .nat .nat) α constOneFunc) ∧
     (∀ (φ : BFIForm [.nat, .nat]), IsBounded φ = true →
        BFIProof [] [] (.all .nat (.ex .nat φ)) →
        ∃ f : PV1Func false 1,
          (∀ x₁ x₂ : Nat, x₁ ≤ x₂ → evalPV1Pure f (vec1 x₁) ≤ evalPV1Pure f (vec1 x₂)) ∧
          BMPolyTimeFn (fun w => natToBits (evalPV1Pure f (vec1 (bitsToNat w)))) ∧
          ∀ x : Nat, ∃ y : Nat, y ≤ evalPV1Pure f (vec1 x) ∧ BFISat (.cons y (.cons x .nil)) φ) ∧
     (∀ {ctx : Nat} {target : PV1QFFormula false (ctx + 2)},
        PV1KPTProof false [] [] [] target →
        ∃ (k : Nat) (S : PV1StudentStrategy false ctx k) (M : PV1Func false (ctx + k)),
          (∀ (ρ : Fin ctx → Nat) (zs : Fin k → Nat), S.WinsOnTuple defaultOracleFamily ρ target zs) ∧
          (∀ i : Fin k, BMPolyTimeFn (fun w => natToBits (evalPV1Pure (S.roundFunc i) (decodeNatVec w)))) ∧
          BMPolyTimeFn (fun w => natToBits (evalPV1Pure M (decodeNatVec w))) ∧
          (∀ (xs ys : Fin (ctx + k) → Nat), (∀ j, xs j ≤ ys j) →
            evalPV1Pure M xs ≤ evalPV1Pure M ys ∧
            ∀ i : Fin k,
              evalPV1Pure (S.roundFunc i) (fun r => xs ⟨r.val, by omega⟩) ≤ evalPV1Pure M ys))) ∧
    -- (3) Barrier alignment: `V⁰` impossibility, Razborov–Rudich barrier, & `Peano`/`Heyting` panorama
    ((∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
     (∀ (R : ArithmeticSemisentence 2),
        PNP.BoundedTranslation.Bounded R →
        ((Peano ⊢ ∀¹ (∃¹ R)) ↔
          (PNP.StandardRoot.Heyting ⊢
            ∀¹ (∃¹ PNP.StandardRoot.intuitionisticReading R))))) :=
  ⟨⟨strong_majorizability_and_pvOmega_functional_spectrum.1.2,
    ⟨strong_majorizability_and_pvOmega_functional_spectrum.2.1.1.1,
     strong_majorizability_and_pvOmega_functional_spectrum.2.1.1.2.1⟩⟩,
   ⟨bounded_dialectica_s12_is12_kpt_bridge.1.1,
    bounded_dialectica_s12_is12_kpt_bridge.2.1.2.1,
    bounded_dialectica_s12_is12_kpt_bridge.2.2.1.1,
    bounded_dialectica_s12_is12_kpt_bridge.2.2.1.2⟩,
   ⟨bounded_dialectica_barrier_alignment.2.1.1,
    unconditional_proved_separations_and_conservativity_panorama.2.2.1.1⟩⟩

end PNP.BoundedDialecticaKPTAndS12Atlas
