/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CSPProofComplexityCore
import PNP.BoundedWidthCSPResolutionAndSA
import PNP.MaltsevLinearCSPSeparations
import PNP.OneInThreeSATAllFieldLowerBounds

/-!
# Atserias–Ochremiak CSP Proof-Complexity Classification Dichotomy Atlas

This capstone module unites the finite-domain constraint proof-complexity theory of Albert
Atserias and Joanna Ochremiak (*LICS* 2018 / *ACM Trans. Comput. Logic* 20(1):Article 1, 2019,
*"Proof Complexity Meets Algebra"*), Víctor Dalmau and Justin Pearson (1999), and Bulatov–Zhuk
(2017/2020) / Schaefer (1978) across our formalization:

1. **Tier 1 — Bounded-Width Templates (`Semilattice` / `Majority`):**
   - Every finite-domain `CSP(Γ)` (`0 < d`) admitting a semilattice polymorphism (exemplified by
     `horn3Template`) or a majority polymorphism (exemplified by `twoSatTemplate`) is decided by
     constant-level `k`-consistency and admits constant-width polynomial-size `DAGRes` and
     constant-degree polynomial-size `SA` refutations (`semilattice_csp_unit_prop_poly_dagRes`,
     `majority_csp_has_width3_poly_dagRes_and_sa`, `csp_kConsistency_duality`).

2. **Tier 2 — Affine / Maltsev Templates (`LIN_2` & `LIN_3`):**
   - `linTemplate p k` admits the Maltsev polymorphism `x - y + z (mod p)` (`linTemplate_has_maltsev`)
     and no semilattice, majority, or near-unanimity polymorphism (`linTemplate_no_nearUnanimity`).
   - Every unsatisfiable `CSP(linTemplate p k)` (`p` prime) admits a constant-degree linear-size
     `PC_{𝔽_p}` refutation (`lin_p_poly_pc_over_fp`) and linear-size `Res(⊕)` refutation for `p = 2`
     (`expanderMod2CNF_resXor_linear`), while `expanderMod2CSP` and `expanderMod3CSP` require
     `2^{Ω(n)}` refutations in `DAGRes`, `SA`, `SoS`, and `PC_F`/`PCR_F`/`AlgNS_F` whenever
     `char(F) ≠ p` (`lin2_lin3_exp_dagRes_sa_sos_pc_lb`, `pcr_prime_field_incomparability`).

3. **Tier 3 — `NP`-Complete Boolean Templates (`1-in-3 SAT` & `3-SAT`):**
   - Exhibits the explicit primitive-positive definition chain
     `linTemplate 2 3 ≤_{pp} oneInThreeTemplate ≤_{pp} threeSatTemplate`
     (`oneInThree_ppDefines_lin2`, `threeSat_ppDefines_oneInThree`), excluding semilattice,
     majority, Maltsev, and all `k`-ary near-unanimity polymorphisms (`threeSatTemplate_no_majority_no_maltsev`).
   - Establishes universal `2^{Ω(n)}` lower bounds on `oneInThreeExpanderCSP n` simultaneously across
     `DAGRes`, `SA`, `SoS`, and `PCR_F`/`PC_F`/`AlgNS_F` over **every** field `F`
     (`oneInThreeExpanderCSP_all_systems_all_fields_exp_lb`).

4. **Algebraic Invariance (`pp`-Definition Transfer):**
   - Every primitive-positive definition `D : PPDefTemplate Γ₁ Γ₂` preserves polymorphisms
     (`ppDef_preserves_polymorphism`), equi-unsatisfiability (`ppReduce_unsat_iff`), and polynomial-size
     constant-overhead `DAGRes` refutability (`pp_def_poly_dagRes_transfer`).

## Prior-Art Context

Constructively complements `cslib-community/cslib-frontier` (`Logics/Polymorphism.lean`,
`Logics/Polymorphism/BooleanClone.lean`, and
`Logics/Propositional/CSP/PrimitivePositive/Polymorphism.lean`) and synthesizes
`PNP.CSPProofComplexityCore`, `PNP.BoundedWidthCSPResolutionAndSA`,
`PNP.MaltsevLinearCSPSeparationsCore`, `PNP.MaltsevLinearCSPLowerBounds`,
`PNP.MaltsevLinearCSPSeparations`, and `PNP.OneInThreeSATAllFieldLowerBounds`.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

namespace PNP.CSPProofComplexityDichotomyAtlas

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP (PSimulates)
open PNP.SheraliAdamsCore hiding litPoly clausePoly
open PNP.SumOfSquaresCoreAndDuality
open PNP.AtseriasHakoniemiSizeDegree
open PNP.ExpanderSoSLowerBounds
open PNP.AlgebraicProofCore (clausePoly AlgNSRefutation PCProof PCRProof pcrCNFSystem pcCNFSystem
  algNSCNFSystem)
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality
open PNP.BerkholzResolutionWidthHardness
open PNP.ResolutionWidthGameAndSAAtlas
open PNP.BoundaryExpanderKCNFCore (expanderMod2CNF)
open PNP.AlekhnovichRazborovExpanderPC (PIncomparable)
open PNP.ExpanderCNFProofComplexityAtlas
open PNP.CSPProofComplexityCore
open PNP.BoundedWidthCSPResolutionAndSA
open PNP.MaltsevLinearCSPSeparationsCore
open PNP.MaltsevLinearCSPLowerBounds hiding lin2_lin3_exp_dagRes_sa_sos_pc_lb
open PNP.MaltsevLinearCSPSeparations
open PNP.OneInThreeSATAllFieldLowerBounds

/-! ## Section 1: Primitive-Positive Definition of `1-in-3 SAT` in `3-SAT` -/

private def threeSatForb (a b c : Fin 2) : RelSymbol 2 where
  arity := 3
  holds := fun t => decide (t 0 ≠ a ∨ t 1 ≠ b ∨ t 2 ≠ c)

private theorem threeSatForb_mem (a b c : Fin 2) : threeSatForb a b c ∈ threeSatTemplate.rels := by
  dsimp only [threeSatTemplate, threeSatForb]
  refine List.mem_map.mpr ⟨fun i : Fin 3 =>
    match i.val with
    | 0 => a
    | 1 => b
    | _ => c, mem_allFinTuples _, ?_⟩
  congr 1

private def threeSatForbCon (a b c : Fin 2) : CSPConstraint threeSatTemplate (3 + 0) where
  rel := threeSatForb a b c
  rel_mem := threeSatForb_mem a b c
  scope := id

private theorem threeSatForbCon_satisfiedBy (a b c : Fin 2) (φ : Fin 3 → Fin 2) :
    (threeSatForbCon a b c).satisfiedBy φ = true ↔ (φ 0 ≠ a ∨ φ 1 ≠ b ∨ φ 2 ≠ c) := by
  dsimp only [CSPConstraint.satisfiedBy, threeSatForbCon, threeSatForb]
  simp only [decide_eq_true_eq]
  rfl

private def oneInThreeInThreeSatInst : CSPInstance threeSatTemplate (3 + 0) where
  constraints :=
    [ threeSatForbCon fin2Zero fin2Zero fin2Zero,
      threeSatForbCon fin2Zero fin2One fin2One,
      threeSatForbCon fin2One fin2Zero fin2One,
      threeSatForbCon fin2One fin2One fin2Zero,
      threeSatForbCon fin2One fin2One fin2One ]

private theorem oneInThreeInThreeSat_spec (x : Fin 3 → Fin 2) :
    oneInThreeRel.holds x = true ↔
    ∃ y : Fin 0 → Fin 2, oneInThreeInThreeSatInst.eval (finAppend x y) = true := by
  have hx_eq : finAppend x (Fin.elim0 : Fin 0 → Fin 2) = x := funext fun t => by
    dsimp only [finAppend]; simp
  have hfin2 : ∀ z : Fin 2, z = fin2Zero ∨ z = fin2One := fun z => by
    fin_cases z <;> simp [fin2Zero, fin2One]
  have h0 := hfin2 (x 0)
  have h1 := hfin2 (x 1)
  have h2 := hfin2 (x 2)
  constructor
  · intro hholds
    refine ⟨Fin.elim0, (CSPInstance.eval_eq_true_iff _ _).mpr fun con hcon => ?_⟩
    rw [hx_eq]
    dsimp only [oneInThreeInThreeSatInst] at hcon
    dsimp only [oneInThreeRel] at hholds
    simp only [decide_eq_true_eq] at hholds
    rcases List.mem_cons.mp hcon with rfl | hcon
    · rw [threeSatForbCon_satisfiedBy]
      rcases h0 with hx0 | hx0 <;> rcases h1 with hx1 | hx1 <;> rcases h2 with hx2 | hx2 <;>
        simp_all [fin2Zero, fin2One]
    · rcases List.mem_cons.mp hcon with rfl | hcon
      · rw [threeSatForbCon_satisfiedBy]
        rcases h0 with hx0 | hx0 <;> rcases h1 with hx1 | hx1 <;> rcases h2 with hx2 | hx2 <;>
          simp_all [fin2Zero, fin2One]
      · rcases List.mem_cons.mp hcon with rfl | hcon
        · rw [threeSatForbCon_satisfiedBy]
          rcases h0 with hx0 | hx0 <;> rcases h1 with hx1 | hx1 <;> rcases h2 with hx2 | hx2 <;>
            simp_all [fin2Zero, fin2One]
        · rcases List.mem_cons.mp hcon with rfl | hcon
          · rw [threeSatForbCon_satisfiedBy]
            rcases h0 with hx0 | hx0 <;> rcases h1 with hx1 | hx1 <;> rcases h2 with hx2 | hx2 <;>
              simp_all [fin2Zero, fin2One]
          · rcases List.mem_singleton.mp hcon with rfl
            rw [threeSatForbCon_satisfiedBy]
            rcases h0 with hx0 | hx0 <;> rcases h1 with hx1 | hx1 <;> rcases h2 with hx2 | hx2 <;>
              simp_all [fin2Zero, fin2One]
  · rintro ⟨y, heval⟩
    have hy0 : y = Fin.elim0 := funext fun j => Fin.elim0 j
    rw [hy0] at heval
    rw [hx_eq] at heval
    have hall := (CSPInstance.eval_eq_true_iff _ _).mp heval
    have c0 := (threeSatForbCon_satisfiedBy fin2Zero fin2Zero fin2Zero x).mp
      (hall _ List.mem_cons_self)
    have c1 := (threeSatForbCon_satisfiedBy fin2Zero fin2One fin2One x).mp
      (hall _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have c2 := (threeSatForbCon_satisfiedBy fin2One fin2Zero fin2One x).mp
      (hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have c3 := (threeSatForbCon_satisfiedBy fin2One fin2One fin2Zero x).mp
      (hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    have c4 := (threeSatForbCon_satisfiedBy fin2One fin2One fin2One x).mp
      (hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    dsimp only [oneInThreeRel]
    simp only [decide_eq_true_eq]
    rcases h0 with hx0 | hx0 <;> rcases h1 with hx1 | hx1 <;> rcases h2 with hx2 | hx2 <;>
      simp_all [fin2Zero, fin2One]

private def ppDefOneInThreeInThreeSat : PPDef threeSatTemplate oneInThreeRel where
  exCount := 0
  body := oneInThreeInThreeSatInst
  spec := fun x => oneInThreeInThreeSat_spec x

/-- **Primitive-Positive Definition of `1-in-3 SAT` in `3-SAT` (`threeSat_ppDefines_oneInThree`):**
`threeSatTemplate` `pp`-defines `oneInThreeTemplate` with `0` auxiliary existential variables
and `5` forbidden-tuple `3`-clauses. -/
noncomputable def threeSat_ppDefines_oneInThree :
    PPDefTemplate oneInThreeTemplate threeSatTemplate := by
  classical
  exact
    { defOf := fun R hR =>
        if h : R = oneInThreeRel then h ▸ ppDefOneInThreeInThreeSat
        else absurd (List.mem_singleton.mp hR) h
      maxExCount := 0
      exCount_le := fun R hR => by
        obtain rfl := List.mem_singleton.mp hR
        rw [dite_eq_left_of_eq_true (eq_true rfl)]
        exact Nat.le_refl 0
      maxBodyLen := 5
      bodyLen_le := fun R hR => by
        obtain rfl := List.mem_singleton.mp hR
        rw [dite_eq_left_of_eq_true (eq_true rfl)]
        exact Nat.le_refl 5 }

/-- **`3-SAT` Admits No Semilattice, Majority, Near-Unanimity, or Maltsev Polymorphism
(`threeSatTemplate_no_majority_no_maltsev`):** excludes every bounded-width and affine-Maltsev
clone condition on `threeSatTemplate`, including `k`-ary near-unanimity for all `k`. -/
theorem threeSatTemplate_no_majority_no_maltsev :
    ¬ HasSemilattice threeSatTemplate ∧
    ¬ HasMajority threeSatTemplate ∧
    ¬ HasMaltsev threeSatTemplate ∧
    ∀ k : Nat, ¬ HasNearUnanimity k threeSatTemplate := by
  refine ⟨threeSatTemplate_no_semilattice, threeSatTemplate_no_majority,
    threeSatTemplate_no_maltsev, fun k ⟨f, hnu, hpoly⟩ => ?_⟩
  exact oneInThreeTemplate_no_majority_no_maltsev.2.2.2 k
    ⟨f, hnu, ppDef_preserves_polymorphism threeSat_ppDefines_oneInThree hpoly⟩

/-! ## Section 2: Unified Atserias–Ochremiak CSP Proof-Complexity Dichotomy Atlas -/

/-- **Atserias–Ochremiak (`LICS` 2018 / `ToCL` 2019) `CSP(Γ)` Proof-Complexity Classification
Dichotomy Atlas (`csp_proof_complexity_dichotomy_atlas`):**
Simultaneously certifies all four pillars of the finite-domain CSP proof-complexity hierarchy:
1. **Tier 1 (Bounded Width — Semilattice & Majority Templates):**
   - Arbitrary finite-domain semilattice templates (`0 < d`, `HasSemilattice Γ`), instantiated on
     `horn3Template` and Horn `3`-CNFs, admit empty `max 1 Γ.maxArity`-consistency,
     constant-width polynomial-size `DAGRes` refutations, and constant-degree polynomial-size `SA`
     refutations.
   - Arbitrary finite-domain majority templates (`0 < d`, `HasMajority Γ`), instantiated on
     `twoSatTemplate`, admit empty `max 3 Γ.maxArity`-consistency, constant-width polynomial-size
     `DAGRes` refutations, and constant-degree polynomial-size `SA` refutations, backed by the
     exact `(k+1)`-consistency ↔ narrow `DAGRes` ↔ pebble game ↔ `SA` duality.
2. **Tier 2 (Affine / Maltsev Templates — `LIN_2` & `LIN_3`):**
   - Every `linTemplate p k` admits the Maltsev polymorphism `x - y + z (mod p)` and (for
     `2 ≤ p`, `3 ≤ k`) admits no semilattice, majority, or `k'`-ary near-unanimity polymorphism.
   - Every unsatisfiable `CSP(linTemplate p k)` over prime `p` has constant-degree polynomial-size
     `PC_{𝔽_p}` refutations (and linear-size `Res(⊕)` refutations on `expanderMod2CNF`), whereas
     `expanderMod2CSP n` and `expanderMod3CSP n` require `2^{Ω(n)}` refutations in `DAGRes`, `SA`,
     `SoS`, `PCR_F`, `PC_F`, and `AlgNS_F` over every field `F` of characteristic `≠ p`, yielding
     prime-field `PCR`, `PC`, and `AlgNS` incomparability.
3. **Tier 3 (`NP`-Complete Templates — `1-in-3 SAT` & `3-SAT`):**
   - Explicit primitive-positive reduction chain
     `linTemplate 2 3 ≤_{pp} oneInThreeTemplate ≤_{pp} threeSatTemplate`, excluding semilattice,
     majority, Maltsev, and all `k`-ary near-unanimity polymorphisms on both `oneInThreeTemplate`
     and `threeSatTemplate`.
   - Universal `2^{Ω(n)}` lower bounds on `oneInThreeExpanderCSP n` simultaneously across `DAGRes`,
     `SA`, `SoS`, and `PCR_F` / `PC_F` / `AlgNS_F` for **every** field `F`, alongside the uniform
     equisatisfiable CNF-to-`1-in-3` gadget compiler `cnfToOneInThreeCSP`.
4. **Algebraic Invariance (`pp`-Definition Transfer):**
   - Any `PPDefTemplate Γ₁ Γ₂` (`0 < d`) preserves polymorphisms, equi-unsatisfiability, and
     polynomial-size constant-overhead `DAGRes` refutations. -/
theorem csp_proof_complexity_dichotomy_atlas :
    -- Tier 1a: General Semilattice & Horn-3 Bounded-Width DAGRes + SA
    ((∀ {d n : Nat} {Γ : RelTemplate d} (_hd : 0 < d) (_hsl : HasSemilattice Γ)
        (I : CSPInstance Γ n) (_hunsat : CSPUnsat I),
        let p := max 1 Γ.maxArity
        let K := p * d - 1
        let W := max K (max d (max 2 Γ.maxArity))
        IsEmpty (CSPKConsistency I p) ∧
        HasNarrowWidthRefutation (cspToCNF I) K ∧
        SpoilerWinsPebbleGame (cspToCNF I) (p * d) ∧
        (∃ π : DAGResProof (cspToCNF I),
          narrowWidth π ≤ K ∧ π.width ≤ W ∧
          π.size ≤ (cspToCNF I).length + (2 * (n * d + 1)) ^ K + 1) ∧
        (∃ σ : SAProof (cspToCNF I),
          σ.denom = 1 ∧ σ.degree ≤ W + 1 ∧
          σ.termCount ≤ (4 * (n * d) + 3) *
            ((cspToCNF I).length + 2 ^ K * binomLe (n * d) K + 1))) ∧
      HasSemilattice horn3Template ∧
      ¬ HasMajority horn3Template ∧
      ¬ HasMaltsev horn3Template ∧
      (∀ {n : Nat} (I : CSPInstance horn3Template n), CSPUnsat I →
        IsEmpty (CSPKConsistency I 3) ∧
        HasNarrowWidthRefutation (cspToCNF I) 5 ∧
        (∃ π : DAGResProof (cspToCNF I),
          narrowWidth π ≤ 5 ∧ π.width ≤ 5 ∧
          π.size ≤ (cspToCNF I).length + (2 * (n * 2 + 1)) ^ 5 + 1) ∧
        (∃ σ : SAProof (cspToCNF I),
          σ.denom = 1 ∧ σ.degree ≤ 6 ∧
          σ.termCount ≤ (4 * (n * 2) + 3) *
            ((cspToCNF I).length + 2 ^ 5 * binomLe (n * 2) 5 + 1))) ∧
      (∀ {n : Nat} {F : CNF n}, IsHornCNF F = true → cnfWidth F ≤ 3 → F.Unsatisfiable →
        HasNarrowWidthRefutation F 2 ∧
        (∃ π : DAGResProof F,
          narrowWidth π ≤ 2 ∧ π.width ≤ 3 ∧ π.size ≤ F.length + (2 * (n + 1)) ^ 2 + 1) ∧
        (∃ σ : SAProof F,
          σ.denom = 1 ∧ σ.degree ≤ 4 ∧
          σ.termCount ≤ (4 * n + 3) * (F.length + 2 ^ 2 * binomLe n 2 + 1)))) ∧
    -- Tier 1b: General Majority & 2-SAT Bounded-Width DAGRes + SA
    ((∀ {d n : Nat} {Γ : RelTemplate d} (_hd : 0 < d) (_hmaj : HasMajority Γ)
        (I : CSPInstance Γ n) (_hunsat : CSPUnsat I),
        let p := max 3 Γ.maxArity
        let K := p * d - 1
        let W := max K (max d (max 2 Γ.maxArity))
        IsEmpty (CSPKConsistency I p) ∧
        HasNarrowWidthRefutation (cspToCNF I) K ∧
        SpoilerWinsPebbleGame (cspToCNF I) (p * d) ∧
        (∃ π : DAGResProof (cspToCNF I),
          narrowWidth π ≤ K ∧ π.width ≤ W ∧
          π.size ≤ (cspToCNF I).length + (2 * (n * d + 1)) ^ K + 1) ∧
        (∃ σ : SAProof (cspToCNF I),
          σ.denom = 1 ∧ σ.degree ≤ W + 1 ∧
          σ.termCount ≤ (4 * (n * d) + 3) *
            ((cspToCNF I).length + 2 ^ K * binomLe (n * d) K + 1))) ∧
      HasMajority twoSatTemplate ∧
      (∀ {n : Nat} (I : CSPInstance twoSatTemplate n), CSPUnsat I →
        IsEmpty (CSPKConsistency I 3) ∧
        HasNarrowWidthRefutation (cspToCNF I) 5 ∧
        (∃ π : DAGResProof (cspToCNF I),
          narrowWidth π ≤ 5 ∧ π.width ≤ 5 ∧
          π.size ≤ (cspToCNF I).length + (2 * (n * 2 + 1)) ^ 5 + 1) ∧
        (∃ σ : SAProof (cspToCNF I),
          σ.denom = 1 ∧ σ.degree ≤ 6 ∧
          σ.termCount ≤ (4 * (n * 2) + 3) *
            ((cspToCNF I).length + 2 ^ 5 * binomLe (n * 2) 5 + 1)))) ∧
    -- Tier 2: Affine / Maltsev CSP(LIN_p) Separations (PC_{F_p} + Res(xor) vs. exp LBs)
    ((∀ {p k : Nat}, 0 < p → HasMaltsev (linTemplate p k)) ∧
      (∀ {p k : Nat}, 2 ≤ p → 3 ≤ k →
        ¬ HasSemilattice (linTemplate p k) ∧
        ¬ HasMajority (linTemplate p k) ∧
        ∀ m : Nat, ¬ HasNearUnanimity m (linTemplate p k)) ∧
      (∀ {p k n : Nat}, Nat.Prime p → ∀ I : CSPInstance (linTemplate p k) n, CSPUnsat I →
        ∃ π : PCProof (ZMod p) ((cspToCNF I).map (clausePoly (ZMod p))),
          π.deg ≤ max p (k + 2) ∧
          π.size ≤ I.constraints.length * ((4 * p + 8) ^ (2 * k + 8) * 8 ^ (p + 2) + 4 * (n * p + 1)) + 2) ∧
      (∀ n : Nat, 1 ≤ n →
        ∃ π : ParityExtendedResProof (expanderMod2CNF n), π.size ≤ 4 * n + 1) ∧
      (∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
        CSPUnsat (expanderMod2CSP n) ∧
        CSPUnsat (expanderMod3CSP n) ∧
        (∀ π : DAGResProof (cspToCNF (expanderMod2CSP n)), n / C < π.width ∧ 2 ^ (n / C) ≤ π.size) ∧
        (∀ π : SAProof (cspToCNF (expanderMod2CSP n)),
          n / C < π.degree ∧ 2 ^ (n / C) ≤ π.termCount ∧ 2 ^ (n / C) ≤ π.size) ∧
        (∀ π : SoSProof (cspToCNF (expanderMod2CSP n)),
          n / C < π.degree ∧ 2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
        (∀ (F : Type) [Field F], (2 : F) ≠ 0 →
          ∀ π : PCRProof F (cspToCNF (expanderMod2CSP n)), n / C < π.deg ∧ 2 ^ (n / C) ≤ π.size) ∧
        (∀ π : DAGResProof (cspToCNF (expanderMod3CSP n)), n / C < π.width ∧ 2 ^ (n / C) ≤ π.size) ∧
        (∀ π : SAProof (cspToCNF (expanderMod3CSP n)),
          n / C < π.degree ∧ 2 ^ (n / C) ≤ π.termCount ∧ 2 ^ (n / C) ≤ π.size) ∧
        (∀ π : SoSProof (cspToCNF (expanderMod3CSP n)),
          n / C < π.degree ∧ 2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
        (∀ (F : Type) [Field F], (3 : F) ≠ 0 →
          ∀ π : PCRProof F (cspToCNF (expanderMod3CSP n)), n / C < π.deg ∧ 2 ^ (n / C) ≤ π.size)) ∧
      PIncomparable (pcrCNFSystem (ZMod 2)) (pcrCNFSystem (ZMod 3)) ∧
      PIncomparable (pcCNFSystem (ZMod 2)) (pcCNFSystem (ZMod 3)) ∧
      PIncomparable (algNSCNFSystem (ZMod 2)) (algNSCNFSystem (ZMod 3))) ∧
    -- Tier 3: NP-Complete 1-in-3 SAT & 3-SAT + Universal All-Field Expander Lower Bounds
    ((Nonempty (PPDefTemplate (linTemplate 2 3) oneInThreeTemplate) ∧
        Nonempty (PPDefTemplate oneInThreeTemplate threeSatTemplate)) ∧
      (¬ HasSemilattice oneInThreeTemplate ∧ ¬ HasMajority oneInThreeTemplate ∧
        ¬ HasMaltsev oneInThreeTemplate ∧ ∀ k : Nat, ¬ HasNearUnanimity k oneInThreeTemplate) ∧
      (¬ HasSemilattice threeSatTemplate ∧ ¬ HasMajority threeSatTemplate ∧
        ¬ HasMaltsev threeSatTemplate ∧ ∀ k : Nat, ¬ HasNearUnanimity k threeSatTemplate) ∧
      (∀ {M : Nat} (F : CNF M), F.Unsatisfiable ↔ CSPUnsat (cnfToOneInThreeCSP F)) ∧
      ((∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
        CSPUnsat (oneInThreeExpanderCSP n) ∧
        (∀ p : Nat, 1 ≤ p → p * 2 + 5 ≤ n / C →
          Nonempty (CSPKConsistency (oneInThreeExpanderCSP n) p)) ∧
        (∀ π : DAGResProof (cspToCNF (oneInThreeExpanderCSP n)),
          n / C < π.width ∧ 2 ^ (n / C) ≤ π.size) ∧
        (∀ π : SAProof (cspToCNF (oneInThreeExpanderCSP n)),
          n / C < π.degree ∧ 2 ^ (n / C) ≤ π.termCount ∧ 2 ^ (n / C) ≤ π.size) ∧
        (∀ π : SoSProof (cspToCNF (oneInThreeExpanderCSP n)),
          n / C < π.degree ∧ 2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
        (∀ (F : Type) [Field F] (π : PCRProof F (cspToCNF (oneInThreeExpanderCSP n))),
          n / C < π.deg ∧ 2 ^ (n / C) ≤ π.size)) ∧
      (∀ (F : Type) [Field F], ∃ C_F : Nat, 1 ≤ C_F ∧ ∀ n : Nat, C_F ≤ n →
        (∀ π : PCProof F ((cspToCNF (oneInThreeExpanderCSP n)).map (clausePoly F)),
          2 ^ (n / C_F) ≤ π.size) ∧
        (∀ π : AlgNSRefutation F ((cspToCNF (oneInThreeExpanderCSP n)).map (clausePoly F)),
          2 ^ (n / C_F) ≤ π.size)))) ∧
    -- Algebraic Invariance: pp-Definitions Preserve Polymorphisms, Unsat, & Poly DAGRes
    (∀ {d n : Nat} {Γ₁ Γ₂ : RelTemplate d} (_hd : 0 < d) (D : PPDefTemplate Γ₁ Γ₂)
        (I₁ : CSPInstance Γ₁ n),
      (CSPUnsat (ppReduce D I₁) ↔ CSPUnsat I₁) ∧
      (∀ {k : Nat} {f : (Fin k → Fin d) → Fin d},
        IsPolymorphism Γ₂ f → IsPolymorphism Γ₁ f) ∧
      (∀ π : DAGResProof (cspToCNF I₁),
        ∃ pi2 : DAGResProof (cspToCNF (ppReduce D I₁)),
          pi2.size ≤ (d + 2) ^ (D.maxExCount + 1) * π.size ∧
          pi2.width ≤ max π.width (Γ₁.maxArity + D.maxExCount + d))) := by
  have hsem : ∀ {d n : Nat} {Γ : RelTemplate d} (_hd : 0 < d) (_hsl : HasSemilattice Γ)
      (I : CSPInstance Γ n) (_hunsat : CSPUnsat I),
      let p := max 1 Γ.maxArity
      let K := p * d - 1
      let W := max K (max d (max 2 Γ.maxArity))
      IsEmpty (CSPKConsistency I p) ∧
      HasNarrowWidthRefutation (cspToCNF I) K ∧
      SpoilerWinsPebbleGame (cspToCNF I) (p * d) ∧
      (∃ π : DAGResProof (cspToCNF I),
        narrowWidth π ≤ K ∧ π.width ≤ W ∧
        π.size ≤ (cspToCNF I).length + (2 * (n * d + 1)) ^ K + 1) ∧
      (∃ σ : SAProof (cspToCNF I),
        σ.denom = 1 ∧ σ.degree ≤ W + 1 ∧
        σ.termCount ≤ (4 * (n * d) + 3) *
          ((cspToCNF I).length + 2 ^ K * binomLe (n * d) K + 1)) := by
    intro d n Γ hd hsl I hunsat
    obtain ⟨hempty, href, hspoil, ⟨π, hnw, hpw, _, hsz2⟩, hsa⟩ :=
      semilattice_csp_unit_prop_poly_dagRes hd hsl I hunsat
    exact ⟨hempty, href, hspoil, ⟨π, hnw, hpw, hsz2⟩, hsa⟩
  have hmaj : ∀ {d n : Nat} {Γ : RelTemplate d} (_hd : 0 < d) (_hmaj : HasMajority Γ)
      (I : CSPInstance Γ n) (_hunsat : CSPUnsat I),
      let p := max 3 Γ.maxArity
      let K := p * d - 1
      let W := max K (max d (max 2 Γ.maxArity))
      IsEmpty (CSPKConsistency I p) ∧
      HasNarrowWidthRefutation (cspToCNF I) K ∧
      SpoilerWinsPebbleGame (cspToCNF I) (p * d) ∧
      (∃ π : DAGResProof (cspToCNF I),
        narrowWidth π ≤ K ∧ π.width ≤ W ∧
        π.size ≤ (cspToCNF I).length + (2 * (n * d + 1)) ^ K + 1) ∧
      (∃ σ : SAProof (cspToCNF I),
        σ.denom = 1 ∧ σ.degree ≤ W + 1 ∧
        σ.termCount ≤ (4 * (n * d) + 3) *
          ((cspToCNF I).length + 2 ^ K * binomLe (n * d) K + 1)) := by
    intro d n Γ hd hm I hunsat
    obtain ⟨hempty, href, hspoil, ⟨π, hnw, hpw, _, hsz2⟩, hsa⟩ :=
      majority_csp_has_width3_poly_dagRes_and_sa hd hm I hunsat
    exact ⟨hempty, href, hspoil, ⟨π, hnw, hpw, hsz2⟩, hsa⟩
  exact ⟨⟨hsem, horn3Template_has_semilattice, horn3Template_no_majority, horn3Template_no_maltsev,
      fun I hunsat => horn3_csp_unit_prop_poly_dagRes I hunsat,
      fun hHorn hw3 hunsat => horn3CNF_unit_prop_poly_dagRes_and_sa hHorn hw3 hunsat⟩,
    ⟨hmaj, twoSatTemplate_has_majority, fun I hunsat => twoSat_csp_width3_poly_dagRes_and_sa I hunsat⟩,
    ⟨fun hp => linTemplate_has_maltsev hp _, fun hp hk =>
      ⟨linTemplate_no_semilattice hp hk, linTemplate_no_majority hp hk, linTemplate_no_nearUnanimity hp hk⟩,
      fun hp I hunsat => lin_p_poly_pc_over_fp hp I hunsat,
      expanderMod2CNF_resXor_linear,
      PNP.MaltsevLinearCSPSeparations.lin2_lin3_exp_dagRes_sa_sos_pc_lb.1,
      pcr_prime_field_incomparability.1,
      pcr_prime_field_incomparability.2.1,
      pcr_prime_field_incomparability.2.2⟩,
    ⟨⟨⟨oneInThree_ppDefines_lin2⟩, ⟨threeSat_ppDefines_oneInThree⟩⟩,
      oneInThreeTemplate_no_majority_no_maltsev,
      threeSatTemplate_no_majority_no_maltsev,
      fun F => cnfToOneInThreeCSP_unsat_iff F,
      oneInThreeExpanderCSP_all_systems_all_fields_exp_lb⟩,
    fun hd D I₁ => ⟨ppReduce_unsat_iff hd D I₁,
      fun hf => ppDef_preserves_polymorphism D hf,
      fun π => pp_def_poly_dagRes_transfer hd D I₁ π⟩⟩

end PNP.CSPProofComplexityDichotomyAtlas
