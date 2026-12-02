/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BussMintsExistentialPropertyAndPLS
import PNP.NonClassicalFregeFrontierAtlas
import PNP.IntuitionisticBoundedArithAtlas

/-!
# Atlas: Feasible Disjunction, Feasible Existence, and Constructive Proof Systems

This module assembles the results of `PNP.IntuitionisticSequentLJAndHarropCore`,
`PNP.BussMintsLocalSearchDPAlgorithm`, and `PNP.BussMintsExistentialPropertyAndPLS` (after Buss
and Mints, *Ann. Pure Appl. Logic* 99(1–3):93–104, 1999, `doi:10.1016/S0168-0072(99)00002-0`) and
relates them to the published developments `PNP.IntuitionisticVsClassicalFregeSeparation`,
`PNP.NonClassicalFregeFrontierAtlas` (Hrubeš, *J. Symbolic Logic* 72(3):941–958, 2007, and
*Ann. Pure Appl. Logic* 146(1):72–90, 2007), `PNP.IntuitionisticBoundedArithAtlas` (feasible
witnessing for intuitionistic bounded arithmetic), and `PNP.BonetPitassiRazFregeBarrier`
(Bonet, Pitassi, and Raz, *SIAM J. Comput.* 29(6):1939–1967, 2000).

## Contents

1. **Section 1 — Propositional feasible disjunction (`propositional_feasible_disjunction_atlas`).**
   `LJ + cut ≡ₚ IPC-Frege`, Kleene-slash soundness under Harrop hypotheses, the Buss–Mints
   selector with linear line bounds, the feasible Harrop rule, and transfer to DAG-like `LJ`.
2. **Section 2 — First-order feasible existence (`first_order_feasible_existence_atlas`).**
   Witness extraction from the declared term universe and the first-order disjunction property
   over equational Harrop theories.
3. **Section 3 — Lower-bound transfer (`disjunction_lower_bound_transfer`).** Because the
   selector's output is linear in the input, lower bounds for both disjuncts transfer to the
   disjunction; in particular feasible disjunction coexists with the exponential `IPC-Frege`
   lower bounds of Hrubeš.
4. **Section 4 — The classical horizon (`classical_disjunction_horizon`).** Classical Frege has no
   disjunct selector at all, and by Bonet–Pitassi–Raz, under the Diffie–Hellman hardness
   assumption it also lacks polynomial feasible interpolation.
5. **Section 5 — Grand synthesis (`feasible_disjunction_constructive_proof_grand_atlas`).**
   Conjunction of Sections 1–4 with the master theorems of the non-classical Frege atlas and the
   intuitionistic bounded-arithmetic atlas.

All conjuncts imported from existing atlases are restated verbatim through their types; the
Diffie–Hellman conjunct is conditional on `DiffieHellmanBitHardness`, as in its source.
-/

namespace PNP.FeasibleDisjunctionAndConstructiveProofAtlas

open PNP.IntuitionisticFrege PNP.IntuitionisticSequentLJ PNP.BussMintsLocalSearchDPAlgorithm
  PNP.BussMintsExistentialPropertyAndPLS

/-! ## Section 1: Propositional Feasible Disjunction -/

/-- **Propositional feasible disjunction atlas.**
1. DAG-like `LJ` with cut and `IPC-Frege` polynomially simulate each other;
2. the Kleene–Aczel slash is sound for `IPC-Frege` under Harrop hypotheses;
3. the Buss–Mints selector outputs a derivation of the selected disjunct with at most
   `bmBound π` lines and polynomial symbol size;
4. the feasible Harrop rule has a linear line bound;
5. the selector transfers to DAG-like `LJ` with cut. -/
theorem propositional_feasible_disjunction_atlas :
    (∀ (Γ : List IPCForm) (C : IPCForm),
      (∀ π : IPCFrege Γ C, (ipcFregeToLJDAG π).size ≤ 10 * π.lines) ∧
      (∀ d : LJDAG Γ C,
        (ljDAGToIPCFrege d).lines ≤ d.size * (50 * (d.symbolSize + 1) ^ 2) + 2 * Γ.length)) ∧
    (∀ {Γ : List IPCForm} {A : IPCForm}, (∀ γ ∈ Γ, IsHarrop γ = true) →
      IPCFrege Γ A → KleeneSlash Γ A) ∧
    (∀ {Γ : List IPCForm} {A B : IPCForm} (hΓ : ∀ γ ∈ Γ, IsHarrop γ = true)
      (π : IPCFrege Γ (.disj A B)),
      (bussMintsSelect π = true ↔ (bussMintsProof hΓ π).isLeft = true) ∧
      sumLines (bussMintsProof hΓ π) ≤ bmBound π ∧
      sumSymbolSize (bussMintsProof hΓ π) ≤
        bmBound π * (3 * (IPCForm.listSize Γ + π.symbolSize) + 2)) ∧
    (∀ {H B C : IPCForm} (hH : IsHarrop H = true) (π : IPCFrege [] (H.imp (B.disj C))),
      (bussMintsHarropRule hH π).lines ≤ 17 * (π.lines + 3 + 9 * π.symbolSize) + 2) ∧
    (∀ {Γ : List IPCForm} {A B : IPCForm} (hΓ : ∀ γ ∈ Γ, IsHarrop γ = true)
      (d : LJDAG Γ (.disj A B)),
      (match bussMintsLJ hΓ d with
        | .inl d' => d'.size
        | .inr d' => d'.size) ≤ 10 * bmBound (ljDAGToIPCFrege d)) :=
  ⟨lj_cut_p_equiv_ipcFrege, fun hΓ π => kleene_slash_sound_ipcFrege hΓ π,
    fun hΓ π => bussMints_harrop_fdp hΓ π, fun hH π => bussMints_harrop_rule hH π,
    fun hΓ d => (bussMints_lj_fdp hΓ d).1⟩

/-- The empty context is Harrop. -/
theorem nil_harrop : ∀ γ ∈ ([] : List IPCForm), IsHarrop γ = true :=
  fun _ h => absurd h List.not_mem_nil

/-- **Feasible disjunction for the empty context with a single polynomial bound**: the output has
at most `4 * π.symbolSize` lines. -/
theorem bussMints_fdp_symbolSize {A B : IPCForm} (π : IPCFrege [] (.disj A B)) :
    sumLines (bussMintsProof nil_harrop π) ≤ 4 * π.symbolSize := by
  have h := (bussMints_fdp π).2.1
  have := π.lines_le_symbolSize
  omega

/-! ## Section 2: First-Order Feasible Existence -/

/-- **First-order feasible existence atlas.**
1. witness extraction from universally Harrop derivations of `∃x A` over Harrop hypotheses, with
   a declared witness term and a linear line bound;
2. the first-order feasible disjunction property;
3. equality axioms (with function-symbol congruence) are universal Harrop formulas. -/
theorem first_order_feasible_existence_atlas :
    (∀ {Γ : List FForm} {A : FForm} (hΓ : ∀ γ ∈ Γ, IsHarropF γ = true)
      (π : FOProof Γ (.ex A)) (hU : ∀ x ∈ π.lines, UnivHarrop x = true),
      ((bussMintsFEP hΓ π hU).1 ∈ π.terms ∨
          (π.terms = [] ∧ FForm.bot ∈ foSaturate Γ π.terms π.lines)) ∧
        (bussMintsFEP hΓ π hU).2.terms = π.terms ∧
        (bussMintsFEP hΓ π hU).2.lines.length ≤
          π.lines.length + Γ.length + 3 * FForm.listSize (Γ ++ π.lines) + 2) ∧
    (∀ {Γ : List FForm} {A B : FForm}, (∀ γ ∈ Γ, IsHarropF γ = true) →
      ∀ π : FOProof Γ (.disj A B), (∀ x ∈ π.lines, UnivHarrop x = true) →
      A ∈ foSaturate Γ π.terms π.lines ∨ B ∈ foSaturate Γ π.terms π.lines) ∧
    (∀ fs rs : List Nat, ∀ γ ∈ eqAxioms fs rs, IsHarropF γ = true ∧ UnivHarrop γ = true) :=
  ⟨fun hΓ π hU => bussMints_fep_witness hΓ π hU, fun hΓ π hU => fo_fdp_core hΓ π hU,
    eqAxioms_harrop⟩

/-! ## Section 3: Lower-Bound Transfer to Disjunctions -/

/-- **Lower bounds transfer to disjunctions (`disjunction_lower_bound_transfer`).** If every
`IPC-Frege` derivation of `A` and every derivation of `B` from Harrop hypotheses `Γ` has at least
`N` lines, then every derivation `π` of `A ∨ B` satisfies `N ≤ bmBound π`. -/
theorem disjunction_lower_bound_transfer {Γ : List IPCForm} {A B : IPCForm}
    (hΓ : ∀ γ ∈ Γ, IsHarrop γ = true) {N : Nat}
    (hA : ∀ πA : IPCFrege Γ A, N ≤ πA.lines) (hB : ∀ πB : IPCFrege Γ B, N ≤ πB.lines)
    (π : IPCFrege Γ (.disj A B)) : N ≤ bmBound π := by
  have h := (bussMints_harrop_fdp hΓ π).2.1
  revert h
  cases bussMintsProof hΓ π with
  | inl πA => intro h; exact Nat.le_trans (hA πA) h
  | inr πB => intro h; exact Nat.le_trans (hB πB) h

/-- In the empty context, lower bounds `N` for both disjuncts give `N ≤ 4 * π.symbolSize` for
every derivation `π` of the disjunction. -/
theorem disjunction_lower_bound_transfer_nil {A B : IPCForm} {N : Nat}
    (hA : ∀ πA : IPCFrege [] A, N ≤ πA.lines) (hB : ∀ πB : IPCFrege [] B, N ≤ πB.lines)
    (π : IPCFrege [] (.disj A B)) : N ≤ 4 * π.symbolSize := by
  have h := bussMints_fdp_symbolSize π
  revert h
  cases bussMintsProof nil_harrop π with
  | inl πA => intro h; exact Nat.le_trans (hA πA) h
  | inr πB => intro h; exact Nat.le_trans (hB πB) h

/-- **Feasible disjunction coexists with exponential lower bounds**: the `IPC-Frege` lower bound
of Hrubeš for the clique–coloring family holds alongside the linear-size disjunct selector. -/
theorem feasible_disjunction_with_exponential_lower_bounds :
    (∀ {t n : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n →
      ∀ π : IPCFrege (ipcSplitHyps (ccPVar n) (ccP'Var n)) (cliqueColorIPC n (t ^ 2 + 1)),
        2 ^ t ≤ 4 * (11 * π.lines + 1) ^ 3 + 4) ∧
    (∀ {A B : IPCForm} (π : IPCFrege [] (.disj A B)),
      sumLines (bussMintsProof nil_harrop π) ≤ 4 * π.symbolSize) :=
  ⟨fun ht hn π => ipcFrege_exponential_lower_bound ht hn π, fun π => bussMints_fdp_symbolSize π⟩

/-! ## Section 4: The Classical Horizon -/

/-- **Classical disjunction horizon.** Classical Frege proves `p ∨ ¬p` in one line, proves neither
disjunct, and so has no disjunct selector; `IPC-Frege` does not prove `p ∨ ¬p`; and, by
Bonet–Pitassi–Raz, polynomial feasible interpolation for DAG-like classical Frege would compute
Diffie–Hellman bits in `P/poly`. -/
theorem classical_disjunction_horizon :
    (∃ π : ClassicalFrege [] lemForm, π.lines = 1) ∧
    IsEmpty (ClassicalFrege [] (.var 0)) ∧
    IsEmpty (ClassicalFrege [] (.imp (.var 0) .bot)) ∧
    ¬ Nonempty (∀ {A B : IPCForm}, ClassicalFrege [] (.disj A B) →
      ClassicalFrege [] A ⊕ ClassicalFrege [] B) ∧
    (IPCFrege [] lemForm → False) ∧
    type_of% PNP.BonetPitassiRazFregeBarrier.bonet_pitassi_raz_frege_non_interpolation_barrier :=
  ⟨classicalFrege_fails_dp.1, classicalFrege_fails_dp.2.1, classicalFrege_fails_dp.2.2,
    no_classical_disjunction_selector, ipcFrege_not_lem,
    PNP.BonetPitassiRazFregeBarrier.bonet_pitassi_raz_frege_non_interpolation_barrier⟩

/-! ## Section 5: Grand Synthesis -/

/-- **Grand synthesis.** The propositional and first-order Buss–Mints results, lower-bound
transfer, and the classical horizon, together with the master theorems of the non-classical
Frege frontier atlas (Hrubeš's modal and intuitionistic interpolation, disjunction, and lower
bounds) and the intuitionistic bounded-arithmetic atlas (feasible witnessing for `IS¹₂`). -/
theorem feasible_disjunction_constructive_proof_grand_atlas :
    type_of% propositional_feasible_disjunction_atlas ∧
    type_of% first_order_feasible_existence_atlas ∧
    type_of% feasible_disjunction_with_exponential_lower_bounds ∧
    type_of% classical_disjunction_horizon ∧
    type_of% PNP.Modal.hrubes_nonclassical_frege_frontier_grand_atlas ∧
    type_of% PNP.IntuitionisticBoundedArithAtlas.intuitionistic_bounded_arithmetic_grand_atlas :=
  ⟨propositional_feasible_disjunction_atlas, first_order_feasible_existence_atlas,
    feasible_disjunction_with_exponential_lower_bounds, classical_disjunction_horizon,
    PNP.Modal.hrubes_nonclassical_frege_frontier_grand_atlas,
    PNP.IntuitionisticBoundedArithAtlas.intuitionistic_bounded_arithmetic_grand_atlas⟩

end PNP.FeasibleDisjunctionAndConstructiveProofAtlas
