/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Smyth78PowerdomainOrderCore
import PNP.Smyth78HoareSmythPlotkinCore
import PNP.Smyth78FreeSemilatticeAndNondetTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAlternatingTMCore
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Power Domains & Nondeterministic Semantics (Smyth 1978 Atlas)

This capstone atlas synthesizes the complete four-module formalization of M. B. Smyth's
*Power domains* (*Journal of Computer and System Sciences* **16**(1):23–36, February 1978,
`doi:10.1016/0022-0000(78)90048-x`), alongside Gordon Plotkin's *A Powerdomain Construction*
(*SIAM J. Comput.* **5**(3):452–487, 1976) and Matthew Hennessy & Gordon Plotkin's free
ordered semilattice characterization (MFCS 1979), together with five live structural bridges
across this repository's computability, automata, alternation, and complexity modules:

1. **Order-Theoretic Core (`PNP.Smyth78PowerdomainOrderCore`):**
   - Nonempty finite subsets (`FinNonempty D`), ω-chains (`IsOmegaChain`), compactness
     (`IsCompact`), Scott-continuity (`IsScottContinuous`), and finite-chain posets
     (`HasFiniteChains`).
   - The three classical powerdomain preorders (`HoareLE`, `SmythLE`, `EgliMilnerLE`), their
     antisymmetrization quotients (`HoarePD`, `SmythPD`, `PlotkinPD`), product-order reflection
     (`plotkinPD_le_iff_hoare_smyth`), and exact closure equivalences (`downClosure` for Hoare,
     `upClosure` for Smyth, `convexHull = ↓A ∩ ↑A` for Egli–Milner), plus `Dᵒᵈ` order duality.
2. **Flat-Domain Characterizations & Monadic Semilattices (`PNP.Smyth78HoareSmythPlotkinCore`):**
   - Flat domain `Flat X := Option X` (`Flat.hasFiniteChains`).
   - Smyth demonic bottom-collapse (`smyth_flat_union_bot_eq_bot`), Hoare angelic bottom
     absorption (`hoare_flat_pair_bot_val`), and Plotkin erratic strict distinction
     (`plotkin_flat_pair_strictly_between`).
   - Nondeterministic union (`hoareUnion`, `smythUnion`, `plotkinUnion`) proving Hoare is
     inflationary (`SemilatticeSup`), Smyth is deflationary (`SemilatticeInf`), and Plotkin is
     neither inflationary nor deflationary (`plotkin_not_inflationary_flat`,
     `plotkin_not_deflationary_flat`), plus computable monadic unit/extension (`unit`, `ext`,
     `map`) satisfying all three monad laws and semilattice-homomorphism laws.
3. **Flagship Theorems (`PNP.Smyth78FreeSemilatticeAndNondetTheorem`):**
   - **Flagship Theorem 1 (`smyth78_free_ordered_semilattice_universal`):** Exact bijective
     universal properties establishing `HoarePD D`, `SmythPD D`, and `PlotkinPD D` as the free
     inflationary, free deflationary, and free ordered semilattices over `D`.
   - **Flagship Theorem 2 (`smyth78_nondet_three_way_separation`):** Concrete nondeterministic
     expression language `NDExpr` with operational–denotational adequacy and exact three-way
     angelic/demonic/erratic separation on `choice (val 1) diverge` and `letIn` contexts.
   - **Flagship Theorem 3 (`smyth78_continuity_and_finite_witnesses`):** Smyth finite-chain
     compactness and upward-closed intersection lub on `SmythPD (Flat X)` for arbitrary (even
     infinite) `X`, contrasting with infinite ascending chains in `HoarePD (Flat ℕ)` and
     `PlotkinPD (Flat ℕ)`, plus kernel-checked `decide` finite witnesses on `Flat Bool` and
     `Flat (Fin 3)`.
4. **Five Live Structural Bridges:**
   - **Bridge 1 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive Peano proof checking
     with computable `evalFin` operational adequacy, compositional powerdomain adequacy, and
     Smyth's bottom-collapse / finite-chain stability.
   - **Bridge 2 (`PNP.FiniteAutomata`):** Exact biconditional lifting of finite-automaton word
     acceptance (`decideWord`) across nonempty candidate batches into `HoarePD (Flat Unit)`
     (existential batch acceptance) and `SmythPD (Flat Unit)` (universal batch acceptance),
     paired with `list_language_regular` and `diagonal_language_regular`.
   - **Bridge 3 (`PNP.CKSAlternatingTMCore`, `PNP.CKSAPTimeEqPSPACETheorem`):** Exact
     biconditional correspondence between Chandra–Kozen–Stockmeyer alternating Turing machine
     step evaluation (`ATM.eval` in `.exist` and `.univ` modes) and `HoarePD` / `SmythPD`
     powerdomain evaluation on `Flat Unit`, paired with `ATM.eval_dual`, Hoare–Smyth duality,
     and `APTIME` complement closure.
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Connects `TQBF` existential one-branch witnesses
     (`sat_one_branch_witness`) vs. universal all-branch spoofing barriers
     (`universal_one_sided_spoofing_barrier`, `passesQBFLocalTests_iff_correct`) with Boolean
     angelic/demonic quantifier lifting in `HoarePD` / `SmythPD` and unique universal lifting.
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites all three Smyth (1978) flagship theorems
     with the repository's unconditional constructive complexity separations (`satActiveVars`,
     `diagonalHardLang`, `tautFormula`) and consistency-conditional four-barrier synthesis.

## Prior Art & Honest Scope Disclosure

- **Foundations & Existing Mechanizations:** Powerdomains were introduced by Plotkin (1976,
  Egli–Milner / convex) and Smyth (1978, upper / demonic, JCSS 16(1):23–36), characterized as
  free ordered semilattices by Hennessy & Plotkin (1979), and surveyed in Abramsky & Jung
  (*Domain Theory*, 1994). Prior proof-assistant mechanizations include Isabelle/HOLCF
  (Huffman's HOLCF powerdomain library; Müller–Nipkow–von Oheimb–Slotosch), Coq domain-theory
  libraries (`CoqDomain`), and Agda (`TypeTopology`).
- **Scope Notes:**
  - The powerdomain constructions here model nonempty finite subsets (`FinNonempty D`) and
    their antisymmetrization quotients over arbitrary preorders `D`, which form the exact
    compact basis of algebraic powerdomains and coincide with the full Smyth powerdomain on
    flat domains `Flat X` (proved chain-complete even for infinite `X`).
  - All finite-domain order checks, `NDExpr` outcome collections, and `Flat Bool` /
    `Flat (Fin 3)` separation witnesses are verified by pure kernel reduction (`decide`).
    Classical choice is used only where quantifying over arbitrary sets/infinite chains (e.g.
    `EgliMilnerLE` fold witness selection and `smythPD_flat_hasFiniteChains`).
-/

namespace PNP.PowerdomainsSmyth78Atlas

open PNP.Smyth78PowerdomainOrderCore
open PNP.Smyth78HoareSmythPlotkinCore
open PNP.Smyth78FreeSemilatticeAndNondetTheorem
open scoped PNP.Smyth78PowerdomainOrderCore
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-! ## Section 1: Boolean-to-Flat Branch Outcomes Helper -/

/-- Embed a Boolean acceptance outcome into `Flat Unit`: `true ↦ Flat.val ()` (success),
`false ↦ ⊥` (rejection / failure). -/
def boolToFlat (b : Bool) : Flat Unit :=
  if b then Flat.val () else ⊥

/-- Collect the `Flat Unit` outcomes of a Boolean predicate `p` over a nonempty branch list
`x :: xs`. -/
def branchOutcomes {α : Type*} (p : α → Bool) (x : α) (xs : List α) : FinNonempty (Flat Unit) :=
  FinNonempty.ofList (boolToFlat (p x)) (xs.map (fun y => boolToFlat (p y)))

/-- `Flat.val ()` belongs to `branchOutcomes p x xs` iff some branch satisfies `p`. -/
theorem val_mem_branchOutcomes_iff {α : Type*} (p : α → Bool) (x : α) (xs : List α) :
    Flat.val () ∈ branchOutcomes p x xs ↔ ∃ y ∈ x :: xs, p y = true := by
  simp only [branchOutcomes, FinNonempty.mem_ofList, List.mem_map, List.mem_cons]
  constructor
  · rintro (h | ⟨y, hy, hpy⟩)
    · cases hx : p x with
      | true => exact ⟨x, Or.inl rfl, hx⟩
      | false =>
        simp only [boolToFlat, hx, Bool.false_eq_true, ↓reduceIte] at h
        exact absurd h (Flat.val_ne_bot ())
    · cases hpy' : p y with
      | true => exact ⟨y, Or.inr hy, hpy'⟩
      | false =>
        simp only [boolToFlat, hpy', Bool.false_eq_true, ↓reduceIte] at hpy
        exact absurd hpy (Flat.bot_ne_val ())
  · rintro ⟨y, rfl | hy, hpy⟩
    · left; simp [boolToFlat, hpy]
    · right; exact ⟨y, hy, by simp [boolToFlat, hpy]⟩

/-- `⊥` belongs to `branchOutcomes p x xs` iff some branch fails `p`. -/
theorem bot_mem_branchOutcomes_iff {α : Type*} (p : α → Bool) (x : α) (xs : List α) :
    (⊥ : Flat Unit) ∈ branchOutcomes p x xs ↔ ∃ y ∈ x :: xs, p y = false := by
  simp only [branchOutcomes, FinNonempty.mem_ofList, List.mem_map, List.mem_cons]
  constructor
  · rintro (h | ⟨y, hy, hpy⟩)
    · cases hx : p x with
      | false => exact ⟨x, Or.inl rfl, hx⟩
      | true =>
        simp only [boolToFlat, hx, ↓reduceIte] at h
        exact absurd h (Flat.bot_ne_val ())
    · cases hpy' : p y with
      | false => exact ⟨y, Or.inr hy, hpy'⟩
      | true =>
        simp only [boolToFlat, hpy', ↓reduceIte] at hpy
        exact absurd hpy (Flat.val_ne_bot ())
  · rintro ⟨y, rfl | hy, hpy⟩
    · left; simp [boolToFlat, hpy]
    · right; exact ⟨y, hy, by simp [boolToFlat, hpy]⟩

/-- **Angelic (Hoare) Branch Criterion:** In `HoarePD (Flat Unit)`, `branchOutcomes p x xs`
equals `hoareUnit (Flat.val ())` iff `(x :: xs).any p = true` (some branch succeeds). -/
theorem hoare_branchOutcomes_iff {α : Type*} (p : α → Bool) (x : α) (xs : List α) :
    HoarePD.mk (branchOutcomes p x xs) = hoareUnit (Flat.val ()) ↔
      (x :: xs).any p = true := by
  rw [List.any_eq_true, ← val_mem_branchOutcomes_iff]
  change HoarePD.mk (branchOutcomes p x xs) = HoarePD.mk (FinNonempty.singleton (Flat.val ())) ↔ _
  rw [HoarePD.mk_eq_iff, HoareEquiv, hoare_flat_le_iff, hoare_flat_le_iff]
  constructor
  · rintro ⟨_, h2⟩
    exact h2 () (by simp)
  · intro hmem
    refine ⟨fun u _ => ?_, fun u _ => ?_⟩
    · cases u; simp
    · cases u; exact hmem

/-- **Demonic (Smyth) Branch Criterion:** In `SmythPD (Flat Unit)`, `branchOutcomes p x xs`
equals `smythUnit (Flat.val ())` iff `(x :: xs).all p = true` (every branch succeeds). -/
theorem smyth_branchOutcomes_iff {α : Type*} (p : α → Bool) (x : α) (xs : List α) :
    SmythPD.mk (branchOutcomes p x xs) = smythUnit (Flat.val ()) ↔
      (x :: xs).all p = true := by
  rw [List.all_eq_true]
  change SmythPD.mk (branchOutcomes p x xs) = SmythPD.mk (FinNonempty.singleton (Flat.val ())) ↔ _
  rw [SmythPD.mk_eq_iff, SmythEquiv, smyth_flat_le_iff, smyth_flat_le_iff]
  constructor
  · rintro ⟨h1, h2⟩ y hy
    have hnotbot : (⊥ : Flat Unit) ∉ branchOutcomes p x xs := by
      rcases h2 with hbot | ⟨hnotbot, _⟩
      · simp only [FinNonempty.mem_singleton] at hbot
        exact absurd hbot (Flat.bot_ne_val ())
      · exact hnotbot
    cases hpy : p y with
    | true => rfl
    | false => exact absurd ((bot_mem_branchOutcomes_iff p x xs).mpr ⟨y, hy, hpy⟩) hnotbot
  · intro hall
    have hnotbot : (⊥ : Flat Unit) ∉ branchOutcomes p x xs := by
      rw [bot_mem_branchOutcomes_iff]
      rintro ⟨y, hy, hpy⟩
      have := hall y hy
      rw [hpy] at this
      cases this
    have hvalmem : Flat.val () ∈ branchOutcomes p x xs :=
      (val_mem_branchOutcomes_iff p x xs).mpr ⟨x, List.mem_cons_self .., hall x (List.mem_cons_self ..)⟩
    have hsub1 : (FinNonempty.singleton (Flat.val ())).val ⊆ (branchOutcomes p x xs).val := by
      intro u hu
      simp only [FinNonempty.val_singleton, Finset.mem_singleton] at hu
      exact hu ▸ hvalmem
    have hsub2 : (branchOutcomes p x xs).val ⊆ (FinNonempty.singleton (Flat.val ())).val := by
      intro u hu
      rcases Flat.eq_bot_or_exists_val u with rfl | ⟨v, rfl⟩
      · exact absurd hu hnotbot
      · cases v; simp
    have hnotbotS : (⊥ : Flat Unit) ∉ FinNonempty.singleton (Flat.val ()) := by
      simp
    exact ⟨Or.inr ⟨hnotbotS, hsub1⟩, Or.inr ⟨hnotbot, hsub2⟩⟩

/-- **Erratic (Plotkin) Branch Criterion:** In `PlotkinPD (Flat Unit)`, `branchOutcomes p x xs`
equals the mixed erratic value `mk {⊥, val ()}` iff some branch succeeds AND some branch fails. -/
theorem plotkin_branchOutcomes_mixed_iff {α : Type*} (p : α → Bool) (x : α) (xs : List α) :
    PlotkinPD.mk (branchOutcomes p x xs) =
        PlotkinPD.mk (FinNonempty.pair ⊥ (Flat.val ())) ↔
      (x :: xs).any p = true ∧ ¬ ((x :: xs).all p = true) := by
  rw [PlotkinPD.mk_eq_iff, EgliMilnerEquiv, egliMilner_flat_le_iff, egliMilner_flat_le_iff,
    List.any_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    have hbot : (⊥ : Flat Unit) ∈ branchOutcomes p x xs := by
      rcases h1 with ⟨hbot, _⟩ | ⟨_, hnotbotPair, _⟩
      · exact hbot
      · exact absurd (by simp : (⊥ : Flat Unit) ∈ FinNonempty.pair ⊥ (Flat.val ())) hnotbotPair
    have hval : Flat.val () ∈ branchOutcomes p x xs := by
      rcases h2 with ⟨_, hH⟩ | ⟨hnotbotPair, _, _⟩
      · exact hH () (by simp)
      · exact absurd (by simp : (⊥ : Flat Unit) ∈ FinNonempty.pair ⊥ (Flat.val ())) hnotbotPair
    refine ⟨(val_mem_branchOutcomes_iff p x xs).mp hval, ?_⟩
    intro hall
    rcases (bot_mem_branchOutcomes_iff p x xs).mp hbot with ⟨y, hy, hpy⟩
    have := hall y hy
    rw [hpy] at this
    cases this
  · rintro ⟨hex, hnotall⟩
    push Not at hnotall
    rcases hnotall with ⟨y, hy, hpy⟩
    have hpyF : p y = false := by cases h : p y <;> simp_all
    have hbot : (⊥ : Flat Unit) ∈ branchOutcomes p x xs :=
      (bot_mem_branchOutcomes_iff p x xs).mpr ⟨y, hy, hpyF⟩
    have hval : Flat.val () ∈ branchOutcomes p x xs :=
      (val_mem_branchOutcomes_iff p x xs).mpr hex
    refine ⟨Or.inl ⟨hbot, fun u _ => by cases u; simp⟩,
            Or.inl ⟨by simp, fun u _ => by cases u; exact hval⟩⟩

/-! ## Section 2: Five Live Cross-Module Structural Bridges -/

/-- **Bridge 1 (`PNP.ComputablePeanoProof`):**
Pairs primitive-recursive Peano proof checking (`primrecRel_proof_peano`, `primrecPred_badCode`)
with effective operational–denotational adequacy of all three powerdomains (`evalFin` ↔
`EvalOutcome`, `denoteHoare`/`denoteSmyth`/`denotePlotkin`), Smyth's demonic bottom-collapse
(`smyth_flat_union_bot_eq_bot`), and Smyth's infinite-type finite-chain stability
(`smythPD_flat_hasFiniteChains`). -/
theorem smyth78_bridge_peano_effective_powerdomains :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ (ρ : NDEnv) (e : NDExpr),
      (∀ u, u ∈ evalFin ρ e ↔ EvalOutcome ρ e u) ∧
      denoteHoare ρ e = HoarePD.mk (evalFin ρ e) ∧
      denoteSmyth ρ e = SmythPD.mk (evalFin ρ e) ∧
      denotePlotkin ρ e = PlotkinPD.mk (evalFin ρ e)) ∧
    (HasFiniteChains (SmythPD (Flat ℕ)) ∧
     ¬ HasFiniteChains (HoarePD (Flat ℕ)) ∧
     ¬ HasFiniteChains (PlotkinPD (Flat ℕ))) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩,
   fun ρ e => ⟨mem_evalFin_iff_evalOutcome ρ e,
               denoteHoare_eq_mk_evalFin ρ e,
               denoteSmyth_eq_mk_evalFin ρ e,
               denotePlotkin_eq_mk_evalFin ρ e⟩,
   ⟨smythPD_flat_hasFiniteChains ℕ,
    hoarePD_flat_nat_not_hasFiniteChains,
    plotkinPD_flat_nat_not_hasFiniteChains⟩⟩

/-- **Bridge 2 (`PNP.FiniteAutomata`):**
Lifts finite-automaton regular word decision (`PNP.FiniteAutomata.decideWord`) across any
nonempty finite batch `w :: ws` directly into `HoarePD (Flat Unit)` (angelic: some word is
accepted) and `SmythPD (Flat Unit)` (demonic: every word is accepted), paired with regularity
of finite and diagonal languages (`list_language_regular`, `diagonal_language_regular`). -/
theorem smyth78_bridge_finite_automata_angelic_demonic :
    (∀ {α : Type} [DecidableEq α] (words : List (List α)) (w : List α) (ws : List (List α)),
      Language.IsRegular ({ input | input ∈ words } : Language α) ∧
      (HoarePD.mk (branchOutcomes (PNP.FiniteAutomata.decideWord words) w ws) =
          hoareUnit (Flat.val ()) ↔
        ∃ u ∈ w :: ws, u ∈ words) ∧
      (SmythPD.mk (branchOutcomes (PNP.FiniteAutomata.decideWord words) w ws) =
          smythUnit (Flat.val ()) ↔
        ∀ u ∈ w :: ws, u ∈ words)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({ input | PNP.FiniteDiagonal.language run p input = true } :
        Language Bool)) := by
  refine ⟨fun words w ws => ?_, PNP.FiniteAutomata.diagonal_language_regular⟩
  refine ⟨PNP.FiniteAutomata.list_language_regular words, ?_, ?_⟩
  · rw [hoare_branchOutcomes_iff, List.any_eq_true]
    exact ⟨fun ⟨u, hu, hdec⟩ => ⟨u, hu, (PNP.FiniteAutomata.decideWord_iff words u).mp hdec⟩,
           fun ⟨u, hu, hmem⟩ => ⟨u, hu, (PNP.FiniteAutomata.decideWord_iff words u).mpr hmem⟩⟩
  · rw [smyth_branchOutcomes_iff, List.all_eq_true]
    exact ⟨fun h u hu => (PNP.FiniteAutomata.decideWord_iff words u).mp (h u hu),
           fun h u hu => (PNP.FiniteAutomata.decideWord_iff words u).mpr (h u hu)⟩

/-- **Bridge 3 (`PNP.CKSAlternatingTMCore`, `PNP.CKSAPTimeEqPSPACETheorem`):**
Establishes the exact structural correspondence between Chandra–Kozen–Stockmeyer alternating
Turing machine branching (`ATM.eval` in existential `.exist` vs. universal `.univ` modes) and
the Hoare (angelic) vs. Smyth (demonic) powerdomains on `Flat Unit`:
1. At every existential configuration with nonempty successors `d :: ds`, `M.eval (t + 1) c = true`
   iff the Hoare powerdomain outcome of `M.eval t` over `d :: ds` equals `hoareUnit (Flat.val ())`.
2. At every universal configuration with nonempty successors `d :: ds`, `M.eval (t + 1) c = true`
   iff the Smyth powerdomain outcome of `M.eval t` over `d :: ds` equals `smythUnit (Flat.val ())`.
3. Pairs `ATM.eval_dual` (exchanging `∃ ↔ ∀` and `acc ↔ rej`) with Hoare–Smyth order duality
   (`hoareLE_toDual_iff`) and CKS81 `APTIME` complement closure / `PSPACE ⊆ NPSPACE`. -/
theorem smyth78_bridge_cks81_alternation_hoare_smyth :
    (∀ {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C) (t : ℕ) (c d : C) (ds : List C),
      M.next c = d :: ds →
      (M.mode c = .exist →
        (M.eval (t + 1) c = true ↔
          HoarePD.mk (branchOutcomes (M.eval t) d ds) = hoareUnit (Flat.val ()))) ∧
      (M.mode c = .univ →
        (M.eval (t + 1) c = true ↔
          SmythPD.mk (branchOutcomes (M.eval t) d ds) = smythUnit (Flat.val ())))) ∧
    (∀ {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C) {t : ℕ} {c : C},
      M.HaltsIn t c → M.dual.eval t c = !M.eval t c) ∧
    (∀ {D : Type} [Preorder D] (A B : FinNonempty D),
      HoareLE A.toDual B.toDual ↔ SmythLE B A) ∧
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) := by
  refine ⟨fun M t c d ds hnext => ⟨?_, ?_⟩,
          fun {_} M {_ _} hH => M.eval_dual hH,
          fun A B => hoareLE_toDual_iff,
          ⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
           fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h⟩⟩
  · intro hm
    rw [PNP.CKSAlternatingTMCore.ATM.eval_succ_exist t hm, hnext, hoare_branchOutcomes_iff,
      List.any_eq_true]
  · intro hm
    rw [PNP.CKSAlternatingTMCore.ATM.eval_succ_univ t hm, hnext, smyth_branchOutcomes_iff,
      List.all_eq_true]

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Connects the existential-vs-universal witness asymmetry of `TQBF` (`sat_one_branch_witness` vs.
`universal_one_sided_spoofing_barrier`, `passesQBFLocalTests_iff_correct`, `qbfWord_primrec`)
with single-quantifier Boolean lifting into `HoarePD (Flat Unit)` (existential `||`) vs.
`SmythPD (Flat Unit)` (universal `&&`), alongside the universal uniqueness property of free
ordered semilattices (`smyth78_free_ordered_semilattice_universal`). -/
theorem smyth78_bridge_self_reducible_qbf_asymmetry :
    (∀ (b₀ b₁ : Bool),
      (HoarePD.mk (branchOutcomes id b₀ [b₁]) = hoareUnit (Flat.val ()) ↔ (b₀ || b₁) = true) ∧
      (SmythPD.mk (branchOutcomes id b₀ [b₁]) = smythUnit (Flat.val ()) ↔ (b₀ && b₁) = true)) ∧
    ((∀ (qs : List Bool), (∀ q ∈ qs, q = true) →
        ∀ (f : PNP.FiniteSearch.Formula qs.length) (a : PNP.FiniteSearch.Assignment qs.length),
          f.eval a = true → PNP.SelfReduciblePSPACE.evalQBF qs f = true) ∧
     (∀ (qs : List Bool), (∀ q ∈ qs, q = false) →
        ∀ (Q : List (PNP.FiniteSearch.Assignment qs.length)), Q.length < 2 ^ qs.length →
          ∃ s : PNP.FiniteSearch.Assignment qs.length,
            PNP.SelfReduciblePSPACE.evalQBF qs (PNP.SelfReduciblePSPACE.avoidSecret s) = false ∧
            PNP.SelfReduciblePSPACE.evalQBF qs (PNP.SelfReduciblePSPACE.tautFormula qs.length) =
              true) ∧
     (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    (∀ {D : Type} [Preorder D] [DecidableEq D],
      (∀ {S : Type} [InflationarySemilattice S] (f : D →o S),
        ∃! h : OrderedSemilatticeHom (HoarePD D) S, ∀ x, h (hoareUnit x) = f x) ∧
      (∀ {S : Type} [DeflationarySemilattice S] (f : D →o S),
        ∃! h : OrderedSemilatticeHom (SmythPD D) S, ∀ x, h (smythUnit x) = f x) ∧
      (∀ {S : Type} [OrderedSemilattice S] (f : D →o S),
        ∃! h : OrderedSemilatticeHom (PlotkinPD D) S, ∀ x, h (plotkinUnit x) = f x)) := by
  refine ⟨fun b₀ b₁ => ⟨?_, ?_⟩,
          ⟨fun qs hq f a ha => PNP.SelfReduciblePSPACE.sat_one_branch_witness qs hq f a ha,
           fun qs hq Q hQ => ?_,
           PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
           PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
          fun {D} _ _ => smyth78_free_ordered_semilattice_universal (D := D)⟩
  · rw [hoare_branchOutcomes_iff]; cases b₀ <;> cases b₁ <;> decide
  · rw [smyth_branchOutcomes_iff]; cases b₀ <;> cases b₁ <;> decide
  · rcases PNP.SelfReduciblePSPACE.universal_one_sided_spoofing_barrier qs hq Q hQ with
      ⟨s, h1, h2, _⟩
    exact ⟨s, h1, h2⟩

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites all three Smyth (1978) Flagship Theorems — canonical closures, free ordered semilattice
universal properties, three-way angelic/demonic/erratic nondeterministic separation, and Smyth
algebraic-CPO continuity with kernel-checked finite witnesses — with the repository's
unconditional constructive complexity core (`satActiveVars`, `diagonalHardLang`, `tautFormula`). -/
theorem powerdomains_smyth78_grand_atlas :
    -- 1. Canonical closure equivalences (Hoare ↓A, Smyth ↑A, Egli–Milner ↓A ∩ ↑A)
    (∀ {D : Type} [Preorder D] (A B : FinNonempty D),
      (A ≤_H B ↔ downClosure A ⊆ downClosure B) ∧
      (A ≤_S B ↔ upClosure B ⊆ upClosure A) ∧
      (A ≈_EM B ↔ convexHull A = convexHull B)) ∧
    -- 2. Flagship Theorem 1: Free ordered semilattice universal properties
    (∀ {D : Type} [Preorder D] [DecidableEq D],
      (∀ {S : Type} [InflationarySemilattice S] (f : D →o S),
        ∃! h : OrderedSemilatticeHom (HoarePD D) S, ∀ x, h (hoareUnit x) = f x) ∧
      (∀ {S : Type} [DeflationarySemilattice S] (f : D →o S),
        ∃! h : OrderedSemilatticeHom (SmythPD D) S, ∀ x, h (smythUnit x) = f x) ∧
      (∀ {S : Type} [OrderedSemilattice S] (f : D →o S),
        ∃! h : OrderedSemilatticeHom (PlotkinPD D) S, ∀ x, h (plotkinUnit x) = f x)) ∧
    -- 3. Flagship Theorem 2: Three-way angelic/demonic/erratic separation on `NDExpr`
    (∀ ρ : NDEnv,
      denoteHoare ρ ambExpr = denoteHoare ρ (.val 1) ∧
      denoteSmyth ρ ambExpr = denoteSmyth ρ .diverge ∧
      denotePlotkin ρ .diverge < denotePlotkin ρ ambExpr ∧
      denotePlotkin ρ ambExpr < denotePlotkin ρ (.val 1)) ∧
    -- 4. Flagship Theorem 3: Smyth finite-chain continuity + `decide` finite witnesses
    (HasFiniteChains (SmythPD (Flat ℕ)) ∧
     ¬ HasFiniteChains (HoarePD (Flat ℕ)) ∧
     ¬ HasFiniteChains (PlotkinPD (Flat ℕ)) ∧
     HoarePD.mk boolBotTrue = HoarePD.mk boolTrue ∧
     SmythPD.mk boolBotTrue = SmythPD.mk boolBot ∧
     PlotkinPD.mk fin3Bot < PlotkinPD.mk fin3BotZero ∧
     PlotkinPD.mk fin3BotZero < PlotkinPD.mk fin3BotZeroOne ∧
     PlotkinPD.mk fin3BotZeroOne < PlotkinPD.mk fin3ZeroOne) ∧
    -- 5. Live GrandBarrierSynthesis unconditional constructive core
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     (∀ N₀ : Nat, PNP.FiniteSearch.sat (PNP.GrandBarrierSynthesis.tautFormula N₀) = true)) := by
  refine ⟨fun A B => ⟨hoareLE_iff_downClosure_subset, smythLE_iff_upClosure_superset,
                      egliMilnerEquiv_iff_convexHull_eq⟩,
          fun {D} _ _ => smyth78_free_ordered_semilattice_universal (D := D),
          fun ρ => ⟨(smyth78_nondet_three_way_separation ρ).1,
                    (smyth78_nondet_three_way_separation ρ).2.1,
                    (smyth78_nondet_three_way_separation ρ).2.2.1.1,
                    (smyth78_nondet_three_way_separation ρ).2.2.1.2.1⟩,
          ⟨smythPD_flat_hasFiniteChains ℕ,
           hoarePD_flat_nat_not_hasFiniteChains,
           plotkinPD_flat_nat_not_hasFiniteChains,
           witness_flat_bool_three_way.1.1,
           witness_flat_bool_three_way.2.1.1,
           witness_flat_fin3_three_way.2.2.2.2.2.2.1,
           witness_flat_fin3_three_way.2.2.2.2.2.2.2.1,
           witness_flat_fin3_three_way.2.2.2.2.2.2.2.2⟩,
          ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
           PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
           PNP.GrandBarrierSynthesis.sat_tautFormula⟩⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs Smyth's three-way nondeterministic semantic separation and Plotkin's non-inflationary /
non-deflationary algebraic independence with the consistency-conditional four-barrier synthesis
under `[Entailment.Consistent Peano]`. -/
theorem powerdomains_smyth78_with_barriers [Entailment.Consistent Peano] :
    ((∀ ρ : NDEnv,
        denoteHoare ρ ambExpr = denoteHoare ρ (.val 1) ∧
        denoteSmyth ρ ambExpr = denoteSmyth ρ .diverge ∧
        denotePlotkin ρ ambExpr ≠ denotePlotkin ρ (.val 1) ∧
        denotePlotkin ρ ambExpr ≠ denotePlotkin ρ .diverge) ∧
     (∀ {X : Type} [DecidableEq X] (x : X),
        ¬ (PlotkinPD.mk (FinNonempty.singleton (Flat.val x)) ≤
            plotkinUnion (PlotkinPD.mk (FinNonempty.singleton (Flat.val x)))
              (⊥ : PlotkinPD (Flat X))) ∧
        ¬ (plotkinUnion (⊥ : PlotkinPD (Flat X))
            (PlotkinPD.mk (FinNonempty.singleton (Flat.val x))) ≤
          (⊥ : PlotkinPD (Flat X))))) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun ρ => ⟨(smyth78_nondet_three_way_separation ρ).1,
                    (smyth78_nondet_three_way_separation ρ).2.1,
                    (smyth78_nondet_three_way_separation ρ).2.2.1.2.2.1,
                    (smyth78_nondet_three_way_separation ρ).2.2.1.2.2.2⟩,
          fun x => ⟨plotkin_not_inflationary_flat x, plotkin_not_deflationary_flat x⟩⟩,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.PowerdomainsSmyth78Atlas
