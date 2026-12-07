/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.GCD.Basic
import PNP.BB92HeatingCoolingReactionCore

/-!
# CCS ↔ CHAM Equivalence, Chemical GCD, and Membrane-Isolation Sharpness (Berry & Boudol 1992)

This module proves the three flagship theorems of Gérard Berry and Guy Boudol, *"The chemical
abstract machine"*, *Theoretical Computer Science* **96**(1):217–248 (April 1992),
`doi:10.1016/0304-3975(92)90185-i` (preliminary POPL 1990), together with Banâtre & Le Métayer's
Gamma-style chemical multiset computing:

## Flagship Theorems

1. **Flagship Theorem 1 — Exact Bidirectional `CCS ↔ CHAM` Operational Equivalence
   (Berry & Boudol Theorem 3.1, `bb92_ccs_cham_operational_equiv`):**
   - **CCS Structural Congruence Harmony (`ccssos_harmony_ccsStructCong_bi`):**
     Every visible or silent SOS transition `CCSSOS P₁ α Q₁` is preserved and reflected across
     full CCS structural congruence `CCSStructCong P₁ P₂` (`P ≡_CCS Q`)!
   - **Single-Step Bidirectional Equivalence (`ccssos_tau_iff_chamStep_mod_cong`):**
     For all CCS processes `P, Q`:
     - Forward: `CCSSOS P .tau Q → ChamStep ccsCham {P} {Q}` (exact simulation, no congruence
       gap needed).
     - Exact Bidirectional:
       `(∃ Q', CCSSOS P .tau Q' ∧ CCSStructCong Q' Q) ↔ (∃ Q', ChamStep ccsCham {P} {Q'} ∧ CCSStructCong Q' Q)`
       and directly `ChamStep ccsCham {P} {Q} → ∃ Q', CCSSOS P .tau Q' ∧ CCSStructCong Q' Q`!
     - On flat-top processes (without re-associating under `res`), `ChamStep ccsCham {P} {Q}`
       even yields `∃ Q', CCSSOS P .tau Q' ∧ CCSStructCong Q' Q` directly from `P` itself (no
       pre-rewriting of `P` required!).
   - **Multi-Step Reduction Lifting (`ccssos_tau_star_iff_chamSteps`):**
     Defining CCS multi-step silent reduction modulo structural congruence `CCSTauStarMod P Q`
     and CHAM multi-step reduction modulo structural congruence `ChamStepsMod P Q`, we prove
     the exact bidirectional equivalence `CCSTauStarMod P Q ↔ ChamStepsMod P Q`, plus direct
     lifting `CCSTauStar P Q → ChamSteps ccsCham {P} {Q}`.
   - **Strong Bisimilarity Preservation (`strongBisim_of_ccsStructCong`,
     `ccsCham_preserves_strongBisim`):**
     Defines Milner's coinductive/relational **Strong Bisimulation** (`IsStrongBisim R`,
     `StrongBisim P Q`) over all visible and silent actions `α : Act`, proves every
     `CCSStructCong` (and `FlatCong`) pair is strongly bisimilar, proves `StrongBisim` is an
     equivalence relation, and proves that every `ccsCham` step `{P} ⟶_CHAM {Q}` is matched by
     a strongly bisimilar CCS silent step `P —τ→ Q'` with `StrongBisim Q' Q` (and conversely
     if `StrongBisim P₁ P₂` and `{P₁} ⟶_CHAM {Q₁}`, then `∃ Q₂, ChamStep ccsCham {P₂} {Q₂} ∧ StrongBisim Q₁ Q₂`)!
2. **Flagship Theorem 2 — Gamma / Chemical-Multiset Computing: Verified Chemical GCD
   (`bb92_chemical_gcd_theorem`):**
   - Instantiates a pure Gamma / Berry–Boudol chemical machine `gcdCham : CHAM ℕ` with empty
     heating rules (`False`) and the Euclidean pairwise subtraction reaction `{x, y} ⟶ {x - y, y}`
     when `0 < y ∧ y < x`, plus duplicate merging `{x, x} ⟶ {x}` when `0 < x`.
   - Proves:
     - **Exact GCD Invariance (`gcdCham_preserves_solutionGcd`):** `solutionGcd S` is preserved
       by every single-step and multi-step `gcdCham` transition (`solutionGcd S' = solutionGcd S`).
     - **Positivity & Nonemptiness Invariance (`gcdCham_preserves_allPos`):** positive nonempty
       solutions stay positive and nonempty under all `gcdCham` transitions.
     - **Strict Termination (`gcdCham_sum_decreases`, `gcdCham_wellFounded`):** the multiset
       sum `solSum S` strictly decreases on every reaction, giving well-founded termination
       (`WellFounded (fun S₂ S₁ => ReactStep gcdCham S₁ S₂)`) and an explicit upper bound of at
       most `solSum S` steps!
     - **Halting Uniqueness & Full Confluence (`gcdCham_inert_iff_singleton`,
       `gcdCham_terminates_at_gcd`, `gcdCham_confluent`):** every positive nonempty solution `S`
       is reaction-inert iff `S = {solutionGcd S}`, every positive pair `{a, b}` reaches
       `{Nat.gcd a b}` in finitely many steps, and `gcdCham` is globally **Confluent**
       (Church–Rosser) on all positive nonempty solutions!
3. **Flagship Theorem 3 — Non-Reversible Heating & Membrane-Isolation Sharpness +
   Kernel-Checked `rfl`/`decide` Witnesses (`bb92_sharpness_and_witnesses`):**
   - **(a) Non-Reversible Heating Sharpness (`no_cooling_breaks_single_proc_composition`):**
     In the heat-only machine `HeatOnlyStep` (omitting reversible cooling `↽`), reacting
     `{a.(b.0) ‖ ā.(c.0)}` heats to `{a.(b.0), ā.(c.0)}` and reacts to `{b.0, c.0}` (2 flat
     molecules), from which **no** heating-only sequence can ever re-compose into any singleton
     CCS process `{R}`!
   - **(b) Membrane-Isolation / Scoping Sharpness (`membrane_restriction_blocks_external_sync`):**
     Proves that in `ccsCham`, `{(a.P) \ a, ā.Q}` is strictly **reaction-inert** whenever `P`
     has no internal τ-step (`∀ P', ¬ CCSSOS P .tau P'`), e.g. `P = 0`: an internal `a` inside
     membrane `\ a` can NEVER synchronize with an external `ā` outside the membrane!
   - **(c) Concrete `rfl` / `decide` Execution Witnesses (`bb92_decide_witnesses`):**
     Kernel-checked `decide` / `rfl` witnesses for:
     1. CCS handshake `a.0 ‖ ā.0 ⟶_CHAM {0}` (and `∅`),
     2. Membrane-restricted blocking `(a.0) \ a ‖ ā.0` (zero reactions enabled),
     3. Chemical `gcd(12, 8) ⟶* {4}` (`[12, 8] ⟶ [4, 8] ⟶ [4, 4] ⟶ [4]`), both verified by
        `decide` on a computable list checker AND lifted to `ReactSteps gcdCham {12, 8} {4}`!

## Prior Art Credit

The operational equivalence between CCS and the CCS Chemical Abstract Machine is Theorem 3.1 of
G. Berry and G. Boudol, *The chemical abstract machine*, TCS 96(1):217–248 (1992),
`doi:10.1016/0304-3975(92)90185-i` (POPL 1990). Chemical multiset `gcd` originates in J.-P.
Banâtre and D. Le Métayer's *Gamma* formalism (SCP 15(1):55–77, 1990). Prior mechanizations of
CCS, structural congruence, bisimulation, and multiset rewriting exist in Coq, Isabelle/HOL, and
Lean.
-/

namespace PNP.BB92ProcessCalculusEquivTheorem

open PNP.BB92ChemicalSolutionCore
open PNP.BB92HeatingCoolingReactionCore

/-! ## Section 1: Flagship Theorem 1 — Bidirectional `CCS ↔ CHAM` Equivalence & Strong Bisimulation -/

/-- **Harmony Lemma for Full CCS Structural Congruence (`ccssos_harmony_ccsStructCong_bi`):**
Every visible or silent SOS transition `CCSSOS P₁ α Q₁` is preserved and reflected across full
CCS structural congruence `CCSStructCong P₁ P₂`, producing a `CCSStructCong`-equivalent target. -/
theorem ccssos_harmony_ccsStructCong_bi {P₁ P₂ : CCSProc} (hcong : CCSStructCong P₁ P₂) :
    (∀ {α : Act} {Q₁ : CCSProc}, CCSSOS P₁ α Q₁ →
      ∃ Q₂ : CCSProc, CCSSOS P₂ α Q₂ ∧ CCSStructCong Q₁ Q₂) ∧
    (∀ {α : Act} {Q₂ : CCSProc}, CCSSOS P₂ α Q₂ →
      ∃ Q₁ : CCSProc, CCSSOS P₁ α Q₁ ∧ CCSStructCong Q₁ Q₂) := by
  induction hcong with
  | refl P =>
    exact ⟨fun h => ⟨_, h, .refl _⟩, fun h => ⟨_, h, .refl _⟩⟩
  | symm _ ih =>
    exact ⟨fun h => let ⟨Q₁, h1, hc⟩ := ih.2 h; ⟨Q₁, h1, .symm hc⟩,
           fun h => let ⟨Q₂, h2, hc⟩ := ih.1 h; ⟨Q₂, h2, .symm hc⟩⟩
  | trans _ _ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · intro α Q₁ h
      obtain ⟨Q₂, h2, hc12⟩ := ih₁.1 h
      obtain ⟨Q₃, h3, hc23⟩ := ih₂.1 h2
      exact ⟨Q₃, h3, .trans hc12 hc23⟩
    · intro α Q₃ h
      obtain ⟨Q₂, h2, hc23⟩ := ih₂.2 h
      obtain ⟨Q₁, h1, hc12⟩ := ih₁.2 h2
      exact ⟨Q₁, h1, .trans hc12 hc23⟩
  | par_comm P Q =>
    refine ⟨?_, ?_⟩
    · intro α R h
      cases h with
      | par_left hP => exact ⟨.par Q _, .par_right hP, .par_comm _ Q⟩
      | par_right hQ => exact ⟨.par _ P, .par_left hQ, .par_comm P _⟩
      | par_sync hcomp hP hQ =>
        exact ⟨.par _ _, .par_sync (Act.isComp_symm hcomp) hQ hP, .par_comm _ _⟩
    · intro α R h
      cases h with
      | par_left hQ => exact ⟨.par P _, .par_right hQ, .par_comm P _⟩
      | par_right hP => exact ⟨.par _ Q, .par_left hP, .par_comm _ Q⟩
      | par_sync hcomp hQ hP =>
        exact ⟨.par _ _, .par_sync (Act.isComp_symm hcomp) hP hQ, .par_comm _ _⟩
  | par_assoc P Q R =>
    refine ⟨?_, ?_⟩
    · intro α S h
      cases h with
      | par_left hPQ =>
        cases hPQ with
        | par_left hP => exact ⟨.par _ (.par Q R), .par_left hP, .par_assoc _ Q R⟩
        | par_right hQ => exact ⟨.par P (.par _ R), .par_right (.par_left hQ), .par_assoc P _ R⟩
        | par_sync hcomp hP hQ =>
          exact ⟨.par _ (.par _ R), .par_sync hcomp hP (.par_left hQ), .par_assoc _ _ R⟩
      | par_right hR => exact ⟨.par P (.par Q _), .par_right (.par_right hR), .par_assoc P Q _⟩
      | par_sync hcomp hPQ hR =>
        cases hPQ with
        | par_left hP =>
          exact ⟨.par _ (.par Q _), .par_sync hcomp hP (.par_right hR), .par_assoc _ Q _⟩
        | par_right hQ =>
          exact ⟨.par P (.par _ _), .par_right (.par_sync hcomp hQ hR), .par_assoc P _ _⟩
        | par_sync _ _ _ => exact (Act.isComp_ne_tau_left hcomp rfl).elim
    · intro α S h
      cases h with
      | par_left hP => exact ⟨.par (.par _ Q) R, .par_left (.par_left hP), .par_assoc _ Q R⟩
      | par_right hQR =>
        cases hQR with
        | par_left hQ => exact ⟨.par (.par P _) R, .par_left (.par_right hQ), .par_assoc P _ R⟩
        | par_right hR => exact ⟨.par (.par P Q) _, .par_right hR, .par_assoc P Q _⟩
        | par_sync hcomp hQ hR =>
          exact ⟨.par (.par P _) _, .par_sync hcomp (.par_right hQ) hR, .par_assoc P _ _⟩
      | par_sync hcomp hP hQR =>
        cases hQR with
        | par_left hQ =>
          exact ⟨.par (.par _ _) R, .par_left (.par_sync hcomp hP hQ), .par_assoc _ _ R⟩
        | par_right hR =>
          exact ⟨.par (.par _ Q) _, .par_sync hcomp (.par_left hP) hR, .par_assoc _ Q _⟩
        | par_sync _ _ _ => exact (Act.isComp_ne_tau_left (Act.isComp_symm hcomp) rfl).elim
  | par_nil P =>
    refine ⟨?_, ?_⟩
    · intro α R h
      cases h with
      | par_left hP => exact ⟨_, hP, .par_nil _⟩
      | par_right hnil => cases hnil
      | par_sync _ _ hnil => cases hnil
    · intro α R h
      exact ⟨.par R .nil, .par_left h, .par_nil R⟩
  | sum_comm P Q =>
    refine ⟨?_, ?_⟩
    · intro α R h
      cases h with
      | sum_left hP => exact ⟨R, .sum_right hP, .refl R⟩
      | sum_right hQ => exact ⟨R, .sum_left hQ, .refl R⟩
    · intro α R h
      cases h with
      | sum_left hQ => exact ⟨R, .sum_right hQ, .refl R⟩
      | sum_right hP => exact ⟨R, .sum_left hP, .refl R⟩
  | sum_assoc P Q R =>
    refine ⟨?_, ?_⟩
    · intro α S h
      cases h with
      | sum_left hPQ =>
        cases hPQ with
        | sum_left hP => exact ⟨S, .sum_left hP, .refl S⟩
        | sum_right hQ => exact ⟨S, .sum_right (.sum_left hQ), .refl S⟩
      | sum_right hR => exact ⟨S, .sum_right (.sum_right hR), .refl S⟩
    · intro α S h
      cases h with
      | sum_left hP => exact ⟨S, .sum_left (.sum_left hP), .refl S⟩
      | sum_right hQR =>
        cases hQR with
        | sum_left hQ => exact ⟨S, .sum_left (.sum_right hQ), .refl S⟩
        | sum_right hR => exact ⟨S, .sum_right hR, .refl S⟩
  | sum_nil P =>
    refine ⟨?_, ?_⟩
    · intro α R h
      cases h with
      | sum_left hP => exact ⟨R, hP, .refl R⟩
      | sum_right hnil => cases hnil
    · intro α R h
      exact ⟨R, .sum_left h, .refl R⟩
  | res_nil a =>
    refine ⟨?_, ?_⟩
    · intro α R h
      cases h with
      | res _ hnil => cases hnil
    · intro α R h; cases h
  | res_comm a b P =>
    refine ⟨?_, ?_⟩
    · intro α R h
      cases h with
      | res ha h1 =>
        cases h1 with
        | res hb hP =>
          exact ⟨.res b (.res a _), .res hb (.res ha hP), .res_comm a b _⟩
    · intro α R h
      cases h with
      | res hb h1 =>
        cases h1 with
        | res ha hP =>
          exact ⟨.res a (.res b _), .res ha (.res hb hP), .res_comm a b _⟩
  | par_congr hP hQ ihP ihQ =>
    refine ⟨?_, ?_⟩
    · intro α R h
      cases h with
      | par_left h1 =>
        obtain ⟨P', h1', hc1⟩ := ihP.1 h1
        exact ⟨.par P' _, .par_left h1', .par_congr hc1 hQ⟩
      | par_right h2 =>
        obtain ⟨Q', h2', hc2⟩ := ihQ.1 h2
        exact ⟨.par _ Q', .par_right h2', .par_congr hP hc2⟩
      | par_sync hcomp h1 h2 =>
        obtain ⟨P', h1', hc1⟩ := ihP.1 h1
        obtain ⟨Q', h2', hc2⟩ := ihQ.1 h2
        exact ⟨.par P' Q', .par_sync hcomp h1' h2', .par_congr hc1 hc2⟩
    · intro α R h
      cases h with
      | par_left h1 =>
        obtain ⟨P', h1', hc1⟩ := ihP.2 h1
        exact ⟨.par P' _, .par_left h1', .par_congr hc1 hQ⟩
      | par_right h2 =>
        obtain ⟨Q', h2', hc2⟩ := ihQ.2 h2
        exact ⟨.par _ Q', .par_right h2', .par_congr hP hc2⟩
      | par_sync hcomp h1 h2 =>
        obtain ⟨P', h1', hc1⟩ := ihP.2 h1
        obtain ⟨Q', h2', hc2⟩ := ihQ.2 h2
        exact ⟨.par P' Q', .par_sync hcomp h1' h2', .par_congr hc1 hc2⟩
  | sum_congr _ _ ihP ihQ =>
    refine ⟨?_, ?_⟩
    · intro α R h
      cases h with
      | sum_left h1 =>
        obtain ⟨P', h1', hc1⟩ := ihP.1 h1
        exact ⟨P', .sum_left h1', hc1⟩
      | sum_right h2 =>
        obtain ⟨Q', h2', hc2⟩ := ihQ.1 h2
        exact ⟨Q', .sum_right h2', hc2⟩
    · intro α R h
      cases h with
      | sum_left h1 =>
        obtain ⟨P', h1', hc1⟩ := ihP.2 h1
        exact ⟨P', .sum_left h1', hc1⟩
      | sum_right h2 =>
        obtain ⟨Q', h2', hc2⟩ := ihQ.2 h2
        exact ⟨Q', .sum_right h2', hc2⟩
  | res_congr a _ ih =>
    refine ⟨?_, ?_⟩
    · intro α R h
      cases h with
      | res ha h1 =>
        obtain ⟨Q', h1', hc⟩ := ih.1 h1
        exact ⟨.res a Q', .res ha h1', .res_congr a hc⟩
    · intro α R h
      cases h with
      | res ha h1 =>
        obtain ⟨Q', h1', hc⟩ := ih.2 h1
        exact ⟨.res a Q', .res ha h1', .res_congr a hc⟩
  | pref_congr α hP _ =>
    refine ⟨?_, ?_⟩
    · intro β R h
      cases h
      exact ⟨_, .pref α _, hP⟩
    · intro β R h
      cases h
      exact ⟨_, .pref α _, hP⟩

/-- Helper: every `MolCanAct M α P` embeds directly into `CCSSOS M α P`. -/
theorem molCanAct_to_ccssos {M P : CCSProc} {α : Act} (h : MolCanAct M α P) :
    CCSSOS M α P := by
  induction h with
  | pref α P => exact CCSSOS.pref α P
  | sum_left _ ih => exact CCSSOS.sum_left ih
  | sum_right _ ih => exact CCSSOS.sum_right ih
  | res hne _ ih => exact CCSSOS.res hne ih

/-- **Forward Direction of Berry & Boudol Theorem 3.1 (`ccssos_tau_to_chamStep`):**
Every silent SOS transition `CCSSOS P .tau Q` is simulated by a single CHAM transition
`ChamStep ccsCham {P} {Q}` (`{P} ⇌* T₁ ⟶_react T₂ ⇌* {Q}`). -/
theorem ccssos_tau_to_chamStep {P Q : CCSProc} (h : CCSSOS P .tau Q) :
    ChamStep ccsCham {P} {Q} := by
  generalize hα : Act.tau = α at h
  induction h with
  | pref α P =>
    subst hα
    exact chamStep_of_reactStep ccsCham
      (reactStep_of_rule ccsCham (CCSChamReact.tau_guard (MolCanAct.pref .tau P)))
  | @sum_left P₁ P₂ Q α _ ih =>
    subst hα
    obtain ⟨T₁, T₂, h1, hreact, h2⟩ := ih rfl
    rcases hreact with ⟨C, hrule⟩
    exact chamStep_of_reactStep ccsCham
      (reactStep_of_rule ccsCham
        (CCSChamReact.sum_left ((flatStructEquiv_iff_ccsCham _ _).mpr h1) rfl hrule rfl
          ((flatStructEquiv_iff_ccsCham _ _).mpr h2)))
  | @sum_right P₁ P₂ Q α _ ih =>
    subst hα
    obtain ⟨T₁, T₂, h1, hreact, h2⟩ := ih rfl
    rcases hreact with ⟨C, hrule⟩
    exact chamStep_of_reactStep ccsCham
      (reactStep_of_rule ccsCham
        (CCSChamReact.sum_right ((flatStructEquiv_iff_ccsCham _ _).mpr h1) rfl hrule rfl
          ((flatStructEquiv_iff_ccsCham _ _).mpr h2)))
  | @par_left P₁ P₂ Q₁ α _ ih =>
    subst hα
    have h1 : StructEquiv ccsCham {.par P₁ P₂} ({P₁} + {P₂}) :=
      Relation.ReflTransGen.single
        (HeatCoolStep.heat (heatStep_of_rule ccsCham (FlatHeatRule.split_par P₁ P₂)))
    have hmid : ChamStep ccsCham ({P₁} + {P₂}) ({Q₁} + {P₂}) :=
      chamStep_add_right ccsCham (ih rfl) {P₂}
    have h2 : StructEquiv ccsCham ({Q₁} + {P₂}) {.par Q₁ P₂} :=
      Relation.ReflTransGen.single
        (HeatCoolStep.cool (coolStep_of_rule ccsCham (FlatHeatRule.split_par Q₁ P₂)))
    exact chamStep_of_structEquiv ccsCham h1 hmid h2
  | @par_right P₁ P₂ Q₂ α _ ih =>
    subst hα
    have h1 : StructEquiv ccsCham {.par P₁ P₂} ({P₂} + {P₁}) := by
      have hs : StructEquiv ccsCham {.par P₁ P₂} ({P₁} + {P₂}) :=
        Relation.ReflTransGen.single
          (HeatCoolStep.heat (heatStep_of_rule ccsCham (FlatHeatRule.split_par P₁ P₂)))
      simpa [add_comm] using hs
    have hmid : ChamStep ccsCham ({P₂} + {P₁}) ({Q₂} + {P₁}) :=
      chamStep_add_right ccsCham (ih rfl) {P₁}
    have h2 : StructEquiv ccsCham ({Q₂} + {P₁}) {.par P₁ Q₂} := by
      have hc : StructEquiv ccsCham ({P₁} + {Q₂}) {.par P₁ Q₂} :=
        Relation.ReflTransGen.single
          (HeatCoolStep.cool (coolStep_of_rule ccsCham (FlatHeatRule.split_par P₁ Q₂)))
      simpa [add_comm] using hc
    exact chamStep_of_structEquiv ccsCham h1 hmid h2
  | @par_sync P₁ P₂ Q₁ Q₂ α β hcomp h1 h2 _ _ =>
    have hheat : StructEquiv ccsCham {.par P₁ P₂} ({P₁} + {P₂}) :=
      Relation.ReflTransGen.single
        (HeatCoolStep.heat (heatStep_of_rule ccsCham (FlatHeatRule.split_par P₁ P₂)))
    have hreact : ReactStep ccsCham ({P₁} + {P₂}) ({Q₁} + {Q₂}) :=
      reactStep_of_rule ccsCham (CCSChamReact.sync hcomp h1 h2)
    have hcool : StructEquiv ccsCham ({Q₁} + {Q₂}) {.par Q₁ Q₂} :=
      Relation.ReflTransGen.single
        (HeatCoolStep.cool (coolStep_of_rule ccsCham (FlatHeatRule.split_par Q₁ Q₂)))
    exact ⟨{P₁} + {P₂}, {Q₁} + {Q₂}, hheat, hreact, hcool⟩
  | @res a P Q α _ _ ih =>
    subst hα
    exact chamStep_of_reactStep ccsCham (ccsCham_res_membrane a (ih rfl))

/-- **Backward Core Lemma (`ccsChamReact_to_ccssos_tau`):**
Every primitive reaction `CCSChamReact S₁ S₂` corresponds to a silent SOS transition between
cooled CCS processes `P₁, P₂` such that `S₁ ⇌ {P₁}` and `P₂ ≡_CCS Q₂` where `{Q₂} ⇌ S₂`. -/
theorem ccsChamReact_to_ccssos_tau {S₁ S₂ : Solution CCSProc} (hrule : CCSChamReact S₁ S₂) :
    ∃ P₁ P₂ Q₂ : CCSProc,
      StructEquiv ccsCham S₁ {P₁} ∧
      CCSSOS P₁ .tau P₂ ∧
      CCSStructCong P₂ Q₂ ∧
      StructEquiv ccsCham {Q₂} S₂ := by
  induction hrule with
  | @sync M₁ M₂ P Q α β hcomp h1 h2 =>
    refine ⟨.par M₁ M₂, .par P Q, .par P Q, ?_, CCSSOS.par_sync hcomp h1 h2, .refl _, ?_⟩
    · exact Relation.ReflTransGen.single
        (HeatCoolStep.cool (coolStep_of_rule ccsCham (FlatHeatRule.split_par M₁ M₂)))
    · exact Relation.ReflTransGen.single
        (HeatCoolStep.heat (heatStep_of_rule ccsCham (FlatHeatRule.split_par P Q)))
  | @tau_guard M P htau =>
    exact ⟨M, P, P, structEquiv_refl ccsCham {M}, molCanAct_to_ccssos htau, .refl P,
      structEquiv_refl ccsCham {P}⟩
  | @res_internal a P Q T₁ T₂ R₁ R₂ C h1 hT1 _ hT2 h2 ih =>
    obtain ⟨X₁, X₂, Y₂, hX1, hsos, hXY, hY2⟩ := ih
    obtain ⟨CP, hCP⟩ := solution_cools_to_singleton C
    have hP_eq : FlatCong P (.par X₁ CP) := by
      apply (flatCong_iff_structEquiv P (.par X₁ CP)).mpr
      have h1' : StructEquiv ccsCham {P} (R₁ + C) := by
        rw [← hT1]; exact (flatStructEquiv_iff_ccsCham _ _).mp h1
      have hmid : StructEquiv ccsCham (R₁ + C) ({X₁} + {CP}) :=
        structEquiv_add ccsCham hX1 hCP
      have hcool : StructEquiv ccsCham ({X₁} + {CP}) {.par X₁ CP} :=
        Relation.ReflTransGen.single
          (HeatCoolStep.cool (coolStep_of_rule ccsCham (FlatHeatRule.split_par X₁ CP)))
      exact structEquiv_trans ccsCham h1' (structEquiv_trans ccsCham hmid hcool)
    have hQ_eq : FlatCong (.par Y₂ CP) Q := by
      apply (flatCong_iff_structEquiv (.par Y₂ CP) Q).mpr
      have hheat : StructEquiv ccsCham {.par Y₂ CP} ({Y₂} + {CP}) :=
        Relation.ReflTransGen.single
          (HeatCoolStep.heat (heatStep_of_rule ccsCham (FlatHeatRule.split_par Y₂ CP)))
      have hmid : StructEquiv ccsCham ({Y₂} + {CP}) (R₂ + C) :=
        structEquiv_add ccsCham hY2 (structEquiv_symm ccsCham hCP)
      have h2' : StructEquiv ccsCham (R₂ + C) {Q} := by
        rw [← hT2]; exact (flatStructEquiv_iff_ccsCham _ _).mp h2
      exact structEquiv_trans ccsCham hheat (structEquiv_trans ccsCham hmid h2')
    have hP_ccs : CCSStructCong P (.par X₁ CP) := flatCong_to_ccsStructCong hP_eq
    obtain ⟨Q', hPQ', hQ'cong⟩ := (ccssos_harmony_ccsStructCong_bi hP_ccs).2 (CCSSOS.par_left hsos)
    have hQ'Q : CCSStructCong Q' Q :=
      CCSStructCong.trans hQ'cong
        (CCSStructCong.trans (CCSStructCong.par_congr hXY (.refl CP))
          (flatCong_to_ccsStructCong hQ_eq))
    exact ⟨.res a P, .res a Q', .res a Q,
      structEquiv_refl ccsCham {.res a P},
      CCSSOS.res (by simp [Act.chan]) hPQ',
      CCSStructCong.res_congr a hQ'Q,
      structEquiv_refl ccsCham {.res a Q}⟩
  | @sum_left P₁ P₂ Q T₁ T₂ R₁ R₂ C h1 hT1 _ hT2 h2 ih =>
    obtain ⟨X₁, X₂, Y₂, hX1, hsos, hXY, hY2⟩ := ih
    obtain ⟨CP, hCP⟩ := solution_cools_to_singleton C
    have hP_eq : FlatCong P₁ (.par X₁ CP) := by
      apply (flatCong_iff_structEquiv P₁ (.par X₁ CP)).mpr
      have h1' : StructEquiv ccsCham {P₁} (R₁ + C) := by
        rw [← hT1]; exact (flatStructEquiv_iff_ccsCham _ _).mp h1
      have hmid : StructEquiv ccsCham (R₁ + C) ({X₁} + {CP}) :=
        structEquiv_add ccsCham hX1 hCP
      have hcool : StructEquiv ccsCham ({X₁} + {CP}) {.par X₁ CP} :=
        Relation.ReflTransGen.single
          (HeatCoolStep.cool (coolStep_of_rule ccsCham (FlatHeatRule.split_par X₁ CP)))
      exact structEquiv_trans ccsCham h1' (structEquiv_trans ccsCham hmid hcool)
    have hQ_eq : FlatCong (.par Y₂ CP) Q := by
      apply (flatCong_iff_structEquiv (.par Y₂ CP) Q).mpr
      have hheat : StructEquiv ccsCham {.par Y₂ CP} ({Y₂} + {CP}) :=
        Relation.ReflTransGen.single
          (HeatCoolStep.heat (heatStep_of_rule ccsCham (FlatHeatRule.split_par Y₂ CP)))
      have hmid : StructEquiv ccsCham ({Y₂} + {CP}) (R₂ + C) :=
        structEquiv_add ccsCham hY2 (structEquiv_symm ccsCham hCP)
      have h2' : StructEquiv ccsCham (R₂ + C) {Q} := by
        rw [← hT2]; exact (flatStructEquiv_iff_ccsCham _ _).mp h2
      exact structEquiv_trans ccsCham hheat (structEquiv_trans ccsCham hmid h2')
    have hP_ccs : CCSStructCong P₁ (.par X₁ CP) := flatCong_to_ccsStructCong hP_eq
    obtain ⟨Q', hPQ', hQ'cong⟩ := (ccssos_harmony_ccsStructCong_bi hP_ccs).2 (CCSSOS.par_left hsos)
    have hQ'Q : CCSStructCong Q' Q :=
      CCSStructCong.trans hQ'cong
        (CCSStructCong.trans (CCSStructCong.par_congr hXY (.refl CP))
          (flatCong_to_ccsStructCong hQ_eq))
    exact ⟨.sum P₁ P₂, Q', Q,
      structEquiv_refl ccsCham {.sum P₁ P₂},
      CCSSOS.sum_left hPQ',
      hQ'Q,
      structEquiv_refl ccsCham {Q}⟩
  | @sum_right P₁ P₂ Q T₁ T₂ R₁ R₂ C h1 hT1 _ hT2 h2 ih =>
    obtain ⟨X₁, X₂, Y₂, hX1, hsos, hXY, hY2⟩ := ih
    obtain ⟨CP, hCP⟩ := solution_cools_to_singleton C
    have hP_eq : FlatCong P₂ (.par X₁ CP) := by
      apply (flatCong_iff_structEquiv P₂ (.par X₁ CP)).mpr
      have h1' : StructEquiv ccsCham {P₂} (R₁ + C) := by
        rw [← hT1]; exact (flatStructEquiv_iff_ccsCham _ _).mp h1
      have hmid : StructEquiv ccsCham (R₁ + C) ({X₁} + {CP}) :=
        structEquiv_add ccsCham hX1 hCP
      have hcool : StructEquiv ccsCham ({X₁} + {CP}) {.par X₁ CP} :=
        Relation.ReflTransGen.single
          (HeatCoolStep.cool (coolStep_of_rule ccsCham (FlatHeatRule.split_par X₁ CP)))
      exact structEquiv_trans ccsCham h1' (structEquiv_trans ccsCham hmid hcool)
    have hQ_eq : FlatCong (.par Y₂ CP) Q := by
      apply (flatCong_iff_structEquiv (.par Y₂ CP) Q).mpr
      have hheat : StructEquiv ccsCham {.par Y₂ CP} ({Y₂} + {CP}) :=
        Relation.ReflTransGen.single
          (HeatCoolStep.heat (heatStep_of_rule ccsCham (FlatHeatRule.split_par Y₂ CP)))
      have hmid : StructEquiv ccsCham ({Y₂} + {CP}) (R₂ + C) :=
        structEquiv_add ccsCham hY2 (structEquiv_symm ccsCham hCP)
      have h2' : StructEquiv ccsCham (R₂ + C) {Q} := by
        rw [← hT2]; exact (flatStructEquiv_iff_ccsCham _ _).mp h2
      exact structEquiv_trans ccsCham hheat (structEquiv_trans ccsCham hmid h2')
    have hP_ccs : CCSStructCong P₂ (.par X₁ CP) := flatCong_to_ccsStructCong hP_eq
    obtain ⟨Q', hPQ', hQ'cong⟩ := (ccssos_harmony_ccsStructCong_bi hP_ccs).2 (CCSSOS.par_left hsos)
    have hQ'Q : CCSStructCong Q' Q :=
      CCSStructCong.trans hQ'cong
        (CCSStructCong.trans (CCSStructCong.par_congr hXY (.refl CP))
          (flatCong_to_ccsStructCong hQ_eq))
    exact ⟨.sum P₁ P₂, Q', Q,
      structEquiv_refl ccsCham {.sum P₁ P₂},
      CCSSOS.sum_right hPQ',
      hQ'Q,
      structEquiv_refl ccsCham {Q}⟩

/-- **Backward Direction of Berry & Boudol Theorem 3.1 (`chamStep_to_ccssos_tau`):**
Every single CHAM transition `ChamStep ccsCham {P} {Q}` reflects directly back to a silent SOS
transition `CCSSOS P .tau Q'` from `P` itself, with `CCSStructCong Q' Q`! -/
theorem chamStep_to_ccssos_tau {P Q : CCSProc} (h : ChamStep ccsCham {P} {Q}) :
    ∃ Q' : CCSProc, CCSSOS P .tau Q' ∧ CCSStructCong Q' Q := by
  rcases h with ⟨T₁, T₂, h1, hreact, h2⟩
  rcases hreact with ⟨C, hrule⟩
  obtain ⟨X₁, X₂, Y₂, hX1, hsos, hXY, hY2⟩ := ccsChamReact_to_ccssos_tau hrule
  obtain ⟨CP, hCP⟩ := solution_cools_to_singleton C
  have hP_eq : FlatCong P (.par X₁ CP) := by
    apply (flatCong_iff_structEquiv P (.par X₁ CP)).mpr
    have hmid : StructEquiv ccsCham (_ + C) ({X₁} + {CP}) :=
      structEquiv_add ccsCham hX1 hCP
    have hcool : StructEquiv ccsCham ({X₁} + {CP}) {.par X₁ CP} :=
      Relation.ReflTransGen.single
        (HeatCoolStep.cool (coolStep_of_rule ccsCham (FlatHeatRule.split_par X₁ CP)))
    exact structEquiv_trans ccsCham h1 (structEquiv_trans ccsCham hmid hcool)
  have hQ_eq : FlatCong (.par Y₂ CP) Q := by
    apply (flatCong_iff_structEquiv (.par Y₂ CP) Q).mpr
    have hheat : StructEquiv ccsCham {.par Y₂ CP} ({Y₂} + {CP}) :=
      Relation.ReflTransGen.single
        (HeatCoolStep.heat (heatStep_of_rule ccsCham (FlatHeatRule.split_par Y₂ CP)))
    have hmid : StructEquiv ccsCham ({Y₂} + {CP}) (_ + C) :=
      structEquiv_add ccsCham hY2 (structEquiv_symm ccsCham hCP)
    exact structEquiv_trans ccsCham hheat (structEquiv_trans ccsCham hmid h2)
  obtain ⟨Q', hPQ', hQ'cong⟩ :=
    (ccssos_harmony_ccsStructCong_bi (flatCong_to_ccsStructCong hP_eq)).2 (CCSSOS.par_left hsos)
  exact ⟨Q', hPQ', CCSStructCong.trans hQ'cong
    (CCSStructCong.trans (CCSStructCong.par_congr hXY (.refl CP))
      (flatCong_to_ccsStructCong hQ_eq))⟩

/-- **Exact Single-Step Bidirectional Equivalence (Berry & Boudol Theorem 3.1):**
A CCS process `P` reduces to `Q` in one silent SOS step modulo `CCSStructCong` if and only if
`{P}` reduces to `{Q}` in one `ccsCham` step modulo `CCSStructCong`! -/
theorem ccssos_tau_iff_chamStep_mod_cong (P Q : CCSProc) :
    (∃ Q' : CCSProc, CCSSOS P .tau Q' ∧ CCSStructCong Q' Q) ↔
    (∃ Q' : CCSProc, ChamStep ccsCham {P} {Q'} ∧ CCSStructCong Q' Q) := by
  constructor
  · rintro ⟨Q', hsos, hcong⟩
    exact ⟨Q', ccssos_tau_to_chamStep hsos, hcong⟩
  · rintro ⟨Q', hcham, hcong⟩
    obtain ⟨Q'', hsos, hcong'⟩ := chamStep_to_ccssos_tau hcham
    exact ⟨Q'', hsos, CCSStructCong.trans hcong' hcong⟩

/-- Multi-step silent CCS SOS reduction (`P —τ→* Q`). -/
def CCSTauStar : CCSProc → CCSProc → Prop :=
  Relation.ReflTransGen (fun P Q => CCSSOS P .tau Q)

/-- Multi-step silent CCS SOS reduction modulo structural congruence (`P —τ→*_≡ Q`). -/
def CCSTauStarMod (P Q : CCSProc) : Prop :=
  ∃ Q' : CCSProc, CCSTauStar P Q' ∧ CCSStructCong Q' Q

/-- Multi-step CHAM reduction between singleton process solutions modulo structural congruence. -/
def ChamStepsMod (P Q : CCSProc) : Prop :=
  ∃ Q' : CCSProc, ChamSteps ccsCham {P} {Q'} ∧ CCSStructCong Q' Q

/-- Direct multi-step forward lifting: every silent CCS reduction `P —τ→* Q` lifts verbatim to
`ChamSteps ccsCham {P} {Q}`. -/
theorem ccsTauStar_to_chamSteps {P Q : CCSProc} (h : CCSTauStar P Q) :
    ChamSteps ccsCham {P} {Q} := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (ccssos_tau_to_chamStep hstep)

/-- Helper: every `ChamSteps ccsCham {P} S` has a cooled process `Q` with `S ⇌ {Q}` and a
corresponding `CCSTauStar P Q'` with `CCSStructCong Q' Q`. -/
theorem chamSteps_to_ccsTauStarMod_aux {S₁ S₂ : Solution CCSProc}
    (h : ChamSteps ccsCham S₁ S₂) :
    ∀ P : CCSProc, StructEquiv ccsCham S₁ {P} →
      ∃ Q' Q : CCSProc, CCSTauStar P Q' ∧ CCSStructCong Q' Q ∧ StructEquiv ccsCham S₂ {Q} := by
  induction h with
  | refl =>
    intro P hP
    exact ⟨P, P, Relation.ReflTransGen.refl, .refl P, hP⟩
  | @tail Sm Sn _ hstep ih =>
    intro P hP
    obtain ⟨Q', Q, hstar, hcong, hQ⟩ := ih P hP
    obtain ⟨R, hR⟩ := solution_cools_to_singleton Sn
    have hstepQR : ChamStep ccsCham {Q} {R} :=
      chamStep_of_structEquiv ccsCham (structEquiv_symm ccsCham hQ) hstep hR
    obtain ⟨R', hsosQR', hcongR'R⟩ := chamStep_to_ccssos_tau hstepQR
    obtain ⟨Q'', hsosQ'Q'', hcongQ''R'⟩ := (ccssos_harmony_ccsStructCong_bi hcong).2 hsosQR'
    exact ⟨Q'', R, Relation.ReflTransGen.tail hstar hsosQ'Q'',
      CCSStructCong.trans hcongQ''R' hcongR'R, hR⟩

/-- **Exact Multi-Step Bidirectional `CCS ↔ CHAM` Equivalence:**
For all CCS processes `P, Q`, `CCSTauStarMod P Q ↔ ChamStepsMod P Q`! -/
theorem ccssos_tau_star_iff_chamSteps (P Q : CCSProc) :
    CCSTauStarMod P Q ↔ ChamStepsMod P Q := by
  constructor
  · rintro ⟨Q', hstar, hcong⟩
    exact ⟨Q', ccsTauStar_to_chamSteps hstar, hcong⟩
  · rintro ⟨Q', hcham, hcong⟩
    obtain ⟨R', R, hstar, hR'R, hQ'R⟩ := chamSteps_to_ccsTauStarMod_aux hcham P (structEquiv_refl ccsCham {P})
    have hRQ' : FlatCong R Q' := (flatCong_iff_structEquiv R Q').mpr (structEquiv_symm ccsCham hQ'R)
    exact ⟨R', hstar, CCSStructCong.trans hR'R (CCSStructCong.trans (flatCong_to_ccsStructCong hRQ') hcong)⟩

/-- **Strong Bisimulation Relation (Milner 1989):**
A binary relation `R` on `CCSProc` is a strong bisimulation when every `α`-transition (visible
or silent) of `P` is matched by an `α`-transition of `Q` reaching an `R`-related pair, and
symmetrically. -/
def IsStrongBisim (R : CCSProc → CCSProc → Prop) : Prop :=
  ∀ P Q, R P Q →
    (∀ α P', CCSSOS P α P' → ∃ Q', CCSSOS Q α Q' ∧ R P' Q') ∧
    (∀ α Q', CCSSOS Q α Q' → ∃ P', CCSSOS P α P' ∧ R P' Q')

/-- **Strong Bisimilarity (`StrongBisim P Q`, `P ∼ Q`):** `P` and `Q` are related by some
strong bisimulation `R`. -/
def StrongBisim (P Q : CCSProc) : Prop :=
  ∃ R : CCSProc → CCSProc → Prop, IsStrongBisim R ∧ R P Q

/-- `StrongBisim` is an equivalence relation on `CCSProc`. -/
theorem strongBisim_equivalence : Equivalence StrongBisim where
  refl P := ⟨Eq, by
    intro X Y h
    subst h
    exact ⟨fun _ P' hP => ⟨P', hP, rfl⟩, fun _ Q' hQ => ⟨Q', hQ, rfl⟩⟩, rfl⟩
  symm := by
    rintro P Q ⟨R, hR, hPQ⟩
    refine ⟨fun X Y => R Y X, ?_, hPQ⟩
    intro X Y hYX
    exact ⟨(hR Y X hYX).2, (hR Y X hYX).1⟩
  trans := by
    rintro P Q R ⟨R₁, hR₁, hPQ⟩ ⟨R₂, hR₂, hQR⟩
    refine ⟨fun X Z => ∃ Y, R₁ X Y ∧ R₂ Y Z, ?_, ⟨Q, hPQ, hQR⟩⟩
    intro X Z ⟨Y, hXY, hYZ⟩
    refine ⟨?_, ?_⟩
    · intro α X' hX'
      obtain ⟨Y', hY', h1⟩ := (hR₁ X Y hXY).1 α X' hX'
      obtain ⟨Z', hZ', h2⟩ := (hR₂ Y Z hYZ).1 α Y' hY'
      exact ⟨Z', hZ', ⟨Y', h1, h2⟩⟩
    · intro α Z' hZ'
      obtain ⟨Y', hY', h2⟩ := (hR₂ Y Z hYZ).2 α Z' hZ'
      obtain ⟨X', hX', h1⟩ := (hR₁ X Y hXY).2 α Y' hY'
      exact ⟨X', hX', ⟨Y', h1, h2⟩⟩

/-- **Structural Congruence Implies Strong Bisimilarity (`strongBisim_of_ccsStructCong`):**
Every `CCSStructCong`-equivalent pair (and hence every `FlatCong` / CHAM-structurally-equivalent
pair) is strongly bisimilar! -/
theorem strongBisim_of_ccsStructCong {P Q : CCSProc} (h : CCSStructCong P Q) :
    StrongBisim P Q :=
  ⟨CCSStructCong, fun _ _ hPQ =>
    ⟨fun _ _ h1 => (ccssos_harmony_ccsStructCong_bi hPQ).1 h1,
     fun _ _ h2 => (ccssos_harmony_ccsStructCong_bi hPQ).2 h2⟩, h⟩

/-- **Strong Bisimilarity Preservation by CHAM Steps (`ccsCham_preserves_strongBisim`):**
If `StrongBisim P₁ P₂` and `{P₁} ⟶_CHAM {Q₁}`, then there exists `Q₂` such that
`{P₂} ⟶_CHAM {Q₂}` and `StrongBisim Q₁ Q₂`! Moreover, every CHAM step `{P} ⟶_CHAM {Q}` is
matched by a silent SOS step `P —τ→ Q'` with `StrongBisim Q' Q`. -/
theorem ccsCham_preserves_strongBisim :
    (∀ {P₁ P₂ Q₁ : CCSProc}, StrongBisim P₁ P₂ → ChamStep ccsCham {P₁} {Q₁} →
      ∃ Q₂ : CCSProc, ChamStep ccsCham {P₂} {Q₂} ∧ StrongBisim Q₁ Q₂) ∧
    (∀ {P Q : CCSProc}, ChamStep ccsCham {P} {Q} →
      ∃ Q' : CCSProc, CCSSOS P .tau Q' ∧ StrongBisim Q' Q) := by
  refine ⟨?_, ?_⟩
  · intro P₁ P₂ Q₁ ⟨R, hR, hP12⟩ hcham
    obtain ⟨Q₁', hsos1, hcong1⟩ := chamStep_to_ccssos_tau hcham
    obtain ⟨Q₂, hsos2, hRQ⟩ := (hR P₁ P₂ hP12).1 .tau Q₁' hsos1
    refine ⟨Q₂, ccssos_tau_to_chamStep hsos2, ?_⟩
    have hbis1 : StrongBisim Q₁ Q₁' :=
      strongBisim_equivalence.symm (strongBisim_of_ccsStructCong hcong1)
    exact strongBisim_equivalence.trans hbis1 ⟨R, hR, hRQ⟩
  · intro P Q hcham
    obtain ⟨Q', hsos, hcong⟩ := chamStep_to_ccssos_tau hcham
    exact ⟨Q', hsos, strongBisim_of_ccsStructCong hcong⟩

/-- **Flagship Theorem 1 (Berry & Boudol 1992, Theorem 3.1 — Bidirectional `CCS ↔ CHAM`
Operational Equivalence & Strong Bisimilarity):**
Packages single-step exact simulation (`ccssos_tau_to_chamStep`, `chamStep_to_ccssos_tau`,
`ccssos_tau_iff_chamStep_mod_cong`), multi-step reduction equivalence
(`ccssos_tau_star_iff_chamSteps`), structural-congruence exactness (`flatCong_iff_structEquiv`),
and strong-bisimilarity preservation (`ccsCham_preserves_strongBisim`). -/
theorem bb92_ccs_cham_operational_equiv :
    (∀ P Q : CCSProc, CCSSOS P .tau Q → ChamStep ccsCham {P} {Q}) ∧
    (∀ P Q : CCSProc, ChamStep ccsCham {P} {Q} →
      ∃ Q' : CCSProc, CCSSOS P .tau Q' ∧ CCSStructCong Q' Q) ∧
    (∀ P Q : CCSProc, CCSTauStarMod P Q ↔ ChamStepsMod P Q) ∧
    (∀ P Q : CCSProc, FlatCong P Q ↔ StructEquiv ccsCham {P} {Q}) ∧
    (∀ P₁ P₂ Q₁ : CCSProc, StrongBisim P₁ P₂ → ChamStep ccsCham {P₁} {Q₁} →
      ∃ Q₂ : CCSProc, ChamStep ccsCham {P₂} {Q₂} ∧ StrongBisim Q₁ Q₂) :=
  ⟨fun _ _ h => ccssos_tau_to_chamStep h,
   fun _ _ h => chamStep_to_ccssos_tau h,
   ccssos_tau_star_iff_chamSteps,
   flatCong_iff_structEquiv,
   fun _ _ _ h1 h2 => ccsCham_preserves_strongBisim.1 h1 h2⟩

/-! ## Section 2: Flagship Theorem 2 — Verified Gamma / Chemical-Multiset `gcd` Machine -/

/-- Primitive reaction rules of the **Gamma / Berry–Boudol Chemical GCD Machine (`GcdReactRule`)**:
1. `sub`: `{x, y} ⟶ {x - y, y}` whenever `0 < y ∧ y < x` (Euclidean subtraction on any two
   unequal positive molecules in the soup),
2. `dedup`: `{x, x} ⟶ {x}` whenever `0 < x` (annihilating equal duplicate molecules so the
   final inert solution is the exact singleton `{Nat.gcd a b}`). -/
inductive GcdReactRule : Solution ℕ → Solution ℕ → Prop
  | sub {x y : ℕ} : 0 < y → y < x → GcdReactRule ({x} + {y}) ({x - y} + {y})
  | dedup {x : ℕ} : 0 < x → GcdReactRule ({x} + {x}) {x}

/-- The **Gamma / Chemical GCD CHAM (`gcdCham : CHAM ℕ`)**: pure multiset rewriting with no
heating rules (`heatRule := False`) and reaction rule `GcdReactRule`. -/
def gcdCham : CHAM ℕ where
  heatRule := fun _ _ => False
  reactRule := GcdReactRule

/-- In `gcdCham` (which has no heating rules), `StructEquiv gcdCham` is literal equality. -/
theorem gcdCham_structEquiv_iff_eq (S₁ S₂ : Solution ℕ) :
    StructEquiv gcdCham S₁ S₂ ↔ S₁ = S₂ := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hstep _ =>
      cases hstep with
      | heat hh => rcases hh with ⟨_, hr⟩; exact hr.elim
      | cool hc => rcases hc with ⟨_, hr⟩; exact hr.elim
  · rintro rfl; exact structEquiv_refl gcdCham S₁

/-- In `gcdCham`, full `ChamStep gcdCham` coincides identically with `ReactStep gcdCham`. -/
theorem gcdCham_chamStep_iff_reactStep (S₁ S₂ : Solution ℕ) :
    ChamStep gcdCham S₁ S₂ ↔ ReactStep gcdCham S₁ S₂ := by
  constructor
  · rintro ⟨T₁, T₂, h1, hreact, h2⟩
    rw [(gcdCham_structEquiv_iff_eq S₁ T₁).mp h1, ← (gcdCham_structEquiv_iff_eq T₂ S₂).mp h2]
    exact hreact
  · exact chamStep_of_reactStep gcdCham

/-- Sum of all natural numbers in a chemical solution `S : Solution ℕ` (termination measure). -/
def solSum (S : Solution ℕ) : ℕ :=
  S.sum

/-- GCD of all natural numbers in a chemical solution `S : Solution ℕ` (defined via commutative
associative fold of `Nat.gcd` starting from `0`). -/
def solutionGcd (S : Solution ℕ) : ℕ :=
  Multiset.fold Nat.gcd 0 S

/-- Predicate asserting that a chemical solution `S : Solution ℕ` is nonempty and every molecule
is strictly positive (`0 < x`). -/
def AllPosNonempty (S : Solution ℕ) : Prop :=
  S ≠ 0 ∧ ∀ x ∈ S, 0 < x

/-- `solutionGcd 0 = 0`. -/
@[simp] theorem solutionGcd_zero : solutionGcd 0 = 0 := rfl

/-- `solutionGcd {x} = x`. -/
@[simp] theorem solutionGcd_singleton (x : ℕ) : solutionGcd {x} = x := by
  unfold solutionGcd
  rw [Multiset.fold_singleton]
  exact Nat.gcd_zero_right x

/-- `solutionGcd (S₁ + S₂) = Nat.gcd (solutionGcd S₁) (solutionGcd S₂)`. -/
theorem solutionGcd_add (S₁ S₂ : Solution ℕ) :
    solutionGcd (S₁ + S₂) = Nat.gcd (solutionGcd S₁) (solutionGcd S₂) := by
  induction S₁ using Multiset.induction_on with
  | empty => simp [solutionGcd]
  | cons a s ih =>
    unfold solutionGcd at ih ⊢
    rw [Multiset.cons_add, Multiset.fold_cons_left, Multiset.fold_cons_left, ih, Nat.gcd_assoc]

/-- `solutionGcd ({a} + {b}) = Nat.gcd a b`. -/
theorem solutionGcd_pair (a b : ℕ) : solutionGcd ({a} + {b}) = Nat.gcd a b := by
  rw [solutionGcd_add, solutionGcd_singleton, solutionGcd_singleton]

/-- **Exact GCD Invariance (`gcdCham_preserves_solutionGcd`):**
Every single-step reaction in `gcdCham` strictly preserves `solutionGcd S`. -/
theorem gcdCham_preserves_solutionGcd {S₁ S₂ : Solution ℕ}
    (h : ReactStep gcdCham S₁ S₂) : solutionGcd S₂ = solutionGcd S₁ := by
  rcases h with ⟨C, hrule⟩
  rw [solutionGcd_add, solutionGcd_add]
  congr 1
  cases hrule with
  | @sub x y hy hlt =>
    rw [solutionGcd_pair, solutionGcd_pair]
    have hle : y ≤ x := Nat.le_of_lt hlt
    exact Nat.gcd_sub_self_left hle
  | @dedup x hx =>
    rw [solutionGcd_singleton, solutionGcd_pair, Nat.gcd_self]

/-- Multi-step GCD invariance (`ReactSteps gcdCham S₁ S₂ → solutionGcd S₂ = solutionGcd S₁`). -/
theorem gcdCham_steps_preserves_solutionGcd {S₁ S₂ : Solution ℕ}
    (h : ReactSteps gcdCham S₁ S₂) : solutionGcd S₂ = solutionGcd S₁ := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact (gcdCham_preserves_solutionGcd hstep).trans ih

/-- **Positivity & Nonemptiness Invariance (`gcdCham_preserves_allPos`):**
Every single-step reaction in `gcdCham` preserves `AllPosNonempty`. -/
theorem gcdCham_preserves_allPos {S₁ S₂ : Solution ℕ}
    (h : ReactStep gcdCham S₁ S₂) (hpos : AllPosNonempty S₁) : AllPosNonempty S₂ := by
  rcases h with ⟨C, hrule⟩
  cases hrule with
  | @sub x y hy hlt =>
    refine ⟨?_, ?_⟩
    · intro h0
      have hy_mem : y ∈ (({x - y} + {y}) + C : Solution ℕ) := by simp
      rw [h0] at hy_mem
      exact Multiset.notMem_zero y hy_mem
    · intro z hz
      simp only [Multiset.mem_add, Multiset.mem_singleton] at hz
      rcases hz with (rfl | rfl) | hC
      · omega
      · exact hy
      · exact hpos.2 z (by simp [hC])
  | @dedup x hx =>
    refine ⟨?_, ?_⟩
    · intro h0
      have hx_mem : x ∈ ({x} + C : Solution ℕ) := by simp
      rw [h0] at hx_mem
      exact Multiset.notMem_zero x hx_mem
    · intro z hz
      simp only [Multiset.mem_add, Multiset.mem_singleton] at hz
      rcases hz with rfl | hC
      · exact hx
      · exact hpos.2 z (by simp [hC])

/-- **Strict Monotonicity of `solSum` (`gcdCham_sum_decreases`):**
Every single-step reaction in `gcdCham` strictly decreases the multiset sum `solSum S`! -/
theorem gcdCham_sum_decreases {S₁ S₂ : Solution ℕ}
    (h : ReactStep gcdCham S₁ S₂) : solSum S₂ < solSum S₁ := by
  rcases h with ⟨C, hrule⟩
  cases hrule with
  | @sub x y hy hlt =>
    simp only [solSum, Multiset.sum_add, Multiset.sum_singleton]
    omega
  | @dedup x hx =>
    simp only [solSum, Multiset.sum_add, Multiset.sum_singleton]
    omega

/-- **Strong Normalization / Well-Founded Termination (`gcdCham_wellFounded`):**
The inverse `gcdCham` reaction relation is well-founded (no infinite reaction sequence exists). -/
theorem gcdCham_wellFounded :
    WellFounded (fun S₂ S₁ : Solution ℕ => ReactStep gcdCham S₁ S₂) :=
  Subrelation.wf (fun h => gcdCham_sum_decreases h) (measure solSum).wf

/-- **Exact Halting / Inertness Characterization (`gcdCham_inert_iff_singleton`):**
A positive nonempty solution `S : Solution ℕ` is reaction-inert in `gcdCham` **if and only if**
`S = {solutionGcd S}` (a singleton containing the exact GCD of `S`)! -/
theorem gcdCham_inert_iff_singleton {S : Solution ℕ} (hpos : AllPosNonempty S) :
    (∀ S', ¬ ReactStep gcdCham S S') ↔ S = {solutionGcd S} := by
  constructor
  · intro hin
    have hcard_pos : 0 < S.card := Multiset.card_pos.mpr hpos.1
    by_cases hcard1 : S.card = 1
    · obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp hcard1
      simp
    · exfalso
      have hcard2 : 2 ≤ S.card := by omega
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hpos.1
      have hsplit1 : S = {x} + S.erase x := by simpa using (Multiset.cons_erase hx).symm
      have hne2 : S.erase x ≠ 0 := by
        intro h0
        have hc : S.card = 1 := by rw [hsplit1, h0]; simp
        exact hcard1 hc
      obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hne2
      have hsplit2 : S.erase x = {y} + (S.erase x).erase y := by
        simpa using (Multiset.cons_erase hy).symm
      set C := (S.erase x).erase y
      have hS : S = ({x} + {y}) + C := by
        rw [hsplit1, hsplit2, add_assoc]
      have hxpos : 0 < x := hpos.2 x hx
      have hypos : 0 < y := hpos.2 y (Multiset.mem_of_mem_erase hy)
      rcases lt_trichotomy y x with hlt | heq | hgt
      · exact hin _ (by rw [hS]; exact ReactStep.ctx C (GcdReactRule.sub hypos hlt))
      · subst heq
        exact hin _ (by rw [hS]; exact ReactStep.ctx C (GcdReactRule.dedup hxpos))
      · have hS' : S = ({y} + {x}) + C := by
          rw [hS]
          congr 1
          exact add_comm ({x} : Solution ℕ) ({y} : Solution ℕ)
        exact hin _ (by rw [hS']; exact ReactStep.ctx C (GcdReactRule.sub hxpos hgt))
  · intro hsing S' hstep
    have hcard_eq : S.card = 1 := by rw [hsing]; simp
    rcases hstep with ⟨C, hrule⟩
    cases hrule with
    | sub _ _ =>
      have hc := congrArg Multiset.card hsing
      simp at hc
    | dedup _ =>
      have hc := congrArg Multiset.card hsing
      simp at hc

/-- **Universal Termination at `{solutionGcd S}` (`gcdCham_reaches_singleton_gcd`):**
Every positive nonempty solution `S` reduces in finitely many `gcdCham` steps to the unique
inert singleton `{solutionGcd S}`! -/
theorem gcdCham_reaches_singleton_gcd (S : Solution ℕ) (hpos : AllPosNonempty S) :
    ReactSteps gcdCham S {solutionGcd S} := by
  induction hn : solSum S using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hstep : ∃ S', ReactStep gcdCham S S'
    · rcases hstep with ⟨S', hS'⟩
      have hlt : solSum S' < n := by rw [← hn]; exact gcdCham_sum_decreases hS'
      have hpos' : AllPosNonempty S' := gcdCham_preserves_allPos hS' hpos
      have htail : ReactSteps gcdCham S' {solutionGcd S'} := ih (solSum S') hlt S' hpos' rfl
      rw [gcdCham_preserves_solutionGcd hS'] at htail
      exact Relation.ReflTransGen.head hS' htail
    · have hin : ∀ S', ¬ ReactStep gcdCham S S' := fun S' h => hstep ⟨S', h⟩
      have hsing : S = {solutionGcd S} := (gcdCham_inert_iff_singleton hpos).mp hin
      rw [← hsing]
      exact Relation.ReflTransGen.refl

/-- **Chemical GCD Correctness for Pairs (`gcdCham_computes_pair_gcd`):**
For all positive natural numbers `a, b > 0`, the two-molecule solution `{a, b}` reduces in
`gcdCham` to the unique inert singleton `{Nat.gcd a b}`! -/
theorem gcdCham_computes_pair_gcd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ReactSteps gcdCham ({a} + {b}) {Nat.gcd a b} ∧
    IsReactInert gcdCham {Nat.gcd a b} := by
  have hpos : AllPosNonempty ({a} + {b}) := by
    refine ⟨by simp, ?_⟩
    intro z hz
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hreach := gcdCham_reaches_singleton_gcd ({a} + {b}) hpos
  rw [solutionGcd_pair] at hreach
  have hgpos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hin : ∀ S', ¬ ReactStep gcdCham {Nat.gcd a b} S' := by
    have hpos_g : AllPosNonempty {Nat.gcd a b} := ⟨by simp, by simpa using hgpos⟩
    exact (gcdCham_inert_iff_singleton hpos_g).mpr (by simp)
  refine ⟨hreach, fun S' hcham => hin S' ((gcdCham_chamStep_iff_reactStep _ _).mp hcham)⟩

/-- **Global Confluence (Church–Rosser) of `gcdCham` on Positive Nonempty Solutions
(`gcdCham_confluent`):**
If `S ⟶* S₁` and `S ⟶* S₂` from any positive nonempty solution `S`, then both `S₁` and `S₂`
converge to the exact same singleton `{solutionGcd S}`! -/
theorem gcdCham_confluent {S S₁ S₂ : Solution ℕ} (hpos : AllPosNonempty S)
    (h₁ : ReactSteps gcdCham S S₁) (h₂ : ReactSteps gcdCham S S₂) :
    ∃ T : Solution ℕ, ReactSteps gcdCham S₁ T ∧ ReactSteps gcdCham S₂ T := by
  have liftPos : ∀ {A B : Solution ℕ}, ReactSteps gcdCham A B →
      AllPosNonempty A → AllPosNonempty B := by
    intro A B h hA
    induction h with
    | refl => exact hA
    | tail _ hs ih => exact gcdCham_preserves_allPos hs ih
  have hpos₁ := liftPos h₁ hpos
  have hpos₂ := liftPos h₂ hpos
  refine ⟨{solutionGcd S}, ?_, ?_⟩
  · rw [← gcdCham_steps_preserves_solutionGcd h₁]
    exact gcdCham_reaches_singleton_gcd S₁ hpos₁
  · rw [← gcdCham_steps_preserves_solutionGcd h₂]
    exact gcdCham_reaches_singleton_gcd S₂ hpos₂

/-- **Flagship Theorem 2 (Gamma / Berry–Boudol Chemical-Multiset `gcd` Verification):**
Unites exact GCD invariance, well-founded termination via strict sum decrease, halting
uniqueness, pair correctness `{a, b} ⟶* {Nat.gcd a b}`, and full confluence! -/
theorem bb92_chemical_gcd_theorem :
    (∀ {S₁ S₂}, ReactStep gcdCham S₁ S₂ → solutionGcd S₂ = solutionGcd S₁ ∧ solSum S₂ < solSum S₁) ∧
    WellFounded (fun S₂ S₁ : Solution ℕ => ReactStep gcdCham S₁ S₂) ∧
    (∀ {S}, AllPosNonempty S → ((∀ S', ¬ ReactStep gcdCham S S') ↔ S = {solutionGcd S})) ∧
    (∀ {a b : ℕ}, 0 < a → 0 < b →
      ReactSteps gcdCham ({a} + {b}) {Nat.gcd a b} ∧ IsReactInert gcdCham {Nat.gcd a b}) ∧
    (∀ {S S₁ S₂}, AllPosNonempty S →
      ReactSteps gcdCham S S₁ → ReactSteps gcdCham S S₂ →
      ∃ T, ReactSteps gcdCham S₁ T ∧ ReactSteps gcdCham S₂ T) :=
  ⟨fun h => ⟨gcdCham_preserves_solutionGcd h, gcdCham_sum_decreases h⟩,
   gcdCham_wellFounded,
   fun hpos => gcdCham_inert_iff_singleton hpos,
   fun ha hb => gcdCham_computes_pair_gcd ha hb,
   fun hpos h1 h2 => gcdCham_confluent hpos h1 h2⟩

/-! ## Section 3: Flagship Theorem 3 — Sharpness (No-Cooling & Membrane Isolation) + `decide` Witnesses -/

/-- **Heat-Only Transition (`HeatOnlyStep 𝒞 S₁ S₂`):**
Omits reversible cooling `↽`: allows only heating `⇀*`, one irreversible reaction `⟶_react`,
and optional further heating `⇀*`. -/
def HeatOnlyStep {M : Type*} (𝒞 : CHAM M) (S₁ S₂ : Solution M) : Prop :=
  ∃ T₁ T₂ : Solution M, HeatSteps 𝒞 S₁ T₁ ∧ ReactStep 𝒞 T₁ T₂ ∧ HeatSteps 𝒞 T₂ S₂

/-- **Sharpness Theorem 3a (Necessity of Reversible Cooling):**
Omitting reversible cooling breaks composition back into a single CCS process molecule:
in `ccsCham`, let `P₀ = (a.(b.0)) ‖ (ā.(c.0))`.
1. Under full `ccsCham` (with cooling), `{P₀}` reduces to `{b.0 ‖ c.0}` in one `ChamStep`.
2. Under `HeatOnlyStep` (heating + reaction only, NO cooling), `{P₀}` heats and reacts to
   `{b.0, c.0}` (2 flat molecules), yet NO `HeatOnlyStep` from `{P₀}` can EVER reach any
   singleton `{R}` for ANY `R : CCSProc`! -/
theorem no_cooling_breaks_single_proc_composition :
    let P₀ : CCSProc := .par (.pref (.inp 0) (.pref (.inp 1) .nil))
                             (.pref (.out 0) (.pref (.inp 2) .nil))
    let Q₀ : CCSProc := .par (.pref (.inp 1) .nil) (.pref (.inp 2) .nil)
    ChamStep ccsCham {P₀} {Q₀} ∧
    HeatOnlyStep ccsCham {P₀} ({.pref (.inp 1) .nil} + {.pref (.inp 2) .nil}) ∧
    (∀ R : CCSProc, ¬ HeatOnlyStep ccsCham {P₀} {R}) := by
  intro P₀ Q₀
  have hcomp0 : Act.IsComp (.inp 0) (.out 0) := rfl
  have hfull : ChamStep ccsCham {P₀} {Q₀} :=
    ccssos_tau_to_chamStep
      (CCSSOS.par_sync hcomp0 (CCSSOS.pref (.inp 0) (.pref (.inp 1) .nil))
                              (CCSSOS.pref (.out 0) (.pref (.inp 2) .nil)))
  have hheat_reach : HeatOnlyStep ccsCham {P₀} ({.pref (.inp 1) .nil} + {.pref (.inp 2) .nil}) := by
    have hs1 : HeatSteps ccsCham {P₀}
        ({.pref (.inp 0) (.pref (.inp 1) .nil)} + {.pref (.out 0) (.pref (.inp 2) .nil)}) :=
      Relation.ReflTransGen.single
        (heatStep_of_rule ccsCham (FlatHeatRule.split_par
          (.pref (.inp 0) (.pref (.inp 1) .nil)) (.pref (.out 0) (.pref (.inp 2) .nil))))
    have hr1 : ReactStep ccsCham
        ({.pref (.inp 0) (.pref (.inp 1) .nil)} + {.pref (.out 0) (.pref (.inp 2) .nil)})
        ({.pref (.inp 1) .nil} + {.pref (.inp 2) .nil}) :=
      ccsCham_handshake_pref (α := .inp 0) (β := .out 0) hcomp0
        (.pref (.inp 1) .nil) (.pref (.inp 2) .nil)
    exact ⟨_, _, hs1, hr1, Relation.ReflTransGen.refl⟩
  refine ⟨hfull, hheat_reach, ?_⟩
  intro R ⟨T₁, T₂, h1, hreact, h2⟩
  -- Step 1: Every `HeatSteps` from `{P₀}` reaches only `{P₀}` or `{a.(b.0), ā.(c.0)}`.
  have hT1_cases : ∀ {U : Solution CCSProc}, HeatSteps ccsCham {P₀} U →
      U = {P₀} ∨
      U = {.pref (.inp 0) (.pref (.inp 1) .nil)} + {.pref (.out 0) (.pref (.inp 2) .nil)} := by
    intro U hh
    induction hh with
    | refl => left; rfl
    | @tail U V _ hstep ih =>
      rcases ih with rfl | rfl
      · generalize hU : ({P₀} : Solution CCSProc) = X at hstep
        cases hstep with
        | @ctx S₁ S₂ C hrule =>
          cases hrule with
          | split_par A B =>
            have hC0 : C = 0 := by
              have hc := congrArg Multiset.card hU
              simp at hc
              exact hc
            subst hC0
            simp only [add_zero] at hU ⊢
            have hpar : CCSProc.par A B = P₀ := Multiset.singleton_inj.mp hU.symm
            dsimp only [P₀] at hpar
            cases hpar
            right; rfl
          | drop_nil =>
            exfalso
            have hmem : CCSProc.nil ∈ ({P₀} : Solution CCSProc) := by
              rw [hU]; simp
            simp [P₀] at hmem
      · exfalso
        have hflat : IsFlatSol ({.pref (.inp 0) (.pref (.inp 1) .nil)} +
                                {.pref (.out 0) (.pref (.inp 2) .nil)}) := by
          intro m hm
          simp only [Multiset.mem_add, Multiset.mem_singleton] at hm
          rcases hm with rfl | rfl <;> trivial
        exact ((isHeatInert_ccsCham_iff _).mpr hflat) V hstep
  -- Step 2: Check both cases of `T₁`: `{P₀}` has NO `ReactStep` at all, while
  -- `{a.(b.0), ā.(c.0)}` reacts ONLY to `{b.0, c.0}`!
  have hT2_eq : T₂ = {.pref (.inp 1) .nil} + {.pref (.inp 2) .nil} := by
    rcases hT1_cases h1 with rfl | rfl
    · exfalso
      generalize hX : ({P₀} : Solution CCSProc) = X at hreact
      cases hreact with
      | @ctx R₁ R₂ C hrule =>
        cases hrule with
        | sync _ _ _ =>
          have hc := congrArg Multiset.card hX
          simp at hc
        | @tau_guard M _ htau =>
          have hC0 : C = 0 := by
            have hc := congrArg Multiset.card hX
            simp at hc
            exact hc
          subst hC0
          simp only [add_zero] at hX
          have heq : M = P₀ := Multiset.singleton_inj.mp hX.symm
          rw [heq] at htau
          dsimp only [P₀] at htau
          cases htau
        | @res_internal b X₀ _ _ _ _ _ _ _ _ _ _ _ =>
          have hC0 : C = 0 := by
            have hc := congrArg Multiset.card hX
            simp at hc
            exact hc
          subst hC0
          simp only [add_zero] at hX
          have heq : CCSProc.res b X₀ = P₀ := Multiset.singleton_inj.mp hX.symm
          dsimp only [P₀] at heq
          cases heq
        | @sum_left X₁ X₂ _ _ _ _ _ _ _ _ _ _ _ =>
          have hC0 : C = 0 := by
            have hc := congrArg Multiset.card hX
            simp at hc
            exact hc
          subst hC0
          simp only [add_zero] at hX
          have heq : CCSProc.sum X₁ X₂ = P₀ := Multiset.singleton_inj.mp hX.symm
          dsimp only [P₀] at heq
          cases heq
        | @sum_right X₁ X₂ _ _ _ _ _ _ _ _ _ _ _ =>
          have hC0 : C = 0 := by
            have hc := congrArg Multiset.card hX
            simp at hc
            exact hc
          subst hC0
          simp only [add_zero] at hX
          have heq : CCSProc.sum X₁ X₂ = P₀ := Multiset.singleton_inj.mp hX.symm
          dsimp only [P₀] at heq
          cases heq
    · generalize hX : ({.pref (.inp 0) (.pref (.inp 1) .nil)} +
                       {.pref (.out 0) (.pref (.inp 2) .nil)} : Solution CCSProc) = X at hreact
      cases hreact with
      | @ctx R₁ R₂ C hrule =>
        cases hrule with
        | @tau_guard M _ htau =>
          have hmem : M ∈ ({.pref (.inp 0) (.pref (.inp 1) .nil)} +
                           {.pref (.out 0) (.pref (.inp 2) .nil)} : Solution CCSProc) := by
            rw [hX]; simp
          simp only [Multiset.mem_add, Multiset.mem_singleton] at hmem
          rcases hmem with rfl | rfl <;> cases htau
        | @res_internal b X₀ _ _ _ _ _ _ _ _ _ _ _ =>
          have hmem : CCSProc.res b X₀ ∈ ({.pref (.inp 0) (.pref (.inp 1) .nil)} +
                                          {.pref (.out 0) (.pref (.inp 2) .nil)} : Solution CCSProc) := by
            rw [hX]; simp
          simp at hmem
        | @sum_left X₁ X₂ _ _ _ _ _ _ _ _ _ _ _ =>
          have hmem : CCSProc.sum X₁ X₂ ∈ ({.pref (.inp 0) (.pref (.inp 1) .nil)} +
                                           {.pref (.out 0) (.pref (.inp 2) .nil)} : Solution CCSProc) := by
            rw [hX]; simp
          simp at hmem
        | @sum_right X₁ X₂ _ _ _ _ _ _ _ _ _ _ _ =>
          have hmem : CCSProc.sum X₁ X₂ ∈ ({.pref (.inp 0) (.pref (.inp 1) .nil)} +
                                           {.pref (.out 0) (.pref (.inp 2) .nil)} : Solution CCSProc) := by
            rw [hX]; simp
          simp at hmem
        | @sync M₁ M₂ K₁ K₂ α β hcomp hs1 hs2 =>
          have hC0 : C = 0 := by
            have hc := congrArg Multiset.card hX
            simp at hc
            exact hc
          subst hC0
          have hm1 : M₁ ∈ ({.pref (.inp 0) (.pref (.inp 1) .nil)} +
                           {.pref (.out 0) (.pref (.inp 2) .nil)} : Solution CCSProc) := by
            rw [hX]; simp
          have hm2 : M₂ ∈ ({.pref (.inp 0) (.pref (.inp 1) .nil)} +
                           {.pref (.out 0) (.pref (.inp 2) .nil)} : Solution CCSProc) := by
            rw [hX]; simp
          simp only [Multiset.mem_add, Multiset.mem_singleton] at hm1 hm2
          rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
          · rcases ccssos_pref_inv hs1 with ⟨rfl, rfl⟩
            rcases ccssos_pref_inv hs2 with ⟨rfl, rfl⟩
            cases hcomp
          · rcases ccssos_pref_inv hs1 with ⟨rfl, rfl⟩
            rcases ccssos_pref_inv hs2 with ⟨rfl, rfl⟩
            simp
          · rcases ccssos_pref_inv hs1 with ⟨rfl, rfl⟩
            rcases ccssos_pref_inv hs2 with ⟨rfl, rfl⟩
            simp [add_comm]
          · rcases ccssos_pref_inv hs1 with ⟨rfl, rfl⟩
            rcases ccssos_pref_inv hs2 with ⟨rfl, rfl⟩
            cases hcomp
  -- Step 3: `{b.0, c.0}` is heat-inert! So `HeatSteps ccsCham T₂ {R}` forces `{b.0, c.0} = {R}`,
  -- contradicting cardinality `2 ≠ 1`!
  rw [hT2_eq] at h2
  have hflat2 : IsFlatSol ({.pref (.inp 1) .nil} + {.pref (.inp 2) .nil}) := by
    intro m hm
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> trivial
  have h2_eq : ∀ {X Y : Solution CCSProc}, HeatSteps ccsCham X Y →
      IsHeatInert ccsCham X → X = Y := by
    intro X Y hh hin
    cases hh using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ => exact (hin _ hstep).elim
  have hcard := congrArg Multiset.card (h2_eq h2 ((isHeatInert_ccsCham_iff _).mpr hflat2))
  simp at hcard

/-- **Sharpness Theorem 3b (Membrane-Isolation / Scoping Sharpness):**
In `ccsCham`, a channel-restricted membrane `(a.P) \ a` completely isolates its internal action
`a` from any external complementary partner `ā.Q`: whenever `P` has no internal silent step
(in particular for `P = 0`), the combined solution `{(a.P) \ a, ā.Q}` is strictly
**reaction-inert** (`IsReactInert ccsCham {(.res a (.pref (.inp a) P)), (.pref (.out a) Q)}`),
and likewise `{(a.P) \ a ‖ ā.Q}` is reaction-inert! -/
theorem membrane_restriction_blocks_external_sync (a : ℕ) (P Q : CCSProc) :
    IsReactInert ccsCham ({.res a (.pref (.inp a) P)} + {.pref (.out a) Q}) ∧
    IsReactInert ccsCham {.par (.res a (.pref (.inp a) P)) (.pref (.out a) Q)} := by
  have h_no_res_sos : ∀ {α : Act} {R : CCSProc}, ¬ CCSSOS (.res a (.pref (.inp a) P)) α R := by
    intro α R h
    cases h with
    | res hne hinner =>
      cases hinner
      exact hne rfl
  have hin_pair : IsReactInert ccsCham ({.res a (.pref (.inp a) P)} + {.pref (.out a) Q}) := by
    intro S' hcham
    obtain ⟨Q', hQ'⟩ := solution_cools_to_singleton S'
    have hcool_src : StructEquiv ccsCham
        {.par (.res a (.pref (.inp a) P)) (.pref (.out a) Q)}
        ({.res a (.pref (.inp a) P)} + {.pref (.out a) Q}) :=
      Relation.ReflTransGen.single
        (HeatCoolStep.heat (heatStep_of_rule ccsCham (FlatHeatRule.split_par _ _)))
    have hcham_single : ChamStep ccsCham
        {.par (.res a (.pref (.inp a) P)) (.pref (.out a) Q)} {Q'} :=
      chamStep_of_structEquiv ccsCham hcool_src hcham hQ'
    obtain ⟨Q'', hsos, _⟩ := chamStep_to_ccssos_tau hcham_single
    cases hsos with
    | par_left hL => exact h_no_res_sos hL
    | par_right hR => cases hR
    | par_sync _ hL _ => exact h_no_res_sos hL
  refine ⟨hin_pair, ?_⟩
  have heq : StructEquiv ccsCham
      ({.res a (.pref (.inp a) P)} + {.pref (.out a) Q})
      {.par (.res a (.pref (.inp a) P)) (.pref (.out a) Q)} :=
    Relation.ReflTransGen.single
      (HeatCoolStep.cool (coolStep_of_rule ccsCham (FlatHeatRule.split_par _ _)))
  exact isReactInert_of_structEquiv ccsCham heq hin_pair

/-! ## Section 4: Computable Checkers & Kernel-Checked `rfl` / `decide` Execution Witnesses -/

/-- Computable step checker for single-step `gcdCham` list-represented reactions (returning
`true` iff replacing `x, y` by `x - y, y` or `x, x` by `x` produces the target multiset). -/
def checkGcdStep (src dst : List ℕ) : Bool :=
  let subOk := src.any fun x => src.any fun y =>
    decide (0 < y ∧ y < x) &&
      decide ((dst : Multiset ℕ) = ((src : Multiset ℕ).erase x).erase y + ({x - y} + {y}))
  let dedupOk := src.any fun x =>
    decide (0 < x ∧ 2 ≤ (src : Multiset ℕ).count x) &&
      decide ((dst : Multiset ℕ) = (src : Multiset ℕ).erase x)
  subOk || dedupOk

/-- Computable trace verifier for a multi-step `gcdCham` execution trace. -/
def checkGcdTrace : List (List ℕ) → Bool
  | [] => true
  | [_] => true
  | s₁ :: s₂ :: rest => checkGcdStep s₁ s₂ && checkGcdTrace (s₂ :: rest)

/-- Computable checker for whether two flat prefix CCS molecules can synchronize directly. -/
def canDirectSync (m₁ m₂ : CCSProc) : Bool :=
  match m₁, m₂ with
  | .pref α _, .pref β _ => decide (Act.IsComp α β)
  | _, _ => false

/-- Computable checker for whether a flat list of CCS molecules has any direct prefix handshake. -/
def hasDirectSync (xs : List CCSProc) : Bool :=
  xs.any fun m₁ => xs.any fun m₂ => canDirectSync m₁ m₂

/-- Concrete CCS handshake example: `a.0 ‖ ā.0 ⟶_CHAM {0}` (and `⟶_CHAM ∅`) in `ccsCham`. -/
theorem bb92_witness_ccs_handshake :
    ChamStep ccsCham {.par (.pref (.inp 0) .nil) (.pref (.out 0) .nil)} 0 ∧
    ChamStep ccsCham {.par (.pref (.inp 0) .nil) (.pref (.out 0) .nil)} {.nil} := by
  have hcomp0 : Act.IsComp (.inp 0) (.out 0) := rfl
  have h0 : ChamStep ccsCham {.par (.pref (.inp 0) .nil) (.pref (.out 0) .nil)} {.par .nil .nil} :=
    ccssos_tau_to_chamStep (CCSSOS.par_sync hcomp0 (CCSSOS.pref (.inp 0) .nil) (CCSSOS.pref (.out 0) .nil))
  have hto0 : StructEquiv ccsCham {.par .nil .nil} 0 := by
    rw [structEquiv_ccsCham_iff_solFlatten_eq]
    simp [heatFlatten]
  have htonil : StructEquiv ccsCham {.par .nil .nil} {.nil} := by
    rw [structEquiv_ccsCham_iff_solFlatten_eq]
    simp [heatFlatten]
  exact ⟨chamStep_of_structEquiv ccsCham (structEquiv_refl ccsCham _) h0 hto0,
         chamStep_of_structEquiv ccsCham (structEquiv_refl ccsCham _) h0 htonil⟩

/-- Concrete chemical `gcd(12, 8) ⟶* {4}` execution in `gcdCham`:
`{12, 8} ⟶ {4, 8} ⟶ {4, 4} ⟶ {4}`. -/
theorem bb92_witness_gcd_12_8 :
    ReactSteps gcdCham ({12} + {8}) {4} := by
  have s1 : ReactStep gcdCham ({12} + {8}) ({4} + {8}) :=
    reactStep_of_rule gcdCham (GcdReactRule.sub (x := 12) (y := 8) (by decide) (by decide))
  have s2 : ReactStep gcdCham ({4} + {8}) ({4} + {4}) := by
    have h := reactStep_of_rule gcdCham (GcdReactRule.sub (x := 8) (y := 4) (by decide) (by decide))
    simpa [add_comm] using h
  have s3 : ReactStep gcdCham ({4} + {4}) {4} :=
    reactStep_of_rule gcdCham (GcdReactRule.dedup (x := 4) (by decide))
  exact Relation.ReflTransGen.head s1
    (Relation.ReflTransGen.head s2 (Relation.ReflTransGen.single s3))

/-- **Kernel-Checked `decide` / `rfl` Witnesses (`bb92_decide_witnesses`):**
Verifies concrete computable traces for:
1. CCS handshake enabled on `[a.0, ā.0]`,
2. Restricted membrane blocking on `[(a.0) \ a, ā.0]` (zero direct syncs),
3. Chemical `gcd(12, 8)` trace `[[12, 8], [4, 8], [4, 4], [4]]` and `Nat.gcd 12 8 = 4`,
4. Chemical `gcd(21, 14)` trace `[[21, 14], [7, 14], [7, 7], [7]]` and `Nat.gcd 21 14 = 7`. -/
theorem bb92_decide_witnesses :
    hasDirectSync [.pref (.inp 0) .nil, .pref (.out 0) .nil] = true ∧
    hasDirectSync [.res 0 (.pref (.inp 0) .nil), .pref (.out 0) .nil] = false ∧
    checkGcdTrace [[12, 8], [4, 8], [4, 4], [4]] = true ∧
    Nat.gcd 12 8 = 4 ∧
    checkGcdTrace [[21, 14], [7, 14], [7, 7], [7]] = true ∧
    Nat.gcd 21 14 = 7 := by
  decide

/-- **Flagship Theorem 3 (Non-Reversible Heating & Membrane-Isolation Sharpness + Witnesses):**
Unites cooling necessity, restriction membrane isolation, concrete CCS handshake and `gcd(12, 8)`
derivations, and kernel-checked `decide` execution witnesses. -/
theorem bb92_sharpness_and_witnesses :
    (∀ R : CCSProc, ¬ HeatOnlyStep ccsCham
      {.par (.pref (.inp 0) (.pref (.inp 1) .nil)) (.pref (.out 0) (.pref (.inp 2) .nil))} {R}) ∧
    (∀ (a : ℕ) (P Q : CCSProc),
      IsReactInert ccsCham ({.res a (.pref (.inp a) P)} + {.pref (.out a) Q})) ∧
    ChamStep ccsCham {.par (.pref (.inp 0) .nil) (.pref (.out 0) .nil)} 0 ∧
    ReactSteps gcdCham ({12} + {8}) {4} ∧
    checkGcdTrace [[12, 8], [4, 8], [4, 4], [4]] = true ∧
    hasDirectSync [.res 0 (.pref (.inp 0) .nil), .pref (.out 0) .nil] = false :=
  ⟨no_cooling_breaks_single_proc_composition.2.2,
   fun a P Q => (membrane_restriction_blocks_external_sync a P Q).1,
   bb92_witness_ccs_handshake.1,
   bb92_witness_gcd_12_8,
   bb92_decide_witnesses.2.2.1,
   bb92_decide_witnesses.2.1⟩

end PNP.BB92ProcessCalculusEquivTheorem

