import PNP.QBFFregeHierarchySim
import PNP.QBFFregeCircuitStrategy
import PNP.QBFFregeReverseTransfer

/-!
# Genuine QBF Proof-Complexity Transfer & The Beyersdorff–Bonacina–Chew–Janjic Dichotomy

This capstone module formalizes **Theorem 3** — the exact Beyersdorff–Bonacina–Chew–Janjic
(*ITCS 2016* / *JACM 2019*, `ECCC TR16-005` & `TR16-048`) circuit-versus-propositional transfer
dichotomy for `EF + ∀-red` — and unifies it with **Theorem 1** (`QBFFregeStrategyCore`,
`QBFFregeCircuitStrategy`), **Theorem 2** (`QBFFregeParitySeparation`), reverse propositional
transfer (`QBFFregeReverseTransfer`), and the complete QBF Frege hierarchy `p`-simulations
(`QBFFregeHierarchySim`).

## Prior-Art Credit & Modular Spine
- Propositional QBF syntax foundations build alongside `cslib-frontier`
  (`Logics/Propositional/QBF/{Arithmetization,Assignment,Blocks}.lean`,
  `Computability/Complexity/Classes/Space/TQBF/*`).
- All QBF proof-complexity theorems (`C-Frege + ∀-red` soundness, constant-depth `AC⁰` and
  general Boolean circuit `∀`-strategy extraction, unconditional `AC⁰-Frege + ∀-red ⊊_p
  TC⁰-Frege + ∀-red` separation on `QParity_n`, and the exact `EF + ∀-red` circuit/propositional
  transfer dichotomy) follow Beyersdorff, Bonacina, Chew, and Janjic (*ITCS 2016* / *JACM 2019*,
  `ECCC TR16-005` & `TR16-048`) and compose directly with `PNP.QBFProofComplexityCore`,
  `PNP.QBFStrategyLowerBounds`, `PNP.QBFStrategyAndSeparations`, `PNP.TC0FregeCore`, and
  `PNP.ExtendedAndSubstitutionFregeCore`.

## Main Results
1. **Theorem 3 (Direction 1 — Strategy + Propositional `EF` ⇒ `EF + ∀-red`):**
   `qef_from_circuit_strategy_and_ef` compiles any pure Boolean circuit strategy
   `S : CircuitUnivStrategy Φ` together with any propositional Extended Frege refutation
   `π_ef : PEFDeriv (strategySubstHyps Φ S) PForm.bot` into an explicit `QEFProof Φ` of
   polynomial size `O((|Φ| + |S| + |π_ef|)^4)`.
2. **Theorem 3 (Direction 2 — Purely Existential Lifting & Reverse Transfer):**
   - `qef_existential_iff_pef` establishes exact bidirectional equivalence between `QEFProof Φ`
     and `PEFDeriv (pcnfMatrixPForms Φ) PForm.bot` on purely existential `PCNF`s.
   - `qef_to_strategy_pefDeriv` (imported from `PNP.QBFFregeReverseTransfer`) compiles every
     `π : QEFProof Φ` into a polynomial-size propositional `PEFDeriv` over
     `strategySubstHyps Φ (extractQEFCircuitStrategy π)`.
3. **Exact BBCJ Transfer Dichotomy:**
   - `qef_poly_iff_strategy_poly_and_ef_poly`: a polynomial-size `PCNF` family has
     polynomial-size `EF + ∀-red` refutations iff it has polynomial-size pure Boolean circuit
     `∀`-strategies whose substituted CNFs have polynomial-size propositional `EF` refutations.
   - `qef_superpoly_iff_ef_hard_or_strategy_not_in_ppoly`: any superpolynomial `EF + ∀-red`
     lower bound forces *either* superpolynomial circuit complexity for every winning
     `∀`-strategy (`PSPACE ⊄ P/poly`) *or* superpolynomial propositional `EF` lower bounds
     (`NP ≠ coNP`).
4. **Master Synthesis (`qbf_frege_genuine_transfer_master`):**
   Packages soundness, full hierarchy `p`-simulations, Theorems 1–3, and the unconditional
   `AC⁰-Frege + ∀-red ⊊_p TC⁰-Frege + ∀-red` separation in one unified master theorem.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.QBFFregeGenuineTransfer

open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton
open PNP.FiniteSearch
open PNP.DAGResolutionWidthSize
open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds
open PNP.TC0Frege
open PNP.ExtendedAndSubstitutionFrege
open PNP.QBFFregeStrategyCore
open PNP.QBFFregeParitySeparation
open PNP.QBFFregeAC0Compile
open PNP.QBFFregeHierarchySim
open PNP.QBFFregeCircuitStrategy
open PNP.QBFFregeReverseTransfer

/-! ## Section 1: Theorem 3 (Direction 1) — Circuit Strategy + Propositional `EF` ⇒ `EF + ∀-red` -/

private theorem genFregeSteps_wrapImp_to_qefDerives {Φ : PCNF} {base : Nat} {defs Γ : List PForm}
    (σ : Nat → PForm) {hyps : List PForm}
    (hΓ_var : ∀ x ∈ Γ, x.maxVarSucc ≤ base + defs.length)
    (hhyps_map : ∀ h ∈ hyps,
      h.subst σ ∈ Γ ∨ h.subst σ ∈ pefExtHyps base defs ++ pcnfMatrixPForms Φ)
    (hσ_var : ∀ v : Nat, (σ v).maxVarSucc ≤ base + defs.length)
    (hσ_sz : ∀ φ : PForm, (φ.subst σ).formSize = φ.formSize) :
    ∀ (steps : List (GenFregeStep pformLang)) (prev : List PForm),
      genFregeStepsValid hyps stdPFormRules prev steps = true →
      ∀ φ ∈ genFregeRun stdPFormRules prev steps,
        QEFDerives Φ base defs
          (prev.map fun p => PForm.wrapImp Γ (p.subst σ))
          (PForm.wrapImp Γ (φ.subst σ))
          (steps.length * (100 * (PForm.listFormSize Γ + Γ.length + 2) ^ 2 *
            (PForm.listFormSize (steps.map (GenFregeStep.formula stdPFormRules)) +
              PForm.listFormSize prev + 1))) := by
  let K := PForm.listFormSize Γ + Γ.length + 2
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  have hstep_one : ∀ (s : GenFregeStep pformLang) (prev : List PForm),
      s.isValid hyps stdPFormRules prev = true →
      QEFDerives Φ base defs
        (prev.map fun p => PForm.wrapImp Γ (p.subst σ))
        (PForm.wrapImp Γ ((s.formula stdPFormRules).subst σ))
        (100 * K ^ 2 * ((s.formula stdPFormRules).formSize + PForm.listFormSize prev + 1)) := by
    intro s prev hv
    let avail := prev.map fun p => PForm.wrapImp Γ (p.subst σ)
    let ctx := avail ++ (pefExtHyps base defs ++ pcnfMatrixPForms Φ)
    have hvar_sub : ∀ ψ : PForm, (ψ.subst σ).maxVarSucc ≤ base + defs.length :=
      maxVarSucc_subst_le σ (base + defs.length) hσ_var
    have hle1_gen : ∀ F : Nat, (PForm.listFormSize Γ + Γ.length + 1) * (PForm.listFormSize Γ + F + 1) ≤
        K * (K * (F + PForm.listFormSize prev + 1)) := fun F => by
      have ha : PForm.listFormSize Γ + F + 1 ≤ K * (F + PForm.listFormSize prev + 1) := by
        have h1 := Nat.le_mul_of_pos_right (PForm.listFormSize Γ + 1)
          (show 1 ≤ F + PForm.listFormSize prev + 1 by omega)
        have h3 := Nat.le_mul_of_pos_left (F + PForm.listFormSize prev + 1)
          (show 1 ≤ Γ.length + 1 by omega)
        dsimp only [K]
        rw [show PForm.listFormSize Γ + Γ.length + 2 =
          (PForm.listFormSize Γ + 1) + (Γ.length + 1) by omega, Nat.add_mul]
        omega
      exact Nat.mul_le_mul (by dsimp only [K]; omega) ha
    have hlift : ∀ {ψ : PForm} {F : Nat} (d0 : FDeriv ctx ψ),
        FDerivVarOk (base + defs.length) d0 → d0.treeSize = F → ψ.formSize = F →
        QEFDerives Φ base defs avail (PForm.wrapImp Γ ψ)
          (100 * K ^ 2 * (F + PForm.listFormSize prev + 1)) := by
      intro ψ F d0 hok0 hts hfs
      let d := fDeriv_wrapImp_lift ctx Γ d0
      have hok : FDerivVarOk (base + defs.length) d := fDerivVarOk_wrapImp_lift hΓ_var hok0
      have hsz := fDeriv_wrapImp_lift_treeSize_le ctx Γ d0
      refine (QEFDerives.of_fDeriv d hok).mono (fun _ h => h) ?_
      rw [hts, hfs, Nat.mul_assoc 6] at hsz
      have hle2 : F ≤ K * (K * (F + PForm.listFormSize prev + 1)) := by
        rw [← Nat.mul_assoc]
        exact Nat.le_trans (by omega)
          (Nat.le_mul_of_pos_left (F + PForm.listFormSize prev + 1) (Nat.mul_pos hK1 hK1))
      rw [Nat.pow_two, Nat.mul_assoc 100, Nat.mul_assoc K]
      have h6 := Nat.mul_le_mul_left 6 (hle1_gen F)
      dsimp only [d]; omega
    cases s with
    | hyp ψ =>
        have hmem : ψ ∈ hyps := by
          have hdec : ∀ {p : Prop} {d : Decidable p}, @decide p d = true → p :=
            fun h => of_decide_eq_true h
          exact hdec hv
        have hψ_sz : (PForm.subst σ ψ).formSize = PForm.formSize ψ := hσ_sz ψ
        rcases hhyps_map ψ hmem with hInΓ | hInBase
        · let d := fDeriv_wrapImp_mem ctx Γ (PForm.subst σ ψ) hInΓ
          have hok : FDerivVarOk (base + defs.length) d := fDerivVarOk_wrapImp_mem hInΓ hΓ_var
          have hsz := fDeriv_wrapImp_mem_treeSize_le ctx Γ (PForm.subst σ ψ) hInΓ
          refine (QEFDerives.of_fDeriv d hok).mono (fun _ h => h) ?_
          rw [hψ_sz, Nat.mul_assoc 72] at hsz
          rw [Nat.pow_two, Nat.mul_assoc 100, Nat.mul_assoc K]
          have h72 := Nat.mul_le_mul_left 72 (hle1_gen (PForm.formSize ψ))
          dsimp only [d, GenFregeStep.formula]; omega
        · exact hlift (.hyp ctx (PForm.subst σ ψ) (List.mem_append_right _ hInBase))
            (hvar_sub ψ) hψ_sz hψ_sz
    | rule idx prems τ =>
        dsimp only [GenFregeStep.isValid] at hv
        split at hv
        next hlt =>
          have hlt4 : idx < 4 := hlt
          let A := PForm.subst σ (τ 0)
          let B := PForm.subst σ (τ 1)
          let C := PForm.subst σ (τ 2)
          match idx with
          | 0 =>
              have hfeq : PForm.subst σ (GenFregeStep.formula stdPFormRules
                  (GenFregeStep.rule (L := pformLang) 0 prems τ)) = A.imp (B.imp A) := by
                simp only [GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst, A, B]; rfl
              rw [hfeq]
              have hfs : (A.imp (B.imp A)).formSize = PForm.formSize
                  (GenFregeStep.formula stdPFormRules (GenFregeStep.rule (L := pformLang) 0 prems τ)) := by
                rw [← hfeq]; exact hσ_sz _
              exact hlift (.axK ctx A B) ⟨hvar_sub _, hvar_sub _⟩ hfs hfs
          | 1 =>
              have hfeq : PForm.subst σ (GenFregeStep.formula stdPFormRules
                  (GenFregeStep.rule (L := pformLang) 1 prems τ)) =
                  (A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)) := by
                simp only [GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst, A, B, C]; rfl
              rw [hfeq]
              have hfs : ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C))).formSize = PForm.formSize
                  (GenFregeStep.formula stdPFormRules (GenFregeStep.rule (L := pformLang) 1 prems τ)) := by
                rw [← hfeq]; exact hσ_sz _
              exact hlift (.axS ctx A B C) ⟨hvar_sub _, hvar_sub _, hvar_sub _⟩ hfs hfs
          | 2 =>
              have hfeq : PForm.subst σ (GenFregeStep.formula stdPFormRules
                  (GenFregeStep.rule (L := pformLang) 2 prems τ)) =
                  ((A.imp PForm.bot).imp PForm.bot).imp A := by
                simp only [GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst, A]; rfl
              rw [hfeq]
              have hfs : (((A.imp PForm.bot).imp PForm.bot).imp A).formSize = PForm.formSize
                  (GenFregeStep.formula stdPFormRules (GenFregeStep.rule (L := pformLang) 2 prems τ)) := by
                rw [← hfeq]; exact hσ_sz _
              exact hlift (.axDN ctx A) (hvar_sub _) hfs hfs
          | 3 =>
              match prems, hv with
              | [i₁, i₂], hv =>
                simp only [stdPFormRules, List.getElem_cons_succ, List.getElem_cons_zero,
                  List.length_cons, List.length_nil, List.zip, List.zipWith,
                  List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hv
                obtain ⟨_, ⟨hi₁, hgd₁⟩, ⟨hi₂, hgd₂⟩⟩ := hv
                have hmem₁ : PForm.imp (τ 0) (τ 1) ∈ prev := by
                  have hget : prev[i₁]'hi₁ = PForm.imp (τ 0) (τ 1) := by
                    have he : prev[i₁]? = some (prev[i₁]'hi₁) := List.getElem?_eq_getElem hi₁
                    have hgd : prev[i₁]?.getD PForm.bot = PForm.imp (τ 0) (τ 1) := by
                      simpa [List.getD_eq_getElem?_getD, pformLang, PForm.subst] using hgd₁
                    rw [he] at hgd; exact hgd
                  rw [← hget]; exact List.getElem_mem hi₁
                have hmem₂ : (τ 0 : PForm) ∈ prev := by
                  have hget : prev[i₂]'hi₂ = (τ 0 : PForm) := by
                    have he : prev[i₂]? = some (prev[i₂]'hi₂) := List.getElem?_eq_getElem hi₂
                    have hgd : prev[i₂]?.getD PForm.bot = (τ 0 : PForm) := by
                      simpa [List.getD_eq_getElem?_getD, pformLang, PForm.subst] using hgd₂
                    rw [he] at hgd; exact hgd
                  rw [← hget]; exact List.getElem_mem hi₂
                have hA_sz : A.formSize ≤ PForm.listFormSize prev := by
                  rw [show A.formSize = PForm.formSize (τ 0) from hσ_sz (τ 0)]
                  have hle : ∀ (l : List PForm) (x : PForm), x ∈ l → x.formSize ≤ PForm.listFormSize l := by
                    intro l; induction l with
                    | nil => intro _ h; cases h
                    | cons y ys ihl =>
                        intro x hx
                        simp only [PForm.listFormSize, List.map_cons, List.sum_cons]
                        rcases List.mem_cons.mp hx with rfl | hx'
                        · omega
                        · have h := ihl x hx'; simp only [PForm.listFormSize] at h; omega
                  exact hle prev (τ 0) hmem₂
                have hfeq : PForm.subst σ (GenFregeStep.formula stdPFormRules
                    (GenFregeStep.rule (L := pformLang) 3 [i₁, i₂] τ)) = B := by
                  simp only [GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst, B]; rfl
                rw [hfeq]
                let dSch := fDeriv_wrapImp_mp_schema ctx Γ A B
                have hokSch : FDerivVarOk (base + defs.length) dSch :=
                  fDerivVarOk_wrapImp_mp_schema hΓ_var (hvar_sub _) (hvar_sub _)
                have hszSch := fDeriv_wrapImp_mp_schema_treeSize_le ctx Γ A B
                have hq1 := QEFDerives.mp (QEFDerives.of_fDeriv dSch hokSch)
                  (QEFDerives.of_avail (List.mem_map_of_mem hmem₁))
                  (Nat.max_le.mpr ⟨maxVarSucc_wrapImp_le hΓ_var (hvar_sub _),
                    maxVarSucc_wrapImp_le hΓ_var (hvar_sub _)⟩)
                have hq2 := QEFDerives.mp hq1
                  (QEFDerives.of_avail (List.mem_map_of_mem hmem₂))
                  (maxVarSucc_wrapImp_le hΓ_var (hvar_sub _))
                refine hq2.mono (fun _ h => h) ?_
                have hB_eq : B.formSize =
                    PForm.formSize (GenFregeStep.formula stdPFormRules
                      (GenFregeStep.rule (L := pformLang) 3 [i₁, i₂] τ)) := by
                  rw [← hfeq]; exact hσ_sz _
                set F := PForm.formSize (GenFregeStep.formula stdPFormRules
                  (GenFregeStep.rule (L := pformLang) 3 [i₁, i₂] τ))
                have hwrap_sz : (PForm.wrapImp Γ A).formSize = Γ.length + PForm.listFormSize Γ + A.formSize ∧
                    (PForm.wrapImp Γ B).formSize = Γ.length + PForm.listFormSize Γ + B.formSize :=
                  ⟨by simpa [PForm.listFormSize] using PForm.formSize_wrapImp Γ A,
                   by simpa [PForm.listFormSize] using PForm.formSize_wrapImp Γ B⟩
                have hle1 : (PForm.listFormSize Γ + Γ.length + 1) *
                    (PForm.listFormSize Γ + Γ.length + A.formSize + F + 2) ≤
                    K * (K * (F + PForm.listFormSize prev + 1)) := by
                  have ha : PForm.listFormSize Γ + Γ.length + A.formSize + F + 2 ≤
                      K * (F + PForm.listFormSize prev + 1) := by
                    have hK2 : 2 ≤ K := by dsimp only [K]; omega
                    have hposF : 1 ≤ F := PForm.formSize_pos _
                    have hm := Nat.mul_le_mul_left K (show 2 ≤ F + PForm.listFormSize prev + 1 by omega)
                    have hm2 := Nat.mul_le_mul_right (F + PForm.listFormSize prev + 1) hK2
                    dsimp only [K] at *; omega
                  exact Nat.mul_le_mul (by dsimp only [K]; omega) ha
                have hmid_le : ((PForm.wrapImp Γ A).imp (PForm.wrapImp Γ B)).formSize +
                    (PForm.wrapImp Γ B).formSize ≤
                    4 * (K * (K * (F + PForm.listFormSize prev + 1))) := by
                  have hlin : ((PForm.wrapImp Γ A).imp (PForm.wrapImp Γ B)).formSize +
                      (PForm.wrapImp Γ B).formSize ≤
                      3 * (PForm.listFormSize Γ + Γ.length + A.formSize + F + 2) := by
                    simp only [PForm.formSize, hwrap_sz.1, hwrap_sz.2]; omega
                  have ha : PForm.listFormSize Γ + Γ.length + A.formSize + F + 2 ≤
                      K * (K * (F + PForm.listFormSize prev + 1)) :=
                    Nat.le_trans (Nat.le_mul_of_pos_left _
                      (by omega : 1 ≤ PForm.listFormSize Γ + Γ.length + 1)) hle1
                  omega
                rw [Nat.pow_two, Nat.mul_assoc 100, Nat.mul_assoc K]
                have h72 := Nat.mul_le_mul_left 72 hle1
                rw [hB_eq, Nat.mul_assoc 72] at hszSch; dsimp only [dSch]; omega
              | [], hv | [_], hv | _ :: _ :: _ :: _, hv =>
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
                have hlen3 : (stdPFormRules[3]'hlt).premises.length = 2 := rfl
                have hl := hv.1
                rw [hlen3] at hl
                simp only [List.length_cons, List.length_nil] at hl
                omega
          | idx + 4 =>
              have hlen : stdPFormRules.length = 4 := rfl
              omega
        next => cases hv
  intro steps; induction steps with
  | nil =>
      intro prev _ φ hφ
      exact (QEFDerives.of_avail (List.mem_map_of_mem hφ)).mono (fun _ h => h) (Nat.zero_le _)
  | cons s ss ih =>
      intro prev hv φ hφ
      simp only [genFregeStepsValid, Bool.and_eq_true] at hv
      have h1 := hstep_one s prev hv.1
      let sf : PForm := s.formula stdPFormRules
      have h2 := ih (prev ++ [sf]) hv.2 φ hφ
      have h2' : QEFDerives Φ base defs
          (PForm.wrapImp Γ (sf.subst σ) ::
            prev.map fun p => PForm.wrapImp Γ (p.subst σ))
          (PForm.wrapImp Γ (φ.subst σ))
          (ss.length * (100 * K ^ 2 *
            (PForm.listFormSize (ss.map (GenFregeStep.formula stdPFormRules)) +
              PForm.listFormSize (prev ++ [sf]) + 1))) :=
        h2.mono (fun x hx => by
          rw [List.map_append, List.map_singleton] at hx
          rcases List.mem_append.mp hx with h1' | h2'
          · exact List.mem_cons_of_mem _ h1'
          · rw [List.mem_singleton.mp h2']; exact List.mem_cons_self) (Nat.le_refl _)
      have hch := QEFDerives.chain h1 h2'
      refine hch.mono (fun _ h => h) ?_
      have hcons : PForm.listFormSize ((s :: ss).map (GenFregeStep.formula stdPFormRules)) =
          sf.formSize + PForm.listFormSize (ss.map (GenFregeStep.formula stdPFormRules)) := rfl
      have hsz_eq : PForm.listFormSize (ss.map (GenFregeStep.formula stdPFormRules)) +
          PForm.listFormSize (prev ++ [sf]) + 1 =
          PForm.listFormSize ((s :: ss).map (GenFregeStep.formula stdPFormRules)) +
            PForm.listFormSize prev + 1 := by
        rw [hcons, PForm.listFormSize_append]; simp [PForm.listFormSize]; omega
      rw [hsz_eq]
      have h1_le : sf.formSize + PForm.listFormSize prev + 1 ≤
          PForm.listFormSize ((s :: ss).map (GenFregeStep.formula stdPFormRules)) +
            PForm.listFormSize prev + 1 := by
        rw [hcons]; omega
      have hmul1 := Nat.mul_le_mul_left (100 * K ^ 2) h1_le
      have hmul2 : 100 * K ^ 2 * (sf.formSize + PForm.listFormSize prev + 1) +
          ss.length * (100 * K ^ 2 *
            (PForm.listFormSize ((s :: ss).map (GenFregeStep.formula stdPFormRules)) +
              PForm.listFormSize prev + 1)) ≤
          (ss.length + 1) * (100 * K ^ 2 *
            (PForm.listFormSize ((s :: ss).map (GenFregeStep.formula stdPFormRules)) +
              PForm.listFormSize prev + 1)) := by
        rw [Nat.succ_mul ss.length]; omega
      simpa only [List.length_cons] using hmul2

private theorem qef_peel_univVarsRev {Φ : PCNF} (S : CircuitUnivStrategy Φ)
    (extraDefs : List PForm) (hextra : pefExtValid (S.varCount + S.gates.length) extraDefs)
    (avail : List PForm) :
    let allDefs := tseitinGateDefs S.varCount S.gates ++ extraDefs
    ∀ (us : List Nat),
      (∀ u ∈ us, quantOf Φ.qprefix u = some .univ) →
      (∀ (i j : Nat) (hi : i < us.length) (hj : j < us.length),
        i < j → levelOf Φ.qprefix (us[j]'hj) < levelOf Φ.qprefix (us[i]'hi)) →
      ∀ (cost : Nat),
        QEFDerives Φ S.varCount allDefs avail
          (PForm.wrapImp (us.map fun u => (PForm.var u).iff (PForm.var (S.varCount + S.univWire u)))
            PForm.bot)
          cost →
        QEFDerives Φ S.varCount allDefs avail PForm.bot
          (cost + us.length * (schemaMaxTree * (12 * us.length + 10) + 60 * us.length + 50)) := by
  intro allDefs us
  induction us with
  | nil =>
      intro _ _ cost hq
      exact hq.mono (fun _ h => h) (by simp)
  | cons u rest ih =>
      intro hus_u hus_dec cost hq
      have hu : quantOf Φ.qprefix u = some .univ := hus_u u List.mem_cons_self
      have hu_lt : u < S.varCount := Nat.lt_of_lt_of_le
        (lt_pcnfVarBound_of_mem_prefixVars (mem_vars_of_quantOf_eq_some hu)) S.varCount_ge
      have hw_lt : S.univWire u < S.gates.length := S.univWire_lt u hu
      have hw_var : S.varCount + S.univWire u < S.varCount + allDefs.length := by
        dsimp only [allDefs, tseitinGateDefs]; rw [List.length_append, List.length_map]; omega
      let w := S.varCount + S.univWire u
      let Γ_rest := rest.map fun u' => (PForm.var u').iff (PForm.var (S.varCount + S.univWire u'))
      let ψ := PForm.wrapImp Γ_rest PForm.bot
      have hrest_lt : ∀ u' ∈ rest, levelOf Φ.qprefix u' < levelOf Φ.qprefix u := by
        intro u' hu'
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu'
        have hdec := hus_dec 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ _)
        simpa only [List.getElem_cons_zero, List.getElem_cons_succ] using hdec
      have hrest_u : ∀ u' ∈ rest, quantOf Φ.qprefix u' = some .univ :=
        fun u' hu' => hus_u u' (List.mem_cons_of_mem _ hu')
      have hrest_dec : ∀ (i j : Nat) (hi : i < rest.length) (hj : j < rest.length),
          i < j → levelOf Φ.qprefix (rest[j]'hj) < levelOf Φ.qprefix (rest[i]'hi) := by
        intro i j hi hj hij
        have hdec := hus_dec (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
          (Nat.succ_lt_succ hij)
        simpa only [List.getElem_cons_succ] using hdec
      have hψ_no_u : ψ.occursIn u = false := by
        suffices haux : ∀ (l : List Nat), (∀ u' ∈ l, u' ≠ u) →
            (PForm.wrapImp (l.map fun u' =>
              (PForm.var u').iff (PForm.var (S.varCount + S.univWire u'))) PForm.bot).occursIn u = false by
          exact haux rest fun u' hu' heq => by
            have := hrest_lt u' hu'; rw [heq] at this; exact Nat.lt_irrefl _ this
        intro l; induction l with
        | nil => intro _; rfl
        | cons u' ls ihl =>
            intro hne
            have hu'_ne : u' ≠ u := hne u' List.mem_cons_self
            have hsw_ne : S.varCount + S.univWire u' ≠ u := by omega
            have h1 : ((PForm.var u').iff (PForm.var (S.varCount + S.univWire u'))).occursIn u = false := by
              simp only [PForm.iff, PForm.and, PForm.neg, PForm.occursIn,
                decide_eq_false (Ne.symm hu'_ne), decide_eq_false (Ne.symm hsw_ne), Bool.or_false]
            have h2 := ihl fun x hx => hne x (List.mem_cons_of_mem _ hx)
            change (((PForm.var u').iff (PForm.var (S.varCount + S.univWire u'))).imp
              (PForm.wrapImp (ls.map fun u' =>
                (PForm.var u').iff (PForm.var (S.varCount + S.univWire u'))) PForm.bot)).occursIn u = false
            simp only [PForm.occursIn, h1, h2, Bool.or_false]
      have hiff_occ : ∀ a b v : Nat,
          ((PForm.var a).iff (PForm.var b)).occursIn v = true → v = a ∨ v = b := by
        intro a b v h
        simp only [PForm.iff, PForm.and, PForm.neg, PForm.occursIn, Bool.or_eq_true,
          Bool.or_false, decide_eq_true_eq] at h
        rcases h with (h | h) | (h | h) <;> first | exact Or.inl h | exact Or.inr h
      have hψ_var : ψ.maxVarSucc ≤ S.varCount + allDefs.length := by
        refine maxVarSucc_wrapImp_le (fun x hx => ?_) (Nat.zero_le _)
        obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hx
        have hu'_q := hrest_u u' hu'
        have hu'_lt : u' < S.varCount := Nat.lt_of_lt_of_le
          (lt_pcnfVarBound_of_mem_prefixVars (mem_vars_of_quantOf_eq_some hu'_q)) S.varCount_ge
        have hw'_lt : S.univWire u' < S.gates.length := S.univWire_lt u' hu'_q
        have hall_len : S.gates.length ≤ allDefs.length := by
          dsimp only [allDefs, tseitinGateDefs]; rw [List.length_append, List.length_map]; omega
        simp only [PForm.iff, PForm.and, PForm.neg, PForm.maxVarSucc, Nat.max_le]
        omega
      have hψ_dep : ∀ v : Nat, ψ.occursIn v = true →
          extDepLevel Φ S.varCount allDefs v < levelOf Φ.qprefix u + 1 := by
        suffices haux : ∀ (l : List Nat),
            (∀ u' ∈ l, quantOf Φ.qprefix u' = some .univ ∧ levelOf Φ.qprefix u' < levelOf Φ.qprefix u) →
            ∀ v : Nat,
              (PForm.wrapImp (l.map fun u' =>
                (PForm.var u').iff (PForm.var (S.varCount + S.univWire u'))) PForm.bot).occursIn v = true →
              extDepLevel Φ S.varCount allDefs v < levelOf Φ.qprefix u + 1 by
          exact haux rest (fun u' hu' => ⟨hrest_u u' hu', hrest_lt u' hu'⟩)
        intro l; induction l with
        | nil => intro _ _ h; cases h
        | cons u' ls ihl =>
            intro hl v hv
            change (((PForm.var u').iff (PForm.var (S.varCount + S.univWire u'))).imp
              (PForm.wrapImp (ls.map fun u' =>
                (PForm.var u').iff (PForm.var (S.varCount + S.univWire u'))) PForm.bot)).occursIn v = true at hv
            simp only [PForm.occursIn, Bool.or_eq_true] at hv
            rcases hv with hhead | htail
            · obtain ⟨hu'_q, hu'_lt_lev⟩ := hl u' List.mem_cons_self
              have hu'_lt_vc : u' < S.varCount := Nat.lt_of_lt_of_le
                (lt_pcnfVarBound_of_mem_prefixVars (mem_vars_of_quantOf_eq_some hu'_q)) S.varCount_ge
              rcases hiff_occ u' (S.varCount + S.univWire u') v hhead with rfl | rfl
              · rw [extDepLevel_lt_base Φ S.varCount allDefs hu'_lt_vc]; omega
              · rw [extDepLevel_tseitinGateDefs Φ S.varCount S.gates extraDefs S.gates_valid
                  S.gates_pure hextra (S.univWire u') (S.univWire_lt u' hu'_q)]
                have hd := S.univWire_dep u' hu'_q; omega
            · exact ihl (fun x hx => hl x (List.mem_cons_of_mem _ hx)) v htail
      have hallow : ∀ v : Nat, (((PForm.var u).iff (PForm.var w)).imp ψ).occursIn v = true →
          v = u ∨ extDepLevel Φ S.varCount allDefs v < levelOf Φ.qprefix u + 1 := by
        intro v hv
        simp only [PForm.occursIn, Bool.or_eq_true] at hv
        rcases hv with hhead | htail
        · rcases hiff_occ u w v hhead with rfl | rfl
          · exact Or.inl rfl
          · right
            dsimp only [w]
            rw [extDepLevel_tseitinGateDefs Φ S.varCount S.gates extraDefs S.gates_valid
              S.gates_pure hextra (S.univWire u) hw_lt]
            have hd := S.univWire_dep u hu; omega
        · exact Or.inr (hψ_dep v htail)
      have hsub_eq : ∀ b : Bool,
          pformSubstBool u b (((PForm.var u).iff (PForm.var w)).imp ψ) =
            ((if b then PForm.top else PForm.bot).iff (PForm.var w)).imp ψ := by
        intro b
        have hw_ne : w ≠ u := by dsimp only [w]; omega
        have hψ_fix : pformSubstBool u b ψ = ψ :=
          PForm.subst_single_unused (if b then PForm.top else PForm.bot) hψ_no_u
        dsimp only [pformSubstBool] at hψ_fix ⊢
        simp only [PForm.subst, PForm.iff, PForm.and, PForm.neg, ↓reduceIte, hw_ne, hψ_fix]
      have hψ_sz : ψ.formSize ≤ 12 * rest.length + 1 := by
        suffices haux : ∀ (l : List Nat),
            (PForm.wrapImp (l.map fun u' =>
              (PForm.var u').iff (PForm.var (S.varCount + S.univWire u'))) PForm.bot).formSize ≤
              12 * l.length + 1 from haux rest
        intro l; induction l with
        | nil => simp [PForm.wrapImp, PForm.formSize]
        | cons u' ls ihl =>
            change (((PForm.var u').iff (PForm.var (S.varCount + S.univWire u'))).imp
              (PForm.wrapImp (ls.map fun u' =>
                (PForm.var u').iff (PForm.var (S.varCount + S.univWire u'))) PForm.bot)).formSize ≤
              12 * (u' :: ls).length + 1
            simp only [PForm.formSize, PForm.formSize_iff, List.length_cons]
            omega
      have hq' : QEFDerives Φ S.varCount allDefs avail (((PForm.var u).iff (PForm.var w)).imp ψ) cost := hq
      let σ : Nat → PForm := fun v => if v = 0 then PForm.var w else ψ
      have hM : 1 ≤ 12 * rest.length + 1 := by omega
      have hσ_sz : ∀ v : Nat, (σ v).formSize ≤ 12 * rest.length + 1 := by
        intro v; dsimp only [σ]; split
        · simp only [PForm.formSize]; omega
        · exact hψ_sz
      have hσ_var : ∀ v : Nat, (σ v).maxVarSucc ≤ S.varCount + allDefs.length := by
        intro v; dsimp only [σ]; split
        · simp only [PForm.maxVarSucc]; omega
        · exact hψ_var
      have hsch := QEFDerives.of_schema_le (Φ := Φ) (base := S.varCount) (defs := allDefs)
        (avail := avail) schemaUnivPeel_ex σ hM hσ_sz hσ_var
      have hsch_eq :
          ((((PForm.bot.iff (PForm.var 0)).imp (PForm.var 1)).imp
            (((PForm.top.iff (PForm.var 0)).imp (PForm.var 1)).imp (PForm.var 1))).subst σ) =
          (((PForm.bot.iff (PForm.var w)).imp ψ).imp
            (((PForm.top.iff (PForm.var w)).imp ψ).imp ψ)) := by
        simp only [PForm.iff, PForm.and, PForm.neg, PForm.top, PForm.subst, σ, ↓reduceIte,
          show (1 : Nat) ≠ 0 by decide]
      rw [hsch_eq] at hsch
      have hvar_r0 : ((PForm.bot.iff (PForm.var w)).imp ψ).maxVarSucc ≤ S.varCount + allDefs.length := by
        simp only [PForm.iff, PForm.and, PForm.neg, PForm.maxVarSucc, Nat.max_le]; omega
      have hvar_r1 : ((PForm.top.iff (PForm.var w)).imp ψ).maxVarSucc ≤ S.varCount + allDefs.length := by
        simp only [PForm.iff, PForm.and, PForm.neg, PForm.top, PForm.maxVarSucc, Nat.max_le]; omega
      have hq_pair : QEFDerives Φ S.varCount allDefs avail ψ
          (cost + (((PForm.bot.iff (PForm.var w)).imp ψ).formSize +
            (((PForm.top.iff (PForm.var w)).imp ψ).formSize +
            (schemaMaxTree * (12 * rest.length + 1) +
            (((PForm.top.iff (PForm.var w)).imp ψ).imp ψ).formSize + ψ.formSize)))) := by
        refine QEFDerives.chain hq' ?_
        have hr0' : QEFDerives Φ S.varCount allDefs
            ((((PForm.var u).iff (PForm.var w)).imp ψ) :: avail)
            ((PForm.bot.iff (PForm.var w)).imp ψ)
            (((PForm.bot.iff (PForm.var w)).imp ψ).formSize) := by
          have h := (QEFDerives.of_avail (Φ := Φ) (base := S.varCount) (defs := allDefs)
            (avail := (((PForm.var u).iff (PForm.var w)).imp ψ) :: avail) List.mem_cons_self).univRed
            u false hu ((pformVarsAllowed_iff ..).mpr hallow)
          rw [hsub_eq false] at h
          simpa only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] using h
        have hr1' : QEFDerives Φ S.varCount allDefs
            (((PForm.bot.iff (PForm.var w)).imp ψ) ::
              (((PForm.var u).iff (PForm.var w)).imp ψ) :: avail)
            ((PForm.top.iff (PForm.var w)).imp ψ)
            (((PForm.top.iff (PForm.var w)).imp ψ).formSize) := by
          have h := (QEFDerives.of_avail (Φ := Φ) (base := S.varCount) (defs := allDefs)
            (avail := ((PForm.bot.iff (PForm.var w)).imp ψ) ::
              (((PForm.var u).iff (PForm.var w)).imp ψ) :: avail)
            (List.mem_cons_of_mem _ List.mem_cons_self)).univRed
            u true hu ((pformVarsAllowed_iff ..).mpr hallow)
          rw [hsub_eq true] at h
          simpa only [↓reduceIte, Nat.zero_add] using h
        let av2 := ((PForm.top.iff (PForm.var w)).imp ψ) ::
          ((PForm.bot.iff (PForm.var w)).imp ψ) ::
          (((PForm.var u).iff (PForm.var w)).imp ψ) :: avail
        have hsch2 : QEFDerives Φ S.varCount allDefs av2
            (((PForm.bot.iff (PForm.var w)).imp ψ).imp
              (((PForm.top.iff (PForm.var w)).imp ψ).imp ψ))
            (schemaMaxTree * (12 * rest.length + 1)) :=
          hsch.mono (fun x hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ hx))) (Nat.le_refl _)
        have hmp1 := QEFDerives.mp hsch2
          (QEFDerives.of_avail (List.mem_cons_of_mem _ List.mem_cons_self))
          (Nat.max_le.mpr ⟨hvar_r1, hψ_var⟩)
        have hmp2 := QEFDerives.mp hmp1
          (QEFDerives.of_avail List.mem_cons_self) hψ_var
        have hc2 := QEFDerives.chain hr1' hmp2
        have hc1 := QEFDerives.chain hr0' hc2
        refine hc1.mono (fun _ h => h) ?_; omega
      have hfin := ih hrest_u hrest_dec _ hq_pair
      refine hfin.mono (fun _ h => h) ?_
      have hsz0 : ((PForm.bot.iff (PForm.var w)).imp ψ).formSize ≤ 12 * rest.length + 13 := by
        simp only [PForm.formSize, PForm.formSize_iff]; omega
      have hsz1 : ((PForm.top.iff (PForm.var w)).imp ψ).formSize ≤ 12 * rest.length + 17 := by
        simp only [PForm.formSize, PForm.formSize_iff, PForm.formSize_top]; omega
      have hsz2 : (((PForm.top.iff (PForm.var w)).imp ψ).imp ψ).formSize ≤ 24 * rest.length + 19 := by
        have h1 : (((PForm.top.iff (PForm.var w)).imp ψ).imp ψ).formSize =
            1 + ((PForm.top.iff (PForm.var w)).imp ψ).formSize + ψ.formSize := rfl
        omega
      have hsch_le : schemaMaxTree * (12 * rest.length + 1) ≤
          schemaMaxTree * (12 * (rest.length + 1) + 10) :=
        Nat.mul_le_mul_left schemaMaxTree (by omega)
      have hrest_step : rest.length * (schemaMaxTree * (12 * rest.length + 10) + 60 * rest.length + 50) ≤
          rest.length * (schemaMaxTree * (12 * (rest.length + 1) + 10) + 60 * (rest.length + 1) + 50) :=
        Nat.mul_le_mul_left rest.length (Nat.add_le_add
          (Nat.add_le_add (Nat.mul_le_mul_left schemaMaxTree (by omega)) (by omega)) (Nat.le_refl _))
      dsimp only [List.length_cons]
      rw [Nat.succ_mul rest.length]
      omega

/-- **Theorem 3 (Direction 1 — Strategy + Propositional `EF` ⇒ `EF + ∀-red`):**
Given *any* pure Boolean circuit strategy `S : CircuitUnivStrategy Φ` and *any* propositional
Extended Frege refutation `π_ef : PEFDeriv (strategySubstHyps Φ S) PForm.bot` of the
Tseitin-substituted CNF, there exists an explicit `QEFProof Φ` refutation of polynomial size
bounded by `O(schemaMaxTree * (Φ.qprefix.length + S.size + π_ef.proofSize + 2)^4)`. -/
theorem qef_from_circuit_strategy_and_ef {Φ : PCNF} (S : CircuitUnivStrategy Φ)
    (π_ef : PEFDeriv (strategySubstHyps Φ S) PForm.bot) :
    ∃ π : QEFProof Φ,
      π.proofSize ≤
        20000 * schemaMaxTree * (Φ.qprefix.length + S.size + π_ef.proofSize + 2) ^ 4 := by
  let vc := S.varCount
  let gateEnd := vc + S.gates.length
  let keepBound := min π_ef.base gateEnd
  let σ := shiftVarMap keepBound π_ef.base gateEnd
  let extraDefs := π_ef.defs.map (PForm.subst σ)
  let allDefs := tseitinGateDefs vc S.gates ++ extraDefs
  have hkeep_ef : keepBound ≤ π_ef.base := Nat.min_le_left _ _
  have hkeep_gate : keepBound ≤ gateEnd := Nat.min_le_right _ _
  have hextra_val : pefExtValid gateEnd extraDefs := by
    simpa only [Nat.add_zero] using pefExtValid_map_shiftVarMap hkeep_gate 0 π_ef.defs
      (by simpa only [Nat.add_zero] using π_ef.extValid)
  have hall_val : pefExtValid vc allDefs :=
    (pefExtValid_append vc _ _).mpr ⟨pefExtValid_tseitinGateDefs vc S.gates S.gates_valid,
      by simpa only [tseitinGateDefs, List.length_map] using hextra_val⟩
  have hΓ_var : ∀ x ∈ strategyEqHyps Φ S, x.maxVarSucc ≤ vc + allDefs.length := by
    intro x hx
    obtain ⟨u, hu_mem, rfl⟩ := List.mem_map.mp hx
    have hu := mem_univVarsRev_iff.mp hu_mem
    have hu_lt : u < vc := Nat.lt_of_lt_of_le
      (lt_pcnfVarBound_of_mem_prefixVars (mem_vars_of_quantOf_eq_some hu)) S.varCount_ge
    have hw_lt : S.univWire u < S.gates.length := S.univWire_lt u hu
    have hlen : S.gates.length ≤ allDefs.length := by
      dsimp only [allDefs, tseitinGateDefs]; rw [List.length_append, List.length_map]; omega
    simp only [PForm.iff, PForm.and, PForm.neg, PForm.maxVarSucc, Nat.max_le]; omega
  have hsubst_lt_gate : ∀ h ∈ strategySubstHyps Φ S, h.maxVarSucc ≤ gateEnd := by
    intro h hm
    rcases List.mem_append.mp hm with h12 | hmat
    · rcases List.mem_append.mp h12 with hext | heq
      · have hmv := pefExtHyps_maxVarSucc_le vc (tseitinGateDefs vc S.gates)
          (pefExtValid_tseitinGateDefs vc S.gates S.gates_valid) h hext
        simpa only [tseitinGateDefs, List.length_map] using hmv
      · obtain ⟨u, hu_mem, rfl⟩ := List.mem_map.mp heq
        have hu := mem_univVarsRev_iff.mp hu_mem
        have hu_lt : u < vc := Nat.lt_of_lt_of_le
          (lt_pcnfVarBound_of_mem_prefixVars (mem_vars_of_quantOf_eq_some hu)) S.varCount_ge
        have hw_lt : S.univWire u < S.gates.length := S.univWire_lt u hu
        simp only [PForm.iff, PForm.and, PForm.neg, PForm.maxVarSucc, Nat.max_le]; omega
    · exact Nat.le_trans (pcnfMatrixPForms_maxVarSucc_le Φ h hmat)
        (Nat.le_trans S.varCount_ge (Nat.le_add_right _ _))
  have hsubst_fix : ∀ h ∈ strategySubstHyps Φ S, h.subst σ = h := fun h hm =>
    subst_shiftVarMap_of_le keepBound π_ef.base gateEnd
      (Nat.le_min.mpr ⟨π_ef.hyps_lt h hm, hsubst_lt_gate h hm⟩)
  have hpef_all : pefExtHyps vc allDefs =
      pefExtHyps vc (tseitinGateDefs vc S.gates) ++ pefExtHyps gateEnd extraDefs := by
    dsimp only [allDefs, gateEnd]
    rw [pefExtHyps_append, tseitinGateDefs, List.length_map]
  have hhyps_map : ∀ h ∈ pefExtHyps π_ef.base π_ef.defs ++ strategySubstHyps Φ S,
      h.subst σ ∈ strategyEqHyps Φ S ∨
        h.subst σ ∈ pefExtHyps vc allDefs ++ pcnfMatrixPForms Φ := by
    intro h hm
    rcases List.mem_append.mp hm with hext | hsub
    · right
      refine List.mem_append_left _ ?_
      rw [hpef_all]
      refine List.mem_append_right _ ?_
      simpa only [Nat.add_zero] using mem_pefExtHyps_map_shiftVarMap (newBase := gateEnd)
        hkeep_ef 0 π_ef.defs h (by simpa only [Nat.add_zero] using hext)
    · rw [hsubst_fix h hsub]
      rcases List.mem_append.mp hsub with h12 | hmat
      · rcases List.mem_append.mp h12 with hgate | heq
        · right; refine List.mem_append_left _ ?_; rw [hpef_all]; exact List.mem_append_left _ hgate
        · exact Or.inl heq
      · exact Or.inr (List.mem_append_right _ hmat)
  -- Clamp substitution range to `vc + allDefs.length` by noting that `π_ef.proof` can reference
  -- arbitrary dummy vars in K/S/DN; clamp those to `PForm.bot`!
  let σ' : Nat → PForm := fun v =>
    if v < keepBound then PForm.var v
    else if v < π_ef.base then PForm.bot
    else if v < π_ef.base + π_ef.defs.length then PForm.var (gateEnd + (v - π_ef.base))
    else PForm.bot
  have hσ'_sz : ∀ φ : PForm, (φ.subst σ').formSize = φ.formSize := by
    intro φ; induction φ with
    | var v =>
        dsimp only [PForm.subst, σ']; split
        · rfl
        · split
          · rfl
          · split <;> rfl
    | bot => rfl
    | imp α β ih₁ ih₂ => simp only [PForm.subst, PForm.formSize, ih₁, ih₂]
  have hσ'_var : ∀ v : Nat, (σ' v).maxVarSucc ≤ vc + allDefs.length := by
    intro v
    have hlen : allDefs.length = S.gates.length + π_ef.defs.length := by
      dsimp only [allDefs, tseitinGateDefs, extraDefs]; rw [List.length_append, List.length_map, List.length_map]
    dsimp only [σ']
    split
    · simp only [PForm.maxVarSucc]; omega
    · split
      · simp only [PForm.maxVarSucc]; omega
      · split
        · simp only [PForm.maxVarSucc]; omega
        · simp only [PForm.maxVarSucc]; omega
  have hσ'_eq_of_lt : ∀ φ : PForm, φ.maxVarSucc ≤ π_ef.base + π_ef.defs.length →
      φ.subst σ' = φ.subst σ := by
    intro φ hle
    exact PForm.subst_congr_occurs φ fun v hv => by
      have hv_lt : v < π_ef.base + π_ef.defs.length :=
        Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv) hle
      dsimp only [σ', σ, shiftVarMap]
      split
      · rfl
      · split
        · rfl
        · simp only [hv_lt, ↓reduceIte]
  have hhyps_map' : ∀ h ∈ pefExtHyps π_ef.base π_ef.defs ++ strategySubstHyps Φ S,
      h.subst σ' ∈ strategyEqHyps Φ S ∨
        h.subst σ' ∈ pefExtHyps vc allDefs ++ pcnfMatrixPForms Φ := by
    intro h hm
    have hle : h.maxVarSucc ≤ π_ef.base + π_ef.defs.length := by
      rcases List.mem_append.mp hm with hext | hsub
      · exact pefExtHyps_maxVarSucc_le π_ef.base π_ef.defs π_ef.extValid h hext
      · exact Nat.le_trans (π_ef.hyps_lt h hsub) (Nat.le_add_right _ _)
    rw [hσ'_eq_of_lt h hle]
    exact hhyps_map h hm
  have hbot_mem : PForm.bot ∈ genFregeRun stdPFormRules [] π_ef.proof.steps := by
    have hlast := π_ef.proof.last_eq
    have hlen_pos : 0 < π_ef.proof.steps.length := List.length_pos_of_ne_nil π_ef.proof.nonempty
    have hrun_len : (genFregeRun stdPFormRules [] π_ef.proof.steps).length = π_ef.proof.steps.length := by
      rw [genFregeRun_nil_eq_map_local, List.length_map]
    have hidx : π_ef.proof.steps.length - 1 < (genFregeRun stdPFormRules [] π_ef.proof.steps).length := by
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some] at hlast
    have hmem := List.getElem_mem hidx
    rwa [hlast] at hmem
  have hq_wrap := genFregeSteps_wrapImp_to_qefDerives (Φ := Φ) (base := vc) (defs := allDefs)
    (Γ := strategyEqHyps Φ S) σ' hΓ_var hhyps_map' hσ'_var hσ'_sz
    π_ef.proof.steps [] π_ef.proof.valid PForm.bot hbot_mem
  simp only [List.map_nil, PForm.subst, PForm.listFormSize, List.sum_nil, Nat.add_zero] at hq_wrap
  have hq_bot := qef_peel_univVarsRev S extraDefs hextra_val [] (univVarsRev Φ)
    (fun u hu => mem_univVarsRev_iff.mp hu)
    (univVarsRev_strictly_decreasing Φ) _ hq_wrap
  obtain ⟨ext, hv_ext, hsz_ext, hbot_in⟩ := hq_bot [] rfl (fun _ h => by cases h)
  simp only [List.nil_append] at hv_ext hbot_in
  obtain ⟨k, hk, hget_bot⟩ := List.mem_iff_getElem.mp hbot_in
  have hk_len : k < ext.length := by simpa only [List.length_map] using hk
  let ext' := ext.take (k + 1)
  have hext'_ne : ext' ≠ [] := by
    intro h; have := congrArg List.length h
    simp only [ext', List.length_take, List.length_nil] at this; omega
  have hext'_val : qefStepsValid Φ vc allDefs [] ext' = true := by
    have hsp : ext = ext' ++ ext.drop (k + 1) := (List.take_append_drop (k + 1) ext).symm
    rw [hsp, qefStepsValid_append, Bool.and_eq_true] at hv_ext
    exact hv_ext.1
  have hext'_last : (ext'.getLast hext'_ne).formula = PForm.bot := by
    rw [List.getLast_eq_getElem]
    have hlen' : ext'.length = k + 1 := List.length_take_of_le (Nat.succ_le_of_lt hk_len)
    have hgt : ext'[ext'.length - 1]'(by omega) = ext[k]'hk_len := by
      simp only [ext', List.getElem_take, hlen', Nat.add_sub_cancel]
    rw [hgt]
    simpa only [List.getElem_map] using hget_bot
  let π : QEFProof Φ := {
    base := vc
    base_ge := S.varCount_ge
    defs := allDefs
    extValid := hall_val
    steps := ext'
    valid := hext'_val
    nonempty := hext'_ne
    last_bot := hext'_last
  }
  refine ⟨π, ?_⟩
  let M := Φ.qprefix.length + S.size + π_ef.proofSize + 2
  have hM2 : 2 ≤ M := by dsimp only [M]; omega
  have hsch1 : 1 ≤ schemaMaxTree := schemaMaxTree_pos
  have hfold_eq : ∀ (fs : List PForm) (acc : Nat),
      fs.foldl (fun a φ => a + φ.formSize) acc = acc + PForm.listFormSize fs := by
    intro fs; induction fs with
    | nil => intro acc; simp [PForm.listFormSize]
    | cons f fs ihf =>
        intro acc
        simp only [List.foldl_cons, ihf, PForm.listFormSize, List.map_cons, List.sum_cons]
        omega
  have htake_sz : PForm.listFormSize (ext'.map QEFStep.formula) ≤
      PForm.listFormSize (ext.map QEFStep.formula) := by
    have hsp : ext = ext' ++ ext.drop (k + 1) := (List.take_append_drop (k + 1) ext).symm
    conv_rhs => rw [hsp]
    rw [List.map_append, PForm.listFormSize_append]
    exact Nat.le_add_right _ _
  have hgate_ext_sz : PForm.listFormSize (pefExtHyps vc (tseitinGateDefs vc S.gates)) ≤ 23 * S.size := by
    suffices haux : ∀ (b : Nat) (gs : List OracleCircuit.Gate),
        PForm.listFormSize (pefExtHyps b (tseitinGateDefs vc gs)) ≤ 23 * gs.length from haux vc S.gates
    intro b gs; induction gs generalizing b with
    | nil => exact Nat.le_refl 0
    | cons g tail ih =>
        have hg := formSize_tseitinGateDef_le vc g
        have hih := ih (b + 1)
        simp only [tseitinGateDefs, List.map_cons, pefExtHyps, PForm.listFormSize, List.sum_cons,
          PForm.formSize_iff, PForm.formSize, List.length_cons] at hih ⊢
        omega
  have hextra_ext_sz : PForm.listFormSize (pefExtHyps gateEnd extraDefs) ≤ π_ef.proofSize := by
    dsimp only [extraDefs]
    rw [pform_listFormSize_map_shiftVarMap]
    dsimp only [PEFDeriv.proofSize]; omega
  have hpef_sz : PForm.listFormSize (pefExtHyps vc allDefs) ≤ 23 * S.size + π_ef.proofSize := by
    rw [hpef_all, PForm.listFormSize_append]; omega
  have huv_len : (univVarsRev Φ).length ≤ Φ.qprefix.length := by
    dsimp only [univVarsRev]; rw [List.length_reverse]
    exact List.length_filterMap_le _ _
  have hΓ_len : (strategyEqHyps Φ S).length ≤ Φ.qprefix.length := by
    dsimp only [strategyEqHyps]; rw [List.length_map]; exact huv_len
  have hΓ_sz : PForm.listFormSize (strategyEqHyps Φ S) = 11 * (univVarsRev Φ).length := by
    dsimp only [strategyEqHyps]
    suffices haux : ∀ (l : List Nat),
        PForm.listFormSize (l.map fun u => (PForm.var u).iff (PForm.var (S.varCount + S.univWire u))) =
          11 * l.length from haux (univVarsRev Φ)
    intro l; induction l with
    | nil => rfl
    | cons u ls ihl =>
        simp only [List.map_cons, PForm.listFormSize, List.sum_cons, PForm.formSize_iff,
          PForm.formSize, List.length_cons] at ihl ⊢
        omega
  have hsteps_sz : PForm.listFormSize (π_ef.proof.steps.map (GenFregeStep.formula stdPFormRules)) ≤
      π_ef.proofSize := by
    dsimp only [PEFDeriv.proofSize, GenFregeDeriv.proofSize, langListFormSize]
    rw [genFregeRun_nil_eq_map_local]
    dsimp only [PForm.listFormSize, pformLang]; omega
  have hsteps_len : π_ef.proof.steps.length ≤ π_ef.proofSize := by
    have h1 := π_ef.proof.proofLines_le_proofSize
    dsimp only [PEFDeriv.proofSize, GenFregeDeriv.proofLines] at h1 ⊢; omega
  have hK_le : PForm.listFormSize (strategyEqHyps Φ S) + (strategyEqHyps Φ S).length + 2 ≤ 12 * M := by
    dsimp only [M]; omega
  have hterm1 : π_ef.proof.steps.length *
      (100 * (PForm.listFormSize (strategyEqHyps Φ S) + (strategyEqHyps Φ S).length + 2) ^ 2 *
        (PForm.listFormSize (π_ef.proof.steps.map (GenFregeStep.formula stdPFormRules)) + 1)) ≤
      14400 * schemaMaxTree * M ^ 4 := by
    have hK2 := Nat.pow_le_pow_left hK_le 2
    rw [Nat.mul_pow] at hK2
    have h1 : 100 * (PForm.listFormSize (strategyEqHyps Φ S) + (strategyEqHyps Φ S).length + 2) ^ 2 ≤
        14400 * M ^ 2 := by
      have hm := Nat.mul_le_mul_left 100 hK2
      rwa [show 100 * (12 ^ 2 * M ^ 2) = 14400 * M ^ 2 by rw [← Nat.mul_assoc]; rfl] at hm
    have h2 : PForm.listFormSize (π_ef.proof.steps.map (GenFregeStep.formula stdPFormRules)) + 1 ≤ M := by
      dsimp only [M]; omega
    have h3 : π_ef.proof.steps.length ≤ M := by dsimp only [M]; omega
    have hm1 := Nat.mul_le_mul h1 h2
    have hm2 := Nat.mul_le_mul h3 hm1
    have hpow : M * (14400 * M ^ 2 * M) = 14400 * M ^ 4 := by
      calc M * (14400 * M ^ 2 * M) = 14400 * (M ^ 2 * M * M) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 14400 * M ^ 4 := by rw [← Nat.pow_succ, ← Nat.pow_succ]
    rw [hpow] at hm2
    have hm3 : 14400 * M ^ 4 ≤ 14400 * schemaMaxTree * M ^ 4 :=
      Nat.mul_le_mul_right (M ^ 4) (Nat.le_mul_of_pos_right 14400 hsch1)
    exact Nat.le_trans hm2 hm3
  have hterm2 : (univVarsRev Φ).length *
      (schemaMaxTree * (12 * (univVarsRev Φ).length + 10) + 60 * (univVarsRev Φ).length + 50) ≤
      100 * schemaMaxTree * M ^ 4 := by
    have h1 : schemaMaxTree * (12 * (univVarsRev Φ).length + 10) + 60 * (univVarsRev Φ).length + 50 ≤
        100 * schemaMaxTree * M := by
      have ha : 12 * (univVarsRev Φ).length + 10 ≤ 12 * M := by dsimp only [M]; omega
      have hb : 60 * (univVarsRev Φ).length + 50 ≤ 60 * M := by dsimp only [M]; omega
      have hma : schemaMaxTree * (12 * (univVarsRev Φ).length + 10) ≤ 12 * schemaMaxTree * M := by
        have := Nat.mul_le_mul_left schemaMaxTree ha
        rwa [show schemaMaxTree * (12 * M) = 12 * schemaMaxTree * M by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]] at this
      have hmb : 60 * (univVarsRev Φ).length + 50 ≤ 60 * schemaMaxTree * M :=
        Nat.le_trans hb (Nat.mul_le_mul_right M (Nat.le_mul_of_pos_right 60 hsch1))
      have hsum : 12 * schemaMaxTree * M + 60 * schemaMaxTree * M ≤ 100 * schemaMaxTree * M := by
        simp only [← Nat.add_mul]
        exact Nat.mul_le_mul_right M (Nat.mul_le_mul_right schemaMaxTree (by decide : 12 + 60 ≤ 100))
      omega
    have hm := Nat.mul_le_mul (show (univVarsRev Φ).length ≤ M by dsimp only [M]; omega) h1
    have heq : M * (100 * schemaMaxTree * M) = 100 * schemaMaxTree * M ^ 2 := by
      calc M * (100 * schemaMaxTree * M) = 100 * schemaMaxTree * (M * M) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 100 * schemaMaxTree * M ^ 2 := by rw [← Nat.pow_two]
    rw [heq] at hm
    have hpow24 : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)
    exact Nat.le_trans hm (Nat.mul_le_mul_left _ hpow24)
  have hpef_bound : 23 * S.size + π_ef.proofSize + 1 ≤ 25 * schemaMaxTree * M ^ 4 := by
    have h1 : 23 * S.size + π_ef.proofSize + 1 ≤ 25 * M := by dsimp only [M]; omega
    have h2 : M ≤ M ^ 4 := by
      have := Nat.pow_le_pow_right (show 1 ≤ M by omega) (by decide : 1 ≤ 4)
      rwa [Nat.pow_one] at this
    exact Nat.le_trans h1
      (Nat.le_trans (Nat.mul_le_mul_left 25 h2)
        (Nat.mul_le_mul_right (M ^ 4) (Nat.le_mul_of_pos_right 25 hsch1)))
  dsimp only [QEFProof.proofSize, π]
  rw [hfold_eq, Nat.zero_add]
  have hsum : 25 * schemaMaxTree * M ^ 4 + 14400 * schemaMaxTree * M ^ 4 +
      100 * schemaMaxTree * M ^ 4 ≤ 20000 * schemaMaxTree * M ^ 4 := by
    simp only [← Nat.add_mul]
    exact Nat.mul_le_mul_right (M ^ 4)
      (Nat.mul_le_mul_right schemaMaxTree (by decide : 25 + 14400 + 100 ≤ 20000))
  have htot_ext : PForm.listFormSize (ext'.map QEFStep.formula) ≤
      14400 * schemaMaxTree * M ^ 4 + 100 * schemaMaxTree * M ^ 4 :=
    Nat.le_trans htake_sz (Nat.le_trans hsz_ext (Nat.add_le_add hterm1 hterm2))
  change PForm.listFormSize (pefExtHyps vc allDefs) +
      PForm.listFormSize (ext'.map QEFStep.formula) + 1 ≤ 20000 * schemaMaxTree * M ^ 4
  omega

/-! ## Section 2: Theorem 3 (Direction 2) — Purely Existential Lifting & `QEFProof` ⇒ Strategy + `EF` -/

/-! ### Part 2A: Purely Existential `EF` ↔ `EF + ∀-red` Exact Lifting -/

private def substGenFregeStep (σ : Nat → PForm) : GenFregeStep pformLang → GenFregeStep pformLang
  | .hyp φ => .hyp (PForm.subst σ φ)
  | .rule idx prems τ => .rule idx prems (fun v => PForm.subst σ (τ v))

private theorem substGenFregeStep_formula (σ : Nat → PForm) (s : GenFregeStep pformLang) :
    (substGenFregeStep σ s).formula stdPFormRules = PForm.subst σ (s.formula stdPFormRules) := by
  cases s with
  | hyp φ => rfl
  | rule idx prems τ =>
      dsimp only [substGenFregeStep, GenFregeStep.formula]
      split
      · exact (PForm.subst_comp τ σ _).symm
      · rfl

private theorem substGenFregeStep_isValid {hyps₁ hyps₂ : List PForm} (σ : Nat → PForm)
    (hmap : ∀ h ∈ hyps₁, PForm.subst σ h ∈ hyps₂) (prev : List PForm)
    (s : GenFregeStep pformLang) (hv : s.isValid hyps₁ stdPFormRules prev = true) :
    (substGenFregeStep σ s).isValid hyps₂ stdPFormRules (prev.map (PForm.subst σ)) = true := by
  have hdec : ∀ {p : Prop} {d : Decidable p}, @decide p d = true → p := fun h => of_decide_eq_true h
  have hdecT : ∀ {p : Prop} {d : Decidable p}, p → @decide p d = true := fun h => decide_eq_true h
  cases s with
  | hyp φ =>
      dsimp only [substGenFregeStep, GenFregeStep.isValid] at hv ⊢
      exact hdecT (hmap φ (hdec hv))
  | rule idx prems τ =>
      dsimp only [substGenFregeStep, GenFregeStep.isValid] at hv ⊢
      split at hv
      next hlt =>
        simp only [hlt, ↓reduceDIte, Bool.and_eq_true] at hv ⊢
        refine ⟨hv.1, ?_⟩
        rw [List.all_eq_true] at hv ⊢
        intro x hx
        have h1 := hv.2 x hx
        simp only [Bool.and_eq_true] at h1 ⊢
        have hltp : x.1 < prev.length := hdec h1.1
        have hgd : prev.getD x.1 pformLang.botForm = pformLang.subst τ x.2 := hdec h1.2
        let pm : List PForm := prev.map (PForm.subst σ)
        have hltm : x.1 < pm.length := by dsimp only [pm]; simp [hltp]
        refine ⟨hdecT hltm, hdecT ?_⟩
        have hget1 : prev[x.1]'hltp = PForm.subst τ x.2 := by
          have he : prev[x.1]? = some (prev[x.1]'hltp) := List.getElem?_eq_getElem hltp
          have hgd' : prev[x.1]?.getD PForm.bot = PForm.subst τ x.2 := by
            simpa [List.getD_eq_getElem?_getD, pformLang] using hgd
          rw [he] at hgd'; exact hgd'
        have he2 : pm[x.1]? = some (pm[x.1]'hltm) := List.getElem?_eq_getElem hltm
        change pm[x.1]?.getD PForm.bot = PForm.subst (fun v => PForm.subst σ (τ v)) x.2
        rw [he2, Option.getD_some]
        have hgm : pm[x.1]'hltm = PForm.subst σ (prev[x.1]'hltp) := by
          dsimp only [pm]; exact List.getElem_map _
        rw [hgm, hget1]
        exact PForm.subst_comp τ σ x.2
      next => cases hv

private theorem substGenFregeSteps_to_qefStepsValid {Φ : PCNF} {base : Nat} {defs : List PForm}
    {hyps₁ : List PForm} (σ : Nat → PForm)
    (hmap : ∀ h ∈ hyps₁, PForm.subst σ h ∈ pefExtHyps base defs ++ pcnfMatrixPForms Φ)
    (hσ_var : ∀ v : Nat, (σ v).maxVarSucc ≤ base + defs.length) :
    ∀ (steps : List (GenFregeStep pformLang)) (prev : List PForm),
      genFregeStepsValid hyps₁ stdPFormRules prev steps = true →
      qefStepsValid Φ base defs (prev.map (PForm.subst σ))
        (steps.map fun s => QEFStep.prop (substGenFregeStep σ s)) = true
  | [], _, _ => rfl
  | s :: ss, prev, hv => by
      simp only [genFregeStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, qefStepsValid, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · simp only [QEFStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨substGenFregeStep_isValid σ hmap prev s hv.1, ?_⟩
        rw [substGenFregeStep_formula]
        exact maxVarSucc_subst_le σ (base + defs.length) hσ_var _
      · let sf : PForm := s.formula stdPFormRules
        have hih := substGenFregeSteps_to_qefStepsValid σ hmap hσ_var ss (prev ++ [sf]) hv.2
        have heq : List.map (PForm.subst σ) (prev ++ [sf]) =
            List.map (PForm.subst σ) prev ++ [(QEFStep.prop (substGenFregeStep σ s)).formula] := by
          rw [List.map_append, List.map_singleton, QEFStep.formula, substGenFregeStep_formula]
        rwa [heq] at hih

private theorem quantOf_ne_univ_of_all_exist {P : Prefix} (hex : ∀ p ∈ P, p.1 = .exist)
    (u : Nat) : quantOf P u ≠ some .univ := by
  induction P with
  | nil => simp [quantOf]
  | cons hd tl ih =>
      rcases hd with ⟨q, v⟩
      have hq : q = .exist := hex (q, v) List.mem_cons_self
      subst hq
      dsimp only [quantOf]
      by_cases huv : u = v
      · simp [huv]
      · simp only [huv, ↓reduceIte]
        exact ih fun p hp => hex p (List.mem_cons_of_mem _ hp)

/-- **Purely Existential `EF` ↔ `EF + ∀-red` Lifting:**
On any purely existential `PCNF` (`∀ p ∈ Φ.qprefix, p.1 = .exist`), `QEFProof Φ` and
`PEFDeriv (pcnfMatrixPForms Φ) PForm.bot` are equivalent with exact additive (`± 1`) size
preservation. In particular, every propositional `EF` lower bound lifts verbatim to `EF + ∀-red`. -/
theorem qef_existential_iff_pef {Φ : PCNF} (hex : ∀ p ∈ Φ.qprefix, p.1 = .exist) :
    (∀ π_ef : PEFDeriv (pcnfMatrixPForms Φ) PForm.bot,
      ∃ π : QEFProof Φ, π.proofSize = π_ef.proofSize + 1) ∧
    (∀ π : QEFProof Φ,
      ∃ π_ef : PEFDeriv (pcnfMatrixPForms Φ) PForm.bot, π_ef.proofSize + 1 = π.proofSize) := by
  have hfold_eq : ∀ (fs : List PForm) (acc : Nat),
      fs.foldl (fun a φ => a + φ.formSize) acc = acc + PForm.listFormSize fs := by
    intro fs; induction fs with
    | nil => intro acc; simp [PForm.listFormSize]
    | cons f fs ihf =>
        intro acc
        simp only [List.foldl_cons, ihf, PForm.listFormSize, List.map_cons, List.sum_cons]
        omega
  constructor
  · intro π_ef
    let newBase := max π_ef.base (pcnfVarBound Φ)
    let keepBound := min π_ef.base (pcnfVarBound Φ)
    let σ₀ := shiftVarMap keepBound π_ef.base newBase
    let σ : Nat → PForm := fun v =>
      if v < keepBound then PForm.var v
      else if v < π_ef.base then PForm.bot
      else if v < π_ef.base + π_ef.defs.length then PForm.var (newBase + (v - π_ef.base))
      else PForm.bot
    let newDefs := π_ef.defs.map (PForm.subst σ₀)
    have hkeep_ef : keepBound ≤ π_ef.base := Nat.min_le_left _ _
    have hkeep_new : keepBound ≤ newBase := Nat.le_trans hkeep_ef (Nat.le_max_left _ _)
    have hnew_val : pefExtValid newBase newDefs := by
      simpa only [Nat.add_zero] using pefExtValid_map_shiftVarMap hkeep_new 0 π_ef.defs
        (by simpa only [Nat.add_zero] using π_ef.extValid)
    have hσ_sz : ∀ φ : PForm, (φ.subst σ).formSize = φ.formSize := by
      intro φ; induction φ with
      | var v =>
          dsimp only [PForm.subst, σ]; split
          · rfl
          · split
            · rfl
            · split <;> rfl
      | bot => rfl
      | imp α β ih₁ ih₂ => simp only [PForm.subst, PForm.formSize, ih₁, ih₂]
    have hσ_var : ∀ v : Nat, (σ v).maxVarSucc ≤ newBase + newDefs.length := by
      intro v
      have hlen : newDefs.length = π_ef.defs.length := by simp [newDefs]
      dsimp only [σ]
      split
      · simp only [PForm.maxVarSucc]; omega
      · split
        · simp only [PForm.maxVarSucc]; omega
        · split
          · simp only [PForm.maxVarSucc]; omega
          · simp only [PForm.maxVarSucc]; omega
    have hσ_eq : ∀ φ : PForm, φ.maxVarSucc ≤ π_ef.base + π_ef.defs.length →
        φ.subst σ = φ.subst σ₀ := by
      intro φ hle
      exact PForm.subst_congr_occurs φ fun v hv => by
        have hv_lt : v < π_ef.base + π_ef.defs.length :=
          Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv) hle
        dsimp only [σ, σ₀, shiftVarMap]
        split
        · rfl
        · split
          · rfl
          · simp only [hv_lt, ↓reduceIte]
    have hmap : ∀ h ∈ pefExtHyps π_ef.base π_ef.defs ++ pcnfMatrixPForms Φ,
        h.subst σ ∈ pefExtHyps newBase newDefs ++ pcnfMatrixPForms Φ := by
      intro h hm
      rcases List.mem_append.mp hm with hext | hmat
      · rw [hσ_eq h (pefExtHyps_maxVarSucc_le π_ef.base π_ef.defs π_ef.extValid h hext)]
        exact List.mem_append_left _ (by
          simpa only [Nat.add_zero] using mem_pefExtHyps_map_shiftVarMap (newBase := newBase)
            hkeep_ef 0 π_ef.defs h (by simpa only [Nat.add_zero] using hext))
      · have hle_k : h.maxVarSucc ≤ keepBound :=
          Nat.le_min.mpr ⟨π_ef.hyps_lt h hmat, pcnfMatrixPForms_maxVarSucc_le Φ h hmat⟩
        rw [hσ_eq h (Nat.le_trans (π_ef.hyps_lt h hmat) (Nat.le_add_right _ _)),
          subst_shiftVarMap_of_le keepBound π_ef.base newBase hle_k]
        exact List.mem_append_right _ hmat
    let steps' := π_ef.proof.steps.map fun s => QEFStep.prop (substGenFregeStep σ s)
    have hval' : qefStepsValid Φ newBase newDefs [] steps' = true := by
      simpa only [List.map_nil] using
        substGenFregeSteps_to_qefStepsValid (Φ := Φ) (base := newBase) (defs := newDefs)
          σ hmap hσ_var π_ef.proof.steps [] π_ef.proof.valid
    have hne' : steps' ≠ [] := by
      intro h; exact π_ef.proof.nonempty (List.map_eq_nil_iff.mp h)
    have hlast' : (steps'.getLast hne').formula = PForm.bot := by
      rw [List.getLast_eq_getElem]
      have hlen : steps'.length = π_ef.proof.steps.length := by simp [steps']
      have hpos : 0 < π_ef.proof.steps.length := List.length_pos_of_ne_nil π_ef.proof.nonempty
      have hget : steps'[steps'.length - 1]'(by omega) =
          QEFStep.prop (substGenFregeStep σ (π_ef.proof.steps[π_ef.proof.steps.length - 1]'(by omega))) := by
        simp only [steps', List.getElem_map, hlen]
      rw [hget, QEFStep.formula, substGenFregeStep_formula]
      have hlast_ef := π_ef.proof.last_eq
      rw [genFregeRun_nil_eq_map_local] at hlast_ef
      let pfs : List PForm := π_ef.proof.steps.map (GenFregeStep.formula stdPFormRules)
      have hlen_pfs : pfs.length = π_ef.proof.steps.length := List.length_map _
      have hidx : π_ef.proof.steps.length - 1 < pfs.length := by omega
      have he : pfs[π_ef.proof.steps.length - 1]? = some (pfs[π_ef.proof.steps.length - 1]'hidx) :=
        List.getElem?_eq_getElem hidx
      have hgd : pfs[π_ef.proof.steps.length - 1]?.getD PForm.bot = PForm.bot := by
        simpa [List.getD_eq_getElem?_getD, pformLang, pfs] using hlast_ef
      rw [he, Option.getD_some] at hgd
      have hgm : pfs[π_ef.proof.steps.length - 1]'hidx =
          (π_ef.proof.steps[π_ef.proof.steps.length - 1]'(by omega)).formula stdPFormRules := by
        dsimp only [pfs]; exact List.getElem_map _
      rw [hgm] at hgd
      rw [hgd]; rfl
    refine ⟨{
      base := newBase
      base_ge := Nat.le_max_right _ _
      defs := newDefs
      extValid := hnew_val
      steps := steps'
      valid := hval'
      nonempty := hne'
      last_bot := hlast'
    }, ?_⟩
    dsimp only [QEFProof.proofSize, PEFDeriv.proofSize, GenFregeDeriv.proofSize, langListFormSize]
    rw [hfold_eq, Nat.zero_add, pform_listFormSize_map_shiftVarMap, genFregeRun_nil_eq_map_local]
    have hmap_sz : ∀ l : List (GenFregeStep pformLang),
        PForm.listFormSize ((l.map fun s => QEFStep.prop (substGenFregeStep σ s)).map QEFStep.formula) =
          (List.map pformLang.formSize (l.map (GenFregeStep.formula stdPFormRules))).sum := by
      intro l; induction l with
      | nil => rfl
      | cons s ss ih =>
          have hsz := hσ_sz (s.formula stdPFormRules)
          have h1 : (QEFStep.prop (substGenFregeStep σ s)).formula =
              PForm.subst σ (s.formula stdPFormRules) := substGenFregeStep_formula σ s
          change (QEFStep.prop (substGenFregeStep σ s)).formula.formSize +
              PForm.listFormSize ((ss.map fun t => QEFStep.prop (substGenFregeStep σ t)).map QEFStep.formula) =
            (s.formula stdPFormRules).formSize +
              (List.map pformLang.formSize (ss.map (GenFregeStep.formula stdPFormRules))).sum
          rw [h1, hsz, ih]
    rw [hmap_sz π_ef.proof.steps]
  · intro π
    have hall_prop : ∀ (ss : List QEFStep) (prev : List PForm),
        qefStepsValid Φ π.base π.defs prev ss = true →
        genFregeStepsValid (pefExtHyps π.base π.defs ++ pcnfMatrixPForms Φ) stdPFormRules prev
          (ss.map fun s => match s with | .prop gs => gs | .univRed _ _ _ _ => .hyp PForm.bot) = true ∧
        (ss.map fun s => match s with | .prop gs => gs | .univRed _ _ _ _ => .hyp PForm.bot).map
          (GenFregeStep.formula stdPFormRules) = ss.map QEFStep.formula := by
      intro ss; induction ss with
      | nil => intro _ _; exact ⟨rfl, rfl⟩
      | cons s st ih =>
          intro prev hv
          simp only [qefStepsValid, Bool.and_eq_true] at hv
          cases s with
          | prop gs =>
              simp only [QEFStep.isValid, Bool.and_eq_true] at hv
              let gsf : PForm := gs.formula stdPFormRules
              have hih := ih (prev ++ [gsf]) hv.2
              refine ⟨?_, ?_⟩
              · simp only [List.map_cons, genFregeStepsValid, hv.1.1, Bool.true_and]
                exact hih.1
              · simp only [List.map_cons, QEFStep.formula]; exact congrArg (gsf :: ·) hih.2
          | univRed u b idx concl =>
              dsimp only [QEFStep.isValid] at hv
              cases hget : prev[idx]? with
              | none => rw [hget] at hv; cases hv.1
              | some φ₀ =>
                  rw [hget] at hv
                  simp only [Bool.and_eq_true, beq_iff_eq] at hv
                  exact False.elim (quantOf_ne_univ_of_all_exist hex u hv.1.1.1)
    obtain ⟨hval_gf, hmap_eq⟩ := hall_prop π.steps [] π.valid
    let steps_gf := π.steps.map fun s => match s with | .prop gs => gs | .univRed _ _ _ _ => .hyp PForm.bot
    have hne_gf : steps_gf ≠ [] := by
      intro h; exact π.nonempty (List.map_eq_nil_iff.mp h)
    have hlast_gf : (genFregeRun stdPFormRules [] steps_gf).getD (steps_gf.length - 1) pformLang.botForm =
        PForm.bot := by
      rw [genFregeRun_nil_eq_map_local, hmap_eq]
      have hlen : steps_gf.length = π.steps.length := by simp [steps_gf]
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      let qfs : List PForm := π.steps.map QEFStep.formula
      have hidx : π.steps.length - 1 < qfs.length := by simp [qfs]; omega
      rw [hlen]
      change qfs[π.steps.length - 1]?.getD PForm.bot = PForm.bot
      rw [List.getElem?_eq_getElem hidx, Option.getD_some]
      have hgm : qfs[π.steps.length - 1]'hidx = (π.steps[π.steps.length - 1]'(by omega)).formula := by
        dsimp only [qfs]; exact List.getElem_map _
      rw [hgm]
      have hl := π.last_bot
      rwa [List.getLast_eq_getElem] at hl
    let π_ef : PEFDeriv (pcnfMatrixPForms Φ) PForm.bot := {
      base := π.base
      defs := π.defs
      hyps_lt := fun h hm => Nat.le_trans (pcnfMatrixPForms_maxVarSucc_le Φ h hm) π.base_ge
      goal_lt := Nat.zero_le _
      extValid := π.extValid
      proof := {
        steps := steps_gf
        valid := hval_gf
        nonempty := hne_gf
        last_eq := hlast_gf
      }
    }
    refine ⟨π_ef, ?_⟩
    dsimp only [QEFProof.proofSize, PEFDeriv.proofSize, GenFregeDeriv.proofSize, langListFormSize, π_ef]
    rw [hfold_eq, Nat.zero_add, genFregeRun_nil_eq_map_local, hmap_eq]
    rfl


/-! ## Section 3: The Beyersdorff–Bonacina–Chew–Janjic Transfer Dichotomy & Master Synthesis -/

/-- Polynomial-size `EF + ∀-red` refutability for a `PCNF` family `Φ`. -/
def HasPolyQEF (Φ : Nat → PCNF) : Prop :=
  ∃ (C k : Nat), ∀ n : Nat, ∃ π : QEFProof (Φ n), π.proofSize ≤ C * (n + 2) ^ k

/-- Joint polynomial-size circuit `∀`-strategy and propositional `EF` refutability for a `PCNF` family `Φ`. -/
def HasPolyCircuitStrategyAndEF (Φ : Nat → PCNF) : Prop :=
  ∃ (C k : Nat), ∀ n : Nat,
    ∃ (S : CircuitUnivStrategy (Φ n)) (π_ef : PEFDeriv (strategySubstHyps (Φ n) S) PForm.bot),
      S.size ≤ C * (n + 2) ^ k ∧ π_ef.proofSize ≤ C * (n + 2) ^ k

/-- **Theorem 3 (BBCJ Exact Equivalence):**
For any `PCNF` family `Φ` with polynomial prefix length and matrix size, `Φ` admits polynomial-size
`EF + ∀-red` refutations if and only if it admits polynomial-size pure Boolean circuit `∀`-strategies
`S n` whose substituted CNFs `strategySubstHyps (Φ n) (S n)` admit polynomial-size propositional
`EF` refutations. -/
theorem qef_poly_iff_strategy_poly_and_ef_poly (Φ : Nat → PCNF)
    (hpoly : ∃ (C₀ k₀ : Nat), ∀ n : Nat,
      (Φ n).qprefix.length + PForm.listFormSize (pcnfMatrixPForms (Φ n)) ≤ C₀ * (n + 2) ^ k₀) :
    HasPolyQEF Φ ↔ HasPolyCircuitStrategyAndEF Φ := by
  obtain ⟨C₀, k₀, hC₀⟩ := hpoly
  constructor
  · rintro ⟨C, k, hQ⟩
    refine ⟨20000 * transferSchemaConst * (C₀ + C + 2) ^ 3, 3 * max k₀ k, fun n => ?_⟩
    obtain ⟨π, hπ⟩ := hQ n
    obtain ⟨_, hS_sz, _⟩ := qEF_extracts_circuit_strategy π
    have hbase : (Φ n).qprefix.length + π.proofSize + 2 ≤ (C₀ + C + 2) * (n + 2) ^ max k₀ k := by
      have h1 : (Φ n).qprefix.length ≤ C₀ * (n + 2) ^ max k₀ k :=
        Nat.le_trans (by have := hC₀ n; omega)
          (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_right (by omega) (Nat.le_max_left k₀ k)))
      have h2 : π.proofSize ≤ C * (n + 2) ^ max k₀ k :=
        Nat.le_trans hπ (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) (Nat.le_max_right k₀ k)))
      have h3 : 2 ≤ 2 * (n + 2) ^ max k₀ k := Nat.le_mul_of_pos_right 2 (Nat.pow_pos (by omega))
      simp only [Nat.add_mul]; omega
    have hcub : ((Φ n).qprefix.length + π.proofSize + 2) ^ 3 ≤
        (C₀ + C + 2) ^ 3 * (n + 2) ^ (3 * max k₀ k) := by
      have h1 := Nat.pow_le_pow_left hbase 3
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (max k₀ k) 3] at h1
      exact h1
    have h1 : (extractQEFCircuitStrategy π).size ≤ 10 * ((Φ n).qprefix.length + π.proofSize + 2) := by omega
    have h2 : (Φ n).qprefix.length + π.proofSize + 2 ≤ ((Φ n).qprefix.length + π.proofSize + 2) ^ 3 := by
      rw [Nat.pow_succ, Nat.pow_two]
      exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
    obtain ⟨π_ef, hpef⟩ := qef_to_strategy_pefDeriv π
    refine ⟨extractQEFCircuitStrategy π, π_ef, ?_, ?_⟩
    · have h10 : 10 ≤ 20000 * transferSchemaConst :=
        Nat.le_trans (by decide : 10 ≤ 20000) (Nat.le_mul_of_pos_right 20000 transferSchemaConst_pos)
      rw [Nat.mul_assoc (20000 * transferSchemaConst)]
      exact Nat.le_trans h1 (Nat.mul_le_mul h10 (Nat.le_trans h2 hcub))
    · rw [Nat.mul_assoc (20000 * transferSchemaConst)]
      exact Nat.le_trans hpef (Nat.mul_le_mul_left (20000 * transferSchemaConst) hcub)
  · rintro ⟨C, k, hSE⟩
    refine ⟨20000 * schemaMaxTree * (C₀ + 2 * C + 2) ^ 4, 4 * max k₀ k, fun n => ?_⟩
    obtain ⟨S, π_ef, hS, hE⟩ := hSE n
    have hbase : (Φ n).qprefix.length + S.size + π_ef.proofSize + 2 ≤
        (C₀ + 2 * C + 2) * (n + 2) ^ max k₀ k := by
      have h1 : (Φ n).qprefix.length ≤ C₀ * (n + 2) ^ max k₀ k :=
        Nat.le_trans (by have := hC₀ n; omega)
          (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_right (by omega) (Nat.le_max_left k₀ k)))
      have h2 : S.size ≤ C * (n + 2) ^ max k₀ k :=
        Nat.le_trans hS (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) (Nat.le_max_right k₀ k)))
      have h3 : π_ef.proofSize ≤ C * (n + 2) ^ max k₀ k :=
        Nat.le_trans hE (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) (Nat.le_max_right k₀ k)))
      have h4 : 2 ≤ 2 * (n + 2) ^ max k₀ k := Nat.le_mul_of_pos_right 2 (Nat.pow_pos (by omega))
      simp only [Nat.add_mul, show 2 * C = C + C by omega]; omega
    have h4th : ((Φ n).qprefix.length + S.size + π_ef.proofSize + 2) ^ 4 ≤
        (C₀ + 2 * C + 2) ^ 4 * (n + 2) ^ (4 * max k₀ k) := by
      have h := Nat.pow_le_pow_left hbase 4
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (max k₀ k) 4] at h
      exact h
    obtain ⟨π, hπ⟩ := qef_from_circuit_strategy_and_ef S π_ef
    refine ⟨π, Nat.le_trans hπ ?_⟩
    rw [Nat.mul_assoc (20000 * schemaMaxTree)]
    exact Nat.mul_le_mul_left (20000 * schemaMaxTree) h4th

/-- **Theorem 3 (BBCJ Superpolynomial Dichotomy):**
For any polynomial-size `PCNF` family `Φ`, superpolynomial `EF + ∀-red` hardness holds if and
only if no polynomial-size circuit `∀`-strategy family admits polynomial-size propositional `EF`
refutations of the substituted CNFs; in particular, for *every* polynomial-size circuit strategy
family `S`, `strategySubstHyps (Φ n) (S n)` cannot have polynomial-size propositional `EF`
refutations (forcing either `PSPACE ⊄ P/poly` or superpolynomial propositional `EF` lower bounds). -/
theorem qef_superpoly_iff_ef_hard_or_strategy_not_in_ppoly (Φ : Nat → PCNF)
    (hpoly : ∃ (C₀ k₀ : Nat), ∀ n : Nat,
      (Φ n).qprefix.length + PForm.listFormSize (pcnfMatrixPForms (Φ n)) ≤ C₀ * (n + 2) ^ k₀) :
    (¬ HasPolyQEF Φ ↔ ¬ HasPolyCircuitStrategyAndEF Φ) ∧
    (¬ HasPolyQEF Φ →
      ∀ (S : ∀ n : Nat, CircuitUnivStrategy (Φ n)),
        (∃ C₁ k₁ : Nat, ∀ n : Nat, (S n).size ≤ C₁ * (n + 2) ^ k₁) →
        ¬ (∃ C₂ k₂ : Nat, ∀ n : Nat,
            ∃ π_ef : PEFDeriv (strategySubstHyps (Φ n) (S n)) PForm.bot,
              π_ef.proofSize ≤ C₂ * (n + 2) ^ k₂)) := by
  have hiff := qef_poly_iff_strategy_poly_and_ef_poly Φ hpoly
  refine ⟨Iff.not hiff, fun hnot S hS hE => hnot (hiff.mpr ?_)⟩
  obtain ⟨C₁, k₁, hC₁⟩ := hS
  obtain ⟨C₂, k₂, hC₂⟩ := hE
  refine ⟨C₁ + C₂, max k₁ k₂, fun n => ?_⟩
  obtain ⟨π_ef, hπ_ef⟩ := hC₂ n
  have h1 : (S n).size ≤ (C₁ + C₂) * (n + 2) ^ max k₁ k₂ := by
    have ha := Nat.le_trans (hC₁ n)
      (Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_right (by omega) (Nat.le_max_left k₁ k₂)))
    have hb : C₁ * (n + 2) ^ max k₁ k₂ ≤ (C₁ + C₂) * (n + 2) ^ max k₁ k₂ :=
      Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_trans ha hb
  have h2 : π_ef.proofSize ≤ (C₁ + C₂) * (n + 2) ^ max k₁ k₂ := by
    have ha := Nat.le_trans hπ_ef
      (Nat.mul_le_mul_left C₂ (Nat.pow_le_pow_right (by omega) (Nat.le_max_right k₁ k₂)))
    have hb : C₂ * (n + 2) ^ max k₁ k₂ ≤ (C₁ + C₂) * (n + 2) ^ max k₁ k₂ :=
      Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_trans ha hb
  exact ⟨S n, π_ef, h1, h2⟩

/-- **Master Synthesis Theorem — Beyersdorff–Bonacina–Chew–Janjic Line-Based QBF Proof Complexity
(`qbf_frege_genuine_transfer_master`):**
Unifies all components of the `C-Frege + ∀-red` QBF proof-complexity framework in a single
theorem:
1. **Unconditional Soundness** of `AC⁰-Frege + ∀-red`, `TC⁰-Frege + ∀-red`, `Frege + ∀-red`,
   and `EF + ∀-red`.
2. **Complete Hierarchy `p`-Simulations:**
   `QU-Res / Q-Res ≤_p AC⁰-Frege + ∀-red ≤_p TC⁰-Frege + ∀-red ≤_p Frege + ∀-red ≤_p EF + ∀-red`.
3. **Theorem 1 (Strategy Extraction):** Constant-depth `AC⁰` strategy extraction for
   `AC⁰-Frege + ∀-red` and linear-size pure Boolean circuit strategy extraction (plus direct
   strategy-circuit lower-bound lifting) for `EF + ∀-red`.
4. **Theorem 2 (Genuine Unconditional Separation `AC⁰-Frege + ∀-red ⊊_p TC⁰-Frege + ∀-red`):**
   On `QParity_n`, both fixed universal restrictions are propositionally easy (`O(n)`-size
   `DAGResProof` / `ForallExpResProof`), `TC⁰-Frege + ∀-red` refutes `QParity_n` in depth `4`
   and size `O(n^7)`, yet every depth-`d` `AC⁰-Frege + ∀-red` refutation requires exponential
   size `3^ℓ ≤ 4(n + 4|π| + 2)`, proving `¬ (AC⁰-Frege + ∀-red ≥_p TC⁰-Frege + ∀-red)`.
5. **Theorem 3 (Exact BBCJ Transfer Dichotomy):** Bidirectional `QEFProof` ↔ Circuit Strategy
   + Propositional `EF` polynomial equivalence, purely existential `EF` ↔ `EF + ∀-red`
   equivalence, and the exact `PSPACE ⊄ P/poly ∨ EF superpolynomial` dichotomy. -/
theorem qbf_frege_genuine_transfer_master :
    -- 1. Unconditional Soundness
    ((∀ d Φ, QAC0FregeProof d Φ → evalPCNF Φ = false) ∧
     (∀ d Φ, QTC0FregeProof d Φ → evalPCNF Φ = false) ∧
     (∀ Φ, QFregeProof Φ → evalPCNF Φ = false) ∧
     (∀ Φ, QEFProof Φ → evalPCNF Φ = false)) ∧
    -- 2. Complete Hierarchy p-Simulations
    ((∀ {Φ : PCNF} (π : QUResProof Φ),
        ∃ π' : QAC0FregeProof 1 Φ,
          π'.symbolSize ≤
            π.size * (6 * Φ.qprefix.length + 8 * qbfResMaxClauseLen π.steps + 21) *
              (4 * qbfResMaxClauseLen π.steps + 6) + 2) ∧
     (∀ {d : Nat} {Φ : PCNF} (π : QAC0FregeProof d Φ),
        ∃ π' : QTC0FregeProof d Φ, π'.symbolSize = π.symbolSize) ∧
     (∀ {d : Nat} {Φ : PCNF} (π : QTC0FregeProof d Φ),
        ∃ π' : QFregeProof Φ,
          π'.proofSize ≤
            2 ^ 205 * schemaMaxTree * 8192 ^ (6 * d) * (π.symbolSize + 4) ^ (48 * d + 73)) ∧
     (∀ {Φ : PCNF} (π : QFregeProof Φ),
        ∃ π' : QEFProof Φ, π'.proofSize = π.proofSize)) ∧
    -- 3. Theorem 1: AC0 & General Boolean Circuit Strategy Extraction + Lower-Bound Lifting
    ((∀ {Φ : PCNF} (π : QEFProof Φ),
        let S := extractQEFCircuitStrategy π
        S.Winning ∧ S.size ≤ Φ.qprefix.length + 10 * π.proofSize + 2) ∧
     (∀ {Φ : PCNF} {B : Nat},
        (∀ S : CircuitUnivStrategy Φ, S.Winning → B < S.size) →
        ∀ π : QEFProof Φ, B < Φ.qprefix.length + 10 * π.proofSize + 2)) ∧
    -- 4. Theorem 2: Unconditional Genuine AC0-Frege+∀red ⊊_p TC0-Frege+∀red Separation on QParity_n
    ((∀ n, 1 ≤ n →
        (∀ b : Bool, ∃ a : QAssign, a n = b ∧ evalMatrix (qparityMatrix n) a = true) ∧
        (∀ x ∈ wordsOfLen n, ∃ π : DAGResProof (qparityFixedInputCNF n x), π.size ≤ 4 * n + 4) ∧
        (∃ π : ForallExpResProof (qparityPCNF n), π.size ≤ 18 * n + 4)) ∧
     (∀ n, 1 ≤ n → ∃ π : QTC0FregeProof 4 (qparityPCNF n), π.symbolSize ≤ 10 ^ 8 * (n + 4) ^ 7) ∧
     (∀ d n ℓ, 1 ≤ n → 1 ≤ ℓ → 16 * ((2 * ℓ) ^ (d + 3) + 1) ^ 2 ≤ n + 1 →
        ∀ π : QAC0FregeProof d (qparityPCNF n), 3 ^ ℓ ≤ 4 * (n + 4 * π.symbolSize + 2)) ∧
     (∀ d₀ C K, ¬ (∀ n, 1 ≤ n → ∀ π : QTC0FregeProof 4 (qparityPCNF n),
        ∃ π' : QAC0FregeProof d₀ (qparityPCNF n),
          π'.symbolSize ≤ C * (π.symbolSize + n + 2) ^ K))) ∧
    -- 5. Theorem 3: Exact BBCJ Circuit-vs-Propositional Transfer Dichotomy
    ((∀ {Φ : PCNF} (S : CircuitUnivStrategy Φ)
        (π_ef : PEFDeriv (strategySubstHyps Φ S) PForm.bot),
        ∃ π : QEFProof Φ,
          π.proofSize ≤ 20000 * schemaMaxTree *
            (Φ.qprefix.length + S.size + π_ef.proofSize + 2) ^ 4) ∧
     (∀ {Φ : PCNF} (π : QEFProof Φ),
        ∃ π_ef : PEFDeriv (strategySubstHyps Φ (extractQEFCircuitStrategy π)) PForm.bot,
          π_ef.proofSize ≤ 20000 * transferSchemaConst *
            (Φ.qprefix.length + π.proofSize + 2) ^ 3) ∧
     (∀ {Φ : PCNF}, (∀ p ∈ Φ.qprefix, p.1 = .exist) →
        (∀ π_ef : PEFDeriv (pcnfMatrixPForms Φ) PForm.bot,
          ∃ π : QEFProof Φ, π.proofSize = π_ef.proofSize + 1) ∧
        (∀ π : QEFProof Φ,
          ∃ π_ef : PEFDeriv (pcnfMatrixPForms Φ) PForm.bot, π_ef.proofSize + 1 = π.proofSize)) ∧
     (∀ Φ : Nat → PCNF,
        (∃ C₀ k₀, ∀ n, (Φ n).qprefix.length + PForm.listFormSize (pcnfMatrixPForms (Φ n)) ≤
          C₀ * (n + 2) ^ k₀) →
        (HasPolyQEF Φ ↔ HasPolyCircuitStrategyAndEF Φ) ∧
        (¬ HasPolyQEF Φ ↔ ¬ HasPolyCircuitStrategyAndEF Φ))) := by
  have hhier := qbf_frege_hierarchy_p_simulations
  have hsep := qtc0Frege_exponentially_separates_from_qac0Frege
  refine ⟨⟨fun _ _ π => qAC0Frege_sound π, fun _ _ π => qTC0Frege_sound π,
      fun _ π => qFrege_sound π, fun _ π => qEF_sound π⟩,
    ⟨hhier.1, hhier.2.2.1, hhier.2.2.2.1, hhier.2.2.2.2⟩,
    ⟨fun π => ⟨(qEF_extracts_circuit_strategy π).1, (qEF_extracts_circuit_strategy π).2.1⟩,
      fun hlb π => qef_lower_bound_of_strategy_circuit_lower_bound hlb π⟩,
    ⟨hsep.2.2.2, hsep.2.1, hsep.2.2.1, fun d₀ C K => qac0Frege_cannot_p_simulate_qtc0Frege d₀ C K⟩,
    ⟨fun S π_ef => qef_from_circuit_strategy_and_ef S π_ef,
      fun π => qef_to_strategy_pefDeriv π,
      fun hex => qef_existential_iff_pef hex,
      fun Φ hpoly => ⟨qef_poly_iff_strategy_poly_and_ef_poly Φ hpoly,
        (qef_superpoly_iff_ef_hard_or_strategy_not_in_ppoly Φ hpoly).1⟩⟩⟩

end PNP.QBFFregeGenuineTransfer
