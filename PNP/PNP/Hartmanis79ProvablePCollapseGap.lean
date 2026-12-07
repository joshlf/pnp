/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HH76ProvableTimeAndGapCore
import PNP.HH76TwoSidedOracleIndependence
import PNP.Sch82UniformDiagonalizationCore
import PNP.NaturalProofsBarrier

/-!
# Hartmanis '79 Provable-P Collapse Gap and Kowalczyk '82 Presentability (`PNP.Hartmanis79ProvablePCollapseGap`)

This module formalizes Hartmanis's (1979) strict gap between provably polynomial-time computation
and genuine polynomial-time computation (`ProvP(Peano) ⊊ InP`), Kowalczyk's (1982) presentability
consequences for formal theories, the explicit contrast between Hartmanis–Hopcroft (1976)
relativized independence and unrelativized `P vs. NP`, and choice-free `decide` witnesses on small
proof-switching schedules:

* J. Hartmanis and J. E. Hopcroft, *"Independence results in computer science"*, *SIGACT News*
  **8**(4):13–24 (1976), `doi:10.1145/1008335.1008336`.
* Juris Hartmanis, *"Relations between diagonalization, proof systems, and complexity gaps"*,
  *Theoretical Computer Science* **8**(2):239–253 (1979), `doi:10.1016/0304-3975(79)90047-1`
  (preliminary STOC '77, `doi:10.1145/800105.803412`).
* Wojciech Kowalczyk, *"Some connections between presentability of complexity classes and the power
  of formal systems of reasoning"*, *Fundamenta Informaticae* **5**(2):243–256 (1982),
  `doi:10.3233/fi-1982-5207`.

## Main Sections and Results

1. **Hartmanis '79 Provable-P Strict Inclusion (`hartmanis79_provP_strict_subset_inP`):**
   Under standard-model soundness `[ℕ↓[ℒₒᵣ] ⊧* Peano]`, every `Peano`-provably polynomial-time
   presented specification `Φ` (`ProvablePolyLangPres Peano Φ`) lies in `InPLangPres Φ`, while the
   explicit arithmetic presentation `hartmanisGapFormula` (`¬Peano.consistent`) satisfies
   `InPLangPres hartmanisGapFormula ∧ ¬ProvablePolyLangPres Peano hartmanisGapFormula`.
   An explicit extensional contrast notes why fixing a presentation `Φ` (or program code `e`) is
   essential: `ProvP(Peano) ⊊ InP` holds over program codes (`mfCode`) and arithmetic language
   presentations (`hartmanisGapFormula`).
2. **Kowalczyk '82 Extension Hierarchy and Uniform Diagonalization:**
   Proves that the true `Σ₁`-sound extension `T_con := Peano ∪ {Peano.consistent.val}` strictly
   enlarges both `ProvablePolyProg` (bringing in `mfCode`) and `ProvablePolyLangPres` (bringing in
   `hartmanisGapFormula`), while still preserving `ProvP(T_con) ⊆ InP`; and bridges
   `PNP.Sch82.RecPresentable` / `sch82_uniform_diagonalization` /
   `sch82_countable_union_diagonalization` to show that every recursively presentable subclass of
   `InNP` closed under finite variations misses intermediate sets whenever `P ≠ NP`.
3. **Relativized vs. Unrelativized Independence Contrast (`hh76_relativized_vs_unrelativized_contrast`):**
   Contrasts two-sided `Peano` independence of `relPeqNP hh76OracleDef`, uniform separation
   `Peano ⊢ ∼relPeqNP (bgsSepAt p)`, and unprovable finite-slice consistency triggers with the
   fixed unrelativized arithmetic equivalence `SATCertificate.inP_satWord_iff_satExists`.
4. **Choice-Free `decide` Witnesses on Small Proof-Switching Schedules:**
   Provides concrete finite `decide` witnesses verifying untriggered baseline preservation (`≤ 3`)
   and triggered cutoff switching (`r₀ = 2`) without `Classical.choice`.
-/

namespace PNP.Hartmanis79ProvablePCollapseGap

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ReifiedPartrec PNP.ComputablePeanoProof PNP.PrimitiveProofPredicate
open PNP.ArithmeticCoding PNP.ArithmeticEvaluator PNP.ArithmeticPowerLaws
open PNP.ArithmeticRegisterExecution PNP.WordNormalization PNP.HFSWordTable
open PNP.BinaryBlock PNP.RegisterMachineBlock PNP.SlowProgram
open PNP.HH76ProvableTimeAndGapCore
open PNP.HH76TwoSidedOracleIndependence
open PNP.OracleTrigger (triggeredOracle firstTrigger)
open Semiformula (Evalb eval_substs)
open LogicalConnective (HomClass)
open LogicalConnective.HomClass (map_and)
open LogicalConnective.Prop (and_eq)
open Matrix (comp₁ comp₂ comp₃ comp₄ cons_val_zero cons_val_one cons_val_succ)

local instance (priority := high) {V : Type*} [ORingStructure V] : Nonempty V := ⟨0⟩

/-! ### 1. Hartmanis '79 Provable-P Strict Gap (`ProvP(Peano) ⊊ InP`) -/

/-- Explicit arithmetic presentation witnessing `InPLangPres \ ProvablePolyLangPres Peano`:
`hartmanisGapFormula(x)` asserts `¬Peano.consistent`, which is everywhere `false` on `Nat` under
`Consistent Peano`, yet `Peano` cannot certify any polynomial-time decider as matching it. -/
noncomputable def hartmanisGapFormula : ArithmeticSemisentence 1 :=
  “x. ¬!Peano.consistent”

private theorem hartmanisGapFormula_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (x : V) :
    hartmanisGapFormula.Evalb ![x] ↔ ¬Peano.Consistent V := by
  simp [hartmanisGapFormula, Evalb, eval_substs, consistent.defined]

private def constFalseProg : PNP.BinaryMachine.Program :=
  compileUnboundedProg 1 [mkHalt] false

private theorem next_of_observe_pos_V {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (e s : V) (h : PNP.ArithmeticExecution.observe e s ≠ 0) :
    PNP.ArithmeticExecution.next e s = s := by
  have hs : PNP.ArithmeticMachine.instruction e
        (PNP.ArithmeticExecution.label s) (PNP.ArithmeticExecution.head s) ≠ 0 ∧
      sndIdx (PNP.ArithmeticMachine.instruction e
        (PNP.ArithmeticExecution.label s) (PNP.ArithmeticExecution.head s)) = 0 ∧
      (PNP.ArithmeticExecution.head s = 1 ∨ PNP.ArithmeticExecution.head s = 2) := by
    by_contra hn; exact h (by simp [PNP.ArithmeticExecution.observe, hn])
  have hop : π₂ (PNP.ArithmeticMachine.instruction e
      (PNP.ArithmeticExecution.label s) (PNP.ArithmeticExecution.head s) - 1) = 0 := by
    simpa [sndIdx] using hs.2.1
  simp [PNP.ArithmeticExecution.next, hs.1, hop, PNP.ArithmeticExecution.action]

private theorem constFalseProg_evalV {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    (x : V) :
    evaluate ((Encodable.encode constFalseProg : Nat) : V) x
      (81 * power (WordNormalization.length x + 1) 1) = 1 := by
  have hhalt : RegHaltsInV 1 [mkHalt] (initCfgV 1 (WordNormalization.length x)) 0 := by
    have hinit0 : initCfgV (V := V) 1 (WordNormalization.length x) =
        ⟪((0 : Nat) : V), ⟪WordNormalization.length x, 0⟫⟫ := by
      simp [initCfgV, initRegsV]
    refine ⟨?_, fun _ hu => (not_lt_of_ge (Arithmetic.zero_le _) hu).elim⟩
    rw [regRunCfgV_zero, hinit0, regStepOptV_lookup_nat]
    simp [mkHalt, execInstrOptV, instrHalts]
  obtain ⟨T_tot, _, htot_hi, hge, _⟩ :=
    compileUnboundedProg_evalV_of_halts (by decide : 0 < 1) [mkHalt] false x hhalt
  apply hge
  calc T_tot ≤ 16 * (0 + 1) * (0 + 2 * WordNormalization.length x + ((1 : Nat) : V) + 4) + 1 :=
        htot_hi
    _ = 32 * WordNormalization.length x + 81 := by norm_num; ring
    _ ≤ 81 * WordNormalization.length x + 81 :=
        add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (le_refl 81)
    _ = 81 * (WordNormalization.length x + 1) := by ring
    _ = 81 * power (WordNormalization.length x + 1) 1 := by rw [power_one]

private theorem constFalseProg_ne_twoV {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    (x t : V) :
    evaluate ((Encodable.encode constFalseProg : Nat) : V) x t ≠ 2 := by
  intro ht2
  have h1 := constFalseProg_evalV (V := V) x
  set t₀ : V := 81 * power (WordNormalization.length x + 1) 1
  rcases le_total t t₀ with hle | hle
  · obtain ⟨d, hd⟩ := le_iff_exists_add.mp hle
    have hnz : PNP.ArithmeticExecution.observe ((Encodable.encode constFalseProg : Nat) : V)
        (PNP.ArithmeticExecution.run ((Encodable.encode constFalseProg : Nat) : V)
          (init x) t) ≠ 0 := by
      rw [← evaluate, ht2]; norm_num
    have hfix := next_of_observe_pos_V _ _ hnz
    have h2 : evaluate ((Encodable.encode constFalseProg : Nat) : V) x t₀ = 2 := by
      rw [hd, evaluate, PNP.ArithmeticRunLaws.run_add,
        PNP.ArithmeticRunLaws.run_fixed _ _ _ hfix, ← evaluate, ht2]
    exact (by norm_num : (2 : V) ≠ 1) (h2.symm.trans h1)
  · obtain ⟨d, hd⟩ := le_iff_exists_add.mp hle
    have hnz : PNP.ArithmeticExecution.observe ((Encodable.encode constFalseProg : Nat) : V)
        (PNP.ArithmeticExecution.run ((Encodable.encode constFalseProg : Nat) : V)
          (init x) t₀) ≠ 0 := by
      rw [← evaluate, h1]; exact Arithmetic.one_ne_zero
    have hfix := next_of_observe_pos_V _ _ hnz
    have h1' : evaluate ((Encodable.encode constFalseProg : Nat) : V) x t = 1 := by
      rw [hd, evaluate, PNP.ArithmeticRunLaws.run_add,
        PNP.ArithmeticRunLaws.run_fixed _ _ _ hfix, ← evaluate, h1]
    exact (by norm_num : (1 : V) ≠ 2) (h1'.symm.trans ht2)

private theorem constFalseProg_nat (xs : Word) :
    PNP.BinaryMachine.evaluate constFalseProg xs (81 * (xs.length + 1) ^ 1) = some false := by
  have hev := constFalseProg_evalV (V := Nat) (encodeWordNat xs)
  have hlen : WordNormalization.length (V := Nat) (encodeWordNat xs) = xs.length := by
    simp [encodeWordNat_eq, WordNormalization.length_encodeWord]
  have hpow : power (V := Nat) (WordNormalization.length (encodeWordNat xs) + 1) 1 =
      (xs.length + 1) ^ 1 := by
    rw [PNP.ArithmeticEvaluator.power_nat, hlen]
  have hev_nat : evaluate (V := Nat) (Encodable.encode constFalseProg) (encodeWordNat xs)
      (81 * (xs.length + 1) ^ 1) = 1 := by
    convert hev using 2 <;> simp [natCast_nat, hpow]
  have hcor := PNP.ArithmeticCorrespondence.evaluate_code_encodeWord
    (Encodable.encode constFalseProg) xs (81 * (xs.length + 1) ^ 1)
  rw [← encodeWordNat_eq xs, PNP.BinaryMachine.evalCode_encode] at hcor
  exact Encodable.encode_injective (hcor.symm.trans hev_nat)

/-- Under `[Entailment.Consistent Peano]`, `langOf hartmanisGapFormula` is identically `false`,
so `hartmanisGapFormula` belongs to `InPLangPres`. -/
theorem hartmanisGapFormula_inP [Entailment.Consistent Peano] :
    InPLangPres hartmanisGapFormula := by
  refine ⟨constFalseProg, 81, 1, fun xs => ?_⟩
  have hcon : Peano.Consistent ℕ := (standard_consistent Peano).mpr inferInstance
  have hlang : langOf hartmanisGapFormula xs = false := by
    classical
    simp [langOf, hartmanisGapFormula_eval, hcon]
  rw [hlang]
  exact constFalseProg_nat xs

/-- Under `[Entailment.Consistent Peano]`, `Peano` cannot prove that any program decides
`hartmanisGapFormula` within a polynomial bound (`¬ProvablePolyLangPres Peano hartmanisGapFormula`). -/
theorem hartmanisGapFormula_not_provP [Entailment.Consistent Peano] :
    ¬ProvablePolyLangPres Peano hartmanisGapFormula := by
  rintro ⟨e, c, k, hp⟩
  have hsound := Theory.Proof.sound hp (inferInstance : ℕ↓[ℒₒᵣ] ⊧* Peano)
  have hcorr_stmt : ℕ↓[ℒₒᵣ] ⊧ langSpecCorrect hartmanisGapFormula e c k := by
    have hs : (ℕ↓[ℒₒᵣ] ⊧ langSpecCorrect hartmanisGapFormula e c k) ∧
        (ℕ↓[ℒₒᵣ] ⊧ timeBound/[(↑e : ClosedTerm ℒₒᵣ), ↑c, ↑k]) := by
      simpa [models_iff] using hsound
    exact hs.1
  have hcorr := (models_langSpecCorrect (V := Nat) hartmanisGapFormula e c k).mp hcorr_stmt
  have hev_nat : evaluate (V := Nat) e (encodeWordNat []) c = 1 := by
    have hl : (WordNormalization.length (V := Nat) (encodeWordNat []) : Nat) = 0 := by
      simp [encodeWordNat_eq, WordNormalization.length_encodeWord]
    have hpow : power (V := Nat) (WordNormalization.length (encodeWordNat []) + 1) k = 1 := by
      rw [PNP.ArithmeticEvaluator.power_nat, hl, zero_add, one_pow]
    have hcon : Peano.Consistent ℕ := (standard_consistent Peano).mpr inferInstance
    have hnot : ¬hartmanisGapFormula.Evalb (M := Nat) ![encodeWordNat []] := by
      rw [hartmanisGapFormula_eval]; exact fun hn => hn hcon
    have h1 := (hcorr (encodeWordNat [])).2
    simp only [natCast_nat, hpow, mul_one] at h1
    exact h1.mpr hnot
  let σ : ArithmeticSentence :=
    “!evaluateDef.val 1 !!(↑e) !!(↑(encodeWordNat [])) !!(↑c)”
  have hσ_sig : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ := by simp [σ]
  have hσ_nat : ℕ↓[ℒₒᵣ] ⊧ σ := by
    simpa [σ, models_iff, numeral_eq_natCast] using hev_nat.symm
  have hσ_I : (𝗜𝚺₁ : ArithmeticTheory) ⊢ σ := sigma_one_completeness hσ_sig hσ_nat
  have hσ_pa : Peano ⊢ σ := Entailment.WeakerThan.pbl hσ_I
  have hcons : Peano ⊢ Peano.consistent.val := by
    refine complete.{0} Peano _ fun M _ hM => ?_
    have hls := Theory.Proof.sound hp hM
    have hs1 : M↓[ℒₒᵣ] ⊧ langSpecCorrect hartmanisGapFormula e c k := by
      have hsplit : (M↓[ℒₒᵣ] ⊧ langSpecCorrect hartmanisGapFormula e c k) ∧
          (M↓[ℒₒᵣ] ⊧ timeBound/[(↑e : ClosedTerm ℒₒᵣ), ↑c, ↑k]) := by
        simpa [models_iff] using hls
      exact hsplit.1
    have hs2 := Theory.Proof.sound hσ_pa hM
    simp [σ, models_iff, numeral_eq_natCast] at hs2
    have h1 := ((models_langSpecCorrect (V := M) hartmanisGapFormula e c k).mp hs1
      ((encodeWordNat [] : Nat) : M)).2
    have hlen : WordNormalization.length (V := M) ((encodeWordNat [] : Nat) : M) = (0 : M) := by
      rw [encodeWordNat_cast (V := M) []]
      simp [WordNormalization.length_encodeWord]
    have hpow_one : ∀ m : Nat, power (V := M) (1 : M) (m : M) = (1 : M) := by
      intro m
      induction m with
      | zero => simp [power_zero]
      | succ m ih =>
        rw [Nat.cast_add, Nat.cast_one, PNP.ArithmeticEvaluator.power_succ, ih, mul_one]
    have hpow : power (V := M) (WordNormalization.length ((encodeWordNat [] : Nat) : M) + 1)
        (k : M) = (1 : M) := by
      rw [hlen, zero_add]
      exact hpow_one k
    rw [hpow, mul_one] at h1
    have hnot : ¬hartmanisGapFormula.Evalb ![((encodeWordNat [] : Nat) : M)] :=
      h1.mp hs2.symm
    rw [hartmanisGapFormula_eval] at hnot
    simpa [models_iff, consistent.defined] using not_not.mp hnot
  exact consistent_unprovable Peano hcons

/-- **Hartmanis '79 Strict Inclusion (`ProvP(Peano) ⊊ InP`)** under standard-model soundness
`[ℕ↓[ℒₒᵣ] ⊧* Peano]`:
1. Every `Peano`-provably polynomial-time presented language `Φ` decides a genuine `InP` language
   (`ProvablePolyLangPres Peano Φ → InPLangPres Φ`).
2. Conversely, `hartmanisGapFormula` belongs to `InPLangPres` yet NOT to
   `ProvablePolyLangPres Peano`.
3. By contrast, bare consistency does not yield inclusion: `T_incon = Peano ∪ Peano.Incon`
   satisfies `Entailment.Consistent T_incon` yet places the non-`InP` specification `phiBad` into
   `ProvablePolyLangPres T_incon`. -/
theorem hartmanis79_provP_strict_subset_inP [hNat : ℕ↓[ℒₒᵣ] ⊧* Peano] :
    (∀ Φ : ArithmeticSemisentence 1, ProvablePolyLangPres Peano Φ → InPLangPres Φ) ∧
    (∃ Φ : ArithmeticSemisentence 1, InPLangPres Φ ∧ ¬ProvablePolyLangPres Peano Φ) ∧
    (Entailment.Consistent T_incon ∧ ProvablePolyLangPres T_incon phiBad ∧ ¬InPLangPres phiBad) :=
  ⟨fun _ h => provablePolyLangPres_imp_inP Peano h,
   ⟨hartmanisGapFormula, hartmanisGapFormula_inP, hartmanisGapFormula_not_provP⟩,
   ⟨consistent_tIncon, tIncon_proves_phiBad_provablePoly, phiBad_nat_not_inP⟩⟩

/-- **Presentation vs. Program-Level Gap Summary:**
Combining `provablePolyProg_peano_strict_subset_polyTimeCode` (`mfCode`) and
`hartmanis79_provP_strict_subset_inP` (`hartmanisGapFormula`), `Peano`-provable polynomial time is
strictly contained in genuine polynomial time at both the program level and the presented-language
level. -/
theorem hartmanis79_program_and_presentation_gaps [Entailment.Consistent Peano] :
    (∀ e : Nat, ProvablePolyProg Peano e → PolyTimeCode e) ∧
    (PolyTimeCode mfCode ∧ ¬ProvablePolyProg Peano mfCode) ∧
    (∀ Φ : ArithmeticSemisentence 1, ProvablePolyLangPres Peano Φ → InPLangPres Φ) ∧
    (InPLangPres hartmanisGapFormula ∧ ¬ProvablePolyLangPres Peano hartmanisGapFormula) :=
  ⟨fun _ => provablePolyProg_peano_subset_polyTimeCode,
   ⟨hh76_mf_polyTimeCode, hh76_mf_unprovable_polyTime⟩,
   fun _ => provablePolyLangPres_imp_inP Peano,
   hartmanisGapFormula_inP, hartmanisGapFormula_not_provP⟩

/-! ### 2. Kowalczyk '82 Extension Hierarchy and Presentability Consequences -/

/-- True `Σ₁`-sound extension `T_con := Peano ∪ {Peano.consistent.val}` obtained by adjoining
`Con(PA)` to `Peano`. -/
abbrev T_con : ArithmeticTheory := insert Peano.consistent.val Peano

/-- Under `[Entailment.Consistent Peano]`, the standard model `ℕ` models `T_con`, so `T_con` is
`Σ₁`-sound and consistent. -/
instance tCon_models_nat [Entailment.Consistent Peano] : ℕ↓[ℒₒᵣ] ⊧* T_con := by
  refine models_theory_iff.mpr fun φ hφ => ?_
  rcases hφ with rfl | hpa
  · simpa [models_iff, consistent.defined] using (standard_consistent Peano).mpr inferInstance
  · exact (models_theory_iff.mp (inferInstance : ℕ↓[ℒₒᵣ] ⊧* Peano)) _ hpa

/-- `Peano` is a subtheory of `T_con`. -/
instance peano_le_tCon : Peano ⪯ T_con :=
  Entailment.WeakerThan.ofSubset (Set.subset_insert _ _)

/-- `𝗜𝚺₁` is a subtheory of `T_con` via `Peano`. -/
instance iSigma1_le_tCon : 𝗜𝚺₁ ⪯ T_con :=
  Entailment.WeakerThan.trans (inferInstance : 𝗜𝚺₁ ⪯ Peano) peano_le_tCon

/-- `T_con` proves `Peano.consistent.val`, hence certifies `mfCode ∈ ProvablePolyProg T_con` and
places `hartmanisGapFormula` into `ProvablePolyLangPres T_con` — witnessing **Kowalczyk '82**:
strengthening a sound formal theory strictly expands its provably polynomial-time programs and
presentations while preserving `ProvP(T_con) ⊆ InP`. -/
theorem kowalczyk82_tCon_strictly_expands_provP [Entailment.Consistent Peano] :
    (ProvablePolyProg T_con mfCode ∧ ¬ProvablePolyProg Peano mfCode) ∧
    (ProvablePolyLangPres T_con hartmanisGapFormula ∧
      ¬ProvablePolyLangPres Peano hartmanisGapFormula) ∧
    (∀ e : Nat, ProvablePolyProg T_con e → PolyTimeCode e) ∧
    (∀ Φ : ArithmeticSemisentence 1, ProvablePolyLangPres T_con Φ → InPLangPres Φ) := by
  have hcon_t : T_con ⊢ Peano.consistent.val :=
    Entailment.by_axm (Set.mem_insert Peano.consistent.val Peano)
  have hmf_t : ProvablePolyProg T_con mfCode := by
    have hiff : T_con ⊢ polyTimeSentence mfCode 🡘 Peano.consistent.val :=
      Entailment.WeakerThan.pbl pa_mf_polyTime_iff_consistent
    exact Entailment.mdp (Entailment.C_of_E_mpr hiff) hcon_t
  have hgap_t : ProvablePolyLangPres T_con hartmanisGapFormula := by
    refine ⟨Encodable.encode constFalseProg, 81, 1, complete.{0} T_con _ fun M _ hM => ?_⟩
    have hI : M↓[ℒₒᵣ] ⊧* Peano := ModelsTheory.of_provably_subtheory M Peano T_con inferInstance
    have hcon_M : Peano.Consistent M := by
      have hs := Theory.Proof.sound hcon_t hM
      simpa [models_iff, consistent.defined] using hs
    have hphi_f : ∀ x : M, ¬hartmanisGapFormula.Evalb ![x] := fun x hx =>
      (hartmanisGapFormula_eval x).mp hx hcon_M
    have hev1 : ∀ x : M,
        evaluate ((Encodable.encode constFalseProg : Nat) : M) x
          (((81 : Nat) : M) * power (WordNormalization.length x + 1) ((1 : Nat) : M)) = 1 :=
      fun x => by
        simpa only [Nat.cast_ofNat, Nat.cast_one] using constFalseProg_evalV (V := M) x
    rw [models_iff, map_and, and_eq, ← models_iff, ← models_iff]
    refine ⟨(models_langSpecCorrect (V := M) hartmanisGapFormula _ 81 1).mpr fun x => ?_, ?_⟩
    · refine ⟨⟨fun h2 => False.elim (constFalseProg_ne_twoV (V := M) x _ h2),
          fun hp => False.elim (hphi_f x hp)⟩,
        ⟨fun _ => hphi_f x, fun _ => hev1 x⟩⟩
    · rw [models_timeBound_subst3]
      intro x
      rw [hev1 x]
      exact Arithmetic.one_ne_zero
  exact ⟨⟨hmf_t, hh76_mf_runtime_independence.2.1⟩,
    ⟨hgap_t, hartmanisGapFormula_not_provP⟩,
    fun _ h => provablePolyProg_imp_polyTimeCode T_con h,
    fun _ h => provablePolyLangPres_imp_inP T_con h⟩

private theorem not_npCompleteClass_emptyLang :
    ¬PNP.Sch82.NPCompleteClass PNP.Sch82.emptyLang := by
  rintro ⟨_, hred⟩
  obtain ⟨N₁, _⟩ := PNP.Sch82.npCompleteLang_infAndCoInf 0
  obtain ⟨xt, _, hxt⟩ := N₁
  obtain ⟨_, g, _, hfg⟩ := hred
  have h1 := hfg xt
  simp only [PNP.Sch82.emptyLang] at h1
  rw [hxt] at h1
  exact Bool.noConfusion h1

/-- **Kowalczyk '82 Presentability & Uniform Diagonalization Consequence:**
For any recursively presentable class `𝒞` closed under finite variations that omits
`PNP.Sch82.npCompleteLang` (assuming `P ≠ NP` via `¬PNP.Sch82.InP PNP.Sch82.npCompleteLang`),
`PNP.Sch82.sch82_uniform_diagonalization` produces an intermediate language
`D ∈ InNP \ (InP ∪ 𝒞 ∪ NPCompleteClass)` — proving that `InNP \ InP` itself is never
recursively presentable when `P ≠ NP` and that every presentable subclass `𝒞 ⊆ InP` leaves
genuine intermediate `NP` gaps. -/
theorem kowalczyk82_recPresentable_intermediate_gap
    {𝒞 : PNP.Sch82.LangClass}
    (hrec : PNP.Sch82.RecPresentable 𝒞)
    (hfv : PNP.Sch82.ClosedUnderFiniteVar 𝒞)
    (hnot : ¬𝒞 PNP.Sch82.npCompleteLang)
    (hPneNP : ¬PNP.Sch82.InP PNP.Sch82.npCompleteLang) :
    ∃ G : PNP.Sch82.Lang, PNP.Sch82.InP G ∧
      let D := PNP.Sch82.sch82DiagLang PNP.Sch82.npCompleteLang PNP.Sch82.emptyLang G
      PNP.Sch82.InNP D ∧ ¬PNP.Sch82.InP D ∧ ¬𝒞 D ∧ ¬PNP.Sch82.PolyManyOneRed PNP.Sch82.npCompleteLang D := by
  have hU_rec := PNP.Sch82.classUnion_recPresentable PNP.Sch82.inP_recPresentable hrec
  have hU_fv := PNP.Sch82.classUnion_closedUnderFiniteVar PNP.Sch82.inP_closedUnderFiniteVar hfv
  have hU_not : ¬PNP.Sch82.ClassUnion PNP.Sch82.InP 𝒞 PNP.Sch82.npCompleteLang := by
    rintro (h | h)
    · exact hPneNP h
    · exact hnot h
  have hNPC_rec := PNP.Sch82.hardIn_recPresentable
    PNP.Sch82.inNP_recPresentable PNP.Sch82.inNP_closedUnderFiniteVar
    (PNP.Sch82.inNP_subset_decidable PNP.Sch82.npCompleteLang_inNP)
    PNP.Sch82.npCompleteLang_inNP hPneNP
  have hNPC_fv := PNP.Sch82.hardIn_closedUnderFiniteVar
    PNP.Sch82.inNP_closedUnderFiniteVar hPneNP
  obtain ⟨G, hGP, ⟨hnotU, hnotNPC⟩, _, _, hNP, _⟩ :=
    PNP.Sch82.sch82_uniform_diagonalization hU_rec hU_fv hNPC_rec hNPC_fv
      (PNP.Sch82.inNP_subset_decidable PNP.Sch82.npCompleteLang_inNP)
      (PNP.Sch82.inP_subset_decidable PNP.Sch82.emptyLang_inP)
      hU_not not_npCompleteClass_emptyLang
  have hD_NP : PNP.Sch82.InNP
      (PNP.Sch82.sch82DiagLang PNP.Sch82.npCompleteLang PNP.Sch82.emptyLang G) :=
    hNP PNP.Sch82.npCompleteLang_inNP PNP.Sch82.emptyLang_inP
  refine ⟨G, hGP, hD_NP, fun hP => hnotU (Or.inl hP), fun hC => hnotU (Or.inr hC), ?_⟩
  intro hred
  exact hnotNPC ⟨hD_NP, hred⟩

/-- **Kowalczyk '82 Countable-Union Presentability Gap:**
For any effective sequence `F : ℕ → LangClass` of recursively presentable, finite-variation-closed
subclasses of `InP` (or any classes omitting `npCompleteLang`), `sch82_countable_union_diagonalization`
yields a single `D ∈ InNP \ (InP ∪ ⋃_k F k)`. -/
theorem kowalczyk82_countable_union_gap
    {F : ℕ → PNP.Sch82.LangClass}
    (hseq : PNP.Sch82.EffectiveRecPresentableSeq F)
    (hfv : ∀ k, PNP.Sch82.ClosedUnderFiniteVar (F k))
    (hnot : ∀ k, ¬F k PNP.Sch82.npCompleteLang)
    (hPneNP : ¬PNP.Sch82.InP PNP.Sch82.npCompleteLang) :
    ∃ G : PNP.Sch82.Lang, PNP.Sch82.InP G ∧
      let D := PNP.Sch82.sch82DiagLang PNP.Sch82.npCompleteLang PNP.Sch82.emptyLang G
      PNP.Sch82.InNP D ∧ ¬PNP.Sch82.InP D ∧ (∀ k : ℕ, ¬F k D) := by
  have hU_rec := PNP.Sch82.classUnion_recPresentable PNP.Sch82.inP_recPresentable
    (PNP.Sch82.countableUnion_recPresentable hseq)
  have hU_fv := PNP.Sch82.classUnion_closedUnderFiniteVar PNP.Sch82.inP_closedUnderFiniteVar
    (PNP.Sch82.countableUnion_closedUnderFiniteVar hfv)
  have hU_not : ¬PNP.Sch82.ClassUnion PNP.Sch82.InP (PNP.Sch82.CountableUnion F)
      PNP.Sch82.npCompleteLang := by
    rintro (h | ⟨k, hk⟩)
    · exact hPneNP h
    · exact hnot k hk
  exact ⟨(kowalczyk82_recPresentable_intermediate_gap
      (PNP.Sch82.countableUnion_recPresentable hseq)
      (PNP.Sch82.countableUnion_closedUnderFiniteVar hfv)
      (fun ⟨k, hk⟩ => hnot k hk) hPneNP).choose,
    let G := (kowalczyk82_recPresentable_intermediate_gap
      (PNP.Sch82.countableUnion_recPresentable hseq)
      (PNP.Sch82.countableUnion_closedUnderFiniteVar hfv)
      (fun ⟨k, hk⟩ => hnot k hk) hPneNP).choose
    let hspec := (kowalczyk82_recPresentable_intermediate_gap
      (PNP.Sch82.countableUnion_recPresentable hseq)
      (PNP.Sch82.countableUnion_closedUnderFiniteVar hfv)
      (fun ⟨k, hk⟩ => hnot k hk) hPneNP).choose_spec
    ⟨hspec.1, hspec.2.1, hspec.2.2.1, fun k hk => hspec.2.2.2.1 ⟨k, hk⟩⟩⟩

/-! ### 3. Relativized Independence vs. Unrelativized `P vs. NP` -/

/-- **Explicit Contrast: HH '76 Relativized Independence vs. Unrelativized `P vs. NP`:**
1. `hh76Oracle` agrees pointwise with `bstar` on `Nat` (`P^{hh76Oracle} = NP^{hh76Oracle}`), yet
   both `relPeqNP hh76OracleDef` and `∼relPeqNP hh76OracleDef` are unprovable in `Peano`.
2. By contrast, `bgsSepAt p` is provably separating in `Peano` (`Peano ⊢ ∼relPeqNP (bgsSepAt p)`),
   and `bstarDef` has a provable baseline certificate (`pa_bstar_specCert_baseline`).
3. Meanwhile, unrelativized `SATCertificate.InP SATCertificate.satWord` is equivalent to the fixed
   arithmetic truth `SATCertificate.satExists.Evalb (M := Nat) ![]`, and `Peano`'s inability to
   decide the self-referential oracle switch `hh76OracleDef` (or `M_F`'s runtime, or
   `switchedGuardASTSentence`) does NOT imply independence of unrelativized `P vs. NP`. -/
theorem hh76_relativized_vs_unrelativized_contrast [Entailment.Consistent Peano] :
    ((Primrec hh76Oracle ∧ ∀ q : List Bool, hh76Oracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (Peano ⊬ relPeqNP hh76OracleDef) ∧ (Peano ⊬ ∼relPeqNP hh76OracleDef)) ∧
    ((∀ p : Nat, Peano ⊢ ∼relPeqNP (bgsSepAt p)) ∧
      (Peano ⊢ (PNP.OracleCircuitVerifier.oracleSpecCert PNP.ArithmeticCircuitClosure.bstarDef)/[
        (↑PNP.OracleCounterexample.baselineCertIndex : ClosedTerm ℒₒᵣ)])) ∧
    ((Peano ⊬ polyTimeSentence mfCode) ∧ (Peano ⊬ ∼polyTimeSentence mfCode) ∧
      (Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardASTSentence)) ∧
    (SATCertificate.InP SATCertificate.satWord ↔
      SATCertificate.satExists.Evalb (M := Nat) ![]) :=
  ⟨⟨⟨hh76_two_sided_oracle_independence.1, hh76_two_sided_oracle_independence.2.1⟩,
    hh76_two_sided_oracle_independence.2.2.2.1,
    hh76_two_sided_oracle_independence.2.2.2.2⟩,
   ⟨pa_bgsSep_not_relPeqNP_uniform, PNP.OracleCounterexample.pa_bstar_specCert_baseline⟩,
   ⟨hh76_mf_runtime_independence.2.1, hh76_mf_runtime_independence.2.2,
    PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger.2.1⟩,
   SATCertificate.inP_satWord_iff_satExists⟩

/-! ### 4. Choice-Free `decide` Witnesses on Small Proof-Switching Schedules -/

/-- Decidable finite baseline toy predicate on words of length `< 4` (prefix bit `false` and
even length). -/
def smallBaseline (q : List Bool) : Bool :=
  match q with
  | false :: _ => q.length % 2 == 0
  | _ => false

/-- Decidable finite separating branch parameterized by cutoff `p`: matches `smallBaseline`
strictly below length `p`, and flips to `true` on all-`true` words of length `p`. -/
def smallCutoffBranch (p : Nat) (q : List Bool) : Bool :=
  if q.length < p then smallBaseline q else q.all id

/-- Concrete finite proof-switching schedule parameterized by a trigger predicate `trig : Nat → Bool`:
looks for the least `r ≤ q.length` with `trig r = true` and switches to `smallCutoffBranch (r + 1)`
upon triggering. -/
def smallSwitchSchedule (trig : Nat → Bool) (q : List Bool) : Bool :=
  triggeredOracle List.length smallBaseline (fun r => smallCutoffBranch (r + 1)) trig q

private def allWordsUpTo : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
      let prev := allWordsUpTo n
      prev ++ (prev.map (false :: ·)) ++ (prev.map (true :: ·))

/-- Choice-free `decide` witness: when no trigger fires up to length `3`, `smallSwitchSchedule`
agrees identically with `smallBaseline` on every word of length `≤ 3`. -/
theorem smallSwitchSchedule_untriggered_witness :
    (allWordsUpTo 3).all (fun q =>
      smallSwitchSchedule (fun _ => false) q == smallBaseline q) = true := by
  decide

/-- Choice-free `decide` witness: when the earliest trigger fires at `r₀ = 2` (`trig r := r == 2`),
`smallSwitchSchedule` agrees with `smallBaseline` on every word of length `< 3` and flips to
`smallCutoffBranch 3` (accepting `[true, true, true]`) at length `3`. -/
theorem smallSwitchSchedule_triggered_at_two_witness :
    firstTrigger (fun r => decide (r = 2)) 3 = some 2 ∧
    (allWordsUpTo 2).all (fun q =>
      smallSwitchSchedule (fun r => decide (r = 2)) q == smallBaseline q) = true ∧
    smallSwitchSchedule (fun r => decide (r = 2)) [true, true, true] = true ∧
    smallBaseline [true, true, true] = false := by
  decide

end PNP.Hartmanis79ProvablePCollapseGap
