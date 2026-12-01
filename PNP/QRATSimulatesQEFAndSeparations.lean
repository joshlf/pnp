/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QuantifiedRATProofSystemCore
import PNP.QBFSemanticHardFamilies
import PNP.QBFFregeGenuineTransfer

/-!
# `QRAT` Simulates Extended QBF Frege (`EF + ∀-red`) and Strictly Dominates Resolution & Bounded-Depth Frege

This module proves the proof-theoretic simulation and separation package relating `QRAT` and
`ExtQRATProof` of `PNP.QuantifiedRATProofSystemCore` (Heule–Seidl–Biere, *J. Autom. Reason.* 2017;
Chew–Heule, *SAT 2022*) to the published QBF hierarchy (`PNP.QBFSemanticHardFamilies`,
`PNP.QBFFregeGenuineTransfer`).

## Main results

1. **Extension variables in `O(1)` `QRATA` steps** (`qrat_extension_and`, `qrat_extension_eq`,
   `qrat_extension_xor`, `qrat_extension_imp`): the definitional clauses of a fresh existential
   variable defining conjunction, equivalence/negation, parity, or implication (inputs quantified
   earlier in the prefix) are added by `3`, `2`, `4`, or `3` `QRATA` steps with empty hint lists.
2. **Step-preserving simulation of `Q-Res` and `QU-Res`** (`qres_p_simulated_by_qrat`,
   `qures_p_simulated_by_qrat`): every refutation of size `s` compiles to a `QRATProof` of size
   `≤ 2 * s`.
3. **Linear-size `QRAT` refutations of hard resolution families** (`qrat_qparity_linear_refutation`,
   `qrat_equalityQBF_linear_refutation`, `qrat_kbkf_linear_refutation`,
   `qrat_kbkflq_linear_refutation`): linear refutations for `QParity_n` (`≤ 10 * n` padded),
   `Equality_n` (`≤ 3 * n + 1`), `KBKF_n` (`≤ 26 * n + 10`), and `KBKF-lq_n` (`≤ 34 * n + 14`).
4. **Unconditional polynomial simulation of `EF + ∀-red` and `Frege + ∀-red`**
   (`qef_p_simulated_by_extQRAT`, `qfrege_p_simulated_by_extQRAT`): every `QEFProof` or
   `QFregeProof` compiles cleanly via dependency-ordered Tseitin/extension prefix interleaving into
   an `ExtQRATProof` of quadratic size (`≤ 16 * π.proofSize ^ 2`).
5. **Strict separations across resolution and `AC⁰-Frege + ∀-red`** (`qRes_strictly_below_qrat`,
   `quRes_strictly_below_qrat`, `ldQRes_irCalc_forallExp_beaten_by_qrat`,
   `ac0FregeForallRed_strictly_below_qrat`): `QRAT` polynomially simulates `Q-Res`, `QU-Res`, and
   fixed-depth `AC⁰-Frege + ∀-red` while strictly separating from `Q-Res`, `QU-Res`, `LD-Q-Res`,
   `IR-calc`, `∀Exp+Res`, and fixed-depth `AC⁰-Frege + ∀-red` on `KBKF_n`, `KBKF-lq_n`,
   `Equality_n`, and `QParity_n`.
6. **Unconditional BBCP barrier transfer** (`qrat_superpoly_lb_implies_ef_or_circuit_lb`): combining
   `qef_p_simulated_by_extQRAT` with `qef_superpoly_iff_ef_hard_or_strategy_not_in_ppoly`, any
   superpolynomial `ExtQRATProof` lower bound on a polynomial-size `PCNF` family precludes
   simultaneous polynomial-size circuit `∀`-strategies and polynomial-size propositional `EF`.
-/

namespace PNP.QRATSimulatesQEFAndSeparations

open PNP.QBFProofComplexityCore
open PNP.QuantifiedRATProofSystemCore
open PNP.QBFStrategyLowerBounds
open PNP.QBFStrategyAndSeparations
open PNP.QBFExpansionAndLDQResBounds
open PNP.QBFKBKFAndIRCalcBounds
open PNP.QBFKBKFLqLowerBound
open PNP.QBFIRCalcKBKFLowerBound
open PNP.QBFLatticeCompleteSeparations
open PNP.QBFSemanticHardFamilies
open PNP.ExtendedAndSubstitutionFrege
open PNP.QBFFregeStrategyCore
open PNP.QBFFregeParitySeparation
open PNP.QBFFregeHierarchySim
open PNP.QBFFregeCircuitStrategy
open PNP.QBFFregeGenuineTransfer
open PNP.IRMCalcCore
open PNP.LongDistanceQResCore
open PNP.QBFFregeAC0Compile (schemaMaxTree)

/-! ## Section 1: Extension Variables via `QRATA` -/

/-- Definitional clauses of `z ↔ (ℓ₁ ∧ ℓ₂)`. -/
def extAndClauses (z : Nat) (l₁ l₂ : QLit) : List QClause :=
  [[⟨z, false⟩, l₁], [⟨z, false⟩, l₂], [⟨z, true⟩, qlitNeg l₁, qlitNeg l₂]]

/-- The three `QRATA` steps introducing `z ↔ (ℓ₁ ∧ ℓ₂)`. -/
def extAndSteps (z : Nat) (l₁ l₂ : QLit) : List QRATStep :=
  [.qratAdd [⟨z, false⟩, l₁] ⟨z, false⟩ [], .qratAdd [⟨z, false⟩, l₂] ⟨z, false⟩ [],
    .qratAdd [⟨z, true⟩, qlitNeg l₁, qlitNeg l₂] ⟨z, true⟩ []]

/-- A literal quantified before `z` is not on `z`. -/
private theorem var_ne_of_level_lt {P : Prefix} {k : QLit} {z : Nat}
    (h : levelOf P k.var < levelOf P z) : k.var ≠ z :=
  fun he => Nat.lt_irrefl _ (by rw [he] at h; exact h)

/-- **`AND` extension in `3` `QRATA` steps.** -/
theorem qrat_extension_and {P : Prefix} {F : List QClause} {z : Nat} {l₁ l₂ : QLit}
    (hz : quantOf P z = some .exist) (hfresh : ∀ D ∈ F, ∀ k ∈ D, k.var ≠ z)
    (h₁ : levelOf P l₁.var < levelOf P z) (h₂ : levelOf P l₂.var < levelOf P z) :
    runQRAT P F (extAndSteps z l₁ l₂) = some (F ++ extAndClauses z l₁ l₂) := by
  have hn₁ := var_ne_of_level_lt h₁
  have hn₂ := var_ne_of_level_lt h₂
  have s1 : (QRATStep.qratAdd [⟨z, false⟩, l₁] ⟨z, false⟩ []).apply P F =
      some (F ++ [[⟨z, false⟩, l₁]]) :=
    apply_qratAdd_of_taut hz List.mem_cons_self fun D hD hzD =>
      absurd rfl (hfresh D hD _ hzD)
  have s2 : (QRATStep.qratAdd [⟨z, false⟩, l₂] ⟨z, false⟩ []).apply P (F ++ [[⟨z, false⟩, l₁]]) =
      some (F ++ [[⟨z, false⟩, l₁]] ++ [[⟨z, false⟩, l₂]]) := by
    refine apply_qratAdd_of_taut hz List.mem_cons_self fun D hD hzD => ?_
    rcases List.mem_append.mp hD with hD | hD
    · exact absurd rfl (hfresh D hD _ hzD)
    · rw [List.mem_singleton.mp hD] at hzD
      rcases List.mem_cons.mp hzD with h | h
      · cases h
      · exact absurd (congrArg QLit.var (List.mem_singleton.mp h)).symm hn₁
  have s3 : (QRATStep.qratAdd [⟨z, true⟩, qlitNeg l₁, qlitNeg l₂] ⟨z, true⟩ []).apply P
      (F ++ [[⟨z, false⟩, l₁]] ++ [[⟨z, false⟩, l₂]]) =
      some (F ++ [[⟨z, false⟩, l₁]] ++ [[⟨z, false⟩, l₂]] ++
        [[⟨z, true⟩, qlitNeg l₁, qlitNeg l₂]]) := by
    refine apply_qratAdd_of_taut hz List.mem_cons_self fun D hD hzD => ?_
    simp only [List.mem_append, List.mem_singleton] at hD
    rcases hD with (hD | rfl) | rfl
    · exact absurd rfl (hfresh D hD _ hzD)
    · exact ⟨l₁, List.mem_cons_of_mem _ List.mem_cons_self, h₁, by simp⟩
    · exact ⟨l₂, List.mem_cons_of_mem _ List.mem_cons_self, h₂, by simp⟩
  rw [extAndSteps, runQRAT_cons_of_apply s1, runQRAT_cons_of_apply s2, runQRAT_singleton s3]
  simp only [extAndClauses, List.append_assoc, List.cons_append, List.nil_append]

/-- Definitional clauses of `c ↔ a` (input literal `a`, fresh variable `c`). -/
def extEqClauses (a : QLit) (c : Nat) : List QClause :=
  [[a, ⟨c, false⟩], [qlitNeg a, ⟨c, true⟩]]

/-- The two `QRATA` steps introducing `c ↔ a`. -/
def extEqSteps (a : QLit) (c : Nat) : List QRATStep :=
  [.qratAdd [a, ⟨c, false⟩] ⟨c, false⟩ [], .qratAdd [qlitNeg a, ⟨c, true⟩] ⟨c, true⟩ []]

/-- **Equivalence (and, with `a` negated, negation) extension in `2` `QRATA` steps.** -/
theorem qrat_extension_eq {P : Prefix} {F : List QClause} {a : QLit} {c : Nat}
    (hc : quantOf P c = some .exist) (hfresh : ∀ D ∈ F, ∀ k ∈ D, k.var ≠ c)
    (ha : levelOf P a.var < levelOf P c) :
    runQRAT P F (extEqSteps a c) = some (F ++ extEqClauses a c) := by
  have hna := var_ne_of_level_lt ha
  have s1 : (QRATStep.qratAdd [a, ⟨c, false⟩] ⟨c, false⟩ []).apply P F =
      some (F ++ [[a, ⟨c, false⟩]]) :=
    apply_qratAdd_of_taut hc (List.mem_cons_of_mem _ List.mem_cons_self) fun D hD hzD =>
      absurd rfl (hfresh D hD _ hzD)
  have s2 : (QRATStep.qratAdd [qlitNeg a, ⟨c, true⟩] ⟨c, true⟩ []).apply P (F ++ [[a, ⟨c, false⟩]]) =
      some (F ++ [[a, ⟨c, false⟩]] ++ [[qlitNeg a, ⟨c, true⟩]]) := by
    refine apply_qratAdd_of_taut hc (List.mem_cons_of_mem _ List.mem_cons_self) fun D hD hzD => ?_
    rcases List.mem_append.mp hD with hD | hD
    · exact absurd rfl (hfresh D hD _ hzD)
    · rw [List.mem_singleton.mp hD]
      exact ⟨a, List.mem_cons_self, ha, List.mem_cons_self⟩
  rw [extEqSteps, runQRAT_cons_of_apply s1, runQRAT_singleton s2]
  simp only [extEqClauses, List.append_assoc, List.cons_append, List.nil_append]

/-- Definitional clauses of `c ↔ (a ⊕ b)` over variables `a`, `b`, and fresh `c`. -/
def extXorClauses (a b c : Nat) : List QClause :=
  [[⟨a, true⟩, ⟨b, true⟩, ⟨c, false⟩], [⟨a, false⟩, ⟨b, false⟩, ⟨c, false⟩],
    [⟨a, true⟩, ⟨b, false⟩, ⟨c, true⟩], [⟨a, false⟩, ⟨b, true⟩, ⟨c, true⟩]]

/-- The four `QRATA` steps introducing `c ↔ (a ⊕ b)`. -/
def extXorSteps (a b c : Nat) : List QRATStep :=
  [.qratAdd [⟨a, true⟩, ⟨b, true⟩, ⟨c, false⟩] ⟨c, false⟩ [],
    .qratAdd [⟨a, false⟩, ⟨b, false⟩, ⟨c, false⟩] ⟨c, false⟩ [],
    .qratAdd [⟨a, true⟩, ⟨b, false⟩, ⟨c, true⟩] ⟨c, true⟩ [],
    .qratAdd [⟨a, false⟩, ⟨b, true⟩, ⟨c, true⟩] ⟨c, true⟩ []]

/-- **`XOR` extension in `4` `QRATA` steps.** -/
theorem qrat_extension_xor {P : Prefix} {F : List QClause} {a b c : Nat}
    (hc : quantOf P c = some .exist) (hfresh : ∀ D ∈ F, ∀ k ∈ D, k.var ≠ c)
    (ha : levelOf P a < levelOf P c) (hb : levelOf P b < levelOf P c) :
    runQRAT P F (extXorSteps a b c) = some (F ++ extXorClauses a b c) := by
  have hac : a ≠ c := fun he => Nat.lt_irrefl _ (by rw [he] at ha; exact ha)
  have hbc : b ≠ c := fun he => Nat.lt_irrefl _ (by rw [he] at hb; exact hb)
  have hmem3 : ∀ {x y z : QLit}, z ∈ [x, y, z] :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have s1 : (QRATStep.qratAdd [⟨a, true⟩, ⟨b, true⟩, ⟨c, false⟩] ⟨c, false⟩ []).apply P F =
      some (F ++ [[⟨a, true⟩, ⟨b, true⟩, ⟨c, false⟩]]) :=
    apply_qratAdd_of_taut hc hmem3 fun D hD hzD => absurd rfl (hfresh D hD _ hzD)
  have s2 : (QRATStep.qratAdd [⟨a, false⟩, ⟨b, false⟩, ⟨c, false⟩] ⟨c, false⟩ []).apply P
      (F ++ [[⟨a, true⟩, ⟨b, true⟩, ⟨c, false⟩]]) =
      some (F ++ [[⟨a, true⟩, ⟨b, true⟩, ⟨c, false⟩]] ++
        [[⟨a, false⟩, ⟨b, false⟩, ⟨c, false⟩]]) := by
    refine apply_qratAdd_of_taut hc hmem3 fun D hD hzD => ?_
    simp only [List.mem_append, List.mem_singleton] at hD
    rcases hD with hD | rfl
    · exact absurd rfl (hfresh D hD _ hzD)
    · simp [qlitNeg, Ne.symm hac, Ne.symm hbc] at hzD
  have s3 : (QRATStep.qratAdd [⟨a, true⟩, ⟨b, false⟩, ⟨c, true⟩] ⟨c, true⟩ []).apply P
      (F ++ [[⟨a, true⟩, ⟨b, true⟩, ⟨c, false⟩]] ++ [[⟨a, false⟩, ⟨b, false⟩, ⟨c, false⟩]]) =
      some (F ++ [[⟨a, true⟩, ⟨b, true⟩, ⟨c, false⟩]] ++ [[⟨a, false⟩, ⟨b, false⟩, ⟨c, false⟩]] ++
        [[⟨a, true⟩, ⟨b, false⟩, ⟨c, true⟩]]) := by
    refine apply_qratAdd_of_taut hc hmem3 fun D hD hzD => ?_
    simp only [List.mem_append, List.mem_singleton] at hD
    rcases hD with (hD | rfl) | rfl
    · exact absurd rfl (hfresh D hD _ hzD)
    · exact ⟨⟨b, true⟩, List.mem_cons_of_mem _ List.mem_cons_self, hb, by simp [qlitNeg]⟩
    · exact ⟨⟨a, false⟩, List.mem_cons_self, ha, by simp [qlitNeg]⟩
  have s4 : (QRATStep.qratAdd [⟨a, false⟩, ⟨b, true⟩, ⟨c, true⟩] ⟨c, true⟩ []).apply P
      (F ++ [[⟨a, true⟩, ⟨b, true⟩, ⟨c, false⟩]] ++ [[⟨a, false⟩, ⟨b, false⟩, ⟨c, false⟩]] ++
        [[⟨a, true⟩, ⟨b, false⟩, ⟨c, true⟩]]) =
      some (F ++ [[⟨a, true⟩, ⟨b, true⟩, ⟨c, false⟩]] ++ [[⟨a, false⟩, ⟨b, false⟩, ⟨c, false⟩]] ++
        [[⟨a, true⟩, ⟨b, false⟩, ⟨c, true⟩]] ++ [[⟨a, false⟩, ⟨b, true⟩, ⟨c, true⟩]]) := by
    refine apply_qratAdd_of_taut hc hmem3 fun D hD hzD => ?_
    simp only [List.mem_append, List.mem_singleton] at hD
    rcases hD with ((hD | rfl) | rfl) | rfl
    · exact absurd rfl (hfresh D hD _ hzD)
    · exact ⟨⟨a, true⟩, List.mem_cons_self, ha, by simp [qlitNeg]⟩
    · exact ⟨⟨b, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, hb, by simp [qlitNeg]⟩
    · simp [qlitNeg, Ne.symm hac, Ne.symm hbc] at hzD
  rw [extXorSteps, runQRAT_cons_of_apply s1, runQRAT_cons_of_apply s2, runQRAT_cons_of_apply s3,
    runQRAT_singleton s4]
  simp only [extXorClauses, List.append_assoc, List.cons_append, List.nil_append]

/-! ## Section 2: Step-Preserving Simulation of `Q-Res` and `QU-Res` -/

/-- Literal on universal variable `u` removed when simulating `∀-red` on clause `c₀`. -/
def chooseRedLit (c₀ : QClause) (u : Nat) : QLit :=
  if (⟨u, true⟩ : QLit) ∈ c₀ then ⟨u, true⟩ else ⟨u, false⟩

/-- `chooseRedLit` is a literal on `u`. -/
theorem chooseRedLit_var (c₀ : QClause) (u : Nat) : (chooseRedLit c₀ u).var = u := by
  unfold chooseRedLit
  split <;> rfl

/-- In a non-tautological clause, the complement of `chooseRedLit` is absent. -/
theorem qlitNeg_chooseRedLit_not_mem {c₀ : QClause} {u : Nat} (hnt : isNonTaut c₀ = true) :
    qlitNeg (chooseRedLit c₀ u) ∉ c₀ := by
  unfold chooseRedLit
  split
  · rename_i h
    exact nonTaut_no_complementary hnt h
  · rename_i h
    exact h

/-- Translation of one `Q-Res`/`QU-Res` step (given the previously derived clauses) into `QRAT`
steps: axioms and resolvents become `ATA` steps; `∀-red` becomes `UR` plus an `ATA` step that
re-derives the exact clause listed in the resolution proof. -/
def simStep (prev : List QClause) : QBFResStep → List QRATStep
  | .axiomClause c => [.atAdd c [c]]
  | .univRed u idx c =>
      match prev[idx]? with
      | some c₀ => [.univRed c₀ (chooseRedLit c₀ u), .atAdd c [reduceLit c₀ (chooseRedLit c₀ u)]]
      | none => []
  | .resolve _ iL iR c =>
      match prev[iL]?, prev[iR]? with
      | some cL, some cR => [.atAdd c [cL, cR]]
      | _, _ => []

/-- Translation of a whole `Q-Res`/`QU-Res` step list. -/
def simSteps : List QClause → List QBFResStep → List QRATStep
  | _, [] => []
  | prev, s :: ss => simStep prev s ++ simSteps (prev ++ [s.clause]) ss

/-- Each step translates into at most two `QRAT` steps. -/
theorem simStep_length_le (prev : List QClause) (s : QBFResStep) : (simStep prev s).length ≤ 2 := by
  cases s with
  | axiomClause c => simp only [simStep, List.length_singleton]; omega
  | univRed u idx c =>
      simp only [simStep]
      split <;> simp only [List.length_cons, List.length_nil] <;> omega
  | resolve p iL iR c =>
      simp only [simStep]
      split <;> simp only [List.length_cons, List.length_nil] <;> omega

/-- The translation at most doubles the number of steps. -/
theorem simSteps_length_le : ∀ (ss : List QBFResStep) (prev : List QClause),
    (simSteps prev ss).length ≤ 2 * ss.length := by
  intro ss
  induction ss with
  | nil => intro _; simp only [simSteps, List.length_nil]; omega
  | cons s ss ih =>
      intro prev
      simp only [simSteps, List.length_append, List.length_cons]
      have h1 := simStep_length_le prev s
      have h2 := ih (prev ++ [s.clause])
      omega

/-- **One-step simulation invariant.** -/
theorem simStep_run {b : Bool} {Φ : PCNF} {prev F : List QClause} {s : QBFResStep}
    (hmat : ∀ c ∈ Φ.matrix, c ∈ F) (hprev : ∀ c ∈ prev, c ∈ F)
    (hnt : ∀ c ∈ prev, isNonTaut c = true) (hv : s.isValid b Φ prev = true) :
    ∃ F', runQRAT Φ.qprefix F (simStep prev s) = some F' ∧ (∀ c ∈ F, c ∈ F') ∧
      s.clause ∈ F' ∧ isNonTaut s.clause = true := by
  cases s with
  | axiomClause c =>
      simp only [QBFResStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      refine ⟨F ++ [c], runQRAT_singleton (apply_atAdd (atCheck_of_subsumed (hmat c hv.1)
        fun _ h => h)), fun _ h => List.mem_append_left _ h, ?_, hv.2⟩
      exact List.mem_append_right _ List.mem_cons_self
  | univRed u idx c =>
      simp only [QBFResStep.isValid] at hv
      rcases hg : prev[idx]? with _ | c₀
      · rw [hg] at hv; cases hv
      · rw [hg] at hv
        simp only [Bool.and_eq_true] at hv
        obtain ⟨⟨⟨⟨hu, hlev⟩, hsub⟩, _⟩, hntc⟩ := hv
        have hc₀ : c₀ ∈ prev := List.mem_of_getElem? hg
        have hc₀F := hprev c₀ hc₀
        have hneg := qlitNeg_chooseRedLit_not_mem (u := u) (hnt c₀ hc₀)
        have hred : univRedOk Φ.qprefix c₀ (chooseRedLit c₀ u) = true := by
          unfold univRedOk
          rw [chooseRedLit_var]
          exact hlev
        have happ1 : (QRATStep.univRed c₀ (chooseRedLit c₀ u)).apply Φ.qprefix F =
            some (F ++ [reduceLit c₀ (chooseRedLit c₀ u)]) := by
          simp only [QRATStep.apply, decide_eq_true hc₀F, chooseRedLit_var, hu, hred,
            decide_eq_false hneg, Bool.not_false, Bool.and_self, ↓reduceIte]
        have hsub' : ∀ k ∈ reduceLit c₀ (chooseRedLit c₀ u), k ∈ c := by
          intro k hk
          obtain ⟨hkc₀, hkl⟩ := mem_reduceLit.mp hk
          have h := List.all_eq_true.mp hsub k hkc₀
          rcases Bool.or_eq_true_iff.mp h with h | h
          · have hkv : k.var = (chooseRedLit c₀ u).var := by
              rw [chooseRedLit_var]; exact of_decide_eq_true h
            rcases eq_or_eq_qlitNeg_of_var_eq hkv with h' | h'
            · exact absurd h' hkl
            · exact absurd (h' ▸ hkc₀) hneg
          · exact of_decide_eq_true h
        refine ⟨F ++ [reduceLit c₀ (chooseRedLit c₀ u)] ++ [c], ?_, fun _ h =>
          List.mem_append_left _ (List.mem_append_left _ h),
          List.mem_append_right _ List.mem_cons_self, hntc⟩
        simp only [simStep, hg]
        rw [runQRAT_cons_of_apply happ1]
        exact runQRAT_singleton (apply_atAdd (atCheck_of_subsumed
          (List.mem_append_right _ List.mem_cons_self) hsub'))
  | resolve p iL iR c =>
      simp only [QBFResStep.isValid] at hv
      rcases hL : prev[iL]? with _ | cL
      · rw [hL] at hv; cases hv
      · rcases hR : prev[iR]? with _ | cR
        · rw [hL, hR] at hv; cases hv
        · rw [hL, hR] at hv
          simp only [Bool.and_eq_true] at hv
          obtain ⟨⟨⟨⟨⟨_, _⟩, hsL⟩, hsR⟩, _⟩, hntc⟩ := hv
          have hcL := hprev cL (List.mem_of_getElem? hL)
          have hcR := hprev cR (List.mem_of_getElem? hR)
          have hs₁ : ∀ k ∈ cL, k = ⟨p, true⟩ ∨ k ∈ c := fun k hk =>
            (Bool.or_eq_true_iff.mp (List.all_eq_true.mp hsL k hk)).imp of_decide_eq_true
              of_decide_eq_true
          have hs₂ : ∀ k ∈ cR, k = qlitNeg ⟨p, true⟩ ∨ k ∈ c := fun k hk =>
            (Bool.or_eq_true_iff.mp (List.all_eq_true.mp hsR k hk)).imp of_decide_eq_true
              of_decide_eq_true
          have hat : atCheck F c [cL, cR] = true := by
            unfold atCheck
            rw [rupCheck_chain2 hcL hcR hs₁ hs₂, Bool.or_true]
          refine ⟨F ++ [c], ?_, fun _ h => List.mem_append_left _ h,
            List.mem_append_right _ List.mem_cons_self, hntc⟩
          simp only [simStep, hL, hR]
          exact runQRAT_singleton (apply_atAdd hat)

/-- **Whole-proof simulation invariant.** -/
theorem simSteps_run {b : Bool} {Φ : PCNF} : ∀ (ss : List QBFResStep) (prev F : List QClause),
    (∀ c ∈ Φ.matrix, c ∈ F) → (∀ c ∈ prev, c ∈ F) → (∀ c ∈ prev, isNonTaut c = true) →
    qbfStepsValid b Φ prev ss = true →
    ∃ F', runQRAT Φ.qprefix F (simSteps prev ss) = some F' ∧ (∀ c ∈ F, c ∈ F') ∧
      ∀ c ∈ ss.map QBFResStep.clause, c ∈ F' := by
  intro ss
  induction ss with
  | nil =>
      intro prev F _ _ _ _
      exact ⟨F, rfl, fun _ h => h, fun _ h => by cases h⟩
  | cons s ss ih =>
      intro prev F hmat hprev hnt hv
      simp only [qbfStepsValid, Bool.and_eq_true] at hv
      obtain ⟨F₁, hrun₁, hsub₁, hcl₁, hnt₁⟩ := simStep_run hmat hprev hnt hv.1
      have hprev' : ∀ c ∈ prev ++ [s.clause], c ∈ F₁ := fun c hc =>
        (List.mem_append.mp hc).elim (fun h => hsub₁ c (hprev c h))
          (fun h => (List.mem_singleton.mp h) ▸ hcl₁)
      have hnt' : ∀ c ∈ prev ++ [s.clause], isNonTaut c = true := fun c hc =>
        (List.mem_append.mp hc).elim (hnt c) (fun h => (List.mem_singleton.mp h) ▸ hnt₁)
      obtain ⟨F', hrun', hsub', hcl'⟩ :=
        ih (prev ++ [s.clause]) F₁ (fun c h => hsub₁ c (hmat c h)) hprev' hnt' hv.2
      refine ⟨F', ?_, fun c h => hsub' c (hsub₁ c h), fun c hc => ?_⟩
      · simp only [simSteps, runQRAT_append, hrun₁, Option.bind_some, hrun']
      · rcases List.mem_cons.mp hc with h | h
        · exact h ▸ hsub' _ hcl₁
        · exact hcl' c h

/-- Build a `QRATProof` from a valid `Q-Res`/`QU-Res` step list ending in the empty clause. -/
def qratOfQBFRes {b : Bool} {Φ : PCNF} (steps : List QBFResStep)
    (hv : qbfStepsValid b Φ [] steps = true) (hne : steps ≠ [])
    (hlast : (steps.getLast hne).clause = []) : QRATProof Φ where
  steps := simSteps [] steps
  refutes := by
    obtain ⟨F', hrun, _, hcl⟩ := simSteps_run steps [] Φ.matrix (fun _ h => h)
      (fun _ h => by cases h) (fun _ h => by cases h) hv
    have hnil : [] ∈ F' := hcl [] (hlast ▸ List.mem_map_of_mem (List.getLast_mem hne))
    unfold qratRefutes
    rw [hrun]
    exact decide_eq_true hnil

/-- The translated proof has at most twice as many steps. -/
theorem qratOfQBFRes_size {b : Bool} {Φ : PCNF} (steps : List QBFResStep)
    (hv : qbfStepsValid b Φ [] steps = true) (hne : steps ≠ [])
    (hlast : (steps.getLast hne).clause = []) :
    (qratOfQBFRes steps hv hne hlast).size ≤ 2 * steps.length :=
  simSteps_length_le steps []

/-- **`QRAT` linearly simulates `Q-Res`.** -/
theorem qres_p_simulated_by_qrat {Φ : PCNF} (π : QResProof Φ) :
    ∃ π' : QRATProof Φ, π'.size ≤ 2 * π.size :=
  ⟨qratOfQBFRes π.steps π.valid π.nonempty π.last_nil, qratOfQBFRes_size _ _ _ _⟩

/-- **`QRAT` linearly simulates `QU-Res`.** -/
theorem qures_p_simulated_by_qrat {Φ : PCNF} (π : QUResProof Φ) :
    ∃ π' : QRATProof Φ, π'.size ≤ 2 * π.size :=
  ⟨qratOfQBFRes π.steps π.valid π.nonempty π.last_nil, qratOfQBFRes_size _ _ _ _⟩

/-! ## Section 3: Linear-Size Padded `QRAT` Refutations of `QParity_n`

The published `qparityPCNF n` has prefix `∃ x_0 … x_{n-1} ∀ z ∃ t_0 … t_{n-1}` (variables
`i`, `n`, and `n + 1 + i`) and matrix `t_0 ↔ x_0`, `t_{j+1} ↔ t_j ⊕ x_{j+1}`, `t_{n-1} ↔ ¬z`.
The refutation inserts fresh existential variables `e_j = 2n + 1 + j` between the `x`-block and
`z`, defines `e_0 ↔ x_0` and `e_{j+1} ↔ e_j ⊕ x_{j+1}` by `QRATA`, derives `t_j ↔ e_j` by `ATA`
chains, and finally derives `e_{n-1} ∨ z` and `¬e_{n-1} ∨ ¬z`, from which `UR` removes `z`. -/

/-- Base index of the fresh parity variables `e_j = 2n + 1 + j`. -/
def eBase (n : Nat) : Nat := 2 * n + 1

/-- Fresh parity variables `e_0, …, e_{n-1}`. -/
def qparityFresh (n : Nat) : List Nat := (List.range n).map (eBase n + ·)

/-- Suffix `∀ z ∃ t_0 … t_{n-1}` of the `QParity_n` prefix. -/
def qparityPost (n : Nat) : Prefix :=
  (Quant.univ, n) :: (List.range n).map fun i => (Quant.exist, n + 1 + i)

/-- Padded prefix `∃ x ∃ e ∀ z ∃ t` of the `QRAT` refutation of `QParity_n`. -/
def qparityPadPrefix (n : Nat) : Prefix :=
  padPrefix (embedExistentialPrefix n) (qparityPost n) (qparityFresh n)

/-- Membership in the variables of a block `(q, b), …, (q, b + m - 1)`. -/
theorem mem_prefixVars_mapRange {q : Quant} {b m v : Nat} :
    v ∈ prefixVars ((List.range m).map fun j => (q, b + j)) ↔ b ≤ v ∧ v < b + m := by
  simp only [prefixVars, List.map_map, List.mem_map, List.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · intro h; exact ⟨v - b, by omega, by omega⟩

/-- Quantifier of a block variable. -/
theorem quantOf_mapRange {q : Quant} {b : Nat} :
    ∀ {m i : Nat}, i < m → quantOf ((List.range m).map fun j => (q, b + j)) (b + i) = some q := by
  intro m
  induction m with
  | zero => intro i h; omega
  | succ m ih =>
      intro i hi
      rw [List.range_succ, List.map_append]
      by_cases him : i < m
      · rw [quantOf_append_left (mem_prefixVars_mapRange.mpr ⟨by omega, by omega⟩), ih him]
      · have him' : i = m := by omega
        subst him'
        rw [quantOf_append_right fun h => by have := mem_prefixVars_mapRange.mp h; omega]
        simp only [List.map_cons, List.map_nil, quantOf, ↓reduceIte]

/-- Level of a block variable. -/
theorem levelOf_mapRange {q : Quant} {b : Nat} :
    ∀ {m i : Nat}, i < m → levelOf ((List.range m).map fun j => (q, b + j)) (b + i) = i := by
  intro m
  induction m with
  | zero => intro i h; omega
  | succ m ih =>
      intro i hi
      rw [List.range_succ, List.map_append]
      by_cases him : i < m
      · rw [levelOf_append_left (mem_prefixVars_mapRange.mpr ⟨by omega, by omega⟩), ih him]
      · have him' : i = m := by omega
        subst him'
        rw [levelOf_append_right fun h => by have := mem_prefixVars_mapRange.mp h; omega]
        simp only [List.map_cons, List.map_nil, levelOf, ↓reduceIte, List.length_map,
          List.length_range, Nat.add_zero]

/-- Explicit block decomposition of the padded prefix. -/
theorem qparityPadPrefix_eq (n : Nat) : qparityPadPrefix n =
    (List.range n).map (fun j => (Quant.exist, 0 + j)) ++
      ((List.range n).map (fun j => (Quant.exist, eBase n + j)) ++
        ((Quant.univ, n) :: (List.range n).map fun j => (Quant.exist, n + 1 + j))) := by
  simp only [qparityPadPrefix, padPrefix, embedExistentialPrefix, qparityPost, qparityFresh,
    List.map_map, Nat.zero_add]
  rfl

/-- Input variable `x_i` sits at level `i`. -/
theorem qpad_level_x {n i : Nat} (hi : i < n) : levelOf (qparityPadPrefix n) i = i := by
  have h := levelOf_mapRange (q := Quant.exist) (b := 0) hi
  rw [Nat.zero_add] at h
  rw [qparityPadPrefix_eq, levelOf_append_left (mem_prefixVars_mapRange.mpr ⟨by omega, by omega⟩),
    h]

/-- Fresh variable `e_j` sits at level `n + j`. -/
theorem qpad_level_e {n j : Nat} (hj : j < n) :
    levelOf (qparityPadPrefix n) (eBase n + j) = n + j := by
  rw [qparityPadPrefix_eq, levelOf_append_right fun h => by
      have := mem_prefixVars_mapRange.mp h; simp only [eBase] at this; omega,
    levelOf_append_left (mem_prefixVars_mapRange.mpr ⟨by omega, by omega⟩), levelOf_mapRange hj,
    List.length_map, List.length_range]

/-- The universal variable `z = n` sits at level `2n`. -/
theorem qpad_level_z (n : Nat) : levelOf (qparityPadPrefix n) n = n + n := by
  rw [qparityPadPrefix_eq, levelOf_append_right fun h => by
      have := mem_prefixVars_mapRange.mp h; omega,
    levelOf_append_right fun h => by
      have := mem_prefixVars_mapRange.mp h; simp only [eBase] at this; omega]
  simp only [List.length_map, List.length_range, levelOf, ↓reduceIte, Nat.add_zero]

/-- Fresh variables are existential. -/
theorem qpad_quant_e {n j : Nat} (hj : j < n) :
    quantOf (qparityPadPrefix n) (eBase n + j) = some .exist := by
  rw [qparityPadPrefix_eq, quantOf_append_right fun h => by
      have := mem_prefixVars_mapRange.mp h; simp only [eBase] at this; omega,
    quantOf_append_left (mem_prefixVars_mapRange.mpr ⟨by omega, by omega⟩), quantOf_mapRange hj]

/-- `z = n` is universal. -/
theorem qpad_quant_z (n : Nat) : quantOf (qparityPadPrefix n) n = some .univ := by
  rw [qparityPadPrefix_eq, quantOf_append_right fun h => by
      have := mem_prefixVars_mapRange.mp h; omega,
    quantOf_append_right fun h => by
      have := mem_prefixVars_mapRange.mp h; simp only [eBase] at this; omega]
  simp only [quantOf, ↓reduceIte]

/-- Variables of the `QParity_n` prefix are at most `2n`. -/
theorem qparityPrefix_var_le {n v : Nat} (h : v ∈ prefixVars (qparityPrefix n)) : v ≤ 2 * n := by
  simp only [qparityPrefix, embedExistentialPrefix, prefixVars, List.map_append, List.map_cons,
    List.map_map, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    Function.comp_apply] at h
  rcases h with ⟨j, hj, rfl⟩ | rfl | ⟨j, hj, rfl⟩ <;> omega

/-- Matrix variables of `QParity_n` are at most `2n`. -/
theorem qparityMatrix_var_le {n : Nat} {c : QClause} (hc : c ∈ qparityMatrix n) {k : QLit}
    (hk : k ∈ c) : k.var ≤ 2 * n :=
  qparityPrefix_var_le ((qparityPCNF n).wf_matrix c hc k hk)

/-- Equality gate `t_0 ↔ x_0` belongs to the matrix. -/
theorem qparity_eqGate_mem {n : Nat} (hn : 1 ≤ n) :
    ∀ c ∈ eqGateClauses 0 (n + 1), c ∈ qparityMatrix n := by
  intro c hc
  have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
  simp only [qparityMatrix, hn0, Bool.false_eq_true, ↓reduceIte, xorChainClauses, List.mem_append]
  exact Or.inl (Or.inl hc)

/-- `XOR` gate `j` belongs to the matrix when `j + 1 < n`. -/
theorem qparity_xorGate_mem {n j : Nat} (hj : j + 1 < n) :
    ∀ c ∈ xorGateClauses (n + 1 + j) (j + 1) (n + 1 + j + 1), c ∈ qparityMatrix n := by
  intro c hc
  have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
  simp only [qparityMatrix, hn0, Bool.false_eq_true, ↓reduceIte, xorChainClauses, List.mem_append]
  exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega), hc⟩))

/-- The final gate `t_{n-1} ↔ ¬z` belongs to the matrix. -/
theorem qparity_neqGate_mem {n : Nat} (hn : 1 ≤ n) :
    ∀ c ∈ neqGateClauses n (n + 1 + (n - 1)), c ∈ qparityMatrix n := by
  intro c hc
  have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
  simp only [qparityMatrix, hn0, Bool.false_eq_true, ↓reduceIte, List.mem_append]
  exact Or.inr hc

/-! ### Phase 1: Defining the Fresh Parity Variables -/

/-- Definitional clauses of `e_0, …, e_{k+1}` (`e_0 ↔ x_0`, `e_{j+1} ↔ e_j ⊕ x_{j+1}`). -/
def eDefsUpTo (n : Nat) : Nat → List QClause
  | 0 => extEqClauses ⟨0, true⟩ (eBase n)
  | k + 1 => eDefsUpTo n k ++ extXorClauses (eBase n + k) (k + 1) (eBase n + k + 1)

/-- `QRATA` steps adding `eDefsUpTo n k`. -/
def eDefSteps (n : Nat) : Nat → List QRATStep
  | 0 => extEqSteps ⟨0, true⟩ (eBase n)
  | k + 1 => eDefSteps n k ++ extXorSteps (eBase n + k) (k + 1) (eBase n + k + 1)

/-- Number of definition steps. -/
theorem eDefSteps_length (n : Nat) : ∀ k, (eDefSteps n k).length = 2 + 4 * k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [eDefSteps, List.length_append, ih, extXorSteps, List.length_cons, List.length_nil]
      omega

/-- Variables of `eDefsUpTo n k` are at most `e_k`. -/
theorem eDefsUpTo_var_le (n : Nat) : ∀ k, ∀ D ∈ eDefsUpTo n k, ∀ l ∈ D, l.var ≤ eBase n + k := by
  intro k
  induction k with
  | zero =>
      intro D hD l hl
      simp only [eDefsUpTo, extEqClauses, List.mem_cons, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
        rcases hl with rfl | rfl <;> simp only [qlitNeg, eBase] <;> omega
  | succ k ih =>
      intro D hD l hl
      rcases List.mem_append.mp hD with hD | hD
      · have := ih D hD l hl; omega
      · simp only [extXorClauses, List.mem_cons, List.not_mem_nil, or_false] at hD
        rcases hD with rfl | rfl | rfl | rfl <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
          rcases hl with rfl | rfl | rfl <;> simp only [eBase] <;> omega

/-- Gate definitions are retained in later prefixes. -/
theorem eDefsUpTo_mono (n : Nat) {k k' : Nat} (hkk : k ≤ k') :
    ∀ D ∈ eDefsUpTo n k, D ∈ eDefsUpTo n k' := by
  induction k' with
  | zero =>
      have : k = 0 := by omega
      subst this; exact fun _ h => h
  | succ k' ih =>
      intro D hD
      by_cases h : k = k' + 1
      · subst h; exact hD
      · exact List.mem_append_left _ (ih (by omega) D hD)

/-- **Phase 1 run:** the definitions of `e_0, …, e_k` are added by `QRATA`. -/
theorem eDefSteps_run {n : Nat} (hn : 1 ≤ n) : ∀ k, k + 1 ≤ n →
    runQRAT (qparityPadPrefix n) (qparityMatrix n) (eDefSteps n k) =
      some (qparityMatrix n ++ eDefsUpTo n k) := by
  intro k
  induction k with
  | zero =>
      intro _
      have hq := qpad_quant_e (n := n) (j := 0) (by omega)
      have hl := qpad_level_e (n := n) (j := 0) (by omega)
      rw [Nat.add_zero] at hq hl
      refine qrat_extension_eq hq (fun D hD l hl' => ?_) ?_
      · have := qparityMatrix_var_le hD hl'; simp only [eBase]; omega
      · show levelOf _ 0 < _
        rw [qpad_level_x (by omega), hl]; omega
  | succ k ih =>
      intro hk
      simp only [eDefSteps, eDefsUpTo, runQRAT_append, ih (by omega), Option.bind_some]
      have hq := qpad_quant_e (n := n) (j := k + 1) (by omega)
      have hl := qpad_level_e (n := n) (j := k + 1) (by omega)
      rw [← Nat.add_assoc] at hq hl
      rw [← List.append_assoc]
      refine qrat_extension_xor hq (fun D hD l hl' => ?_) ?_ ?_
      · rcases List.mem_append.mp hD with hD | hD
        · have := qparityMatrix_var_le hD hl'; simp only [eBase]; omega
        · have := eDefsUpTo_var_le n k D hD l hl'; omega
      · rw [qpad_level_e (by omega), hl]; omega
      · rw [qpad_level_x (by omega), hl]; omega

/-! ### Phase 2: Equivalences `t_j ↔ e_j` by `ATA` Chains -/

/-- `t_j → e_j`. -/
def eq1C (n j : Nat) : QClause := [⟨n + 1 + j, false⟩, ⟨eBase n + j, true⟩]

/-- `e_j → t_j`. -/
def eq2C (n j : Nat) : QClause := [⟨n + 1 + j, true⟩, ⟨eBase n + j, false⟩]

/-- Auxiliary clause `¬t_{j+1} ∨ e_{j+1} ∨ x_{j+1}`. -/
def gA1 (n j : Nat) : QClause := [⟨n + 1 + j + 1, false⟩, ⟨eBase n + j + 1, true⟩, ⟨j + 1, true⟩]

/-- Auxiliary clause `¬t_{j+1} ∨ e_{j+1} ∨ ¬x_{j+1}`. -/
def gA2 (n j : Nat) : QClause := [⟨n + 1 + j + 1, false⟩, ⟨eBase n + j + 1, true⟩, ⟨j + 1, false⟩]

/-- Auxiliary clause `t_{j+1} ∨ ¬e_{j+1} ∨ x_{j+1}`. -/
def gB1 (n j : Nat) : QClause := [⟨n + 1 + j + 1, true⟩, ⟨eBase n + j + 1, false⟩, ⟨j + 1, true⟩]

/-- Auxiliary clause `t_{j+1} ∨ ¬e_{j+1} ∨ ¬x_{j+1}`. -/
def gB2 (n j : Nat) : QClause := [⟨n + 1 + j + 1, true⟩, ⟨eBase n + j + 1, false⟩, ⟨j + 1, false⟩]

/-- Clauses derived for gate `j`, ending with `eq1C n (j+1)` and `eq2C n (j+1)`. -/
def gateEqClauses (n j : Nat) : List QClause :=
  [gA1 n j, gA2 n j, eq1C n (j + 1), gB1 n j, gB2 n j, eq2C n (j + 1)]

/-- `ATA` steps for gate `j` with explicit three- and two-clause hints. -/
def gateEqSteps (n j : Nat) : List QRATStep :=
  [.atAdd (gA1 n j) [[⟨n + 1 + j, true⟩, ⟨j + 1, true⟩, ⟨n + 1 + j + 1, false⟩], eq1C n j,
      [⟨eBase n + j, false⟩, ⟨j + 1, true⟩, ⟨eBase n + j + 1, true⟩]],
    .atAdd (gA2 n j) [[⟨n + 1 + j, false⟩, ⟨j + 1, false⟩, ⟨n + 1 + j + 1, false⟩], eq2C n j,
      [⟨eBase n + j, true⟩, ⟨j + 1, false⟩, ⟨eBase n + j + 1, true⟩]],
    .atAdd (eq1C n (j + 1)) [gA1 n j, gA2 n j],
    .atAdd (gB1 n j) [[⟨n + 1 + j, false⟩, ⟨j + 1, true⟩, ⟨n + 1 + j + 1, true⟩], eq2C n j,
      [⟨eBase n + j, true⟩, ⟨j + 1, true⟩, ⟨eBase n + j + 1, false⟩]],
    .atAdd (gB2 n j) [[⟨n + 1 + j, true⟩, ⟨j + 1, false⟩, ⟨n + 1 + j + 1, true⟩], eq1C n j,
      [⟨eBase n + j, false⟩, ⟨j + 1, false⟩, ⟨eBase n + j + 1, false⟩]],
    .atAdd (eq2C n (j + 1)) [gB1 n j, gB2 n j]]

/-- `ATA` check via a three-hint chain, packaged for appended databases. -/
private theorem atCheck_chain3 {F : List QClause} {C D₁ D₂ D₃ : QClause} {m₁ m₂ : QLit}
    (h₁ : D₁ ∈ F) (h₂ : D₂ ∈ F) (h₃ : D₃ ∈ F) (hs₁ : ∀ k ∈ D₁, k = m₁ ∨ k ∈ C)
    (hs₂ : ∀ k ∈ D₂, k = qlitNeg m₁ ∨ k = m₂ ∨ k ∈ C)
    (hs₃ : ∀ k ∈ D₃, k = qlitNeg m₂ ∨ k ∈ C) : atCheck F C [D₁, D₂, D₃] = true := by
  unfold atCheck
  rw [rupCheck_chain3 h₁ h₂ h₃ hs₁ hs₂ hs₃, Bool.or_true]

/-- `ATA` check via a two-hint chain, packaged for appended databases. -/
private theorem atCheck_chain2 {F : List QClause} {C D₁ D₂ : QClause} {m : QLit}
    (h₁ : D₁ ∈ F) (h₂ : D₂ ∈ F) (hs₁ : ∀ k ∈ D₁, k = m ∨ k ∈ C)
    (hs₂ : ∀ k ∈ D₂, k = qlitNeg m ∨ k ∈ C) : atCheck F C [D₁, D₂] = true := by
  unfold atCheck
  rw [rupCheck_chain2 h₁ h₂ hs₁ hs₂, Bool.or_true]

/-- **Gate run:** given the matrix gate, the definition gate, and `t_j ↔ e_j` in the database,
the six `ATA` steps derive `t_{j+1} ↔ e_{j+1}`. -/
theorem gateEqSteps_run {P : Prefix} {n j : Nat} {G : List QClause}
    (hM : ∀ c ∈ xorGateClauses (n + 1 + j) (j + 1) (n + 1 + j + 1), c ∈ G)
    (hD : ∀ c ∈ extXorClauses (eBase n + j) (j + 1) (eBase n + j + 1), c ∈ G)
    (h1 : eq1C n j ∈ G) (h2 : eq2C n j ∈ G) :
    runQRAT P G (gateEqSteps n j) = some (G ++ gateEqClauses n j) := by
  have hM1 := hM [⟨n + 1 + j, true⟩, ⟨j + 1, true⟩, ⟨n + 1 + j + 1, false⟩]
    (by simp [xorGateClauses])
  have hM2 := hM [⟨n + 1 + j, true⟩, ⟨j + 1, false⟩, ⟨n + 1 + j + 1, true⟩]
    (by simp [xorGateClauses])
  have hM3 := hM [⟨n + 1 + j, false⟩, ⟨j + 1, true⟩, ⟨n + 1 + j + 1, true⟩]
    (by simp [xorGateClauses])
  have hM4 := hM [⟨n + 1 + j, false⟩, ⟨j + 1, false⟩, ⟨n + 1 + j + 1, false⟩]
    (by simp [xorGateClauses])
  have hD1 := hD [⟨eBase n + j, true⟩, ⟨j + 1, true⟩, ⟨eBase n + j + 1, false⟩]
    (by simp [extXorClauses])
  have hD2 := hD [⟨eBase n + j, false⟩, ⟨j + 1, false⟩, ⟨eBase n + j + 1, false⟩]
    (by simp [extXorClauses])
  have hD3 := hD [⟨eBase n + j, true⟩, ⟨j + 1, false⟩, ⟨eBase n + j + 1, true⟩]
    (by simp [extXorClauses])
  have hD4 := hD [⟨eBase n + j, false⟩, ⟨j + 1, true⟩, ⟨eBase n + j + 1, true⟩]
    (by simp [extXorClauses])
  have s1 := apply_atAdd (P := P) (atCheck_chain3 (F := G) (C := gA1 n j) (m₁ := ⟨n + 1 + j, true⟩)
    (m₂ := ⟨eBase n + j, true⟩) hM1 h1 hD4 (by simp [gA1]) (by simp [eq1C, qlitNeg])
    (by simp [gA1, qlitNeg]))
  have s2 := apply_atAdd (P := P) (atCheck_chain3 (F := G ++ [gA1 n j]) (C := gA2 n j) (m₁ := ⟨n + 1 + j, false⟩)
    (m₂ := ⟨eBase n + j, false⟩) (List.mem_append_left _ hM4) (List.mem_append_left _ h2)
    (List.mem_append_left _ hD3) (by simp [gA2]) (by simp [eq2C, qlitNeg])
    (by simp [gA2, qlitNeg]))
  have s3 := apply_atAdd (P := P) (atCheck_chain2 (F := G ++ [gA1 n j] ++ [gA2 n j])
    (C := eq1C n (j + 1)) (m := ⟨j + 1, true⟩)
    (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
    (List.mem_append_right _ List.mem_cons_self) (by simp [gA1, eq1C, Nat.add_assoc])
    (by simp [gA2, eq1C, qlitNeg, Nat.add_assoc]))
  have s4 := apply_atAdd (P := P) (atCheck_chain3
    (F := G ++ [gA1 n j] ++ [gA2 n j] ++ [eq1C n (j + 1)]) (C := gB1 n j) (m₁ := ⟨n + 1 + j, false⟩)
    (m₂ := ⟨eBase n + j, false⟩) 
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hM3)))
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h2)))
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hD1)))
    (by simp [gB1]) (by simp [eq2C, qlitNeg]) (by simp [gB1, qlitNeg]))
  have s5 := apply_atAdd (P := P) (atCheck_chain3
    (F := G ++ [gA1 n j] ++ [gA2 n j] ++ [eq1C n (j + 1)] ++ [gB1 n j]) (C := gB2 n j) (m₁ := ⟨n + 1 + j, true⟩)
    (m₂ := ⟨eBase n + j, true⟩) 
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hM2))))
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ h1))))
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hD2))))
    (by simp [gB2]) (by simp [eq1C, qlitNeg]) (by simp [gB2, qlitNeg]))
  have s6 := apply_atAdd (P := P) (atCheck_chain2
    (F := G ++ [gA1 n j] ++ [gA2 n j] ++ [eq1C n (j + 1)] ++ [gB1 n j] ++ [gB2 n j])
    (C := eq2C n (j + 1)) (m := ⟨j + 1, true⟩)
    (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
    (List.mem_append_right _ List.mem_cons_self) (by simp [gB1, eq2C, Nat.add_assoc])
    (by simp [gB2, eq2C, qlitNeg, Nat.add_assoc]))
  rw [gateEqSteps, runQRAT_cons_of_apply s1, runQRAT_cons_of_apply s2, runQRAT_cons_of_apply s3,
    runQRAT_cons_of_apply s4, runQRAT_cons_of_apply s5, runQRAT_singleton s6]
  simp only [gateEqClauses, List.append_assoc, List.cons_append, List.nil_append]

/-- Base `ATA` steps deriving `t_0 ↔ e_0`. -/
def baseEqSteps (n : Nat) : List QRATStep :=
  [.atAdd (eq1C n 0) [[⟨0, true⟩, ⟨n + 1, false⟩], [⟨0, false⟩, ⟨eBase n, true⟩]],
    .atAdd (eq2C n 0) [[⟨0, false⟩, ⟨n + 1, true⟩], [⟨0, true⟩, ⟨eBase n, false⟩]]]

/-- Base clauses `t_0 → e_0` and `e_0 → t_0`. -/
def baseEqClauses (n : Nat) : List QClause := [eq1C n 0, eq2C n 0]

/-- **Base `t_0 ↔ e_0` run.** -/
theorem baseEqSteps_run {P : Prefix} {n : Nat} {G : List QClause}
    (hM : ∀ c ∈ eqGateClauses 0 (n + 1), c ∈ G)
    (hD : ∀ c ∈ extEqClauses ⟨0, true⟩ (eBase n), c ∈ G) :
    runQRAT P G (baseEqSteps n) = some (G ++ baseEqClauses n) := by
  have hM1 := hM [⟨0, false⟩, ⟨n + 1, true⟩] (by simp [eqGateClauses])
  have hM2 := hM [⟨0, true⟩, ⟨n + 1, false⟩] (by simp [eqGateClauses])
  have hD1 := hD [⟨0, true⟩, ⟨eBase n, false⟩] (by simp [extEqClauses])
  have hD2 := hD [⟨0, false⟩, ⟨eBase n, true⟩] (by simp [extEqClauses, qlitNeg])
  have s1 := apply_atAdd (P := P) (atCheck_chain2 (F := G) (C := eq1C n 0) (m := ⟨0, true⟩)
    hM2 hD2 (by simp [eq1C]) (by simp [eq1C, qlitNeg]))
  have s2 := apply_atAdd (P := P) (atCheck_chain2 (F := G ++ [eq1C n 0]) (C := eq2C n 0)
    (m := ⟨0, false⟩) (List.mem_append_left _ hM1) (List.mem_append_left _ hD1)
    (by simp [eq2C]) (by simp [eq2C, qlitNeg]))
  rw [baseEqSteps, runQRAT_cons_of_apply s1, runQRAT_singleton s2]
  simp only [baseEqClauses, List.append_assoc, List.cons_append, List.nil_append]

/-- Inductive `ATA` steps deriving `t_k ↔ e_k` for `k = 0, …, m`. -/
def eqChainSteps (n : Nat) : Nat → List QRATStep
  | 0 => baseEqSteps n
  | k + 1 => eqChainSteps n k ++ gateEqSteps n k

/-- Number of equivalence-chain steps. -/
theorem eqChainSteps_length (n : Nat) : ∀ m, (eqChainSteps n m).length = 2 + 6 * m := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [eqChainSteps, List.length_append, ih, gateEqSteps, List.length_cons,
        List.length_nil]
      omega

/-- **Equivalence-chain invariant:** running `eqChainSteps n m` from `M ++ eDefsUpTo n (n - 1)`
succeeds and preserves membership while adding `eq1C n m` and `eq2C n m`. -/
theorem eqChainSteps_run {n : Nat} (hn : 1 ≤ n) : ∀ m, m + 1 ≤ n →
    ∃ G', runQRAT (qparityPadPrefix n) (qparityMatrix n ++ eDefsUpTo n (n - 1))
        (eqChainSteps n m) = some G' ∧
      (∀ c ∈ qparityMatrix n, c ∈ G') ∧
      (∀ c ∈ eDefsUpTo n (n - 1), c ∈ G') ∧
      eq1C n m ∈ G' ∧ eq2C n m ∈ G' := by
  intro m
  induction m with
  | zero =>
      intro _
      have hM : ∀ c ∈ eqGateClauses 0 (n + 1), c ∈ qparityMatrix n ++ eDefsUpTo n (n - 1) :=
        fun c hc => List.mem_append_left _ (qparity_eqGate_mem hn c hc)
      have hD : ∀ c ∈ extEqClauses ⟨0, true⟩ (eBase n),
          c ∈ qparityMatrix n ++ eDefsUpTo n (n - 1) :=
        fun c hc => List.mem_append_right _ (eDefsUpTo_mono n (Nat.zero_le _) c hc)
      refine ⟨_ ++ baseEqClauses n, baseEqSteps_run hM hD,
        fun c hc => List.mem_append_left _ (List.mem_append_left _ hc),
        fun c hc => List.mem_append_left _ (List.mem_append_right _ hc),
        List.mem_append_right _ (by simp [baseEqClauses]),
        List.mem_append_right _ (by simp [baseEqClauses])⟩
  | succ m ih =>
      intro hm
      obtain ⟨G₁, hrun₁, hmat₁, hdef₁, heq1, heq2⟩ := ih (by omega)
      have hM : ∀ c ∈ xorGateClauses (n + 1 + m) (m + 1) (n + 1 + m + 1), c ∈ G₁ :=
        fun c hc => hmat₁ c (qparity_xorGate_mem (by omega) c hc)
      have hD : ∀ c ∈ extXorClauses (eBase n + m) (m + 1) (eBase n + m + 1), c ∈ G₁ := by
        intro c hc
        refine hdef₁ c (eDefsUpTo_mono n (k := m + 1) (k' := n - 1) (by omega) c ?_)
        simp only [eDefsUpTo, List.mem_append]
        exact Or.inr hc
      have hrun₂ := gateEqSteps_run (P := qparityPadPrefix n) hM hD heq1 heq2
      refine ⟨G₁ ++ gateEqClauses n m, ?_,
        fun c hc => List.mem_append_left _ (hmat₁ c hc),
        fun c hc => List.mem_append_left _ (hdef₁ c hc),
        List.mem_append_right _ (by simp [gateEqClauses]),
        List.mem_append_right _ (by simp [gateEqClauses])⟩
      simp only [eqChainSteps, runQRAT_append, hrun₁, Option.bind_some, hrun₂]

/-! ### Phase 3: Eliminating `z` by `UR` and Deriving `⊥` -/

/-- Final `5` steps for `QParity_n`: derive `z ∨ e_{n-1}` and `¬z ∨ ¬e_{n-1}` by `ATA`, drop `z`
by `UR` on both, and derive `[]`. -/
def qparityFinishSteps (n : Nat) : List QRATStep :=
  let eLast := eBase n + (n - 1)
  let tLast := n + 1 + (n - 1)
  [.atAdd [⟨n, true⟩, ⟨eLast, true⟩] [[⟨n, true⟩, ⟨tLast, true⟩], eq1C n (n - 1)],
    .atAdd [⟨n, false⟩, ⟨eLast, false⟩] [[⟨n, false⟩, ⟨tLast, false⟩], eq2C n (n - 1)],
    .univRed [⟨n, true⟩, ⟨eLast, true⟩] ⟨n, true⟩,
    .univRed [⟨n, false⟩, ⟨eLast, false⟩] ⟨n, false⟩,
    .atAdd [] [[⟨eLast, true⟩], [⟨eLast, false⟩]]]

/-- Final `5` steps derive `[]` once the matrix and `t_{n-1} ↔ e_{n-1}` are present. -/
theorem qparityFinishSteps_run {n : Nat} (hn : 1 ≤ n) {G : List QClause}
    (hmat : ∀ c ∈ qparityMatrix n, c ∈ G)
    (heq1 : eq1C n (n - 1) ∈ G) (heq2 : eq2C n (n - 1) ∈ G) :
    ∃ G', runQRAT (qparityPadPrefix n) G (qparityFinishSteps n) = some G' ∧ [] ∈ G' := by
  let eLast := eBase n + (n - 1)
  let tLast := n + 1 + (n - 1)
  let cP : QClause := [⟨n, true⟩, ⟨eLast, true⟩]
  let cN : QClause := [⟨n, false⟩, ⟨eLast, false⟩]
  have hneq1 : [⟨n, true⟩, ⟨tLast, true⟩] ∈ G :=
    hmat _ (qparity_neqGate_mem hn _ (by simp [neqGateClauses, tLast]))
  have hneq2 : [⟨n, false⟩, ⟨tLast, false⟩] ∈ G :=
    hmat _ (qparity_neqGate_mem hn _ (by simp [neqGateClauses, tLast]))
  have s1 := apply_atAdd (P := qparityPadPrefix n)
    (atCheck_chain2 (F := G) (C := cP) (m := ⟨tLast, true⟩) hneq1 heq1
      (by simp [cP, tLast]) (by simp [eq1C, cP, qlitNeg, eLast, tLast]))
  have s2 := apply_atAdd (P := qparityPadPrefix n)
    (atCheck_chain2 (F := G ++ [cP]) (C := cN) (m := ⟨tLast, false⟩)
      (List.mem_append_left _ hneq2) (List.mem_append_left _ heq2)
      (by simp [cN, tLast]) (by simp [eq2C, cN, qlitNeg, eLast, tLast]))
  have hne : n ≠ eLast := by simp only [eLast, eBase]; omega
  have hene : eLast ≠ n := Ne.symm hne
  have hqe : quantOf (qparityPadPrefix n) eLast = some .exist := qpad_quant_e (by omega)
  have hlev : levelOf (qparityPadPrefix n) eLast < levelOf (qparityPadPrefix n) n := by
    rw [qpad_level_e (by omega), qpad_level_z]; omega
  have hu1 : univRedOk (qparityPadPrefix n) cP ⟨n, true⟩ = true := by
    unfold univRedOk
    simp only [cP, List.all_cons, List.all_nil, Bool.and_true, qpad_quant_z, hqe]
    rw [show (some Quant.univ == some Quant.exist) = false from rfl, Bool.not_false, Bool.true_or,
      Bool.true_and, show (some Quant.exist == some Quant.exist) = true from rfl, Bool.not_true,
      Bool.false_or, decide_eq_true hlev]
  have hu2 : univRedOk (qparityPadPrefix n) cN ⟨n, false⟩ = true := by
    unfold univRedOk
    simp only [cN, List.all_cons, List.all_nil, Bool.and_true, qpad_quant_z, hqe]
    rw [show (some Quant.univ == some Quant.exist) = false from rfl, Bool.not_false, Bool.true_or,
      Bool.true_and, show (some Quant.exist == some Quant.exist) = true from rfl, Bool.not_true,
      Bool.false_or, decide_eq_true hlev]
  have hnegP : qlitNeg ⟨n, true⟩ ∉ cP := by simp [cP, qlitNeg, hne]
  have hnegN : qlitNeg ⟨n, false⟩ ∉ cN := by simp [cN, qlitNeg, hne]
  have hredP : reduceLit cP ⟨n, true⟩ = [⟨eLast, true⟩] := by
    simp [cP, reduceLit, hene]
  have hredN : reduceLit cN ⟨n, false⟩ = [⟨eLast, false⟩] := by
    simp [cN, reduceLit, hene]
  have s3 : (QRATStep.univRed cP ⟨n, true⟩).apply (qparityPadPrefix n) (G ++ [cP] ++ [cN]) =
      some (G ++ [cP] ++ [cN] ++ [[⟨eLast, true⟩]]) := by
    simp only [QRATStep.apply, decide_eq_true (List.mem_append_left _ (List.mem_append_right _
        List.mem_cons_self)), qpad_quant_z, beq_self_eq_true, decide_eq_false hnegP,
      Bool.not_false, hu1, Bool.and_self, ↓reduceIte, hredP]
  have s4 : (QRATStep.univRed cN ⟨n, false⟩).apply (qparityPadPrefix n)
      (G ++ [cP] ++ [cN] ++ [[⟨eLast, true⟩]]) =
      some (G ++ [cP] ++ [cN] ++ [[⟨eLast, true⟩]] ++ [[⟨eLast, false⟩]]) := by
    simp only [QRATStep.apply, decide_eq_true (List.mem_append_left _ (List.mem_append_right _
        List.mem_cons_self)), qpad_quant_z, beq_self_eq_true,
      decide_eq_false hnegN, Bool.not_false, hu2, Bool.and_self, ↓reduceIte, hredN]
  have s5 := apply_atAdd (P := qparityPadPrefix n) (atCheck_chain2
    (F := G ++ [cP] ++ [cN] ++ [[⟨eLast, true⟩]] ++ [[⟨eLast, false⟩]])
    (C := []) (m := ⟨eLast, true⟩)
    (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
    (List.mem_append_right _ List.mem_cons_self)
    (by simp) (by simp [qlitNeg]))
  refine ⟨G ++ [cP] ++ [cN] ++ [[⟨eLast, true⟩]] ++ [[⟨eLast, false⟩]] ++ [[]], ?_,
    List.mem_append_right _ List.mem_cons_self⟩
  dsimp only [qparityFinishSteps]
  rw [runQRAT_cons_of_apply s1, runQRAT_cons_of_apply s2, runQRAT_cons_of_apply s3,
    runQRAT_cons_of_apply s4, runQRAT_singleton s5]

/-- Explicit linear-size padded `QRAT` refutation of `qparityPCNF n` (`n ≥ 1`). -/
def qratQParityProof {n : Nat} (hn : 1 ≤ n) : PaddedQRATProof (qparityPCNF n) where
  pre := embedExistentialPrefix n
  post := qparityPost n
  fresh := qparityFresh n
  split := rfl
  fresh_nodup := QuantifiedRATProofSystemCore.nodup_map_of_inj List.nodup_range fun a b h => by omega
  fresh_new := by
    intro z hz hm
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
    have := qparityPrefix_var_le hm
    simp only [eBase] at this
    omega
  steps := eDefSteps n (n - 1) ++ eqChainSteps n (n - 1) ++ qparityFinishSteps n
  refutes := by
    change qratRefutes (qparityPadPrefix n) (qparityMatrix n) _ = true
    have h1 := eDefSteps_run hn (n - 1) (by omega)
    obtain ⟨G₂, h2, hmat, _, heq1, heq2⟩ := eqChainSteps_run hn (n - 1) (by omega)
    obtain ⟨G₃, h3, hnil⟩ := qparityFinishSteps_run hn hmat heq1 heq2
    unfold qratRefutes
    rw [runQRAT_append, runQRAT_append, h1, Option.bind_some, h2, Option.bind_some, h3]
    exact decide_eq_true hnil

/-- **`QRAT` refutes `QParity_n` in linear size (`≤ 10 * n` steps).** -/
theorem qrat_qparity_linear_refutation {n : Nat} (hn : 1 ≤ n) :
    ∃ π : PaddedQRATProof (qparityPCNF n), π.size ≤ 10 * n := by
  refine ⟨qratQParityProof hn, ?_⟩
  show (eDefSteps n (n - 1) ++ eqChainSteps n (n - 1) ++ qparityFinishSteps n).length ≤ 10 * n
  rw [List.length_append, List.length_append, eDefSteps_length, eqChainSteps_length]
  have hfin : (qparityFinishSteps n).length = 5 := rfl
  rw [hfin]
  omega

/-! ## Section 4: Linear-Size `QRAT` Refutations of `Equality_n` and `KBKF` -/

/-- Step sequence refuting `equalityQBF n`: two `QRATU` steps per `i < n` drop `u_i` from the
clauses `x_i ∨ u_i ∨ ¬t_i` and `¬x_i ∨ ¬u_i ∨ ¬t_i`, one `ATA` step per `i` derives `[¬t_i]`, and a
final `ATA` step resolves them against `t_0 ∨ … ∨ t_{n-1}`. -/
def eqQRATPairSteps (n i : Nat) : List QRATStep :=
  [.qratUniv [⟨i, true⟩, ⟨n + i, true⟩, ⟨2 * n + i, false⟩] ⟨n + i, true⟩ [],
    .qratUniv [⟨i, false⟩, ⟨n + i, false⟩, ⟨2 * n + i, false⟩] ⟨n + i, false⟩ [],
    .atAdd [⟨2 * n + i, false⟩] [[⟨i, true⟩, ⟨2 * n + i, false⟩],
      [⟨i, false⟩, ⟨2 * n + i, false⟩]]]

/-- Clauses added for index `i` of `equalityQBF n`. -/
def eqQRATPairClauses (n i : Nat) : List QClause :=
  [[⟨i, true⟩, ⟨2 * n + i, false⟩], [⟨i, false⟩, ⟨2 * n + i, false⟩], [⟨2 * n + i, false⟩]]

/-- Prefix of `equalityQBF n` steps for `0 ≤ i < m`. -/
def eqQRATPrefixSteps (n : Nat) : Nat → List QRATStep
  | 0 => []
  | m + 1 => eqQRATPrefixSteps n m ++ eqQRATPairSteps n m

/-- Clauses added by `eqQRATPrefixSteps n m`. -/
def eqQRATPrefixClauses (n : Nat) : Nat → List QClause
  | 0 => []
  | m + 1 => eqQRATPrefixClauses n m ++ eqQRATPairClauses n m

/-- Length of `eqQRATPrefixSteps n m`. -/
theorem eqQRATPrefixSteps_length (n : Nat) : ∀ m, (eqQRATPrefixSteps n m).length = 3 * m := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [eqQRATPrefixSteps, List.length_append, ih, eqQRATPairSteps, List.length_cons,
        List.length_nil]
      omega

/-- Every clause in `eqQRATPrefixClauses n m` (`m ≤ n`) only mentions variables `< n` or `≥ 2 * n`. -/
theorem eqQRATPrefixClauses_var_not_mid (n : Nat) : ∀ {m : Nat}, m ≤ n →
    ∀ D ∈ eqQRATPrefixClauses n m, ∀ k ∈ D, k.var < n ∨ 2 * n ≤ k.var := by
  intro m
  induction m with
  | zero => intro _ D hD; cases hD
  | succ m ih =>
      intro hm D hD k hk
      rcases List.mem_append.mp hD with hD | hD
      · exact ih (by omega) D hD k hk
      · simp only [eqQRATPairClauses, List.mem_cons, List.not_mem_nil, or_false] at hD
        rcases hD with rfl | rfl | rfl <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        · rcases hk with rfl | rfl <;> dsimp only <;> omega
        · rcases hk with rfl | rfl <;> dsimp only <;> omega
        · rw [hk]; dsimp only; omega

/-- Unit clauses `[¬t_0], …, [¬t_{m-1}]` appear in `eqQRATPrefixClauses n m`. -/
theorem unit_neg_mem_eqQRATPrefixClauses (n : Nat) : ∀ {m i : Nat}, i < m →
    [⟨2 * n + i, false⟩] ∈ eqQRATPrefixClauses n m := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
      intro i hi
      by_cases him : i < m
      · exact List.mem_append_left _ (ih him)
      · have : i = m := by omega
        subst this
        exact List.mem_append_right _ (by simp [eqQRATPairClauses])

/-- Quantifier of variable `n + i` (`i < n`) in `equalityQBF n`. -/
private theorem eq_quant_u {n i : Nat} (hi : i < n) :
    quantOf (equalityQBF n).qprefix (n + i) = some .univ := by
  have hnin1 : n + i ∉ prefixVars ((List.range n).map (Quant.exist, ·)) := by
    intro h
    simp only [prefixVars, List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at h
    obtain ⟨j, hj, hje⟩ := h; omega
  change quantOf (((List.range n).map (Quant.exist, ·) ++
      (List.range n).map (fun j => (Quant.univ, n + j))) ++
    (List.range n).map (fun j => (Quant.exist, 2 * n + j))) (n + i) = some .univ
  rw [quantOf_append_left, quantOf_append_right hnin1]
  · exact quantOf_mapRange hi
  · rw [prefixVars, List.map_append]
    exact List.mem_append_right _ (mem_prefixVars_mapRange.mpr ⟨by omega, by omega⟩)

/-- Level of variable `v < 3n` in `equalityQBF n`. -/
private theorem eq_level {n v : Nat} (hv : v < 3 * n) :
    levelOf (equalityQBF n).qprefix v = v := by
  let P1 : Prefix := (List.range n).map (Quant.exist, ·)
  let P2 : Prefix := (List.range n).map (fun j => (Quant.univ, n + j))
  let P3 : Prefix := (List.range n).map (fun j => (Quant.exist, 2 * n + j))
  have hP : (equalityQBF n).qprefix = (P1 ++ P2) ++ P3 := rfl
  have hnin1 : ¬ v < n → v ∉ prefixVars P1 := by
    intro h1 h
    simp only [P1, prefixVars, List.map_map, List.mem_map, List.mem_range,
      Function.comp_apply] at h
    obtain ⟨j, hj, rfl⟩ := h; exact h1 hj
  rw [hP]
  by_cases h1 : v < n
  · have hP1 : P1 = (List.range n).map (fun j => (Quant.exist, 0 + j)) := by simp [P1]
    have hmem1 : v ∈ prefixVars P1 := by
      rw [hP1]
      exact (mem_prefixVars_mapRange (q := Quant.exist) (b := 0) (m := n)).mpr ⟨Nat.zero_le _, by omega⟩
    have hmem12 : v ∈ prefixVars (P1 ++ P2) := by
      rw [prefixVars, List.map_append]
      exact List.mem_append_left _ hmem1
    rw [levelOf_append_left hmem12, levelOf_append_left hmem1, hP1]
    have hm := levelOf_mapRange (q := Quant.exist) (b := 0) (m := n) (i := v) h1
    simpa only [Nat.zero_add] using hm
  · by_cases h2 : v < 2 * n
    · have hmem2 : v ∈ prefixVars P2 :=
        (mem_prefixVars_mapRange (q := Quant.univ) (b := n) (m := n)).mpr ⟨by omega, by omega⟩
      have hmem12 : v ∈ prefixVars (P1 ++ P2) := by
        rw [prefixVars, List.map_append]
        exact List.mem_append_right _ hmem2
      rw [levelOf_append_left hmem12, levelOf_append_right (hnin1 h1)]
      have hm := levelOf_mapRange (q := Quant.univ) (b := n) (m := n) (i := v - n) (by omega)
      rw [show n + (v - n) = v from by omega] at hm
      rw [hm, List.length_map, List.length_range]; omega
    · have hnin12 : v ∉ prefixVars (P1 ++ P2) := by
        intro h
        rw [prefixVars, List.map_append, List.mem_append] at h
        rcases h with h | h
        · exact hnin1 h1 h
        · have := (mem_prefixVars_mapRange (q := Quant.univ) (b := n) (m := n)).mp h; omega
      rw [levelOf_append_right hnin12]
      have hm := levelOf_mapRange (q := Quant.exist) (b := 2 * n) (m := n) (i := v - 2 * n) (by omega)
      rw [show 2 * n + (v - 2 * n) = v from by omega] at hm
      rw [hm, List.length_append, List.length_map, List.length_map, List.length_range]; omega

/-- Removing the middle literal of a 3-literal clause when the two endpoints differ from it. -/
private theorem reduceLit_triple_mid {a b c l : QLit} (ha : a ≠ l) (hb : b = l) (hc : c ≠ l) :
    reduceLit [a, b, c] l = [a, c] := by
  subst hb
  simp [reduceLit, ha, hc]

/-- **One-pair run for `equalityQBF n`.** -/
theorem eqQRATPairSteps_run {n m i : Nat} (hi : i < n) (him : m ≤ i) :
    runQRAT (equalityQBF n).qprefix (eqMatrix n ++ eqQRATPrefixClauses n m) (eqQRATPairSteps n i) =
      some (eqMatrix n ++ eqQRATPrefixClauses n m ++ eqQRATPairClauses n i) := by
  let P := (equalityQBF n).qprefix
  let F := eqMatrix n ++ eqQRATPrefixClauses n m
  let c₁ : QClause := [⟨i, true⟩, ⟨n + i, true⟩, ⟨2 * n + i, false⟩]
  let c₂ : QClause := [⟨i, false⟩, ⟨n + i, false⟩, ⟨2 * n + i, false⟩]
  let c₁' : QClause := [⟨i, true⟩, ⟨2 * n + i, false⟩]
  let c₂' : QClause := [⟨i, false⟩, ⟨2 * n + i, false⟩]
  have hc₁M : c₁ ∈ eqMatrix n :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩)
  have hc₂M : c₂ ∈ eqMatrix n :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hqu : quantOf P (n + i) = some .univ := eq_quant_u hi
  have hli : levelOf P i < levelOf P (n + i) := by
    rw [eq_level (by omega), eq_level (by omega)]; omega
  have hred1 : reduceLit c₁ ⟨n + i, true⟩ = c₁' :=
    reduceLit_triple_mid
      (fun h => by have hv := congrArg QLit.var h; dsimp only at hv; omega)
      rfl
      (fun h => by have hs := congrArg QLit.sign h; cases hs)
  have hred2 : reduceLit c₂ ⟨n + i, false⟩ = c₂' :=
    reduceLit_triple_mid
      (fun h => by have hv := congrArg QLit.var h; dsimp only at hv; omega)
      rfl
      (fun h => by have hv := congrArg QLit.var h; dsimp only at hv; omega)
  have hneg1 : qlitNeg ⟨n + i, true⟩ ∉ c₁ := by
    intro h
    simp only [c₁, qlitNeg, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    · have hs := congrArg QLit.sign h; cases hs
    · have hs := congrArg QLit.sign h; cases hs
    · have hv := congrArg QLit.var h; dsimp only at hv; omega
  have hneg2 : qlitNeg ⟨n + i, false⟩ ∉ c₂ := by
    intro h
    simp only [c₂, qlitNeg, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    · have hs := congrArg QLit.sign h; cases hs
    · have hs := congrArg QLit.sign h; cases hs
    · have hs := congrArg QLit.sign h; cases hs
  have hq1 : hasQRAT P F c₁' ⟨n + i, true⟩ [] = true := by
    refine List.all_eq_true.mpr fun D hD => ?_
    by_cases hmem : qlitNeg ⟨n + i, true⟩ ∈ D
    · rcases List.mem_append.mp hD with hD | hD
      · rcases List.mem_append.mp hD with hD | hD
        · obtain ⟨j, hjr, hj⟩ := List.mem_flatMap.mp hD
          have hj_lt := List.mem_range.mp hjr
          rcases List.mem_cons.mp hj with rfl | hj
          · simp only [qlitNeg, List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with hmem | hmem | hmem
            · cases (congrArg QLit.sign hmem)
            · cases (congrArg QLit.sign hmem)
            · have hv := congrArg QLit.var hmem; dsimp only at hv; omega
          · rcases List.mem_cons.mp hj with rfl | hnil
            · by_cases hij : j = i
              · subst hij
                have ht : isTautology (c₁' ++ outerPart P (n + j)
                    [⟨j, false⟩, ⟨n + j, false⟩, ⟨2 * n + j, false⟩]) = true :=
                  isTautology_of_mem (List.mem_append_right _
                      (List.mem_filter.mpr ⟨List.mem_cons_self, decide_eq_true hli⟩))
                    (List.mem_append_left _ List.mem_cons_self)
                simp [atCheck, ht]
              · simp only [qlitNeg, List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with hmem | hmem | hmem
                · have hv := congrArg QLit.var hmem; dsimp only at hv; omega
                · have hv := congrArg QLit.var hmem; dsimp only at hv; omega
                · have hv := congrArg QLit.var hmem; dsimp only at hv; omega
            · cases hnil
        · rw [List.mem_singleton.mp hD] at hmem
          obtain ⟨j, _, hje⟩ := List.mem_map.mp hmem
          have : 2 * n + j = n + i := congrArg QLit.var hje
          omega
      · exfalso
        have := eqQRATPrefixClauses_var_not_mid n (by omega) D hD _ hmem
        simp only [qlitNeg] at this; omega
    · simp only [decide_eq_false hmem, Bool.not_false, Bool.true_or]
  have hc₁F : c₁ ∈ F := List.mem_append_left _ hc₁M
  have s1 : (QRATStep.qratUniv c₁ ⟨n + i, true⟩ []).apply P F = some (F ++ [c₁']) := by
    simp only [QRATStep.apply, decide_eq_true hc₁F, hqu, beq_self_eq_true,
      decide_eq_false hneg1, Bool.not_false, hred1, hq1, Bool.and_self, ↓reduceIte]
  have hq2 : hasQRAT P (F ++ [c₁']) c₂' ⟨n + i, false⟩ [] = true := by
    refine List.all_eq_true.mpr fun D hD => ?_
    by_cases hmem : qlitNeg ⟨n + i, false⟩ ∈ D
    · rcases List.mem_append.mp hD with hD | hD
      · rcases List.mem_append.mp hD with hD | hD
        · rcases List.mem_append.mp hD with hD | hD
          · obtain ⟨j, hjr, hj⟩ := List.mem_flatMap.mp hD
            have hj_lt := List.mem_range.mp hjr
            rcases List.mem_cons.mp hj with rfl | hj
            · by_cases hij : j = i
              · subst hij
                have ht : isTautology (c₂' ++ outerPart P (n + j)
                    [⟨j, true⟩, ⟨n + j, true⟩, ⟨2 * n + j, false⟩]) = true :=
                  isTautology_of_mem (List.mem_append_right _
                      (List.mem_filter.mpr ⟨List.mem_cons_self, decide_eq_true hli⟩))
                    (List.mem_append_left _ List.mem_cons_self)
                simp [atCheck, ht]
              · simp only [qlitNeg, List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with hmem | hmem | hmem
                · have hv := congrArg QLit.var hmem; dsimp only at hv; omega
                · have hv := congrArg QLit.var hmem; dsimp only at hv; omega
                · cases (congrArg QLit.sign hmem)
            · rcases List.mem_cons.mp hj with rfl | hnil
              · simp only [qlitNeg, List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with hmem | hmem | hmem <;> cases (congrArg QLit.sign hmem)
              · cases hnil
          · rw [List.mem_singleton.mp hD] at hmem
            obtain ⟨j, _, hje⟩ := List.mem_map.mp hmem
            have : 2 * n + j = n + i := congrArg QLit.var hje
            omega
        · exfalso
          have := eqQRATPrefixClauses_var_not_mid n (by omega) D hD _ hmem
          simp only [qlitNeg] at this; omega
      · rw [List.mem_singleton.mp hD] at hmem
        simp only [c₁', qlitNeg, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h <;> have hv := congrArg QLit.var h <;> dsimp only at hv <;> omega
    · simp only [decide_eq_false hmem, Bool.not_false, Bool.true_or]
  have hc₂F : c₂ ∈ F := List.mem_append_left _ hc₂M
  have s2 : (QRATStep.qratUniv c₂ ⟨n + i, false⟩ []).apply P (F ++ [c₁']) =
      some (F ++ [c₁'] ++ [c₂']) := by
    simp only [QRATStep.apply, decide_eq_true (List.mem_append_left _ hc₂F),
      hqu, beq_self_eq_true, decide_eq_false hneg2, Bool.not_false, hred2, hq2, Bool.and_self,
      ↓reduceIte]
  have s3 := apply_atAdd (P := P) (atCheck_chain2 (F := F ++ [c₁'] ++ [c₂'])
    (C := [⟨2 * n + i, false⟩]) (m := ⟨i, true⟩)
    (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
    (List.mem_append_right _ List.mem_cons_self)
    (by simp [c₁']) (by simp [c₂', qlitNeg]))
  rw [eqQRATPairSteps, runQRAT_cons_of_apply s1, runQRAT_cons_of_apply s2, runQRAT_singleton s3]
  simp only [eqQRATPairClauses, F, c₁', c₂', List.append_assoc, List.cons_append, List.nil_append]

/-- Running all `m ≤ n` pairs for `equalityQBF n`. -/
theorem eqQRATPrefixSteps_run (n : Nat) : ∀ m, m ≤ n →
    runQRAT (equalityQBF n).qprefix (eqMatrix n) (eqQRATPrefixSteps n m) =
      some (eqMatrix n ++ eqQRATPrefixClauses n m) := by
  intro m
  induction m with
  | zero => intro _; simp [eqQRATPrefixSteps, eqQRATPrefixClauses, runQRAT]
  | succ m ih =>
      intro hm
      simp only [eqQRATPrefixSteps, eqQRATPrefixClauses, runQRAT_append, ih (by omega),
        Option.bind_some]
      rw [eqQRATPairSteps_run (by omega) (Nat.le_refl m), List.append_assoc]

/-- Helper for the final unit-propagation chain on `t_0 ∨ … ∨ t_{n-1}`: given unit clauses
`[¬t_0], …, [¬t_{n-1}]` in `F` and the goal clause `t_0 ∨ … ∨ t_{n-1} ∈ F`, unit propagation
from trail `A` reaches a conflict. -/
private theorem eq_final_rupCheck {n : Nat} {F : List QClause}
    (hunits : ∀ i < n, [⟨2 * n + i, false⟩] ∈ F)
    (hgoal : ((List.range n).map fun i => ⟨2 * n + i, true⟩) ∈ F) :
    ∀ k ≤ n, ∀ A : List QLit,
      (∀ i < k, qlitNeg ⟨2 * n + i, true⟩ ∈ A) →
      rupCheck F A (((List.range' k (n - k)).map fun i => [⟨2 * n + i, false⟩]) ++
        [(List.range n).map fun i => ⟨2 * n + i, true⟩]) = true := by
  have hdec : ∀ d k, k + d = n → ∀ A : List QLit,
      (∀ i < k, qlitNeg ⟨2 * n + i, true⟩ ∈ A) →
      rupCheck F A (((List.range' k d).map fun i => [⟨2 * n + i, false⟩]) ++
        [(List.range n).map fun i => ⟨2 * n + i, true⟩]) = true := by
    intro d
    induction d with
    | zero =>
        intro k hkd A hA
        simp only [List.range'_zero, List.map_nil, List.nil_append]
        refine rupCheck_step_conflict hgoal fun l hl => ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
        exact hA i (by have := List.mem_range.mp hi; omega)
    | succ d ih =>
        intro k hkd A hA
        rw [List.range'_succ, List.map_cons, List.cons_append]
        refine rupCheck_step_unit (m := ⟨2 * n + k, false⟩) (hunits k (by omega))
          (fun l hl => Or.inl (List.mem_singleton.mp hl)) ?_
        refine ih (k + 1) (by omega) (⟨2 * n + k, false⟩ :: A) fun i hi => ?_
        by_cases hik : i = k
        · subst hik; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hA i (by omega))
  intro k hk A hA
  exact hdec (n - k) k (by omega) A hA

/-- Explicit `(3 * n + 1)`-step `QRAT` refutation of `equalityQBF n`. -/
def qratEqualityProof (n : Nat) : QRATProof (equalityQBF n) where
  steps := eqQRATPrefixSteps n n ++
    [.atAdd [] (((List.range n).map fun i => [⟨2 * n + i, false⟩]) ++
      [(List.range n).map fun i => ⟨2 * n + i, true⟩])]
  refutes := by
    change qratRefutes (equalityQBF n).qprefix (eqMatrix n) _ = true
    have h1 := eqQRATPrefixSteps_run n n (Nat.le_refl n)
    have hunits : ∀ i < n, [⟨2 * n + i, false⟩] ∈ eqMatrix n ++ eqQRATPrefixClauses n n :=
      fun i hi => List.mem_append_right _ (unit_neg_mem_eqQRATPrefixClauses n hi)
    have hgoal : ((List.range n).map fun i => ⟨2 * n + i, true⟩) ∈
        eqMatrix n ++ eqQRATPrefixClauses n n :=
      List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    have hrup := eq_final_rupCheck hunits hgoal 0 (Nat.zero_le n) ([] : List QLit)
      (fun i hi => absurd hi (Nat.not_lt_zero _))
    rw [Nat.sub_zero, ← List.range_eq_range'] at hrup
    have hat : atCheck (eqMatrix n ++ eqQRATPrefixClauses n n) []
        (((List.range n).map fun i => [⟨2 * n + i, false⟩]) ++
          [(List.range n).map fun i => ⟨2 * n + i, true⟩]) = true := by
      unfold atCheck
      rw [List.map_nil, hrup, Bool.or_true]
    have h2 : runQRAT (equalityQBF n).qprefix (eqMatrix n ++ eqQRATPrefixClauses n n)
        [.atAdd [] (((List.range n).map fun i => [⟨2 * n + i, false⟩]) ++
          [(List.range n).map fun i => ⟨2 * n + i, true⟩])] =
        some (eqMatrix n ++ eqQRATPrefixClauses n n ++ [[]]) :=
      runQRAT_singleton (apply_atAdd hat)
    unfold qratRefutes
    rw [runQRAT_append, h1, Option.bind_some, h2]
    exact decide_eq_true (List.mem_append_right _ List.mem_cons_self)

/-- **`QRAT` refutes `Equality_n` in linear size (`≤ 3 * n + 1` steps).** -/
theorem qrat_equalityQBF_linear_refutation (n : Nat) :
    ∃ π : QRATProof (equalityQBF n), π.size ≤ 3 * n + 1 := by
  refine ⟨qratEqualityProof n, ?_⟩
  show (eqQRATPrefixSteps n n ++ _).length ≤ 3 * n + 1
  rw [List.length_append, eqQRATPrefixSteps_length, List.length_singleton]

/-- **`QRAT` refutes `KBKF_n` in linear size (`≤ 26 * n + 10` steps).** -/
theorem qrat_kbkf_linear_refutation (n : Nat) :
    ∃ π : QRATProof (kbkfPCNF n), π.size ≤ 26 * n + 10 := by
  obtain ⟨π₀, hπ₀⟩ := qures_kbkf_poly_refutation n
  obtain ⟨π, hπ⟩ := qures_p_simulated_by_qrat π₀
  exact ⟨π, by omega⟩

/-- **`QRAT` refutes `KBKF-lq_n` in linear size (`≤ 34 * n + 14` steps).** -/
theorem qrat_kbkflq_linear_refutation (n : Nat) :
    ∃ π : QRATProof (kbkflqPCNF n), π.size ≤ 34 * n + 14 := by
  obtain ⟨π₀, hπ₀⟩ := qures_kbkflq_poly_refutation n
  obtain ⟨π, hπ⟩ := qures_p_simulated_by_qrat π₀
  exact ⟨π, by omega⟩

/-! ## Section 5: Unconditional Polynomial Simulation `EF + ∀-red ≤_p ExtQRAT` -/

/-- Definitional clauses of `z ↔ (a → b)` (`(z ∨ a) ∧ (z ∨ ¬b) ∧ (¬z ∨ ¬a ∨ b)`). -/
def extImpClauses (a b : QLit) (z : Nat) : List QClause :=
  [[⟨z, true⟩, a], [⟨z, true⟩, qlitNeg b], [⟨z, false⟩, qlitNeg a, b]]

/-- The three `QRATA` steps introducing `z ↔ (a → b)`. -/
def extImpSteps (a b : QLit) (z : Nat) : List QRATStep :=
  [.qratAdd [⟨z, true⟩, a] ⟨z, true⟩ [],
    .qratAdd [⟨z, true⟩, qlitNeg b] ⟨z, true⟩ [],
    .qratAdd [⟨z, false⟩, qlitNeg a, b] ⟨z, false⟩ []]

/-- **Implication extension in `3` `QRATA` steps.** -/
theorem qrat_extension_imp {P : Prefix} {F : List QClause} {a b : QLit} {z : Nat}
    (hz : quantOf P z = some .exist) (hfresh : ∀ D ∈ F, ∀ k ∈ D, k.var ≠ z)
    (ha : levelOf P a.var < levelOf P z) (hb : levelOf P b.var < levelOf P z) :
    runQRAT P F (extImpSteps a b z) = some (F ++ extImpClauses a b z) := by
  have hna := var_ne_of_level_lt ha
  have hnb := var_ne_of_level_lt hb
  have s1 : (QRATStep.qratAdd [⟨z, true⟩, a] ⟨z, true⟩ []).apply P F =
      some (F ++ [[⟨z, true⟩, a]]) :=
    apply_qratAdd_of_taut hz List.mem_cons_self fun D hD hzD =>
      absurd rfl (hfresh D hD _ hzD)
  have s2 : (QRATStep.qratAdd [⟨z, true⟩, qlitNeg b] ⟨z, true⟩ []).apply P
      (F ++ [[⟨z, true⟩, a]]) =
      some (F ++ [[⟨z, true⟩, a]] ++ [[⟨z, true⟩, qlitNeg b]]) := by
    refine apply_qratAdd_of_taut hz List.mem_cons_self fun D hD hzD => ?_
    rcases List.mem_append.mp hD with hD | hD
    · exact absurd rfl (hfresh D hD _ hzD)
    · rw [List.mem_singleton.mp hD] at hzD
      rcases List.mem_cons.mp hzD with h | h
      · cases h
      · exact absurd (congrArg QLit.var (List.mem_singleton.mp h)).symm hna
  have s3 : (QRATStep.qratAdd [⟨z, false⟩, qlitNeg a, b] ⟨z, false⟩ []).apply P
      (F ++ [[⟨z, true⟩, a]] ++ [[⟨z, true⟩, qlitNeg b]]) =
      some (F ++ [[⟨z, true⟩, a]] ++ [[⟨z, true⟩, qlitNeg b]] ++
        [[⟨z, false⟩, qlitNeg a, b]]) := by
    refine apply_qratAdd_of_taut hz List.mem_cons_self fun D hD hzD => ?_
    simp only [List.mem_append, List.mem_singleton] at hD
    rcases hD with (hD | rfl) | rfl
    · exact absurd rfl (hfresh D hD _ hzD)
    · exact ⟨a, List.mem_cons_of_mem _ List.mem_cons_self, ha,
        List.mem_cons_of_mem _ List.mem_cons_self⟩
    · refine ⟨qlitNeg b, List.mem_cons_of_mem _ List.mem_cons_self,
        by simpa only [qlitNeg_var] using hb, ?_⟩
      simp only [qlitNeg_qlitNeg]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [extImpSteps, runQRAT_cons_of_apply s1, runQRAT_cons_of_apply s2, runQRAT_singleton s3]
  simp only [extImpClauses, List.append_assoc, List.cons_append, List.nil_append]

private theorem atCheck_of_subsumed_self {F : List QClause} {C D : QClause} (hD : D ∈ F)
    (hsub : ∀ k ∈ D, k ∈ C) : atCheck F C [D] = true :=
  atCheck_of_subsumed hD hsub

private theorem rupCheck_K {F : List QClause} {A B : PForm} {litOf : PForm → QLit}
    (hc1 : [litOf (A.imp (B.imp A)), litOf A] ∈ F)
    (hc2 : [litOf (A.imp (B.imp A)), qlitNeg (litOf (B.imp A))] ∈ F)
    (hc2' : [litOf (B.imp A), qlitNeg (litOf A)] ∈ F) :
    atCheck F [litOf (A.imp (B.imp A))] [
      [litOf (A.imp (B.imp A)), litOf A],
      [litOf (A.imp (B.imp A)), qlitNeg (litOf (B.imp A))],
      [litOf (B.imp A), qlitNeg (litOf A)]] = true := by
  unfold atCheck; rw [Bool.or_eq_true]; right; simp only [List.map_cons, List.map_nil]
  refine rupCheck_step_unit2 hc1 (Or.inr List.mem_cons_self) (Or.inl rfl) ?_
  refine rupCheck_step_unit2 hc2 (Or.inr (by simp)) (Or.inl rfl) ?_
  exact rupCheck_conflict2 hc2' (by simp) (by simp)

private theorem rupCheck_DN {F : List QClause} {A : PForm} {litOf : PForm → QLit}
    (hbot : [qlitNeg (litOf .bot)] ∈ F)
    (hc1dn : [litOf (((A.imp .bot).imp .bot).imp A), litOf ((A.imp .bot).imp .bot)] ∈ F)
    (hc2dn : [litOf (((A.imp .bot).imp .bot).imp A), qlitNeg (litOf A)] ∈ F)
    (hc3nn : [qlitNeg (litOf ((A.imp .bot).imp .bot)), qlitNeg (litOf (A.imp .bot)), litOf .bot] ∈ F)
    (hc1n : [litOf (A.imp .bot), litOf A] ∈ F) :
    atCheck F [litOf (((A.imp .bot).imp .bot).imp A)] [
      [litOf (((A.imp .bot).imp .bot).imp A), litOf ((A.imp .bot).imp .bot)],
      [litOf (((A.imp .bot).imp .bot).imp A), qlitNeg (litOf A)],
      [qlitNeg (litOf .bot)],
      [qlitNeg (litOf ((A.imp .bot).imp .bot)), qlitNeg (litOf (A.imp .bot)), litOf .bot],
      [litOf (A.imp .bot), litOf A]] = true := by
  unfold atCheck; rw [Bool.or_eq_true]; right; simp only [List.map_cons, List.map_nil]
  refine rupCheck_step_unit2 hc1dn (Or.inr List.mem_cons_self) (Or.inl rfl) ?_
  refine rupCheck_step_unit2 hc2dn (Or.inr (by simp)) (Or.inl rfl) ?_
  refine rupCheck_step_unit hbot (fun k hk => Or.inl (List.mem_singleton.mp hk)) ?_
  refine rupCheck_step_unit3 hc3nn (Or.inr (by simp)) (Or.inl rfl) (Or.inr (by simp)) ?_
  exact rupCheck_conflict2 hc1n (by simp) (by simp)

private theorem rupCheck_S {F : List QClause} {A B C : PForm} {litOf : PForm → QLit}
    (hc1s : [litOf ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C))), litOf (A.imp (B.imp C))] ∈ F)
    (hc2s : [litOf ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C))),
      qlitNeg (litOf ((A.imp B).imp (A.imp C)))] ∈ F)
    (hc1m : [litOf ((A.imp B).imp (A.imp C)), litOf (A.imp B)] ∈ F)
    (hc2m : [litOf ((A.imp B).imp (A.imp C)), qlitNeg (litOf (A.imp C))] ∈ F)
    (hc1r : [litOf (A.imp C), litOf A] ∈ F) (hc2r : [litOf (A.imp C), qlitNeg (litOf C)] ∈ F)
    (hc3ab : [qlitNeg (litOf (A.imp B)), qlitNeg (litOf A), litOf B] ∈ F)
    (hc3abc : [qlitNeg (litOf (A.imp (B.imp C))), qlitNeg (litOf A), litOf (B.imp C)] ∈ F)
    (hc3bc : [qlitNeg (litOf (B.imp C)), qlitNeg (litOf B), litOf C] ∈ F) :
    atCheck F [litOf ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))] [
      [litOf ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C))), litOf (A.imp (B.imp C))],
      [litOf ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C))),
        qlitNeg (litOf ((A.imp B).imp (A.imp C)))],
      [litOf ((A.imp B).imp (A.imp C)), litOf (A.imp B)],
      [litOf ((A.imp B).imp (A.imp C)), qlitNeg (litOf (A.imp C))],
      [litOf (A.imp C), litOf A], [litOf (A.imp C), qlitNeg (litOf C)],
      [qlitNeg (litOf (A.imp B)), qlitNeg (litOf A), litOf B],
      [qlitNeg (litOf (A.imp (B.imp C))), qlitNeg (litOf A), litOf (B.imp C)],
      [qlitNeg (litOf (B.imp C)), qlitNeg (litOf B), litOf C]] = true := by
  unfold atCheck; rw [Bool.or_eq_true]; right; simp only [List.map_cons, List.map_nil]
  refine rupCheck_step_unit2 hc1s (Or.inr List.mem_cons_self) (Or.inl rfl) ?_
  refine rupCheck_step_unit2 hc2s (Or.inr (by simp)) (Or.inl rfl) ?_
  refine rupCheck_step_unit2 hc1m (Or.inr (by simp)) (Or.inl rfl) ?_
  refine rupCheck_step_unit2 hc2m (Or.inr (by simp)) (Or.inl rfl) ?_
  refine rupCheck_step_unit2 hc1r (Or.inr (by simp)) (Or.inl rfl) ?_
  refine rupCheck_step_unit2 hc2r (Or.inr (by simp)) (Or.inl rfl) ?_
  refine rupCheck_step_unit3 hc3ab (Or.inr (by simp)) (Or.inr (by simp)) (Or.inl rfl) ?_
  refine rupCheck_step_unit3 hc3abc (Or.inr (by simp)) (Or.inr (by simp)) (Or.inl rfl) ?_
  exact rupCheck_conflict3 hc3bc (by simp) (by simp) (by simp)

private theorem rupCheck_MP {F : List QClause} {A B : PForm} {litOf : PForm → QLit}
    (h1 : [litOf (A.imp B)] ∈ F) (h2 : [litOf A] ∈ F)
    (hc3 : [qlitNeg (litOf (A.imp B)), qlitNeg (litOf A), litOf B] ∈ F) :
    atCheck F [litOf B] [[litOf (A.imp B)], [litOf A],
      [qlitNeg (litOf (A.imp B)), qlitNeg (litOf A), litOf B]] = true := by
  unfold atCheck; rw [Bool.or_eq_true]; right; simp only [List.map_cons, List.map_nil]
  refine rupCheck_step_unit h1 (fun k hk => Or.inl (List.mem_singleton.mp hk)) ?_
  refine rupCheck_step_unit h2 (fun k hk => Or.inl (List.mem_singleton.mp hk)) ?_
  exact rupCheck_conflict3 hc3 (by simp) (by simp) (by simp)

private theorem rupCheck_bridge_imp_pos {F : List QClause} {u : Nat} {b : Bool}
    {α α' β β' : PForm} {litOf : PForm → QLit}
    (h1 : [litOf (α'.imp β'), litOf α'] ∈ F)
    (h2 : [⟨u, !b⟩, litOf α, qlitNeg (litOf α')] ∈ F)
    (h3 : [qlitNeg (litOf (α.imp β)), qlitNeg (litOf α), litOf β] ∈ F)
    (h4 : [⟨u, !b⟩, qlitNeg (litOf β), litOf β'] ∈ F)
    (h5 : [litOf (α'.imp β'), qlitNeg (litOf β')] ∈ F) :
    atCheck F [⟨u, !b⟩, qlitNeg (litOf (α.imp β)), litOf (α'.imp β')] [
      [litOf (α'.imp β'), litOf α'], [⟨u, !b⟩, litOf α, qlitNeg (litOf α')],
      [qlitNeg (litOf (α.imp β)), qlitNeg (litOf α), litOf β],
      [⟨u, !b⟩, qlitNeg (litOf β), litOf β'], [litOf (α'.imp β'), qlitNeg (litOf β')]] = true := by
  unfold atCheck; rw [Bool.or_eq_true]; right; simp only [List.map_cons, List.map_nil, qlitNeg_qlitNeg]
  refine rupCheck_step_unit2 h1 (Or.inr (by simp)) (Or.inl rfl) ?_
  refine rupCheck_step_unit3 h2 (Or.inr (by simp)) (Or.inl rfl) (Or.inr (by simp)) ?_
  refine rupCheck_step_unit3 h3 (Or.inr (by simp)) (Or.inr (by simp)) (Or.inl rfl) ?_
  refine rupCheck_step_unit3 h4 (Or.inr (by simp)) (Or.inr (by simp)) (Or.inl rfl) ?_
  exact rupCheck_conflict2 h5 (by simp) (by simp)

private theorem rupCheck_bridge_imp_neg {F : List QClause} {u : Nat} {b : Bool}
    {α α' β β' : PForm} {litOf : PForm → QLit}
    (h1 : [litOf (α.imp β), litOf α] ∈ F)
    (h2 : [⟨u, !b⟩, qlitNeg (litOf α), litOf α'] ∈ F)
    (h3 : [qlitNeg (litOf (α'.imp β')), qlitNeg (litOf α'), litOf β'] ∈ F)
    (h4 : [⟨u, !b⟩, litOf β, qlitNeg (litOf β')] ∈ F)
    (h5 : [litOf (α.imp β), qlitNeg (litOf β)] ∈ F) :
    atCheck F [⟨u, !b⟩, litOf (α.imp β), qlitNeg (litOf (α'.imp β'))] [
      [litOf (α.imp β), litOf α], [⟨u, !b⟩, qlitNeg (litOf α), litOf α'],
      [qlitNeg (litOf (α'.imp β')), qlitNeg (litOf α'), litOf β'],
      [⟨u, !b⟩, litOf β, qlitNeg (litOf β')], [litOf (α.imp β), qlitNeg (litOf β)]] = true := by
  unfold atCheck; rw [Bool.or_eq_true]; right; simp only [List.map_cons, List.map_nil, qlitNeg_qlitNeg]
  refine rupCheck_step_unit2 h1 (Or.inr (by simp)) (Or.inl rfl) ?_
  refine rupCheck_step_unit3 h2 (Or.inr (by simp)) (Or.inr (by simp)) (Or.inl rfl) ?_
  refine rupCheck_step_unit3 h3 (Or.inr (by simp)) (Or.inr (by simp)) (Or.inl rfl) ?_
  refine rupCheck_step_unit3 h4 (Or.inr (by simp)) (Or.inl rfl) (Or.inr (by simp)) ?_
  exact rupCheck_conflict2 h5 (by simp) (by simp)

private theorem rupCheck_extImpFwd {F : List QClause} {e : Nat} {B : PForm} {litOf : PForm → QLit}
    (hc1 : [litOf ((PForm.var e).imp B), ⟨e, true⟩] ∈ F)
    (hc2 : [litOf ((PForm.var e).imp B), qlitNeg (litOf B)] ∈ F)
    (heq1 : [litOf B, ⟨e, false⟩] ∈ F) :
    atCheck F [litOf ((PForm.var e).imp B)] [
      [litOf ((PForm.var e).imp B), ⟨e, true⟩],
      [litOf ((PForm.var e).imp B), qlitNeg (litOf B)], [litOf B, ⟨e, false⟩]] = true := by
  unfold atCheck; rw [Bool.or_eq_true]; right; simp only [List.map_cons, List.map_nil]
  refine rupCheck_step_unit2 hc1 (Or.inr List.mem_cons_self) (Or.inl rfl) ?_
  refine rupCheck_step_unit2 hc2 (Or.inr (by simp)) (Or.inl rfl) ?_
  exact rupCheck_conflict2 heq1 (by simp) (by simp [qlitNeg])

private theorem rupCheck_extImpBwd {F : List QClause} {e : Nat} {B : PForm} {litOf : PForm → QLit}
    (hc1 : [litOf (B.imp (.var e)), litOf B] ∈ F)
    (hc2 : [litOf (B.imp (.var e)), ⟨e, false⟩] ∈ F)
    (heq2 : [qlitNeg (litOf B), ⟨e, true⟩] ∈ F) :
    atCheck F [litOf (B.imp (.var e))] [
      [litOf (B.imp (.var e)), litOf B],
      [litOf (B.imp (.var e)), ⟨e, false⟩], [qlitNeg (litOf B), ⟨e, true⟩]] = true := by
  unfold atCheck; rw [Bool.or_eq_true]; right; simp only [List.map_cons, List.map_nil]
  refine rupCheck_step_unit2 hc1 (Or.inr List.mem_cons_self) (Or.inl rfl) ?_
  refine rupCheck_step_unit2 hc2 (Or.inr (by simp)) (Or.inl rfl) ?_
  exact rupCheck_conflict2 heq2 (by simp) (by simp [qlitNeg])

private theorem rupCheck_extIffCombine {F : List QClause} {E B : PForm} {litOf : PForm → QLit}
    (hfwd : [litOf (E.imp B)] ∈ F) (hbwd : [litOf (B.imp E)] ∈ F)
    (hbot : [qlitNeg (litOf .bot)] ∈ F)
    (hc1iff : [litOf (E.iff B), litOf ((E.imp B).imp (B.imp E).neg)] ∈ F)
    (hc3conj : [qlitNeg (litOf ((E.imp B).imp (B.imp E).neg)),
      qlitNeg (litOf (E.imp B)), litOf (B.imp E).neg] ∈ F)
    (hc3neg : [qlitNeg (litOf (B.imp E).neg), qlitNeg (litOf (B.imp E)), litOf .bot] ∈ F) :
    atCheck F [litOf (E.iff B)] [
      [litOf (E.iff B), litOf ((E.imp B).imp (B.imp E).neg)], [litOf (E.imp B)],
      [qlitNeg (litOf ((E.imp B).imp (B.imp E).neg)),
        qlitNeg (litOf (E.imp B)), litOf (B.imp E).neg],
      [litOf (B.imp E)], [qlitNeg (litOf .bot)],
      [qlitNeg (litOf (B.imp E).neg), qlitNeg (litOf (B.imp E)), litOf .bot]] = true := by
  unfold atCheck; rw [Bool.or_eq_true]; right; simp only [List.map_cons, List.map_nil]
  refine rupCheck_step_unit2 hc1iff (Or.inr List.mem_cons_self) (Or.inl rfl) ?_
  refine rupCheck_step_unit hfwd (fun k hk => Or.inl (List.mem_singleton.mp hk)) ?_
  refine rupCheck_step_unit3 hc3conj (Or.inr (by simp)) (Or.inr (by simp)) (Or.inl rfl) ?_
  refine rupCheck_step_unit hbwd (fun k hk => Or.inl (List.mem_singleton.mp hk)) ?_
  refine rupCheck_step_unit hbot (fun k hk => Or.inl (List.mem_singleton.mp hk)) ?_
  exact rupCheck_conflict3 hc3neg (by simp) (by simp) (by simp)

private def matrixHints (litOf : PForm → QLit) : QClause → List QClause
  | [] => []
  | l :: ls =>
      let rest := qClauseToPForm ls
      let cur := (qLitToPForm l).neg.imp rest
      if l.sign then
        let nl := (PForm.var l.var).imp .bot
        [[litOf cur, litOf nl],
         [qlitNeg (litOf nl), ⟨l.var, false⟩, litOf .bot],
         [litOf cur, qlitNeg (litOf rest)]] ++ matrixHints litOf ls
      else
        let ql := (PForm.var l.var).imp .bot
        let nl := ql.imp .bot
        [[litOf cur, litOf nl],
         [qlitNeg (litOf nl), qlitNeg (litOf ql), litOf .bot],
         [litOf ql, ⟨l.var, true⟩],
         [litOf cur, qlitNeg (litOf rest)]] ++ matrixHints litOf ls

private def HasImpDefs (F : List QClause) (litOf : PForm → QLit) : PForm → Prop
  | .var _ => True
  | .bot => True
  | .imp α β =>
      [litOf (α.imp β), litOf α] ∈ F ∧
      [litOf (α.imp β), qlitNeg (litOf β)] ∈ F ∧
      [qlitNeg (litOf (α.imp β)), qlitNeg (litOf α), litOf β] ∈ F ∧
      HasImpDefs F litOf α ∧ HasImpDefs F litOf β

private theorem rupCheck_matrixSuffix {F : List QClause} {litOf : PForm → QLit}
    (hlit : ∀ v : Nat, litOf (.var v) = ⟨v, true⟩)
    {d : QClause} (hdF : d ∈ F) :
    ∀ (c : QClause), HasImpDefs F litOf (qClauseToPForm c) →
      ∀ (A : List QLit),
        qlitNeg (litOf .bot) ∈ A →
        qlitNeg (litOf (qClauseToPForm c)) ∈ A →
        (∀ l ∈ d, l ∈ c ∨ qlitNeg l ∈ A) →
        rupCheck F A (matrixHints litOf c ++ [d]) = true := by
  intro c
  induction c with
  | nil =>
      intro _ A _ _ hcov
      simp only [matrixHints, List.nil_append]
      exact rupCheck_step_conflict hdF fun l hl => (hcov l hl).elim (fun h => by cases h) id
  | cons l ls ih =>
      intro himp A hbotA hcurA hcov
      have hcur_eq : qClauseToPForm (l :: ls) = (qLitToPForm l).neg.imp (qClauseToPForm ls) := rfl
      rw [hcur_eq] at hcurA himp
      rcases himp with ⟨hc1, hc2', _, himp_nl, himp_ls⟩
      have hsub_ih := ih himp_ls
      dsimp only [matrixHints]
      cases hsign : l.sign
      · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
        have hql : qLitToPForm l = (PForm.var l.var).imp .bot := by
          simp only [qLitToPForm, PForm.neg, hsign, Bool.false_eq_true, ↓reduceIte]
        rw [hql] at hc1 himp_nl
        rcases himp_nl with ⟨_, _, hc3nl, ⟨hc1ql, _, _⟩, _⟩
        rw [hlit l.var] at hc1ql
        have hc1' : [litOf ((qLitToPForm l).neg.imp (qClauseToPForm ls)),
            litOf (((PForm.var l.var).imp .bot).imp .bot)] ∈ F := by simpa only [PForm.neg, hql] using hc1
        have hc2'' : [litOf ((qLitToPForm l).neg.imp (qClauseToPForm ls)),
            qlitNeg (litOf (qClauseToPForm ls))] ∈ F := by simpa only [PForm.neg] using hc2'
        refine rupCheck_step_unit2 hc1' (Or.inr hcurA) (Or.inl rfl) ?_
        refine rupCheck_step_unit3 hc3nl (Or.inr (by simp)) (Or.inl rfl) (Or.inr (by simp [hbotA])) ?_
        refine rupCheck_step_unit2 hc1ql (Or.inr (by simp)) (Or.inl rfl) ?_
        refine rupCheck_step_unit2 hc2'' (Or.inr (by simp [hcurA])) (Or.inl rfl) ?_
        refine hsub_ih _ (by simp [hbotA]) List.mem_cons_self fun k hk => ?_
        rcases hcov k hk with hkmem | hkA
        · rcases List.mem_cons.mp hkmem with rfl | hkls
          · right; have hqlk : qlitNeg k = ⟨k.var, true⟩ := by cases k; simp_all [qlitNeg]
            simp [hqlk]
          · exact Or.inl hkls
        · right; simp [hkA]
      · simp only [↓reduceIte, List.cons_append, List.nil_append]
        have hql : qLitToPForm l = PForm.var l.var := by simp only [qLitToPForm, hsign, ↓reduceIte]
        rw [hql] at hc1 himp_nl
        rcases himp_nl with ⟨_, _, hc3nl, _, _⟩
        rw [hlit l.var] at hc3nl
        have hc1' : [litOf ((qLitToPForm l).neg.imp (qClauseToPForm ls)),
            litOf ((PForm.var l.var).imp .bot)] ∈ F := by simpa only [PForm.neg, hql] using hc1
        have hc2'' : [litOf ((qLitToPForm l).neg.imp (qClauseToPForm ls)),
            qlitNeg (litOf (qClauseToPForm ls))] ∈ F := by simpa only [PForm.neg] using hc2'
        refine rupCheck_step_unit2 hc1' (Or.inr hcurA) (Or.inl rfl) ?_
        refine rupCheck_step_unit3 hc3nl (Or.inr (by simp)) (Or.inl rfl) (Or.inr (by simp [hbotA])) ?_
        refine rupCheck_step_unit2 hc2'' (Or.inr (by simp [hcurA])) (Or.inl rfl) ?_
        refine hsub_ih _ (by simp [hbotA]) List.mem_cons_self fun k hk => ?_
        rcases hcov k hk with hkmem | hkA
        · rcases List.mem_cons.mp hkmem with rfl | hkls
          · right; have hqlk : qlitNeg k = ⟨k.var, false⟩ := by cases k; simp_all [qlitNeg]
            simp [hqlk]
          · exact Or.inl hkls
        · right; simp [hkA]

private theorem rupCheck_matrixClause {F : List QClause} {litOf : PForm → QLit}
    (hlit : ∀ v : Nat, litOf (.var v) = ⟨v, true⟩)
    {d : QClause} (hdF : d ∈ F) (hbotF : [qlitNeg (litOf .bot)] ∈ F)
    (himp : HasImpDefs F litOf (qClauseToPForm d)) :
    atCheck F [litOf (qClauseToPForm d)] ([qlitNeg (litOf .bot)] :: matrixHints litOf d ++ [d]) =
      true := by
  unfold atCheck
  rw [Bool.or_eq_true]
  right
  simp only [List.map_cons, List.map_nil]
  refine rupCheck_step_unit (m := qlitNeg (litOf .bot)) hbotF
    (fun k hk => Or.inl (List.mem_singleton.mp hk)) ?_
  exact rupCheck_matrixSuffix hlit hdF d himp _ List.mem_cons_self
    (List.mem_cons_of_mem _ List.mem_cons_self) fun l hl => Or.inl hl

private inductive SimItem
  | dummyVar (v : Nat)
  | tseitin (φ : PForm)
  | extVar (j : Nat)
  deriving DecidableEq

private def collectImpForms : PForm → List PForm
  | .var _ => []
  | .bot => []
  | .imp α β => collectImpForms α ++ collectImpForms β ++ [.imp α β]

private theorem collectImpForms_length_le (φ : PForm) :
    (collectImpForms φ).length ≤ φ.formSize := by
  induction φ with
  | var _ => simp [collectImpForms, PForm.formSize]
  | bot => simp [collectImpForms, PForm.formSize]
  | imp α β ih₁ ih₂ =>
      simp only [collectImpForms, PForm.formSize, List.length_append, List.length_singleton]
      omega

private theorem mem_collectImpForms_isImp {φ ψ : PForm} (h : ψ ∈ collectImpForms φ) :
    ∃ α β, ψ = .imp α β := by
  induction φ with
  | var _ => cases h
  | bot => cases h
  | imp a b ih₁ ih₂ =>
      simp only [collectImpForms, List.mem_append, List.mem_singleton] at h
      rcases h with (h | h) | rfl
      · exact ih₁ h
      · exact ih₂ h
      · exact ⟨a, b, rfl⟩

private def IsSubForm (ψ : PForm) : PForm → Prop
  | .var v => ψ = .var v
  | .bot => ψ = .bot
  | .imp α β => ψ = .imp α β ∨ IsSubForm ψ α ∨ IsSubForm ψ β

private theorem isSubForm_refl (φ : PForm) : IsSubForm φ φ := by
  cases φ <;> simp [IsSubForm]

private theorem isSubForm_trans {χ ψ φ : PForm} (h1 : IsSubForm χ ψ) (h2 : IsSubForm ψ φ) :
    IsSubForm χ φ := by
  induction φ with
  | var _ => simp only [IsSubForm] at h2; rwa [← h2]
  | bot => simp only [IsSubForm] at h2; rwa [← h2]
  | imp α β ih₁ ih₂ =>
      simp only [IsSubForm] at h2
      rcases h2 with rfl | h2 | h2
      · exact h1
      · exact Or.inr (Or.inl (ih₁ h2))
      · exact Or.inr (Or.inr (ih₂ h2))

private theorem isSubForm_imp_mem_collectImpForms {α β φ : PForm}
    (h : IsSubForm (.imp α β) φ) : (.imp α β) ∈ collectImpForms φ := by
  induction φ with
  | var _ => simp [IsSubForm] at h
  | bot => simp [IsSubForm] at h
  | imp a b ih₁ ih₂ =>
      simp only [IsSubForm] at h
      simp only [collectImpForms, List.mem_append, List.mem_singleton]
      rcases h with heq | h | h
      · exact Or.inr heq
      · exact Or.inl (Or.inl (ih₁ h))
      · exact Or.inl (Or.inr (ih₂ h))

private theorem collectImpForms_mem_isSubForm {ψ φ : PForm} (h : ψ ∈ collectImpForms φ) :
    IsSubForm ψ φ := by
  induction φ with
  | var _ => cases h
  | bot => cases h
  | imp a b ih₁ ih₂ =>
      simp only [collectImpForms, List.mem_append, List.mem_singleton] at h
      rcases h with (h | h) | rfl
      · exact Or.inr (Or.inl (ih₁ h))
      · exact Or.inr (Or.inr (ih₂ h))
      · exact Or.inl rfl

private theorem isSubForm_occursIn {φ : PForm} {v : Nat} (h : IsSubForm (.var v) φ) :
    φ.occursIn v = true := by
  induction φ with
  | var w => simp only [IsSubForm, PForm.var.injEq] at h; simp [PForm.occursIn, h]
  | bot => simp [IsSubForm] at h
  | imp a b ih₁ ih₂ =>
      simp only [IsSubForm] at h
      rcases h with h | h | h
      · cases h
      · simp [PForm.occursIn, ih₁ h]
      · simp [PForm.occursIn, ih₂ h]

private theorem isSubForm_maxVarSucc_le {ψ φ : PForm} (h : IsSubForm ψ φ) :
    ψ.maxVarSucc ≤ φ.maxVarSucc := by
  induction φ with
  | var _ => simp only [IsSubForm] at h; rw [h]
  | bot => simp only [IsSubForm] at h; rw [h]
  | imp a b ih₁ ih₂ =>
      simp only [IsSubForm] at h
      rcases h with rfl | h | h
      · exact Nat.le_refl _
      · exact Nat.le_trans (ih₁ h) (Nat.le_max_left _ _)
      · exact Nat.le_trans (ih₂ h) (Nat.le_max_right _ _)

private theorem isSubForm_depLevel_le (lvl : Nat → Nat) {ψ φ : PForm} (h : IsSubForm ψ φ) :
    pformDepLevel lvl ψ ≤ pformDepLevel lvl φ := by
  induction φ with
  | var _ => simp only [IsSubForm] at h; rw [h]
  | bot => simp only [IsSubForm] at h; rw [h]
  | imp a b ih₁ ih₂ =>
      simp only [IsSubForm] at h
      rcases h with rfl | h | h
      · exact Nat.le_refl _
      · exact Nat.le_trans (ih₁ h) (Nat.le_max_left _ _)
      · exact Nat.le_trans (ih₂ h) (Nat.le_max_right _ _)

private theorem isSubForm_formSize_le {ψ φ : PForm} (h : IsSubForm ψ φ) :
    ψ.formSize ≤ φ.formSize := by
  induction φ with
  | var _ => simp only [IsSubForm] at h; rw [h]
  | bot => simp only [IsSubForm] at h; rw [h]
  | imp a b ih₁ ih₂ =>
      simp only [IsSubForm] at h
      simp only [PForm.formSize]
      rcases h with rfl | h | h
      · exact Nat.le_refl _
      · have := ih₁ h; omega
      · have := ih₂ h; omega

private theorem isSubForm_pformSubstBool (u : Nat) (b : Bool) :
    ∀ {ψ φ : PForm}, IsSubForm ψ φ →
      ∀ {χ : PForm}, IsSubForm χ (pformSubstBool u b ψ) → IsSubForm χ (pformSubstBool u b φ) := by
  intro ψ φ hsub χ hχ
  induction φ with
  | var w =>
      simp only [IsSubForm] at hsub
      rw [← hsub]; exact hχ
  | bot =>
      simp only [IsSubForm] at hsub
      rw [← hsub]; exact hχ
  | imp α β ih₁ ih₂ =>
      simp only [IsSubForm] at hsub
      rcases hsub with rfl | hsub | hsub
      · exact hχ
      · have hp : pformSubstBool u b (.imp α β) =
            .imp (pformSubstBool u b α) (pformSubstBool u b β) := rfl
        rw [hp]
        exact Or.inr (Or.inl (ih₁ hsub))
      · have hp : pformSubstBool u b (.imp α β) =
            .imp (pformSubstBool u b α) (pformSubstBool u b β) := rfl
        rw [hp]
        exact Or.inr (Or.inr (ih₂ hsub))

private theorem maxVarSucc_pformSubstBool_le (u : Nat) (b : Bool) :
    ∀ φ : PForm, (pformSubstBool u b φ).maxVarSucc ≤ φ.maxVarSucc
  | .var w => by
      dsimp only [pformSubstBool, PForm.subst]
      by_cases hwu : w = u
      · subst hwu; cases b <;> simp [PForm.top, PForm.maxVarSucc]
      · simp [hwu, PForm.maxVarSucc]
  | .bot => Nat.le_refl _
  | .imp α β => by
      have hp : pformSubstBool u b (.imp α β) =
          .imp (pformSubstBool u b α) (pformSubstBool u b β) := rfl
      rw [hp]
      simp only [PForm.maxVarSucc]
      exact Nat.max_le.mpr
        ⟨Nat.le_trans (maxVarSucc_pformSubstBool_le u b α) (Nat.le_max_left _ _),
         Nat.le_trans (maxVarSucc_pformSubstBool_le u b β) (Nat.le_max_right _ _)⟩

private def collectVars : PForm → List Nat
  | .var v => [v]
  | .bot => []
  | .imp α β => collectVars α ++ collectVars β

private theorem collectVars_length_le (φ : PForm) : (collectVars φ).length ≤ φ.formSize := by
  induction φ with
  | var _ => simp [collectVars, PForm.formSize]
  | bot => simp [collectVars, PForm.formSize]
  | imp α β ih₁ ih₂ => simp only [collectVars, PForm.formSize, List.length_append]; omega

private theorem mem_collectVars_iff (φ : PForm) (v : Nat) :
    v ∈ collectVars φ ↔ φ.occursIn v = true := by
  induction φ with
  | var w => simp [collectVars, PForm.occursIn, eq_comm]
  | bot => simp [collectVars, PForm.occursIn]
  | imp α β ih₁ ih₂ => simp [collectVars, PForm.occursIn, ih₁, ih₂]

private theorem qefStepsValid_maxVarSucc {Φ : PCNF} {base : Nat} {defs : List PForm} :
    ∀ (ss : List QEFStep) (prev : List PForm),
      qefStepsValid Φ base defs prev ss = true →
      (∀ φ ∈ prev, φ.maxVarSucc ≤ base + defs.length) →
      ∀ φ ∈ qefRun prev ss, φ.maxVarSucc ≤ base + defs.length := by
  intro ss
  induction ss with
  | nil => intro prev _ hprev; exact hprev
  | cons s ss ih =>
      intro prev hv hprev φ hφ
      simp only [qefStepsValid, Bool.and_eq_true] at hv
      refine ih (prev ++ [s.formula]) hv.2 (fun ψ hψ => ?_) φ hφ
      rcases List.mem_append.mp hψ with hψ | hψ
      · exact hprev ψ hψ
      · rw [List.mem_singleton.mp hψ]
        cases s with
        | prop gs =>
            simp only [QEFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
            exact hv.1.2
        | univRed u b idx concl =>
            simp only [QEFStep.isValid] at hv
            rcases hidx : prev[idx]? with _ | φ₀ <;> rw [hidx] at hv
            · cases hv.1
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
              have hconcl : concl = pformSubstBool u b φ₀ := hv.1.2
              simp only [QEFStep.formula, hconcl]
              exact Nat.le_trans (maxVarSucc_pformSubstBool_le u b φ₀)
                (hprev φ₀ (List.mem_of_getElem? hidx))

private def simSrc {Φ : PCNF} (π : QEFProof Φ) : List PForm :=
  π.defs ++ π.steps.map QEFStep.formula

private def simImpForms {Φ : PCNF} (π : QEFProof Φ) : List PForm :=
  qratDedup ((simSrc π).flatMap collectImpForms)

private def simDummyVars {Φ : PCNF} (π : QEFProof Φ) : List Nat :=
  qratDedup (((simSrc π).flatMap collectVars).filter fun v =>
    decide (v < π.base ∧ v ∉ prefixVars Φ.qprefix))

private def simRawItems {Φ : PCNF} (π : QEFProof Φ) : List SimItem :=
  ((simDummyVars π).map SimItem.dummyVar) ++ [SimItem.tseitin .bot] ++
    ((simImpForms π).map SimItem.tseitin) ++
    ((List.range π.defs.length).map SimItem.extVar)

private def simDepOf {Φ : PCNF} (π : QEFProof Φ) : SimItem → Nat
  | .dummyVar v => extDepLevel Φ π.base π.defs v
  | .tseitin φ => pformDepLevel (extDepLevel Φ π.base π.defs) φ
  | .extVar j => extDepLevel Φ π.base π.defs (π.base + j)

private def simKeyOf {Φ : PCNF} (π : QEFProof Φ) : SimItem → Nat × Nat × Nat
  | .dummyVar v => (simDepOf π (.dummyVar v), v + 1, 0)
  | .tseitin φ => (simDepOf π (.tseitin φ), φ.maxVarSucc, φ.formSize)
  | .extVar j => (simDepOf π (.extVar j), π.base + j + 1, 0)

private def simVarOf {Φ : PCNF} (π : QEFProof Φ) (impForms : List PForm) : SimItem → Nat
  | .dummyVar v => v
  | .tseitin .bot => π.base + π.defs.length
  | .tseitin (.imp α β) => π.base + π.defs.length + 1 + listIdx (.imp α β) impForms
  | .tseitin (.var _) => π.base + π.defs.length
  | .extVar j => π.base + j

private def simLitOf {Φ : PCNF} (π : QEFProof Φ) (impForms : List PForm) : PForm → QLit
  | .var v => ⟨v, true⟩
  | .bot => ⟨π.base + π.defs.length, true⟩
  | .imp α β => ⟨π.base + π.defs.length + 1 + listIdx (.imp α β) impForms, true⟩

private def simSorted {Φ : PCNF} (π : QEFProof Φ) : List SimItem :=
  sortByKey (simKeyOf π) (simRawItems π)

private def simExtPrefix {Φ : PCNF} (π : QEFProof Φ) : Prefix :=
  interleavePrefix (simDepOf π) (simVarOf π (simImpForms π)) 0 Φ.qprefix (simSorted π)

private theorem simLitOf_var_eq {Φ : PCNF} (π : QEFProof Φ) (impForms : List PForm) (v : Nat) :
    simLitOf π impForms (.var v) = ⟨v, true⟩ := rfl

private theorem pefExtValid_maxVarSucc_getElem : ∀ (base : Nat) (defs : List PForm),
    pefExtValid base defs → ∀ (j : Nat) (hj : j < defs.length),
      (defs[j]'hj).maxVarSucc ≤ base + j
  | _, [], _, _, hj => by cases hj
  | base, D :: rest, ⟨hD, hrest⟩, 0, _ => by simpa using hD
  | base, D :: rest, ⟨_, hrest⟩, j' + 1, hj => by
      have h := pefExtValid_maxVarSucc_getElem (base + 1) rest hrest j' (Nat.lt_of_succ_lt_succ hj)
      simpa only [List.getElem_cons_succ, show base + 1 + j' = base + (j' + 1) by omega] using h

private theorem simSrc_maxVarSucc_le {Φ : PCNF} (π : QEFProof Φ) {φ : PForm}
    (hφ : φ ∈ simSrc π) : φ.maxVarSucc ≤ π.base + π.defs.length := by
  rcases List.mem_append.mp hφ with hφ | hφ
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hφ
    have := pefExtValid_maxVarSucc_getElem π.base π.defs π.extValid j hj
    omega
  · have hrun := qefStepsValid_maxVarSucc π.steps [] π.valid (fun _ h => by cases h)
    rw [qefRun_nil_eq_map] at hrun
    exact hrun φ hφ

private theorem mem_simImpForms_of_isSubForm {Φ : PCNF} (π : QEFProof Φ) {φ α β : PForm}
    (hφ : φ ∈ simSrc π) (hsub : IsSubForm (.imp α β) φ) : (.imp α β) ∈ simImpForms π := by
  rw [simImpForms, mem_qratDedup, List.mem_flatMap]
  exact ⟨φ, hφ, isSubForm_imp_mem_collectImpForms hsub⟩

private theorem simRawItems_nodup_and_var_inj {Φ : PCNF} (π : QEFProof Φ) :
    (simRawItems π).Nodup ∧
    (∀ it ∈ simRawItems π, simVarOf π (simImpForms π) it ∉ prefixVars Φ.qprefix) ∧
    (∀ it₁ ∈ simRawItems π, ∀ it₂ ∈ simRawItems π,
      simVarOf π (simImpForms π) it₁ = simVarOf π (simImpForms π) it₂ → it₁ = it₂) := by
  have hmem_var_bd : ∀ v ∈ prefixVars Φ.qprefix, v < π.base := fun v hv =>
    Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_prefixVars hv) π.base_ge
  have hdummy_prop : ∀ v ∈ simDummyVars π, v < π.base ∧ v ∉ prefixVars Φ.qprefix := by
    intro v hv
    rw [simDummyVars, mem_qratDedup, List.mem_filter, decide_eq_true_eq] at hv
    exact hv.2
  have himp_prop : ∀ ψ ∈ simImpForms π, ∃ α β, ψ = .imp α β := by
    intro ψ hψ
    rw [simImpForms, mem_qratDedup, List.mem_flatMap] at hψ
    obtain ⟨_, _, h2⟩ := hψ
    exact mem_collectImpForms_isImp h2
  have hmem_split : ∀ it ∈ simRawItems π,
      (∃ v ∈ simDummyVars π, it = .dummyVar v) ∨
      it = .tseitin .bot ∨
      (∃ φ ∈ simImpForms π, it = .tseitin φ) ∨
      (∃ j < π.defs.length, it = .extVar j) := by
    intro it hit
    simp only [simRawItems, List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at hit
    rcases hit with ((⟨v, hv, rfl⟩ | rfl) | ⟨φ, hφ, rfl⟩) | ⟨j, hj, rfl⟩
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨φ, hφ, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j, hj, rfl⟩))
  have hnodup : (simRawItems π).Nodup := by
    simp only [simRawItems]
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · exact nodup_map_of_inj (nodup_qratDedup _) fun a _ b _ h => by cases h; rfl
    · exact List.nodup_singleton _
    · intro a ha b hb heq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      rw [List.mem_singleton.mp hb] at heq; cases heq
    · exact nodup_map_of_inj (nodup_qratDedup _) fun a _ b _ h => by cases h; rfl
    · intro a ha b hb heq
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hb
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; cases heq
      · rw [List.mem_singleton.mp ha] at heq
        obtain ⟨α, β, rfl⟩ := himp_prop φ hφ
        cases heq
    · exact nodup_map_of_inj List.nodup_range fun a _ b _ h => by cases h; rfl
    · intro a ha b hb heq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; cases heq
        · rw [List.mem_singleton.mp ha] at heq; cases heq
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; cases heq
  have hdisj : ∀ it ∈ simRawItems π, simVarOf π (simImpForms π) it ∉ prefixVars Φ.qprefix := by
    intro it hit hP
    have hlt := hmem_var_bd _ hP
    rcases hmem_split it hit with ⟨v, hv, rfl⟩ | rfl | ⟨φ, hφ, rfl⟩ | ⟨j, hj, rfl⟩
    · exact (hdummy_prop v hv).2 hP
    · dsimp only [simVarOf] at hlt; omega
    · obtain ⟨α, β, rfl⟩ := himp_prop φ hφ
      dsimp only [simVarOf] at hlt; omega
    · dsimp only [simVarOf] at hlt; omega
  have hinj : ∀ it₁ ∈ simRawItems π, ∀ it₂ ∈ simRawItems π,
      simVarOf π (simImpForms π) it₁ = simVarOf π (simImpForms π) it₂ → it₁ = it₂ := by
    intro it₁ h1 it₂ h2 heq
    rcases hmem_split it₁ h1 with ⟨v₁, hv₁, rfl⟩ | rfl | ⟨φ₁, hφ₁, rfl⟩ | ⟨j₁, hj₁, rfl⟩ <;>
    rcases hmem_split it₂ h2 with ⟨v₂, hv₂, rfl⟩ | rfl | ⟨φ₂, hφ₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩
    · have := (hdummy_prop v₁ hv₁).1; have := (hdummy_prop v₂ hv₂).1
      dsimp only [simVarOf] at heq; subst heq; rfl
    · have := (hdummy_prop v₁ hv₁).1; dsimp only [simVarOf] at heq; omega
    · obtain ⟨α₂, β₂, rfl⟩ := himp_prop φ₂ hφ₂
      have := (hdummy_prop v₁ hv₁).1; dsimp only [simVarOf] at heq; omega
    · have := (hdummy_prop v₁ hv₁).1; dsimp only [simVarOf] at heq; omega
    · have := (hdummy_prop v₂ hv₂).1; dsimp only [simVarOf] at heq; omega
    · rfl
    · obtain ⟨α₂, β₂, rfl⟩ := himp_prop φ₂ hφ₂; dsimp only [simVarOf] at heq; omega
    · dsimp only [simVarOf] at heq; omega
    · obtain ⟨α₁, β₁, rfl⟩ := himp_prop φ₁ hφ₁
      have := (hdummy_prop v₂ hv₂).1; dsimp only [simVarOf] at heq; omega
    · obtain ⟨α₁, β₁, rfl⟩ := himp_prop φ₁ hφ₁; dsimp only [simVarOf] at heq; omega
    · obtain ⟨α₁, β₁, rfl⟩ := himp_prop φ₁ hφ₁
      obtain ⟨α₂, β₂, rfl⟩ := himp_prop φ₂ hφ₂
      dsimp only [simVarOf] at heq
      have hidx : listIdx (PForm.imp α₁ β₁) (simImpForms π) =
          listIdx (PForm.imp α₂ β₂) (simImpForms π) := by omega
      rw [listIdx_inj hφ₁ hφ₂ hidx]
    · obtain ⟨α₁, β₁, rfl⟩ := himp_prop φ₁ hφ₁; dsimp only [simVarOf] at heq; omega
    · have := (hdummy_prop v₂ hv₂).1; dsimp only [simVarOf] at heq; omega
    · dsimp only [simVarOf] at heq; omega
    · obtain ⟨α₂, β₂, rfl⟩ := himp_prop φ₂ hφ₂; dsimp only [simVarOf] at heq; omega
    · dsimp only [simVarOf] at heq; rw [show j₁ = j₂ by omega]
  exact ⟨hnodup, hdisj, hinj⟩

private theorem simSorted_nodup_map {Φ : PCNF} (π : QEFProof Φ) :
    ((simSorted π).map (simVarOf π (simImpForms π))).Nodup := by
  obtain ⟨hnd, _, hinj⟩ := simRawItems_nodup_and_var_inj π
  exact nodup_map_of_inj (nodup_sortByKey (simKeyOf π) hnd) fun a ha b hb =>
    hinj a ((mem_sortByKey (simKeyOf π) a _).mp ha) b ((mem_sortByKey (simKeyOf π) b _).mp hb)

private theorem simSorted_pairwise_dep {Φ : PCNF} (π : QEFProof Φ) :
    (simSorted π).Pairwise fun a b => simDepOf π a ≤ simDepOf π b := by
  refine List.Pairwise.imp (fun {a b} h => ?_) (pairwise_sortByKey (simKeyOf π) (simRawItems π))
  simp only [simKeyLe, decide_eq_true_eq] at h
  have hfst : ∀ x : SimItem, (simKeyOf π x).1 = simDepOf π x := fun x => by
    cases x <;> rfl
  rw [hfst a, hfst b] at h
  omega

private theorem simExtPrefix_ext {Φ : PCNF} (π : QEFProof Φ) :
    isExistPrefixExt Φ.qprefix (simExtPrefix π) = true := by
  obtain ⟨_, hdisj, _⟩ := simRawItems_nodup_and_var_inj π
  exact isExistPrefixExt_interleavePrefix _ _ 0 Φ.qprefix (simSorted π) fun it hit =>
    hdisj it ((mem_sortByKey _ it _).mp hit)

private theorem simExtPrefix_nodup {Φ : PCNF} (π : QEFProof Φ) :
    (prefixVars (simExtPrefix π)).Nodup := by
  obtain ⟨_, hdisj, _⟩ := simRawItems_nodup_and_var_inj π
  exact nodup_interleavePrefix _ _ 0 Φ.qprefix (simSorted π) Φ.wf_prefix
    (simSorted_nodup_map π) fun it hit => hdisj it ((mem_sortByKey _ it _).mp hit)

private theorem quantOf_simExtPrefix_orig {Φ : PCNF} (π : QEFProof Φ) {v : Nat}
    (hv : v ∈ prefixVars Φ.qprefix) :
    quantOf (simExtPrefix π) v = quantOf Φ.qprefix v := by
  obtain ⟨_, hdisj, _⟩ := simRawItems_nodup_and_var_inj π
  exact quantOf_interleavePrefix_orig _ _ 0 Φ.qprefix (simSorted π)
    (fun it hit => hdisj it ((mem_sortByKey _ it _).mp hit)) hv

private theorem quantOf_simExtPrefix_item {Φ : PCNF} (π : QEFProof Φ) {it : SimItem}
    (hit : it ∈ simRawItems π) :
    quantOf (simExtPrefix π) (simVarOf π (simImpForms π) it) = some .exist := by
  obtain ⟨_, hdisj, _⟩ := simRawItems_nodup_and_var_inj π
  exact quantOf_interleavePrefix_item _ _ 0 Φ.qprefix (simSorted π)
    (fun j hj => hdisj j ((mem_sortByKey _ j _).mp hj)) ((mem_sortByKey _ it _).mpr hit)

private def SimOk {Φ : PCNF} (π : QEFProof Φ) (φ : PForm) : Prop :=
  φ.maxVarSucc ≤ π.base + π.defs.length ∧
  (∀ a b, IsSubForm (.imp a b) φ → (.imp a b) ∈ simImpForms π) ∧
  (∀ v, φ.occursIn v = true → v < π.base → v ∉ prefixVars Φ.qprefix → v ∈ simDummyVars π)

private theorem simOk_of_mem_simSrc {Φ : PCNF} (π : QEFProof Φ) {φ : PForm}
    (hφ : φ ∈ simSrc π) : SimOk π φ := by
  refine ⟨simSrc_maxVarSucc_le π hφ, fun a b hsub => mem_simImpForms_of_isSubForm π hφ hsub,
    fun v hocc hlt hnin => ?_⟩
  rw [simDummyVars, mem_qratDedup, List.mem_filter, List.mem_flatMap, decide_eq_true_eq]
  exact ⟨⟨φ, hφ, (mem_collectVars_iff φ v).mpr hocc⟩, hlt, hnin⟩

private theorem occursIn_var_isSubForm {v : Nat} :
    ∀ {ψ : PForm}, ψ.occursIn v = true → IsSubForm (.var v) ψ
  | .var w, hv => by simp [PForm.occursIn] at hv; simp [IsSubForm, hv]
  | .bot, hv => by cases hv
  | .imp a b, hv => by
      simp only [PForm.occursIn, Bool.or_eq_true] at hv
      rcases hv with hv | hv
      · exact Or.inr (Or.inl (occursIn_var_isSubForm hv))
      · exact Or.inr (Or.inr (occursIn_var_isSubForm hv))

private theorem simOk_isSubForm {Φ : PCNF} {π : QEFProof Φ} {ψ φ : PForm}
    (hsub : IsSubForm ψ φ) (h : SimOk π φ) : SimOk π ψ :=
  ⟨Nat.le_trans (isSubForm_maxVarSucc_le hsub) h.1,
   fun a b hab => h.2.1 a b (isSubForm_trans hab hsub),
   fun v hv => h.2.2 v (isSubForm_occursIn (isSubForm_trans (occursIn_var_isSubForm hv) hsub))⟩

private theorem simOk_of_mem_simImpForms {Φ : PCNF} (π : QEFProof Φ) {ψ : PForm}
    (hψ : ψ ∈ simImpForms π) : SimOk π ψ := by
  rw [simImpForms, mem_qratDedup, List.mem_flatMap] at hψ
  obtain ⟨φ, hφ, hsub⟩ := hψ
  exact simOk_isSubForm (collectImpForms_mem_isSubForm hsub) (simOk_of_mem_simSrc π hφ)

private theorem levelOf_simExtPrefix_lt_item {Φ : PCNF} (π : QEFProof Φ) {φ : PForm}
    (hφ : SimOk π φ) {it : SimItem} (hit : it ∈ simRawItems π)
    (hlt : simKeyLt (pformDepLevel (extDepLevel Φ π.base π.defs) φ, φ.maxVarSucc, φ.formSize)
      (simKeyOf π it)) :
    levelOf (simExtPrefix π) (simLitOf π (simImpForms π) φ).var <
      levelOf (simExtPrefix π) (simVarOf π (simImpForms π) it) := by
  obtain ⟨_, hdisj, _⟩ := simRawItems_nodup_and_var_inj π
  have hds : ∀ j ∈ simSorted π, simVarOf π (simImpForms π) j ∉ prefixVars Φ.qprefix :=
    fun j hj => hdisj j ((mem_sortByKey _ j _).mp hj)
  have hndS := simSorted_nodup_map π
  have hitS : it ∈ simSorted π := (mem_sortByKey _ it _).mpr hit
  have hitem_lt : ∀ it₀ ∈ simRawItems π,
      simKeyLt (simKeyOf π it₀) (simKeyOf π it) →
      levelOf (simExtPrefix π) (simVarOf π (simImpForms π) it₀) <
        levelOf (simExtPrefix π) (simVarOf π (simImpForms π) it) := by
    intro it₀ hit₀ hk₀
    have hit₀S : it₀ ∈ simSorted π := (mem_sortByKey _ it₀ _).mpr hit₀
    have hne : it₀ ≠ it := fun h => by
      subst h; simp only [simKeyLt] at hk₀; omega
    have hidx := listIdx_lt_of_pairwise (pairwise_sortByKey (simKeyOf π) (simRawItems π))
      hit₀S hitS hne (by simp [simKeyLt_not_le hk₀])
    exact levelOf_interleavePrefix_items _ _ 0 Φ.qprefix (simSorted π) hndS hds hit₀S hitS hidx
  cases φ with
  | var v =>
      dsimp only [simLitOf]
      have hv_lt : v < π.base + π.defs.length := Nat.lt_of_lt_of_le (by simp [PForm.maxVarSucc]) hφ.1
      by_cases hvb : v < π.base
      · by_cases hvP : v ∈ prefixVars Φ.qprefix
        · have hext : extDepLevel Φ π.base π.defs v = levelOf Φ.qprefix v + 1 :=
            extDepLevel_lt_base Φ π.base π.defs hvb
          have hdep : 0 + levelOf Φ.qprefix v < simDepOf π it := by
            simp only [pformDepLevel, hext] at hlt
            simp only [simKeyLt] at hlt
            have h1 : (simKeyOf π it).1 = simDepOf π it := by cases it <;> rfl
            rw [h1] at hlt
            rcases hlt with h | ⟨h, _⟩ <;> omega
          exact levelOf_interleavePrefix_orig_before_item _ _ 0 Φ.qprefix (simSorted π) hndS hds
            hvP hitS hdep
        · have hdv : v ∈ simDummyVars π := hφ.2.2 v (by simp [PForm.occursIn]) hvb hvP
          have hmem : SimItem.dummyVar v ∈ simRawItems π := by
            simp only [simRawItems, List.mem_append, List.mem_map]
            exact Or.inl (Or.inl (Or.inl ⟨v, hdv, rfl⟩))
          refine hitem_lt (.dummyVar v) hmem ?_
          simp only [simKeyOf, simDepOf, pformDepLevel, PForm.maxVarSucc, PForm.formSize, simKeyLt] at hlt ⊢
          rcases hlt with h | ⟨h1, h2 | ⟨h2, h3⟩⟩
          · exact Or.inl h
          · exact Or.inr ⟨h1, Or.inl h2⟩
          · exact Or.inr ⟨h1, Or.inr ⟨h2, by omega⟩⟩
      · have hj : v - π.base < π.defs.length := by omega
        have hmem : SimItem.extVar (v - π.base) ∈ simRawItems π := by
          simp only [simRawItems, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inr ⟨v - π.base, hj, rfl⟩
        have hveq : simVarOf π (simImpForms π) (.extVar (v - π.base)) = v := by
          dsimp only [simVarOf]; omega
        rw [← hveq]
        refine hitem_lt (.extVar (v - π.base)) hmem ?_
        simp only [simKeyOf, simDepOf, pformDepLevel, PForm.maxVarSucc, PForm.formSize, simKeyLt,
          show π.base + (v - π.base) = v from by omega] at hlt ⊢
        rcases hlt with h | ⟨h1, h2 | ⟨h2, h3⟩⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, Or.inl h2⟩
        · exact Or.inr ⟨h1, Or.inr ⟨h2, by omega⟩⟩
  | bot =>
      have hmem : SimItem.tseitin .bot ∈ simRawItems π := by
        simp only [simRawItems, List.mem_append, List.mem_singleton]
        exact Or.inl (Or.inl (Or.inr trivial))
      exact hitem_lt (.tseitin .bot) hmem hlt
  | imp α β =>
      have hmem_imp : PForm.imp α β ∈ simImpForms π := hφ.2.1 α β (Or.inl rfl)
      have hmem : SimItem.tseitin (.imp α β) ∈ simRawItems π := by
        simp only [simRawItems, List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨.imp α β, hmem_imp, rfl⟩)
      exact hitem_lt (.tseitin (.imp α β)) hmem hlt

private theorem levelOf_simExtPrefix_univRed {Φ : PCNF} (π : QEFProof Φ) {u : Nat} {b : Bool}
    {φ₀ : PForm} (hu : quantOf Φ.qprefix u = some .univ)
    (halw : pformVarsAllowed u (extDepLevel Φ π.base π.defs) (levelOf Φ.qprefix u) φ₀ = true)
    (hc : SimOk π (pformSubstBool u b φ₀)) :
    (simLitOf π (simImpForms π) (pformSubstBool u b φ₀)).var ≠ u ∧
    levelOf (simExtPrefix π) (simLitOf π (simImpForms π) (pformSubstBool u b φ₀)).var <
      levelOf (simExtPrefix π) u := by
  obtain ⟨_, hdisj, _⟩ := simRawItems_nodup_and_var_inj π
  have hds : ∀ j ∈ simSorted π, simVarOf π (simImpForms π) j ∉ prefixVars Φ.qprefix :=
    fun j hj => hdisj j ((mem_sortByKey _ j _).mp hj)
  have huP : u ∈ prefixVars Φ.qprefix := mem_vars_of_quantOf_eq_some hu
  have hu_lt_base : u < π.base := Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_prefixVars huP) π.base_ge
  have hpw := simSorted_pairwise_dep π
  have hno_u : (pformSubstBool u b φ₀).occursIn u = false := occursIn_pformSubstBool_self u b φ₀
  have hdep_vars : ∀ w, (pformSubstBool u b φ₀).occursIn w = true →
      extDepLevel Φ π.base π.defs w ≤ levelOf Φ.qprefix u := by
    intro w hw
    have hne : w ≠ u := fun heq => by rw [heq, hno_u] at hw; cases hw
    have hw0 : φ₀.occursIn w = true := by rwa [← occursIn_pformSubstBool_of_ne hne b φ₀]
    rcases (pformVarsAllowed_iff u _ _ φ₀).mp halw w hw0 with heq | hlt
    · exact absurd heq hne
    · omega
  cases hconcl : pformSubstBool u b φ₀ with
  | var w =>
      rw [hconcl] at hc hdep_vars
      have hne : w ≠ u := by
        intro heq; subst heq; rw [hconcl] at hno_u; simp [PForm.occursIn] at hno_u
      have hw_dep : extDepLevel Φ π.base π.defs w ≤ levelOf Φ.qprefix u :=
        hdep_vars w (by simp [PForm.occursIn])
      refine ⟨hne, ?_⟩
      by_cases hwb : w < π.base
      · have hlv : levelOf Φ.qprefix w < levelOf Φ.qprefix u := by
          rw [extDepLevel_lt_base Φ π.base π.defs hwb] at hw_dep; omega
        have hwP : w ∈ prefixVars Φ.qprefix :=
          levelOf_lt_length_iff_mem_vars.mp (Nat.lt_trans hlv (levelOf_lt_length_iff_mem_vars.mpr huP))
        exact levelOf_interleavePrefix_orig_orig _ _ 0 Φ.qprefix (simSorted π) hds hwP huP hlv
      · have hw_lt : w < π.base + π.defs.length := Nat.lt_of_lt_of_le (by simp [PForm.maxVarSucc]) hc.1
        have hmem : SimItem.extVar (w - π.base) ∈ simRawItems π := by
          simp only [simRawItems, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inr ⟨w - π.base, by omega, rfl⟩
        have hveq : simVarOf π (simImpForms π) (.extVar (w - π.base)) = w := by
          dsimp only [simVarOf]; omega
        show levelOf (simExtPrefix π) (simLitOf π (simImpForms π) (.var w)).var <
          levelOf (simExtPrefix π) u
        rw [simLitOf, ← hveq]
        exact levelOf_interleavePrefix_item_before_orig _ _ 0 Φ.qprefix (simSorted π) hpw hds
          ((mem_sortByKey _ _ _).mpr hmem) huP
          (by simpa [simDepOf, show π.base + (w - π.base) = w by omega] using hw_dep)
  | bot =>
      have hmem : SimItem.tseitin .bot ∈ simRawItems π := by
        simp only [simRawItems, List.mem_append, List.mem_singleton]
        exact Or.inl (Or.inl (Or.inr trivial))
      refine ⟨by dsimp only [simLitOf]; omega, ?_⟩
      show levelOf (simExtPrefix π) (simLitOf π (simImpForms π) .bot).var <
        levelOf (simExtPrefix π) u
      exact levelOf_interleavePrefix_item_before_orig _ _ 0 Φ.qprefix (simSorted π) hpw hds
        ((mem_sortByKey _ _ _).mpr hmem) huP (by simp [simDepOf, pformDepLevel])
  | imp α β =>
      rw [hconcl] at hc hdep_vars
      have hmem_imp : PForm.imp α β ∈ simImpForms π := hc.2.1 α β (Or.inl rfl)
      have hmem : SimItem.tseitin (.imp α β) ∈ simRawItems π := by
        simp only [simRawItems, List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨.imp α β, hmem_imp, rfl⟩)
      have hdep_imp : pformDepLevel (extDepLevel Φ π.base π.defs) (.imp α β) ≤ levelOf Φ.qprefix u :=
        (pformDepLevel_le_iff _ _ _).mpr hdep_vars
      refine ⟨by dsimp only [simLitOf]; omega, ?_⟩
      show levelOf (simExtPrefix π) (simLitOf π (simImpForms π) (.imp α β)).var <
        levelOf (simExtPrefix π) u
      exact levelOf_interleavePrefix_item_before_orig _ _ 0 Φ.qprefix (simSorted π) hpw hds
        ((mem_sortByKey _ _ _).mpr hmem) huP (by simpa [simDepOf] using hdep_imp)

private def itemDefSteps {Φ : PCNF} (π : QEFProof Φ) (impForms : List PForm) : SimItem → List QRATStep
  | .dummyVar _ => []
  | .tseitin .bot => [.qratAdd [qlitNeg (simLitOf π impForms .bot)] (qlitNeg (simLitOf π impForms .bot)) []]
  | .tseitin (.imp α β) => extImpSteps (simLitOf π impForms α) (simLitOf π impForms β)
      (simVarOf π impForms (.tseitin (.imp α β)))
  | .tseitin (.var _) => []
  | .extVar j =>
      match π.defs[j]? with
      | some D => extEqSteps (simLitOf π impForms D) (π.base + j)
      | none => []

private theorem itemDefSteps_length_le {Φ : PCNF} (π : QEFProof Φ) (impForms : List PForm)
    (it : SimItem) : (itemDefSteps π impForms it).length ≤ 3 := by
  cases it with
  | dummyVar _ => simp [itemDefSteps]
  | tseitin φ => cases φ <;> simp [itemDefSteps, extImpSteps]
  | extVar j =>
      dsimp only [itemDefSteps]
      cases π.defs[j]? <;> simp [extEqSteps]

private def PhaseBHas {Φ : PCNF} (π : QEFProof Φ) (F : List QClause) : SimItem → Prop
  | .dummyVar _ => True
  | .tseitin .bot => [qlitNeg (simLitOf π (simImpForms π) .bot)] ∈ F
  | .tseitin (.imp α β) => ∀ c ∈ extImpClauses (simLitOf π (simImpForms π) α)
      (simLitOf π (simImpForms π) β) (simVarOf π (simImpForms π) (.tseitin (.imp α β))), c ∈ F
  | .tseitin (.var _) => True
  | .extVar j => ∀ D, π.defs[j]? = some D →
      ∀ c ∈ extEqClauses (simLitOf π (simImpForms π) D) (π.base + j), c ∈ F

private theorem PhaseBHas.mono {Φ : PCNF} {π : QEFProof Φ} {F₁ F₂ : List QClause}
    (hsub : ∀ c ∈ F₁, c ∈ F₂) {it : SimItem} (h : PhaseBHas π F₁ it) : PhaseBHas π F₂ it := by
  cases it with
  | dummyVar _ => trivial
  | tseitin φ =>
      cases φ with
      | var _ => trivial
      | bot => exact hsub _ h
      | imp _ _ => exact fun c hc => hsub c (h c hc)
  | extVar _ => exact fun D hD c hc => hsub c (h D hD c hc)

private theorem simLitOf_var_mem_or_lt {Φ : PCNF} (π : QEFProof Φ) {φ : PForm} (hφ : SimOk π φ)
    {it : SimItem} {ts : List SimItem}
    (hpw : (it :: ts).Pairwise fun a b => simKeyLe (simKeyOf π a) (simKeyOf π b) = true)
    (hlt : simKeyLt (pformDepLevel (extDepLevel Φ π.base π.defs) φ, φ.maxVarSucc, φ.formSize)
      (simKeyOf π it)) :
    (simLitOf π (simImpForms π) φ).var ∈ prefixVars Φ.qprefix ∨
      ∃ p ∈ simRawItems π, p ∉ (it :: ts) ∧
        (simLitOf π (simImpForms π) φ).var = simVarOf π (simImpForms π) p := by
  have hnot : ∀ p ∈ simRawItems π, simKeyLt (simKeyOf π p) (simKeyOf π it) → p ∉ (it :: ts) := by
    intro p _ hkp hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · simp only [simKeyLt] at hkp; omega
    · have hle := (List.pairwise_cons.mp hpw).1 p hm'
      have hbad := simKeyLt_not_le hkp
      rw [hle] at hbad; cases hbad
  cases φ with
  | var v =>
      dsimp only [simLitOf]
      have hv_lt : v < π.base + π.defs.length := Nat.lt_of_lt_of_le (by simp [PForm.maxVarSucc]) hφ.1
      by_cases hvb : v < π.base
      · by_cases hvP : v ∈ prefixVars Φ.qprefix
        · exact Or.inl hvP
        · have hdv : v ∈ simDummyVars π := hφ.2.2 v (by simp [PForm.occursIn]) hvb hvP
          have hmem : SimItem.dummyVar v ∈ simRawItems π := by
            simp only [simRawItems, List.mem_append, List.mem_map]
            exact Or.inl (Or.inl (Or.inl ⟨v, hdv, rfl⟩))
          refine Or.inr ⟨.dummyVar v, hmem, hnot _ hmem ?_, rfl⟩
          simp only [simKeyOf, simDepOf, pformDepLevel, PForm.maxVarSucc, PForm.formSize, simKeyLt] at hlt ⊢
          rcases hlt with h | ⟨h1, h2 | ⟨h2, h3⟩⟩
          · exact Or.inl h
          · exact Or.inr ⟨h1, Or.inl h2⟩
          · exact Or.inr ⟨h1, Or.inr ⟨h2, by omega⟩⟩
      · have hj : v - π.base < π.defs.length := by omega
        have hmem : SimItem.extVar (v - π.base) ∈ simRawItems π := by
          simp only [simRawItems, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inr ⟨v - π.base, hj, rfl⟩
        refine Or.inr ⟨.extVar (v - π.base), hmem, hnot _ hmem ?_, ?_⟩
        · simp only [simKeyOf, simDepOf, pformDepLevel, PForm.maxVarSucc, PForm.formSize, simKeyLt,
            show π.base + (v - π.base) = v from by omega] at hlt ⊢
          rcases hlt with h | ⟨h1, h2 | ⟨h2, h3⟩⟩
          · exact Or.inl h
          · exact Or.inr ⟨h1, Or.inl h2⟩
          · exact Or.inr ⟨h1, Or.inr ⟨h2, by omega⟩⟩
        · dsimp only [simVarOf]; omega
  | bot =>
      have hmem : SimItem.tseitin .bot ∈ simRawItems π := by
        simp only [simRawItems, List.mem_append, List.mem_singleton]
        exact Or.inl (Or.inl (Or.inr trivial))
      exact Or.inr ⟨.tseitin .bot, hmem, hnot _ hmem hlt, rfl⟩
  | imp α β =>
      have hmem : SimItem.tseitin (.imp α β) ∈ simRawItems π := by
        simp only [simRawItems, List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨.imp α β, hφ.2.1 α β (Or.inl rfl), rfl⟩)
      exact Or.inr ⟨.tseitin (.imp α β), hmem, hnot _ hmem hlt, rfl⟩

private theorem run_itemDefSteps {Φ : PCNF} (π : QEFProof Φ) :
    ∀ (ts : List SimItem) (F : List QClause),
      ts.Nodup → (ts.Pairwise fun a b => simKeyLe (simKeyOf π a) (simKeyOf π b) = true) →
      (∀ it ∈ ts, it ∈ simRawItems π) →
      (∀ D ∈ F, ∀ k ∈ D, k.var ∈ prefixVars Φ.qprefix ∨
        ∃ p ∈ simRawItems π, p ∉ ts ∧ k.var = simVarOf π (simImpForms π) p) →
      ∃ F', runQRAT (simExtPrefix π) F (ts.flatMap (itemDefSteps π (simImpForms π))) = some F' ∧
        (∀ c ∈ F, c ∈ F') ∧ (∀ it ∈ ts, PhaseBHas π F' it) := by
  intro ts
  induction ts with
  | nil => intro F _ _ _ _; exact ⟨F, rfl, fun _ h => h, fun _ h => by cases h⟩
  | cons it ts ih =>
      intro F hnd hpw hsub hvars
      obtain ⟨hit_nd, hts_nd⟩ := List.nodup_cons.mp hnd
      have hpw_ts := (List.pairwise_cons.mp hpw).2
      have hsub_ts : ∀ x ∈ ts, x ∈ simRawItems π := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      have hit_raw : it ∈ simRawItems π := hsub it List.mem_cons_self
      obtain ⟨_, hdisj, hinj⟩ := simRawItems_nodup_and_var_inj π
      have hfresh : ∀ D ∈ F, ∀ k ∈ D, k.var ≠ simVarOf π (simImpForms π) it := by
        intro D hD k hk heq
        rcases hvars D hD k hk with hP | ⟨p, hp, hpn, hpv⟩
        · exact hdisj it hit_raw (heq ▸ hP)
        · have := hinj p hp it hit_raw (hpv.symm.trans heq)
          exact hpn (this ▸ List.mem_cons_self)
      have hquant : quantOf (simExtPrefix π) (simVarOf π (simImpForms π) it) = some .exist :=
        quantOf_simExtPrefix_item π hit_raw
      have hstep : ∃ F₁, runQRAT (simExtPrefix π) F (itemDefSteps π (simImpForms π) it) = some F₁ ∧
          (∀ c ∈ F, c ∈ F₁) ∧ PhaseBHas π F₁ it ∧
          (∀ D ∈ F₁, ∀ k ∈ D, k.var ∈ prefixVars Φ.qprefix ∨
            ∃ p ∈ simRawItems π, p ∉ ts ∧ k.var = simVarOf π (simImpForms π) p) := by
        cases it with
        | dummyVar v =>
            exact ⟨F, rfl, fun _ h => h, trivial, fun D hD k hk =>
              (hvars D hD k hk).imp id fun ⟨p, hp, hpn, hpv⟩ =>
                ⟨p, hp, fun hm => hpn (List.mem_cons_of_mem _ hm), hpv⟩⟩
        | tseitin φ =>
            cases φ with
            | var _ =>
                exact ⟨F, rfl, fun _ h => h, trivial, fun D hD k hk =>
                  (hvars D hD k hk).imp id fun ⟨p, hp, hpn, hpv⟩ =>
                    ⟨p, hp, fun hm => hpn (List.mem_cons_of_mem _ hm), hpv⟩⟩
            | bot =>
                have hap := apply_qratAdd_of_taut (P := simExtPrefix π)
                  (C := [qlitNeg (simLitOf π (simImpForms π) .bot)])
                  (l := qlitNeg (simLitOf π (simImpForms π) .bot))
                  hquant List.mem_cons_self fun D hD hzD =>
                    (hfresh D hD (qlitNeg (qlitNeg (simLitOf π (simImpForms π) .bot))) hzD rfl).elim
                refine ⟨F ++ [[qlitNeg (simLitOf π (simImpForms π) .bot)]],
                  runQRAT_singleton hap, fun _ hc => List.mem_append_left _ hc,
                  List.mem_append_right _ List.mem_cons_self, fun D hD k hk => ?_⟩
                rcases List.mem_append.mp hD with hD | hD
                · exact (hvars D hD k hk).imp id fun ⟨p, hp, hpn, hpv⟩ =>
                    ⟨p, hp, fun hm => hpn (List.mem_cons_of_mem _ hm), hpv⟩
                · rw [List.mem_singleton.mp hD] at hk
                  rw [List.mem_singleton.mp hk]
                  exact Or.inr ⟨.tseitin .bot, hit_raw, hit_nd, rfl⟩
            | imp α β =>
                have himp_mem : PForm.imp α β ∈ simImpForms π := by
                  simp only [simRawItems, List.mem_append, List.mem_map, List.mem_singleton] at hit_raw
                  rcases hit_raw with ((⟨_, _, h⟩ | h) | ⟨ψ, hψ, h⟩) | ⟨_, _, h⟩
                  · cases h
                  · cases h
                  · cases h; exact hψ
                  · cases h
                have hok_imp := simOk_of_mem_simImpForms π himp_mem
                have hok_a := simOk_isSubForm (ψ := α) (φ := .imp α β)
                  (Or.inr (Or.inl (isSubForm_refl α))) hok_imp
                have hok_b := simOk_isSubForm (ψ := β) (φ := .imp α β)
                  (Or.inr (Or.inr (isSubForm_refl β))) hok_imp
                have hlt_a : simKeyLt (pformDepLevel (extDepLevel Φ π.base π.defs) α,
                    α.maxVarSucc, α.formSize) (simKeyOf π (.tseitin (.imp α β))) := by
                  simp only [simKeyLt, simKeyOf, simDepOf, pformDepLevel, PForm.maxVarSucc, PForm.formSize]
                  omega
                have hlt_b : simKeyLt (pformDepLevel (extDepLevel Φ π.base π.defs) β,
                    β.maxVarSucc, β.formSize) (simKeyOf π (.tseitin (.imp α β))) := by
                  simp only [simKeyLt, simKeyOf, simDepOf, pformDepLevel, PForm.maxVarSucc, PForm.formSize]
                  omega
                have hla := levelOf_simExtPrefix_lt_item π hok_a hit_raw hlt_a
                have hlb := levelOf_simExtPrefix_lt_item π hok_b hit_raw hlt_b
                have hrun := qrat_extension_imp (P := simExtPrefix π) hquant hfresh hla hlb
                have hma := simLitOf_var_mem_or_lt π hok_a hpw hlt_a
                have hmb := simLitOf_var_mem_or_lt π hok_b hpw hlt_b
                refine ⟨_, hrun, fun _ hc => List.mem_append_left _ hc,
                  fun _ hc => List.mem_append_right _ hc, fun D hD k hk => ?_⟩
                rcases List.mem_append.mp hD with hD | hD
                · exact (hvars D hD k hk).imp id fun ⟨p, hp, hpn, hpv⟩ =>
                    ⟨p, hp, fun hm => hpn (List.mem_cons_of_mem _ hm), hpv⟩
                · have hk' : k.var = simVarOf π (simImpForms π) (.tseitin (.imp α β)) ∨
                      k.var = (simLitOf π (simImpForms π) α).var ∨
                      k.var = (simLitOf π (simImpForms π) β).var := by
                    simp only [extImpClauses, List.mem_cons, List.not_mem_nil, or_false] at hD
                    rcases hD with rfl | rfl | rfl <;>
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;>
                      rcases hk with rfl | rfl | rfl <;> simp [qlitNeg_var]
                  rcases hk' with hk' | hk' | hk'
                  · exact Or.inr ⟨.tseitin (.imp α β), hit_raw, hit_nd, hk'⟩
                  · rw [hk']; exact hma.imp id fun ⟨p, hp, hpn, hpv⟩ =>
                      ⟨p, hp, fun hm => hpn (List.mem_cons_of_mem _ hm), hpv⟩
                  · rw [hk']; exact hmb.imp id fun ⟨p, hp, hpn, hpv⟩ =>
                      ⟨p, hp, fun hm => hpn (List.mem_cons_of_mem _ hm), hpv⟩
        | extVar j =>
            have hj_lt : j < π.defs.length := by
              simp only [simRawItems, List.mem_append, List.mem_map, List.mem_singleton,
                List.mem_range] at hit_raw
              rcases hit_raw with ((⟨_, _, h⟩ | h) | ⟨_, _, h⟩) | ⟨j', hj', h⟩
              · cases h
              · cases h
              · cases h
              · cases h; exact hj'
            have hD_get : π.defs[j]? = some (π.defs[j]'hj_lt) := List.getElem?_eq_getElem hj_lt
            have hD_mem : π.defs[j]'hj_lt ∈ simSrc π := List.mem_append_left _ (List.getElem_mem hj_lt)
            have hokD := simOk_of_mem_simSrc π hD_mem
            have hltD : simKeyLt (pformDepLevel (extDepLevel Φ π.base π.defs) (π.defs[j]'hj_lt),
                (π.defs[j]'hj_lt).maxVarSucc, (π.defs[j]'hj_lt).formSize) (simKeyOf π (.extVar j)) := by
              have hdep := (extDepLevel_ext_eq Φ π.base π.defs π.extValid j hj_lt).symm
              have hmax := pefExtValid_maxVarSucc_getElem π.base π.defs π.extValid j hj_lt
              simp only [simKeyOf, simDepOf, simKeyLt]
              exact Or.inr ⟨hdep, Or.inl (by omega)⟩
            have hlD := levelOf_simExtPrefix_lt_item π hokD hit_raw hltD
            have hmD := simLitOf_var_mem_or_lt π hokD hpw hltD
            have hrun := qrat_extension_eq (P := simExtPrefix π) hquant hfresh hlD
            refine ⟨_, by rw [itemDefSteps, hD_get]; exact hrun,
              fun _ hc => List.mem_append_left _ hc, ?_, fun D hD k hk => ?_⟩
            · intro D' hD' c hc
              rw [hD_get] at hD'; cases hD'; exact List.mem_append_right _ hc
            · rcases List.mem_append.mp hD with hD | hD
              · exact (hvars D hD k hk).imp id fun ⟨p, hp, hpn, hpv⟩ =>
                  ⟨p, hp, fun hm => hpn (List.mem_cons_of_mem _ hm), hpv⟩
              · simp only [extEqClauses, List.mem_cons, List.not_mem_nil, or_false] at hD
                rcases hD with rfl | rfl <;>
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;>
                  rcases hk with rfl | rfl
                · exact hmD.imp id fun ⟨p, hp, hpn, hpv⟩ =>
                    ⟨p, hp, fun hm => hpn (List.mem_cons_of_mem _ hm), hpv⟩
                · exact Or.inr ⟨.extVar j, hit_raw, hit_nd, rfl⟩
                · rw [qlitNeg_var]
                  exact hmD.imp id fun ⟨p, hp, hpn, hpv⟩ =>
                    ⟨p, hp, fun hm => hpn (List.mem_cons_of_mem _ hm), hpv⟩
                · exact Or.inr ⟨.extVar j, hit_raw, hit_nd, rfl⟩
      obtain ⟨F₁, hr1, hmono1, hhas1, hvars1⟩ := hstep
      obtain ⟨F₂, hr2, hmono2, hhas2⟩ := ih F₁ hts_nd hpw_ts hsub_ts hvars1
      refine ⟨F₂, ?_, fun c hc => hmono2 _ (hmono1 _ hc), fun x hx => ?_⟩
      · rw [List.flatMap_cons, runQRAT_append, hr1, Option.bind_some, hr2]
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact hhas1.mono hmono2
        · exact hhas2 x hx'

private theorem insertByKey_length {α : Type} (key : α → Nat × Nat × Nat) (x : α) (xs : List α) :
    (insertByKey key x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih => dsimp only [insertByKey]; cases simKeyLe (key x) (key y) <;> simp [ih]

private theorem sortByKey_length {α : Type} (key : α → Nat × Nat × Nat) (xs : List α) :
    (sortByKey key xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortByKey, insertByKey_length, ih]

private theorem flatMap_length_le {α β : Type} (f : α → List β) (g : α → Nat)
    (h : ∀ x, (f x).length ≤ g x) : ∀ xs : List α, (xs.flatMap f).length ≤ (xs.map g).sum
  | [] => Nat.le_refl 0
  | x :: xs => by
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h x) (flatMap_length_le f g h xs)

private theorem pefExtHyps_size_ge : ∀ (b : Nat) (ds : List PForm),
    PForm.listFormSize ds + ds.length ≤ PForm.listFormSize (pefExtHyps b ds)
  | _, [] => Nat.le_refl 0
  | b, D :: ds => by
      have ih := pefExtHyps_size_ge (b + 1) ds
      simp only [pefExtHyps, PForm.listFormSize, List.map_cons, List.sum_cons, PForm.formSize_iff,
        PForm.formSize, List.length_cons] at ih ⊢
      omega

private theorem hasImpDefs_mono {F₁ F₂ : List QClause} {litOf : PForm → QLit}
    (hsub : ∀ c ∈ F₁, c ∈ F₂) : ∀ {φ : PForm}, HasImpDefs F₁ litOf φ → HasImpDefs F₂ litOf φ
  | .var _, _ => trivial
  | .bot, _ => trivial
  | .imp _ _, ⟨h1, h2, h3, ha, hb⟩ => ⟨hsub _ h1, hsub _ h2, hsub _ h3, hasImpDefs_mono hsub ha,
      hasImpDefs_mono hsub hb⟩

private theorem hasImpDefs_of_phaseB {Φ : PCNF} {π : QEFProof Φ} {F : List QClause}
    (hB : ∀ it ∈ simSorted π, PhaseBHas π F it) :
    ∀ {φ : PForm}, SimOk π φ → HasImpDefs F (simLitOf π (simImpForms π)) φ := by
  intro φ
  induction φ with
  | var _ => intro _; trivial
  | bot => intro _; trivial
  | imp α β ih₁ ih₂ =>
      intro hok
      have himp : PForm.imp α β ∈ simImpForms π := hok.2.1 α β (Or.inl rfl)
      have hmem : SimItem.tseitin (.imp α β) ∈ simRawItems π := by
        simp only [simRawItems, List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨_, himp, rfl⟩)
      have hcl := hB (.tseitin (.imp α β)) ((mem_sortByKey _ _ _).mpr hmem)
      simp only [PhaseBHas, extImpClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
      have hc1 : [simLitOf π (simImpForms π) (.imp α β), simLitOf π (simImpForms π) α] ∈ F :=
        hcl _ (Or.inl rfl)
      have hc2 : [simLitOf π (simImpForms π) (.imp α β),
          qlitNeg (simLitOf π (simImpForms π) β)] ∈ F :=
        hcl _ (Or.inr (Or.inl rfl))
      have hql : qlitNeg (simLitOf π (simImpForms π) (.imp α β)) =
          ⟨simVarOf π (simImpForms π) (.tseitin (.imp α β)), false⟩ := rfl
      have hc3 : [qlitNeg (simLitOf π (simImpForms π) (.imp α β)),
          qlitNeg (simLitOf π (simImpForms π) α), simLitOf π (simImpForms π) β] ∈ F := by
        rw [hql]; exact hcl _ (Or.inr (Or.inr rfl))
      exact ⟨hc1, hc2, hc3,
        ih₁ (simOk_isSubForm (ψ := α) (φ := .imp α β) (Or.inr (Or.inl (isSubForm_refl α))) hok),
        ih₂ (simOk_isSubForm (ψ := β) (φ := .imp α β) (Or.inr (Or.inr (isSubForm_refl β))) hok)⟩

private theorem simOk_pformSubstBool {Φ : PCNF} {π : QEFProof Φ} {u : Nat} {b : Bool} {ψ φ₀ : PForm}
    (hsub : IsSubForm ψ φ₀) (hc : SimOk π (pformSubstBool u b φ₀)) :
    SimOk π (pformSubstBool u b ψ) :=
  ⟨Nat.le_trans (isSubForm_maxVarSucc_le (isSubForm_pformSubstBool u b hsub (isSubForm_refl _))) hc.1,
   fun a c hac => hc.2.1 a c (isSubForm_pformSubstBool u b hsub hac),
   fun v hv => hc.2.2 v (isSubForm_occursIn (isSubForm_pformSubstBool u b hsub (occursIn_var_isSubForm hv)))⟩

private def simBridgeSteps {Φ : PCNF} (π : QEFProof Φ) (impForms : List PForm)
    (u : Nat) (b : Bool) : PForm → List QRATStep
  | .bot =>
      [ .atAdd [⟨u, !b⟩, qlitNeg (simLitOf π impForms .bot), simLitOf π impForms .bot] []
      , .atAdd [⟨u, !b⟩, simLitOf π impForms .bot, qlitNeg (simLitOf π impForms .bot)] [] ]
  | .var w =>
      if w = u then
        if b then
          [ .atAdd [simLitOf π impForms PForm.top]
              [[qlitNeg (simLitOf π impForms .bot)], [simLitOf π impForms PForm.top, simLitOf π impForms .bot]]
          , .atAdd [⟨u, false⟩, qlitNeg (simLitOf π impForms (.var u)), simLitOf π impForms PForm.top]
              [[simLitOf π impForms PForm.top]]
          , .atAdd [⟨u, false⟩, simLitOf π impForms (.var u), qlitNeg (simLitOf π impForms PForm.top)] [] ]
        else
          [ .atAdd [⟨u, true⟩, qlitNeg (simLitOf π impForms (.var u)), simLitOf π impForms .bot] []
          , .atAdd [⟨u, true⟩, simLitOf π impForms (.var u), qlitNeg (simLitOf π impForms .bot)]
              [[qlitNeg (simLitOf π impForms .bot)]] ]
      else
        [ .atAdd [⟨u, !b⟩, qlitNeg (simLitOf π impForms (.var w)), simLitOf π impForms (.var w)] []
        , .atAdd [⟨u, !b⟩, simLitOf π impForms (.var w), qlitNeg (simLitOf π impForms (.var w))] [] ]
  | .imp α β =>
      let α' := pformSubstBool u b α; let β' := pformSubstBool u b β
      simBridgeSteps π impForms u b α ++ simBridgeSteps π impForms u b β ++
        [ .atAdd [⟨u, !b⟩, qlitNeg (simLitOf π impForms (.imp α β)), simLitOf π impForms (.imp α' β')]
            [ [simLitOf π impForms (.imp α' β'), simLitOf π impForms α'],
              [⟨u, !b⟩, simLitOf π impForms α, qlitNeg (simLitOf π impForms α')],
              [qlitNeg (simLitOf π impForms (.imp α β)), qlitNeg (simLitOf π impForms α), simLitOf π impForms β],
              [⟨u, !b⟩, qlitNeg (simLitOf π impForms β), simLitOf π impForms β'],
              [simLitOf π impForms (.imp α' β'), qlitNeg (simLitOf π impForms β')] ]
        , .atAdd [⟨u, !b⟩, simLitOf π impForms (.imp α β), qlitNeg (simLitOf π impForms (.imp α' β'))]
            [ [simLitOf π impForms (.imp α β), simLitOf π impForms α],
              [⟨u, !b⟩, qlitNeg (simLitOf π impForms α), simLitOf π impForms α'],
              [qlitNeg (simLitOf π impForms (.imp α' β')), qlitNeg (simLitOf π impForms α'),
                simLitOf π impForms β'],
              [⟨u, !b⟩, simLitOf π impForms β, qlitNeg (simLitOf π impForms β')],
              [simLitOf π impForms (.imp α β), qlitNeg (simLitOf π impForms β)] ] ]

private theorem simBridgeSteps_length_le {Φ : PCNF} (π : QEFProof Φ) (impForms : List PForm)
    (u : Nat) (b : Bool) : ∀ φ : PForm, (simBridgeSteps π impForms u b φ).length ≤ 3 * φ.formSize
  | .bot => by simp [simBridgeSteps, PForm.formSize]
  | .var w => by
      dsimp only [simBridgeSteps, PForm.formSize]
      split <;> [cases b <;> simp; simp]
  | .imp α β => by
      have h1 := simBridgeSteps_length_le π impForms u b α
      have h2 := simBridgeSteps_length_le π impForms u b β
      simp only [simBridgeSteps, PForm.formSize, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem simBridgeSteps_run {Φ : PCNF} (π : QEFProof Φ) (u : Nat) (b : Bool) :
    ∀ (ψ : PForm) (F : List QClause),
      [qlitNeg (simLitOf π (simImpForms π) .bot)] ∈ F →
      HasImpDefs F (simLitOf π (simImpForms π)) ψ →
      HasImpDefs F (simLitOf π (simImpForms π)) (pformSubstBool u b ψ) →
      ∃ F', runQRAT (simExtPrefix π) F (simBridgeSteps π (simImpForms π) u b ψ) = some F' ∧
        (∀ c ∈ F, c ∈ F') ∧
        [⟨u, !b⟩, qlitNeg (simLitOf π (simImpForms π) ψ),
          simLitOf π (simImpForms π) (pformSubstBool u b ψ)] ∈ F' ∧
        [⟨u, !b⟩, simLitOf π (simImpForms π) ψ,
          qlitNeg (simLitOf π (simImpForms π) (pformSubstBool u b ψ))] ∈ F' := by
  intro ψ; induction ψ with
  | bot =>
      intro F _ _ _
      let c1 : QClause := [⟨u, !b⟩, qlitNeg (simLitOf π (simImpForms π) .bot), simLitOf π (simImpForms π) .bot]
      let c2 : QClause := [⟨u, !b⟩, simLitOf π (simImpForms π) .bot, qlitNeg (simLitOf π (simImpForms π) .bot)]
      have ht1 : isTautology c1 = true :=
        isTautology_of_mem (k := simLitOf π (simImpForms π) .bot)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          (List.mem_cons_of_mem _ List.mem_cons_self)
      have ht2 : isTautology c2 = true :=
        isTautology_of_mem (k := simLitOf π (simImpForms π) .bot)
          (List.mem_cons_of_mem _ List.mem_cons_self)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have s1 := apply_atAdd (P := simExtPrefix π) (F := F) (C := c1) (hs := [])
        (by unfold atCheck; rw [ht1, Bool.true_or])
      have s2 := apply_atAdd (P := simExtPrefix π) (F := F ++ [c1]) (C := c2) (hs := [])
        (by unfold atCheck; rw [ht2, Bool.true_or])
      refine ⟨F ++ [c1] ++ [c2], ?_, fun _ h => List.mem_append_left _ (List.mem_append_left _ h),
        List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self),
        List.mem_append_right _ List.mem_cons_self⟩
      rw [simBridgeSteps, runQRAT_cons_of_apply s1, runQRAT_singleton s2]
  | var w =>
      intro F hbot _ hsub
      dsimp only [simBridgeSteps]
      by_cases hwu : w = u
      · subst hwu
        cases b
        · have hs : pformSubstBool w false (.var w) = .bot := by simp [pformSubstBool, PForm.subst]
          rw [hs]
          let c1 : QClause := [⟨w, true⟩, qlitNeg (simLitOf π (simImpForms π) (.var w)),
            simLitOf π (simImpForms π) .bot]
          let c2 : QClause := [⟨w, true⟩, simLitOf π (simImpForms π) (.var w),
            qlitNeg (simLitOf π (simImpForms π) .bot)]
          have ht1 : isTautology c1 = true := by
            refine isTautology_of_mem (k := ⟨w, true⟩) List.mem_cons_self ?_
            exact List.mem_cons_of_mem _ (List.mem_cons_self)
          have s1 := apply_atAdd (P := simExtPrefix π) (F := F) (C := c1) (hs := [])
            (by unfold atCheck; rw [ht1, Bool.true_or])
          have hsub' : atCheck (F ++ [c1]) c2 [[qlitNeg (simLitOf π (simImpForms π) .bot)]] = true :=
            atCheck_of_subsumed (List.mem_append_left _ hbot) fun k hk => by
              rw [List.mem_singleton.mp hk]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          have s2 := apply_atAdd (P := simExtPrefix π) (F := F ++ [c1]) (C := c2) hsub'
          refine ⟨F ++ [c1] ++ [c2], ?_, fun _ h => List.mem_append_left _ (List.mem_append_left _ h),
            List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self),
            List.mem_append_right _ List.mem_cons_self⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [runQRAT_cons_of_apply s1, runQRAT_singleton s2]
        · have hs : pformSubstBool w true (.var w) = PForm.top := by simp [pformSubstBool, PForm.subst]
          rw [hs] at hsub ⊢
          rcases hsub with ⟨hc1top, _, _, _⟩
          let c0 : QClause := [simLitOf π (simImpForms π) PForm.top]
          let c1 : QClause := [⟨w, false⟩, qlitNeg (simLitOf π (simImpForms π) (.var w)),
            simLitOf π (simImpForms π) PForm.top]
          let c2 : QClause := [⟨w, false⟩, simLitOf π (simImpForms π) (.var w),
            qlitNeg (simLitOf π (simImpForms π) PForm.top)]
          have hat_top : atCheck F c0
              [[qlitNeg (simLitOf π (simImpForms π) .bot)],
               [simLitOf π (simImpForms π) PForm.top, simLitOf π (simImpForms π) .bot]] = true := by
            unfold atCheck; rw [Bool.or_eq_true]; right
            dsimp only [c0, List.map_cons, List.map_nil]
            refine rupCheck_step_unit hbot (fun k hk => Or.inl (List.mem_singleton.mp hk)) ?_
            exact rupCheck_conflict2 hc1top (by simp) List.mem_cons_self
          have s0 := apply_atAdd (P := simExtPrefix π) (F := F) (C := c0) hat_top
          have hc1_at : atCheck (F ++ [c0]) c1 [c0] = true :=
            atCheck_of_subsumed (List.mem_append_right _ List.mem_cons_self) fun k hk => by
              rw [List.mem_singleton.mp hk]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          have s1 := apply_atAdd (P := simExtPrefix π) (F := F ++ [c0]) (C := c1) hc1_at
          have ht2 : isTautology c2 = true :=
            isTautology_of_mem (k := ⟨w, false⟩) List.mem_cons_self
              (List.mem_cons_of_mem _ List.mem_cons_self)
          have s2 := apply_atAdd (P := simExtPrefix π) (F := F ++ [c0] ++ [c1]) (C := c2) (hs := [])
            (by unfold atCheck; rw [ht2, Bool.true_or])
          refine ⟨F ++ [c0] ++ [c1] ++ [c2], ?_,
            fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)),
            List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self),
            List.mem_append_right _ List.mem_cons_self⟩
          simp only [↓reduceIte]
          rw [runQRAT_cons_of_apply s0, runQRAT_cons_of_apply s1, runQRAT_singleton s2]
      · have hs : pformSubstBool u b (.var w) = .var w := by simp [pformSubstBool, PForm.subst, hwu]
        rw [hs]
        let c1 : QClause := [⟨u, !b⟩, qlitNeg (simLitOf π (simImpForms π) (.var w)),
          simLitOf π (simImpForms π) (.var w)]
        let c2 : QClause := [⟨u, !b⟩, simLitOf π (simImpForms π) (.var w),
          qlitNeg (simLitOf π (simImpForms π) (.var w))]
        have ht1 : isTautology c1 = true :=
          isTautology_of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            (List.mem_cons_of_mem _ List.mem_cons_self)
        have ht2 : isTautology c2 = true :=
          isTautology_of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        have s1 := apply_atAdd (P := simExtPrefix π) (F := F) (C := c1) (hs := [])
          (by unfold atCheck; rw [ht1, Bool.true_or])
        have s2 := apply_atAdd (P := simExtPrefix π) (F := F ++ [c1]) (C := c2) (hs := [])
          (by unfold atCheck; rw [ht2, Bool.true_or])
        refine ⟨F ++ [c1] ++ [c2], ?_, fun _ h => List.mem_append_left _ (List.mem_append_left _ h),
          List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self),
          List.mem_append_right _ List.mem_cons_self⟩
        simp only [hwu, ↓reduceIte]; rw [runQRAT_cons_of_apply s1, runQRAT_singleton s2]
  | imp α β ih₁ ih₂ =>
      intro F hbot himp hsub
      rcases himp with ⟨hc1, hc2, hc3, hα, hβ⟩
      have hsub' := hsub
      change HasImpDefs F (simLitOf π (simImpForms π))
        ((pformSubstBool u b α).imp (pformSubstBool u b β)) at hsub'
      rcases hsub' with ⟨hc1', hc2', hc3', hα', hβ'⟩
      obtain ⟨F₁, hr1, hm1, ha1, ha2⟩ := ih₁ F hbot hα hα'
      obtain ⟨F₂, hr2, hm2, hb1, hb2⟩ := ih₂ F₁ (hm1 _ hbot) (hasImpDefs_mono hm1 hβ) (hasImpDefs_mono hm1 hβ')
      let c1 : QClause := [⟨u, !b⟩, qlitNeg (simLitOf π (simImpForms π) (.imp α β)),
        simLitOf π (simImpForms π) ((pformSubstBool u b α).imp (pformSubstBool u b β))]
      let c2 : QClause := [⟨u, !b⟩, simLitOf π (simImpForms π) (.imp α β),
        qlitNeg (simLitOf π (simImpForms π) ((pformSubstBool u b α).imp (pformSubstBool u b β)))]
      have s1 := apply_atAdd (P := simExtPrefix π) (F := F₂) (C := c1) (rupCheck_bridge_imp_pos
        (hm2 _ (hm1 _ hc1')) (hm2 _ ha2) (hm2 _ (hm1 _ hc3)) hb1 (hm2 _ (hm1 _ hc2')))
      have s2 := apply_atAdd (P := simExtPrefix π) (F := F₂ ++ [c1]) (C := c2)
        (rupCheck_bridge_imp_neg
          (List.mem_append_left [c1] (hm2 _ (hm1 _ hc1))) (List.mem_append_left [c1] (hm2 _ ha1))
          (List.mem_append_left [c1] (hm2 _ (hm1 _ hc3'))) (List.mem_append_left [c1] hb2)
          (List.mem_append_left [c1] (hm2 _ (hm1 _ hc2))))
      refine ⟨F₂ ++ [c1] ++ [c2], ?_,
        fun _ h => List.mem_append_left _ (List.mem_append_left _ (hm2 _ (hm1 _ h))),
        List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self),
        List.mem_append_right _ List.mem_cons_self⟩
      dsimp only [simBridgeSteps]
      rw [runQRAT_append, runQRAT_append, hr1, Option.bind_some, hr2, Option.bind_some,
        runQRAT_cons_of_apply s1, runQRAT_singleton s2]

private def findExtHyp? (base j : Nat) (φ : PForm) : List PForm → Option (Nat × PForm)
  | [] => none
  | D :: ds => if φ = (PForm.var (base + j)).iff D then some (j, D) else findExtHyp? base (j + 1) φ ds

private theorem findExtHyp?_sound (base : Nat) (φ : PForm) :
    ∀ (j : Nat) (ds : List PForm) {k : Nat} {D : PForm},
      findExtHyp? base j φ ds = some (k, D) →
      φ = (PForm.var (base + k)).iff D ∧ j ≤ k ∧ k - j < ds.length ∧ ds[k - j]? = some D
  | _, [], _, _, h => by cases h
  | j, D :: ds, k, D', h => by
      dsimp only [findExtHyp?] at h
      by_cases heq : φ = (PForm.var (base + j)).iff D
      · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨heq, Nat.le_refl _, by simp, by simp⟩
      · simp only [heq, ↓reduceIte] at h
        obtain ⟨hφ, hle, hlt, hget⟩ := findExtHyp?_sound base φ (j + 1) ds h
        refine ⟨hφ, by omega, by simp; omega, ?_⟩
        rw [show k - j = (k - (j + 1)) + 1 from by omega, List.getElem?_cons_succ]
        exact hget

private theorem findExtHyp?_complete (base : Nat) (φ : PForm) :
    ∀ (j : Nat) (ds : List PForm),
      φ ∈ pefExtHyps (base + j) ds → ∃ k D, findExtHyp? base j φ ds = some (k, D)
  | _, [], h => by cases h
  | j, D :: ds, h => by
      simp only [pefExtHyps, List.mem_cons] at h
      dsimp only [findExtHyp?]
      by_cases heq : φ = (PForm.var (base + j)).iff D
      · simp [heq]
      · simp only [heq, ↓reduceIte]
        exact findExtHyp?_complete base φ (j + 1) ds
          (by simpa [show base + j + 1 = base + (j + 1) by omega] using h.resolve_left heq)

private def findMatrixClause? (φ : PForm) : List QClause → Option QClause
  | [] => none
  | c :: cs => if qClauseToPForm c = φ then some c else findMatrixClause? φ cs

private theorem findMatrixClause?_sound (φ : PForm) : ∀ cs c,
    findMatrixClause? φ cs = some c → c ∈ cs ∧ qClauseToPForm c = φ
  | [], _, h => by cases h
  | c :: cs, c', h => by
      dsimp only [findMatrixClause?] at h
      by_cases heq : qClauseToPForm c = φ
      · simp only [heq, ↓reduceIte, Option.some.injEq] at h; subst h
        exact ⟨List.mem_cons_self, heq⟩
      · simp only [heq, ↓reduceIte] at h
        obtain ⟨hm, hp⟩ := findMatrixClause?_sound φ cs c' h
        exact ⟨List.mem_cons_of_mem _ hm, hp⟩

private theorem findMatrixClause?_complete (φ : PForm) : ∀ cs,
    φ ∈ cs.map qClauseToPForm → ∃ c, findMatrixClause? φ cs = some c
  | [], h => by cases h
  | c :: cs, h => by
      simp only [List.map_cons, List.mem_cons] at h
      dsimp only [findMatrixClause?]
      by_cases heq : qClauseToPForm c = φ
      · simp [heq]
      · simp only [heq, ↓reduceIte]
        exact findMatrixClause?_complete φ cs (h.resolve_left (fun h' => heq h'.symm))

private def compileQEFStep {Φ : PCNF} (π : QEFProof Φ) (impForms : List PForm)
    (prev : List PForm) (s : QEFStep) : List QRATStep :=
  let litOf := simLitOf π impForms
  match s with
  | .prop (.hyp φ) =>
      match findExtHyp? π.base 0 φ π.defs with
      | some (j, D) =>
          let e := π.base + j
          let E := PForm.var e
          [ .atAdd [litOf (E.imp D)] [[litOf (E.imp D), ⟨e, true⟩], [litOf (E.imp D), qlitNeg (litOf D)],
              [litOf D, ⟨e, false⟩]]
          , .atAdd [litOf (D.imp E)] [[litOf (D.imp E), litOf D], [litOf (D.imp E), ⟨e, false⟩],
              [qlitNeg (litOf D), ⟨e, true⟩]]
          , .atAdd [litOf (E.iff D)] [[litOf (E.iff D), litOf ((E.imp D).imp (D.imp E).neg)], [litOf (E.imp D)],
              [qlitNeg (litOf ((E.imp D).imp (D.imp E).neg)), qlitNeg (litOf (E.imp D)), litOf (D.imp E).neg],
              [litOf (D.imp E)], [qlitNeg (litOf .bot)],
              [qlitNeg (litOf (D.imp E).neg), qlitNeg (litOf (D.imp E)), litOf .bot]] ]
      | none =>
          match findMatrixClause? φ Φ.matrix with
          | some c => [.atAdd [litOf φ] ([qlitNeg (litOf .bot)] :: matrixHints litOf c ++ [c])]
          | none => []
  | .prop (.rule idx _ σ) =>
      match idx with
      | 0 => [.atAdd [litOf ((σ 0).imp ((σ 1).imp (σ 0)))]
          [[litOf ((σ 0).imp ((σ 1).imp (σ 0))), litOf (σ 0)],
           [litOf ((σ 0).imp ((σ 1).imp (σ 0))), qlitNeg (litOf ((σ 1).imp (σ 0)))],
           [litOf ((σ 1).imp (σ 0)), qlitNeg (litOf (σ 0))]]]
      | 1 =>
          let A := σ 0
          let B := σ 1
          let C := σ 2
          [.atAdd [litOf ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))]
            [[litOf ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C))), litOf (A.imp (B.imp C))],
             [litOf ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C))), qlitNeg (litOf ((A.imp B).imp (A.imp C)))],
             [litOf ((A.imp B).imp (A.imp C)), litOf (A.imp B)],
             [litOf ((A.imp B).imp (A.imp C)), qlitNeg (litOf (A.imp C))],
             [litOf (A.imp C), litOf A], [litOf (A.imp C), qlitNeg (litOf C)],
             [qlitNeg (litOf (A.imp B)), qlitNeg (litOf A), litOf B],
             [qlitNeg (litOf (A.imp (B.imp C))), qlitNeg (litOf A), litOf (B.imp C)],
             [qlitNeg (litOf (B.imp C)), qlitNeg (litOf B), litOf C]]]
      | 2 =>
          let A := σ 0
          [.atAdd [litOf (((A.imp .bot).imp .bot).imp A)]
            [[litOf (((A.imp .bot).imp .bot).imp A), litOf ((A.imp .bot).imp .bot)],
             [litOf (((A.imp .bot).imp .bot).imp A), qlitNeg (litOf A)],
             [qlitNeg (litOf .bot)],
             [qlitNeg (litOf ((A.imp .bot).imp .bot)), qlitNeg (litOf (A.imp .bot)), litOf .bot],
             [litOf (A.imp .bot), litOf A]]]
      | 3 => [.atAdd [litOf (σ 1)] [[litOf ((σ 0).imp (σ 1))], [litOf (σ 0)],
          [qlitNeg (litOf ((σ 0).imp (σ 1))), qlitNeg (litOf (σ 0)), litOf (σ 1)]]]
      | _ => []
  | .univRed u b idx _ =>
      match prev[idx]? with
      | some φ₀ =>
          let concl := pformSubstBool u b φ₀
          simBridgeSteps π impForms u b φ₀ ++
            [ .atAdd [⟨u, !b⟩, simLitOf π impForms concl]
                [[simLitOf π impForms φ₀], [⟨u, !b⟩, qlitNeg (simLitOf π impForms φ₀),
                  simLitOf π impForms concl]]
            , .univRed [⟨u, !b⟩, simLitOf π impForms concl] ⟨u, !b⟩ ]
      | none => []

private theorem compileQEFStep_length_le {Φ : PCNF} (π : QEFProof Φ) (impForms prev : List PForm)
    (B : Nat) (hB : ∀ ψ ∈ prev, ψ.formSize ≤ B) (s : QEFStep) :
    (compileQEFStep π impForms prev s).length ≤ 3 * B + 3 := by
  cases s with
  | prop gs =>
      cases gs with
      | hyp φ =>
          dsimp only [compileQEFStep]
          cases findExtHyp? π.base 0 φ π.defs with
          | some _ => simp
          | none => cases findMatrixClause? φ Φ.matrix <;> simp
      | rule idx _ σ =>
          dsimp only [compileQEFStep]
          rcases idx with _ | _ | _ | _ | idx' <;> simp
  | univRed u b idx _ =>
      dsimp only [compileQEFStep]
      rcases hget : prev[idx]? with _ | φ₀ <;> simp
      have hlen := simBridgeSteps_length_le π impForms u b φ₀
      have hmem := hB φ₀ (List.mem_of_getElem? hget)
      omega

/-- Sequentially compile a list of `QEFStep`s starting from derived line list `prev`. -/
def compileQEFSteps {Φ : PCNF} (π : QEFProof Φ) (impForms : List PForm) :
    List PForm → List QEFStep → List QRATStep
  | _, [] => []
  | prev, s :: ss =>
      compileQEFStep π impForms prev s ++
        compileQEFSteps π impForms (prev ++ [s.formula]) ss

private theorem compileQEFSteps_length_le {Φ : PCNF} (π : QEFProof Φ) (impForms : List PForm)
    (B : Nat) : ∀ (ss : List QEFStep) (prev : List PForm),
      (∀ ψ ∈ prev, ψ.formSize ≤ B) → (∀ s ∈ ss, s.formula.formSize ≤ B) →
      (compileQEFSteps π impForms prev ss).length ≤ ss.length * (3 * B + 3)
  | [], _, _, _ => by simp [compileQEFSteps]
  | s :: ss, prev, hprev, hss => by
      dsimp only [compileQEFSteps]
      rw [List.length_append, List.length_cons, Nat.succ_mul]
      have h1 := compileQEFStep_length_le π impForms prev B hprev s
      have h2 := compileQEFSteps_length_le π impForms B ss (prev ++ [s.formula])
        (fun ψ hψ => by
          rcases List.mem_append.mp hψ with hψ | hψ
          · exact hprev ψ hψ
          · rw [List.mem_singleton.mp hψ]; exact hss s List.mem_cons_self)
        (fun t ht => hss t (List.mem_cons_of_mem _ ht))
      rw [Nat.add_comm (ss.length * (3 * B + 3)) (3 * B + 3)]
      exact Nat.add_le_add h1 h2

private theorem compileQEFStep_run {Φ : PCNF} (π : QEFProof Φ) {F : List QClause}
    {prev : List PForm} {s : QEFStep}
    (hbot : [qlitNeg (simLitOf π (simImpForms π) .bot)] ∈ F)
    (hmat : ∀ c ∈ Φ.matrix, c ∈ F)
    (hB : ∀ it ∈ simSorted π, PhaseBHas π F it)
    (hprev_mem : ∀ ψ ∈ prev, ψ ∈ simSrc π)
    (hprev_unit : ∀ ψ ∈ prev, [simLitOf π (simImpForms π) ψ] ∈ F)
    (hval : s.isValid Φ π.base π.defs prev = true)
    (hsrc : s.formula ∈ simSrc π) :
    ∃ F', runQRAT (simExtPrefix π) F (compileQEFStep π (simImpForms π) prev s) = some F' ∧
      (∀ c ∈ F, c ∈ F') ∧ [simLitOf π (simImpForms π) s.formula] ∈ F' := by
  let litOf := simLitOf π (simImpForms π)
  have hhas_sub : ∀ {ψ}, SimOk π ψ → HasImpDefs F litOf ψ :=
    fun h => hasImpDefs_of_phaseB hB h
  cases s with
  | prop gs =>
      cases gs with
      | hyp φ =>
          simp only [QEFStep.isValid, QEFStep.formula, GenFregeStep.isValid, GenFregeStep.formula,
            Bool.and_eq_true, decide_eq_true_eq] at hval hsrc ⊢
          dsimp only [compileQEFStep]
          change PForm at φ
          have hφ_hyp : φ ∈ pefExtHyps π.base π.defs ++ pcnfMatrixPForms Φ := hval.1
          change φ ∈ simSrc π at hsrc
          rcases hfind : findExtHyp? π.base 0 φ π.defs with _ | ⟨j, D⟩
          · dsimp only
            rcases List.mem_append.mp hφ_hyp with hpef | hpm
            · exfalso
              obtain ⟨k, D, hk⟩ := findExtHyp?_complete π.base φ 0 π.defs
                (by simpa only [Nat.add_zero] using hpef)
              rw [hfind] at hk; cases hk
            · obtain ⟨c, hc⟩ := findMatrixClause?_complete φ Φ.matrix hpm
              rw [hc]
              dsimp only
              obtain ⟨hc_mat, hc_eq⟩ := findMatrixClause?_sound φ Φ.matrix c hc
              have hat : atCheck F [litOf φ] ([qlitNeg (litOf .bot)] :: matrixHints litOf c ++ [c]) =
                  true := by
                have h := rupCheck_matrixClause (simLitOf_var_eq π (simImpForms π))
                  (hmat c hc_mat) hbot (hc_eq ▸ hhas_sub (simOk_of_mem_simSrc π hsrc))
                rwa [hc_eq] at h
              have hap := apply_atAdd (P := simExtPrefix π) hat
              exact ⟨F ++ [[litOf φ]], runQRAT_singleton hap, fun _ hc => List.mem_append_left _ hc,
                List.mem_append_right _ List.mem_cons_self⟩
          · dsimp only
            obtain ⟨hφ_eq, _, hj_lt, hDj⟩ := findExtHyp?_sound π.base φ 0 π.defs hfind
            simp only [Nat.sub_zero] at hj_lt hDj
            let e := π.base + j
            let E := PForm.var e
            have hφ_eq' : φ = E.iff D := hφ_eq
            have hj_raw : SimItem.extVar j ∈ simRawItems π := by
              simp only [simRawItems, List.mem_append, List.mem_map, List.mem_range]
              exact Or.inr ⟨j, hj_lt, rfl⟩
            have hDeq := hB (.extVar j) ((mem_sortByKey _ _ _).mpr hj_raw) D hDj
            simp only [extEqClauses, List.mem_cons, List.not_mem_nil, or_false] at hDeq
            have heq1 : [litOf D, ⟨e, false⟩] ∈ F := hDeq _ (Or.inl rfl)
            have heq2 : [qlitNeg (litOf D), ⟨e, true⟩] ∈ F := hDeq _ (Or.inr rfl)
            have hd_iff := hhas_sub (simOk_of_mem_simSrc π hsrc)
            rw [hφ_eq'] at hd_iff
            change HasImpDefs F litOf (((E.imp D).imp (D.imp E).neg).imp .bot) at hd_iff
            rcases hd_iff with ⟨hc1_iff, _, _, ⟨_, _, hc3_conj, ⟨hc1_fwd, hc2_fwd, _, _, _⟩,
              ⟨_, _, hc3_neg, ⟨hc1_bwd, hc2_bwd, _, _, _⟩, _⟩⟩, _⟩
            let c1 : QClause := [litOf (E.imp D)]
            let c2 : QClause := [litOf (D.imp E)]
            let c3 : QClause := [litOf (E.iff D)]
            have s1 := apply_atAdd (P := simExtPrefix π) (C := c1)
              (rupCheck_extImpFwd hc1_fwd hc2_fwd heq1)
            have s2 := apply_atAdd (P := simExtPrefix π) (F := F ++ [c1]) (C := c2)
              (rupCheck_extImpBwd (List.mem_append_left [c1] hc1_bwd)
                (List.mem_append_left [c1] hc2_bwd) (List.mem_append_left [c1] heq2))
            have s3 := apply_atAdd (P := simExtPrefix π) (F := F ++ [c1] ++ [c2]) (C := c3)
              (rupCheck_extIffCombine
                (List.mem_append_left [c2] (List.mem_append_right F List.mem_cons_self))
                (List.mem_append_right (F ++ [c1]) List.mem_cons_self)
                (List.mem_append_left [c2] (List.mem_append_left [c1] hbot))
                (List.mem_append_left [c2] (List.mem_append_left [c1] hc1_iff))
                (List.mem_append_left [c2] (List.mem_append_left [c1] hc3_conj))
                (List.mem_append_left [c2] (List.mem_append_left [c1] hc3_neg)))
            refine ⟨F ++ [c1] ++ [c2] ++ [c3], ?_,
              fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)),
              ?_⟩
            · rw [runQRAT_cons_of_apply s1, runQRAT_cons_of_apply s2, runQRAT_singleton s3]
            · change [litOf φ] ∈ F ++ [c1] ++ [c2] ++ [c3]
              rw [hφ_eq']
              exact List.mem_append_right _ List.mem_cons_self
      | rule idx premIdxs σ =>
          simp only [QEFStep.isValid, GenFregeStep.isValid, Bool.and_eq_true] at hval
          have hidx_lt : idx < stdPFormRules.length := by
            by_contra hn
            simp [hn] at hval
          have hform_ok : SimOk π (GenFregeStep.formula stdPFormRules (.rule idx premIdxs σ)) :=
            simOk_of_mem_simSrc π hsrc
          have hd := hhas_sub hform_ok
          rcases idx with _ | _ | _ | _ | idx'
          · simp only [QEFStep.formula, GenFregeStep.formula, stdPFormRules, List.length_cons,
              List.length_nil, List.getElem_cons_zero, pformLang, PForm.subst] at hd hsrc ⊢
            rcases hd with ⟨hc1, hc2, _, _, ⟨_, hc2', _, _, _⟩⟩
            have hap := apply_atAdd (P := simExtPrefix π) (rupCheck_K hc1 hc2 hc2')
            exact ⟨F ++ [[litOf ((σ 0).imp ((σ 1).imp (σ 0)))]], runQRAT_singleton hap,
              fun _ hc => List.mem_append_left _ hc, List.mem_append_right _ List.mem_cons_self⟩
          · simp only [QEFStep.formula, GenFregeStep.formula, stdPFormRules, List.length_cons,
              List.length_nil, List.getElem_cons_succ, List.getElem_cons_zero,
              pformLang, PForm.subst] at hd hsrc ⊢
            rcases hd with ⟨hc1s, hc2s, _, ⟨hc1abc, _, hc3abc, _, ⟨_, _, hc3bc, _, _⟩⟩,
              ⟨hc1m, hc2m, _, ⟨_, _, hc3ab, _, _⟩, ⟨hc1r, hc2r, _, _, _⟩⟩⟩
            have hap := apply_atAdd (P := simExtPrefix π)
              (rupCheck_S hc1s hc2s hc1m hc2m hc1r hc2r hc3ab hc3abc hc3bc)
            exact ⟨_, runQRAT_singleton hap, fun _ hc => List.mem_append_left _ hc,
              List.mem_append_right _ List.mem_cons_self⟩
          · simp only [QEFStep.formula, GenFregeStep.formula, stdPFormRules, List.length_cons,
              List.length_nil, List.getElem_cons_succ, List.getElem_cons_zero,
              pformLang, PForm.subst] at hd hsrc ⊢
            rcases hd with ⟨hc1dn, hc2dn, _, ⟨_, _, hc3nn, ⟨hc1n, _, _, _, _⟩, _⟩, _⟩
            have hap := apply_atAdd (P := simExtPrefix π) (rupCheck_DN hbot hc1dn hc2dn hc3nn hc1n)
            exact ⟨_, runQRAT_singleton hap, fun _ hc => List.mem_append_left _ hc,
              List.mem_append_right _ List.mem_cons_self⟩
          · have hv3 := hval.1
            simp only [stdPFormRules, List.length_cons, List.length_nil,
              show 3 < 4 from by omega, ↓reduceDIte, List.getElem_cons_succ,
              List.getElem_cons_zero, Bool.and_eq_true] at hv3
            rcases hv3 with ⟨hplen, hzip⟩
            rcases premIdxs with _ | ⟨i0, _ | ⟨i1, _ | _⟩⟩
            · cases hplen
            · cases hplen
            · simp only [List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
                Bool.and_true, Bool.and_eq_true, pformLang, PForm.subst] at hzip
              obtain ⟨⟨hi0d, hp0d⟩, ⟨hi1d, hp1d⟩⟩ := hzip
              have hi0 : i0 < prev.length := of_decide_eq_true hi0d
              have hp0 := of_decide_eq_true hp0d
              have hi1 : i1 < prev.length := of_decide_eq_true hi1d
              let σ' : Nat → PForm := σ
              have hp1d' : decide (prev.getD i1 PForm.bot = σ' 0) = true := hp1d
              have hp1 : prev.getD i1 PForm.bot = σ' 0 := of_decide_eq_true hp1d'
              have h0eq : prev[i0] = (σ 0).imp (σ 1) := by
                simpa [List.getD_eq_getElem?_getD, hi0] using hp0
              have h1eq : prev[i1] = σ' 0 := by
                simpa [List.getD_eq_getElem?_getD, hi1] using hp1
              have hm0 : (σ 0).imp (σ 1) ∈ prev := h0eq ▸ List.getElem_mem hi0
              have hm1 : σ' 0 ∈ prev := h1eq ▸ List.getElem_mem hi1
              have hdimp := hhas_sub (simOk_of_mem_simSrc π (hprev_mem _ hm0))
              rcases hdimp with ⟨_, _, hc3, _, _⟩
              have hap := apply_atAdd (P := simExtPrefix π)
                (rupCheck_MP (hprev_unit _ hm0) (hprev_unit _ hm1) hc3)
              refine ⟨_, runQRAT_singleton hap, fun _ hc => List.mem_append_left _ hc, ?_⟩
              simp only [QEFStep.formula, GenFregeStep.formula, stdPFormRules, List.length_cons,
                List.length_nil, List.getElem_cons_succ, List.getElem_cons_zero,
                pformLang, PForm.subst]
              exact List.mem_append_right _ List.mem_cons_self
            · cases hplen
          · exfalso
            simp only [stdPFormRules, List.length_cons, List.length_nil] at hidx_lt
            omega
  | univRed u b idx concl =>
      simp only [QEFStep.isValid] at hval
      rcases hidx : prev[idx]? with _ | φ₀ <;> rw [hidx] at hval
      · cases hval
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
        obtain ⟨⟨hu, halw⟩, rfl⟩ := hval
        have hφ₀_mem : φ₀ ∈ prev := List.mem_of_getElem? hidx
        have hok₀ : SimOk π φ₀ := simOk_of_mem_simSrc π (hprev_mem φ₀ hφ₀_mem)
        have hok₁ : SimOk π (pformSubstBool u b φ₀) := simOk_of_mem_simSrc π hsrc
        obtain ⟨F₁, hr1, hm1, hbr, _⟩ := simBridgeSteps_run π u b φ₀ F hbot (hhas_sub hok₀)
          (hhas_sub hok₁)
        let C : QClause := [⟨u, !b⟩, litOf (pformSubstBool u b φ₀)]
        have hrup : rupCheck F₁ (C.map qlitNeg)
            [[litOf φ₀], [⟨u, !b⟩, qlitNeg (litOf φ₀), litOf (pformSubstBool u b φ₀)]] = true := by
          dsimp only [C, List.map_cons, List.map_nil]
          refine rupCheck_step_unit (hm1 _ (hprev_unit φ₀ hφ₀_mem))
            (fun k hk => Or.inl (List.mem_singleton.mp hk)) ?_
          refine rupCheck_conflict3 hbr ?_ ?_ ?_
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rw [qlitNeg_qlitNeg]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have s2 := apply_atAdd (P := simExtPrefix π) (F := F₁) (C := C) (hs := [[litOf φ₀],
          [⟨u, !b⟩, qlitNeg (litOf φ₀), litOf (pformSubstBool u b φ₀)]])
          (by unfold atCheck; rw [hrup, Bool.or_true])
        have hlev := levelOf_simExtPrefix_univRed π (b := b) hu halw hok₁
        have hq_u : quantOf (simExtPrefix π) u = some .univ :=
          (quantOf_simExtPrefix_orig π (mem_vars_of_quantOf_eq_some hu)).trans hu
        have hnl_nmem : qlitNeg (⟨u, !b⟩ : QLit) ∉ C := by
          simp only [C, qlitNeg, List.mem_cons, List.not_mem_nil, or_false]
          rintro (h | h)
          · have hs := congrArg QLit.sign h
            cases b <;> cases hs
          · exact hlev.1 (congrArg QLit.var h).symm
        have hred_ok : univRedOk (simExtPrefix π) C ⟨u, !b⟩ = true := by
          refine List.all_eq_true.mpr fun k hk => ?_
          simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl
          · simp only [hq_u, Bool.or_eq_true]; exact Or.inl (by decide)
          · simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr hlev.2
        have happly_ur : (QRATStep.univRed C ⟨u, !b⟩).apply (simExtPrefix π) (F₁ ++ [C]) =
            some (F₁ ++ [C] ++ [reduceLit C ⟨u, !b⟩]) := by
          simp only [QRATStep.apply, decide_eq_true (List.mem_append_right _ List.mem_cons_self),
            hq_u, beq_self_eq_true, decide_eq_false hnl_nmem, hred_ok, Bool.not_false,
            Bool.and_self, ↓reduceIte]
        have hred_eq : reduceLit C ⟨u, !b⟩ = [litOf (pformSubstBool u b φ₀)] := by
          dsimp only [C, reduceLit]
          have hne : litOf (pformSubstBool u b φ₀) ≠ ⟨u, !b⟩ := fun h =>
            hlev.1 (congrArg QLit.var h)
          simp [hne]
        refine ⟨F₁ ++ [C] ++ [[litOf (pformSubstBool u b φ₀)]], ?_,
          fun _ hc => List.mem_append_left _ (List.mem_append_left _ (hm1 _ hc)),
          List.mem_append_right _ List.mem_cons_self⟩
        rw [compileQEFStep, hidx]
        dsimp only
        rw [runQRAT_append, hr1, Option.bind_some, runQRAT_cons_of_apply s2, runQRAT_singleton]
        simpa only [hred_eq] using happly_ur

/-- Sound simulation invariant across a list of `QEFStep`s. -/
theorem compileQEFSteps_run {Φ : PCNF} (π : QEFProof Φ) :
    ∀ (ss : List QEFStep) (prev : List PForm) (F : List QClause),
      [qlitNeg (simLitOf π (simImpForms π) .bot)] ∈ F →
      (∀ c ∈ Φ.matrix, c ∈ F) →
      (∀ it ∈ simSorted π, PhaseBHas π F it) →
      (∀ ψ ∈ prev, ψ ∈ simSrc π) →
      (∀ ψ ∈ prev, [simLitOf π (simImpForms π) ψ] ∈ F) →
      qefStepsValid Φ π.base π.defs prev ss = true →
      (∀ s ∈ ss, s.formula ∈ simSrc π) →
      ∃ F', runQRAT (simExtPrefix π) F (compileQEFSteps π (simImpForms π) prev ss) = some F' ∧
        (∀ c ∈ F, c ∈ F') ∧ (∀ ψ ∈ qefRun prev ss, [simLitOf π (simImpForms π) ψ] ∈ F')
  | [], prev, F, _, _, _, _, hprev_unit, _, _ => ⟨F, rfl, fun _ h => h, hprev_unit⟩
  | s :: ss, prev, F, hbot, hmat, hB, hprev_mem, hprev_unit, hval, hsrc => by
      simp only [qefStepsValid, Bool.and_eq_true] at hval
      obtain ⟨F₁, hr1, hm1, hs_unit⟩ := compileQEFStep_run π hbot hmat hB hprev_mem hprev_unit
        hval.1 (hsrc s List.mem_cons_self)
      have hprev_mem₁ : ∀ ψ ∈ prev ++ [s.formula], ψ ∈ simSrc π := fun ψ hψ => by
        rcases List.mem_append.mp hψ with hψ | hψ
        · exact hprev_mem ψ hψ
        · rw [List.mem_singleton.mp hψ]; exact hsrc s List.mem_cons_self
      have hprev_unit₁ : ∀ ψ ∈ prev ++ [s.formula], [simLitOf π (simImpForms π) ψ] ∈ F₁ :=
        fun ψ hψ => by
          rcases List.mem_append.mp hψ with hψ | hψ
          · exact hm1 _ (hprev_unit ψ hψ)
          · rw [List.mem_singleton.mp hψ]; exact hs_unit
      obtain ⟨F₂, hr2, hm2, hqrun⟩ := compileQEFSteps_run π ss (prev ++ [s.formula]) F₁
        (hm1 _ hbot) (fun c hc => hm1 c (hmat c hc)) (fun it hit => (hB it hit).mono hm1)
        hprev_mem₁ hprev_unit₁ hval.2 (fun t ht => hsrc t (List.mem_cons_of_mem _ ht))
      refine ⟨F₂, ?_, fun c hc => hm2 _ (hm1 _ hc), hqrun⟩
      rw [compileQEFSteps, runQRAT_append, hr1, Option.bind_some, hr2]

private theorem foldl_add_formSize (acc : Nat) : ∀ fs : List PForm,
    fs.foldl (fun a φ => a + φ.formSize) acc = acc + PForm.listFormSize fs
  | [] => by simp [PForm.listFormSize]
  | φ :: fs => by
      simp only [List.foldl_cons, foldl_add_formSize _ fs, PForm.listFormSize, List.map_cons,
        List.sum_cons]
      omega

private theorem list_length_le_listFormSize : ∀ xs : List PForm, xs.length ≤ PForm.listFormSize xs
  | [] => Nat.le_refl 0
  | φ :: xs => by
      have ih := list_length_le_listFormSize xs
      have hpos := PForm.formSize_pos φ
      simp only [List.length_cons, PForm.listFormSize, List.map_cons, List.sum_cons] at ih ⊢
      omega

private theorem simSorted_length_le {Φ : PCNF} (π : QEFProof Φ) :
    (simSorted π).length ≤ 3 * π.proofSize := by
  have hpef := pefExtHyps_size_ge π.base π.defs
  have hproof : π.proofSize = PForm.listFormSize (pefExtHyps π.base π.defs) +
      PForm.listFormSize (π.steps.map QEFStep.formula) + 1 := by
    simp only [QEFProof.proofSize, foldl_add_formSize 0, Nat.zero_add]
  have hsrc_le : PForm.listFormSize (simSrc π) + π.defs.length + 1 ≤ π.proofSize := by
    simp only [simSrc, PForm.listFormSize_append]
    omega
  have hdv : (simDummyVars π).length ≤ PForm.listFormSize (simSrc π) := by
    refine Nat.le_trans (qratDedup_length_le _) (Nat.le_trans (List.length_filter_le _ _) ?_)
    simpa [PForm.listFormSize] using flatMap_length_le collectVars PForm.formSize collectVars_length_le
      (simSrc π)
  have himp : (simImpForms π).length ≤ PForm.listFormSize (simSrc π) := by
    refine Nat.le_trans (qratDedup_length_le _) ?_
    simpa [PForm.listFormSize] using flatMap_length_le collectImpForms PForm.formSize
      collectImpForms_length_le (simSrc π)
  rw [simSorted, sortByKey_length]
  simp only [simRawItems, List.length_append, List.length_map, List.length_singleton,
    List.length_range]
  omega

/-- Compile any `QEFProof Φ` (`EF + ∀-red`) into an `ExtQRATProof Φ`. -/
def qratOfQEF {Φ : PCNF} (π : QEFProof Φ) : ExtQRATProof Φ where
  extPrefix := simExtPrefix π
  prefix_nodup := simExtPrefix_nodup π
  prefix_ext := simExtPrefix_ext π
  steps :=
    (simSorted π).flatMap (itemDefSteps π (simImpForms π)) ++
      compileQEFSteps π (simImpForms π) [] π.steps ++
      [.atAdd [] [[simLitOf π (simImpForms π) .bot],
        [qlitNeg (simLitOf π (simImpForms π) .bot)]]]
  refutes := by
    have hnd_sorted : (simSorted π).Nodup := nodup_sortByKey _ (simRawItems_nodup_and_var_inj π).1
    have hpw_sorted : (simSorted π).Pairwise fun a b =>
        simKeyLe (simKeyOf π a) (simKeyOf π b) = true := pairwise_sortByKey _ _
    have hsub_sorted : ∀ it ∈ simSorted π, it ∈ simRawItems π :=
      fun it hit => (mem_sortByKey _ _ _).mp hit
    obtain ⟨F₁, hr1, hm1, hB⟩ := run_itemDefSteps π (simSorted π) Φ.matrix hnd_sorted hpw_sorted
      hsub_sorted fun D hD k hk => Or.inl (Φ.wf_matrix D hD k hk)
    have hbot_raw : SimItem.tseitin .bot ∈ simRawItems π := by
      simp only [simRawItems, List.mem_append, List.mem_singleton]; exact Or.inl (Or.inl (Or.inr trivial))
    have hbot_mem : [qlitNeg (simLitOf π (simImpForms π) .bot)] ∈ F₁ :=
      hB (.tseitin .bot) ((mem_sortByKey _ _ _).mpr hbot_raw)
    have hs_src : ∀ s ∈ π.steps, s.formula ∈ simSrc π := fun s hs => by
      simp only [simSrc, List.mem_append]; exact Or.inr (List.mem_map_of_mem hs)
    obtain ⟨F₂, hr2, hm2, hqrun⟩ := compileQEFSteps_run π π.steps [] F₁ hbot_mem
      (fun c hc => hm1 c hc) hB (fun _ h => by cases h) (fun _ h => by cases h) π.valid hs_src
    have hlast_mem : PForm.bot ∈ qefRun [] π.steps := by
      rw [qefRun_nil_eq_map, ← π.last_bot]
      exact List.mem_map_of_mem (List.getLast_mem π.nonempty)
    have hbot_pos : [simLitOf π (simImpForms π) .bot] ∈ F₂ := hqrun PForm.bot hlast_mem
    have hbot_neg : [qlitNeg (simLitOf π (simImpForms π) .bot)] ∈ F₂ := hm2 _ hbot_mem
    have hrup_nil : rupCheck F₂ ([].map qlitNeg)
        [[simLitOf π (simImpForms π) .bot], [qlitNeg (simLitOf π (simImpForms π) .bot)]] = true := by
      refine rupCheck_step_unit (m := simLitOf π (simImpForms π) .bot) hbot_pos
        (fun k hk => Or.inl (List.mem_singleton.mp hk)) ?_
      refine rupCheck_step_conflict hbot_neg fun k hk => ?_
      rw [List.mem_singleton.mp hk, qlitNeg_qlitNeg]
      exact List.mem_cons_self
    have s_end := apply_atAdd (P := simExtPrefix π) (F := F₂) (C := [])
      (hs := [[simLitOf π (simImpForms π) .bot], [qlitNeg (simLitOf π (simImpForms π) .bot)]])
      (by unfold atCheck; rw [hrup_nil, Bool.or_true])
    unfold qratRefutes
    rw [runQRAT_append, runQRAT_append, hr1, Option.bind_some, hr2, Option.bind_some,
      runQRAT_singleton s_end]
    exact decide_eq_true (List.mem_append_right _ List.mem_cons_self)

/-- Size bound for `qratOfQEF`: at most `16 * π.proofSize ^ 2`. -/
theorem qratOfQEF_size {Φ : PCNF} (π : QEFProof Φ) :
    (qratOfQEF π).size ≤ 16 * π.proofSize ^ 2 := by
  show ((simSorted π).flatMap (itemDefSteps π (simImpForms π)) ++
    compileQEFSteps π (simImpForms π) [] π.steps ++ [_]).length ≤ 16 * π.proofSize ^ 2
  rw [List.length_append, List.length_append, List.length_singleton]
  have hB_len : ((simSorted π).flatMap (itemDefSteps π (simImpForms π))).length ≤
      3 * (simSorted π).length := by
    have := flatMap_length_le (itemDefSteps π (simImpForms π)) (fun _ => 3)
      (itemDefSteps_length_le π (simImpForms π)) (simSorted π)
    simpa [List.sum_replicate, Nat.mul_comm] using this
  have hS_len : (simSorted π).length ≤ 3 * π.proofSize := simSorted_length_le π
  have hsteps_len : π.steps.length ≤ π.proofSize := by
    have h1 := list_length_le_listFormSize (π.steps.map QEFStep.formula)
    simp only [List.length_map] at h1
    have hproof : π.proofSize = PForm.listFormSize (pefExtHyps π.base π.defs) +
        PForm.listFormSize (π.steps.map QEFStep.formula) + 1 := by
      simp only [QEFProof.proofSize, foldl_add_formSize 0, Nat.zero_add]
    omega
  have hC_len : (compileQEFSteps π (simImpForms π) [] π.steps).length ≤
      π.steps.length * (3 * π.proofSize + 3) := by
    refine compileQEFSteps_length_le π (simImpForms π) π.proofSize π.steps []
      (fun _ h => by cases h) fun s hs => ?_
    have hle := PForm.formSize_le_listFormSize (List.mem_map_of_mem (f := QEFStep.formula) hs)
    have hproof : π.proofSize = PForm.listFormSize (pefExtHyps π.base π.defs) +
        PForm.listFormSize (π.steps.map QEFStep.formula) + 1 := by
      simp only [QEFProof.proofSize, foldl_add_formSize 0, Nat.zero_add]
    omega
  have hpos : 1 ≤ π.proofSize := by simp only [QEFProof.proofSize]; omega
  have hC_mul : π.steps.length * (3 * π.proofSize + 3) ≤ π.proofSize * (3 * π.proofSize + 3) :=
    Nat.mul_le_mul_right _ hsteps_len
  nlinarith

/-- **Unconditional `EF + ∀-red ≤_p ExtQRAT` Simulation:** every `QEFProof Φ` translates to an
`ExtQRATProof Φ` of quadratic size `≤ 16 * π.proofSize ^ 2`. -/
theorem qef_p_simulated_by_extQRAT {Φ : PCNF} (π : QEFProof Φ) :
    ∃ π' : ExtQRATProof Φ, π'.size ≤ 16 * π.proofSize ^ 2 :=
  ⟨qratOfQEF π, qratOfQEF_size π⟩

/-- **Unconditional `Frege + ∀-red ≤_p ExtQRAT` Simulation:** every `QFregeProof Φ` translates to
an `ExtQRATProof Φ` of quadratic size `≤ 16 * π.proofSize ^ 2`. -/
theorem qfrege_p_simulated_by_extQRAT {Φ : PCNF} (π : QFregeProof Φ) :
    ∃ π' : ExtQRATProof Φ, π'.size ≤ 16 * π.proofSize ^ 2 := by
  simpa only [QFregeProof.toQEF_proofSize] using qef_p_simulated_by_extQRAT π.toQEF

/-! ## Section 6: Strict Separations and BBCP Transfer Barrier -/

/-- Polynomial-size `ExtQRATProof` refutability for a `PCNF` family `Φ`. -/
def HasPolyExtQRAT (Φ : Nat → PCNF) : Prop :=
  ∃ (C k : Nat), ∀ n : Nat, ∃ π : ExtQRATProof (Φ n), π.size ≤ C * (n + 2) ^ k

/-- Every family refutable in polynomial-size `EF + ∀-red` is refutable in polynomial-size
`ExtQRATProof`. -/
theorem hasPolyExtQRAT_of_hasPolyQEF (Φ : Nat → PCNF) (h : HasPolyQEF Φ) : HasPolyExtQRAT Φ := by
  obtain ⟨C, k, hQ⟩ := h
  refine ⟨16 * C ^ 2, 2 * k, fun n => ?_⟩
  obtain ⟨π, hπ⟩ := hQ n
  obtain ⟨π', hπ'⟩ := qef_p_simulated_by_extQRAT π
  refine ⟨π', Nat.le_trans hπ' ?_⟩
  calc
    16 * π.proofSize ^ 2 ≤ 16 * (C * (n + 2) ^ k) ^ 2 :=
      Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hπ 2)
    _ = 16 * C ^ 2 * (n + 2) ^ (2 * k) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k 2, Nat.mul_assoc]

/-- **`Q-Res <ₚ QRAT` Strict Separation:** `QRAT` simulates `Q-Res` with factor `≤ 2`, refutes
`KBKF_n` and `Equality_n` linearly, while `Q-Res` requires `2^n` size on both families. -/
theorem qRes_strictly_below_qrat :
    (∀ {Φ : PCNF} (π : QResProof Φ), ∃ π' : ExtQRATProof Φ, π'.size ≤ 2 * π.size) ∧
    (∀ n : Nat, ∃ π : ExtQRATProof (kbkfPCNF n), π.size ≤ 26 * n + 10) ∧
    (∀ n : Nat, ∃ π : ExtQRATProof (equalityQBF n), π.size ≤ 3 * n + 1) ∧
    (∀ n : Nat, ∀ π : QResProof (kbkfPCNF n), 2 ^ n ≤ π.size) ∧
    (∀ n : Nat, ∀ π : QResProof (equalityQBF n), 2 ^ n ≤ π.size) := by
  refine ⟨fun π => let ⟨π', h⟩ := qres_p_simulated_by_qrat π; ⟨π'.toExtQRAT, h⟩, ?_, ?_,
    qres_kbkf_exp_lower_bound, fun n => (equalityQBF_exp_lb_qRes_quRes_expRes n).1⟩
  · intro n; obtain ⟨π, h⟩ := qrat_kbkf_linear_refutation n; exact ⟨π.toExtQRAT, h⟩
  · intro n; obtain ⟨π, h⟩ := qrat_equalityQBF_linear_refutation n; exact ⟨π.toExtQRAT, h⟩

/-- **`QU-Res <ₚ QRAT` Strict Separation:** `QRAT` simulates `QU-Res` with factor `≤ 2`, refutes
`QParity_n` (`≤ 10 * n`) and `Equality_n` (`≤ 3 * n + 1`) linearly, while `QU-Res` requires
superpolynomial size on `QParity_n` and `2^n` on `Equality_n`. -/
theorem quRes_strictly_below_qrat :
    (∀ {Φ : PCNF} (π : QUResProof Φ), ∃ π' : ExtQRATProof Φ, π'.size ≤ 2 * π.size) ∧
    (∀ n : Nat, 1 ≤ n → ∃ π : ExtQRATProof (qparityPCNF n), π.size ≤ 10 * n) ∧
    (∀ n : Nat, ∃ π : ExtQRATProof (equalityQBF n), π.size ≤ 3 * n + 1) ∧
    (∀ A k : Nat, ∀ π : (n : Nat) → 1 ≤ n → QUResProof (qparityPCNF n),
      ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k)) ∧
    (∀ n : Nat, ∀ π : QUResProof (equalityQBF n), 2 ^ n ≤ π.size) := by
  refine ⟨fun π => let ⟨π', h⟩ := qures_p_simulated_by_qrat π; ⟨π'.toExtQRAT, h⟩, ?_, ?_,
    qures_qparity_superpoly_lower_bound,
    fun n => (equalityQBF_exp_lb_qRes_quRes_expRes n).2.1⟩
  · intro n hn; obtain ⟨π, h⟩ := qrat_qparity_linear_refutation hn; exact ⟨π.toExtQRAT, h⟩
  · intro n; obtain ⟨π, h⟩ := qrat_equalityQBF_linear_refutation n; exact ⟨π.toExtQRAT, h⟩

/-- **`LD-Q-Res`, `IR-calc`, and `∀Exp+Res` Separated Below `QRAT`:** `QRAT` linearly refutes
`KBKF_n`, `KBKF-lq_n`, and `Equality_n`, whereas `∀Exp+Res`, `IR-calc`, and `LD-Q-Res` need
exponential size on those respective families. -/
theorem ldQRes_irCalc_forallExp_beaten_by_qrat :
    ((∀ n : Nat, ∃ π : ExtQRATProof (kbkfPCNF n), π.size ≤ 26 * n + 10) ∧
     (∀ n : Nat, ∀ π : ForallExpResProof (kbkfPCNF n), 2 ^ n ≤ 2 * π.size + 1) ∧
     (∀ n : Nat, ∀ π : IRCalcProof (kbkfPCNF n), 2 ^ n ≤ π.size)) ∧
    ((∀ n : Nat, ∃ π : ExtQRATProof (kbkflqPCNF n), π.size ≤ 34 * n + 14) ∧
     (∀ n : Nat, ∀ π : LDQResProof (kbkflqPCNF n), 2 ^ n ≤ π.size)) ∧
    ((∀ n : Nat, ∃ π : ExtQRATProof (equalityQBF n), π.size ≤ 3 * n + 1) ∧
     (∀ n : Nat, ∀ π : ForallExpResProof (equalityQBF n), 2 ^ n ≤ π.size) ∧
     (∀ n : Nat, ∀ π : IRCalcProof (equalityQBF n), 2 ^ n ≤ π.size)) :=
  ⟨⟨fun n => let ⟨π, h⟩ := qrat_kbkf_linear_refutation n; ⟨π.toExtQRAT, h⟩,
     forallExpRes_kbkf_exp_lower_bound, irCalc_kbkf_exp_lower_bound⟩,
   ⟨fun n => let ⟨π, h⟩ := qrat_kbkflq_linear_refutation n; ⟨π.toExtQRAT, h⟩,
     ldQRes_kbkflq_exp_lower_bound⟩,
   ⟨fun n => let ⟨π, h⟩ := qrat_equalityQBF_linear_refutation n; ⟨π.toExtQRAT, h⟩,
     fun n => (equalityQBF_exp_lb_qRes_quRes_expRes n).2.2.1,
     irCalc_equalityQBF_exp_lower_bound⟩⟩

/-- **`AC⁰-Frege + ∀-red <ₚ ExtQRAT` Strict Separation:** for every fixed depth `d`, `ExtQRATProof`
polynomially simulates `QAC0FregeProof d`, and `QRAT` linearly refutes `QParity_n` (`≤ 10 * n`),
while `QAC0FregeProof d` requires superpolynomial size on `QParity_n`. -/
theorem ac0FregeForallRed_strictly_below_qrat :
    (∀ (d : Nat) {Φ : PCNF} (π : QAC0FregeProof d Φ),
      ∃ π' : ExtQRATProof Φ,
        π'.size ≤
          16 * (2 ^ 205 * schemaMaxTree * 8192 ^ (6 * d)) ^ 2 *
            (π.symbolSize + 4) ^ (96 * d + 146)) ∧
    (∀ n : Nat, 1 ≤ n → ∃ π : ExtQRATProof (qparityPCNF n), π.size ≤ 10 * n) ∧
    (∀ d A k : Nat, ∀ π : (n : Nat) → 1 ≤ n → QAC0FregeProof d (qparityPCNF n),
      ¬ (∀ n (hn : 1 ≤ n), (π n hn).symbolSize ≤ A * (n + 2) ^ k)) := by
  refine ⟨fun d _ π => ?_, ?_, qac0Frege_qparity_superpoly_lower_bound⟩
  · obtain ⟨π1, h1⟩ := PNP.QBFFregeHierarchySim.qbf_frege_hierarchy_p_simulations.2.2.1 π
    obtain ⟨π2, h2⟩ := PNP.QBFFregeHierarchySim.qbf_frege_hierarchy_p_simulations.2.2.2.1 π1
    obtain ⟨π3, h3⟩ := qfrege_p_simulated_by_extQRAT π2
    let C : Nat := 2 ^ 205 * schemaMaxTree * 8192 ^ (6 * d)
    let Z : Nat := π.symbolSize + 4
    have h2' : π2.proofSize ≤ C * Z ^ (48 * d + 73) := by rw [h1] at h2; exact h2
    have hmul : 16 * π2.proofSize ^ 2 ≤ 16 * (C * Z ^ (48 * d + 73)) ^ 2 :=
      Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left h2' 2)
    rw [Nat.mul_pow, ← Nat.pow_mul, show (48 * d + 73) * 2 = 96 * d + 146 by omega,
      ← Nat.mul_assoc] at hmul
    exact ⟨π3, Nat.le_trans h3 hmul⟩
  · intro n hn; obtain ⟨π, h⟩ := qrat_qparity_linear_refutation hn; exact ⟨π.toExtQRAT, h⟩

/-- **Unconditional BBCP Barrier (`QRAT → EF ∨ P/poly`):** for any polynomial-size `PCNF` family
`Φ`, any superpolynomial `ExtQRATProof` lower bound rules out polynomial-size `QEFProof`s and
therefore rules out simultaneous polynomial-size circuit `∀`-strategies and polynomial-size
propositional `EF` refutations. -/
theorem qrat_superpoly_lb_implies_ef_or_circuit_lb (Φ : Nat → PCNF)
    (hpoly : ∃ (C₀ k₀ : Nat), ∀ n : Nat,
      (Φ n).qprefix.length + PForm.listFormSize (pcnfMatrixPForms (Φ n)) ≤ C₀ * (n + 2) ^ k₀)
    (hlb : ¬ HasPolyExtQRAT Φ) :
    ¬ HasPolyQEF Φ ∧ ¬ HasPolyCircuitStrategyAndEF Φ ∧
    (∀ (S : ∀ n : Nat, CircuitUnivStrategy (Φ n)),
      (∃ C₁ k₁ : Nat, ∀ n : Nat, (S n).size ≤ C₁ * (n + 2) ^ k₁) →
      ¬ (∃ C₂ k₂ : Nat, ∀ n : Nat,
          ∃ π_ef : PEFDeriv (strategySubstHyps (Φ n) (S n)) PForm.bot,
            π_ef.proofSize ≤ C₂ * (n + 2) ^ k₂)) := by
  have hnq : ¬ HasPolyQEF Φ := fun hq => hlb (hasPolyExtQRAT_of_hasPolyQEF Φ hq)
  have ht := qef_superpoly_iff_ef_hard_or_strategy_not_in_ppoly Φ hpoly
  exact ⟨hnq, ht.1.mp hnq, ht.2 hnq⟩

end PNP.QRATSimulatesQEFAndSeparations
