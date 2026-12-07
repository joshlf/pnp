/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MM69BlumMeasureAndHonestyCore
import PNP.MM69HonestyTheoremCore
import PNP.MM69UnionTheoremAndSharpnessTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Complexity Bounds, Honesty & Union Theorems, and Five Bridges (McCreight–Meyer 1969 Atlas)

This capstone atlas synthesizes the four-module Lean 4 formalization of Edward M. McCreight and
Albert R. Meyer, *"Classes of computable functions defined by bounds on computation"*,
*Proceedings of the 1st Annual ACM Symposium on Theory of Computing (STOC '69)*, pp. 79–88
(1969), `doi:10.1145/800169.805423` (together with Manuel Blum's 1967 axiomatic complexity
framework and Meyer & McCreight 1971, *J. ACM*), united with five genuine structural bridges to
live public modules in the repository:

1. **Blum Measures, Concrete Step-Count Instantiation & Recursive Relatedness
   (`PNP.MM69BlumMeasureAndHonestyCore`):**
   - Acceptable Gödel numbering `phi` over `Nat.Partrec.Code` with primitive-recursive `smn`,
     `kleene_recursion_theorem`, `uniform_recursion_theorem`, and constructive `padding_lemma`.
   - Abstract `BlumMeasure` satisfying Blum Axioms 1 and 2 (`dom_iff`, `stepCheck_computable`,
     `step_eq_some_computablePred`, `BlumMeasure.ofComputablePred`), plus concrete verified
     instantiation `stepCountMeasure` backed unconditionally by `Nat.Partrec.Code.evaln`.
   - Complexity classes `ComplexityClass Φ t`, `g`-honesty `IsGHonest Φ g t`, Blum
     diagonalization (`blum_diagonalization`), and Blum's Recursive Relatedness Theorem
     (`blum_recursive_relatedness`).
2. **McCreight–Meyer Naming / Honesty Theorem & Measured Sets
   (`PNP.MM69HonestyTheoremCore`):**
   - Flagship Theorem 1 (`mccreight_meyer_honesty_theorem`): universal computable `g` independent
     of `t` such that every total computable bound `t` has a `g`-honest renaming `h` with
     `ComplexityClass Φ h = ComplexityClass Φ t`.
   - Exact Blum measured-set characterization (`measured_set_honest_characterization`),
     non-pathological naming eliminating Borodin gap pathologies (`non_pathological_naming`),
     and direct `stepCountMeasure` honesty witnesses for constant, linear, polynomial, and
     exponential clocks (`stepCount_const_honest`, `stepCount_linear_honest`,
     `stepCount_poly_honest`, `stepCount_exp2_honest`).
3. **McCreight–Meyer Union Theorem, Corollaries & Sharpness
   (`PNP.MM69UnionTheoremAndSharpnessTheorem`):**
   - Flagship Theorem 2 (`mccreight_meyer_union_theorem`): executable priority-queue bound
     `unionBound Φ.stepLeCheck t` satisfying `ComplexityClass Φ T = ⋃ i, ComplexityClass Φ (t i)`
     for every computably indexed non-decreasing sequence `t`, plus `mccreight_meyer_honest_union_theorem`.
   - Single-bound naming of `PolyClass Φ` (`P`/`PSPACE`), `ExpClass Φ` (`EXP`), and
     `PolyLogClass Φ` (`L_poly`), super-polynomial tier escape (`poly_union_bound_escapes_every_tier`),
     sharpness counterexamples (`union_all_computable_not_single_class`,
     `non_monotone_family_breaks_union_construction`), and kernel-checked `decide` witnesses.
4. **Five Live Structural Cross-Module Bridges:**
   - **Bridge 1 (`PNP.ComputablePeanoProof`):** Connects `checkProofPeanoCode` directly into the
     universal enumeration `phi` (`computes_checkProofPeanoCode`), pairs Blum Axiom 2 decidability
     (`step_eq_some_computablePred`) with primitive-recursive `Peano` proof checking
     (`primrecRel_proof_peano`, `checkProofPeanoNat_iff`), and names a monotone hierarchy built
     above `checkProofPeanoCode`'s Blum runtime via the Union Theorem.
   - **Bridge 2 (`PNP.FiniteAutomata`):** Compiles any explicit finite word list via
     `FiniteAutomata.compile` / `decideWord`, lifts its indicator to a computable function
     (`regLangIndicator_computable`), proves exact linear `x + 1` `stepCountMeasure` bounds for
     canonical constant regular recognizers (`Code.zero`, `Code.const 1`), and separates finite
     regular / polynomial classes from general recursive functions via `blum_diagonalization`.
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Establishes exact identity between CKS's
     `PolyBounded` predicate and domination by `polyFamily`, proves that the McCreight–Meyer
     Union bound `T` dominates every `PolyBounded` function almost everywhere while itself being
     provably non-`PolyBounded` (`¬ PolyBounded T`), and pairs this with `aptime_pspace_simulations`.
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Lifts `qbfWord` (`qbfWord_primrec`) to a total
     computable indicator `qbfIndicator` matching `evalQBF` on `encodeQBF`, proves its Blum
     complexity class admits an honest name inside a fixed Blum measured set via
     `non_pathological_naming`, and pairs this with `passesQBFLocalTests_iff_correct` and
     `decodeQBF_encodeQBF`.
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the complete McCreight–Meyer 1969
     theorem suite with `unconditional_constructive_separations_choice_free` and
     `four_barrier_and_escape_route_synthesis`.
-/

namespace PNP.ComplexityBoundsMcCreightMeyer69Atlas

open Nat.Partrec (Code)
open PNP.MM69BlumMeasureAndHonestyCore
open PNP.MM69HonestyTheoremCore
open PNP.MM69UnionTheoremAndSharpnessTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Bridge 1 — `PNP.ComputablePeanoProof` -/

/-- Paired natural-number indicator function of `PNP.ComputablePeanoProof.checkProofPeanoNat`:
maps `p` to `1` iff `p.unpair.1` encodes a valid `Peano` derivation of `p.unpair.2`, and `0`
otherwise. -/
def peanoProofIndicator (p : ℕ) : ℕ :=
  (PNP.ComputablePeanoProof.checkProofPeanoNat p.unpair.1 p.unpair.2).toNat

/-- `PNP.ComputablePeanoProof.checkProofPeanoCode` is a concrete program index in `phi`
computing `peanoProofIndicator`. -/
theorem computes_checkProofPeanoCode :
    Computes (idxOf PNP.ComputablePeanoProof.checkProofPeanoCode) peanoProofIndicator := by
  intro p
  simp only [phi, codeOf_idxOf, peanoProofIndicator]
  have hev := PNP.ComputablePeanoProof.checkProofPeanoCode_eval p.unpair.1 p.unpair.2
  simpa [Nat.pair_unpair] using hev

/-- `peanoProofIndicator` is computable (directly via `computes_checkProofPeanoCode`). -/
theorem peanoProofIndicator_computable : Computable peanoProofIndicator :=
  computes_imp_computable computes_checkProofPeanoCode

/-- Exact runtime function of `checkProofPeanoCode` in an arbitrary Blum complexity measure `Φ`. -/
noncomputable def peanoProofRuntime (Φ : BlumMeasure) (p : ℕ) : ℕ :=
  (Φ.step (idxOf PNP.ComputablePeanoProof.checkProofPeanoCode) p).get
    ((Φ.dom_iff _ p).mp (by rw [computes_checkProofPeanoCode p]; trivial))

/-- `peanoProofRuntime Φ` is total computable for every Blum complexity measure `Φ`. -/
theorem peanoProofRuntime_computable (Φ : BlumMeasure) : Computable (peanoProofRuntime Φ) := by
  have hpart : Partrec (Φ.step (idxOf PNP.ComputablePeanoProof.checkProofPeanoCode)) :=
    Φ.step_partrec₂.comp (Computable.const _) Computable.id
  exact hpart.of_eq_tot fun _ => Part.get_mem _

/-- `peanoProofIndicator` belongs to `ComplexityClass Φ (peanoProofRuntime Φ)`. -/
theorem peanoProofIndicator_mem_runtime_class (Φ : BlumMeasure) :
    peanoProofIndicator ∈ ComplexityClass Φ (peanoProofRuntime Φ) :=
  ⟨idxOf PNP.ComputablePeanoProof.checkProofPeanoCode, computes_checkProofPeanoCode,
    AE.of_forall fun _ => Φ.stepLe_of_mem (Part.get_mem _) le_rfl⟩

/-- **Bridge 1 (`bridge_computable_peano_proof_blum_union`):**
Connects `PNP.ComputablePeanoProof`'s primitive-recursive `Peano` proof checker directly to
Blum complexity measures and McCreight–Meyer's Union Theorem:
1. `checkProofPeanoCode` computes `peanoProofIndicator` under `phi` and realizes `Proof Peano`;
2. Blum Axiom 2 yields a `ComputablePred` step-cost checker for `checkProofPeanoCode` alongside
   `primrecRel_proof_peano` and `quote_falsum_eq_thirteen`;
3. For the monotone polynomial-additive hierarchy `i ↦ peanoProofRuntime Φ + polyFamily i`,
   the Union Theorem constructs a single total computable bound `T` containing
   `peanoProofIndicator` whose class equals the exact union across all polynomial tiers. -/
theorem bridge_computable_peano_proof_blum_union (Φ : BlumMeasure) :
    Computes (idxOf PNP.ComputablePeanoProof.checkProofPeanoCode) peanoProofIndicator ∧
    (∀ d φ, peanoProofIndicator (Nat.pair d φ) = 1 ↔ Proof (V := Nat) Peano d φ) ∧
    ComputablePred (fun p : (ℕ × ℕ) × ℕ => Φ.step p.1.1 p.1.2 = Part.some p.2) ∧
    PrimrecRel (fun d φ : Nat => Proof (V := Nat) Peano d φ) ∧
    ((⌜(⊥ : ArithmeticSentence)⌝ : Nat) = 13) ∧
    ∃ T : ℕ → ℕ, Computable T ∧
      peanoProofIndicator ∈ ComplexityClass Φ T ∧
      ComplexityClass Φ T =
        ⋃ k, ComplexityClass Φ (fun p => peanoProofRuntime Φ p + polyFamily k p) := by
  let seq : ℕ → ℕ → ℕ := fun k p => peanoProofRuntime Φ p + polyFamily k p
  have hseq_comp : Computable₂ seq :=
    (Computable₂.comp Primrec.nat_add.to_comp
      ((peanoProofRuntime_computable Φ).comp Computable.snd) polyFamily_computable).of_eq
      fun ⟨_, _⟩ => rfl
  have hseq_mono : ∀ k p, seq k p ≤ seq (k + 1) p := fun k p =>
    Nat.add_le_add_left (polyFamily_mono k p) (peanoProofRuntime Φ p)
  obtain ⟨T, hT_comp, _, hT_eq⟩ := mccreight_meyer_union_theorem Φ hseq_comp hseq_mono
  have hmem_T : peanoProofIndicator ∈ ComplexityClass Φ T := by
    rw [hT_eq]
    refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    exact complexityClass_mono_forall Φ (fun p => Nat.le_add_right _ _)
      (peanoProofIndicator_mem_runtime_class Φ)
  refine ⟨computes_checkProofPeanoCode, fun d φ => ?_, Φ.step_eq_some_computablePred,
    PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.quote_falsum_eq_thirteen, T, hT_comp, hmem_T, hT_eq⟩
  simp only [peanoProofIndicator, Nat.unpair_pair]
  cases h : PNP.ComputablePeanoProof.checkProofPeanoNat d φ with
  | false =>
    have hnf : ¬ Proof (V := Nat) Peano d φ :=
      (PNP.ComputablePeanoProof.checkProofPeanoNat_eq_false_iff d φ).mp h
    simp [hnf]
  | true =>
    have hf : Proof (V := Nat) Peano d φ :=
      (PNP.ComputablePeanoProof.checkProofPeanoNat_iff d φ).mp h
    simp [hf]

/-! ## Section 2: Bridge 2 — `PNP.FiniteAutomata` -/

/-- Natural-number indicator of a finite-list regular language compiled by
`PNP.FiniteAutomata.decideWord`: returns `1` on `Encodable.encode w` iff `w ∈ words`, and `0`
otherwise. -/
def regLangIndicator (words : List (List Bool)) (n : ℕ) : ℕ :=
  match Encodable.decode (α := List Bool) n with
  | none => 0
  | some w => (PNP.FiniteAutomata.decideWord words w).toNat

/-- `regLangIndicator words` agrees with `FiniteAutomata.decideWord words` on every encoded
bitstring `w`. -/
theorem regLangIndicator_encode (words : List (List Bool)) (w : List Bool) :
    regLangIndicator words (Encodable.encode w) =
      (PNP.FiniteAutomata.decideWord words w).toNat := by
  simp [regLangIndicator, Encodable.encodek]

/-- Helper boolean membership test against a fixed finite list of natural-number codes. -/
def memNatList : List ℕ → ℕ → Bool
  | [], _ => false
  | a :: rest, n => (n == a) || memNatList rest n

/-- `memNatList L` is primitive recursive for every fixed finite list `L : List ℕ`. -/
theorem memNatList_primrec : ∀ L : List ℕ, Primrec (memNatList L)
  | [] => Primrec.const false
  | a :: rest =>
    (Primrec.dom_bool₂ (· || ·)).comp
      (Primrec.beq.comp Primrec.id (Primrec.const a)) (memNatList_primrec rest)

/-- Specification of `memNatList`. -/
theorem memNatList_eq_true (L : List ℕ) (n : ℕ) : memNatList L n = true ↔ n ∈ L := by
  induction L with
  | nil => simp [memNatList]
  | cons a rest ih =>
    simp [memNatList, ih]

/-- `regLangIndicator words` is computable for every finite word list `words : List (List Bool)`. -/
theorem regLangIndicator_computable (words : List (List Bool)) :
    Computable (regLangIndicator words) := by
  let codes := words.map (Encodable.encode (α := List Bool))
  have hdec : Computable (Encodable.decode (α := List Bool)) := Computable.decode
  have hsome : Computable₂ (fun (_ : ℕ) (w : List Bool) =>
      (PNP.FiniteAutomata.decideWord words w).toNat) := by
    have hmem : Primrec (fun w : List Bool =>
        (memNatList codes (Encodable.encode w)).toNat) :=
      (Primrec.dom_bool Bool.toNat).comp ((memNatList_primrec codes).comp Primrec.encode)
    refine (hmem.comp Primrec.snd).to_comp.of_eq fun ⟨_, w⟩ => ?_
    have hiff : memNatList codes (Encodable.encode w) = true ↔ w ∈ words := by
      rw [memNatList_eq_true]
      simp only [codes, List.mem_map]
      constructor
      · rintro ⟨w', hw', heq⟩
        exact Encodable.encode_injective heq ▸ hw'
      · intro hw
        exact ⟨w, hw, rfl⟩
    have hbeq : memNatList codes (Encodable.encode w) = PNP.FiniteAutomata.decideWord words w := by
      cases hm : memNatList codes (Encodable.encode w) with
      | true =>
        exact ((PNP.FiniteAutomata.decideWord_iff words w).mpr (hiff.mp hm)).symm
      | false =>
        cases hd : PNP.FiniteAutomata.decideWord words w with
        | false => rfl
        | true =>
          have ht := hiff.mpr ((PNP.FiniteAutomata.decideWord_iff words w).mp hd)
          rw [hm] at ht
          exact Bool.noConfusion ht
    simp [hbeq]
  exact (Computable.option_casesOn hdec (Computable.const (0 : ℕ)) hsome).of_eq fun n => by
    dsimp only [regLangIndicator]
    cases Encodable.decode (α := List Bool) n <;> rfl

/-- **Bridge 2 (`bridge_finite_automata_stepCount_vs_recursive`):**
Contrasts finite-state regular computation (`PNP.FiniteAutomata`) inside `stepCountMeasure`
against general recursive bounds:
1. Every explicit finite word list `words : List (List Bool)` is recognized by the compiled DFA
   `FiniteAutomata.compile words` (`list_language_regular`, `decideWord_iff`) and lifts to a
   computable indicator `regLangIndicator words`;
2. The empty regular language indicator `regLangIndicator []` is computed by `Code.zero` with
   exact linear step count `x + 1` in `stepCountMeasure` (hence inside
   `ComplexityClass stepCountMeasure (fun x => x + 1)` and directly `stepClockOverhead`-honest);
3. By Blum diagonalization + the Union Theorem, there exist total computable functions escaping
   both `ComplexityClass stepCountMeasure (fun x => x + 1)` and the entire polynomial class
   `PolyClass stepCountMeasure`. -/
theorem bridge_finite_automata_stepCount_vs_recursive :
    (∀ words : List (List Bool),
      Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
      Computable (regLangIndicator words) ∧
      ∀ w, regLangIndicator words (Encodable.encode w) =
        (PNP.FiniteAutomata.decideWord words w).toNat) ∧
    (regLangIndicator [] ∈ ComplexityClass stepCountMeasure (fun x => x + 1) ∧
      IsGHonest stepCountMeasure stepClockOverhead (fun x => x + 1)) ∧
    (∃ f : ℕ → ℕ, Computable f ∧ f ∉ ComplexityClass stepCountMeasure (fun x => x + 1)) ∧
    (∃ g : ℕ → ℕ, Computable g ∧ g ∉ PolyClass stepCountMeasure) := by
  have hempty_eq : regLangIndicator [] = fun _ => 0 := by
    funext n
    unfold regLangIndicator
    cases Encodable.decode (α := List Bool) n with
    | none => rfl
    | some w => rfl
  have hempty_in : regLangIndicator [] ∈ ComplexityClass stepCountMeasure (fun x => x + 1) := by
    rw [hempty_eq]
    refine ⟨idxOf Code.zero, fun x => by simp [phi, Code.eval, pure, PFun.pure], 0, fun x _ => ?_⟩
    exact stepCountMeasure.stepLe_of_mem (Part.eq_some_iff.mp (stepCount_zero x)) le_rfl
  have hlin_hon : IsGHonest stepCountMeasure stepClockOverhead (fun x => x + 1) := by
    simpa [one_mul] using stepCount_linear_honest 1 1
  have hdiag_lin : ∃ f : ℕ → ℕ, Computable f ∧
      f ∉ ComplexityClass stepCountMeasure (fun x => x + 1) :=
    blum_diagonalization stepCountMeasure (Computable.succ.of_eq fun _ => rfl)
  have hdiag_poly : ∃ g : ℕ → ℕ, Computable g ∧ g ∉ PolyClass stepCountMeasure := by
    obtain ⟨T, hT_comp, _, hT_eq⟩ := polyClass_single_bound stepCountMeasure
    obtain ⟨g, hg_comp, hg_not⟩ := blum_diagonalization stepCountMeasure hT_comp
    exact ⟨g, hg_comp, hT_eq ▸ hg_not⟩
  refine ⟨fun words => ⟨PNP.FiniteAutomata.list_language_regular words,
      regLangIndicator_computable words, regLangIndicator_encode words⟩,
    ⟨hempty_in, hlin_hon⟩, hdiag_lin, hdiag_poly⟩

/-! ## Section 3: Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- Exact equivalence between CKS's `PolyBounded` predicate and domination by a tier of
`polyFamily`. -/
theorem polyBounded_iff_le_polyFamily (f : ℕ → ℕ) :
    PNP.CKSAPTimeEqPSPACETheorem.PolyBounded f ↔ ∃ k, ∀ n, f n ≤ polyFamily k n :=
  Iff.rfl

/-- **Bridge 3 (`bridge_cks_aptime_pspace_union_naming`):**
Connects the McCreight–Meyer Union Theorem for `PolyClass Φ = ⋃ k, C_Φ(n ^ k + k)` directly to
Chandra–Kozen–Stockmeyer's `PolyBounded` definition and `APTIME = PSPACE` simulations:
1. The single total computable bound `T := unionBound Φ.stepLeCheck polyFamily` defines the exact
   polynomial union `ComplexityClass Φ T = PolyClass Φ`;
2. `T` dominates every CKS `PolyBounded` function almost everywhere (so
   `ComplexityClass Φ f ⊆ ComplexityClass Φ T` for every `PolyBounded f`);
3. Yet `T` itself is provably **not** `PolyBounded` (`¬ PolyBounded T`);
4. Paired with CKS's two-way `APTIME = PSPACE` simulation package
   (`PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations`). -/
theorem bridge_cks_aptime_pspace_union_naming (Φ : BlumMeasure) :
    (∃ T : ℕ → ℕ, Computable T ∧
      ComplexityClass Φ T = PolyClass Φ ∧
      (∀ f, PNP.CKSAPTimeEqPSPACETheorem.PolyBounded f →
        AE (fun n => f n ≤ T n) ∧ ComplexityClass Φ f ⊆ ComplexityClass Φ T) ∧
      ¬ PNP.CKSAPTimeEqPSPACETheorem.PolyBounded T) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) := by
  obtain ⟨T, hT_comp, hT_ge, hT_eq⟩ := polyClass_single_bound Φ
  have hnot_pb : ¬ PNP.CKSAPTimeEqPSPACETheorem.PolyBounded T := by
    rintro ⟨k, hk⟩
    obtain ⟨X, hX⟩ := hT_ge (k + 1)
    let x := max 1 X
    have hx1 : 1 ≤ x := le_max_left 1 X
    have hle1 : polyFamily (k + 1) x ≤ T x := hX x (le_max_right 1 X)
    have hle2 : T x ≤ polyFamily k x := hk x
    have hlt : polyFamily k x < polyFamily (k + 1) x := by
      unfold polyFamily
      have hp : x ^ k ≤ x ^ (k + 1) := by
        rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
      omega
    omega
  refine ⟨⟨T, hT_comp, hT_eq, fun f ⟨k, hk⟩ => ?_, hnot_pb⟩,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2⟩
  have hdom : AE (fun n => f n ≤ T n) := (hT_ge k).mono fun n hn => le_trans (hk n) hn
  exact ⟨hdom, complexityClass_mono Φ hdom⟩

/-! ## Section 4: Bridge 4 — `PNP.SelfReduciblePSPACE` -/

/-- Natural-number indicator of `PNP.SelfReduciblePSPACE.qbfWord`: returns `1` on
`Encodable.encode w` iff `w` encodes a true prenex `QBF`, and `0` otherwise. -/
def qbfIndicator (n : ℕ) : ℕ :=
  match Encodable.decode (α := List Bool) n with
  | none => 0
  | some w => (PNP.SelfReduciblePSPACE.qbfWord w).toNat

/-- `qbfIndicator` is computable (directly from `PNP.SelfReduciblePSPACE.qbfWord_primrec`). -/
theorem qbfIndicator_computable : Computable qbfIndicator := by
  have hdec : Computable (Encodable.decode (α := List Bool)) := Computable.decode
  have hsome : Computable₂ (fun (_ : ℕ) (w : List Bool) =>
      (PNP.SelfReduciblePSPACE.qbfWord w).toNat) :=
    ((Primrec.dom_bool Bool.toNat).comp
      (PNP.SelfReduciblePSPACE.qbfWord_primrec.comp Primrec.snd)).to_comp
  exact (Computable.option_casesOn hdec (Computable.const (0 : ℕ)) hsome).of_eq fun n => by
    dsimp only [qbfIndicator]
    cases Encodable.decode (α := List Bool) n <;> rfl

/-- Exact agreement between `qbfIndicator` and `SelfReduciblePSPACE.evalQBF` on every encoded
prenex quantified Boolean formula. -/
theorem qbfIndicator_encodeQBF (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) :
    qbfIndicator (Encodable.encode (PNP.SelfReduciblePSPACE.encodeQBF qs f)) =
      (PNP.SelfReduciblePSPACE.evalQBF qs f).toNat := by
  simp [qbfIndicator, Encodable.encodek, PNP.SelfReduciblePSPACE.qbfWord_encode_eq_evalQBF]

/-- **Bridge 4 (`bridge_self_reducible_pspace_honest_naming`):**
Connects McCreight–Meyer's Non-Pathological / Honest Naming Theorem to `SelfReduciblePSPACE`'s
`TQBF` decision problem and Bellman self-reducibility:
1. `qbfIndicator` is computable and agrees with `evalQBF` on every `encodeQBF` word;
2. For any Blum complexity measure `Φ`, there exists a universal computable `g`, a fixed Blum
   measured set `M = HonestSet Φ g`, and an honest bound `h ∈ M` such that
   `qbfIndicator ∈ ComplexityClass Φ h` (and `h` identically names `qbfIndicator`'s runtime class);
3. Paired with `passesQBFLocalTests_iff_correct` and `decodeQBF_encodeQBF`. -/
theorem bridge_self_reducible_pspace_honest_naming (Φ : BlumMeasure) :
    (Computable qbfIndicator ∧
      ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        qbfIndicator (Encodable.encode (PNP.SelfReduciblePSPACE.encodeQBF qs f)) =
          (PNP.SelfReduciblePSPACE.evalQBF qs f).toNat) ∧
    (∃ (g : ℕ × ℕ → ℕ) (M : Set (ℕ → ℕ)) (h : ℕ → ℕ),
      Computable g ∧ IsMeasuredSet M ∧ M = HonestSet Φ g ∧
      h ∈ M ∧ Computable h ∧ qbfIndicator ∈ ComplexityClass Φ h) ∧
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.SelfReduciblePSPACE.decodeQBF (PNP.SelfReduciblePSPACE.encodeQBF qs f) =
          some ⟨qs, f⟩)) := by
  obtain ⟨g, M, hg, hM, hMeq, hname⟩ := non_pathological_naming Φ
  obtain ⟨t_qbf, ht_comp, hqbf_in⟩ := exists_bound_of_computable Φ qbfIndicator_computable
  obtain ⟨h, hh_in_M, hh_comp, hh_eq⟩ := hname t_qbf ht_comp
  have hqbf_in_h : qbfIndicator ∈ ComplexityClass Φ h := hh_eq.symm ▸ hqbf_in
  exact ⟨⟨qbfIndicator_computable, qbfIndicator_encodeQBF⟩,
    ⟨g, M, h, hg, hM, hMeq, hh_in_M, hh_comp, hqbf_in_h⟩,
    ⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
      PNP.SelfReduciblePSPACE.decodeQBF_encodeQBF⟩⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (Grand Atlas Synthesis) -/

/-- **Bridge 5 (`mccreight_meyer_69_grand_atlas`):**
Grand capstone uniting all pillars of McCreight & Meyer (1969) — Blum's axiomatic framework,
concrete `stepCountMeasure` verification, Recursive Relatedness, Flagship Theorem 1 (Naming /
Honesty Theorem & Blum Measured-Set Characterization), Flagship Theorem 2 (Union Theorem &
`P`/`EXP`/`L_poly` Single-Bound Naming), and Sharpness Counterexamples — with the repository's
`Classical.choice`-free constructive separations and four-barrier synthesis. -/
theorem mccreight_meyer_69_grand_atlas [Entailment.Consistent Peano] (Φ : BlumMeasure) :
    -- (1) Concrete verified Blum measure + Recursive Relatedness across arbitrary measures:
    ((∀ x, stepCountMeasure.step (idxOf Code.zero) x = Part.some (x + 1)) ∧
      ∀ Φ₂ : BlumMeasure, ∃ r : ℕ × ℕ → ℕ, Computable r ∧
        (∀ x₁ x₂ m₁ m₂, x₁ ≤ x₂ → m₁ ≤ m₂ → r (x₁, m₁) ≤ r (x₂, m₂)) ∧
        (∀ e, AE (fun x => ∀ t₁ t₂, t₁ ∈ Φ.step e x → t₂ ∈ Φ₂.step e x →
          t₁ ≤ r (x, t₂) ∧ t₂ ≤ r (x, t₁)))) ∧
    -- (2) Flagship Theorem 1: Naming / Honesty Theorem & Measured-Set Non-Pathological Naming:
    ((∃ (g : ℕ × ℕ → ℕ) (M : Set (ℕ → ℕ)),
        Computable g ∧ IsMeasuredSet M ∧ M = HonestSet Φ g ∧
        ∀ t, Computable t → ∃ h ∈ M, Computable h ∧ ComplexityClass Φ h = ComplexityClass Φ t) ∧
      (∀ k c, IsGHonest stepCountMeasure stepClockOverhead (fun x => x ^ k + c)) ∧
      IsGHonest stepCountMeasure stepClockOverhead (fun x => 2 ^ x)) ∧
    -- (3) Flagship Theorem 2: Union Theorem, `P`/`EXP`/`L_poly` single-bound naming, & Sharpness:
    ((∀ {t : ℕ → ℕ → ℕ}, Computable₂ t → (∀ i x, t i x ≤ t (i + 1) x) →
        ∃ T, Computable T ∧ (∀ k, AE (fun x => t k x ≤ T x)) ∧
          ComplexityClass Φ T = ⋃ i, ComplexityClass Φ (t i)) ∧
      (∃ T, Computable T ∧ ComplexityClass Φ T = PolyClass Φ ∧
        ¬ PNP.CKSAPTimeEqPSPACETheorem.PolyBounded T) ∧
      (∀ T, Computable T →
        ComplexityClass Φ T ≠ ⋃ t : { f : ℕ → ℕ // Computable f }, ComplexityClass Φ t.1) ∧
      ComplexityClass stepCountMeasure (unionBound stepCountMeasure.stepLeCheck nonMonotoneSeq) ≠
        ⋃ i, ComplexityClass stepCountMeasure (nonMonotoneSeq i)) ∧
    -- (4) Live repository constructive separations & four-barrier synthesis:
    ((¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
        ∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
          PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  ⟨⟨stepCount_zero, fun Φ₂ => blum_recursive_relatedness Φ Φ₂⟩,
   ⟨non_pathological_naming Φ, stepCount_poly_honest, stepCount_exp2_honest⟩,
   ⟨fun ht hmono => mccreight_meyer_union_theorem Φ ht hmono,
    let ⟨T, hT_comp, hT_eq, _, hnot_pb⟩ := (bridge_cks_aptime_pspace_union_naming Φ).1
    ⟨T, hT_comp, hT_eq, hnot_pb⟩,
    (union_all_computable_not_single_class Φ).2,
    non_monotone_family_breaks_union_construction.2.2.2⟩,
   ⟨⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
     PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1⟩,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2⟩⟩

end PNP.ComplexityBoundsMcCreightMeyer69Atlas
