/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Blum67AxiomaticMeasureCore
import PNP.Blum67CompressionTheoremCore
import PNP.Blum67SpeedupAndSharpnessTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Blum (`1967`) Axiomatic Complexity, Compression, & Speed-Up Atlas

Unified capstone atlas synthesizing the formalization of Manuel Blum, *"A Machine-Independent
Theory of the Complexity of Recursive Functions"*, *Journal of the ACM* 14(2):322–336 (April
1967), `doi:10.1145/321386.321395`, and bridging it to five live repository modules:

1. **Axiomatic Complexity Core (`PNP.Blum67AxiomaticMeasureCore`):**
   - Canonical acceptable programming system `phi` over `Nat.Partrec.Code` with primitive-recursive
     `s-m-n` (`smnCode`, `phi_smn`) and Kleene's Second Recursion Theorem (`kleene_rec_theorem`).
   - Abstract Blum complexity measures `BlumMeasure` (`dom_iff`, `stepCheck_computable`,
     `stepCheck_iff`, `step_graph_computablePred`, `step_partrec₂`) and axiom-free concrete
     instantiation `evalnStepMeasure` via `Nat.Partrec.Code.evaln`.
   - Blum's Theorem 1 (`blum67_arbitrarily_complex_predicate`): arbitrarily complex `0/1`-valued
     computable predicates via finite cancellation.
   - Blum's Theorem 2 (`blum67_recursive_relatedness`): any two Blum measures are recursively
     related by a monotone computable function `r : ℕ × ℕ → ℕ`.
2. **Blum's Compression Theorem (`PNP.Blum67CompressionTheoremCore`):**
   - Blum measured sets `MeasuredSet` (including the canonical self-measured set
     `M.toMeasuredSet`), bounded-lookback cancellation, **Flagship Theorem 1**
     (`blum67_compression_theorem`), and the strict complexity hierarchy corollaries
     (`blum67_compression_strict_hierarchy`, `blum67_self_measured_strict_hierarchy`).
3. **Blum's Speed-Up Theorem & Sharpness (`PNP.Blum67SpeedupAndSharpnessTheorem`):**
   - Finite-table patching overhead absorption (`patchCode`, `patchOverhead`), Kleene fixed-point
     pseudo-speedup (`speedupBody`, `speedupBody_total_of_fixed_point`, `phi_stabilized_slice`),
     **Flagship Theorem 2** (`blum67_speedup_theorem`, `blum67_no_optimal_algorithm`), and
     **Flagship Theorem 3** (exact optimality of `Code.zero` in `evalnStepMeasure`, irreducibility
     of the almost-everywhere quantifier in every Blum measure `ae_quantifier_necessary`, and
     kernel-checked concrete witnesses `concrete_evalnStepCheck_witnesses`,
     `concrete_cancelStep_prefix_decide`, `concrete_blum_cancellation_prefix_witnesses`).
4. **Five Live Cross-Module Bridges (this module):**
   - **`PNP.ComputablePeanoProof`:** Uses the live compiled `Nat.Partrec.Code` proof verifier
     `checkProofPeanoCode` directly as an index in `phi`, showing its step count is a total
     measured bound in every Blum measure `M`, recursively related across any two Blum measures,
     strictly separated from the compressed tier above it by `blum67_compression_theorem`, and
     contrasted with Blum speed-up predicates admitting no optimal algorithm.
   - **`PNP.FiniteAutomata`:** Shows every compiled regular DFA indicator (`FiniteAutomata.compile
     words`) is total computable with a total measured step-count function in every Blum measure
     `M`, strictly separated from arbitrarily harder `0/1` computable predicates and speed-up
     functions without optimal algorithms.
   - **`PNP.CKSAPTimeEqPSPACETheorem`:** Pairs Blum's machine-independent compression strict
     hierarchy and recursive measure relatedness with Chandra–Kozen–Stockmeyer's concrete
     `APTIME = PSPACE` simulations (`qbfATM_eval`, `aptime_pspace_simulations`).
   - **`PNP.SelfReduciblePSPACE`:** Encodes `SelfReduciblePSPACE.qbfWord` (`TQBF`) as a total
     computable `0/1` indicator `tqbfIndicator`, obtains a total measured step-count bound for it
     in every Blum measure `M`, applies Blum's Compression Theorem to strictly separate its
     complexity class, and pairs this with `SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver`.
   - **`PNP.GrandBarrierSynthesis`:** Grand capstone uniting Blum (1967) with all live bridges,
     `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`, and
     `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## Honest Prior-Art & Scope Disclosures

- **Prior art credited:**
  - Manuel Blum, *"A Machine-Independent Theory of the Complexity of Recursive Functions"*,
    *J. ACM* 14(2):322–336 (1967), `doi:10.1145/321386.321395`.
  - Mathlib's `Nat.Partrec.Code` formalization (`eval`, `evaln`, `curry`, `fixed_point₂`) by
    Mario Carneiro, providing the acceptable numbering `phi` and concrete step fuel `evaln`
    underlying `evalnStepMeasure`.
  - Meyer & Fischer (1972) and Hopcroft & Ullman (1979) for finite-table patching and streamlined
    presentations of Blum's Compression and Speed-Up proofs.
- **Scope boundary on machine-independent vs. polynomial-time complexity:**
  Blum's Compression and Speed-Up Theorems are machine-independent and hold for arbitrary Blum
  measures with unbounded computable overhead `h` and speedup `r`. They do not directly yield
  polynomial-time separations such as `P ≠ NP` or `P ≠ PSPACE`, because recursive relatedness
  (`blum67_recursive_relatedness`) allows arbitrary computable blowup between measures.
-/

namespace PNP.AxiomaticComplexityBlum67Atlas

open Encodable Denumerable
open PNP.Blum67
open FFL
open FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ## Helper: Extracting a Total Step-Count Function from Any Total Program -/

/-- For any Blum measure `M` and any program `e` computing a total function `g`, the step-count
function `M.step e` is total (`∀ x, (M.step e x).Dom`) and yields an explicit total computable
step-count function `t : ℕ → ℕ` with `∀ x, M.step e x = Part.some (t x)`. -/
theorem total_step_of_total_program (M : BlumMeasure) {e : ℕ} {g : ℕ → ℕ}
    (he : ∀ x, phi e x = Part.some (g x)) :
    ∃ t : ℕ → ℕ, Computable t ∧ (∀ x, M.step e x = Part.some (t x)) ∧
      g ∈ M.ComplexityClass t := by
  have hdom : ∀ x, (M.step e x).Dom := fun x =>
    (M.dom_iff e x).mp (by rw [he x]; exact Part.some_dom _)
  let t : ℕ → ℕ := fun x => (M.step e x).get (hdom x)
  have ht_eq : ∀ x, M.step e x = Part.some (t x) := fun x =>
    Part.eq_some_iff.mpr (Part.get_mem (hdom x))
  have ht_comp : Computable t :=
    (M.step_partrec₂.comp (Computable.const e) Computable.id).of_eq_tot fun x =>
      Part.get_mem (hdom x)
  refine ⟨t, ht_comp, ht_eq, e, he, 0, fun x _ => ⟨t x, ht_eq x, le_rfl⟩⟩

/-! ## Bridge 1: `PNP.ComputablePeanoProof` — Peano Proof Verification vs. Blum Complexity -/

/-- Total `0/1`-valued natural-number evaluator of `ComputablePeanoProof.checkProofPeanoNat` on
paired inputs `p = Nat.pair d φ`. -/
def peanoProofCheckFn (p : ℕ) : ℕ :=
  (PNP.ComputablePeanoProof.checkProofPeanoNat p.unpair.1 p.unpair.2).toNat

/-- The live compiled `Nat.Partrec.Code` verifier `checkProofPeanoCode` computes
`peanoProofCheckFn` identically on every input `p : ℕ`. -/
theorem phi_checkProofPeanoCode (p : ℕ) :
    phi (encode PNP.ComputablePeanoProof.checkProofPeanoCode) p =
      Part.some (peanoProofCheckFn p) := by
  have hpair : p = Nat.pair p.unpair.1 p.unpair.2 := (Nat.pair_unpair p).symm
  conv_lhs => rw [hpair]
  simp only [phi, ofNat_encode, peanoProofCheckFn]
  exact PNP.ComputablePeanoProof.checkProofPeanoCode_eval p.unpair.1 p.unpair.2

/-- **Bridge 1 (`blum67_peano_proof_verification_bridge`):**
In every pair of Blum complexity measures `(M₁, M₂)`:
1. The compiled `Peano` proof verifier `checkProofPeanoCode` computes `peanoProofCheckFn` with
   total measured step counts `t₁, t₂` in `M₁, M₂` that are recursively related by a single
   monotone computable function `r_rel` (`blum67_recursive_relatedness`).
2. By Blum's Compression Theorem (`blum67_compression_theorem`), `C_{M₁}(t₁)` is strictly
   contained in `C_{M₁}(fun x => h (x, t₁ x))` via an explicit `0/1`-valued computable predicate
   strictly harder than `checkProofPeanoCode` almost everywhere.
3. By Blum's Speed-Up Theorem (`blum67_speedup_theorem`), for any computable speedup `r` there
   exists a `0/1`-valued computable predicate with NO `r`-optimal algorithm in `M₁`, contrasting
   sharply with primitive-recursive `Peano` proof verification (`checkProofPeanoNat_primrec`). -/
theorem blum67_peano_proof_verification_bridge (M₁ M₂ : BlumMeasure)
    {r : ℕ × ℕ → ℕ} (hr : Computable r) :
    Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
    (∃ t₁ t₂ : ℕ → ℕ, Computable t₁ ∧ Computable t₂ ∧
      (∀ x, M₁.step (encode PNP.ComputablePeanoProof.checkProofPeanoCode) x = Part.some (t₁ x)) ∧
      (∀ x, M₂.step (encode PNP.ComputablePeanoProof.checkProofPeanoCode) x = Part.some (t₂ x)) ∧
      peanoProofCheckFn ∈ M₁.ComplexityClass t₁ ∧
      (∃ rRel : ℕ × ℕ → ℕ, Computable rRel ∧
        ∃ N : ℕ, ∀ x ≥ N, t₁ x ≤ rRel (x, t₂ x) ∧ t₂ x ≤ rRel (x, t₁ x)) ∧
      (∃ h : ℕ × ℕ → ℕ, Computable h ∧
        M₁.ComplexityClass t₁ ⊂ M₁.ComplexityClass (fun x => h (x, t₁ x)))) ∧
    (∃ f : ℕ → ℕ, Computable f ∧ (∀ x, f x ≤ 1) ∧
      ∀ i : ℕ, (∀ x, phi i x = Part.some (f x)) →
        ∃ j : ℕ, (∀ x, phi j x = Part.some (f x)) ∧
          ∃ N : ℕ, ∀ x ≥ N, ∃ ti tj,
            M₁.step i x = Part.some ti ∧ M₁.step j x = Part.some tj ∧ r (x, tj) < ti) := by
  rcases total_step_of_total_program M₁ phi_checkProofPeanoCode with ⟨t₁, ht₁_comp, ht₁_eq, hmem₁⟩
  rcases total_step_of_total_program M₂ phi_checkProofPeanoCode with ⟨t₂, ht₂_comp, ht₂_eq, _⟩
  rcases blum67_recursive_relatedness M₁ M₂ with ⟨rRel, hrRel_comp, _, _, hrRel⟩
  rcases hrRel (encode PNP.ComputablePeanoProof.checkProofPeanoCode) with ⟨Nrel, hNrel⟩
  rcases blum67_self_measured_strict_hierarchy M₁ with ⟨h, hh_comp, hhier⟩
  have hstrict := hhier (encode PNP.ComputablePeanoProof.checkProofPeanoCode) t₁ ht₁_eq
  refine ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
    ⟨t₁, t₂, ht₁_comp, ht₂_comp, ht₁_eq, ht₂_eq, hmem₁,
      ⟨rRel, hrRel_comp, Nrel, fun x hx => hNrel x hx (t₁ x) (t₂ x) (ht₁_eq x) (ht₂_eq x)⟩,
      ⟨h, hh_comp, hstrict⟩⟩,
    blum67_speedup_theorem M₁ hr⟩

/-! ## Bridge 2: `PNP.FiniteAutomata` — Regular DFA Recognition vs. Blum Hardness & Speed-Up -/

/-- Total computable `0/1` indicator for the natural-number coded regular language accepted by
`FiniteAutomata.compile words`. -/
def compiledDFAIndicator (words : List (List Bool)) (n : ℕ) : ℕ :=
  if (words.map encode).elem n then 1 else 0

/-- Membership in `compiledDFAIndicator words` corresponds exactly to acceptance by the compiled
DFA `FiniteAutomata.compile words`. -/
theorem compiledDFAIndicator_eq_one_iff (words : List (List Bool)) (n : ℕ) :
    compiledDFAIndicator words n = 1 ↔
      ∃ w : List Bool, decode₂ (List Bool) n = some w ∧
        w ∈ (PNP.FiniteAutomata.compile words).accepts := by
  unfold compiledDFAIndicator
  constructor
  · intro h1
    split_ifs at h1 with helem
    rcases List.mem_map.mp (List.mem_of_elem_eq_true helem) with ⟨w, hw, rfl⟩
    exact ⟨w, Encodable.decode₂_encode w, (PNP.FiniteAutomata.compile_accepts words w).mpr hw⟩
  · rintro ⟨w, hdec, hacc⟩
    have hw : w ∈ words := (PNP.FiniteAutomata.compile_accepts words w).mp hacc
    have hmem : n ∈ words.map encode := List.mem_map.mpr ⟨w, hw, Encodable.mem_decode₂.mp hdec⟩
    simp [hmem]

/-- `compiledDFAIndicator words` is computable for every finite word list `words`. -/
theorem compiledDFAIndicator_computable (words : List (List Bool)) :
    Computable (compiledDFAIndicator words) := by
  have helem : Computable (fun n : ℕ => (words.map encode).elem n) :=
    primrec₂_list_elem.to_comp.comp (Computable.const (words.map encode)) Computable.id
  refine (Computable.cond helem (Computable.const 1) (Computable.const 0)).of_eq fun n => ?_
  unfold compiledDFAIndicator
  cases (words.map encode).elem n <;> rfl

/-- **Bridge 2 (`blum67_finiteAutomata_bridge`):**
For every finite list `words : List (List Bool)`, every Blum measure `M`, and every computable
speedup `r`:
1. `FiniteAutomata.compile words` accepts the regular language `{w | w ∈ words}` and its coded
   indicator `compiledDFAIndicator words` belongs to `M.ComplexityClass t` for its measured step
   count `t`.
2. By Blum's Theorem 1 (`blum67_arbitrarily_complex_predicate`), there exists a `0/1` computable
   predicate strictly exceeding `t` almost everywhere for every program computing it (hence
   strictly outside `M.ComplexityClass t`), contrasting regular DFA recognition with arbitrarily
   complex computable predicates and speed-up functions without optimal algorithms. -/
theorem blum67_finiteAutomata_bridge (M : BlumMeasure) (words : List (List Bool))
    {r : ℕ × ℕ → ℕ} (hr : Computable r) :
    Language.IsRegular (PNP.FiniteAutomata.compile words).accepts ∧
    (∃ t : ℕ → ℕ, Computable t ∧
      compiledDFAIndicator words ∈ M.ComplexityClass t ∧
      ∃ f : ℕ → ℕ, Computable f ∧ (∀ x, f x ≤ 1) ∧
        f ∉ M.ComplexityClass t ∧
        (∀ e : ℕ, (∀ x, phi e x = Part.some (f x)) →
          ∃ N : ℕ, ∀ x ≥ N, ∃ s, M.step e x = Part.some s ∧ t x < s)) ∧
    (∃ fSp : ℕ → ℕ, Computable fSp ∧ (∀ x, fSp x ≤ 1) ∧
      ∀ i : ℕ, (∀ x, phi i x = Part.some (fSp x)) →
        ∃ j : ℕ, (∀ x, phi j x = Part.some (fSp x)) ∧
          ∃ N : ℕ, ∀ x ≥ N, ∃ ti tj,
            M.step i x = Part.some ti ∧ M.step j x = Part.some tj ∧ r (x, tj) < ti) := by
  have hreg : Language.IsRegular (PNP.FiniteAutomata.compile words).accepts := by
    have heq : (PNP.FiniteAutomata.compile words).accepts = {w | w ∈ words} := by
      ext w
      exact PNP.FiniteAutomata.compile_accepts words w
    rw [heq]
    exact PNP.FiniteAutomata.list_language_regular words
  rcases phi_exists_code (compiledDFAIndicator_computable words).partrec with ⟨eDFA, heDFA⟩
  have heDFA' : ∀ x, phi eDFA x = Part.some (compiledDFAIndicator words x) := fun x => by
    rw [heDFA]; rfl
  rcases total_step_of_total_program M heDFA' with ⟨t, ht_comp, _, hmem⟩
  rcases blum67_arbitrarily_complex_predicate M t ht_comp with ⟨f, hf_comp, hf01, hlb, hnot⟩
  exact ⟨hreg, ⟨t, ht_comp, hmem, f, hf_comp, hf01, hnot, hlb⟩, blum67_speedup_theorem M hr⟩

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` — Axiomatic Hierarchy vs. `APTIME = PSPACE` -/

/-- **Bridge 3 (`blum67_cks_aptime_pspace_bridge`):**
Pairs Manuel Blum's machine-independent axiomatic complexity hierarchy
(`blum67_self_measured_strict_hierarchy`, `blum67_recursive_relatedness`) with
Chandra–Kozen–Stockmeyer's concrete alternating-time / space simulation theorems
(`CKSAPTimeEqPSPACETheorem.qbfATM_eval`, `aptime_pspace_simulations`), contrasting unbounded
machine-independent compression hierarchies against explicit polynomial-time / polynomial-space
machine simulations. -/
theorem blum67_cks_aptime_pspace_bridge (M₁ M₂ : BlumMeasure) :
    (∃ h : ℕ × ℕ → ℕ, Computable h ∧
      ∀ (i : ℕ) (t : ℕ → ℕ), (∀ x, M₁.step i x = Part.some (t x)) →
        M₁.ComplexityClass t ⊂ M₁.ComplexityClass (fun x => h (x, t x))) ∧
    (∃ rRel : ℕ × ℕ → ℕ, Computable rRel ∧
      ∀ e : ℕ, ∃ N : ℕ, ∀ x ≥ N, ∀ t₁ t₂ : ℕ,
        M₁.step e x = Part.some t₁ → M₂.step e x = Part.some t₂ →
          t₁ ≤ rRel (x, t₂) ∧ t₂ ≤ rRel (x, t₁)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L →
      PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) := by
  rcases blum67_recursive_relatedness M₁ M₂ with ⟨rRel, hrRel_comp, _, _, hrRel⟩
  exact ⟨blum67_self_measured_strict_hierarchy M₁,
    ⟨rRel, hrRel_comp, hrRel⟩,
    PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1⟩

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` — `TQBF` Self-Reducibility & Blum Compression -/

/-- Total `0/1`-valued evaluator for the `PSPACE`-complete language
`SelfReduciblePSPACE.qbfWord` (`TQBF`) on natural-number coded bitstrings. -/
def tqbfIndicator (n : ℕ) : ℕ :=
  if ((decode (α := List Bool) n).map PNP.SelfReduciblePSPACE.qbfWord).getD false then 1 else 0

/-- `tqbfIndicator` is computable via `SelfReduciblePSPACE.qbfWord_primrec`. -/
theorem tqbfIndicator_computable : Computable tqbfIndicator := by
  have hdec : Computable (fun n : ℕ => decode (α := List Bool) n) := Computable.decode
  have hmap : Computable (fun n : ℕ =>
      (decode (α := List Bool) n).map PNP.SelfReduciblePSPACE.qbfWord) :=
    Computable.option_map hdec
      (PNP.SelfReduciblePSPACE.qbfWord_primrec.to_comp.comp Primrec.snd.to_comp).to₂
  have hbool : Computable (fun n : ℕ =>
      ((decode (α := List Bool) n).map PNP.SelfReduciblePSPACE.qbfWord).getD false) :=
    Computable.option_getD hmap (Computable.const false)
  refine (Computable.cond hbool (Computable.const 1) (Computable.const 0)).of_eq fun n => ?_
  unfold tqbfIndicator
  cases ((decode (α := List Bool) n).map PNP.SelfReduciblePSPACE.qbfWord).getD false <;> rfl

/-- **Bridge 4 (`blum67_tqbf_self_reducible_pspace_bridge`):**
In every Blum complexity measure `M`:
1. The `PSPACE`-complete `TQBF` indicator `tqbfIndicator` is computed by a program `e_tqbf`
   with total measured step count `t_tqbf` (`tqbfIndicator ∈ M.ComplexityClass t_tqbf`).
2. By Blum's Compression Theorem (`blum67_self_measured_strict_hierarchy`), there exists a single
   computable compression overhead `h` strictly separating `M.ComplexityClass t_tqbf` from
   `M.ComplexityClass (fun x => h (x, t_tqbf x))`.
3. This machine-independent axiomatic separation pairs directly with the repository's concrete
   non-uniform `TQBF` self-reducibility obstruction
   `SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver`. -/
theorem blum67_tqbf_self_reducible_pspace_bridge (M : BlumMeasure) :
    Computable tqbfIndicator ∧
    (∃ (eTqbf : ℕ) (tTqbf : ℕ → ℕ), Computable tTqbf ∧
      (∀ x, phi eTqbf x = Part.some (tqbfIndicator x)) ∧
      (∀ x, M.step eTqbf x = Part.some (tTqbf x)) ∧
      tqbfIndicator ∈ M.ComplexityClass tTqbf ∧
      ∃ h : ℕ × ℕ → ℕ, Computable h ∧
        M.ComplexityClass tTqbf ⊂ M.ComplexityClass (fun x => h (x, tTqbf x))) ∧
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) := by
  rcases phi_exists_code tqbfIndicator_computable.partrec with ⟨eTqbf, heTqbf⟩
  have heTqbf' : ∀ x, phi eTqbf x = Part.some (tqbfIndicator x) := fun x => by
    rw [heTqbf]; rfl
  rcases total_step_of_total_program M heTqbf' with ⟨tTqbf, ht_comp, ht_eq, hmem⟩
  rcases blum67_self_measured_strict_hierarchy M with ⟨h, hh_comp, hhier⟩
  exact ⟨tqbfIndicator_computable,
    ⟨eTqbf, tTqbf, ht_comp, heTqbf', ht_eq, hmem, h, hh_comp, hhier eTqbf tTqbf ht_eq⟩,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Grand Atlas Capstone -/

/-- **Bridge 5a (`axiomatic_complexity_blum67_unconditional_atlas`):**
Unconditional grand capstone (requiring no consistency assumption on `Peano`) uniting:
1. Concrete verified `evalnStepMeasure : BlumMeasure`, `s-m-n`, and Kleene's Recursion Theorem;
2. Blum's Theorem 1 (arbitrarily complex `0/1` computable predicates) and Theorem 2 (recursive
   relatedness of any two Blum measures);
3. Blum's Compression Theorem and strict complexity hierarchy (`C_Φ(g) ⊊ C_Φ(h(·, g(·)))`);
4. Blum's Speed-Up Theorem (`blum67_speedup_theorem`), exact optimality sharpness of `Code.zero`
   in `evalnStepMeasure`, irreducibility of the almost-everywhere quantifier in every Blum measure
   (`ae_quantifier_necessary`), and kernel-checked concrete witnesses;
5. All live repository bridges (`ComputablePeanoProof`, `FiniteAutomata`, `SelfReduciblePSPACE`,
   `CKSAPTimeEqPSPACETheorem`) together with
   `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`. -/
theorem axiomatic_complexity_blum67_unconditional_atlas :
    -- (1) Concrete verified Blum measure, s-m-n, and Kleene's Recursion Theorem
    ((∀ e x, (phi e x).Dom ↔ (evalnStepMeasure.step e x).Dom) ∧
      (∀ e a x, phi (smnCode e a) x = phi e (Nat.pair a x)) ∧
      (∀ {F : ℕ → ℕ →. ℕ}, Partrec₂ F → ∃ e : ℕ, phi e = F e)) ∧
    -- (2) Blum's Theorem 1 & Theorem 2
    ((∀ (M : BlumMeasure) (g : ℕ → ℕ), Computable g →
        ∃ f : ℕ → ℕ, Computable f ∧ (∀ x, f x ≤ 1) ∧ f ∉ M.ComplexityClass g) ∧
      (∀ (M₁ M₂ : BlumMeasure),
        ∃ r : ℕ × ℕ → ℕ, Computable r ∧
          ∀ e : ℕ, ∃ N : ℕ, ∀ x ≥ N, ∀ t₁ t₂ : ℕ,
            M₁.step e x = Part.some t₁ → M₂.step e x = Part.some t₂ →
              t₁ ≤ r (x, t₂) ∧ t₂ ≤ r (x, t₁))) ∧
    -- (3) Blum's Compression Theorem & strict complexity hierarchy
    (∀ (M : BlumMeasure) (γ : MeasuredSet),
      ∃ h : ℕ × ℕ → ℕ, Computable h ∧
        ∀ (i : ℕ) (g : ℕ → ℕ), (∀ x, γ.fn i x = Part.some (g x)) →
          M.ComplexityClass g ⊂ M.ComplexityClass (fun x => h (x, g x))) ∧
    -- (4) Blum's Speed-Up Theorem & sharpness counterexamples + concrete witnesses
    ((∀ (M : BlumMeasure) {r : ℕ × ℕ → ℕ}, Computable r →
        ∃ f : ℕ → ℕ, Computable f ∧ (∀ x, f x ≤ 1) ∧
          ∀ i : ℕ, (∀ x, phi i x = Part.some (f x)) →
            ∃ j : ℕ, (∀ x, phi j x = Part.some (f x)) ∧
              ∃ N : ℕ, ∀ x ≥ N, ∃ ti tj,
                M.step i x = Part.some ti ∧ M.step j x = Part.some tj ∧ r (x, tj) < ti) ∧
      (∀ {r : ℕ × ℕ → ℕ}, (∀ x y, y ≤ r (x, y)) →
        ¬ (∀ i : ℕ, (∀ x, phi i x = Part.some 0) →
            ∃ j : ℕ, (∀ x, phi j x = Part.some 0) ∧
              ∃ N : ℕ, ∀ x ≥ N, ∃ ti tj,
                evalnStepMeasure.step i x = Part.some ti ∧
                evalnStepMeasure.step j x = Part.some tj ∧ r (x, tj) < ti)) ∧
      (∀ (M : BlumMeasure) {f : ℕ → ℕ}, Computable f →
        ∀ {r : ℕ × ℕ → ℕ}, (∀ x y, y ≤ r (x, y)) →
          ∃ i₀ : ℕ, (∀ x, phi i₀ x = Part.some (f x)) ∧
            ∀ j : ℕ, (∀ x, phi j x = Part.some (f x)) →
              ¬ (∀ x, ∃ ti tj, M.step i₀ x = Part.some ti ∧ M.step j x = Part.some tj ∧
                  r (x, tj) < ti)) ∧
      diagCancelList evalnStepMeasure (fun x => x + 1) 4 = [3, 2, 1, 0]) ∧
    -- (5) Live Peano, FiniteAutomata, CKS, SelfReduciblePSPACE, & GrandBarrierSynthesis bridges
    (Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
      Language.IsRegular (PNP.FiniteAutomata.compile ([[]] : List (List Bool))).accepts ∧
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
          PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
      Computable tqbfIndicator ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  refine ⟨⟨evalnStepMeasure.dom_iff, phi_smnCode, fun hF => kleene_rec_theorem hF⟩,
    ⟨fun M g hg => by
        rcases blum67_arbitrarily_complex_predicate M g hg with ⟨f, hf, h01, _, hnot⟩
        exact ⟨f, hf, h01, hnot⟩,
      fun M₁ M₂ => by
        rcases blum67_recursive_relatedness M₁ M₂ with ⟨r, hr, _, _, hrel⟩
        exact ⟨r, hr, hrel⟩⟩,
    fun M γ => blum67_compression_strict_hierarchy M γ,
    ⟨fun M _ hr => blum67_speedup_theorem M hr,
      fun hr => (evalnStep_zero_no_speedup hr).2.2,
      fun M _ hf _ hr => ae_quantifier_necessary M hf hr 0,
      concrete_blum_cancellation_prefix_witnesses.2.2.2.2⟩,
    ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
      (blum67_finiteAutomata_bridge evalnStepMeasure ([[]] : List (List Bool))
        (Computable.const 0)).1,
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval,
      tqbfIndicator_computable,
      PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩⟩

/-- **Bridge 5b (`axiomatic_complexity_blum67_grand_barrier_synthesis`):**
Full synthesis pairing `axiomatic_complexity_blum67_unconditional_atlas` with the repository's
four-barrier synthesis (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`) under
`[Entailment.Consistent Peano]`, juxtaposing Blum's machine-independent axiomatic lower bounds
(which hold unconditionally over every acceptable numbering and Blum measure) with the four
formal barriers governing concrete polynomial-time separations (relativization, natural proofs,
indirect diagonalization, and Williams/meta-complexity frontiers). -/
theorem axiomatic_complexity_blum67_grand_barrier_synthesis
    [Entailment.Consistent Peano] :
    (∀ (M : BlumMeasure) (γ : MeasuredSet),
      ∃ h : ℕ × ℕ → ℕ, Computable h ∧
        ∀ (i : ℕ) (g : ℕ → ℕ), (∀ x, γ.fn i x = Part.some (g x)) →
          M.ComplexityClass g ⊂ M.ComplexityClass (fun x => h (x, g x))) ∧
    (∀ (M : BlumMeasure) {r : ℕ × ℕ → ℕ}, Computable r →
      ∃ f : ℕ → ℕ, Computable f ∧ (∀ x, f x ≤ 1) ∧
        ∀ i : ℕ, (∀ x, phi i x = Part.some (f x)) →
          ∃ j : ℕ, (∀ x, phi j x = Part.some (f x)) ∧
            ∃ N : ℕ, ∀ x ≥ N, ∃ ti tj,
              M.step i x = Part.some ti ∧ M.step j x = Part.some tj ∧ r (x, tj) < ti) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨axiomatic_complexity_blum67_unconditional_atlas.2.2.1,
    axiomatic_complexity_blum67_unconditional_atlas.2.2.2.1.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.AxiomaticComplexityBlum67Atlas
