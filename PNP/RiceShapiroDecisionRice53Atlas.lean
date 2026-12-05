/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Rice53RiceShapiroTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Rice (1953) and the Rice–Shapiro Decision Atlas

This capstone atlas assembles the four-module formalization of H. G. Rice,
*Classes of recursively enumerable sets and their decision problems*,
Transactions of the American Mathematical Society 74(2):358–366 (March 1953),
`doi:10.1090/s0002-9947-1953-0053041-6`, along the dependency chain
`Rice53IndexSetAndRecursionCore` → `Rice53RicesTheoremCore` → `Rice53RiceShapiroTheorem` →
`RiceShapiroDecisionRice53Atlas`, and connects it via five verified bridges to existing
arithmetized proof, finite-automata, `PSPACE`, alternating-machine, and barrier-synthesis
modules in the repository.

## Honest Prior-Art Disclosure and Scope Notes

- **Mathlib prior art:** This development builds directly on Mathlib's concrete Gödel-numbered
  partial recursive functions (`Nat.Partrec.Code`) in `Mathlib.Computability.PartrecCode`,
  `Mathlib.Computability.RE`, `Mathlib.Computability.Reduce`, and `Mathlib.Computability.Halting`
  (Mario Carneiro), which already formalize `s-m-n`, Kleene's second recursion theorem,
  halting-problem undecidability, and the basic uncomputability form of Rice's theorem
  (`ComputablePred.rice` and `ComputablePred.rice₂`).
- **Other proof assistants:** Classic computability theory—including Rice's theorem, the
  Rice–Shapiro theorem, and arithmetical index-set classifications—has also been mechanized in
  other proof-assistant ecosystems, including Coq (the Coq Library of Undecidability Proofs)
  and Isabelle/HOL computability developments.
- **Scope note on arithmetical hierarchy levels:** This four-module chain proves the full
  bidirectional Rice–Shapiro characterization (`REPred (IndexSet 𝒜) ↔ IsEffectivelyOpen 𝒜`),
  the sharp `K` / `Kᶜ` many-one reductions, the strict `RE \ co-RE` vs. `co-RE \ RE` dichotomy
  (`NONEMPTY`, `EMPTY`, `HAS_AT_LEAST_K k` for `k ≥ 1`), and unconditional non-membership
  `FIN, INF, TOT, COFIN, EQ_L L ∉ RE ∪ co-RE` (for nonempty RE `L`). Full `Σ₂`/`Π₂`-completeness
  via universal `Σ₂`/`Π₂` reductions is a standard extension beyond the `RE`/`co-RE` level
  proved here.

## Pillars and Five Cross-Module Bridges

1. **Index Sets, Finite-Set Bitmasks & Recursion Core (`PNP.Rice53IndexSetAndRecursionCore`):**
   Concrete `phi`, `W`, `WStage`, `IndexSet`, `FnIndexSet`, bijective `finsetCode`/`decodeFinset`,
   primitive-recursive `codeOfBitmask`/`codeOfFinset`, `smn`, `kleene_fixed_point`, `K`, and
   `ManyOneRed`.
2. **Rice's Theorem & `RE`/`co-RE` Dichotomy (`PNP.Rice53RicesTheoremCore`):**
   Sharp `K`/`Kᶜ` many-one reductions, dual proofs (reduction + Kleene fixed point) of Rice's
   Theorem for sets and partial functions, and `NONEMPTY ∈ RE \ co-RE`, `EMPTY ∈ co-RE \ RE`.
3. **Rice–Shapiro Theorem & Arithmetical Classification (`PNP.Rice53RiceShapiroTheorem`):**
   Full equivalence `REPred (IndexSet 𝒜) ↔ IsEffectivelyOpen 𝒜`, classification of `FIN`,
   `INF`, `TOT`, `COFIN`, `EQ_L`, and `HAS_AT_LEAST_K`, plus kernel-verified concrete
   `Nat.Partrec.Code` witnesses.
4. **Five Verified Cross-Module Bridges (Sections 1–5 below):**
   - **Section 1 (`PNP.ComputablePeanoProof`):** Primitive-recursive `Peano` proof checking and
     `REPred` provability vs. semantic undecidability and non-reducibility of `IndexSet 𝒜` to
     `badCode`.
   - **Section 2 (`PNP.FiniteAutomata`):** Decidable emptiness and equivalence for compiled
     finite-word DFAs vs. `EMPTY ∈ co-RE \ RE` for `Nat.Partrec.Code`.
   - **Section 3 (`PNP.SelfReduciblePSPACE`):** Decidable `bstarQBF` (`ComputablePred`) vs.
     non-reducibility of nontrivial `IndexSet 𝒜`, paired with `no_uniform_qbf_collapsing_solver`.
   - **Section 4 (`PNP.CKSAPTimeEqPSPACETheorem`):** Complement-closed `APTIME = PSPACE` and
     linear-depth `TQBF` vs. non-complement-closed `REPred` and `FIN, TOT ∉ RE ∪ co-RE`.
   - **Section 5 (`PNP.GrandBarrierSynthesis`):** Extensional semantic undecidability under
     Rice–Shapiro juxtaposed with white-box non-extensionality (`compileTableauWord`) inside
     the four-barrier synthesis.
-/

namespace PNP.Rice53

open Encodable Denumerable
open Nat.Partrec (Code)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ## Section 1: Bridge to `PNP.ComputablePeanoProof` -/

/-- The set of Gödel codes of sentences provable in `Peano` arithmetic:
`ProvablePeano := { φ : ℕ | ∃ d : ℕ, Proof Peano d φ }`. -/
def ProvablePeano : Set ℕ :=
  { φ : ℕ | ∃ d : ℕ, Proof (V := Nat) Peano d φ }

/-- Provability in `Peano` arithmetic is recursively enumerable (`REPred ProvablePeano`),
obtained by unbounded search over the primitive-recursive proof-checking predicate
`PNP.ComputablePeanoProof.primrecPred_proof_peano`. -/
theorem provablePeano_isRE : REPred ProvablePeano := by
  have hComp : ComputablePred (fun p : ℕ × ℕ => Proof (V := Nat) Peano p.1 p.2) :=
    PNP.ComputablePeanoProof.primrecPred_proof_peano.computablePred
  obtain ⟨f, hfComp, hfEq⟩ := ComputablePred.computable_iff.mp hComp
  have hSwap : Computable (fun p : ℕ × ℕ => f (p.2, p.1)) :=
    hfComp.comp (Computable.snd.pair Computable.fst)
  let pred : ℕ → ℕ →. Bool := fun φ d => Part.some (f (d, φ))
  have hSearch : Partrec (fun φ : ℕ => Nat.rfind (pred φ)) :=
    Partrec.rfind hSwap.partrec
  refine hSearch.dom_re.of_eq fun φ => ?_
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨d, hd, _⟩
    have htrue : f (d, φ) = true := by
      simpa [pred, Part.mem_some_iff] using hd
    have hiff : Proof (V := Nat) Peano d φ ↔ (f (d, φ) : Prop) := of_eq (congrFun hfEq (d, φ))
    exact ⟨d, hiff.mpr htrue⟩
  · rintro ⟨d, hd⟩
    have hiff : Proof (V := Nat) Peano d φ ↔ (f (d, φ) : Prop) := of_eq (congrFun hfEq (d, φ))
    refine ⟨d, ?_, fun _ => trivial⟩
    simpa [pred, Part.mem_some_iff] using hiff.mp hd

/-- No nontrivial extensional index set `IndexSet 𝒜` many-one reduces to the primitive-recursive
`Peano` contradiction-proof predicate `PNP.FiniteObstruction.badCode`. -/
theorem indexSet_not_manyOneRed_badCode {𝒜 : Set (Set ℕ)}
    (hNontriv : (∃ e₁ : ℕ, W e₁ ∈ 𝒜) ∧ (∃ e₂ : ℕ, W e₂ ∉ 𝒜)) :
    ¬ ManyOneRed (IndexSet 𝒜) PNP.FiniteObstruction.badCode := by
  intro hRed
  exact rice53_rices_theorem_sets hNontriv
    (hRed.computable_of PNP.ComputablePeanoProof.primrecPred_badCode.computablePred)

/-- **Bridge 1 (`PNP.ComputablePeanoProof`):** Syntactic `Peano` proof verification is
primitive recursive (`ComputablePred`) and `Peano` provability is `REPred`, whereas every
nontrivial semantic index set `IndexSet 𝒜` fails to many-one reduce to `badCode`, `Kᶜ ∉ RE`,
and `FIN, TOT ∉ RE ∪ co-RE`. -/
theorem bridge_computablePeanoProof :
    ComputablePred (fun p : ℕ × ℕ => Proof (V := Nat) Peano p.1 p.2) ∧
    ComputablePred PNP.FiniteObstruction.badCode ∧
    REPred ProvablePeano ∧
    (∀ 𝒜 : Set (Set ℕ), ((∃ e₁ : ℕ, W e₁ ∈ 𝒜) ∧ (∃ e₂ : ℕ, W e₂ ∉ 𝒜)) →
      ¬ ManyOneRed (IndexSet 𝒜) PNP.FiniteObstruction.badCode) ∧
    (¬ REPred Kᶜ ∧ (¬ REPred TOT ∧ ¬ REPred TOTᶜ)) :=
  ⟨PNP.ComputablePeanoProof.primrecPred_proof_peano.computablePred,
   PNP.ComputablePeanoProof.primrecPred_badCode.computablePred,
   provablePeano_isRE,
   fun _ h => indexSet_not_manyOneRed_badCode h,
   ⟨K_compl_not_isRE, TOT_not_re_not_core⟩⟩

/-! ## Section 2: Bridge to `PNP.FiniteAutomata` -/

/-- A compiled finite-word DFA (`PNP.FiniteAutomata.compile words`) accepts the empty language
if and only if `words = []`. -/
theorem compiledDFA_accepts_empty_iff {α : Type} [DecidableEq α] (words : List (List α)) :
    (PNP.FiniteAutomata.compile words).accepts = ∅ ↔ words = [] := by
  constructor
  · intro hEmpty
    cases words with
    | nil => rfl
    | cons w ws =>
      have hw : w ∈ (PNP.FiniteAutomata.compile (w :: ws)).accepts :=
        (PNP.FiniteAutomata.compile_accepts (w :: ws) w).mpr (by simp)
      rw [hEmpty] at hw
      exact False.elim hw
  · rintro rfl
    ext x
    rw [PNP.FiniteAutomata.compile_accepts]
    exact ⟨fun h => False.elim (List.not_mem_nil h), False.elim⟩

/-- Two compiled finite-word DFAs accept the same language iff their word lists have the same
elements. -/
theorem compiledDFA_accepts_eq_iff {α : Type} [DecidableEq α] (w₁ w₂ : List (List α)) :
    (PNP.FiniteAutomata.compile w₁).accepts = (PNP.FiniteAutomata.compile w₂).accepts ↔
      ∀ x : List α, x ∈ w₁ ↔ x ∈ w₂ := by
  constructor
  · intro h x
    rw [← PNP.FiniteAutomata.compile_accepts w₁ x, ← PNP.FiniteAutomata.compile_accepts w₂ x, h]
  · intro h
    ext x
    rw [PNP.FiniteAutomata.compile_accepts w₁ x, PNP.FiniteAutomata.compile_accepts w₂ x]
    exact h x

/-- Semantic equivalence of two compiled finite-word DFAs is decidable. -/
def compiledDFA_equiv_decidable {α : Type} [DecidableEq α] (w₁ w₂ : List (List α)) :
    Decidable ((PNP.FiniteAutomata.compile w₁).accepts =
      (PNP.FiniteAutomata.compile w₂).accepts) :=
  decidable_of_iff
    ((∀ x ∈ w₁, x ∈ w₂) ∧ (∀ x ∈ w₂, x ∈ w₁))
    (by
      rw [compiledDFA_accepts_eq_iff]
      exact ⟨fun ⟨h₁, h₂⟩ x => ⟨h₁ x, h₂ x⟩, fun h => ⟨fun x hx => (h x).mp hx,
        fun x hx => (h x).mpr hx⟩⟩)

/-- Emptiness of compiled Boolean-alphabet DFAs is a computable predicate
(`ComputablePred`). -/
theorem compiledDFA_empty_computablePred :
    ComputablePred (fun words : List (List Bool) =>
      (PNP.FiniteAutomata.compile words).accepts = ∅) := by
  have hPrim : PrimrecPred (fun words : List (List Bool) => words = []) :=
    Primrec.eq.comp Primrec.id (Primrec.const [])
  exact hPrim.computablePred.of_eq fun words => (compiledDFA_accepts_empty_iff words).symm

/-- **Bridge 2 (`PNP.FiniteAutomata`):** Semantic emptiness and equivalence are decidable
(`ComputablePred` / `Decidable`) for compiled finite-state DFAs recognizing finite languages,
contrasting sharply with Turing-complete `Nat.Partrec.Code` where `EMPTY = { e | W e = ∅ }`
is `co-RE \ RE` and every nontrivial `IndexSet 𝒜` is uncomputable. -/
theorem bridge_finiteAutomata :
    ComputablePred (fun words : List (List Bool) =>
      (PNP.FiniteAutomata.compile words).accepts = ∅) ∧
    (∀ w₁ w₂ : List (List Bool),
      Nonempty (Decidable ((PNP.FiniteAutomata.compile w₁).accepts =
        (PNP.FiniteAutomata.compile w₂).accepts))) ∧
    (∀ words : List (List Bool),
      Language.IsRegular ({ input | input ∈ words } : Language Bool)) ∧
    (REPred EMPTYᶜ ∧ ¬ REPred EMPTY ∧ ¬ ComputablePred EMPTY) ∧
    (∀ 𝒜 : Set (Set ℕ), ((∃ e₁ : ℕ, W e₁ ∈ 𝒜) ∧ (∃ e₂ : ℕ, W e₂ ∉ 𝒜)) →
      ¬ ComputablePred (IndexSet 𝒜)) :=
  ⟨compiledDFA_empty_computablePred,
   fun w₁ w₂ => ⟨compiledDFA_equiv_decidable w₁ w₂⟩,
   fun words => PNP.FiniteAutomata.list_language_regular words,
   rice53_empty_in_core_not_re,
   fun _ h => rice53_rices_theorem_sets h⟩

/-! ## Section 3: Bridge to `PNP.SelfReduciblePSPACE` -/

/-- The canonical `PSPACE` oracle `PNP.SelfReduciblePSPACE.bstarQBF` defines a computable
predicate on binary words (`ComputablePred`), directly from `bstarQBF_primrec`. -/
theorem bstarQBF_computablePred :
    ComputablePred (fun w : List Bool => PNP.SelfReduciblePSPACE.bstarQBF w = true) :=
  (Primrec.eq.comp PNP.SelfReduciblePSPACE.bstarQBF_primrec (Primrec.const true)).computablePred

/-- No nontrivial semantic index set `IndexSet 𝒜` many-one reduces to the decidable `PSPACE`
oracle predicate `bstarQBF`. -/
theorem indexSet_not_manyOneReducible_bstarQBF {𝒜 : Set (Set ℕ)}
    (hNontriv : (∃ e₁ : ℕ, W e₁ ∈ 𝒜) ∧ (∃ e₂ : ℕ, W e₂ ∉ 𝒜)) :
    ¬ ManyOneReducible (IndexSet 𝒜)
      (fun w : List Bool => PNP.SelfReduciblePSPACE.bstarQBF w = true) := by
  intro hRed
  exact rice53_rices_theorem_sets hNontriv
    (ComputablePred.computable_of_manyOneReducible hRed bstarQBF_computablePred)

/-- **Bridge 3 (`PNP.SelfReduciblePSPACE`):** Juxtaposes decidable `PSPACE` (`bstarQBF` is
`ComputablePred`) and the relativized non-uniformity barrier `no_uniform_qbf_collapsing_solver`
against Rice's non-reducibility of nontrivial `IndexSet 𝒜` to `bstarQBF` and the non-`RE ∪ co-RE`
status of `FIN` and `TOT`. -/
theorem bridge_selfReduciblePSPACE :
    ComputablePred (fun w : List Bool => PNP.SelfReduciblePSPACE.bstarQBF w = true) ∧
    (∀ 𝒜 : Set (Set ℕ), ((∃ e₁ : ℕ, W e₁ ∈ 𝒜) ∧ (∃ e₂ : ℕ, W e₂ ∉ 𝒜)) →
      ¬ ManyOneReducible (IndexSet 𝒜)
        (fun w : List Bool => PNP.SelfReduciblePSPACE.bstarQBF w = true)) ∧
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) =
            some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    ((¬ REPred FIN ∧ ¬ REPred FINᶜ) ∧ (¬ REPred TOT ∧ ¬ REPred TOTᶜ)) :=
  ⟨bstarQBF_computablePred,
   fun _ h => indexSet_not_manyOneReducible_bstarQBF h,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
   ⟨FIN_not_re_not_core, TOT_not_re_not_core⟩⟩

/-! ## Section 4: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):** Contrasts resource-bounded complexity
classes—where `APTIME` is closed under complement (`aptime_compl`), `PSPACE ⊆ NPSPACE`, and
`TQBF` is decided in linear depth (`qbf_in_dspace`)—with unbounded computability where `REPred`
is NOT closed under complement (`NONEMPTY ∈ RE \ co-RE`, `EMPTY ∈ co-RE \ RE`) and `FIN`,
`INF`, `TOT`, `COFIN` escape `RE ∪ co-RE` altogether under Rice–Shapiro. -/
theorem bridge_cksAPTimeEqPSPACE :
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval PNP.CKSAPTimeEqPSPACETheorem.qbfATM ⟨qs, f⟩
        qs.length [] = PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∃ S : Set ℕ, REPred S ∧ ¬ REPred Sᶜ) ∧
    (∃ S : Set ℕ, REPred Sᶜ ∧ ¬ REPred S) ∧
    (∃ S : Set ℕ, ¬ REPred S ∧ ¬ REPred Sᶜ) :=
  ⟨⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩,
   fun qs f => (PNP.CKSAPTimeEqPSPACETheorem.qbf_in_dspace qs f).1,
   ⟨NONEMPTY, rice53_nonempty_in_re_not_core.1, rice53_nonempty_in_re_not_core.2.1⟩,
   ⟨EMPTY, rice53_empty_in_core_not_re.1, rice53_empty_in_core_not_re.2.1⟩,
   ⟨TOT, TOT_not_re_not_core.1, TOT_not_re_not_core.2⟩⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Connects the extensionality barrier of Rice
and Rice–Shapiro—where every nontrivial extensional property of programs is undecidable and
RE index sets are precisely the effectively Scott-open families—directly to the white-box
non-extensionality witness (`compileTableauWord p₁ ≠ compileTableauWord p₂` for extensionally
identical programs `p₁, p₂`) inside `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem bridge_grandBarrierSynthesis [Entailment.Consistent Peano] :
    (∃ p₁ p₂ : BinaryMachine.Program,
      (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat) (w : PNP.GrandBarrierSynthesis.Word),
        w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
        SATCertificate.compileTableauWord p₁ x m T ≠
          SATCertificate.compileTableauWord p₂ x m T)) ∧
    (∀ 𝒜 : Set (Set ℕ), ((∃ e₁ : ℕ, W e₁ ∈ 𝒜) ∧ (∃ e₂ : ℕ, W e₂ ∉ 𝒜)) →
      ¬ ComputablePred (IndexSet 𝒜)) ∧
    (∀ ℱ : Set (ℕ →. ℕ), ((∃ e₁ : ℕ, phi e₁ ∈ ℱ) ∧ (∃ e₂ : ℕ, phi e₂ ∉ ℱ)) →
      ¬ ComputablePred (FnIndexSet ℱ)) ∧
    (∀ 𝒜 : Set (Set ℕ), REPred (IndexSet 𝒜) ↔ IsEffectivelyOpen 𝒜) :=
  ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.2,
   fun _ h => rice53_rices_theorem_sets h,
   fun _ h => rice53_rices_theorem_fns h,
   rice53_rice_shapiro_theorem⟩

/-! ## Section 6: Grand Atlas Synthesis -/

/-- **Capstone Rice (1953) & Rice–Shapiro Grand Atlas Synthesis:** Bundles all three core
flagship theorems (Rice's Theorem for sets and functions, the bidirectional Rice–Shapiro
Theorem, and the exact `RE`/`co-RE`/non-`RE∪co-RE` classification with concrete witnesses)
together with all five verified cross-module bridges. -/
theorem rice53_shapiro_grand_atlas_synthesis [Entailment.Consistent Peano] :
    -- Pillar 1: Rice's Theorem (sets & functions) + strict RE/co-RE dichotomy
    ((∀ 𝒜 : Set (Set ℕ), ((∃ e₁ : ℕ, W e₁ ∈ 𝒜) ∧ (∃ e₂ : ℕ, W e₂ ∉ 𝒜)) →
        ¬ ComputablePred (IndexSet 𝒜)) ∧
      (∀ ℱ : Set (ℕ →. ℕ), ((∃ e₁ : ℕ, phi e₁ ∈ ℱ) ∧ (∃ e₂ : ℕ, phi e₂ ∉ ℱ)) →
        ¬ ComputablePred (FnIndexSet ℱ)) ∧
      (REPred NONEMPTY ∧ ¬ REPred NONEMPTYᶜ ∧ ¬ ComputablePred NONEMPTY) ∧
      (REPred EMPTYᶜ ∧ ¬ REPred EMPTY ∧ ¬ ComputablePred EMPTY)) ∧
    -- Pillar 2: Bidirectional Rice–Shapiro Characterization
    (∀ 𝒜 : Set (Set ℕ), REPred (IndexSet 𝒜) ↔ IsEffectivelyOpen 𝒜) ∧
    -- Pillar 3: Arithmetical Classification (`FIN`, `INF`, `TOT`, `COFIN`, `HAS_AT_LEAST_K`)
    --           & Concrete Witnesses
    ((¬ REPred FIN ∧ ¬ REPred FINᶜ) ∧
      (¬ REPred INF ∧ ¬ REPred INFᶜ) ∧
      (¬ REPred TOT ∧ ¬ REPred TOTᶜ) ∧
      (¬ REPred COFIN ∧ ¬ REPred COFINᶜ) ∧
      (∀ k : ℕ, 1 ≤ k →
        REPred (HAS_AT_LEAST_K k) ∧ ¬ REPred (HAS_AT_LEAST_K k)ᶜ ∧
          ¬ ComputablePred (HAS_AT_LEAST_K k)) ∧
      (encode emptyCode ∈ EMPTY ∧ encode emptyCode ∈ FIN ∧
        encode singletonZeroCode ∈ NONEMPTY ∧ encode singletonZeroCode ∈ FIN ∧
        encode univCode ∈ TOT ∧ encode univCode ∈ INF ∧ encode univCode ∈ COFIN ∧
        encode (codeOfFinset ({1, 3} : Finset ℕ)) ∈ FIN ∧
        encode (codeOfFinset ({1, 3} : Finset ℕ)) ∈ HAS_AT_LEAST_K 2 ∧
        encode (codeOfFinset ({1, 3} : Finset ℕ)) ∉ HAS_AT_LEAST_K 3)) ∧
    -- Pillar 4: Five Cross-Module Bridges
    (REPred ProvablePeano ∧
      ComputablePred (fun words : List (List Bool) =>
        (PNP.FiniteAutomata.compile words).accepts = ∅) ∧
      ComputablePred (fun w : List Bool => PNP.SelfReduciblePSPACE.bstarQBF w = true) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
      (∃ p₁ p₂ : BinaryMachine.Program,
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat)
            (w : PNP.GrandBarrierSynthesis.Word), w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
          SATCertificate.compileTableauWord p₁ x m T ≠
            SATCertificate.compileTableauWord p₂ x m T))) :=
  ⟨⟨fun _ h => rice53_rices_theorem_sets h,
    fun _ h => rice53_rices_theorem_fns h,
    rice53_nonempty_in_re_not_core,
    rice53_empty_in_core_not_re⟩,
   rice53_rice_shapiro_theorem,
   rice53_classification_and_witnesses,
   ⟨bridge_computablePeanoProof.2.2.1,
    bridge_finiteAutomata.1,
    bridge_selfReduciblePSPACE.1,
    bridge_cksAPTimeEqPSPACE.1.2,
    bridge_grandBarrierSynthesis.1⟩⟩

end PNP.Rice53
