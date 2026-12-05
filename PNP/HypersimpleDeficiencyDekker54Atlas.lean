/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Dekker54ReducibilitySeparationTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Post (1944) Simple Sets and Dekker (1954) Hypersimple Deficiency Atlas

This capstone atlas assembles the four-module formalization of:

- **J. C. E. Dekker**, *A theorem on hypersimple sets*, Proceedings of the American Mathematical
  Society 5(5):791–796 (1954), `doi:10.1090/s0002-9939-1954-0063995-6`, and
- **Emil L. Post**, *Recursively enumerable sets of positive integers and their decision problems*,
  Bulletin of the American Mathematical Society 50(5):284–316 (1944),
  `doi:10.1090/s0002-9904-1944-08111-1`,

along the dependency chain
`Dekker54SimpleSetAndPostCore` → `Dekker54DeficiencyHypersimpleCore` →
`Dekker54ReducibilitySeparationTheorem` → `HypersimpleDeficiencyDekker54Atlas`,
and connects it via five verified cross-module bridges to arithmetized Peano proof checking,
finite automata, self-reducible `PSPACE`, alternating time/space equality, and the four-barrier
synthesis in this repository.

## Honest Prior-Art Disclosure and Scope Notes

- **Classical mathematical landmarks:** Post (1944) introduced simple and hypersimple sets,
  proved that simple sets cannot be many-one complete and hypersimple sets cannot be truth-table
  complete, and posed Post's Problem (whether there exists an RE set strictly between computable
  sets and `K` under Turing reducibility). Dekker (1954) proved via deficiency sets that every
  non-computable RE Turing degree—including the Turing-complete degree of `K`—contains a
  hypersimple set, showing that hypersimplicity alone cannot resolve Post's Problem for Turing
  reducibility. The full Turing-degree resolution of Post's Problem was achieved independently
  by **R. M. Friedberg** (1957) and **A. A. Muchnik** (1956) via the finite-injury priority
  method, which lies outside the structural immunity and deficiency-set scope formalized here.
- **Mathlib prior art:** This development builds directly on Mathlib's concrete Gödel-numbered
  partial recursive functions (`Nat.Partrec.Code` in `Mathlib.Computability.PartrecCode`,
  `Mathlib.Computability.RE`, `Mathlib.Computability.Reduce`, `Mathlib.Computability.Halting`,
  authored by Mario Carneiro and Minchao Wu) and Mathlib's Kleene oracle computability and
  Turing degrees (`Mathlib.Computability.RecursiveIn` and `Mathlib.Computability.TuringDegree`,
  authored by Tanner Duve and Elan Roth).
- **Complexity-theoretic prior art (`cslib-frontier`):** Complexity-bounded immunity notions
  (such as `Classes/Immune` in `cslib-frontier`) study resource-bounded immunity against
  polynomial-time or complexity-class subsets, which is complementary to the classical
  unbounded computability immunity, simplicity, hyperimmunity, hypersimplicity, and deficiency
  sets formalized here.

## Pillars and Five Cross-Module Bridges

1. **Post (1944) Simple Sets & Strong Arrays (`PNP.Dekker54SimpleSetAndPostCore`):**
   Concrete `W e`, `IsRE`, `K`, `ManyOneRed`, bijective finite-set bitmasks, `StrongArray`,
   `IsImmune`, `IsSimple`, `IsHyperimmune` (with principal-enumeration non-majorization
   equivalence), `IsHypersimple`, constructive `postSimpleSet`, and `not_manyOneRed_K_of_isSimple`.
2. **Dekker (1954) Deficiency Sets & Exact Turing Equivalence
   (`PNP.Dekker54DeficiencyHypersimpleCore`):**
   Injective computable enumeration of every infinite RE set, `deficiencySet f`, hypersimplicity
   of `deficiencySet f` for every non-computable RE set `A`, concrete Mathlib-native Kleene
   oracle reductions in both directions proving `deficiencySet f ≡_T A`, and the concrete
   Turing-complete hypersimple witness `dekkerDeficiencyK ≡_T K`.
3. **Truth-Table Reducibility & Strict `≤_m ⊊ ≤_tt ⊊ ≤_T` Separation
   (`PNP.Dekker54ReducibilitySeparationTheorem`):**
   Concrete `TTRed` with `ManyOneRed → TTRed → TuringRed`, transitivity, complement closure,
   Post's non-`tt`-completeness of hypersimple sets (`¬ TTRed K dekkerDeficiencyK`), constructive
   `ttCompleteSimpleSet` (`IsSimple ∧ ¬ IsHypersimple ∧ TTRed K ∧ ¬ ManyOneRed K`), and
   kernel-verified concrete finite-prefix deficiency witnesses (`rfl`/`decide`).
4. **Five Verified Cross-Module Bridges (Sections 1–5 below):**
   - **Section 1 (`PNP.ComputablePeanoProof`):** Primitive-recursive `Peano` proof checking and
     `IsRE` provability vs. non-Turing-reducibility of any simple or hypersimple set to `badCode`.
   - **Section 2 (`PNP.FiniteAutomata`):** Decidable emptiness and equivalence for compiled
     finite-word DFAs vs. uncomputable simple and hypersimple RE sets with immune/hyperimmune
     complements.
   - **Section 3 (`PNP.SelfReduciblePSPACE`):** Decidable `bstarQBF` (`ComputablePred`) and
     relativized non-uniformity barrier `no_uniform_qbf_collapsing_solver` vs. non-reducibility
     of simple sets to `bstarQBF` and Dekker's `dekkerDeficiencyK ≡_T K` with
     `¬ TTRed K dekkerDeficiencyK`.
   - **Section 4 (`PNP.CKSAPTimeEqPSPACETheorem`):** Complement-closed `APTIME = PSPACE` and
     linear-depth `TQBF` vs. non-complement-closed `IsRE` and the strict reducibility chain
     `≤_m ⊊ ≤_tt ⊊ ≤_T` on RE sets.
   - **Section 5 (`PNP.GrandBarrierSynthesis`):** White-box non-extensionality
     (`compileTableauWord`) juxtaposed with Post/Dekker's structural barrier (hyperimmunity blocks
     `≤_m`- and `≤_tt`-completeness yet permits `≤_T`-completeness via `dekkerDeficiencyK ≡_T K`).
-/

namespace PNP.Dekker54

open Encodable Denumerable
open Nat.Partrec (Code)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ## Section 1: Bridge to `PNP.ComputablePeanoProof` -/

/-- The set of Gödel codes of sentences provable in `Peano` arithmetic:
`ProvablePeano := { φ : ℕ | ∃ d : ℕ, Proof Peano d φ }`. -/
def ProvablePeano : Set ℕ :=
  { φ : ℕ | ∃ d : ℕ, Proof (V := Nat) Peano d φ }

/-- Provability in `Peano` arithmetic is recursively enumerable (`IsRE ProvablePeano`),
obtained by existential projection over `PNP.ComputablePeanoProof.primrecPred_proof_peano`. -/
theorem provablePeano_isRE : IsRE ProvablePeano := by
  have hComp : ComputablePred (fun p : ℕ × ℕ => Proof (V := Nat) Peano p.2 p.1) := by
    have h0 : ComputablePred (fun p : ℕ × ℕ => Proof (V := Nat) Peano p.1 p.2) :=
      PNP.ComputablePeanoProof.primrecPred_proof_peano.computablePred
    obtain ⟨f, hfComp, hfEq⟩ := ComputablePred.computable_iff.mp h0
    refine ComputablePred.computable_iff.mpr ⟨fun p => f (p.2, p.1),
      hfComp.comp (Computable.snd.pair Computable.fst), funext fun p => ?_⟩
    exact congrFun hfEq (p.2, p.1)
  exact isRE_exists_of_computablePred hComp

/-- No simple set (and in particular no hypersimple set) Turing-reduces to the primitive-recursive
`Peano` contradiction-proof predicate `PNP.FiniteObstruction.badCode`. -/
theorem simple_not_turingRed_badCode {S : Set ℕ} (hSimp : IsSimple S) :
    ¬ TuringRed S { x : ℕ | PNP.FiniteObstruction.badCode x } := by
  intro hRed
  exact not_computable_of_isSimple hSimp
    (hRed.computable_of PNP.ComputablePeanoProof.primrecPred_badCode.computablePred)

/-- **Bridge 1 (`PNP.ComputablePeanoProof`):** Syntactic `Peano` proof verification and `badCode`
are primitive recursive (`ComputablePred`) and `ProvablePeano` is `IsRE`, whereas neither
`postSimpleSet`, `ttCompleteSimpleSet`, nor `dekkerDeficiencyK` Turing-reduces (nor `tt`- or
`m`-reduces) to `badCode`. -/
theorem bridge_computablePeanoProof :
    ComputablePred (fun p : ℕ × ℕ => Proof (V := Nat) Peano p.1 p.2) ∧
    ComputablePred PNP.FiniteObstruction.badCode ∧
    IsRE ProvablePeano ∧
    (¬ TuringRed postSimpleSet { x : ℕ | PNP.FiniteObstruction.badCode x }) ∧
    (¬ TuringRed ttCompleteSimpleSet { x : ℕ | PNP.FiniteObstruction.badCode x }) ∧
    (¬ TuringRed dekkerDeficiencyK { x : ℕ | PNP.FiniteObstruction.badCode x }) :=
  ⟨PNP.ComputablePeanoProof.primrecPred_proof_peano.computablePred,
   PNP.ComputablePeanoProof.primrecPred_badCode.computablePred,
   provablePeano_isRE,
   simple_not_turingRed_badCode postSimpleSet_isSimple,
   simple_not_turingRed_badCode ttCompleteSimpleSet_isSimple,
   simple_not_turingRed_badCode (isSimple_of_isHypersimple dekkerDeficiencyK_spec.1)⟩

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
      exact ⟨fun ⟨h₁, h₂⟩ x => ⟨h₁ x, h₂ x⟩,
        fun h => ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩⟩)

/-- Emptiness of compiled Boolean-alphabet DFAs is a computable predicate (`ComputablePred`). -/
theorem compiledDFA_empty_computablePred :
    ComputablePred (fun words : List (List Bool) =>
      (PNP.FiniteAutomata.compile words).accepts = ∅) := by
  have hPrim : PrimrecPred (fun words : List (List Bool) => words = []) :=
    Primrec.eq.comp Primrec.id (Primrec.const [])
  exact hPrim.computablePred.of_eq fun words => (compiledDFA_accepts_empty_iff words).symm

/-- **Bridge 2 (`PNP.FiniteAutomata`):** Semantic emptiness and equivalence are decidable for
compiled finite-state DFAs recognizing finite regular languages, contrasting with Turing-complete
`Nat.Partrec.Code` where `postSimpleSet`, `ttCompleteSimpleSet`, and `dekkerDeficiencyK` are
uncomputable RE sets with immune and hyperimmune complements. -/
theorem bridge_finiteAutomata :
    ComputablePred (fun words : List (List Bool) =>
      (PNP.FiniteAutomata.compile words).accepts = ∅) ∧
    (∀ w₁ w₂ : List (List Bool),
      Nonempty (Decidable ((PNP.FiniteAutomata.compile w₁).accepts =
        (PNP.FiniteAutomata.compile w₂).accepts))) ∧
    (∀ words : List (List Bool),
      Language.IsRegular ({ input | input ∈ words } : Language Bool)) ∧
    (IsSimple postSimpleSet ∧ ¬ ComputablePred (fun x : ℕ => x ∈ postSimpleSet)) ∧
    (IsHypersimple dekkerDeficiencyK ∧ ¬ ComputablePred (fun x : ℕ => x ∈ dekkerDeficiencyK)) :=
  ⟨compiledDFA_empty_computablePred,
   fun w₁ w₂ => ⟨compiledDFA_equiv_decidable w₁ w₂⟩,
   fun words => PNP.FiniteAutomata.list_language_regular words,
   ⟨postSimpleSet_isSimple, not_computable_of_isSimple postSimpleSet_isSimple⟩,
   ⟨dekkerDeficiencyK_spec.1,
    not_computable_of_isSimple (isSimple_of_isHypersimple dekkerDeficiencyK_spec.1)⟩⟩

/-! ## Section 3: Bridge to `PNP.SelfReduciblePSPACE` -/

/-- The canonical `PSPACE` oracle `PNP.SelfReduciblePSPACE.bstarQBF` defines a computable
predicate on binary words (`ComputablePred`), directly from `bstarQBF_primrec`. -/
theorem bstarQBF_computablePred :
    ComputablePred (fun w : List Bool => PNP.SelfReduciblePSPACE.bstarQBF w = true) :=
  (Primrec.eq.comp PNP.SelfReduciblePSPACE.bstarQBF_primrec (Primrec.const true)).computablePred

/-- No simple set many-one reduces to the decidable `PSPACE` oracle predicate `bstarQBF`. -/
theorem simple_not_manyOneReducible_bstarQBF {S : Set ℕ} (hSimp : IsSimple S) :
    ¬ ManyOneReducible (fun x : ℕ => x ∈ S)
      (fun w : List Bool => PNP.SelfReduciblePSPACE.bstarQBF w = true) := by
  intro hRed
  exact not_computable_of_isSimple hSimp
    (ComputablePred.computable_of_manyOneReducible hRed bstarQBF_computablePred)

/-- **Bridge 3 (`PNP.SelfReduciblePSPACE`):** Juxtaposes decidable `PSPACE` (`bstarQBF` is
`ComputablePred`) and the relativized non-uniformity barrier `no_uniform_qbf_collapsing_solver`
against non-reducibility of simple sets to `bstarQBF` and Dekker's exact Turing equivalence
`dekkerDeficiencyK ≡_T K` with `¬ TTRed K dekkerDeficiencyK`. -/
theorem bridge_selfReduciblePSPACE :
    ComputablePred (fun w : List Bool => PNP.SelfReduciblePSPACE.bstarQBF w = true) ∧
    (∀ S : Set ℕ, IsSimple S →
      ¬ ManyOneReducible (fun x : ℕ => x ∈ S)
        (fun w : List Bool => PNP.SelfReduciblePSPACE.bstarQBF w = true)) ∧
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (TuringEquiv dekkerDeficiencyK K ∧ ¬ TTRed K dekkerDeficiencyK) :=
  ⟨bstarQBF_computablePred,
   fun _ h => simple_not_manyOneReducible_bstarQBF h,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
   ⟨dekkerDeficiencyK_spec.2, not_ttRed_K_dekkerDeficiencyK⟩⟩

/-! ## Section 4: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):** Contrasts resource-bounded complexity classes—
where `APTIME` is closed under complement, `PSPACE ⊆ NPSPACE`, and `TQBF` is decided in linear
depth (`qbf_in_dspace`)—with unbounded computability where `IsRE` is NOT closed under complement
(`K ∈ RE \ co-RE`) and reducibilities strictly separate on RE sets (`≤_m ⊊ ≤_tt ⊊ ≤_T`). -/
theorem bridge_cksAPTimeEqPSPACE :
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval PNP.CKSAPTimeEqPSPACETheorem.qbfATM ⟨qs, f⟩
        qs.length [] = PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (IsRE K ∧ ¬ IsRE Kᶜ) ∧
    (TTRed K ttCompleteSimpleSet ∧ ¬ ManyOneRed K ttCompleteSimpleSet) ∧
    (TuringEquiv dekkerDeficiencyK K ∧ ¬ TTRed K dekkerDeficiencyK) :=
  ⟨⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩,
   fun qs f => (PNP.CKSAPTimeEqPSPACETheorem.qbf_in_dspace qs f).1,
   ⟨K_isRE, K_compl_not_isRE⟩,
   ⟨K_ttRed_ttCompleteSimpleSet, not_manyOneRed_K_ttCompleteSimpleSet⟩,
   ⟨dekkerDeficiencyK_spec.2, not_ttRed_K_dekkerDeficiencyK⟩⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Juxtaposes the white-box non-extensionality
witness (`compileTableauWord p₁ ≠ compileTableauWord p₂` for extensionally identical programs)
inside `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` with Post and
Dekker's structural barrier in computability: immunity and hyperimmunity on complements block
many-one and truth-table completeness, yet Dekker's deficiency theorem places a hypersimple set
in every non-computable RE Turing degree (`dekkerDeficiencyK ≡_T K`), showing that structural
thinness alone does not settle Post's Problem for Turing reducibility. -/
theorem bridge_grandBarrierSynthesis [Entailment.Consistent Peano] :
    (∃ p₁ p₂ : BinaryMachine.Program,
      (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat) (w : PNP.GrandBarrierSynthesis.Word),
        w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
        SATCertificate.compileTableauWord p₁ x m T ≠
          SATCertificate.compileTableauWord p₂ x m T)) ∧
    (∀ S : Set ℕ, IsSimple S → ¬ ManyOneRed K S) ∧
    (∀ H : Set ℕ, IsHypersimple H → ¬ TTRed K H) ∧
    (∀ A : Set ℕ, IsRE A → ¬ ComputablePred (fun x : ℕ => x ∈ A) →
      ∃ H : Set ℕ, IsHypersimple H ∧ TuringEquiv H A) :=
  ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.2,
   fun _ h => not_manyOneRed_K_of_isSimple h,
   fun _ h => not_ttRed_K_of_isHypersimple h,
   fun _ hRE hNonComp => dekker1954_exists_hypersimple_turingEquiv hRE hNonComp⟩

/-! ## Section 6: Grand Atlas Synthesis -/

/-- **Capstone Post (1944) & Dekker (1954) Grand Atlas Synthesis:**
Bundles all three flagship computability theorems (Post's simple set separation, Dekker's
hypersimple deficiency-set & exact Turing-equivalence theorem, and the strict `≤_m ⊊ ≤_tt ⊊ ≤_T`
and `Hypersimple ⊊ Simple ⊊ NonComputableRE` separations with concrete kernel-verified
deficiency witnesses) together with all five verified cross-module bridges. -/
theorem dekker54_post44_grand_atlas_synthesis [Entailment.Consistent Peano] :
    -- Pillar 1: Post (1944) Simple Set Theorem & `≤_m` Separation
    (IsSimple postSimpleSet ∧
      ¬ ComputablePred (fun x : ℕ => x ∈ postSimpleSet) ∧
      ManyOneRed postSimpleSet K ∧
      ¬ ManyOneRed K postSimpleSet) ∧
    -- Pillar 2: Dekker (1954) Hypersimple Deficiency-Set & Exact Turing-Equivalence Theorem
    ((∀ A : Set ℕ, IsRE A → ¬ ComputablePred (fun x : ℕ => x ∈ A) →
        ∃ H : Set ℕ, IsHypersimple H ∧ TuringEquiv H A) ∧
      IsHypersimple dekkerDeficiencyK ∧
      TuringEquiv dekkerDeficiencyK K) ∧
    -- Pillar 3: Strict `≤_m ⊊ ≤_tt ⊊ ≤_T`, `Hypersimple ⊊ Simple ⊊ NonComputableRE`,
    --           and Concrete Finite-Prefix Deficiency Witnesses
    ((IsRE K ∧ IsRE ttCompleteSimpleSet ∧
        TTRed K ttCompleteSimpleSet ∧ ¬ ManyOneRed K ttCompleteSimpleSet) ∧
      (IsRE K ∧ IsRE dekkerDeficiencyK ∧
        TuringEquiv dekkerDeficiencyK K ∧ ¬ TTRed K dekkerDeficiencyK) ∧
      (IsSimple ttCompleteSimpleSet ∧ ¬ IsHypersimple ttCompleteSimpleSet) ∧
      (deficiencyPrefix samplePrefix = [true, false, true, false, false, false]) ∧
      (0 ∈ deficiencySet sampleEnum ∧ 1 ∉ deficiencySet sampleEnum ∧
        2 ∈ deficiencySet sampleEnum ∧ 3 ∉ deficiencySet sampleEnum ∧
        4 ∉ deficiencySet sampleEnum ∧ 5 ∉ deficiencySet sampleEnum)) ∧
    -- Pillar 4: Five Verified Cross-Module Bridges
    (IsRE ProvablePeano ∧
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
  ⟨⟨postSimpleSet_isSimple, not_computable_of_isSimple postSimpleSet_isSimple,
    K_manyOne_complete postSimpleSet_isRE, not_manyOneRed_K_of_isSimple postSimpleSet_isSimple⟩,
   ⟨fun _ hRE hNonComp => dekker1954_exists_hypersimple_turingEquiv hRE hNonComp,
    dekkerDeficiencyK_spec.1, dekkerDeficiencyK_spec.2⟩,
   ⟨⟨K_isRE, ttCompleteSimpleSet_isRE, K_ttRed_ttCompleteSimpleSet,
      not_manyOneRed_K_ttCompleteSimpleSet⟩,
    ⟨K_isRE, dekkerDeficiencyK_spec.1.1, dekkerDeficiencyK_spec.2,
      not_ttRed_K_dekkerDeficiencyK⟩,
    ⟨ttCompleteSimpleSet_isSimple, ttCompleteSimpleSet_not_isHypersimple⟩,
    deficiencyPrefix_samplePrefix,
    sampleEnum_deficiency_witness⟩,
   ⟨bridge_computablePeanoProof.2.2.1,
    bridge_finiteAutomata.1,
    bridge_selfReduciblePSPACE.1,
    bridge_cksAPTimeEqPSPACE.1.2,
    bridge_grandBarrierSynthesis.1⟩⟩

end PNP.Dekker54
