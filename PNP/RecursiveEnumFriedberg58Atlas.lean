/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Friedberg58ThreeTheoremsTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Friedberg (1958) Three Theorems on Recursive Enumeration — Capstone Atlas

This capstone atlas assembles the four-module formalization of:

- **Richard M. Friedberg**, *Three theorems on recursive enumeration. I. Decomposition.
  II. Maximal set. III. Enumeration without duplication*, Journal of Symbolic Logic
  23(3):309–316 (1958), `doi:10.2307/2964290`,

along the dependency chain
`Friedberg58UniqueEnumCore` → `Friedberg58SplittingAndMaximalCore` →
`Friedberg58ThreeTheoremsTheorem` → `RecursiveEnumFriedberg58Atlas`,
and connects it via five verified cross-module bridges to arithmetized Peano proof checking,
finite automata, self-reducible `PSPACE`, alternating time/space equality, and the four-barrier
synthesis in this repository.

## Honest Prior-Art Disclosure and Scope Notes

- **Classical mathematical landmarks:**
  - **Emil L. Post** (1944, *Bull. AMS* 50:284–316) initiated the structural program for the
    lattice `ℰ` of recursively enumerable sets, introducing simple and hypersimple sets and
    proving that simple sets cannot be many-one complete.
  - **Hartley Rogers Jr.** (1958, *J. Symbolic Logic* 23:331–341) characterized acceptable
    Gödel numberings via computable translation and padding (the Padding Lemma).
  - **Richard M. Friedberg** (1958, *J. Symbolic Logic* 23(3):309–316) proved three foundational
    results about recursive enumeration: (I) every non-computable RE set decomposes into two
    disjoint non-computable RE sets, (II) there exists a maximal RE set (a coatom of `ℰ / Fin`),
    and (III) there exists a uniformly RE enumeration of all RE sets without repetition
    (a Friedberg numbering).
  - **James C. Owings Jr.** (1967, *J. Symbolic Logic* 32:173–179) extended Friedberg's
    splitting theorem to the lattice of RE sets (splitting relative to arbitrary non-computable
    RE subsets); **Martin Kummer** (1990, *Theoret. Comput. Sci.* 74:249–251) gave an
    alternative priority-free proof of Friedberg's Theorem III.
- **Mathlib prior art:** This formalization builds directly on Mathlib's concrete Gödel-numbered
  partial recursive functions (`Nat.Partrec.Code`, `Mathlib.Computability.PartrecCode`,
  `Mathlib.Computability.Primrec.List`, `Mathlib.Computability.RE`, and
  `Mathlib.Computability.Halting`, authored by Mario Carneiro and Minchao Wu).
- **Scope boundary:** The formalization proves Friedberg's three 1958 theorems over `ℕ` via
  `Nat.Partrec.Code` together with their structural consequences (`Maximal → Hypersimple →
  Simple → ¬ Computable ∧ ¬ ManyOneRed K`), lattice-coatom characterization in `ℰ / Fin`,
  non-acceptability of Friedberg numberings, and concrete finite-stage witnesses. Turing-degree
  extensions (such as Sacks splitting or Martin's high-degree characterization of maximal sets)
  and unrelativized complexity separations (`P vs NP`, `P vs PSPACE`) lie outside the scope of
  this atlas.

## Pillars and Five Cross-Module Bridges

1. **Theorem III — Enumeration Without Duplication (`PNP.Friedberg58UniqueEnumCore`):**
   Self-contained `Nat.Partrec.Code` computability foundation, Rogers' Padding Lemma for `W`,
   constructive follower-displacement enumeration `friedbergEnum` / `friedbergSet`, surjectivity,
   injectivity, and non-acceptability (`¬ HasSelfPadding`, no computable translation from `W`).
2. **Theorems I & II — Splitting and Maximal Set (`PNP.Friedberg58SplittingAndMaximalCore`):**
   Computable injective enumeration of infinite RE sets, priority splitting of every
   non-computable RE set into disjoint non-computable RE sets with Friedberg's strong splitting
   property, `e`-state movable-marker construction of `friedbergMaximalSet`, and the hierarchy
   `IsMaximal → IsHypersimple → IsSimple → ¬ ComputablePred ∧ ¬ ManyOneRed K`.
3. **Unified Package, Sharpness & Witnesses (`PNP.Friedberg58ThreeTheoremsTheorem`):**
   `friedberg58_three_theorems`, exact iff characterization of non-computable RE splitting,
   coatom characterization of maximality in `ℰ / Fin`, impossibility of joint computable
   union+singleton on Friedberg numberings, and kernel-verified concrete finite-stage witnesses.
4. **Five Verified Cross-Module Bridges (Sections 1–5 below):**
   - **Section 1 (`PNP.ComputablePeanoProof`):** `ProvablePeano` is `IsRE` and thus receives a
     unique index in `friedbergSet`, whereas `badCode` is primitive recursive (`ComputablePred`)
     and admits only computable RE splittings.
   - **Section 2 (`PNP.FiniteAutomata`):** Decidable emptiness and equivalence for compiled
     finite-word DFAs (with unique Friedberg indices for encoded finite languages) vs.
     non-computable maximal RE sets and non-computable Friedberg splits.
   - **Section 3 (`PNP.SelfReduciblePSPACE`):** Decidable `bstarQBF` (`ComputablePred`, splitting
     only into computable RE pieces) and `no_uniform_qbf_collapsing_solver` vs. Friedberg's
     non-computable RE splitting and non-translatability from `W` to `friedbergSet`.
   - **Section 4 (`PNP.CKSAPTimeEqPSPACETheorem`):** Complement-closed `APTIME = PSPACE` and
     linear-depth `TQBF` vs. non-complement-closed `IsRE`, the coatom structure of
     `friedbergMaximalSet` in `ℰ / Fin`, and the absence of computable union+singleton on
     `friedbergSet`.
   - **Section 5 (`PNP.GrandBarrierSynthesis`):** White-box intensional non-extensionality
     (`compileTableauWord` distinguishing extensionally identical programs) juxtaposed with
     Friedberg's Theorem III (extensional 1–1 indexing eliminating padding at the cost of
     non-acceptability) alongside Theorems I and II.
-/

namespace PNP.Friedberg58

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

/-- By Friedberg's Theorem III, `ProvablePeano` receives a *unique* index in `friedbergSet`. -/
theorem provablePeano_unique_friedberg_index :
    ∃! i : ℕ, friedbergSet i = ProvablePeano := by
  obtain ⟨i, hi⟩ := friedbergSet_surjective ProvablePeano provablePeano_isRE
  exact ⟨i, hi, fun j hj => friedbergSet_injective (hj.trans hi.symm)⟩

/-- **Bridge 1 (`PNP.ComputablePeanoProof`):** `ProvablePeano` is `IsRE` and receives a unique
Friedberg index, whereas the primitive-recursive predicate `PNP.FiniteObstruction.badCode`
splits into computable halves, admits no non-computable RE split, and cannot equal
`friedbergMaximalSet`. -/
theorem bridge_computablePeanoProof :
    IsRE ProvablePeano ∧
    (∃! i : ℕ, friedbergSet i = ProvablePeano) ∧
    ComputablePred PNP.FiniteObstruction.badCode ∧
    (∀ B₀ B₁ : Set ℕ, IsRE B₀ → IsRE B₁ →
      B₀ ∪ B₁ = { x : ℕ | PNP.FiniteObstruction.badCode x } → B₀ ∩ B₁ = ∅ →
      ComputablePred (fun x : ℕ => x ∈ B₀) ∧ ComputablePred (fun x : ℕ => x ∈ B₁)) ∧
    ({ x : ℕ | PNP.FiniteObstruction.badCode x } ≠ friedbergMaximalSet) := by
  have hBad : ComputablePred (fun x : ℕ => x ∈ { y : ℕ | PNP.FiniteObstruction.badCode y }) :=
    PNP.ComputablePeanoProof.primrecPred_badCode.computablePred
  refine ⟨provablePeano_isRE, provablePeano_unique_friedberg_index,
    PNP.ComputablePeanoProof.primrecPred_badCode.computablePred,
    fun B₀ B₁ h0 h1 hU hD => computable_no_noncomputable_re_split hBad h0 h1 hU hD, ?_⟩
  intro hEq
  exact friedbergMaximalSet_full_properties.2.2.2.1 (hEq ▸ hBad)

/-! ## Section 2: Bridge to `PNP.FiniteAutomata` -/

/-- A compiled finite-word DFA accepts the empty language iff the word list is empty. -/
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

/-- Semantic emptiness of compiled Boolean-alphabet DFAs is a computable predicate. -/
theorem compiledDFA_empty_computablePred :
    ComputablePred (fun words : List (List Bool) =>
      (PNP.FiniteAutomata.compile words).accepts = ∅) := by
  have hPrim : PrimrecPred (fun words : List (List Bool) => words = []) :=
    Primrec.eq.comp Primrec.id (Primrec.const [])
  exact hPrim.computablePred.of_eq fun words => (compiledDFA_accepts_empty_iff words).symm

/-- Encoded `ℕ`-language recognized by a compiled finite-word Boolean DFA. -/
def encodedDFALang (words : List (List Bool)) : Set ℕ :=
  { n : ℕ | ∃ w : List Bool, encode w = n ∧ w ∈ (PNP.FiniteAutomata.compile words).accepts }

/-- Every compiled finite-word Boolean DFA recognizes a finite (hence computable and RE)
encoded `ℕ`-language, receiving a unique index in `friedbergSet`. -/
theorem encodedDFALang_computable_and_unique_index (words : List (List Bool)) :
    ComputablePred (fun n : ℕ => n ∈ encodedDFALang words) ∧
    (∃! i : ℕ, friedbergSet i = encodedDFALang words) := by
  have hFin : (encodedDFALang words).Finite := by
    have hSub : encodedDFALang words ⊆ (words.map encode).toFinset := by
      rintro n ⟨w, rfl, hw⟩
      rw [PNP.FiniteAutomata.compile_accepts] at hw
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
      exact ⟨w, hw, rfl⟩
    exact (words.map encode).toFinset.finite_toSet.subset hSub
  have hComp : ComputablePred (fun n : ℕ => n ∈ encodedDFALang words) :=
    computablePred_of_finite hFin
  obtain ⟨i, hi⟩ := friedbergSet_surjective _ (isRE_of_computablePred hComp)
  exact ⟨hComp, ⟨i, hi, fun j hj => friedbergSet_injective (hj.trans hi.symm)⟩⟩

/-- **Bridge 2 (`PNP.FiniteAutomata`):** Compiled finite-word DFAs have decidable emptiness
(contrasting with undecidable `W e = ∅`) and finite regular languages with unique indices in
`friedbergSet`, whereas `friedbergMaximalSet` is non-computable and splits into disjoint
non-computable RE halves. -/
theorem bridge_finiteAutomata :
    ComputablePred (fun words : List (List Bool) =>
      (PNP.FiniteAutomata.compile words).accepts = ∅) ∧
    ¬ ComputablePred (fun e : ℕ => W e = ∅) ∧
    (∀ words : List (List Bool),
      Language.IsRegular ({ input | input ∈ words } : Language Bool) ∧
      (∃! i : ℕ, friedbergSet i = encodedDFALang words)) ∧
    (IsMaximal friedbergMaximalSet ∧ ¬ ComputablePred (fun x : ℕ => x ∈ friedbergMaximalSet)) :=
  ⟨compiledDFA_empty_computablePred,
   W_eq_empty_not_computable,
   fun words => ⟨PNP.FiniteAutomata.list_language_regular words,
     (encodedDFALang_computable_and_unique_index words).2⟩,
   ⟨friedberg58_theorem_ii_maximal, friedbergMaximalSet_full_properties.2.2.2.1⟩⟩

/-! ## Section 3: Bridge to `PNP.SelfReduciblePSPACE` -/

/-- Encoded `ℕ`-language of the canonical `PSPACE` oracle `PNP.SelfReduciblePSPACE.bstarQBF`. -/
def bstarQBFNat : Set ℕ :=
  { n : ℕ | (decode (α := List Bool) n).map PNP.SelfReduciblePSPACE.bstarQBF = some true }

/-- `bstarQBFNat` is computable (`ComputablePred`), directly from `bstarQBF_primrec`. -/
theorem bstarQBFNat_computablePred : ComputablePred (fun n : ℕ => n ∈ bstarQBFNat) := by
  have hMap : Primrec fun n : ℕ =>
      (decode (α := List Bool) n).map PNP.SelfReduciblePSPACE.bstarQBF :=
    Primrec.option_map (Primrec.decode (α := List Bool))
      (PNP.SelfReduciblePSPACE.bstarQBF_primrec.comp Primrec.snd).to₂
  exact (Primrec.eq.comp hMap (Primrec.const (some true))).computablePred

/-- **Bridge 3 (`PNP.SelfReduciblePSPACE`):** Juxtaposes decidable `PSPACE` (`bstarQBFNat`
splits only into computable RE pieces and receives a unique Friedberg index) and the
relativized non-uniformity barrier `no_uniform_qbf_collapsing_solver` against Friedberg's
Theorem I non-computable RE splitting and Theorem III's non-translatability from `W`. -/
theorem bridge_selfReduciblePSPACE :
    ComputablePred (fun n : ℕ => n ∈ bstarQBFNat) ∧
    (∃! i : ℕ, friedbergSet i = bstarQBFNat) ∧
    (∀ B₀ B₁ : Set ℕ, IsRE B₀ → IsRE B₁ → B₀ ∪ B₁ = bstarQBFNat → B₀ ∩ B₁ = ∅ →
      ComputablePred (fun x : ℕ => x ∈ B₀) ∧ ComputablePred (fun x : ℕ => x ∈ B₁)) ∧
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (¬ ∃ t : ℕ → ℕ, Computable t ∧ ∀ e : ℕ, W e = friedbergSet (t e)) := by
  obtain ⟨i, hi⟩ := friedbergSet_surjective bstarQBFNat (isRE_of_computablePred bstarQBFNat_computablePred)
  exact ⟨bstarQBFNat_computablePred,
         ⟨i, hi, fun j hj => friedbergSet_injective (hj.trans hi.symm)⟩,
         fun B₀ B₁ h0 h1 hU hD =>
           computable_no_noncomputable_re_split bstarQBFNat_computablePred h0 h1 hU hD,
         PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
         no_computable_translation_W_to_injective friedbergSet_injective⟩

/-! ## Section 4: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):** Contrasts complement-closed `APTIME = PSPACE`
and linear-depth `TQBF` (`qbf_in_dspace`) against unbounded computability where `IsRE` is NOT
closed under complement (`K ∈ RE \ co-RE`), `friedbergMaximalSet` is a coatom of `ℰ / Fin`
whose complement cannot be split by any RE set, and `friedbergSet` admits no computable
union+singleton operator. -/
theorem bridge_cksAPTimeEqPSPACE :
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval PNP.CKSAPTimeEqPSPACETheorem.qbfATM ⟨qs, f⟩
        qs.length [] = PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (IsRE K ∧ ¬ IsRE Kᶜ) ∧
    (IsRE friedbergMaximalSet ∧ ¬ EqModFin friedbergMaximalSet Set.univ ∧
      ∀ R : Set ℕ, IsRE R → SubModFin friedbergMaximalSet R →
        EqModFin R friedbergMaximalSet ∨ EqModFin R Set.univ) ∧
    ¬ HasComputableUnionAndSingleton friedbergSet :=
  ⟨⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩,
   fun qs f => (PNP.CKSAPTimeEqPSPACETheorem.qbf_in_dspace qs f).1,
   ⟨K_isRE, K_compl_not_isRE⟩,
   (isMaximal_iff_coatom friedbergMaximalSet).mp friedberg58_theorem_ii_maximal,
   friedbergSet_no_computable_union_and_singleton⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Juxtaposes the white-box non-extensionality
witness (`compileTableauWord p₁ ≠ compileTableauWord p₂` for extensionally identical programs,
a complexity-theoretic analogue of intensional padding) inside
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` against Friedberg's
Theorem III (extensional 1–1 indexing eliminating padding at the cost of losing acceptability)
together with Theorems I and II. -/
theorem bridge_grandBarrierSynthesis [Entailment.Consistent Peano] :
    (∃ p₁ p₂ : BinaryMachine.Program,
      (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat) (w : PNP.GrandBarrierSynthesis.Word),
        w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
        SATCertificate.compileTableauWord p₁ x m T ≠
          SATCertificate.compileTableauWord p₂ x m T)) ∧
    (IsFriedbergNumbering friedbergSet ∧ HasSelfPadding W ∧ ¬ HasSelfPadding friedbergSet) ∧
    (IsMaximal friedbergMaximalSet ∧ IsHypersimple friedbergMaximalSet ∧
      ¬ ManyOneRed K friedbergMaximalSet) ∧
    (∀ A : Set ℕ, IsRE A → ¬ ComputablePred (fun x : ℕ => x ∈ A) →
      ∃ B₀ B₁ : Set ℕ,
        IsRE B₀ ∧ IsRE B₁ ∧ B₀ ∪ B₁ = A ∧ B₀ ∩ B₁ = ∅ ∧
        ¬ ComputablePred (fun x : ℕ => x ∈ B₀) ∧
        ¬ ComputablePred (fun x : ℕ => x ∈ B₁)) :=
  ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.2,
   ⟨friedberg58_theorem_iii_unique_enum, W_hasSelfPadding,
    not_hasSelfPadding_of_injective friedbergSet_injective⟩,
   ⟨friedbergMaximalSet_full_properties.1,
    friedbergMaximalSet_full_properties.2.1,
    friedbergMaximalSet_full_properties.2.2.2.2⟩,
   friedberg58_three_theorems.1⟩

/-! ## Section 6: Grand Atlas Synthesis -/

/-- **Capstone Friedberg (1958) Grand Atlas Synthesis:**
Unites all three Friedberg 1958 theorems (I. RE Decomposition, II. Maximal RE Set &
`Maximal → Hypersimple → Simple`, III. Duplication-Free Enumeration & Non-Acceptability),
their concrete kernel-verified finite-stage witnesses, and all five verified cross-module
bridges into a single theorem. -/
theorem friedberg58_grand_atlas_synthesis [Entailment.Consistent Peano] :
    -- Pillar 1: Theorem I (RE Decomposition) & Exact Sharpness
    ((∀ A : Set ℕ, IsRE A →
        ((∃ B₀ B₁ : Set ℕ, IsRE B₀ ∧ IsRE B₁ ∧ B₀ ∪ B₁ = A ∧ B₀ ∩ B₁ = ∅ ∧
          ¬ ComputablePred (fun x : ℕ => x ∈ B₀) ∧
          ¬ ComputablePred (fun x : ℕ => x ∈ B₁)) ↔
        ¬ ComputablePred (fun x : ℕ => x ∈ A))) ∧
      (let tbl : ℕ → ℕ → ℕ → Bool := fun e _ x => e == 0 && (x == 10 || x == 20)
       let f : ℕ → ℕ := fun s => 10 * (s + 1)
       let st1 := finSplitStep tbl f 0 ([], false)
       let st2 := finSplitStep tbl f 1 st1
       let st3 := finSplitStep tbl f 2 st2
       st1 = ([0], false) ∧ st2 = ([1, 0], true) ∧ st3 = ([1, 0], false))) ∧
    -- Pillar 2: Theorem II (Maximal RE Set) & Coatom / Hypersimple Hierarchy
    (IsMaximal friedbergMaximalSet ∧
      IsHypersimple friedbergMaximalSet ∧
      IsSimple friedbergMaximalSet ∧
      ¬ ComputablePred (fun x : ℕ => x ∈ friedbergMaximalSet) ∧
      ¬ ManyOneRed K friedbergMaximalSet ∧
      (let sh2 := finMaxStep sampleMaxTable 2 []
       let sh3 := finMaxStep sampleMaxTable 3 sh2
       sh3 = [(1, 1), (0, 2)] ∧
       [applyShifts sh3 0, applyShifts sh3 1, applyShifts sh3 2] = [2, 4, 5])) ∧
    -- Pillar 3: Theorem III (Enumeration Without Duplication) & Non-Acceptability
    (IsFriedbergNumbering friedbergSet ∧
      HasSelfPadding W ∧ ¬ HasSelfPadding friedbergSet ∧
      HasComputableUnionAndSingleton W ∧ ¬ HasComputableUnionAndSingleton friedbergSet ∧
      (¬ ∃ t : ℕ → ℕ, Computable t ∧ ∀ e : ℕ, W e = friedbergSet (t e)) ∧
      (finDisplacePass sampleDispTable
        [mkAllNat, mkSegment 2, mkFollower 0 0 1, mkFollower 1 1 1, mkFollower 2 2 2] 3 3 =
        ([mkAllNat, mkSegment 2, mkSegment 3, mkSegment 4, mkSegment 5], 6))) ∧
    -- Pillar 4: Five Verified Cross-Module Bridges
    ((∃! i : ℕ, friedbergSet i = ProvablePeano) ∧
      ComputablePred (fun words : List (List Bool) =>
        (PNP.FiniteAutomata.compile words).accepts = ∅) ∧
      ComputablePred (fun n : ℕ => n ∈ bstarQBFNat) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
      (∃ p₁ p₂ : BinaryMachine.Program,
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat)
            (w : PNP.GrandBarrierSynthesis.Word), w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
          SATCertificate.compileTableauWord p₁ x m T ≠
            SATCertificate.compileTableauWord p₂ x m T))) :=
  ⟨⟨fun _ hA => re_splits_into_noncomputable_re_iff hA, concrete_splitting_trace_witness⟩,
   ⟨friedbergMaximalSet_full_properties.1,
    friedbergMaximalSet_full_properties.2.1,
    friedbergMaximalSet_full_properties.2.2.1,
    friedbergMaximalSet_full_properties.2.2.2.1,
    friedbergMaximalSet_full_properties.2.2.2.2,
    concrete_maximal_shift_stage3⟩,
   ⟨friedberg58_theorem_iii_unique_enum,
    W_hasSelfPadding,
    not_hasSelfPadding_of_injective friedbergSet_injective,
    W_hasComputableUnionAndSingleton,
    friedbergSet_no_computable_union_and_singleton,
    no_computable_translation_W_to_injective friedbergSet_injective,
    concrete_follower_displacement_witness⟩,
   ⟨provablePeano_unique_friedberg_index,
    compiledDFA_empty_computablePred,
    bstarQBFNat_computablePred,
    bridge_cksAPTimeEqPSPACE.1.2,
    bridge_grandBarrierSynthesis.1⟩⟩

end PNP.Friedberg58
