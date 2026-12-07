/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Myhill55CreativeCompletenessTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Myhill (`1955`) Creative Sets & Recursive Isomorphism Atlas

Unified capstone atlas synthesizing the formalization of John Myhill, *"Creative sets"*,
*Zeitschrift für Mathematische Logik und Grundlagen der Mathematik* 1(2):97–108 (1955)
(`doi:10.1002/malq.19550010205`), and bridging it to five live modules in this repository:

1. **Reducibilities, Productivity, & Creativity (`PNP.Myhill55ReducibilityAndIsoCore`):**
   - `W e`, diagonal halting set `K`, `ManyOneRed`/`ManyOneEquiv`, `OneOneRed`/`OneOneEquiv`,
     `RecIso`, `IsProductive`, `IsCompletelyProductive`, and `IsCreative`.
   - `myhill55_halting_is_creative`, `productive_not_re`, `creative_not_computable`,
     `manyOneRed_preserves_productive`, and `productive_contains_infinite_re`.
2. **Myhill's Isomorphism Theorem (`PNP.Myhill55IsomorphismTheoremCore`):**
   - Explicit kernel-executable back-and-forth stage bijection `stageMap f g : ℕ → List (ℕ × ℕ)`.
   - `effective_cantor_schroeder_bernstein` and `myhill55_isomorphism_theorem`:
     `OneOneEquiv A B ↔ RecIso A B`.
3. **Creative Completeness & Sharpness (`PNP.Myhill55CreativeCompletenessTheorem`):**
   - Cylinder & Padding Lemmas (`cylinder_lemma`, `manyOneEquiv_iff_recIso_cyl`,
     `exists_padding_fn`).
   - `myhill55_productive_has_injective_fn` and `myhill55_productive_iff_completely_productive`.
   - Full 5-way characterization `myhill55_creative_iff_complete`:
     `IsCreative C ↔ IsMCompleteRE C ↔ IsOneOneCompleteRE C ↔ OneOneEquiv C K ↔ RecIso C K`.
   - `myhill55_sharpness_and_witnesses`: sharp `{0}` vs. `{0, 1}` separation of `≡_m` from `≡_1`
     and `RecIso`, plus kernel-verified concrete `stageMap` traces.
4. **Five Live Cross-Module Bridges (this module):**
   - **`PNP.ComputablePeanoProof`:** Proves `peanoProvable_re` directly from
     `primrecRel_proof_peano`, yielding `OneOneRed peanoProvable K`, the characterization
     `IsCreative peanoProvable ↔ RecIso peanoProvable K`, and the corollary that whenever `K`
     many-one reduces to `peanoProvable`, Peano provability is creative and recursively isomorphic
     to `K` (`peanoProvable_recIso_K_of_manyOneRed`). Also notes `FiniteObstruction.badCode` is
     computable (`primrecPred_badCode`), hence not creative.
   - **`PNP.FiniteAutomata`:** Shows every finite regular language compiled by
     `FiniteAutomata.compile` is decidable (hence not creative) and constructs concrete 1-word vs.
     2-word compiled DFAs whose coded sets are `ManyOneEquiv` yet neither `OneOneEquiv` nor
     `RecIso`, contrasting finite regular sets against creative `RE`-complete sets.
   - **`PNP.SelfReduciblePSPACE`:** Connects `SelfReduciblePSPACE.qbfWord_primrec` (`TQBF`) to
     computability theory (`qbfNatSet_computable`, `qbfNatSet_not_creative`), contrasting Myhill's
     unconditional isomorphism of all `RE`-complete sets against the open Berman–Hartmanis
     `P`-isomorphism conjecture for `NP`-complete and `PSPACE`-complete languages.
   - **`PNP.CKSAPTimeEqPSPACETheorem`:** Pairs `CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations`
     and `qbfATM_eval` with `myhill55_isomorphism_theorem`, contrasting unbounded computable
     bijections (`RecIso`) against polynomial-time / alternating-time resource bounds.
   - **`PNP.GrandBarrierSynthesis`:** Grand synthesis theorem uniting Myhill's unconditional `RE`
     isomorphism characterization with the choice-free constructive separations of
     `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`.

## Honest Scope Notes

- **Computable vs. polynomial-time isomorphism (Berman–Hartmanis conjecture):** Myhill's theorem
  gives an unconditional **unbounded computable** bijection (`RecIso`) between any two
  `RE`-complete (creative) sets, because unbounded back-and-forth chain chasing and `s-m-n`
  padding require no time bound. Its polynomial-time analogue — the Berman–Hartmanis conjecture
  that all `NP`-complete sets are `P`-isomorphic (and the corresponding question for
  `PSPACE`-complete sets) — remains open unconditionally and is known to fail relative to some
  oracles (Kurtz–Mahaney–Royer, 1989).
- **Peano provability completeness premise:** `peanoProvable_re` and `OneOneRed peanoProvable K`
  are unconditional via `ComputablePeanoProof.primrecRel_proof_peano`. The converse reduction
  `ManyOneRed K peanoProvable` (arithmetical Σ₁-representability of halting in consistent `Peano`)
  is taken as an explicit hypothesis in `peanoProvable_recIso_K_of_manyOneRed` rather than
  re-proving Matiyasevich/Kleene Σ₁-completeness of `Peano` here.
- **Unrelativized `P vs NP`:** This atlas formalizes classical computability results and links
  them to repository barrier/complexity modules; unrelativized `P vs NP` remains open.
-/

namespace PNP.CreativeIsomorphismMyhill55Atlas

open Denumerable Encodable
open PNP.Myhill55
open FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ## Bridge 1: `PNP.ComputablePeanoProof` — Peano Provability and Creativity -/

/-- The set of Gödel codes of formulas provable in `Peano` arithmetic (`∃ d, Proof Peano d φ`). -/
def peanoProvable : Set ℕ :=
  {φ | ∃ d : ℕ, Proof (V := ℕ) Peano d φ}

/-- **Bridge 1a (`peanoProvable_re`):** By `ComputablePeanoProof.primrecRel_proof_peano`, the set
of Gödel codes of `Peano`-provable formulas is recursively enumerable. -/
theorem peanoProvable_re : REPred peanoProvable := by
  have hcheck : Computable₂ (fun φ d : ℕ => PNP.ComputablePeanoProof.checkProofPeanoNat d φ) :=
    (PNP.ComputablePeanoProof.checkProofPeanoNat_primrec.comp Primrec.snd Primrec.fst).to_comp
  let p : ℕ → ℕ →. Bool :=
    fun φ d => Part.some (PNP.ComputablePeanoProof.checkProofPeanoNat d φ)
  have hr : Partrec (fun φ : ℕ => Nat.rfind (p φ)) :=
    Partrec.rfind hcheck.partrec₂
  refine REPred.of_eq hr.dom_re fun φ => ?_
  have hdom : (Nat.rfind (p φ)).Dom ↔ φ ∈ peanoProvable := by
    rw [Nat.rfind_dom]
    constructor
    · rintro ⟨d, hd, _⟩
      exact ⟨d, (PNP.ComputablePeanoProof.checkProofPeanoNat_iff d φ).mp
        (Part.mem_some_iff.mp hd).symm⟩
    · rintro ⟨d, hd⟩
      exact ⟨d, Part.mem_some_iff.mpr
        ((PNP.ComputablePeanoProof.checkProofPeanoNat_iff d φ).mpr hd).symm,
        fun _ => trivial⟩
  exact hdom

/-- **Bridge 1b:** The set of `Peano`-provable formula codes is unconditionally one-one reducible
to the diagonal halting set `K`. -/
theorem peanoProvable_oneOneRed_K : OneOneRed peanoProvable K :=
  halting_isOneOneCompleteRE.2 peanoProvable peanoProvable_re

/-- **Bridge 1c:** `peanoProvable` is creative iff it is recursively isomorphic to the halting
set `K`. -/
theorem peanoProvable_creative_iff_recIso_K :
    IsCreative peanoProvable ↔ RecIso peanoProvable K :=
  creative_iff_recIso_K peanoProvable

/-- **Bridge 1d:** Under standard representability of the halting set in `Peano`
(`ManyOneRed K peanoProvable`), the set of `Peano`-provable formulas is creative, `1`-complete for
`RE`, and recursively isomorphic to `K`. -/
theorem peanoProvable_recIso_K_of_manyOneRed (hrep : ManyOneRed K peanoProvable) :
    IsCreative peanoProvable ∧ IsOneOneCompleteRE peanoProvable ∧ RecIso peanoProvable K := by
  have hm : IsMCompleteRE peanoProvable :=
    ⟨peanoProvable_re, fun A hA =>
      (halting_isOneOneCompleteRE.2 A hA).toManyOneRed.trans hrep⟩
  have hcr : IsCreative peanoProvable := (creative_iff_mCompleteRE peanoProvable).mpr hm
  exact ⟨hcr, (creative_iff_oneOneCompleteRE peanoProvable).mp hcr,
    (creative_iff_recIso_K peanoProvable).mp hcr⟩

/-- **Bridge 1e:** By contrast, `FiniteObstruction.badCode` (direct proof-of-falsum codes) is
primitive recursive (`ComputablePeanoProof.primrecPred_badCode`), hence computable and strictly
non-creative. -/
theorem peano_badCode_not_creative :
    ComputablePred PNP.FiniteObstruction.badCode ∧ ¬ IsCreative PNP.FiniteObstruction.badCode := by
  have hcomp : ComputablePred PNP.FiniteObstruction.badCode :=
    PNP.ComputablePeanoProof.primrecPred_badCode.computablePred
  exact ⟨hcomp, fun hcr => creative_not_computable hcr hcomp⟩

/-! ## Bridge 2: `PNP.FiniteAutomata` — Decidable Regular Languages vs. Creative Sets -/

/-- Natural-number encoding of the regular language accepted by `FiniteAutomata.compile words`,
using the canonical partial inverse `Encodable.decode₂ (List Bool)`. -/
def compiledDFANatSet (words : List (List Bool)) : Set ℕ :=
  {n | ∃ w : List Bool, decode₂ (List Bool) n = some w ∧
    w ∈ (PNP.FiniteAutomata.compile words).accepts}

/-- Membership in `compiledDFANatSet words` is equivalent to `n ∈ words.map encode`. -/
theorem mem_compiledDFANatSet_iff (words : List (List Bool)) (n : ℕ) :
    n ∈ compiledDFANatSet words ↔ n ∈ words.map encode := by
  constructor
  · rintro ⟨w, hdec, hacc⟩
    have hw : w ∈ words := (PNP.FiniteAutomata.compile_accepts words w).mp hacc
    have heq : encode w = n := Encodable.mem_decode₂.mp hdec
    exact List.mem_map.mpr ⟨w, hw, heq⟩
  · intro hmem
    rcases List.mem_map.mp hmem with ⟨w, hw, rfl⟩
    exact ⟨w, Encodable.decode₂_encode w, (PNP.FiniteAutomata.compile_accepts words w).mpr hw⟩

/-- Every finite regular language compiled by `FiniteAutomata.compile` is computable on `ℕ`
(hence never creative). -/
theorem compiledDFANatSet_computable (words : List (List Bool)) :
    ComputablePred (compiledDFANatSet words) := by
  have hmem : Computable (fun n : ℕ => listMem (words.map encode) n) :=
    primrec₂_listMem.to_comp.comp (Computable.const (words.map encode)) Computable.id
  refine ComputablePred.computable_iff.mpr ⟨fun n => listMem (words.map encode) n, hmem, ?_⟩
  funext n
  refine propext ?_
  change n ∈ compiledDFANatSet words ↔ listMem (words.map encode) n = true
  rw [mem_compiledDFANatSet_iff, listMem_eq_true_iff]

/-- **Bridge 2a:** No finite regular language compiled by `FiniteAutomata.compile` is creative. -/
theorem compiledDFANatSet_not_creative (words : List (List Bool)) :
    ¬ IsCreative (compiledDFANatSet words) :=
  fun hcr => creative_not_computable hcr (compiledDFANatSet_computable words)

/-- **Bridge 2b (`finiteAutomata_m_vs_1_separation`):** Concrete 1-word vs. 2-word compiled DFAs
(`compile [[]]` and `compile [[], [false]]`) have `ManyOneEquiv` coded sets that fail `OneOneEquiv`
and `RecIso`, contrasting decidable finite regular languages against creative `RE`-complete sets
(which all collapse into a single recursive isomorphism type). -/
theorem finiteAutomata_m_vs_1_separation :
    Language.IsRegular (PNP.FiniteAutomata.compile ([[]] : List (List Bool))).accepts ∧
    Language.IsRegular (PNP.FiniteAutomata.compile ([[], [false]] : List (List Bool))).accepts ∧
    Myhill55.ManyOneEquiv (compiledDFANatSet [[]]) (compiledDFANatSet [[], [false]]) ∧
    ¬ Myhill55.OneOneEquiv (compiledDFANatSet [[]]) (compiledDFANatSet [[], [false]]) ∧
    ¬ RecIso (compiledDFANatSet [[]]) (compiledDFANatSet [[], [false]]) := by
  let a : ℕ := encode ([] : List Bool)
  let b : ℕ := encode ([false] : List Bool)
  have hab : a ≠ b := fun h => by
    have h0 : ([] : List Bool) = [false] := Encodable.encode_injective h
    cases h0
  have hS1 : compiledDFANatSet [[]] = {a} := by
    ext n
    rw [mem_compiledDFANatSet_iff]
    simp [a]
  have hS2 : compiledDFANatSet [[], [false]] = {a, b} := by
    ext n
    rw [mem_compiledDFANatSet_iff]
    simp [a, b]
  have hreg1 : Language.IsRegular (PNP.FiniteAutomata.compile ([[]] : List (List Bool))).accepts := by
    have heq : (PNP.FiniteAutomata.compile ([[]] : List (List Bool))).accepts =
        {w | w ∈ ([[]] : List (List Bool))} := by
      ext w; exact PNP.FiniteAutomata.compile_accepts _ w
    rw [heq]
    exact PNP.FiniteAutomata.list_language_regular _
  have hreg2 :
      Language.IsRegular (PNP.FiniteAutomata.compile ([[], [false]] : List (List Bool))).accepts := by
    have heq : (PNP.FiniteAutomata.compile ([[], [false]] : List (List Bool))).accepts =
        {w | w ∈ ([[], [false]] : List (List Bool))} := by
      ext w; exact PNP.FiniteAutomata.compile_accepts _ w
    rw [heq]
    exact PNP.FiniteAutomata.list_language_regular _
  have hm12 : ManyOneRed ({a} : Set ℕ) ({a, b} : Set ℕ) := by
    let c : ℕ := a + b + 1
    have hca : c ≠ a := by omega
    have hcb : c ≠ b := by omega
    refine ⟨fun x => if x = a then a else c, ?_, fun x => ?_⟩
    · have hc : Computable (fun x : ℕ => decide (x = a)) :=
        computable_nat_eq_decide.comp (Computable.id.pair (Computable.const a))
      refine (Computable.cond hc (Computable.const a) (Computable.const c)).of_eq fun x => ?_
      simp
    · by_cases hxa : x = a <;> simp [hxa, hca, hcb]
  have hm21 : ManyOneRed ({a, b} : Set ℕ) ({a} : Set ℕ) := by
    let c : ℕ := a + 1
    have hca : c ≠ a := by omega
    refine ⟨fun y => if y = a ∨ y = b then a else c, ?_, fun y => ?_⟩
    · have ha : Computable (fun y : ℕ => decide (y = a)) :=
        computable_nat_eq_decide.comp (Computable.id.pair (Computable.const a))
      have hb : Computable (fun y : ℕ => decide (y = b)) :=
        computable_nat_eq_decide.comp (Computable.id.pair (Computable.const b))
      have hor : Computable (fun y : ℕ => decide (y = a) || decide (y = b)) :=
        Primrec.or.to_comp.comp ha hb
      refine (Computable.cond hor (Computable.const a) (Computable.const c)).of_eq fun y => ?_
      by_cases hya : y = a <;> by_cases hyb : y = b <;> simp [hya, hyb]
    · by_cases hya : y = a <;> by_cases hyb : y = b <;> simp [hya, hyb, hca]
  have hnot1 : ¬ OneOneRed ({a, b} : Set ℕ) ({a} : Set ℕ) := by
    rintro ⟨g, _, hgi, hg⟩
    have hga : g a = a := by simpa using (hg a).mp (Or.inl rfl)
    have hgb : g b = a := by simpa using (hg b).mp (Or.inr rfl)
    exact hab (hgi (hga.trans hgb.symm))
  refine ⟨hreg1, hreg2, ?_, ?_, ?_⟩
  · rw [hS1, hS2]; exact ⟨hm12, hm21⟩
  · rw [hS1, hS2]; exact fun h => hnot1 h.2
  · rw [hS1, hS2]; exact fun h => hnot1 h.toOneOneEquiv.2

/-! ## Bridge 3: `PNP.SelfReduciblePSPACE` — `TQBF` vs. Creative `RE`-Completeness -/

/-- Natural-number encoding of the `PSPACE`-complete `TQBF` language `SelfReduciblePSPACE.qbfWord`. -/
def qbfNatSet : Set ℕ :=
  {n | ((decode (α := List Bool) n).map PNP.SelfReduciblePSPACE.qbfWord).getD false = true}

/-- **Bridge 3 (`qbfNatSet_computable_and_not_creative`):** Because
`SelfReduciblePSPACE.qbfWord` is primitive recursive (`qbfWord_primrec`), `qbfNatSet` is
computable (hence `RE`, `1`-reducible to `K`, and strictly non-creative). While Myhill's theorem
shows all `RE`-complete sets are unconditionally recursively isomorphic, the polynomial-time
analogue (Berman–Hartmanis `P`-isomorphism conjecture) for `NP`-complete and `PSPACE`-complete
languages such as `TQBF` remains open. -/
theorem qbfNatSet_computable_and_not_creative :
    ComputablePred qbfNatSet ∧
    REPred qbfNatSet ∧
    OneOneRed qbfNatSet K ∧
    ¬ IsCreative qbfNatSet := by
  have hdec : Computable (fun n : ℕ => decode (α := List Bool) n) :=
    Computable.decode
  have hmap : Computable (fun n : ℕ =>
      (decode (α := List Bool) n).map PNP.SelfReduciblePSPACE.qbfWord) :=
    Computable.option_map hdec
      (PNP.SelfReduciblePSPACE.qbfWord_primrec.to_comp.comp Computable.snd).to₂
  have hcomp_fn : Computable (fun n : ℕ =>
      ((decode (α := List Bool) n).map PNP.SelfReduciblePSPACE.qbfWord).getD false) :=
    Computable.option_getD hmap (Computable.const false)
  have hcomp : ComputablePred qbfNatSet :=
    ComputablePred.computable_iff.mpr ⟨_, hcomp_fn, funext fun _ => propext Iff.rfl⟩
  have hre : REPred qbfNatSet := hcomp.to_re
  exact ⟨hcomp, hre, halting_isOneOneCompleteRE.2 qbfNatSet hre,
    fun hcr => creative_not_computable hcr hcomp⟩

/-! ## Bridge 4: `PNP.CKSAPTimeEqPSPACETheorem` — Unbounded `RecIso` vs. Resource-Bounded `APTIME = PSPACE` -/

/-- **Bridge 4 (`myhill55_vs_cks_aptime_pspace_bridge`):** Pairs Myhill's unconditional computable
isomorphism characterization (`myhill55_creative_iff_complete`, `myhill55_isomorphism_theorem`)
with the Chandra–Kozen–Stockmeyer `APTIME = PSPACE` simulations and `TQBF ∈ ATIME(n)` theorem
(`CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations`, `qbfATM_eval`), highlighting the contrast
between unbounded computable bijections and resource-bounded complexity equivalences. -/
theorem myhill55_vs_cks_aptime_pspace_bridge :
    (∀ C : Set ℕ, IsCreative C ↔ RecIso C K) ∧
    (∀ A B : Set ℕ, Myhill55.OneOneEquiv A B ↔ RecIso A B) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L →
      PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) :=
  ⟨creative_iff_recIso_K,
   myhill55_isomorphism_theorem,
   PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Grand Atlas Capstone -/

/-- **Bridge 5 (`creative_isomorphism_myhill55_grand_atlas`):**
Grand capstone uniting all four flagship theorems of Myhill (1955) with the five repository
bridges (`ComputablePeanoProof`, `FiniteAutomata`, `SelfReduciblePSPACE`,
`CKSAPTimeEqPSPACETheorem`, and `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`). -/
theorem creative_isomorphism_myhill55_grand_atlas :
    -- (1) Flagship 1: Myhill's Isomorphism Theorem (`A ≡_1 B ↔ RecIso A B`)
    (∀ A B : Set ℕ, Myhill55.OneOneEquiv A B ↔ RecIso A B) ∧
    -- (2) Flagship 2: Productive ↔ Completely Productive & Injective Productive Function
    (∀ P : Set ℕ, IsProductive P ↔ IsCompletelyProductive P) ∧
    -- (3) Flagship 3: Full 5-way creative / RE-completeness / RecIso-to-K characterization
    (∀ C : Set ℕ,
      (IsCreative C ↔ IsMCompleteRE C) ∧
      (IsMCompleteRE C ↔ IsOneOneCompleteRE C) ∧
      (IsOneOneCompleteRE C ↔ Myhill55.OneOneEquiv C K) ∧
      (Myhill55.OneOneEquiv C K ↔ RecIso C K)) ∧
    -- (4) Flagship 4: Sharp `m`-equiv vs. `1`-equiv separation & Cylinder Lemma
    (Myhill55.ManyOneEquiv ({0} : Set ℕ) ({0, 1} : Set ℕ) ∧
      ¬ Myhill55.OneOneEquiv ({0} : Set ℕ) ({0, 1} : Set ℕ) ∧
      ∀ A B : Set ℕ, Myhill55.ManyOneEquiv A B ↔ RecIso (cyl A) (cyl B)) ∧
    -- (5) Live Peano, FiniteAutomata, TQBF/CKS, and GrandBarrierSynthesis bridges
    (REPred peanoProvable ∧ OneOneRed peanoProvable K) ∧
    (Myhill55.ManyOneEquiv (compiledDFANatSet [[]]) (compiledDFANatSet [[], [false]]) ∧
      ¬ RecIso (compiledDFANatSet [[]]) (compiledDFANatSet [[], [false]])) ∧
    (ComputablePred qbfNatSet ∧ ¬ IsCreative qbfNatSet) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨myhill55_isomorphism_theorem,
   myhill55_productive_iff_completely_productive,
   myhill55_creative_iff_complete,
   ⟨manyOneEquiv_singleton_pair, not_oneOneEquiv_singleton_pair, manyOneEquiv_iff_recIso_cyl⟩,
   ⟨peanoProvable_re, peanoProvable_oneOneRed_K⟩,
   ⟨finiteAutomata_m_vs_1_separation.2.2.1, finiteAutomata_m_vs_1_separation.2.2.2.2⟩,
   ⟨qbfNatSet_computable_and_not_creative.1, qbfNatSet_computable_and_not_creative.2.2.2⟩,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩

end PNP.CreativeIsomorphismMyhill55Atlas
