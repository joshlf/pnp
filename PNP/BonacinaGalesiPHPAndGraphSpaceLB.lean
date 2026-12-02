/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BonacinaGalesiMatchingFamiliesCore
import PNP.OntoAndBijectivePHPCore
import PNP.GraphBijectivePHPExpanderResLB
import PNP.GalesiPudlakThapenCPSpace
import PNP.RazborovPCPHPLowerBound
import PNP.PigeonholeVariantsAndTFNPAtlas
import PNP.AlgebraicVsSemiAlgebraicSpaceAtlas

/-!
# Bonacina–Galesi All-Field `PCR` Monomial-Space Lower Bounds for `PHP`, `OntoPHP`, & Expander Graph `PHP`

Instantiates the Bonacina–Galesi (*J. ACM* 62(3):23, 2015, `doi:10.1145/2699438`) abstract
`k`-matching-family and rational-expander online-matching engine from
`PNP.BonacinaGalesiMatchingFamiliesCore` across the Pigeonhole Principle hierarchy over **every**
field `[Field F]`, together with a formal proof of the Filmus–Lauria–Mikša–Nordström–Vinyals
(*ICALP 2013*) hole-coordinate `k`-family obstruction for functional `FPHP_n`:

1. **Dense `PHP_n` and `OntoPHP_n` Linear All-Field `PCR_F` Monomial Space (`Section 1`):**
   - Constructs hole-indexed coordinate spaces `phpCoordSpace n` (`Val _ = Option (Fin (n + 1))`)
     and `ontoPHPCoordSpace n` (`Val _ = Fin (n + 1)` for `1 ≤ n`), together with explicit
     `n`-matching families `phpMatchingFamily n` and `ontoPHPMatchingFamily n`.
   - Proves `(n + 2) / 4 < pcrMonomialSpace π` for both `phpCNF n` (`bg_pcr_php_monomial_space_lb`)
     and `ontoPHPCNF n` (`bg_pcr_ontoPHP_monomial_space_lb`) over every `[Field F]`, along with
     `NSSpaceProof F` and `ResSpaceProof` corollaries.

2. **Bounded-Degree Bipartite Expander Graph `PHP` & `OntoPHP` (`Section 2`):**
   - Defines `graphPHPCNF G` and `graphOntoPHPCNF G` reusing `graphTotalityClauses`,
     `graphHoleInjClauses`, and `graphOntoClauses` from `PNP.OntoAndBijectivePHPCore`.
   - Proves choice-free unsatisfiability (`R < L`), constant width (`≤ max Δ 2`), and unconditional
     all-field linear `PCR_F` monomial-space lower bounds on rational `(2 * s, 2 + p / q)`-bipartite
     expanders (`bg_pcr_graphPHP_rat_expander_monomial_space_lb` and
     `bg_pcr_graphOntoPHP_rat_expander_monomial_space_lb`).
   - Instantiates on the explicit choice-free `Δ ≤ 10`, `(n / 160000, 6)`-vertex expander
     `explicitExpanderBipartiteGraph n` (`320000 ≤ n`), proving linear `(n / 320000) / 2 < s`
     monomial space on constant-width `10`-CNFs `graphPHPCNF` and `graphOntoPHPCNF`, alongside
     unconditional `Ω(√n)` `PCR_F` monomial space on constant-degree-refutable
     `graphBijectivePHPCNF (explicitExpanderBipartiteGraph n)` via GKT25.

3. **FLMNV `FPHP` `IsKFamily` Obstruction & Cross-System PHP Contrast (`Section 3`):**
   - Proves `bg_hole_kfamily_fphp_obstruction`: for every `n ≥ 2` and `k ≥ 4`, `fphpCNF n` admits
     no hole-coordinate `IsKFamily (phpCoordSpace n) (fphpCNF n) k`, formally capturing why
     independent-block matching families fail once functionality clauses couple distinct holes.
   - Synthesizes `php_space_degree_cp_contrast`: non-pebbling `Ω(n)` all-field `PCR_F` monomial
     space on `PHP_n`, `OntoPHP_n`, and `10`-CNF expander `GraphPHP`/`GraphOntoPHP` vs. `O(1)`
     (`≤ 4`) Cutting Planes line space, degree-`1` `NS_F` on `ontoFPHPAxioms`, `O(n^4)` `PCR_F` on
     `bijectivePHPCNF n`, and `> n / 2` `PCR_F` degree on `fphpCNFAxioms`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BonacinaGalesiPHPAndGraphSpaceLB

open PNP.FiniteSearch PNP.SATCertificate
open PNP.PigeonholeTreeResolution hiding Word
open PNP.AC0FregeTseitinCore (ontoHoleClause ontoHoleCNF pigeonFuncClause pigeonFuncCNF)
open PNP.DAGResolutionWidthSize
open PNP.IdealProofSystem
open PNP.PolynomialCalculusPHP
open PNP.BlackboardProofSpaceCore
open PNP.GalesiPudlakThapenCPSpace
open PNP.GalesiKolodziejczykThapenPCRSpace
open PNP.PCRShadowLocalityAndMatching
open PNP.AlgebraicPebblingSpaceCore
open PNP.AlgebraicVsSemiAlgebraicSpaceAtlas
open PNP.OntoAndBijectivePHPCore
open PNP.GraphBijectivePHPExpanderResLB
open PNP.RazborovPCPHPLowerBound
open PNP.PigeonholeVariantsAndTFNPAtlas
open PNP.BonacinaGalesiMatchingFamiliesCore

/-! ## Section 1: Dense `PHP_n` & `OntoPHP_n` Linear All-Field `PCR_F` Monomial Space -/

/-- Hole index `v.val % n : Fin n` of a Pigeonhole variable `v : Fin ((n + 1) * n)` when `1 ≤ n`. -/
def phpVarHole {n : Nat} (hn : 1 ≤ n) (v : Fin ((n + 1) * n)) : Fin n :=
  ⟨v.val % n, Nat.mod_lt v.val (by omega)⟩

/-- Pigeon index `v.val / n : Fin (n + 1)` of a Pigeonhole variable `v : Fin ((n + 1) * n)` when `1 ≤ n`. -/
def phpVarPigeon {n : Nat} (hn : 1 ≤ n) (v : Fin ((n + 1) * n)) : Fin (n + 1) :=
  ⟨v.val / n, (Nat.div_lt_iff_lt_mul (by omega)).mpr v.isLt⟩

/-- `phpVarHole hn (phpVar n i j) = j`. -/
@[simp] theorem phpVarHole_phpVar {n : Nat} (hn : 1 ≤ n) (i : Fin (n + 1)) (j : Fin n) :
    phpVarHole hn (phpVar n i j) = j := by
  apply Fin.ext
  dsimp only [phpVarHole, phpVar]
  rw [Nat.mul_comm i.val n, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt j.isLt

/-- `phpVarPigeon hn (phpVar n i j) = i`. -/
@[simp] theorem phpVarPigeon_phpVar {n : Nat} (hn : 1 ≤ n) (i : Fin (n + 1)) (j : Fin n) :
    phpVarPigeon hn (phpVar n i j) = i := by
  apply Fin.ext
  dsimp only [phpVarPigeon, phpVar]
  have h1 : (i.val * n + j.val) / n = i.val + j.val / n := by
    rw [Nat.mul_comm i.val n, Nat.mul_add_div (by omega)]
  rw [h1, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

/-- Reconstructing `v` from `phpVarPigeon` and `phpVarHole`. -/
theorem phpVar_pigeon_hole {n : Nat} (hn : 1 ≤ n) (v : Fin ((n + 1) * n)) :
    phpVar n (phpVarPigeon hn v) (phpVarHole hn v) = v := by
  apply Fin.ext
  dsimp only [phpVar, phpVarPigeon, phpVarHole]
  have h := Nat.div_add_mod v.val n
  rw [Nat.mul_comm (v.val / n) n]
  exact h

/-- Hole-indexed `BGCoordSpace` for relational `PHP_n^{n+1}` (`1 ≤ n`):
coordinates are holes `Fin n`, each holding `Option (Fin (n + 1))`, and `evalWorld` is
`phpHoleAssign`. -/
def phpCoordSpace (n : Nat) (_hn : 1 ≤ n) : BGCoordSpace ((n + 1) * n) where
  ι := Fin n
  Val := fun _ => Option (Fin (n + 1))
  defaultVal := fun _ => none
  coord := fun v => (decodePhpVar n v).2
  evalWorld := phpHoleAssign
  evalWorld_local := by
    intro ω₁ ω₂ v h
    dsimp only [phpHoleAssign]
    rw [h]
  exists_bool_witness := by
    intro v b
    cases b with
    | false =>
        exact ⟨none, fun ω hω => by simp [phpHoleAssign, hω]⟩
    | true =>
        exact ⟨some (decodePhpVar n v).1, fun ω hω => by simp [phpHoleAssign, hω]⟩

/-- Explicit Bonacina–Galesi `n`-matching family `phpMatchingFamily n` on `phpCNF n` (`1 ≤ n`). -/
def phpMatchingFamily (n : Nat) (hn : 1 ≤ n) :
    IsKFamily (phpCoordSpace n hn) (phpCNF n) n where
  adm := fun _ => True
  empty_adm := trivial
  sub_closed := fun _ _ => trivial
  extend_clause := by
    intro C _ hC c hc
    rcases mem_phpCNF_cases hc with ⟨i, rfl⟩ | ⟨i₁, i₂, hne, j, rfl⟩
    · right
      have huniv : (Finset.univ : Finset (phpCoordSpace n hn).ι).card = n := Fintype.card_fin n
      have hfree : 2 ≤ (Finset.univ \ C).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, huniv]
        omega
      obtain ⟨j₁, hj₁, j₂, hj₂, hj12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ C).card)
      let B : BGBlock (phpCoordSpace n hn) :=
        { c₁ := j₁, c₂ := j₂, hne := hj12
          P₁ := fun x => x = some i, P₂ := fun y => y = some i
          hP₁ := ⟨some i, rfl⟩, hP₂ := ⟨some i, rfl⟩ }
      refine ⟨B, ?_, trivial, ?_⟩
      · rw [Finset.disjoint_left]
        intro j hjB hjC
        simp only [B, BGBlock.mem_coords_iff] at hjB
        rcases hjB with rfl | rfl
        · exact (Finset.mem_sdiff.mp hj₁).2 hjC
        · exact (Finset.mem_sdiff.mp hj₂).2 hjC
      · intro ω hsat
        rcases hsat with h1 | h2
        · exact eval_phpTotalityClause_phpHoleAssign ω h1
        · exact eval_phpTotalityClause_phpHoleAssign ω h2
    · left
      intro ω
      exact eval_phpInjectivityClause_phpHoleAssign ω hne j

/-- **Bonacina–Galesi Linear All-Field `PCR` Monomial-Space Lower Bound on `phpCNF n`
(`bg_pcr_php_monomial_space_lb`):**
Over EVERY field `[Field F]`, every blackboard `PCRSpaceProof F (phpCNF n)` requires monomial
space strictly exceeding `(n + 2) / 4` (sharper than `n / 4`, completely independent of `char F`). -/
theorem bg_pcr_php_monomial_space_lb {F : Type} [Field F] (n : Nat)
    (π : PCRSpaceProof F (phpCNF n)) :
    (n + 2) / 4 < pcrMonomialSpace π := by
  by_cases hn : 1 ≤ n
  · exact bg_kfamily_pcr_monomial_space_lb (phpMatchingFamily n hn) π
  · have hn0 : n = 0 := by omega
    subst hn0
    have h1 := one_le_pcrMonomialSpace π
    omega

/-- Total hole-to-pigeon assignment `Fin n → Fin (n + 1)` lifted into `Assignment ((n + 1) * n)`
for `ontoPHPCNF n`. -/
def ontoPHPHoleAssign {n : Nat} (ω : Fin n → Fin (n + 1)) : Assignment ((n + 1) * n) :=
  phpHoleAssign (fun j => some (ω j))

/-- Every total hole-to-pigeon map satisfies every hole-surjectivity clause `ontoHoleClause n j`. -/
theorem eval_ontoHoleClause_ontoPHPHoleAssign {n : Nat} (ω : Fin n → Fin (n + 1)) (j : Fin n) :
    (ontoHoleClause n j).eval (ontoPHPHoleAssign ω) = true := by
  rw [Clause.eval_eq_true_iff]
  refine ⟨⟨phpVar n (ω j) j, true⟩, List.mem_map.mpr ⟨ω j, List.mem_finRange _, rfl⟩, ?_⟩
  simp [Lit.eval, ontoPHPHoleAssign, phpHoleAssign_phpVar]

/-- Hole-indexed `BGCoordSpace` for surjective `OntoPHP_n^{n+1}` (`1 ≤ n`):
coordinates are holes `Fin n`, each holding a total pigeon `Fin (n + 1)` (automatically satisfying
both hole injectivity and hole surjectivity!). -/
def ontoPHPCoordSpace (n : Nat) (hn : 1 ≤ n) : BGCoordSpace ((n + 1) * n) where
  ι := Fin n
  Val := fun _ => Fin (n + 1)
  defaultVal := fun _ => ⟨0, Nat.succ_pos n⟩
  coord := fun v => (decodePhpVar n v).2
  evalWorld := ontoPHPHoleAssign
  evalWorld_local := by
    intro ω₁ ω₂ v h
    simp [ontoPHPHoleAssign, phpHoleAssign, h]
  exists_bool_witness := by
    intro v b
    cases b with
    | true =>
        exact ⟨(decodePhpVar n v).1, fun ω hω => by simp [ontoPHPHoleAssign, phpHoleAssign, hω]⟩
    | false =>
        let p : Fin (n + 1) := (decodePhpVar n v).1
        let alt : Fin (n + 1) := if p.val = 0 then ⟨1, by omega⟩ else ⟨0, Nat.succ_pos n⟩
        have halt_ne : alt ≠ p := by
          intro heq
          have hv := congrArg Fin.val heq
          dsimp only [alt] at hv
          split_ifs at hv with h0
          · dsimp only at hv; omega
          · exact h0 hv.symm
        exact ⟨alt, fun ω hω => by simp [ontoPHPHoleAssign, phpHoleAssign, hω, halt_ne, p]⟩

/-- Explicit Bonacina–Galesi `n`-matching family `ontoPHPMatchingFamily n` on `ontoPHPCNF n` (`1 ≤ n`). -/
def ontoPHPMatchingFamily (n : Nat) (hn : 1 ≤ n) :
    IsKFamily (ontoPHPCoordSpace n hn) (ontoPHPCNF n) n where
  adm := fun _ => True
  empty_adm := trivial
  sub_closed := fun _ _ => trivial
  extend_clause := by
    intro C _ hC c hc
    rcases List.mem_append.mp hc with hphp | honto
    · rcases mem_phpCNF_cases hphp with ⟨i, rfl⟩ | ⟨i₁, i₂, hne, j, rfl⟩
      · right
        have huniv : (Finset.univ : Finset (ontoPHPCoordSpace n hn).ι).card = n := Fintype.card_fin n
        have hfree : 2 ≤ (Finset.univ \ C).card := by
          rw [Finset.card_sdiff, Finset.inter_univ, huniv]
          omega
        obtain ⟨j₁, hj₁, j₂, hj₂, hj12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ C).card)
        let B : BGBlock (ontoPHPCoordSpace n hn) :=
          { c₁ := j₁, c₂ := j₂, hne := hj12
            P₁ := fun x => x = i, P₂ := fun y => y = i
            hP₁ := ⟨i, rfl⟩, hP₂ := ⟨i, rfl⟩ }
        refine ⟨B, ?_, trivial, ?_⟩
        · rw [Finset.disjoint_left]
          intro j hjB hjC
          simp only [B, BGBlock.mem_coords_iff] at hjB
          rcases hjB with rfl | rfl
          · exact (Finset.mem_sdiff.mp hj₁).2 hjC
          · exact (Finset.mem_sdiff.mp hj₂).2 hjC
        · intro ω hsat
          rcases hsat with h1 | h2
          · exact eval_phpTotalityClause_phpHoleAssign (fun k => some (ω k)) (congrArg some h1)
          · exact eval_phpTotalityClause_phpHoleAssign (fun k => some (ω k)) (congrArg some h2)
      · left
        intro ω
        exact eval_phpInjectivityClause_phpHoleAssign (fun k => some (ω k)) hne j
    · left
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp honto
      intro ω
      exact eval_ontoHoleClause_ontoPHPHoleAssign ω j

/-- **Bonacina–Galesi Linear All-Field `PCR` Monomial-Space Lower Bound on `ontoPHPCNF n`
(`bg_pcr_ontoPHP_monomial_space_lb`):**
Over EVERY field `[Field F]`, every blackboard `PCRSpaceProof F (ontoPHPCNF n)` requires monomial
space strictly exceeding `(n + 2) / 4` (even with all hole-surjectivity clauses present!). -/
theorem bg_pcr_ontoPHP_monomial_space_lb {F : Type} [Field F] (n : Nat)
    (π : PCRSpaceProof F (ontoPHPCNF n)) :
    (n + 2) / 4 < pcrMonomialSpace π := by
  by_cases hn : 1 ≤ n
  · exact bg_kfamily_pcr_monomial_space_lb (ontoPHPMatchingFamily n hn) π
  · have hn0 : n = 0 := by omega
    subst hn0
    have h1 := one_le_pcrMonomialSpace π
    omega

/-- Blackboard Nullstellensatz and Resolution linear space corollaries for `ontoPHPCNF n`. -/
theorem bg_ns_and_res_ontoPHP_space_lb (n : Nat) :
    (∀ (F : Type) [Field F] (π : NSSpaceProof F (ontoPHPCNF n)),
      (n + 2) / 4 < nsMonomialSpace π + 6) ∧
    (∀ π : ResSpaceProof (ontoPHPCNF n),
      (n + 2) / 4 < resClauseSpace π + 6) := by
  refine ⟨fun F _ π => ?_, fun π => ?_⟩
  · let sim := nsSpace_to_pcrSpace π
    exact lt_of_lt_of_le (bg_pcr_ontoPHP_monomial_space_lb n sim.1) sim.2.1
  · let sim := resSpace_to_pcrSpace Rat π
    exact lt_of_lt_of_le (bg_pcr_ontoPHP_monomial_space_lb n sim.1) sim.2.1

/-! ## Section 2: Bounded-Degree Bipartite Expander Graph `PHP` & `OntoPHP` -/

/-- Relational bipartite graph Pigeonhole Principle CNF (`graphPHPCNF G`): pigeon totality
clauses `⋁_{e ∈ ∂(i)} x_e` together with hole injectivity clauses `¬x_{e₁} ∨ ¬x_{e₂}`. -/
def graphPHPCNF {L R : Nat} (G : BipartitePHPGraph L R) : CNF G.numEdges :=
  graphTotalityClauses G ++ graphHoleInjClauses G

/-- Surjective (onto) bipartite graph Pigeonhole Principle CNF (`graphOntoPHPCNF G`):
`graphPHPCNF G` extended with hole surjectivity clauses `⋁_{e ∈ ∂(j)} x_e`. -/
def graphOntoPHPCNF {L R : Nat} (G : BipartitePHPGraph L R) : CNF G.numEdges :=
  graphTotalityClauses G ++ graphHoleInjClauses G ++ graphOntoClauses G

/-- Every clause of `graphPHPCNF G` belongs to `graphOntoPHPCNF G`. -/
theorem graphPHPCNF_subset_graphOntoPHPCNF {L R : Nat} (G : BipartitePHPGraph L R) :
    ∀ c ∈ graphPHPCNF G, c ∈ graphOntoPHPCNF G :=
  fun _ hc => List.mem_append_left _ hc

/-- Every clause of `graphOntoPHPCNF G` belongs to `graphBijectivePHPCNF G`. -/
theorem graphOntoPHPCNF_subset_graphBijectivePHPCNF {L R : Nat} (G : BipartitePHPGraph L R) :
    ∀ c ∈ graphOntoPHPCNF G, c ∈ graphBijectivePHPCNF G := by
  intro c hc
  rcases List.mem_append.mp hc with h1 | honto
  · rcases List.mem_append.mp h1 with htot | hinj
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ htot))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hinj))
  · exact List.mem_append_right _ honto

/-- Clause width of `graphPHPCNF G` and `graphOntoPHPCNF G` is bounded by `max Δ 2` whenever
`G.MaxDegree Δ`. -/
theorem graphOntoPHPCNF_width_le {L R Δ : Nat} {G : BipartitePHPGraph L R}
    (hdeg : G.MaxDegree Δ) :
    cnfWidth (graphPHPCNF G) ≤ max Δ 2 ∧ cnfWidth (graphOntoPHPCNF G) ≤ max Δ 2 := by
  have hbij := graphBijectivePHPCNF_width_le hdeg
  have hcw : ∀ (cnf : CNF G.numEdges), (∀ c ∈ cnf, c ∈ graphBijectivePHPCNF G) →
      cnfWidth cnf ≤ max Δ 2 := by
    intro cnf hsub
    have hall : ∀ c ∈ cnf, clauseWidth c ≤ max Δ 2 := fun c hc =>
      le_trans (clauseWidth_le_length c) (hbij c (hsub c hc))
    dsimp only [cnfWidth]
    suffices h : ∀ (cs : List (Clause G.numEdges)) (init : Nat), init ≤ max Δ 2 →
        (∀ c ∈ cs, clauseWidth c ≤ max Δ 2) →
        cs.foldl (fun m c => max m (clauseWidth c)) init ≤ max Δ 2 from
      h cnf 0 (Nat.zero_le _) hall
    intro cs init hinit hcs
    induction cs generalizing init with
    | nil => exact hinit
    | cons c cs ih =>
        exact ih (max init (clauseWidth c)) (max_le hinit (hcs c List.mem_cons_self))
          (fun d hd => hcs d (List.mem_cons_of_mem c hd))
  exact ⟨hcw _ (fun c hc => graphOntoPHPCNF_subset_graphBijectivePHPCNF G c
      (graphPHPCNF_subset_graphOntoPHPCNF G c hc)),
    hcw _ (graphOntoPHPCNF_subset_graphBijectivePHPCNF G)⟩

/-- Choice-free unsatisfiability of `graphPHPCNF G` (and hence `graphOntoPHPCNF G`) whenever
`R < L`. -/
theorem graphPHPCNF_unsat {L R : Nat} (G : BipartitePHPGraph L R) (hRL : R < L) :
    (graphPHPCNF G).Unsatisfiable ∧ (graphOntoPHPCNF G).Unsatisfiable := by
  have hphp : (graphPHPCNF G).Unsatisfiable := by
    intro a
    cases hev : (graphPHPCNF G).eval a with
    | false => rfl
    | true =>
        exfalso
        have htot : ∀ i : Fin L, ∃ e : Fin G.numEdges, G.src e = i ∧ a e = true := by
          intro i
          have hmem : ((G.pigeonEdges i).map fun e => (⟨e, true⟩ : Lit G.numEdges)) ∈ graphPHPCNF G :=
            List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
          have hc := (CNF.eval_eq_true_iff _ a).mp hev _ hmem
          obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff _ a).mp hc
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
          exact ⟨e, (G.mem_pigeonEdges_iff i e).mp he, by simpa [Lit.eval] using hlev⟩
        let f : Fin L → Fin R := fun i => G.dst (Classical.choose (htot i))
        have hinj : Function.Injective f := by
          intro i₁ i₂ heq
          let e₁ := Classical.choose (htot i₁)
          let e₂ := Classical.choose (htot i₂)
          have h1 := Classical.choose_spec (htot i₁)
          have h2 := Classical.choose_spec (htot i₂)
          let j : Fin R := f i₁
          have hinj_j : (pairwiseNegClauses (G.holeEdges j)).eval a = true := by
            rw [CNF.eval_eq_true_iff]
            intro c hc
            have hmem : c ∈ graphPHPCNF G :=
              List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hc⟩)
            exact (CNF.eval_eq_true_iff _ a).mp hev c hmem
          have he1_in : e₁ ∈ G.holeEdges j := (G.mem_holeEdges_iff j e₁).mpr rfl
          have he2_in : e₂ ∈ G.holeEdges j := (G.mem_holeEdges_iff j e₂).mpr heq.symm
          have he12 : e₁ = e₂ := mem_pairwiseNegClauses_unique hinj_j he1_in he2_in h1.2 h2.2
          rw [← h1.1, ← h2.1]
          exact congrArg G.src he12
        have hcard := Fintype.card_le_of_injective f hinj
        simp only [Fintype.card_fin] at hcard
        omega
  exact ⟨hphp, cnf_unsat_of_subset (graphPHPCNF_subset_graphOntoPHPCNF G) hphp⟩

/-- Hole-indexed `BGCoordSpace` for `graphPHPCNF G`: coordinates are holes `Fin R`, each holding
`Option (Fin L)`, and edge `e` is `true` iff `ω (G.dst e) = some (G.src e)`. -/
def graphPHPCoordSpace {L R : Nat} (G : BipartitePHPGraph L R) : BGCoordSpace G.numEdges where
  ι := Fin R
  Val := fun _ => Option (Fin L)
  defaultVal := fun _ => none
  coord := fun e => G.dst e
  evalWorld := fun ω e => decide (ω (G.dst e) = some (G.src e))
  evalWorld_local := fun ω₁ ω₂ e h => by simp [h]
  exists_bool_witness := by
    intro e b
    cases b with
    | false => exact ⟨none, fun ω hω => by simp [hω]⟩
    | true => exact ⟨some (G.src e), fun ω hω => by simp [hω]⟩

/-- Pigeon-to-hole incidence `Finset` of `G : BipartitePHPGraph L R`: `inc i = { j | G.adj i j }`. -/
def graphPigeonNbrs {L R : Nat} (G : BipartitePHPGraph L R) (i : Fin L) : Finset (Fin R) :=
  ((List.finRange R).filter fun j => G.adj i j).toFinset

/-- Membership characterization for `graphPigeonNbrs G i`. -/
@[simp] theorem mem_graphPigeonNbrs_iff {L R : Nat} (G : BipartitePHPGraph L R)
    (i : Fin L) (j : Fin R) : j ∈ graphPigeonNbrs G i ↔ G.adj i j = true := by
  simp [graphPigeonNbrs]

private theorem graphHoleInj_sat_of_holeMap {L R : Nat} (G : BipartitePHPGraph L R)
    (hmap : Fin R → Option (Fin L)) {c : Clause G.numEdges} (hc : c ∈ graphHoleInjClauses G) :
    c.eval (fun e => decide (hmap (G.dst e) = some (G.src e))) = true := by
  obtain ⟨j, _, hcj⟩ := List.mem_flatMap.mp hc
  have hpair : ∀ (es : List (Fin G.numEdges)), es.Nodup → (∀ e ∈ es, G.dst e = j) →
      ∀ d ∈ pairwiseNegClauses es,
        d.eval (fun e => decide (hmap (G.dst e) = some (G.src e))) = true := by
    intro es
    induction es with
    | nil => intro _ _ _ h; cases h
    | cons e₀ es ih =>
        intro hnd hdst d hd
        obtain ⟨he₀_nin, hes_nd⟩ := List.nodup_cons.mp hnd
        rcases List.mem_append.mp hd with hhead | htail
        · obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hhead
          have hne : e₀ ≠ e₁ := fun h => he₀_nin (h ▸ he₁)
          have hsrc_ne : G.src e₀ ≠ G.src e₁ := fun hs =>
            hne (G.src_dst_inj hs ((hdst e₀ List.mem_cons_self).trans
              (hdst e₁ (List.mem_cons_of_mem _ he₁)).symm))
          rw [Clause.eval_eq_true_iff]
          by_cases h0 : hmap j = some (G.src e₀)
          · refine ⟨⟨e₁, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
            dsimp only [Lit.eval]
            rw [hdst e₁ (List.mem_cons_of_mem _ he₁), h0]
            simp [hsrc_ne]
          · refine ⟨⟨e₀, false⟩, List.mem_cons_self, ?_⟩
            dsimp only [Lit.eval]
            rw [hdst e₀ List.mem_cons_self]
            simp [h0]
        · exact ih hes_nd (fun e he => hdst e (List.mem_cons_of_mem _ he)) d htail
  exact hpair (G.holeEdges j) (G.holeEdges_nodup j) (fun e he => (G.mem_holeEdges_iff j e).mp he) c hcj

/-- **Bonacina–Galesi Rational-Expander Graph `PHP` All-Field `PCR` Monomial-Space Lower Bound
(`bg_pcr_graphPHP_rat_expander_monomial_space_lb`):**
For ANY bipartite graph `G : BipartitePHPGraph L R` whose pigeon-to-hole incidence is a rational
`(2 * s, 2 + p / q)`-bipartite expander (`1 ≤ p`, `1 ≤ q`) and ANY field `[Field F]`, every
blackboard `PCRSpaceProof F (graphPHPCNF G)` requires `(((p * s) / q) + 6) / 8 < pcrMonomialSpace π`. -/
theorem bg_pcr_graphPHP_rat_expander_monomial_space_lb {F : Type} [Field F] {L R s p q : Nat}
    (G : BipartitePHPGraph L R) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hexp : IsRatBipartiteExpander (graphPigeonNbrs G) (2 * s) 2 p q)
    (π : PCRSpaceProof F (graphPHPCNF G)) :
    (((p * s) / q) + 6) / 8 < pcrMonomialSpace π := by
  let S := graphPHPCoordSpace G
  let cov : ∀ (i : Fin L) (j : Fin R), j ∈ graphPigeonNbrs G i → S.Val j → Prop :=
    fun i _ _ val => val = some i
  refine bg_rat_expander_pcr_monomial_space_lb (S := S) (inc := graphPigeonNbrs G)
    hp hq hexp cov (fun i _ _ => ⟨some i, rfl⟩) ?_ π
  intro c hc
  rcases List.mem_append.mp hc with htot | hinj
  · right
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
    refine ⟨i, fun j hj ω hval => ?_⟩
    have hadj : G.adj i j = true := (mem_graphPigeonNbrs_iff G i j).mp hj
    have hedge : (i, j) ∈ G.edges := (G.mem_edges_iff i j).mpr hadj
    obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp hedge
    let e : Fin G.numEdges := ⟨idx, hlt⟩
    have hsrc : G.src e = i := congrArg Prod.fst heq
    have hdst : G.dst e = j := congrArg Prod.snd heq
    rw [Clause.eval_eq_true_iff]
    refine ⟨⟨e, true⟩, List.mem_map.mpr ⟨e, (G.mem_pigeonEdges_iff i e).mpr hsrc, rfl⟩, ?_⟩
    dsimp only [Lit.eval, S, graphPHPCoordSpace]
    rw [hdst, hsrc, hval]
    simp
  · left
    intro ω
    exact graphHoleInj_sat_of_holeMap G ω hinj

/-- Hole-indexed `BGCoordSpace` for surjective `graphOntoPHPCNF G` whenever every hole `j : Fin R`
has at least two incident pigeons (`∀ j, ∃ i₁ i₂, i₁ ≠ i₂ ∧ G.adj i₁ j = true ∧ G.adj i₂ j = true`). -/
noncomputable def graphOntoPHPCoordSpace {L R : Nat} (G : BipartitePHPGraph L R)
    (hdeg2 : ∀ j : Fin R, ∃ i₁ i₂ : Fin L, i₁ ≠ i₂ ∧ G.adj i₁ j = true ∧ G.adj i₂ j = true) :
    BGCoordSpace G.numEdges where
  ι := Fin R
  Val := fun j => { i : Fin L // G.adj i j = true }
  defaultVal := fun j => ⟨Classical.choose (hdeg2 j), (Classical.choose_spec (hdeg2 j)).choose_spec.2.1⟩
  coord := fun e => G.dst e
  evalWorld := fun ω e => decide ((ω (G.dst e)).1 = G.src e)
  evalWorld_local := fun ω₁ ω₂ e h => by simp [h]
  exists_bool_witness := by
    intro e b
    cases b with
    | true =>
        exact ⟨⟨G.src e, G.adj_src_dst e⟩, fun ω hω => by simp [hω]⟩
    | false =>
        obtain ⟨i₁, i₂, hne, ha₁, ha₂⟩ := hdeg2 (G.dst e)
        by_cases h1 : i₁ = G.src e
        · refine ⟨⟨i₂, ha₂⟩, fun ω hω => ?_⟩
          have hne2 : i₂ ≠ G.src e := fun h => hne (h1.trans h.symm)
          simp [hω, hne2]
        · exact ⟨⟨i₁, ha₁⟩, fun ω hω => by simp [hω, h1]⟩

/-- **Bonacina–Galesi Rational-Expander Graph `OntoPHP` All-Field `PCR` Monomial-Space Lower Bound
(`bg_pcr_graphOntoPHP_rat_expander_monomial_space_lb`):**
For ANY bipartite graph `G : BipartitePHPGraph L R` whose pigeon-to-hole incidence is a rational
`(2 * s, 2 + p / q)`-bipartite expander (`1 ≤ p`, `1 ≤ q`) and whose holes all have degree `≥ 2`,
every `PCRSpaceProof F (graphOntoPHPCNF G)` over ANY `[Field F]` requires
`(((p * s) / q) + 6) / 8 < pcrMonomialSpace π`. -/
theorem bg_pcr_graphOntoPHP_rat_expander_monomial_space_lb {F : Type} [Field F] {L R s p q : Nat}
    (G : BipartitePHPGraph L R)
    (hdeg2 : ∀ j : Fin R, ∃ i₁ i₂ : Fin L, i₁ ≠ i₂ ∧ G.adj i₁ j = true ∧ G.adj i₂ j = true)
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hexp : IsRatBipartiteExpander (graphPigeonNbrs G) (2 * s) 2 p q)
    (π : PCRSpaceProof F (graphOntoPHPCNF G)) :
    (((p * s) / q) + 6) / 8 < pcrMonomialSpace π := by
  let S := graphOntoPHPCoordSpace G hdeg2
  let cov : ∀ (i : Fin L) (j : Fin R), j ∈ graphPigeonNbrs G i → S.Val j → Prop :=
    fun i _ _ val => val.1 = i
  have hcov_ne : ∀ (i : Fin L) (j : Fin R) (hj : j ∈ graphPigeonNbrs G i), ∃ x : S.Val j, cov i j hj x :=
    fun i j hj => ⟨⟨i, (mem_graphPigeonNbrs_iff G i j).mp hj⟩, rfl⟩
  refine bg_rat_expander_pcr_monomial_space_lb (S := S) (inc := graphPigeonNbrs G)
    hp hq hexp cov hcov_ne ?_ π
  intro c hc
  rcases List.mem_append.mp hc with h1 | honto
  · rcases List.mem_append.mp h1 with htot | hinj
    · right
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
      refine ⟨i, fun j hj ω hval => ?_⟩
      have hadj : G.adj i j = true := (mem_graphPigeonNbrs_iff G i j).mp hj
      obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp ((G.mem_edges_iff i j).mpr hadj)
      let e : Fin G.numEdges := ⟨idx, hlt⟩
      have hsrc : G.src e = i := congrArg Prod.fst heq
      have hdst : G.dst e = j := congrArg Prod.snd heq
      rw [Clause.eval_eq_true_iff]
      refine ⟨⟨e, true⟩, List.mem_map.mpr ⟨e, (G.mem_pigeonEdges_iff i e).mpr hsrc, rfl⟩, ?_⟩
      dsimp only [Lit.eval, S, graphOntoPHPCoordSpace]
      rw [hdst, hsrc, hval]
      simp
    · left
      intro ω
      have hsame : S.evalWorld ω = fun e => decide (some (ω (G.dst e)).1 = some (G.src e)) := by
        funext e; simp [S, graphOntoPHPCoordSpace]
      rw [hsame]
      exact graphHoleInj_sat_of_holeMap G (fun j => some (ω j).1) hinj
  · left
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp honto
    intro ω
    let i := (ω j).1
    have hadj : G.adj i j = true := (ω j).2
    obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp ((G.mem_edges_iff i j).mpr hadj)
    let e : Fin G.numEdges := ⟨idx, hlt⟩
    have hsrc : G.src e = i := congrArg Prod.fst heq
    have hdst : G.dst e = j := congrArg Prod.snd heq
    rw [Clause.eval_eq_true_iff]
    refine ⟨⟨e, true⟩, List.mem_map.mpr ⟨e, (G.mem_holeEdges_iff j e).mpr hdst, rfl⟩, ?_⟩
    dsimp only [Lit.eval, S, graphOntoPHPCoordSpace]
    rw [hdst, hsrc]
    simp [i]

/-- Bridge: `IsVertexExpander (bipartiteGraphMat G) r c` implies `IsRatBipartiteExpander
(graphPigeonNbrs G) r 2 (c - 2) 1` whenever `2 ≤ c`. -/
theorem vertexExpander_to_graphPigeonNbrs_ratExpander {L R r c : Nat}
    (G : BipartitePHPGraph L R) (hc : 2 ≤ c)
    (hv : PNP.ABSRWGenerator.IsVertexExpander (bipartiteGraphMat G) r c) :
    IsRatBipartiteExpander (graphPigeonNbrs G) r 2 (c - 2) 1 := by
  classical
  intro A hA
  have hnd : A.toList.Nodup := Finset.nodup_toList A
  have hlen : A.toList.length ≤ r := by simpa [Finset.length_toList] using hA
  have hve := hv A.toList hnd hlen
  have hnbr_eq : (A.biUnion (graphPigeonNbrs G)).card =
      (PNP.ABSRWGenerator.neighbors (bipartiteGraphMat G) A.toList).length := by
    have hset : A.biUnion (graphPigeonNbrs G) =
        (PNP.ABSRWGenerator.neighbors (bipartiteGraphMat G) A.toList).toFinset := by
      ext j
      simp only [Finset.mem_biUnion, mem_graphPigeonNbrs_iff, List.mem_toFinset,
        PNP.ABSRWGenerator.mem_neighbors_iff, bipartiteGraphMat, Finset.mem_toList]
    have hnd_n : (PNP.ABSRWGenerator.neighbors (bipartiteGraphMat G) A.toList).Nodup :=
      (List.nodup_finRange R).filter _
    rw [hset, List.toFinset_card_of_nodup hnd_n]
  rw [Finset.length_toList] at hve
  rw [hnbr_eq]
  have hc_eq : 2 * 1 + (c - 2) = c := by omega
  rw [hc_eq, Nat.one_mul]
  exact hve

/-- **Explicit `10`-CNF Expander `GraphPHP` & `GraphOntoPHP` Linear All-Field `PCR` Monomial-Space LB
(`bg_pcr_explicit_expander_graphPHP_linear_space_lb`):**
For every `n ≥ 320000`, the explicit choice-free `Δ ≤ 10` expander `G := explicitExpanderBipartiteGraph n`
yields unsatisfiable constant-width (`≤ 10`) formulas `graphPHPCNF G` and `graphOntoPHPCNF G`
requiring linear monomial space `(4 * (n / 320000) + 6) / 8 < pcrMonomialSpace π`
(hence `(n / 320000) / 2 < pcrMonomialSpace π`) in `PCRSpaceProof F` over **every** field `[Field F]`. -/
theorem bg_pcr_explicit_expander_graphPHP_linear_space_lb {n : Nat} (hn : 320000 ≤ n) :
    let G := explicitExpanderBipartiteGraph n
    (graphPHPCNF G).Unsatisfiable ∧
    (graphOntoPHPCNF G).Unsatisfiable ∧
    cnfWidth (graphPHPCNF G) ≤ 10 ∧
    cnfWidth (graphOntoPHPCNF G) ≤ 10 ∧
    (∀ (F : Type) [Field F] (π : PCRSpaceProof F (graphPHPCNF G)),
      (n / 320000) / 2 < pcrMonomialSpace π) ∧
    (∀ (F : Type) [Field F] (π : PCRSpaceProof F (graphOntoPHPCNF G)),
      (n / 320000) / 2 < pcrMonomialSpace π) := by
  intro G
  have huns := graphPHPCNF_unsat G (Nat.lt_succ_self n)
  have hw := graphOntoPHPCNF_width_le (explicitExpanderBipartiteGraph_maxDegree n)
  have hmax : max 10 2 = 10 := by decide
  rw [hmax] at hw
  have hv := (explicitExpanderBipartiteGraph_boundary_expander hn).1
  have hrat : IsRatBipartiteExpander (graphPigeonNbrs G) (2 * (n / 320000)) 2 4 1 := by
    intro A hA
    have hle : A.card ≤ n / 160000 := by omega
    exact vertexExpander_to_graphPigeonNbrs_ratExpander G (by omega) hv A hle
  have hdeg2 : ∀ j : Fin n, ∃ i₁ i₂ : Fin (n + 1), i₁ ≠ i₂ ∧ G.adj i₁ j = true ∧ G.adj i₂ j = true := by
    intro j
    have hsp := explicitExpanderBipartiteGraph_spine n j
    refine ⟨⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self n)⟩,
      ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, ?_, hsp.1, hsp.2⟩
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  refine ⟨huns.1, huns.2, hw.1, hw.2, ?_, ?_⟩
  · intro F _ π
    have hlb := bg_pcr_graphPHP_rat_expander_monomial_space_lb G (by omega) (by omega) hrat π
    have harith : (n / 320000) / 2 ≤ ((4 * (n / 320000)) / 1 + 6) / 8 := by omega
    exact lt_of_le_of_lt harith hlb
  · intro F _ π
    have hlb := bg_pcr_graphOntoPHP_rat_expander_monomial_space_lb G hdeg2 (by omega) (by omega) hrat π
    have harith : (n / 320000) / 2 ≤ ((4 * (n / 320000)) / 1 + 6) / 8 := by omega
    exact lt_of_le_of_lt harith hlb

/-- **Constant-Degree-Refutable `graphBijectivePHPCNF` Still Requires `Ω(√n)` `PCR_F` Monomial Space
(`bg_pcr_explicit_expander_graphBijectivePHP_sqrt_space_lb`):**
For `n ≥ 6400000`, `G := explicitExpanderBipartiteGraph n` admits linear-size constant-degree
(`≤ 10`) `NS_F`/`PC_F` refutations over every field, yet every `PCRSpaceProof F` of
`graphBijectivePHPCNF G` still requires `Ω(√n)` monomial and term space (via GKT25 width-to-space),
and every `ResSpaceProof` requires `Ω(n)` clause space and `Ω(n²)` total literal space. -/
theorem bg_pcr_explicit_expander_graphBijectivePHP_sqrt_space_lb {n : Nat} (hn : 6400000 ≤ n) :
    let G := explicitExpanderBipartiteGraph n
    cnfWidth (graphBijectivePHPCNF G) ≤ 10 ∧
    (∀ (F : Type) [Field F] (π : PCRSpaceProof F (graphBijectivePHPCNF G)),
      2 * ((n / 160000) / 2 + 1) ≤ 2 * pcrMonomialSpace π * (pcrMonomialSpace π + 1) + 10) ∧
    (∀ π : ResSpaceProof (graphBijectivePHPCNF G),
      2 * ((n / 160000) / 2 + 1) - 10 ≤ resClauseSpace π ∧
      (2 * ((n / 160000) / 2 + 1) - 10) ^ 2 / 8 ≤ resTotalSpace π) := by
  intro G
  have hcw : cnfWidth (graphBijectivePHPCNF G) ≤ 10 := by
    have hbij := graphBijectivePHPCNF_width_le (explicitExpanderBipartiteGraph_maxDegree n)
    have hmax : max 10 2 = 10 := by decide
    rw [hmax] at hbij
    dsimp only [cnfWidth]
    suffices h : ∀ (cs : List (Clause G.numEdges)) (init : Nat), init ≤ 10 →
        (∀ c ∈ cs, clauseWidth c ≤ 10) →
        cs.foldl (fun m c => max m (clauseWidth c)) init ≤ 10 from
      h (graphBijectivePHPCNF G) 0 (Nat.zero_le _) fun c hc =>
        le_trans (clauseWidth_le_length c) (hbij c hc)
    intro cs init hinit hcs
    induction cs generalizing init with
    | nil => exact hinit
    | cons c cs ih =>
        exact ih (max init (clauseWidth c)) (max_le hinit (hcs c List.mem_cons_self))
          (fun d hd => hcs d (List.mem_cons_of_mem c hd))
  have hdag := (explicitExpanderGraphPHP_dagRes_exp_lb hn).1
  refine ⟨hcw, ?_, ?_⟩
  · intro F _ π
    obtain ⟨π_dag, hdag_le⟩ :=
      pcr_monomial_space_bounds_res_width F 10 (pcrMonomialSpace π) hcw π (le_refl _)
    exact le_trans (hdag π_dag) hdag_le
  · intro π_res
    have hw_ge10 : 10 ≤ 2 * ((n / 160000) / 2 + 1) := by omega
    exact ⟨resClauseSpace_ge_width_minus_cnfWidth 10 _ hcw hdag π_res,
      res_total_space_quadratic_in_width 10 _ hcw hw_ge10 hdag π_res⟩

/-! ## Section 3: FLMNV `FPHP` `IsKFamily` Obstruction & Cross-System PHP Space–Degree Contrasts -/

private theorem mem_pigeonFuncCNF {n : Nat} (i : Fin (n + 1)) {j₁ j₂ : Fin n} (hlt : j₁.val < j₂.val) :
    pigeonFuncClause n i j₁ j₂ ∈ fphpCNF n := by
  refine List.mem_append_right _ ?_
  dsimp only [pigeonFuncCNF]
  refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
  refine List.mem_flatMap.mpr ⟨j₁, List.mem_finRange j₁, ?_⟩
  refine List.mem_map.mpr ⟨j₂, List.mem_filter.mpr ⟨List.mem_finRange j₂, decide_eq_true hlt⟩, rfl⟩

private theorem eval_pigeonFuncClause_false {n : Nat} (hn : 1 ≤ n)
    (ω : BGWorld (phpCoordSpace n hn)) (i : Fin (n + 1)) (j₁ j₂ : Fin n)
    (h1 : ω j₁ = some i) (h2 : ω j₂ = some i) :
    (pigeonFuncClause n i j₁ j₂).eval ((phpCoordSpace n hn).evalWorld ω) = false := by
  let hmap : Fin n → Option (Fin (n + 1)) := ω
  change (pigeonFuncClause n i j₁ j₂).eval (phpHoleAssign hmap) = false
  have h1' : hmap j₁ = some i := h1
  have h2' : hmap j₂ = some i := h2
  simp [pigeonFuncClause, Clause.eval, Lit.eval, phpHoleAssign_phpVar, h1', h2']

private def patchHole {n : Nat} (f : Fin n → Option (Fin (n + 1))) (j₀ : Fin n)
    (v : Option (Fin (n + 1))) : Fin n → Option (Fin (n + 1)) :=
  fun j => if j = j₀ then v else f j

private theorem patchHole_self {n : Nat} (f : Fin n → Option (Fin (n + 1))) (j₀ : Fin n)
    (v : Option (Fin (n + 1))) : patchHole f j₀ v j₀ = v := by
  simp [patchHole]

private theorem patchHole_ne {n : Nat} (f : Fin n → Option (Fin (n + 1))) {j j₀ : Fin n}
    (hne : j ≠ j₀) (v : Option (Fin (n + 1))) : patchHole f j₀ v j = f j := by
  simp [patchHole, hne]

/-- **FLMNV (ICALP 2013) Hole-Coordinate `IsKFamily` Obstruction for `fphpCNF n`
(`bg_hole_kfamily_fphp_obstruction`):**
For every `n ≥ 2` and every `k ≥ 4`, functional `fphpCNF n` admits **NO** Bonacina–Galesi
`k`-matching family `IsKFamily (phpCoordSpace n hn) (fphpCNF n) k`: functionality clauses
`¬x_{i, j₁} ∨ ¬x_{i, j₂}` on the same pair of holes `{j₁, j₂}` for two distinct pigeons `i = 0, 1`
cannot be satisfied by pairwise hole-disjoint `BGBlock`s. -/
theorem bg_hole_kfamily_fphp_obstruction {n k : Nat} (hn2 : 2 ≤ n) (hk4 : 4 ≤ k) :
    ¬ Nonempty (IsKFamily (phpCoordSpace n (by omega)) (fphpCNF n) k) := by
  classical
  rintro ⟨ℋ⟩
  have hn1 : 1 ≤ n := by omega
  let S := phpCoordSpace n hn1
  let j₁ : Fin n := ⟨0, by omega⟩
  let j₂ : Fin n := ⟨1, by omega⟩
  let p₀ : Fin (n + 1) := ⟨0, by omega⟩
  let p₁ : Fin (n + 1) := ⟨1, by omega⟩
  have hj12 : j₁.val < j₂.val := by dsimp only [j₁, j₂]; omega
  have hj1_ne_j2 : j₁ ≠ j₂ := fun h => by have := congrArg Fin.val h; simp [j₁, j₂] at this
  have hc₀_mem : pigeonFuncClause n p₀ j₁ j₂ ∈ fphpCNF n := mem_pigeonFuncCNF p₀ hj12
  have hc₁_mem : pigeonFuncClause n p₁ j₁ j₂ ∈ fphpCNF n := mem_pigeonFuncCNF p₁ hj12
  have hc₀_not_all : ¬ ∀ ω : BGWorld S, (pigeonFuncClause n p₀ j₁ j₂).eval (S.evalWorld ω) = true := by
    intro hall
    have hf := eval_pigeonFuncClause_false hn1 (fun _ => some p₀) p₀ j₁ j₂ rfl rfl
    have ht := hall (fun _ => some p₀)
    rw [hf] at ht; cases ht
  rcases ℋ.extend_clause ℋ.empty_adm (by simp; omega) _ hc₀_mem with hall | ⟨B₁, _, hadm₁, hB₁⟩
  · exact hc₀_not_all hall
  have hj₁_in : j₁ ∈ B₁.coords := by
    by_contra hj1_nin
    have hc1_ne1 : B₁.c₁ ≠ j₁ := fun h => hj1_nin (h ▸ (B₁.mem_coords_iff _).mpr (Or.inl rfl))
    have hc2_ne1 : B₁.c₂ ≠ j₁ := fun h => hj1_nin (h ▸ (B₁.mem_coords_iff _).mpr (Or.inr rfl))
    by_cases hj2_in : j₂ ∈ B₁.coords
    · obtain ⟨ω₀, hsat₀, hfix₀⟩ := B₁.exists_sat_fixing hj2_in (some p₀)
      let ω := patchHole ω₀ j₁ (some p₀)
      have hsat : B₁.sat ω := B₁.sat_of_agree
        (patchHole_ne ω₀ hc1_ne1 _).symm (patchHole_ne ω₀ hc2_ne1 _).symm hsat₀
      have hω1 : ω j₁ = some p₀ := patchHole_self ω₀ j₁ (some p₀)
      have hω2 : ω j₂ = some p₀ := (patchHole_ne ω₀ hj1_ne_j2.symm _).trans hfix₀
      have hf := eval_pigeonFuncClause_false hn1 ω p₀ j₁ j₂ hω1 hω2
      have ht := hB₁ ω hsat
      rw [hf] at ht; cases ht
    · have hc1_ne2 : B₁.c₁ ≠ j₂ := fun h => hj2_in (h ▸ (B₁.mem_coords_iff _).mpr (Or.inl rfl))
      have hc2_ne2 : B₁.c₂ ≠ j₂ := fun h => hj2_in (h ▸ (B₁.mem_coords_iff _).mpr (Or.inr rfl))
      obtain ⟨x, _⟩ := B₁.hP₁
      obtain ⟨ω₀, hsat₀, _⟩ := B₁.exists_sat_fixing ((B₁.mem_coords_iff _).mpr (Or.inl rfl)) x
      let ω := patchHole (patchHole ω₀ j₂ (some p₀)) j₁ (some p₀)
      have hsat : B₁.sat ω := B₁.sat_of_agree
        ((patchHole_ne _ hc1_ne2 _).symm.trans (patchHole_ne _ hc1_ne1 _).symm)
        ((patchHole_ne _ hc2_ne2 _).symm.trans (patchHole_ne _ hc2_ne1 _).symm)
        hsat₀
      have hω1 : ω j₁ = some p₀ := patchHole_self _ j₁ (some p₀)
      have hω2 : ω j₂ = some p₀ := (patchHole_ne _ hj1_ne_j2.symm _).trans (patchHole_self _ j₂ _)
      have hf := eval_pigeonFuncClause_false hn1 ω p₀ j₁ j₂ hω1 hω2
      have ht := hB₁ ω hsat
      rw [hf] at ht; cases ht
  have hj₂_in : j₂ ∈ B₁.coords := by
    by_contra hj2_nin
    have hc1_ne2 : B₁.c₁ ≠ j₂ := fun h => hj2_nin (h ▸ (B₁.mem_coords_iff _).mpr (Or.inl rfl))
    have hc2_ne2 : B₁.c₂ ≠ j₂ := fun h => hj2_nin (h ▸ (B₁.mem_coords_iff _).mpr (Or.inr rfl))
    obtain ⟨ω₀, hsat₀, hfix₀⟩ := B₁.exists_sat_fixing hj₁_in (some p₀)
    let ω := patchHole ω₀ j₂ (some p₀)
    have hsat : B₁.sat ω := B₁.sat_of_agree
      (patchHole_ne ω₀ hc1_ne2 _).symm (patchHole_ne ω₀ hc2_ne2 _).symm hsat₀
    have hω1 : ω j₁ = some p₀ := (patchHole_ne ω₀ hj1_ne_j2 _).trans hfix₀
    have hω2 : ω j₂ = some p₀ := patchHole_self ω₀ j₂ (some p₀)
    have hf := eval_pigeonFuncClause_false hn1 ω p₀ j₁ j₂ hω1 hω2
    have ht := hB₁ ω hsat
    rw [hf] at ht; cases ht
  have hadm₁' : ℋ.adm B₁.coords := by simpa using hadm₁
  have hcard₁ : B₁.coords.card + 2 ≤ k := by rw [B₁.card_coords]; omega
  have hc₁_not_all : ¬ ∀ ω : BGWorld S, (pigeonFuncClause n p₁ j₁ j₂).eval (S.evalWorld ω) = true := by
    intro hall
    have hf := eval_pigeonFuncClause_false hn1 (fun _ => some p₁) p₁ j₁ j₂ rfl rfl
    have ht := hall (fun _ => some p₁)
    rw [hf] at ht; cases ht
  rcases ℋ.extend_clause hadm₁' hcard₁ _ hc₁_mem with hall | ⟨B₂, hdisj₂, _, hB₂⟩
  · exact hc₁_not_all hall
  have hj1_nin2 : j₁ ∉ B₂.coords := Finset.disjoint_right.mp hdisj₂ hj₁_in
  have hj2_nin2 : j₂ ∉ B₂.coords := Finset.disjoint_right.mp hdisj₂ hj₂_in
  have h2c1_ne1 : B₂.c₁ ≠ j₁ := fun h => hj1_nin2 (h ▸ (B₂.mem_coords_iff _).mpr (Or.inl rfl))
  have h2c1_ne2 : B₂.c₁ ≠ j₂ := fun h => hj2_nin2 (h ▸ (B₂.mem_coords_iff _).mpr (Or.inl rfl))
  have h2c2_ne1 : B₂.c₂ ≠ j₁ := fun h => hj1_nin2 (h ▸ (B₂.mem_coords_iff _).mpr (Or.inr rfl))
  have h2c2_ne2 : B₂.c₂ ≠ j₂ := fun h => hj2_nin2 (h ▸ (B₂.mem_coords_iff _).mpr (Or.inr rfl))
  obtain ⟨x₂, _⟩ := B₂.hP₁
  obtain ⟨ω₂, hsat₂, _⟩ := B₂.exists_sat_fixing ((B₂.mem_coords_iff _).mpr (Or.inl rfl)) x₂
  let ω' := patchHole (patchHole ω₂ j₂ (some p₁)) j₁ (some p₁)
  have hsat' : B₂.sat ω' := B₂.sat_of_agree
    ((patchHole_ne _ h2c1_ne2 _).symm.trans (patchHole_ne _ h2c1_ne1 _).symm)
    ((patchHole_ne _ h2c2_ne2 _).symm.trans (patchHole_ne _ h2c2_ne1 _).symm)
    hsat₂
  have hω'1 : ω' j₁ = some p₁ := patchHole_self _ j₁ (some p₁)
  have hω'2 : ω' j₂ = some p₁ := (patchHole_ne _ hj1_ne_j2.symm _).trans (patchHole_self _ j₂ _)
  have hf' := eval_pigeonFuncClause_false hn1 ω' p₁ j₁ j₂ hω'1 hω'2
  have ht' := hB₂ ω' hsat'
  rw [hf'] at ht'; cases ht'

/-- **Cross-System Pigeonhole Space–Degree Synthesis (`php_space_degree_cp_contrast`):**
Unifies all Pigeonhole Principle space and degree results across every `[Field F]`:
1. Dense `PHP_n` & `OntoPHP_n`: linear `(n + 2) / 4 < pcrMonomialSpace π` over every `[Field F]`,
   contrasting sharply with `O(1)` (`≤ 4`) Cutting Planes line space (`O(n^3)` steps, `O(n)` coeffs);
2. Dense `OntoFPHP_n`: degree-`1` `NS_F` on `ontoFPHPAxioms` and `O(n^4)` `PCR_F` on `bijectivePHPCNF n`,
   contrasting with `> n / 2` `PCR_F` degree on `fphpCNFAxioms` and the proved FLMNV `IsKFamily`
   obstruction (`k ≥ 4`) on `fphpCNF n`;
3. Explicit `10`-CNF expander `GraphPHP` & `GraphOntoPHP` (`n ≥ 320000`): linear `(n / 320000) / 2`
   all-field `PCR_F` monomial space, paired with constant-degree `NS_F`/`PC_F` vs. `Ω(√n)` `PCR_F`
   monomial space on `graphBijectivePHPCNF` (`n ≥ 6400000`). -/
theorem php_space_degree_cp_contrast :
    (∀ n : Nat,
      (∃ π_cp : CPSpaceProof (phpCNF n),
        cpLineSpace π_cp ≤ 4 ∧
        π_cp.steps.length ≤ 12 * (n + 1) ^ 3 + 20 ∧
        cpTraceMaxCoeff [] π_cp.steps ≤ n + 1) ∧
      (∀ (F : Type) [Field F] (π : PCRSpaceProof F (phpCNF n)),
        (n + 2) / 4 < pcrMonomialSpace π) ∧
      (∀ (F : Type) [Field F] (π : PCRSpaceProof F (ontoPHPCNF n)),
        (n + 2) / 4 < pcrMonomialSpace π) ∧
      (∀ (F : Type) [Field F],
        (∃ π_ns : NSProof F (ontoFPHPAxioms F (n + 1) n), π_ns.degree ≤ 1) ∧
        (∃ π_pcr : PNP.AlgebraicProofCore.PCRProof F (bijectivePHPCNF n),
          π_pcr.size ≤ 32 * (n + 2) ^ 4)) ∧
      (1 ≤ n → ∀ (F : Type) [Field F] (π : PCRProof F (fphpCNFAxioms F (n + 1) n)),
        n / 2 < π.degree) ∧
      (∀ _hn2 : 2 ≤ n, ∀ k ≥ 4, ¬ Nonempty (IsKFamily (phpCoordSpace n (by omega)) (fphpCNF n) k))) ∧
    (∀ n : Nat, 320000 ≤ n →
      let G := explicitExpanderBipartiteGraph n
      cnfWidth (graphPHPCNF G) ≤ 10 ∧
      cnfWidth (graphOntoPHPCNF G) ≤ 10 ∧
      (∀ (F : Type) [Field F] (π : PCRSpaceProof F (graphPHPCNF G)),
        (n / 320000) / 2 < pcrMonomialSpace π) ∧
      (∀ (F : Type) [Field F] (π : PCRSpaceProof F (graphOntoPHPCNF G)),
        (n / 320000) / 2 < pcrMonomialSpace π)) ∧
    (∀ n : Nat, 6400000 ≤ n →
      let G := explicitExpanderBipartiteGraph n
      (∀ (F : Type) [Field F] (π : PCRSpaceProof F (graphBijectivePHPCNF G)),
        2 * ((n / 160000) / 2 + 1) ≤ 2 * pcrMonomialSpace π * (pcrMonomialSpace π + 1) + 10) ∧
      (∀ π : ResSpaceProof (graphBijectivePHPCNF G),
        2 * ((n / 160000) / 2 + 1) - 10 ≤ resClauseSpace π ∧
        (2 * ((n / 160000) / 2 + 1) - 10) ^ 2 / 8 ≤ resTotalSpace π)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    let hcp := cp_php_poly_length_log_space n
    refine ⟨⟨hcp.1, hcp.2.2.2.1, hcp.2.1, hcp.2.2.2.2⟩,
      fun F _ π => bg_pcr_php_monomial_space_lb n π,
      fun F _ π => bg_pcr_ontoPHP_monomial_space_lb n π,
      fun F _ => ?_,
      fun hn1 F _ π => pcr_fphpCNF_degree_lower_bound F hn1 π,
      fun hn2 k hk => bg_hole_kfamily_fphp_obstruction hn2 hk⟩
    let hns := ontoFPHPAxioms_ns_linear F n
    obtain ⟨π_pcr, hsz⟩ := pcr_refutes_bijectivePHPCNF_poly F n
    exact ⟨⟨hns.1, hns.2.1⟩, ⟨π_pcr, hsz⟩⟩
  · intro n hn
    have h := bg_pcr_explicit_expander_graphPHP_linear_space_lb hn
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · intro n hn
    have h := bg_pcr_explicit_expander_graphBijectivePHP_sqrt_space_lb hn
    exact ⟨h.2.1, h.2.2⟩

end PNP.BonacinaGalesiPHPAndGraphSpaceLB
