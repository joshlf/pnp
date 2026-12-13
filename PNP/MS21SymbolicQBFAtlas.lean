/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MS21SymbolicQBFProofCore
import PNP.MS21EqualitySeparationTheorem
import PNP.MS21RectangleAndExpanderIPLB
import PNP.QBFSemanticHardFamilies
import PNP.QBFLatticeCompleteSeparations

/-!
# Mengel–Slivovsky (*SAT 2021*) Symbolic QBF Proof Complexity Synthesis Atlas

Unified synthesis atlas for Mengel & Slivovsky, *"Proof Complexity of Symbolic QBF Reasoning"*
(*SAT 2021*, LNCS vol. 12831, pp. 402–419, DOI `10.1007/978-3-030-80223-3_28`,
`https://arxiv.org/abs/2104.02563`), integrating the four companion modules with the repository's
classical QBF proof complexity lattice:

1. **Symbolic Calculi & Strategy Extraction (`PNP.MS21SymbolicQBFProofCore`):**
   - Soundness of `OBDD(|=, ∀)` (`qobdd_sound`), `OBDD(|=, ∃)` (`qobddProj_sound`), and
     `OBDD(|=, ∧)` (`qobddConj_sound`).
   - Ordered cut rectangle decomposition (`obdd_cut_rectangle_decomp`), polynomial simulation of
     `QU-Res` by `OBDD(|=, ∃)` (`obddProj_p_simulates_quRes`), and canonical decision-list /
     Herbrand–Skolem universal strategy extraction (`qobdd_extracts_winning_strategy`,
     `obddDecisionList_to_rectDecisionList`).
2. **Separations vs. `QU-Res`, `∀Exp+Res`, & `IR-calc` (`PNP.MS21EqualitySeparationTheorem`):**
   - Explicit polynomial-size `OBDD(|=, ∃)` refutations on `equalityQBF n` and `eqPrimeQBF n`
     (`obddProj_equalityQBF_poly_refutation`, `obddProj_eqPrimeQBF_poly_refutation`).
   - Strict p-simulation separation of `OBDD(|=, ∃)` over `QU-Res` (`ms21_theorem3_quRes_strictly_weaker_obddProj`),
     non-simulation by `IR-calc` and `∀Exp+Res` (`ms21_theorem5_irCalc_not_simulates_obddProj`), and
     exact parity strategy rigidity on `quParityQBF n`.
3. **Rectangle Lower Bounds, Expander Matchings, & `Theorem 9` (`PNP.MS21RectangleAndExpanderIPLB`):**
   - Balanced monochromatic rectangle extraction `[MS21-E1]` (`rectDecisionList_large_monochromatic_rect`)
     with quadratic length factor `s ^ 2`, and formal `NC-26` counterexample
     `ms21_e1_printed_thm7_refutation` on `(Fin 3072 → Fin 256) × (Fin 3072 → Fin 256)`.
   - Lindsey's discrepancy lemma (`lindsey_lemma`) and exponential lower bound for rectangle decision
     lists computing shifted inner product (`ip_rectDecisionList_length_lb`).
   - Greedy bipartite induced matching extraction `[MS21-E2]` (`greedyInducedMatching_of_cutEdges`,
     `expanderCutInducedMatching`) alongside refutation witnesses `NC-27`, `NC-28`, and `NC-29`.
   - Exponential `2^{Ω(n)}` size lower bound for `OBDD(|=, ∀)` refutations of `ipExpanderQBF n`
     (`ms21_theorem9_qobdd_exp_lower_bound`, `ms21_theorem9_qobdd_superpoly`).
4. **Classical QBF Proof Lattice Anchors (`PNP.QBFSemanticHardFamilies`, `PNP.QBFLatticeCompleteSeparations`):**
   - Joint comparison showing `equalityQBF n` separates polynomial `OBDD(|=, ∃)` from exponential
     `Q-Res`, `QU-Res`, `∀Exp+Res`, `Tree-∀Exp+Res`, `IR-calc`, and bounded-width `LD-Q-Res`.
-/

namespace PNP.MS21SymbolicQBFAtlas

open PNP.FiniteSearch
open PNP.OBDDProofSystemCore
open PNP.QBFProofComplexityCore
open PNP.QBFFregeStrategyCore
open PNP.IRMCalcCore
open PNP.LongDistanceQResCore
open PNP.BPSNOFDiscrepancyAndGIPBounds
open PNP.GraphOrderingPrincipleCore
open PNP.OBDDReorderExpanderTseitinLB
open PNP.QBFSemanticHardFamilies
open PNP.QBFLatticeCompleteSeparations
open PNP.MS21SymbolicQBFProofCore
open PNP.MS21EqualitySeparationTheorem
open PNP.MS21RectangleAndExpanderIPLB

/-! ## Section 1: Soundness, Rectangle Decomposition & Strategy Extraction -/

/-- Combined soundness and canonical winning-strategy extraction theorem for `OBDD(|=, ∀)`,
`OBDD(|=, ∃)`, and `OBDD(|=, ∧)` (**Proposition 1** & **Theorem 6** of Mengel–Slivovsky *SAT 2021*). -/
theorem ms21_symbolic_calculi_sound :
    (∀ (Φ : PCNF) (m : Nat) (hm : pcnfVarBound Φ ≤ m) (π : Equiv.Perm (Fin m)),
      (QOBDDProof Φ m hm π → evalPCNF Φ = false) ∧
      (QOBDDProjProof Φ m hm π → evalPCNF Φ = false) ∧
      (QOBDDConjProof Φ m hm π → evalPCNF Φ = false)) ∧
    (∀ (Φ : PCNF) (m : Nat) (hm : pcnfVarBound Φ ≤ m) (π : Equiv.Perm (Fin m))
      (P : QOBDDProof Φ m hm π),
      (extractQOBDDUnivStrategy P).falsifies ∧
        ∀ u : Nat,
          (extractQOBDDDecisionList P u).length ≤ P.lineCount + 1 ∧
          ∀ r ∈ (extractQOBDDDecisionList P u).rules,
            WellOrderedOBDD π r.test = true ∧ obddWidth π r.test ≤ P.maxWidth) := by
  refine ⟨fun Φ m hm π => ⟨qobdd_sound, qobddProj_sound, qobddConj_sound⟩, ?_⟩
  intro Φ m hm π P
  exact qobdd_extracts_winning_strategy P

/-- Combined OBDD cut rectangle decomposition (**Theorem 1**) and compilation of bounded-width
`OBDDDecisionList`s into `RectDecisionList`s (**Lemma 7**). -/
theorem ms21_obdd_cut_and_rect_list_extraction :
    (∀ (m : Nat) (π : Equiv.Perm (Fin m)) (D : OBDD m),
      WellOrderedOBDD π D = true →
      ∀ (k : Nat), k ≤ m → ∀ a₁ a₂ : Assignment m,
        evalOBDD D (splitAssign π k a₁ a₂) = true ↔
          ∃ r ∈ obddCutNodes π D k,
            walkToCut π D k a₁ = r ∧
            (evalOBDDNodes a₂ D.nodes []).getD r false = true) ∧
    (∀ (α β : Type) (m : Nat) (π : Equiv.Perm (Fin m)) (w : Nat)
      (dl : OBDDDecisionList m),
      (∀ r ∈ dl.rules, WellOrderedOBDD π r.test = true ∧ obddWidth π r.test ≤ w) →
      ∀ (k : Nat), k ≤ m →
      ∀ (toLeft : α → Assignment m) (toRight : β → Assignment m),
        ∃ rdl : RectDecisionList α β,
          rdl.length ≤ w * (dl.length - 1) + 1 ∧
          ∀ a b, rdl.eval a b = dl.eval (splitAssign π k (toLeft a) (toRight b))) := by
  refine ⟨fun m π D hord k hk a₁ a₂ => obdd_cut_rectangle_decomp hord hk a₁ a₂, ?_⟩
  intro α β m π w dl hw k hk toLeft toRight
  obtain ⟨rdl, hlen, hev⟩ := obddDecisionList_to_rectDecisionList dl hw hk toLeft toRight
  exact ⟨rdl, hlen, hev⟩

/-! ## Section 2: Separations Against Classical QBF Calculi & Complete Lattice Integration -/

/-- Direct witness separation on `equalityQBF n`: `OBDD(|=, ∃)` refutes `equalityQBF n` with
width `≤ 4` and total size `≤ 108 * (n + 1)^2 + 1`, whereas `Q-Res`, `QU-Res`, `∀Exp+Res`,
`Tree-∀Exp+Res`, and `IR-calc` all require size `≥ 2^n`, and `LD-Q-Res` satisfies
`2^n ≤ π.size * 2^(ldMaxStarWidth ...)`, jointly anchored in `qbf_resolution_expansion_complete_lattice_atlas`. -/
theorem ms21_obddProj_equality_and_lattice_comparison :
    (∀ n : Nat,
      ∃ (hm : pcnfVarBound (equalityQBF n) ≤ 3 * n),
        ∃ P : QOBDDProjProof (equalityQBF n) (3 * n) hm (eqInterleaveOrder n),
          P.maxWidth ≤ 4 ∧ P.lineCount ≤ 9 * n + 5 ∧ P.totalSize ≤ 108 * (n + 1) ^ 2 + 1) ∧
    (∀ n : Nat,
      (∀ π : QResProof (equalityQBF n), 2 ^ n ≤ π.size) ∧
      (∀ π : QUResProof (equalityQBF n), 2 ^ n ≤ π.size) ∧
      (∀ π : ForallExpResProof (equalityQBF n), 2 ^ n ≤ π.size) ∧
      (∀ π : TreeForallExpResProof (equalityQBF n), 2 ^ n ≤ π.size) ∧
      (∀ π : IRCalcProof (equalityQBF n), 2 ^ n ≤ π.size) ∧
      (∀ π : LDQResProof (equalityQBF n),
        2 ^ n ≤ π.size * 2 ^ QBFCapacityQResLowerBounds.ldMaxStarWidth
          (QBFStrategyAndSeparations.eqSplit n).varsU π.steps)) ∧
    (∀ (Φ : PCNF) (π : QResProof Φ),
      evalPCNF Φ = false ∧ (extractQResStrategy π).falsifies) := by
  refine ⟨obddProj_equalityQBF_poly_refutation, ?_,
    qbf_resolution_expansion_complete_lattice_atlas.1.1⟩
  intro n
  obtain ⟨h1, h2, h3, h4, h5⟩ := equalityQBF_exp_lb_qRes_quRes_expRes n
  exact ⟨h1, h2, h3, h4, irCalc_equalityQBF_exp_lower_bound n, h5⟩

/-- Strict hierarchy results (**Theorem 3** & **Theorem 5** of Mengel–Slivovsky *SAT 2021*)
together with exact universal parity strategy characterization on `quParityQBF n`
(**Lemma 5** / **Proposition 4**). -/
theorem ms21_symbolic_vs_qures_and_ircalc :
    (∀ (Φ : PCNF) (m : Nat) (hm : pcnfVarBound Φ ≤ m) (π : Equiv.Perm (Fin m))
      (P : QUResProof Φ),
      ∃ Q : QOBDDProjProof Φ m hm π,
        Q.totalSize ≤ 6 * (m + 1) ^ 2 * P.size + 1 ∧ Q.lineCount ≤ (m + 2) * P.size + 1) ∧
    (∀ n : Nat,
      ∃ (hm : pcnfVarBound (eqPrimeQBF n) ≤ 4 * n),
        ∃ P : QOBDDProjProof (eqPrimeQBF n) (4 * n) hm (eqPrimeInterleaveOrder n),
          P.maxWidth ≤ 4 ∧ P.lineCount ≤ 12 * n + 6 ∧ P.totalSize ≤ 300 * (n + 1) ^ 2 + 1) ∧
    (∀ A k : Nat, ∀ P : (n : Nat) → QUResProof (eqPrimeQBF n), ¬∀ n, (P n).size ≤ A * (n + 2) ^ k) ∧
    (∀ A k : Nat, ∀ π : (n : Nat) → IRCalcProof (eqPrimeQBF n), ¬∀ n, (π n).size ≤ A * (n + 2) ^ k) ∧
    (∀ A k : Nat, ∀ π : (n : Nat) → ForallExpResProof (eqPrimeQBF n),
      ¬∀ n, (π n).size ≤ A * (n + 2) ^ k) ∧
    (∀ n : Nat, evalPCNF (quParityQBF n) = false) ∧
    (∀ (n : Nat), 1 ≤ n → ∀ (S : UnivStrategy (quParityQBF n)),
      S.falsifies → ∀ e : QAssign,
        S.resp n e = AC0ParityLowerBound.parityWord (List.map e (List.range n)) ∧
        S.resp (n + 1) e = AC0ParityLowerBound.parityWord (List.map e (List.range n))) := by
  refine ⟨ms21_theorem3_quRes_strictly_weaker_obddProj.1,
    ms21_theorem3_quRes_strictly_weaker_obddProj.2.2.2.1,
    ms21_theorem3_quRes_strictly_weaker_obddProj.2.2.2.2,
    ms21_theorem5_irCalc_not_simulates_obddProj.2.2.1,
    ms21_theorem5_irCalc_not_simulates_obddProj.2.2.2,
    quParityQBF_false,
    fun n hn S hS e => quParityQBF_unique_winning_strategy hn S hS e⟩

/-! ## Section 3: Rectangles `[MS21-E1]`, Lindsey's Lemma, Expander Cuts `[MS21-E2]`, & Theorem 9 -/

/-- Repaired quadratic monochromatic rectangle extraction `[MS21-E1]` (`s ^ 2`) paired with the
concrete `NC-26` falsification on `(Fin 3072 → Fin 256) × (Fin 3072 → Fin 256)` refuting linear-in-`s`
density claims. -/
theorem ms21_rect_extraction_and_nc26_audit :
    (∀ (α β : Type) [DecidableEq α] [DecidableEq β]
      (rdl : RectDecisionList α β) (X : Finset α) (Y : Finset β),
      ∃ (A : Finset α) (B : Finset β) (c : Bool),
        A ⊆ X ∧ B ⊆ Y ∧ (∀ a ∈ A, ∀ b ∈ B, rdl.eval a b = c) ∧
        X.card * Y.card ≤ rdl.length ^ 2 * (A.card * B.card)) ∧
    (have X : Finset (Fin 3072 → Fin 256) := Finset.univ
     have rdl := disjZeroRDL 3072 256
     rdl.length = 3073 ∧
     (∀ a b : Fin 3072 → Fin 256, rdl.eval a b = disjZeroFn a b) ∧
     (∀ (A B : Finset (Fin 3072 → Fin 256)) (c : Bool),
       (∀ a ∈ A, ∀ b ∈ B, rdl.eval a b = c) →
       59604 * (A.card * B.card) < X.card * X.card ∧
       ¬ (X.card * X.card ≤ rdl.length * (A.card * B.card)) ∧
       ¬ (100 * (X.card * X.card) ≤ 3343424 * (A.card * B.card))) ∧
     (∃ (A B : Finset (Fin 3072 → Fin 256)) (c : Bool),
       (∀ a ∈ A, ∀ b ∈ B, rdl.eval a b = c) ∧
       X.card * X.card ≤ rdl.length ^ 2 * (A.card * B.card))) :=
  ⟨fun _ _ _ _ rdl X Y => rectDecisionList_large_monochromatic_rect rdl X Y,
    ms21_e1_printed_thm7_refutation⟩

/-- Lindsey's Hadamard discrepancy bound (**Lemma 8**) and exponential length lower bound for any
`RectDecisionList` computing `ipBool a b ^^ h₁ a ^^ h₂ b` (**Proposition 6**). -/
theorem ms21_lindsey_and_ip_lower_bounds :
    (∀ (m : Nat) (A B : Finset (Fin m → Bool)),
      (∑ a ∈ A, ∑ b ∈ B, sgn (ipBool a b)) ^ 2 ≤ (2 ^ m : Int) * A.card * B.card) ∧
    (∀ (m : Nat) (h₁ h₂ : (Fin m → Bool) → Bool)
      (rdl : RectDecisionList (Fin m → Bool) (Fin m → Bool)),
      (∀ a b : Fin m → Bool, rdl.eval a b = (ipBool a b ^^ h₁ a ^^ h₂ b)) →
      2 ^ m ≤ rdl.length ^ 2) :=
  ⟨lindsey_lemma, ip_rectDecisionList_length_lb⟩

/-- Repaired greedy bipartite induced matching extraction `[MS21-E2]` (`E.card ≤ 2 * Δ^2 * M.length`)
on general bounded-degree graphs and `explicitMixExpanderGraph n`, together with the three formal
counterexample witnesses `NC-27`, `NC-28`, and `NC-29`. -/
theorem ms21_expander_matching_and_nc27_nc29 :
    (∀ (n Δ : Nat) (G : SimpleGraphSpec n), HasMaxDeg G Δ →
      ∀ (X₁ X₂ : Finset (Fin n)) (E : Finset (Fin n × Fin n)),
      (∀ p ∈ E, p.1 ∈ X₁ ∧ p.2 ∈ X₂ ∧ G.adj p.1 p.2 = true) →
      ∃ M : List (Fin n × Fin n),
        BipartiteInducedMatching G X₁ X₂ M ∧ (∀ p ∈ M, p ∈ E) ∧ E.card ≤ 2 * Δ ^ 2 * M.length) ∧
    (∀ (n : Nat), 144 ≤ n → ∀ (X₁ : Finset (Fin n)), X₁.card = n / 2 →
      let X₂ := (Finset.univ : Finset (Fin n)) \ X₁
      ∃ M : List (Fin n × Fin n),
        BipartiteInducedMatching (explicitMixExpanderGraph n) X₁ X₂ M ∧
        n / 4 + 1 ≤ 2 * 286 ^ 2 * M.length) ∧
    (1 - (2 : Rat) * 1000 * (1 / 2) ^ 2 * (1 / 4) / (2 * (3 ^ 2 + 1)) < 0 ∧
      (0 : Rat) < 1000 * (1 / 2) * (1 / 4) / (2 * 3 ^ 2) ∧
      ∀ Δ d b : Rat, 0 < d → 0 < b →
        ∃ N : Nat, ∀ n : Nat, N ≤ n → 1 - (2 : Rat) * n * d ^ 2 * b / (2 * (Δ ^ 2 + 1)) < 0) ∧
    ((∀ U : List (Fin 16), U.Nodup → 1 ≤ U.length → U.length ≤ 8 →
      3 * U.length ≤ 4 * (extNbrs nc28Graph U).length) ∧
      let X₁ : List (Fin 16) := [0, 1, 2, 3]
      let X₂ : List (Fin 16) := (List.finRange 16).filter (fun v => decide (4 ≤ v.val))
      let X'₁ : List (Fin 16) := X₁.filter (fun u => X₂.any (fun v => nc28Graph.adj u v))
      X₁.length = 4 ∧ X'₁.length = 2 ∧ 4 * 4 * X'₁.length < 3 * 3 * X₁.length) ∧
    (let X₁ : Finset (Fin 4) := {0, 2}
     let X₂ : Finset (Fin 4) := {1, 3}
     (c4Graph.adj 0 1 = true ∧ c4Graph.adj 2 3 = true ∧
       0 ∈ X₁ ∧ 2 ∈ X₁ ∧ 1 ∈ X₂ ∧ 3 ∈ X₂) ∧
     (∀ M : List (Fin 4 × Fin 4), BipartiteInducedMatching c4Graph X₁ X₂ M → M.length ≤ 1)) :=
  ⟨fun _ _ G hdeg X₁ X₂ E hE => greedyInducedMatching_of_cutEdges G hdeg X₁ X₂ E hE,
    expanderCutInducedMatching,
    ms21_e2_nc27_asymptotic_and_witness,
    ms21_e2_nc28_non_hereditary_expansion,
    ms21_e2_nc29_c4_matching_not_induced⟩

/-- Exponential (`2^{n / (8 * 286^2)}`) and superpolynomial size lower bound for `OBDD(|=, ∀)`
refutations of `ipExpanderQBF n` (**Theorem 9**, Mengel–Slivovsky *SAT 2021*). -/
theorem ms21_theorem9_qobdd_lower_bound_synthesis :
    (∀ (n : Nat), 144 ≤ n → ∀ (m : Nat) (hm : pcnfVarBound (ipExpanderQBF n) ≤ m)
      (π : Equiv.Perm (Fin m)) (P : QOBDDProof (ipExpanderQBF n) m hm π),
      2 ^ (n / (8 * 286 ^ 2)) ≤ (P.totalSize ^ 2 + 1) ^ 2) ∧
    (∀ A k : Nat, ¬∀ n : Nat, 144 ≤ n →
      ∃ m : Nat, ∃ (hm : pcnfVarBound (ipExpanderQBF n) ≤ m),
        ∃ π : Equiv.Perm (Fin m), ∃ P : QOBDDProof (ipExpanderQBF n) m hm π,
          P.totalSize ≤ A * (n + 2) ^ k) :=
  ⟨ms21_theorem9_qobdd_exp_lower_bound, fun A k h => ms21_theorem9_qobdd_superpoly A k h⟩

/-! ## Section 4: Concrete Grounded Sanity Checks -/

/-- Grounded unsatisfiability check on `quParityQBF 1` and `eqPrimeQBF 1`. -/
theorem ms21_small_families_false_check :
    evalPCNF (quParityQBF 1) = false ∧ evalPCNF (eqPrimeQBF 1) = false :=
  ⟨quParityQBF_false 1, eqPrimeQBF_false 1⟩

/-- Concrete `decide` smoke check on small `c4Graph`, `disjZeroFn`, and `ipBool` instances. -/
theorem ms21_concrete_decide_smoke_checks :
    (c4Graph.adj 0 1 = true ∧ c4Graph.adj 2 3 = true ∧
      c4Graph.adj 0 3 = true ∧ c4Graph.adj 2 1 = true) ∧
    (disjZeroFn (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1)
      (fun i : Fin 2 => if i = 0 then (2 : Fin 4) else 3) = false ∧
     disjZeroFn (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1)
      (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 3) = true) ∧
    (ipBool (fun _ : Fin 2 => true) (fun _ : Fin 2 => true) = false ∧
     ipBool (fun i : Fin 2 => decide (i = 0)) (fun _ : Fin 2 => true) = true) := by
  decide

/-! ## Section 5: Grand Synthesis Package & Atlas Theorem -/

/-- Complete formalized verification package covering Mengel–Slivovsky (*SAT 2021*, §4.1–§4.5)
alongside the classical QBF proof complexity lattice. -/
structure MS21SymbolicQBFPackage : Prop where
  -- Soundness of `OBDD(|=, ∀)` for all well-formed PCNF formulas.
  qobdd_sound_all :
    ∀ (Φ : PCNF) (m : Nat) (hm : pcnfVarBound Φ ≤ m) (π : Equiv.Perm (Fin m)),
      QOBDDProof Φ m hm π → evalPCNF Φ = false
  -- Soundness of `OBDD(|=, ∃)` for all well-formed PCNF formulas.
  qobddProj_sound_all :
    ∀ (Φ : PCNF) (m : Nat) (hm : pcnfVarBound Φ ≤ m) (π : Equiv.Perm (Fin m)),
      QOBDDProjProof Φ m hm π → evalPCNF Φ = false
  -- Soundness of `OBDD(|=, ∧)` for all well-formed PCNF formulas.
  qobddConj_sound_all :
    ∀ (Φ : PCNF) (m : Nat) (hm : pcnfVarBound Φ ≤ m) (π : Equiv.Perm (Fin m)),
      QOBDDConjProof Φ m hm π → evalPCNF Φ = false
  -- Ordered OBDD cut rectangle decomposition (**Theorem 1**).
  cut_rect_decomp :
    ∀ (m : Nat) (π : Equiv.Perm (Fin m)) (D : OBDD m),
      WellOrderedOBDD π D = true →
      ∀ (k : Nat), k ≤ m → ∀ a₁ a₂ : Assignment m,
        evalOBDD D (splitAssign π k a₁ a₂) = true ↔
          ∃ r ∈ obddCutNodes π D k,
            walkToCut π D k a₁ = r ∧
            (evalOBDDNodes a₂ D.nodes []).getD r false = true
  -- Polynomial simulation of `QU-Res` by `OBDD(|=, ∃)` (**Proposition 3**).
  obddProj_sim_quRes :
    ∀ (Φ : PCNF) (m : Nat) (hm : pcnfVarBound Φ ≤ m) (π : Equiv.Perm (Fin m))
      (P : QUResProof Φ),
      ∃ Q : QOBDDProjProof Φ m hm π,
        Q.totalSize ≤ 6 * (m + 1) ^ 2 * P.size + 1 ∧ Q.lineCount ≤ (m + 2) * P.size + 1
  -- Canonical winning-strategy extraction for `OBDD(|=, ∀)` (**Theorem 6**).
  qobdd_strategy_extract :
    ∀ (Φ : PCNF) (m : Nat) (hm : pcnfVarBound Φ ≤ m) (π : Equiv.Perm (Fin m))
      (P : QOBDDProof Φ m hm π),
      (extractQOBDDUnivStrategy P).falsifies ∧
      ∀ u : Nat,
        (extractQOBDDDecisionList P u).length ≤ P.lineCount + 1 ∧
        ∀ r ∈ (extractQOBDDDecisionList P u).rules,
          WellOrderedOBDD π r.test = true ∧ obddWidth π r.test ≤ P.maxWidth
  -- Polynomial `OBDD(|=, ∃)` upper bound on `equalityQBF n` vs exponential `QU-Res`/`IR-calc`.
  equality_separation :
    (∀ n : Nat,
      ∃ (hm : pcnfVarBound (equalityQBF n) ≤ 3 * n),
        ∃ P : QOBDDProjProof (equalityQBF n) (3 * n) hm (eqInterleaveOrder n),
          P.maxWidth ≤ 4 ∧ P.lineCount ≤ 9 * n + 5 ∧ P.totalSize ≤ 108 * (n + 1) ^ 2 + 1) ∧
    (∀ n : Nat,
      (∀ π : QUResProof (equalityQBF n), 2 ^ n ≤ π.size) ∧
      (∀ π : IRCalcProof (equalityQBF n), 2 ^ n ≤ π.size))
  -- Exponential `IR-calc` and `∀Exp+Res` lower bounds on `eqPrimeQBF n` (**Theorem 5**).
  eqPrime_irCalc_forallExp_sep :
    (∀ n : Nat,
      ∃ (hm : pcnfVarBound (eqPrimeQBF n) ≤ 4 * n),
        ∃ P : QOBDDProjProof (eqPrimeQBF n) (4 * n) hm (eqPrimeInterleaveOrder n),
          P.maxWidth ≤ 4 ∧ P.lineCount ≤ 12 * n + 6 ∧ P.totalSize ≤ 300 * (n + 1) ^ 2 + 1) ∧
    (∀ A k : Nat, ∀ π : (n : Nat) → IRCalcProof (eqPrimeQBF n), ¬∀ n, (π n).size ≤ A * (n + 2) ^ k) ∧
    (∀ A k : Nat, ∀ π : (n : Nat) → ForallExpResProof (eqPrimeQBF n),
      ¬∀ n, (π n).size ≤ A * (n + 2) ^ k)
  -- Quadratic monochromatic rectangle extraction `[MS21-E1]` (`s ^ 2`).
  rect_dl_quadratic :
    ∀ (α β : Type) [DecidableEq α] [DecidableEq β]
      (rdl : RectDecisionList α β) (X : Finset α) (Y : Finset β),
      ∃ (A : Finset α) (B : Finset β) (c : Bool),
        A ⊆ X ∧ B ⊆ Y ∧ (∀ a ∈ A, ∀ b ∈ B, rdl.eval a b = c) ∧
        X.card * Y.card ≤ rdl.length ^ 2 * (A.card * B.card)
  -- `NC-26` formal refutation of linear-in-`s` rectangle density bounds.
  nc26_refutation :
    have X : Finset (Fin 3072 → Fin 256) := Finset.univ
    have rdl := disjZeroRDL 3072 256
    rdl.length = 3073 ∧
    (∀ a b : Fin 3072 → Fin 256, rdl.eval a b = disjZeroFn a b) ∧
    (∀ (A B : Finset (Fin 3072 → Fin 256)) (c : Bool),
      (∀ a ∈ A, ∀ b ∈ B, rdl.eval a b = c) →
      59604 * (A.card * B.card) < X.card * X.card ∧
      ¬ (X.card * X.card ≤ rdl.length * (A.card * B.card)) ∧
      ¬ (100 * (X.card * X.card) ≤ 3343424 * (A.card * B.card)))
  -- Lindsey's lemma (**Lemma 8**) and inner-product rectangle bound (**Proposition 6**).
  lindsey_and_ip :
    (∀ (m : Nat) (A B : Finset (Fin m → Bool)),
      (∑ a ∈ A, ∑ b ∈ B, sgn (ipBool a b)) ^ 2 ≤ (2 ^ m : Int) * A.card * B.card) ∧
    (∀ (m : Nat) (h₁ h₂ : (Fin m → Bool) → Bool)
      (rdl : RectDecisionList (Fin m → Bool) (Fin m → Bool)),
      (∀ a b : Fin m → Bool, rdl.eval a b = (ipBool a b ^^ h₁ a ^^ h₂ b)) →
      2 ^ m ≤ rdl.length ^ 2)
  -- Repaired expander balanced cut induced matching `[MS21-E2]` on `explicitMixExpanderGraph n`.
  expander_cut_matching :
    ∀ (n : Nat), 144 ≤ n → ∀ (X₁ : Finset (Fin n)), X₁.card = n / 2 →
      let X₂ := (Finset.univ : Finset (Fin n)) \ X₁
      ∃ M : List (Fin n × Fin n),
        BipartiteInducedMatching (explicitMixExpanderGraph n) X₁ X₂ M ∧
        n / 4 + 1 ≤ 2 * 286 ^ 2 * M.length
  -- Exponential `2^{Ω(n)}` and superpolynomial `OBDD(|=, ∀)` lower bound (**Theorem 9**).
  theorem9_ip_expander_lb :
    (∀ (n : Nat), 144 ≤ n → ∀ (m : Nat) (hm : pcnfVarBound (ipExpanderQBF n) ≤ m)
      (π : Equiv.Perm (Fin m)) (P : QOBDDProof (ipExpanderQBF n) m hm π),
      2 ^ (n / (8 * 286 ^ 2)) ≤ (P.totalSize ^ 2 + 1) ^ 2) ∧
    (∀ A k : Nat, ¬∀ n : Nat, 144 ≤ n →
      ∃ m : Nat, ∃ (hm : pcnfVarBound (ipExpanderQBF n) ≤ m),
        ∃ π : Equiv.Perm (Fin m), ∃ P : QOBDDProof (ipExpanderQBF n) m hm π,
          P.totalSize ≤ A * (n + 2) ^ k)

/-- Master inhabitant witnessing `MS21SymbolicQBFPackage`, integrating Mengel–Slivovsky (*SAT 2021*)
proof systems, separations, repaired `[MS21-E1]` / `[MS21-E2]` lemmas (`NC-26`..`NC-29`), and the
exponential inner-product expander lower bound (`Theorem 9`). -/
theorem ms21_symbolic_qbf_grand_atlas : MS21SymbolicQBFPackage where
  qobdd_sound_all := fun _ _ _ _ P => qobdd_sound P
  qobddProj_sound_all := fun _ _ _ _ P => qobddProj_sound P
  qobddConj_sound_all := fun _ _ _ _ P => qobddConj_sound P
  cut_rect_decomp := fun _ _ _ hord _ hk a₁ a₂ => obdd_cut_rectangle_decomp hord hk a₁ a₂
  obddProj_sim_quRes := ms21_symbolic_vs_qures_and_ircalc.1
  qobdd_strategy_extract := fun _ _ _ _ P => qobdd_extracts_winning_strategy P
  equality_separation :=
    ⟨ms21_obddProj_equality_and_lattice_comparison.1,
     fun n => ⟨(ms21_obddProj_equality_and_lattice_comparison.2.1 n).2.1,
       (ms21_obddProj_equality_and_lattice_comparison.2.1 n).2.2.2.2.1⟩⟩
  eqPrime_irCalc_forallExp_sep :=
    ⟨ms21_symbolic_vs_qures_and_ircalc.2.1,
     ms21_symbolic_vs_qures_and_ircalc.2.2.2.1,
     ms21_symbolic_vs_qures_and_ircalc.2.2.2.2.1⟩
  rect_dl_quadratic := fun _ _ _ _ rdl X Y => rectDecisionList_large_monochromatic_rect rdl X Y
  nc26_refutation :=
    ⟨ms21_e1_printed_thm7_refutation.1,
     ms21_e1_printed_thm7_refutation.2.1,
     ms21_e1_printed_thm7_refutation.2.2.1⟩
  lindsey_and_ip := ms21_lindsey_and_ip_lower_bounds
  expander_cut_matching := expanderCutInducedMatching
  theorem9_ip_expander_lb := ms21_theorem9_qobdd_lower_bound_synthesis

end PNP.MS21SymbolicQBFAtlas
