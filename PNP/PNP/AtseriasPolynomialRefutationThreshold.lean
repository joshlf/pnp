/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import PNP.AtseriasEvenCoverAnd3XORCore
import PNP.AtseriasHighDensityRandom3SATCore
import PNP.BenSassonImpagliazzoRandomPCRLB
import PNP.RandomSATProofComplexityAtlas
import PNP.SBIKDNFResolutionLowerBounds
import PNP.ABERes2BottleneckCore
import PNP.ABERes2RandomAndExpanderLB
import PNP.BKPSSuperlinearResolutionLB
import PNP.BKPSDPLLOrderedAverageCase
import PNP.OptimalProofSystems
import PNP.AC0FregePHPLowerBound

/-!
# Polynomial Refutation Threshold, Subcritical Lower Bounds, & Feige–Cook–Reckhow Bridges

Formalizes the supercritical polynomial refutation threshold, simultaneous subcritical proof-system
lower bounds, and refuter-to-proof-system connections from Albert Atserias (*On Sufficient
Conditions for Unsatisfiability of Random Formulas*, *J. ACM* 51(2):281–311, 2004 / *LICS 2002*):

1. **Supercritical Upper Bounds (`Section 1`):**
   - `atserias_high_density_width3_dagRes_ub`: for `m ≥ 32 * n ^ 2 * (Nat.log2 n + 1)`, with
     failure probability `≤ 2 ^ (- (Nat.log2 n + 1) * n)`, every random `3`-CNF admits both:
     - `DPLL` / `TreeRes` / `DAGRes` refutations of size `≤ 16 * n + 8`; and
     - a **width-`≤ 3`, linear-size (`≤ 24 * n + 8`) `DAGResProof`** constructed directly from
       variable-`0` projection implication cycles.
   - `atserias_supercritical_transition_dpll_ub`: BKPS Theorem 3 constructive
     `2 ^ O(n / Δ) · poly(n)` `DPLL` / ordered `BKPSDLL` / `TreeRes` upper bound for `Δ ≥ 33`.
   - `atserias_3cnf_evenCover_and_spectral_ub`: deterministic even-cover (`PC(𝔽₂)`, `Res(⊕)`,
     `AC⁰[2]`-Frege, `TC⁰`-Frege), `TwoClauseProjWitness` (`DAGRes`), and Rayleigh/Gram spectral
     pair-graph (`PairGraphSpectralCert`, `MismatchCover`) refutation packages for `3`-CNFs.

2. **Subcritical Simultaneous Lower Bounds (`Section 2`):**
   - `atserias_subcritical_pc_deg_size_lb`: unconditional all-field `PC_F` / `PCR_F` degree
     `Ω(n / Δ ^ 8)` and size `2 ^ Ω(n / Δ ^ 16)` lower bounds at superlinear vertex-expander
     densities (`m ≤ n ^ (9/8 - ε)` / `m ≤ n ^ (17/16 - ε)`), plus constant-density `2 ^ Ω(n)`.
   - `atserias_subcritical_sos_sa_3halves_lb`: unconditional `SoS` and `SA` degree `Ω(n ^ Ω(ε))`
     lower bounds all the way to `m ≤ n ^ (3 / 2 - ε)` (`2 * p < q`), plus exponential size
     `2 ^ Ω(n ^ Ω(ε))` below `m ≤ n ^ (5 / 4 - ε)`.
   - `atserias_subcritical_res2_and_resK_lifted_lb`: unconditional `2 ^ Ω(n ^ Ω(ε))` `Res(2)` and
     `Res(k)` lower bounds on constant-factor XOR-lifted subcritical random `3`-CNFs up to
     `m ≤ n ^ (3 / 2 - ε)` (via `SBIKDNFResolutionLowerBounds`), alongside the unconditional
     explicit `3`-CNF `benSassonTseitin` `Res(2)` bound and the conditional ABE counting reduction.

3. **Feige's Hypothesis & Proof-System Bridges (`Section 3`):**
   - `cnfToFormula` and `coSatWord_encodeFormula_cnf_iff`: exact `SATCertificate` codec bridge.
   - `SoundCNFRefuter` and `Feige3SATHypothesis`: heuristic sound refuter and distributional
     hardness statement for random `3`-CNFs.
   - `ClockedBlockRefuter` and `augmentWithBlockRefuter`: constructive `BinaryMachine` compilation
     turning any sound polynomial-time block refuter `R` plus fallback `CookReckhowVerifier V` into a
     sound, complete `CookReckhowVerifier` with `[]` (`O(1)`) proofs on every `R`-refuted input.
   - `atserias_optimal_proofSystem_captures_refuter` and `atserias_inP_sound_refuter_verifier`:
     any optimal proof system (`IsOptimalProofSystem U`) polynomially simulates every refuter's
     accepted set, so superpolynomial `U`-lower bounds rule out polynomial-time refuters; and every
     `InP` sound refuter compiles into a polynomial-time sound verifier for `(x, [])`.

**Honest Scope Notes:**
- Full random-matrix spectral concentration (`λ₂(A_pair) = O(√(Δ log n))` whp for random `3`-CNFs
  at `m = Ω(n ^ (3 / 2) √log n)`) is not proved here: `PairGraphSpectralCert` packages the
  deterministic Rayleigh bound `ZeroSumRayleighBound` as an explicit hypothesis.
- Unconditional `Res(2)` lower bounds for **raw** random `3`-CNFs remain open against the ABE
  counting hypothesis (`abe_res2_bottleneck_lower_bound`); our unconditional `m ≤ n ^ (3 / 2 - ε)`
  `Res(2)`/`Res(k)` lower bound applies to constant-size XOR-lifted subcritical random `3`-CNFs.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AtseriasPolynomialRefutationThreshold

open scoped Classical
open PNP.FiniteSearch
open PNP.BinaryMachine PNP.BinarySubroutineComposition PNP.BinaryBlock
open PNP.ClockedSearch PNP.FramedCallLayout
open PNP.SATCertificate hiding Word
open PNP.SATUniversalSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.AC0FregePHPLowerBound
open PNP.AC0FregeTseitinCore
open PNP.DAGResolutionWidthSize
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.BoundaryExpanderKCNFCore
open PNP.RandomKCNFExpansionConcentrationCore
open PNP.ChvatalSzemerediRandomResLB
open PNP.AlgebraicProofCore
open PNP.BenSassonImpagliazzoRandomPCRLB
open PNP.SumOfSquaresCoreAndDuality
open PNP.SheraliAdamsCore
open PNP.CDCLAssertingLearningCore (CDCLRefutation)
open PNP.RandomSATProofComplexityAtlas
open PNP.BKPSDenseRandomKCNFExpansionCore
open PNP.BKPSSuperlinearResolutionLB
open PNP.BKPSDPLLOrderedAverageCase
open PNP.ResKCoreAndHierarchy
open PNP.ResKSwitchingCore
open PNP.SBISmallRestrictionCore
open PNP.SBIKDNFResolutionLowerBounds
open PNP.ABERes2BottleneckCore
open PNP.ABERes2RandomAndExpanderLB
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.TC0Frege
open PNP.OptimalProofSystems
open PNP.AtseriasEvenCoverAnd3XORCore
open PNP.AtseriasHighDensityRandom3SATCore

/-! ## Section 1: Supercritical `3`-CNF Upper Bounds & Spectral / Parity Certificates -/

private theorem kcnf3_mem_toClause {n m : Nat} (F : KCNF n 3 m) (j : Fin m) :
    (F j).toClause ∈ F.toCNF :=
  List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩

private theorem kclause3_toClause_eq {n : Nat} (c : KClause n 3) :
    c.toClause = [c ⟨0, by decide⟩, c ⟨1, by decide⟩, c ⟨2, by decide⟩] := rfl

private theorem highDensityProj2CNF_edge_witness {n m : Nat} (hn : 1 ≤ n)
    (F : KCNF n 3 m) (σ : Fin 1 → Bool) {a b : Lit n}
    (h : TwoEdge (highDensityProj2CNF (by decide) (by omega) F σ) a b) :
    let l₀ : Lit n := ⟨⟨0, hn⟩, !(σ ⟨0, by decide⟩)⟩
    ∃ j : Fin m, (F j).toClause ∈ F.toCNF ∧
      (∀ lt ∈ (F j).toClause, lt ∈ [l₀, litNeg a, b]) := by
  intro l₀
  have extract : ∀ p : TwoClause n,
      p ∈ highDensityProj2CNF (by decide) (by omega) F σ →
      ∃ j : Fin m, F j ⟨0, by decide⟩ = l₀ ∧
        F j ⟨1, by decide⟩ = p.1 ∧ F j ⟨2, by decide⟩ = p.2 := by
    intro p hp
    simp only [highDensityProj2CNF, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and] at hp
    rcases hp with ⟨j, hproj, rfl⟩
    refine ⟨j, ?_, rfl, rfl⟩
    simp only [isHighDensityProjectedClause, List.all_eq_true, List.mem_finRange,
      decide_eq_true_eq, true_implies] at hproj
    have h0 := hproj ⟨0, by decide⟩
    exact h0
  rcases h with hL | hR
  · obtain ⟨j, h0, h1, h2⟩ := extract (litNeg a, b) hL
    refine ⟨j, kcnf3_mem_toClause F j, fun lt hlt => ?_⟩
    rw [kclause3_toClause_eq, h0, h1, h2] at hlt
    simpa using hlt
  · obtain ⟨j, h0, h1, h2⟩ := extract (b, litNeg a) hR
    refine ⟨j, kcnf3_mem_toClause F j, fun lt hlt => ?_⟩
    rw [kclause3_toClause_eq, h0, h1, h2] at hlt
    rcases List.mem_cons.mp hlt with rfl | hlt
    · exact List.mem_cons_self
    · rcases List.mem_cons.mp hlt with rfl | hlt
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rcases List.mem_singleton.mp hlt with rfl
        exact List.mem_cons_of_mem _ List.mem_cons_self

private theorem dagStepsValid_append' {n : Nat} {cnf : CNF n} :
    ∀ (prev : List (Clause n)) (s1 s2 : List (DAGResStep n)),
      dagStepsValid cnf prev (s1 ++ s2) =
        (dagStepsValid cnf prev s1 && dagStepsValid cnf (prev ++ s1.map DAGResStep.clause) s2)
  | _, [], _ => by simp [dagStepsValid]
  | prev, s :: ss, s2 => by
      have ih := @dagStepsValid_append' n cnf (prev ++ [s.clause]) ss s2
      simp only [List.cons_append, dagStepsValid, List.map_cons, List.append_assoc,
        List.singleton_append, List.nil_append] at ih ⊢
      rw [ih, Bool.and_assoc]

private theorem prev_append_getElem?_lt {n : Nat} (prev tail : List (Clause n))
    {i : Nat} (hi : i < prev.length) :
    let xs := prev ++ tail
    xs[i]? = prev[i]? :=
  List.getElem?_append_left hi

private theorem prev_append_tail_clause {n : Nat} (prev : List (Clause n)) (c : Clause n) :
    let xs := prev ++ [c]
    xs[prev.length]? = some c := by
  dsimp only
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

private theorem projEdgeSteps_exists {n m : Nat} (hn : 1 ≤ n)
    (F : KCNF n 3 m) (σ : Fin 1 → Bool) (a b : Lit n)
    (h : TwoEdge (highDensityProj2CNF (by decide) (by omega) F σ) a b)
    (prev : List (Clause n)) :
    let l₀ : Lit n := ⟨⟨0, hn⟩, !(σ ⟨0, by decide⟩)⟩
    ∃ steps : List (DAGResStep n),
      steps.length = 2 ∧
      dagStepsValid F.toCNF prev steps = true ∧
      (∀ s ∈ steps, s.clause.length ≤ 3) ∧
      let xs := prev ++ steps.map DAGResStep.clause
      xs[prev.length + 1]? = some [l₀, litNeg a, b] := by
  intro l₀
  obtain ⟨j, hj_mem, hj_sub⟩ := highDensityProj2CNF_edge_witness hn F σ h
  let ax : DAGResStep n := .axiomClause (F j).toClause
  let wk : DAGResStep n := .weaken prev.length [l₀, litNeg a, b]
  refine ⟨[ax, wk], rfl, ?_, ?_, ?_⟩
  · dsimp only [dagStepsValid, ax, wk, DAGResStep.isValid, DAGResStep.clause]
    simp only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hj_mem, ?_⟩
    have hpt := prev_append_tail_clause prev (F j).toClause
    dsimp only at hpt
    rw [hpt]
    exact List.all_eq_true.mpr fun lt hlt => decide_eq_true (hj_sub lt hlt)
  · intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · dsimp only [ax, DAGResStep.clause]
      rw [kclause3_toClause_eq]
      simp only [List.length_cons, List.length_nil]
      exact le_refl 3
    · rcases List.mem_singleton.mp hs with rfl
      dsimp only [wk, DAGResStep.clause]
      simp only [List.length_cons, List.length_nil]
      exact le_refl 3
  · dsimp only
    have heq : prev ++ ([ax, wk].map DAGResStep.clause) =
        (prev ++ [(F j).toClause]) ++ [[l₀, litNeg a, b]] := by
      rw [List.append_assoc]; rfl
    have heql : prev.length + 1 = (prev ++ [(F j).toClause]).length := by simp
    rw [heq, heql]
    exact prev_append_tail_clause (prev ++ [(F j).toClause]) [l₀, litNeg a, b]

private def TwoChain {n : Nat} (G : List (TwoClause n)) : Lit n → List (Lit n) → Prop
  | _, [] => True
  | a, b :: rest => TwoEdge G a b ∧ TwoChain G b rest

private def chainEnd {n : Nat} : Lit n → List (Lit n) → Lit n
  | a, [] => a
  | _, b :: rest => chainEnd b rest

private theorem twoChain_suffix {n : Nat} {G : List (TwoClause n)} :
    ∀ {c a : Lit n} {pref suff : List (Lit n)},
      TwoChain G c (pref ++ a :: suff) →
      TwoChain G a suff ∧ chainEnd c (pref ++ a :: suff) = chainEnd a suff
  | _, _, [], _, hp => ⟨hp.2, rfl⟩
  | _, _, x :: _pref', _, hp => twoChain_suffix (c := x) hp.2

private theorem twoReach_exists_short_chain {n : Nat} {G : List (TwoClause n)} {a b : Lit n}
    (h : TwoReach G a b) :
    ∃ rest : List (Lit n),
      (a :: rest).Nodup ∧ TwoChain G a rest ∧ chainEnd a rest = b ∧ rest.length ≤ 2 * n := by
  have hex : ∃ rest : List (Lit n), (a :: rest).Nodup ∧ TwoChain G a rest ∧ chainEnd a rest = b := by
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], List.nodup_singleton _, trivial, rfl⟩
    | @head a' c' hedge _ ih =>
        obtain ⟨rest, hnd, hpath, hend⟩ := ih
        by_cases hmem : a' ∈ c' :: rest
        · obtain ⟨pref, suff, hsplit⟩ := List.mem_iff_append.mp hmem
          cases pref with
          | nil =>
              simp only [List.nil_append, List.cons.injEq] at hsplit
              obtain ⟨rfl, rfl⟩ := hsplit
              exact ⟨rest, hnd, hpath, hend⟩
          | cons x xs =>
              simp only [List.cons_append, List.cons.injEq] at hsplit
              obtain ⟨rfl, rfl⟩ := hsplit
              obtain ⟨hp_suff, hend_suff⟩ := twoChain_suffix hpath
              have hnd_suff : (a' :: suff).Nodup :=
                hnd.sublist (List.Sublist.cons c' (List.sublist_append_right xs (a' :: suff)))
              exact ⟨suff, hnd_suff, hp_suff, hend_suff.symm.trans hend⟩
        · exact ⟨c' :: rest, List.nodup_cons.mpr ⟨hmem, hnd⟩, ⟨hedge, hpath⟩, hend⟩
  obtain ⟨rest, hnd, hc, he⟩ := hex
  refine ⟨rest, hnd, hc, he, ?_⟩
  have hsub : (a :: rest).length ≤ Fintype.card (Fin n × Bool) := by
    have hmap : ((a :: rest).map fun l : Lit n => (l.var, l.sign)).Nodup := by
      refine List.Nodup.map ?_ hnd
      intro l₁ l₂ hl
      cases l₁; cases l₂; simp only [Prod.mk.injEq] at hl; simp [hl.1, hl.2]
    have hle := hmap.length_le_card
    simpa [List.length_map] using hle
  have hcard : Fintype.card (Fin n × Bool) = 2 * n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm]
  simp only [List.length_cons] at hsub
  omega

private theorem projChainSteps_exists {n m : Nat} (hn : 1 ≤ n)
    (F : KCNF n 3 m) (σ : Fin 1 → Bool) (a₀ : Lit n) :
    ∀ (rest : List (Lit n)) (a : Lit n) (prev : List (Clause n)) (idxAcc : Nat),
      TwoChain (highDensityProj2CNF (by decide) (by omega) F σ) a rest →
      idxAcc < prev.length →
      prev[idxAcc]? = some [⟨⟨0, hn⟩, !(σ ⟨0, by decide⟩)⟩, litNeg a₀, a] →
      ∃ steps : List (DAGResStep n),
        ∃ idxEnd : Nat,
          steps.length ≤ 3 * rest.length ∧
          dagStepsValid F.toCNF prev steps = true ∧
          (∀ s ∈ steps, s.clause.length ≤ 3) ∧
          idxEnd < (prev ++ steps.map DAGResStep.clause).length ∧
          let xs := prev ++ steps.map DAGResStep.clause
          xs[idxEnd]? =
            some [⟨⟨0, hn⟩, !(σ ⟨0, by decide⟩)⟩, litNeg a₀, chainEnd a rest]
  | [], a, prev, idxAcc, _, hlt, hget =>
      ⟨[], idxAcc, by simp, rfl, fun _ h => False.elim (by cases h),
        by simpa using hlt, by simpa [chainEnd] using hget⟩
  | b :: rest, a, prev, idxAcc, ⟨hedge, hrest⟩, hlt, hget => by
      let l₀ : Lit n := ⟨⟨0, hn⟩, !(σ ⟨0, by decide⟩)⟩
      obtain ⟨eSteps, heLen, heVal, heCl, heGet⟩ :=
        projEdgeSteps_exists hn F σ a b hedge prev
      let p1 := prev ++ eSteps.map DAGResStep.clause
      let idxEdge := prev.length + 1
      have hp1_len : p1.length = prev.length + 2 := by
        simp [p1, List.length_append, List.length_map, heLen]
      have hidxAcc_p1 : idxAcc < p1.length := by omega
      have hgetAcc_p1 : p1[idxAcc]? = some [l₀, litNeg a₀, a] := by
        rw [prev_append_getElem?_lt _ _ hlt]; exact hget
      have hgetEdge_p1 : p1[idxEdge]? = some [l₀, litNeg a, b] := heGet
      let resStep : DAGResStep n :=
        if a.sign then .resolve a.var idxAcc idxEdge [l₀, litNeg a₀, b]
        else .resolve a.var idxEdge idxAcc [l₀, litNeg a₀, b]
      have hc_res : resStep.clause = [l₀, litNeg a₀, b] := by
        dsimp only [resStep]; split_ifs <;> rfl
      have hres_valid : resStep.isValid F.toCNF p1 = true := by
        cases hsign : a.sign
        · have heqA : a = ⟨a.var, false⟩ := by cases a; simp_all
          have heqNeg : litNeg a = ⟨a.var, true⟩ := by simp [litNeg, hsign]
          simp only [resStep, hsign, Bool.false_eq_true, ↓reduceIte, DAGResStep.isValid,
            hgetEdge_p1, hgetAcc_p1, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            Bool.or_eq_true]
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · rw [← heqNeg]; exact List.mem_cons_of_mem _ List.mem_cons_self
          · rw [← heqA]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · intro lt hlt'
            rcases List.mem_cons.mp hlt' with rfl | hlt'
            · exact Or.inr List.mem_cons_self
            · rcases List.mem_cons.mp hlt' with rfl | hlt'
              · exact Or.inl heqNeg
              · rcases List.mem_singleton.mp hlt' with rfl
                exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          · intro lt hlt'
            rcases List.mem_cons.mp hlt' with rfl | hlt'
            · exact Or.inr List.mem_cons_self
            · rcases List.mem_cons.mp hlt' with rfl | hlt'
              · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
              · rcases List.mem_singleton.mp hlt' with rfl
                exact Or.inl heqA
        · have heqA : a = ⟨a.var, true⟩ := by cases a; simp_all
          have heqNeg : litNeg a = ⟨a.var, false⟩ := by simp [litNeg, hsign]
          simp only [resStep, hsign, ↓reduceIte, DAGResStep.isValid,
            hgetAcc_p1, hgetEdge_p1, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            Bool.or_eq_true]
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · rw [← heqA]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rw [← heqNeg]; exact List.mem_cons_of_mem _ List.mem_cons_self
          · intro lt hlt'
            rcases List.mem_cons.mp hlt' with rfl | hlt'
            · exact Or.inr List.mem_cons_self
            · rcases List.mem_cons.mp hlt' with rfl | hlt'
              · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
              · rcases List.mem_singleton.mp hlt' with rfl
                exact Or.inl heqA
          · intro lt hlt'
            rcases List.mem_cons.mp hlt' with rfl | hlt'
            · exact Or.inr List.mem_cons_self
            · rcases List.mem_cons.mp hlt' with rfl | hlt'
              · exact Or.inl heqNeg
              · rcases List.mem_singleton.mp hlt' with rfl
                exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      let p2 := p1 ++ [resStep.clause]
      let newIdx := p1.length
      have hp2_lt : newIdx < p2.length := by simp [p2, newIdx]
      have hp2_get : p2[newIdx]? = some [l₀, litNeg a₀, b] := by
        rw [← hc_res]
        exact prev_append_tail_clause p1 resStep.clause
      obtain ⟨tailSteps, idxEnd, htLen, htVal, htCl, hEnd_lt, hEnd_get⟩ :=
        projChainSteps_exists hn F σ a₀ rest b p2 newIdx hrest hp2_lt hp2_get
      refine ⟨(eSteps ++ [resStep]) ++ tailSteps, idxEnd, ?_, ?_, ?_, ?_, ?_⟩
      · have hl1 : ((eSteps ++ [resStep]) ++ tailSteps).length = 3 + tailSteps.length := by
          simp only [List.length_append, List.length_singleton, heLen]
        have hl2 : 3 * (b :: rest).length = 3 + 3 * rest.length := by
          simp only [List.length_cons]; omega
        omega
      · rw [dagStepsValid_append', dagStepsValid_append', Bool.and_eq_true, Bool.and_eq_true]
        refine ⟨⟨heVal, ?_⟩, ?_⟩
        · simp only [dagStepsValid, Bool.and_true]
          exact hres_valid
        · simpa [p1, p2, List.append_assoc] using htVal
      · intro s hs
        rcases List.mem_append.mp hs with hs1 | hs2
        · rcases List.mem_append.mp hs1 with hsE | hsR
          · exact heCl s hsE
          · rcases List.mem_singleton.mp hsR with rfl
            rw [hc_res]; simp
        · exact htCl s hs2
      · simpa [p1, p2, List.append_assoc, List.map_append] using hEnd_lt
      · dsimp only [chainEnd]
        simpa [p1, p2, List.append_assoc, List.map_append] using hEnd_get

private theorem projTwoReach_pair_step {n m : Nat} (hn : 1 ≤ n)
    (F : KCNF n 3 m) (σ : Fin 1 → Bool) {a b : Lit n} (hne : a ≠ b)
    (hr : TwoReach (highDensityProj2CNF (by decide) (by omega) F σ) a b)
    (prev : List (Clause n)) :
    let l₀ : Lit n := ⟨⟨0, hn⟩, !(σ ⟨0, by decide⟩)⟩
    ∃ steps : List (DAGResStep n),
      ∃ idxOut : Nat,
        steps.length ≤ 6 * n + 1 ∧
        dagStepsValid F.toCNF prev steps = true ∧
        (∀ s ∈ steps, s.clause.length ≤ 3) ∧
        idxOut < (prev ++ steps.map DAGResStep.clause).length ∧
        let xs := prev ++ steps.map DAGResStep.clause
        xs[idxOut]? = some [l₀, litNeg a, b] := by
  intro l₀
  obtain ⟨rest, hnd, hc, he, hlen⟩ := twoReach_exists_short_chain hr
  cases rest with
  | nil =>
      dsimp only [chainEnd] at he
      exact False.elim (hne he)
  | cons c₁ rest' =>
      obtain ⟨hedge0, hc'⟩ := hc
      obtain ⟨eSteps, heLen, heVal, heCl, heGet⟩ :=
        projEdgeSteps_exists hn F σ a c₁ hedge0 prev
      let p1 := prev ++ eSteps.map DAGResStep.clause
      have hp1_lt : prev.length + 1 < p1.length := by
        simp [p1, List.length_append, List.length_map, heLen]
      obtain ⟨cSteps, idxEnd, hcLen, hcVal, hcCl, hEnd_lt, hEnd_get⟩ :=
        projChainSteps_exists hn F σ a rest' c₁ p1 (prev.length + 1) hc' hp1_lt heGet
      dsimp only [chainEnd] at he
      rw [he] at hEnd_get
      refine ⟨eSteps ++ cSteps, idxEnd, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons] at hlen
        simp only [List.length_append, heLen]; omega
      · rw [dagStepsValid_append', Bool.and_eq_true]
        exact ⟨heVal, hcVal⟩
      · intro s hs
        rcases List.mem_append.mp hs with hsE | hsC
        · exact heCl s hsE
        · exact hcCl s hsC
      · simpa [p1, List.append_assoc, List.map_append] using hEnd_lt
      · dsimp only [l₀]
        simpa [p1, List.append_assoc, List.map_append] using hEnd_get

private theorem projSigma_unit_steps {n m : Nat} (hn : 1 ≤ n)
    (F : KCNF n 3 m) (σ : Fin 1 → Bool)
    (hunsat : (twoCNFToCNF (highDensityProj2CNF (by decide) (by omega) F σ)).Unsatisfiable)
    (prev : List (Clause n)) :
    let l₀ : Lit n := ⟨⟨0, hn⟩, !(σ ⟨0, by decide⟩)⟩
    ∃ steps : List (DAGResStep n),
      ∃ idxUnit : Nat,
        steps.length ≤ 12 * n + 5 ∧
        dagStepsValid F.toCNF prev steps = true ∧
        (∀ s ∈ steps, s.clause.length ≤ 3) ∧
        idxUnit < (prev ++ steps.map DAGResStep.clause).length ∧
        let xs := prev ++ steps.map DAGResStep.clause
        xs[idxUnit]? = some [l₀] := by
  intro l₀
  obtain ⟨v, hTF, hFT⟩ := twoCNF_unsat_exists_contradiction_var _ hunsat
  have hneTF : (⟨v, true⟩ : Lit n) ≠ ⟨v, false⟩ := by intro h; cases h
  have hneFT : (⟨v, false⟩ : Lit n) ≠ ⟨v, true⟩ := by intro h; cases h
  obtain ⟨sF, idxF2, hsF_len, hsF_val, hsF_cl, hF_lt, hF_get⟩ :=
    projTwoReach_pair_step hn F σ hneTF hTF prev
  let pF := prev ++ sF.map DAGResStep.clause
  let wkF : DAGResStep n := .weaken idxF2 [l₀, ⟨v, false⟩]
  let pF1 := pF ++ [wkF.clause]
  let idxF1 := pF.length
  have hwkF_val : wkF.isValid F.toCNF pF = true := by
    dsimp only [wkF, DAGResStep.isValid]
    dsimp only [litNeg] at hF_get
    rw [hF_get]
    exact List.all_eq_true.mpr fun lt hlt => decide_eq_true (by
      rcases List.mem_cons.mp hlt with rfl | hlt
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp hlt with rfl | hlt
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_singleton.mp hlt with rfl
          exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hpF1_lt : idxF1 < pF1.length := by simp [pF1, idxF1]
  have hpF1_get : pF1[idxF1]? = some [l₀, ⟨v, false⟩] := prev_append_tail_clause pF wkF.clause
  obtain ⟨sT, idxT2, hsT_len, hsT_val, hsT_cl, hT_lt, hT_get⟩ :=
    projTwoReach_pair_step hn F σ hneFT hFT pF1
  let pT := pF1 ++ sT.map DAGResStep.clause
  let wkT : DAGResStep n := .weaken idxT2 [l₀, ⟨v, true⟩]
  let pT1 := pT ++ [wkT.clause]
  let idxT1 := pT.length
  have hwkT_val : wkT.isValid F.toCNF pT = true := by
    dsimp only [wkT, DAGResStep.isValid]
    dsimp only [litNeg] at hT_get
    rw [hT_get]
    exact List.all_eq_true.mpr fun lt hlt => decide_eq_true (by
      rcases List.mem_cons.mp hlt with rfl | hlt
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp hlt with rfl | hlt
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_singleton.mp hlt with rfl
          exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hidxF1_pT1 : idxF1 < pT1.length := by
    have : pF1.length ≤ pT1.length := by simp [pT1, pT]
    omega
  have hgetF1_pT1 : pT1[idxF1]? = some [l₀, ⟨v, false⟩] := by
    dsimp only [pT1, pT]
    rw [List.append_assoc, prev_append_getElem?_lt pF1 _ hpF1_lt]
    exact hpF1_get
  have hgetT1_pT1 : pT1[idxT1]? = some [l₀, ⟨v, true⟩] := prev_append_tail_clause pT wkT.clause
  let finRes : DAGResStep n := .resolve v idxT1 idxF1 [l₀]
  have hfin_val : finRes.isValid F.toCNF pT1 = true := by
    simp only [finRes, DAGResStep.isValid, hgetT1_pT1, hgetF1_pT1, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    refine ⟨⟨⟨List.mem_cons_of_mem _ List.mem_cons_self,
        List.mem_cons_of_mem _ List.mem_cons_self⟩, ?_⟩, ?_⟩
    · intro lt hlt
      rcases List.mem_cons.mp hlt with rfl | hlt
      · exact Or.inr List.mem_cons_self
      · exact Or.inl (List.mem_singleton.mp hlt)
    · intro lt hlt
      rcases List.mem_cons.mp hlt with rfl | hlt
      · exact Or.inr List.mem_cons_self
      · exact Or.inl (List.mem_singleton.mp hlt)
  refine ⟨((sF ++ [wkF]) ++ sT) ++ [wkT, finRes], pT1.length, ?_, ?_, ?_, ?_, ?_⟩
  · have hl : (((sF ++ [wkF]) ++ sT) ++ [wkT, finRes]).length =
        sF.length + sT.length + 3 := by
      simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil]
      omega
    omega
  · rw [dagStepsValid_append', dagStepsValid_append', dagStepsValid_append',
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨⟨hsF_val, ?_⟩, ?_⟩, ?_⟩
    · simp only [dagStepsValid, Bool.and_true]
      exact hwkF_val
    · simpa [pF, pF1, List.append_assoc, List.map_append] using hsT_val
    · have hpt_eq : pT = prev ++ List.map DAGResStep.clause ((sF ++ [wkF]) ++ sT) := by
        simp [pT, pF1, pF, List.append_assoc, List.map_append]
      have hwkT_val' : wkT.isValid F.toCNF
          (prev ++ List.map DAGResStep.clause ((sF ++ [wkF]) ++ sT)) = true :=
        hpt_eq ▸ hwkT_val
      have hfin_val' : finRes.isValid F.toCNF
          ((prev ++ List.map DAGResStep.clause ((sF ++ [wkF]) ++ sT)) ++ [wkT.clause]) = true := by
        simpa [pT1, hpt_eq] using hfin_val
      simp only [dagStepsValid, Bool.and_true, Bool.and_eq_true]
      exact ⟨hwkT_val', hfin_val'⟩
  · intro s hs
    rcases List.mem_append.mp hs with h123 | h45
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact hsF_cl s h1
        · rcases List.mem_singleton.mp h2 with rfl
          dsimp only [wkF, DAGResStep.clause]; simp
      · exact hsT_cl s h3
    · rcases List.mem_cons.mp h45 with rfl | h5
      · dsimp only [wkT, DAGResStep.clause]; simp
      · rcases List.mem_singleton.mp h5 with rfl
        dsimp only [finRes, DAGResStep.clause]; simp
  · dsimp only [pT1, pT, pF1, pF]
    simp [List.append_assoc, List.map_append]
  · have heq : prev ++ (((sF ++ [wkF]) ++ sT) ++ [wkT, finRes]).map DAGResStep.clause =
        pT1 ++ [finRes.clause] := by
      simp [pT1, pT, pF1, pF, List.append_assoc, List.map_append]
    dsimp only
    rw [heq]
    exact prev_append_tail_clause pT1 finRes.clause

/-- **Direct Width-`≤ 3`, Linear-Size `DAGResProof` at High Density
(`atserias_high_density_width3_dagRes_ub`):**
when `1 ≤ n` and `32 * n ^ 2 * (Nat.log2 n + 1) ≤ m`, outside the super-exponentially small
bad event `badHighDensityKCNFs n 3 m` (fraction `≤ 2 ^ (- (Nat.log2 n + 1) * n)`), every
`3`-CNF `F` is unsatisfiable and admits BOTH:
1. `DPLLRefutation`, `TreeResProof`, and `DAGResProof` of size `≤ 16 * n + 8`; and
2. an explicit **width-`≤ 3`**, linear-size (`≤ 24 * n + 11`) **`DAGResProof F.toCNF`**! -/
theorem atserias_high_density_width3_dagRes_ub {n m : Nat} (hn : 1 ≤ n)
    (hm : 32 * n ^ 2 * (Nat.log2 n + 1) ≤ m) :
    2 ^ ((Nat.log2 n + 1) * n) * (badHighDensityKCNFs n 3 m (by omega) (by omega)).card ≤
      Fintype.card (KCNF n 3 m) ∧
    ∀ F : KCNF n 3 m, F ∉ badHighDensityKCNFs n 3 m (by omega) (by omega) →
      F.toCNF.Unsatisfiable ∧
      (∃ d : DPLLRefutation F.toCNF, d.tree.size ≤ 16 * n + 8) ∧
      (∃ t : TreeResProof F.toCNF, t.tree.size ≤ 16 * n + 8) ∧
      (∃ π : DAGResProof F.toCNF, π.size ≤ 16 * n + 8) ∧
      (∃ π : DAGResProof F.toCNF, π.size ≤ 24 * n + 11 ∧ π.width ≤ 3) := by
  obtain ⟨hbad, hgood⟩ := bkps_high_density_3cnf_dpll_poly_ub hn hm
  refine ⟨hbad, fun F hF => ?_⟩
  obtain ⟨hunsat, hd, ht, hdag⟩ := hgood F hF
  have hall_unsat : ∀ σ : Fin 1 → Bool,
      (twoCNFToCNF (highDensityProj2CNF (by decide) (by omega) F σ)).Unsatisfiable := by
    intro σ α
    by_contra htf
    apply hF
    simp only [badHighDensityKCNFs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨σ, α, Bool.eq_true_of_not_eq_false htf⟩
  let σ₀ : Fin 1 → Bool := fun _ => false
  let σ₁ : Fin 1 → Bool := fun _ => true
  obtain ⟨s0, idx0, hs0_len, hs0_val, hs0_cl, h0_lt, h0_get⟩ :=
    projSigma_unit_steps hn F σ₀ (hall_unsat σ₀) []
  let p0 := ([] : List (Clause n)) ++ s0.map DAGResStep.clause
  obtain ⟨s1, idx1, hs1_len, hs1_val, hs1_cl, h1_lt, h1_get⟩ :=
    projSigma_unit_steps hn F σ₁ (hall_unsat σ₁) p0
  let p1 := p0 ++ s1.map DAGResStep.clause
  have hidx0_p1 : idx0 < p1.length := by
    dsimp only [p1, p0] at h0_lt ⊢
    simp only [List.length_append, List.nil_append, List.length_map] at h0_lt ⊢
    omega
  have hget0_p1 : p1[idx0]? = some [⟨⟨0, hn⟩, true⟩] := by
    dsimp only [p1]
    rw [prev_append_getElem?_lt p0 _ (by simpa [p0] using h0_lt)]
    dsimp only [p0]
    simpa [σ₀] using h0_get
  have hget1_p1 : p1[idx1]? = some [⟨⟨0, hn⟩, false⟩] := by
    dsimp only [p1]
    simpa [σ₁] using h1_get
  let finBot : DAGResStep n := .resolve ⟨0, hn⟩ idx0 idx1 []
  have hfin_val : finBot.isValid F.toCNF p1 = true := by
    simp only [finBot, DAGResStep.isValid, hget0_p1, hget1_p1, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    exact ⟨⟨⟨List.mem_singleton.mpr rfl, List.mem_singleton.mpr rfl⟩,
      fun lt hlt => Or.inl (List.mem_singleton.mp hlt)⟩,
      fun lt hlt => Or.inl (List.mem_singleton.mp hlt)⟩
  let allSteps := (s0 ++ s1) ++ [finBot]
  have hall_val : dagStepsValid F.toCNF [] allSteps = true := by
    dsimp only [allSteps]
    rw [dagStepsValid_append', dagStepsValid_append', Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨hs0_val, hs1_val⟩, ?_⟩
    simp only [dagStepsValid, Bool.and_true]
    simpa [p1, p0, List.nil_append, List.map_append] using hfin_val
  have hne : allSteps ≠ [] := by simp [allSteps]
  have hlast : (allSteps.getLast hne).clause = [] := by
    dsimp only [allSteps]
    rw [List.getLast_append_singleton]
    rfl
  have hw3 : dagStepsWidth allSteps ≤ 3 :=
    dagStepsWidth_le_of_all fun s hs => by
      have hlen3 : s.clause.length ≤ 3 := by
        rcases List.mem_append.mp hs with hs01 | hfin
        · rcases List.mem_append.mp hs01 with hs0 | hs1
          · exact hs0_cl s hs0
          · exact hs1_cl s hs1
        · rcases List.mem_singleton.mp hfin with rfl
          dsimp only [finBot, DAGResStep.clause]
          simp
      exact le_trans (length_dedupLits_le _) hlen3
  let πw : DAGResProof F.toCNF := ⟨allSteps, hall_val, hne, hlast⟩
  have hsz : πw.size ≤ 24 * n + 11 := by
    dsimp only [DAGResProof.size, πw, allSteps]
    simp only [List.length_append, List.length_singleton]
    omega
  exact ⟨hunsat, hd, ht, hdag, ⟨πw, hsz, hw3⟩⟩

/-- **BKPS Theorem 3 Supercritical Transition Upper Bound (`atserias_supercritical_transition_dpll_ub`):**
for `33 ≤ n` and `33 ≤ Δ`, outside fraction `≤ 2 ^ (- n)`, every random `3`-CNF in `KCNF n 3 (Δ * n)`
admits constructive `DPLL`, `BKPSDLL`, and `TreeRes` refutations of size `≤ 2 ^ (32 * n / Δ + 2) * (8 * n + 4)`. -/
theorem atserias_supercritical_transition_dpll_ub {n Δ : Nat} (hn : 33 ≤ n) (hΔ : 33 ≤ Δ) :
    let B := 32 * n / Δ + 1
    B ≤ n ∧
    2 ^ n * (badPrefixBKCNFs n 3 (Δ * n) (by omega) B).card ≤ Fintype.card (KCNF n 3 (Δ * n)) ∧
    ∀ F : KCNF n 3 (Δ * n), F ∉ badPrefixBKCNFs n 3 (Δ * n) (by omega) B →
      F.toCNF.Unsatisfiable ∧
      (∃ dp : DPLLRefutation F.toCNF, dp.tree.size ≤ 2 ^ B * (8 * n + 4)) ∧
      (∃ dl : BKPSDLLRefutation F.toCNF, dl.tree.size ≤ 2 ^ B * (8 * n + 4)) ∧
      (∃ t : TreeResProof F.toCNF, t.tree.size ≤ 2 ^ (B + 1) * (4 * n + 2)) :=
  bkps_theorem3_3cnf_dpll_ub hn hΔ

/-- **Atserias Supercritical Even-Cover & Spectral `PairGraph` Refutation Package
(`atserias_3cnf_evenCover_and_spectral_ub`):**
connects `3`-CNFs with deterministic parity or spectral witnesses directly to Module 1:
1. Any `F : KCNF n 3 m` admitting an `EvenCoverWitness n F.toCNF` is unsatisfiable and has
   polynomial-size `PC(𝔽₂)`, `Res(⊕)`, bounded-depth `AC⁰[2]`-Frege, and `TC⁰`-Frege refutations;
2. Any `F` admitting a `TwoClauseProjWitness` is unsatisfiable with linear-size `DAGResProof`;
3. Any `F` paired with a `MismatchCover` or `PairGraphSpectralCert` satisfying the deterministic
   Rayleigh bound `ZeroSumRayleighBound` is certified unsatisfiable (`[conditional on Rayleigh
   bound; random-matrix λ₂ concentration is external to this library]`). -/
theorem atserias_3cnf_evenCover_and_spectral_ub {n m : Nat} (F : KCNF n 3 m) :
    (∀ W : EvenCoverWitness F.toCNF,
      F.toCNF.Unsatisfiable ∧
      (∃ π : PCProof (ZMod 2) (F.toCNF.map (clausePoly (ZMod 2))),
        π.deg ≤ max W.width 1 ∧
        π.size ≤ (2 * (W.blockCount * 2 ^ W.width) + 1) * (W.blockCount * 4 ^ W.width) + 1) ∧
      (∃ π : ParityExtendedResProof F.toCNF, π.size ≤ 2 * W.blockCount + 3) ∧
      (∃ π : AC02BoundedProof F.toCNF 6,
        let w := W.width
        π.proof.stepCount ≤
          (2 * W.blockCount + 3) * (2 ^ w * (8 * w ^ 2 + 46 * w + 20) + 20 * n + w + 8) + 6) ∧
      (∀ d : Nat, 26 ≤ d →
        ∃ π : PKTRefutation F.toCNF d,
          let w := W.width
          let Wbig := max w (2 * n)
          let perStep := 2 ^ w * (8 * w ^ 2 + 46 * w + 20) + 20 * n + w + 8
          π.symbolSize ≤
            2 ^ 38 * 6 ^ 7 * (((2 * W.blockCount + 3) * perStep + 6) * (32 * Wbig + 280) + 3) ^ 15)) ∧
    (∀ W : TwoClauseProjWitness F.toCNF,
      F.toCNF.Unsatisfiable ∧
      ∃ π : DAGResProof F.toCNF, π.size ≤ 3 * W.clauses.length + 16 * n + 6) ∧
    (∀ _C : MismatchCover F, F.toCNF.Unsatisfiable) ∧
    (∀ _C : PairGraphSpectralCert F.toCNF, F.toCNF.Unsatisfiable) := by
  refine ⟨fun W => ⟨evenCoverWitness_unsat W, ?_, evenCover_to_resXor W, ?_, ?_⟩,
    fun W => ⟨twoClauseProjWitness_unsat W, twoClauseProjWitness_to_dagRes W⟩,
    fun C => mismatchCover_unsat C, fun C => pairGraphSpectralCert_unsat C⟩
  · obtain ⟨π, _, hdeg, _, hsz⟩ := evenCover_to_pcF2 W
    exact ⟨π, hdeg, hsz⟩
  · obtain ⟨π, hsteps, _⟩ := evenCover_to_ac02_frege W
    exact ⟨π, hsteps⟩
  · intro d hd
    exact evenCover_to_tc0_frege hd W

/-! ## Section 2: Simultaneous Subcritical Lower Bounds (`PC_F`, `SoS`/`SA`, & `Res(2)`/`Res(k)`) -/

/-- **All-Field Subcritical Polynomial Calculus Lower Bound (`atserias_subcritical_pc_deg_size_lb`):**
combines Module 2's `3`-CNF unsatisfiability and parametric `badVertexExpKCNFs` concentration at
`(b := 1, d := 8)` with `BenSassonImpagliazzoRandomPCRLB`:
1. At growing subcritical density `Δ ≤ n ^ (1 / 8 - ε)` (`T * (expConcBase 3 * Δ) ^ 8 * r ≤ n`),
   outside fraction `≤ 24 / T`, `F` is unsatisfiable and simultaneously forces `PC_F` / `PCR_F`
   degree `≥ r / 208 + 1` and `PCR_F` size `≥ 2 ^ ((r / 208 - 3) ^ 2 / (8 * n))` over **every**
   field `F` (`2 ^ Ω(n ^ Ω(ε))` up to `m ≤ n ^ (17 / 16 - ε)`);
2. At constant linear density `Δ ≥ 6`, `2 ^ Ω(n)` holds simultaneously across `PC_F`, `PCR_F`, and
   `AlgNS_F` over all fields `F` (`goodRandomPCKCNFs`). -/
theorem atserias_subcritical_pc_deg_size_lb :
    (∀ {n m r T Δ : Nat}, 1 ≤ n → 1 ≤ Δ → 6 * n + 12 ≤ m → m ≤ Δ * n →
      2 ≤ T → 3 * r ≤ n → T * (expConcBase 3 * Δ) ^ 8 * r ≤ n →
      (badVertexExpKCNFs n 3 m r 1 8).card * T ≤ 24 * Fintype.card (KCNF n 3 m) ∧
      4 * (satKCNFs n 3 m).card ≤ Fintype.card (KCNF n 3 m) ∧
      ∀ F_cnf : KCNF n 3 m, F_cnf ∉ satKCNFs n 3 m → F_cnf ∉ badVertexExpKCNFs n 3 m r 1 8 →
        F_cnf.toCNF.Unsatisfiable ∧
        IsKCNFVertexExpander F_cnf r ∧
        ∀ (F : Type) [Field F],
          (48 ≤ r →
            (∀ π : PCProof F (F_cnf.toCNF.map (clausePoly F)), r / 208 + 1 ≤ π.deg) ∧
            (∀ π : PCRProof F F_cnf.toCNF, r / 208 + 1 ≤ π.deg)) ∧
          ∀ π : PCRProof F F_cnf.toCNF,
            2 ^ ((r / 208 - 3) ^ 2 / (8 * n)) ≤ π.size) ∧
    (∀ {n Δ : Nat}, 6 ≤ Δ → max (randomKCNFDAGThreshold 3 Δ) (randomKCNFSOSThreshold 3 Δ) ≤ n →
      (Finset.univ \ goodRandomPCKCNFs n 3 Δ).card * n ≤
        goodRandomKCNFBadConst 3 Δ * Fintype.card (KCNF n 3 (Δ * n)) ∧
      ∀ F_cnf ∈ goodRandomPCKCNFs n 3 Δ, ∀ (F : Type) [Field F],
        (∀ π : PCRProof F F_cnf.toCNF, 2 ^ (n / pcrExpConst 3 Δ) ≤ π.size) ∧
        (48 ≤ expLinRadius 3 Δ n →
          ∀ π : PCProof F (F_cnf.toCNF.map (clausePoly F)), n / pcDegConst 3 Δ + 1 ≤ π.deg)) := by
  refine ⟨fun {n m r T Δ} hn hΔ hm_lo hm_hi hT hkr hr_cond => ?_, fun {n Δ} hΔ hn => ?_⟩
  · have hbad := badVertexExpKCNFs_card_parametric (n := n) (k := 3) (m := m) (r := r) (b := 1)
      (d := 8) (T := T) (Δ := Δ) (by decide) hn hΔ hm_hi (le_refl 1) (by decide) (by decide)
      hT hkr (by simpa using hr_cond)
    refine ⟨by simpa using hbad, atserias_3cnf_unsat_ratio_decay hm_lo,
      fun F_cnf hunsat hgood => ?_⟩
    have hunsat' : F_cnf.toCNF.Unsatisfiable := by
      intro a
      by_contra hna
      apply hunsat
      simp only [satKCNFs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨a, Bool.eq_true_of_not_eq_false hna⟩
    have hexp := badVertexExpKCNFs_complement_isKCNFVertexExpander hgood
    refine ⟨hunsat', hexp, fun F _ => ⟨fun h48 => ⟨fun π => ?_, fun π => ?_⟩, fun π => ?_⟩⟩
    · have h := kcnf_pc_deg_lb F (by decide : 3 ≤ 3) hexp h48 π
      simpa using h
    · have h := kcnf_pcr_deg_lb F (by decide : 3 ≤ 3) hexp h48 π
      simpa using h
    · by_cases h48 : 48 ≤ r
      · have h := kcnf_pcr_size_lb F (by decide : 3 ≤ 3) hexp h48 π
        simpa using h
      · have hz : (r / 208 - 3) ^ 2 / (8 * n) = 0 := by
          have : r / 208 = 0 := Nat.div_eq_of_lt (by omega)
          rw [this]; simp
        rw [hz, Nat.pow_zero]
        exact π.one_le_size
  · have hga := random_3cnf_proof_complexity_grand_atlas hΔ hn
    refine ⟨hga.2.1, fun F_cnf hF F _ => ⟨(hga.2.2.1 F_cnf hF).2.2.2.2.1 F |>.2,
      fun h48 => ((hga.2.2.1 F_cnf hF).2.2.2.2.1 F).1 h48 |>.1⟩⟩

/-- **Subcritical `m ≤ n ^ (3 / 2 - ε)` `SoS` & `SA` Lower Bounds (`atserias_subcritical_sos_sa_3halves_lb`):**
applies `RandomSATProofComplexityAtlas.kcnf_fracBoundary_sos_sa_lb` to Module 2's
`atserias_subcritical_width_and_dll_3halves_lb`: for all `2 * p < q` and `Δ ^ q ≤ n ^ p`, outside
a `≤ (3 * d + 1) / y` fraction, `F ∈ goodSuperlinearKCNFs n 3 (Δ * n) R b d` is unsatisfiable and
forces **both `SoS` and `SA` degree `> D / 2 = Ω(n ^ Ω(ε))`** all the way up to **`m = n ^ (3/2 - ε)`**
(plus `2 ^ Ω(D ^ 2 / n)` `SoS` and `SA` size bounds below `n ^ (5/4 - ε)`). -/
theorem atserias_subcritical_sos_sa_3halves_lb {n Δ p q : Nat}
    (hq : 1 ≤ q) (hΔ8 : 8 ≤ Δ) (hpq : 2 * p < q) (hΔ_poly : Δ ^ q ≤ n ^ p)
    (hy_lo : max (max (expConcBase 3 ^ bkpsWidthParamD q) (max 3 2)) (bkpsDLLRootThreshold 3 q) ≤
      natRootFloor (3 * bkpsWidthParamB 3 p q) n) :
    let b := bkpsWidthParamB 3 p q
    let d := bkpsWidthParamD q
    let g := bkpsWidthGap 3 p q
    let y := natRootFloor (3 * b) n
    let R := y ^ (3 * g - 2)
    let D := ((d - 2 * b) * (R / 2)) / d - 6
    (Finset.univ \ goodSuperlinearKCNFs n 3 (Δ * n) R b d).card * y ≤
      (3 * d + 1) * Fintype.card (KCNF n 3 (Δ * n)) ∧
    ∀ F ∈ goodSuperlinearKCNFs n 3 (Δ * n) R b d,
      F.toCNF.Unsatisfiable ∧
      Nonempty (SoSPseudoExpectation D F.toCNF) ∧
      (∀ π : SoSProof F.toCNF, D < π.degree) ∧
      (4 ≤ D → ∀ π : SoSProof F.toCNF, 2 ^ (((D - 2) / 4) ^ 2 / (2 * (n + D))) ≤ π.monomialSize) ∧
      (∀ d' : Nat, 2 * d' ≤ D →
        Nonempty (SAPseudoExpectation d' F.toCNF) ∧
        (∀ π : SAProof F.toCNF, d' < π.degree) ∧
        (∀ k_sa : Nat, k_sa + 1 ≤ d' → ∀ π : SAProof F.toCNF,
          2 ^ ((d' - k_sa - 1) / ((2 * n + k_sa) / (k_sa + 1))) ≤ π.termCount ∧
          2 ^ ((d' - k_sa - 1) / ((2 * n + k_sa) / (k_sa + 1))) ≤ π.size)) := by
  intro b d g y R D
  obtain ⟨hbad, _, _⟩ := atserias_subcritical_width_and_dll_3halves_lb hq hΔ8 hpq hΔ_poly hy_lo
  refine ⟨hbad, fun F hF => ?_⟩
  classical
  simp only [goodSuperlinearKCNFs, Finset.mem_filter, Finset.mem_univ, true_and] at hF
  obtain ⟨_, hd1, _, h2b, _, _⟩ := bkpsWidthParams_spec (k := 3) (by decide) hq (by simpa using hpq)
  have hcNum : 1 ≤ d - 2 * b := by omega
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn' : n = 0 := by omega
    subst hn'
    have hy0 : natRootFloor (3 * b) 0 = 0 := by
      have hp := natRootFloor_pow_le (e := 3 * b) (n := 0) (by omega)
      by_contra hne
      have hpos : 0 < natRootFloor (3 * b) 0 := Nat.pos_of_ne_zero hne
      have := Nat.pow_pos hpos (n := 3 * b)
      omega
    have hthr : 1 ≤ max (max (expConcBase 3 ^ bkpsWidthParamD q) (max 3 2))
        (bkpsDLLRootThreshold 3 q) :=
      le_trans (by decide) (le_trans (le_max_right _ _) (le_max_left _ _))
    rw [hy0] at hy_lo
    omega
  have hsos := kcnf_fracBoundary_sos_sa_lb F hn_pos (by decide : 1 ≤ 3) hcNum hd1
    (by simpa using hF.2)
  exact ⟨hF.1, hsos⟩

/-- **Subcritical `Res(2)` and `Res(k)` Lower Bounds (`atserias_subcritical_res2_and_resK_lifted_lb`):**
packages three complementary `Res(2)` / `Res(k)` lower bounds:
1. **Unconditional `Res(k)` (including `Res(2)` at `k = 2`) on XOR-lifted subcritical random
   `3`-CNFs up to `m ≤ n ^ (3 / 2 - ε)`:** for any `F ∈ goodSuperlinearKCNFs n 3 (Δ * n) R b d`
   (`2 * p < q`) and constant XOR gadget size `K = 3 * b * (k ^ 2 + 1) + 2`, `liftXorCNF F.toCNF K`
   forces `Res(k)` symbol size `> 2 ^ (s - 1)` with `s = Ω(n ^ Ω(ε))`;
2. **Unconditional explicit `3`-CNF `Res(2)` lower bound** (`benSassonTseitin`);
3. **Conditional ABE bottleneck lower bound** (`abe_res2_bottleneck_lower_bound`) coupled with
   Module 2's subcritical `DAGRes` width bound under any counting-good restriction distribution. -/
theorem atserias_subcritical_res2_and_resK_lifted_lb {k n Δ p q : Nat}
    (_hk : 1 ≤ k) (hq : 1 ≤ q) (hΔ8 : 8 ≤ Δ) (hpq : 2 * p < q) (hΔ_poly : Δ ^ q ≤ n ^ p)
    (hy_lo : max (max (expConcBase 3 ^ bkpsWidthParamD q) (max 3 2)) (bkpsDLLRootThreshold 3 q) ≤
      natRootFloor (3 * bkpsWidthParamB 3 p q) n)
    (hy_lift : let b := bkpsWidthParamB 3 p q
      let E := k * k + 1
      let K := 3 * b * E + 2
      let R_sbi := natRootFloor E (natRootFloor (3 * b) n)
      2 ^ (3 * b) * (K + 1) < R_sbi ^ 2 ∧
      (3 * (K + 1) + 1) * (4 * q) ≤ R_sbi ∧
      (24 * q * sbiLiftConst k + 1) * (4 * q) ≤ R_sbi) :
    let b := bkpsWidthParamB 3 p q
    let d := bkpsWidthParamD q
    let g := bkpsWidthGap 3 p q
    let y := natRootFloor (3 * b) n
    let R := y ^ (3 * g - 2)
    let E := k * k + 1
    let K := 3 * b * E + 2
    let R_sbi := natRootFloor E y
    let s := R_sbi / (24 * q * sbiLiftConst k + 1)
    (∀ F ∈ goodSuperlinearKCNFs n 3 (Δ * n) R b d,
      1 ≤ s ∧
      ∀ π : ResKProof k (liftXorCNF F.toCNF K), 2 ^ (s - 1) < π.symbolSize) ∧
    (∃ N₁ : Nat, ∀ n' : Nat, N₁ ≤ n' →
      (benSassonTseitin n').Unsatisfiable ∧ (∀ c ∈ benSassonTseitin n', c.length ≤ 3) ∧
      ∀ π : Res2Proof (benSassonTseitin n'), 2 ^ (natRoot bsRootExp n' / 8) ≤ π.symbolSize) ∧
    (∀ (n' : Nat) (cnf : CNF n') (π : Res2Proof cnf) (ι : Type) [Fintype ι]
      (R_abe : ι → PartialRes n') (s_abe w_abe t_abe : Nat),
      (∀ φ, isKDNF 2 φ = true →
        cnt (fun i => ¬ AbeGood s_abe w_abe φ (R_abe i)) * 2 ^ t_abe ≤ Fintype.card ι) →
      0 < Fintype.card ι →
      (∀ i, ∀ δ : DAGResProof (applyResCNF (R_abe i) cnf),
        max (cnfWidth (applyResCNF (R_abe i) cnf)) (3 * (2 * s_abe + w_abe)) < δ.width) →
      2 ^ t_abe ≤ π.lineCount ∧ 2 ^ t_abe < π.symbolSize) := by
  intro b d g y R E K R_sbi s
  obtain ⟨_, hgood, _⟩ := atserias_subcritical_width_and_dll_3halves_lb hq hΔ8 hpq hΔ_poly hy_lo
  obtain ⟨hb1, _, hg1, _, _, _⟩ := bkpsWidthParams_spec (k := 3) (by decide) hq (by simpa using hpq)
  dsimp only at hy_lift
  obtain ⟨hR_sq, hR_w1, hR_s⟩ := hy_lift
  have hE_pos : 1 ≤ E := by dsimp only [E]; omega
  have h3b_pos : 1 ≤ 3 * b := by omega
  have hs_ge1 : 1 ≤ s := by
    apply Nat.div_pos _ (by omega)
    calc 24 * q * sbiLiftConst k + 1
        ≤ (24 * q * sbiLiftConst k + 1) * (4 * q) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ R_sbi := hR_s
  have hR_sbi_pos : 1 ≤ R_sbi := by
    have h4q : 1 ≤ 4 * q := by omega
    exact le_trans (Nat.mul_pos (by omega) h4q) hR_s
  have hy_pos : 1 ≤ y := le_trans (Nat.one_le_pow E R_sbi hR_sbi_pos) (natRootFloor_pow_le hE_pos)
  have hy_le_R : y ≤ R := by
    dsimp only [R]
    have hpow : 1 ≤ 3 * g - 2 := by omega
    calc y = y ^ 1 := (Nat.pow_one y).symm
      _ ≤ y ^ (3 * g - 2) := Nat.pow_le_pow_right hy_pos hpow
  have hR_div_ge : y / (4 * q) ≤ (g * R) / (4 * q) :=
    Nat.div_le_div_right (le_trans (Nat.le_mul_of_pos_left _ hg1) (Nat.mul_le_mul_left g hy_le_R))
  have hy_lt : y < (2 * R_sbi) ^ E := by
    have h1 := lt_succ_natRootFloor_pow (e := E) (n := y) hE_pos
    have h2 : R_sbi + 1 ≤ 2 * R_sbi := by omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_left h2 E)
  have hn_lt : n < (2 * R_sbi) ^ (3 * b * E) * 2 ^ (3 * b) := by
    have hny := lt_succ_natRootFloor_pow (e := 3 * b) (n := n) h3b_pos
    have hy1 : y + 1 ≤ 2 * (2 * R_sbi) ^ E := by omega
    have hpow := Nat.pow_le_pow_left hy1 (3 * b)
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm E (3 * b), Nat.mul_comm (2 ^ (3 * b))] at hpow
    exact lt_of_lt_of_le hny hpow
  have hbad_sbi : 2 * (n * (K + 1)) * 2 ^ K < (4 * R_sbi) ^ K := by
    have h4eq : (4 * R_sbi) ^ K = (2 * R_sbi) ^ K * 2 ^ K := by
      have : 4 * R_sbi = (2 * R_sbi) * 2 := by ring
      rw [this, Nat.mul_pow]
    rw [h4eq]
    refine Nat.mul_lt_mul_of_pos_right ?_ (Nat.two_pow_pos K)
    have hK_split : K = 3 * b * E + 2 := rfl
    have hR_pow_ge : (2 * R_sbi) ^ (3 * b * E) * (4 * R_sbi ^ 2) = (2 * R_sbi) ^ K := by
      rw [hK_split, Nat.pow_add]
      have : (2 * R_sbi) ^ 2 = 4 * R_sbi ^ 2 := by ring
      rw [this]
    rw [← hR_pow_ge]
    have hstep1 : 2 * (n * (K + 1)) < 2 * ((2 * R_sbi) ^ (3 * b * E) * 2 ^ (3 * b)) * (K + 1) := by
      have hpos : 0 < 2 * (K + 1) := by omega
      have : 2 * (n * (K + 1)) = n * (2 * (K + 1)) := by ring
      have h2 : 2 * ((2 * R_sbi) ^ (3 * b * E) * 2 ^ (3 * b)) * (K + 1) =
          ((2 * R_sbi) ^ (3 * b * E) * 2 ^ (3 * b)) * (2 * (K + 1)) := by ring
      rw [this, h2]
      exact Nat.mul_lt_mul_of_pos_right hn_lt hpos
    have hstep2 : 2 * ((2 * R_sbi) ^ (3 * b * E) * 2 ^ (3 * b)) * (K + 1) <
        (2 * R_sbi) ^ (3 * b * E) * (4 * R_sbi ^ 2) := by
      have hpos : 0 < (2 * R_sbi) ^ (3 * b * E) := Nat.pow_pos (by omega)
      have h2l : 2 * ((2 * R_sbi) ^ (3 * b * E) * 2 ^ (3 * b)) * (K + 1) =
          (2 * R_sbi) ^ (3 * b * E) * (2 * (2 ^ (3 * b) * (K + 1))) := by ring
      have hR2_pos : 0 < R_sbi ^ 2 := Nat.pow_pos hR_sbi_pos
      have hcmp : 2 * (2 ^ (3 * b) * (K + 1)) < 4 * R_sbi ^ 2 := by
        change 2 ^ (3 * b) * (K + 1) < R_sbi ^ 2 at hR_sq
        have h2mul := Nat.mul_lt_mul_of_pos_left hR_sq (by decide : 0 < 2)
        omega
      rw [h2l]
      exact Nat.mul_lt_mul_of_pos_left hcmp hpos
    exact lt_trans hstep1 hstep2
  have hw_gt_w1 : 3 * (K + 1) < (g * R) / (4 * q) := by
    have h1 : 3 * (K + 1) + 1 ≤ R_sbi / (4 * q) := (Nat.le_div_iff_mul_le (by omega)).mpr hR_w1
    have h2 : R_sbi ≤ y :=
      le_trans (Nat.le_self_pow (by omega : E ≠ 0) R_sbi) (natRootFloor_pow_le hE_pos)
    have h3 : R_sbi / (4 * q) ≤ y / (4 * q) := Nat.div_le_div_right h2
    omega
  have hw_ge_w2 : 3 * ((1 + k * (4 * R_sbi) ^ k) ^ k * (s + 1)) ≤ (g * R) / (4 * q) := by
    have hf := height_factor_le k R_sbi hR_sbi_pos
    have hs1_le_2s : s + 1 ≤ 2 * s := by omega
    have hmul_s : (s + 1) * (12 * q * sbiLiftConst k) ≤ R_sbi := by
      have h2m : (s + 1) * (12 * q * sbiLiftConst k) ≤ s * (24 * q * sbiLiftConst k + 1) := by
        calc (s + 1) * (12 * q * sbiLiftConst k)
            ≤ (2 * s) * (12 * q * sbiLiftConst k) := Nat.mul_le_mul_right _ hs1_le_2s
          _ = s * (24 * q * sbiLiftConst k) := by ring
          _ ≤ s * (24 * q * sbiLiftConst k + 1) := Nat.mul_le_mul_left s (by omega)
      exact le_trans h2m (Nat.div_mul_le_self R_sbi _)
    have hE_pow : R_sbi ^ (k * k) * R_sbi ≤ y := by
      have heq : R_sbi ^ (k * k) * R_sbi = R_sbi ^ E := by dsimp only [E]; rw [Nat.pow_succ]
      rw [heq]
      exact natRootFloor_pow_le hE_pos
    have h4q_mul : 3 * ((1 + k * (4 * R_sbi) ^ k) ^ k * (s + 1)) * (4 * q) ≤ y := by
      calc 3 * ((1 + k * (4 * R_sbi) ^ k) ^ k * (s + 1)) * (4 * q)
          ≤ 3 * ((sbiLiftConst k * R_sbi ^ (k * k)) * (s + 1)) * (4 * q) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hf))
        _ = R_sbi ^ (k * k) * ((s + 1) * (12 * q * sbiLiftConst k)) := by ring
        _ ≤ R_sbi ^ (k * k) * R_sbi := Nat.mul_le_mul_left _ hmul_s
        _ ≤ y := hE_pow
    have hdiv : 3 * ((1 + k * (4 * R_sbi) ^ k) ^ k * (s + 1)) ≤ y / (4 * q) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr h4q_mul
    exact le_trans hdiv hR_div_ge
  refine ⟨fun F hF => ⟨hs_ge1, fun π => ?_⟩, ?_, ?_⟩
  · obtain ⟨_, _, hdag_w, _, _, _⟩ := hgood F hF
    exact sbi_resK_liftXor_lb k K R_sbi s 3 ((g * R) / (4 * q)) F.toCNF hR_sbi_pos hs_ge1
      (fun C hC => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC
        rw [kclause3_toClause_eq]; simp)
      hdag_w hbad_sbi hw_gt_w1 hw_ge_w2 π
  · obtain ⟨⟨N₁, hbs⟩, _, _, _, _⟩ := res2_random_and_expander_summary
    exact ⟨N₁, fun n' hn' => ⟨(hbs n' hn').1, (hbs n' hn').2.1, (hbs n' hn').2.2.1⟩⟩
  · intro _ cnf π _ _ R_abe s_abe w_abe t_abe hcnt hne hwide
    exact abe_res2_bottleneck_lower_bound π R_abe s_abe w_abe t_abe hcnt hne hwide

/-! ## Section 3: Feige's Hypothesis, `SoundCNFRefuter`, & Proof-System Bridges -/

/-- Exact propositional formula embedding of a literal `l : Lit n`. -/
def litToFormula {n : Nat} (l : Lit n) : FiniteSearch.Formula n :=
  if l.sign then .var l.var else .neg (.var l.var)

/-- Negated literal formula `¬ litToFormula l`. -/
def litNegToFormula {n : Nat} (l : Lit n) : FiniteSearch.Formula n :=
  .neg (litToFormula l)

/-- Exact propositional formula embedding of a clause `c : Clause n` via binary De Morgan
disjunction `a ∨ b = ¬ (¬ a ∧ ¬ b)`. -/
def clauseToFormula {n : Nat} : Clause n → FiniteSearch.Formula n
  | [] => .falsum
  | l :: ls => .neg (.conj (.neg (litToFormula l)) (.neg (clauseToFormula ls)))

/-- Exact propositional formula embedding of a CNF `F : CNF n` as a nested conjunction. -/
def cnfToFormula {n : Nat} : CNF n → FiniteSearch.Formula n
  | [] => .neg .falsum
  | c :: cs => .conj (clauseToFormula c) (cnfToFormula cs)

/-- Evaluation of `litToFormula l` agrees identically with `Lit.eval l`. -/
@[simp] theorem litToFormula_eval {n : Nat} (l : Lit n) (a : Assignment n) :
    (litToFormula l).eval a = l.eval a := by
  cases l with
  | mk v s =>
      cases s <;> simp [litToFormula, Formula.eval, Lit.eval]

/-- Evaluation of `clauseToFormula c` agrees identically with `Clause.eval c`. -/
@[simp] theorem clauseToFormula_eval {n : Nat} (c : Clause n) (a : Assignment n) :
    (clauseToFormula c).eval a = c.eval a := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp [clauseToFormula, Formula.eval, ih, Clause.eval]

/-- Evaluation of `cnfToFormula F` agrees identically with `CNF.eval F`. -/
@[simp] theorem cnfToFormula_eval {n : Nat} (F : CNF n) (a : Assignment n) :
    (cnfToFormula F).eval a = F.eval a := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
      simp [cnfToFormula, Formula.eval, ih, CNF.eval]

/-- Exact `SATCertificate.coSatWord` equivalence for encoded CNFs:
`coSatWord (encodeFormula (cnfToFormula F)) = true ↔ F.Unsatisfiable`. -/
theorem coSatWord_encodeFormula_cnf_iff {n : Nat} (F : CNF n) :
    coSatWord (encodeFormula (cnfToFormula F)) = true ↔ F.Unsatisfiable := by
  have hsw : satWord (encodeFormula (cnfToFormula F)) = true ↔
      FiniteSearch.Satisfiable (cnfToFormula F) :=
    satWord_encodeFormula_iff (cnfToFormula F)
  constructor
  · intro hco a
    by_contra ha
    have ha_t : F.eval a = true := Bool.eq_true_of_not_eq_false ha
    have hsat : FiniteSearch.Satisfiable (cnfToFormula F) :=
      ⟨a, by simpa [cnfToFormula_eval] using ha_t⟩
    have hsw_t := hsw.mpr hsat
    simp [coSatWord, hsw_t] at hco
  · intro hunsat
    have hnsat : ¬ FiniteSearch.Satisfiable (cnfToFormula F) := by
      rintro ⟨a, ha⟩
      have hf : F.eval a = false := hunsat a
      rw [← cnfToFormula_eval] at hf
      rw [ha] at hf
      cases hf
    have hsw_f : satWord (encodeFormula (cnfToFormula F)) = false := by
      cases hs : satWord (encodeFormula (cnfToFormula F))
      · rfl
      · exact False.elim (hnsat (hsw.mp hs))
    simp [coSatWord, hsw_f]

private theorem encodeBody_litToFormula_length_le {n : Nat} (l : Lit n) :
    (encodeBody (litToFormula l)).length ≤ n + 7 := by
  dsimp only [litToFormula]
  have hv : l.var.val < n := l.var.isLt
  cases l.sign <;> simp [encodeBody, unary_length] <;> omega

private theorem encodeBody_clauseToFormula_length_le {n : Nat} (c : Clause n) :
    (encodeBody (clauseToFormula c)).length ≤ c.length * (n + 15) + 2 := by
  induction c with
  | nil => simp [clauseToFormula, encodeBody]
  | cons l ls ih =>
      have hl := encodeBody_litToFormula_length_le l
      simp only [clauseToFormula, encodeBody, List.length_append, List.length_cons,
        List.length_nil, List.length_map, Nat.add_mul, Nat.one_mul] at ih ⊢
      omega

/-- Polynomial bit-length upper bound for `encodeFormula (cnfToFormula F.toCNF)` on `KCNF n k m`. -/
theorem encodeFormula_kcnf_length_le {n k m : Nat} (F : KCNF n k m) :
    (encodeFormula (cnfToFormula F.toCNF)).length ≤
      n + 1 + m * (k * (n + 15) + 4) + 4 := by
  have hcnf : ∀ cs : CNF n, (∀ c ∈ cs, c.length ≤ k) →
      (encodeBody (cnfToFormula cs)).length ≤ cs.length * (k * (n + 15) + 4) + 4 := by
    intro cs hcs
    induction cs with
    | nil => simp [cnfToFormula, encodeBody]
    | cons c css ih =>
        have hc := encodeBody_clauseToFormula_length_le c
        have hck := hcs c List.mem_cons_self
        have hcl : c.length * (n + 15) ≤ k * (n + 15) := Nat.mul_le_mul_right _ hck
        have ih' := ih fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')
        simp only [cnfToFormula, encodeBody, List.length_append, List.length_cons,
          List.length_nil, Nat.add_mul, Nat.one_mul] at ih' ⊢
        omega
  have hF_len : F.toCNF.length = m := by simp [KCNF.toCNF]
  have hF_w : ∀ c ∈ F.toCNF, c.length ≤ k := by
    intro c hc
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
    simp [KClause.toClause]
  have hb := hcnf F.toCNF hF_w
  rw [hF_len] at hb
  simp only [encodeFormula, List.length_append, unary_length]
  omega

/-- Semantic soundness-plus-polytime `CNF` refuter interface (`SoundCNFRefuter`), capturing
heuristic polynomial-time algorithms that never falsely reject a satisfiable formula. -/
structure SoundCNFRefuter where
  refutes : ∀ {n : Nat}, CNF n → Bool
  wordDecider : Word → Bool
  wordDecider_inP : SATCertificate.InP wordDecider
  agrees : ∀ {n : Nat} (F : CNF n), wordDecider (encodeFormula (cnfToFormula F)) = refutes F
  sound : ∀ {n : Nat} (F : CNF n), refutes F = true → F.Unsatisfiable

/-- **Feige's Random `3`-SAT Hypothesis (`Feige3SATHypothesis m`):**
for clause-count schedule `m : Nat → Nat`, no polynomial-time sound refuter (`SoundCNFRefuter`)
succeeds on at least half of all `3`-CNFs in `KCNF n 3 (m n)` for all sufficiently large `n`. -/
def Feige3SATHypothesis (m : Nat → Nat) : Prop :=
  ∀ (R : SoundCNFRefuter) (N₀ : Nat), ∃ n : Nat, N₀ ≤ n ∧
    2 * ((Finset.univ : Finset (KCNF n 3 (m n))).filter fun F => R.refutes F.toCNF).card <
      Fintype.card (KCNF n 3 (m n))

/-- Physical `BinaryMachine` block refuter: runs `blk` on `[x]` in polynomial time `c * (|x| + 1)^k`,
routing to exit `1` when `refutes x = true` (preserving left stack `L`) and exit `0` cleanly
restoring `encodeFields [x]` when `refutes x = false`, with `coSatWord` soundness. -/
structure ClockedBlockRefuter where
  blk : Block 2
  len_pos : 0 < blk.len
  c : Nat
  k : Nat
  refutes : Word → Bool
  exec : ∀ {p : Program} {base : Nat} {exits : Fin 2 → Nat},
    Installed blk p base exits → ∀ (x : Word) (L : List Symbol) (M : Nat),
      ∃ t ≤ c * (x.length + 1) ^ k,
        if refutes x then
          ∃ R', Executes (step p) (base, L, none, encodeFields [x] ++ blanks M) t
            (exits 1, L, none, R')
        else
          ∃ M', Executes (step p) (base, L, none, encodeFields [x] ++ blanks M) t
            (exits 0, L, none, encodeFields [x] ++ blanks M')
  sound : ∀ x : Word, refutes x = true → coSatWord x = true

/-- Helper block unpacking `z = pairProof x pf` and running `R.blk` on `x` while preserving `[z]`,
exiting `1` on `unpackPairProof z = none` or `R.refutes x = true`, and restoring `[z]` on exit `0`
when `R.refutes x = false`. -/
def keepZRefuterBlock (R : ClockedBlockRefuter) : Block 2 :=
  unpackPairBlock.seq2
    (passJump 1)
    ((acrossFields2_irred 3 R.blk).seq2
      ((wipeFieldsIrred 1 3).seq (passJump 0))
      (passJump 1))

private theorem keepZRefuterBlock_len_pos (R : ClockedBlockRefuter) :
    0 < (keepZRefuterBlock R).len := by
  simp [keepZRefuterBlock, unpackPairBlock_len_pos]

private theorem keepZRefuterBlock_exec (R : ClockedBlockRefuter) {p : Program}
    {base : Nat} {exits : Fin 2 → Nat} (h : Installed (keepZRefuterBlock R) p base exits)
    (z : Word) :
    let ok0 : Bool :=
      match unpackPairProof z with
      | none => false
      | some (x, _) => !(R.refutes x)
    ∃ tf, tf + 3 ≤ (1010000 + R.c) * (z.length + 1) ^ max 3 R.k ∧
      (if ok0 then
        ∃ M', Executes (step p) (base, [], none, encodeFields [z] ++ blanks 0) tf
          (exits 0, [], none, encodeFields [z] ++ blanks M')
      else
        ∃ td, Executes (step p) (base, [], none, encodeFields [z] ++ blanks 0) tf
          (exits 1, td)) := by
  dsimp only
  set S := z.length + 10
  set k_eff := max 3 R.k
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS1 : 1 ≤ S := by omega
  have hN1 : 1 ≤ z.length + 1 := by omega
  have hk3 : (z.length + 1) ^ 3 ≤ (z.length + 1) ^ k_eff :=
    Nat.pow_le_pow_right hN1 (Nat.le_max_left 3 R.k)
  have hkR : (z.length + 1) ^ R.k ≤ (z.length + 1) ^ k_eff :=
    Nat.pow_le_pow_right hN1 (Nat.le_max_right 3 R.k)
  have hscale : 1005 * S ^ 3 ≤ 1010000 * (z.length + 1) ^ k_eff := by
    have hp := Nat.pow_le_pow_left (show S ≤ 10 * (z.length + 1) by dsimp only [S]; omega) 3
    rw [Nat.mul_pow] at hp
    have hm := Nat.mul_le_mul_left 1005 hp
    calc 1005 * S ^ 3 ≤ 1005 * (1000 * (z.length + 1) ^ 3) := by
          simpa using hm
      _ ≤ 1010000 * (z.length + 1) ^ 3 := by
          have : 1005 * (1000 * (z.length + 1) ^ 3) = 1005000 * (z.length + 1) ^ 3 := by ring
          omega
      _ ≤ 1010000 * (z.length + 1) ^ k_eff := Nat.mul_le_mul_left _ hk3
  have hS_sq : S ≤ S ^ 2 := Nat.le_self_pow (by decide) S
  have hS_cu : S ≤ S ^ 3 := le_trans hS_sq (Nat.pow_le_pow_right hS1 (by decide))
  have h1_cu : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS1
  unfold keepZRefuterBlock at h
  obtain ⟨iUnp, iP1a, iAfterUnp⟩ := h.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨iAcc, iWipeSeq, iP1b⟩ := iAfterUnp.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have hunp := unpackPairBlock_exec iUnp z 0
  rcases hu : unpackPairProof z with _ | ⟨x, pf⟩
  · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hunp ⊢
    obtain ⟨t1, RF1, ht1, e1⟩ := hunp
    change t1 ≤ 950 * S ^ 3 at ht1
    rw [exits2_zero, entry_of_pos (passJump_len_pos 1)] at e1
    have ht1' : t1 + 4 ≤ 1005 * S ^ 3 := by omega
    have hmul : (1010000 + R.c) * (z.length + 1) ^ k_eff =
        1010000 * (z.length + 1) ^ k_eff + R.c * (z.length + 1) ^ k_eff := Nat.add_mul _ _ _
    exact ⟨t1 + 1, by omega, _, execComp e1 (passJump_exec iP1a _)⟩
  · simp only [hu] at hunp ⊢
    obtain ⟨hz_eq, t1, M1, ht1, e1⟩ := hunp
    change t1 ≤ 950 * S ^ 3 at ht1
    have hx_z : x.length ≤ z.length := by rw [hz_eq]; simp; omega
    have hq_z : (x ++ pf).length ≤ z.length := by rw [hz_eq]; simp; omega
    have hxp : (x.length + 1) ^ R.k ≤ (z.length + 1) ^ k_eff :=
      le_trans (Nat.pow_le_pow_left (by omega) R.k) hkR
    rw [exits2_one, entry_of_pos (by simp [acrossFields2_irred_len_pos])] at e1
    set pre3 : List Word := [z, List.replicate x.length true, x ++ pf]
    have hfc_pre3 : fieldsCost pre3 ≤ 3 * S := by
      simp only [pre3, fieldsCost, List.length_replicate, S]; omega
    by_cases href : R.refutes x = true
    · simp only [href, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨t2, R2, ht2, _, e2⟩ := acrossFields2_irred_exec pre3 iAcc
        (L := []) (R := encodeFields [x] ++ blanks M1)
        (P := fun _ => True)
        (Bnd := R.c * (x.length + 1) ^ R.k)
        (ei := 1)
        (fun hiB => by
          have hb := R.exec hiB x (leftStack pre3 []) M1
          simp only [href, ↓reduceIte] at hb
          obtain ⟨tb, htb, R', hexb⟩ := hb
          exact ⟨tb, R', htb, trivial, hexb⟩)
      have he2_in : encodeFields pre3 ++ (encodeFields [x] ++ blanks M1) =
          encodeFields [z, List.replicate x.length true, x ++ pf, x] ++ blanks M1 := by
        rw [← List.append_assoc, ← encodeFields_append]; rfl
      rw [he2_in, exits2_one, entry_of_pos (passJump_len_pos 1)] at e2
      have ht2_b : t2 ≤ 10 * S ^ 3 + R.c * (z.length + 1) ^ k_eff := by
        have h2f : 2 * fieldsCost pre3 + 1 ≤ 10 * S ^ 3 := by omega
        have hRc : R.c * (x.length + 1) ^ R.k ≤ R.c * (z.length + 1) ^ k_eff :=
          Nat.mul_le_mul_left R.c hxp
        omega
      refine ⟨t1 + (t2 + 1), ?_, _, execComp e1 (execComp e2 (passJump_exec iP1b _))⟩
      rw [Nat.add_mul]
      omega
    · have href_f : R.refutes x = false := Bool.eq_false_iff.mpr href
      simp only [href_f, Bool.not_false, ↓reduceIte]
      obtain ⟨t2, R2, ht2, ⟨M2, rfl⟩, e2⟩ := acrossFields2_irred_exec pre3 iAcc
        (L := []) (R := encodeFields [x] ++ blanks M1)
        (P := fun R2 => ∃ M2, R2 = encodeFields [x] ++ blanks M2)
        (Bnd := R.c * (x.length + 1) ^ R.k)
        (ei := 0)
        (fun hiB => by
          have hb := R.exec hiB x (leftStack pre3 []) M1
          simp only [href_f, Bool.false_eq_true, ↓reduceIte] at hb
          obtain ⟨tb, htb, Mb, hexb⟩ := hb
          exact ⟨tb, _, htb, ⟨Mb, rfl⟩, hexb⟩)
      have he2_in : encodeFields pre3 ++ (encodeFields [x] ++ blanks M1) =
          encodeFields [z, List.replicate x.length true, x ++ pf, x] ++ blanks M1 := by
        rw [← List.append_assoc, ← encodeFields_append]; rfl
      have he2_out : encodeFields pre3 ++ (encodeFields [x] ++ blanks M2) =
          encodeFields [z, List.replicate x.length true, x ++ pf, x] ++ blanks M2 := by
        rw [← List.append_assoc, ← encodeFields_append]; rfl
      rw [he2_in, he2_out, exits2_zero, entry_of_pos (Nat.add_pos_left (wipeFieldsIrred_len_pos 1 3) _)] at e2
      obtain ⟨tw, Mw, htw, ew⟩ :=
        wipeFieldsIrred_exec [z] [List.replicate x.length true, x ++ pf, x] rfl rfl
          (iWipeSeq.seq_left (Or.inl (by decide))) [] M2
      rw [exits1_app, entry_of_pos (passJump_len_pos 0)] at ew
      simp only [List.cons_append, List.nil_append] at ew
      have ep := passJump_exec iWipeSeq.seq_right ([], none, encodeFields [z] ++ blanks Mw)
      have htw_b : tw + 1 ≤ 40 * S := by
        simp only [fieldsCost, List.length_replicate, S] at htw ⊢; omega
      have htw3 : tw + 1 ≤ 40 * S ^ 3 := le_trans htw_b (Nat.mul_le_mul_left 40 hS_cu)
      have ht2_b : t2 ≤ 10 * S ^ 3 + R.c * (z.length + 1) ^ k_eff := by
        have h2f : 2 * fieldsCost pre3 + 1 ≤ 10 * S ^ 3 := by omega
        have hRc : R.c * (x.length + 1) ^ R.k ≤ R.c * (z.length + 1) ^ k_eff :=
          Nat.mul_le_mul_left R.c hxp
        omega
      refine ⟨t1 + (t2 + (tw + 1)), ?_, Mw, execComp e1 (execComp e2 (execComp ew ep))⟩
      have hsum : t1 + (t2 + (tw + 1)) + 3 ≤ 1005 * S ^ 3 + R.c * (z.length + 1) ^ k_eff := by
        omega
      rw [Nat.add_mul]
      omega

private theorem eval_augmentWithBlockRefuter (R : ClockedBlockRefuter) (V : CookReckhowVerifier)
    (z : Word) :
    let inner := branchPreprocessProgramBool (keepZRefuterBlock R) V.prog true
    let c_in := (1010000 + R.c) + V.c
    let k_in := max 3 (max R.k V.k)
    let prog := branchPreprocessProgramBool unpackPairOnlyKeepZBlock inner false
    let c_v := 2000000 + c_in
    evaluate prog z (c_v * (z.length + 1) ^ k_in) =
      some (match unpackPairProof z with
        | none => false
        | some (x, _) =>
            if R.refutes x then true
            else (evaluate V.prog z (V.c * (z.length + 1) ^ V.k) == some true)) := by
  dsimp only
  set inner := branchPreprocessProgramBool (keepZRefuterBlock R) V.prog true
  set c_in := (1010000 + R.c) + V.c
  set k_in := max 3 (max R.k V.k)
  set prog := branchPreprocessProgramBool unpackPairOnlyKeepZBlock inner false
  set c_v := 2000000 + c_in
  set N := z.length + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have h3_kin : N ^ 3 ≤ N ^ k_in := Nat.pow_le_pow_right hN1 (Nat.le_max_left 3 _)
  have hR_kin : N ^ max 3 R.k ≤ N ^ k_in := by
    apply Nat.pow_le_pow_right hN1
    dsimp only [k_in]; omega
  have hV_kin : N ^ V.k ≤ N ^ k_in := by
    apply Nat.pow_le_pow_right hN1
    dsimp only [k_in]; omega
  have hcap_in : (1010000 + R.c) * N ^ max 3 R.k + V.c * N ^ V.k ≤ c_in * N ^ k_in := by
    have heq : c_in * N ^ k_in = (1010000 + R.c) * N ^ k_in + V.c * N ^ k_in := Nat.add_mul _ _ _
    have h1 := Nat.mul_le_mul_left (1010000 + R.c) hR_kin
    have h2 := Nat.mul_le_mul_left V.c hV_kin
    omega
  have hcap_v : 2000000 * N ^ 3 + c_in * N ^ k_in ≤ c_v * N ^ k_in := by
    have heq : c_v * N ^ k_in = 2000000 * N ^ k_in + c_in * N ^ k_in := Nat.add_mul _ _ _
    have h1 := Nat.mul_le_mul_left 2000000 h3_kin
    omega
  have eval_inner : ∀ {x pf : Word}, unpackPairProof z = some (x, pf) →
      evaluate inner z (c_in * N ^ k_in) =
        some (if R.refutes x then true
          else (evaluate V.prog z (V.c * N ^ V.k) == some true)) := by
    intro x pf hu
    cases href : R.refutes x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨b, hb⟩ := V.total z
      have hb_eq : (evaluate V.prog z (V.c * N ^ V.k) == some true) = b := by
        dsimp only [N]; rw [hb]; cases b <;> rfl
      rw [hb_eq]
      exact branchPreprocessBool_exit0 (keepZRefuterBlock_len_pos R) V.prog true
        (x := z) (y := z) (t₁ := V.c * N ^ V.k) (fuel := c_in * N ^ k_in)
        (fun hi => by
          have hrun := keepZRefuterBlock_exec R hi z
          simp only [hu, href, Bool.not_false, ↓reduceIte] at hrun
          obtain ⟨tf, htf, M', hexf⟩ := hrun
          dsimp only [N] at hcap_in ⊢
          exact ⟨tf, M', by omega, hexf⟩)
        hb
    · simp only [↓reduceIte]
      exact branchPreprocessBool_exit1 (keepZRefuterBlock_len_pos R) V.prog true
        (x := z) (fuel := c_in * N ^ k_in)
        (fun hi => by
          have hrun := keepZRefuterBlock_exec R hi z
          simp only [hu, href, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
          obtain ⟨tf, htf, td, hexf⟩ := hrun
          dsimp only [N] at hcap_in ⊢
          exact ⟨tf, td, by omega, hexf⟩)
  rcases hu : unpackPairProof z with _ | ⟨x, pf⟩
  · exact branchPreprocessBool_exit1 unpackPairOnlyKeepZBlock_len_pos inner false
      (x := z) (fuel := c_v * N ^ k_in)
      (fun hi => by
        have hrun := unpackPairOnlyKeepZBlock_exec hi z
        simp only [hu] at hrun
        obtain ⟨tf, htf, td, hexf⟩ := hrun
        exact ⟨tf, td, by dsimp only [N] at hcap_v ⊢; omega, hexf⟩)
  · exact branchPreprocessBool_exit0 unpackPairOnlyKeepZBlock_len_pos inner false
      (x := z) (y := z) (t₁ := c_in * N ^ k_in) (fuel := c_v * N ^ k_in)
      (fun hi => by
        have hrun := unpackPairOnlyKeepZBlock_exec hi z
        simp only [hu] at hrun
        obtain ⟨tf, htf, M', hexf⟩ := hrun
        exact ⟨tf, M', by dsimp only [N] at hcap_v ⊢; omega, hexf⟩)
      (eval_inner hu)

/-- **Refuter-to-Proof-System Compilation (`augmentWithBlockRefuter`):**
given any sound polynomial-time block refuter `R : ClockedBlockRefuter` and any fallback
`CookReckhowVerifier V`, builds a sound and complete **`CookReckhowVerifier`** accepting `(x, pf)`
whenever `R.refutes x = true` (requiring `O(1)` empty proof `pf = []`) or `V.accepts x pf = true`. -/
def augmentWithBlockRefuter (R : ClockedBlockRefuter) (V : CookReckhowVerifier) :
    CookReckhowVerifier where
  prog := branchPreprocessProgramBool unpackPairOnlyKeepZBlock
    (branchPreprocessProgramBool (keepZRefuterBlock R) V.prog true) false
  c := 2000000 + ((1010000 + R.c) + V.c)
  k := max 3 (max R.k V.k)
  total := fun z => ⟨_, eval_augmentWithBlockRefuter R V z⟩
  sound := fun x pf hacc => by
    simp only [eval_augmentWithBlockRefuter R V (pairProof x pf), unpackPairProof_pairProof] at hacc
    cases href : R.refutes x
    · simp only [href, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, beq_iff_eq] at hacc
      exact V.sound x pf hacc
    · exact R.sound x href
  complete := fun x hx => by
    cases href : R.refutes x
    · obtain ⟨pf, hpf⟩ := V.complete x hx
      refine ⟨pf, ?_⟩
      simp only [eval_augmentWithBlockRefuter R V (pairProof x pf), unpackPairProof_pairProof,
        href, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, beq_iff_eq]
      exact hpf
    · refine ⟨[], ?_⟩
      simp only [eval_augmentWithBlockRefuter R V (pairProof x []), unpackPairProof_pairProof,
        href, ↓reduceIte]

/-- **Exact Acceptance & `O(1)` Short-Proof Theorem (`augmentWithBlockRefuter_accepts`):**
`(augmentWithBlockRefuter R V).accepts x [] = true` whenever `R.refutes x = true`. -/
theorem augmentWithBlockRefuter_accepts (R : ClockedBlockRefuter) (V : CookReckhowVerifier)
    (x pf : Word) :
    (augmentWithBlockRefuter R V).accepts x pf = (R.refutes x || V.accepts x pf) := by
  dsimp only [ClockedVerifierFor.accepts, augmentWithBlockRefuter]
  simp only [eval_augmentWithBlockRefuter R V (pairProof x pf), unpackPairProof_pairProof]
  cases href : R.refutes x <;> simp [href, ClockedVerifierFor.accepts]

/-- **Atserias Proof-System ↔ Refuter Optimality Bridge (`atserias_optimal_proofSystem_captures_refuter`):**
1. If `U : CookReckhowVerifier` satisfies `optimalSimulates U (augmentWithBlockRefuter R truthTableVerifier)`
   (in particular if `IsOptimalProofSystem U`), then every `x` refuted by `R` admits a polynomial-size
   `U`-proof (`π.length ≤ c * (x.length + 1) ^ k`).
2. Contrapositively (`atserias_proof_lb_rules_out_refuters`), any superpolynomial proof-size lower
   bound for `U` across a fraction `> 1 / 2` of `KCNF n 3 m` rules out any `ClockedBlockRefuter`
   simulated by `U` refuting `≥ 1 / 2` of those formulas! -/
theorem atserias_optimal_proofSystem_captures_refuter {U : CookReckhowVerifier}
    (R : ClockedBlockRefuter)
    (hsim : optimalSimulates U (augmentWithBlockRefuter R truthTableVerifier)) :
    ∃ c k : Nat, ∀ x : Word, R.refutes x = true →
      ∃ π : Word, π.length ≤ c * (x.length + 1) ^ k ∧ U.accepts x π = true := by
  obtain ⟨c, k, hU⟩ := hsim
  refine ⟨c, k, fun x hx => ?_⟩
  have hacc : (augmentWithBlockRefuter R truthTableVerifier).accepts x [] = true := by
    simp [augmentWithBlockRefuter_accepts, hx]
  obtain ⟨π, hlen, hUacc⟩ := hU x [] hacc
  simp only [List.length_nil, Nat.add_zero] at hlen
  exact ⟨π, hlen, hUacc⟩

/-- Contrapositive form of `atserias_optimal_proofSystem_captures_refuter`: if `U` is optimal
(`IsOptimalProofSystem U`) and a fraction `> 1 / 2` of `KCNF n 3 m` formulas force `U`-proofs
longer than `c * (len + 1) ^ k`, then `R` refutes strictly fewer than half of `KCNF n 3 m`. -/
theorem atserias_proof_lb_rules_out_refuters {U : CookReckhowVerifier}
    (hOpt : IsOptimalProofSystem U) (R : ClockedBlockRefuter) :
    ∃ c k : Nat, ∀ {n m : Nat},
      let bad : Finset (KCNF n 3 m) := (Finset.univ : Finset (KCNF n 3 m)).filter fun F =>
        ∀ π : Word, U.accepts (encodeFormula (cnfToFormula F.toCNF)) π = true →
          c * ((encodeFormula (cnfToFormula F.toCNF)).length + 1) ^ k < π.length
      Fintype.card (KCNF n 3 m) < 2 * bad.card →
      2 * ((Finset.univ : Finset (KCNF n 3 m)).filter fun F =>
        R.refutes (encodeFormula (cnfToFormula F.toCNF))).card <
        Fintype.card (KCNF n 3 m) := by
  obtain ⟨c, k, hcap⟩ := atserias_optimal_proofSystem_captures_refuter R
    (hOpt (augmentWithBlockRefuter R truthTableVerifier))
  refine ⟨c, k, ?_⟩
  intro n m bad hbad
  let goodR := (Finset.univ : Finset (KCNF n 3 m)).filter fun F =>
    R.refutes (encodeFormula (cnfToFormula F.toCNF))
  have hdisj : Disjoint bad goodR := by
    rw [Finset.disjoint_left]
    intro F hFbad hFgood
    have h1 := (Finset.mem_filter.mp hFbad).2
    have h2 : R.refutes (encodeFormula (cnfToFormula F.toCNF)) = true :=
      (Finset.mem_filter.mp hFgood).2
    obtain ⟨π, hlen, hacc⟩ := hcap (encodeFormula (cnfToFormula F.toCNF)) h2
    have hlt := h1 π hacc
    omega
  have hunion : bad.card + goodR.card ≤ Fintype.card (KCNF n 3 m) := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  dsimp only [goodR] at hunion
  omega

/-- Direct `BinaryMachine` helper unpacking `pairProof x pf` onto a single-field tape `[x]`,
exiting `1` if `unpackPairProof z = none` and `0` with `[x]` otherwise. -/
def unpackExtractXBlock : Block 2 :=
  unpackPairBlock.seq2
    (passJump 1)
    ((dropPrefixFields 3).seq (passJump 0))

/-- Any arbitrary `SATCertificate.InP refutes` sound refuter compiles directly via
`unpackExtractXBlock` into a polynomial-time `BinaryMachine` verifier accepting `(x, pf)` iff
`refutes x = true` (`pf = []` always works), sound for `coSatWord`. -/
theorem atserias_inP_sound_refuter_verifier {refutes : Word → Bool}
    (hinP : SATCertificate.InP refutes)
    (hsound : ∀ x : Word, refutes x = true → coSatWord x = true) :
    ∃ (prog : Program) (c k : Nat),
      (∀ z : Word, evaluate prog z (c * (z.length + 1) ^ k) =
        some (match unpackPairProof z with | none => false | some (x, _) => refutes x)) ∧
      (∀ x pf : Word,
        evaluate prog (pairProof x pf) (c * ((pairProof x pf).length + 1) ^ k) = some true →
          coSatWord x = true) ∧
      (∀ x : Word, refutes x = true →
        evaluate prog (pairProof x []) (c * ((pairProof x []).length + 1) ^ k) = some true) := by
  obtain ⟨pR, cR, kR, hpR⟩ := hinP
  let prog := branchPreprocessProgramBool unpackExtractXBlock pR false
  let c := 12000000 + cR
  let k := max 3 kR
  have hpos : 0 < unpackExtractXBlock.len := by simp [unpackExtractXBlock, unpackPairBlock_len_pos]
  have heval : ∀ z : Word, evaluate prog z (c * (z.length + 1) ^ k) =
      some (match unpackPairProof z with | none => false | some (x, _) => refutes x) := by
    intro z
    set S := z.length + 10
    have hS10 : 10 ≤ S := by dsimp only [S]; omega
    have hS1 : 1 ≤ S := by omega
    have hN1 : 1 ≤ z.length + 1 := by omega
    have hk3 : (z.length + 1) ^ 3 ≤ (z.length + 1) ^ k :=
      Nat.pow_le_pow_right hN1 (Nat.le_max_left 3 kR)
    have hkr : (z.length + 1) ^ kR ≤ (z.length + 1) ^ k :=
      Nat.pow_le_pow_right hN1 (Nat.le_max_right 3 kR)
    have hinst_spec : ∀ {exB : Fin 2 → Nat}, Installed unpackExtractXBlock prog 1 exB →
        match unpackPairProof z with
        | none => ∃ tf td, tf + 3 ≤ 12000000 * (z.length + 1) ^ 3 ∧
            Executes (step prog) (1, [], none, encodeFields [z] ++ blanks 0) tf (exB 1, td)
        | some (x, _) => ∃ tf M', tf + 2 + cR * (x.length + 1) ^ kR ≤ c * (z.length + 1) ^ k ∧
            x.length ≤ z.length ∧
            Executes (step prog) (1, [], none, encodeFields [z] ++ blanks 0) tf
              (exB 0, [], none, encodeFields [x] ++ blanks M') := by
      intro exB h
      unfold unpackExtractXBlock at h
      obtain ⟨iUnp, iP1, iDropSeq⟩ := h.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
      have hunp := unpackPairBlock_exec iUnp z 0
      rcases hu : unpackPairProof z with _ | ⟨x, pf⟩
      · simp only [hu] at hunp ⊢
        obtain ⟨t1, RF1, ht1, e1⟩ := hunp
        change t1 ≤ 950 * S ^ 3 at ht1
        rw [exits2_zero, entry_of_pos (passJump_len_pos 1)] at e1
        have hp3 := Nat.pow_le_pow_left (show S ≤ 10 * (z.length + 1) by dsimp only [S]; omega) 3
        rw [Nat.mul_pow] at hp3
        have h1000 : 1000 * S ^ 3 ≤ 12000000 * (z.length + 1) ^ 3 := by
          have : 1000 * (1000 * (z.length + 1) ^ 3) = 1000000 * (z.length + 1) ^ 3 := by ring
          nlinarith
        exact ⟨t1 + 1, ([], none, RF1), by
          have h1S : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS1
          omega, execComp e1 (passJump_exec iP1 _)⟩
      · simp only [hu] at hunp ⊢
        obtain ⟨hz_eq, t1, M1, ht1, e1⟩ := hunp
        change t1 ≤ 950 * S ^ 3 at ht1
        have hx_z : x.length ≤ z.length := by rw [hz_eq]; simp; omega
        have hq_z : (x ++ pf).length ≤ z.length := by rw [hz_eq]; simp; omega
        rw [exits2_one, entry_of_pos (Nat.add_pos_left (dropPrefixFields_len_pos 3) _)] at e1
        set pre3 : List Word := [z, List.replicate x.length true, x ++ pf]
        have hlen3 : pre3.length = 3 := rfl
        have hdrop := dropPrefixFields_exec 3 pre3 hlen3 x
          (iDropSeq.seq_left (Or.inl (by decide))) M1
        have he_in : encodeFields (pre3 ++ [x]) ++ blanks M1 =
            encodeFields [z, List.replicate x.length true, x ++ pf, x] ++ blanks M1 := rfl
        rw [he_in] at hdrop
        obtain ⟨t2, M2, ht2, e2⟩ := hdrop
        rw [exits1_app, entry_of_pos (passJump_len_pos 0)] at e2
        have ep := passJump_exec iDropSeq.seq_right ([], none, encodeFields [x] ++ blanks M2)
        have hfc : fieldsCost pre3 + x.length + 10 ≤ 4 * S := by
          simp only [pre3, fieldsCost, List.length_replicate, S]; omega
        have hS4 : (fieldsCost pre3 + x.length + 10) ^ 3 ≤ 64 * S ^ 3 := by
          have := Nat.pow_le_pow_left hfc 3
          have hr : (4 * S) ^ 3 = 64 * S ^ 3 := by ring
          omega
        have hp3 := Nat.pow_le_pow_left (show S ≤ 10 * (z.length + 1) by dsimp only [S]; omega) 3
        rw [Nat.mul_pow] at hp3
        have ht12 : t1 + (t2 + 1) + 2 ≤ 12000000 * (z.length + 1) ^ k := by
          have : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS1
          have h4k : 4000 * S ^ 3 ≤ 12000000 * (z.length + 1) ^ 3 := by nlinarith
          have : 4000 * S ^ 3 ≤ 12000000 * (z.length + 1) ^ k :=
            le_trans h4k (Nat.mul_le_mul_left _ hk3)
          omega
        have hcR : cR * (x.length + 1) ^ kR ≤ cR * (z.length + 1) ^ k :=
          Nat.mul_le_mul_left cR (le_trans (Nat.pow_le_pow_left (by omega) kR) hkr)
        refine ⟨t1 + (t2 + 1), M2, ?_, hx_z, execComp e1 (execComp e2 ep)⟩
        dsimp only [c]; rw [Nat.add_mul]; omega
    rcases hu : unpackPairProof z with _ | ⟨x, pf⟩
    · exact branchPreprocessBool_exit1 hpos pR false (x := z) (fuel := c * (z.length + 1) ^ k)
        (fun hi => by
          have hs := hinst_spec hi
          simp only [hu] at hs
          obtain ⟨tf, td, htf, hex⟩ := hs
          have h12 : 12000000 * (z.length + 1) ^ 3 ≤ c * (z.length + 1) ^ k := by
            dsimp only [c]; rw [Nat.add_mul]
            exact le_trans (Nat.mul_le_mul_left _ hk3) (Nat.le_add_right _ _)
          exact ⟨tf, td, by omega, hex⟩)
    · exact branchPreprocessBool_exit0 hpos pR false (x := z) (y := x)
        (t₁ := cR * (x.length + 1) ^ kR) (fuel := c * (z.length + 1) ^ k)
        (fun hi => by
          have hs := hinst_spec hi
          simp only [hu] at hs
          obtain ⟨tf, M', htf, _, hex⟩ := hs
          exact ⟨tf, M', htf, hex⟩)
        (hpR x)
  refine ⟨prog, c, k, heval, fun x pf hacc => ?_, fun x hx => ?_⟩
  · simp only [heval (pairProof x pf), unpackPairProof_pairProof, Option.some.injEq] at hacc
    exact hsound x hacc
  · simp only [heval (pairProof x []), unpackPairProof_pairProof, hx]

end PNP.AtseriasPolynomialRefutationThreshold

