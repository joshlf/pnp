/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ItsyksonO24SymbolicSATModelCore
import PNP.ItsyksonO24OneNBPLiftingCore
import PNP.ItsyksonO24BPHPReorderingLBTheorem
import PNP.DM02KnowledgeCompilationMapCore

/-!
# Itsykson–Ovcharov (SAT 2024) Symbolic SAT & `BPHP` Lower-Bound Atlas

Zero-Mathlib-import consolidation atlas for Sections 2–4 of Dmitry Itsykson and Sergei Ovcharov,
*"On Limits of Symbolic Approach to SAT Solving"* (*SAT 2024*, LIPIcs Vol. 305, Art. 19,
pp. 19:1–19:22, `doi:10.4230/LIPIcs.SAT.2024.19`), assembling:
1. Knowledge-compilation bridges to `PNP.DM02KnowledgeCompilationMapCore.obddLang` and
   `PNP.Colnet24TopDownDecisionDNNFCore.conditionCNF`.
2. Four concrete boundary and counterexample witnesses verifying model tightness:
   unordered vs. ordered `BPHP` strict-subset satisfiability, `Theorem 15` floor-vs-ceiling parity,
   non-read-once failure of `Lemma 2`, and sink-inclusive `1-NBP` clause tightness.
3. Four bundled suites (`SymbolicSATModelSuite`, `OneNBPLiftingSuite`, `BPHPReorderingLBSuite`,
   `CompilationAndBoundarySuite`) unified by the master theorem `itsyksonO24_symbolic_sat_atlas`.
-/

set_option autoImplicit false

namespace PNP.ItsyksonO24SymbolicSATAtlas

open PNP.DM02KnowledgeCompilationMapCore
open PNP.Bryant86OBDDCore
open PNP.Bryant86CanonicityAndApplyCore
open PNP.Colnet24TopDownDecisionDNNFCore
open PNP.ItsyksonO24SymbolicSATModelCore
open PNP.ItsyksonO24OneNBPLiftingCore
open PNP.ItsyksonO24BPHPReorderingLBTheorem

/-! ## Section 1: Knowledge-Compilation & Syntactic-Conditioning Bridges -/

/-- Every diagram recorded along an `OBDD(∧, ∃, reordering)` execution track is valid in
`DM02KnowledgeCompilationMapCore.obddLang` with identical size measure. -/
theorem obddTrack_obddLang_valid {n : Nat} {φ : CNF n} (T : OBDDTrack φ)
    {G : OBDDWithOrder n} (hG : G ∈ T.diagrams) :
    obddLang.valid G ∧ obddLang.size G = G.bdd.size := by
  rcases List.mem_map.mp hG with ⟨st, hst, rfl⟩
  exact ⟨(obddExec_invariant T.exec st hst).1, rfl⟩

/-- `DM02.obddLang` bridge for `Theorem 21` at exponent `1/5` (`l ≥ 65`): every execution track on
`bphpCNF l` contains a valid `obddLang` diagram of size at least `2 ^ (2 ^ (l / 5) / (100 * l))`. -/
theorem theorem21_obddLang_lb_1_5 {l : Nat} (hl : 65 ≤ l) (track : OBDDTrack (bphpCNF l)) :
    ∃ G ∈ track.diagrams,
      obddLang.valid G ∧ 2 ^ (2 ^ (l / 5) / (100 * l)) ≤ obddLang.size G := by
  rcases theorem21_bphp_reordering_lb_1_5 hl track with ⟨G, hG, hsz⟩
  exact ⟨G, hG, (obddTrack_obddLang_valid track hG).1, hsz⟩

/-- `DM02.obddLang` bridge for `Theorem 21` at exponent `11/50` (`l ≥ 60`): every execution track
on `bphpCNF l` contains a valid `obddLang` diagram of size at least
`2 ^ (2 ^ ((11 * l) / 50) / (100 * l))`. -/
theorem theorem21_obddLang_lb_11_50 {l : Nat} (hl : 60 ≤ l) (track : OBDDTrack (bphpCNF l)) :
    ∃ G ∈ track.diagrams,
      obddLang.valid G ∧ 2 ^ (2 ^ ((11 * l) / 50) / (100 * l)) ≤ obddLang.size G := by
  rcases theorem21_bphp_reordering_lb_11_50 hl track with ⟨G, hG, hsz⟩
  exact ⟨G, hG, (obddTrack_obddLang_valid track hG).1, hsz⟩

/-- `Colnet24.conditionCNF` separating-family bridge: any `WellOrdered π G` OBDD computing `F : CNF n`
has size at least the cardinality of any separating family for the syntactically conditioned formula
`conditionCNF F σ` across cut `k ≤ n`. -/
theorem obdd_size_ge_of_conditioned_cnf_separating {n k : Nat} {π : Equiv.Perm (Fin n)}
    {G : OBDD n} (hwo : WellOrdered π G) (hk : k ≤ n) (F : CNF n)
    (heval : ∀ x, evalOBDD G x = evalCNF F x) (σ : PartialAssign n)
    {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : ι → (Fin k → Bool))
    (hsep : ∀ a b : ι, a ≠ b →
      ∃ x : Fin n → Bool,
        evalCNF (conditionCNF F σ) (patchPrefix π k (ρ a) x) ≠
        evalCNF (conditionCNF F σ) (patchPrefix π k (ρ b) x)) :
    Fintype.card ι ≤ G.size :=
  obdd_size_ge_of_restricted_separating_family hwo hk σ ρ fun a b hab =>
    let ⟨x, hx⟩ := hsep a b hab
    ⟨x, by simpa only [heval, ← evalCNF_conditionCNF F σ] using hx⟩

/-- `Colnet24.conditionCNF` bridge for existential CNF formulas: conditioning `φ.matrix` by a
partial assignment `σ` disjoint from `φ.quantified` commutes with `evalExistsCNF`. -/
theorem existsCNF_conditioned_eval {n : Nat} (φ : ExistsCNF n) (σ : PartialAssign n)
    (hdisj : ∀ v ∈ φ.quantified, σ v = none) (x : Fin n → Bool) :
    evalExistsCNF ⟨φ.quantified, conditionCNF φ.matrix σ⟩ x = evalExistsCNF φ (σ.apply x) := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [evalExistsCNF, existSet_eq_true_iff, evalCNF_conditionCNF]
  constructor
  · rintro ⟨w, hag, hw⟩
    refine ⟨σ.apply w, fun v hv => ?_, hw⟩
    simp only [PartialAssign.apply]
    cases hσ : σ v with
    | none => exact hag v hv
    | some b => rfl
  · rintro ⟨w', hag, hw'⟩
    refine ⟨fun v => if v ∈ φ.quantified then w' v else x v, fun v hv => by simp [hv], ?_⟩
    have heq : σ.apply (fun v => if v ∈ φ.quantified then w' v else x v) = w' := funext fun v => by
      by_cases hv : v ∈ φ.quantified
      · simp [PartialAssign.apply, hdisj v hv, hv]
      · simp only [PartialAssign.apply, hv, ↓reduceIte]
        have h1 := hag v hv
        simp only [PartialAssign.apply] at h1
        exact h1.symm
    rwa [heq]

/-! ## Section 2: Concrete Boundary & Counterexample Witnesses -/

/-- Ordered-pair `BPHP` (`i ≠ j`) with a single clause removed remains unsatisfiable at `l = 2`,
whereas unordered `bphpCNF 2` with the same clause removed is satisfiable. -/
theorem ordered_bphp_duplicate_unsat_witness :
    let a0 : Fin 2 → Bool := fun _ => false
    let c0 := bphpClause 2 0 1 a0
    let c0_rev := bphpClause 2 1 0 a0
    let orderedBPHP2 : CNF (bphpNumVars 2) :=
      bphpCNF 2 ++ (bphpCNF 2).map (fun _ => c0_rev)
    (¬ IsSat (orderedBPHP2.erase c0)) ∧ IsSat ((bphpCNF 2).erase c0) := by
  intro a0 c0 c0_rev orderedBPHP2
  constructor
  · rintro ⟨x, hx⟩; apply bphpCNF_unsat 2; refine ⟨x, ?_⟩
    simp only [evalCNF, List.all_eq_true] at hx ⊢; intro c hc
    by_cases hEq : c = c0
    · subst hEq
      have hrev_mem : c0_rev ∈ orderedBPHP2.erase c0 := by
        have hne : c0_rev ≠ c0 := fun h => by
          have := (bphpClause_injective (l := 2) (by omega) h).1; simp at this
        have hmem_r : c0_rev ∈ (bphpCNF 2).map (fun _ => c0_rev) :=
          List.mem_map.mpr ⟨c0, (mem_bphpCNF c0).mpr ⟨0, 1, a0, by decide, rfl⟩, rfl⟩
        exact (List.mem_erase_of_ne (l := orderedBPHP2) hne).mpr (List.mem_append_right _ hmem_r)
      have hrev := (evalClause_bphpClause 2 1 0 a0 x).mp (hx c0_rev hrev_mem)
      exact (evalClause_bphpClause 2 0 1 a0 x).mpr hrev.symm
    · exact hx c ((List.mem_erase_of_ne hEq).mpr (List.mem_append_left _ hc))
  · exact bphpCNF_strict_subset_sat (l := 2) (by omega) (fun c hc => List.mem_of_mem_erase hc)
      (i₀ := 0) (j₀ := 1) (a₀ := a0) (by decide)
      ((nodup_bphpCNF (l := 2) (by omega)).not_mem_erase)

/-- Concrete parity witness for `Theorem 15` at `n = 4, k = 1`: `⌊(n - k)/2⌋ = 1 < 2 = n - ⌊5/2⌋`. -/
theorem theorem15_floor_ceiling_parity_witness : (4 - 1) / 2 < 4 - (5 / 2) := by decide

/-- Concrete 4-node non-read-once `NBP 1` refuting `Lemma 2` without `IsReadOnce`: `D` computes
identically `false` (`x₀ ∧ ¬x₀`), yet `projectNBP D 0` evaluates to `true`. -/
theorem lemma2_non_read_once_counterexample :
    ∃ D : NBP 1, ValidNBP D ∧ ¬ IsReadOnce D ∧
      (∀ x, evalNBP D x = false) ∧
      evalNBP (projectNBP D 0) (fun _ => false) ≠ existVar 0 (evalNBP D) (fun _ => false) := by
  let D : NBP 1 := ⟨[.sink true, .sink false, .common 0 0 1, .common 0 1 2], 3⟩
  have h0 : D.nodes[0]? = some (.sink true) := rfl
  have h1 : D.nodes[1]? = some (.sink false) := rfl
  have h2 : D.nodes[2]? = some (.common 0 0 1) := rfl
  have h3 : D.nodes[3]? = some (.common 0 1 2) := rfl
  have hdec : ∀ u w, NBPEdge D u w → w < u ∧ w < D.nodes.length := fun u w ⟨_, hs⟩ => by
    match u with
    | 0 | 1 => exact False.elim hs
    | 2 => unfold NBPStep at hs; rw [h2] at hs; rcases hs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    | 3 => unfold NBPStep at hs; rw [h3] at hs; rcases hs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    | u + 4 => unfold NBPStep at hs; simp [D] at hs
  have hfa : ∀ x, evalNBP D x = false := fun x => by
    rw [Bool.eq_false_iff]; intro ht; rw [evalNBP_eq_true_iff, acceptsFrom_common D 3 1 2 0 x h3] at ht
    cases hx : x 0
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, acceptsFrom_sink D 1 false x h1] at ht
    · simp only [hx, ↓reduceIte, acceptsFrom_common D 2 0 1 0 x h2, acceptsFrom_sink D 1 false x h1] at ht
      cases ht
  refine ⟨D, ⟨by decide, fun u w he => (hdec u w he).2, ⟨fun u => u, fun u w he => (hdec u w he).1⟩⟩,
    ?_, hfa, ?_⟩
  · intro hro
    have hs1 : NBPStep D 3 (some (0, true)) 2 := by unfold NBPStep; rw [h3]; exact Or.inr ⟨rfl, rfl⟩
    have hs2 : NBPStep D 2 (some (0, false)) 0 := by unfold NBPStep; rw [h2]; exact Or.inl ⟨rfl, rfl⟩
    have hnd := hro 3 [(0, true), (0, false)] 0 (NBPPath.step hs1 (NBPPath.step hs2 (NBPPath.refl 0)))
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton] at hnd; exact hnd.1 trivial
  · have htr : evalNBP (projectNBP D 0) (fun _ => false) = true := by
      rw [evalNBP_eq_true_iff]
      have hs1 : NBPStep (projectNBP D 0) 3 none 2 := by unfold NBPStep projectNBP; simp [h3, projectNBPNode]
      have hs2 : NBPStep (projectNBP D 0) 2 none 0 := by unfold NBPStep projectNBP; simp [h2, projectNBPNode]
      exact ⟨[], ⟨0, by simp [projectNBP, h0, projectNBPNode],
        NBPPath.step hs1 (NBPPath.step hs2 (NBPPath.refl 0))⟩, fun _ h => by cases h⟩
    rw [htr]; unfold existVar; rw [hfa, hfa]; decide

/-- Sink-inclusive clause `1-NBP` tightness: an `n`-variable clause needs `n + 2` nodes in
`clauseNBP`, and for `n = 1` every `ValidOneNBP` computing `x₀` has size at least `3 = n + 2`. -/
theorem clause_oneNBP_sink_inclusive_tightness (n : Nat) :
    (clauseNBP ((List.finRange n).map fun i => (i, true))).size = n + 2 ∧
    (∀ D : NBP 1, ValidOneNBP D → (∀ x, evalNBP D x = x 0) → 3 ≤ D.size) := by
  constructor
  · have hsimp : ∀ xs : List (Fin n), xs.Nodup →
        simplifyClauseLits (xs.map fun i => (i, true)) = some (xs.map fun i => (i, true)) := by
      intro xs hnd; induction xs with | nil => rfl | cons a r ih =>
        rw [List.nodup_cons] at hnd; simp only [List.map_cons, simplifyClauseLits, ih hnd.2]
        have h1 : (a, false) ∉ r.map fun i => (i, true) := by simp
        have h2 : (a, true) ∉ r.map fun i => (i, true) := by simp [hnd.1]
        simp [h1, h2]
    simp [clauseNBP, hsimp (List.finRange n) (List.nodup_finRange n), clauseNBPFromLits, NBP.size]
  · intro D hD hev
    have ht : evalNBP D (fun _ => true) = true := hev _
    have hf : evalNBP D (fun _ => false) = false := hev _
    rcases (evalNBP_eq_true_iff D _).mp ht with ⟨tr, ⟨w, hw, hp⟩, _⟩
    have hrt_lt := hD.1.root_lt; have hw_lt := nbpPath_target_lt hD.1 hrt_lt hp
    have hrt_ne_w : D.root ≠ w := fun hEq => by
      have : AcceptsFrom D D.root (fun _ => false) :=
        ⟨[], ⟨D.root, hEq ▸ hw, NBPPath.refl _⟩, fun _ h => by cases h⟩
      rw [(evalNBP_eq_true_iff D _).mpr this] at hf; cases hf
    have h3_of : ∀ u : Nat, NBPEdge D D.root u → u ≠ w → 3 ≤ D.size := fun u he huw => by
      have hu_lt := hD.1.edges_lt D.root u he
      have hu_ne_rt : u ≠ D.root := fun hEq => by
        rcases hD.1.acyclic with ⟨rk, hrk⟩; have := hrk D.root u he; subst hEq; omega
      have h3 : ({D.root, w, u} : Finset Nat).card ≤ D.nodes.length :=
        Nat.le_trans (Finset.card_le_card fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega))
          (by simp)
      have hc : ({D.root, w, u} : Finset Nat).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hrt_ne_w, hu_ne_rt.symm]),
          Finset.card_insert_of_notMem (by simp [huw.symm]), Finset.card_singleton]
      unfold NBP.size; omega
    cases hget : D.nodes[D.root]? with
    | none => exact False.elim (by rw [List.getElem?_eq_getElem hrt_lt] at hget; cases hget)
    | some nd =>
      cases nd with
      | sink b =>
        have h1 := (acceptsFrom_sink D D.root b (fun _ => true) hget).mp ((evalNBP_eq_true_iff D _).mp ht)
        subst h1
        rw [(evalNBP_eq_true_iff D _).mpr ((acceptsFrom_sink D D.root true _ hget).mpr rfl)] at hf
        cases hf
      | common v lo hi =>
        exact h3_of lo ⟨some (v, false), by unfold NBPStep; rw [hget]; exact Or.inl ⟨rfl, rfl⟩⟩ fun hEq => by
          have : AcceptsFrom D D.root (fun _ => false) := (acceptsFrom_common D D.root lo hi v _ hget).mpr
            ⟨[], ⟨lo, hEq ▸ hw, NBPPath.refl _⟩, fun _ h => by cases h⟩
          rw [(evalNBP_eq_true_iff D _).mpr this] at hf; cases hf
      | guess l r =>
        exact h3_of l ⟨none, by unfold NBPStep; rw [hget]; exact ⟨rfl, Or.inl rfl⟩⟩ fun hEq => by
          have : AcceptsFrom D D.root (fun _ => false) := (acceptsFrom_guess D D.root l r _ hget).mpr
            (Or.inl ⟨[], ⟨l, hEq ▸ hw, NBPPath.refl _⟩, fun _ h => by cases h⟩)
          rw [(evalNBP_eq_true_iff D _).mpr this] at hf; cases hf

/-! ## Section 3: Bundled Suites & Master Atlas Theorem -/

/-- **Suite 1 (`SymbolicSATModelSuite`):** Core symbolic SAT execution models (`1-NBP(∧, ∃)` and
`OBDD(∧, ∃, reordering)`), `Lemma 2` projection soundness, `Lemma 4` embedding, fooling-set OBDD
lower bounds, and unordered `BPHP` unsatisfiability and strict-subset satisfiability (`Section 2`). -/
structure SymbolicSATModelSuite : Prop where
  -- `Lemma 2`: projecting a variable from a `ValidOneNBP` preserves `ValidOneNBP`, size, and computes `existVar`.
  lemma2_project : ∀ {n : Nat} {D : NBP n}, ValidOneNBP D → ∀ v : Fin n,
    ValidOneNBP (projectNBP D v) ∧ (projectNBP D v).size = D.size ∧
      ∀ x, evalNBP (projectNBP D v) x = existVar v (evalNBP D) x
  -- `Lemma 4`: every `OBDD(∧, ∃, reordering)` track yields a `1-NBP(∧, ∃)` track of no greater max/total size.
  lemma4_embed : ∀ {n : Nat} {φ : CNF n} (T : OBDDTrack φ),
    ∃ T' : OneNBPTrack φ,
      maxNBPSize T'.diagrams ≤ maxOBDDSize T.diagrams ∧
      totalNBPSize T'.diagrams ≤ totalOBDDSize T.diagrams
  -- `Lemmas 8–9`: OBDD prefix fooling-set lower bound.
  fooling_lb : ∀ {n k : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n},
    WellOrdered π G → k ≤ n → ∀ F : OBDDPrefixFoolingSet π k (evalOBDD G), F.prefixes.card ≤ G.size
  -- Unordered `BPHP_{2^l}^{2^l + 1}` is unsatisfiable for every `l`.
  bphp_unsat : ∀ l : Nat, ¬ IsSat (bphpCNF l)
  -- Every strict subset of `bphpCNF l` (`l ≥ 1`) omitting at least one clause is satisfiable.
  bphp_strict_subset_sat : ∀ {l : Nat}, 0 < l → ∀ {C : CNF (bphpNumVars l)},
    (∀ c ∈ C, c ∈ bphpCNF l) → ∀ {i₀ j₀ : Fin (2 ^ l + 1)} {a₀ : Fin l → Bool},
    i₀.val < j₀.val → bphpClause l i₀ j₀ a₀ ∉ C → IsSat C

/-- Witness constructing `SymbolicSATModelSuite`. -/
theorem symbolicSATModelSuite_holds : SymbolicSATModelSuite :=
  ⟨@lemma2_oneNBP_project,
   @lemma4_obddTrack_to_oneNBPTrack,
   fun hwo hk F => obdd_size_ge_of_prefix_fooling_set hwo hk F,
   bphpCNF_unsat,
   @bphpCNF_strict_subset_sat⟩

/-- **Suite 2 (`OneNBPLiftingSuite`):** Coding-theoretic foundations (`Lemma 6` Hamming code,
pure-`ℕ` Gilbert–Varshamov codes for `1/5` and `11/50`), `Theorem 10` (`Claim 11`) `1-NBP(∧, ∃)`
lifting, `Theorem 15` erasure list-decoding lower bound, and `Lemma 18` iterated extension-axiom
invariance (`Sections 2.4–3.3`). -/
structure OneNBPLiftingSuite : Prop where
  -- `Lemma 6`: distance-`3` Hamming code of size `≥ 2 ^ l / (2 * l)` for every `l ≥ 1`.
  lemma6_hamming : ∀ {l : Nat}, 1 ≤ l →
    ∃ H : Finset (Fin l → Bool), (fun _ => false) ∈ H ∧ IsCodeWithDist H 3 ∧ 2 ^ l ≤ H.card * (2 * l)
  -- Pure-`ℕ` Gilbert–Varshamov code at exponent `1/5`.
  gv_1_5 : ∀ {l d T : Nat}, 1 ≤ d → d - 1 ≤ l / 5 → T < 2 ^ (l / 5) →
    ∃ C : Finset (Fin l → Bool), C.card = T + 1 ∧ IsCodeWithDist C d
  -- Pure-`ℕ` Gilbert–Varshamov code at exponent `11/50`.
  gv_11_50 : ∀ {l d T : Nat}, 1 ≤ d → d - 1 ≤ (11 * l) / 50 → T < 2 ^ ((11 * l) / 50) →
    ∃ C : Finset (Fin l → Bool), C.card = T + 1 ∧ IsCodeWithDist C d
  -- `Theorem 10` (`Claim 11`): lifting `1-NBP(∧)` and `1-NBP(∧, ∃)` lower bounds to `F(Φ, Ψ)`.
  theorem10_lifting : ∀ {n m : Nat} {Φ : CNF m} {Ψ : CNF n},
    IsSat Φ → ¬ IsSat Ψ → ∀ {S₁ S₂ : Nat}, n + 2 < S₂ →
    (∀ T : OneNBPTrack Φ, ∃ D ∈ T.diagrams, S₁ ≤ D.size) →
    (∀ R : OneNBPRefutation Ψ, ∃ D ∈ R.diagrams, S₂ ≤ D.size) →
    ∀ T : OneNBPTrack (formulaF Φ Ψ), ∃ D ∈ T.diagrams, min S₁ S₂ ≤ D.size
  -- `Theorem 15`: erasure list-decodable code lower bound for `1-NBP` computing `∃ Kvars, χ_C`.
  theorem15_erasure_lb : ∀ {n K L : Nat} {C : Finset (Fin n → Bool)},
    IsErasureListDecodable C K L → ∀ Kvars : Finset (Fin n), K ≤ (n - Kvars.card) / 2 →
    ∀ {D : NBP n}, ValidOneNBP D →
    (∀ x, evalNBP D x = existSet Kvars (fun y => decide (y ∈ C)) x) → C.card ≤ L ^ 2 * D.size
  -- `Lemma 18` (iterated): finite towers of extension axioms never reduce minimum `1-NBP(∧, ∃)` track size.
  lemma18_ext_iterated : ∀ {n k : Nat} {φ : CNF n} {ψ : CNF (n + k)},
    ExtTower n φ k ψ → ∀ T : OneNBPTrack ψ,
    ∃ T' : OneNBPTrack φ,
      maxNBPSize T'.diagrams ≤ maxNBPSize T.diagrams ∧
      totalNBPSize T'.diagrams ≤ totalNBPSize T.diagrams

/-- Witness constructing `OneNBPLiftingSuite`. -/
theorem oneNBPLiftingSuite_holds : OneNBPLiftingSuite :=
  ⟨@lemma6_hamming_code,
   @gv_code_1_5,
   @gv_code_11_50,
   @theorem10_oneNBP_lifting,
   @theorem15_oneNBP_erasure_lb,
   @lemma18_extension_iterated⟩

/-- **Suite 3 (`BPHPReorderingLBSuite`):** Unconditional exponential OBDD lower bounds on `BPHP`:
`Lemma 25`, `Lemma 22`, `Corollary 26`, `Lemma 27`, `Lemma 23`, `Lemma 24` (`Claims 28–29`), and
`Theorem 21` at both `ε = 1/5` (`l ≥ 65`) and `ε = 11/50` (`l ≥ 60`) (`Section 4`). -/
structure BPHPReorderingLBSuite : Prop where
  -- `Lemma 22`: OBDD lower bound with few projected rows and a non-`Z` clique `Y`.
  lemma22_lb : ∀ {l : Nat}, 1 ≤ l → ∀ {C : CNF (bphpNumVars l)}, (∀ c ∈ C, c ∈ bphpCNF l) →
    ∀ {i₀ j₀ : Fin (2 ^ l + 1)} {a₀ : Fin l → Bool}, i₀ ≠ j₀ → ¬ hasBPHPClause C i₀ j₀ a₀ →
    ∀ {Z : Finset (Fin (bphpNumVars l))} {Y : Finset (Fin (2 ^ l + 1))}, Y ⊆ nonZRows Z →
    (∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → ∀ a, hasBPHPClause C i j a) →
    ∀ {π : Equiv.Perm (Fin (bphpNumVars l))} {G : OBDD (bphpNumVars l)},
    WellOrdered π G → (∀ x, evalOBDD G x = existSet Z (evalCNF C) x) →
    2 ^ min (Y.card / 2 - 2) (2 ^ l / (2 * l) - 1) ≤ G.size
  -- `Corollary 26`: OBDD lower bound for `allDistinctCNF k` (`k ≥ 3`).
  corollary26_lb : ∀ {k : Nat}, 3 ≤ k →
    ∀ {π : Equiv.Perm (Fin (bphpNumVars k))} {G : OBDD (bphpNumVars k)},
    WellOrdered π G → (∀ x, evalOBDD G x = evalCNF (allDistinctCNF k) x) →
    2 ^ (2 ^ k / (2 * k) - 1) ≤ G.size
  -- `Lemma 27`: OBDD lower bound for `existsDistinctFn k` (`k ≥ 3`).
  lemma27_lb : ∀ {k : Nat}, 3 ≤ k →
    ∀ {π : Equiv.Perm (Fin (bphpNumVars k))} {G : OBDD (bphpNumVars k)},
    WellOrdered π G → (∀ x, evalOBDD G x = existsDistinctFn k x) →
    2 ^ (2 ^ k / (2 * k) - 1) ≤ G.size
  -- `Lemma 23`: heavy projected row dichotomy lower bound.
  lemma23_lb : ∀ {l k t : Nat}, 3 ≤ k → 3 * k ≤ l → ∀ {C : CNF (bphpNumVars l)},
    (∀ c ∈ C, c ∈ bphpCNF l) → ∀ {i₀ j₀ : Fin (2 ^ l + 1)} {a₀ : Fin l → Bool},
    i₀ ≠ j₀ → ¬ hasBPHPClause C i₀ j₀ a₀ → ∀ {Z : Finset (Fin (bphpNumVars l))},
    (∀ p q a, p ≠ q → (p ∈ zRows Z ∨ q ∈ zRows Z) → hasBPHPClause C p q a) →
    ∀ {r₀ : Fin (2 ^ l + 1)}, (rowZCols Z r₀).card = k → (zRows Z).card ≤ 2 ^ (l - 1) →
    t ≤ ((2 ^ (l - 1) - 1) / 2 ^ k) / 2 ^ k → t * hammingVol l 2 < 2 ^ (l - 3 * k) →
    ∀ {π : Equiv.Perm (Fin (bphpNumVars l))} {G : OBDD (bphpNumVars l)},
    WellOrdered π G → (∀ x, evalOBDD G x = existSet Z (evalCNF C) x) →
    2 ^ min (2 ^ k / (2 * k) - 1) t ≤ G.size
  -- `Lemma 24`: many projected rows lower bound (`Claims 28–29`).
  lemma24_lb : ∀ {l d T : Nat}, 1 ≤ d → d < l → 1 ≤ T → ∀ {C : CNF (bphpNumVars l)},
    (∀ c ∈ C, c ∈ bphpCNF l) → ∀ {i₀ j₀ : Fin (2 ^ l + 1)} {a₀ : Fin l → Bool},
    i₀ ≠ j₀ → ¬ hasBPHPClause C i₀ j₀ a₀ → ∀ {Z : Finset (Fin (bphpNumVars l))},
    (∀ p q a, p ≠ q → (p ∈ zRows Z ∨ q ∈ zRows Z) → hasBPHPClause C p q a) →
    (zRows Z).card = T → (∀ i, (rowZCols Z i).card ≤ d) →
    ∀ {ECC : Finset (Fin l → Bool)}, ECC.card = T + 1 → IsCodeWithDist ECC (d + 3) →
    1 + (l + 1) * T * 2 ^ (d + 1) < 2 ^ (l - 1) →
    ∀ {π : Equiv.Perm (Fin (bphpNumVars l))} {G : OBDD (bphpNumVars l)},
    WellOrdered π G → (∀ x, evalOBDD G x = existSet Z (evalCNF C) x) → 2 ^ T ≤ G.size
  -- `Theorem 21` (`ε = 1/5`, `l ≥ 65`): exponential OBDD track lower bound on `BPHP`.
  theorem21_1_5 : ∀ {l : Nat}, 65 ≤ l → ∀ track : OBDDTrack (bphpCNF l),
    ∃ G ∈ track.diagrams, 2 ^ (2 ^ (l / 5) / (100 * l)) ≤ G.bdd.size
  -- `Theorem 21` (`ε = 11/50`, `l ≥ 60`): sharper exponential OBDD track lower bound on `BPHP`.
  theorem21_11_50 : ∀ {l : Nat}, 60 ≤ l → ∀ track : OBDDTrack (bphpCNF l),
    ∃ G ∈ track.diagrams, 2 ^ (2 ^ ((11 * l) / 50) / (100 * l)) ≤ G.bdd.size

/-- Witness constructing `BPHPReorderingLBSuite`. -/
theorem bphpReorderingLBSuite_holds : BPHPReorderingLBSuite :=
  ⟨@lemma22_few_projected_rows_lb,
   @corollary26_all_distinct_obdd_lb,
   @lemma27_exists_distinct_obdd_lb,
   @lemma23_heavy_row_lb,
   @lemma24_many_projected_rows_lb,
   @theorem21_bphp_reordering_lb_1_5,
   @theorem21_bphp_reordering_lb_11_50⟩

/-- **Suite 4 (`CompilationAndBoundarySuite`):** Repository anchor bridges (`DM02.obddLang` and
`Colnet24.conditionCNF`) together with the four concrete tightness and counterexample witnesses. -/
structure CompilationAndBoundarySuite : Prop where
  -- `DM02.obddLang` lower bound at exponent `1/5` (`l ≥ 65`).
  obddLang_1_5 : ∀ {l : Nat}, 65 ≤ l → ∀ track : OBDDTrack (bphpCNF l),
    ∃ G ∈ track.diagrams, obddLang.valid G ∧ 2 ^ (2 ^ (l / 5) / (100 * l)) ≤ obddLang.size G
  -- `DM02.obddLang` lower bound at exponent `11/50` (`l ≥ 60`).
  obddLang_11_50 : ∀ {l : Nat}, 60 ≤ l → ∀ track : OBDDTrack (bphpCNF l),
    ∃ G ∈ track.diagrams, obddLang.valid G ∧ 2 ^ (2 ^ ((11 * l) / 50) / (100 * l)) ≤ obddLang.size G
  -- `Colnet24.conditionCNF` commutation with `evalExistsCNF` outside `quantified`.
  conditioned_exists : ∀ {n : Nat} (φ : ExistsCNF n) (σ : PartialAssign n),
    (∀ v ∈ φ.quantified, σ v = none) → ∀ x,
    evalExistsCNF ⟨φ.quantified, conditionCNF φ.matrix σ⟩ x = evalExistsCNF φ (σ.apply x)
  -- Ordered vs. unordered `BPHP` single-clause-removal witness at `l = 2`.
  ordered_bphp_witness :
    let a0 : Fin 2 → Bool := fun _ => false
    let c0 := bphpClause 2 0 1 a0
    let orderedBPHP2 : CNF (bphpNumVars 2) :=
      bphpCNF 2 ++ (bphpCNF 2).map (fun _ => bphpClause 2 1 0 a0)
    (¬ IsSat (orderedBPHP2.erase c0)) ∧ IsSat ((bphpCNF 2).erase c0)
  -- Floor-vs-ceiling parity witness at `n = 4, k = 1`.
  parity_witness : (4 - 1) / 2 < 4 - (5 / 2)
  -- Non-read-once counterexample refuting `Lemma 2` without `IsReadOnce`.
  non_read_once_counterexample :
    ∃ D : NBP 1, ValidNBP D ∧ ¬ IsReadOnce D ∧ (∀ x, evalNBP D x = false) ∧
      evalNBP (projectNBP D 0) (fun _ => false) ≠ existVar 0 (evalNBP D) (fun _ => false)
  -- Sink-inclusive `n + 2` clause `1-NBP` tightness witness.
  clause_tightness : ∀ n : Nat,
    (clauseNBP ((List.finRange n).map fun i => (i, true))).size = n + 2 ∧
    (∀ D : NBP 1, ValidOneNBP D → (∀ x, evalNBP D x = x 0) → 3 ≤ D.size)

/-- Witness constructing `CompilationAndBoundarySuite`. -/
theorem compilationAndBoundarySuite_holds : CompilationAndBoundarySuite :=
  ⟨@theorem21_obddLang_lb_1_5,
   @theorem21_obddLang_lb_11_50,
   @existsCNF_conditioned_eval,
   ordered_bphp_duplicate_unsat_witness,
   theorem15_floor_ceiling_parity_witness,
   lemma2_non_read_once_counterexample,
   clause_oneNBP_sink_inclusive_tightness⟩

/-- **Master Atlas Bundle (`SymbolicSATAtlasBundle`):** Unifies all four suites for
Itsykson–Ovcharov (SAT 2024), Sections 2–4. -/
structure SymbolicSATAtlasBundle : Prop where
  -- Core symbolic SAT execution models, `Lemma 2`, `Lemma 4`, fooling sets, and `BPHP`.
  modelSuite : SymbolicSATModelSuite
  -- Coding theory (`Lemma 6`, GV codes), `Theorem 10`, `Theorem 15`, and `Lemma 18`.
  liftingSuite : OneNBPLiftingSuite
  -- `Lemmas 22–27`, `Claims 28–29`, and flagship `Theorem 21` (`1/5` and `11/50`).
  bphpReorderingSuite : BPHPReorderingLBSuite
  -- `DM02.obddLang` & `Colnet24.conditionCNF` bridges and concrete boundary witnesses.
  compilationAndBoundarySuite : CompilationAndBoundarySuite

/-- **Master Atlas Theorem (`itsyksonO24_symbolic_sat_atlas`):** Kernel-checked assembly of all
four suites formalizing Itsykson–Ovcharov (SAT 2024), Sections 2–4. -/
theorem itsyksonO24_symbolic_sat_atlas : SymbolicSATAtlasBundle :=
  ⟨symbolicSATModelSuite_holds,
   oneNBPLiftingSuite_holds,
   bphpReorderingLBSuite_holds,
   compilationAndBoundarySuite_holds⟩

end PNP.ItsyksonO24SymbolicSATAtlas
