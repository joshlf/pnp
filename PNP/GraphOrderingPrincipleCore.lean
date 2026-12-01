/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OrderingPrincipleSeparation
import PNP.AlgebraicProofCore
import PNP.PCRMultilinearizationCore
import PNP.ABSRWBoundaryExpansion

/-!
# Graph Ordering Principles (`GT_n` and Constant-Width `MGT(G)`) & Expander Core

Formalizes the constant-width Graph Ordering Principle `MGT(G)` (Bonet–Galesi *FOCS* 1999 /
*Comput. Complex.* 2001; Galesi–Lauria *ACM Trans. Comput. Logic* 2010) over `N = n^2` variables,
explicit bounded-degree vertex-expander graphs `explicitMGTGraph n`, Stålmarck (*Acta Informatica*
33(3):277–280, 1996) `O(n^3)` Regular/`DAG` Resolution refutations, and `O(n^3 log n)` all-ring `PCR`
refutations.

## Main Components

1. **Simple Graphs & `mgtCNF G` (`Section 1`):**
   - `SimpleGraphSpec n`, neighbor lists `nbrs G u`, degree bound `HasMaxDeg G Δ`, and
     `mgtCNF G` (`gtAsymClauses n ++ gtTransClauses n ++ mgtNoMaxClauses G`).
   - Proves `mgtCNF_width_le` (`cnfWidth (mgtCNF G) ≤ max 3 Δ`) and `mgtCNF_maxLen_le`.
2. **Stålmarck `O(n^3)` Regular & `DAG` Resolution Refutations (`Section 2`):**
   - Compiles `gtCNF_regularRes_poly_refutation` into `RegularResProof (mgtCNF G)` and
     `DAGResProof (mgtCNF G)` of size `≤ 3 * n ^ 3 + 3 * n`, yielding `mgtCNF_unsat`.
3. **Explicit Bounded-Degree Vertex Expanders (`Section 3`):**
   - Constructs a computable `cycle + 10 permutations` graph family `explicitMGTGraph n`
     (`n ≥ 64`) of max degree `≤ 22` that is connected and `(n / 2, 31)`-vertex expanding.
4. **`O(n^3 log n)` All-Ring `PCR` Refutations (`Section 4`):**
   - Divide-and-conquer Stålmarck refutation `mgtCNF_pcr_poly_refutation` over any `[CommRing R]`
     `[Nontrivial R]` of monomial size `≤ 48 * (n + 1) ^ 3 * (Nat.log2 n + 2)`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GraphOrderingPrincipleCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.RegularResAndROBP
open PNP.OrderingPrincipleSeparation
open PNP.AlgebraicProofCore
open PNP.PCRMultilinearizationCore (cnfMaxLen cnfMaxLen_le_of_all pcrAxioms_clause_getD pcrAxioms_twin_getD)
open PNP.ABSRWGenerator (fallPow fallPow_succ_succ fallPow_le_pow binom_expansion
  choose_mul_pow_le_choose succ_pow_le_three_mul_pow)

/-! ## Section 1: Finite Simple Graphs and the Modified Graph Ordering Principle `MGT(G)` -/

/-- Simple undirected graph on `Fin n` represented by a symmetric, irreflexive adjacency matrix. -/
structure SimpleGraphSpec (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  irrefl : ∀ u : Fin n, adj u u = false

/-- Sorted neighbor list of vertex `u` in `G`. -/
def nbrs {n : Nat} (G : SimpleGraphSpec n) (u : Fin n) : List (Fin n) := (List.finRange n).filter (fun v => G.adj u v)

/-- `nbrs G u` has no duplicate vertices. -/
theorem nodup_nbrs {n : Nat} (G : SimpleGraphSpec n) (u : Fin n) : (nbrs G u).Nodup :=
  (List.nodup_finRange n).filter _

/-- Membership characterization for `nbrs G u`. -/
@[simp] theorem mem_nbrs_iff {n : Nat} (G : SimpleGraphSpec n) (u v : Fin n) :
    v ∈ nbrs G u ↔ G.adj u v = true := by
  dsimp only [nbrs]; rw [List.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange v, h⟩⟩

/-- No vertex belongs to its own neighbor list. -/
theorem self_not_mem_nbrs {n : Nat} (G : SimpleGraphSpec n) (u : Fin n) : u ∉ nbrs G u := by
  rw [mem_nbrs_iff, G.irrefl u]; decide

/-- Symmetry of membership in neighbor lists. -/
theorem mem_nbrs_comm {n : Nat} (G : SimpleGraphSpec n) {u v : Fin n} :
    v ∈ nbrs G u ↔ u ∈ nbrs G v := by
  rw [mem_nbrs_iff, mem_nbrs_iff, G.symm u v]

/-- Maximum degree bound `Δ` on a `SimpleGraphSpec n`. -/
def HasMaxDeg {n : Nat} (G : SimpleGraphSpec n) (Δ : Nat) : Prop := ∀ u : Fin n, (nbrs G u).length ≤ Δ

/-- Local no-maximum clause `⋁_{v ∈ N_G(u)} x_{u, v}` for vertex `u` in `MGT(G)`. -/
def mgtNoMaxClause {n : Nat} (G : SimpleGraphSpec n) (u : Fin n) : Clause (n * n) :=
  (nbrs G u).map fun v => ⟨gtVar n u v, true⟩

/-- All local no-maximum clauses of `MGT(G)`. -/
def mgtNoMaxClauses {n : Nat} (G : SimpleGraphSpec n) : CNF (n * n) := (List.finRange n).map (mgtNoMaxClause G)

/-- Constant-width Modified Graph Ordering Principle `MGT(G)` over `n * n` Boolean variables. -/
def mgtCNF {n : Nat} (G : SimpleGraphSpec n) : CNF (n * n) := gtAsymClauses n ++ gtTransClauses n ++ mgtNoMaxClauses G

/-- Every literal inside `gtNoMaxClause n u` has positive sign `true`. -/
theorem gtNoMaxClause_sign_true {n : Nat} {u : Fin n} {l : Lit (n * n)}
    (hl : l ∈ gtNoMaxClause n u) : l.sign = true := by
  dsimp only [gtNoMaxClause] at hl
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
  rfl

/-- Every asymmetry clause `gtAsymClause n i j` (`i ≠ j`) lies in `mgtCNF G`. -/
theorem gtAsymClause_mem_mgtCNF {n : Nat} (G : SimpleGraphSpec n) {i j : Fin n} (hne : i ≠ j) :
    gtAsymClause n i j ∈ mgtCNF G := by
  have hmem := gtAsymClause_mem_gtCNF hne
  dsimp only [gtCNF] at hmem
  rcases List.mem_append.mp hmem with h1 | hno
  · exact List.mem_append_left _ h1
  · exfalso
    obtain ⟨u, _, hu⟩ := List.mem_map.mp hno
    have hl : (⟨gtVar n i j, false⟩ : Lit (n * n)) ∈ gtAsymClause n i j := List.mem_cons_self
    rw [← hu] at hl
    have hs := gtNoMaxClause_sign_true hl
    cases hs

/-- Every transitivity clause `gtTransClause n i j k` (distinct `i, j, k`) lies in `mgtCNF G`. -/
theorem gtTransClause_mem_mgtCNF {n : Nat} (G : SimpleGraphSpec n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    gtTransClause n i j k ∈ mgtCNF G := by
  dsimp only [mgtCNF]
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  have hmem := gtTransClause_mem_gtCNF hij hjk hik
  dsimp only [gtCNF] at hmem
  rcases List.mem_append.mp hmem with h1 | hno
  · rcases List.mem_append.mp h1 with hasym | htrans
    · exfalso
      obtain ⟨a, _, ha1⟩ := List.mem_flatMap.mp hasym
      obtain ⟨b, _, hb⟩ := List.mem_map.mp ha1
      have hlen := congrArg List.length hb
      dsimp only [gtAsymClause, gtTransClause] at hlen; simp only [List.length_cons, List.length_nil] at hlen; omega
    · exact htrans
  · exfalso
    obtain ⟨u, _, hu⟩ := List.mem_map.mp hno
    have hl : (⟨gtVar n i j, false⟩ : Lit (n * n)) ∈ gtTransClause n i j k := List.mem_cons_self
    rw [← hu] at hl
    have hs := gtNoMaxClause_sign_true hl
    cases hs

/-- Every local no-maximum clause `mgtNoMaxClause G u` lies in `mgtCNF G`. -/
theorem mgtNoMaxClause_mem_mgtCNF {n : Nat} (G : SimpleGraphSpec n) (u : Fin n) :
    mgtNoMaxClause G u ∈ mgtCNF G :=
  List.mem_append_right _ (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)

/-- Characterization of literals appearing in `gtNoMaxClause n i`. -/
theorem mem_gtNoMaxClause_iff {n : Nat} {i : Fin n} {l : Lit (n * n)} :
    l ∈ gtNoMaxClause n i ↔ ∃ j : Fin n, j ≠ i ∧ l = ⟨gtVar n i j, true⟩ := by
  dsimp only [gtNoMaxClause]; rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [List.mem_filter] at hj; exact ⟨j, of_decide_eq_true hj.2, rfl⟩
  · rintro ⟨j, hne, rfl⟩
    exact ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hne⟩, rfl⟩

/-- Every literal of `mgtNoMaxClause G u` also belongs to `gtNoMaxClause n u`. -/
theorem mgtNoMaxClause_subset_gtNoMaxClause {n : Nat} (G : SimpleGraphSpec n) (u : Fin n) :
    ∀ l ∈ mgtNoMaxClause G u, l ∈ gtNoMaxClause n u := by
  intro l hl
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
  have hne : v ≠ u := fun heq => by subst heq; exact self_not_mem_nbrs G v hv
  exact mem_gtNoMaxClause_iff.mpr ⟨v, hne, rfl⟩

/-- Every `mgtNoMaxClause G u` has no duplicate literals. -/
theorem nodup_mgtNoMaxClause {n : Nat} (G : SimpleGraphSpec n) (u : Fin n) :
    (mgtNoMaxClause G u).Nodup := by
  dsimp only [mgtNoMaxClause]
  refine (nodup_nbrs G u).map ?_
  intro v₁ v₂ heq
  have hv := Lit.mk.inj heq
  exact (gtVar_injective hv.1).2

/-- Every clause of `mgtCNF G` has length at most `max 3 Δ` whenever `HasMaxDeg G Δ`. -/
theorem mgtCNF_clause_length_le {n Δ : Nat} {G : SimpleGraphSpec n} (hdeg : HasMaxDeg G Δ)
    {c : Clause (n * n)} (hc : c ∈ mgtCNF G) :
    c.length ≤ max 3 Δ := by
  dsimp only [mgtCNF] at hc
  rcases List.mem_append.mp hc with h1 | hno
  · rcases List.mem_append.mp h1 with hasym | htrans
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hasym
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
      have hlen : (gtAsymClause n i j).length ≤ 3 := by dsimp only [gtAsymClause]; simp
      exact le_trans hlen (le_max_left 3 Δ)
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp htrans
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
      have hlen : (gtTransClause n i j k).length ≤ 3 := by dsimp only [gtTransClause]; simp
      exact le_trans hlen (le_max_left 3 Δ)
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hno
    dsimp only [mgtNoMaxClause]; rw [List.length_map]; exact le_trans (hdeg u) (le_max_right 3 Δ)

/-- `cnfWidth (mgtCNF G) ≤ max 3 Δ` whenever `HasMaxDeg G Δ`. -/
theorem mgtCNF_width_le {n Δ : Nat} {G : SimpleGraphSpec n} (hdeg : HasMaxDeg G Δ) :
    cnfWidth (mgtCNF G) ≤ max 3 Δ := by
  refine cnfWidth_le_of_all fun c hc => ?_
  exact le_trans (length_dedupLits_le c) (mgtCNF_clause_length_le hdeg hc)

/-- `cnfMaxLen (mgtCNF G) ≤ max 3 Δ` whenever `HasMaxDeg G Δ`. -/
theorem mgtCNF_maxLen_le {n Δ : Nat} {G : SimpleGraphSpec n} (hdeg : HasMaxDeg G Δ) :
    cnfMaxLen (mgtCNF G) ≤ max 3 Δ :=
  cnfMaxLen_le_of_all (fun _ hc => mgtCNF_clause_length_le hdeg hc)

/-- Any clause of `gtCNF n` is either already in `mgtCNF G` or is `gtNoMaxClause n i`. -/
theorem gtCNF_mem_cases {n : Nat} (G : SimpleGraphSpec n) {c : Clause (n * n)}
    (hc : c ∈ gtCNF n) :
    c ∈ mgtCNF G ∨ ∃ i : Fin n, c = gtNoMaxClause n i := by
  dsimp only [gtCNF] at hc
  rcases List.mem_append.mp hc with h1 | hno
  · left; exact List.mem_append_left _ h1
  · right
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hno
    exact ⟨i, rfl⟩

/-! ## Section 2: Stålmarck `O(n^3)` Regular & DAG Resolution Refutations of `MGT(G)` -/

private def mgtPrefixAux {n : Nat} (G : SimpleGraphSpec n) :
    (k : Nat) → k ≤ n → List (DAGResStep (n * n))
  | 0, _ => []
  | k + 1, hk =>
      let i : Fin n := ⟨k, hk⟩
      mgtPrefixAux G k (Nat.le_of_lt hk) ++
        [DAGResStep.axiomClause (mgtNoMaxClause G i), DAGResStep.weaken (2 * k) (gtNoMaxClause n i)]

private theorem mgtPrefixAux_length {n : Nat} (G : SimpleGraphSpec n) :
    ∀ (k : Nat) (hk : k ≤ n), (mgtPrefixAux G k hk).length = 2 * k
  | 0, _ => rfl
  | k + 1, hk => by
      dsimp only [mgtPrefixAux]
      rw [List.length_append, mgtPrefixAux_length G k (Nat.le_of_lt hk),
        List.length_cons, List.length_cons, List.length_nil]
      omega

private theorem mgt_getD_append_left {α : Type} {l₁ l₂ : List α} {i : Nat} {d : α}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem dagStepsValid_append_local {n : Nat} {cnf : CNF n} (prev : List (Clause n))
    (s₁ s₂ : List (DAGResStep n)) :
    dagStepsValid cnf prev (s₁ ++ s₂) =
      (dagStepsValid cnf prev s₁ && dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [dagStepsValid]
  | cons s ss ih =>
      simp only [List.cons_append, dagStepsValid, Bool.and_assoc, List.map_cons]
      rw [ih (prev ++ [s.clause]), List.append_assoc, List.singleton_append]

private theorem mgtPrefixAux_spec {n : Nat} (G : SimpleGraphSpec n) :
    ∀ (k : Nat) (hk : k ≤ n),
      dagStepsValid (mgtCNF G) [] (mgtPrefixAux G k hk) = true ∧
      dagStepsRegular [] (mgtPrefixAux G k hk) = true ∧
      ∀ (j : Nat) (hj : j < k),
        let cs := (mgtPrefixAux G k hk).map DAGResStep.clause
        2 * j + 1 < cs.length ∧
        cs[2 * j + 1]? = some (gtNoMaxClause n ⟨j, Nat.lt_of_lt_of_le hj hk⟩) ∧
        (dagResolvedVarsRun [] (mgtPrefixAux G k hk)).getD (2 * j + 1) [] = [] := by
  intro k
  induction k with
  | zero => intro _; exact ⟨rfl, rfl, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | succ k ih =>
      intro hk
      have hk' : k ≤ n := Nat.le_of_lt hk
      obtain ⟨hval, hreg, hjSpec⟩ := ih hk'
      let pref := mgtPrefixAux G k hk'
      let i : Fin n := ⟨k, hk⟩
      let s0 : DAGResStep (n * n) := .axiomClause (mgtNoMaxClause G i)
      let s1 : DAGResStep (n * n) := .weaken (2 * k) (gtNoMaxClause n i)
      let prevC := pref.map DAGResStep.clause
      let prevR := dagResolvedVarsRun [] pref
      have hlenC : prevC.length = 2 * k := by
        dsimp only [prevC, pref]; rw [List.length_map, mgtPrefixAux_length G k hk']
      have hlenR : prevR.length = 2 * k := by
        dsimp only [prevR, pref]
        rw [dagResolvedVarsRun_length, List.length_nil, Nat.zero_add, mgtPrefixAux_length G k hk']
      have hval_pair : dagStepsValid (mgtCNF G) ([] ++ prevC) [s0, s1] = true := by
        rw [List.nil_append]; simp only [dagStepsValid, Bool.and_eq_true, Bool.and_true]
        refine ⟨?_, ?_⟩
        · dsimp only [DAGResStep.isValid, s0]; exact decide_eq_true (mgtNoMaxClause_mem_mgtCNF G i)
        · dsimp only [DAGResStep.isValid, s1, s0]
          rw [List.getElem?_append_right (Nat.le_of_eq hlenC), hlenC, Nat.sub_self]
          simp only [List.getElem?_cons_zero, List.all_eq_true]
          intro l hl; exact decide_eq_true (mgtNoMaxClause_subset_gtNoMaxClause G i l hl)
      have hreg_pair : dagStepsRegular prevR [s0, s1] = true := by
        simp only [dagStepsRegular, Bool.and_eq_true, Bool.and_true]
        refine ⟨rfl, ?_⟩
        dsimp only [dagStepRegular, s1, s0]; rw [List.length_append, List.length_singleton, hlenR]
        exact decide_eq_true (by omega)
      refine ⟨?_, ?_, fun j hj => ?_⟩
      · change dagStepsValid (mgtCNF G) [] (pref ++ [s0, s1]) = true
        rw [dagStepsValid_append_local, hval, Bool.true_and]; exact hval_pair
      · change dagStepsRegular [] (pref ++ [s0, s1]) = true
        rw [dagStepsRegular_append, hreg, Bool.true_and]; exact hreg_pair
      · have hmap_eq : ((mgtPrefixAux G (k + 1) hk).map DAGResStep.clause) =
            prevC ++ [mgtNoMaxClause G i, gtNoMaxClause n i] := by
          change ((pref ++ [s0, s1]).map DAGResStep.clause) = _
          simp only [List.map_append, List.map_cons, List.map_nil, prevC, s0, s1, DAGResStep.clause]
        have hrun_eq : dagResolvedVarsRun [] (mgtPrefixAux G (k + 1) hk) =
            prevR ++ [[], []] := by
          change dagResolvedVarsRun [] (pref ++ [s0, s1]) = _; rw [dagResolvedVarsRun_append]
          change dagResolvedVarsRun prevR [s0, s1] = prevR ++ [[], []]
          simp only [dagResolvedVarsRun, s0, s1, dagStepResolvedVars]; rw [List.append_assoc, List.singleton_append]
          have hget : (prevR ++ [[]]).getD (2 * k) [] = [] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hlenR), hlenR, Nat.sub_self]; rfl
          rw [hget]
        dsimp only
        rw [hmap_eq, hrun_eq]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | hjk
        · obtain ⟨h1, h2, h3⟩ := hjSpec j hjk
          have hltC : 2 * j + 1 < prevC.length := h1
          have hltR : 2 * j + 1 < prevR.length := by
            dsimp only [prevC, prevR] at h1 ⊢; rw [hlenC] at h1; rw [hlenR]; exact h1
          refine ⟨by rw [List.length_append]; omega, ?_, ?_⟩
          · rw [List.getElem?_append_left hltC]; exact h2
          · rw [mgt_getD_append_left hltR]; exact h3
        · subst hjk
          refine ⟨by rw [List.length_append, hlenC, List.length_cons, List.length_cons,
            List.length_nil]; omega, ?_, ?_⟩
          · rw [List.getElem?_append_right (by rw [hlenC]; omega), hlenC]
            have hsub : 2 * j + 1 - 2 * j = 1 := by omega
            rw [hsub]; rfl
          · rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by rw [hlenR]; omega), hlenR]
            have hsub : 2 * j + 1 - 2 * j = 1 := by omega
            rw [hsub]; rfl

private def translateGtStep {n : Nat} (G : SimpleGraphSpec n) :
    DAGResStep (n * n) → DAGResStep (n * n)
  | .axiomClause c =>
      if decide (c ∈ mgtCNF G) then .axiomClause c
      else
        match (List.finRange n).find? (fun i => decide (gtNoMaxClause n i = c)) with
        | some i => .weaken (2 * i.val + 1) c
        | none => .axiomClause c
  | .weaken idx c => .weaken (2 * n + idx) c
  | .resolve v iL iR c => .resolve v (2 * n + iL) (2 * n + iR) c

@[simp] private theorem translateGtStep_clause {n : Nat} (G : SimpleGraphSpec n)
    (s : DAGResStep (n * n)) :
    (translateGtStep G s).clause = s.clause := by
  cases s with
  | axiomClause c =>
      dsimp only [translateGtStep]
      split_ifs
      · rfl
      · cases (List.finRange n).find? (fun i => decide (gtNoMaxClause n i = c)) <;> rfl
  | weaken _ _ => rfl
  | resolve _ _ _ _ => rfl

private theorem gtSteps_translate_valid_regular {n : Nat} (G : SimpleGraphSpec n)
    (prefC : List (Clause (n * n))) (prefR : List (List (Fin (n * n))))
    (hprefC : prefC.length = 2 * n)
    (hprefR : prefR.length = 2 * n)
    (hnomax : ∀ i : Fin n, prefC[2 * i.val + 1]? = some (gtNoMaxClause n i) ∧ prefR.getD (2 * i.val + 1) [] = []) :
    ∀ (ss : List (DAGResStep (n * n))) (prev : List (Clause (n * n)))
      (prevR : List (List (Fin (n * n)))),
      prev.length = prevR.length →
      dagStepsValid (gtCNF n) prev ss = true →
      dagStepsRegular prevR ss = true →
      dagStepsValid (mgtCNF G) (prefC ++ prev) (ss.map (translateGtStep G)) = true ∧
      dagStepsRegular (prefR ++ prevR) (ss.map (translateGtStep G)) = true := by
  intro ss
  induction ss with
  | nil =>
      intro _ _ _ _ _; exact ⟨rfl, rfl⟩
  | cons s rest ih =>
      intro prev prevR hlen hval hreg; simp only [dagStepsValid, Bool.and_eq_true] at hval
      simp only [dagStepsRegular, Bool.and_eq_true] at hreg
      have hmap_clause : (translateGtStep G s).clause = s.clause := translateGtStep_clause G s
      have hstep_ok : (translateGtStep G s).isValid (mgtCNF G) (prefC ++ prev) = true ∧
          dagStepRegular (prefR ++ prevR) (translateGtStep G s) = true ∧
          dagStepResolvedVars (prefR ++ prevR) (translateGtStep G s) = dagStepResolvedVars prevR s := by
        cases s with
        | axiomClause c =>
            dsimp only [DAGResStep.isValid] at hval
            have hc_gt : c ∈ gtCNF n := of_decide_eq_true hval.1
            dsimp only [translateGtStep]
            by_cases hm : c ∈ mgtCNF G
            · simp only [decide_eq_true hm, ↓reduceIte]; exact ⟨decide_eq_true hm, rfl, rfl⟩
            · simp only [decide_eq_false hm, Bool.false_eq_true, ↓reduceIte]
              have hex : ∃ i : Fin n, gtNoMaxClause n i = c := by
                rcases gtCNF_mem_cases G hc_gt with hmem | ⟨i, rfl⟩
                · exact False.elim (hm hmem)
                · exact ⟨i, rfl⟩
              have hfind : ∃ i : Fin n,
                  (List.finRange n).find? (fun k => decide (gtNoMaxClause n k = c)) = some i ∧
                  gtNoMaxClause n i = c := by
                cases hf : (List.finRange n).find? (fun k => decide (gtNoMaxClause n k = c)) with
                | none =>
                    exfalso
                    obtain ⟨i, hi⟩ := hex
                    have hnone := List.find?_eq_none.mp hf i (List.mem_finRange i)
                    simp [hi] at hnone
                | some i =>
                    exact ⟨i, rfl, of_decide_eq_true
                      (List.find?_some (p := fun k => decide (gtNoMaxClause n k = c)) hf)⟩
              obtain ⟨i, hf, hic⟩ := hfind
              rw [hf]
              obtain ⟨hc_at, hr_at⟩ := hnomax i
              have hltC : 2 * i.val + 1 < prefC.length := by rw [hprefC]; omega
              have hltR : 2 * i.val + 1 < prefR.length := by rw [hprefR]; omega
              refine ⟨?_, ?_, ?_⟩
              · dsimp only [DAGResStep.isValid]
                rw [List.getElem?_append_left hltC, hc_at, hic, List.all_eq_true]
                intro l hl; exact decide_eq_true hl
              · dsimp only [dagStepRegular]
                rw [List.length_append]
                exact decide_eq_true (by omega)
              · dsimp only [dagStepResolvedVars]; rw [mgt_getD_append_left hltR, hr_at]
        | weaken idx c =>
            dsimp only [DAGResStep.isValid] at hval; dsimp only [dagStepRegular] at hreg
            have hlt_prev : idx < prevR.length := of_decide_eq_true hreg.1
            have hlt_C : idx < prev.length := by omega
            cases hget : prev[idx]? with
            | none => rw [hget] at hval; cases hval.1
            | some c₀ =>
                rw [hget] at hval; dsimp only [translateGtStep]
                refine ⟨?_, ?_, ?_⟩
                · dsimp only [DAGResStep.isValid]
                  rw [List.getElem?_append_right (by omega), hprefC, Nat.add_sub_cancel_left, hget]
                  exact hval.1
                · dsimp only [dagStepRegular]
                  rw [List.length_append, hprefR]
                  exact decide_eq_true (by omega)
                · dsimp only [dagStepResolvedVars]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
                    hprefR, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
        | resolve v iL iR c =>
            dsimp only [DAGResStep.isValid] at hval; simp only [dagStepRegular, Bool.and_eq_true] at hreg
            have hregL : iL < prevR.length := of_decide_eq_true hreg.1.1.1.1
            have hregR : iR < prevR.length := of_decide_eq_true hreg.1.1.1.2
            have hninL := hreg.1.1.2
            have hninR := hreg.1.2
            cases hL : prev[iL]? with
            | none => rw [hL] at hval; cases hval.1
            | some cL =>
                cases hR : prev[iR]? with
                | none => rw [hL, hR] at hval; cases hval.1
                | some cR =>
                    rw [hL, hR] at hval
                    have hgL : (prefR ++ prevR).getD (2 * n + iL) [] = prevR.getD iL [] := by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
                        hprefR, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
                    have hgR : (prefR ++ prevR).getD (2 * n + iR) [] = prevR.getD iR [] := by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
                        hprefR, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
                    dsimp only [translateGtStep]
                    refine ⟨?_, ?_, ?_⟩
                    · dsimp only [DAGResStep.isValid]
                      rw [List.getElem?_append_right (by omega), hprefC, Nat.add_sub_cancel_left,
                        List.getElem?_append_right (by omega), hprefC, Nat.add_sub_cancel_left,
                        hL, hR]
                      exact hval.1
                    · dsimp only [dagStepRegular]
                      rw [List.length_append, hprefR, hgL, hgR]; simp only [Bool.and_eq_true]
                      exact ⟨⟨⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩, hninL⟩, hninR⟩
                    · dsimp only [dagStepResolvedVars]; rw [hgL, hgR]
      obtain ⟨ih1, ih2⟩ := ih (prev ++ [s.clause]) (prevR ++ [dagStepResolvedVars prevR s])
        (by rw [List.length_append, List.length_append, hlen, List.length_singleton, List.length_singleton])
        hval.2 hreg.2
      simp only [List.map_cons, dagStepsValid, dagStepsRegular, Bool.and_eq_true]
      refine ⟨⟨hstep_ok.1, ?_⟩, ⟨hstep_ok.2.1, ?_⟩⟩
      · rw [hmap_clause, List.append_assoc]; exact ih1
      · rw [hstep_ok.2.2, List.append_assoc]; exact ih2

/-- **Stålmarck `O(n^3)` Regular Resolution Refutation of `MGT(G)`:**
For every `n ≥ 1` and every `SimpleGraphSpec n`, `mgtCNF G` admits a certified Regular
Resolution refutation of size `≤ 3 * n ^ 3 + 3 * n`. -/
def mgtCNF_regularRes_poly_refutation {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n) :
    { π : RegularResProof (mgtCNF G) // π.size ≤ 3 * n ^ 3 + 3 * n } := by
  let π_gt := searchROBPToRegularRes (gtSearchROBP n hn)
  have hgt_sz : π_gt.size ≤ 3 * n ^ 3 + n := by
    have heq : π_gt.size = (gtSearchROBP n hn).size := by
      dsimp only [π_gt, searchROBPToRegularRes, RegularResProof.size, SearchROBP.size]
      exact robpToDAGStepsAux_length [] (gtSearchROBP n hn).nodes
    rw [heq]; exact gtSearchROBP_size_le n hn
  let pref := mgtPrefixAux G n (le_refl n)
  let tail := π_gt.steps.map (translateGtStep G)
  let steps := pref ++ tail
  have hprefSpec := mgtPrefixAux_spec G n (le_refl n)
  let prefC := pref.map DAGResStep.clause
  let prefR := dagResolvedVarsRun [] pref
  have hlenPref : pref.length = 2 * n := mgtPrefixAux_length G n (le_refl n)
  have hlenC : prefC.length = 2 * n := by rw [List.length_map, hlenPref]
  have hlenR : prefR.length = 2 * n := by
    dsimp only [prefR]; rw [dagResolvedVarsRun_length, List.length_nil, Nat.zero_add, hlenPref]
  have htail := gtSteps_translate_valid_regular G prefC prefR hlenC hlenR
    (fun i => ⟨(hprefSpec.2.2 i.val i.isLt).2.1, (hprefSpec.2.2 i.val i.isLt).2.2⟩)
    π_gt.steps [] [] rfl π_gt.valid π_gt.regular
  rw [List.append_nil] at htail
  have hval : dagStepsValid (mgtCNF G) [] steps = true := by
    dsimp only [steps]; rw [dagStepsValid_append_local, hprefSpec.1, Bool.true_and, List.nil_append]; exact htail.1
  have hreg : dagStepsRegular [] steps = true := by
    dsimp only [steps]; rw [dagStepsRegular_append, hprefSpec.2.1, Bool.true_and]
    simpa only [List.append_nil] using htail.2
  have htail_ne : tail ≠ [] := by
    dsimp only [tail]
    intro hmt; exact π_gt.nonempty (List.map_eq_nil_iff.mp hmt)
  have hne : steps ≠ [] := List.append_ne_nil_of_right_ne_nil _ htail_ne
  have hlast : (steps.getLast hne).clause = [] := by
    dsimp only [steps]; rw [List.getLast_append_of_ne_nil _ htail_ne]
    have hmap_last : ∀ (f : DAGResStep (n * n) → DAGResStep (n * n))
        (xs : List (DAGResStep (n * n))) (hxs : xs ≠ []),
        ((xs.map f).getLast (mt List.map_eq_nil_iff.mp hxs)).clause = (f (xs.getLast hxs)).clause := by
      intro f xs hxs
      induction xs with
      | nil => exact absurd rfl hxs
      | cons x rest ih =>
          cases rest with
          | nil => rfl
          | cons y ys =>
              simp only [List.map_cons]; exact ih (List.cons_ne_nil y ys)
    have h1 := hmap_last (translateGtStep G) π_gt.steps π_gt.nonempty
    change ((tail).getLast htail_ne).clause = []
    have htail_eq : tail.getLast htail_ne =
        (π_gt.steps.map (translateGtStep G)).getLast (mt List.map_eq_nil_iff.mp π_gt.nonempty) :=
      rfl
    rw [htail_eq, h1, translateGtStep_clause]; exact π_gt.last_nil
  refine ⟨{ steps := steps, valid := hval, nonempty := hne, last_nil := hlast, regular := hreg }, ?_⟩
  change steps.length ≤ 3 * n ^ 3 + 3 * n; dsimp only [steps, tail]
  rw [List.length_append, hlenPref, List.length_map]
  change 2 * n + π_gt.size ≤ 3 * n ^ 3 + 3 * n; omega

/-- **Stålmarck `O(n^3)` `DAG` Resolution Refutation of `MGT(G)`:**
For every `n ≥ 1` and every `SimpleGraphSpec n`, `mgtCNF G` admits a `DAGResProof` of size
`≤ 3 * n ^ 3 + 3 * n`. -/
def mgtCNF_dagRes_poly_refutation {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n) :
    { π : DAGResProof (mgtCNF G) // π.size ≤ 3 * n ^ 3 + 3 * n } :=
  let r := mgtCNF_regularRes_poly_refutation G hn
  ⟨regularRes_to_dagRes r.1, r.2⟩

/-- **Constructive Unsatisfiability of `MGT(G)`:**
For every `n ≥ 1` and every `SimpleGraphSpec n`, `mgtCNF G` is unsatisfiable. -/
theorem mgtCNF_unsat {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n) :
    (mgtCNF G).Unsatisfiable :=
  regularRes_sound (mgtCNF_regularRes_poly_refutation G hn).1

/-! ## Section 3: Explicit Connected `≤ 22`-Degree `(n / 2, 31)`-Vertex Expander Family -/

/-- Exterior vertex neighborhood of `U` in `G`: vertices outside `U` adjacent to at least one
vertex in `U`. -/
def extNbrs {n : Nat} (G : SimpleGraphSpec n) (U : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun v => decide (v ∉ U) && U.any (fun u => G.adj u v))

/-- Membership characterization for `extNbrs G U`. -/
theorem mem_extNbrs_iff {n : Nat} (G : SimpleGraphSpec n) (U : List (Fin n)) (v : Fin n) :
    v ∈ extNbrs G U ↔ v ∉ U ∧ ∃ u ∈ U, G.adj u v = true := by
  dsimp only [extNbrs]; rw [List.mem_filter]; simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
  exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨List.mem_finRange v, h1, h2⟩⟩

/-- `(n / 2, C_exp)`-vertex-expansion predicate on a `SimpleGraphSpec n`: every nonempty
duplicate-free set `U` of size `≤ n / 2` satisfies `U.length ≤ C_exp * (extNbrs G U).length`. -/
def IsGraphVertexExpander {n : Nat} (G : SimpleGraphSpec n) (C_exp : Nat) : Prop :=
  ∀ U : List (Fin n), U.Nodup → 1 ≤ U.length → U.length ≤ n / 2 → U.length ≤ C_exp * (extNbrs G U).length

/-- Reachability inside vertex subset `S : Fin n → Bool` in `G`. -/
inductive GraphReachIn {n : Nat} (G : SimpleGraphSpec n) (S : Fin n → Bool) :
    Fin n → Fin n → Prop where
  | refl {u : Fin n} (hu : S u = true) : GraphReachIn G S u u
  | step {u v w : Fin n} (hu : S u = true) (hadj : G.adj u v = true)
      (hrest : GraphReachIn G S v w) : GraphReachIn G S u w

/-- Connectivity of a `SimpleGraphSpec n`: every vertex reaches every other vertex. -/
def GraphConnected {n : Nat} (G : SimpleGraphSpec n) : Prop := ∀ u v : Fin n, GraphReachIn G (fun _ => true) u v

/-- `GraphReachIn` is transitive. -/
theorem GraphReachIn.trans {n : Nat} {G : SimpleGraphSpec n} {S : Fin n → Bool}
    {u v w : Fin n} (h1 : GraphReachIn G S u v) (h2 : GraphReachIn G S v w) :
    GraphReachIn G S u w := by
  induction h1 with
  | refl _ => exact h2
  | step hu hadj _ ih => exact GraphReachIn.step hu hadj (ih h2)

/-- `GraphReachIn` is symmetric by symmetry of `G.adj`. -/
theorem GraphReachIn.symm {n : Nat} {G : SimpleGraphSpec n} {S : Fin n → Bool}
    {u v : Fin n} (h : GraphReachIn G S u v) : GraphReachIn G S v u := by
  induction h with
  | refl hu => exact GraphReachIn.refl hu
  | @step a b c ha hadj hbc ih =>
      have hb : S b = true := by cases hbc <;> assumption
      exact ih.trans (GraphReachIn.step hb ((G.symm a b).symm ▸ hadj) (GraphReachIn.refl ha))

/-- Undirected `n`-cycle adjacency on `Fin n` (`n ≥ 3`). -/
def cycleAdj (n : Nat) (u v : Fin n) : Bool := decide ((u.val + 1) % n = v.val) || decide ((v.val + 1) % n = u.val)

/-- Length bound for a duplicate-free list contained in an arbitrary list. -/
theorem mgt_nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, l₂, hnd, hsub => by
      obtain ⟨hx_nin, hxs⟩ := List.nodup_cons.mp hnd
      have hx2 : x ∈ l₂ := hsub x List.mem_cons_self
      have hsub' : ∀ z ∈ xs, z ∈ l₂.erase x := fun z hz => by
        have hzx : z ≠ x := fun h => hx_nin (h ▸ hz)
        exact List.mem_erase_of_ne hzx |>.mpr (hsub z (List.mem_cons_of_mem x hz))
      have hle := mgt_nodup_length_le_of_subset xs (l₂.erase x) hxs hsub'
      have hx_len : (l₂.erase x).length + 1 = l₂.length := by
        clear hnd hsub hsub' hle hxs hx_nin xs
        induction l₂ with
        | nil => cases hx2
        | cons y ys ih =>
            dsimp only [List.erase]
            by_cases hyx : y = x
            · simp [hyx]
            · rw [beq_false_of_ne hyx, List.length_cons, List.length_cons]
              have hx' : x ∈ ys := (List.mem_cons.mp hx2).resolve_left (Ne.symm hyx)
              have h_ih := ih hx'
              omega
      rw [List.length_cons]; omega

/-- Any cycle-containing graph has `≥ 1` exterior neighbor for every nonempty proper subset `U`. -/
theorem cycle_extNbrs_pos {n : Nat} (hn : 3 ≤ n) (G : SimpleGraphSpec n)
    (hcyc : ∀ u v : Fin n, u ≠ v → cycleAdj n u v = true → G.adj u v = true)
    (U : List (Fin n)) (hnd : U.Nodup) (hne : 1 ≤ U.length) (hlt : U.length < n) :
    1 ≤ (extNbrs G U).length := by
  have hex_mem : ∃ u : Fin n, u ∈ U := by
    cases U with
    | nil => cases hne
    | cons u _ => exact ⟨u, List.mem_cons_self⟩
  have hex_out : ∃ w : Fin n, w ∉ U := by
    by_contra hall
    have hsub : ∀ w ∈ List.finRange n, w ∈ U := fun w _ => by
      by_contra hnw; exact hall ⟨w, hnw⟩
    have hle := mgt_nodup_length_le_of_subset _ _ (List.nodup_finRange n) hsub
    rw [List.length_finRange] at hle; omega
  obtain ⟨u, hu⟩ := hex_mem
  obtain ⟨w, hw⟩ := hex_out
  let step : Nat → Fin n := fun k => ⟨(u.val + k) % n, Nat.mod_lt _ (by omega)⟩
  have hstep_w : ∃ k : Nat, k < n ∧ step k ∉ U := by
    let diff := (w.val + n - u.val) % n
    refine ⟨diff, Nat.mod_lt _ (by omega), ?_⟩
    have hval : (u.val + diff) % n = w.val := by
      dsimp only [diff]; rw [Nat.add_mod u.val ((w.val + n - u.val) % n) n, Nat.mod_mod, ← Nat.add_mod]
      have hsum : u.val + (w.val + n - u.val) = w.val + n := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt w.isLt]
    have hst : step diff = w := Fin.ext hval
    rw [hst]; exact hw
  have hfind_step : ∀ m : Nat, m < n → step m ∉ U →
      ∃ k : Nat, k < m ∧ step k ∈ U ∧ step (k + 1) ∉ U := by
    intro m
    induction m with
    | zero =>
        intro _ hm
        exfalso
        have h0 : step 0 = u := Fin.ext (by simp [step, Nat.mod_eq_of_lt u.isLt])
        rw [h0] at hm; exact hm hu
    | succ m ih =>
        intro hmlt hm_out
        by_cases hm_in : step m ∈ U
        · exact ⟨m, Nat.lt_succ_self m, hm_in, hm_out⟩
        · obtain ⟨k, hkm, hk_in, hk_out⟩ := ih (by omega) hm_in
          exact ⟨k, Nat.lt_trans hkm (Nat.lt_succ_self m), hk_in, hk_out⟩
  obtain ⟨m, hm1, hm2⟩ := hstep_w
  obtain ⟨k, _, hk_in, hk_out⟩ := hfind_step m hm1 hm2
  have hne_kn : step k ≠ step (k + 1) := by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp only [step] at hv
    have hmod : ((u.val + k) % n + 1) % n = (u.val + (k + 1)) % n := by
      rw [Nat.add_mod ((u.val + k) % n) 1 n, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rw [← hmod] at hv
    set a := (u.val + k) % n
    have ha : a < n := Nat.mod_lt _ (by omega)
    by_cases ha1 : a + 1 < n
    · rw [Nat.mod_eq_of_lt ha1] at hv; omega
    · have : a + 1 = n := by omega
      rw [this, Nat.mod_self] at hv; omega
  have hcyc_k : cycleAdj n (step k) (step (k + 1)) = true := by
    dsimp only [cycleAdj]
    apply Bool.or_eq_true _ _ |>.mpr
    left
    apply decide_eq_true
    dsimp only [step]; rw [Nat.add_mod ((u.val + k) % n) 1 n, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hadj_k : G.adj (step k) (step (k + 1)) = true := hcyc _ _ hne_kn hcyc_k
  have hex_mem_nbr : step (k + 1) ∈ extNbrs G U :=
    (mem_extNbrs_iff G U (step (k + 1))).mpr ⟨hk_out, step k, hk_in, hadj_k⟩
  exact List.length_pos_of_mem hex_mem_nbr

/-- Every cycle-containing graph on `n ≥ 3` vertices is connected. -/
theorem cycle_graph_connected {n : Nat} (hn : 3 ≤ n) (G : SimpleGraphSpec n)
    (hcyc : ∀ u v : Fin n, u ≠ v → cycleAdj n u v = true → G.adj u v = true) :
    GraphConnected G := by
  intro u v
  have hstep1 : ∀ (x : Fin n), GraphReachIn G (fun _ => true) x
      ⟨(x.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := fun x => by
    let y : Fin n := ⟨(x.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hne : x ≠ y := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp only [y] at hv
      by_cases hx1 : x.val + 1 < n
      · rw [Nat.mod_eq_of_lt hx1] at hv; omega
      · have : x.val + 1 = n := by omega
        rw [this, Nat.mod_self] at hv; omega
    have hc : cycleAdj n x y = true := by
      dsimp only [cycleAdj]; exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))
    exact GraphReachIn.step rfl (hcyc x y hne hc) (GraphReachIn.refl rfl)
  have hwalk : ∀ (k : Nat) (x : Fin n),
      GraphReachIn G (fun _ => true) x ⟨(x.val + k) % n, Nat.mod_lt _ (by omega)⟩ := by
    intro k
    induction k with
    | zero =>
        intro x
        have heq : (⟨(x.val + 0) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = x :=
          Fin.ext (by simp [Nat.mod_eq_of_lt x.isLt])
        rw [heq]; exact GraphReachIn.refl rfl
    | succ k ih =>
        intro x
        have hk := ih x
        have hs := hstep1 ⟨(x.val + k) % n, Nat.mod_lt _ (by omega)⟩
        have heq : (⟨((x.val + k) % n + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
            ⟨(x.val + (k + 1)) % n, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext
          dsimp only
          rw [Nat.add_mod ((x.val + k) % n) 1 n, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        rw [← heq]; exact hk.trans hs
  let d := (v.val + n - u.val) % n
  have hreach := hwalk d u
  have heq : (⟨(u.val + d) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = v := by
    apply Fin.ext
    dsimp only [d]; rw [Nat.add_mod u.val ((v.val + n - u.val) % n) n, Nat.mod_mod, ← Nat.add_mod]
    have hsum : u.val + (v.val + n - u.val) = v.val + n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
  rw [heq] at hreach; exact hreach

/-- Computable bijection enumeration: all duplicate-free injective mappings `dom → avail`
represented as association lists `List (Fin n × Fin n)`. -/
def allBijMaps {n : Nat} : List (Fin n) → List (Fin n) → List (List (Fin n × Fin n))
  | [], _ => [[]]
  | u :: us, avail =>
      avail.flatMap fun v =>
        (allBijMaps us (avail.erase v)).map (fun f => (u, v) :: f)

private theorem length_erase_mem {α : Type} [DecidableEq α] {x : α} :
    ∀ {xs : List α}, x ∈ xs → (xs.erase x).length = xs.length - 1
  | [], h => by cases h
  | y :: ys, h => by
      dsimp only [List.erase]
      by_cases hxy : y = x
      · simp [hxy]
      · have hne : (y == x) = false := beq_false_of_ne hxy
        rw [hne]
        have hx : x ∈ ys := (List.mem_cons.mp h).resolve_left (Ne.symm hxy)
        have hpos : 0 < ys.length := List.length_pos_of_mem hx
        simp only [List.length_cons, length_erase_mem hx]; omega

private theorem nodup_erase_of_nodup {α : Type} [DecidableEq α] (x : α) :
    ∀ {xs : List α}, xs.Nodup → (xs.erase x).Nodup
  | [], _ => List.nodup_nil
  | y :: ys, hnd => by
      obtain ⟨hny, hys⟩ := List.nodup_cons.mp hnd
      dsimp only [List.erase]
      by_cases hxy : y = x
      · simp [hxy, hys]
      · have hne : (y == x) = false := beq_false_of_ne hxy
        rw [hne]
        refine List.nodup_cons.mpr ⟨fun hmem => hny (List.mem_of_mem_erase hmem), nodup_erase_of_nodup x hys⟩

private theorem mem_erase_iff_nodup {α : Type} [DecidableEq α] {x z : α} :
    ∀ {xs : List α}, xs.Nodup → (z ∈ xs.erase x ↔ z ∈ xs ∧ z ≠ x)
  | [], _ => by simp
  | y :: ys, hnd => by
      obtain ⟨hny, hys⟩ := List.nodup_cons.mp hnd
      dsimp only [List.erase]
      by_cases hyx : y = x
      · subst hyx
        simp only [beq_self_eq_true, List.mem_cons]
        exact ⟨fun h => ⟨Or.inr h, fun he => hny (he ▸ h)⟩,
          fun ⟨h1, h2⟩ => h1.resolve_left h2⟩
      · have hne : (y == x) = false := beq_false_of_ne hyx
        rw [hne]; simp only [List.mem_cons, mem_erase_iff_nodup hys]
        constructor
        · rintro (rfl | ⟨hz, hzx⟩)
          · exact ⟨Or.inl rfl, hyx⟩
          · exact ⟨Or.inr hz, hzx⟩
        · rintro ⟨(rfl | hz), hzx⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hz, hzx⟩

/-- Exact cardinality of `allBijMaps dom avail`: `fallPow avail.length dom.length`. -/
theorem allBijMaps_length {n : Nat} :
    ∀ (dom avail : List (Fin n)), avail.Nodup → (allBijMaps dom avail).length = fallPow avail.length dom.length
  | [], avail, _ => by simp [allBijMaps, fallPow]
  | u :: us, avail, hav => by
      dsimp only [allBijMaps, fallPow, List.length_cons]
      have hflat : ∀ (xs : List (Fin n)), (∀ v ∈ xs, v ∈ avail) →
          (xs.flatMap fun v => (allBijMaps us (avail.erase v)).map (fun f => (u, v) :: f)).length =
            xs.length * fallPow (avail.length - 1) us.length := by
        intro xs hsub
        induction xs with
        | nil => simp
        | cons v vs ih =>
            have hv : v ∈ avail := hsub v List.mem_cons_self
            rw [List.flatMap_cons, List.length_append, List.length_map,
              allBijMaps_length us (avail.erase v) (nodup_erase_of_nodup v hav),
              length_erase_mem hv, ih (fun z hz => hsub z (List.mem_cons_of_mem v hz)),
              List.length_cons]
            ring
      rw [hflat avail (fun _ h => h)]
      cases hlen : avail.length with
      | zero => simp [fallPow]
      | succ m =>
          simp only [Nat.add_sub_cancel]; exact (fallPow_succ_succ m us.length).symm

private theorem filter_flatMap_length {α β : Type} (xs : List α) (f : α → List β)
    (p : β → Bool) :
    ((xs.flatMap f).filter p).length = (xs.map fun x => ((f x).filter p).length).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.flatMap_cons, List.filter_append, List.length_append, ih, List.map_cons, List.sum_cons]

private theorem mem_allBijMaps_spec {n : Nat} :
    ∀ (dom avail : List (Fin n)) (f : List (Fin n × Fin n)),
      avail.Nodup → f ∈ allBijMaps dom avail →
      f.map Prod.fst = dom ∧ (f.map Prod.snd).Nodup ∧ ∀ v ∈ f.map Prod.snd, v ∈ avail
  | [], avail, f, _, hf => by
      obtain rfl := List.mem_singleton.mp hf
      exact ⟨rfl, List.nodup_nil, fun _ h => nomatch h⟩
  | u :: us, avail, f, hav, hf => by
      obtain ⟨v, hv, hf1⟩ := List.mem_flatMap.mp hf
      obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf1
      obtain ⟨h1, h2, h3⟩ := mem_allBijMaps_spec us (avail.erase v) f₀ (nodup_erase_of_nodup v hav) hf₀
      refine ⟨by simp [h1], ?_, ?_⟩
      · simp only [List.map_cons]
        exact List.nodup_cons.mpr ⟨fun hmem =>
          ((mem_erase_iff_nodup hav).mp (h3 v hmem)).2 rfl, h2⟩
      · intro z hz
        simp only [List.map_cons, List.mem_cons] at hz
        rcases hz with rfl | hz0
        · exact hv
        · exact List.mem_of_mem_erase (h3 z hz0)

private def mapsInto {n : Nat} (U T : List (Fin n)) (f : List (Fin n × Fin n)) : Bool :=
  U.all fun u => f.any fun p => decide (p.1 = u) && decide (p.2 ∈ T)

private theorem erase_comm_nodup {α : Type} [DecidableEq α] (a b : α) :
    ∀ (xs : List α), (xs.erase a).erase b = (xs.erase b).erase a
  | [] => rfl
  | x :: xs => by
      dsimp only [List.erase]
      by_cases hxa : x = a <;> by_cases hxb : x = b
      · subst hxa; subst hxb; rfl
      · subst hxa; simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne hxb, List.erase]
      · subst hxb; simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne hxa, List.erase]
      · simp only [beq_false_of_ne hxa, beq_false_of_ne hxb, List.erase]; rw [erase_comm_nodup a b xs]

private theorem nodup_flatMap_mgt {α β : Type} {l : List α} {f : α → List β}
    (hnd : l.Nodup) (hf : ∀ x ∈ l, (f x).Nodup)
    (hdisj : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ b ∈ f x, b ∉ f y) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hf x List.mem_cons_self,
        ih hxs (fun y hy => hf y (List.mem_cons_of_mem x hy))
          (fun a ha b hb hne z hza => hdisj a (List.mem_cons_of_mem x ha)
            b (List.mem_cons_of_mem x hb) hne z hza), ?_⟩
      intro a ha b hb heq
      obtain ⟨y, hy, hby⟩ := List.mem_flatMap.mp hb
      have hne : x ≠ y := fun h => hx (h ▸ hy)
      exact hdisj x List.mem_cons_self y (List.mem_cons_of_mem x hy) hne a ha (heq ▸ hby)

private theorem allBijMaps_nodup {n : Nat} :
    ∀ (dom avail : List (Fin n)), avail.Nodup → (allBijMaps dom avail).Nodup
  | [], _, _ => List.nodup_singleton []
  | u :: us, avail, hav => by
      dsimp only [allBijMaps]
      refine nodup_flatMap_mgt hav ?_ ?_
      · intro v _
        exact (allBijMaps_nodup us (avail.erase v) (nodup_erase_of_nodup v hav)).map
          (fun _ _ h => (List.cons.inj h).2)
      · intro v1 _ v2 _ hne b hb1 hb2
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb1
        obtain ⟨_, _, hcons⟩ := List.mem_map.mp hb2
        have hp := (List.cons.inj hcons).1
        exact hne (Prod.mk.inj hp).2.symm

private theorem nodup_map_on_mgt {α β : Type} {g : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, g x = g y → x = y) → (l.map g).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hinj => by
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, nodup_map_on_mgt hxs (fun a ha b hb h =>
        hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) h)⟩
      intro hmem
      obtain ⟨y, hy, hgy⟩ := List.mem_map.mp hmem
      have hxy := hinj y (List.mem_cons_of_mem x hy) x List.mem_cons_self hgy
      exact hx (hxy ▸ hy)

private theorem allBijMaps_swap_filter {n : Nat} (a b : Fin n) (us avail : List (Fin n))
    (U T : List (Fin n)) (hav : avail.Nodup) :
    ((allBijMaps (a :: b :: us) avail).filter (mapsInto U T)).length =
      ((allBijMaps (b :: a :: us) avail).filter (mapsInto U T)).length := by
  let g : List (Fin n × Fin n) → List (Fin n × Fin n)
    | (x1, v1) :: (x2, v2) :: rest => (x2, v2) :: (x1, v1) :: rest
    | other => other
  have hswap_in : ∀ f ∈ allBijMaps (a :: b :: us) avail,
      g f ∈ allBijMaps (b :: a :: us) avail ∧ mapsInto U T (g f) = mapsInto U T f := by
    intro f hf; dsimp only [allBijMaps] at hf
    obtain ⟨va, hva, hf1⟩ := List.mem_flatMap.mp hf
    obtain ⟨f1, hf1_mem, rfl⟩ := List.mem_map.mp hf1
    obtain ⟨vb, hvb, hf2⟩ := List.mem_flatMap.mp hf1_mem
    obtain ⟨f0, hf0_mem, rfl⟩ := List.mem_map.mp hf2
    obtain ⟨hvb_av, hne_ba⟩ := (mem_erase_iff_nodup hav).mp hvb
    have hva_er : va ∈ avail.erase vb := (mem_erase_iff_nodup hav).mpr ⟨hva, hne_ba.symm⟩
    have hf0' : f0 ∈ allBijMaps us ((avail.erase vb).erase va) := by rwa [erase_comm_nodup vb va avail]
    have hg_mem : (b, vb) :: (a, va) :: f0 ∈ allBijMaps (b :: a :: us) avail := by
      dsimp only [allBijMaps]; exact List.mem_flatMap.mpr ⟨vb, hvb_av, List.mem_map.mpr
        ⟨(a, va) :: f0, List.mem_flatMap.mpr ⟨va, hva_er, List.mem_map.mpr ⟨f0, hf0', rfl⟩⟩, rfl⟩⟩
    have hmap_eq : mapsInto U T ((b, vb) :: (a, va) :: f0) =
        mapsInto U T ((a, va) :: (b, vb) :: f0) := by
      dsimp only [mapsInto]
      congr 1; funext u
      simp only [List.any_cons, Bool.or_left_comm, Bool.or_comm, Bool.or_assoc]
    exact ⟨hg_mem, hmap_eq⟩
  have hswap_in' : ∀ f ∈ allBijMaps (b :: a :: us) avail,
      g f ∈ allBijMaps (a :: b :: us) avail ∧ mapsInto U T (g f) = mapsInto U T f := by
    intro f hf; dsimp only [allBijMaps] at hf
    obtain ⟨vb, hvb, hf1⟩ := List.mem_flatMap.mp hf
    obtain ⟨f1, hf1_mem, rfl⟩ := List.mem_map.mp hf1
    obtain ⟨va, hva, hf2⟩ := List.mem_flatMap.mp hf1_mem
    obtain ⟨f0, hf0_mem, rfl⟩ := List.mem_map.mp hf2
    obtain ⟨hva_av, hne_ab⟩ := (mem_erase_iff_nodup hav).mp hva
    have hvb_er : vb ∈ avail.erase va := (mem_erase_iff_nodup hav).mpr ⟨hvb, hne_ab.symm⟩
    have hf0' : f0 ∈ allBijMaps us ((avail.erase va).erase vb) := by rwa [erase_comm_nodup va vb avail]
    have hg_mem : (a, va) :: (b, vb) :: f0 ∈ allBijMaps (a :: b :: us) avail := by
      dsimp only [allBijMaps]; exact List.mem_flatMap.mpr ⟨va, hva_av, List.mem_map.mpr
        ⟨(b, vb) :: f0, List.mem_flatMap.mpr ⟨vb, hvb_er, List.mem_map.mpr ⟨f0, hf0', rfl⟩⟩, rfl⟩⟩
    have hmap_eq : mapsInto U T ((a, va) :: (b, vb) :: f0) =
        mapsInto U T ((b, vb) :: (a, va) :: f0) := by
      dsimp only [mapsInto]
      congr 1; funext u
      simp only [List.any_cons, Bool.or_left_comm, Bool.or_comm, Bool.or_assoc]
    exact ⟨hg_mem, hmap_eq⟩
  have hg_inv : ∀ f ∈ allBijMaps (a :: b :: us) avail, g (g f) = f := by
    intro f hf
    obtain ⟨va, _, hf1⟩ := List.mem_flatMap.mp hf
    obtain ⟨f1, hf1_mem, rfl⟩ := List.mem_map.mp hf1
    obtain ⟨vb, _, hf2⟩ := List.mem_flatMap.mp hf1_mem
    obtain ⟨f0, _, rfl⟩ := List.mem_map.mp hf2
    rfl
  have hg_inv' : ∀ f ∈ allBijMaps (b :: a :: us) avail, g (g f) = f := by
    intro f hf
    obtain ⟨vb, _, hf1⟩ := List.mem_flatMap.mp hf
    obtain ⟨f1, hf1_mem, rfl⟩ := List.mem_map.mp hf1
    obtain ⟨va, _, hf2⟩ := List.mem_flatMap.mp hf1_mem
    obtain ⟨f0, _, rfl⟩ := List.mem_map.mp hf2
    rfl
  let l1 := (allBijMaps (a :: b :: us) avail).filter (mapsInto U T)
  let l2 := (allBijMaps (b :: a :: us) avail).filter (mapsInto U T)
  have hnd1 : l1.Nodup := (allBijMaps_nodup (a :: b :: us) avail hav).filter _
  have hnd2 : l2.Nodup := (allBijMaps_nodup (b :: a :: us) avail hav).filter _
  have h12 : l1.length ≤ l2.length := by
    have hmap_nd : (l1.map g).Nodup := nodup_map_on_mgt hnd1 fun x hx y hy hxy => by
      have hx' := (List.mem_filter.mp hx).1
      have hy' := (List.mem_filter.mp hy).1
      calc x = g (g x) := (hg_inv x hx').symm
        _ = g (g y) := congrArg g hxy
        _ = y := hg_inv y hy'
    have hsub : ∀ z ∈ l1.map g, z ∈ l2 := by
      intro z hz
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hz
      obtain ⟨hf_mem, hf_ok⟩ := List.mem_filter.mp hf
      obtain ⟨hg_mem, hmap_eq⟩ := hswap_in f hf_mem
      exact List.mem_filter.mpr ⟨hg_mem, hmap_eq ▸ hf_ok⟩
    simpa [List.length_map] using mgt_nodup_length_le_of_subset _ _ hmap_nd hsub
  have h21 : l2.length ≤ l1.length := by
    have hmap_nd : (l2.map g).Nodup := nodup_map_on_mgt hnd2 fun x hx y hy hxy => by
      have hx' := (List.mem_filter.mp hx).1
      have hy' := (List.mem_filter.mp hy).1
      calc x = g (g x) := (hg_inv' x hx').symm
        _ = g (g y) := congrArg g hxy
        _ = y := hg_inv' y hy'
    have hsub : ∀ z ∈ l2.map g, z ∈ l1 := by
      intro z hz
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hz
      obtain ⟨hf_mem, hf_ok⟩ := List.mem_filter.mp hf
      obtain ⟨hg_mem, hmap_eq⟩ := hswap_in' f hf_mem
      exact List.mem_filter.mpr ⟨hg_mem, hmap_eq ▸ hf_ok⟩
    simpa [List.length_map] using mgt_nodup_length_le_of_subset _ _ hmap_nd hsub
  exact Nat.le_antisymm h12 h21

private theorem mapsInto_cons_of_not_mem {n : Nat} (x v : Fin n)
    (dom avail U T : List (Fin n)) (hav : avail.Nodup) (hx : x ∉ dom)
    (f : List (Fin n × Fin n)) (hf : f ∈ allBijMaps dom avail) :
    mapsInto U T ((x, v) :: f) =
      if x ∈ U then (if v ∈ T then mapsInto (U.filter (fun u => decide (u ≠ x))) T f else false)
      else mapsInto U T f := by
  have hno_x : ∀ p ∈ f, p.1 ≠ x := by
    intro p hp heq
    have h1 := (mem_allBijMaps_spec dom avail f hav hf).1
    have : p.1 ∈ f.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
    rw [h1, heq] at this; exact hx this
  by_cases hxU : x ∈ U
  · simp only [hxU, ↓reduceIte]
    by_cases hvT : v ∈ T
    · simp only [hvT, ↓reduceIte, mapsInto]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_filter, decide_eq_true_eq, List.any_cons,
        Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true]
      constructor
      · intro h u ⟨hu, hux⟩
        obtain hhd | ⟨p, hp, hpu, hpT⟩ := h u hu
        · exact absurd hhd.1.symm hux
        · exact ⟨p, hp, hpu, hpT⟩
      · intro h u hu
        by_cases hux : u = x
        · subst hux; exact Or.inl ⟨rfl, hvT⟩
        · exact Or.inr (h u ⟨hu, hux⟩)
    · simp only [hvT, ↓reduceIte]
      apply Bool.eq_false_iff.mpr
      intro h; rw [mapsInto, List.all_eq_true] at h
      have hx' := h x hxU
      simp only [List.any_cons, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hx'
      rcases hx' with ⟨_, hv'⟩ | ⟨p, hp, hpx, _⟩
      · exact hvT hv'
      · exact hno_x p hp hpx
  · simp only [hxU, ↓reduceIte, mapsInto]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.any_cons, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, List.any_eq_true]
    constructor
    · intro h u hu
      rcases h u hu with ⟨hxu, _⟩ | hrest
      · exact absurd (hxu ▸ hu) hxU
      · exact hrest
    · intro h u hu; exact Or.inr (h u hu)

private theorem allBijMaps_perm_filter {n : Nat} :
    ∀ {dom₁ dom₂ : List (Fin n)}, dom₁.Perm dom₂ → dom₁.Nodup →
      ∀ (avail U T : List (Fin n)), avail.Nodup →
        ((allBijMaps dom₁ avail).filter (mapsInto U T)).length =
          ((allBijMaps dom₂ avail).filter (mapsInto U T)).length
  | [], [], .nil, _, _, _, _, _ => rfl
  | x :: l₁, _ :: l₂, .cons _ h, hnd, avail, U, T, hav => by
      obtain ⟨hx1, hl1⟩ := List.nodup_cons.mp hnd
      have hx2 : x ∉ l₂ := fun hx => hx1 (h.mem_iff.mpr hx)
      have hterm : ∀ v ∈ avail,
          (((allBijMaps l₁ (avail.erase v)).map (fun f => (x, v) :: f)).filter (mapsInto U T)).length =
          (((allBijMaps l₂ (avail.erase v)).map (fun f => (x, v) :: f)).filter (mapsInto U T)).length := by
        intro v _
        have hhelp : ∀ (l : List (Fin n)) (hl_no : x ∉ l),
            (((allBijMaps l (avail.erase v)).map (fun f => (x, v) :: f)).filter (mapsInto U T)).length =
            ((allBijMaps l (avail.erase v)).filter
              (fun f => if x ∈ U then (if v ∈ T then mapsInto (U.filter (fun u => decide (u ≠ x))) T f else false)
                else mapsInto U T f)).length := by
          intro l hl_no; rw [List.filter_map, List.length_map]
          congr 1
          exact List.filter_congr fun f hf =>
            mapsInto_cons_of_not_mem x v l (avail.erase v) U T (nodup_erase_of_nodup v hav) hl_no f hf
        rw [hhelp l₁ hx1, hhelp l₂ hx2]
        by_cases hxU : x ∈ U
        · simp only [hxU, ↓reduceIte]
          by_cases hvT : v ∈ T
          · simp only [hvT, ↓reduceIte]
            exact allBijMaps_perm_filter h hl1 (avail.erase v)
              (U.filter (fun u => decide (u ≠ x))) T (nodup_erase_of_nodup v hav)
          · simp only [hvT, ↓reduceIte, List.filter_false]
        · simp only [hxU, ↓reduceIte]
          exact allBijMaps_perm_filter h hl1 (avail.erase v) U T (nodup_erase_of_nodup v hav)
      dsimp only [allBijMaps]; rw [filter_flatMap_length, filter_flatMap_length]
      congr 1
      exact List.map_congr_left hterm
  | _, _, .swap x y l, _, avail, U, T, hav =>
      allBijMaps_swap_filter y x l avail U T hav
  | l₁, l₃, .trans h12 h23, hnd1, avail, U, T, hav => by
      have hnd2 : _ := h12.nodup_iff.mp hnd1
      exact (allBijMaps_perm_filter h12 hnd1 avail U T hav).trans (allBijMaps_perm_filter h23 hnd2 avail U T hav)

private theorem perm_of_nodup_subset_mgt {α : Type} [DecidableEq α] :
    ∀ (U dom : List α), U.Nodup → dom.Nodup → (∀ u ∈ U, u ∈ dom) →
      ∃ rest : List α, dom.Perm (U ++ rest) ∧ (U ++ rest).Nodup
  | [], dom, _, hdom, _ => ⟨dom, List.Perm.refl dom, hdom⟩
  | u :: us, dom, hU, hdom, hsub => by
      obtain ⟨hu, hus⟩ := List.nodup_cons.mp hU
      have hsub' : ∀ z ∈ us, z ∈ dom.erase u := fun z hz =>
        (mem_erase_iff_nodup hdom).mpr ⟨hsub z (List.mem_cons_of_mem u hz), fun h => hu (h ▸ hz)⟩
      obtain ⟨rest, hperm, _⟩ := perm_of_nodup_subset_mgt us (dom.erase u) hus (nodup_erase_of_nodup u hdom) hsub'
      have hperm' : dom.Perm ((u :: us) ++ rest) :=
        (List.perm_cons_erase (hsub u List.mem_cons_self)).trans (List.Perm.cons u hperm)
      exact ⟨rest, hperm', hperm'.nodup_iff.mp hdom⟩

private theorem fallPow_mono_left_mgt {A₁ A₂ : Nat} (hA : A₁ ≤ A₂) :
    ∀ k : Nat, fallPow A₁ k ≤ fallPow A₂ k
  | 0 => Nat.le_refl 1
  | k + 1 =>
      Nat.mul_le_mul (fallPow_mono_left_mgt hA k) (Nat.sub_le_sub_right hA k)

private theorem fallPow_add_mgt (A u : Nat) :
    ∀ r : Nat, fallPow A (u + r) = fallPow A u * fallPow (A - u) r
  | 0 => by simp [fallPow]
  | r + 1 => by
      rw [← Nat.add_assoc, fallPow, fallPow_add_mgt A u r, fallPow, Nat.mul_assoc]
      congr 2; omega

private theorem filter_length_le_mgt {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length ≤ l.length
  | [] => Nat.le_refl 0
  | x :: xs => by
      rw [List.filter_cons]
      cases p x
      · exact Nat.le_succ_of_le (filter_length_le_mgt p xs)
      · exact Nat.succ_le_succ (filter_length_le_mgt p xs)

private theorem hitAvail_erase_le {n : Nat} (v : Fin n) (T avail : List (Fin n))
    (hav : avail.Nodup) (hv_av : v ∈ avail) (hv_T : v ∈ T) :
    ((avail.erase v).filter (fun z => decide (z ∈ T))).length ≤
      (avail.filter (fun z => decide (z ∈ T))).length - 1 := by
  have hv_in : v ∈ avail.filter (fun z => decide (z ∈ T)) := List.mem_filter.mpr ⟨hv_av, decide_eq_true hv_T⟩
  have hnd_er : ((avail.erase v).filter (fun z => decide (z ∈ T))).Nodup := (nodup_erase_of_nodup v hav).filter _
  have hle2 : ((avail.filter (fun z => decide (z ∈ T))).erase v).length =
      (avail.filter (fun z => decide (z ∈ T))).length - 1 := length_erase_mem hv_in
  have hsub2 : ∀ z ∈ ((avail.erase v).filter (fun z => decide (z ∈ T))),
      z ∈ (avail.filter (fun z => decide (z ∈ T))).erase v := by
    intro z hz
    obtain ⟨hz_er, hz_T⟩ := List.mem_filter.mp hz
    obtain ⟨hz_av, hzv⟩ := (mem_erase_iff_nodup hav).mp hz_er
    exact (mem_erase_iff_nodup (hav.filter _)).mpr ⟨List.mem_filter.mpr ⟨hz_av, hz_T⟩, hzv⟩
  have hcard := mgt_nodup_length_le_of_subset _ _ hnd_er hsub2
  rw [hle2] at hcard; exact hcard

private theorem sum_filter_ite_bound {α : Type} (p : α → Bool) (f : α → Nat) (M : Nat)
    (hf : ∀ x, p x = true → f x ≤ M) :
    ∀ xs : List α, (xs.map (fun x => if p x = true then f x else 0)).sum ≤ (xs.filter p).length * M
  | [] => by simp
  | x :: xs => by
      rw [List.map_cons, List.sum_cons, List.filter_cons]
      have ih := sum_filter_ite_bound p f M hf xs
      cases hpx : p x
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
      · simp only [↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul]
        have hx := hf x hpx
        omega

private theorem nodup_subset_filter_length_le {n : Nat} (avail T : List (Fin n))
    (hav : avail.Nodup) :
    (avail.filter (fun z => decide (z ∈ T))).length ≤ T.length := by
  refine mgt_nodup_length_le_of_subset _ _ (hav.filter _) ?_
  intro z hz; exact decide_eq_true_eq.mp (List.mem_filter.mp hz).2

private theorem sum_map_le_map {α : Type} (f g : α → Nat) :
    ∀ xs : List α, (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]; exact Nat.add_le_add (h x List.mem_cons_self)
        (sum_map_le_map f g xs fun z hz => h z (List.mem_cons_of_mem x hz))

private theorem allBijMaps_append_filter_le {n : Nat} :
    ∀ (U rest avail T : List (Fin n)), (U ++ rest).Nodup → avail.Nodup →
      ((allBijMaps (U ++ rest) avail).filter (mapsInto U T)).length ≤
        fallPow (avail.filter (fun z => decide (z ∈ T))).length U.length *
          fallPow (avail.length - U.length) rest.length
  | [], rest, avail, T, _, hav => by
      have hall : ∀ f ∈ allBijMaps rest avail, mapsInto [] T f = true := fun _ _ => rfl
      rw [List.nil_append, List.filter_congr hall, List.filter_true, allBijMaps_length rest avail hav]; simp [fallPow]
  | u :: us, rest, avail, T, hnd, hav => by
      obtain ⟨hu, hus⟩ := List.nodup_cons.mp hnd
      have hterm : ∀ v ∈ avail,
          (((allBijMaps (us ++ rest) (avail.erase v)).map (fun f => (u, v) :: f)).filter
            (mapsInto (u :: us) T)).length ≤
          if decide (v ∈ T) = true then
            fallPow ((avail.filter (fun z => decide (z ∈ T))).length - 1) us.length *
              fallPow (avail.length - 1 - us.length) rest.length
          else 0 := by
        intro v hv; rw [List.filter_map, List.length_map]
        have hcongr : ∀ f ∈ allBijMaps (us ++ rest) (avail.erase v),
            mapsInto (u :: us) T ((u, v) :: f) =
              if decide (v ∈ T) = true then mapsInto us T f else false := by
          intro f hf; rw [mapsInto_cons_of_not_mem u v (us ++ rest) (avail.erase v) (u :: us) T
            (nodup_erase_of_nodup v hav) hu f hf]
          have hmem_u : u ∈ u :: us := List.mem_cons_self
          simp only [hmem_u, ↓reduceIte]
          by_cases hvT : v ∈ T
          · simp only [hvT, decide_eq_true_eq, ↓reduceIte]
            congr 1
            rw [List.filter_cons, decide_eq_false (fun h => h rfl)]; simp only [Bool.false_eq_true, ↓reduceIte]
            exact List.filter_eq_self.mpr fun z hz =>
              decide_eq_true (fun h => hu (List.mem_append_left rest (h ▸ hz)))
          · simp [hvT]
        change ((allBijMaps (us ++ rest) (avail.erase v)).filter
          (fun f => mapsInto (u :: us) T ((u, v) :: f))).length ≤ _
        rw [List.filter_congr hcongr]
        by_cases hvT : v ∈ T
        · simp only [hvT, decide_eq_true_eq, ↓reduceIte]
          have hle := allBijMaps_append_filter_le us rest (avail.erase v) T hus (nodup_erase_of_nodup v hav)
          have h1 := fallPow_mono_left_mgt (hitAvail_erase_le v T avail hav hv hvT) us.length
          rw [length_erase_mem hv] at hle; exact hle.trans (Nat.mul_le_mul_right _ h1)
        · simp only [decide_eq_false hvT, Bool.false_eq_true, ↓reduceIte,
            List.filter_false, List.length_nil, Nat.zero_le]
      change ((avail.flatMap fun v => (allBijMaps (us ++ rest) (avail.erase v)).map
        (fun f => (u, v) :: f)).filter (mapsInto (u :: us) T)).length ≤ _
      rw [filter_flatMap_length]
      have hsum_le := sum_map_le_map
        (fun v => (((allBijMaps (us ++ rest) (avail.erase v)).map
          (fun f => (u, v) :: f)).filter (mapsInto (u :: us) T)).length)
        (fun v => if decide (v ∈ T) = true then
          fallPow ((avail.filter (fun z => decide (z ∈ T))).length - 1) us.length *
            fallPow (avail.length - 1 - us.length) rest.length
        else 0)
        avail hterm
      have hite := sum_filter_ite_bound (fun v => decide (v ∈ T))
        (fun _ => fallPow ((avail.filter (fun z => decide (z ∈ T))).length - 1) us.length *
          fallPow (avail.length - 1 - us.length) rest.length)
        (fallPow ((avail.filter (fun z => decide (z ∈ T))).length - 1) us.length *
          fallPow (avail.length - 1 - us.length) rest.length)
        (fun _ _ => Nat.le_refl _) avail
      have hbound := hsum_le.trans hite
      have hmul : (avail.filter (fun z => decide (z ∈ T))).length *
          (fallPow ((avail.filter (fun z => decide (z ∈ T))).length - 1) us.length *
            fallPow (avail.length - 1 - us.length) rest.length) =
          fallPow (avail.filter (fun z => decide (z ∈ T))).length (u :: us).length *
            fallPow (avail.length - (u :: us).length) rest.length := by
        rw [List.length_cons]
        have hsub_eq : avail.length - 1 - us.length = avail.length - (us.length + 1) := by omega
        rw [hsub_eq, ← Nat.mul_assoc]
        congr 1
        cases hk : (avail.filter (fun z => decide (z ∈ T))).length with
        | zero => simp [fallPow]
        | succ m =>
            simp only [Nat.add_sub_cancel]; exact (fallPow_succ_succ m us.length).symm
      exact hbound.trans (Nat.le_of_eq hmul)

private theorem fallPow_self_eq_fact : ∀ m : Nat, fallPow m m = m.factorial
  | 0 => rfl
  | m + 1 => by
      rw [fallPow_succ_succ m m, fallPow_self_eq_fact m, Nat.factorial_succ]

private theorem allBijMaps_count_mapsInto {n : Nat} (U T : List (Fin n))
    (hU : U.Nodup) (hsle : U.length ≤ n) :
    ((allBijMaps (List.finRange n) (List.finRange n)).filter (mapsInto U T)).length ≤
      fallPow T.length U.length * (n - U.length).factorial := by
  have hsub : ∀ u ∈ U, u ∈ List.finRange n := fun u _ => List.mem_finRange u
  obtain ⟨rest, hperm, hnd⟩ := perm_of_nodup_subset_mgt U (List.finRange n) hU (List.nodup_finRange n) hsub
  have heq := allBijMaps_perm_filter hperm (List.nodup_finRange n) (List.finRange n) U T (List.nodup_finRange n)
  have hle := allBijMaps_append_filter_le U rest (List.finRange n) T hnd (List.nodup_finRange n)
  have hlen_perm : (U ++ rest).length = n := by rw [← hperm.length_eq, List.length_finRange]
  have hrest_len : rest.length = n - U.length := by rw [List.length_append] at hlen_perm; omega
  rw [List.length_finRange] at hle; rw [hrest_len, fallPow_self_eq_fact] at hle
  have h1 := fallPow_mono_left_mgt
    (nodup_subset_filter_length_le (List.finRange n) T (List.nodup_finRange n)) U.length
  exact (Nat.le_of_eq heq).trans (hle.trans (Nat.mul_le_mul_right _ h1))

private def subsetsOfLenMGT {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (subsetsOfLenMGT k xs).map (x :: ·) ++ subsetsOfLenMGT (k + 1) xs

private theorem subsetsOfLenMGT_length {α : Type} :
    ∀ (k : Nat) (xs : List α), (subsetsOfLenMGT k xs).length = xs.length.choose k
  | 0, xs => by simp [subsetsOfLenMGT]
  | k + 1, [] => by simp [subsetsOfLenMGT]
  | k + 1, x :: xs => by
      rw [subsetsOfLenMGT, List.length_append, List.length_map,
        subsetsOfLenMGT_length k xs, subsetsOfLenMGT_length (k + 1) xs,
        List.length_cons, Nat.choose_succ_succ]

private theorem mem_subsetsOfLenMGT_iff {α : Type} :
    ∀ (k : Nat) (xs l : List α), l ∈ subsetsOfLenMGT k xs ↔ l.length = k ∧ l.Sublist xs
  | 0, xs, l => by
      simp only [subsetsOfLenMGT, List.mem_singleton]
      exact ⟨fun h => ⟨h ▸ rfl, h ▸ List.nil_sublist xs⟩,
        fun ⟨hlen, _⟩ => List.eq_nil_of_length_eq_zero hlen⟩
  | k + 1, [], l => by
      simp only [subsetsOfLenMGT, List.not_mem_nil, false_iff]
      rintro ⟨hlen, hsub⟩
      obtain rfl := List.sublist_nil.mp hsub
      simp at hlen
  | k + 1, x :: xs, l => by
      rw [subsetsOfLenMGT, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨l', hl', rfl⟩ | hl)
        · obtain ⟨hlen, hsub⟩ := (mem_subsetsOfLenMGT_iff k xs l').mp hl'
          exact ⟨by simp [hlen], List.Sublist.cons_cons x hsub⟩
        · obtain ⟨hlen, hsub⟩ := (mem_subsetsOfLenMGT_iff (k + 1) xs l).mp hl
          exact ⟨hlen, List.Sublist.cons x hsub⟩
      · rintro ⟨hlen, hsub⟩
        cases hsub with
        | cons _ hsub' =>
            exact Or.inr ((mem_subsetsOfLenMGT_iff (k + 1) xs l).mpr ⟨hlen, hsub'⟩)
        | @cons_cons l' _ _ hsub' =>
            refine Or.inl ⟨l', (mem_subsetsOfLenMGT_iff k xs l').mpr ⟨by simp_all, hsub'⟩, rfl⟩

private def allTuplesMGT {α : Type} : List α → Nat → List (List α)
  | _, 0 => [[]]
  | L, k + 1 => L.flatMap fun x => (allTuplesMGT L k).map (x :: ·)

private theorem allTuplesMGT_length {α : Type} (L : List α) :
    ∀ k : Nat, (allTuplesMGT L k).length = L.length ^ k
  | 0 => by simp [allTuplesMGT]
  | k + 1 => by
      rw [allTuplesMGT]
      have hflat : ∀ xs : List α,
          (xs.flatMap fun x => (allTuplesMGT L k).map (x :: ·)).length = xs.length * L.length ^ k := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs ih =>
            rw [List.flatMap_cons, List.length_append, List.length_map, allTuplesMGT_length L k, ih, List.length_cons]
            ring
      rw [hflat L, Nat.pow_succ, Nat.mul_comm]

private theorem mem_allTuplesMGT_iff {α : Type} (L : List α) :
    ∀ (k : Nat) (ps : List α), ps ∈ allTuplesMGT L k ↔ ps.length = k ∧ ∀ x ∈ ps, x ∈ L
  | 0, ps => by
      simp only [allTuplesMGT, List.mem_singleton]
      exact ⟨fun h => ⟨h ▸ rfl, fun _ hm => by subst h; cases hm⟩,
        fun ⟨hl, _⟩ => List.eq_nil_of_length_eq_zero hl⟩
  | k + 1, ps => by
      rw [allTuplesMGT, List.mem_flatMap]
      constructor
      · rintro ⟨x, hx, hps⟩
        obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp hps
        obtain ⟨hl, hall⟩ := (mem_allTuplesMGT_iff L k xs).mp hxs
        exact ⟨by simp [hl], fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hx
          · exact hall z hz'⟩
      · rintro ⟨hl, hall⟩
        cases ps with
        | nil => cases hl
        | cons x xs =>
            refine ⟨x, hall x List.mem_cons_self, List.mem_map.mpr ⟨xs,
              (mem_allTuplesMGT_iff L k xs).mpr ⟨by simp_all,
                fun z hz => hall z (List.mem_cons_of_mem x hz)⟩, rfl⟩⟩

private theorem filter_all_allTuplesMGT_length {α : Type} (L : List α) (q : α → Bool) :
    ∀ k : Nat, ((allTuplesMGT L k).filter (fun ps => ps.all q)).length = (L.filter q).length ^ k
  | 0 => by simp [allTuplesMGT, List.filter_cons]
  | k + 1 => by
      dsimp only [allTuplesMGT]; rw [filter_flatMap_length]
      have hterm : ∀ x : α,
          (((allTuplesMGT L k).map (x :: ·)).filter (fun ps => ps.all q)).length =
            if q x = true then (L.filter q).length ^ k else 0 := by
        intro x; rw [List.filter_map, List.length_map]
        change ((allTuplesMGT L k).filter (fun ps => (x :: ps).all q)).length = _
        by_cases hqx : q x = true
        · simp only [hqx, ↓reduceIte]
          have hceq : (fun ps : List α => ((x :: ps).all q)) = (fun ps : List α => q x && ps.all q) := rfl
          have hcong : ∀ ps ∈ allTuplesMGT L k, (q x && ps.all q) = ps.all q := fun _ _ => by
            simp [hqx]
          rw [hceq, List.filter_congr hcong, filter_all_allTuplesMGT_length L q k]
        · have hqf : q x = false := Bool.eq_false_iff.mpr hqx
          simp only [hqf, Bool.false_eq_true, ↓reduceIte]
          have hcong : ∀ ps ∈ allTuplesMGT L k, ((x :: ps).all q) = false := fun _ _ => by
            simp [hqf]
          rw [List.filter_congr hcong, List.filter_false, List.length_nil]
      have hmap : (L.map fun x => (((allTuplesMGT L k).map (x :: ·)).filter
          (fun ps => ps.all q)).length).sum =
          (L.map fun x => if q x = true then (L.filter q).length ^ k else 0).sum := by
        congr 1
        exact List.map_congr_left fun x _ => hterm x
      rw [hmap]
      clear hterm hmap
      have hsum : ∀ xs : List α,
          (xs.map fun x => if q x = true then (L.filter q).length ^ k else 0).sum =
            (xs.filter q).length * (L.filter q).length ^ k := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs ih =>
            rw [List.map_cons, List.sum_cons, List.filter_cons]
            cases hqx : q x
            · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
            · simp only [↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul, ih]; ring
      rw [hsum L, Nat.pow_succ, Nat.mul_comm]

private theorem pow_le_three_pow_mul_fact : ∀ k : Nat, k ^ k ≤ 3 ^ k * k.factorial
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
      have ih := pow_le_three_pow_mul_fact (k + 1)
      have hstep : (k + 2) ^ (k + 1) ≤ 3 * (k + 1) ^ (k + 1) := succ_pow_le_three_mul_pow (k + 1) (by omega)
      calc (k + 2) ^ (k + 2) = (k + 2) * (k + 2) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ (k + 2) * (3 * (k + 1) ^ (k + 1)) := Nat.mul_le_mul_left _ hstep
        _ ≤ (k + 2) * (3 * (3 ^ (k + 1) * (k + 1).factorial)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
        _ = 3 ^ (k + 2) * (k + 2).factorial := by rw [Nat.pow_succ 3 (k + 1), Nat.factorial_succ (k + 1)]; ring

private theorem choose_mul_pow_le_three_mul_pow (n k : Nat) :
    n.choose k * k ^ k ≤ (3 * n) ^ k := by
  have h1 : k.factorial * n.choose k = n.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose n k).symm
  have h2 : n.descFactorial k ≤ n ^ k := Nat.descFactorial_le_pow n k
  have h3 := pow_le_three_pow_mul_fact k
  have hkfact : 0 < k.factorial := Nat.factorial_pos k
  have hmul : k.factorial * (n.choose k * k ^ k) ≤ k.factorial * ((3 * n) ^ k) := by
    calc k.factorial * (n.choose k * k ^ k)
        = (k.factorial * n.choose k) * k ^ k := by ring
      _ = n.descFactorial k * k ^ k := by rw [h1]
      _ ≤ n ^ k * (3 ^ k * k.factorial) := Nat.mul_le_mul h2 h3
      _ = k.factorial * (3 * n) ^ k := by rw [Nat.mul_pow]; ring
  exact Nat.le_of_mul_le_mul_left hmul hkfact

private theorem pow_mul_fallPow_le : ∀ (s n t : Nat), t ≤ n →
    n ^ s * fallPow t s ≤ t ^ s * fallPow n s
  | 0, _, _, _ => by simp [fallPow]
  | s + 1, n, t, htn => by
      rw [fallPow, fallPow, Nat.pow_succ, Nat.pow_succ]
      have ih := pow_mul_fallPow_le s n t htn
      by_cases hts : t ≤ s
      · have htz : t - s = 0 := by omega
        rw [htz]; simp
      · have hst : s < t := Nat.lt_of_not_ge hts
        have h0 : n * (t - s) ≤ t * (n - s) := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_comm n t]
          exact Nat.sub_le_sub_left (Nat.mul_le_mul_right s htn) (t * n)
        calc n ^ s * n * (fallPow t s * (t - s))
            = (n ^ s * fallPow t s) * (n * (t - s)) := by ring
          _ ≤ (t ^ s * fallPow n s) * (t * (n - s)) := Nat.mul_le_mul ih h0
          _ = t ^ s * t * (fallPow n s * (n - s)) := by ring

private theorem four_mul_sq_lt_sixteen_pow : ∀ s : Nat, 2 ≤ s → 4 * s ^ 2 < 16 ^ s
  | 0, h => by cases h
  | 1, h => by omega
  | 2, _ => by decide
  | s + 3, _ => by
      have ih := four_mul_sq_lt_sixteen_pow (s + 2) (by omega)
      have hsq : 4 * (s + 3) ^ 2 ≤ 4 * (2 * (s + 2)) ^ 2 := by
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_left
        omega
      calc 4 * (s + 3) ^ 2 ≤ 4 * (2 * (s + 2)) ^ 2 := hsq
        _ = 4 * (4 * (s + 2) ^ 2) := by ring
        _ < 4 * 16 ^ (s + 2) := Nat.mul_lt_mul_of_pos_left ih (by omega)
        _ < 16 * 16 ^ (s + 2) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
        _ = 16 ^ (s + 3) := by ring

private theorem mgt_counting_bound {n s : Nat} (hn : 64 ≤ n) (hs1 : 32 ≤ s) (hs2 : s ≤ n / 2) :
    n * (n.choose s * n.choose (s / 16) * (fallPow (s + s / 16) s) ^ 10) < (fallPow n s) ^ 10 := by
  let t := s / 16
  let m := s + t
  have ht2 : 2 ≤ t := by dsimp [t]; omega
  have h16t : 16 * t ≤ s := by dsimp [t]; omega
  have hs_le_24t : s ≤ 24 * t := by dsimp [t] at *; omega
  have hm_le_2s : m ≤ 2 * s := by dsimp [m, t] at *; omega
  have hm32_le_17n : 32 * m ≤ 17 * n := by dsimp [m, t] at *; omega
  have hm_lt_n : m < n := by omega
  have hm_le_n : m ≤ n := hm_lt_n.le
  have hm_pos : 1 ≤ m := by omega
  have h6m3 : 6 * m ^ 3 ≤ n ^ 3 := by
    have hpow : (32 * m) ^ 3 ≤ (17 * n) ^ 3 := Nat.pow_le_pow_left hm32_le_17n 3
    have hconst : 6 * 17 ^ 3 ≤ 32 ^ 3 := by decide
    have hmul : 32 ^ 3 * (6 * m ^ 3) ≤ 32 ^ 3 * n ^ 3 := by
      calc 32 ^ 3 * (6 * m ^ 3) = 6 * (32 * m) ^ 3 := by rw [Nat.mul_pow]; ring
        _ ≤ 6 * (17 * n) ^ 3 := Nat.mul_le_mul_left 6 hpow
        _ = (6 * 17 ^ 3) * n ^ 3 := by rw [Nat.mul_pow]; ring
        _ ≤ 32 ^ 3 * n ^ 3 := Nat.mul_le_mul_right _ hconst
    exact Nat.le_of_mul_le_mul_left hmul (by decide)
  have h144m9 : 144 * m ^ 9 ≤ n ^ 9 := by
    have h144 : 144 ≤ 6 ^ 3 := by decide
    calc 144 * m ^ 9 ≤ 6 ^ 3 * (m ^ 3) ^ 3 := by
          rw [← Nat.pow_mul]; exact Nat.mul_le_mul_right _ h144
      _ = (6 * m ^ 3) ^ 3 := by rw [Nat.mul_pow]
      _ ≤ (n ^ 3) ^ 3 := Nat.pow_le_pow_left h6m3 3
      _ = n ^ 9 := by rw [← Nat.pow_mul]
  have h5s_lt : n * m ^ (5 * s) < n ^ (5 * s) := by
    by_cases hcase : n * 17 ^ (5 * s) < 32 ^ (5 * s)
    · have hpow : (32 * m) ^ (5 * s) ≤ (17 * n) ^ (5 * s) :=
        Nat.pow_le_pow_left hm32_le_17n (5 * s)
      have hmul : 32 ^ (5 * s) * (n * m ^ (5 * s)) < 32 ^ (5 * s) * n ^ (5 * s) := by
        calc 32 ^ (5 * s) * (n * m ^ (5 * s))
            = n * (32 * m) ^ (5 * s) := by rw [Nat.mul_pow]; ring
          _ ≤ n * (17 * n) ^ (5 * s) := Nat.mul_le_mul_left n hpow
          _ = (n * 17 ^ (5 * s)) * n ^ (5 * s) := by rw [Nat.mul_pow]; ring
          _ < 32 ^ (5 * s) * n ^ (5 * s) := Nat.mul_lt_mul_of_pos_right hcase (Nat.pow_pos (by omega))
      exact Nat.lt_of_mul_lt_mul_left hmul
    · have hge : 32 ^ (5 * s) ≤ n * 17 ^ (5 * s) := Nat.le_of_not_lt hcase
      have hc16 : 16 * 17 ^ 5 < 32 ^ 5 := by decide
      have h16s : 16 ^ s * 17 ^ (5 * s) < 32 ^ (5 * s) := by
        calc 16 ^ s * 17 ^ (5 * s)
            = (16 * 17 ^ 5) ^ s := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm 5 s]
          _ < (32 ^ 5) ^ s := Nat.pow_lt_pow_left hc16 (by omega)
          _ = 32 ^ (5 * s) := by rw [← Nat.pow_mul, Nat.mul_comm 5 s]
      have hn16 : 16 ^ s < n := Nat.lt_of_mul_lt_mul_right (h16s.trans_le hge)
      have hm2 : m ^ 2 < n := by
        calc m ^ 2 ≤ (2 * s) ^ 2 := Nat.pow_le_pow_left hm_le_2s 2
          _ = 4 * s ^ 2 := by ring
          _ < 16 ^ s := four_mul_sq_lt_sixteen_pow s (by omega)
          _ < n := hn16
      have hm_pow : m ^ (5 * s) < n ^ (5 * s - 1) := by
        have heq1 : m ^ (5 * s) = m ^ 2 * m ^ (5 * s - 2) := by rw [← Nat.pow_add]; congr 1; omega
        have heq2 : n ^ (5 * s - 1) = n * n ^ (5 * s - 2) := by rw [← Nat.pow_succ']; congr 1; omega
        rw [heq1, heq2]
        have hle_rem : m ^ (5 * s - 2) ≤ n ^ (5 * s - 2) := Nat.pow_le_pow_left hm_le_n _
        have hpos_rem : 0 < m ^ (5 * s - 2) := Nat.pow_pos (by omega)
        calc m ^ 2 * m ^ (5 * s - 2)
            < n * m ^ (5 * s - 2) := Nat.mul_lt_mul_of_pos_right hm2 hpos_rem
          _ ≤ n * n ^ (5 * s - 2) := Nat.mul_le_mul_left n hle_rem
      calc n * m ^ (5 * s) < n * n ^ (5 * s - 1) := Nat.mul_lt_mul_of_pos_left hm_pow (by omega)
        _ = n ^ (5 * s) := by rw [← Nat.pow_succ']; congr 1; omega
  have hrem_lt : n * m ^ (6 * s - 10 * t) < n ^ (6 * s - 10 * t) := by
    have hsplit_m : m ^ (6 * s - 10 * t) = m ^ (5 * s) * m ^ (s - 10 * t) := by rw [← Nat.pow_add]; congr 1; omega
    have hsplit_n : n ^ (6 * s - 10 * t) = n ^ (5 * s) * n ^ (s - 10 * t) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hsplit_m, hsplit_n]
    have hle_tail : m ^ (s - 10 * t) ≤ n ^ (s - 10 * t) := Nat.pow_le_pow_left hm_le_n _
    have hpos_tail : 0 < m ^ (s - 10 * t) := Nat.pow_pos (by omega)
    calc n * (m ^ (5 * s) * m ^ (s - 10 * t))
        = (n * m ^ (5 * s)) * m ^ (s - 10 * t) := by ring
      _ < n ^ (5 * s) * m ^ (s - 10 * t) := Nat.mul_lt_mul_of_pos_right h5s_lt hpos_tail
      _ ≤ n ^ (5 * s) * n ^ (s - 10 * t) := Nat.mul_le_mul_left _ hle_tail
  have hmid : n * 6 ^ s * 144 ^ t * m ^ (9 * s - t) < n ^ (9 * s - t) := by
    have h6s : 6 ^ s * m ^ (3 * s) ≤ n ^ (3 * s) := by
      calc 6 ^ s * m ^ (3 * s) = (6 * m ^ 3) ^ s := by
            rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm 3 s]
        _ ≤ (n ^ 3) ^ s := Nat.pow_le_pow_left h6m3 s
        _ = n ^ (3 * s) := by rw [← Nat.pow_mul, Nat.mul_comm 3 s]
    have h144t : 144 ^ t * m ^ (9 * t) ≤ n ^ (9 * t) := by
      calc 144 ^ t * m ^ (9 * t) = (144 * m ^ 9) ^ t := by
            rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm 9 t]
        _ ≤ (n ^ 9) ^ t := Nat.pow_le_pow_left h144m9 t
        _ = n ^ (9 * t) := by rw [← Nat.pow_mul, Nat.mul_comm 9 t]
    have hexp_m : m ^ (9 * s - t) = m ^ (3 * s) * m ^ (9 * t) * m ^ (6 * s - 10 * t) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have hexp_n : n ^ (9 * s - t) = n ^ (3 * s) * n ^ (9 * t) * n ^ (6 * s - 10 * t) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    rw [hexp_m, hexp_n]
    have hpos_mid : 0 < n ^ (3 * s) * n ^ (9 * t) := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    calc n * 6 ^ s * 144 ^ t * (m ^ (3 * s) * m ^ (9 * t) * m ^ (6 * s - 10 * t))
        = (6 ^ s * m ^ (3 * s)) * (144 ^ t * m ^ (9 * t)) * (n * m ^ (6 * s - 10 * t)) := by ring
      _ ≤ n ^ (3 * s) * n ^ (9 * t) * (n * m ^ (6 * s - 10 * t)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul h6s h144t)
      _ < n ^ (3 * s) * n ^ (9 * t) * n ^ (6 * s - 10 * t) := Nat.mul_lt_mul_of_pos_left hrem_lt hpos_mid
  have h10s : n * 3 ^ (s + t) * n ^ (s + t) * m ^ (10 * s) < s ^ s * t ^ t * n ^ (10 * s) := by
    have hm_s : 3 ^ s * m ^ s ≤ 6 ^ s * s ^ s := by
      calc 3 ^ s * m ^ s = (3 * m) ^ s := by rw [← Nat.mul_pow]
        _ ≤ (3 * (2 * s)) ^ s := Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hm_le_2s) s
        _ = (6 * s) ^ s := by congr 1; omega
        _ = 6 ^ s * s ^ s := Nat.mul_pow 6 s s
    have hm_t : 3 ^ t * m ^ t ≤ 144 ^ t * t ^ t := by
      calc 3 ^ t * m ^ t = (3 * m) ^ t := by rw [← Nat.mul_pow]
        _ ≤ (3 * (2 * (24 * t))) ^ t := Nat.pow_le_pow_left
              (Nat.mul_le_mul_left 3 (hm_le_2s.trans (Nat.mul_le_mul_left 2 hs_le_24t))) t
        _ = (144 * t) ^ t := by congr 1; omega
        _ = 144 ^ t * t ^ t := Nat.mul_pow 144 t t
    have hm10 : m ^ (10 * s) = m ^ s * m ^ t * m ^ (9 * s - t) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have hn10 : n ^ (10 * s) = n ^ (s + t) * n ^ (9 * s - t) := by rw [← Nat.pow_add]; congr 1; omega
    have hst_pos : 0 < s ^ s * t ^ t := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    have hn_st_pos : 0 < n ^ (s + t) := Nat.pow_pos (by omega)
    calc n * 3 ^ (s + t) * n ^ (s + t) * m ^ (10 * s)
        = n ^ (s + t) * (n * (3 ^ s * m ^ s) * (3 ^ t * m ^ t) * m ^ (9 * s - t)) := by
            rw [Nat.pow_add 3 s t, hm10]; ring
      _ ≤ n ^ (s + t) * (n * (6 ^ s * s ^ s) * (144 ^ t * t ^ t) * m ^ (9 * s - t)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left n hm_s) hm_t))
      _ = n ^ (s + t) * ((n * 6 ^ s * 144 ^ t * m ^ (9 * s - t)) * (s ^ s * t ^ t)) := by ring
      _ < n ^ (s + t) * (n ^ (9 * s - t) * (s ^ s * t ^ t)) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hmid hst_pos) hn_st_pos
      _ = s ^ s * t ^ t * n ^ (10 * s) := by rw [hn10]; ring
  have hscale : 0 < s ^ s * t ^ t * n ^ (10 * s) :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
  have hfall_n_pos : 0 < (fallPow n s) ^ 10 := by
    have h1 : ∀ k a : Nat, k ≤ a → 0 < fallPow a k := by
      intro k
      induction k with
      | zero => intro _ _; simp [fallPow]
      | succ k ih =>
          intro a hka; rw [fallPow]
          exact Nat.mul_pos (ih a (by omega)) (by omega)
    exact Nat.pow_pos (h1 s n (by omega))
  have hchs := choose_mul_pow_le_three_mul_pow n s
  have hcht := choose_mul_pow_le_three_mul_pow n t
  have hfp := Nat.pow_le_pow_left (pow_mul_fallPow_le s n m hm_le_n) 10
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hfp
  have hbig : (s ^ s * t ^ t * n ^ (10 * s)) *
      (n * (n.choose s * n.choose t * (fallPow m s) ^ 10)) <
      (s ^ s * t ^ t * n ^ (10 * s)) * (fallPow n s) ^ 10 := by
    calc (s ^ s * t ^ t * n ^ (10 * s)) *
          (n * (n.choose s * n.choose t * (fallPow m s) ^ 10))
        = n * ((n.choose s * s ^ s) * (n.choose t * t ^ t) * (n ^ (s * 10) * (fallPow m s) ^ 10)) := by
            rw [Nat.mul_comm s 10]; ring
      _ ≤ n * ((3 * n) ^ s * (3 * n) ^ t * (m ^ (s * 10) * (fallPow n s) ^ 10)) :=
            Nat.mul_le_mul_left n (Nat.mul_le_mul (Nat.mul_le_mul hchs hcht) hfp)
      _ = (n * 3 ^ (s + t) * n ^ (s + t) * m ^ (10 * s)) * (fallPow n s) ^ 10 := by
            rw [Nat.mul_pow 3 n s, Nat.mul_pow 3 n t, Nat.pow_add 3 s t, Nat.pow_add n s t, Nat.mul_comm s 10]; ring
      _ < (s ^ s * t ^ t * n ^ (10 * s)) * (fallPow n s) ^ 10 := Nat.mul_lt_mul_of_pos_right h10s hfall_n_pos
  exact Nat.lt_of_mul_lt_mul_left hbig

private def badMGTPerms (n : Nat) (ps : List (List (Fin n × Fin n))) : Bool :=
  (List.range (n / 2 + 1)).any fun s =>
    decide (32 ≤ s) &&
    (subsetsOfLenMGT s (List.finRange n)).any fun U =>
      (subsetsOfLenMGT (s / 16) (List.finRange n)).any fun T =>
        ps.all (mapsInto U (U ++ T))

private theorem exists_good_mgt_perms (n : Nat) (hn : 64 ≤ n) :
    ∃ ps ∈ allTuplesMGT (allBijMaps (List.finRange n) (List.finRange n)) 10, badMGTPerms n ps = false := by
  have hfilter_any : ∀ {α β : Type} (L : List α) (xs : List β) (p : β → α → Bool),
      (L.filter (fun a => xs.any (fun b => p b a))).length ≤ (xs.map (fun b => (L.filter (p b)).length)).sum := by
    intro α β L xs p
    induction xs with
    | nil => simp
    | cons x xs ih =>
        rw [List.map_cons, List.sum_cons]
        have hstep : (L.filter (fun a => (x :: xs).any (fun b => p b a))).length ≤
            (L.filter (p x)).length + (L.filter (fun a => xs.any (fun b => p b a))).length := by
          clear ih
          induction L with
          | nil => simp
          | cons a as ihl =>
              have h_any : ((x :: xs).any (fun b => p b a)) = (p x a || xs.any (fun b => p b a)) := rfl
              rw [List.filter_cons, List.filter_cons, List.filter_cons]; rw [h_any]
              rcases Bool.dichotomy (p x a) with hpx | hpx <;>
                rcases Bool.dichotomy (xs.any (fun b => p b a)) with hxs | hxs
              · simp [hpx, hxs] at ihl ⊢; exact ihl
              · simp [hpx, hxs] at ihl ⊢; omega
              · simp [hpx, hxs] at ihl ⊢; omega
              · simp [hpx, hxs] at ihl ⊢; omega
        exact hstep.trans (Nat.add_le_add_left ih _)
  let L := allBijMaps (List.finRange n) (List.finRange n)
  let Tup := allTuplesMGT L 10
  have hLlen : L.length = n.factorial := by
    dsimp [L]
    rw [allBijMaps_length (List.finRange n) (List.finRange n) (List.nodup_finRange n),
      List.length_finRange, fallPow_self_eq_fact]
  have hTupLen : Tup.length = n.factorial ^ 10 := by
    dsimp [Tup]; rw [allTuplesMGT_length, hLlen]
  have hTupPos : 0 < Tup.length := by rw [hTupLen]; exact Nat.pow_pos (Nat.factorial_pos n)
  have hbad_s : ∀ s ∈ List.range (n / 2 + 1),
      n * (Tup.filter (fun ps => decide (32 ≤ s) &&
        (subsetsOfLenMGT s (List.finRange n)).any fun U =>
          (subsetsOfLenMGT (s / 16) (List.finRange n)).any fun T =>
            ps.all (mapsInto U (U ++ T)))).length < Tup.length := by
    intro s hs_rng
    have hs_le : s ≤ n / 2 := Nat.lt_succ_iff.mp (List.mem_range.mp hs_rng)
    by_cases hs32 : 32 ≤ s
    · simp only [hs32, decide_eq_true_eq, decide_true, Bool.true_and]
      have h1 : (Tup.filter (fun ps => (subsetsOfLenMGT s (List.finRange n)).any fun U =>
          (subsetsOfLenMGT (s / 16) (List.finRange n)).any fun T =>
            ps.all (mapsInto U (U ++ T)))).length ≤
          ((subsetsOfLenMGT s (List.finRange n)).map fun U =>
            (Tup.filter (fun ps => (subsetsOfLenMGT (s / 16) (List.finRange n)).any fun T =>
              ps.all (mapsInto U (U ++ T)))).length).sum :=
        hfilter_any Tup (subsetsOfLenMGT s (List.finRange n))
          (fun U ps => (subsetsOfLenMGT (s / 16) (List.finRange n)).any fun T =>
            ps.all (mapsInto U (U ++ T)))
      have hU_term : ∀ U ∈ subsetsOfLenMGT s (List.finRange n),
          (Tup.filter (fun ps => (subsetsOfLenMGT (s / 16) (List.finRange n)).any fun T =>
            ps.all (mapsInto U (U ++ T)))).length * (fallPow n s) ^ 10 ≤
            n.choose (s / 16) * (fallPow (s + s / 16) s) ^ 10 * Tup.length := by
        intro U hU
        obtain ⟨hUlen, hUsub⟩ := (mem_subsetsOfLenMGT_iff s (List.finRange n) U).mp hU
        have hUnd : U.Nodup := hUsub.nodup (List.nodup_finRange n)
        have h2 : (Tup.filter (fun ps => (subsetsOfLenMGT (s / 16) (List.finRange n)).any fun T =>
            ps.all (mapsInto U (U ++ T)))).length ≤
            ((subsetsOfLenMGT (s / 16) (List.finRange n)).map fun T =>
              (Tup.filter (fun ps => ps.all (mapsInto U (U ++ T)))).length).sum :=
          hfilter_any Tup (subsetsOfLenMGT (s / 16) (List.finRange n)) (fun T ps => ps.all (mapsInto U (U ++ T)))
        have hT_term : ∀ T ∈ subsetsOfLenMGT (s / 16) (List.finRange n),
            (Tup.filter (fun ps => ps.all (mapsInto U (U ++ T)))).length * (fallPow n s) ^ 10 ≤
              (fallPow (s + s / 16) s) ^ 10 * Tup.length := by
          intro T hT
          obtain ⟨hTlen, _⟩ := (mem_subsetsOfLenMGT_iff (s / 16) (List.finRange n) T).mp hT
          dsimp only [Tup]; rw [filter_all_allTuplesMGT_length L (mapsInto U (U ++ T)) 10]
          have hcnt := allBijMaps_count_mapsInto U (U ++ T) hUnd (by omega)
          rw [List.length_append, hUlen, hTlen] at hcnt
          have hmul_cnt : (L.filter (mapsInto U (U ++ T))).length * fallPow n s ≤
              fallPow (s + s / 16) s * n.factorial := by
            have hfn : fallPow n s * (n - s).factorial = n.factorial := by
              rw [← fallPow_self_eq_fact (n - s), ← fallPow_add_mgt n s (n - s)]
              have hsadd : s + (n - s) = n := by omega
              rw [hsadd, fallPow_self_eq_fact]
            calc (L.filter (mapsInto U (U ++ T))).length * fallPow n s
                ≤ (fallPow (s + s / 16) s * (n - s).factorial) * fallPow n s := Nat.mul_le_mul_right _ hcnt
              _ = fallPow (s + s / 16) s * (fallPow n s * (n - s).factorial) := by ring
              _ = fallPow (s + s / 16) s * n.factorial := by rw [hfn]
          have hpow10 := Nat.pow_le_pow_left hmul_cnt 10
          rw [Nat.mul_pow, Nat.mul_pow, ← hTupLen] at hpow10; exact hpow10
        have hsum_T := sum_map_le_map
          (fun T => (Tup.filter (fun ps => ps.all (mapsInto U (U ++ T)))).length * (fallPow n s) ^ 10)
          (fun _ => (fallPow (s + s / 16) s) ^ 10 * Tup.length)
          (subsetsOfLenMGT (s / 16) (List.finRange n)) hT_term
        have hmul_sum : ∀ (xs : List (List (Fin n))) (f : List (Fin n) → Nat) (c : Nat),
            (xs.map f).sum * c = (xs.map fun x => f x * c).sum := by
          intro xs f c
          induction xs with
          | nil => simp
          | cons x xs ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
              Nat.add_mul, ih]
        have hconst_sum : ∀ {α : Type} (xs : List α) (v : Nat),
            (xs.map fun _ => v).sum = xs.length * v := by
          intro α xs v
          induction xs with
          | nil => simp
          | cons _ xs ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons]; ring
        calc (Tup.filter (fun ps => (subsetsOfLenMGT (s / 16) (List.finRange n)).any fun T =>
              ps.all (mapsInto U (U ++ T)))).length * (fallPow n s) ^ 10
            ≤ ((subsetsOfLenMGT (s / 16) (List.finRange n)).map fun T =>
                (Tup.filter (fun ps => ps.all (mapsInto U (U ++ T)))).length).sum *
                (fallPow n s) ^ 10 := Nat.mul_le_mul_right _ h2
          _ = ((subsetsOfLenMGT (s / 16) (List.finRange n)).map fun T =>
                (Tup.filter (fun ps => ps.all (mapsInto U (U ++ T)))).length *
                  (fallPow n s) ^ 10).sum := hmul_sum _ _ _
          _ ≤ ((subsetsOfLenMGT (s / 16) (List.finRange n)).map fun _ =>
                (fallPow (s + s / 16) s) ^ 10 * Tup.length).sum := hsum_T
          _ = (subsetsOfLenMGT (s / 16) (List.finRange n)).length *
                ((fallPow (s + s / 16) s) ^ 10 * Tup.length) := hconst_sum _ _
          _ = n.choose (s / 16) * (fallPow (s + s / 16) s) ^ 10 * Tup.length := by
                rw [subsetsOfLenMGT_length, List.length_finRange]; ring
      have hhmul : ∀ (xs : List (List (Fin n))) (f : List (Fin n) → Nat) (c : Nat),
          (xs.map f).sum * c = (xs.map fun x => f x * c).sum := by
        intro xs f c
        induction xs with
        | nil => simp
        | cons x xs ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
            Nat.add_mul, ih]
      have hconst_sum : ∀ {α : Type} (xs : List α) (v : Nat),
          (xs.map fun _ => v).sum = xs.length * v := by
        intro α xs v
        induction xs with
        | nil => simp
        | cons _ xs ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons]; ring
      have hU_sum := sum_map_le_map
        (fun U => (Tup.filter (fun ps => (subsetsOfLenMGT (s / 16) (List.finRange n)).any fun T =>
          ps.all (mapsInto U (U ++ T)))).length * (fallPow n s) ^ 10)
        (fun _ => n.choose (s / 16) * (fallPow (s + s / 16) s) ^ 10 * Tup.length)
        (subsetsOfLenMGT s (List.finRange n)) hU_term
      have htot_mul : n * (Tup.filter (fun ps => (subsetsOfLenMGT s (List.finRange n)).any fun U =>
          (subsetsOfLenMGT (s / 16) (List.finRange n)).any fun T =>
            ps.all (mapsInto U (U ++ T)))).length * (fallPow n s) ^ 10 <
          Tup.length * (fallPow n s) ^ 10 := by
        have hcnt_bd := mgt_counting_bound hn hs32 hs_le
        calc n * (Tup.filter (fun ps => (subsetsOfLenMGT s (List.finRange n)).any fun U =>
              (subsetsOfLenMGT (s / 16) (List.finRange n)).any fun T =>
                ps.all (mapsInto U (U ++ T)))).length * (fallPow n s) ^ 10
            ≤ n * (((subsetsOfLenMGT s (List.finRange n)).map fun U =>
                (Tup.filter (fun ps => (subsetsOfLenMGT (s / 16) (List.finRange n)).any fun T =>
                  ps.all (mapsInto U (U ++ T)))).length).sum * (fallPow n s) ^ 10) := by
                  rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left n (Nat.mul_le_mul_right _ h1)
          _ = n * ((subsetsOfLenMGT s (List.finRange n)).map fun U =>
                (Tup.filter (fun ps => (subsetsOfLenMGT (s / 16) (List.finRange n)).any fun T =>
                  ps.all (mapsInto U (U ++ T)))).length * (fallPow n s) ^ 10).sum := by
                  rw [hhmul]
          _ ≤ n * ((subsetsOfLenMGT s (List.finRange n)).map fun _ =>
                n.choose (s / 16) * (fallPow (s + s / 16) s) ^ 10 * Tup.length).sum := Nat.mul_le_mul_left n hU_sum
          _ = n * (n.choose s * (n.choose (s / 16) * (fallPow (s + s / 16) s) ^ 10 * Tup.length)) := by
                rw [hconst_sum, subsetsOfLenMGT_length, List.length_finRange]
          _ = (n * (n.choose s * n.choose (s / 16) * (fallPow (s + s / 16) s) ^ 10)) * Tup.length := by ring
          _ < (fallPow n s) ^ 10 * Tup.length := Nat.mul_lt_mul_of_pos_right hcnt_bd hTupPos
          _ = Tup.length * (fallPow n s) ^ 10 := Nat.mul_comm _ _
      exact Nat.lt_of_mul_lt_mul_right htot_mul
    · simp only [decide_eq_false hs32, Bool.false_and,
        List.filter_false, List.length_nil, Nat.mul_zero]
      exact hTupPos
  have hbad_tot : n * (Tup.filter (badMGTPerms n)).length < n * Tup.length := by
    have hsplit : (Tup.filter (badMGTPerms n)).length ≤
        ((List.range (n / 2 + 1)).map fun s =>
          (Tup.filter (fun ps => decide (32 ≤ s) &&
            (subsetsOfLenMGT s (List.finRange n)).any fun U =>
              (subsetsOfLenMGT (s / 16) (List.finRange n)).any fun T =>
                ps.all (mapsInto U (U ++ T)))).length).sum :=
      hfilter_any Tup (List.range (n / 2 + 1)) _
    have hsum_bd : n * ((List.range (n / 2 + 1)).map fun s =>
        (Tup.filter (fun ps => decide (32 ≤ s) &&
          (subsetsOfLenMGT s (List.finRange n)).any fun U =>
            (subsetsOfLenMGT (s / 16) (List.finRange n)).any fun T =>
              ps.all (mapsInto U (U ++ T)))).length).sum ≤
        (List.range (n / 2 + 1)).length * (Tup.length - 1) := by
      have hm1 : ∀ (xs : List Nat) (f : Nat → Nat),
          n * (xs.map f).sum = (xs.map fun x => n * f x).sum := by
        intro xs f
        induction xs with
        | nil => simp
        | cons x xs ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
            Nat.mul_add, ih]
      rw [hm1]
      have hterm_le := sum_map_le_map
        (fun s => n * (Tup.filter (fun ps => decide (32 ≤ s) &&
          (subsetsOfLenMGT s (List.finRange n)).any fun U =>
            (subsetsOfLenMGT (s / 16) (List.finRange n)).any fun T =>
              ps.all (mapsInto U (U ++ T)))).length)
        (fun _ => Tup.length - 1)
        (List.range (n / 2 + 1))
        (fun s hs => Nat.le_pred_of_lt (hbad_s s hs))
      have hconst_sum : ∀ (xs : List Nat) (v : Nat), (xs.map fun _ => v).sum = xs.length * v := by
        intro xs v
        induction xs with
        | nil => simp
        | cons _ xs ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons]; ring
      exact hterm_le.trans (Nat.le_of_eq (hconst_sum _ _))
    have hrlen_pos : 0 < (List.range (n / 2 + 1)).length := by rw [List.length_range]; omega
    have hrlen_le : (List.range (n / 2 + 1)).length ≤ n := by rw [List.length_range]; omega
    calc n * (Tup.filter (badMGTPerms n)).length
        ≤ n * ((List.range (n / 2 + 1)).map fun s =>
            (Tup.filter (fun ps => decide (32 ≤ s) &&
              (subsetsOfLenMGT s (List.finRange n)).any fun U =>
                (subsetsOfLenMGT (s / 16) (List.finRange n)).any fun T =>
                  ps.all (mapsInto U (U ++ T)))).length).sum := Nat.mul_le_mul_left n hsplit
      _ ≤ (List.range (n / 2 + 1)).length * (Tup.length - 1) := hsum_bd
      _ < (List.range (n / 2 + 1)).length * Tup.length := Nat.mul_lt_mul_of_pos_left (by omega) hrlen_pos
      _ ≤ n * Tup.length := Nat.mul_le_mul_right Tup.length hrlen_le
  have hlt : (Tup.filter (badMGTPerms n)).length < Tup.length := Nat.lt_of_mul_lt_mul_left hbad_tot
  by_contra hnone
  have hall : ∀ ps ∈ Tup, badMGTPerms n ps = true := fun ps hps => by
    cases hb : badMGTPerms n ps
    · exact absurd ⟨ps, hps, hb⟩ hnone
    · rfl
  rw [List.filter_congr hall, List.filter_true] at hlt; exact Nat.lt_irrefl _ hlt

private def lookupBij {n : Nat} (f : List (Fin n × Fin n)) (u : Fin n) : Fin n :=
  (f.find? (fun p => p.1 == u)).elim u Prod.snd

private def lookupBijInv {n : Nat} (f : List (Fin n × Fin n)) (v : Fin n) : Fin n :=
  (f.find? (fun p => p.2 == v)).elim v Prod.fst

private theorem lookupBij_mem {n : Nat} (f : List (Fin n × Fin n))
    (hf : f ∈ allBijMaps (List.finRange n) (List.finRange n)) (u : Fin n) :
    (u, lookupBij f u) ∈ f := by
  dsimp only [lookupBij]
  have h1 := (mem_allBijMaps_spec (List.finRange n) (List.finRange n) f (List.nodup_finRange n) hf).1
  have hu : u ∈ f.map Prod.fst := by rw [h1]; exact List.mem_finRange u
  obtain ⟨p, hp, hpu⟩ := List.mem_map.mp hu
  cases hfnd : f.find? (fun q => q.1 == u) with
  | none =>
      exfalso
      have := List.find?_eq_none.mp hfnd p hp
      simp [hpu] at this
  | some q =>
      have hfind : ∀ xs : List (Fin n × Fin n),
          xs.find? (fun r => r.1 == u) = some q → q ∈ xs ∧ (q.1 == u) = true := by
        intro xs hxs
        induction xs with
        | nil => simp at hxs
        | cons y ys ih =>
            dsimp only [List.find?] at hxs
            cases hy : (y.1 == u)
            · simp only [hy] at hxs
              obtain ⟨hm, hok⟩ := ih hxs
              exact ⟨List.mem_cons_of_mem y hm, hok⟩
            · simp only [hy] at hxs
              obtain rfl := Option.some.inj hxs
              exact ⟨List.mem_cons_self, hy⟩
      have ⟨hq_mem, hq_ok_b⟩ := hfind f hfnd
      have hq_ok : q.1 = u := beq_iff_eq.mp hq_ok_b
      rw [Option.elim_some]
      have hqp : (u, q.2) = q := Prod.ext hq_ok.symm rfl
      rwa [hqp]

private theorem lookupBij_eq_imp_inv {n : Nat} (f : List (Fin n × Fin n))
    (hf : f ∈ allBijMaps (List.finRange n) (List.finRange n)) (u v : Fin n)
    (h : lookupBij f v = u) : v = lookupBijInv f u := by
  have hv : (v, u) ∈ f := h ▸ lookupBij_mem f hf v
  have hnd : (f.map Prod.snd).Nodup :=
    (mem_allBijMaps_spec (List.finRange n) (List.finRange n) f (List.nodup_finRange n) hf).2.1
  dsimp only [lookupBijInv]
  cases hfnd : f.find? (fun q => q.2 == u) with
  | none =>
      exfalso
      have := List.find?_eq_none.mp hfnd (v, u) hv
      simp at this
  | some q =>
      have hq_mem : q ∈ f := List.mem_of_find?_eq_some hfnd
      have hq_ok : q.2 = u := by simpa using List.find?_some hfnd
      rw [Option.elim_some]
      have hinj : ∀ a b : Fin n × Fin n, a ∈ f → b ∈ f → a.2 = b.2 → a = b := by
        clear hfnd hq_mem hq_ok q hv v h hf
        induction f with
        | nil => intro _ _ ha; cases ha
        | cons x xs ih =>
            obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
            intro a b ha hb hab
            rcases List.mem_cons.mp ha with rfl | ha' <;>
              rcases List.mem_cons.mp hb with rfl | hb'
            · rfl
            · exact absurd (hab ▸ List.mem_map.mpr ⟨b, hb', rfl⟩) hx
            · exact absurd (hab.symm ▸ List.mem_map.mpr ⟨a, ha', rfl⟩) hx
            · exact ih hxs a b ha' hb' hab
      have hpair := hinj (v, u) q hv hq_mem hq_ok.symm
      exact congrArg Prod.fst hpair

/-- Canonical choice-free tuple of `10` permutations over `Fin n` used in `explicitMGTGraph n`. -/
def canonicalMGTPerms (n : Nat) : List (List (Fin n × Fin n)) :=
  match (allTuplesMGT (allBijMaps (List.finRange n) (List.finRange n)) 10).find? (fun ps => !(badMGTPerms n ps)) with
  | some ps => ps
  | none => List.replicate 10 ((List.finRange n).map fun u => (u, u))

/-- Specification of `canonicalMGTPerms`: belongs to `allTuplesMGT` and passes `badMGTPerms = false`. -/
theorem canonicalMGTPerms_spec (n : Nat) (hn : 64 ≤ n) :
    canonicalMGTPerms n ∈ allTuplesMGT (allBijMaps (List.finRange n) (List.finRange n)) 10 ∧
    badMGTPerms n (canonicalMGTPerms n) = false := by
  dsimp only [canonicalMGTPerms]
  cases hf : (allTuplesMGT (allBijMaps (List.finRange n) (List.finRange n)) 10).find?
      (fun ps => !(badMGTPerms n ps)) with
  | some ps =>
      have hmem := List.mem_of_find?_eq_some hf
      have hok := List.find?_some hf
      have hfalse : badMGTPerms n ps = false := by
        cases hb : badMGTPerms n ps with
        | false => rfl
        | true => rw [hb] at hok; cases hok
      exact ⟨hmem, hfalse⟩
  | none =>
      exfalso
      obtain ⟨ps, hmem, hfalse⟩ := exists_good_mgt_perms n hn
      have h1 := List.find?_eq_none.mp hf ps hmem
      simp [hfalse] at h1

/-- **Explicit Computable Connected `≤ 22`-Degree `(n / 2, 31)`-Vertex Expander Graph
(`explicitMGTGraph`):** for every `n`, combines the `n`-cycle with `10` canonical permutations. -/
def explicitMGTGraph (n : Nat) : SimpleGraphSpec n where
  adj u v :=
    decide (u ≠ v) &&
      (cycleAdj n u v ||
        (canonicalMGTPerms n).any fun f =>
          decide (lookupBij f u = v) || decide (lookupBij f v = u))
  irrefl u := by simp
  symm u v := by
    have hne : decide (u ≠ v) = decide (v ≠ u) := Bool.eq_iff_iff.mpr (by simp [ne_comm])
    have hcyc : cycleAdj n u v = cycleAdj n v u := by
      dsimp only [cycleAdj]; exact Bool.or_comm _ _
    have hper : ((canonicalMGTPerms n).any fun f =>
        decide (lookupBij f u = v) || decide (lookupBij f v = u)) =
        ((canonicalMGTPerms n).any fun f =>
          decide (lookupBij f v = u) || decide (lookupBij f u = v)) := by
      congr 1; funext f; exact Bool.or_comm _ _
    rw [hne, hcyc, hper]

/-- `explicitMGTGraph n` has maximum degree at most `22` for every `n ≥ 64`. -/
theorem explicitMGTGraph_deg_le_22 (n : Nat) (hn : 64 ≤ n) :
    HasMaxDeg (explicitMGTGraph n) 22 := by
  obtain ⟨hmem, _⟩ := canonicalMGTPerms_spec n hn
  obtain ⟨hplen, hpall⟩ := (mem_allTuplesMGT_iff _ 10 (canonicalMGTPerms n)).mp hmem
  intro u
  let fwd : List (Fin n) := (canonicalMGTPerms n).map (fun f => lookupBij f u)
  let bwd : List (Fin n) := (canonicalMGTPerms n).map (fun f => lookupBijInv f u)
  let cyc : List (Fin n) :=
    [⟨(u.val + 1) % n, Nat.mod_lt _ (by omega)⟩, ⟨(u.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩]
  let cand : List (Fin n) := cyc ++ fwd ++ bwd
  have hcand_len : cand.length ≤ 22 := by
    dsimp only [cand, cyc, fwd, bwd]
    rw [List.length_append, List.length_append, List.length_map, List.length_map, hplen]
    simp only [List.length_cons, List.length_nil]; omega
  have hsub : ∀ v ∈ nbrs (explicitMGTGraph n) u, v ∈ cand := by
    intro v hv
    have hadj := (mem_nbrs_iff (explicitMGTGraph n) u v).mp hv
    dsimp only [explicitMGTGraph] at hadj
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hadj
    rcases hadj.2 with hcyc | ⟨f, hf, hfb⟩
    · refine List.mem_append_left _ (List.mem_append_left _ ?_)
      dsimp only [cycleAdj] at hcyc
      rcases Bool.or_eq_true_iff.mp hcyc with h1 | h2
      · refine List.mem_cons.mpr (Or.inl ?_)
        exact Fin.ext (decide_eq_true_eq.mp h1).symm
      · refine List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr ?_))
        have hvu := decide_eq_true_eq.mp h2
        apply Fin.ext
        have hvlt : v.val < n := v.isLt
        have h1 : (u.val + n - 1) % n = v.val := by
          rw [← hvu]
          by_cases hvn : v.val + 1 = n
          · rw [hvn, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
            omega
          · have hlt' : v.val + 1 < n := by omega
            rw [Nat.mod_eq_of_lt hlt']
            have hsum : v.val + 1 + n - 1 = v.val + n := by omega
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hvlt]
        exact h1.symm
    · rcases hfb with hfu | hfv
      · refine List.mem_append_left _ (List.mem_append_right _ ?_)
        exact List.mem_map.mpr ⟨f, hf, hfu⟩
      · refine List.mem_append_right _ ?_
        have hinv := lookupBij_eq_imp_inv f (hpall f hf) u v hfv
        exact List.mem_map.mpr ⟨f, hf, hinv.symm⟩
  have hnd : (nbrs (explicitMGTGraph n) u).Nodup := (List.nodup_finRange n).filter _
  exact (mgt_nodup_length_le_of_subset _ _ hnd hsub).trans hcand_len

/-- `explicitMGTGraph n` is connected for every `n ≥ 3`. -/
theorem explicitMGTGraph_connected (n : Nat) (hn : 3 ≤ n) :
    GraphConnected (explicitMGTGraph n) := by
  refine cycle_graph_connected hn (explicitMGTGraph n) ?_
  intro u v hne hcyc; dsimp only [explicitMGTGraph]; simp [hne, hcyc]

/-- `explicitMGTGraph n` is an `(n / 2, 31)`-vertex expander for every `n ≥ 64`. -/
theorem explicitMGTGraph_vertexExpander (n : Nat) (hn : 64 ≤ n) :
    IsGraphVertexExpander (explicitMGTGraph n) 31 := by
  obtain ⟨hmem, hgood⟩ := canonicalMGTPerms_spec n hn
  obtain ⟨_, hpall⟩ := (mem_allTuplesMGT_iff _ 10 (canonicalMGTPerms n)).mp hmem
  intro U hUnd hU1 hU2
  by_cases h31 : U.length ≤ 31
  · have hcyc : 1 ≤ (extNbrs (explicitMGTGraph n) U).length := by
      refine cycle_extNbrs_pos (by omega) (explicitMGTGraph n) ?_ U hUnd hU1 (by omega)
      intro u v hne hc; dsimp only [explicitMGTGraph]; simp [hne, hc]
    omega
  · have h32 : 32 ≤ U.length := by omega
    let U' := (List.finRange n).filter (fun z => decide (z ∈ U))
    have hU'_mem : ∀ z, z ∈ U' ↔ z ∈ U := fun z => by
      dsimp only [U']; rw [List.mem_filter]
      exact ⟨fun ⟨_, h⟩ => decide_eq_true_eq.mp h,
        fun h => ⟨List.mem_finRange z, decide_eq_true h⟩⟩
    have hU'_nd : U'.Nodup := (List.nodup_finRange n).filter _
    have hU'_len : U'.length = U.length := Nat.le_antisymm
      (mgt_nodup_length_le_of_subset _ _ hU'_nd fun z hz => (hU'_mem z).mp hz)
      (mgt_nodup_length_le_of_subset _ _ hUnd fun z hz => (hU'_mem z).mpr hz)
    have hU'_sub : U'.Sublist (List.finRange n) := List.filter_sublist
    have hext_eq : extNbrs (explicitMGTGraph n) U' = extNbrs (explicitMGTGraph n) U := by
      dsimp only [extNbrs]
      congr 1; funext v
      have h1 : decide (v ∉ U') = decide (v ∉ U) := Bool.eq_iff_iff.mpr (by simp [hU'_mem])
      have h2 : U'.any (fun u => (explicitMGTGraph n).adj u v) =
          U.any (fun u => (explicitMGTGraph n).adj u v) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, hU'_mem]
      rw [h1, h2]
    by_contra hlt
    rw [← hU'_len, ← hext_eq] at hlt
    let s := U'.length
    let t := s / 16
    have hs32 : 32 ≤ s := by dsimp [s]; omega
    have hs_le : s ≤ n / 2 := by dsimp [s]; omega
    have he_lt : 31 * (extNbrs (explicitMGTGraph n) U').length < s := by omega
    have he_le : (extNbrs (explicitMGTGraph n) U').length ≤ t := by dsimp [t]; omega
    let ext := extNbrs (explicitMGTGraph n) U'
    let rest := ((List.finRange n).filter (fun x => decide (x ∉ ext))).take (t - ext.length)
    let T' := (List.finRange n).filter (fun x => decide (x ∈ ext ∨ x ∈ rest))
    have hT'_sub : T'.Sublist (List.finRange n) := List.filter_sublist
    have hrest_len : rest.length = t - ext.length := by
      have hpart : ∀ xs : List (Fin n),
          (xs.filter (fun x => decide (x ∈ ext))).length +
            (xs.filter (fun x => decide (x ∉ ext))).length = xs.length := by
        intro xs
        induction xs with
        | nil => rfl
        | cons a as ih =>
            by_cases ha : a ∈ ext
            · simp [List.filter_cons, ha] at *; omega
            · simp [List.filter_cons, ha] at *; omega
      have hpart_fin := hpart (List.finRange n)
      have hext_nd : ext.Nodup := (List.nodup_finRange n).filter _
      have hext_f_nd : ((List.finRange n).filter (fun x => decide (x ∈ ext))).Nodup :=
        (List.nodup_finRange n).filter _
      have hext_perm : ((List.finRange n).filter (fun x => decide (x ∈ ext))).Perm ext :=
        (List.perm_ext_iff_of_nodup hext_f_nd hext_nd).mpr fun x => by
          simp [List.mem_filter, List.mem_finRange]
      have hfin : (List.finRange n).length = n := List.length_finRange
      have hlen_rem : t - ext.length ≤ ((List.finRange n).filter (fun x => decide (x ∉ ext))).length := by
        rw [hext_perm.length_eq, hfin] at hpart_fin
        dsimp [ext, t] at *; omega
      exact List.length_take_of_le hlen_rem
    have hT'_len : T'.length = t := by
      have hnd_ext : ext.Nodup := (List.nodup_finRange n).filter _
      have hnd_rest : rest.Nodup := ((List.nodup_finRange n).filter _).sublist (List.take_sublist _ _)
      have hdisj : ∀ a ∈ ext, ∀ b ∈ rest, a ≠ b := fun a ha b hb heq => by
        subst heq
        have hm := (List.mem_filter.mp (List.mem_of_mem_take hb)).2
        simp only [decide_eq_true_eq] at hm; exact hm ha
      have hnd_app : (ext ++ rest).Nodup := List.nodup_append.mpr ⟨hnd_ext, hnd_rest, hdisj⟩
      have hnd_T : T'.Nodup := (List.nodup_finRange n).filter _
      have hperm : T'.Perm (ext ++ rest) := (List.perm_ext_iff_of_nodup hnd_T hnd_app).mpr fun x => by
        simp only [T', List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_append]
      rw [hperm.length_eq, List.length_append, hrest_len]
      dsimp [ext, t] at *; omega
    have hT'_cov : ∀ z ∈ ext, z ∈ T' := fun z hz =>
      List.mem_filter.mpr ⟨List.mem_finRange z, decide_eq_true (Or.inl hz)⟩
    have hU'_in : U' ∈ subsetsOfLenMGT s (List.finRange n) :=
      (mem_subsetsOfLenMGT_iff s (List.finRange n) U').mpr ⟨rfl, hU'_sub⟩
    have hT'_in : T' ∈ subsetsOfLenMGT t (List.finRange n) :=
      (mem_subsetsOfLenMGT_iff t (List.finRange n) T').mpr ⟨hT'_len, hT'_sub⟩
    have hall_maps : (canonicalMGTPerms n).all (mapsInto U' (U' ++ T')) = true := by
      rw [List.all_eq_true]
      intro f hf; rw [mapsInto, List.all_eq_true]
      intro u hu
      have huv_mem := lookupBij_mem f (hpall f hf) u
      have huw : lookupBij f u ∈ U' ++ T' := by
        by_cases hin : lookupBij f u ∈ U'
        · exact List.mem_append_left T' hin
        · refine List.mem_append_right U' (hT'_cov _ ?_)
          rw [mem_extNbrs_iff]
          refine ⟨hin, u, hu, ?_⟩
          have hne : u ≠ lookupBij f u := fun h => hin (h ▸ hu)
          dsimp only [explicitMGTGraph]
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.any_eq_true]
          exact ⟨hne, Or.inr ⟨f, hf, Or.inl rfl⟩⟩
      rw [List.any_eq_true]; exact ⟨(u, lookupBij f u), huv_mem, Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true rfl, decide_eq_true huw⟩⟩
    have hbad : badMGTPerms n (canonicalMGTPerms n) = true := by
      dsimp only [badMGTPerms]; rw [List.any_eq_true]
      refine ⟨s, List.mem_range.mpr (by omega), Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true hs32, List.any_eq_true.mpr ⟨U', hU'_in, List.any_eq_true.mpr ⟨T', hT'_in, hall_maps⟩⟩⟩⟩
    rw [hbad] at hgood
    cases hgood

/-- Constant-width bound for `mgtCNF (explicitMGTGraph n)`: width `≤ 22` for every `n ≥ 64`. -/
theorem mgtCNF_explicit_width_le_22 (n : Nat) (hn : 64 ≤ n) :
    cnfWidth (mgtCNF (explicitMGTGraph n)) ≤ 22 := by
  have h := mgtCNF_width_le (explicitMGTGraph_deg_le_22 n hn)
  omega

/-- Clause-length bound for `mgtCNF (explicitMGTGraph n)`: `cnfMaxLen ≤ 22` for every `n ≥ 64`. -/
theorem mgtCNF_explicit_maxLen_le_22 (n : Nat) (hn : 64 ≤ n) :
    cnfMaxLen (mgtCNF (explicitMGTGraph n)) ≤ 22 := by
  have h := mgtCNF_maxLen_le (explicitMGTGraph_deg_le_22 n hn)
  omega

/-! ## Section 4: `O(n^3 log n)` All-Ring `PCR` Refutations of `MGT(G)` -/

/-- Positive twin variable index for edge `(i, j)` in `PCR`. -/
def mgtPosVar {n : Nat} (i j : Fin n) : Fin (2 * (n * n)) := pcrVar (gtVar n i j) true

/-- Negated twin variable index for edge `(i, j)` in `PCR`. -/
def mgtNegVar {n : Nat} (i j : Fin n) : Fin (2 * (n * n)) := pcrVar (gtVar n i j) false

private noncomputable def mgtNegProd (R : Type) [CommRing R] {n : Nat}
    (i : Fin n) (ws : List (Fin n)) : MvPolynomial (Fin (2 * (n * n))) R :=
  (ws.map fun r => MvPolynomial.X (mgtNegVar i r)).prod

private theorem mgtNegProd_append (R : Type) [CommRing R] {n : Nat}
    (i : Fin n) (ws₁ ws₂ : List (Fin n)) :
    mgtNegProd R i (ws₁ ++ ws₂) = mgtNegProd R i ws₁ * mgtNegProd R i ws₂ := by
  simp [mgtNegProd, List.map_append, List.prod_append]

private theorem mgtNegProd_perm (R : Type) [CommRing R] {n : Nat}
    (i : Fin n) {ws₁ ws₂ : List (Fin n)} (hp : ws₁.Perm ws₂) :
    mgtNegProd R i ws₁ = mgtNegProd R i ws₂ :=
  (hp.map (fun r => (MvPolynomial.X (mgtNegVar i r) : MvPolynomial (Fin (2 * (n * n))) R))).prod_eq

private theorem polySize_X_mul_le_mgt {R : Type} [CommRing R] {N : Nat}
    (v : Fin N) (p : MvPolynomial (Fin N) R) :
    polySize (MvPolynomial.X v * p) ≤ polySize p :=
  (polySize_mul_le _ _).trans (by
    have hx := polySize_X_le (R := R) v
    calc polySize (MvPolynomial.X v : MvPolynomial (Fin N) R) * polySize p ≤ 1 * polySize p :=
          Nat.mul_le_mul_right _ hx
      _ = polySize p := Nat.one_mul _)

private theorem polySize_one_le_one {R : Type} [CommRing R] {N : Nat} :
    polySize (1 : MvPolynomial (Fin N) R) ≤ 1 := by
  simpa only [MvPolynomial.C_1] using polySize_C_le (R := R) (n := N) 1

private theorem polySize_prod_X_le_one {R : Type} [CommRing R] {N : Nat} :
    ∀ vs : List (Fin N), polySize ((vs.map (MvPolynomial.X (R := R))).prod) ≤ 1
  | [] => by simp only [List.map_nil, List.prod_nil]; exact polySize_one_le_one
  | v :: vs => by
      simp only [List.map_cons, List.prod_cons]; exact (polySize_X_mul_le_mgt v _).trans (polySize_prod_X_le_one vs)

private theorem polySize_twinBoolAx_le_three {R : Type} [CommRing R] {N : Nat} (v : Fin N) :
    polySize (twinBoolAx R v) ≤ 3 := by
  dsimp only [twinBoolAx]; rw [sub_eq_add_neg]
  have h1 := polySize_add_le
    (MvPolynomial.X (pcrVar v true) + MvPolynomial.X (pcrVar v false) : MvPolynomial (Fin (2 * N)) R)
    (-1)
  have h2 := polySize_add_le
    (MvPolynomial.X (pcrVar v true) : MvPolynomial (Fin (2 * N)) R) (MvPolynomial.X (pcrVar v false))
  have hx1 := polySize_X_le (R := R) (pcrVar v true)
  have hx2 := polySize_X_le (R := R) (pcrVar v false)
  have hneg : polySize (-1 : MvPolynomial (Fin (2 * N)) R) ≤ 1 := by
    rw [← neg_one_smul R]; exact (polySize_smul_le (-1 : R) _).trans polySize_one_le_one
  omega

private theorem polySize_pcrClausePoly_le_one {R : Type} [CommRing R] {N : Nat} (c : Clause N) :
    polySize (pcrClausePoly R c) ≤ 1 := by
  dsimp only [pcrClausePoly]
  have heq : (c.map (fun l => MvPolynomial.X (pcrVar l.var (!l.sign)) :
      Lit N → MvPolynomial (Fin (2 * N)) R)).prod =
      ((c.map fun l => pcrVar l.var (!l.sign)).map (MvPolynomial.X (R := R))).prod := by
    rw [List.map_map]; rfl
  rw [heq]; exact polySize_prod_X_le_one _

private def emitMulList {R : Type} {N : Nat}
    (curIdx nextIdx : Nat) : List (Fin N) → List (PCStep R N) × Nat
  | [] => ([], curIdx)
  | v :: vs =>
      let r := emitMulList nextIdx (nextIdx + 1) vs
      (.mulVar curIdx v :: r.1, r.2)

private theorem emitMulList_length {R : Type} {N : Nat} (curIdx nextIdx : Nat) :
    ∀ vs : List (Fin N), (emitMulList (R := R) curIdx nextIdx vs).1.length = vs.length
  | [] => rfl
  | v :: vs => by
      dsimp only [emitMulList]; rw [List.length_cons, emitMulList_length nextIdx (nextIdx + 1) vs, List.length_cons]

private theorem emitMulList_spec {R : Type} [CommRing R] {N : Nat}
    (axioms : List (MvPolynomial (Fin N) R)) :
    ∀ (vs : List (Fin N)) (acc : List (MvPolynomial (Fin N) R)) (curIdx : Nat),
      curIdx < acc.length →
      let res := emitMulList (R := R) curIdx acc.length vs
      let out := pcLinesAux axioms acc res.1
      out.length = acc.length + vs.length ∧
      res.2 < out.length ∧
      out.getD res.2 0 = ((vs.map (MvPolynomial.X (R := R))).prod) * acc.getD curIdx 0 ∧
      (∀ i < acc.length, out.getD i 0 = acc.getD i 0) ∧
      (∀ q ∈ out, q ∈ acc ∨ polySize q ≤ polySize (acc.getD curIdx 0))
  | [], acc, curIdx, hcur => by
      refine ⟨by simp [emitMulList, pcLinesAux], hcur, by simp [emitMulList, pcLinesAux],
        fun _ _ => rfl, fun q hq => Or.inl hq⟩
  | v :: vs, acc, curIdx, hcur => by
      let stepPoly := MvPolynomial.X v * acc.getD curIdx 0
      let acc1 := acc ++ [stepPoly]
      have hacc1_len : acc1.length = acc.length + 1 := by simp [acc1]
      have hcur_acc1 : acc.length < acc1.length := by simp [acc1]
      have hstep_get : acc1.getD acc.length 0 = stepPoly := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      have hps_step : polySize stepPoly ≤ polySize (acc.getD curIdx 0) := polySize_X_mul_le_mgt v _
      have ih := emitMulList_spec axioms vs acc1 acc.length hcur_acc1
      have hpc1 : pcLinesAux axioms acc
          (emitMulList (R := R) curIdx acc.length (v :: vs)).1 =
          pcLinesAux axioms acc1 (emitMulList (R := R) acc.length acc1.length vs).1 := by
        dsimp only [emitMulList]; rw [pcLinesAux, hacc1_len]; rfl
      have h2_eq : (emitMulList (R := R) curIdx acc.length (v :: vs)).2 =
          (emitMulList (R := R) acc.length acc1.length vs).2 := by
        dsimp only [emitMulList]; rw [hacc1_len]
      change (pcLinesAux axioms acc (emitMulList (R := R) curIdx acc.length (v :: vs)).1).length = _ ∧ _
      rw [hpc1, h2_eq]
      refine ⟨by rw [ih.1, hacc1_len, List.length_cons]; omega, ih.2.1, ?_, ?_, ?_⟩
      · rw [ih.2.2.1, hstep_get, List.map_cons, List.prod_cons]; dsimp only [stepPoly]; ring
      · intro i hi
        rw [ih.2.2.2.1 i (by omega)]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]
      · intro q hq
        rcases ih.2.2.2.2 q hq with hq1 | hqsz
        · rcases List.mem_append.mp hq1 with hq0 | hqnew
          · exact Or.inl hq0
          · rw [List.mem_singleton.mp hqnew]; exact Or.inr hps_step
        · rw [hstep_get] at hqsz; exact Or.inr (hqsz.trans hps_step)

private theorem pcrClausePoly_gtAsym {R : Type} [CommRing R] {n : Nat} (i t : Fin n) :
    pcrClausePoly R (gtAsymClause n i t) = MvPolynomial.X (mgtPosVar i t) * MvPolynomial.X (mgtPosVar t i) := by
  simp [gtAsymClause, pcrClausePoly, mgtPosVar, mul_one]

private theorem pcrClausePoly_gtTrans {R : Type} [CommRing R] {n : Nat} (i t r : Fin n) :
    pcrClausePoly R (gtTransClause n i t r) =
      MvPolynomial.X (mgtPosVar i t) * MvPolynomial.X (mgtPosVar t r) * MvPolynomial.X (mgtNegVar i r) := by
  simp [gtTransClause, pcrClausePoly, mgtPosVar, mgtNegVar, mul_one, mul_assoc]

private theorem pcrClausePoly_mgtNoMax {R : Type} [CommRing R] {n : Nat}
    (G : SimpleGraphSpec n) (u : Fin n) :
    pcrClausePoly R (mgtNoMaxClause G u) = mgtNegProd R u (nbrs G u) := by
  dsimp only [mgtNoMaxClause, pcrClausePoly, mgtNegProd]; rw [List.map_map]; rfl

private def emitBaseDiff {R : Type} [CommRing R] {n : Nat}
    (G : SimpleGraphSpec n) (i t r : Fin n) (startLen : Nat) :
    List (PCStep R (2 * (n * n))) × Nat :=
  if r = i then
    let j := (mgtCNF G).idxOf (gtAsymClause n i t)
    let k := (mgtCNF G).length + (gtVar n t i).val
    ([.axiomStep j, .axiomStep k, .mulVar (startLen + 1) (mgtPosVar i t),
      .lincomb (-1) (startLen + 2) 1 startLen], startLen + 3)
  else
    let j := (mgtCNF G).idxOf (gtTransClause n i t r)
    let k := (mgtCNF G).length + (gtVar n t r).val
    ([.axiomStep j, .axiomStep k, .mulVar (startLen + 1) (mgtPosVar i t),
      .mulVar (startLen + 2) (mgtNegVar i r), .lincomb (-1) (startLen + 3) 1 startLen],
      startLen + 4)

private theorem emitBaseDiff_length {R : Type} [CommRing R] {n : Nat}
    (G : SimpleGraphSpec n) (i t r : Fin n) (startLen : Nat) :
    (emitBaseDiff (R := R) G i t r startLen).1.length ≤ 5 := by
  dsimp only [emitBaseDiff]
  split_ifs <;> simp

private theorem polySize_prod_sub_prod_le_two {R : Type} [CommRing R] {N : Nat}
    (vs₁ vs₂ : List (Fin N)) :
    polySize ((vs₁.map (MvPolynomial.X (R := R))).prod * (1 - (vs₂.map (MvPolynomial.X (R := R))).prod)) ≤ 2 := by
  rw [mul_sub, mul_one, sub_eq_add_neg, ← List.prod_append, ← List.map_append]
  have h1 := polySize_prod_X_le_one (R := R) vs₁
  have h2 := polySize_prod_X_le_one (R := R) (vs₁ ++ vs₂)
  have hneg : polySize (-((vs₁ ++ vs₂).map (MvPolynomial.X (R := R))).prod) ≤ 1 := by
    rw [← neg_one_smul R]; exact (polySize_smul_le (-1 : R) _).trans h2
  exact (polySize_add_le _ _).trans (by omega)

private theorem polySize_prod_add_prod_le_two {R : Type} [CommRing R] {N : Nat}
    (vs₁ vs₂ : List (Fin N)) :
    polySize ((vs₁.map (MvPolynomial.X (R := R))).prod + (vs₂.map (MvPolynomial.X (R := R))).prod) ≤ 2 :=
  (polySize_add_le _ _).trans (Nat.add_le_add (polySize_prod_X_le_one vs₁) (polySize_prod_X_le_one vs₂))

private theorem mgtNegProd_eq_map_X (R : Type) [CommRing R] {n : Nat}
    (i : Fin n) (ws : List (Fin n)) :
    mgtNegProd R i ws = ((ws.map (mgtNegVar i ·)).map (MvPolynomial.X (R := R))).prod := by
  dsimp only [mgtNegProd]; rw [List.map_map]; rfl

private theorem polySize_mgtNegProd_le_one {R : Type} [CommRing R] {n : Nat}
    (i : Fin n) (ws : List (Fin n)) :
    polySize (mgtNegProd R i ws) ≤ 1 := by
  rw [mgtNegProd_eq_map_X]; exact polySize_prod_X_le_one _

private theorem polySize_mgtDiff_le_three {R : Type} [CommRing R] {n : Nat}
    (i t : Fin n) (ws : List (Fin n)) :
    polySize (MvPolynomial.X (mgtPosVar i t) *
      mgtNegProd R i (ws.filter fun r => decide (r ≠ i)) *
      (1 - mgtNegProd R t ws)) ≤ 3 := by
  have h := polySize_prod_sub_prod_le_two (R := R)
    (mgtPosVar i t :: (ws.filter fun r => decide (r ≠ i)).map (mgtNegVar i ·))
    (ws.map (mgtNegVar t ·))
  simpa only [mgtNegProd, List.map_cons, List.prod_cons, List.map_map, Function.comp_def,
    mul_assoc] using h.trans (by decide)

private def emitDCDiff {R : Type} [CommRing R] {n : Nat}
    (G : SimpleGraphSpec n) (i t : Fin n) (startLen : Nat) :
    List (Fin n) → List (PCStep R (2 * (n * n))) × Nat
  | [] => ([], startLen)
  | [r] => emitBaseDiff G i t r startLen
  | a :: b :: rest =>
      let ws := a :: b :: rest
      let mid := ws.length / 2
      let ws1 := ws.take mid
      let ws2 := ws.drop mid
      let r1 := emitDCDiff G i t startLen ws1
      let len1 := startLen + r1.1.length
      let r2 := emitDCDiff G i t len1 ws2
      let len2 := len1 + r2.1.length
      let mul1Vars := (ws2.filter fun u => decide (u ≠ i)).map (mgtNegVar i ·)
      let m1 := emitMulList r1.2 len2 mul1Vars
      let len3 := len2 + m1.1.length
      let mul2Vars := ((ws1.filter fun u => decide (u ≠ i)).map (mgtNegVar i ·)) ++ ws1.map (mgtNegVar t ·)
      let m2 := emitMulList r2.2 len3 mul2Vars
      let len4 := len3 + m2.1.length
      (r1.1 ++ r2.1 ++ m1.1 ++ m2.1 ++ [.lincomb 1 m1.2 1 m2.2], len4)
termination_by ws => ws.length
decreasing_by
  · simp [ws1, mid, ws]; omega
  · simp [ws2, mid, ws]; omega

private theorem pcLinesAux_append_pcr {R : Type} [CommRing R] {N : Nat}
    (axioms : List (MvPolynomial (Fin N) R)) (acc : List (MvPolynomial (Fin N) R))
    (s₁ s₂ : List (PCStep R N)) :
    pcLinesAux axioms acc (s₁ ++ s₂) = pcLinesAux axioms (pcLinesAux axioms acc s₁) s₂ := by
  induction s₁ generalizing acc with
  | nil => rfl
  | cons s ss ih => exact ih _

private theorem pcLinesAux_len_pcr {R : Type} [CommRing R] {N : Nat}
    (axioms : List (MvPolynomial (Fin N) R)) :
    ∀ (acc : List (MvPolynomial (Fin N) R)) (ss : List (PCStep R N)),
      (pcLinesAux axioms acc ss).length = acc.length + ss.length
  | acc, [] => rfl
  | acc, s :: ss => by
      rw [pcLinesAux, pcLinesAux_len_pcr axioms _ ss, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem pcLinesAux_getD_lt_pcr {R : Type} [CommRing R] {N : Nat}
    (axioms : List (MvPolynomial (Fin N) R)) (acc : List (MvPolynomial (Fin N) R))
    (ss : List (PCStep R N)) {idx : Nat} (hi : idx < acc.length) :
    (pcLinesAux axioms acc ss).getD idx 0 = acc.getD idx 0 := by
  induction ss generalizing acc with
  | nil => rfl
  | cons s ss ih =>
      rw [pcLinesAux, ih (acc ++ [pcEvalStep axioms acc s])
        (by rw [List.length_append, List.length_singleton]; omega),
        List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]

private theorem getD_append_right_mgt {α : Type} (d : α) (xs ys : List α) (k : Nat) :
    (xs ++ ys).getD (xs.length + k) d = ys.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]

private theorem getD_append_left_mgt {α : Type} (d : α) {xs : List α} (ys : List α)
    {k : Nat} (hk : k < xs.length) :
    (xs ++ ys).getD k d = xs.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD]

private theorem mgt_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
      by_cases ha : a < 2
      · have ha0 : Nat.log2 a = 0 := by
          rw [Nat.log2_def]
          simp [show ¬ 2 ≤ a by omega]
        rw [ha0]; exact Nat.zero_le _
      · have ha2 : 2 ≤ a := by omega
        have hb2 : 2 ≤ b := by omega
        rw [Nat.log2_def]; simp only [ha2, ↓reduceIte]
        conv_rhs => rw [Nat.log2_def]; simp only [hb2, ↓reduceIte]
        exact Nat.add_le_add_right (ih (a / 2) (Nat.div_lt_self (by omega) (by omega)) (Nat.div_le_div_right h)) 1

private theorem log2_half_pred_lt {L : Nat} (hL : 3 ≤ L) :
    Nat.log2 (L / 2 - 1) + 1 ≤ Nat.log2 (L - 1) ∧
    Nat.log2 (L - L / 2 - 1) + 1 ≤ Nat.log2 (L - 1) := by
  have h1 : L / 2 - 1 ≤ (L - 1) / 2 := by omega
  have h2 : L - L / 2 - 1 ≤ (L - 1) / 2 := by omega
  have hhalf : Nat.log2 ((L - 1) / 2) + 1 = Nat.log2 (L - 1) := by
    have hm : 2 ≤ L - 1 := by omega
    conv_rhs => rw [Nat.log2_def]; simp only [hm, ↓reduceIte]
  exact ⟨(Nat.add_le_add_right (mgt_log2_mono h1) 1).trans hhalf.le,
    (Nat.add_le_add_right (mgt_log2_mono h2) 1).trans hhalf.le⟩

private theorem emitDCDiff_length_le {R : Type} [CommRing R] {n : Nat}
    (G : SimpleGraphSpec n) (i t : Fin n) :
    ∀ (L : Nat) (ws : List (Fin n)) (startLen : Nat),
      ws.length = L → 1 ≤ ws.length →
      (emitDCDiff (R := R) G i t startLen ws).1.length ≤ 6 * (Nat.log2 (ws.length - 1) + 2) * ws.length - 6 := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
      intro ws startLen hlen hpos
      rcases ws with _ | ⟨r, _ | ⟨b, rest⟩⟩
      · cases hpos
      · unfold emitDCDiff
        have hb := emitBaseDiff_length (R := R) G i t r startLen
        simp only [List.length_singleton, Nat.sub_self, Nat.log2_zero]; omega
      · let ws := r :: b :: rest
        change (emitDCDiff (R := R) G i t startLen ws).1.length ≤ _; rw [emitDCDiff]
        let mid := ws.length / 2
        let ws1 := ws.take mid
        let ws2 := ws.drop mid
        have hw1_pos : 1 ≤ ws1.length := by simp [ws1, mid, ws]; omega
        have hw2_pos : 1 ≤ ws2.length := by simp [ws2, mid, ws]; omega
        have hw1_lt : ws1.length < L := by simp [ws1, mid, ws] at hlen ⊢; omega
        have hw2_lt : ws2.length < L := by simp [ws2, mid, ws] at hlen ⊢; omega
        have h12 : ws1.length + ws2.length = ws.length := by
          simp [ws1, ws2, List.length_take, List.length_drop]; omega
        let r1 := emitDCDiff (R := R) G i t startLen ws1
        let len1 := startLen + r1.1.length
        let r2 := emitDCDiff (R := R) G i t len1 ws2
        let len2 := len1 + r2.1.length
        let mul1Vars := (ws2.filter fun u => decide (u ≠ i)).map (mgtNegVar i ·)
        let m1 := emitMulList (R := R) r1.2 len2 mul1Vars
        let len3 := len2 + m1.1.length
        let mul2Vars := ((ws1.filter fun u => decide (u ≠ i)).map (mgtNegVar i ·)) ++ ws1.map (mgtNegVar t ·)
        let m2 := emitMulList (R := R) r2.2 len3 mul2Vars
        have ih1 := ih ws1.length hw1_lt ws1 startLen rfl hw1_pos
        have ih2 := ih ws2.length hw2_lt ws2 len1 rfl hw2_pos
        have hm1 : m1.1.length ≤ ws2.length := by
          dsimp only [m1, mul1Vars]; rw [emitMulList_length, List.length_map]; exact List.length_filter_le _ _
        have hm2 : m2.1.length ≤ ws1.length + ws1.length := by
          dsimp only [m2, mul2Vars]; rw [emitMulList_length, List.length_append, List.length_map, List.length_map]
          exact Nat.add_le_add (List.length_filter_le _ _) (Nat.le_refl _)
        change (r1.1 ++ r2.1 ++ m1.1 ++ m2.1 ++ [PCStep.lincomb 1 m1.2 1 m2.2]).length ≤ _
        rw [List.length_append, List.length_append, List.length_append, List.length_append, List.length_singleton]
        by_cases h2 : ws.length = 2
        · have hw1_1 : ws1.length = 1 := by simp [ws1, mid, h2]
          have hw2_1 : ws2.length = 1 := by simp [ws2, mid, h2]
          rw [hw1_1] at ih1 hm2; rw [hw2_1] at ih2 hm1; dsimp only [r1, r2, len1] at *; rw [h2]
          have hlog1 : Nat.log2 (2 - 1) = 0 := by decide
          simp only [Nat.sub_self, Nat.log2_zero, hlog1] at ih1 ih2 ⊢; omega
        · have hL3 : 3 ≤ ws.length := by
            dsimp only [ws] at h2 ⊢; simp only [List.length_cons] at h2 ⊢; omega
          obtain ⟨hl1, hl2⟩ := log2_half_pred_lt hL3
          have hw1_len : ws1.length = ws.length / 2 := by simp [ws1, mid]; omega
          have hw2_len : ws2.length = ws.length - ws.length / 2 := by simp [ws2, mid]
          rw [← hw1_len] at hl1; rw [← hw2_len] at hl2
          let K := Nat.log2 (ws.length - 1) + 2
          have hK3 : 3 ≤ K := by
            dsimp [K]
            have hm : 2 ≤ ws.length - 1 := by omega
            have h1 : 1 ≤ Nat.log2 (ws.length - 1) := by rw [Nat.log2_def]; simp only [hm, ↓reduceIte]; omega
            omega
          have hkm1 : Nat.log2 (ws1.length - 1) + 2 ≤ K - 1 := by dsimp [K]; omega
          have hkm2 : Nat.log2 (ws2.length - 1) + 2 ≤ K - 1 := by dsimp [K]; omega
          dsimp only [r1, r2, len1] at *
          have ih1' : (emitDCDiff (R := R) G i t startLen ws1).1.length ≤
              6 * (K - 1) * ws1.length - 6 :=
            ih1.trans (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hkm1)) 6)
          have ih2' : (emitDCDiff (R := R) G i t _ ws2).1.length ≤
              6 * (K - 1) * ws2.length - 6 :=
            ih2.trans (Nat.sub_le_sub_right (Nat.mul_le_mul_left 6 hkm2 |> Nat.mul_le_mul_right _) 6)
          have hge6_1 : 6 ≤ 6 * (K - 1) * ws1.length := by
            have := Nat.mul_le_mul (Nat.mul_le_mul_left 6 (show 1 ≤ K - 1 by omega)) hw1_pos
            simpa using this
          have hge6_2 : 6 ≤ 6 * (K - 1) * ws2.length := by
            have := Nat.mul_le_mul (Nat.mul_le_mul_left 6 (show 1 ≤ K - 1 by omega)) hw2_pos
            simpa using this
          have hsum_k : 6 * (K - 1) * ws1.length + 6 * (K - 1) * ws2.length + 6 * ws.length =
              6 * K * ws.length := by
            rw [← Nat.mul_add, h12]
            have hsub : K - 1 + 1 = K := by omega
            calc 6 * (K - 1) * ws.length + 6 * ws.length
                = 6 * ((K - 1) + 1) * ws.length := by ring
              _ = 6 * K * ws.length := by rw [hsub]
          have hws1_half : ws1.length ≤ ws.length / 2 := hw1_len.le
          have hsum_dc : (emitDCDiff (R := R) G i t startLen ws1).1.length +
              (emitDCDiff (R := R) G i t
                (startLen + (emitDCDiff (R := R) G i t startLen ws1).1.length) ws2).1.length + 12 ≤
              6 * (K - 1) * ws1.length + 6 * (K - 1) * ws2.length := by omega
          have hm12 : m1.1.length + m2.1.length + 1 ≤ 2 * ws1.length + ws2.length + 1 := by omega
          have htail : 2 * ws1.length + ws2.length + 1 + 6 ≤ 6 * ws.length + 12 := by omega
          change _ ≤ 6 * K * ws.length - 6; omega

private theorem pcLinesAux_cons_pcr {R : Type} [CommRing R] {N : Nat}
    (ax acc : List (MvPolynomial (Fin N) R)) (s : PCStep R N) (ss : List (PCStep R N))
    {p : MvPolynomial (Fin N) R} (hp : pcEvalStep ax acc s = p) :
    pcLinesAux ax acc (s :: ss) = pcLinesAux ax (acc ++ [p]) ss := by
  rw [pcLinesAux, hp]

private theorem pcr_base_ring_eq1 {A : Type} [CommRing A] (a b nb : A) :
    -(a * (b + nb - 1)) + a * b = a * (1 - nb) := by ring

private theorem pcr_base_ring_eq2 {A : Type} [CommRing A] (a b nb c : A) :
    -(c * (a * (b + nb - 1))) + a * b * c = a * c * (1 - nb) := by ring

private theorem pcr_dc_ring_eq {A : Type} [CommRing A] (x a₁ a₂ b₁ b₂ : A) :
    a₂ * (x * a₁ * (1 - b₁)) + (a₁ * b₁) * (x * a₂ * (1 - b₂)) = x * (a₁ * a₂) * (1 - b₁ * b₂) := by
  ring

private theorem polySize_X2_le_three {R : Type} [CommRing R] {N : Nat} (a b : Fin N) :
    polySize (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin N) R) ≤ 3 :=
  (polySize_mul_le _ _).trans (by
    have ha := polySize_X_le (R := R) a
    have hb := polySize_X_le (R := R) b
    have h1 : polySize (MvPolynomial.X a : MvPolynomial (Fin N) R) *
        polySize (MvPolynomial.X b : MvPolynomial (Fin N) R) ≤ 1 * 1 := Nat.mul_le_mul ha hb
    exact h1.trans (by omega))

private theorem polySize_X3_le_three {R : Type} [CommRing R] {N : Nat} (a b c : Fin N) :
    polySize (MvPolynomial.X a * MvPolynomial.X b * MvPolynomial.X c : MvPolynomial (Fin N) R) ≤ 3 :=
  (polySize_mul_le _ _).trans (by
    have hab := polySize_X2_le_three (R := R) a b
    have hc := polySize_X_le (R := R) c
    have h1 : polySize (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin N) R) *
        polySize (MvPolynomial.X c : MvPolynomial (Fin N) R) ≤ 3 * 1 := Nat.mul_le_mul hab hc
    exact h1.trans (by omega))

private theorem emitBaseDiff_spec {R : Type} [CommRing R] {n : Nat}
    (G : SimpleGraphSpec n) (i t r : Fin n) (hne : i ≠ t) (hrt : r ≠ t)
    (acc : List (MvPolynomial (Fin (2 * (n * n))) R)) :
    let res := emitBaseDiff (R := R) G i t r acc.length
    let out := pcLinesAux (pcrAxioms R (mgtCNF G)) acc res.1
    out.length = acc.length + res.1.length ∧
    res.2 < out.length ∧
    out.getD res.2 0 =
      MvPolynomial.X (mgtPosVar i t) *
        mgtNegProd R i ([r].filter fun x => decide (x ≠ i)) *
        (1 - mgtNegProd R t [r]) ∧
    (∀ idx < acc.length, out.getD idx 0 = acc.getD idx 0) ∧
    (∀ q ∈ out, q ∈ acc ∨ polySize q ≤ 3) := by
  let ax := pcrAxioms R (mgtCNF G)
  dsimp only [emitBaseDiff]
  by_cases hri : r = i
  · subst hri
    simp only [↓reduceIte]
    have hj_lt : (mgtCNF G).idxOf (gtAsymClause n r t) < (mgtCNF G).length :=
      List.idxOf_lt_length_of_mem (gtAsymClause_mem_mgtCNF G hne)
    let p0 : MvPolynomial (Fin (2 * (n * n))) R := MvPolynomial.X (mgtPosVar r t) * MvPolynomial.X (mgtPosVar t r)
    let p1 : MvPolynomial (Fin (2 * (n * n))) R := twinBoolAx (R := R) (gtVar n t r)
    let p2 : MvPolynomial (Fin (2 * (n * n))) R := MvPolynomial.X (mgtPosVar r t) * p1
    let p3 : MvPolynomial (Fin (2 * (n * n))) R :=
      MvPolynomial.X (mgtPosVar r t) * mgtNegProd R r ([r].filter fun x => decide (x ≠ r)) * (1 - mgtNegProd R t [r])
    have hp0 : pcEvalStep ax acc (.axiomStep ((mgtCNF G).idxOf (gtAsymClause n r t))) = p0 := by
      dsimp only [pcEvalStep, ax, p0]
      rw [pcrAxioms_clause_getD R (mgtCNF G) hj_lt, List.getElem_idxOf hj_lt, pcrClausePoly_gtAsym]
    have hp1 : pcEvalStep ax (acc ++ [p0])
        (.axiomStep ((mgtCNF G).length + (gtVar n t r).val)) = p1 :=
      pcrAxioms_twin_getD R (mgtCNF G) (gtVar n t r)
    have hp2 : pcEvalStep ax (acc ++ [p0, p1]) (.mulVar (acc.length + 1) (mgtPosVar r t)) = p2 := by
      dsimp only [pcEvalStep, p2]; rw [getD_append_right_mgt]; rfl
    have hp3 : pcEvalStep ax (acc ++ [p0, p1, p2])
        (.lincomb (-1) (acc.length + 2) 1 acc.length) = p3 := by
      dsimp only [pcEvalStep]
      rw [getD_append_right_mgt, show acc.length = acc.length + 0 from rfl, getD_append_right_mgt]
      change (-1 : R) • p2 + (1 : R) • p0 = p3
      have hf_self : ([r].filter fun x => decide (x ≠ r)) = [] := by simp
      dsimp only [p0, p1, p2, p3, twinBoolAx, mgtPosVar, mgtNegVar, mgtNegProd]; rw [hf_self]
      simp only [List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one, neg_smul, one_smul]
      exact pcr_base_ring_eq1 (A := MvPolynomial (Fin (2 * (n * n))) R) _ _ _
    have hout : pcLinesAux ax acc [.axiomStep ((mgtCNF G).idxOf (gtAsymClause n r t)),
        .axiomStep ((mgtCNF G).length + (gtVar n t r).val),
        .mulVar (acc.length + 1) (mgtPosVar r t),
        .lincomb (-1) (acc.length + 2) 1 acc.length] = acc ++ [p0, p1, p2, p3] := by
      rw [pcLinesAux_cons_pcr _ _ _ _ hp0, pcLinesAux_cons_pcr _ _ _ _ hp1, List.append_assoc]
      rw [show [p0] ++ [p1] = [p0, p1] from rfl, pcLinesAux_cons_pcr _ _ _ _ hp2, List.append_assoc]
      rw [show [p0, p1] ++ [p2] = [p0, p1, p2] from rfl, pcLinesAux_cons_pcr _ _ _ _ hp3,
        List.append_assoc, pcLinesAux]; rfl
    rw [show pcrAxioms R (mgtCNF G) = ax from rfl, hout]
    refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil],
      by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
      by rw [getD_append_right_mgt]; rfl,
      fun idx hi => getD_append_left_mgt 0 _ hi, fun q hq => ?_⟩
    rcases List.mem_append.mp hq with hq0 | hqs
    · exact Or.inl hq0
    · right
      have h0s : polySize p0 ≤ 3 := polySize_X2_le_three (mgtPosVar r t) (mgtPosVar t r)
      have h1s : polySize p1 ≤ 3 := polySize_twinBoolAx_le_three (gtVar n t r)
      have h2s : polySize p2 ≤ 3 := (polySize_X_mul_le_mgt (mgtPosVar r t) _).trans h1s
      have h3s : polySize p3 ≤ 3 := polySize_mgtDiff_le_three r t [r]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hqs
      rcases hqs with rfl | rfl | rfl | rfl <;> [exact h0s; exact h1s; exact h2s; exact h3s]
  · simp only [hri, ↓reduceIte]
    have hir : i ≠ r := fun h => hri h.symm
    have hj_lt : (mgtCNF G).idxOf (gtTransClause n i t r) < (mgtCNF G).length :=
      List.idxOf_lt_length_of_mem (gtTransClause_mem_mgtCNF G hne hrt.symm hir)
    let p0 : MvPolynomial (Fin (2 * (n * n))) R :=
      MvPolynomial.X (mgtPosVar i t) * MvPolynomial.X (mgtPosVar t r) * MvPolynomial.X (mgtNegVar i r)
    let p1 : MvPolynomial (Fin (2 * (n * n))) R := twinBoolAx (R := R) (gtVar n t r)
    let p2 : MvPolynomial (Fin (2 * (n * n))) R := MvPolynomial.X (mgtPosVar i t) * p1
    let p3 : MvPolynomial (Fin (2 * (n * n))) R := MvPolynomial.X (mgtNegVar i r) * p2
    let p4 : MvPolynomial (Fin (2 * (n * n))) R :=
      MvPolynomial.X (mgtPosVar i t) * mgtNegProd R i ([r].filter fun x => decide (x ≠ i)) * (1 - mgtNegProd R t [r])
    have hp0 : pcEvalStep ax acc (.axiomStep ((mgtCNF G).idxOf (gtTransClause n i t r))) = p0 := by
      dsimp only [pcEvalStep, ax, p0]
      rw [pcrAxioms_clause_getD R (mgtCNF G) hj_lt, List.getElem_idxOf hj_lt, pcrClausePoly_gtTrans]
    have hp1 : pcEvalStep ax (acc ++ [p0])
        (.axiomStep ((mgtCNF G).length + (gtVar n t r).val)) = p1 :=
      pcrAxioms_twin_getD R (mgtCNF G) (gtVar n t r)
    have hp2 : pcEvalStep ax (acc ++ [p0, p1]) (.mulVar (acc.length + 1) (mgtPosVar i t)) = p2 := by
      dsimp only [pcEvalStep, p2]; rw [getD_append_right_mgt]; rfl
    have hp3 : pcEvalStep ax (acc ++ [p0, p1, p2]) (.mulVar (acc.length + 2) (mgtNegVar i r)) = p3 := by
      dsimp only [pcEvalStep, p3]; rw [getD_append_right_mgt]; rfl
    have hp4 : pcEvalStep ax (acc ++ [p0, p1, p2, p3])
        (.lincomb (-1) (acc.length + 3) 1 acc.length) = p4 := by
      dsimp only [pcEvalStep]
      rw [getD_append_right_mgt, show acc.length = acc.length + 0 from rfl, getD_append_right_mgt]
      change (-1 : R) • p3 + (1 : R) • p0 = p4
      have hf_ne : ([r].filter fun x => decide (x ≠ i)) = [r] := by simp [hri]
      dsimp only [p0, p1, p2, p3, p4, twinBoolAx, mgtPosVar, mgtNegVar, mgtNegProd]; rw [hf_ne]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, neg_smul, one_smul]
      exact pcr_base_ring_eq2 (A := MvPolynomial (Fin (2 * (n * n))) R) _ _ _ _
    have hout : pcLinesAux ax acc [.axiomStep ((mgtCNF G).idxOf (gtTransClause n i t r)),
        .axiomStep ((mgtCNF G).length + (gtVar n t r).val),
        .mulVar (acc.length + 1) (mgtPosVar i t),
        .mulVar (acc.length + 2) (mgtNegVar i r),
        .lincomb (-1) (acc.length + 3) 1 acc.length] = acc ++ [p0, p1, p2, p3, p4] := by
      rw [pcLinesAux_cons_pcr _ _ _ _ hp0, pcLinesAux_cons_pcr _ _ _ _ hp1, List.append_assoc]
      rw [show [p0] ++ [p1] = [p0, p1] from rfl, pcLinesAux_cons_pcr _ _ _ _ hp2, List.append_assoc]
      rw [show [p0, p1] ++ [p2] = [p0, p1, p2] from rfl, pcLinesAux_cons_pcr _ _ _ _ hp3, List.append_assoc]
      rw [show [p0, p1, p2] ++ [p3] = [p0, p1, p2, p3] from rfl, pcLinesAux_cons_pcr _ _ _ _ hp4,
        List.append_assoc, pcLinesAux]; rfl
    rw [show pcrAxioms R (mgtCNF G) = ax from rfl, hout]
    refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil],
      by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
      by rw [getD_append_right_mgt]; rfl,
      fun idx hi => getD_append_left_mgt 0 _ hi, fun q hq => ?_⟩
    rcases List.mem_append.mp hq with hq0 | hqs
    · exact Or.inl hq0
    · right
      have h0s : polySize p0 ≤ 3 := polySize_X3_le_three (mgtPosVar i t) (mgtPosVar t r) (mgtNegVar i r)
      have h1s : polySize p1 ≤ 3 := polySize_twinBoolAx_le_three (gtVar n t r)
      have h2s : polySize p2 ≤ 3 := (polySize_X_mul_le_mgt (mgtPosVar i t) _).trans h1s
      have h3s : polySize p3 ≤ 3 := (polySize_X_mul_le_mgt (mgtNegVar i r) _).trans h2s
      have h4s : polySize p4 ≤ 3 := polySize_mgtDiff_le_three i t [r]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hqs
      rcases hqs with rfl | rfl | rfl | rfl | rfl <;>
        [exact h0s; exact h1s; exact h2s; exact h3s; exact h4s]

private theorem emitDCDiff_spec {R : Type} [CommRing R] {n : Nat}
    (G : SimpleGraphSpec n) (i t : Fin n) (hne : i ≠ t) :
    ∀ (L : Nat) (ws : List (Fin n)) (acc : List (MvPolynomial (Fin (2 * (n * n))) R)),
      ws.length = L → 1 ≤ ws.length → (∀ r ∈ ws, r ≠ t) →
      let res := emitDCDiff (R := R) G i t acc.length ws
      let out := pcLinesAux (pcrAxioms R (mgtCNF G)) acc res.1
      out.length = acc.length + res.1.length ∧
      res.2 < out.length ∧
      out.getD res.2 0 =
        MvPolynomial.X (mgtPosVar i t) *
          mgtNegProd R i (ws.filter fun r => decide (r ≠ i)) *
          (1 - mgtNegProd R t ws) ∧
      (∀ idx < acc.length, out.getD idx 0 = acc.getD idx 0) ∧
      (∀ q ∈ out, q ∈ acc ∨ polySize q ≤ 3) := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
      intro ws acc hlen hpos hrt
      rcases ws with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · cases hpos
      · unfold emitDCDiff
        exact emitBaseDiff_spec G i t a hne (hrt a List.mem_cons_self) acc
      · let ws := a :: b :: rest
        change let res := emitDCDiff (R := R) G i t acc.length ws; _; rw [emitDCDiff]
        let mid := ws.length / 2
        let ws1 := ws.take mid
        let ws2 := ws.drop mid
        have hw1_pos : 1 ≤ ws1.length := by simp [ws1, mid, ws]; omega
        have hw2_pos : 1 ≤ ws2.length := by simp [ws2, mid, ws]; omega
        have hw1_lt : ws1.length < L := by simp [ws1, mid, ws] at hlen ⊢; omega
        have hw2_lt : ws2.length < L := by simp [ws2, mid, ws] at hlen ⊢; omega
        have hws1_sub : ∀ r ∈ ws1, r ≠ t := fun r hr => hrt r (List.mem_of_mem_take hr)
        have hws2_sub : ∀ r ∈ ws2, r ≠ t := fun r hr => hrt r (List.mem_of_mem_drop hr)
        let ax := pcrAxioms R (mgtCNF G)
        let r1 := emitDCDiff (R := R) G i t acc.length ws1
        let out1 := pcLinesAux ax acc r1.1
        have ih1 := ih ws1.length hw1_lt ws1 acc rfl hw1_pos hws1_sub
        have hout1_len : out1.length = acc.length + r1.1.length := ih1.1
        let len1 := acc.length + r1.1.length
        let r2 := emitDCDiff (R := R) G i t len1 ws2
        let out2 := pcLinesAux ax out1 r2.1
        have ih2 := ih ws2.length hw2_lt ws2 out1 rfl hw2_pos hws2_sub
        have hout2_len : out2.length = out1.length + r2.1.length := by simpa [out2, r2, len1, ← hout1_len] using ih2.1
        have ihr2_lt : r2.2 < out2.length := by simpa [out2, r2, len1, ← hout1_len] using ih2.2.1
        have ihr2_val : out2.getD r2.2 0 =
            MvPolynomial.X (mgtPosVar i t) *
              mgtNegProd R i (ws2.filter fun r => decide (r ≠ i)) *
              (1 - mgtNegProd R t ws2) := by
          simpa [out2, r2, len1, ← hout1_len] using ih2.2.2.1
        have ihr2_old : ∀ idx < out1.length, out2.getD idx 0 = out1.getD idx 0 := by
          simpa [out2, r2, len1, ← hout1_len] using ih2.2.2.2.1
        have ihr2_mem : ∀ q ∈ out2, q ∈ out1 ∨ polySize q ≤ 3 := by
          simpa [out2, r2, len1, ← hout1_len] using ih2.2.2.2.2
        let len2 := len1 + r2.1.length
        let mul1Vars := (ws2.filter fun u => decide (u ≠ i)).map (mgtNegVar i ·)
        let m1 := emitMulList (R := R) r1.2 len2 mul1Vars
        let out3 := pcLinesAux ax out2 m1.1
        have hr1_lt_out1 : r1.2 < out1.length := ih1.2.1
        have hr1_lt_out2 : r1.2 < out2.length := lt_of_lt_of_le hr1_lt_out1 (by rw [hout2_len]; omega)
        have hm1 := emitMulList_spec ax mul1Vars out2 r1.2 hr1_lt_out2
        have hlen2_eq : len2 = out2.length := by rw [hout2_len, hout1_len]
        have hm1_len : out3.length = out2.length + mul1Vars.length := by simpa [out3, m1, ← hlen2_eq] using hm1.1
        have hm1_lt : m1.2 < out3.length := by simpa [out3, m1, ← hlen2_eq] using hm1.2.1
        have hm1_val : out3.getD m1.2 0 =
            ((mul1Vars.map (MvPolynomial.X (R := R))).prod) * out2.getD r1.2 0 := by
          simpa [out3, m1, ← hlen2_eq] using hm1.2.2.1
        have hm1_old : ∀ idx < out2.length, out3.getD idx 0 = out2.getD idx 0 := by
          simpa [out3, m1, ← hlen2_eq] using hm1.2.2.2.1
        have hm1_mem : ∀ q ∈ out3, q ∈ out2 ∨ polySize q ≤ polySize (out2.getD r1.2 0) := by
          simpa [out3, m1, ← hlen2_eq] using hm1.2.2.2.2
        let len3 := len2 + m1.1.length
        let mul2Vars := ((ws1.filter fun u => decide (u ≠ i)).map (mgtNegVar i ·)) ++ ws1.map (mgtNegVar t ·)
        let m2 := emitMulList (R := R) r2.2 len3 mul2Vars
        let out4 := pcLinesAux ax out3 m2.1
        have hr2_lt_out3 : r2.2 < out3.length := lt_of_lt_of_le ihr2_lt (by rw [hm1_len]; omega)
        have hm2 := emitMulList_spec ax mul2Vars out3 r2.2 hr2_lt_out3
        have hlen3_eq : len3 = out3.length := by
          have hm1_l : m1.1.length = mul1Vars.length := emitMulList_length _ _ _
          omega
        have hm2_len : out4.length = out3.length + mul2Vars.length := by simpa [out4, m2, ← hlen3_eq] using hm2.1
        have hm2_lt : m2.2 < out4.length := by simpa [out4, m2, ← hlen3_eq] using hm2.2.1
        have hm2_val : out4.getD m2.2 0 =
            ((mul2Vars.map (MvPolynomial.X (R := R))).prod) * out3.getD r2.2 0 := by
          simpa [out4, m2, ← hlen3_eq] using hm2.2.2.1
        have hm2_old : ∀ idx < out3.length, out4.getD idx 0 = out3.getD idx 0 := by
          simpa [out4, m2, ← hlen3_eq] using hm2.2.2.2.1
        have hm2_mem : ∀ q ∈ out4, q ∈ out3 ∨ polySize q ≤ polySize (out3.getD r2.2 0) := by
          simpa [out4, m2, ← hlen3_eq] using hm2.2.2.2.2
        have hjoin : ws1 ++ ws2 = ws := List.take_append_drop mid ws
        have hr1_val_out2 : out2.getD r1.2 0 = out1.getD r1.2 0 := ihr2_old r1.2 ih1.2.1
        have hr2_val_out3 : out3.getD r2.2 0 = out2.getD r2.2 0 := hm1_old r2.2 ihr2_lt
        have hm1_val_out4 : out4.getD m1.2 0 = out3.getD m1.2 0 := hm2_old m1.2 hm1_lt
        have hm1_prod_eq : (mul1Vars.map (MvPolynomial.X (R := R))).prod =
            mgtNegProd R i (ws2.filter fun r => decide (r ≠ i)) := by
          dsimp only [mul1Vars, mgtNegProd]; rw [List.map_map]; rfl
        have hm2_prod_eq : (mul2Vars.map (MvPolynomial.X (R := R))).prod =
            mgtNegProd R i (ws1.filter fun r => decide (r ≠ i)) * mgtNegProd R t ws1 := by
          dsimp only [mul2Vars, mgtNegProd]; rw [List.map_append, List.prod_append, List.map_map, List.map_map]; rfl
        have hfinal_val : (1 : R) • out4.getD m1.2 0 + (1 : R) • out4.getD m2.2 0 =
            MvPolynomial.X (mgtPosVar i t) *
              mgtNegProd R i (ws.filter fun r => decide (r ≠ i)) *
              (1 - mgtNegProd R t ws) := by
          rw [hm1_val_out4, hm1_val, hm1_prod_eq, hr1_val_out2, ih1.2.2.1]
          rw [hm2_val, hm2_prod_eq, hr2_val_out3, ihr2_val]
          have hfa : mgtNegProd R i (ws.filter fun r => decide (r ≠ i)) =
              mgtNegProd R i (ws1.filter fun r => decide (r ≠ i)) *
              mgtNegProd R i (ws2.filter fun r => decide (r ≠ i)) := by
            rw [← hjoin, List.filter_append, mgtNegProd_append]
          have hfb : mgtNegProd R t ws = mgtNegProd R t ws1 * mgtNegProd R t ws2 := by rw [← hjoin, mgtNegProd_append]
          rw [hfa, hfb, one_smul, one_smul]; exact pcr_dc_ring_eq
            (MvPolynomial.X (mgtPosVar i t) : MvPolynomial (Fin (2 * (n * n))) R)
            (mgtNegProd R i (ws1.filter fun r => decide (r ≠ i)))
            (mgtNegProd R i (ws2.filter fun r => decide (r ≠ i)))
            (mgtNegProd R t ws1) (mgtNegProd R t ws2)
        let pFinal : MvPolynomial (Fin (2 * (n * n))) R :=
          MvPolynomial.X (mgtPosVar i t) *
            mgtNegProd R i (ws.filter fun r => decide (r ≠ i)) *
            (1 - mgtNegProd R t ws)
        let resS := r1.1 ++ r2.1 ++ m1.1 ++ m2.1 ++ [PCStep.lincomb 1 m1.2 1 m2.2]
        have hout_eq : pcLinesAux ax acc resS = out4 ++ [pFinal] := by
          dsimp only [resS]
          rw [pcLinesAux_append_pcr, pcLinesAux_append_pcr, pcLinesAux_append_pcr, pcLinesAux_append_pcr]
          change pcLinesAux ax out4 [PCStep.lincomb 1 m1.2 1 m2.2] = out4 ++ [pFinal]
          simp only [pcLinesAux, pcEvalStep]; rw [hfinal_val]
        have hidx_eq : out4.length =
            acc.length + r1.1.length + r2.1.length + m1.1.length + m2.1.length := by
          have hm1_l : m1.1.length = mul1Vars.length := emitMulList_length _ _ _
          have hm2_l : m2.1.length = mul2Vars.length := emitMulList_length _ _ _
          omega
        have hlen_eq : (out4 ++ [pFinal]).length = acc.length + resS.length := by
          dsimp only [resS]; simp only [List.length_append, List.length_singleton]; omega
        rw [show pcrAxioms R (mgtCNF G) = ax from rfl]
        change (pcLinesAux ax acc resS).length = acc.length + resS.length ∧
          acc.length + r1.1.length + r2.1.length + m1.1.length + m2.1.length < (pcLinesAux ax acc resS).length ∧
          (pcLinesAux ax acc resS).getD
              (acc.length + r1.1.length + r2.1.length + m1.1.length + m2.1.length) 0 =
            MvPolynomial.X (mgtPosVar i t) *
              mgtNegProd R i (ws.filter fun r => decide (r ≠ i)) *
              (1 - mgtNegProd R t ws) ∧
          (∀ idx < acc.length, (pcLinesAux ax acc resS).getD idx 0 = acc.getD idx 0) ∧
          (∀ q ∈ pcLinesAux ax acc resS, q ∈ acc ∨ polySize q ≤ 3)
        rw [hout_eq]
        refine ⟨hlen_eq, by simp only [List.length_append, List.length_singleton, hidx_eq]; omega, ?_, ?_, ?_⟩
        · rw [← hidx_eq, show out4.length = out4.length + 0 from rfl, getD_append_right_mgt]; rfl
        · intro idx hidx
          have h4 : out4.getD idx 0 = acc.getD idx 0 := by
            rw [hm2_old idx (by omega), hm1_old idx (by omega), ihr2_old idx (by omega), ih1.2.2.2.1 idx hidx]
          rw [getD_append_left_mgt 0 _ (by omega), h4]
        · intro q hq
          rcases List.mem_append.mp hq with hq4 | hqf
          · have hp_r1 : polySize (out2.getD r1.2 0) ≤ 3 := by
              rw [hr1_val_out2, ih1.2.2.1]; exact polySize_mgtDiff_le_three i t ws1
            have hp_r2 : polySize (out3.getD r2.2 0) ≤ 3 := by
              rw [hr2_val_out3, ihr2_val]; exact polySize_mgtDiff_le_three i t ws2
            rcases hm2_mem q hq4 with hq3 | hsz
            · rcases hm1_mem q hq3 with hq2 | hsz
              · rcases ihr2_mem q hq2 with hq1 | hsz
                · exact ih1.2.2.2.2 q hq1
                · exact Or.inr hsz
              · exact Or.inr (hsz.trans hp_r1)
            · exact Or.inr (hsz.trans hp_r2)
          · right; rw [List.mem_singleton.mp hqf]
            exact polySize_mgtDiff_le_three i t ws

private def vertsLt (n m : Nat) : List (Fin n) := (List.finRange n).filter (fun r => decide (r.val < m))

private def vertsLtExcl (n m : Nat) (i : Fin n) : List (Fin n) := (vertsLt n m).filter (fun r => decide (r ≠ i))

private theorem vertsLt_length_le (n m : Nat) : (vertsLt n m).length ≤ m := by
  dsimp only [vertsLt]
  have hnd : ((List.finRange n).filter (fun r => decide (r.val < m))).Nodup := (List.nodup_finRange n).filter _
  have hmap_nd : (((List.finRange n).filter (fun r => decide (r.val < m))).map Fin.val).Nodup :=
    hnd.map (fun _ _ h => Fin.ext h)
  have hcard := mgt_nodup_length_le_of_subset _ _ hmap_nd fun v hv => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
    exact List.mem_range.mpr (decide_eq_true_eq.mp (List.mem_filter.mp hr).2)
  simpa [List.length_map, List.length_range] using hcard

private theorem vertsLtExcl_top_eq {n m : Nat} (t : Fin n) (ht : t.val = m) :
    vertsLtExcl n (m + 1) t = vertsLt n m := by
  dsimp only [vertsLtExcl, vertsLt]; rw [List.filter_filter]
  refine List.filter_congr fun r _ => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hne, hlt⟩
    have hv : r.val ≠ t.val := fun h => hne (Fin.ext h)
    omega
  · intro hlt
    exact ⟨fun h => by rw [h, ht] at hlt; omega, by omega⟩

private theorem perm_vertsLtExcl_cons {n m : Nat} {i t : Fin n} (ht : t.val = m) (hne : i ≠ t) :
    (t :: vertsLtExcl n m i).Perm (vertsLtExcl n (m + 1) i) := by
  have hnd1 : (t :: vertsLtExcl n m i).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, ((List.nodup_finRange n).filter _).filter _⟩
    intro hm; simp only [vertsLtExcl, vertsLt, List.mem_filter, decide_eq_true_eq] at hm; omega
  have hnd2 : (vertsLtExcl n (m + 1) i).Nodup := ((List.nodup_finRange n).filter _).filter _
  refine List.perm_iff_count.mpr fun x => ?_
  have hm_iff : x ∈ t :: vertsLtExcl n m i ↔ x ∈ vertsLtExcl n (m + 1) i := by
    simp only [List.mem_cons, vertsLtExcl, vertsLt, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro (rfl | ⟨hlt, hxi⟩)
      · exact ⟨by omega, hne.symm⟩
      · exact ⟨by omega, hxi⟩
    · rintro ⟨hlt, hxi⟩
      by_cases hxt : x = t
      · exact Or.inl hxt
      · have hv : x.val ≠ t.val := fun h => hxt (Fin.ext h)
        exact Or.inr ⟨by omega, hxi⟩
  by_cases hx : x ∈ vertsLtExcl n (m + 1) i
  · simp only [List.Nodup.count hnd1, List.Nodup.count hnd2, hm_iff.mpr hx, hx, ↓reduceIte]
  · simp only [List.Nodup.count hnd1, List.Nodup.count hnd2,
      show ¬ x ∈ t :: vertsLtExcl n m i from fun h => hx (hm_iff.mp h), hx, ↓reduceIte]

private def emitStageInitLoop {R : Type} {n : Nat} (G : SimpleGraphSpec n) :
    List (Fin n) → Nat → (Fin n → Nat) → List (PCStep R (2 * (n * n))) × (Fin n → Nat)
  | [], _, idxMap => ([], idxMap)
  | u :: us, curLen, idxMap =>
      let j := (mgtCNF G).idxOf (mgtNoMaxClause G u)
      let extra := ((vertsLtExcl n n u).filter (fun r => decide (r ∉ nbrs G u))).map (mgtNegVar u ·)
      let m := emitMulList curLen (curLen + 1) extra
      let idxMap' := fun z => if z = u then m.2 else idxMap z
      let rest := emitStageInitLoop G us (curLen + 1 + m.1.length) idxMap'
      (.axiomStep j :: (m.1 ++ rest.1), rest.2)

private theorem emitStageInitLoop_length_le {R : Type} {n : Nat} (G : SimpleGraphSpec n) :
    ∀ (us : List (Fin n)) (curLen : Nat) (idxMap : Fin n → Nat),
      (emitStageInitLoop (R := R) G us curLen idxMap).1.length ≤ us.length * (n + 1)
  | [], _, _ => by simp [emitStageInitLoop]
  | u :: us, curLen, idxMap => by
      let extra := ((vertsLtExcl n n u).filter (fun r => decide (r ∉ nbrs G u))).map (mgtNegVar u ·)
      let m := emitMulList (R := R) curLen (curLen + 1) extra
      have ih := emitStageInitLoop_length_le (R := R) G us (curLen + 1 + m.1.length)
        (fun z => if z = u then m.2 else idxMap z)
      have hm_le : m.1.length ≤ n := by
        dsimp only [m, extra]; rw [emitMulList_length, List.length_map]
        exact (List.length_filter_le _ _).trans ((List.length_filter_le _ _).trans
          ((List.length_filter_le _ _).trans (by rw [List.length_finRange])))
      dsimp only [emitStageInitLoop]; dsimp only [m, extra] at ih hm_le
      rw [List.length_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

private theorem emitStageInitLoop_spec {R : Type} [CommRing R] {n : Nat}
    (G : SimpleGraphSpec n) :
    ∀ (us : List (Fin n)) (acc : List (MvPolynomial (Fin (2 * (n * n))) R))
      (idxMap : Fin n → Nat),
      us.Nodup →
      let res := emitStageInitLoop (R := R) G us acc.length idxMap
      let out := pcLinesAux (pcrAxioms R (mgtCNF G)) acc res.1
      out.length = acc.length + res.1.length ∧
      (∀ u ∈ us, res.2 u < out.length ∧ out.getD (res.2 u) 0 = mgtNegProd R u (vertsLtExcl n n u)) ∧
      (∀ u, u ∉ us → res.2 u = idxMap u ∧ (idxMap u < acc.length → out.getD (idxMap u) 0 = acc.getD (idxMap u) 0)) ∧
      (∀ q ∈ out, q ∈ acc ∨ polySize q ≤ 3)
  | [], acc, idxMap, _ => by
      refine ⟨by simp [emitStageInitLoop, pcLinesAux], fun _ h => absurd h List.not_mem_nil,
        fun _ _ => ⟨rfl, fun _ => rfl⟩, fun q hq => Or.inl hq⟩
  | u :: us, acc, idxMap, hnd => by
      obtain ⟨hu_nin, hus_nd⟩ := List.nodup_cons.mp hnd
      let ax := pcrAxioms R (mgtCNF G)
      let j := (mgtCNF G).idxOf (mgtNoMaxClause G u)
      have hj_lt : j < (mgtCNF G).length := List.idxOf_lt_length_of_mem (mgtNoMaxClause_mem_mgtCNF G u)
      let p0 := mgtNegProd (R := R) u (nbrs G u)
      have hp0 : pcEvalStep ax acc (.axiomStep j) = p0 := by
        dsimp only [pcEvalStep, ax, j, p0]
        rw [pcrAxioms_clause_getD R (mgtCNF G) hj_lt, List.getElem_idxOf hj_lt, pcrClausePoly_mgtNoMax]
      let acc1 := acc ++ [p0]
      let extra := ((vertsLtExcl n n u).filter (fun r => decide (r ∉ nbrs G u))).map (mgtNegVar u ·)
      let m := emitMulList (R := R) acc.length acc1.length extra
      have hm := emitMulList_spec ax extra acc1 acc.length (by simp [acc1])
      let acc2 := pcLinesAux ax acc1 m.1
      have hacc1_get : acc1.getD acc.length 0 = p0 := by
        rw [show acc.length = acc.length + 0 from rfl, getD_append_right_mgt]; rfl
      have hperm_u : (nbrs G u ++ (vertsLtExcl n n u).filter (fun r => decide (r ∉ nbrs G u))).Perm
          (vertsLtExcl n n u) := by
        let ext := (vertsLtExcl n n u).filter (fun r => decide (r ∉ nbrs G u))
        have hnd_lhs : (nbrs G u ++ ext).Nodup := by
          rw [List.nodup_append]
          refine ⟨nodup_nbrs G u, ((List.nodup_finRange n).filter _).filter _ |>.filter _, ?_⟩
          intro a ha b hb heq
          subst heq; dsimp only [ext] at hb; rw [List.mem_filter] at hb; exact absurd ha (decide_eq_true_eq.mp hb.2)
        have hnd_rhs : (vertsLtExcl n n u).Nodup := ((List.nodup_finRange n).filter _).filter _
        refine (List.perm_ext_iff_of_nodup hnd_lhs hnd_rhs).mpr fun x => ?_
        simp only [List.mem_append, ext, List.mem_filter, vertsLtExcl, vertsLt,
          List.mem_finRange, true_and, decide_eq_true_eq]
        constructor
        · rintro (hnb | ⟨⟨hlt, hne⟩, _⟩)
          · exact ⟨x.isLt, fun he => by subst he; exact self_not_mem_nbrs G x hnb⟩
          · exact ⟨hlt, hne⟩
        · intro ⟨hlt, hne⟩
          by_cases hnb : x ∈ nbrs G u
          · exact Or.inl hnb
          · exact Or.inr ⟨⟨hlt, hne⟩, hnb⟩
      have h_extra : (extra.map (MvPolynomial.X (R := R))).prod =
          mgtNegProd R u ((vertsLtExcl n n u).filter (fun r => decide (r ∉ nbrs G u))) := by
        dsimp only [extra, mgtNegProd]; rw [List.map_map]; rfl
      have hm_val : acc2.getD m.2 0 = mgtNegProd R u (vertsLtExcl n n u) := by
        dsimp only [acc2]
        rw [hm.2.2.1, hacc1_get, h_extra, show p0 = mgtNegProd R u (nbrs G u) from rfl,
          mul_comm _ (mgtNegProd R u (nbrs G u)), ← mgtNegProd_append R u]
        exact mgtNegProd_perm R u hperm_u
      let idxMap' : Fin n → Nat := fun z => if z = u then m.2 else idxMap z
      have ih := emitStageInitLoop_spec G us acc2 idxMap' hus_nd
      have hm_eq : emitMulList (R := R) acc.length (acc.length + 1) extra = m :=
        congrArg (fun l => emitMulList (R := R) acc.length l extra) (by simp [acc1])
      have hacc2_len : acc2.length = acc.length + 1 + m.1.length := by
        dsimp only [acc2]; rw [hm.1, emitMulList_length]; simp [acc1]
      have hrest_eq : emitStageInitLoop (R := R) G us (acc.length + 1 + m.1.length) idxMap' =
          emitStageInitLoop (R := R) G us acc2.length idxMap' :=
        congrArg (fun l => emitStageInitLoop (R := R) G us l idxMap') hacc2_len.symm
      dsimp only [emitStageInitLoop]
      rw [show pcrAxioms R (mgtCNF G) = ax from rfl, hm_eq, hrest_eq, pcLinesAux, hp0, pcLinesAux_append_pcr]
      change (pcLinesAux ax acc2 (emitStageInitLoop (R := R) G us acc2.length idxMap').1).length =
          acc.length + (PCStep.axiomStep j :: (m.1 ++ (emitStageInitLoop (R := R) G us acc2.length idxMap').1)).length ∧
        (∀ v ∈ u :: us,
          (emitStageInitLoop (R := R) G us acc2.length idxMap').2 v <
            (pcLinesAux ax acc2 (emitStageInitLoop (R := R) G us acc2.length idxMap').1).length ∧
          (pcLinesAux ax acc2 (emitStageInitLoop (R := R) G us acc2.length idxMap').1).getD
              ((emitStageInitLoop (R := R) G us acc2.length idxMap').2 v) 0 =
            mgtNegProd R v (vertsLtExcl n n v)) ∧
        (∀ v, v ∉ u :: us →
          (emitStageInitLoop (R := R) G us acc2.length idxMap').2 v = idxMap v ∧
          (idxMap v < acc.length →
            (pcLinesAux ax acc2 (emitStageInitLoop (R := R) G us acc2.length idxMap').1).getD
              (idxMap v) 0 = acc.getD (idxMap v) 0)) ∧
        (∀ q ∈ pcLinesAux ax acc2 (emitStageInitLoop (R := R) G us acc2.length idxMap').1, q ∈ acc ∨ polySize q ≤ 3)
      refine ⟨by rw [ih.1, hacc2_len, List.length_cons, List.length_append]; omega, ?_, ?_, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv_tail
        · have hv_out := ih.2.2.1 v hu_nin
          rw [hv_out.1]
          have hidx_v : idxMap' v = m.2 := by simp [idxMap']
          refine ⟨?_, ?_⟩
          · rw [hidx_v]
            exact lt_of_lt_of_le hm.2.1
              (show acc2.length ≤
                  (pcLinesAux ax acc2 (emitStageInitLoop (R := R) G us acc2.length idxMap').1).length by
                rw [ih.1]; omega)
          · rw [hv_out.2 (hidx_v.symm ▸ hm.2.1), hidx_v, hm_val]
        · exact ih.2.1 v hv_tail
      · intro v hv_nin
        have hv_ne : v ≠ u := fun h => hv_nin (h ▸ List.mem_cons_self)
        have hv_us : v ∉ us := fun h => hv_nin (List.mem_cons_of_mem u h)
        have hv1 := ih.2.2.1 v hv_us
        have hidx_v : idxMap' v = idxMap v := by simp [idxMap', hv_ne]
        refine ⟨hv1.1.trans hidx_v, fun hlt => ?_⟩
        rw [← hidx_v] at hlt ⊢
        rw [hv1.2 (lt_of_lt_of_le hlt (show acc.length ≤ acc2.length by rw [hacc2_len]; omega))]
        dsimp only [acc2]
        rw [hm.2.2.2.1 _ (by simp [acc1]; omega), getD_append_left_mgt 0 _ hlt]
      · intro q hq
        rcases ih.2.2.2 q hq with hq2 | hqsz
        · have hp0_sz : polySize p0 ≤ 3 :=
            (polySize_mgtNegProd_le_one u (nbrs G u)).trans (by omega)
          rcases hm.2.2.2.2 q hq2 with hq1 | hqsz'
          · rcases List.mem_append.mp hq1 with hq0 | hqp0
            · exact Or.inl hq0
            · rw [List.mem_singleton.mp hqp0]; exact Or.inr hp0_sz
          · rw [hacc1_get] at hqsz'; exact Or.inr (hqsz'.trans hp0_sz)
        · exact Or.inr hqsz

private def emitElimVertexForI {R : Type} [CommRing R] {n : Nat}
    (G : SimpleGraphSpec n) (m : Nat) (i t : Fin n) (idxI idxT curLen : Nat) :
    List (PCStep R (2 * (n * n))) × Nat :=
  let ws := vertsLt n m
  let dc := emitDCDiff (R := R) G i t curLen ws
  let len1 := curLen + dc.1.length
  let exclVars := (vertsLtExcl n m i).map (mgtNegVar i ·)
  let m1 := emitMulList (R := R) idxT len1 (mgtPosVar i t :: exclVars)
  let len2 := len1 + m1.1.length
  let sAdd1 : PCStep R (2 * (n * n)) := .lincomb 1 dc.2 1 m1.2
  let k := (mgtCNF G).length + (gtVar n i t).val
  let sAx : PCStep R (2 * (n * n)) := .axiomStep k
  let len3 := len2 + 2
  let m2 := emitMulList (R := R) (len2 + 1) len3 exclVars
  let len4 := len3 + m2.1.length
  let sSum : PCStep R (2 * (n * n)) := .lincomb 1 idxI 1 len2
  let sRes : PCStep R (2 * (n * n)) := .lincomb 1 len4 (-1) m2.2
  (dc.1 ++ m1.1 ++ [sAdd1, sAx] ++ m2.1 ++ [sSum, sRes], len4 + 1)

private theorem emitElimVertexForI_length_le {R : Type} [CommRing R] {n : Nat}
    (G : SimpleGraphSpec n) (m : Nat) (hm : 1 ≤ m) (i t : Fin n) (idxI idxT curLen : Nat) :
    (emitElimVertexForI (R := R) G m i t idxI idxT curLen).1.length ≤ 6 * (Nat.log2 (m - 1) + 2) * m + 2 * m + 2 := by
  dsimp only [emitElimVertexForI]
  have hws_le := vertsLt_length_le n m
  have hws_pos : 1 ≤ (vertsLt n m).length := by
    have h0 : (⟨0, by have := i.isLt; omega⟩ : Fin n) ∈ vertsLt n m :=
      List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hm⟩
    exact List.length_pos_of_mem h0
  have hdc := emitDCDiff_length_le (R := R) G i t (vertsLt n m).length (vertsLt n m) curLen rfl hws_pos
  have hexcl_le : (vertsLtExcl n m i).length ≤ m := (List.length_filter_le _ _).trans hws_le
  have hlog_le : Nat.log2 ((vertsLt n m).length - 1) ≤ Nat.log2 (m - 1) := mgt_log2_mono (by omega)
  have hdc' : (emitDCDiff (R := R) G i t curLen (vertsLt n m)).1.length + 5 ≤
      6 * (Nat.log2 (m - 1) + 2) * m := by
    have hge6 : 6 ≤ 6 * (Nat.log2 ((vertsLt n m).length - 1) + 2) * (vertsLt n m).length := by
      have h1 : 1 ≤ Nat.log2 ((vertsLt n m).length - 1) + 2 := by omega
      have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left 6 h1) hws_pos
      simpa using h2
    have hsub5 : (emitDCDiff (R := R) G i t curLen (vertsLt n m)).1.length + 5 ≤
        6 * (Nat.log2 ((vertsLt n m).length - 1) + 2) * (vertsLt n m).length := by omega
    exact hsub5.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 6 (Nat.add_le_add_right hlog_le 2)) hws_le)
  simp only [List.length_append, List.length_cons, List.length_nil, emitMulList_length, List.length_map]; omega

private theorem emitElimVertexForI_spec {R : Type} [CommRing R] {n : Nat}
    (G : SimpleGraphSpec n) (m : Nat) (hm : 1 ≤ m) (i t : Fin n)
    (hi : i.val < m) (ht : t.val = m)
    (acc : List (MvPolynomial (Fin (2 * (n * n))) R)) (idxI idxT : Nat)
    (hI_lt : idxI < acc.length) (hT_lt : idxT < acc.length)
    (hI_val : acc.getD idxI 0 = mgtNegProd R i (vertsLtExcl n (m + 1) i))
    (hT_val : acc.getD idxT 0 = mgtNegProd R t (vertsLt n m)) :
    let res := emitElimVertexForI (R := R) G m i t idxI idxT acc.length
    let out := pcLinesAux (pcrAxioms R (mgtCNF G)) acc res.1
    out.length = acc.length + res.1.length ∧
    res.2 < out.length ∧
    out.getD res.2 0 = mgtNegProd R i (vertsLtExcl n m i) ∧
    (∀ idx < acc.length, out.getD idx 0 = acc.getD idx 0) ∧
    (∀ q ∈ out, q ∈ acc ∨ polySize q ≤ 3) := by
  have hne : i ≠ t := fun h => by rw [h, ht] at hi; omega
  have hws_pos : 1 ≤ (vertsLt n m).length := by
    have h0 : (⟨0, by omega⟩ : Fin n) ∈ vertsLt n m := List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hm⟩
    exact List.length_pos_of_mem h0
  have hws_t : ∀ r ∈ vertsLt n m, r ≠ t := fun r hr heq => by
    rw [heq] at hr; simp only [vertsLt, List.mem_filter, decide_eq_true_eq] at hr; omega
  let ax := pcrAxioms R (mgtCNF G)
  let ws := vertsLt n m
  let dc := emitDCDiff (R := R) G i t acc.length ws
  let out1 := pcLinesAux ax acc dc.1
  have hdc := emitDCDiff_spec G i t hne ws.length ws acc rfl hws_pos hws_t
  let exclVars := (vertsLtExcl n m i).map (mgtNegVar i ·)
  let len1 := acc.length + dc.1.length
  let m1 := emitMulList (R := R) idxT len1 (mgtPosVar i t :: exclVars)
  let out2 := pcLinesAux ax out1 m1.1
  have hout1_len : out1.length = len1 := hdc.1
  have hm1 := emitMulList_spec ax (mgtPosVar i t :: exclVars) out1 idxT
    (lt_of_lt_of_le hT_lt (show acc.length ≤ out1.length by rw [hdc.1]; omega))
  have hm1_len : out2.length = out1.length + (mgtPosVar i t :: exclVars).length := by
    simpa [out2, m1, ← hout1_len] using hm1.1
  have hm1_lt : m1.2 < out2.length := by simpa [out2, m1, ← hout1_len] using hm1.2.1
  have hm1_get : out2.getD m1.2 0 =
      ((mgtPosVar i t :: exclVars).map (MvPolynomial.X (R := R))).prod * out1.getD idxT 0 := by
    simpa [out2, m1, ← hout1_len] using hm1.2.2.1
  have hm1_old : ∀ idx < out1.length, out2.getD idx 0 = out1.getD idx 0 := by
    simpa [out2, m1, ← hout1_len] using hm1.2.2.2.1
  have hm1_mem : ∀ q ∈ out2, q ∈ out1 ∨ polySize q ≤ polySize (out1.getD idxT 0) := by
    simpa [out2, m1, ← hout1_len] using hm1.2.2.2.2
  have hT_out1 : out1.getD idxT 0 = mgtNegProd R t ws := by rw [hdc.2.2.2.1 idxT hT_lt, hT_val]
  have hm1_val : out2.getD m1.2 0 =
      MvPolynomial.X (mgtPosVar i t) * mgtNegProd R i (vertsLtExcl n m i) * mgtNegProd R t ws := by
    rw [hm1_get, hT_out1, List.map_cons, List.prod_cons]
    have hex : (exclVars.map (MvPolynomial.X (R := R))).prod = mgtNegProd R i (vertsLtExcl n m i) := by
      dsimp only [exclVars, mgtNegProd]; rw [List.map_map]; rfl
    rw [hex, mul_assoc]
  have hdc_out2 : out2.getD dc.2 0 =
      MvPolynomial.X (mgtPosVar i t) * mgtNegProd R i (vertsLtExcl n m i) * (1 - mgtNegProd R t ws) := by
    rw [hm1_old dc.2 hdc.2.1, hdc.2.2.1]; rfl
  let A : MvPolynomial (Fin (2 * (n * n))) R := mgtNegProd R i (vertsLtExcl n m i)
  let pAdd1 : MvPolynomial (Fin (2 * (n * n))) R := MvPolynomial.X (mgtPosVar i t) * A
  let pAx : MvPolynomial (Fin (2 * (n * n))) R := twinBoolAx (R := R) (gtVar n i t)
  have hadd1_eq : (1 : R) • out2.getD dc.2 0 + (1 : R) • out2.getD m1.2 0 = pAdd1 := by
    rw [hdc_out2, hm1_val, one_smul, one_smul]
    change pAdd1 * (1 - mgtNegProd R t ws) + pAdd1 * mgtNegProd R t ws = pAdd1
    rw [← mul_add, sub_add_cancel, mul_one]
  have hpax_eq : pcEvalStep ax (out2 ++ [pAdd1])
      (.axiomStep ((mgtCNF G).length + (gtVar n i t).val)) = pAx :=
    pcrAxioms_twin_getD R (mgtCNF G) (gtVar n i t)
  let out3 := out2 ++ [pAdd1, pAx]
  have hmid_out : pcLinesAux ax out2 [PCStep.lincomb 1 dc.2 1 m1.2,
      PCStep.axiomStep ((mgtCNF G).length + (gtVar n i t).val)] = out3 := by
    rw [pcLinesAux_cons_pcr _ _ _ _ (show pcEvalStep ax out2 (PCStep.lincomb 1 dc.2 1 m1.2) = pAdd1 from hadd1_eq),
      pcLinesAux_cons_pcr _ _ _ _ hpax_eq, pcLinesAux]
    simp [out3]
  have hout3_len : out3.length = out2.length + 2 := by simp [out3]
  have hm1_l : m1.1.length = (mgtPosVar i t :: exclVars).length := emitMulList_length _ _ _
  have hout2_len : out2.length = acc.length + dc.1.length + m1.1.length := by rw [hm1_len, hdc.1, hm1_l]
  let len2 := len1 + m1.1.length
  let len3 := len2 + 2
  have hlen2_eq : len2 = out2.length := hout2_len.symm
  have hlen3_eq : len3 = out3.length := by omega
  let m2 := emitMulList (R := R) (len2 + 1) len3 exclVars
  let out4 := pcLinesAux ax out3 m2.1
  have hm2 := emitMulList_spec ax exclVars out3 (out2.length + 1) (by rw [hout3_len]; omega)
  have hm2_len : out4.length = out3.length + exclVars.length := by
    simpa [out4, m2, ← hlen2_eq, ← hlen3_eq] using hm2.1
  have hm2_lt : m2.2 < out4.length := by simpa [out4, m2, ← hlen2_eq, ← hlen3_eq] using hm2.2.1
  have hm2_get : out4.getD m2.2 0 =
      (exclVars.map (MvPolynomial.X (R := R))).prod * out3.getD (out2.length + 1) 0 := by
    simpa [out4, m2, ← hlen2_eq, ← hlen3_eq] using hm2.2.2.1
  have hm2_old : ∀ idx < out3.length, out4.getD idx 0 = out3.getD idx 0 := by
    simpa [out4, m2, ← hlen2_eq, ← hlen3_eq] using hm2.2.2.2.1
  have hm2_mem : ∀ q ∈ out4, q ∈ out3 ∨ polySize q ≤ polySize (out3.getD (out2.length + 1) 0) := by
    simpa [out4, m2, ← hlen2_eq, ← hlen3_eq] using hm2.2.2.2.2
  have hpax_get : out3.getD (out2.length + 1) 0 = pAx := by dsimp only [out3]; rw [getD_append_right_mgt]; rfl
  have hm2_val : out4.getD m2.2 0 = A * pAx := by
    rw [hm2_get, hpax_get]
    have hex : (exclVars.map (MvPolynomial.X (R := R))).prod = A := by
      dsimp only [exclVars, A, mgtNegProd]; rw [List.map_map]; rfl
    rw [hex]
  have hI_lt_out1 : idxI < out1.length := lt_of_lt_of_le hI_lt (by rw [hdc.1]; omega)
  have hI_lt_out2 : idxI < out2.length := lt_of_lt_of_le hI_lt (by omega)
  have hI_out4 : out4.getD idxI 0 = MvPolynomial.X (mgtNegVar i t) * A := by
    rw [hm2_old idxI (by omega)]
    dsimp only [out3]
    rw [getD_append_left_mgt 0 _ hI_lt_out2, hm1_old idxI hI_lt_out1, hdc.2.2.2.1 idxI hI_lt, hI_val]
    have hp := mgtNegProd_perm R i (perm_vertsLtExcl_cons ht hne).symm
    rw [hp]; rfl
  have hadd1_out4 : out4.getD out2.length 0 = pAdd1 := by
    rw [hm2_old out2.length (by simp [out3])]
    dsimp only [out3]; rw [show out2.length = out2.length + 0 from rfl, getD_append_right_mgt]; rfl
  let pSum : MvPolynomial (Fin (2 * (n * n))) R :=
    (MvPolynomial.X (mgtNegVar i t) + MvPolynomial.X (mgtPosVar i t)) * A
  have hsum_eq : (1 : R) • out4.getD idxI 0 + (1 : R) • out4.getD out2.length 0 = pSum := by
    rw [hI_out4, hadd1_out4, one_smul, one_smul, ← add_mul]
  let out5 := out4 ++ [pSum]
  have hm2_out5 : out5.getD m2.2 0 = A * pAx := by dsimp only [out5]; rw [getD_append_left_mgt 0 _ hm2_lt, hm2_val]
  have hsum_out5 : out5.getD out4.length 0 = pSum := by
    dsimp only [out5]; rw [show out4.length = out4.length + 0 from rfl, getD_append_right_mgt]; rfl
  have hres_eq : (1 : R) • out5.getD out4.length 0 + (-1 : R) • out5.getD m2.2 0 = A := by
    rw [hsum_out5, hm2_out5, one_smul, neg_smul, one_smul]; dsimp only [pSum, pAx, twinBoolAx, mgtPosVar, mgtNegVar]
    rw [mul_comm A _, ← neg_mul, ← add_mul]
    have h1 (a b : MvPolynomial (Fin (2 * (n * n))) R) : b + a + -(a + b - 1) = 1 := by ring
    rw [h1, one_mul]
  let outFinal := out5 ++ [A]
  have hm2_l : m2.1.length = exclVars.length := emitMulList_length _ _ _
  have hout4_len : out4.length = len3 + m2.1.length := by omega
  have hout_total : pcLinesAux ax acc
      (emitElimVertexForI (R := R) G m i t idxI idxT acc.length).1 = outFinal := by
    dsimp only [emitElimVertexForI]
    rw [pcLinesAux_append_pcr, pcLinesAux_append_pcr, pcLinesAux_append_pcr, pcLinesAux_append_pcr]
    change pcLinesAux ax (pcLinesAux ax (pcLinesAux ax (pcLinesAux ax out1 m1.1) _) m2.1)
      [PCStep.lincomb 1 idxI 1 len2, PCStep.lincomb 1 (len3 + m2.1.length) (-1) m2.2] = _
    rw [hmid_out, hlen2_eq, hout4_len.symm]
    change pcLinesAux ax out4 [PCStep.lincomb 1 idxI 1 out2.length, PCStep.lincomb 1 out4.length (-1) m2.2] = _
    rw [pcLinesAux_cons_pcr _ _ _ _ (show pcEvalStep ax out4 (PCStep.lincomb 1 idxI 1 out2.length) = pSum from hsum_eq),
      pcLinesAux_cons_pcr _ _ _ _ (show pcEvalStep ax out5 (PCStep.lincomb 1 out4.length (-1) m2.2) = A from hres_eq),
      pcLinesAux]
  change (pcLinesAux ax acc (emitElimVertexForI (R := R) G m i t idxI idxT acc.length).1).length = _ ∧
    len3 + m2.1.length + 1 < _ ∧
    (pcLinesAux ax acc (emitElimVertexForI (R := R) G m i t idxI idxT acc.length).1).getD
      (len3 + m2.1.length + 1) 0 = _ ∧
    (∀ idx < acc.length,
      (pcLinesAux ax acc (emitElimVertexForI (R := R) G m i t idxI idxT acc.length).1).getD idx 0 = acc.getD idx 0) ∧
    (∀ q ∈ pcLinesAux ax acc (emitElimVertexForI (R := R) G m i t idxI idxT acc.length).1, q ∈ acc ∨ polySize q ≤ 3)
  rw [hout_total]
  have houtFinal_len : outFinal.length = acc.length +
      (dc.1 ++ m1.1 ++ [PCStep.lincomb 1 dc.2 1 m1.2,
        PCStep.axiomStep ((mgtCNF G).length + (gtVar n i t).val)] ++
        m2.1 ++ [PCStep.lincomb 1 idxI 1 len2, PCStep.lincomb 1 (len3 + m2.1.length) (-1) m2.2]).length := by
    simp only [outFinal, out5, List.length_append, List.length_cons, List.length_nil]; omega
  have hfin_idx : len3 + m2.1.length + 1 = out5.length := by
    dsimp only [out5]; rw [List.length_append, List.length_singleton]; omega
  refine ⟨houtFinal_len, by rw [hfin_idx]; simp [outFinal], ?_, ?_, ?_⟩
  · rw [hfin_idx]; dsimp only [outFinal]; rw [show out5.length = out5.length + 0 from rfl, getD_append_right_mgt]; rfl
  · intro idx hidx
    have hidx_out1 : idx < out1.length := by omega
    have hidx_out2 : idx < out2.length := by omega
    have hidx_out3 : idx < out3.length := by omega
    have hidx_out4 : idx < out4.length := by omega
    have hidx_out5 : idx < out5.length := by dsimp only [out5]; rw [List.length_append, List.length_singleton]; omega
    dsimp only [outFinal, out5]
    rw [getD_append_left_mgt 0 _ hidx_out5, getD_append_left_mgt 0 _ hidx_out4, hm2_old idx hidx_out3]
    dsimp only [out3]; rw [getD_append_left_mgt 0 _ hidx_out2, hm1_old idx hidx_out1, hdc.2.2.2.1 idx hidx]
  · intro q hq
    rcases List.mem_append.mp hq with hq5 | hqA
    · rcases List.mem_append.mp hq5 with hq4 | hqSum
      · have hpAdd1_sz : polySize pAdd1 ≤ 3 :=
          (polySize_X_mul_le_mgt (mgtPosVar i t) A).trans
            ((polySize_mgtNegProd_le_one i (vertsLtExcl n m i)).trans (by omega))
        have hpAx_sz : polySize pAx ≤ 3 := polySize_twinBoolAx_le_three (gtVar n i t)
        have hpT_sz : polySize (out1.getD idxT 0) ≤ 3 := by
          rw [hT_out1]; exact (polySize_mgtNegProd_le_one t ws).trans (by omega)
        rcases hm2_mem q hq4 with hq3 | hsz2
        · rcases List.mem_append.mp hq3 with hq2 | hq_mid
          · rcases hm1_mem q hq2 with hq1 | hsz1
            · exact hdc.2.2.2.2 q hq1
            · exact Or.inr (hsz1.trans hpT_sz)
          · right
            rcases List.mem_cons.mp hq_mid with rfl | hq_ax
            · exact hpAdd1_sz
            · rw [List.mem_singleton.mp hq_ax]; exact hpAx_sz
        · rw [hpax_get] at hsz2; exact Or.inr (hsz2.trans hpAx_sz)
      · right; rw [List.mem_singleton.mp hqSum]
        dsimp only [pSum]; rw [add_mul]
        have ha1 : polySize (MvPolynomial.X (mgtNegVar i t) * A) ≤ 1 :=
          (polySize_X_mul_le_mgt (mgtNegVar i t) A).trans (polySize_mgtNegProd_le_one i (vertsLtExcl n m i))
        have ha2 : polySize (MvPolynomial.X (mgtPosVar i t) * A) ≤ 1 :=
          (polySize_X_mul_le_mgt (mgtPosVar i t) A).trans (polySize_mgtNegProd_le_one i (vertsLtExcl n m i))
        exact (polySize_add_le _ _).trans (by omega)
    · right; rw [List.mem_singleton.mp hqA]
      exact (polySize_mgtNegProd_le_one i (vertsLtExcl n m i)).trans (by omega)

private def emitElimStageLoop {R : Type} [CommRing R] {n : Nat}
    (G : SimpleGraphSpec n) (m : Nat) (t : Fin n) (idxT : Nat) :
    List (Fin n) → Nat → (Fin n → Nat) → List (PCStep R (2 * (n * n))) × (Fin n → Nat)
  | [], _, idxMap => ([], idxMap)
  | u :: us, curLen, idxMap =>
      let r := emitElimVertexForI (R := R) G m u t (idxMap u) idxT curLen
      let idxMap' := fun z => if z = u then r.2 else idxMap z
      let rest := emitElimStageLoop G m t idxT us (curLen + r.1.length) idxMap'
      (r.1 ++ rest.1, rest.2)

private theorem emitElimStageLoop_length_le {R : Type} [CommRing R] {n : Nat}
    (G : SimpleGraphSpec n) (m : Nat) (hm : 1 ≤ m) (t : Fin n) (idxT : Nat) :
    ∀ (us : List (Fin n)) (curLen : Nat) (idxMap : Fin n → Nat),
      (emitElimStageLoop (R := R) G m t idxT us curLen idxMap).1.length ≤
        us.length * (6 * (Nat.log2 (m - 1) + 2) * m + 2 * m + 2)
  | [], _, _ => by simp [emitElimStageLoop]
  | u :: us, curLen, idxMap => by
      let r := emitElimVertexForI (R := R) G m u t (idxMap u) idxT curLen
      have h1 := emitElimVertexForI_length_le (R := R) G m hm u t (idxMap u) idxT curLen
      have ih := emitElimStageLoop_length_le (R := R) G m hm t idxT us
        (curLen + r.1.length) (fun z => if z = u then r.2 else idxMap z)
      dsimp only [emitElimStageLoop]; dsimp only [r] at ih h1
      rw [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

private theorem emitElimStageLoop_spec {R : Type} [CommRing R] {n : Nat}
    (G : SimpleGraphSpec n) (m : Nat) (hm : 1 ≤ m) (t : Fin n) (ht : t.val = m) (idxT : Nat) :
    ∀ (us : List (Fin n)) (acc : List (MvPolynomial (Fin (2 * (n * n))) R))
      (idxMap : Fin n → Nat),
      us.Nodup → (∀ u ∈ us, u.val < m) →
      idxT < acc.length → acc.getD idxT 0 = mgtNegProd R t (vertsLt n m) →
      (∀ u ∈ us, idxMap u < acc.length ∧ acc.getD (idxMap u) 0 = mgtNegProd R u (vertsLtExcl n (m + 1) u)) →
      let res := emitElimStageLoop (R := R) G m t idxT us acc.length idxMap
      let out := pcLinesAux (pcrAxioms R (mgtCNF G)) acc res.1
      out.length = acc.length + res.1.length ∧
      (∀ u ∈ us, res.2 u < out.length ∧ out.getD (res.2 u) 0 = mgtNegProd R u (vertsLtExcl n m u)) ∧
      (∀ u, u ∉ us → res.2 u = idxMap u ∧ (idxMap u < acc.length → out.getD (idxMap u) 0 = acc.getD (idxMap u) 0)) ∧
      (∀ q ∈ out, q ∈ acc ∨ polySize q ≤ 3)
  | [], acc, idxMap, _, _, _, _, _ => by
      refine ⟨by simp [emitElimStageLoop, pcLinesAux], fun _ h => absurd h List.not_mem_nil,
        fun _ _ => ⟨rfl, fun _ => rfl⟩, fun q hq => Or.inl hq⟩
  | u :: us, acc, idxMap, hnd, hlt, hT_lt, hT_val, hmap => by
      obtain ⟨hu_nin, hus_nd⟩ := List.nodup_cons.mp hnd
      have hu_lt := hlt u List.mem_cons_self
      obtain ⟨hu_idx_lt, hu_idx_val⟩ := hmap u List.mem_cons_self
      let ax := pcrAxioms R (mgtCNF G)
      let r := emitElimVertexForI (R := R) G m u t (idxMap u) idxT acc.length
      let acc1 := pcLinesAux ax acc r.1
      have hr := emitElimVertexForI_spec G m hm u t hu_lt ht acc (idxMap u) idxT hu_idx_lt hT_lt hu_idx_val hT_val
      let idxMap' : Fin n → Nat := fun z => if z = u then r.2 else idxMap z
      have ih := emitElimStageLoop_spec G m hm t ht idxT us acc1 idxMap' hus_nd
        (fun z hz => hlt z (List.mem_cons_of_mem u hz))
        (lt_of_lt_of_le hT_lt (show acc.length ≤ acc1.length by rw [hr.1]; omega))
        (by rw [hr.2.2.2.1 idxT hT_lt, hT_val])
        (fun z hz => by
          have hzu : z ≠ u := fun h => hu_nin (h ▸ hz)
          obtain ⟨hz_lt, hz_val⟩ := hmap z (List.mem_cons_of_mem u hz)
          simp only [idxMap', hzu, ↓reduceIte]
          exact ⟨lt_of_lt_of_le hz_lt (show acc.length ≤ acc1.length by rw [hr.1]; omega),
            by rw [hr.2.2.2.1 _ hz_lt, hz_val]⟩)
      have htail_eq : emitElimStageLoop (R := R) G m t idxT us (acc.length + r.1.length) idxMap' =
          emitElimStageLoop (R := R) G m t idxT us acc1.length idxMap' :=
        congrArg (fun l => emitElimStageLoop (R := R) G m t idxT us l idxMap') hr.1.symm
      dsimp only [emitElimStageLoop]; rw [show pcrAxioms R (mgtCNF G) = ax from rfl, htail_eq, pcLinesAux_append_pcr]
      change (pcLinesAux ax acc1 (emitElimStageLoop (R := R) G m t idxT us acc1.length idxMap').1).length =
          acc.length + (r.1 ++ (emitElimStageLoop (R := R) G m t idxT us acc1.length idxMap').1).length ∧
        (∀ v ∈ u :: us,
          (emitElimStageLoop (R := R) G m t idxT us acc1.length idxMap').2 v <
            (pcLinesAux ax acc1 (emitElimStageLoop (R := R) G m t idxT us acc1.length idxMap').1).length ∧
          (pcLinesAux ax acc1 (emitElimStageLoop (R := R) G m t idxT us acc1.length idxMap').1).getD
              ((emitElimStageLoop (R := R) G m t idxT us acc1.length idxMap').2 v) 0 =
            mgtNegProd R v (vertsLtExcl n m v)) ∧
        (∀ v, v ∉ u :: us →
          (emitElimStageLoop (R := R) G m t idxT us acc1.length idxMap').2 v = idxMap v ∧
          (idxMap v < acc.length →
            (pcLinesAux ax acc1 (emitElimStageLoop (R := R) G m t idxT us acc1.length idxMap').1).getD
              (idxMap v) 0 = acc.getD (idxMap v) 0)) ∧
        (∀ q ∈ pcLinesAux ax acc1 (emitElimStageLoop (R := R) G m t idxT us acc1.length idxMap').1,
          q ∈ acc ∨ polySize q ≤ 3)
      refine ⟨by rw [ih.1, hr.1, List.length_append, Nat.add_assoc], ?_, ?_, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv_tail
        · have hv_out := ih.2.2.1 v hu_nin
          rw [hv_out.1]
          have hidx_v : idxMap' v = r.2 := by simp [idxMap']
          refine ⟨?_, ?_⟩
          · rw [hidx_v]
            exact lt_of_lt_of_le hr.2.1
              (show acc1.length ≤ (pcLinesAux ax acc1
                  (emitElimStageLoop (R := R) G m t idxT us acc1.length idxMap').1).length by
                rw [ih.1]; omega)
          · rw [hv_out.2 (hidx_v.symm ▸ hr.2.1), hidx_v, hr.2.2.1]
        · exact ih.2.1 v hv_tail
      · intro v hv_nin
        have hv_ne : v ≠ u := fun h => hv_nin (h ▸ List.mem_cons_self)
        have hv_us : v ∉ us := fun h => hv_nin (List.mem_cons_of_mem u h)
        have hv1 := ih.2.2.1 v hv_us
        have hidx_v : idxMap' v = idxMap v := by simp [idxMap', hv_ne]
        refine ⟨hv1.1.trans hidx_v, fun hlt_v => ?_⟩
        rw [← hidx_v] at hlt_v ⊢
        rw [hv1.2 (lt_of_lt_of_le hlt_v (show acc.length ≤ acc1.length by rw [hr.1]; omega)), hr.2.2.2.1 _ hlt_v]
      · intro q hq
        rcases ih.2.2.2 q hq with hq1 | hsz
        · exact hr.2.2.2.2 q hq1
        · exact Or.inr hsz

private def emitAllElimStages {R : Type} [CommRing R] {n : Nat}
    (G : SimpleGraphSpec n) :
    (m : Nat) → m ≤ n → Nat → (Fin n → Nat) → List (PCStep R (2 * (n * n))) × (Fin n → Nat)
  | 0, _, _, idxMap => ([], idxMap)
  | 1, _, _, idxMap => ([], idxMap)
  | k + 2, hm, curLen, idxMap =>
      let t : Fin n := ⟨k + 1, hm⟩
      let s := emitElimStageLoop (R := R) G (k + 1) t (idxMap t) (vertsLt n (k + 1)) curLen idxMap
      let rest := emitAllElimStages G (k + 1) (Nat.le_of_lt hm) (curLen + s.1.length) s.2
      (s.1 ++ rest.1, rest.2)

private theorem emitAllElimStages_length_le {R : Type} [CommRing R] {n : Nat}
    (G : SimpleGraphSpec n) :
    ∀ (m : Nat) (hm : m ≤ n) (curLen : Nat) (idxMap : Fin n → Nat),
      (emitAllElimStages (R := R) G m hm curLen idxMap).1.length ≤ 9 * (Nat.log2 n + 2) * (m - 1) ^ 3
  | 0, _, _, _ => by simp [emitAllElimStages]
  | 1, _, _, _ => by simp [emitAllElimStages]
  | k + 2, hm, curLen, idxMap => by
      dsimp only [emitAllElimStages]; rw [List.length_append]
      let K := Nat.log2 n + 2
      have hK2 : 2 ≤ K := by dsimp [K]; omega
      have hstage := emitElimStageLoop_length_le (R := R) G (k + 1) (by omega)
        ⟨k + 1, hm⟩ (idxMap ⟨k + 1, hm⟩) (vertsLt n (k + 1)) curLen idxMap
      have hlen_le : (vertsLt n (k + 1)).length ≤ k + 1 := vertsLt_length_le n (k + 1)
      have hlog_le : Nat.log2 (k + 1 - 1) ≤ Nat.log2 n := mgt_log2_mono (by omega)
      have h6K : 6 * (Nat.log2 (k + 1 - 1) + 2) * (k + 1) + 2 * (k + 1) + 2 ≤ 9 * K * (k + 1) := by
        have h2 : 2 ≤ 2 * (k + 1) := by omega
        have h4 : 4 * (k + 1) ≤ 3 * K * (k + 1) := by
          have : 4 ≤ 3 * K := by omega
          exact Nat.mul_le_mul_right _ this
        have h6 : 6 * (Nat.log2 (k + 1 - 1) + 2) ≤ 6 * K := Nat.mul_le_mul_left 6 (Nat.add_le_add_right hlog_le 2)
        have h6' := Nat.mul_le_mul_right (k + 1) h6
        calc 6 * (Nat.log2 (k + 1 - 1) + 2) * (k + 1) + 2 * (k + 1) + 2
            ≤ 6 * K * (k + 1) + 4 * (k + 1) := by omega
          _ ≤ 6 * K * (k + 1) + 3 * K * (k + 1) := Nat.add_le_add_left h4 _
          _ = 9 * K * (k + 1) := by ring
      have hst_bd : (emitElimStageLoop (R := R) G (k + 1) ⟨k + 1, hm⟩ (idxMap ⟨k + 1, hm⟩)
          (vertsLt n (k + 1)) curLen idxMap).1.length ≤ 9 * K * (k + 1) ^ 2 := by
        calc _ ≤ (vertsLt n (k + 1)).length *
              (6 * (Nat.log2 (k + 1 - 1) + 2) * (k + 1) + 2 * (k + 1) + 2) := hstage
          _ ≤ (k + 1) * (9 * K * (k + 1)) := Nat.mul_le_mul hlen_le h6K
          _ = 9 * K * (k + 1) ^ 2 := by ring
      have ih := emitAllElimStages_length_le (R := R) G (k + 1) (Nat.le_of_lt hm)
        (curLen + (emitElimStageLoop (R := R) G (k + 1) ⟨k + 1, hm⟩ (idxMap ⟨k + 1, hm⟩)
          (vertsLt n (k + 1)) curLen idxMap).1.length)
        (emitElimStageLoop (R := R) G (k + 1) ⟨k + 1, hm⟩ (idxMap ⟨k + 1, hm⟩) (vertsLt n (k + 1)) curLen idxMap).2
      have hcube : k ^ 3 + (k + 1) ^ 2 ≤ (k + 1) ^ 3 := by nlinarith
      calc _ ≤ 9 * K * (k + 1) ^ 2 + 9 * K * (k + 1 - 1) ^ 3 := Nat.add_le_add hst_bd ih
        _ = 9 * K * (k ^ 3 + (k + 1) ^ 2) := by simp; ring
        _ ≤ 9 * K * (k + 1) ^ 3 := Nat.mul_le_mul_left _ hcube
        _ = 9 * (Nat.log2 n + 2) * (k + 2 - 1) ^ 3 := by simp [K]

private theorem emitAllElimStages_spec {R : Type} [CommRing R] {n : Nat}
    (G : SimpleGraphSpec n) :
    ∀ (m : Nat) (hm : m ≤ n), 1 ≤ m →
      ∀ (acc : List (MvPolynomial (Fin (2 * (n * n))) R)) (idxMap : Fin n → Nat),
      (∀ u ∈ vertsLt n m, idxMap u < acc.length ∧ acc.getD (idxMap u) 0 = mgtNegProd R u (vertsLtExcl n m u)) →
      let res := emitAllElimStages (R := R) G m hm acc.length idxMap
      let out := pcLinesAux (pcrAxioms R (mgtCNF G)) acc res.1
      out.length = acc.length + res.1.length ∧
      (∀ u ∈ vertsLt n 1, res.2 u < out.length ∧ out.getD (res.2 u) 0 = mgtNegProd R u (vertsLtExcl n 1 u)) ∧
      (∀ q ∈ out, q ∈ acc ∨ polySize q ≤ 3)
  | 0, _, hpos, _, _, _ => by cases hpos
  | 1, _, _, acc, idxMap, hmap =>
      ⟨by simp [emitAllElimStages, pcLinesAux], hmap, fun q hq => Or.inl hq⟩
  | k + 2, hm, _, acc, idxMap, hmap => by
      let t : Fin n := ⟨k + 1, hm⟩
      have ht_mem : t ∈ vertsLt n (k + 2) := List.mem_filter.mpr ⟨List.mem_finRange t, decide_eq_true (by simp [t])⟩
      obtain ⟨ht_lt, ht_val⟩ := hmap t ht_mem
      rw [vertsLtExcl_top_eq t rfl] at ht_val
      have hnd_lt : (vertsLt n (k + 1)).Nodup := (List.nodup_finRange n).filter _
      have hlt_lt : ∀ u ∈ vertsLt n (k + 1), u.val < k + 1 := fun u hu =>
        decide_eq_true_eq.mp (List.mem_filter.mp hu).2
      have hsub_map : ∀ u ∈ vertsLt n (k + 1), idxMap u < acc.length ∧
          acc.getD (idxMap u) 0 = mgtNegProd R u (vertsLtExcl n (k + 2) u) := fun u hu =>
        hmap u (List.mem_filter.mpr ⟨List.mem_finRange u, decide_eq_true (by have := hlt_lt u hu; omega)⟩)
      let ax := pcrAxioms R (mgtCNF G)
      let s := emitElimStageLoop (R := R) G (k + 1) t (idxMap t) (vertsLt n (k + 1)) acc.length idxMap
      let acc1 := pcLinesAux ax acc s.1
      have hs := emitElimStageLoop_spec G (k + 1) (by omega) t rfl (idxMap t)
        (vertsLt n (k + 1)) acc idxMap hnd_lt hlt_lt ht_lt ht_val hsub_map
      have ih := emitAllElimStages_spec G (k + 1) (Nat.le_of_lt hm) (by omega) acc1 s.2 hs.2.1
      dsimp only [emitAllElimStages]
      change (pcLinesAux ax acc (s.1 ++ _)).length = _ ∧ _; rw [pcLinesAux_append_pcr]
      change (pcLinesAux ax acc1
        (emitAllElimStages (R := R) G (k + 1) (Nat.le_of_lt hm) (acc.length + s.1.length) s.2).1).length = _ ∧ _
      rw [show acc.length + s.1.length = acc1.length from hs.1.symm]
      have hlen_tot : (pcLinesAux ax acc1
          (emitAllElimStages (R := R) G (k + 1) (Nat.le_of_lt hm) acc1.length s.2).1).length =
          acc.length + (s.1 ++ (emitAllElimStages (R := R) G (k + 1)
            (Nat.le_of_lt hm) acc1.length s.2).1).length := by
        rw [List.length_append, ih.1, hs.1, Nat.add_assoc]
      refine ⟨hlen_tot, ih.2.1, fun q hq => ?_⟩
      rcases ih.2.2 q hq with hq1 | hsz
      · exact hs.2.2.2 q hq1
      · exact Or.inr hsz

/-- **Stålmarck `O(n^3 log n)` All-Ring `PCR` Refutation (`mgtCNF_pcr_poly_refutation`):**
for every `n ≥ 1`, every `[CommRing R] [Nontrivial R]`, and every `SimpleGraphSpec n`, `mgtCNF G`
admits a `PCRProof R (mgtCNF G)` of monomial size `≤ 48 * (n + 1) ^ 3 * (Nat.log2 n + 2)`. -/
theorem mgtCNF_pcr_poly_refutation (R : Type) [CommRing R] [Nontrivial R]
    {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n) :
    ∃ π : PCRProof R (mgtCNF G), π.size ≤ 48 * (n + 1) ^ 3 * (Nat.log2 n + 2) := by
  let ax := pcrAxioms R (mgtCNF G)
  let init := emitStageInitLoop (R := R) G (List.finRange n) 0 (fun _ => 0)
  let acc1 := pcLinesAux ax [] init.1
  have hinit := emitStageInitLoop_spec (R := R) G (List.finRange n) [] (fun _ => 0) (List.nodup_finRange n)
  have hacc1_map : ∀ u ∈ vertsLt n n, init.2 u < acc1.length ∧
      acc1.getD (init.2 u) 0 = mgtNegProd R u (vertsLtExcl n n u) := fun u _ =>
    hinit.2.1 u (List.mem_finRange u)
  let stages := emitAllElimStages (R := R) G n (Nat.le_refl n) acc1.length init.2
  let acc2 := pcLinesAux ax acc1 stages.1
  have hst := emitAllElimStages_spec G n (Nat.le_refl n) hn acc1 init.2 hacc1_map
  let i₀ : Fin n := ⟨0, hn⟩
  have hi₀_mem : i₀ ∈ vertsLt n 1 := List.mem_filter.mpr ⟨List.mem_finRange i₀, decide_eq_true (by simp [i₀])⟩
  obtain ⟨hi₀_lt, hi₀_val⟩ := hst.2.1 i₀ hi₀_mem
  have hexcl1 : vertsLtExcl n 1 i₀ = [] := List.eq_nil_iff_forall_not_mem.mpr fun r hr => by
    simp only [vertsLtExcl, vertsLt, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hr
    exact hr.2 (Fin.ext (Nat.lt_one_iff.mp hr.1))
  rw [hexcl1] at hi₀_val
  have h1_val : acc2.getD (stages.2 i₀) 0 = 1 := by rw [hi₀_val]; simp [mgtNegProd]
  let totalSteps : List (PCStep R (2 * (n * n))) := init.1 ++ stages.1 ++ [.lincomb 1 (stages.2 i₀) 0 0]
  have htot_lines : pcLines ax totalSteps = acc2 ++ [1] := by
    dsimp only [pcLines, totalSteps]; rw [pcLinesAux_append_pcr, pcLinesAux_append_pcr]
    change pcLinesAux ax acc2 [.lincomb 1 (stages.2 i₀) 0 0] = acc2 ++ [1]
    simp only [pcLinesAux, pcEvalStep, one_smul, zero_smul, add_zero, h1_val]
  let π : PCRProof R (mgtCNF G) :=
    ⟨totalSteps, by rw [htot_lines, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl⟩
  have hsz_all : ∀ q ∈ pcLines ax totalSteps, polySize q ≤ 3 := by
    intro q hq; rw [htot_lines] at hq
    rcases List.mem_append.mp hq with hq2 | hq1
    · rcases hst.2.2 q hq2 with hq1' | hsz
      · rcases hinit.2.2.2 q hq1' with hnil | hsz'
        · cases hnil
        · exact hsz'
      · exact hsz
    · rw [List.mem_singleton.mp hq1]; exact polySize_one_le_one.trans (by decide)
  have hsum_le : ((pcLines ax totalSteps).map polySize).sum ≤ 3 * (pcLines ax totalSteps).length := by
    have haux : ∀ ls : List (MvPolynomial (Fin (2 * (n * n))) R),
        (∀ q ∈ ls, polySize q ≤ 3) → (ls.map polySize).sum ≤ 3 * ls.length := by
      intro ls; induction ls with
      | nil => intro _; simp
      | cons x xs ih =>
          intro hls; rw [List.map_cons, List.sum_cons, List.length_cons]
          have hx := hls x List.mem_cons_self; have ihl := ih fun q hq => hls q (List.mem_cons_of_mem x hq); omega
    exact haux _ hsz_all
  have hlen_init : init.1.length ≤ n * (n + 1) := by
    simpa [List.length_finRange] using emitStageInitLoop_length_le (R := R) G (List.finRange n) 0 (fun _ => 0)
  have hlen_st : stages.1.length ≤ 9 * (Nat.log2 n + 2) * (n - 1) ^ 3 :=
    emitAllElimStages_length_le G n (Nat.le_refl n) acc1.length init.2
  set M : Nat := (n + 1) ^ 3 * (Nat.log2 n + 2)
  have hM_pos : 1 ≤ M := Nat.mul_pos (pow_pos (by omega) 3) (by omega)
  have htot_len : (pcLines ax totalSteps).length ≤ 12 * M := by
    dsimp only [pcLines, totalSteps]
    rw [pcLinesAux_len_pcr, List.length_nil, Nat.zero_add, List.length_append, List.length_append,
      List.length_singleton]
    have hlog2 : 2 ≤ Nat.log2 n + 2 := by omega
    have h1 : n * (n + 1) + 1 ≤ 3 * (n + 1) ^ 3 := by nlinarith
    have h2 : 3 * (n + 1) ^ 3 ≤ 3 * (n + 1) ^ 3 * (Nat.log2 n + 2) := by nlinarith
    have h3 : (n - 1) ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h4 : 9 * (Nat.log2 n + 2) * (n - 1) ^ 3 ≤ 9 * (n + 1) ^ 3 * (Nat.log2 n + 2) := by nlinarith
    have h2' : n * (n + 1) + 1 ≤ 3 * M := h1.trans (h2.trans_eq (by dsimp [M]; ring))
    have h4' : 9 * (Nat.log2 n + 2) * (n - 1) ^ 3 ≤ 9 * M := h4.trans_eq (by dsimp [M]; ring)
    omega
  refine ⟨π, ?_⟩
  change ((pcLines ax totalSteps).map polySize).sum + 1 ≤ 48 * (n + 1) ^ 3 * (Nat.log2 n + 2)
  have hrhs_M : 48 * (n + 1) ^ 3 * (Nat.log2 n + 2) = 48 * M := by dsimp [M]; ring
  rw [hrhs_M]; omega

end PNP.GraphOrderingPrincipleCore

