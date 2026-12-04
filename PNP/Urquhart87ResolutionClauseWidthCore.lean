/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import PNP.Urquhart87ExpanderTseitinCore

/-!
# Urquhart (1987) General DAG Resolution, Balanced Clauses, & Exponential Size Lower Bound

This module develops the proof-complexity core for Alasdair Urquhart, *Hard examples for
resolution*, Journal of the ACM 34(1):209–219 (1987), `doi:10.1145/7531.8928`:

1. **General DAG Resolution (`ResStep`, `ResProof`):**
   - Pure binary DAG Resolution allowing arbitrary clause reuse (axioms and binary resolution on a
     pivot variable `e`), proof size `ResProof.size`, clause width `ResProof.width`, and soundness
     (`resProof_sound`).
2. **Urquhart's Minimal-Forcing Measure `μ(C)` & Balanced-Clause Witness Lemma:**
   - Defines `ForcesClause G σ U C` (every edge assignment satisfying the vertex parities on `U`
     satisfies `C`) and `urquhartMu G σ C` (minimum `|U|` forcing `C`).
   - Proves `urquhartMu_axiom_le_one` (`μ(A) ≤ 1`), subadditivity `urquhartMu_resolve_le`
     (`μ(Res(C₁, C₂)) ≤ μ(C₁) + μ(C₂)`), and `urquhartMu_empty` (`μ(⊥) = |V|` via critical truth
     assignments).
   - Proves **`urquhart87_balanced_clause_exists`**: every DAG Resolution refutation of
     `tseitinCNF G σ` on a connected odd-charge graph (`3 ≤ |V|`) contains a balanced clause `C*`
     whose minimal forcing subset `U*` is strictly balanced (`|V|/3 < μ(C*) ≤ 2(|V|/3)`).
3. **Edge-Boundary Width Lower Bound & Critical-Component Structure:**
   - Single-edge flip lemma (`edgeBoundary_subset_vars_of_minimal`): for every minimal forcing
     subset `U` of `C`, `∂(U) ⊆ C.vars`.
   - Proves **`urquhart87_balanced_clause_width_lb`** (`urquhartExpansion G ≤ C*.width`),
     **`urquhart87_res_width_ge_expansion`** (`urquhartExpansion G ≤ π.width`), and the exact
     real linear bound `α · |V| / 3 ≤ π.width` on `α`-edge-expanders.
   - Proves Urquhart's **Unique Critical Component Theorem** (`critical_clause_unique_component`):
     for every clause `C` falsified by a critical assignment for `v`, the connected component
     `K*(C)` of `G \ C.vars` containing `v` is the unique minimum forcing subset of `C`, so
     `μ(C) = |K*(C)|` and `∂(K*(C)) ⊆ C.vars`, together with the cycle-space bijection for
     critical assignments (`card_critical_assignments_eq_cycleSpace`).
4. **Restriction-Bottleneck Counting & Exponential DAG Resolution Size Lower Bound:**
   - Self-contained pure-Resolution restriction (`restrictResProof`), lifting (`liftResProof`),
     and stitching (`stitchResProof`) without weakening rules.
   - Pure-`ℕ` Bernoulli / restriction-bottleneck induction (`dag_res_width_size_bottleneck`)
     converting any refutation-width lower bound `W` on `m` variables (initial width `≤ w₀`) into
     `2 ^ (((W - w₀ - 1) / 2) ^ 2 / (2 * m)) ≤ π.size`.
   - Yields **`urquhart87_exp_res_size_lb`**: every general DAG Resolution refutation of
     `tseitinCNF G σ` has size `≥ 2 ^ (((urquhartExpansion G - d - 1) / 2) ^ 2 / (2 * G.numE))`.
-/

set_option autoImplicit false

namespace PNP.Urquhart87ResolutionClauseWidthCore

open PNP.Urquhart87ExpanderTseitinCore

/-! ## Section 1: General DAG Resolution (`ResStep`, `ResProof`) & Soundness -/

/-- A single step in a general DAG Resolution derivation over `m` variables: either an input axiom
clause or binary resolution of two earlier steps `i`, `j` on pivot variable `e`. -/
inductive ResStep (m : ℕ) where
  -- Introduce an axiom clause from the input CNF.
  | axiom_ (C : Clause m) : ResStep m
  -- Resolve earlier clause `i` (containing `⟨e, 1⟩`) with earlier clause `j`
  -- (containing `⟨e, 0⟩`) on pivot variable `e`.
  | resolve (i j : ℕ) (e : Fin m) (C : Clause m) : ResStep m
deriving DecidableEq

/-- Extract the clause derived by a `ResStep`. -/
def ResStep.clause {m : ℕ} : ResStep m → Clause m
  | .axiom_ C => C
  | .resolve _ _ _ C => C

/-- Validity of step `k` within a DAG Resolution step list `steps` for formula `F`. -/
def ResStepValid {m : ℕ} (F : CNF m) (steps : List (ResStep m))
    (k : ℕ) (hk : k < steps.length) : Prop :=
  match steps[k] with
  | .axiom_ C => C ∈ F
  | .resolve i j e C =>
      ∃ (hi : i < k) (hj : j < k),
        let C₁ := (steps[i]'(Nat.lt_trans hi hk)).clause
        let C₂ := (steps[j]'(Nat.lt_trans hj hk)).clause
        (⟨e, 1⟩ : Lit m) ∈ C₁ ∧ (⟨e, 0⟩ : Lit m) ∈ C₂ ∧
          C = (C₁.erase ⟨e, 1⟩) ∪ (C₂.erase ⟨e, 0⟩)

/-- A valid DAG Resolution derivation from `F` (not necessarily ending in `∅`). -/
structure ResDeriv {m : ℕ} (F : CNF m) where
  -- Ordered sequence of derivation steps.
  steps : List (ResStep m)
  -- The derivation contains at least one step.
  nonempty : steps ≠ []
  -- Every step is a valid axiom or binary resolution of earlier steps.
  valid : ∀ k (hk : k < steps.length), ResStepValid F steps k hk

/-- Final clause derived by a `ResDeriv`. -/
def ResDeriv.conclusion {m : ℕ} {F : CNF m} (d : ResDeriv F) : Clause m :=
  (d.steps.getLast d.nonempty).clause

/-- A general **DAG Resolution refutation** of `F`: a valid DAG derivation ending in `∅`. -/
structure ResProof {m : ℕ} (F : CNF m) extends ResDeriv F where
  -- The final derived clause is the empty clause `∅`.
  refutes : (steps.getLast nonempty).clause = ∅

/-- Proof size (number of steps) of a DAG Resolution derivation. -/
def ResDeriv.size {m : ℕ} {F : CNF m} (d : ResDeriv F) : ℕ :=
  d.steps.length

/-- Proof size (number of steps) of a DAG Resolution refutation. -/
def ResProof.size {m : ℕ} {F : CNF m} (π : ResProof F) : ℕ :=
  π.steps.length

/-- Maximum clause width across a list of Resolution steps. -/
def stepsWidth {m : ℕ} : List (ResStep m) → ℕ
  | [] => 0
  | s :: rest => max s.clause.width (stepsWidth rest)

/-- Maximum clause width of a `ResDeriv`. -/
def ResDeriv.width {m : ℕ} {F : CNF m} (d : ResDeriv F) : ℕ :=
  stepsWidth d.steps

/-- Maximum clause width of a `ResProof`. -/
def ResProof.width {m : ℕ} {F : CNF m} (π : ResProof F) : ℕ :=
  stepsWidth π.steps

/-- Every clause appearing in `steps` has width at most `stepsWidth steps`. -/
theorem clause_width_le_stepsWidth {m : ℕ} {steps : List (ResStep m)} {s : ResStep m}
    (hs : s ∈ steps) : s.clause.width ≤ stepsWidth steps := by
  induction steps with
  | nil => cases hs
  | cons a rest ih =>
      simp only [stepsWidth]
      rcases List.mem_cons.mp hs with rfl | hrest
      · exact Nat.le_max_left _ _
      · exact (ih hrest).trans (Nat.le_max_right _ _)

/-- If every step in `steps` has width at most `w`, then `stepsWidth steps ≤ w`. -/
theorem stepsWidth_le_of_all {m : ℕ} {steps : List (ResStep m)} {w : ℕ}
    (h : ∀ s ∈ steps, s.clause.width ≤ w) : stepsWidth steps ≤ w := by
  induction steps with
  | nil => exact Nat.zero_le w
  | cons a rest ih =>
      simp only [stepsWidth]
      exact Nat.max_le.mpr
        ⟨h a List.mem_cons_self, ih fun s hs => h s (List.mem_cons_of_mem a hs)⟩

/-- Width of a step at index `k` is at most `π.width`. -/
theorem ResProof.step_width_le {m : ℕ} {F : CNF m} (π : ResProof F)
    {k : ℕ} (hk : k < π.steps.length) :
    (π.steps[k]).clause.width ≤ π.width :=
  clause_width_le_stepsWidth (List.getElem_mem hk)

/-- Every `ResProof` has size at least `1`. -/
theorem ResProof.one_le_size {m : ℕ} {F : CNF m} (π : ResProof F) : 1 ≤ π.size := by
  cases h : π.steps with
  | nil => exact absurd h π.nonempty
  | cons _ _ => simp [ResProof.size, h]

/-- Soundness of a single binary resolution rule. -/
theorem resolve_sound {m : ℕ} {α : EdgeAssign m} {C₁ C₂ : Clause m} {e : Fin m}
    (h₁ : C₁.eval α) (h₂ : C₂.eval α) :
    Clause.eval α ((C₁.erase ⟨e, 1⟩) ∪ (C₂.erase ⟨e, 0⟩)) := by
  rcases zmod2_eq_zero_or_one (α e) with h0 | h1
  · obtain ⟨l, hl, hev⟩ := h₁
    refine ⟨l, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, hl⟩), hev⟩
    intro hEq
    subst hEq
    have : (0 : ZMod 2) = 1 := h0.symm.trans hev
    exact absurd this (by decide)
  · obtain ⟨l, hl, hev⟩ := h₂
    refine ⟨l, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, hl⟩), hev⟩
    intro hEq
    subst hEq
    have : (1 : ZMod 2) = 0 := h1.symm.trans hev
    exact absurd this (by decide)

/-- Every step in a valid `ResDeriv F` is semantically entailed by `F`. -/
theorem resDeriv_sound_step {m : ℕ} {F : CNF m} (d : ResDeriv F)
    {α : EdgeAssign m} (hsat : F.eval α) :
    ∀ k (hk : k < d.steps.length), (d.steps[k]).clause.eval α := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hv := d.valid k hk
    unfold ResStepValid at hv
    cases hs : d.steps[k] with
    | axiom_ C =>
        rw [hs] at hv
        simpa [ResStep.clause] using hsat C hv
    | resolve i j e C =>
        rw [hs] at hv
        obtain ⟨hi, hj, _, _, rfl⟩ := hv
        have h₁ := ih i hi (Nat.lt_trans hi hk)
        have h₂ := ih j hj (Nat.lt_trans hj hk)
        simpa [ResStep.clause] using resolve_sound h₁ h₂

/-- **Soundness of General DAG Resolution:** if `F` admits a `ResProof`, then `F` is unsatisfiable. -/
theorem resProof_sound {m : ℕ} {F : CNF m} (π : ResProof F) : F.Unsat := by
  intro α hsat
  have hlen : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_idx : π.steps.length - 1 < π.steps.length := Nat.sub_lt hlen (by omega)
  have hev := resDeriv_sound_step π.toResDeriv hsat (π.steps.length - 1) hlast_idx
  rw [← List.getLast_eq_getElem π.nonempty, π.refutes] at hev
  exact Clause.eval_empty α hev

/-! ## Section 2: Urquhart's Measure `μ(C)` & Balanced-Clause Witness Lemma -/

/-- Semantic forcing by a vertex subset `U ⊆ V`: every edge assignment satisfying all vertex parity
constraints in `U` satisfies clause `C`. -/
def ForcesClause (G : UrqGraph) (σ : VertexCharge G.numV)
    (U : Finset (Fin G.numV)) (C : Clause G.numE) : Prop :=
  ∀ α : EdgeAssign G.numE, (∀ v ∈ U, vertexParity G α v = σ v) → C.eval α

/-- On any odd-charge graph, the full vertex set `Finset.univ` vacuously forces every clause. -/
theorem forcesClause_univ_of_odd (G : UrqGraph) (σ : VertexCharge G.numV)
    (hodd : IsOddCharge G σ) (C : Clause G.numE) :
    ForcesClause G σ Finset.univ C := by
  intro α hall
  have hsat : (tseitinCNF G σ).eval α :=
    (tseitinCNF_eval_iff G σ α).mpr fun v => hall v (Finset.mem_univ v)
  exact False.elim (tseitin_unsat_of_odd_charge G σ hodd α hsat)

/-- Every Tseitin axiom clause belonging to vertex `v` is forced by `{v}`. -/
theorem forcesClause_singleton_of_vertex_axiom {G : UrqGraph} {σ : VertexCharge G.numV}
    {v : Fin G.numV} {C : Clause G.numE} (hC : C ∈ vertexTseitinClauses G σ v) :
    ForcesClause G σ {v} C := by
  intro α hall
  have hv : vertexParity G α v = σ v := hall v (Finset.mem_singleton_self v)
  exact ((vertexTseitinClauses_eval_iff G σ v α).mpr hv) C hC

/-- Binary resolution respects union of forcing vertex subsets. -/
theorem forcesClause_resolve {G : UrqGraph} {σ : VertexCharge G.numV}
    {U₁ U₂ : Finset (Fin G.numV)} {C₁ C₂ : Clause G.numE} {e : Fin G.numE}
    (h₁ : ForcesClause G σ U₁ C₁) (h₂ : ForcesClause G σ U₂ C₂) :
    ForcesClause G σ (U₁ ∪ U₂) ((C₁.erase ⟨e, 1⟩) ∪ (C₂.erase ⟨e, 0⟩)) := by
  intro α hall
  have hC₁ : C₁.eval α := h₁ α fun v hv => hall v (Finset.mem_union_left U₂ hv)
  have hC₂ : C₂.eval α := h₂ α fun v hv => hall v (Finset.mem_union_right U₁ hv)
  exact resolve_sound hC₁ hC₂

/-- On a connected odd-charge graph, a vertex subset `U` forces the empty clause `∅` iff
`U = Finset.univ`. -/
theorem forcesClause_empty_iff (G : UrqGraph) (hconn : G.IsConnected)
    (σ : VertexCharge G.numV) (hodd : IsOddCharge G σ) (U : Finset (Fin G.numV)) :
    ForcesClause G σ U ∅ ↔ U = Finset.univ := by
  constructor
  · intro hforce
    by_contra hne
    have hnot : ∃ v : Fin G.numV, v ∉ U := by
      by_contra hall
      push Not at hall
      exact hne (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨v, hv⟩ := hnot
    obtain ⟨α, hcrit⟩ := exists_critical_assignment G hconn σ hodd v
    have hsatU : ∀ w ∈ U, vertexParity G α w = σ w := fun w hw =>
      hcrit.1 w (fun hEq => hv (hEq ▸ hw))
    exact Clause.eval_empty α (hforce α hsatU)
  · rintro rfl
    exact forcesClause_univ_of_odd G σ hodd ∅

/-- **Urquhart's Clause Complexity Measure `μ(C)`:** the minimum cardinality of a vertex subset
`U ⊆ V` forcing clause `C` (or `|V|` if no subset forces `C`). -/
noncomputable def urquhartMu (G : UrqGraph) (σ : VertexCharge G.numV)
    (C : Clause G.numE) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, ∃ U : Finset (Fin G.numV), ForcesClause G σ U C ∧ U.card = k
    then Nat.find h else G.numV

/-- Any forcing subset `U` gives an upper bound `urquhartMu G σ C ≤ U.card`. -/
theorem urquhartMu_le_of_forces {G : UrqGraph} {σ : VertexCharge G.numV}
    {U : Finset (Fin G.numV)} {C : Clause G.numE} (h : ForcesClause G σ U C) :
    urquhartMu G σ C ≤ U.card := by
  classical
  have hex : ∃ k : ℕ, ∃ U' : Finset (Fin G.numV), ForcesClause G σ U' C ∧ U'.card = k :=
    ⟨U.card, U, h, rfl⟩
  dsimp only [urquhartMu]
  simp only [hex, ↓reduceDIte]
  exact Nat.find_min' hex ⟨U, h, rfl⟩

/-- On an odd-charge graph, `urquhartMu G σ C` is always attained by a minimal forcing subset `U`. -/
theorem exists_minimal_forcing_set (G : UrqGraph) (σ : VertexCharge G.numV)
    (hodd : IsOddCharge G σ) (C : Clause G.numE) :
    ∃ U : Finset (Fin G.numV),
      ForcesClause G σ U C ∧ U.card = urquhartMu G σ C ∧
        ∀ U' : Finset (Fin G.numV), U'.card < U.card → ¬ ForcesClause G σ U' C := by
  classical
  have hex : ∃ k : ℕ, ∃ U' : Finset (Fin G.numV), ForcesClause G σ U' C ∧ U'.card = k :=
    ⟨G.numV, Finset.univ, forcesClause_univ_of_odd G σ hodd C, by simp⟩
  have hdef : urquhartMu G σ C = Nat.find hex := by
    dsimp only [urquhartMu]
    simp only [hex, ↓reduceDIte]
  obtain ⟨U, hUforce, hUcard⟩ := Nat.find_spec hex
  refine ⟨U, hUforce, hUcard.trans hdef.symm, fun U' hlt hforce' => ?_⟩
  have hle : urquhartMu G σ C ≤ U'.card := urquhartMu_le_of_forces hforce'
  omega

/-- Every axiom clause of `tseitinCNF G σ` has `μ(C) ≤ 1`. -/
theorem urquhartMu_axiom_le_one {G : UrqGraph} {σ : VertexCharge G.numV}
    {C : Clause G.numE} (hC : C ∈ tseitinCNF G σ) :
    urquhartMu G σ C ≤ 1 := by
  simp only [tseitinCNF, Finset.mem_biUnion, Finset.mem_univ, true_and] at hC
  obtain ⟨v, hv⟩ := hC
  have hle := urquhartMu_le_of_forces (forcesClause_singleton_of_vertex_axiom hv)
  simpa using hle

/-- **Subadditivity of `μ` across Binary Resolution:**
`μ(Res(C₁, C₂)) ≤ μ(C₁) + μ(C₂)`. -/
theorem urquhartMu_resolve_le (G : UrqGraph) (σ : VertexCharge G.numV)
    (hodd : IsOddCharge G σ) {C₁ C₂ : Clause G.numE} (e : Fin G.numE) :
    urquhartMu G σ ((C₁.erase ⟨e, 1⟩) ∪ (C₂.erase ⟨e, 0⟩)) ≤
      urquhartMu G σ C₁ + urquhartMu G σ C₂ := by
  obtain ⟨U₁, hU₁, hcard₁, _⟩ := exists_minimal_forcing_set G σ hodd C₁
  obtain ⟨U₂, hU₂, hcard₂, _⟩ := exists_minimal_forcing_set G σ hodd C₂
  calc
    urquhartMu G σ ((C₁.erase ⟨e, 1⟩) ∪ (C₂.erase ⟨e, 0⟩))
        ≤ (U₁ ∪ U₂).card := urquhartMu_le_of_forces (forcesClause_resolve hU₁ hU₂)
    _ ≤ U₁.card + U₂.card := Finset.card_union_le U₁ U₂
    _ = urquhartMu G σ C₁ + urquhartMu G σ C₂ := by rw [hcard₁, hcard₂]

/-- On a connected odd-charge graph, `μ(∅) = |V|`. -/
theorem urquhartMu_empty (G : UrqGraph) (hconn : G.IsConnected)
    (σ : VertexCharge G.numV) (hodd : IsOddCharge G σ) :
    urquhartMu G σ ∅ = G.numV := by
  obtain ⟨U, hforce, hcard, _⟩ := exists_minimal_forcing_set G σ hodd ∅
  have hU : U = Finset.univ := (forcesClause_empty_iff G hconn σ hodd U).mp hforce
  rw [← hcard, hU, Finset.card_univ, Fintype.card_fin]

/-- **Urquhart's Balanced-Clause Witness Lemma:**
For every connected odd-charge graph `G` with `3 ≤ |V|` and every general DAG Resolution refutation
`π` of `tseitinCNF G σ`, there exists a step `k` in `π` whose clause `C*` admits a minimal forcing
subset `U*` satisfying `|V|/3 < μ(C*) = |U*| ≤ 2 * (|V|/3)` (strictly balanced). -/
theorem urquhart87_balanced_clause_exists (G : UrqGraph) (hconn : G.IsConnected)
    (hn : 3 ≤ G.numV) (σ : VertexCharge G.numV) (hodd : IsOddCharge G σ)
    (π : ResProof (tseitinCNF G σ)) :
    ∃ (k : ℕ) (hk : k < π.steps.length) (U : Finset (Fin G.numV)),
      let C := (π.steps[k]).clause
      ForcesClause G σ U C ∧
        U.card = urquhartMu G σ C ∧
        (∀ U' : Finset (Fin G.numV), U'.card < U.card → ¬ ForcesClause G σ U' C) ∧
        IsStrictlyBalancedSubset G U := by
  classical
  have hlen : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_idx : π.steps.length - 1 < π.steps.length := Nat.sub_lt hlen (by omega)
  have hex : ∃ k : ℕ, ∃ hk : k < π.steps.length, G.numV / 3 < urquhartMu G σ (π.steps[k]).clause := by
    refine ⟨π.steps.length - 1, hlast_idx, ?_⟩
    rw [← List.getLast_eq_getElem π.nonempty, π.refutes, urquhartMu_empty G hconn σ hodd]
    omega
  set k := Nat.find hex
  obtain ⟨hk, hgt⟩ := Nat.find_spec hex
  have hmin : ∀ j (hj : j < k),
      urquhartMu G σ (π.steps[j]'(Nat.lt_trans hj hk)).clause ≤ G.numV / 3 := by
    intro j hj
    by_contra hnot
    have hjlt : j < π.steps.length := Nat.lt_trans hj hk
    have hgtj : G.numV / 3 < urquhartMu G σ (π.steps[j]'hjlt).clause := by omega
    have hle := Nat.find_min' hex ⟨hjlt, hgtj⟩
    omega
  have hle_two_thirds : urquhartMu G σ (π.steps[k]).clause ≤ 2 * (G.numV / 3) := by
    have hv := π.valid k hk
    unfold ResStepValid at hv
    cases hs : π.steps[k] with
    | axiom_ C =>
        rw [hs] at hv
        have hmu1 : urquhartMu G σ C ≤ 1 := urquhartMu_axiom_le_one hv
        dsimp only [ResStep.clause]
        omega
    | resolve i j e C =>
        rw [hs] at hv
        obtain ⟨hi, hj, _, _, rfl⟩ := hv
        dsimp only [ResStep.clause]
        have hsub := urquhartMu_resolve_le G σ hodd e
          (C₁ := (π.steps[i]'(Nat.lt_trans hi hk)).clause)
          (C₂ := (π.steps[j]'(Nat.lt_trans hj hk)).clause)
        have hi_le := hmin i hi
        have hj_le := hmin j hj
        exact hsub.trans (by omega)
  obtain ⟨U, hforce, hcard, hminU⟩ := exists_minimal_forcing_set G σ hodd (π.steps[k]).clause
  refine ⟨k, hk, U, hforce, hcard, hminU, ⟨?_, ?_⟩⟩
  · rw [hcard]; exact hgt
  · rw [hcard]; exact hle_two_thirds

/-! ## Section 3: Edge-Boundary Width Lower Bound & Critical-Component Structure -/

/-- **Single-Edge Flip Boundary Containment Lemma:**
If `U` is a minimal forcing subset for clause `C`, then every edge on the boundary `∂(U)` must
appear in `C.vars`. -/
theorem edgeBoundary_subset_vars_of_minimal {G : UrqGraph} {σ : VertexCharge G.numV}
    {U : Finset (Fin G.numV)} {C : Clause G.numE}
    (hforce : ForcesClause G σ U C)
    (hmin : ∀ U' : Finset (Fin G.numV), U'.card < U.card → ¬ ForcesClause G σ U' C) :
    G.edgeBoundary U ⊆ C.vars := by
  intro e he
  by_contra hnot
  rw [UrqGraph.mem_edgeBoundary] at he
  have flip_step : ∀ (u w : Fin G.numV),
      ((G.endpoints e).1 = u ∧ (G.endpoints e).2 = w ∨
        (G.endpoints e).1 = w ∧ (G.endpoints e).2 = u) →
      u ∈ U → w ∉ U → False := by
    intro u w hep hu hw
    have hlt : (U.erase u).card < U.card := Finset.card_erase_lt_of_mem hu
    have hnf : ¬ ForcesClause G σ (U.erase u) C := hmin (U.erase u) hlt
    unfold ForcesClause at hnf
    push Not at hnf
    obtain ⟨α, hsat_er, hfal⟩ := hnf
    have hvu : vertexParity G α u ≠ σ u := by
      intro hEq
      have hsatU : ∀ x ∈ U, vertexParity G α x = σ x := fun x hx => by
        by_cases hxu : x = u
        · exact hxu ▸ hEq
        · exact hsat_er x (Finset.mem_erase.mpr ⟨hxu, hx⟩)
      exact hfal (hforce α hsatU)
    let α' : EdgeAssign G.numE := α + singleEdgeAssign e
    have hsatU' : ∀ x ∈ U, vertexParity G α' x = σ x := by
      intro x hx
      rw [vertexParity_flip_edge]
      have hxw : x ≠ w := fun hEq => hw (hEq ▸ hx)
      rcases hep with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
        by_cases hxu : x = u
        · subst hxu
          have hneq := (zmod2_ne_iff_eq_add_one (vertexParity G α x) (σ x)).mp hvu
          simp [hxw, hneq, zmod2_add_one_add_one]
        · simp [hxu, hxw, hsat_er x (Finset.mem_erase.mpr ⟨hxu, hx⟩)]
      · rw [h1, h2]
        by_cases hxu : x = u
        · subst hxu
          have hneq := (zmod2_ne_iff_eq_add_one (vertexParity G α x) (σ x)).mp hvu
          simp [hxw, hneq, zmod2_add_one_add_one]
        · simp [hxu, hxw, hsat_er x (Finset.mem_erase.mpr ⟨hxu, hx⟩)]
    have hagree : ∀ e' ∈ C.vars, α e' = α' e' := by
      intro e' he'
      have hne : e' ≠ e := fun hEq => hnot (hEq ▸ he')
      simp [α', singleEdgeAssign, hne]
    exact hfal ((Clause.eval_congr hagree).mpr (hforce α' hsatU'))
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact flip_step (G.endpoints e).1 (G.endpoints e).2 (Or.inl ⟨rfl, rfl⟩) h1 h2
  · exact flip_step (G.endpoints e).2 (G.endpoints e).1 (Or.inr ⟨rfl, rfl⟩) h2 h1

/-- **Urquhart's Large-Clause Theorem:** every balanced clause witness `C*` has width at least
`urquhartExpansion G`. -/
theorem urquhart87_balanced_clause_width_lb {G : UrqGraph} {σ : VertexCharge G.numV}
    {U : Finset (Fin G.numV)} {C : Clause G.numE}
    (hforce : ForcesClause G σ U C)
    (hmin : ∀ U' : Finset (Fin G.numV), U'.card < U.card → ¬ ForcesClause G σ U' C)
    (hbal : IsBalancedSubset G U) :
    urquhartExpansion G ≤ C.width := by
  calc
    urquhartExpansion G ≤ (G.edgeBoundary U).card := urquhartExpansion_le_boundary hbal
    _ ≤ C.vars.card := Finset.card_le_card (edgeBoundary_subset_vars_of_minimal hforce hmin)
    _ ≤ C.width := C.card_vars_le_width

/-- **Urquhart's Expansion-to-Width Theorem:** every general DAG Resolution refutation of
`tseitinCNF G σ` on a connected odd-charge graph (`3 ≤ |V|`) has width at least
`urquhartExpansion G`. -/
theorem urquhart87_res_width_ge_expansion (G : UrqGraph) (hconn : G.IsConnected)
    (hn : 3 ≤ G.numV) (σ : VertexCharge G.numV) (hodd : IsOddCharge G σ)
    (π : ResProof (tseitinCNF G σ)) :
    urquhartExpansion G ≤ π.width := by
  obtain ⟨k, hk, U, hforce, _, hmin, hsbal⟩ :=
    urquhart87_balanced_clause_exists G hconn hn σ hodd π
  exact (urquhart87_balanced_clause_width_lb hforce hmin hsbal.isBalanced).trans
    (π.step_width_le hk)

/-- **Exact Linear Expansion Width Bound:** on any connected odd-charge `α`-edge-expander
(`3 ≤ |V|`, `0 ≤ α`), every general DAG Resolution refutation of `tseitinCNF G σ` has clause width
at least `α * |V| / 3`. -/
theorem urquhart87_res_width_ge_alpha_div_three (G : UrqGraph) (hconn : G.IsConnected)
    (hn : 3 ≤ G.numV) (σ : VertexCharge G.numV) (hodd : IsOddCharge G σ)
    {α : ℝ} (hα : 0 ≤ α) (hexp : HasEdgeExpansion G α)
    (π : ResProof (tseitinCNF G σ)) :
    α * (G.numV : ℝ) / 3 ≤ (π.width : ℝ) := by
  obtain ⟨k, hk, U, hforce, _, hmin, hsbal⟩ :=
    urquhart87_balanced_clause_exists G hconn hn σ hodd π
  have h1 := boundary_ge_of_strictlyBalanced_and_edgeExpansion hα hexp hsbal
  have h2 : (G.edgeBoundary U).card ≤ π.width :=
    (Finset.card_le_card (edgeBoundary_subset_vars_of_minimal hforce hmin)).trans
      ((π.steps[k]).clause.card_vars_le_width.trans (π.step_width_le hk))
  have h2r : ((G.edgeBoundary U).card : ℝ) ≤ (π.width : ℝ) := by exact_mod_cast h2
  linarith

/-- Connected component of vertex `v` in the edge-deleted subgraph `G \ S`. -/
noncomputable def avoidingComponent (G : UrqGraph) (S : Finset (Fin G.numE))
    (v : Fin G.numV) : Finset (Fin G.numV) := by
  classical
  exact Finset.univ.filter fun u => Nonempty {p : EdgeWalk G v u // p.Avoids S}

/-- Every boundary edge of `avoidingComponent G S v` must belong to `S`. -/
theorem edgeBoundary_avoidingComponent_subset (G : UrqGraph) (S : Finset (Fin G.numE))
    (v : Fin G.numV) :
    G.edgeBoundary (avoidingComponent G S v) ⊆ S := by
  classical
  intro e he
  by_contra hnot
  rw [UrqGraph.mem_edgeBoundary] at he
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [avoidingComponent, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨⟨p, hp⟩⟩ := h1
    exact h2 ⟨⟨p.append (.cons e (Or.inl ⟨rfl, rfl⟩) (.nil _)), hp.append ⟨hnot, trivial⟩⟩⟩
  · simp only [avoidingComponent, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨⟨p, hp⟩⟩ := h2
    exact h1 ⟨⟨p.append (.cons e (Or.inr ⟨rfl, rfl⟩) (.nil _)), hp.append ⟨hnot, trivial⟩⟩⟩

/-- **Urquhart's Unique Critical-Component Theorem:**
If a clause `C` is falsified by a critical truth assignment `α` for vertex `v` on an odd-charge
graph, then `K = avoidingComponent G C.vars v` is the unique minimum forcing subset of `C`:
1. Every vertex `u ∈ K` admits a critical assignment falsifying `C`.
2. `K` forces `C`, and every forcing subset `U` of `C` contains `K`.
3. `urquhartMu G σ C = K.card` and `∂(K) ⊆ C.vars`. -/
theorem critical_clause_unique_component (G : UrqGraph) (σ : VertexCharge G.numV)
    (hodd : IsOddCharge G σ) {C : Clause G.numE} {α : EdgeAssign G.numE} {v : Fin G.numV}
    (hcrit : IsCriticalFor G σ α v) (hfal : ¬ C.eval α) :
    let K := avoidingComponent G C.vars v
    (∀ u ∈ K, ∃ β : EdgeAssign G.numE, IsCriticalFor G σ β u ∧ ¬ C.eval β) ∧
      ForcesClause G σ K C ∧
      (∀ U : Finset (Fin G.numV), ForcesClause G σ U C → K ⊆ U) ∧
      urquhartMu G σ C = K.card ∧
      G.edgeBoundary K ⊆ C.vars := by
  classical
  intro K
  have hreach : ∀ u ∈ K, ∃ β : EdgeAssign G.numE, IsCriticalFor G σ β u ∧ ¬ C.eval β := by
    intro u hu
    simp only [K, avoidingComponent, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨⟨p, hp⟩⟩ := hu
    refine ⟨α + p.indicator, isCriticalFor_flip_walk hodd hcrit p, ?_⟩
    have hagree : ∀ e ∈ C.vars, α e = (α + p.indicator) e := by
      intro e he
      simp [EdgeWalk.indicator_eq_zero_of_avoids hp he]
    exact fun h => hfal ((Clause.eval_congr hagree).mpr h)
  have hsub : G.edgeBoundary K ⊆ C.vars := edgeBoundary_avoidingComponent_subset G C.vars v
  have hvK : v ∈ K := by
    simp only [K, avoidingComponent, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨.nil v, trivial⟩⟩
  have hforceK : ForcesClause G σ K C := by
    intro β hsatK
    by_contra hfalβ
    -- Every `e ∈ ∂(K) ⊆ C.vars` appears in some literal of `C`, which both `α` and `β` falsify.
    have hagree : ∀ e ∈ G.edgeBoundary K, β e = α e := by
      intro e he
      have heC : e ∈ C.vars := hsub he
      rw [Clause.vars, Finset.mem_image] at heC
      obtain ⟨l, hl, rfl⟩ := heC
      have hαne : α l.var ≠ l.val := fun h => hfal ⟨l, hl, h⟩
      have hβne : β l.var ≠ l.val := fun h => hfalβ ⟨l, hl, h⟩
      rw [(zmod2_ne_iff_eq_add_one _ _).mp hβne, (zmod2_ne_iff_eq_add_one _ _).mp hαne]
    have hsumβ : ∑ u ∈ K, vertexParity G β u = ∑ u ∈ K, σ u :=
      Finset.sum_congr rfl fun u hu => hsatK u hu
    have hsumα : ∑ u ∈ K, vertexParity G α u = (∑ u ∈ K, σ u) + 1 := by
      rw [← Finset.add_sum_erase K (fun u => vertexParity G α u) hvK,
        ← Finset.add_sum_erase K σ hvK]
      have hrest :
          ∑ u ∈ K.erase v, vertexParity G α u = ∑ u ∈ K.erase v, σ u :=
        Finset.sum_congr rfl fun u hu => hcrit.1 u (Finset.mem_erase.mp hu).1
      rw [hrest, (zmod2_ne_iff_eq_add_one _ _).mp hcrit.2]
      ring
    have heq : ∑ u ∈ K, vertexParity G β u = ∑ u ∈ K, vertexParity G α u := by
      rw [sum_vertexParity_eq_edgeBoundary, sum_vertexParity_eq_edgeBoundary]
      exact Finset.sum_congr rfl fun e he => hagree e he
    rw [hsumβ, hsumα] at heq
    exact zmod2_add_one_ne (∑ u ∈ K, σ u) heq.symm
  have hcontain : ∀ U : Finset (Fin G.numV), ForcesClause G σ U C → K ⊆ U := by
    intro U hU u hu
    by_contra hunot
    obtain ⟨β, hcritβ, hfalβ⟩ := hreach u hu
    have hsatU : ∀ w ∈ U, vertexParity G β w = σ w := fun w hw =>
      hcritβ.1 w fun hEq => hunot (hEq ▸ hw)
    exact hfalβ (hU β hsatU)
  have hmu : urquhartMu G σ C = K.card := by
    apply le_antisymm
    · exact urquhartMu_le_of_forces hforceK
    · obtain ⟨U, hUforce, hUcard, _⟩ := exists_minimal_forcing_set G σ hodd C
      rw [← hUcard]
      exact Finset.card_le_card (hcontain U hUforce)
  exact ⟨hreach, hforceK, hcontain, hmu, hsub⟩

/-- The mod-2 **cycle space** of `G`: edge assignments with zero parity at every vertex. -/
def cycleSpace (G : UrqGraph) : Finset (EdgeAssign G.numE) :=
  Finset.univ.filter fun z => ∀ v : Fin G.numV, vertexParity G z v = 0

/-- **Critical-Assignment / Cycle-Space Bijection:** for every connected odd-charge graph and every
vertex `v`, the set of critical truth assignments for `v` has the exact same cardinality as the
cycle space `cycleSpace G`. -/
theorem card_critical_assignments_eq_cycleSpace (G : UrqGraph) (hconn : G.IsConnected)
    (σ : VertexCharge G.numV) (hodd : IsOddCharge G σ) (v : Fin G.numV) :
    (Finset.univ.filter fun α : EdgeAssign G.numE =>
      ∀ w : Fin G.numV, w ≠ v → vertexParity G α w = σ w).card = (cycleSpace G).card := by
  obtain ⟨α₀, hcrit₀⟩ := exists_critical_assignment G hconn σ hodd v
  refine Finset.card_bij (fun α _ => α + α₀) ?_ ?_ ?_
  · intro α hα
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
    have hcrit := isCriticalFor_of_all_other G σ hodd α v hα
    simp only [cycleSpace, Finset.mem_filter, Finset.mem_univ, true_and]
    intro w
    rw [vertexParity_add]
    by_cases hw : w = v
    · subst hw
      rw [(zmod2_ne_iff_eq_add_one _ _).mp hcrit.2, (zmod2_ne_iff_eq_add_one _ _).mp hcrit₀.2]
      exact zmod2_add_self _
    · rw [hcrit.1 w hw, hcrit₀.1 w hw, zmod2_add_self]
  · intro α₁ _ α₂ _ h
    funext e
    have he : α₁ e + α₀ e = α₂ e + α₀ e := congrFun h e
    calc
      α₁ e = α₁ e + α₀ e + α₀ e := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = α₂ e + α₀ e + α₀ e := by rw [he]
      _ = α₂ e := by rw [add_assoc, zmod2_add_self, add_zero]
  · intro z hz
    simp only [cycleSpace, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨z + α₀, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro w hw
      rw [vertexParity_add, hz w, zero_add, hcrit₀.1 w hw]
    · funext e
      simp [add_assoc, zmod2_add_self]

/-! ## Section 4: Restriction-Bottleneck Counting & Exponential Size Lower Bound -/

/-- Restrict a CNF formula `F` by setting literal `l` to true: drop clauses containing `l`, and
erase `l.neg` from all remaining clauses. -/
def restrictCNF {m : ℕ} (l : Lit m) (F : CNF m) : CNF m :=
  (F.filter fun C => l ∉ C).image fun C => C.erase l.neg

/-- Membership characterization for `restrictCNF`. -/
theorem mem_restrictCNF_iff {m : ℕ} {l : Lit m} {F : CNF m} {C' : Clause m} :
    C' ∈ restrictCNF l F ↔ ∃ C ∈ F, l ∉ C ∧ C.erase l.neg = C' := by
  simp only [restrictCNF, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨C, ⟨hCF, hl⟩, rfl⟩; exact ⟨C, hCF, hl, rfl⟩
  · rintro ⟨C, hCF, hl, rfl⟩; exact ⟨C, ⟨hCF, hl⟩, rfl⟩

/-- Every clause in `restrictCNF l F` has width bounded by the initial width bound `w₀` of `F`. -/
theorem restrictCNF_width_le {m : ℕ} {l : Lit m} {F : CNF m} {w₀ : ℕ}
    (hF : ∀ C ∈ F, C.width ≤ w₀) {C' : Clause m} (hC' : C' ∈ restrictCNF l F) :
    C'.width ≤ w₀ := by
  obtain ⟨C, hC, _, rfl⟩ := mem_restrictCNF_iff.mp hC'
  exact (Finset.card_erase_le).trans (hF C hC)

/-- Every variable occurring in `C` belongs to the active variable set `S`. -/
def ClauseVarsIn {m : ℕ} (S : Finset (Fin m)) (C : Clause m) : Prop :=
  C.vars ⊆ S

/-- Every clause in `F` uses only variables in `S`. -/
def CNFVarsIn {m : ℕ} (S : Finset (Fin m)) (F : CNF m) : Prop :=
  ∀ C ∈ F, ClauseVarsIn S C

/-- Every step in `steps` uses only variables in `S`. -/
def StepsVarsIn {m : ℕ} (S : Finset (Fin m)) (steps : List (ResStep m)) : Prop :=
  ∀ s ∈ steps, ClauseVarsIn S s.clause

/-- Every valid DAG Resolution derivation from a formula over variable set `S` automatically uses
only variables in `S`. -/
theorem stepsVarsIn_of_cnfVarsIn {m : ℕ} {S : Finset (Fin m)} {F : CNF m}
    (hF : CNFVarsIn S F) (d : ResDeriv F) : StepsVarsIn S d.steps := by
  have hidx : ∀ k (hk : k < d.steps.length), ClauseVarsIn S (d.steps[k]'hk).clause := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hv := d.valid k hk
      unfold ResStepValid at hv
      cases hsk : d.steps[k]'hk with
      | axiom_ C =>
          rw [hsk] at hv
          simpa [ResStep.clause] using hF C hv
      | resolve i j e C =>
          rw [hsk] at hv
          obtain ⟨hi, hj, _, _, rfl⟩ := hv
          have h1 := ih i hi (Nat.lt_trans hi hk)
          have h2 := ih j hj (Nat.lt_trans hj hk)
          intro x hx
          rw [ResStep.clause, Clause.vars, Finset.mem_image] at hx
          obtain ⟨l, hl, rfl⟩ := hx
          rcases Finset.mem_union.mp hl with hl1 | hl2
          · exact h1 (Finset.mem_image.mpr ⟨l, Finset.mem_of_mem_erase hl1, rfl⟩)
          · exact h2 (Finset.mem_image.mpr ⟨l, Finset.mem_of_mem_erase hl2, rfl⟩)
  intro s hs
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
  exact hidx k hk

/-- Restricting by `l` eliminates `l.var` from all clauses in `restrictCNF l F`. -/
theorem restrictCNF_varsIn {m : ℕ} {S : Finset (Fin m)} {F : CNF m} (l : Lit m)
    (hF : CNFVarsIn S F) : CNFVarsIn (S.erase l.var) (restrictCNF l F) := by
  intro C' hC'
  obtain ⟨C, hC, hlnot, rfl⟩ := mem_restrictCNF_iff.mp hC'
  intro e he
  rw [Clause.vars, Finset.mem_image] at he
  obtain ⟨l', hl', rfl⟩ := he
  have hl'C : l' ∈ C := Finset.mem_of_mem_erase hl'
  have hne : l'.var ≠ l.var := by
    intro hvar
    have hval := zmod2_eq_zero_or_one (l'.val + l.val)
    rcases l' with ⟨v', b'⟩
    rcases l with ⟨v, b⟩
    dsimp only at hvar
    subst hvar
    by_cases hbb : b' = b
    · subst hbb; exact hlnot hl'C
    · have hb' : b' = b + 1 := (zmod2_ne_iff_eq_add_one b' b).mp hbb
      subst hb'
      exact (Finset.mem_erase.mp hl').1 rfl
  exact Finset.mem_erase.mpr ⟨hne, hF C hC (Finset.mem_image.mpr ⟨l', hl'C, rfl⟩)⟩

/-- Number of "fat" steps in `steps` whose clause width strictly exceeds `d`. -/
def fatCount {m : ℕ} (steps : List (ResStep m)) (d : ℕ) : ℕ :=
  (steps.filter fun s => decide (d < s.clause.width)).length

/-- Number of fat steps in `steps` (width `> d`) that contain literal `l`. -/
def litFatHits {m : ℕ} (steps : List (ResStep m)) (d : ℕ) (l : Lit m) : ℕ :=
  (steps.filter fun s => decide (d < s.clause.width ∧ l ∈ s.clause)).length

/-- `fatCount` is at most the total number of steps. -/
theorem fatCount_le_length {m : ℕ} (steps : List (ResStep m)) (d : ℕ) :
    fatCount steps d ≤ steps.length :=
  List.length_filter_le _ _

/-- If `fatCount steps d = 0`, then `stepsWidth steps ≤ d`. -/
theorem stepsWidth_le_of_fatCount_eq_zero {m : ℕ} {steps : List (ResStep m)} {d : ℕ}
    (h : fatCount steps d = 0) : stepsWidth steps ≤ d := by
  apply stepsWidth_le_of_all
  intro s hs
  by_contra hgt
  have hlt : d < s.clause.width := by omega
  have hmem : s ∈ steps.filter (fun s => decide (d < s.clause.width)) :=
    List.mem_filter.mpr ⟨hs, decide_eq_true hlt⟩
  have hpos : 0 < fatCount steps d := List.length_pos_of_mem hmem
  omega

/-- State accumulator for constructing a pure binary Resolution refutation of `restrictCNF l F`. -/
private structure RestrictAcc (m : ℕ) where
  out : List (ResStep m)
  idxMap : List (Option ℕ)

/-- Process one original Resolution step under restriction `l := true`. -/
private def restrictOneStep {m : ℕ} (l : Lit m) (acc : RestrictAcc m) (s : ResStep m) :
    RestrictAcc m :=
  if l ∈ s.clause then
    ⟨acc.out, acc.idxMap ++ [none]⟩
  else
    match s with
    | .axiom_ C =>
        let C' := C.erase l.neg
        ⟨acc.out ++ [.axiom_ C'], acc.idxMap ++ [some acc.out.length]⟩
    | .resolve i j e _ =>
        match acc.idxMap[i]?, acc.idxMap[j]? with
        | some (some a), some (some b) =>
            match acc.out[a]?, acc.out[b]? with
            | some sa, some sb =>
                if (⟨e, 1⟩ : Lit m) ∉ sa.clause then
                  ⟨acc.out, acc.idxMap ++ [some a]⟩
                else if (⟨e, 0⟩ : Lit m) ∉ sb.clause then
                  ⟨acc.out, acc.idxMap ++ [some b]⟩
                else
                  let C' := (sa.clause.erase ⟨e, 1⟩) ∪ (sb.clause.erase ⟨e, 0⟩)
                  ⟨acc.out ++ [.resolve a b e C'], acc.idxMap ++ [some acc.out.length]⟩
            | _, _ => ⟨acc.out, acc.idxMap ++ [none]⟩
        | some (some a), _ => ⟨acc.out, acc.idxMap ++ [some a]⟩
        | _, some (some b) => ⟨acc.out, acc.idxMap ++ [some b]⟩
        | _, _ => ⟨acc.out, acc.idxMap ++ [none]⟩

/-- Helper: invariant maintained by `restrictOneStep l` over the first `k` steps of `π`. -/
private structure RestrictInv {m : ℕ} (S : Finset (Fin m)) (F : CNF m) (l : Lit m)
    (steps : List (ResStep m)) (k : ℕ) (acc : RestrictAcc m) : Prop where
  map_len : acc.idxMap.length = k
  out_valid : ∀ p (hp : p < acc.out.length), ResStepValid (restrictCNF l F) acc.out p hp
  out_vars : StepsVarsIn (S.erase l.var) acc.out
  map_spec : ∀ t (ht : t < k) (ht' : t < steps.length),
    let C := (steps[t]'ht').clause
    match acc.idxMap[t]'(map_len.symm ▸ ht) with
    | none => l ∈ C
    | some p =>
        ∃ hp : p < acc.out.length,
          (acc.out[p]'hp).clause ⊆ C.erase l.neg ∧
          l ∉ (acc.out[p]'hp).clause ∧
          l.neg ∉ (acc.out[p]'hp).clause
  fat_bound : ∀ d : ℕ,
    fatCount acc.out d ≤
      ((steps.take k).filter fun s => decide (d < s.clause.width ∧ l ∉ s.clause)).length

private theorem clauseVarsIn_of_subset_no_l {m : ℕ} {S : Finset (Fin m)} {l : Lit m}
    {C C' : Clause m} (hC : ClauseVarsIn S C) (hsub : C' ⊆ C.erase l.neg)
    (hl : l ∉ C') : ClauseVarsIn (S.erase l.var) C' := by
  intro e he
  rw [Clause.vars, Finset.mem_image] at he
  obtain ⟨l', hl', rfl⟩ := he
  have hl'er : l' ∈ C.erase l.neg := hsub hl'
  have hl'C : l' ∈ C := Finset.mem_of_mem_erase hl'er
  have hne : l'.var ≠ l.var := by
    intro hvar
    rcases l' with ⟨v', b'⟩
    rcases l with ⟨v, b⟩
    dsimp only at hvar
    subst hvar
    by_cases hbb : b' = b
    · subst hbb; exact hl hl'
    · have hb' : b' = b + 1 := (zmod2_ne_iff_eq_add_one b' b).mp hbb
      subst hb'
      exact (Finset.mem_erase.mp hl'er).1 rfl
  exact Finset.mem_erase.mpr ⟨hne, hC (Finset.mem_image.mpr ⟨l', hl'C, rfl⟩)⟩

private theorem resStepValid_append {m : ℕ} {F : CNF m} {xs : List (ResStep m)}
    {s : ResStep m} {p : ℕ} (hp : p < xs.length)
    (hv : ResStepValid F xs p hp) :
    ResStepValid F (xs ++ [s]) p (Nat.lt_trans hp (by simp)) := by
  unfold ResStepValid at hv ⊢
  have hget : (xs ++ [s])[p]'(Nat.lt_trans hp (by simp)) = xs[p]'hp :=
    List.getElem_append_left hp
  rw [hget]
  cases hsp : xs[p]'hp with
  | axiom_ C =>
      rw [hsp] at hv; exact hv
  | resolve i j e C =>
      rw [hsp] at hv
      obtain ⟨hi, hj, h1, h2, hC⟩ := hv
      refine ⟨hi, hj, ?_, ?_, ?_⟩
      · simpa [List.getElem_append_left (Nat.lt_trans hi hp)] using h1
      · simpa [List.getElem_append_left (Nat.lt_trans hj hp)] using h2
      · simpa [List.getElem_append_left (Nat.lt_trans hi hp),
          List.getElem_append_left (Nat.lt_trans hj hp)] using hC

private theorem fatCount_append_singleton {m : ℕ} (xs : List (ResStep m)) (s : ResStep m) (d : ℕ) :
    fatCount (xs ++ [s]) d = fatCount xs d + if d < s.clause.width then 1 else 0 := by
  simp only [fatCount, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
  by_cases h : d < s.clause.width <;> simp [h]

private theorem restrictOneStep_preserves {m : ℕ} {S : Finset (Fin m)} {F : CNF m} (l : Lit m)
    {steps : List (ResStep m)} (hvalid : ∀ k (hk : k < steps.length), ResStepValid F steps k hk)
    (hvars : StepsVarsIn S steps) {k : ℕ} (hk : k < steps.length) {acc : RestrictAcc m}
    (hinv : RestrictInv S F l steps k acc) :
    RestrictInv S F l steps (k + 1) (restrictOneStep l acc (steps[k]'hk)) := by
  set s := steps[k]'hk
  have htake : steps.take (k + 1) = steps.take k ++ [s] := by
    rw [List.take_succ_eq_append_getElem hk]
  have hfat_step : ∀ d,
      ((steps.take (k + 1)).filter fun x => decide (d < x.clause.width ∧ l ∉ x.clause)).length =
        ((steps.take k).filter fun x => decide (d < x.clause.width ∧ l ∉ x.clause)).length +
          if d < s.clause.width ∧ l ∉ s.clause then 1 else 0 := by
    intro d
    rw [htake, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
    by_cases h : d < s.clause.width ∧ l ∉ s.clause <;> simp [h]
  have hCvars : ClauseVarsIn S s.clause := hvars s (List.getElem_mem hk)
  unfold restrictOneStep
  by_cases hls : l ∈ s.clause
  · simp only [hls, ↓reduceIte]
    refine ⟨by simp [hinv.map_len], hinv.out_valid, hinv.out_vars, ?_, ?_⟩
    · intro t ht ht'
      by_cases htk : t < k
      · have hget : (acc.idxMap ++ [none])[t]'(by simp [hinv.map_len]; omega) =
            acc.idxMap[t]'(hinv.map_len.symm ▸ htk) :=
          List.getElem_append_left (hinv.map_len.symm ▸ htk)
        rw [hget]
        exact hinv.map_spec t htk ht'
      · have hteq : t = k := by omega
        subst hteq
        have hget : (acc.idxMap ++ [none])[t]'(by simp [hinv.map_len]) = none := by
          simp [hinv.map_len]
        rw [hget]
        exact hls
    · intro d
      rw [hfat_step d]
      exact (hinv.fat_bound d).trans (Nat.le_add_right _ _)
  · simp only [hls, ↓reduceIte]
    have hvk := hvalid k hk
    unfold ResStepValid at hvk
    cases hs : s with
    | axiom_ C =>
        have hs' : steps[k]'hk = .axiom_ C := hs
        rw [hs'] at hvk
        have hCe : s.clause = C := by rw [hs]; rfl
        rw [hCe] at hls hCvars
        let C' : Clause m := C.erase l.neg
        have hC'mem : C' ∈ restrictCNF l F := mem_restrictCNF_iff.mpr ⟨C, hvk, hls, rfl⟩
        have hC'sub : C' ⊆ C.erase l.neg := Finset.Subset.refl _
        have hlnot' : l ∉ C' := fun h => hls (Finset.mem_of_mem_erase h)
        have hlnegnot' : l.neg ∉ C' := Finset.notMem_erase _ _
        refine ⟨by simp [hinv.map_len], ?_, ?_, ?_, ?_⟩
        · intro p hp
          by_cases hpl : p < acc.out.length
          · exact resStepValid_append hpl (hinv.out_valid p hpl)
          · have hpeq : p = acc.out.length := by
              simp only [List.length_append, List.length_singleton] at hp; omega
            subst hpeq
            unfold ResStepValid
            simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
              List.getElem_cons_zero]
            exact hC'mem
        · intro x hx
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact hinv.out_vars x hx1
          · rw [List.mem_singleton.mp hx2]
            exact clauseVarsIn_of_subset_no_l hCvars hC'sub hlnot'
        · intro t ht ht'
          by_cases htk : t < k
          · have hget : (acc.idxMap ++ [some acc.out.length])[t]'(by simp [hinv.map_len]; omega) =
                acc.idxMap[t]'(hinv.map_len.symm ▸ htk) :=
              List.getElem_append_left (hinv.map_len.symm ▸ htk)
            rw [hget]
            have hspec := hinv.map_spec t htk ht'
            cases hm : acc.idxMap[t]'(hinv.map_len.symm ▸ htk) with
            | none => rw [hm] at hspec; exact hspec
            | some p =>
                rw [hm] at hspec
                obtain ⟨hp, hsub, hl1, hl2⟩ := hspec
                refine ⟨Nat.lt_trans hp (by simp), ?_, ?_, ?_⟩
                · simpa [List.getElem_append_left hp] using hsub
                · simpa [List.getElem_append_left hp] using hl1
                · simpa [List.getElem_append_left hp] using hl2
          · have hteq : t = k := by omega
            subst hteq
            have hget : (acc.idxMap ++ [some acc.out.length])[t]'(by simp [hinv.map_len]) =
                some acc.out.length := by simp [hinv.map_len]
            rw [hget]
            refine ⟨by simp, ?_, ?_, ?_⟩
            · simp [ResStep.clause, hs']
            · simp [ResStep.clause, C', hlnot']
            · simp [ResStep.clause, C', hlnegnot']
        · intro d
          rw [fatCount_append_singleton, hfat_step d]
          have hw : C'.width ≤ s.clause.width := by
            rw [hCe]; exact Finset.card_erase_le
          have hstep_le : (if d < C'.width then 1 else 0) ≤
              (if d < s.clause.width ∧ l ∉ s.clause then 1 else 0) := by
            by_cases h1 : d < C'.width
            · have h2 : d < s.clause.width ∧ l ∉ s.clause := ⟨lt_of_lt_of_le h1 hw, by rwa [hCe]⟩
              simp [h1, h2]
            · simp [h1]
          have hfb := hinv.fat_bound d
          change fatCount acc.out d + (if d < C'.width then 1 else 0) ≤ _
          omega
    | resolve i j e C =>
        have hs' : steps[k]'hk = .resolve i j e C := hs
        rw [hs'] at hvk
        obtain ⟨hi, hj, hp1, hp0, hCeq⟩ := hvk
        have hCe : s.clause = C := by rw [hs]; rfl
        rw [hCe] at hls hCvars
        have hi_map : i < acc.idxMap.length := by rw [hinv.map_len]; exact hi
        have hj_map : j < acc.idxMap.length := by rw [hinv.map_len]; exact hj
        have hgi : acc.idxMap[i]? = some (acc.idxMap[i]'hi_map) := List.getElem?_eq_getElem hi_map
        have hgj : acc.idxMap[j]? = some (acc.idxMap[j]'hj_map) := List.getElem?_eq_getElem hj_map
        have hspec_i := hinv.map_spec i hi (Nat.lt_trans hi hk)
        have hspec_j := hinv.map_spec j hj (Nat.lt_trans hj hk)
        set C₁ := (steps[i]'(Nat.lt_trans hi hk)).clause
        set C₂ := (steps[j]'(Nat.lt_trans hj hk)).clause
        -- Helper to close cases that map `k ↦ some a` without appending to `acc.out`.
        have reuse_ok : ∀ (a : ℕ) (ha : a < acc.out.length),
            (acc.out[a]'ha).clause ⊆ C.erase l.neg →
            l ∉ (acc.out[a]'ha).clause →
            l.neg ∉ (acc.out[a]'ha).clause →
            RestrictInv S F l steps (k + 1) ⟨acc.out, acc.idxMap ++ [some a]⟩ := by
          intro a ha hsub hl1 hl2
          refine ⟨by simp [hinv.map_len], hinv.out_valid, hinv.out_vars, ?_, ?_⟩
          · intro t ht ht'
            by_cases htk : t < k
            · have hget : (acc.idxMap ++ [some a])[t]'(by simp [hinv.map_len]; omega) =
                  acc.idxMap[t]'(hinv.map_len.symm ▸ htk) :=
                List.getElem_append_left (hinv.map_len.symm ▸ htk)
              rw [hget]
              exact hinv.map_spec t htk ht'
            · have hteq : t = k := by omega
              subst hteq
              have hget : (acc.idxMap ++ [some a])[t]'(by simp [hinv.map_len]) = some a := by
                simp [hinv.map_len]
              rw [hget]
              refine ⟨ha, ?_, hl1, hl2⟩
              simpa [hs', ResStep.clause] using hsub
          · intro d
            rw [hfat_step d]
            exact (hinv.fat_bound d).trans (Nat.le_add_right _ _)
        cases hmi : acc.idxMap[i]'hi_map with
        | none =>
            rw [hmi] at hspec_i
            -- `l ∈ C₁`; since `l ∉ C = (C₁ \ {⟨e,1⟩}) ∪ (C₂ \ {⟨e,0⟩})`, we must have `l = ⟨e, 1⟩`.
            have hle1 : l = ⟨e, 1⟩ := by
              by_contra hne
              exact hls (hCeq ▸ Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hspec_i⟩))
            cases hmj : acc.idxMap[j]'hj_map with
            | none =>
                rw [hmj] at hspec_j
                -- Impossible: `l = ⟨e, 1⟩ ≠ ⟨e, 0⟩`, so `l ∈ C₂.erase ⟨e, 0⟩ ⊆ C`.
                have h10 : (1 : ZMod 2) ≠ 0 := by decide
                have hne0 : l ≠ ⟨e, 0⟩ := fun h => h10 (congrArg Lit.val (hle1.symm.trans h))
                exact False.elim (hls (hCeq ▸ Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne0, hspec_j⟩)))
            | some b =>
                rw [hmj] at hspec_j
                obtain ⟨hb, hsub_b, hlb1, hlb2⟩ := hspec_j
                dsimp only
                rw [hgi, hgj, hmi, hmj]
                dsimp only
                have hlneg0 : l.neg = ⟨e, 0⟩ := by rw [hle1]; rfl
                have hsubC : (acc.out[b]'hb).clause ⊆ C.erase l.neg := by
                  intro x hx
                  have hx2 := hsub_b hx
                  have hxne : x ≠ l.neg := (Finset.mem_erase.mp hx2).1
                  have hxC2 : x ∈ C₂ := Finset.mem_of_mem_erase hx2
                  exact Finset.mem_erase.mpr ⟨hxne, hCeq ▸ Finset.mem_union_right _
                    (Finset.mem_erase.mpr ⟨hlneg0 ▸ hxne, hxC2⟩)⟩
                exact reuse_ok b hb hsubC hlb1 hlb2
        | some a =>
            rw [hmi] at hspec_i
            obtain ⟨ha, hsub_a, hla1, hla2⟩ := hspec_i
            cases hmj : acc.idxMap[j]'hj_map with
            | none =>
                rw [hmj] at hspec_j
                have hle0 : l = ⟨e, 0⟩ := by
                  by_contra hne
                  exact hls (hCeq ▸ Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hspec_j⟩))
                dsimp only
                rw [hgi, hgj, hmi, hmj]
                dsimp only
                have hlneg1 : l.neg = ⟨e, 1⟩ := by rw [hle0]; rfl
                have hsubC : (acc.out[a]'ha).clause ⊆ C.erase l.neg := by
                  intro x hx
                  have hx1 := hsub_a hx
                  have hxne : x ≠ l.neg := (Finset.mem_erase.mp hx1).1
                  have hxC1 : x ∈ C₁ := Finset.mem_of_mem_erase hx1
                  exact Finset.mem_erase.mpr ⟨hxne, hCeq ▸ Finset.mem_union_left _
                    (Finset.mem_erase.mpr ⟨hlneg1 ▸ hxne, hxC1⟩)⟩
                exact reuse_ok a ha hsubC hla1 hla2
            | some b =>
                rw [hmj] at hspec_j
                obtain ⟨hb, hsub_b, hlb1, hlb2⟩ := hspec_j
                dsimp only
                rw [hgi, hgj, hmi, hmj]
                dsimp only
                rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]
                dsimp only
                by_cases hpa : (⟨e, 1⟩ : Lit m) ∉ (acc.out[a]'ha).clause
                · simp only [hpa]
                  have hsubC : (acc.out[a]'ha).clause ⊆ C.erase l.neg := by
                    intro x hx
                    have hx1 := hsub_a hx
                    have hxne1 : x ≠ ⟨e, 1⟩ := fun hEq => hpa (hEq ▸ hx)
                    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx1).1,
                      hCeq ▸ Finset.mem_union_left _
                        (Finset.mem_erase.mpr ⟨hxne1, Finset.mem_of_mem_erase hx1⟩)⟩
                  exact reuse_ok a ha hsubC hla1 hla2
                · simp only [hpa, ite_false]
                  by_cases hpb : (⟨e, 0⟩ : Lit m) ∉ (acc.out[b]'hb).clause
                  · simp only [hpb]
                    have hsubC : (acc.out[b]'hb).clause ⊆ C.erase l.neg := by
                      intro x hx
                      have hx2 := hsub_b hx
                      have hxne0 : x ≠ ⟨e, 0⟩ := fun hEq => hpb (hEq ▸ hx)
                      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx2).1,
                        hCeq ▸ Finset.mem_union_right _
                          (Finset.mem_erase.mpr ⟨hxne0, Finset.mem_of_mem_erase hx2⟩)⟩
                    exact reuse_ok b hb hsubC hlb1 hlb2
                  · simp only [hpb, ite_false]
                    push Not at hpa hpb
                    let C' : Clause m := ((acc.out[a]'ha).clause.erase ⟨e, 1⟩) ∪
                      ((acc.out[b]'hb).clause.erase ⟨e, 0⟩)
                    have hC'sub : C' ⊆ C.erase l.neg := by
                      intro x hx
                      rcases Finset.mem_union.mp hx with hx1 | hx2
                      · have hxne1 := (Finset.mem_erase.mp hx1).1
                        have hxa := hsub_a (Finset.mem_of_mem_erase hx1)
                        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxa).1,
                          hCeq ▸ Finset.mem_union_left _
                            (Finset.mem_erase.mpr ⟨hxne1, Finset.mem_of_mem_erase hxa⟩)⟩
                      · have hxne0 := (Finset.mem_erase.mp hx2).1
                        have hxb := hsub_b (Finset.mem_of_mem_erase hx2)
                        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxb).1,
                          hCeq ▸ Finset.mem_union_right _
                            (Finset.mem_erase.mpr ⟨hxne0, Finset.mem_of_mem_erase hxb⟩)⟩
                    have hlnot' : l ∉ C' := fun h => by
                      rcases Finset.mem_union.mp h with h1 | h2
                      · exact hla1 (Finset.mem_of_mem_erase h1)
                      · exact hlb1 (Finset.mem_of_mem_erase h2)
                    have hlnegnot' : l.neg ∉ C' := fun h =>
                      (Finset.mem_erase.mp (hC'sub h)).1 rfl
                    refine ⟨by simp [hinv.map_len], ?_, ?_, ?_, ?_⟩
                    · intro p hp
                      by_cases hpl : p < acc.out.length
                      · exact resStepValid_append hpl (hinv.out_valid p hpl)
                      · have hpeq : p = acc.out.length := by
                          simp only [List.length_append, List.length_singleton] at hp; omega
                        subst hpeq
                        unfold ResStepValid
                        simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
                          List.getElem_cons_zero]
                        refine ⟨ha, hb, ?_, ?_, ?_⟩
                        · simpa [List.getElem_append_left ha] using hpa
                        · simpa [List.getElem_append_left hb] using hpb
                        · simp [List.getElem_append_left ha, List.getElem_append_left hb]
                    · intro x hx
                      rcases List.mem_append.mp hx with hx1 | hx2
                      · exact hinv.out_vars x hx1
                      · rw [List.mem_singleton.mp hx2]
                        exact clauseVarsIn_of_subset_no_l hCvars hC'sub hlnot'
                    · intro t ht ht'
                      by_cases htk : t < k
                      · have hget : (acc.idxMap ++ [some acc.out.length])[t]'(by simp [hinv.map_len]; omega) =
                            acc.idxMap[t]'(hinv.map_len.symm ▸ htk) :=
                          List.getElem_append_left (hinv.map_len.symm ▸ htk)
                        rw [hget]
                        have hspec := hinv.map_spec t htk ht'
                        cases hm : acc.idxMap[t]'(hinv.map_len.symm ▸ htk) with
                        | none => rw [hm] at hspec; exact hspec
                        | some p =>
                            rw [hm] at hspec
                            obtain ⟨hp, hsub, hl1, hl2⟩ := hspec
                            refine ⟨Nat.lt_trans hp (by simp), ?_, ?_, ?_⟩
                            · simpa [List.getElem_append_left hp] using hsub
                            · simpa [List.getElem_append_left hp] using hl1
                            · simpa [List.getElem_append_left hp] using hl2
                      · have hteq : t = k := by omega
                        subst hteq
                        have hget : (acc.idxMap ++ [some acc.out.length])[t]'(by simp [hinv.map_len]) =
                            some acc.out.length := by simp [hinv.map_len]
                        rw [hget]
                        refine ⟨by simp, ?_, ?_, ?_⟩
                        · rw [List.getElem_append_right (le_refl _)]
                          simp only [Nat.sub_self, List.getElem_cons_zero, ResStep.clause, hs']
                          exact hC'sub
                        · rw [List.getElem_append_right (le_refl _)]
                          simp only [Nat.sub_self, List.getElem_cons_zero, ResStep.clause]
                          exact hlnot'
                        · rw [List.getElem_append_right (le_refl _)]
                          simp only [Nat.sub_self, List.getElem_cons_zero, ResStep.clause]
                          exact hlnegnot'
                    · intro d
                      rw [fatCount_append_singleton, hfat_step d]
                      have hw : C'.width ≤ s.clause.width := by
                        rw [hCe]
                        exact (Finset.card_le_card hC'sub).trans Finset.card_erase_le
                      have hstep_le : (if d < C'.width then 1 else 0) ≤
                          (if d < s.clause.width ∧ l ∉ s.clause then 1 else 0) := by
                        by_cases h1 : d < C'.width
                        · have h2 : d < s.clause.width ∧ l ∉ s.clause :=
                            ⟨lt_of_lt_of_le h1 hw, by rwa [hCe]⟩
                          simp [h1, h2]
                        · simp [h1]
                      have hfb := hinv.fat_bound d
                      change fatCount acc.out d + (if d < C'.width then 1 else 0) ≤ _
                      omega

/-- **Pure DAG Resolution Restriction Theorem:**
Restricting a `ResProof F` (using variables in `S`) by setting literal `l` to true produces a valid
`ResProof (restrictCNF l F)` using only variables in `S.erase l.var`, whose fat-clause count for
every threshold `d` drops by at least `litFatHits π.steps d l`. -/
theorem restrictResProof_exists {m : ℕ} {S : Finset (Fin m)} {F : CNF m} (l : Lit m)
    (π : ResProof F) (hvars : StepsVarsIn S π.steps) :
    ∃ π' : ResProof (restrictCNF l F),
      StepsVarsIn (S.erase l.var) π'.steps ∧
      ∀ d : ℕ, fatCount π'.steps d + litFatHits π.steps d l ≤ fatCount π.steps d := by
  have hloop : ∀ k (hk : k ≤ π.steps.length),
      ∃ acc : RestrictAcc m, RestrictInv S F l π.steps k acc := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨⟨[], []⟩,
          ⟨rfl, (fun p hp => by simp at hp), (fun s hs => nomatch hs),
            (fun t ht => by omega), (fun d => by simp [fatCount])⟩⟩
    | succ k ih =>
        intro hk
        obtain ⟨acc, hinv⟩ := ih (Nat.le_of_succ_le hk)
        exact ⟨restrictOneStep l acc (π.steps[k]'(Nat.lt_of_succ_le hk)),
          restrictOneStep_preserves l π.valid hvars (Nat.lt_of_succ_le hk) hinv⟩
  obtain ⟨acc, hinv⟩ := hloop π.steps.length (le_refl _)
  have hlen : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_idx : π.steps.length - 1 < π.steps.length := Nat.sub_lt hlen (by omega)
  have hlast_spec := hinv.map_spec (π.steps.length - 1) hlast_idx hlast_idx
  have hlast_empty : (π.steps[π.steps.length - 1]'hlast_idx).clause = ∅ := by
    rw [← List.getLast_eq_getElem π.nonempty]; exact π.refutes
  cases hm : acc.idxMap[π.steps.length - 1]'(hinv.map_len.symm ▸ hlast_idx) with
  | none =>
      rw [hm, hlast_empty] at hlast_spec
      exact absurd hlast_spec (Finset.notMem_empty l)
  | some p =>
      rw [hm, hlast_empty] at hlast_spec
      obtain ⟨hp, hsub, _, _⟩ := hlast_spec
      have hout_empty : (acc.out[p]'hp).clause = ∅ := by
        have : (acc.out[p]'hp).clause ⊆ (∅ : Clause m) := by simpa using hsub
        exact Finset.subset_empty.mp this
      let steps' := acc.out.take (p + 1)
      have hlen' : steps'.length = p + 1 := List.length_take_of_le (Nat.succ_le_of_lt hp)
      have hne' : steps' ≠ [] := by
        intro h; rw [h] at hlen'; simp at hlen'
      have hvalid' : ∀ k (hk : k < steps'.length), ResStepValid (restrictCNF l F) steps' k hk := by
        intro k hk
        have hk_out : k < acc.out.length := by omega
        have hv := hinv.out_valid k hk_out
        unfold ResStepValid at hv ⊢
        rw [List.getElem_take]
        cases hsk : acc.out[k]'hk_out with
        | axiom_ C => rw [hsk] at hv; exact hv
        | resolve i j e C =>
            rw [hsk] at hv
            obtain ⟨hi, hj, h1, h2, hC⟩ := hv
            refine ⟨hi, hj, ?_, ?_, ?_⟩
            · simpa only [steps', List.getElem_take] using h1
            · simpa only [steps', List.getElem_take] using h2
            · simpa only [steps', List.getElem_take] using hC
      have href' : (steps'.getLast hne').clause = ∅ := by
        rw [List.getLast_eq_getElem hne']
        have hidx : steps'.length - 1 = p := by omega
        simp only [steps', hidx, List.getElem_take]
        exact hout_empty
      refine ⟨⟨⟨steps', hne', hvalid'⟩, href'⟩, ?_, ?_⟩
      · intro s hs
        exact hinv.out_vars s (List.mem_of_mem_take hs)
      · intro d
        have htake_fat : fatCount steps' d ≤ fatCount acc.out d := by
          have hsplit : acc.out = steps' ++ acc.out.drop (p + 1) :=
            (List.take_append_drop (p + 1) acc.out).symm
          conv_rhs => rw [hsplit]
          simp [fatCount]
        have hpart_gen : ∀ xs : List (ResStep m),
            (xs.filter fun s => decide (d < s.clause.width ∧ l ∉ s.clause)).length +
              litFatHits xs d l = fatCount xs d := by
          intro xs
          unfold litFatHits fatCount
          induction xs with
          | nil => simp
          | cons s rest ih =>
              rw [List.filter_cons, List.filter_cons, List.filter_cons]
              by_cases hw : d < s.clause.width
              · by_cases hl : l ∈ s.clause
                · have h1 : decide (d < s.clause.width ∧ l ∉ s.clause) = false :=
                    decide_eq_false fun h => h.2 hl
                  have h2 : decide (d < s.clause.width ∧ l ∈ s.clause) = true :=
                    decide_eq_true ⟨hw, hl⟩
                  have h3 : decide (d < s.clause.width) = true := decide_eq_true hw
                  rw [h1, h2, h3]
                  simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
                  omega
                · have h1 : decide (d < s.clause.width ∧ l ∉ s.clause) = true :=
                    decide_eq_true ⟨hw, hl⟩
                  have h2 : decide (d < s.clause.width ∧ l ∈ s.clause) = false :=
                    decide_eq_false fun h => hl h.2
                  have h3 : decide (d < s.clause.width) = true := decide_eq_true hw
                  rw [h1, h2, h3]
                  simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
                  omega
              · have h1 : decide (d < s.clause.width ∧ l ∉ s.clause) = false :=
                  decide_eq_false fun h => hw h.1
                have h2 : decide (d < s.clause.width ∧ l ∈ s.clause) = false :=
                  decide_eq_false fun h => hw h.1
                have h3 : decide (d < s.clause.width) = false := decide_eq_false hw
                rw [h1, h2, h3]
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact ih
        have hpart := hpart_gen π.steps
        have hfb := hinv.fat_bound d
        rw [List.take_length] at hfb
        change fatCount steps' d + litFatHits π.steps d l ≤ fatCount π.steps d
        omega

/-- **Pure DAG Resolution Lifting Lemma:**
A `ResProof (restrictCNF l F)` using variables outside `l.var` lifts to a `ResDeriv F` ending in
either `∅` or `{l.neg}`, increasing clause width by at most `1`. -/
theorem liftResProof_exists {m : ℕ} {S : Finset (Fin m)} {F : CNF m} (l : Lit m)
    (π' : ResProof (restrictCNF l F)) (hvars : StepsVarsIn (S.erase l.var) π'.steps) :
    ∃ d : ResDeriv F,
      (d.conclusion = ∅ ∨ d.conclusion = {l.neg}) ∧
      d.width ≤ π'.width + 1 := by
  classical
  have hbuild : ∀ k (hk : k ≤ π'.steps.length),
      ∃ (out : List (ResStep m)) (hlen : out.length = k),
        (∀ p (hp : p < out.length), ResStepValid F out p hp) ∧
        (∀ p (hp : p < k),
          let C' := (π'.steps[p]'(Nat.lt_of_lt_of_le hp hk)).clause
          let C := (out[p]'(hlen.symm ▸ hp)).clause
          C = C' ∨ C = insert l.neg C') := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨[], rfl, fun p hp => by simp at hp, fun p hp => by omega⟩
    | succ k ih =>
        intro hk
        have hklt : k < π'.steps.length := Nat.lt_of_succ_le hk
        obtain ⟨out, hlen, hval, hspec⟩ := ih (Nat.le_of_succ_le hk)
        have hv := π'.valid k hklt
        unfold ResStepValid at hv
        cases hsk : π'.steps[k]'hklt with
        | axiom_ C' =>
            rw [hsk] at hv
            obtain ⟨A, hAF, _, hAer⟩ := mem_restrictCNF_iff.mp hv
            have hArel : A = C' ∨ A = insert l.neg C' := by
              by_cases hmem : l.neg ∈ A
              · right; rw [← hAer, Finset.insert_erase hmem]
              · left; rw [← hAer, Finset.erase_eq_of_notMem hmem]
            refine ⟨out ++ [.axiom_ A], by simp [hlen], ?_, ?_⟩
            · intro p hp
              by_cases hpk : p < out.length
              · exact resStepValid_append hpk (hval p hpk)
              · have hpeq : p = out.length := by simp at hp; omega
                subst hpeq
                unfold ResStepValid
                simp [hAF]
            · intro p hp
              by_cases hpk : p < k
              · simpa [List.getElem_append_left (hlen.symm ▸ hpk)] using hspec p hpk
              · have hpeq : p = k := by omega
                subst hpeq
                simpa [hlen, hsk, ResStep.clause] using hArel
        | resolve i j e C' =>
            rw [hsk] at hv
            obtain ⟨hi, hj, hp1, hp0, hC'eq⟩ := hv
            have hi_out : i < out.length := by omega
            have hj_out : j < out.length := by omega
            have hsi := hspec i hi
            have hsj := hspec j hj
            -- `e ≠ l.var` because `⟨e, 1⟩ ∈ C₁'` and `C₁'.vars ⊆ S.erase l.var`.
            have he_ne : e ≠ l.var := by
              have hC1vars := hvars (π'.steps[i]'(Nat.lt_trans hi hklt)) (List.getElem_mem _)
              have hemem : e ∈ (π'.steps[i]'(Nat.lt_trans hi hklt)).clause.vars :=
                Finset.mem_image.mpr ⟨⟨e, 1⟩, hp1, rfl⟩
              exact (Finset.mem_erase.mp (hC1vars hemem)).1
            have hp1_ne : (⟨e, 1⟩ : Lit m) ≠ l.neg := fun h => he_ne (congrArg Lit.var h)
            have hp0_ne : (⟨e, 0⟩ : Lit m) ≠ l.neg := fun h => he_ne (congrArg Lit.var h)
            have hp1_out : (⟨e, 1⟩ : Lit m) ∈ (out[i]'hi_out).clause := by
              rcases hsi with h1 | h1 <;> rw [h1]
              · exact hp1
              · exact Finset.mem_insert_of_mem hp1
            have hp0_out : (⟨e, 0⟩ : Lit m) ∈ (out[j]'hj_out).clause := by
              rcases hsj with h2 | h2 <;> rw [h2]
              · exact hp0
              · exact Finset.mem_insert_of_mem hp0
            let Cnew := ((out[i]'hi_out).clause.erase ⟨e, 1⟩) ∪
              ((out[j]'hj_out).clause.erase ⟨e, 0⟩)
            have hrel : Cnew = C' ∨ Cnew = insert l.neg C' := by
              rcases hsi with h1 | h1 <;> rcases hsj with h2 | h2
              · left; simp [Cnew, h1, h2, hC'eq]
              · right
                ext x
                simp only [Cnew, h1, h2, hC'eq, Finset.mem_union, Finset.mem_erase,
                  Finset.mem_insert]
                constructor
                · rintro (⟨h1a, h1b⟩ | ⟨h2a, rfl | h2b⟩)
                  · exact Or.inr (Or.inl ⟨h1a, h1b⟩)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr ⟨h2a, h2b⟩)
                · rintro (rfl | (⟨h1a, h1b⟩ | ⟨h2a, h2b⟩))
                  · exact Or.inr ⟨hp0_ne.symm, Or.inl rfl⟩
                  · exact Or.inl ⟨h1a, h1b⟩
                  · exact Or.inr ⟨h2a, Or.inr h2b⟩
              · right
                ext x
                simp only [Cnew, h1, h2, hC'eq, Finset.mem_union, Finset.mem_erase,
                  Finset.mem_insert]
                constructor
                · rintro (⟨h1a, rfl | h1b⟩ | ⟨h2a, h2b⟩)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl ⟨h1a, h1b⟩)
                  · exact Or.inr (Or.inr ⟨h2a, h2b⟩)
                · rintro (rfl | (⟨h1a, h1b⟩ | ⟨h2a, h2b⟩))
                  · exact Or.inl ⟨hp1_ne.symm, Or.inl rfl⟩
                  · exact Or.inl ⟨h1a, Or.inr h1b⟩
                  · exact Or.inr ⟨h2a, h2b⟩
              · right
                ext x
                simp only [Cnew, h1, h2, hC'eq, Finset.mem_union, Finset.mem_erase,
                  Finset.mem_insert]
                constructor
                · rintro (⟨h1a, rfl | h1b⟩ | ⟨h2a, rfl | h2b⟩)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl ⟨h1a, h1b⟩)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr ⟨h2a, h2b⟩)
                · rintro (rfl | (⟨h1a, h1b⟩ | ⟨h2a, h2b⟩))
                  · exact Or.inl ⟨hp1_ne.symm, Or.inl rfl⟩
                  · exact Or.inl ⟨h1a, Or.inr h1b⟩
                  · exact Or.inr ⟨h2a, Or.inr h2b⟩
            refine ⟨out ++ [.resolve i j e Cnew], by simp [hlen], ?_, ?_⟩
            · intro p hp
              by_cases hpk : p < out.length
              · exact resStepValid_append hpk (hval p hpk)
              · have hpeq : p = out.length := by simp at hp; omega
                subst hpeq
                unfold ResStepValid
                simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
                  List.getElem_cons_zero]
                refine ⟨hi_out, hj_out, ?_, ?_, ?_⟩
                · simpa [List.getElem_append_left hi_out] using hp1_out
                · simpa [List.getElem_append_left hj_out] using hp0_out
                · simp [Cnew, List.getElem_append_left hi_out, List.getElem_append_left hj_out]
            · intro p hp
              by_cases hpk : p < k
              · simpa [List.getElem_append_left (hlen.symm ▸ hpk)] using hspec p hpk
              · have hpeq : p = k := by omega
                subst hpeq
                simpa [hlen, hsk, ResStep.clause] using hrel
  obtain ⟨out, hlen, hval, hspec⟩ := hbuild π'.steps.length (le_refl _)
  have hne : out ≠ [] := by
    intro h; rw [h] at hlen; exact π'.nonempty (List.eq_nil_of_length_eq_zero hlen.symm)
  let d : ResDeriv F := ⟨out, hne, hval⟩
  refine ⟨d, ?_, ?_⟩
  · have hpos : 0 < π'.steps.length := List.length_pos_of_ne_nil π'.nonempty
    have hidx : π'.steps.length - 1 < π'.steps.length := Nat.sub_lt hpos (by omega)
    have hlast := hspec (π'.steps.length - 1) hidx
    have hconc : d.conclusion = (out[π'.steps.length - 1]'(by omega)).clause := by
      dsimp only [ResDeriv.conclusion, d]
      rw [List.getLast_eq_getElem hne]
      simp [hlen]
    have href : (π'.steps[π'.steps.length - 1]'hidx).clause = ∅ := by
      rw [← List.getLast_eq_getElem π'.nonempty]; exact π'.refutes
    rw [hconc]
    rw [href] at hlast
    simpa using hlast
  · apply stepsWidth_le_of_all
    intro s hs
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hs
    have hsp := hspec p (hlen ▸ hp)
    have hpw := π'.step_width_le (hlen ▸ hp)
    rcases hsp with h1 | h1
    · rw [h1]; omega
    · rw [h1]
      have hcard : (insert l.neg (π'.steps[p]'(hlen ▸ hp)).clause).width ≤
          (π'.steps[p]'(hlen ▸ hp)).clause.width + 1 := Finset.card_insert_le _ _
      omega

/-- **Pure DAG Resolution Stitching Lemma:**
Combining a `ResDeriv F` concluding `{l.neg}` with a `ResProof (restrictCNF l.neg F)` yields a
`ResProof F` of width at most `max d.width (max π₂.width w₀)` (where `w₀` bounds the clause width
of `F`). -/
theorem stitchResProof_exists {m : ℕ} {F : CNF m} {w₀ : ℕ}
    (hF : ∀ C ∈ F, C.width ≤ w₀) (l : Lit m)
    (d : ResDeriv F) (hd : d.conclusion = {l.neg})
    (π₂ : ResProof (restrictCNF l.neg F)) :
    ∃ π : ResProof F, π.width ≤ max d.width (max π₂.width w₀) := by
  classical
  let W := max d.width (max π₂.width w₀)
  have hd_pos : 0 < d.steps.length := List.length_pos_of_ne_nil d.nonempty
  let idxNeg := d.steps.length - 1
  have hidxNeg_lt : idxNeg < d.steps.length := Nat.sub_lt hd_pos (by omega)
  have hidxNeg_eq : (d.steps[idxNeg]'hidxNeg_lt).clause = {l.neg} := by
    rw [← List.getLast_eq_getElem d.nonempty]; exact hd
  have hbuild : ∀ k (hk : k ≤ π₂.steps.length),
      ∃ (out : List (ResStep m)) (idxMap : List ℕ)
        (hlen_d : d.steps.length ≤ out.length) (hmlen : idxMap.length = k),
        (out[idxNeg]'(Nat.lt_of_lt_of_le hidxNeg_lt hlen_d)).clause = {l.neg} ∧
        (∀ p (hp : p < out.length), ResStepValid F out p hp) ∧
        stepsWidth out ≤ W ∧
        (∀ t (ht : t < k),
          ∃ hp : idxMap[t]'(hmlen.symm ▸ ht) < out.length,
            (out[idxMap[t]'(hmlen.symm ▸ ht)]'hp).clause =
              (π₂.steps[t]'(Nat.lt_of_lt_of_le ht hk)).clause) := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨d.steps, [], le_refl _, rfl, hidxNeg_eq, d.valid, ?_, fun t ht => by omega⟩
        exact Nat.le_max_left _ _
    | succ k ih =>
        intro hk
        have hklt : k < π₂.steps.length := Nat.lt_of_succ_le hk
        obtain ⟨out, idxMap, hlen_d, hmlen, hneg_eq, hval, hwid, hspec⟩ :=
          ih (Nat.le_of_succ_le hk)
        have hidxNeg_out : idxNeg < out.length := Nat.lt_of_lt_of_le hidxNeg_lt hlen_d
        have hv := π₂.valid k hklt
        unfold ResStepValid at hv
        cases hsk : π₂.steps[k]'hklt with
        | axiom_ C' =>
            rw [hsk] at hv
            obtain ⟨A, hAF, hnegnot, hAer⟩ := mem_restrictCNF_iff.mp hv
            rw [Lit.neg_neg] at hAer
            have hAw : A.width ≤ W :=
              (hF A hAF).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
            have hC'w : C'.width ≤ W := by
              have h1 := π₂.step_width_le hklt
              rw [hsk] at h1
              exact h1.trans ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
            by_cases hlA : l ∈ A
            · -- Emit axiom `A` at `a = out.length`, then resolve `A` with `{l.neg}` on `l.var`.
              let a := out.length
              let out1 := out ++ [.axiom_ A]
              have hval1 : ∀ p (hp : p < out1.length), ResStepValid F out1 p hp := by
                intro p hp
                by_cases hp0 : p < out.length
                · exact resStepValid_append hp0 (hval p hp0)
                · have hpeq : p = out.length := by simp [out1] at hp; omega
                  subst hpeq
                  unfold ResStepValid; simp [out1, hAF]
              have hstep_res : ∃ s : ResStep m,
                  s.clause = C' ∧
                  ResStepValid F (out1 ++ [s]) out1.length (by simp) := by
                rcases zmod2_eq_zero_or_one l.val with hl0 | hl1
                · -- `l = ⟨l.var, 0⟩ ∈ A`, `l.neg = ⟨l.var, 1⟩ ∈ {l.neg}`
                  have hl_eq : l = ⟨l.var, 0⟩ := by cases l; simp at hl0; simp [hl0]
                  have hlneg_eq : l.neg = ⟨l.var, 1⟩ := by rw [hl_eq]; rfl
                  refine ⟨.resolve idxNeg a l.var C', rfl, ?_⟩
                  unfold ResStepValid
                  simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
                    List.getElem_cons_zero]
                  have hi1 : idxNeg < out1.length := Nat.lt_trans hidxNeg_out (by simp [out1])
                  have ha1 : a < out1.length := by simp [out1, a]
                  refine ⟨hi1, ha1, ?_, ?_, ?_⟩
                  · rw [List.getElem_append_left hi1, List.getElem_append_left hidxNeg_out,
                      hneg_eq, ← hlneg_eq]
                    exact Finset.mem_singleton_self _
                  · rw [List.getElem_append_left ha1]
                    simp [out1, a, ResStep.clause, ← hl_eq, hlA]
                  · rw [List.getElem_append_left hi1, List.getElem_append_left hidxNeg_out,
                      hneg_eq, List.getElem_append_left ha1]
                    simp [out1, a, ResStep.clause, ← hlneg_eq, ← hl_eq, hAer]
                · -- `l = ⟨l.var, 1⟩ ∈ A`, `l.neg = ⟨l.var, 0⟩ ∈ {l.neg}`
                  have hl_eq : l = ⟨l.var, 1⟩ := by cases l; simp at hl1; simp [hl1]
                  have hlneg_eq : l.neg = ⟨l.var, 0⟩ := by rw [hl_eq]; rfl
                  refine ⟨.resolve a idxNeg l.var C', rfl, ?_⟩
                  unfold ResStepValid
                  simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
                    List.getElem_cons_zero]
                  have hi1 : idxNeg < out1.length := Nat.lt_trans hidxNeg_out (by simp [out1])
                  have ha1 : a < out1.length := by simp [out1, a]
                  refine ⟨ha1, hi1, ?_, ?_, ?_⟩
                  · rw [List.getElem_append_left ha1]
                    simp [out1, a, ResStep.clause, ← hl_eq, hlA]
                  · rw [List.getElem_append_left hi1, List.getElem_append_left hidxNeg_out,
                      hneg_eq, ← hlneg_eq]
                    exact Finset.mem_singleton_self _
                  · rw [List.getElem_append_left hi1, List.getElem_append_left hidxNeg_out,
                      hneg_eq, List.getElem_append_left ha1]
                    simp [out1, a, ResStep.clause, ← hlneg_eq, ← hl_eq, hAer]
              obtain ⟨sres, hsres_c, hsres_v⟩ := hstep_res
              let out2 := out1 ++ [sres]
              refine ⟨out2, idxMap ++ [out1.length], by simp [out2, out1]; omega,
                by simp [hmlen], ?_, ?_, ?_, ?_⟩
              · rw [List.getElem_append_left (Nat.lt_trans hidxNeg_out (by simp [out1])),
                  List.getElem_append_left hidxNeg_out]
                exact hneg_eq
              · intro p hp
                by_cases hp1 : p < out1.length
                · exact resStepValid_append hp1 (hval1 p hp1)
                · have hpeq : p = out1.length := by simp [out2] at hp; omega
                  subst hpeq; exact hsres_v
              · apply stepsWidth_le_of_all
                intro x hx
                rcases List.mem_append.mp hx with hx1 | hx2
                · rcases List.mem_append.mp hx1 with hx0 | hxA
                  · exact (clause_width_le_stepsWidth hx0).trans hwid
                  · rw [List.mem_singleton.mp hxA]; exact hAw
                · rw [List.mem_singleton.mp hx2, hsres_c]; exact hC'w
              · intro t ht
                by_cases htk : t < k
                · have hget : (idxMap ++ [out1.length])[t]'(by simp [hmlen]; omega) =
                      idxMap[t]'(hmlen.symm ▸ htk) :=
                    List.getElem_append_left (hmlen.symm ▸ htk)
                  obtain ⟨hp, hpeq⟩ := hspec t htk
                  refine ⟨by rw [hget]; simp [out2, out1]; omega, ?_⟩
                  simp only [hget, out2, out1]
                  rw [List.getElem_append_left (Nat.lt_trans hp (by simp)),
                    List.getElem_append_left hp]
                  exact hpeq
                · have hteq : t = k := by omega
                  subst hteq
                  have hget : (idxMap ++ [out1.length])[t]'(by simp [hmlen]) = out1.length := by
                    simp [hmlen]
                  refine ⟨by simp [out2, hget], ?_⟩
                  simp only [hget, out2, List.getElem_append_right (le_refl _), Nat.sub_self,
                    List.getElem_cons_zero, hsk]
                  exact hsres_c
            · -- `l ∉ A`, so `A = C'` directly!
              have hAC' : A = C' := by rw [← hAer, Finset.erase_eq_of_notMem hlA]
              let out1 := out ++ [.axiom_ C']
              refine ⟨out1, idxMap ++ [out.length], by simp [out1]; omega,
                by simp [hmlen], ?_, ?_, ?_, ?_⟩
              · rw [List.getElem_append_left hidxNeg_out]; exact hneg_eq
              · intro p hp
                by_cases hp0 : p < out.length
                · exact resStepValid_append hp0 (hval p hp0)
                · have hpeq : p = out.length := by simp [out1] at hp; omega
                  subst hpeq
                  unfold ResStepValid; simp [out1, ← hAC', hAF]
              · apply stepsWidth_le_of_all
                intro x hx
                rcases List.mem_append.mp hx with hx0 | hx1
                · exact (clause_width_le_stepsWidth hx0).trans hwid
                · rw [List.mem_singleton.mp hx1]; exact hC'w
              · intro t ht
                by_cases htk : t < k
                · have hget : (idxMap ++ [out.length])[t]'(by simp [hmlen]; omega) =
                      idxMap[t]'(hmlen.symm ▸ htk) :=
                    List.getElem_append_left (hmlen.symm ▸ htk)
                  obtain ⟨hp, hpeq⟩ := hspec t htk
                  refine ⟨by rw [hget]; simp [out1]; omega, ?_⟩
                  simp only [hget, out1, List.getElem_append_left hp]
                  exact hpeq
                · have hteq : t = k := by omega
                  subst hteq
                  have hget : (idxMap ++ [out.length])[t]'(by simp [hmlen]) = out.length := by
                    simp [hmlen]
                  refine ⟨by simp [out1, hget], ?_⟩
                  simp [hget, out1, hsk, ResStep.clause]
        | resolve i j e C' =>
            rw [hsk] at hv
            obtain ⟨hi, hj, hp1, hp0, hC'eq⟩ := hv
            obtain ⟨hpi, heqi⟩ := hspec i hi
            obtain ⟨hpj, heqj⟩ := hspec j hj
            have hC'w : C'.width ≤ W := by
              have h1 := π₂.step_width_le hklt
              rw [hsk] at h1
              exact h1.trans ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
            let snew : ResStep m :=
              .resolve (idxMap[i]'(by omega)) (idxMap[j]'(by omega)) e C'
            let out1 := out ++ [snew]
            refine ⟨out1, idxMap ++ [out.length], by simp [out1]; omega,
              by simp [hmlen], ?_, ?_, ?_, ?_⟩
            · rw [List.getElem_append_left hidxNeg_out]; exact hneg_eq
            · intro p hp
              by_cases hp0' : p < out.length
              · exact resStepValid_append hp0' (hval p hp0')
              · have hpeq : p = out.length := by simp [out1] at hp; omega
                subst hpeq
                unfold ResStepValid
                simp only [out1, List.getElem_append_right (le_refl _), Nat.sub_self,
                  List.getElem_cons_zero, snew]
                refine ⟨hpi, hpj, ?_, ?_, ?_⟩
                · rw [List.getElem_append_left hpi, heqi]; exact hp1
                · rw [List.getElem_append_left hpj, heqj]; exact hp0
                · rw [List.getElem_append_left hpi, List.getElem_append_left hpj, heqi, heqj]
                  exact hC'eq
            · apply stepsWidth_le_of_all
              intro x hx
              rcases List.mem_append.mp hx with hx0 | hx1
              · exact (clause_width_le_stepsWidth hx0).trans hwid
              · rw [List.mem_singleton.mp hx1]; exact hC'w
            · intro t ht
              by_cases htk : t < k
              · have hget : (idxMap ++ [out.length])[t]'(by simp [hmlen]; omega) =
                    idxMap[t]'(hmlen.symm ▸ htk) :=
                  List.getElem_append_left (hmlen.symm ▸ htk)
                obtain ⟨hp, hpeq⟩ := hspec t htk
                refine ⟨by rw [hget]; simp [out1]; omega, ?_⟩
                simp only [hget, out1, List.getElem_append_left hp]
                exact hpeq
              · have hteq : t = k := by omega
                subst hteq
                have hget : (idxMap ++ [out.length])[t]'(by simp [hmlen]) = out.length := by
                  simp [hmlen]
                refine ⟨by simp [out1, hget], ?_⟩
                simp [hget, out1, snew, hsk, ResStep.clause]
  obtain ⟨out, idxMap, hlen_d, hmlen, _, hval, hwid, hspec⟩ :=
    hbuild π₂.steps.length (le_refl _)
  have hpos₂ : 0 < π₂.steps.length := List.length_pos_of_ne_nil π₂.nonempty
  have hlast₂ : π₂.steps.length - 1 < π₂.steps.length := Nat.sub_lt hpos₂ (by omega)
  obtain ⟨hp, hpeq⟩ := hspec (π₂.steps.length - 1) hlast₂
  have href_p : (out[idxMap[π₂.steps.length - 1]'(by omega)]'hp).clause = ∅ := by
    rw [hpeq, ← List.getLast_eq_getElem π₂.nonempty]; exact π₂.refutes
  let p := idxMap[π₂.steps.length - 1]'(by omega)
  let steps' := out.take (p + 1)
  have hlen' : steps'.length = p + 1 := List.length_take_of_le (Nat.succ_le_of_lt hp)
  have hne' : steps' ≠ [] := by
    intro h; rw [h] at hlen'; simp at hlen'
  have hval' : ∀ k (hk : k < steps'.length), ResStepValid F steps' k hk := by
    intro k hk
    have hk_out : k < out.length := by omega
    have hv := hval k hk_out
    unfold ResStepValid at hv ⊢
    rw [List.getElem_take]
    cases hsk : out[k]'hk_out with
    | axiom_ C => rw [hsk] at hv; exact hv
    | resolve i j e C =>
        rw [hsk] at hv
        obtain ⟨hi, hj, h1, h2, hC⟩ := hv
        refine ⟨hi, hj, ?_, ?_, ?_⟩
        · simpa only [steps', List.getElem_take] using h1
        · simpa only [steps', List.getElem_take] using h2
        · simpa only [steps', List.getElem_take] using hC
  have href' : (steps'.getLast hne').clause = ∅ := by
    rw [List.getLast_eq_getElem hne']
    have hidx : steps'.length - 1 = p := by omega
    simp only [steps', hidx, List.getElem_take]
    exact href_p
  refine ⟨⟨⟨steps', hne', hval'⟩, href'⟩, ?_⟩
  apply stepsWidth_le_of_all
  intro s hs
  exact (clause_width_le_stepsWidth (List.mem_of_mem_take hs)).trans hwid

/-- **Pigeonhole Most-Frequent-Literal Lemma:**
If `fatCount steps d ≥ 1` and every step uses variables in `S`, then there exists a literal `l`
with `l.var ∈ S` appearing in at least `d * fatCount steps d / (2 * S.card)` fat clauses
(written division-free as `d * fatCount steps d ≤ 2 * S.card * litFatHits steps d l`). -/
theorem exists_frequent_lit_in_fat {m : ℕ} {S : Finset (Fin m)} {steps : List (ResStep m)}
    {d : ℕ} (hvars : StepsVarsIn S steps) (hpos : 0 < fatCount steps d) :
    ∃ l : Lit m, l.var ∈ S ∧ d * fatCount steps d ≤ 2 * S.card * litFatHits steps d l := by
  let L : Finset (Lit m) := Finset.univ.filter fun l => l.var ∈ S
  have hLcard : L.card = 2 * S.card := by
    let e : (S × ZMod 2) ≃ {l : Lit m // l.var ∈ S} :=
      { toFun := fun p => ⟨⟨p.1.1, p.2⟩, p.1.2⟩
        invFun := fun l => (⟨l.1.var, l.2⟩, l.1.val)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    have h1 : L.card = Fintype.card {l : Lit m // l.var ∈ S} := by
      simp [L, Fintype.card_subtype]
    rw [h1, ← Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe, ZMod.card, mul_comm]
  have hSpos : 0 < S.card := by
    have hmem : ∃ s ∈ steps.filter (fun s => decide (d < s.clause.width)), True := by
      cases h : steps.filter (fun s => decide (d < s.clause.width)) with
      | nil => simp [fatCount, h] at hpos
      | cons s _ => exact ⟨s, List.mem_cons_self, trivial⟩
    obtain ⟨s, hs, _⟩ := hmem
    have hsm := List.mem_filter.mp hs
    have hw : 0 < s.clause.width := by
      have : d < s.clause.width := of_decide_eq_true hsm.2
      omega
    obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp hw
    have hv₀ : l₀.var ∈ S := hvars s hsm.1 (Finset.mem_image.mpr ⟨l₀, hl₀, rfl⟩)
    exact Finset.card_pos.mpr ⟨l₀.var, hv₀⟩
  have hLne : L.Nonempty := Finset.card_pos.mp (by omega)
  -- Double count literal occurrences across all fat steps.
  have hdouble :
      ∑ l ∈ L, litFatHits steps d l =
        ((steps.filter fun s => decide (d < s.clause.width)).map fun s => s.clause.width).sum := by
    have hgen : ∀ xs : List (ResStep m), StepsVarsIn S xs →
        ∑ l ∈ L, litFatHits xs d l =
          ((xs.filter fun s => decide (d < s.clause.width)).map fun s => s.clause.width).sum := by
      intro xs
      induction xs with
      | nil => intro _; simp [litFatHits]
      | cons s rest ih =>
          intro hxv
          have ih' := ih fun x hx => hxv x (List.mem_cons_of_mem s hx)
          have hsubL : s.clause ⊆ L := by
            intro l hl
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hxv s List.mem_cons_self (Finset.mem_image.mpr ⟨l, hl, rfl⟩)⟩
          simp only [litFatHits, List.filter_cons]
          by_cases hw : d < s.clause.width
          · simp only [decide_eq_true hw, ↓reduceIte, List.map_cons, List.sum_cons, ← ih']
            have hstep : ∀ l ∈ L,
                (if decide (d < s.clause.width ∧ l ∈ s.clause) = true then
                  s :: rest.filter (fun s => decide (d < s.clause.width ∧ l ∈ s.clause))
                else rest.filter (fun s => decide (d < s.clause.width ∧ l ∈ s.clause))).length =
                  (if l ∈ s.clause then 1 else 0) + litFatHits rest d l := by
              intro l _
              by_cases hl : l ∈ s.clause <;> simp [hw, hl, litFatHits, add_comm]
            calc
              ∑ l ∈ L,
                  (if decide (d < s.clause.width ∧ l ∈ s.clause) = true then
                    s :: rest.filter (fun s => decide (d < s.clause.width ∧ l ∈ s.clause))
                  else rest.filter (fun s => decide (d < s.clause.width ∧ l ∈ s.clause))).length
                  = ∑ l ∈ L, ((if l ∈ s.clause then 1 else 0) + litFatHits rest d l) :=
                    Finset.sum_congr rfl hstep
              _ = (∑ l ∈ L, if l ∈ s.clause then 1 else 0) + ∑ l ∈ L, litFatHits rest d l :=
                    Finset.sum_add_distrib
              _ = s.clause.width + ∑ l ∈ L, litFatHits rest d l := by
                    congr 1
                    rw [← Finset.card_filter]
                    congr 1
                    ext l
                    simp only [Finset.mem_filter]
                    exact ⟨fun h => h.2, fun hl => ⟨hsubL hl, hl⟩⟩
          · simp only [decide_eq_false hw, Bool.false_eq_true, ↓reduceIte, ← ih']
            refine Finset.sum_congr rfl fun l _ => ?_
            simp [hw, litFatHits]
    exact hgen steps hvars
  have hsum_ge : d * fatCount steps d ≤ ∑ l ∈ L, litFatHits steps d l := by
    rw [hdouble]
    have hlist : ∀ xs : List (ResStep m),
        (∀ s ∈ xs, d < s.clause.width) →
        d * xs.length ≤ (xs.map fun s => s.clause.width).sum := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons s rest ih =>
          intro h
          have h1 : d ≤ s.clause.width := Nat.le_of_lt (h s List.mem_cons_self)
          have h2 := ih fun x hx => h x (List.mem_cons_of_mem s hx)
          simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]
          omega
    exact hlist _ fun s hs => of_decide_eq_true (List.mem_filter.mp hs).2
  obtain ⟨l, hlL, hlmax⟩ := Finset.exists_max_image L (fun l => litFatHits steps d l) hLne
  refine ⟨l, (Finset.mem_filter.mp hlL).2, ?_⟩
  calc
    d * fatCount steps d ≤ ∑ l' ∈ L, litFatHits steps d l' := hsum_ge
    _ ≤ ∑ _l' ∈ L, litFatHits steps d l := Finset.sum_le_sum fun l' hl' => hlmax l' hl'
    _ = L.card * litFatHits steps d l := by simp
    _ = 2 * S.card * litFatHits steps d l := by rw [hLcard]

/-- Monotonicity of `(N - d) / N` in `N`: for `d ≤ N₁ ≤ N₂`, `(N₁ - d) * N₂ ≤ N₁ * (N₂ - d)`. -/
private theorem sub_mul_le_mul_sub {d N₁ N₂ : ℕ} (hd : d ≤ N₁) (hle : N₁ ≤ N₂) :
    (N₁ - d) * N₂ ≤ N₁ * (N₂ - d) := by
  have hd2 : d ≤ N₂ := hd.trans hle
  zify [hd, hd2]
  nlinarith

/-- **Restriction-Bottleneck Width–Size Induction:**
If a CNF `F` over active variables `S` (`|S| = k`, initial clause width `≤ w₀`) admits a DAG
Resolution refutation `π` (using only variables in `S`) whose fat-clause count at threshold
`d ≥ 1` (`d ≤ 2 * k`) satisfies `fatCount π.steps d * (2 * k - d) ^ b < (2 * k) ^ b`, then `F`
admits a DAG Resolution refutation of width at most `d + b + w₀`. -/
theorem dag_res_width_size_bottleneck {m : ℕ} (k : ℕ) :
    ∀ (S : Finset (Fin m)), S.card = k →
    ∀ (F : CNF m) (w₀ : ℕ), CNFVarsIn S F → (∀ C ∈ F, C.width ≤ w₀) →
    ∀ (d b : ℕ), 1 ≤ d → d ≤ 2 * k →
    ∀ (π : ResProof F), StepsVarsIn S π.steps →
      fatCount π.steps d * (2 * k - d) ^ b < (2 * k) ^ b →
      ∃ π' : ResProof F, π'.width ≤ d + b + w₀ := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hScard F w₀ hFvars hFw₀ d b hd hdk π hπvars hfat
    by_cases hzero : fatCount π.steps d = 0
    · exact ⟨π, (stepsWidth_le_of_fatCount_eq_zero hzero).trans (by omega)⟩
    · have hpos : 0 < fatCount π.steps d := Nat.pos_of_ne_zero hzero
      cases b with
      | zero =>
          simp at hfat
          omega
      | succ b =>
          obtain ⟨l, hlS, hfreq⟩ := exists_frequent_lit_in_fat hπvars hpos
          rw [hScard] at hfreq
          have hkpos : 1 ≤ k := by
            have := Finset.card_pos.mpr ⟨l.var, hlS⟩
            omega
          have hS'card : (S.erase l.var).card = k - 1 := by
            rw [Finset.card_erase_of_mem hlS, hScard]
          -- Branch 1: restrict by `l := true` (drops `fatCount` by factor `≤ (2k - d) / (2k)`).
          obtain ⟨π₁, hπ₁vars, hπ₁fat⟩ := restrictResProof_exists l π hπvars
          have hπ₁_narrow : ∃ π₁' : ResProof (restrictCNF l F), π₁'.width ≤ d + b + w₀ := by
            by_cases hd' : d ≤ 2 * (k - 1)
            · have hshrink : fatCount π₁.steps d * (2 * (k - 1) - d) ^ b < (2 * (k - 1)) ^ b := by
                have hstep1 :
                    2 * k * fatCount π₁.steps d ≤ (2 * k - d) * fatCount π.steps d := by
                  have h1 := hπ₁fat d
                  zify [hdk] at h1 hfreq ⊢
                  nlinarith
                have hstep2 :
                    fatCount π₁.steps d * (2 * k - d) ^ b < (2 * k) ^ b := by
                  have hNpos : 0 < 2 * k := by omega
                  have hmul :
                      (2 * k) * (fatCount π₁.steps d * (2 * k - d) ^ b) <
                        (2 * k) * (2 * k) ^ b := by
                    calc
                      (2 * k) * (fatCount π₁.steps d * (2 * k - d) ^ b)
                          = (2 * k * fatCount π₁.steps d) * (2 * k - d) ^ b := by ring
                      _ ≤ ((2 * k - d) * fatCount π.steps d) * (2 * k - d) ^ b :=
                          Nat.mul_le_mul_right _ hstep1
                      _ = fatCount π.steps d * (2 * k - d) ^ (b + 1) := by
                          rw [pow_succ]; ring
                      _ < (2 * k) ^ (b + 1) := hfat
                      _ = (2 * k) * (2 * k) ^ b := by rw [pow_succ]; ring
                  exact Nat.lt_of_mul_lt_mul_left hmul
                have hmono :
                    (2 * (k - 1) - d) ^ b * (2 * k) ^ b ≤ (2 * (k - 1)) ^ b * (2 * k - d) ^ b := by
                  rw [← mul_pow, ← mul_pow]
                  exact Nat.pow_le_pow_left (sub_mul_le_mul_sub hd' (by omega)) b
                have h2k_pos : 0 < (2 * k) ^ b := Nat.pow_pos (by omega)
                have hmul2 :
                    (fatCount π₁.steps d * (2 * (k - 1) - d) ^ b) * (2 * k) ^ b <
                      (2 * (k - 1)) ^ b * (2 * k) ^ b := by
                  calc
                    (fatCount π₁.steps d * (2 * (k - 1) - d) ^ b) * (2 * k) ^ b
                        = fatCount π₁.steps d * ((2 * (k - 1) - d) ^ b * (2 * k) ^ b) := by ring
                    _ ≤ fatCount π₁.steps d * ((2 * (k - 1)) ^ b * (2 * k - d) ^ b) :=
                        Nat.mul_le_mul_left _ hmono
                    _ = (2 * (k - 1)) ^ b * (fatCount π₁.steps d * (2 * k - d) ^ b) := by ring
                    _ < (2 * (k - 1)) ^ b * (2 * k) ^ b :=
                        Nat.mul_lt_mul_of_pos_left hstep2 (Nat.pow_pos (by omega))
                exact Nat.lt_of_mul_lt_mul_right hmul2
              exact ih (k - 1) (by omega) (S.erase l.var) hS'card (restrictCNF l F) w₀
                (restrictCNF_varsIn l hFvars) (fun C hC => restrictCNF_width_le hFw₀ hC)
                d b hd hd' π₁ hπ₁vars hshrink
            · -- Every clause over `S.erase l.var` has width `≤ 2 * (k - 1) < d`.
              refine ⟨π₁, ?_⟩
              apply stepsWidth_le_of_all
              intro s hs
              have hsub : s.clause ⊆ (S.erase l.var).biUnion fun v => ({⟨v, 0⟩, ⟨v, 1⟩} : Clause m) := by
                intro l' hl'
                have hv : l'.var ∈ S.erase l.var :=
                  hπ₁vars s hs (Finset.mem_image.mpr ⟨l', hl', rfl⟩)
                refine Finset.mem_biUnion.mpr ⟨l'.var, hv, ?_⟩
                rcases zmod2_eq_zero_or_one l'.val with h0 | h1
                · cases l'; simp at h0; simp [h0]
                · cases l'; simp at h1; simp [h1]
              have hcard : s.clause.width ≤ 2 * (k - 1) := by
                calc
                  s.clause.width ≤
                      ((S.erase l.var).biUnion fun v => ({⟨v, 0⟩, ⟨v, 1⟩} : Clause m)).card :=
                    Finset.card_le_card hsub
                  _ ≤ ∑ v ∈ S.erase l.var, ({⟨v, 0⟩, ⟨v, 1⟩} : Clause m).card :=
                    Finset.card_biUnion_le
                  _ ≤ ∑ _v ∈ S.erase l.var, 2 :=
                    Finset.sum_le_sum fun v _ => Finset.card_le_two
                  _ = 2 * (k - 1) := by simp [hS'card, mul_comm]
              omega
          obtain ⟨π₁', hπ₁'w⟩ := hπ₁_narrow
          have hπ₁'vars : StepsVarsIn (S.erase l.var) π₁'.steps :=
            stepsVarsIn_of_cnfVarsIn (restrictCNF_varsIn l hFvars) π₁'.toResDeriv
          obtain ⟨d₁, hd₁_conc, hd₁_wid⟩ := liftResProof_exists l π₁' hπ₁'vars
          rcases hd₁_conc with h_empty | h_unit
          · refine ⟨⟨d₁, h_empty⟩, ?_⟩
            change d₁.width ≤ d + (b + 1) + w₀
            omega
          · -- Branch 2: restrict `π` by `l.neg := true`, keeping exponent `b + 1` on `k - 1` vars.
            obtain ⟨π₂, hπ₂vars, hπ₂fat⟩ := restrictResProof_exists l.neg π hπvars
            have hvar_eq : l.neg.var = l.var := rfl
            rw [hvar_eq] at hπ₂vars
            have hπ₂_narrow :
                ∃ π₂' : ResProof (restrictCNF l.neg F), π₂'.width ≤ d + (b + 1) + w₀ := by
              by_cases hd' : d ≤ 2 * (k - 1)
              · have hfat2 : fatCount π₂.steps d ≤ fatCount π.steps d := by
                  have := hπ₂fat d; omega
                have hshrink2 :
                    fatCount π₂.steps d * (2 * (k - 1) - d) ^ (b + 1) <
                      (2 * (k - 1)) ^ (b + 1) := by
                  have hmono :
                      (2 * (k - 1) - d) ^ (b + 1) * (2 * k) ^ (b + 1) ≤
                        (2 * (k - 1)) ^ (b + 1) * (2 * k - d) ^ (b + 1) := by
                    rw [← mul_pow, ← mul_pow]
                    exact Nat.pow_le_pow_left (sub_mul_le_mul_sub hd' (by omega)) (b + 1)
                  have hmul :
                      (fatCount π₂.steps d * (2 * (k - 1) - d) ^ (b + 1)) * (2 * k) ^ (b + 1) <
                        (2 * (k - 1)) ^ (b + 1) * (2 * k) ^ (b + 1) := by
                    calc
                      (fatCount π₂.steps d * (2 * (k - 1) - d) ^ (b + 1)) * (2 * k) ^ (b + 1)
                          = fatCount π₂.steps d *
                              ((2 * (k - 1) - d) ^ (b + 1) * (2 * k) ^ (b + 1)) := by ring
                      _ ≤ fatCount π.steps d *
                              ((2 * (k - 1)) ^ (b + 1) * (2 * k - d) ^ (b + 1)) :=
                          Nat.mul_le_mul hfat2 hmono
                      _ = (2 * (k - 1)) ^ (b + 1) *
                              (fatCount π.steps d * (2 * k - d) ^ (b + 1)) := by ring
                      _ < (2 * (k - 1)) ^ (b + 1) * (2 * k) ^ (b + 1) :=
                          Nat.mul_lt_mul_of_pos_left hfat (Nat.pow_pos (by omega))
                  exact Nat.lt_of_mul_lt_mul_right hmul
                have hFvars2 : CNFVarsIn (S.erase l.var) (restrictCNF l.neg F) := by
                  simpa [hvar_eq] using restrictCNF_varsIn l.neg hFvars
                exact ih (k - 1) (by omega) (S.erase l.var) hS'card (restrictCNF l.neg F) w₀
                  hFvars2 (fun C hC => restrictCNF_width_le hFw₀ hC)
                  d (b + 1) hd hd' π₂ hπ₂vars hshrink2
              · refine ⟨π₂, ?_⟩
                apply stepsWidth_le_of_all
                intro s hs
                have hsub :
                    s.clause ⊆ (S.erase l.var).biUnion fun v => ({⟨v, 0⟩, ⟨v, 1⟩} : Clause m) := by
                  intro l' hl'
                  have hv : l'.var ∈ S.erase l.var :=
                    hπ₂vars s hs (Finset.mem_image.mpr ⟨l', hl', rfl⟩)
                  refine Finset.mem_biUnion.mpr ⟨l'.var, hv, ?_⟩
                  rcases zmod2_eq_zero_or_one l'.val with h0 | h1
                  · cases l'; simp at h0; simp [h0]
                  · cases l'; simp at h1; simp [h1]
                have hcard : s.clause.width ≤ 2 * (k - 1) := by
                  calc
                    s.clause.width ≤
                        ((S.erase l.var).biUnion fun v => ({⟨v, 0⟩, ⟨v, 1⟩} : Clause m)).card :=
                      Finset.card_le_card hsub
                    _ ≤ ∑ v ∈ S.erase l.var, ({⟨v, 0⟩, ⟨v, 1⟩} : Clause m).card :=
                      Finset.card_biUnion_le
                    _ ≤ ∑ _v ∈ S.erase l.var, 2 :=
                      Finset.sum_le_sum fun _ _ => Finset.card_le_two
                    _ = 2 * (k - 1) := by simp [hS'card, mul_comm]
                omega
            obtain ⟨π₂', hπ₂'w⟩ := hπ₂_narrow
            obtain ⟨π', hπ'w⟩ := stitchResProof_exists hFw₀ l d₁ h_unit π₂'
            exact ⟨π', hπ'w.trans (max_le (by omega) (max_le hπ₂'w (by omega)))⟩

/-- Pure-`ℕ` Bernoulli lower bound: `(a + r * d) * a ^ r ≤ a * (a + d) ^ r`. -/
private theorem bernoulli_nat_lower (a d r : ℕ) :
    (a + r * d) * a ^ r ≤ a * (a + d) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
      have h1 :
          (a + (r + 1) * d) * a ^ (r + 1) ≤ (a + d) * ((a + r * d) * a ^ r) := by
        have hexp :
            (a + d) * ((a + r * d) * a ^ r) =
              (a + (r + 1) * d) * a ^ (r + 1) + r * d * d * a ^ r := by
          rw [pow_succ]; ring
        omega
      calc
        (a + (r + 1) * d) * a ^ (r + 1) ≤ (a + d) * ((a + r * d) * a ^ r) := h1
        _ ≤ (a + d) * (a * (a + d) ^ r) := Nat.mul_le_mul_left (a + d) ih
        _ = a * (a + d) ^ (r + 1) := by rw [pow_succ]; ring

/-- Doubling step: whenever `1 ≤ r`, `d ≤ N`, and `N - d ≤ r * d`, we have
`2 * (N - d) ^ r ≤ N ^ r`. -/
private theorem two_mul_sub_pow_le {N d r : ℕ} (hr : 1 ≤ r) (hd : d ≤ N) (hcover : N - d ≤ r * d) :
    2 * (N - d) ^ r ≤ N ^ r := by
  set a := N - d
  have hN : a + d = N := Nat.sub_add_cancel hd
  rw [← hN]
  by_cases ha : a = 0
  · rw [ha, Nat.zero_pow (by omega)]
    simp
  · have hapos : 0 < a := Nat.pos_of_ne_zero ha
    have hmul : a * (2 * a ^ r) ≤ a * (a + d) ^ r := by
      calc
        a * (2 * a ^ r) = (2 * a) * a ^ r := by ring
        _ ≤ (a + r * d) * a ^ r := Nat.mul_le_mul_right _ (by omega)
        _ ≤ a * (a + d) ^ r := bernoulli_nat_lower a d r
    exact Nat.le_of_mul_le_mul_left hmul hapos

/-- Iterated doubling step: for `1 ≤ r`, `d ≤ N`, `N - d ≤ r * d`, and `q * r ≤ b`,
`2 ^ q * (N - d) ^ b ≤ N ^ b`. -/
private theorem two_pow_mul_sub_pow_le {N d r q b : ℕ}
    (hr : 1 ≤ r) (hd : d ≤ N) (hcover : N - d ≤ r * d) (hq : q * r ≤ b) :
    2 ^ q * (N - d) ^ b ≤ N ^ b := by
  have hbase : 2 * (N - d) ^ r ≤ N ^ r := two_mul_sub_pow_le hr hd hcover
  have hpow : (2 * (N - d) ^ r) ^ q ≤ (N ^ r) ^ q := Nat.pow_le_pow_left hbase q
  have hrem : (N - d) ^ (b - q * r) ≤ N ^ (b - q * r) :=
    Nat.pow_le_pow_left (Nat.sub_le N d) _
  have hadd : q * r + (b - q * r) = b := Nat.add_sub_of_le hq
  calc
    2 ^ q * (N - d) ^ b
        = 2 ^ q * ((N - d) ^ (q * r) * (N - d) ^ (b - q * r)) := by rw [← pow_add, hadd]
    _ = (2 * (N - d) ^ r) ^ q * (N - d) ^ (b - q * r) := by
          rw [mul_pow, ← pow_mul, mul_comm r q, mul_assoc]
    _ ≤ (N ^ r) ^ q * N ^ (b - q * r) := Nat.mul_le_mul hpow hrem
    _ = N ^ (q * r + (b - q * r)) := by rw [← pow_mul, mul_comm r q, ← pow_add]
    _ = N ^ b := by rw [hadd]

/-- Every clause over `m` variables has width at most `2 * m`. -/
theorem clause_width_le_two_mul {m : ℕ} (C : Clause m) : C.width ≤ 2 * m := by
  calc
    C.width ≤ (Finset.univ : Finset (Lit m)).card := Finset.card_le_univ C
    _ = 2 * m := by rw [Finset.card_univ, card_lit]

/-- **General DAG Resolution Width-to-Size Exponential Tradeoff:**
If every DAG Resolution refutation of `F : CNF m` (whose axioms have width `≤ w₀`) has width at
least `W`, then EVERY DAG Resolution refutation `π` of `F` has size
`2 ^ (((W - w₀ - 1) / 2) ^ 2 / (2 * m)) ≤ π.size`. -/
theorem dag_res_size_ge_two_pow_of_width_lb {m : ℕ} {F : CNF m} {w₀ W : ℕ}
    (hFw₀ : ∀ C ∈ F, C.width ≤ w₀)
    (hW : ∀ π' : ResProof F, W ≤ π'.width)
    (π : ResProof F) :
    2 ^ (((W - w₀ - 1) / 2) ^ 2 / (2 * m)) ≤ π.size := by
  set d := (W - w₀ - 1) / 2
  by_cases hd0 : d = 0
  · simp [hd0, π.one_le_size]
  · have hdpos : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hW_le_2m : W ≤ 2 * m := by
      have h1 := hW π
      have h2 : π.width ≤ 2 * m :=
        stepsWidth_le_of_all fun s _ => clause_width_le_two_mul s.clause
      omega
    have hd_le_2m : d ≤ 2 * m := by omega
    have hfat_ge : (2 * m) ^ d ≤ fatCount π.steps d * (2 * m - d) ^ d := by
      by_contra hlt
      have hlt' : fatCount π.steps d * (2 * m - d) ^ d < (2 * m) ^ d := by omega
      have hFvars : CNFVarsIn Finset.univ F := fun _ _ _ _ => Finset.mem_univ _
      have hπvars : StepsVarsIn Finset.univ π.steps := fun _ _ _ _ => Finset.mem_univ _
      obtain ⟨π', hπ'w⟩ := dag_res_width_size_bottleneck m Finset.univ (by simp) F w₀
        hFvars hFw₀ d d hdpos hd_le_2m π hπvars hlt'
      have hW' := hW π'
      omega
    have hrem_pos : 0 < 2 * m - d := by
      by_contra h0
      have heq : 2 * m - d = 0 := by omega
      rw [heq, Nat.zero_pow hdpos, mul_zero] at hfat_ge
      have hpos2m : 0 < (2 * m) ^ d := Nat.pow_pos (by omega)
      omega
    set r := 2 * m / d
    have hrpos : 1 ≤ r := Nat.div_pos hd_le_2m hdpos
    have hcover : 2 * m - d ≤ r * d := by
      have hdiv := Nat.div_add_mod (2 * m) d
      have hmod := Nat.mod_lt (2 * m) hdpos
      have hmul : r * d = d * (2 * m / d) := Nat.mul_comm r d
      omega
    set q := d ^ 2 / (2 * m)
    have hqr_le_d : q * r ≤ d := by
      have hqmul : q * (2 * m) ≤ d ^ 2 := Nat.div_mul_le_self (d ^ 2) (2 * m)
      have hrmul : r * d ≤ 2 * m := by
        rw [Nat.mul_comm]; exact Nat.mul_div_le (2 * m) d
      have hstep : (q * r) * d ≤ d * d := by
        calc
          (q * r) * d = q * (r * d) := by ring
          _ ≤ q * (2 * m) := Nat.mul_le_mul_left q hrmul
          _ ≤ d ^ 2 := hqmul
          _ = d * d := by ring
      exact Nat.le_of_mul_le_mul_right hstep hdpos
    have h2q : 2 ^ q * (2 * m - d) ^ d ≤ (2 * m) ^ d :=
      two_pow_mul_sub_pow_le hrpos hd_le_2m hcover hqr_le_d
    have hfinal : 2 ^ q * (2 * m - d) ^ d ≤ π.size * (2 * m - d) ^ d := by
      calc
        2 ^ q * (2 * m - d) ^ d ≤ (2 * m) ^ d := h2q
        _ ≤ fatCount π.steps d * (2 * m - d) ^ d := hfat_ge
        _ ≤ π.size * (2 * m - d) ^ d := Nat.mul_le_mul_right _ (fatCount_le_length π.steps d)
    exact Nat.le_of_mul_le_mul_right hfinal (Nat.pow_pos hrem_pos)

/-- **Urquhart (1987) Expansion-to-Exponential-Size Theorem:**
For every connected bounded-degree (`≤ d`) odd-charge graph `G` with `3 ≤ |V|`, every general DAG
Resolution refutation `π` of `tseitinCNF G σ` has size at least
`2 ^ (((urquhartExpansion G - d - 1) / 2) ^ 2 / (2 * G.numE))`. -/
theorem urquhart87_exp_res_size_lb (G : UrqGraph) (hconn : G.IsConnected)
    (hn : 3 ≤ G.numV) {d : ℕ} (hdeg : G.IsBoundedDeg d)
    (σ : VertexCharge G.numV) (hodd : IsOddCharge G σ)
    (π : ResProof (tseitinCNF G σ)) :
    2 ^ (((urquhartExpansion G - d - 1) / 2) ^ 2 / (2 * G.numE)) ≤ π.size :=
  dag_res_size_ge_two_pow_of_width_lb
    (fun _ hC => tseitinCNF_clause_width_le hdeg hC)
    (fun π' => urquhart87_res_width_ge_expansion G hconn hn σ hodd π')
    π

end PNP.Urquhart87ResolutionClauseWidthCore
