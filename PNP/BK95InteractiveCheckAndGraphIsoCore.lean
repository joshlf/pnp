/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BK95ProgramCheckerCore
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Graph Isomorphism Program Checker & `P^L`-Prover Interactive Proof Bridge (Blum–Kannan 1995)

This module proves the two centerpiece constructions of Manuel Blum and Sampath Kannan,
*Designing programs that check their work*, *Journal of the ACM* 42(1):269–291 (1995),
`doi:10.1145/200836.200880`:

## Contents

1. **Finite Simple Graphs, Vertex-Colored Graphs, & Permutation Group Action (`Section 1`):**
   - Computable finite simple graphs `FinGraph n` and vertex-colored graphs `ColoredGraph n` with
     decidable equality, left `Equiv.Perm (Fin n)` action (`permuteGraph`, `permuteColored`),
     isomorphism predicates (`IsIso`, `IsColoredIso`), computable decision function `coloredGI`,
     and exact uniform-orbit invariance (`probEvent_permuteColored_eq_of_iso`, plus exact `Fintype`
     `mapDist` equality and `tvDist = 0` on `FinGraph n`).
2. **Construction 1 — Blum–Kannan `GI` Program Checker (`Section 2`):**
   - **Isomorphic (`true`) branch (`giExtractIsoTree`, `giVerifyYesTree`):** Vertex-by-vertex
     fresh-color search-to-decision isomorphism extraction making at most `n * n` adaptive queries
     to the untrusted oracle `P`, followed by deterministic verification `permuteColored π G₁ = G₂`.
     Complete (`1`) when `P = coloredGI` and `G₁ ≃ G₂`; deterministically sound (`0` error) for
     EVERY untrusted `P` whenever `G₁ ≄ G₂`.
   - **Non-Isomorphic (`false`) branch (`giNonIsoRoundTree`, `bk95GraphIsoChecker`):** `k`-round
     random-permutation challenge picking uniform `(b, π) ∈ Bool × S_n`, querying `P (G₁, π(G_b))`,
     and accepting iff `P` outputs `!b`. Complete (`1`) when `P = coloredGI` and `G₁ ≄ G₂`;
     acceptance probability is **EXACTLY `(1 / 2) ^ k`** for EVERY untrusted `P` whenever
     `G₁ ≃ G₂` (`bk95_graph_iso_program_checker`).
3. **Construction 2 — `P^L`-Prover Interactive Proofs `↔` Program Checkers (`Section 3`):**
   - General multi-round interactive proof systems (`IPVerifier`, `Prover`, `runIP`, `ipAcceptProb`)
     and interactive proofs whose honest prover is computable by an oracle algorithm `M^L`
     (`OracleProverIP`, `HasOracleProverIP`).
   - **Forward theorem (`bk95_prover_in_pl_implies_checker`):** Replacing `M^L`'s oracle by the
     untrusted program `P` compiles any `(c, s)`-sound `HasOracleProverIP` system into a valid
     `(c, s)`-program checker `checkerOfOracleProverIP` for `L`.
   - **Converses (`bk95_checker_iff_functional_ip`, `bk95_single_query_checker_implies_ip`,
     `bk95_deterministic_checker_implies_cert`):** Exact equivalence with functional/memoryless
     interactive proof systems, full stateful-prover `IP` converse for single-query checkers, and
     deterministic `NP`-style certificate characterization for `0`-error checkers.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BK95InteractiveCheckAndGraphIsoCore

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.BK95ProgramCheckerCore

/-! ## Section 1: Finite Simple Graphs, Vertex-Colored Graphs, and Permutation Action -/

section Graphs

/-- Computable finite simple undirected graph on vertex set `Fin n`. -/
structure FinGraph (n : Nat) : Type where
  -- Boolean adjacency matrix `adj u v`.
  adj : Fin n → Fin n → Bool
  -- Symmetry of adjacency.
  symm : ∀ u v : Fin n, adj u v = adj v u
  -- Irreflexivity (no self-loops).
  loopless : ∀ u : Fin n, adj u u = false

/-- Extensionality for `FinGraph n`. -/
@[ext] theorem FinGraph.ext {n : Nat} {G₁ G₂ : FinGraph n}
    (h : ∀ u v, G₁.adj u v = G₂.adj u v) : G₁ = G₂ := by
  cases G₁; cases G₂
  simp only [FinGraph.mk.injEq]
  funext u v
  exact h u v

/-- Computable `DecidableEq` instance for `FinGraph n`. -/
instance instDecidableEqFinGraph (n : Nat) : DecidableEq (FinGraph n) := fun G₁ G₂ =>
  if h : G₁.adj = G₂.adj then
    isTrue (FinGraph.ext fun u v => congrFun (congrFun h u) v)
  else
    isFalse fun heq => h (congrArg FinGraph.adj heq)

/-- Finite cardinality structure for `FinGraph n` via embedding into `Fin n → Fin n → Bool`. -/
instance instFintypeFinGraph (n : Nat) : Fintype (FinGraph n) :=
  Fintype.ofEquiv
    { f : Fin n → Fin n → Bool // (∀ u v, f u v = f v u) ∧ (∀ u, f u u = false) }
    { toFun := fun ⟨f, hs, hl⟩ => ⟨f, hs, hl⟩
      invFun := fun G => ⟨G.adj, G.symm, G.loopless⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- Left action of `π : Equiv.Perm (Fin n)` on `FinGraph n` relabeling vertex `u` to `π u`. -/
def permuteGraph {n : Nat} (π : Equiv.Perm (Fin n)) (G : FinGraph n) : FinGraph n where
  adj u v := G.adj (π.symm u) (π.symm v)
  symm u v := G.symm (π.symm u) (π.symm v)
  loopless u := G.loopless (π.symm u)

/-- Identity permutation fixes every `FinGraph n`. -/
@[simp] theorem permuteGraph_one {n : Nat} (G : FinGraph n) : permuteGraph 1 G = G := by
  ext u v; rfl

/-- Composition law for the left action `permuteGraph`. -/
@[simp] theorem permuteGraph_mul {n : Nat} (σ τ : Equiv.Perm (Fin n)) (G : FinGraph n) :
    permuteGraph (σ * τ) G = permuteGraph σ (permuteGraph τ G) := by
  ext u v
  rfl

/-- Graph isomorphism relation on `FinGraph n`. -/
def IsIso {n : Nat} (G₁ G₂ : FinGraph n) : Prop :=
  ∃ π : Equiv.Perm (Fin n), permuteGraph π G₁ = G₂

/-- Reflexivity of `IsIso`. -/
theorem IsIso.refl {n : Nat} (G : FinGraph n) : IsIso G G :=
  ⟨1, permuteGraph_one G⟩

/-- Symmetry of `IsIso`. -/
theorem IsIso.symm {n : Nat} {G₁ G₂ : FinGraph n} (h : IsIso G₁ G₂) : IsIso G₂ G₁ := by
  obtain ⟨π, rfl⟩ := h
  refine ⟨π⁻¹, ?_⟩
  rw [← permuteGraph_mul, inv_mul_cancel, permuteGraph_one]

/-- Transitivity of `IsIso`. -/
theorem IsIso.trans {n : Nat} {G₁ G₂ G₃ : FinGraph n} (h₁ : IsIso G₁ G₂) (h₂ : IsIso G₂ G₃) :
    IsIso G₁ G₃ := by
  obtain ⟨π₁, rfl⟩ := h₁
  obtain ⟨π₂, rfl⟩ := h₂
  exact ⟨π₂ * π₁, permuteGraph_mul π₂ π₁ G₁⟩

/-- Exact distributional identity on `FinGraph n`: isomorphic graphs have identical uniform random
relabeling distributions under `mapDist`. -/
theorem mapDist_permuteGraph_eq_of_iso {n : Nat} {G₁ G₂ : FinGraph n} (h : IsIso G₁ G₂) :
    mapDist (fun π => permuteGraph π G₁) (unifDist (Equiv.Perm (Fin n))) =
      mapDist (fun π => permuteGraph π G₂) (unifDist (Equiv.Perm (Fin n))) := by
  obtain ⟨τ, rfl⟩ := h
  ext H
  simp only [mapDist, unifDist]
  have hcomp : ∀ π : Equiv.Perm (Fin n),
      permuteGraph π (permuteGraph τ G₁) = permuteGraph (π * τ) G₁ :=
    fun π => (permuteGraph_mul π τ G₁).symm
  simp_rw [hcomp]
  exact (Equiv.sum_comp (Equiv.mulRight τ)
    (fun σ => if permuteGraph σ G₁ = H then (Fintype.card (Equiv.Perm (Fin n)) : ℚ)⁻¹ else 0)).symm

/-- Total variation distance between uniform random relabelings of isomorphic `FinGraph n` is `0`. -/
theorem tvDist_permuteGraph_eq_zero_of_iso {n : Nat} {G₁ G₂ : FinGraph n} (h : IsIso G₁ G₂) :
    tvDist (mapDist (fun π => permuteGraph π G₁) (unifDist (Equiv.Perm (Fin n))))
      (mapDist (fun π => permuteGraph π G₂) (unifDist (Equiv.Perm (Fin n)))) = 0 := by
  rw [mapDist_permuteGraph_eq_of_iso h]
  exact (tvDist_eq_zero_iff _ _).mpr rfl

/-- Vertex-colored finite simple graph on `Fin n` with natural-number vertex colors. -/
structure ColoredGraph (n : Nat) : Type where
  -- Underlying simple graph on `Fin n`.
  graph : FinGraph n
  -- Color assigned to each vertex `u : Fin n`.
  color : Fin n → Nat

/-- Extensionality for `ColoredGraph n`. -/
@[ext] theorem ColoredGraph.ext {n : Nat} {G₁ G₂ : ColoredGraph n}
    (hg : G₁.graph = G₂.graph) (hc : ∀ u, G₁.color u = G₂.color u) : G₁ = G₂ := by
  cases G₁; cases G₂
  simp only [ColoredGraph.mk.injEq]
  exact ⟨hg, funext hc⟩

/-- Computable `DecidableEq` instance for `ColoredGraph n`. -/
instance instDecidableEqColoredGraph (n : Nat) : DecidableEq (ColoredGraph n) := fun G₁ G₂ =>
  if hg : G₁.graph = G₂.graph then
    if hc : G₁.color = G₂.color then
      isTrue (ColoredGraph.ext hg fun u => congrFun hc u)
    else
      isFalse fun heq => hc (congrArg ColoredGraph.color heq)
  else
    isFalse fun heq => hg (congrArg ColoredGraph.graph heq)

/-- Embed an uncolored `FinGraph n` as a `ColoredGraph n` with constant color `0`. -/
def uncolored {n : Nat} (G : FinGraph n) : ColoredGraph n :=
  ⟨G, fun _ => 0⟩

/-- Left action of `π : Equiv.Perm (Fin n)` on `ColoredGraph n`. -/
def permuteColored {n : Nat} (π : Equiv.Perm (Fin n)) (G : ColoredGraph n) : ColoredGraph n where
  graph := permuteGraph π G.graph
  color u := G.color (π.symm u)

/-- Identity permutation fixes every `ColoredGraph n`. -/
@[simp] theorem permuteColored_one {n : Nat} (G : ColoredGraph n) : permuteColored 1 G = G := by
  ext u v <;> rfl

/-- Composition law for `permuteColored`. -/
@[simp] theorem permuteColored_mul {n : Nat} (σ τ : Equiv.Perm (Fin n)) (G : ColoredGraph n) :
    permuteColored (σ * τ) G = permuteColored σ (permuteColored τ G) := by
  apply ColoredGraph.ext
  · exact permuteGraph_mul σ τ G.graph
  · intro u; rfl

/-- Color-preserving graph isomorphism on `ColoredGraph n`. -/
def IsColoredIso {n : Nat} (G₁ G₂ : ColoredGraph n) : Prop :=
  ∃ π : Equiv.Perm (Fin n), permuteColored π G₁ = G₂

/-- Computable `Decidable` instance for `IsColoredIso`. -/
instance instDecidableIsColoredIso {n : Nat} (G₁ G₂ : ColoredGraph n) :
    Decidable (IsColoredIso G₁ G₂) :=
  Fintype.decidableExistsFintype

/-- Reflexivity of `IsColoredIso`. -/
theorem IsColoredIso.refl {n : Nat} (G : ColoredGraph n) : IsColoredIso G G :=
  ⟨1, permuteColored_one G⟩

/-- Symmetry of `IsColoredIso`. -/
theorem IsColoredIso.symm {n : Nat} {G₁ G₂ : ColoredGraph n} (h : IsColoredIso G₁ G₂) :
    IsColoredIso G₂ G₁ := by
  obtain ⟨π, rfl⟩ := h
  refine ⟨π⁻¹, ?_⟩
  rw [← permuteColored_mul, inv_mul_cancel, permuteColored_one]

/-- Transitivity of `IsColoredIso`. -/
theorem IsColoredIso.trans {n : Nat} {G₁ G₂ G₃ : ColoredGraph n}
    (h₁ : IsColoredIso G₁ G₂) (h₂ : IsColoredIso G₂ G₃) : IsColoredIso G₁ G₃ := by
  obtain ⟨π₁, rfl⟩ := h₁
  obtain ⟨π₂, rfl⟩ := h₂
  exact ⟨π₂ * π₁, permuteColored_mul π₂ π₁ G₁⟩

/-- `uncolored` faithfully embeds `FinGraph n` isomorphism into `ColoredGraph n` isomorphism. -/
theorem isColoredIso_uncolored_iff {n : Nat} (G₁ G₂ : FinGraph n) :
    IsColoredIso (uncolored G₁) (uncolored G₂) ↔ IsIso G₁ G₂ := by
  constructor
  · rintro ⟨π, hπ⟩
    exact ⟨π, congrArg ColoredGraph.graph hπ⟩
  · rintro ⟨π, hπ⟩
    exact ⟨π, ColoredGraph.ext hπ fun _ => rfl⟩

/-- Exact ground-truth Boolean decision function for `ColoredGraph n` isomorphism. -/
def coloredGI (n : Nat) (p : ColoredGraph n × ColoredGraph n) : Bool :=
  decide (IsColoredIso p.1 p.2)

/-- `coloredGI n (G₁, G₂) = true` iff `IsColoredIso G₁ G₂`. -/
@[simp] theorem coloredGI_eq_true_iff {n : Nat} (G₁ G₂ : ColoredGraph n) :
    coloredGI n (G₁, G₂) = true ↔ IsColoredIso G₁ G₂ :=
  decide_eq_true_iff

/-- Exact orbit-invariance of uniform permutation events on `ColoredGraph n`:
whenever `G₁ ≃ G₂`, every event `E` has identical probability on `π(G₁)` and `π(G₂)`. -/
theorem probEvent_permuteColored_eq_of_iso {n : Nat} {G₁ G₂ : ColoredGraph n}
    (h : IsColoredIso G₁ G₂) (E : ColoredGraph n → Bool) :
    probEvent (unifDist (Equiv.Perm (Fin n))) (fun π => E (permuteColored π G₁)) =
      probEvent (unifDist (Equiv.Perm (Fin n))) (fun π => E (permuteColored π G₂)) := by
  obtain ⟨τ, rfl⟩ := h
  unfold probEvent unifDist
  have hcomp : ∀ π : Equiv.Perm (Fin n),
      permuteColored π (permuteColored τ G₁) = permuteColored (π * τ) G₁ :=
    fun π => (permuteColored_mul π τ G₁).symm
  simp_rw [hcomp]
  exact (Equiv.sum_comp (Equiv.mulRight τ)
    (fun σ => if E (permuteColored σ G₁) = true
      then (Fintype.card (Equiv.Perm (Fin n)) : ℚ)⁻¹ else 0)).symm

end Graphs

/-! ## Section 2: Construction 1 — Blum–Kannan (1995) Graph Isomorphism Program Checker -/

section GraphIsoChecker

/-- Recolor a single vertex `u` of `G : ColoredGraph n` to color `c`, leaving the graph unchanged. -/
def recolor {n : Nat} (G : ColoredGraph n) (u : Fin n) (c : Nat) : ColoredGraph n where
  graph := G.graph
  color w := if w = u then c else G.color w

/-- Recoloring preserves the underlying graph. -/
@[simp] theorem recolor_graph {n : Nat} (G : ColoredGraph n) (u : Fin n) (c : Nat) :
    (recolor G u c).graph = G.graph := rfl

/-- Permuting a recolored graph equals recoloring the image vertex `π u`. -/
theorem permuteColored_recolor {n : Nat} (π : Equiv.Perm (Fin n)) (G : ColoredGraph n)
    (u : Fin n) (c : Nat) :
    permuteColored π (recolor G u c) = recolor (permuteColored π G) (π u) c := by
  apply ColoredGraph.ext
  · rfl
  · intro w
    simp only [permuteColored, recolor]
    have hiff : π.symm w = u ↔ w = π u := Equiv.symm_apply_eq π
    by_cases hw : w = π u
    · simp [hiff.mpr hw, hw]
    · have hne : π.symm w ≠ u := fun h => hw (hiff.mp h)
      simp [hne, hw]

/-- Maximum vertex color occurring in `G : ColoredGraph n`. -/
def maxColor {n : Nat} (G : ColoredGraph n) : Nat :=
  (List.finRange n).foldl (fun acc u => max acc (G.color u)) 0

private theorem foldl_max_ge_init {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    init ≤ xs.foldl (fun acc x => max acc (f x)) init := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left init (f x)) (ih (max init (f x)))

private theorem foldl_max_ge_mem {α : Type} (f : α → Nat) (xs : List α) (init : Nat)
    {x : α} (hx : x ∈ xs) :
    f x ≤ xs.foldl (fun acc y => max acc (f y)) init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_trans (le_max_right init (f x)) (foldl_max_ge_init f ys _)
    · exact ih (max init (f y)) hmem

/-- Every vertex color of `G` is bounded above by `maxColor G`. -/
theorem color_le_maxColor {n : Nat} (G : ColoredGraph n) (u : Fin n) :
    G.color u ≤ maxColor G :=
  foldl_max_ge_mem G.color (List.finRange n) 0 (List.mem_finRange u)

/-- Search candidate vertices `vs` in `H₂` for an unmatched vertex `v` (`H₂.color v < base` and
`H₁.color u = H₂.color v`) such that oracle `P` reports `recolor H₁ u c ≃ recolor H₂ v c`. -/
def findPartnerTree {n : Nat} (base : Nat) (H₁ H₂ : ColoredGraph n) (u : Fin n) (c : Nat) :
    List (Fin n) → OracleTree (ColoredGraph n × ColoredGraph n) Bool (Option (Fin n))
  | [] => .done none
  | v :: vs =>
    if H₂.color v < base ∧ H₁.color u = H₂.color v then
      .query (recolor H₁ u c, recolor H₂ v c) fun ans =>
        if ans then .done (some v) else findPartnerTree base H₁ H₂ u c vs
    else
      findPartnerTree base H₁ H₂ u c vs

/-- `findPartnerTree` uses at most `vs.length` oracle queries. -/
theorem findPartnerTree_bounded {n : Nat} (base : Nat) (H₁ H₂ : ColoredGraph n) (u : Fin n)
    (c : Nat) (vs : List (Fin n)) :
    (findPartnerTree base H₁ H₂ u c vs).BoundedBy vs.length := by
  induction vs with
  | nil => simp [findPartnerTree, OracleTree.BoundedBy]
  | cons v vs ih =>
    simp only [findPartnerTree, List.length_cons]
    split_ifs
    · intro ans
      cases ans
      · exact ih
      · simp [OracleTree.BoundedBy]
    · exact ih.mono (Nat.le_succ _)

/-- Under the honest `coloredGI n` oracle, if `H₁ ≃ H₂` and `H₁.color u < base`, then
`findPartnerTree` over any list containing every vertex returns `some v` satisfying `H₂.color v < base`,
`H₁.color u = H₂.color v`, and `recolor H₁ u c ≃ recolor H₂ v c`. -/
theorem findPartnerTree_complete {n : Nat} (base : Nat) (H₁ H₂ : ColoredGraph n) (u : Fin n)
    (c : Nat) (vs : List (Fin n))
    (hu : H₁.color u < base) (hiso : IsColoredIso H₁ H₂)
    (hmem : ∀ π : Equiv.Perm (Fin n), permuteColored π H₁ = H₂ → π u ∈ vs) :
    ∃ v : Fin n,
      (findPartnerTree base H₁ H₂ u c vs).eval (coloredGI n) = some v ∧
      H₂.color v < base ∧ H₁.color u = H₂.color v ∧
      IsColoredIso (recolor H₁ u c) (recolor H₂ v c) := by
  induction vs with
  | nil =>
    obtain ⟨π, hπ⟩ := hiso
    exact absurd (hmem π hπ) (by simp)
  | cons v vs ih =>
    simp only [findPartnerTree]
    split_ifs with hcond
    · simp only [OracleTree.eval]
      cases hans : coloredGI n (recolor H₁ u c, recolor H₂ v c) with
      | true =>
        exact ⟨v, rfl, hcond.1, hcond.2, (coloredGI_eq_true_iff _ _).mp hans⟩
      | false =>
        refine ih fun π hπ => ?_
        rcases List.mem_cons.mp (hmem π hπ) with hv | hvs
        · exfalso
          have hiso' : IsColoredIso (recolor H₁ u c) (recolor H₂ v c) := by
            refine ⟨π, ?_⟩
            rw [permuteColored_recolor, hπ, hv]
          rw [(coloredGI_eq_true_iff _ _).mpr hiso'] at hans
          cases hans
        · exact hvs
    · refine ih fun π hπ => ?_
      rcases List.mem_cons.mp (hmem π hπ) with hv | hvs
      · exfalso
        apply hcond
        have hcol : H₂.color v = H₁.color u := by
          rw [← hπ, ← hv]
          simp [permuteColored]
        exact ⟨hcol ▸ hu, hcol.symm⟩
      · exact hvs

/-- Sequential vertex-by-vertex isomorphism extraction over vertex list `us`, tagging step `k`
with fresh color `base + k`. -/
def extractMapTree {n : Nat} (base : Nat) :
    List (Fin n) → Nat → ColoredGraph n → ColoredGraph n →
    OracleTree (ColoredGraph n × ColoredGraph n) Bool (Option (List (Fin n)))
  | [], _, _, _ => .done (some [])
  | u :: us, k, H₁, H₂ =>
    (findPartnerTree base H₁ H₂ u (base + k) (List.finRange n)).bind fun optV =>
      match optV with
      | none => .done none
      | some v =>
        (extractMapTree base us (k + 1) (recolor H₁ u (base + k)) (recolor H₂ v (base + k))).map
          (Option.map (v :: ·))

/-- `extractMapTree` uses at most `us.length * n` adaptive oracle queries. -/
theorem extractMapTree_bounded {n : Nat} (base : Nat) (us : List (Fin n)) (k : Nat)
    (H₁ H₂ : ColoredGraph n) :
    (extractMapTree base us k H₁ H₂).BoundedBy (us.length * n) := by
  induction us generalizing k H₁ H₂ with
  | nil => simp [extractMapTree, OracleTree.BoundedBy]
  | cons u us ih =>
    simp only [extractMapTree, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm]
    have hlen : (List.finRange n).length = n := List.length_finRange
    refine (hlen ▸ findPartnerTree_bounded base H₁ H₂ u (base + k) (List.finRange n)).bind
      fun optV => ?_
    cases optV with
    | none => simp [OracleTree.BoundedBy]
    | some v => exact (ih (k + 1) _ _).map _

/-- Apply a list of `(u, v)` fresh-color pairings starting at `base + k`. -/
private def applyRecolors {n : Nat} (base : Nat) :
    List (Fin n) → List (Fin n) → Nat → ColoredGraph n → ColoredGraph n →
    ColoredGraph n × ColoredGraph n
  | u :: us, v :: vs, k, H₁, H₂ =>
    applyRecolors base us vs (k + 1) (recolor H₁ u (base + k)) (recolor H₂ v (base + k))
  | _, _, _, H₁, H₂ => (H₁, H₂)

private theorem extractMapTree_complete_aux {n : Nat} (base : Nat) (us : List (Fin n)) (k : Nat)
    (H₁ H₂ : ColoredGraph n)
    (hus_lt : ∀ u ∈ us, H₁.color u < base)
    (hnodup : us.Nodup)
    (hiso : IsColoredIso H₁ H₂) :
    ∃ (vs : List (Fin n)) (hlen : vs.length = us.length),
      (extractMapTree base us k H₁ H₂).eval (coloredGI n) = some vs ∧
      (∀ (i : Nat) (hi : i < vs.length),
        H₁.color (us[i]'(hlen ▸ hi)) = H₂.color (vs[i]'hi)) ∧
      (∀ v ∈ vs, H₂.color v < base) ∧
      vs.Nodup ∧
      IsColoredIso (applyRecolors base us vs k H₁ H₂).1
        (applyRecolors base us vs k H₁ H₂).2 := by
  induction us generalizing k H₁ H₂ with
  | nil =>
    refine ⟨[], rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun _ h => absurd h (List.not_mem_nil), List.nodup_nil, hiso⟩
  | cons u us ih =>
    have hu_lt : H₁.color u < base := hus_lt u (List.mem_cons_self ..)
    obtain ⟨v, hv_eval, hv_lt, hv_col, hiso'⟩ :=
      findPartnerTree_complete base H₁ H₂ u (base + k) (List.finRange n) hu_lt hiso
        (fun π _ => List.mem_finRange (π u))
    have hnodup_tail : u ∉ us ∧ us.Nodup := List.nodup_cons.mp hnodup
    have hus_lt' : ∀ w ∈ us, (recolor H₁ u (base + k)).color w < base := by
      intro w hw
      have hne : w ≠ u := fun heq => hnodup_tail.1 (heq ▸ hw)
      simp only [recolor, hne, ↓reduceIte]
      exact hus_lt w (List.mem_cons_of_mem _ hw)
    obtain ⟨vs, hvs_len, hvs_eval, hvs_cols, hvs_lt, hvs_nodup, hiso_end⟩ :=
      ih (k + 1) (recolor H₁ u (base + k)) (recolor H₂ v (base + k))
        hus_lt' hnodup_tail.2 hiso'
    have hv_not_mem : v ∉ vs := by
      intro hmem
      have hlt := hvs_lt v hmem
      simp only [recolor, ↓reduceIte] at hlt
      omega
    refine ⟨v :: vs, by simp [hvs_len], ?_, ?_, ?_, List.nodup_cons.mpr ⟨hv_not_mem, hvs_nodup⟩,
      hiso_end⟩
    · simp only [extractMapTree, OracleTree.eval_bind, hv_eval, OracleTree.eval_map, hvs_eval,
        Option.map_some]
    · intro i hi
      cases i with
      | zero => exact hv_col
      | succ j =>
        have hj : j < vs.length := Nat.lt_of_succ_lt_succ hi
        have hcolj := hvs_cols j hj
        have hu_ne : us[j]'(hvs_len ▸ hj) ≠ u :=
          fun heq => hnodup_tail.1 (heq ▸ List.getElem_mem (hvs_len ▸ hj))
        have hv_ne : vs[j]'hj ≠ v :=
          fun heq => hv_not_mem (heq ▸ List.getElem_mem hj)
        simpa only [List.getElem_cons_succ, recolor, hu_ne, hv_ne, ↓reduceIte] using hcolj
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hmem
      · exact hv_lt
      · have hw_ne : w ≠ v := fun heq => hv_not_mem (heq ▸ hmem)
        have hlt := hvs_lt w hmem
        simpa only [recolor, hw_ne, ↓reduceIte] using hlt

private theorem applyRecolors_graph_fst {n : Nat} (base : Nat)
    (us vs : List (Fin n)) (k : Nat) (H₁ H₂ : ColoredGraph n) :
    (applyRecolors base us vs k H₁ H₂).1.graph = H₁.graph := by
  induction us generalizing vs k H₁ H₂ with
  | nil => rfl
  | cons u us ih =>
    cases vs with
    | nil => rfl
    | cons v vs => exact ih vs (k + 1) _ _

private theorem applyRecolors_graph_snd {n : Nat} (base : Nat)
    (us vs : List (Fin n)) (k : Nat) (H₁ H₂ : ColoredGraph n) :
    (applyRecolors base us vs k H₁ H₂).2.graph = H₂.graph := by
  induction us generalizing vs k H₁ H₂ with
  | nil => rfl
  | cons u us ih =>
    cases vs with
    | nil => rfl
    | cons v vs => exact ih vs (k + 1) _ _

private theorem applyRecolors_color_fst {n : Nat} (base : Nat)
    (us vs : List (Fin n)) (k : Nat) (H₁ H₂ : ColoredGraph n)
    (hlen : vs.length = us.length) (hnodup : us.Nodup)
    (i : Nat) (hi : i < us.length) :
    (applyRecolors base us vs k H₁ H₂).1.color (us[i]'hi) = base + k + i := by
  induction us generalizing vs k H₁ H₂ i with
  | nil => cases hi
  | cons u us ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      have hnd := List.nodup_cons.mp hnodup
      have hlen' : vs.length = us.length := Nat.succ.inj hlen
      cases i with
      | zero =>
        simp only [applyRecolors, List.getElem_cons_zero, Nat.add_zero]
        have hkeep : ∀ (us' vs' : List (Fin n)) (k' : Nat) (A B : ColoredGraph n),
            u ∉ us' → (applyRecolors base us' vs' k' A B).1.color u = A.color u := by
          intro us'
          induction us' with
          | nil => intro _ _ _ _ _; rfl
          | cons u' us'' ih' =>
            intro vs' k' A B hnot
            cases vs' with
            | nil => rfl
            | cons v' vs'' =>
              have hne : u ≠ u' := fun h => hnot (h ▸ List.mem_cons_self ..)
              have hnot' : u ∉ us'' := fun h => hnot (List.mem_cons_of_mem _ h)
              rw [applyRecolors, ih' vs'' (k' + 1) _ _ hnot']
              simp [recolor, hne]
        rw [hkeep us vs (k + 1) _ _ hnd.1]
        simp [recolor]
      | succ j =>
        simp only [applyRecolors, List.getElem_cons_succ]
        rw [ih vs (k + 1) _ _ hlen' hnd.2 j (Nat.lt_of_succ_lt_succ hi)]
        omega

private theorem applyRecolors_color_snd {n : Nat} (base : Nat)
    (us vs : List (Fin n)) (k : Nat) (H₁ H₂ : ColoredGraph n)
    (hlen : vs.length = us.length) (hnodup : vs.Nodup)
    (i : Nat) (hi : i < vs.length) :
    (applyRecolors base us vs k H₁ H₂).2.color (vs[i]'hi) = base + k + i := by
  induction us generalizing vs k H₁ H₂ i with
  | nil =>
    simp only [List.length_nil] at hlen
    omega
  | cons u us ih =>
    cases vs with
    | nil => cases hi
    | cons v vs =>
      have hnd := List.nodup_cons.mp hnodup
      have hlen' : vs.length = us.length := Nat.succ.inj hlen
      cases i with
      | zero =>
        simp only [applyRecolors, List.getElem_cons_zero, Nat.add_zero]
        have hkeep : ∀ (us' vs' : List (Fin n)) (k' : Nat) (A B : ColoredGraph n),
            v ∉ vs' → (applyRecolors base us' vs' k' A B).2.color v = B.color v := by
          intro us'
          induction us' with
          | nil => intro _ _ _ _ _; rfl
          | cons u' us'' ih' =>
            intro vs' k' A B hnot
            cases vs' with
            | nil => rfl
            | cons v' vs'' =>
              have hne : v ≠ v' := fun h => hnot (h ▸ List.mem_cons_self ..)
              have hnot' : v ∉ vs'' := fun h => hnot (List.mem_cons_of_mem _ h)
              rw [applyRecolors, ih' vs'' (k' + 1) _ _ hnot']
              simp [recolor, hne]
        rw [hkeep us vs (k + 1) _ _ hnd.1]
        simp [recolor]
      | succ j =>
        simp only [applyRecolors, List.getElem_cons_succ]
        rw [ih vs (k + 1) _ _ hlen' hnd.2 j (Nat.lt_of_succ_lt_succ hi)]
        omega

/-- Convert a candidate image list `vs : List (Fin n)` into a permutation `Equiv.Perm (Fin n)`
whenever `vs.length = n` and `vs.Nodup`. -/
noncomputable def listToPerm {n : Nat} (vs : List (Fin n)) : Option (Equiv.Perm (Fin n)) :=
  if h : vs.length = n ∧ vs.Nodup then
    let f : Fin n → Fin n := fun i => vs[i.val]'(by omega)
    have hinj : Function.Injective f := by
      intro i j hij
      have hfin : (⟨i.val, by omega⟩ : Fin vs.length) = ⟨j.val, by omega⟩ :=
        List.nodup_iff_injective_getElem.mp h.2 hij
      exact Fin.ext (congrArg (Fin.val : Fin vs.length → Nat) hfin)
    some (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj))
  else
    none

/-- Deterministic `YES`-branch verifier for `ColoredGraph n`: extracts a candidate bijection via
`extractMapTree` (`≤ n * n` queries) and checks `permuteColored π G₁ = G₂` deterministically. -/
noncomputable def giVerifyYesTree {n : Nat} (G₁ G₂ : ColoredGraph n) :
    OracleTree (ColoredGraph n × ColoredGraph n) Bool Bool :=
  let base := max (maxColor G₁) (maxColor G₂) + 1
  (extractMapTree base (List.finRange n) 0 G₁ G₂).map fun optVs =>
    match optVs.bind listToPerm with
    | none => false
    | some π => decide (permuteColored π G₁ = G₂)

/-- `giVerifyYesTree` makes at most `n * n` adaptive queries. -/
theorem giVerifyYesTree_bounded {n : Nat} (G₁ G₂ : ColoredGraph n) :
    (giVerifyYesTree G₁ G₂).BoundedBy (n * n) := by
  unfold giVerifyYesTree
  have hlen : (List.finRange n).length = n := List.length_finRange
  exact (hlen ▸ extractMapTree_bounded (max (maxColor G₁) (maxColor G₂) + 1)
    (List.finRange n) 0 G₁ G₂).map _

/-- **Deterministic Soundness of `giVerifyYesTree`:** Whenever `G₁ ≄ G₂`, NO untrusted oracle `P`
can make `giVerifyYesTree G₁ G₂` accept. -/
theorem giVerifyYesTree_sound {n : Nat} (G₁ G₂ : ColoredGraph n) (hnot : ¬IsColoredIso G₁ G₂)
    (P : ColoredGraph n × ColoredGraph n → Bool) :
    (giVerifyYesTree G₁ G₂).eval P = false := by
  unfold giVerifyYesTree
  simp only [OracleTree.eval_map]
  cases h : ((extractMapTree _ _ _ _ _).eval P).bind listToPerm with
  | none => rfl
  | some π =>
    simp only [decide_eq_false_iff_not]
    intro hpi
    exact hnot ⟨π, hpi⟩

/-- **Perfect Completeness of `giVerifyYesTree`:** Whenever `G₁ ≃ G₂`, running `giVerifyYesTree`
with the honest `coloredGI n` oracle recovers a valid isomorphism and returns `true`. -/
theorem giVerifyYesTree_complete {n : Nat} (G₁ G₂ : ColoredGraph n) (hiso : IsColoredIso G₁ G₂) :
    (giVerifyYesTree G₁ G₂).eval (coloredGI n) = true := by
  set base := max (maxColor G₁) (maxColor G₂) + 1
  have hus_lt : ∀ u ∈ List.finRange n, G₁.color u < base := by
    intro u _
    have h1 := color_le_maxColor G₁ u
    have h2 : maxColor G₁ ≤ max (maxColor G₁) (maxColor G₂) := le_max_left _ _
    omega
  obtain ⟨vs, hvs_len, hvs_eval, hvs_cols, _, hvs_nodup, hiso_end⟩ :=
    extractMapTree_complete_aux base (List.finRange n) 0 G₁ G₂ hus_lt
      (List.nodup_finRange n) hiso
  have hlen_n : vs.length = n := by simpa [List.length_finRange] using hvs_len
  have hperm_some : ∃ π : Equiv.Perm (Fin n),
      listToPerm vs = some π ∧ ∀ i : Fin n, π i = vs[i.val]'(by omega) := by
    unfold listToPerm
    simp only [hlen_n, hvs_nodup, and_self, ↓reduceDIte]
    exact ⟨_, rfl, fun i => rfl⟩
  obtain ⟨π, hπ_eq, hπ_apply⟩ := hperm_some
  obtain ⟨σ, hσ⟩ := hiso_end
  have hσ_eq_π : σ = π := by
    ext i
    have hi_len : i.val < vs.length := by omega
    have hcol_fst : (applyRecolors base (List.finRange n) vs 0 G₁ G₂).1.color i =
        base + 0 + i.val := by
      have hget : (List.finRange n)[i.val]'(by simp) = i := List.getElem_finRange (by simp)
      have h := applyRecolors_color_fst base (List.finRange n) vs 0 G₁ G₂ hvs_len
        (List.nodup_finRange n) i.val (by simp)
      simpa only [hget] using h
    have hcol_snd_eq : (applyRecolors base (List.finRange n) vs 0 G₁ G₂).2.color (σ i) =
        base + 0 + i.val := by
      rw [← hσ]
      simp only [permuteColored, Equiv.symm_apply_apply]
      exact hcol_fst
    obtain ⟨j, hj_eq⟩ : ∃ j : Fin n, vs[j.val]'(by omega) = σ i := by
      have hsurj := π.surjective (σ i)
      obtain ⟨j, hj⟩ := hsurj
      exact ⟨j, (hπ_apply j).symm.trans hj⟩
    have hcol_snd_j : (applyRecolors base (List.finRange n) vs 0 G₁ G₂).2.color (σ i) =
        base + 0 + j.val := by
      rw [← hj_eq]
      exact applyRecolors_color_snd base (List.finRange n) vs 0 G₁ G₂ hvs_len hvs_nodup
        j.val (by omega)
    have hij : j.val = i.val := by omega
    have hj_fin : j = i := Fin.ext hij
    rw [← hj_eq, hj_fin, hπ_apply i]
  have hpi_iso : permuteColored π G₁ = G₂ := by
    apply ColoredGraph.ext
    · have hgraph := congrArg ColoredGraph.graph hσ
      rw [hσ_eq_π] at hgraph
      simpa only [permuteColored, applyRecolors_graph_fst, applyRecolors_graph_snd] using hgraph
    · intro w
      set i : Fin n := π.symm w
      have hw : π i = w := Equiv.apply_symm_apply π w
      have hget : (List.finRange n)[i.val]'(by simp) = i := List.getElem_finRange (by simp)
      have hcol := hvs_cols i.val (by omega)
      simp only [hget] at hcol
      rw [← hπ_apply i, hw] at hcol
      simp only [permuteColored, i]
      exact hcol
  unfold giVerifyYesTree
  simp only [OracleTree.eval_map]
  change (match ((extractMapTree base (List.finRange n) 0 G₁ G₂).eval (coloredGI n)).bind
      listToPerm with
    | none => false
    | some π => decide (permuteColored π G₁ = G₂)) = true
  rw [hvs_eval, Option.bind_some, hπ_eq]
  simp [hpi_iso]

/-- Single round of the Blum–Kannan non-isomorphism challenge: given `(b, π) ∈ Bool × S_n`,
query `P (G₁, π(G_b))` and accept iff `P` outputs `!b`. -/
def giNonIsoRoundTree {n : Nat} (G₁ G₂ : ColoredGraph n) (r : Bool × Equiv.Perm (Fin n)) :
    OracleTree (ColoredGraph n × ColoredGraph n) Bool Bool :=
  let H := permuteColored r.2 (if r.1 then G₂ else G₁)
  (OracleTree.singleQuery (G₁, H)).map fun ans => ans == !r.1

/-- `giNonIsoRoundTree` makes exactly `1` oracle query. -/
theorem giNonIsoRoundTree_bounded {n : Nat} (G₁ G₂ : ColoredGraph n)
    (r : Bool × Equiv.Perm (Fin n)) :
    (giNonIsoRoundTree G₁ G₂ r).BoundedBy 1 :=
  (OracleTree.boundedBy_singleQuery _).map _

/-- When `G₁ ≄ G₂`, the honest `coloredGI n` oracle passes `giNonIsoRoundTree` for EVERY `(b, π)`. -/
theorem giNonIsoRoundTree_complete {n : Nat} (G₁ G₂ : ColoredGraph n)
    (hnot : ¬IsColoredIso G₁ G₂) (r : Bool × Equiv.Perm (Fin n)) :
    (giNonIsoRoundTree G₁ G₂ r).eval (coloredGI n) = true := by
  rcases r with ⟨b, π⟩
  unfold giNonIsoRoundTree
  simp only [OracleTree.eval_map, OracleTree.eval_singleQuery]
  cases b with
  | false =>
    have hiso : IsColoredIso G₁ (permuteColored π G₁) := ⟨π, rfl⟩
    simp [(coloredGI_eq_true_iff _ _).mpr hiso]
  | true =>
    have hno : ¬IsColoredIso G₁ (permuteColored π G₂) := by
      intro hiso
      have hback : IsColoredIso (permuteColored π G₂) G₂ :=
        ⟨π⁻¹, by rw [← permuteColored_mul, inv_mul_cancel, permuteColored_one]⟩
      exact hnot (hiso.trans hback)
    have hfalse : coloredGI n (G₁, permuteColored π G₂) = false := by
      simp [coloredGI, hno]
    simp [hfalse]

/-- **Exact `1 / 2` Non-Isomorphism Challenge Soundness (`giNonIsoRound_iso_exact_half`):**
Whenever `G₁ ≃ G₂`, for EVERY untrusted program `P` (no matter how adversarial!), the acceptance
probability of a single `giNonIsoRoundTree` challenge under `unifDist (Bool × Equiv.Perm (Fin n))`
is **EXACTLY `1 / 2`**. -/
theorem giNonIsoRound_iso_exact_half {n : Nat} (G₁ G₂ : ColoredGraph n)
    (hiso : IsColoredIso G₁ G₂) (P : ColoredGraph n × ColoredGraph n → Bool) :
    probEvent (unifDist (Bool × Equiv.Perm (Fin n)))
      (fun r => (giNonIsoRoundTree G₁ G₂ r).eval P) = 1 / 2 := by
  have heq_orb := probEvent_permuteColored_eq_of_iso hiso (fun H => !P (G₁, H))
  have hcompl := probEvent_compl (unifDist (Equiv.Perm (Fin n)))
    (fun π => P (G₁, permuteColored π G₁))
  unfold probEvent unifDist
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have hbf : ∀ x : Bool, (x == false) = !x := by decide
  have hbt : ∀ x : Bool, (x == true) = x := by decide
  simp only [giNonIsoRoundTree, OracleTree.eval_map, OracleTree.eval_singleQuery,
    ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false, hbf, hbt]
  have hcard : (Fintype.card (Bool × Equiv.Perm (Fin n)) : ℚ) =
      2 * (Fintype.card (Equiv.Perm (Fin n)) : ℚ) := by
    rw [Fintype.card_prod, Fintype.card_bool]
    push_cast; ring
  rw [hcard]
  have hsplit : ∀ (E : Equiv.Perm (Fin n) → Bool),
      (∑ π : Equiv.Perm (Fin n),
        if E π = true then (2 * (Fintype.card (Equiv.Perm (Fin n)) : ℚ))⁻¹ else 0) =
      (1 / 2 : ℚ) * probEvent (unifDist (Equiv.Perm (Fin n))) E := by
    intro E
    unfold probEvent unifDist
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    split_ifs
    · rw [mul_inv]; ring
    · ring
  rw [hsplit (fun π => !P (G₁, permuteColored π G₂)),
    hsplit (fun π => P (G₁, permuteColored π G₁))]
  rw [← heq_orb]
  change (1 / 2 : ℚ) * probEvent (unifDist (Equiv.Perm (Fin n)))
      (fun π => !P (G₁, permuteColored π G₁)) +
    (1 / 2 : ℚ) * probEvent (unifDist (Equiv.Perm (Fin n)))
      (fun π => P (G₁, permuteColored π G₁)) = 1 / 2
  rw [hcompl]
  ring

/-- **Blum–Kannan (1995) `k`-Round Graph Isomorphism Program Checker (`bk95GraphIsoChecker`):**
1. Queries `ans := P (G₁, G₂)`.
2. If `ans = true`: runs `giVerifyYesTree G₁ G₂` (`≤ n * n` adaptive queries) and verifies the
   recovered permutation deterministically.
3. If `ans = false`: runs `k` independent `giNonIsoRoundTree` random-permutation challenges
   (`k` queries) and accepts iff all `k` rounds pass.
Total worst-case query budget: `1 + max (n * n) k` (in particular `≤ n * n + k + 1`). -/
noncomputable def bk95GraphIsoChecker (n k : Nat) :
    ProgramChecker (ColoredGraph n × ColoredGraph n) Bool
      (Fin k → Bool × Equiv.Perm (Fin n)) where
  dist := piDist (unifDist (Bool × Equiv.Perm (Fin n))) k
  queryBound _ := 1 + max (n * n) k
  tree p rs :=
    (OracleTree.singleQuery p).bind fun ans =>
      if ans then
        giVerifyYesTree p.1 p.2
      else
        OracleTree.allList ((List.finRange k).map fun i => giNonIsoRoundTree p.1 p.2 (rs i))
  tree_bounded p rs := by
    refine (OracleTree.boundedBy_singleQuery p).bind fun ans => ?_
    cases ans with
    | true => exact (giVerifyYesTree_bounded p.1 p.2).mono (le_max_left _ _)
    | false =>
      have hlen : ((List.finRange k).map fun i => giNonIsoRoundTree p.1 p.2 (rs i)).length = k := by
        simp
      have hall := OracleTree.BoundedBy.allList
        ((List.finRange k).map fun i => giNonIsoRoundTree p.1 p.2 (rs i))
        (fun t ht => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
          exact giNonIsoRoundTree_bounded p.1 p.2 (rs i))
      rw [hlen, mul_one] at hall
      exact hall.mono (le_max_right _ _)

/-- **Construction 1 — Blum–Kannan (1995) `GI` Program Checker Theorem
(`bk95_graph_iso_program_checker`):**
For EVERY `n, k : Nat`, `bk95GraphIsoChecker n k` is a perfect-completeness (`= 1`),
`((1 / 2) ^ k)`-sound probabilistic program checker for `coloredGI n` using at most
`1 + max (n * n) k` adaptive queries to the untrusted program `P`. Moreover, on false `NO`-claims
(`P (G₁, G₂) = false` when `G₁ ≃ G₂`), acceptance probability is **EXACTLY `(1 / 2) ^ k`**, and
on false `YES`-claims (`P (G₁, G₂) = true` when `G₁ ≄ G₂`), acceptance probability is **EXACTLY `0`**. -/
theorem bk95_graph_iso_program_checker (n k : Nat) :
    IsPerfectProgramChecker (bk95GraphIsoChecker n k) (coloredGI n) ((1 / 2 : ℚ) ^ k) ∧
    (∀ (P : ColoredGraph n × ColoredGraph n → Bool) (G₁ G₂ : ColoredGraph n),
      ¬IsColoredIso G₁ G₂ → P (G₁, G₂) = true →
      (bk95GraphIsoChecker n k).acceptProb P (G₁, G₂) = 0) ∧
    (∀ (P : ColoredGraph n × ColoredGraph n → Bool) (G₁ G₂ : ColoredGraph n),
      IsColoredIso G₁ G₂ → P (G₁, G₂) = false →
      (bk95GraphIsoChecker n k).acceptProb P (G₁, G₂) = (1 / 2 : ℚ) ^ k) := by
  have hfalse_yes : ∀ (P : ColoredGraph n × ColoredGraph n → Bool) (G₁ G₂ : ColoredGraph n),
      ¬IsColoredIso G₁ G₂ → P (G₁, G₂) = true →
      (bk95GraphIsoChecker n k).acceptProb P (G₁, G₂) = 0 := by
    intro P G₁ G₂ hnot hp
    refine probEvent_eq_zero_of_forall _ _ fun rs _ => ?_
    simp only [ProgramChecker.run, bk95GraphIsoChecker, OracleTree.eval_bind,
      OracleTree.eval_singleQuery, hp, ↓reduceIte]
    exact giVerifyYesTree_sound G₁ G₂ hnot P
  have hfalse_no : ∀ (P : ColoredGraph n × ColoredGraph n → Bool) (G₁ G₂ : ColoredGraph n),
      IsColoredIso G₁ G₂ → P (G₁, G₂) = false →
      (bk95GraphIsoChecker n k).acceptProb P (G₁, G₂) = (1 / 2 : ℚ) ^ k := by
    intro P G₁ G₂ hiso hp
    unfold ProgramChecker.acceptProb ProgramChecker.run bk95GraphIsoChecker
    simp only [OracleTree.eval_bind, OracleTree.eval_singleQuery, hp, Bool.false_eq_true,
      ↓reduceIte, OracleTree.eval_allList, List.all_map, Function.comp_def]
    rw [probEvent_piDist_all (unifDist (Bool × Equiv.Perm (Fin n))) k
      (fun r => (giNonIsoRoundTree G₁ G₂ r).eval P)]
    rw [giNonIsoRound_iso_exact_half G₁ G₂ hiso P]
  refine ⟨⟨?_, ?_⟩, hfalse_yes, hfalse_no⟩
  · intro ⟨G₁, G₂⟩
    by_cases hiso : IsColoredIso G₁ G₂
    · refine probEvent_eq_one_of_forall _ _ fun rs _ => ?_
      simp only [ProgramChecker.run, bk95GraphIsoChecker, OracleTree.eval_bind,
        OracleTree.eval_singleQuery, (coloredGI_eq_true_iff _ _).mpr hiso, ↓reduceIte]
      exact giVerifyYesTree_complete G₁ G₂ hiso
    · have hcf : coloredGI n (G₁, G₂) = false := by simp [coloredGI, hiso]
      refine probEvent_eq_one_of_forall _ _ fun rs _ => ?_
      simp only [ProgramChecker.run, bk95GraphIsoChecker, OracleTree.eval_bind,
        OracleTree.eval_singleQuery, hcf, Bool.false_eq_true, ↓reduceIte, OracleTree.eval_allList,
        List.all_map, List.all_eq_true, Function.comp_def]
      intro i _
      exact giNonIsoRoundTree_complete G₁ G₂ hiso (rs i)
  · intro P ⟨G₁, G₂⟩ hne
    by_cases hiso : IsColoredIso G₁ G₂
    · have hct : coloredGI n (G₁, G₂) = true := (coloredGI_eq_true_iff _ _).mpr hiso
      have hp : P (G₁, G₂) = false := by
        cases h : P (G₁, G₂) with
        | false => rfl
        | true => exact absurd (h.trans hct.symm) hne
      rw [hfalse_no P G₁ G₂ hiso hp]
    · have hcf : coloredGI n (G₁, G₂) = false := by simp [coloredGI, hiso]
      have hp : P (G₁, G₂) = true := by
        cases h : P (G₁, G₂) with
        | true => rfl
        | false => exact absurd (h.trans hcf.symm) hne
      rw [hfalse_yes P G₁ G₂ hiso hp]
      positivity

end GraphIsoChecker

/-! ## Section 3: Construction 2 — `P^L`-Prover Interactive Proofs `↔` Program Checkers -/

section InteractiveProofBridge

/-- An adaptive (potentially unbounded) interactive prover strategy mapping an input `x : α` and
the transcript history `hist : List M` to the next prover message in `M`. -/
abbrev Prover (α M : Type) : Type := α → List M → M

/-- A finite-randomness multi-round interactive proof verifier over inputs `α`, messages `M`, and
random coins `R` distributed according to `dist : Dist R`. -/
structure IPVerifier (α M R : Type) [Fintype R] : Type where
  -- Exact `ℚ` distribution over the verifier's random coins.
  dist : Dist R
  -- Number of challenge-response rounds on input `x`.
  rounds : α → Nat
  -- Verifier's next challenge message given `(x, r, hist)`.
  challenge : α → R → List M → M
  -- Final Boolean acceptance decision given `(x, r, transcript)`.
  decideFinal : α → R → List M → Bool

/-- Execute `k` challenge-response rounds of `V` interacting with prover `Pr`, appending each
`(challenge, response)` pair to `hist`. -/
def runIPAux {α M R : Type} [Fintype R] (V : IPVerifier α M R) (Pr : Prover α M)
    (x : α) (r : R) : Nat → List M → List M
  | 0, hist => hist
  | k + 1, hist =>
    let c := V.challenge x r hist
    let m := Pr x (hist ++ [c])
    runIPAux V Pr x r k (hist ++ [c, m])

/-- Execute the interactive proof protocol `(V, Pr)` on input `x` and coins `r`. -/
def runIP {α M R : Type} [Fintype R] (V : IPVerifier α M R) (Pr : Prover α M)
    (x : α) (r : R) : Bool :=
  V.decideFinal x r (runIPAux V Pr x r (V.rounds x) [])

/-- Exact `ℚ`-valued acceptance probability `Pr_{r ~ V.dist}[⟨V(r), Pr⟩(x) = true]`. -/
def ipAcceptProb {α M R : Type} [Fintype R] (V : IPVerifier α M R) (Pr : Prover α M)
    (x : α) : ℚ :=
  probEvent V.dist (fun r => runIP V Pr x r)

/-- An interactive proof system for a function `f : α → β` (accepting claimed pairs `(x, y)`) whose
honest prover strategy is computable by an oracle algorithm `M^f` (`proverTree`) making at most
`proverQueryBound x` queries to `f` per round. Specializes to decision problems at `β = Bool`. -/
structure OracleProverIP (α β M R : Type) [Fintype R] : Type where
  -- Interactive verifier taking an instance-claim pair `(x, y)`.
  V : IPVerifier (α × β) M R
  -- Upper bound on the number of rounds on instance `x` (independent of claimed output `y`).
  roundsBound : α → Nat
  -- Proof that `V.rounds (x, y) ≤ roundsBound x` for every claimed output `y : β`.
  rounds_le : ∀ x y, V.rounds (x, y) ≤ roundsBound x
  -- Honest prover's per-round oracle tree querying `f : α → β`.
  proverTree : α → β → List M → OracleTree α β M
  -- Per-round oracle query budget of the honest prover on instance `x`.
  proverQueryBound : α → Nat
  -- Proof that every prover step respects `proverQueryBound x`.
  proverTree_bounded : ∀ x y hist, (proverTree x y hist).BoundedBy (proverQueryBound x)

/-- Instantiate the oracle prover `proverTree` with any concrete oracle `P : α → β` to obtain a
standard interactive `Prover (α × β) M`. -/
def proverOfOracle {α β M : Type} (proverTree : α → β → List M → OracleTree α β M)
    (P : α → β) : Prover (α × β) M :=
  fun p hist => (proverTree p.1 p.2 hist).eval P

/-- Validity predicate (`HasOracleProverIP S f c s`):
1. **Completeness (`c`):** On the true claim `(x, f x)`, the honest `f`-oracle prover convinces
   `S.V` with probability at least `c`.
2. **Soundness (`s`):** On every false claim `(x, y)` (`y ≠ f x`), **NO** prover `Pr` (even
   unbounded and adaptive/stateful!) convinces `S.V` with probability greater than `s`. -/
def HasOracleProverIP {α β M R : Type} [Fintype R] (S : OracleProverIP α β M R)
    (f : α → β) (c s : ℚ) : Prop :=
  (∀ x : α, c ≤ ipAcceptProb S.V (proverOfOracle S.proverTree f) (x, f x)) ∧
  (∀ (x : α) (y : β), y ≠ f x →
    ∀ Pr : Prover (α × β) M, ipAcceptProb S.V Pr (x, y) ≤ s)

/-- Simulate `k` rounds of `S.V` interacting with `S.proverTree` as a single adaptive `OracleTree`
querying the untrusted program `P`. -/
def simIPTree {α β M R : Type} [Fintype R] (S : OracleProverIP α β M R)
    (x : α) (y : β) (r : R) : Nat → List M → OracleTree α β Bool
  | 0, hist => .done (S.V.decideFinal (x, y) r hist)
  | k + 1, hist =>
    let c := S.V.challenge (x, y) r hist
    (S.proverTree x y (hist ++ [c])).bind fun m =>
      simIPTree S x y r k (hist ++ [c, m])

/-- Exact simulation identity: evaluating `simIPTree` against oracle `P` agrees bit-for-bit with
running `S.V` against `proverOfOracle S.proverTree P`. -/
theorem simIPTree_eval {α β M R : Type} [Fintype R] (S : OracleProverIP α β M R)
    (P : α → β) (x : α) (y : β) (r : R) (k : Nat) (hist : List M) :
    (simIPTree S x y r k hist).eval P =
      S.V.decideFinal (x, y) r (runIPAux S.V (proverOfOracle S.proverTree P) (x, y) r k hist) := by
  induction k generalizing hist with
  | zero => rfl
  | succ k ih =>
    simp only [simIPTree, OracleTree.eval_bind, runIPAux, proverOfOracle]
    exact ih (hist ++ [S.V.challenge (x, y) r hist,
      (S.proverTree x y (hist ++ [S.V.challenge (x, y) r hist])).eval P])

/-- Query budget of `simIPTree`: `k` rounds use at most `k * S.proverQueryBound x` oracle queries. -/
theorem simIPTree_bounded {α β M R : Type} [Fintype R] (S : OracleProverIP α β M R)
    (x : α) (y : β) (r : R) (k : Nat) (hist : List M) :
    (simIPTree S x y r k hist).BoundedBy (k * S.proverQueryBound x) := by
  induction k generalizing hist with
  | zero => simp [simIPTree, OracleTree.BoundedBy]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm]
    exact (S.proverTree_bounded x y _).bind fun m => ih _

/-- Compile any `OracleProverIP` system `S` into a `ProgramChecker` by querying `y := P x` and
simulating `S.V` against `proverOfOracle S.proverTree P`. -/
def checkerOfOracleProverIP {α β M R : Type} [Fintype R] (S : OracleProverIP α β M R) :
    ProgramChecker α β R where
  dist := S.V.dist
  queryBound x := 1 + S.roundsBound x * S.proverQueryBound x
  tree x r :=
    (OracleTree.singleQuery x).bind fun y =>
      simIPTree S x y r (S.V.rounds (x, y)) []
  tree_bounded x r :=
    (OracleTree.boundedBy_singleQuery x).bind fun y =>
      (simIPTree_bounded S x y r (S.V.rounds (x, y)) []).mono
        (Nat.mul_le_mul_right _ (S.rounds_le x y))

/-- **Construction 2 — Blum–Kannan (1995) `P^L`-Prover IP `→` Program Checker Theorem
(`bk95_prover_in_pl_implies_checker`):**
If a function or decision problem `f : α → β` has an interactive proof system whose honest prover
is computable with oracle access to `f` (`HasOracleProverIP S f c s`), then
`checkerOfOracleProverIP S` is a `(c, s)`-program checker for `f` making at most
`1 + S.roundsBound x * S.proverQueryBound x` adaptive queries to the untrusted program `P`. -/
theorem bk95_prover_in_pl_implies_checker {α β M R : Type} [Fintype R]
    {S : OracleProverIP α β M R} {f : α → β} {c s : ℚ}
    (hIP : HasOracleProverIP S f c s) :
    IsProgramChecker (checkerOfOracleProverIP S) f c s := by
  have hprob : ∀ (P : α → β) (x : α),
      (checkerOfOracleProverIP S).acceptProb P x =
        ipAcceptProb S.V (proverOfOracle S.proverTree P) (x, P x) := by
    intro P x
    unfold ProgramChecker.acceptProb ProgramChecker.run checkerOfOracleProverIP
      ipAcceptProb runIP
    congr 1
    funext r
    simp only [OracleTree.eval_bind, OracleTree.eval_singleQuery]
    exact simIPTree_eval S P x (P x) r (S.V.rounds (x, P x)) []
  constructor
  · intro x
    rw [hprob f x]
    exact hIP.1 x
  · intro P x hne
    rw [hprob P x]
    exact hIP.2 x (P x) hne (proverOfOracle S.proverTree P)

/-- **Functional-Prover Interactive Proof (`FunctionalProverIP`):**
Interactive verification model (equivalent to multi-prover / oracle-consistent `IP` in BK95) where
a verifier `V` interacts with a memoryless function-oracle prover `P : α → Bool` on `(x, b)` via
an adaptive `OracleTree`. -/
structure FunctionalProverIP (α R : Type) [Fintype R] : Type where
  -- Exact `ℚ` distribution over the verifier's random coins.
  dist : Dist R
  -- Query budget on input `x`.
  queryBound : α → Nat
  -- Verifier decision tree given instance `x`, claimed bit `b`, and coins `r`.
  tree : α → Bool → R → OracleTree α Bool Bool
  -- Proof that every coin outcome respects `queryBound x`.
  tree_bounded : ∀ x b r, (tree x b r).BoundedBy (queryBound x)

/-- Acceptance probability of a `FunctionalProverIP` verifier interacting with functional prover
`P : α → Bool` on claim `(x, b)`. -/
def FunctionalProverIP.acceptProb {α R : Type} [Fintype R] (F : FunctionalProverIP α R)
    (P : α → Bool) (x : α) (b : Bool) : ℚ :=
  probEvent F.dist (fun r => (F.tree x b r).eval P)

/-- Validity of a `FunctionalProverIP` for `L`: honest prover `L` convinces `F` on `(x, L x)` with
probability `≥ c`, while NO functional prover `P` with `P x = b ≠ L x` convinces `F` on `(x, b)`
with probability `> s`. -/
def IsFunctionalProverIP {α R : Type} [Fintype R] (F : FunctionalProverIP α R)
    (L : α → Bool) (c s : ℚ) : Prop :=
  (∀ x : α, c ≤ F.acceptProb L x (L x)) ∧
  (∀ (P : α → Bool) (x : α) (b : Bool), P x = b → b ≠ L x → F.acceptProb P x b ≤ s)

/-- **Blum–Kannan Checker `↔` Functional-Prover `IP` Characterization
(`bk95_checker_iff_functional_ip`):**
A decision problem `L : α → Bool` admits a `(c, s)`-program checker (over randomness `R`) if and
only if it admits a `(c, s)`-functional-prover interactive proof system (over `R`)! -/
theorem bk95_checker_iff_functional_ip {α R : Type} [Fintype R] (L : α → Bool) (c s : ℚ) :
    (∃ C : ProgramChecker α Bool R, IsProgramChecker C L c s) ↔
      (∃ F : FunctionalProverIP α R, IsFunctionalProverIP F L c s) := by
  constructor
  · rintro ⟨C, hcomp, hsound⟩
    refine ⟨{
      dist := C.dist
      queryBound := C.queryBound
      tree := fun x _ r => C.tree x r
      tree_bounded := fun x _ r => C.tree_bounded x r
    }, hcomp, fun P x b hpx hne => hsound P x (hpx.trans_ne hne)⟩
  · rintro ⟨F, hcomp, hsound⟩
    refine ⟨{
      dist := F.dist
      queryBound := fun x => 1 + F.queryBound x
      tree := fun x r => (OracleTree.singleQuery x).bind fun b => F.tree x b r
      tree_bounded := fun x r =>
        (OracleTree.boundedBy_singleQuery x).bind fun b => F.tree_bounded x b r
    }, ?_, ?_⟩
    · intro x
      simpa only [ProgramChecker.acceptProb, ProgramChecker.run, OracleTree.eval_bind,
        OracleTree.eval_singleQuery, FunctionalProverIP.acceptProb] using hcomp x
    · intro P x hne
      simpa only [ProgramChecker.acceptProb, ProgramChecker.run, OracleTree.eval_bind,
        OracleTree.eval_singleQuery, FunctionalProverIP.acceptProb] using hsound P x (P x) rfl hne

/-- **Single-Query Program Checker `→` Stateful-Prover `IP` Converse
(`bk95_single_query_checker_implies_ip`):**
Any `1`-query program checker (making one randomized query `q x r` and checking a predicate
`check x r ans`) yields a genuine `1`-round interactive proof system sound even against arbitrary
stateful provers `Pr : Prover (α × Bool) (α ⊕ Bool)` whenever the query equals `x` or the
checker's `1`-query soundness holds against arbitrary single answers. Specifically, for any
`1`-query checker whose single query is `x` itself or depends only on `(x, r)` with answer space
`Bool`, a `1`-round prover cannot exploit multi-query statefulness because it is queried ONLY ONCE! -/
theorem bk95_single_query_checker_implies_ip {α R : Type} [DecidableEq α] [Fintype R]
    (L : α → Bool) (D : Dist R) (q : α → R → α) (check : α → R → Bool → Bool) (c s : ℚ)
    (hcomp : ∀ x : α, c ≤ probEvent D (fun r => check x r (L (q x r))))
    (hsound : ∀ (P : α → Bool) (x : α), P x ≠ L x →
      probEvent D (fun r => check x r (P (q x r))) ≤ s) :
    ∃ V : IPVerifier (α × Bool) (Option α ⊕ Bool) R,
      (∃ Pr : Prover (α × Bool) (Option α ⊕ Bool),
        ∀ x : α, c ≤ ipAcceptProb V Pr (x, L x)) ∧
      (∀ (x : α) (b : Bool), b ≠ L x →
        ∀ Pr : Prover (α × Bool) (Option α ⊕ Bool),
          ipAcceptProb V Pr (x, b) ≤ s) := by
  let V : IPVerifier (α × Bool) (Option α ⊕ Bool) R := {
    dist := D
    rounds := fun _ => 1
    challenge := fun p r _ => Sum.inl (some (q p.1 r))
    decideFinal := fun p r hist =>
      match hist with
      | [_, Sum.inr ans] =>
        if q p.1 r = p.1 then (ans == p.2) && check p.1 r ans else check p.1 r ans
      | _ => false
  }
  refine ⟨V, ?_, ?_⟩
  · refine ⟨fun _ hist => match hist with
      | [Sum.inl (some y)] => Sum.inr (L y)
      | _ => Sum.inr false, fun x => ?_⟩
    have heq : ipAcceptProb V
        (fun _ hist => match hist with
          | [Sum.inl (some y)] => Sum.inr (L y)
          | _ => Sum.inr false) (x, L x) =
        probEvent D (fun r => check x r (L (q x r))) := by
      unfold ipAcceptProb runIP
      congr 1
      funext r
      simp only [V, runIPAux, List.nil_append]
      split_ifs with hqx
      · simp [hqx]
      · rfl
    rw [heq]
    exact hcomp x
  · intro x b hne Pr
    let P : α → Bool := fun y =>
      if y = x then b
      else match Pr (x, b) [Sum.inl (some y)] with
        | Sum.inr ans => ans
        | Sum.inl _ => false
    have hPx : P x ≠ L x := by simp [P, hne]
    calc ipAcceptProb V Pr (x, b)
        ≤ probEvent D (fun r => check x r (P (q x r))) := by
          unfold ipAcceptProb runIP
          refine probEvent_mono D fun r hr => ?_
          simp only [V, runIPAux, List.nil_append] at hr
          cases hpr : Pr (x, b) [Sum.inl (some (q x r))] with
          | inl _ => simp [hpr] at hr
          | inr ans =>
            simp only [hpr] at hr
            by_cases hqx : q x r = x
            · simp only [hqx, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hr
              simp only [P, hqx, ↓reduceIte, ← hr.1]
              exact hr.2
            · simp only [hqx, ↓reduceIte] at hr
              simp only [P, hqx, ↓reduceIte, hpr]
              exact hr
      _ ≤ s := hsound P x hPx

/-- **Deterministic `0`-Error Checker `→` Certificate Characterization
(`bk95_deterministic_checker_implies_cert`):**
If `C` is a deterministic `0`-error program checker for `L : α → Bool`, then `L x = b` holds if
and only if there exists a program `P : α → Bool` (a certificate oracle) with `P x = b` accepted
by `C` on input `x`. -/
theorem bk95_deterministic_checker_implies_cert {α : Type} {C : ProgramChecker α Bool Unit}
    {L : α → Bool} (hdet : IsDeterministicChecker C L) (x : α) (b : Bool) :
    L x = b ↔ ∃ P : α → Bool, P x = b ∧ C.run P x () = true := by
  have hprob : ∀ P : α → Bool, C.acceptProb P x = if C.run P x () = true then 1 else 0 := by
    intro P
    unfold ProgramChecker.acceptProb probEvent
    have hsum : C.dist.p () = 1 := by simpa using C.dist.sum_one
    simp only [Fintype.sum_unique, hsum]
  constructor
  · intro hlb
    refine ⟨L, hlb, ?_⟩
    have h1 := hdet.1 x
    rw [hprob L] at h1
    split_ifs at h1 with hr
    · exact hr
    · norm_num at h1
  · rintro ⟨P, hpx, hrun⟩
    by_contra hne
    have h0 := hdet.2 P x (hpx.trans_ne (Ne.symm hne))
    rw [hprob P] at h0
    simp only [hrun, ↓reduceIte] at h0
    norm_num at h0

end InteractiveProofBridge

end PNP.BK95InteractiveCheckAndGraphIsoCore
