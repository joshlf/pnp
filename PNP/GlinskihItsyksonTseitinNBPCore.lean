/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PNP.ReadOnceNBPProofCore
import PNP.Urquhart87ExpanderTseitinCore
import PNP.INW94SpectralExpanderCore
import PNP.Ajtai05BooleanBPCore

/-!
# Glinskih–Itsykson (2017) Satisfiable Tseitin Formulas & Read-Once NBP Core

Core graph, linear-algebraic, branching-program, and spectral-expander infrastructure for
Ludmila Glinskih and Dmitry Itsykson, *Satisfiable Tseitin Formulas Are Hard for Nondeterministic
Read-Once Branching Programs*, MFCS 2017 (`https://doi.org/10.4230/LIPIcs.MFCS.2017.26`):

1. **Tseitin Function `evalTseitin`, Components, & Solution Counting (`Section 1`):**
   - Bridges Boolean assignments `Assignment G.numE` (`Fin G.numE → Bool`) and `ZMod 2` assignments
     `EdgeAssign G.numE` (`PNP.Urquhart87ExpanderTseitinCore`), defining `evalTseitin G σ`.
   - Defines connected components of `UrqGraph` (`urqCompSetoid`, `urqNumComponents`),
     proves component-wise even-charge satisfiability (Proposition 1, extending
     `Urquhart87ExpanderTseitinCore`), and establishes Lemma 2: every satisfiable `TS_{G, σ}`
     has exactly `2 ^ (G.numE + urqNumComponents G - G.numV)` satisfying assignments.
2. **Upper Bounds for `TS_{G, σ}` (`Section 2`):**
   - `tseitin_obdd_upper_bound` (Proposition 3): `O(|E| · 2 ^ n)` `WellOrderedOBDD` (and
     deterministic `WellFormedOneNBP`) via `dfaToOBDD` and `obddToOneNBP`.
   - `tseitin_boolBP_linear_upper`: `O(|E|)` deterministic `2-BP` (`BoolBP` with `IsReadK _ 2`).
   - `tseitin_oneCoNBP_linear_upper`: `O(n + |E|)` `1-coNBP` (`WellFormedOneNBP` computing
     `!evalTseitin G σ`).
   - `tseitin_cnf_linear_upper`: `O(n)` bounded-width `CNF` representation from
     `Urquhart87ExpanderTseitinCore`.
3. **Expander Interface & `INW94` Spectral Bridge (`Section 3`):**
   - `HasTseitinExpanderProp G d α β` for bounded-degree loopless graphs (`G.IsBoundedDeg d`,
     `G.IsConnected`, Cheeger edge-boundary bound, and small-set internal-edge bound).
   - `isSpectral_hasTseitinExpanderProp`: bridges `PNP.INW94SpectralExpanderCore.IsSpectral`
     on symmetric loopless regular graphs directly to `HasTseitinExpanderProp` (proving both
     Cheeger's inequality and the small-set cut bound).
4. **Structural `1-NBP` Lower Bound Engine (`Section 4`) & Permutation MGF Helpers (`Section 5`):**
   - Proves Proposition 4 (minimum Hamming distance `≥ 2` and full variable coverage along
     accepting `OneNBPTrace`s), Lemma 11 & Claim 12 (component count after deleting `≤ n/4`
     edges), Claim 15–18 (trace splitting at branch depth `l`, residual linear-system bound, and
     spanning-forest lower bound), Corollary 20 (`arbitrary_graph_oneNBP_lb`), and Theorem 9
     (`general_expander_oneNBP_lb`).
-/

set_option autoImplicit false

namespace PNP.GlinskihItsyksonTseitinNBPCore

open Classical
open scoped BigOperators
open PNP.FiniteSearch
open PNP.OBDDProofSystemCore
open PNP.ReadOnceNBPProofCore
open PNP.Urquhart87ExpanderTseitinCore
open PNP.INW94SpectralExpanderCore
open PNP.Ajtai05BooleanBPCore

/-! ## Section 1: Boolean Tseitin Evaluation, Connected Components, & Solution Counting -/

/-- Convert a Boolean bit into `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- Convert a `ZMod 2` scalar into a Boolean bit (`1 ↦ true`, `0 ↦ false`). -/
def zmod2ToBool (z : ZMod 2) : Bool :=
  decide (z = 1)

/-- `zmod2ToBool (boolToZMod2 b) = b`. -/
@[simp] theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> decide

/-- `boolToZMod2 (zmod2ToBool z) = z`. -/
@[simp] theorem boolToZMod2_zmod2ToBool (z : ZMod 2) : boolToZMod2 (zmod2ToBool z) = z := by
  revert z; decide

/-- Lift a Boolean edge assignment `Assignment m` (`Fin m → Bool`) to `EdgeAssign m`. -/
def assignToEdgeAssign {m : ℕ} (x : Assignment m) : EdgeAssign m :=
  fun e => boolToZMod2 (x e)

/-- Project a `ZMod 2` edge assignment `EdgeAssign m` to `Assignment m` (`Fin m → Bool`). -/
def edgeAssignToAssign {m : ℕ} (α : EdgeAssign m) : Assignment m :=
  fun e => zmod2ToBool (α e)

/-- `edgeAssignToAssign (assignToEdgeAssign x) = x`. -/
@[simp] theorem edgeAssignToAssign_assignToEdgeAssign {m : ℕ} (x : Assignment m) :
    edgeAssignToAssign (assignToEdgeAssign x) = x := by
  funext e; exact zmod2ToBool_boolToZMod2 (x e)

/-- `assignToEdgeAssign (edgeAssignToAssign α) = α`. -/
@[simp] theorem assignToEdgeAssign_edgeAssignToAssign {m : ℕ} (α : EdgeAssign m) :
    assignToEdgeAssign (edgeAssignToAssign α) = α := by
  funext e; exact boolToZMod2_zmod2ToBool (α e)

/-- Exact equivalence between Boolean edge assignments and `ZMod 2` edge assignments. -/
def assignEquivEdgeAssign (m : ℕ) : Assignment m ≃ EdgeAssign m where
  toFun := assignToEdgeAssign
  invFun := edgeAssignToAssign
  left_inv := edgeAssignToAssign_assignToEdgeAssign
  right_inv := assignToEdgeAssign_edgeAssignToAssign

/-- Boolean evaluation of the Tseitin formula `TS_{G, σ}` on Boolean edge assignment `x`. -/
noncomputable def evalTseitin (G : UrqGraph) (σ : VertexCharge G.numV)
    (x : Assignment G.numE) : Bool :=
  decide (∀ v : Fin G.numV, vertexParity G (assignToEdgeAssign x) v = σ v)

/-- `evalTseitin G σ x = true` iff every vertex parity constraint holds. -/
theorem evalTseitin_eq_true_iff (G : UrqGraph) (σ : VertexCharge G.numV)
    (x : Assignment G.numE) :
    evalTseitin G σ x = true ↔ ∀ v : Fin G.numV, vertexParity G (assignToEdgeAssign x) v = σ v := by
  simp [evalTseitin]

/-- `evalTseitin G σ x = true` iff `tseitinCNF G σ` is satisfied by `assignToEdgeAssign x`. -/
theorem evalTseitin_iff_tseitinCNF (G : UrqGraph) (σ : VertexCharge G.numV)
    (x : Assignment G.numE) :
    evalTseitin G σ x = true ↔ (tseitinCNF G σ).eval (assignToEdgeAssign x) := by
  rw [evalTseitin_eq_true_iff, tseitinCNF_eval_iff]

/-- Re-export the linear-size bounded-width CNF representation of `TS_{G, σ}` when
`G.IsBoundedDeg d`. -/
theorem tseitin_cnf_linear_upper {G : UrqGraph} {σ : VertexCharge G.numV} {d : ℕ}
    (hdeg : G.IsBoundedDeg d) :
    (tseitinCNF G σ).card ≤ G.numV * 2 ^ (d - 1) ∧
    (∀ C ∈ tseitinCNF G σ, C.width ≤ d) ∧
    (∀ x : Assignment G.numE,
      evalTseitin G σ x = true ↔ (tseitinCNF G σ).eval (assignToEdgeAssign x)) :=
  ⟨tseitinCNF_card_le hdeg, fun _ hC => tseitinCNF_clause_width_le hdeg hC,
    evalTseitin_iff_tseitinCNF G σ⟩

/-- Two vertices of `G` lie in the same connected component iff an `EdgeWalk` joins them. -/
def urqSameComp (G : UrqGraph) (u v : Fin G.numV) : Prop :=
  Nonempty (EdgeWalk G u v)

/-- Reflexivity of `urqSameComp`. -/
theorem urqSameComp_refl (G : UrqGraph) (u : Fin G.numV) : urqSameComp G u u :=
  ⟨.nil u⟩

/-- Symmetry of `urqSameComp`. -/
theorem urqSameComp_symm (G : UrqGraph) {u v : Fin G.numV} (h : urqSameComp G u v) :
    urqSameComp G v u :=
  let ⟨p⟩ := h; ⟨p.reverse⟩

/-- Transitivity of `urqSameComp`. -/
theorem urqSameComp_trans (G : UrqGraph) {u w v : Fin G.numV}
    (h1 : urqSameComp G u w) (h2 : urqSameComp G w v) : urqSameComp G u v :=
  let ⟨p⟩ := h1; let ⟨q⟩ := h2; ⟨p.append q⟩

/-- Connected-component equivalence relation (`Setoid`) on `Fin G.numV`. -/
def urqCompSetoid (G : UrqGraph) : Setoid (Fin G.numV) where
  r := urqSameComp G
  iseqv := ⟨urqSameComp_refl G, urqSameComp_symm G, urqSameComp_trans G⟩

/-- Number of connected components `k` of an `UrqGraph`. -/
noncomputable def urqNumComponents (G : UrqGraph) : ℕ :=
  Fintype.card (Quotient (urqCompSetoid G))

/-- Connected graphs with at least one vertex have `urqNumComponents = 1`. -/
theorem urqNumComponents_eq_one_of_isConnected {G : UrqGraph} (hne : 0 < G.numV)
    (hconn : G.IsConnected) : urqNumComponents G = 1 := by
  let v₀ : Fin G.numV := ⟨0, hne⟩
  have hsub : Subsingleton (Quotient (urqCompSetoid G)) := by
    refine ⟨fun a b => ?_⟩
    induction a using Quotient.ind with | _ u =>
    induction b using Quotient.ind with | _ w =>
    exact Quotient.sound (hconn u w)
  exact Fintype.card_eq_one_iff.mpr ⟨Quotient.mk (urqCompSetoid G) v₀, fun a => hsub.allEq a _⟩

/-- The number of connected components never exceeds the number of vertices. -/
theorem urqNumComponents_le_numV (G : UrqGraph) : urqNumComponents G ≤ G.numV := by
  let f : Quotient (urqCompSetoid G) → Fin G.numV := fun q => Quotient.out q
  have hinj : Function.Injective f := by
    intro q₁ q₂ h
    have h1 : Quotient.mk (urqCompSetoid G) (Quotient.out q₁) = q₁ := Quotient.out_eq q₁
    have h2 : Quotient.mk (urqCompSetoid G) (Quotient.out q₂) = q₂ := Quotient.out_eq q₂
    rw [← h1, ← h2]
    exact congrArg (Quotient.mk (urqCompSetoid G)) h
  simpa only [urqNumComponents, Fintype.card_fin] using Fintype.card_le_of_injective f hinj

/-- Vertex set of a connected component `c : Quotient (urqCompSetoid G)`. -/
noncomputable def urqCompVertices (G : UrqGraph) (c : Quotient (urqCompSetoid G)) :
    Finset (Fin G.numV) :=
  Finset.univ.filter fun v => Quotient.mk (urqCompSetoid G) v = c

/-- Every component `c` has at least one vertex. -/
theorem urqCompVertices_nonempty (G : UrqGraph) (c : Quotient (urqCompSetoid G)) :
    (urqCompVertices G c).Nonempty := by
  induction c using Quotient.ind with | _ v =>
  exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩

/-- Adjacent endpoints of any edge belong to the same connected component. -/
theorem urqEndpoints_sameComp (G : UrqGraph) (e : Fin G.numE) :
    Quotient.mk (urqCompSetoid G) (G.endpoints e).1 =
      Quotient.mk (urqCompSetoid G) (G.endpoints e).2 :=
  Quotient.sound ⟨.cons e (Or.inl ⟨rfl, rfl⟩) (.nil _)⟩

/-- The edge boundary of any connected component is empty. -/
theorem urqEdgeBoundary_compVertices (G : UrqGraph) (c : Quotient (urqCompSetoid G)) :
    G.edgeBoundary (urqCompVertices G c) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [UrqGraph.mem_edgeBoundary] at he
  have hmk := urqEndpoints_sameComp G e
  simp only [urqCompVertices, Finset.mem_filter, Finset.mem_univ, true_and] at he
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 (hmk.symm.trans h1)
  · exact h1 (hmk.trans h2)

/-- Every vertex parity assignment has total charge `0` on each connected component. -/
theorem sum_vertexParity_compVertices (G : UrqGraph) (c : Quotient (urqCompSetoid G))
    (α : EdgeAssign G.numE) :
    ∑ v ∈ urqCompVertices G c, vertexParity G α v = 0 := by
  rw [sum_vertexParity_eq_edgeBoundary, urqEdgeBoundary_compVertices G c, Finset.sum_empty]

private theorem tseitin_sat_of_component_even_charge (G : UrqGraph) (σ : VertexCharge G.numV)
    (heven : ∀ c : Quotient (urqCompSetoid G), ∑ v ∈ urqCompVertices G c, σ v = 0) :
    ∃ α : EdgeAssign G.numE, ∀ v : Fin G.numV, vertexParity G α v = σ v := by
  suffices hgen : ∀ k : ℕ, ∀ τ : VertexCharge G.numV,
      (∀ c : Quotient (urqCompSetoid G), ∑ v ∈ urqCompVertices G c, τ v = 0) →
      (Finset.univ.filter fun v : Fin G.numV => τ v = 1).card = k →
      ∃ α : EdgeAssign G.numE, ∀ v : Fin G.numV, vertexParity G α v = τ v from
    hgen _ σ heven rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro τ htot hcard
    set S := Finset.univ.filter fun v : Fin G.numV => τ v = 1
    by_cases hS : S = ∅
    · refine ⟨0, fun v => ?_⟩
      simp only [vertexParity_zero]
      rcases zmod2_eq_zero_or_one (τ v) with h0 | h1
      · exact h0.symm
      · exfalso
        have hv : v ∈ S := by simp [S, h1]
        rw [hS] at hv
        exact Finset.notMem_empty v hv
    · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hτu : τ u = 1 := (Finset.mem_filter.mp hu).2
      let cu := Quotient.mk (urqCompSetoid G) u
      have hu_cu : u ∈ urqCompVertices G cu := Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
      have hex_w : ∃ w ∈ urqCompVertices G cu, w ≠ u ∧ τ w = 1 := by
        by_contra hno
        push Not at hno
        have hsum_cu : ∑ v ∈ urqCompVertices G cu, τ v = 1 := by
          rw [Finset.sum_eq_single u]
          · exact hτu
          · intro v hv hvu
            rcases zmod2_eq_zero_or_one (τ v) with h0 | h1
            · exact h0
            · exact absurd h1 (hno v hv hvu)
          · intro hnu; exact absurd hu_cu hnu
        have h0 := htot cu
        rw [hsum_cu] at h0
        exact absurd h0 (by decide)
      obtain ⟨w, hw_cu, hwu, hτw⟩ := hex_w
      have hsame : urqSameComp G u w := Quotient.exact (Finset.mem_filter.mp hw_cu).2.symm
      obtain ⟨p⟩ := hsame
      let τ' : VertexCharge G.numV :=
        fun x => τ x + (if x = u then 1 else 0) + (if x = w then 1 else 0)
      have htot' : ∀ c : Quotient (urqCompSetoid G), ∑ v ∈ urqCompVertices G c, τ' v = 0 := by
        intro c
        simp only [τ', Finset.sum_add_distrib]
        rw [htot c, zero_add]
        have heq_cu : w ∈ urqCompVertices G c ↔ u ∈ urqCompVertices G c := by
          have hmk : Quotient.mk (urqCompSetoid G) w = Quotient.mk (urqCompSetoid G) u :=
            (Finset.mem_filter.mp hw_cu).2
          simp [urqCompVertices, hmk]
        by_cases huc : u ∈ urqCompVertices G c
        · have hwc : w ∈ urqCompVertices G c := heq_cu.mpr huc
          have hus : (∑ x ∈ urqCompVertices G c, if x = u then (1 : ZMod 2) else 0) = 1 := by
            rw [Finset.sum_ite_eq']; simp [huc]
          have hws : (∑ x ∈ urqCompVertices G c, if x = w then (1 : ZMod 2) else 0) = 1 := by
            rw [Finset.sum_ite_eq']; simp [hwc]
          rw [hus, hws]; decide
        · have hwc : w ∉ urqCompVertices G c := fun h => huc (heq_cu.mp h)
          have hus : (∑ x ∈ urqCompVertices G c, if x = u then (1 : ZMod 2) else 0) = 0 := by
            rw [Finset.sum_ite_eq']; simp [huc]
          have hws : (∑ x ∈ urqCompVertices G c, if x = w then (1 : ZMod 2) else 0) = 0 := by
            rw [Finset.sum_ite_eq']; simp [hwc]
          rw [hus, hws]; decide
      let S' := Finset.univ.filter fun v : Fin G.numV => τ' v = 1
      have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hτw⟩
      have hS'_eq : S' = (S.erase u).erase w := by
        ext x
        simp only [S', S, τ', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hxu : x = u
        · subst hxu; simp [hwu.symm, hτu, zmod2_add_self]
        · by_cases hxw : x = w
          · subst hxw; simp [hwu, hτw, zmod2_add_self]
          · simp [hxu, hxw]
      have hcard' : S'.card < k := by
        have hw_in : w ∈ S.erase u := Finset.mem_erase.mpr ⟨hwu, hwS⟩
        rw [← hcard, hS'_eq, Finset.card_erase_of_mem hw_in, Finset.card_erase_of_mem hu]
        have h2 : 2 ≤ S.card := by
          have : ({u, w} : Finset (Fin G.numV)) ⊆ S := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hu
            · rw [Finset.mem_singleton.mp hx']; exact hwS
          calc 2 = ({u, w} : Finset (Fin G.numV)).card := (Finset.card_pair hwu.symm).symm
            _ ≤ S.card := Finset.card_le_card this
        omega
      obtain ⟨α', hα'⟩ := ih S'.card hcard' τ' htot' rfl
      refine ⟨α' + p.indicator, fun x => ?_⟩
      rw [tseitin_flip_path_satisfies_except_endpoints, hα' x]
      simp only [τ']
      have htwo : (2 : ZMod 2) = 0 := rfl
      by_cases hxu : x = u <;> by_cases hxw : x = w <;>
        simp [hxu, hxw] <;> ring_nf <;> simp [htwo]

/-- **Proposition 1 (Component-Wise Satisfiability Criterion):** `TS_{G, σ}` is satisfiable
if and only if the charge sum over every connected component of `G` vanishes mod 2. -/
theorem tseitin_sat_iff_component_even_charge (G : UrqGraph) (σ : VertexCharge G.numV) :
    (∃ x : Assignment G.numE, evalTseitin G σ x = true) ↔
      ∀ c : Quotient (urqCompSetoid G), ∑ v ∈ urqCompVertices G c, σ v = 0 := by
  constructor
  · rintro ⟨x, hx⟩ c
    have hall := (evalTseitin_eq_true_iff G σ x).mp hx
    calc ∑ v ∈ urqCompVertices G c, σ v
        = ∑ v ∈ urqCompVertices G c, vertexParity G (assignToEdgeAssign x) v :=
          Finset.sum_congr rfl fun v _ => (hall v).symm
      _ = 0 := sum_vertexParity_compVertices G c _
  · intro heven
    obtain ⟨α, hα⟩ := tseitin_sat_of_component_even_charge G σ heven
    exact ⟨edgeAssignToAssign α, (evalTseitin_eq_true_iff G σ _).mpr fun v => by
      simpa using hα v⟩

private noncomputable def compRep (G : UrqGraph) (c : Quotient (urqCompSetoid G)) : Fin G.numV :=
  Quotient.out c

private theorem compRep_mem (G : UrqGraph) (c : Quotient (urqCompSetoid G)) :
    compRep G c ∈ urqCompVertices G c := by
  simp [urqCompVertices, compRep, Quotient.out_eq c]

private theorem compRep_inj (G : UrqGraph) : Function.Injective (compRep G) := by
  intro c₁ c₂ h
  have h1 : Quotient.mk (urqCompSetoid G) (compRep G c₁) = c₁ := Quotient.out_eq c₁
  have h2 : Quotient.mk (urqCompSetoid G) (compRep G c₂) = c₂ := Quotient.out_eq c₂
  rw [← h1, ← h2, h]

private theorem card_even_charge_space (G : UrqGraph) :
    (Finset.univ.filter fun τ : VertexCharge G.numV =>
      ∀ c : Quotient (urqCompSetoid G), ∑ v ∈ urqCompVertices G c, τ v = 0).card =
      2 ^ (G.numV - urqNumComponents G) := by
  let reps : Finset (Fin G.numV) := Finset.univ.image (compRep G)
  have hreps_card : reps.card = urqNumComponents G := by
    rw [Finset.card_image_of_injective _ (compRep_inj G), Finset.card_univ]
    rfl
  let nonReps : Finset (Fin G.numV) := Finset.univ \ reps
  have hnonReps_card : nonReps.card = G.numV - urqNumComponents G := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hreps_card]
  let S := Finset.univ.filter fun τ : VertexCharge G.numV =>
    ∀ c : Quotient (urqCompSetoid G), ∑ v ∈ urqCompVertices G c, τ v = 0
  let fill : (nonReps → ZMod 2) → VertexCharge G.numV := fun g v =>
    if hv : v ∈ nonReps then g ⟨v, hv⟩
    else ∑ w ∈ (urqCompVertices G (Quotient.mk (urqCompSetoid G) v)).erase v,
      if hw : w ∈ nonReps then g ⟨w, hw⟩ else 0
  have hfill_mem : ∀ g : nonReps → ZMod 2, fill g ∈ S := by
    intro g
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun c => ?_⟩
    let r := compRep G c
    have hr_mem : r ∈ urqCompVertices G c := compRep_mem G c
    have hr_not : r ∉ nonReps := by
      simp [nonReps, reps, r]
    have hother : ∀ v ∈ (urqCompVertices G c).erase r, v ∈ nonReps := by
      intro v hv
      obtain ⟨hne, hvc⟩ := Finset.mem_erase.mp hv
      simp only [nonReps, reps, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and,
        not_exists]
      intro c' heq
      have hmk : Quotient.mk (urqCompSetoid G) v = c := (Finset.mem_filter.mp hvc).2
      have hmk' : Quotient.mk (urqCompSetoid G) (compRep G c') = c' := Quotient.out_eq c'
      have hcc' : c' = c := by rw [← hmk', heq, hmk]
      exact hne (by subst hcc'; exact heq.symm)
    rw [← Finset.add_sum_erase _ _ hr_mem]
    have hmk_r : Quotient.mk (urqCompSetoid G) r = c := Quotient.out_eq c
    have hfill_r : fill g r = ∑ w ∈ (urqCompVertices G c).erase r, fill g w := by
      dsimp only [fill]
      simp only [hr_not, ↓reduceDIte, hmk_r]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hwn := hother w hw
      simp [hwn]
    rw [hfill_r, ← two_nsmul, nsmul_eq_mul]
    have : ((2 : ℕ) : ZMod 2) = 0 := rfl
    rw [this, zero_mul]
  have hbij : S.card = (Finset.univ : Finset (nonReps → ZMod 2)).card := by
    refine Finset.card_bij (fun τ _ v => τ v.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro τ₁ hτ₁ τ₂ hτ₂ h
      funext v
      by_cases hv : v ∈ nonReps
      · exact congrFun h ⟨v, hv⟩
      · have hv_rep : v ∈ reps := by
          by_contra hnr
          exact hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnr⟩)
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hv_rep
        have hmem_c : compRep G c ∈ urqCompVertices G c := compRep_mem G c
        have hsum1 := (Finset.mem_filter.mp hτ₁).2 c
        have hsum2 := (Finset.mem_filter.mp hτ₂).2 c
        rw [← Finset.add_sum_erase _ _ hmem_c] at hsum1 hsum2
        have hrest : ∑ w ∈ (urqCompVertices G c).erase (compRep G c), τ₁ w =
            ∑ w ∈ (urqCompVertices G c).erase (compRep G c), τ₂ w := by
          refine Finset.sum_congr rfl fun w hw => ?_
          obtain ⟨hne, hwc⟩ := Finset.mem_erase.mp hw
          have hwn : w ∈ nonReps := by
            simp only [nonReps, reps, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image,
              true_and, not_exists]
            intro c' heq
            have h1 : Quotient.mk (urqCompSetoid G) w = c := (Finset.mem_filter.mp hwc).2
            have h2 : Quotient.mk (urqCompSetoid G) (compRep G c') = c' := Quotient.out_eq c'
            have hcc' : c' = c := by rw [← h2, heq, h1]
            exact hne (by subst hcc'; exact heq.symm)
          exact congrFun h ⟨w, hwn⟩
        have heq_add : τ₁ (compRep G c) + ∑ w ∈ (urqCompVertices G c).erase (compRep G c), τ₁ w =
            τ₂ (compRep G c) + ∑ w ∈ (urqCompVertices G c).erase (compRep G c), τ₁ w := by
          rw [hsum1, ← hsum2, hrest]
        exact add_right_cancel heq_add
    · intro g _
      refine ⟨fill g, hfill_mem g, ?_⟩
      funext ⟨v, hv⟩
      simp [fill, hv]
  rw [hbij, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe, hnonReps_card]

private theorem card_sat_edgeAssign_eq (G : UrqGraph) (σ : VertexCharge G.numV)
    (hsat : ∃ α₀ : EdgeAssign G.numE, ∀ v : Fin G.numV, vertexParity G α₀ v = σ v) :
    (Finset.univ.filter fun α : EdgeAssign G.numE =>
        ∀ v : Fin G.numV, vertexParity G α v = σ v).card *
      2 ^ (G.numV - urqNumComponents G) = 2 ^ G.numE := by
  let ker := Finset.univ.filter fun α : EdgeAssign G.numE =>
    ∀ v : Fin G.numV, vertexParity G α v = 0
  let Im := Finset.univ.filter fun τ : VertexCharge G.numV =>
    ∀ c : Quotient (urqCompSetoid G), ∑ v ∈ urqCompVertices G c, τ v = 0
  have hfiber : ∀ τ ∈ Im,
      (Finset.univ.filter fun α : EdgeAssign G.numE => vertexParity G α = τ).card = ker.card := by
    intro τ hτ
    obtain ⟨α₀, hα₀⟩ := tseitin_sat_of_component_even_charge G τ (Finset.mem_filter.mp hτ).2
    refine Finset.card_bij (fun α _ => α + α₀) ?_ ?_ ?_
    · intro α hα
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ker] at hα ⊢
      intro v
      rw [vertexParity_add, hα, hα₀ v, zmod2_add_self]
    · intro α₁ _ α₂ _ h
      exact add_right_cancel h
    · intro β hβ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ker] at hβ
      refine ⟨β + α₀, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        funext v
        rw [vertexParity_add, hβ v, zero_add, hα₀ v]
      · funext e; simp [add_assoc, zmod2_add_self]
  have hpart : (Finset.univ : Finset (EdgeAssign G.numE)).card =
      ∑ τ ∈ Im, (Finset.univ.filter fun α : EdgeAssign G.numE => vertexParity G α = τ).card := by
    symm
    rw [← Finset.card_biUnion]
    · congr 1
      ext α
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, iff_true, Im]
      exact ⟨vertexParity G α, fun c => sum_vertexParity_compVertices G c α, rfl⟩
    · intro τ₁ _ τ₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_filter]
      intro α _ h1 h2
      exact hne (h1.symm.trans h2)
  have htot : 2 ^ G.numE = Im.card * ker.card := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hpart
    rw [hpart, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  have hσ_im : σ ∈ Im := by
    obtain ⟨α₀, hα₀⟩ := hsat
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun c => ?_⟩
    calc ∑ v ∈ urqCompVertices G c, σ v
        = ∑ v ∈ urqCompVertices G c, vertexParity G α₀ v :=
          Finset.sum_congr rfl fun v _ => (hα₀ v).symm
      _ = 0 := sum_vertexParity_compVertices G c α₀
  have hfiber_σ : (Finset.univ.filter fun α : EdgeAssign G.numE =>
      ∀ v : Fin G.numV, vertexParity G α v = σ v).card = ker.card := by
    rw [← hfiber σ hσ_im]
    congr 1; ext α; simp [funext_iff]
  rw [htot, card_even_charge_space G, hfiber_σ, mul_comm]

/-- On every graph `G`, `G.numV - urqNumComponents G ≤ G.numE`. -/
theorem urqNumV_sub_numComponents_le_numE (G : UrqGraph) :
    G.numV - urqNumComponents G ≤ G.numE := by
  have hsat : ∃ α₀ : EdgeAssign G.numE, ∀ v : Fin G.numV, vertexParity G α₀ v = 0 :=
    ⟨0, fun v => vertexParity_zero G v⟩
  have hmul := card_sat_edgeAssign_eq G 0 hsat
  have hpos : 0 < (Finset.univ.filter fun α : EdgeAssign G.numE =>
      ∀ v : Fin G.numV, vertexParity G α v = (0 : VertexCharge G.numV) v).card := by
    rw [Finset.card_pos]
    exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => vertexParity_zero G v⟩⟩
  have hle : 2 ^ (G.numV - urqNumComponents G) ≤ 2 ^ G.numE := by
    rw [← hmul]
    exact Nat.le_mul_of_pos_left _ hpos
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle

/-- **Lemma 2 (Glinskih–Itsykson 2017):** If `TS_{G, σ}` is satisfiable on a graph `G` with
`k = urqNumComponents G` connected components, then the number of satisfying Boolean assignments
equals `2 ^ (G.numE + urqNumComponents G - G.numV)`. -/
theorem tseitin_sat_card_eq_two_pow (G : UrqGraph) (σ : VertexCharge G.numV)
    (hsat : ∃ x : Assignment G.numE, evalTseitin G σ x = true) :
    (Finset.univ.filter fun x : Assignment G.numE => evalTseitin G σ x = true).card =
      2 ^ (G.numE + urqNumComponents G - G.numV) := by
  obtain ⟨x₀, hx₀⟩ := hsat
  have hsat' : ∃ α₀ : EdgeAssign G.numE, ∀ v : Fin G.numV, vertexParity G α₀ v = σ v :=
    ⟨assignToEdgeAssign x₀, (evalTseitin_eq_true_iff G σ x₀).mp hx₀⟩
  have hmul := card_sat_edgeAssign_eq G σ hsat'
  have hcard_eq : (Finset.univ.filter fun x : Assignment G.numE => evalTseitin G σ x = true).card =
      (Finset.univ.filter fun α : EdgeAssign G.numE =>
        ∀ v : Fin G.numV, vertexParity G α v = σ v).card := by
    refine Finset.card_bij (fun x _ => assignToEdgeAssign x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, evalTseitin_eq_true_iff] at hx ⊢
      exact hx
    · intro x₁ _ x₂ _ h
      have := congrArg edgeAssignToAssign h
      simpa using this
    · intro α hα
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, evalTseitin_eq_true_iff] at hα ⊢
      exact ⟨edgeAssignToAssign α, by simpa using hα, by simp⟩
  have hsub1 := urqNumV_sub_numComponents_le_numE G
  have hsub2 := urqNumComponents_le_numV G
  have hexp : (G.numE + urqNumComponents G - G.numV) + (G.numV - urqNumComponents G) = G.numE := by
    omega
  have hpow_pos : 0 < 2 ^ (G.numV - urqNumComponents G) := Nat.one_le_two_pow
  rw [hcard_eq]
  have heq : (Finset.univ.filter fun α : EdgeAssign G.numE =>
        ∀ v : Fin G.numV, vertexParity G α v = σ v).card *
      2 ^ (G.numV - urqNumComponents G) =
      2 ^ (G.numE + urqNumComponents G - G.numV) * 2 ^ (G.numV - urqNumComponents G) := by
    rw [hmul, ← Nat.pow_add, hexp]
  exact Nat.eq_of_mul_eq_mul_right hpow_pos heq

/-! ## Section 2: OBDD, `2-BP`, and `1-coNBP` Upper Bounds for `TS_{G, σ}` -/

private theorem xor_two_pow_lt {m n k : ℕ} (hm : m < 2 ^ n) (hk : k < n) :
    m ^^^ 2 ^ k < 2 ^ n :=
  Nat.xor_lt_two_pow hm (Nat.pow_lt_pow_right (by decide) hk)

private theorem eq_of_testBit_fin_eq {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (hall : ∀ idx : Fin n, a.testBit idx.val = b.testBit idx.val) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact hall ⟨i, hi⟩
  · exact Nat.testBit_lt_two_pow
      (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (le_of_not_gt hi))) ▸
      (Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (le_of_not_gt hi)))).symm

private def maskOfFun {n : ℕ} (f : Fin n → Bool) : ℕ :=
  (List.finRange n).foldl (fun acc v => if f v then acc ^^^ 2 ^ v.val else acc) 0

private theorem maskOfFun_foldl_lt {n : ℕ} (f : Fin n → Bool) :
    ∀ (xs : List (Fin n)) (init : ℕ), init < 2 ^ n →
      xs.foldl (fun acc v => if f v then acc ^^^ 2 ^ v.val else acc) init < 2 ^ n
  | [], _, hinit => hinit
  | v :: xs, init, hinit => by
      dsimp only [List.foldl_cons]
      refine maskOfFun_foldl_lt f xs _ ?_
      cases f v
      · exact hinit
      · exact xor_two_pow_lt hinit v.isLt

private theorem testBit_maskOfFun_foldl {n : ℕ} (f : Fin n → Bool) (idx : Fin n) :
    ∀ (xs : List (Fin n)) (init : ℕ), xs.Nodup →
      (xs.foldl (fun acc v => if f v then acc ^^^ 2 ^ v.val else acc) init).testBit idx.val =
        xor (init.testBit idx.val) (if idx ∈ xs then f idx else false)
  | [], init, _ => by simp
  | v :: xs, init, hnd => by
      obtain ⟨hv_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [List.foldl_cons]
      rw [testBit_maskOfFun_foldl f idx xs _ hxs_nd]
      by_cases hvi : v = idx
      · subst hvi
        simp only [List.mem_cons_self, ↓reduceIte, hv_nin]
        cases hfv : f v
        · simp
        · simp [Nat.testBit_xor]
      · have hmem : (idx ∈ v :: xs) ↔ (idx ∈ xs) := by simp [List.mem_cons, Ne.symm hvi]
        simp only [hmem]
        cases hfv : f v
        · rfl
        · simp [Nat.testBit_xor, Fin.val_ne_of_ne hvi]

private theorem testBit_maskOfFun {n : ℕ} (f : Fin n → Bool) (idx : Fin n) :
    (maskOfFun f).testBit idx.val = f idx := by
  dsimp only [maskOfFun]
  rw [testBit_maskOfFun_foldl f idx _ 0 (List.nodup_finRange n)]
  simp [List.mem_finRange]

private def tseitinDFAStep (G : UrqGraph) (lvl : Fin G.numE) (st : Fin (2 ^ G.numV))
    (b : Bool) : Fin (2 ^ G.numV) :=
  if b then
    let u := (G.endpoints lvl).1
    let v := (G.endpoints lvl).2
    ⟨(st.val ^^^ 2 ^ u.val) ^^^ 2 ^ v.val,
      xor_two_pow_lt (xor_two_pow_lt st.isLt u.isLt) v.isLt⟩
  else
    st

private def boolXorList {m : ℕ} (x : Assignment m) : List (Fin m) → Bool
  | [] => false
  | e :: es => xor (x e) (boolXorList x es)

private theorem testBit_tseitinDFAStep_foldl (G : UrqGraph) (x : Assignment G.numE)
    (v : Fin G.numV) :
    ∀ (es : List (Fin G.numE)) (init : Fin (2 ^ G.numV)), es.Nodup →
      (es.foldl (fun s lvl => tseitinDFAStep G lvl s (x lvl)) init).val.testBit v.val =
        xor (init.val.testBit v.val) (boolXorList x (es.filter fun e => decide (G.incident v e)))
  | [], init, _ => by simp [boolXorList]
  | e :: es, init, hnd => by
      obtain ⟨_, hes_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [List.foldl_cons]
      rw [testBit_tseitinDFAStep_foldl G x v es _ hes_nd, List.filter_cons]
      have hne := G.no_loop e
      by_cases hxe : x e = true
      · have hstep : (tseitinDFAStep G e init (x e)).val =
            (init.val ^^^ 2 ^ (G.endpoints e).1.val) ^^^ 2 ^ (G.endpoints e).2.val := by
          simp [tseitinDFAStep, hxe]
        rw [hstep, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow]
        by_cases h1 : (G.endpoints e).1 = v
        · have h2 : (G.endpoints e).2 ≠ v := fun h => hne (h1.trans h.symm)
          have hinc : G.incident v e := Or.inl h1
          simp [h1, Fin.val_ne_of_ne h2, hinc, boolXorList, hxe]
        · by_cases h2 : (G.endpoints e).2 = v
          · have hinc : G.incident v e := Or.inr h2
            simp [Fin.val_ne_of_ne h1, h2, hinc, boolXorList, hxe]
          · have hinc : ¬ G.incident v e := fun h => h.elim h1 h2
            simp [Fin.val_ne_of_ne h1, Fin.val_ne_of_ne h2, hinc]
      · have hxef : x e = false := Bool.eq_false_iff.mpr hxe
        have hstep : tseitinDFAStep G e init (x e) = init := by simp [tseitinDFAStep, hxef]
        rw [hstep]
        by_cases hinc : G.incident v e <;> simp [hinc, boolXorList, hxef]

private theorem xorList_filter_eq_vertexParity (G : UrqGraph) (x : Assignment G.numE)
    (v : Fin G.numV) :
    boolXorList x ((List.finRange G.numE).filter fun e => decide (G.incident v e)) =
      zmod2ToBool (vertexParity G (assignToEdgeAssign x) v) := by
  have h1 : ∀ (es : List (Fin G.numE)), es.Nodup →
      boolToZMod2 (boolXorList x es) = ∑ e ∈ es.toFinset, assignToEdgeAssign x e := by
    intro es hes
    induction es with
    | nil => simp [boolXorList, boolToZMod2]
    | cons e es ih =>
        obtain ⟨he_nin, hes_nd⟩ := List.nodup_cons.mp hes
        rw [List.toFinset_cons, Finset.sum_insert (by simpa using he_nin)]
        dsimp only [boolXorList]
        rw [← ih hes_nd]
        cases hx : x e <;> cases hb : boolXorList x es <;>
          (simp [assignToEdgeAssign, hx, boolToZMod2]; try decide)
  have hnd : ((List.finRange G.numE).filter fun e => decide (G.incident v e)).Nodup :=
    (List.nodup_finRange G.numE).filter _
  have hset : ((List.finRange G.numE).filter fun e => decide (G.incident v e)).toFinset =
      G.incEdges v := by
    ext e
    simp [UrqGraph.mem_incEdges, UrqGraph.incident]
  have h2 := h1 _ hnd
  rw [hset] at h2
  change boolToZMod2 (boolXorList x _) = vertexParity G (assignToEdgeAssign x) v at h2
  rw [← h2, zmod2ToBool_boolToZMod2]

/-- **Proposition 3 (`OBDD` & `1-BP` Upper Bound):** Any Tseitin formula `TS_{G, σ}` over
`n = G.numV` vertices and `m = G.numE` edges is computed by a `WellOrderedOBDD (Equiv.refl _)`
of size `(m + 1) · 2 ^ n` (and hence by a deterministic `WellFormedOneNBP` of the same size). -/
theorem tseitin_obdd_upper_bound (G : UrqGraph) (σ : VertexCharge G.numV) :
    ∃ (D : OBDD G.numE) (N : OneNBP G.numE),
      WellOrderedOBDD (Equiv.refl (Fin G.numE)) D = true ∧
      D.size = (G.numE + 1) * 2 ^ G.numV ∧
      (∀ x : Assignment G.numE, evalOBDD D x = evalTseitin G σ x) ∧
      WellFormedOneNBP N = true ∧ N.isDet = true ∧ N.size = (G.numE + 1) * 2 ^ G.numV ∧
      (∀ x : Assignment G.numE, evalOneNBP N x = evalTseitin G σ x) := by
  let target : ℕ := maskOfFun (fun v => zmod2ToBool (σ v))
  let D : OBDD G.numE :=
    dfaToOBDD (Equiv.refl (Fin G.numE)) (2 ^ G.numV) Nat.one_le_two_pow
      ⟨0, Nat.one_le_two_pow⟩ (fun st => st.val == target) (tseitinDFAStep G)
  let N := obddToOneNBP D
  have hord := wellOrdered_dfaToOBDD (Equiv.refl (Fin G.numE)) (2 ^ G.numV) Nat.one_le_two_pow
    ⟨0, Nat.one_le_two_pow⟩ (fun st => st.val == target) (tseitinDFAStep G)
  have hsz := dfaToOBDD_size (Equiv.refl (Fin G.numE)) (2 ^ G.numV) Nat.one_le_two_pow
    ⟨0, Nat.one_le_two_pow⟩ (fun st => st.val == target) (tseitinDFAStep G)
  have hev : ∀ x : Assignment G.numE, evalOBDD D x = evalTseitin G σ x := by
    intro x
    rw [evalOBDD_dfaToOBDD]
    set finalSt := (List.finRange G.numE).foldl
      (fun s lvl => tseitinDFAStep G lvl s (x (Equiv.refl (Fin G.numE) lvl)))
      (⟨0, Nat.one_le_two_pow⟩ : Fin (2 ^ G.numV))
    have hbit : ∀ v : Fin G.numV,
        finalSt.val.testBit v.val = zmod2ToBool (vertexParity G (assignToEdgeAssign x) v) := by
      intro v
      dsimp only [finalSt]
      simp only [Equiv.refl_apply]
      rw [testBit_tseitinDFAStep_foldl G x v _ _ (List.nodup_finRange G.numE),
        Nat.zero_testBit, Bool.false_xor, xorList_filter_eq_vertexParity]
    have htar_lt : target < 2 ^ G.numV :=
      maskOfFun_foldl_lt _ (List.finRange G.numV) 0 Nat.one_le_two_pow
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, evalTseitin_eq_true_iff]
    constructor
    · intro hst v
      have hv := hbit v
      rw [hst, testBit_maskOfFun] at hv
      have := congrArg boolToZMod2 hv
      simpa using this.symm
    · intro hall
      exact eq_of_testBit_fin_eq finalSt.isLt htar_lt fun v => by
        rw [hbit v, testBit_maskOfFun, hall v]
  have hsp := obddToOneNBP_spec hord
  refine ⟨D, N, hord, hsz, hev, hsp.2.2.1, hsp.2.1, hsp.1.trans hsz, ?_⟩
  intro x
  rw [hsp.2.2.2 x, hev x]

private def tseitinAgendaAux {m : ℕ} (target : Bool) : List (Fin m) → List (Fin m × Option Bool)
  | [] => []
  | [e] => [(e, some target)]
  | e :: rest => (e, none) :: tseitinAgendaAux target rest

private def tseitinAgenda (G : UrqGraph) (σ : VertexCharge G.numV) :
    List (Fin G.numE × Option Bool) :=
  (List.finRange G.numV).flatMap fun v =>
    tseitinAgendaAux (zmod2ToBool (σ v))
      ((List.finRange G.numE).filter fun e => decide (G.incident v e))

private def runAgenda {m : ℕ} (x : Assignment m) : List (Fin m × Option Bool) → Bool → Bool
  | [], _ => true
  | (e, none) :: rest, q => runAgenda x rest (xor q (x e))
  | (e, some tgt) :: rest, q => decide (xor q (x e) = tgt) && runAgenda x rest false

private theorem tseitinAgendaAux_length {m : ℕ} (target : Bool) :
    ∀ es : List (Fin m), (tseitinAgendaAux target es).length = es.length
  | [] => rfl
  | [_] => rfl
  | _ :: e₂ :: rest => by
      simp [tseitinAgendaAux, tseitinAgendaAux_length target (e₂ :: rest)]

private theorem tseitinAgendaAux_map_fst {m : ℕ} (target : Bool) :
    ∀ es : List (Fin m), (tseitinAgendaAux target es).map Prod.fst = es
  | [] => rfl
  | [_] => rfl
  | _ :: e₂ :: rest => by
      dsimp only [tseitinAgendaAux]
      rw [List.map_cons, tseitinAgendaAux_map_fst target (e₂ :: rest)]

private theorem tseitinAgenda_length (G : UrqGraph) (σ : VertexCharge G.numV) :
    (tseitinAgenda G σ).length = 2 * G.numE := by
  dsimp only [tseitinAgenda]
  rw [List.length_flatMap]
  have h1 : ∀ v ∈ List.finRange G.numV,
      (tseitinAgendaAux (zmod2ToBool (σ v))
        ((List.finRange G.numE).filter fun e => decide (G.incident v e))).length =
      G.degree v := by
    intro v _
    rw [tseitinAgendaAux_length]
    have hnd : ((List.finRange G.numE).filter fun e => decide (G.incident v e)).Nodup :=
      (List.nodup_finRange G.numE).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext e
    simp [UrqGraph.mem_incEdges, UrqGraph.incident]
  have hmap : ((List.finRange G.numV).map fun v =>
      (tseitinAgendaAux (zmod2ToBool (σ v))
        ((List.finRange G.numE).filter fun e => decide (G.incident v e))).length).sum =
      ∑ v : Fin G.numV, G.degree v := by
    rw [List.map_congr_left h1]
    clear h1
    have hfin : List.finRange G.numV = List.ofFn id := by
      simp [List.ofFn_id]
    rw [hfin, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [hmap, G.sum_degrees_eq_two_mul_numE]

private theorem tseitinAgenda_count_le_two (G : UrqGraph) (σ : VertexCharge G.numV)
    (e : Fin G.numE) :
    ((tseitinAgenda G σ).map Prod.fst).count e ≤ 2 := by
  have hmap : (tseitinAgenda G σ).map Prod.fst =
      (List.finRange G.numV).flatMap fun v =>
        (List.finRange G.numE).filter fun e' => decide (G.incident v e') := by
    dsimp only [tseitinAgenda]
    rw [List.map_flatMap]
    congr 1; funext v; exact tseitinAgendaAux_map_fst _ _
  rw [hmap]
  have hcnt : ∀ (vs : List (Fin G.numV)), vs.Nodup →
      (vs.flatMap fun v => (List.finRange G.numE).filter fun e' => decide (G.incident v e')).count e =
      (vs.filter fun v => decide (G.incident v e)).length := by
    intro vs hnd
    induction vs with
    | nil => simp
    | cons v vs ih =>
        obtain ⟨_, hvs_nd⟩ := List.nodup_cons.mp hnd
        rw [List.flatMap_cons, List.count_append, ih hvs_nd, List.filter_cons]
        have hcount_nd : ∀ (l : List (Fin G.numE)), l.Nodup →
            l.count e = if e ∈ l then 1 else 0 := by
          intro l hl
          induction l with
          | nil => simp
          | cons a as ih_l =>
              obtain ⟨ha, has⟩ := List.nodup_cons.mp hl
              by_cases hea : e = a
              · subst hea; simp [List.count_cons_self, List.count_eq_zero.mpr ha, ha]
              · rw [List.count_cons_of_ne (Ne.symm hea), ih_l has]; simp [hea]
        have hc_one : ((List.finRange G.numE).filter fun e' => decide (G.incident v e')).count e =
            if G.incident v e then 1 else 0 := by
          have hnd_f : ((List.finRange G.numE).filter fun e' => decide (G.incident v e')).Nodup :=
            (List.nodup_finRange G.numE).filter _
          rw [hcount_nd _ hnd_f]
          simp [List.mem_filter, List.mem_finRange]
        rw [hc_one]
        by_cases hinc : G.incident v e
        · simp [hinc]; omega
        · simp [hinc]
  rw [hcnt _ (List.nodup_finRange G.numV)]
  refine mix_nodup_len_le _ [ (G.endpoints e).1, (G.endpoints e).2 ]
    ((List.nodup_finRange G.numV).filter _) fun v hv => ?_
  have hinc := decide_eq_true_eq.mp (List.mem_filter.mp hv).2
  rcases hinc with h1 | h2
  · simp [h1]
  · simp [h2]

private theorem tseitinAgenda_run_iff (G : UrqGraph) (σ : VertexCharge G.numV)
    (hdeg0 : ∀ v : Fin G.numV, G.degree v = 0 → σ v = 0) (x : Assignment G.numE) :
    runAgenda x (tseitinAgenda G σ) false = evalTseitin G σ x := by
  have hlast_none : ∀ (target : Bool) (es : List (Fin G.numE))
      (rest : List (Fin G.numE × Option Bool)) (p : Bool), es ≠ [] →
      runAgenda x (tseitinAgendaAux target es ++ rest) p =
        (decide (xor p (boolXorList x es) = target) && runAgenda x rest false) := by
    intro target es rest p hne
    induction es generalizing p with
    | nil => exact absurd rfl hne
    | cons a as ih =>
        cases as with
        | nil =>
            simp [tseitinAgendaAux, runAgenda, boolXorList]
        | cons b bs =>
            dsimp only [tseitinAgendaAux, List.cons_append, runAgenda]
            rw [ih (xor p (x a)) (List.cons_ne_nil b bs)]
            congr 2
            simp [boolXorList]
  have hflat : ∀ (vs : List (Fin G.numV)),
      runAgenda x (vs.flatMap fun v =>
        tseitinAgendaAux (zmod2ToBool (σ v))
          ((List.finRange G.numE).filter fun e => decide (G.incident v e))) false = true ↔
      ∀ v ∈ vs, boolXorList x ((List.finRange G.numE).filter fun e => decide (G.incident v e)) =
        zmod2ToBool (σ v) := by
    intro vs
    induction vs with
    | nil => simp [runAgenda]
    | cons v vs ih =>
        rw [List.flatMap_cons]
        set es := (List.finRange G.numE).filter fun e => decide (G.incident v e)
        by_cases hes : es = []
        · have hdeg : G.degree v = 0 := by
            have hnd : es.Nodup := (List.nodup_finRange G.numE).filter _
            have hset : es.toFinset = G.incEdges v := by
              ext e; simp [es, UrqGraph.mem_incEdges, UrqGraph.incident]
            rw [UrqGraph.degree, ← hset, List.toFinset_card_of_nodup hnd, hes, List.length_nil]
          have hσ0 := hdeg0 v hdeg
          have hxes : boolXorList x es = zmod2ToBool (σ v) := by
            rw [hes, hσ0]; simp [boolXorList, zmod2ToBool]
          have hfold_es : tseitinAgendaAux (zmod2ToBool (σ v)) es = [] := by
            rw [hes]; rfl
          change runAgenda x (tseitinAgendaAux (zmod2ToBool (σ v)) es ++ _) false = true ↔ _
          rw [hfold_es, List.nil_append, ih]
          simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨fun h => ⟨hxes, h⟩, fun ⟨_, h⟩ => h⟩
        · rw [hlast_none _ es _ false hes, Bool.and_eq_true, decide_eq_true_eq, Bool.false_xor, ih]
          simp only [List.mem_cons, forall_eq_or_imp]
          rfl
  apply Bool.eq_iff_iff.mpr
  rw [evalTseitin_eq_true_iff]
  dsimp only [tseitinAgenda]
  rw [hflat]
  constructor
  · intro hall v
    have hv := hall v (List.mem_finRange v)
    rw [xorList_filter_eq_vertexParity] at hv
    have := congrArg boolToZMod2 hv
    simpa using this
  · intro hall v _
    rw [xorList_filter_eq_vertexParity, hall v]

/-- **`2-BP` Linear Upper Bound:** For every graph `G` with `0 < G.numE` and charge `σ`,
`evalTseitin G σ` is computed by a deterministic branching program `B : BoolBP G.numE` of size
`≤ 4 * G.numE + 2`, length `≤ 2 * G.numE`, and `B.IsReadK 2`. -/
theorem tseitin_boolBP_linear_upper (G : UrqGraph) (hE : 0 < G.numE)
    (σ : VertexCharge G.numV) :
    ∃ B : BoolBP G.numE,
      B.size ≤ 4 * G.numE + 2 ∧ B.length ≤ 2 * G.numE ∧
      B.IsReadK 2 ∧ B.Computes (evalTseitin G σ) := by
  by_cases hdeg0 : ∀ v : Fin G.numV, G.degree v = 0 → σ v = 0
  · let ag := tseitinAgenda G σ
    let L := ag.length
    have hL : L = 2 * G.numE := tseitinAgenda_length G σ
    let S := 2 * L + 2
    let falseSink : Fin S := ⟨2 * L, by omega⟩
    let trueSink : Fin S := ⟨2 * L + 1, by omega⟩
    let mkState : ℕ → Bool → Fin S := fun i p =>
      if hi : i < L then ⟨2 * i + (if p then 1 else 0), by cases p <;> simp [S] <;> omega⟩
      else trueSink
    let isSinkFn : Fin S → Bool := fun s => decide (2 * L ≤ s.val)
    let defItem : Fin G.numE × Option Bool := (⟨0, hE⟩, none)
    let varFn : Fin S → Fin G.numE := fun s => (ag.getD (s.val / 2) defItem).1
    let nextFn : Fin S → Bool → Fin S := fun s b =>
      let i := s.val / 2
      let p := decide (s.val % 2 = 1)
      let p' := xor p b
      if i < L then
        match (ag.getD i defItem).2 with
        | none => mkState (i + 1) p'
        | some target => if p' == target then mkState (i + 1) false else falseSink
      else s
    have hinv : ∀ (x0 : Assignment G.numE) (t : ℕ), t ≤ L →
        (stepFrom isSinkFn varFn nextFn x0 (mkState 0 false) t = falseSink ∧
          runAgenda x0 ag false = false) ∨
        (∃ p : Bool,
          stepFrom isSinkFn varFn nextFn x0 (mkState 0 false) t = mkState t p ∧
          runAgenda x0 ag false = runAgenda x0 (ag.drop t) p) := by
      intro x0 t ht
      induction t with
      | zero => right; exact ⟨false, rfl, by simp⟩
      | succ t ih =>
          have ht_lt : t < L := by omega
          rcases ih (by omega) with ⟨hf, hrf⟩ | ⟨p, hp, hrun⟩
          · left
            refine ⟨?_, hrf⟩
            dsimp only [stepFrom]
            rw [hf]
            simp [isSinkFn, falseSink]
          · have hst : (stepFrom isSinkFn varFn nextFn x0 (mkState 0 false) t).val =
                2 * t + (if p then 1 else 0) := by
              rw [hp]; simp [mkState, ht_lt]
            have hns : isSinkFn (stepFrom isSinkFn varFn nextFn x0 (mkState 0 false) t) = false := by
              dsimp only [isSinkFn]
              rw [hst, decide_eq_false_iff_not]
              cases p <;> simp <;> omega
            have hdiv : (stepFrom isSinkFn varFn nextFn x0 (mkState 0 false) t).val / 2 = t := by
              rw [hst]; cases p <;> (simp; try omega)
            have hmod : decide ((stepFrom isSinkFn varFn nextFn x0 (mkState 0 false) t).val % 2 = 1) = p := by
              rw [hst]; cases p <;> simp
            have hget_t : ag.getD t defItem = ag[t] := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_lt]
            have hvar : varFn (stepFrom isSinkFn varFn nextFn x0 (mkState 0 false) t) = (ag[t]).1 := by
              dsimp only [varFn]
              rw [hdiv, hget_t]
            have hdrop : ag.drop t = ag[t] :: ag.drop (t + 1) :=
              List.drop_eq_getElem_cons ht_lt
            dsimp only [stepFrom]
            rw [hns]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hnext : nextFn (stepFrom isSinkFn varFn nextFn x0 (mkState 0 false) t)
                (x0 (varFn (stepFrom isSinkFn varFn nextFn x0 (mkState 0 false) t))) =
                match (ag[t]).2 with
                | none => mkState (t + 1) (xor p (x0 (ag[t]).1))
                | some target =>
                    if xor p (x0 (ag[t]).1) == target then mkState (t + 1) false else falseSink := by
              rw [hvar]
              dsimp only [nextFn]
              rw [hdiv, hmod, hget_t]
              simp only [ht_lt, ↓reduceIte]
            rw [hnext]
            rw [hdrop] at hrun
            cases hopt : (ag[t]).2 with
            | none =>
                right
                refine ⟨xor p (x0 (ag[t]).1), rfl, ?_⟩
                rw [hrun]
                rcases hg : ag[t] with ⟨e, o⟩
                rw [hg] at hopt
                dsimp only at hopt
                subst hopt
                rfl
            | some target =>
                by_cases heq : xor p (x0 (ag[t]).1) = target
                · right
                  refine ⟨false, by simp [heq], ?_⟩
                  rw [hrun]
                  rcases hg : ag[t] with ⟨e, o⟩
                  rw [hg] at hopt heq
                  dsimp only at hopt heq
                  subst hopt
                  simp [runAgenda, heq]
                · left
                  refine ⟨by simp [heq], ?_⟩
                  rw [hrun]
                  rcases hg : ag[t] with ⟨e, o⟩
                  rw [hg] at hopt heq
                  dsimp only at hopt heq
                  subst hopt
                  simp [runAgenda, heq]
    let B : BoolBP G.numE :=
      { size := S
        size_pos := by omega
        length := L
        start := mkState 0 false
        isSink := isSinkFn
        var := varFn
        next := nextFn
        out := fun s => decide (s.val = 2 * L + 1)
        halts := fun x => by
          rcases hinv x L (le_refl L) with ⟨hf, _⟩ | ⟨p, hp, _⟩
          · rw [hf]; simp [isSinkFn, falseSink]
          · rw [hp]; simp [mkState, isSinkFn, trueSink] }
    refine ⟨B, by dsimp [B, S]; omega, by dsimp [B]; omega, ?_, ?_⟩
    · intro x e
      let T := (Finset.range B.length).filter
        (fun t => B.isSink (B.stateAt x t) = false ∧ B.var (B.stateAt x t) = e)
      have hsub : T ⊆ (Finset.range L).filter (fun t =>
          ag[t]?.map Prod.fst = some e) := by
        intro t ht
        simp only [T, Finset.mem_filter, Finset.mem_range] at ht ⊢
        refine ⟨ht.1, ?_⟩
        rw [List.getElem?_eq_getElem ht.1, Option.map_some]
        congr 1
        rcases hinv x t (le_of_lt ht.1) with ⟨hf, _⟩ | ⟨p, hp, _⟩
        · exfalso
          have hs : B.isSink (B.stateAt x t) = true := by
            change isSinkFn (stepFrom isSinkFn varFn nextFn x (mkState 0 false) t) = true
            rw [hf]; simp [isSinkFn, falseSink]
          rw [ht.2.1] at hs; cases hs
        · have htL : t < L := ht.1
          have hst : (B.stateAt x t).val / 2 = t := by
            change (stepFrom isSinkFn varFn nextFn x (mkState 0 false) t).val / 2 = t
            rw [hp]
            simp only [mkState, htL, ↓reduceDIte]
            cases p <;> (simp; try omega)
          have hvar : B.var (B.stateAt x t) = (ag[t]).1 := by
            dsimp [B, varFn]
            rw [hst]
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htL]
          rw [← hvar]; exact ht.2.2
      have hcnt : ((Finset.range L).filter (fun t =>
          ag[t]?.map Prod.fst = some e)).card = (ag.map Prod.fst).count e := by
        have hidx : ((Finset.range L).filter (fun t =>
            ag[t]?.map Prod.fst = some e)).card =
            ((List.range L).filter fun t => decide (ag[t]?.map Prod.fst = some e)).length := by
          rw [← List.toFinset_card_of_nodup ((@List.nodup_range L).filter _)]
          congr 1; ext t; simp [List.mem_range]
        rw [hidx]
        have hmap_len : ∀ (xs : List (Fin G.numE × Option Bool)),
            ((List.range xs.length).filter fun t =>
              decide ((getElem? xs t).map Prod.fst = some e)).length =
            (xs.map Prod.fst).count e := by
          intro xs
          induction xs with
          | nil => simp
          | cons a as ih =>
              rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.map_cons,
                List.count_cons]
              have hshift : ((List.map Nat.succ (List.range as.length)).filter fun t =>
                  decide ((getElem? (a :: as) t).map Prod.fst = some e)).length =
                  ((List.range as.length).filter fun t =>
                    decide ((getElem? as t).map Prod.fst = some e)).length := by
                rw [List.filter_map, List.length_map]
                rfl
              by_cases hae : a.1 = e
              · have h0 : decide ((getElem? (a :: as) 0).map Prod.fst = some e) = true := by simp [hae]
                simp only [h0, ↓reduceIte, List.length_cons]
                rw [hshift, ih]
                simp [hae, Nat.add_comm]
              · have h0 : decide ((getElem? (a :: as) 0).map Prod.fst = some e) = false := by simp [hae]
                simp only [h0, Bool.false_eq_true, ↓reduceIte]
                rw [hshift, ih]
                simp [hae]
        exact hmap_len ag
      exact (Finset.card_le_card hsub).trans (hcnt.le.trans (tseitinAgenda_count_le_two G σ e))
    · intro x
      dsimp only [BoolBP.eval]
      rcases hinv x L (le_refl L) with ⟨hf, hrf⟩ | ⟨p, hp, hrun⟩
      · have hout : B.out (B.stateAt x B.length) = false := by
          change B.out (stepFrom isSinkFn varFn nextFn x (mkState 0 false) L) = false
          rw [hf]; simp [B, falseSink]
        rw [hout, ← tseitinAgenda_run_iff G σ hdeg0 x, hrf]
      · have hout : B.out (B.stateAt x B.length) = true := by
          change B.out (stepFrom isSinkFn varFn nextFn x (mkState 0 false) L) = true
          rw [hp]; simp [B, mkState, trueSink]
        have hdrop : ag.drop L = [] := List.drop_of_length_le (le_refl L)
        rw [hdrop] at hrun
        simp only [runAgenda] at hrun
        rw [hout, ← tseitinAgenda_run_iff G σ hdeg0 x, hrun]
  · push Not at hdeg0
    obtain ⟨v₀, hdeg, hσ⟩ := hdeg0
    let B : BoolBP G.numE :=
      { size := 1
        size_pos := Nat.one_pos
        length := 0
        start := ⟨0, Nat.one_pos⟩
        isSink := fun _ => true
        var := fun _ => ⟨0, hE⟩
        next := fun s _ => s
        out := fun _ => false
        halts := fun _ => rfl }
    refine ⟨B, by dsimp [B]; omega, by dsimp [B]; omega, ?_, ?_⟩
    · intro x e; simp [B]
    · intro x
      have hfalse : evalTseitin G σ x = false := by
        apply Bool.eq_false_iff.mpr
        intro ht
        have hv := (evalTseitin_eq_true_iff G σ x).mp ht v₀
        have hemp : G.incEdges v₀ = ∅ := Finset.card_eq_zero.mp hdeg
        simp only [vertexParity, hemp, Finset.sum_empty] at hv
        exact hσ hv.symm
      simpa [B, BoolBP.eval] using hfalse.symm

private def parityPairChain {m : ℕ} (want : Bool) :
    List (Fin m) → List (OneNBPNode m) → List (OneNBPNode m) × ℕ × ℕ
  | [], prev => (prev, if want then 0 else 1, if want then 1 else 0)
  | e :: rest, prev =>
      let (cur, evIdx, odIdx) := parityPairChain want rest prev
      let base := cur.length
      (cur ++ [.branch e evIdx odIdx, .branch e odIdx evIdx], base, base + 1)

private def coNBPGadgetList {m : ℕ} :
    List (List (Fin m) × Bool) → List (OneNBPNode m) → Nat → List (OneNBPNode m) × Nat
  | [], prev, accRoot => (prev, accRoot)
  | (es, target) :: rest, prev, accRoot =>
      let (cur1, r, _) := parityPairChain (!target) es prev
      let combIdx := cur1.length
      let cur2 := cur1 ++ [.orNode accRoot r]
      coNBPGadgetList rest cur2 combIdx

private theorem oneNBPQueriedRun_append_local {m : ℕ} :
    ∀ (xs ys : List (OneNBPNode m)) (prev : List (List (Fin m))),
      oneNBPQueriedRun prev (xs ++ ys) = oneNBPQueriedRun (oneNBPQueriedRun prev xs) ys
  | [], _, _ => rfl
  | _ :: xs, ys, _prev => oneNBPQueriedRun_append_local xs ys _

private theorem oneNBPQueriedRun_length_local {m : ℕ} :
    ∀ (xs : List (OneNBPNode m)) (prev : List (List (Fin m))),
      (oneNBPQueriedRun prev xs).length = prev.length + xs.length
  | [], prev => (Nat.add_zero _).symm
  | x :: xs, prev => by
      simp only [oneNBPQueriedRun, List.length_cons]
      rw [oneNBPQueriedRun_length_local xs _, List.length_append, List.length_singleton]
      omega

private theorem oneNBPQueriedRun_getElem?_prefix_local {m : ℕ} :
    ∀ (xs : List (OneNBPNode m)) (prev : List (List (Fin m))) {i : ℕ},
      i < prev.length → getElem? (oneNBPQueriedRun prev xs) i = prev[i]?
  | [], _, _, _ => rfl
  | x :: xs, prev, i, hi => by
      have hi' : i < (prev ++ [oneNBPNodeVars prev x]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [oneNBPQueriedRun]
      rw [oneNBPQueriedRun_getElem?_prefix_local xs _ hi', List.getElem?_append_left hi]

private theorem evalOneNBPNodes_append_local {m : ℕ} (x : Assignment m)
    (xs ys : List (OneNBPNode m)) (acc : List Bool) :
    evalOneNBPNodes x (xs ++ ys) acc = evalOneNBPNodes x ys (evalOneNBPNodes x xs acc) :=
  List.foldl_append

private theorem evalOneNBPNodes_length_local {m : ℕ} (x : Assignment m) :
    ∀ (xs : List (OneNBPNode m)) (acc : List Bool),
      (evalOneNBPNodes x xs acc).length = acc.length + xs.length
  | [], acc => (Nat.add_zero _).symm
  | nd :: xs, acc => by
      simp only [evalOneNBPNodes, List.foldl_cons]
      rw [show xs.foldl (fun vals nd => vals ++ [nd.evalStep x vals]) (acc ++ [nd.evalStep x acc]) =
          evalOneNBPNodes x xs (acc ++ [nd.evalStep x acc]) from rfl]
      rw [evalOneNBPNodes_length_local x xs _, List.length_append, List.length_singleton,
        List.length_cons]
      omega

private theorem evalOneNBPNodes_getElem?_prefix_local {m : ℕ} (x : Assignment m) :
    ∀ (xs : List (OneNBPNode m)) (acc : List Bool) {i : ℕ},
      i < acc.length → getElem? (evalOneNBPNodes x xs acc) i = acc[i]?
  | [], _, _, _ => rfl
  | nd :: xs, acc, i, hi => by
      have hi' : i < (acc ++ [nd.evalStep x acc]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [evalOneNBPNodes, List.foldl_cons]
      rw [show xs.foldl (fun vals nd => vals ++ [nd.evalStep x vals]) (acc ++ [nd.evalStep x acc]) =
          evalOneNBPNodes x xs (acc ++ [nd.evalStep x acc]) from rfl]
      rw [evalOneNBPNodes_getElem?_prefix_local x xs _ hi', List.getElem?_append_left hi]

private theorem evalOneNBPNodes_getD_snoc {m : ℕ} (x : Assignment m)
    (xs : List (OneNBPNode m)) (nd : OneNBPNode m) :
    (evalOneNBPNodes x (xs ++ [nd]) []).getD xs.length false =
      nd.evalStep x (evalOneNBPNodes x xs []) := by
  rw [evalOneNBPNodes_append_local]
  change (evalOneNBPNodes x xs [] ++ [nd.evalStep x (evalOneNBPNodes x xs [])]).getD xs.length false = _
  have hlen : (evalOneNBPNodes x xs []).length = xs.length := by
    rw [evalOneNBPNodes_length_local, List.length_nil, Nat.zero_add]
  simp [List.getD_eq_getElem?_getD, hlen]

private theorem evalOneNBPNodes_getD_prefix_local {m : ℕ} (x : Assignment m)
    (xs ys : List (OneNBPNode m)) {i : ℕ} (hi : i < xs.length) :
    (evalOneNBPNodes x (xs ++ ys) []).getD i false = (evalOneNBPNodes x xs []).getD i false := by
  rw [evalOneNBPNodes_append_local]
  have hlen : i < (evalOneNBPNodes x xs []).length := by
    rw [evalOneNBPNodes_length_local, List.length_nil, Nat.zero_add]; exact hi
  simp only [List.getD_eq_getElem?_getD]
  rw [evalOneNBPNodes_getElem?_prefix_local x ys _ hlen]

private structure PreCoNBP {m : ℕ} (nodes : List (OneNBPNode m)) : Prop where
  len_ge : 2 ≤ nodes.length
  zero_false : nodes[0]? = some .falseSink
  one_true : nodes[1]? = some .trueSink
  wf_nodes : ∀ i : ℕ, i < nodes.length →
    match nodes.getD i .falseSink with
    | .falseSink => True
    | .trueSink => True
    | .branch v lo hi =>
        lo < i ∧ hi < i ∧
        v ∉ (oneNBPQueriedRun [] nodes).getD lo [] ∧
        v ∉ (oneNBPQueriedRun [] nodes).getD hi []
    | .orNode iL iR => iL < i ∧ iR < i

private theorem preCoNBP_base (m : ℕ) :
    PreCoNBP ([.falseSink, .trueSink] : List (OneNBPNode m)) where
  len_ge := by simp
  zero_false := rfl
  one_true := rfl
  wf_nodes := fun i hi => by
    have : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases this with rfl | rfl <;> trivial

private theorem preCoNBP_take_two {m : ℕ} {nodes : List (OneNBPNode m)} (hp : PreCoNBP nodes) :
    nodes.take 2 = [.falseSink, .trueSink] := by
  rcases nodes with _ | ⟨a, _ | ⟨b, tl⟩⟩
  · have := hp.len_ge; simp at this
  · have := hp.len_ge; simp at this
  · have ha := hp.zero_false
    have hb := hp.one_true
    simp only [List.getElem?_cons_zero] at ha
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hb
    injection ha with ha'; injection hb with hb'
    subst ha'; subst hb'; rfl

private theorem preCoNBP_getD_zero {m : ℕ} {nodes : List (OneNBPNode m)} (hp : PreCoNBP nodes) :
    (oneNBPQueriedRun [] nodes).getD 0 [] = [] := by
  have h0 := preCoNBP_take_two hp
  have hsp : nodes = nodes.take 2 ++ nodes.drop 2 := (List.take_append_drop 2 nodes).symm
  conv_lhs => rw [hsp, oneNBPQueriedRun_append_local, h0]
  rw [List.getD_eq_getElem?_getD, oneNBPQueriedRun_getElem?_prefix_local _ _ (by simp [oneNBPQueriedRun])]
  rfl

private theorem preCoNBP_getD_one {m : ℕ} {nodes : List (OneNBPNode m)} (hp : PreCoNBP nodes) :
    (oneNBPQueriedRun [] nodes).getD 1 [] = [] := by
  have h0 := preCoNBP_take_two hp
  have hsp : nodes = nodes.take 2 ++ nodes.drop 2 := (List.take_append_drop 2 nodes).symm
  conv_lhs => rw [hsp, oneNBPQueriedRun_append_local, h0]
  rw [List.getD_eq_getElem?_getD, oneNBPQueriedRun_getElem?_prefix_local _ _ (by simp [oneNBPQueriedRun])]
  rfl

private theorem preCoNBP_eval_zero {m : ℕ} (x : Assignment m)
    {nodes : List (OneNBPNode m)} (hp : PreCoNBP nodes) :
    (evalOneNBPNodes x nodes []).getD 0 false = false := by
  have h0 := preCoNBP_take_two hp
  have hsp : nodes = nodes.take 2 ++ nodes.drop 2 := (List.take_append_drop 2 nodes).symm
  conv_lhs => rw [hsp]
  rw [evalOneNBPNodes_getD_prefix_local x _ _ (by rw [h0]; simp), h0]
  rfl

private theorem preCoNBP_eval_one {m : ℕ} (x : Assignment m)
    {nodes : List (OneNBPNode m)} (hp : PreCoNBP nodes) :
    (evalOneNBPNodes x nodes []).getD 1 false = true := by
  have h0 := preCoNBP_take_two hp
  have hsp : nodes = nodes.take 2 ++ nodes.drop 2 := (List.take_append_drop 2 nodes).symm
  conv_lhs => rw [hsp]
  rw [evalOneNBPNodes_getD_prefix_local x _ _ (by rw [h0]; simp), h0]
  rfl

private theorem oneNBPQueriedRun_getD_snoc_new {m : ℕ} (nodes : List (OneNBPNode m))
    (nd : OneNBPNode m) :
    (oneNBPQueriedRun [] (nodes ++ [nd])).getD nodes.length [] =
      oneNBPNodeVars (oneNBPQueriedRun [] nodes) nd := by
  rw [oneNBPQueriedRun_append_local]
  change (oneNBPQueriedRun [] nodes ++ [oneNBPNodeVars (oneNBPQueriedRun [] nodes) nd]).getD nodes.length [] = _
  have hlen : (oneNBPQueriedRun [] nodes).length = nodes.length := by
    rw [oneNBPQueriedRun_length_local, List.length_nil, Nat.zero_add]
  simp [List.getD_eq_getElem?_getD, hlen]

private theorem oneNBPQueriedRun_getD_snoc_old {m : ℕ} (nodes : List (OneNBPNode m))
    (nd : OneNBPNode m) {i : ℕ} (hi : i < nodes.length) :
    (oneNBPQueriedRun [] (nodes ++ [nd])).getD i [] = (oneNBPQueriedRun [] nodes).getD i [] := by
  rw [oneNBPQueriedRun_append_local]
  change (oneNBPQueriedRun [] nodes ++ [oneNBPNodeVars (oneNBPQueriedRun [] nodes) nd]).getD i [] = _
  have hlen : i < (oneNBPQueriedRun [] nodes).length := by
    rw [oneNBPQueriedRun_length_local, List.length_nil, Nat.zero_add]; exact hi
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left hlen]

private theorem preCoNBP_snoc_branch {m : ℕ} {nodes : List (OneNBPNode m)} (hp : PreCoNBP nodes)
    (e : Fin m) {lo hi : ℕ} (hlo : lo < nodes.length) (hhi : hi < nodes.length)
    (hnlo : e ∉ (oneNBPQueriedRun [] nodes).getD lo [])
    (hnhi : e ∉ (oneNBPQueriedRun [] nodes).getD hi []) :
    PreCoNBP (nodes ++ [.branch e lo hi]) where
  len_ge := by rw [List.length_append, List.length_singleton]; exact Nat.le_trans hp.len_ge (Nat.le_succ _)
  zero_false := by
    have := hp.len_ge
    rw [List.getElem?_append_left (by omega)]; exact hp.zero_false
  one_true := by
    have := hp.len_ge
    rw [List.getElem?_append_left (by omega)]; exact hp.one_true
  wf_nodes := fun i hi_lt => by
    rw [List.length_append, List.length_singleton] at hi_lt
    by_cases hi_old : i < nodes.length
    · have hget : (nodes ++ [OneNBPNode.branch e lo hi]).getD i .falseSink =
          nodes.getD i .falseSink := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi_old]
      rw [hget]
      have hw := hp.wf_nodes i hi_old
      rcases hdi : nodes.getD i .falseSink with _ | _ | ⟨v, l, r⟩ | ⟨iL, iR⟩
      · trivial
      · trivial
      · rw [hdi] at hw
        dsimp only at hw ⊢
        rcases hw with ⟨hl, hr, hvl, hvr⟩
        rw [oneNBPQueriedRun_getD_snoc_old _ _ (lt_trans hl hi_old),
          oneNBPQueriedRun_getD_snoc_old _ _ (lt_trans hr hi_old)]
        exact ⟨hl, hr, hvl, hvr⟩
      · rw [hdi] at hw; exact hw
    · have hieq : i = nodes.length := by omega
      subst hieq
      have hget : (nodes ++ [OneNBPNode.branch e lo hi]).getD nodes.length .falseSink =
          .branch e lo hi := by
        simp [List.getD_eq_getElem?_getD]
      rw [hget]
      dsimp only
      rw [oneNBPQueriedRun_getD_snoc_old _ _ hlo, oneNBPQueriedRun_getD_snoc_old _ _ hhi]
      exact ⟨hlo, hhi, hnlo, hnhi⟩

private theorem preCoNBP_snoc_or {m : ℕ} {nodes : List (OneNBPNode m)} (hp : PreCoNBP nodes)
    {iL iR : ℕ} (hiL : iL < nodes.length) (hiR : iR < nodes.length) :
    PreCoNBP (nodes ++ [.orNode iL iR]) where
  len_ge := by rw [List.length_append, List.length_singleton]; exact Nat.le_trans hp.len_ge (Nat.le_succ _)
  zero_false := by
    have := hp.len_ge
    rw [List.getElem?_append_left (by omega)]; exact hp.zero_false
  one_true := by
    have := hp.len_ge
    rw [List.getElem?_append_left (by omega)]; exact hp.one_true
  wf_nodes := fun i hi_lt => by
    rw [List.length_append, List.length_singleton] at hi_lt
    by_cases hi_old : i < nodes.length
    · have hget : (nodes ++ [OneNBPNode.orNode iL iR]).getD i .falseSink =
          nodes.getD i .falseSink := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi_old]
      rw [hget]
      have hw := hp.wf_nodes i hi_old
      rcases hdi : nodes.getD i .falseSink with _ | _ | ⟨v, l, r⟩ | ⟨a, b⟩
      · trivial
      · trivial
      · rw [hdi] at hw
        dsimp only at hw ⊢
        rcases hw with ⟨hl, hr, hvl, hvr⟩
        rw [oneNBPQueriedRun_getD_snoc_old _ _ (lt_trans hl hi_old),
          oneNBPQueriedRun_getD_snoc_old _ _ (lt_trans hr hi_old)]
        exact ⟨hl, hr, hvl, hvr⟩
      · rw [hdi] at hw; exact hw
    · have hieq : i = nodes.length := by omega
      subst hieq
      have hget : (nodes ++ [OneNBPNode.orNode iL iR]).getD nodes.length .falseSink =
          .orNode iL iR := by
        simp [List.getD_eq_getElem?_getD]
      rw [hget]
      exact ⟨hiL, hiR⟩

private theorem parityPairChain_spec {m : ℕ} (want : Bool) :
    ∀ (es : List (Fin m)) (prev : List (OneNBPNode m)),
      es.Nodup → PreCoNBP prev →
      let res := parityPairChain want es prev
      ∃ suf : List (OneNBPNode m),
        res.1 = prev ++ suf ∧
        suf.length = 2 * es.length ∧
        PreCoNBP res.1 ∧
        res.2.1 < res.1.length ∧ res.2.2 < res.1.length ∧
        (∀ w ∈ (oneNBPQueriedRun [] res.1).getD res.2.1 [], w ∈ es) ∧
        (∀ w ∈ (oneNBPQueriedRun [] res.1).getD res.2.2 [], w ∈ es) ∧
        ∀ x : Assignment m,
          (evalOneNBPNodes x res.1 []).getD res.2.1 false = decide (boolXorList x es = want) ∧
          (evalOneNBPNodes x res.1 []).getD res.2.2 false = decide (!(boolXorList x es) = want)
  | [], prev, _, hp => by
      dsimp only [parityPairChain]
      refine ⟨[], by simp, by simp, hp, ?_, ?_, ?_, ?_, ?_⟩
      · cases want <;> exact lt_of_lt_of_le (by decide) hp.len_ge
      · cases want <;> exact lt_of_lt_of_le (by decide) hp.len_ge
      · cases want
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [preCoNBP_getD_one hp]; simp
        · simp only [↓reduceIte]; rw [preCoNBP_getD_zero hp]; simp
      · cases want
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [preCoNBP_getD_zero hp]; simp
        · simp only [↓reduceIte]; rw [preCoNBP_getD_one hp]; simp
      · intro x
        cases want
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [preCoNBP_eval_one x hp, preCoNBP_eval_zero x hp]; simp [boolXorList]
        · simp only [↓reduceIte]
          rw [preCoNBP_eval_zero x hp, preCoNBP_eval_one x hp]; simp [boolXorList]
  | e :: rest, prev, hnd, hp => by
      obtain ⟨he_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      obtain ⟨suf, hcur_eq, hsuf_len, hpre_cur, hev_lt, hod_lt, hvars_ev, hvars_od, heval⟩ :=
        parityPairChain_spec want rest prev hrest_nd hp
      dsimp only [parityPairChain]
      set cur := (parityPairChain want rest prev).1
      set evIdx := (parityPairChain want rest prev).2.1
      set odIdx := (parityPairChain want rest prev).2.2
      set n0 : OneNBPNode m := .branch e evIdx odIdx
      set n1 : OneNBPNode m := .branch e odIdx evIdx
      have hpre1 : PreCoNBP (cur ++ [n0]) :=
        preCoNBP_snoc_branch hpre_cur e hev_lt hod_lt
          (fun h => he_nin (hvars_ev e h)) (fun h => he_nin (hvars_od e h))
      have hev_lt1 : evIdx < (cur ++ [n0]).length := by
        rw [List.length_append, List.length_singleton]; exact Nat.lt_trans hev_lt (Nat.lt_succ_self _)
      have hod_lt1 : odIdx < (cur ++ [n0]).length := by
        rw [List.length_append, List.length_singleton]; exact Nat.lt_trans hod_lt (Nat.lt_succ_self _)
      have hpre2 : PreCoNBP (cur ++ [n0, n1]) := by
        rw [show cur ++ [n0, n1] = (cur ++ [n0]) ++ [n1] by simp]
        refine preCoNBP_snoc_branch hpre1 e hod_lt1 hev_lt1 ?_ ?_
        · rw [oneNBPQueriedRun_getD_snoc_old cur n0 hod_lt]; exact fun h => he_nin (hvars_od e h)
        · rw [oneNBPQueriedRun_getD_snoc_old cur n0 hev_lt]; exact fun h => he_nin (hvars_ev e h)
      refine ⟨suf ++ [n0, n1], ?_, ?_, hpre2, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hcur_eq, List.append_assoc]
      · rw [List.length_append, hsuf_len]; simp; omega
      · rw [List.length_append]; simp
      · rw [List.length_append]; simp
      · intro w hw
        rw [show cur ++ [n0, n1] = (cur ++ [n0]) ++ [n1] by simp,
          oneNBPQueriedRun_getD_snoc_old (cur ++ [n0]) n1 (by simp),
          oneNBPQueriedRun_getD_snoc_new cur n0] at hw
        dsimp only [n0, oneNBPNodeVars] at hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact List.mem_cons_self
        · rcases List.mem_append.mp hw' with h1 | h2
          · exact List.mem_cons_of_mem e (hvars_ev w h1)
          · exact List.mem_cons_of_mem e (hvars_od w h2)
      · intro w hw
        rw [show cur ++ [n0, n1] = (cur ++ [n0]) ++ [n1] by simp,
          show cur.length + 1 = (cur ++ [n0]).length by simp,
          oneNBPQueriedRun_getD_snoc_new (cur ++ [n0]) n1] at hw
        dsimp only [n1, oneNBPNodeVars] at hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact List.mem_cons_self
        · rcases List.mem_append.mp hw' with h1 | h2
          · rw [oneNBPQueriedRun_getD_snoc_old cur n0 hod_lt] at h1
            exact List.mem_cons_of_mem e (hvars_od w h1)
          · rw [oneNBPQueriedRun_getD_snoc_old cur n0 hev_lt] at h2
            exact List.mem_cons_of_mem e (hvars_ev w h2)
      · intro x
        have hev_base : (evalOneNBPNodes x (cur ++ [n0, n1]) []).getD cur.length false =
            n0.evalStep x (evalOneNBPNodes x cur []) := by
          rw [show cur ++ [n0, n1] = (cur ++ [n0]) ++ [n1] by simp,
            evalOneNBPNodes_getD_prefix_local x (cur ++ [n0]) [n1] (by simp),
            evalOneNBPNodes_getD_snoc]
        have hev_succ : (evalOneNBPNodes x (cur ++ [n0, n1]) []).getD (cur.length + 1) false =
            n1.evalStep x (evalOneNBPNodes x (cur ++ [n0]) []) := by
          rw [show cur ++ [n0, n1] = (cur ++ [n0]) ++ [n1] by simp,
            show cur.length + 1 = (cur ++ [n0]).length by simp,
            evalOneNBPNodes_getD_snoc]
        have hpe := (heval x).1
        have hpo := (heval x).2
        have hpe1 : (evalOneNBPNodes x (cur ++ [n0]) []).getD evIdx false =
            decide (boolXorList x rest = want) := by
          rw [evalOneNBPNodes_getD_prefix_local x cur [n0] hev_lt, hpe]
        have hpo1 : (evalOneNBPNodes x (cur ++ [n0]) []).getD odIdx false =
            decide (!(boolXorList x rest) = want) := by
          rw [evalOneNBPNodes_getD_prefix_local x cur [n0] hod_lt, hpo]
        rw [hev_base, hev_succ]
        dsimp only [n0, n1, OneNBPNode.evalStep, boolXorList]
        rw [hpe, hpo, hpe1, hpo1]
        by_cases hxe : x e = true
        · by_cases hbr : boolXorList x rest = true
          · cases want <;> simp [hxe, hbr]
          · have hbrf : boolXorList x rest = false := Bool.eq_false_iff.mpr hbr
            cases want <;> simp [hxe, hbrf]
        · have hxef : x e = false := Bool.eq_false_iff.mpr hxe
          by_cases hbr : boolXorList x rest = true
          · cases want <;> simp [hxef, hbr]
          · have hbrf : boolXorList x rest = false := Bool.eq_false_iff.mpr hbr
            cases want <;> simp [hxef, hbrf]

private theorem coNBPGadgetList_spec {m : ℕ} :
    ∀ (gs : List (List (Fin m) × Bool)) (prev : List (OneNBPNode m)) (accRoot : ℕ),
      (∀ item ∈ gs, item.1.Nodup) →
      PreCoNBP prev →
      accRoot < prev.length →
      let res := coNBPGadgetList gs prev accRoot
      res.1.length ≤ prev.length + gs.foldl (fun acc item => acc + (2 * item.1.length + 2)) 0 ∧
      PreCoNBP res.1 ∧
      res.2 < res.1.length ∧
      ∀ x : Assignment m,
        (evalOneNBPNodes x res.1 []).getD res.2 false =
          ((evalOneNBPNodes x prev []).getD accRoot false ||
            gs.any fun item => decide (boolXorList x item.1 = !item.2))
  | [], prev, accRoot, _, hp, hacc => by
      dsimp only [coNBPGadgetList, List.foldl_nil, List.any_nil]
      exact ⟨Nat.le_refl _, hp, hacc, fun _ => by simp⟩
  | (es, target) :: rest, prev, accRoot, hnd, hp, hacc => by
      have hes_nd : es.Nodup := hnd (es, target) List.mem_cons_self
      have hrest_nd : ∀ item ∈ rest, item.1.Nodup :=
        fun item hi => hnd item (List.mem_cons_of_mem _ hi)
      obtain ⟨suf, hcur1_eq, hsuf_len, hpre1, hr_lt, _, _, _, hval1⟩ :=
        parityPairChain_spec (!target) es prev hes_nd hp
      dsimp only [coNBPGadgetList]
      set cur1 := (parityPairChain (!target) es prev).1
      set r := (parityPairChain (!target) es prev).2.1
      have hacc1 : accRoot < cur1.length := by
        rw [hcur1_eq, List.length_append]; exact Nat.lt_of_lt_of_le hacc (Nat.le_add_right _ _)
      set cur2 := cur1 ++ [.orNode accRoot r]
      set combIdx := cur1.length
      have hpre2 : PreCoNBP cur2 := preCoNBP_snoc_or hpre1 hacc1 hr_lt
      have hcomb_lt : combIdx < cur2.length := by simp [cur2, combIdx]
      obtain ⟨ih_len, ih_pre, ih_root, ih_ev⟩ := coNBPGadgetList_spec rest cur2 combIdx hrest_nd hpre2 hcomb_lt
      have hfold : ∀ (l : List (List (Fin m) × Bool)) (init : ℕ),
          l.foldl (fun acc item => acc + (2 * item.1.length + 2)) init =
            init + l.foldl (fun acc item => acc + (2 * item.1.length + 2)) 0 := by
        intro l
        induction l with
        | nil => intro init; simp
        | cons b bs ihb =>
            intro init
            dsimp only [List.foldl_cons]
            rw [ihb (init + (2 * b.1.length + 2)), ihb (0 + (2 * b.1.length + 2))]
            omega
      refine ⟨?_, ih_pre, ih_root, fun x => ?_⟩
      · have hcur2_len : cur2.length ≤ prev.length + (2 * es.length + 2) := by
          simp only [cur2, List.length_append, List.length_singleton, hcur1_eq]
          omega
        dsimp only [List.foldl_cons]
        rw [hfold rest (0 + (2 * es.length + 2))]
        omega
      · rw [ih_ev x]
        have hcomb_ev : (evalOneNBPNodes x cur2 []).getD combIdx false =
            ((evalOneNBPNodes x prev []).getD accRoot false || decide (boolXorList x es = !target)) := by
          rw [show cur2 = cur1 ++ [.orNode accRoot r] from rfl, evalOneNBPNodes_getD_snoc]
          dsimp only [OneNBPNode.evalStep]
          rw [(hval1 x).1, hcur1_eq, evalOneNBPNodes_getD_prefix_local x prev suf hacc]
        rw [hcomb_ev]
        simp only [List.any_cons, Bool.or_assoc]

/-- **`1-coNBP` Linear Upper Bound:** For every graph `G` and charge `σ`, there is a
syntactically read-once `OneNBP G.numE` of size `≤ 4 * G.numE + 2 * G.numV + 2` computing
`!evalTseitin G σ`. -/
theorem tseitin_oneCoNBP_linear_upper (G : UrqGraph) (σ : VertexCharge G.numV) :
    ∃ N : OneNBP G.numE,
      WellFormedOneNBP N = true ∧
      N.size ≤ 4 * G.numE + 2 * G.numV + 2 ∧
      ∀ x : Assignment G.numE, evalOneNBP N x = !evalTseitin G σ x := by
  let gs : List (List (Fin G.numE) × Bool) :=
    (List.finRange G.numV).map fun v =>
      ((List.finRange G.numE).filter fun e => decide (G.incident v e), zmod2ToBool (σ v))
  have hnd : ∀ item ∈ gs, item.1.Nodup := by
    intro item hmem
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hmem
    exact (List.nodup_finRange G.numE).filter _
  let res := coNBPGadgetList gs [.falseSink, .trueSink] 0
  have hspec := coNBPGadgetList_spec gs [.falseSink, .trueSink] 0 hnd (preCoNBP_base G.numE)
    (by simp : 0 < ([OneNBPNode.falseSink, OneNBPNode.trueSink] : List (OneNBPNode G.numE)).length)
  obtain ⟨hlen, hpre, hroot, hev⟩ := hspec
  let N : OneNBP G.numE := { nodes := res.1, root := res.2 }
  have hfold_sum : gs.foldl (fun acc item => acc + (2 * item.1.length + 2)) 0 =
      4 * G.numE + 2 * G.numV := by
    have hgen : ∀ (vs : List (Fin G.numV)) (init : ℕ),
        (vs.map fun v =>
          ((List.finRange G.numE).filter fun e => decide (G.incident v e), zmod2ToBool (σ v))).foldl
          (fun acc item => acc + (2 * item.1.length + 2)) init =
        init + (vs.map fun v => 2 * G.degree v + 2).sum := by
      intro vs
      induction vs with
      | nil => intro init; simp
      | cons v vs ih =>
          intro init
          simp only [List.map_cons, List.foldl_cons, List.sum_cons]
          have hlen_v : ((List.finRange G.numE).filter fun e => decide (G.incident v e)).length =
              G.degree v := by
            have hnd_e : ((List.finRange G.numE).filter fun e => decide (G.incident v e)).Nodup :=
              (List.nodup_finRange G.numE).filter _
            rw [← List.toFinset_card_of_nodup hnd_e]
            congr 1; ext e; simp [UrqGraph.mem_incEdges, UrqGraph.incident]
          rw [hlen_v, ih]
          omega
    rw [show gs = (List.finRange G.numV).map fun v =>
        ((List.finRange G.numE).filter fun e => decide (G.incident v e), zmod2ToBool (σ v)) from rfl,
      hgen, Nat.zero_add]
    have hfin : List.finRange G.numV = List.ofFn id := by simp [List.ofFn_id]
    rw [hfin, List.map_ofFn, List.sum_ofFn]
    calc ∑ i : Fin G.numV, (2 * G.degree (id i) + 2)
        = (∑ v : Fin G.numV, 2 * G.degree v) + (∑ _v : Fin G.numV, 2) := Finset.sum_add_distrib
      _ = 2 * (∑ v : Fin G.numV, G.degree v) + 2 * G.numV := by
          rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            Nat.mul_comm G.numV 2]
      _ = 4 * G.numE + 2 * G.numV := by rw [G.sum_degrees_eq_two_mul_numE]; omega
  refine ⟨N, ?_, ?_, ?_⟩
  · exact wellFormedOneNBP_iff.mpr ⟨hroot, hpre.wf_nodes⟩
  · dsimp only [OneNBP.size, N]
    rw [hfold_sum] at hlen
    simpa [Nat.add_comm] using hlen
  · intro x
    dsimp only [evalOneNBP, N]
    rw [hev x, preCoNBP_eval_zero x (preCoNBP_base G.numE), Bool.false_or]
    apply Bool.eq_iff_iff.mpr
    simp only [gs, List.any_map, List.any_eq_true, Function.comp_def, decide_eq_true_eq,
      List.mem_finRange, true_and]
    constructor
    · rintro ⟨v, hv⟩
      by_cases ht : evalTseitin G σ x = true
      · exfalso
        have hvp := (evalTseitin_eq_true_iff G σ x).mp ht v
        rw [xorList_filter_eq_vertexParity, hvp] at hv
        revert hv; cases zmod2ToBool (σ v) <;> decide
      · simp [Bool.eq_false_iff.mpr ht]
    · intro hne
      have hf : evalTseitin G σ x = false := by
        simpa [Bool.not_eq_true'] using hne
      have hnot : ¬ ∀ v : Fin G.numV, vertexParity G (assignToEdgeAssign x) v = σ v := by
        intro hall
        have ht := (evalTseitin_eq_true_iff G σ x).mpr hall
        rw [ht] at hf; cases hf
      push Not at hnot
      obtain ⟨v, hv⟩ := hnot
      refine ⟨v, ?_⟩
      rw [xorList_filter_eq_vertexParity]
      have hne_b : zmod2ToBool (vertexParity G (assignToEdgeAssign x) v) ≠ zmod2ToBool (σ v) := by
        intro heq
        apply hv
        have := congrArg boolToZMod2 heq
        simpa using this
      revert hne_b
      cases zmod2ToBool (vertexParity G (assignToEdgeAssign x) v) <;>
        cases zmod2ToBool (σ v) <;> decide

/-! ## Section 3: Expander Interface, Internal Edges, & `INW94` Spectral Bridge -/

/-- Set of edges in `G` whose endpoints both lie in `A`. -/
def urqInternalEdges (G : UrqGraph) (A : Finset (Fin G.numV)) : Finset (Fin G.numE) :=
  Finset.univ.filter fun e => (G.endpoints e).1 ∈ A ∧ (G.endpoints e).2 ∈ A

/-- Membership in `urqInternalEdges G A`. -/
@[simp] theorem mem_urqInternalEdges {G : UrqGraph} {A : Finset (Fin G.numV)} {e : Fin G.numE} :
    e ∈ urqInternalEdges G A ↔ (G.endpoints e).1 ∈ A ∧ (G.endpoints e).2 ∈ A := by
  simp [urqInternalEdges]

/-- Double-counting degree identity on `UrqGraph`:
`2 * |E(A)| + |∂(A)| = ∑ v ∈ A, degree(v)`. -/
theorem two_mul_internalEdges_add_edgeBoundary (G : UrqGraph) (A : Finset (Fin G.numV)) :
    2 * (urqInternalEdges G A).card + (G.edgeBoundary A).card = ∑ v ∈ A, G.degree v := by
  have hdeg_sum : ∀ v : Fin G.numV,
      G.degree v = ∑ e : Fin G.numE, (if G.incident v e then 1 else 0) := by
    intro v
    rw [UrqGraph.degree, UrqGraph.incEdges, Finset.card_filter]
  calc
    2 * (urqInternalEdges G A).card + (G.edgeBoundary A).card
        = ∑ e : Fin G.numE,
            ((if e ∈ urqInternalEdges G A then 2 else 0) +
             (if e ∈ G.edgeBoundary A then 1 else 0)) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
            Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.sum_const,
            smul_eq_mul, smul_eq_mul, mul_one, mul_comm (urqInternalEdges G A).card 2]
    _ = ∑ e : Fin G.numE, ∑ v ∈ A, (if G.incident v e then 1 else 0) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          have hno : (G.endpoints e).1 ≠ (G.endpoints e).2 := G.no_loop e
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            nsmul_eq_mul, mul_one]
          by_cases h1 : (G.endpoints e).1 ∈ A <;> by_cases h2 : (G.endpoints e).2 ∈ A
          · have hf : A.filter (fun v => G.incident v e) =
                {(G.endpoints e).1, (G.endpoints e).2} := by
              ext v
              simp only [Finset.mem_filter, UrqGraph.incident, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · rintro ⟨_, hv | hv⟩ <;> [exact Or.inl hv.symm; exact Or.inr hv.symm]
              · rintro (rfl | rfl) <;> [exact ⟨h1, Or.inl rfl⟩; exact ⟨h2, Or.inr rfl⟩]
            rw [hf, Finset.card_pair hno]
            simp [mem_urqInternalEdges, UrqGraph.mem_edgeBoundary, h1, h2]
          · have hf : A.filter (fun v => G.incident v e) = {(G.endpoints e).1} := by
              ext v
              simp only [Finset.mem_filter, UrqGraph.incident, Finset.mem_singleton]
              constructor
              · rintro ⟨hvA, hv | hv⟩
                · exact hv.symm
                · exact absurd (hv ▸ hvA) h2
              · rintro rfl; exact ⟨h1, Or.inl rfl⟩
            rw [hf, Finset.card_singleton]
            simp [mem_urqInternalEdges, UrqGraph.mem_edgeBoundary, h1, h2]
          · have hf : A.filter (fun v => G.incident v e) = {(G.endpoints e).2} := by
              ext v
              simp only [Finset.mem_filter, UrqGraph.incident, Finset.mem_singleton]
              constructor
              · rintro ⟨hvA, hv | hv⟩
                · exact absurd (hv ▸ hvA) h1
                · exact hv.symm
              · rintro rfl; exact ⟨h2, Or.inr rfl⟩
            rw [hf, Finset.card_singleton]
            simp [mem_urqInternalEdges, UrqGraph.mem_edgeBoundary, h1, h2]
          · have hf : A.filter (fun v => G.incident v e) = ∅ := by
              ext v
              simp only [Finset.mem_filter, UrqGraph.incident, Finset.notMem_empty,
                iff_false, not_and]
              rintro hvA (rfl | rfl) <;> [exact h1 hvA; exact h2 hvA]
            rw [hf, Finset.card_empty]
            simp [mem_urqInternalEdges, UrqGraph.mem_edgeBoundary, h1, h2]
    _ = ∑ v ∈ A, ∑ e : Fin G.numE, (if G.incident v e then 1 else 0) := Finset.sum_comm
    _ = ∑ v ∈ A, G.degree v := Finset.sum_congr rfl fun v _ => (hdeg_sum v).symm

/-- **Tseitin Expander Property (`HasTseitinExpanderProp G d α β`):** Captures bounded-degree
loopless graphs `G` satisfying connectivity, Cheeger's edge-expansion inequality with parameter
`((1 - α) / 2) * d`, and the small-set internal-edge bound `(d / 2) * |A| * (|A| / n + α)`
for sets of density at most `β`. -/
structure HasTseitinExpanderProp (G : UrqGraph) (d : ℕ) (α β : ℚ) : Prop where
  -- Degree upper bound `d`.
  bounded_deg : G.IsBoundedDeg d
  -- Connectivity of `G`.
  conn : G.IsConnected
  -- Spectral parameter `α` is nonnegative.
  alpha_nonneg : 0 ≤ α
  -- Spectral parameter `α` is strictly less than `1`.
  alpha_lt_one : α < 1
  -- Density cutoff `β` is positive.
  beta_pos : 0 < β
  -- Cheeger boundary bound for sets of size at most `n / 2`.
  cheeger : ∀ A : Finset (Fin G.numV), 2 * A.card ≤ G.numV →
    ((1 - (α : ℝ)) / 2) * (d : ℝ) * (A.card : ℝ) ≤ ((G.edgeBoundary A).card : ℝ)
  -- Expander-mixing internal-edge bound for small vertex sets of size at most `β * n`.
  internal_le : ∀ A : Finset (Fin G.numV), (A.card : ℝ) ≤ (β : ℝ) * (G.numV : ℝ) →
    ((urqInternalEdges G A).card : ℝ) ≤
      ((d : ℝ) / 2) * (A.card : ℝ) * ((A.card : ℝ) / (G.numV : ℝ) + (α : ℝ))

/-- Construct `HasTseitinExpanderProp G d α β` from bounded degree, Cheeger, and internal-edge
bounds whenever `0 < d`, deriving `G.IsConnected` automatically from Cheeger expansion. -/
theorem hasTseitinExpanderProp_of_bounds {G : UrqGraph} {d : ℕ} {α β : ℚ}
    (hd : 0 < d) (hdeg : G.IsBoundedDeg d)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 0 < β)
    (hcheeg : ∀ A : Finset (Fin G.numV), 2 * A.card ≤ G.numV →
      ((1 - (α : ℝ)) / 2) * (d : ℝ) * (A.card : ℝ) ≤ ((G.edgeBoundary A).card : ℝ))
    (hint : ∀ A : Finset (Fin G.numV), (A.card : ℝ) ≤ (β : ℝ) * (G.numV : ℝ) →
      ((urqInternalEdges G A).card : ℝ) ≤
        ((d : ℝ) / 2) * (A.card : ℝ) * ((A.card : ℝ) / (G.numV : ℝ) + (α : ℝ))) :
    HasTseitinExpanderProp G d α β where
  bounded_deg := hdeg
  conn := by
    refine G.isConnected_of_pos_edgeBoundary fun U hne hproper => ?_
    have hcoeff : 0 < ((1 - (α : ℝ)) / 2) * (d : ℝ) := by
      have hα_r : (α : ℝ) < 1 := by exact_mod_cast hα1
      have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      linarith [mul_pos (by linarith : 0 < (1 - (α : ℝ)) / 2) hd_r]
    by_cases hhalf : 2 * U.card ≤ G.numV
    · have hpos : (0 : ℝ) < (U.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr hne
      have hbd := hcheeg U hhalf
      have hpos_bd : (0 : ℝ) < ((G.edgeBoundary U).card : ℝ) :=
        lt_of_lt_of_le (mul_pos hcoeff hpos) hbd
      exact Finset.card_pos.mp (by exact_mod_cast hpos_bd)
    · have hle : U.card ≤ G.numV := by simpa using Finset.card_le_univ U
      have hcompl_card : Uᶜ.card = G.numV - U.card := by
        rw [Finset.card_compl, Fintype.card_fin]
      have hhalf' : 2 * Uᶜ.card ≤ G.numV := by omega
      have hne' : Uᶜ.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hc
        apply hproper
        exact Finset.eq_univ_iff_forall.mpr fun v => by
          by_contra hv
          exact Finset.notMem_empty v (hc ▸ Finset.mem_compl.mpr hv)
      have hpos : (0 : ℝ) < (Uᶜ.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr hne'
      have hbd := hcheeg Uᶜ hhalf'
      rw [G.edgeBoundary_compl] at hbd
      have hpos_bd : (0 : ℝ) < ((G.edgeBoundary U).card : ℝ) :=
        lt_of_lt_of_le (mul_pos hcoeff hpos) hbd
      exact Finset.card_pos.mp (by exact_mod_cast hpos_bd)
  alpha_nonneg := hα0
  alpha_lt_one := hα1
  beta_pos := hβ
  cheeger := hcheeg
  internal_le := hint

/-- Witness pairing each undirected edge `e : Fin G.numE` of a loopless `UrqGraph` in both
orientations with outgoing labelled darts `(v, l) : Fin G.numV × L` of a `LabelledGraph`. -/
structure SymmetricLooplessPairing {L : Type*} [Fintype L]
    (G : UrqGraph) (d : ℕ) (H : LabelledGraph (Fin G.numV) L) where
  -- Degree matches the label cardinality `d`.
  card_L : Fintype.card L = d
  -- Explicit involution-compatible bijection between oriented edges and `(vertex, label)` darts.
  edgeBij : Fin G.numE × Bool ≃ Fin G.numV × L
  -- False-oriented dart of edge `e` leaves `(G.endpoints e).1` and arrives at `(G.endpoints e).2`.
  left_spec : ∀ e : Fin G.numE,
    (edgeBij (e, false)).1 = (G.endpoints e).1 ∧
    H.nbr (edgeBij (e, false)).1 (edgeBij (e, false)).2 = (G.endpoints e).2
  -- True-oriented dart of edge `e` leaves `(G.endpoints e).2` and arrives at `(G.endpoints e).1`.
  right_spec : ∀ e : Fin G.numE,
    (edgeBij (e, true)).1 = (G.endpoints e).2 ∧
    H.nbr (edgeBij (e, true)).1 (edgeBij (e, true)).2 = (G.endpoints e).1

/-- **Spectral-to-Tseitin Expander Bridge (`isSpectral_hasTseitinExpanderProp`):** Any
`IsSpectral H α` graph (`0 ≤ α < 1`, `0 < d`) paired symmetrically with a loopless `UrqGraph G`
satisfies `HasTseitinExpanderProp G d α β` for every `0 < β`. Cheeger's `(1 - α) / 2` bound is
derived directly from `IsSpectral` via Cauchy–Schwarz (`abs_avg_mul_le`), while the small-set
internal bound is derived via `expander_mixing_sets`. -/
theorem isSpectral_hasTseitinExpanderProp {L : Type*} [Fintype L]
    {G : UrqGraph} {d : ℕ} {H : LabelledGraph (Fin G.numV) L}
    (hn : 0 < G.numV) (hd : 0 < d) (P : SymmetricLooplessPairing G d H)
    {α β : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 0 < β)
    (hspec : IsSpectral H (α : ℝ)) :
    HasTseitinExpanderProp G d α β := by
  have : Nonempty (Fin G.numV) := ⟨⟨0, hn⟩⟩
  have : Nonempty L := Fintype.card_pos_iff.mp (P.card_L.symm ▸ hd)
  have hdeg_reg : ∀ u : Fin G.numV, G.degree u = d := by
    intro u
    rw [UrqGraph.degree, ← P.card_L, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun l _ => (P.edgeBij.symm (u, l)).1) ?_ ?_ ?_
    · intro l _
      rw [UrqGraph.mem_incEdges]
      rcases hpair : P.edgeBij.symm (u, l) with ⟨e, b⟩
      have heq : P.edgeBij (e, b) = (u, l) := by
        rw [← hpair]; exact P.edgeBij.apply_symm_apply (u, l)
      cases b with
      | false => exact Or.inl ((congrArg Prod.fst heq).symm.trans (P.left_spec e).1).symm
      | true => exact Or.inr ((congrArg Prod.fst heq).symm.trans (P.right_spec e).1).symm
    · intro l₁ _ l₂ _ h
      rcases hp1 : P.edgeBij.symm (u, l₁) with ⟨e₁, b₁⟩
      rcases hp2 : P.edgeBij.symm (u, l₂) with ⟨e₂, b₂⟩
      rw [hp1, hp2] at h
      dsimp only at h
      subst h
      have heq1 : P.edgeBij (e₁, b₁) = (u, l₁) := by
        rw [← hp1]; exact P.edgeBij.apply_symm_apply (u, l₁)
      have heq2 : P.edgeBij (e₁, b₂) = (u, l₂) := by
        rw [← hp2]; exact P.edgeBij.apply_symm_apply (u, l₂)
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂
        · rfl
        · exfalso
          have h1 := (congrArg Prod.fst heq1).symm.trans (P.left_spec e₁).1
          have h2 := (congrArg Prod.fst heq2).symm.trans (P.right_spec e₁).1
          exact G.no_loop e₁ (h1.symm.trans h2)
        · exfalso
          have h1 := (congrArg Prod.fst heq1).symm.trans (P.right_spec e₁).1
          have h2 := (congrArg Prod.fst heq2).symm.trans (P.left_spec e₁).1
          exact G.no_loop e₁ (h2.symm.trans h1)
        · rfl
      subst hb
      exact congrArg Prod.snd (heq1.symm.trans heq2)
    · intro e he
      rw [UrqGraph.mem_incEdges] at he
      rcases he with h1 | h2
      · refine ⟨(P.edgeBij (e, false)).2, Finset.mem_univ _, ?_⟩
        have hu : ((P.edgeBij (e, false)).1, (P.edgeBij (e, false)).2) = P.edgeBij (e, false) := rfl
        rw [(P.left_spec e).1, h1] at hu
        rw [hu, P.edgeBij.symm_apply_apply]
      · refine ⟨(P.edgeBij (e, true)).2, Finset.mem_univ _, ?_⟩
        have hu : ((P.edgeBij (e, true)).1, (P.edgeBij (e, true)).2) = P.edgeBij (e, true) := rfl
        rw [(P.right_spec e).1, h2] at hu
        rw [hu, P.edgeBij.symm_apply_apply]
  have hedgeDensity_eq : ∀ A : Finset (Fin G.numV),
      edgeDensity H A A = (2 * ((urqInternalEdges G A).card : ℝ)) / ((G.numV : ℝ) * (d : ℝ)) := by
    intro A
    dsimp only [edgeDensity]
    rw [← avg_prod (f := fun x : Fin G.numV × L => ind A x.1 * ind A (H.nbr x.1 x.2))]
    dsimp only [avg]
    rw [Fintype.card_prod, Fintype.card_fin, P.card_L, Nat.cast_mul]
    congr 1
    rw [← Fintype.sum_equiv P.edgeBij _ (fun x => ind A x.1 * ind A (H.nbr x.1 x.2)) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ e : Fin G.numE,
        (∑ b : Bool, ind A (P.edgeBij (e, b)).1 * ind A (H.nbr (P.edgeBij (e, b)).1 (P.edgeBij (e, b)).2)) =
        if e ∈ urqInternalEdges G A then (2 : ℝ) else 0 := by
      intro e
      rw [Fintype.sum_bool]
      rw [(P.left_spec e).2, (P.left_spec e).1, (P.right_spec e).2, (P.right_spec e).1]
      dsimp only [ind]
      by_cases h1 : (G.endpoints e).1 ∈ A <;> by_cases h2 : (G.endpoints e).2 ∈ A <;>
        (simp [mem_urqInternalEdges, h1, h2]; try norm_num)
    simp_rw [hterm]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring
  have hden_eq : ∀ A : Finset (Fin G.numV), density A = (A.card : ℝ) / (G.numV : ℝ) := by
    intro A
    dsimp only [density, avg, ind]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
      Fintype.card_fin]
  have hn_pos : (0 : ℝ) < (G.numV : ℝ) := by exact_mod_cast hn
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hnd_pos : (0 : ℝ) < (G.numV : ℝ) * (d : ℝ) := mul_pos hn_pos hd_pos
  refine hasTseitinExpanderProp_of_bounds hd (fun v => (hdeg_reg v).le) hα0 hα1 hβ ?_ ?_
  · intro A hhalf
    let g : Fin G.numV → ℝ := fun u => ind A u - density A
    have hg0 : avg g = 0 := by
      dsimp only [g]
      rw [avg_sub, show avg (ind A) = density A from rfl, avg_const, sub_self]
    have hWg0 : avg (walk H g) = 0 := by rw [hspec.2.1 g, hg0]
    have hkey : edgeDensity H A A - density A ^ 2 = avg (fun u => g u * walk H g u) := by
      have hwalk_g : walk H (ind A) = fun u => walk H g u + density A := by
        have hind_eq : ind A = fun x => g x + density A := by funext x; dsimp only [g]; ring
        conv_lhs => rw [hind_eq]
        rw [walk_add, walk_const]
      dsimp only [edgeDensity]
      rw [edge_avg_eq, hwalk_g]
      have e1 : (fun u => ind A u * (walk H g u + density A)) =
          fun u => ind A u * walk H g u + ind A u * density A := by funext u; ring
      have e2 : (fun u => g u * walk H g u) =
          fun u => ind A u * walk H g u - density A * walk H g u := by
        funext u; dsimp only [g]; ring
      rw [e1, avg_add, avg_mul_const, show avg (ind A) = density A from rfl, e2, avg_sub,
        avg_const_mul, hWg0]
      ring
    have hg_sq : avg (fun u => g u ^ 2) = density A * (1 - density A) := by
      have e : (fun u => g u ^ 2) =
          fun u => ind A u ^ 2 + (-2 * density A) * ind A u + density A ^ 2 := by
        funext u; dsimp only [g]; ring
      rw [e, avg_add, avg_add, avg_const_mul, avg_const]
      simp_rw [ind_sq]
      rw [show avg (ind A) = density A from rfl]
      ring
    have hsq_bnd : avg (fun u => g u * walk H g u) ^ 2 ≤
        ((α : ℝ) * avg (fun u => g u ^ 2)) ^ 2 := by
      calc avg (fun u => g u * walk H g u) ^ 2
          ≤ avg (fun u => g u ^ 2) * avg (fun u => walk H g u ^ 2) := avg_mul_sq_le _ _
        _ ≤ avg (fun u => g u ^ 2) * ((α : ℝ) ^ 2 * avg (fun u => g u ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (hspec.2.2 g hg0) (avg_nonneg fun _ => sq_nonneg _)
        _ = ((α : ℝ) * avg (fun u => g u ^ 2)) ^ 2 := by ring
    have hnonneg_rhs : 0 ≤ (α : ℝ) * avg (fun u => g u ^ 2) :=
      mul_nonneg (by exact_mod_cast hα0) (avg_nonneg fun _ => sq_nonneg _)
    have hcs : edgeDensity H A A - density A ^ 2 ≤ (α : ℝ) * (density A * (1 - density A)) := by
      rw [hkey, ← hg_sq]
      exact (abs_le_of_sq_le_sq' hsq_bnd hnonneg_rhs).2
    have hsub_bnd : ((1 - (α : ℝ)) / 2) * density A ≤ density A - edgeDensity H A A := by
      have h1 : density A ≤ 1 / 2 := by
        rw [hden_eq, div_le_iff₀ hn_pos]
        have h2r : 2 * (A.card : ℝ) ≤ (G.numV : ℝ) := by exact_mod_cast hhalf
        linarith
      have hd0 : 0 ≤ density A := density_nonneg A
      have hα1' : 0 ≤ 1 - (α : ℝ) := by
        have : (α : ℝ) < 1 := by exact_mod_cast hα1
        linarith
      have h12 : 1 / 2 ≤ 1 - density A := by linarith
      have h0 : 0 ≤ (1 - (α : ℝ)) * density A := mul_nonneg hα1' hd0
      have hmid : ((1 - (α : ℝ)) / 2) * density A ≤ (1 - (α : ℝ)) * density A * (1 - density A) :=
        calc ((1 - (α : ℝ)) / 2) * density A
            = ((1 - (α : ℝ)) * density A) * (1 / 2) := by ring
          _ ≤ ((1 - (α : ℝ)) * density A) * (1 - density A) := mul_le_mul_of_nonneg_left h12 h0
          _ = (1 - (α : ℝ)) * density A * (1 - density A) := by ring
      linarith
    have hbd_id : ((G.edgeBoundary A).card : ℝ) =
        (G.numV : ℝ) * (d : ℝ) * (density A - edgeDensity H A A) := by
      have htwo := two_mul_internalEdges_add_edgeBoundary G A
      have hsum : ∑ v ∈ A, G.degree v = A.card * d := by
        rw [Finset.sum_congr rfl fun v _ => hdeg_reg v, Finset.sum_const, smul_eq_mul]
      rw [hsum] at htwo
      have htwo_r : 2 * ((urqInternalEdges G A).card : ℝ) + ((G.edgeBoundary A).card : ℝ) =
          (A.card : ℝ) * (d : ℝ) := by exact_mod_cast htwo
      rw [hden_eq, hedgeDensity_eq]
      field_simp
      linarith
    rw [hbd_id]
    have hmul := mul_le_mul_of_nonneg_left hsub_bnd hnd_pos.le
    calc ((1 - (α : ℝ)) / 2) * (d : ℝ) * (A.card : ℝ)
        = (G.numV : ℝ) * (d : ℝ) * (((1 - (α : ℝ)) / 2) * density A) := by
          rw [hden_eq]; field_simp
      _ ≤ (G.numV : ℝ) * (d : ℝ) * (density A - edgeDensity H A A) := hmul
  · intro A _
    have hmix := expander_mixing_sets (expander_mixing_lemma hspec) A A
    have hd0 : 0 ≤ density A := density_nonneg A
    have hedge_le : edgeDensity H A A ≤ density A ^ 2 + (α : ℝ) * density A := by
      have hsqrt : √(density A * density A) = density A := by
        rw [← sq, Real.sqrt_sq hd0]
      rw [hsqrt] at hmix
      linarith [(le_abs_self _).trans hmix]
    rw [hedgeDensity_eq, hden_eq] at hedge_le
    calc ((urqInternalEdges G A).card : ℝ)
        = ((G.numV : ℝ) * (d : ℝ) *
            (2 * ((urqInternalEdges G A).card : ℝ) / ((G.numV : ℝ) * (d : ℝ)))) / 2 := by
          field_simp
      _ ≤ ((G.numV : ℝ) * (d : ℝ) *
            (((A.card : ℝ) / (G.numV : ℝ)) ^ 2 + (α : ℝ) * ((A.card : ℝ) / (G.numV : ℝ)))) / 2 := by
          gcongr
      _ = ((d : ℝ) / 2) * (A.card : ℝ) * ((A.card : ℝ) / (G.numV : ℝ) + (α : ℝ)) := by
          field_simp

/-! ## Section 4: `1-NBP` Lower Bound Engine on Expanders (Theorem 9 & Corollary 20) -/

/-- **Proposition 4 (1):** Any two distinct satisfying assignments of `evalTseitin G σ` differ in
at least `2` edge coordinates. -/
theorem tseitin_sat_hamming_dist_ge_two (G : UrqGraph) (σ : VertexCharge G.numV)
    {x₁ x₂ : Assignment G.numE} (hne : x₁ ≠ x₂)
    (h1 : evalTseitin G σ x₁ = true) (h2 : evalTseitin G σ x₂ = true) :
    2 ≤ (Finset.univ.filter fun e : Fin G.numE => x₁ e ≠ x₂ e).card := by
  let diff := Finset.univ.filter fun e : Fin G.numE => x₁ e ≠ x₂ e
  by_contra hlt
  have hle : diff.card ≤ 1 := by dsimp only [diff] at hlt ⊢; omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1c
  · apply hne
    funext e
    by_contra he
    have hmem : e ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩
    rw [Finset.card_eq_zero.mp h0] at hmem
    exact Finset.notMem_empty e hmem
  · obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp h1c
    have hdiff_only : ∀ e' : Fin G.numE, e' ≠ e → x₁ e' = x₂ e' := by
      intro e' he'
      by_contra hne'
      have hmem : e' ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_univ e', hne'⟩
      rw [he_eq, Finset.mem_singleton] at hmem
      exact he' hmem
    have he_diff : x₁ e ≠ x₂ e := by
      have hmem : e ∈ diff := he_eq ▸ Finset.mem_singleton_self e
      exact (Finset.mem_filter.mp hmem).2
    have ha2 : assignToEdgeAssign x₂ = assignToEdgeAssign x₁ + singleEdgeAssign e := by
      funext e'
      by_cases he' : e' = e
      · subst he'
        have hz : boolToZMod2 (x₂ e') ≠ boolToZMod2 (x₁ e') := fun h => he_diff (by
          have := congrArg zmod2ToBool h
          simpa using this.symm)
        simp only [Pi.add_apply, assignToEdgeAssign, singleEdgeAssign, ↓reduceIte]
        rcases zmod2_eq_zero_or_one (boolToZMod2 (x₁ e')) with ha | ha <;>
          rcases zmod2_eq_zero_or_one (boolToZMod2 (x₂ e')) with hb | hb <;>
          (simp [ha, hb] at hz ⊢; try decide)
      · simp [Pi.add_apply, assignToEdgeAssign, singleEdgeAssign, he', hdiff_only e' he']
    have hv1 := (evalTseitin_eq_true_iff G σ x₁).mp h1 (G.endpoints e).1
    have hv2 := (evalTseitin_eq_true_iff G σ x₂).mp h2 (G.endpoints e).1
    rw [ha2, vertexParity_flip_edge, hv1] at hv2
    have hno : (G.endpoints e).1 ≠ (G.endpoints e).2 := G.no_loop e
    simp only [hno, ↓reduceIte, add_zero] at hv2
    exact absurd hv2 (zmod2_add_one_ne _)

/-- **Proposition 4 (2):** Along any accepting trace `tr : OneNBPTrace N N.root qs` of a
`WellFormedOneNBP N` computing `evalTseitin G σ`, every edge variable `e : Fin G.numE` appears
exactly once (`qs.Nodup ∧ qs.length = G.numE`). -/
theorem oneNBPTrace_queries_all_edges {G : UrqGraph} {σ : VertexCharge G.numV}
    {N : OneNBP G.numE} (hwf : WellFormedOneNBP N = true)
    (hev : ∀ x : Assignment G.numE, evalOneNBP N x = evalTseitin G σ x)
    {qs : List (Fin G.numE)} (tr : OneNBPTrace N N.root qs) {x : Assignment G.numE}
    (hacc : tr.accepts x = true) :
    qs.Nodup ∧ qs.length = G.numE ∧ ∀ e : Fin G.numE, e ∈ qs := by
  have hnd : qs.Nodup := (trace_vars_subset_and_nodup hwf tr).2
  have hall : ∀ e : Fin G.numE, e ∈ qs := by
    intro e
    by_contra he
    let x' : Assignment G.numE := fun e' => if e' = e then !x e else x e'
    have hagree : ∀ w ∈ qs, x' w = x w := fun w hw => by
      have hne : w ≠ e := fun h => he (h ▸ hw)
      simp [x', hne]
    have hacc' : tr.accepts x' = true := (tr.accepts_of_agree_on hagree).trans hacc
    have hx1 : evalTseitin G σ x = true := by
      rw [← hev x]; exact trace_accepts_imp_eval hwf tr hacc
    have hx2 : evalTseitin G σ x' = true := by
      rw [← hev x']; exact trace_accepts_imp_eval hwf tr hacc'
    have hne_x : x ≠ x' := by
      intro heq
      have := congrFun heq e
      cases hxe : x e <;> simp [x', hxe] at this
    have hdist := tseitin_sat_hamming_dist_ge_two G σ hne_x hx1 hx2
    have hsub : (Finset.univ.filter fun e' : Fin G.numE => x e' ≠ x' e') ⊆ {e} := by
      intro e' he'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, x'] at he'
      rw [Finset.mem_singleton]
      by_contra hne'
      exact he' (by simp [hne'])
    have hle : (Finset.univ.filter fun e' : Fin G.numE => x e' ≠ x' e').card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    omega
  have hset : qs.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun e =>
    List.mem_toFinset.mpr (hall e)
  have hlen : qs.length = G.numE := by
    rw [← List.toFinset_card_of_nodup hnd, hset, Finset.card_univ, Fintype.card_fin]
  exact ⟨hnd, hlen, hall⟩

/-- Index-preserving restriction of `G` to the edge subset `K : Finset (Fin G.numE)`. -/
@[reducible] noncomputable def urqRestrictEdges (G : UrqGraph) (K : Finset (Fin G.numE)) : UrqGraph where
  numV := G.numV
  numE := K.card
  endpoints := fun e =>
    G.endpoints ((Fintype.equivFinOfCardEq (Fintype.card_coe K)).symm e).1
  no_loop := fun _e => G.no_loop _

private noncomputable def edgeWalkRestrictMono (G : UrqGraph) {K₁ K₂ : Finset (Fin G.numE)}
    (hsub : K₁ ⊆ K₂) : ∀ {u v : Fin G.numV},
      EdgeWalk (urqRestrictEdges G K₁) u v → EdgeWalk (urqRestrictEdges G K₂) u v
  | _, _, .nil _ => .nil _
  | _, _, @EdgeWalk.cons _ u' w' _ e he rest =>
      let eq1 := Fintype.equivFinOfCardEq (Fintype.card_coe K₁)
      let eq2 := Fintype.equivFinOfCardEq (Fintype.card_coe K₂)
      let e' : Fin K₂.card := eq2 ⟨(eq1.symm e).1, hsub (eq1.symm e).2⟩
      have hend : (urqRestrictEdges G K₂).endpoints e' = (urqRestrictEdges G K₁).endpoints e := by
        dsimp only [urqRestrictEdges, e']; rw [Equiv.symm_apply_apply]
      have he' : ((urqRestrictEdges G K₂).endpoints e').1 = u' ∧
          ((urqRestrictEdges G K₂).endpoints e').2 = w' ∨
          ((urqRestrictEdges G K₂).endpoints e').1 = w' ∧
          ((urqRestrictEdges G K₂).endpoints e').2 = u' := by
        rwa [hend]
      .cons e' he' (edgeWalkRestrictMono G hsub rest)

private theorem urqRestrictEdges_sameComp_mono (G : UrqGraph) {K₁ K₂ : Finset (Fin G.numE)}
    (hsub : K₁ ⊆ K₂) {u v : Fin G.numV}
    (h : urqSameComp (urqRestrictEdges G K₁) u v) :
    urqSameComp (urqRestrictEdges G K₂) u v :=
  let ⟨p⟩ := h
  ⟨edgeWalkRestrictMono G hsub p⟩

private theorem edgeWalkRestrictInsertDecomp (G : UrqGraph) (e₀ : Fin G.numE)
    (K : Finset (Fin G.numE)) :
    ∀ {a b : Fin G.numV}, EdgeWalk (urqRestrictEdges G (insert e₀ K)) a b →
      urqSameComp (urqRestrictEdges G K) a b ∨
      ((urqSameComp (urqRestrictEdges G K) a (G.endpoints e₀).1 ∨
        urqSameComp (urqRestrictEdges G K) a (G.endpoints e₀).2) ∧
       (urqSameComp (urqRestrictEdges G K) b (G.endpoints e₀).1 ∨
        urqSameComp (urqRestrictEdges G K) b (G.endpoints e₀).2))
  | _, _, .nil w => Or.inl (urqSameComp_refl (urqRestrictEdges G K) w)
  | _, _, @EdgeWalk.cons _ u' w' _ e he rest => by
      let G₁ := urqRestrictEdges G K
      let G₂ := urqRestrictEdges G (insert e₀ K)
      let eq1 := Fintype.equivFinOfCardEq (Fintype.card_coe K)
      let eq2 := Fintype.equivFinOfCardEq (Fintype.card_coe (insert e₀ K))
      let u₀ : Fin G.numV := (G.endpoints e₀).1
      let v₀ : Fin G.numV := (G.endpoints e₀).2
      let orig : Fin G.numE := (eq2.symm e).1
      have hend : G₂.endpoints e = G.endpoints orig := rfl
      have ih := edgeWalkRestrictInsertDecomp G e₀ K rest
      by_cases horig : orig = e₀
      · have he0 : ((G.endpoints e₀).1 = u' ∧ (G.endpoints e₀).2 = w') ∨
            ((G.endpoints e₀).1 = w' ∧ (G.endpoints e₀).2 = u') := by
          rwa [← horig, ← hend]
        have huw : (u' = u₀ ∨ u' = v₀) ∧ (w' = u₀ ∨ w' = v₀) := by
          rcases he0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨Or.inl h1.symm, Or.inr h2.symm⟩
          · exact ⟨Or.inr h2.symm, Or.inl h1.symm⟩
        have hua : urqSameComp G₁ u' u₀ ∨ urqSameComp G₁ u' v₀ := by
          rcases huw.1 with rfl | rfl
          · exact Or.inl (urqSameComp_refl G₁ _)
          · exact Or.inr (urqSameComp_refl G₁ _)
        have hwa : urqSameComp G₁ w' u₀ ∨ urqSameComp G₁ w' v₀ := by
          rcases huw.2 with rfl | rfl
          · exact Or.inl (urqSameComp_refl G₁ _)
          · exact Or.inr (urqSameComp_refl G₁ _)
        rcases ih with hwb | ⟨_, hvb⟩
        · refine Or.inr ⟨hua, ?_⟩
          rcases hwa with hw1 | hw2
          · exact Or.inl (urqSameComp_trans G₁ (urqSameComp_symm G₁ hwb) hw1)
          · exact Or.inr (urqSameComp_trans G₁ (urqSameComp_symm G₁ hwb) hw2)
        · exact Or.inr ⟨hua, hvb⟩
      · have horigK : orig ∈ K := by
          rcases Finset.mem_insert.mp (eq2.symm e).2 with h | h
          · exact absurd h horig
          · exact h
        let e₁ : Fin K.card := eq1 ⟨orig, horigK⟩
        have hend1 : G₁.endpoints e₁ = G₂.endpoints e := by
          dsimp only [G₁, G₂, urqRestrictEdges, e₁]
          rw [Equiv.symm_apply_apply]
        have he1 : (G₁.endpoints e₁).1 = u' ∧ (G₁.endpoints e₁).2 = w' ∨
            (G₁.endpoints e₁).1 = w' ∧ (G₁.endpoints e₁).2 = u' := by
          rwa [hend1]
        have huw1 : urqSameComp G₁ u' w' := ⟨.cons e₁ he1 (.nil _)⟩
        rcases ih with hwb | ⟨hwa, hvb⟩
        · exact Or.inl (urqSameComp_trans G₁ huw1 hwb)
        · refine Or.inr ⟨?_, hvb⟩
          rcases hwa with hw1 | hw2
          · exact Or.inl (urqSameComp_trans G₁ huw1 hw1)
          · exact Or.inr (urqSameComp_trans G₁ huw1 hw2)

private theorem urqNumComponents_restrict_insert_le (G : UrqGraph) (e₀ : Fin G.numE)
    (K : Finset (Fin G.numE)) :
    urqNumComponents (urqRestrictEdges G K) ≤
      urqNumComponents (urqRestrictEdges G (insert e₀ K)) + 1 := by
  let G₁ := urqRestrictEdges G K
  let G₂ := urqRestrictEdges G (insert e₀ K)
  let u₀ : Fin G.numV := (G.endpoints e₀).1
  let v₀ : Fin G.numV := (G.endpoints e₀).2
  let mk1 : Fin G.numV → Quotient (urqCompSetoid G₁) := Quotient.mk (urqCompSetoid G₁)
  let to2 : Quotient (urqCompSetoid G₁) → Quotient (urqCompSetoid G₂) :=
    Quotient.lift (Quotient.mk (urqCompSetoid G₂)) fun a b hab =>
      Quotient.sound (urqRestrictEdges_sameComp_mono G (Finset.subset_insert e₀ K) hab)
  let φ : Quotient (urqCompSetoid G₁) → Quotient (urqCompSetoid G₂) ⊕ Unit := fun c =>
    if c = mk1 v₀ then Sum.inr () else Sum.inl (to2 c)
  have hinj : Function.Injective φ := by
    intro c₁ c₂ h
    dsimp only [φ] at h
    by_cases h1 : c₁ = mk1 v₀ <;> by_cases h2 : c₂ = mk1 v₀
    · exact h1.trans h2.symm
    · simp only [h1, h2, ↓reduceIte] at h; cases h
    · simp only [h1, h2, ↓reduceIte] at h; cases h
    · simp only [h1, h2, ↓reduceIte, Sum.inl.injEq] at h
      induction c₁ using Quotient.ind with | _ a₁ =>
      induction c₂ using Quotient.ind with | _ a₂ =>
      have h2eq : Quotient.mk (urqCompSetoid G₂) a₁ = Quotient.mk (urqCompSetoid G₂) a₂ := h
      obtain ⟨p⟩ := Quotient.exact h2eq
      rcases edgeWalkRestrictInsertDecomp G e₀ K p with h1eq | ⟨ha1, ha2⟩
      · exact Quotient.sound h1eq
      · have hau1 : urqSameComp G₁ a₁ u₀ := by
          rcases ha1 with h' | h'
          · exact h'
          · exact absurd (Quotient.sound h') h1
        have hau2 : urqSameComp G₁ a₂ u₀ := by
          rcases ha2 with h' | h'
          · exact h'
          · exact absurd (Quotient.sound h') h2
        exact Quotient.sound (urqSameComp_trans G₁ hau1 (urqSameComp_symm G₁ hau2))
  simpa [urqNumComponents, G₁, G₂, Fintype.card_sum] using Fintype.card_le_of_injective φ hinj

private noncomputable def edgeWalkRestrictUnivTo (G : UrqGraph) :
    ∀ {u v : Fin G.numV}, EdgeWalk (urqRestrictEdges G Finset.univ) u v → EdgeWalk G u v
  | _, _, .nil _ => .nil _
  | _, _, .cons e he rest =>
      let eqU := Fintype.equivFinOfCardEq (Fintype.card_coe (Finset.univ : Finset (Fin G.numE)))
      .cons (eqU.symm e).1 he (edgeWalkRestrictUnivTo G rest)

private noncomputable def edgeWalkToRestrictUniv (G : UrqGraph) :
    ∀ {u v : Fin G.numV}, EdgeWalk G u v → EdgeWalk (urqRestrictEdges G Finset.univ) u v
  | _, _, .nil _ => .nil _
  | _, _, @EdgeWalk.cons _ u' w' _ e he rest =>
      let eqU := Fintype.equivFinOfCardEq (Fintype.card_coe (Finset.univ : Finset (Fin G.numE)))
      let e₁ := eqU ⟨e, Finset.mem_univ e⟩
      have hend : (urqRestrictEdges G Finset.univ).endpoints e₁ = G.endpoints e := by
        dsimp only [urqRestrictEdges, e₁]; rw [Equiv.symm_apply_apply]
      have he' : ((urqRestrictEdges G Finset.univ).endpoints e₁).1 = u' ∧
          ((urqRestrictEdges G Finset.univ).endpoints e₁).2 = w' ∨
          ((urqRestrictEdges G Finset.univ).endpoints e₁).1 = w' ∧
          ((urqRestrictEdges G Finset.univ).endpoints e₁).2 = u' := by
        rwa [hend]
      .cons e₁ he' (edgeWalkToRestrictUniv G rest)

/-- Deleting `D.card` edges from `G` yields at most `urqNumComponents G + D.card` components. -/
theorem urqNumComponents_restrict_compl_le (G : UrqGraph) (D : Finset (Fin G.numE)) :
    urqNumComponents (urqRestrictEdges G Dᶜ) ≤ urqNumComponents G + D.card := by
  induction D using Finset.induction with
  | empty =>
      simp only [Finset.compl_empty, Finset.card_empty, Nat.add_zero]
      let f : Quotient (urqCompSetoid (urqRestrictEdges G Finset.univ)) →
          Quotient (urqCompSetoid G) :=
        Quotient.lift (Quotient.mk (urqCompSetoid G)) fun _ _ ⟨p⟩ =>
          Quotient.sound ⟨edgeWalkRestrictUnivTo G p⟩
      have hinj : Function.Injective f := by
        intro c₁ c₂ h
        induction c₁ using Quotient.ind with | _ a₁ =>
        induction c₂ using Quotient.ind with | _ a₂ =>
        obtain ⟨p⟩ := Quotient.exact (h : Quotient.mk (urqCompSetoid G) a₁ = Quotient.mk _ a₂)
        exact Quotient.sound ⟨edgeWalkToRestrictUniv G p⟩
      exact Fintype.card_le_of_injective f hinj
  | @insert e₀ D he₀ ih =>
      rw [Finset.card_insert_of_notMem he₀]
      have hcomp_eq : Dᶜ = insert e₀ (insert e₀ D)ᶜ := by
        ext e
        simp only [Finset.mem_compl, Finset.mem_insert, not_or]
        by_cases he : e = e₀
        · subst he; simp [he₀]
        · simp [he]
      have hstep := urqNumComponents_restrict_insert_le G e₀ (insert e₀ D)ᶜ
      rw [← hcomp_eq] at hstep
      omega

/-- Maximum number of connected components obtainable by deleting at most `k` edges from `G`. -/
noncomputable def maxComponentsAfterDeleting (G : UrqGraph) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun D : Finset (Fin G.numE) => D.card ≤ k).sup fun D =>
    urqNumComponents (urqRestrictEdges G Dᶜ)

/-- Deleting any edge set `D` of size `≤ k` leaves at most `maxComponentsAfterDeleting G k`
connected components. -/
theorem urqNumComponents_restrict_compl_le_max (G : UrqGraph) {k : ℕ}
    {D : Finset (Fin G.numE)} (hD : D.card ≤ k) :
    urqNumComponents (urqRestrictEdges G Dᶜ) ≤ maxComponentsAfterDeleting G k := by
  dsimp only [maxComponentsAfterDeleting]
  exact Finset.le_sup (f := fun D => urqNumComponents (urqRestrictEdges G Dᶜ))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ D, hD⟩)

/-- **Claim 12 (Glinskih–Itsykson 2017, sorting-free 3-case construction):** For any graph `H`
with `1 < k ≤ n / 4 + 1` components, there exists a union `M` of connected components of `H`
satisfying `k - 1 ≤ M.card` and `2 * M.card ≤ H.numV`. -/
theorem claim_12_union_of_components (H : UrqGraph)
    (hk1 : 1 < urqNumComponents H) (hk4 : urqNumComponents H - 1 ≤ H.numV / 4) :
    ∃ M : Finset (Fin H.numV),
      urqNumComponents H - 1 ≤ M.card ∧ 2 * M.card ≤ H.numV ∧
      ∀ e : Fin H.numE, (H.endpoints e).1 ∈ M ↔ (H.endpoints e).2 ∈ M := by
  let k := urqNumComponents H
  let C : Finset (Quotient (urqCompSetoid H)) := Finset.univ
  let sz : Quotient (urqCompSetoid H) → ℕ := fun c => (urqCompVertices H c).card
  have hsz_pos : ∀ c : Quotient (urqCompSetoid H), 1 ≤ sz c := fun c =>
    Finset.card_pos.mpr (urqCompVertices_nonempty H c)
  have hsum_univ : ∑ c ∈ C, sz c = H.numV := by
    have hdisj : Set.PairwiseDisjoint (C : Set (Quotient (urqCompSetoid H))) (urqCompVertices H) := by
      intro c₁ _ c₂ _ hne
      change Disjoint (urqCompVertices H c₁) (urqCompVertices H c₂)
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [urqCompVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      exact hne (hv1.symm.trans hv2)
    have hbiu : C.biUnion (urqCompVertices H) = Finset.univ := by
      ext v
      simp only [C, Finset.mem_biUnion, Finset.mem_univ, urqCompVertices, Finset.mem_filter,
        true_and, iff_true]
      exact ⟨Quotient.mk (urqCompSetoid H) v, rfl⟩
    have hcard := Finset.card_biUnion hdisj
    rw [hbiu, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard.symm
  have hmk_union : ∀ S : Finset (Quotient (urqCompSetoid H)),
      let M := S.biUnion (urqCompVertices H)
      M.card = ∑ c ∈ S, sz c ∧
      ∀ e : Fin H.numE, (H.endpoints e).1 ∈ M ↔ (H.endpoints e).2 ∈ M := by
    intro S
    have hdisj : Set.PairwiseDisjoint (S : Set (Quotient (urqCompSetoid H))) (urqCompVertices H) := by
      intro c₁ _ c₂ _ hne
      change Disjoint (urqCompVertices H c₁) (urqCompVertices H c₂)
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [urqCompVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      exact hne (hv1.symm.trans hv2)
    refine ⟨Finset.card_biUnion hdisj, fun e => ?_⟩
    have hmk := urqEndpoints_sameComp H e
    simp only [Finset.mem_biUnion, urqCompVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨c, hcS, hc_eq⟩ <;> refine ⟨c, hcS, ?_⟩
    · exact hmk.symm.trans hc_eq
    · exact hmk.trans hc_eq
  by_cases hcase1 : ∃ c₀ ∈ C, k - 1 ≤ sz c₀ ∧ 2 * sz c₀ ≤ H.numV
  · obtain ⟨c₀, _, hlo, hhi⟩ := hcase1
    obtain ⟨hcard, hinv⟩ := hmk_union {c₀}
    refine ⟨({c₀} : Finset _).biUnion (urqCompVertices H), ?_, ?_, hinv⟩
    · simpa [hcard] using hlo
    · simpa [hcard] using hhi
  · by_cases hcase2 : ∃ c₀ ∈ C, H.numV < 2 * sz c₀
    · obtain ⟨c₀, hc₀, hbig⟩ := hcase2
      let S := C.erase c₀
      obtain ⟨hcard, hinv⟩ := hmk_union S
      have hcard_S : S.card = k - 1 := by
        rw [Finset.card_erase_of_mem hc₀, Finset.card_univ]; rfl
      have hsum_add : sz c₀ + ∑ c ∈ S, sz c = H.numV :=
        (Finset.add_sum_erase C sz hc₀).trans hsum_univ
      have hlo : k - 1 ≤ ∑ c ∈ S, sz c := by
        calc k - 1 = ∑ _c ∈ S, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hcard_S]
          _ ≤ ∑ c ∈ S, sz c := Finset.sum_le_sum fun c _ => hsz_pos c
      have hhi : 2 * ∑ c ∈ S, sz c ≤ H.numV := by omega
      exact ⟨S.biUnion (urqCompSetoid H |> fun _ => urqCompVertices H),
        by rw [hcard]; exact hlo, by rw [hcard]; exact hhi, hinv⟩
    · push Not at hcase1 hcase2
      have hsmall : ∀ c ∈ C, sz c < k - 1 := by
        intro c hc
        by_contra hge
        have hle1 : k - 1 ≤ sz c := by omega
        have hle2 : 2 * sz c ≤ H.numV := hcase2 c hc
        have hbad := hcase1 c hc hle1
        omega
      let validS := (Finset.univ : Finset (Finset (Quotient (urqCompSetoid H)))).filter
        fun S => 2 * (∑ c ∈ S, sz c) ≤ H.numV
      have hne_valid : validS.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image validS (fun S => ∑ c ∈ S, sz c) hne_valid
      have hS_le : 2 * (∑ c ∈ S, sz c) ≤ H.numV := (Finset.mem_filter.mp hS_mem).2
      have hS_lt_tot : ∑ c ∈ S, sz c < H.numV := by
        have hk_ge : 2 ≤ H.numV := by
          have : 2 ≤ k := hk1
          exact this.trans (urqNumComponents_le_numV H)
        omega
      have hne_C : ∃ c₁ ∈ C, c₁ ∉ S := by
        by_contra hsub
        push Not at hsub
        have hsub' : C ⊆ S := fun c hc => hsub c hc
        have hle : H.numV ≤ ∑ c ∈ S, sz c :=
          calc H.numV = ∑ c ∈ C, sz c := hsum_univ.symm
            _ ≤ ∑ c ∈ S, sz c := Finset.sum_le_sum_of_subset hsub'
        omega
      obtain ⟨c₁, hc₁C, hc₁_nin⟩ := hne_C
      have hadd_gt : H.numV < 2 * (∑ c ∈ insert c₁ S, sz c) := by
        by_contra hle
        have hmem_ins : insert c₁ S ∈ validS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hmax_le := hS_max (insert c₁ S) hmem_ins
        rw [Finset.sum_insert hc₁_nin] at hmax_le
        have := hsz_pos c₁
        omega
      rw [Finset.sum_insert hc₁_nin] at hadd_gt
      have hc₁_lt := hsmall c₁ hc₁C
      have hlo : k - 1 ≤ ∑ c ∈ S, sz c := by omega
      obtain ⟨hcard, hinv⟩ := hmk_union S
      exact ⟨S.biUnion (urqCompVertices H), by rw [hcard]; exact hlo, by rw [hcard]; exact hS_le, hinv⟩

/-- **Lemma 11 (Glinskih–Itsykson 2017):** Deleting at most `l ≤ n / 4` edges from an expander
`HasTseitinExpanderProp G d α β` (`0 < G.numV`, `0 < d`) produces at most
`2 * l / (d * (1 - α)) + 1` connected components. -/
theorem deletedEdgePrefix_components_bound {G : UrqGraph} {d : ℕ} {α β : ℚ}
    (hexp : HasTseitinExpanderProp G d α β) (hn : 0 < G.numV) (hd : 0 < d)
    {l : ℕ} (hl4 : l ≤ G.numV / 4) {D : Finset (Fin G.numE)} (hD : D.card ≤ l) :
    ((urqNumComponents (urqRestrictEdges G Dᶜ) - 1 : ℕ) : ℝ) ≤
      (2 * (l : ℝ)) / ((d : ℝ) * (1 - (α : ℝ))) := by
  let H := urqRestrictEdges G Dᶜ
  have hk_conn : urqNumComponents G = 1 := urqNumComponents_eq_one_of_isConnected hn hexp.conn
  have hk_le_del : urqNumComponents H ≤ 1 + D.card := by
    have h := urqNumComponents_restrict_compl_le G D
    rw [hk_conn] at h
    exact h
  have h1α_pos : 0 < 1 - (α : ℝ) := by
    have : (α : ℝ) < 1 := by exact_mod_cast hexp.alpha_lt_one
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hden_pos : 0 < (d : ℝ) * (1 - (α : ℝ)) := mul_pos hd_pos h1α_pos
  by_cases hk1 : urqNumComponents H ≤ 1
  · have hsub0 : urqNumComponents H - 1 = 0 := by omega
    rw [hsub0, Nat.cast_zero]
    exact div_nonneg (by positivity) hden_pos.le
  · have hk_gt1 : 1 < urqNumComponents H := by omega
    have hk4 : urqNumComponents H - 1 ≤ H.numV / 4 := by
      change urqNumComponents H - 1 ≤ G.numV / 4
      omega
    obtain ⟨M, hM_lo, hM_hi, hM_inv⟩ := claim_12_union_of_components H hk_gt1 hk4
    have hbd_sub : G.edgeBoundary M ⊆ D := by
      intro e he
      by_contra he_notD
      have he_mem : e ∈ Dᶜ := Finset.mem_compl.mpr he_notD
      let eH : Fin H.numE := (Fintype.equivFinOfCardEq (Fintype.card_coe Dᶜ)) ⟨e, he_mem⟩
      have hend : H.endpoints eH = G.endpoints e := by
        dsimp only [H, urqRestrictEdges, eH]
        rw [Equiv.symm_apply_apply]
      have hinv_e := hM_inv eH
      rw [hend] at hinv_e
      rw [UrqGraph.mem_edgeBoundary] at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (hinv_e.mp h1)
      · exact h1 (hinv_e.mpr h2)
    have hbd_le_l : ((G.edgeBoundary M).card : ℝ) ≤ (l : ℝ) := by
      exact_mod_cast (Finset.card_le_card hbd_sub).trans hD
    have hcheeg := hexp.cheeger M hM_hi
    have hM_r : ((urqNumComponents H - 1 : ℕ) : ℝ) ≤ (M.card : ℝ) := by exact_mod_cast hM_lo
    have hcoeff_nn : 0 ≤ ((1 - (α : ℝ)) / 2) * (d : ℝ) := by positivity
    have h1 : ((1 - (α : ℝ)) / 2) * (d : ℝ) * ((urqNumComponents H - 1 : ℕ) : ℝ) ≤ (l : ℝ) := by
      calc ((1 - (α : ℝ)) / 2) * (d : ℝ) * ((urqNumComponents H - 1 : ℕ) : ℝ)
          ≤ ((1 - (α : ℝ)) / 2) * (d : ℝ) * (M.card : ℝ) := mul_le_mul_of_nonneg_left hM_r hcoeff_nn
        _ ≤ ((G.edgeBoundary M).card : ℝ) := hcheeg
        _ ≤ (l : ℝ) := hbd_le_l
    rw [le_div_iff₀ hden_pos]
    linarith

/-- **Lemma 11 (Maximal Form):** Under the hypotheses of `deletedEdgePrefix_components_bound`,
`maxComponentsAfterDeleting G l - 1 ≤ 2 * l / (d * (1 - α))`. -/
theorem maxComponentsAfterDeleting_le {G : UrqGraph} {d : ℕ} {α β : ℚ}
    (hexp : HasTseitinExpanderProp G d α β) (hn : 0 < G.numV) (hd : 0 < d)
    {l : ℕ} (hl4 : l ≤ G.numV / 4) :
    ((maxComponentsAfterDeleting G l - 1 : ℕ) : ℝ) ≤
      (2 * (l : ℝ)) / ((d : ℝ) * (1 - (α : ℝ))) := by
  let S := Finset.univ.filter fun D : Finset (Fin G.numE) => D.card ≤ l
  have hne : S.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨D, hD, hmax⟩ := Finset.exists_mem_eq_sup S hne fun D =>
    urqNumComponents (urqRestrictEdges G Dᶜ)
  have hmax_eq : maxComponentsAfterDeleting G l = urqNumComponents (urqRestrictEdges G Dᶜ) := hmax
  rw [hmax_eq]
  exact deletedEdgePrefix_components_bound hexp hn hd hl4 (Finset.mem_filter.mp hD).2

private noncomputable def restrictAssign {G : UrqGraph} (K : Finset (Fin G.numE))
    (x : Assignment G.numE) : Assignment (urqRestrictEdges G K).numE :=
  fun e => x ((Fintype.equivFinOfCardEq (Fintype.card_coe K)).symm e).1

private lemma vertexParity_restrictEdges_add (G : UrqGraph) (K : Finset (Fin G.numE))
    (x : Assignment G.numE) (v : Fin G.numV) :
    vertexParity (urqRestrictEdges G K) (assignToEdgeAssign (restrictAssign K x)) v +
      vertexParity (urqRestrictEdges G Kᶜ) (assignToEdgeAssign (restrictAssign Kᶜ x)) v =
    vertexParity G (assignToEdgeAssign x) v := by
  have hsum_set : ∀ S : Finset (Fin G.numE),
      vertexParity (urqRestrictEdges G S) (assignToEdgeAssign (restrictAssign S x)) v =
        ∑ e ∈ (G.incEdges v ∩ S), assignToEdgeAssign x e := by
    intro S
    let eqS := Fintype.equivFinOfCardEq (Fintype.card_coe S)
    dsimp only [vertexParity]
    refine Finset.sum_bij (fun e _ => (eqS.symm e).1) ?_ ?_ ?_ ?_
    · intro e he
      rw [UrqGraph.mem_incEdges] at he
      exact Finset.mem_inter.mpr ⟨by rw [UrqGraph.mem_incEdges]; exact he, (eqS.symm e).2⟩
    · intro e₁ _ e₂ _ h
      exact eqS.symm.injective (Subtype.ext h)
    · intro e he
      rcases Finset.mem_inter.mp he with ⟨hv, hS⟩
      refine ⟨eqS ⟨e, hS⟩, ?_, by rw [Equiv.symm_apply_apply]⟩
      rw [UrqGraph.mem_incEdges] at hv ⊢
      dsimp only [urqRestrictEdges]
      change ((G.endpoints (eqS.symm (eqS ⟨e, hS⟩)).1).1 = v ∨
        (G.endpoints (eqS.symm (eqS ⟨e, hS⟩)).1).2 = v)
      rwa [Equiv.symm_apply_apply]
    · intro e _
      rfl
  rw [hsum_set K, hsum_set Kᶜ]
  have hdisj : Disjoint (G.incEdges v ∩ K) (G.incEdges v ∩ Kᶜ) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
  have hunion : (G.incEdges v ∩ K) ∪ (G.incEdges v ∩ Kᶜ) = G.incEdges v := by
    ext e
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
    tauto
  rw [← Finset.sum_union hdisj, hunion]
  rfl

/-- **Corollary 20 (`arbitrary_graph_oneNBP_lb`, `[P2-GI17-SPLIT]` bucket counting):**
For any connected graph `G` with `0 < G.numV`, satisfiable charge `σ`, `WellFormedOneNBP N`
computing `evalTseitin G σ`, and split depth `l ≤ G.numE`,
`2 ^ (G.numV + 1 - maxComponentsAfterDeleting G (G.numE - l) - maxComponentsAfterDeleting G l) ≤ N.size`.
No minimality or level assumptions on `N` are required. -/
theorem arbitrary_graph_oneNBP_lb {G : UrqGraph} {σ : VertexCharge G.numV}
    (hn : 0 < G.numV) (hconn : G.IsConnected)
    (hsat : ∃ x : Assignment G.numE, evalTseitin G σ x = true)
    {N : OneNBP G.numE} (hwf : WellFormedOneNBP N = true)
    (hev : ∀ x : Assignment G.numE, evalOneNBP N x = evalTseitin G σ x)
    {l : ℕ} (hl : l ≤ G.numE) :
    2 ^ (G.numV + 1 - maxComponentsAfterDeleting G (G.numE - l) -
      maxComponentsAfterDeleting G l) ≤ N.size := by
  let SatG := Finset.univ.filter fun x : Assignment G.numE => evalTseitin G σ x = true
  have hSat_card : SatG.card = 2 ^ (G.numE + 1 - G.numV) := by
    rw [← urqNumComponents_eq_one_of_isConnected hn hconn]
    exact tseitin_sat_card_eq_two_pow G σ hsat
  let W : Assignment G.numE → Prop := fun x => evalTseitin G σ x = true
  have htr : ∀ x (hx : W x),
      Σ (qs : List (Fin G.numE)) (tr : OneNBPTrace N N.root qs),
        PLift (tr.accepts x = true ∧ qs.Nodup ∧ qs.length = G.numE ∧ ∀ e, e ∈ qs) := by
    intro x hx
    have hevx : evalOneNBP N x = true := (hev x).trans hx
    let hex := Classical.choose (extractAcceptingTrace hwf x hevx)
    have hsp := Classical.choose_spec (extractAcceptingTrace hwf x hevx)
    let tr := Classical.choose hsp
    have hacc : tr.accepts x = true := Classical.choose_spec hsp
    have hq := oneNBPTrace_queries_all_edges hwf hev tr hacc
    exact ⟨hex, tr, ⟨hacc, hq⟩⟩
  let sp : ∀ x (hx : W x),
      Σ (mid : Fin N.size) (qs₁ qs₂ : List (Fin G.numE))
        (pre : OneNBPPrefix N N.root mid.val qs₁) (suf : OneNBPTrace N mid.val qs₂),
        PLift (qs₁.Nodup ∧ qs₁.length = l ∧ qs₂.length = G.numE - l ∧
          (∀ e, e ∈ qs₁ ∨ e ∈ qs₂) ∧
          pre.accepts x = true ∧ suf.accepts x = true) := by
    intro x hx
    rcases htr x hx with ⟨qs, tr, ⟨hacc, hnd, hlen, hall⟩⟩
    have hfilt_id : ∀ xs : List (Fin G.numE), xs.filter (fun _ => true) = xs := fun xs => by
      induction xs with
      | nil => rfl
      | cons a as ih => simp [ih]
    have hle_filt : l ≤ (qs.filter fun _ => true).length := by
      rw [hfilt_id, hlen]; exact hl
    rcases splitTraceAtCount (fun _ => true) tr l hle_filt with
      ⟨mid, qs₁, qs₂, pre, suf, ⟨hsplit, hcnt, hmid_lt, hacc2⟩⟩
    have hq1_len : qs₁.length = l := by rwa [hfilt_id] at hcnt
    have hq_nd : qs₁.Nodup := by
      rw [hsplit] at hnd
      exact (List.nodup_append.mp hnd).1
    have hq2_len : qs₂.length = G.numE - l := by
      have := congrArg List.length hsplit
      rw [hlen, List.length_append, hq1_len] at this
      omega
    have hall2 : ∀ e, e ∈ qs₁ ∨ e ∈ qs₂ := fun e => by
      have := hall e
      rw [hsplit] at this
      exact List.mem_append.mp this
    exact ⟨⟨mid, hmid_lt⟩, qs₁, qs₂, pre, suf,
      ⟨hq_nd, hq1_len, hq2_len, hall2, hacc2 x hacc⟩⟩
  let midOf : ∀ x (hx : W x), ℕ := fun x hx => (sp x hx).1.val
  let qs1Of : ∀ x (hx : W x), List (Fin G.numE) := fun x hx => (sp x hx).2.1
  let qs2Of : ∀ x (hx : W x), List (Fin G.numE) := fun x hx => (sp x hx).2.2.1
  let preOf : ∀ x (hx : W x), OneNBPPrefix N N.root (midOf x hx) (qs1Of x hx) :=
    fun x hx => (sp x hx).2.2.2.1
  let sufOf : ∀ x (hx : W x), OneNBPTrace N (midOf x hx) (qs2Of x hx) :=
    fun x hx => (sp x hx).2.2.2.2.1
  have hpre_acc : ∀ x (hx : W x), (preOf x hx).accepts x = true :=
    fun x hx => (sp x hx).2.2.2.2.2.1.2.2.2.2.1
  have hsuf_acc : ∀ x (hx : W x), (sufOf x hx).accepts x = true :=
    fun x hx => (sp x hx).2.2.2.2.2.1.2.2.2.2.2
  let k₁ := maxComponentsAfterDeleting G (G.numE - l)
  let k₂ := maxComponentsAfterDeleting G l
  by_cases hk_triv : G.numV + 1 ≤ k₁ + k₂
  · have hsub0 : G.numV + 1 - k₁ - k₂ = 0 := by omega
    rw [hsub0, pow_zero]
    have hroot : N.root < N.nodes.length := (wellFormedOneNBP_iff.mp hwf).1
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) hroot
  · have hbucket : ∀ mid : Fin N.size,
        (SatG.filter fun x => ∃ hx : W x, midOf x hx = mid.val).card ≤
          2 ^ (G.numE + k₁ + k₂ - 2 * G.numV) := by
      intro mid
      let B := SatG.filter fun x => ∃ hx : W x, midOf x hx = mid.val
      change B.card ≤ 2 ^ (G.numE + k₁ + k₂ - 2 * G.numV)
      by_cases hB : B = ∅
      · rw [hB, Finset.card_empty]; exact Nat.zero_le _
      · obtain ⟨x₀, hx₀B⟩ := Finset.nonempty_iff_ne_empty.mpr hB
        obtain ⟨hx₀Sat, hx₀W, hmid₀⟩ := Finset.mem_filter.mp hx₀B
        obtain ⟨L, hL1, hL2, hLmix⟩ := oneNBP_rectangle_cover_of_split hwf midOf qs1Of qs2Of
          preOf sufOf hpre_acc hsuf_acc mid.val
        have hL_eq : L = (qs1Of x₀ hx₀W).toFinset := by
          ext e
          constructor
          · intro heL
            have hall := (sp x₀ hx₀W).2.2.2.2.2.1.2.2.2.1 e
            rcases hall with h1 | h2
            · exact List.mem_toFinset.mpr h1
            · exact absurd heL (hL2 x₀ hx₀W hmid₀ e h2)
          · intro heq
            exact hL1 x₀ hx₀W hmid₀ e (List.mem_toFinset.mp heq)
        have hL_card : L.card = l := by
          rw [hL_eq, List.toFinset_card_of_nodup (sp x₀ hx₀W).2.2.2.2.2.1.1]
          exact (sp x₀ hx₀W).2.2.2.2.2.1.2.1
        have hLc_card : Lᶜ.card = G.numE - l := by
          rw [Finset.card_compl, Fintype.card_fin, hL_card]
        let G_L := urqRestrictEdges G L
        let G_Lc := urqRestrictEdges G Lᶜ
        let τ₀ : VertexCharge G.numV :=
          vertexParity G_L (assignToEdgeAssign (restrictAssign L x₀))
        let τ₀c : VertexCharge G.numV := fun v => σ v - τ₀ v
        have hsatL : ∃ y : Assignment G_L.numE, evalTseitin G_L τ₀ y = true :=
          ⟨restrictAssign L x₀, (evalTseitin_eq_true_iff G_L τ₀ _).mpr fun _ => rfl⟩
        have hsatLc : ∃ y : Assignment G_Lc.numE, evalTseitin G_Lc τ₀c y = true := by
          refine ⟨restrictAssign Lᶜ x₀, (evalTseitin_eq_true_iff G_Lc τ₀c _).mpr fun v => ?_⟩
          have hv := (evalTseitin_eq_true_iff G σ x₀).mp hx₀W v
          have hadd := vertexParity_restrictEdges_add G L x₀ v
          dsimp only [τ₀c, τ₀]
          rw [← hv, ← hadd]
          ring
        have hB_sub : ∀ x ∈ B,
            evalTseitin G_L τ₀ (restrictAssign L x) = true ∧
            evalTseitin G_Lc τ₀c (restrictAssign Lᶜ x) = true := by
          intro x hxB
          obtain ⟨hxSat, hxW, hmidx⟩ := Finset.mem_filter.mp hxB
          let x_mix : Assignment G.numE := fun e => if e ∈ L then x e else x₀ e
          have hmix_sat : evalTseitin G σ x_mix = true := by
            rw [← hev x_mix]
            exact hLmix x hxW x₀ hx₀W hmidx hmid₀
          have hL_agree : restrictAssign L x_mix = restrictAssign L x := by
            funext e
            dsimp only [restrictAssign, x_mix]
            have heL : ((Fintype.equivFinOfCardEq (Fintype.card_coe L)).symm e).1 ∈ L :=
              ((Fintype.equivFinOfCardEq (Fintype.card_coe L)).symm e).2
            simp [heL]
          have hLc_agree : restrictAssign Lᶜ x_mix = restrictAssign Lᶜ x₀ := by
            funext e
            dsimp only [restrictAssign, x_mix]
            have heLc : ((Fintype.equivFinOfCardEq (Fintype.card_coe Lᶜ)).symm e).1 ∉ L :=
              Finset.mem_compl.mp ((Fintype.equivFinOfCardEq (Fintype.card_coe Lᶜ)).symm e).2
            simp [heLc]
          have hL_ev : evalTseitin G_L τ₀ (restrictAssign L x) = true := by
            rw [evalTseitin_eq_true_iff]
            intro v
            have hm := (evalTseitin_eq_true_iff G σ x_mix).mp hmix_sat v
            have h0 := (evalTseitin_eq_true_iff G σ x₀).mp hx₀W v
            have haddm := vertexParity_restrictEdges_add G L x_mix v
            have hadd0 := vertexParity_restrictEdges_add G L x₀ v
            rw [hL_agree, hLc_agree] at haddm
            rw [hm] at haddm
            rw [h0] at hadd0
            exact add_right_cancel (haddm.trans hadd0.symm)
          refine ⟨hL_ev, ?_⟩
          rw [evalTseitin_eq_true_iff]
          intro v
          have hx_v := (evalTseitin_eq_true_iff G σ x).mp hxW v
          have hadd := vertexParity_restrictEdges_add G L x v
          have hL_v := (evalTseitin_eq_true_iff G_L τ₀ (restrictAssign L x)).mp hL_ev v
          dsimp only [τ₀c]
          rw [hL_v] at hadd
          rw [← hx_v, ← hadd]
          ring
        let SatL := Finset.univ.filter fun y : Assignment G_L.numE => evalTseitin G_L τ₀ y = true
        let SatLc := Finset.univ.filter fun y : Assignment G_Lc.numE => evalTseitin G_Lc τ₀c y = true
        have hinj : B.card ≤ (SatL ×ˢ SatLc).card := by
          refine Finset.card_le_card_of_injOn (fun x => (restrictAssign L x, restrictAssign Lᶜ x))
            (fun x hx => Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hB_sub x hx).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hB_sub x hx).2⟩⟩) ?_
          intro x₁ _ x₂ _ h
          obtain ⟨hl_eq, hlc_eq⟩ := Prod.ext_iff.mp h
          funext e
          by_cases he : e ∈ L
          · let eqL := Fintype.equivFinOfCardEq (Fintype.card_coe L)
            have hcon := congrFun hl_eq (eqL ⟨e, he⟩)
            dsimp only [restrictAssign, eqL] at hcon
            rw [Equiv.symm_apply_apply] at hcon
            exact hcon
          · let eqLc := Fintype.equivFinOfCardEq (Fintype.card_coe Lᶜ)
            have hcon := congrFun hlc_eq (eqLc ⟨e, Finset.mem_compl.mpr he⟩)
            dsimp only [restrictAssign, eqLc] at hcon
            rw [Equiv.symm_apply_apply] at hcon
            exact hcon
        rw [Finset.card_product, tseitin_sat_card_eq_two_pow G_L τ₀ hsatL,
          tseitin_sat_card_eq_two_pow G_Lc τ₀c hsatLc, ← pow_add] at hinj
        have hcL : urqNumComponents G_L ≤ k₁ := by
          have h := urqNumComponents_restrict_compl_le_max G (k := G.numE - l) hLc_card.le
          simpa [G_L] using h
        have hcLc : urqNumComponents G_Lc ≤ k₂ := by
          have h := urqNumComponents_restrict_compl_le_max G (k := l) hL_card.le
          simpa [G_Lc] using h
        have hsubL := urqNumV_sub_numComponents_le_numE G_L
        have hsubLc := urqNumV_sub_numComponents_le_numE G_Lc
        have hsubL' : G.numV - urqNumComponents G_L ≤ l := by
          change G_L.numV - urqNumComponents G_L ≤ l
          rw [show G_L.numE = L.card from rfl, hL_card] at hsubL
          exact hsubL
        have hsubLc' : G.numV - urqNumComponents G_Lc ≤ G.numE - l := by
          change G_Lc.numV - urqNumComponents G_Lc ≤ G.numE - l
          rw [show G_Lc.numE = Lᶜ.card from rfl, hLc_card] at hsubLc
          exact hsubLc
        have hnumEL : G_L.numE = l := hL_card
        have hnumELc : G_Lc.numE = G.numE - l := hLc_card
        have hexp_le : (G_L.numE + urqNumComponents G_L - G_L.numV) +
            (G_Lc.numE + urqNumComponents G_Lc - G_Lc.numV) ≤ G.numE + k₁ + k₂ - 2 * G.numV := by
          change (G_L.numE + urqNumComponents G_L - G.numV) +
            (G_Lc.numE + urqNumComponents G_Lc - G.numV) ≤ G.numE + k₁ + k₂ - 2 * G.numV
          rw [hnumEL, hnumELc]
          omega
        exact hinj.trans (Nat.pow_le_pow_right (by decide) hexp_le)
    have hcov : SatG.card ≤ ∑ _mid : Fin N.size, 2 ^ (G.numE + k₁ + k₂ - 2 * G.numV) := by
      have hbi : SatG ⊆ (Finset.univ : Finset (Fin N.size)).biUnion fun mid =>
          SatG.filter fun x => ∃ hx : W x, midOf x hx = mid.val := by
        intro x hx
        have hxW : W x := (Finset.mem_filter.mp hx).2
        exact Finset.mem_biUnion.mpr ⟨(sp x hxW).1, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨hx, hxW, rfl⟩⟩
      exact (Finset.card_le_card hbi).trans ((Finset.card_biUnion_le).trans
        (Finset.sum_le_sum fun mid _ => hbucket mid))
    rw [hSat_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hcov
    have hsub_tot : G.numV - 1 ≤ G.numE := by
      have h := urqNumV_sub_numComponents_le_numE G
      rw [urqNumComponents_eq_one_of_isConnected hn hconn] at h
      exact h
    have h2n_le : 2 * G.numV ≤ G.numE + k₁ + k₂ := by
      obtain ⟨D₁, _, hD1⟩ := Finset.exists_subset_card_eq
        (show G.numE - l ≤ (Finset.univ : Finset (Fin G.numE)).card by simp)
      obtain ⟨D₂, _, hD2⟩ := Finset.exists_subset_card_eq
        (show l ≤ (Finset.univ : Finset (Fin G.numE)).card by simp [hl])
      have hc1 : urqNumComponents (urqRestrictEdges G D₁ᶜ) ≤ k₁ :=
        urqNumComponents_restrict_compl_le_max G (k := G.numE - l) (D := D₁) (by omega)
      have hc2 : urqNumComponents (urqRestrictEdges G D₂ᶜ) ≤ k₂ :=
        urqNumComponents_restrict_compl_le_max G (k := l) (D := D₂) (by omega)
      have hD1c : D₁ᶜ.card = l := by rw [Finset.card_compl, Fintype.card_fin]; omega
      have hD2c : D₂ᶜ.card = G.numE - l := by rw [Finset.card_compl, Fintype.card_fin]; omega
      have he1 : G.numV - urqNumComponents (urqRestrictEdges G D₁ᶜ) ≤ l := by
        have h := urqNumV_sub_numComponents_le_numE (urqRestrictEdges G D₁ᶜ)
        simpa [urqRestrictEdges, hD1c] using h
      have he2 : G.numV - urqNumComponents (urqRestrictEdges G D₂ᶜ) ≤ G.numE - l := by
        have h := urqNumV_sub_numComponents_le_numE (urqRestrictEdges G D₂ᶜ)
        simpa [urqRestrictEdges, hD2c] using h
      omega
    have hexp_eq : (G.numV + 1 - k₁ - k₂) + (G.numE + k₁ + k₂ - 2 * G.numV) = G.numE + 1 - G.numV := by
      omega
    have hmul_le : 2 ^ (G.numV + 1 - k₁ - k₂) * 2 ^ (G.numE + k₁ + k₂ - 2 * G.numV) ≤
        N.size * 2 ^ (G.numE + k₁ + k₂ - 2 * G.numV) := by
      rw [← pow_add, hexp_eq]
      exact hcov
    exact Nat.le_of_mul_le_mul_right hmul_le (by positivity)

/-- **Claim 18 (Glinskih–Itsykson 2017, spanning-forest size lower bound):**
Let `G` satisfy `HasTseitinExpanderProp G d α β` (`0 < G.numV`, `0 < d`). For every edge subset
`K : Finset (Fin G.numE)` with `(K.card + 1 : ℝ) ≤ (β : ℝ) * (G.numV : ℝ)`, the spanning forest of
`G|_K` has size at least `|K| / (d * (α + β))`, i.e.,
`(K.card : ℝ) / ((d : ℝ) * ((α : ℝ) + (β : ℝ))) ≤ (G.numV - urqNumComponents (urqRestrictEdges G K) : ℕ)`. -/
theorem spanning_forest_size_ge_of_expander {G : UrqGraph} {d : ℕ} {α β : ℚ}
    (hexp : HasTseitinExpanderProp G d α β) (hn : 0 < G.numV) (hd : 0 < d)
    (K : Finset (Fin G.numE)) (hK : (K.card : ℝ) + 1 ≤ (β : ℝ) * (G.numV : ℝ)) :
    (K.card : ℝ) / ((d : ℝ) * ((α : ℝ) + (β : ℝ))) ≤
      ((G.numV - urqNumComponents (urqRestrictEdges G K) : ℕ) : ℝ) := by
  let H := urqRestrictEdges G K
  let C : Finset (Quotient (urqCompSetoid H)) := Finset.univ
  let Vc := urqCompVertices H
  let Ec : Quotient (urqCompSetoid H) → Finset (Fin H.numE) := fun c =>
    Finset.univ.filter fun e => (H.endpoints e).1 ∈ Vc c ∧ (H.endpoints e).2 ∈ Vc c
  let eqK := Fintype.equivFinOfCardEq (Fintype.card_coe K)
  have hsum_V : ∑ c ∈ C, (Vc c).card = G.numV := by
    have hdisj : Set.PairwiseDisjoint (C : Set (Quotient (urqCompSetoid H))) Vc := by
      intro c₁ _ c₂ _ hne
      change Disjoint (Vc c₁) (Vc c₂)
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Vc, urqCompVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      exact hne (hv1.symm.trans hv2)
    have hbiu : C.biUnion Vc = Finset.univ := by
      ext v
      simp only [C, Vc, urqCompVertices, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter,
        true_and, iff_true]
      exact ⟨Quotient.mk (urqCompSetoid H) v, rfl⟩
    have h := Finset.card_biUnion hdisj
    rw [hbiu, Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have hsum_E : ∑ c ∈ C, (Ec c).card = K.card := by
    have hdisj : Set.PairwiseDisjoint (C : Set (Quotient (urqCompSetoid H))) Ec := by
      intro c₁ _ c₂ _ hne
      change Disjoint (Ec c₁) (Ec c₂)
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Ec, Vc, urqCompVertices, Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
      exact hne (he1.1.symm.trans he2.1)
    have hbiu : C.biUnion Ec = Finset.univ := by
      ext e
      simp only [C, Ec, Vc, urqCompVertices, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter,
        true_and, iff_true]
      exact ⟨Quotient.mk (urqCompSetoid H) (H.endpoints e).1, rfl,
        (urqEndpoints_sameComp H e).symm⟩
    have h := Finset.card_biUnion hdisj
    rw [hbiu, Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have hc_sub_le : ∀ c : Quotient (urqCompSetoid H), (Vc c).card ≤ (Ec c).card + 1 := by
    intro c
    let eqV := Fintype.equivFinOfCardEq (Fintype.card_coe (Vc c))
    let eqE := Fintype.equivFinOfCardEq (Fintype.card_coe (Ec c))
    have hE_closed : ∀ e : Fin (Ec c).card,
        (H.endpoints (eqE.symm e).1).1 ∈ Vc c ∧ (H.endpoints (eqE.symm e).1).2 ∈ Vc c :=
      fun e => (Finset.mem_filter.mp (eqE.symm e).2).2
    let Hc : UrqGraph :=
      { numV := (Vc c).card
        numE := (Ec c).card
        endpoints := fun e =>
          (eqV ⟨(H.endpoints (eqE.symm e).1).1, (hE_closed e).1⟩,
           eqV ⟨(H.endpoints (eqE.symm e).1).2, (hE_closed e).2⟩)
        no_loop := fun e he => by
          apply H.no_loop (eqE.symm e).1
          have := congrArg (fun x => (eqV.symm x).1) he
          simpa using this }
    have hHc_conn : Hc.IsConnected := by
      intro u v
      have hmk : Quotient.mk (urqCompSetoid H) (eqV.symm u).1 =
          Quotient.mk (urqCompSetoid H) (eqV.symm v).1 := by
        have h1 := (Finset.mem_filter.mp (eqV.symm u).2).2
        have h2 := (Finset.mem_filter.mp (eqV.symm v).2).2
        exact h1.trans h2.symm
      obtain ⟨p⟩ := Quotient.exact hmk
      have hp_lift : ∀ {a b : Fin H.numV} (ha : a ∈ Vc c) (hb : b ∈ Vc c),
          EdgeWalk H a b → Nonempty (EdgeWalk Hc (eqV ⟨a, ha⟩) (eqV ⟨b, hb⟩)) := by
        intro a b ha hb p
        induction p with
        | nil w =>
            have : eqV ⟨w, ha⟩ = eqV ⟨w, hb⟩ := rfl
            rw [this]; exact ⟨.nil _⟩
        | @cons u' w' v' e he rest ih =>
            have hmk_w : Quotient.mk (urqCompSetoid H) w' = c := by
              have hmk_u : Quotient.mk (urqCompSetoid H) u' = c := (Finset.mem_filter.mp ha).2
              have hmk_e := urqEndpoints_sameComp H e
              rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [← h2, ← hmk_e, h1]; exact hmk_u
              · rw [← h1, hmk_e, h2]; exact hmk_u
            have hw : w' ∈ Vc c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk_w⟩
            have he_in : e ∈ Ec c := by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, ha, hw]
            let e' : Fin Hc.numE := eqE ⟨e, he_in⟩
            have hend : Hc.endpoints e' =
                (eqV ⟨(H.endpoints e).1, by rcases he with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1, ha, hw]⟩,
                 eqV ⟨(H.endpoints e).2, by rcases he with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [h2, ha, hw]⟩) := by
              dsimp only [Hc, e']
              congr 2 <;> exact Subtype.ext (by simp)
            have hec : (Hc.endpoints e').1 = eqV ⟨u', ha⟩ ∧ (Hc.endpoints e').2 = eqV ⟨w', hw⟩ ∨
                (Hc.endpoints e').1 = eqV ⟨w', hw⟩ ∧ (Hc.endpoints e').2 = eqV ⟨u', ha⟩ := by
              rw [hend]
              rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨congrArg eqV (Subtype.ext h1), congrArg eqV (Subtype.ext h2)⟩
              · exact Or.inr ⟨congrArg eqV (Subtype.ext h1), congrArg eqV (Subtype.ext h2)⟩
            obtain ⟨q⟩ := ih hw hb
            exact ⟨.cons e' hec q⟩
      simpa [Equiv.apply_symm_apply] using hp_lift (eqV.symm u).2 (eqV.symm v).2 p
    have hne_c : 0 < Hc.numV := Finset.card_pos.mpr (urqCompVertices_nonempty H c)
    have h1 := urqNumV_sub_numComponents_le_numE Hc
    rw [urqNumComponents_eq_one_of_isConnected hne_c hHc_conn] at h1
    change (Vc c).card - 1 ≤ (Ec c).card at h1
    omega
  have hc_bnd : ∀ c : Quotient (urqCompSetoid H),
      2 * ((Ec c).card : ℝ) ≤ (d : ℝ) * ((α : ℝ) + (β : ℝ)) * ((Vc c).card : ℝ) := by
    intro c
    have hVc_le : ((Vc c).card : ℝ) ≤ (β : ℝ) * (G.numV : ℝ) := by
      have hE_le : (Ec c).card ≤ K.card := by
        rw [← hsum_E]
        exact Finset.single_le_sum (f := fun c => (Ec c).card)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
      have h1 : ((Vc c).card : ℝ) ≤ ((Ec c).card : ℝ) + 1 := by exact_mod_cast hc_sub_le c
      have h2 : ((Ec c).card : ℝ) ≤ (K.card : ℝ) := by exact_mod_cast hE_le
      linarith
    have hEc_inj : (Ec c).card ≤ (urqInternalEdges G (Vc c)).card := by
      refine Finset.card_le_card_of_injOn (fun e => (eqK.symm e).1) ?_ ?_
      · intro e he
        exact mem_urqInternalEdges.mpr (Finset.mem_filter.mp he).2
      · intro e₁ _ e₂ _ h
        exact eqK.symm.injective (Subtype.ext h)
    have hint := hexp.internal_le (Vc c) hVc_le
    have hEc_r : ((Ec c).card : ℝ) ≤ ((urqInternalEdges G (Vc c)).card : ℝ) := by
      exact_mod_cast hEc_inj
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd.le
    have hVc_nn : (0 : ℝ) ≤ ((Vc c).card : ℝ) := Nat.cast_nonneg _
    have hrate : ((Vc c).card : ℝ) / (G.numV : ℝ) + (α : ℝ) ≤ (α : ℝ) + (β : ℝ) := by
      have hn_pos : (0 : ℝ) < (G.numV : ℝ) := by exact_mod_cast hn
      have hdiv_le : ((Vc c).card : ℝ) / (G.numV : ℝ) ≤ (β : ℝ) := by
        rw [div_le_iff₀ hn_pos]; exact hVc_le
      linarith
    have hcomb : ((urqInternalEdges G (Vc c)).card : ℝ) ≤
        ((d : ℝ) / 2) * ((Vc c).card : ℝ) * ((α : ℝ) + (β : ℝ)) := by
      refine hint.trans ?_
      refine mul_le_mul_of_nonneg_left hrate (mul_nonneg (by positivity) hVc_nn)
    linarith
  have hdab_pos : 0 < (d : ℝ) * ((α : ℝ) + (β : ℝ)) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hα_nn : (0 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hexp.alpha_nonneg
    have hβ_pos : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hexp.beta_pos
    exact mul_pos hd_pos (by linarith)
  have hterm : ∀ c : Quotient (urqCompSetoid H),
      2 * ((Ec c).card : ℝ) ≤
        (d : ℝ) * ((α : ℝ) + (β : ℝ)) * (2 * (((Vc c).card - 1 : ℕ) : ℝ)) := by
    intro c
    by_cases h1 : (Vc c).card ≤ 1
    · have hVc_pos : 0 < (Vc c).card := Finset.card_pos.mpr (urqCompVertices_nonempty H c)
      have hVc1 : (Vc c).card = 1 := by omega
      have hEc0 : (Ec c).card = 0 := by
        by_contra hne0
        obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
        have hend := (Finset.mem_filter.mp he).2
        obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hVc1
        simp only [hv₀, Finset.mem_singleton] at hend
        exact H.no_loop e (hend.1.trans hend.2.symm)
      simp [hVc1, hEc0]
    · have h2 : 2 ≤ (Vc c).card := by omega
      have hhalf : ((Vc c).card : ℝ) ≤ 2 * (((Vc c).card - 1 : ℕ) : ℝ) := by
        have : (Vc c).card ≤ 2 * ((Vc c).card - 1) := by omega
        exact_mod_cast this
      calc 2 * ((Ec c).card : ℝ)
          ≤ (d : ℝ) * ((α : ℝ) + (β : ℝ)) * ((Vc c).card : ℝ) := hc_bnd c
        _ ≤ (d : ℝ) * ((α : ℝ) + (β : ℝ)) * (2 * (((Vc c).card - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hhalf hdab_pos.le
  have hsum_all : 2 * (K.card : ℝ) ≤
      2 * ((d : ℝ) * ((α : ℝ) + (β : ℝ))) *
        ((G.numV - urqNumComponents H : ℕ) : ℝ) := by
    have hfk : ∑ c ∈ C, ((Vc c).card - 1) = G.numV - urqNumComponents H := by
      have hfk' : ∑ c ∈ C, ((Vc c).card - 1) + urqNumComponents H = G.numV := by
        calc ∑ c ∈ C, ((Vc c).card - 1) + urqNumComponents H
            = ∑ c ∈ C, ((Vc c).card - 1) + ∑ _c ∈ C, 1 := by
              rw [Finset.sum_const, smul_eq_mul, mul_one]; rfl
          _ = ∑ c ∈ C, (((Vc c).card - 1) + 1) := (Finset.sum_add_distrib).symm
          _ = ∑ c ∈ C, (Vc c).card := Finset.sum_congr rfl fun c _ => by
              have hVc_pos : 0 < (Vc c).card := Finset.card_pos.mpr (urqCompVertices_nonempty H c)
              omega
          _ = G.numV := hsum_V
      omega
    calc 2 * (K.card : ℝ)
        = ∑ c ∈ C, 2 * ((Ec c).card : ℝ) := by
            rw [← Finset.mul_sum]; congr 1; exact_mod_cast hsum_E.symm
      _ ≤ ∑ c ∈ C, (d : ℝ) * ((α : ℝ) + (β : ℝ)) * (2 * (((Vc c).card - 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun c _ => hterm c
      _ = 2 * ((d : ℝ) * ((α : ℝ) + (β : ℝ))) * ∑ c ∈ C, (((Vc c).card - 1 : ℕ) : ℝ) := by
            simp_rw [← mul_assoc]
            rw [← Finset.mul_sum]
            ring
      _ = 2 * ((d : ℝ) * ((α : ℝ) + (β : ℝ))) * ((G.numV - urqNumComponents H : ℕ) : ℝ) := by
            congr 1; exact_mod_cast hfk
  rw [div_le_iff₀ hdab_pos]
  linarith

/-- **Theorem 9 (`general_expander_oneNBP_lb`, Glinskih–Itsykson 2017):**
Every `WellFormedOneNBP N` computing a satisfiable `TS_{G, σ}` over an expander
`HasTseitinExpanderProp G d α β` (`0 < G.numV`, `0 < d`) satisfies
`N.size ≥ 2 ^ ((l / d) * (1 / (α + β) - 2 / (1 - α)))` for every depth `l` with
`l ≤ G.numE`, `l ≤ G.numV / 4`, and `l + 1 ≤ β * G.numV`. -/
theorem general_expander_oneNBP_lb {G : UrqGraph} {σ : VertexCharge G.numV}
    {d : ℕ} {α β : ℚ} (hexp : HasTseitinExpanderProp G d α β)
    (hn : 0 < G.numV) (hd : 0 < d)
    (hsat : ∃ x : Assignment G.numE, evalTseitin G σ x = true)
    {N : OneNBP G.numE} (hwf : WellFormedOneNBP N = true)
    (hev : ∀ x : Assignment G.numE, evalOneNBP N x = evalTseitin G σ x)
    {l : ℕ} (hlE : l ≤ G.numE) (hl4 : l ≤ G.numV / 4)
    (hlβ : (l : ℝ) + 1 ≤ (β : ℝ) * (G.numV : ℝ))
    (hgap : 0 ≤ (1 : ℝ) / ((α : ℝ) + (β : ℝ)) - 2 / (1 - (α : ℝ))) :
    (2 : ℝ) ^ (((l : ℝ) / (d : ℝ)) * (1 / ((α : ℝ) + (β : ℝ)) - 2 / (1 - (α : ℝ)))) ≤
      (N.size : ℝ) := by
  let S := Finset.univ.filter fun D : Finset (Fin G.numE) => D.card ≤ G.numE - l
  have hneS : S.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨D, hD_mem, hmax⟩ := Finset.exists_mem_eq_sup S hneS fun D =>
    urqNumComponents (urqRestrictEdges G Dᶜ)
  have hDc_card : l ≤ Dᶜ.card := by
    have hD_le : D.card ≤ G.numE - l := (Finset.mem_filter.mp hD_mem).2
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨K, hK_sub, hK_card⟩ := Finset.exists_subset_card_eq hDc_card
  have hk_mono : urqNumComponents (urqRestrictEdges G Dᶜ) ≤ urqNumComponents (urqRestrictEdges G K) := by
    let f : Quotient (urqCompSetoid (urqRestrictEdges G K)) →
        Quotient (urqCompSetoid (urqRestrictEdges G Dᶜ)) :=
      Quotient.lift (Quotient.mk (urqCompSetoid (urqRestrictEdges G Dᶜ))) fun a b hab =>
        Quotient.sound (urqRestrictEdges_sameComp_mono G hK_sub hab)
    have hsurj : Function.Surjective f := by
      intro c
      induction c using Quotient.ind with | _ v =>
      exact ⟨Quotient.mk (urqCompSetoid (urqRestrictEdges G K)) v, rfl⟩
    exact Fintype.card_le_of_surjective f hsurj
  have hsf := spanning_forest_size_ge_of_expander hexp hn hd K (by rw [hK_card]; exact hlβ)
  rw [hK_card] at hsf
  have hmax1 : ((G.numV - maxComponentsAfterDeleting G (G.numE - l) : ℕ) : ℝ) ≥
      (l : ℝ) / ((d : ℝ) * ((α : ℝ) + (β : ℝ))) := by
    change (l : ℝ) / ((d : ℝ) * ((α : ℝ) + (β : ℝ))) ≤
      ((G.numV - maxComponentsAfterDeleting G (G.numE - l) : ℕ) : ℝ)
    have hk_eq : maxComponentsAfterDeleting G (G.numE - l) =
        urqNumComponents (urqRestrictEdges G Dᶜ) := hmax
    rw [hk_eq]
    refine hsf.trans ?_
    exact_mod_cast (Nat.sub_le_sub_left hk_mono G.numV)
  have hmax2 := maxComponentsAfterDeleting_le hexp hn hd hl4
  have hexp_le : ((l : ℝ) / (d : ℝ)) * (1 / ((α : ℝ) + (β : ℝ)) - 2 / (1 - (α : ℝ))) ≤
      ((G.numV + 1 - maxComponentsAfterDeleting G (G.numE - l) -
        maxComponentsAfterDeleting G l : ℕ) : ℝ) := by
    have hrhs_pos : 0 ≤ ((l : ℝ) / (d : ℝ)) * (1 / ((α : ℝ) + (β : ℝ)) - 2 / (1 - (α : ℝ))) :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg l) (Nat.cast_nonneg d)) hgap
    have h1 : (l : ℝ) / ((d : ℝ) * ((α : ℝ) + (β : ℝ))) -
        (2 * (l : ℝ)) / ((d : ℝ) * (1 - (α : ℝ))) =
        ((l : ℝ) / (d : ℝ)) * (1 / ((α : ℝ) + (β : ℝ)) - 2 / (1 - (α : ℝ))) := by
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      have h1α_ne : 1 - (α : ℝ) ≠ 0 := by
        have : (α : ℝ) < 1 := by exact_mod_cast hexp.alpha_lt_one
        linarith
      have hαβ_ne : (α : ℝ) + (β : ℝ) ≠ 0 := by
        have hα_nn : (0 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hexp.alpha_nonneg
        have hβ_pos : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hexp.beta_pos
        linarith
      field_simp
    have h2 : ((l : ℝ) / (d : ℝ)) * (1 / ((α : ℝ) + (β : ℝ)) - 2 / (1 - (α : ℝ))) ≤
        ((G.numV - maxComponentsAfterDeleting G (G.numE - l) : ℕ) : ℝ) -
        ((maxComponentsAfterDeleting G l - 1 : ℕ) : ℝ) := by
      linarith
    by_cases hpos_diff : maxComponentsAfterDeleting G l - 1 ≤
        G.numV - maxComponentsAfterDeleting G (G.numE - l)
    · have hsub_eq : G.numV + 1 - maxComponentsAfterDeleting G (G.numE - l) -
          maxComponentsAfterDeleting G l =
          (G.numV - maxComponentsAfterDeleting G (G.numE - l)) -
            (maxComponentsAfterDeleting G l - 1) := by
        have hc1 : maxComponentsAfterDeleting G (G.numE - l) ≤ G.numV := by
          let S₁ := Finset.univ.filter fun D₁ : Finset (Fin G.numE) => D₁.card ≤ G.numE - l
          have hne₁ : S₁.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
          obtain ⟨D₁, _, hmax₁⟩ := Finset.exists_mem_eq_sup S₁ hne₁ fun D₁ =>
            urqNumComponents (urqRestrictEdges G D₁ᶜ)
          change maxComponentsAfterDeleting G (G.numE - l) = _ at hmax₁
          rw [hmax₁]
          exact urqNumComponents_le_numV _
        have hc2 : 1 ≤ maxComponentsAfterDeleting G l := by
          have h := urqNumComponents_restrict_compl_le_max G (k := l) (D := ∅) (by simp)
          have hpos : 0 < urqNumComponents (urqRestrictEdges G (∅ : Finset (Fin G.numE))ᶜ) := by
            have : Nonempty (Quotient (urqCompSetoid (urqRestrictEdges G (∅ : Finset (Fin G.numE))ᶜ))) :=
              ⟨Quotient.mk _ ⟨0, hn⟩⟩
            exact Fintype.card_pos
          omega
        omega
      rw [hsub_eq, Nat.cast_sub hpos_diff]
      exact h2
    · exfalso
      have hcast_lt : ((G.numV - maxComponentsAfterDeleting G (G.numE - l) : ℕ) : ℝ) <
          ((maxComponentsAfterDeleting G l - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_of_not_ge hpos_diff
      linarith
  have hnat := arbitrary_graph_oneNBP_lb hn hexp.conn hsat hwf hev hlE
  have hreal_lb : ((2 ^ (G.numV + 1 - maxComponentsAfterDeleting G (G.numE - l) -
      maxComponentsAfterDeleting G l) : ℕ) : ℝ) ≤ (N.size : ℝ) := by
    exact_mod_cast hnat
  calc (2 : ℝ) ^ (((l : ℝ) / (d : ℝ)) * (1 / ((α : ℝ) + (β : ℝ)) - 2 / (1 - (α : ℝ))))
      ≤ (2 : ℝ) ^ ((G.numV + 1 - maxComponentsAfterDeleting G (G.numE - l) -
          maxComponentsAfterDeleting G l : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    _ = ((2 ^ (G.numV + 1 - maxComponentsAfterDeleting G (G.numE - l) -
          maxComponentsAfterDeleting G l) : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; norm_cast
    _ ≤ (N.size : ℝ) := hreal_lb

/-! ## Section 5: Permutation MGF Tail Bounds -/

private theorem two_pow_pred_le_fact : ∀ j : ℕ, 1 ≤ j → 2 ^ (j - 1) ≤ Nat.factorial j
  | 0, h => by omega
  | 1, _ => by decide
  | k + 2, _ => by
    have ih : 2 ^ k ≤ Nat.factorial (k + 1) := two_pow_pred_le_fact (k + 1) (by omega)
    have h2k : 2 ≤ k + 2 := by omega
    calc 2 ^ (k + 2 - 1) = 2 * 2 ^ k := by rw [Nat.succ_sub_one, Nat.pow_succ']
      _ ≤ (k + 2) * Nat.factorial (k + 1) := Nat.mul_le_mul h2k ih
      _ = Nat.factorial (k + 2) := (Nat.factorial_succ (k + 1)).symm

private theorem sum_inv_two_pow_eq (m : ℕ) :
    ∑ j ∈ Finset.range m, (1 / 2 : ℚ) ^ j = 2 - (1 / 2 : ℚ) ^ m * 2 := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private theorem sum_inv_fact_le_three (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (1 : ℚ) / (Nat.factorial j : ℚ) ≤ 3 := by
  rw [Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, div_one]
  have hle : ∑ k ∈ Finset.range m, (1 : ℚ) / (Nat.factorial (k + 1) : ℚ) ≤
      ∑ k ∈ Finset.range m, (1 / 2 : ℚ) ^ k := by
    refine Finset.sum_le_sum fun k _ => ?_
    have hpow := two_pow_pred_le_fact (k + 1) (by omega)
    rw [Nat.add_sub_cancel] at hpow
    have hpow_q : ((2 : ℚ) ^ k) ≤ (Nat.factorial (k + 1) : ℚ) := by exact_mod_cast hpow
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
    calc (1 : ℚ) / (Nat.factorial (k + 1) : ℚ) ≤ 1 / (2 : ℚ) ^ k :=
          one_div_le_one_div_of_le h2pos hpow_q
      _ = (1 / 2 : ℚ) ^ k := by simp only [one_div, inv_pow]
  have hsum_lt : ∑ k ∈ Finset.range m, (1 / 2 : ℚ) ^ k ≤ 2 := by
    rw [sum_inv_two_pow_eq]; linarith [show (0 : ℚ) ≤ (1 / 2 : ℚ) ^ m * 2 by positivity]
  linarith

private theorem succ_pow_le_three_mul_pow (m : ℕ) (hm : 1 ≤ m) :
    ((m : ℚ) + 1) ^ m ≤ 3 * (m : ℚ) ^ m := by
  have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hbin : ((m : ℚ) + 1) ^ m =
      ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℚ) * (m : ℚ) ^ (m - j) := by
    rw [add_comm (m : ℚ) 1, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [one_pow, mul_one, mul_comm]
  rw [hbin]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      (Nat.choose m j : ℚ) * (m : ℚ) ^ (m - j) ≤ (m : ℚ) ^ m / (Nat.factorial j : ℚ) := by
    intro j hj
    have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hfpos : (0 : ℚ) < (Nat.factorial j : ℚ) := by exact_mod_cast Nat.factorial_pos j
    have hdesc : Nat.choose m j * Nat.factorial j ≤ m ^ j := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow m j
    have hdesc_q : (Nat.choose m j : ℚ) * (Nat.factorial j : ℚ) ≤ (m : ℚ) ^ j := by
      exact_mod_cast hdesc
    rw [le_div_iff₀ hfpos]
    calc (Nat.choose m j : ℚ) * (m : ℚ) ^ (m - j) * (Nat.factorial j : ℚ)
        = ((Nat.choose m j : ℚ) * (Nat.factorial j : ℚ)) * (m : ℚ) ^ (m - j) := by ring
      _ ≤ (m : ℚ) ^ j * (m : ℚ) ^ (m - j) := mul_le_mul_of_nonneg_right hdesc_q (by positivity)
      _ = (m : ℚ) ^ m := by rw [← pow_add, Nat.add_sub_of_le hjle]
  calc ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℚ) * (m : ℚ) ^ (m - j)
      ≤ ∑ j ∈ Finset.range (m + 1), (m : ℚ) ^ m / (Nat.factorial j : ℚ) := Finset.sum_le_sum hterm
    _ = (m : ℚ) ^ m * ∑ j ∈ Finset.range (m + 1), (1 : ℚ) / (Nat.factorial j : ℚ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ (m : ℚ) ^ m * 3 := mul_le_mul_of_nonneg_left (sum_inv_fact_le_three m) (by positivity)
    _ = 3 * (m : ℚ) ^ m := by ring

private theorem pow_self_le_three_pow_mul_fact :
    ∀ t : ℕ, (t : ℚ) ^ t ≤ (3 : ℚ) ^ t * (Nat.factorial t : ℚ)
  | 0 => by norm_num
  | 1 => by norm_num
  | m + 2 => by
    have ih := pow_self_le_three_pow_mul_fact (m + 1)
    have hstep := succ_pow_le_three_mul_pow (m + 1) (by omega)
    have hfact : Nat.factorial (m + 2) = (m + 2) * Nat.factorial (m + 1) :=
      Nat.factorial_succ (m + 1)
    have hsplit : ((m + 2 : ℕ) : ℚ) ^ (m + 2) =
        ((m + 2 : ℕ) : ℚ) * (((m + 1 : ℕ) : ℚ) + 1) ^ (m + 1) := by
      push_cast [pow_succ']; ring
    rw [hsplit]
    calc ((m + 2 : ℕ) : ℚ) * (((m + 1 : ℕ) : ℚ) + 1) ^ (m + 1)
        ≤ ((m + 2 : ℕ) : ℚ) * (3 * ((m + 1 : ℕ) : ℚ) ^ (m + 1)) := by gcongr
      _ ≤ ((m + 2 : ℕ) : ℚ) * (3 * (3 ^ (m + 1) * (Nat.factorial (m + 1) : ℚ))) := by gcongr
      _ = 3 ^ (m + 2) * (Nat.factorial (m + 2) : ℚ) := by push_cast [pow_succ', hfact]; ring

/-- Binomial upper bound `(Nat.choose n t : ℚ) ≤ (3 * (n : ℚ) / (t : ℚ)) ^ t` for
`1 ≤ t ≤ n`. -/
theorem choose_le_three_mul_div_pow_rat (n t : ℕ) (ht : 1 ≤ t) (_htn : t ≤ n) :
    (Nat.choose n t : ℚ) ≤ (3 * (n : ℚ) / (t : ℚ)) ^ t := by
  have htpos : (0 : ℚ) < (t : ℚ) ^ t := pow_pos (by exact_mod_cast ht) t
  have hfpos : (0 : ℚ) < (Nat.factorial t : ℚ) := by exact_mod_cast Nat.factorial_pos t
  have hdesc : Nat.choose n t * Nat.factorial t ≤ n ^ t := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n t
  have hdesc_q : (Nat.choose n t : ℚ) * (Nat.factorial t : ℚ) ≤ (n : ℚ) ^ t := by
    exact_mod_cast hdesc
  have hmul : (Nat.choose n t : ℚ) * (t : ℚ) ^ t * (Nat.factorial t : ℚ) ≤
      (3 * (n : ℚ)) ^ t * (Nat.factorial t : ℚ) := by
    calc (Nat.choose n t : ℚ) * (t : ℚ) ^ t * (Nat.factorial t : ℚ)
        = ((Nat.choose n t : ℚ) * (Nat.factorial t : ℚ)) * (t : ℚ) ^ t := by ring
      _ ≤ (n : ℚ) ^ t * ((3 : ℚ) ^ t * (Nat.factorial t : ℚ)) :=
          mul_le_mul hdesc_q (pow_self_le_three_pow_mul_fact t) (by positivity) (by positivity)
      _ = (3 * (n : ℚ)) ^ t * (Nat.factorial t : ℚ) := by rw [mul_pow]; ring
  rw [div_pow]
  exact (le_div_iff₀ htpos).mpr (le_of_mul_le_mul_right hmul hfpos)

private theorem choose_ratio_le_pow {s b a : ℕ} (hab : a ≤ b) (hbs : b ≤ s) :
    Nat.choose b a * s ^ a ≤ Nat.choose s a * b ^ a := by
  have hdesc : ∀ k : ℕ, k ≤ b → Nat.descFactorial b k * s ^ k ≤ Nat.descFactorial s k * b ^ k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ b := Nat.le_of_succ_le hk
      have hks : k ≤ s := hk_le.trans hbs
      have hstep : (b - k) * s ≤ (s - k) * b := by
        have h1 : (b - k) * s + k * s = b * s := by rw [← add_mul, Nat.sub_add_cancel hk_le]
        have h2 : (s - k) * b + k * b = s * b := by rw [← add_mul, Nat.sub_add_cancel hks]
        have h3 : k * b ≤ k * s := Nat.mul_le_mul_left k hbs
        rw [mul_comm b s] at h1; omega
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.pow_succ, Nat.pow_succ]
      calc ((b - k) * Nat.descFactorial b k) * (s ^ k * s)
          = (Nat.descFactorial b k * s ^ k) * ((b - k) * s) := by ring
        _ ≤ (Nat.descFactorial s k * b ^ k) * ((s - k) * b) := Nat.mul_le_mul (ih hk_le) hstep
        _ = ((s - k) * Nat.descFactorial s k) * (b ^ k * b) := by ring
  have hm := hdesc a hab
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hm
  have hm' : Nat.factorial a * (Nat.choose b a * s ^ a) ≤
      Nat.factorial a * (Nat.choose s a * b ^ a) := by linarith [hm]
  exact Nat.le_of_mul_le_mul_left hm' (Nat.factorial_pos a)

/-- For subsets `R, A : Finset (Fin n)`, the number of permutations `σ : Equiv.Perm (Fin n)`
mapping `R` into `A` satisfies `count * C(n, R.card) = n! * C(A.card, R.card)`. -/
theorem perm_image_subset_count (n : ℕ) (R A : Finset (Fin n)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => R.image σ ⊆ A).card * Nat.choose n R.card =
      Nat.factorial n * Nat.choose A.card R.card := by
  let a := R.card
  have hfiber : ∀ B : Finset (Fin n), B.card = a →
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => R.image σ = B).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => R.image σ = R).card := by
    intro B hB
    have hcomp : (Rᶜ : Finset (Fin n)).card = (Bᶜ : Finset (Fin n)).card := by
      rw [Finset.card_compl, Finset.card_compl, hB]
    have e1 : { x : Fin n // x ∈ R } ≃ { x : Fin n // x ∈ B } :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hB.symm)
    have e2 : { x : Fin n // x ∈ Rᶜ } ≃ { x : Fin n // x ∈ Bᶜ } :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcomp)
    let τ : Equiv.Perm (Fin n) :=
      { toFun := fun x =>
          if hx : x ∈ R then (e1 ⟨x, hx⟩).val else (e2 ⟨x, Finset.mem_compl.mpr hx⟩).val
        invFun := fun y =>
          if hy : y ∈ B then (e1.symm ⟨y, hy⟩).val else (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).val
        left_inv := fun x => by
          dsimp only; by_cases hx : x ∈ R
          · simp only [hx, ↓reduceDIte, (e1 ⟨x, hx⟩).property, Subtype.coe_eta,
              Equiv.symm_apply_apply]
          · have hnot : (e2 ⟨x, Finset.mem_compl.mpr hx⟩).val ∉ B :=
              Finset.mem_compl.mp (e2 ⟨x, Finset.mem_compl.mpr hx⟩).property
            simp only [hx, hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        right_inv := fun y => by
          dsimp only; by_cases hy : y ∈ B
          · simp only [hy, ↓reduceDIte, (e1.symm ⟨y, hy⟩).property, Subtype.coe_eta,
              Equiv.apply_symm_apply]
          · have hnot : (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).val ∉ R :=
              Finset.mem_compl.mp (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).property
            simp only [hy, hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply] }
    have hτR : R.image τ = B := by
      ext y; simp only [Finset.mem_image]; constructor
      · rintro ⟨x, hx, rfl⟩; simp only [τ, Equiv.coe_fn_mk, hx, ↓reduceDIte]
        exact (e1 ⟨x, hx⟩).property
      · intro hy; refine ⟨(e1.symm ⟨y, hy⟩).val, (e1.symm ⟨y, hy⟩).property, ?_⟩
        simp only [τ, Equiv.coe_fn_mk, (e1.symm ⟨y, hy⟩).property, ↓reduceDIte,
          Subtype.coe_eta, Equiv.apply_symm_apply]
    refine Finset.card_bij (fun σ _ => τ.symm * σ) ?_ (fun _ _ _ _ h => mul_left_cancel h) ?_
    · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      have himg : R.image (τ.symm * σ) = (R.image σ).image τ.symm := by ext z; simp [Finset.mem_image]
      rw [himg, hσ, ← hτR]; ext z; simp
    · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      refine ⟨τ * σ, ?_, by ext x; simp⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have himg : R.image (τ * σ) = (R.image σ).image τ := by ext z; simp [Finset.mem_image]
      rw [himg, hσ, hτR]
  let c₀ := (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => R.image σ = R).card
  have htot : Nat.factorial n = Nat.choose n a * c₀ := by
    have h1 : (Finset.univ : Finset (Equiv.Perm (Fin n))).card =
        ∑ B ∈ Finset.powersetCard a (Finset.univ : Finset (Fin n)),
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => R.image σ = B).card := by
      symm; rw [← Finset.card_biUnion]
      · congr 1; ext σ
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_powersetCard,
          Finset.subset_univ, true_and, Finset.mem_filter, iff_true]
        exact ⟨R.image σ, Finset.card_image_of_injective R σ.injective, rfl⟩
      · intro B₁ _ B₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_filter]
        intro σ _ h1 h2; exact hne (h1.symm.trans h2)
    have h2 : ∑ B ∈ Finset.powersetCard a (Finset.univ : Finset (Fin n)),
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => R.image σ = B).card =
        (Finset.powersetCard a (Finset.univ : Finset (Fin n))).card * c₀ := by
      rw [Finset.sum_congr rfl fun B hB => hfiber B (Finset.mem_powersetCard.mp hB).2,
        Finset.sum_const]; simp [c₀]
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1
    rw [Finset.card_powersetCard, Finset.card_fin] at h2; exact h1.trans h2
  have hsub : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => R.image σ ⊆ A).card =
      Nat.choose A.card a * c₀ := by
    have h1 : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => R.image σ ⊆ A).card =
        ∑ B ∈ Finset.powersetCard a A,
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => R.image σ = B).card := by
      symm; rw [← Finset.card_biUnion]
      · congr 1; ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_powersetCard]
        constructor
        · rintro ⟨B, ⟨hBA, _⟩, rfl⟩; exact hBA
        · intro h; exact ⟨R.image σ, ⟨h, Finset.card_image_of_injective R σ.injective⟩, rfl⟩
      · intro B₁ _ B₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_filter]
        intro σ _ h1 h2; exact hne (h1.symm.trans h2)
    have h2 : ∑ B ∈ Finset.powersetCard a A,
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => R.image σ = B).card =
        (Finset.powersetCard a A).card * c₀ := by
      rw [Finset.sum_congr rfl fun B hB => hfiber B (Finset.mem_powersetCard.mp hB).2,
        Finset.sum_const]; simp [c₀]
    rw [Finset.card_powersetCard] at h2; exact h1.trans h2
  rw [hsub, htot]; ring

/-- Number of elements of `A` mapped back into `A` by permutation `σ`. -/
def permHits {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : ℕ :=
  (A.filter fun v => σ v ∈ A).card

/-- Total number of `A`-hits summed across a `k`-tuple of permutations `π`. -/
def permTupleHits {n k : ℕ} (π : Fin k → Equiv.Perm (Fin n)) (A : Finset (Fin n)) : ℕ :=
  ∑ j : Fin k, permHits (π j) A

private lemma one_add_pow_filter_eq_sum_powerset {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Bool) (u : ℚ) :
    (1 + u) ^ (s.filter fun v => p v = true).card =
      ∑ R ∈ s.powerset, if ∀ v ∈ R, p v = true then u ^ R.card else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have himg : ∑ R ∈ s.powerset.image (insert a),
          (if ∀ v ∈ R, p v = true then u ^ R.card else 0) =
          ∑ R ∈ s.powerset, if p a = true ∧ ∀ v ∈ R, p v = true then u ^ (R.card + 1) else 0 := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun R hR => ?_
          have haR : a ∉ R := fun h => ha (Finset.mem_powerset.mp hR h)
          simp only [Finset.card_insert_of_notMem haR, Finset.mem_insert, forall_eq_or_imp]
        · intro R₁ hR₁ R₂ hR₂ heq
          have ha1 : a ∉ R₁ := fun h => ha (Finset.mem_powerset.mp hR₁ h)
          have ha2 : a ∉ R₂ := fun h => ha (Finset.mem_powerset.mp hR₂ h)
          have := congrArg (fun S => S.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      have ha_filt : a ∉ s.filter (fun v => p v = true) := fun h => ha (Finset.mem_filter.mp h).1
      rw [himg, Finset.filter_insert]
      by_cases hpa : p a = true
      · simp only [hpa, true_and, ↓reduceIte, Finset.card_insert_of_notMem ha_filt, pow_succ]
        rw [ih]
        have hmul : ∑ R ∈ s.powerset, (if ∀ v ∈ R, p v = true then u ^ R.card * u else 0) =
            u * ∑ R ∈ s.powerset, (if ∀ v ∈ R, p v = true then u ^ R.card else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun R _ => ?_
          split_ifs <;> ring
        rw [hmul]; ring
      · have hpaf : p a = false := Bool.eq_false_iff.mpr hpa
        simp only [hpaf, Bool.false_eq_true, false_and, ↓reduceIte, Finset.sum_const_zero, add_zero]
        exact ih
    · rw [Finset.disjoint_left]; intro R hR1 hR2; obtain ⟨R₀, _, rfl⟩ := Finset.mem_image.mp hR2
      exact ha (Finset.mem_powerset.mp hR1 (Finset.mem_insert_self a R₀))

private lemma pow_sum_eq_prod_pow {k : ℕ} (a : ℚ) (f : Fin k → ℕ) :
    a ^ (∑ j : Fin k, f j) = ∏ j : Fin k, a ^ (f j) := by
  have hgen : ∀ s : Finset (Fin k), a ^ (∑ j ∈ s, f j) = ∏ j ∈ s, a ^ (f j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, pow_add, ih]
  exact hgen Finset.univ

private lemma sum_permTuple_prod (n k : ℕ) (g : Equiv.Perm (Fin n) → ℚ) :
    ∑ π : Fin k → Equiv.Perm (Fin n), ∏ j : Fin k, g (π j) =
      (∑ σ : Equiv.Perm (Fin n), g σ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let e : Equiv.Perm (Fin n) × (Fin k → Equiv.Perm (Fin n)) ≃
        (Fin (k + 1) → Equiv.Perm (Fin n)) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun π => (π 0, Fin.tail π)
        left_inv := fun p => Prod.ext (by simp) (by simp)
        right_inv := fun π => Fin.cons_self_tail π }
    rw [← Equiv.sum_comp e fun π => ∏ j : Fin (k + 1), g (π j)]
    dsimp only [e, Equiv.coe_fn_mk]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [Fintype.sum_prod_type]
    have hsplit : ∑ x : Equiv.Perm (Fin n), ∑ y : Fin k → Equiv.Perm (Fin n),
        g x * ∏ j : Fin k, g (y j) =
        (∑ x : Equiv.Perm (Fin n), g x) *
          (∑ y : Fin k → Equiv.Perm (Fin n), ∏ j : Fin k, g (y j)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_; rw [← Finset.mul_sum]
    rw [hsplit, ih, pow_succ']

/-- Exponential Markov tail bound for total hits `permTupleHits π A` across `k` independent
permutations of `Fin n`. -/
theorem perm_tuple_hits_markov_le (n k T : ℕ) (hn : 0 < n) (A : Finset (Fin n))
    (u : ℚ) (hu : 0 ≤ u) :
    ((Finset.univ.filter fun π : Fin k → Equiv.Perm (Fin n) =>
        T ≤ permTupleHits π A).card : ℚ) * (1 + u) ^ T ≤
      (Nat.factorial n : ℚ) ^ k * (1 + u * (A.card : ℚ) / (n : ℚ)) ^ (k * A.card) := by
  have h1u_ge : (1 : ℚ) ≤ 1 + u := by linarith
  let S_bad := Finset.univ.filter fun π : Fin k → Equiv.Perm (Fin n) => T ≤ permTupleHits π A
  have hmarkov : (S_bad.card : ℚ) * (1 + u) ^ T ≤
      ∑ π : Fin k → Equiv.Perm (Fin n), (1 + u) ^ (permTupleHits π A) := by
    calc (S_bad.card : ℚ) * (1 + u) ^ T
        = ∑ _π ∈ S_bad, (1 + u) ^ T := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ π ∈ S_bad, (1 + u) ^ (permTupleHits π A) :=
          Finset.sum_le_sum fun π hπ => pow_le_pow_right₀ h1u_ge (Finset.mem_filter.mp hπ).2
      _ ≤ ∑ π : Fin k → Equiv.Perm (Fin n), (1 + u) ^ (permTupleHits π A) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
  have hprod : ∑ π : Fin k → Equiv.Perm (Fin n), (1 + u) ^ (permTupleHits π A) =
      (∑ σ : Equiv.Perm (Fin n), (1 + u) ^ (permHits σ A)) ^ k := by
    have hrewrite : ∀ π : Fin k → Equiv.Perm (Fin n),
        (1 + u) ^ (permTupleHits π A) = ∏ j : Fin k, (1 + u) ^ (permHits (π j) A) :=
      fun π => pow_sum_eq_prod_pow (1 + u) fun j => permHits (π j) A
    rw [Finset.sum_congr rfl fun π _ => hrewrite π]
    exact sum_permTuple_prod n k fun σ => (1 + u) ^ (permHits σ A)
  have hsingle : ∑ σ : Equiv.Perm (Fin n), (1 + u) ^ (permHits σ A) ≤
      (Nat.factorial n : ℚ) * (1 + u * (A.card : ℚ) / (n : ℚ)) ^ A.card := by
    have hexpand : ∀ σ : Equiv.Perm (Fin n),
        (1 + u) ^ (permHits σ A) =
          ∑ R ∈ A.powerset, if R.image σ ⊆ A then u ^ R.card else 0 := by
      intro σ
      have h := one_add_pow_filter_eq_sum_powerset A (fun v => decide (σ v ∈ A)) u
      have hp : (A.filter fun v => decide (σ v ∈ A) = true).card = permHits σ A := by
        simp [permHits]
      rw [hp] at h; rw [h]
      refine Finset.sum_congr rfl fun R _ => ?_
      have hiff : (∀ v ∈ R, decide (σ v ∈ A) = true) ↔ R.image σ ⊆ A := by
        simp [Finset.image_subset_iff]
      simp only [hiff]
    rw [Finset.sum_congr rfl fun σ _ => hexpand σ, Finset.sum_comm]
    have hterm : ∀ R ∈ A.powerset,
        (∑ σ : Equiv.Perm (Fin n), if R.image σ ⊆ A then u ^ R.card else 0) ≤
          (Nat.factorial n : ℚ) * (u * (A.card : ℚ) / (n : ℚ)) ^ R.card := by
      intro R hR
      have hcardRA : R.card ≤ A.card := Finset.card_le_card (Finset.mem_powerset.mp hR)
      have hcardAn : A.card ≤ n := by simpa using Finset.card_le_univ A
      have hsum : (∑ σ : Equiv.Perm (Fin n), if R.image σ ⊆ A then u ^ R.card else 0) =
          u ^ R.card *
            ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => R.image σ ⊆ A).card : ℚ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hsum]
      have hcnt_q : ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => R.image σ ⊆ A).card : ℚ) *
          (Nat.choose n R.card : ℚ) =
          (Nat.factorial n : ℚ) * (Nat.choose A.card R.card : ℚ) := by
        exact_mod_cast perm_image_subset_count n R A
      have hch_pos : (0 : ℚ) < (Nat.choose n R.card : ℚ) := by
        exact_mod_cast Nat.choose_pos (hcardRA.trans hcardAn)
      have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
      have hrat_q : (Nat.choose A.card R.card : ℚ) * (n : ℚ) ^ R.card ≤
          (Nat.choose n R.card : ℚ) * (A.card : ℚ) ^ R.card := by
        exact_mod_cast choose_ratio_le_pow hcardRA hcardAn
      have hbound : ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => R.image σ ⊆ A).card : ℚ) ≤
          (Nat.factorial n : ℚ) * ((A.card : ℚ) / (n : ℚ)) ^ R.card := by
        have h1 : ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => R.image σ ⊆ A).card : ℚ) =
            (Nat.factorial n : ℚ) * (Nat.choose A.card R.card : ℚ) /
              (Nat.choose n R.card : ℚ) := eq_div_of_mul_eq hch_pos.ne' hcnt_q
        rw [h1, div_pow, mul_div_assoc', div_le_div_iff₀ hch_pos (pow_pos hn_pos R.card)]
        calc (Nat.factorial n : ℚ) * (Nat.choose A.card R.card : ℚ) * (n : ℚ) ^ R.card
            = (Nat.factorial n : ℚ) * ((Nat.choose A.card R.card : ℚ) * (n : ℚ) ^ R.card) := by
              ring
          _ ≤ (Nat.factorial n : ℚ) * ((Nat.choose n R.card : ℚ) * (A.card : ℚ) ^ R.card) :=
              mul_le_mul_of_nonneg_left hrat_q (by positivity)
          _ = (Nat.factorial n : ℚ) * (A.card : ℚ) ^ R.card * (Nat.choose n R.card : ℚ) := by
              ring
      calc u ^ R.card *
            ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => R.image σ ⊆ A).card : ℚ)
          ≤ u ^ R.card * ((Nat.factorial n : ℚ) * ((A.card : ℚ) / (n : ℚ)) ^ R.card) :=
            mul_le_mul_of_nonneg_left hbound (by positivity)
        _ = (Nat.factorial n : ℚ) * (u * (A.card : ℚ) / (n : ℚ)) ^ R.card := by
            rw [div_pow, div_pow]; ring
    calc ∑ R ∈ A.powerset,
          (∑ σ : Equiv.Perm (Fin n), if R.image σ ⊆ A then u ^ R.card else 0)
        ≤ ∑ R ∈ A.powerset, (Nat.factorial n : ℚ) * (u * (A.card : ℚ) / (n : ℚ)) ^ R.card :=
          Finset.sum_le_sum hterm
      _ = (Nat.factorial n : ℚ) * ∑ R ∈ A.powerset, (u * (A.card : ℚ) / (n : ℚ)) ^ R.card := by
          rw [Finset.mul_sum]
      _ = (Nat.factorial n : ℚ) * (1 + u * (A.card : ℚ) / (n : ℚ)) ^ A.card := by
          have hrev := one_add_pow_filter_eq_sum_powerset A (fun _ => true)
            (u * (A.card : ℚ) / (n : ℚ))
          simp at hrev
          rw [← hrev]
  calc (S_bad.card : ℚ) * (1 + u) ^ T
      ≤ ∑ π : Fin k → Equiv.Perm (Fin n), (1 + u) ^ (permTupleHits π A) := hmarkov
    _ = (∑ σ : Equiv.Perm (Fin n), (1 + u) ^ (permHits σ A)) ^ k := hprod
    _ ≤ ((Nat.factorial n : ℚ) * (1 + u * (A.card : ℚ) / (n : ℚ)) ^ A.card) ^ k :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsingle k
    _ = (Nat.factorial n : ℚ) ^ k * (1 + u * (A.card : ℚ) / (n : ℚ)) ^ (k * A.card) := by
        rw [mul_pow, ← pow_mul, mul_comm A.card k]

/-- Cardinality of the finite type `Fin k → Equiv.Perm (Fin n)`. -/
theorem card_perm_tuple (n k : ℕ) :
    (Finset.univ : Finset (Fin k → Equiv.Perm (Fin n))).card = (Nat.factorial n) ^ k := by
  simp [Fintype.card_perm]

/-- Cardinality of `t`-element subsets of `Fin n`. -/
theorem card_powersetCard_fin (n t : ℕ) :
    (Finset.powersetCard t (Finset.univ : Finset (Fin n))).card = Nat.choose n t := by
  simp [Finset.card_powersetCard]

/-- Partial geometric sum bound `∑ t ∈ Finset.Icc 1 m, (1 / 4 : ℚ) ^ t < 1 / 3`. -/
theorem geom_quarter_sum_lt_third (m : ℕ) :
    ∑ t ∈ Finset.Icc 1 m, (1 / 4 : ℚ) ^ t < 1 / 3 := by
  have hexact : ∀ k : ℕ, ∑ t ∈ Finset.Icc 1 k, (1 / 4 : ℚ) ^ t =
      (1 / 3 : ℚ) - (1 / 3 : ℚ) * (1 / 4 : ℚ) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]; ring
  rw [hexact m]
  linarith [show (0 : ℚ) < (1 / 3 : ℚ) * (1 / 4 : ℚ) ^ m by positivity]

end PNP.GlinskihItsyksonTseitinNBPCore
