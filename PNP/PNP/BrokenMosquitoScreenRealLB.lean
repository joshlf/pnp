/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CuttingPlanesRealInterpolationCore
import PNP.BitPigeonholeCPLowerBound
import Mathlib.Data.Fintype.Perm

/-!
# Haken–Cook Broken Mosquito Screen (`BMS`) & Tightened Clique–Coloring Monotone Real Lower Bounds

This module proves unconditional exponential lower bounds for **monotone real circuits** and
**Cutting Planes (`CP`)** refutations on two canonical hard principles:

1. **Haken–Cook Broken Mosquito Screen (`BMS_m`)** (*J. Comput. System Sci.* 58(2):326–335, 1999):
   - On `N = bmsVertices m := m ^ 2 - 2` vertices (`m ≥ 3`), every `BMS₀(m)` graph `bmsGoodGraph m π`
     consists of `m - 1` vertex-disjoint `m`-cliques and `1` disjoint `(m - 2)`-clique; every
     `BMS₁(m)` graph `bmsBadGraph m τ` is the complete `m`-partite complement of an
     `((m - 1) × m, 1 × (m - 2))` vertex partition.
   - `bms_disjoint` proves strong monotone separation: no `bmsGoodGraph m π` is an edgewise
     subgraph of any `bmsBadGraph m τ`.
   - `card_bmsPerms_containing_le` proves exact finite permutation counting over
     `Equiv.Perm (Fin N)`: any edge subgraph `S` with `graphRank S ≤ r` satisfies
     `count * m ^ graphRank S ≤ 2 ^ graphRank S * N!` whenever `4 * r + 4 ≤ m ^ 2`.
   - `monotone_real_circuit_bms_exp_lb` proves that for every `r ≥ 2` and `128 * r ^ 6 + 2 ≤ m`,
     every `MonotoneRealCircuit (N * N)` separating `BMS₀(m)` from `BMS₁(m)` has size at least
     `2 ^ r` (`2 ^ Ω(m ^ (1/6)) = 2 ^ Ω(N ^ (1/12))`, reflecting the `r ^ (2 * r)` edge-closure
     branching factor `treeSize r r` of the `GraphApprox` method).
   - `bmsSplitCNF` and `cp_bms_exp_lb` deduce exponential `CP` lower bounds `2 ^ r ≤ π.size + 1`
     via `cp_to_monotone_real_interpolant` from `PNP.CuttingPlanesRealInterpolationCore`.

2. **Tightened Clique–Coloring Lower Bounds (`2 ^ Ω((n / log^2 n) ^ (1/6))`)**:
   - `monotone_real_circuit_clique_coloring_tight_exp_lb` and `cp_clique_coloring_tight_exp_lb`
     sharpen the vertex threshold of `PudlakCuttingPlanesLowerBound` from `2048 * t ^ 8 ≤ n` to
     `1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n` via logarithmic sunflower petal tuning
     `p = 6 * t * (Nat.log2 t + 4)`.

## Prior Art & Attribution

This formalization builds constructively on:
- `cslib-community/cslib-frontier` (`Logics/Propositional/CuttingPlanes/Interpolation.lean` and
  `Computability/Circuit/Monotone/Clique/Approximator.lean`);
- `open-goat/pequalnp-proofs` (`Search/Helpers/CP/TriDag.lean`);
- Published project foundations: `PNP.PudlakRealMonotoneCore`, `PNP.PudlakCuttingPlanesLowerBound`,
  `PNP.MonotoneUnsatCertificateCore`, `PNP.BitPigeonholeCPLowerBound`,
  `PNP.CuttingPlanesRealInterpolationCore`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BrokenMosquitoScreenRealLB

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation
open PNP.MonotoneKWAndRazborovBarrier
open PNP.PudlakRealMonotoneCore
open PNP.PudlakCuttingPlanesLowerBound
open PNP.MonotoneUnsatCertificateCore
open PNP.BitPigeonholeCPLowerBound
open PNP.CuttingPlanesRealInterpolationCore

/-! ## Section 1: Broken Mosquito Screen (`BMS_m`) Graphs & Monotone Separation -/

/-- Number of vertices `N = m ^ 2 - 2` in the rank-`m` Broken Mosquito Screen instance. -/
def bmsVertices (m : Nat) : Nat := m ^ 2 - 2

private theorem bmsVertices_pos {m : Nat} (hm : 3 ≤ m) : 0 < bmsVertices m := by
  dsimp only [bmsVertices]
  have h9 : 9 ≤ m ^ 2 := by rw [Nat.pow_two]; nlinarith
  omega

/-- Canonical `BMS_m` block index `u.val / m` partitioning `m ^ 2 - 2` slots into `m - 1` blocks
of size `m` and a final block `(m - 1)` of size `m - 2`. -/
def bmsSlotBlock (m : Nat) (u : Fin (bmsVertices m)) : Fin m :=
  ⟨u.val / m, by
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      exact Nat.not_lt_zero _ u.isLt
    have hu : u.val < m ^ 2 - 2 := u.isLt
    have hlt_sq : u.val < m * m := by
      have hsq : m ^ 2 = m * m := Nat.pow_two m
      omega
    exact Nat.div_lt_of_lt_mul hlt_sq⟩

private theorem bmsSlotBlock_card_le (m : Nat) (b : Fin m) :
    (Finset.univ.filter (fun u : Fin (bmsVertices m) => bmsSlotBlock m u = b)).card ≤ m := by
  have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
  let toMod : Fin (bmsVertices m) → Fin m := fun u => ⟨u.val % m, Nat.mod_lt _ hm_pos⟩
  have hinj : Set.InjOn toMod
      (Finset.univ.filter (fun u : Fin (bmsVertices m) => bmsSlotBlock m u = b)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hb1 : u₁.val / m = b.val := congrArg Fin.val (Finset.mem_filter.mp hu₁).2
    have hb2 : u₂.val / m = b.val := congrArg Fin.val (Finset.mem_filter.mp hu₂).2
    have hmod : u₁.val % m = u₂.val % m := congrArg Fin.val heq
    apply Fin.ext
    have h1 := Nat.div_add_mod u₁.val m
    have h2 := Nat.div_add_mod u₂.val m
    rw [hb1] at h1
    rw [hb2] at h2
    omega
  calc
    (Finset.univ.filter (fun u : Fin (bmsVertices m) => bmsSlotBlock m u = b)).card
        ≤ (Finset.univ : Finset (Fin m)).card :=
          Finset.card_le_card_of_injOn toMod (fun _ _ => Finset.mem_univ _) hinj
    _ = m := Finset.card_fin m

private theorem bmsSlotBlock_card_main {m : Nat} (hm : 3 ≤ m) (b : Fin m) (hb : b.val < m - 1) :
    (Finset.univ.filter (fun u : Fin (bmsVertices m) => bmsSlotBlock m u = b)).card = m := by
  apply le_antisymm (bmsSlotBlock_card_le m b)
  let mkSlot : Fin m → Fin (bmsVertices m) := fun r =>
    ⟨b.val * m + r.val, by
      dsimp only [bmsVertices]
      have hb1 : b.val + 1 ≤ m - 1 := hb
      have hmul : (b.val + 1) * m ≤ (m - 1) * m := Nat.mul_le_mul_right m hb1
      have hm_sq : (m - 1) * m = m ^ 2 - m := by
        rw [Nat.pow_two, Nat.sub_mul, Nat.one_mul]
      have hr : r.val < m := r.isLt
      have hlt : b.val * m + r.val < (b.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
      omega⟩
  have hmem : ∀ r : Fin m, mkSlot r ∈
      Finset.univ.filter (fun u : Fin (bmsVertices m) => bmsSlotBlock m u = b) := by
    intro r
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
    change (b.val * m + r.val) / m = b.val
    rw [Nat.add_comm (b.val * m) r.val, Nat.mul_comm b.val m,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt r.isLt, Nat.zero_add]
  have hinj : Set.InjOn mkSlot (Finset.univ : Finset (Fin m)) := by
    intro r₁ _ r₂ _ heq
    apply Fin.ext
    have := congrArg Fin.val heq
    change b.val * m + r₁.val = b.val * m + r₂.val at this
    omega
  calc
    m = (Finset.univ : Finset (Fin m)).card := (Finset.card_fin m).symm
    _ ≤ (Finset.univ.filter (fun u : Fin (bmsVertices m) => bmsSlotBlock m u = b)).card :=
        Finset.card_le_card_of_injOn mkSlot (fun r _ => hmem r) hinj

private theorem bmsSlotBlock_card_last {m : Nat} (hm : 3 ≤ m) :
    (Finset.univ.filter
      (fun u : Fin (bmsVertices m) => (bmsSlotBlock m u).val = m - 1)).card = m - 2 := by
  let fromLast : Fin (bmsVertices m) → Fin (m - 2) := fun u =>
    if h : (m - 1) * m ≤ u.val ∧ u.val < (m - 1) * m + (m - 2) then
      ⟨u.val - (m - 1) * m, by omega⟩
    else ⟨0, by omega⟩
  have hinj : Set.InjOn fromLast
      (Finset.univ.filter (fun u : Fin (bmsVertices m) => (bmsSlotBlock m u).val = m - 1)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hb1 : u₁.val / m = m - 1 := (Finset.mem_filter.mp hu₁).2
    have hb2 : u₂.val / m = m - 1 := (Finset.mem_filter.mp hu₂).2
    have hlt1 : u₁.val < m ^ 2 - 2 := u₁.isLt
    have hlt2 : u₂.val < m ^ 2 - 2 := u₂.isLt
    have hsq : m ^ 2 = (m - 1) * m + m := by
      rw [Nat.pow_two, Nat.sub_mul, Nat.one_mul]
      have : m ≤ m * m := Nat.le_mul_self m
      omega
    have hle1 : (m - 1) * m ≤ u₁.val := by
      have := Nat.div_add_mod u₁.val m; rw [hb1, Nat.mul_comm] at this; omega
    have hle2 : (m - 1) * m ≤ u₂.val := by
      have := Nat.div_add_mod u₂.val m; rw [hb2, Nat.mul_comm] at this; omega
    have hlt1' : u₁.val < (m - 1) * m + (m - 2) := by omega
    have hlt2' : u₂.val < (m - 1) * m + (m - 2) := by omega
    dsimp only [fromLast] at heq
    simp only [hle1, hlt1', and_self, ↓reduceDIte, hle2, hlt2'] at heq
    have hv := congrArg Fin.val heq
    change u₁.val - (m - 1) * m = u₂.val - (m - 1) * m at hv
    apply Fin.ext
    omega
  have hle : (Finset.univ.filter
      (fun u : Fin (bmsVertices m) => (bmsSlotBlock m u).val = m - 1)).card ≤ m - 2 := by
    calc
      (Finset.univ.filter
          (fun u : Fin (bmsVertices m) => (bmsSlotBlock m u).val = m - 1)).card
          ≤ (Finset.univ : Finset (Fin (m - 2))).card :=
            Finset.card_le_card_of_injOn fromLast (fun _ _ => Finset.mem_univ _) hinj
      _ = m - 2 := Finset.card_fin (m - 2)
  let toLast : Fin (m - 2) → Fin (bmsVertices m) := fun r =>
    ⟨(m - 1) * m + r.val, by
      dsimp only [bmsVertices]
      have hsq : m ^ 2 = (m - 1) * m + m := by
        rw [Nat.pow_two, Nat.sub_mul, Nat.one_mul]
        have : m ≤ m * m := Nat.le_mul_self m
        omega
      have hr : r.val < m - 2 := r.isLt
      omega⟩
  have hge : m - 2 ≤ (Finset.univ.filter
      (fun u : Fin (bmsVertices m) => (bmsSlotBlock m u).val = m - 1)).card := by
    have hinj2 : Set.InjOn toLast (Finset.univ : Finset (Fin (m - 2))) := by
      intro r₁ _ r₂ _ heq
      apply Fin.ext
      have := congrArg Fin.val heq
      change (m - 1) * m + r₁.val = (m - 1) * m + r₂.val at this
      omega
    have hmem2 : ∀ r : Fin (m - 2), toLast r ∈ Finset.univ.filter
        (fun u : Fin (bmsVertices m) => (bmsSlotBlock m u).val = m - 1) := by
      intro r
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change ((m - 1) * m + r.val) / m = m - 1
      have hr : r.val < m := lt_trans r.isLt (by omega)
      rw [Nat.add_comm ((m - 1) * m) r.val, Nat.mul_comm (m - 1) m,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
    calc
      m - 2 = (Finset.univ : Finset (Fin (m - 2))).card := (Finset.card_fin (m - 2)).symm
      _ ≤ _ := Finset.card_le_card_of_injOn toLast (fun r _ => hmem2 r) hinj2
  exact le_antisymm hle hge

/-- Coloring `Fin (bmsVertices m) → Fin m` induced by permuting vertices into canonical `BMS` slots. -/
def bmsColoring (m : Nat) (π : Equiv.Perm (Fin (bmsVertices m))) : Fin (bmsVertices m) → Fin m :=
  fun u => bmsSlotBlock m (π u)

/-- Positive (`YES`) Broken Mosquito Screen graph `BMS₀(m)`: `m - 1` cliques of size `m` and
one clique of size `m - 2`. -/
def bmsGoodGraph (m : Nat) (π : Equiv.Perm (Fin (bmsVertices m))) : EdgeGraph (bmsVertices m) :=
  colorMonoGraph (bmsColoring m π)

/-- Negative (`NO`) Broken Mosquito Screen graph `BMS₁(m)`: complete `m`-partite graph with `m - 1`
independent sets of size `m` and one independent set of size `m - 2`. -/
def bmsBadGraph (m : Nat) (τ : Equiv.Perm (Fin (bmsVertices m))) : EdgeGraph (bmsVertices m) :=
  compGraph (colorMonoGraph (bmsColoring m τ))

/-- Predicate asserting that `C : MonotoneRealCircuit (bmsVertices m * bmsVertices m)` is
well-formed and separates `BMS₀(m)` (`≥ 1`) from `BMS₁(m)` (`≤ 0`). -/
def SeparatesBMS (m : Nat) (C : MonotoneRealCircuit (bmsVertices m * bmsVertices m)) : Prop :=
  C.WellFormed ∧
  (∀ π : Equiv.Perm (Fin (bmsVertices m)), (1 : ℚ) ≤ C.eval (graphToAssign (bmsGoodGraph m π))) ∧
  (∀ τ : Equiv.Perm (Fin (bmsVertices m)), C.eval (graphToAssign (bmsBadGraph m τ)) ≤ 0)

private theorem bms_disjoint_maps {m : Nat} (hm : 3 ≤ m)
    (φ ψ : Fin (bmsVertices m) → Fin (bmsVertices m))
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ) :
    ¬ (∀ e : EdgeIdx (bmsVertices m),
      colorMonoGraph (fun u => bmsSlotBlock m (φ u)) e = true →
      compGraph (colorMonoGraph (fun u => bmsSlotBlock m (ψ u))) e = true) := by
  intro hle
  let eφ : Equiv.Perm (Fin (bmsVertices m)) := Equiv.ofBijective φ
    ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ, rfl⟩)
  let eψ : Equiv.Perm (Fin (bmsVertices m)) := Equiv.ofBijective ψ
    ((Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ, rfl⟩)
  have hsub : ∀ i : Fin (m - 1), ∃ u : Fin (bmsVertices m),
      bmsSlotBlock m (φ u) = ⟨i.val, by omega⟩ ∧ (bmsSlotBlock m (ψ u)).val = m - 1 := by
    intro i
    let bi : Fin m := ⟨i.val, by omega⟩
    let Ki := Finset.univ.filter (fun u : Fin (bmsVertices m) => bmsSlotBlock m (φ u) = bi)
    have hKi_card : Ki.card = m := by
      let slots := Finset.univ.filter (fun s : Fin (bmsVertices m) => bmsSlotBlock m s = bi)
      have hbi_lt : bi.val < m - 1 := i.isLt
      have hcard_slots : slots.card = m := bmsSlotBlock_card_main hm bi hbi_lt
      have hbi_eq : Ki = slots.map eφ.symm.toEmbedding := by
        ext u
        simp only [Ki, slots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Equiv.coe_toEmbedding]
        constructor
        · intro hu
          exact ⟨eφ u, hu, eφ.symm_apply_apply u⟩
        · rintro ⟨s, hs, rfl⟩
          change bmsSlotBlock m (eφ (eφ.symm s)) = bi
          rw [eφ.apply_symm_apply]
          exact hs
      rw [hbi_eq, Finset.card_map, hcard_slots]
    have hinj_ψ : Set.InjOn (fun u => bmsSlotBlock m (ψ u)) Ki := by
      intro u hu v hv heqv
      by_contra hne
      have hu_b : bmsSlotBlock m (φ u) = bi := (Finset.mem_filter.mp hu).2
      have hv_b : bmsSlotBlock m (φ v) = bi := (Finset.mem_filter.mp hv).2
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with huv | hvu
      · let e : EdgeIdx (bmsVertices m) := ⟨(u, v), huv⟩
        have hg : colorMonoGraph (fun w => bmsSlotBlock m (φ w)) e = true := by
          dsimp only [colorMonoGraph]; exact decide_eq_true (hu_b.trans hv_b.symm)
        have hb := hle e hg
        dsimp only [compGraph, colorMonoGraph] at hb
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hb
        exact hb heqv
      · let e : EdgeIdx (bmsVertices m) := ⟨(v, u), hvu⟩
        have hg : colorMonoGraph (fun w => bmsSlotBlock m (φ w)) e = true := by
          dsimp only [colorMonoGraph]; exact decide_eq_true (hv_b.trans hu_b.symm)
        have hb := hle e hg
        dsimp only [compGraph, colorMonoGraph] at hb
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hb
        exact hb heqv.symm
    have himg : Ki.image (fun u => bmsSlotBlock m (ψ u)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn hinj_ψ, hKi_card, Fintype.card_fin]
    have hlast_mem : (⟨m - 1, by omega⟩ : Fin m) ∈ Ki.image (fun u => bmsSlotBlock m (ψ u)) := by
      rw [himg]; exact Finset.mem_univ _
    obtain ⟨u, huKi, huLast⟩ := Finset.mem_image.mp hlast_mem
    exact ⟨u, (Finset.mem_filter.mp huKi).2, congrArg Fin.val huLast⟩
  choose pick hpick_φ hpick_ψ using hsub
  have hinj_pick : Set.InjOn pick (Finset.univ : Finset (Fin (m - 1))) := by
    intro i _ j _ heq
    have h1 : (⟨i.val, by omega⟩ : Fin m) = ⟨j.val, by omega⟩ := by
      rw [← hpick_φ i, heq, hpick_φ j]
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  let lastSet := Finset.univ.filter (fun u : Fin (bmsVertices m) => (bmsSlotBlock m (ψ u)).val = m - 1)
  have hlast_card : lastSet.card = m - 2 := by
    let slots := Finset.univ.filter (fun s : Fin (bmsVertices m) => (bmsSlotBlock m s).val = m - 1)
    have hcard_slots : slots.card = m - 2 := bmsSlotBlock_card_last hm
    have hlast_eq : lastSet = slots.map eψ.symm.toEmbedding := by
      ext u
      simp only [lastSet, slots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding]
      constructor
      · intro hu
        exact ⟨eψ u, hu, eψ.symm_apply_apply u⟩
      · rintro ⟨s, hs, rfl⟩
        change (bmsSlotBlock m (eψ (eψ.symm s))).val = m - 1
        rw [eψ.apply_symm_apply]
        exact hs
    rw [hlast_eq, Finset.card_map, hcard_slots]
  have hle_last : m - 1 ≤ lastSet.card := by
    calc
      m - 1 = (Finset.univ : Finset (Fin (m - 1))).card := (Finset.card_fin (m - 1)).symm
      _ ≤ lastSet.card := Finset.card_le_card_of_injOn pick
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpick_ψ i⟩) hinj_pick
  omega

/-- **Strong Monotone Disjointness of `BMS₀(m)` and `BMS₁(m)` (`[propext]`):**
for every `m ≥ 3`, no `BMS₀(m)` graph is an edgewise subgraph of any `BMS₁(m)` graph. -/
theorem bms_disjoint {m : Nat} (hm : 3 ≤ m)
    (π τ : Equiv.Perm (Fin (bmsVertices m))) :
    ¬ (∀ e : EdgeIdx (bmsVertices m), bmsGoodGraph m π e = true → bmsBadGraph m τ e = true) :=
  bms_disjoint_maps hm π τ π.injective τ.injective

/-- Disjointness corollary: `bmsGoodGraph m π ≠ bmsBadGraph m τ` for all permutations `π, τ`. -/
theorem bms_good_ne_bad {m : Nat} (hm : 3 ≤ m)
    (π τ : Equiv.Perm (Fin (bmsVertices m))) :
    bmsGoodGraph m π ≠ bmsBadGraph m τ := by
  intro heq
  apply bms_disjoint hm π τ
  intro e he
  rw [← heq]
  exact he

/-! ## Section 2: Split CNF Encoding (`bmsSplitCNF`) & Unsatisfiability -/

/-- Variable index `(u, s)` in `Fin (M * M)` indicating that vertex `u` maps to slot `s`. -/
def bmsSlotVar (M : Nat) (u s : Fin M) : Fin (M * M) :=
  ⟨u.val * M + s.val, by
    have hu := u.isLt; have hs := s.isLt
    calc u.val * M + s.val < u.val * M + M := Nat.add_lt_add_left hs _
      _ = (u.val + 1) * M := by ring
      _ ≤ M * M := Nat.mul_le_mul_right M hu⟩

/-- Clauses `clausesA1` asserting every vertex `u` maps to at least one `BMS₀` slot `s`. -/
def bmsClausesA1 (m : Nat) : List (Clause (bmsVertices m * bmsVertices m +
    bmsVertices m * bmsVertices m + bmsVertices m * bmsVertices m)) :=
  let M := bmsVertices m
  (List.finRange M).map fun u =>
    (List.finRange M).map fun s => ⟨splitVarX (M * M) (M * M) (M * M) (bmsSlotVar M u s), true⟩

/-- Clauses `clausesA2` asserting no `BMS₀` slot receives two distinct vertices `u ≠ v`. -/
def bmsClausesA2 (m : Nat) : List (Clause (bmsVertices m * bmsVertices m +
    bmsVertices m * bmsVertices m + bmsVertices m * bmsVertices m)) :=
  let M := bmsVertices m
  (List.finRange M).flatMap fun s =>
    (List.finRange M).flatMap fun u =>
      (List.finRange M).flatMap fun v =>
        if u.val < v.val then
          [[⟨splitVarX (M * M) (M * M) (M * M) (bmsSlotVar M u s), false⟩,
            ⟨splitVarX (M * M) (M * M) (M * M) (bmsSlotVar M v s), false⟩]]
        else []

/-- Clauses `clausesA3` enforcing positive edge variable `z_{u,v}` when `u < v` share a block. -/
def bmsClausesA3 (m : Nat) : List (Clause (bmsVertices m * bmsVertices m +
    bmsVertices m * bmsVertices m + bmsVertices m * bmsVertices m)) :=
  let M := bmsVertices m
  (allEdgesList M).flatMap fun e =>
    (List.finRange M).flatMap fun s =>
      (List.finRange M).flatMap fun t =>
        if bmsSlotBlock m s = bmsSlotBlock m t then
          [[⟨splitVarX (M * M) (M * M) (M * M) (bmsSlotVar M e.1.1 s), false⟩,
            ⟨splitVarX (M * M) (M * M) (M * M) (bmsSlotVar M e.1.2 t), false⟩,
            ⟨splitVarZ (M * M) (M * M) (M * M) (edgeToFin e), true⟩]]
        else []

/-- Clauses `clausesB1` asserting every vertex `u` maps to at least one `BMS₁` slot `s`. -/
def bmsClausesB1 (m : Nat) : List (Clause (bmsVertices m * bmsVertices m +
    bmsVertices m * bmsVertices m + bmsVertices m * bmsVertices m)) :=
  let M := bmsVertices m
  (List.finRange M).map fun u =>
    (List.finRange M).map fun s => ⟨splitVarY (M * M) (M * M) (M * M) (bmsSlotVar M u s), true⟩

/-- Clauses `clausesB2` asserting no `BMS₁` slot receives two distinct vertices `u ≠ v`. -/
def bmsClausesB2 (m : Nat) : List (Clause (bmsVertices m * bmsVertices m +
    bmsVertices m * bmsVertices m + bmsVertices m * bmsVertices m)) :=
  let M := bmsVertices m
  (List.finRange M).flatMap fun s =>
    (List.finRange M).flatMap fun u =>
      (List.finRange M).flatMap fun v =>
        if u.val < v.val then
          [[⟨splitVarY (M * M) (M * M) (M * M) (bmsSlotVar M u s), false⟩,
            ⟨splitVarY (M * M) (M * M) (M * M) (bmsSlotVar M v s), false⟩]]
        else []

/-- Clauses `clausesB3` enforcing negative edge literal `¬ z_{u,v}` when `u < v` share a block. -/
def bmsClausesB3 (m : Nat) : List (Clause (bmsVertices m * bmsVertices m +
    bmsVertices m * bmsVertices m + bmsVertices m * bmsVertices m)) :=
  let M := bmsVertices m
  (allEdgesList M).flatMap fun e =>
    (List.finRange M).flatMap fun s =>
      (List.finRange M).flatMap fun t =>
        if bmsSlotBlock m s = bmsSlotBlock m t then
          [[⟨splitVarY (M * M) (M * M) (M * M) (bmsSlotVar M e.1.1 s), false⟩,
            ⟨splitVarY (M * M) (M * M) (M * M) (bmsSlotVar M e.1.2 t), false⟩,
            ⟨splitVarZ (M * M) (M * M) (M * M) (edgeToFin e), false⟩]]
        else []

private theorem isAClause_splitVarX_map {nA nB nZ : Nat} {α : Type*}
    (l : List α) (f : α → Fin nA) (sgn : α → Bool) :
    isAClause nA nB nZ (l.map fun a => ⟨splitVarX nA nB nZ (f a), sgn a⟩) = true := by
  dsimp only [isAClause]
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  dsimp only [isVarY, splitVarX]
  have hlt : ¬ (nA ≤ (f a).val) := Nat.not_le.mpr (f a).isLt
  simp [hlt]

private theorem isBClause_splitVarY_map {nA nB nZ : Nat} {α : Type*}
    (l : List α) (f : α → Fin nB) (sgn : α → Bool) :
    isBClause nA nB nZ (l.map fun a => ⟨splitVarY nA nB nZ (f a), sgn a⟩) = true := by
  dsimp only [isBClause]
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  dsimp only [isVarX, splitVarY]
  have hnot : ¬ (nA + (f a).val < nA) := by omega
  simp [hnot]

private theorem not_isVarY_splitVarX {nA nB nZ : Nat} (i : Fin nA) :
    !isVarY nA nB nZ (splitVarX nA nB nZ i) = true := by
  dsimp only [isVarY, splitVarX]
  have hlt : ¬ (nA ≤ i.val) := Nat.not_le.mpr i.isLt
  simp [hlt]

private theorem not_isVarY_splitVarZ {nA nB nZ : Nat} (k : Fin nZ) :
    !isVarY nA nB nZ (splitVarZ nA nB nZ k) = true := by
  dsimp only [isVarY, splitVarZ]
  have hnot : ¬ (nA + nB + k.val < nA + nB) := by omega
  simp [hnot]

private theorem not_isVarX_splitVarY {nA nB nZ : Nat} (j : Fin nB) :
    !isVarX nA nB nZ (splitVarY nA nB nZ j) = true := by
  dsimp only [isVarX, splitVarY]
  have hnot : ¬ (nA + j.val < nA) := by omega
  simp [hnot]

private theorem not_isVarX_splitVarZ {nA nB nZ : Nat} (k : Fin nZ) :
    !isVarX nA nB nZ (splitVarZ nA nB nZ k) = true := by
  dsimp only [isVarX, splitVarZ]
  have hnot : ¬ (nA + nB + k.val < nA) := by omega
  simp [hnot]

/-- Split CNF formulation `bmsSplitCNF m` of the Broken Mosquito Screen principle, with `z`
occurring strictly positively in `clausesA` and strictly negatively in `clausesB`. -/
def bmsSplitCNF (m : Nat) :
    SplitCNF (bmsVertices m * bmsVertices m) (bmsVertices m * bmsVertices m)
      (bmsVertices m * bmsVertices m) where
  clausesA := bmsClausesA1 m ++ bmsClausesA2 m ++ bmsClausesA3 m
  clausesB := bmsClausesB1 m ++ bmsClausesB2 m ++ bmsClausesB3 m
  onlyXZ := by
    intro c hc
    rcases List.mem_append.mp hc with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
        exact isAClause_splitVarX_map _ _ _
      · simp only [bmsClausesA2, List.mem_flatMap] at h2
        obtain ⟨s, _, u, _, v, _, hmem⟩ := h2
        split_ifs at hmem with huv
        · rcases List.mem_singleton.mp hmem with rfl
          dsimp only [isAClause]
          rw [List.all_eq_true]
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> simpa using not_isVarY_splitVarX _
        · cases hmem
    · simp only [bmsClausesA3, List.mem_flatMap] at h3
      obtain ⟨e, _, s, _, t, _, hmem⟩ := h3
      split_ifs at hmem with hst
      · rcases List.mem_singleton.mp hmem with rfl
        dsimp only [isAClause]
        rw [List.all_eq_true]
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · simpa using not_isVarY_splitVarX _
        · simpa using not_isVarY_splitVarX _
        · simpa using not_isVarY_splitVarZ _
      · cases hmem
  onlyYZ := by
    intro c hc
    rcases List.mem_append.mp hc with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
        exact isBClause_splitVarY_map _ _ _
      · simp only [bmsClausesB2, List.mem_flatMap] at h2
        obtain ⟨s, _, u, _, v, _, hmem⟩ := h2
        split_ifs at hmem with huv
        · rcases List.mem_singleton.mp hmem with rfl
          dsimp only [isBClause]
          rw [List.all_eq_true]
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> simpa using not_isVarX_splitVarY _
        · cases hmem
    · simp only [bmsClausesB3, List.mem_flatMap] at h3
      obtain ⟨e, _, s, _, t, _, hmem⟩ := h3
      split_ifs at hmem with hst
      · rcases List.mem_singleton.mp hmem with rfl
        dsimp only [isBClause]
        rw [List.all_eq_true]
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · simpa using not_isVarX_splitVarY _
        · simpa using not_isVarX_splitVarY _
        · simpa using not_isVarX_splitVarZ _
      · cases hmem

private theorem zVarsOfClause_splitVarX_map {nA nB nZ : Nat} {α : Type*}
    (l : List α) (f : α → Fin nA) (sgn : α → Bool) :
    zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ)
      (l.map fun a => ⟨splitVarX nA nB nZ (f a), sgn a⟩) = [] := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      rw [List.map_cons]
      have hlt : ¬ (nA + nB ≤ (splitVarX nA nB nZ (f a)).val) := by
        dsimp only [splitVarX]; have := (f a).isLt; omega
      show (if _ : nA + nB ≤ (splitVarX nA nB nZ (f a)).val then _ else _) = []
      simp only [hlt, ↓reduceDIte]
      exact ih

private theorem zVarsOfClause_splitVarY_map {nA nB nZ : Nat} {α : Type*}
    (l : List α) (f : α → Fin nB) (sgn : α → Bool) :
    zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ)
      (l.map fun a => ⟨splitVarY nA nB nZ (f a), sgn a⟩) = [] := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      rw [List.map_cons]
      have hlt : ¬ (nA + nB ≤ (splitVarY nA nB nZ (f a)).val) := by
        dsimp only [splitVarY]; have := (f a).isLt; omega
      show (if _ : nA + nB ≤ (splitVarY nA nB nZ (f a)).val then _ else _) = []
      simp only [hlt, ↓reduceDIte]
      exact ih

/-- Shared edge variables `z` occur only positively in `(bmsSplitCNF m).clausesA`. -/
theorem bmsSplitCNF_zPosOnlyInA (m : Nat) : (bmsSplitCNF m).zPosOnlyInA := by
  intro c hc l hl hge
  have hge' : bmsVertices m * bmsVertices m + bmsVertices m * bmsVertices m ≤ l.var.val :=
    of_decide_eq_true hge
  dsimp only [bmsSplitCNF] at hc
  rcases List.mem_append.mp hc with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hl
      dsimp only [splitVarX] at hge'
      have := (bmsSlotVar (bmsVertices m) u s).isLt; omega
    · simp only [bmsClausesA2, List.mem_flatMap] at h2
      obtain ⟨s, _, u, _, v, _, hmem⟩ := h2
      split_ifs at hmem with huv
      · rcases List.mem_singleton.mp hmem with rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · dsimp only [splitVarX] at hge'; have := (bmsSlotVar (bmsVertices m) u s).isLt; omega
        · dsimp only [splitVarX] at hge'; have := (bmsSlotVar (bmsVertices m) v s).isLt; omega
      · cases hmem
  · simp only [bmsClausesA3, List.mem_flatMap] at h3
    obtain ⟨e, _, s, _, t, _, hmem⟩ := h3
    split_ifs at hmem with hst
    · rcases List.mem_singleton.mp hmem with rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · dsimp only [splitVarX] at hge'; have := (bmsSlotVar (bmsVertices m) e.1.1 s).isLt; omega
      · dsimp only [splitVarX] at hge'; have := (bmsSlotVar (bmsVertices m) e.1.2 t).isLt; omega
      · rfl
    · cases hmem

/-- Shared edge variables `z` occur only negatively in `(bmsSplitCNF m).clausesB`. -/
theorem bmsSplitCNF_zNegOnlyInB (m : Nat) : SplitCNF.zNegOnlyInB (bmsSplitCNF m) := by
  intro c hc l hl hge
  have hge' : bmsVertices m * bmsVertices m + bmsVertices m * bmsVertices m ≤ l.var.val :=
    of_decide_eq_true hge
  dsimp only [bmsSplitCNF] at hc
  rcases List.mem_append.mp hc with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hl
      dsimp only [splitVarY] at hge'
      have := (bmsSlotVar (bmsVertices m) u s).isLt; omega
    · simp only [bmsClausesB2, List.mem_flatMap] at h2
      obtain ⟨s, _, u, _, v, _, hmem⟩ := h2
      split_ifs at hmem with huv
      · rcases List.mem_singleton.mp hmem with rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · dsimp only [splitVarY] at hge'; have := (bmsSlotVar (bmsVertices m) u s).isLt; omega
        · dsimp only [splitVarY] at hge'; have := (bmsSlotVar (bmsVertices m) v s).isLt; omega
      · cases hmem
  · simp only [bmsClausesB3, List.mem_flatMap] at h3
    obtain ⟨e, _, s, _, t, _, hmem⟩ := h3
    split_ifs at hmem with hst
    · rcases List.mem_singleton.mp hmem with rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · dsimp only [splitVarY] at hge'; have := (bmsSlotVar (bmsVertices m) e.1.1 s).isLt; omega
      · dsimp only [splitVarY] at hge'; have := (bmsSlotVar (bmsVertices m) e.1.2 t).isLt; omega
      · rfl
    · cases hmem

/-- Every clause in `(bmsSplitCNF m).clausesA` and `.clausesB` contains at most `1` `z`-literal. -/
theorem bmsSplitCNF_maxZLiterals_le_one (m : Nat) :
    maxZLiterals (bmsSplitCNF m).clausesA ≤ 1 ∧
    maxZLiterals (bmsSplitCNF m).clausesB ≤ 1 := by
  constructor
  · refine maxZLiterals_le_of_all fun c hc => ?_
    dsimp only [bmsSplitCNF] at hc
    rcases List.mem_append.mp hc with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
        rw [zVarsOfClause_splitVarX_map]; exact Nat.zero_le 1
      · simp only [bmsClausesA2, List.mem_flatMap] at h2
        obtain ⟨s, _, u, _, v, _, hmem⟩ := h2
        split_ifs at hmem with huv
        · rcases List.mem_singleton.mp hmem with rfl
          dsimp only [zVarsOfClause, splitVarX]
          have h1 : ¬ (bmsVertices m * bmsVertices m + bmsVertices m * bmsVertices m ≤
              (bmsSlotVar (bmsVertices m) u s).val) := by
            have := (bmsSlotVar (bmsVertices m) u s).isLt; omega
          have h2 : ¬ (bmsVertices m * bmsVertices m + bmsVertices m * bmsVertices m ≤
              (bmsSlotVar (bmsVertices m) v s).val) := by
            have := (bmsSlotVar (bmsVertices m) v s).isLt; omega
          simp only [h1, h2, ↓reduceDIte]; exact Nat.zero_le 1
        · cases hmem
    · simp only [bmsClausesA3, List.mem_flatMap] at h3
      obtain ⟨e, _, s, _, t, _, hmem⟩ := h3
      split_ifs at hmem with hst
      · rcases List.mem_singleton.mp hmem with rfl
        dsimp only [zVarsOfClause, splitVarX, splitVarZ]
        have h1 : ¬ (bmsVertices m * bmsVertices m + bmsVertices m * bmsVertices m ≤
            (bmsSlotVar (bmsVertices m) e.1.1 s).val) := by
          have := (bmsSlotVar (bmsVertices m) e.1.1 s).isLt; omega
        have h2 : ¬ (bmsVertices m * bmsVertices m + bmsVertices m * bmsVertices m ≤
            (bmsSlotVar (bmsVertices m) e.1.2 t).val) := by
          have := (bmsSlotVar (bmsVertices m) e.1.2 t).isLt; omega
        have h3 : bmsVertices m * bmsVertices m + bmsVertices m * bmsVertices m ≤
            bmsVertices m * bmsVertices m + bmsVertices m * bmsVertices m + (edgeToFin e).val := by
          omega
        simp only [h1, h2, h3, ↓reduceDIte, List.length_cons, List.length_nil, le_refl]
      · cases hmem
  · refine maxZLiterals_le_of_all fun c hc => ?_
    dsimp only [bmsSplitCNF] at hc
    rcases List.mem_append.mp hc with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
        rw [zVarsOfClause_splitVarY_map]; exact Nat.zero_le 1
      · simp only [bmsClausesB2, List.mem_flatMap] at h2
        obtain ⟨s, _, u, _, v, _, hmem⟩ := h2
        split_ifs at hmem with huv
        · rcases List.mem_singleton.mp hmem with rfl
          dsimp only [zVarsOfClause, splitVarY]
          have h1 : ¬ (bmsVertices m * bmsVertices m + bmsVertices m * bmsVertices m ≤
              bmsVertices m * bmsVertices m + (bmsSlotVar (bmsVertices m) u s).val) := by
            have := (bmsSlotVar (bmsVertices m) u s).isLt; omega
          have h2 : ¬ (bmsVertices m * bmsVertices m + bmsVertices m * bmsVertices m ≤
              bmsVertices m * bmsVertices m + (bmsSlotVar (bmsVertices m) v s).val) := by
            have := (bmsSlotVar (bmsVertices m) v s).isLt; omega
          simp only [h1, h2, ↓reduceDIte]; exact Nat.zero_le 1
        · cases hmem
    · simp only [bmsClausesB3, List.mem_flatMap] at h3
      obtain ⟨e, _, s, _, t, _, hmem⟩ := h3
      split_ifs at hmem with hst
      · rcases List.mem_singleton.mp hmem with rfl
        dsimp only [zVarsOfClause, splitVarY, splitVarZ]
        have h1 : ¬ (bmsVertices m * bmsVertices m + bmsVertices m * bmsVertices m ≤
            bmsVertices m * bmsVertices m + (bmsSlotVar (bmsVertices m) e.1.1 s).val) := by
          have := (bmsSlotVar (bmsVertices m) e.1.1 s).isLt; omega
        have h2 : ¬ (bmsVertices m * bmsVertices m + bmsVertices m * bmsVertices m ≤
            bmsVertices m * bmsVertices m + (bmsSlotVar (bmsVertices m) e.1.2 t).val) := by
          have := (bmsSlotVar (bmsVertices m) e.1.2 t).isLt; omega
        have h3 : bmsVertices m * bmsVertices m + bmsVertices m * bmsVertices m ≤
            bmsVertices m * bmsVertices m + bmsVertices m * bmsVertices m + (edgeToFin e).val := by
          omega
        simp only [h1, h2, h3, ↓reduceDIte, List.length_cons, List.length_nil, le_refl]
      · cases hmem

/-- Encode a permutation `π : Equiv.Perm (Fin (bmsVertices m))` as an indicator assignment on
`Fin (M * M)`. -/
def encodeBMSPerm (m : Nat) (π : Equiv.Perm (Fin (bmsVertices m))) :
    Assignment (bmsVertices m * bmsVertices m) :=
  fun w =>
    let M := bmsVertices m
    if hw : w.val < M * M then
      let u : Fin M := ⟨w.val / M, Nat.div_lt_of_lt_mul hw⟩
      let s : Fin M := ⟨w.val % M, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by
        simp [h0] at hw)⟩
      decide (π u = s)
    else false

private theorem encodeBMSPerm_slotVar (m : Nat) (π : Equiv.Perm (Fin (bmsVertices m)))
    (u s : Fin (bmsVertices m)) :
    encodeBMSPerm m π (bmsSlotVar (bmsVertices m) u s) = decide (π u = s) := by
  dsimp only [encodeBMSPerm, bmsSlotVar]
  have hM : 0 < bmsVertices m := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have hlt : u.val * bmsVertices m + s.val < bmsVertices m * bmsVertices m :=
    (bmsSlotVar (bmsVertices m) u s).isLt
  simp only [hlt, ↓reduceDIte]
  have hdiv : (u.val * bmsVertices m + s.val) / bmsVertices m = u.val := by
    rw [Nat.add_comm (u.val * bmsVertices m) s.val, Nat.mul_comm u.val (bmsVertices m),
      Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt s.isLt, Nat.zero_add]
  have hmod : (u.val * bmsVertices m + s.val) % bmsVertices m = s.val := by
    rw [Nat.add_comm (u.val * bmsVertices m) s.val, Nat.mul_comm u.val (bmsVertices m),
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt]
  have hu_eq : (⟨(u.val * bmsVertices m + s.val) / bmsVertices m,
      Nat.div_lt_of_lt_mul hlt⟩ : Fin (bmsVertices m)) = u := Fin.ext hdiv
  have hs_eq : (⟨(u.val * bmsVertices m + s.val) % bmsVertices m,
      Nat.mod_lt _ hM⟩ : Fin (bmsVertices m)) = s := Fin.ext hmod
  rw [hu_eq, hs_eq]

private theorem eval_splitVarX {nA nB nZ : Nat} (x : Assignment nA) (y : Assignment nB)
    (z : Assignment nZ) (u : Fin nA) (sgn : Bool) :
    Lit.eval ⟨splitVarX nA nB nZ u, sgn⟩ (splitAssign x y z) = (x u == sgn) := by
  dsimp only [Lit.eval, splitAssign, splitVarX]
  have h1 : u.val < nA := u.isLt
  simp only [h1, ↓reduceDIte, Fin.eta]

private theorem eval_splitVarY {nA nB nZ : Nat} (x : Assignment nA) (y : Assignment nB)
    (z : Assignment nZ) (v : Fin nB) (sgn : Bool) :
    Lit.eval ⟨splitVarY nA nB nZ v, sgn⟩ (splitAssign x y z) = (y v == sgn) := by
  dsimp only [Lit.eval, splitAssign, splitVarY]
  have h1 : ¬ (nA + v.val < nA) := by omega
  have h2 : nA + v.val < nA + nB := by have := v.isLt; omega
  simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]

private theorem eval_splitVarZ {nA nB nZ : Nat} (x : Assignment nA) (y : Assignment nB)
    (z : Assignment nZ) (w : Fin nZ) (sgn : Bool) :
    Lit.eval ⟨splitVarZ nA nB nZ w, sgn⟩ (splitAssign x y z) = (z w == sgn) := by
  dsimp only [Lit.eval, splitAssign, splitVarZ]
  have h1 : ¬ (nA + nB + w.val < nA) := by omega
  have h2 : ¬ (nA + nB + w.val < nA + nB) := by omega
  simp only [h1, h2, ↓reduceDIte]
  have hw : (⟨nA + nB + w.val - (nA + nB), by omega⟩ : Fin nZ) = w := by
    apply Fin.ext; simp
  rw [hw]

/-- Every `BMS₀(m)` permutation witness satisfies `(bmsSplitCNF m).evalA` on `bmsGoodGraph m π`. -/
theorem bmsSplitCNF_evalA_of_perm (m : Nat) (π : Equiv.Perm (Fin (bmsVertices m))) :
    (bmsSplitCNF m).evalA (encodeBMSPerm m π) (graphToAssign (bmsGoodGraph m π)) = true := by
  dsimp only [SplitCNF.evalA]
  rw [CNF.eval, List.all_eq_true]
  intro c hc
  dsimp only [bmsSplitCNF] at hc
  rcases List.mem_append.mp hc with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
      rw [Clause.eval, List.any_eq_true]
      refine ⟨_, List.mem_map.mpr ⟨π u, List.mem_finRange _, rfl⟩, ?_⟩
      rw [eval_splitVarX, encodeBMSPerm_slotVar]
      simp
    · simp only [bmsClausesA2, List.mem_flatMap] at h2
      obtain ⟨s, _, u, _, v, _, hmem⟩ := h2
      split_ifs at hmem with huv
      · rcases List.mem_singleton.mp hmem with rfl
        rw [Clause.eval, List.any_cons, List.any_cons, List.any_nil, Bool.or_false]
        rw [eval_splitVarX, eval_splitVarX, encodeBMSPerm_slotVar, encodeBMSPerm_slotVar]
        by_cases hpu : π u = s
        · have hpv : π v ≠ s := fun hv => absurd (π.injective (hpu.trans hv.symm)) (by
            intro heq; have := congrArg Fin.val heq; omega)
          simp [hpu, hpv]
        · simp [hpu]
      · cases hmem
  · simp only [bmsClausesA3, List.mem_flatMap] at h3
    obtain ⟨e, _, s, _, t, _, hmem⟩ := h3
    split_ifs at hmem with hst
    · rcases List.mem_singleton.mp hmem with rfl
      rw [Clause.eval, List.any_cons, List.any_cons, List.any_cons, List.any_nil, Bool.or_false]
      rw [eval_splitVarX, eval_splitVarX, eval_splitVarZ]
      rw [encodeBMSPerm_slotVar, encodeBMSPerm_slotVar, graphToAssign_edgeToFin]
      by_cases hp1 : π e.1.1 = s
      · by_cases hp2 : π e.1.2 = t
        · have hgood : bmsGoodGraph m π e = true := by
            dsimp only [bmsGoodGraph, colorMonoGraph, bmsColoring]
            exact decide_eq_true (by rw [hp1, hp2, hst])
          simp [hgood]
        · simp [hp2]
      · simp [hp1]
    · cases hmem

/-- Every `BMS₁(m)` permutation witness satisfies `(bmsSplitCNF m).evalB` on `bmsBadGraph m τ`. -/
theorem bmsSplitCNF_evalB_of_perm (m : Nat) (τ : Equiv.Perm (Fin (bmsVertices m))) :
    (bmsSplitCNF m).evalB (encodeBMSPerm m τ) (graphToAssign (bmsBadGraph m τ)) = true := by
  dsimp only [SplitCNF.evalB]
  rw [CNF.eval, List.all_eq_true]
  intro c hc
  dsimp only [bmsSplitCNF] at hc
  rcases List.mem_append.mp hc with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
      rw [Clause.eval, List.any_eq_true]
      refine ⟨_, List.mem_map.mpr ⟨τ u, List.mem_finRange _, rfl⟩, ?_⟩
      rw [eval_splitVarY, encodeBMSPerm_slotVar]
      simp
    · simp only [bmsClausesB2, List.mem_flatMap] at h2
      obtain ⟨s, _, u, _, v, _, hmem⟩ := h2
      split_ifs at hmem with huv
      · rcases List.mem_singleton.mp hmem with rfl
        rw [Clause.eval, List.any_cons, List.any_cons, List.any_nil, Bool.or_false]
        rw [eval_splitVarY, eval_splitVarY, encodeBMSPerm_slotVar, encodeBMSPerm_slotVar]
        by_cases hpu : τ u = s
        · have hpv : τ v ≠ s := fun hv => absurd (τ.injective (hpu.trans hv.symm)) (by
            intro heq; have := congrArg Fin.val heq; omega)
          simp [hpu, hpv]
        · simp [hpu]
      · cases hmem
  · simp only [bmsClausesB3, List.mem_flatMap] at h3
    obtain ⟨e, _, s, _, t, _, hmem⟩ := h3
    split_ifs at hmem with hst
    · rcases List.mem_singleton.mp hmem with rfl
      rw [Clause.eval, List.any_cons, List.any_cons, List.any_cons, List.any_nil, Bool.or_false]
      rw [eval_splitVarY, eval_splitVarY, eval_splitVarZ]
      rw [encodeBMSPerm_slotVar, encodeBMSPerm_slotVar, graphToAssign_edgeToFin]
      by_cases hp1 : τ e.1.1 = s
      · by_cases hp2 : τ e.1.2 = t
        · have hbad : bmsBadGraph m τ e = false := by
            dsimp only [bmsBadGraph, compGraph, colorMonoGraph, bmsColoring]
            rw [Bool.not_eq_false']
            exact decide_eq_true (by rw [hp1, hp2, hst])
          simp [hbad]
        · simp [hp2]
      · simp [hp1]
    · cases hmem

/-- **Unsatisfiability of `bmsSplitCNF m` (`[propext, Classical.choice]`):**
for every `m ≥ 3`, `(bmsSplitCNF m).toCNF` has no satisfying assignment. -/
theorem bmsSplitCNF_unsat {m : Nat} (hm : 3 ≤ m) :
    ∀ σ : Assignment (bmsVertices m * bmsVertices m + bmsVertices m * bmsVertices m +
      bmsVertices m * bmsVertices m), (bmsSplitCNF m).toCNF.eval σ = false := by
  intro σ
  by_contra hnot
  have htrue : (bmsSplitCNF m).toCNF.eval σ = true := Bool.eq_true_of_not_eq_false hnot
  rw [SplitCNF.toCNF, CNF.eval, List.all_append, Bool.and_eq_true] at htrue
  have hA : (bmsSplitCNF m).clausesA.all (fun c => Clause.eval c σ) = true := htrue.1
  have hB : (bmsSplitCNF m).clausesB.all (fun c => Clause.eval c σ) = true := htrue.2
  let M := bmsVertices m
  have hex_x : ∀ u : Fin M,
      ∃ s : Fin M, σ (splitVarX (M * M) (M * M) (M * M) (bmsSlotVar M u s)) = true := by
    intro u
    rw [List.all_eq_true] at hA
    have hc := hA _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)))
    dsimp only [Clause.eval] at hc
    rw [List.any_eq_true] at hc
    obtain ⟨l, hl, hleval⟩ := hc
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hl
    dsimp only [Lit.eval] at hleval
    exact ⟨s, by simpa using hleval⟩
  have hex_y : ∀ u : Fin M,
      ∃ s : Fin M, σ (splitVarY (M * M) (M * M) (M * M) (bmsSlotVar M u s)) = true := by
    intro u
    rw [List.all_eq_true] at hB
    have hc := hB _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)))
    dsimp only [Clause.eval] at hc
    rw [List.any_eq_true] at hc
    obtain ⟨l, hl, hleval⟩ := hc
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hl
    dsimp only [Lit.eval] at hleval
    exact ⟨s, by simpa using hleval⟩
  let φ : Fin M → Fin M := fun u => (hex_x u).choose
  let ψ : Fin M → Fin M := fun u => (hex_y u).choose
  have hφ_true : ∀ u, σ (splitVarX (M * M) (M * M) (M * M) (bmsSlotVar M u (φ u))) = true :=
    fun u => (hex_x u).choose_spec
  have hψ_true : ∀ u, σ (splitVarY (M * M) (M * M) (M * M) (bmsSlotVar M u (ψ u))) = true :=
    fun u => (hex_y u).choose_spec
  have hφ_inj : Function.Injective φ := by
    intro u v heq
    by_contra hne
    have hneq_val : u.val ≠ v.val := fun hv => hne (Fin.ext hv)
    rcases Nat.lt_or_gt_of_ne hneq_val with huv | hvu
    · rw [List.all_eq_true] at hA
      have hmem : [⟨splitVarX (M * M) (M * M) (M * M) (bmsSlotVar M u (φ u)), false⟩,
          ⟨splitVarX (M * M) (M * M) (M * M) (bmsSlotVar M v (φ u)), false⟩] ∈
          (bmsSplitCNF m).clausesA := by
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        simp only [bmsClausesA2, List.mem_flatMap]
        refine ⟨φ u, List.mem_finRange _, u, List.mem_finRange _, v, List.mem_finRange _, ?_⟩
        simp [M, huv]
      have hc := hA _ hmem
      dsimp only [Clause.eval] at hc
      rw [List.any_cons, List.any_cons, List.any_nil, Bool.or_false] at hc
      dsimp only [Lit.eval] at hc
      rw [hφ_true u, heq, hφ_true v] at hc
      simp at hc
    · rw [List.all_eq_true] at hA
      have hmem : [⟨splitVarX (M * M) (M * M) (M * M) (bmsSlotVar M v (φ v)), false⟩,
          ⟨splitVarX (M * M) (M * M) (M * M) (bmsSlotVar M u (φ v)), false⟩] ∈
          (bmsSplitCNF m).clausesA := by
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        simp only [bmsClausesA2, List.mem_flatMap]
        refine ⟨φ v, List.mem_finRange _, v, List.mem_finRange _, u, List.mem_finRange _, ?_⟩
        simp [M, hvu]
      have hc := hA _ hmem
      dsimp only [Clause.eval] at hc
      rw [List.any_cons, List.any_cons, List.any_nil, Bool.or_false] at hc
      dsimp only [Lit.eval] at hc
      rw [hφ_true v, ← heq, hφ_true u] at hc
      simp at hc
  have hψ_inj : Function.Injective ψ := by
    intro u v heq
    by_contra hne
    have hneq_val : u.val ≠ v.val := fun hv => hne (Fin.ext hv)
    rcases Nat.lt_or_gt_of_ne hneq_val with huv | hvu
    · rw [List.all_eq_true] at hB
      have hmem : [⟨splitVarY (M * M) (M * M) (M * M) (bmsSlotVar M u (ψ u)), false⟩,
          ⟨splitVarY (M * M) (M * M) (M * M) (bmsSlotVar M v (ψ u)), false⟩] ∈
          (bmsSplitCNF m).clausesB := by
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        simp only [bmsClausesB2, List.mem_flatMap]
        refine ⟨ψ u, List.mem_finRange _, u, List.mem_finRange _, v, List.mem_finRange _, ?_⟩
        simp [M, huv]
      have hc := hB _ hmem
      dsimp only [Clause.eval] at hc
      rw [List.any_cons, List.any_cons, List.any_nil, Bool.or_false] at hc
      dsimp only [Lit.eval] at hc
      rw [hψ_true u, heq, hψ_true v] at hc
      simp at hc
    · rw [List.all_eq_true] at hB
      have hmem : [⟨splitVarY (M * M) (M * M) (M * M) (bmsSlotVar M v (ψ v)), false⟩,
          ⟨splitVarY (M * M) (M * M) (M * M) (bmsSlotVar M u (ψ v)), false⟩] ∈
          (bmsSplitCNF m).clausesB := by
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        simp only [bmsClausesB2, List.mem_flatMap]
        refine ⟨ψ v, List.mem_finRange _, v, List.mem_finRange _, u, List.mem_finRange _, ?_⟩
        simp [M, hvu]
      have hc := hB _ hmem
      dsimp only [Clause.eval] at hc
      rw [List.any_cons, List.any_cons, List.any_nil, Bool.or_false] at hc
      dsimp only [Lit.eval] at hc
      rw [hψ_true v, ← heq, hψ_true u] at hc
      simp at hc
  apply bms_disjoint_maps hm φ ψ hφ_inj hψ_inj
  intro e he_good
  dsimp only [colorMonoGraph] at he_good
  have hblk_φ : bmsSlotBlock m (φ e.1.1) = bmsSlotBlock m (φ e.1.2) := of_decide_eq_true he_good
  rw [List.all_eq_true] at hA
  have hmemA : [⟨splitVarX (M * M) (M * M) (M * M) (bmsSlotVar M e.1.1 (φ e.1.1)), false⟩,
      ⟨splitVarX (M * M) (M * M) (M * M) (bmsSlotVar M e.1.2 (φ e.1.2)), false⟩,
      ⟨splitVarZ (M * M) (M * M) (M * M) (edgeToFin e), true⟩] ∈
      (bmsSplitCNF m).clausesA := by
    refine List.mem_append_right _ ?_
    simp only [bmsClausesA3, List.mem_flatMap]
    refine ⟨e, mem_allEdgesList e, φ e.1.1, List.mem_finRange _, φ e.1.2, List.mem_finRange _, ?_⟩
    simp [M, hblk_φ]
  have hcA := hA _ hmemA
  dsimp only [Clause.eval] at hcA
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_nil, Bool.or_false] at hcA
  dsimp only [Lit.eval] at hcA
  rw [hφ_true e.1.1, hφ_true e.1.2] at hcA
  have hz_true : σ (splitVarZ (M * M) (M * M) (M * M) (edgeToFin e)) = true := by simpa using hcA
  simp only [compGraph, colorMonoGraph, Bool.not_eq_true', decide_eq_false_iff_not]
  intro hblk_ψ
  rw [List.all_eq_true] at hB
  have hmemB : [⟨splitVarY (M * M) (M * M) (M * M) (bmsSlotVar M e.1.1 (ψ e.1.1)), false⟩,
      ⟨splitVarY (M * M) (M * M) (M * M) (bmsSlotVar M e.1.2 (ψ e.1.2)), false⟩,
      ⟨splitVarZ (M * M) (M * M) (M * M) (edgeToFin e), false⟩] ∈
      (bmsSplitCNF m).clausesB := by
    refine List.mem_append_right _ ?_
    simp only [bmsClausesB3, List.mem_flatMap]
    refine ⟨e, mem_allEdgesList e, ψ e.1.1, List.mem_finRange _, ψ e.1.2, List.mem_finRange _, ?_⟩
    simp [M, hblk_ψ]
  have hcB := hB _ hmemB
  dsimp only [Clause.eval] at hcB
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_nil, Bool.or_false] at hcB
  dsimp only [Lit.eval] at hcB
  rw [hψ_true e.1.1, hψ_true e.1.2, hz_true] at hcB
  simp at hcB

/-! ## Section 3: Exact Balanced-Partition Permutation Counting -/

private theorem edgeReach_symm' {M : Nat} (S : Finset (EdgeIdx M)) {u v : Fin M}
    (h : edgeReach S u v) : edgeReach S v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      obtain ⟨e, heS, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := hstep
      · exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single ⟨e, heS, Or.inr ⟨rfl, rfl⟩⟩) ih
      · exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single ⟨e, heS, Or.inl ⟨rfl, rfl⟩⟩) ih

private noncomputable def bmsGraphComp {M : Nat} (S : Finset (EdgeIdx M)) (u : Fin M) :
    Finset (Fin M) := by
  classical
  exact Finset.univ.filter (fun v => edgeReach S u v)

private noncomputable def bmsGraphComps {M : Nat} (S : Finset (EdgeIdx M)) :
    Finset (Finset (Fin M)) :=
  Finset.univ.image (bmsGraphComp S)

private theorem bmsGraphComps_disjoint {M : Nat} (S : Finset (EdgeIdx M))
    {C₁ C₂ : Finset (Fin M)} (h1 : C₁ ∈ bmsGraphComps S) (h2 : C₂ ∈ bmsGraphComps S)
    (hne : C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h2
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  simp only [bmsGraphComp, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
  apply hne
  ext x
  simp only [bmsGraphComp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hx => Relation.ReflTransGen.trans hw2
    (Relation.ReflTransGen.trans (edgeReach_symm' S hw1) hx),
    fun hx => Relation.ReflTransGen.trans hw1
    (Relation.ReflTransGen.trans (edgeReach_symm' S hw2) hx)⟩

private theorem bmsGraphComps_nonempty {M : Nat} (S : Finset (EdgeIdx M))
    {C : Finset (Fin M)} (hC : C ∈ bmsGraphComps S) : C.Nonempty := by
  classical
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hC
  refine ⟨u, ?_⟩
  rw [bmsGraphComp, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩

private theorem bmsGraphComps_sum_card {M : Nat} (S : Finset (EdgeIdx M)) :
    (∑ C ∈ bmsGraphComps S, C.card) = M := by
  classical
  have huniv : (Finset.univ : Finset (Fin M)) = (bmsGraphComps S).biUnion id := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, true_iff]
    refine ⟨bmsGraphComp S u, Finset.mem_image_of_mem _ (Finset.mem_univ u), ?_⟩
    rw [bmsGraphComp, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  calc
    (∑ C ∈ bmsGraphComps S, C.card) = ((bmsGraphComps S).biUnion (fun C => C)).card := by
        rw [Finset.card_biUnion (fun C₁ h1 C₂ h2 hne => bmsGraphComps_disjoint S h1 h2 hne)]
    _ = ((bmsGraphComps S).biUnion id).card := rfl
    _ = (Finset.univ : Finset (Fin M)).card := congrArg Finset.card huniv.symm
    _ = M := Finset.card_fin M

private theorem bmsGraphComps_card_eq_rank {M : Nat} (S : Finset (EdgeIdx M)) :
    (∑ C ∈ bmsGraphComps S, (C.card - 1)) = graphRank S := by
  classical
  have h1 : (∑ C ∈ bmsGraphComps S, (C.card - 1)) + (bmsGraphComps S).card =
      ∑ C ∈ bmsGraphComps S, C.card := by
    have hsum : (∑ C ∈ bmsGraphComps S, (C.card - 1)) + (∑ _ ∈ bmsGraphComps S, 1) =
        ∑ C ∈ bmsGraphComps S, ((C.card - 1) + 1) := (Finset.sum_add_distrib).symm
    have hge : ∀ C ∈ bmsGraphComps S, (C.card - 1) + 1 = C.card := fun C hC => by
      have hpos := Finset.card_pos.mpr (bmsGraphComps_nonempty S hC)
      omega
    calc
      (∑ C ∈ bmsGraphComps S, (C.card - 1)) + (bmsGraphComps S).card
          = (∑ C ∈ bmsGraphComps S, (C.card - 1)) + (∑ _ ∈ bmsGraphComps S, 1) := by simp
      _ = ∑ C ∈ bmsGraphComps S, ((C.card - 1) + 1) := hsum
      _ = ∑ C ∈ bmsGraphComps S, C.card := Finset.sum_congr rfl hge
  have hcomp_eq : (bmsGraphComps S).card + graphRank S = M := by
    have hle : (bmsGraphComps S).card ≤ M := by
      calc
        (bmsGraphComps S).card = ∑ _ ∈ bmsGraphComps S, 1 := by simp
        _ ≤ ∑ C ∈ bmsGraphComps S, C.card := Finset.sum_le_sum fun C hC =>
            Finset.card_pos.mpr (bmsGraphComps_nonempty S hC)
        _ = M := bmsGraphComps_sum_card S
    change (bmsGraphComps S).card + (M - (bmsGraphComps S).card) = M
    omega
  have hsum_M := bmsGraphComps_sum_card S
  omega

private theorem bmsGraphComps_mono_color {M q : Nat} (S : Finset (EdgeIdx M))
    (f : Fin M → Fin q) (hf : S ⊆ colorMonoEdges f)
    {C : Finset (Fin M)} (hC : C ∈ bmsGraphComps S) :
    ∃ b : Fin q, ∀ v ∈ C, f v = b := by
  classical
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hC
  refine ⟨f u, fun v hv => ?_⟩
  rw [bmsGraphComp, Finset.mem_filter] at hv
  have hreach : edgeReach S u v := hv.2
  clear hv
  induction hreach with
  | refl => rfl
  | tail _ hstep ih =>
      obtain ⟨e, heS, hor⟩ := hstep
      have he := hf heS
      simp only [colorMonoEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact he.symm.trans ih
      · exact he.trans ih

private theorem pow_mul_factorial_le_factorial_add {k t j : Nat} (hkt : k ≤ t + 1) :
    k ^ j * t.factorial ≤ (t + j).factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Nat.pow_succ', ← Nat.add_assoc t j 1, Nat.factorial_succ]
      have hktj : k ≤ t + j + 1 := by omega
      calc
        k * k ^ j * t.factorial = k * (k ^ j * t.factorial) := by ring
        _ ≤ (t + j + 1) * (t + j).factorial := Nat.mul_le_mul hktj ih

private noncomputable def bmsInjAssigns {m : Nat} (hm : 3 ≤ m)
    (D used : Finset (Fin (bmsVertices m))) :
    Finset (Fin (bmsVertices m) → Fin (bmsVertices m)) := by
  classical
  exact Finset.univ.filter fun f =>
    (∀ v ∉ D, f v = ⟨0, bmsVertices_pos hm⟩) ∧
    Set.InjOn f D ∧
    (∀ v ∈ D, f v ∉ used)

private noncomputable def bmsMonoBlockAssigns {m : Nat} (hm : 3 ≤ m)
    (D used : Finset (Fin (bmsVertices m))) (L : List (Finset (Fin (bmsVertices m)))) :
    Finset (Fin (bmsVertices m) → Fin (bmsVertices m)) := by
  classical
  exact (bmsInjAssigns hm D used).filter fun f =>
    ∀ C ∈ L, ∃ b : Fin m, ∀ v ∈ C, bmsSlotBlock m (f v) = b

private theorem card_bmsInjAssigns_le {m : Nat} (hm : 3 ≤ m)
    (D used : Finset (Fin (bmsVertices m)))
    (hsum : D.card + used.card ≤ bmsVertices m) :
    (bmsInjAssigns hm D used).card ≤ (bmsVertices m - used.card).factorial := by
  classical
  induction hD : D.card generalizing D used with
  | zero =>
      have hDe : D = ∅ := Finset.card_eq_zero.mp hD
      subst hDe
      have hcard_le1 : (bmsInjAssigns hm ∅ used).card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro f₁ hf₁ f₂ hf₂
        have hf1 := (Finset.mem_filter.mp hf₁).2.1
        have hf2 := (Finset.mem_filter.mp hf₂).2.1
        funext v
        exact (hf1 v (Finset.notMem_empty v)).trans (hf2 v (Finset.notMem_empty v)).symm
      exact le_trans hcard_le1 (Nat.factorial_pos _)
  | succ k ih =>
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
      let D' := D.erase v₀
      have hD'card : D'.card = k := by rw [Finset.card_erase_of_mem hv₀]; omega
      let avail := (Finset.univ : Finset (Fin (bmsVertices m))) \ used
      have hav_card : avail.card = bmsVertices m - used.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      let toPair : (Fin (bmsVertices m) → Fin (bmsVertices m)) →
          Sigma (fun _ : Fin (bmsVertices m) => Fin (bmsVertices m) → Fin (bmsVertices m)) :=
        fun f => ⟨f v₀, fun v => if v ∈ D' then f v else ⟨0, bmsVertices_pos hm⟩⟩
      have hinj : Set.InjOn toPair (bmsInjAssigns hm D used) := by
        intro f₁ hf₁ f₂ hf₂ heq
        have hf1 := (Finset.mem_filter.mp hf₁).2.1
        have hf2 := (Finset.mem_filter.mp hf₂).2.1
        have hv0_eq : f₁ v₀ = f₂ v₀ := congrArg Sigma.fst heq
        have hrest_eq := congrArg Sigma.snd heq
        funext v
        by_cases hv : v ∈ D
        · by_cases hveq : v = v₀
          · subst hveq; exact hv0_eq
          · have hv' : v ∈ D' := Finset.mem_erase.mpr ⟨hveq, hv⟩
            have hcon := congrFun hrest_eq v
            dsimp only [toPair] at hcon
            split_ifs at hcon
            exact hcon
        · exact (hf1 v hv).trans (hf2 v hv).symm
      have himg : (bmsInjAssigns hm D used).image toPair ⊆
          avail.sigma (fun y => bmsInjAssigns hm D' (insert y used)) := by
        intro p hp
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp
        have hfp := (Finset.mem_filter.mp hf).2
        have hy_av : f v₀ ∈ avail := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hfp.2.2 v₀ hv₀⟩
        refine Finset.mem_sigma.mpr ⟨hy_av, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩⟩
        · intro v hv; dsimp only [toPair]; split_ifs; rfl
        · intro a ha b hb heq
          have haD : a ∈ D := (Finset.mem_erase.mp (Finset.mem_coe.mp ha)).2
          have hbD : b ∈ D := (Finset.mem_erase.mp (Finset.mem_coe.mp hb)).2
          dsimp only [toPair] at heq
          split_ifs at heq with h1 h2
          · exact hfp.2.1 haD hbD heq
          · exact absurd (Finset.mem_coe.mp hb) h2
          · exact absurd (Finset.mem_coe.mp ha) h1
          · exact absurd (Finset.mem_coe.mp ha) h1
        · intro v hv hmem
          have hv_ne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
          have hvD : v ∈ D := (Finset.mem_erase.mp hv).2
          dsimp only [toPair] at hmem
          split_ifs at hmem
          rcases Finset.mem_insert.mp hmem with hfv0 | hused
          · exact hv_ne (hfp.2.1 hvD hv₀ hfv0)
          · exact hfp.2.2 v hvD hused
      have hcard_le : (bmsInjAssigns hm D used).card ≤
          ∑ y ∈ avail, (bmsInjAssigns hm D' (insert y used)).card := by
        calc
          (bmsInjAssigns hm D used).card
              = ((bmsInjAssigns hm D used).image toPair).card :=
                (Finset.card_image_of_injOn hinj).symm
          _ ≤ (avail.sigma (fun y => bmsInjAssigns hm D' (insert y used))).card :=
                Finset.card_le_card himg
          _ = ∑ y ∈ avail, (bmsInjAssigns hm D' (insert y used)).card :=
                Finset.card_sigma _ _
      have heach : ∀ y ∈ avail, (bmsInjAssigns hm D' (insert y used)).card ≤
          (bmsVertices m - used.card - 1).factorial := by
        intro y hy
        have hy_not : y ∉ used := (Finset.mem_sdiff.mp hy).2
        have hins_card : (insert y used).card = used.card + 1 := Finset.card_insert_of_notMem hy_not
        have hsum' : D'.card + (insert y used).card ≤ bmsVertices m := by omega
        have hih := ih D' (insert y used) hsum' hD'card
        rw [hins_card] at hih
        simpa only [Nat.sub_add_eq] using hih
      have hpos : 0 < bmsVertices m - used.card := by omega
      have hsub1 : bmsVertices m - used.card = (bmsVertices m - used.card - 1) + 1 := by omega
      calc
        (bmsInjAssigns hm D used).card
            ≤ ∑ y ∈ avail, (bmsInjAssigns hm D' (insert y used)).card := hcard_le
        _ ≤ ∑ _y ∈ avail, (bmsVertices m - used.card - 1).factorial := Finset.sum_le_sum heach
        _ = avail.card * (bmsVertices m - used.card - 1).factorial := by simp [Finset.sum_const]
        _ = (bmsVertices m - used.card) * (bmsVertices m - used.card - 1).factorial := by
            rw [hav_card]
        _ = ((bmsVertices m - used.card - 1) + 1) * (bmsVertices m - used.card - 1).factorial := by
            conv_lhs => arg 1; rw [hsub1]
        _ = (bmsVertices m - used.card).factorial := by
            rw [← Nat.factorial_succ, ← hsub1]

private theorem card_bmsMonoBlock_single_le {m : Nat} (hm : 3 ≤ m)
    (C used : Finset (Fin (bmsVertices m))) (hC_pos : 1 ≤ C.card) :
    (bmsMonoBlockAssigns hm C used [C]).card ≤
      (bmsVertices m - used.card) * m ^ (C.card - 1) := by
  classical
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hC_pos
  let C' := C.erase x₀
  have hC'card : C'.card = C.card - 1 := Finset.card_erase_of_mem hx₀
  let avail := (Finset.univ : Finset (Fin (bmsVertices m))) \ used
  have hav_card : avail.card = bmsVertices m - used.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  let blockOf : Fin (bmsVertices m) → Finset (Fin (bmsVertices m)) := fun y₀ =>
    Finset.univ.filter (fun z => bmsSlotBlock m z = bmsSlotBlock m y₀)
  have hblk_card : ∀ y₀, (blockOf y₀).card ≤ m := fun y₀ =>
    bmsSlotBlock_card_le m (bmsSlotBlock m y₀)
  let toPair : (Fin (bmsVertices m) → Fin (bmsVertices m)) →
      Sigma (fun _ : Fin (bmsVertices m) => Fin (bmsVertices m) → Fin (bmsVertices m)) :=
    fun f => ⟨f x₀, fun v => if v ∈ C' then f v else ⟨0, bmsVertices_pos hm⟩⟩
  have hinj : Set.InjOn toPair (bmsMonoBlockAssigns hm C used [C]) := by
    intro f₁ hf₁ f₂ hf₂ heq
    have hf1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2.1
    have hf2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2.1
    have hx0_eq : f₁ x₀ = f₂ x₀ := congrArg Sigma.fst heq
    have hrest_eq := congrArg Sigma.snd heq
    funext v
    by_cases hv : v ∈ C
    · by_cases hv0 : v = x₀
      · subst hv0; exact hx0_eq
      · have hv' : v ∈ C' := Finset.mem_erase.mpr ⟨hv0, hv⟩
        have hcon := congrFun hrest_eq v
        dsimp only [toPair] at hcon
        split_ifs at hcon
        exact hcon
    · exact (hf1 v hv).trans (hf2 v hv).symm
  let restSet (y₀ : Fin (bmsVertices m)) :
      Finset (Fin (bmsVertices m) → Fin (bmsVertices m)) :=
    Finset.univ.filter fun g =>
      (∀ v ∉ C', g v = ⟨0, bmsVertices_pos hm⟩) ∧ (∀ v ∈ C', g v ∈ blockOf y₀)
  have himg : (bmsMonoBlockAssigns hm C used [C]).image toPair ⊆ avail.sigma restSet := by
    intro p hp
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp
    have hfi := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
    have hfb := (Finset.mem_filter.mp hf).2 C (List.mem_singleton.mpr rfl)
    obtain ⟨b, hb⟩ := hfb
    have hx0_av : f x₀ ∈ avail := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hfi.2.2 x₀ hx₀⟩
    refine Finset.mem_sigma.mpr ⟨hx0_av, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · intro v hv; dsimp only [toPair]; split_ifs; rfl
    · intro v hv
      have hvC : v ∈ C := (Finset.mem_erase.mp hv).2
      dsimp only [toPair]
      split_ifs
      simp only [blockOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hb v hvC).trans (hb x₀ hx₀).symm
  have hrest_card : ∀ y₀, (restSet y₀).card ≤ m ^ (C.card - 1) := by
    intro y₀
    have hgen : ∀ (A : Finset (Fin (bmsVertices m))),
        (Finset.univ.filter fun g : Fin (bmsVertices m) → Fin (bmsVertices m) =>
          (∀ v ∉ A, g v = ⟨0, bmsVertices_pos hm⟩) ∧ (∀ v ∈ A, g v ∈ blockOf y₀)).card ≤
          (blockOf y₀).card ^ A.card := by
      intro A
      induction A using Finset.induction with
      | empty =>
          have hle1 : (Finset.univ.filter fun g : Fin (bmsVertices m) → Fin (bmsVertices m) =>
              (∀ v ∉ (∅ : Finset (Fin (bmsVertices m))), g v = ⟨0, bmsVertices_pos hm⟩) ∧
                (∀ v ∈ (∅ : Finset (Fin (bmsVertices m))), g v ∈ blockOf y₀)).card ≤ 1 := by
            refine Finset.card_le_one.mpr fun g₁ hg₁ g₂ hg₂ => by
              funext v
              exact ((Finset.mem_filter.mp hg₁).2.1 v (Finset.notMem_empty v)).trans
                ((Finset.mem_filter.mp hg₂).2.1 v (Finset.notMem_empty v)).symm
          simpa using hle1
      | @insert a A' ha ih =>
          let SA := Finset.univ.filter fun g : Fin (bmsVertices m) → Fin (bmsVertices m) =>
            (∀ v ∉ insert a A', g v = ⟨0, bmsVertices_pos hm⟩) ∧
              (∀ v ∈ insert a A', g v ∈ blockOf y₀)
          let SA' := Finset.univ.filter fun g : Fin (bmsVertices m) → Fin (bmsVertices m) =>
            (∀ v ∉ A', g v = ⟨0, bmsVertices_pos hm⟩) ∧ (∀ v ∈ A', g v ∈ blockOf y₀)
          let split : (Fin (bmsVertices m) → Fin (bmsVertices m)) →
              Fin (bmsVertices m) × (Fin (bmsVertices m) → Fin (bmsVertices m)) :=
            fun g => (g a, fun v => if v ∈ A' then g v else ⟨0, bmsVertices_pos hm⟩)
          have hinj_sp : Set.InjOn split SA := by
            intro g₁ hg₁ g₂ hg₂ heq
            have h1 := (Finset.mem_filter.mp hg₁).2.1
            have h2 := (Finset.mem_filter.mp hg₂).2.1
            have ha_eq : g₁ a = g₂ a := congrArg Prod.fst heq
            have hr_eq := congrArg Prod.snd heq
            funext v
            by_cases hv : v ∈ insert a A'
            · rcases Finset.mem_insert.mp hv with rfl | hv'
              · exact ha_eq
              · have hcon := congrFun hr_eq v
                dsimp only [split] at hcon
                split_ifs at hcon <;> exact hcon
            · exact (h1 v hv).trans (h2 v hv).symm
          have himg_sp : SA.image split ⊆ (blockOf y₀) ×ˢ SA' := by
            intro p hp
            obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hp
            have hgp := (Finset.mem_filter.mp hg).2
            refine Finset.mem_product.mpr ⟨hgp.2 a (Finset.mem_insert_self _ _),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
            · intro v hv; dsimp only [split]; split_ifs; rfl
            · intro v hv
              dsimp only [split]; split_ifs
              exact hgp.2 v (Finset.mem_insert_of_mem hv)
          rw [Finset.card_insert_of_notMem ha, Nat.pow_succ']
          calc
            SA.card = (SA.image split).card := (Finset.card_image_of_injOn hinj_sp).symm
            _ ≤ ((blockOf y₀) ×ˢ SA').card := Finset.card_le_card himg_sp
            _ = (blockOf y₀).card * SA'.card := Finset.card_product _ _
            _ ≤ (blockOf y₀).card * (blockOf y₀).card ^ A'.card :=
                Nat.mul_le_mul_left _ ih
    calc
      (restSet y₀).card ≤ (blockOf y₀).card ^ C'.card := hgen C'
      _ ≤ m ^ C'.card := Nat.pow_le_pow_left (hblk_card y₀) _
      _ = m ^ (C.card - 1) := by rw [hC'card]
  calc
    (bmsMonoBlockAssigns hm C used [C]).card
        = ((bmsMonoBlockAssigns hm C used [C]).image toPair).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (avail.sigma restSet).card := Finset.card_le_card himg
    _ = ∑ y₀ ∈ avail, (restSet y₀).card := Finset.card_sigma _ _
    _ ≤ ∑ _y₀ ∈ avail, m ^ (C.card - 1) := Finset.sum_le_sum fun y₀ _ => hrest_card y₀
    _ = avail.card * m ^ (C.card - 1) := by simp [Finset.sum_const]
    _ = (bmsVertices m - used.card) * m ^ (C.card - 1) := by rw [hav_card]

private theorem card_bmsMonoBlock_list_le {m dMax : Nat} (hm : 3 ≤ m)
    (L : List (Finset (Fin (bmsVertices m))))
    (D used : Finset (Fin (bmsVertices m)))
    (hdisj : L.Pairwise Disjoint)
    (hsub : ∀ C ∈ L, C ⊆ D ∧ 1 ≤ C.card)
    (hd : used.card + (L.map Finset.card).sum ≤ dMax)
    (hsum : D.card + used.card ≤ bmsVertices m) :
    (bmsMonoBlockAssigns hm D used L).card *
        (bmsVertices m - dMax) ^ (L.map (fun C => C.card - 1)).sum ≤
      m ^ (L.map (fun C => C.card - 1)).sum * (bmsVertices m - used.card).factorial := by
  classical
  induction L generalizing D used with
  | nil =>
      simp only [List.map_nil, List.sum_nil, pow_zero, mul_one, one_mul]
      calc
        (bmsMonoBlockAssigns hm D used []).card
            ≤ (bmsInjAssigns hm D used).card := Finset.card_filter_le _ _
        _ ≤ (bmsVertices m - used.card).factorial := card_bmsInjAssigns_le hm D used hsum
  | cons C rest ih =>
      have hC_sub : C ⊆ D := (hsub C (List.mem_cons_self ..)).1
      have hC_pos : 1 ≤ C.card := (hsub C (List.mem_cons_self ..)).2
      have hdisj_C : ∀ C' ∈ rest, Disjoint C C' := (List.pairwise_cons.mp hdisj).1
      have hdisj_rest : rest.Pairwise Disjoint := (List.pairwise_cons.mp hdisj).2
      let D' := D \ C
      let restrictC : (Fin (bmsVertices m) → Fin (bmsVertices m)) →
          (Fin (bmsVertices m) → Fin (bmsVertices m)) :=
        fun f v => if v ∈ C then f v else ⟨0, bmsVertices_pos hm⟩
      let restrictD' : (Fin (bmsVertices m) → Fin (bmsVertices m)) →
          (Fin (bmsVertices m) → Fin (bmsVertices m)) :=
        fun f v => if v ∈ D' then f v else ⟨0, bmsVertices_pos hm⟩
      let splitFn : (Fin (bmsVertices m) → Fin (bmsVertices m)) →
          Sigma (fun _ : Fin (bmsVertices m) → Fin (bmsVertices m) =>
            Fin (bmsVertices m) → Fin (bmsVertices m)) :=
        fun f => ⟨restrictC f, restrictD' f⟩
      have hinj_sp : Set.InjOn splitFn (bmsMonoBlockAssigns hm D used (C :: rest)) := by
        intro f₁ hf₁ f₂ hf₂ heq
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2.1
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2.1
        have heqC := congrArg Sigma.fst heq
        have heqD' := congrArg Sigma.snd heq
        funext v
        by_cases hvD : v ∈ D
        · by_cases hvC : v ∈ C
          · have hcon := congrFun heqC v
            dsimp only [splitFn, restrictC] at hcon
            split_ifs at hcon
            exact hcon
          · have hvD' : v ∈ D' := Finset.mem_sdiff.mpr ⟨hvD, hvC⟩
            have hcon := congrFun heqD' v
            dsimp only [splitFn, restrictD'] at hcon
            split_ifs at hcon
            exact hcon
        · exact (h1 v hvD).trans (h2 v hvD).symm
      let used' (fC : Fin (bmsVertices m) → Fin (bmsVertices m)) : Finset (Fin (bmsVertices m)) :=
        used ∪ C.image fC
      have himg_sp : (bmsMonoBlockAssigns hm D used (C :: rest)).image splitFn ⊆
          (bmsMonoBlockAssigns hm C used [C]).sigma
            (fun fC => bmsMonoBlockAssigns hm D' (used' fC) rest) := by
        intro p hp
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp
        have hfi := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
        have hfb := (Finset.mem_filter.mp hf).2
        have hfC_mem : restrictC f ∈ bmsMonoBlockAssigns hm C used [C] := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
          · intro v hv; dsimp only [restrictC]; split_ifs; rfl
          · intro u hu v hv heq
            dsimp only [restrictC] at heq
            split_ifs at heq with h1 h2
            · exact hfi.2.1 (hC_sub (Finset.mem_coe.mp hu)) (hC_sub (Finset.mem_coe.mp hv)) heq
            · exact absurd (Finset.mem_coe.mp hv) h2
            · exact absurd (Finset.mem_coe.mp hu) h1
            · exact absurd (Finset.mem_coe.mp hu) h1
          · intro v hv
            dsimp only [restrictC]; split_ifs
            exact hfi.2.2 v (hC_sub hv)
          · intro C₀ hC₀
            have hCeq : C₀ = C := List.mem_singleton.mp hC₀
            rw [hCeq]
            obtain ⟨b, hb⟩ := hfb C (List.mem_cons_self ..)
            exact ⟨b, fun v hv => by dsimp only [restrictC]; split_ifs; exact hb v hv⟩
        refine Finset.mem_sigma.mpr ⟨hfC_mem,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩⟩
        · intro v hv; dsimp only [splitFn, restrictD']; split_ifs; rfl
        · intro u hu v hv heq
          have huD : u ∈ D := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hu)).1
          have hvD : v ∈ D := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hv)).1
          dsimp only [splitFn, restrictD'] at heq
          split_ifs at heq with h1 h2
          · exact hfi.2.1 huD hvD heq
          · exact absurd (Finset.mem_coe.mp hv) h2
          · exact absurd (Finset.mem_coe.mp hu) h1
          · exact absurd (Finset.mem_coe.mp hu) h1
        · intro v hv hmem
          have hvD : v ∈ D := (Finset.mem_sdiff.mp hv).1
          have hvC : v ∉ C := (Finset.mem_sdiff.mp hv).2
          dsimp only [splitFn, restrictD', restrictC] at hmem
          split_ifs at hmem
          rcases Finset.mem_union.mp hmem with hu_used | hu_img
          · exact hfi.2.2 v hvD hu_used
          · obtain ⟨w, hwC, hfw⟩ := Finset.mem_image.mp hu_img
            split_ifs at hfw with hwC'
            · exact hvC (hfi.2.1 (hC_sub hwC) hvD hfw ▸ hwC)
            · exact absurd hwC hwC'
        · intro C' hC'
          obtain ⟨b, hb⟩ := hfb C' (List.mem_cons_of_mem _ hC')
          have hC'_sub : C' ⊆ D' := fun v hv =>
            Finset.mem_sdiff.mpr ⟨(hsub C' (List.mem_cons_of_mem _ hC')).1 hv,
              Finset.disjoint_right.mp (hdisj_C C' hC') hv⟩
          exact ⟨b, fun v hv => by
            have hvD' : v ∈ D' := hC'_sub hv
            dsimp only [splitFn, restrictD']; split_ifs; exact hb v hv⟩
      have hcard_sigma : (bmsMonoBlockAssigns hm D used (C :: rest)).card ≤
          ∑ fC ∈ bmsMonoBlockAssigns hm C used [C],
            (bmsMonoBlockAssigns hm D' (used' fC) rest).card := by
        calc
          (bmsMonoBlockAssigns hm D used (C :: rest)).card
              = ((bmsMonoBlockAssigns hm D used (C :: rest)).image splitFn).card :=
                (Finset.card_image_of_injOn hinj_sp).symm
          _ ≤ ((bmsMonoBlockAssigns hm C used [C]).sigma
                (fun fC => bmsMonoBlockAssigns hm D' (used' fC) rest)).card :=
                Finset.card_le_card himg_sp
          _ = ∑ fC ∈ bmsMonoBlockAssigns hm C used [C],
                (bmsMonoBlockAssigns hm D' (used' fC) rest).card := Finset.card_sigma _ _
      have hsum_split : (List.map (fun C => C.card - 1) (C :: rest)).sum =
          (C.card - 1) + (List.map (fun C => C.card - 1) rest).sum := by
        simp [List.map_cons, List.sum_cons]
      let r1 := C.card - 1
      let rRest := (List.map (fun C => C.card - 1) rest).sum
      have heach : ∀ fC ∈ bmsMonoBlockAssigns hm C used [C],
          (bmsMonoBlockAssigns hm D' (used' fC) rest).card * (bmsVertices m - dMax) ^ rRest ≤
            m ^ rRest * (bmsVertices m - (used.card + C.card)).factorial := by
        intro fC hfC
        have hfCi := (Finset.mem_filter.mp (Finset.mem_filter.mp hfC).1).2
        have hdisj_u : Disjoint used (C.image fC) := by
          rw [Finset.disjoint_right]
          intro y hy
          obtain ⟨v, hvC, rfl⟩ := Finset.mem_image.mp hy
          exact hfCi.2.2 v hvC
        have hcard_img : (C.image fC).card = C.card := Finset.card_image_of_injOn hfCi.2.1
        have hcard_used' : (used' fC).card = used.card + C.card := by
          dsimp only [used']; rw [Finset.card_union_of_disjoint hdisj_u, hcard_img]
        have hsub_rest : ∀ C' ∈ rest, C' ⊆ D' ∧ 1 ≤ C'.card := by
          intro C' hC'
          have hmem := hsub C' (List.mem_cons_of_mem _ hC')
          exact ⟨fun v hv => Finset.mem_sdiff.mpr
            ⟨hmem.1 hv, Finset.disjoint_right.mp (hdisj_C C' hC') hv⟩, hmem.2⟩
        have hd_rest : (used' fC).card + (rest.map Finset.card).sum ≤ dMax := by
          rw [hcard_used']
          simp only [List.map_cons, List.sum_cons] at hd
          omega
        have hsum_rest : D'.card + (used' fC).card ≤ bmsVertices m := by
          have hD'_card : D'.card = D.card - C.card := by
            dsimp only [D']; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hC_sub]
          have hCle : C.card ≤ D.card := Finset.card_le_card hC_sub
          rw [hcard_used', hD'_card]
          omega
        have hih := ih D' (used' fC) hdisj_rest hsub_rest hd_rest hsum_rest
        rw [hcard_used'] at hih
        exact hih
      have hsingle := card_bmsMonoBlock_single_le hm C used hC_pos
      have hfact_mul :
          (bmsVertices m - used.card) * (bmsVertices m - dMax) ^ r1 *
            (bmsVertices m - (used.card + C.card)).factorial ≤
            (bmsVertices m - used.card).factorial := by
        have hCle : used.card + C.card ≤ bmsVertices m := by
          have := Finset.card_le_card hC_sub; omega
        have hk : bmsVertices m - dMax ≤ (bmsVertices m - (used.card + C.card)) + 1 := by
          simp only [List.map_cons, List.sum_cons] at hd
          omega
        have hpf := pow_mul_factorial_le_factorial_add (j := r1) hk
        have hadd_eq : bmsVertices m - (used.card + C.card) + r1 = bmsVertices m - used.card - 1 := by
          omega
        rw [hadd_eq] at hpf
        have hpos_mu : 0 < bmsVertices m - used.card := by omega
        have hmu_eq : bmsVertices m - used.card = (bmsVertices m - used.card - 1) + 1 := by omega
        calc
          (bmsVertices m - used.card) * (bmsVertices m - dMax) ^ r1 *
              (bmsVertices m - (used.card + C.card)).factorial
              = (bmsVertices m - used.card) *
                  ((bmsVertices m - dMax) ^ r1 * (bmsVertices m - (used.card + C.card)).factorial) := by
                  ring
          _ ≤ (bmsVertices m - used.card) * (bmsVertices m - used.card - 1).factorial :=
              Nat.mul_le_mul_left _ hpf
          _ = ((bmsVertices m - used.card - 1) + 1) * (bmsVertices m - used.card - 1).factorial := by
              conv_lhs => arg 1; rw [hmu_eq]
          _ = (bmsVertices m - used.card).factorial := by rw [← Nat.factorial_succ, ← hmu_eq]
      rw [hsum_split, Nat.pow_add, Nat.pow_add]
      calc
        (bmsMonoBlockAssigns hm D used (C :: rest)).card *
            ((bmsVertices m - dMax) ^ r1 * (bmsVertices m - dMax) ^ rRest)
            = ((bmsMonoBlockAssigns hm D used (C :: rest)).card *
                (bmsVertices m - dMax) ^ rRest) * (bmsVertices m - dMax) ^ r1 := by ring
        _ ≤ ((∑ fC ∈ bmsMonoBlockAssigns hm C used [C],
                (bmsMonoBlockAssigns hm D' (used' fC) rest).card) *
                (bmsVertices m - dMax) ^ rRest) * (bmsVertices m - dMax) ^ r1 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard_sigma)
        _ = (∑ fC ∈ bmsMonoBlockAssigns hm C used [C],
                (bmsMonoBlockAssigns hm D' (used' fC) rest).card * (bmsVertices m - dMax) ^ rRest) *
                (bmsVertices m - dMax) ^ r1 := by
              rw [Finset.sum_mul]
        _ ≤ (∑ _fC ∈ bmsMonoBlockAssigns hm C used [C],
                m ^ rRest * (bmsVertices m - (used.card + C.card)).factorial) *
                (bmsVertices m - dMax) ^ r1 :=
              Nat.mul_le_mul_right _ (Finset.sum_le_sum heach)
        _ = (bmsMonoBlockAssigns hm C used [C]).card *
                (m ^ rRest * (bmsVertices m - (used.card + C.card)).factorial) *
                (bmsVertices m - dMax) ^ r1 := by simp [Finset.sum_const]
        _ ≤ ((bmsVertices m - used.card) * m ^ r1) *
                (m ^ rRest * (bmsVertices m - (used.card + C.card)).factorial) *
                (bmsVertices m - dMax) ^ r1 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsingle)
        _ = (m ^ r1 * m ^ rRest) *
              ((bmsVertices m - used.card) * (bmsVertices m - dMax) ^ r1 *
                (bmsVertices m - (used.card + C.card)).factorial) := by ring
        _ ≤ (m ^ r1 * m ^ rRest) * (bmsVertices m - used.card).factorial :=
              Nat.mul_le_mul_left _ hfact_mul

/-- **Exact `BMS` Permutation Counting Bound (`[propext, Classical.choice]`):**
for every `m ≥ 3`, `r` with `4 * r + 4 ≤ m ^ 2`, and `S : Finset (EdgeIdx (bmsVertices m))`
with `graphRank S ≤ r`, the number of `BMS` permutations `π` whose monochromatic edge set contains
`S` satisfies `count * m ^ graphRank S ≤ 2 ^ graphRank S * (bmsVertices m)!`. -/
theorem card_bmsPerms_containing_le {m r : Nat} (hm : 3 ≤ m) (hrm : 4 * r + 4 ≤ m ^ 2)
    (S : Finset (EdgeIdx (bmsVertices m))) (hS : graphRank S ≤ r) :
    ((Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))).filter
      (fun π => S ⊆ colorMonoEdges (bmsColoring m π))).card * m ^ graphRank S ≤
      2 ^ graphRank S * (bmsVertices m).factorial := by
  classical
  let bigComps := (bmsGraphComps S).filter (fun C => 2 ≤ C.card)
  let L := bigComps.toList
  have hnodup : L.Nodup := Finset.nodup_toList bigComps
  have hL_mem : ∀ C, C ∈ L ↔ C ∈ bigComps := fun C => Finset.mem_toList
  have hdisj : L.Pairwise Disjoint := by
    rw [List.pairwise_iff_get]
    intro i j hij
    have hi : L[i] ∈ bigComps := (hL_mem L[i]).mp (List.getElem_mem _)
    have hj : L[j] ∈ bigComps := (hL_mem L[j]).mp (List.getElem_mem _)
    have hne : L[i] ≠ L[j] := fun heq =>
      Nat.ne_of_lt hij (hnodup.getElem_inj_iff.mp heq)
    exact bmsGraphComps_disjoint S (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 hne
  have hsub : ∀ C ∈ L, C ⊆ Finset.univ ∧ 1 ≤ C.card := fun C hC =>
    ⟨Finset.subset_univ C, Nat.le_trans (by omega) (Finset.mem_filter.mp ((hL_mem C).mp hC)).2⟩
  have htoList_sum : ∀ (f : Finset (Fin (bmsVertices m)) → Nat),
      (L.map f).sum = ∑ C ∈ bigComps, f C := by
    intro f
    have hnodup_map : ∀ (l : List (Finset (Fin (bmsVertices m)))), l.Nodup →
        (l.map f).sum = ∑ C ∈ l.toFinset, f C := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
          rw [List.nodup_cons] at hl
          rw [List.map_cons, List.sum_cons, List.toFinset_cons,
            Finset.sum_insert (by simpa [List.mem_toFinset] using hl.1), ih hl.2]
    have hto : L.toFinset = bigComps := Finset.toList_toFinset bigComps
    rw [← hto]
    exact hnodup_map L hnodup
  have hrank_sum : (L.map (fun C => C.card - 1)).sum = graphRank S := by
    rw [htoList_sum (fun C => C.card - 1), ← bmsGraphComps_card_eq_rank S]
    have hzero : ∀ C ∈ bmsGraphComps S, C ∉ bigComps → C.card - 1 = 0 := by
      intro C hC hnot
      have hlt : C.card < 2 := by
        by_contra hge
        exact hnot (Finset.mem_filter.mpr ⟨hC, Nat.le_of_not_lt hge⟩)
      omega
    exact Finset.sum_subset (Finset.filter_subset _ _) hzero
  have hcard_sum : (L.map Finset.card).sum ≤ 2 * graphRank S := by
    rw [htoList_sum Finset.card]
    have h2 : ∑ C ∈ bigComps, C.card ≤ ∑ C ∈ bigComps, 2 * (C.card - 1) := by
      refine Finset.sum_le_sum fun C hC => ?_
      have hge := (Finset.mem_filter.mp hC).2
      omega
    have h3 : (∑ C ∈ bigComps, 2 * (C.card - 1)) = 2 * ∑ C ∈ bigComps, (C.card - 1) :=
      (Finset.mul_sum bigComps (fun C => C.card - 1) 2).symm
    have h4 : ∑ C ∈ bigComps, (C.card - 1) = graphRank S := by
      rw [← hrank_sum]; exact (htoList_sum (fun C => C.card - 1)).symm
    omega
  have hd : (∅ : Finset (Fin (bmsVertices m))).card + (L.map Finset.card).sum ≤ 2 * r := by
    simp only [Finset.card_empty, Nat.zero_add]; omega
  have hsum : (Finset.univ : Finset (Fin (bmsVertices m))).card +
      (∅ : Finset (Fin (bmsVertices m))).card ≤ bmsVertices m := by simp
  have hbound := card_bmsMonoBlock_list_le hm L Finset.univ ∅ hdisj hsub hd hsum
  simp only [Finset.card_empty, Nat.sub_zero, hrank_sum] at hbound
  let toFun : Equiv.Perm (Fin (bmsVertices m)) → (Fin (bmsVertices m) → Fin (bmsVertices m)) :=
    fun π => ⇑π
  have hinj_perm : Set.InjOn toFun ((Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))).filter
      (fun π => S ⊆ colorMonoEdges (bmsColoring m π))) := by
    intro p₁ _ p₂ _ heq
    exact Equiv.ext (congrFun heq)
  have himg_perm : ((Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))).filter
      (fun π => S ⊆ colorMonoEdges (bmsColoring m π))).image toFun ⊆
      bmsMonoBlockAssigns hm Finset.univ ∅ L := by
    intro f hf
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hf
    have hSmono : S ⊆ colorMonoEdges (bmsColoring m π) := (Finset.mem_filter.mp hπ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
    · intro v hv; exact False.elim (hv (Finset.mem_univ v))
    · intro u _ v _ heq; exact π.injective heq
    · intro v _ hv; exact Finset.notMem_empty _ hv
    · intro C hC
      have hC' : C ∈ bmsGraphComps S := (Finset.mem_filter.mp ((hL_mem C).mp hC)).1
      exact bmsGraphComps_mono_color S (bmsColoring m π) hSmono hC'
  have hperm_le : ((Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))).filter
      (fun π => S ⊆ colorMonoEdges (bmsColoring m π))).card *
      (bmsVertices m - 2 * r) ^ graphRank S ≤ m ^ graphRank S * (bmsVertices m).factorial := by
    have hle1 : ((Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))).filter
        (fun π => S ⊆ colorMonoEdges (bmsColoring m π))).card ≤
        (bmsMonoBlockAssigns hm Finset.univ ∅ L).card := by
      calc
        _ = (((Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))).filter
              (fun π => S ⊆ colorMonoEdges (bmsColoring m π))).image toFun).card :=
            (Finset.card_image_of_injOn hinj_perm).symm
        _ ≤ (bmsMonoBlockAssigns hm Finset.univ ∅ L).card := Finset.card_le_card himg_perm
    exact le_trans (Nat.mul_le_mul_right _ hle1) hbound
  have hm2_le : m ^ 2 ≤ 2 * (bmsVertices m - 2 * r) := by
    dsimp only [bmsVertices]
    omega
  have hm2_pow : (m ^ 2) ^ graphRank S ≤ (2 * (bmsVertices m - 2 * r)) ^ graphRank S :=
    Nat.pow_le_pow_left hm2_le (graphRank S)
  have hm_sub_pos : 0 < bmsVertices m - 2 * r := by
    have hm_pos : 0 < m ^ 2 := by rw [Nat.pow_two]; nlinarith
    omega
  have hden_pos : 0 < (bmsVertices m - 2 * r) ^ graphRank S := Nat.pow_pos hm_sub_pos
  have hmul_m : (((Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))).filter
      (fun π => S ⊆ colorMonoEdges (bmsColoring m π))).card * m ^ graphRank S) *
      (bmsVertices m - 2 * r) ^ graphRank S ≤
      (2 ^ graphRank S * (bmsVertices m).factorial) * (bmsVertices m - 2 * r) ^ graphRank S := by
    calc
      (((Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))).filter
          (fun π => S ⊆ colorMonoEdges (bmsColoring m π))).card * m ^ graphRank S) *
          (bmsVertices m - 2 * r) ^ graphRank S
          = (((Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))).filter
              (fun π => S ⊆ colorMonoEdges (bmsColoring m π))).card *
              (bmsVertices m - 2 * r) ^ graphRank S) * m ^ graphRank S := by ring
      _ ≤ (m ^ graphRank S * (bmsVertices m).factorial) * m ^ graphRank S :=
            Nat.mul_le_mul_right _ hperm_le
      _ = (m ^ 2) ^ graphRank S * (bmsVertices m).factorial := by
            rw [Nat.mul_comm (m ^ graphRank S), mul_assoc, ← Nat.mul_pow, ← Nat.pow_two]; ring
      _ ≤ (2 * (bmsVertices m - 2 * r)) ^ graphRank S * (bmsVertices m).factorial :=
            Nat.mul_le_mul_right _ hm2_pow
      _ = (2 ^ graphRank S * (bmsVertices m).factorial) * (bmsVertices m - 2 * r) ^ graphRank S := by
            rw [Nat.mul_pow]; ring
  exact Nat.le_of_mul_le_mul_right hmul_m hden_pos

private theorem exists_subset_graphRank_eq {M : Nat} :
    ∀ (S : Finset (EdgeIdx M)) {r : Nat}, r ≤ graphRank S →
      ∃ S₀ ⊆ S, graphRank S₀ = r := by
  classical
  intro S
  induction S using Finset.induction with
  | empty =>
      intro r hr
      rw [graphRank_empty] at hr
      have hr0 : r = 0 := by omega
      subst hr0
      exact ⟨∅, Finset.Subset.refl _, graphRank_empty M⟩
  | @insert e S' he ih =>
      intro r hr
      by_cases hle : r ≤ graphRank S'
      · obtain ⟨S₀, hsub, hreq⟩ := ih hle
        exact ⟨S₀, Finset.Subset.trans hsub (Finset.subset_insert _ _), hreq⟩
      · have hinc := graphRank_insert_le e S'
        have heq : graphRank (insert e S') = r := by omega
        exact ⟨insert e S', Finset.Subset.refl _, heq⟩

private theorem card_bmsPerms_containing_ge_rank {m r : Nat} (hm : 3 ≤ m) (hrm : 4 * r + 4 ≤ m ^ 2)
    (S : Finset (EdgeIdx (bmsVertices m))) (hS : r ≤ graphRank S) :
    ((Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))).filter
      (fun π => S ⊆ colorMonoEdges (bmsColoring m π))).card * m ^ r ≤
      2 ^ r * (bmsVertices m).factorial := by
  obtain ⟨S₀, hS₀sub, hS₀rank⟩ := exists_subset_graphRank_eq S hS
  have hfilt : ((Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))).filter
      (fun π => S ⊆ colorMonoEdges (bmsColoring m π))) ⊆
      (Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))).filter
        (fun π => S₀ ⊆ colorMonoEdges (bmsColoring m π)) := by
    intro π hπ
    rw [Finset.mem_filter] at hπ ⊢
    exact ⟨hπ.1, Finset.Subset.trans hS₀sub hπ.2⟩
  have hle := card_bmsPerms_containing_le hm hrm S₀ (le_of_eq hS₀rank)
  rw [hS₀rank] at hle
  exact le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card hfilt)) hle

/-! ## Section 4: `GraphApprox` BMS Exponential Monotone Real-Circuit Lower Bound -/

private noncomputable def bmsWireApprox {M : Nat} (approxes : List (GraphApprox M)) :
    MRCWire (M * M) → GraphApprox M
  | .const c => { base := c, supp := ∅, weight := fun _ => c }
  | .gate idx => approxes.getD idx { base := 0, supp := ∅, weight := fun _ => 0 }
  | .var x =>
      if h : ∃ e : EdgeIdx M, edgeToFin e = x then
        let e := h.choose
        { base := 0, supp := {({e} : Finset (EdgeIdx M))}, weight := fun _ => 1 }
      else { base := 0, supp := ∅, weight := fun _ => 0 }

private theorem bmsWireApprox_valid {r M : Nat} (hr : 2 ≤ r) (approxes : List (GraphApprox M))
    (hval : ∀ Φ ∈ approxes, ValidGraphApprox r M Φ) (w : MRCWire (M * M)) :
    ValidGraphApprox r M (bmsWireApprox approxes w) := by
  cases w with
  | const c =>
      dsimp only [bmsWireApprox]
      exact { card_le := by simp only [Finset.card_empty]; exact Nat.zero_le _,
              closed := (fun _ h => by cases h), rank_lt := (fun _ h => by cases h) }
  | gate idx =>
      by_cases hlt : idx < approxes.length
      · dsimp only [bmsWireApprox, List.getD]
        rw [List.getElem?_eq_getElem hlt, Option.getD_some]
        exact hval _ (List.getElem_mem hlt)
      · dsimp only [bmsWireApprox, List.getD]
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none]
        exact { card_le := by simp only [Finset.card_empty]; exact Nat.zero_le _,
                closed := (fun _ h => by cases h), rank_lt := (fun _ h => by cases h) }
  | var x =>
      dsimp only [bmsWireApprox]
      split_ifs with h
      · let e := h.choose
        have hcl : ∀ u v : Fin M, edgeReach ({e} : Finset (EdgeIdx M)) u v →
            u = v ∨ (u = e.1.1 ∧ v = e.1.2) ∨ (u = e.1.2 ∧ v = e.1.1) := by
          intro u v huv
          induction huv with
          | refl => exact Or.inl rfl
          | @tail b c _ hstep ih =>
              obtain ⟨e', he', hor⟩ := hstep
              rw [Finset.mem_singleton] at he'
              subst he'
              rcases ih with rfl | ⟨hu1, hb2⟩ | ⟨hu2, hb1⟩
              · rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)
                · exact Or.inr (Or.inr ⟨h2.symm, h1.symm⟩)
              · rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact absurd (h1.trans hb2) (Fin.ne_of_lt e.2)
                · exact Or.inl (hu1.trans h1)
              · rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl (hu2.trans h2)
                · exact absurd (h2.trans hb1).symm (Fin.ne_of_lt e.2)
        have hcl_eq : graphClosure ({e} : Finset (EdgeIdx M)) = {e} := by
          apply Finset.Subset.antisymm _ (subset_graphClosure _)
          intro e' he'
          simp only [graphClosure, Finset.mem_filter, Finset.mem_univ, true_and] at he'
          rcases hcl e'.1.1 e'.1.2 he' with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd (congrArg Fin.val heq) (Nat.ne_of_lt e'.2)
          · exact Finset.mem_singleton.mpr (Subtype.ext (Prod.ext h1 h2))
          · exact absurd (lt_trans e'.2 (by rw [h1, h2]; exact e.2)) (lt_irrefl _)
        have hr1 : graphRank ({e} : Finset (EdgeIdx M)) < r := by
          have he_not : e ∉ graphClosure (∅ : Finset (EdgeIdx M)) := by
            simp only [graphClosure, Finset.mem_filter, Finset.mem_univ, true_and]
            intro hrc
            have : ∀ u v : Fin M, edgeReach (∅ : Finset (EdgeIdx M)) u v → u = v := by
              intro u v h0
              induction h0 with
              | refl => rfl
              | tail _ hs _ => obtain ⟨_, hm', _⟩ := hs; cases hm'
            exact Nat.ne_of_lt e.2 (congrArg Fin.val (this e.1.1 e.1.2 hrc))
          have hgr := graphRank_insert_of_not_mem_closure he_not
          rw [graphRank_empty] at hgr
          change graphRank (insert e ∅) = 1 at hgr
          have hins : ({e} : Finset (EdgeIdx M)) = insert e ∅ := rfl
          rw [hins, hgr]
          omega
        refine { card_le := ?_, closed := (fun S hS => ?_), rank_lt := (fun S hS => ?_) }
        · simp only [Finset.card_singleton]; cases r <;> simp [treeSize]
        · rw [Finset.mem_singleton.mp hS]; exact hcl_eq
        · rw [Finset.mem_singleton.mp hS]; exact hr1
      · exact { card_le := by simp only [Finset.card_empty]; exact Nat.zero_le _,
                closed := (fun _ h => by cases h), rank_lt := (fun _ h => by cases h) }

private theorem bmsWireApprox_evalMono {M q : Nat} (approxes : List (GraphApprox M))
    (valsMono : List ℚ) (fM : Fin M → Fin q)
    (hMono : ∀ i (hi : i < approxes.length), valsMono.getD i 0 ≤ (approxes[i]).evalMono fM)
    (hlenM : valsMono.length = approxes.length) (w : MRCWire (M * M)) :
    MRCWire.eval (graphToAssign (colorMonoGraph fM)) valsMono w ≤
      (bmsWireApprox approxes w).evalMono fM := by
  classical
  cases w with
  | const c => simp [MRCWire.eval, bmsWireApprox, GraphApprox.evalMono]
  | gate idx =>
      dsimp only [MRCWire.eval, bmsWireApprox, List.getD]
      by_cases hlt : idx < approxes.length
      · simp only [List.getElem?_eq_getElem hlt, Option.getD_some]; exact hMono idx hlt
      · have hnot : approxes[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
        have hnotM : valsMono[idx]? = none := List.getElem?_eq_none (hlenM ▸ Nat.le_of_not_lt hlt)
        simp only [hnot, hnotM, Option.getD_none, GraphApprox.evalMono]
        simp [evalMax]
  | var x =>
      dsimp only [MRCWire.eval, bmsWireApprox]
      split_ifs with h
      · let e := h.choose
        have he_eq : edgeToFin e = x := h.choose_spec
        conv_lhs => rw [← he_eq, graphToAssign_edgeToFin]
        have he_iff : colorMonoGraph fM e = true ↔ e ∈ colorMonoEdges fM := by
          simp [colorMonoGraph, colorMonoEdges]
        by_cases heM : colorMonoGraph fM e = true
        · have heM' := he_iff.mp heM
          have hmem : ({e} : Finset (EdgeIdx M)) ∈
              ({({e} : Finset (EdgeIdx M))} : Finset (Finset (EdgeIdx M))).filter
                (fun S => S ⊆ colorMonoEdges fM) :=
            Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, Finset.singleton_subset_iff.mpr heM'⟩
          have hle := le_evalMax_of_mem (0 : ℚ) (fun _ => (1 : ℚ)) hmem
          simpa only [heM, boolToRat, ↓reduceIte, GraphApprox.evalMono] using hle
        · have hfalse : colorMonoGraph fM e = false := Bool.eq_false_iff.mpr heM
          rw [hfalse]
          exact le_evalMax_base _ _ _
      · dsimp only [graphToAssign]
        split_ifs with hij hi hj
        · exfalso
          apply h
          refine ⟨⟨(⟨x.val / M, hi⟩, ⟨x.val % M, hj⟩), hij⟩, Fin.ext ?_⟩
          dsimp only [edgeToFin]
          rw [Nat.mul_comm]
          exact Nat.div_add_mod x.val M
        all_goals simp [boolToRat, GraphApprox.evalMono, evalMax]

private theorem bmsWireApprox_evalComp {M q : Nat} (approxes : List (GraphApprox M))
    (valsComp : List ℚ) (fC : Fin M → Fin q)
    (hComp : ∀ i (hi : i < approxes.length), (approxes[i]).evalComp fC ≤ valsComp.getD i 0)
    (hlenC : valsComp.length = approxes.length) (w : MRCWire (M * M)) :
    (bmsWireApprox approxes w).evalComp fC ≤
      MRCWire.eval (graphToAssign (compGraph (colorMonoGraph fC))) valsComp w := by
  classical
  cases w with
  | const c => simp [MRCWire.eval, bmsWireApprox, GraphApprox.evalComp]
  | gate idx =>
      dsimp only [MRCWire.eval, bmsWireApprox, List.getD]
      by_cases hlt : idx < approxes.length
      · simp only [List.getElem?_eq_getElem hlt, Option.getD_some]; exact hComp idx hlt
      · have hnot : approxes[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
        have hnotC : valsComp[idx]? = none := List.getElem?_eq_none (hlenC ▸ Nat.le_of_not_lt hlt)
        simp only [hnot, hnotC, Option.getD_none, GraphApprox.evalComp]
        simp [evalMax]
  | var x =>
      dsimp only [MRCWire.eval, bmsWireApprox]
      split_ifs with h
      · let e := h.choose
        have he_eq : edgeToFin e = x := h.choose_spec
        conv_rhs => rw [← he_eq, graphToAssign_edgeToFin]
        have hC_iff : compGraph (colorMonoGraph fC) e = true ↔ e ∈ compColorEdges fC := by
          simp [compGraph, colorMonoGraph, compColorEdges]
        by_cases heC : compGraph (colorMonoGraph fC) e = true
        · rw [heC]
          dsimp only [GraphApprox.evalComp, boolToRat]
          rw [evalMax_le_iff]
          refine ⟨by norm_num, fun S hS => by
            have := (Finset.mem_filter.mp hS).1
            simp at this; subst this; norm_num⟩
        · have hfalse : compGraph (colorMonoGraph fC) e = false := Bool.eq_false_iff.mpr heC
          have hnotC : ¬ (e ∈ compColorEdges fC) := fun hh => heC (hC_iff.mpr hh)
          have hemp : ({({e} : Finset (EdgeIdx M))} : Finset (Finset (EdgeIdx M))).filter
              (fun S => S ⊆ compColorEdges fC) = ∅ := by
            ext S; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
              iff_false, not_and]
            rintro rfl hs; exact hnotC (Finset.singleton_subset_iff.mp hs)
          dsimp only [GraphApprox.evalComp]
          rw [hemp, hfalse]
          simp [boolToRat, evalMax]
      · dsimp only [graphToAssign]
        split_ifs with hij hi hj
        · exfalso
          apply h
          refine ⟨⟨(⟨x.val / M, hi⟩, ⟨x.val % M, hj⟩), hij⟩, Fin.ext ?_⟩
          dsimp only [edgeToFin]
          rw [Nat.mul_comm]
          exact Nat.div_add_mod x.val M
        all_goals simp [boolToRat, GraphApprox.evalComp, evalMax]

private theorem bms_graphClosure_subset_colorMonoEdges {M q : Nat} (f : Fin M → Fin q)
    {S : Finset (EdgeIdx M)} (hS : S ⊆ colorMonoEdges f) :
    graphClosure S ⊆ colorMonoEdges f := by
  classical
  intro e he
  simp only [graphClosure, Finset.mem_filter, Finset.mem_univ, true_and] at he
  simp only [colorMonoEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  have hconst : ∀ {u v : Fin M}, edgeReach S u v → f u = f v := by
    intro u v huv
    induction huv with
    | refl => rfl
    | tail _ hstep ih =>
        obtain ⟨e', he'S, hor⟩ := hstep
        have he' := hS he'S
        simp only [colorMonoEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he'
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ih.trans he'
        · exact ih.trans he'.symm
  exact hconst he

private theorem bms_combine_evalMono {M q : Nat} (g : ℚ → ℚ → ℚ)
    (hg : ∀ a₁ a₂ b₁ b₂, a₁ ≤ b₁ → a₂ ≤ b₂ → g a₁ a₂ ≤ g b₁ b₂)
    (Φ₁ Φ₂ : GraphApprox M) (f : Fin M → Fin q) :
    g (Φ₁.evalMono f) (Φ₂.evalMono f) ≤ (combineGraphApprox g Φ₁ Φ₂).evalMono f := by
  have hwit : ∀ (Φ : GraphApprox M),
      ∃ S ∈ insert ∅ Φ.supp, S ⊆ colorMonoEdges f ∧
        Φ.evalMono f ≤ (if S ∈ Φ.supp then max Φ.base (Φ.weight S) else Φ.base) := by
    intro Φ
    dsimp only [GraphApprox.evalMono]
    rcases evalMax_attained Φ.base Φ.weight (Φ.supp.filter (fun S => S ⊆ colorMonoEdges f)) with
        hbase | ⟨S, hSf, heq⟩
    · refine ⟨∅, Finset.mem_insert_self _ _, Finset.empty_subset _, ?_⟩
      rw [hbase]; split_ifs <;> simp
    · rw [Finset.mem_filter] at hSf
      refine ⟨S, Finset.mem_insert_of_mem hSf.1, hSf.2, ?_⟩
      rw [heq]; simp only [hSf.1, ↓reduceIte]; exact le_max_right _ _
  obtain ⟨S₁, hS₁m, hS₁sub, hS₁v⟩ := hwit Φ₁
  obtain ⟨S₂, hS₂m, hS₂sub, hS₂v⟩ := hwit Φ₂
  let T := graphClosure (S₁ ∪ S₂)
  have hTsub : T ⊆ colorMonoEdges f :=
    bms_graphClosure_subset_colorMonoEdges f (Finset.union_subset hS₁sub hS₂sub)
  have hp_mem : (S₁, S₂) ∈ (insert ∅ Φ₁.supp) ×ˢ (insert ∅ Φ₂.supp) :=
    Finset.mem_product.mpr ⟨hS₁m, hS₂m⟩
  have hT_supp : T ∈ (combineGraphApprox g Φ₁ Φ₂).supp :=
    Finset.mem_image.mpr ⟨(S₁, S₂), hp_mem, rfl⟩
  have hT_filt : T ∈ (combineGraphApprox g Φ₁ Φ₂).supp.filter (fun S => S ⊆ colorMonoEdges f) :=
    Finset.mem_filter.mpr ⟨hT_supp, hTsub⟩
  have hw_le := le_evalMax_of_mem (g Φ₁.base Φ₂.base)
    (fun p : Finset (EdgeIdx M) × Finset (EdgeIdx M) =>
      g (if p.1 ∈ Φ₁.supp then max Φ₁.base (Φ₁.weight p.1) else Φ₁.base)
        (if p.2 ∈ Φ₂.supp then max Φ₂.base (Φ₂.weight p.2) else Φ₂.base))
    (Finset.mem_filter.mpr ⟨hp_mem, rfl⟩ : (S₁, S₂) ∈
      ((insert ∅ Φ₁.supp) ×ˢ (insert ∅ Φ₂.supp)).filter (fun p => graphClosure (p.1 ∪ p.2) = T))
  exact le_trans (hg _ _ _ _ hS₁v hS₂v)
    (le_trans hw_le (le_evalMax_of_mem (combineGraphApprox g Φ₁ Φ₂).base
      (combineGraphApprox g Φ₁ Φ₂).weight hT_filt))

private theorem bms_combine_evalComp {M q : Nat} (g : ℚ → ℚ → ℚ)
    (hg : ∀ a₁ a₂ b₁ b₂, a₁ ≤ b₁ → a₂ ≤ b₂ → g a₁ a₂ ≤ g b₁ b₂)
    (Φ₁ Φ₂ : GraphApprox M) (f : Fin M → Fin q) :
    (combineGraphApprox g Φ₁ Φ₂).evalComp f ≤ g (Φ₁.evalComp f) (Φ₂.evalComp f) := by
  dsimp only [GraphApprox.evalComp]
  rw [evalMax_le_iff]
  have hbase : g Φ₁.base Φ₂.base ≤ g (Φ₁.evalComp f) (Φ₂.evalComp f) :=
    hg _ _ _ _ (le_evalMax_base _ _ _) (le_evalMax_base _ _ _)
  refine ⟨hbase, fun T hT => ?_⟩
  rw [Finset.mem_filter] at hT
  dsimp only [combineGraphApprox]
  rw [evalMax_le_iff]
  refine ⟨hbase, fun p hp => ?_⟩
  rw [Finset.mem_filter] at hp
  have hval : ∀ (Φ : GraphApprox M) {S : Finset (EdgeIdx M)}, S ⊆ compColorEdges f →
      (if S ∈ Φ.supp then max Φ.base (Φ.weight S) else Φ.base) ≤ Φ.evalComp f := by
    intro Φ S hS
    dsimp only [GraphApprox.evalComp]
    split_ifs with hmem
    · exact max_le (le_evalMax_base _ _ _)
        (le_evalMax_of_mem _ _ (Finset.mem_filter.mpr ⟨hmem, hS⟩))
    · exact le_evalMax_base _ _ _
  have hp1 : p.1 ⊆ compColorEdges f := fun e he =>
    hT.2 (hp.2 ▸ subset_graphClosure _ (Finset.mem_union_left p.2 he))
  have hp2 : p.2 ⊆ compColorEdges f := fun e he =>
    hT.2 (hp.2 ▸ subset_graphClosure _ (Finset.mem_union_right p.1 he))
  exact hg _ _ _ _ (hval Φ₁ hp1) (hval Φ₂ hp2)

private theorem bms_combine_supp_card_le {M : Nat} (g : ℚ → ℚ → ℚ)
    (Φ₁ Φ₂ : GraphApprox M) :
    (combineGraphApprox g Φ₁ Φ₂).supp.card ≤ (1 + Φ₁.supp.card) * (1 + Φ₂.supp.card) := by
  dsimp only [combineGraphApprox]
  calc
    ((insert ∅ Φ₁.supp ×ˢ insert ∅ Φ₂.supp).image (fun p => graphClosure (p.1 ∪ p.2))).card
        ≤ (insert ∅ Φ₁.supp ×ˢ insert ∅ Φ₂.supp).card := Finset.card_image_le
    _ = (insert ∅ Φ₁.supp).card * (insert ∅ Φ₂.supp).card := Finset.card_product _ _
    _ ≤ (1 + Φ₁.supp.card) * (1 + Φ₂.supp.card) := Nat.mul_le_mul
        (by rw [Nat.add_comm]; exact Finset.card_insert_le _ _)
        (by rw [Nat.add_comm]; exact Finset.card_insert_le _ _)

private theorem bms_truncate_bad_perms {m r : Nat} (hm : 3 ≤ m) (hrm : 4 * r + 4 ≤ m ^ 2)
    (Φ : GraphApprox (bmsVertices m)) :
    ((Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))).filter
      (fun π => (truncateRank r Φ).evalMono (bmsColoring m π) <
        Φ.evalMono (bmsColoring m π))).card * m ^ r ≤
      Φ.supp.card * (2 ^ r * (bmsVertices m).factorial) := by
  classical
  let bad := (Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))).filter
    (fun π => (truncateRank r Φ).evalMono (bmsColoring m π) < Φ.evalMono (bmsColoring m π))
  let hiSupp := Φ.supp.filter (fun S => r ≤ graphRank S)
  have hsub : bad ⊆ hiSupp.biUnion (fun S => Finset.univ.filter
      (fun π : Equiv.Perm (Fin (bmsVertices m)) => S ⊆ colorMonoEdges (bmsColoring m π))) := by
    intro π hπ
    have hlt := (Finset.mem_filter.mp hπ).2
    dsimp only [GraphApprox.evalMono] at hlt
    rcases evalMax_attained Φ.base Φ.weight
        (Φ.supp.filter (fun S => S ⊆ colorMonoEdges (bmsColoring m π))) with
        hbase | ⟨S, hSf, heq⟩
    · have hge := le_evalMax_base (truncateRank r Φ).base (truncateRank r Φ).weight
        ((truncateRank r Φ).supp.filter (fun S => S ⊆ colorMonoEdges (bmsColoring m π)))
      dsimp only [truncateRank] at hge
      rw [hbase] at hlt
      exact absurd hge (not_le_of_gt hlt)
    · rw [Finset.mem_filter] at hSf
      have hge_r : r ≤ graphRank S := by
        by_contra hlt_r
        have hlt_r' : graphRank S < r := Nat.lt_of_not_ge hlt_r
        have hmem_tr : S ∈ (truncateRank r Φ).supp.filter
            (fun S => S ⊆ colorMonoEdges (bmsColoring m π)) := by
          dsimp only [truncateRank]
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hSf.1, hlt_r'⟩, hSf.2⟩
        have hle := le_evalMax_of_mem (truncateRank r Φ).base (truncateRank r Φ).weight hmem_tr
        dsimp only [truncateRank] at hle
        rw [heq] at hlt
        exact absurd hle (not_le_of_gt hlt)
      exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨hSf.1, hge_r⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSf.2⟩⟩
  have hsum_le : bad.card * m ^ r ≤
      ∑ S ∈ hiSupp, ((Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))).filter
        (fun π => S ⊆ colorMonoEdges (bmsColoring m π))).card * m ^ r := by
    calc
      bad.card * m ^ r
          ≤ (hiSupp.biUnion (fun S => Finset.univ.filter
              (fun π : Equiv.Perm (Fin (bmsVertices m)) => S ⊆ colorMonoEdges (bmsColoring m π)))).card *
              m ^ r := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ ≤ (∑ S ∈ hiSupp, (Finset.univ.filter
              (fun π : Equiv.Perm (Fin (bmsVertices m)) => S ⊆ colorMonoEdges (bmsColoring m π))).card) *
              m ^ r := Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ S ∈ hiSupp, ((Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))).filter
              (fun π => S ⊆ colorMonoEdges (bmsColoring m π))).card * m ^ r := Finset.sum_mul _ _ _
  calc
    bad.card * m ^ r
        ≤ ∑ S ∈ hiSupp, ((Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))).filter
            (fun π => S ⊆ colorMonoEdges (bmsColoring m π))).card * m ^ r := hsum_le
    _ ≤ ∑ _S ∈ hiSupp, 2 ^ r * (bmsVertices m).factorial := Finset.sum_le_sum fun S hS =>
          card_bmsPerms_containing_ge_rank hm hrm S (Finset.mem_filter.mp hS).2
    _ = hiSupp.card * (2 ^ r * (bmsVertices m).factorial) := by simp [Finset.sum_const]
    _ ≤ Φ.supp.card * (2 ^ r * (bmsVertices m).factorial) :=
          Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)

private theorem bms_tree_bound_of_all_hit {r M : Nat}
    (ℱ : Finset (Finset (EdgeIdx M)))
    (hclosed : ∀ S ∈ ℱ, graphClosure S = S)
    (hrank : ∀ S ∈ ℱ, graphRank S < r)
    (hhit : ∀ K : Finset (EdgeIdx M), graphClosure K = K → graphRank K < r →
      (ℱ.filter (fun S => K ⊂ S)).Nonempty →
      ∃ T : Finset (EdgeIdx M), graphClosure T = T ∧ graphRank T < r ∧
        ∀ S ∈ ℱ, K ⊂ S → ∃ e ∈ T, e ∈ S ∧ e ∉ K) :
    ∀ d : Nat, ∀ K : Finset (EdgeIdx M), graphClosure K = K →
      r - graphRank K ≤ d →
      (ℱ.filter (fun S => K ⊆ S)).card ≤ treeSize r d := by
  classical
  intro d
  induction d with
  | zero =>
      intro K _ hle
      have hemp : ℱ.filter (fun S => K ⊆ S) = ∅ := by
        ext S
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hS hKS
        have h1 : graphRank S < r := hrank S hS
        have h2 : graphRank K ≤ graphRank S := graphRank_mono hKS
        omega
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
  | succ d ih =>
      intro K hK_closed hle
      by_cases hle' : r - graphRank K ≤ d
      · calc
          (ℱ.filter (fun S => K ⊆ S)).card ≤ treeSize r d := ih K hK_closed hle'
          _ ≤ 1 + r ^ 2 * treeSize r d := by
              by_cases hr0 : r = 0
              · cases d <;> simp [hr0, treeSize]
              have h1 : 1 ≤ r ^ 2 := Nat.one_le_pow 2 r (Nat.pos_of_ne_zero hr0)
              nlinarith
      have hK_lt : graphRank K < r := by omega
      let ℱK := ℱ.filter (fun S => K ⊂ S)
      have hsplit : ℱ.filter (fun S => K ⊆ S) ⊆ insert K ℱK := by
        intro S hS
        rw [Finset.mem_filter] at hS
        rcases eq_or_ne S K with rfl | hne
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨hS.1, Finset.ssubset_iff_subset_ne.mpr ⟨hS.2, hne.symm⟩⟩)
      have hcard_split : (ℱ.filter (fun S => K ⊆ S)).card ≤ 1 + ℱK.card := by
        calc
          (ℱ.filter (fun S => K ⊆ S)).card ≤ (insert K ℱK).card := Finset.card_le_card hsplit
          _ ≤ ℱK.card + 1 := Finset.card_insert_le _ _
          _ = 1 + ℱK.card := Nat.add_comm _ _
      by_cases hne : ℱK.Nonempty
      · obtain ⟨T, hT_closed, hT_lt, hT_hit⟩ := hhit K hK_closed hK_lt hne
        have hT_card : (T \ K).card ≤ r ^ 2 := by
          calc
            (T \ K).card ≤ T.card := Finset.card_le_card Finset.sdiff_subset
            _ = (graphClosure T).card := by rw [hT_closed]
            _ ≤ (graphRank T) ^ 2 := card_graphClosure_le_sq T
            _ ≤ r ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hT_lt) 2
        have hsub_union :
            ℱK ⊆ (T \ K).biUnion (fun e => ℱ.filter (fun S => graphClosure (insert e K) ⊆ S)) := by
          intro S hS
          rw [Finset.mem_filter] at hS
          obtain ⟨e, heT, heS, heK⟩ := hT_hit S hS.1 hS.2
          have hsub_cl : graphClosure (insert e K) ⊆ S := by
            rw [← hclosed S hS.1]
            exact graphClosure_mono (Finset.insert_subset_iff.mpr ⟨heS, hS.2.1⟩)
          exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_sdiff.mpr ⟨heT, heK⟩,
            Finset.mem_filter.mpr ⟨hS.1, hsub_cl⟩⟩
        have heach : ∀ e ∈ T \ K,
            (ℱ.filter (fun S => graphClosure (insert e K) ⊆ S)).card ≤ treeSize r d := by
          intro e he
          have heK : e ∉ K := (Finset.mem_sdiff.mp he).2
          have hnot : e ∉ graphClosure K := by rw [hK_closed]; exact heK
          have hrank_inc : graphRank (graphClosure (insert e K)) = graphRank K + 1 := by
            rw [graphRank_closure, graphRank_insert_of_not_mem_closure hnot]
          exact ih (graphClosure (insert e K)) (graphClosure_idem _) (by omega)
        calc
          (ℱ.filter (fun S => K ⊆ S)).card ≤ 1 + ℱK.card := hcard_split
          _ ≤ 1 + ∑ e ∈ T \ K,
                (ℱ.filter (fun S => graphClosure (insert e K) ⊆ S)).card :=
              Nat.add_le_add_left (Nat.le_trans (Finset.card_le_card hsub_union) Finset.card_biUnion_le) 1
          _ ≤ 1 + ∑ _e ∈ T \ K, treeSize r d :=
              Nat.add_le_add_left (Finset.sum_le_sum heach) 1
          _ = 1 + (T \ K).card * treeSize r d := by simp [Finset.sum_const]
          _ ≤ 1 + r ^ 2 * treeSize r d :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ hT_card) 1
          _ = treeSize r (d + 1) := rfl
      · have hemp : ℱK = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        rw [hemp, Finset.card_empty] at hcard_split
        have h1 : 1 ≤ treeSize r (d + 1) := by cases (d + 1) <;> simp [treeSize]
        omega

private theorem bms_card_hitting_perms_aux {m r : Nat} (hm : 3 ≤ m) (hrm : 4 * r + 4 ≤ m ^ 2)
    (ℱK : Finset (Finset (EdgeIdx (bmsVertices m)))) (K : Finset (EdgeIdx (bmsVertices m)))
    (hS_rank : ∀ S ∈ ℱK, graphRank S < r)
    (hnohit : ∀ T : Finset (EdgeIdx (bmsVertices m)), graphClosure T = T → graphRank T < r →
      ∃ S ∈ ℱK, ∀ e ∈ T, ¬ (e ∈ S ∧ e ∉ K)) :
    ∀ (k : Nat) (T : Finset (EdgeIdx (bmsVertices m))),
      graphClosure T = T → graphRank T + k = r →
      ((Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))).filter (fun π =>
        T ⊆ colorMonoEdges (bmsColoring m π) ∧
        ∀ S ∈ ℱK, ∃ e ∈ colorMonoEdges (bmsColoring m π), e ∈ S ∧ e ∉ K)).card * m ^ r
        ≤ (r ^ 2) ^ k * (2 ^ r * (bmsVertices m).factorial) := by
  classical
  intro k
  induction k with
  | zero =>
      intro T _ hsum
      have hTr : graphRank T = r := by omega
      have hsub :
          (Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))).filter (fun π =>
            T ⊆ colorMonoEdges (bmsColoring m π) ∧
            ∀ S ∈ ℱK, ∃ e ∈ colorMonoEdges (bmsColoring m π), e ∈ S ∧ e ∉ K)
          ⊆ Finset.univ.filter (fun π => T ⊆ colorMonoEdges (bmsColoring m π)) := by
        intro π hπ
        rw [Finset.mem_filter] at hπ ⊢
        exact ⟨hπ.1, hπ.2.1⟩
      calc
        ((Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))).filter (fun π =>
          T ⊆ colorMonoEdges (bmsColoring m π) ∧
          ∀ S ∈ ℱK, ∃ e ∈ colorMonoEdges (bmsColoring m π), e ∈ S ∧ e ∉ K)).card * m ^ r
            ≤ (Finset.univ.filter (fun π => T ⊆ colorMonoEdges (bmsColoring m π))).card * m ^ r :=
              Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
        _ ≤ 2 ^ r * (bmsVertices m).factorial :=
              card_bmsPerms_containing_ge_rank hm hrm T (by omega)
        _ = (r ^ 2) ^ 0 * (2 ^ r * (bmsVertices m).factorial) := by simp
  | succ k ih =>
      intro T hTc hsum
      have hT_lt : graphRank T < r := by omega
      obtain ⟨S, hSF, hS_disj⟩ := hnohit T hTc hT_lt
      have hS_card : (S \ K).card ≤ r ^ 2 := by
        calc
          (S \ K).card ≤ S.card := Finset.card_le_card Finset.sdiff_subset
          _ ≤ (graphClosure S).card := Finset.card_le_card (subset_graphClosure S)
          _ ≤ (graphRank S) ^ 2 := card_graphClosure_le_sq S
          _ ≤ r ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt (hS_rank S hSF)) 2
      let lhs := (Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))).filter (fun π =>
        T ⊆ colorMonoEdges (bmsColoring m π) ∧
        ∀ S' ∈ ℱK, ∃ e ∈ colorMonoEdges (bmsColoring m π), e ∈ S' ∧ e ∉ K)
      have hsub : lhs ⊆ (S \ K).biUnion (fun e =>
          Finset.univ.filter (fun π : Equiv.Perm (Fin (bmsVertices m)) =>
            graphClosure (insert e T) ⊆ colorMonoEdges (bmsColoring m π) ∧
            ∀ S' ∈ ℱK, ∃ e' ∈ colorMonoEdges (bmsColoring m π), e' ∈ S' ∧ e' ∉ K)) := by
        intro π hπ
        rw [Finset.mem_filter] at hπ
        obtain ⟨e, he_mono, heS, heK⟩ := hπ.2.2 S hSF
        have hcl_sub : graphClosure (insert e T) ⊆ colorMonoEdges (bmsColoring m π) :=
          bms_graphClosure_subset_colorMonoEdges _ (Finset.insert_subset_iff.mpr ⟨he_mono, hπ.2.1⟩)
        exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_sdiff.mpr ⟨heS, heK⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl_sub, hπ.2.2⟩⟩
      have heach : ∀ e ∈ S \ K,
          ((Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))).filter (fun π =>
            graphClosure (insert e T) ⊆ colorMonoEdges (bmsColoring m π) ∧
            ∀ S' ∈ ℱK, ∃ e' ∈ colorMonoEdges (bmsColoring m π), e' ∈ S' ∧ e' ∉ K)).card * m ^ r
            ≤ (r ^ 2) ^ k * (2 ^ r * (bmsVertices m).factorial) := by
        intro e he
        rw [Finset.mem_sdiff] at he
        have heT : e ∉ T := fun h => hS_disj e h ⟨he.1, he.2⟩
        have hnot : e ∉ graphClosure T := by rw [hTc]; exact heT
        have hrank_inc : graphRank (graphClosure (insert e T)) = graphRank T + 1 := by
          rw [graphRank_closure, graphRank_insert_of_not_mem_closure hnot]
        exact ih (graphClosure (insert e T)) (graphClosure_idem _) (by omega)
      calc
        lhs.card * m ^ r
            ≤ ((S \ K).biUnion (fun e =>
                Finset.univ.filter (fun π : Equiv.Perm (Fin (bmsVertices m)) =>
                  graphClosure (insert e T) ⊆ colorMonoEdges (bmsColoring m π) ∧
                  ∀ S' ∈ ℱK, ∃ e' ∈ colorMonoEdges (bmsColoring m π), e' ∈ S' ∧ e' ∉ K))).card * m ^ r :=
              Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
        _ ≤ (∑ e ∈ S \ K, ((Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))).filter (fun π =>
                graphClosure (insert e T) ⊆ colorMonoEdges (bmsColoring m π) ∧
                ∀ S' ∈ ℱK, ∃ e' ∈ colorMonoEdges (bmsColoring m π), e' ∈ S' ∧ e' ∉ K)).card) * m ^ r :=
              Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = ∑ e ∈ S \ K, ((Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))).filter (fun π =>
                graphClosure (insert e T) ⊆ colorMonoEdges (bmsColoring m π) ∧
                ∀ S' ∈ ℱK, ∃ e' ∈ colorMonoEdges (bmsColoring m π), e' ∈ S' ∧ e' ∉ K)).card * m ^ r :=
              Finset.sum_mul _ _ _
        _ ≤ ∑ _e ∈ S \ K, (r ^ 2) ^ k * (2 ^ r * (bmsVertices m).factorial) := Finset.sum_le_sum heach
        _ = (S \ K).card * ((r ^ 2) ^ k * (2 ^ r * (bmsVertices m).factorial)) := by simp [Finset.sum_const]
        _ ≤ r ^ 2 * ((r ^ 2) ^ k * (2 ^ r * (bmsVertices m).factorial)) := Nat.mul_le_mul_right _ hS_card
        _ = (r ^ 2) ^ (k + 1) * (2 ^ r * (bmsVertices m).factorial) := by
              rw [← mul_assoc, ← pow_succ']

private noncomputable def bmsApproxPotential {M : Nat} (Φ : GraphApprox M) : Nat :=
  ∑ S ∈ Φ.supp, (graphRank S + 1)

private noncomputable def bmsPluckOneStep {M : Nat} (Φ : GraphApprox M)
    (K Smin : Finset (EdgeIdx M)) : GraphApprox M :=
  { base := Φ.base
    supp := insert K (Φ.supp.erase Smin)
    weight := fun T =>
      if T = K then
        max (if K ∈ Φ.supp then max Φ.base (Φ.weight K) else Φ.base) (Φ.weight Smin)
      else Φ.weight T }

private theorem bmsPluckOneStep_potential_lt {M : Nat} (Φ : GraphApprox M)
    (K Smin : Finset (EdgeIdx M)) (hKc : graphClosure K = K)
    (hSmin : Smin ∈ Φ.supp) (hKS : K ⊂ Smin) :
    bmsApproxPotential (bmsPluckOneStep Φ K Smin) < bmsApproxPotential Φ := by
  have hex : ∃ e ∈ Smin, e ∉ K := by
    by_contra hno
    apply hKS.2
    intro x hx
    by_contra hnx
    exact hno ⟨x, hx, hnx⟩
  obtain ⟨e, heS, heK⟩ := hex
  have hnot : e ∉ graphClosure K := by rw [hKc]; exact heK
  have hrank_lt : graphRank K < graphRank Smin := by
    have hinc := graphRank_insert_of_not_mem_closure hnot
    have hmono := graphRank_mono (Finset.insert_subset_iff.mpr ⟨heS, hKS.1⟩)
    omega
  have hsum_erase :
      bmsApproxPotential Φ = (graphRank Smin + 1) + ∑ S ∈ Φ.supp.erase Smin, (graphRank S + 1) := by
    dsimp only [bmsApproxPotential]
    rw [← Finset.add_sum_erase Φ.supp (fun S => graphRank S + 1) hSmin]
  have hsum_ins :
      bmsApproxPotential (bmsPluckOneStep Φ K Smin) ≤
        (graphRank K + 1) + ∑ S ∈ Φ.supp.erase Smin, (graphRank S + 1) := by
    dsimp only [bmsApproxPotential, bmsPluckOneStep]
    by_cases hKm : K ∈ Φ.supp.erase Smin
    · rw [Finset.insert_eq_of_mem hKm]; omega
    · rw [Finset.sum_insert hKm]
  omega

private theorem bmsPluckOneStep_evalMono {M q₁ : Nat} (Φ : GraphApprox M)
    (K Smin : Finset (EdgeIdx M)) (hKS : K ⊂ Smin) (f : Fin M → Fin q₁) :
    Φ.evalMono f ≤ (bmsPluckOneStep Φ K Smin).evalMono f := by
  dsimp only [GraphApprox.evalMono]
  rw [evalMax_le_iff]
  refine ⟨le_evalMax_base _ _ _, fun S hS => ?_⟩
  rw [Finset.mem_filter] at hS
  rcases eq_or_ne S Smin with rfl | hne
  · have hKmem : K ∈ (bmsPluckOneStep Φ K S).supp.filter (fun T => T ⊆ colorMonoEdges f) := by
      dsimp only [bmsPluckOneStep]
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, Finset.Subset.trans hKS.1 hS.2⟩
    have hle := le_evalMax_of_mem (bmsPluckOneStep Φ K S).base (bmsPluckOneStep Φ K S).weight hKmem
    have hw : Φ.weight S ≤ (bmsPluckOneStep Φ K S).weight K := by
      dsimp only [bmsPluckOneStep]; simp only [↓reduceIte]; exact le_max_right _ _
    exact le_trans hw hle
  · have hmem : S ∈ (bmsPluckOneStep Φ K Smin).supp.filter (fun T => T ⊆ colorMonoEdges f) := by
      dsimp only [bmsPluckOneStep]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hS.1⟩), hS.2⟩
    have hle := le_evalMax_of_mem (bmsPluckOneStep Φ K Smin).base
      (bmsPluckOneStep Φ K Smin).weight hmem
    have hw : Φ.weight S ≤ (bmsPluckOneStep Φ K Smin).weight S := by
      dsimp only [bmsPluckOneStep]
      split_ifs with heq hKin
      · subst heq; exact le_trans (le_max_right _ _) (le_max_left _ _)
      · subst heq; exact absurd hS.1 hKin
      · exact le_rfl
    exact le_trans hw hle

private theorem bmsPluckOneStep_evalComp_bad_card {m r : Nat} (hm : 3 ≤ m)
    (hrm : 4 * r + 4 ≤ m ^ 2)
    (Φ : GraphApprox (bmsVertices m)) (K Smin : Finset (EdgeIdx (bmsVertices m)))
    (hrank : ∀ S ∈ Φ.supp, graphRank S < r)
    (hSmin_mem : Smin ∈ Φ.supp.filter (fun S => K ⊂ S))
    (hSmin_min : ∀ S ∈ Φ.supp.filter (fun S => K ⊂ S), Φ.weight Smin ≤ Φ.weight S)
    (hnohit : ∀ T : Finset (EdgeIdx (bmsVertices m)), graphClosure T = T → graphRank T < r →
      ∃ S ∈ Φ.supp, K ⊂ S ∧ ∀ e ∈ T, ¬ (e ∈ S ∧ e ∉ K)) :
    ((Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))).filter
      (fun τ => Φ.evalComp (bmsColoring m τ) <
        (bmsPluckOneStep Φ K Smin).evalComp (bmsColoring m τ))).card * m ^ r ≤
      r ^ (2 * r) * (2 ^ r * (bmsVertices m).factorial) := by
  classical
  let ℱK := Φ.supp.filter (fun S => K ⊂ S)
  let bad := (Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))).filter
    (fun τ => Φ.evalComp (bmsColoring m τ) < (bmsPluckOneStep Φ K Smin).evalComp (bmsColoring m τ))
  have hsub : bad ⊆ (Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))).filter (fun τ =>
      (∅ : Finset (EdgeIdx (bmsVertices m))) ⊆ colorMonoEdges (bmsColoring m τ) ∧
      ∀ S ∈ ℱK, ∃ e ∈ colorMonoEdges (bmsColoring m τ), e ∈ S ∧ e ∉ K) := by
    intro τ hτ
    have hlt := (Finset.mem_filter.mp hτ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.empty_subset _, ?_⟩
    dsimp only [GraphApprox.evalComp] at hlt
    rcases evalMax_attained (bmsPluckOneStep Φ K Smin).base (bmsPluckOneStep Φ K Smin).weight
        ((bmsPluckOneStep Φ K Smin).supp.filter
          (fun S => S ⊆ compColorEdges (bmsColoring m τ))) with hbase | ⟨T, hTf, hTeq⟩
    · have hge := le_evalMax_base Φ.base Φ.weight
        (Φ.supp.filter (fun S => S ⊆ compColorEdges (bmsColoring m τ)))
      rw [hbase] at hlt
      exact absurd hge (not_le_of_gt hlt)
    · rw [Finset.mem_filter] at hTf
      have hT_K : T = K := by
        by_contra hne
        have hT_old : T ∈ Φ.supp := by
          dsimp only [bmsPluckOneStep] at hTf
          exact (Finset.mem_erase.mp ((Finset.mem_insert.mp hTf.1).resolve_left hne)).2
        have hw_eq : (bmsPluckOneStep Φ K Smin).weight T = Φ.weight T := by
          dsimp only [bmsPluckOneStep]; simp only [hne, ↓reduceIte]
        have hle := le_evalMax_of_mem Φ.base Φ.weight
          (Finset.mem_filter.mpr ⟨hT_old, hTf.2⟩ :
            T ∈ Φ.supp.filter (fun S => S ⊆ compColorEdges (bmsColoring m τ)))
        rw [hTeq, hw_eq] at hlt
        exact absurd hle (not_le_of_gt hlt)
      rcases hT_K with rfl
      have hK_lt : Φ.evalComp (bmsColoring m τ) < Φ.weight Smin := by
        have hw_lt : Φ.evalComp (bmsColoring m τ) < (bmsPluckOneStep Φ T Smin).weight T := by
          simpa only [GraphApprox.evalComp, hTeq] using hlt
        dsimp only [bmsPluckOneStep] at hw_lt
        simp only [↓reduceIte] at hw_lt
        split_ifs at hw_lt with hKin
        · rcases lt_max_iff.mp hw_lt with h1 | h2
          · exfalso
            rcases lt_max_iff.mp h1 with hbase | hwK
            · exact not_lt_of_ge (le_evalMax_base _ _ _) hbase
            · exact not_lt_of_ge (le_evalMax_of_mem Φ.base Φ.weight
                (Finset.mem_filter.mpr ⟨hKin, hTf.2⟩ :
                  T ∈ Φ.supp.filter (fun S => S ⊆ compColorEdges (bmsColoring m τ)))) hwK
          · exact h2
        · rcases lt_max_iff.mp hw_lt with hbase | h2
          · exact False.elim (not_lt_of_ge (le_evalMax_base _ _ _) hbase)
          · exact h2
      intro S hS
      by_contra hnone
      have hSsub : S ⊆ compColorEdges (bmsColoring m τ) := by
        intro e he
        by_cases heK : e ∈ T
        · exact hTf.2 heK
        · by_contra he_not
          apply hnone
          refine ⟨e, ?_, he, heK⟩
          simp only [compColorEdges, colorMonoEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he_not ⊢
          exact of_decide_eq_true (by simpa using he_not)
      have hle_S := le_evalMax_of_mem Φ.base Φ.weight
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1, hSsub⟩ :
          S ∈ Φ.supp.filter (fun S => S ⊆ compColorEdges (bmsColoring m τ)))
      have hmin_S := hSmin_min S hS
      exact absurd (le_trans hmin_S hle_S) (not_le_of_gt hK_lt)
  have haux := bms_card_hitting_perms_aux hm hrm ℱK K
    (fun S hS => hrank S (Finset.mem_filter.mp hS).1)
    (fun T hTc hTr => by
      obtain ⟨S, hSsupp, hKS, hdisj⟩ := hnohit T hTc hTr
      exact ⟨S, Finset.mem_filter.mpr ⟨hSsupp, hKS⟩, hdisj⟩)
    r ∅ (by
      ext e
      simp only [graphClosure, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro hr
      have : ∀ u v : Fin (bmsVertices m), edgeReach (∅ : Finset (EdgeIdx (bmsVertices m))) u v → u = v := by
        intro u v h0
        induction h0 with
        | refl => rfl
        | tail _ hs _ => obtain ⟨_, hm', _⟩ := hs; cases hm'
      exact Nat.ne_of_lt e.2 (congrArg Fin.val (this e.1.1 e.1.2 hr)))
    (by rw [graphRank_empty, Nat.zero_add])
  rw [← Nat.pow_mul] at haux
  exact le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)) haux

private theorem bms_pluck_reduce_exists {m r : Nat} (hm : 3 ≤ m) (hrm : 4 * r + 4 ≤ m ^ 2) :
    ∀ (k : Nat) (Φ : GraphApprox (bmsVertices m)),
      bmsApproxPotential Φ ≤ k →
      (∀ S ∈ Φ.supp, graphClosure S = S) →
      (∀ S ∈ Φ.supp, graphRank S < r) →
      ∃ (Φ' : GraphApprox (bmsVertices m))
        (bad : Finset (Equiv.Perm (Fin (bmsVertices m)))),
        ValidGraphApprox r (bmsVertices m) Φ' ∧
        bad.card * m ^ r ≤ bmsApproxPotential Φ * (r ^ (2 * r) * (2 ^ r * (bmsVertices m).factorial)) ∧
        (∀ π : Equiv.Perm (Fin (bmsVertices m)), Φ.evalMono (bmsColoring m π) ≤ Φ'.evalMono (bmsColoring m π)) ∧
        (∀ τ ∉ bad, Φ'.evalComp (bmsColoring m τ) ≤ Φ.evalComp (bmsColoring m τ)) := by
  classical
  intro k
  induction k with
  | zero =>
      intro Φ hpot hclosed hrank
      have hcard0 : Φ.supp.card = 0 := by
        by_contra hne
        obtain ⟨S, hS⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
        have h1 : 1 ≤ graphRank S + 1 := Nat.le_add_left 1 _
        have h2 : graphRank S + 1 ≤ bmsApproxPotential Φ := by
          dsimp only [bmsApproxPotential]
          exact Finset.single_le_sum (f := fun S : Finset (EdgeIdx (bmsVertices m)) => graphRank S + 1)
            (fun _ _ => Nat.zero_le _) hS
        omega
      refine ⟨Φ, ∅, { card_le := ?_, closed := hclosed, rank_lt := hrank }, by simp,
        fun _ => le_rfl, fun _ _ => le_rfl⟩
      rw [hcard0]; exact Nat.zero_le _
  | succ k ih =>
      intro Φ hpot hclosed hrank
      by_cases hcard_le : Φ.supp.card ≤ treeSize r r
      · refine ⟨Φ, ∅, { card_le := hcard_le, closed := hclosed, rank_lt := hrank }, by simp,
          fun _ => le_rfl, fun _ _ => le_rfl⟩
      have hgt : treeSize r r < Φ.supp.card := Nat.lt_of_not_ge hcard_le
      have hexK : ∃ K : Finset (EdgeIdx (bmsVertices m)), graphClosure K = K ∧ graphRank K < r ∧
          (Φ.supp.filter (fun S => K ⊂ S)).Nonempty ∧
          ∀ T : Finset (EdgeIdx (bmsVertices m)), graphClosure T = T → graphRank T < r →
            ∃ S ∈ Φ.supp, K ⊂ S ∧ ∀ e ∈ T, ¬ (e ∈ S ∧ e ∉ K) := by
        by_contra hno
        have hhit : ∀ K : Finset (EdgeIdx (bmsVertices m)), graphClosure K = K → graphRank K < r →
            (Φ.supp.filter (fun S => K ⊂ S)).Nonempty →
            ∃ T : Finset (EdgeIdx (bmsVertices m)), graphClosure T = T ∧ graphRank T < r ∧
              ∀ S ∈ Φ.supp, K ⊂ S → ∃ e ∈ T, e ∈ S ∧ e ∉ K := by
          intro K hKc hKr hne
          by_contra hnoT
          apply hno
          refine ⟨K, hKc, hKr, hne, fun T hTc hTr => ?_⟩
          by_contra hS
          apply hnoT
          refine ⟨T, hTc, hTr, fun S hSF hKS => ?_⟩
          by_contra he
          exact hS ⟨S, hSF, hKS, fun e heT hc => he ⟨e, heT, hc⟩⟩
        have hbound := bms_tree_bound_of_all_hit Φ.supp hclosed hrank hhit r ∅ (by
          ext e
          simp only [graphClosure, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          intro hr
          have : ∀ u v : Fin (bmsVertices m),
              edgeReach (∅ : Finset (EdgeIdx (bmsVertices m))) u v → u = v := by
            intro u v h0
            induction h0 with
            | refl => rfl
            | tail _ hs _ => obtain ⟨_, hm', _⟩ := hs; cases hm'
          exact Nat.ne_of_lt e.2 (congrArg Fin.val (this e.1.1 e.1.2 hr))) (by omega)
        have hfilt : Φ.supp.filter (fun S => (∅ : Finset (EdgeIdx (bmsVertices m))) ⊆ S) = Φ.supp := by
          ext S; simp
        rw [hfilt] at hbound
        omega
      obtain ⟨K, hKc, hKr, hKne, hnohit⟩ := hexK
      let ℱK := Φ.supp.filter (fun S => K ⊂ S)
      obtain ⟨Smin, hSmin_mem, hSmin_min⟩ := finset_exists_min_weight ℱK hKne Φ.weight
      let Φ1 := bmsPluckOneStep Φ K Smin
      have hSmin_supp : Smin ∈ Φ.supp := (Finset.mem_filter.mp hSmin_mem).1
      have hKSmin : K ⊂ Smin := (Finset.mem_filter.mp hSmin_mem).2
      have hpot_lt : bmsApproxPotential Φ1 < bmsApproxPotential Φ :=
        bmsPluckOneStep_potential_lt Φ K Smin hKc hSmin_supp hKSmin
      have h1closed : ∀ S ∈ Φ1.supp, graphClosure S = S := by
        intro S hS
        dsimp only [Φ1, bmsPluckOneStep] at hS
        rcases Finset.mem_insert.mp hS with rfl | hSe
        · exact hKc
        · exact hclosed S (Finset.mem_erase.mp hSe).2
      have h1rank : ∀ S ∈ Φ1.supp, graphRank S < r := by
        intro S hS
        dsimp only [Φ1, bmsPluckOneStep] at hS
        rcases Finset.mem_insert.mp hS with rfl | hSe
        · exact hKr
        · exact hrank S (Finset.mem_erase.mp hSe).2
      obtain ⟨Φ', bad', hval', hbad'_card, hmono', hcomp'⟩ := ih Φ1 (by omega) h1closed h1rank
      let bad1 := (Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))).filter
        (fun τ => Φ.evalComp (bmsColoring m τ) < Φ1.evalComp (bmsColoring m τ))
      have hbad1_card : bad1.card * m ^ r ≤ r ^ (2 * r) * (2 ^ r * (bmsVertices m).factorial) :=
        bmsPluckOneStep_evalComp_bad_card hm hrm Φ K Smin hrank hSmin_mem hSmin_min hnohit
      refine ⟨Φ', bad1 ∪ bad', hval', ?_, ?_, ?_⟩
      · have hpot_ge : bmsApproxPotential Φ1 + 1 ≤ bmsApproxPotential Φ := hpot_lt
        calc
          (bad1 ∪ bad').card * m ^ r
              ≤ (bad1.card + bad'.card) * m ^ r := Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
          _ = bad1.card * m ^ r + bad'.card * m ^ r := Nat.add_mul _ _ _
          _ ≤ r ^ (2 * r) * (2 ^ r * (bmsVertices m).factorial) +
                bmsApproxPotential Φ1 * (r ^ (2 * r) * (2 ^ r * (bmsVertices m).factorial)) :=
              Nat.add_le_add hbad1_card hbad'_card
          _ = (bmsApproxPotential Φ1 + 1) * (r ^ (2 * r) * (2 ^ r * (bmsVertices m).factorial)) := by ring
          _ ≤ bmsApproxPotential Φ * (r ^ (2 * r) * (2 ^ r * (bmsVertices m).factorial)) :=
              Nat.mul_le_mul_right _ hpot_ge
      · intro π
        exact le_trans (bmsPluckOneStep_evalMono Φ K Smin hKSmin _) (hmono' π)
      · intro τ hτ
        have h1 : τ ∉ bad1 := fun h => hτ (Finset.mem_union_left _ h)
        have h2 : τ ∉ bad' := fun h => hτ (Finset.mem_union_right _ h)
        have hle1 : Φ1.evalComp (bmsColoring m τ) ≤ Φ.evalComp (bmsColoring m τ) := by
          by_contra hlt
          exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hlt⟩)
        exact le_trans (hcomp' τ h2) hle1

private theorem bms_evalMRCGates_build_approx {m r : Nat} (hm : 3 ≤ m)
    (hr : 2 ≤ r) (hrm : 4 * r + 4 ≤ m ^ 2)
    (gs : List (MRCGate (bmsVertices m * bmsVertices m)))
    (hbin : ∀ g ∈ gs, ∃ fn hmono wL wR, g = MRCGate.binary fn hmono wL wR) :
    ∀ (accApprox : List (GraphApprox (bmsVertices m)))
      (accMono : Equiv.Perm (Fin (bmsVertices m)) → List ℚ)
      (accComp : Equiv.Perm (Fin (bmsVertices m)) → List ℚ)
      (accBadMono : Finset (Equiv.Perm (Fin (bmsVertices m))))
      (accBadComp : Finset (Equiv.Perm (Fin (bmsVertices m)))),
      (∀ π, (accMono π).length = accApprox.length) →
      (∀ τ, (accComp τ).length = accApprox.length) →
      (∀ Φ ∈ accApprox, ValidGraphApprox r (bmsVertices m) Φ) →
      (∀ π ∉ accBadMono, ∀ i (hi : i < accApprox.length),
        (accMono π).getD i 0 ≤ (accApprox[i]).evalMono (bmsColoring m π)) →
      (∀ τ ∉ accBadComp, ∀ i (hi : i < accApprox.length),
        (accApprox[i]).evalComp (bmsColoring m τ) ≤ (accComp τ).getD i 0) →
      ∃ (outApprox : List (GraphApprox (bmsVertices m)))
        (badMono badComp : Finset (Equiv.Perm (Fin (bmsVertices m)))),
        outApprox.length = accApprox.length + gs.length ∧
        (∀ Φ ∈ outApprox, ValidGraphApprox r (bmsVertices m) Φ) ∧
        badMono.card * m ^ r ≤
          accBadMono.card * m ^ r + gs.length * (16 * r ^ (4 * r) * (2 ^ r * (bmsVertices m).factorial)) ∧
        badComp.card * m ^ r ≤
          accBadComp.card * m ^ r + gs.length * (16 * r * r ^ (6 * r) * (2 ^ r * (bmsVertices m).factorial)) ∧
        (∀ π ∉ badMono, ∀ i (hi : i < outApprox.length),
          (evalMRCGates (graphToAssign (bmsGoodGraph m π)) gs (accMono π)).getD i 0 ≤
            (outApprox[i]).evalMono (bmsColoring m π)) ∧
        (∀ τ ∉ badComp, ∀ i (hi : i < outApprox.length),
          (outApprox[i]).evalComp (bmsColoring m τ) ≤
            (evalMRCGates (graphToAssign (bmsBadGraph m τ)) gs (accComp τ)).getD i 0) := by
  classical
  induction gs with
  | nil =>
      intro accApprox accMono accComp accBadMono accBadComp _ _ hval hM hC
      exact ⟨accApprox, accBadMono, accBadComp, rfl, hval, by simp, by simp, hM, hC⟩
  | cons g rest ih =>
      intro accApprox accMono accComp accBadMono accBadComp hlenM hlenC hval hM hC
      obtain ⟨fn, hmono, wL, wR, rfl⟩ := hbin g (List.mem_cons_self ..)
      have hrest_bin : ∀ g' ∈ rest, ∃ fn hmono wL wR, g' = MRCGate.binary fn hmono wL wR :=
        fun g' hg' => hbin g' (List.mem_cons_of_mem _ hg')
      let ΦL := bmsWireApprox accApprox wL
      let ΦR := bmsWireApprox accApprox wR
      have hvalL := bmsWireApprox_valid hr accApprox hval wL
      have hvalR := bmsWireApprox_valid hr accApprox hval wR
      let Φcomb := combineGraphApprox fn ΦL ΦR
      let Φtr := truncateRank r Φcomb
      have hcomb_card : Φcomb.supp.card ≤ 16 * r ^ (4 * r) := by
        have h1 : 1 ≤ treeSize r r := by cases r <;> simp [treeSize]
        have h2 : treeSize r r ≤ 2 * r ^ (2 * r) := treeSize_le hr
        have htrL : 1 + ΦL.supp.card ≤ 4 * r ^ (2 * r) := by
          have hΦL_le : ΦL.supp.card ≤ treeSize r r := hvalL.card_le
          omega
        have htrR : 1 + ΦR.supp.card ≤ 4 * r ^ (2 * r) := by
          have hΦR_le : ΦR.supp.card ≤ treeSize r r := hvalR.card_le
          omega
        calc
          Φcomb.supp.card ≤ (1 + ΦL.supp.card) * (1 + ΦR.supp.card) :=
              bms_combine_supp_card_le fn ΦL ΦR
          _ ≤ (4 * r ^ (2 * r)) * (4 * r ^ (2 * r)) := Nat.mul_le_mul htrL htrR
          _ = 16 * r ^ (4 * r) := by
              have h4r : r ^ (4 * r) = r ^ (2 * r) * r ^ (2 * r) := by
                rw [← Nat.pow_add]; congr 1; omega
              rw [h4r]; ring
      have htr_card : Φtr.supp.card ≤ 16 * r ^ (4 * r) :=
        Nat.le_trans (Finset.card_filter_le _ _) hcomb_card
      have htr_closed : ∀ S ∈ Φtr.supp, graphClosure S = S := by
        intro S hS
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hS).1
        exact graphClosure_idem _
      have htr_rank : ∀ S ∈ Φtr.supp, graphRank S < r := fun S hS => (Finset.mem_filter.mp hS).2
      have hpot_bound : bmsApproxPotential Φtr ≤ 16 * r * r ^ (4 * r) := by
        calc
          bmsApproxPotential Φtr = ∑ S ∈ Φtr.supp, (graphRank S + 1) := rfl
          _ ≤ ∑ _S ∈ Φtr.supp, r := Finset.sum_le_sum fun S hS => htr_rank S hS
          _ = Φtr.supp.card * r := by simp [Finset.sum_const]
          _ ≤ (16 * r ^ (4 * r)) * r := Nat.mul_le_mul_right _ htr_card
          _ = 16 * r * r ^ (4 * r) := by ring
      obtain ⟨Φnew, bad_pluck, hval_new, hpluck_card, hpluck_mono, hpluck_comp⟩ :=
        bms_pluck_reduce_exists hm hrm (bmsApproxPotential Φtr) Φtr (le_refl _) htr_closed htr_rank
      let bad_trunc : Finset (Equiv.Perm (Fin (bmsVertices m))) :=
        Finset.univ.filter (fun π => Φtr.evalMono (bmsColoring m π) < Φcomb.evalMono (bmsColoring m π))
      have htrunc_card : bad_trunc.card * m ^ r ≤
          16 * r ^ (4 * r) * (2 ^ r * (bmsVertices m).factorial) :=
        le_trans (bms_truncate_bad_perms hm hrm Φcomb) (Nat.mul_le_mul_right _ hcomb_card)
      have hpluck_card' : bad_pluck.card * m ^ r ≤
          16 * r * r ^ (6 * r) * (2 ^ r * (bmsVertices m).factorial) := by
        calc
          bad_pluck.card * m ^ r
              ≤ bmsApproxPotential Φtr * (r ^ (2 * r) * (2 ^ r * (bmsVertices m).factorial)) := hpluck_card
          _ ≤ (16 * r * r ^ (4 * r)) * (r ^ (2 * r) * (2 ^ r * (bmsVertices m).factorial)) :=
              Nat.mul_le_mul_right _ hpot_bound
          _ = 16 * r * (r ^ (4 * r) * r ^ (2 * r)) * (2 ^ r * (bmsVertices m).factorial) := by ring
          _ = 16 * r * r ^ (6 * r) * (2 ^ r * (bmsVertices m).factorial) := by
              have h6r : r ^ (6 * r) = r ^ (4 * r) * r ^ (2 * r) := by
                rw [← Nat.pow_add]; congr 1; omega
              rw [h6r]
      let accApprox' := accApprox ++ [Φnew]
      let accMono' : Equiv.Perm (Fin (bmsVertices m)) → List ℚ := fun π =>
        accMono π ++ [(MRCGate.binary fn hmono wL wR).eval (graphToAssign (bmsGoodGraph m π)) (accMono π)]
      let accComp' : Equiv.Perm (Fin (bmsVertices m)) → List ℚ := fun τ =>
        accComp τ ++ [(MRCGate.binary fn hmono wL wR).eval (graphToAssign (bmsBadGraph m τ)) (accComp τ)]
      let accBadMono' := accBadMono ∪ bad_trunc
      let accBadComp' := accBadComp ∪ bad_pluck
      have hlenM' : ∀ π, (accMono' π).length = accApprox'.length := by
        intro π; simp [accMono', accApprox', hlenM π]
      have hlenC' : ∀ τ, (accComp' τ).length = accApprox'.length := by
        intro τ; simp [accComp', accApprox', hlenC τ]
      have hval' : ∀ Φ ∈ accApprox', ValidGraphApprox r (bmsVertices m) Φ := by
        intro Φ hΦ
        rw [List.mem_append, List.mem_singleton] at hΦ
        rcases hΦ with h | rfl
        · exact hval Φ h
        · exact hval_new
      have hM' : ∀ π ∉ accBadMono', ∀ i (hi : i < accApprox'.length),
          (accMono' π).getD i 0 ≤ (accApprox'[i]).evalMono (bmsColoring m π) := by
        intro π hπ i hi
        have hπ0 : π ∉ accBadMono := fun h => hπ (Finset.mem_union_left _ h)
        have hπt : π ∉ bad_trunc := fun h => hπ (Finset.mem_union_right _ h)
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < accApprox.length
        · have hiM : i < (accMono π).length := (hlenM π) ▸ hlt
          dsimp only [accMono', List.getD]
          rw [List.getElem?_append_left hiM, List.getElem_append_left hlt]
          exact hM π hπ0 i hlt
        · have heq : i = accApprox.length := by omega
          subst heq
          have hgetA : accApprox'[accApprox.length] = Φnew := by
            dsimp only [accApprox']; rw [List.getElem_append_right (Nat.le_refl _)]; simp
          have hgetM : (accMono' π).getD accApprox.length 0 =
              (MRCGate.binary fn hmono wL wR).eval (graphToAssign (bmsGoodGraph m π)) (accMono π) := by
            dsimp only [accMono', List.getD]
            rw [List.getElem?_append_right ((hlenM π).symm ▸ Nat.le_refl _), hlenM π, Nat.sub_self]
            simp
          rw [hgetA, hgetM]
          dsimp only [MRCGate.eval]
          have hL := bmsWireApprox_evalMono accApprox (accMono π) (bmsColoring m π)
            (hM π hπ0) (hlenM π) wL
          have hR := bmsWireApprox_evalMono accApprox (accMono π) (bmsColoring m π)
            (hM π hπ0) (hlenM π) wR
          have h1 : fn (MRCWire.eval (graphToAssign (bmsGoodGraph m π)) (accMono π) wL)
              (MRCWire.eval (graphToAssign (bmsGoodGraph m π)) (accMono π) wR) ≤
              fn (ΦL.evalMono (bmsColoring m π)) (ΦR.evalMono (bmsColoring m π)) :=
            hmono _ _ _ _ hL hR
          have h2 : fn (ΦL.evalMono (bmsColoring m π)) (ΦR.evalMono (bmsColoring m π)) ≤
              Φcomb.evalMono (bmsColoring m π) :=
            bms_combine_evalMono fn (fun a₁ a₂ b₁ b₂ h1' h2' => hmono a₁ b₁ a₂ b₂ h1' h2')
              ΦL ΦR (bmsColoring m π)
          have h3 : Φcomb.evalMono (bmsColoring m π) ≤ Φtr.evalMono (bmsColoring m π) := by
            by_contra hlt3
            exact hπt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hlt3⟩)
          exact le_trans h1 (le_trans h2 (le_trans h3 (hpluck_mono π)))
      have hC' : ∀ τ ∉ accBadComp', ∀ i (hi : i < accApprox'.length),
          (accApprox'[i]).evalComp (bmsColoring m τ) ≤ (accComp' τ).getD i 0 := by
        intro τ hτ i hi
        have hτ0 : τ ∉ accBadComp := fun h => hτ (Finset.mem_union_left _ h)
        have hτp : τ ∉ bad_pluck := fun h => hτ (Finset.mem_union_right _ h)
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < accApprox.length
        · have hiC : i < (accComp τ).length := (hlenC τ) ▸ hlt
          dsimp only [accComp', List.getD]
          rw [List.getElem?_append_left hiC, List.getElem_append_left hlt]
          exact hC τ hτ0 i hlt
        · have heq : i = accApprox.length := by omega
          subst heq
          have hgetA : accApprox'[accApprox.length] = Φnew := by
            dsimp only [accApprox']; rw [List.getElem_append_right (Nat.le_refl _)]; simp
          have hgetC : (accComp' τ).getD accApprox.length 0 =
              (MRCGate.binary fn hmono wL wR).eval (graphToAssign (bmsBadGraph m τ)) (accComp τ) := by
            dsimp only [accComp', List.getD]
            rw [List.getElem?_append_right ((hlenC τ).symm ▸ Nat.le_refl _), hlenC τ, Nat.sub_self]
            simp
          rw [hgetA, hgetC]
          dsimp only [MRCGate.eval]
          have hL := bmsWireApprox_evalComp accApprox (accComp τ) (bmsColoring m τ)
            (hC τ hτ0) (hlenC τ) wL
          have hR := bmsWireApprox_evalComp accApprox (accComp τ) (bmsColoring m τ)
            (hC τ hτ0) (hlenC τ) wR
          have h1 : Φnew.evalComp (bmsColoring m τ) ≤ Φtr.evalComp (bmsColoring m τ) := hpluck_comp τ hτp
          have h2 : Φtr.evalComp (bmsColoring m τ) ≤ Φcomb.evalComp (bmsColoring m τ) := by
            dsimp only [GraphApprox.evalComp, Φtr, truncateRank]
            rw [evalMax_le_iff]
            refine ⟨le_evalMax_base _ _ _, fun S hS => ?_⟩
            rw [Finset.mem_filter] at hS
            exact le_evalMax_of_mem _ _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS.1).1, hS.2⟩)
          have h3 : Φcomb.evalComp (bmsColoring m τ) ≤
              fn (ΦL.evalComp (bmsColoring m τ)) (ΦR.evalComp (bmsColoring m τ)) :=
            bms_combine_evalComp fn (fun a₁ a₂ b₁ b₂ h1' h2' => hmono a₁ b₁ a₂ b₂ h1' h2')
              ΦL ΦR (bmsColoring m τ)
          have h4 : fn (ΦL.evalComp (bmsColoring m τ)) (ΦR.evalComp (bmsColoring m τ)) ≤
              fn (MRCWire.eval (graphToAssign (bmsBadGraph m τ)) (accComp τ) wL)
                (MRCWire.eval (graphToAssign (bmsBadGraph m τ)) (accComp τ) wR) :=
            hmono _ _ _ _ hL hR
          exact le_trans h1 (le_trans h2 (le_trans h3 h4))
      obtain ⟨outApprox, badMono, badComp, hout_len, hout_val, hbm_card, hbc_card, hm_out, hc_out⟩ :=
        ih hrest_bin accApprox' accMono' accComp' accBadMono' accBadComp'
          hlenM' hlenC' hval' hM' hC'
      refine ⟨outApprox, badMono, badComp, ?_, hout_val, ?_, ?_, hm_out, hc_out⟩
      · rw [hout_len, List.length_append, List.length_singleton, List.length_cons]
        ring
      · have hbm_u : accBadMono'.card * m ^ r ≤
            accBadMono.card * m ^ r + 16 * r ^ (4 * r) * (2 ^ r * (bmsVertices m).factorial) := by
          calc
            accBadMono'.card * m ^ r
                ≤ (accBadMono.card + bad_trunc.card) * m ^ r :=
                  Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
            _ = accBadMono.card * m ^ r + bad_trunc.card * m ^ r := Nat.add_mul _ _ _
            _ ≤ accBadMono.card * m ^ r +
                  16 * r ^ (4 * r) * (2 ^ r * (bmsVertices m).factorial) :=
                Nat.add_le_add_left htrunc_card _
        calc
          badMono.card * m ^ r
              ≤ accBadMono'.card * m ^ r +
                  rest.length * (16 * r ^ (4 * r) * (2 ^ r * (bmsVertices m).factorial)) := hbm_card
          _ ≤ (accBadMono.card * m ^ r +
                  16 * r ^ (4 * r) * (2 ^ r * (bmsVertices m).factorial)) +
                  rest.length * (16 * r ^ (4 * r) * (2 ^ r * (bmsVertices m).factorial)) :=
                Nat.add_le_add_right hbm_u _
          _ = accBadMono.card * m ^ r +
                (rest.length + 1) * (16 * r ^ (4 * r) * (2 ^ r * (bmsVertices m).factorial)) := by
              rw [Nat.add_mul, Nat.one_mul]; ring
      · have hbc_u : accBadComp'.card * m ^ r ≤
            accBadComp.card * m ^ r +
              16 * r * r ^ (6 * r) * (2 ^ r * (bmsVertices m).factorial) := by
          calc
            accBadComp'.card * m ^ r
                ≤ (accBadComp.card + bad_pluck.card) * m ^ r :=
                  Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
            _ = accBadComp.card * m ^ r + bad_pluck.card * m ^ r := Nat.add_mul _ _ _
            _ ≤ accBadComp.card * m ^ r +
                  16 * r * r ^ (6 * r) * (2 ^ r * (bmsVertices m).factorial) :=
                Nat.add_le_add_left hpluck_card' _
        calc
          badComp.card * m ^ r
              ≤ accBadComp'.card * m ^ r +
                  rest.length * (16 * r * r ^ (6 * r) * (2 ^ r * (bmsVertices m).factorial)) := hbc_card
          _ ≤ (accBadComp.card * m ^ r +
                  16 * r * r ^ (6 * r) * (2 ^ r * (bmsVertices m).factorial)) +
                  rest.length * (16 * r * r ^ (6 * r) * (2 ^ r * (bmsVertices m).factorial)) :=
                Nat.add_le_add_right hbc_u _
          _ = accBadComp.card * m ^ r +
                (rest.length + 1) * (16 * r * r ^ (6 * r) * (2 ^ r * (bmsVertices m).factorial)) := by
              rw [Nat.add_mul, Nat.one_mul]; ring

private theorem bms_final_approx_contradiction {m r : Nat} (hm : 3 ≤ m)
    (_hrm : 4 * r + 4 ≤ m ^ 2)
    (Φ : GraphApprox (bmsVertices m)) (hval : ValidGraphApprox r (bmsVertices m) Φ)
    (badMono badComp : Finset (Equiv.Perm (Fin (bmsVertices m))))
    (hsepMono : ∀ π ∉ badMono, (1 : ℚ) ≤ Φ.evalMono (bmsColoring m π))
    (hsepComp : ∀ τ ∉ badComp, Φ.evalComp (bmsColoring m τ) ≤ 0)
    (hbm_lt : badMono.card < (bmsVertices m).factorial) :
    (bmsVertices m).factorial * m ≤ badComp.card * m + 2 * r ^ 2 * (bmsVertices m).factorial := by
  classical
  have hex_pi : ∃ π₀ : Equiv.Perm (Fin (bmsVertices m)), π₀ ∉ badMono := by
    by_contra hall
    have huniv : badMono = Finset.univ := by
      ext π; simp only [Finset.mem_univ, iff_true]
      by_contra hnf; exact hall ⟨π, hnf⟩
    rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hbm_lt
    exact Nat.lt_irrefl _ hbm_lt
  obtain ⟨π₀, hπ₀⟩ := hex_pi
  have h1 : (1 : ℚ) ≤ Φ.evalMono (bmsColoring m π₀) := hsepMono π₀ hπ₀
  have hcomp_bad_of_one : ∀ τ : Equiv.Perm (Fin (bmsVertices m)),
      (1 : ℚ) ≤ Φ.evalComp (bmsColoring m τ) → τ ∈ badComp := by
    intro τ hτ
    by_contra hnf
    have hle := hsepComp τ hnf
    linarith
  dsimp only [GraphApprox.evalMono] at h1
  rcases evalMax_attained Φ.base Φ.weight
      (Φ.supp.filter (fun S => S ⊆ colorMonoEdges (bmsColoring m π₀))) with hbase | ⟨S, hSf, hSeq⟩
  · have hbase1 : (1 : ℚ) ≤ Φ.base := hbase ▸ h1
    have huniv : badComp = Finset.univ := by
      ext τ; simp only [Finset.mem_univ, iff_true]
      exact hcomp_bad_of_one τ (le_trans hbase1 (le_evalMax_base Φ.base Φ.weight _))
    have hcard_eq : badComp.card = (bmsVertices m).factorial := by
      rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [hcard_eq]
    exact Nat.le_add_right _ _
  · rw [Finset.mem_filter] at hSf
    have hSw1 : (1 : ℚ) ≤ Φ.weight S := hSeq ▸ h1
    have hS_card : S.card ≤ r ^ 2 := by
      calc
        S.card = (graphClosure S).card := by rw [hval.closed S hSf.1]
        _ ≤ (graphRank S) ^ 2 := card_graphClosure_le_sq S
        _ ≤ r ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt (hval.rank_lt S hSf.1)) 2
    let cover : Finset (Equiv.Perm (Fin (bmsVertices m))) :=
      S.biUnion (fun e => Finset.univ.filter (fun τ =>
        ({e} : Finset (EdgeIdx (bmsVertices m))) ⊆ colorMonoEdges (bmsColoring m τ)))
    have hcov_sub : (Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))) ⊆ badComp ∪ cover := by
      intro τ _
      by_cases hsub : S ⊆ compColorEdges (bmsColoring m τ)
      · exact Finset.mem_union_left _ (hcomp_bad_of_one τ (le_trans hSw1
          (le_evalMax_of_mem Φ.base Φ.weight (Finset.mem_filter.mpr ⟨hSf.1, hsub⟩))))
      · have hex : ∃ e ∈ S, e ∉ compColorEdges (bmsColoring m τ) := by
          by_contra hall; apply hsub; intro e heS; by_contra henc; exact hall ⟨e, heS, henc⟩
        obtain ⟨e, heS, henc⟩ := hex
        have heMono : e ∈ colorMonoEdges (bmsColoring m τ) := by
          simp only [compColorEdges, Finset.mem_filter, Finset.mem_univ, true_and] at henc
          simp only [colorMonoEdges, Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra hne; exact henc hne
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, heS,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_subset_iff.mpr heMono⟩⟩)
    have hcov_card_m : cover.card * m ≤ 2 * r ^ 2 * (bmsVertices m).factorial := by
      have hr1_rm : 4 * 1 + 4 ≤ m ^ 2 := by
        have h9 : 9 ≤ m ^ 2 := by rw [Nat.pow_two]; nlinarith
        omega
      calc
        cover.card * m
            ≤ (∑ e ∈ S, (Finset.univ.filter (fun τ : Equiv.Perm (Fin (bmsVertices m)) =>
                ({e} : Finset (EdgeIdx (bmsVertices m))) ⊆ colorMonoEdges (bmsColoring m τ))).card) * m :=
              Nat.mul_le_mul_right m Finset.card_biUnion_le
        _ = ∑ e ∈ S, (Finset.univ.filter (fun τ : Equiv.Perm (Fin (bmsVertices m)) =>
              ({e} : Finset (EdgeIdx (bmsVertices m))) ⊆ colorMonoEdges (bmsColoring m τ))).card * m :=
              Finset.sum_mul _ _ _
        _ ≤ ∑ _e ∈ S, 2 * (bmsVertices m).factorial := by
              refine Finset.sum_le_sum fun e _ => ?_
              have hle := card_bmsPerms_containing_le hm hr1_rm ({e})
                (by
                  have hge : graphRank ({e} : Finset (EdgeIdx (bmsVertices m))) ≤ 1 := by
                    have := graphRank_insert_le e (∅ : Finset (EdgeIdx (bmsVertices m)))
                    rw [graphRank_empty] at this
                    exact this
                  exact hge)
              have hrank1 : graphRank ({e} : Finset (EdgeIdx (bmsVertices m))) = 1 := by
                have hnot : e ∉ graphClosure (∅ : Finset (EdgeIdx (bmsVertices m))) := by
                  simp only [graphClosure, Finset.mem_filter, Finset.mem_univ, true_and]
                  intro hrc
                  have : ∀ u v : Fin (bmsVertices m),
                      edgeReach (∅ : Finset (EdgeIdx (bmsVertices m))) u v → u = v := by
                    intro u v h0
                    induction h0 with
                    | refl => rfl
                    | tail _ hs _ => obtain ⟨_, hm', _⟩ := hs; cases hm'
                  exact Nat.ne_of_lt e.2 (congrArg Fin.val (this e.1.1 e.1.2 hrc))
                have hgr := graphRank_insert_of_not_mem_closure hnot
                rw [graphRank_empty] at hgr
                exact hgr
              rw [hrank1, pow_one, pow_one] at hle
              exact hle
        _ = S.card * (2 * (bmsVertices m).factorial) := by simp [Finset.sum_const]
        _ ≤ r ^ 2 * (2 * (bmsVertices m).factorial) := Nat.mul_le_mul_right _ hS_card
        _ = 2 * r ^ 2 * (bmsVertices m).factorial := by ring
    calc
      (bmsVertices m).factorial * m
          = (Finset.univ : Finset (Equiv.Perm (Fin (bmsVertices m)))).card * m := by
            rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      _ ≤ (badComp ∪ cover).card * m := Nat.mul_le_mul_right m (Finset.card_le_card hcov_sub)
      _ ≤ (badComp.card + cover.card) * m := Nat.mul_le_mul_right m (Finset.card_union_le _ _)
      _ = badComp.card * m + cover.card * m := Nat.add_mul _ _ _
      _ ≤ badComp.card * m + 2 * r ^ 2 * (bmsVertices m).factorial :=
            Nat.add_le_add_left hcov_card_m _

private theorem thirty_two_mul_le_pow32 (r : Nat) (hr : 2 ≤ r) : 32 * r ≤ 32 ^ r := by
  induction r with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => omega
      | succ k' =>
          by_cases hk : k' = 0
          · subst hk; decide
          · have hprev := ih (by omega)
            rw [Nat.pow_succ']
            omega

/-- **Broken Mosquito Screen (`BMS_m`) Exponential Monotone Real-Circuit Lower Bound**
(`propext`, `Classical.choice`, `Quot.sound`):
for any `r ≥ 2` and `m ≥ 128 * r ^ 6 + 2`, every well-formed monotone real circuit separating
`BMS₀(m)` (`≥ 1`) from `BMS₁(m)` (`≤ 0`) on `N = bmsVertices m = m ^ 2 - 2` vertices has size
at least `2 ^ r` (`2 ^ Ω(m ^ (1/6)) = 2 ^ Ω(N ^ (1/12))`). -/
theorem monotone_real_circuit_bms_exp_lb {m r : Nat}
    (hr : 2 ≤ r) (hm_bound : 128 * r ^ 6 + 2 ≤ m)
    {C : MonotoneRealCircuit (bmsVertices m * bmsVertices m)}
    (hsep : SeparatesBMS m C) :
    2 ^ r ≤ C.size := by
  classical
  have hr6_ge64 : 64 ≤ r ^ 6 := by
    have h2 : 2 ^ 6 ≤ r ^ 6 := Nat.pow_le_pow_left hr 6
    omega
  have hm3 : 3 ≤ m := by omega
  have hrm : 4 * r + 4 ≤ m ^ 2 := by
    have hr_le_r6 : r ≤ r ^ 6 := Nat.le_self_pow (by omega) r
    have hm_ge_4r : 4 * r + 4 ≤ m := by omega
    have hm_le_sq : m ≤ m ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self m
    omega
  have hm_pos : 0 < m ^ r := Nat.pow_pos (by omega)
  have hm_ge_128r6 : 128 * r ^ 6 ≤ m := by omega
  obtain ⟨hwf, hsep0, hsep1⟩ := hsep
  let Cb := normalizeToBinaryMRC C
  obtain ⟨hcb_size, hcb_bin, _, hcb_eval⟩ := normalizeToBinaryMRC_spec C
  obtain ⟨outApprox, badMono, badComp, hout_len, hout_val, hbm_card, hbc_card, hm_out, hc_out⟩ :=
    bms_evalMRCGates_build_approx hm3 hr hrm Cb.gates (fun g hg => hcb_bin g hg)
      [] (fun _ => []) (fun _ => []) ∅ ∅
      (fun _ => rfl) (fun _ => rfl) (fun _ h => absurd h (List.not_mem_nil))
      (fun _ _ _ h => absurd h (Nat.not_lt_zero _))
      (fun _ _ _ h => absurd h (Nat.not_lt_zero _))
  simp only [List.length_nil, Nat.zero_add, Finset.card_empty, Nat.zero_mul] at hout_len hbm_card hbc_card
  let Φout := bmsWireApprox outApprox Cb.output
  have hval_out : ValidGraphApprox r (bmsVertices m) Φout := bmsWireApprox_valid hr outApprox hout_val Cb.output
  have hm_exact : ∀ π ∉ badMono, (1 : ℚ) ≤ Φout.evalMono (bmsColoring m π) := by
    intro π hπ
    have h1 : (1 : ℚ) ≤ C.eval (graphToAssign (bmsGoodGraph m π)) := hsep0 π
    rw [← hcb_eval] at h1
    dsimp only [MonotoneRealCircuit.eval] at h1
    have hw := bmsWireApprox_evalMono outApprox
      (evalMRCGates (graphToAssign (bmsGoodGraph m π)) Cb.gates []) (bmsColoring m π)
      (hm_out π hπ) (by rw [evalMRCGates_length, List.length_nil, Nat.zero_add, hout_len]) Cb.output
    exact le_trans h1 hw
  have hc_exact : ∀ τ ∉ badComp, Φout.evalComp (bmsColoring m τ) ≤ 0 := by
    intro τ hτ
    have h0 : C.eval (graphToAssign (bmsBadGraph m τ)) ≤ 0 := hsep1 τ
    rw [← hcb_eval] at h0
    dsimp only [MonotoneRealCircuit.eval] at h0
    have hw := bmsWireApprox_evalComp outApprox
      (evalMRCGates (graphToAssign (bmsBadGraph m τ)) Cb.gates []) (bmsColoring m τ)
      (hc_out τ hτ) (by rw [evalMRCGates_length, List.length_nil, Nat.zero_add, hout_len]) Cb.output
    exact le_trans hw h0
  by_contra hlt
  have hcb_len : Cb.gates.length = C.size := hcb_size
  have hlt_b : Cb.gates.length < 2 ^ r := by omega
  have h32r : 32 * r ≤ 32 ^ r := thirty_two_mul_le_pow32 r hr
  have hm_r : (128 * r ^ 6) ^ r ≤ m ^ r := Nat.pow_le_pow_left hm_ge_128r6 r
  have hmul_comp : 2 * (Cb.gates.length * (16 * r * r ^ (6 * r))) * 2 ^ r < m ^ r := by
    calc
      2 * (Cb.gates.length * (16 * r * r ^ (6 * r))) * 2 ^ r
          = Cb.gates.length * ((32 * r) * 2 ^ r * r ^ (6 * r)) := by ring
      _ ≤ Cb.gates.length * (32 ^ r * 2 ^ r * r ^ (6 * r)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h32r))
      _ < 2 ^ r * (32 ^ r * 2 ^ r * r ^ (6 * r)) :=
          Nat.mul_lt_mul_of_pos_right hlt_b (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega))
            (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega)))
      _ = (128 * r ^ 6) ^ r := by
          rw [← mul_assoc, ← mul_assoc, ← Nat.mul_pow, ← Nat.mul_pow, pow_mul, ← Nat.mul_pow]
      _ ≤ m ^ r := hm_r
  have h2bc_lt : 2 * badComp.card < (bmsVertices m).factorial := by
    have hbound_bc : (2 * badComp.card) * m ^ r < (bmsVertices m).factorial * m ^ r := by
      calc
        (2 * badComp.card) * m ^ r = 2 * (badComp.card * m ^ r) := by ring
        _ ≤ 2 * (Cb.gates.length * (16 * r * r ^ (6 * r) * (2 ^ r * (bmsVertices m).factorial))) :=
              Nat.mul_le_mul_left 2 hbc_card
        _ = (2 * (Cb.gates.length * (16 * r * r ^ (6 * r))) * 2 ^ r) * (bmsVertices m).factorial := by
              ring
        _ < m ^ r * (bmsVertices m).factorial := Nat.mul_lt_mul_of_pos_right hmul_comp (Nat.factorial_pos _)
        _ = (bmsVertices m).factorial * m ^ r := by ring
    exact Nat.lt_of_mul_lt_mul_right hbound_bc
  have hbm_lt : badMono.card < (bmsVertices m).factorial := by
    have h46 : r ^ (4 * r) ≤ r ^ (6 * r) := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul_mono : Cb.gates.length * (16 * r ^ (4 * r)) * 2 ^ r < m ^ r := by
      have h16_le : 16 * r ^ (4 * r) ≤ 16 * r * r ^ (6 * r) := by
        have h1 : 1 ≤ r := by omega
        calc
          16 * r ^ (4 * r) = 16 * 1 * r ^ (4 * r) := by ring
          _ ≤ 16 * r * r ^ (4 * r) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 h1)
          _ ≤ 16 * r * r ^ (6 * r) := Nat.mul_le_mul_left _ h46
      calc
        Cb.gates.length * (16 * r ^ (4 * r)) * 2 ^ r
            ≤ Cb.gates.length * (16 * r * r ^ (6 * r)) * 2 ^ r :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h16_le)
        _ ≤ 2 * (Cb.gates.length * (16 * r * r ^ (6 * r))) * 2 ^ r := by nlinarith
        _ < m ^ r := hmul_comp
    have hbound_bm : badMono.card * m ^ r < (bmsVertices m).factorial * m ^ r := by
      calc
        badMono.card * m ^ r
            ≤ Cb.gates.length * (16 * r ^ (4 * r) * (2 ^ r * (bmsVertices m).factorial)) := hbm_card
        _ = (Cb.gates.length * (16 * r ^ (4 * r)) * 2 ^ r) * (bmsVertices m).factorial := by ring
        _ < m ^ r * (bmsVertices m).factorial := Nat.mul_lt_mul_of_pos_right hmul_mono (Nat.factorial_pos _)
        _ = (bmsVertices m).factorial * m ^ r := by ring
    exact Nat.lt_of_mul_lt_mul_right hbound_bm
  have hcontr := bms_final_approx_contradiction hm3 hrm Φout hval_out badMono badComp hm_exact hc_exact hbm_lt
  have h4r2_le_m : 4 * r ^ 2 ≤ m := by
    have hr2_le : r ^ 2 ≤ r ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h2_cov : 2 * (2 * r ^ 2 * (bmsVertices m).factorial) ≤ (bmsVertices m).factorial * m := by
    calc
      2 * (2 * r ^ 2 * (bmsVertices m).factorial) = (bmsVertices m).factorial * (4 * r ^ 2) := by ring
      _ ≤ (bmsVertices m).factorial * m := Nat.mul_le_mul_left _ h4r2_le_m
  have h2_bc : 2 * (badComp.card * m) < (bmsVertices m).factorial * m := by
    calc
      2 * (badComp.card * m) = (2 * badComp.card) * m := by ring
      _ < (bmsVertices m).factorial * m := Nat.mul_lt_mul_of_pos_right h2bc_lt (by omega)
  omega

/-- **Unconditional `2 ^ Ω(m ^ (1/6))` Cutting Planes Lower Bound for Broken Mosquito Screen
(`BMS_m`) (`propext`, `Classical.choice`, `Quot.sound`):**
for every `r ≥ 2` and `m ≥ 128 * r ^ 6 + 2`, every Cutting Planes refutation
`π : CPProof (bmsSplitCNF m).toCNF` satisfies `2 ^ r ≤ π.size + 1` (and `2 ^ r - 1 ≤ π.size`). -/
theorem cp_bms_exp_lb {m r : Nat}
    (hr : 2 ≤ r) (hm_bound : 128 * r ^ 6 + 2 ≤ m)
    (π : CPProof (bmsSplitCNF m).toCNF) :
    2 ^ r ≤ π.size + 1 ∧ 2 ^ r - 1 ≤ π.size := by
  let S := bmsSplitCNF m
  obtain ⟨I, hIwf, _, hIsz, hIsep⟩ :=
    cp_to_monotone_real_interpolant S (Or.inl (bmsSplitCNF_zPosOnlyInA m)) π
  have hmaxA : maxZLiterals S.clausesA ≤ 1 := (bmsSplitCNF_maxZLiterals_le_one m).1
  have hmaxB : maxZLiterals S.clausesB ≤ 1 := (bmsSplitCNF_maxZLiterals_le_one m).2
  have hmax1 : max 1 (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB)) = 1 := by omega
  rw [hmax1, Nat.one_mul] at hIsz
  have hsep_bms : SeparatesBMS m I := by
    refine ⟨hIwf, ?_, ?_⟩
    · intro τ
      exact hIsep.1 (graphToAssign (bmsGoodGraph m τ))
        ⟨encodeBMSPerm m τ, bmsSplitCNF_evalA_of_perm m τ⟩
    · intro τ
      exact hIsep.2 (graphToAssign (bmsBadGraph m τ))
        ⟨encodeBMSPerm m τ, bmsSplitCNF_evalB_of_perm m τ⟩
  have hlow : 2 ^ r ≤ I.size := monotone_real_circuit_bms_exp_lb hr hm_bound hsep_bms
  exact ⟨Nat.le_trans hlow hIsz, by omega⟩

/-! ## Section 5: Tightened Clique–Coloring Lower Bounds (`2 ^ Ω((n / log^2 n) ^ (1/6))`) -/

private theorem log2_add_four_le_pow (t : Nat) (ht : 2 ≤ t) :
    Nat.log2 t + 4 ≤ 2 ^ (Nat.log2 t + 2) := by
  have hlog_pos : 1 ≤ Nat.log2 t := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_pos (by omega) ht
  have hgen : ∀ b : Nat, 1 ≤ b → b + 4 ≤ 2 ^ (b + 2) := by
    intro b hb
    induction b with
    | zero => omega
    | succ b' ih =>
        cases b' with
        | zero => decide
        | succ b'' =>
            have h1 := ih (by omega)
            have hstep : 2 ^ (b'' + 1 + 1 + 2) = 2 * 2 ^ (b'' + 1 + 2) := by
              rw [show b'' + 1 + 1 + 2 = (b'' + 1 + 2) + 1 by omega, Nat.pow_succ']
            rw [hstep]
            have hpos : 1 ≤ 2 ^ (b'' + 1 + 2) := Nat.one_le_pow _ _ (by omega)
            omega
  exact hgen (Nat.log2 t) hlog_pos

private theorem lt_two_pow_log2_succ (t : Nat) (_ht : 1 ≤ t) :
    t < 2 ^ (Nat.log2 t + 1) := by
  rw [Nat.log2_eq_log_two]
  exact Nat.lt_pow_succ_log_self (by omega) t

private theorem factorial_le_pow_self' (t : Nat) : t.factorial ≤ t ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Nat.factorial_succ, Nat.pow_succ']
      exact Nat.mul_le_mul_left (t + 1) (Nat.le_trans ih (Nat.pow_le_pow_left (Nat.le_succ t) t))

private theorem succ_le_two_pow' {t : Nat} (ht : 1 ≤ t) : t + 1 ≤ 2 ^ t := by
  induction t with
  | zero => omega
  | succ t ih =>
      cases t with
      | zero => decide
      | succ k =>
          have h1 := ih (by omega)
          rw [Nat.pow_succ']
          omega

/-- **Tightened Clique–Coloring Monotone Real-Circuit Lower Bound**
(`propext`, `Classical.choice`, `Quot.sound`):
for any `t ≥ 2` and `n ≥ 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2`, setting `k = t ^ 2 + 1`, every
monotone real circuit strictly separating `k`-cliques from `(k - 1)`-colorings has size at
least `2 ^ t`, tightening the vertex threshold from `2048 * t ^ 8` (`2 ^ Ω(n ^ (1/8))`) to
`1024 * t ^ 6 * (log2 t + 4) ^ 2` (`2 ^ Ω((n / log^2 n) ^ (1/6))`). -/
theorem monotone_real_circuit_clique_coloring_tight_exp_lb {t n : Nat}
    (ht : 2 ≤ t) (hn : 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n)
    {C : MonotoneRealCircuit (n * n)}
    (hsep : StrictlySeparatesMRCCliqueColoring n (t ^ 2 + 1) C) :
    2 ^ t ≤ C.size := by
  let L := Nat.log2 t + 4
  let k := t ^ 2 + 1
  let ℓ := t
  let p := 6 * t * L
  have ht2_ge4 : 4 ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul ht ht
  have hlog_pos : 1 ≤ Nat.log2 t := by
    rw [Nat.log2_eq_log_two]; exact Nat.log_pos (by omega) ht
  have hL_ge5 : 5 ≤ L := by omega
  have hp : 2 ≤ p := by dsimp only [p]; nlinarith
  have hℓk : ℓ + 1 ≤ k := by
    have : t ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right t (by omega)
    omega
  have hkt2 : k ≤ 2 * t ^ 2 := by omega
  have hkt2_le_n : 2 * t ^ 2 ≤ 1024 * t ^ 6 * L ^ 2 := by
    have ht26 : t ^ 2 ≤ t ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have hL1 : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L (by omega)
    have h1 : 2 * t ^ 2 ≤ 1024 * t ^ 6 := by nlinarith
    calc
      2 * t ^ 2 ≤ 1024 * t ^ 6 := h1
      _ = 1024 * t ^ 6 * 1 := by ring
      _ ≤ 1024 * t ^ 6 * L ^ 2 := Nat.mul_le_mul_left _ hL1
  have hkn : k ≤ n := le_trans hkt2 (le_trans hkt2_le_n hn)
  have h2l : 2 * ℓ.choose 2 ≤ k - 1 := by
    rw [Nat.choose_two_right]
    have hdiv : 2 * (t * (t - 1) / 2) ≤ t * (t - 1) := Nat.mul_div_le _ 2
    have hmul : t * (t - 1) ≤ t * t := Nat.mul_le_mul_left t (Nat.sub_le t 1)
    rw [← Nat.pow_two] at hmul
    exact le_trans hdiv (by omega)
  let m' := sunflowerThreshold ℓ (p + 1)
  have hm'_pos : 0 < m' := Nat.mul_pos (Nat.factorial_pos ℓ) (Nat.pow_pos (by omega))
  have hm'_le : m' ≤ (6 * t ^ 2 * L) ^ t := by
    calc
      m' = t.factorial * p ^ t := by simp [m', ℓ, sunflowerThreshold]
      _ ≤ t ^ t * (6 * t * L) ^ t := Nat.mul_le_mul_right _ (factorial_le_pow_self' t)
      _ = (t * (6 * t * L)) ^ t := (Nat.mul_pow _ _ _).symm
      _ = (6 * t ^ 2 * L) ^ t := by
          have : t * (6 * t * L) = 6 * t ^ 2 * L := by rw [Nat.pow_two]; ring
          rw [this]
  have hm'1_le : m' + 1 ≤ (12 * t ^ 2 * L) ^ t := by
    have h2pow : 2 ≤ 2 ^ t := by
      calc (2 : Nat) = 2 ^ 1 := (Nat.pow_one 2).symm
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
    calc
      m' + 1 ≤ 2 * m' := by omega
      _ ≤ 2 ^ t * (6 * t ^ 2 * L) ^ t := Nat.mul_le_mul h2pow hm'_le
      _ = (2 * (6 * t ^ 2 * L)) ^ t := (Nat.mul_pow _ _ _).symm
      _ = (12 * t ^ 2 * L) ^ t := by congr 1; ring
  have hm'1_sq : (m' + 1) ^ 2 ≤ (144 * t ^ 4 * L ^ 2) ^ t := by
    calc
      (m' + 1) ^ 2 ≤ ((12 * t ^ 2 * L) ^ t) ^ 2 := Nat.pow_le_pow_left hm'1_le 2
      _ = ((12 * t ^ 2 * L) ^ 2) ^ t := by rw [← Nat.pow_mul, Nat.mul_comm t 2, Nat.pow_mul]
      _ = (144 * t ^ 4 * L ^ 2) ^ t := by
          congr 1
          have h4 : (t ^ 2) ^ 2 = t ^ 4 := by rw [← Nat.pow_mul]
          calc
            (12 * t ^ 2 * L) ^ 2 = 12 ^ 2 * (t ^ 2) ^ 2 * L ^ 2 := by ring
            _ = 144 * t ^ 4 * L ^ 2 := by rw [h4]; ring
  rcases monotone_real_circuit_master_bound hp ht hℓk hkn h2l hsep with hA | hB
  · have hmul_base : 2 * (144 * t ^ 4 * L ^ 2) * (2 * t ^ 2) ≤ 1024 * t ^ 6 * L ^ 2 := by
      have hpow6 : t ^ 4 * t ^ 2 = t ^ 6 := (Nat.pow_add t 4 2).symm
      calc
        2 * (144 * t ^ 4 * L ^ 2) * (2 * t ^ 2) = 576 * (t ^ 4 * t ^ 2) * L ^ 2 := by ring
        _ = 576 * t ^ 6 * L ^ 2 := by rw [hpow6]
        _ ≤ 1024 * t ^ 6 * L ^ 2 := by
            apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul_right _ (by omega)
    have hstep : 2 ^ t * ((m' + 1) ^ 2 * k ^ (t + 1)) ≤ n ^ (t + 1) := by
      calc
        2 ^ t * ((m' + 1) ^ 2 * k ^ (t + 1))
            ≤ 2 ^ t * ((144 * t ^ 4 * L ^ 2) ^ t * (2 * t ^ 2) ^ (t + 1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hm'1_sq (Nat.pow_le_pow_left hkt2 _))
        _ = (2 * t ^ 2) * (2 ^ t * (144 * t ^ 4 * L ^ 2) ^ t * (2 * t ^ 2) ^ t) := by
              rw [show (2 * t ^ 2) ^ (t + 1) = (2 * t ^ 2) * (2 * t ^ 2) ^ t from Nat.pow_succ']
              ac_rfl
        _ = (2 * t ^ 2) * (2 * (144 * t ^ 4 * L ^ 2) * (2 * t ^ 2)) ^ t := by
              rw [← Nat.mul_pow, ← Nat.mul_pow]
        _ ≤ (1024 * t ^ 6 * L ^ 2) * (1024 * t ^ 6 * L ^ 2) ^ t :=
              Nat.mul_le_mul hkt2_le_n (Nat.pow_le_pow_left hmul_base t)
        _ = (1024 * t ^ 6 * L ^ 2) ^ (t + 1) := Nat.pow_succ'.symm
        _ ≤ n ^ (t + 1) := Nat.pow_le_pow_left hn (t + 1)
    have hpos_rhs : 0 < (m' + 1) ^ 2 * k ^ (t + 1) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    have hA' : n ^ (t + 1) ≤ C.size * ((m' + 1) ^ 2 * k ^ (t + 1)) := by
      simpa only [Nat.mul_assoc] using hA
    exact Nat.le_of_mul_le_mul_right (le_trans hstep hA') hpos_rhs
  · have ht_pow : t ≤ 2 ^ (Nat.log2 t + 1) := le_of_lt (lt_two_pow_log2_succ t (by omega))
    have hL_pow : L ≤ 2 ^ (Nat.log2 t + 2) := log2_add_four_le_pow t ht
    have h12_pow : 12 * t ^ 2 * L ≤ 2 ^ (3 * Nat.log2 t + 8) := by
      have ht2_pow : t ^ 2 ≤ 2 ^ (2 * Nat.log2 t + 2) := by
        calc
          t ^ 2 ≤ (2 ^ (Nat.log2 t + 1)) ^ 2 := Nat.pow_le_pow_left ht_pow 2
          _ = 2 ^ ((Nat.log2 t + 1) * 2) := (Nat.pow_mul _ _ _).symm
          _ = 2 ^ (2 * Nat.log2 t + 2) := by congr 1; omega
      calc
        12 * t ^ 2 * L ≤ 2 ^ 4 * 2 ^ (2 * Nat.log2 t + 2) * 2 ^ (Nat.log2 t + 2) := by
            apply Nat.mul_le_mul _ hL_pow
            apply Nat.mul_le_mul (by decide) ht2_pow
        _ = 2 ^ (4 + (2 * Nat.log2 t + 2) + (Nat.log2 t + 2)) := by
            rw [← Nat.pow_add, ← Nat.pow_add]
        _ = 2 ^ (3 * Nat.log2 t + 8) := by congr 1; omega
    have hm'1_pow : m' + 1 ≤ 2 ^ (t * (3 * Nat.log2 t + 8)) := by
      calc
        m' + 1 ≤ (12 * t ^ 2 * L) ^ t := hm'1_le
        _ ≤ (2 ^ (3 * Nat.log2 t + 8)) ^ t := Nat.pow_le_pow_left h12_pow t
        _ = 2 ^ ((3 * Nat.log2 t + 8) * t) := (Nat.pow_mul _ _ _).symm
        _ = 2 ^ (t * (3 * Nat.log2 t + 8)) := by rw [Nat.mul_comm]
    have hm'1_sq_pow : (m' + 1) ^ 2 ≤ 2 ^ (6 * t * Nat.log2 t + 16 * t) := by
      calc
        (m' + 1) ^ 2 ≤ (2 ^ (t * (3 * Nat.log2 t + 8))) ^ 2 := Nat.pow_le_pow_left hm'1_pow 2
        _ = 2 ^ (t * (3 * Nat.log2 t + 8) * 2) := (Nat.pow_mul _ _ _).symm
        _ = 2 ^ (6 * t * Nat.log2 t + 16 * t) := by congr 1; ring
    have ht1_le : t + 1 ≤ 2 ^ t := succ_le_two_pow' (by omega)
    have hexp_le : t + (t + (6 * t * Nat.log2 t + 16 * t)) ≤ p - 1 := by
      have hp_eq : p = 6 * t * Nat.log2 t + 24 * t := by
        dsimp only [p, L]; ring
      omega
    have hmul : 2 ^ t * ((t + 1) * (m' + 1) ^ 2) ≤ C.size * ((t + 1) * (m' + 1) ^ 2) := by
      calc
        2 ^ t * ((t + 1) * (m' + 1) ^ 2)
            ≤ 2 ^ t * (2 ^ t * 2 ^ (6 * t * Nat.log2 t + 16 * t)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul ht1_le hm'1_sq_pow)
        _ = 2 ^ (t + (t + (6 * t * Nat.log2 t + 16 * t))) := by rw [← Nat.pow_add, ← Nat.pow_add]
        _ ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by omega) hexp_le
        _ ≤ C.size * ((t + 1) * (m' + 1) ^ 2) := hB
    exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos (Nat.succ_pos t) (Nat.pow_pos (by omega)))

/-- **Tightened Cutting Planes Lower Bound for `Clique–Coloring` (`2 ^ Ω((n / log^2 n) ^ (1/6))`)**
(`propext`, `Classical.choice`, `Quot.sound`):
for any `t ≥ 2` and `n ≥ 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2`, every Cutting Planes refutation
`π : CPProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF` satisfies `2 ^ t ≤ π.size + 1`. -/
theorem cp_clique_coloring_tight_exp_lb {t n : Nat}
    (ht : 2 ≤ t) (hn : 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n)
    (π : CPProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF) :
    2 ^ t ≤ π.size + 1 ∧ 2 ^ t - 1 ≤ π.size := by
  let S := cliqueColoringSplitCNF n (t ^ 2 + 1)
  have hinterp :=
    cp_extracts_monotone_real_interpolant S (cliqueColoringSplitCNF_zPosOnlyInA n (t ^ 2 + 1)) π
  obtain ⟨_, hsz, hA, hB⟩ := hinterp
  have hmax1 : max 1 (maxZLiterals S.clausesA) = 1 :=
    Nat.max_eq_left (cliqueColoringSplitCNF_maxZLiterals_le_one n (t ^ 2 + 1))
  rw [hmax1, Nat.one_mul] at hsz
  let I := extractCPRealInterpolant S π
  have hsep : SeparatesMRCCliqueColoring n (t ^ 2 + 1) I :=
    ⟨fun K hK => hA (cliqueAssign K) (cliqueColoringSplitCNF_evalA_of_clique hK),
     fun col => hB (coloringAssign col) (cliqueColoringSplitCNF_evalB_of_coloring col)⟩
  have hlow : 2 ^ t ≤ I.size :=
    monotone_real_circuit_clique_coloring_tight_exp_lb ht hn
      (strictlySeparatesMRCCliqueColoring_of_separates hsep)
  change I.size ≤ π.size + 1 at hsz
  exact ⟨Nat.le_trans hlow hsz, by omega⟩

end PNP.BrokenMosquitoScreenRealLB
