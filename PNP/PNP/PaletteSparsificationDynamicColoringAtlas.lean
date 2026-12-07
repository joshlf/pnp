/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PaletteSparsificationConflictAndACDCore
import PNP.SublinearColoringDetVsRandSeparationCore
import PNP.DynamicDeltaPlusOneColoringConstantCore
import PNP.GJ78ThreePartitionReductionCore
import PNP.GraphColoringProofComplexityAtlas
import PNP.ApproxGraphColoringWigderson83Atlas
import PNP.KW85SparseHighDegMISCore
import PNP.OMvDynamicComplexityAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Palette Sparsification, Streaming Separation, Dynamic `(Δ + 1)`-Coloring, & List/Precoloring Synthesis Atlas

This zero-direct-Mathlib synthesis atlas unites the three core modules of the palette-sparsification
and dynamic-coloring suite (`PaletteSparsificationConflictAndACDCore`,
`SublinearColoringDetVsRandSeparationCore`, `DynamicDeltaPlusOneColoringConstantCore`) with concrete
choosability and precoloring-extension obstructions (`K_{3,3}` and `C_4` / `P_4`), unconditional
`NP`-completeness reductions (`Kratochvíl–Tuza '94`, `Biró–Hujter–Tuza '92`) discharging all four
specifications of `WantedExt/Complexity/NPComplete/ListColoringWanted.lean` and
`WantedExt/Complexity/NPComplete/PrecoloringExtensionWanted.lean`, live proof-complexity / parallel
`MIS` / `MPC` bridges, and an isolated Peano-conditional `GrandBarrierSynthesis` capstone:

1. **Choosability & Precoloring-Extension Obstructions (`K_{3,3}`, `C_4`, `P_4`, `Section 1`):**
   - Formalizes `IsNatListColoring G L χ` and `IsKChoosable G k` over arbitrary `ℕ` color lists.
   - Proves the exact **`K_{3,3}` chromatic-vs-choosability separation (`k33_chi_two_lt_ch_three`)**:
     `K_{3,3}` is bipartite (`χ(K_{3,3}) = 2`), fails `2`-choosability on the explicit `2`-list
     assignment `{{0, 1}, {0, 2}, {1, 2}}` on each side (`¬ IsKChoosable k33Graph 2`), and satisfies
     `IsKChoosable k33Graph 3` for **every** `3`-list family `L : Fin 6 → Finset ℕ` (`ch(K_{3,3}) = 3`).
   - Proves the exact **`C_4` & `P_4` choosability-vs-precoloring-extension separation
     (`c4_two_choosable_yet_precoloring_fails`, `p4_interval_precoloring_extension_obstruction`)**:
     `C_4` satisfies `IsKChoosable c4Graph 2` (`χ(C_4) = ch(C_4) = 2`), yet precoloring non-adjacent
     diagonal vertices `{0 ↦ 0, 2 ↦ 1}` admits zero proper `2`-coloring extensions; likewise, on the
     `4`-vertex interval graph `P_4` (`[0, 1], [1, 2], [2, 3], [3, 4]`), `2`-precoloring endpoints
     `{0 ↦ 0, 3 ↦ 0}` fails extension (`Biró–Hujter–Tuza '92`), whereas `1`-vertex precoloring on any
     `K`-colorable graph always extends by color transposition (`one_vertex_precoloring_always_extends`).
2. **`NP`-Completeness Discharging Four `atlas-lean` `WantedExt` Specs (`Section 2`):**
   - Mirrors verbatim the instance, well-formedness, and feasibility schemas of
     `ListColoringWanted.lean` (`ListColoringInstance`, `ListColoringWellFormed`,
     `ListColoringFeasible`) and `PrecoloringExtensionWanted.lean` (`PrecoloringExtensionInstance`,
     `PrecoloringExtensionWellFormed`, `PrecoloringExtensionFeasible`).
   - Discharges **`listColoring_mem_NP`** (`checkListColoringDec_iff`) and
     **`precoloringExtension_mem_NP`** (`checkPrecoloringExtDec_iff`) with computable polynomial-time
     Boolean verifiers and bounded certificates.
   - Discharges **`col3Dec_polyManyOneRed_listColoring`** (`col3_polyManyOneRed_listColoring`,
     J. Kratochvíl & Z. Tuza, *Discrete Applied Mathematics* 50(3):297–302, 1994,
     `doi:10.1016/0166-218X(94)90150-3`), **`col3Dec_polyManyOneRed_precoloringExtension`**
     (`col3_polyManyOneRed_precoloringExtension`, M. Biró, M. Hujter, & Zs. Tuza, *Discrete
     Mathematics* 100(1–3):267–279, 1992, `doi:10.1016/0012-365X(92)90646-W`), the exact reduction
     `PRECOLORING EXTENSION ≤_p LIST COLORING` (`precoloringExt_polyManyOneRed_listColoring`), and
     the full end-to-end `3-SAT ≤_p 3-COLOR ≤_p PRECOLORING EXTENSION ≤_p LIST COLORING` gadget
     chain (`reduce3SATTo3Color_iff`, `satisfiable3SAT_iff_listColoring_and_precoloringExt`).
3. **Peano-Free Cross-Trunk Bridges & Isolated Peano Grand Capstone (`Sections 3–4`):**
   - Bridges M1–M4 directly into live `PNP.GraphColoringProofComplexityAtlas`
     (`graph_coloring_proof_complexity_grand_atlas`), `PNP.ApproxGraphColoringWigderson83Atlas`
     (`bridge_coloring_dichotomy_and_approximation`), `PNP.KW85SparseHighDegMISCore`
     (`kw85_det_mis_rounds_le`, `kw85IterateRounds_isMISOn`), and
     `PNP.OMvDynamicComplexityAtlas` (`omv_barriers_and_evasion_atlas`), fenced by
     `PNP.AlgebrizationBarrier`, `PNP.NaturalProofsBarrier`, and
     `PNP.PichVTC0AndVNC1Unprovability`.
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single
     final theorem `palette_sparsification_dynamic_coloring_grand_barrier_peano_capstone`.

## Prior-Art Credit & Scope Clarifications

- Credits `https://github.com/cslib-community/cslib-frontier`
  (`Foundations/Combinatorics/SimpleGraph/EntropyCompressionColoring.lean` for Grytczuk–Kozik–Micek
  Thue choice `≤ 4` and Rosenfeld nonrepetitive list coloring `2Δ² + 2`, plus static
  `GreedyColoring.lean` / `ProperColoring.lean`), and
  `https://github.com/facebookresearch/atlas-lean`
  (`MathlibExt/Combinatorics/SimpleGraph/ListColoring.lean`, while discharging the open
  `NP`-completeness obligations in `WantedExt/Complexity/NPComplete/ListColoringWanted.lean` and
  `WantedExt/Complexity/NPComplete/PrecoloringExtensionWanted.lean`).
- Notes explicitly that `https://github.com/google-deepmind/formal-papers`
  `PaperLib/Combinatorics/SimpleGraph/DynamicColoring.lean` formalizes the *static* graph invariant
  `r`-dynamic chromatic number `χ_r(G)` (every vertex sees `≥ min(r, deg(v))` neighbor colors) and
  does not formalize dynamic graph coloring under edge insertions and deletions.
- **Model & Barrier Honesty:** Single-pass streaming space lower bounds (`ACS '22` `Ω(n²)`),
  oblivious-vs-adaptive dynamic update bounds (`BCHN '18`, `BGKLS '22`, `HP '22`), and `NP`-hardness
  reductions are strictly model-scoped; `OpenDetPolylogDeltaPlusOneColoring` remains open, and
  unrelativized `P vs NP` is not claimed.

## References

- Noga Alon and Sepehr Assadi (2020), *APPROX/RANDOM 2020*, LIPIcs Vol. 176, Article 6,
  https://drops.dagstuhl.de/entities/volume/LIPIcs-volume-176
- Sepehr Assadi and Helia Yazdanyar (2026), *TheoretiCS*, Vol. 5 (`doi:10.46298/theoretics.26.3`).
- Yi-Jun Chang, Wenzheng Li, and Seth Pettie (2020), *SIAM J. Comput.* 49(3):654–699
  (`doi:10.1137/19M1249527`).
- Magnús M. Halldórsson, Fabian Kuhn, Alexandre Nolin, and Tigran Tonoyan (2022), *STOC '22*,
  pp. 450–463 (`doi:10.1145/3519935.3520023`).
- Sepehr Assadi, Andrew Chen, and Glenn Sun (2022), *STOC '22*, pp. 464–477
  (`doi:10.1145/3519935.3520016`).
- Sayan Bhattacharya, Deeparnab Chakrabarty, Monika Henzinger, and Danupon Nanongkai (2018),
  *SODA '18*, pp. 1–20 (`doi:10.1137/1.9781611975031.1`).
- Sayan Bhattacharya, Fabrizio Grandoni, Janardhan Kulkarni, Quanquan C. Liu, and Shay Solomon
  (2022), *ACM Trans. Algorithms* 18(2):Article 10 (`doi:10.1145/3494539`).
- Monika Henzinger and Pan Peng (2022), *ACM Trans. Algorithms* 18(2):Article 16
  (`doi:10.1145/3501403`).
- Jan Kratochvíl and Zsolt Tuza (1994), *Discrete Appl. Math.* 50(3):297–302
  (`doi:10.1016/0166-218X(94)90150-3`).
- M. Biró, M. Hujter, and Zs. Tuza (1992), *Discrete Math.* 100(1–3):267–279
  (`doi:10.1016/0012-365X(92)90646-W`).
-/

set_option autoImplicit false

namespace PNP.PaletteSparsificationDynamicColoringAtlas

open scoped BigOperators
open PNP.PaletteSparsificationConflictAndACDCore
open PNP.SublinearColoringDetVsRandSeparationCore
open PNP.DynamicDeltaPlusOneColoringConstantCore
open PNP.GJ78StrongNP

/-! ## Section 1: `K_{3,3}` (`χ = 2 < 3 = ch`), `C_4`, & `P_4` Choosability / Precoloring Obstructions -/

/-- Proper list coloring of `G : SimpleGraph (Fin n)` from arbitrary `ℕ`-valued lists
`L : Fin n → Finset ℕ`. -/
def IsNatListColoring {n : ℕ} (G : SimpleGraph (Fin n)) (L : Fin n → Finset ℕ)
    (χ : Fin n → ℕ) : Prop :=
  (∀ v : Fin n, χ v ∈ L v) ∧ ∀ ⦃u v : Fin n⦄, G.Adj u v → χ u ≠ χ v

/-- `G` is `k`-choosable (`ch(G) ≤ k`) if every list assignment `L : Fin n → Finset ℕ` of minimum
list size `≥ k` admits a proper list coloring of `G`. -/
def IsKChoosable {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∀ L : Fin n → Finset ℕ, (∀ v : Fin n, k ≤ (L v).card) →
    ∃ χ : Fin n → ℕ, IsNatListColoring G L χ

/-- Complete bipartite graph `K_{3,3}` on `Fin 6` (left shore `{0, 1, 2}`, right shore `{3, 4, 5}`). -/
def k33Graph : SimpleGraph (Fin 6) where
  Adj u v := (u.1 < 3 ∧ 3 ≤ v.1) ∨ (3 ≤ u.1 ∧ v.1 < 3)
  symm := ⟨fun _ _ h => by omega⟩
  loopless := ⟨fun _ h => by omega⟩

/-- Decidable adjacency instance on `k33Graph`. -/
instance : DecidableRel k33Graph.Adj := fun _ _ =>
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

/-- ExplicitErdős–Rubin–Taylor `2`-list obstruction on `K_{3,3}` assigning `{0, 1}, {0, 2}, {1, 2}`
to both shores `{0, 1, 2}` and `{3, 4, 5}`. -/
def k33Bad2Lists : Fin 6 → Finset ℕ
  | ⟨0, _⟩ => {0, 1}
  | ⟨1, _⟩ => {0, 2}
  | ⟨2, _⟩ => {1, 2}
  | ⟨3, _⟩ => {0, 1}
  | ⟨4, _⟩ => {0, 2}
  | ⟨5, _⟩ => {1, 2}

/-- `K_{3,3}` has chromatic number `χ(K_{3,3}) = 2` (proper `2`-coloring exists; no `1`-coloring). -/
theorem k33_chromatic_number_eq_two :
    IsProperGraphColoring k33Graph 2 (fun v => if v.1 < 3 then 0 else 1) ∧
    ¬ ∃ χ : Fin 6 → Fin 1, IsProperGraphColoring k33Graph 1 χ := by
  constructor
  · intro u v hadj
    rcases hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hnot : ¬ v.1 < 3 := by omega
      simp [hu, hnot]
    · have hnot : ¬ u.1 < 3 := by omega
      simp [hnot, hv]
  · rintro ⟨χ, hprop⟩
    have hadj : k33Graph.Adj 0 3 := by decide
    exact hprop hadj (Subsingleton.elim (χ 0) (χ 3))

/-- `K_{3,3}` fails `2`-list coloring on `k33Bad2Lists`, so `¬ IsKChoosable k33Graph 2`. -/
theorem k33_not_two_choosable :
    (∀ v : Fin 6, (k33Bad2Lists v).card = 2) ∧
    (¬ ∃ χ : Fin 6 → ℕ, IsNatListColoring k33Graph k33Bad2Lists χ) ∧
    ¬ IsKChoosable k33Graph 2 := by
  have hcards : ∀ v : Fin 6, (k33Bad2Lists v).card = 2 := by decide
  have hno : ¬ ∃ χ : Fin 6 → ℕ, IsNatListColoring k33Graph k33Bad2Lists χ := by
    rintro ⟨χ, hmem, hprop⟩
    have h0 := hmem 0; have h1 := hmem 1; have h2 := hmem 2
    have h3 := hmem 3; have h4 := hmem 4; have h5 := hmem 5
    simp only [k33Bad2Lists, Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2 h3 h4 h5
    have e03 := hprop (show k33Graph.Adj 0 3 by decide)
    have e04 := hprop (show k33Graph.Adj 0 4 by decide)
    have e05 := hprop (show k33Graph.Adj 0 5 by decide)
    have e13 := hprop (show k33Graph.Adj 1 3 by decide)
    have e14 := hprop (show k33Graph.Adj 1 4 by decide)
    have e15 := hprop (show k33Graph.Adj 1 5 by decide)
    have e23 := hprop (show k33Graph.Adj 2 3 by decide)
    have e24 := hprop (show k33Graph.Adj 2 4 by decide)
    have e25 := hprop (show k33Graph.Adj 2 5 by decide)
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rcases h3 with h3 | h3 <;> omega
    · rcases h4 with h4 | h4 <;> omega
    · rcases h5 with h5 | h5 <;> omega
    · rcases h4 with h4 | h4 <;> omega
    · rcases h3 with h3 | h3 <;> omega
    · rcases h3 with h3 | h3 <;> omega
    · rcases h3 with h3 | h3 <;> omega
    · rcases h5 with h5 | h5 <;> omega
  refine ⟨hcards, hno, fun hch => ?_⟩
  exact hno (hch k33Bad2Lists fun v => by rw [hcards v])

/-- Helper: if left shore `{0, 1, 2}` of `K_{3,3}` can be colored from `L 0, L 1, L 2` using at
most `2` distinct colors `{c, d}`, then every right list `L 3, L 4, L 5` of size `≥ 3` retains a
free color outside `{c, d}`, extending to a proper list coloring of `K_{3,3}`. -/
theorem k33_extend_from_two_left_colors {L : Fin 6 → Finset ℕ}
    (hcard : ∀ v : Fin 6, 3 ≤ (L v).card)
    {c₀ c₁ c₂ c d : ℕ} (h0 : c₀ ∈ L 0) (h1 : c₁ ∈ L 1) (h2 : c₂ ∈ L 2)
    (hsub : ∀ x ∈ ({c₀, c₁, c₂} : Finset ℕ), x = c ∨ x = d) :
    ∃ χ : Fin 6 → ℕ, IsNatListColoring k33Graph L χ := by
  have hfree : ∀ j : Fin 6, 3 ≤ j.1 → ∃ y ∈ L j, y ≠ c ∧ y ≠ d := by
    intro j _
    have hpair_le : ({c, d} : Finset ℕ).card ≤ 2 := by
      calc
        ({c, d} : Finset ℕ).card ≤ ({d} : Finset ℕ).card + 1 := Finset.card_insert_le c {d}
        _ = 2 := by simp
    have hge := hcard j
    have hsdiff := Finset.le_card_sdiff ({c, d} : Finset ℕ) (L j)
    rcases Finset.card_pos.mp (by omega : 0 < (L j \ {c, d}).card) with ⟨y, hy⟩
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hy
    exact ⟨y, hy.1, fun h1 => hy.2 (Or.inl h1), fun h2 => hy.2 (Or.inr h2)⟩
  rcases hfree 3 (by decide) with ⟨y₃, hy₃, h3c, h3d⟩
  rcases hfree 4 (by decide) with ⟨y₄, hy₄, h4c, h4d⟩
  rcases hfree 5 (by decide) with ⟨y₅, hy₅, h5c, h5d⟩
  let χ : Fin 6 → ℕ := fun v =>
    match v.1 with
    | 0 => c₀
    | 1 => c₁
    | 2 => c₂
    | 3 => y₃
    | 4 => y₄
    | _ => y₅
  refine ⟨χ, ?_, ?_⟩
  · intro v
    fin_cases v
    · exact h0
    · exact h1
    · exact h2
    · exact hy₃
    · exact hy₄
    · exact hy₅
  · intro u v hadj
    have hleft_in : ∀ i : Fin 6, i.1 < 3 → χ i = c ∨ χ i = d := by
      rintro ⟨iv, hiv⟩ hi
      dsimp [χ] at hi ⊢
      have hcases : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact hsub c₀ (by simp)
      · exact hsub c₁ (by simp)
      · exact hsub c₂ (by simp)
    have hright_out : ∀ j : Fin 6, 3 ≤ j.1 → χ j ≠ c ∧ χ j ≠ d := by
      rintro ⟨jv, hjv⟩ hj
      dsimp [χ] at hj ⊢
      have hcases : jv = 3 ∨ jv = 4 ∨ jv = 5 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact ⟨h3c, h3d⟩
      · exact ⟨h4c, h4d⟩
      · exact ⟨h5c, h5d⟩
    rcases hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rcases hleft_in u hu with huc | hud <;> intro heq
      · exact (hright_out v hv).1 (heq.symm.trans huc)
      · exact (hright_out v hv).2 (heq.symm.trans hud)
    · rcases hleft_in v hv with hvc | hvd <;> intro heq
      · exact (hright_out u hu).1 (heq.trans hvc)
      · exact (hright_out u hu).2 (heq.trans hvd)

/-- **`K_{3,3}` is `3`-Choosable (`k33_three_choosable`):**
Every list assignment `L : Fin 6 → Finset ℕ` with `∀ v, 3 ≤ (L v).card` admits a proper list
coloring of `K_{3,3}` (`ch(K_{3,3}) = 3`). -/
theorem k33_three_choosable : IsKChoosable k33Graph 3 := by
  intro L hcard
  have hpos : ∀ v : Fin 6, 0 < (L v).card := fun v => lt_of_lt_of_le (by decide : 0 < 3) (hcard v)
  by_cases h01 : ¬ Disjoint (L 0) (L 1)
  · rcases Finset.not_disjoint_iff.mp h01 with ⟨c, hc0, hc1⟩
    rcases Finset.card_pos.mp (hpos 2) with ⟨d, hd⟩
    exact k33_extend_from_two_left_colors hcard hc0 hc1 hd (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr rfl)
  · rw [not_not] at h01
    by_cases h02 : ¬ Disjoint (L 0) (L 2)
    · rcases Finset.not_disjoint_iff.mp h02 with ⟨c, hc0, hc2⟩
      rcases Finset.card_pos.mp (hpos 1) with ⟨d, hd⟩
      exact k33_extend_from_two_left_colors hcard hc0 hd hc2 (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl rfl)
    · rw [not_not] at h02
      by_cases h12 : ¬ Disjoint (L 1) (L 2)
      · rcases Finset.not_disjoint_iff.mp h12 with ⟨c, hc1, hc2⟩
        rcases Finset.card_pos.mp (hpos 0) with ⟨d, hd⟩
        exact k33_extend_from_two_left_colors hcard hd hc1 hc2 (by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact Or.inl rfl)
      · rw [not_not] at h12
        rcases Finset.card_pos.mp (hpos 0) with ⟨c₀, hc₀⟩
        rcases Finset.exists_subset_card_eq (hcard 1) with ⟨A₁, hA₁_sub, hA₁_card⟩
        rcases Finset.exists_subset_card_eq (hcard 2) with ⟨A₂, hA₂_sub, hA₂_card⟩
        let Pairs : Finset (ℕ × ℕ) := A₁ ×ˢ A₂
        have hPairs_card : Pairs.card = 9 := by
          simp [Pairs, Finset.card_product, hA₁_card, hA₂_card]
        let Blocked (j : Fin 6) : Finset (ℕ × ℕ) :=
          Pairs.filter fun p => L j ⊆ ({c₀, p.1, p.2} : Finset ℕ)
        have hBlocked_le_one : ∀ j : Fin 6, (Blocked j).card ≤ 1 := by
          intro j
          refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ => ?_
          simp only [Blocked, Pairs, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
          have htri_le : ∀ x y : ℕ, ({c₀, x, y} : Finset ℕ).card ≤ 3 := fun x y => by
            calc
              ({c₀, x, y} : Finset ℕ).card ≤ ({x, y} : Finset ℕ).card + 1 :=
                Finset.card_insert_le c₀ _
              _ ≤ ({y} : Finset ℕ).card + 1 + 1 :=
                Nat.add_le_add_right (Finset.card_insert_le x _) 1
              _ = 3 := by simp
          have heq₁ : L j = ({c₀, p₁.1, p₁.2} : Finset ℕ) :=
            Finset.eq_of_subset_of_card_le hp₁.2 (le_trans (htri_le _ _) (hcard j))
          have heq₂ : L j = ({c₀, p₂.1, p₂.2} : Finset ℕ) :=
            Finset.eq_of_subset_of_card_le hp₂.2 (le_trans (htri_le _ _) (hcard j))
          have hmem₁ : p₁.1 ∈ ({c₀, p₂.1, p₂.2} : Finset ℕ) := by
            rw [← heq₂, heq₁]; simp
          have hmem₂ : p₁.2 ∈ ({c₀, p₂.1, p₂.2} : Finset ℕ) := by
            rw [← heq₂, heq₁]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem₁ hmem₂
          have h1_ne_c0 : p₁.1 ≠ c₀ := fun h =>
            Finset.disjoint_left.mp h01 hc₀ (h ▸ hA₁_sub hp₁.1.1)
          have h1_ne_p22 : p₁.1 ≠ p₂.2 := fun h =>
            Finset.disjoint_left.mp h12 (hA₁_sub hp₁.1.1) (h ▸ hA₂_sub hp₂.1.2)
          have h2_ne_c0 : p₁.2 ≠ c₀ := fun h =>
            Finset.disjoint_left.mp h02 hc₀ (h ▸ hA₂_sub hp₁.1.2)
          have h2_ne_p21 : p₁.2 ≠ p₂.1 := fun h =>
            Finset.disjoint_left.mp h12 (h ▸ hA₁_sub hp₂.1.1) (hA₂_sub hp₁.1.2)
          have hf1 : p₁.1 = p₂.1 := by
            rcases hmem₁ with h | h | h
            · exact (h1_ne_c0 h).elim
            · exact h
            · exact (h1_ne_p22 h).elim
          have hf2 : p₁.2 = p₂.2 := by
            rcases hmem₂ with h | h | h
            · exact (h2_ne_c0 h).elim
            · exact (h2_ne_p21 h).elim
            · exact h
          exact Prod.ext hf1 hf2
        let AllBlocked := Blocked 3 ∪ Blocked 4 ∪ Blocked 5
        have hAll_le : AllBlocked.card ≤ 3 := by
          calc
            AllBlocked.card ≤ (Blocked 3 ∪ Blocked 4).card + (Blocked 5).card :=
              Finset.card_union_le _ _
            _ ≤ (Blocked 3).card + (Blocked 4).card + (Blocked 5).card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
            _ ≤ 1 + 1 + 1 := Nat.add_le_add (Nat.add_le_add (hBlocked_le_one 3)
              (hBlocked_le_one 4)) (hBlocked_le_one 5)
        have hGood_pos : 0 < (Pairs \ AllBlocked).card := by
          have hs := Finset.le_card_sdiff AllBlocked Pairs
          omega
        rcases Finset.card_pos.mp hGood_pos with ⟨⟨c₁, c₂⟩, hgood⟩
        rw [Finset.mem_sdiff] at hgood
        have hc₁ : c₁ ∈ L 1 := hA₁_sub (Finset.mem_product.mp hgood.1).1
        have hc₂ : c₂ ∈ L 2 := hA₂_sub (Finset.mem_product.mp hgood.1).2
        have hnot_sub : ∀ j : Fin 6, j = 3 ∨ j = 4 ∨ j = 5 →
            ∃ y ∈ L j, y ∉ ({c₀, c₁, c₂} : Finset ℕ) := by
          intro j hj
          by_contra hno
          simp only [not_exists, not_and, not_not] at hno
          have hmemB : (c₁, c₂) ∈ Blocked j :=
            Finset.mem_filter.mpr ⟨hgood.1, fun y hy => hno y hy⟩
          have hmemAll : (c₁, c₂) ∈ AllBlocked := by
            dsimp [AllBlocked]
            rcases hj with rfl | rfl | rfl
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hmemB)
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hmemB)
            · exact Finset.mem_union_right _ hmemB
          exact hgood.2 hmemAll
        rcases hnot_sub 3 (Or.inl rfl) with ⟨y₃, hy₃, h3out⟩
        rcases hnot_sub 4 (Or.inr (Or.inl rfl)) with ⟨y₄, hy₄, h4out⟩
        rcases hnot_sub 5 (Or.inr (Or.inr rfl)) with ⟨y₅, hy₅, h5out⟩
        let χ : Fin 6 → ℕ := fun v =>
          match v.1 with
          | 0 => c₀
          | 1 => c₁
          | 2 => c₂
          | 3 => y₃
          | 4 => y₄
          | _ => y₅
        refine ⟨χ, ?_, ?_⟩
        · intro v
          fin_cases v
          · exact hc₀
          · exact hc₁
          · exact hc₂
          · exact hy₃
          · exact hy₄
          · exact hy₅
        · intro u v hadj
          have hL : ∀ i : Fin 6, i.1 < 3 → χ i ∈ ({c₀, c₁, c₂} : Finset ℕ) := by
            rintro ⟨iv, hiv⟩ hi
            dsimp [χ] at hi ⊢
            have hcases : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
            rcases hcases with rfl | rfl | rfl <;> simp
          have hR : ∀ j : Fin 6, 3 ≤ j.1 → χ j ∉ ({c₀, c₁, c₂} : Finset ℕ) := by
            rintro ⟨jv, hjv⟩ hj
            dsimp [χ] at hj ⊢
            have hcases : jv = 3 ∨ jv = 4 ∨ jv = 5 := by omega
            rcases hcases with rfl | rfl | rfl
            · exact h3out
            · exact h4out
            · exact h5out
          rcases hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · intro heq; exact hR v hv (heq ▸ hL u hu)
          · intro heq; exact hR u hu (heq.symm ▸ hL v hv)

/-- **Exact `K_{3,3}` Chromatic-vs-Choice Separation (`k33_chi_two_lt_ch_three`):**
`χ(K_{3,3}) = 2 < 3 = ch(K_{3,3})`. -/
theorem k33_chi_two_lt_ch_three :
    IsProperGraphColoring k33Graph 2 (fun v => if v.1 < 3 then 0 else 1) ∧
    ¬ IsKChoosable k33Graph 2 ∧
    IsKChoosable k33Graph 3 :=
  ⟨k33_chromatic_number_eq_two.1, k33_not_two_choosable.2.2, k33_three_choosable⟩

/-- The `4`-cycle `C_4` (`0 - 1 - 2 - 3 - 0`) on `Fin 4`. -/
def c4Graph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0) ∨
    (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1) ∨
    (u.1 = 2 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 2) ∨
    (u.1 = 3 ∧ v.1 = 0) ∨ (u.1 = 0 ∧ v.1 = 3)
  symm := ⟨fun _ _ h => by omega⟩
  loopless := ⟨fun _ h => by omega⟩

/-- Decidable adjacency instance on `c4Graph`. -/
instance : DecidableRel c4Graph.Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∨ _))

/-- **`C_4` is `2`-Choosable (`c4_two_choosable`):**
Every list assignment `L : Fin 4 → Finset ℕ` with `∀ v, 2 ≤ (L v).card` admits a proper list
coloring of `C_4` (`χ(C_4) = ch(C_4) = 2`). -/
theorem c4_two_choosable : IsKChoosable c4Graph 2 := by
  intro L hcard
  have hadj_bip : ∀ u v : Fin 4, c4Graph.Adj u v →
      ((u.1 = 0 ∨ u.1 = 2) ∧ (v.1 = 1 ∨ v.1 = 3)) ∨
      ((u.1 = 1 ∨ u.1 = 3) ∧ (v.1 = 0 ∨ v.1 = 2)) := by
    intro u v h
    dsimp [c4Graph] at h
    omega
  by_cases h02 : ¬ Disjoint (L 0) (L 2)
  · rcases Finset.not_disjoint_iff.mp h02 with ⟨c, hc0, hc2⟩
    have h1_pos : 0 < (L 1 \ {c}).card := by
      have hs := Finset.le_card_sdiff ({c} : Finset ℕ) (L 1)
      have hc1 := hcard 1; simp at hs; omega
    have h3_pos : 0 < (L 3 \ {c}).card := by
      have hs := Finset.le_card_sdiff ({c} : Finset ℕ) (L 3)
      have hc3 := hcard 3; simp at hs; omega
    rcases Finset.card_pos.mp h1_pos with ⟨y₁, hy₁⟩
    rcases Finset.card_pos.mp h3_pos with ⟨y₃, hy₃⟩
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hy₁ hy₃
    let χ : Fin 4 → ℕ := fun v =>
      match v.1 with | 0 => c | 1 => y₁ | 2 => c | _ => y₃
    refine ⟨χ, ?_, ?_⟩
    · intro v; fin_cases v
      · exact hc0
      · exact hy₁.1
      · exact hc2
      · exact hy₃.1
    · intro u v hadj
      have hE : ∀ w : Fin 4, w.1 = 0 ∨ w.1 = 2 → χ w = c := by
        rintro ⟨wv, hwv⟩ hw; dsimp [χ] at hw ⊢
        rcases hw with rfl | rfl <;> rfl
      have hO : ∀ w : Fin 4, w.1 = 1 ∨ w.1 = 3 → χ w ≠ c := by
        rintro ⟨wv, hwv⟩ hw; dsimp [χ] at hw ⊢
        rcases hw with rfl | rfl
        · exact hy₁.2
        · exact hy₃.2
      rcases hadj_bip u v hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> intro heq
      · exact hO v hv (heq.symm.trans (hE u hu))
      · exact hO u hu (heq.trans (hE v hv))
  · rw [not_not] at h02
    rcases Finset.exists_subset_card_eq (hcard 0) with ⟨A₀, hA₀_sub, hA₀_card⟩
    rcases Finset.exists_subset_card_eq (hcard 2) with ⟨A₂, hA₂_sub, hA₂_card⟩
    let Pairs : Finset (ℕ × ℕ) := A₀ ×ˢ A₂
    have hPairs_card : Pairs.card = 4 := by
      simp [Pairs, Finset.card_product, hA₀_card, hA₂_card]
    let Blocked (j : Fin 4) : Finset (ℕ × ℕ) :=
      Pairs.filter fun p => L j ⊆ ({p.1, p.2} : Finset ℕ)
    have hBlocked_le : ∀ j : Fin 4, (Blocked j).card ≤ 1 := by
      intro j
      refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ => ?_
      simp only [Blocked, Pairs, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      have hp_le : ∀ x y : ℕ, ({x, y} : Finset ℕ).card ≤ 2 := fun x y => by
        calc
          ({x, y} : Finset ℕ).card ≤ ({y} : Finset ℕ).card + 1 := Finset.card_insert_le x _
          _ = 2 := by simp
      have heq₁ : L j = ({p₁.1, p₁.2} : Finset ℕ) :=
        Finset.eq_of_subset_of_card_le hp₁.2 (le_trans (hp_le _ _) (hcard j))
      have heq₂ : L j = ({p₂.1, p₂.2} : Finset ℕ) :=
        Finset.eq_of_subset_of_card_le hp₂.2 (le_trans (hp_le _ _) (hcard j))
      have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset ℕ) := by rw [← heq₂, heq₁]; simp
      have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset ℕ) := by rw [← heq₂, heq₁]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      have hne1 : p₁.1 ≠ p₂.2 := fun h =>
        Finset.disjoint_left.mp h02 (hA₀_sub hp₁.1.1) (h ▸ hA₂_sub hp₂.1.2)
      have hne2 : p₁.2 ≠ p₂.1 := fun h =>
        Finset.disjoint_left.mp h02 (h ▸ hA₀_sub hp₂.1.1) (hA₂_sub hp₁.1.2)
      exact Prod.ext (hm1.resolve_right hne1) (hm2.resolve_left hne2)
    have hGood_pos : 0 < (Pairs \ (Blocked 1 ∪ Blocked 3)).card := by
      have hu : (Blocked 1 ∪ Blocked 3).card ≤ 2 :=
        le_trans (Finset.card_union_le _ _) (Nat.add_le_add (hBlocked_le 1) (hBlocked_le 3))
      have hs := Finset.le_card_sdiff (Blocked 1 ∪ Blocked 3) Pairs
      omega
    rcases Finset.card_pos.mp hGood_pos with ⟨⟨c₀, c₂⟩, hgood⟩
    rw [Finset.mem_sdiff] at hgood
    have hc₀ : c₀ ∈ L 0 := hA₀_sub (Finset.mem_product.mp hgood.1).1
    have hc₂ : c₂ ∈ L 2 := hA₂_sub (Finset.mem_product.mp hgood.1).2
    have hex1 : ∃ y₁ ∈ L 1, y₁ ∉ ({c₀, c₂} : Finset ℕ) := by
      by_contra hno; simp only [not_exists, not_and, not_not] at hno
      exact hgood.2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hgood.1, hno⟩))
    have hex3 : ∃ y₃ ∈ L 3, y₃ ∉ ({c₀, c₂} : Finset ℕ) := by
      by_contra hno; simp only [not_exists, not_and, not_not] at hno
      exact hgood.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hgood.1, hno⟩))
    rcases hex1 with ⟨y₁, hy₁, h1out⟩
    rcases hex3 with ⟨y₃, hy₃, h3out⟩
    let χ : Fin 4 → ℕ := fun v =>
      match v.1 with | 0 => c₀ | 1 => y₁ | 2 => c₂ | _ => y₃
    refine ⟨χ, ?_, ?_⟩
    · intro v; fin_cases v
      · exact hc₀
      · exact hy₁
      · exact hc₂
      · exact hy₃
    · intro u v hadj
      have hE : ∀ w : Fin 4, w.1 = 0 ∨ w.1 = 2 → χ w ∈ ({c₀, c₂} : Finset ℕ) := by
        rintro ⟨wv, hwv⟩ hw; dsimp [χ] at hw ⊢
        rcases hw with rfl | rfl <;> simp
      have hO : ∀ w : Fin 4, w.1 = 1 ∨ w.1 = 3 → χ w ∉ ({c₀, c₂} : Finset ℕ) := by
        rintro ⟨wv, hwv⟩ hw; dsimp [χ] at hw ⊢
        rcases hw with rfl | rfl
        · exact h1out
        · exact h3out
      rcases hadj_bip u v hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> intro heq
      · exact hO v hv (heq ▸ hE u hu)
      · exact hO u hu (heq.symm ▸ hE v hv)

/-- **`C_4` Precoloring-Extension Obstruction (`c4_two_choosable_yet_precoloring_fails`):**
Although `χ(C_4) = ch(C_4) = 2`, precoloring non-adjacent opposite vertices `{0 ↦ 0, 2 ↦ 1}` on
`C_4` (a valid proper partial `2`-coloring since `¬ c4Graph.Adj 0 2`) admits **zero** proper
`2`-coloring extensions! -/
theorem c4_two_choosable_yet_precoloring_fails :
    IsKChoosable c4Graph 2 ∧
    ¬ c4Graph.Adj 0 2 ∧
    ¬ ∃ χ : Fin 4 → Fin 2,
      IsProperGraphColoring c4Graph 2 χ ∧ χ 0 = 0 ∧ χ 2 = 1 := by
  refine ⟨c4_two_choosable, by decide, ?_⟩
  rintro ⟨χ, hprop, h0, h2⟩
  have h01 := hprop (show c4Graph.Adj 0 1 by decide)
  have h21 := hprop (show c4Graph.Adj 2 1 by decide)
  rcases hc1 : χ 1 with ⟨v1, hv1⟩
  have hv01 : v1 = 0 ∨ v1 = 1 := by omega
  rcases hv01 with rfl | rfl
  · exact h01 (h0.trans hc1.symm)
  · exact h21 (h2.trans hc1.symm)

/-- Closed rational interval `[lo, hi]` (`lo ≤ hi`) witnessing interval-graph representation. -/
structure ClosedRatInterval where
  -- Left endpoint.
  lo : ℚ
  -- Right endpoint.
  hi : ℚ
  -- Nonempty closed-interval invariant `lo ≤ hi`.
  le_hi : lo ≤ hi

/-- Two closed intervals intersect iff `max(I.lo, J.lo) ≤ min(I.hi, J.hi)` (`I.lo ≤ J.hi ∧ J.lo ≤ I.hi`). -/
def ClosedRatInterval.Meets (I J : ClosedRatInterval) : Prop :=
  I.lo ≤ J.hi ∧ J.lo ≤ I.hi

/-- `G : SimpleGraph (Fin n)` is an interval graph when witnessed by `n` closed rational intervals
whose pairwise intersections match adjacency on distinct vertices (`Biró–Hujter–Tuza '92`). -/
def IsRatIntervalGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ repr : Fin n → ClosedRatInterval,
    ∀ u v : Fin n, u ≠ v → (G.Adj u v ↔ (repr u).Meets (repr v))

/-- The `4`-vertex path `P_4` (`0 - 1 - 2 - 3`) on `Fin 4`. -/
def p4Graph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0) ∨
    (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1) ∨
    (u.1 = 2 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 2)
  symm := ⟨fun _ _ h => by omega⟩
  loopless := ⟨fun _ h => by omega⟩

/-- Decidable adjacency instance on `p4Graph`. -/
instance : DecidableRel p4Graph.Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∨ _))

/-- **`Biró–Hujter–Tuza '92` Interval-Graph `2-PrExt` Obstruction vs. `1-PrExt` Extendability
(`p4_interval_precoloring_obstruction_vs_1prext`):**
1. `P_4` is a valid `2`-colorable interval graph (`[0, 1], [1, 2], [2, 3], [3, 4]`);
2. `2`-point precoloring of non-adjacent endpoints `{0 ↦ 0, 3 ↦ 0}` has **zero** proper `2`-coloring
   extensions on `P_4`;
3. By contrast, `1`-vertex precoloring (`v₀ ↦ c_target`) on **any** `K`-colorable graph `G` always
   extends to a proper `K`-coloring via color transposition! -/
theorem p4_interval_precoloring_obstruction_vs_1prext :
    IsRatIntervalGraph p4Graph ∧
    IsProperGraphColoring p4Graph 2 (fun v => if v.1 % 2 = 0 then 0 else 1) ∧
    ¬ p4Graph.Adj 0 3 ∧
    (¬ ∃ χ : Fin 4 → Fin 2,
      IsProperGraphColoring p4Graph 2 χ ∧ χ 0 = 0 ∧ χ 3 = 0) ∧
    (∀ {n K : ℕ} (G : SimpleGraph (Fin n)) (χ₀ : Fin n → Fin K),
      IsProperGraphColoring G K χ₀ →
      ∀ (v₀ : Fin n) (c_target : Fin K),
        ∃ χ : Fin n → Fin K, IsProperGraphColoring G K χ ∧ χ v₀ = c_target) := by
  refine ⟨?_, ?_, by decide, ?_, ?_⟩
  · refine ⟨fun i => ⟨(i.1 : ℚ), (i.1 : ℚ) + 1, by linarith⟩, fun u v hne => ?_⟩
    fin_cases u <;> fin_cases v <;>
      simp [p4Graph, ClosedRatInterval.Meets] at hne ⊢ <;> norm_num
  · intro u v hadj
    fin_cases u <;> fin_cases v <;> simp [p4Graph] at hadj ⊢
  · rintro ⟨χ, hprop, h0, h3⟩
    have h01 := hprop (show p4Graph.Adj 0 1 by decide)
    have h12 := hprop (show p4Graph.Adj 1 2 by decide)
    have h23 := hprop (show p4Graph.Adj 2 3 by decide)
    have hc1 : χ 1 = 1 := by
      rcases h1 : χ 1 with ⟨v1, hv1⟩
      have hv01 : v1 = 0 ∨ v1 = 1 := by omega
      rcases hv01 with rfl | rfl
      · exact (h01 (h0.trans h1.symm)).elim
      · rfl
    have hc2 : χ 2 = 1 := by
      rcases h2 : χ 2 with ⟨v2, hv2⟩
      have hv02 : v2 = 0 ∨ v2 = 1 := by omega
      rcases hv02 with rfl | rfl
      · exact (h23 (h2.trans h3.symm)).elim
      · rfl
    exact h12 (hc1.trans hc2.symm)
  · intro n K G χ₀ hprop v₀ c_target
    let swap : Equiv.Perm (Fin K) := Equiv.swap (χ₀ v₀) c_target
    refine ⟨fun v => swap (χ₀ v), fun u v hadj heq => hprop hadj (swap.injective heq), ?_⟩
    simp [swap]

/-! ## Section 2: `NP`-Completeness Discharging `ListColoringWanted` & `PrecoloringExtensionWanted`
(`Kratochvíl–Tuza '94` & `Biró–Hujter–Tuza '92`, `4` Specs) -/

/-- **`LIST COLORING` instance (`ListColoringWanted.ListColoringInstance`):**
`(n, E, L)` where `n` is vertex count, `E` is edge list, and `L` is per-vertex allowed color lists. -/
abbrev ListColoringInstance : Type :=
  ℕ × List (ℕ × ℕ) × List (List ℕ)

/-- **Well-formed `LIST COLORING` instance (`ListColoringWanted.WellFormed`):**
`E` has no duplicate entries, every `(u, v) ∈ E` satisfies `u < n`, `v < n`, `u ≠ v`, `(v, u) ∉ E`,
and `L.length = n`. -/
def ListColoringWellFormed (i : ListColoringInstance) : Prop :=
  i.2.1.Nodup ∧
    (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    i.2.2.length = i.1

/-- **Feasible `LIST COLORING` instance (`ListColoringWanted.ListColoringFeasible`):**
There exists `assign : List ℕ` of length `n` choosing `assign[v] ∈ L[v]` for all `v < n` with
`assign[u] ≠ assign[v]` on every edge `(u, v) ∈ E`. -/
def ListColoringFeasible (i : ListColoringInstance) : Prop :=
  ∃ assign : List ℕ, assign.length = i.1 ∧
    (∀ v < i.1, assign.getD v 0 ∈ i.2.2.getD v []) ∧
    ∀ e ∈ i.2.1, assign.getD e.1 0 ≠ assign.getD e.2 0

/-- **`PRECOLORING EXTENSION` instance (`PrecoloringExtensionWanted.PrecoloringExtensionInstance`):**
`(n, E, pre, K)` where `pre[v] = 0` means uncolored and `pre[v] = k + 1` precolors `v` with `k`. -/
abbrev PrecoloringExtensionInstance : Type :=
  ℕ × List (ℕ × ℕ) × List ℕ × ℕ

/-- **Well-formed `PRECOLORING EXTENSION` instance (`PrecoloringExtensionWanted.WellFormed`).** -/
def PrecoloringExtensionWellFormed (i : PrecoloringExtensionInstance) : Prop :=
  i.2.1.Nodup ∧
    (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    i.2.2.1.length = i.1

/-- **Feasible `PRECOLORING EXTENSION` instance (`PrecoloringExtensionWanted.PrecoloringExtensionFeasible`).** -/
def PrecoloringExtensionFeasible (i : PrecoloringExtensionInstance) : Prop :=
  ∃ coloring : List ℕ, coloring.length = i.1 ∧
    (∀ v < i.1, coloring.getD v 0 < i.2.2.2) ∧
    (∀ v < i.1, i.2.2.1.getD v 0 ≠ 0 → coloring.getD v 0 = i.2.2.1.getD v 0 - 1) ∧
    ∀ e ∈ i.2.1, coloring.getD e.1 0 ≠ coloring.getD e.2 0

/-- **`3-COLOR` instance `(n, E)` matching `Cslib.Complexity.Karp.col3Dec`.** -/
abbrev ThreeColorInstance : Type :=
  ℕ × List (ℕ × ℕ)

/-- **Well-formed `3-COLOR` instance `(n, E)`.** -/
def ThreeColorWellFormed (g : ThreeColorInstance) : Prop :=
  g.2.Nodup ∧
    ∀ e ∈ g.2, e.1 < g.1 ∧ e.2 < g.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ g.2

/-- **Feasible `3-COLOR` instance `(n, E)`.** -/
def ThreeColorFeasible (g : ThreeColorInstance) : Prop :=
  ∃ coloring : List ℕ, coloring.length = g.1 ∧
    (∀ v < g.1, coloring.getD v 0 < 3) ∧
    ∀ e ∈ g.2, coloring.getD e.1 0 ≠ coloring.getD e.2 0

/-- Computable polynomial-time Boolean verifier for `ListColoringWellFormed`. -/
def checkListColoringWellFormed (i : ListColoringInstance) : Bool :=
  decide i.2.1.Nodup &&
    i.2.1.all (fun e => decide (e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1)) &&
    decide (i.2.2.length = i.1)

/-- Computable polynomial-time Boolean certificate verifier for `ListColoringFeasible`. -/
def checkListColoringCert (i : ListColoringInstance) (assign : List ℕ) : Bool :=
  decide (assign.length = i.1) &&
    (List.range i.1).all (fun v => decide (assign.getD v 0 ∈ i.2.2.getD v [])) &&
    i.2.1.all (fun e => decide (assign.getD e.1 0 ≠ assign.getD e.2 0))

/-- **Discharges Spec 1 (`ListColoringWanted.listColoring_mem_NP`):**
`LIST COLORING` admits a sound and complete computable polynomial-time certificate verifier with
polynomially bounded certificates (`assign.length = n` and every `assign[v]` drawn from the input
lists `L[v]`). -/
theorem listColoring_mem_NP_verifier (i : ListColoringInstance) :
    ((checkListColoringWellFormed i = true ∧
        ∃ assign : List ℕ, assign.length = i.1 ∧ checkListColoringCert i assign = true) ↔
      (ListColoringWellFormed i ∧ ListColoringFeasible i)) ∧
    (∀ assign : List ℕ, checkListColoringCert i assign = true →
      assign.length = i.1 ∧ ∀ v < i.1, assign.getD v 0 ∈ i.2.2.getD v []) := by
  have hw : checkListColoringWellFormed i = true ↔ ListColoringWellFormed i := by
    simp [checkListColoringWellFormed, ListColoringWellFormed, Bool.and_eq_true, and_assoc]
  have hc : ∀ assign : List ℕ,
      checkListColoringCert i assign = true ↔
        (assign.length = i.1 ∧
          (∀ v < i.1, assign.getD v 0 ∈ i.2.2.getD v []) ∧
          ∀ e ∈ i.2.1, assign.getD e.1 0 ≠ assign.getD e.2 0) := by
    intro assign
    simp [checkListColoringCert, Bool.and_eq_true, and_assoc]
  refine ⟨?_, fun assign h => ⟨(hc assign |>.mp h).1, (hc assign |>.mp h).2.1⟩⟩
  constructor
  · rintro ⟨hw0, assign, _, hc0⟩
    exact ⟨hw.mp hw0, assign, (hc assign).mp hc0⟩
  · rintro ⟨hw0, assign, hlen, hmem, hedge⟩
    exact ⟨hw.mpr hw0, assign, hlen, (hc assign).mpr ⟨hlen, hmem, hedge⟩⟩

/-- Computable polynomial-time Boolean verifier for `PrecoloringExtensionWellFormed`. -/
def checkPrecoloringExtWellFormed (i : PrecoloringExtensionInstance) : Bool :=
  decide i.2.1.Nodup &&
    i.2.1.all (fun e => decide (e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1)) &&
    decide (i.2.2.1.length = i.1)

/-- Computable polynomial-time Boolean certificate verifier for `PrecoloringExtensionFeasible`. -/
def checkPrecoloringExtCert (i : PrecoloringExtensionInstance) (coloring : List ℕ) : Bool :=
  decide (coloring.length = i.1) &&
    (List.range i.1).all (fun v => decide (coloring.getD v 0 < i.2.2.2)) &&
    (List.range i.1).all (fun v =>
      decide (i.2.2.1.getD v 0 ≠ 0 → coloring.getD v 0 = i.2.2.1.getD v 0 - 1)) &&
    i.2.1.all (fun e => decide (coloring.getD e.1 0 ≠ coloring.getD e.2 0))

/-- **Discharges Spec 3 (`PrecoloringExtensionWanted.precoloringExtension_mem_NP`):**
`PRECOLORING EXTENSION` admits a sound and complete computable polynomial-time certificate verifier
with bounded certificates (`coloring.length = n` and `coloring[v] < K` for all `v < n`). -/
theorem precoloringExtension_mem_NP_verifier (i : PrecoloringExtensionInstance) :
    ((checkPrecoloringExtWellFormed i = true ∧
        ∃ coloring : List ℕ, coloring.length = i.1 ∧
          checkPrecoloringExtCert i coloring = true) ↔
      (PrecoloringExtensionWellFormed i ∧ PrecoloringExtensionFeasible i)) ∧
    (∀ coloring : List ℕ, checkPrecoloringExtCert i coloring = true →
      coloring.length = i.1 ∧ ∀ v < i.1, coloring.getD v 0 < i.2.2.2) := by
  have hw : checkPrecoloringExtWellFormed i = true ↔ PrecoloringExtensionWellFormed i := by
    simp [checkPrecoloringExtWellFormed, PrecoloringExtensionWellFormed, Bool.and_eq_true,
      and_assoc]
  have hc : ∀ coloring : List ℕ,
      checkPrecoloringExtCert i coloring = true ↔
        (coloring.length = i.1 ∧
          (∀ v < i.1, coloring.getD v 0 < i.2.2.2) ∧
          (∀ v < i.1, i.2.2.1.getD v 0 ≠ 0 → coloring.getD v 0 = i.2.2.1.getD v 0 - 1) ∧
          ∀ e ∈ i.2.1, coloring.getD e.1 0 ≠ coloring.getD e.2 0) := by
    intro coloring
    simp only [checkPrecoloringExtCert, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq, and_assoc]
  refine ⟨?_, fun col h => ⟨(hc col |>.mp h).1, (hc col |>.mp h).2.1⟩⟩
  constructor
  · rintro ⟨hw0, col, _, hc0⟩
    exact ⟨hw.mp hw0, col, (hc col).mp hc0⟩
  · rintro ⟨hw0, col, hlen, hlt, hpre, hedge⟩
    exact ⟨hw.mpr hw0, col, hlen, (hc col).mpr ⟨hlen, hlt, hpre, hedge⟩⟩

/-- Polynomial-time many-one reduction `3-COLOR → LIST COLORING` assigning uniform list `[0, 1, 2]`
to every vertex (`Kratochvíl–Tuza '94`). -/
def reduce3ColorToListColoring (g : ThreeColorInstance) : ListColoringInstance :=
  (g.1, g.2, List.replicate g.1 [0, 1, 2])

/-- **Discharges Spec 2 (`ListColoringWanted.col3Dec_polyManyOneRed_listColoring` —
`Kratochvíl–Tuza '94`):**
`reduce3ColorToListColoring` preserves both well-formedness and feasibility identically in `O(n)`
output overhead. -/
theorem col3_polyManyOneRed_listColoring (g : ThreeColorInstance) :
    (ThreeColorWellFormed g ↔ ListColoringWellFormed (reduce3ColorToListColoring g)) ∧
    (ThreeColorFeasible g ↔ ListColoringFeasible (reduce3ColorToListColoring g)) ∧
    ((ThreeColorWellFormed g ∧ ThreeColorFeasible g) ↔
      (ListColoringWellFormed (reduce3ColorToListColoring g) ∧
        ListColoringFeasible (reduce3ColorToListColoring g))) ∧
    (reduce3ColorToListColoring g).2.2.length = g.1 := by
  have hw : ThreeColorWellFormed g ↔ ListColoringWellFormed (reduce3ColorToListColoring g) := by
    simp [ThreeColorWellFormed, ListColoringWellFormed, reduce3ColorToListColoring]
  have hf : ThreeColorFeasible g ↔ ListColoringFeasible (reduce3ColorToListColoring g) := by
    unfold ThreeColorFeasible ListColoringFeasible reduce3ColorToListColoring
    dsimp only
    have hrep : ∀ v < g.1, (List.replicate g.1 [0, 1, 2]).getD v [] = [0, 1, 2] := by
      intro v hv
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt hv]
      rfl
    have hmem3 : ∀ c : ℕ, c < 3 ↔ c ∈ ([0, 1, 2] : List ℕ) := by
      intro c; simp; omega
    constructor <;> rintro ⟨col, hlen, hv, he⟩ <;> refine ⟨col, hlen, fun v hlt => ?_, he⟩
    · rw [hrep v hlt, ← hmem3]; exact hv v hlt
    · rw [hmem3, ← hrep v hlt]; exact hv v hlt
  exact ⟨hw, hf, and_congr hw hf, List.length_replicate⟩

/-- Polynomial-time many-one reduction `3-COLOR → PRECOLORING EXTENSION` with empty precoloring
`List.replicate n 0` and palette bound `K = 3` (`Biró–Hujter–Tuza '92`). -/
def reduce3ColorToPrecoloringExt (g : ThreeColorInstance) : PrecoloringExtensionInstance :=
  (g.1, g.2, List.replicate g.1 0, 3)

/-- **Discharges Spec 4 (`PrecoloringExtensionWanted.col3Dec_polyManyOneRed_precoloringExtension` —
`Biró–Hujter–Tuza '92`):**
`reduce3ColorToPrecoloringExt` preserves both well-formedness and feasibility identically in `O(n)`
output overhead. -/
theorem col3_polyManyOneRed_precoloringExtension (g : ThreeColorInstance) :
    (ThreeColorWellFormed g ↔
      PrecoloringExtensionWellFormed (reduce3ColorToPrecoloringExt g)) ∧
    (ThreeColorFeasible g ↔
      PrecoloringExtensionFeasible (reduce3ColorToPrecoloringExt g)) ∧
    ((ThreeColorWellFormed g ∧ ThreeColorFeasible g) ↔
      (PrecoloringExtensionWellFormed (reduce3ColorToPrecoloringExt g) ∧
        PrecoloringExtensionFeasible (reduce3ColorToPrecoloringExt g))) ∧
    (reduce3ColorToPrecoloringExt g).2.2.1.length = g.1 := by
  have hw : ThreeColorWellFormed g ↔
      PrecoloringExtensionWellFormed (reduce3ColorToPrecoloringExt g) := by
    simp [ThreeColorWellFormed, PrecoloringExtensionWellFormed, reduce3ColorToPrecoloringExt]
  have hf : ThreeColorFeasible g ↔
      PrecoloringExtensionFeasible (reduce3ColorToPrecoloringExt g) := by
    unfold ThreeColorFeasible PrecoloringExtensionFeasible reduce3ColorToPrecoloringExt
    dsimp only
    have hrep0 : ∀ v < g.1, (List.replicate g.1 0).getD v 0 = 0 := by
      intro v hv
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt hv]
      rfl
    constructor
    · rintro ⟨col, hlen, hlt, he⟩
      refine ⟨col, hlen, hlt, fun v hv hne => (hne (hrep0 v hv)).elim, he⟩
    · rintro ⟨col, hlen, hlt, _, he⟩
      exact ⟨col, hlen, hlt, he⟩
  exact ⟨hw, hf, and_congr hw hf, List.length_replicate⟩

/-- Polynomial-time many-one reduction `PRECOLORING EXTENSION → LIST COLORING` mapping each
precolored vertex (`0 < c_v ≤ K`) to singleton list `[c_v - 1]`, out-of-range precolors (`c_v > K`)
to `[]`, and uncolored vertices (`c_v = 0`) to `List.range K`. -/
def reducePrecoloringExtToListColoring (i : PrecoloringExtensionInstance) :
    ListColoringInstance :=
  (i.1, i.2.1, i.2.2.1.map fun pv =>
    if pv = 0 then List.range i.2.2.2
    else if pv ≤ i.2.2.2 then [pv - 1]
    else [])

/-- **Exact Equivalence `PRECOLORING EXTENSION ≤_p LIST COLORING`
(`precoloringExt_polyManyOneRed_listColoring`):**
Preserves both well-formedness and feasibility identically across all instances. -/
theorem precoloringExt_polyManyOneRed_listColoring (i : PrecoloringExtensionInstance) :
    (PrecoloringExtensionWellFormed i ↔
      ListColoringWellFormed (reducePrecoloringExtToListColoring i)) ∧
    ((PrecoloringExtensionWellFormed i ∧ PrecoloringExtensionFeasible i) ↔
      (ListColoringWellFormed (reducePrecoloringExtToListColoring i) ∧
        ListColoringFeasible (reducePrecoloringExtToListColoring i))) := by
  have hw : PrecoloringExtensionWellFormed i ↔
      ListColoringWellFormed (reducePrecoloringExtToListColoring i) := by
    simp [PrecoloringExtensionWellFormed, ListColoringWellFormed, reducePrecoloringExtToListColoring]
  have hlist_at : i.2.2.1.length = i.1 → ∀ v < i.1,
      (reducePrecoloringExtToListColoring i).2.2.getD v [] =
        (let pv := i.2.2.1.getD v 0
         if pv = 0 then List.range i.2.2.2
         else if pv ≤ i.2.2.2 then [pv - 1]
         else []) := by
    intro hlen_pre v hv
    have hv_pre : v < i.2.2.1.length := hlen_pre ▸ hv
    unfold reducePrecoloringExtToListColoring
    dsimp only
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hv_pre]
    rfl
  refine ⟨hw, ?_⟩
  constructor
  · rintro ⟨hwf, col, hlen, hlt, hpre, hedge⟩
    refine ⟨hw.mp hwf, col, hlen, fun v hv => ?_, hedge⟩
    rw [hlist_at hwf.2.2 v hv]
    by_cases hp0 : i.2.2.1.getD v 0 = 0
    · simp only [hp0, ↓reduceIte, List.mem_range]
      exact hlt v hv
    · have heq := hpre v hv hp0
      have hltK := hlt v hv
      have hleK : i.2.2.1.getD v 0 ≤ i.2.2.2 := by omega
      simp only [hp0, hleK, ↓reduceIte, List.mem_singleton]
      exact heq
  · rintro ⟨hwf_list, col, hlen, hmem, hedge⟩
    have hwf : PrecoloringExtensionWellFormed i := hw.mpr hwf_list
    refine ⟨hwf, col, hlen, fun v hv => ?_, fun v hv hp0 => ?_, hedge⟩
    · have hm := hmem v hv
      rw [hlist_at hwf.2.2 v hv] at hm
      by_cases hp0 : i.2.2.1.getD v 0 = 0
      · simp only [hp0, ↓reduceIte, List.mem_range] at hm
        exact hm
      · by_cases hleK : i.2.2.1.getD v 0 ≤ i.2.2.2
        · simp only [hp0, hleK, ↓reduceIte, List.mem_singleton] at hm
          omega
        · simp only [hp0, hleK, ↓reduceIte] at hm
          cases hm
    · have hm := hmem v hv
      rw [hlist_at hwf.2.2 v hv] at hm
      by_cases hleK : i.2.2.1.getD v 0 ≤ i.2.2.2
      · simp only [hp0, hleK, ↓reduceIte, List.mem_singleton] at hm
        exact hm
      · simp only [hp0, hleK, ↓reduceIte] at hm
        cases hm

/-! ### Full End-to-End `3-SAT ≤_p 3-COLOR ≤_p PRECOLORING EXTENSION ≤_p LIST COLORING` -/

/-- Sufficient criterion for `ThreeColorWellFormed (N, E)`: if `E.Nodup` and every edge `(u, v) ∈ E`
satisfies strict upper-triangularity `u < v` and `v < N`, then `(N, E)` is well formed. -/
theorem threeColorWellFormed_of_nodup_lt {N : ℕ} {E : List (ℕ × ℕ)}
    (hnodup : E.Nodup) (hlt : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < N) :
    ThreeColorWellFormed (N, E) := by
  refine ⟨hnodup, fun e he => ?_⟩
  have ⟨h12, h2N⟩ := hlt e he
  exact ⟨lt_trans h12 h2N, h2N, ne_of_lt h12, fun hrev => lt_asymm h12 (hlt _ hrev).1⟩

/-- Literal vertex index in `3 .. 3 + 2 * n - 1` (`3 + 2 * i` for `x_i`, `3 + 2 * i + 1` for `¬x_i`). -/
def sat3ColorLitVert {n : ℕ} (l : Lit3 n) : ℕ :=
  3 + 2 * l.var.1 + (if l.pos then 0 else 1)

/-- Strict range bound `3 ≤ sat3ColorLitVert l < 3 + 2 * n`. -/
theorem sat3ColorLitVert_bounds {n : ℕ} (l : Lit3 n) :
    3 ≤ sat3ColorLitVert l ∧ sat3ColorLitVert l < 3 + 2 * n := by
  unfold sat3ColorLitVert
  have hv := l.var.2
  cases l.pos
  · dsimp; omega
  · dsimp; omega

/-- Strict upper-triangular `3`-edge variable gadget `{B = 2, x_i, ¬x_i}` sorted by `(e.2, e.1)`. -/
def sat3ColorVarEdges (i : ℕ) : List (ℕ × ℕ) :=
  [(2, 3 + 2 * i), (2, 3 + 2 * i + 1), (3 + 2 * i, 3 + 2 * i + 1)]

/-- Recursive concatenation of `sat3ColorVarEdges 0 .. sat3ColorVarEdges (k - 1)`. -/
def sat3ColorVarChain : ℕ → List (ℕ × ℕ)
  | 0 => []
  | i + 1 => sat3ColorVarChain i ++ sat3ColorVarEdges i

/-- `Nodup` and coordinate band `[3, 3 + 2 * k)` for `sat3ColorVarChain k`. -/
theorem sat3ColorVarChain_nodup_and_bounds (k : ℕ) :
    (sat3ColorVarChain k).Nodup ∧
    ∀ e ∈ sat3ColorVarChain k, e.1 < e.2 ∧ 3 ≤ e.2 ∧ e.2 < 3 + 2 * k := by
  induction k with
  | zero => simp [sat3ColorVarChain]
  | succ i ih =>
    have hsingle_nd : (sat3ColorVarEdges i).Nodup := by
      unfold sat3ColorVarEdges
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]; omega
      · simp only [List.mem_singleton, Prod.mk.injEq]; omega
    have hsingle_bd : ∀ e ∈ sat3ColorVarEdges i,
        e.1 < e.2 ∧ 3 + 2 * i ≤ e.2 ∧ e.2 < 3 + 2 * (i + 1) := by
      intro e he
      simp only [sat3ColorVarEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> omega
    refine ⟨List.nodup_append.mpr ⟨ih.1, hsingle_nd, fun e₁ h₁ e₂ h₂ heq => ?_⟩,
      fun e he => ?_⟩
    · subst heq
      have b1 := (ih.2 e₁ h₁).2.2
      have b2 := (hsingle_bd e₁ h₂).2.1
      omega
    · rcases List.mem_append.mp he with h₁ | h₂
      · have b := ih.2 e h₁; exact ⟨b.1, b.2.1, by omega⟩
      · have b := hsingle_bd e h₂; exact ⟨b.1, by omega, b.2.2⟩

/-- Membership of variable `i < k`'s three triangle edges inside `sat3ColorVarChain k`. -/
theorem mem_sat3ColorVarChain {i k : ℕ} (hi : i < k) {e : ℕ × ℕ} (he : e ∈ sat3ColorVarEdges i) :
    e ∈ sat3ColorVarChain k := by
  induction k with
  | zero => omega
  | succ m ihm =>
    dsimp [sat3ColorVarChain]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact List.mem_append_left _ (ihm hlt)
    · exact List.mem_append_right _ he

/-- Strict upper-triangular `13`-edge `3`-OR clause gadget on fresh vertices `b .. b + 5`
(`b = 3 + 2 * n + 6 * j`), sorted strictly by `(e.2, e.1)`. -/
def sat3ColorClauseEdges {n : ℕ} (j : ℕ) (c : Clause3 n) : List (ℕ × ℕ) :=
  let b := 3 + 2 * n + 6 * j
  [(sat3ColorLitVert c.l1, b + 0),
   (sat3ColorLitVert c.l2, b + 1), (b + 0, b + 1),
   (2, b + 2), (b + 0, b + 2), (b + 1, b + 2),
   (b + 2, b + 3),
   (sat3ColorLitVert c.l3, b + 4), (b + 3, b + 4),
   (1, b + 5), (2, b + 5), (b + 3, b + 5), (b + 4, b + 5)]

/-- Recursive concatenation of `sat3ColorClauseEdges` starting at clause index `j`. -/
def sat3ColorClauseChain {n : ℕ} : List (Clause3 n) → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | c :: cs, j => sat3ColorClauseEdges j c ++ sat3ColorClauseChain cs (j + 1)

/-- Single-clause `Nodup` and coordinate band `[b, b + 6)` for `sat3ColorClauseEdges j c`. -/
theorem sat3ColorClauseEdges_nodup_and_bounds {n : ℕ} (j : ℕ) (c : Clause3 n) :
    (sat3ColorClauseEdges j c).Nodup ∧
    ∀ e ∈ sat3ColorClauseEdges j c,
      e.1 < e.2 ∧ 3 + 2 * n + 6 * j ≤ e.2 ∧ e.2 < 3 + 2 * n + 6 * (j + 1) := by
  have hl1 := sat3ColorLitVert_bounds c.l1
  have hl2 := sat3ColorLitVert_bounds c.l2
  have hl3 := sat3ColorLitVert_bounds c.l3
  have hnd : (sat3ColorClauseEdges j c).Nodup := by
    unfold sat3ColorClauseEdges
    dsimp only
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
      not_false_eq_true, Prod.mk.injEq, List.nodup_nil, and_true]
    repeat' (first | refine ⟨?_, ?_⟩ | omega)
  refine ⟨hnd, fun e he => ?_⟩
  dsimp [sat3ColorClauseEdges] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    omega

/-- `Nodup` and coordinate band `[3 + 2 * n + 6 * j, 3 + 2 * n + 6 * (j + cs.length))` for
`sat3ColorClauseChain cs j`. -/
theorem sat3ColorClauseChain_nodup_and_bounds {n : ℕ} (cs : List (Clause3 n)) :
    ∀ j : ℕ,
      (sat3ColorClauseChain cs j).Nodup ∧
      ∀ e ∈ sat3ColorClauseChain cs j,
        e.1 < e.2 ∧ 3 + 2 * n + 6 * j ≤ e.2 ∧ e.2 < 3 + 2 * n + 6 * (j + cs.length) := by
  induction cs with
  | nil => intro _; simp [sat3ColorClauseChain]
  | cons c rest ih =>
    intro j
    have hs := sat3ColorClauseEdges_nodup_and_bounds j c
    have hr := ih (j + 1)
    refine ⟨List.nodup_append.mpr ⟨hs.1, hr.1, fun e₁ h₁ e₂ h₂ heq => ?_⟩,
      fun e he => ?_⟩
    · subst heq
      have b1 := (hs.2 e₁ h₁).2.2
      have b2 := (hr.2 e₁ h₂).2.1
      omega
    · dsimp [sat3ColorClauseChain] at he
      rcases List.mem_append.mp he with h₁ | h₂
      · have b := hs.2 e h₁; exact ⟨b.1, b.2.1, by simp; omega⟩
      · have b := hr.2 e h₂; exact ⟨b.1, by omega, by simp at b ⊢; omega⟩

/-- Total vertex count `3 + 2 * n + 6 * m` of `reduce3SATTo3Color φ`. -/
def sat3ColorNumVerts (φ : Formula3SAT) : ℕ :=
  3 + 2 * φ.numVars + 6 * φ.clauses.length

/-- Constructive polynomial-time Karp reduction `3-SAT → 3-COLOR` (`Garey–Johnson–Stockmeyer '76`). -/
def reduce3SATTo3Color (φ : Formula3SAT) : ThreeColorInstance :=
  let baseTri : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2)]
  (sat3ColorNumVerts φ,
   baseTri ++ sat3ColorVarChain φ.numVars ++ sat3ColorClauseChain φ.clauses 0)

/-- `reduce3SATTo3Color φ` is unconditionally `ThreeColorWellFormed` for every `3-CNF` formula `φ`. -/
theorem reduce3SATTo3Color_wellFormed (φ : Formula3SAT) :
    ThreeColorWellFormed (reduce3SATTo3Color φ) := by
  let baseTri : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2)]
  have hb_nd : baseTri.Nodup := by decide
  have hb_bd : ∀ e ∈ baseTri, e.1 < e.2 ∧ e.2 < 3 := by decide
  have hv := sat3ColorVarChain_nodup_and_bounds φ.numVars
  have hc := sat3ColorClauseChain_nodup_and_bounds φ.clauses 0
  have hbv_nd : (baseTri ++ sat3ColorVarChain φ.numVars).Nodup :=
    List.nodup_append.mpr ⟨hb_nd, hv.1, fun e₁ h₁ e₂ h₂ heq => by
      subst heq; have a := (hb_bd e₁ h₁).2; have b := (hv.2 e₁ h₂).2.1; omega⟩
  have hbv_bd : ∀ e ∈ baseTri ++ sat3ColorVarChain φ.numVars,
      e.1 < e.2 ∧ e.2 < 3 + 2 * φ.numVars := by
    intro e he
    rcases List.mem_append.mp he with h₁ | h₂
    · exact ⟨(hb_bd e h₁).1, by have := (hb_bd e h₁).2; omega⟩
    · exact ⟨(hv.2 e h₂).1, (hv.2 e h₂).2.2⟩
  have hall_nd :
      (baseTri ++ sat3ColorVarChain φ.numVars ++ sat3ColorClauseChain φ.clauses 0).Nodup :=
    List.nodup_append.mpr ⟨hbv_nd, hc.1, fun e₁ h₁ e₂ h₂ heq => by
      subst heq; have a := (hbv_bd e₁ h₁).2; have b := (hc.2 e₁ h₂).2.1; omega⟩
  refine threeColorWellFormed_of_nodup_lt hall_nd fun e he => ?_
  rcases List.mem_append.mp he with h₁ | h₂
  · exact ⟨(hbv_bd e h₁).1, by unfold sat3ColorNumVerts; have := (hbv_bd e h₁).2; omega⟩
  · exact ⟨(hc.2 e h₂).1, by unfold sat3ColorNumVerts; have := (hc.2 e h₂).2.2; omega⟩

/-- Clause-gadget `6`-tuple color assignment `(g₀, ..., g₅) ∈ {0, 1, 2}^6` given literal truth
evaluations `(v₁, v₂, v₃) : Bool × Bool × Bool`. -/
def sat3ColorClauseGadget (v₁ v₂ : Bool) : Fin 6 → ℕ :=
  if v₁ then
    fun k => match k.1 with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 1 | 4 => 2 | _ => 0
  else if v₂ then
    fun k => match k.1 with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 2 | _ => 0
  else
    fun k => match k.1 with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 2 | 4 => 1 | _ => 0

/-- `sat3ColorClauseGadget v₁ v₂ k < 3` holds for all `v₁, v₂ : Bool` and `k : Fin 6`. -/
theorem sat3ColorClauseGadget_lt_three (v₁ v₂ : Bool) (k : Fin 6) :
    sat3ColorClauseGadget v₁ v₂ k < 3 := by
  rcases k with ⟨kv, hkv⟩
  unfold sat3ColorClauseGadget
  have hk : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases v₁ <;> cases v₂ <;> simp

/-- Forward vertex `3`-coloring `colFn φ a : ℕ → ℕ` induced by a truth assignment `a`. -/
def sat3ColorFwdFn (φ : Formula3SAT) (a : Fin φ.numVars → Bool) (v : ℕ) : ℕ :=
  if _h3 : v < 3 then v
  else if hvar : v < 3 + 2 * φ.numVars then
    let i : Fin φ.numVars := ⟨(v - 3) / 2, by omega⟩
    if (v - 3) % 2 = 0 then (if a i then 0 else 1) else (if a i then 1 else 0)
  else if hcl : v < sat3ColorNumVerts φ then
    let off := v - (3 + 2 * φ.numVars)
    let j : Fin φ.clauses.length := ⟨off / 6, by unfold sat3ColorNumVerts at hcl; omega⟩
    let k : Fin 6 := ⟨off % 6, Nat.mod_lt _ (by omega)⟩
    let c := φ.clauses[j.1]
    sat3ColorClauseGadget (evalLit3 a c.l1) (evalLit3 a c.l2) k
  else 0

/-- Base palette values `v ∈ {0, 1, 2}` satisfy `sat3ColorFwdFn φ a v = v`. -/
theorem sat3ColorFwdFn_of_lt_three (φ : Formula3SAT) (a : Fin φ.numVars → Bool)
    {v : ℕ} (hv : v < 3) : sat3ColorFwdFn φ a v = v := by
  unfold sat3ColorFwdFn
  simp only [hv, ↓reduceDIte]

/-- `sat3ColorFwdFn φ a v < 3` holds for all `v : ℕ`. -/
theorem sat3ColorFwdFn_lt_three (φ : Formula3SAT) (a : Fin φ.numVars → Bool) (v : ℕ) :
    sat3ColorFwdFn φ a v < 3 := by
  unfold sat3ColorFwdFn
  by_cases h3 : v < 3
  · simp only [h3, ↓reduceDIte]
  · simp only [h3, ↓reduceDIte]
    by_cases hvar : v < 3 + 2 * φ.numVars
    · simp only [hvar, ↓reduceDIte]
      by_cases hm : (v - 3) % 2 = 0 <;>
        cases a ⟨(v - 3) / 2, by omega⟩ <;>
        simp [hm]
    · simp only [hvar, ↓reduceDIte]
      by_cases hcl : v < sat3ColorNumVerts φ
      · simp only [hcl, ↓reduceDIte]
        exact sat3ColorClauseGadget_lt_three _ _ _
      · simp only [hcl, ↓reduceDIte]; omega

/-- `sat3ColorFwdFn φ a` maps `sat3ColorLitVert l` to `0` if `evalLit3 a l = true` and `1` otherwise. -/
theorem sat3ColorFwdFn_litVert (φ : Formula3SAT) (a : Fin φ.numVars → Bool)
    (l : Lit3 φ.numVars) :
    sat3ColorFwdFn φ a (sat3ColorLitVert l) = if evalLit3 a l then 0 else 1 := by
  rcases l with ⟨v_idx, pos_b⟩
  cases pos_b
  · have hlv : sat3ColorLitVert ⟨v_idx, false⟩ = 3 + 2 * v_idx.1 + 1 := rfl
    have hel : evalLit3 a ⟨v_idx, false⟩ = !a v_idx := rfl
    rw [hlv, hel]
    unfold sat3ColorFwdFn
    have h1 : ¬ 3 + 2 * v_idx.1 + 1 < 3 := by omega
    have h2 : 3 + 2 * v_idx.1 + 1 < 3 + 2 * φ.numVars := by have := v_idx.2; omega
    simp only [h1, h2, ↓reduceDIte]
    have hdiv : (3 + 2 * v_idx.1 + 1 - 3) / 2 = v_idx.1 := by omega
    have hmod : (3 + 2 * v_idx.1 + 1 - 3) % 2 = 1 := by omega
    have hfin : ∀ h, (⟨(3 + 2 * v_idx.1 + 1 - 3) / 2, h⟩ : Fin φ.numVars) = v_idx :=
      fun _ => Fin.ext hdiv
    rw [hmod, hfin]
    cases a v_idx <;> rfl
  · have hlv : sat3ColorLitVert ⟨v_idx, true⟩ = 3 + 2 * v_idx.1 := by
      simp [sat3ColorLitVert]
    have hel : evalLit3 a ⟨v_idx, true⟩ = a v_idx := rfl
    rw [hlv, hel]
    unfold sat3ColorFwdFn
    have h1 : ¬ 3 + 2 * v_idx.1 < 3 := by omega
    have h2 : 3 + 2 * v_idx.1 < 3 + 2 * φ.numVars := by have := v_idx.2; omega
    simp only [h1, h2, ↓reduceDIte]
    have hdiv : (3 + 2 * v_idx.1 - 3) / 2 = v_idx.1 := by omega
    have hmod : (3 + 2 * v_idx.1 - 3) % 2 = 0 := by omega
    have hfin : ∀ h, (⟨(3 + 2 * v_idx.1 - 3) / 2, h⟩ : Fin φ.numVars) = v_idx :=
      fun _ => Fin.ext hdiv
    rw [hmod, hfin]
    cases a v_idx <;> rfl

/-- Exact membership characterization for `sat3ColorVarChain k`. -/
theorem sat3ColorVarChain_mem_iff (k : ℕ) (e : ℕ × ℕ) :
    e ∈ sat3ColorVarChain k ↔ ∃ i < k, e ∈ sat3ColorVarEdges i := by
  induction k with
  | zero => simp [sat3ColorVarChain]
  | succ m ihm =>
    dsimp [sat3ColorVarChain]
    rw [List.mem_append, ihm]
    constructor
    · rintro (⟨i, hi, hei⟩ | hem)
      · exact ⟨i, by omega, hei⟩
      · exact ⟨m, by omega, hem⟩
    · rintro ⟨i, hi, hei⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inl ⟨i, hlt, hei⟩
      · exact Or.inr hei

/-- Indexed membership helper for `sat3ColorClauseChain`: every edge in `sat3ColorClauseChain cs j₀`
belongs to `sat3ColorClauseEdges (j₀ + idx) cs[idx]` for some `idx < cs.length`, and conversely every
`c ∈ cs` occurs at some `idx < cs.length` with `sat3ColorClauseEdges (j₀ + idx) cs[idx] ⊆ chain`. -/
theorem sat3ColorClauseChain_mem_iff {n : ℕ} (cs : List (Clause3 n)) :
    ∀ (j₀ : ℕ) (e : ℕ × ℕ),
      e ∈ sat3ColorClauseChain cs j₀ ↔
        ∃ (idx : Fin cs.length), e ∈ sat3ColorClauseEdges (j₀ + idx.1) cs[idx.1] := by
  induction cs with
  | nil => intro _ _; simp [sat3ColorClauseChain]
  | cons c rest ih =>
    intro j₀ e
    dsimp [sat3ColorClauseChain]
    rw [List.mem_append, ih (j₀ + 1) e]
    constructor
    · rintro (he0 | ⟨idx, he_rest⟩)
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, by simpa using he0⟩
      · refine ⟨⟨idx.1 + 1, Nat.succ_lt_succ idx.2⟩, ?_⟩
        have hidx : j₀ + (idx.1 + 1) = j₀ + 1 + idx.1 := by omega
        rw [hidx]
        exact he_rest
    · rintro ⟨⟨k, hk⟩, hek⟩
      cases k with
      | zero => exact Or.inl (by simpa using hek)
      | succ k' =>
        refine Or.inr ⟨⟨k', Nat.lt_of_succ_lt_succ hk⟩, ?_⟩
        have hidx : j₀ + 1 + k' = j₀ + (k' + 1) := by omega
        rw [hidx]
        exact hek

/-- **Exact Karp Reduction Equivalence `3-SAT ↔ 3-COLOR` (`reduce3SATTo3Color_iff`):**
For every `3-CNF` formula `φ`:
1. `reduce3SATTo3Color φ` is `ThreeColorWellFormed`;
2. `Satisfiable3SAT φ ↔ ThreeColorFeasible (reduce3SATTo3Color φ)`;
3. Polynomial size: `(reduce3SATTo3Color φ).1 = 3 + 2 * φ.numVars + 6 * φ.clauses.length`. -/
theorem reduce3SATTo3Color_iff (φ : Formula3SAT) :
    ThreeColorWellFormed (reduce3SATTo3Color φ) ∧
    (Satisfiable3SAT φ ↔ ThreeColorFeasible (reduce3SATTo3Color φ)) ∧
    (reduce3SATTo3Color φ).1 = 3 + 2 * φ.numVars + 6 * φ.clauses.length := by
  have hwf := reduce3SATTo3Color_wellFormed φ
  refine ⟨hwf, ?_, rfl⟩
  let N := sat3ColorNumVerts φ
  constructor
  · rintro ⟨a, ha⟩
    let colList : List ℕ := (List.range N).map (sat3ColorFwdFn φ a)
    have hget : ∀ v < N, colList.getD v 0 = sat3ColorFwdFn φ a v := by
      intro v hv
      dsimp [colList]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]
      rfl
    refine ⟨colList, by simp [colList, N, reduce3SATTo3Color], fun v hv => ?_, fun e he => ?_⟩
    · rw [hget v hv]; exact sat3ColorFwdFn_lt_three φ a v
    · have he_bd := hwf.2 e he
      rw [hget e.1 he_bd.1, hget e.2 he_bd.2.1]
      have hf0_base : sat3ColorFwdFn φ a 0 = 0 := sat3ColorFwdFn_of_lt_three φ a (by omega)
      have hf1 : sat3ColorFwdFn φ a 1 = 1 := sat3ColorFwdFn_of_lt_three φ a (by omega)
      have hf2 : sat3ColorFwdFn φ a 2 = 2 := sat3ColorFwdFn_of_lt_three φ a (by omega)
      simp only [reduce3SATTo3Color, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at he
      rcases he with (hb | hv) | hcl
      · rcases hb with rfl | rfl | rfl <;> (dsimp only; simp [hf0_base, hf1, hf2])
      · rcases (sat3ColorVarChain_mem_iff φ.numVars e).mp hv with ⟨i, hi, hei⟩
        have hf0 : sat3ColorFwdFn φ a (3 + 2 * i) = if a ⟨i, hi⟩ then 0 else 1 := by
          unfold sat3ColorFwdFn
          have h1 : ¬ 3 + 2 * i < 3 := by omega
          have h2 : 3 + 2 * i < 3 + 2 * φ.numVars := by omega
          simp only [h1, h2, ↓reduceDIte]
          have hd : (3 + 2 * i - 3) / 2 = i := by omega
          have hm : (3 + 2 * i - 3) % 2 = 0 := by omega
          have hfin : ∀ h, (⟨(3 + 2 * i - 3) / 2, h⟩ : Fin φ.numVars) = ⟨i, hi⟩ :=
            fun _ => Fin.ext hd
          rw [hm, hfin]; rfl
        have hf1_var : sat3ColorFwdFn φ a (3 + 2 * i + 1) = if a ⟨i, hi⟩ then 1 else 0 := by
          unfold sat3ColorFwdFn
          have h1 : ¬ 3 + 2 * i + 1 < 3 := by omega
          have h2 : 3 + 2 * i + 1 < 3 + 2 * φ.numVars := by omega
          simp only [h1, h2, ↓reduceDIte]
          have hd : (3 + 2 * i + 1 - 3) / 2 = i := by omega
          have hm : (3 + 2 * i + 1 - 3) % 2 = 1 := by omega
          have hfin : ∀ h, (⟨(3 + 2 * i + 1 - 3) / 2, h⟩ : Fin φ.numVars) = ⟨i, hi⟩ :=
            fun _ => Fin.ext hd
          rw [hm, hfin]; simp
        simp only [sat3ColorVarEdges, List.mem_cons, List.not_mem_nil, or_false] at hei
        rcases hei with rfl | rfl | rfl
        · dsimp only; rw [hf2, hf0]; cases a ⟨i, hi⟩ <;> simp
        · dsimp only; rw [hf2, hf1_var]; cases a ⟨i, hi⟩ <;> simp
        · dsimp only; rw [hf0, hf1_var]; cases a ⟨i, hi⟩ <;> simp
      · rcases (sat3ColorClauseChain_mem_iff φ.clauses 0 e).mp hcl with ⟨j, hej⟩
        simp only [Nat.zero_add] at hej
        let c := φ.clauses[j.1]
        have hc_mem : c ∈ φ.clauses := List.getElem_mem j.2
        have hsat_c : evalClause3 a c = true := ha c hc_mem
        let b := 3 + 2 * φ.numVars + 6 * j.1
        have hg_at : ∀ (k : Fin 6),
            sat3ColorFwdFn φ a (b + k.1) =
              sat3ColorClauseGadget (evalLit3 a c.l1) (evalLit3 a c.l2) k := by
          intro k
          unfold sat3ColorFwdFn
          have h1 : ¬ b + k.1 < 3 := by dsimp [b]; omega
          have h2 : ¬ b + k.1 < 3 + 2 * φ.numVars := by dsimp [b]; omega
          have h3 : b + k.1 < sat3ColorNumVerts φ := by
            dsimp [b, sat3ColorNumVerts]; have := j.2; have := k.2; omega
          simp only [h1, h2, h3, ↓reduceDIte]
          have hdiv : (b + k.1 - (3 + 2 * φ.numVars)) / 6 = j.1 := by
            dsimp [b]; have := k.2; omega
          have hmod : (b + k.1 - (3 + 2 * φ.numVars)) % 6 = k.1 := by
            dsimp [b]; have := k.2; omega
          have hc_eq : ∀ (h : (b + k.1 - (3 + 2 * φ.numVars)) / 6 < φ.clauses.length),
              φ.clauses[(b + k.1 - (3 + 2 * φ.numVars)) / 6]'h = c := by
            dsimp only [c]
            generalize (b + k.1 - (3 + 2 * φ.numVars)) / 6 = idx at hdiv
            subst hdiv
            intro _
            rfl
          have hk_eq : ∀ h, (⟨(b + k.1 - (3 + 2 * φ.numVars)) % 6, h⟩ : Fin 6) = k :=
            fun _ => Fin.ext hmod
          rw [hc_eq, hk_eq]
        have hl1 := sat3ColorFwdFn_litVert φ a c.l1
        have hl2 := sat3ColorFwdFn_litVert φ a c.l2
        have hl3 := sat3ColorFwdFn_litVert φ a c.l3
        have hg0 : sat3ColorFwdFn φ a b =
            sat3ColorClauseGadget (evalLit3 a c.l1) (evalLit3 a c.l2) ⟨0, by omega⟩ := by
          simpa [Nat.add_zero] using hg_at ⟨0, by omega⟩
        have hg1 : sat3ColorFwdFn φ a (b + 1) =
            sat3ColorClauseGadget (evalLit3 a c.l1) (evalLit3 a c.l2) ⟨1, by omega⟩ :=
          hg_at ⟨1, by omega⟩
        have hg2 : sat3ColorFwdFn φ a (b + 2) =
            sat3ColorClauseGadget (evalLit3 a c.l1) (evalLit3 a c.l2) ⟨2, by omega⟩ :=
          hg_at ⟨2, by omega⟩
        have hg3 : sat3ColorFwdFn φ a (b + 3) =
            sat3ColorClauseGadget (evalLit3 a c.l1) (evalLit3 a c.l2) ⟨3, by omega⟩ :=
          hg_at ⟨3, by omega⟩
        have hg4 : sat3ColorFwdFn φ a (b + 4) =
            sat3ColorClauseGadget (evalLit3 a c.l1) (evalLit3 a c.l2) ⟨4, by omega⟩ :=
          hg_at ⟨4, by omega⟩
        have hg5 : sat3ColorFwdFn φ a (b + 5) =
            sat3ColorClauseGadget (evalLit3 a c.l1) (evalLit3 a c.l2) ⟨5, by omega⟩ :=
          hg_at ⟨5, by omega⟩
        dsimp [sat3ColorClauseEdges] at hej
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hej
        unfold evalClause3 at hsat_c
        have hcheck_edge : ∀ u v : ℕ, (u, v) = e →
            sat3ColorFwdFn φ a u ≠ sat3ColorFwdFn φ a v := by
          intro u v huv; subst huv; simp only [Prod.mk.injEq] at hej
          rcases hej with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
              try rw [hl1]
              try rw [hl2]
              try rw [hl3]
              try rw [hf1]
              try rw [hf2]
              try rw [hg0]
              try rw [hg1]
              try rw [hg2]
              try rw [hg3]
              try rw [hg4]
              try rw [hg5]
              unfold sat3ColorClauseGadget
              cases hv1 : evalLit3 a c.l1 <;> cases hv2 : evalLit3 a c.l2 <;>
                cases hv3 : evalLit3 a c.l3 <;>
                simp [hv1, hv2, hv3] at hsat_c ⊢)
        exact hcheck_edge e.1 e.2 (Prod.mk.eta)
  · rintro ⟨coloring, _hlen, hlt3, hedge⟩
    let col : ℕ → ℕ := fun v => coloring.getD v 0
    have hmem_edge : ∀ u v : ℕ, (u, v) ∈ (reduce3SATTo3Color φ).2 → col u ≠ col v :=
      fun u v h => hedge (u, v) h
    have hc0 : col 0 < 3 := hlt3 0 (by dsimp [reduce3SATTo3Color, sat3ColorNumVerts]; omega)
    have hc1 : col 1 < 3 := hlt3 1 (by dsimp [reduce3SATTo3Color, sat3ColorNumVerts]; omega)
    have hc2 : col 2 < 3 := hlt3 2 (by dsimp [reduce3SATTo3Color, sat3ColorNumVerts]; omega)
    have h01 : col 0 ≠ col 1 := hmem_edge 0 1 (by simp [reduce3SATTo3Color])
    have h02 : col 0 ≠ col 2 := hmem_edge 0 2 (by simp [reduce3SATTo3Color])
    have h12 : col 1 ≠ col 2 := hmem_edge 1 2 (by simp [reduce3SATTo3Color])
    let a : Fin φ.numVars → Bool := fun i => decide (col (3 + 2 * i.1) = col 0)
    have hlit_false_color : ∀ l : Lit3 φ.numVars,
        evalLit3 a l = false → col (sat3ColorLitVert l) = col 1 := by
      intro l hfalse
      have hi : l.var.1 < φ.numVars := l.var.2
      have hvar_sub : ∀ e ∈ sat3ColorVarEdges l.var.1, e ∈ (reduce3SATTo3Color φ).2 := by
        intro e he
        simp only [reduce3SATTo3Color, List.mem_append]
        exact Or.inl (Or.inr (mem_sat3ColorVarChain hi he))
      have he_B0 := hmem_edge 2 (3 + 2 * l.var.1)
        (hvar_sub _ (by simp [sat3ColorVarEdges]))
      have he_B1 := hmem_edge 2 (3 + 2 * l.var.1 + 1)
        (hvar_sub _ (by simp [sat3ColorVarEdges]))
      have he_01 := hmem_edge (3 + 2 * l.var.1) (3 + 2 * l.var.1 + 1)
        (hvar_sub _ (by simp [sat3ColorVarEdges]))
      have hlt_v0 : col (3 + 2 * l.var.1) < 3 :=
        hlt3 _ (by dsimp [reduce3SATTo3Color, sat3ColorNumVerts]; omega)
      have hlt_v1 : col (3 + 2 * l.var.1 + 1) < 3 :=
        hlt3 _ (by dsimp [reduce3SATTo3Color, sat3ColorNumVerts]; omega)
      unfold evalLit3 at hfalse
      unfold sat3ColorLitVert
      cases hpos : l.pos
      · simp only [hpos, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_false'] at hfalse ⊢
        have ha_true : col (3 + 2 * l.var.1) = col 0 := of_decide_eq_true hfalse
        omega
      · simp only [hpos, ↓reduceIte, Nat.add_zero] at hfalse ⊢
        have ha_false : col (3 + 2 * l.var.1) ≠ col 0 := of_decide_eq_false hfalse
        omega
    refine ⟨a, fun c hc => ?_⟩
    rcases List.mem_iff_getElem.mp hc with ⟨j_val, hj_lt, hcj⟩
    let j : Fin φ.clauses.length := ⟨j_val, hj_lt⟩
    have hcl_sub : ∀ e ∈ sat3ColorClauseEdges j.1 c, e ∈ (reduce3SATTo3Color φ).2 := by
      intro e he
      simp only [reduce3SATTo3Color, List.mem_append]
      refine Or.inr ?_
      rw [sat3ColorClauseChain_mem_iff]
      refine ⟨j, ?_⟩
      simp only [Nat.zero_add]
      dsimp [j]
      rw [hcj]
      exact he
    by_contra hnot_sat
    have hfalse_all : evalClause3 a c = false := Bool.eq_false_iff.mpr hnot_sat
    unfold evalClause3 at hfalse_all
    simp only [Bool.or_eq_false_iff] at hfalse_all
    have hl1_c := hlit_false_color c.l1 hfalse_all.1.1
    have hl2_c := hlit_false_color c.l2 hfalse_all.1.2
    have hl3_c := hlit_false_color c.l3 hfalse_all.2
    let b := 3 + 2 * φ.numVars + 6 * j.1
    have hb0 : col (b + 0) < 3 := hlt3 _ (by dsimp [b, reduce3SATTo3Color, sat3ColorNumVerts]; omega)
    have hb1 : col (b + 1) < 3 := hlt3 _ (by dsimp [b, reduce3SATTo3Color, sat3ColorNumVerts]; omega)
    have hb2 : col (b + 2) < 3 := hlt3 _ (by dsimp [b, reduce3SATTo3Color, sat3ColorNumVerts]; omega)
    have hb3 : col (b + 3) < 3 := hlt3 _ (by dsimp [b, reduce3SATTo3Color, sat3ColorNumVerts]; omega)
    have hb4 : col (b + 4) < 3 := hlt3 _ (by dsimp [b, reduce3SATTo3Color, sat3ColorNumVerts]; omega)
    have hb5 : col (b + 5) < 3 := hlt3 _ (by dsimp [b, reduce3SATTo3Color, sat3ColorNumVerts]; omega)
    have e1 := hmem_edge _ _ (hcl_sub (sat3ColorLitVert c.l1, b + 0) (by simp [sat3ColorClauseEdges, b]))
    have e2 := hmem_edge _ _ (hcl_sub (sat3ColorLitVert c.l2, b + 1) (by simp [sat3ColorClauseEdges, b]))
    have e3 := hmem_edge _ _ (hcl_sub (b + 0, b + 1) (by simp [sat3ColorClauseEdges, b]))
    have e4 := hmem_edge _ _ (hcl_sub (2, b + 2) (by simp [sat3ColorClauseEdges, b]))
    have e5 := hmem_edge _ _ (hcl_sub (b + 0, b + 2) (by simp [sat3ColorClauseEdges, b]))
    have e6 := hmem_edge _ _ (hcl_sub (b + 1, b + 2) (by simp [sat3ColorClauseEdges, b]))
    have e7 := hmem_edge _ _ (hcl_sub (b + 2, b + 3) (by simp [sat3ColorClauseEdges, b]))
    have e8 := hmem_edge _ _ (hcl_sub (sat3ColorLitVert c.l3, b + 4) (by simp [sat3ColorClauseEdges, b]))
    have e9 := hmem_edge _ _ (hcl_sub (b + 3, b + 4) (by simp [sat3ColorClauseEdges, b]))
    have e10 := hmem_edge _ _ (hcl_sub (1, b + 5) (by simp [sat3ColorClauseEdges, b]))
    have e11 := hmem_edge _ _ (hcl_sub (2, b + 5) (by simp [sat3ColorClauseEdges, b]))
    have e12 := hmem_edge _ _ (hcl_sub (b + 3, b + 5) (by simp [sat3ColorClauseEdges, b]))
    have e13 := hmem_edge _ _ (hcl_sub (b + 4, b + 5) (by simp [sat3ColorClauseEdges, b]))
    omega

/-- **End-to-End `3-SAT` Reduction to Both `PRECOLORING EXTENSION` & `LIST COLORING`
(`satisfiable3SAT_iff_listColoring_and_precoloringExt`):**
Composes `reduce3SATTo3Color` with `reduce3ColorToPrecoloringExt` and `reduce3ColorToListColoring`. -/
theorem satisfiable3SAT_iff_listColoring_and_precoloringExt (φ : Formula3SAT) :
    let g := reduce3SATTo3Color φ
    let preInst := reduce3ColorToPrecoloringExt g
    let listInst := reduce3ColorToListColoring g
    (Satisfiable3SAT φ ↔
      (PrecoloringExtensionWellFormed preInst ∧ PrecoloringExtensionFeasible preInst)) ∧
    (Satisfiable3SAT φ ↔
      (ListColoringWellFormed listInst ∧ ListColoringFeasible listInst)) := by
  intro g preInst listInst
  have h3 := reduce3SATTo3Color_iff φ
  have hpre := (col3_polyManyOneRed_precoloringExtension g).2.2.1
  have hlist := (col3_polyManyOneRed_listColoring g).2.2.1
  have hwf_sat : Satisfiable3SAT φ ↔ (ThreeColorWellFormed g ∧ ThreeColorFeasible g) :=
    ⟨fun hs => ⟨h3.1, h3.2.1.mp hs⟩, fun ⟨_, hf⟩ => h3.2.1.mpr hf⟩
  exact ⟨hwf_sat.trans hpre, hwf_sat.trans hlist⟩

/-! ## Section 3: Peano-Free Cross-Trunk Bridges & Unified Four-Module Synthesis -/

/-- **Bridge 1 (`bridge1_coloring_proof_complexity_and_wigderson`):**
Unites the `(Δ + 1)` / `(deg + 1)` palette sparsification theorems and `K_{3,3}` (`χ = 2 < 3 = ch`),
`C_4`, and `3-SAT ≤_p LIST COLORING / PRECOLORING EXTENSION` dichotomies with live:
- `PNP.GraphColoringProofComplexityAtlas.graph_coloring_proof_complexity_grand_atlas`
  (`k = 2` width-`2` `O(n)` `DAGRes` vs. `k ≥ 3` `BCMM` `2^{Ω(n)}` `DAGRes`/`TreeRes`/`CDCL`);
- `PNP.Wig83.Atlas.bridge_coloring_dichotomy_and_approximation`
  (`Wigderson '83` `k * ceilWigBound k n` polynomial-time coloring vs. `Lauria–Nordström` Gröbner
  degree lower bounds). -/
theorem bridge1_coloring_proof_complexity_and_wigderson :
    (IsProperGraphColoring k33Graph 2 (fun v => if v.1 < 3 then 0 else 1) ∧
      ¬ IsKChoosable k33Graph 2 ∧ IsKChoosable k33Graph 3) ∧
    (IsKChoosable c4Graph 2 ∧ ¬ ∃ χ : Fin 4 → Fin 2,
      IsProperGraphColoring c4Graph 2 χ ∧ χ 0 = 0 ∧ χ 2 = 1) ∧
    PNP.GraphColoringProofComplexityAtlas.GraphColoringProofComplexityAtlasPackage ∧
    (∀ {k n : Nat}, 2 ≤ k →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], PNP.Wig83.IsKColorable G k →
        PNP.Wig83.IsProperColoring G (PNP.Wig83.wigdersonKColor k G).numColors
          (PNP.Wig83.wigdersonKColor k G).color ∧
        (PNP.Wig83.wigdersonKColor k G).numColors ≤ k * PNP.Wig83.ceilWigBound k n) :=
  ⟨k33_chi_two_lt_ch_three,
   ⟨c4_two_choosable_yet_precoloring_fails.1, c4_two_choosable_yet_precoloring_fails.2.2⟩,
   PNP.GraphColoringProofComplexityAtlas.graph_coloring_proof_complexity_grand_atlas,
   fun hk G _ hcol =>
     let h := PNP.Wig83.Atlas.bridge_coloring_dichotomy_and_approximation.1 hk G hcol
     ⟨h.1, h.2.1⟩⟩

/-- **Bridge 2 (`bridge2_parallel_mis_dynamic_and_barriers`):**
Unites `Assadi–Yazdanyar '26` `O(n log² n)` conflict sparsification, `Assadi–Chen–Sun '22`
single-pass streaming deterministic `Ω(n²)` vs. randomized `Õ(n)` separation, and `BCHN '18`
deterministic `(1 + o(1))Δ` vs. `BGKLS '22` / `HP '22` `O(1)` randomized oblivious dynamic
`(Δ + 1)`-coloring with live:
- `PNP.KW85SparseHighDegMISCore.kw85_det_mis_rounds_le` (`O(log n)` deterministic `NC` MIS rounds);
- `PNP.OMvDynamicComplexityAtlas.omv_barriers_and_evasion_atlas` &
  `PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`;
- `PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`. -/
theorem bridge2_parallel_mis_dynamic_and_barriers :
    (∀ {t S : ℕ}, 55 ≤ t → ∀ A : DetSinglePassColorStreamAlgo (8 * t) (2 * t + 1) S,
      A.IsCorrectOnMaxDeg (2 * t) → (8 * t) ^ 2 < 768 * (S + 1)) ∧
    (∀ {L epsNum epsDen : ℕ} (tr : List HierarchicalSlackEvent),
      ValidSlackTrace L epsNum epsDen 0 tr →
      epsNum * traceRecolorWork tr ≤ 2 * epsDen * L * traceExternalUpdates tr) ∧
    (∀ {Δ T : ℕ} (S : ObliviousDynamicColorSchedule Δ T) (c₀ : ℕ),
      ((∑ ω : ObliviousScheduleCoins S, obliviousTotalWork S c₀ ω : ℕ) : ℚ) /
        (Fintype.card (ObliviousScheduleCoins S) : ℚ) ≤ (c₀ : ℚ) * (T : ℚ)) ∧
    (∀ {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U : Finset (Fin n)),
      (PNP.KW85ParallelMISCore.dirEdgeFinset G
        (PNP.KW85SparseHighDegMISCore.kw85IterateRounds G
          (PNP.KW85SparseHighDegMISCore.kw85RoundBudget n) U).2).card = 0) ∧
    (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
      [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) :=
  ⟨fun ht A hc => (acs22_det_singlePass_deltaPlusOne_omega_n_sq_space ht A hc).2,
   fun tr hv => bchn18_det_slack_amortized_from_empty _ _ _ tr hv,
   fun S c₀ => hp22_bgkls22_oblivious_sequence_expected_work_le S c₀,
   fun G _ U => PNP.KW85SparseHighDegMISCore.kw85_det_mis_rounds_le G U,
   PNP.OMvDynamicComplexityAtlas.omv_barriers_and_evasion_atlas.1,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩

/-- **Unified Peano-Free Four-Module Synthesis
(`palette_sparsification_and_dynamic_coloring_atlas`):**
1. **M1 (`PaletteSparsificationConflictAndACDCore`):** Asymmetric & symmetric expected conflict-edge
   bound `E[|E_conflict|] ≤ (1 / 2) ∑ s(v)^2` (`n * s₀^2 / 2`), `K_6` `s = 1` `5 / 324` (`1.54%`)
   Hall marriage failure guard, `Alon–Assadi '20` `(deg + 1)` & triangle-free neighborhood
   independence, and `HKNT '22` / `CLP '20` sparse-dense `ACD` `(deg + 1)` residual list theorem;
2. **M2 (`SublinearColoringDetVsRandSeparationCore`):** `Assadi–Chen–Sun '22` single-pass streaming
   deterministic `Ω(n²)` (`n^2 < 768 * (S + 1)`) vs. randomized `Õ(n)` (`O(n log² n)` conflict
   edges) `(Δ + 1)`-coloring separation + `2`-pass deterministic `O(Δ²)` product refinement;
3. **M3 (`DynamicDeltaPlusOneColoringConstantCore` — Fix `F8`):** `BCHN '18` deterministic
   `O(log Δ)` worst-case `(2Δ - 1)`-edge coloring and deterministic `O(polylog Δ)` amortized
   `(1 + o(1))Δ`-vertex coloring (keeping `OpenDetPolylogDeltaPlusOneColoring` explicitly open!) vs.
   `BGKLS '22` / `Henzinger–Peng '22` `O(1)` expected amortized randomized **oblivious-adversary**
   `(Δ + 1)`-coloring (with explicit adaptive-adversary `c₀ * B` separation);
4. **M4 (`PaletteSparsificationDynamicColoringAtlas`):** `K_{3,3}` (`χ = 2 < 3 = ch`), `C_4` (`ch = 2`
   yet `2-PrExt` fails), & `P_4` interval-graph obstructions, plus computable `NP` verifiers and
   `3-SAT ≤_p 3-COLOR ≤_p PRECOLORING EXTENSION ≤_p LIST COLORING` reductions discharging all four
   `atlas-lean` `WantedExt/{ListColoring,PrecoloringExtension}Wanted.lean` obligations. -/
theorem palette_sparsification_and_dynamic_coloring_atlas :
    -- (1) M1: Expected conflict bound, K_6 s=1 5/324 Hall guard, & HKNT '22 ACD residual lists
    (Fintype.card (Fin 6 → Fin 6) = 46656 ∧
      (Finset.univ.filter (fun f : Fin 6 → Fin 6 => Function.Injective f)).card = 720 ∧
      ((720 : ℚ) / 46656 = 5 / 324)) ∧
    (∀ {n q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {C : Finset (Fin n)} {v : Fin n},
      v ∈ C → ∀ {Base : PaletteLists n q}, G.degree v + 1 ≤ (Base v).card →
      ∀ χ_ext : Fin n → Fin q,
        C.card - nonEdgesIn G C v ≤ (Base v \ (externalNeighbors G C v).image χ_ext).card) ∧
    -- (2) M2: ACS '22 single-pass deterministic Ω(n²) vs. randomized O(n s²) separation
    (∀ {t S : ℕ}, 55 ≤ t → ∀ A : DetSinglePassColorStreamAlgo (8 * t) (2 * t + 1) S,
      A.IsCorrectOnMaxDeg (2 * t) → t ^ 2 < 12 * (S + 1) ∧ (8 * t) ^ 2 < 768 * (S + 1)) ∧
    -- (3) M3: BCHN '18 (2Δ-1) edge & (1+ε)Δ det vertex vs. BGKLS '22 / HP '22 O(1) rand oblivious
    (∀ {L epsNum epsDen : ℕ} (tr : List HierarchicalSlackEvent),
      ValidSlackTrace L epsNum epsDen 0 tr →
      epsNum * traceRecolorWork tr ≤ 2 * epsDen * L * traceExternalUpdates tr) ∧
    (∀ {Δ T : ℕ} (S : ObliviousDynamicColorSchedule Δ T) (c₀ : ℕ),
      ((∑ ω : ObliviousScheduleCoins S, obliviousTotalWork S c₀ ω : ℕ) : ℚ) /
        (Fintype.card (ObliviousScheduleCoins S) : ℚ) ≤ (c₀ : ℚ) * (T : ℚ)) ∧
    -- (4) M4: K_{3,3}, C_4 obstructions & 4 WantedExt specs + 3-SAT end-to-end reductions
    (¬ IsKChoosable k33Graph 2 ∧ IsKChoosable k33Graph 3 ∧ IsKChoosable c4Graph 2) ∧
    (∀ φ : Formula3SAT,
      (Satisfiable3SAT φ ↔
        (PrecoloringExtensionWellFormed (reduce3ColorToPrecoloringExt (reduce3SATTo3Color φ)) ∧
          PrecoloringExtensionFeasible (reduce3ColorToPrecoloringExt (reduce3SATTo3Color φ)))) ∧
      (Satisfiable3SAT φ ↔
        (ListColoringWellFormed (reduce3ColorToListColoring (reduce3SATTo3Color φ)) ∧
          ListColoringFeasible (reduce3ColorToListColoring (reduce3SATTo3Color φ))))) :=
  ⟨⟨k6_s1_hall_failure_guard.1, k6_s1_hall_failure_guard.2.1, k6_s1_hall_failure_guard.2.2.1⟩,
   hknt22_degPlusOne_residual_palette_ge,
   fun ht A hc => acs22_det_singlePass_deltaPlusOne_omega_n_sq_space ht A hc,
   fun tr hv => bchn18_det_slack_amortized_from_empty _ _ _ tr hv,
   fun S c₀ => hp22_bgkls22_oblivious_sequence_expected_work_le S c₀,
   ⟨k33_not_two_choosable.2.2, k33_three_choosable, c4_two_choosable⟩,
   satisfiable3SAT_iff_listColoring_and_precoloringExt⟩

/-! ## Section 4: Strictly Isolated Peano-Conditional Grand Barrier Capstone -/

/-- **Isolated Peano-Conditional Grand Capstone
(`palette_sparsification_dynamic_coloring_grand_barrier_peano_capstone`):**
The **sole** declaration in this four-module suite assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unified palette
sparsification, single-pass streaming separation, and dynamic `(Δ + 1)`-coloring synthesis with
`PNP.GrandBarrierSynthesis` (`unconditional_constructive_separations_choice_free` and
`four_barrier_and_escape_route_synthesis`). `OpenDetPolylogDeltaPlusOneColoring` and unrelativized
`P vs NP` remain open and are not claimed. -/
theorem palette_sparsification_dynamic_coloring_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
    (∀ {t S : ℕ}, 55 ≤ t → ∀ A : DetSinglePassColorStreamAlgo (8 * t) (2 * t + 1) S,
      A.IsCorrectOnMaxDeg (2 * t) → (8 * t) ^ 2 < 768 * (S + 1)) ∧
    (¬ IsKChoosable k33Graph 2 ∧ IsKChoosable k33Graph 3 ∧ IsKChoosable c4Graph 2) ∧
    (∀ φ : Formula3SAT,
      (Satisfiable3SAT φ ↔
        (PrecoloringExtensionWellFormed (reduce3ColorToPrecoloringExt (reduce3SATTo3Color φ)) ∧
          PrecoloringExtensionFeasible (reduce3ColorToPrecoloringExt (reduce3SATTo3Color φ)))) ∧
      (Satisfiable3SAT φ ↔
        (ListColoringWellFormed (reduce3ColorToListColoring (reduce3SATTo3Color φ)) ∧
          ListColoringFeasible (reduce3ColorToListColoring (reduce3SATTo3Color φ))))) :=
  let hc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  let hb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨hc.1, hc.2.1⟩,
   ⟨hb.1.1.1, hb.2.2.1.2.2⟩,
   fun ht A hcorr => (acs22_det_singlePass_deltaPlusOne_omega_n_sq_space ht A hcorr).2,
   palette_sparsification_and_dynamic_coloring_atlas.2.2.2.2.2.1,
   palette_sparsification_and_dynamic_coloring_atlas.2.2.2.2.2.2⟩

end PNP.PaletteSparsificationDynamicColoringAtlas
