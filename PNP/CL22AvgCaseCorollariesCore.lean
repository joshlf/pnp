/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.CL22NechiporukAvgCaseCore
import PNP.GR20ComparatorCircuitLowerBoundsCore
import PNP.GR20NechiporukLowerBoundsAndModelsCore
import PNP.Hastad98FormulaShrinkCore

/-!
# Cavalar–Lu (2022) Average-Case Lower Bounds for Comparator Circuits, Branching Programs, & Formulas

This module derives the concrete model-specific average-case lower bounds of Bruno P. Cavalar and
Zhenjian Lu, *Algorithms and Lower Bounds for Comparator Circuits from Shrinkage* (ITCS 2022,
LIPIcs vol. 215, pp. 34:1–34:22, `https://doi.org/10.4230/LIPIcs.ITCS.2022.34`; Algorithmica 85
(2023), pp. 2441–2465, `https://doi.org/10.1007/s00453-022-01091-y`), directly from the
Kolmogorov-free `Theorem 12` proved in `PNP.CL22NechiporukAvgCaseCore`:

1. **Comparator Circuits (`Theorem 11`, `Theorem 1`, & Live `CompCircuit` Bridge):**
   - `cl22_theorem11_comp_wire_avg_lb`: for every `4 ≤ k ≤ n / 3`, exact-`k` disjoint block family
     `F`, and `SeqCompCircuit (2 * n) ℓ` with `64 * ℓ ^ 2 * k ^ 2 * Nat.clog 2 n ≤ n ^ 3` (i.e.,
     `ℓ ≤ n^{1.5} / (8 * k * √(log n))`), the average-case correlation with `cl22AndreevFn n k hk F`
     is at most `1 / 2 + n / 2 ^ (k / 16) + 1 / 2 ^ (n / 8)`.
   - `cl22_theorem1_comp_gate_avg_lb`: gate-size corollary (`64 * (s + 1) ^ 2 * k ^ 2 * Nat.clog 2 n
     ≤ n ^ 3`) via `GR20ComparatorCircuitLowerBoundsCore.exists_connected_equiv_circuit`.
   - `cl22_compCircuit_avg_lb`: live `ComparatorCircuitValueRobustnessCore.CompCircuit` bridge via
     `compCircuitToSeq`.
2. **Deterministic Branching Programs (`Section 4`):**
   - `cl22_section4_detBP_avg_lb`: external-node shortcutting compresses any `DetBP (2 * n) S`
     restricted to a light block `S_{i*}` (`s₀` internal nodes) into a canonical reduced branching
     program indexed by `(start, next0, next1) ∈ Fin (s₀ + 2)^(2 * s₀ + 1)`, yielding the exact
     `32 * S * k * Nat.clog 2 n ≤ n ^ 2` (`S = n² / O(k · log n)`) average-case lower bound.
3. **General `B₂` & De Morgan Formulas (`Section 4`) & `[CL22-E8]` Class-Uniform Gap:**
   - `cl22_e8_class_uniform_formula_dict_impossible`: proves that `CL '22` Section 4's Remark and
     formula bullet — which require a *class-uniform* dictionary `H` (independent of the formula `φ`)
     of size `|H| ≤ 2 ^ (n / 2)` covering all formulas of size `n² / O(k)` — fail for every constant
     `d ≥ 1`: monotone `2`-DNFs on `6` blocks of size `k` force `|H| ≥ Nat.choose (k * (k - 1) / 2) T
     > 2 ^ (n / 2)` because `H` must range over all variable-label assignments.
   - `b2Formula_subfuncSet_card_le`: proves that for any *fixed* `B₂` formula `φ : B2Formula (2 * n)`
     with `s₀` leaf occurrences in block `S`, its negation-closed non-constant subfunction set satisfies
     `card ≤ 2 ^ (3 * s₀ - 1)` (`s₀ ≥ 1`), so the total subfunction count is at most `2 ^ (3 * s₀ + 1)`
     with zero `log k` factor!
   - `cl22_section4_b2Formula_avg_lb` and `cl22_section4_dmFormula_avg_lb`: instantiating our
     circuit-fixed (`x`-independent) `Theorem 12` restores the exact `16 * s * k ≤ n ^ 2`
     (`s = n² / O(k)`) average-case lower bound for arbitrary `B₂` and De Morgan formulas.
-/

set_option autoImplicit false

namespace PNP.CL22AvgCaseCorollariesCore

open PNP.CL22NechiporukAvgCaseCore
open PNP.GR20ComparatorCircuitLowerBoundsCore
open PNP.GR20NechiporukLowerBoundsAndModelsCore
open PNP.Hastad98FormulaShrinkCore
open PNP.ComparatorCircuitValueRobustnessCore (CompCircuit)

/-! ## Section 1: Comparator Circuit Average-Case Lower Bounds (`Theorem 11` & `Theorem 1`) -/

/-- Packs two `n`-bit assignments `(x, y)` into a single `2 * n`-bit assignment (`x` on `[0, n)`,
`y` on `[n, 2 * n)`). -/
def pairAssign {n : Nat} (x y : Fin n → Bool) : Fin (2 * n) → Bool :=
  fun v => if h : v.1 < n then x ⟨v.1, h⟩ else y ⟨v.1 - n, by omega⟩

/-- The `i`-th `y`-block `S_i ⊆ Fin (2 * n)` obtained by shifting `F.block i` by `+ n`. -/
def yBlock {n k : Nat} (F : ExactBlockFamily n k) (i : Fin (n / k)) : Finset (Fin (2 * n)) :=
  Finset.univ.image (fun j : Fin k => (⟨n + (F.coord i j).1, by omega⟩ : Fin (2 * n)))

/-- Distinct `y`-blocks `yBlock F i₁` and `yBlock F i₂` are pairwise disjoint. -/
theorem yBlock_pairwise_disjoint {n k : Nat} (F : ExactBlockFamily n k) :
    Pairwise fun i₁ i₂ : Fin (n / k) => Disjoint (yBlock F i₁) (yBlock F i₂) := by
  intro i₁ i₂ hne
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rcases Finset.mem_image.mp hv₁ with ⟨j₁, _, rfl⟩
  rcases Finset.mem_image.mp hv₂ with ⟨j₂, _, hEq⟩
  have hval := congrArg Fin.val hEq
  dsimp only at hval
  have hcoord : F.coord i₁ j₁ = F.coord i₂ j₂ := Fin.ext (by omega)
  exact hne (congrArg Prod.fst (@F.coord_inj (i₁, j₁) (i₂, j₂) hcoord))

/-- Pigeonhole on `n / k` blocks: for any weight function `μ : Fin (n / k) → Nat` with
`∑ i, μ i ≤ B` and `0 < n / k`, some block `i*` satisfies `μ i* * (n / k) ≤ B`. -/
theorem exists_light_block {m B : Nat} (hm : 0 < m) (μ : Fin m → Nat)
    (hsum : ∑ i : Fin m, μ i ≤ B) :
    ∃ i : Fin m, μ i * m ≤ B := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨iStar, _, hmin⟩ := Finset.exists_min_image Finset.univ μ hne
  refine ⟨iStar, ?_⟩
  calc μ iStar * m
      = ∑ _i : Fin m, μ iStar := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ i : Fin m, μ i := Finset.sum_le_sum fun i _ => hmin i (Finset.mem_univ i)
    _ ≤ B := hsum

-- Translates a wire label mentioning `yBlock F i` into a `WireLabel k` on the block coordinates.
private noncomputable def translateBlockLabel {n k : Nat} (F : ExactBlockFamily n k)
    (i : Fin (n / k)) : WireLabel (2 * n) → WireLabel k
  | .const b => .const b
  | .pos v =>
    if h : ∃ j : Fin k, n + (F.coord i j).1 = v.1 then .pos (Classical.choose h) else .const false
  | .neg v =>
    if h : ∃ j : Fin k, n + (F.coord i j).1 = v.1 then .neg (Classical.choose h) else .const false

/-- Exact evaluation of a translated block label under `z : Fin k → Bool` when `v ∈ yBlock F i`. -/
private theorem translateBlockLabel_eval {n k : Nat} (F : ExactBlockFamily n k)
    (i : Fin (n / k)) (x y : Fin n → Bool) (z : Fin k → Bool) (l : WireLabel (2 * n))
    (hl : wireMentions (yBlock F i) l = true) :
    (translateBlockLabel F i l).eval z = l.eval (pairAssign x (patchBlock F i y z)) := by
  cases l with
  | const b => simp [wireMentions] at hl
  | pos v =>
    simp only [wireMentions, decide_eq_true_eq] at hl
    rcases Finset.mem_image.mp hl with ⟨j, _, rfl⟩
    dsimp only [translateBlockLabel]
    have hex : ∃ j' : Fin k, n + (F.coord i j').1 = n + (F.coord i j).1 := ⟨j, rfl⟩
    rw [dite_eq_left hex]
    have hj' : Classical.choose hex = j := by
      have hspec := Classical.choose_spec hex
      have hcoord : F.coord i (Classical.choose hex) = F.coord i j := Fin.ext (by omega)
      exact congrArg Prod.snd (@F.coord_inj (i, Classical.choose hex) (i, j) hcoord)
    rw [hj']
    dsimp only [WireLabel.eval, pairAssign]
    have hnot : ¬ (n + (F.coord i j).1 < n) := by omega
    rw [dite_eq_right hnot]
    have hsub : (⟨n + (F.coord i j).1 - n, by omega⟩ : Fin n) = F.coord i j :=
      Fin.ext (by dsimp; omega)
    rw [hsub, (patchBlock_spec F i y z).1 j]
  | neg v =>
    simp only [wireMentions, decide_eq_true_eq] at hl
    rcases Finset.mem_image.mp hl with ⟨j, _, rfl⟩
    dsimp only [translateBlockLabel]
    have hex : ∃ j' : Fin k, n + (F.coord i j').1 = n + (F.coord i j).1 := ⟨j, rfl⟩
    rw [dite_eq_left hex]
    have hj' : Classical.choose hex = j := by
      have hspec := Classical.choose_spec hex
      have hcoord : F.coord i (Classical.choose hex) = F.coord i j := Fin.ext (by omega)
      exact congrArg Prod.snd (@F.coord_inj (i, Classical.choose hex) (i, j) hcoord)
    rw [hj']
    dsimp only [WireLabel.eval, pairAssign]
    have hnot : ¬ (n + (F.coord i j).1 < n) := by omega
    rw [dite_eq_right hnot]
    have hsub : (⟨n + (F.coord i j).1 - n, by omega⟩ : Fin n) = F.coord i j :=
      Fin.ext (by dsimp; omega)
    rw [hsub, (patchBlock_spec F i y z).1 j]

/-- For a comparator circuit `C : SeqCompCircuit (2 * n) ℓ` and any block `i : Fin (n / k)`,
every outer-variable restriction `z ↦ C.eval (pairAssign x (patchBlock F i y z))` belongs to a
fixed `k`-variable dictionary `H` of size at most `2 + wi ^ (wi ^ 2)` (or `≤ 2` if `wi = 0`),
where `wi = (blockWires C (yBlock F i)).card`. -/
theorem comp_block_uniform_dict {n k ℓ : Nat} (F : ExactBlockFamily n k)
    (C : SeqCompCircuit (2 * n) ℓ) (i : Fin (n / k)) :
    let wi := (blockWires C (yBlock F i)).card
    ∃ H : Finset ((Fin k → Bool) → Bool),
      H.card ≤ (if wi = 0 then 2 else 2 + wi ^ (wi ^ 2)) ∧
      ∀ x y : Fin n → Bool, (fun z : Fin k → Bool => C.eval (pairAssign x (patchBlock F i y z))) ∈ H := by
  intro wi
  let B := blockWires C (yBlock F i)
  let e : Fin wi ≃o B := B.orderIsoOfFin rfl
  let IS : Fin wi → WireLabel k := fun r => translateBlockLabel F i (C.inits (e r).1)
  let consts : Finset ((Fin k → Bool) → Bool) := {fun _ => false, fun _ => true}
  have hconsts_card : consts.card ≤ 2 := Finset.card_le_two
  have hmem : ∀ x y : Fin n → Bool,
      (fun z : Fin k → Bool => C.eval (pairAssign x (patchBlock F i y z))) ∈ consts ∨
      (∃ _ : 1 ≤ wi,
        (fun z : Fin k → Bool => C.eval (pairAssign x (patchBlock F i y z))) ∈
          computableWithLabeling IS) := by
    intro x y
    -- Build the `k`-variable circuit `Cxy` with wires in `B` translated to `IS` and wires outside `B`
    -- evaluated to constants under `pairAssign x y`.
    let Cxy : SeqCompCircuit k ℓ :=
      { inits := fun v =>
          if wireMentions (yBlock F i) (C.inits v) then translateBlockLabel F i (C.inits v)
          else .const ((C.inits v).eval (pairAssign x y))
        gates := C.gates
        outWire := C.outWire }
    have hCxy_eval : ∀ z : Fin k → Bool,
        Cxy.eval z = C.eval (pairAssign x (patchBlock F i y z)) := by
      intro z
      dsimp only [SeqCompCircuit.eval, SeqCompCircuit.evalVec]
      congr 1
      have hinit : Cxy.initVec z = C.initVec (pairAssign x (patchBlock F i y z)) := by
        funext v
        dsimp only [SeqCompCircuit.initVec, Cxy]
        by_cases hm : wireMentions (yBlock F i) (C.inits v) = true
        · rw [ite_eq_left hm]
          exact translateBlockLabel_eval F i x y z (C.inits v) hm
        · rw [ite_eq_right hm]
          dsimp only [WireLabel.eval]
          cases hl : C.inits v with
          | const b => rfl
          | pos u =>
            have hu : u ∉ yBlock F i := by
              intro hmem; apply hm
              simp only [hl, wireMentions, decide_eq_true_eq]; exact hmem
            dsimp only [WireLabel.eval, pairAssign]
            by_cases hun : u.1 < n
            · rw [dite_eq_left hun, dite_eq_left hun]
            · rw [dite_eq_right hun, dite_eq_right hun]
              have hout : (⟨u.1 - n, by omega⟩ : Fin n) ∉ F.block i := by
                intro hmem; apply hu
                rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
                refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, Fin.ext ?_⟩
                have hjv := congrArg Fin.val hj; dsimp at hjv ⊢; omega
              rw [(patchBlock_spec F i y z).2 _ hout]
          | neg u =>
            have hu : u ∉ yBlock F i := by
              intro hmem; apply hm
              simp only [hl, wireMentions, decide_eq_true_eq]; exact hmem
            dsimp only [WireLabel.eval, pairAssign]
            by_cases hun : u.1 < n
            · rw [dite_eq_left hun, dite_eq_left hun]
            · rw [dite_eq_right hun, dite_eq_right hun]
              have hout : (⟨u.1 - n, by omega⟩ : Fin n) ∉ F.block i := by
                intro hmem; apply hu
                rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
                refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, Fin.ext ?_⟩
                have hjv := congrArg Fin.val hj; dsimp at hjv ⊢; omega
              rw [(patchBlock_spec F i y z).2 _ hout]
      rw [hinit]
    obtain ⟨C', hI', _, hU', hev'⟩ := proposition4_remove_useless_gates Cxy
    have hout_const : ∀ v : Fin ℓ, v ∉ B → (C'.inits v).isConst = true := by
      intro v hv
      rw [hI']
      dsimp only [Cxy]
      have hnotm : ¬ (wireMentions (yBlock F i) (C.inits v) = true) :=
        fun hm => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hm⟩)
      rw [ite_eq_right hnotm]; rfl
    by_cases houtB : C'.outWire ∈ B
    · right
      have hwi_pos : 1 ≤ wi := Finset.card_pos.mpr ⟨C'.outWire, houtB⟩
      refine ⟨hwi_pos, ?_⟩
      obtain ⟨Cproj, hIproj, _, hev_proj⟩ :=
        retain_nonconst_wires_projection C' hU' B hout_const houtB
      simp only [computableWithLabeling, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Cproj, ?_, fun z => (hev_proj z).trans ((hev' z).trans (hCxy_eval z))⟩
      rw [hIproj]
      funext r
      rw [hI']
      dsimp only [Cxy, IS]
      have hm : wireMentions (yBlock F i) (C.inits (e r).1) = true := (Finset.mem_filter.mp (e r).2).2
      rw [ite_eq_left hm]
    · left
      have hc := hout_const C'.outWire houtB
      cases hl : C'.inits C'.outWire with
      | const b =>
        have hconst : (fun z : Fin k → Bool => C.eval (pairAssign x (patchBlock F i y z))) =
            fun _ => b := by
          funext z
          rw [← hCxy_eval z, ← hev' z]
          exact (allGatesUseful_no_const_wire C' hU').2 C'.outWire b hl z
        rw [hconst]
        cases b <;> simp [consts]
      | pos _ => rw [hl] at hc; exact Bool.noConfusion hc
      | neg _ => rw [hl] at hc; exact Bool.noConfusion hc
  by_cases hwi0 : wi = 0
  · refine ⟨consts, by simp [hwi0, hconsts_card], fun x y => ?_⟩
    rcases hmem x y with hc | ⟨hpos, _⟩
    · exact hc
    · omega
  · have hwi1 : 1 ≤ wi := Nat.pos_of_ne_zero hwi0
    refine ⟨consts ∪ computableWithLabeling IS, ?_, fun x y => ?_⟩
    · simp only [hwi0, ↓reduceIte]
      have hl6 := (lemma6_fixed_labeling_count hwi1 IS).2.2
      calc (consts ∪ computableWithLabeling IS).card
          ≤ consts.card + (computableWithLabeling IS).card := Finset.card_union_le _ _
        _ ≤ 2 + wi ^ (wi ^ 2) := Nat.add_le_add hconsts_card hl6
    · rcases hmem x y with hc | ⟨_, hcomp⟩
      · exact Finset.mem_union_left _ hc
      · exact Finset.mem_union_right _ hcomp

/-- **Theorem 11 (`CL '22`, Average-Case Wire Lower Bound for Comparator Circuits):**
for every `4 ≤ k ≤ n / 3`, exact-`k` disjoint block family `F`, and comparator circuit
`C : SeqCompCircuit (2 * n) ℓ` with `64 * ℓ ^ 2 * k ^ 2 * Nat.clog 2 n ≤ n ^ 3`
(equivalently `ℓ ≤ n^{1.5} / (8 * k * √(⌈log₂ n⌉))`), the average-case agreement between `C` and
`cl22AndreevFn n k hk F` over `{0, 1}^n × {0, 1}^n` is at most
`1 / 2 + n / 2 ^ (k / 16) + 1 / 2 ^ (n / 8)`. -/
theorem cl22_theorem11_comp_wire_avg_lb {n k ℓ : Nat} (hk : 4 ≤ k) (h3k : 3 * k ≤ n)
    (F : ExactBlockFamily n k) (C : SeqCompCircuit (2 * n) ℓ)
    (hsize : 64 * ℓ ^ 2 * k ^ 2 * Nat.clog 2 n ≤ n ^ 3) :
    ((agreeCount (fun p : (Fin n → Bool) × (Fin n → Bool) => C.eval (pairAssign p.1 p.2))
        (fun p => cl22AndreevFn n k hk F p.1 p.2) : ℝ) / (2 : ℝ) ^ (2 * n)) ≤
      1 / 2 + (n : ℝ) / (2 : ℝ) ^ (k / 16) + 1 / (2 : ℝ) ^ (n / 8) := by
  have hn12 : 12 ≤ n := by omega
  have hm_pos : 0 < n / k := Nat.div_pos (by omega) (by omega)
  have hsum : ∑ i : Fin (n / k), (blockWires C (yBlock F i)).card ≤ ℓ := by
    have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin (n / k)))
        (fun i => blockWires C (yBlock F i)) := by
      intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      have hm₁ := (Finset.mem_filter.mp hv₁).2
      have hm₂ := (Finset.mem_filter.mp hv₂).2
      cases hl : C.inits v with
      | const _ => simp [hl, wireMentions] at hm₁
      | pos u =>
        simp only [hl, wireMentions, decide_eq_true_eq] at hm₁ hm₂
        exact Finset.disjoint_left.mp (yBlock_pairwise_disjoint F hne) hm₁ hm₂
      | neg u =>
        simp only [hl, wireMentions, decide_eq_true_eq] at hm₁ hm₂
        exact Finset.disjoint_left.mp (yBlock_pairwise_disjoint F hne) hm₁ hm₂
    calc ∑ i : Fin (n / k), (blockWires C (yBlock F i)).card
        = (Finset.univ.biUnion fun i : Fin (n / k) => blockWires C (yBlock F i)).card :=
          (Finset.card_biUnion (fun i _ j _ h => hdisj (Set.mem_univ i) (Set.mem_univ j) h)).symm
      _ ≤ (Finset.univ : Finset (Fin ℓ)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = ℓ := by simp
  obtain ⟨iStar, hiStar⟩ := exists_light_block hm_pos (fun i => (blockWires C (yBlock F i)).card) hsum
  let w0 := (blockWires C (yBlock F iStar)).card
  -- Deduce `16 * w0 ^ 2 * Nat.clog 2 n ≤ n` from `w0 * (n / k) ≤ ℓ` and `n ≤ 2 * (n / k) * k`.
  have hn_le_2mk : n ≤ 2 * (n / k) * k := by
    have hmod := Nat.div_add_mod n k
    have hmlt := Nat.mod_lt n (by omega : 0 < k)
    have hcomm : n / k * k = k * (n / k) := Nat.mul_comm _ _
    have hge1 : k ≤ n / k * k := Nat.le_mul_of_pos_left k hm_pos
    nlinarith
  have hw0n : w0 * n ≤ 2 * ℓ * k := by
    calc w0 * n ≤ w0 * (2 * (n / k) * k) := Nat.mul_le_mul_left w0 hn_le_2mk
      _ = 2 * (w0 * (n / k)) * k := by ring
      _ ≤ 2 * ℓ * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hiStar)
  have hw0_sq : 16 * w0 ^ 2 * Nat.clog 2 n ≤ n := by
    have hmul : (16 * w0 ^ 2 * Nat.clog 2 n) * n ^ 2 ≤ n * n ^ 2 := by
      calc (16 * w0 ^ 2 * Nat.clog 2 n) * n ^ 2
          = 16 * (w0 * n) ^ 2 * Nat.clog 2 n := by ring
        _ ≤ 16 * (2 * ℓ * k) ^ 2 * Nat.clog 2 n :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hw0n 2))
        _ = 64 * ℓ ^ 2 * k ^ 2 * Nat.clog 2 n := by ring
        _ ≤ n ^ 3 := hsize
        _ = n * n ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  obtain ⟨H, hH_bound, hH_mem⟩ := comp_block_uniform_dict F C iStar
  have hH_le : H.card ≤ 2 ^ (n / 2) := by
    have h2_64 : 64 ≤ 2 ^ (n / 2) := by
      have : 2 ^ 6 ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    by_cases hw0_0 : w0 = 0
    · dsimp only [w0] at hw0_0; simp only [hw0_0, ↓reduceIte] at hH_bound; omega
    · dsimp only [w0] at hw0_0; simp only [hw0_0, ↓reduceIte] at hH_bound
      change H.card ≤ 2 + w0 ^ (w0 ^ 2) at hH_bound
      have hclog_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide : 1 < 2) (by omega)
      have hw0_le_n : w0 ≤ n := by nlinarith
      have hw0_pow : w0 ≤ 2 ^ Nat.clog 2 n :=
        le_trans hw0_le_n (Nat.le_pow_clog (by decide : 1 < 2) n)
      have h16 : 16 * (w0 ^ 2 * Nat.clog 2 n) ≤ n := by linarith
      have hexp : w0 ^ 2 * Nat.clog 2 n ≤ n / 2 - 1 := by omega
      have hpow_le : w0 ^ (w0 ^ 2) ≤ 2 ^ (n / 2 - 1) := by
        calc w0 ^ (w0 ^ 2)
            ≤ (2 ^ Nat.clog 2 n) ^ (w0 ^ 2) := Nat.pow_le_pow_left hw0_pow _
          _ = 2 ^ (w0 ^ 2 * Nat.clog 2 n) := by rw [← Nat.pow_mul, Nat.mul_comm]
          _ ≤ 2 ^ (n / 2 - 1) := Nat.pow_le_pow_right (by decide) hexp
      have hhalf : 2 ^ (n / 2 - 1) + 2 ^ (n / 2 - 1) = 2 ^ (n / 2) := by
        have h1 : n / 2 = (n / 2 - 1) + 1 := by omega
        conv_rhs => rw [h1, Nat.pow_succ]
        ring
      have h2_le : 2 ≤ 2 ^ (n / 2 - 1) := by
        have : 2 ^ 1 ≤ 2 ^ (n / 2 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using this
      omega
  exact cl22_theorem12_avg_nechiporuk (by omega) hk h3k F H hH_le
    (fun x y => C.eval (pairAssign x y))
    (fun x => ⟨iStar, fun y => hH_mem x y⟩)

/-- **Theorem 1 (`CL '22`, Average-Case Gate Lower Bound for Comparator Circuits):**
for every `4 ≤ k ≤ n / 3` and `SeqCompCircuit (2 * n) w` with gate count `s = C.gateCount`
satisfying `64 * (s + 1) ^ 2 * k ^ 2 * Nat.clog 2 n ≤ n ^ 3`, the average-case agreement with
`cl22AndreevFn n k hk F` is at most `1 / 2 + n / 2 ^ (k / 16) + 1 / 2 ^ (n / 8)`. -/
theorem cl22_theorem1_comp_gate_avg_lb {n k w : Nat} (hk : 4 ≤ k) (h3k : 3 * k ≤ n)
    (F : ExactBlockFamily n k) (C : SeqCompCircuit (2 * n) w)
    (hsize : 64 * (C.gateCount + 1) ^ 2 * k ^ 2 * Nat.clog 2 n ≤ n ^ 3) :
    ((agreeCount (fun p : (Fin n → Bool) × (Fin n → Bool) => C.eval (pairAssign p.1 p.2))
        (fun p => cl22AndreevFn n k hk F p.1 p.2) : ℝ) / (2 : ℝ) ^ (2 * n)) ≤
      1 / 2 + (n : ℝ) / (2 : ℝ) ^ (k / 16) + 1 / (2 : ℝ) ^ (n / 8) := by
  obtain ⟨w', C', hw'_le, hs'_le, hC'_eval⟩ := exists_connected_equiv_circuit C
  have hw'_le_C : w' ≤ C.gateCount + 1 := le_trans hw'_le (Nat.add_le_add_right hs'_le 1)
  have hsize' : 64 * w' ^ 2 * k ^ 2 * Nat.clog 2 n ≤ n ^ 3 :=
    le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hw'_le_C 2)))) hsize
  have hagr_eq :
      agreeCount (fun p : (Fin n → Bool) × (Fin n → Bool) => C.eval (pairAssign p.1 p.2))
        (fun p => cl22AndreevFn n k hk F p.1 p.2) =
      agreeCount (fun p : (Fin n → Bool) × (Fin n → Bool) => C'.eval (pairAssign p.1 p.2))
        (fun p => cl22AndreevFn n k hk F p.1 p.2) := by
    dsimp only [agreeCount]; congr 1; ext p; simp [hC'_eval]
  rw [hagr_eq]
  exact cl22_theorem11_comp_wire_avg_lb hk h3k F C' hsize'

/-- Helper converting a well-formed `CompCircuit` with `C.varCount = m` into `SeqCompCircuit m C.numWires`. -/
private def compCircuitToSeqOfEq {m : Nat} (C : CompCircuit) (hW : C.WellFormed)
    (hvar : C.varCount = m) :
    { Cseq : SeqCompCircuit m C.numWires //
      Cseq.gateCount = C.gateCount ∧ ∀ x : Fin m → Bool, Cseq.eval x = C.eval (finToWord x) } := by
  subst hvar
  exact ⟨compCircuitToSeq C hW, compCircuitToSeq_gateCount C hW, compCircuitToSeq_eval C hW⟩

/-- **Live `CompCircuit` Average-Case Lower Bound Bridge:**
lifts both `Theorem 11` (wires `C.numWires`) and `Theorem 1` (gates `C.gateCount`) directly onto
well-formed `ComparatorCircuitValueRobustnessCore.CompCircuit` instances. -/
theorem cl22_compCircuit_avg_lb {n k : Nat} (hk : 4 ≤ k) (h3k : 3 * k ≤ n)
    (F : ExactBlockFamily n k) (C : CompCircuit) (hW : C.WellFormed) (hvar : C.varCount = 2 * n)
    (hsize : 64 * C.numWires ^ 2 * k ^ 2 * Nat.clog 2 n ≤ n ^ 3 ∨
             64 * (C.gateCount + 1) ^ 2 * k ^ 2 * Nat.clog 2 n ≤ n ^ 3) :
    ((agreeCount (fun p : (Fin n → Bool) × (Fin n → Bool) => C.eval (finToWord (pairAssign p.1 p.2)))
        (fun p => cl22AndreevFn n k hk F p.1 p.2) : ℝ) / (2 : ℝ) ^ (2 * n)) ≤
      1 / 2 + (n : ℝ) / (2 : ℝ) ^ (k / 16) + 1 / (2 : ℝ) ^ (n / 8) := by
  obtain ⟨Cseq, hgates, heval⟩ := compCircuitToSeqOfEq C hW hvar
  have hagr_eq :
      agreeCount (fun p : (Fin n → Bool) × (Fin n → Bool) => C.eval (finToWord (pairAssign p.1 p.2)))
        (fun p => cl22AndreevFn n k hk F p.1 p.2) =
      agreeCount (fun p : (Fin n → Bool) × (Fin n → Bool) => Cseq.eval (pairAssign p.1 p.2))
        (fun p => cl22AndreevFn n k hk F p.1 p.2) := by
    dsimp only [agreeCount]; congr 1; ext p; simp [heval]
  rw [hagr_eq]
  rcases hsize with hw | hg
  · exact cl22_theorem11_comp_wire_avg_lb hk h3k F Cseq hw
  · rw [← hgates] at hg
    exact cl22_theorem1_comp_gate_avg_lb hk h3k F Cseq hg

/-! ## Section 2: Deterministic Branching Program Corollary (`CL '22` §4) -/

/-- Internal nodes of a `DetBP (2 * n) S` querying a variable inside block `S_i`. -/
def bpBlockNodes {n S : Nat} (B : DetBP (2 * n) S) (Si : Finset (Fin (2 * n))) :
    Finset (Fin (S - 2)) :=
  Finset.univ.filter fun u : Fin (S - 2) => B.varIdx u ∈ Si

/-- Evaluates a reduced `s0`-node acyclic branching program specified by fixed variable labels
`vars : Fin s0 → Fin k`, starting node `start : Fin (s0 + 2)`, and transitions
`n0 n1 : Fin s0 → Fin (s0 + 2)` (`s0` = reject sink, `s0 + 1` = accept sink). -/
def evalReducedBP {k s0 : Nat} (vars : Fin s0 → Fin k)
    (start : Fin (s0 + 2)) (n0 n1 : Fin s0 → Fin (s0 + 2)) (z : Fin k → Bool) : Bool :=
  let finalNode := (List.range s0).foldl
    (fun cur _ =>
      if h : cur.1 < s0 then
        if z (vars ⟨cur.1, h⟩) then n1 ⟨cur.1, h⟩ else n0 ⟨cur.1, h⟩
      else cur)
    start
  decide (finalNode.1 = s0 + 1)

/-- Runs `DetBP` `B` starting from an arbitrary node `v : Fin S` to a sink by stepping at most
`fuel` times. -/
private def bpRunFrom {n S : Nat} (B : DetBP n S) (x : Fin n → Bool) : Nat → Fin S → Fin S
  | 0, v => v
  | fuel + 1, v =>
    if h : v.1 < S - 2 then
      bpRunFrom B x fuel (if x (B.varIdx ⟨v.1, h⟩) then B.next1 ⟨v.1, h⟩ else B.next0 ⟨v.1, h⟩)
    else v

/-- `bpRunFrom B x fuel v` stabilizes once `v.1 + fuel ≥ S - 2`. -/
private theorem bpRunFrom_indep_fuel {n S : Nat} (B : DetBP n S) (x : Fin n → Bool) :
    ∀ (fuel₁ fuel₂ : Nat) (v : Fin S), S - 2 ≤ v.1 + fuel₁ → S - 2 ≤ v.1 + fuel₂ →
      bpRunFrom B x fuel₁ v = bpRunFrom B x fuel₂ v := by
  intro fuel₁
  induction fuel₁ with
  | zero =>
    intro fuel₂ v h1 _
    have hnot : ¬ (v.1 < S - 2) := by omega
    cases fuel₂ with
    | zero => rfl
    | succ f2 => dsimp only [bpRunFrom]; rw [dite_eq_right hnot]
  | succ f1 ih =>
    intro fuel₂ v h1 h2
    by_cases hv : v.1 < S - 2
    · cases fuel₂ with
      | zero => omega
      | succ f2 =>
        dsimp only [bpRunFrom]
        rw [dite_eq_left hv, dite_eq_left hv]
        split_ifs
        · have hgt := B.next1_gt ⟨v.1, hv⟩; dsimp only at hgt
          exact ih f2 _ (by omega) (by omega)
        · have hgt := B.next0_gt ⟨v.1, hv⟩; dsimp only at hgt
          exact ih f2 _ (by omega) (by omega)
    · dsimp only [bpRunFrom]; rw [dite_eq_right hv]
      cases fuel₂ with
      | zero => rfl
      | succ f2 => dsimp only [bpRunFrom]; rw [dite_eq_right hv]

/-- `bpRunFrom B x (S - 2) 0` equals `B.advanceTo x (S - 2)`. -/
private theorem bpRunFrom_eq_advanceTo {n S : Nat} (B : DetBP n S) (x : Fin n → Bool) :
    ∀ m : Nat, m ≤ S - 2 →
      bpRunFrom B x (S - 2) ⟨0, by have := B.hS; omega⟩ =
        bpRunFrom B x (S - 2 - m) (B.advanceTo x m) := by
  intro m
  induction m with
  | zero => intro _; simp [DetBP.advanceTo]
  | succ m ih =>
    intro hm
    rw [ih (by omega)]
    have hge := B.advanceTo_ge x m (by omega)
    dsimp only [DetBP.advanceTo]
    by_cases hc : (B.advanceTo x m).1 = m ∧ m < S - 2
    · rw [dite_eq_left hc]
      have hpos : S - 2 - m = (S - 2 - (m + 1)) + 1 := by omega
      rw [hpos]
      dsimp only [bpRunFrom]
      have hlt : (B.advanceTo x m).1 < S - 2 := by omega
      rw [dite_eq_left hlt]
      have hfin : (⟨(B.advanceTo x m).1, hlt⟩ : Fin (S - 2)) = ⟨m, hc.2⟩ := Fin.ext hc.1
      rw [hfin]
    · rw [dite_eq_right hc]
      have hgt : m + 1 ≤ (B.advanceTo x m).1 := by omega
      exact bpRunFrom_indep_fuel B x _ _ _ (by omega) (by omega)

/-- Shortcut map following external nodes (`∉ V`) under fixed outer assignment `α` until reaching
either a node in `V` (`0 .. s0 - 1`) or a sink (`s0` = reject, `s0 + 1` = accept). -/
private def followExtAux {n S s0 : Nat} (B : DetBP (2 * n) S) (V : Finset (Fin (S - 2)))
    (e : Fin s0 ≃o V) (α : Fin (2 * n) → Bool) : Nat → Fin S → Fin (s0 + 2)
  | 0, v => if v.1 = S - 1 then ⟨s0 + 1, by omega⟩ else ⟨s0, by omega⟩
  | fuel + 1, v =>
    if hv : v.1 < S - 2 then
      if hmem : (⟨v.1, hv⟩ : Fin (S - 2)) ∈ V then
        ⟨(e.symm ⟨⟨v.1, hv⟩, hmem⟩).1, by omega⟩
      else
        followExtAux B V e α fuel
          (if α (B.varIdx ⟨v.1, hv⟩) then B.next1 ⟨v.1, hv⟩ else B.next0 ⟨v.1, hv⟩)
    else
      if v.1 = S - 1 then ⟨s0 + 1, by omega⟩ else ⟨s0, by omega⟩

/-- `followExtAux` stabilizes once `v.1 + fuel ≥ S - 2`. -/
private theorem followExtAux_indep {n S s0 : Nat} (B : DetBP (2 * n) S) (V : Finset (Fin (S - 2)))
    (e : Fin s0 ≃o V) (α : Fin (2 * n) → Bool) :
    ∀ (f1 f2 : Nat) (v : Fin S), S - 2 ≤ v.1 + f1 → S - 2 ≤ v.1 + f2 →
      followExtAux B V e α f1 v = followExtAux B V e α f2 v := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 v h1 _
    have hnot : ¬ (v.1 < S - 2) := by omega
    cases f2 with
    | zero => rfl
    | succ f2' => dsimp only [followExtAux]; rw [dite_eq_right hnot]
  | succ f1 ih =>
    intro f2 v h1 h2
    by_cases hv : v.1 < S - 2
    · cases f2 with
      | zero => omega
      | succ f2' =>
        dsimp only [followExtAux]
        rw [dite_eq_left hv, dite_eq_left hv]
        by_cases hmem : (⟨v.1, hv⟩ : Fin (S - 2)) ∈ V
        · rw [dite_eq_left hmem, dite_eq_left hmem]
        · rw [dite_eq_right hmem, dite_eq_right hmem]
          split_ifs
          · have hgt := B.next1_gt ⟨v.1, hv⟩; dsimp only at hgt
            exact ih f2' _ (by omega) (by omega)
          · have hgt := B.next0_gt ⟨v.1, hv⟩; dsimp only at hgt
            exact ih f2' _ (by omega) (by omega)
    · dsimp only [followExtAux]; rw [dite_eq_right hv]
      cases f2 with
      | zero => rfl
      | succ f2' => dsimp only [followExtAux]; rw [dite_eq_right hv]

/-- `followExtAux` only jumps strictly forward along the order-isomorphism `e`:
if `u ∈ V` and `u.1 < v.1`, then `(e.symm u).1 < (followExtAux ... v).1`. -/
private theorem followExtAux_gt {n S s0 : Nat} (B : DetBP (2 * n) S) (V : Finset (Fin (S - 2)))
    (e : Fin s0 ≃o V) (α : Fin (2 * n) → Bool) (r : Fin s0) :
    ∀ (fuel : Nat) (v : Fin S), (e r).1.1 < v.1 →
      r.1 < (followExtAux B V e α fuel v).1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro v _; dsimp only [followExtAux]; split_ifs <;> (dsimp only; omega)
  | succ fuel ih =>
    intro v hlt
    dsimp only [followExtAux]
    by_cases hv : v.1 < S - 2
    · rw [dite_eq_left hv]
      by_cases hmem : (⟨v.1, hv⟩ : Fin (S - 2)) ∈ V
      · rw [dite_eq_left hmem]
        have hltV : e r < e (e.symm ⟨⟨v.1, hv⟩, hmem⟩) := by
          rw [e.apply_symm_apply]; exact hlt
        exact e.lt_iff_lt.mp hltV
      · rw [dite_eq_right hmem]
        split_ifs
        · exact ih _ (lt_trans hlt (B.next1_gt ⟨v.1, hv⟩))
        · exact ih _ (lt_trans hlt (B.next0_gt ⟨v.1, hv⟩))
    · rw [dite_eq_right hv]; split_ifs <;> (dsimp only; omega)

/-- **Section 4 Corollary (`CL '22`, Deterministic Branching Programs):**
for every `4 ≤ k ≤ n / 3`, exact-`k` disjoint block family `F`, and acyclic `DetBP (2 * n) S`
with `32 * S * k * Nat.clog 2 n ≤ n ^ 2` (i.e. `S = n² / O(k · log n)`), the average-case
agreement with `cl22AndreevFn n k hk F` is at most
`1 / 2 + n / 2 ^ (k / 16) + 1 / 2 ^ (n / 8)`. -/
theorem cl22_section4_detBP_avg_lb {n k S : Nat} (hk : 4 ≤ k) (h3k : 3 * k ≤ n)
    (F : ExactBlockFamily n k) (B : DetBP (2 * n) S)
    (hsize : 32 * S * k * Nat.clog 2 n ≤ n ^ 2) :
    ((agreeCount (fun p : (Fin n → Bool) × (Fin n → Bool) => B.eval (pairAssign p.1 p.2))
        (fun p => cl22AndreevFn n k hk F p.1 p.2) : ℝ) / (2 : ℝ) ^ (2 * n)) ≤
      1 / 2 + (n : ℝ) / (2 : ℝ) ^ (k / 16) + 1 / (2 : ℝ) ^ (n / 8) := by
  have hn12 : 12 ≤ n := by omega
  have hm_pos : 0 < n / k := Nat.div_pos (by omega) (by omega)
  have hsum : ∑ i : Fin (n / k), (bpBlockNodes B (yBlock F i)).card ≤ S := by
    have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin (n / k)))
        (fun i => bpBlockNodes B (yBlock F i)) := by
      intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      exact Finset.disjoint_left.mp (yBlock_pairwise_disjoint F hne)
        (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2
    calc ∑ i : Fin (n / k), (bpBlockNodes B (yBlock F i)).card
        = (Finset.univ.biUnion fun i : Fin (n / k) => bpBlockNodes B (yBlock F i)).card :=
          (Finset.card_biUnion (fun i _ j _ h => hdisj (Set.mem_univ i) (Set.mem_univ j) h)).symm
      _ ≤ (Finset.univ : Finset (Fin (S - 2))).card := Finset.card_le_card (Finset.subset_univ _)
      _ = S - 2 := by simp
      _ ≤ S := Nat.sub_le S 2
  obtain ⟨iStar, hiStar⟩ := exists_light_block hm_pos (fun i => (bpBlockNodes B (yBlock F i)).card) hsum
  let V := bpBlockNodes B (yBlock F iStar)
  let s0 := V.card
  let e : Fin s0 ≃o V := V.orderIsoOfFin rfl
  -- Fixed block-variable labeling of the `s0` nodes in `V`.
  let vars : Fin s0 → Fin k := fun r =>
    have hmem : B.varIdx (e r).1 ∈ yBlock F iStar := (Finset.mem_filter.mp (e r).2).2
    Classical.choose (Finset.mem_image.mp hmem)
  have hvars_spec : ∀ r : Fin s0,
      B.varIdx (e r).1 = ⟨n + (F.coord iStar (vars r)).1, by omega⟩ := by
    intro r
    have hmem : B.varIdx (e r).1 ∈ yBlock F iStar := (Finset.mem_filter.mp (e r).2).2
    exact (Classical.choose_spec (Finset.mem_image.mp hmem)).2.symm
  -- Reduced BP dictionary `H` indexed by `(start, n0, n1) ∈ Fin (s0 + 2) × (Fin s0 → Fin (s0 + 2))^2`.
  let H : Finset ((Fin k → Bool) → Bool) :=
    Finset.univ.image (fun t : Fin (s0 + 2) × (Fin s0 → Fin (s0 + 2)) × (Fin s0 → Fin (s0 + 2)) =>
      evalReducedBP vars t.1 t.2.1 t.2.2)
  have hH_card : H.card ≤ (s0 + 2) ^ (2 * s0 + 1) := by
    calc H.card
        ≤ (Finset.univ : Finset (Fin (s0 + 2) × (Fin s0 → Fin (s0 + 2)) ×
            (Fin s0 → Fin (s0 + 2)))).card := Finset.card_image_le
      _ = (s0 + 2) * ((s0 + 2) ^ s0 * (s0 + 2) ^ s0) := by
        simp [Fintype.card_prod]
      _ = (s0 + 2) ^ (2 * s0 + 1) := by
        rw [← pow_add, ← pow_succ']
        congr 1; omega
  -- Size arithmetic: `16 * s0 * Nat.clog 2 n ≤ n ⟹ (s0 + 2)^(2*s0 + 1) ≤ 2^(n/2)`.
  have hn_le_2mk : n ≤ 2 * (n / k) * k := by
    have hmod := Nat.div_add_mod n k
    have hmlt := Nat.mod_lt n (by omega : 0 < k)
    have hcomm : n / k * k = k * (n / k) := Nat.mul_comm _ _
    have hge1 : k ≤ n / k * k := Nat.le_mul_of_pos_left k hm_pos
    nlinarith
  have hs0_bound : 16 * s0 * Nat.clog 2 n ≤ n := by
    have hs0n : s0 * n ≤ 2 * S * k := by
      calc s0 * n ≤ s0 * (2 * (n / k) * k) := Nat.mul_le_mul_left s0 hn_le_2mk
        _ = 2 * (s0 * (n / k)) * k := by ring
        _ ≤ 2 * S * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hiStar)
    have hmul : (16 * s0 * Nat.clog 2 n) * n ≤ n * n := by
      calc (16 * s0 * Nat.clog 2 n) * n = 16 * (s0 * n) * Nat.clog 2 n := by ring
        _ ≤ 16 * (2 * S * k) * Nat.clog 2 n :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hs0n)
        _ = 32 * S * k * Nat.clog 2 n := by ring
        _ ≤ n ^ 2 := hsize
        _ = n * n := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  have hH_le : H.card ≤ 2 ^ (n / 2) := by
    have hclog_ge4 : 4 ≤ Nat.clog 2 n := by
      have : Nat.clog 2 9 ≤ Nat.clog 2 n := Nat.clog_mono_right 2 (by omega)
      have h9 : Nat.clog 2 9 = 4 := by decide
      omega
    have hs0_2_le_n : s0 + 2 ≤ n := by nlinarith
    have hs0_2_pow : s0 + 2 ≤ 2 ^ Nat.clog 2 n :=
      le_trans hs0_2_le_n (Nat.le_pow_clog (by decide : 1 < 2) n)
    by_cases hs0_0 : s0 = 0
    · have : H.card ≤ 2 := by simpa [hs0_0] using hH_card
      have : 2 ≤ 2 ^ (n / 2) := by
        have h1 : 2 ^ 1 ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using h1
      omega
    · have hs0_1 : 1 ≤ s0 := Nat.pos_of_ne_zero hs0_0
      have h2exp : 2 * ((2 * s0 + 1) * Nat.clog 2 n) ≤ n := by nlinarith
      have hexp : (2 * s0 + 1) * Nat.clog 2 n ≤ n / 2 := by omega
      calc H.card ≤ (s0 + 2) ^ (2 * s0 + 1) := hH_card
        _ ≤ (2 ^ Nat.clog 2 n) ^ (2 * s0 + 1) := Nat.pow_le_pow_left hs0_2_pow _
        _ = 2 ^ ((2 * s0 + 1) * Nat.clog 2 n) := by rw [← Nat.pow_mul, Nat.mul_comm]
        _ ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by decide) hexp
  -- Soundness: for every `(x, y)`, `z ↦ B.eval (pairAssign x (patchBlock F iStar y z))` is
  -- computed by `evalReducedBP vars start n0 n1`.
  have hsub : ∀ x y : Fin n → Bool,
      (fun z : Fin k → Bool => B.eval (pairAssign x (patchBlock F iStar y z))) ∈ H := by
    intro x y
    let α := pairAssign x y
    let start := followExtAux B V e α (S - 2) ⟨0, by have := B.hS; omega⟩
    let n0 : Fin s0 → Fin (s0 + 2) := fun r => followExtAux B V e α (S - 2) (B.next0 (e r).1)
    let n1 : Fin s0 → Fin (s0 + 2) := fun r => followExtAux B V e α (S - 2) (B.next1 (e r).1)
    refine Finset.mem_image.mpr ⟨(start, n0, n1), Finset.mem_univ _, ?_⟩
    funext z
    let β := pairAssign x (patchBlock F iStar y z)
    have hβ_ext : ∀ u : Fin (S - 2), u ∉ V → β (B.varIdx u) = α (B.varIdx u) := by
      intro u hu
      have hout : B.varIdx u ∉ yBlock F iStar := fun hm =>
        hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hm⟩)
      dsimp only [β, α, pairAssign]
      by_cases hlt : (B.varIdx u).1 < n
      · rw [dite_eq_left hlt, dite_eq_left hlt]
      · rw [dite_eq_right hlt, dite_eq_right hlt]
        have hout' : (⟨(B.varIdx u).1 - n, by omega⟩ : Fin n) ∉ F.block iStar := by
          intro hm; apply hout
          rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
          refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, Fin.ext ?_⟩
          have hjv := congrArg Fin.val hj; dsimp at hjv ⊢; omega
        rw [(patchBlock_spec F iStar y z).2 _ hout']
    have hβ_in : ∀ r : Fin s0, β (B.varIdx (e r).1) = z (vars r) := by
      intro r
      rw [hvars_spec r]
      dsimp only [β, pairAssign]
      have hnot : ¬ (n + (F.coord iStar (vars r)).1 < n) := by omega
      rw [dite_eq_right hnot]
      have hsub : (⟨n + (F.coord iStar (vars r)).1 - n, by omega⟩ : Fin n) = F.coord iStar (vars r) :=
        Fin.ext (by dsimp; omega)
      rw [hsub, (patchBlock_spec F iStar y z).1 (vars r)]
    -- Reduced BP step function.
    let rstep : Fin (s0 + 2) → Nat → Fin (s0 + 2) := fun cur _ =>
      if h : cur.1 < s0 then
        if z (vars ⟨cur.1, h⟩) then n1 ⟨cur.1, h⟩ else n0 ⟨cur.1, h⟩
      else cur
    -- `rstep` strictly advances whenever `cur.1 < s0`, so folding `t` times reaches a sink once
    -- `s0 ≤ cur.1 + t`.
    have hrstep_adv : ∀ cur : Fin (s0 + 2), cur.1 < s0 → cur.1 < (rstep cur 0).1 := by
      intro cur hlt
      dsimp only [rstep]
      rw [dite_eq_left hlt]
      split_ifs
      · exact followExtAux_gt B V e α ⟨cur.1, hlt⟩ (S - 2) _ (B.next1_gt (e ⟨cur.1, hlt⟩).1)
      · exact followExtAux_gt B V e α ⟨cur.1, hlt⟩ (S - 2) _ (B.next0_gt (e ⟨cur.1, hlt⟩).1)
    have hrfold_sink : ∀ (t : Nat) (cur : Fin (s0 + 2)), ¬ (cur.1 < s0) →
        (List.range t).foldl rstep cur = cur := by
      intro t; induction t with
      | zero => intro _ _; rfl
      | succ t ih =>
        intro cur hge
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih cur hge]
        dsimp only [rstep]; rw [dite_eq_right hge]
    have hrfold_indep : ∀ (t₁ t₂ : Nat) (cur : Fin (s0 + 2)),
        s0 ≤ cur.1 + t₁ → s0 ≤ cur.1 + t₂ →
        (List.range t₁).foldl rstep cur = (List.range t₂).foldl rstep cur := by
      intro t₁
      induction t₁ with
      | zero =>
        intro t₂ cur h1 _
        exact (hrfold_sink t₂ cur (by omega)).symm
      | succ t₁ ih =>
        intro t₂ cur h1 h2
        by_cases hlt : cur.1 < s0
        · cases t₂ with
          | zero => omega
          | succ t₂' =>
            have hfold_succ : ∀ (m : Nat) (c : Fin (s0 + 2)),
                (List.range (m + 1)).foldl rstep c = (List.range m).foldl rstep (rstep c 0) := by
              intro m c
              rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
            rw [hfold_succ t₁ cur, hfold_succ t₂' cur]
            have hadv := hrstep_adv cur hlt
            exact ih t₂' (rstep cur 0) (by omega) (by omega)
        · rw [hrfold_sink (t₁ + 1) cur hlt, hrfold_sink t₂ cur hlt]
    -- Main coupling invariant by induction on `fuel` of `bpRunFrom`.
    have hcouple : ∀ (fuel : Nat) (v : Fin S), S - 2 ≤ v.1 + fuel →
        decide ((bpRunFrom B β fuel v).1 = S - 1) =
        decide (((List.range s0).foldl rstep (followExtAux B V e α (S - 2) v)).1 = s0 + 1) := by
      intro fuel
      induction fuel with
      | zero =>
        intro v hv
        have hnot : ¬ (v.1 < S - 2) := by omega
        dsimp only [bpRunFrom]
        have hf : followExtAux B V e α (S - 2) v =
            if v.1 = S - 1 then ⟨s0 + 1, by omega⟩ else ⟨s0, by omega⟩ := by
          rw [followExtAux_indep B V e α (S - 2) 0 v (by omega) (by omega)]
          rfl
        rw [hf]
        by_cases hacc : v.1 = S - 1
        · rw [ite_eq_left hacc, hrfold_sink s0 _ (by dsimp; omega)]
          simp [hacc]
        · rw [ite_eq_right hacc, hrfold_sink s0 _ (by dsimp; omega)]
          simp [hacc]
      | succ fuel ih =>
        intro v hv
        by_cases hlt : v.1 < S - 2
        · dsimp only [bpRunFrom]
          simp only [dite_eq_left hlt]
          have hf_step : followExtAux B V e α (S - 2) v =
              followExtAux B V e α (fuel + 1) v :=
            followExtAux_indep B V e α (S - 2) (fuel + 1) v (by omega) hv
          rw [hf_step]
          dsimp only [followExtAux]
          simp only [dite_eq_left hlt]
          by_cases hmem : (⟨v.1, hlt⟩ : Fin (S - 2)) ∈ V
          · simp only [dite_eq_left hmem]
            set r : Fin s0 := e.symm ⟨⟨v.1, hlt⟩, hmem⟩
            have her : (e r).1 = ⟨v.1, hlt⟩ := by
              have := e.apply_symm_apply ⟨⟨v.1, hlt⟩, hmem⟩
              exact congrArg Subtype.val this
            have hstep_fold : (List.range s0).foldl rstep ⟨r.1, by omega⟩ =
                (List.range s0).foldl rstep (rstep ⟨r.1, by omega⟩ 0) := by
              have hpos : 0 < s0 := Nat.lt_of_le_of_lt (Nat.zero_le _) r.2
              have hs0_eq : s0 = (s0 - 1) + 1 := by omega
              have h1 : (List.range s0).foldl rstep ⟨r.1, by omega⟩ =
                  (List.range (s0 - 1)).foldl rstep (rstep ⟨r.1, by omega⟩ 0) := by
                have hrange : List.range s0 = List.range ((s0 - 1) + 1) := congrArg List.range hs0_eq
                rw [hrange, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
              rw [h1]
              have hadv := hrstep_adv ⟨r.1, by omega⟩ r.2
              exact hrfold_indep (s0 - 1) s0 (rstep ⟨r.1, by omega⟩ 0) (by dsimp at hadv; omega)
                (by omega)
            rw [hstep_fold]
            have hbit : β (B.varIdx ⟨v.1, hlt⟩) = z (vars r) := by
              rw [← her]; exact hβ_in r
            have hr_eq : rstep ⟨r.1, by omega⟩ 0 =
                if z (vars r) then n1 r else n0 r := by
              dsimp only [rstep]; rw [dite_eq_left r.2]
            rw [hbit, hr_eq]
            cases z (vars r)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hgt := B.next0_gt ⟨v.1, hlt⟩; dsimp only at hgt
              have hnext := ih (B.next0 ⟨v.1, hlt⟩) (by omega)
              rw [hnext]; congr 4; dsimp only [n0]; rw [her]
            · simp only [↓reduceIte]
              have hgt := B.next1_gt ⟨v.1, hlt⟩; dsimp only at hgt
              have hnext := ih (B.next1 ⟨v.1, hlt⟩) (by omega)
              rw [hnext]; congr 4; dsimp only [n1]; rw [her]
          · simp only [dite_eq_right hmem, hβ_ext ⟨v.1, hlt⟩ hmem]
            cases α (B.varIdx ⟨v.1, hlt⟩)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hgt := B.next0_gt ⟨v.1, hlt⟩; dsimp only at hgt
              rw [ih (B.next0 ⟨v.1, hlt⟩) (by omega)]
              rw [followExtAux_indep B V e α (S - 2) fuel _ (by omega) (by omega)]
            · simp only [↓reduceIte]
              have hgt := B.next1_gt ⟨v.1, hlt⟩; dsimp only at hgt
              rw [ih (B.next1 ⟨v.1, hlt⟩) (by omega)]
              rw [followExtAux_indep B V e α (S - 2) fuel _ (by omega) (by omega)]
        · dsimp only [bpRunFrom]; simp only [dite_eq_right hlt]
          have hf : followExtAux B V e α (S - 2) v =
              if v.1 = S - 1 then ⟨s0 + 1, by omega⟩ else ⟨s0, by omega⟩ := by
            rw [followExtAux_indep B V e α (S - 2) 0 v (by omega) (by omega)]
            rfl
          rw [hf]
          by_cases hacc : v.1 = S - 1
          · rw [ite_eq_left hacc, hrfold_sink s0 _ (by dsimp; omega)]; simp [hacc]
          · rw [ite_eq_right hacc, hrfold_sink s0 _ (by dsimp; omega)]; simp [hacc]
    have hrun := bpRunFrom_eq_advanceTo B β (S - 2) le_rfl
    have h0_eq : bpRunFrom B β (S - 2 - (S - 2)) (B.advanceTo β (S - 2)) = B.advanceTo β (S - 2) := by
      simp [bpRunFrom]
    rw [h0_eq] at hrun
    dsimp only [DetBP.eval, evalReducedBP]
    rw [← hrun]
    exact (hcouple (S - 2) ⟨0, by have := B.hS; omega⟩ (by omega)).symm
  exact cl22_theorem12_avg_nechiporuk (by omega) hk h3k F H hH_le
    (fun x y => B.eval (pairAssign x y))
    (fun x => ⟨iStar, fun y => hsub x y⟩)

/-! ## Section 3: General `B₂` & De Morgan Formulas (`CL '22` §4) & `[CL22-E8]` Gap -/

/-- Arbitrary binary Boolean connective in the full basis `B₂` (`2^(2^2) = 16` gates). -/
abbrev B2Op : Type := Bool × Bool × Bool × Bool

/-- Truth-table evaluation of `op : B2Op` on `(a, b)`. -/
def B2Op.eval (op : B2Op) (a b : Bool) : Bool :=
  match a, b with
  | false, false => op.1
  | false, true  => op.2.1
  | true,  false => op.2.2.1
  | true,  true  => op.2.2.2

/-- General binary Boolean formula (`B₂` basis) over `n` variables. -/
inductive B2Formula (n : Nat) : Type where
  -- Boolean constant leaf `b`.
  | const (b : Bool) : B2Formula n
  -- Variable leaf `x_i`.
  | var (i : Fin n) : B2Formula n
  -- Arbitrary binary `B₂` gate `op(lhs, rhs)`.
  | gate (op : B2Op) (lhs rhs : B2Formula n) : B2Formula n

/-- Semantic evaluation of a `B2Formula n` on assignment `x : Fin n → Bool`. -/
def B2Formula.eval {n : Nat} : B2Formula n → (Fin n → Bool) → Bool
  | .const b, _ => b
  | .var i, x => x i
  | .gate op a b, x => op.eval (a.eval x) (b.eval x)

/-- Variable leaf size of a `B2Formula n` (`const ↦ 0`, `var ↦ 1`, `gate ↦ lhs + rhs`). -/
def B2Formula.leafSize {n : Nat} : B2Formula n → Nat
  | .const _ => 0
  | .var _ => 1
  | .gate _ a b => a.leafSize + b.leafSize

/-- Number of variable leaves of `φ` belonging to block `S ⊆ Fin n`. -/
def B2Formula.blockOcc {n : Nat} (S : Finset (Fin n)) : B2Formula n → Nat
  | .const _ => 0
  | .var i => if i ∈ S then 1 else 0
  | .gate _ a b => a.blockOcc S + b.blockOcc S

/-- Exact embedding of any De Morgan formula `DMFormula n` into `B2Formula n` preserving both
semantics and leaf size. -/
def B2Formula.ofDMFormula {n : Nat} : DMFormula n → B2Formula n
  | .const b => .const b
  | .lit i true => .var i
  | .lit i false => .gate (true, true, false, false) (.var i) (.const false)
  | .and a b => .gate (false, false, false, true) (ofDMFormula a) (ofDMFormula b)
  | .or a b => .gate (false, true, true, true) (ofDMFormula a) (ofDMFormula b)

/-- `B2Formula.ofDMFormula` preserves both evaluation and `leafSize` identically. -/
theorem B2Formula.ofDMFormula_spec {n : Nat} :
    ∀ φ : DMFormula n,
      (B2Formula.ofDMFormula φ).leafSize = φ.leafSize ∧
      ∀ x : Fin n → Bool, (B2Formula.ofDMFormula φ).eval x = φ.eval x
  | .const _ => ⟨rfl, fun _ => rfl⟩
  | .lit i true => ⟨rfl, fun _ => rfl⟩
  | .lit i false => ⟨rfl, fun x => by
      simp only [ofDMFormula, B2Formula.eval, DMFormula.eval, B2Op.eval]
      cases x i <;> rfl⟩
  | .and a b => by
    have ⟨haL, haE⟩ := ofDMFormula_spec a
    have ⟨hbL, hbE⟩ := ofDMFormula_spec b
    refine ⟨by simp [ofDMFormula, B2Formula.leafSize, DMFormula.leafSize, haL, hbL], fun x => ?_⟩
    simp only [ofDMFormula, B2Formula.eval, DMFormula.eval, haE x, hbE x]
    cases a.eval x <;> cases b.eval x <;> rfl
  | .or a b => by
    have ⟨haL, haE⟩ := ofDMFormula_spec a
    have ⟨hbL, hbE⟩ := ofDMFormula_spec b
    refine ⟨by simp [ofDMFormula, B2Formula.leafSize, DMFormula.leafSize, haL, hbL], fun x => ?_⟩
    simp only [ofDMFormula, B2Formula.eval, DMFormula.eval, haE x, hbE x]
    cases a.eval x <;> cases b.eval x <;> rfl

/-- Over pairwise-disjoint blocks `yBlock F i`, the sum of `φ.blockOcc (yBlock F i)` is at most
`φ.leafSize`. -/
theorem B2Formula.sum_blockOcc_le {n k : Nat} (F : ExactBlockFamily n k) :
    ∀ φ : B2Formula (2 * n), ∑ i : Fin (n / k), φ.blockOcc (yBlock F i) ≤ φ.leafSize
  | .const _ => by simp [B2Formula.blockOcc, B2Formula.leafSize]
  | .var v => by
    dsimp only [B2Formula.blockOcc, B2Formula.leafSize]
    by_cases hex : ∃ i : Fin (n / k), v ∈ yBlock F i
    · rcases hex with ⟨i0, hi0⟩
      rw [Finset.sum_eq_single i0]
      · simp [hi0]
      · intro j _ hji
        have hnot : v ∉ yBlock F j := fun hj =>
          Finset.disjoint_left.mp (yBlock_pairwise_disjoint F hji) hj hi0
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ i0) h
    · push Not at hex
      have h0 : ∀ i : Fin (n / k), (if v ∈ yBlock F i then 1 else 0) = 0 :=
        fun i => ite_eq_right (hex i)
      simp [h0]
  | .gate _ a b => by
    simp only [B2Formula.blockOcc, B2Formula.leafSize, Finset.sum_add_distrib]
    exact Nat.add_le_add (sum_blockOcc_le F a) (sum_blockOcc_le F b)

/-- Negation-closed non-constant subfunction set `U(φ, i)` of a fixed `B2Formula (2 * n)` on block
`i : Fin (n / k)`: all non-constant functions `z ↦ φ.eval (pairAssign x (patchBlock F i y z))`
together with their pointwise negations. -/
noncomputable def b2BlockSubfuncs {n k : Nat} (F : ExactBlockFamily n k) (i : Fin (n / k))
    (φ : B2Formula (2 * n)) : Finset ((Fin k → Bool) → Bool) :=
  Finset.univ.image (fun p : (Fin n → Bool) × (Fin n → Bool) =>
    fun z : Fin k → Bool => φ.eval (pairAssign p.1 (patchBlock F i p.2 z)))

/-- **Circuit-Fixed Negation-Closed Subfunction Bound for General `B₂` Formulas (`CL '22` §4):**
for any fixed `φ : B2Formula (2 * n)` and block `i : Fin (n / k)` with `s0 = φ.blockOcc (yBlock F i)`,
the set of all outer-restricted `k`-variable subfunctions `b2BlockSubfuncs F i φ` has cardinality
at most `2 ^ (3 * s0 + 1)` — completely independent of `k` (`0` `log k` overhead!). -/
theorem b2Formula_subfuncSet_card_le {n k : Nat} (F : ExactBlockFamily n k) (i : Fin (n / k))
    (φ : B2Formula (2 * n)) :
    (b2BlockSubfuncs F i φ).card ≤ 2 ^ (3 * φ.blockOcc (yBlock F i) + 1) := by
  let consts : Finset ((Fin k → Bool) → Bool) := {fun _ => false, fun _ => true}
  let negF : ((Fin k → Bool) → Bool) → ((Fin k → Bool) → Bool) := fun g z => !(g z)
  let U : B2Formula (2 * n) → Finset ((Fin k → Bool) → Bool) := fun ψ =>
    let nc := (b2BlockSubfuncs F i ψ) \ consts
    nc ∪ nc.image negF
  have hU_neg : ∀ ψ g, g ∈ U ψ → negF g ∈ U ψ := by
    intro ψ g hg
    rcases Finset.mem_union.mp hg with h1 | h2
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g, h1, rfl⟩)
    · rcases Finset.mem_image.mp h2 with ⟨g0, hg0, rfl⟩
      have hinv : negF (negF g0) = g0 := by funext z; simp [negF]
      rw [hinv]; exact Finset.mem_union_left _ hg0
  have hU_bound : ∀ ψ : B2Formula (2 * n),
      (ψ.blockOcc (yBlock F i) = 0 → U ψ = ∅) ∧
      (1 ≤ ψ.blockOcc (yBlock F i) → (U ψ).card + 1 ≤ 2 ^ (3 * ψ.blockOcc (yBlock F i) - 1)) := by
    intro ψ
    induction ψ with
    | const b =>
      refine ⟨fun _ => ?_, fun h => by simp [B2Formula.blockOcc] at h⟩
      have hnc : (b2BlockSubfuncs F i (.const b)) \ consts = ∅ := by
        rw [Finset.sdiff_eq_empty_iff_subset]
        intro f hf
        rcases Finset.mem_image.mp hf with ⟨_, _, rfl⟩
        cases b <;> simp [consts, B2Formula.eval]
      simp [U, hnc]
    | var v =>
      by_cases hv : v ∈ yBlock F i
      · refine ⟨fun h => by simp [B2Formula.blockOcc, hv] at h, fun _ => ?_⟩
        rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
        have hsub : b2BlockSubfuncs F i (.var ⟨n + (F.coord i j).1, by omega⟩) ⊆
            {fun z : Fin k → Bool => z j} := by
          intro f hf
          rcases Finset.mem_image.mp hf with ⟨⟨x, y⟩, _, rfl⟩
          simp only [Finset.mem_singleton]
          funext z
          dsimp only [B2Formula.eval, pairAssign]
          have hnot : ¬ (n + (F.coord i j).1 < n) := by omega
          rw [dite_eq_right hnot]
          have hsubF : (⟨n + (F.coord i j).1 - n, by omega⟩ : Fin n) = F.coord i j :=
            Fin.ext (by dsimp; omega)
          rw [hsubF, (patchBlock_spec F i y z).1 j]
        have hnc_card : ((b2BlockSubfuncs F i (.var ⟨n + (F.coord i j).1, by omega⟩)) \ consts).card ≤ 1 :=
          le_trans (Finset.card_le_card Finset.sdiff_subset)
            (le_trans (Finset.card_le_card hsub) (by simp))
        have hU_card : (U (.var ⟨n + (F.coord i j).1, by omega⟩)).card ≤ 2 := by
          dsimp only [U]
          calc _ ≤ _ + _ := Finset.card_union_le _ _
            _ ≤ 1 + 1 := Nat.add_le_add hnc_card (le_trans Finset.card_image_le hnc_card)
            _ = 2 := rfl
        simp only [B2Formula.blockOcc, hv, ↓reduceIte]
        omega
      · refine ⟨fun _ => ?_, fun h => by simp [B2Formula.blockOcc, hv] at h⟩
        have hnc : (b2BlockSubfuncs F i (.var v)) \ consts = ∅ := by
          rw [Finset.sdiff_eq_empty_iff_subset]
          intro f hf
          rcases Finset.mem_image.mp hf with ⟨⟨x, y⟩, _, rfl⟩
          have hconst : (fun z : Fin k → Bool =>
              (B2Formula.var v).eval (pairAssign x (patchBlock F i y z))) =
              fun _ => pairAssign x y v := by
            funext z
            dsimp only [B2Formula.eval, pairAssign]
            by_cases hlt : v.1 < n
            · rw [dite_eq_left hlt, dite_eq_left hlt]
            · rw [dite_eq_right hlt, dite_eq_right hlt]
              have hout : (⟨v.1 - n, by omega⟩ : Fin n) ∉ F.block i := by
                intro hm; apply hv
                rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
                refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, Fin.ext ?_⟩
                have hjv := congrArg Fin.val hj; dsimp at hjv ⊢; omega
              rw [(patchBlock_spec F i y z).2 _ hout]
          rw [hconst]
          cases pairAssign x y v <;> simp [consts]
        simp [U, hnc]
    | gate op a b iha ihb =>
      -- Every non-constant subfunction of `op(a, b)` lies in `U a ∪ U b ∪ op(U a × U b)` (and its negation).
      have hcomb_sub : U (.gate op a b) ⊆
          U a ∪ U b ∪
          (U a ×ˢ U b).image (fun q => fun z => op.eval (q.1 z) (q.2 z)) ∪
          (U a ×ˢ U b).image (fun q => negF (fun z => op.eval (q.1 z) (q.2 z))) := by
        have hnc_sub : (b2BlockSubfuncs F i (.gate op a b)) \ consts ⊆
            U a ∪ U b ∪ (U a ×ˢ U b).image (fun q => fun z => op.eval (q.1 z) (q.2 z)) := by
          intro f hf
          rcases Finset.mem_sdiff.mp hf with ⟨hmem, hnotC⟩
          rcases Finset.mem_image.mp hmem with ⟨⟨x, y⟩, _, rfl⟩
          let fa : (Fin k → Bool) → Bool := fun z => a.eval (pairAssign x (patchBlock F i y z))
          let fb : (Fin k → Bool) → Bool := fun z => b.eval (pairAssign x (patchBlock F i y z))
          have hfa_mem : fa ∈ b2BlockSubfuncs F i a :=
            Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩
          have hfb_mem : fb ∈ b2BlockSubfuncs F i b :=
            Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩
          have hunary : ∀ (c : Bool) (g : (Fin k → Bool) → Bool) (op1 : Bool → Bool),
              (fun z => op1 (g z)) = (fun _ => false) ∨
              (fun z => op1 (g z)) = (fun _ => true) ∨
              (fun z => op1 (g z)) = g ∨
              (fun z => op1 (g z)) = negF g := by
            intro _ g op1
            cases h0 : op1 false <;> cases h1 : op1 true
            · left; funext z; cases g z <;> simp [h0, h1]
            · right; right; left; funext z; cases g z <;> simp [h0, h1]
            · right; right; right; funext z; cases hg : g z <;> simp [h0, h1, negF, hg]
            · right; left; funext z; cases g z <;> simp [h0, h1]
          by_cases haC : fa ∈ consts
          · simp only [consts, Finset.mem_insert, Finset.mem_singleton] at haC
            by_cases hbC : fb ∈ consts
            · simp only [consts, Finset.mem_insert, Finset.mem_singleton] at hbC
              exfalso; apply hnotC
              have hfeq : (fun z => (B2Formula.gate op a b).eval (pairAssign x (patchBlock F i y z))) =
                  fun z => op.eval (fa z) (fb z) := rfl
              rw [hfeq]
              have hconst : ∀ c : Bool, (fun _ : Fin k → Bool => c) ∈ consts :=
                fun c => by cases c <;> simp [consts]
              rcases haC with ha | ha <;> rcases hbC with hb | hb <;>
                (rw [ha, hb]; exact hconst _)
            · have hfbU : fb ∈ U b := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hfb_mem, hbC⟩)
              rcases haC with ha | ha
              · rcases hunary false fb (fun t => op.eval false t) with h1 | h1 | h1 | h1
                · exfalso; apply hnotC; change (fun z => op.eval (fa z) (fb z)) ∈ consts
                  rw [ha, h1]; simp [consts]
                · exfalso; apply hnotC; change (fun z => op.eval (fa z) (fb z)) ∈ consts
                  rw [ha, h1]; simp [consts]
                · apply Finset.mem_union_left; apply Finset.mem_union_right
                  change (fun z => op.eval (fa z) (fb z)) ∈ U b; rw [ha, h1]; exact hfbU
                · apply Finset.mem_union_left; apply Finset.mem_union_right
                  change (fun z => op.eval (fa z) (fb z)) ∈ U b; rw [ha, h1]; exact hU_neg b fb hfbU
              · rcases hunary true fb (fun t => op.eval true t) with h1 | h1 | h1 | h1
                · exfalso; apply hnotC; change (fun z => op.eval (fa z) (fb z)) ∈ consts
                  rw [ha, h1]; simp [consts]
                · exfalso; apply hnotC; change (fun z => op.eval (fa z) (fb z)) ∈ consts
                  rw [ha, h1]; simp [consts]
                · apply Finset.mem_union_left; apply Finset.mem_union_right
                  change (fun z => op.eval (fa z) (fb z)) ∈ U b; rw [ha, h1]; exact hfbU
                · apply Finset.mem_union_left; apply Finset.mem_union_right
                  change (fun z => op.eval (fa z) (fb z)) ∈ U b; rw [ha, h1]; exact hU_neg b fb hfbU
          · have hfaU : fa ∈ U a := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hfa_mem, haC⟩)
            by_cases hbC : fb ∈ consts
            · simp only [consts, Finset.mem_insert, Finset.mem_singleton] at hbC
              rcases hbC with hb | hb
              · rcases hunary false fa (fun t => op.eval t false) with h1 | h1 | h1 | h1
                · exfalso; apply hnotC; change (fun z => op.eval (fa z) (fb z)) ∈ consts
                  rw [hb, h1]; simp [consts]
                · exfalso; apply hnotC; change (fun z => op.eval (fa z) (fb z)) ∈ consts
                  rw [hb, h1]; simp [consts]
                · apply Finset.mem_union_left; apply Finset.mem_union_left
                  change (fun z => op.eval (fa z) (fb z)) ∈ U a; rw [hb, h1]; exact hfaU
                · apply Finset.mem_union_left; apply Finset.mem_union_left
                  change (fun z => op.eval (fa z) (fb z)) ∈ U a; rw [hb, h1]; exact hU_neg a fa hfaU
              · rcases hunary true fa (fun t => op.eval t true) with h1 | h1 | h1 | h1
                · exfalso; apply hnotC; change (fun z => op.eval (fa z) (fb z)) ∈ consts
                  rw [hb, h1]; simp [consts]
                · exfalso; apply hnotC; change (fun z => op.eval (fa z) (fb z)) ∈ consts
                  rw [hb, h1]; simp [consts]
                · apply Finset.mem_union_left; apply Finset.mem_union_left
                  change (fun z => op.eval (fa z) (fb z)) ∈ U a; rw [hb, h1]; exact hfaU
                · apply Finset.mem_union_left; apply Finset.mem_union_left
                  change (fun z => op.eval (fa z) (fb z)) ∈ U a; rw [hb, h1]; exact hU_neg a fa hfaU
            · have hfbU : fb ∈ U b := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hfb_mem, hbC⟩)
              exact Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨(fa, fb), Finset.mem_product.mpr ⟨hfaU, hfbU⟩, rfl⟩)
        intro f hf
        rcases Finset.mem_union.mp hf with h1 | h2
        · exact Finset.mem_union_left _ (hnc_sub h1)
        · rcases Finset.mem_image.mp h2 with ⟨g, hg, rfl⟩
          have hg' := hnc_sub hg
          rcases Finset.mem_union.mp hg' with hAB | hP
          · rcases Finset.mem_union.mp hAB with hA | hB
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ (hU_neg a g hA)))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (hU_neg b g hB)))
          · rcases Finset.mem_image.mp hP with ⟨q, hq, rfl⟩
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
      have hcard_step : (U (.gate op a b)).card ≤
          (U a).card + (U b).card + 2 * (U a).card * (U b).card := by
        let S1 := (U a ×ˢ U b).image (fun q => fun z => op.eval (q.1 z) (q.2 z))
        let S2 := (U a ×ˢ U b).image (fun q => negF (fun z => op.eval (q.1 z) (q.2 z)))
        have h1 : (U a ∪ U b ∪ S1 ∪ S2).card ≤ (U a ∪ U b ∪ S1).card + S2.card :=
          Finset.card_union_le _ _
        have h2 : (U a ∪ U b ∪ S1).card ≤ (U a ∪ U b).card + S1.card :=
          Finset.card_union_le _ _
        have h3 : (U a ∪ U b).card ≤ (U a).card + (U b).card :=
          Finset.card_union_le _ _
        have hc1 : S1.card ≤ (U a).card * (U b).card := by
          calc S1.card ≤ (U a ×ˢ U b).card := Finset.card_image_le
            _ = (U a).card * (U b).card := Finset.card_product _ _
        have hc2 : S2.card ≤ (U a).card * (U b).card := by
          calc S2.card ≤ (U a ×ˢ U b).card := Finset.card_image_le
            _ = (U a).card * (U b).card := Finset.card_product _ _
        have hsub' : (U (.gate op a b)).card ≤ (U a ∪ U b ∪ S1 ∪ S2).card :=
          Finset.card_le_card hcomb_sub
        linarith
      constructor
      · intro h0
        simp only [B2Formula.blockOcc] at h0
        have ha0 : a.blockOcc (yBlock F i) = 0 := by omega
        have hb0 : b.blockOcc (yBlock F i) = 0 := by omega
        rw [iha.1 ha0, ihb.1 hb0] at hcard_step
        exact Finset.card_eq_zero.mp (by simpa using hcard_step)
      · intro hpos
        simp only [B2Formula.blockOcc] at hpos ⊢
        by_cases ha0 : a.blockOcc (yBlock F i) = 0
        · have hb1 : 1 ≤ b.blockOcc (yBlock F i) := by omega
          rw [iha.1 ha0] at hcard_step
          have hstep : (U (.gate op a b)).card ≤ (U b).card := by simpa using hcard_step
          have ihb1 := ihb.2 hb1
          rw [ha0, Nat.zero_add]; omega
        · by_cases hb0 : b.blockOcc (yBlock F i) = 0
          · have ha1 : 1 ≤ a.blockOcc (yBlock F i) := by omega
            rw [ihb.1 hb0] at hcard_step
            have hstep : (U (.gate op a b)).card ≤ (U a).card := by simpa using hcard_step
            have iha1 := iha.2 ha1
            rw [hb0]; simp only [Nat.add_zero]; omega
          · have ha1 : 1 ≤ a.blockOcc (yBlock F i) := Nat.pos_of_ne_zero ha0
            have hb1 : 1 ≤ b.blockOcc (yBlock F i) := Nat.pos_of_ne_zero hb0
            have h2ab : (U (.gate op a b)).card + 1 ≤ 2 * ((U a).card + 1) * ((U b).card + 1) := by
              nlinarith
            have hmul : 2 * ((U a).card + 1) * ((U b).card + 1) ≤
                2 * 2 ^ (3 * a.blockOcc (yBlock F i) - 1) *
                  2 ^ (3 * b.blockOcc (yBlock F i) - 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 (iha.2 ha1)) (ihb.2 hb1)
            have hexp : 2 * 2 ^ (3 * a.blockOcc (yBlock F i) - 1) *
                  2 ^ (3 * b.blockOcc (yBlock F i) - 1) =
                2 ^ (3 * (a.blockOcc (yBlock F i) + b.blockOcc (yBlock F i)) - 1) := by
              calc 2 * 2 ^ (3 * a.blockOcc (yBlock F i) - 1) *
                      2 ^ (3 * b.blockOcc (yBlock F i) - 1)
                  = 2 ^ 1 * 2 ^ (3 * a.blockOcc (yBlock F i) - 1) *
                      2 ^ (3 * b.blockOcc (yBlock F i) - 1) := by ring
                _ = 2 ^ (1 + (3 * a.blockOcc (yBlock F i) - 1) +
                      (3 * b.blockOcc (yBlock F i) - 1)) := by rw [← Nat.pow_add, ← Nat.pow_add]
                _ = 2 ^ (3 * (a.blockOcc (yBlock F i) + b.blockOcc (yBlock F i)) - 1) := by
                    congr 1; omega
            exact le_trans h2ab (le_trans hmul (le_of_eq hexp))
  have hsub_all : b2BlockSubfuncs F i φ ⊆ consts ∪ U φ := by
    intro f hf
    by_cases hc : f ∈ consts
    · exact Finset.mem_union_left _ hc
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hf, hc⟩))
  have hcard_le : (b2BlockSubfuncs F i φ).card ≤ 2 + (U φ).card :=
    le_trans (Finset.card_le_card hsub_all)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right Finset.card_le_two _))
  by_cases h0 : φ.blockOcc (yBlock F i) = 0
  · rw [(hU_bound φ).1 h0] at hcard_le
    simp only [h0, mul_zero, Nat.zero_add, pow_one, Finset.card_empty, add_zero] at hcard_le ⊢
    exact hcard_le
  · have h1 := (hU_bound φ).2 (Nat.pos_of_ne_zero h0)
    have hpow : 2 ^ (3 * φ.blockOcc (yBlock F i) - 1) + 1 ≤ 2 ^ (3 * φ.blockOcc (yBlock F i) + 1) := by
      have hge1 : 1 ≤ 2 ^ (3 * φ.blockOcc (yBlock F i) - 1) := Nat.one_le_pow _ _ (by decide)
      have hstep : 2 ^ (3 * φ.blockOcc (yBlock F i) + 1) =
          4 * 2 ^ (3 * φ.blockOcc (yBlock F i) - 1) := by
        have heq : 3 * φ.blockOcc (yBlock F i) + 1 = (3 * φ.blockOcc (yBlock F i) - 1) + 2 := by omega
        rw [heq, Nat.pow_add]; ring
      omega
    omega

/-- **Section 4 Corollary (`CL '22`, General `B₂` Formulas — Restored Tight `n² / O(k)` Bound):**
using our circuit-fixed (`x`-independent) `Theorem 12` (`cl22_theorem12_avg_nechiporuk`), every
general `B2Formula (2 * n)` of leaf-size `s = φ.leafSize` satisfying `16 * s * k ≤ n ^ 2`
agrees with `cl22AndreevFn n k hk F` on at most
`1 / 2 + n / 2 ^ (k / 16) + 1 / 2 ^ (n / 8)` of inputs! -/
theorem cl22_section4_b2Formula_avg_lb {n k : Nat} (hk : 4 ≤ k) (h3k : 3 * k ≤ n)
    (F : ExactBlockFamily n k) (φ : B2Formula (2 * n))
    (hsize : 16 * φ.leafSize * k ≤ n ^ 2) :
    ((agreeCount (fun p : (Fin n → Bool) × (Fin n → Bool) => φ.eval (pairAssign p.1 p.2))
        (fun p => cl22AndreevFn n k hk F p.1 p.2) : ℝ) / (2 : ℝ) ^ (2 * n)) ≤
      1 / 2 + (n : ℝ) / (2 : ℝ) ^ (k / 16) + 1 / (2 : ℝ) ^ (n / 8) := by
  have hm_pos : 0 < n / k := Nat.div_pos (by omega) (by omega)
  obtain ⟨iStar, hiStar⟩ :=
    exists_light_block hm_pos (fun i => φ.blockOcc (yBlock F i)) (φ.sum_blockOcc_le F)
  have hn_le_2mk : n ≤ 2 * (n / k) * k := by
    have hmod := Nat.div_add_mod n k
    have hmlt := Nat.mod_lt n (by omega : 0 < k)
    have hcomm : n / k * k = k * (n / k) := Nat.mul_comm _ _
    have hge1 : k ≤ n / k * k := Nat.le_mul_of_pos_left k hm_pos
    nlinarith
  have hs0 : 8 * φ.blockOcc (yBlock F iStar) ≤ n := by
    have h1 : φ.blockOcc (yBlock F iStar) * n ≤ 2 * φ.leafSize * k := by
      calc φ.blockOcc (yBlock F iStar) * n
          ≤ φ.blockOcc (yBlock F iStar) * (2 * (n / k) * k) := Nat.mul_le_mul_left _ hn_le_2mk
        _ = 2 * (φ.blockOcc (yBlock F iStar) * (n / k)) * k := by ring
        _ ≤ 2 * φ.leafSize * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hiStar)
    have hmul : (8 * φ.blockOcc (yBlock F iStar)) * n ≤ n * n := by
      calc (8 * φ.blockOcc (yBlock F iStar)) * n = 8 * (φ.blockOcc (yBlock F iStar) * n) := by ring
        _ ≤ 8 * (2 * φ.leafSize * k) := Nat.mul_le_mul_left 8 h1
        _ = 16 * φ.leafSize * k := by ring
        _ ≤ n ^ 2 := hsize
        _ = n * n := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  have hH_le : (b2BlockSubfuncs F iStar φ).card ≤ 2 ^ (n / 2) := by
    have hexp : 3 * φ.blockOcc (yBlock F iStar) + 1 ≤ n / 2 := by omega
    exact le_trans (b2Formula_subfuncSet_card_le F iStar φ) (Nat.pow_le_pow_right (by decide) hexp)
  exact cl22_theorem12_avg_nechiporuk (by omega) hk h3k F (b2BlockSubfuncs F iStar φ) hH_le
    (fun x y => φ.eval (pairAssign x y))
    (fun x => ⟨iStar, fun y => Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩⟩)

/-- **Section 4 Corollary (`CL '22`, De Morgan Formulas `DMFormula`):**
immediate corollary of `cl22_section4_b2Formula_avg_lb` via `B2Formula.ofDMFormula`. -/
theorem cl22_section4_dmFormula_avg_lb {n k : Nat} (hk : 4 ≤ k) (h3k : 3 * k ≤ n)
    (F : ExactBlockFamily n k) (φ : DMFormula (2 * n))
    (hsize : 16 * φ.leafSize * k ≤ n ^ 2) :
    ((agreeCount (fun p : (Fin n → Bool) × (Fin n → Bool) => φ.eval (pairAssign p.1 p.2))
        (fun p => cl22AndreevFn n k hk F p.1 p.2) : ℝ) / (2 : ℝ) ^ (2 * n)) ≤
      1 / 2 + (n : ℝ) / (2 : ℝ) ^ (k / 16) + 1 / (2 : ℝ) ^ (n / 8) := by
  have ⟨hL, hE⟩ := B2Formula.ofDMFormula_spec φ
  have hagr :
      agreeCount (fun p : (Fin n → Bool) × (Fin n → Bool) => φ.eval (pairAssign p.1 p.2))
        (fun p => cl22AndreevFn n k hk F p.1 p.2) =
      agreeCount (fun p : (Fin n → Bool) × (Fin n → Bool) =>
          (B2Formula.ofDMFormula φ).eval (pairAssign p.1 p.2))
        (fun p => cl22AndreevFn n k hk F p.1 p.2) := by
    dsimp only [agreeCount]; congr 1; ext p; simp [hE]
  rw [hagr]
  exact cl22_section4_b2Formula_avg_lb hk h3k F (B2Formula.ofDMFormula φ) (by rw [hL]; exact hsize)

/-! ### `[CL22-E8]` Counterexample: Class-Uniform Dictionary Impossibility for Size-`n² / O(k)` Formulas -/

/-- The monotone `2`-DNF formula `⋁_{(u, v) ∈ E} (z_u ∧ z_v)` over `Fin k` induced by an undirected
graph `E ⊆ {(u, v) : Fin k × Fin k | u.1 < v.1}`. -/
def edgeListToDNF {n : Nat} : List (Fin n × Fin n) → DMFormula n
  | [] => .const false
  | (u, v) :: rest => .or (.and (.lit u true) (.lit v true)) (edgeListToDNF rest)

/-- Leaf size of `edgeListToDNF L` is exactly `2 * L.length`. -/
theorem edgeListToDNF_leafSize {n : Nat} : ∀ L : List (Fin n × Fin n),
    (edgeListToDNF L).leafSize = 2 * L.length
  | [] => rfl
  | (u, v) :: rest => by
    simp only [edgeListToDNF, DMFormula.leafSize, edgeListToDNF_leafSize rest, List.length_cons]
    omega

/-- Evaluation of `edgeListToDNF L` on `x`: `true` iff some edge `(u, v) ∈ L` has `x u = true ∧ x v = true`. -/
theorem edgeListToDNF_eval {n : Nat} : ∀ (L : List (Fin n × Fin n)) (x : Fin n → Bool),
    (edgeListToDNF L).eval x = true ↔ ∃ e ∈ L, x e.1 = true ∧ x e.2 = true
  | [], _ => by simp [edgeListToDNF, DMFormula.eval]
  | (u, v) :: rest, x => by
    simp only [edgeListToDNF, DMFormula.eval, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
      edgeListToDNF_eval rest, List.mem_cons, exists_eq_or_imp]

/-- Exact binomial lower bound: `T ^ T * Nat.choose M T ≥ (M - T) ^ T` whenever `T ≤ M`. -/
private theorem pow_mul_choose_ge : ∀ (T M : Nat), T ≤ M → (M - T) ^ T ≤ T ^ T * Nat.choose M T
  | 0, _, _ => by simp
  | T + 1, M, hle => by
    have hM1 : T ≤ M - 1 := by omega
    have ih := pow_mul_choose_ge T (M - 1) hM1
    have hrec : (T + 1) * Nat.choose M (T + 1) = M * Nat.choose (M - 1) T := by
      have h1 := Nat.add_one_mul_choose_eq (M - 1) T
      have hpos : M - 1 + 1 = M := by omega
      rw [hpos] at h1
      rw [Nat.mul_comm (T + 1), ← h1]
    have hpow_mono : T ^ T ≤ (T + 1) ^ T := Nat.pow_le_pow_left (Nat.le_succ T) T
    have hsub : M - (T + 1) = (M - 1) - T := by omega
    have hleM : M - (T + 1) ≤ M := Nat.sub_le _ _
    calc (M - (T + 1)) ^ (T + 1)
        = (M - (T + 1)) * ((M - 1) - T) ^ T := by rw [pow_succ', hsub]
      _ ≤ M * (T ^ T * Nat.choose (M - 1) T) := Nat.mul_le_mul hleM ih
      _ = T ^ T * (M * Nat.choose (M - 1) T) := by ring
      _ = T ^ T * ((T + 1) * Nat.choose M (T + 1)) := by rw [hrec]
      _ ≤ (T + 1) ^ T * ((T + 1) * Nat.choose M (T + 1)) :=
          Nat.mul_le_mul_right _ hpow_mono
      _ = (T + 1) ^ (T + 1) * Nat.choose M (T + 1) := by rw [pow_succ]; ring

/-- **`[CL22-E8]` Impossibility Theorem (Class-Uniform Dictionary Gap in `CL '22` §4 L789–824):**
for EVERY constant `d ≥ 1`, there exist `n, k` (`4 ≤ k ≤ n / 3`, with `n = 6 * k`, `6` blocks)
such that ANY single class-uniform dictionary `H` of `k`-variable functions covering every
monotone `2`-DNF formula (hence every `DMFormula n` and `B2Formula n`) of leaf-size `≤ n ^ 2 / (d * k)`
on at least one block of `stdBlockFamily n k` MUST satisfy `2 ^ (n / 2) < H.card`!

This formally refutes the class-uniform (`∃ H, ∀ C`) Remark and formula bullet at `CL '22` §4
L789–824, while `cl22_section4_b2Formula_avg_lb` above shows that repairing `Theorem 12` to allow a
circuit-fixed (`x`-independent) dictionary `H_C` restores the full `n² / O(k)` bound. -/
theorem cl22_e8_class_uniform_formula_dict_impossible (d : Nat) (hd : 1 ≤ d) :
    ∃ (n k : Nat), 4 ≤ k ∧ 3 * k ≤ n ∧
      ∀ H : Finset ((Fin k → Bool) → Bool),
        (∀ φ : DMFormula n, d * k * φ.leafSize ≤ n ^ 2 →
          ∃ i : Fin (n / k), ∀ y : Fin n → Bool,
            (fun z : Fin k → Bool => φ.eval (patchBlock (stdBlockFamily n k) i y z)) ∈ H) →
        2 ^ (n / 2) < H.card := by
  let k : Nat := 16 * 2 ^ d
  let n : Nat := 6 * k
  have hk4 : 4 ≤ k := by
    have : 2 ≤ 2 ^ d := by
      have h1 : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
      simpa using h1
    omega
  have h3k : 3 * k ≤ n := by omega
  refine ⟨n, k, hk4, h3k, fun H hcov => ?_⟩
  let m := n / k
  have hm6 : m = 6 := by
    dsimp only [m, n]
    rw [Nat.mul_div_cancel _ (by omega : 0 < k)]
  -- Set `T := 3 * k / d` edges per block (`12 * T ≤ 36 * k / d`, so total leaf-size across all 6
  -- blocks is `6 * (2 * T) = 12 * T ≤ n^2 / (d * k)`!).
  let T : Nat := 3 * k / d
  -- All ordered pairs `(u, v) : Fin k × Fin k` with `u.1 < v.1`.
  let allEdges : Finset (Fin k × Fin k) :=
    Finset.univ.filter fun p : Fin k × Fin k => p.1.1 < p.2.1
  have hallEdges_card : allEdges.card = k * (k - 1) / 2 := by
    have h2 : 2 * allEdges.card = k * (k - 1) := by
      let revEdges : Finset (Fin k × Fin k) :=
        Finset.univ.filter fun p : Fin k × Fin k => p.2.1 < p.1.1
      let diag : Finset (Fin k × Fin k) :=
        Finset.univ.filter fun p : Fin k × Fin k => p.1.1 = p.2.1
      have hrev_card : revEdges.card = allEdges.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ (fun _ _ _ _ h => by
          rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h2 h1) ?_
        · intro p hp; simp only [revEdges, allEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp
        · intro p hp
          refine ⟨(p.2, p.1), ?_, rfl⟩
          simp only [revEdges, allEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp
      have hdiag_card : diag.card = k := by
        have hbij : diag.card = (Finset.univ : Finset (Fin k)).card := by
          refine Finset.card_bij (fun p _ => p.1) ?_ (fun a ha b hb h => ?_) ?_
          · intro _ _; exact Finset.mem_univ _
          · have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            exact Prod.ext h (Fin.ext (by rw [← ha', ← hb']; exact congrArg Fin.val h))
          · intro u _
            exact ⟨(u, u), by simp [diag], rfl⟩
        rw [hbij]; simp
      have hpart : allEdges.card + revEdges.card + diag.card = k * k := by
        have h1 : allEdges.card + revEdges.card + diag.card =
            (Finset.univ : Finset (Fin k × Fin k)).card := by
          rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          have hsum1 : ∑ p : Fin k × Fin k,
              ((if p.1.1 < p.2.1 then 1 else 0) + (if p.2.1 < p.1.1 then 1 else 0) +
                (if p.1.1 = p.2.1 then 1 else 0)) = ∑ _p : Fin k × Fin k, 1 := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rcases lt_trichotomy p.1.1 p.2.1 with hlt | heq | hgt
            · have h1 : ¬ p.2.1 < p.1.1 := by omega
              have h2 : ¬ p.1.1 = p.2.1 := by omega
              rw [ite_eq_left hlt, ite_eq_right h1, ite_eq_right h2]
            · have h1 : ¬ p.1.1 < p.2.1 := by omega
              have h2 : ¬ p.2.1 < p.1.1 := by omega
              rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left heq]
            · have h1 : ¬ p.1.1 < p.2.1 := by omega
              have h2 : ¬ p.1.1 = p.2.1 := by omega
              rw [ite_eq_right h1, ite_eq_left hgt, ite_eq_right h2]
          rw [hsum1]; simp
        rw [h1]; simp
      have hkk : k * k = k * (k - 1) + k := by
        have : k = (k - 1) + 1 := by omega
        conv_lhs => rhs; rw [this]
        rw [Nat.mul_add, mul_one]
      omega
    omega
  -- Map each `T`-edge subset `E ∈ allEdges.powersetCard T` to its `k`-variable monotone `2`-DNF
  -- function `dnfFn E`.
  let dnfFn : Finset (Fin k × Fin k) → ((Fin k → Bool) → Bool) := fun E z =>
    decide (∃ e ∈ E, z e.1 = true ∧ z e.2 = true)
  -- `dnfFn` is injective on subsets of `allEdges`!
  have hdnf_inj : Set.InjOn dnfFn (allEdges.powersetCard T : Set (Finset (Fin k × Fin k))) := by
    intro E₁ hE₁ E₂ hE₂ hEq
    have hsub₁ := (Finset.mem_powersetCard.mp hE₁).1
    have hsub₂ := (Finset.mem_powersetCard.mp hE₂).1
    ext ⟨u, v⟩
    by_cases huv : u.1 < v.1
    · let z0 : Fin k → Bool := fun j => decide (j = u ∨ j = v)
      have hval := congrFun hEq z0
      have hiff : ∀ E ⊆ allEdges, (dnfFn E z0 = true ↔ (u, v) ∈ E) := by
        intro E hE
        dsimp only [dnfFn]
        rw [decide_eq_true_iff]
        constructor
        · rintro ⟨⟨a, b⟩, hab, ha, hb⟩
          have hab_lt : a.1 < b.1 := (Finset.mem_filter.mp (hE hab)).2
          simp only [z0, decide_eq_true_eq] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · omega
          · exact hab
          · omega
          · omega
        · intro hmem
          exact ⟨(u, v), hmem, by simp [z0], by simp [z0]⟩
      rw [← hiff E₁ hsub₁, ← hiff E₂ hsub₂, hval]
    · have hn1 : (u, v) ∉ E₁ := fun hm => huv (Finset.mem_filter.mp (hsub₁ hm)).2
      have hn2 : (u, v) ∉ E₂ := fun hm => huv (Finset.mem_filter.mp (hsub₂ hm)).2
      simp [hn1, hn2]
  -- Every `E ∈ allEdges.powersetCard T` produces a formula `φ_E` across all `6` blocks whose
  -- restriction on EVERY block `i` (with outer variables = `false`) is `dnfFn E`!
  have hdnf_in_H : ∀ E ∈ allEdges.powersetCard T, dnfFn E ∈ H := by
    intro E hE
    have hEcard : E.card = T := (Finset.mem_powersetCard.mp hE).2
    let edgesN : List (Fin n × Fin n) :=
      (List.finRange m).flatMap fun i =>
        E.toList.map fun p => ((stdBlockFamily n k).coord i p.1, (stdBlockFamily n k).coord i p.2)
    let φ : DMFormula n := edgeListToDNF edgesN
    have hlen : edgesN.length = m * T := by
      dsimp only [edgesN]
      rw [List.length_flatMap]
      have hmap : ((List.finRange m).map fun i =>
          (E.toList.map fun p => ((stdBlockFamily n k).coord i p.1,
            (stdBlockFamily n k).coord i p.2)).length) = List.replicate m T := by
        apply List.ext_getElem
        · simp
        · intro r hr1 _; simp [hEcard]
      rw [hmap, List.sum_replicate, smul_eq_mul]
    have hleaf : d * k * φ.leafSize ≤ n ^ 2 := by
      have hT : d * T ≤ 3 * k := Nat.mul_div_le (3 * k) d
      calc d * k * φ.leafSize = d * k * (2 * (m * T)) := by rw [edgeListToDNF_leafSize, hlen]
        _ = 12 * k * (d * T) := by rw [hm6]; ring
        _ ≤ 12 * k * (3 * k) := Nat.mul_le_mul_left (12 * k) hT
        _ = n ^ 2 := by dsimp only [n]; ring
    obtain ⟨iStar, hiStar⟩ := hcov φ hleaf
    have hmemH := hiStar (fun _ => false)
    have hEq_fn : (fun z : Fin k → Bool =>
        φ.eval (patchBlock (stdBlockFamily n k) iStar (fun _ => false) z)) = dnfFn E := by
      funext z
      apply Bool.eq_iff_iff.mpr
      rw [edgeListToDNF_eval]
      dsimp only [dnfFn]
      rw [decide_eq_true_iff]
      constructor
      · rintro ⟨⟨a, b⟩, hab, ha, hb⟩
        simp only [edgesN, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
          Finset.mem_toList] at hab
        rcases hab with ⟨i, ⟨u, v⟩, huv, hpair⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        by_cases hi : i = iStar
        · subst hi
          rw [(patchBlock_spec (stdBlockFamily n k) i _ z).1 u] at ha
          rw [(patchBlock_spec (stdBlockFamily n k) i _ z).1 v] at hb
          exact ⟨(u, v), huv, ha, hb⟩
        · have hout : (stdBlockFamily n k).coord i u ∉ (stdBlockFamily n k).block iStar := by
            intro hm
            rcases Finset.mem_image.mp hm with ⟨j', _, hEq⟩
            exact hi (congrArg Prod.fst (@(stdBlockFamily n k).coord_inj (i, u) (iStar, j') hEq.symm))
          rw [(patchBlock_spec (stdBlockFamily n k) iStar _ z).2 _ hout] at ha
          exact Bool.noConfusion ha
      · rintro ⟨⟨u, v⟩, huv, hu, hv⟩
        refine ⟨((stdBlockFamily n k).coord iStar u, (stdBlockFamily n k).coord iStar v), ?_, ?_, ?_⟩
        · simp only [edgesN, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
            Finset.mem_toList]
          exact ⟨iStar, (u, v), huv, rfl⟩
        · rw [(patchBlock_spec (stdBlockFamily n k) iStar _ z).1 u]; exact hu
        · rw [(patchBlock_spec (stdBlockFamily n k) iStar _ z).1 v]; exact hv
    rw [hEq_fn] at hmemH
    exact hmemH
  have hchoose_le : Nat.choose (k * (k - 1) / 2) T ≤ H.card := by
    calc Nat.choose (k * (k - 1) / 2) T
        = (allEdges.powersetCard T).card := by rw [Finset.card_powersetCard, hallEdges_card]
      _ = ((allEdges.powersetCard T).image dnfFn).card :=
          (Finset.card_image_of_injOn hdnf_inj).symm
      _ ≤ H.card := Finset.card_le_card (by
          intro f hf; rcases Finset.mem_image.mp hf with ⟨E, hE, rfl⟩; exact hdnf_in_H E hE)
  -- Prove `2 ^ (n / 2) < Nat.choose (k * (k - 1) / 2) T` via `(M - T)^T ≤ T^T * choose M T`.
  have h2M : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
    have heven : Even k := ⟨8 * 2 ^ d, by dsimp only [k]; ring⟩
    rcases heven with ⟨q, hq⟩
    have : k * (k - 1) = 2 * (q * (k - 1)) := by rw [hq]; ring
    rw [this, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hkey : 2 * (2 ^ (d + 1) * T + T) ≤ k * (k - 1) := by
    have h2d_ge2 : 2 ≤ 2 ^ d := by
      have h1 : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
      simpa using h1
    have hT_d : d * T ≤ 3 * k := Nat.mul_div_le (3 * k) d
    by_cases hd1 : d = 1
    · subst hd1
      have : k = 32 := by decide
      have : T = 96 := by decide
      omega
    · have hd2 : 2 ≤ d := by omega
      have hT2 : 2 * T ≤ 3 * k := by
        calc 2 * T ≤ d * T := Nat.mul_le_mul_right T hd2
          _ ≤ 3 * k := hT_d
      have hpow_succ : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; ring
      have hk1 : 15 * 2 ^ d ≤ k - 1 := by dsimp only [k]; omega
      calc 2 * (2 ^ (d + 1) * T + T)
          = (2 * 2 ^ d + 1) * (2 * T) := by rw [hpow_succ]; ring
        _ ≤ (2 * 2 ^ d + 1) * (3 * k) := Nat.mul_le_mul_left _ hT2
        _ = k * (6 * 2 ^ d + 3) := by ring
        _ ≤ k * (15 * 2 ^ d) := Nat.mul_le_mul_left k (by omega)
        _ ≤ k * (k - 1) := Nat.mul_le_mul_left k hk1
  have hM_ge : 2 ^ (d + 1) * T ≤ k * (k - 1) / 2 - T := by omega
  have hT_le_M : T ≤ k * (k - 1) / 2 := by omega
  have hchoose_lb : (2 ^ (d + 1)) ^ T ≤ Nat.choose (k * (k - 1) / 2) T := by
    have h1 := pow_mul_choose_ge T (k * (k - 1) / 2) hT_le_M
    have h2 : (2 ^ (d + 1) * T) ^ T ≤ (k * (k - 1) / 2 - T) ^ T :=
      Nat.pow_le_pow_left hM_ge T
    rw [Nat.mul_pow, Nat.mul_comm ((2 ^ (d + 1)) ^ T)] at h2
    have hTpos : 0 < T ^ T := Nat.pow_pos (by
      have h2d_gt : d < 2 ^ d := Nat.lt_two_pow_self
      exact Nat.div_pos (by dsimp only [k]; omega) hd)
    exact Nat.le_of_mul_le_mul_left (le_trans h2 h1) hTpos
  have hexp_gt : n / 2 < (d + 1) * T := by
    have hmod := Nat.div_add_mod (3 * k) d
    have hmlt := Nat.mod_lt (3 * k) hd
    have hT_ge : d ≤ T := by
      have hsq : ∀ m : Nat, m * m ≤ 4 * 2 ^ m := by
        intro m; induction m with
        | zero => decide
        | succ m ihm =>
          rw [Nat.pow_succ]
          by_cases hm : m ≤ 2
          · interval_cases m <;> decide
          · nlinarith
      have hdd : d * d ≤ 3 * k := by have := hsq d; dsimp only [k]; omega
      exact (Nat.le_div_iff_mul_le hd).mpr hdd
    have hn2 : n / 2 = 3 * k := by dsimp only [n]; omega
    have hmul_comm : (d + 1) * T = d * T + T := by rw [Nat.add_mul, one_mul]
    dsimp only [T] at hT_ge hmul_comm ⊢
    omega
  have hpow_gt : 2 ^ (n / 2) < (2 ^ (d + 1)) ^ T := by
    rw [← Nat.pow_mul]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) hexp_gt
  omega

end PNP.CL22AvgCaseCorollariesCore
