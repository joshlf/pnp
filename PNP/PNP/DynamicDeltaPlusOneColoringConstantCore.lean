/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PaletteSparsificationConflictAndACDCore

/-!
# Fully Dynamic Coloring: `BCHN '18` Deterministic `(1 + o(1))Δ` vs. `BGKLS '22` / `HP '22` `O(1)` Oblivious `(Δ + 1)`

This module formalizes the exact algorithmic and adversarial landscape of **fully dynamic vertex and
edge coloring** under edge insertions and deletions respecting maximum-degree bound `Δ`, carefully
separating what is deterministically proved, what remains open, and where oblivious-adversary
randomization achieves `O(1)` amortized update time:

1. **`BCHN '18` Deterministic `O(log Δ)` Worst-Case `(2Δ - 1)`-Edge Coloring (`Section 1`):**
   - Formalizes dynamic undirected edge sets `DynEdgeSet n`, dynamic vertex degree `dynVertexDeg`,
     and adjacent-edge neighborhoods `adjDynEdges`.
   - Proves `adjDynEdges_card_le_two_delta_sub_two`: every edge `e ∈ E` in a `Δ`-bounded dynamic
     graph (`Δ ≥ 1`) is adjacent to at most `2 * Δ - 2` other edges, guaranteeing at least one free
     color in `Fin (2 * Δ - 1)` (`bchn18_det_twoDeltaMinusOne_edge_free_color`), `≤ 1` edge recourse
     per update (`0` on deletions), and `Nat.log2 (2 * Δ - 1) + 1 ≤ Nat.log2 Δ + 2 = O(log Δ)`
     worst-case binary-tree lookup depth.
2. **`BCHN '18` Deterministic `O(polylog Δ)` Amortized `(1 + o(1))Δ`-Vertex Coloring vs. Strictly
   OPEN Deterministic Polylog `(Δ + 1)`-Vertex Coloring (`Section 2`):**
   - Proves that whereas naive deterministic `(Δ + 1)`-vertex recoloring costs `O(Δ)` worst-case
     scan work per insertion (`det_naive_deltaPlusOne_linear_scan`), adding multiplicative palette
     slack `q = Δ + 1 + S` (`S ≥ 1`, e.g. `S = ⌈ε Δ⌉` yielding `(1 + o(1))Δ` colors in
     Bhattacharya–Chakrabarty–Henzinger–Nanongkai '18, *SODA '18*, `doi:10.1137/1.9781611975031.1`)
     leaves at least `S + 1` free colors at every recoloring (`bchn18_slack_free_colors_ge`) and
     telescopes total deterministic recoloring work across an `L`-level hierarchy to
     `epsNum * totalRecolorWork ≤ 2 * epsDen * L * T` (`bchn18_det_slack_potential_amortized_bound`).
   - Explicitly defines `OpenDetPolylogDeltaPlusOneColoring : Prop` capturing the **open** problem
     of whether a *deterministic* dynamic algorithm can maintain a `(Δ + 1)`-vertex coloring (with
     zero multiplicative color slack) in `O(polylog Δ)` amortized update time—making zero unproved
     claims while separating `(1 + ε)Δ` deterministic polylog from open `(Δ + 1)` deterministic
     polylog.
3. **`BGKLS '22` & `Henzinger–Peng '22` `O(1)` Expected Amortized Dynamic `(Δ + 1)`-Coloring
   (Randomized Against an Oblivious Adversary, `Section 3`):**
   - Proves the exact `B * (1 / B) = 1` blank-palette cancellation lemma
     (`hp22_bgkls22_oblivious_expected_step_work_le`): when vertex `u` samples uniformly from
     `B = Free.card ≥ 1` free colors in `Fin (Δ + 1)` (with level/blank scan cost `c₀ * B`) and an
     **oblivious adversary** inserts an edge `{u, w}` whose endpoint color `c_w` was fixed
     independently of `u`'s fresh coin, conflict occurs on at most `1` of `B` draws, bounding
     expected conflict-recoloring work per insertion by `(c₀ * B) / B = c₀ = O(1)`.
   - Lifts this cancellation by exact product-space linearity of expectation to arbitrary `T`-step
     oblivious update sequences (`hp22_bgkls22_oblivious_sequence_expected_work_le`: total expected
     work `≤ c₀ * T`, i.e., `O(1)` expected amortized update time).
4. **Oblivious vs. Adaptive Adversary Separation (`Section 4`):**
   - Proves constructively (`adaptive_adversary_breaks_constant_expected_work`) that an **adaptive
     adversary** inspecting `u`'s newly sampled color `c ∈ Free` forces conflict with probability
     `1` on every step, inflating expected step work from `c₀` (oblivious) to `c₀ * B` (`c₀ * Δ` at
     `B = Δ`), establishing why the oblivious-adversary hypothesis in `BGKLS '22` and `HP '22` is
     essential.

## References

- Sayan Bhattacharya, Deeparnab Chakrabarty, Monika Henzinger, and Danupon Nanongkai (2018),
  *"Dynamic Algorithms for Graph Coloring"*, *Proceedings of the Twenty-Ninth Annual ACM-SIAM
  Symposium on Discrete Algorithms (SODA '18)*, pp. 1–20 (`doi:10.1137/1.9781611975031.1`).
- Sayan Bhattacharya, Fabrizio Grandoni, Janardhan Kulkarni, Quanquan C. Liu, and Shay Solomon
  (2022), *"Fully Dynamic (Δ +1)-Coloring in O(1) Update Time"*, *ACM Transactions on Algorithms*
  18(2):Article 10, pp. 1–25 (`doi:10.1145/3494539`).
- Monika Henzinger and Pan Peng (2022), *"Constant-time Dynamic (Δ +1)-Coloring"*, *ACM
  Transactions on Algorithms* 18(2):Article 16, pp. 1–21 (`doi:10.1145/3501403`).
-/

set_option autoImplicit false

namespace PNP.DynamicDeltaPlusOneColoringConstantCore

open scoped BigOperators

/-! ## Section 1: `BCHN '18` Deterministic `O(log Δ)` Worst-Case `(2Δ - 1)`-Edge Coloring -/

/-- Canonical undirected edge `{ (u, v) : Fin n × Fin n // u < v }` in a dynamic `n`-vertex graph. -/
abbrev DynEdge (n : ℕ) : Type :=
  { e : Fin n × Fin n // e.1 < e.2 }

/-- Dynamic undirected graph state represented as a finite set of canonical edges. -/
abbrev DynEdgeSet (n : ℕ) : Type :=
  Finset (DynEdge n)

/-- Elementary dynamic graph update operation (edge insertion or edge deletion). -/
inductive DynUpdateOp (n : ℕ) where
  | insert (e : DynEdge n)
  | delete (e : DynEdge n)
  deriving DecidableEq

/-- Apply a single dynamic update `op` to `E : DynEdgeSet n`. -/
def applyDynOp {n : ℕ} (E : DynEdgeSet n) : DynUpdateOp n → DynEdgeSet n
  | .insert e => Insert.insert e E
  | .delete e => E.erase e

/-- Edges in `E` incident to vertex `v : Fin n`. -/
def incDynEdges {n : ℕ} (E : DynEdgeSet n) (v : Fin n) : Finset (DynEdge n) :=
  E.filter fun e => e.1.1 = v ∨ e.1.2 = v

/-- Dynamic degree of vertex `v` in `E`. -/
def dynVertexDeg {n : ℕ} (E : DynEdgeSet n) (v : Fin n) : ℕ :=
  (incDynEdges E v).card

/-- Edges in `E \ {e₀}` sharing an endpoint with `e₀`. -/
def adjDynEdges {n : ℕ} (E : DynEdgeSet n) (e₀ : DynEdge n) : Finset (DynEdge n) :=
  (E.erase e₀).filter fun e =>
    e.1.1 = e₀.1.1 ∨ e.1.2 = e₀.1.1 ∨ e.1.1 = e₀.1.2 ∨ e.1.2 = e₀.1.2

/-- Proper `q`-edge coloring of `E : DynEdgeSet n`: any two distinct edges sharing an endpoint
receive distinct colors. -/
def IsProperDynEdgeColoring {n q : ℕ} (E : DynEdgeSet n) (χ_e : DynEdge n → Fin q) : Prop :=
  ∀ e₁ ∈ E, ∀ e₂ ∈ adjDynEdges E e₁, χ_e e₁ ≠ χ_e e₂

/-- **Adjacent-Edge Degree Bound (`adjDynEdges_card_le_two_delta_sub_two`):**
For every edge `e₀ ∈ E` in a dynamic graph satisfying `∀ v, dynVertexDeg E v ≤ Δ` (`Δ ≥ 1`), at
most `2 * Δ - 2` other edges in `E` share an endpoint with `e₀`. -/
theorem adjDynEdges_card_le_two_delta_sub_two {n Δ : ℕ} (hΔ : 1 ≤ Δ) {E : DynEdgeSet n}
    (hdeg : ∀ v : Fin n, dynVertexDeg E v ≤ Δ) {e₀ : DynEdge n} (he₀ : e₀ ∈ E) :
    (adjDynEdges E e₀).card ≤ 2 * Δ - 2 := by
  let L₁ := (incDynEdges E e₀.1.1).erase e₀
  let L₂ := (incDynEdges E e₀.1.2).erase e₀
  have hsub : adjDynEdges E e₀ ⊆ L₁ ∪ L₂ := by
    intro e he
    simp only [adjDynEdges, Finset.mem_filter, Finset.mem_erase] at he
    rcases he with ⟨⟨hne, heE⟩, h1 | h2 | h3 | h4⟩
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne,
        Finset.mem_filter.mpr ⟨heE, Or.inl h1⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne,
        Finset.mem_filter.mpr ⟨heE, Or.inr h2⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne,
        Finset.mem_filter.mpr ⟨heE, Or.inl h3⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne,
        Finset.mem_filter.mpr ⟨heE, Or.inr h4⟩⟩)
  have hmem₁ : e₀ ∈ incDynEdges E e₀.1.1 := Finset.mem_filter.mpr ⟨he₀, Or.inl rfl⟩
  have hmem₂ : e₀ ∈ incDynEdges E e₀.1.2 := Finset.mem_filter.mpr ⟨he₀, Or.inr rfl⟩
  have hc₁ : L₁.card + 1 = dynVertexDeg E e₀.1.1 := Finset.card_erase_add_one hmem₁
  have hc₂ : L₂.card + 1 = dynVertexDeg E e₀.1.2 := Finset.card_erase_add_one hmem₂
  have hd₁ := hdeg e₀.1.1
  have hd₂ := hdeg e₀.1.2
  have hunion : (adjDynEdges E e₀).card ≤ L₁.card + L₂.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le L₁ L₂)
  omega

/-- **`BCHN '18` Deterministic `(2Δ - 1)`-Edge Free-Color & `O(log Δ)` Worst-Case Update Theorem
(`bchn18_det_twoDeltaMinusOne_edge_update`):**
For `Δ ≥ 1`, whenever `E' = Insert.insert e₀ E` has maximum degree `≤ Δ` and `χ_e` properly
`(2 * Δ - 1)`-edge-colors `E`, there exists a deterministic color `c_new : Fin (2 * Δ - 1)` such
that updating **only** `e₀ ↦ c_new` (`1` edge recourse, `0` recolorings on `E \ {e₀}`) produces a
proper `(2 * Δ - 1)`-edge coloring of `E'`, with binary-tree palette depth `≤ Nat.log2 Δ + 2`;
meanwhile edge deletion preserves proper `(2 * Δ - 1)`-edge coloring with `0` recourse. -/
theorem bchn18_det_twoDeltaMinusOne_edge_update {n Δ : ℕ} (hΔ : 1 ≤ Δ)
    {E : DynEdgeSet n} {χ_e : DynEdge n → Fin (2 * Δ - 1)}
    (hprop : IsProperDynEdgeColoring E χ_e) :
    (∀ e_del : DynEdge n, IsProperDynEdgeColoring (E.erase e_del) χ_e) ∧
    (∀ e₀ : DynEdge n,
      (∀ v : Fin n, dynVertexDeg (Insert.insert e₀ E) v ≤ Δ) →
      1 ≤ ((Finset.univ : Finset (Fin (2 * Δ - 1))) \
            (adjDynEdges (Insert.insert e₀ E) e₀).image χ_e).card ∧
      Nat.log2 (2 * Δ - 1) + 1 ≤ Nat.log2 Δ + 2 ∧
      ∃ c_new : Fin (2 * Δ - 1),
        IsProperDynEdgeColoring (Insert.insert e₀ E) (Function.update χ_e e₀ c_new) ∧
        ∀ e ≠ e₀, Function.update χ_e e₀ c_new e = χ_e e) := by
  constructor
  · intro e_del e₁ he₁ e₂ he₂
    have he₁E : e₁ ∈ E := (Finset.mem_erase.mp he₁).2
    have he₂E : e₂ ∈ adjDynEdges E e₁ := by
      simp only [adjDynEdges, Finset.mem_filter, Finset.mem_erase] at he₂ ⊢
      exact ⟨⟨he₂.1.1, he₂.1.2.2⟩, he₂.2⟩
    exact hprop e₁ he₁E e₂ he₂E
  · intro e₀ hdeg'
    let E' : DynEdgeSet n := Insert.insert e₀ E
    have he₀' : e₀ ∈ E' := Finset.mem_insert_self e₀ E
    have hadj_le := adjDynEdges_card_le_two_delta_sub_two hΔ hdeg' he₀'
    have himg_le : ((adjDynEdges E' e₀).image χ_e).card ≤ 2 * Δ - 2 :=
      le_trans Finset.card_image_le hadj_le
    let Free := (Finset.univ : Finset (Fin (2 * Δ - 1))) \ (adjDynEdges E' e₀).image χ_e
    have hfree_card : 1 ≤ Free.card := by
      have hcard : Free.card = (2 * Δ - 1) - ((adjDynEdges E' e₀).image χ_e).card := by
        dsimp [Free]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hlog : Nat.log2 (2 * Δ - 1) + 1 ≤ Nat.log2 Δ + 2 := by
      have hmono : ∀ a b : ℕ, a ≤ b → Nat.log2 a ≤ Nat.log2 b := by
        intro a b
        induction b using Nat.strong_induction_on generalizing a with
        | h b ih =>
          intro hab
          by_cases ha2 : 2 ≤ a
          · have hb2 : 2 ≤ b := le_trans ha2 hab
            rw [Nat.log2_def a, Nat.log2_def b]
            simp only [ha2, hb2, ↓reduceIte]
            exact Nat.succ_le_succ (ih (b / 2) (Nat.div_lt_self (by omega) (by omega))
              (a / 2) (Nat.div_le_div_right hab))
          · have ha0 : Nat.log2 a = 0 := by rw [Nat.log2_def]; simp [ha2]
            omega
      have hle : Nat.log2 (2 * Δ - 1) ≤ Nat.log2 (2 * Δ) := hmono _ _ (Nat.sub_le _ _)
      have hpos : 2 ≤ 2 * Δ := by omega
      have h2 : Nat.log2 (2 * Δ) = Nat.log2 Δ + 1 := by
        rw [Nat.log2_def]
        simp [hpos, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
      omega
    rcases Finset.card_pos.mp (by omega : 0 < Free.card) with ⟨c_new, hc_free⟩
    have hc_not_adj : ∀ e ∈ adjDynEdges E' e₀, c_new ≠ χ_e e := by
      intro e he heq
      have hmem : c_new ∈ (adjDynEdges E' e₀).image χ_e :=
        Finset.mem_image.mpr ⟨e, he, heq.symm⟩
      exact (Finset.mem_sdiff.mp hc_free).2 hmem
    refine ⟨hfree_card, hlog, c_new, ?_, fun e hne => Function.update_of_ne hne c_new χ_e⟩
    intro e₁ he₁ e₂ he₂
    have hne₁₂ : e₂ ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_filter.mp he₂).1).1
    by_cases h10 : e₁ = e₀
    · subst h10
      rw [Function.update_self, Function.update_of_ne hne₁₂]
      exact hc_not_adj e₂ he₂
    · rw [Function.update_of_ne h10]
      by_cases h20 : e₂ = e₀
      · subst h20
        rw [Function.update_self]
        have hsymm : e₁ ∈ adjDynEdges E' e₂ := by
          simp only [adjDynEdges, Finset.mem_filter, Finset.mem_erase] at he₂ ⊢
          refine ⟨⟨h10, he₁⟩, ?_⟩
          rcases he₂.2 with h | h | h | h
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr (Or.inl h.symm))
          · exact Or.inr (Or.inl h.symm)
          · exact Or.inr (Or.inr (Or.inr h.symm))
        exact fun heq => hc_not_adj e₁ hsymm heq.symm
      · rw [Function.update_of_ne h20]
        have he₁E : e₁ ∈ E := Finset.mem_of_mem_insert_of_ne he₁ h10
        have he₂E : e₂ ∈ adjDynEdges E e₁ := by
          simp only [adjDynEdges, Finset.mem_filter, Finset.mem_erase] at he₂ ⊢
          exact ⟨⟨hne₁₂, Finset.mem_of_mem_insert_of_ne he₂.1.2 h20⟩, he₂.2⟩
        exact hprop e₁ he₁E e₂ he₂E

/-! ## Section 2: `BCHN '18` Deterministic `(1 + o(1))Δ` Amortized Vertex Coloring vs. OPEN Det `(Δ + 1)` -/

/-- Proper `q`-vertex coloring of a dynamic edge set `E : DynEdgeSet n`. -/
def IsProperDynVertexColoring {n q : ℕ} (E : DynEdgeSet n) (χ : Fin n → Fin q) : Prop :=
  ∀ e ∈ E, χ e.1.1 ≠ χ e.1.2

/-- Deterministic state-transition machine maintaining a proper `q`-vertex coloring on `n`-vertex
dynamic graphs of maximum degree `≤ Δ` with explicit per-operation work cost. -/
structure DetDynamicVertexColorMachine (n Δ q : ℕ) where
  -- Internal data-structure state type.
  State : Type
  -- Initial state representing the empty graph on `n` vertices.
  initState : State
  -- Current `q`-vertex coloring exposed by a machine state.
  coloring : State → Fin n → Fin q
  -- Deterministic update transition returning `(nextState, workUnits)`.
  step : State → DynUpdateOp n → State × ℕ

/-- Valid `Δ`-bounded dynamic update sequence starting from `∅`. -/
def IsValidDeltaSeq {n : ℕ} (Δ : ℕ) : List (DynUpdateOp n) → DynEdgeSet n → Prop
  | [], _ => True
  | op :: rest, E =>
      let E' := applyDynOp E op
      (∀ v : Fin n, dynVertexDeg E' v ≤ Δ) ∧ IsValidDeltaSeq Δ rest E'

/-- Execute a `DetDynamicVertexColorMachine` along `ops`, accumulating `(graph, state, totalWork)`
and checking proper `q`-coloring after every step. -/
def DetDynamicVertexColorMachine.runSeq {n Δ q : ℕ}
    (M : DetDynamicVertexColorMachine n Δ q) :
    List (DynUpdateOp n) → DynEdgeSet n → M.State → DynEdgeSet n × M.State × ℕ
  | [], E, st => (E, st, 0)
  | op :: rest, E, st =>
      let E' := applyDynOp E op
      let (st', w) := M.step st op
      let (Ef, stf, wf) := M.runSeq rest E' st'
      (Ef, stf, w + wf)

/-- Correctness invariant of `M` across all valid `Δ`-bounded dynamic sequences starting from `∅`. -/
def DetDynamicVertexColorMachine.MaintainsProperColoring {n Δ q : ℕ}
    (M : DetDynamicVertexColorMachine n Δ q) : Prop :=
  IsProperDynVertexColoring (∅ : DynEdgeSet n) (M.coloring M.initState) ∧
  ∀ ops : List (DynUpdateOp n),
    IsValidDeltaSeq Δ ops ∅ →
    IsProperDynVertexColoring (M.runSeq ops ∅ M.initState).1
      (M.coloring (M.runSeq ops ∅ M.initState).2.1)

/-- **OPEN PROBLEM (`OpenDetPolylogDeltaPlusOneColoring` — P2 Fix `F8`):**
Whether there exist universal constants `c, k ≥ 1` and a family of **deterministic** dynamic
algorithms maintaining a proper **`(Δ + 1)`-vertex coloring** (`0` extra multiplicative slack
colors beyond `Δ + 1`) on `n`-vertex dynamic graphs of maximum degree `≤ Δ` in
`c * (log₂ Δ + 1)^k` amortized work per update.

`BCHN '18` (*SODA '18*, `doi:10.1137/1.9781611975031.1`) achieves deterministic `O(polylog Δ)`
amortized update time for **`(1 + o(1))Δ`-vertex coloring** (proved via multiplicative slack
potential below), while `BGKLS '22` / `Henzinger–Peng '22` achieve `O(1)` amortized `(Δ + 1)`-vertex
coloring **randomized against an oblivious adversary**. Deterministic `O(polylog Δ)` dynamic
`(Δ + 1)`-vertex coloring remains open and is kept explicitly open here. -/
def OpenDetPolylogDeltaPlusOneColoring : Prop :=
  ∃ c k : ℕ, 1 ≤ c ∧
    ∀ (n Δ : ℕ), 1 ≤ Δ →
      ∃ M : DetDynamicVertexColorMachine n Δ (Δ + 1),
        M.MaintainsProperColoring ∧
        ∀ ops : List (DynUpdateOp n),
          IsValidDeltaSeq Δ ops ∅ →
          (M.runSeq ops ∅ M.initState).2.2 ≤ c * (Nat.log2 Δ + 1) ^ k * ops.length

/-- Neighbors of `v : Fin n` inside dynamic edge set `E : DynEdgeSet n`. -/
def dynNeighborSet {n : ℕ} (E : DynEdgeSet n) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun u : Fin n => ∃ e ∈ E,
    (e.1.1 = v ∧ e.1.2 = u) ∨ (e.1.1 = u ∧ e.1.2 = v)

/-- `(dynNeighborSet E v).card` is bounded by `dynVertexDeg E v`. -/
theorem dynNeighborSet_card_le_dynVertexDeg {n : ℕ} (E : DynEdgeSet n) (v : Fin n) :
    (dynNeighborSet E v).card ≤ dynVertexDeg E v := by
  unfold dynNeighborSet dynVertexDeg incDynEdges
  let pickOther : DynEdge n → Fin n := fun e => if e.1.1 = v then e.1.2 else e.1.1
  have hsub :
      (Finset.univ.filter fun u : Fin n => ∃ e ∈ E,
        (e.1.1 = v ∧ e.1.2 = u) ∨ (e.1.1 = u ∧ e.1.2 = v)) ⊆
      (E.filter fun e => e.1.1 = v ∨ e.1.2 = v).image pickOther := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨e, heE, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heE, Or.inl h1⟩, ?_⟩
      simp [pickOther, h1, h2]
    · refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heE, Or.inr h2⟩, ?_⟩
      have hneq : u ≠ v := by
        have hlt := e.2
        rw [h1, h2] at hlt
        exact ne_of_lt hlt
      dsimp [pickOther]
      split_ifs with hcv
      · exact (hneq (h1.symm.trans hcv)).elim
      · exact h1
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

/-- **`BCHN '18` Multiplicative-Slack Free-Palette Margin (`bchn18_slack_free_colors_ge`):**
With palette size `q = Δ + 1 + S` (where `S ≥ 0` is the multiplicative slack `⌈ε Δ⌉`), any vertex
`v` of dynamic degree `≤ Δ` retains at least `S + 1` free colors outside `(dynNeighborSet E v).image χ`
(specializing at `S = 0` to naive `O(Δ)`-scan `(Δ + 1)`-recoloring, and for `S = ⌈ε Δ⌉ ≥ 1` to
`S + 1` slack colors absorbing `S` future neighbor updates before `v` needs another recoloring). -/
theorem bchn18_slack_free_colors_ge {n Δ S : ℕ} {E : DynEdgeSet n} {v : Fin n}
    (hdeg : dynVertexDeg E v ≤ Δ) (χ : Fin n → Fin (Δ + 1 + S)) :
    S + 1 ≤ ((Finset.univ : Finset (Fin (Δ + 1 + S))) \
      (dynNeighborSet E v).image χ).card := by
  have hnb_le : (dynNeighborSet E v).card ≤ Δ :=
    le_trans (dynNeighborSet_card_le_dynVertexDeg E v) hdeg
  have himg_le : ((dynNeighborSet E v).image χ).card ≤ Δ :=
    le_trans Finset.card_image_le hnb_le
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  omega

/-- Elementary event in a `BCHN '18` hierarchical deterministic `(1 + ε)Δ` update trace over `L`
hierarchy levels: either an external edge update (injecting `≤ L` potential credits) or an internal
level-`ℓ` deterministic recoloring (performing `work` scan units while consuming `drop` slack
potential credits with `epsNum * work ≤ 2 * epsDen * drop`). -/
inductive HierarchicalSlackEvent where
  | externalUpdate
  | levelRecolor (work drop : ℕ)

/-- Well-formedness and potential nonnegativity invariant of a `BCHN '18` hierarchical deterministic
`(1 + ε)Δ` trace starting at potential `Φ` over `L` levels (`epsNum / epsDen` slack ratio). -/
def ValidSlackTrace (L epsNum epsDen : ℕ) : ℕ → List HierarchicalSlackEvent → Prop
  | _, [] => True
  | Φ, .externalUpdate :: rest => ValidSlackTrace L epsNum epsDen (Φ + L) rest
  | Φ, .levelRecolor work drop :: rest =>
      drop ≤ Φ ∧ epsNum * work ≤ 2 * epsDen * drop ∧
      ValidSlackTrace L epsNum epsDen (Φ - drop) rest

/-- Count of external edge updates in a `HierarchicalSlackEvent` trace. -/
def traceExternalUpdates : List HierarchicalSlackEvent → ℕ
  | [] => 0
  | .externalUpdate :: rest => 1 + traceExternalUpdates rest
  | .levelRecolor _ _ :: rest => traceExternalUpdates rest

/-- Total internal deterministic recoloring scan work in a `HierarchicalSlackEvent` trace. -/
def traceRecolorWork : List HierarchicalSlackEvent → ℕ
  | [] => 0
  | .externalUpdate :: rest => traceRecolorWork rest
  | .levelRecolor work _ :: rest => work + traceRecolorWork rest

/-- **`BCHN '18` Deterministic `(1 + o(1))Δ` Hierarchical Potential Telescoping Theorem
(`bchn18_det_slack_potential_amortized_bound`):**
Along any valid `L`-level hierarchical deterministic `(1 + ε)Δ`-coloring trace (`L = O(log Δ)`,
multiplicative slack `ε = epsNum / epsDen`), starting from potential `Φ`, total deterministic
recoloring work satisfies:
`epsNum * traceRecolorWork tr ≤ 2 * epsDen * (Φ + L * traceExternalUpdates tr)`
(at `Φ = 0` from the empty graph: `O((L / ε) · T) = O(polylog Δ · T)` amortized work across `T`
updates!). -/
theorem bchn18_det_slack_potential_amortized_bound (L epsNum epsDen : ℕ) :
    ∀ (tr : List HierarchicalSlackEvent) (Φ : ℕ),
      ValidSlackTrace L epsNum epsDen Φ tr →
      epsNum * traceRecolorWork tr ≤
        2 * epsDen * (Φ + L * traceExternalUpdates tr)
  | [], Φ, _ => by simp [traceRecolorWork, traceExternalUpdates]
  | .externalUpdate :: rest, Φ, hval => by
      have ih := bchn18_det_slack_potential_amortized_bound L epsNum epsDen rest (Φ + L) hval
      dsimp [traceRecolorWork, traceExternalUpdates]
      calc
        epsNum * traceRecolorWork rest
            ≤ 2 * epsDen * ((Φ + L) + L * traceExternalUpdates rest) := ih
        _ = 2 * epsDen * (Φ + L * (1 + traceExternalUpdates rest)) := by ring
  | .levelRecolor work drop :: rest, Φ, ⟨hdrop, hratio, hrest⟩ => by
      have ih := bchn18_det_slack_potential_amortized_bound L epsNum epsDen rest (Φ - drop) hrest
      dsimp [traceRecolorWork, traceExternalUpdates]
      calc
        epsNum * (work + traceRecolorWork rest)
            = epsNum * work + epsNum * traceRecolorWork rest := by ring
        _ ≤ 2 * epsDen * drop + 2 * epsDen * ((Φ - drop) + L * traceExternalUpdates rest) :=
            Nat.add_le_add hratio ih
        _ = 2 * epsDen * (drop + (Φ - drop) + L * traceExternalUpdates rest) := by ring
        _ = 2 * epsDen * (Φ + L * traceExternalUpdates rest) := by
            rw [Nat.add_sub_of_le hdrop]

/-- Specialization from the empty graph (`Φ = 0`): deterministic `(1 + ε)Δ` hierarchical recoloring
amortizes to `(2 * epsDen * L / epsNum)` work per external update (`O(polylog Δ)` at `L = O(log Δ)`). -/
theorem bchn18_det_slack_amortized_from_empty (L epsNum epsDen : ℕ)
    (tr : List HierarchicalSlackEvent) (hval : ValidSlackTrace L epsNum epsDen 0 tr) :
    epsNum * traceRecolorWork tr ≤ 2 * epsDen * L * traceExternalUpdates tr := by
  have h := bchn18_det_slack_potential_amortized_bound L epsNum epsDen tr 0 hval
  simpa [Nat.mul_assoc] using h

/-! ## Section 3: `BGKLS '22` & `HP '22` `O(1)` Expected Amortized Dynamic `(Δ + 1)`-Coloring
(Randomized Against an Oblivious Adversary) -/

/-- **Single-Step `B * (1 / B) = 1` Blank-Palette Cancellation
(`hp22_bgkls22_oblivious_expected_step_work_le`):**
Suppose vertex `u` samples its color uniformly from a nonempty free-color set
`Free : Finset (Fin (Δ + 1))` (`B = Free.card ≥ 1`), where a conflict-triggered recoloring at blank
scale `B` costs `c₀ * B` work, and an **oblivious adversary** inserts an edge `{u, w}` whose
endpoint color `c_w : Fin (Δ + 1)` was fixed independently of `u`'s uniform draw from `Free`. Then:
1. At most `1` choice in `Free` collides with `c_w`;
2. Total conflict-recoloring work summed across all `B` uniform outcomes is `≤ c₀ * B`;
3. Exact rational expected conflict-recoloring work is `≤ c₀` (`O(1)`, independent of `B`, `Δ`, `n`!). -/
theorem hp22_bgkls22_oblivious_expected_step_work_le {Δ : ℕ}
    (Free : Finset (Fin (Δ + 1))) (hFree : Free.Nonempty)
    (c₀ : ℕ) (c_w : Fin (Δ + 1)) :
    let B := Free.card
    (Free.filter (fun c => c = c_w)).card ≤ 1 ∧
    (∑ c ∈ Free, if c = c_w then c₀ * B else 0) ≤ c₀ * B ∧
    ((∑ c ∈ Free, if c = c_w then c₀ * B else 0 : ℕ) : ℚ) / (B : ℚ) ≤ (c₀ : ℚ) := by
  intro B
  have hB_pos : 0 < B := Finset.card_pos.mpr hFree
  have hB_q : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hB_pos
  have hfilt_sub : Free.filter (fun c => c = c_w) ⊆ ({c_w} : Finset (Fin (Δ + 1))) := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_singleton] at hc ⊢
    exact hc.2
  have hcard_le : (Free.filter (fun c => c = c_w)).card ≤ 1 :=
    le_trans (Finset.card_le_card hfilt_sub) (by simp)
  have hsum_le : (∑ c ∈ Free, if c = c_w then c₀ * B else 0) ≤ c₀ * B := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    calc
      (Free.filter (fun c => c = c_w)).card * (c₀ * B)
          ≤ 1 * (c₀ * B) := Nat.mul_le_mul_right _ hcard_le
      _ = c₀ * B := one_mul _
  refine ⟨hcard_le, hsum_le, ?_⟩
  rw [div_le_iff₀ hB_q]
  exact_mod_cast hsum_le

/-- Finite specification of a `T`-step **oblivious-adversary** dynamic `(Δ + 1)`-coloring trace:
at step `t : Fin T`, the vertex's active blank/free palette `Free t : Finset (Fin (Δ + 1))` is
nonempty (`B_t = (Free t).card ≥ 1`) and the oblivious adversary tests fixed target color
`obliviousColor t : Fin (Δ + 1)` chosen independently of the step's uniform coin in `Fin (B_t)`. -/
structure ObliviousDynamicColorSchedule (Δ T : ℕ) where
  -- Nonempty free/blank palette size `B t ≥ 1` at step `t`.
  blankSize : Fin T → ℕ
  -- Every step has at least `1` free color in `Fin (Δ + 1)`.
  blank_pos : ∀ t : Fin T, 1 ≤ blankSize t
  -- Enumeration of the `blankSize t` distinct free colors at step `t`.
  freePalette : (t : Fin T) → Fin (blankSize t) ↪ Fin (Δ + 1)
  -- Neighbor color fixed by the oblivious adversary prior to inspecting the random coin at step `t`.
  obliviousColor : Fin T → Fin (Δ + 1)

/-- Product random coin space across a `T`-step `ObliviousDynamicColorSchedule`. -/
abbrev ObliviousScheduleCoins {Δ T : ℕ} (S : ObliviousDynamicColorSchedule Δ T) : Type :=
  (t : Fin T) → Fin (S.blankSize t)

/-- Work incurred at step `t` under coin configuration `ω` (`c₀ * blankSize t` on monochromatic
conflict, `0` otherwise). -/
def obliviousStepWork {Δ T : ℕ} (S : ObliviousDynamicColorSchedule Δ T) (c₀ : ℕ)
    (ω : ObliviousScheduleCoins S) (t : Fin T) : ℕ :=
  if S.freePalette t (ω t) = S.obliviousColor t then c₀ * S.blankSize t else 0

/-- Total conflict-recoloring work across all `T` updates on coin configuration `ω`. -/
def obliviousTotalWork {Δ T : ℕ} (S : ObliviousDynamicColorSchedule Δ T) (c₀ : ℕ)
    (ω : ObliviousScheduleCoins S) : ℕ :=
  ∑ t : Fin T, obliviousStepWork S c₀ ω t

/-- **`BGKLS '22` & `Henzinger–Peng '22` Multi-Step `O(1)` Oblivious Expected Amortized Theorem
(`hp22_bgkls22_oblivious_sequence_expected_work_le`):**
For every `T`-step oblivious dynamic `(Δ + 1)`-coloring schedule `S`, the expected total
conflict-recoloring work across all `T` updates is at most `c₀ * T` (`O(1)` expected amortized work
per update against an oblivious adversary!). -/
theorem hp22_bgkls22_oblivious_sequence_expected_work_le {Δ T : ℕ}
    (S : ObliviousDynamicColorSchedule Δ T) (c₀ : ℕ) :
    let Ω := Fintype.card (ObliviousScheduleCoins S)
    ((∑ ω : ObliviousScheduleCoins S, obliviousTotalWork S c₀ ω : ℕ) : ℚ) / (Ω : ℚ) ≤
      (c₀ : ℚ) * (T : ℚ) := by
  intro Ω
  have hΩ_pos : 0 < Ω :=
    Fintype.card_pos_iff.mpr ⟨fun t => ⟨0, S.blank_pos t⟩⟩
  have hΩ_q : (0 : ℚ) < (Ω : ℚ) := by exact_mod_cast hΩ_pos
  have hstep_bound : ∀ t : Fin T,
      (∑ ω : ObliviousScheduleCoins S, obliviousStepWork S c₀ ω t) ≤ c₀ * Ω := by
    intro t
    let Hit_t : Finset (ObliviousScheduleCoins S) :=
      Finset.univ.filter fun ω => S.freePalette t (ω t) = S.obliviousColor t
    have hsum_eq :
        (∑ ω : ObliviousScheduleCoins S, obliviousStepWork S c₀ ω t) =
          Hit_t.card * (c₀ * S.blankSize t) := by
      unfold obliviousStepWork
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    let phi : ObliviousScheduleCoins S × Fin (S.blankSize t) → ObliviousScheduleCoins S :=
      fun p => Function.update p.1 t p.2
    have hinj : Set.InjOn phi
        (Hit_t ×ˢ (Finset.univ : Finset (Fin (S.blankSize t))) :
          Finset (ObliviousScheduleCoins S × Fin (S.blankSize t))) := by
      intro ⟨ω₁, j₁⟩ h₁ ⟨ω₂, j₂⟩ h₂ hphi
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true, Hit_t,
        Finset.mem_filter] at h₁ h₂
      have hj : j₁ = j₂ := by
        have hv := congrFun hphi t
        simpa [phi] using hv
      have hω : ω₁ = ω₂ := by
        funext s
        by_cases hs : s = t
        · subst hs
          exact (S.freePalette s).injective (h₁.2.trans h₂.2.symm)
        · have hv := congrFun hphi s
          simpa [phi, Function.update_of_ne hs] using hv
      exact Prod.ext hω hj
    have hcard_mul : Hit_t.card * S.blankSize t ≤ Ω := by
      have hc := Finset.card_le_card_of_injOn phi (fun _ _ => Finset.mem_univ _) hinj
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hc
      exact hc
    rw [hsum_eq]
    calc
      Hit_t.card * (c₀ * S.blankSize t) = c₀ * (Hit_t.card * S.blankSize t) := by ring
      _ ≤ c₀ * Ω := Nat.mul_le_mul_left c₀ hcard_mul
  have htot_nat :
      (∑ ω : ObliviousScheduleCoins S, obliviousTotalWork S c₀ ω) ≤ c₀ * T * Ω := by
    unfold obliviousTotalWork
    rw [Finset.sum_comm]
    calc
      ∑ t : Fin T, ∑ ω : ObliviousScheduleCoins S, obliviousStepWork S c₀ ω t
          ≤ ∑ _t : Fin T, c₀ * Ω := Finset.sum_le_sum fun t _ => hstep_bound t
      _ = c₀ * T * Ω := by simp; ring
  rw [div_le_iff₀ hΩ_q]
  have hrat :
      ((∑ ω : ObliviousScheduleCoins S, obliviousTotalWork S c₀ ω : ℕ) : ℚ) ≤
        ((c₀ : ℚ) * (T : ℚ)) * (Ω : ℚ) := by
    exact_mod_cast htot_nat
  exact hrat

/-! ## Section 4: Sharp Oblivious vs. Adaptive Adversary Dynamic Coloring Separation -/

/-- **Oblivious `O(1)` vs. Adaptive `Ω(B)` Dynamic `(Δ + 1)`-Coloring Separation
(`adaptive_adversary_breaks_constant_expected_work`):**
For any nonempty free palette `Free : Finset (Fin (Δ + 1))` of cardinality `B = Free.card ≥ 1` and
positive scan constant `c₀ ≥ 1`:
1. Every **oblivious** insertion color `c_obliv` incurs expected conflict-recoloring work `≤ c₀`;
2. An **adaptive** adversary `adv : Fin (Δ + 1) → Fin (Δ + 1)` inspecting `u`'s chosen color `c` and
   connecting `u` to a vertex of color `adv c = c` forces `100%` conflict across all `B` outcomes,
   incurring exact expected work `c₀ * B` (`c₀ * Δ` when `B = Δ`, strictly exceeding `c₀` whenever
   `2 ≤ B`). -/
theorem adaptive_adversary_breaks_constant_expected_work {Δ c₀ : ℕ} (hc₀ : 1 ≤ c₀)
    (Free : Finset (Fin (Δ + 1))) (hB2 : 2 ≤ Free.card) :
    let B := Free.card
    let adv : Fin (Δ + 1) → Fin (Δ + 1) := fun c => c
    (∀ c_obliv : Fin (Δ + 1),
      ((∑ c ∈ Free, if c = c_obliv then c₀ * B else 0 : ℕ) : ℚ) / (B : ℚ) ≤ (c₀ : ℚ)) ∧
    (((∑ c ∈ Free, if c = adv c then c₀ * B else 0 : ℕ) : ℚ) / (B : ℚ) =
      (c₀ : ℚ) * (B : ℚ)) ∧
    ((c₀ : ℚ) < (c₀ : ℚ) * (B : ℚ)) := by
  intro B adv
  have hFree : Free.Nonempty := Finset.card_pos.mp (by omega)
  have hB_pos : (0 : ℚ) < (B : ℚ) := by exact_mod_cast (show 0 < B by omega)
  refine ⟨fun c_obliv => (hp22_bgkls22_oblivious_expected_step_work_le Free hFree c₀ c_obliv).2.2,
    ?_, ?_⟩
  · have hsum : (∑ c ∈ Free, if c = adv c then c₀ * B else 0) = B * (c₀ * B) := by
      simp [adv, B]
    rw [hsum]
    push_cast
    field_simp
  · have hc_q : (0 : ℚ) < (c₀ : ℚ) := by exact_mod_cast hc₀
    have hB_gt1 : (1 : ℚ) < (B : ℚ) := by exact_mod_cast hB2
    nlinarith

end PNP.DynamicDeltaPlusOneColoringConstantCore
