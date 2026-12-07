/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DT85DAGPebbleGameCore
import PNP.HPV77SublinearPebbleStrategyCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dymond–Tompa (1985) `O(n / log n)` Two-Player Pebble-Game Winning Strategy

This module proves the combinatorial centerpiece of Patrick W. Dymond and Martin Tompa,
*Speedups of deterministic machines by synchronous parallel machines*, *Journal of Computer and
System Sciences* **30**(2):149–161 (April 1985), `doi:10.1016/0022-0000(85)90011-x` (STOC '83,
pp. 336–343, `doi:10.1145/800061.808763`): every `n`-vertex computation DAG of constant maximum
in-degree `d` admits a constructive winning Pebbler strategy in `O(n / log n)` rounds—with an
explicit constant and zero `log log n` slack.

The module is organized into three sections:

1. **Rank/Depth Descent & Valiant's (1977) `proj_J` Bit-Projection Lemma (Section 1):**
   - Any DAG admitting a strictly increasing rank function on unpebbled edges (`rank u < rank v`
     whenever `u ∈ G.preds v` and `u ∉ P`) is won by Pebbler in `≤ d * rank c` rounds
     (`pebblerStrategy_by_rank`), yielding the immediate `≤ d * G.dagDepth c` depth strategy
     (`pebblerStrategy_by_depth`).
   - Deleting `s` bit-levels `J ⊆ Fin L` of highest differing bit `msbDiff u v` leaves `projBits`
     strictly increasing on every surviving edge (`projBits_strictMono_of_not_mem`), cutting max
     path length to `≤ 2 ^ (L - s)`. Choosing the `s` lightest bit-levels by pigeonhole yields a
     one-shot `s * G.edgeCount / L + d * 2 ^ (L - s)` strategy (`valiant_oneshot_pebble_game_ub`),
     giving `O(d · n · log log n / log n)` in a single pass.
2. **Exact Two-Strategy Topological-Cut Combinators (Section 2):**
   - **Base case (`dt85_win_base_activeSources`):** Playing `G.activeSources` in topological order
     wins in `≤ G.edgeCount` rounds (if Challenger ever jumps to `a_i`, every predecessor of `a_i`
     lies in the already-pebbled prefix `{a_0, ..., a_{i-1}}`).
   - **Strategy 1 (`dt85_win_via_cut_boundary`):** Pebbling the cut boundary `G.cutBoundary k`
     first wins in `≤ (G.crossEdges k).card + max r₁ r₂` rounds.
   - **Strategy 2 (`dt85_win_via_upper_first`):** Playing `G.upperSubDAG k hk` first and then
     pebbling at most `d` cross-predecessors of the resulting leaf wins in `≤ r₁ + r₂ + d` rounds.
3. **Unconditional Dymond–Tompa Theorem 2.1 (`O(n / log n)` Rounds, Section 3):**
   Strong induction on `m = G.edgeCount` using the rational potential `hpvPhi` from
   `PNP.HPV77SublinearPebbleStrategyCore` eliminates the `log log n` factor completely, yielding:
   - `dt85_edge_pebble_game_ub`: `PebblerWins G (dt85EdgeBudget d G.edgeCount)` with
     `(dt85EdgeBudget d m : ℚ) ≤ 128 * d * hpvPhi m + 1` for all `d ≥ 1`;
   - `dt85_vertex_pebble_game_ub_rat` and `dt85_vertex_pebble_game_ub`:
     `PebblerWins G (dt85VertexConst d * (n / max 1 (Nat.log 2 n) + 1))` for all `d ≥ 2`;
   - `dt85_vertex_pebble_game_ub_log_add_two`: explicit `C_d * n / Nat.log 2 (n + 2)` bound.
-/

namespace PNP.DT85SublinearPebbleStrategyCore

open PNP.HPV77ComputationDAGPebbleCore
open PNP.HPV77SublinearPebbleStrategyCore
open PNP.DT85DAGPebbleGameCore

/-! ## Section 1: Rank Descent and Valiant's `proj_J` Bit-Projection Lemma -/

/-- **General Rank-Descent Strategy:**
If `rank : Fin n → ℕ` increases strictly across every edge whose tail is outside `P`, then from
any state `⟨c, P⟩` with `rank c ≤ D`, Pebbler wins in at most `d * D` rounds. -/
def pebblerStrategy_by_rank {n d : ℕ} (G : CompDAG n d) (rank : Fin n → ℕ)
    (P₀ : Finset (Fin n))
    (hrank : ∀ v u : Fin n, u ∈ G.preds v → u ∉ P₀ → rank u < rank v) :
    ∀ (D : ℕ) (c : Fin n) (P : Finset (Fin n)),
      P₀ ⊆ P → rank c ≤ D → PebblerStrategy G (d * D) ⟨c, P⟩
  | 0, c, P, hPsub, hD =>
    .done (by
      intro u hu
      by_cases hu0 : u ∈ P₀
      · exact hPsub hu0
      · have hlt := hrank c u hu hu0
        omega)
  | D + 1, c, P, hPsub, hD =>
    let missing : Finset (Fin n) := G.preds c \ P
    let L : List (Fin n) := missing.sort (· ≤ ·)
    have hLlen : L.length ≤ d := by
      have h1 : L.length = missing.card := Finset.length_sort _
      have h2 : missing.card ≤ (G.preds c).card := Finset.card_le_card Finset.sdiff_subset
      exact le_trans (h1 ▸ h2) (G.indeg_le c)
    have hStayWon : (⟨c, P ∪ L.toFinset⟩ : PebbleGameState n).isWon G := by
      intro u hu
      by_cases huP : u ∈ P
      · exact Finset.mem_union_left _ huP
      · apply Finset.mem_union_right
        rw [List.mem_toFinset]
        exact (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_sdiff.mpr ⟨hu, huP⟩)
    have hRounds : L.length + max (d * D) 0 ≤ d * (D + 1) := by
      rw [Nat.mul_succ]; omega
    PebblerStrategy.weakenRounds hRounds <|
      PebblerStrategy.pebbleListPrefix G (d * D) 0 c L P
        (.done hStayWon)
        (fun i hi =>
          have hmem : L[i] ∈ missing :=
            (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
          have hpred : L[i] ∈ G.preds c := (Finset.mem_sdiff.mp hmem).1
          have hnotP : L[i] ∉ P := (Finset.mem_sdiff.mp hmem).2
          have hnotP0 : L[i] ∉ P₀ := fun h => hnotP (hPsub h)
          have hlt : rank L[i] < rank c := hrank c L[i] hpred hnotP0
          pebblerStrategy_by_rank G rank P₀ hrank D L[i] (P ∪ (L.take i).toFinset)
            (Finset.Subset.trans hPsub Finset.subset_union_left) (by omega))

/-- **Depth Strategy (`≤ d * G.dagDepth c` rounds):**
From any challenge `c` and zero pebbles, Pebbler wins in at most `d * G.dagDepth c` rounds by
repeatedly pebbling the `≤ d` predecessors of the current challenge. -/
def pebblerStrategy_by_depth {n d : ℕ} (G : CompDAG n d) (c : Fin n) :
    PebblerStrategy G (d * G.dagDepth c) ⟨c, ∅⟩ :=
  pebblerStrategy_by_rank G G.dagDepth ∅
    (fun _ _ hu _ => G.dagDepth_lt_of_mem_preds hu)
    (G.dagDepth c) c ∅ (Finset.Subset.refl _) le_rfl

/-- Highest differing bit index `msbDiff u v` of two natural numbers (defined cleanly by repeated
division by `2`). For `u < v < 2^k`, `msbDiff u v < k`. -/
def msbDiff (u v : ℕ) : ℕ :=
  if h : u / 2 = v / 2 then 0
  else 1 + msbDiff (u / 2) (v / 2)
termination_by max u v
decreasing_by
  omega

/-- For `u < v < 2^k`, the highest differing bit `msbDiff u v` is strictly below `k`. -/
theorem msbDiff_lt_of_lt_pow : ∀ {k u v : ℕ}, u < v → v < 2 ^ k → msbDiff u v < k
  | 0, u, v, huv, hvk => by
    simp only [Nat.pow_zero] at hvk
    omega
  | k + 1, u, v, huv, hvk => by
    unfold msbDiff
    split_ifs with hdiv
    · exact Nat.zero_lt_succ k
    · have huv2 : u / 2 < v / 2 := by omega
      have hvk2 : v / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hvk
        omega
      have ih := msbDiff_lt_of_lt_pow huv2 hvk2
      omega

/-- Bit-projection map deleting bit positions where `skip i = true` from the low `k` bits of `u`. -/
def projBitsAux : (k : ℕ) → (Fin k → Bool) → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, skip, u =>
    let hi := projBitsAux k (fun i => skip i.succ) (u / 2)
    if skip 0 then hi else 2 * hi + u % 2

/-- Range bound on `projBitsAux`: every output is strictly less than `2 ^ (# non-skipped bits)`. -/
theorem projBitsAux_lt : ∀ (k : ℕ) (skip : Fin k → Bool) (u : ℕ),
    projBitsAux k skip u < 2 ^ (Finset.univ.filter fun i : Fin k => !skip i).card
  | 0, skip, u => by simp [projBitsAux]
  | k + 1, skip, u => by
    unfold projBitsAux
    dsimp only
    have ih := projBitsAux_lt k (fun i => skip i.succ) (u / 2)
    have hcard : (Finset.univ.filter fun i : Fin (k + 1) => !skip i).card =
        (if skip 0 then 0 else 1) +
          (Finset.univ.filter fun i : Fin k => !skip i.succ).card := by
      have hsplit : (Finset.univ.filter fun i : Fin (k + 1) => !skip i) =
          (if skip 0 then ∅ else {0}) ∪
            (Finset.univ.filter fun i : Fin k => !skip i.succ).image Fin.succ := by
        ext x
        refine Fin.cases ?_ ?_ x
        · cases hs : skip 0 <;> simp [hs]
        · intro j
          cases hs : skip 0 <;> simp
      rw [hsplit, Finset.card_union_of_disjoint]
      · rw [Finset.card_image_of_injective _ (Fin.succ_injective k)]
        cases skip 0 <;> simp
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_image] at hx2
        rcases hx2 with ⟨j, _, rfl⟩
        split_ifs at hx1 <;> simp at hx1
    rw [hcard]
    cases hs : skip 0 with
    | true =>
      simpa [hs] using ih
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_comm 1, Nat.pow_succ]
      omega

/-- **Valiant's (1977) Bit-Projection Monotonicity Lemma:**
If `u < v < 2^k` and the highest differing bit `m = msbDiff u v` is NOT skipped (`skip m = false`),
then `projBitsAux k skip u < projBitsAux k skip v` strictly. -/
theorem projBitsAux_strictMono : ∀ (k : ℕ) (skip : Fin k → Bool) {u v : ℕ}
    (huv : u < v) (hvk : v < 2 ^ k),
    skip ⟨msbDiff u v, msbDiff_lt_of_lt_pow huv hvk⟩ = false →
    projBitsAux k skip u < projBitsAux k skip v
  | 0, _, u, v, huv, hvk, _ => by
    simp only [Nat.pow_zero] at hvk; omega
  | k + 1, skip, u, v, huv, hvk, hskip => by
    unfold projBitsAux
    dsimp only
    by_cases hdiv : u / 2 = v / 2
    · have hmsb : msbDiff u v = 0 := by unfold msbDiff; simp [hdiv]
      have hskip0 : skip 0 = false := by
        have hfin : (⟨msbDiff u v, msbDiff_lt_of_lt_pow huv hvk⟩ : Fin (k + 1)) = 0 :=
          Fin.ext hmsb
        rwa [hfin] at hskip
      rw [hdiv, hskip0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · have huv2 : u / 2 < v / 2 := by omega
      have hvk2 : v / 2 < 2 ^ k := by rw [Nat.pow_succ] at hvk; omega
      have hmsb : msbDiff u v = 1 + msbDiff (u / 2) (v / 2) := by
        conv_lhs => unfold msbDiff
        simp [hdiv]
      have hskip' : skip (⟨msbDiff (u / 2) (v / 2), msbDiff_lt_of_lt_pow huv2 hvk2⟩ : Fin k).succ =
          false := by
        have hfin : (⟨msbDiff u v, msbDiff_lt_of_lt_pow huv hvk⟩ : Fin (k + 1)) =
            (⟨msbDiff (u / 2) (v / 2), msbDiff_lt_of_lt_pow huv2 hvk2⟩ : Fin k).succ := by
          ext; simp [hmsb]; omega
        rwa [← hfin]
      have ih := projBitsAux_strictMono k (fun i => skip i.succ) huv2 hvk2 hskip'
      cases hs0 : skip 0 with
      | true => simpa [hs0] using ih
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega

/-- Bit-projection map `projBits L J u` deleting all bit positions in `J : Finset (Fin L)`. -/
def projBits (L : ℕ) (J : Finset (Fin L)) (u : ℕ) : ℕ :=
  projBitsAux L (fun i => decide (i ∈ J)) u

/-- Every `projBits L J u` is strictly below `2 ^ (L - J.card)`. -/
theorem projBits_lt (L : ℕ) (J : Finset (Fin L)) (u : ℕ) :
    projBits L J u < 2 ^ (L - J.card) := by
  have h := projBitsAux_lt L (fun i => decide (i ∈ J)) u
  have hcard : (Finset.univ.filter fun i : Fin L => !decide (i ∈ J)).card = L - J.card := by
    have heq : (Finset.univ.filter fun i : Fin L => !decide (i ∈ J)) = Finset.univ \ J := by
      ext i; simp
    rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rwa [hcard] at h

/-- Strict monotonicity of `projBits L J` along any edge `u < v < 2^L` whose highest differing bit
lies outside `J`. -/
theorem projBits_strictMono_of_not_mem {L u v : ℕ} (J : Finset (Fin L))
    (huv : u < v) (hvk : v < 2 ^ L)
    (hnotJ : (⟨msbDiff u v, msbDiff_lt_of_lt_pow huv hvk⟩ : Fin L) ∉ J) :
    projBits L J u < projBits L J v := by
  apply projBitsAux_strictMono L (fun i => decide (i ∈ J)) huv hvk
  simp [hnotJ]

/-- Helper: select an `s`-element subset `J` of `Fin L` whose elements have the `s` smallest
weights under `f : Fin L → ℕ`. -/
private theorem exists_smallest_subset {L : ℕ} (f : Fin L → ℕ) :
    ∀ s ≤ L, ∃ J : Finset (Fin L), J.card = s ∧ ∀ a ∈ J, ∀ b ∉ J, f a ≤ f b
  | 0, _ => ⟨∅, rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | s + 1, hsL => by
    obtain ⟨J, hJcard, hJmin⟩ := exists_smallest_subset f s (Nat.le_of_succ_le hsL)
    let U : Finset (Fin L) := Finset.univ \ J
    have hUcard : U.card = L - s := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hJcard]
    have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hxU, hxmin⟩ := Finset.exists_min_image U f hUne
    have hxnotJ : x ∉ J := (Finset.mem_sdiff.mp hxU).2
    refine ⟨insert x J, Finset.card_insert_of_notMem hxnotJ ▸ by omega, ?_⟩
    intro a ha b hb
    have hbU : b ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hb (Finset.mem_insert_of_mem h)⟩
    rcases Finset.mem_insert.mp ha with rfl | haJ
    · exact hxmin b hbU
    · exact hJmin a haJ b (fun h => hb (Finset.mem_insert_of_mem h))

/-- Pigeonhole selection of `s` lightest bit-levels: for any `f : Fin L → ℕ` and `s ≤ L`, there
exists `J : Finset (Fin L)` with `J.card = s` and `L * ∑ j ∈ J, f j ≤ s * ∑ j : Fin L, f j`. -/
theorem exists_light_bit_levels {L : ℕ} (f : Fin L → ℕ) {s : ℕ} (hsL : s ≤ L) :
    ∃ J : Finset (Fin L), J.card = s ∧
      L * (∑ j ∈ J, f j) ≤ s * (∑ j : Fin L, f j) := by
  obtain ⟨J, hJcard, hJmin⟩ := exists_smallest_subset f s hsL
  refine ⟨J, hJcard, ?_⟩
  let U : Finset (Fin L) := Finset.univ \ J
  have hUcard : U.card = L - s := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hJcard]
  have hsum_split : ∑ j ∈ J, f j + ∑ j ∈ U, f j = ∑ j : Fin L, f j := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff)]
    have hunion : J ∪ U = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ J)
    rw [hunion]
  have hdouble : (L - s) * (∑ a ∈ J, f a) ≤ s * (∑ b ∈ U, f b) := by
    have h1 : (L - s) * (∑ a ∈ J, f a) = ∑ a ∈ J, ∑ _b ∈ U, f a := by
      simp [Finset.sum_const, hUcard, Finset.mul_sum]
    have h2 : s * (∑ b ∈ U, f b) = ∑ _a ∈ J, ∑ b ∈ U, f b := by
      simp [Finset.sum_const, hJcard]
    rw [h1, h2]
    refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
    exact hJmin a ha b (Finset.mem_sdiff.mp hb).2
  have hmulL : L * (∑ j ∈ J, f j) = (L - s) * (∑ j ∈ J, f j) + s * (∑ j ∈ J, f j) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hsL]
  rw [hmulL, ← hsum_split, Nat.mul_add]
  omega

/-- Edges of `G` whose highest differing bit equals `j`. -/
def bitLevelEdges {n d L : ℕ} (G : CompDAG n d) (j : Fin L) : Finset (Fin n × Fin n) :=
  G.edges.filter fun e => msbDiff e.1.val e.2.val = j.val

/-- **Valiant (1977) One-Shot Depth-Reduction Pebble-Game Upper Bound:**
For any `CompDAG n d` with `n ≤ 2 ^ L` (`L ≥ 1`) and any `s ≤ L`, Pebbler wins `G` from every
initial challenge in at most `s * G.edgeCount / L + d * 2 ^ (L - s)` rounds (in particular, setting
`s = min L (Nat.log 2 L)` gives `O(d · n · log log n / log n)` in a single pass). -/
theorem valiant_oneshot_pebble_game_ub {n d L s : ℕ} (G : CompDAG n d)
    (hLpos : 0 < L) (hnL : n ≤ 2 ^ L) (hsL : s ≤ L) :
    PebblerWins G (s * G.edgeCount / L + d * 2 ^ (L - s)) := by
  let w : Fin L → ℕ := fun j => (bitLevelEdges G j).card
  have hsum_w : ∑ j : Fin L, w j = G.edgeCount := by
    have hbi : (Finset.univ : Finset (Fin L)).biUnion (bitLevelEdges G) = G.edges := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, bitLevelEdges, Finset.mem_filter]
      constructor
      · rintro ⟨_, he, _⟩; exact he
      · intro he
        have hlt := G.acyclic e.2 e.1 ((G.mem_edges_iff e).mp he)
        have hv : e.2.val < 2 ^ L := Nat.lt_of_lt_of_le e.2.isLt hnL
        exact ⟨⟨msbDiff e.1.val e.2.val, msbDiff_lt_of_lt_pow hlt hv⟩, he, rfl⟩
    rw [← Finset.card_biUnion]
    · exact congrArg Finset.card hbi
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [bitLevelEdges, Finset.mem_filter] at h1 h2
      exact hij (Fin.ext (h1.2.symm.trans h2.2))
  obtain ⟨J, hJcard, hJlight⟩ := exists_light_bit_levels w hsL
  rw [hsum_w] at hJlight
  let E_J : Finset (Fin n × Fin n) := J.biUnion (bitLevelEdges G)
  have hEJ_card : E_J.card ≤ s * G.edgeCount / L := by
    have hle : E_J.card ≤ ∑ j ∈ J, w j := Finset.card_biUnion_le
    have hmul : E_J.card * L ≤ s * G.edgeCount := by
      calc E_J.card * L ≤ (∑ j ∈ J, w j) * L := Nat.mul_le_mul_right L hle
        _ = L * (∑ j ∈ J, w j) := Nat.mul_comm _ _
        _ ≤ s * G.edgeCount := hJlight
    exact (Nat.le_div_iff_mul_le hLpos).mpr hmul
  let P_J : Finset (Fin n) := E_J.image Prod.fst
  have hPJ_card : P_J.card ≤ s * G.edgeCount / L :=
    le_trans Finset.card_image_le hEJ_card
  let rank : Fin n → ℕ := fun u => projBits L J u.val
  have hrank : ∀ v u : Fin n, u ∈ G.preds v → u ∉ P_J → rank u < rank v := by
    intro v u huv huNot
    have hlt := G.acyclic v u huv
    have hv : v.val < 2 ^ L := Nat.lt_of_lt_of_le v.isLt hnL
    apply projBits_strictMono_of_not_mem J hlt hv
    intro hmemJ
    apply huNot
    refine Finset.mem_image.mpr ⟨(u, v), ?_, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨⟨msbDiff u.val v.val, msbDiff_lt_of_lt_pow hlt hv⟩, hmemJ, ?_⟩
    exact Finset.mem_filter.mpr ⟨(G.mem_edges_iff (u, v)).mpr huv, rfl⟩
  have hrank_le : ∀ v : Fin n, rank v ≤ 2 ^ (L - s) := by
    intro v
    have hlt := projBits_lt L J v.val
    rw [hJcard] at hlt
    exact Nat.le_of_lt hlt
  intro c
  let L_J : List (Fin n) := P_J.sort (· ≤ ·)
  have hLJ_len : L_J.length ≤ s * G.edgeCount / L := by
    rw [Finset.length_sort]; exact hPJ_card
  have hLJ_set : L_J.toFinset = P_J := by ext x; simp [L_J]
  have hsorted : L_J.Pairwise (· ≤ ·) := Finset.pairwise_sort P_J (· ≤ ·)
  -- Local rank-descent specialized to vertices `≤ bound` when `P` contains all of `P_J` below `bound`.
  have hrankBounded : ∀ (bound : ℕ) (D : ℕ) (v : Fin n) (P : Finset (Fin n)),
      v.val ≤ bound →
      (∀ u ∈ P_J, u.val < bound → u ∈ P) →
      rank v ≤ D →
      PebblerStrategy G (d * D) ⟨v, P⟩ := by
    intro bound D
    induction D with
    | zero =>
      intro v P hvle hPcov hD
      refine .done ?_
      intro u huv
      by_cases huPJ : u ∈ P_J
      · exact hPcov u huPJ (Nat.lt_of_lt_of_le (G.acyclic v u huv) hvle)
      · exact absurd (hrank v u huv huPJ) (by omega)
    | succ D ih =>
      intro v P hvle hPcov hD
      let missing : Finset (Fin n) := G.preds v \ P
      let M : List (Fin n) := missing.sort (· ≤ ·)
      have hMlen : M.length ≤ d := by
        rw [Finset.length_sort]
        exact le_trans (Finset.card_le_card Finset.sdiff_subset) (G.indeg_le v)
      have hStayWon : (⟨v, P ∪ M.toFinset⟩ : PebbleGameState n).isWon G := by
        intro u hu
        by_cases huP : u ∈ P
        · exact Finset.mem_union_left _ huP
        · exact Finset.mem_union_right _
            (List.mem_toFinset.mpr ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_sdiff.mpr ⟨hu, huP⟩)))
      have hRounds : M.length + max (d * D) 0 ≤ d * (D + 1) := by rw [Nat.mul_succ]; omega
      exact PebblerStrategy.weakenRounds hRounds <|
        PebblerStrategy.pebbleListPrefix G (d * D) 0 v M P
          (.done hStayWon)
          (fun i hi =>
            have hmem : M[i] ∈ missing := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
            have hpred : M[i] ∈ G.preds v := (Finset.mem_sdiff.mp hmem).1
            have hnotP : M[i] ∉ P := (Finset.mem_sdiff.mp hmem).2
            have hltv : M[i].val < v.val := G.acyclic v M[i] hpred
            have hnotPJ : M[i] ∉ P_J := fun h =>
              hnotP (hPcov M[i] h (Nat.lt_of_lt_of_le hltv hvle))
            have hrank_lt : rank M[i] < rank v := hrank v M[i] hpred hnotPJ
            ih M[i] (P ∪ (M.take i).toFinset) (le_trans (Nat.le_of_lt hltv) hvle)
              (fun u hu1 hu2 => Finset.mem_union_left _ (hPcov u hu1 hu2)) (by omega))
  have hRoundsTotal : L_J.length + max (d * 2 ^ (L - s)) (d * 2 ^ (L - s)) ≤
      s * G.edgeCount / L + d * 2 ^ (L - s) := by
    rw [max_self]; omega
  refine ⟨PebblerStrategy.weakenRounds hRoundsTotal ?_⟩
  refine PebblerStrategy.pebbleListPrefix G (d * 2 ^ (L - s)) (d * 2 ^ (L - s)) c L_J ∅ ?_ ?_
  · have hPeq : ∅ ∪ L_J.toFinset = P_J := by rw [Finset.empty_union, hLJ_set]
    exact PebblerStrategy.castPebbles hPeq.symm
      (pebblerStrategy_by_rank G rank P_J hrank (2 ^ (L - s)) c P_J
        (Finset.Subset.refl _) (hrank_le c))
  · intro i hi
    refine hrankBounded L_J[i].val (2 ^ (L - s)) L_J[i] (∅ ∪ (L_J.take i).toFinset) le_rfl ?_
      (hrank_le L_J[i])
    intro u huPJ hult
    rw [Finset.empty_union, List.mem_toFinset]
    have huMem : u ∈ L_J := (Finset.mem_sort (· ≤ ·)).mpr huPJ
    obtain ⟨j, hjlt, hju⟩ := List.mem_iff_getElem.mp huMem
    have hji : j < i := by
      by_contra hge
      push Not at hge
      rcases Nat.eq_or_lt_of_le hge with rfl | hij
      · rw [hju] at hult; exact Nat.lt_irrefl _ hult
      · have hle := List.pairwise_iff_getElem.mp hsorted i j hi hjlt hij
        rw [hju] at hle
        exact Nat.not_le_of_gt hult hle
    exact List.mem_iff_getElem.mpr ⟨j, by simp [List.length_take]; omega, by simp [hju]⟩

/-! ## Section 2: Exact Two-Strategy Topological-Cut Combinators -/

/-- **Base Case (Active-Source Pebbling, `≤ G.edgeCount` rounds):**
Playing `G.activeSources` in increasing topological order wins from any initial challenge `c` in at
most `G.edgeCount` rounds: if Challenger jumps onto `a_i`, every predecessor of `a_i` lies in
`{a_0, ..., a_{i-1}}` and is already pebbled; if Challenger always stays, all of `G.activeSources`
(hence `G.preds c`) is pebbled. -/
def dt85_win_base_activeSources {n d : ℕ} (G : CompDAG n d) (c : Fin n) :
    PebblerStrategy G G.edgeCount ⟨c, ∅⟩ :=
  let A := G.activeSources
  let L := A.sort (· ≤ ·)
  have hLlen : L.length ≤ G.edgeCount := by
    rw [Finset.length_sort]; exact G.activeSources_card_le
  have hsorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort A (· ≤ ·)
  have hStayWon : (⟨c, ∅ ∪ L.toFinset⟩ : PebbleGameState n).isWon G := by
    intro u hu
    rw [Finset.empty_union, List.mem_toFinset, Finset.mem_sort]
    exact (G.mem_activeSources_iff u).mpr ⟨c, hu⟩
  have hJumpWon : ∀ (i : ℕ) (hi : i < L.length),
      (⟨L[i], ∅ ∪ (L.take i).toFinset⟩ : PebbleGameState n).isWon G := by
    intro i hi u hu
    rw [Finset.empty_union, List.mem_toFinset]
    have huA : u ∈ A := (G.mem_activeSources_iff u).mpr ⟨L[i], hu⟩
    have huL : u ∈ L := (Finset.mem_sort (· ≤ ·)).mpr huA
    obtain ⟨j, hjlt, hju⟩ := List.mem_iff_getElem.mp huL
    have hlt : u.val < L[i].val := G.acyclic L[i] u hu
    have hji : j < i := by
      by_contra hge
      push Not at hge
      rcases Nat.eq_or_lt_of_le hge with rfl | hij
      · rw [hju] at hlt; exact Nat.lt_irrefl _ hlt
      · have hle := List.pairwise_iff_getElem.mp hsorted i j hi hjlt hij
        rw [hju] at hle
        exact Nat.not_le_of_gt hlt hle
    exact List.mem_iff_getElem.mpr ⟨j, by simp [List.length_take]; omega, by simp [hju]⟩
  have hRounds : L.length + max 0 0 ≤ G.edgeCount := by simpa using hLlen
  PebblerStrategy.weakenRounds hRounds <|
    PebblerStrategy.pebbleListPrefix G 0 0 c L ∅ (.done hStayWon)
      (fun i hi => .done (hJumpWon i hi))

/-- **Lower-Half Lifting:** If `v.val < k`, any `r₁`-round strategy for `⟨v.val, hv⟩` in
`G.lowerSubDAG k hk` lifts directly to an `r₁`-round strategy for `v` in `G`. -/
def dt85_win_lower_half {n d k r₁ : ℕ} (G : CompDAG n d) (hk : k ≤ n) (v : Fin n) (hv : v.val < k)
    (σ₁ : PebblerStrategy (G.lowerSubDAG k hk) r₁ ⟨⟨v.val, hv⟩, ∅⟩) :
    PebblerStrategy G r₁ ⟨v, ∅⟩ :=
  have hEq : (⟨BoundedDAG.liftLower hk ⟨v.val, hv⟩,
      (∅ : Finset (Fin k)).image (BoundedDAG.liftLower hk)⟩ : PebbleGameState n) = ⟨v, ∅⟩ := by
    simp [BoundedDAG.liftLower]
  hEq ▸ PebblerStrategy.liftLower G hk σ₁

/-- **Strategy 1 (Cut-Boundary Pebbling, `≤ (G.crossEdges k).card + max r₁ r₂` rounds):**
Pebbler pebbles every vertex in the cut boundary `B = (G.cutBoundary k).image (liftLower hk)`. If
Challenger jumps onto any `b ∈ B`, Pebbler invokes `hlower`; if Challenger stays through all of `B`,
every cross-edge into `G.upperSubDAG k hk` is pebbled, so Pebbler lifts `σ₂` to win directly. -/
def dt85_win_via_cut_boundary {n d k r₁ r₂ : ℕ} (G : CompDAG n d) (hk : k ≤ n)
    (v : Fin (n - k))
    (hlower : ∀ u : Fin k, PebblerStrategy (G.lowerSubDAG k hk) r₁ ⟨u, ∅⟩)
    (σ₂ : PebblerStrategy (G.upperSubDAG k hk) r₂ ⟨v, ∅⟩) :
    PebblerStrategy G ((G.crossEdges k).card + max r₁ r₂) ⟨BoundedDAG.liftUpper hk v, ∅⟩ :=
  let B : Finset (Fin n) := (G.cutBoundary k).image (BoundedDAG.liftLower hk)
  let L : List (Fin n) := B.sort (· ≤ ·)
  have hLlen : L.length ≤ (G.crossEdges k).card := by
    rw [Finset.length_sort]
    exact le_trans Finset.card_image_le (G.cutBoundary_card_le_crossEdges k)
  have hLeq : ∅ ∪ L.toFinset = B := by ext x; simp [L]
  have hStayAll : PebblerStrategy G r₂ ⟨BoundedDAG.liftUpper hk v, ∅ ∪ L.toFinset⟩ := by
    have hLift := PebblerStrategy.liftUpperWithCont G hk B σ₂ (rLeaf := 0) fun w Q₂ hQ₂ =>
      .done (by
        intro u hu
        by_cases huk : u.val < k
        · apply Finset.mem_union_left
          refine Finset.mem_image.mpr ⟨⟨u.val, huk⟩, ?_, Fin.ext rfl⟩
          exact (G.mem_cutBoundary_iff k hk ⟨u.val, huk⟩).mpr ⟨w, hu⟩
        · apply Finset.mem_union_right
          have hult := u.isLt
          let u₂ : Fin (n - k) := ⟨u.val - k, by omega⟩
          have huEq : BoundedDAG.liftUpper hk u₂ = u :=
            Fin.ext (by simp [BoundedDAG.liftUpper, u₂]; omega)
          have huPred : u₂ ∈ (G.upperSubDAG k hk).preds w := by
            rw [G.mem_upperSubDAG_preds, huEq]; exact hu
          exact Finset.mem_image.mpr ⟨u₂, hQ₂ huPred, huEq⟩)
    have hP0 : B ∪ (∅ : Finset (Fin (n - k))).image (BoundedDAG.liftUpper hk) = ∅ ∪ L.toFinset := by
      rw [Finset.image_empty, Finset.union_empty, hLeq]
    have hr0 : r₂ + 0 = r₂ := Nat.add_zero r₂
    exact hr0 ▸ PebblerStrategy.castPebbles hP0 hLift
  have hJumpAt : ∀ (i : ℕ) (hi : i < L.length),
      PebblerStrategy G r₁ ⟨L[i], ∅ ∪ (L.take i).toFinset⟩ := fun i hi => by
    have hmemB : L[i] ∈ B := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    have hlt : L[i].val < k := by
      rcases Finset.mem_image.mp hmemB with ⟨u, _, hEq⟩
      rw [← hEq]; exact u.isLt
    exact PebblerStrategy.weakenPebbles (Finset.empty_subset _)
      (dt85_win_lower_half G hk L[i] hlt (hlower ⟨L[i].val, hlt⟩))
  have hRounds : L.length + max r₁ r₂ ≤ (G.crossEdges k).card + max r₁ r₂ :=
    Nat.add_le_add_right hLlen _
  PebblerStrategy.weakenRounds hRounds <|
    PebblerStrategy.pebbleListPrefix G r₁ r₂ (BoundedDAG.liftUpper hk v) L ∅ hStayAll hJumpAt

/-- **Strategy 2 (Upper-First + Cross-Predecessor Fallback, `≤ r₁ + r₂ + d` rounds):**
Pebbler plays `σ₂` inside `G.upperSubDAG k hk` first (at most `r₂` rounds), reaching a leaf `w`
whose upper-internal predecessors are all pebbled. Pebbler then pebbles the `≤ d` cross-predecessors
of `liftUpper hk w` in `G.lowerSubDAG k hk`: if Challenger never jumps, all predecessors of
`liftUpper hk w` are pebbled; if Challenger jumps onto a cross-predecessor, Pebbler finishes inside
`G.lowerSubDAG k hk` via `hlower` in `r₁` rounds. -/
def dt85_win_via_upper_first {n d k r₁ r₂ : ℕ} (G : CompDAG n d) (hk : k ≤ n)
    (v : Fin (n - k))
    (hlower : ∀ u : Fin k, PebblerStrategy (G.lowerSubDAG k hk) r₁ ⟨u, ∅⟩)
    (σ₂ : PebblerStrategy (G.upperSubDAG k hk) r₂ ⟨v, ∅⟩) :
    PebblerStrategy G (r₁ + r₂ + d) ⟨BoundedDAG.liftUpper hk v, ∅⟩ :=
  have hLift := PebblerStrategy.liftUpperWithCont G hk ∅ σ₂ (rLeaf := d + r₁) fun w Q₂ hQ₂ => by
    let Pcur : Finset (Fin n) := ∅ ∪ Q₂.image (BoundedDAG.liftUpper hk)
    let crossW : Finset (Fin n) := (G.preds (BoundedDAG.liftUpper hk w)).filter fun u => u.val < k
    let L : List (Fin n) := crossW.sort (· ≤ ·)
    have hLlen : L.length ≤ d := by
      rw [Finset.length_sort]
      exact le_trans (Finset.card_filter_le _ _) (G.indeg_le _)
    have hStayWon : (⟨BoundedDAG.liftUpper hk w, Pcur ∪ L.toFinset⟩ : PebbleGameState n).isWon G := by
      intro u hu
      by_cases huk : u.val < k
      · apply Finset.mem_union_right
        rw [List.mem_toFinset, Finset.mem_sort]
        exact Finset.mem_filter.mpr ⟨hu, huk⟩
      · apply Finset.mem_union_left
        dsimp only [Pcur]
        rw [Finset.empty_union]
        have hult := u.isLt
        let u₂ : Fin (n - k) := ⟨u.val - k, by omega⟩
        have huEq : BoundedDAG.liftUpper hk u₂ = u :=
          Fin.ext (by simp [BoundedDAG.liftUpper, u₂]; omega)
        have huPred : u₂ ∈ (G.upperSubDAG k hk).preds w := by
          rw [G.mem_upperSubDAG_preds, huEq]; exact hu
        exact Finset.mem_image.mpr ⟨u₂, hQ₂ huPred, huEq⟩
    have hJumpAt : ∀ (i : ℕ) (hi : i < L.length),
        PebblerStrategy G r₁ ⟨L[i], Pcur ∪ (L.take i).toFinset⟩ := fun i hi => by
      have hmemC : L[i] ∈ crossW := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
      have hlt : L[i].val < k := (Finset.mem_filter.mp hmemC).2
      exact PebblerStrategy.weakenPebbles (Finset.empty_subset _)
        (dt85_win_lower_half G hk L[i] hlt (hlower ⟨L[i].val, hlt⟩))
    have hRounds : L.length + max r₁ 0 ≤ d + r₁ := by omega
    exact PebblerStrategy.weakenRounds hRounds <|
      PebblerStrategy.pebbleListPrefix G r₁ 0 (BoundedDAG.liftUpper hk w) L Pcur
        (.done hStayWon) hJumpAt
  have hP0 : (∅ : Finset (Fin n)) ∪ (∅ : Finset (Fin (n - k))).image (BoundedDAG.liftUpper hk) =
      ∅ := by simp
  have hR : r₂ + (d + r₁) ≤ r₁ + r₂ + d := by omega
  PebblerStrategy.weakenRounds hR (PebblerStrategy.castPebbles hP0 hLift)

/-! ## Section 3: Unconditional Dymond–Tompa (1985) `O(n / log n)` Theorem -/

/-- Helper: dividing a nonnegative rational by a rational `≥ 1` does not increase it. -/
private theorem rat_div_le_self {a b : ℚ} (ha : 0 ≤ a) (hb : 1 ≤ b) : a / b ≤ a := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- Helper: if `(x : ℚ) ≤ (a : ℚ) / (b : ℚ) + 1` with `b > 0`, then `x ≤ a / b + 1`. -/
private theorem nat_le_div_add_one_of_rat_le {x a b : ℕ} (hb : 0 < b)
    (h : (x : ℚ) ≤ (a : ℚ) / (b : ℚ) + 1) : x ≤ a / b + 1 := by
  have hbq : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have hmul : (x : ℚ) * (b : ℚ) ≤ (a : ℚ) + (b : ℚ) := by
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hbq)
    have h2 : ((a : ℚ) / (b : ℚ) + 1) * (b : ℚ) = (a : ℚ) + (b : ℚ) := by field_simp
    linarith
  have hnat : x * b ≤ a + b := by exact_mod_cast hmul
  have hdiv : (a + b) / b = a / b + 1 := Nat.add_div_right a hb
  rw [← hdiv]
  exact (Nat.le_div_iff_mul_le hb).mpr hnat

/-- Helper: `((a / b + 1 : ℕ) : ℚ) ≤ (a : ℚ) / (b : ℚ) + 1` for `b > 0`. -/
private theorem nat_div_add_one_le_rat {a b : ℕ} (hb : 0 < b) :
    ((a / b + 1 : ℕ) : ℚ) ≤ (a : ℚ) / (b : ℚ) + 1 := by
  have hbq : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have hmul : (a / b) * b ≤ a := Nat.div_mul_le_self a b
  have hq : ((a / b : ℕ) : ℚ) * (b : ℚ) ≤ (a : ℚ) := by exact_mod_cast hmul
  have hdiv : ((a / b : ℕ) : ℚ) ≤ (a : ℚ) / (b : ℚ) := (le_div_iff₀ hbq).mpr hq
  push_cast
  linarith

/-- Explicit integer round budget `dt85EdgeBudget d m = (128 * d * m) / hpvLog m + 1` for a
`CompDAG` with `m` edges and maximum in-degree `d`. -/
def dt85EdgeBudget (d m : ℕ) : ℕ := (128 * d * m) / hpvLog m + 1

/-- Rational upper bound on `dt85EdgeBudget d m`:
`(dt85EdgeBudget d m : ℚ) ≤ (128 * d : ℚ) * hpvPhi m + 1`. -/
theorem dt85EdgeBudget_le_rat (d m : ℕ) :
    (dt85EdgeBudget d m : ℚ) ≤ (128 * d : ℚ) * hpvPhi m + 1 := by
  unfold dt85EdgeBudget hpvPhi
  have h := nat_div_add_one_le_rat (a := 128 * d * m) (hpvLog_pos m)
  have hrew : ((128 * d * m : ℕ) : ℚ) / (hpvLog m : ℚ) + 1 =
      (128 * (d : ℚ)) * ((m : ℚ) / (hpvLog m : ℚ)) + 1 := by
    push_cast; ring
  linarith

/-- **Flagship Dymond–Tompa (1985) Edge-Form Two-Player Pebble-Game Upper Bound:**
For every `d ≥ 1` and every `CompDAG n d`, Pebbler wins from every initial challenge vertex `v` in
at most `dt85EdgeBudget d G.edgeCount` rounds (satisfying `≤ 128 * d * m / log₂ m + 1`). -/
theorem dt85_edge_pebble_game_ub {d : ℕ} (hd : 1 ≤ d) :
    ∀ (m : ℕ) {n : ℕ} (G : CompDAG n d), G.edgeCount = m →
      PebblerWins G (dt85EdgeBudget d m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n G hEm v
    let K : ℚ := (128 * d : ℚ)
    have hKge : (128 : ℚ) ≤ K := by
      dsimp only [K]
      have hd1 : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
      linarith
    have hKnn : (0 : ℚ) ≤ K := by linarith
    have hBudgetEq : ((128 * d * m : ℕ) : ℚ) / (hpvLog m : ℚ) + 1 = K * hpvPhi m + 1 := by
      dsimp only [K]; unfold hpvPhi; push_cast; ring
    -- Base regime: `m < 2^18 * d`.
    by_cases hbase : m < 2 ^ 18 * d
    · have hm_le : m ≤ dt85EdgeBudget d m := by
        apply nat_le_div_add_one_of_rat_le (hpvLog_pos m)
        rw [hBudgetEq]
        by_cases hm0 : m = 0
        · subst hm0; simp [hpvPhi]
        · have hlog_le : hpvLog m ≤ 128 * d := by
            have hpow_gt : m < 2 ^ (18 + d) := by
              have hdlt : d < 2 ^ d := Nat.lt_two_pow_self
              calc m < 2 ^ 18 * d := hbase
                _ < 2 ^ 18 * 2 ^ d := Nat.mul_lt_mul_of_pos_left hdlt (by positivity)
                _ = 2 ^ (18 + d) := (Nat.pow_add 2 18 d).symm
            have hlt : Nat.log 2 m < 18 + d := Nat.log_lt_of_lt_pow hm0 hpow_gt
            unfold hpvLog; omega
          have hpos : (0 : ℚ) < (hpvLog m : ℚ) := by exact_mod_cast hpvLog_pos m
          have hlogq : (hpvLog m : ℚ) ≤ K := by dsimp only [K]; exact_mod_cast hlog_le
          have hmle : (m : ℚ) ≤ K * hpvPhi m := by
            unfold hpvPhi
            rw [show K * ((m : ℚ) / (hpvLog m : ℚ)) = (K * (m : ℚ)) / (hpvLog m : ℚ) by ring]
            rw [le_div_iff₀ hpos]
            nlinarith
          linarith
      exact ⟨PebblerStrategy.weakenRounds (hEm ▸ hm_le) (dt85_win_base_activeSources G v)⟩
    · -- Inductive regime: `m ≥ 2^18 * d`.
      have hm_ge : 2 ^ 18 * d ≤ m := Nat.le_of_not_lt hbase
      have hm_pow : 2 ^ 18 ≤ m := le_trans (Nat.le_mul_of_pos_right (2 ^ 18) hd) hm_ge
      have hL18 : 18 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by omega) hm_pow
      set L := Nat.log 2 m
      have hLm : hpvLog m = L := by unfold hpvLog; omega
      have hMle : 3 * m / 4 ≤ G.edgeCount := by rw [hEm]; omega
      obtain ⟨k, hk, hm1_hi, hm1_lo_raw⟩ := G.exists_balanced_topo_cut (3 * m / 4) hMle
      set m₁ := (G.lowerSubDAG k hk).edgeCount
      set m₂ := (G.upperSubDAG k hk).edgeCount
      set c := (G.crossEdges k).card
      have hsplit : m₁ + m₂ + c = m := by rw [← hEm]; exact G.edgeCount_split k hk
      have h1hi : 4 * m₁ ≤ 3 * m := by omega
      have h1lo_d : 16 * d ≤ m := by omega
      have h1lo : m ≤ 2 * m₁ := by omega
      have h2hi : 16 * m₂ ≤ 5 * m := by omega
      have hm1_lt : m₁ < m := by omega
      have hm2_lt : m₂ < m := by omega
      set r₁ := dt85EdgeBudget d m₁
      set r₂ := dt85EdgeBudget d m₂
      have hr1_q : (r₁ : ℚ) ≤ K * hpvPhi m₁ + 1 := dt85EdgeBudget_le_rat d m₁
      have hr2_q : (r₂ : ℚ) ≤ K * hpvPhi m₂ + 1 := dt85EdgeBudget_le_rat d m₂
      have hphi1 := hpvPhi_lower_le_four_fifths hL18 h1lo h1hi
      have hphi2 := hpvPhi_top_le_four_fifths hL18 h2hi
      have hphim_nn : (0 : ℚ) ≤ hpvPhi m := div_nonneg (Nat.cast_nonneg _) (by positivity)
      -- Obtain constructive winning strategies on `G₁` for every `u : Fin k` by `Classical.choice`.
      have hlowerProp : ∀ u : Fin k, PebblerWinsFrom (G.lowerSubDAG k hk) r₁ ⟨u, ∅⟩ :=
        ih m₁ hm1_lt (G.lowerSubDAG k hk) rfl
      let hlower : ∀ u : Fin k, PebblerStrategy (G.lowerSubDAG k hk) r₁ ⟨u, ∅⟩ :=
        fun u => Classical.choice (hlowerProp u)
      -- Target in lower half `G₁`: lift directly.
      by_cases hv : v.val < k
      · have hr1_le : r₁ ≤ dt85EdgeBudget d m := by
          apply nat_le_div_add_one_of_rat_le (hpvLog_pos m)
          rw [hBudgetEq]
          have hmul1 : K * hpvPhi m₁ ≤ K * ((4 / 5 : ℚ) * hpvPhi m) :=
            mul_le_mul_of_nonneg_left hphi1 hKnn
          have hKphi : (0 : ℚ) ≤ K * hpvPhi m := mul_nonneg hKnn hphim_nn
          linarith
        exact ⟨PebblerStrategy.weakenRounds hr1_le (dt85_win_lower_half G hk v hv (hlower ⟨v.val, hv⟩))⟩
      · -- Target in upper half `G₂`.
        have hvlt := v.isLt
        let v₂ : Fin (n - k) := ⟨v.val - k, by omega⟩
        have hvEq : BoundedDAG.liftUpper hk v₂ = v :=
          Fin.ext (by simp [BoundedDAG.liftUpper, v₂]; omega)
        obtain ⟨σ₂⟩ := ih m₂ hm2_lt (G.upperSubDAG k hk) rfl v₂
        -- Case 1: Small cut `c ≤ (K / 10) * hpvPhi m` -> Strategy 1 (`dt85_win_via_cut_boundary`).
        by_cases hcase1 : (c : ℚ) ≤ (K / 10) * hpvPhi m
        · have hle : c + max r₁ r₂ ≤ dt85EdgeBudget d m := by
            apply nat_le_div_add_one_of_rat_le (hpvLog_pos m)
            rw [hBudgetEq]
            have hmul1 : K * hpvPhi m₁ ≤ (4 / 5 : ℚ) * K * hpvPhi m := by
              have := mul_le_mul_of_nonneg_left hphi1 hKnn; linarith
            have hmul2 : K * hpvPhi m₂ ≤ (4 / 5 : ℚ) * K * hpvPhi m := by
              have := mul_le_mul_of_nonneg_left hphi2 hKnn; linarith
            have hmax_le : max (r₁ : ℚ) (r₂ : ℚ) ≤ (4 / 5 : ℚ) * K * hpvPhi m + 1 :=
              max_le (by linarith) (by linarith)
            have h9 : (K / 10) * hpvPhi m + (4 / 5 : ℚ) * K * hpvPhi m =
                (9 / 10 : ℚ) * (K * hpvPhi m) := by ring
            have hKphi : (0 : ℚ) ≤ K * hpvPhi m := mul_nonneg hKnn hphim_nn
            have hcast : ((c + max r₁ r₂ : ℕ) : ℚ) = (c : ℚ) + max (r₁ : ℚ) (r₂ : ℚ) := by
              push_cast; rfl
            linarith
          have σ := PebblerStrategy.weakenRounds hle (dt85_win_via_cut_boundary G hk v₂ hlower σ₂)
          exact ⟨hvEq ▸ σ⟩
        -- Case 2: Tiny upper half `16 * m₂ ≤ m` -> Strategy 2 (`dt85_win_via_upper_first`).
        · by_cases hcase2 : 16 * m₂ ≤ m
          · have hle : r₁ + r₂ + d ≤ dt85EdgeBudget d m := by
              apply nat_le_div_add_one_of_rat_le (hpvLog_pos m)
              rw [hBudgetEq]
              have hphi2s := hpvPhi_small_le_one_seventh hL18 hcase2
              have h256 := m_div_log_sq_ge_256 hL18
              have hphim_ge : (256 : ℚ) ≤ hpvPhi m := by
                unfold hpvPhi
                rw [hLm]
                have hL18q : (18 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL18
                have hLge1 : (1 : ℚ) ≤ (L : ℚ) := by linarith
                have hdiv : (m : ℚ) / ((L : ℚ) ^ 2) ≤ (m : ℚ) / (L : ℚ) := by
                  rw [sq, ← div_div]
                  exact rat_div_le_self (div_nonneg (Nat.cast_nonneg _) (by linarith)) hLge1
                linarith
              have hmul1 : K * hpvPhi m₁ ≤ (4 / 5 : ℚ) * (K * hpvPhi m) := by
                have := mul_le_mul_of_nonneg_left hphi1 hKnn; linarith
              have hmul2 : K * hpvPhi m₂ ≤ (1 / 7 : ℚ) * (K * hpvPhi m) := by
                have := mul_le_mul_of_nonneg_left hphi2s hKnn; linarith
              have hdq : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
              have hgap : (d : ℚ) + 1 ≤ (2 / 35 : ℚ) * (K * hpvPhi m) := by
                have h1 : (256 : ℚ) * K ≤ K * hpvPhi m := by
                  have := mul_le_mul_of_nonneg_left hphim_ge hKnn; linarith
                have h2 : K = 128 * (d : ℚ) := rfl
                linarith
              have hcast : ((r₁ + r₂ + d : ℕ) : ℚ) = (r₁ : ℚ) + (r₂ : ℚ) + (d : ℚ) := by
                push_cast; rfl
              linarith
            have σ := PebblerStrategy.weakenRounds hle (dt85_win_via_upper_first G hk v₂ hlower σ₂)
            exact ⟨hvEq ▸ σ⟩
          -- Case 3: Large cut `c > (K / 10) * hpvPhi m` AND `16 * m₂ > m` -> Strategy 2.
          · have hle : r₁ + r₂ + d ≤ dt85EdgeBudget d m := by
              apply nat_le_div_add_one_of_rat_le (hpvLog_pos m)
              rw [hBudgetEq]
              have h2lo : m ≤ 16 * m₂ := by omega
              have hsum3 := hpvPhi_sum_case3 hL18 hsplit h1lo h1hi h2lo h2hi
              have hcgt : (K / 10) * hpvPhi m < (c : ℚ) := lt_of_not_ge hcase1
              have hLpos : (0 : ℚ) < (L : ℚ) := by positivity
              set Q : ℚ := (m : ℚ) / ((L : ℚ) ^ 2)
              have hcdiv : (K / 10) * Q < (c : ℚ) / (L : ℚ) := by
                have h1 : (K / 10) * hpvPhi m / (L : ℚ) < (c : ℚ) / (L : ℚ) :=
                  div_lt_div_of_pos_right hcgt hLpos
                have h2 : (K / 10) * hpvPhi m / (L : ℚ) = (K / 10) * Q := by
                  dsimp only [Q]; unfold hpvPhi; rw [hLm]; field_simp
                linarith
              have hQ256 : (256 : ℚ) ≤ Q := m_div_log_sq_ge_256 hL18
              have hdq : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
              have hKeq : K = 128 * (d : ℚ) := rfl
              have hKdiff : (9 : ℚ) * K ≤ K * (K / 10) - 3 * K := by
                have h1 : (9 : ℚ) ≤ K / 10 - 3 := by linarith
                have h2 := mul_le_mul_of_nonneg_left h1 hKnn
                linarith
              have hKdiffQ : (9 : ℚ) * K * 256 ≤ (K * (K / 10) - 3 * K) * Q := by
                have h1 := mul_le_mul_of_nonneg_right hKdiff (by linarith : (0 : ℚ) ≤ Q)
                have h2 := mul_le_mul_of_nonneg_left hQ256 (by linarith : (0 : ℚ) ≤ 9 * K)
                linarith
              have hgap : 3 * K * Q + (d : ℚ) + 1 ≤ K * ((K / 10) * Q) := by linarith
              have h3Q : 3 * (m : ℚ) / ((L : ℚ) ^ 2) = 3 * Q := by dsimp only [Q]; ring
              have hsum3' : hpvPhi m₁ + hpvPhi m₂ ≤ hpvPhi m - (c : ℚ) / (L : ℚ) + 3 * Q := by
                rw [← h3Q]; exact hsum3
              have hsumK : K * (hpvPhi m₁ + hpvPhi m₂) ≤
                  K * (hpvPhi m - (c : ℚ) / (L : ℚ) + 3 * Q) :=
                mul_le_mul_of_nonneg_left hsum3' hKnn
              have hKc : K * ((K / 10) * Q) ≤ K * ((c : ℚ) / (L : ℚ)) :=
                mul_le_mul_of_nonneg_left (le_of_lt hcdiv) hKnn
              have hcast : ((r₁ + r₂ + d : ℕ) : ℚ) = (r₁ : ℚ) + (r₂ : ℚ) + (d : ℚ) := by
                push_cast; rfl
              linarith
            have σ := PebblerStrategy.weakenRounds hle (dt85_win_via_upper_first G hk v₂ hlower σ₂)
            exact ⟨hvEq ▸ σ⟩

/-- Explicit vertex-form constant `dt85VertexConst d = 256 * d * d + 1`. -/
def dt85VertexConst (d : ℕ) : ℕ := 256 * d * d + 1

/-- Explicit vertex-form round budget `dt85VertexBudget d n = dt85VertexConst d * (n / max 1 (log₂ n) + 1)`. -/
def dt85VertexBudget (d n : ℕ) : ℕ := dt85VertexConst d * (n / max 1 (Nat.log 2 n) + 1)

/-- **Flagship Dymond–Tompa (1985) Vertex-Form `O(n / log n)` Two-Player Pebble-Game Upper Bound
(Rational Form):**
For every `d ≥ 2` and every `CompDAG n d` with `n ≥ 2`, there exists `r` such that
`PebblerWins G r` and `(r : ℚ) ≤ (dt85VertexConst d : ℚ) * (n : ℚ) / (Nat.log 2 n : ℚ)`. -/
theorem dt85_vertex_pebble_game_ub_rat {n d : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    (G : CompDAG n d) :
    ∃ r : ℕ, PebblerWins G r ∧
      (r : ℚ) ≤ (dt85VertexConst d : ℚ) * (n : ℚ) / (Nat.log 2 n : ℚ) := by
  refine ⟨dt85EdgeBudget d G.edgeCount, dt85_edge_pebble_game_ub (by omega : 1 ≤ d) G.edgeCount G rfl, ?_⟩
  have hbud := dt85EdgeBudget_le_rat d G.edgeCount
  have hconv := hpvPhi_edge_le_vertex hd G.edgeCount_le_mul
  have hL : hpvLog n = Nat.log 2 n := hpvLog_eq_log hn
  have hLpos : (0 : ℚ) < (Nat.log 2 n : ℚ) := by
    have : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) (by simpa using hn)
    positivity
  have h1le : (1 : ℚ) ≤ (n : ℚ) / (Nat.log 2 n : ℚ) := by
    rw [le_div_iff₀ hLpos, one_mul]
    have hlt : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
    exact_mod_cast (Nat.le_of_lt hlt)
  have hphiEq : hpvPhi n = (n : ℚ) / (Nat.log 2 n : ℚ) := by unfold hpvPhi; rw [hL]
  rw [hphiEq] at hconv
  unfold dt85VertexConst
  push_cast
  have hring : (128 * (d : ℚ)) * ((2 * (d : ℚ)) * ((n : ℚ) / (Nat.log 2 n : ℚ))) =
      (256 * (d : ℚ) * (d : ℚ)) * ((n : ℚ) / (Nat.log 2 n : ℚ)) := by ring
  have hring2 : (256 * (d : ℚ) * (d : ℚ) + 1) * (n : ℚ) / (Nat.log 2 n : ℚ) =
      (256 * (d : ℚ) * (d : ℚ)) * ((n : ℚ) / (Nat.log 2 n : ℚ)) + (n : ℚ) / (Nat.log 2 n : ℚ) := by
    ring
  rw [hring2]
  have hdnn : (0 : ℚ) ≤ 128 * (d : ℚ) := by positivity
  have hmul : (128 * (d : ℚ)) * hpvPhi G.edgeCount ≤
      (128 * (d : ℚ)) * ((2 * (d : ℚ)) * ((n : ℚ) / (Nat.log 2 n : ℚ))) :=
    mul_le_mul_of_nonneg_left hconv hdnn
  linarith

/-- **Integer-Division Form of the Dymond–Tompa (1985) `O(n / log n)` Pebble-Game Upper Bound
(All `n`):**
For every `d ≥ 2` and every `CompDAG n d`, `PebblerWins G (dt85VertexBudget d n)`. -/
theorem dt85_vertex_pebble_game_ub {n d : ℕ} (hd : 2 ≤ d) (G : CompDAG n d) :
    PebblerWins G (dt85VertexBudget d n) := by
  by_cases hn : 2 ≤ n
  · obtain ⟨r, hwin, hr⟩ := dt85_vertex_pebble_game_ub_rat hd hn G
    set L := Nat.log 2 n
    have hL1 : max 1 L = L := hpvLog_eq_log hn
    have hLpos : 0 < L := by
      have : 1 ≤ L := Nat.le_log_of_pow_le (b := 2) (by omega) (show 2 ^ 1 ≤ n by simpa using hn)
      omega
    have hdiv : n < L * (n / L + 1) := by
      have hdm := Nat.div_add_mod n L
      have hmod := Nat.mod_lt n hLpos
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hLposq : (0 : ℚ) < (L : ℚ) := by positivity
    have hdivq : (n : ℚ) / (L : ℚ) ≤ ((n / L + 1 : ℕ) : ℚ) := by
      rw [div_le_iff₀ hLposq]
      have hq : (n : ℚ) ≤ ((L * (n / L + 1) : ℕ) : ℚ) := by exact_mod_cast (Nat.le_of_lt hdiv)
      push_cast at hq ⊢
      linarith
    have hbound : (r : ℚ) ≤ ((dt85VertexConst d * (n / L + 1) : ℕ) : ℚ) := by
      push_cast
      have hCnn : (0 : ℚ) ≤ (dt85VertexConst d : ℚ) := by positivity
      calc (r : ℚ)
          ≤ (dt85VertexConst d : ℚ) * (n : ℚ) / (L : ℚ) := hr
        _ = (dt85VertexConst d : ℚ) * ((n : ℚ) / (L : ℚ)) := by ring
        _ ≤ (dt85VertexConst d : ℚ) * (((n / L : ℕ) : ℚ) + 1) := by
            have := mul_le_mul_of_nonneg_left hdivq hCnn
            simpa using this
    have hle : r ≤ dt85VertexBudget d n := by
      unfold dt85VertexBudget
      rw [hL1]
      exact_mod_cast hbound
    intro v
    rcases hwin v with ⟨σ⟩
    exact ⟨PebblerStrategy.weakenRounds hle σ⟩
  · intro v
    have hn1 : n = 1 := by have := v.isLt; omega
    subst hn1
    have hpreds : G.preds v = ∅ := by
      have hv0 : v = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hv0]; exact preds_zero_eq_empty G (by omega)
    exact ⟨.done (by simp [PebbleGameState.isWon, hpreds])⟩

/-- **Explicit `C · n / log₂(n + 2)` Form of Dymond–Tompa (1985) Theorem 2.1:**
For every `d ≥ 2` and every `CompDAG n d` with `n ≥ 2`, Pebbler wins in at most
`2 * dt85VertexConst d * n / Nat.log 2 (n + 2) + 1` rounds. -/
theorem dt85_vertex_pebble_game_ub_log_add_two {n d : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    (G : CompDAG n d) :
    PebblerWins G (2 * dt85VertexConst d * n / Nat.log 2 (n + 2) + 1) := by
  obtain ⟨r, hwin, hr⟩ := dt85_vertex_pebble_game_ub_rat hd hn G
  have hLpos : 0 < Nat.log 2 n := by
    have : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) (by simpa using hn)
    omega
  have hL2pos : 0 < Nat.log 2 (n + 2) :=
    Nat.lt_of_lt_of_le hLpos (Nat.log_mono_right (by omega))
  -- Since `n + 2 ≤ 2 * n`, `Nat.log 2 (n + 2) ≤ Nat.log 2 n + 1 ≤ 2 * Nat.log 2 n`.
  have hL2_le : Nat.log 2 (n + 2) ≤ 2 * Nat.log 2 n := by
    have h2n : n + 2 ≤ 2 * n := by omega
    have h1 : Nat.log 2 (n + 2) ≤ Nat.log 2 (2 * n) := Nat.log_mono_right h2n
    have h2 : Nat.log 2 (2 * n) = Nat.log 2 n + 1 := by
      rw [Nat.mul_comm]
      exact Nat.log_mul_base (by omega) (by omega)
    omega
  have hrle : r ≤ 2 * dt85VertexConst d * n / Nat.log 2 (n + 2) + 1 := by
    apply nat_le_div_add_one_of_rat_le hL2pos
    have hL2q : (Nat.log 2 (n + 2) : ℚ) ≤ 2 * (Nat.log 2 n : ℚ) := by exact_mod_cast hL2_le
    have hLposq : (0 : ℚ) < (Nat.log 2 n : ℚ) := by positivity
    have hL2posq : (0 : ℚ) < (Nat.log 2 (n + 2) : ℚ) := by positivity
    have hstep : (dt85VertexConst d : ℚ) * (n : ℚ) / (Nat.log 2 n : ℚ) ≤
        ((2 * dt85VertexConst d * n : ℕ) : ℚ) / (Nat.log 2 (n + 2) : ℚ) := by
      push_cast
      rw [div_le_div_iff₀ hLposq hL2posq]
      have hnn : (0 : ℚ) ≤ (dt85VertexConst d : ℚ) * (n : ℚ) := by positivity
      nlinarith
    linarith
  intro v
  rcases hwin v with ⟨σ⟩
  exact ⟨PebblerStrategy.weakenRounds hrle σ⟩

end PNP.DT85SublinearPebbleStrategyCore
