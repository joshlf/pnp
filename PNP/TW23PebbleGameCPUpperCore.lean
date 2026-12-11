/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TW23GraphIsoCPFormulasCore
import PNP.BijectivePebbleGameAndCountingLogicCore
import PNP.AtseriasManevaSAToCountingLogicSandwich
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Cutting Planes Upper Bounds from Hella's Bijective `k`-Pebble Game & Counting Logic `C^k`

This module mechanizes Section 3.1 (Lemma 22, Theorem 23, and Corollaries 24–25) of
**Jacobo Torán and Florian Wörz**, *"Cutting Planes Width and the Complexity of Graph Isomorphism
Refutations"* (*SAT 2023*, LIPIcs vol. 271, pp. 26:1–26:19,
`https://doi.org/10.4230/LIPIcs.SAT.2023.26`; *ECCC* TR23-063,
`https://eccc.weizmann.ac.il/report/2023/063/`; *ACM Trans. Comput. Logic* 25(4), 2024,
`https://doi.org/10.1145/3677121`), bridging Hella's bijective `k`-pebble game
(`PNP.BijectivePebbleGameAndCountingLogicCore`) to simultaneous rank-, cutwidth-, and size-bounded
Cutting Planes derivations (`PNP.TW23GraphIsoCPFormulasCore`):

1. **Position-Invariant Pebble Game & Clause Encoding (`Section 1`):**
   - Defines the clause inequality `posClauseLineq p` encoding `∑_{(u,v) ∈ p} (1 - x_{u,v}) ≥ 1`
     (equivalently `-∑_{(u,v) ∈ p} x_{u,v} ≥ 1 - |p|`), with `posClauseLineq ∅ = contradictionIneq`
     and `lineqWidth (posClauseLineq p) ≤ p.card`.
   - Proves `duplicatorWinsRounds_of_setOfCfg_subset`: round-bounded Duplicator victory depends
     only on the pebbled pair set `setOfCfg cfg` and is antitone under inclusion, yielding the
     set-indexed winning predicate `DuplicatorWinsPos G H k r p`.

2. **TW '23 Lemma 22 — Hall Deficient Biclique-Closed Set (`Section 2`):**
   - Proves `stepCompatRel_difunctional` (using symmetry and transitivity of `DuplicatorWinsRounds`)
     and `tw23_lemma22_hall_deficient_set`: whenever `isPartialIso G H cfg = true` and Spoiler wins
     in `r + 1` rounds, there exist a pebble `i : Fin k` and vertex sets `S, T ⊆ Fin n` with
     `|T| < |S|`, `N_B(S) = T`, `N_B(T) ⊆ S`, and `¬ stepCompatRel G H r cfg i u v` whenever
     `u ∈ S ↔ v ∉ T`.

3. **TW '23 Theorem 23 & Corollaries 24–25 — Bottom-Up DAG CP Upper Bounds (`Section 3`):**
   - Proves `tw23_theorem23_pebble_to_cp_deriv`: if `¬ DuplicatorWinsRounds G H k r cfg`, then
     `posClauseLineq (setOfCfg cfg)` admits a single bottom-up DAG Cutting Planes derivation from
     `Iso(G, H)` of **simultaneous** `rank ≤ r`, `cutwidth ≤ k`, and
     `size ≤ 4 * n + 2 * n^2 + n^4 + 2 * (n^2 + 1)^k + 1` (`n^{O(k)}`).
   - Derives `tw23_corollary24_counting_to_cp_refutation` (`C^k` sentence of quantifier rank `≤ r`
     distinguishing `G` and `H` ⇒ simultaneous rank `≤ r`, cutwidth `≤ k`, size `n^{O(k)}`
     refutation of `Iso(G, H)`, plus rank `≤ r`, cutwidth `≤ k` refutation of `MIso(G, H)`) and
     `tw23_corollary25_wl_to_poly_size_cp_refutation` (`¬ CountingLogicEquiv G H k` /
     `¬ KWLIndistinguishable G H k` ⇒ simultaneous cutwidth `≤ k`, rank `≤ (n^2 + 1)^k`, size
     `n^{O(k)}` CP refutation).

## References

- Jacobo Torán and Florian Wörz (2023), *Cutting Planes Width and the Complexity of Graph
  Isomorphism Refutations*, SAT 2023, LIPIcs vol. 271, pp. 26:1–26:19
  (`https://doi.org/10.4230/LIPIcs.SAT.2023.26`); ECCC TR23-063
  (`https://eccc.weizmann.ac.il/report/2023/063/`).
- Jacobo Torán and Florian Wörz (2024), *Cutting Planes Width and the Complexity of Graph
  Isomorphism Refutations*, *ACM Trans. Comput. Logic* 25(4), Art. 19
  (`https://doi.org/10.1145/3677121`).
- Lauri Hella (1996), *Logical hierarchies in PTIME*, Information and Computation 129(1):1–19.
-/

set_option autoImplicit false

namespace PNP.TW23PebbleGameCPUpperCore

open Classical
open PNP.GraphOrderingPrincipleCore
open PNP.BoundedDepthFregeAndInterpolation
open PNP.CuttingPlanesFixedDivisorCore
open PNP.TW23GraphIsoCPFormulasCore
open PNP.BijectivePebbleGameAndCountingLogicCore
open PNP.AtseriasManevaSAToCountingLogicSandwich

/-! ## Section 1: Position-Invariant Bijective Pebble Game & Clause Encoding -/

/-- Cutting Planes clause inequality encoding the negation of a pebbled position
`p : Finset (Fin n × Fin n)`: `-∑_{(u,v) ∈ p} x_{u,v} ≥ 1 - |p|`, equivalently
`∑_{(u,v) ∈ p} (1 - x_{u,v}) ≥ 1`. -/
def posClauseLineq {n : Nat} (p : Finset (Fin n × Fin n)) : CPLineq (n * n) where
  coeffs := fun x =>
    if h : 0 < n then
      if (isoBlock n h x, isoCol n h x) ∈ p then -1 else 0
    else 0
  rhs := 1 - (p.card : Int)

/-- On the empty position `∅`, `posClauseLineq ∅` is a syntactic contradiction (`0 ≥ 1`). -/
theorem posClauseLineq_empty_isContradiction (n : Nat) :
    (posClauseLineq (n := n) ∅).isContradiction = true := by
  dsimp only [CPLineq.isContradiction, posClauseLineq]
  simp only [Finset.card_empty, Nat.cast_zero, sub_zero, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨List.all_eq_true.mpr fun x _ => ?_, by omega⟩
  split_ifs with h1 h2
  · exact False.elim (Finset.notMem_empty _ h2)
  · rfl
  · rfl

/-- Coefficient of `posClauseLineq p` on variable `isoVar n u v`. -/
@[simp] theorem posClauseLineq_coeffs_isoVar {n : Nat} (p : Finset (Fin n × Fin n))
    (u v : Fin n) :
    (posClauseLineq p).coeffs (isoVar n u v) = if (u, v) ∈ p then -1 else 0 := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  simp [posClauseLineq, hn]

/-- The support size (`lineqWidth`) of `posClauseLineq p` is at most `p.card`. -/
theorem lineqWidth_posClauseLineq_le {n : Nat} (p : Finset (Fin n × Fin n)) :
    lineqWidth (posClauseLineq p) ≤ p.card := by
  dsimp only [lineqWidth]
  have hsub : lineqSupport (posClauseLineq p) ⊆ p.image fun uv => isoVar n uv.1 uv.2 := by
    intro x hx
    have hne := (Finset.mem_filter.mp hx).2
    dsimp only [posClauseLineq] at hne
    by_cases hn : 0 < n
    · simp only [hn, ↓reduceDIte] at hne
      have hmem : (isoBlock n hn x, isoCol n hn x) ∈ p := by
        by_contra hnm; simp [hnm] at hne
      exact Finset.mem_image.mpr ⟨(isoBlock n hn x, isoCol n hn x), hmem, isoVar_block_col hn x⟩
    · simp [hn] at hne
  exact Nat.le_trans (Finset.card_le_card hsub) Finset.card_image_le

/-- Cardinality of `allOptPairs n` is `n * n + 1`. -/
theorem allOptPairs_length (n : Nat) : (allOptPairs n).length = n * n + 1 := by
  dsimp only [allOptPairs]
  have hflat : ∀ {α β : Type} (xs : List α) (f : α → List β) (c : Nat),
      (∀ x ∈ xs, (f x).length = c) → (xs.flatMap f).length = xs.length * c := by
    intro α β xs f c hc
    induction xs with
    | nil => simp
    | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons,
          hc x List.mem_cons_self, ih fun y hy => hc y (List.mem_cons_of_mem _ hy)]
        ring
  rw [List.length_cons, hflat (List.finRange n) _ n (fun _ _ => by simp)]
  simp

/-- Cardinality of `allPairConfigs n k` is `(n * n + 1) ^ k`. -/
theorem allPairConfigs_length (n k : Nat) : (allPairConfigs n k).length = (n * n + 1) ^ k := by
  have hflat : ∀ {α β : Type} (xs : List α) (f : α → List β) (c : Nat),
      (∀ x ∈ xs, (f x).length = c) → (xs.flatMap f).length = xs.length * c := by
    intro α β xs f c hc
    induction xs with
    | nil => simp
    | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons,
          hc x List.mem_cons_self, ih fun y hy => hc y (List.mem_cons_of_mem _ hy)]
        ring
  induction k with
  | zero => simp [allPairConfigs]
  | succ k ih =>
      dsimp only [allPairConfigs]
      rw [hflat (allOptPairs n) _ ((n * n + 1) ^ k) (fun _ _ => by rw [List.length_map, ih]),
        allOptPairs_length]
      ring

/-- Every `p : Finset (Fin n × Fin n)` with `p.card ≤ k` is realized as `setOfCfg cfg` for some
`cfg : PebbleConfig n k`. -/
theorem exists_cfg_of_card_le {n k : Nat} (p : Finset (Fin n × Fin n)) (hp : p.card ≤ k) :
    ∃ cfg : PebbleConfig n k, setOfCfg cfg = p := by
  let L := p.toList
  have hlen : L.length ≤ k := by simpa [L] using hp
  refine ⟨fun i => L[i.val]?, ?_⟩
  ext q
  rw [mem_setOfCfg_iff]
  constructor
  · rintro ⟨i, hi⟩
    exact Finset.mem_toList.mp (List.mem_of_getElem? hi)
  · intro hq
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hq)
    refine ⟨⟨idx, Nat.lt_of_lt_of_le hidx hlen⟩, ?_⟩
    dsimp only [L]; rw [List.getElem?_eq_getElem hidx, hget]

/-- `isPartialIso G H cfg = true` is equivalent to `IsFinsetPartialIso G H (setOfCfg cfg)`. -/
theorem isPartialIso_iff_finsetPartialIso {n k : Nat} (G H : SimpleGraphSpec n)
    (cfg : PebbleConfig n k) :
    isPartialIso G H cfg = true ↔ IsFinsetPartialIso G H (setOfCfg cfg) := by
  constructor
  · intro h p₁ hp₁ p₂ hp₂
    obtain ⟨i, hi⟩ := (mem_setOfCfg_iff cfg p₁).mp hp₁
    obtain ⟨j, hj⟩ := (mem_setOfCfg_iff cfg p₂).mp hp₂
    exact (isPartialIso_eq_true_iff G H cfg).mp h i j p₁.1 p₁.2 p₂.1 p₂.2 hi hj
  · exact isPartialIso_of_finsetPartialIso

/-- Pigeonhole pebble-selection lemma: if `p ⊆ setOfCfg cfg` and `p.card < k`, there is a pebble
slot `j : Fin k` whose removal preserves `p ⊆ setOfCfg (setPebble cfg j none)`. -/
theorem exists_pebble_preserving_subset {n k : Nat} (cfg : PebbleConfig n k)
    (p : Finset (Fin n × Fin n)) (hp : p ⊆ setOfCfg cfg) (hlt : p.card < k) :
    ∃ j : Fin k, p ⊆ setOfCfg (setPebble cfg j none) := by
  by_cases hnone : ∃ j : Fin k, cfg j = none
  · obtain ⟨j, hj⟩ := hnone
    refine ⟨j, ?_⟩
    have heq : setPebble cfg j none = cfg := by
      funext i; dsimp only [setPebble]; by_cases h : i = j <;> simp [h, hj]
    rwa [heq]
  · push Not at hnone
    by_cases hout : ∃ j : Fin k, ∃ q, cfg j = some q ∧ q ∉ p
    · obtain ⟨j, q, hj, hq⟩ := hout
      refine ⟨j, fun x hx => ?_⟩
      obtain ⟨i, hi⟩ := (mem_setOfCfg_iff cfg x).mp (hp hx)
      have hne : i ≠ j := by
        intro heq; subst heq; rw [hj] at hi
        exact hq (Option.some.inj hi ▸ hx)
      exact (mem_setOfCfg_iff _ x).mpr ⟨i, by dsimp only [setPebble]; simp [hne, hi]⟩
    · push Not at hout
      let f : Fin k → Fin n × Fin n := fun j => (cfg j).get (Option.isSome_iff_ne_none.mpr (hnone j))
      have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin k)), f j ∈ p := by
        intro j _
        have hsome : cfg j = some (f j) := (Option.some_get _).symm
        exact hout j (f j) hsome
      have hcard : p.card < (Finset.univ : Finset (Fin k)).card := by simpa using hlt
      obtain ⟨j₁, _, j₂, _, hne, heq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
      have hcfg_eq : cfg j₁ = cfg j₂ := by
        rw [← Option.some_get (Option.isSome_iff_ne_none.mpr (hnone j₁)),
          ← Option.some_get (Option.isSome_iff_ne_none.mpr (hnone j₂))]
        exact congrArg some heq
      refine ⟨j₁, fun x hx => ?_⟩
      obtain ⟨i, hi⟩ := (mem_setOfCfg_iff cfg x).mp (hp hx)
      by_cases hij : i = j₁
      · subst hij
        exact (mem_setOfCfg_iff _ x).mpr ⟨j₂, by
          dsimp only [setPebble]; simp [Ne.symm hne, ← hcfg_eq, hi]⟩
      · exact (mem_setOfCfg_iff _ x).mpr ⟨i, by dsimp only [setPebble]; simp [hij, hi]⟩

/-- **Position-Invariance & Antitonicity of `DuplicatorWinsRounds`:**
If `setOfCfg cfg₁ ⊆ setOfCfg cfg₂` and Duplicator wins `r` rounds from `cfg₂`, then Duplicator
also wins `r` rounds from `cfg₁`. -/
theorem duplicatorWinsRounds_of_setOfCfg_subset {n k : Nat} {G H : SimpleGraphSpec n} :
    ∀ {r : Nat} {cfg₁ cfg₂ : PebbleConfig n k},
      setOfCfg cfg₁ ⊆ setOfCfg cfg₂ →
      DuplicatorWinsRounds G H k r cfg₂ →
      DuplicatorWinsRounds G H k r cfg₁
  | 0, cfg₁, cfg₂, hsub, h2 => by
      rw [DuplicatorWinsRounds, isPartialIso_iff_finsetPartialIso] at h2 ⊢
      exact fun p₁ hp₁ p₂ hp₂ => h2 p₁ (hsub hp₁) p₂ (hsub hp₂)
  | r + 1, cfg₁, cfg₂, hsub, ⟨hp2, hstep2⟩ => by
      refine ⟨?_, fun i => ?_⟩
      · rw [isPartialIso_iff_finsetPartialIso] at hp2 ⊢
        exact fun p₁ hp₁ p₂ hp₂ => hp2 p₁ (hsub hp₁) p₂ (hsub hp₂)
      · let p₁ := setOfCfg (setPebble cfg₁ i none)
        have hp₁_sub : p₁ ⊆ setOfCfg cfg₂ := fun x hx => by
          obtain ⟨j, hj⟩ := (mem_setOfCfg_iff _ x).mp hx
          dsimp only [setPebble] at hj
          by_cases hji : j = i
          · simp [hji] at hj
          · simp [hji] at hj
            exact hsub ((mem_setOfCfg_iff cfg₁ x).mpr ⟨j, hj⟩)
        obtain ⟨j, hj⟩ :=
          exists_pebble_preserving_subset cfg₂ p₁ hp₁_sub (setOfCfg_erase_card_lt cfg₁ i)
        obtain ⟨f, hf⟩ := hstep2 j
        refine ⟨f, fun u => duplicatorWinsRounds_of_setOfCfg_subset ?_ (hf u)⟩
        rw [setOfCfg_setPebble_some, setOfCfg_setPebble_some]
        exact Finset.insert_subset_insert (u, f.toFun u) hj

/-- Set-indexed round-bounded Duplicator victory predicate on positions
`p : Finset (Fin n × Fin n)`. -/
def DuplicatorWinsPos {n : Nat} (G H : SimpleGraphSpec n) (k r : Nat)
    (p : Finset (Fin n × Fin n)) : Prop :=
  ∃ cfg : PebbleConfig n k, setOfCfg cfg = p ∧ DuplicatorWinsRounds G H k r cfg

/-- `DuplicatorWinsPos G H k r (setOfCfg cfg)` is equivalent to `DuplicatorWinsRounds G H k r cfg`. -/
theorem duplicatorWinsPos_setOfCfg_iff {n k r : Nat} {G H : SimpleGraphSpec n}
    (cfg : PebbleConfig n k) :
    DuplicatorWinsPos G H k r (setOfCfg cfg) ↔ DuplicatorWinsRounds G H k r cfg := by
  constructor
  · rintro ⟨cfg', heq, hwin⟩
    exact duplicatorWinsRounds_of_setOfCfg_subset (by rw [heq]) hwin
  · intro hwin
    exact ⟨cfg, rfl, hwin⟩

/-- On the empty set `∅`, `DuplicatorWinsPos` agrees with `DuplicatorWinsRounds` on
`emptyConfig n k`. -/
theorem duplicatorWinsPos_empty_iff {n k r : Nat} {G H : SimpleGraphSpec n} :
    DuplicatorWinsPos G H k r ∅ ↔ DuplicatorWinsRounds G H k r (emptyConfig n k) := by
  rw [← setOfCfg_empty n k, duplicatorWinsPos_setOfCfg_iff]

/-- At round `0`, `DuplicatorWinsPos G H k 0 p` is equivalent to `IsFinsetPartialIso G H p`
for every position `p` of size `≤ k`. -/
theorem duplicatorWinsPos_zero_iff {n k : Nat} {G H : SimpleGraphSpec n}
    {p : Finset (Fin n × Fin n)} (hp : p.card ≤ k) :
    DuplicatorWinsPos G H k 0 p ↔ IsFinsetPartialIso G H p := by
  obtain ⟨cfg, rfl⟩ := exists_cfg_of_card_le p hp
  rw [duplicatorWinsPos_setOfCfg_iff, DuplicatorWinsRounds, isPartialIso_iff_finsetPartialIso]

/-- `DuplicatorWinsPos` is antitone in the round parameter `r`. -/
theorem duplicatorWinsPos_of_le {n k r₁ r₂ : Nat} {G H : SimpleGraphSpec n}
    {p : Finset (Fin n × Fin n)} (hle : r₁ ≤ r₂) (h : DuplicatorWinsPos G H k r₂ p) :
    DuplicatorWinsPos G H k r₁ p := by
  obtain ⟨cfg, rfl, hwin⟩ := h
  exact ⟨cfg, rfl, DuplicatorWinsRounds.of_le hle hwin⟩

/-! ## Section 2: TW '23 Lemma 22 — Hall Deficient Biclique-Closed Set -/

/-- Bipartite edge relation of compatible `(r)`-round responses when pebble `i` is placed on
`(u, v)` from configuration `cfg`. -/
def stepCompatRel {n k : Nat} (G H : SimpleGraphSpec n) (r : Nat) (cfg : PebbleConfig n k)
    (i : Fin k) (u v : Fin n) : Prop :=
  DuplicatorWinsRounds G H k r (setPebble cfg i (some (u, v)))

/-- Helper: swapping `combineCfg (setOne a i (some u)) (setOne b i (some v))` swaps arguments
when `SameDom a b`. -/
private theorem swapCfg_combineCfg_setOne {n k : Nat} {a b : OneCfg n k} (hdom : SameDom a b)
    (i : Fin k) (u v : Fin n) :
    swapCfg (combineCfg (setOne a i (some u)) (setOne b i (some v))) =
      combineCfg (setOne b i (some v)) (setOne a i (some u)) := by
  funext j
  dsimp only [swapCfg, combineCfg, setOne]
  by_cases hji : j = i
  · simp [hji]
  · simp only [hji, ↓reduceIte]
    have hd := hdom j
    cases ha : a j <;> cases hb : b j <;> simp [ha, hb] at hd ⊢

/-- The one-step response relation `stepCompatRel G H r cfg i` is difunctional (a disjoint union
of complete bipartite graphs, as in TW '23 Lemma 22). -/
theorem stepCompatRel_difunctional {n k r : Nat} {G H : SimpleGraphSpec n}
    (cfg : PebbleConfig n k) (i : Fin k) {u₁ u₂ v₁ v₂ : Fin n}
    (h11 : stepCompatRel G H r cfg i u₁ v₁)
    (h21 : stepCompatRel G H r cfg i u₂ v₁)
    (h22 : stepCompatRel G H r cfg i u₂ v₂) :
    stepCompatRel G H r cfg i u₁ v₂ := by
  let a := cfgFst cfg
  let b := cfgSnd cfg
  have hdom : SameDom a b := cfgFst_sameDom_cfgSnd cfg
  have hdom' : SameDom b a := fun j => (hdom j).symm
  have hrew : ∀ u v, setPebble cfg i (some (u, v)) =
      combineCfg (setOne a i (some u)) (setOne b i (some v)) := fun u v => by
    rw [← combineCfg_fst_snd cfg, setPebble_combineCfg_some]
  dsimp only [stepCompatRel] at h11 h21 h22 ⊢
  rw [hrew u₁ v₁] at h11
  rw [hrew u₂ v₁] at h21
  rw [hrew u₂ v₂] at h22
  rw [hrew u₁ v₂]
  have h21s : DuplicatorWinsRounds H G k r
      (combineCfg (setOne b i (some v₁)) (setOne a i (some u₂))) := by
    rw [← swapCfg_combineCfg_setOne hdom i u₂ v₁]; exact h21.symm
  have h12 : DuplicatorWinsRounds G G k r
      (combineCfg (setOne a i (some u₁)) (setOne a i (some u₂))) :=
    DuplicatorWinsRounds.trans (hdom.setOne_some i u₁ v₁) (hdom'.setOne_some i v₁ u₂) h11 h21s
  exact DuplicatorWinsRounds.trans (SameDom.setOne_some (fun _ => rfl) i u₁ u₂)
    (hdom.setOne_some i u₂ v₂) h12 h22

/-- **TW '23 Lemma 22 (`tw23_lemma22_hall_deficient_set`):**
Whenever `isPartialIso G H cfg = true` and `¬ DuplicatorWinsRounds G H k (r + 1) cfg`, there exist
a pebble `i : Fin k` and vertex sets `S, T : Finset (Fin n)` with `T.card < S.card`,
`N_B(S) = T`, `N_B(T) ⊆ S`, and `¬ stepCompatRel G H r cfg i u v` whenever `u ∈ S ↔ v ∉ T`. -/
theorem tw23_lemma22_hall_deficient_set {n k r : Nat} {G H : SimpleGraphSpec n}
    {cfg : PebbleConfig n k} (hiso : isPartialIso G H cfg = true)
    (hfail : ¬ DuplicatorWinsRounds G H k (r + 1) cfg) :
    ∃ i : Fin k, ∃ S T : Finset (Fin n),
      T.card < S.card ∧
      (∀ u ∈ S, ∀ v : Fin n, stepCompatRel G H r cfg i u v → v ∈ T) ∧
      (∀ v ∈ T, ∃ u ∈ S, stepCompatRel G H r cfg i u v) ∧
      (∀ u : Fin n, ∀ v ∈ T, stepCompatRel G H r cfg i u v → u ∈ S) ∧
      (∀ u v : Fin n, (u ∈ S ↔ v ∉ T) → ¬ stepCompatRel G H r cfg i u v) := by
  have hnotall : ¬ ∀ i : Fin k, ∃ f : FinBij n,
      ∀ u : Fin n, stepCompatRel G H r cfg i u (f.toFun u) := fun hall => hfail ⟨hiso, hall⟩
  push Not at hnotall
  obtain ⟨i, hi⟩ := hnotall
  let nbrsE : Fin n → Finset (Fin n) := fun u =>
    Finset.univ.filter fun v => stepCompatRel G H r cfg i u v
  have hno_inj : ¬ ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u : Fin n, f u ∈ nbrsE u := by
    rintro ⟨f, hinj, hmem⟩
    obtain ⟨u, hu⟩ := hi (finBijOfInjective f hinj)
    have hfv : (finBijOfInjective f hinj).toFun u = f u := rfl
    rw [hfv] at hu
    exact hu (Finset.mem_filter.mp (hmem u)).2
  have hno_hall : ¬ ∀ s : Finset (Fin n), s.card ≤ (s.biUnion nbrsE).card := fun hhall =>
    hno_inj ((Finset.all_card_le_biUnion_card_iff_existsInjective' nbrsE).mp hhall)
  push Not at hno_hall
  obtain ⟨S₀, hS₀⟩ := hno_hall
  let T : Finset (Fin n) := S₀.biUnion nbrsE
  let S : Finset (Fin n) := S₀ ∪ Finset.univ.filter fun u => ∃ v ∈ T, stepCompatRel G H r cfg i u v
  have hS₀_sub : S₀ ⊆ S := Finset.subset_union_left
  have hcard : T.card < S.card := Nat.lt_of_lt_of_le hS₀ (Finset.card_le_card hS₀_sub)
  have hNS : ∀ u ∈ S, ∀ v : Fin n, stepCompatRel G H r cfg i u v → v ∈ T := by
    intro u hu v huv
    rcases Finset.mem_union.mp hu with hu₀ | hu₁
    · exact Finset.mem_biUnion.mpr ⟨u, hu₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩⟩
    · obtain ⟨v₀, hv₀, huv₀⟩ := (Finset.mem_filter.mp hu₁).2
      obtain ⟨u₀, hu₀, hmem₀⟩ := Finset.mem_biUnion.mp hv₀
      have hu₀v₀ := (Finset.mem_filter.mp hmem₀).2
      have hu₀v := stepCompatRel_difunctional cfg i hu₀v₀ huv₀ huv
      exact Finset.mem_biUnion.mpr ⟨u₀, hu₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hu₀v⟩⟩
  have hT_cov : ∀ v ∈ T, ∃ u ∈ S, stepCompatRel G H r cfg i u v := by
    intro v hv
    obtain ⟨u₀, hu₀, hmem₀⟩ := Finset.mem_biUnion.mp hv
    exact ⟨u₀, hS₀_sub hu₀, (Finset.mem_filter.mp hmem₀).2⟩
  have hNT : ∀ u : Fin n, ∀ v ∈ T, stepCompatRel G H r cfg i u v → u ∈ S := by
    intro u v hv huv
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, v, hv, huv⟩)
  refine ⟨i, S, T, hcard, hNS, hT_cov, hNT, fun u v hiff huv => ?_⟩
  by_cases hu : u ∈ S
  · exact (hiff.mp hu) (hNS u hu v huv)
  · have hv : v ∈ T := by_contra fun hnv => hu (hiff.mpr hnv)
    exact hu (hNT u v hv huv)

/-- Position-level corollary of TW '23 Lemma 22: if `|p| ≤ k`, `IsFinsetPartialIso G H p`, and
`¬ DuplicatorWinsPos G H k (r + 1) p`, then there exist `p' ⊆ p` (`|p'| < k`) and `S, T : Finset
(Fin n)` with `T.card < S.card` such that `¬ DuplicatorWinsPos G H k r (insert (u, v) p')` whenever
`u ∈ S ↔ v ∉ T`. -/
theorem tw23_lemma22_pos_form {n k r : Nat} {G H : SimpleGraphSpec n}
    {p : Finset (Fin n × Fin n)} (hp : p.card ≤ k) (hiso : IsFinsetPartialIso G H p)
    (hfail : ¬ DuplicatorWinsPos G H k (r + 1) p) :
    ∃ p' : Finset (Fin n × Fin n), p' ⊆ p ∧ p'.card < k ∧
      ∃ S T : Finset (Fin n), T.card < S.card ∧
        ∀ u v : Fin n, (u ∈ S ↔ v ∉ T) → ¬ DuplicatorWinsPos G H k r (insert (u, v) p') := by
  obtain ⟨cfg, rfl⟩ := exists_cfg_of_card_le p hp
  have hiso' : isPartialIso G H cfg = true := (isPartialIso_iff_finsetPartialIso G H cfg).mpr hiso
  have hfail' : ¬ DuplicatorWinsRounds G H k (r + 1) cfg := fun hw =>
    hfail ((duplicatorWinsPos_setOfCfg_iff cfg).mpr hw)
  obtain ⟨i, S, T, hcard, _, _, _, hbad⟩ := tw23_lemma22_hall_deficient_set hiso' hfail'
  let p' := setOfCfg (setPebble cfg i none)
  have hsub : p' ⊆ setOfCfg cfg := fun x hx => by
    obtain ⟨j, hj⟩ := (mem_setOfCfg_iff _ x).mp hx
    dsimp only [setPebble] at hj
    by_cases hji : j = i
    · simp [hji] at hj
    · simp [hji] at hj
      exact (mem_setOfCfg_iff cfg x).mpr ⟨j, hj⟩
  refine ⟨p', hsub, setOfCfg_erase_card_lt cfg i, S, T, hcard, fun u v hiff hwin => ?_⟩
  have heq : insert (u, v) p' = setOfCfg (setPebble cfg i (some (u, v))) :=
    (setOfCfg_setPebble_some cfg i u v).symm
  rw [heq, duplicatorWinsPos_setOfCfg_iff] at hwin
  exact hbad u v hiff hwin

/-! ## Section 3: Bottom-Up DAG CP Upper Bounds (Theorem 23 & Corollaries 24–25) -/

/-- Helper predicate: inequality `l` already appears in `prev` at some index with rank `≤ r`. -/
def HasLineAt {m : Nat} (prev : List (CPLineq m)) (ranks : List Nat)
    (l : CPLineq m) (r : Nat) : Prop :=
  ∃ idx < prev.length, prev.getD idx (.zero m) = l ∧ ranks.getD idx 0 ≤ r

/-- `HasLineAt` is monotone in the rank bound `r`. -/
theorem HasLineAt.mono_rank {m : Nat} {prev : List (CPLineq m)} {ranks : List Nat}
    {l : CPLineq m} {r₁ r₂ : Nat} (hle : r₁ ≤ r₂) (h : HasLineAt prev ranks l r₁) :
    HasLineAt prev ranks l r₂ := by
  obtain ⟨idx, hlt, hget, hrk⟩ := h
  exact ⟨idx, hlt, hget, Nat.le_trans hrk hle⟩

/-- `HasLineAt` is preserved when appending valid steps to a derivation state. -/
theorem HasLineAt.preserved_append {m : Nat} (prev : List (CPLineq m)) (ranks : List Nat)
    (hpl : prev.length = ranks.length) (extra : List (GeneralCPStep m))
    {l : CPLineq m} {r : Nat} (h : HasLineAt prev ranks l r) :
    HasLineAt (gcRun prev extra) (gcRanks ranks extra) l r := by
  obtain ⟨idx, hlt, hget, hrk⟩ := h
  have hgen : ∀ (p : List (CPLineq m)) (rk : List Nat) (ss : List (GeneralCPStep m)),
      p.length = rk.length → idx < p.length →
      p.getD idx (.zero m) = l → rk.getD idx 0 ≤ r →
      HasLineAt (gcRun p ss) (gcRanks rk ss) l r := by
    intro p rk ss
    induction ss generalizing p rk with
    | nil => intro _ hi hg hr; exact ⟨idx, hi, hg, hr⟩
    | cons s ss ih =>
        intro hlen hi hg hr
        refine ih (p ++ [s.ineq p]) (rk ++ [s.stepRank rk]) (by simp [hlen])
          (by simp; omega) ?_ ?_
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]
          exact hg
        · have hi' : idx < rk.length := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi', ← List.getD_eq_getElem?_getD]
          exact hr
  exact hgen prev ranks extra hpl hlt hget hrk

/-- Given a list of weighted inequalities all available in `(prev, ranks)` at rank `≤ r`, construct
a concrete index-mapped term list `terms` reproducing `linCombList xs` with all indices `< prev.length`
and all referenced ranks `≤ r`. -/
private theorem exists_terms_for_linComb {m : Nat} (prev : List (CPLineq m)) (ranks : List Nat)
    (xs : List (Nat × CPLineq m)) (r : Nat) (hhas : ∀ t ∈ xs, HasLineAt prev ranks t.2 r) :
    ∃ terms : List (Nat × Nat),
      (∀ u ∈ terms, u.2 < prev.length ∧ ranks.getD u.2 0 ≤ r) ∧
      linCombTerms prev terms = linCombList xs := by
  induction xs with
  | nil => exact ⟨[], (fun _ h => nomatch h), rfl⟩
  | cons p rest ih =>
      rcases p with ⟨w, q⟩
      obtain ⟨idx, hlt, hget, hrk⟩ := hhas (w, q) List.mem_cons_self
      obtain ⟨terms, hterms, heq⟩ := ih fun t ht => hhas t (List.mem_cons_of_mem _ ht)
      refine ⟨(w, idx) :: terms, fun u hu => ?_, ?_⟩
      · rcases List.mem_cons.mp hu with rfl | hm
        · exact ⟨hlt, hrk⟩
        · exact hterms u hm
      · dsimp only [linCombTerms] at heq ⊢
        rw [List.map_cons]
        simp only [linCombList, hget, heq]

/-- Append one `.linComb` step to `(prev, ranks, ws)` deriving `linCombList xs` at rank `≤ r`
and cutwidth `0`. -/
private theorem exists_append_linComb_step {m : Nat} {Axiom : CPLineq m → Prop}
    (prev : List (CPLineq m)) (ranks ws : List Nat) (hpl : prev.length = ranks.length)
    (xs : List (Nat × CPLineq m)) (r : Nat) (hhas : ∀ t ∈ xs, HasLineAt prev ranks t.2 r) :
    ∃ s : GeneralCPStep m,
      s.Valid Axiom prev ∧
      s.ineq prev = linCombList xs ∧
      s.stepRank ranks ≤ r ∧
      s.stepWidth prev = 0 ∧
      HasLineAt (gcRun prev [s]) (gcRanks ranks [s]) (linCombList xs) r ∧
      listMax (gcRanks ranks [s]) ≤ max (listMax ranks) r ∧
      listMax (gcWidths prev ws [s]) = listMax ws := by
  obtain ⟨terms, hterms, heq⟩ := exists_terms_for_linComb prev ranks xs r hhas
  refine ⟨.linComb terms, fun u hu => (hterms u hu).1, heq, ?_, rfl, ?_, ?_, ?_⟩
  · dsimp only [GeneralCPStep.stepRank]
    rw [listMax_le_iff]
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact (hterms u hu).2
  · refine ⟨prev.length, by simp [gcRun], ?_, ?_⟩
    · simp [gcRun, List.getD_eq_getElem?_getD, GeneralCPStep.ineq, heq]
    · simp only [gcRanks, hpl, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.getD_some, GeneralCPStep.stepRank]
      rw [listMax_le_iff]
      intro x hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      exact (hterms u hu).2
  · simp only [gcRanks, listMax_append, listMax]
    have hsr : (@GeneralCPStep.linComb m terms).stepRank ranks ≤ r := by
      dsimp only [GeneralCPStep.stepRank]
      rw [listMax_le_iff]
      intro x hx; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact (hterms u hu).2
    omega
  · simp [gcWidths, GeneralCPStep.stepWidth, listMax_append, listMax]

/-- Append one `.gcCut` step dividing `linCombList xs` by `d > 0`, deriving `(linCombList xs).div d`
at rank `≤ r + 1` and cutwidth `lineqWidth ((linCombList xs).div d)`. -/
private theorem exists_append_gcCut_step {m : Nat} {Axiom : CPLineq m → Prop}
    (prev : List (CPLineq m)) (ranks ws : List Nat) (hpl : prev.length = ranks.length)
    (xs : List (Nat × CPLineq m)) (r d : Nat) (hd : 0 < d)
    (hdvd : ∀ v : Fin m, (d : Int) ∣ (linCombList xs).coeffs v)
    (hhas : ∀ t ∈ xs, HasLineAt prev ranks t.2 r) :
    ∃ s : GeneralCPStep m,
      s.Valid Axiom prev ∧
      s.ineq prev = (linCombList xs).div d ∧
      s.stepRank ranks ≤ r + 1 ∧
      s.stepWidth prev = lineqWidth ((linCombList xs).div d) ∧
      HasLineAt (gcRun prev [s]) (gcRanks ranks [s]) ((linCombList xs).div d) (r + 1) ∧
      listMax (gcRanks ranks [s]) ≤ max (listMax ranks) (r + 1) ∧
      listMax (gcWidths prev ws [s]) = max (listMax ws) (lineqWidth ((linCombList xs).div d)) := by
  obtain ⟨terms, hterms, heq⟩ := exists_terms_for_linComb prev ranks xs r hhas
  have hmax_le : listMax (terms.map fun u => ranks.getD u.2 0) ≤ r := by
    rw [listMax_le_iff]
    intro x hx; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact (hterms u hu).2
  have hsr : (@GeneralCPStep.gcCut m terms d).stepRank ranks ≤ r + 1 := by
    dsimp only [GeneralCPStep.stepRank]; omega
  refine ⟨.gcCut terms d, ⟨fun u hu => (hterms u hu).1, hd, by rw [heq]; exact hdvd⟩,
    by dsimp only [GeneralCPStep.ineq]; rw [heq], hsr,
    by dsimp only [GeneralCPStep.stepWidth]; rw [heq], ?_, ?_, ?_⟩
  · refine ⟨prev.length, by simp [gcRun], ?_, ?_⟩
    · simp [gcRun, List.getD_eq_getElem?_getD, GeneralCPStep.ineq, heq]
    · simp only [gcRanks, hpl, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.getD_some]
      exact hsr
  · simp only [gcRanks, listMax_append, listMax]
    omega
  · simp [gcWidths, GeneralCPStep.stepWidth, heq, listMax_append, listMax]

/-- Coefficient sum helper over a `Nodup` list of vertex pairs with `boxUpper` (`-x_{u,v} ≥ -1`). -/
private theorem sum_boxUpper_pairs_coeffs {n : Nat} (hn : 0 < n)
    (ls : List (Fin n × Fin n)) (hnd : ls.Nodup) (x : Fin (n * n)) :
    (ls.map ((fun t : Nat × CPLineq (n * n) => (t.1 : Int) * t.2.coeffs x) ∘
      fun uv => (1, boxUpper (n * n) (isoVar n uv.1 uv.2)))).sum =
      if (isoBlock n hn x, isoCol n hn x) ∈ ls then -1 else 0 := by
  induction ls with
  | nil => simp
  | cons q qs ih =>
      obtain ⟨hq, hnd'⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, List.sum_cons, ih hnd']
      dsimp only [Function.comp_apply, boxUpper]
      have hiff : x = isoVar n q.1 q.2 ↔ (isoBlock n hn x, isoCol n hn x) = q := by
        constructor
        · intro h; subst h; simp
        · intro h
          have h1 : isoBlock n hn x = q.1 := congrArg Prod.fst h
          have h2 : isoCol n hn x = q.2 := congrArg Prod.snd h
          rw [← isoVar_block_col hn x, h1, h2]
      by_cases hx : (isoBlock n hn x, isoCol n hn x) = q
      · simp [hiff.mpr hx, hq]
      · have hne : x ≠ isoVar n q.1 q.2 := fun h => hx (hiff.mp h)
        simp [hne, hx]

/-- RHS sum helper over a list of vertex pairs with `boxUpper`. -/
private theorem sum_boxUpper_pairs_rhs {n : Nat} (ls : List (Fin n × Fin n)) :
    (ls.map ((fun t : Nat × CPLineq (n * n) => (t.1 : Int) * t.2.rhs) ∘
      fun uv => (1, boxUpper (n * n) (isoVar n uv.1 uv.2)))).sum = -(ls.length : Int) := by
  induction ls with
  | nil => simp
  | cons _ _ ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, ih]
      dsimp only [Function.comp_apply, boxUpper]; omega

/-- Coefficient sum helper over a `Nodup` list of vertex pairs with `boxNonneg` (`+x_{u,v} ≥ 0`). -/
private theorem sum_boxNonneg_pairs_coeffs {n : Nat} (hn : 0 < n)
    (ls : List (Fin n × Fin n)) (hnd : ls.Nodup) (x : Fin (n * n)) :
    (ls.map ((fun t : Nat × CPLineq (n * n) => (t.1 : Int) * t.2.coeffs x) ∘
      fun uv => (1, boxNonneg (n * n) (isoVar n uv.1 uv.2)))).sum =
      if (isoBlock n hn x, isoCol n hn x) ∈ ls then 1 else 0 := by
  induction ls with
  | nil => simp
  | cons q qs ih =>
      obtain ⟨hq, hnd'⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, List.sum_cons, ih hnd']
      dsimp only [Function.comp_apply, boxNonneg]
      have hiff : x = isoVar n q.1 q.2 ↔ (isoBlock n hn x, isoCol n hn x) = q := by
        constructor
        · intro h; subst h; simp
        · intro h
          have h1 : isoBlock n hn x = q.1 := congrArg Prod.fst h
          have h2 : isoCol n hn x = q.2 := congrArg Prod.snd h
          rw [← isoVar_block_col hn x, h1, h2]
      by_cases hx : (isoBlock n hn x, isoCol n hn x) = q
      · simp [hiff.mpr hx, hq]
      · have hne : x ≠ isoVar n q.1 q.2 := fun h => hx (hiff.mp h)
        simp [hne, hx]

/-- RHS sum helper over a list of vertex pairs with `boxNonneg`. -/
private theorem sum_boxNonneg_pairs_rhs {n : Nat} (ls : List (Fin n × Fin n)) :
    (ls.map ((fun t : Nat × CPLineq (n * n) => (t.1 : Int) * t.2.rhs) ∘
      fun uv => (1, boxNonneg (n * n) (isoVar n uv.1 uv.2)))).sum = 0 := by
  induction ls with
  | nil => simp
  | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih]; simp [boxNonneg]

/-- Coefficient sum helper for `S.toList.map fun u => (1, rowSumGe n u)`. -/
private theorem sum_rowSumGe_coeffs {n : Nat} (hn : 0 < n)
    (ls : List (Fin n)) (hnd : ls.Nodup) (x : Fin (n * n)) :
    (ls.map ((fun t : Nat × CPLineq (n * n) => (t.1 : Int) * t.2.coeffs x) ∘
      fun u => (1, rowSumGe n u))).sum =
      if isoBlock n hn x ∈ ls then 1 else 0 := by
  induction ls with
  | nil => simp
  | cons u us ih =>
      obtain ⟨hu, hnd'⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, List.sum_cons, ih hnd']
      dsimp only [Function.comp_apply, rowSumGe]
      simp only [hn, ↓reduceDIte]
      by_cases hx : isoBlock n hn x = u
      · simp [hx, hu]
      · simp [hx]

/-- RHS sum helper for `S.toList.map fun u => (1, rowSumGe n u)`. -/
private theorem sum_rowSumGe_rhs {n : Nat} (ls : List (Fin n)) :
    (ls.map ((fun t : Nat × CPLineq (n * n) => (t.1 : Int) * t.2.rhs) ∘
      fun u => (1, rowSumGe n u))).sum = (ls.length : Int) := by
  induction ls with
  | nil => simp
  | cons _ _ ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, ih]
      dsimp only [Function.comp_apply, rowSumGe]; omega

/-- Coefficient sum helper for `T.toList.map fun v => (1, colSumLe n v)`. -/
private theorem sum_colSumLe_coeffs {n : Nat} (hn : 0 < n)
    (ls : List (Fin n)) (hnd : ls.Nodup) (x : Fin (n * n)) :
    (ls.map ((fun t : Nat × CPLineq (n * n) => (t.1 : Int) * t.2.coeffs x) ∘
      fun v => (1, colSumLe n v))).sum =
      if isoCol n hn x ∈ ls then -1 else 0 := by
  induction ls with
  | nil => simp
  | cons v vs ih =>
      obtain ⟨hv, hnd'⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, List.sum_cons, ih hnd']
      dsimp only [Function.comp_apply, colSumLe]
      simp only [hn, ↓reduceDIte]
      by_cases hx : isoCol n hn x = v
      · simp [hx, hv]
      · simp [hx]

/-- RHS sum helper for `T.toList.map fun v => (1, colSumLe n v)`. -/
private theorem sum_colSumLe_rhs {n : Nat} (ls : List (Fin n)) :
    (ls.map ((fun t : Nat × CPLineq (n * n) => (t.1 : Int) * t.2.rhs) ∘
      fun v => (1, colSumLe n v))).sum = -(ls.length : Int) := by
  induction ls with
  | nil => simp
  | cons _ _ ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, ih]
      dsimp only [Function.comp_apply, colSumLe]; omega

/-- Coefficient sum helper for `ls.map fun uv => (1, posClauseLineq (insert uv p'))` when every
`uv ∈ ls` is disjoint from `p'` and `ls.Nodup`. -/
private theorem sum_posClause_insert_coeffs {n : Nat} (hn : 0 < n)
    (p' : Finset (Fin n × Fin n)) (ls : List (Fin n × Fin n)) (hnd : ls.Nodup)
    (hdisj : ∀ uv ∈ ls, uv ∉ p') (x : Fin (n * n)) :
    (ls.map ((fun t : Nat × CPLineq (n * n) => (t.1 : Int) * t.2.coeffs x) ∘
      fun uv => (1, posClauseLineq (insert uv p')))).sum =
      (if (isoBlock n hn x, isoCol n hn x) ∈ ls then -1 else 0) +
      (if (isoBlock n hn x, isoCol n hn x) ∈ p' then -(ls.length : Int) else 0) := by
  induction ls with
  | nil => simp
  | cons uv rest ih =>
      obtain ⟨huv, hnd'⟩ := List.nodup_cons.mp hnd
      have ih' := ih hnd' (fun q hq => hdisj q (List.mem_cons_of_mem _ hq))
      rw [List.map_cons, List.sum_cons, List.length_cons, ih']
      dsimp only [Function.comp_apply, posClauseLineq]
      simp only [hn, ↓reduceDIte, Finset.mem_insert]
      by_cases h1 : (isoBlock n hn x, isoCol n hn x) = uv
      · simp [h1, hdisj uv List.mem_cons_self, huv]
      · by_cases h2 : (isoBlock n hn x, isoCol n hn x) ∈ p' <;>
        by_cases h3 : (isoBlock n hn x, isoCol n hn x) ∈ rest <;>
        simp [h1, h2, h3]

/-- RHS sum helper for `ls.map fun uv => (1, posClauseLineq (insert uv p'))` when every `uv ∈ ls`
is disjoint from `p'`. -/
private theorem sum_posClause_insert_rhs {n : Nat}
    (p' : Finset (Fin n × Fin n)) (ls : List (Fin n × Fin n))
    (hdisj : ∀ uv ∈ ls, uv ∉ p') :
    (ls.map ((fun t : Nat × CPLineq (n * n) => (t.1 : Int) * t.2.rhs) ∘
      fun uv => (1, posClauseLineq (insert uv p')))).sum =
      -(ls.length : Int) * (p'.card : Int) := by
  induction ls with
  | nil => simp
  | cons uv rest ih =>
      have ih' := ih (fun q hq => hdisj q (List.mem_cons_of_mem _ hq))
      rw [List.map_cons, List.sum_cons, List.length_cons, ih']
      dsimp only [Function.comp_apply, posClauseLineq]
      rw [Finset.card_insert_of_notMem (hdisj uv List.mem_cons_self)]
      push_cast; ring

/-- **Linear-Combination Identity 1 (Base Case `r = 0`):**
If `¬ IsFinsetPartialIso G H p`, then `posClauseLineq p` is a unit-weight non-negative linear
combination of `isoForbidPair` and `boxUpper` axioms from `Iso(G, H)`. -/
theorem base_posClause_linComb {n : Nat} {G H : SimpleGraphSpec n}
    (p : Finset (Fin n × Fin n)) (hnot : ¬ IsFinsetPartialIso G H p) :
    ∃ xs : List (Nat × CPLineq (n * n)),
      (∀ t ∈ xs, IsIsoAxiom G H t.2) ∧ linCombList xs = posClauseLineq p := by
  dsimp only [IsFinsetPartialIso] at hnot
  obtain ⟨q₁, h1⟩ := Classical.not_forall.mp hnot
  obtain ⟨hq₁, h2⟩ := Classical.not_imp.mp h1
  obtain ⟨q₂, h3⟩ := Classical.not_forall.mp h2
  obtain ⟨hq₂, hbad⟩ := Classical.not_imp.mp h3
  have hqne : q₁ ≠ q₂ := by
    intro heq; subst heq
    exact hbad ⟨⟨fun _ => rfl, fun _ => rfl⟩, by rw [G.irrefl, H.irrefl]⟩
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) q₁.1.isLt
  let rem := (p.erase q₁).erase q₂
  let xs : List (Nat × CPLineq (n * n)) :=
    (1, isoForbidPair n q₁.1 q₁.2 q₂.1 q₂.2) ::
    rem.toList.map fun uv => (1, boxUpper (n * n) (isoVar n uv.1 uv.2))
  refine ⟨xs, fun t ht => ?_, ?_⟩
  · rcases List.mem_cons.mp ht with rfl | hmem
    · exact Or.inr (Or.inr (Or.inl ⟨q₁.1, q₁.2, q₂.1, q₂.2, hbad, rfl⟩))
    · obtain ⟨uv, _, rfl⟩ := List.mem_map.mp hmem
      exact Or.inr (Or.inr (Or.inr ⟨isoVar n uv.1 uv.2, Or.inr rfl⟩))
  · refine CPLineq.ext (fun x => ?_) ?_
    · rw [linCombList_coeffs]; dsimp only [xs]
      rw [List.map_cons, List.sum_cons, List.map_map,
        sum_boxUpper_pairs_coeffs hn rem.toList (Finset.nodup_toList rem) x]
      dsimp only [isoForbidPair, posClauseLineq]
      simp only [hn, ↓reduceDIte, Finset.mem_toList, rem, Finset.mem_erase]
      have hx_iff : ∀ q : Fin n × Fin n,
          x = isoVar n q.1 q.2 ↔ (isoBlock n hn x, isoCol n hn x) = q := fun q => by
        constructor
        · intro h; subst h; simp
        · intro h
          have h1 : isoBlock n hn x = q.1 := congrArg Prod.fst h
          have h2 : isoCol n hn x = q.2 := congrArg Prod.snd h
          rw [← isoVar_block_col hn x, h1, h2]
      simp only [hx_iff]
      by_cases h1 : (isoBlock n hn x, isoCol n hn x) = q₁
      · simp [h1, hq₁, hqne]
      · by_cases h2 : (isoBlock n hn x, isoCol n hn x) = q₂
        · simp [h2, hq₂, Ne.symm hqne]
        · by_cases hp : (isoBlock n hn x, isoCol n hn x) ∈ p <;> simp [h1, h2, hp]
    · rw [linCombList_rhs]; dsimp only [xs]
      rw [List.map_cons, List.sum_cons, List.map_map, sum_boxUpper_pairs_rhs, Finset.length_toList]
      have hq2_mem : q₂ ∈ p.erase q₁ := Finset.mem_erase.mpr ⟨Ne.symm hqne, hq₂⟩
      have hcard1 : (p.erase q₁).card = p.card - 1 := Finset.card_erase_of_mem hq₁
      have hcard2 : rem.card = (p.erase q₁).card - 1 := Finset.card_erase_of_mem hq2_mem
      have hp_ge2 : 2 ≤ p.card := by
        have hsub : ({q₁, q₂} : Finset (Fin n × Fin n)) ⊆ p := by
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact hq₁
          · exact Finset.mem_singleton.mp hq' ▸ hq₂
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_pair hqne] at hc
      dsimp only [isoForbidPair, posClauseLineq]
      omega

/-- **Linear-Combination Identity 2 (Monotone Weakening `p' ⊆ p`):**
Adding `boxUpper` for each pair in `p \ p'` derives `posClauseLineq p` from `posClauseLineq p'`
in a single `.linComb` step (rank increase `0`, cutwidth `0`). -/
theorem weaken_posClause_linComb {n : Nat} {p' p : Finset (Fin n × Fin n)} (hsub : p' ⊆ p) :
    linCombList ((1, posClauseLineq p') ::
      (p \ p').toList.map fun uv => (1, boxUpper (n * n) (isoVar n uv.1 uv.2))) =
      posClauseLineq p := by
  refine CPLineq.ext (fun x => ?_) ?_
  · have hn : 0 < n := Nat.pos_of_ne_zero fun hz => by subst hz; exact Fin.elim0 x
    rw [linCombList_coeffs, List.map_cons, List.sum_cons, List.map_map,
      sum_boxUpper_pairs_coeffs hn (p \ p').toList (Finset.nodup_toList _) x]
    dsimp only [posClauseLineq]
    simp only [hn, ↓reduceDIte, Finset.mem_toList, Finset.mem_sdiff]
    by_cases h1 : (isoBlock n hn x, isoCol n hn x) ∈ p'
    · simp [h1, hsub h1]
    · by_cases h2 : (isoBlock n hn x, isoCol n hn x) ∈ p <;> simp [h1, h2]
  · rw [linCombList_rhs, List.map_cons, List.sum_cons, List.map_map,
      sum_boxUpper_pairs_rhs, Finset.length_toList, Finset.card_sdiff_of_subset hsub]
    have hle : p'.card ≤ p.card := Finset.card_le_card hsub
    dsimp only [posClauseLineq]; omega

/-- **Linear-Combination Identity 3 (Single-Cut Inductive Step of TW '23 Theorem 23):**
Given `p'`, deficient sets `S, T : Finset (Fin n)` with `T.card < S.card`, and disjointness
`∀ u ∈ S, ∀ v ∉ T, (u, v) ∉ p'`, summing `posClauseLineq (insert (u, v) p')` over `S × Tᶜ`,
`rowSumGe u` over `S`, `colSumLe v` over `T`, and `boxNonneg (u, v)` over `Sᶜ × T` yields an
inequality whose coefficients are all multiples of `γ := |S| · |Tᶜ| > 0` and whose Chvátal cut by
`γ` is identically `posClauseLineq p'`. -/
theorem hall_cut_posClause_div {n : Nat} (p' : Finset (Fin n × Fin n))
    (S T : Finset (Fin n)) (hcard : T.card < S.card)
    (hdisj : ∀ u ∈ S, ∀ v ∉ T, (u, v) ∉ p') :
    let Tc := Finset.univ \ T
    let Sc := Finset.univ \ S
    let D := S ×ˢ Tc
    let E := Sc ×ˢ T
    let xs : List (Nat × CPLineq (n * n)) :=
      (D.toList.map fun uv => (1, posClauseLineq (insert uv p'))) ++
      (S.toList.map fun u => (1, rowSumGe n u)) ++
      (T.toList.map fun v => (1, colSumLe n v)) ++
      (E.toList.map fun uv => (1, boxNonneg (n * n) (isoVar n uv.1 uv.2)))
    0 < D.card ∧
    (∀ x : Fin (n * n), (D.card : Int) ∣ (linCombList xs).coeffs x) ∧
    (linCombList xs).div D.card = posClauseLineq p' := by
  intro Tc Sc D E xs
  have hSn : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hTn : T.card ≤ n := by simpa using Finset.card_le_univ T
  have hn : 0 < n := by omega
  have hTc_card : Tc.card = n - T.card := by
    dsimp only [Tc]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ T)]; simp
  have hD_card : D.card = S.card * (n - T.card) := by
    dsimp only [D]; rw [Finset.card_product, hTc_card]
  have hD_pos : 0 < D.card := by
    rw [hD_card]; exact Nat.mul_pos (by omega) (by omega)
  have hD_disj : ∀ uv ∈ D.toList, uv ∉ p' := by
    intro uv huv
    have hm := Finset.mem_product.mp (Finset.mem_toList.mp huv)
    exact hdisj uv.1 hm.1 uv.2 (Finset.mem_sdiff.mp hm.2).2
  have hcoeff : ∀ x : Fin (n * n),
      (linCombList xs).coeffs x = (D.card : Int) * (posClauseLineq p').coeffs x := by
    intro x
    rw [linCombList_coeffs]; dsimp only [xs]
    simp only [List.map_append, List.sum_append, List.map_map]
    rw [sum_posClause_insert_coeffs hn p' D.toList (Finset.nodup_toList D) hD_disj x,
      sum_rowSumGe_coeffs hn S.toList (Finset.nodup_toList S) x,
      sum_colSumLe_coeffs hn T.toList (Finset.nodup_toList T) x,
      sum_boxNonneg_pairs_coeffs hn E.toList (Finset.nodup_toList E) x,
      Finset.length_toList]
    simp only [Finset.mem_toList, D, E, Tc, Sc, Finset.mem_product, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    dsimp only [posClauseLineq]; simp only [hn, ↓reduceDIte]
    by_cases hu : isoBlock n hn x ∈ S <;> by_cases hv : isoCol n hn x ∈ T <;>
    by_cases hp : (isoBlock n hn x, isoCol n hn x) ∈ p' <;>
    simp [hu, hv, hp]
  have hrhs : (linCombList xs).rhs =
      ((S.card : Int) - (T.card : Int)) - (D.card : Int) * (p'.card : Int) := by
    rw [linCombList_rhs]; dsimp only [xs]
    simp only [List.map_append, List.sum_append, List.map_map]
    rw [sum_posClause_insert_rhs p' D.toList hD_disj,
      sum_rowSumGe_rhs S.toList, sum_colSumLe_rhs T.toList, sum_boxNonneg_pairs_rhs E.toList,
      Finset.length_toList, Finset.length_toList, Finset.length_toList]
    ring
  have hdiff_le : S.card - T.card ≤ D.card := by
    rw [hD_card]
    have h1 : 1 ≤ n - T.card := by omega
    have h2 : S.card * 1 ≤ S.card * (n - T.card) := Nat.mul_le_mul_left S.card h1
    omega
  refine ⟨hD_pos, fun x => ⟨(posClauseLineq p').coeffs x, hcoeff x⟩,
    CPLineq.ext (fun x => ?_) ?_⟩
  · dsimp only [CPLineq.div]
    rw [hcoeff x, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hD_pos))]
  · dsimp only [CPLineq.div, posClauseLineq]
    rw [hrhs]
    refine ((eq_ceilDiv_iff (b := ((S.card : Int) - (T.card : Int)) -
        (D.card : Int) * (p'.card : Int)) (k := 1 - (p'.card : Int)) hD_pos).mpr ⟨?_, ?_⟩).symm
    · have h1 : (D.card : Int) * (1 - (p'.card : Int) - 1) = -((D.card : Int) * (p'.card : Int)) := by
        ring
      rw [h1]; omega
    · have h2 : (D.card : Int) * (1 - (p'.card : Int)) =
          (D.card : Int) - (D.card : Int) * (p'.card : Int) := by ring
      rw [h2]; omega

/-- Process a list of positions at round `0` (`¬ IsFinsetPartialIso`), emitting `1` `.linComb` step
per position (rank `0`, cutwidth `0`). -/
private theorem process_layer_zero {n : Nat} {G H : SimpleGraphSpec n}
    (prev : List (CPLineq (n * n))) (ranks ws : List Nat) (hpl : prev.length = ranks.length)
    (hax_has : ∀ l, IsIsoAxiom G H l → HasLineAt prev ranks l 0)
    (ps : List (Finset (Fin n × Fin n)))
    (hfail : ∀ p ∈ ps, ¬ IsFinsetPartialIso G H p) :
    ∃ extra : List (GeneralCPStep (n * n)),
      gcStepsValid (IsIsoAxiom G H) prev extra ∧
      extra.length = ps.length ∧
      listMax (gcRanks ranks extra) ≤ listMax ranks ∧
      listMax (gcWidths prev ws extra) = listMax ws ∧
      (∀ p ∈ ps, HasLineAt (gcRun prev extra) (gcRanks ranks extra) (posClauseLineq p) 0) := by
  induction ps generalizing prev ranks ws with
  | nil => exact ⟨[], trivial, rfl, Nat.le_refl _, rfl, fun _ h => by cases h⟩
  | cons p rest ih =>
      obtain ⟨xs, hxs_ax, hxs_eq⟩ := base_posClause_linComb p (hfail p List.mem_cons_self)
      obtain ⟨s, hsv, hsineq, _, _, hshas, hsrk, hswd⟩ :=
        exists_append_linComb_step (Axiom := IsIsoAxiom G H) prev ranks ws hpl xs 0
          (fun t ht => hax_has t.2 (hxs_ax t ht))
      rw [hxs_eq] at hsineq hshas
      have hpl1 : (gcRun prev [s]).length = (gcRanks ranks [s]).length := by
        simp [gcRun, gcRanks, hpl]
      have hax1 : ∀ l, IsIsoAxiom G H l → HasLineAt (gcRun prev [s]) (gcRanks ranks [s]) l 0 :=
        fun l hl => (hax_has l hl).preserved_append prev ranks hpl [s]
      obtain ⟨extra', hv', hlen', hrk', hwd', hhas'⟩ :=
        ih (gcRun prev [s]) (gcRanks ranks [s]) (gcWidths prev ws [s]) hpl1 hax1
          (fun q hq => hfail q (List.mem_cons_of_mem _ hq))
      refine ⟨s :: extra', ⟨hsv, hv'⟩, by simp [hlen'], ?_, ?_, fun q hq => ?_⟩
      · have hrk0 : listMax (gcRanks ranks [s]) ≤ listMax ranks := by
          simpa using hsrk
        exact Nat.le_trans hrk' hrk0
      · change listMax (gcWidths (gcRun prev [s]) (gcWidths prev ws [s]) extra') = listMax ws
        rw [hwd', hswd]
      · rcases List.mem_cons.mp hq with rfl | hm
        · exact hshas.preserved_append _ _ hpl1 extra'
        · exact hhas' q hm

/-- Process a single position `p` in `layer (t + 1)` (`|p| ≤ k`, `IsFinsetPartialIso G H p`,
`¬ DuplicatorWinsPos G H k (t + 1) p`), emitting at most `2` steps (`≤ 1` `.gcCut` + `≤ 1`
`.linComb`) with rank `≤ t + 1` and cutwidth `≤ k`. -/
private theorem process_one_succ {n k t : Nat} {G H : SimpleGraphSpec n}
    (prev : List (CPLineq (n * n))) (ranks ws : List Nat) (hpl : prev.length = ranks.length)
    (hax_has : ∀ l, IsIsoAxiom G H l → HasLineAt prev ranks l 0)
    (hprev_t : ∀ q : Finset (Fin n × Fin n), q.card ≤ k → ¬ DuplicatorWinsPos G H k t q →
      HasLineAt prev ranks (posClauseLineq q) t)
    (p : Finset (Fin n × Fin n)) (hp : p.card ≤ k) (hiso : IsFinsetPartialIso G H p)
    (hfail : ¬ DuplicatorWinsPos G H k (t + 1) p) :
    ∃ extra : List (GeneralCPStep (n * n)),
      gcStepsValid (IsIsoAxiom G H) prev extra ∧
      extra.length ≤ 2 ∧
      listMax (gcRanks ranks extra) ≤ max (listMax ranks) (t + 1) ∧
      listMax (gcWidths prev ws extra) ≤ max (listMax ws) k ∧
      HasLineAt (gcRun prev extra) (gcRanks ranks extra) (posClauseLineq p) (t + 1) := by
  obtain ⟨p', hp'_sub, hp'_lt, S, T, hST, hbad⟩ := tw23_lemma22_pos_form hp hiso hfail
  by_cases hex : ∃ u ∈ S, ∃ v ∉ T, (u, v) ∈ p'
  · obtain ⟨u, hu, v, hv, hmem⟩ := hex
    have hnwin' : ¬ DuplicatorWinsPos G H k t p' := by
      have hbad_uv := hbad u v ⟨fun _ => hv, fun _ => hu⟩
      rwa [Finset.insert_eq_of_mem hmem] at hbad_uv
    have hhas' := hprev_t p' (Nat.le_of_lt hp'_lt) hnwin'
    let xs : List (Nat × CPLineq (n * n)) :=
      (1, posClauseLineq p') ::
      (p \ p').toList.map fun uv => (1, boxUpper (n * n) (isoVar n uv.1 uv.2))
    have hxs_has : ∀ z ∈ xs, HasLineAt prev ranks z.2 t := fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hm
      · exact hhas'
      · obtain ⟨uv, _, rfl⟩ := List.mem_map.mp hm
        exact (hax_has _ (Or.inr (Or.inr (Or.inr ⟨isoVar n uv.1 uv.2, Or.inr rfl⟩)))).mono_rank
          (Nat.zero_le t)
    obtain ⟨s, hsv, hsineq, _, _, hshas, hsrk, hswd⟩ :=
      exists_append_linComb_step (Axiom := IsIsoAxiom G H) prev ranks ws hpl xs t hxs_has
    rw [weaken_posClause_linComb hp'_sub] at hsineq hshas
    refine ⟨[s], ⟨hsv, trivial⟩, by simp, ?_, ?_, hshas.mono_rank (Nat.le_succ t)⟩
    · omega
    · rw [hswd]; exact Nat.le_max_left _ _
  · push Not at hex
    let Tc := Finset.univ \ T
    let Sc := Finset.univ \ S
    let D := S ×ˢ Tc
    let E := Sc ×ˢ T
    let xs : List (Nat × CPLineq (n * n)) :=
      (D.toList.map fun uv => (1, posClauseLineq (insert uv p'))) ++
      (S.toList.map fun u => (1, rowSumGe n u)) ++
      (T.toList.map fun v => (1, colSumLe n v)) ++
      (E.toList.map fun uv => (1, boxNonneg (n * n) (isoVar n uv.1 uv.2)))
    have hcut := hall_cut_posClause_div p' S T hST hex
    have hxs_has : ∀ z ∈ xs, HasLineAt prev ranks z.2 t := fun z hz => by
      simp only [xs, List.mem_append, List.mem_map] at hz
      rcases hz with (((⟨uv, huv, rfl⟩ | ⟨u, _, rfl⟩) | ⟨v, _, rfl⟩) | ⟨uv, _, rfl⟩)
      · have hm := Finset.mem_product.mp (Finset.mem_toList.mp huv)
        have hv : uv.2 ∉ T := (Finset.mem_sdiff.mp hm.2).2
        have hbad_uv := hbad uv.1 uv.2 ⟨fun _ => hv, fun _ => hm.1⟩
        have hcard_ins : (insert uv p').card ≤ k :=
          Nat.le_trans (Finset.card_insert_le _ _) hp'_lt
        exact hprev_t (insert uv p') hcard_ins hbad_uv
      · exact (hax_has _ (Or.inl ⟨u, Or.inl rfl⟩)).mono_rank (Nat.zero_le t)
      · exact (hax_has _ (Or.inr (Or.inl ⟨v, Or.inr rfl⟩))).mono_rank (Nat.zero_le t)
      · exact (hax_has _ (Or.inr (Or.inr (Or.inr ⟨isoVar n uv.1 uv.2, Or.inl rfl⟩)))).mono_rank
          (Nat.zero_le t)
    obtain ⟨s₁, hs₁v, _, _, _, hs₁has, hs₁rk, hs₁wd⟩ :=
      exists_append_gcCut_step (Axiom := IsIsoAxiom G H) prev ranks ws hpl xs t D.card
        hcut.1 hcut.2.1 hxs_has
    rw [hcut.2.2] at hs₁has hs₁wd
    have hpl1 : (gcRun prev [s₁]).length = (gcRanks ranks [s₁]).length := by
      simp [gcRun, gcRanks, hpl]
    let ys : List (Nat × CPLineq (n * n)) :=
      (1, posClauseLineq p') ::
      (p \ p').toList.map fun uv => (1, boxUpper (n * n) (isoVar n uv.1 uv.2))
    have hys_has : ∀ z ∈ ys, HasLineAt (gcRun prev [s₁]) (gcRanks ranks [s₁]) z.2 (t + 1) := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hm
      · exact hs₁has
      · obtain ⟨uv, _, rfl⟩ := List.mem_map.mp hm
        exact ((hax_has _ (Or.inr (Or.inr (Or.inr ⟨isoVar n uv.1 uv.2, Or.inr rfl⟩)))).preserved_append
          prev ranks hpl [s₁]).mono_rank (Nat.zero_le (t + 1))
    obtain ⟨s₂, hs₂v, _, _, _, hs₂has, hs₂rk, hs₂wd⟩ :=
      exists_append_linComb_step (Axiom := IsIsoAxiom G H)
        (gcRun prev [s₁]) (gcRanks ranks [s₁]) (gcWidths prev ws [s₁]) hpl1 ys (t + 1) hys_has
    rw [weaken_posClause_linComb hp'_sub] at hs₂has
    have hw_p' : lineqWidth (posClauseLineq p') ≤ k :=
      Nat.le_trans (lineqWidth_posClauseLineq_le p') (Nat.le_of_lt hp'_lt)
    refine ⟨[s₁, s₂], ⟨hs₁v, hs₂v, trivial⟩, by simp, ?_, ?_, hs₂has⟩
    · change listMax (gcRanks (gcRanks ranks [s₁]) [s₂]) ≤ max (listMax ranks) (t + 1)
      exact Nat.le_trans hs₂rk (Nat.max_le.mpr ⟨hs₁rk, Nat.le_max_right _ _⟩)
    · change listMax (gcWidths (gcRun prev [s₁]) (gcWidths prev ws [s₁]) [s₂]) ≤ max (listMax ws) k
      rw [hs₂wd, hs₁wd]; omega

/-- Process a list of positions in `layer (t + 1)`, emitting at most `2 * ps.length` steps,
maintaining `rank ≤ max (listMax ranks) (t + 1)` and `cutwidth ≤ max (listMax ws) k`. -/
private theorem process_layer_succ {n k t : Nat} {G H : SimpleGraphSpec n}
    (prev : List (CPLineq (n * n))) (ranks ws : List Nat) (hpl : prev.length = ranks.length)
    (hax_has : ∀ l, IsIsoAxiom G H l → HasLineAt prev ranks l 0)
    (hprev_t : ∀ q : Finset (Fin n × Fin n), q.card ≤ k → ¬ DuplicatorWinsPos G H k t q →
      HasLineAt prev ranks (posClauseLineq q) t)
    (ps : List (Finset (Fin n × Fin n)))
    (hmem : ∀ p ∈ ps, p.card ≤ k ∧ IsFinsetPartialIso G H p ∧ ¬ DuplicatorWinsPos G H k (t + 1) p) :
    ∃ extra : List (GeneralCPStep (n * n)),
      gcStepsValid (IsIsoAxiom G H) prev extra ∧
      extra.length ≤ 2 * ps.length ∧
      listMax (gcRanks ranks extra) ≤ max (listMax ranks) (t + 1) ∧
      listMax (gcWidths prev ws extra) ≤ max (listMax ws) k ∧
      (∀ p ∈ ps, HasLineAt (gcRun prev extra) (gcRanks ranks extra) (posClauseLineq p) (t + 1)) := by
  induction ps generalizing prev ranks ws with
  | nil =>
      exact ⟨[], trivial, by simp, Nat.le_max_left _ _, Nat.le_max_left _ _, fun _ h => by cases h⟩
  | cons p rest ih =>
      obtain ⟨hp_card, hp_iso, hp_fail⟩ := hmem p List.mem_cons_self
      obtain ⟨e₁, hv₁, hl₁, hrk₁, hwd₁, hhas₁⟩ :=
        process_one_succ prev ranks ws hpl hax_has hprev_t p hp_card hp_iso hp_fail
      have hpl1 : (gcRun prev e₁).length = (gcRanks ranks e₁).length := by
        rw [gcRun_length, gcRanks_length, hpl]
      have hax1 : ∀ l, IsIsoAxiom G H l → HasLineAt (gcRun prev e₁) (gcRanks ranks e₁) l 0 :=
        fun l hl => (hax_has l hl).preserved_append prev ranks hpl e₁
      have hprev1 : ∀ q : Finset (Fin n × Fin n), q.card ≤ k → ¬ DuplicatorWinsPos G H k t q →
          HasLineAt (gcRun prev e₁) (gcRanks ranks e₁) (posClauseLineq q) t :=
        fun q hq hnw => (hprev_t q hq hnw).preserved_append prev ranks hpl e₁
      obtain ⟨e₂, hv₂, hl₂, hrk₂, hwd₂, hhas₂⟩ :=
        ih (gcRun prev e₁) (gcRanks ranks e₁) (gcWidths prev ws e₁) hpl1 hax1 hprev1
          (fun q hq => hmem q (List.mem_cons_of_mem _ hq))
      refine ⟨e₁ ++ e₂, by rw [gcStepsValid_append]; exact ⟨hv₁, hv₂⟩, ?_, ?_, ?_, fun q hq => ?_⟩
      · rw [List.length_append, List.length_cons]; omega
      · rw [gcRanks_append]
        exact Nat.le_trans hrk₂ (Nat.max_le.mpr ⟨hrk₁, Nat.le_max_right _ _⟩)
      · rw [gcWidths_append]
        exact Nat.le_trans hwd₂ (Nat.max_le.mpr ⟨hwd₁, Nat.le_max_right _ _⟩)
      · rw [gcRun_append, gcRanks_append]
        rcases List.mem_cons.mp hq with rfl | hm
        · exact hhas₁.preserved_append _ _ hpl1 e₂
        · exact hhas₂ q hm

/-- Helper: counting elements of a `Nodup` list `allPos` that satisfy one of disjoint predicates
`P 0, ..., P r` sums to at most `allPos.length`. -/
private theorem sum_disjoint_filter_length_le {α : Type*} (allPos : List α) (r : Nat)
    (P : Nat → α → Bool)
    (hdisj : ∀ t₁ t₂ x, t₁ ≠ t₂ → P t₁ x = true → P t₂ x = false) :
    (∑ t ∈ Finset.range (r + 1), (allPos.filter (P t)).length) ≤ allPos.length := by
  induction allPos with
  | nil => simp
  | cons a xs ih =>
      have hstep : (∑ t ∈ Finset.range (r + 1), ((a :: xs).filter (P t)).length) =
          (∑ t ∈ Finset.range (r + 1), (if P t a = true then 1 else 0)) +
          (∑ t ∈ Finset.range (r + 1), (xs.filter (P t)).length) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp only [List.filter]
        cases h : P t a <;> simp [List.length_cons, Nat.add_comm]
      rw [hstep, List.length_cons]
      have h1 : (∑ t ∈ Finset.range (r + 1), if P t a = true then 1 else 0) ≤ 1 := by
        by_cases hex : ∃ t ∈ Finset.range (r + 1), P t a = true
        · obtain ⟨t₀, ht₀, hpt₀⟩ := hex
          rw [Finset.sum_eq_single t₀]
          · simp [hpt₀]
          · intro t _ hne
            simp [hdisj t₀ t a (Ne.symm hne) hpt₀]
          · intro h; exact False.elim (h ht₀)
        · push Not at hex
          have h0 : (∑ t ∈ Finset.range (r + 1), if P t a = true then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun t ht => by simp [hex t ht]
          omega
      omega

/-- **TW '23 Theorem 23 — Bottom-Up DAG Cutting Planes Derivation (`tw23_theorem23_pebble_to_cp_deriv`):**
If Spoiler wins Hella's bijective `k`-pebble game from configuration `cfg` in `r` rounds
(`¬ DuplicatorWinsRounds G H k r cfg`), then `posClauseLineq (setOfCfg cfg)` admits a Cutting
Planes derivation from `Iso(G, H)` with **simultaneous**:
- `rank ≤ r`,
- `cutwidth ≤ k`, and
- `size ≤ (isoAxiomList G H).length + 2 * (n * n + 1) ^ k + 1`
  (`≤ 4 * n + 2 * n^2 + n^4 + 2 * (n^2 + 1)^k + 1`, i.e., `n^{O(k)}`). -/
theorem tw23_theorem23_pebble_to_cp_deriv {n k r : Nat} {G H : SimpleGraphSpec n}
    (cfg : PebbleConfig n k) (hfail : ¬ DuplicatorWinsRounds G H k r cfg) :
    ∃ deriv : GeneralCPDeriv (IsIsoAxiom G H) (posClauseLineq (setOfCfg cfg)),
      deriv.rank ≤ r ∧
      deriv.cutwidth ≤ k ∧
      deriv.size ≤ (isoAxiomList G H).length + 2 * (n * n + 1) ^ k + 1 := by
  let axSteps : List (GeneralCPStep (n * n)) := (isoAxiomList G H).map GeneralCPStep.ax
  let p0 := gcRun [] axSteps
  let rk0 := gcRanks [] axSteps
  let w0 := gcWidths [] [] axSteps
  have hax_props : ∀ (xs : List (CPLineq (n * n))), (∀ l ∈ xs, IsIsoAxiom G H l) →
      (∀ prev, gcStepsValid (IsIsoAxiom G H) prev (xs.map GeneralCPStep.ax) ∧
        gcRun prev (xs.map GeneralCPStep.ax) = prev ++ xs) ∧
      (∀ rk, (∀ x ∈ rk, x = 0) → ∀ x ∈ gcRanks rk (xs.map GeneralCPStep.ax), x = 0) ∧
      (∀ prev ws, (∀ x ∈ ws, x = 0) →
        ∀ x ∈ gcWidths prev ws (xs.map GeneralCPStep.ax), x = 0) := by
    intro xs hxs
    induction xs with
    | nil => exact ⟨fun _ => ⟨trivial, by simp [gcRun]⟩, fun _ h => h, fun _ _ h => h⟩
    | cons a rest ih =>
        obtain ⟨hrun, hrk, hwd⟩ := ih fun l hl => hxs l (List.mem_cons_of_mem _ hl)
        refine ⟨fun prev => ?_, fun rk h => ?_, fun prev ws h => ?_⟩
        · obtain ⟨hv, hr⟩ := hrun (prev ++ [a])
          exact ⟨⟨hxs a List.mem_cons_self, hv⟩, by
            simp only [List.map_cons, gcRun, GeneralCPStep.ineq, hr, List.append_assoc,
              List.singleton_append]⟩
        · simp only [List.map_cons, gcRanks, GeneralCPStep.stepRank]
          exact hrk (rk ++ [0]) fun x hx =>
            (List.mem_append.mp hx).elim (h x) (fun hm => List.mem_singleton.mp hm)
        · simp only [List.map_cons, gcWidths, GeneralCPStep.stepWidth]
          exact hwd _ (ws ++ [0]) fun x hx =>
            (List.mem_append.mp hx).elim (h x) (fun hm => List.mem_singleton.mp hm)
  have hax_all := hax_props (isoAxiomList G H) (fun l hl => (mem_isoAxiomList_iff G H l).mp hl)
  have hv0 : gcStepsValid (IsIsoAxiom G H) [] axSteps := (hax_all.1 []).1
  have hp0 : p0 = isoAxiomList G H := by
    dsimp only [p0, axSteps]; rw [(hax_all.1 []).2, List.nil_append]
  have hrk0_zero : ∀ x ∈ rk0, x = 0 := hax_all.2.1 [] (fun _ h => by cases h)
  have hw0_zero : ∀ x ∈ w0, x = 0 := hax_all.2.2 [] [] (fun _ h => by cases h)
  have hrk0_max : listMax rk0 = 0 :=
    Nat.eq_zero_of_le_zero (listMax_le_iff.mpr fun x hx => by rw [hrk0_zero x hx])
  have hw0_max : listMax w0 = 0 :=
    Nat.eq_zero_of_le_zero (listMax_le_iff.mpr fun x hx => by rw [hw0_zero x hx])
  have hpl0 : p0.length = rk0.length := by rw [gcRun_length, gcRanks_length]; rfl
  have hax_has0 : ∀ l, IsIsoAxiom G H l → HasLineAt p0 rk0 l 0 := by
    intro l hl
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ((mem_isoAxiomList_iff G H l).mpr hl)
    have hlt : idx < p0.length := by rw [hp0]; exact hidx
    refine ⟨idx, hlt, ?_, ?_⟩
    · rw [hp0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some, hget]
    · have hlt' : idx < rk0.length := by rw [← hpl0]; exact hlt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some,
        hrk0_zero _ (List.getElem_mem hlt')]
  let allPos : List (Finset (Fin n × Fin n)) := ((allPairConfigs n k).map setOfCfg).toFinset.toList
  have hallPos_len : allPos.length ≤ (n * n + 1) ^ k := by
    dsimp only [allPos]
    rw [Finset.length_toList]
    exact Nat.le_trans (List.toFinset_card_le _)
      (by rw [List.length_map, allPairConfigs_length])
  have hallPos_mem : ∀ p : Finset (Fin n × Fin n), p.card ≤ k → p ∈ allPos := by
    intro p hp
    obtain ⟨c, rfl⟩ := exists_cfg_of_card_le p hp
    dsimp only [allPos]
    rw [Finset.mem_toList, List.mem_toFinset]
    exact List.mem_map.mpr ⟨c, mem_allPairConfigs c, rfl⟩
  let P : Nat → Finset (Fin n × Fin n) → Bool := fun t p =>
    match t with
    | 0 => decide (¬ DuplicatorWinsPos G H k 0 p)
    | t' + 1 => decide (DuplicatorWinsPos G H k t' p ∧ ¬ DuplicatorWinsPos G H k (t' + 1) p)
  have hP_disj : ∀ t₁ t₂ p, t₁ ≠ t₂ → P t₁ p = true → P t₂ p = false := by
    intro t₁ t₂ p hne h1
    cases t₁ with
    | zero =>
        cases t₂ with
        | zero => exact False.elim (hne rfl)
        | succ t₂' =>
            dsimp only [P] at h1 ⊢
            rw [decide_eq_true_eq] at h1
            rw [decide_eq_false_iff_not]
            rintro ⟨hw, _⟩
            exact h1 (duplicatorWinsPos_of_le (Nat.zero_le t₂') hw)
    | succ t₁' =>
        cases t₂ with
        | zero =>
            dsimp only [P] at h1 ⊢
            rw [decide_eq_true_eq] at h1
            rw [decide_eq_false_iff_not]
            exact fun hn0 => hn0 (duplicatorWinsPos_of_le (Nat.zero_le t₁') h1.1)
        | succ t₂' =>
            dsimp only [P] at h1 ⊢
            rw [decide_eq_true_eq] at h1
            rw [decide_eq_false_iff_not]
            rintro ⟨hw2, hnw2⟩
            have hlt_or : t₁' + 1 ≤ t₂' ∨ t₂' + 1 ≤ t₁' := by omega
            rcases hlt_or with hle | hle
            · exact h1.2 (duplicatorWinsPos_of_le hle hw2)
            · exact hnw2 (duplicatorWinsPos_of_le hle h1.1)
  have hlayers : ∀ t : Nat,
      ∃ extra : List (GeneralCPStep (n * n)),
        gcStepsValid (IsIsoAxiom G H) p0 extra ∧
        extra.length ≤ 2 * (∑ j ∈ Finset.range (t + 1), (allPos.filter (P j)).length) ∧
        listMax (gcRanks rk0 extra) ≤ t ∧
        listMax (gcWidths p0 w0 extra) ≤ k ∧
        (∀ p : Finset (Fin n × Fin n), p.card ≤ k → ¬ DuplicatorWinsPos G H k t p →
          HasLineAt (gcRun p0 extra) (gcRanks rk0 extra) (posClauseLineq p) t) := by
    intro t
    induction t with
    | zero =>
        let layer0 := allPos.filter (P 0)
        have hfail0 : ∀ p ∈ layer0, ¬ IsFinsetPartialIso G H p := by
          intro p hp
          obtain ⟨hm, hP0⟩ := List.mem_filter.mp hp
          have hp_card : p.card ≤ k := by
            dsimp only [allPos] at hm
            rw [Finset.mem_toList, List.mem_toFinset] at hm
            obtain ⟨c, _, rfl⟩ := List.mem_map.mp hm
            exact setOfCfg_card_le c
          have hnw : ¬ DuplicatorWinsPos G H k 0 p := by simpa [P] using hP0
          rwa [← duplicatorWinsPos_zero_iff hp_card]
        obtain ⟨extra, hv, hlen, hrk, hwd, hhas⟩ :=
          process_layer_zero p0 rk0 w0 hpl0 hax_has0 layer0 hfail0
        refine ⟨extra, hv, ?_, ?_, ?_, fun p hp_card hnw => ?_⟩
        · simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
          dsimp only [layer0] at hlen; omega
        · rw [hrk0_max] at hrk; exact hrk
        · rw [hw0_max] at hwd; omega
        · exact hhas p (List.mem_filter.mpr ⟨hallPos_mem p hp_card, by simpa [P] using hnw⟩)
    | succ t ih =>
        obtain ⟨e₁, hv₁, hl₁, hrk₁, hwd₁, hhas₁⟩ := ih
        have hpl1 : (gcRun p0 e₁).length = (gcRanks rk0 e₁).length := by
          rw [gcRun_length, gcRanks_length, hpl0]
        have hax1 : ∀ l, IsIsoAxiom G H l → HasLineAt (gcRun p0 e₁) (gcRanks rk0 e₁) l 0 :=
          fun l hl => (hax_has0 l hl).preserved_append p0 rk0 hpl0 e₁
        let layerS := allPos.filter (P (t + 1))
        have hmemS : ∀ p ∈ layerS, p.card ≤ k ∧ IsFinsetPartialIso G H p ∧
            ¬ DuplicatorWinsPos G H k (t + 1) p := by
          intro p hp
          obtain ⟨hm, hPS⟩ := List.mem_filter.mp hp
          have hp_card : p.card ≤ k := by
            dsimp only [allPos] at hm
            rw [Finset.mem_toList, List.mem_toFinset] at hm
            obtain ⟨c, _, rfl⟩ := List.mem_map.mp hm
            exact setOfCfg_card_le c
          have ⟨hwt, hnwt1⟩ : DuplicatorWinsPos G H k t p ∧ ¬ DuplicatorWinsPos G H k (t + 1) p := by
            simpa [P] using hPS
          exact ⟨hp_card, (duplicatorWinsPos_zero_iff hp_card).mp
            (duplicatorWinsPos_of_le (Nat.zero_le t) hwt), hnwt1⟩
        obtain ⟨e₂, hv₂, hl₂, hrk₂, hwd₂, hhas₂⟩ :=
          process_layer_succ (gcRun p0 e₁) (gcRanks rk0 e₁) (gcWidths p0 w0 e₁)
            hpl1 hax1 hhas₁ layerS hmemS
        refine ⟨e₁ ++ e₂, by rw [gcStepsValid_append]; exact ⟨hv₁, hv₂⟩, ?_, ?_, ?_,
          fun p hp_card hnw => ?_⟩
        · rw [List.length_append, Finset.sum_range_succ]; dsimp only [layerS] at hl₂; omega
        · rw [gcRanks_append]
          exact Nat.le_trans hrk₂ (Nat.max_le.mpr ⟨Nat.le_trans hrk₁ (Nat.le_succ t), Nat.le_refl _⟩)
        · rw [gcWidths_append]
          exact Nat.le_trans hwd₂ (Nat.max_le.mpr ⟨hwd₁, Nat.le_refl _⟩)
        · rw [gcRun_append, gcRanks_append]
          by_cases hwt : DuplicatorWinsPos G H k t p
          · exact hhas₂ p (List.mem_filter.mpr
              ⟨hallPos_mem p hp_card, by simpa [P] using And.intro hwt hnw⟩)
          · exact ((hhas₁ p hp_card hwt).preserved_append _ _ hpl1 e₂).mono_rank (Nat.le_succ t)
  obtain ⟨extra, hv_ex, hlen_ex, hrk_ex, hwd_ex, hhas_ex⟩ := hlayers r
  have hcfg_fail : ¬ DuplicatorWinsPos G H k r (setOfCfg cfg) := fun hw =>
    hfail ((duplicatorWinsPos_setOfCfg_iff cfg).mp hw)
  have htarget := hhas_ex (setOfCfg cfg) (setOfCfg_card_le cfg) hcfg_fail
  obtain ⟨idx, hidx_lt, hidx_eq, hidx_rk⟩ := htarget
  let finStep : GeneralCPStep (n * n) := .linComb [(1, idx)]
  let fullSteps : List (GeneralCPStep (n * n)) := axSteps ++ extra ++ [finStep]
  have hfull_valid : gcStepsValid (IsIsoAxiom G H) [] fullSteps := by
    dsimp only [fullSteps]
    rw [gcStepsValid_append, gcStepsValid_append]
    refine ⟨⟨hv0, hv_ex⟩, fun u hu => ?_, trivial⟩
    rw [List.mem_singleton.mp hu, gcRun_append]
    exact hidx_lt
  have hfull_last : (gcRun [] fullSteps).getD (fullSteps.length - 1) (.zero (n * n)) =
      posClauseLineq (setOfCfg cfg) := by
    dsimp only [fullSteps]
    rw [gcRun_append]
    have hlen : (axSteps ++ extra ++ [finStep]).length - 1 = (gcRun [] (axSteps ++ extra)).length := by
      rw [List.length_append, List.length_cons, List.length_nil, gcRun_length]; simp
    rw [hlen]
    simp only [gcRun, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, GeneralCPStep.ineq, finStep,
      linCombTerms_singleton, CPLineq.scale_one, gcRun_append]
    exact hidx_eq
  let deriv : GeneralCPDeriv (IsIsoAxiom G H) (posClauseLineq (setOfCfg cfg)) := {
    steps := fullSteps
    valid := hfull_valid
    nonempty := by simp [fullSteps]
    last_eq := hfull_last
  }
  refine ⟨deriv, ?_, ?_, ?_⟩
  · dsimp only [GeneralCPDeriv.rank, deriv, fullSteps]
    rw [gcRanks_append, gcRanks_append]
    simp only [gcRanks, GeneralCPStep.stepRank, finStep, List.map_cons, List.map_nil, listMax_append,
      listMax]
    change max (listMax (gcRanks rk0 extra))
      (max (max ((gcRanks rk0 extra).getD idx 0) 0) 0) ≤ r
    omega
  · dsimp only [GeneralCPDeriv.cutwidth, deriv, fullSteps]
    rw [gcWidths_append, gcWidths_append]
    simp only [gcWidths, GeneralCPStep.stepWidth, finStep, listMax_append, listMax]
    change max (listMax (gcWidths p0 w0 extra)) (max 0 0) ≤ k
    omega
  · dsimp only [GeneralCPDeriv.size, deriv, fullSteps]
    rw [List.length_append, List.length_append, List.length_cons, List.length_nil, List.length_map]
    have hsum := sum_disjoint_filter_length_le allPos r P hP_disj
    have h2 : extra.length ≤ 2 * (n * n + 1) ^ k :=
      Nat.le_trans hlen_ex (Nat.mul_le_mul_left 2 (Nat.le_trans hsum hallPos_len))
    omega

/-- **TW '23 Theorem 23 Refutation Form (Empty Initial Board):**
If Spoiler wins Hella's bijective `k`-pebble game on `(G, H)` in `r` rounds from `emptyConfig n k`,
then `Iso(G, H)` has a Cutting Planes refutation of simultaneous `rank ≤ r`, `cutwidth ≤ k`, and
`size ≤ 4 * n + 2 * n^2 + n^4 + 2 * (n^2 + 1)^k + 1`, and `MIso(G, H)` has a Cutting Planes
refutation of simultaneous `rank ≤ r` and `cutwidth ≤ k`. -/
theorem tw23_theorem23_pebble_to_cp_refutation {n k r : Nat} {G H : SimpleGraphSpec n}
    (hfail : ¬ DuplicatorWinsRounds G H k r (emptyConfig n k)) :
    (∃ π : GeneralCPProof (IsIsoAxiom G H),
      π.rank ≤ r ∧ π.cutwidth ≤ k ∧
      π.size ≤ 4 * n + 2 * (n * n) + n ^ 4 + 2 * (n * n + 1) ^ k + 1) ∧
    (∃ π' : GeneralCPProof (IsMIsoAxiom G H),
      π'.rank ≤ r ∧ π'.cutwidth ≤ k) := by
  obtain ⟨deriv, hr, hw, hsz⟩ := tw23_theorem23_pebble_to_cp_deriv (emptyConfig n k) hfail
  let π : GeneralCPProof (IsIsoAxiom G H) := {
    steps := deriv.steps
    valid := deriv.valid
    nonempty := deriv.nonempty
    last_contra := by
      rw [deriv.last_eq, setOfCfg_empty]
      exact posClauseLineq_empty_isContradiction n
  }
  have hπ_r : π.rank ≤ r := hr
  have hπ_w : π.cutwidth ≤ k := hw
  have hπ_sz : π.size ≤ 4 * n + 2 * (n * n) + n ^ 4 + 2 * (n * n + 1) ^ k + 1 := by
    have hax := isoAxiomList_length_le G H
    have hsz' : π.size ≤ (isoAxiomList G H).length + 2 * (n * n + 1) ^ k + 1 := hsz
    omega
  obtain ⟨π', hr', hw'⟩ := isoRefutation_to_mIsoRefutation π
  exact ⟨⟨π, hπ_r, hπ_w, hπ_sz⟩, ⟨π', Nat.le_trans hr' hπ_r, Nat.le_trans hw' hπ_w⟩⟩

/-- **TW '23 Corollary 24 (`tw23_corollary24_counting_to_cp_refutation`):**
If a `C^k` sentence `φ` of quantifier rank `≤ r` distinguishes `G` and `H`
(`evalSentence G φ ≠ evalSentence H φ`), then `Iso(G, H)` admits a Cutting Planes refutation of
simultaneous `rank ≤ r`, `cutwidth ≤ k`, and `size ≤ 4 * n + 2 * n^2 + n^4 + 2 * (n^2 + 1)^k + 1`,
and `MIso(G, H)` admits a Cutting Planes refutation of simultaneous `rank ≤ r` and `cutwidth ≤ k`. -/
theorem tw23_corollary24_counting_to_cp_refutation {n k r : Nat} {G H : SimpleGraphSpec n}
    (φ : CountingFormula k) (hsent : φ.IsSentence) (hqr : φ.qrank ≤ r)
    (hdist : evalSentence G φ ≠ evalSentence H φ) :
    (∃ π : GeneralCPProof (IsIsoAxiom G H),
      π.rank ≤ r ∧ π.cutwidth ≤ k ∧
      π.size ≤ 4 * n + 2 * (n * n) + n ^ 4 + 2 * (n * n + 1) ^ k + 1) ∧
    (∃ π' : GeneralCPProof (IsMIsoAxiom G H),
      π'.rank ≤ r ∧ π'.cutwidth ≤ k) := by
  have hfail : ¬ DuplicatorWinsRounds G H k r (emptyConfig n k) := by
    intro hwin
    have hvalid : φ.ValidOn (cfgFst (emptyConfig n k)) := fun i hi => by
      rw [hsent] at hi; cases hi
    have heq := (duplicatorWinsRounds_iff_countingFormula G H (emptyConfig n k)).mp hwin
      φ hqr hvalid
    have hfst : cfgFst (emptyConfig n k) = emptyOneCfg n k := by funext i; rfl
    have hsnd : cfgSnd (emptyConfig n k) = emptyOneCfg n k := by funext i; rfl
    rw [hfst, hsnd] at heq
    exact hdist heq
  exact tw23_theorem23_pebble_to_cp_refutation hfail

/-- **TW '23 Corollary 25 (`tw23_corollary25_wl_to_poly_size_cp_refutation`):**
If `G` and `H` are distinguishable by `C^k` (equivalently by Hella's bijective `k`-pebble game or
`k`-dimensional oblivious Weisfeiler–Leman), then `Iso(G, H)` admits a Cutting Planes refutation of
simultaneous `cutwidth ≤ k`, `rank ≤ (n^2 + 1)^k`, and polynomial size
`size ≤ 4 * n + 2 * n^2 + n^4 + 2 * (n^2 + 1)^k + 1` (`n^{O(k)}`), and `MIso(G, H)` admits a
Cutting Planes refutation of simultaneous `cutwidth ≤ k` and `rank ≤ (n^2 + 1)^k`. -/
theorem tw23_corollary25_wl_to_poly_size_cp_refutation {n k : Nat} {G H : SimpleGraphSpec n}
    (hdist : ¬ CountingLogicEquiv G H k) :
    (∃ π : GeneralCPProof (IsIsoAxiom G H),
      π.cutwidth ≤ k ∧ π.rank ≤ (n * n + 1) ^ k ∧
      π.size ≤ 4 * n + 2 * (n * n) + n ^ 4 + 2 * (n * n + 1) ^ k + 1) ∧
    (∃ π' : GeneralCPProof (IsMIsoAxiom G H),
      π'.cutwidth ≤ k ∧ π'.rank ≤ (n * n + 1) ^ k) := by
  have hno_bij : ¬ DuplicatorWinsBijPebble G H k := fun hb =>
    hdist ((duplicatorWinsBijPebble_iff_countingLogicEquiv G H k).mp hb)
  obtain ⟨r₀, hr₀_le, hfix⟩ := exists_stabilization_round (n := n) (k := k) G H
  rw [allPairConfigs_length] at hr₀_le
  have hfail : ¬ DuplicatorWinsRounds G H k r₀ (emptyConfig n k) := by
    intro hwin
    refine hno_bij ⟨{
      Win := fun cfg => DuplicatorWinsRounds G H k r₀ cfg
      start_win := hwin
      win_partialIso := fun _ hw => hw.partialIso
      win_step := fun cfg hw i => (hfix cfg hw).2 i
    }⟩
  obtain ⟨⟨π, hr, hw, hsz⟩, ⟨π', hr', hw'⟩⟩ := tw23_theorem23_pebble_to_cp_refutation hfail
  exact ⟨⟨π, hw, Nat.le_trans hr hr₀_le, hsz⟩, ⟨π', hw', Nat.le_trans hr' hr₀_le⟩⟩

/-- Equivalent formulation of TW '23 Corollary 25 directly from `¬ KWLIndistinguishable G H k`. -/
theorem tw23_corollary25_of_not_kwl {n k : Nat} {G H : SimpleGraphSpec n}
    (hdist : ¬ KWLIndistinguishable G H k) :
    (∃ π : GeneralCPProof (IsIsoAxiom G H),
      π.cutwidth ≤ k ∧ π.rank ≤ (n * n + 1) ^ k ∧
      π.size ≤ 4 * n + 2 * (n * n) + n ^ 4 + 2 * (n * n + 1) ^ k + 1) ∧
    (∃ π' : GeneralCPProof (IsMIsoAxiom G H),
      π'.cutwidth ≤ k ∧ π'.rank ≤ (n * n + 1) ^ k) := by
  refine tw23_corollary25_wl_to_poly_size_cp_refutation fun hc => hdist ?_
  exact (duplicatorWinsBijPebble_iff_kwlIndistinguishable G H k).mp
    ((duplicatorWinsBijPebble_iff_countingLogicEquiv G H k).mpr hc)

end PNP.TW23PebbleGameCPUpperCore
