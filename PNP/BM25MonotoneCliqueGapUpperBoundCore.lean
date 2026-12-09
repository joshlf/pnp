/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BM25RobustCliqueSunflowerApproximationCore
import Mathlib.Data.Nat.Log

/-!
# BM '25 Monotone Clique-Gap Upper Bound & Padded Batcher Sorting Network

This module formalizes the constructive monotone circuit upper bound of Jarosław Błasiok and
Linus Meierhöfer (*CCC 2025*, LIPIcs Vol. 339, Art. 4, pp. 4:1–4:20,
https://doi.org/10.4230/LIPIcs.CCC.2025.4), Section 4, together with exact refutations of the
printed Section 4 errata and a completely self-contained monotone threshold-gate implementation via
Ken Batcher's bitonic sorting network (*AFIPS SJCC 1968*, pp. 307–314,
https://doi.org/10.1145/1468075.1468121) and Andrew C.-C. Yao's averaging principle (*FOCS 1977*,
pp. 222–227, https://doi.org/10.1109/SFCS.1977.24).

## Main Results

- **Section 1 (Constructive Descending Batcher Bitonic Sorting Network & Padded Threshold Gate):**
  - `bitonicSortDesc`: explicit comparator network of length `2^(r-1) * r * (r+1) / 2` sorting
    every `Bool` vector of length `2^r` into descending order (`true`s first, `false`s last).
  - `compileCompNet` and `paddedThresholdCircuit`: compiles any comparator network into `2 * |net|`
    monotone gates (`MonoGate.or` / `MonoGate.and`), and pads arbitrary non-power-of-2 wire counts
    `m ≥ 1` up to `M = 2 ^ Nat.clog 2 m < 2 * m` using `M - m` dummy `false` wires, tapping wire
    `T - 1` to compute the exact monotone threshold `T ≤ #{i < m | inWires i = true}` in
    `M * r * (r + 1) / 2` gates.
- **Section 2 (Section 4 Errata Refutations & Repaired Hit-Rate Lower Bound):**
  - `bm25_lemma30_equality_refutation`: refutes the printed equality
    `Pr[K_A ⊆ G] = (β/n)^ℓ` at `n = 6, β = 4, ℓ = 2` (`2/5 < 4/9`).
  - `bm25_lemma30_inverted_threshold_refutation`: refutes the printed threshold `τ = 9 (β/n)^ℓ`
    (Markov on `T_β^+` shows acceptance probability `≤ 1/9 < 2/3`).
  - `bm25_thm4_printed_half_exponent_refutation`: refutes the printed `O(n^{δ² α / 2})` exponent at
    `n = 2^16, α = 33, δ = 1/4, β = 2^12` (the printed `ℓ = 4` fails `q ≥ 5 p_neg` by `> 1000×`,
    every `1 ≤ ℓ ≤ 8` has `q < p_neg`, and every `ℓ ≥ 9` forces `1 / q ≥ 2^36 > 2^{16.5}`).
  - `choose_ratio_ge_half_pow`: proves `((β : ℝ) / (2 * n)) ^ ℓ ≤ C(β, ℓ) / C(n, ℓ)` for
    `2 ≤ ℓ`, `2 * ℓ ≤ β ≤ n`.
- **Section 3 (Markov + Chebyshev + Yao Deterministic Upper Bound & `G_{n, 1/2}` Poly-Size UB):**
  - `bm25_yao_exists_monotone_circuit`: produces a deterministic well-formed
    `MonotoneCircuit (n * n)` solving `D(G(n, p), T_β^+)` via Markov on `G(n, p)` (`≤ 1/6`) and
    Chebyshev + Yao averaging on `T_β^+` (`≤ 1/6`), with zero division by `0`.
  - `bm25_thm4_repaired_upper_bound`: repaired Theorem 4 giving deterministic monotone circuits of
    size `O(n^{δ² α} · poly(α, log n))` solving `D(T_α^-, T_β^+)` whenever `β ≥ n^{1 - δ}`.
  - `bm25_g_n_half_poly_ub`: matching polynomial-size upper bound on `G_{n, 1/2}` for every
    `β ≥ n / 2^{c √(log₂ n)}`, completing the tight `β = n / 2^{Θ(√(log n))}` dichotomy.
-/

namespace PNP.BM25MonotoneCliqueGapUpperBoundCore

open PNP.FiniteSearch
open PNP.BoundedDepthFregeAndInterpolation
open PNP.MonotoneKWAndRazborovBarrier
open PNP.RossmanThresholdGraphPatternCore
open PNP.BM25ProperLiftingComparisonCore
open PNP.BM25RobustCliqueSunflowerApproximationCore

/-! ## Section 1: Constructive Descending Batcher Bitonic Sorting Network & Padded Threshold Gate -/

/-- A comparator network on `M` wires is a list of ordered index pairs `(i, j)`.
Applying `(i, j)` writes `v i || v j` to wire `i` and `v i && v j` to wire `j`. -/
abbrev CompNet (M : Nat) := List (Fin M × Fin M)

/-- Every comparator `(i, j)` in `net` acts on two distinct wires (`i ≠ j`). -/
def CompNet.Distinct {M : Nat} (net : CompNet M) : Prop :=
  ∀ c ∈ net, c.1 ≠ c.2

/-- Apply a single descending comparator `(i, j)` to a Boolean vector `v : Fin M → Bool`. -/
def applyComp {M : Nat} (i j : Fin M) (v : Fin M → Bool) (k : Fin M) : Bool :=
  if k = i then v i || v j
  else if k = j then v i && v j
  else v k

/-- Evaluate a comparator network sequentially on `v : Fin M → Bool`. -/
def evalCompNet {M : Nat} (net : CompNet M) (v : Fin M → Bool) : Fin M → Bool :=
  net.foldl (fun w c => applyComp c.1 c.2 w) v

/-- Number of `true` entries in a Boolean vector `v : Fin M → Bool`. -/
def countTrue {M : Nat} (v : Fin M → Bool) : Nat :=
  (Finset.univ.filter fun k : Fin M => v k = true).card

/-- Predicate asserting `v : Fin M → Bool` is sorted in descending order (`true`s before `false`s). -/
def IsSortedDesc {M : Nat} (v : Fin M → Bool) : Prop :=
  ∀ i j : Fin M, i ≤ j → v j = true → v i = true

/-- Predicate asserting `v : Fin M → Bool` is sorted in ascending order (`false`s before `true`s). -/
def IsSortedAsc {M : Nat} (v : Fin M → Bool) : Prop :=
  ∀ i j : Fin M, i ≤ j → v i = true → v j = true

/-- Zero-one characterization of bitonicity: either the `true` indices or the `false` indices
form a contiguous interval `[a, b)`. -/
def IsBitonic {M : Nat} (v : Fin M → Bool) : Prop :=
  (∃ a b : Nat, ∀ i : Fin M, v i = true ↔ a ≤ i.val ∧ i.val < b) ∨
  (∃ a b : Nat, ∀ i : Fin M, v i = false ↔ a ≤ i.val ∧ i.val < b)

/-- Reverse the orientation of every comparator in a network (`(i, j) ↦ (j, i)`). -/
def swapNet {M : Nat} (net : CompNet M) : CompNet M :=
  net.map Prod.swap

/-- `evalCompNet` distributes over network concatenation. -/
theorem evalCompNet_append {M : Nat} (n₁ n₂ : CompNet M) (v : Fin M → Bool) :
    evalCompNet (n₁ ++ n₂) v = evalCompNet n₂ (evalCompNet n₁ v) :=
  List.foldl_append

/-- `countTrue` rewritten as an indicator sum over `Fin M`. -/
private theorem countTrue_eq_sum {M : Nat} (v : Fin M → Bool) :
    countTrue v = ∑ k : Fin M, if v k = true then 1 else 0 := by
  simp [countTrue, Finset.sum_boole]

/-- Applying a comparator on distinct wires `i ≠ j` preserves `countTrue`. -/
theorem countTrue_applyComp {M : Nat} {i j : Fin M} (hij : i ≠ j) (v : Fin M → Bool) :
    countTrue (applyComp i j v) = countTrue v := by
  rw [countTrue_eq_sum, countTrue_eq_sum]
  have hi_mem : i ∈ (Finset.univ : Finset (Fin M)) := Finset.mem_univ i
  have hj_mem : j ∈ (Finset.univ : Finset (Fin M)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hj_mem]
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin M)) (fun k => if v k = true then 1 else 0)
    hi_mem, ← Finset.add_sum_erase _ _ hj_mem]
  have hrest :
      ∑ k ∈ ((Finset.univ : Finset (Fin M)).erase i).erase j,
          (if applyComp i j v k = true then 1 else 0) =
      ∑ k ∈ ((Finset.univ : Finset (Fin M)).erase i).erase j,
          (if v k = true then 1 else 0) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [applyComp, hki, hkj]
  rw [hrest]
  have hji : j ≠ i := hij.symm
  simp only [applyComp, ↓reduceIte, hji]
  cases v i <;> cases v j <;> simp

/-- Every `Distinct` comparator network preserves `countTrue`. -/
theorem countTrue_evalCompNet {M : Nat} {net : CompNet M} (hd : CompNet.Distinct net)
    (v : Fin M → Bool) :
    countTrue (evalCompNet net v) = countTrue v := by
  induction net generalizing v with
  | nil => rfl
  | cons c cs ih =>
      simp only [evalCompNet, List.foldl_cons] at ih ⊢
      have hc : c.1 ≠ c.2 := hd c List.mem_cons_self
      have hcs : CompNet.Distinct cs := fun c' hc' => hd c' (List.mem_cons_of_mem _ hc')
      rw [ih hcs, countTrue_applyComp hc]

/-- Boolean duality for a single comparator: swapping `(i, j)` conjugates `applyComp` by bitwise
negation. -/
private theorem applyComp_swap_eq_not {M : Nat} {i j : Fin M} (hij : i ≠ j) (v : Fin M → Bool) :
    applyComp j i v = fun k => !(applyComp i j (fun x => !v x) k) := by
  funext k
  unfold applyComp
  by_cases hkj : k = j
  · subst hkj
    simp only [hij.symm, ↓reduceIte]
    cases v i <;> cases v k <;> simp
  · by_cases hki : k = i
    · subst hki
      simp only [hkj, ↓reduceIte]
      cases v k <;> cases v j <;> simp
    · simp [hki, hkj]

/-- Boolean duality for a `Distinct` comparator network: `swapNet` conjugates `evalCompNet` by
bitwise negation. -/
theorem evalCompNet_swapNet {M : Nat} {net : CompNet M} (hd : CompNet.Distinct net)
    (v : Fin M → Bool) :
    evalCompNet (swapNet net) v = fun k => !(evalCompNet net (fun x => !v x) k) := by
  induction net generalizing v with
  | nil =>
      funext k
      simp [swapNet, evalCompNet]
  | cons c cs ih =>
      have hc : c.1 ≠ c.2 := hd c List.mem_cons_self
      have hcs : CompNet.Distinct cs := fun c' hc' => hd c' (List.mem_cons_of_mem _ hc')
      simp only [swapNet, List.map_cons, evalCompNet, List.foldl_cons, Prod.swap]
      rw [applyComp_swap_eq_not hc v]
      have hstep := ih hcs (fun k => !(applyComp c.1 c.2 (fun x => !v x) k))
      have hnn : (fun x => !(!(applyComp c.1 c.2 (fun y => !v y) x))) =
          applyComp c.1 c.2 (fun y => !v y) := by
        funext x; simp
      rw [hnn] at hstep
      exact hstep

/-- `swapNet` preserves `Distinct` and length. -/
theorem swapNet_distinct {M : Nat} {net : CompNet M} (hd : net.Distinct) :
    (swapNet net).Distinct := by
  intro c hc
  rcases List.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
  exact (hd c₀ hc₀).symm

/-- Length of `swapNet net` equals `net.length`. -/
theorem swapNet_length {M : Nat} (net : CompNet M) : (swapNet net).length = net.length :=
  List.length_map _

/-- Negating a Boolean vector preserves `IsBitonic`. -/
theorem isBitonic_not {M : Nat} {v : Fin M → Bool} (hb : IsBitonic v) :
    IsBitonic (fun i => !v i) := by
  rcases hb with ⟨a, b, h⟩ | ⟨a, b, h⟩
  · right; refine ⟨a, b, fun i => ?_⟩
    exact (by cases v i <;> simp : (!v i) = false ↔ v i = true).trans (h i)
  · left; refine ⟨a, b, fun i => ?_⟩
    exact (by cases v i <;> simp : (!v i) = true ↔ v i = false).trans (h i)

/-- A vector is sorted ascending iff its pointwise negation is sorted descending. -/
theorem isSortedAsc_iff_not_desc {M : Nat} (v : Fin M → Bool) :
    IsSortedAsc v ↔ IsSortedDesc (fun i => !v i) := by
  constructor
  · intro h i j hij hj
    dsimp only at hj ⊢
    rw [Bool.not_eq_true'] at hj ⊢
    by_contra hne
    have hvt : v i = true := Bool.eq_true_of_not_eq_false hne
    have hvj := h i j hij hvt
    rw [hvj] at hj; cases hj
  · intro h i j hij hi
    by_contra hne
    have hvf : v j = false := Bool.eq_false_iff.mpr hne
    have hni := h i j hij (by simp [hvf])
    dsimp only at hni
    rw [hi] at hni; cases hni

/-- In a descending sorted Boolean vector, wire `t` is `true` iff `t.val + 1 ≤ countTrue v`. -/
theorem isSortedDesc_iff_countTrue {M : Nat} {v : Fin M → Bool} (hs : IsSortedDesc v) (t : Fin M) :
    v t = true ↔ t.val + 1 ≤ countTrue v := by
  constructor
  · intro ht
    have hsub : (Finset.univ.filter fun i : Fin M => i.val ≤ t.val) ⊆
        (Finset.univ.filter fun i : Fin M => v i = true) := by
      intro i hi
      have hle : i ≤ t := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hs i t hle ht⟩
    have hcard : (Finset.univ.filter fun i : Fin M => i.val ≤ t.val).card = t.val + 1 := by
      have hbij : (Finset.univ.filter fun i : Fin M => i.val ≤ t.val).card =
          (Finset.range (t.val + 1)).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)
        · intro i₁ _ i₂ _ heq; exact Fin.ext heq
        · intro k hk
          have hklt : k < t.val + 1 := Finset.mem_range.mp hk
          have htlt : t.val < M := t.isLt
          exact ⟨⟨k, Nat.lt_of_lt_of_le hklt htlt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ hklt⟩, rfl⟩
      rw [hbij, Finset.card_range]
    rw [← hcard]
    exact Finset.card_le_card hsub
  · intro hle
    by_contra hne
    have htf : v t = false := Bool.eq_false_iff.mpr hne
    have hsub : (Finset.univ.filter fun i : Fin M => v i = true) ⊆
        (Finset.univ.filter fun i : Fin M => i.val < t.val) := by
      intro i hi
      have hvt : v i = true := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      by_contra hge
      have hti : t ≤ i := Nat.le_of_not_lt hge
      have ht' := hs t i hti hvt
      rw [ht'] at htf; cases htf
    have hcard : (Finset.univ.filter fun i : Fin M => i.val < t.val).card = t.val := by
      have hbij : (Finset.univ.filter fun i : Fin M => i.val < t.val).card =
          (Finset.range t.val).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ heq; exact Fin.ext heq
        · intro k hk
          have hklt : k < t.val := Finset.mem_range.mp hk
          exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hklt⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have hle' : countTrue v ≤ t.val := by
      rw [← hcard]; exact Finset.card_le_card hsub
    omega

/-- If `countTrue v = M`, every entry of `v : Fin M → Bool` is `true`. -/
private theorem eq_true_of_countTrue_eq {M : Nat} {v : Fin M → Bool} (h : countTrue v = M)
    (k : Fin M) : v k = true := by
  have hfull : (Finset.univ.filter fun i : Fin M => v i = true) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    rw [Finset.card_univ, Fintype.card_fin]; exact le_of_eq h.symm
  have hmem : k ∈ Finset.univ.filter (fun i : Fin M => v i = true) := by
    rw [hfull]; exact Finset.mem_univ k
  exact (Finset.mem_filter.mp hmem).2

/-- If `countTrue v = 0`, every entry of `v : Fin M → Bool` is `false`. -/
private theorem eq_false_of_countTrue_zero {M : Nat} {v : Fin M → Bool} (h : countTrue v = 0)
    (k : Fin M) : v k = false := by
  by_contra hne
  have hvt : v k = true := Bool.eq_true_of_not_eq_false hne
  have hpos : 0 < countTrue v :=
    Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hvt⟩⟩
  omega

/-- Lower half projection of a vector on `Fin (2 * h)`. -/
def loHalf {h : Nat} (v : Fin (2 * h) → Bool) (i : Fin h) : Bool :=
  v ⟨i.val, by omega⟩

/-- Upper half projection of a vector on `Fin (2 * h)`. -/
def hiHalf {h : Nat} (v : Fin (2 * h) → Bool) (i : Fin h) : Bool :=
  v ⟨i.val + h, by omega⟩

/-- Descending half-cleaner on `2 * h` wires: pairs `(i, i + h)` for `i ∈ 0 .. h - 1`. -/
def halfCleanDesc (h : Nat) : CompNet (2 * h) :=
  (List.finRange h).map fun i => (⟨i.val, by omega⟩, ⟨i.val + h, by omega⟩)

/-- `halfCleanDesc h` has length `h`. -/
theorem halfCleanDesc_length (h : Nat) : (halfCleanDesc h).length = h := by
  simp [halfCleanDesc]

/-- Every comparator in `halfCleanDesc h` connects distinct wires. -/
theorem halfCleanDesc_distinct (h : Nat) : (halfCleanDesc h).Distinct := by
  intro c hc
  rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
  intro heq
  have hval : i.val = i.val + h := congrArg Fin.val heq
  omega

/-- Exact pointwise action of `halfCleanDesc h` on any `v : Fin (2 * h) → Bool`. -/
theorem evalCompNet_halfCleanDesc (h : Nat) (v : Fin (2 * h) → Bool) :
    (∀ i : Fin h, loHalf (evalCompNet (halfCleanDesc h) v) i = (loHalf v i || hiHalf v i)) ∧
    (∀ i : Fin h, hiHalf (evalCompNet (halfCleanDesc h) v) i = (loHalf v i && hiHalf v i)) := by
  -- Prove by induction on prefix `k ≤ h` of the disjoint comparator list.
  have hprefix : ∀ (k : Nat) (hk : k ≤ h),
      let net := ((List.finRange h).take k).map
        (fun i : Fin h => ((⟨i.val, by omega⟩ : Fin (2 * h)), (⟨i.val + h, by omega⟩ : Fin (2 * h))))
      let w := evalCompNet net v
      (∀ i : Fin h, i.val < k → loHalf w i = (loHalf v i || hiHalf v i) ∧
        hiHalf w i = (loHalf v i && hiHalf v i)) ∧
      (∀ i : Fin h, k ≤ i.val → loHalf w i = loHalf v i ∧ hiHalf w i = hiHalf v i) := by
    intro k hk
    induction k with
    | zero =>
        refine ⟨fun i hi => by omega, fun i _ => ⟨rfl, rfl⟩⟩
    | succ k ih =>
        have hprev := ih (Nat.le_of_succ_le hk)
        have hkl : k < (List.finRange h).length := by simp; omega
        have htake : (List.finRange h).take (k + 1) =
            (List.finRange h).take k ++ [⟨k, by omega⟩] := by
          rw [List.take_succ_eq_append_getElem hkl]
          simp
        set prevNet : CompNet (2 * h) := ((List.finRange h).take k).map
          (fun i : Fin h => ((⟨i.val, by omega⟩ : Fin (2 * h)), (⟨i.val + h, by omega⟩ : Fin (2 * h))))
        set wprev := evalCompNet prevNet v
        have hstep : evalCompNet (((List.finRange h).take (k + 1)).map
            (fun i : Fin h => ((⟨i.val, by omega⟩ : Fin (2 * h)),
              (⟨i.val + h, by omega⟩ : Fin (2 * h))))) v =
            applyComp ⟨k, by omega⟩ ⟨k + h, by omega⟩ wprev := by
          rw [htake, List.map_append, evalCompNet_append]
          rfl
        dsimp only
        rw [hstep]
        have hne_fin : ∀ {a b : Nat} (ha : a < 2 * h) (hb : b < 2 * h),
            a ≠ b → (⟨a, ha⟩ : Fin (2 * h)) ≠ ⟨b, hb⟩ :=
          fun _ _ hne heq => hne (congrArg Fin.val heq)
        constructor
        · intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · have hneq1 : (⟨i.val, by omega⟩ : Fin (2 * h)) ≠ ⟨k, by omega⟩ :=
              hne_fin _ _ (by omega)
            have hneq2 : (⟨i.val, by omega⟩ : Fin (2 * h)) ≠ ⟨k + h, by omega⟩ :=
              hne_fin _ _ (by omega)
            have hneq3 : (⟨i.val + h, by omega⟩ : Fin (2 * h)) ≠ ⟨k, by omega⟩ :=
              hne_fin _ _ (by omega)
            have hneq4 : (⟨i.val + h, by omega⟩ : Fin (2 * h)) ≠ ⟨k + h, by omega⟩ :=
              hne_fin _ _ (by omega)
            have hp := hprev.1 i hlt
            refine ⟨?_, ?_⟩
            · simpa [loHalf, applyComp, hneq1, hneq2] using hp.1
            · simpa [hiHalf, applyComp, hneq3, hneq4] using hp.2
          · have hi_eq : i = ⟨k, by omega⟩ := Fin.ext heq
            rw [hi_eq]
            have hp := hprev.2 ⟨k, by omega⟩ le_rfl
            have hneq : (⟨k + h, by omega⟩ : Fin (2 * h)) ≠ ⟨k, by omega⟩ :=
              hne_fin _ _ (by omega)
            refine ⟨?_, ?_⟩
            · simp only [loHalf, applyComp, ↓reduceIte]
              exact congrArg₂ (· || ·) hp.1 hp.2
            · simp only [hiHalf, applyComp, hneq, ↓reduceIte]
              exact congrArg₂ (· && ·) hp.1 hp.2
        · intro i hi
          have hi_lt : i.val < h := i.isLt
          have hneq1 : (⟨i.val, by omega⟩ : Fin (2 * h)) ≠ ⟨k, by omega⟩ :=
            hne_fin _ _ (by omega)
          have hneq2 : (⟨i.val, by omega⟩ : Fin (2 * h)) ≠ ⟨k + h, by omega⟩ :=
            hne_fin _ _ (by omega)
          have hneq3 : (⟨i.val + h, by omega⟩ : Fin (2 * h)) ≠ ⟨k, by omega⟩ :=
            hne_fin _ _ (by omega)
          have hneq4 : (⟨i.val + h, by omega⟩ : Fin (2 * h)) ≠ ⟨k + h, by omega⟩ :=
            hne_fin _ _ (by omega)
          have hp := hprev.2 i (by omega)
          refine ⟨?_, ?_⟩
          · simpa [loHalf, applyComp, hneq1, hneq2] using hp.1
          · simpa [hiHalf, applyComp, hneq3, hneq4] using hp.2
  have hfull := hprefix h le_rfl
  have htake_all : (List.finRange h).take h = List.finRange h := by
    rw [List.take_of_length_le]; simp
  rw [htake_all] at hfull
  exact ⟨fun i => (hfull.1 i i.isLt).1, fun i => (hfull.1 i i.isLt).2⟩

/-- Core interval half-cleaner lemma (positive-interval case): if the `true`s of `v : Fin (2 * h) → Bool`
form `[a, b)`, then after `halfCleanDesc h`, both `lo` and `hi` are bitonic, and either `lo ≡ true`
or `hi ≡ false`. -/
private theorem halfCleanDesc_of_true_interval {h : Nat} {v : Fin (2 * h) → Bool}
    (a b : Nat) (hv : ∀ i : Fin (2 * h), v i = true ↔ a ≤ i.val ∧ i.val < b) :
    let w := evalCompNet (halfCleanDesc h) v
    IsBitonic (loHalf w) ∧ IsBitonic (hiHalf w) ∧
    ((∀ i : Fin h, loHalf w i = true) ∨ (∀ j : Fin h, hiHalf w j = false)) := by
  intro w
  have hact := evalCompNet_halfCleanDesc h v
  have hlo : ∀ i : Fin h, loHalf w i = true ↔
      (a ≤ i.val ∧ i.val < b) ∨ (a ≤ i.val + h ∧ i.val + h < b) := fun i => by
    rw [hact.1 i, Bool.or_eq_true, loHalf, hiHalf, hv, hv]
  have hhi : ∀ i : Fin h, hiHalf w i = true ↔
      (a ≤ i.val ∧ i.val < b) ∧ (a ≤ i.val + h ∧ i.val + h < b) := fun i => by
    rw [hact.2 i, Bool.and_eq_true, loHalf, hiHalf, hv, hv]
  -- Clamp `b` to `min b (2 * h)` without changing membership for indices `< 2 * h`.
  let b' := min b (2 * h)
  have hlo' : ∀ i : Fin h, loHalf w i = true ↔
      (a ≤ i.val ∧ i.val < b') ∨ (a ≤ i.val + h ∧ i.val + h < b') := fun i => by
    rw [hlo i]; dsimp [b']; omega
  have hhi' : ∀ i : Fin h, hiHalf w i = true ↔
      (a ≤ i.val ∧ i.val < b') ∧ (a ≤ i.val + h ∧ i.val + h < b') := fun i => by
    rw [hhi i]; dsimp [b']; omega
  by_cases hlen : b' ≤ a + h
  · -- At most `h` trues: `hi ≡ false`, and `lo` is bitonic.
    have hhi_false : ∀ j : Fin h, hiHalf w j = false := fun j => by
      by_contra hne
      have ht := (hhi' j).mp (Bool.eq_true_of_not_eq_false hne)
      omega
    have hhi_bit : IsBitonic (hiHalf w) := Or.inl ⟨0, 0, fun i => by simp [hhi_false i]⟩
    have hlo_bit : IsBitonic (loHalf w) := by
      by_cases hb : b' ≤ h
      · exact Or.inl ⟨a, b', fun i => by rw [hlo' i]; omega⟩
      · by_cases ha : h ≤ a
        · exact Or.inl ⟨a - h, b' - h, fun i => by rw [hlo' i]; omega⟩
        · exact Or.inr ⟨b' - h, a, fun i => by
            rw [Bool.eq_false_iff, ne_eq, hlo' i]; omega⟩
    exact ⟨hlo_bit, hhi_bit, Or.inr hhi_false⟩
  · -- More than `h` trues (`a + h < b' ≤ 2 * h`): `lo ≡ true`, and `hi` is `[a, b' - h)`.
    have hlo_true : ∀ i : Fin h, loHalf w i = true := fun i => by
      rw [hlo' i]; dsimp [b'] at hlen ⊢; omega
    have hlo_bit : IsBitonic (loHalf w) := Or.inl ⟨0, h, fun i => by simp [hlo_true i]⟩
    have hhi_bit : IsBitonic (hiHalf w) := Or.inl ⟨a, b' - h, fun i => by
      rw [hhi' i]; dsimp [b'] at hlen ⊢; omega⟩
    exact ⟨hlo_bit, hhi_bit, Or.inl hlo_true⟩

/-- **Batcher Descending Half-Cleaner Theorem:**
For every bitonic `v : Fin (2 * h) → Bool`, after applying `halfCleanDesc h`:
1. Both halves `loHalf w` and `hiHalf w` are bitonic.
2. Either `loHalf w` is identically `true` or `hiHalf w` is identically `false`. -/
theorem halfCleanDesc_spec {h : Nat} {v : Fin (2 * h) → Bool} (hb : IsBitonic v) :
    let w := evalCompNet (halfCleanDesc h) v
    IsBitonic (loHalf w) ∧ IsBitonic (hiHalf w) ∧
    ((∀ i : Fin h, loHalf w i = true) ∨ (∀ j : Fin h, hiHalf w j = false)) := by
  rcases hb with ⟨a, b, hv⟩ | ⟨a, b, hv⟩
  · exact halfCleanDesc_of_true_interval a b hv
  · -- Dual case: apply the positive-interval lemma to `u := !v`.
    let u : Fin (2 * h) → Bool := fun i => !v i
    have hu : ∀ i : Fin (2 * h), u i = true ↔ a ≤ i.val ∧ i.val < b := fun i => by
      dsimp [u]; rw [Bool.not_eq_true']; exact hv i
    have hdual := halfCleanDesc_of_true_interval a b hu
    have hact_v := evalCompNet_halfCleanDesc h v
    have hact_u := evalCompNet_halfCleanDesc h u
    have hlo_eq : loHalf (evalCompNet (halfCleanDesc h) v) =
        fun i => !(hiHalf (evalCompNet (halfCleanDesc h) u) i) := by
      funext i
      rw [hact_v.1 i, hact_u.2 i]
      simp [loHalf, hiHalf, u]
    have hhi_eq : hiHalf (evalCompNet (halfCleanDesc h) v) =
        fun i => !(loHalf (evalCompNet (halfCleanDesc h) u) i) := by
      funext i
      rw [hact_v.2 i, hact_u.1 i]
      simp [loHalf, hiHalf, u]
    refine ⟨?_, ?_, ?_⟩
    · rw [hlo_eq]; exact isBitonic_not hdual.2.1
    · rw [hhi_eq]; exact isBitonic_not hdual.1
    · rcases hdual.2.2 with hlo_u | hhi_u
      · right; intro j; simp only [hhi_eq, hlo_u j]; rfl
      · left; intro i; simp only [hlo_eq, hhi_u i]; rfl

/-- Embed a comparator network on `h` wires into the lower half `[0, h)` of `2 * h` wires. -/
def embedLo (h : Nat) (net : CompNet h) : CompNet (2 * h) :=
  net.map fun c => (⟨c.1.val, by omega⟩, ⟨c.2.val, by omega⟩)

/-- Embed a comparator network on `h` wires into the upper half `[h, 2 * h)` of `2 * h` wires. -/
def embedHi (h : Nat) (net : CompNet h) : CompNet (2 * h) :=
  net.map fun c => (⟨c.1.val + h, by omega⟩, ⟨c.2.val + h, by omega⟩)

/-- `embedLo` acts on `loHalf` as `net` and leaves `hiHalf` unchanged. -/
theorem evalCompNet_embedLo (h : Nat) (net : CompNet h) (v : Fin (2 * h) → Bool) :
    loHalf (evalCompNet (embedLo h net) v) = evalCompNet net (loHalf v) ∧
    hiHalf (evalCompNet (embedLo h net) v) = hiHalf v := by
  induction net generalizing v with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs ih =>
      simp only [embedLo, List.map_cons, evalCompNet, List.foldl_cons] at ih ⊢
      have hlo_step : loHalf (applyComp ⟨c.1.val, by omega⟩ ⟨c.2.val, by omega⟩ v) =
          applyComp c.1 c.2 (loHalf v) := by
        funext i
        simp only [loHalf, applyComp]
        by_cases h1 : i = c.1
        · subst h1; simp
        · have h1' : (⟨i.val, by omega⟩ : Fin (2 * h)) ≠ ⟨c.1.val, by omega⟩ :=
            fun heq => h1 (Fin.ext (by simpa using congrArg Fin.val heq))
          by_cases h2 : i = c.2
          · subst h2; simp [h1, h1']
          · have h2' : (⟨i.val, by omega⟩ : Fin (2 * h)) ≠ ⟨c.2.val, by omega⟩ :=
              fun heq => h2 (Fin.ext (by simpa using congrArg Fin.val heq))
            simp [h1, h2, h1', h2']
      have hhi_step : hiHalf (applyComp ⟨c.1.val, by omega⟩ ⟨c.2.val, by omega⟩ v) = hiHalf v := by
        funext i
        have hc1 : c.1.val < h := c.1.isLt
        have hc2 : c.2.val < h := c.2.isLt
        have h1 : (⟨i.val + h, by omega⟩ : Fin (2 * h)) ≠ ⟨c.1.val, by omega⟩ := by
          intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
        have h2 : (⟨i.val + h, by omega⟩ : Fin (2 * h)) ≠ ⟨c.2.val, by omega⟩ := by
          intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
        simp [hiHalf, applyComp, h1, h2]
      have hrec := ih (applyComp ⟨c.1.val, by omega⟩ ⟨c.2.val, by omega⟩ v)
      rw [hlo_step, hhi_step] at hrec
      exact hrec

/-- `embedHi` acts on `hiHalf` as `net` and leaves `loHalf` unchanged. -/
theorem evalCompNet_embedHi (h : Nat) (net : CompNet h) (v : Fin (2 * h) → Bool) :
    loHalf (evalCompNet (embedHi h net) v) = loHalf v ∧
    hiHalf (evalCompNet (embedHi h net) v) = evalCompNet net (hiHalf v) := by
  induction net generalizing v with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs ih =>
      simp only [embedHi, List.map_cons, evalCompNet, List.foldl_cons] at ih ⊢
      have hlo_step : loHalf (applyComp ⟨c.1.val + h, by omega⟩ ⟨c.2.val + h, by omega⟩ v) =
          loHalf v := by
        funext i
        have hi : i.val < h := i.isLt
        have h1 : (⟨i.val, by omega⟩ : Fin (2 * h)) ≠ ⟨c.1.val + h, by omega⟩ := by
          intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
        have h2 : (⟨i.val, by omega⟩ : Fin (2 * h)) ≠ ⟨c.2.val + h, by omega⟩ := by
          intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
        simp [loHalf, applyComp, h1, h2]
      have hhi_step : hiHalf (applyComp ⟨c.1.val + h, by omega⟩ ⟨c.2.val + h, by omega⟩ v) =
          applyComp c.1 c.2 (hiHalf v) := by
        funext i
        simp only [hiHalf, applyComp]
        by_cases h1 : i = c.1
        · subst h1; simp
        · have h1' : (⟨i.val + h, by omega⟩ : Fin (2 * h)) ≠ ⟨c.1.val + h, by omega⟩ :=
            fun heq => h1 (Fin.ext (by have hv := congrArg Fin.val heq; dsimp at hv; omega))
          by_cases h2 : i = c.2
          · subst h2; simp [h1, h1']
          · have h2' : (⟨i.val + h, by omega⟩ : Fin (2 * h)) ≠ ⟨c.2.val + h, by omega⟩ :=
              fun heq => h2 (Fin.ext (by have hv := congrArg Fin.val heq; dsimp at hv; omega))
            simp [h1, h2, h1', h2']
      have hrec := ih (applyComp ⟨c.1.val + h, by omega⟩ ⟨c.2.val + h, by omega⟩ v)
      rw [hlo_step, hhi_step] at hrec
      exact hrec

/-- `embedLo` preserves `Distinct`. -/
private theorem embedLo_distinct {h : Nat} {net : CompNet h} (hd : CompNet.Distinct net) :
    CompNet.Distinct (embedLo h net) := by
  intro c hc
  rcases List.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
  intro heq; exact hd c₀ hc₀ (Fin.ext (by simpa using congrArg Fin.val heq))

/-- `embedHi` preserves `Distinct`. -/
private theorem embedHi_distinct {h : Nat} {net : CompNet h} (hd : CompNet.Distinct net) :
    CompNet.Distinct (embedHi h net) := by
  intro c hc
  rcases List.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
  intro heq; exact hd c₀ hc₀ (Fin.ext (by have hv := congrArg Fin.val heq; dsimp at hv; omega))

/-- Cast a comparator network along an equality of wire counts `M = M'`. -/
def castCompNet {M M' : Nat} (h : M = M') (net : CompNet M) : CompNet M' :=
  net.map fun c => (c.1.cast h, c.2.cast h)

/-- `castCompNet` preserves `evalCompNet` up to `Fin.cast`. -/
private theorem evalCompNet_castCompNet {M M' : Nat} (h : M = M') (net : CompNet M)
    (v : Fin M' → Bool) :
    evalCompNet (castCompNet h net) v =
      fun k => evalCompNet net (fun i => v (i.cast h)) (k.cast h.symm) := by
  subst h
  have hmap : castCompNet rfl net = net := by
    simp [castCompNet]
  rw [hmap]
  rfl

/-- `castCompNet` preserves `Distinct` and length. -/
private theorem castCompNet_distinct {M M' : Nat} (h : M = M') {net : CompNet M}
    (hd : net.Distinct) : (castCompNet h net).Distinct := by
  subst h; simpa [castCompNet] using hd

private theorem castCompNet_length {M M' : Nat} (h : M = M') (net : CompNet M) :
    (castCompNet h net).length = net.length := by
  simp [castCompNet]

/-- Power-of-two doubling equality `2 * 2 ^ r = 2 ^ (r + 1)`. -/
private theorem two_mul_pow_eq (r : Nat) : 2 * 2 ^ r = 2 ^ (r + 1) := by
  rw [pow_succ, Nat.mul_comm]

/-- Constructive Batcher descending bitonic merge network on `2 ^ r` wires. -/
def bitonicMergeDesc : (r : Nat) → CompNet (2 ^ r)
  | 0 => []
  | r + 1 =>
      castCompNet (two_mul_pow_eq r)
        (halfCleanDesc (2 ^ r) ++
          embedLo (2 ^ r) (bitonicMergeDesc r) ++
          embedHi (2 ^ r) (bitonicMergeDesc r))

/-- Constructive Batcher descending bitonic sorting network on `2 ^ r` wires. -/
def bitonicSortDesc : (r : Nat) → CompNet (2 ^ r)
  | 0 => []
  | r + 1 =>
      castCompNet (two_mul_pow_eq r)
        (embedLo (2 ^ r) (bitonicSortDesc r) ++
          embedHi (2 ^ r) (swapNet (bitonicSortDesc r))) ++
      bitonicMergeDesc (r + 1)

/-- `bitonicMergeDesc r` connects only distinct wires. -/
theorem bitonicMergeDesc_distinct (r : Nat) : (bitonicMergeDesc r).Distinct := by
  induction r with
  | zero => intro _ h; cases h
  | succ r ih =>
      refine castCompNet_distinct _ ?_
      intro c hc
      simp only [List.mem_append] at hc
      rcases hc with (hc | hc) | hc
      · exact halfCleanDesc_distinct (2 ^ r) c hc
      · exact embedLo_distinct ih c hc
      · exact embedHi_distinct ih c hc

/-- `bitonicSortDesc r` connects only distinct wires. -/
theorem bitonicSortDesc_distinct (r : Nat) : (bitonicSortDesc r).Distinct := by
  induction r with
  | zero => intro _ h; cases h
  | succ r ih =>
      intro c hc
      simp only [bitonicSortDesc, List.mem_append] at hc
      rcases hc with hc | hc
      · refine castCompNet_distinct _ ?_ c hc
        intro c' hc'
        simp only [List.mem_append] at hc'
        rcases hc' with h1 | h2
        · exact embedLo_distinct ih c' h1
        · exact embedHi_distinct (swapNet_distinct ih) c' h2
      · exact bitonicMergeDesc_distinct (r + 1) c hc

/-- Exact comparator count of `bitonicMergeDesc r`: `2 * |bitonicMergeDesc r| = r * 2 ^ r`. -/
theorem bitonicMergeDesc_length (r : Nat) :
    2 * (bitonicMergeDesc r).length = r * 2 ^ r := by
  induction r with
  | zero => simp [bitonicMergeDesc]
  | succ r ih =>
      simp only [bitonicMergeDesc, castCompNet_length, List.length_append, halfCleanDesc_length,
        embedLo, embedHi, List.length_map]
      rw [pow_succ]
      nlinarith

/-- Exact monotone gate count of `bitonicSortDesc r`:
`2 * |bitonicSortDesc r| = 2 ^ r * r * (r + 1) / 2`. -/
theorem bitonicSortDesc_length (r : Nat) :
    2 * (bitonicSortDesc r).length = 2 ^ r * r * (r + 1) / 2 := by
  have h2 : 4 * (bitonicSortDesc r).length = 2 ^ r * r * (r + 1) := by
    induction r with
    | zero => simp [bitonicSortDesc]
    | succ r ih =>
        have hm := bitonicMergeDesc_length (r + 1)
        simp only [bitonicSortDesc, List.length_append, castCompNet_length, embedLo, embedHi,
          List.length_map, swapNet_length]
        have hpow_m : (r + 1) * 2 ^ (r + 1) = (r + 1) * (2 * 2 ^ r) := by
          rw [pow_succ]; ring
        have hgoal : 2 ^ (r + 1) * (r + 1) * (r + 1 + 1) =
            2 * 2 ^ r * (r + 1) * (r + 2) := by
          rw [pow_succ]; ring
        rw [hpow_m] at hm
        rw [hgoal]
        linarith
  omega

/-- Concatenating a descending sorted lower half and an ascending sorted upper half yields a
bitonic Boolean vector on `Fin (2 * h)`. -/
private theorem isBitonic_of_desc_asc {h : Nat} {v : Fin (2 * h) → Bool}
    (hlo : IsSortedDesc (loHalf v)) (hhi : IsSortedAsc (hiHalf v)) :
    IsBitonic v := by
  let k₁ := countTrue (loHalf v)
  let k₂ := countTrue (fun i => !(hiHalf v i))
  -- In `loHalf v`, `false`s are `[k₁, h)`. In `hiHalf v`, `false`s are `[0, k₂)`.
  -- Hence in `v`, `false`s are `[k₁, h + k₂)`.
  refine Or.inr ⟨k₁, h + k₂, fun i => ?_⟩
  by_cases hi : i.val < h
  · have hlo_iff := isSortedDesc_iff_countTrue hlo ⟨i.val, hi⟩
    have hv_eq : loHalf v ⟨i.val, hi⟩ = v i := by simp [loHalf]
    rw [hv_eq] at hlo_iff
    rw [Bool.eq_false_iff, ne_eq, hlo_iff]
    dsimp [k₁, k₂]
    omega
  · have hhi_desc : IsSortedDesc (fun j => !(hiHalf v j)) :=
      (isSortedAsc_iff_not_desc (hiHalf v)).mp hhi
    have hhi_iff := isSortedDesc_iff_countTrue hhi_desc ⟨i.val - h, by omega⟩
    have hv_eq : hiHalf v ⟨i.val - h, by omega⟩ = v i := by
      simp only [hiHalf]; congr 1; apply Fin.ext; dsimp; omega
    rw [hv_eq, Bool.not_eq_true'] at hhi_iff
    rw [hhi_iff]
    have hk₁_le : k₁ ≤ h := by
      calc k₁ = (Finset.univ.filter fun j : Fin h => loHalf v j = true).card := rfl
        _ ≤ (Finset.univ : Finset (Fin h)).card := Finset.card_filter_le _ _
        _ = h := by rw [Finset.card_univ, Fintype.card_fin]
    dsimp [k₁, k₂]
    omega

/-- **Batcher Bitonic Merge Theorem:** `bitonicMergeDesc r` sorts every bitonic vector on `2 ^ r`
wires into descending order. -/
theorem bitonicMergeDesc_isSortedDesc (r : Nat) {v : Fin (2 ^ r) → Bool} (hb : IsBitonic v) :
    IsSortedDesc (evalCompNet (bitonicMergeDesc r) v) := by
  induction r with
  | zero =>
      intro i j _ hj
      have hij : i = j := Fin.ext (by have hi := i.isLt; have hj' := j.isLt; simp at hi hj'; omega)
      rw [hij]; exact hj
  | succ r ih =>
      unfold bitonicMergeDesc
      rw [evalCompNet_castCompNet]
      let v' : Fin (2 * 2 ^ r) → Bool := fun i => v (i.cast (two_mul_pow_eq r))
      have hb' : IsBitonic v' := by
        rcases hb with ⟨a, b, hv⟩ | ⟨a, b, hv⟩
        · exact Or.inl ⟨a, b, fun i => hv (i.cast (two_mul_pow_eq r))⟩
        · exact Or.inr ⟨a, b, fun i => hv (i.cast (two_mul_pow_eq r))⟩
      set w₁ := evalCompNet (halfCleanDesc (2 ^ r)) v'
      have hhc := halfCleanDesc_spec hb'
      set w₂ := evalCompNet (embedLo (2 ^ r) (bitonicMergeDesc r)) w₁
      set w₃ := evalCompNet (embedHi (2 ^ r) (bitonicMergeDesc r)) w₂
      have hw_eq : evalCompNet (halfCleanDesc (2 ^ r) ++
          embedLo (2 ^ r) (bitonicMergeDesc r) ++
          embedHi (2 ^ r) (bitonicMergeDesc r)) v' = w₃ := by
        rw [evalCompNet_append, evalCompNet_append]
      rw [hw_eq]
      have hw₂ := evalCompNet_embedLo (2 ^ r) (bitonicMergeDesc r) w₁
      have hw₃ := evalCompNet_embedHi (2 ^ r) (bitonicMergeDesc r) w₂
      have hlo_w₃ : loHalf w₃ = evalCompNet (bitonicMergeDesc r) (loHalf w₁) := by
        rw [hw₃.1, hw₂.1]
      have hhi_w₃ : hiHalf w₃ = evalCompNet (bitonicMergeDesc r) (hiHalf w₁) := by
        rw [hw₃.2, hw₂.2]
      have hlo_sorted : IsSortedDesc (loHalf w₃) := by
        rw [hlo_w₃]; exact ih hhc.1
      have hhi_sorted : IsSortedDesc (hiHalf w₃) := by
        rw [hhi_w₃]; exact ih hhc.2.1
      have hdom : (∀ a : Fin (2 ^ r), loHalf w₃ a = true) ∨
          (∀ b : Fin (2 ^ r), hiHalf w₃ b = false) := by
        rcases hhc.2.2 with hlo_all | hhi_all
        · left
          have hcnt : countTrue (loHalf w₃) = 2 ^ r := by
            rw [hlo_w₃, countTrue_evalCompNet (bitonicMergeDesc_distinct r)]
            have hfull : (Finset.univ.filter fun a : Fin (2 ^ r) => loHalf w₁ a = true) =
                Finset.univ := Finset.filter_eq_self.mpr (fun a _ => hlo_all a)
            simp [countTrue, hfull]
          exact eq_true_of_countTrue_eq hcnt
        · right
          have hcnt : countTrue (hiHalf w₃) = 0 := by
            rw [hhi_w₃, countTrue_evalCompNet (bitonicMergeDesc_distinct r)]
            have hemp : (Finset.univ.filter fun b : Fin (2 ^ r) => hiHalf w₁ b = true) = ∅ := by
              ext b
              have hfb : hiHalf w₁ b = false := hhi_all b
              simp [hfb]
            simp [countTrue, hemp]
          exact eq_false_of_countTrue_zero hcnt
      intro i j hij hj
      dsimp only at hj ⊢
      let i' : Fin (2 * 2 ^ r) := i.cast (two_mul_pow_eq r).symm
      let j' : Fin (2 * 2 ^ r) := j.cast (two_mul_pow_eq r).symm
      have hij' : i'.val ≤ j'.val := hij
      by_cases hi : i'.val < 2 ^ r
      · by_cases hj' : j'.val < 2 ^ r
        · exact hlo_sorted ⟨i'.val, hi⟩ ⟨j'.val, hj'⟩ hij' hj
        · rcases hdom with hlo_all | hhi_all
          · exact hlo_all ⟨i'.val, hi⟩
          · have hfj : hiHalf w₃ ⟨j'.val - 2 ^ r, by omega⟩ = false := hhi_all _
            have hjeq : w₃ j' = hiHalf w₃ ⟨j'.val - 2 ^ r, by omega⟩ := by
              simp only [hiHalf]; congr 1; apply Fin.ext; dsimp; omega
            rw [hjeq, hfj] at hj; cases hj
      · have hj' : 2 ^ r ≤ j'.val := by omega
        have hieq : w₃ i' = hiHalf w₃ ⟨i'.val - 2 ^ r, by omega⟩ := by
          simp only [hiHalf]; congr 1; apply Fin.ext; dsimp; omega
        have hjeq : w₃ j' = hiHalf w₃ ⟨j'.val - 2 ^ r, by omega⟩ := by
          simp only [hiHalf]; congr 1; apply Fin.ext; dsimp; omega
        rw [hieq]
        rw [hjeq] at hj
        exact hhi_sorted ⟨i'.val - 2 ^ r, by omega⟩ ⟨j'.val - 2 ^ r, by omega⟩
          (Nat.sub_le_sub_right hij' _) hj

/-- **Batcher Bitonic Sorting Network Correctness Theorem:**
For every `r : Nat` and every Boolean vector `v : Fin (2 ^ r) → Bool`, `bitonicSortDesc r` sorts
`v` into descending order (`true`s first, `false`s last). -/
theorem bitonicSortDesc_isSortedDesc (r : Nat) (v : Fin (2 ^ r) → Bool) :
    IsSortedDesc (evalCompNet (bitonicSortDesc r) v) := by
  induction r with
  | zero =>
      intro i j _ hj
      have hij : i = j := Fin.ext (by have hi := i.isLt; have hj' := j.isLt; simp at hi hj'; omega)
      rw [hij]; exact hj
  | succ r ih =>
      unfold bitonicSortDesc
      rw [evalCompNet_append]
      apply bitonicMergeDesc_isSortedDesc (r + 1)
      rw [evalCompNet_castCompNet]
      let v' : Fin (2 * 2 ^ r) → Bool := fun i => v (i.cast (two_mul_pow_eq r))
      set w₁ := evalCompNet (embedLo (2 ^ r) (bitonicSortDesc r)) v'
      set w₂ := evalCompNet (embedHi (2 ^ r) (swapNet (bitonicSortDesc r))) w₁
      have hw_eq : evalCompNet (embedLo (2 ^ r) (bitonicSortDesc r) ++
          embedHi (2 ^ r) (swapNet (bitonicSortDesc r))) v' = w₂ :=
        evalCompNet_append _ _ _
      rw [hw_eq]
      have hw₁ := evalCompNet_embedLo (2 ^ r) (bitonicSortDesc r) v'
      have hw₂ := evalCompNet_embedHi (2 ^ r) (swapNet (bitonicSortDesc r)) w₁
      have hlo_sorted : IsSortedDesc (loHalf w₂) := by
        rw [hw₂.1, hw₁.1]; exact ih (loHalf v')
      have hhi_sorted : IsSortedAsc (hiHalf w₂) := by
        rw [hw₂.2, hw₁.2, evalCompNet_swapNet (bitonicSortDesc_distinct r)]
        rw [isSortedAsc_iff_not_desc]
        have hnn : (fun i => !( !(evalCompNet (bitonicSortDesc r) (fun x => !(hiHalf v' x)) i))) =
            evalCompNet (bitonicSortDesc r) (fun x => !(hiHalf v' x)) := by
          funext i; simp
        rw [hnn]
        exact ih (fun x => !(hiHalf v' x))
      have hb' := isBitonic_of_desc_asc hlo_sorted hhi_sorted
      rcases hb' with ⟨a, b, h⟩ | ⟨a, b, h⟩
      · exact Or.inl ⟨a, b, fun i => h (i.cast (two_mul_pow_eq r).symm)⟩
      · exact Or.inr ⟨a, b, fun i => h (i.cast (two_mul_pow_eq r).symm)⟩

/-- Compile a comparator network `net : CompNet M` starting at gate-index offset `base` on input
wires `inWires : Fin M → MonoWire N` into `(emittedGates, outputWires)`. Each comparator emits
exactly `2` monotone gates (`MonoGate.or` then `MonoGate.and`). -/
def compileCompNet {N M : Nat} (base : Nat) (net : CompNet M) (inWires : Fin M → MonoWire N) :
    List (MonoGate N) × (Fin M → MonoWire N) :=
  match net with
  | [] => ([], inWires)
  | (i, j) :: rest =>
      let gOr : MonoGate N := .or (inWires i) (inWires j)
      let gAnd : MonoGate N := .and (inWires i) (inWires j)
      let wOr : MonoWire N := .gate base
      let wAnd : MonoWire N := .gate (base + 1)
      let nextWires : Fin M → MonoWire N := fun k =>
        if k = i then wOr else if k = j then wAnd else inWires k
      let (gsRest, outWires) := compileCompNet (base + 2) rest nextWires
      (gOr :: gAnd :: gsRest, outWires)

/-- Exact specification of `compileCompNet`: emits `2 * net.length` valid monotone gates and maps
the evaluated wire values identically to `evalCompNet net`. -/
theorem compileCompNet_spec {N M : Nat} (net : CompNet M) (gs₀ : List (MonoGate N))
    (inWires : Fin M → MonoWire N) (hvalid : ∀ k : Fin M, (inWires k).valid gs₀.length = true) :
    let res := compileCompNet gs₀.length net inWires
    res.1.length = 2 * net.length ∧
    (∀ k : Fin M, (res.2 k).valid (gs₀.length + res.1.length) = true) ∧
    (∀ (idx : Nat) (hidx : idx < res.1.length),
      res.1[idx].valid (gs₀.length + idx) = true) ∧
    (∀ (z : Assignment N) (k : Fin M),
      (res.2 k).eval z (evalMonoGates z (gs₀ ++ res.1) []) =
        evalCompNet net (fun j => (inWires j).eval z (evalMonoGates z gs₀ [])) k) := by
  induction net generalizing gs₀ inWires with
  | nil =>
      refine ⟨rfl, ?_, ?_, fun z k => by simp [compileCompNet, evalCompNet]⟩
      · intro k; simpa [compileCompNet] using hvalid k
      · intro _ hidx; simp [compileCompNet] at hidx
  | cons c rest ih =>
      rcases c with ⟨i, j⟩
      let gOr : MonoGate N := .or (inWires i) (inWires j)
      let gAnd : MonoGate N := .and (inWires i) (inWires j)
      let gs₁ := gs₀ ++ [gOr, gAnd]
      have hlen₁ : gs₁.length = gs₀.length + 2 := by simp [gs₁]
      let nextWires : Fin M → MonoWire N := fun k =>
        if k = i then .gate gs₀.length
        else if k = j then .gate (gs₀.length + 1)
        else inWires k
      have hvalid₁ : ∀ k : Fin M, (nextWires k).valid gs₁.length = true := by
        intro k
        dsimp [nextWires]
        split_ifs
        · simp [MonoWire.valid, hlen₁]
        · simp [MonoWire.valid, hlen₁]
        · exact MonoWire.valid_mono (by omega) (hvalid k)
      have hrec := ih gs₁ nextWires hvalid₁
      rw [hlen₁] at hrec
      set gsRest := (compileCompNet (gs₀.length + 2) rest nextWires).1
      set outRest := (compileCompNet (gs₀.length + 2) rest nextWires).2
      let gsNew := gOr :: gAnd :: gsRest
      change gsNew.length = 2 * (rest.length + 1) ∧
        (∀ k : Fin M, (outRest k).valid (gs₀.length + gsNew.length) = true) ∧
        (∀ (idx : Nat) (_hidx : idx < gsNew.length), gsNew[idx].valid (gs₀.length + idx) = true) ∧
        (∀ (z : Assignment N) (k : Fin M),
          (outRest k).eval z (evalMonoGates z (gs₀ ++ gsNew) []) =
          evalCompNet ((i, j) :: rest)
            (fun y => (inWires y).eval z (evalMonoGates z gs₀ [])) k)
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [gsNew, gsRest] at *; simp only [List.length_cons]
        have h1 := hrec.1; omega
      · intro k
        dsimp only [gsNew]
        rw [List.length_cons, List.length_cons]
        have heq : gs₀.length + (gsRest.length + 1 + 1) = gs₀.length + 2 + gsRest.length := by
          omega
        rw [heq]
        exact hrec.2.1 k
      · intro idx hidx
        cases idx with
        | zero =>
            simp only [gsNew, List.getElem_cons_zero]
            exact Bool.and_eq_true_iff.mpr ⟨hvalid i, hvalid j⟩
        | succ idx' =>
            cases idx' with
            | zero =>
                simp only [gsNew, List.getElem_cons_succ, List.getElem_cons_zero]
                exact Bool.and_eq_true_iff.mpr
                  ⟨MonoWire.valid_mono (by omega : gs₀.length ≤ gs₀.length + 1) (hvalid i),
                   MonoWire.valid_mono (by omega : gs₀.length ≤ gs₀.length + 1) (hvalid j)⟩
            | succ idx'' =>
                simp only [gsNew, List.getElem_cons_succ]
                simp only [gsNew, gsRest, List.length_cons] at hidx
                have hlt : idx'' < (compileCompNet (gs₀.length + 2) rest nextWires).1.length := by
                  omega
                have hgate := hrec.2.2.1 idx'' hlt
                dsimp only [gsRest]
                simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hgate
      · intro z k
        have hstep_eval :
            (fun x : Fin M => (nextWires x).eval z (evalMonoGates z gs₁ [])) =
            applyComp i j (fun x : Fin M => (inWires x).eval z (evalMonoGates z gs₀ [])) := by
          funext x
          have hgs₁ : gs₁ = (gs₀ ++ [gOr]) ++ [gAnd] := by simp [gs₁, List.append_assoc]
          have hor_val : (evalMonoGates z gs₁ []).getD gs₀.length false =
              ((inWires i).eval z (evalMonoGates z gs₀ []) ||
                (inWires j).eval z (evalMonoGates z gs₀ [])) := by
            have hv0 : (MonoWire.gate gs₀.length : MonoWire N).valid (gs₀ ++ [gOr]).length = true := by
              simp [MonoWire.valid]
            have hpres := MonoWire.eval_append z (gs₀ ++ [gOr]) [gAnd] hv0
            rw [← hgs₁] at hpres
            change (MonoWire.gate gs₀.length : MonoWire N).eval z (evalMonoGates z gs₁ []) = _
            rw [hpres]
            simpa [MonoWire.eval, gOr, MonoGate.eval] using evalMonoGates_snoc_getD z gs₀ gOr
          have hand_val : (evalMonoGates z gs₁ []).getD (gs₀.length + 1) false =
              ((inWires i).eval z (evalMonoGates z gs₀ []) &&
                (inWires j).eval z (evalMonoGates z gs₀ [])) := by
            rw [hgs₁]
            have hlen_pre : (gs₀ ++ [gOr]).length = gs₀.length + 1 := by simp
            rw [← hlen_pre, evalMonoGates_snoc_getD]
            simp only [gAnd, MonoGate.eval]
            rw [MonoWire.eval_append z gs₀ [gOr] (hvalid i),
              MonoWire.eval_append z gs₀ [gOr] (hvalid j)]
          dsimp only [nextWires, applyComp]
          by_cases hxi : x = i
          · subst hxi
            simp only [↓reduceIte, MonoWire.eval]
            exact hor_val
          · by_cases hxj : x = j
            · subst hxj
              simp only [hxi, ↓reduceIte, MonoWire.eval]
              exact hand_val
            · simp only [hxi, hxj, ↓reduceIte]
              exact MonoWire.eval_append z gs₀ [gOr, gAnd] (hvalid x)
        have happ : gs₀ ++ (gOr :: gAnd :: (compileCompNet (gs₀.length + 2) rest nextWires).1) =
            gs₁ ++ (compileCompNet (gs₀.length + 2) rest nextWires).1 := by
          simp [gs₁, List.append_assoc]
        rw [happ]
        have hfinal := hrec.2.2.2 z k
        rw [hstep_eval] at hfinal
        simpa [evalCompNet, List.foldl_cons] using hfinal

/-- Power-of-two ceiling `M = 2 ^ Nat.clog 2 m` satisfies `m ≤ M < 2 * m` whenever `1 ≤ m`. -/
theorem clog_two_bounds {m : Nat} (hm : 1 ≤ m) :
    m ≤ 2 ^ Nat.clog 2 m ∧ 2 ^ Nat.clog 2 m < 2 * m := by
  constructor
  · exact Nat.le_pow_clog (by norm_num) m
  · cases hr : Nat.clog 2 m with
    | zero => simp; omega
    | succ k =>
        have hlt : 2 ^ k < m := by
          by_contra hge
          have hle : m ≤ 2 ^ k := Nat.le_of_not_lt hge
          have hclog : Nat.clog 2 m ≤ k := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
          omega
        rw [pow_succ]
        omega

/-- **Padded Monotone Threshold Gate (`paddedThresholdStage`):**
Given arbitrary wire width `m ≥ 1`, threshold `1 ≤ T ≤ m`, and `m` input wires valid at `base`,
pads `inWires` to `M = 2 ^ Nat.clog 2 m` wires using `M - m` dummy `.const false` wires, appends
the compiled descending Batcher bitonic sorting network `bitonicSortDesc (Nat.clog 2 m)`, and
returns `(emittedGates, outputWire)` tapping sorted wire `T - 1`. -/
def paddedThresholdStage {N : Nat} (base m T : Nat) (hm : 1 ≤ m) (hTm : T ≤ m)
    (inWires : Fin m → MonoWire N) : List (MonoGate N) × MonoWire N :=
  let r := Nat.clog 2 m
  let padWires : Fin (2 ^ r) → MonoWire N := fun k =>
    if hk : k.val < m then inWires ⟨k.val, hk⟩ else .const false
  let (gs, outWires) := compileCompNet base (bitonicSortDesc r) padWires
  have hT_lt : T - 1 < 2 ^ r := by
    have hle : m ≤ 2 ^ r := Nat.le_pow_clog (by norm_num) m
    omega
  (gs, outWires ⟨T - 1, hT_lt⟩)

/-- Exact gate count, well-formedness, and threshold semantics of `paddedThresholdStage`. -/
theorem paddedThresholdStage_spec {N : Nat} (gs₀ : List (MonoGate N)) {m T : Nat}
    (hm : 1 ≤ m) (hT1 : 1 ≤ T) (hTm : T ≤ m)
    (inWires : Fin m → MonoWire N) (hvalid : ∀ i : Fin m, (inWires i).valid gs₀.length = true) :
    let r := Nat.clog 2 m
    let res := paddedThresholdStage gs₀.length m T hm hTm inWires
    res.1.length = 2 ^ r * r * (r + 1) / 2 ∧
    res.2.valid (gs₀.length + res.1.length) = true ∧
    (∀ (idx : Nat) (hidx : idx < res.1.length),
      res.1[idx].valid (gs₀.length + idx) = true) ∧
    (∀ z : Assignment N,
      res.2.eval z (evalMonoGates z (gs₀ ++ res.1) []) = true ↔
        T ≤ (Finset.univ.filter fun i : Fin m =>
          (inWires i).eval z (evalMonoGates z gs₀ []) = true).card) := by
  intro r res
  let padWires : Fin (2 ^ r) → MonoWire N := fun k =>
    if hk : k.val < m then inWires ⟨k.val, hk⟩ else .const false
  have hpad_valid : ∀ k : Fin (2 ^ r), (padWires k).valid gs₀.length = true := by
    intro k
    dsimp [padWires]
    split_ifs with hk
    · exact hvalid ⟨k.val, hk⟩
    · rfl
  have hcomp := compileCompNet_spec (bitonicSortDesc r) gs₀ padWires hpad_valid
  have hT_lt : T - 1 < 2 ^ r := by
    have hle : m ≤ 2 ^ r := Nat.le_pow_clog (by norm_num) m
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (compileCompNet gs₀.length (bitonicSortDesc r) padWires).1.length = _
    rw [hcomp.1, bitonicSortDesc_length r]
  · exact hcomp.2.1 ⟨T - 1, hT_lt⟩
  · exact hcomp.2.2.1
  · intro z
    change ((compileCompNet gs₀.length (bitonicSortDesc r) padWires).2 ⟨T - 1, hT_lt⟩).eval z
        (evalMonoGates z (gs₀ ++ (compileCompNet gs₀.length (bitonicSortDesc r) padWires).1) []) =
        true ↔ _
    rw [hcomp.2.2.2 z ⟨T - 1, hT_lt⟩]
    let v : Fin (2 ^ r) → Bool := fun j => (padWires j).eval z (evalMonoGates z gs₀ [])
    have hsorted : IsSortedDesc (evalCompNet (bitonicSortDesc r) v) :=
      bitonicSortDesc_isSortedDesc r v
    rw [isSortedDesc_iff_countTrue hsorted ⟨T - 1, hT_lt⟩]
    rw [countTrue_evalCompNet (bitonicSortDesc_distinct r) v]
    have hcnt_eq : countTrue v = (Finset.univ.filter fun i : Fin m =>
        (inWires i).eval z (evalMonoGates z gs₀ []) = true).card := by
      unfold countTrue
      refine Finset.card_bij (fun k hk =>
        ⟨k.val, by
          have hv := (Finset.mem_filter.mp hk).2
          by_contra hge
          simp [v, padWires, hge, MonoWire.eval] at hv⟩) ?_ ?_ ?_
      · intro k hk
        have hv := (Finset.mem_filter.mp hk).2
        have hlt : k.val < m := by
          by_contra hge
          simp [v, padWires, hge, MonoWire.eval] at hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [v, padWires, hlt] using hv
      · intro k₁ _ k₂ _ heq
        exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro i hi
        have hmi : i.val < 2 ^ r := lt_of_lt_of_le i.isLt (clog_two_bounds hm).1
        have hiv := (Finset.mem_filter.mp hi).2
        refine ⟨⟨i.val, hmi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
        simpa [v, padWires, i.isLt] using hiv
    rw [hcnt_eq]
    dsimp only
    omega

/-- Standalone padded monotone threshold circuit on `m` direct input wires `Fin m` computing
`T ≤ #{i : Fin m | z i = true}` in `2 ^ r * r * (r + 1) / 2` gates (`r = Nat.clog 2 m`). -/
def paddedThresholdCircuit (m T : Nat) (hm : 1 ≤ m) (hTm : T ≤ m) : MonotoneCircuit m :=
  let (gs, out) := paddedThresholdStage 0 m T hm hTm (fun i => .var i)
  ⟨gs, out⟩

/-- Concrete exact-size and non-power-of-two padding witnesses (`m = 5, 6, 8` all pad to `M = 8`
and use exactly `48` monotone gates). -/
theorem paddedThresholdCircuit_concrete_witnesses :
    (paddedThresholdCircuit 8 4 (by omega) (by omega)).size = 48 ∧
    (paddedThresholdCircuit 5 3 (by omega) (by omega)).size = 48 ∧
    (paddedThresholdCircuit 6 3 (by omega) (by omega)).size = 48 := by
  have h8 := (paddedThresholdStage_spec (N := 8) [] (m := 8) (T := 4)
    (by omega) (by omega) (by omega) (fun i => .var i) (fun _ => rfl)).1
  have h5 := (paddedThresholdStage_spec (N := 5) [] (m := 5) (T := 3)
    (by omega) (by omega) (by omega) (fun i => .var i) (fun _ => rfl)).1
  have h6 := (paddedThresholdStage_spec (N := 6) [] (m := 6) (T := 3)
    (by omega) (by omega) (by omega) (fun i => .var i) (fun _ => rfl)).1
  simp only [List.length_nil] at h8 h5 h6
  have hc8 : Nat.clog 2 8 = 3 := by decide
  have hc5 : Nat.clog 2 5 = 3 := by decide
  have hc6 : Nat.clog 2 6 = 3 := by decide
  refine ⟨?_, ?_, ?_⟩
  · change (paddedThresholdStage 0 8 4 (by omega) (by omega) (fun i => .var i)).1.length = 48
    rw [h8, hc8]; norm_num
  · change (paddedThresholdStage 0 5 3 (by omega) (by omega) (fun i => .var i)).1.length = 48
    rw [h5, hc5]; norm_num
  · change (paddedThresholdStage 0 6 3 (by omega) (by omega) (fun i => .var i)).1.length = 48
    rw [h6, hc6]; norm_num

/-! ## Section 2: Section 4 Errata Refutations & Repaired Hit-Rate Lower Bound -/

/-- **Refutation of BM '25 Lemma 30 Equality:**
At `n = 6, β = 4, A = {0, 1}` (`ℓ = 2`), the exact hit probability on `T_β^+` is `2 / 5`, which
is strictly less than the printed `(β / n) ^ ℓ = (4 / 6) ^ 2 = 4 / 9`. -/
theorem bm25_lemma30_equality_refutation :
    let A : Finset (Fin 6) := {0, 1}
    randomCliqueProb 6 4 (fun G => cliqueIndicator A G = true) = 2 / 5 ∧
    randomCliqueProb 6 4 (fun G => cliqueIndicator A G = true) < ((4 : ℝ) / 6) ^ 2 := by
  intro A
  have hcard : A.card = 2 := by decide
  have heq := bm25_lemma22_randomCliqueProb_cliqueIndicator_eq (n := 6) (β := 4) (by omega)
    (A := A) (by omega)
  rw [hcard] at heq
  have hval : (((4).choose 2 : Nat) : ℝ) / (((6).choose 2 : Nat) : ℝ) = 2 / 5 := by
    norm_num [Nat.choose]
  rw [hval] at heq
  exact ⟨heq, by rw [heq]; norm_num⟩

/-- Hit count `hits(A, G) = #{i : Fin m | K_{A i} ⊆ G}` for a tuple of `ℓ`-vertex subsets. -/
def tupleHitCount {n ℓ m : Nat} (A : Fin m → { S : Finset (Fin n) // S.card = ℓ })
    (G : UGraph n) : Nat :=
  (Finset.univ.filter fun i : Fin m => cliqueIndicator (A i).1 G = true).card

/-- Markov's inequality on `randomCliqueProb n β` for any `Nat`-valued random variable `f`. -/
private theorem randomCliqueProb_markov {n β : Nat} (hβn : β ≤ n) (f : UGraph n → Nat)
    {τ : ℝ} (hτ : 0 < τ) :
    randomCliqueProb n β (fun G => τ ≤ (f G : ℝ)) ≤
      (∑ S ∈ kSubsets n β, (f (cliqueGraph S) : ℝ)) / ((n.choose β : ℝ) * τ) := by
  classical
  unfold randomCliqueProb
  dsimp only
  have hpos_ch : (0 : ℝ) < (n.choose β : ℝ) := by exact_mod_cast Nat.choose_pos hβn
  have hsum : τ * ((@Finset.filter _ (fun S => τ ≤ (f (cliqueGraph S) : ℝ))
      (Classical.decPred _) (kSubsets n β)).card : ℝ) ≤
      ∑ S ∈ kSubsets n β, (f (cliqueGraph S) : ℝ) := by
    calc τ * ((@Finset.filter _ (fun S => τ ≤ (f (cliqueGraph S) : ℝ))
            (Classical.decPred _) (kSubsets n β)).card : ℝ)
        = ∑ _S ∈ (@Finset.filter _ (fun S => τ ≤ (f (cliqueGraph S) : ℝ))
            (Classical.decPred _) (kSubsets n β)), τ := by
          simp [mul_comm]
      _ ≤ ∑ S ∈ (@Finset.filter _ (fun S => τ ≤ (f (cliqueGraph S) : ℝ))
            (Classical.decPred _) (kSubsets n β)), (f (cliqueGraph S) : ℝ) := by
          refine Finset.sum_le_sum fun S hS => ?_
          rw [Finset.mem_filter] at hS
          exact hS.2
      _ ≤ ∑ S ∈ kSubsets n β, (f (cliqueGraph S) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Nat.cast_nonneg _)
  rw [div_le_div_iff₀ hpos_ch (mul_pos hpos_ch hτ)]
  nlinarith

/-- **Refutation of BM '25 Section 4 Inverted Threshold (`τ = 9 m (β / n) ^ ℓ`):**
For every `1 ≤ n`, `1 ≤ β ≤ n`, `2 ≤ ℓ`, `1 ≤ m`, every tuple `A` of `m` subsets of size `ℓ`, and
every threshold `τ ≥ 9 * m * (β / n) ^ ℓ`, the acceptance probability of `{G | τ ≤ hits(A, G)}`
under `T_β^+` is at most `1 / 9` (strictly below `2 / 3`), so the printed threshold rejects `T_β^+`
with probability at least `8 / 9`. -/
theorem bm25_lemma30_inverted_threshold_refutation {n β ℓ m : Nat} (hn : 1 ≤ n) (hβ1 : 1 ≤ β)
    (hβn : β ≤ n) (hℓ : 2 ≤ ℓ) (hm : 1 ≤ m)
    (A : Fin m → { S : Finset (Fin n) // S.card = ℓ })
    {τ : ℝ} (hτ : 9 * (m : ℝ) * ((β : ℝ) / (n : ℝ)) ^ ℓ ≤ τ) :
    randomCliqueProb n β (fun G => τ ≤ (tupleHitCount A G : ℝ)) ≤ 1 / 9 := by
  have hpos_ch : (0 : ℝ) < (n.choose β : ℝ) := by exact_mod_cast Nat.choose_pos hβn
  have hpos_base : (0 : ℝ) < (m : ℝ) * ((β : ℝ) / (n : ℝ)) ^ ℓ := by positivity
  have hτ_pos : 0 < τ := by linarith
  have hexp : (∑ S ∈ kSubsets n β, (tupleHitCount A (cliqueGraph S) : ℝ)) / (n.choose β : ℝ) ≤
      (m : ℝ) * ((β : ℝ) / (n : ℝ)) ^ ℓ := by
    have hswap : (∑ S ∈ kSubsets n β, (tupleHitCount A (cliqueGraph S) : ℝ)) =
        ∑ i : Fin m, ((@Finset.filter _ (fun S => cliqueIndicator (A i).1 (cliqueGraph S) = true)
          (Classical.decPred _) (kSubsets n β)).card : ℝ) := by
      have hterm : ∀ S ∈ kSubsets n β, (tupleHitCount A (cliqueGraph S) : ℝ) =
          ∑ i : Fin m, if cliqueIndicator (A i).1 (cliqueGraph S) = true then (1 : ℝ) else 0 := by
        intro S _
        simp [tupleHitCount, Finset.sum_boole]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      classical
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      refine Finset.card_bij (fun S _ => S)
        (fun S hS => by simp only [Finset.mem_filter] at hS ⊢; exact hS)
        (fun _ _ _ _ h => h)
        (fun S hS => ⟨S, by simp only [Finset.mem_filter] at hS ⊢; exact hS, rfl⟩)
    rw [hswap, Finset.sum_div]
    calc ∑ i : Fin m,
          (((@Finset.filter _ (fun S => cliqueIndicator (A i).1 (cliqueGraph S) = true)
            (Classical.decPred _) (kSubsets n β)).card : ℝ) / (n.choose β : ℝ))
        = ∑ i : Fin m, randomCliqueProb n β (fun G => cliqueIndicator (A i).1 G = true) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold randomCliqueProb; rfl
      _ ≤ ∑ _i : Fin m, ((β : ℝ) / (n : ℝ)) ^ ℓ := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h := bm25_lemma22_randomCliqueProb_cliqueIndicator_le hn hβn
            (A := (A i).1) (by rw [(A i).2]; exact hℓ)
          rwa [(A i).2] at h
      _ = (m : ℝ) * ((β : ℝ) / (n : ℝ)) ^ ℓ := by simp
  have hmk := randomCliqueProb_markov hβn (tupleHitCount A) hτ_pos
  have hdiv : (∑ S ∈ kSubsets n β, (tupleHitCount A (cliqueGraph S) : ℝ)) /
        ((n.choose β : ℝ) * τ) =
      ((∑ S ∈ kSubsets n β, (tupleHitCount A (cliqueGraph S) : ℝ)) / (n.choose β : ℝ)) / τ := by
    rw [div_div]
  rw [hdiv] at hmk
  calc randomCliqueProb n β (fun G => τ ≤ (tupleHitCount A G : ℝ))
      ≤ ((∑ S ∈ kSubsets n β, (tupleHitCount A (cliqueGraph S) : ℝ)) / (n.choose β : ℝ)) / τ := hmk
    _ ≤ ((m : ℝ) * ((β : ℝ) / (n : ℝ)) ^ ℓ) / τ :=
        div_le_div_of_nonneg_right hexp (le_of_lt hτ_pos)
    _ ≤ ((m : ℝ) * ((β : ℝ) / (n : ℝ)) ^ ℓ) / (9 * (m : ℝ) * ((β : ℝ) / (n : ℝ)) ^ ℓ) :=
        div_le_div_of_nonneg_left (le_of_lt hpos_base) (by positivity) hτ
    _ = 1 / 9 := by field_simp [ne_of_gt hpos_base]

/-- Exact binomial-ratio upper bound: for `1 ≤ n` and `β ≤ n`,
`(β.choose ℓ : ℝ) / (n.choose ℓ : ℝ) ≤ (β / n) ^ ℓ`. -/
theorem choose_ratio_le_pow {n β : Nat} (hn : 1 ≤ n) (hβn : β ≤ n) (ℓ : Nat) :
    (β.choose ℓ : ℝ) / (n.choose ℓ : ℝ) ≤ ((β : ℝ) / (n : ℝ)) ^ ℓ := by
  by_cases hℓn : ℓ ≤ n
  · have hpos_ch : (0 : ℝ) < (n.choose ℓ : ℝ) := by exact_mod_cast Nat.choose_pos hℓn
    have hpos_n : (0 : ℝ) < (n : ℝ) ^ ℓ := by positivity
    rw [div_pow, div_le_div_iff₀ hpos_ch hpos_n]
    have hfac_pos : (0 : ℝ) < (ℓ.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos ℓ
    have hdesc : (β.descFactorial ℓ : ℝ) * (n : ℝ) ^ ℓ ≤
        (n.descFactorial ℓ : ℝ) * (β : ℝ) ^ ℓ := by
      exact_mod_cast descFactorial_mul_pow_le hβn ℓ
    have hβ_eq : (β.descFactorial ℓ : ℝ) = (ℓ.factorial : ℝ) * (β.choose ℓ : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose β ℓ
    have hn_eq : (n.descFactorial ℓ : ℝ) = (ℓ.factorial : ℝ) * (n.choose ℓ : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n ℓ
    rw [hβ_eq, hn_eq] at hdesc
    nlinarith
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hℓn), Nat.cast_zero, div_zero]
    positivity

/-- **Exact Refutation of BM '25 Section 4 Printed Half-Exponent (`O(n^{δ² α / 2})`):**
At `n = 65536 = 2 ^ 16`, `α = 33`, `δ = 1 / 4`, `β = 4096 = 2 ^ 12`:
1. `erNegParam 65536 33 = 1 / 2` and `(65536 : ℝ) ^ (1 - 1 / 4 : ℝ) = 4096`.
2. At the printed choice `ℓ = 4 = δ (α - 1) / 2`, `q = C(4096, 4) / C(65536, 4)` satisfies
   `1000 * q < (1 / 2) ^ C(4, 2) = 1 / 64` (failing `q ≥ 5 * p_neg` by over `1000×`).
3. For every `ℓ ∈ [1, 8]`, `C(4096, ℓ) / C(65536, ℓ) < (1 / 2) ^ C(ℓ, 2)`.
4. For every `ℓ ∈ [9, 4096]`, `1 / q ≥ 2 ^ 36 > (65536 : ℝ) ^ ((1 / 4 : ℝ) ^ 2 * 33 / 2)`
   (exceeding the printed `n ^ (δ² α / 2) = 2 ^ 16.5` by over `2 ^ 19`). -/
theorem bm25_thm4_printed_half_exponent_refutation :
    erNegParam 65536 33 = 1 / 2 ∧
    (65536 : ℝ) ^ (1 - (1 / 4 : ℝ)) = 4096 ∧
    1000 * (((4096).choose 4 : ℝ) / ((65536).choose 4 : ℝ)) < (1 / 2 : ℝ) ^ ((4).choose 2) ∧
    (∀ ℓ ∈ Finset.Icc 1 8,
      ((4096).choose ℓ : ℝ) / ((65536).choose ℓ : ℝ) < (1 / 2 : ℝ) ^ (ℓ.choose 2)) ∧
    (∀ ℓ ∈ Finset.Icc 9 4096,
      (65536 : ℝ) ^ (((1 / 4 : ℝ) ^ 2 * 33) / 2) <
        1 / (((4096).choose ℓ : ℝ) / ((65536).choose ℓ : ℝ))) := by
  have hp : erNegParam 65536 33 = 1 / 2 := by
    simpa using erNegParam_two_pow_eq_half (m := 16) (by omega)
  have hβ_eq : (65536 : ℝ) ^ (1 - (1 / 4 : ℝ)) = 4096 := by
    have h65 : (65536 : ℝ) = (2 : ℝ) ^ (16 : ℝ) := by norm_num
    rw [h65, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hq_le : ∀ ℓ : Nat, ((4096).choose ℓ : ℝ) / ((65536).choose ℓ : ℝ) ≤ (1 / 16 : ℝ) ^ ℓ := by
    intro ℓ
    have h := choose_ratio_le_pow (n := 65536) (β := 4096) (by omega) (by omega) ℓ
    have hr : ((4096 : Nat) : ℝ) / ((65536 : Nat) : ℝ) = 1 / 16 := by norm_num
    rwa [hr] at h
  have hℓ4 : 1000 * (((4096).choose 4 : ℝ) / ((65536).choose 4 : ℝ)) <
      (1 / 2 : ℝ) ^ ((4).choose 2) := by
    have h1 := hq_le 4
    have hc42 : (4).choose 2 = 6 := by decide
    have hnum : (1000 : ℝ) * (1 / 16 : ℝ) ^ 4 < (1 / 2 : ℝ) ^ 6 := by norm_num
    rw [hc42]
    linarith
  have hℓ18 : ∀ ℓ ∈ Finset.Icc 1 8,
      ((4096).choose ℓ : ℝ) / ((65536).choose ℓ : ℝ) < (1 / 2 : ℝ) ^ (ℓ.choose 2) := by
    intro ℓ hℓ
    have h1 := hq_le ℓ
    have hlt_exp : ℓ.choose 2 < 4 * ℓ := by
      rcases Finset.mem_Icc.mp hℓ with ⟨h1', h8'⟩
      interval_cases ℓ <;> decide
    have hpow_lt : (1 / 16 : ℝ) ^ ℓ < (1 / 2 : ℝ) ^ (ℓ.choose 2) := by
      have hrew : (1 / 16 : ℝ) ^ ℓ = (1 / 2 : ℝ) ^ (4 * ℓ) := by
        rw [pow_mul]; norm_num
      rw [hrew]
      exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hlt_exp
    exact lt_of_le_of_lt h1 hpow_lt
  have hℓ9 : ∀ ℓ ∈ Finset.Icc 9 4096,
      (65536 : ℝ) ^ (((1 / 4 : ℝ) ^ 2 * 33) / 2) <
        1 / (((4096).choose ℓ : ℝ) / ((65536).choose ℓ : ℝ)) := by
    intro ℓ hℓ
    rcases Finset.mem_Icc.mp hℓ with ⟨h9, h4096⟩
    have hq_pos : 0 < ((4096).choose ℓ : ℝ) / ((65536).choose ℓ : ℝ) := by
      have h1 : 0 < (4096).choose ℓ := Nat.choose_pos h4096
      have h2 : 0 < (65536).choose ℓ := Nat.choose_pos (by omega)
      positivity
    have hq_ub : ((4096).choose ℓ : ℝ) / ((65536).choose ℓ : ℝ) ≤ (1 / 16 : ℝ) ^ 9 := by
      exact le_trans (hq_le ℓ) (pow_le_pow_of_le_one (by norm_num) (by norm_num) h9)
    have hinv_lb : (16 : ℝ) ^ 9 ≤ 1 / (((4096).choose ℓ : ℝ) / ((65536).choose ℓ : ℝ)) := by
      have hrew : (16 : ℝ) ^ 9 = 1 / ((1 / 16 : ℝ) ^ 9) := by norm_num
      rw [hrew]
      exact one_div_le_one_div_of_le hq_pos hq_ub
    have hprinted_ub : (65536 : ℝ) ^ (((1 / 4 : ℝ) ^ 2 * 33) / 2) < (16 : ℝ) ^ 9 := by
      have h65 : (65536 : ℝ) = (2 : ℝ) ^ (16 : ℝ) := by norm_num
      rw [h65, ← Real.rpow_mul (by norm_num)]
      have hle : (2 : ℝ) ^ (16 * (((1 / 4 : ℝ) ^ 2 * 33) / 2)) ≤ (2 : ℝ) ^ (17 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h17 : (2 : ℝ) ^ (17 : ℝ) < (16 : ℝ) ^ 9 := by norm_num
      exact lt_of_le_of_lt hle h17
    exact lt_of_lt_of_le hprinted_ub hinv_lb
  exact ⟨hp, hβ_eq, hℓ4, hℓ18, hℓ9⟩

/-- Elementary descending-factorial lower bound: whenever `2 * j ≤ β`,
`β ^ j * n.descFactorial j ≤ (2 * n) ^ j * β.descFactorial j`. -/
private theorem pow_mul_descFactorial_le {n β : Nat} (j : Nat) (h2j : 2 * j ≤ β) :
    β ^ j * n.descFactorial j ≤ (2 * n) ^ j * β.descFactorial j := by
  induction j with
  | zero => simp
  | succ m ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      have hstep : β * (n - m) ≤ (2 * n) * (β - m) := by
        have h1 : n - m ≤ n := Nat.sub_le n m
        have h2 : β ≤ 2 * (β - m) := by omega
        calc β * (n - m) ≤ (2 * (β - m)) * n := Nat.mul_le_mul h2 h1
          _ = (2 * n) * (β - m) := by ring
      calc β ^ m * β * ((n - m) * n.descFactorial m)
          = (β * (n - m)) * (β ^ m * n.descFactorial m) := by ring
        _ ≤ ((2 * n) * (β - m)) * ((2 * n) ^ m * β.descFactorial m) :=
            Nat.mul_le_mul hstep (ih (by omega))
        _ = (2 * n) ^ m * (2 * n) * ((β - m) * β.descFactorial m) := by ring

/-- **Repaired Positive Hit-Rate Lower Bound:**
Whenever `1 ≤ n`, `β ≤ n`, and `2 * ℓ ≤ β`,
`((β : ℝ) / (2 * (n : ℝ))) ^ ℓ ≤ (β.choose ℓ : ℝ) / (n.choose ℓ : ℝ)`. -/
theorem choose_ratio_ge_half_pow {n β ℓ : Nat} (hn : 1 ≤ n) (hβn : β ≤ n) (h2ℓ : 2 * ℓ ≤ β) :
    ((β : ℝ) / (2 * (n : ℝ))) ^ ℓ ≤ (β.choose ℓ : ℝ) / (n.choose ℓ : ℝ) := by
  have hℓn : ℓ ≤ n := by omega
  have hpos_ch : (0 : ℝ) < (n.choose ℓ : ℝ) := by exact_mod_cast Nat.choose_pos hℓn
  have hpos_2n : (0 : ℝ) < (2 * (n : ℝ)) ^ ℓ := by positivity
  rw [div_pow, div_le_div_iff₀ hpos_2n hpos_ch]
  have hfac_pos : (0 : ℝ) < (ℓ.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos ℓ
  have hdesc : (β : ℝ) ^ ℓ * (n.descFactorial ℓ : ℝ) ≤
      (2 * (n : ℝ)) ^ ℓ * (β.descFactorial ℓ : ℝ) := by
    have hnat := pow_mul_descFactorial_le (n := n) ℓ h2ℓ
    have hcast : ((β ^ ℓ * n.descFactorial ℓ : Nat) : ℝ) ≤
        (((2 * n) ^ ℓ * β.descFactorial ℓ : Nat) : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_mul, Nat.cast_pow] using hcast
  have hβ_eq : (β.descFactorial ℓ : ℝ) = (ℓ.factorial : ℝ) * (β.choose ℓ : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose β ℓ
  have hn_eq : (n.descFactorial ℓ : ℝ) = (ℓ.factorial : ℝ) * (n.choose ℓ : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n ℓ
  rw [hβ_eq, hn_eq] at hdesc
  nlinarith

/-! ## Section 3: Deterministic Clique-Threshold Circuits, Markov + Chebyshev + Yao, & Theorem 4 -/

/-- Canonical list of edge input wires `.var (edgeVar n u v)` for all undirected edges `{u, v}`
with `u < v` and `u, v ∈ S`. -/
def cliqueEdgeWires {n : Nat} (S : Finset (Fin n)) : List (MonoWire (n * n)) :=
  (List.finRange n).flatMap fun u =>
    (List.finRange n).filterMap fun v =>
      if u < v ∧ u ∈ S ∧ v ∈ S then some (.var (edgeVar n u v)) else none

/-- Length of `cliqueEdgeWires S` equals `(cliqueEdges S).card = S.card.choose 2`. -/
private theorem cliqueEdgeWires_length {n : Nat} (S : Finset (Fin n)) :
    (cliqueEdgeWires S).length = S.card.choose 2 := by
  rw [← card_cliqueEdges S]
  -- Count pairs `(u, v)` with `u < v ∧ u ∈ S ∧ v ∈ S`.
  have hflat : (cliqueEdgeWires S).length =
      ∑ u : Fin n, ((Finset.univ.filter fun v : Fin n => u < v ∧ u ∈ S ∧ v ∈ S).card) := by
    unfold cliqueEdgeWires
    rw [List.length_flatMap, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hfm_gen : ∀ l : List (Fin n),
        (l.filterMap fun v =>
          if u < v ∧ u ∈ S ∧ v ∈ S then some (MonoWire.var (edgeVar n u v)) else none).length =
        (l.filter fun v => decide (u < v ∧ u ∈ S ∧ v ∈ S)).length := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
          rw [List.filterMap_cons, List.filter_cons]
          by_cases h : u < a ∧ u ∈ S ∧ a ∈ S
          · simp only [ite_eq_left_iff.mpr (fun hna => absurd h hna),
              decide_eq_true h, ↓reduceIte, List.length_cons, ih]
          · simp only [ite_eq_right_iff.mpr (fun ha => absurd ha h),
              decide_eq_false h, ih]
            rfl
    rw [hfm_gen (List.finRange n)]
    have hnd : (List.finRange n).Nodup := List.nodup_finRange n
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1
    ext v
    simp
  rw [hflat]
  have hbij : (cliqueEdges S).card =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S).card := by
    refine Finset.card_bij (fun e _ => e.val) ?_ ?_ ?_
    · intro e he
      have hmem := (mem_cliqueEdges S e).mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.property, hmem.1, hmem.2⟩
    · intro e₁ _ e₂ _ heq; exact Subtype.ext heq
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hlt, h1, h2⟩
      exact ⟨⟨p, hlt⟩, (mem_cliqueEdges S ⟨p, hlt⟩).mpr ⟨h1, h2⟩, rfl⟩
  rw [hbij]
  have hprod : ((Finset.univ : Finset (Fin n × Fin n)).filter
      fun p => p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S).card =
      ∑ u : Fin n, (Finset.univ.filter fun v : Fin n => u < v ∧ u ∈ S ∧ v ∈ S).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.card_filter]
  exact hprod.symm

/-- Every wire in `cliqueEdgeWires S` is a `.var` wire (hence valid at any gate-index bound), and
all wires evaluate to `true` on `graphToAssign G` iff `cliqueIndicator S G = true`. -/
private theorem cliqueEdgeWires_spec {n : Nat} (S : Finset (Fin n)) (G : UGraph n) (vals : List Bool) :
    (∀ w ∈ cliqueEdgeWires S, w.valid 0 = true) ∧
    ((cliqueEdgeWires S).all (fun w => w.eval (graphToAssign G) vals) = true ↔
      cliqueIndicator S G = true) := by
  constructor
  · intro w hw
    simp only [cliqueEdgeWires, List.mem_flatMap, List.mem_filterMap] at hw
    rcases hw with ⟨u, _, v, _, hv⟩
    split_ifs at hv with h
    · cases hv; rfl
  · rw [List.all_eq_true, cliqueIndicator, decide_eq_true_eq, containsEdges]
    constructor
    · intro hall e he
      have hmem := (mem_cliqueEdges S e).mp he
      have hw : MonoWire.var (edgeVar n e.val.1 e.val.2) ∈ cliqueEdgeWires S := by
        simp only [cliqueEdgeWires, List.mem_flatMap, List.mem_filterMap]
        refine ⟨e.val.1, List.mem_finRange _, e.val.2, List.mem_finRange _, ?_⟩
        simp [e.property, hmem.1, hmem.2]
      have hev := hall _ hw
      have hne : e.val.1 ≠ e.val.2 := ne_of_lt e.property
      have hsrc : edgeSrc (edgeVar n e.val.1 e.val.2) = e.val.1 := edgeSrc_edgeVar e.val.1 e.val.2
      have hdst : edgeDst (edgeVar n e.val.1 e.val.2) = e.val.2 := edgeDst_edgeVar e.val.1 e.val.2
      simp only [MonoWire.eval, graphToAssign, hsrc, hdst, hne, ↓reduceDIte] at hev
      have hmk : mkUndirEdge e.val.1 e.val.2 hne = e := by
        unfold mkUndirEdge; simp [e.property]
      rwa [hmk] at hev
    · intro hG w hw
      simp only [cliqueEdgeWires, List.mem_flatMap, List.mem_filterMap] at hw
      rcases hw with ⟨u, _, v, _, hv⟩
      split_ifs at hv with h
      · cases hv
        have hne : u ≠ v := ne_of_lt h.1
        have hsrc : edgeSrc (edgeVar n u v) = u := edgeSrc_edgeVar u v
        have hdst : edgeDst (edgeVar n u v) = v := edgeDst_edgeVar u v
        simp only [MonoWire.eval, graphToAssign, hsrc, hdst, hne, ↓reduceDIte]
        have hmk : mkUndirEdge u v hne = ⟨(u, v), h.1⟩ := by
          unfold mkUndirEdge; simp [h.1]
        rw [hmk]
        exact hG ⟨(u, v), h.1⟩ ((mem_cliqueEdges S ⟨(u, v), h.1⟩).mpr ⟨h.2.1, h.2.2⟩)

/-- Emit a left-associated chain of binary `MonoGate.and` gates computing the conjunction of
`accWire` and `ws`, starting at gate index `base`. -/
def appendAndChainAux {N : Nat} (base : Nat) (accWire : MonoWire N) (ws : List (MonoWire N)) :
    List (MonoGate N) × MonoWire N :=
  match ws with
  | [] => ([], accWire)
  | w :: rest =>
      let g : MonoGate N := .and accWire w
      let (gsRest, out) := appendAndChainAux (base + 1) (.gate base) rest
      (g :: gsRest, out)

/-- Exact specification of `appendAndChainAux`. -/
private theorem appendAndChainAux_spec {N : Nat} (ws : List (MonoWire N))
    (gs₀ : List (MonoGate N)) (accWire : MonoWire N)
    (hacc : accWire.valid gs₀.length = true)
    (hws : ∀ w ∈ ws, w.valid gs₀.length = true) :
    let res := appendAndChainAux gs₀.length accWire ws
    res.1.length = ws.length ∧
    res.2.valid (gs₀.length + res.1.length) = true ∧
    (∀ (idx : Nat) (hidx : idx < res.1.length),
      res.1[idx].valid (gs₀.length + idx) = true) ∧
    (∀ z : Assignment N,
      res.2.eval z (evalMonoGates z (gs₀ ++ res.1) []) =
        (accWire.eval z (evalMonoGates z gs₀ []) &&
          ws.all (fun w => w.eval z (evalMonoGates z gs₀ [])))) := by
  induction ws generalizing gs₀ accWire with
  | nil =>
      refine ⟨rfl, by simpa [appendAndChainAux] using hacc, ?_, fun z => ?_⟩
      · intro idx hidx; simp [appendAndChainAux] at hidx
      · simp [appendAndChainAux]
  | cons w rest ih =>
      let g : MonoGate N := .and accWire w
      let gs₁ := gs₀ ++ [g]
      have hlen₁ : gs₁.length = gs₀.length + 1 := by simp [gs₁]
      have hgate_v : (MonoWire.gate gs₀.length : MonoWire N).valid gs₁.length = true := by
        simp [MonoWire.valid, hlen₁]
      have hrest_v : ∀ w' ∈ rest, w'.valid gs₁.length = true := fun w' hw' =>
        MonoWire.valid_mono (by omega) (hws w' (List.mem_cons_of_mem _ hw'))
      have hrec := ih gs₁ (.gate gs₀.length) hgate_v hrest_v
      rw [hlen₁] at hrec
      dsimp only [appendAndChainAux]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [hrec.1]
      · simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hrec.2.1
      · intro idx hidx
        cases idx with
        | zero =>
            simp only [List.getElem_cons_zero]
            exact Bool.and_eq_true_iff.mpr ⟨hacc, hws w List.mem_cons_self⟩
        | succ idx' =>
            have hlt : idx' < (appendAndChainAux (gs₀.length + 1) (.gate gs₀.length) rest).1.length := by
              simp only [List.length_cons] at hidx; omega
            have hg := hrec.2.2.1 idx' hlt
            simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hg
      · intro z
        have happ : gs₀ ++ (g :: (appendAndChainAux (gs₀.length + 1) (.gate gs₀.length) rest).1) =
            gs₁ ++ (appendAndChainAux (gs₀.length + 1) (.gate gs₀.length) rest).1 := by
          simp [gs₁, List.append_assoc]
        rw [happ]
        have hfinal := hrec.2.2.2 z
        have hgate_eval : (MonoWire.gate gs₀.length : MonoWire N).eval z (evalMonoGates z gs₁ []) =
            (accWire.eval z (evalMonoGates z gs₀ []) && w.eval z (evalMonoGates z gs₀ [])) := by
          simpa [MonoWire.eval, gs₁, g, MonoGate.eval] using evalMonoGates_snoc_getD z gs₀ g
        have hrest_eval : rest.all (fun w' => w'.eval z (evalMonoGates z gs₁ [])) =
            rest.all (fun w' => w'.eval z (evalMonoGates z gs₀ [])) := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true]
          constructor
          · intro h w' hw'
            have hv := hws w' (List.mem_cons_of_mem _ hw')
            simpa [gs₁, MonoWire.eval_append z gs₀ [g] hv] using h w' hw'
          · intro h w' hw'
            have hv := hws w' (List.mem_cons_of_mem _ hw')
            simpa [gs₁, MonoWire.eval_append z gs₀ [g] hv] using h w' hw'
        rw [hfinal, hgate_eval, hrest_eval]
        simp [List.all_cons, Bool.and_assoc]

/-- Emit a monotone gate list computing the conjunction of a wire list `ws` (at most `ws.length`
gates). -/
def appendAndChain {N : Nat} (base : Nat) (ws : List (MonoWire N)) :
    List (MonoGate N) × MonoWire N :=
  match ws with
  | [] => ([], .const true)
  | w :: rest => appendAndChainAux base w rest

/-- Compile a single clique indicator `cliqueIndicator S` starting at gate offset `base` using at
most `S.card.choose 2` monotone `AND` gates. -/
def compileCliqueIndicator {n : Nat} (base : Nat) (S : Finset (Fin n)) :
    List (MonoGate (n * n)) × MonoWire (n * n) :=
  appendAndChain base (cliqueEdgeWires S)

/-- Specification of `compileCliqueIndicator`: emits `≤ S.card.choose 2` valid monotone gates and
evaluates identically to `cliqueIndicator S G` on `graphToAssign G`. -/
private theorem compileCliqueIndicator_spec {n : Nat} (gs₀ : List (MonoGate (n * n)))
    (S : Finset (Fin n)) :
    let res := compileCliqueIndicator gs₀.length S
    res.1.length ≤ S.card.choose 2 ∧
    res.2.valid (gs₀.length + res.1.length) = true ∧
    (∀ (idx : Nat) (hidx : idx < res.1.length),
      res.1[idx].valid (gs₀.length + idx) = true) ∧
    (∀ G : UGraph n,
      res.2.eval (graphToAssign G) (evalMonoGates (graphToAssign G) (gs₀ ++ res.1) []) =
        cliqueIndicator S G) := by
  unfold compileCliqueIndicator
  have hlen := cliqueEdgeWires_length S
  cases hws : cliqueEdgeWires S with
  | nil =>
      refine ⟨by simp only [appendAndChain, List.length_nil, Nat.zero_le], rfl, ?_, fun G => ?_⟩
      · intro idx hidx; simp [appendAndChain] at hidx
      · have hsp := (cliqueEdgeWires_spec S G (evalMonoGates (graphToAssign G) gs₀ [])).2
        rw [hws] at hsp
        have ht : cliqueIndicator S G = true := hsp.mp rfl
        simp [appendAndChain, MonoWire.eval, ht]
  | cons w rest =>
      have hvalid0 := (cliqueEdgeWires_spec S (fun _ => false) []).1
      rw [hws] at hvalid0
      have hw_v : w.valid gs₀.length = true :=
        MonoWire.valid_mono (Nat.zero_le _) (hvalid0 w List.mem_cons_self)
      have hrest_v : ∀ w' ∈ rest, w'.valid gs₀.length = true := fun w' hw' =>
        MonoWire.valid_mono (Nat.zero_le _) (hvalid0 w' (List.mem_cons_of_mem _ hw'))
      have haux := appendAndChainAux_spec rest gs₀ w hw_v hrest_v
      dsimp only [appendAndChain]
      refine ⟨?_, haux.2.1, haux.2.2.1, fun G => ?_⟩
      · rw [haux.1]
        rw [hws, List.length_cons] at hlen
        omega
      · rw [haux.2.2.2 (graphToAssign G)]
        have hsp := (cliqueEdgeWires_spec S G (evalMonoGates (graphToAssign G) gs₀ [])).2
        rw [hws, List.all_cons] at hsp
        exact Bool.eq_iff_iff.mpr hsp

/-- Compile a list of vertex subsets `Ss : List (Finset (Fin n))` sequentially into monotone gates
and a matching list of output wires. -/
def compileCliqueList {n : Nat} (base : Nat) (Ss : List (Finset (Fin n))) :
    List (MonoGate (n * n)) × List (MonoWire (n * n)) :=
  match Ss with
  | [] => ([], [])
  | S :: rest =>
      let (gsS, wS) := compileCliqueIndicator base S
      let (gsRest, wsRest) := compileCliqueList (base + gsS.length) rest
      (gsS ++ gsRest, wS :: wsRest)

/-- Specification of `compileCliqueList`: emits `≤ Ss.length * ℓ.choose 2` valid monotone gates when
every `S ∈ Ss` has `S.card = ℓ`, and wire `i` evaluates to `cliqueIndicator Ss[i] G`. -/
private theorem compileCliqueList_spec {n ℓ : Nat} (Ss : List (Finset (Fin n)))
    (hunif : ∀ S ∈ Ss, S.card = ℓ) (gs₀ : List (MonoGate (n * n))) :
    let res := compileCliqueList gs₀.length Ss
    res.1.length ≤ Ss.length * ℓ.choose 2 ∧
    res.2.length = Ss.length ∧
    (∀ w ∈ res.2, w.valid (gs₀.length + res.1.length) = true) ∧
    (∀ (idx : Nat) (hidx : idx < res.1.length),
      res.1[idx].valid (gs₀.length + idx) = true) ∧
    (∀ (G : UGraph n) (i : Nat) (hi : i < Ss.length),
      (res.2.getD i (.const false)).eval (graphToAssign G)
          (evalMonoGates (graphToAssign G) (gs₀ ++ res.1) []) =
        cliqueIndicator Ss[i] G) := by
  induction Ss generalizing gs₀ with
  | nil =>
      refine ⟨by simp [compileCliqueList], rfl, ?_, ?_, ?_⟩
      · intro _ h; simp [compileCliqueList] at h
      · intro _ h; simp [compileCliqueList] at h
      · intro _ _ h; simp at h
  | cons S rest ih =>
      have hS_card : S.card = ℓ := hunif S List.mem_cons_self
      have hrest_u : ∀ S' ∈ rest, S'.card = ℓ := fun S' h => hunif S' (List.mem_cons_of_mem _ h)
      have hS := compileCliqueIndicator_spec gs₀ S
      set gsS := (compileCliqueIndicator gs₀.length S).1
      set wS := (compileCliqueIndicator gs₀.length S).2
      let gs₁ := gs₀ ++ gsS
      have hlen₁ : gs₁.length = gs₀.length + gsS.length := List.length_append
      have hrec := ih hrest_u gs₁
      rw [hlen₁] at hrec
      dsimp only [compileCliqueList]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons]
        have h1 : gsS.length ≤ ℓ.choose 2 := by simpa [hS_card] using hS.1
        have h2 := hrec.1
        nlinarith
      · exact congrArg Nat.succ hrec.2.1
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hwr
        · exact MonoWire.valid_mono (by simp) hS.2.1
        · simpa [List.length_append, Nat.add_assoc] using hrec.2.2.1 w hwr
      · intro idx hidx
        rw [List.length_append] at hidx
        by_cases hlt : idx < gsS.length
        · rw [List.getElem_append_left hlt]
          exact hS.2.2.1 idx hlt
        · have hge : gsS.length ≤ idx := Nat.le_of_not_lt hlt
          rw [List.getElem_append_right hge]
          have hlt' : idx - gsS.length <
              (compileCliqueList (gs₀.length + gsS.length) rest).1.length := by
            change idx < gsS.length +
              (compileCliqueList (gs₀.length + gsS.length) rest).1.length at hidx
            omega
          have hg := hrec.2.2.2.1 (idx - gsS.length) hlt'
          have heq : gs₀.length + gsS.length + (idx - gsS.length) = gs₀.length + idx := by omega
          rwa [heq] at hg
      · intro G i hi
        have happ : gs₀ ++ (gsS ++ (compileCliqueList (gs₀.length + gsS.length) rest).1) =
            gs₁ ++ (compileCliqueList (gs₀.length + gsS.length) rest).1 := by
          simp [gs₁, List.append_assoc]
        cases i with
        | zero =>
            simp only [List.getD_cons_zero, List.getElem_cons_zero]
            rw [happ]
            have hpres := MonoWire.eval_append (graphToAssign G) gs₁
              (compileCliqueList (gs₀.length + gsS.length) rest).1
              (by rw [hlen₁]; exact hS.2.1)
            rw [hpres]
            exact hS.2.2.2 G
        | succ i' =>
            simp only [List.getD_cons_succ, List.getElem_cons_succ]
            rw [happ]
            exact hrec.2.2.2.2 G i' (Nat.lt_of_succ_lt_succ hi)

/-- **Deterministic Clique-Threshold Monotone Circuit (`cliqueThresholdCircuit`):**
Given `1 ≤ m`, `1 ≤ T ≤ m`, and a tuple `A : Fin m → { S : Finset (Fin n) // S.card = ℓ }`, builds
a well-formed `MonotoneCircuit (n * n)` that evaluates all `m` clique indicators `K_{A i}` followed
by the padded descending Batcher bitonic sorting network tapping threshold wire `T - 1`. -/
def cliqueThresholdCircuit {n ℓ m : Nat} (T : Nat) (hm : 1 ≤ m) (hTm : T ≤ m)
    (A : Fin m → { S : Finset (Fin n) // S.card = ℓ }) : MonotoneCircuit (n * n) :=
  let Ss : List (Finset (Fin n)) := (List.finRange m).map (fun i => (A i).1)
  let (gsClq, wsClq) := compileCliqueList 0 Ss
  let inWires : Fin m → MonoWire (n * n) := fun i => wsClq.getD i.val (.const false)
  let (gsSort, outWire) := paddedThresholdStage gsClq.length m T hm hTm inWires
  ⟨gsClq ++ gsSort, outWire⟩

/-- Exact well-formedness, size upper bound, and threshold semantics of `cliqueThresholdCircuit`. -/
theorem cliqueThresholdCircuit_spec {n ℓ m T : Nat} (hm : 1 ≤ m) (hT1 : 1 ≤ T) (hTm : T ≤ m)
    (A : Fin m → { S : Finset (Fin n) // S.card = ℓ }) :
    let C := cliqueThresholdCircuit T hm hTm A
    let r := Nat.clog 2 m
    C.WellFormed ∧
    C.size ≤ m * ℓ.choose 2 + 2 ^ r * r * (r + 1) / 2 ∧
    (∀ G : UGraph n, C.eval (graphToAssign G) = true ↔ T ≤ tupleHitCount A G) := by
  intro C r
  let Ss : List (Finset (Fin n)) := (List.finRange m).map (fun i => (A i).1)
  have hSs_len : Ss.length = m := by simp [Ss]
  have hunif : ∀ S ∈ Ss, S.card = ℓ := by
    intro S hS
    rcases List.mem_map.mp hS with ⟨i, _, rfl⟩
    exact (A i).2
  have hclq := compileCliqueList_spec Ss hunif []
  simp only [List.length_nil, Nat.zero_add, List.nil_append] at hclq
  set gsClq := (compileCliqueList 0 Ss).1
  set wsClq := (compileCliqueList 0 Ss).2
  let inWires : Fin m → MonoWire (n * n) := fun i => wsClq.getD i.val (.const false)
  have hin_valid : ∀ i : Fin m, (inWires i).valid gsClq.length = true := by
    intro i
    have hlt : i.val < wsClq.length := by rw [hclq.2.1, hSs_len]; exact i.isLt
    have hmem : inWires i ∈ wsClq := by
      dsimp [inWires]
      rw [List.getD_eq_getElem _ _ hlt]
      exact List.getElem_mem hlt
    exact hclq.2.2.1 _ hmem
  have hsort := paddedThresholdStage_spec gsClq hm hT1 hTm inWires hin_valid
  set gsSort := (paddedThresholdStage gsClq.length m T hm hTm inWires).1
  set outWire := (paddedThresholdStage gsClq.length m T hm hTm inWires).2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change outWire.valid (gsClq ++ gsSort).length = true
    rw [List.length_append]; exact hsort.2.1
  · intro idx hidx
    dsimp only [C, cliqueThresholdCircuit] at hidx ⊢
    rw [List.length_append] at hidx
    change idx < gsClq.length + gsSort.length at hidx
    by_cases hlt : idx < gsClq.length
    · rw [List.getElem_append_left hlt]
      exact hclq.2.2.2.1 idx hlt
    · have hge : gsClq.length ≤ idx := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hge]
      have hsub : idx - gsClq.length < gsSort.length := by omega
      have hg := hsort.2.2.1 (idx - gsClq.length) hsub
      have heq : gsClq.length + (idx - gsClq.length) = idx := by omega
      rwa [heq] at hg
  · change (gsClq ++ gsSort).length ≤ m * ℓ.choose 2 + 2 ^ r * r * (r + 1) / 2
    rw [List.length_append]
    have hsort_len : gsSort.length = 2 ^ r * r * (r + 1) / 2 := hsort.1
    have hclq_len : gsClq.length ≤ m * ℓ.choose 2 := by simpa [hSs_len] using hclq.1
    omega
  · intro G
    change outWire.eval (graphToAssign G) (evalMonoGates (graphToAssign G) (gsClq ++ gsSort) []) =
        true ↔ T ≤ tupleHitCount A G
    rw [hsort.2.2.2 (graphToAssign G)]
    have hfilt : (Finset.univ.filter fun i : Fin m =>
        (inWires i).eval (graphToAssign G) (evalMonoGates (graphToAssign G) gsClq []) = true) =
        (Finset.univ.filter fun i : Fin m => cliqueIndicator (A i).1 G = true) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hev := hclq.2.2.2.2 G i.val (by rw [hSs_len]; exact i.isLt)
      have hget : Ss[i.val]'(by rw [hSs_len]; exact i.isLt) = (A i).1 := by
        simp [Ss]
      rw [hget] at hev
      simpa [inWires] using congrArg (· = true) hev
    rw [hfilt]
    rfl

/-- Markov's inequality on `erProb n p` for any `Nat`-valued random variable `f`. -/
private theorem erProb_markov {n : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : UGraph n → Nat) {τ : ℝ} (hτ : 0 < τ) :
    erProb n p (fun G => τ ≤ (f G : ℝ)) ≤
      erExpect n p (fun G => (f G : ℝ)) / τ := by
  classical
  unfold erProb erExpect bernoulliProb bernoulliExpect
  have hsum : τ * ∑ G : UGraph n, (if τ ≤ (f G : ℝ) then bernoulliWeight p G else 0) ≤
      ∑ G : UGraph n, bernoulliWeight p G * (f G : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun G _ => ?_
    have hw : 0 ≤ bernoulliWeight p G := bernoulliWeight_nonneg hp0 hp1 G
    split_ifs with h
    · nlinarith
    · rw [mul_zero]; exact mul_nonneg hw (Nat.cast_nonneg _)
  exact (le_div_iff₀ hτ).mpr (by linarith)

/-- **Uniform Markov Negative Bound (Per-Tuple, Zero Division by Zero):**
For EVERY tuple `A : Fin m → { S // S.card = ℓ }`, `0 ≤ p ≤ 1`, `1 ≤ m`, `T = ⌊6 m p_neg⌋ + 1`
(`T ≤ m`, where `p_neg = p ^ C(ℓ, 2)`), the circuit `cliqueThresholdCircuit T _ _ A` rejects
`G ~ G(n, p)` with probability at least `5 / 6` (false-positive probability `≤ 1 / 6`). -/
theorem bm25_markov_neg_bound {n ℓ m : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hm : 1 ≤ m) (A : Fin m → { S : Finset (Fin n) // S.card = ℓ })
    (hTm : Nat.floor (6 * (m : ℝ) * p ^ (ℓ.choose 2)) + 1 ≤ m) :
    let T := Nat.floor (6 * (m : ℝ) * p ^ (ℓ.choose 2)) + 1
    let C := cliqueThresholdCircuit T hm hTm A
    erProb n p (fun G => C.eval (graphToAssign G) = true) ≤ 1 / 6 := by
  intro T C
  have hT1 : 1 ≤ T := by dsimp [T]; omega
  have hspec := cliqueThresholdCircuit_spec hm hT1 hTm A
  have hev_eq : erProb n p (fun G => C.eval (graphToAssign G) = true) =
      erProb n p (fun G => (T : ℝ) ≤ (tupleHitCount A G : ℝ)) := by
    have hpred : (fun G : UGraph n => C.eval (graphToAssign G) = true) =
        (fun G : UGraph n => (T : ℝ) ≤ (tupleHitCount A G : ℝ)) := by
      funext G
      exact propext ((hspec.2.2 G).trans (by exact_mod_cast Iff.rfl))
    rw [hpred]
  rw [hev_eq]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_gt : 6 * (m : ℝ) * p ^ (ℓ.choose 2) < (T : ℝ) := by
    have hlt := Nat.lt_floor_add_one (6 * (m : ℝ) * p ^ (ℓ.choose 2))
    dsimp [T]; push_cast; linarith
  have hexp : erExpect n p (fun G => (tupleHitCount A G : ℝ)) =
      (m : ℝ) * p ^ (ℓ.choose 2) := by
    unfold erExpect bernoulliExpect
    have hrewrite : ∀ G : UGraph n, (tupleHitCount A G : ℝ) =
        ∑ i : Fin m, if cliqueIndicator (A i).1 G = true then (1 : ℝ) else 0 := by
      intro G; simp [tupleHitCount, Finset.sum_boole]
    simp_rw [hrewrite, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ i : Fin m, ∑ G : UGraph n,
          bernoulliWeight p G * (if cliqueIndicator (A i).1 G = true then (1 : ℝ) else 0)
        = ∑ i : Fin m, erProb n p (fun G => cliqueIndicator (A i).1 G = true) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold erProb bernoulliProb
          refine Finset.sum_congr rfl fun G _ => ?_
          split_ifs <;> ring
      _ = ∑ _i : Fin m, p ^ (ℓ.choose 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [erProb_cliqueIndicator, (A i).2]
      _ = (m : ℝ) * p ^ (ℓ.choose 2) := by simp
  have hmk := erProb_markov hp0 hp1 (tupleHitCount A) hT_pos
  rw [hexp] at hmk
  calc erProb n p (fun G => (T : ℝ) ≤ (tupleHitCount A G : ℝ))
      ≤ ((m : ℝ) * p ^ (ℓ.choose 2)) / (T : ℝ) := hmk
    _ ≤ 1 / 6 := by
        rw [div_le_div_iff₀ hT_pos (by norm_num)]
        nlinarith

/-- Single-coordinate splitting equivalence `(Fin m → Ω) ≃ Ω × ({ k : Fin m // k ≠ i } → Ω)`. -/
private def tupleSplitOne {Ω : Type*} {m : Nat} (i : Fin m) :
    (Fin m → Ω) ≃ Ω × ({ k : Fin m // k ≠ i } → Ω) where
  toFun A := (A i, fun k => A k.1)
  invFun p k := if h : k = i then p.1 else p.2 ⟨k, h⟩
  left_inv A := by
    funext k
    by_cases h : k = i
    · subst h; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨x, rest⟩
    apply Prod.ext
    · simp
    · funext k; simp [k.2]

/-- Two-coordinate splitting equivalence for `i ≠ j`:
`(Fin m → Ω) ≃ (Ω × Ω) × ({ k : Fin m // k ≠ i ∧ k ≠ j } → Ω)`. -/
private def tupleSplitTwo {Ω : Type*} {m : Nat} {i j : Fin m} (hij : i ≠ j) :
    (Fin m → Ω) ≃ (Ω × Ω) × ({ k : Fin m // k ≠ i ∧ k ≠ j } → Ω) where
  toFun A := ((A i, A j), fun k => A k.1)
  invFun p k :=
    if h1 : k = i then p.1.1
    else if h2 : k = j then p.1.2
    else p.2 ⟨k, h1, h2⟩
  left_inv A := by
    funext k
    by_cases h1 : k = i
    · subst h1; simp
    · by_cases h2 : k = j
      · subst h2; simp [h1]
      · simp [h1, h2]
  right_inv p := by
    rcases p with ⟨⟨x, y⟩, rest⟩
    apply Prod.ext
    · apply Prod.ext
      · simp
      · simp [hij.symm]
    · funext k; simp [k.2.1, k.2.2]

/-- Single-coordinate sum over product space `Fin m → Ω`. -/
private theorem sum_tuple_single {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : Nat}
    (i : Fin m) (f : Ω → ℝ) :
    ∑ A : Fin m → Ω, f (A i) =
      ((Fintype.card Ω : ℝ) ^ (m - 1)) * ∑ x : Ω, f x := by
  have heq : ∑ A : Fin m → Ω, f (A i) =
      ∑ p : Ω × ({ k : Fin m // k ≠ i } → Ω), f p.1 :=
    Fintype.sum_equiv (tupleSplitOne i) _ (fun p => f p.1) (fun _ => rfl)
  rw [heq, Fintype.sum_prod_type]
  have hcard : Fintype.card ({ k : Fin m // k ≠ i } → Ω) = (Fintype.card Ω) ^ (m - 1) := by
    rw [Fintype.card_fun]
    congr 1
    have hc : Fintype.card { k : Fin m // k ≠ i } = ((Finset.univ : Finset (Fin m)).erase i).card := by
      rw [Fintype.card_subtype]
      congr 1; ext k; simp [Finset.mem_erase]
    rw [hc, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, ← Finset.mul_sum,
    Nat.cast_pow]

/-- Two-coordinate product sum over `Fin m → Ω` for distinct indices `i ≠ j`. -/
private theorem sum_tuple_pair {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : Nat}
    {i j : Fin m} (hij : i ≠ j) (f g : Ω → ℝ) :
    ∑ A : Fin m → Ω, f (A i) * g (A j) =
      ((Fintype.card Ω : ℝ) ^ (m - 2)) * (∑ x : Ω, f x) * (∑ y : Ω, g y) := by
  have heq : ∑ A : Fin m → Ω, f (A i) * g (A j) =
      ∑ p : (Ω × Ω) × ({ k : Fin m // k ≠ i ∧ k ≠ j } → Ω), f p.1.1 * g p.1.2 :=
    Fintype.sum_equiv (tupleSplitTwo hij) _ (fun p => f p.1.1 * g p.1.2) (fun _ => rfl)
  rw [heq, Fintype.sum_prod_type]
  have hcard : Fintype.card ({ k : Fin m // k ≠ i ∧ k ≠ j } → Ω) = (Fintype.card Ω) ^ (m - 2) := by
    rw [Fintype.card_fun]
    congr 1
    have hc : Fintype.card { k : Fin m // k ≠ i ∧ k ≠ j } =
        (((Finset.univ : Finset (Fin m)).erase i).erase j).card := by
      rw [Fintype.card_subtype]
      congr 1; ext k; simp [Finset.mem_erase, and_comm]
    rw [hc, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, ← Finset.mul_sum,
    Nat.cast_pow]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Cardinality of `Ω = { S : Finset (Fin n) // S.card = ℓ }` equals `n.choose ℓ`. -/
private theorem card_ellSubsets (n ℓ : Nat) :
    Fintype.card { S : Finset (Fin n) // S.card = ℓ } = n.choose ℓ := by
  rw [Fintype.card_subtype]
  have h : (Finset.univ.filter fun S : Finset (Fin n) => S.card = ℓ) = kSubsets n ℓ := by
    ext S
    simp [kSubsets, Finset.mem_powersetCard]
  rw [h, card_kSubsets]

/-- Number of `ℓ`-subsets contained in a fixed `β`-subset `K` equals `β.choose ℓ`. -/
private theorem card_ellSubsets_subset {n β ℓ : Nat} {K : Finset (Fin n)} (hK : K.card = β) :
    (Finset.univ.filter fun S : { S : Finset (Fin n) // S.card = ℓ } => S.1 ⊆ K).card =
      β.choose ℓ := by
  have hbij : (Finset.univ.filter fun S : { S : Finset (Fin n) // S.card = ℓ } => S.1 ⊆ K).card =
      (K.powersetCard ℓ).card := by
    refine Finset.card_bij (fun S _ => S.1) ?_ ?_ ?_
    · intro S hS
      exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hS).2, S.2⟩
    · intro S₁ _ S₂ _ heq; exact Subtype.ext heq
    · intro S hS
      rcases Finset.mem_powersetCard.mp hS with ⟨hSK, hScard⟩
      exact ⟨⟨S, hScard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSK⟩, rfl⟩
  rw [hbij, Finset.card_powersetCard, hK]

/-- **Per-Clique Chebyshev Concentration Bound on i.i.d. Random Tuples `A`:**
Fix any `β`-clique `K ∈ kSubsets n β`, `2 ≤ ℓ ≤ β ≤ n`, `0 ≤ p ≤ 1`, and let
`q = C(β, ℓ) / C(n, ℓ)`, `p_neg = p ^ C(ℓ, 2)`. Whenever `7 * p_neg ≤ q` and `294 ≤ m * q`,
with `T = ⌊6 m p_neg⌋ + 1`, the fraction of tuples `A : Fin m → { S // S.card = ℓ }` for which
`tupleHitCount A (cliqueGraph K) < T` is at most `1 / 6`. -/
theorem bm25_chebyshev_pos_bound {n β ℓ m : Nat} {p : ℝ} (hp0 : 0 ≤ p)
    (hℓ2 : 2 ≤ ℓ) (hℓβ : ℓ ≤ β) (hβn : β ≤ n)
    (hsep : 7 * p ^ (ℓ.choose 2) ≤ (β.choose ℓ : ℝ) / (n.choose ℓ : ℝ))
    (hm_ge : 294 ≤ (m : ℝ) * ((β.choose ℓ : ℝ) / (n.choose ℓ : ℝ)))
    {K : Finset (Fin n)} (hK : K ∈ kSubsets n β) :
    let Ω := { S : Finset (Fin n) // S.card = ℓ }
    let T := Nat.floor (6 * (m : ℝ) * p ^ (ℓ.choose 2)) + 1
    ((Finset.univ.filter fun A : Fin m → Ω => tupleHitCount A (cliqueGraph K) < T).card : ℝ) /
        (Fintype.card (Fin m → Ω) : ℝ) ≤ 1 / 6 := by
  intro Ω T
  let q : ℝ := (β.choose ℓ : ℝ) / (n.choose ℓ : ℝ)
  have hΩ_card : Fintype.card Ω = n.choose ℓ := card_ellSubsets n ℓ
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    rw [hΩ_card]; exact_mod_cast Nat.choose_pos (le_trans hℓβ hβn)
  have hq_pos : 0 < q := by
    dsimp [q]
    have h1 : 0 < β.choose ℓ := Nat.choose_pos hℓβ
    have h2 : 0 < n.choose ℓ := Nat.choose_pos (le_trans hℓβ hβn)
    positivity
  have hq_le1 : q ≤ 1 := by
    dsimp [q]
    have h2 : (0 : ℝ) < (n.choose ℓ : ℝ) := by exact_mod_cast Nat.choose_pos (le_trans hℓβ hβn)
    rw [div_le_one h2]
    exact_mod_cast Nat.choose_le_choose ℓ hβn
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hmz : m = 0 := by omega
    subst hmz; simp at hm_ge; linarith
  have hKcard : K.card = β := (Finset.mem_powersetCard.mp hK).2
  -- Centered single-coordinate indicator `Y x = 1[x ⊆ K] - q` has mean `0` and second moment `q(1-q)`.
  let ind (x : Ω) : ℝ := if x.1 ⊆ K then 1 else 0
  let Y (x : Ω) : ℝ := ind x - q
  have hsum_ind : ∑ x : Ω, ind x = (β.choose ℓ : ℝ) := by
    dsimp [ind]
    rw [Finset.sum_boole]
    exact_mod_cast card_ellSubsets_subset hKcard
  have hsum_Y : ∑ x : Ω, Y x = 0 := by
    dsimp [Y]
    rw [Finset.sum_sub_distrib, hsum_ind, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hΩ_card]
    dsimp [q]
    have hne : (n.choose ℓ : ℝ) ≠ 0 := by
      have : 0 < n.choose ℓ := Nat.choose_pos (le_trans hℓβ hβn); positivity
    field_simp [hne]; ring
  have hsum_Ysq : ∑ x : Ω, (Y x) ^ 2 = (Fintype.card Ω : ℝ) * q * (1 - q) := by
    have hsq : ∀ x : Ω, (Y x) ^ 2 = ind x * (1 - 2 * q) + q ^ 2 := by
      intro x; dsimp [Y, ind]; split_ifs <;> ring
    simp_rw [hsq]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_ind, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hΩ_card]
    dsimp [q]
    have hne : (n.choose ℓ : ℝ) ≠ 0 := by
      have : 0 < n.choose ℓ := Nat.choose_pos (le_trans hℓβ hβn); positivity
    field_simp [hne]; ring
  -- Exact centered hit sum `∑ i, Y (A i) = tupleHitCount A (cliqueGraph K) - m * q`.
  have hhit_eq : ∀ A : Fin m → Ω,
      (tupleHitCount A (cliqueGraph K) : ℝ) - (m : ℝ) * q = ∑ i : Fin m, Y (A i) := by
    intro A
    have hcnt : (tupleHitCount A (cliqueGraph K) : ℝ) = ∑ i : Fin m, ind (A i) := by
      unfold tupleHitCount
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [ind]
      have hiff := cliqueIndicator_cliqueGraph_iff (A := (A i).1) (B := K) (by rw [(A i).2]; exact hℓ2)
      by_cases hsub : (A i).1 ⊆ K
      · simp [hsub, hiff.mpr hsub]
      · have hne : ¬ cliqueIndicator (A i).1 (cliqueGraph K) = true := fun h => hsub (hiff.mp h)
        simp [hsub, hne]
    rw [hcnt]
    dsimp [Y]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Exact variance sum: `∑ A, (hits(A) - m q)^2 = |Ω|^m * m * q * (1 - q) ≤ |Ω|^m * m * q`.
  have hvar_sum : ∑ A : Fin m → Ω, ((tupleHitCount A (cliqueGraph K) : ℝ) - (m : ℝ) * q) ^ 2 =
      (Fintype.card (Fin m → Ω) : ℝ) * ((m : ℝ) * q * (1 - q)) := by
    simp_rw [hhit_eq, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin m,
        ∑ A : Fin m → Ω, ∑ j : Fin m, Y (A i) * Y (A j) =
        ((Fintype.card Ω : ℝ) ^ (m - 1)) * ((Fintype.card Ω : ℝ) * q * (1 - q)) := by
      intro i
      rw [Finset.sum_comm]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hoff : ∑ j ∈ Finset.univ.erase i, ∑ A : Fin m → Ω, Y (A i) * Y (A j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        rw [sum_tuple_pair hij Y Y, hsum_Y]
        ring
      rw [hoff, add_zero]
      have hdiag : ∑ A : Fin m → Ω, Y (A i) * Y (A i) =
          ((Fintype.card Ω : ℝ) ^ (m - 1)) * ∑ x : Ω, (Y x) ^ 2 := by
        simp_rw [← sq]
        exact sum_tuple_single i (fun x => (Y x) ^ 2)
      rw [hdiag, hsum_Ysq]
    rw [Finset.sum_congr rfl fun i _ => hinner i]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcard_tup : (Fintype.card (Fin m → Ω) : ℝ) = (Fintype.card Ω : ℝ) ^ m := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    rw [hcard_tup]
    have hpow : (Fintype.card Ω : ℝ) ^ m = (Fintype.card Ω : ℝ) ^ (m - 1) * (Fintype.card Ω : ℝ) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    rw [hpow]; ring
  -- Chebyshev deviation bound: `hits < T` implies `m * q / 7 ≤ m * q - hits`.
  have hdev : ∀ A : Fin m → Ω, tupleHitCount A (cliqueGraph K) < T →
      ((m : ℝ) * q / 7) ^ 2 ≤ ((tupleHitCount A (cliqueGraph K) : ℝ) - (m : ℝ) * q) ^ 2 := by
    intro A hlt
    have hle_nat : tupleHitCount A (cliqueGraph K) ≤ Nat.floor (6 * (m : ℝ) * p ^ (ℓ.choose 2)) := by
      dsimp [T] at hlt; omega
    have hle_real : (tupleHitCount A (cliqueGraph K) : ℝ) ≤ 6 * (m : ℝ) * p ^ (ℓ.choose 2) :=
      le_trans (by exact_mod_cast hle_nat) (Nat.floor_le (by positivity))
    have hgap : (m : ℝ) * q / 7 ≤ (m : ℝ) * q - (tupleHitCount A (cliqueGraph K) : ℝ) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have h6 : 6 * (m : ℝ) * p ^ (ℓ.choose 2) ≤ (6 / 7 : ℝ) * ((m : ℝ) * q) := by
        have h' : 7 * p ^ (ℓ.choose 2) ≤ q := hsep
        nlinarith
      linarith
    have hsq : ((m : ℝ) * q / 7) ^ 2 ≤ ((m : ℝ) * q - (tupleHitCount A (cliqueGraph K) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hgap 2
    linarith [show ((tupleHitCount A (cliqueGraph K) : ℝ) - (m : ℝ) * q) ^ 2 =
        ((m : ℝ) * q - (tupleHitCount A (cliqueGraph K) : ℝ)) ^ 2 by ring]
  have hcard_tup_pos : (0 : ℝ) < (Fintype.card (Fin m → Ω) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]; positivity
  have hcheb_sum : ((m : ℝ) * q / 7) ^ 2 *
      ((Finset.univ.filter fun A : Fin m → Ω => tupleHitCount A (cliqueGraph K) < T).card : ℝ) ≤
      (Fintype.card (Fin m → Ω) : ℝ) * ((m : ℝ) * q) := by
    calc ((m : ℝ) * q / 7) ^ 2 *
          ((Finset.univ.filter fun A : Fin m → Ω => tupleHitCount A (cliqueGraph K) < T).card : ℝ)
        = ∑ _A ∈ Finset.univ.filter (fun A : Fin m → Ω => tupleHitCount A (cliqueGraph K) < T),
            ((m : ℝ) * q / 7) ^ 2 := by simp [mul_comm]
      _ ≤ ∑ A ∈ Finset.univ.filter (fun A : Fin m → Ω => tupleHitCount A (cliqueGraph K) < T),
            ((tupleHitCount A (cliqueGraph K) : ℝ) - (m : ℝ) * q) ^ 2 :=
          Finset.sum_le_sum fun A hA => hdev A (Finset.mem_filter.mp hA).2
      _ ≤ ∑ A : Fin m → Ω, ((tupleHitCount A (cliqueGraph K) : ℝ) - (m : ℝ) * q) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => sq_nonneg _)
      _ = (Fintype.card (Fin m → Ω) : ℝ) * ((m : ℝ) * q * (1 - q)) := hvar_sum
      _ ≤ (Fintype.card (Fin m → Ω) : ℝ) * ((m : ℝ) * q) := by
          have hmq_nn : 0 ≤ (m : ℝ) * q := by positivity
          have h1q : (1 - q) ≤ 1 := by linarith
          nlinarith [mul_le_mul_of_nonneg_left h1q hmq_nn]
  have hmq_pos : (0 : ℝ) < (m : ℝ) * q := by linarith
  have hdiv : ((Finset.univ.filter fun A : Fin m → Ω => tupleHitCount A (cliqueGraph K) < T).card : ℝ) /
      (Fintype.card (Fin m → Ω) : ℝ) ≤ 49 / ((m : ℝ) * q) := by
    rw [div_le_div_iff₀ hcard_tup_pos hmq_pos]
    have hsq_pos : (0 : ℝ) < ((m : ℝ) * q / 7) ^ 2 := by positivity
    nlinarith
  have h49 : (49 : ℝ) / ((m : ℝ) * q) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ hmq_pos (by norm_num)]
    linarith [show (294 : ℝ) ≤ (m : ℝ) * q from hm_ge]
  exact le_trans hdiv h49

/-- **Deterministic Yao Averaging Theorem (`bm25_yao_exists_monotone_circuit`):**
Whenever `2 ≤ ℓ ≤ β ≤ n`, `0 ≤ p ≤ 1`, `7 * p ^ C(ℓ, 2) ≤ q := C(β, ℓ) / C(n, ℓ)`, and
`294 ≤ m * q`, there exists a deterministic well-formed `MonotoneCircuit (n * n)` solving
`D(G(n, p), T_β^+)` (achieving error `≤ 1 / 6` on each distribution, total `≤ 1 / 3`) with size at
most `m * ℓ.choose 2 + 2 ^ r * r * (r + 1) / 2` where `r = Nat.clog 2 m`. -/
theorem bm25_yao_exists_monotone_circuit {n β ℓ m : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hℓ2 : 2 ≤ ℓ) (hℓβ : ℓ ≤ β) (hβn : β ≤ n)
    (hsep : 7 * p ^ (ℓ.choose 2) ≤ (β.choose ℓ : ℝ) / (n.choose ℓ : ℝ))
    (hm_ge : 294 ≤ (m : ℝ) * ((β.choose ℓ : ℝ) / (n.choose ℓ : ℝ))) :
    let r := Nat.clog 2 m
    ∃ C : MonotoneCircuit (n * n), C.WellFormed ∧
      C.size ≤ m * ℓ.choose 2 + 2 ^ r * r * (r + 1) / 2 ∧
      SolvesDistCliqueAt n p β C := by
  intro r
  let Ω := { S : Finset (Fin n) // S.card = ℓ }
  let q : ℝ := (β.choose ℓ : ℝ) / (n.choose ℓ : ℝ)
  let T : Nat := Nat.floor (6 * (m : ℝ) * p ^ (ℓ.choose 2)) + 1
  have hq_le1 : q ≤ 1 := by
    dsimp [q]
    have h2 : (0 : ℝ) < (n.choose ℓ : ℝ) := by exact_mod_cast Nat.choose_pos (le_trans hℓβ hβn)
    rw [div_le_one h2]; exact_mod_cast Nat.choose_le_choose ℓ hβn
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hmz : m = 0 := by omega
    subst hmz; simp at hm_ge; linarith
  have hT1 : 1 ≤ T := by dsimp [T]; omega
  have hTm : T ≤ m := by
    have hfl : (Nat.floor (6 * (m : ℝ) * p ^ (ℓ.choose 2)) : ℝ) ≤ 6 * (m : ℝ) * p ^ (ℓ.choose 2) :=
      Nat.floor_le (by positivity)
    have hle : (Nat.floor (6 * (m : ℝ) * p ^ (ℓ.choose 2)) : ℝ) + 1 ≤ (m : ℝ) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have h6 : 6 * (m : ℝ) * p ^ (ℓ.choose 2) ≤ (6 / 7 : ℝ) * ((m : ℝ) * q) := by
        have h' : 7 * p ^ (ℓ.choose 2) ≤ q := hsep
        nlinarith
      have h1 : (1 : ℝ) ≤ (1 / 7 : ℝ) * ((m : ℝ) * q) := by linarith
      have hmq_le : (m : ℝ) * q ≤ (m : ℝ) := by nlinarith
      linarith
    have hcast : ((T : Nat) : ℝ) ≤ (m : ℝ) := by dsimp [T]; push_cast; linarith
    exact_mod_cast hcast
  -- Double-counting Yao average of false-negative rate over all tuples `A : Fin m → Ω`.
  have hΩ_pos : 0 < Fintype.card Ω := by
    rw [card_ellSubsets]; exact Nat.choose_pos (le_trans hℓβ hβn)
  have hTup_pos : (0 : ℝ) < (Fintype.card (Fin m → Ω) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]; positivity
  have hch_pos : (0 : ℝ) < (n.choose β : ℝ) := by exact_mod_cast Nat.choose_pos hβn
  have havg : ∑ A : Fin m → Ω,
      randomCliqueProb n β (fun G => (cliqueThresholdCircuit T hm1 hTm A).eval (graphToAssign G) = false) ≤
      (Fintype.card (Fin m → Ω) : ℝ) * (1 / 6) := by
    have hrew : ∀ A : Fin m → Ω,
        randomCliqueProb n β (fun G => (cliqueThresholdCircuit T hm1 hTm A).eval (graphToAssign G) = false) =
        (∑ K ∈ kSubsets n β, if tupleHitCount A (cliqueGraph K) < T then (1 : ℝ) else 0) /
          (n.choose β : ℝ) := by
      intro A
      have hsp := (cliqueThresholdCircuit_spec hm1 hT1 hTm A).2.2
      unfold randomCliqueProb
      dsimp only
      congr 1
      classical
      rw [Finset.sum_boole]
      congr 1
      refine Finset.card_bij (fun K _ => K) ?_ (fun _ _ _ _ h => h) ?_
      · intro K hK
        simp only [Finset.mem_filter] at hK ⊢
        refine ⟨hK.1, ?_⟩
        by_contra hge
        have ht := (hsp (cliqueGraph K)).mpr (Nat.le_of_not_lt hge)
        rw [ht] at hK; cases hK.2
      · intro K hK
        simp only [Finset.mem_filter] at hK ⊢
        refine ⟨K, ⟨hK.1, ?_⟩, rfl⟩
        cases hval : (cliqueThresholdCircuit T hm1 hTm A).eval (graphToAssign (cliqueGraph K))
        · rfl
        · exfalso
          have hge := (hsp (cliqueGraph K)).mp hval
          omega
    simp_rw [hrew]
    rw [← Finset.sum_div, Finset.sum_comm]
    rw [div_le_iff₀ hch_pos]
    calc ∑ K ∈ kSubsets n β, ∑ A : Fin m → Ω,
            (if tupleHitCount A (cliqueGraph K) < T then (1 : ℝ) else 0)
        ≤ ∑ _K ∈ kSubsets n β, (Fintype.card (Fin m → Ω) : ℝ) * (1 / 6) := by
          refine Finset.sum_le_sum fun K hK => ?_
          have hcheb := bm25_chebyshev_pos_bound hp0 hℓ2 hℓβ hβn hsep hm_ge hK
          rw [Finset.sum_boole]
          exact (div_le_iff₀ hTup_pos).mp hcheb |> fun h => by linarith
      _ = (n.choose β : ℝ) * ((Fintype.card (Fin m → Ω) : ℝ) * (1 / 6)) := by
          rw [Finset.sum_const, card_kSubsets, nsmul_eq_mul]
      _ = (Fintype.card (Fin m → Ω) : ℝ) * (1 / 6) * (n.choose β : ℝ) := by ring
  -- Extract a deterministic tuple `A*` achieving false-negative rate `≤ 1 / 6`.
  have hexists : ∃ A : Fin m → Ω,
      randomCliqueProb n β (fun G => (cliqueThresholdCircuit T hm1 hTm A).eval (graphToAssign G) = false) ≤
        1 / 6 := by
    by_contra hall
    push Not at hall
    have hne : (Finset.univ : Finset (Fin m → Ω)).Nonempty := by
      have hpos : 0 < (Finset.univ : Finset (Fin m → Ω)).card := by
        rw [Finset.card_univ]; exact_mod_cast hTup_pos
      exact Finset.card_pos.mp hpos
    have hgt : (Fintype.card (Fin m → Ω) : ℝ) * (1 / 6) <
        ∑ A : Fin m → Ω,
          randomCliqueProb n β (fun G => (cliqueThresholdCircuit T hm1 hTm A).eval (graphToAssign G) = false) := by
      calc (Fintype.card (Fin m → Ω) : ℝ) * (1 / 6)
          = ∑ _A ∈ (Finset.univ : Finset (Fin m → Ω)), (1 / 6 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ < ∑ A ∈ (Finset.univ : Finset (Fin m → Ω)),
              randomCliqueProb n β (fun G => (cliqueThresholdCircuit T hm1 hTm A).eval (graphToAssign G) = false) :=
            Finset.sum_lt_sum_of_nonempty hne (fun A _ => hall A)
    linarith
  obtain ⟨A, hA_pos_err⟩ := hexists
  let C := cliqueThresholdCircuit T hm1 hTm A
  have hspec := cliqueThresholdCircuit_spec hm1 hT1 hTm A
  refine ⟨C, hspec.1, hspec.2.1, ?_, ?_⟩
  · -- Positive acceptance rate on `T_β^+` is `1 - err ≥ 5 / 6 ≥ 2 / 3`.
    have hcompl : randomCliqueProb n β (fun G => C.eval (graphToAssign G) = false) =
        1 - randomCliqueProb n β (fun G => C.eval (graphToAssign G) = true) := by
      have heq : (fun G : UGraph n => C.eval (graphToAssign G) = false) =
          (fun G : UGraph n => ¬ (C.eval (graphToAssign G) = true)) := by funext G; simp
      rw [heq]; exact randomCliqueProb_not hβn _
    linarith
  · -- Negative rejection rate on `G(n, p)` is `1 - fp ≥ 5 / 6 ≥ 2 / 3`.
    have hfp := bm25_markov_neg_bound hp0 hp1 hm1 A hTm
    have hcompl : erProb n p (fun G => C.eval (graphToAssign G) = false) =
        1 - erProb n p (fun G => C.eval (graphToAssign G) = true) := by
      have heq : (fun G : UGraph n => C.eval (graphToAssign G) = false) =
          (fun G : UGraph n => ¬ (C.eval (graphToAssign G) = true)) := by funext G; simp
      rw [heq]; exact bernoulliProb_not _ _
    linarith

/-- **Repaired BM '25 Theorem 4 (Monotone Circuit Upper Bound `O(n^{δ² α} · poly(α, log n))`):**
Whenever `2 ≤ n`, `4 ≤ α`, `0 < δ`, `(n : ℝ) ^ (1 - δ) ≤ β ≤ n`, let
`δ' := δ + Real.log 2 / Real.log n` and
`ℓ := Nat.ceil (δ' * (α - 1) + 2 * Real.sqrt (α - 1) + 2)`.
Provided `2 * ℓ ≤ β`, with `m := Nat.ceil (294 * (n : ℝ) ^ (δ' * ℓ))` and `r := Nat.clog 2 m`,
there exists a deterministic well-formed `MonotoneCircuit (n * n)` solving `D(T_α^-, T_β^+)` of
size at most `m * ℓ.choose 2 + 2 ^ r * r * (r + 1) / 2` (scaling as `O(n^{δ² α} · poly(α, log n))`
with the repaired non-halved exponent). -/
theorem bm25_thm4_repaired_upper_bound {n α β : Nat} (hn : 2 ≤ n) (hα : 4 ≤ α) (hβn : β ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hβ_lb : (n : ℝ) ^ (1 - δ) ≤ (β : ℝ))
    (h2ℓ : 2 * Nat.ceil ((δ + Real.log 2 / Real.log (n : ℝ)) * ((α : ℝ) - 1) +
        2 * Real.sqrt ((α : ℝ) - 1) + 2) ≤ β) :
    let δ' : ℝ := δ + Real.log 2 / Real.log (n : ℝ)
    let ℓ : Nat := Nat.ceil (δ' * ((α : ℝ) - 1) + 2 * Real.sqrt ((α : ℝ) - 1) + 2)
    let m : Nat := Nat.ceil (294 * (n : ℝ) ^ (δ' * (ℓ : ℝ)))
    let r : Nat := Nat.clog 2 m
    ∃ C : MonotoneCircuit (n * n), C.WellFormed ∧
      C.size ≤ m * ℓ.choose 2 + 2 ^ r * r * (r + 1) / 2 ∧
      SolvesDistClique n α β C := by
  intro δ' ℓ m r
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hδ'_pos : 0 < δ' := by dsimp [δ']; positivity
  have hα_sub_pos : (0 : ℝ) < (α : ℝ) - 1 := by
    have h4 : (4 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
    linarith
  have hℓ_ge_real : δ' * ((α : ℝ) - 1) + 2 * Real.sqrt ((α : ℝ) - 1) + 2 ≤ (ℓ : ℝ) :=
    Nat.le_ceil _
  have hℓ2 : 2 ≤ ℓ := by
    have h2R : ((2 : Nat) : ℝ) ≤ (ℓ : ℝ) := by
      have hsq : 0 ≤ Real.sqrt ((α : ℝ) - 1) := Real.sqrt_nonneg _
      have h1 : 0 ≤ δ' * ((α : ℝ) - 1) := by positivity
      calc ((2 : Nat) : ℝ) = 2 := by norm_num
        _ ≤ δ' * ((α : ℝ) - 1) + 2 * Real.sqrt ((α : ℝ) - 1) + 2 := by linarith
        _ ≤ (ℓ : ℝ) := hℓ_ge_real
    exact_mod_cast h2R
  have hℓβ : ℓ ≤ β := by
    have h2ℓ' : 2 * ℓ ≤ β := h2ℓ
    omega
  -- Key identity: `(n : ℝ) ^ (-δ') = (n : ℝ) ^ (-δ) / 2 ≤ β / (2 * n)`.
  have hpow_log2 : (n : ℝ) ^ (-(Real.log 2 / Real.log (n : ℝ))) = 1 / 2 := by
    rw [Real.rpow_def_of_pos hn_pos]
    have hexp : Real.log (n : ℝ) * -(Real.log 2 / Real.log (n : ℝ)) = -Real.log 2 := by
      field_simp [ne_of_gt hlogn_pos]
    rw [hexp, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  have hbase_le : (n : ℝ) ^ (-δ') ≤ (β : ℝ) / (2 * (n : ℝ)) := by
    have hsplit : (n : ℝ) ^ (-δ') = (n : ℝ) ^ (-δ) * (1 / 2) := by
      dsimp [δ']
      rw [show -(δ + Real.log 2 / Real.log (n : ℝ)) = (-δ) + (-(Real.log 2 / Real.log (n : ℝ)))
        by ring]
      rw [Real.rpow_add hn_pos, hpow_log2]
    rw [hsplit]
    have hβ_div : (n : ℝ) ^ (-δ) ≤ (β : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      have h1 : (n : ℝ) ^ (-δ) * (n : ℝ) = (n : ℝ) ^ (1 - δ) := by
        conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]
        congr 1; ring
      rw [h1]; exact hβ_lb
    have hrew : (β : ℝ) / (2 * (n : ℝ)) = ((β : ℝ) / (n : ℝ)) * (1 / 2) := by ring
    rw [hrew]
    linarith
  have hq_lb : (n : ℝ) ^ (-(δ' * (ℓ : ℝ))) ≤ (β.choose ℓ : ℝ) / (n.choose ℓ : ℝ) := by
    have hpow_eq : (n : ℝ) ^ (-(δ' * (ℓ : ℝ))) = ((n : ℝ) ^ (-δ')) ^ ℓ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
      congr 1; ring
    rw [hpow_eq]
    exact le_trans (pow_le_pow_left₀ (le_of_lt (Real.rpow_pos_of_pos hn_pos _)) hbase_le ℓ)
      (choose_ratio_ge_half_pow (by omega) hβn h2ℓ)
  -- Negative clique probability `p_neg = n ^ (-ℓ * (ℓ - 1) / (α - 1))`.
  have hp_b := erNegParam_bounds (n := n) (by omega) (by omega : 2 ≤ α)
  have hp_neg_eq : (erNegParam n α) ^ (ℓ.choose 2) =
      (n : ℝ) ^ (-(((ℓ : ℝ) * ((ℓ : ℝ) - 1)) / ((α : ℝ) - 1))) := by
    unfold erNegParam
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
    congr 1
    have hch2 : (2 : ℝ) * (ℓ.choose 2 : ℝ) = (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by
      have hnat := Nat.choose_two_right ℓ
      have h2 := Nat.mul_div_cancel' (Nat.even_mul_pred_self ℓ).two_dvd
      have hcast : ((2 * ℓ.choose 2 : Nat) : ℝ) = ((ℓ * (ℓ - 1) : Nat) : ℝ) := by
        rw [hnat, h2]
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ),
        Nat.cast_one] at hcast
      exact hcast
    field_simp [ne_of_gt hα_sub_pos]
    linarith
  -- Separation `7 * p_neg ≤ n ^ (-δ' * ℓ) ≤ q`.
  have hsep : 7 * (erNegParam n α) ^ (ℓ.choose 2) ≤ (β.choose ℓ : ℝ) / (n.choose ℓ : ℝ) := by
    rw [hp_neg_eq]
    refine le_trans ?_ hq_lb
    have hexp_gap : (4 : ℝ) ≤ ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) / ((α : ℝ) - 1) - δ' * (ℓ : ℝ) := by
      have hsqrt_pos : 0 < Real.sqrt ((α : ℝ) - 1) := Real.sqrt_pos.mpr hα_sub_pos
      have hℓ_sub : δ' * ((α : ℝ) - 1) + 2 * Real.sqrt ((α : ℝ) - 1) ≤ (ℓ : ℝ) - 1 := by linarith
      have hℓ_ge_sq : 2 * Real.sqrt ((α : ℝ) - 1) ≤ (ℓ : ℝ) := by
        have h1 : 0 ≤ δ' * ((α : ℝ) - 1) := by positivity
        linarith
      have hdiff_ge : 2 / Real.sqrt ((α : ℝ) - 1) ≤ ((ℓ : ℝ) - 1) / ((α : ℝ) - 1) - δ' := by
        rw [div_sub' (ne_of_gt hα_sub_pos), le_div_iff₀ hα_sub_pos]
        have hsq_eq : Real.sqrt ((α : ℝ) - 1) * Real.sqrt ((α : ℝ) - 1) = (α : ℝ) - 1 :=
          Real.mul_self_sqrt (le_of_lt hα_sub_pos)
        have hmul_eq : 2 / Real.sqrt ((α : ℝ) - 1) * ((α : ℝ) - 1) =
            2 * Real.sqrt ((α : ℝ) - 1) := by
          calc 2 / Real.sqrt ((α : ℝ) - 1) * ((α : ℝ) - 1)
              = 2 / Real.sqrt ((α : ℝ) - 1) *
                  (Real.sqrt ((α : ℝ) - 1) * Real.sqrt ((α : ℝ) - 1)) := by rw [hsq_eq]
            _ = 2 * Real.sqrt ((α : ℝ) - 1) := by field_simp [ne_of_gt hsqrt_pos]
        rw [hmul_eq]; linarith
      have hprod : (4 : ℝ) ≤ (ℓ : ℝ) * (((ℓ : ℝ) - 1) / ((α : ℝ) - 1) - δ') := by
        calc (4 : ℝ) = (2 * Real.sqrt ((α : ℝ) - 1)) * (2 / Real.sqrt ((α : ℝ) - 1)) := by
              field_simp [ne_of_gt hsqrt_pos]; norm_num
          _ ≤ (ℓ : ℝ) * (((ℓ : ℝ) - 1) / ((α : ℝ) - 1) - δ') :=
              mul_le_mul hℓ_ge_sq hdiff_ge (by positivity) (by positivity)
      have hrew : (ℓ : ℝ) * (((ℓ : ℝ) - 1) / ((α : ℝ) - 1) - δ') =
          ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) / ((α : ℝ) - 1) - δ' * (ℓ : ℝ) := by ring
      linarith
    have h7_le : (7 : ℝ) ≤ (n : ℝ) ^ (4 : ℝ) := by
      have h24 : (16 : ℝ) ≤ (n : ℝ) ^ (4 : ℝ) := by
        calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
          _ ≤ (n : ℝ) ^ (4 : ℝ) := Real.rpow_le_rpow (by norm_num) hn_ge2 (by norm_num)
      linarith
    have hpow_le : (n : ℝ) ^ (4 : ℝ) * (n : ℝ) ^ (-(((ℓ : ℝ) * ((ℓ : ℝ) - 1)) / ((α : ℝ) - 1))) ≤
        (n : ℝ) ^ (-(δ' * (ℓ : ℝ))) := by
      rw [← Real.rpow_add hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    exact le_trans (mul_le_mul_of_nonneg_right h7_le
      (le_of_lt (Real.rpow_pos_of_pos hn_pos _))) hpow_le
  -- Sample count `m ≥ 294 * n ^ (δ' * ℓ)` satisfies `294 ≤ m * q`.
  have hm_ge : (294 : ℝ) ≤ (m : ℝ) * ((β.choose ℓ : ℝ) / (n.choose ℓ : ℝ)) := by
    have hm_lb : 294 * (n : ℝ) ^ (δ' * (ℓ : ℝ)) ≤ (m : ℝ) := Nat.le_ceil _
    have hprod_inv : (n : ℝ) ^ (δ' * (ℓ : ℝ)) * (n : ℝ) ^ (-(δ' * (ℓ : ℝ))) = 1 := by
      rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    calc (294 : ℝ) = (294 * (n : ℝ) ^ (δ' * (ℓ : ℝ))) * (n : ℝ) ^ (-(δ' * (ℓ : ℝ))) := by
          rw [mul_assoc, hprod_inv, mul_one]
      _ ≤ (m : ℝ) * ((β.choose ℓ : ℝ) / (n.choose ℓ : ℝ)) :=
          mul_le_mul hm_lb hq_lb (le_of_lt (Real.rpow_pos_of_pos hn_pos _)) (Nat.cast_nonneg m)
  exact bm25_yao_exists_monotone_circuit (le_of_lt hp_b.1) hp_b.2 hℓ2 hℓβ hβn hsep hm_ge

/-- Elementary exponential dominance `m ≤ 2 ^ (m / 2)` for all `m ≥ 16`. -/
private theorem id_le_two_pow_half {m : Nat} (hm : 16 ≤ m) : m ≤ 2 ^ (m / 2) := by
  have hgen : ∀ q : Nat, 8 ≤ q → 2 * q + 1 ≤ 2 ^ q := by
    intro q hq
    induction q with
    | zero => omega
    | succ k ih =>
        by_cases hk : 8 ≤ k
        · have h1 := ih hk
          rw [pow_succ]; omega
        · have hk7 : k = 7 := by omega
          subst hk7; norm_num
  have h1 := hgen (m / 2) (by omega)
  omega

/-- Elementary polynomial-vs-exponential bound `3 * m ^ 4 ≤ (2 ^ m) ^ 2` for all `m ≥ 16`. -/
private theorem three_mul_pow_four_le_two_pow_sq {m : Nat} (hm : 16 ≤ m) :
    3 * m ^ 4 ≤ (2 ^ m) ^ 2 := by
  induction m with
  | zero => omega
  | succ k ih =>
      by_cases hk : 16 ≤ k
      · have hprev := ih hk
        have hstep : 3 * (k + 1) ^ 4 ≤ 4 * (3 * k ^ 4) := by
          have hk3 : 3 ≤ k := by omega
          have h1 : k ^ 2 ≤ k ^ 3 := by nlinarith
          have h2 : k ≤ k ^ 3 := by nlinarith
          nlinarith
        have hpow : (2 ^ (k + 1)) ^ 2 = 4 * (2 ^ k) ^ 2 := by
          rw [pow_succ]; ring
        rw [hpow]
        exact le_trans hstep (Nat.mul_le_mul_left 4 hprev)
      · have hk15 : k = 15 := by omega
        subst hk15; norm_num

/-- **BM '25 `G_{n, 1/2}` Polynomial-Size Upper Bound (`β ≥ n / 2^{c √(log₂ n)}`):**
Matching `bm25_g_n_half_superpoly_lb`, for every constant `c ≥ 1`, setting degree
`D = (c + 1) * (2 * c + 6) + 3`, for every `m ≥ max 16 ((4 * c + 16) ^ 2)` (`n = 2 ^ m`) and every
`β ≤ n` satisfying `n / 2 ^ (c * √m) ≤ β`, there exists a deterministic well-formed monotone circuit
`C : MonotoneCircuit (n * n)` solving `D(G_{n, 1/2}, T_β^+)` with `(C.size : ℝ) ≤ (n : ℝ) ^ D`. -/
theorem bm25_g_n_half_poly_ub (c m β : Nat) (hc : 1 ≤ c)
    (hm16 : 16 ≤ m) (hmc : (4 * c + 16) ^ 2 ≤ m)
    (hβn : β ≤ 2 ^ m)
    (hβ_lb : ((2 ^ m : Nat) : ℝ) / (2 : ℝ) ^ ((c : ℝ) * Real.sqrt (m : ℝ)) ≤ (β : ℝ)) :
    let D : Nat := (c + 1) * (2 * c + 6) + 3
    ∃ C : MonotoneCircuit (2 ^ m * 2 ^ m), C.WellFormed ∧
      (C.size : ℝ) ≤ ((2 ^ m : Nat) : ℝ) ^ D ∧
      SolvesDistCliqueAt (2 ^ m) (1 / 2) β C := by
  intro D
  let n : Nat := 2 ^ m
  let α : Nat := 2 * m + 1
  have hn_cast : (n : ℝ) = (2 : ℝ) ^ (m : ℝ) := by
    dsimp [n]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  have hn_ge2 : 2 ≤ n := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    dsimp [n]; omega
  have hn_ge_65536 : (65536 : ℝ) ≤ (n : ℝ) := by
    have hnat : 65536 ≤ 2 ^ m := by
      calc 65536 = 2 ^ 16 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm16
    exact_mod_cast hnat
  have hα4 : 4 ≤ α := by dsimp [α]; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsqrt_ge4 : (4 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    calc (4 : ℝ) = Real.sqrt ((4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 16 ≤ m))
  have hsqrt_ge_c : (4 * (c : ℝ) + 16) ≤ Real.sqrt (m : ℝ) := by
    have hsq : (4 * (c : ℝ) + 16) ^ 2 ≤ (m : ℝ) := by
      calc (4 * (c : ℝ) + 16) ^ 2 = (((4 * c + 16) ^ 2 : Nat) : ℝ) := by push_cast; ring
        _ ≤ (m : ℝ) := by exact_mod_cast hmc
    calc 4 * (c : ℝ) + 16 = Real.sqrt ((4 * (c : ℝ) + 16) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hsq
  let δ : ℝ := (c : ℝ) / Real.sqrt (m : ℝ)
  have hδ0 : 0 < δ := div_pos (Nat.cast_pos.mpr hc) hsqrt_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : Real.log (n : ℝ) = (m : ℝ) * Real.log 2 := by
    rw [hn_cast, Real.log_rpow (by norm_num)]
  have hlog_ratio : Real.log 2 / Real.log (n : ℝ) = 1 / (m : ℝ) := by
    rw [hlogn]; field_simp [ne_of_gt hlog2_pos, ne_of_gt hm_pos]
  let δ' : ℝ := δ + Real.log 2 / Real.log (n : ℝ)
  have hsqrt_sq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hm_pos)
  have hδ'_le : δ' ≤ ((c : ℝ) + 1) / Real.sqrt (m : ℝ) := by
    dsimp [δ', δ]
    rw [hlog_ratio, add_div]
    have hinv : 1 / (m : ℝ) ≤ 1 / Real.sqrt (m : ℝ) := by
      refine one_div_le_one_div_of_le hsqrt_pos ?_
      calc Real.sqrt (m : ℝ) = 1 * Real.sqrt (m : ℝ) := (one_mul _).symm
        _ ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        _ = (m : ℝ) := hsqrt_sq
    linarith
  have hβ_rpow : (n : ℝ) ^ (1 - δ) ≤ (β : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have heq : (n : ℝ) ^ (1 - δ) =
        ((2 ^ m : Nat) : ℝ) / (2 : ℝ) ^ ((c : ℝ) * Real.sqrt (m : ℝ)) := by
      rw [Real.rpow_sub hn_pos, Real.rpow_one]
      congr 1
      rw [hn_cast, ← Real.rpow_mul (by norm_num)]
      congr 1
      calc (m : ℝ) * δ = (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) * ((c : ℝ) / Real.sqrt (m : ℝ)) := by
            rw [hsqrt_sq]
        _ = (c : ℝ) * Real.sqrt (m : ℝ) := by field_simp [ne_of_gt hsqrt_pos]
    rw [heq]; exact hβ_lb
  let ℓ : Nat := Nat.ceil (δ' * ((α : ℝ) - 1) + 2 * Real.sqrt ((α : ℝ) - 1) + 2)
  have hα_sub : (α : ℝ) - 1 = 2 * (m : ℝ) := by dsimp [α]; push_cast; ring
  have hℓ_ub_real : (ℓ : ℝ) ≤ (2 * (c : ℝ) + 6) * Real.sqrt (m : ℝ) := by
    have hceil_lt : (ℓ : ℝ) < δ' * ((α : ℝ) - 1) + 2 * Real.sqrt ((α : ℝ) - 1) + 2 + 1 :=
      Nat.ceil_lt_add_one (by
        have h1 : 0 ≤ δ' := by dsimp [δ']; positivity
        have h2 : 0 ≤ (α : ℝ) - 1 := by rw [hα_sub]; positivity
        have h3 : 0 ≤ Real.sqrt ((α : ℝ) - 1) := Real.sqrt_nonneg _
        positivity)
    have hterm1 : δ' * ((α : ℝ) - 1) ≤ (2 * (c : ℝ) + 2) * Real.sqrt (m : ℝ) := by
      rw [hα_sub]
      have h1 : δ' * (2 * (m : ℝ)) ≤ (((c : ℝ) + 1) / Real.sqrt (m : ℝ)) * (2 * (m : ℝ)) :=
        mul_le_mul_of_nonneg_right hδ'_le (by positivity)
      have h2 : (((c : ℝ) + 1) / Real.sqrt (m : ℝ)) * (2 * (m : ℝ)) =
          (2 * (c : ℝ) + 2) * Real.sqrt (m : ℝ) := by
        calc (((c : ℝ) + 1) / Real.sqrt (m : ℝ)) * (2 * (m : ℝ))
            = (((c : ℝ) + 1) / Real.sqrt (m : ℝ)) * (2 * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ))) := by
              rw [hsqrt_sq]
          _ = (2 * (c : ℝ) + 2) * Real.sqrt (m : ℝ) := by
              field_simp [ne_of_gt hsqrt_pos]
      linarith
    have hterm2 : 2 * Real.sqrt ((α : ℝ) - 1) ≤ 3 * Real.sqrt (m : ℝ) := by
      rw [hα_sub]
      calc 2 * Real.sqrt (2 * (m : ℝ))
          = Real.sqrt ((2 : ℝ) ^ 2) * Real.sqrt (2 * (m : ℝ)) := by
            rw [Real.sqrt_sq (by norm_num)]
        _ = Real.sqrt ((2 : ℝ) ^ 2 * (2 * (m : ℝ))) := (Real.sqrt_mul (by norm_num) _).symm
        _ ≤ Real.sqrt ((3 : ℝ) ^ 2 * (m : ℝ)) := Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt ((3 : ℝ) ^ 2) * Real.sqrt (m : ℝ) := Real.sqrt_mul (by norm_num) _
        _ = 3 * Real.sqrt (m : ℝ) := by rw [Real.sqrt_sq (by norm_num)]
    linarith
  have h2ℓ_le_m : 2 * (ℓ : ℝ) ≤ (m : ℝ) := by
    calc 2 * (ℓ : ℝ) ≤ 2 * ((2 * (c : ℝ) + 6) * Real.sqrt (m : ℝ)) := by linarith
      _ = (4 * (c : ℝ) + 12) * Real.sqrt (m : ℝ) := by ring
      _ ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ = (m : ℝ) := hsqrt_sq
  have h2ℓ_le_β : 2 * ℓ ≤ β := by
    have hm_le_pow : (m : ℝ) ≤ (2 : ℝ) ^ ((m / 2 : Nat) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast id_le_two_pow_half hm16
    have hexp_le : ((m / 2 : Nat) : ℝ) ≤ (m : ℝ) - (c : ℝ) * Real.sqrt (m : ℝ) := by
      have hc_le : (c : ℝ) * Real.sqrt (m : ℝ) ≤ (m : ℝ) / 4 := by
        calc (c : ℝ) * Real.sqrt (m : ℝ)
            ≤ (Real.sqrt (m : ℝ) / 4) * Real.sqrt (m : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
          _ = (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) / 4 := by ring
          _ = (m : ℝ) / 4 := by rw [hsqrt_sq]
      have hhalf : ((m / 2 : Nat) : ℝ) ≤ (m : ℝ) / 2 := by
        have hnat : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
        have hcast : ((2 * (m / 2) : Nat) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
        linarith
      linarith
    have hpow_le_β : (2 : ℝ) ^ ((m / 2 : Nat) : ℝ) ≤ (β : ℝ) := by
      have hrhs : (2 : ℝ) ^ ((m : ℝ) - (c : ℝ) * Real.sqrt (m : ℝ)) =
          ((2 ^ m : Nat) : ℝ) / (2 : ℝ) ^ ((c : ℝ) * Real.sqrt (m : ℝ)) := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        congr 1; rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
        (by rw [hrhs]; exact hβ_lb)
    have hcast : ((2 * ℓ : Nat) : ℝ) ≤ (β : ℝ) := by
      calc ((2 * ℓ : Nat) : ℝ) = 2 * (ℓ : ℝ) := by push_cast; ring
        _ ≤ (m : ℝ) := h2ℓ_le_m
        _ ≤ (2 : ℝ) ^ ((m / 2 : Nat) : ℝ) := hm_le_pow
        _ ≤ (β : ℝ) := hpow_le_β
    exact_mod_cast hcast
  obtain ⟨C, hWF, hC_size, hsol⟩ := bm25_thm4_repaired_upper_bound hn_ge2 hα4 hβn hδ0 hβ_rpow h2ℓ_le_β
  let E : Nat := (c + 1) * (2 * c + 6)
  let ms : Nat := Nat.ceil (294 * (n : ℝ) ^ (δ' * (ℓ : ℝ)))
  let r : Nat := Nat.clog 2 ms
  have hδ'ℓ_le_E : δ' * (ℓ : ℝ) ≤ (E : ℝ) := by
    have h1 : δ' * (ℓ : ℝ) ≤ (((c : ℝ) + 1) / Real.sqrt (m : ℝ)) *
        ((2 * (c : ℝ) + 6) * Real.sqrt (m : ℝ)) :=
      mul_le_mul hδ'_le hℓ_ub_real (Nat.cast_nonneg ℓ) (by positivity)
    have h2 : (((c : ℝ) + 1) / Real.sqrt (m : ℝ)) *
        ((2 * (c : ℝ) + 6) * Real.sqrt (m : ℝ)) = (E : ℝ) := by
      dsimp [E]; field_simp [ne_of_gt hsqrt_pos]; push_cast; ring
    linarith
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hms_le_pow : (ms : ℝ) ≤ (n : ℝ) ^ (E + 1) := by
    have hpow_le : (n : ℝ) ^ (δ' * (ℓ : ℝ)) ≤ (n : ℝ) ^ E := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 hδ'ℓ_le_E
    have hceil_lt : (ms : ℝ) < 294 * (n : ℝ) ^ (δ' * (ℓ : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hnE_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ E := one_le_pow₀ hn_ge1
    have h1 : (ms : ℝ) ≤ 294 * (n : ℝ) ^ E + 1 := by
      have hmul : 294 * (n : ℝ) ^ (δ' * (ℓ : ℝ)) ≤ 294 * (n : ℝ) ^ E := by linarith
      linarith
    have h2 : (295 : ℝ) ≤ (n : ℝ) := by linarith
    calc (ms : ℝ) ≤ 294 * (n : ℝ) ^ E + (n : ℝ) ^ E := by linarith
      _ = 295 * (n : ℝ) ^ E := by ring
      _ ≤ (n : ℝ) * (n : ℝ) ^ E := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (n : ℝ) ^ (E + 1) := (pow_succ' (n : ℝ) E).symm
  have hms_le_nat : ms ≤ n ^ (E + 1) := by exact_mod_cast hms_le_pow
  have hms_pos : 1 ≤ ms := by
    have hpos : (0 : ℝ) < 294 * (n : ℝ) ^ (δ' * (ℓ : ℝ)) := by positivity
    have hlt : (0 : ℝ) < (ms : ℝ) := lt_of_lt_of_le hpos (Nat.le_ceil _)
    have hnat : 0 < ms := by exact_mod_cast hlt
    omega
  have hr_le : r ≤ m * (E + 1) := by
    dsimp [r]
    rw [Nat.clog_le_iff_le_pow (by norm_num)]
    calc ms ≤ (2 ^ m) ^ (E + 1) := hms_le_nat
      _ = 2 ^ (m * (E + 1)) := (pow_mul 2 m (E + 1)).symm
  have hE1_le_m : E + 1 ≤ m := by
    have hle : (c + 1) * (2 * c + 6) + 1 ≤ (4 * c + 16) ^ 2 := by
      have h1 : c + 2 ≤ 4 * c + 16 := by omega
      have h2 : 2 * c + 6 ≤ 4 * c + 16 := by omega
      have hrew : (c + 2) * (2 * c + 6) = (c + 1) * (2 * c + 6) + (2 * c + 6) := by ring
      calc (c + 1) * (2 * c + 6) + 1 ≤ (c + 2) * (2 * c + 6) := by rw [hrew]; omega
        _ ≤ (4 * c + 16) * (4 * c + 16) := Nat.mul_le_mul h1 h2
        _ = (4 * c + 16) ^ 2 := by ring
    exact le_trans hle hmc
  have hr_le_m2 : r ≤ m ^ 2 := by
    calc r ≤ m * (E + 1) := hr_le
      _ ≤ m * m := Nat.mul_le_mul_left m hE1_le_m
      _ = m ^ 2 := by ring
  have hℓ_le_m : ℓ ≤ m := by
    have h1 : (ℓ : ℝ) ≤ (2 * (c : ℝ) + 6) * Real.sqrt (m : ℝ) := hℓ_ub_real
    have h2 : (2 * (c : ℝ) + 6) * Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hm_pos)
      have hc_le : 2 * (c : ℝ) + 6 ≤ Real.sqrt (m : ℝ) := by linarith
      calc (2 * (c : ℝ) + 6) * Real.sqrt (m : ℝ)
          ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
            mul_le_mul_of_nonneg_right hc_le (Real.sqrt_nonneg _)
        _ = (m : ℝ) := hsq
    exact_mod_cast le_trans h1 h2
  have h2r_le : 2 ^ r ≤ 2 * ms := le_of_lt (clog_two_bounds hms_pos).2
  have hfactor : ℓ.choose 2 + r * (r + 1) ≤ n ^ 2 := by
    have hch_le : ℓ.choose 2 ≤ m ^ 2 := by
      calc ℓ.choose 2 ≤ ℓ * ℓ := by
            rw [Nat.choose_two_right]
            exact le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left ℓ (Nat.sub_le ℓ 1))
        _ ≤ m * m := Nat.mul_le_mul hℓ_le_m hℓ_le_m
        _ = m ^ 2 := by ring
    have hr_prod : r * (r + 1) ≤ 2 * m ^ 4 := by
      have h1 : r * (r + 1) ≤ m ^ 2 * (m ^ 2 + 1) :=
        Nat.mul_le_mul hr_le_m2 (Nat.add_le_add_right hr_le_m2 1)
      have hm1_sq : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (by omega)
      calc r * (r + 1) ≤ m ^ 2 * (m ^ 2 + 1) := h1
        _ ≤ m ^ 2 * (m ^ 2 + m ^ 2) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hm1_sq _)
        _ = 2 * m ^ 4 := by ring
    have hsum : ℓ.choose 2 + r * (r + 1) ≤ 3 * m ^ 4 := by
      have hm1_sq : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (by omega)
      have hm2 : m ^ 2 ≤ m ^ 4 := by
        calc m ^ 2 = m ^ 2 * 1 := (mul_one _).symm
          _ ≤ m ^ 2 * m ^ 2 := Nat.mul_le_mul_left _ hm1_sq
          _ = m ^ 4 := by ring
      omega
    exact le_trans hsum (three_mul_pow_four_le_two_pow_sq hm16)
  have hsize_le : C.size ≤ ms * (ℓ.choose 2 + r * (r + 1)) := by
    have hsort_le : 2 ^ r * r * (r + 1) / 2 ≤ ms * (r * (r + 1)) := by
      have h1 : 2 ^ r * r * (r + 1) ≤ 2 * (ms * (r * (r + 1))) := by
        have hmul := Nat.mul_le_mul_right (r * (r + 1)) h2r_le
        linarith [show 2 ^ r * r * (r + 1) = 2 ^ r * (r * (r + 1)) by ring,
          show 2 * ms * (r * (r + 1)) = 2 * (ms * (r * (r + 1))) by ring]
      omega
    calc C.size ≤ ms * ℓ.choose 2 + 2 ^ r * r * (r + 1) / 2 := hC_size
      _ ≤ ms * ℓ.choose 2 + ms * (r * (r + 1)) := Nat.add_le_add_left hsort_le _
      _ = ms * (ℓ.choose 2 + r * (r + 1)) := by ring
  have hsize_real : (C.size : ℝ) ≤ (n : ℝ) ^ D := by
    have hnat : C.size ≤ n ^ D := by
      calc C.size ≤ ms * (ℓ.choose 2 + r * (r + 1)) := hsize_le
        _ ≤ n ^ (E + 1) * n ^ 2 := Nat.mul_le_mul hms_le_nat hfactor
        _ = n ^ D := by rw [← pow_add]
    exact_mod_cast hnat
  have hsol_half : SolvesDistCliqueAt (2 ^ m) (1 / 2) β C := by
    unfold SolvesDistClique at hsol
    rwa [erNegParam_two_pow_eq_half (by omega)] at hsol
  exact ⟨C, hWF, hsize_real, hsol_half⟩

end PNP.BM25MonotoneCliqueGapUpperBoundCore
